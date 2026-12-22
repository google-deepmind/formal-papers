module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
public import Mathlib.LinearAlgebra.Multilinear.Curry

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Universe-Polymorphic Covariant Tensor Calculus

This module builds a universe-polymorphic `(0, p + 1)`-covariant tensor calculus (`CovForm I M p`)
starting at 1-forms (`p = 0`: `T*M`, `p = 1`: `T*M ⊗ T*M`, matching `ricciTensorCLM` and
`bilinTensorConn` definitionally):

1. **Bundle and multilinear interface**: `CovFormModel`, `CovForm`, `evalCov`, `toMultilinear`,
   `ofMultilinear`, and `contMDiff_covForm_iff`.
2. **Frobenius inner product, norm, and operator norm**: `covFormInner`, `covFormNormSq`,
   `covFormNorm`, `covFormOpNorm`, basis independence, Cauchy–Schwarz, and compatibility with
   `bilinTensorInner` (`p = 1`).
3. **Induced connection, iterated covariant derivative, and curvature**:
   `covFormConnOfCov`, `covFormConn`, `covFormDeriv`, `iterCovFormDeriv`,
   `evalCov_covFormConnOfCov`, `evalCov_curvatureTensor_covFormConnOfCov`,
   `exists_contMDiff_orthonormal_frame_near`, and `contMDiff_covFormInner`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Universe-Polymorphic `(0, p + 1)`-Covariant Tensor Bundles -/

section CovFormBundle

/-- Recursive model-space fiber of `(0, p + 1)`-covariant tensors over `E : Type u`, packed with
canonical normed space instances in the same universe `u`. -/
@[reducible, expose] def covFormModelPack (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ℕ → (F : Type _) ×' (n : NormedAddCommGroup F) ×'
      @NormedSpace ℝ F _ n.toSeminormedAddCommGroup
  | 0 => ⟨E →L[ℝ] ℝ, inferInstance, inferInstance⟩
  | p + 1 =>
    let ⟨F, nF, sF⟩ := covFormModelPack E p
    let _ := nF; let _ := sF
    ⟨E →L[ℝ] F, inferInstance, inferInstance⟩

/-- Model fiber of covariant `(0, p + 1)`-tensors over `E`:
`CovFormModel E 0 = (E →L[ℝ] ℝ)`, `CovFormModel E (p + 1) = (E →L[ℝ] CovFormModel E p)`. -/
abbrev CovFormModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) :=
  (covFormModelPack E p).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instNormedAddCommGroupCovFormModel (p : ℕ) :
    NormedAddCommGroup (CovFormModel E p) :=
  (covFormModelPack E p).2.1

instance instNormedSpaceCovFormModel (p : ℕ) :
    NormedSpace ℝ (CovFormModel E p) :=
  (covFormModelPack E p).2.2

instance instFiniteDimensionalCovFormModel [FiniteDimensional ℝ E] :
    (p : ℕ) → FiniteDimensional ℝ (CovFormModel E p)
  | 0 => inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] ℝ))
  | p + 1 =>
    let _ := instFiniteDimensionalCovFormModel p
    inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] CovFormModel E p))

theorem CovFormModel_zero : CovFormModel E 0 = (E →L[ℝ] ℝ) := rfl

theorem CovFormModel_succ (p : ℕ) :
    CovFormModel E (p + 1) = (E →L[ℝ] CovFormModel E p) := rfl

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Recursive fiber type of covariant `(0, p + 1)`-tensors at `x : M`, packed with its canonical
topological vector space instances. -/
@[reducible, expose] def covFormFiberPack (p : ℕ) (x : M) :
    (V : Type _) ×'
    (t : TopologicalSpace V) ×'
    (a : AddCommGroup V) ×'
    (_ : @Module ℝ V _ a.toAddCommMonoid) ×'
    (@IsTopologicalAddGroup V t a.toAddGroup) ×'
    (@ContinuousSMul ℝ V _ _ t) :=
  match p with
  | 0 => ⟨TangentSpace I x →L[ℝ] ℝ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  | p + 1 =>
    let ⟨V, tV, aV, sV, tgV, csV⟩ := covFormFiberPack p x
    let _ := tV; let _ := aV; let _ := sV; let _ := tgV; let _ := csV
    ⟨TangentSpace I x →L[ℝ] V, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩

/-- Fiber of covariant `(0, p + 1)`-tensors at `x : M`:
`CovForm I M 0 x = (TangentSpace I x →L[ℝ] ℝ)` and
`CovForm I M (p + 1) x = (TangentSpace I x →L[ℝ] CovForm I M p x)`. -/
abbrev CovForm (p : ℕ) (x : M) :=
  (covFormFiberPack I M p x).1

instance instTopologicalSpaceCovForm (p : ℕ) (x : M) :
    TopologicalSpace (CovForm I M p x) :=
  (covFormFiberPack I M p x).2.1

instance instAddCommGroupCovForm (p : ℕ) (x : M) :
    AddCommGroup (CovForm I M p x) :=
  (covFormFiberPack I M p x).2.2.1

instance instModuleCovForm (p : ℕ) (x : M) :
    Module ℝ (CovForm I M p x) :=
  (covFormFiberPack I M p x).2.2.2.1

instance instIsTopologicalAddGroupCovForm (p : ℕ) (x : M) :
    IsTopologicalAddGroup (CovForm I M p x) :=
  (covFormFiberPack I M p x).2.2.2.2.1

instance instContinuousSMulCovForm (p : ℕ) (x : M) :
    ContinuousSMul ℝ (CovForm I M p x) :=
  (covFormFiberPack I M p x).2.2.2.2.2

theorem CovForm_zero (x : M) : CovForm I M 0 x = (TangentSpace I x →L[ℝ] ℝ) := rfl

theorem CovForm_one (x : M) :
    CovForm I M 1 x = (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) := rfl

theorem CovForm_succ (p : ℕ) (x : M) :
    CovForm I M (p + 1) x = (TangentSpace I x →L[ℝ] CovForm I M p x) := rfl

/-- Recursive total-space topology, fiber-bundle, and vector-bundle instances on `CovForm`. -/
@[reducible, expose] def covFormBundlePack [IsManifold I ∞ M] :
    (p : ℕ) →
    (t : TopologicalSpace (TotalSpace (CovFormModel E p) (CovForm I M p))) ×'
    (fb : let _ := t; FiberBundle (CovFormModel E p) (CovForm I M p)) ×'
    (let _ := t; let _ := fb; VectorBundle ℝ (CovFormModel E p) (CovForm I M p))
  | 0 => ⟨inferInstance, inferInstance, inferInstance⟩
  | p + 1 =>
    let ⟨t, fb, vb⟩ := covFormBundlePack p
    let _ := t; let _ := fb; let _ := vb
    ⟨inferInstance, inferInstance, inferInstance⟩

instance instTopologicalSpaceTotalSpaceCovForm [IsManifold I ∞ M] (p : ℕ) :
    TopologicalSpace (TotalSpace (CovFormModel E p) (CovForm I M p)) :=
  (covFormBundlePack I M p).1

instance instFiberBundleCovForm [IsManifold I ∞ M] (p : ℕ) :
    FiberBundle (CovFormModel E p) (CovForm I M p) :=
  (covFormBundlePack I M p).2.1

instance instVectorBundleCovForm [IsManifold I ∞ M] (p : ℕ) :
    VectorBundle ℝ (CovFormModel E p) (CovForm I M p) :=
  (covFormBundlePack I M p).2.2

instance instContMDiffVectorBundleCovForm [IsManifold I ∞ M] :
    (p : ℕ) → ContMDiffVectorBundle ∞ (CovFormModel E p) (CovForm I M p) I
  | 0 => inferInstanceAs (ContMDiffVectorBundle ∞ (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x) I)
  | p + 1 =>
    let _ := instContMDiffVectorBundleCovForm p
    inferInstanceAs (ContMDiffVectorBundle ∞ (E →L[ℝ] CovFormModel E p)
      (fun x : M ↦ TangentSpace I x →L[ℝ] CovForm I M p x) I)

/-- Total-space section map for a `(0, p + 1)`-tensor field. -/
abbrev covFormSection (p : ℕ) (T : Π x : M, CovForm I M p x) :
    M → TotalSpace (CovFormModel E p) (CovForm I M p) :=
  fun x ↦ TotalSpace.mk' (CovFormModel E p) x (T x)

/-! ### 2. Multilinear Evaluation and Reconstruction (`evalCov` / `ofMultilinear`) -/

/-- Evaluate a curried `(0, p + 1)`-covariant tensor on a tuple `v : Fin (p + 1) → T_x M`. -/
def evalCov : (p : ℕ) → {x : M} → CovForm I M p x → (Fin (p + 1) → TangentSpace I x) → ℝ
  | 0, _, T, v => T (v 0)
  | p + 1, _, T, v => evalCov p (T (v 0)) (Fin.tail v)

@[simp] theorem evalCov_zero {x : M} (T : CovForm I M 0 x) (v : Fin 1 → TangentSpace I x) :
    evalCov I M 0 T v = T (v 0) := by rw [evalCov]

@[simp] theorem evalCov_succ (p : ℕ) {x : M} (T : CovForm I M (p + 1) x)
    (v : Fin (p + 2) → TangentSpace I x) :
    evalCov I M (p + 1) T v = evalCov I M p (T (v 0)) (Fin.tail v) := by rw [evalCov]

theorem evalCov_cons (p : ℕ) {x : M} (T : CovForm I M (p + 1) x) (u : TangentSpace I x)
    (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M (p + 1) T (Fin.cons u v) = evalCov I M p (T u) v := by
  simp [evalCov_succ]

@[simp] theorem evalCov_zero_tensor :
    ∀ (p : ℕ) {x : M} (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (0 : CovForm I M p x) v = 0
  | 0, _, _ => by rw [evalCov_zero]; rfl
  | p + 1, _, v => by simpa [evalCov_succ] using evalCov_zero_tensor p (Fin.tail v)

@[simp] theorem evalCov_add :
    ∀ (p : ℕ) {x : M} (S T : CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (S + T) v = evalCov I M p S v + evalCov I M p T v
  | 0, _, _, _, _ => by rw [evalCov_zero, evalCov_zero, evalCov_zero]; rfl
  | p + 1, _, S, T, v => by
      simpa [evalCov_succ] using evalCov_add p (S (v 0)) (T (v 0)) (Fin.tail v)

@[simp] theorem evalCov_sub :
    ∀ (p : ℕ) {x : M} (S T : CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (S - T) v = evalCov I M p S v - evalCov I M p T v
  | 0, _, _, _, _ => by rw [evalCov_zero, evalCov_zero, evalCov_zero]; rfl
  | p + 1, _, S, T, v => by
      simpa [evalCov_succ] using evalCov_sub p (S (v 0)) (T (v 0)) (Fin.tail v)

@[simp] theorem evalCov_neg :
    ∀ (p : ℕ) {x : M} (T : CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (-T) v = -evalCov I M p T v
  | 0, _, _, _ => by rw [evalCov_zero, evalCov_zero]; rfl
  | p + 1, _, T, v => by
      simpa [evalCov_succ] using evalCov_neg p (T (v 0)) (Fin.tail v)

@[simp] theorem evalCov_smul :
    ∀ (p : ℕ) {x : M} (c : ℝ) (T : CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (c • T) v = c * evalCov I M p T v
  | 0, _, _, _, _ => by rw [evalCov_zero, evalCov_zero]; rfl
  | p + 1, _, c, T, v => by
      simpa [evalCov_succ] using evalCov_smul p c (T (v 0)) (Fin.tail v)

theorem evalCov_sum {ι : Type*} (s : Finset ι) (p : ℕ) {x : M}
    (f : ι → CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (∑ i ∈ s, f i) v = ∑ i ∈ s, evalCov I M p (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalCov_add, ih]

/-- Extensionality of `CovForm` via `evalCov`. -/
theorem covForm_ext :
    ∀ (p : ℕ) {x : M} {S T : CovForm I M p x},
      (∀ v : Fin (p + 1) → TangentSpace I x, evalCov I M p S v = evalCov I M p T v) → S = T
  | 0, _, _, _, h => ContinuousLinearMap.ext fun u ↦ by
      simpa [evalCov_zero] using h (fun _ ↦ u)
  | p + 1, _, _, _, h =>
      ContinuousLinearMap.ext fun u ↦
        covForm_ext p fun v ↦ by simpa [evalCov_cons] using h (Fin.cons u v)

/-- Multilinearity of `evalCov` in the `k`-th slot (addition). -/
theorem evalCov_update_add :
    ∀ (p : ℕ) {x : M} (T : CovForm I M p x) (k : Fin (p + 1))
      (v : Fin (p + 1) → TangentSpace I x) (a b : TangentSpace I x),
      evalCov I M p T (Function.update v k (a + b)) =
        evalCov I M p T (Function.update v k a) + evalCov I M p T (Function.update v k b)
  | 0, _, T, k, v, a, b => by fin_cases k; simp [evalCov_zero]
  | p + 1, x, T, k, v, a, b => by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [evalCov_succ, Function.update_self, map_add, evalCov_add]
        have htail (u : TangentSpace I x) : Fin.tail (Function.update v 0 u) = Fin.tail v := by
          ext i; simp [Fin.tail]
        simp [htail]
      · simp only [evalCov_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        have htail (u : TangentSpace I x) :
            Fin.tail (Function.update v j.succ u) = Function.update (Fin.tail v) j u := by
          ext i
          by_cases h : i = j
          · subst h; simp [Fin.tail]
          · simp [Fin.tail, h, Fin.succ_inj]
        simp only [htail]
        exact evalCov_update_add p (T (v 0)) j (Fin.tail v) a b

/-- Multilinearity of `evalCov` in the `k`-th slot (scalar multiplication). -/
theorem evalCov_update_smul :
    ∀ (p : ℕ) {x : M} (T : CovForm I M p x) (k : Fin (p + 1))
      (v : Fin (p + 1) → TangentSpace I x) (c : ℝ) (a : TangentSpace I x),
      evalCov I M p T (Function.update v k (c • a)) =
        c * evalCov I M p T (Function.update v k a)
  | 0, _, T, k, v, c, a => by fin_cases k; simp [evalCov_zero]
  | p + 1, x, T, k, v, c, a => by
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [evalCov_succ, Function.update_self, map_smul, evalCov_smul]
        have htail (u : TangentSpace I x) : Fin.tail (Function.update v 0 u) = Fin.tail v := by
          ext i; simp [Fin.tail]
        simp [htail]
      · simp only [evalCov_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        have htail (u : TangentSpace I x) :
            Fin.tail (Function.update v j.succ u) = Function.update (Fin.tail v) j u := by
          ext i
          by_cases h : i = j
          · subst h; simp [Fin.tail]
          · simp [Fin.tail, h, Fin.succ_inj]
        simp only [htail]
        exact evalCov_update_smul p (T (v 0)) j (Fin.tail v) c a

/-- Convert a curried `(0, p + 1)`-covariant tensor into a `MultilinearMap`. -/
def toMultilinear (p : ℕ) {x : M} (T : CovForm I M p x) :
    (Fin (p + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ where
  toFun := evalCov I M p T
  map_update_add' := fun v k a b ↦ by
    convert evalCov_update_add I M p T k v a b
  map_update_smul' := fun v k c a ↦ by
    rw [RingHom.id_apply, smul_eq_mul]
    convert evalCov_update_smul I M p T k v c a

@[simp] theorem toMultilinear_apply (p : ℕ) {x : M} (T : CovForm I M p x)
    (v : Fin (p + 1) → TangentSpace I x) :
    toMultilinear I M p T v = evalCov I M p T v := by rw [toMultilinear]; rfl

/-- Linear map converting a `MultilinearMap` on `Fin (p + 1) → T_x M` into a curried
`CovForm I M p x`. -/
def ofMultilinearLin [FiniteDimensional ℝ E] :
    (p : ℕ) → {x : M} →
    ((Fin (p + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ) →ₗ[ℝ] CovForm I M p x
  | 0, x =>
    { toFun f := LinearMap.toContinuousLinearMap
        { toFun u := f (fun _ ↦ u)
          map_add' u v := by
            have h := f.map_update_add (fun _ ↦ (0 : TangentSpace I x)) 0 u v
            have h1 (w : TangentSpace I x) :
                Function.update (fun _ : Fin 1 ↦ (0 : TangentSpace I x)) 0 w = fun _ ↦ w := by
              ext i; fin_cases i; simp
            simpa only [h1] using h
          map_smul' c u := by
            have h := f.map_update_smul (fun _ ↦ (0 : TangentSpace I x)) 0 c u
            have h1 (w : TangentSpace I x) :
                Function.update (fun _ : Fin 1 ↦ (0 : TangentSpace I x)) 0 w = fun _ ↦ w := by
              ext i; fin_cases i; simp
            simpa only [h1, RingHom.id_apply] using h }
      map_add' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ rfl }
  | p + 1, x =>
    { toFun f := LinearMap.toContinuousLinearMap
        ((ofMultilinearLin p).comp
          (multilinearCurryLeftEquiv (RingHom.id ℝ) (fun _ : Fin (p + 2) ↦ TangentSpace I x) ℝ f))
      map_add' f g := ContinuousLinearMap.ext fun u ↦ by
        change ofMultilinearLin p ((multilinearCurryLeftEquiv (RingHom.id ℝ) _ ℝ (f + g)) u) =
          ofMultilinearLin p ((multilinearCurryLeftEquiv (RingHom.id ℝ) _ ℝ f) u) +
            ofMultilinearLin p ((multilinearCurryLeftEquiv (RingHom.id ℝ) _ ℝ g) u)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' c f := ContinuousLinearMap.ext fun u ↦ by
        change ofMultilinearLin p ((multilinearCurryLeftEquiv (RingHom.id ℝ) _ ℝ (c • f)) u) =
          c • ofMultilinearLin p ((multilinearCurryLeftEquiv (RingHom.id ℝ) _ ℝ f) u)
        rw [map_smul, LinearMap.smul_apply, map_smul] }

/-- Construct a `CovForm I M p x` from a `MultilinearMap` on `Fin (p + 1) → T_x M`. -/
def ofMultilinear [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (f : (Fin (p + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ) : CovForm I M p x :=
  ofMultilinearLin I M p f

@[simp] theorem evalCov_ofMultilinear [FiniteDimensional ℝ E] :
    ∀ (p : ℕ) {x : M} (f : (Fin (p + 1) → TangentSpace I x) →ₘₗ[ℝ] ℝ)
      (v : Fin (p + 1) → TangentSpace I x),
      evalCov I M p (ofMultilinear I M p f) v = f v
  | 0, _, f, v => by
      rw [evalCov_zero, ofMultilinear, ofMultilinearLin]
      change f (fun _ ↦ v 0) = f v
      congr 1; ext i; fin_cases i; rfl
  | p + 1, _, f, v => by
      rw [evalCov_succ, ofMultilinear, ofMultilinearLin]
      change evalCov I M p (ofMultilinear I M p (f.curryLeft (v 0))) (Fin.tail v) = f v
      rw [evalCov_ofMultilinear p (f.curryLeft (v 0)) (Fin.tail v)]
      simp [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]

@[simp] theorem ofMultilinear_toMultilinear [FiniteDimensional ℝ E] (p : ℕ) {x : M}
    (T : CovForm I M p x) :
    ofMultilinear I M p (toMultilinear I M p T) = T :=
  covForm_ext I M p fun v ↦ by rw [evalCov_ofMultilinear, toMultilinear_apply]

/-- Smoothness criterion for a `(0, p + 1)`-tensor section: `T` is `C^∞` iff its evaluation on any
`(p + 1)` smooth vector fields is a smooth scalar function. -/
theorem contMDiff_covForm_iff [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] :
    ∀ (p : ℕ) {T : Π x : M, CovForm I M p x},
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T) ↔
        ∀ (W : Fin (p + 1) → Π y : M, TangentSpace I y), (∀ i, CMDiff ∞ (T% (W i))) →
          ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y))
  | 0, T => by
      constructor
      · intro hT W hW
        have h := (TauCeti.Manifold.contMDiff_hom_iff T).1 hT (W 0) (hW 0)
        intro x
        have hx := (contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)).1 (h x)
        simpa [evalCov_zero] using hx.2
      · intro h
        refine (TauCeti.Manifold.contMDiff_hom_iff T).2 fun Y hY ↦ ?_
        have h' := h (fun _ ↦ Y) (fun _ ↦ hY)
        intro x
        rw [contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)]
        exact ⟨contMDiffAt_id, by simpa [evalCov_zero] using h' x⟩
  | p + 1, T => by
      constructor
      · intro hT W hW
        have h0 := (TauCeti.Manifold.contMDiff_hom_iff T).1 hT (W 0) (hW 0)
        have htail := (contMDiff_covForm_iff p (T := fun y ↦ T y (W 0 y))).1 h0
          (fun i ↦ W i.succ) (fun i ↦ hW i.succ)
        have heq : (fun y ↦ evalCov I M (p + 1) (T y) (fun i ↦ W i y)) =
            fun y ↦ evalCov I M p (T y (W 0 y)) (fun i ↦ W i.succ y) := by
          funext y; rw [evalCov_succ]; rfl
        rw [heq]; exact htail
      · intro h
        refine (TauCeti.Manifold.contMDiff_hom_iff T).2 fun Y hY ↦ ?_
        refine (contMDiff_covForm_iff p (T := fun y ↦ T y (Y y))).2 fun W hW ↦ ?_
        let W' : Fin (p + 2) → Π y : M, TangentSpace I y := Fin.cases Y W
        have hW' : ∀ i, CMDiff ∞ (T% (W' i)) := Fin.cases hY hW
        have h' := h W' hW'
        have heq : (fun y ↦ evalCov I M p (T y (Y y)) (fun i ↦ W i y)) =
            fun y ↦ evalCov I M (p + 1) (T y) (fun i ↦ W' i y) := by
          funext y; rw [evalCov_succ]; rfl
        rw [heq]; exact h'

/-- Smoothness of a finite sum of smooth `CovForm` sections. -/
theorem contMDiff_covForm_finset_sum [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    {ι : Type*} (s : Finset ι) (p : ℕ) {T : ι → Π x : M, CovForm I M p x}
    (hT : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (T i))) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ ∑ i ∈ s, T i x)) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have hfun : (fun y ↦ evalCov I M p (∑ i ∈ s, T i y) (fun k ↦ W k y)) =
      fun y ↦ ∑ i ∈ s, evalCov I M p (T i y) (fun k ↦ W k y) := by
    funext y; exact evalCov_sum I M s p (fun i ↦ T i y) _
  rw [hfun]
  exact ContMDiff.sum fun i hi ↦ (contMDiff_covForm_iff I M p).1 (hT i hi) W hW

end CovFormBundle

/-! ### 3. Frobenius Inner Product, Squared Norm, and Operator Norm on `CovForm` -/

section CovFormMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Frobenius inner product on `(0, p + 1)`-covariant tensors at `x : M`. -/
def covFormInner (p : ℕ) {x : M} (S T : CovForm I M p x) : ℝ :=
  ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
    evalCov I M p S (fun j ↦ stdOrthonormalBasis ℝ (TangentSpace I x) (α j)) *
      evalCov I M p T (fun j ↦ stdOrthonormalBasis ℝ (TangentSpace I x) (α j))

/-- The squared Frobenius norm of a `(0, p + 1)`-covariant tensor at `x : M`. -/
def covFormNormSq (p : ℕ) {x : M} (T : CovForm I M p x) : ℝ :=
  covFormInner I M p T T

/-- The Frobenius norm of a `(0, p + 1)`-covariant tensor at `x : M`. -/
def covFormNorm (p : ℕ) {x : M} (T : CovForm I M p x) : ℝ :=
  Real.sqrt (covFormNormSq I M p T)

/-- Multilinear operator norm of a `(0, p + 1)`-covariant tensor at `x : M`:
`sup { |T(v_0, ..., v_p)| | ∀ i, ‖v_i‖ ≤ 1 }`. -/
def covFormOpNorm (p : ℕ) {x : M} (T : CovForm I M p x) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin (p + 1) → TangentSpace I x, (∀ i, ‖v i‖ ≤ 1) ∧ r = |evalCov I M p T v|}

theorem covFormNormSq_def (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNormSq I M p T = covFormInner I M p T T := by rw [covFormNormSq]

theorem covFormNorm_def (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNorm I M p T = Real.sqrt (covFormNormSq I M p T) := by rw [covFormNorm]

omit [FiniteDimensional ℝ E] in
/-- Helper splitting a sum over `Fin (p + 2) → ι` into head and tail indices. -/
private theorem sum_evalCov_split {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (S T : CovForm I M (p + 1) x) :
    (∑ α : Fin (p + 2) → ι, evalCov I M (p + 1) S (b ∘ α) * evalCov I M (p + 1) T (b ∘ α)) =
      ∑ i : ι, ∑ γ : Fin (p + 1) → ι,
        evalCov I M p (S (b i)) (b ∘ γ) * evalCov I M p (T (b i)) (b ∘ γ) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (p + 2) ↦ ι)).symm _ _ fun α ↦ ?_
  have htail : Fin.tail (b ∘ α) = b ∘ Fin.tail α := rfl
  simp only [evalCov_succ, htail]
  rfl

/-- Sum-over-basis expression for `covFormInner`, proved independent of the orthonormal basis by
induction on `p`. -/
private theorem sum_evalCov_eq_sum_evalCov {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    ∀ (p : ℕ) {x : M} (b₁ : OrthonormalBasis ι₁ ℝ (TangentSpace I x))
      (b₂ : OrthonormalBasis ι₂ ℝ (TangentSpace I x)) (S T : CovForm I M p x),
      (∑ α : Fin (p + 1) → ι₁, evalCov I M p S (b₁ ∘ α) * evalCov I M p T (b₁ ∘ α)) =
        (∑ β : Fin (p + 1) → ι₂, evalCov I M p S (b₂ ∘ β) * evalCov I M p T (b₂ ∘ β))
  | 0, x, b₁, b₂, S, T => by
      have h1 : (∑ α : Fin 1 → ι₁, evalCov I M 0 S (b₁ ∘ α) * evalCov I M 0 T (b₁ ∘ α)) =
          ∑ i : ι₁, S (b₁ i) * T (b₁ i) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι₁) _ _ fun _ ↦ by simp [evalCov_zero]
      have h2 : (∑ β : Fin 1 → ι₂, evalCov I M 0 S (b₂ ∘ β) * evalCov I M 0 T (b₂ ∘ β)) =
          ∑ j : ι₂, S (b₂ j) * T (b₂ j) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι₂) _ _ fun _ ↦ by simp [evalCov_zero]
      rw [h1, h2]
      have hS (i : ι₁) : S (b₁ i) = ∑ j : ι₂, ⟪b₂ j, b₁ i⟫_ℝ * S (b₂ j) := by
        conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
        simp [map_sum, map_smul]
      have hT (i : ι₁) : T (b₁ i) = ∑ k : ι₂, ⟪b₂ k, b₁ i⟫_ℝ * T (b₂ k) := by
        conv_lhs => rw [← b₂.sum_repr' (b₁ i)]
        simp [map_sum, map_smul]
      simp_rw [hS, hT, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      trans ∑ k : ι₂, (∑ i : ι₁, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₂ k, b₁ i⟫_ℝ) * (S (b₂ j) * T (b₂ k))
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      · have hparseval (j k : ι₂) :
            ∑ i : ι₁, ⟪b₂ j, b₁ i⟫_ℝ * ⟪b₂ k, b₁ i⟫_ℝ = ⟪b₂ j, b₂ k⟫_ℝ := by
          have := b₁.sum_inner_mul_inner (b₂ j) (b₂ k)
          simpa only [real_inner_comm (b₁ _)] using this
        simp_rw [hparseval]
        classical
        rw [Finset.sum_eq_single j]
        · rw [orthonormal_iff_ite.mp b₂.orthonormal j j]; simp
        · intro k _ hkj
          rw [orthonormal_iff_ite.mp b₂.orthonormal j k]
          simp [Ne.symm hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
  | p + 1, x, b₁, b₂, S, T => by
      rw [sum_evalCov_split I M p b₁, sum_evalCov_split I M p b₂]
      have hinner (i : ι₁) := sum_evalCov_eq_sum_evalCov p b₁ b₂ (S (b₁ i)) (T (b₁ i))
      simp_rw [hinner]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      let fS : CovForm I M 0 x := LinearMap.toContinuousLinearMap
        { toFun u := evalCov I M p (S u) (b₂ ∘ γ)
          map_add' u v := by simp [evalCov_add]
          map_smul' c u := by simp [evalCov_smul] }
      let fT : CovForm I M 0 x := LinearMap.toContinuousLinearMap
        { toFun u := evalCov I M p (T u) (b₂ ∘ γ)
          map_add' u v := by simp [evalCov_add]
          map_smul' c u := by simp [evalCov_smul] }
      have h0 := sum_evalCov_eq_sum_evalCov 0 b₁ b₂ fS fT
      have h1 : (∑ α : Fin 1 → ι₁, evalCov I M 0 fS (b₁ ∘ α) * evalCov I M 0 fT (b₁ ∘ α)) =
          ∑ i : ι₁, evalCov I M p (S (b₁ i)) (b₂ ∘ γ) * evalCov I M p (T (b₁ i)) (b₂ ∘ γ) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι₁) _ _ fun _ ↦ by
          change fS (b₁ _) * fT (b₁ _) = _; rfl
      have h2 : (∑ β : Fin 1 → ι₂, evalCov I M 0 fS (b₂ ∘ β) * evalCov I M 0 fT (b₂ ∘ β)) =
          ∑ j : ι₂, evalCov I M p (S (b₂ j)) (b₂ ∘ γ) * evalCov I M p (T (b₂ j)) (b₂ ∘ γ) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι₂) _ _ fun _ ↦ by
          change fS (b₂ _) * fT (b₂ _) = _; rfl
      rw [← h1, h0, h2]

/-- Basis-independent formula for `covFormInner` in any orthonormal basis `b` of `T_x M`. -/
theorem covFormInner_eq_sum {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (S T : CovForm I M p x) :
    covFormInner I M p S T =
      ∑ α : Fin (p + 1) → ι, evalCov I M p S (b ∘ α) * evalCov I M p T (b ∘ α) :=
  sum_evalCov_eq_sum_evalCov I M p (stdOrthonormalBasis ℝ (TangentSpace I x)) b S T

/-- Recursive sum formula for `covFormInner` at rank `p + 1`. -/
theorem covFormInner_succ_eq_sum {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (S T : CovForm I M (p + 1) x) :
    covFormInner I M (p + 1) S T = ∑ i : ι, covFormInner I M p (S (b i)) (T (b i)) := by
  rw [covFormInner_eq_sum I M (p + 1) b]
  simp_rw [covFormInner_eq_sum I M p b]
  exact sum_evalCov_split I M p b S T

/-- Sum formula for `covFormInner` at rank `0` (`(0, 1)`-tensors). -/
theorem covFormInner_zero_eq_sum {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (S T : CovForm I M 0 x) :
    covFormInner I M 0 S T = ∑ i : ι, S (b i) * T (b i) := by
  rw [covFormInner_eq_sum I M 0 b]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ ↦ by simp [evalCov_zero]

/-- At rank `p = 1`, `covFormInner` agrees identically with `bilinTensorInner`. -/
theorem covFormInner_one_eq_bilinTensorInner {x : M} (S T : CovForm I M 1 x) :
    covFormInner I M 1 S T = bilinTensorInner I M S T := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covFormInner_succ_eq_sum I M 0 b, bilinTensorInner_eq_sum I M b]
  exact Finset.sum_congr rfl fun i _ ↦ covFormInner_zero_eq_sum I M b (S (b i)) (T (b i))

/-- At rank `p = 1`, `covFormNormSq` agrees identically with `bilinTensorNormSq`. -/
theorem covFormNormSq_one_eq_bilinTensorNormSq {x : M} (T : CovForm I M 1 x) :
    covFormNormSq I M 1 T = bilinTensorNormSq I M T := by
  rw [covFormNormSq_def, bilinTensorNormSq_def]
  exact covFormInner_one_eq_bilinTensorInner I M T T

theorem covFormInner_comm (p : ℕ) {x : M} (S T : CovForm I M p x) :
    covFormInner I M p S T = covFormInner I M p T S := by
  simp only [covFormInner, mul_comm]

theorem covFormInner_add_left (p : ℕ) {x : M} (S₁ S₂ T : CovForm I M p x) :
    covFormInner I M p (S₁ + S₂) T = covFormInner I M p S₁ T + covFormInner I M p S₂ T := by
  simp only [covFormInner, evalCov_add, add_mul, Finset.sum_add_distrib]

theorem covFormInner_add_right (p : ℕ) {x : M} (S T₁ T₂ : CovForm I M p x) :
    covFormInner I M p S (T₁ + T₂) = covFormInner I M p S T₁ + covFormInner I M p S T₂ := by
  rw [covFormInner_comm, covFormInner_add_left, covFormInner_comm, covFormInner_comm I M p T₂]

theorem covFormInner_sub_left (p : ℕ) {x : M} (S₁ S₂ T : CovForm I M p x) :
    covFormInner I M p (S₁ - S₂) T = covFormInner I M p S₁ T - covFormInner I M p S₂ T := by
  simp only [covFormInner, evalCov_sub, sub_mul, Finset.sum_sub_distrib]

theorem covFormInner_sub_right (p : ℕ) {x : M} (S T₁ T₂ : CovForm I M p x) :
    covFormInner I M p S (T₁ - T₂) = covFormInner I M p S T₁ - covFormInner I M p S T₂ := by
  rw [covFormInner_comm, covFormInner_sub_left, covFormInner_comm, covFormInner_comm I M p T₂]

theorem covFormInner_smul_left (p : ℕ) {x : M} (c : ℝ) (S T : CovForm I M p x) :
    covFormInner I M p (c • S) T = c * covFormInner I M p S T := by
  simp only [covFormInner, evalCov_smul, mul_assoc, Finset.mul_sum]

theorem covFormInner_smul_right (p : ℕ) {x : M} (c : ℝ) (S T : CovForm I M p x) :
    covFormInner I M p S (c • T) = c * covFormInner I M p S T := by
  rw [covFormInner_comm, covFormInner_smul_left, covFormInner_comm]

@[simp] theorem covFormInner_zero_left (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormInner I M p 0 T = 0 := by simp [covFormInner]

@[simp] theorem covFormInner_zero_right (p : ℕ) {x : M} (S : CovForm I M p x) :
    covFormInner I M p S 0 = 0 := by simp [covFormInner]

theorem covFormInner_sum_left {ι : Type*} (s : Finset ι) (p : ℕ) {x : M}
    (f : ι → CovForm I M p x) (T : CovForm I M p x) :
    covFormInner I M p (∑ i ∈ s, f i) T = ∑ i ∈ s, covFormInner I M p (f i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, covFormInner_add_left, ih]

theorem covFormNormSq_nonneg (p : ℕ) {x : M} (T : CovForm I M p x) :
    0 ≤ covFormNormSq I M p T :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

theorem covFormNorm_nonneg (p : ℕ) {x : M} (T : CovForm I M p x) :
    0 ≤ covFormNorm I M p T := Real.sqrt_nonneg _

@[simp] theorem covFormNorm_sq (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNorm I M p T ^ 2 = covFormNormSq I M p T :=
  Real.sq_sqrt (covFormNormSq_nonneg I M p T)

@[simp] theorem covFormNormSq_zero (p : ℕ) {x : M} :
    covFormNormSq I M p (0 : CovForm I M p x) = 0 := by simp [covFormNormSq]

@[simp] theorem covFormNorm_zero (p : ℕ) {x : M} :
    covFormNorm I M p (0 : CovForm I M p x) = 0 := by simp [covFormNorm]

theorem covFormNormSq_smul (p : ℕ) {x : M} (c : ℝ) (T : CovForm I M p x) :
    covFormNormSq I M p (c • T) = c ^ 2 * covFormNormSq I M p T := by
  rw [covFormNormSq_def, covFormNormSq_def, covFormInner_smul_left, covFormInner_smul_right]
  ring

theorem covFormNorm_smul (p : ℕ) {x : M} (c : ℝ) (T : CovForm I M p x) :
    covFormNorm I M p (c • T) = |c| * covFormNorm I M p T := by
  rw [covFormNorm_def, covFormNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    covFormNorm_def]

/-- Cauchy–Schwarz inequality for `covFormInner`. -/
theorem covFormInner_sq_le (p : ℕ) {x : M} (S T : CovForm I M p x) :
    covFormInner I M p S T ^ 2 ≤ covFormNormSq I M p S * covFormNormSq I M p T := by
  simpa only [covFormInner, covFormNormSq, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)) ↦
        evalCov I M p S (fun j ↦ stdOrthonormalBasis ℝ (TangentSpace I x) (α j)))
      (fun α ↦ evalCov I M p T (fun j ↦ stdOrthonormalBasis ℝ (TangentSpace I x) (α j)))

theorem abs_covFormInner_le (p : ℕ) {x : M} (S T : CovForm I M p x) :
    |covFormInner I M p S T| ≤ covFormNorm I M p S * covFormNorm I M p T := by
  rw [← Real.sqrt_sq_eq_abs, covFormNorm_def, covFormNorm_def,
    ← Real.sqrt_mul (covFormNormSq_nonneg I M p S)]
  exact Real.sqrt_le_sqrt (covFormInner_sq_le I M p S T)

theorem covFormNorm_add_le (p : ℕ) {x : M} (S T : CovForm I M p x) :
    covFormNorm I M p (S + T) ≤ covFormNorm I M p S + covFormNorm I M p T := by
  have h1 : covFormNormSq I M p (S + T) ≤ (covFormNorm I M p S + covFormNorm I M p T) ^ 2 := by
    have hcs : covFormInner I M p S T ≤ covFormNorm I M p S * covFormNorm I M p T :=
      (le_abs_self _).trans (abs_covFormInner_le I M p S T)
    rw [covFormNormSq_def, covFormInner_add_left, covFormInner_add_right, covFormInner_add_right,
      covFormInner_comm I M p T S]
    have hS : covFormNorm I M p S ^ 2 = covFormInner I M p S S := by
      rw [covFormNorm_sq, covFormNormSq_def]
    have hT : covFormNorm I M p T ^ 2 = covFormInner I M p T T := by
      rw [covFormNorm_sq, covFormNormSq_def]
    nlinarith
  calc covFormNorm I M p (S + T)
      = Real.sqrt (covFormNormSq I M p (S + T)) := by rw [covFormNorm_def]
    _ ≤ Real.sqrt ((covFormNorm I M p S + covFormNorm I M p T) ^ 2) := Real.sqrt_le_sqrt h1
    _ = covFormNorm I M p S + covFormNorm I M p T :=
        Real.sqrt_sq (add_nonneg (covFormNorm_nonneg I M p S) (covFormNorm_nonneg I M p T))

/-- Pointwise evaluation bound in terms of Frobenius norm:
`|evalCov p T v| ≤ |T|_F * ∏_j ‖v j‖`. -/
theorem abs_evalCov_le_covFormNorm_mul_prod (p : ℕ) {x : M} (T : CovForm I M p x)
    (v : Fin (p + 1) → TangentSpace I x) :
    |evalCov I M p T v| ≤ covFormNorm I M p T * ∏ j : Fin (p + 1), ‖v j‖ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hexp : evalCov I M p T v =
      ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
        evalCov I M p T (b ∘ α) * ∏ j : Fin (p + 1), ⟪b (α j), v j⟫_ℝ := by
    have hml := (toMultilinear I M p T).map_sum_finset
      (fun j i ↦ ⟪b i, v j⟫_ℝ • b i)
      (fun _ ↦ (Finset.univ : Finset (Fin (finrank ℝ (TangentSpace I x)))))
    have hveq : (fun j ↦ ∑ i, ⟪b i, v j⟫_ℝ • b i) = v := funext fun j ↦ b.sum_repr' (v j)
    conv_lhs => rw [← toMultilinear_apply, ← hveq, hml]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    simp [smul_eq_mul, mul_comm, Function.comp_def]
  have hsq : evalCov I M p T v ^ 2 ≤
      covFormNormSq I M p T * (∏ j : Fin (p + 1), ‖v j‖) ^ 2 := by
    rw [hexp]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)) ↦ evalCov I M p T (b ∘ α))
      (fun α ↦ ∏ j : Fin (p + 1), ⟪b (α j), v j⟫_ℝ)
    have hnorm : (∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
        (∏ j : Fin (p + 1), ⟪b (α j), v j⟫_ℝ) ^ 2) = (∏ j : Fin (p + 1), ‖v j‖) ^ 2 := by
      simp_rw [← Finset.prod_pow]
      have hps := Fintype.prod_sum
        (fun (j : Fin (p + 1)) (i : Fin (finrank ℝ (TangentSpace I x))) ↦ ⟪b i, v j⟫_ℝ ^ 2)
      rw [← hps]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have := b.sum_sq_norm_inner_right (v j)
      simpa only [Real.norm_eq_abs, sq_abs] using this
    rw [hnorm] at hcs
    simpa only [covFormNormSq, covFormInner, sq, Function.comp_def] using hcs
  have hprod_nn : 0 ≤ ∏ j : Fin (p + 1), ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq_eq_abs, covFormNorm_def]
  calc Real.sqrt (evalCov I M p T v ^ 2)
      ≤ Real.sqrt (covFormNormSq I M p T * (∏ j, ‖v j‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (covFormNormSq I M p T) * ∏ j, ‖v j‖ := by
        rw [Real.sqrt_mul (covFormNormSq_nonneg I M p T), Real.sqrt_sq hprod_nn]

omit [FiniteDimensional ℝ E] in
theorem covFormOpNorm_nonneg (p : ℕ) {x : M} (T : CovForm I M p x) :
    0 ≤ covFormOpNorm I M p T := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨v, -, rfl⟩
  exact abs_nonneg _

theorem covFormOpNorm_le_iff (p : ℕ) {x : M} (T : CovForm I M p x) {A : ℝ} :
    covFormOpNorm I M p T ≤ A ↔
      ∀ v : Fin (p + 1) → TangentSpace I x, (∀ i, ‖v i‖ ≤ 1) → |evalCov I M p T v| ≤ A := by
  have h0 : evalCov I M p T (fun _ ↦ 0) = 0 := by
    have h := evalCov_update_smul I M p T 0 (fun _ ↦ 0) (0 : ℝ) 0
    have hupd : Function.update (fun _ : Fin (p + 1) ↦ (0 : TangentSpace I x)) 0
        ((0 : ℝ) • (0 : TangentSpace I x)) = fun _ ↦ 0 := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hupd, zero_mul] at h
    exact h
  have hne : {r : ℝ | ∃ v : Fin (p + 1) → TangentSpace I x,
      (∀ i, ‖v i‖ ≤ 1) ∧ r = |evalCov I M p T v|}.Nonempty :=
    ⟨0, fun _ ↦ 0, fun _ ↦ by simp, by rw [h0, abs_zero]⟩
  have hbdd : BddAbove {r : ℝ | ∃ v : Fin (p + 1) → TangentSpace I x,
      (∀ i, ‖v i‖ ≤ 1) ∧ r = |evalCov I M p T v|} := by
    refine ⟨covFormNorm I M p T, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hple : ∏ j : Fin (p + 1), ‖v j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg (v j)) (fun j _ ↦ hv j)
    calc |evalCov I M p T v|
        ≤ covFormNorm I M p T * ∏ j, ‖v j‖ := abs_evalCov_le_covFormNorm_mul_prod I M p T v
      _ ≤ covFormNorm I M p T * 1 := mul_le_mul_of_nonneg_left hple (covFormNorm_nonneg I M p T)
      _ = covFormNorm I M p T := mul_one _
  constructor
  · intro h v hv
    exact (le_csSup hbdd ⟨v, hv, rfl⟩).trans h
  · intro h
    refine csSup_le hne ?_
    rintro r ⟨v, hv, rfl⟩
    exact h v hv

theorem abs_evalCov_le_covFormOpNorm (p : ℕ) {x : M} (T : CovForm I M p x)
    {v : Fin (p + 1) → TangentSpace I x} (hv : ∀ i, ‖v i‖ ≤ 1) :
    |evalCov I M p T v| ≤ covFormOpNorm I M p T :=
  (covFormOpNorm_le_iff I M p T).1 le_rfl v hv

theorem covFormOpNorm_le_covFormNorm (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormOpNorm I M p T ≤ covFormNorm I M p T := by
  rw [covFormOpNorm_le_iff I M p T]
  intro v hv
  have hple : ∏ j : Fin (p + 1), ‖v j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg (v j)) (fun j _ ↦ hv j)
  calc |evalCov I M p T v|
      ≤ covFormNorm I M p T * ∏ j, ‖v j‖ := abs_evalCov_le_covFormNorm_mul_prod I M p T v
    _ ≤ covFormNorm I M p T * 1 := mul_le_mul_of_nonneg_left hple (covFormNorm_nonneg I M p T)
    _ = covFormNorm I M p T := mul_one _

end CovFormMetric

/-! ### 4. Induced Connection, Iterated Covariant Derivative, Curvature, and Bochner Identity -/

section CovFormConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Connection induced on `CovForm I M p` by any connection `cov` on `T M`. -/
def covFormConnOfCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    (p : ℕ) → CovariantDerivative I (CovFormModel E p) (CovForm I M p)
  | 0 => cov.hom (CovariantDerivative.trivial (I := I) ℝ)
  | p + 1 => cov.hom (covFormConnOfCov cov p)

instance instContMDiffCovariantDerivativeCovFormConnOfCov [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    (p : ℕ) → ContMDiffCovariantDerivative (covFormConnOfCov I M cov p) ∞
  | 0 => inferInstanceAs (ContMDiffCovariantDerivative
      (cov.hom (CovariantDerivative.trivial (I := I) ℝ)) ∞)
  | p + 1 =>
    let _ := instContMDiffCovariantDerivativeCovFormConnOfCov cov p
    inferInstanceAs (ContMDiffCovariantDerivative (cov.hom (covFormConnOfCov I M cov p)) ∞)

/-- Evaluation formula for `covFormConnOfCov` at rank `0` (`(0, 1)`-tensors). -/
theorem covFormConnOfCov_zero_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {T : Π x : M, CovForm I M 0 x} {Y : Π x : M, TangentSpace I x} {x : M}
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E 0)) (covFormSection I M 0 T) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) (u : TangentSpace I x) :
    covFormConnOfCov I M cov 0 T x u (Y x) =
      mvfderiv I (fun y ↦ T y (Y y)) x u - T x (cov Y x u) := by
  have h := CovariantDerivative.hom_apply cov (CovariantDerivative.trivial (I := I) ℝ) hT hY u
  simpa only [covFormConnOfCov, CovariantDerivative.trivial_apply] using h

/-- Evaluation formula for `covFormConnOfCov` at rank `p + 1`. -/
theorem covFormConnOfCov_succ_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : ℕ)
    {T : Π x : M, CovForm I M (p + 1) x} {Y : Π x : M, TangentSpace I x} {x : M}
    (hT : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E (p + 1)))
      (covFormSection I M (p + 1) T) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) (u : TangentSpace I x) :
    covFormConnOfCov I M cov (p + 1) T x u (Y x) =
      covFormConnOfCov I M cov p (fun y ↦ T y (Y y)) x u - T x (cov Y x u) :=
  CovariantDerivative.hom_apply cov (covFormConnOfCov I M cov p) hT hY u

/-- Multilinear evaluation formula for the covariant derivative of a `(0, p + 1)`-tensor:
`(∇_u T)(W_0, ..., W_p) = u(T(W_0, ..., W_p)) - ∑_s T(W_0, ..., ∇_u W_s, ..., W_p)`. -/
theorem evalCov_covFormConnOfCov
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    ∀ (p : ℕ) {T : Π x : M, CovForm I M p x} {W : Fin (p + 1) → Π y : M, TangentSpace I y} {x : M},
      MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p)) (covFormSection I M p T) x →
      (∀ i, MDifferentiableAt I I.tangent (T% (W i)) x) →
      ∀ (u : TangentSpace I x),
        evalCov I M p (covFormConnOfCov I M cov p T x u) (fun i ↦ W i x) =
          mvfderiv I (fun y ↦ evalCov I M p (T y) (fun i ↦ W i y)) x u -
            ∑ s : Fin (p + 1),
              evalCov I M p (T x) (Function.update (fun i ↦ W i x) s (cov (W s) x u))
  | 0, T, W, x, hT, hW, u => by
      have h0 := covFormConnOfCov_zero_apply I M cov hT (hW 0) u
      have hsum : ∑ s : Fin 1, evalCov I M 0 (T x)
            (Function.update (fun i : Fin 1 ↦ W i x) s (cov (W s) x u)) =
          T x (cov (W 0) x u) := by
        rw [Fin.sum_univ_one, evalCov_zero, Function.update_self]
      rw [evalCov_zero, hsum]
      simpa only [evalCov_zero] using h0
  | p + 1, T, W, x, hT, hW, u => by
      have hTW0 : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p))
          (covFormSection I M p (fun y ↦ T y (W 0 y))) x :=
        hT.clm_bundle_apply (F₁ := E) (F₂ := CovFormModel E p) (hW 0)
      have htail_eq : Fin.tail (fun i : Fin (p + 2) ↦ W i x) = fun i : Fin (p + 1) ↦ W i.succ x :=
        rfl
      rw [evalCov_succ, covFormConnOfCov_succ_apply I M cov p hT (hW 0) u, evalCov_sub, htail_eq,
        evalCov_covFormConnOfCov cov p hTW0 (fun i ↦ hW i.succ) u]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hupd0 :
          evalCov I M (p + 1) (T x) (Function.update (fun i ↦ W i x) 0 (cov (W 0) x u)) =
            evalCov I M p (T x (cov (W 0) x u)) (fun i ↦ W i.succ x) := by
        rw [evalCov_succ, Function.update_self]
        congr 1
      have hupd_succ (j : Fin (p + 1)) :
          evalCov I M (p + 1) (T x) (Function.update (fun i ↦ W i x) j.succ (cov (W j.succ) x u)) =
            evalCov I M p (T x (W 0 x))
              (Function.update (fun i ↦ W i.succ x) j (cov (W j.succ) x u)) := by
        rw [evalCov_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        congr 1; ext i
        by_cases h : i = j
        · subst h; simp [Fin.tail]
        · change Function.update (fun k ↦ W k x) j.succ (cov (W j.succ) x u) i.succ = _
          rw [Function.update_of_ne h, Function.update_of_ne (by simpa [Fin.succ_inj] using h)]
      simp_rw [hupd0, hupd_succ]
      have hfun : (fun y ↦ evalCov I M p (T y (W 0 y)) (fun i ↦ W i.succ y)) =
          fun y ↦ evalCov I M (p + 1) (T y) (fun i ↦ W i y) := by
        funext y; rw [evalCov_succ]; rfl
      rw [hfun]
      ring

/-- Curvature tensor action of `covFormConnOfCov`:
`(R(a, c) · T)(w_0, ..., w_p) = -∑_s T(w_0, ..., R(a, c) w_s, ..., w_p)`. -/
theorem evalCov_curvatureTensor_covFormConnOfCov [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ∀ (p : ℕ) (x : M) (a c : TangentSpace I x) (T : CovForm I M p x)
      (w : Fin (p + 1) → TangentSpace I x),
      evalCov I M p ((covFormConnOfCov I M cov p).curvatureTensor x a c T) w =
        -∑ s : Fin (p + 1),
          evalCov I M p T (Function.update w s (cov.curvatureTensor x a c (w s)))
  | 0, x, a, c, T, w => by
      have h := CovariantDerivative.curvatureTensor_hom_apply cov
        (CovariantDerivative.trivial (I := I) ℝ) x a c T (w 0)
      have hsum : ∑ s : Fin 1, evalCov I M 0 T
            (Function.update w s (cov.curvatureTensor x a c (w s))) =
          T (cov.curvatureTensor x a c (w 0)) := by
        rw [Fin.sum_univ_one, evalCov_zero, Function.update_self]
      rw [evalCov_zero, hsum]
      change ((cov.hom (CovariantDerivative.trivial (I := I) ℝ)).curvatureTensor x a c T) (w 0) = _
      rw [h]
      simp
  | p + 1, x, a, c, T, w => by
      let _ := instContMDiffCovariantDerivativeCovFormConnOfCov I M cov p
      have h := CovariantDerivative.curvatureTensor_hom_apply cov
        (covFormConnOfCov I M cov p) x a c T (w 0)
      rw [evalCov_succ]
      change evalCov I M p
        (((cov.hom (covFormConnOfCov I M cov p)).curvatureTensor x a c T) (w 0)) (Fin.tail w) = _
      rw [h, evalCov_sub,
        evalCov_curvatureTensor_covFormConnOfCov cov p x a c (T (w 0)) (Fin.tail w)]
      conv_rhs => rw [Fin.sum_univ_succ]
      have hupd0 :
          evalCov I M (p + 1) T (Function.update w 0 (cov.curvatureTensor x a c (w 0))) =
            evalCov I M p (T (cov.curvatureTensor x a c (w 0))) (Fin.tail w) := by
        rw [evalCov_succ, Function.update_self]
        congr 1
      have hupd_succ (j : Fin (p + 1)) :
          evalCov I M (p + 1) T (Function.update w j.succ (cov.curvatureTensor x a c (w j.succ))) =
            evalCov I M p (T (w 0))
              (Function.update (Fin.tail w) j (cov.curvatureTensor x a c (Fin.tail w j))) := by
        rw [evalCov_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        congr 1; ext i
        by_cases h : i = j
        · subst h; simp [Fin.tail]
        · change Function.update w j.succ (cov.curvatureTensor x a c (w j.succ)) i.succ = _
          rw [Function.update_of_ne h, Function.update_of_ne (by simpa [Fin.succ_inj] using h)]
          rfl
      simp_rw [hupd0, hupd_succ]
      ring

/-- First covariant derivative with respect to an arbitrary connection `cov`. -/
def covFormDerivOfCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) : CovForm I M (p + 1) x :=
  covFormConnOfCov I M cov p T x

/-- Iterated `k`-th covariant derivative of a `(0, r + 1)`-tensor with respect to `cov`. -/
def iterCovFormDerivOfCov (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (r : ℕ) :
    (k : ℕ) → (Π x : M, CovForm I M r x) → Π x : M, CovForm I M (r + k) x
  | 0, T => T
  | k + 1, T => covFormDerivOfCov I M cov (r + k) (iterCovFormDerivOfCov cov r k T)

@[simp] theorem iterCovFormDerivOfCov_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (r : ℕ)
    (T : Π x : M, CovForm I M r x) :
    iterCovFormDerivOfCov I M cov r 0 T = T := by rw [iterCovFormDerivOfCov]

@[simp] theorem iterCovFormDerivOfCov_succ
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (r k : ℕ)
    (T : Π x : M, CovForm I M r x) :
    iterCovFormDerivOfCov I M cov r (k + 1) T =
      covFormDerivOfCov I M cov (r + k) (iterCovFormDerivOfCov I M cov r k T) := by
  rw [iterCovFormDerivOfCov]

/-- Smoothness of `covFormDerivOfCov` for a smooth connection and smooth tensor. -/
theorem contMDiff_covFormDerivOfCov [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 1))) ∞
      (covFormSection I M (p + 1) (covFormDerivOfCov I M cov p T)) := by
  let _ := instContMDiffCovariantDerivativeCovFormConnOfCov I M cov p
  exact (TauCeti.Manifold.contMDiff_hom_iff (covFormDerivOfCov I M cov p T)).2 fun Y hY ↦
    (covFormConnOfCov I M cov p).contMDiff_apply hY hT

theorem contMDiff_iterCovFormDerivOfCov [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (r : ℕ) :
    ∀ (k : ℕ) {T : Π x : M, CovForm I M r x},
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E r)) ∞ (covFormSection I M r T) →
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (r + k))) ∞
        (covFormSection I M (r + k) (iterCovFormDerivOfCov I M cov r k T))
  | 0, _, hT => hT
  | k + 1, _, hT =>
      contMDiff_covFormDerivOfCov I M cov (r + k) (contMDiff_iterCovFormDerivOfCov cov r k hT)

/-- Two smooth connections agreeing on all smooth vector fields induce equal covariant derivatives
on `CovForm I M p`. -/
theorem covFormConnOfCov_eq_of_eq_on_contMDiff [T2Space M]
    {cov₁ cov₂ : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (heq : ∀ (Y : Π x : M, TangentSpace I x), CMDiff ∞ (T% Y) →
      ∀ x u, cov₁ Y x u = cov₂ Y x u)
    (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (u : TangentSpace I x) :
    covFormConnOfCov I M cov₁ p T x u = covFormConnOfCov I M cov₂ p T x u := by
  refine covForm_ext I M p fun w ↦ ?_
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w i)
  have hW_eq : (fun i ↦ W i x) = w := funext hWx
  rw [← hW_eq,
    evalCov_covFormConnOfCov I M cov₁ p (hT.mdifferentiableAt (by simp))
      (fun i ↦ (hW i).mdifferentiableAt (by simp)) u,
    evalCov_covFormConnOfCov I M cov₂ p (hT.mdifferentiableAt (by simp))
      (fun i ↦ (hW i).mdifferentiableAt (by simp)) u]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [heq (W s) (hW s) x u]

/-- Finite-sum linearity of `covFormConnOfCov` for smooth `CovForm` sections. -/
theorem covFormConnOfCov_finset_sum [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {ι : Type*} (s : Finset ι) (p : ℕ) {T : ι → Π x : M, CovForm I M p x}
    (hT : ∀ i ∈ s, ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (T i)))
    (x : M) (u : TangentSpace I x) :
    covFormConnOfCov I M cov p (fun y ↦ ∑ i ∈ s, T i y) x u =
      ∑ i ∈ s, covFormConnOfCov I M cov p (T i) x u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      have hz := (covFormConnOfCov I M cov p).isCovariantDerivativeOnUniv.zero (x := x) (by simp)
      exact congrArg (fun L : TangentSpace I x →L[ℝ] CovForm I M p x ↦ L u) hz
  | insert a s ha ih =>
      have ha_md : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p))
          (covFormSection I M p (T a)) x :=
        (hT a (Finset.mem_insert_self a s) x).mdifferentiableAt (by simp)
      have hs_md : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p))
          (covFormSection I M p (fun y ↦ ∑ i ∈ s, T i y)) x :=
        (contMDiff_covForm_finset_sum I M s p
          (fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)) x).mdifferentiableAt (by simp)
      have hadd := (covFormConnOfCov I M cov p).isCovariantDerivativeOnUniv.add ha_md hs_md
      have hfun : (fun y ↦ ∑ i ∈ insert a s, T i y) =
          (fun y ↦ T a y) + (fun y ↦ ∑ i ∈ s, T i y) := by
        funext y; exact Finset.sum_insert ha
      rw [hfun, congrArg (fun L : TangentSpace I x →L[ℝ] CovForm I M p x ↦ L u) hadd,
        add_apply, Finset.sum_insert ha, ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Levi-Civita connection induced on `CovForm I M p`. -/
def covFormConn (p : ℕ) : CovariantDerivative I (CovFormModel E p) (CovForm I M p) :=
  covFormConnOfCov I M (leviCivitaConnection I M) p

theorem covFormConn_def (p : ℕ) :
    covFormConn I M p = covFormConnOfCov I M (leviCivitaConnection I M) p := by
  rw [covFormConn]

/-- First Levi-Civita covariant derivative `∇ T` of a `(0, p + 1)`-tensor. -/
def covFormDeriv (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M) : CovForm I M (p + 1) x :=
  covFormConn I M p T x

/-- Iterated `k`-th Levi-Civita covariant derivative `∇^k T` of a `(0, r + 1)`-tensor. -/
def iterCovFormDeriv (r k : ℕ) (T : Π x : M, CovForm I M r x) :
    Π x : M, CovForm I M (r + k) x :=
  iterCovFormDerivOfCov I M (leviCivitaConnection I M) r k T

theorem covFormDeriv_apply (p : ℕ) (T : Π x : M, CovForm I M p x) (x : M)
    (u : TangentSpace I x) :
    covFormDeriv I M p T x u = covFormConn I M p T x u := by rw [covFormDeriv]

@[simp] theorem iterCovFormDeriv_zero (r : ℕ) (T : Π x : M, CovForm I M r x) :
    iterCovFormDeriv I M r 0 T = T := by rw [iterCovFormDeriv, iterCovFormDerivOfCov_zero]

@[simp] theorem iterCovFormDeriv_succ (r k : ℕ) (T : Π x : M, CovForm I M r x) :
    iterCovFormDeriv I M r (k + 1) T = covFormDeriv I M (r + k) (iterCovFormDeriv I M r k T) := by
  rw [iterCovFormDeriv, iterCovFormDerivOfCov_succ]; rfl

/-- Build an orthonormal basis of `T_y M` from an orthonormal family indexed by `Fin (dim E)`. -/
def covFormOrthonormalBasis {y : M} {v : Fin (finrank ℝ E) → TangentSpace I y}
    (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
  OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp only [Fintype.card_fin]; rfl)).ge

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem covFormOrthonormalBasis_apply {y : M} {v : Fin (finrank ℝ E) → TangentSpace I y}
    (hv : Orthonormal ℝ v) (i : Fin (finrank ℝ E)) :
    covFormOrthonormalBasis I M hv i = v i := by
  rw [covFormOrthonormalBasis]; simp

/-- Helper: cancellation of `∑_j (A(∇_u U_j, U_j) + A(U_j, ∇_u U_j)) = 0` for a bilinear map `A`
and a smooth local orthonormal frame `U`. -/
theorem sum_bilin_orthonormal_conn_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    {x : M} (U : Fin (finrank ℝ E) → Π y : M, TangentSpace I y)
    (horth : Orthonormal ℝ (fun i ↦ U i x))
    (hskew : ∀ (v : TangentSpace I x) (i j : Fin (finrank ℝ E)),
      ⟪U j x, leviCivitaConnection I M (U i) x v⟫_ℝ +
        ⟪U i x, leviCivitaConnection I M (U j) x v⟫_ℝ = 0)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] F) (u : TangentSpace I x) :
    ∑ j : Fin (finrank ℝ E),
      (A (leviCivitaConnection I M (U j) x u) (U j x) +
        A (U j x) (leviCivitaConnection I M (U j) x u)) = 0 := by
  let e := covFormOrthonormalBasis I M horth
  have hex (j : Fin (finrank ℝ E)) : e j = U j x := by simp [e, covFormOrthonormalBasis]
  have h1 (j : Fin (finrank ℝ E)) :
      A (leviCivitaConnection I M (U j) x u) (U j x) =
        ∑ k : Fin (finrank ℝ E),
          ⟪U k x, leviCivitaConnection I M (U j) x u⟫_ℝ • A (U k x) (U j x) := by
    conv_lhs => rw [← e.sum_repr' (leviCivitaConnection I M (U j) x u)]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hex]
  have h2 (j : Fin (finrank ℝ E)) :
      A (U j x) (leviCivitaConnection I M (U j) x u) =
        ∑ k : Fin (finrank ℝ E),
          ⟪U k x, leviCivitaConnection I M (U j) x u⟫_ℝ • A (U j x) (U k x) := by
    conv_lhs => rw [← e.sum_repr' (leviCivitaConnection I M (U j) x u)]
    simp only [map_sum, map_smul, hex]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← add_smul, hskew u j k, zero_smul]

variable [T2Space M]

instance instContMDiffCovariantDerivativeCovFormConn (p : ℕ) :
    ContMDiffCovariantDerivative (covFormConn I M p) ∞ :=
  instContMDiffCovariantDerivativeCovFormConnOfCov I M (leviCivitaConnection I M) p

theorem contMDiff_covFormDeriv (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 1))) ∞
      (covFormSection I M (p + 1) (covFormDeriv I M p T)) :=
  contMDiff_covFormDerivOfCov I M (leviCivitaConnection I M) p hT

theorem contMDiff_iterCovFormDeriv (r k : ℕ) {T : Π x : M, CovForm I M r x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E r)) ∞ (covFormSection I M r T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (r + k))) ∞
      (covFormSection I M (r + k) (iterCovFormDeriv I M r k T)) :=
  contMDiff_iterCovFormDerivOfCov I M (leviCivitaConnection I M) r k hT

/-- Agreement between `covFormDeriv (covFormDeriv T)` and `secondCovariantDerivative`. -/
theorem covFormDeriv_covFormDeriv_eq_secondCovariantDerivative (p : ℕ)
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (u v : TangentSpace I x) :
    covFormDeriv I M (p + 1) (covFormDeriv I M p T) x u v =
      (covFormConn I M p).secondCovariantDerivative (leviCivitaConnection I M) T x u v := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  rw [covFormDeriv_apply, covFormConn,
    covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) p
      ((contMDiff_covFormDeriv I M p hT).mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) u,
    (covFormConn I M p).secondCovariantDerivative_apply (leviCivitaConnection I M) hT x hY u]
  rfl

/-- Existence of globally smooth vector fields `U_i` forming a local orthonormal frame near `x`,
together with skew-symmetry of their connection coefficients at `x`. -/
theorem exists_contMDiff_orthonormal_frame_near (x : M) :
    ∃ (U : Fin (finrank ℝ E) → Π y : M, TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (U i))) ∧
      (∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ U i y)) ∧
      (∀ (v : TangentSpace I x) (i j : Fin (finrank ℝ E)),
        ⟪U j x, leviCivitaConnection I M (U i) x v⟫_ℝ +
          ⟪U i x, leviCivitaConnection I M (U j) x v⟫_ℝ = 0) := by
  classical
  obtain ⟨W, hW, hxW, u, hframe, horth⟩ :=
    exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := fun y : M ↦ TangentSpace I y)
      (n := ∞) (x₀ := x)
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hW.mem_nhds hxW)
  let U (i : Fin (finrank ℝ E)) : Π y : M, TangentSpace I y := (ρ : M → ℝ) • u i
  have hU (i : Fin (finrank ℝ E)) : CMDiff ∞ (T% (U i)) :=
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hW hρ_supp (hframe.contMDiffOn i)
  have hU_orth : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ U i y) := by
    filter_upwards [hW.mem_nhds hxW, ρ.eventuallyEq_one] with y hyW hρy
    have hfun : (fun i ↦ U i y) = fun i ↦ u i y := funext fun i ↦ by
      change ρ y • u i y = u i y; rw [show ρ y = 1 from hρy, one_smul]
    rw [hfun]; exact horth y hyW
  refine ⟨U, hU, hU_orth, fun v i j ↦ ?_⟩
  have hconst : (fun y ↦ ⟪U i y, U j y⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ if i = j then (1 : ℝ) else 0 := by
    filter_upwards [hU_orth] with y hy
    exact orthonormal_iff_ite.mp hy i j
  have h0 : mvfderiv I (fun y ↦ ⟪U i y, U j y⟫_ℝ) x v = 0 := by
    rw [hconst.mvfderiv_eq, mvfderiv_const]; rfl
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (extend E v)
    ((hU i x).mdifferentiableAt (by simp)) ((hU j x).mdifferentiableAt (by simp))
  simp only [extend_apply_self] at hmc
  rw [h0, real_inner_comm (U j x) (leviCivitaConnection I M (U i) x v)] at hmc
  linarith

/-- Smoothness of `y ↦ covFormInner I M p (S y) (T y)` for smooth `(0, p + 1)`-tensors. -/
theorem contMDiff_covFormInner (p : ℕ) {S T : Π x : M, CovForm I M p x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ covFormInner I M p (S y) (T y)) := by
  intro x
  obtain ⟨U, hU, hU_orth, -⟩ := exists_contMDiff_orthonormal_frame_near I M x
  have hS_sm (α : Fin (p + 1) → Fin (finrank ℝ E)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (S y) (fun j ↦ U (α j) y)) :=
    (contMDiff_covForm_iff I M p).1 hS (fun j ↦ U (α j)) (fun j ↦ hU (α j))
  have hT_sm (α : Fin (p + 1) → Fin (finrank ℝ E)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (T y) (fun j ↦ U (α j) y)) :=
    (contMDiff_covForm_iff I M p).1 hT (fun j ↦ U (α j)) (fun j ↦ hU (α j))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ α : Fin (p + 1) → Fin (finrank ℝ E),
        evalCov I M p (S y) (fun j ↦ U (α j) y) *
          evalCov I M p (T y) (fun j ↦ U (α j) y)) x :=
    ContMDiffAt.sum fun α _ ↦ ((hS_sm α).contMDiffAt).mul ((hT_sm α).contMDiffAt)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU_orth] with y hy
  rw [covFormInner_eq_sum I M p (covFormOrthonormalBasis I M hy)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have harg : (covFormOrthonormalBasis I M hy ∘ α) = fun j ↦ U (α j) y := by
    ext j; simp [covFormOrthonormalBasis]
  rw [harg]

theorem contMDiff_covFormNormSq (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ covFormNormSq I M p (T y)) :=
  contMDiff_covFormInner I M p hT hT

end CovFormConnection

end TauCeti.Manifold
