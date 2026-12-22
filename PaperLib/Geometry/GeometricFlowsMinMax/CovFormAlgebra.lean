module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovForm

import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Parallel-Compatible Covariant Tensor Algebra

Building on `CovForm`, this module develops the parallel-compatible covariant tensor algebra needed
for Hamilton's `A * B` tensor formalism and Shi-type derivative bounds:

1. **Index permutation (`permCov`)**: `liftPermZero`, `permCov`, `evalCov_permCov`,
   `covFormNormSq_permCov`, `covFormNorm_permCov`, `contMDiff_permCov`, `covFormDeriv_permCov`.
2. **Tensor product (`prodCov`)**: `prodCov`, `evalCov_prodCov`, `covFormNormSq_prodCov`,
   `covFormNorm_prodCov`, `contMDiff_prodCov`, `prodDerivRightPerm`, and the exact Leibniz rule
   `covFormDeriv_prodCov`.
3. **Metric product (`metricProdCov`)**: `metricCovForm`, `metricProdCov`,
   `covFormNormSq_metricProdCov`, `contMDiff_metricProdCov`, `cycleThreePerm`, and
   `covFormDeriv_metricProdCov` (`∇ (g ⊗ T) = perm (g ⊗ ∇ T)`).
4. **Metric contraction (`traceCov`)**: `traceCov`, `traceCov_eq_sum`, `evalCov_traceCov`,
   `covFormNormSq_traceCov_le`, `covFormNorm_traceCov_le`, `contMDiff_traceCov`, and
   `covFormDeriv_traceCov`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

section CovFormAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- Lift a permutation `σ` of `Fin (p + 1)` to `Fin (p + 2)` fixing slot `0`. -/
def liftPermZero {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) : Equiv.Perm (Fin (p + 2)) where
  toFun k := Fin.cases 0 (fun j ↦ (σ j).succ) k
  invFun k := Fin.cases 0 (fun j ↦ (σ.symm j).succ) k
  left_inv k := Fin.cases rfl (fun j ↦ by simp) k
  right_inv k := Fin.cases rfl (fun j ↦ by simp) k

@[simp] theorem liftPermZero_zero {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) :
    liftPermZero σ 0 = 0 := by rw [liftPermZero]; rfl

@[simp] theorem liftPermZero_succ {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) (i : Fin (p + 1)) :
    liftPermZero σ i.succ = (σ i).succ := by rw [liftPermZero]; rfl

@[simp] theorem liftPermZero_symm_zero {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) :
    (liftPermZero σ).symm 0 = 0 := by rw [liftPermZero]; rfl

@[simp] theorem liftPermZero_symm_succ {p : ℕ} (σ : Equiv.Perm (Fin (p + 1))) (i : Fin (p + 1)) :
    (liftPermZero σ).symm i.succ = (σ.symm i).succ := by rw [liftPermZero]; rfl

/-- Permute the `(p + 1)` slots of a `CovForm I M p x` by `σ : Equiv.Perm (Fin (p + 1))`:
`evalCov p (permCov p σ T) v = evalCov p T (v ∘ σ)`. -/
def permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) {x : M} (T : CovForm I M p x) :
    CovForm I M p x :=
  ofMultilinear I M p ((toMultilinear I M p T).domDomCongr σ)

@[simp] theorem evalCov_permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) {x : M}
    (T : CovForm I M p x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (permCov I M p σ T) v = evalCov I M p T (v ∘ σ) := by
  rw [permCov, evalCov_ofMultilinear, MultilinearMap.domDomCongr_apply, toMultilinear_apply]
  rfl

/-- Cast the rank of a `CovForm` along a propositional equality `h : p = q`. -/
def covFormCast {p q : ℕ} (h : p = q) {x : M} (T : CovForm I M p x) : CovForm I M q x :=
  h ▸ T

omit [FiniteDimensional ℝ E] in
@[simp] theorem evalCov_covFormCast {p q : ℕ} (h : p = q) {x : M} (T : CovForm I M p x)
    (v : Fin (q + 1) → TangentSpace I x) :
    evalCov I M q (covFormCast I M h T) v =
      evalCov I M p T (fun i ↦ v (Fin.cast (by omega) i)) := by
  subst h; rfl

/-- Tensor product of `S : CovForm I M a x` and `T : CovForm I M b x`, producing a
`CovForm I M (a + b + 1) x` of rank `(a + 1) + (b + 1) = (a + b + 1) + 1`. -/
def prodCov (a b : ℕ) {x : M} (S : CovForm I M a x) (T : CovForm I M b x) :
    CovForm I M (a + b + 1) x :=
  ofMultilinear I M (a + b + 1)
    { toFun v :=
        evalCov I M a S (fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i)) *
          evalCov I M b T (fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩)
      map_update_add' := fun v k u₁ u₂ ↦ by
        by_cases hk : k.val < a + 1
        · have hT (u : TangentSpace I x) :
              (fun j : Fin (b + 1) ↦ Function.update v k u ⟨a + 1 + j.val, by omega⟩) =
                fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩ := by
            ext j
            exact Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
          have hS (u : TangentSpace I x) :
              (fun i : Fin (a + 1) ↦ Function.update v k u (Fin.castLE (by omega) i)) =
                Function.update (fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i))
                  ⟨k.val, hk⟩ u := by
            ext i
            by_cases h : i.val = k.val
            · have hi : i = ⟨k.val, hk⟩ := Fin.ext h
              have heq : Fin.castLE (by omega) i = k := Fin.ext h
              rw [heq, hi, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc)),
                Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc))]
          simp only [hT, hS, evalCov_update_add, add_mul]
        · have hk' : k.val - (a + 1) < b + 1 := by omega
          have hS (u : TangentSpace I x) :
              (fun i : Fin (a + 1) ↦ Function.update v k u (Fin.castLE (by omega) i)) =
                fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i) := by
            ext i
            exact Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
          have hT (u : TangentSpace I x) :
              (fun j : Fin (b + 1) ↦ Function.update v k u ⟨a + 1 + j.val, by omega⟩) =
                Function.update (fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩)
                  ⟨k.val - (a + 1), hk'⟩ u := by
            ext j
            by_cases h : j.val = k.val - (a + 1)
            · have hj : j = ⟨k.val - (a + 1), hk'⟩ := Fin.ext h
              have heq : (⟨a + 1 + j.val, by omega⟩ : Fin (a + b + 2)) = k :=
                Fin.ext (by dsimp; omega)
              rw [heq, hj, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne
                  (fun hc ↦ h (by have := congrArg Fin.val hc; dsimp at this; omega)),
                Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc))]
          simp only [hS, hT, evalCov_update_add, mul_add]
      map_update_smul' := fun v k c u ↦ by
        by_cases hk : k.val < a + 1
        · have hT (w : TangentSpace I x) :
              (fun j : Fin (b + 1) ↦ Function.update v k w ⟨a + 1 + j.val, by omega⟩) =
                fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩ := by
            ext j
            exact Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
          have hS (w : TangentSpace I x) :
              (fun i : Fin (a + 1) ↦ Function.update v k w (Fin.castLE (by omega) i)) =
                Function.update (fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i))
                  ⟨k.val, hk⟩ w := by
            ext i
            by_cases h : i.val = k.val
            · have hi : i = ⟨k.val, hk⟩ := Fin.ext h
              have heq : Fin.castLE (by omega) i = k := Fin.ext h
              rw [heq, hi, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc)),
                Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc))]
          simp only [hT, hS, evalCov_update_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
        · have hk' : k.val - (a + 1) < b + 1 := by omega
          have hS (w : TangentSpace I x) :
              (fun i : Fin (a + 1) ↦ Function.update v k w (Fin.castLE (by omega) i)) =
                fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i) := by
            ext i
            exact Function.update_of_ne
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) _ _
          have hT (w : TangentSpace I x) :
              (fun j : Fin (b + 1) ↦ Function.update v k w ⟨a + 1 + j.val, by omega⟩) =
                Function.update (fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩)
                  ⟨k.val - (a + 1), hk'⟩ w := by
            ext j
            by_cases h : j.val = k.val - (a + 1)
            · have hj : j = ⟨k.val - (a + 1), hk'⟩ := Fin.ext h
              have heq : (⟨a + 1 + j.val, by omega⟩ : Fin (a + b + 2)) = k :=
                Fin.ext (by dsimp; omega)
              rw [heq, hj, Function.update_self, Function.update_self]
            · rw [Function.update_of_ne
                  (fun hc ↦ h (by have := congrArg Fin.val hc; dsimp at this; omega)),
                Function.update_of_ne (fun hc ↦ h (congrArg Fin.val hc))]
          simp only [hS, hT, evalCov_update_smul, smul_eq_mul, RingHom.id_apply]; ring }

theorem evalCov_prodCov (a b : ℕ) {x : M} (S : CovForm I M a x) (T : CovForm I M b x)
    (v : Fin (a + b + 2) → TangentSpace I x) :
    evalCov I M (a + b + 1) (prodCov I M a b S T) v =
      evalCov I M a S (fun i : Fin (a + 1) ↦ v (Fin.castLE (by omega) i)) *
        evalCov I M b T (fun j : Fin (b + 1) ↦ v ⟨a + 1 + j.val, by omega⟩) := by
  rw [prodCov, evalCov_ofMultilinear]
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian metric tensor `g` as a `CovForm I M 1 x`. -/
def metricCovForm (x : M) : CovForm I M 1 x :=
  LinearMap.toContinuousLinearMap
    { toFun u := innerSL ℝ u
      map_add' u v := ContinuousLinearMap.ext fun w ↦ inner_add_left u v w
      map_smul' c u := ContinuousLinearMap.ext fun w ↦ inner_smul_left u w c }

theorem evalCov_metricCovForm {x : M} (v : Fin 2 → TangentSpace I x) :
    evalCov I M 1 (metricCovForm I M x) v = ⟪v 0, v 1⟫_ℝ := by
  rw [evalCov_succ, evalCov_zero, metricCovForm]
  rfl

/-- Tensor product with the metric: `(g ⊗ T)(u, v, w_0, ..., w_p) = ⟪u, v⟫ T(w_0, ..., w_p)`. -/
def metricProdCov (p : ℕ) {x : M} (T : CovForm I M p x) : CovForm I M (p + 2) x :=
  ofMultilinear I M (p + 2)
    { toFun v := ⟪v 0, v 1⟫_ℝ * evalCov I M p T (fun i : Fin (p + 1) ↦ v i.succ.succ)
      map_update_add' := fun v k u₁ u₂ ↦ by
        refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun j ↦ ?_) k') k
        · have ht (u : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v 0 u i.succ.succ) =
                fun i ↦ v i.succ.succ := by
            ext i; exact Function.update_of_ne (Fin.succ_ne_zero _) _ _
          have h1 (u : TangentSpace I x) : Function.update v 0 u 1 = v 1 :=
            Function.update_of_ne (Fin.succ_ne_zero (0 : Fin (p + 2))) _ _
          simp only [Function.update_self, h1, ht, inner_add_left, add_mul]
        · have ht (u : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v (Fin.succ 0) u i.succ.succ) =
                fun i ↦ v i.succ.succ := by
            ext i
            exact Function.update_of_ne
              (fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)) _ _
          have h0 (u : TangentSpace I x) : Function.update v (Fin.succ 0) u 0 = v 0 :=
            Function.update_of_ne (Fin.succ_ne_zero 0).symm _ _
          have h1 (u : TangentSpace I x) : Function.update v (Fin.succ 0) u 1 = u :=
            Function.update_self (Fin.succ 0) u v
          simp only [h0, h1, ht, inner_add_right, add_mul]
        · have h0 (u : TangentSpace I x) : Function.update v j.succ.succ u 0 = v 0 :=
            Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
          have h1 (u : TangentSpace I x) : Function.update v j.succ.succ u 1 = v 1 :=
            Function.update_of_ne
              (fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h).symm) _ _
          have ht (u : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v j.succ.succ u i.succ.succ) =
                Function.update (fun i ↦ v i.succ.succ) j u := by
            ext i
            by_cases hij : i = j
            · subst hij; simp
            · rw [Function.update_of_ne hij,
                Function.update_of_ne
                  (fun h ↦ hij (Fin.succ_injective _ (Fin.succ_injective _ h)))]
          simp only [h0, h1, ht, evalCov_update_add, mul_add]
      map_update_smul' := fun v k c u ↦ by
        refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun j ↦ ?_) k') k
        · have ht (w : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v 0 w i.succ.succ) =
                fun i ↦ v i.succ.succ := by
            ext i; exact Function.update_of_ne (Fin.succ_ne_zero _) _ _
          have h1 (w : TangentSpace I x) : Function.update v 0 w 1 = v 1 :=
            Function.update_of_ne (Fin.succ_ne_zero (0 : Fin (p + 2))) _ _
          simp only [Function.update_self, h1, ht, inner_smul_left, RCLike.conj_to_real,
            smul_eq_mul, RingHom.id_apply, mul_assoc]
        · have ht (w : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v (Fin.succ 0) w i.succ.succ) =
                fun i ↦ v i.succ.succ := by
            ext i
            exact Function.update_of_ne
              (fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)) _ _
          have h0 (w : TangentSpace I x) : Function.update v (Fin.succ 0) w 0 = v 0 :=
            Function.update_of_ne (Fin.succ_ne_zero 0).symm _ _
          have h1 (w : TangentSpace I x) : Function.update v (Fin.succ 0) w 1 = w :=
            Function.update_self (Fin.succ 0) w v
          simp only [h0, h1, ht, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring
        · have h0 (w : TangentSpace I x) : Function.update v j.succ.succ w 0 = v 0 :=
            Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
          have h1 (w : TangentSpace I x) : Function.update v j.succ.succ w 1 = v 1 :=
            Function.update_of_ne
              (fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h).symm) _ _
          have ht (w : TangentSpace I x) :
              (fun i : Fin (p + 1) ↦ Function.update v j.succ.succ w i.succ.succ) =
                Function.update (fun i ↦ v i.succ.succ) j w := by
            ext i
            by_cases hij : i = j
            · subst hij; simp
            · rw [Function.update_of_ne hij,
                Function.update_of_ne
                  (fun h ↦ hij (Fin.succ_injective _ (Fin.succ_injective _ h)))]
          simp only [h0, h1, ht, evalCov_update_smul, smul_eq_mul, RingHom.id_apply]; ring }

theorem evalCov_metricProdCov (p : ℕ) {x : M} (T : CovForm I M p x)
    (v : Fin (p + 3) → TangentSpace I x) :
    evalCov I M (p + 2) (metricProdCov I M p T) v =
      ⟪v 0, v 1⟫_ℝ * evalCov I M p T (fun i : Fin (p + 1) ↦ v i.succ.succ) := by
  rw [metricProdCov, evalCov_ofMultilinear]
  rfl

/-- Contraction (metric trace) of the first two slots of a `(0, p + 3)`-tensor:
`(traceCov p T)(w_0, ..., w_p) = ∑_i T(e_i, e_i, w_0, ..., w_p)`. -/
def traceCov (p : ℕ) {x : M} (T : CovForm I M (p + 2) x) : CovForm I M p x :=
  ∑ i : Fin (finrank ℝ (TangentSpace I x)),
    T (stdOrthonormalBasis ℝ (TangentSpace I x) i) (stdOrthonormalBasis ℝ (TangentSpace I x) i)

/-- Basis-independent formula for `traceCov`. -/
theorem traceCov_eq_sum {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (T : CovForm I M (p + 2) x) :
    traceCov I M p T = ∑ i : ι, T (b i) (b i) := by
  have h1 := LinearMap.BilinMap.metricTrace_eq_sum T.toLinearMap₁₂
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  have h2 := LinearMap.BilinMap.metricTrace_eq_sum T.toLinearMap₁₂ b
  exact h1.symm.trans h2

theorem evalCov_traceCov {ι : Type*} [Fintype ι] (p : ℕ) {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (T : CovForm I M (p + 2) x)
    (w : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (traceCov I M p T) w = ∑ i : ι, evalCov I M p (T (b i) (b i)) w := by
  rw [traceCov_eq_sum I M p b T, evalCov_sum]

/-- Permuting slots preserves the Frobenius norm squared. -/
theorem covFormNormSq_permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) {x : M}
    (T : CovForm I M p x) :
    covFormNormSq I M p (permCov I M p σ T) = covFormNormSq I M p T := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covFormNormSq_def, covFormNormSq_def, covFormInner_eq_sum I M p b,
    covFormInner_eq_sum I M p b]
  let e : (Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x))) ≃
      (Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x))) :=
    Equiv.arrowCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun α ↦ ?_
  simp only [evalCov_permCov]
  have h : (b ∘ α) ∘ σ = b ∘ e α := by ext i; rfl
  rw [h]

theorem covFormNorm_permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1))) {x : M}
    (T : CovForm I M p x) :
    covFormNorm I M p (permCov I M p σ T) = covFormNorm I M p T := by
  rw [covFormNorm_def, covFormNorm_def, covFormNormSq_permCov]

/-- Multiplicativity of Frobenius norm squared under tensor product:
`|S ⊗ T|² = |S|² · |T|²`. -/
theorem covFormNormSq_prodCov (a b : ℕ) {x : M} (S : CovForm I M a x) (T : CovForm I M b x) :
    covFormNormSq I M (a + b + 1) (prodCov I M a b S T) =
      covFormNormSq I M a S * covFormNormSq I M b T := by
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp_rw [covFormNormSq_def]
  rw [covFormInner_eq_sum I M (a + b + 1) e, covFormInner_eq_sum I M a e,
    covFormInner_eq_sum I M b e, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let splitEquiv : (Fin (a + b + 2) → Fin (finrank ℝ (TangentSpace I x))) ≃
      ((Fin (a + 1) → Fin (finrank ℝ (TangentSpace I x))) ×
        (Fin (b + 1) → Fin (finrank ℝ (TangentSpace I x)))) :=
    { toFun α := (fun i ↦ α (Fin.castLE (by omega) i), fun j ↦ α ⟨a + 1 + j.val, by omega⟩)
      invFun q k :=
        if hk : k.val < a + 1 then q.1 ⟨k.val, hk⟩ else q.2 ⟨k.val - (a + 1), by omega⟩
      left_inv α := by
        ext k; by_cases hk : k.val < a + 1
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          have h : (⟨a + 1 + (k.val - (a + 1)), by omega⟩ : Fin (a + b + 2)) = k :=
            Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk))
          rw [h]
      right_inv q := by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (a + 1 + i.val < a + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          have h : (⟨a + 1 + i.val - (a + 1), by omega⟩ : Fin (b + 1)) = i :=
            Fin.ext (Nat.add_sub_cancel_left (a + 1) i.val)
          rw [h] }
  refine Fintype.sum_equiv splitEquiv _ _ fun α ↦ ?_
  simp only [splitEquiv, Equiv.coe_fn_mk, evalCov_prodCov, Function.comp_def]
  ring

theorem covFormNorm_prodCov (a b : ℕ) {x : M} (S : CovForm I M a x) (T : CovForm I M b x) :
    covFormNorm I M (a + b + 1) (prodCov I M a b S T) =
      covFormNorm I M a S * covFormNorm I M b T := by
  rw [covFormNorm_def, covFormNorm_def, covFormNorm_def, covFormNormSq_prodCov,
    Real.sqrt_mul (covFormNormSq_nonneg I M a S)]

/-- Norm squared of `g ⊗ T`: `|g ⊗ T|² = dim(M) · |T|²`. -/
theorem covFormNormSq_metricProdCov (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNormSq I M (p + 2) (metricProdCov I M p T) =
      (finrank ℝ E : ℝ) * covFormNormSq I M p T := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp_rw [covFormNormSq_def]
  rw [covFormInner_succ_eq_sum I M (p + 1) b]
  have h1 (i : Fin (finrank ℝ (TangentSpace I x))) :
      covFormInner I M (p + 1) (metricProdCov I M p T (b i)) (metricProdCov I M p T (b i)) =
        ∑ j, covFormInner I M p (metricProdCov I M p T (b i) (b j))
          (metricProdCov I M p T (b i) (b j)) :=
    covFormInner_succ_eq_sum I M p b _ _
  simp_rw [h1]
  have h2 (i j : Fin (finrank ℝ (TangentSpace I x))) :
      metricProdCov I M p T (b i) (b j) = ⟪b i, b j⟫_ℝ • T := by
    refine covForm_ext I M p fun w ↦ ?_
    have := evalCov_metricProdCov I M p T (Fin.cons (b i) (Fin.cons (b j) w))
    simpa [evalCov_succ, evalCov_smul] using this
  simp_rw [h2, covFormInner_smul_left, covFormInner_smul_right]
  have hinner (i : Fin (finrank ℝ (TangentSpace I x))) :
      ∑ j, ⟪b i, b j⟫_ℝ * (⟪b i, b j⟫_ℝ * covFormInner I M p T T) =
        covFormInner I M p T T := by
    classical
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp b.orthonormal i i]; simp
    · intro j _ hji
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem covFormNorm_metricProdCov (p : ℕ) {x : M} (T : CovForm I M p x) :
    covFormNorm I M (p + 2) (metricProdCov I M p T) =
      Real.sqrt (finrank ℝ E : ℝ) * covFormNorm I M p T := by
  rw [covFormNorm_def, covFormNorm_def, covFormNormSq_metricProdCov,
    Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Contraction norm bound: `|traceCov p T|² ≤ dim(M) · |T|²`. -/
theorem covFormNormSq_traceCov_le (p : ℕ) {x : M} (T : CovForm I M (p + 2) x) :
    covFormNormSq I M p (traceCov I M p T) ≤
      (finrank ℝ E : ℝ) * covFormNormSq I M (p + 2) T := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  simp_rw [covFormNormSq_def]
  rw [covFormInner_eq_sum I M p b, covFormInner_succ_eq_sum I M (p + 1) b]
  simp_rw [evalCov_traceCov I M p b T, covFormInner_succ_eq_sum I M p b,
    covFormInner_eq_sum I M p b]
  have hswap : (∑ i, ∑ j, ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
      evalCov I M p (T (b i) (b j)) (b ∘ α) * evalCov I M p (T (b i) (b j)) (b ∘ α)) =
      ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
        ∑ i, ∑ j, evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2 := by
    simp_rw [← sq]
    have hstep : ∀ i, (∑ j, ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
        evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2) =
        ∑ α : Fin (p + 1) → Fin (finrank ℝ (TangentSpace I x)),
          ∑ j, evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2 :=
      fun i ↦ Finset.sum_comm
    simp_rw [hstep]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (finrank ℝ (TangentSpace I x)) ↦ (1 : ℝ))
    (fun i ↦ evalCov I M p (T (b i) (b i)) (b ∘ α))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  have hdiag : ∑ i, evalCov I M p (T (b i) (b i)) (b ∘ α) ^ 2 ≤
      ∑ i, ∑ j, evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦
      Finset.single_le_sum (f := fun j ↦ evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hdim : (finrank ℝ (TangentSpace I x) : ℝ) = (finrank ℝ E : ℝ) := rfl
  rw [← sq]
  calc (∑ i, evalCov I M p (T (b i) (b i)) (b ∘ α)) ^ 2
      ≤ (finrank ℝ (TangentSpace I x) : ℝ) *
          ∑ i, evalCov I M p (T (b i) (b i)) (b ∘ α) ^ 2 := hcs
    _ = (finrank ℝ E : ℝ) * ∑ i, evalCov I M p (T (b i) (b i)) (b ∘ α) ^ 2 := by rw [hdim]
    _ ≤ (finrank ℝ E : ℝ) * ∑ i, ∑ j, evalCov I M p (T (b i) (b j)) (b ∘ α) ^ 2 :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

theorem covFormNorm_traceCov_le (p : ℕ) {x : M} (T : CovForm I M (p + 2) x) :
    covFormNorm I M p (traceCov I M p T) ≤
      Real.sqrt (finrank ℝ E : ℝ) * covFormNorm I M (p + 2) T := by
  rw [covFormNorm_def, covFormNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (covFormNormSq_traceCov_le I M p T)

variable [IsManifold I ∞ M] [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of `permCov`. -/
theorem contMDiff_permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1)))
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ permCov I M p σ (T x))) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have heq : (fun y ↦ evalCov I M p (permCov I M p σ (T y)) (fun i ↦ W i y)) =
      fun y ↦ evalCov I M p (T y) (fun i ↦ W (σ i) y) := by
    funext y; simp [evalCov_permCov, Function.comp_def]
  rw [heq]
  exact (contMDiff_covForm_iff I M p).1 hT (fun i ↦ W (σ i)) (fun i ↦ hW (σ i))

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of `prodCov`. -/
theorem contMDiff_prodCov (a b : ℕ) {S : Π x : M, CovForm I M a x} {T : Π x : M, CovForm I M b x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E a)) ∞ (covFormSection I M a S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E b)) ∞ (covFormSection I M b T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (a + b + 1))) ∞
      (covFormSection I M (a + b + 1) (fun x ↦ prodCov I M a b (S x) (T x))) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have heq : (fun y ↦ evalCov I M (a + b + 1) (prodCov I M a b (S y) (T y)) (fun i ↦ W i y)) =
      fun y ↦
        evalCov I M a (S y) (fun i : Fin (a + 1) ↦ W (Fin.castLE (by omega) i) y) *
          evalCov I M b (T y) (fun j : Fin (b + 1) ↦ W ⟨a + 1 + j.val, by omega⟩ y) := by
    funext y; exact evalCov_prodCov I M a b (S y) (T y) _
  rw [heq]
  exact ((contMDiff_covForm_iff I M a).1 hS _ (fun i ↦ hW _)).mul
    ((contMDiff_covForm_iff I M b).1 hT _ (fun j ↦ hW _))

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Smoothness of `y ↦ ⟪X y, Y y⟫_ℝ` for smooth tangent vector fields. -/
theorem contMDiff_inner_tangent {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪X y, Y y⟫_ℝ) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hX hY

/-- Smoothness of `metricProdCov`. -/
theorem contMDiff_metricProdCov (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞
      (covFormSection I M (p + 2) (fun x ↦ metricProdCov I M p (T x))) := by
  rw [contMDiff_covForm_iff]
  intro W hW
  have heq : (fun y ↦ evalCov I M (p + 2) (metricProdCov I M p (T y)) (fun i ↦ W i y)) =
      fun y ↦ ⟪W 0 y, W 1 y⟫_ℝ * evalCov I M p (T y) (fun i : Fin (p + 1) ↦ W i.succ.succ y) := by
    funext y; exact evalCov_metricProdCov I M p (T y) _
  rw [heq]
  exact (contMDiff_inner_tangent I M (hW 0) (hW 1)).mul
    ((contMDiff_covForm_iff I M p).1 hT (fun i ↦ W i.succ.succ) (fun i ↦ hW i.succ.succ))

/-- Smoothness of `traceCov`. -/
theorem contMDiff_traceCov (p : ℕ) {T : Π x : M, CovForm I M (p + 2) x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞ (covFormSection I M (p + 2) T)) :
    ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun x ↦ traceCov I M p (T x))) := by
  intro x
  obtain ⟨U, hU, hU_orth, -⟩ := exists_contMDiff_orthonormal_frame_near I M x
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ ∑ j : Fin (finrank ℝ E), T y (U j y) (U j y))) :=
    contMDiff_covForm_finset_sum I M Finset.univ p fun j _ ↦
      (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ T y (U j y))).1
        ((TauCeti.Manifold.contMDiff_hom_iff T).1 hT (U j) (hU j)) (U j) (hU j)
  refine hsum.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU_orth] with y hy
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change traceCov I M p (T y) = ∑ j, T y (U j y) (U j y)
  rw [traceCov_eq_sum I M p (covFormOrthonormalBasis I M hy)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covFormOrthonormalBasis_apply]

/-- `∇` commutes with slot permutations: `∇ (permCov σ T) = permCov (liftPermZero σ) (∇ T)`. -/
theorem covFormDeriv_permCov (p : ℕ) (σ : Equiv.Perm (Fin (p + 1)))
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    covFormDeriv I M p (fun y ↦ permCov I M p σ (T y)) x =
      permCov I M (p + 1) (liftPermZero σ) (covFormDeriv I M p T x) := by
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  choose W hW hWx using fun i : Fin (p + 1) ↦ exists_contMDiff_section_eq I E ∞ (w i.succ)
  have hW_eq : (fun i : Fin (p + 1) ↦ W i x) = Fin.tail w := funext hWx
  rw [evalCov_permCov, evalCov_succ, evalCov_succ, covFormDeriv_apply, covFormDeriv_apply,
    covFormConn_def, ← hW_eq]
  have hperm_sm := contMDiff_permCov I M p σ hT
  rw [evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
      ((hperm_sm x).mdifferentiableAt (by simp))
      (fun i ↦ (hW i x).mdifferentiableAt (by simp)) (w 0)]
  have hfun : (fun y ↦ evalCov I M p (permCov I M p σ (T y)) (fun i ↦ W i y)) =
      fun y ↦ evalCov I M p (T y) (fun i ↦ W (σ i) y) := by
    funext y; simp [evalCov_permCov, Function.comp_def]
  have htail_perm : Fin.tail (w ∘ liftPermZero σ) = fun i ↦ W (σ i) x := by
    ext i; simp [Fin.tail, hWx]
  rw [hfun, Function.comp_apply, liftPermZero_zero, htail_perm,
    evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
      ((hT x).mdifferentiableAt (by simp))
      (fun i ↦ (hW (σ i) x).mdifferentiableAt (by simp)) (w 0)]
  congr 1
  refine Fintype.sum_equiv σ.symm _ _ fun s ↦ ?_
  rw [evalCov_permCov]
  congr 1; ext i
  by_cases hi : i = σ.symm s
  · subst hi; simp
  · have hne : σ i ≠ s := fun h ↦ hi (by simpa using congrArg σ.symm h)
    simp only [Function.comp_apply]
    rw [Function.update_of_ne hi, Function.update_of_ne hne]

/-- Permutation on `Fin (a + b + 3)` mapping `0 ↦ a + 1`, `i + 1 ↦ i` (`i < a + 1`), and fixing
indices `> a + 1`. -/
def prodDerivRightPerm (a b : ℕ) : Equiv.Perm (Fin (a + b + 3)) where
  toFun k :=
    if hk0 : k.val = 0 then ⟨a + 1, by omega⟩
    else if hk1 : k.val ≤ a + 1 then ⟨k.val - 1, by omega⟩
    else k
  invFun k :=
    if hk1 : k.val < a + 1 then ⟨k.val + 1, by omega⟩
    else if hk2 : k.val = a + 1 then ⟨0, by omega⟩
    else k
  left_inv k := by
    by_cases h0 : k.val = 0
    · have hnot : ¬ (a + 1 < a + 1) := lt_irrefl _
      simp only [h0, ↓reduceDIte, hnot]; exact Fin.ext h0.symm
    · by_cases h1 : k.val ≤ a + 1
      · have hlt : k.val - 1 < a + 1 := by omega
        simp only [h0, h1, hlt, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · have hnot1 : ¬ (k.val < a + 1) := by omega
        have hnot2 : k.val ≠ a + 1 := by omega
        simp [h0, h1, hnot1, hnot2]
  right_inv k := by
    by_cases h1 : k.val < a + 1
    · have hle : k.val + 1 ≤ a + 1 := by omega
      simp [h1, hle]
    · by_cases h2 : k.val = a + 1
      · have hnot : ¬ (a + 1 < a + 1) := lt_irrefl _
        simp only [h2, hnot, ↓reduceDIte]
        exact Fin.ext h2.symm
      · have hne0 : k.val ≠ 0 := by omega
        have hnotle : ¬ (k.val ≤ a + 1) := by omega
        simp [h1, h2, hne0, hnotle]

/-- Leibniz rule for `∇ (S ⊗ T)`:
`∇ (S ⊗ T) = (∇ S) ⊗ T + perm (S ⊗ ∇ T)`. -/
theorem covFormDeriv_prodCov (a b : ℕ)
    {S : Π x : M, CovForm I M a x} {T : Π x : M, CovForm I M b x}
    (hS : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E a)) ∞ (covFormSection I M a S))
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E b)) ∞ (covFormSection I M b T)) (x : M) :
    covFormDeriv I M (a + b + 1) (fun y ↦ prodCov I M a b (S y) (T y)) x =
      covFormCast I M (by omega : (a + 1) + b + 1 = a + b + 2)
          (prodCov I M (a + 1) b (covFormDeriv I M a S x) (T x)) +
        permCov I M (a + b + 2) (prodDerivRightPerm a b).symm
          (prodCov I M a (b + 1) (S x) (covFormDeriv I M b T x)) := by
  refine covForm_ext I M (a + b + 2) fun w ↦ ?_
  choose W hW hWx using fun k : Fin (a + b + 2) ↦ exists_contMDiff_section_eq I E ∞ (w k.succ)
  have hW_eq : (fun k : Fin (a + b + 2) ↦ W k x) = Fin.tail w := funext hWx
  have hW_cons : Fin.cons (w 0) (fun k : Fin (a + b + 2) ↦ W k x) = w := by
    rw [hW_eq, Fin.cons_self_tail]
  let W₁ : Fin (a + 1) → Π y : M, TangentSpace I y := fun i ↦ W (Fin.castLE (by omega) i)
  let W₂ : Fin (b + 1) → Π y : M, TangentSpace I y := fun j ↦ W ⟨a + 1 + j.val, by omega⟩
  have hW₁ (i : Fin (a + 1)) : CMDiff ∞ (T% (W₁ i)) := hW _
  have hW₂ (j : Fin (b + 1)) : CMDiff ∞ (T% (W₂ j)) := hW _
  have hS_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ evalCov I M a (S y) (fun i ↦ W₁ i y)) x :=
    ((contMDiff_covForm_iff I M a).1 hS W₁ hW₁ x).mdifferentiableAt (by simp)
  have hT_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ evalCov I M b (T y) (fun j ↦ W₂ j y)) x :=
    ((contMDiff_covForm_iff I M b).1 hT W₂ hW₂ x).mdifferentiableAt (by simp)
  have hprod_sm := contMDiff_prodCov I M a b hS hT
  have hLHS :
      evalCov I M (a + b + 2)
          (covFormDeriv I M (a + b + 1) (fun y ↦ prodCov I M a b (S y) (T y)) x) w =
        evalCov I M a (covFormConn I M a S x (w 0)) (fun i ↦ W₁ i x) *
          evalCov I M b (T x) (fun j ↦ W₂ j x) +
        evalCov I M a (S x) (fun i ↦ W₁ i x) *
          evalCov I M b (covFormConn I M b T x (w 0)) (fun j ↦ W₂ j x) := by
    rw [evalCov_succ, covFormDeriv_apply, covFormConn_def, ← hW_eq,
      evalCov_covFormConnOfCov I M (leviCivitaConnection I M) (a + b + 1)
        ((hprod_sm x).mdifferentiableAt (by simp))
        (fun k ↦ (hW k x).mdifferentiableAt (by simp)) (w 0)]
    have hfun : (fun y ↦ evalCov I M (a + b + 1) (prodCov I M a b (S y) (T y)) (fun k ↦ W k y)) =
        fun y ↦ evalCov I M a (S y) (fun i ↦ W₁ i y) *
          evalCov I M b (T y) (fun j ↦ W₂ j y) := by
      funext y; exact evalCov_prodCov I M a b (S y) (T y) _
    rw [hfun, mvfderiv_fun_mul hS_md hT_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hsum_split :
        (∑ s : Fin (a + b + 2), evalCov I M (a + b + 1) (prodCov I M a b (S x) (T x))
            (Function.update (fun k ↦ W k x) s (leviCivitaConnection I M (W s) x (w 0)))) =
          (∑ i : Fin (a + 1), evalCov I M a (S x)
              (Function.update (fun i' ↦ W₁ i' x) i
                (leviCivitaConnection I M (W₁ i) x (w 0)))) *
            evalCov I M b (T x) (fun j ↦ W₂ j x) +
          evalCov I M a (S x) (fun i ↦ W₁ i x) *
            (∑ j : Fin (b + 1), evalCov I M b (T x)
              (Function.update (fun j' ↦ W₂ j' x) j
                (leviCivitaConnection I M (W₂ j) x (w 0)))) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      let eSum : Fin (a + 1) ⊕ Fin (b + 1) ≃ Fin (a + b + 2) :=
        { toFun := Sum.elim (fun i ↦ Fin.castLE (by omega) i)
            (fun j ↦ ⟨a + 1 + j.val, by omega⟩)
          invFun k := if hk : k.val < a + 1 then Sum.inl ⟨k.val, hk⟩
            else Sum.inr ⟨k.val - (a + 1), by omega⟩
          left_inv s := by
            cases s with
            | inl i => simp [i.isLt]
            | inr j =>
                have hnot : ¬ (a + 1 + j.val < a + 1) := by omega
                simp only [Sum.elim_inr, hnot, ↓reduceDIte]
                congr 1; exact Fin.ext (Nat.add_sub_cancel_left (a + 1) j.val)
          right_inv k := by
            by_cases hk : k.val < a + 1
            · simp [hk]
            · simp only [hk, ↓reduceDIte, Sum.elim_inr]
              exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hk)) }
      rw [← Fintype.sum_equiv eSum _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [evalCov_prodCov]
        congr 1
        · congr 1; ext i'
          by_cases h : i' = i
          · subst h; simp [eSum, W₁]
          · simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inl, W₁]
            have hne : (Fin.castLE (by omega) i' : Fin (a + b + 2)) ≠ Fin.castLE (by omega) i :=
              fun hc ↦ h (Fin.ext (by simpa using congrArg Fin.val hc))
            rw [Function.update_of_ne hne, Function.update_of_ne h]
        · congr 1; ext j
          exact Function.update_of_ne
            (fun hc ↦ by have := congrArg Fin.val hc; dsimp [eSum] at this; omega) _ _
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [evalCov_prodCov]
        congr 1
        · congr 1; ext i
          exact Function.update_of_ne
            (fun hc ↦ by have := congrArg Fin.val hc; dsimp [eSum] at this; omega) _ _
        · congr 1; ext j'
          by_cases h : j' = j
          · subst h; simp [eSum, W₂]
          · simp only [eSum, Equiv.coe_fn_mk, Sum.elim_inr, W₂]
            rw [Function.update_of_ne
                (fun hc ↦ h (Fin.ext (by have := congrArg Fin.val hc; simp at this; omega))),
              Function.update_of_ne h]
    rw [hsum_split, covFormConn_def, covFormConn_def,
      evalCov_covFormConnOfCov I M (leviCivitaConnection I M) a
        ((hS x).mdifferentiableAt (by simp))
        (fun i ↦ (hW₁ i x).mdifferentiableAt (by simp)) (w 0),
      evalCov_covFormConnOfCov I M (leviCivitaConnection I M) b
        ((hT x).mdifferentiableAt (by simp))
        (fun j ↦ (hW₂ j x).mdifferentiableAt (by simp)) (w 0)]
    ring
  have hpe : evalCov I M (a + b + 2)
      (prodCov I M a (b + 1) (S x) (covFormDeriv I M b T x))
      (w ∘ (prodDerivRightPerm a b).symm) =
      evalCov I M a (S x)
          (fun i : Fin (a + 1) ↦ (w ∘ (prodDerivRightPerm a b).symm) (Fin.castLE (by omega) i)) *
        evalCov I M (b + 1) (covFormDeriv I M b T x)
          (fun j : Fin (b + 2) ↦ (w ∘ (prodDerivRightPerm a b).symm) ⟨a + 1 + j.val, by omega⟩) :=
    evalCov_prodCov I M a (b + 1) (S x) (covFormDeriv I M b T x) (w ∘ (prodDerivRightPerm a b).symm)
  rw [hLHS, evalCov_add, evalCov_covFormCast, evalCov_prodCov, evalCov_permCov, hpe]
  have hcast : (a + 1) + b + 1 + 1 = a + b + 2 + 1 := by omega
  have hRHS1 :
      evalCov I M (a + 1) (covFormDeriv I M a S x)
          (fun i : Fin (a + 2) ↦
            w (Fin.cast hcast (Fin.castLE (by omega) i))) *
        evalCov I M b (T x)
          (fun j : Fin (b + 1) ↦ w (Fin.cast hcast ⟨a + 2 + j.val, by omega⟩)) =
      evalCov I M a (covFormConn I M a S x (w 0)) (fun i ↦ W₁ i x) *
        evalCov I M b (T x) (fun j ↦ W₂ j x) := by
    rw [evalCov_succ, covFormDeriv_apply]
    have hz : Fin.cast hcast
        (Fin.castLE (by omega) (0 : Fin (a + 2)) : Fin ((a + 1) + b + 1 + 1)) = 0 := Fin.ext rfl
    have ht : Fin.tail (fun i : Fin (a + 2) ↦
        w (Fin.cast hcast (Fin.castLE (by omega) i))) = fun i ↦ W₁ i x := by
      ext i
      have hidx : Fin.cast hcast (Fin.castLE (by omega) i.succ) =
          (Fin.castLE (by omega) i : Fin (a + b + 2)).succ := Fin.ext (by simp)
      simp only [Fin.tail, hidx, W₁, hWx]
    have hr : (fun j : Fin (b + 1) ↦
        w (Fin.cast hcast ⟨a + 2 + j.val, by omega⟩)) = fun j ↦ W₂ j x := by
      ext j
      have hidx : Fin.cast hcast (⟨a + 2 + j.val, by omega⟩ : Fin ((a + 1) + b + 1 + 1)) =
          (⟨a + 1 + j.val, by omega⟩ : Fin (a + b + 2)).succ := Fin.ext (by simp; omega)
      rw [hidx, ← hWx]
    rw [hz, ht, hr]
  have hRHS2 :
      evalCov I M a (S x)
          (fun i : Fin (a + 1) ↦ (w ∘ (prodDerivRightPerm a b).symm) (Fin.castLE (by omega) i)) *
        evalCov I M (b + 1) (covFormDeriv I M b T x)
          (fun j : Fin (b + 2) ↦
            (w ∘ (prodDerivRightPerm a b).symm) ⟨a + 1 + j.val, by omega⟩) =
      evalCov I M a (S x) (fun i ↦ W₁ i x) *
        evalCov I M b (covFormConn I M b T x (w 0)) (fun j ↦ W₂ j x) := by
    rw [← hW_cons]
    have h1 : (fun i : Fin (a + 1) ↦
        (Fin.cons (w 0) (fun k ↦ W k x) ∘ (prodDerivRightPerm a b).symm)
          (Fin.castLE (by omega) i)) = fun i ↦ W₁ i x := by
      ext i
      have hlt : i.val < a + 1 := i.isLt
      simp only [Function.comp_apply, prodDerivRightPerm, Equiv.coe_fn_symm_mk, Fin.val_castLE,
        hlt, ↓reduceDIte]
      have hidx : (⟨i.val + 1, by omega⟩ : Fin (a + b + 3)) =
          (Fin.castLE (by omega) i : Fin (a + b + 2)).succ := Fin.ext (by simp)
      rw [hidx, Fin.cons_succ]
    have h2 : (fun j : Fin (b + 2) ↦
        (Fin.cons (w 0) (fun k ↦ W k x) ∘ (prodDerivRightPerm a b).symm)
          ⟨a + 1 + j.val, by omega⟩) = Fin.cons (w 0) (fun j ↦ W₂ j x) := by
      ext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [prodDerivRightPerm]
      · have hnot1 : ¬ (a + 1 + (j'.val + 1) < a + 1) := by omega
        have hnot2 : a + 1 + (j'.val + 1) ≠ a + 1 := by omega
        simp only [Function.comp_apply, prodDerivRightPerm, Equiv.coe_fn_symm_mk, Fin.val_succ,
          hnot1, hnot2, ↓reduceDIte]
        have hidx : (⟨a + 1 + (j'.val + 1), by omega⟩ : Fin (a + b + 3)) =
            (⟨a + 1 + j'.val, by omega⟩ : Fin (a + b + 2)).succ := Fin.ext (by simp; omega)
        rw [hidx, Fin.cons_succ]
        simp [W₂]
    rw [h1, h2, evalCov_cons, covFormDeriv_apply, Fin.cons_zero]
  rw [hRHS1, hRHS2]

/-- Permutation on `Fin (p + 4)` cycling the first three slots: `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` and fixing
all slots `≥ 3`. -/
def cycleThreePerm (p : ℕ) : Equiv.Perm (Fin (p + 4)) where
  toFun k := match k.val, k.isLt with
    | 0, _ => ⟨2, by omega⟩
    | 1, _ => ⟨0, by omega⟩
    | 2, _ => ⟨1, by omega⟩
    | n + 3, h => ⟨n + 3, h⟩
  invFun k := match k.val, k.isLt with
    | 0, _ => ⟨1, by omega⟩
    | 1, _ => ⟨2, by omega⟩
    | 2, _ => ⟨0, by omega⟩
    | n + 3, h => ⟨n + 3, h⟩
  left_inv k := by rcases k with ⟨_ | _ | _ | n, h⟩ <;> rfl
  right_inv k := by rcases k with ⟨_ | _ | _ | n, h⟩ <;> rfl

@[simp] theorem cycleThreePerm_zero (p : ℕ) :
    cycleThreePerm p 0 = (Fin.succ (Fin.succ 0) : Fin (p + 4)) := by
  rw [cycleThreePerm]; rfl

theorem cycleThreePerm_succ_zero (p : ℕ) :
    cycleThreePerm p (Fin.succ 0) = 0 := by
  rw [cycleThreePerm]; rfl

theorem cycleThreePerm_succ_succ_zero (p : ℕ) :
    cycleThreePerm p (Fin.succ (Fin.succ 0)) = Fin.succ 0 := by
  rw [cycleThreePerm]; rfl

@[simp] theorem cycleThreePerm_succ3 (p : ℕ) (i : Fin (p + 1)) :
    cycleThreePerm p i.succ.succ.succ = i.succ.succ.succ := by
  rcases i with ⟨n, hn⟩; rw [cycleThreePerm]; rfl

@[simp] theorem cycleThreePerm_symm_zero (p : ℕ) :
    (cycleThreePerm p).symm 0 = Fin.succ 0 := by
  rw [cycleThreePerm]; rfl

theorem cycleThreePerm_symm_succ_zero (p : ℕ) :
    (cycleThreePerm p).symm (Fin.succ 0) = Fin.succ (Fin.succ 0) := by
  rw [cycleThreePerm]; rfl

theorem cycleThreePerm_symm_succ_succ_zero (p : ℕ) :
    (cycleThreePerm p).symm (Fin.succ (Fin.succ 0)) = 0 := by
  rw [cycleThreePerm]; rfl

@[simp] theorem cycleThreePerm_symm_succ3 (p : ℕ) (i : Fin (p + 1)) :
    (cycleThreePerm p).symm i.succ.succ.succ = i.succ.succ.succ := by
  rcases i with ⟨n, hn⟩; rw [cycleThreePerm]; rfl

/-- Parallelism of `g`: `∇ (g ⊗ T) = perm (g ⊗ ∇ T)` because `∇ g = 0`. -/
theorem covFormDeriv_metricProdCov (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T)) (x : M) :
    covFormDeriv I M (p + 2) (fun y ↦ metricProdCov I M p (T y)) x =
      permCov I M (p + 3) (cycleThreePerm p).symm
        (metricProdCov I M (p + 1) (covFormDeriv I M p T x)) := by
  refine covForm_ext I M (p + 3) fun w ↦ ?_
  choose W hW hWx using fun k : Fin (p + 3) ↦ exists_contMDiff_section_eq I E ∞ (w k.succ)
  have hW_eq : (fun k : Fin (p + 3) ↦ W k x) = Fin.tail w := funext hWx
  have hW_cons : Fin.cons (w 0) (fun k : Fin (p + 3) ↦ W k x) = w := by
    rw [hW_eq, Fin.cons_self_tail]
  have hmp_sm := contMDiff_metricProdCov I M p hT
  have hg_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ⟪W 0 y, W 1 y⟫_ℝ) x :=
    (contMDiff_inner_tangent I M (hW 0) (hW 1) x).mdifferentiableAt (by simp)
  have hT_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ evalCov I M p (T y) (fun i ↦ W i.succ.succ y)) x :=
    ((contMDiff_covForm_iff I M p).1 hT (fun i ↦ W i.succ.succ)
      (fun i ↦ hW i.succ.succ) x).mdifferentiableAt (by simp)
  have hLHS :
      evalCov I M (p + 3) (covFormDeriv I M (p + 2) (fun y ↦ metricProdCov I M p (T y)) x) w =
        ⟪W 0 x, W 1 x⟫_ℝ *
          evalCov I M p (covFormConn I M p T x (w 0)) (fun i ↦ W i.succ.succ x) := by
    rw [evalCov_succ, covFormDeriv_apply, covFormConn_def, ← hW_eq,
      evalCov_covFormConnOfCov I M (leviCivitaConnection I M) (p + 2)
        ((hmp_sm x).mdifferentiableAt (by simp))
        (fun k ↦ (hW k x).mdifferentiableAt (by simp)) (w 0)]
    have hfun : (fun y ↦ evalCov I M (p + 2) (metricProdCov I M p (T y)) (fun k ↦ W k y)) =
        fun y ↦ ⟪W 0 y, W 1 y⟫_ℝ * evalCov I M p (T y) (fun i ↦ W i.succ.succ y) := by
      funext y; exact evalCov_metricProdCov I M p (T y) _
    rw [hfun, mvfderiv_fun_mul hg_md hT_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (extend E (w 0))
      ((hW 0 x).mdifferentiableAt (by simp)) ((hW 1 x).mdifferentiableAt (by simp))
    simp only [extend_apply_self] at hmc
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hs0 : evalCov I M (p + 2) (metricProdCov I M p (T x))
        (Function.update (fun k ↦ W k x) 0 (leviCivitaConnection I M (W 0) x (w 0))) =
        ⟪leviCivitaConnection I M (W 0) x (w 0), W 1 x⟫_ℝ *
          evalCov I M p (T x) (fun i ↦ W i.succ.succ x) := by
      rw [evalCov_metricProdCov, Function.update_self, ← Fin.succ_zero_eq_one,
        Function.update_of_ne (Fin.succ_ne_zero (0 : Fin (p + 2)))]
      exact congrArg (⟪_, _⟫_ℝ * evalCov I M p (T x) ·)
        (funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero _) _ _)
    have hs1 : evalCov I M (p + 2) (metricProdCov I M p (T x))
        (Function.update (fun k ↦ W k x) (Fin.succ 0)
          (leviCivitaConnection I M (W (Fin.succ 0)) x (w 0))) =
        ⟪W 0 x, leviCivitaConnection I M (W 1) x (w 0)⟫_ℝ *
          evalCov I M p (T x) (fun i ↦ W i.succ.succ x) := by
      rw [evalCov_metricProdCov, Function.update_of_ne (Fin.succ_ne_zero 0).symm,
        ← Fin.succ_zero_eq_one, Function.update_self]
      exact congrArg (⟪_, _⟫_ℝ * evalCov I M p (T x) ·)
        (funext fun i ↦
          Function.update_of_ne (fun h ↦ Fin.succ_ne_zero i (Fin.succ_injective _ h)) _ _)
    have hs_tail (j : Fin (p + 1)) :
        evalCov I M (p + 2) (metricProdCov I M p (T x))
          (Function.update (fun k ↦ W k x) j.succ.succ
            (leviCivitaConnection I M (W j.succ.succ) x (w 0))) =
        ⟪W 0 x, W 1 x⟫_ℝ * evalCov I M p (T x)
          (Function.update (fun i ↦ W i.succ.succ x) j
            (leviCivitaConnection I M (W j.succ.succ) x (w 0))) := by
      rw [evalCov_metricProdCov, Function.update_of_ne (Fin.succ_ne_zero _).symm,
        ← Fin.succ_zero_eq_one,
        Function.update_of_ne
          (fun h ↦ Fin.succ_ne_zero j (Fin.succ_injective _ h).symm)]
      congr 2; ext i
      by_cases h : i = j
      · subst h; simp
      · rw [Function.update_of_ne h,
          Function.update_of_ne (fun hc ↦ h (Fin.succ_injective _ (Fin.succ_injective _ hc)))]
    simp_rw [hs0, hs1, hs_tail, ← Finset.mul_sum]
    rw [hmc, covFormConn_def,
      evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
        ((hT x).mdifferentiableAt (by simp))
        (fun i ↦ (hW i.succ.succ x).mdifferentiableAt (by simp)) (w 0)]
    ring
  rw [hLHS, evalCov_permCov, evalCov_metricProdCov, ← hW_cons]
  have hc0 : (Fin.cons (w 0) (fun k ↦ W k x) ∘ (cycleThreePerm p).symm) 0 = W 0 x := by
    simp
  have hc1 : (Fin.cons (w 0) (fun k ↦ W k x) ∘ (cycleThreePerm p).symm) 1 = W 1 x := by
    rw [← Fin.succ_zero_eq_one, Function.comp_apply, cycleThreePerm_symm_succ_zero, Fin.cons_succ,
      Fin.succ_zero_eq_one]
  have hct : (fun i : Fin (p + 2) ↦
      (Fin.cons (w 0) (fun k ↦ W k x) ∘ (cycleThreePerm p).symm) i.succ.succ) =
      Fin.cons (w 0) (fun i : Fin (p + 1) ↦ W i.succ.succ x) := by
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [Function.comp_apply, cycleThreePerm_symm_succ_succ_zero, Fin.cons_zero]
    · simp only [Function.comp_apply, cycleThreePerm_symm_succ3, Fin.cons_succ]
  rw [hc0, hc1, hct, evalCov_cons, covFormDeriv_apply, Fin.cons_zero]

/-- `∇` commutes with metric trace:
`∇ (traceCov p T) = traceCov (p + 1) (permCov (cycleThreePerm p) (∇ T))`. -/
theorem covFormDeriv_traceCov (p : ℕ) {T : Π x : M, CovForm I M (p + 2) x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 2))) ∞ (covFormSection I M (p + 2) T))
    (x : M) :
    covFormDeriv I M p (fun y ↦ traceCov I M p (T y)) x =
      traceCov I M (p + 1)
        (permCov I M (p + 3) (cycleThreePerm p) (covFormDeriv I M (p + 2) T x)) := by
  classical
  obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
  let e := covFormOrthonormalBasis I M hU_orth.self_of_nhds
  have hex (j : Fin (finrank ℝ E)) : e j = U j x := covFormOrthonormalBasis_apply I M _ j
  have hTU (j : Fin (finrank ℝ E)) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (p + 1))) ∞
        (covFormSection I M (p + 1) (fun y ↦ T y (U j y))) :=
    (TauCeti.Manifold.contMDiff_hom_iff T).1 hT (U j) (hU j)
  let f (j : Fin (finrank ℝ E)) (y : M) : CovForm I M p y := T y (U j y) (U j y)
  have hTUU (j : Fin (finrank ℝ E)) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p (f j)) :=
    (TauCeti.Manifold.contMDiff_hom_iff (G := CovFormModel E p) (W := CovForm I M p)
      (fun y ↦ T y (U j y))).1 (hTU j) (U j) (hU j)
  have htr_ev : ∀ᶠ y in 𝓝 x, traceCov I M p (T y) = ∑ j, f j y := by
    filter_upwards [hU_orth] with y hy
    rw [traceCov_eq_sum I M p (covFormOrthonormalBasis I M hy)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covFormOrthonormalBasis_apply]
  have hsum_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞
      (covFormSection I M p (fun y ↦ ∑ j, f j y)) :=
    contMDiff_covForm_finset_sum I M Finset.univ p fun j _ ↦ hTUU j
  have htr_md : MDifferentiableAt I (I.prod 𝓘(ℝ, CovFormModel E p))
      (covFormSection I M p (fun y ↦ traceCov I M p (T y))) x :=
    ((contMDiff_traceCov I M p hT) x).mdifferentiableAt (by simp)
  have hsum_md := (hsum_sm x).mdifferentiableAt (by simp)
  refine covForm_ext I M (p + 1) fun w ↦ ?_
  have hloc := congrArg (fun L : TangentSpace I x →L[ℝ] CovForm I M p x ↦ L (w 0))
    ((covFormConn I M p).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      htr_md hsum_md Filter.univ_mem htr_ev)
  have hderiv_u : covFormDeriv I M p (fun y ↦ traceCov I M p (T y)) x (w 0) =
      ∑ j : Fin (finrank ℝ E), covFormDeriv I M (p + 2) T x (w 0) (U j x) (U j x) := by
    have hstep : covFormDeriv I M p (fun y ↦ traceCov I M p (T y)) x (w 0) =
        ∑ j : Fin (finrank ℝ E),
          (covFormDeriv I M (p + 2) T x (w 0) (U j x) (U j x) +
            (T x (leviCivitaConnection I M (U j) x (w 0)) (U j x) +
              T x (U j x) (leviCivitaConnection I M (U j) x (w 0)))) := by
      rw [covFormDeriv_apply, hloc, covFormConn_def,
        covFormConnOfCov_finset_sum I M (leviCivitaConnection I M) Finset.univ p
          (fun j _ ↦ hTUU j) x (w 0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) p
        ((hTU j x).mdifferentiableAt (by simp)) ((hU j x).mdifferentiableAt (by simp)) (w 0)
      have h2 := covFormConnOfCov_succ_apply I M (leviCivitaConnection I M) (p + 1)
        ((hT x).mdifferentiableAt (by simp)) ((hU j x).mdifferentiableAt (by simp)) (w 0)
      have h2_app := congrArg (fun L : CovForm I M (p + 1) x ↦ L (U j x)) h2
      simp only [sub_apply] at h2_app
      have hsub1 : covFormConnOfCov I M (leviCivitaConnection I M) p
          (fun y ↦ T y (U j y) (U j y)) x (w 0) =
          covFormConnOfCov I M (leviCivitaConnection I M) (p + 1)
            (fun y ↦ T y (U j y)) x (w 0) (U j x) +
            T x (U j x) (leviCivitaConnection I M (U j) x (w 0)) := by
        rw [h1]; abel
      have hsub2 : covFormConnOfCov I M (leviCivitaConnection I M) (p + 1)
          (fun y ↦ T y (U j y)) x (w 0) (U j x) =
          covFormDeriv I M (p + 2) T x (w 0) (U j x) (U j x) +
            T x (leviCivitaConnection I M (U j) x (w 0)) (U j x) := by
        rw [covFormDeriv_apply, covFormConn_def, h2_app]; abel
      rw [hsub1, hsub2]; abel
    have hcancel := sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew
      (LinearMap.mk₂ ℝ (fun a c ↦ T x a c)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (w 0)
    rw [hstep, Finset.sum_add_distrib]
    have h0 : ∑ j : Fin (finrank ℝ E),
        (T x (leviCivitaConnection I M (U j) x (w 0)) (U j x) +
          T x (U j x) (leviCivitaConnection I M (U j) x (w 0))) = 0 := hcancel
    rw [h0, add_zero]
  rw [evalCov_succ, hderiv_u, evalCov_sum, evalCov_traceCov I M (p + 1) e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : evalCov I M (p + 1)
      (permCov I M (p + 3) (cycleThreePerm p) (covFormDeriv I M (p + 2) T x) (e j) (e j)) w =
      evalCov I M (p + 3)
        (permCov I M (p + 3) (cycleThreePerm p) (covFormDeriv I M (p + 2) T x))
        (Fin.cons (e j) (Fin.cons (e j) w)) := by
    simp [evalCov_succ]
  rw [harg, evalCov_permCov]
  have hcomp : Fin.cons (e j) (Fin.cons (e j) w) ∘ cycleThreePerm p =
      Fin.cons (w 0) (Fin.cons (e j) (Fin.cons (e j) (Fin.tail w))) := by
    ext k
    refine Fin.cases ?_ (fun k₁ ↦ Fin.cases ?_ (fun k₂ ↦ Fin.cases ?_ (fun k₃ ↦ ?_) k₂) k₁) k
    · simp only [Function.comp_apply, cycleThreePerm_zero, Fin.cons_succ, Fin.cons_zero]
    · simp only [Function.comp_apply, cycleThreePerm_succ_zero, Fin.cons_zero, Fin.cons_succ]
    · simp only [Function.comp_apply, cycleThreePerm_succ_succ_zero, Fin.cons_succ, Fin.cons_zero]
    · simp only [Function.comp_apply, cycleThreePerm_succ3, Fin.cons_succ, Fin.tail]
  rw [hcomp, hex j]
  simp [evalCov_succ]

end CovFormAlgebra

end TauCeti.Manifold
