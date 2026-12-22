module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.LinearAlgebra.TensorCoalgebra.ShuffleHopf
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Mathlib.Data.Fin.Tuple.Basic

import PaperLib.Optimization.Control.MaximumPrinciple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Polygonal

/-!
# Iterated Integrals, Chen's Identity, Ree's Shuffle Identity, and Polygonal Path Signatures

Algebraic and analytic path-signature theory on real normed spaces `E` along piecewise-`C¹`
curves (`TauCeti.IsPiecewiseC1On`) and polygonal paths (`IntervalSubdivision`), over
`TauCeti.TensorWords` and `TauCeti.ShuffleTensorWords`.

## Main declarations

- §1–2: `iteratedIntegral`, regularity/breakpoint `HasDerivAt`, `iteratedIntegralMultilinear`.
- §3: `pathSignature`, self/congr/translation/affine/CLM invariances.
- §4: `iteratedIntegral_chen`, `pathSignature_chen`, `pathConcat`, `pathSignature_pathConcat`,
  `pathSignature_shuffleMul`, `pathSignatureAlgHom`, `pathSignature_swap`,
  `pathSignature_reverse`.
- §5: `pathSignature_lineMap`, `polygonalPath`, `polygonalSignature`, subdivision/collinearity
  invariance, multi-segment expansion, weak Chen--Chow, and planar L-shape witness.

## References

* Felix Lotter, Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*,
  arXiv:2412.11283 (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter MeasureTheory Set
open scoped BigOperators DirectSum TensorProduct Topology

namespace PathSignature

open TauCeti (IsPiecewiseC1On ShuffleTensorWords TensorWords)

private noncomputable abbrev twOf {M : Type*} [AddCommMonoid M] [Module ℝ M] (k : ℕ)
    (φ : Fin k → M) : TensorWords ℝ M :=
  TensorWords.of ℝ M k (PiTensorProduct.tprod ℝ φ)
private lemma of_tprod_zero {M : Type*} [AddCommMonoid M] [Module ℝ M] (φ : Fin 0 → M) :
    TensorWords.of ℝ M 0 (PiTensorProduct.tprod ℝ φ) = 1 := by
  rw [TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0
private lemma mem_Ioo_of_uIoc_ne {a b t : ℝ} (htu : t ∈ uIoc a b)
    (ht : t ∉ ({min a b, max a b} : Set ℝ)) : t ∈ Ioo (min a b) (max a b) := by
  have hm : t ∈ Icc (min a b) (max a b) := by rw [Icc_min_max]; exact uIoc_subset_uIcc htu
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
  exact ⟨lt_of_le_of_ne hm.1 (Ne.symm ht.1), lt_of_le_of_ne hm.2 ht.2⟩

/-! ### 1. Iterated integrals along curves in real normed spaces -/
section IteratedIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive degree-`k` iterated integral along `γ : ℝ → E` over `a..b`. -/
noncomputable def iteratedIntegral (γ : ℝ → E) (a b : ℝ) :
    (k : ℕ) → (Fin k → StrongDual ℝ E) → ℝ
  | 0, _ => 1
  | k + 1, φ => ∫ t in a..b, iteratedIntegral γ a t k (Fin.init φ) * φ (Fin.last k) (deriv γ t)
/-- Degree-zero iterated integrals evaluate identically to `1`. -/
@[simp, grind =] theorem iteratedIntegral_zero (γ : ℝ → E) (a b : ℝ)
    (φ : Fin 0 → StrongDual ℝ E) : iteratedIntegral γ a b 0 φ = 1 := by rfl
/-- Unfolding of `iteratedIntegral` at degree `k + 1`. -/
theorem iteratedIntegral_succ (γ : ℝ → E) (a b : ℝ) (k : ℕ) (φ : Fin (k + 1) → StrongDual ℝ E) :
    iteratedIntegral γ a b (k + 1) φ =
      ∫ t in a..b, iteratedIntegral γ a t k (Fin.init φ) * φ (Fin.last k) (deriv γ t) := by rfl
/-- Evaluation of `iteratedIntegral` on `Fin.snoc φ ψ`. -/
theorem iteratedIntegral_snoc (γ : ℝ → E) (a b : ℝ) {k : ℕ}
    (φ : Fin k → StrongDual ℝ E) (ψ : StrongDual ℝ E) :
    iteratedIntegral γ a b (k + 1) (Fin.snoc φ ψ) =
      ∫ t in a..b, iteratedIntegral γ a t k φ * ψ (deriv γ t) := by
  rw [iteratedIntegral_succ, Fin.init_snoc, Fin.snoc_last]
/-- Over a degenerate interval `a..a`, positive-degree iterated integrals vanish. -/
@[simp] theorem iteratedIntegral_self_succ (γ : ℝ → E) (a : ℝ) (k : ℕ)
    (φ : Fin (k + 1) → StrongDual ℝ E) : iteratedIntegral γ a a (k + 1) φ = 0 := by
  rw [iteratedIntegral_succ, intervalIntegral.integral_same]
/-- Translating a path by a constant vector leaves every iterated integral invariant. -/
@[simp] theorem iteratedIntegral_add_const (γ : ℝ → E) (c : E) (a b : ℝ) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E),
      iteratedIntegral (fun t ↦ γ t + c) a b k φ = iteratedIntegral γ a b k φ
  | 0, _ => by simp
  | k + 1, φ => by
    simp only [iteratedIntegral_succ, deriv_add_const]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [iteratedIntegral_add_const γ c a _ k]
private lemma deriv_comp_mul_add {c : ℝ} (hc : c ≠ 0) (d t : ℝ) (γ : ℝ → E) :
    deriv (fun s ↦ γ (c * s + d)) t = c • deriv γ (c * t + d) := by
  by_cases hγ : DifferentiableAt ℝ γ (c * t + d)
  · exact (hγ.hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id t).const_mul c).add_const d)).deriv
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ γ (c * s + d)) t := fun hd ↦ hγ <| by
      simpa only [Function.comp_def, id_eq, mul_inv_cancel_left₀ hc, sub_add_cancel] using
        (show DifferentiableAt ℝ (fun s ↦ γ (c * s + d)) (c⁻¹ * (c * t + d - d)) by
          rwa [add_sub_cancel_right, inv_mul_cancel_left₀ hc]).comp (c * t + d)
          ((differentiableAt_id.sub_const d).const_mul c⁻¹)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hγ, smul_zero]
/-- Affine parameter change `t ↦ γ (c * t + d)` (`c ≠ 0`) shifts endpoints to `c*a+d..c*b+d`. -/
theorem iteratedIntegral_comp_affine (γ : ℝ → E) {c : ℝ} (hc : c ≠ 0) (d a b : ℝ) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E), iteratedIntegral (fun t ↦ γ (c * t + d)) a b k φ =
      iteratedIntegral γ (c * a + d) (c * b + d) k φ
  | 0, _ => by simp
  | k + 1, φ => by
    rw [iteratedIntegral_succ, iteratedIntegral_succ, show (fun t ↦
        iteratedIntegral (fun s ↦ γ (c * s + d)) a t k (Fin.init φ) * φ (Fin.last k)
          (deriv (fun s ↦ γ (c * s + d)) t)) = fun t ↦ c * (iteratedIntegral γ (c * a + d)
        (c * t + d) k (Fin.init φ) * φ (Fin.last k) (deriv γ (c * t + d))) from funext fun t ↦
      by rw [iteratedIntegral_comp_affine γ hc d a t k, deriv_comp_mul_add hc d t γ, map_smul,
        smul_eq_mul]; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (f := fun u ↦
        iteratedIntegral γ (c * a + d) u k (Fin.init φ) * φ (Fin.last k) (deriv γ u)) hc d]
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
/-- Two curves coinciding on `uIcc a b` have identical iterated integrals on `a..b`. -/
theorem iteratedIntegral_congr {γ η : ℝ → E} {a b : ℝ} (h : EqOn η γ (uIcc a b)) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E),
      iteratedIntegral η a b k φ = iteratedIntegral γ a b k φ
  | 0, _ => by simp
  | k + 1, φ => by
    rw [iteratedIntegral_succ, iteratedIntegral_succ]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr ((by simp :
      ({min a b, max a b} : Set ℝ).Countable).measure_zero _)] with t ht htu
    have htIoo := mem_Ioo_of_uIoc_ne htu ht
    rw [iteratedIntegral_congr (h.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_min_max.subset
      (Ioo_subset_Icc_self htIoo)))) k (Fin.init φ), Filter.EventuallyEq.deriv_eq
      (eventually_of_mem (isOpen_Ioo.mem_nhds htIoo) fun _ hs ↦
        h (Icc_min_max.subset (Ioo_subset_Icc_self hs)))]
end IteratedIntegral

/-! ### 2. Regularity, breakpoint differentiability, and multilinearity -/
section Regularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma intervalIntegrable_clm_deriv {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (ψ : StrongDual ℝ E) :
    IntervalIntegrable (fun t ↦ ψ (deriv γ t)) volume a b :=
  (hγ.intervalIntegrable_deriv.norm.const_mul ‖ψ‖).mono_fun'
    (ψ.continuous.comp_aestronglyMeasurable
      hγ.intervalIntegrable_deriv.aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun t ↦ by simpa only [Real.norm_eq_abs] using ψ.le_opNorm (deriv γ t))
private lemma intervalIntegrable_continuousOn_mul_clm_deriv {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) {g : ℝ → ℝ} (hg : ContinuousOn g (uIcc a b))
    (ψ : StrongDual ℝ E) : IntervalIntegrable (fun t ↦ g t * ψ (deriv γ t)) volume a b :=
  (intervalIntegrable_clm_deriv hγ ψ).continuousOn_mul hg
private lemma continuousOn_and_intervalIntegrable_of_mem {γ : ℝ → E} {a c d : ℝ}
    (hγ : IsPiecewiseC1On γ c d) (ha : a ∈ uIcc c d) : ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E),
      ContinuousOn (fun u ↦ iteratedIntegral γ a u k φ) (uIcc c d) ∧ ∀ ψ : StrongDual ℝ E,
        IntervalIntegrable (fun t ↦ iteratedIntegral γ a t k φ * ψ (deriv γ t)) volume c d
  | 0, _ => ⟨continuousOn_const, fun ψ ↦ by
    simpa only [iteratedIntegral_zero, one_mul] using intervalIntegrable_clm_deriv hγ ψ⟩
  | k + 1, φ =>
    let ih := continuousOn_and_intervalIntegrable_of_mem hγ ha k (Fin.init φ)
    have hcont : ContinuousOn (fun u ↦ iteratedIntegral γ a u (k + 1) φ) (uIcc c d) := by
      simpa only [iteratedIntegral_succ] using
        intervalIntegral.continuousOn_primitive_interval' (ih.2 (φ (Fin.last k))) ha
    ⟨hcont, fun ψ ↦ intervalIntegrable_continuousOn_mul_clm_deriv hγ hcont ψ⟩
/-- Continuity of `u ↦ iteratedIntegral γ a u k φ` on `uIcc a b` under `IsPiecewiseC1On`. -/
theorem continuousOn_iteratedIntegral {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (k : ℕ) (φ : Fin k → StrongDual ℝ E) :
    ContinuousOn (fun u ↦ iteratedIntegral γ a u k φ) (uIcc a b) :=
  (continuousOn_and_intervalIntegrable_of_mem hγ left_mem_uIcc k φ).1
/-- Interval integrability of `t ↦ iteratedIntegral γ a t k φ * ψ (deriv γ t)` on `a..u`. -/
theorem intervalIntegrable_iteratedIntegral_mul {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (k : ℕ) (φ : Fin k → StrongDual ℝ E) (ψ : StrongDual ℝ E)
    {u : ℝ} (hu : u ∈ uIcc a b) :
    IntervalIntegrable (fun t ↦ iteratedIntegral γ a t k φ * ψ (deriv γ t)) volume a u :=
  (continuousOn_and_intervalIntegrable_of_mem hγ left_mem_uIcc k φ).2 ψ |>.mono_set
    (uIcc_subset_uIcc left_mem_uIcc hu)
private lemma continuousOn_deriv_of_disjoint_breakpoints {γ : ℝ → E} {a b c d : ℝ}
    {p : Finset ℝ} (hC1 : ∀ u v : ℝ, Icc u v ⊆ uIcc a b → Disjoint (↑p : Set ℝ) (Ioo u v) →
      ContDiffOn ℝ 1 γ (Icc u v))
    (hcd : c < d) (hsub : Icc c d ⊆ uIcc a b) (hdisj : Disjoint (↑p : Set ℝ) (Ioo c d)) :
    ContinuousOn (deriv γ) (Ioo c d) :=
  (((hC1 c d hsub hdisj).continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl).mono
    Ioo_subset_Icc_self).congr fun _ ht ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
/-- Off breakpoints `p`, `u ↦ iteratedIntegral γ a u (k + 1) φ` has derivative
`iteratedIntegral γ a t k (Fin.init φ) * φ (Fin.last k) (deriv γ t)`. -/
theorem hasDerivAt_iteratedIntegral_of_breakpoints {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) {p : Finset ℝ}
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ uIcc a b → Disjoint (↑p : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 γ (Icc c d)) (k : ℕ) (φ : Fin (k + 1) → StrongDual ℝ E) {t : ℝ}
    (ht : t ∈ Ioo (min a b) (max a b) \ (↑p : Set ℝ)) :
    HasDerivAt (fun u ↦ iteratedIntegral γ a u (k + 1) φ)
      (iteratedIntegral γ a t k (Fin.init φ) * φ (Fin.last k) (deriv γ t)) t := by
  obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
    TauCeti.exists_Icc_subset_uIcc_disjoint p.finite_toSet.isClosed ht.1 ht.2
  have hf_cont : ContinuousOn (fun s ↦ iteratedIntegral γ a s k (Fin.init φ) *
      φ (Fin.last k) (deriv γ s)) (Ioo c d) :=
    ((continuousOn_iteratedIntegral hγ k (Fin.init φ)).mono (Ioo_subset_Icc_self.trans hsub)).mul
      ((φ (Fin.last k)).continuous.comp_continuousOn
        (continuousOn_deriv_of_disjoint_breakpoints hC1 (htcd.1.trans htcd.2) hsub hdisj))
  simpa only [iteratedIntegral_succ] using intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_iteratedIntegral_mul hγ k (Fin.init φ) (φ (Fin.last k))
      (hsub (Ioo_subset_Icc_self htcd))) (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t htcd)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds htcd))
/-- Additivity of `iteratedIntegral` in each dual slot under `IsPiecewiseC1On`. -/
theorem iteratedIntegral_update_add {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E) (i : Fin k) (ψ₁ ψ₂ : StrongDual ℝ E),
      iteratedIntegral γ a b k (Function.update φ i (ψ₁ + ψ₂)) =
        iteratedIntegral γ a b k (Function.update φ i ψ₁) +
          iteratedIntegral γ a b k (Function.update φ i ψ₂)
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, φ, i, ψ₁, ψ₂ => by
    classical
    let hi := intervalIntegrable_iteratedIntegral_mul hγ k
    simp only [iteratedIntegral_succ]; induction i using Fin.lastCases with
    | cast j =>
      simp only [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j).symm]
      rw [← intervalIntegral.integral_add (hi _ _ right_mem_uIcc) (hi _ _ right_mem_uIcc)]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [iteratedIntegral_update_add (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht)) k _ j,
          add_mul]
    | last =>
      simp only [Fin.init_update_last, Function.update_self]
      rw [← intervalIntegral.integral_add (hi _ ψ₁ right_mem_uIcc) (hi _ ψ₂ right_mem_uIcc)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [add_apply, mul_add]
/-- Scalar homogeneity of `iteratedIntegral` in each dual slot under `IsPiecewiseC1On`. -/
theorem iteratedIntegral_update_smul {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E) (i : Fin k) (c : ℝ) (ψ : StrongDual ℝ E),
      iteratedIntegral γ a b k (Function.update φ i (c • ψ)) =
        c * iteratedIntegral γ a b k (Function.update φ i ψ)
  | 0, _, i, _, _ => Fin.elim0 i
  | k + 1, φ, i, c, ψ => by
    classical
    simp only [iteratedIntegral_succ]; induction i using Fin.lastCases with
    | cast j =>
      simp only [Fin.init_update_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j).symm,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [iteratedIntegral_update_smul (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht)) k _ j,
          mul_assoc]
    | last =>
      simp only [Fin.init_update_last, Function.update_self]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by simp only [smul_apply, smul_eq_mul]; ring
/-- Degree-`k` iterated integral along a piecewise-`C¹` curve bundled as a `MultilinearMap`. -/
noncomputable def iteratedIntegralMultilinear (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b)
    (k : ℕ) : (Fin k → StrongDual ℝ E) →ₘₗ[ℝ] ℝ where
  toFun := iteratedIntegral γ a b k
  map_update_add' φ i ψ₁ ψ₂ := by convert iteratedIntegral_update_add hγ k φ i ψ₁ ψ₂
  map_update_smul' φ i c ψ := by
    rw [RingHom.id_apply, smul_eq_mul]; convert iteratedIntegral_update_smul hγ k φ i c ψ
/-- Definitional expansion of `iteratedIntegralMultilinear`. -/
theorem iteratedIntegralMultilinear_def (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b)
    (k : ℕ) : ⇑(iteratedIntegralMultilinear γ a b hγ k) = iteratedIntegral γ a b k := by rfl
/-- Pointwise evaluation of `iteratedIntegralMultilinear` recovers `iteratedIntegral`. -/
@[simp, grind =] theorem iteratedIntegralMultilinear_apply (γ : ℝ → E) (a b : ℝ)
    (hγ : IsPiecewiseC1On γ a b) (k : ℕ) (φ : Fin k → StrongDual ℝ E) :
    iteratedIntegralMultilinear γ a b hγ k φ = iteratedIntegral γ a b k φ := by rfl
end Regularity

/-! ### 3. The path signature linear functional and basic invariances -/
section SignatureLinear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The path signature of `γ : ℝ → E` over `a..b` on `TensorWords ℝ (StrongDual ℝ E)`. -/
noncomputable def pathSignature (γ : ℝ → E) (a b : ℝ) : TensorWords ℝ (StrongDual ℝ E) →ₗ[ℝ] ℝ :=
  @dite _ (IsPiecewiseC1On γ a b) (Classical.propDecidable _)
    (fun hγ ↦ DirectSum.toModule ℝ ℕ ℝ fun k ↦
      PiTensorProduct.lift (iteratedIntegralMultilinear γ a b hγ k))
    (fun _ ↦ TensorWords.counit ℝ (StrongDual ℝ E))
/-- Definitional unfolding of `pathSignature`. -/
theorem pathSignature_def (γ : ℝ → E) (a b : ℝ) :
    pathSignature γ a b = @dite _ (IsPiecewiseC1On γ a b) (Classical.propDecidable _)
      (fun hγ ↦ DirectSum.toModule ℝ ℕ ℝ fun k ↦
        PiTensorProduct.lift (iteratedIntegralMultilinear γ a b hγ k))
      (fun _ ↦ TensorWords.counit ℝ (StrongDual ℝ E)) := by rfl
/-- Outside `IsPiecewiseC1On`, `pathSignature` reduces to `TensorWords.counit`. -/
theorem pathSignature_eq_counit_of_not_isPiecewiseC1On {γ : ℝ → E} {a b : ℝ}
    (hnot : ¬ IsPiecewiseC1On γ a b) :
    pathSignature γ a b = TensorWords.counit ℝ (StrongDual ℝ E) := by
  rw [pathSignature_def, dite_eq_right hnot]
/-- Evaluation of `pathSignature γ a b` on a pure tensor word along a piecewise-`C¹` curve. -/
@[simp] theorem pathSignature_of_tprod {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (k : ℕ) (φ : Fin k → StrongDual ℝ E) :
    pathSignature γ a b (TensorWords.of ℝ (StrongDual ℝ E) k (PiTensorProduct.tprod ℝ φ)) =
      iteratedIntegral γ a b k φ := by
  rw [pathSignature_def, dite_eq_left hγ, TensorWords.toModule_of, PiTensorProduct.lift.tprod,
    iteratedIntegralMultilinear_apply]
/-- The path signature sends the empty word `1` to `1`. -/
@[simp] theorem pathSignature_one (γ : ℝ → E) (a b : ℝ) :
    pathSignature γ a b (1 : TensorWords ℝ (StrongDual ℝ E)) = 1 := by
  by_cases hγ : IsPiecewiseC1On γ a b
  · rw [TensorWords.one_eq_of_zero, pathSignature_of_tprod hγ, iteratedIntegral_zero]
  · rw [pathSignature_eq_counit_of_not_isPiecewiseC1On hγ, TensorWords.counit_one]
/-- The path signature sends `algebraMap ℝ _ r` to `r`. -/
@[simp] theorem pathSignature_algebraMap (γ : ℝ → E) (a b : ℝ) (r : ℝ) :
    pathSignature γ a b (algebraMap ℝ (TensorWords ℝ (StrongDual ℝ E)) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pathSignature_one, smul_eq_mul, mul_one]
/-- Evaluation of `pathSignature γ a b` on a degree-zero tensor. -/
@[simp] theorem pathSignature_of_zero {γ : ℝ → E} {a b : ℝ}
    (z : TensorPower ℝ 0 (StrongDual ℝ E)) :
    pathSignature γ a b (TensorWords.of ℝ (StrongDual ℝ E) 0 z) =
      (TensorPower.algebraMap₀ (R := ℝ) (M := StrongDual ℝ E)).symm z := by
  obtain ⟨r, rfl⟩ := (TensorPower.algebraMap₀ (R := ℝ) (M := StrongDual ℝ E)).surjective z
  rw [LinearEquiv.symm_apply_apply, ← TensorWords.algebraMap_apply, pathSignature_algebraMap]
private lemma sig_ext {γ η : ℝ → E} {a b c d : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (hη : IsPiecewiseC1On η c d) (h : ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E),
      iteratedIntegral γ a b k φ = iteratedIntegral η c d k φ)
    (w : TensorWords ℝ (StrongDual ℝ E)) : pathSignature γ a b w = pathSignature η c d w :=
  LinearMap.congr_fun (TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun k φ ↦ by
    rw [pathSignature_of_tprod hγ, pathSignature_of_tprod hη, h]) w
private lemma isPiecewiseC1On_self (γ : ℝ → E) (a : ℝ) : IsPiecewiseC1On γ a a :=
  IsPiecewiseC1On.of_contDiffOn fun t ht ↦ by
    rw [uIcc_self, mem_singleton_iff] at ht; rw [uIcc_self, ht]; exact contDiffWithinAt_singleton
private lemma pathSignature_eq_counit_of_succ {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (h0 : ∀ (k : ℕ) (φ : Fin (k + 1) → StrongDual ℝ E), iteratedIntegral γ a b (k + 1) φ = 0) :
    pathSignature γ a b = TensorWords.counit ℝ (StrongDual ℝ E) :=
  TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun k φ ↦ by
    rcases k with _ | k
    · rw [pathSignature_of_tprod hγ, iteratedIntegral_zero, of_tprod_zero, TensorWords.counit_one]
    · rw [pathSignature_of_tprod hγ, h0, TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]
private lemma pathSignature_const (c : E) (a b : ℝ) :
    pathSignature (fun _ : ℝ ↦ c) a b = TensorWords.counit ℝ (StrongDual ℝ E) :=
  pathSignature_eq_counit_of_succ
    (IsPiecewiseC1On.of_contDiffOn (contDiff_const (c := c)).contDiffOn) fun _ _ ↦ by
      rw [iteratedIntegral_succ]; simp
/-- Over a degenerate interval `a..a`, `pathSignature γ a a` equals the counit. -/
@[simp] theorem pathSignature_self (γ : ℝ → E) (a : ℝ) (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature γ a a w = TensorWords.counit ℝ (StrongDual ℝ E) w :=
  LinearMap.congr_fun (pathSignature_eq_counit_of_succ (isPiecewiseC1On_self γ a)
    (iteratedIntegral_self_succ γ a)) w
/-- Two curves coinciding on `uIcc a b` have identical path signatures on `a..b`. -/
theorem pathSignature_congr {γ η : ℝ → E} {a b : ℝ} (h : EqOn η γ (uIcc a b))
    (w : TensorWords ℝ (StrongDual ℝ E)) : pathSignature η a b w = pathSignature γ a b w := by
  by_cases hγ : IsPiecewiseC1On γ a b
  · exact sig_ext (hγ.congr h) hγ (iteratedIntegral_congr h) w
  · rw [pathSignature_eq_counit_of_not_isPiecewiseC1On (fun hh ↦ hγ (hh.congr h.symm)),
      pathSignature_eq_counit_of_not_isPiecewiseC1On hγ]
/-- Translating a path by a constant vector leaves its path signature invariant. -/
@[simp] theorem pathSignature_add_const (γ : ℝ → E) (c : E) (a b : ℝ)
    (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature (fun t ↦ γ t + c) a b w = pathSignature γ a b w := by
  have hc (d : E) : IsPiecewiseC1On (fun _ : ℝ ↦ d) a b :=
    IsPiecewiseC1On.of_contDiffOn (contDiff_const (c := d)).contDiffOn
  by_cases hγ : IsPiecewiseC1On γ a b
  · exact sig_ext (hγ.add (hc c)) hγ (iteratedIntegral_add_const γ c a b) w
  · rw [pathSignature_eq_counit_of_not_isPiecewiseC1On fun hh ↦ hγ <| by
        simpa only [add_neg_cancel_right] using hh.add (hc (-c)),
      pathSignature_eq_counit_of_not_isPiecewiseC1On hγ]
/-- Naturality of iterated integrals under a continuous linear map `L : E →L[ℝ] F`. -/
theorem iteratedIntegral_comp_continuousLinearMap (L : E →L[ℝ] F) {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ F), iteratedIntegral (L ∘ γ) a b k φ =
      iteratedIntegral γ a b k (fun i ↦ ContinuousLinearMap.lcomp ℝ L (φ i))
  | 0, _ => by simp
  | k + 1, φ => by
    rw [iteratedIntegral_succ, iteratedIntegral_succ]
    obtain ⟨p, hp⟩ := hγ.exists_finset_differentiableAt
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (p.countable_toSet.measure_zero _), compl_mem_ae_iff.mpr
      ((by simp : ({min a b, max a b} : Set ℝ).Countable).measure_zero _)] with t htp htb htu
    have htIoo := mem_Ioo_of_uIoc_ne htu htb
    rw [iteratedIntegral_comp_continuousLinearMap L (hγ.mono (uIcc_subset_uIcc left_mem_uIcc
        (Icc_min_max.subset (Ioo_subset_Icc_self htIoo)))) k (Fin.init φ),
      (L.hasFDerivAt.comp_hasDerivAt t (hp t ⟨htIoo, htp⟩).hasDerivAt).deriv]; rfl
/-- Functoriality of `pathSignature` under a continuous linear map `L : E →L[ℝ] F`. -/
theorem pathSignature_comp_continuousLinearMap (L : E →L[ℝ] F) {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (w : TensorWords ℝ (StrongDual ℝ F)) :
    pathSignature (L ∘ γ) a b w =
      pathSignature γ a b (TensorWords.map (ContinuousLinearMap.lcomp ℝ L) w) :=
  have hmap : pathSignature (L ∘ γ) a b =
      pathSignature γ a b ∘ₗ TensorWords.map (ContinuousLinearMap.lcomp ℝ L) :=
    TensorWords.linearMap_ext ℝ (StrongDual ℝ F) fun k φ ↦ by
      have hLγ := L.contDiff.contDiffOn.comp_isPiecewiseC1On hγ (mapsTo_univ _ _)
      simp only [LinearMap.comp_apply, TensorWords.map_of_tprod, pathSignature_of_tprod hLγ,
        pathSignature_of_tprod hγ, iteratedIntegral_comp_continuousLinearMap L hγ]
  LinearMap.congr_fun hmap w
private lemma isPiecewiseC1On_comp_pos_mul {γ : ℝ → E} {a b c : ℝ} (hc : 0 < c)
    (hγ : IsPiecewiseC1On γ (c * a) (c * b)) : IsPiecewiseC1On (fun t ↦ γ (c * t)) a b := by
  obtain ⟨p, hp, hC1⟩ := hγ.exists_breakpoints
  have hmem {t : ℝ} (ht : t ∈ uIcc a b) : c * t ∈ uIcc (c * a) (c * b) := by
    rw [← Icc_min_max] at ht ⊢
    rw [← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le]
    exact ⟨mul_le_mul_of_nonneg_left ht.1 hc.le, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  refine IsPiecewiseC1On.of_breakpoints (hγ.continuousOn.comp
      (continuous_const_mul c).continuousOn fun _ ht ↦ hmem ht)
    (p.image (· / c)) (fun x hx ↦ ?_) fun u v huv hdisj ↦ ?_
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hy' := hp hy; rw [← mul_min_of_nonneg _ _ hc.le, ← mul_max_of_nonneg _ _ hc.le] at hy'
    exact ⟨(lt_div_iff₀ hc).2 (by linarith [hy'.1]), (div_lt_iff₀ hc).2 (by linarith [hy'.2])⟩
  · refine (hC1 (c * u) (c * v) (fun s hs ↦ ?_) ?_).comp (contDiff_const.mul
        contDiff_id).contDiffOn fun _ ht ↦
      ⟨mul_le_mul_of_nonneg_left ht.1 hc.le, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
    · simpa only [mul_div_cancel₀ s hc.ne'] using hmem (huv (show s / c ∈ Icc u v from
        ⟨(le_div_iff₀ hc).2 (mul_comm u c ▸ hs.1), (div_le_iff₀ hc).2 (mul_comm v c ▸ hs.2)⟩))
    · rw [Set.disjoint_left] at hdisj ⊢; intro y hyp hy
      exact hdisj (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hyp))
        ⟨(lt_div_iff₀ hc).2 (mul_comm u c ▸ hy.1), (div_lt_iff₀ hc).2 (mul_comm v c ▸ hy.2)⟩
private lemma isPiecewiseC1On_comp_mul_left {γ : ℝ → E} {a b c : ℝ}
    (hγ : IsPiecewiseC1On γ (c * a) (c * b)) : IsPiecewiseC1On (fun t ↦ γ (c * t)) a b := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simpa only [zero_sub, mul_neg, neg_mul, neg_neg] using (isPiecewiseC1On_comp_pos_mul
      (neg_pos.mpr hc) (show IsPiecewiseC1On γ ((-c) * (-a)) ((-c) * (-b)) from by
        simpa only [neg_mul_neg] using hγ)).comp_const_sub 0
  · simpa only [zero_mul] using
      IsPiecewiseC1On.of_contDiffOn (contDiff_const (c := γ 0)).contDiffOn
  · exact isPiecewiseC1On_comp_pos_mul hc hγ
/-- Affine parameter reparametrization preserves `TauCeti.IsPiecewiseC1On`. -/
theorem isPiecewiseC1On_comp_affine {γ : ℝ → E} {a b : ℝ} (c d : ℝ)
    (hγ : IsPiecewiseC1On γ (c * a + d) (c * b + d)) :
    IsPiecewiseC1On (fun t ↦ γ (c * t + d)) a b := by
  have htrans := hγ.comp_add_const d; rw [add_sub_cancel_right, add_sub_cancel_right] at htrans
  exact isPiecewiseC1On_comp_mul_left htrans
/-- Affine parameter change `t ↦ γ (c * t + d)` (`c ≠ 0`) shifts `pathSignature` endpoints. -/
theorem pathSignature_comp_affine {γ : ℝ → E} {a b c : ℝ} (hc : c ≠ 0) (d : ℝ)
    (hγ : IsPiecewiseC1On γ (c * a + d) (c * b + d)) (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature (fun t ↦ γ (c * t + d)) a b w = pathSignature γ (c * a + d) (c * b + d) w :=
  sig_ext (isPiecewiseC1On_comp_affine c d hγ) hγ (iteratedIntegral_comp_affine γ hc d a b) w
end SignatureLinear

/-! ### 4. Chen's identity, path concatenation, Ree's shuffle identity, and time reversal -/
section PathConcat
variable {E : Type*}

/-- Dyadic concatenation of two paths `γ₁, γ₂ : ℝ → E` parameterized on `[0, 1]`. -/
noncomputable def pathConcat (γ₁ γ₂ : ℝ → E) (t : ℝ) : E :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
/-- Definitional expansion of `pathConcat`. -/
theorem pathConcat_def (γ₁ γ₂ : ℝ → E) (t : ℝ) :
    pathConcat γ₁ γ₂ t = if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1) := by rfl
/-- Evaluation of `pathConcat γ₁ γ₂` on the first half `t ≤ 1 / 2`. -/
theorem pathConcat_of_le (γ₁ γ₂ : ℝ → E) {t : ℝ} (ht : t ≤ 1 / 2) :
    pathConcat γ₁ γ₂ t = γ₁ (2 * t) := by
  rw [pathConcat_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
/-- Evaluation of `pathConcat γ₁ γ₂` on the second half `1 / 2 < t`. -/
theorem pathConcat_of_gt (γ₁ γ₂ : ℝ → E) {t : ℝ} (ht : 1 / 2 < t) :
    pathConcat γ₁ γ₂ t = γ₂ (2 * t - 1) := by
  rw [pathConcat_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]
/-- At `t = 0`, `pathConcat γ₁ γ₂ 0 = γ₁ 0`. -/
@[simp] theorem pathConcat_zero (γ₁ γ₂ : ℝ → E) : pathConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [pathConcat_of_le _ _ (by norm_num), mul_zero]
/-- At `(2 : ℝ)⁻¹`, `pathConcat γ₁ γ₂ (2 : ℝ)⁻¹ = γ₁ 1`. -/
@[simp] theorem pathConcat_half (γ₁ γ₂ : ℝ → E) : pathConcat γ₁ γ₂ (2 : ℝ)⁻¹ = γ₁ 1 := by
  rw [pathConcat_of_le _ _ (by norm_num)]; norm_num
/-- At `t = 1`, `pathConcat γ₁ γ₂ 1 = γ₂ 1`. -/
@[simp] theorem pathConcat_one (γ₁ γ₂ : ℝ → E) : pathConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [pathConcat_of_gt _ _ (by norm_num)]; norm_num
end PathConcat

section ChenReeReversal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable abbrev singleTW {M : Type*} [AddCommMonoid M] [Module ℝ M] (a : M) :
    TensorWords ℝ M := twOf 1 ![a]
private lemma continuousOn_iteratedIntegral_on_second {γ : ℝ → E} {a c b : ℝ}
    (h₁ : IsPiecewiseC1On γ a c) (h₂ : IsPiecewiseC1On γ c b) (k : ℕ)
    (φ : Fin k → StrongDual ℝ E) : ContinuousOn (fun t ↦ iteratedIntegral γ a t k φ) (uIcc c b) :=
  have hpair : ∀ x ∈ ({a, c, b} : Finset ℝ), ∀ y ∈ ({a, c, b} : Finset ℝ),
      IsPiecewiseC1On γ x y := fun x hx y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact isPiecewiseC1On_self γ _ | exact h₁ | exact h₂ | exact h₁.symm |
        exact h₂.symm | exact h₁.trans h₂ | exact (h₁.trans h₂).symm
  (continuousOn_and_intervalIntegrable_of_mem (hpair _ (by simp only [min_def]; split_ifs <;>
    simp) _ (by simp only [max_def]; split_ifs <;> simp)) (mem_uIcc.mpr (.inl
      ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩))
    k φ).1.mono (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨(min_le_left _ _).trans (min_le_right _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩))
    (mem_uIcc.mpr (.inl ⟨min_le_right _ _, le_max_right _ _⟩)))
private lemma iteratedIntegral_cast (γ : ℝ → E) (a b : ℝ) {m n : ℕ} (h : m = n)
    (φ : Fin m → StrongDual ℝ E) : iteratedIntegral γ a b m φ =
      iteratedIntegral γ a b n (fun i ↦ φ (Fin.cast h.symm i)) := by subst h; rfl
/-- **Chen's identity on iterated integrals.** Splits `iteratedIntegral γ a b` at `c`. -/
theorem iteratedIntegral_chen {γ : ℝ → E} {a c b : ℝ}
    (h₁ : IsPiecewiseC1On γ a c) (h₂ : IsPiecewiseC1On γ c b) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E), iteratedIntegral γ a b k φ =
      ∑ j : Fin (k + 1), iteratedIntegral γ a c j.val
          (fun i ↦ φ (Fin.castLE (by have := j.isLt; omega) i)) *
        iteratedIntegral γ c b (k - j.val) (fun i ↦ φ ⟨j.val + i.val, by have := i.isLt; omega⟩)
  | 0, φ => by simp
  | k + 1, φ => by
    let pref (j : Fin (k + 1)) (i : Fin j.val) :=
      φ (Fin.castLE (Nat.succ_le_of_lt j.isLt) i.castSucc)
    let suf (j : Fin (k + 1)) (i : Fin (k - j.val)) :=
      φ ⟨j.val + i.val, by have := i.isLt; omega⟩
    have hterm (j : Fin (k + 1)) : (∫ t in c..b, iteratedIntegral γ a c j.val (pref j) *
          (iteratedIntegral γ c t (k - j.val) (suf j) * φ (Fin.last k) (deriv γ t))) =
        iteratedIntegral γ a c j.val (fun i ↦ φ (Fin.castLE j.isLt.le i)) *
          iteratedIntegral γ c b (k + 1 - j.val)
            (fun i ↦ φ ⟨j.val + i.val, by have := i.isLt; omega⟩) := by
      have hlen : k + 1 - j.val = (k - j.val) + 1 := by have := j.isLt; omega
      rw [intervalIntegral.integral_const_mul]; congr 1
      rw [iteratedIntegral_cast γ c b hlen, iteratedIntegral_succ]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [congrArg φ (Fin.ext (by simp [Fin.val_last]; omega) :
          ⟨j.val + (Fin.cast hlen.symm (Fin.last (k - j.val))).val, by omega⟩ = Fin.last k)]; rfl
    rw [iteratedIntegral_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_iteratedIntegral_mul h₁ k (Fin.init φ) _ right_mem_uIcc)
      (intervalIntegrable_continuousOn_mul_clm_deriv h₂
        (continuousOn_iteratedIntegral_on_second h₁ h₂ k (Fin.init φ)) _),
      show ∫ t in c..b, iteratedIntegral γ a t k (Fin.init φ) * φ (Fin.last k) (deriv γ t) =
        ∫ t in c..b, ∑ j : Fin (k + 1), iteratedIntegral γ a c j.val (pref j) *
          (iteratedIntegral γ c t (k - j.val) (suf j) * φ (Fin.last k) (deriv γ t)) from
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [iteratedIntegral_chen h₁ (h₂.mono (uIcc_subset_uIcc left_mem_uIcc ht)) k _,
            Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]; rfl,
      intervalIntegral.integral_finsetSum fun j _ ↦ (intervalIntegrable_iteratedIntegral_mul h₂
        (k - j.val) (suf j) _ right_mem_uIcc).const_mul _,
      Finset.sum_congr rfl fun j _ ↦ hterm j, add_comm]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1; rw [← iteratedIntegral_succ, iteratedIntegral_cast γ a c (Fin.val_last (k + 1)),
      iteratedIntegral_cast γ c b (show k + 1 - (Fin.last (k + 1)).val = 0 by simp),
      iteratedIntegral_zero, mul_one]
    exact congrArg (iteratedIntegral γ a c (k + 1)) (funext fun i ↦ congrArg φ (Fin.ext rfl))
/-- **Chen's identity on tensor words.** -/
theorem pathSignature_chen {γ : ℝ → E} {a c b : ℝ}
    (h₁ : IsPiecewiseC1On γ a c) (h₂ : IsPiecewiseC1On γ c b)
    (w : TensorWords ℝ (StrongDual ℝ E)) : pathSignature γ a b w = LinearMap.mul' ℝ ℝ
      (TensorProduct.map (pathSignature γ a c) (pathSignature γ c b)
        (TensorWords.deconcatenation ℝ (StrongDual ℝ E) w)) :=
  have hmap : pathSignature γ a b = LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map (pathSignature γ a c)
      (pathSignature γ c b) ∘ₗ TensorWords.deconcatenation ℝ (StrongDual ℝ E) :=
    TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun k φ ↦ by
      simp only [LinearMap.comp_apply, pathSignature_of_tprod (h₁.trans h₂),
        TensorWords.deconcatenation_of, TensorWords.deconcatenationComponent_tprod, map_sum,
        TensorProduct.map_tmul, LinearMap.mul'_apply, pathSignature_of_tprod h₁,
        pathSignature_of_tprod h₂]; exact iteratedIntegral_chen h₁ h₂ k φ
  LinearMap.congr_fun hmap w
/-- Convolution-algebra form of Chen's identity in `WithConv`. -/
theorem toConv_pathSignature_chen {γ : ℝ → E} {a c b : ℝ}
    (h₁ : IsPiecewiseC1On γ a c) (h₂ : IsPiecewiseC1On γ c b) :
    WithConv.toConv (pathSignature γ a b) =
      WithConv.toConv (pathSignature γ a c) * WithConv.toConv (pathSignature γ c b) :=
  WithConv.ext (TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun k φ ↦ by
    simpa only [WithConv.ofConv_toConv, LinearMap.convMul_apply,
      TensorWords.comul_eq_deconcatenation] using pathSignature_chen h₁ h₂ (twOf k φ))
/-- Chen's identity at an intermediate parameter `c ∈ uIcc a b`. -/
theorem pathSignature_chen_of_mem_uIcc {γ : ℝ → E} {a b c : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (hc : c ∈ uIcc a b) (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature γ a b w = LinearMap.mul' ℝ ℝ (TensorProduct.map (pathSignature γ a c)
      (pathSignature γ c b) (TensorWords.deconcatenation ℝ (StrongDual ℝ E) w)) :=
  pathSignature_chen (hγ.mono (uIcc_subset_uIcc left_mem_uIcc hc))
    (hγ.mono (uIcc_subset_uIcc hc right_mem_uIcc)) w
/-- Concatenating two matching piecewise-`C¹` paths on `[0, 1]` yields a piecewise-`C¹` path. -/
theorem isPiecewiseC1On_pathConcat {γ₁ γ₂ : ℝ → E} (h₁ : IsPiecewiseC1On γ₁ 0 1)
    (h₂ : IsPiecewiseC1On γ₂ 0 1) (hglue : γ₁ 1 = γ₂ 0) :
    IsPiecewiseC1On (pathConcat γ₁ γ₂) 0 1 := by
  have h1' : IsPiecewiseC1On (fun t ↦ γ₁ (2 * t)) 0 (1 / 2) := by
    simpa only [add_zero] using isPiecewiseC1On_comp_affine 2 0 (by norm_num; exact h₁)
  have h2' : IsPiecewiseC1On (fun t ↦ γ₂ (2 * t - 1)) (1 / 2) 1 := by
    simpa only [← sub_eq_add_neg] using isPiecewiseC1On_comp_affine 2 (-1) (by norm_num; exact h₂)
  exact (h1'.if_le h2' (by norm_num) (by norm_num) (by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self] using hglue)).congr
    fun _ _ ↦ by rw [pathConcat_def]
/-- **Chen's identity for dyadic path concatenation on `[0, 1]`.** -/
theorem pathSignature_pathConcat {γ₁ γ₂ : ℝ → E} (h₁ : IsPiecewiseC1On γ₁ 0 1)
    (h₂ : IsPiecewiseC1On γ₂ 0 1) (hglue : γ₁ 1 = γ₂ 0) (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature (pathConcat γ₁ γ₂) 0 1 w = LinearMap.mul' ℝ ℝ (TensorProduct.map
      (pathSignature γ₁ 0 1) (pathSignature γ₂ 0 1)
      (TensorWords.deconcatenation ℝ (StrongDual ℝ E) w)) := by
  have heq1 : pathSignature (pathConcat γ₁ γ₂) 0 (1 / 2) = pathSignature γ₁ 0 1 :=
    LinearMap.ext fun v ↦ by
      rw [pathSignature_congr (fun t ht ↦ pathConcat_of_le γ₁ γ₂
        ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ ht).2))]
      have haff := pathSignature_comp_affine (by norm_num : (2 : ℝ) ≠ 0) 0
        (show IsPiecewiseC1On γ₁ (2 * 0 + 0) (2 * (1 / 2) + 0) by norm_num; exact h₁) v
      norm_num at haff; simpa only [add_zero] using haff
  have heq2 : pathSignature (pathConcat γ₁ γ₂) (1 / 2) 1 = pathSignature γ₂ 0 1 :=
    LinearMap.ext fun v ↦ by
      rw [pathSignature_congr fun t ht ↦ (eq_or_lt_of_le (uIcc_of_le
          (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ ht).1).elim (fun h ↦ by subst h; simp [hglue])
        (pathConcat_of_gt γ₁ γ₂)]
      have haff := pathSignature_comp_affine (by norm_num : (2 : ℝ) ≠ 0) (-1)
        (show IsPiecewiseC1On γ₂ (2 * (1 / 2) + -1) (2 * 1 + -1) by norm_num; exact h₂) v
      norm_num at haff; rw [show (fun t ↦ γ₂ (2 * t - 1)) = fun t ↦ γ₂ (2 * t + -1) from
        funext fun _ ↦ congrArg γ₂ (sub_eq_add_neg _ _), haff]
  rw [pathSignature_chen_of_mem_uIcc (isPiecewiseC1On_pathConcat h₁ h₂ hglue)
    (show (1 / 2 : ℝ) ∈ uIcc 0 1 by rw [uIcc_of_le zero_le_one]; norm_num) w, heq1, heq2]
/-- Convolution-algebra form of Chen's identity for dyadic path concatenation on `[0, 1]`. -/
theorem toConv_pathSignature_pathConcat {γ₁ γ₂ : ℝ → E}
    (h₁ : IsPiecewiseC1On γ₁ 0 1) (h₂ : IsPiecewiseC1On γ₂ 0 1) (hglue : γ₁ 1 = γ₂ 0) :
    WithConv.toConv (pathSignature (pathConcat γ₁ γ₂) 0 1) =
      WithConv.toConv (pathSignature γ₁ 0 1) * WithConv.toConv (pathSignature γ₂ 0 1) :=
  WithConv.ext (TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun k φ ↦ by
    simpa only [WithConv.ofConv_toConv, LinearMap.convMul_apply,
      TensorWords.comul_eq_deconcatenation] using pathSignature_pathConcat h₁ h₂ hglue (twOf k φ))
private lemma fin_append_single_eq_snoc {M : Type*} {k : ℕ} (φ : Fin k → M) (a : M) :
    Fin.append φ ![a] = Fin.snoc φ a := funext fun i ↦ by
  induction i using Fin.lastCases with
  | cast j => rw [Fin.snoc_castSucc]; exact Fin.append_left φ ![a] j
  | last =>
    have hk : Fin.last k = Fin.natAdd k (0 : Fin 1) := Fin.ext (by simp)
    rw [hk, Fin.append_right φ ![a] 0, ← hk, Fin.snoc_last]; rfl
private lemma mul_single_eq_neg_antipode_prepend {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a : M) (w : TensorWords ℝ M) : w * singleTW a = -TensorWords.antipode ℝ M
      (TensorWords.reducedInclusion ℝ M
        (TensorWords.prepend ℝ M a (TensorWords.antipode ℝ M w))) :=
  LinearMap.congr_fun (TensorWords.linearMap_ext ℝ M fun k φ ↦ by
    simp only [LinearMap.mulRight_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      TensorWords.of_tprod_mul_of_tprod, fin_append_single_eq_snoc, TensorWords.antipode_of,
      PiTensorProduct.reindex_tprod, Fin.revPerm_symm, Fin.revPerm_apply]
    rw [map_smul, TensorWords.prepend_of_tprod, map_smul, TensorWords.reducedInclusion_of,
      map_smul, TensorWords.antipode_of, PiTensorProduct.reindex_tprod, smul_smul, ← pow_add,
      show k + (k + 1) = 2 * k + 1 by omega, show (-1 : ℝ) ^ (2 * k + 1) = -1 by
        rw [pow_add, pow_mul]; norm_num, neg_one_smul, neg_neg]
    exact congrArg (TensorWords.of ℝ M (k + 1)) (congrArg (PiTensorProduct.tprod ℝ)
      (funext fun i ↦ by induction i using Fin.lastCases with
        | cast j => simp [Fin.rev_castSucc, Fin.cons_succ, Fin.rev_rev]
        | last => simp [Fin.rev_last, Fin.cons_zero]).symm) :
    LinearMap.mulRight ℝ (singleTW a) = -(TensorWords.antipode ℝ M ∘ₗ
      TensorWords.reducedInclusion ℝ M ∘ₗ TensorWords.prepend ℝ M a ∘ₗ
        TensorWords.antipode ℝ M)) w
private lemma shuffleMul_mul_single {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b : M) (u v : TensorWords ℝ M) :
    TensorWords.shuffleMul ℝ M (u * singleTW a) (v * singleTW b) =
      TensorWords.shuffleMul ℝ M u (v * singleTW b) * singleTW a +
      TensorWords.shuffleMul ℝ M (u * singleTW a) v * singleTW b := by
  let sh := TensorWords.shuffleMul ℝ M
  have hanti (x : M) (y : TensorWords ℝ M) : TensorWords.antipode ℝ M (y * singleTW x) =
      -TensorWords.reducedInclusion ℝ M
        (TensorWords.prepend ℝ M x (TensorWords.antipode ℝ M y)) := by
    rw [mul_single_eq_neg_antipode_prepend, map_neg, TensorWords.antipode_antipode]
  have hS : TensorWords.antipode ℝ M (sh (u * singleTW a) (v * singleTW b)) =
      TensorWords.antipode ℝ M (sh u (v * singleTW b) * singleTW a +
        sh (u * singleTW a) v * singleTW b) := by
    dsimp only [sh]; rw [TensorWords.antipode_shuffleMul, hanti a u, hanti b v]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [TensorWords.shuffleMul_reducedInclusion_prepend, map_add,
      mul_single_eq_neg_antipode_prepend a (TensorWords.shuffleMul ℝ M u (v * singleTW b)),
      mul_single_eq_neg_antipode_prepend b (TensorWords.shuffleMul ℝ M (u * singleTW a) v)]
    simp only [map_neg, TensorWords.antipode_antipode, TensorWords.antipode_shuffleMul, hanti a u,
      hanti b v, LinearMap.neg_apply, neg_neg]
  simpa only [TensorWords.antipode_antipode] using congrArg (TensorWords.antipode ℝ M) hS
private lemma continuousOn_pathSignature {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) (w : TensorWords ℝ (StrongDual ℝ E)) :
    ContinuousOn (fun s ↦ pathSignature γ a s w) (uIcc a b) := by
  let S : Submodule ℝ (TensorWords ℝ (StrongDual ℝ E)) :=
    { carrier := { v | ContinuousOn (fun s ↦ pathSignature γ a s v) (uIcc a b) }
      zero_mem' := by simpa only [mem_ofPred_eq, map_zero] using continuousOn_const
      add_mem' := fun hu hv ↦ (hu.add hv).congr fun _ _ ↦ by dsimp; rw [map_add]
      smul_mem' := fun r _ hu ↦ ((continuousOn_const (c := r)).mul hu).congr fun _ _ ↦ by
        simp only [Pi.mul_apply, map_smul, smul_eq_mul] }
  have htop : S.mkQ = 0 := TensorWords.linearMap_ext ℝ _ fun k φ ↦ by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (continuousOn_iteratedIntegral hγ k φ).congr fun s hs ↦
      pathSignature_of_tprod (hγ.mono (uIcc_subset_uIcc left_mem_uIcc hs)) k φ
  exact (Submodule.Quotient.mk_eq_zero S).mp (by
    simpa only [Submodule.mkQ_apply, LinearMap.zero_apply] using LinearMap.congr_fun htop w)
private lemma pathSignature_mul_single {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (w : TensorWords ℝ (StrongDual ℝ E)) (ψ : StrongDual ℝ E) {t : ℝ} (ht : t ∈ uIcc a b) :
    pathSignature γ a t (w * singleTW ψ) =
      ∫ s in a..t, pathSignature γ a s w * ψ (deriv γ s) := by
  have hint (v : TensorWords ℝ (StrongDual ℝ E)) :
      IntervalIntegrable (fun s ↦ pathSignature γ a s v * ψ (deriv γ s)) volume a t :=
    (intervalIntegrable_continuousOn_mul_clm_deriv hγ
      (continuousOn_pathSignature hγ v) ψ).mono_set (uIcc_subset_uIcc left_mem_uIcc ht)
  let RHS : TensorWords ℝ (StrongDual ℝ E) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ s in a..t, pathSignature γ a s v * ψ (deriv γ s)
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, add_mul]; exact intervalIntegral.integral_add (hint v₁) (hint v₂)
      map_smul' := fun r v ↦ by
        simp only [map_smul, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul r _ }
  have hmap : pathSignature γ a t ∘ₗ LinearMap.mulRight ℝ (singleTW ψ) = RHS :=
    TensorWords.linearMap_ext ℝ _ fun k φ ↦ by
      simp only [RHS, LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [TensorWords.of_tprod_mul_of_tprod, fin_append_single_eq_snoc, pathSignature_of_tprod
        (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht)), iteratedIntegral_snoc]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [pathSignature_of_tprod (hγ.mono (uIcc_subset_uIcc left_mem_uIcc
          (uIcc_subset_uIcc left_mem_uIcc ht hs)))]
  exact LinearMap.congr_fun hmap w
private lemma hasDerivAt_pathSignature_mul_single_of_breakpoints {γ : ℝ → E} {a b : ℝ}
    (hγ : IsPiecewiseC1On γ a b) {p : Finset ℝ}
    (hC1 : ∀ c d : ℝ, Icc c d ⊆ uIcc a b → Disjoint (↑p : Set ℝ) (Ioo c d) →
      ContDiffOn ℝ 1 γ (Icc c d)) (w : TensorWords ℝ (StrongDual ℝ E)) (ψ : StrongDual ℝ E)
    {t : ℝ} (ht : t ∈ Ioo (min a b) (max a b) \ (↑p : Set ℝ)) :
    HasDerivAt (fun u ↦ pathSignature γ a u (w * singleTW ψ))
      (pathSignature γ a t w * ψ (deriv γ t)) t := by
  obtain ⟨c, d, htcd, hsub, hdisj⟩ :=
    TauCeti.exists_Icc_subset_uIcc_disjoint p.finite_toSet.isClosed ht.1 ht.2
  have hf_cont : ContinuousOn (fun s ↦ pathSignature γ a s w * ψ (deriv γ s)) (Ioo c d) :=
    ((continuousOn_pathSignature hγ w).mono (Ioo_subset_Icc_self.trans hsub)).mul
      (ψ.continuous.comp_continuousOn
        (continuousOn_deriv_of_disjoint_breakpoints hC1 (htcd.1.trans htcd.2) hsub hdisj))
  refine (intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_continuousOn_mul_clm_deriv hγ (continuousOn_pathSignature hγ w)
      ψ).mono_set (uIcc_subset_uIcc left_mem_uIcc (hsub (Ioo_subset_Icc_self htcd))))
    (hf_cont.stronglyMeasurableAtFilter isOpen_Ioo t htcd)
    (hf_cont.continuousAt (isOpen_Ioo.mem_nhds htcd))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htcd] with u hu
  exact pathSignature_mul_single hγ w ψ (hsub (Ioo_subset_Icc_self hu))
private lemma pathSignature_shuffleMul_tprod {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b) :
    ∀ (s m n : ℕ), m + n = s → ∀ (α : Fin m → StrongDual ℝ E) (β : Fin n → StrongDual ℝ E)
      (t : ℝ), t ∈ uIcc a b → pathSignature γ a t (TensorWords.shuffleMul ℝ (StrongDual ℝ E)
          (twOf m α) (twOf n β)) = iteratedIntegral γ a t m α * iteratedIntegral γ a t n β
  | _, 0, n, _, α, β, t, ht => by
    dsimp only [twOf]; rw [of_tprod_zero, TensorWords.one_shuffleMul, pathSignature_of_tprod
      (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht)), iteratedIntegral_zero, one_mul]
  | _, m + 1, 0, _, α, β, t, ht => by
    dsimp only [twOf]; rw [of_tprod_zero, TensorWords.shuffleMul_one, pathSignature_of_tprod
      (hγ.mono (uIcc_subset_uIcc left_mem_uIcc ht)), iteratedIntegral_zero, mul_one]
  | s, m + 1, n + 1, hs, α, β, t, ht => by
    let α₀ := Fin.init α; let a' := α (Fin.last m); let β₀ := Fin.init β; let b' := β (Fin.last n)
    let U := twOf m α₀; let V := twOf n β₀
    have hα : twOf (m + 1) α = U * singleTW a' := by
      rw [TensorWords.of_tprod_mul_of_tprod, fin_append_single_eq_snoc, Fin.snoc_init_self]
    have hβ : twOf (n + 1) β = V * singleTW b' := by
      rw [TensorWords.of_tprod_mul_of_tprod, fin_append_single_eq_snoc, Fin.snoc_init_self]
    let sh := TensorWords.shuffleMul ℝ (StrongDual ℝ E)
    let W := sh (U * singleTW a') (V * singleTW b')
    let F : ℝ → ℝ := fun u ↦ pathSignature γ a u W -
      iteratedIntegral γ a u (m + 1) α * iteratedIntegral γ a u (n + 1) β
    have hsub := uIcc_subset_uIcc left_mem_uIcc ht
    have hγt := hγ.mono hsub; obtain ⟨p, _, hC1⟩ := hγt.exists_breakpoints
    have hF_cont : ContinuousOn F (uIcc a t) := ((continuousOn_pathSignature hγ W).mono hsub).sub
      (((continuousOn_iteratedIntegral hγ (m + 1) α).mono hsub).mul
        ((continuousOn_iteratedIntegral hγ (n + 1) β).mono hsub))
    have hF_deriv : ∀ u ∈ Ioo (min a t) (max a t) \ (↑p : Set ℝ), HasDerivAt F 0 u := fun u hu ↦
      have hu_ab : u ∈ uIcc a b := hsub (Icc_min_max.subset (Ioo_subset_Icc_self hu.1))
      have hW : HasDerivAt (fun x ↦ pathSignature γ a x W) (pathSignature γ a u
          (sh U (V * singleTW b')) * a' (deriv γ u) + pathSignature γ a u
          (sh (U * singleTW a') V) * b' (deriv γ u)) u :=
        ((hasDerivAt_pathSignature_mul_single_of_breakpoints hγt hC1 _ a' hu).add
          (hasDerivAt_pathSignature_mul_single_of_breakpoints hγt hC1 _ b'
            hu)).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
            change pathSignature γ a x W = pathSignature γ a x _ + pathSignature γ a x _
            have hshuf := shuffleMul_mul_single a' b' U V
            dsimp only [W, sh] at hshuf ⊢; rw [hshuf, map_add])
      (hW.sub ((hasDerivAt_iteratedIntegral_of_breakpoints hγt hC1 m α hu).mul
        (hasDerivAt_iteratedIntegral_of_breakpoints hγt hC1 n β hu))).congr_deriv (by
          rw [show pathSignature γ a u (sh U (V * singleTW b')) =
            iteratedIntegral γ a u m α₀ * iteratedIntegral γ a u (n + 1) β by
              rw [← hβ]; exact pathSignature_shuffleMul_tprod hγ (s - 1) m (n + 1) (by omega)
                α₀ β u hu_ab, show pathSignature γ a u (sh (U * singleTW a') V) =
              iteratedIntegral γ a u (m + 1) α * iteratedIntegral γ a u n β₀ by
                rw [← hα]; exact pathSignature_shuffleMul_tprod hγ (s - 1) (m + 1) n (by omega)
                  α β₀ u hu_ab]; dsimp only [α₀, a', β₀, b']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      hF_cont hF_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero, show F a = 0 from by
      dsimp only [F]; rw [pathSignature_self, TensorWords.counit_shuffleMul, ← hα,
        TensorWords.counit_of_of_ne_zero ℝ _ m.succ_ne_zero, iteratedIntegral_self_succ,
        zero_mul, zero_mul, sub_self], sub_zero] at hftc
    rw [hα, hβ]; exact sub_eq_zero.mp hftc.symm
/-- **Ree's shuffle identity.** `pathSignature γ a b` is multiplicative for `shuffleMul`. -/
theorem pathSignature_shuffleMul {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (u v : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature γ a b (TensorWords.shuffleMul ℝ (StrongDual ℝ E) u v) =
      pathSignature γ a b u * pathSignature γ a b v :=
  have hv' (n : ℕ) (β : Fin n → StrongDual ℝ E) : pathSignature γ a b ∘ₗ
      (TensorWords.shuffleMul ℝ _).flip (twOf n β) = pathSignature γ a b (twOf n β) •
        pathSignature γ a b :=
    TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun m α ↦ by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [pathSignature_shuffleMul_tprod hγ (m + n) m n rfl α β b right_mem_uIcc,
        pathSignature_of_tprod hγ, pathSignature_of_tprod hγ, mul_comm]
  have hmap : pathSignature γ a b ∘ₗ TensorWords.shuffleMul ℝ (StrongDual ℝ E) u =
      pathSignature γ a b u • pathSignature γ a b :=
    TensorWords.linearMap_ext ℝ (StrongDual ℝ E) fun n β ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul,
        mul_comm] using LinearMap.congr_fun (hv' n β) u
  LinearMap.congr_fun hmap v
/-- Path signature bundled as an `ℝ`-algebra homomorphism `ShuffleTensorWords →ₐ[ℝ] ℝ`. -/
noncomputable def pathSignatureAlgHom (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b) :
    ShuffleTensorWords ℝ (StrongDual ℝ E) →ₐ[ℝ] ℝ where
  toFun x := pathSignature γ a b x.ofShuffle
  map_one' := by rw [ShuffleTensorWords.ofShuffle_one, pathSignature_one]
  map_mul' x y := by rw [ShuffleTensorWords.ofShuffle_mul]; exact pathSignature_shuffleMul hγ _ _
  map_zero' := by rw [ShuffleTensorWords.ofShuffle_zero, map_zero]
  map_add' x y := by rw [ShuffleTensorWords.ofShuffle_add, map_add]
  commutes' r := by rw [ShuffleTensorWords.ofShuffle_algebraMap, pathSignature_algebraMap]; rfl
/-- Definitional unfolding of `pathSignatureAlgHom`. -/
theorem pathSignatureAlgHom_def (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b) :
    (pathSignatureAlgHom γ a b hγ).toLinearMap = pathSignature γ a b ∘ₗ
      (ShuffleTensorWords.toShuffle ℝ (StrongDual ℝ E)).symm.toLinearMap := by rfl
/-- Pointwise evaluation of `pathSignatureAlgHom` extracts `x.ofShuffle`. -/
@[simp] theorem pathSignatureAlgHom_apply (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b)
    (x : ShuffleTensorWords ℝ (StrongDual ℝ E)) :
    pathSignatureAlgHom γ a b hγ x = pathSignature γ a b x.ofShuffle := by rfl
/-- Evaluating `pathSignatureAlgHom` on `toShuffle ℝ _ w` recovers `pathSignature γ a b w`. -/
theorem pathSignatureAlgHom_toShuffle (γ : ℝ → E) (a b : ℝ) (hγ : IsPiecewiseC1On γ a b)
    (w : TensorWords ℝ (StrongDual ℝ E)) : pathSignatureAlgHom γ a b hγ
      (ShuffleTensorWords.toShuffle ℝ _ w) = pathSignature γ a b w := by
  rw [pathSignatureAlgHom_apply, ShuffleTensorWords.ofShuffle_toShuffle]
/-- Swapping endpoints composes `pathSignature` with `TensorWords.antipode`. -/
theorem pathSignature_swap {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature γ b a w = pathSignature γ a b (TensorWords.antipode ℝ (StrongDual ℝ E) w) := by
  let σab := pathSignatureAlgHom γ a b hγ; let σba := pathSignatureAlgHom γ b a hγ.symm
  let toSh := ShuffleTensorWords.toShuffle ℝ (StrongDual ℝ E); let toS := toSh.toLinearMap
  have hmul : WithConv.toConv σab * WithConv.toConv σba = 1 := by
    refine WithConv.ext (AlgHom.toLinearMap_injective (WithConv.toConv_injective ?_))
    rw [AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convOne]
    refine WithConv.ext (LinearMap.ext fun x ↦ ?_); simp only [LinearMap.convMul_apply]
    conv_lhs =>
      rw [← ShuffleTensorWords.toShuffle_ofShuffle x, ShuffleTensorWords.comul_toShuffle]
    have hcomp := congrArg (fun f ↦ f (TensorWords.deconcatenation ℝ _ x.ofShuffle))
      (TensorProduct.map_comp σab.toLinearMap σba.toLinearMap toS toS)
    rw [show σab.toLinearMap ∘ₗ toS = pathSignature γ a b from
        LinearMap.ext (fun _ ↦ by simp [σab, toS, toSh]),
      show σba.toLinearMap ∘ₗ toS = pathSignature γ b a from
        LinearMap.ext (fun _ ↦ by simp [σba, toS, toSh]), LinearMap.comp_apply] at hcomp
    change LinearMap.mul' ℝ ℝ (TensorProduct.map σab.toLinearMap σba.toLinearMap
      (TensorProduct.map toS toS (TensorWords.deconcatenation ℝ _ x.ofShuffle))) = _
    rw [← hcomp, ← pathSignature_chen hγ hγ.symm x.ofShuffle, pathSignature_self,
      LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
      Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ShuffleTensorWords.counit_apply_ofShuffle]
  have happ := congrArg (fun f ↦ f.ofConv (toSh w)) (eq_inv_of_mul_eq_one_right hmul)
  change σba (toSh w) = σab (HopfAlgebra.antipodeAlgHom ℝ _ (toSh w)) at happ
  simpa only [σab, σba, toSh, pathSignatureAlgHom_toShuffle, HopfAlgebra.antipodeAlgHom_apply,
    ShuffleTensorWords.hopfAlgebra_antipode_eq, ShuffleTensorWords.antipode_toShuffle] using happ
/-- **Time reversal of the path signature.** Reversing `γ` composes with
`TensorWords.antipode`. -/
theorem pathSignature_reverse {γ : ℝ → E} {a b : ℝ} (hγ : IsPiecewiseC1On γ a b)
    (w : TensorWords ℝ (StrongDual ℝ E)) : pathSignature (fun t ↦ γ (a + b - t)) a b w =
      pathSignature γ a b (TensorWords.antipode ℝ (StrongDual ℝ E) w) := by
  have hc := pathSignature_comp_affine (neg_ne_zero.mpr one_ne_zero) (a + b)
    (show IsPiecewiseC1On γ ((-1) * a + (a + b)) ((-1) * b + (a + b)) by
      convert hγ.symm using 1 <;> ring) w
  rw [show (fun t ↦ γ ((-1) * t + (a + b))) = (fun t ↦ γ (a + b - t)) from
      funext fun _ ↦ congrArg γ (by ring), show (-1 : ℝ) * a + (a + b) = b by ring,
    show (-1 : ℝ) * b + (a + b) = a by ring] at hc; rw [hc, pathSignature_swap hγ]
end ChenReeReversal

/-! ### 5. Linear and polygonal paths, subdivision invariance, and Weak Chen--Chow -/
section Polygonal
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every affine line segment `AffineMap.lineMap x y` is piecewise-`C¹` on any interval `a..b`. -/
theorem isPiecewiseC1On_lineMap (x y : E) (a b : ℝ) :
    IsPiecewiseC1On (AffineMap.lineMap x y) a b := by
  rw [show (AffineMap.lineMap x y : ℝ → E) = fun t ↦ t • (y - x) + x from
    funext (AffineMap.lineMap_apply_module' x y)]
  exact IsPiecewiseC1On.of_contDiffOn
    ((contDiff_id.smul contDiff_const).add contDiff_const).contDiffOn
private lemma deriv_lineMap (x y : E) (t : ℝ) : deriv (AffineMap.lineMap x y) t = y - x := by
  rw [show (AffineMap.lineMap x y : ℝ → E) = fun s ↦ s • (y - x) + x from
    funext (AffineMap.lineMap_apply_module' x y)]
  simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const (y - x)).add_const x).deriv
/-- Exact degree-`k` iterated integral along `AffineMap.lineMap x y` over `0..u`. -/
theorem iteratedIntegral_lineMap_right (x y : E) (u : ℝ) :
    ∀ (k : ℕ) (φ : Fin k → StrongDual ℝ E), iteratedIntegral (AffineMap.lineMap x y) 0 u k φ =
      u ^ k / (Nat.factorial k : ℝ) * ∏ i : Fin k, φ i (y - x)
  | 0, φ => by simp
  | k + 1, φ => by
    rw [iteratedIntegral_succ, show (fun t ↦ iteratedIntegral (AffineMap.lineMap x y) 0 t k
        (Fin.init φ) * φ (Fin.last k) (deriv (AffineMap.lineMap x y) t)) = fun t ↦ t ^ k *
        ((Nat.factorial k : ℝ)⁻¹ * ∏ i : Fin (k + 1), φ i (y - x)) from funext fun t ↦ by
          rw [iteratedIntegral_lineMap_right x y t k (Fin.init φ), deriv_lineMap,
            Fin.prod_univ_castSucc]; simp only [Fin.init_def, div_eq_mul_inv]; ring,
      intervalIntegral.integral_mul_const, integral_pow, zero_pow k.succ_ne_zero, sub_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    have : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp
/-- Degree-`k` iterated integral along `AffineMap.lineMap x y` on `[0, 1]`. -/
@[simp] theorem iteratedIntegral_lineMap (x y : E) (k : ℕ) (φ : Fin k → StrongDual ℝ E) :
    iteratedIntegral (AffineMap.lineMap x y) 0 1 k φ =
      (Nat.factorial k : ℝ)⁻¹ * ∏ i : Fin k, φ i (y - x) := by
  simpa using iteratedIntegral_lineMap_right x y 1 k φ
/-- Signature of `AffineMap.lineMap x y` on `[0, 1]` evaluated on a pure tensor word. -/
@[simp] theorem pathSignature_lineMap (x y : E) (k : ℕ) (φ : Fin k → StrongDual ℝ E) :
    pathSignature (AffineMap.lineMap x y) 0 1 (TensorWords.of ℝ (StrongDual ℝ E) k
      (PiTensorProduct.tprod ℝ φ)) = (Nat.factorial k : ℝ)⁻¹ * ∏ i : Fin k, φ i (y - x) := by
  rw [pathSignature_of_tprod (isPiecewiseC1On_lineMap x y 0 1), iteratedIntegral_lineMap]
/-- Uniform polygonal path on `[0, 1]` through `x 0, ..., x n` at nodes `j / n`. -/
noncomputable def polygonalPath : {n : ℕ} → (Fin (n + 1) → E) → ℝ → E
  | 0, x, _ => x 0
  | n + 1, x, t => TauCeti.polygonalInterp (IntervalSubdivision.uniform
      (zero_le_one : (0 : ℝ) ≤ 1) (n + 1) (Nat.succ_pos n)).pts x t
/-- Unfolding of `polygonalPath` for a single vertex (`n = 0`). -/
theorem polygonalPath_zero_dim (x : Fin 1 → E) (t : ℝ) : polygonalPath x t = x 0 := by rfl
/-- Unfolding of `polygonalPath` for `n + 1` segments. -/
theorem polygonalPath_succ {n : ℕ} (x : Fin (n + 2) → E) (t : ℝ) :
    polygonalPath x t = TauCeti.polygonalInterp (IntervalSubdivision.uniform
      (zero_le_one : (0 : ℝ) ≤ 1) (n + 1) (Nat.succ_pos n)).pts x t := by rfl
private noncomputable abbrev unifPts (n : ℕ) (j : Fin (n + 2)) : ℝ :=
  (j : ℝ) / ((n + 1 : ℕ) : ℝ)
private lemma strictMono_div (n : ℕ) : StrictMono (unifPts n) := fun _ _ hij ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)
private noncomputable def unifSubdiv (n : ℕ) : IntervalSubdivision 0 1 :=
  ⟨n + 1, Nat.succ_pos n, unifPts n, (strictMono_div n).monotone, by simp [unifPts], by
    rw [unifPts, Fin.val_last, div_self (by positivity)]⟩
private lemma unifSubdiv_param (n : ℕ) (i : Fin (n + 1)) (t : ℝ) : t = ((i : ℝ) +
    (t - (unifSubdiv n).pts i.castSucc) / ((unifSubdiv n).pts i.succ -
      (unifSubdiv n).pts i.castSucc)) / ((n + 1 : ℕ) : ℝ) := by
  have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (unifSubdiv n).pts i.succ - (unifSubdiv n).pts i.castSucc = ((n + 1 : ℕ) : ℝ)⁻¹ by
    simp only [unifSubdiv, unifPts, Fin.val_succ, Fin.val_castSucc]; push_cast; ring]
  change t = ((i : ℝ) + (t - (i : ℝ) / _) / _) / _; field_simp; ring
private lemma polygonalPath_succ_eq {n : ℕ} (x : Fin (n + 2) → E) :
    polygonalPath x = TauCeti.polygonalInterp (unifPts n) x := funext fun t ↦ by
  rw [polygonalPath_succ]; exact congrFun (congrArg (fun s ↦ TauCeti.polygonalInterp s x)
    (funext fun j ↦ by simp [IntervalSubdivision.uniform_pts, unifPts, div_eq_mul_inv])) t
/-- At each uniform node `j / n`, `polygonalPath x` passes through `x j`. -/
theorem polygonalPath_node {n : ℕ} (x : Fin (n + 1) → E) (j : Fin (n + 1)) :
    polygonalPath x ((j : ℝ) / (n : ℝ)) = x j := by
  cases n with
  | zero => rw [polygonalPath_zero_dim, Fin.eq_zero j]
  | succ n =>
    rw [polygonalPath_succ_eq]; exact TauCeti.polygonalInterp_node (strictMono_div n) x j
/-- Every polygonal path starts at `x 0`. -/
@[simp] theorem polygonalPath_zero {n : ℕ} (x : Fin (n + 1) → E) : polygonalPath x 0 = x 0 := by
  simpa only [Fin.val_zero, Nat.cast_zero, zero_div] using polygonalPath_node x 0
/-- Every polygonal path ends at `x (Fin.last n)`. -/
@[simp] theorem polygonalPath_one {n : ℕ} (x : Fin (n + 1) → E) :
    polygonalPath x 1 = x (Fin.last n) := by
  cases n with
  | zero => rw [polygonalPath_zero_dim, Fin.last_zero]
  | succ n => simpa only [Fin.val_last, div_self (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
      using polygonalPath_node x (Fin.last (n + 1))
/-- On each uniform cell `i : Fin n`, `polygonalPath x` parametrizes `AffineMap.lineMap`. -/
theorem polygonalPath_eq_lineMap {n : ℕ} (x : Fin (n + 1) → E) (i : Fin n) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : polygonalPath x (((i : ℝ) + u) / (n : ℝ)) =
      AffineMap.lineMap (x i.castSucc) (x i.succ) u := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [polygonalPath_succ_eq, show ((i : ℝ) + u) / ((n + 1 : ℕ) : ℝ) =
      AffineMap.lineMap (unifPts n i.castSucc) (unifPts n i.succ) u from by
        simp only [unifPts, AffineMap.lineMap_apply_module', Fin.val_castSucc, Fin.val_succ,
          Nat.cast_add, Nat.cast_one]; ring]
    exact TauCeti.polygonalInterp_lineMap (strictMono_div n) x i hu
/-- Every `polygonalPath` is continuous on `ℝ`. -/
theorem continuous_polygonalPath {n : ℕ} (x : Fin (n + 1) → E) :
    Continuous (polygonalPath x) := by
  cases n with
  | zero => simpa only [show polygonalPath x = fun _ ↦ x 0 from
      funext (polygonalPath_zero_dim x)] using continuous_const
  | succ n =>
    rw [polygonalPath_succ_eq]; exact TauCeti.continuous_polygonalInterp (strictMono_div n) x
/-- Every `polygonalPath` is piecewise-`C¹` on `[0, 1]`. -/
theorem isPiecewiseC1On_polygonalPath {n : ℕ} (x : Fin (n + 1) → E) :
    IsPiecewiseC1On (polygonalPath x) 0 1 := by
  cases n with
  | zero => exact IsPiecewiseC1On.of_contDiffOn (contDiff_const (c := x 0)).contDiffOn
  | succ n =>
    have hs := strictMono_div n
    refine TauCeti.IsPolygonalOnInterval.isPiecewiseC1On ⟨n + 1, Nat.succ_pos n, unifPts n, hs,
      (unifSubdiv n).pts_zero, (unifSubdiv n).pts_last, fun i t ht ↦ ?_⟩
    rw [polygonalPath_succ_eq, TauCeti.polygonalInterp_node hs, TauCeti.polygonalInterp_node hs,
      TauCeti.polygonalInterp_eq_secantAffineMap hs x i ht, TauCeti.secantAffineMap_apply]
    congr 2; rw [inv_mul_eq_div]
/-- Postcomposing a polygonal path with a continuous linear map `L` transforms vertices by `L`. -/
theorem polygonalPath_comp_continuousLinearMap {n : ℕ} (L : E →L[ℝ] F) (x : Fin (n + 1) → E) :
    polygonalPath (L ∘ x) = L ∘ polygonalPath x := by
  cases n with
  | zero => funext _; rfl
  | succ n =>
    have hs := strictMono_div n
    funext t; rw [Function.comp_apply, polygonalPath_succ_eq, polygonalPath_succ_eq]
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [TauCeti.polygonalInterp_of_le_first _ (by simpa [unifPts] using ht0),
        TauCeti.polygonalInterp_of_le_first _ (by simpa [unifPts] using ht0), Function.comp_apply]
    · rcases le_or_gt 1 t with ht1 | ht1
      · have h1 : unifPts n (Fin.last (n + 1)) ≤ t := by
          rw [unifPts, Fin.val_last, div_self (by positivity)]; exact ht1
        rw [TauCeti.polygonalInterp_of_last_le hs _ h1,
          TauCeti.polygonalInterp_of_last_le hs _ h1, Function.comp_apply]
      · obtain ⟨i, hi⟩ := (unifSubdiv n).exists_mem_Icc ⟨ht0.le, ht1.le⟩
        let i' : Fin (n + 1) := i
        rw [TauCeti.polygonalInterp_eq_secantAffineMap hs _ i' hi,
          TauCeti.polygonalInterp_eq_secantAffineMap hs _ i' hi]
        simp [TauCeti.secantAffineMap_apply]
/-- The path signature of the uniform polygonal path through `x : Fin (n + 1) → E`. -/
noncomputable def polygonalSignature {n : ℕ} (x : Fin (n + 1) → E) :
    TensorWords ℝ (StrongDual ℝ E) →ₗ[ℝ] ℝ := pathSignature (polygonalPath x) 0 1
/-- Definitional expansion of `polygonalSignature`. -/
theorem polygonalSignature_def {n : ℕ} (x : Fin (n + 1) → E) :
    polygonalSignature x = pathSignature (polygonalPath x) 0 1 := by rfl
/-- Evaluation of `polygonalSignature x` on a pure tensor word. -/
@[simp] theorem polygonalSignature_of_tprod {n : ℕ} (x : Fin (n + 1) → E) (k : ℕ)
    (φ : Fin k → StrongDual ℝ E) :
    polygonalSignature x (TensorWords.of ℝ (StrongDual ℝ E) k (PiTensorProduct.tprod ℝ φ)) =
      iteratedIntegral (polygonalPath x) 0 1 k φ := by
  rw [polygonalSignature_def, pathSignature_of_tprod (isPiecewiseC1On_polygonalPath x)]
/-- A constant single-vertex polygonal path has signature equal to the counit. -/
@[simp] theorem polygonalSignature_zero_dim (x : Fin 1 → E) (w : TensorWords ℝ (StrongDual ℝ E)) :
    polygonalSignature x w = TensorWords.counit ℝ (StrongDual ℝ E) w := by
  rw [polygonalSignature_def, show polygonalPath x = fun _ ↦ x 0 from
    funext (polygonalPath_zero_dim x), pathSignature_const]
/-- Naturality of `polygonalSignature` under a continuous linear map `L : E →L[ℝ] F`. -/
theorem polygonalSignature_comp_continuousLinearMap {n : ℕ} (L : E →L[ℝ] F)
    (x : Fin (n + 1) → E) (w : TensorWords ℝ (StrongDual ℝ F)) : polygonalSignature (L ∘ x) w =
      polygonalSignature x (TensorWords.map (ContinuousLinearMap.lcomp ℝ L) w) := by
  rw [polygonalSignature_def, polygonalPath_comp_continuousLinearMap,
    pathSignature_comp_continuousLinearMap L (isPiecewiseC1On_polygonalPath x),
    polygonalSignature_def]
private lemma isPiecewiseC1On_and_toConv_of_pts {γ : ℝ → E} :
    ∀ (m : ℕ) (s : Fin (m + 1) → ℝ), Monotone s →
      (∀ i : Fin m, IsPiecewiseC1On γ (s i.castSucc) (s i.succ)) →
      IsPiecewiseC1On γ (s 0) (s (Fin.last m)) ∧ WithConv.toConv (pathSignature γ (s 0)
        (s (Fin.last m))) = (List.ofFn fun i : Fin m ↦
          WithConv.toConv (pathSignature γ (s i.castSucc) (s i.succ))).prod
  | 0, s, _, _ => by
    rw [Fin.last_zero]; exact ⟨isPiecewiseC1On_self γ (s 0), by
      rw [List.ofFn_zero, List.prod_nil]; ext x
      simp [pathSignature_self, LinearMap.convOne_def, TensorWords.counit_eq_counit]⟩
  | m + 1, s, hs, hγ =>
    have ih := isPiecewiseC1On_and_toConv_of_pts m (fun i ↦ s i.succ)
      (fun _ _ hij ↦ hs (Fin.succ_le_succ_iff.mpr hij)) (fun i ↦ hγ i.succ)
    ⟨(hγ 0).trans ih.1, by
      rw [← Fin.succ_last m, ← Fin.castSucc_zero, toConv_pathSignature_chen (hγ 0) ih.1, ih.2,
        List.ofFn_succ, List.prod_cons]; rfl⟩
/-- Convolution-product decomposition of `pathSignature γ a b` over any subdivision `P`. -/
theorem toConv_pathSignature_eq_listProd_of_subdivision {a b : ℝ} (P : IntervalSubdivision a b)
    {γ : ℝ → E} (hγ : IsPiecewiseC1On γ a b) : WithConv.toConv (pathSignature γ a b) =
      (List.ofFn fun i : Fin P.n ↦
        WithConv.toConv (pathSignature γ (P.pts i.castSucc) (P.pts i.succ))).prod := by
  simpa only [P.pts_zero, P.pts_last] using (isPiecewiseC1On_and_toConv_of_pts P.n P.pts
    P.monotone fun i ↦ hγ.mono (uIcc_subset_uIcc (mem_uIcc.mpr (.inl (P.pts_mem_Icc i.castSucc)))
      (mem_uIcc.mpr (.inl (P.pts_mem_Icc i.succ))))).2
private lemma pathSignature_eq_lineMap_of_eqOn {γ : ℝ → E} {x y : E} {a b : ℝ} (hab : a < b)
    (h : EqOn γ (fun t ↦ AffineMap.lineMap x y ((t - a) / (b - a))) (uIcc a b)) :
    pathSignature γ a b = pathSignature (AffineMap.lineMap x y) 0 1 := LinearMap.ext fun _ ↦ by
  have hba : (b - a)⁻¹ ≠ 0 := inv_ne_zero (sub_pos.mpr hab).ne'
  have ha0 : (b - a)⁻¹ * a + (-a / (b - a)) = 0 := by field_simp; ring
  have hb1 : (b - a)⁻¹ * b + (-a / (b - a)) = 1 := by field_simp; ring
  rw [pathSignature_congr h, show (fun t ↦ AffineMap.lineMap x y ((t - a) / (b - a))) =
      fun t ↦ AffineMap.lineMap x y ((b - a)⁻¹ * t + (-a / (b - a))) from funext fun _ ↦ by
        congr 1; ring, pathSignature_comp_affine hba (-a / (b - a))
      (by rw [ha0, hb1]; exact isPiecewiseC1On_lineMap x y 0 1), ha0, hb1]
/-- **Segment-by-segment Chen factorization of `polygonalSignature`.** -/
theorem toConv_polygonalSignature_eq_listProd {n : ℕ} (x : Fin (n + 1) → E) :
    WithConv.toConv (polygonalSignature x) = (List.ofFn fun i : Fin n ↦
      WithConv.toConv (pathSignature (AffineMap.lineMap (x i.castSucc) (x i.succ)) 0 1)).prod :=
  match n with
  | 0 => by
    rw [List.ofFn_zero, List.prod_nil]; ext w
    simp [polygonalSignature_zero_dim, LinearMap.convOne_def, TensorWords.counit_eq_counit]
  | n + 1 => by
    let P := unifSubdiv n
    rw [polygonalSignature_def,
      toConv_pathSignature_eq_listProd_of_subdivision P (isPiecewiseC1On_polygonalPath x)]
    congr 2; funext i; refine congrArg WithConv.toConv ?_; let i' : Fin (n + 1) := i
    have hlt : P.pts i.castSucc < P.pts i.succ :=
      strictMono_div n (Fin.castSucc_lt_succ (i := i'))
    refine pathSignature_eq_lineMap_of_eqOn hlt fun t ht ↦ ?_; rw [uIcc_of_le hlt.le] at ht
    conv_lhs => rw [unifSubdiv_param n i' t]
    exact polygonalPath_eq_lineMap x i' (P.subintervalRatio_mem_Icc i ht)
/-- Reversing the vertex tuple composes `polygonalSignature` with `TensorWords.antipode`. -/
theorem polygonalSignature_reverse {n : ℕ} (x : Fin (n + 1) → E)
    (w : TensorWords ℝ (StrongDual ℝ E)) : polygonalSignature (fun j ↦ x j.rev) w =
      polygonalSignature x (TensorWords.antipode ℝ (StrongDual ℝ E) w) := by
  rw [polygonalSignature_def, polygonalSignature_def,
    ← pathSignature_reverse (isPiecewiseC1On_polygonalPath x)]
  refine pathSignature_congr (fun t ht ↦ ?_) w; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  cases n with
  | zero => simp [polygonalPath_zero_dim]
  | succ n =>
    let P := unifSubdiv n; obtain ⟨i, hi⟩ := P.exists_mem_Icc ht; let i' : Fin (n + 1) := i
    let u := (t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
    have hu := P.subintervalRatio_mem_Icc i hi
    have ht1 : t = ((i' : ℝ) + u) / ((n + 1 : ℕ) : ℝ) := unifSubdiv_param n i' t
    have hrev : (i'.rev : ℝ) + (i' : ℝ) = n := by norm_cast; rw [Fin.val_rev]; omega
    have ht2 : 0 + 1 - t = ((i'.rev : ℝ) + (1 - u)) / ((n + 1 : ℕ) : ℝ) := by
      have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [ht1]; field_simp; push_cast; linarith
    conv_lhs => rw [ht1]
    conv_rhs => rw [ht2]
    rw [polygonalPath_eq_lineMap (fun j ↦ x j.rev) i' hu, polygonalPath_eq_lineMap x i'.rev
      ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩, Fin.rev_castSucc, Fin.rev_succ,
      AffineMap.lineMap_apply_one_sub]
/-- Every piecewise linear interpolant `P.piecewiseLinear γ` is piecewise-`C¹` on `[a, b]`. -/
theorem isPiecewiseC1On_piecewiseLinear {a b : ℝ} (P : IntervalSubdivision a b) (γ : ℝ → E) :
    IsPiecewiseC1On (P.piecewiseLinear γ) a b := by
  have hcell (i : Fin P.n) :
      IsPiecewiseC1On (P.piecewiseLinear γ) (P.pts i.castSucc) (P.pts i.succ) := by
    rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
    · rw [heq]; exact isPiecewiseC1On_self _ _
    · let Δ := P.pts i.succ - P.pts i.castSucc; have hΔ : Δ ≠ 0 := (sub_pos.mpr hlt).ne'
      refine (isPiecewiseC1On_comp_affine Δ⁻¹ (-P.pts i.castSucc / Δ) (by
        rw [show Δ⁻¹ * P.pts i.castSucc + (-P.pts i.castSucc / Δ) = 0 by field_simp; ring,
          show Δ⁻¹ * P.pts i.succ + (-P.pts i.castSucc / Δ) = 1 by dsimp [Δ]; field_simp; ring]
        exact isPiecewiseC1On_lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ)) 0 1)).congr
        fun t ht ↦ ?_
      rw [uIcc_of_le hlt.le] at ht; rw [P.piecewiseLinear_eq_lineMap γ i ht]; congr 1; ring
  simpa only [P.pts_zero, P.pts_last] using
    (isPiecewiseC1On_and_toConv_of_pts P.n P.pts P.monotone hcell).1
/-- Convolution-product formula for the path signature of `P.piecewiseLinear γ` over `a..b`. -/
theorem pathSignature_piecewiseLinear {a b : ℝ} (P : IntervalSubdivision a b) (γ : ℝ → E) :
    WithConv.toConv (pathSignature (P.piecewiseLinear γ) a b) =
      (List.ofFn fun i : Fin P.n ↦ WithConv.toConv (pathSignature
        (AffineMap.lineMap (γ (P.pts i.castSucc)) (γ (P.pts i.succ))) 0 1)).prod := by
  rw [toConv_pathSignature_eq_listProd_of_subdivision P (isPiecewiseC1On_piecewiseLinear P γ)]
  congr 2; funext i; refine congrArg WithConv.toConv ?_
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · rw [heq]; refine LinearMap.ext fun _ ↦ ?_
    rw [pathSignature_self, show (AffineMap.lineMap (γ (P.pts i.succ)) (γ (P.pts i.succ)) :
      ℝ → E) = fun _ ↦ γ (P.pts i.succ) from funext fun _ ↦ by simp, pathSignature_const]
  · refine pathSignature_eq_lineMap_of_eqOn hlt fun _ ht ↦ ?_
    rw [uIcc_of_le hlt.le] at ht; exact P.piecewiseLinear_eq_lineMap γ i ht
/-- **Subdivision invariance.** `pathSignature (P.piecewiseLinear γ) a b` equals
`polygonalSignature (fun j ↦ γ (P.pts j))`. -/
theorem pathSignature_eq_polygonalSignature_of_subdivision {a b : ℝ} (P : IntervalSubdivision a b)
    (γ : ℝ → E) (w : TensorWords ℝ (StrongDual ℝ E)) :
    pathSignature (P.piecewiseLinear γ) a b w = polygonalSignature (fun j ↦ γ (P.pts j)) w :=
  LinearMap.congr_fun (congrArg WithConv.ofConv (show WithConv.toConv
      (pathSignature (P.piecewiseLinear γ) a b) =
      WithConv.toConv (polygonalSignature (fun j ↦ γ (P.pts j))) by
    rw [pathSignature_piecewiseLinear, toConv_polygonalSignature_eq_listProd])) w
private lemma pathSignature_lineMap_subinterval (x y : E) (a b : ℝ) :
    pathSignature (AffineMap.lineMap x y) a b = pathSignature (AffineMap.lineMap
      (AffineMap.lineMap x y a) (AffineMap.lineMap x y b)) 0 1 := LinearMap.ext fun w ↦ by
  rcases eq_or_ne a b with rfl | hab
  · rw [pathSignature_self, show (AffineMap.lineMap (AffineMap.lineMap x y a)
      (AffineMap.lineMap x y a) : ℝ → E) = fun _ ↦ AffineMap.lineMap x y a from
      funext fun _ ↦ by simp, pathSignature_const]
  · have h := pathSignature_comp_affine (a := 0) (b := 1) (sub_ne_zero.mpr hab.symm) a (by
      rw [mul_zero, zero_add, mul_one, sub_add_cancel]; exact isPiecewiseC1On_lineMap x y a b) w
    rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [← h, show (fun t ↦ AffineMap.lineMap x y ((b - a) * t + a)) = AffineMap.lineMap
      (AffineMap.lineMap x y a) (AffineMap.lineMap x y b) from funext fun _ ↦ by
        simp only [AffineMap.lineMap_apply_module']; module]
/-- Splitting an affine segment at `AffineMap.lineMap x y λ` factors its signature in
`WithConv`. -/
theorem pathSignature_lineMap_split (x y : E) (lam : ℝ) :
    WithConv.toConv (pathSignature (AffineMap.lineMap x y) 0 1) =
      WithConv.toConv (pathSignature (AffineMap.lineMap x (AffineMap.lineMap x y lam)) 0 1) *
        WithConv.toConv
          (pathSignature (AffineMap.lineMap (AffineMap.lineMap x y lam) y) 0 1) := by
  rw [toConv_pathSignature_chen (isPiecewiseC1On_lineMap x y 0 lam)
    (isPiecewiseC1On_lineMap x y lam 1), pathSignature_lineMap_subinterval x y 0 lam,
    pathSignature_lineMap_subinterval x y lam 1, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one]
private lemma listProd_split_at {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f : Fin n → M) (g : Fin (n + 1) → M) (i : Fin n),
      (∀ j : Fin n, j < i → g j.castSucc = f j) → g i.castSucc * g i.succ = f i →
      (∀ j : Fin n, i < j → g j.succ = f j) → (List.ofFn g).prod = (List.ofFn f).prod
  | 0, _, _, i, _, _, _ => Fin.elim0 i
  | m + 1, f, g, i, hpre, hmid, hpost => by
    induction i using Fin.cases with
    | zero =>
      conv_lhs => rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      rw [← mul_assoc, ← Fin.castSucc_zero, hmid]
      exact congrArg (f 0 * ·) (congrArg List.prod (congrArg List.ofFn
        (funext fun j ↦ hpost j.succ (Fin.succ_pos j))))
    | succ k =>
      conv_lhs => rw [List.ofFn_succ, List.prod_cons]
      conv_rhs => rw [List.ofFn_succ, List.prod_cons]
      rw [← Fin.castSucc_zero, hpre 0 (Fin.succ_pos k)]
      exact congrArg (f 0 * ·) (listProd_split_at m (f ·.succ) (g ·.succ) k
        (fun j hj ↦ hpre j.succ (Fin.succ_lt_succ_iff.mpr hj)) hmid
        (fun j hj ↦ hpost j.succ (Fin.succ_lt_succ_iff.mpr hj)))
/-- **Collinear vertex insertion invariance.** Inserting a collinear vertex leaves
`polygonalSignature` unchanged. -/
theorem polygonalSignature_insert_lineMap {n : ℕ} (x : Fin (n + 1) → E) (i : Fin n) (lam : ℝ)
    (w : TensorWords ℝ (StrongDual ℝ E)) : polygonalSignature (i.succ.castSucc.insertNth
      (α := fun _ ↦ E) (AffineMap.lineMap (x i.castSucc) (x i.succ) lam) x) w =
      polygonalSignature x w := by
  let p : Fin (n + 2) := i.succ.castSucc; let v := AffineMap.lineMap (x i.castSucc) (x i.succ) lam
  let y : Fin (n + 2) → E := p.insertNth (α := fun _ ↦ E) v x
  have hbelow {k : Fin (n + 1)} (hk : k.castSucc < p) : y k.castSucc = x k := by
    rw [← Fin.succAbove_of_castSucc_lt p k hk]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ E) p v x k
  have habove {k : Fin (n + 1)} (hk : p ≤ k.castSucc) : y k.succ = x k := by
    rw [← Fin.succAbove_of_le_castSucc p k hk]
    exact Fin.insertNth_apply_succAbove (α := fun _ ↦ E) p v x k
  have hsame : y p = v := Fin.insertNth_apply_same (α := fun _ ↦ E) p v x
  have hconv : WithConv.toConv (polygonalSignature y) =
      WithConv.toConv (polygonalSignature x) := by
    rw [toConv_polygonalSignature_eq_listProd, toConv_polygonalSignature_eq_listProd]
    refine listProd_split_at n _ _ i (fun j hj ↦ ?_) ?_ (fun j hj ↦ ?_)
    · rw [hbelow (by simp only [p, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
        show j.castSucc.succ = (j.succ : Fin (n + 1)).castSucc from Fin.ext rfl,
        hbelow (by simp only [p, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
    · rw [hbelow (by simp only [p, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega),
        show i.castSucc.succ = p from Fin.ext rfl, hsame, habove le_rfl,
        ← pathSignature_lineMap_split (x i.castSucc) (x i.succ) lam]
    · rw [show j.succ.castSucc = (j.castSucc : Fin (n + 1)).succ from Fin.ext rfl,
        habove (by simp only [p, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega),
        habove (by simp only [p, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)]
  exact LinearMap.congr_fun (congrArg WithConv.ofConv hconv) w
/-- **Collinear vertex omission invariance.** Removing a collinear interior vertex preserves
`polygonalSignature`. -/
theorem polygonalSignature_omit_collinear {n : ℕ} (x : Fin (n + 2) → E) (i : Fin n) {lam : ℝ}
    (hx : x i.succ.castSucc = AffineMap.lineMap (x i.castSucc.castSucc) (x i.succ.succ) lam)
    (w : TensorWords ℝ (StrongDual ℝ E)) :
    polygonalSignature (i.succ.castSucc.removeNth x) w = polygonalSignature x w := by
  let p : Fin (n + 2) := i.succ.castSucc; let x' : Fin (n + 1) → E := p.removeNth x
  have hrec : p.insertNth (α := fun _ ↦ E) (AffineMap.lineMap (x' i.castSucc) (x' i.succ) lam)
      x' = x := by
    rw [show x' i.castSucc = x i.castSucc.castSucc from by simp [x', Fin.removeNth,
        Fin.succAbove_of_castSucc_lt p i.castSucc (Nat.lt_succ_self i.val)],
      show x' i.succ = x i.succ.succ from by simp [x', Fin.removeNth,
        Fin.succAbove_of_le_castSucc p i.succ le_rfl],
      ← hx, Fin.insertNth_removeNth, Function.update_eq_self]
  have hg := polygonalSignature_insert_lineMap x' i lam w; rw [hrec] at hg; exact hg.symm
private abbrev PolyCut (n k : ℕ) :=
  { c : Fin (n + 1) → Fin (k + 1) // Monotone c ∧ c 0 = 0 ∧ c (Fin.last n) = Fin.last k }
private noncomputable def cutTerm {n k : ℕ} (x : Fin (n + 1) → E)
    (φ : Fin k → StrongDual ℝ E) (c : PolyCut n k) : ℝ :=
  ∏ i : Fin n, ((Nat.factorial ((c.val i.succ).val - (c.val i.castSucc).val) : ℝ)⁻¹ *
    ∏ m : Fin ((c.val i.succ).val - (c.val i.castSucc).val),
      φ ⟨(c.val i.castSucc).val + m.val, by
        have h1 := c.property.1 (Fin.castSucc_le_succ i)
        have h2 := c.property.1 (Fin.le_last i.succ)
        rw [c.property.2.2] at h2; have hm := m.isLt
        simp only [Fin.le_def, Fin.val_last] at h1 h2; omega⟩
        (x i.succ - x i.castSucc))
private lemma prod_fin_congr {α : Type*} [CommMonoid α] {m n : ℕ} (h : m = n) (f : Fin m → α)
    (g : Fin n → α) (hfg : ∀ i : Fin m, f i = g (Fin.cast h i)) :
    ∏ i : Fin m, f i = ∏ i : Fin n, g i := by subst h; exact Finset.prod_congr rfl fun i _ ↦ hfg i
private def cutFiberEquiv (n k : ℕ) (j : Fin (k + 1)) :
    PolyCut n (k - j.val) ≃ { c : PolyCut (n + 1) k // c.val (0 : Fin (n + 1)).succ = j } where
  toFun c' := ⟨⟨Fin.cons 0 fun m ↦ ⟨j.val + (c'.val m).val, by
      have := j.isLt; have := (c'.val m).isLt; omega⟩, fun a b hab ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩; · exact Fin.zero_le _
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
    · exact absurd hab (Fin.succ_pos a).not_ge
    have h := c'.property.1 (Fin.succ_le_succ_iff.mp hab)
    simp only [Fin.le_def, Fin.cons_succ] at h ⊢
    omega, Fin.cons_zero _ _, Fin.ext (by
      have hl := congrArg Fin.val c'.property.2.2; rw [← Fin.succ_last n, Fin.cons_succ]
      simp only [Fin.val_last] at hl ⊢; have := j.isLt; omega)⟩,
    Fin.ext (by simp [c'.property.2.1])⟩
  invFun c := ⟨fun m ↦ ⟨(c.val.val m.succ).val - j.val, by
      have h := c.val.property.1 (Fin.le_last m.succ); rw [c.val.property.2.2] at h
      simp only [Fin.le_def, Fin.val_last] at h; omega⟩, fun _ _ hm ↦ by
    have h := c.val.property.1 (Fin.succ_le_succ_iff.mpr hm)
    simp only [Fin.le_def] at h ⊢; omega,
    Fin.ext (by have hc := congrArg Fin.val c.property; simp only [Fin.val_zero]; omega),
    Fin.ext (by
      have hl := congrArg Fin.val c.val.property.2.2
      have hs := congrArg (fun idx ↦ (c.val.val idx).val) (Fin.succ_last n)
      simp only [Fin.val_last] at hl ⊢; rw [hs, hl])⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ Fin.ext (by simp))
  right_inv c := Subtype.ext (Subtype.ext (funext fun m ↦ by
    rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m, rfl⟩
    · simp [c.val.property.2.1]
    · have hj := c.val.property.1 (Fin.succ_le_succ_iff.mpr (Fin.zero_le m))
      simp only [Fin.le_def, c.property] at hj; exact Fin.ext (by simp [Nat.add_sub_of_le hj])))
/-- **Multi-segment polynomial expansion of `polygonalSignature`.** -/
theorem pathSignature_polygonalPath_apply_eq_sum :
    ∀ {n : ℕ} (x : Fin (n + 1) → E) (k : ℕ) (φ : Fin k → StrongDual ℝ E),
      polygonalSignature x (TensorWords.of ℝ (StrongDual ℝ E) k (PiTensorProduct.tprod ℝ φ)) =
        ∑ c : { c : Fin (n + 1) → Fin (k + 1) //
            Monotone c ∧ c 0 = 0 ∧ c (Fin.last n) = Fin.last k },
          ∏ i : Fin n, ((Nat.factorial ((c.val i.succ).val - (c.val i.castSucc).val) : ℝ)⁻¹ *
            ∏ m : Fin ((c.val i.succ).val - (c.val i.castSucc).val),
              φ ⟨(c.val i.castSucc).val + m.val, by
                have h1 := c.property.1 (Fin.castSucc_le_succ i)
                have h2 := c.property.1 (Fin.le_last i.succ)
                rw [c.property.2.2] at h2; have hm := m.isLt
                simp only [Fin.le_def, Fin.val_last] at h1 h2; omega⟩ (x i.succ - x i.castSucc))
  | 0, x, k, φ => by
    rw [polygonalSignature_zero_dim]; rcases k with _ | k
    · rw [of_tprod_zero, TensorWords.counit_one, Finset.sum_eq_single
        (⟨fun _ ↦ 0, monotone_const, rfl, rfl⟩ : PolyCut 0 0) (fun c _ hc ↦ False.elim (hc
          (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i, c.property.2.1]))))
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]
      refine (Finset.sum_eq_zero fun c _ ↦ False.elim ?_).symm
      exact absurd (congrArg Fin.val (c.property.2.1.symm.trans (by
        simpa [Fin.last_zero] using c.property.2.2))) (by simp)
  | n + 1, x, k, φ => by
    have hev := congrArg (fun f ↦ f.ofConv (twOf k φ)) (show WithConv.toConv
        (polygonalSignature x) = WithConv.toConv (pathSignature (AffineMap.lineMap (x 0) (x 1))
        0 1) * WithConv.toConv (polygonalSignature (fun j : Fin (n + 1) ↦ x j.succ)) by
      rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.prod_cons,
        toConv_polygonalSignature_eq_listProd (fun j : Fin (n + 1) ↦ x j.succ)]; rfl)
    simp only [LinearMap.convMul_apply, TensorWords.comul_eq_deconcatenation,
      TensorWords.deconcatenation_of, TensorWords.deconcatenationComponent_tprod, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply] at hev
    rw [hev]; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Fintype.sum_fiberwise
      (fun c : PolyCut (n + 1) k ↦ c.val (0 : Fin (n + 1)).succ) (cutTerm x φ))
    rw [pathSignature_lineMap, pathSignature_polygonalPath_apply_eq_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (cutFiberEquiv n k j) _ _ fun c' ↦ ?_
    symm; dsimp only [cutTerm]; rw [Fin.prod_univ_succ]; congr 1
    · have hs1 : ((cutFiberEquiv n k j c').val.val (0 : Fin (n + 1)).succ).val -
          ((cutFiberEquiv n k j c').val.val (0 : Fin (n + 1)).castSucc).val = j.val := by
        simp only [cutFiberEquiv, Equiv.coe_fn_mk, Fin.cons_succ, Fin.castSucc_zero,
          Fin.cons_zero, Fin.val_zero, tsub_zero, congrArg Fin.val c'.property.2.1, add_zero]
      exact congrArg₂ (· * ·) (by rw [hs1]) (prod_fin_congr hs1 _ _ fun _ ↦ by
        simp only [cutFiberEquiv, Equiv.coe_fn_mk, Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero,
          zero_add]; rfl)
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hcs : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      have hsub : ((cutFiberEquiv n k j c').val.val i.succ.succ).val -
          ((cutFiberEquiv n k j c').val.val i.succ.castSucc).val =
          (c'.val i.succ).val - (c'.val i.castSucc).val := by
        simp only [cutFiberEquiv, Equiv.coe_fn_mk, hcs, Fin.cons_succ]; omega
      refine congrArg₂ (· * ·) (by rw [hsub]) (prod_fin_congr hsub _ _ fun m ↦ congrArg
        (fun a ↦ φ a _) (Fin.ext (by
          change ((cutFiberEquiv n k j c').val.val i.castSucc.succ).val + m.val =
            j.val + ((c'.val i.castSucc).val + m.val)
          simp only [cutFiberEquiv, Equiv.coe_fn_mk, Fin.cons_succ]; exact Nat.add_assoc _ _ _)))
/-- Scaling vertices of a polygonal path by `r : ℝ` scales degree-`k` tensors by `r ^ k`. -/
theorem polygonalSignature_smul_of {n : ℕ} (r : ℝ) (x : Fin (n + 1) → E) (k : ℕ)
    (z : TensorPower ℝ k (StrongDual ℝ E)) :
    polygonalSignature (fun j ↦ r • x j) (TensorWords.of ℝ (StrongDual ℝ E) k z) =
      r ^ k * polygonalSignature x (TensorWords.of ℝ (StrongDual ℝ E) k z) := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  rw [show (fun j ↦ r • x j) = L ∘ x from rfl, polygonalSignature_comp_continuousLinearMap L x,
    show ContinuousLinearMap.lcomp ℝ L = r • LinearMap.id from by ext ψ v; simp [L],
    TensorWords.map_of, show PiTensorProduct.map (fun _ : Fin k ↦ r • (LinearMap.id :
      StrongDual ℝ E →ₗ[ℝ] StrongDual ℝ E)) z = r ^ k • z from by
      induction z using PiTensorProduct.induction_on with
      | smul_tprod c φ =>
        rw [map_smul, PiTensorProduct.map_tprod, smul_comm]; congr 1
        simp [(PiTensorProduct.tprod ℝ).map_smul_univ]
      | add x₁ x₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, smul_add], map_smul, map_smul, smul_eq_mul]
private noncomputable def stepPath {k : ℕ} (u : Fin k → E) (S : Finset (Fin k))
    (j : Fin (k + 1)) : E := ∑ m : Fin k, if m.val < j.val ∧ m ∈ S then u m else 0
omit [NormedSpace ℝ E] in
private lemma stepPath_sub {k : ℕ} (u : Fin k → E) (S : Finset (Fin k)) (i : Fin k) :
    stepPath u S i.succ - stepPath u S i.castSucc = if i ∈ S then u i else 0 := by
  simp only [stepPath, ← Finset.sum_sub_distrib, Fin.val_succ, Fin.val_castSucc]
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by
    simp [show (m.val < i.val + 1) ↔ (m.val < i.val) from
      by have : m.val ≠ i.val := fun h ↦ hm (Fin.ext h); omega])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  by_cases hi : i ∈ S <;> simp [hi]
private lemma evalPower_tprod {k : ℕ} (u : Fin k → E) (φ : Fin k → StrongDual ℝ E) :
    (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
      polygonalSignature (stepPath u S) (twOf k φ)) = ∏ i : Fin k, φ i (u i) := by
  simp_rw [pathSignature_polygonalPath_apply_eq_sum, Finset.mul_sum]; rw [Finset.sum_comm]
  let idCut : PolyCut k k := ⟨id, monotone_id, rfl, rfl⟩
  rw [Finset.sum_eq_single idCut _ (fun hc ↦ absurd (Finset.mem_univ _) hc)]
  · have hid (i : Fin k) : (idCut.val i.succ).val - (idCut.val i.castSucc).val = 1 := by
      simp [idCut]
    rw [Finset.sum_eq_single Finset.univ _ (fun hu ↦ absurd (Finset.mem_univ _) hu)]
    · simp only [Finset.card_univ, Fintype.card_fin, tsub_self, pow_zero, one_mul]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [stepPath_sub, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h,
        show (Nat.factorial ((idCut.val i.succ).val - (idCut.val i.castSucc).val) : ℝ)⁻¹ = 1 by
          rw [hid i]; simp, one_mul, prod_fin_congr (hid i) _ (fun _ ↦ φ i (u i)) fun m ↦
          congrArg (fun idx ↦ φ idx (u i)) (Fin.ext (by
            have := m.isLt; simp only [idCut, id_eq, Fin.val_succ, Fin.val_castSucc] at this ⊢
            omega))]; simp
    · intro S _ hne; obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ S :=
        Classical.not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hne)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      rw [stepPath_sub, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀,
        prod_fin_congr (hid i₀) _ (fun _ ↦ (0 : ℝ)) fun _ ↦ map_zero _]; simp
  · intro c _ hcne
    by_cases hstep : ∃ i₀ : Fin k, (c.val i₀.succ).val = (c.val i₀.castSucc).val
    · obtain ⟨i₀, hi₀⟩ := hstep
      have hT (S : Finset (Fin k)) :
          cutTerm (stepPath u (insert i₀ S)) φ c = cutTerm (stepPath u S) φ c :=
        Finset.prod_congr rfl fun i _ ↦ by
          by_cases hii₀ : i = i₀; · subst hii₀; simp [hi₀]
          · simp [stepPath_sub, Finset.mem_insert, hii₀]
      change (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) * cutTerm (stepPath u S) φ c) = 0
      rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i₀),
        Finset.sum_powerset_insert (Finset.notMem_erase i₀ _), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Finset.mem_powerset] at hS; have hle := Finset.card_le_card hS
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin] at hle
      have := i₀.isLt; rw [Finset.card_insert_of_notMem fun h ↦
        Finset.notMem_erase i₀ _ (hS h), hT S, show k - S.card = (k - (S.card + 1)) + 1 by omega,
        pow_succ]; ring
    · push Not at hstep
      have hst : StrictMono c.val := Fin.strictMono_iff_lt_succ.mpr fun i ↦
        lt_of_le_of_ne (c.property.1 i.castSucc_le_succ) fun h ↦
          hstep i (congrArg Fin.val h.symm)
      let e := hst.orderIsoOfSurjective c.val (Finite.injective_iff_surjective.mp hst.injective)
      exact absurd (Subtype.ext (funext fun j ↦ by
        simpa [e, StrictMono.coe_orderIsoOfSurjective, idCut] using
          DFunLike.congr_fun (Subsingleton.elim e (OrderIso.refl _)) j)) hcne
private lemma evalPower_eq_zero_contradiction (k : ℕ) (z : TensorPower ℝ k (StrongDual ℝ E))
    (hz0 : z ≠ 0) (hz : ∀ (n : ℕ) (x : Fin (n + 1) → E),
      polygonalSignature x (TensorWords.of ℝ (StrongDual ℝ E) k z) = 0) : False := by
  classical
  let B := Module.Basis.ofVectorSpace ℝ (StrongDual ℝ E)
  let Bk := Basis.piTensorProduct (fun _ : Fin k ↦ B)
  obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr fun h ↦
    hz0 (Bk.repr.injective (h.trans Bk.repr.map_zero.symm))
  let V := (Bk.repr z).support.biUnion fun p ↦ Finset.univ.image p
  have hmem {p : Fin k → _} (hp : p ∈ (Bk.repr z).support) (i : Fin k) : p i ∈ V :=
    Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let ev : E →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x ν ↦ B ν.val x
      map_add' := fun _ _ ↦ funext fun ν ↦ (B ν.val).map_add _ _
      map_smul' := fun _ _ ↦ funext fun ν ↦ (B ν.val).map_smul _ _ }
  have hsurj : LinearMap.range ev = ⊤ := by
    by_contra hne
    obtain ⟨g, hg0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hc : ∀ ν : V, g (Pi.single ν 1) = 0 := Fintype.linearIndependent_iff.mp
      (B.linearIndependent.comp Subtype.val Subtype.val_injective) _ (by
        ext x; have hgx : g (ev x) = 0 := hker (LinearMap.mem_range_self _ x)
        rw [← (Pi.basisFun ℝ V).sum_repr (ev x), map_sum] at hgx
        simpa [ev, Pi.basisFun_repr, Pi.basisFun_apply, mul_comm] using hgx)
    exact hg0 (LinearMap.ext fun f ↦ by
      rw [← (Pi.basisFun ℝ V).sum_repr f, map_sum]; simp [Pi.basisFun_repr, Pi.basisFun_apply, hc])
  choose u hu using fun i : Fin k ↦ LinearMap.mem_range.mp
    (hsurj.symm ▸ Submodule.mem_top : Pi.single ⟨p₀ i, hmem hp₀ i⟩ (1 : ℝ) ∈ LinearMap.range ev)
  let evalPower : TensorPower ℝ k (StrongDual ℝ E) →ₗ[ℝ] ℝ := (∑ S : Finset (Fin k),
    (-1 : ℝ) ^ (k - S.card) • polygonalSignature (stepPath u S)) ∘ₗ TensorWords.of ℝ _ k
  have hev_tprod (p : Fin k → _) : evalPower (Bk p) = ∏ i : Fin k, B (p i) (u i) := by
    simp only [evalPower, LinearMap.comp_apply, LinearMap.coe_sum, LinearMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Bk, Basis.piTensorProduct_apply]
    exact evalPower_tprod u (fun i ↦ B (p i))
  have hev_val : evalPower z = Bk.repr z p₀ := by
    conv_lhs => rw [← Bk.linearCombination_repr z, Finsupp.linearCombination_apply]
    rw [Finsupp.sum, map_sum, Finset.sum_eq_single p₀ _ (fun hp ↦ absurd hp₀ hp)]
    · rw [map_smul, hev_tprod, smul_eq_mul]
      rw [Finset.prod_eq_one fun i _ ↦ by
        simpa [ev] using congrFun (hu i) ⟨p₀ i, hmem hp₀ i⟩, mul_one]
    · intro p hp hpne; rw [map_smul, hev_tprod, smul_eq_mul]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hpne
      have hzero : B (p i) (u i) = 0 := by
        simpa [ev, Pi.single_apply, Subtype.ext_iff, hi] using congrFun (hu i) ⟨p i, hmem hp i⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
  exact (Finsupp.mem_support_iff.mp hp₀) (hev_val.symm.trans (by simp [evalPower, hz k _]))
/-- **Weak Chen--Chow theorem.** If `polygonalSignature x w = 0` for all `x`, then `w = 0`. -/
theorem eq_zero_of_forall_polygonalSignature_eq_zero {w : TensorWords ℝ (StrongDual ℝ E)}
    (hw : ∀ (n : ℕ) (x : Fin (n + 1) → E), polygonalSignature x w = 0) : w = 0 := by
  classical
  have hcomp (k n : ℕ) (x : Fin (n + 1) → E) : polygonalSignature x (TensorWords.of ℝ
      (StrongDual ℝ E) k (TensorWords.component ℝ (StrongDual ℝ E) k w)) = 0 := by
    let P : Polynomial ℝ := ∑ m ∈ w.support, Polynomial.C (polygonalSignature x
      (TensorWords.of ℝ _ m (TensorWords.component ℝ (StrongDual ℝ E) m w))) * Polynomial.X ^ m
    have hroots (r : ℝ) : P.IsRoot r := by
      simp only [Polynomial.IsRoot, P, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm _ (r ^ _)]
      rw [Finset.sum_congr rfl fun m _ ↦ (polygonalSignature_smul_of r x m _).symm, ← map_sum]
      simpa only [TensorWords.of_def, TensorWords.component_apply, DirectSum.lof_eq_of,
        DirectSum.sum_support_of] using hw n (fun j ↦ r • x j)
    have hcoeff := congrArg (Polynomial.lcoeff ℝ k)
      (Polynomial.eq_zero_of_infinite_isRoot P (Set.infinite_univ.mono fun r _ ↦ hroots r))
    simp only [P, map_sum, map_zero, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul_X_pow] at hcoeff
    by_cases hk : k ∈ w.support; · simpa [hk] using hcoeff
    · rw [TensorWords.component_apply, DFinsupp.notMem_support_iff.mp hk, map_zero, map_zero]
  refine DFinsupp.ext fun k ↦ ?_; by_contra hzk
  exact evalPower_eq_zero_contradiction k (w k) hzk fun n x ↦ by
    simpa only [TensorWords.component_apply] using hcomp k n x
/-- Two tensor words with identical `polygonalSignature` on all polygonal paths are equal. -/
theorem eq_of_forall_polygonalSignature_eq {u v : TensorWords ℝ (StrongDual ℝ E)}
    (huv : ∀ (n : ℕ) (x : Fin (n + 1) → E), polygonalSignature x u = polygonalSignature x v) :
    u = v := sub_eq_zero.mp (eq_zero_of_forall_polygonalSignature_eq_zero fun n x ↦ by
  rw [map_sub, huv n x, sub_self])
/-- Explicit planar witness on `Fin 2 → ℝ`: the L-shape `![0, ![1, 0], ![1, 1]]` and diagonal
`![0, ![1, 1]]` are separated by `e₀ ⊗ e₁ - e₁ ⊗ e₀` (`1` vs `0`). -/
theorem polygonalSignature_lShape_witness :
    let E₂ := Fin 2 → ℝ; let x : Fin 3 → E₂ := ![0, ![1, 0], ![1, 1]]
    let y : Fin 2 → E₂ := ![0, ![1, 1]]
    let e₀ : StrongDual ℝ E₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
    let e₁ : StrongDual ℝ E₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
    let w : TensorWords ℝ (StrongDual ℝ E₂) := TensorWords.of ℝ (StrongDual ℝ E₂) 2
      (PiTensorProduct.tprod ℝ ![e₀, e₁] - PiTensorProduct.tprod ℝ ![e₁, e₀])
    polygonalSignature x w = 1 ∧ polygonalSignature y w = 0 := by
  intro E₂ x y e₀ e₁ w
  have hx01 : x ⟨1, by omega⟩ - x (Fin.castAdd 1 0) = ![1, 0] := by
    ext i; dsimp only [E₂]; fin_cases i <;> simp [x] <;> rfl
  have hx12 : x ⟨2, by omega⟩ - x (Fin.castAdd 1 ⟨1, by omega⟩) = ![0, 1] := by
    ext i; dsimp only [E₂]; fin_cases i <;> simp [x]
  have hy01 : y (Fin.succ 0) - y (Fin.castSucc 0) = ![1, 1] := by
    ext i; dsimp only [E₂]; fin_cases i <;> simp [y] <;> rfl
  have hx_eval (φ : Fin 2 → StrongDual ℝ E₂) : polygonalSignature x (twOf 2 φ) =
      (2 : ℝ)⁻¹ * (φ 0 ![0, 1] * φ 1 ![0, 1]) + φ 0 ![1, 0] * φ 1 ![0, 1] +
      (2 : ℝ)⁻¹ * (φ 0 ![1, 0] * φ 1 ![1, 0]) := by
    have hc := congrArg (fun f ↦ f.ofConv (twOf 2 φ)) (toConv_polygonalSignature_eq_listProd x)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      LinearMap.convMul_apply, TensorWords.comul_eq_deconcatenation,
      TensorWords.deconcatenation_of, TensorWords.deconcatenationComponent_tprod, map_sum,
      TensorProduct.map_tmul, LinearMap.mul'_apply, pathSignature_lineMap] at hc
    rw [hc, Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
      (Fin.prod_univ_two : ∀ f : Fin (2 - 0) → ℝ, _),
      (Fin.prod_univ_one : ∀ f : Fin (2 - 1) → ℝ, _),
      (Fin.prod_univ_zero : ∀ f : Fin (2 - 2) → ℝ, _)]
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.sub_self,
      show (2 - 1 : ℕ) = 1 from rfl, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul, mul_one, Fin.castLE, Fin.castSucc, Fin.succ,
      hx01, hx12, Fin.zero_eta, Fin.mk_one]
  have hy_eval (φ : Fin 2 → StrongDual ℝ E₂) : polygonalSignature y (twOf 2 φ) =
      (2 : ℝ)⁻¹ * (φ 0 ![1, 1] * φ 1 ![1, 1]) := by
    have hc := congrArg (fun f ↦ f.ofConv (twOf 2 φ)) (toConv_polygonalSignature_eq_listProd y)
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at hc
    rw [hc, pathSignature_lineMap, Fin.prod_univ_two, hy01]; norm_num
  rw [show w = twOf 2 ![e₀, e₁] - twOf 2 ![e₁, e₀] by simp [w, map_sub],
    map_sub, map_sub, hx_eval, hx_eval, hy_eval, hy_eval]; simp [E₂, e₀, e₁]
end Polygonal
end PathSignature
