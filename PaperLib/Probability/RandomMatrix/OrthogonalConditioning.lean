module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Borel Measurability of Householder Frames and Conditional Gaussian Orthogonal Invariance

Borel measurability of Householder reflections, orthonormal column concatenations, and trailing
Householder orthogonal complements (`namespace Matrix`), together with conditional left/right
orthogonal invariance and row/column block splitting for `TauCeti.Probability.stdGaussianMatrix`
(`namespace ProbabilityTheory`).

## Main declarations

* `Matrix.measurable_householder`, `Matrix.measurable_concatOrthonormalCols`,
  `Matrix.measurable_householderComplement`.
* `ProbabilityTheory.indepFun_mul_left_of_orth`, `ProbabilityTheory.indepFun_mul_right_of_orth`.
* `ProbabilityTheory.indepFun_prod_assoc_of_hasLaw_prod`,
  `ProbabilityTheory.hasLaw_pair_comp_of_indepFun`,
  `ProbabilityTheory.measurePreserving_splitRows_fin`,
  `ProbabilityTheory.measurePreserving_splitCols_fin`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix NNReal

/-! ### 1. Borel measurability of Householder constructions -/

namespace Matrix

section HouseholderMeasurable

private lemma measurable_transpose {m n R : Type*} [MeasurableSpace R] :
    Measurable (Matrix.transpose : Matrix m n R → Matrix n m R) := by
  rw [Matrix.measurable_iff]; intro i j; exact Matrix.measurable_apply

private lemma measurable_ofLp_apply {𝕜 I : Type*} [MeasurableSpace 𝕜] (i : I) :
    Measurable (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (I → 𝕜))

private lemma measurableSet_eq_zero_euclidean {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Finite I] :
    MeasurableSet {v : EuclideanSpace 𝕜 I | v = 0} := by
  have heq : {v : EuclideanSpace 𝕜 I | v = 0} =
      ⋂ i : I, (fun v : EuclideanSpace 𝕜 I ↦ v.ofLp i) ⁻¹' {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h i ↦ h ▸ rfl, fun h ↦ WithLp.ofLp_injective 2 (V := I → 𝕜) (funext h)⟩
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_singleton 0).preimage (measurable_ofLp_apply i)

private lemma measurable_norm_sq_euclidean {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype I] :
    Measurable (fun v : EuclideanSpace 𝕜 I ↦ ‖v‖ ^ 2) := by
  have heq : (fun v : EuclideanSpace 𝕜 I ↦ ‖v‖ ^ 2) = fun v ↦ ∑ i : I, ‖v.ofLp i‖ ^ 2 := by
    funext v; exact EuclideanSpace.norm_sq_eq v
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦
    (continuous_norm.measurable.comp (measurable_ofLp_apply i)).pow_const 2

private lemma measurable_ofReal_rclike {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (fun r : ℝ ↦ (r : 𝕜)) :=
  (RCLike.continuous_ofReal (K := 𝕜)).measurable

/-- The Householder reflection map `v ↦ Matrix.householder v` is Borel measurable on
`EuclideanSpace 𝕜 I`. -/
@[fun_prop]
theorem measurable_householder {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [Fintype I] [DecidableEq I] :
    Measurable (householder : EuclideanSpace 𝕜 I → Matrix I I 𝕜) := by
  rw [Matrix.measurable_iff]; intro i j
  have hfun : (fun v : EuclideanSpace 𝕜 I ↦ householder v i j) = fun v ↦
      if v = 0 then (1 : Matrix I I 𝕜) i j else (1 : Matrix I I 𝕜) i j -
        ((2 / ‖v‖ ^ 2 : ℝ) : 𝕜) * (v.ofLp i * star (v.ofLp j)) := by
    funext v; rw [householder_apply, RCLike.real_smul_eq_coe_mul]
  rw [hfun]
  refine Measurable.ite measurableSet_eq_zero_euclidean measurable_const (measurable_const.sub ?_)
  exact (measurable_ofReal_rclike.comp (measurable_const.div measurable_norm_sq_euclidean)).mul
    ((measurable_ofLp_apply i).mul (continuous_star.measurable.comp (measurable_ofLp_apply j)))

private lemma measurable_householderTarget {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype I] (k : I) :
    Measurable (householderTarget k : EuclideanSpace 𝕜 I → 𝕜) := by
  have hphase : Measurable (householderPhase : 𝕜 → 𝕜) := by
    rw [show (householderPhase : 𝕜 → 𝕜) = fun z ↦ if z = 0 then 1 else z / (‖z‖ : 𝕜) from
      funext householderPhase_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.div (measurable_ofReal_rclike.comp continuous_norm.measurable))
  have hnorm : Measurable (fun v : EuclideanSpace 𝕜 I ↦ ‖v‖) := by
    rw [show (fun v : EuclideanSpace 𝕜 I ↦ ‖v‖) = fun v ↦ Real.sqrt (‖v‖ ^ 2) from
      funext fun v ↦ (Real.sqrt_sq (norm_nonneg v)).symm]
    exact continuous_sqrt.measurable.comp measurable_norm_sq_euclidean
  rw [show (householderTarget k : EuclideanSpace 𝕜 I → 𝕜) =
      fun x ↦ -householderPhase (x.ofLp k) * (‖x‖ : 𝕜) from funext (householderTarget_def k)]
  exact (hphase.comp (measurable_ofLp_apply k)).neg.mul (measurable_ofReal_rclike.comp hnorm)

private lemma measurable_householderElimVec {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype I] [DecidableEq I] (k : I) :
    Measurable (householderElimVec k : EuclideanSpace 𝕜 I → EuclideanSpace 𝕜 I) := by
  refine (WithLp.measurable_toLp 2 (I → 𝕜)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hfun : (fun x : EuclideanSpace 𝕜 I ↦ (householderElimVec k x).ofLp i) =
      fun x ↦ x.ofLp i - householderTarget k x * (EuclideanSpace.single k (1 : 𝕜)).ofLp i := by
    funext x; simp [householderElimVec_def]
  rw [hfun]
  exact (measurable_ofLp_apply i).sub ((measurable_householderTarget k).mul measurable_const)

private lemma measurable_matrix_mul_pair {l m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] :
    Measurable (fun p : Matrix l m 𝕜 × Matrix m n 𝕜 ↦ p.1 * p.2) := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun _ _ ↦
    (Matrix.measurable_apply.comp measurable_fst).mul
      (Matrix.measurable_apply.comp measurable_snd)

private lemma measurable_householderLeftMul {𝕜 I p' : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype I] :
    Measurable (fun q : EuclideanSpace 𝕜 I × Matrix I p' 𝕜 ↦ householderLeftMul q.1 q.2) := by
  classical
  rw [show (fun q : EuclideanSpace 𝕜 I × Matrix I p' 𝕜 ↦ householderLeftMul q.1 q.2) =
      fun q ↦ householder q.1 * q.2 from
    funext fun q ↦ householderLeftMul_eq_householder_mul q.1 q.2]
  exact measurable_matrix_mul_pair.comp ((measurable_householder.comp measurable_fst).prodMk
    measurable_snd)

private lemma measurable_prependZeroEuclidean {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    {N : ℕ} :
    Measurable (prependZeroEuclidean (𝕜 := 𝕜) (N := N)) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  cases i using Fin.cases with
  | zero => simpa only [prependZeroEuclidean_ofLp_zero] using measurable_const
  | succ i' => simpa only [prependZeroEuclidean_ofLp_succ] using measurable_ofLp_apply i'

private lemma measurable_householderQRVecs {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] :
    ∀ {r N : ℕ} (hr : r ≤ N), Measurable (householderQRVecs (𝕜 := 𝕜) hr)
  | 0, _, _ => measurable_pi_iff.mpr fun k ↦ Fin.elim0 k
  | _ + 1, 0, hr => absurd hr (Nat.not_succ_le_zero _)
  | r + 1, N + 1, hr => by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have hu0 : Measurable (fun V₁ : Matrix (Fin (N + 1)) (Fin (r + 1)) 𝕜 ↦
        householderElimVec 0 (WithLp.toLp 2 fun i ↦ V₁ i 0)) :=
      (measurable_householderElimVec 0).comp
        ((WithLp.measurable_toLp 2 _).comp
          (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply))
    cases k using Fin.cases with
    | zero =>
      rw [show (fun V₁ ↦ householderQRVecs (𝕜 := 𝕜) hr V₁ 0) = _ from
        funext (householderQRVecs_succ_zero hr)]
      exact hu0
    | succ k' =>
      have hB1 : Measurable (fun V₁ : Matrix (Fin (N + 1)) (Fin (r + 1)) 𝕜 ↦
          of fun (i : Fin N) (j : Fin r) ↦ householderLeftMul
            (householderElimVec 0 (WithLp.toLp 2 fun l ↦ V₁ l 0)) V₁ i.succ j.succ) := by
        rw [Matrix.measurable_iff]; intro (i : Fin N) (j : Fin r)
        exact (Matrix.measurable_apply (i := i.succ) (j := j.succ)).comp
          (measurable_householderLeftMul.comp (hu0.prodMk measurable_id))
      have hrec := (measurable_pi_apply k').comp
        ((measurable_householderQRVecs (Nat.le_of_succ_le_succ hr)).comp hB1)
      rw [show (fun V₁ ↦ householderQRVecs (𝕜 := 𝕜) hr V₁ k'.succ) = _ from
        funext fun V₁ ↦ householderQRVecs_succ_succ hr V₁ k']
      exact measurable_prependZeroEuclidean.comp hrec

private lemma measurable_householderSeqProd {𝕜 I : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] [Fintype I] [DecidableEq I] :
    ∀ {r : ℕ}, Measurable (householderSeqProd (𝕜 := 𝕜) (I := I) (r := r))
  | 0 => by
    rw [show (householderSeqProd (𝕜 := 𝕜) (I := I) (r := 0)) = fun _ ↦ 1 from
      funext householderSeqProd_zero]
    exact measurable_const
  | r + 1 => by
    rw [show (householderSeqProd (𝕜 := 𝕜) (I := I) (r := r + 1)) =
        fun u ↦ householder (u 0) * householderSeqProd (u ∘ Fin.succ) from
      funext householderSeqProd_succ]
    have htail_arg : Measurable (fun u : Fin (r + 1) → EuclideanSpace 𝕜 I ↦ u ∘ Fin.succ) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.succ
    have htail := (measurable_householderSeqProd (𝕜 := 𝕜) (r := r)).comp htail_arg
    exact measurable_matrix_mul_pair.comp
      ((measurable_householder.comp (measurable_pi_apply 0)).prodMk htail)

/-- Column concatenation `Matrix.concatOrthonormalCols hr` is measurable. -/
@[fun_prop]
theorem measurable_concatOrthonormalCols {r N : ℕ} {R : Type*} [MeasurableSpace R]
    (hr : r ≤ N) :
    Measurable (fun p : Matrix (Fin N) (Fin r) R × Matrix (Fin N) (Fin (N - r)) R ↦
      concatOrthonormalCols hr p.1 p.2) := by
  rw [Matrix.measurable_iff]; intro i k
  by_cases hk : k.val < r
  · simp only [concatOrthonormalCols_apply, hk, ↓reduceDIte]
    exact Matrix.measurable_apply.comp measurable_fst
  · simp only [concatOrthonormalCols_apply, hk, ↓reduceDIte]
    exact Matrix.measurable_apply.comp measurable_snd

/-- The trailing Householder orthogonal complement `Matrix.householderComplement hr` is Borel
measurable for every `r ≤ N`. -/
@[fun_prop]
theorem measurable_householderComplement {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {r N : ℕ} (hr : r ≤ N) :
    Measurable (householderComplement (𝕜 := 𝕜) hr) := by
  rw [Matrix.measurable_iff]; intro i j
  simp_rw [householderComplement_apply]
  exact (Matrix.measurable_apply (i := i) (j := ⟨r + j.val, by omega⟩)).comp
    ((measurable_householderSeqProd (𝕜 := 𝕜)).comp (measurable_householderQRVecs hr))

end HouseholderMeasurable

end Matrix

/-! ### 2. Conditional orthogonal invariance and block splitting for Gaussian matrices -/

namespace ProbabilityTheory

section OrthogonalConditioning

private lemma indepFun_comp_of_measurePreserving {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {ν : Measure β} {ν' : Measure γ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    {X : Ω → α} {G : Ω → β} (hX : AEMeasurable X P) (hG : HasLaw G ν P)
    (hXG : IndepFun X G P) {F : α → β → γ} (hF_meas : Measurable (Function.uncurry F))
    (hF_mp : ∀ x : α, MeasurePreserving (F x) ν ν') :
    HasLaw (fun ω ↦ F (X ω) (G ω)) ν' P ∧ IndepFun X (fun ω ↦ F (X ω) (G ω)) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  let Φ : α × β → α × γ := fun p ↦ (p.1, F p.1 p.2)
  have hΦ_meas : Measurable Φ :=
    measurable_fst.prodMk (hF_meas.comp (measurable_fst.prodMk measurable_snd))
  have hFG_ae : AEMeasurable (fun ω ↦ F (X ω) (G ω)) P :=
    hF_meas.comp_aemeasurable (hX.prodMk hG.aemeasurable)
  have hjoint : P.map (fun ω ↦ (X ω, G ω)) = (P.map X).prod ν := by
    rw [hXG.map_prod_eq_prod_map_map hX hG.aemeasurable, hG.map_eq]
  have hmap_prod : ((P.map X).prod ν).map Φ = (P.map X).prod ν' := by
    ext S hS
    rw [Measure.map_apply hΦ_meas hS, Measure.prod_apply (hΦ_meas hS), Measure.prod_apply hS]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' S) = F x ⁻¹' (Prod.mk x ⁻¹' S) := rfl
    rw [hpre, ← Measure.map_apply (hF_mp x).measurable (hS.preimage measurable_prodMk_left),
      (hF_mp x).map_eq]
  have hjoint' : P.map (fun ω ↦ (X ω, F (X ω) (G ω))) = (P.map X).prod ν' := by
    have hcomp : (fun ω ↦ (X ω, F (X ω) (G ω))) = Φ ∘ fun ω ↦ (X ω, G ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable
      (hX.prodMk hG.aemeasurable), hjoint, hmap_prod]
  have hlaw : HasLaw (fun ω ↦ F (X ω) (G ω)) ν' P := by
    refine ⟨hFG_ae, ?_⟩
    have hcomp : (fun ω ↦ F (X ω) (G ω)) = Prod.snd ∘ fun ω ↦ (X ω, F (X ω) (G ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (hX.prodMk hFG_ae), hjoint', Measure.map_snd_prod, measure_univ, one_smul]
  refine ⟨hlaw, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map hX hFG_ae, hjoint', hlaw.map_eq]

/-- **Left conditional orthogonal invariance**: if `X` and `G` are independent under `P`, `G` has
law `stdGaussianMatrix p q`, and `O : α → Matrix (Fin p) (Fin p) ℝ` is measurable with
`(O x)ᵀ * O x = 1` everywhere, then `O (X) * G` still has law `stdGaussianMatrix p q` and remains
independent of `X`. -/
theorem indepFun_mul_left_of_orth {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {p q : ℕ} {X : Ω → α} {G : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hX : AEMeasurable X P) (hG : HasLaw G (TauCeti.Probability.stdGaussianMatrix p q) P)
    (hXG : IndepFun X G P) {O : α → Matrix (Fin p) (Fin p) ℝ} (hO_meas : Measurable O)
    (hO_orth : ∀ x, (O x)ᵀ * O x = 1) :
    HasLaw (fun ω ↦ O (X ω) * G ω) (TauCeti.Probability.stdGaussianMatrix p q) P ∧
      IndepFun X (fun ω ↦ O (X ω) * G ω) P := by
  have hF_meas : Measurable (Function.uncurry fun x (M : Matrix (Fin p) (Fin q) ℝ) ↦ O x * M) :=
    TauCeti.measurable_matrix_mul.comp ((hO_meas.comp measurable_fst).prodMk measurable_snd)
  exact indepFun_comp_of_measurePreserving hX hG hXG hF_meas fun x ↦
    TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (hO_orth x)

/-- **Right conditional isometric/orthogonal invariance**: if `X` and `G` are independent under
`P`, `G` has law `stdGaussianMatrix p q`, and `R : α → Matrix (Fin q) (Fin r) ℝ` is measurable
with `(R x)ᵀ * R x = 1` everywhere, then `G * R (X)` has law `stdGaussianMatrix p r` and remains
independent of `X`. -/
theorem indepFun_mul_right_of_orth {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {p q r : ℕ} {X : Ω → α} {G : Ω → Matrix (Fin p) (Fin q) ℝ}
    (hX : AEMeasurable X P) (hG : HasLaw G (TauCeti.Probability.stdGaussianMatrix p q) P)
    (hXG : IndepFun X G P) {R : α → Matrix (Fin q) (Fin r) ℝ} (hR_meas : Measurable R)
    (hR_orth : ∀ x, (R x)ᵀ * R x = 1) :
    HasLaw (fun ω ↦ G ω * R (X ω)) (TauCeti.Probability.stdGaussianMatrix p r) P ∧
      IndepFun X (fun ω ↦ G ω * R (X ω)) P := by
  have hF_meas : Measurable (Function.uncurry fun x (M : Matrix (Fin p) (Fin q) ℝ) ↦ M * R x) :=
    TauCeti.measurable_matrix_mul.comp (measurable_snd.prodMk (hR_meas.comp measurable_fst))
  exact indepFun_comp_of_measurePreserving hX hG hXG hF_meas fun x ↦
    TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (hR_orth x)

private lemma measurePreserving_submatrix_equiv_stdGaussianMatrix {m m' n n' : ℕ}
    (e₁ : Fin m' ≃ Fin m) (e₂ : Fin n' ≃ Fin n) :
    MeasurePreserving (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix e₁ e₂)
      (TauCeti.Probability.stdGaussianMatrix m n)
      (TauCeti.Probability.stdGaussianMatrix m' n') := by
  let e : Fin m' × Fin n' ≃ Fin m × Fin n := e₁.prodCongr e₂
  have hcomp := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix m' n').comp
    ((measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e.symm).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m n))
  convert hcomp using 1
  funext M; ext i j
  simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- Reassociation of a joint product law `(X, (Y, Z)) ~ μX × (μY × μZ)` yields marginal laws for
`(X, Y)` and `Z` together with independence `IndepFun (X, Y) Z`. -/
theorem indepFun_prod_assoc_of_hasLaw_prod {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {μX : Measure α} {μY : Measure β} {μZ : Measure γ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] [IsProbabilityMeasure μZ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXYZ : HasLaw (fun ω ↦ (X ω, (Y ω, Z ω))) (μX.prod (μY.prod μZ)) P) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P ∧
      HasLaw Z μZ P ∧
      IndepFun (fun ω ↦ (X ω, Y ω)) Z P := by
  have : IsProbabilityMeasure P := hXYZ.isProbabilityMeasure
  have hXY_Z : HasLaw (fun ω ↦ ((X ω, Y ω), Z ω)) ((μX.prod μY).prod μZ) P :=
    (measurePreserving_prodAssoc μX μY μZ).symm.comp_hasLaw hXYZ
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μX.prod μY) P :=
    MeasureTheory.measurePreserving_fst.comp_hasLaw hXY_Z
  have hZ_law : HasLaw Z μZ P := MeasureTheory.measurePreserving_snd.comp_hasLaw hXY_Z
  refine ⟨hXY, hZ_law, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hZ, hXY.map_eq, hZ_law.map_eq]
  exact hXY_Z.map_eq

/-- Pushing the second coordinate of an independent pair `(X, G)` along a measure-preserving map
`φ : β → γ` preserves product law `(P.map X).prod γμ`. -/
theorem hasLaw_pair_comp_of_indepFun {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {ν : Measure β} {γμ : Measure γ}
    [IsProbabilityMeasure ν]
    {X : Ω → α} {G : Ω → β} (hX : AEMeasurable X P) (hG : HasLaw G ν P)
    (hXG : IndepFun X G P) {φ : β → γ} (hφ : MeasurePreserving φ ν γμ) :
    HasLaw (fun p ↦ (X p, φ (G p))) ((P.map X).prod γμ) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have : IsProbabilityMeasure (P.map X) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hX .univ, Set.preimage_univ, measure_univ]⟩
  have hXG_law : HasLaw (fun p ↦ (X p, G p)) ((P.map X).prod ν) P :=
    ⟨hX.prodMk hG.aemeasurable, (hXG.map_prod_eq_prod_map_map hX hG.aemeasurable).trans
      (by rw [hG.map_eq])⟩
  exact ((MeasurePreserving.id (μ := P.map X)).prod hφ).comp_hasLaw hXG_law

/-- Splitting the first row of a standard Gaussian `r × r` matrix (`1 ≤ r`) from its bottom
`(r - 1) × r` block is measure-preserving onto the product of standard Gaussian matrix laws. -/
theorem measurePreserving_splitRows_fin {r : ℕ} (hr : 1 ≤ r) :
    MeasurePreserving (fun M : Matrix (Fin r) (Fin r) ℝ ↦
      ((M.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
          (Fin.castAdd (r - 1)) id,
       (M.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
          (Fin.natAdd 1) id))
      (TauCeti.Probability.stdGaussianMatrix r r)
      ((TauCeti.Probability.stdGaussianMatrix 1 r).prod
        (TauCeti.Probability.stdGaussianMatrix (r - 1) r)) :=
  (TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 (r - 1) r).comp
    (measurePreserving_submatrix_equiv_stdGaussianMatrix
      (finCongr (by omega)) (Equiv.refl (Fin r)))

/-- Splitting the first column of a standard Gaussian `(r - 1) × r` matrix (`1 ≤ r`) from its
trailing `(r - 1) × (r - 1)` block is measure-preserving onto the product of standard Gaussian
matrix laws. -/
theorem measurePreserving_splitCols_fin {r : ℕ} (hr : 1 ≤ r) :
    MeasurePreserving (fun M : Matrix (Fin (r - 1)) (Fin r) ℝ ↦
      (((Mᵀ.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
          (Fin.castAdd (r - 1)) id)ᵀ,
       ((Mᵀ.submatrix (finCongr (by omega : 1 + (r - 1) = r)) id).submatrix
          (Fin.natAdd 1) id)ᵀ))
      (TauCeti.Probability.stdGaussianMatrix (r - 1) r)
      ((TauCeti.Probability.stdGaussianMatrix (r - 1) 1).prod
        (TauCeti.Probability.stdGaussianMatrix (r - 1) (r - 1))) := by
  have htr1 : MeasurePreserving Matrix.transpose (TauCeti.Probability.stdGaussianMatrix (r - 1) r)
      (TauCeti.Probability.stdGaussianMatrix r (r - 1)) :=
    ⟨Matrix.measurable_transpose, TauCeti.Probability.map_transpose_stdGaussianMatrix _ _⟩
  have htr2 : MeasurePreserving Matrix.transpose (TauCeti.Probability.stdGaussianMatrix 1 (r - 1))
      (TauCeti.Probability.stdGaussianMatrix (r - 1) 1) :=
    ⟨Matrix.measurable_transpose, TauCeti.Probability.map_transpose_stdGaussianMatrix _ _⟩
  have htr3 : MeasurePreserving Matrix.transpose
      (TauCeti.Probability.stdGaussianMatrix (r - 1) (r - 1))
      (TauCeti.Probability.stdGaussianMatrix (r - 1) (r - 1)) :=
    ⟨Matrix.measurable_transpose, TauCeti.Probability.map_transpose_stdGaussianMatrix _ _⟩
  exact (htr2.prod htr3).comp
    ((TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix 1 (r - 1) (r - 1)).comp
      ((measurePreserving_submatrix_equiv_stdGaussianMatrix
        (finCongr (by omega)) (Equiv.refl (Fin (r - 1)))).comp htr1))

end OrthogonalConditioning

end ProbabilityTheory
