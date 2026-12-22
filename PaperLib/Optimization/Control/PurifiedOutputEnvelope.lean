module

public import PaperLib.Optimization.Control.PurifiedOutputConvexity

import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Purified-Output Minimax Envelope, Reduced Gain Sets, and Danskin Smoothness

Reduced compact causal gain sets, Lipschitz stability of optimal purified gains, and
domain-restricted Danskin smoothness for `Optimization.purifiedLinearCost`
(`PaperLib.Optimization.Control.PurifiedOutputConvexity`), supporting game-theoretic saddle-point
existence and regularized iterated best-response / Frank--Wolfe convergence in distributionally
robust LQG control:

1. **Reduced causal gain sets**: `purifiedBestGain`, `reducedCausalGainSet`, and
   `augReducedCausalGainSet` (containing `0`), proving closedness, convexity, compactness for
   bounded `𝒢'`, and exact `IsMinOn` equivalence with `causalGainSet`.
2. **Danskin envelope smoothness**: continuous linear covariance gradient `purifiedCostCovGrad`,
   bounded-gain `LipschitzOnWith` regularity, Lipschitz stability of `xBest` on `𝒢'`, and
   domain-restricted Danskin differentiability (`HasFDerivWithinAt`) plus gradient
   `LipschitzOnWith` of `purifiedEnvelope` on `𝒢'`, together with a concrete `Fin 1` witness.

## Main declarations

- `Optimization.matrixElemTopSpace`, `Optimization.zero_mem_causalGainSet`,
  `Optimization.isClosed_causalGainSet`, `Optimization.existsUnique_isMinOn_purified_set`,
  `Optimization.purifiedBestGain`, `Optimization.reducedCausalGainSet`,
  `Optimization.isCompact_reducedCausalGainSet`, `Optimization.augReducedCausalGainSet`,
  `Optimization.isCompact_augReducedCausalGainSet`,
  `Optimization.isMinOn_causalGainSet_iff_isMinOn_reducedCausalGainSet`,
  `Optimization.isMinOn_causalGainSet_iff_isMinOn_augReducedCausalGainSet`
- `Optimization.purifiedCostCovGrad`, `Optimization.hasFDerivAt_purifiedLinearCost_cov`,
  `Optimization.exists_lipschitzOnWith_purifiedCostCovGrad`,
  `Optimization.exists_lipschitzOnWith_argmin_purifiedLinearCost`,
  `Optimization.purifiedEnvelope`, `Optimization.concaveOn_purifiedEnvelope`,
  `Optimization.hasFDerivWithinAt_purifiedEnvelope`,
  `Optimization.exists_lipschitzOnWith_purifiedCostCovGrad_argmin`,
  `Optimization.exists_purifiedOutputEnvelope_fin_one_witness`

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

namespace Optimization

/-- Topology underlying `Matrix.Norms.Elementwise`, definitionally equal to the product topology on
`Matrix α β ℝ`, aligning instance-level `TopologicalSpace` synthesis for `ContinuousLinearMap` and
`HasFDerivWithinAt`. -/
abbrev matrixElemTopSpace (α β : Type*) [Fintype α] [Fintype β] :
    TopologicalSpace (Matrix α β ℝ) :=
  (Matrix.seminormedAddCommGroup (m := α) (n := β) (α := ℝ)).toUniformSpace.toTopologicalSpace

/-- `matrixElemTopSpace` agrees definitionally with the standard product topology on matrices. -/
lemma matrixElemTopSpace_eq (α β : Type*) [Fintype α] [Fintype β] :
    matrixElemTopSpace α β = (inferInstance : TopologicalSpace (Matrix α β ℝ)) :=
  rfl

scoped[Matrix.Norms.Elementwise] attribute [instance 2000] Optimization.matrixElemTopSpace

/-! ### Section 1: Reduced Causal Gain Sets and Compactness -/

section ReducedGainSets

variable {T : ℕ} {n m p : Type*}

/-- `0` belongs to `causalGainSet T m p`. -/
theorem zero_mem_causalGainSet : (0 : Matrix (Fin T × m) (Fin T × p) ℝ) ∈ causalGainSet T m p := by
  rw [mem_causalGainSet_iff, isBlockLowerTriangular_iff]
  intro _ _ _ _ _; rfl

/-- `causalGainSet T m p` is closed in `Matrix (Fin T × m) (Fin T × p) ℝ`. -/
theorem isClosed_causalGainSet : IsClosed (causalGainSet T m p) := by
  have heq : causalGainSet T m p =
      ⋂ (t : Fin T) (s : Fin T) (_ : t < s) (i : m) (j : p), {K | K (t, i) (s, j) = 0} := by
    ext K
    simp only [mem_causalGainSet_iff, isBlockLowerTriangular_iff, mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_apply (s, j)).comp (continuous_apply (t, i))) continuous_const

/-- Existence and uniqueness of the optimal gain minimizing `purifiedLinearCost` on any nonempty
closed convex set `X` when `R t ≻ 0` and `Sw ≻ 0`. -/
theorem existsUnique_isMinOn_purified_set
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hSx : Sx.PosSemidef) (hSv : Sv.PosSemidef) (hSw : Sw.PosDef)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X) :
    ∃! K, K ∈ X ∧ IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U Sx Sv Sw) X K := by
  classical
  obtain ⟨μR, hμR_pos, hμR⟩ := posDef_forall_exists_algebraMap_le hR
  obtain ⟨μw, hμw_pos, hμw⟩ := posDef_exists_pos_algebraMap_le hSw
  let e := gainToEuclidean T m p
  let U : Set (EuclideanSpace ℝ ((Fin T × m) × (Fin T × p))) := e '' X
  have hU_ne : U.Nonempty := hX_ne.image e
  have hU_closed : IsClosed U := e.toHomeomorph.isClosed_image.mpr hX_closed
  have hU_conv : Convex ℝ U := hX_conv.linear_image e.toLinearMap
  let f : EuclideanSpace ℝ ((Fin T × m) × (Fin T × p)) → ℝ :=
    fun z ↦ purifiedLinearCost P Q R A B C (e.symm z) Sx Sv Sw
  have hf_cont : Continuous f :=
    (continuous_purifiedLinearCost P Q R A B C).comp
      (e.symm.continuous.prodMk (continuous_const (y := (Sx, Sv, Sw))))
  have hf_sc : StrongConvexOn U (2 * μR * μw) f :=
    strongConvexOn_purifiedLinearCost_euclidean hP hQ hμR_pos.le hμR A B C hSx hSv hμw_pos.le
      hμw hU_conv
  obtain ⟨zStar, ⟨⟨KStar, hKStarX, rfl⟩, hzmin⟩, hzuniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn hU_ne hU_closed hf_cont.continuousOn hf_sc
      (by positivity)
  refine ⟨KStar, ⟨hKStarX, fun K hK ↦ ?_⟩, fun K ⟨hKX, hKmin⟩ ↦ ?_⟩
  · have hle : f (e KStar) ≤ f (e K) := hzmin ⟨K, hK, rfl⟩
    change purifiedLinearCost P Q R A B C KStar Sx Sv Sw ≤
      purifiedLinearCost P Q R A B C K Sx Sv Sw
    simpa only [f, e, ContinuousLinearEquiv.symm_apply_apply] using hle
  · have hzeq : e K = e KStar := hzuniq (e K) ⟨⟨K, hKX, rfl⟩, by
      rintro _ ⟨K', hK', rfl⟩
      have hle : purifiedLinearCost P Q R A B C K Sx Sv Sw ≤
          purifiedLinearCost P Q R A B C K' Sx Sv Sw := hKmin hK'
      change f (e K) ≤ f (e K')
      simpa only [f, e, ContinuousLinearEquiv.symm_apply_apply] using hle⟩
    exact e.injective hzeq

/-- Canonical best-response gain selector minimizing `purifiedLinearCost` over
`causalGainSet T m p`. -/
def purifiedBestGain [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    Matrix (Fin T × m) (Fin T × p) ℝ :=
  uniqueInnerMin (causalGainSet T m p) ⟨0, zero_mem_causalGainSet⟩
    (fun K (s : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) ↦
      purifiedLinearCost P Q R A B C K s.1 s.2.1 s.2.2) sig

/-- Optimality and uniqueness characterization of `purifiedBestGain` when `R t ≻ 0` and `Sw ≻ 0`. -/
theorem purifiedBestGain_spec
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosDef) :
    (purifiedBestGain P Q R A B C sig ∈ causalGainSet T m p ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) (purifiedBestGain P Q R A B C sig)) ∧
    ∀ U ∈ causalGainSet T m p,
      IsMinOn (fun W ↦ purifiedLinearCost P Q R A B C W sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) U → U = purifiedBestGain P Q R A B C sig := by
  have huniq := existsUnique_isMinOn_purified_set hP hQ hR A B C hSx hSv hSw
    ⟨0, zero_mem_causalGainSet⟩ isClosed_causalGainSet convex_causalGainSet
  exact ⟨⟨uniqueInnerMin_mem_of_exists ⟨0, zero_mem_causalGainSet⟩ huniq.exists,
    isMinOn_uniqueInnerMin_of_exists ⟨0, zero_mem_causalGainSet⟩ huniq.exists⟩,
    fun U hU hmin ↦ eq_uniqueInnerMin_of_isMinOn ⟨0, zero_mem_causalGainSet⟩ huniq hU hmin⟩

/-- Reduced causal gain set defined as the closed convex hull of all optimal gains in
`causalGainSet T m p` over `sig ∈ 𝒢'`. -/
def reducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    Set (Matrix (Fin T × m) (Fin T × p) ℝ) :=
  closure (convexHull ℝ
    {K ∈ causalGainSet T m p |
      ∃ sig ∈ 𝒢', IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) K})

/-- Augmented reduced causal gain set defined as the closed convex hull of `{0} ∪
reducedCausalGainSet`, containing the zero initialization $K^{(0)} = 0$. -/
def augReducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    Set (Matrix (Fin T × m) (Fin T × p) ℝ) :=
  closure (convexHull ℝ (insert 0 (reducedCausalGainSet P Q R A B C 𝒢')))

/-- `reducedCausalGainSet` is contained in `causalGainSet`. -/
theorem reducedCausalGainSet_subset_causalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    reducedCausalGainSet P Q R A B C 𝒢' ⊆ causalGainSet T m p :=
  closure_minimal (convexHull_min (fun _ hK ↦ hK.1) convex_causalGainSet) isClosed_causalGainSet

/-- `reducedCausalGainSet` is convex. -/
theorem convex_reducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    Convex ℝ (reducedCausalGainSet P Q R A B C 𝒢') :=
  (convex_convexHull ℝ _).closure

/-- `reducedCausalGainSet` is closed. -/
theorem isClosed_reducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    IsClosed (reducedCausalGainSet P Q R A B C 𝒢') :=
  isClosed_closure

/-- `0` belongs to `augReducedCausalGainSet`. -/
theorem zero_mem_augReducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    (0 : Matrix (Fin T × m) (Fin T × p) ℝ) ∈ augReducedCausalGainSet P Q R A B C 𝒢' :=
  subset_closure (subset_convexHull ℝ _ (Set.mem_insert 0 _))

/-- `reducedCausalGainSet` is contained in `augReducedCausalGainSet`. -/
theorem reducedCausalGainSet_subset_augReducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    reducedCausalGainSet P Q R A B C 𝒢' ⊆ augReducedCausalGainSet P Q R A B C 𝒢' :=
  (Set.subset_insert 0 _).trans ((subset_convexHull ℝ _).trans subset_closure)

/-- `augReducedCausalGainSet` is contained in `causalGainSet`. -/
theorem augReducedCausalGainSet_subset_causalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    augReducedCausalGainSet P Q R A B C 𝒢' ⊆ causalGainSet T m p :=
  closure_minimal (convexHull_min (Set.insert_subset zero_mem_causalGainSet
    (reducedCausalGainSet_subset_causalGainSet P Q R A B C 𝒢')) convex_causalGainSet)
    isClosed_causalGainSet

/-- `augReducedCausalGainSet` is convex. -/
theorem convex_augReducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    Convex ℝ (augReducedCausalGainSet P Q R A B C 𝒢') :=
  (convex_convexHull ℝ _).closure

/-- `augReducedCausalGainSet` is closed. -/
theorem isClosed_augReducedCausalGainSet [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)) :
    IsClosed (augReducedCausalGainSet P Q R A B C 𝒢') :=
  isClosed_closure

/-- For every `sig ∈ 𝒢'` with `Sx ⪰ 0, Sv ⪰ 0, Sw ≻ 0`, `purifiedBestGain P Q R A B C sig` lies in
`reducedCausalGainSet P Q R A B C 𝒢'`. -/
theorem purifiedBestGain_mem_reducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} (hsig : sig ∈ 𝒢')
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosDef) :
    purifiedBestGain P Q R A B C sig ∈ reducedCausalGainSet P Q R A B C 𝒢' := by
  obtain ⟨⟨hmem, hmin⟩, -⟩ := purifiedBestGain_spec hP hQ hR A B C hSx hSv hSw
  exact subset_closure (subset_convexHull ℝ _ ⟨hmem, sig, hsig, hmin⟩)

/-- Compactness of `reducedCausalGainSet` when `𝒢'` is bounded and uniformly bounded away from
singular measurement-noise covariance (`0 < μw`, `μw • 1 ≤ Sw`). -/
theorem isCompact_reducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)} (h𝒢'_bdd : Bornology.IsBounded 𝒢')
    {μw : ℝ} (hμw_pos : 0 < μw)
    (h𝒢'_psd : ∀ sig ∈ 𝒢', sig.1.PosSemidef ∧ sig.2.1.PosSemidef ∧
      algebraMap ℝ (Matrix p p ℝ) μw ≤ sig.2.2) :
    IsCompact (reducedCausalGainSet P Q R A B C 𝒢') := by
  classical
  obtain ⟨μR, hμR_pos, hμR⟩ := posDef_forall_exists_algebraMap_le hR
  obtain ⟨Rcov, hRcov⟩ := h𝒢'_bdd.subset_closedBall 0
  let Rcov' := max Rcov 0
  let M₀ : ℝ := ((Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C 0‖ +
    (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C 0‖ +
    (Fintype.card p : ℝ) ^ 2 *
      ‖purifiedMeasCostMat P Q R A B (0 : Matrix (Fin T × m) (Fin T × p) ℝ)‖) * Rcov'
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let BK : ℝ := Real.sqrt (M₀ / (μR * μw))
  have hsub : {K ∈ causalGainSet T m p |
      ∃ sig ∈ 𝒢', IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) K} ⊆ Metric.closedBall 0 BK := by
    rintro K ⟨hK_mem, sig, hsig, hmin⟩
    obtain ⟨hSx, hSv, hSw_le⟩ := h𝒢'_psd sig hsig
    have hSw_psd := (posDef_of_pos_algebraMap_le hμw_pos hSw_le).posSemidef
    let e := gainToEuclidean T m p
    let U := e '' causalGainSet T m p
    have hf_sc : StrongConvexOn U (2 * μR * μw)
        (fun z ↦ purifiedLinearCost P Q R A B C (e.symm z) sig.1 sig.2.1 sig.2.2) :=
      strongConvexOn_purifiedLinearCost_euclidean hP hQ hμR_pos.le hμR A B C hSx hSv hμw_pos.le
        hSw_le (convex_causalGainSet.linear_image e.toLinearMap)
    have hquad := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hf_sc.neg
      (u := e K) (v := 0)
      (fun z ⟨W, hW, hz⟩ ↦ by
        subst hz
        have hle : purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 ≤
            purifiedLinearCost P Q R A B C W sig.1 sig.2.1 sig.2.2 := hmin hW
        change -purifiedLinearCost P Q R A B C (e.symm (e W)) sig.1 sig.2.1 sig.2.2 ≤
          -purifiedLinearCost P Q R A B C (e.symm (e K)) sig.1 sig.2.1 sig.2.2
        simpa only [e, ContinuousLinearEquiv.symm_apply_apply, neg_le_neg_iff] using hle)
      ⟨K, hK_mem, rfl⟩ ⟨0, zero_mem_causalGainSet, map_zero e⟩
    simp only [Pi.neg_apply, map_zero, zero_sub, norm_neg, e,
      ContinuousLinearEquiv.symm_apply_apply] at hquad
    have hK_nn : 0 ≤ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 :=
      purifiedLinearCost_nonneg hP hQ (fun t ↦ (hR t).posSemidef) A B C K hSx hSv hSw_psd
    have hsig_n : ‖sig‖ ≤ Rcov' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hRcov hsig : ‖sig‖ ≤ Rcov).trans
        (le_max_left _ _)
    have hJ0 : purifiedLinearCost P Q R A B C 0 sig.1 sig.2.1 sig.2.2 ≤ M₀ := by
      rw [purifiedLinearCost_def]
      have h1 := (le_abs_self _).trans
        (abs_trace_mul_le_card_sq (purifiedInitStateCostMat P Q R A B C 0) sig.1)
      have h2 := (le_abs_self _).trans
        (abs_trace_mul_le_card_sq (purifiedProcessCostMat P Q R A B C 0) sig.2.1)
      have h3 := (le_abs_self _).trans
        (abs_trace_mul_le_card_sq (purifiedMeasCostMat P Q R A B
          (0 : Matrix (Fin T × m) (Fin T × p) ℝ)) sig.2.2)
      have hn1 : ‖sig.1‖ ≤ Rcov' := (le_max_left _ _).trans hsig_n
      have hn2 : ‖sig.2.1‖ ≤ Rcov' := ((le_max_left _ _).trans (le_max_right _ _)).trans hsig_n
      have hn3 : ‖sig.2.2‖ ≤ Rcov' := ((le_max_right _ _).trans (le_max_right _ _)).trans hsig_n
      have b1 : (Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C 0‖ * ‖sig.1‖ ≤
          (Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C 0‖ * Rcov' := by gcongr
      have b2 : (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C 0‖ * ‖sig.2.1‖ ≤
          (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C 0‖ * Rcov' := by gcongr
      have b3 : (Fintype.card p : ℝ) ^ 2 * ‖purifiedMeasCostMat P Q R A B
            (0 : Matrix (Fin T × m) (Fin T × p) ℝ)‖ * ‖sig.2.2‖ ≤
          (Fintype.card p : ℝ) ^ 2 * ‖purifiedMeasCostMat P Q R A B
            (0 : Matrix (Fin T × m) (Fin T × p) ℝ)‖ * Rcov' := by gcongr
      dsimp only [M₀]; linarith
    have hsq_le : ‖gainToEuclidean T m p K‖ ^ 2 ≤ M₀ / (μR * μw) :=
      (le_div_iff₀ (mul_pos hμR_pos hμw_pos)).mpr (by linarith)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_norm_gainToEuclidean K).trans (Real.le_sqrt_of_sq_le hsq_le)
  have hball_sub : reducedCausalGainSet P Q R A B C 𝒢' ⊆ Metric.closedBall 0 BK :=
    closure_minimal (convexHull_min hsub (convex_closedBall 0 BK)) Metric.isClosed_closedBall
  exact (isCompact_closedBall (0 : Matrix (Fin T × m) (Fin T × p) ℝ) BK).of_isClosed_subset
    isClosed_closure hball_sub

/-- Compactness of `augReducedCausalGainSet` under the same hypotheses as
`isCompact_reducedCausalGainSet`. -/
theorem isCompact_augReducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)} (h𝒢'_bdd : Bornology.IsBounded 𝒢')
    {μw : ℝ} (hμw_pos : 0 < μw)
    (h𝒢'_psd : ∀ sig ∈ 𝒢', sig.1.PosSemidef ∧ sig.2.1.PosSemidef ∧
      algebraMap ℝ (Matrix p p ℝ) μw ≤ sig.2.2) :
    IsCompact (augReducedCausalGainSet P Q R A B C 𝒢') := by
  have hcomp := isCompact_reducedCausalGainSet hP hQ hR A B C h𝒢'_bdd hμw_pos h𝒢'_psd
  obtain ⟨BK, hBK⟩ := (hcomp.insert 0).isBounded.subset_closedBall 0
  have hsub : augReducedCausalGainSet P Q R A B C 𝒢' ⊆ Metric.closedBall 0 BK :=
    closure_minimal (convexHull_min hBK (convex_closedBall 0 BK)) Metric.isClosed_closedBall
  exact (isCompact_closedBall (0 : Matrix (Fin T × m) (Fin T × p) ℝ) BK).of_isClosed_subset
    isClosed_closure hsub

/-- Exact equivalence of `IsMinOn` between `causalGainSet` and `reducedCausalGainSet` for every
`sig ∈ 𝒢'`. -/
theorem isMinOn_causalGainSet_iff_isMinOn_reducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} (hsig : sig ∈ 𝒢')
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosDef)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} :
    (K ∈ causalGainSet T m p ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) K) ↔
    (K ∈ reducedCausalGainSet P Q R A B C 𝒢' ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (reducedCausalGainSet P Q R A B C 𝒢') K) := by
  obtain ⟨⟨_, hB_min⟩, hB_uniq⟩ := purifiedBestGain_spec hP hQ hR A B C hSx hSv hSw
  have hB_red := purifiedBestGain_mem_reducedCausalGainSet hP hQ hR A B C hsig hSx hSv hSw
  have hsub := reducedCausalGainSet_subset_causalGainSet P Q R A B C 𝒢'
  constructor
  · rintro ⟨hK, hmin⟩
    have hKeq := hB_uniq K hK hmin
    exact ⟨hKeq ▸ hB_red, fun U hU ↦ hmin (hsub hU)⟩
  · rintro ⟨hK_red, hmin_red⟩
    have hle : purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 ≤
        purifiedLinearCost P Q R A B C (purifiedBestGain P Q R A B C sig) sig.1 sig.2.1 sig.2.2 :=
      hmin_red hB_red
    exact ⟨hsub hK_red, fun U hU ↦ hle.trans (hB_min hU)⟩

/-- Exact equivalence of `IsMinOn` between `causalGainSet` and `augReducedCausalGainSet` for every
`sig ∈ 𝒢'`. -/
theorem isMinOn_causalGainSet_iff_isMinOn_augReducedCausalGainSet
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} (hsig : sig ∈ 𝒢')
    (hSx : sig.1.PosSemidef) (hSv : sig.2.1.PosSemidef) (hSw : sig.2.2.PosDef)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} :
    (K ∈ causalGainSet T m p ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (causalGainSet T m p) K) ↔
    (K ∈ augReducedCausalGainSet P Q R A B C 𝒢' ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2)
        (augReducedCausalGainSet P Q R A B C 𝒢') K) := by
  obtain ⟨⟨_, hB_min⟩, hB_uniq⟩ := purifiedBestGain_spec hP hQ hR A B C hSx hSv hSw
  have hB_aug := reducedCausalGainSet_subset_augReducedCausalGainSet P Q R A B C 𝒢'
    (purifiedBestGain_mem_reducedCausalGainSet hP hQ hR A B C hsig hSx hSv hSw)
  have hsub := augReducedCausalGainSet_subset_causalGainSet P Q R A B C 𝒢'
  constructor
  · rintro ⟨hK, hmin⟩
    have hKeq := hB_uniq K hK hmin
    exact ⟨hKeq ▸ hB_aug, fun U hU ↦ hmin (hsub hU)⟩
  · rintro ⟨hK_aug, hmin_aug⟩
    have hle : purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 ≤
        purifiedLinearCost P Q R A B C (purifiedBestGain P Q R A B C sig) sig.1 sig.2.1 sig.2.2 :=
      hmin_aug hB_aug
    exact ⟨hsub hK_aug, fun U hU ↦ hle.trans (hB_min hU)⟩

end ReducedGainSets

/-! ### Section 2: Covariance Gradient, Lipschitz Argmin Stability, and Danskin Smoothness -/

section DanskinSmoothness

variable {T : ℕ} {n m p : Type*}

/-- Continuous linear functional `sig ↦ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2`
representing the exact Fréchet derivative with respect to `(Sx, Sv, Sw)`. -/
def purifiedCostCovGrad [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun sig ↦ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2
      map_add' := fun u v ↦ purifiedLinearCost_add_cov P Q R A B C K u.1 v.1 u.2.1 v.2.1
        u.2.2 v.2.2
      map_smul' := fun c u ↦ by
        simpa [RingHom.id_apply, smul_eq_mul] using
          purifiedLinearCost_smul_cov P Q R A B C K c u.1 u.2.1 u.2.2 }
    ((Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C K‖ +
      (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C K‖ +
      (Fintype.card p : ℝ) ^ 2 * ‖purifiedMeasCostMat P Q R A B K‖)
    fun sig ↦ by
      change ‖purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2‖ ≤ _
      rw [Real.norm_eq_abs, purifiedLinearCost_def]
      have h1 := abs_trace_mul_le_card_sq (purifiedInitStateCostMat P Q R A B C K) sig.1
      have h2 := abs_trace_mul_le_card_sq (purifiedProcessCostMat P Q R A B C K) sig.2.1
      have h3 := abs_trace_mul_le_card_sq (purifiedMeasCostMat P Q R A B K) sig.2.2
      have hn1 : ‖sig.1‖ ≤ ‖sig‖ := le_max_left _ _
      have hn2 : ‖sig.2.1‖ ≤ ‖sig‖ := (le_max_left _ _).trans (le_max_right _ _)
      have hn3 : ‖sig.2.2‖ ≤ ‖sig‖ := (le_max_right _ _).trans (le_max_right _ _)
      have b1 : (Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C K‖ * ‖sig.1‖ ≤
          (Fintype.card n : ℝ) ^ 2 * ‖purifiedInitStateCostMat P Q R A B C K‖ * ‖sig‖ := by gcongr
      have b2 : (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C K‖ * ‖sig.2.1‖ ≤
          (Fintype.card n : ℝ) ^ 2 * ‖purifiedProcessCostMat P Q R A B C K‖ * ‖sig‖ := by gcongr
      have b3 : (Fintype.card p : ℝ) ^ 2 * ‖purifiedMeasCostMat P Q R A B K‖ * ‖sig.2.2‖ ≤
          (Fintype.card p : ℝ) ^ 2 * ‖purifiedMeasCostMat P Q R A B K‖ * ‖sig‖ := by gcongr
      have habs : |(purifiedInitStateCostMat P Q R A B C K * sig.1).trace +
            (purifiedProcessCostMat P Q R A B C K * sig.2.1).trace +
            (purifiedMeasCostMat P Q R A B K * sig.2.2).trace| ≤
          |(purifiedInitStateCostMat P Q R A B C K * sig.1).trace| +
            |(purifiedProcessCostMat P Q R A B C K * sig.2.1).trace| +
            |(purifiedMeasCostMat P Q R A B K * sig.2.2).trace| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith

/-- Evaluation of `purifiedCostCovGrad` equals `purifiedLinearCost`. -/
@[simp, grind =] lemma purifiedCostCovGrad_apply
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    purifiedCostCovGrad P Q R A B C K sig =
      purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 := by
  rw [purifiedCostCovGrad]; rfl

/-- Exact Fréchet derivative of `purifiedLinearCost` with respect to `(Sx, Sv, Sw)`. -/
theorem hasFDerivAt_purifiedLinearCost_cov
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (sig₀ : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    HasFDerivAt (fun sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ ↦
        purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2)
      (purifiedCostCovGrad P Q R A B C K) sig₀ :=
  (purifiedCostCovGrad P Q R A B C K).hasFDerivAt

/-- `LipschitzOnWith` regularity of `K ↦ purifiedCostCovGrad P Q R A B C K` on any bounded set `X`.
-/
theorem exists_lipschitzOnWith_purifiedCostCovGrad
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)} (hX : Bornology.IsBounded X) :
    ∃ L : ℝ≥0, LipschitzOnWith L (purifiedCostCovGrad P Q R A B C) X := by
  obtain ⟨LM, hLx, hPv, hPw⟩ := exists_lipschitzOnWith_purifiedCostMats P Q R A B C hX
  let Lval : ℝ := (2 * (Fintype.card n : ℝ) ^ 2 + (Fintype.card p : ℝ) ^ 2) * (LM : ℝ)
  let Lnn : ℝ≥0 := ⟨Lval, by positivity⟩
  refine ⟨Lnn, lipschitzOnWith_iff_norm_sub_le.mpr fun K₁ hK₁ K₂ hK₂ ↦ ?_⟩
  change ‖purifiedCostCovGrad P Q R A B C K₁ - purifiedCostCovGrad P Q R A B C K₂‖ ≤
    Lval * ‖K₁ - K₂‖
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun sig ↦ ?_
  rw [sub_apply, Real.norm_eq_abs, purifiedCostCovGrad_apply,
    purifiedCostCovGrad_apply, purifiedLinearCost_def, purifiedLinearCost_def]
  have hsplit : ((purifiedInitStateCostMat P Q R A B C K₁ * sig.1).trace +
        (purifiedProcessCostMat P Q R A B C K₁ * sig.2.1).trace +
        (purifiedMeasCostMat P Q R A B K₁ * sig.2.2).trace) -
      ((purifiedInitStateCostMat P Q R A B C K₂ * sig.1).trace +
        (purifiedProcessCostMat P Q R A B C K₂ * sig.2.1).trace +
        (purifiedMeasCostMat P Q R A B K₂ * sig.2.2).trace) =
      ((purifiedInitStateCostMat P Q R A B C K₁ -
        purifiedInitStateCostMat P Q R A B C K₂) * sig.1).trace +
      ((purifiedProcessCostMat P Q R A B C K₁ -
        purifiedProcessCostMat P Q R A B C K₂) * sig.2.1).trace +
      ((purifiedMeasCostMat P Q R A B K₁ -
        purifiedMeasCostMat P Q R A B K₂) * sig.2.2).trace := by
    simp only [Matrix.sub_mul, Matrix.trace_sub]; ring
  rw [hsplit]
  have hn1 : ‖sig.1‖ ≤ ‖sig‖ := le_max_left _ _
  have hn2 : ‖sig.2.1‖ ≤ ‖sig‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hn3 : ‖sig.2.2‖ ≤ ‖sig‖ := (le_max_right _ _).trans (le_max_right _ _)
  have b1 : |((purifiedInitStateCostMat P Q R A B C K₁ -
      purifiedInitStateCostMat P Q R A B C K₂) * sig.1).trace| ≤
      (Fintype.card n : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖ := by
    refine (abs_trace_mul_le_card_sq _ _).trans ?_
    gcongr
    exact hLx.norm_sub_le hK₁ hK₂
  have b2 : |((purifiedProcessCostMat P Q R A B C K₁ -
      purifiedProcessCostMat P Q R A B C K₂) * sig.2.1).trace| ≤
      (Fintype.card n : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖ := by
    refine (abs_trace_mul_le_card_sq _ _).trans ?_
    gcongr
    exact hPv.norm_sub_le hK₁ hK₂
  have b3 : |((purifiedMeasCostMat P Q R A B K₁ -
      purifiedMeasCostMat P Q R A B K₂) * sig.2.2).trace| ≤
      (Fintype.card p : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖ := by
    refine (abs_trace_mul_le_card_sq _ _).trans ?_
    gcongr
    exact hPw.norm_sub_le hK₁ hK₂
  calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ Lval * ‖K₁ - K₂‖ * ‖sig‖ := by
        have hsum : ((Fintype.card n : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖ +
            (Fintype.card n : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖) +
            (Fintype.card p : ℝ) ^ 2 * ((LM : ℝ) * ‖K₁ - K₂‖) * ‖sig‖ =
            Lval * ‖K₁ - K₂‖ * ‖sig‖ := by dsimp only [Lval]; ring
        linarith

/-- **Lipschitz stability of optimal purified gains**: on any domain `𝒢'` with `Sx ⪰ 0`, `Sv ⪰ 0`,
and `μw • 1 ≤ Sw` (`0 < μw`), any bounded argmin map `xBest` into a convex set `X` is globally
`LipschitzOnWith` on `𝒢'`. -/
theorem exists_lipschitzOnWith_argmin_purifiedLinearCost
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)} (hX_conv : Convex ℝ X)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {μw : ℝ} (hμw_pos : 0 < μw)
    (h𝒢'_psd : ∀ sig ∈ 𝒢', sig.1.PosSemidef ∧ sig.2.1.PosSemidef ∧
      algebraMap ℝ (Matrix p p ℝ) μw ≤ sig.2.2)
    {xBest : (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) → Matrix (Fin T × m) (Fin T × p) ℝ}
    (hxBest_min : ∀ sig ∈ 𝒢', xBest sig ∈ X ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2) X (xBest sig))
    (hxBest_bdd : Bornology.IsBounded (xBest '' 𝒢')) :
    ∃ LK : ℝ≥0,
      LipschitzOnWith LK (fun sig ↦ gainToEuclidean T m p (xBest sig)) 𝒢' ∧
      LipschitzOnWith LK xBest 𝒢' := by
  classical
  obtain ⟨μR, hμR_pos, hμR⟩ := posDef_forall_exists_algebraMap_le hR
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_purifiedCostCovGrad P Q R A B C hxBest_bdd
  let μ : ℝ := 2 * μR * μw
  have hμ_pos : 0 < μ := by positivity
  let LK : ℝ≥0 := ⟨(Lg : ℝ) / μ, by positivity⟩
  have heucl : LipschitzOnWith LK (fun sig ↦ gainToEuclidean T m p (xBest sig)) 𝒢' := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro sig₁ hsig₁ sig₂ hsig₂
    let e := gainToEuclidean T m p
    let U := e '' X
    have hU_conv : Convex ℝ U := hX_conv.linear_image e.toLinearMap
    obtain ⟨hSx₁, hSv₁, hSw₁⟩ := h𝒢'_psd sig₁ hsig₁
    obtain ⟨hSx₂, hSv₂, hSw₂⟩ := h𝒢'_psd sig₂ hsig₂
    have hsc₁ := strongConvexOn_purifiedLinearCost_euclidean hP hQ hμR_pos.le hμR A B C hSx₁ hSv₁
      hμw_pos.le hSw₁ hU_conv
    have hsc₂ := strongConvexOn_purifiedLinearCost_euclidean hP hQ hμR_pos.le hμR A B C hSx₂ hSv₂
      hμw_pos.le hSw₂ hU_conv
    have hq₁ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc₁.neg
      (u := e (xBest sig₁)) (v := e (xBest sig₂))
      (fun z ⟨W, hW, hz⟩ ↦ by
        subst hz
        have hle : purifiedLinearCost P Q R A B C (xBest sig₁) sig₁.1 sig₁.2.1 sig₁.2.2 ≤
            purifiedLinearCost P Q R A B C W sig₁.1 sig₁.2.1 sig₁.2.2 :=
          (hxBest_min sig₁ hsig₁).2 hW
        change -purifiedLinearCost P Q R A B C (e.symm (e W)) sig₁.1 sig₁.2.1 sig₁.2.2 ≤
          -purifiedLinearCost P Q R A B C (e.symm (e (xBest sig₁))) sig₁.1 sig₁.2.1 sig₁.2.2
        simpa only [e, ContinuousLinearEquiv.symm_apply_apply, neg_le_neg_iff] using hle)
      ⟨xBest sig₁, (hxBest_min sig₁ hsig₁).1, rfl⟩ ⟨xBest sig₂, (hxBest_min sig₂ hsig₂).1, rfl⟩
    have hq₂ := half_mul_norm_sub_sq_le_sub_of_isMaxOn_strongConcaveOn hsc₂.neg
      (u := e (xBest sig₂)) (v := e (xBest sig₁))
      (fun z ⟨W, hW, hz⟩ ↦ by
        subst hz
        have hle : purifiedLinearCost P Q R A B C (xBest sig₂) sig₂.1 sig₂.2.1 sig₂.2.2 ≤
            purifiedLinearCost P Q R A B C W sig₂.1 sig₂.2.1 sig₂.2.2 :=
          (hxBest_min sig₂ hsig₂).2 hW
        change -purifiedLinearCost P Q R A B C (e.symm (e W)) sig₂.1 sig₂.2.1 sig₂.2.2 ≤
          -purifiedLinearCost P Q R A B C (e.symm (e (xBest sig₂))) sig₂.1 sig₂.2.1 sig₂.2.2
        simpa only [e, ContinuousLinearEquiv.symm_apply_apply, neg_le_neg_iff] using hle)
      ⟨xBest sig₂, (hxBest_min sig₂ hsig₂).1, rfl⟩ ⟨xBest sig₁, (hxBest_min sig₁ hsig₁).1, rfl⟩
    simp only [Pi.neg_apply, e, ContinuousLinearEquiv.symm_apply_apply,
      norm_sub_rev (gainToEuclidean T m p (xBest sig₂))
        (gainToEuclidean T m p (xBest sig₁))] at hq₁ hq₂
    have hsum_sq : μ * ‖e (xBest sig₁) - e (xBest sig₂)‖ ^ 2 ≤
        (purifiedCostCovGrad P Q R A B C (xBest sig₂) -
          purifiedCostCovGrad P Q R A B C (xBest sig₁)) (sig₁ - sig₂) := by
      simp only [sub_apply, map_sub, purifiedCostCovGrad_apply]
      dsimp only [μ, e] at hq₁ hq₂ ⊢
      linarith
    have hrhs : (purifiedCostCovGrad P Q R A B C (xBest sig₂) -
          purifiedCostCovGrad P Q R A B C (xBest sig₁)) (sig₁ - sig₂) ≤
        (Lg : ℝ) * ‖e (xBest sig₁) - e (xBest sig₂)‖ * ‖sig₁ - sig₂‖ := by
      calc _ ≤ ‖(purifiedCostCovGrad P Q R A B C (xBest sig₂) -
              purifiedCostCovGrad P Q R A B C (xBest sig₁)) (sig₁ - sig₂)‖ := le_abs_self _
        _ ≤ ‖purifiedCostCovGrad P Q R A B C (xBest sig₂) -
              purifiedCostCovGrad P Q R A B C (xBest sig₁)‖ * ‖sig₁ - sig₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((Lg : ℝ) * ‖xBest sig₂ - xBest sig₁‖) * ‖sig₁ - sig₂‖ := by
            gcongr
            exact hLg.norm_sub_le ⟨sig₂, hsig₂, rfl⟩ ⟨sig₁, hsig₁, rfl⟩
        _ ≤ ((Lg : ℝ) * ‖e (xBest sig₁) - e (xBest sig₂)‖) * ‖sig₁ - sig₂‖ := by
            gcongr
            rw [norm_sub_rev, ← map_sub]
            exact norm_le_norm_gainToEuclidean _
        _ = _ := by ring
    change ‖e (xBest sig₁) - e (xBest sig₂)‖ ≤ ((Lg : ℝ) / μ) * ‖sig₁ - sig₂‖
    by_cases h0 : ‖e (xBest sig₁) - e (xBest sig₂)‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖e (xBest sig₁) - e (xBest sig₂)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : μ * ‖e (xBest sig₁) - e (xBest sig₂)‖ ≤ (Lg : ℝ) * ‖sig₁ - sig₂‖ :=
        le_of_mul_le_mul_right (by linarith [hsum_sq.trans hrhs]) hpos
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ_pos]
      linarith
  refine ⟨LK, heucl, lipschitzOnWith_iff_norm_sub_le.mpr fun sig₁ hsig₁ sig₂ hsig₂ ↦ ?_⟩
  calc ‖xBest sig₁ - xBest sig₂‖
      ≤ ‖gainToEuclidean T m p (xBest sig₁ - xBest sig₂)‖ := norm_le_norm_gainToEuclidean _
    _ = ‖gainToEuclidean T m p (xBest sig₁) - gainToEuclidean T m p (xBest sig₂)‖ := by
        rw [map_sub]
    _ ≤ (LK : ℝ) * ‖sig₁ - sig₂‖ := heucl.norm_sub_le hsig₁ hsig₂

/-- Minimax inner envelope `purifiedEnvelope P Q R A B C X sig := inf_{K ∈ X} J(K, sig)`. -/
def purifiedEnvelope [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (X : Set (Matrix (Fin T × m) (Fin T × p) ℝ))
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) : ℝ :=
  sInf ((fun K ↦ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2) '' X)

/-- Definitional formula for `purifiedEnvelope`. -/
lemma purifiedEnvelope_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (X : Set (Matrix (Fin T × m) (Fin T × p) ℝ))
    (sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) :
    purifiedEnvelope P Q R A B C X sig =
      sInf ((fun K ↦ purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2) '' X) := by
  rw [purifiedEnvelope]

/-- When `K ∈ X` minimizes `purifiedLinearCost` on `X`, `purifiedEnvelope` equals
`purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2`. -/
lemma purifiedEnvelope_eq_of_isMinOn [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    {sig : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ}
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ X)
    (hmin : IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2) X K) :
    purifiedEnvelope P Q R A B C X sig =
      purifiedLinearCost P Q R A B C K sig.1 sig.2.1 sig.2.2 :=
  IsLeast.csInf_eq ⟨⟨K, hK, rfl⟩, by rintro _ ⟨U, hU, rfl⟩; exact hmin hU⟩

/-- Concavity of `purifiedEnvelope` on any convex domain `𝒢'` admitting inner minimizers on `X`. -/
theorem concaveOn_purifiedEnvelope [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)} (h𝒢' : Convex ℝ 𝒢')
    (hmin : ∀ sig ∈ 𝒢', ∃ K ∈ X,
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2) X K) :
    ConcaveOn ℝ 𝒢' (purifiedEnvelope P Q R A B C X) :=
  concaveOn_sInf_partialMin h𝒢'
    (fun K _ ↦ concaveOn_purifiedLinearCost_cov P Q R A B C K h𝒢') hmin

/-- **Domain-restricted Danskin differentiability (`HasFDerivWithinAt`) of `purifiedEnvelope`**
at any `sig₀ ∈ 𝒢'` without open-neighborhood interiority assumptions. -/
theorem hasFDerivWithinAt_purifiedEnvelope [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)}
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {xBest : (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) → Matrix (Fin T × m) (Fin T × p) ℝ}
    (hxBest_min : ∀ sig ∈ 𝒢', xBest sig ∈ X ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2) X (xBest sig))
    {sig₀ : Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ} (hsig₀ : sig₀ ∈ 𝒢')
    (hgrad_cont : ContinuousWithinAt (fun sig ↦ purifiedCostCovGrad P Q R A B C (xBest sig))
      𝒢' sig₀) :
    HasFDerivWithinAt (purifiedEnvelope P Q R A B C X)
      (purifiedCostCovGrad P Q R A B C (xBest sig₀)) 𝒢' sig₀ := by
  rw [hasFDerivWithinAt_iff_tendsto]
  let d := purifiedCostCovGrad P Q R A B C
  have hbound : ∀ᶠ sig in 𝓝[𝒢'] sig₀,
      ‖sig - sig₀‖⁻¹ * ‖purifiedEnvelope P Q R A B C X sig -
        purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀)‖ ≤
      ‖d (xBest sig) - d (xBest sig₀)‖ := by
    filter_upwards [self_mem_nhdsWithin] with sig hsig
    have hF_sig := purifiedEnvelope_eq_of_isMinOn P Q R A B C (hxBest_min sig hsig).1
      (hxBest_min sig hsig).2
    have hF_sig₀ := purifiedEnvelope_eq_of_isMinOn P Q R A B C (hxBest_min sig₀ hsig₀).1
      (hxBest_min sig₀ hsig₀).2
    have hup : purifiedEnvelope P Q R A B C X sig -
        purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀) ≤ 0 := by
      have hmin_sig : purifiedLinearCost P Q R A B C (xBest sig) sig.1 sig.2.1 sig.2.2 ≤
          purifiedLinearCost P Q R A B C (xBest sig₀) sig.1 sig.2.1 sig.2.2 :=
        (hxBest_min sig hsig).2 (hxBest_min sig₀ hsig₀).1
      rw [hF_sig, hF_sig₀, map_sub]
      simp only [d, purifiedCostCovGrad_apply]
      linarith
    have hlo : (d (xBest sig) - d (xBest sig₀)) (sig - sig₀) ≤
        purifiedEnvelope P Q R A B C X sig -
          purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀) := by
      have hmin_sig₀ : purifiedLinearCost P Q R A B C (xBest sig₀) sig₀.1 sig₀.2.1 sig₀.2.2 ≤
          purifiedLinearCost P Q R A B C (xBest sig) sig₀.1 sig₀.2.1 sig₀.2.2 :=
        (hxBest_min sig₀ hsig₀).2 (hxBest_min sig hsig).1
      rw [hF_sig, hF_sig₀, sub_apply, map_sub, map_sub]
      simp only [d, purifiedCostCovGrad_apply]
      linarith
    have habs : ‖purifiedEnvelope P Q R A B C X sig -
        purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀)‖ ≤
        ‖d (xBest sig) - d (xBest sig₀)‖ * ‖sig - sig₀‖ := by
      rw [Real.norm_eq_abs, abs_of_nonpos hup]
      calc -(purifiedEnvelope P Q R A B C X sig -
              purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀))
          ≤ -((d (xBest sig) - d (xBest sig₀)) (sig - sig₀)) := neg_le_neg hlo
        _ ≤ |((d (xBest sig) - d (xBest sig₀)) (sig - sig₀))| := neg_le_abs _
        _ ≤ ‖d (xBest sig) - d (xBest sig₀)‖ * ‖sig - sig₀‖ := by
            simpa only [Real.norm_eq_abs] using
              ContinuousLinearMap.le_opNorm (d (xBest sig) - d (xBest sig₀)) (sig - sig₀)
    by_cases h0 : ‖sig - sig₀‖ = 0
    · rw [h0, _root_.inv_zero, zero_mul]; exact norm_nonneg _
    · have hpos : 0 < ‖sig - sig₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc ‖sig - sig₀‖⁻¹ * ‖purifiedEnvelope P Q R A B C X sig -
              purifiedEnvelope P Q R A B C X sig₀ - d (xBest sig₀) (sig - sig₀)‖
          ≤ ‖sig - sig₀‖⁻¹ * (‖d (xBest sig) - d (xBest sig₀)‖ * ‖sig - sig₀‖) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hpos.le)
        _ = ‖d (xBest sig) - d (xBest sig₀)‖ := by field_simp
  have htend : Tendsto (fun sig ↦ ‖d (xBest sig) - d (xBest sig₀)‖) (𝓝[𝒢'] sig₀) (𝓝 0) := by
    simpa only [d, sub_self, norm_zero] using
      (hgrad_cont.tendsto.sub (tendsto_const_nhds (x := d (xBest sig₀)))).norm
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbound htend

/-- **Global `LipschitzOnWith` smoothness of the Danskin envelope gradient** on `𝒢'`. -/
theorem exists_lipschitzOnWith_purifiedCostCovGrad_argmin
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosDef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {X : Set (Matrix (Fin T × m) (Fin T × p) ℝ)} (hX_conv : Convex ℝ X)
    {𝒢' : Set (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ)}
    {μw : ℝ} (hμw_pos : 0 < μw)
    (h𝒢'_psd : ∀ sig ∈ 𝒢', sig.1.PosSemidef ∧ sig.2.1.PosSemidef ∧
      algebraMap ℝ (Matrix p p ℝ) μw ≤ sig.2.2)
    {xBest : (Matrix n n ℝ × Matrix n n ℝ × Matrix p p ℝ) → Matrix (Fin T × m) (Fin T × p) ℝ}
    (hxBest_min : ∀ sig ∈ 𝒢', xBest sig ∈ X ∧
      IsMinOn (fun U ↦ purifiedLinearCost P Q R A B C U sig.1 sig.2.1 sig.2.2) X (xBest sig))
    (hxBest_bdd : Bornology.IsBounded (xBest '' 𝒢')) :
    ∃ Lenv : ℝ≥0,
      LipschitzOnWith Lenv (fun sig ↦ purifiedCostCovGrad P Q R A B C (xBest sig)) 𝒢' ∧
      ContinuousOn xBest 𝒢' ∧
      ∀ sig₀ ∈ 𝒢', HasFDerivWithinAt (purifiedEnvelope P Q R A B C X)
        (purifiedCostCovGrad P Q R A B C (xBest sig₀)) 𝒢' sig₀ := by
  obtain ⟨LK, -, hLK⟩ := exists_lipschitzOnWith_argmin_purifiedLinearCost hP hQ hR A B C hX_conv
    hμw_pos h𝒢'_psd hxBest_min hxBest_bdd
  obtain ⟨Lg, hLg⟩ := exists_lipschitzOnWith_purifiedCostCovGrad P Q R A B C hxBest_bdd
  have hcomp : LipschitzOnWith (Lg * LK)
      (fun sig ↦ purifiedCostCovGrad P Q R A B C (xBest sig)) 𝒢' :=
    hLg.comp hLK (mapsTo_image xBest 𝒢')
  exact ⟨Lg * LK, hcomp, hLK.continuousOn,
    fun sig₀ hsig₀ ↦ hasFDerivWithinAt_purifiedEnvelope P Q R A B C hxBest_min hsig₀
      (hcomp.continuousOn sig₀ hsig₀)⟩

/-- Concrete non-vacuity witness on `T = 1, n = m = p = Fin 1` verifying compactness of
`reducedCausalGainSet` and `augReducedCausalGainSet` and Danskin smoothness on a Gelbrich product
ambiguity set. -/
theorem exists_purifiedOutputEnvelope_fin_one_witness :
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let 𝒢' : Set (Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ ×
        Matrix (Fin 1) (Fin 1) ℝ) :=
      gelbrichCovBall I1 1 ×ˢ (gelbrichCovBall I1 1 ×ˢ gelbrichCovBallLowerBound I1 (1 / 2) (1 / 4))
    let K' := reducedCausalGainSet 1 (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
        (fun _ ↦ I1) (fun _ ↦ I1) 𝒢'
    let K'' := augReducedCausalGainSet 1 (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
        (fun _ ↦ I1) (fun _ ↦ I1) 𝒢'
    𝒢'.Nonempty ∧ IsCompact K' ∧ IsCompact K'' ∧
      ∃ Lenv : ℝ≥0, LipschitzOnWith Lenv
        (fun sig ↦ purifiedCostCovGrad 1 (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
          (fun _ ↦ I1) (fun _ ↦ I1)
          (purifiedBestGain 1 (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
            (fun _ ↦ I1) sig)) 𝒢' := by
  intro I1 𝒢' K' K''
  have h1_mem : I1 ∈ gelbrichCovBall I1 1 := self_mem_gelbrichCovBall Matrix.PosSemidef.one
    zero_le_one
  have h1_lb : algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 4) ≤ I1 := by
    rw [Matrix.le_iff]
    have hsub : I1 - algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 4) =
        (3 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp only [I1, Matrix.sub_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_eq,
        Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul]
      norm_num
    rw [hsub]; exact Matrix.PosSemidef.one.smul (by norm_num)
  have h1_w : I1 ∈ gelbrichCovBallLowerBound I1 (1 / 2) (1 / 4) :=
    self_mem_gelbrichCovBallLowerBound Matrix.PosSemidef.one (by norm_num) h1_lb
  have h𝒢'_ne : 𝒢'.Nonempty := ⟨(I1, I1, I1), h1_mem, h1_mem, h1_w⟩
  have h𝒢'_comp : IsCompact 𝒢' := (isCompact_gelbrichCovBall Matrix.PosSemidef.one 1).prod
    ((isCompact_gelbrichCovBall Matrix.PosSemidef.one 1).prod
      (isCompact_gelbrichCovBallLowerBound Matrix.PosSemidef.one (1 / 2) (1 / 4)))
  have h𝒢'_psd : ∀ sig ∈ 𝒢', sig.1.PosSemidef ∧ sig.2.1.PosSemidef ∧
      algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℝ) (1 / 4) ≤ sig.2.2 :=
    fun _ hsig ↦ ⟨hsig.1.1, hsig.2.1.1, hsig.2.2.2⟩
  have hK'_comp := isCompact_reducedCausalGainSet (T := 1) Matrix.PosSemidef.one
    (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosDef.one)
    (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) h𝒢'_comp.isBounded (by norm_num) h𝒢'_psd
  have hK''_comp := isCompact_augReducedCausalGainSet (T := 1) Matrix.PosSemidef.one
    (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosDef.one)
    (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) h𝒢'_comp.isBounded (by norm_num) h𝒢'_psd
  have hxBest_sub : purifiedBestGain 1 (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
      (fun _ ↦ I1) (fun _ ↦ I1) '' 𝒢' ⊆ K' := by
    rintro _ ⟨sig, hsig, rfl⟩
    exact purifiedBestGain_mem_reducedCausalGainSet Matrix.PosSemidef.one
      (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosDef.one)
      (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) hsig (h𝒢'_psd sig hsig).1 (h𝒢'_psd sig hsig).2.1
      (posDef_of_pos_algebraMap_le (by norm_num) (h𝒢'_psd sig hsig).2.2)
  obtain ⟨Lenv, hLenv, -, -⟩ := exists_lipschitzOnWith_purifiedCostCovGrad_argmin (T := 1)
    Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one) (fun _ ↦ Matrix.PosDef.one)
    (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) convex_causalGainSet (by norm_num) h𝒢'_psd
    (fun sig hsig ↦ (purifiedBestGain_spec Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one)
      (fun _ ↦ Matrix.PosDef.one) (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
      (h𝒢'_psd sig hsig).1 (h𝒢'_psd sig hsig).2.1
      (posDef_of_pos_algebraMap_le (by norm_num) (h𝒢'_psd sig hsig).2.2)).1)
    (hK'_comp.isBounded.subset hxBest_sub)
  exact ⟨h𝒢'_ne, hK'_comp, hK''_comp, Lenv, hLenv⟩

end DanskinSmoothness

end Optimization

end
