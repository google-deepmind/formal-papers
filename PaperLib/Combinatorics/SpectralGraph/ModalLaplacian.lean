module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Modal Laplacian Decomposition, Disagreement Subspace, and Kronecker Actions

This module develops the orthogonal modal decomposition of the combinatorial graph Laplacian
`SimpleGraph.lapMatrix` on the disagreement subspace $\mathbf{1}^\perp \subseteq \mathbb{R}^V$,
together with vector-valued agreement/disagreement modal projections, Parseval energy identities,
and Kronecker modal actions for networked multi-agent systems:

1. **Disagreement subspace and Laplacian eigenbasis**:
   - `SimpleGraph.onesVec`: the all-ones agreement vector $\mathbf{1} \in \mathbb{R}^V$.
   - `SimpleGraph.disagreeSubmodule`: the orthogonal complement $\mathbf{1}^\perp$, characterized by
     zero coordinate sum (`SimpleGraph.mem_disagreeSubmodule_iff`) and dimension
     `SimpleGraph.laplacianDisagreeDim` ($|V| - 1$, `SimpleGraph.finrank_disagreeSubmodule`).
   - `SimpleGraph.disagreeLaplacianMap`: the symmetric restriction of $L(G)$ to
     `SimpleGraph.disagreeSubmodule`.
   - `SimpleGraph.laplacianDisagreeBasis` and `SimpleGraph.laplacianDisagreeEigenvalues`:
     orthonormal eigenbasis and antitone disagreement eigenvalues
     $\lambda_0(G) \ge \dots \ge \lambda_{|V|-2}(G)$
     (`SimpleGraph.antitone_laplacianDisagreeEigenvalues`), identifying the largest disagreement
     eigenvalue with `SimpleGraph.largestLapEigenvalue`
     (`SimpleGraph.laplacianDisagreeEigenvalues_zero_eq_largestLapEigenvalue`) and establishing
     spectral enclosure `SimpleGraph.mem_Icc_laplacianDisagreeEigenvalues` in
     $[a(G), \lambda_{\max}(G)]$.
2. **Vector-valued modal projections, Parseval identities, and Kronecker actions**:
   - `SimpleGraph.agreeAvg`, `SimpleGraph.agreeModalCoord`, `SimpleGraph.disagreeModalCoord`, and
     `SimpleGraph.disagreePart` for node-indexed state arrays `x : V → d → ℝ`.
   - Exact Pythagorean/Parseval identities `SimpleGraph.sum_sq_eq_agree_add_sum_disagree`,
     `SimpleGraph.sum_sq_disagreePart_eq`, and `SimpleGraph.sum_sq_agreeAvg_eq`.
   - Kronecker modal decoupling identities `SimpleGraph.agreeModalCoord_mulVec`,
     `SimpleGraph.disagreeModalCoord_mulVec`, `SimpleGraph.agreeModalCoord_lapMulVec`,
     `SimpleGraph.disagreeModalCoord_lapMulVec`, and `SimpleGraph.agreeAvg_lapMulVec`.

## Main declarations

- `SimpleGraph.laplacianDisagreeDim`, `SimpleGraph.pos_laplacianDisagreeDim`,
  `SimpleGraph.onesVec`, `SimpleGraph.disagreeSubmodule`, `SimpleGraph.mem_disagreeSubmodule_iff`,
  `SimpleGraph.finrank_disagreeSubmodule`, `SimpleGraph.disagreeLaplacianMap`,
  `SimpleGraph.laplacianDisagreeBasis`, `SimpleGraph.laplacianDisagreeEigenvalues`,
  `SimpleGraph.antitone_laplacianDisagreeEigenvalues`,
  `SimpleGraph.lapMatrix_mulVec_laplacianDisagreeBasis`,
  `SimpleGraph.sum_laplacianDisagreeBasis_eq_zero`,
  `SimpleGraph.algebraicConnectivity_le_laplacianDisagreeEigenvalues`,
  `SimpleGraph.laplacianDisagreeEigenvalues_le_max`,
  `SimpleGraph.laplacianDisagreeEigenvalues_zero_eq_largestLapEigenvalue`,
  `SimpleGraph.mem_Icc_laplacianDisagreeEigenvalues`.
- `SimpleGraph.agreeAvg`, `SimpleGraph.agreeModalCoord`, `SimpleGraph.disagreeModalCoord`,
  `SimpleGraph.disagreePart`, `SimpleGraph.sum_sq_eq_agree_add_sum_disagree`,
  `SimpleGraph.sum_sq_disagreePart_eq`, `SimpleGraph.sum_sq_agreeAvg_eq`,
  `SimpleGraph.agreeModalCoord_mulVec`, `SimpleGraph.disagreeModalCoord_mulVec`,
  `SimpleGraph.agreeModalCoord_lapMulVec`, `SimpleGraph.disagreeModalCoord_lapMulVec`,
  `SimpleGraph.agreeAvg_lapMulVec`.

## References

* Gerald Gebhardt, Hamideh Saadabadi, Herbert Werner, *Event-Triggered l2-Optimal Formation
  Control with State-Estimation for Agents Modeled as LPV Systems*, arXiv:2209.01888 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Disagreement Subspace and Eigenbasis of `G.lapMatrix ℝ` -/

section DisagreementSpectrum

/-- Dimension $|V| - 1$ of the disagreement subspace $\mathbf{1}^\perp \subseteq \mathbb{R}^V$. -/
def laplacianDisagreeDim (V : Type*) [Fintype V] : ℕ :=
  Fintype.card V - 1

/-- Definitional unfolding of `SimpleGraph.laplacianDisagreeDim`. -/
theorem laplacianDisagreeDim_def (V : Type*) [Fintype V] :
    laplacianDisagreeDim V = Fintype.card V - 1 :=
  by rfl

/-- On any nontrivial finite vertex type, the disagreement dimension $|V| - 1$ is positive. -/
theorem pos_laplacianDisagreeDim (V : Type*) [Fintype V] [Nontrivial V] :
    0 < laplacianDisagreeDim V :=
  Nat.sub_pos_of_lt Fintype.one_lt_card

/-- The all-ones agreement vector $\mathbf{1} \in \mathbb{R}^V$. -/
def onesVec (V : Type*) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))

@[simp]
theorem onesVec_apply {V : Type*} (v : V) : onesVec V v = 1 :=
  by rfl

/-- The disagreement subspace $\mathbf{1}^\perp \subseteq \mathbb{R}^V$ orthogonal to
`onesVec V`. -/
noncomputable def disagreeSubmodule (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) :=
  (ℝ ∙ onesVec V)ᗮ

private theorem inner_euclideanSpace_eq_dotProduct {V : Type*} [Fintype V]
    (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem norm_sq_euclideanSpace_eq_sum_sq {V : Type*} [Fintype V]
    (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ v : V, (WithLp.ofLp x v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

/-- Characterization of membership in `SimpleGraph.disagreeSubmodule` by zero coordinate sum. -/
@[simp]
theorem mem_disagreeSubmodule_iff {V : Type*} [Fintype V] {v : EuclideanSpace ℝ V} :
    v ∈ disagreeSubmodule V ↔ ∑ x : V, WithLp.ofLp v x = 0 := by
  rw [disagreeSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_left,
    inner_euclideanSpace_eq_dotProduct, dotProduct]
  simp [onesVec]

/-- The disagreement subspace `SimpleGraph.disagreeSubmodule` has dimension
`laplacianDisagreeDim V`. -/
@[simp]
theorem finrank_disagreeSubmodule (V : Type*) [Fintype V] :
    Module.finrank ℝ (disagreeSubmodule V) = laplacianDisagreeDim V := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have : Nonempty V := ⟨v₀⟩
    have hones_ne : onesVec V ≠ 0 := by
      intro h0
      have hv₀ := congr_fun (congrArg WithLp.ofLp h0) v₀
      simp [onesVec] at hv₀
    have hcard : Fintype.card V = laplacianDisagreeDim V + 1 :=
      (Nat.sub_add_cancel Fintype.card_pos).symm
    have hfact : Fact (Module.finrank ℝ (EuclideanSpace ℝ V) = laplacianDisagreeDim V + 1) :=
      ⟨by rw [finrank_euclideanSpace, hcard]⟩
    rw [disagreeSubmodule]
    exact @Submodule.finrank_orthogonal_span_singleton ℝ (EuclideanSpace ℝ V) _ _ _
      (laplacianDisagreeDim V) hfact (onesVec V) hones_ne
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [Module.finrank_zero_of_subsingleton, laplacianDisagreeDim, Fintype.card_eq_zero]

/-- `Matrix.toEuclideanLin (G.lapMatrix ℝ)` maps every vector into
`SimpleGraph.disagreeSubmodule`. -/
theorem mem_disagreeSubmodule_toEuclideanLin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : EuclideanSpace ℝ V) :
    Matrix.toEuclideanLin (G.lapMatrix ℝ) v ∈ disagreeSubmodule V := by
  have hL_symm : (Matrix.toEuclideanLin (G.lapMatrix ℝ)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : Matrix.toEuclideanLin (G.lapMatrix ℝ) (onesVec V) = 0 := by
    apply PiLp.ext
    intro x
    have hrow := congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
    simpa [Matrix.toLpLin_apply, onesVec, Pi.one_def] using hrow
  rw [disagreeSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [hL_symm v (onesVec V), hL_ones, inner_zero_right]

/-- The restriction of `Matrix.toEuclideanLin (G.lapMatrix ℝ)` to `disagreeSubmodule V`. -/
noncomputable def disagreeLaplacianMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    disagreeSubmodule V →ₗ[ℝ] disagreeSubmodule V :=
  (Matrix.toEuclideanLin (G.lapMatrix ℝ)).restrict
    (fun v _ ↦ G.mem_disagreeSubmodule_toEuclideanLin v)

@[simp]
theorem coe_disagreeLaplacianMap_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : disagreeSubmodule V) :
    (disagreeLaplacianMap G w : EuclideanSpace ℝ V) =
      Matrix.toEuclideanLin (G.lapMatrix ℝ) (w : EuclideanSpace ℝ V) :=
  by rfl

/-- `SimpleGraph.disagreeLaplacianMap` is a symmetric linear endomorphism. -/
theorem isSymmetric_disagreeLaplacianMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (disagreeLaplacianMap G).IsSymmetric := fun v w ↦
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)) v w

/-- Orthonormal eigenbasis of `disagreeSubmodule V` for `disagreeLaplacianMap G`. -/
noncomputable def laplacianDisagreeBasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    OrthonormalBasis (Fin (laplacianDisagreeDim V)) ℝ (disagreeSubmodule V) :=
  (isSymmetric_disagreeLaplacianMap G).eigenvectorBasis (finrank_disagreeSubmodule V)

/-- Antitone disagreement eigenvalues of `G.lapMatrix ℝ` indexed by `Fin (laplacianDisagreeDim V)`.
-/
noncomputable def laplacianDisagreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (laplacianDisagreeDim V) → ℝ :=
  (isSymmetric_disagreeLaplacianMap G).eigenvalues (finrank_disagreeSubmodule V)

/-- The disagreement eigenvalues `G.laplacianDisagreeEigenvalues` are antitone. -/
theorem antitone_laplacianDisagreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone G.laplacianDisagreeEigenvalues :=
  (isSymmetric_disagreeLaplacianMap G).eigenvalues_antitone (finrank_disagreeSubmodule V)

/-- Eigenvector equation for `SimpleGraph.laplacianDisagreeBasis` under `G.lapMatrix ℝ`. -/
theorem lapMatrix_mulVec_laplacianDisagreeBasis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V)) :
    G.lapMatrix ℝ *ᵥ ⇑(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) =
      G.laplacianDisagreeEigenvalues i • ⇑(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) := by
  have h1 : disagreeLaplacianMap G (G.laplacianDisagreeBasis i) =
      G.laplacianDisagreeEigenvalues i • G.laplacianDisagreeBasis i :=
    (isSymmetric_disagreeLaplacianMap G).apply_eigenvectorBasis (finrank_disagreeSubmodule V) i
  have h2 :
      Matrix.toEuclideanLin (G.lapMatrix ℝ) (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) =
        G.laplacianDisagreeEigenvalues i • (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) :=
    congrArg Subtype.val h1
  have h3 : G.lapMatrix ℝ *ᵥ ⇑(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) =
      WithLp.ofLp (Matrix.toEuclideanLin (G.lapMatrix ℝ)
        (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V)) := rfl
  rw [h3, h2]
  rfl

/-- Every disagreement basis vector has zero coordinate sum over `V`. -/
@[simp]
theorem sum_laplacianDisagreeBasis_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V)) :
    ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v = 0 :=
  mem_disagreeSubmodule_iff.mp (G.laplacianDisagreeBasis i).property

/-- Every disagreement eigenvalue is bounded below by `G.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_laplacianDisagreeEigenvalues {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (laplacianDisagreeDim V)) :
    G.algebraicConnectivity ≤ G.laplacianDisagreeEigenvalues i := by
  have hu_sq : ∑ v : V, ((G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v) ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V)]
    change ‖G.laplacianDisagreeBasis i‖ ^ 2 = 1
    rw [(G.laplacianDisagreeBasis).orthonormal.1 i, one_pow]
  have hu_ne : (⇑(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) : V → ℝ) ≠ 0 := by
    intro h0
    simp [h0] at hu_sq
  exact algebraicConnectivity_le_of_eigenvector G hu_ne
    (G.sum_laplacianDisagreeBasis_eq_zero i) (G.lapMatrix_mulVec_laplacianDisagreeBasis i)

/-- Every disagreement eigenvalue is bounded above by `G.largestLapEigenvalue`. -/
theorem laplacianDisagreeEigenvalues_le_max {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (laplacianDisagreeDim V)) :
    G.laplacianDisagreeEigenvalues i ≤ G.largestLapEigenvalue := by
  have hu_sq : ∑ v : V, ((G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v) ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V)]
    change ‖G.laplacianDisagreeBasis i‖ ^ 2 = 1
    rw [(G.laplacianDisagreeBasis).orthonormal.1 i, one_pow]
  have hu_ne : (⇑(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) : V → ℝ) ≠ 0 := by
    intro h0
    simp [h0] at hu_sq
  exact G.le_largestLapEigenvalue_of_eigenvector hu_ne (G.lapMatrix_mulVec_laplacianDisagreeBasis i)

/-- On any nontrivial finite vertex type, the largest disagreement eigenvalue coincides with
`G.largestLapEigenvalue`. -/
theorem laplacianDisagreeEigenvalues_zero_eq_largestLapEigenvalue {V : Type*} [Fintype V]
    [Nontrivial V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.laplacianDisagreeEigenvalues ⟨0, pos_laplacianDisagreeDim V⟩ = G.largestLapEigenvalue := by
  let idx₀ : Fin (laplacianDisagreeDim V) := ⟨0, pos_laplacianDisagreeDim V⟩
  apply le_antisymm (G.laplacianDisagreeEigenvalues_le_max idx₀)
  rcases eq_or_lt_of_le G.largestLapEigenvalue_nonneg with hzero | hpos_max
  · rw [← hzero]
    exact G.algebraicConnectivity_nonneg.trans
      (G.algebraicConnectivity_le_laplacianDisagreeEigenvalues idx₀)
  · have hcard : 0 < Fintype.card V := Fintype.card_pos
    let hH := G.isHermitian_lapMatrix ℝ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let i₀ : V := e ⟨0, hcard⟩
    let u : EuclideanSpace ℝ V := hH.eigenvectorBasis i₀
    have hu_eig : G.lapMatrix ℝ *ᵥ ⇑u = G.largestLapEigenvalue • ⇑u := by
      have h1 := hH.mulVec_eigenvectorBasis i₀
      have h2 : hH.eigenvalues i₀ = G.largestLapEigenvalue := by
        rw [largestLapEigenvalue_def, lapEigenvalues_def]
        simp [Matrix.IsHermitian.eigenvalues, i₀, e]
      rwa [h2] at h1
    have hu_mem : u ∈ disagreeSubmodule V := by
      rw [mem_disagreeSubmodule_iff]
      have hdot : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ ⇑u) = 0 := by
        rw [← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm]
        change ⇑u ⬝ᵥ (G.lapMatrix ℝ *ᵥ 1) = 0
        rw [G.lapMatrix_mulVec_one_eq_zero ℝ, dotProduct_zero]
      rw [hu_eig, dotProduct_smul, smul_eq_mul] at hdot
      have hsum : (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ ⇑u = ∑ x : V, WithLp.ofLp u x := by
        simp [dotProduct]
      rw [hsum] at hdot
      exact (mul_eq_zero.mp hdot).resolve_left hpos_max.ne'
    let w : disagreeSubmodule V := ⟨u, hu_mem⟩
    have hw_sq : ‖w‖ ^ 2 = 1 := by
      change ‖u‖ ^ 2 = 1
      rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    let b := G.laplacianDisagreeBasis
    have hnorm : ∑ i : Fin (laplacianDisagreeDim V), (b.repr w i) ^ 2 = 1 := by
      calc ∑ i : Fin (laplacianDisagreeDim V), (b.repr w i) ^ 2
          = ‖b.repr w‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        _ = ‖w‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
        _ = 1 := hw_sq
    have hLw : disagreeLaplacianMap G w = G.largestLapEigenvalue • w := by
      apply Subtype.ext
      apply PiLp.ext
      intro x
      exact congr_fun hu_eig x
    have hrepr_L : ∀ i : Fin (laplacianDisagreeDim V),
        b.repr (disagreeLaplacianMap G w) i = G.laplacianDisagreeEigenvalues i * b.repr w i := by
      intro i
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hbi : disagreeLaplacianMap G (b i) = G.laplacianDisagreeEigenvalues i • b i :=
        (isSymmetric_disagreeLaplacianMap G).apply_eigenvectorBasis (finrank_disagreeSubmodule V) i
      rw [← isSymmetric_disagreeLaplacianMap G (b i) w, hbi,
        inner_smul_left, starRingEnd_apply, star_trivial]
    have hquad1 : ⟪w, disagreeLaplacianMap G w⟫_ℝ = G.largestLapEigenvalue := by
      rw [hLw, inner_smul_right, real_inner_self_eq_norm_sq, hw_sq, mul_one]
    have hquad2 : ⟪w, disagreeLaplacianMap G w⟫_ℝ =
        ∑ i : Fin (laplacianDisagreeDim V),
          G.laplacianDisagreeEigenvalues i * (b.repr w i) ^ 2 := by
      rw [← b.repr.inner_map_map w (disagreeLaplacianMap G w),
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, hrepr_L]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hanti : ∀ i : Fin (laplacianDisagreeDim V),
        G.laplacianDisagreeEigenvalues i ≤ G.laplacianDisagreeEigenvalues idx₀ := fun i ↦
      G.antitone_laplacianDisagreeEigenvalues (by simp only [idx₀, Fin.le_def]; omega)
    calc G.largestLapEigenvalue
        = ∑ i : Fin (laplacianDisagreeDim V),
            G.laplacianDisagreeEigenvalues i * (b.repr w i) ^ 2 := hquad1.symm.trans hquad2
      _ ≤ ∑ i : Fin (laplacianDisagreeDim V),
            G.laplacianDisagreeEigenvalues idx₀ * (b.repr w i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hanti i) (sq_nonneg _)
      _ = G.laplacianDisagreeEigenvalues idx₀ *
            ∑ i : Fin (laplacianDisagreeDim V), (b.repr w i) ^ 2 := (Finset.mul_sum ..).symm
      _ = G.laplacianDisagreeEigenvalues idx₀ := by rw [hnorm, mul_one]

/-- Every disagreement eigenvalue lies in `[G.algebraicConnectivity, G.largestLapEigenvalue]`. -/
theorem mem_Icc_laplacianDisagreeEigenvalues {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (laplacianDisagreeDim V)) :
    G.laplacianDisagreeEigenvalues i ∈
      Set.Icc G.algebraicConnectivity G.largestLapEigenvalue :=
  ⟨G.algebraicConnectivity_le_laplacianDisagreeEigenvalues i,
    G.laplacianDisagreeEigenvalues_le_max i⟩

end DisagreementSpectrum

/-! ### 2. Vector-Valued Modal Projections, Parseval Identities, and Kronecker Actions -/

section ModalProjections

/-- Vertexwise arithmetic mean `agreeAvg x : d → ℝ` of a state array `x : V → d → ℝ`. -/
noncomputable def agreeAvg {V d : Type*} [Fintype V] (x : V → d → ℝ) : d → ℝ :=
  fun j ↦ (∑ v : V, x v j) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `SimpleGraph.agreeAvg`. -/
theorem agreeAvg_def {V d : Type*} [Fintype V] (x : V → d → ℝ) :
    agreeAvg x = fun j ↦ (∑ v : V, x v j) / (Fintype.card V : ℝ) :=
  by rfl

@[simp]
theorem agreeAvg_apply {V d : Type*} [Fintype V] (x : V → d → ℝ) (j : d) :
    agreeAvg x j = (∑ v : V, x v j) / (Fintype.card V : ℝ) :=
  by rfl

/-- Normalized agreement modal coordinate `agreeModalCoord x : d → ℝ` along $\mathbf{1}/\sqrt{|V|}$.
-/
noncomputable def agreeModalCoord {V d : Type*} [Fintype V] (x : V → d → ℝ) : d → ℝ :=
  fun j ↦ (∑ v : V, x v j) / √(Fintype.card V : ℝ)

/-- Definitional unfolding of `SimpleGraph.agreeModalCoord`. -/
theorem agreeModalCoord_def {V d : Type*} [Fintype V] (x : V → d → ℝ) :
    agreeModalCoord x = fun j ↦ (∑ v : V, x v j) / √(Fintype.card V : ℝ) :=
  by rfl

@[simp]
theorem agreeModalCoord_apply {V d : Type*} [Fintype V] (x : V → d → ℝ) (j : d) :
    agreeModalCoord x j = (∑ v : V, x v j) / √(Fintype.card V : ℝ) :=
  by rfl

/-- Disagreement modal coordinate `G.disagreeModalCoord i x : d → ℝ` along the `i`-th
disagreement eigenvector of `G.lapMatrix ℝ`. -/
noncomputable def disagreeModalCoord {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (x : V → d → ℝ) : d → ℝ :=
  fun j ↦ ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * x v j

/-- Definitional unfolding of `SimpleGraph.disagreeModalCoord`. -/
theorem disagreeModalCoord_def {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (x : V → d → ℝ) :
    G.disagreeModalCoord i x =
      fun j ↦ ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * x v j :=
  by rfl

@[simp]
theorem disagreeModalCoord_apply {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (x : V → d → ℝ) (j : d) :
    G.disagreeModalCoord i x j =
      ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * x v j :=
  by rfl

/-- Zero-mean disagreement component `disagreePart x v j = x v j - agreeAvg x j`. -/
noncomputable def disagreePart {V d : Type*} [Fintype V] (x : V → d → ℝ) : V → d → ℝ :=
  fun v j ↦ x v j - agreeAvg x j

/-- Definitional unfolding of `SimpleGraph.disagreePart`. -/
theorem disagreePart_def {V d : Type*} [Fintype V] (x : V → d → ℝ) :
    disagreePart x = fun v j ↦ x v j - agreeAvg x j :=
  by rfl

@[simp]
theorem disagreePart_apply {V d : Type*} [Fintype V] (x : V → d → ℝ) (v : V) (j : d) :
    disagreePart x v j = x v j - agreeAvg x j :=
  by rfl

/-- Additivity of `SimpleGraph.agreeModalCoord`. -/
theorem agreeModalCoord_add {V d : Type*} [Fintype V] (x y : V → d → ℝ) :
    agreeModalCoord (x + y) = agreeModalCoord x + agreeModalCoord y := by
  ext j
  simp [Finset.sum_add_distrib, add_div]

/-- Scalar homogeneity of `SimpleGraph.agreeModalCoord`. -/
theorem agreeModalCoord_smul {V d : Type*} [Fintype V] (c : ℝ) (x : V → d → ℝ) :
    agreeModalCoord (c • x) = c • agreeModalCoord x := by
  ext j
  simp [← Finset.mul_sum, mul_div_assoc]

/-- Additivity of `SimpleGraph.disagreeModalCoord`. -/
theorem disagreeModalCoord_add {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (x y : V → d → ℝ) :
    G.disagreeModalCoord i (x + y) = G.disagreeModalCoord i x + G.disagreeModalCoord i y := by
  ext j
  simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `SimpleGraph.disagreeModalCoord`. -/
theorem disagreeModalCoord_smul {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (c : ℝ) (x : V → d → ℝ) :
    G.disagreeModalCoord i (c • x) = c • G.disagreeModalCoord i x := by
  ext j
  simp [mul_left_comm, ← Finset.mul_sum]

private theorem sum_sq_disagreePart_coord_eq {V d : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → d → ℝ) (j : d) :
    ∑ v : V, disagreePart x v j ^ 2 =
      ∑ i : Fin (laplacianDisagreeDim V), G.disagreeModalCoord i x j ^ 2 := by
  let uDis : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v ↦ disagreePart x v j)
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have huDis_mem : uDis ∈ disagreeSubmodule V := by
    rw [mem_disagreeSubmodule_iff]
    simp only [uDis, disagreePart_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, agreeAvg_apply]
    rw [mul_div_cancel₀ _ hcard_ne, sub_self]
  let w : disagreeSubmodule V := ⟨uDis, huDis_mem⟩
  have hparseval := (G.laplacianDisagreeBasis).sum_sq_norm_inner_right w
  simp only [Real.norm_eq_abs, sq_abs] at hparseval
  have hnorm_w : ‖w‖ ^ 2 = ∑ v : V, disagreePart x v j ^ 2 := by
    change ‖uDis‖ ^ 2 = ∑ v : V, disagreePart x v j ^ 2
    rw [norm_sq_euclideanSpace_eq_sum_sq]
  rw [← hnorm_w, ← hparseval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  change ⟪(G.laplacianDisagreeBasis i : EuclideanSpace ℝ V), uDis⟫_ℝ = G.disagreeModalCoord i x j
  rw [inner_euclideanSpace_eq_dotProduct, dotProduct]
  simp only [uDis, disagreePart_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hbasis_sum : ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v = 0 :=
    G.sum_laplacianDisagreeBasis_eq_zero i
  change (∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * x v j) -
      (∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v) * agreeAvg x j =
    G.disagreeModalCoord i x j
  rw [hbasis_sum, zero_mul, sub_zero, disagreeModalCoord_apply]

/-- Parseval identity for the zero-mean disagreement component `SimpleGraph.disagreePart`. -/
theorem sum_sq_disagreePart_eq {V d : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → d → ℝ) :
    ∑ v : V, ∑ j : d, disagreePart x v j ^ 2 =
      ∑ i : Fin (laplacianDisagreeDim V), ∑ j : d, G.disagreeModalCoord i x j ^ 2 := by
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i j ↦ G.disagreeModalCoord i x j ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦ sum_sq_disagreePart_coord_eq G x j

/-- Parseval identity equating the total squared norm of `agreeAvg x` to the squared norm of
`agreeModalCoord x`. -/
theorem sum_sq_agreeAvg_eq {V d : Type*} [Fintype V] [Nonempty V] [Fintype d]
    (x : V → d → ℝ) :
    ∑ _v : V, ∑ j : d, agreeAvg x j ^ 2 = ∑ j : d, agreeModalCoord x j ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard_nonneg : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, agreeAvg_apply,
    agreeModalCoord_apply, div_pow, Real.sq_sqrt hcard_nonneg]
  field_simp

/-- Full orthogonal Parseval decomposition of squared Frobenius norm into agreement and disagreement
modal energies. -/
theorem sum_sq_eq_agree_add_sum_disagree {V d : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → d → ℝ) :
    ∑ v : V, ∑ j : d, x v j ^ 2 =
      (∑ j : d, agreeModalCoord x j ^ 2) +
        ∑ i : Fin (laplacianDisagreeDim V), ∑ j : d, G.disagreeModalCoord i x j ^ 2 := by
  rw [← sum_sq_agreeAvg_eq x, ← G.sum_sq_disagreePart_eq x]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun _ j ↦ agreeAvg x j ^ 2),
    Finset.sum_comm (f := fun v j ↦ disagreePart x v j ^ 2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : ∀ v : V,
      x v j ^ 2 =
        agreeAvg x j ^ 2 + disagreePart x v j ^ 2 + 2 * agreeAvg x j * disagreePart x v j :=
    fun v ↦ by simp only [disagreePart_apply]; ring
  simp_rw [hcol, Finset.sum_add_distrib]
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcross : ∑ v : V, 2 * agreeAvg x j * disagreePart x v j = 0 := by
    rw [← Finset.mul_sum]
    have hdis : ∑ v : V, disagreePart x v j = 0 := by
      simp only [disagreePart_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, agreeAvg_apply, mul_div_cancel₀ _ hcard_ne, sub_self]
    rw [hdis, mul_zero]
  rw [hcross, add_zero]

/-- Kronecker modal action on the agreement coordinate: `agreeModalCoord` commutes with
vertexwise matrix-vector multiplication `fun v ↦ M *ᵥ x v`. -/
theorem agreeModalCoord_mulVec {V d d' : Type*} [Fintype V] [Fintype d]
    (M : Matrix d' d ℝ) (x : V → d → ℝ) :
    agreeModalCoord (fun v ↦ M *ᵥ x v) = M *ᵥ agreeModalCoord x := by
  ext k
  simp only [agreeModalCoord_apply, Matrix.mulVec, dotProduct, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_div_assoc, ← Finset.mul_sum]

/-- Kronecker modal action on disagreement coordinates: `G.disagreeModalCoord i` commutes with
vertexwise matrix-vector multiplication `fun v ↦ M *ᵥ x v`. -/
theorem disagreeModalCoord_mulVec {V d d' : Type*} [Fintype V] [DecidableEq V]
    [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (laplacianDisagreeDim V)) (M : Matrix d' d ℝ) (x : V → d → ℝ) :
    G.disagreeModalCoord i (fun v ↦ M *ᵥ x v) = M *ᵥ G.disagreeModalCoord i x := by
  ext k
  simp only [disagreeModalCoord_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_left_comm _ (M k j)]

private theorem sum_lapMatrix_mul_eq_zero {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V → d → ℝ) (j : d) :
    ∑ v : V, (∑ u : V, G.lapMatrix ℝ v u • y u) j = 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [← Finset.sum_mul]
  have hcol : ∑ v : V, G.lapMatrix ℝ v u = 0 := by
    have hrow := congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) u
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hrow
    simpa [(G.isSymm_lapMatrix ℝ).apply] using hrow
  rw [hcol, zero_mul]

/-- Kronecker Laplacian action annihilates the agreement modal coordinate. -/
theorem agreeModalCoord_lapMulVec {V d d' : Type*} [Fintype V] [DecidableEq V] [Fintype d]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix d' d ℝ) (x : V → d → ℝ) :
    agreeModalCoord (fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • (M *ᵥ x u)) = 0 := by
  ext k
  simp only [agreeModalCoord_apply, Pi.zero_apply]
  rw [sum_lapMatrix_mul_eq_zero G (fun u ↦ M *ᵥ x u) k, zero_div]

private theorem disagreeModalCoord_lapMulVec_self {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (laplacianDisagreeDim V))
    (y : V → d → ℝ) :
    G.disagreeModalCoord i (fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • y u) =
      G.laplacianDisagreeEigenvalues i • G.disagreeModalCoord i y := by
  ext k
  simp only [disagreeModalCoord_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have heig : ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * G.lapMatrix ℝ v u =
      G.laplacianDisagreeEigenvalues i *
        (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) u := by
    have h := congr_fun (G.lapMatrix_mulVec_laplacianDisagreeBasis i) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simpa [(G.isSymm_lapMatrix ℝ).apply, mul_comm] using h
  calc
    ∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v * (G.lapMatrix ℝ v u * y u k)
        = (∑ v : V, (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) v *
            G.lapMatrix ℝ v u) * y u k := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
    _ = (G.laplacianDisagreeEigenvalues i *
          (G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) u) * y u k := by rw [heig]
    _ = G.laplacianDisagreeEigenvalues i *
          ((G.laplacianDisagreeBasis i : EuclideanSpace ℝ V) u * y u k) := by ring

/-- Kronecker Laplacian action scales the `i`-th disagreement modal coordinate by the `i`-th
disagreement eigenvalue `G.laplacianDisagreeEigenvalues i`. -/
theorem disagreeModalCoord_lapMulVec {V d d' : Type*} [Fintype V] [DecidableEq V]
    [Fintype d] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (laplacianDisagreeDim V)) (M : Matrix d' d ℝ) (x : V → d → ℝ) :
    G.disagreeModalCoord i (fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • (M *ᵥ x u)) =
      G.laplacianDisagreeEigenvalues i • (M *ᵥ G.disagreeModalCoord i x) := by
  rw [disagreeModalCoord_lapMulVec_self, G.disagreeModalCoord_mulVec]

/-- Laplacian coupling preserves the vertexwise arithmetic mean (`agreeAvg` of Laplacian coupling is
zero). -/
theorem agreeAvg_lapMulVec {V d : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → d → ℝ) :
    agreeAvg (fun v ↦ ∑ u : V, G.lapMatrix ℝ v u • x u) = 0 := by
  ext j
  rw [agreeAvg_apply, Pi.zero_apply, sum_lapMatrix_mul_eq_zero, zero_div]

end ModalProjections

end SimpleGraph
