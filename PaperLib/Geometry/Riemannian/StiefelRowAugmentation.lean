module

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric

import PaperLib.Geometry.Riemannian.StiefelGeodesic

/-!
# Row Augmentation Isometric Immersion and Open Conjecture on Stiefel Manifolds

Formalizes the zero-row augmentation map $\iota_N : \mathrm{St}(n, p) \to \mathrm{St}(n + N, p)$
appending $N$ zero rows, proves that $\iota_N$ is an exact $g_\beta$-isometric immersion
($L_\beta(\iota_N \circ \gamma) = L_\beta(\gamma)$ and
$d_\beta^{\mathrm{ext}}(\iota_N(U), \iota_N(\tilde{U})) \le d_\beta^{\mathrm{ext}}(U, \tilde{U})$
unconditionally for all $\beta > 0$), defines `Stiefel.RowAugmentationConjecture` (Mataigne, Absil,
and Miolane 2026), proves the $N = 0$ base case unconditionally, and exhibits a $p = n = 1$
component sharpness witness.

## Main declarations

* `Stiefel.zeroPadMatrix`, `Stiefel.zeroPadMatrixCLM`, `Stiefel.zeroPadRows`.
* `Stiefel.betaAmbientBilin_zeroPadMatrix`, `Stiefel.contMDiff_zeroPadRows`,
  `Stiefel.betaPathELength_zeroPadRows`.
* `Stiefel.betaEDist_zeroPadRows_le`, `Stiefel.betaDist_zeroPadRows_le_of_joined`,
  `Stiefel.betaDist_zeroPadRows_le_of_lt`, `Stiefel.betaEDist_zeroPadRows_zero`.
* `Stiefel.RowAugmentationConjecture`,
  `Stiefel.RowAugmentationConjecture.betaDist_zeroPadRows_eq_of_lt`,
  `Stiefel.RowAugmentationConjecture.betaEDist_zeroPadRows_eq_of_joined`,
  `Stiefel.betaDist_zeroPadRows_ne_fin11`.

## References

* Simon Mataigne, P.-A. Absil, Nina Miolane, *Bounds on geodesic distances on the Stiefel
  manifold for a family of Riemannian metrics*, arXiv:2408.07072 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle Function Manifold MeasureTheory Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal Topology

noncomputable section

namespace Stiefel

section RowAugmentation
open scoped Matrix.Norms.Frobenius

private lemma frob_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Append $N$ zero rows to an $n \times p$ matrix, producing an $(n + N) \times p$ matrix. -/
def zeroPadMatrix {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin (n + N)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M i₁ j) (fun _ ↦ 0) i

theorem zeroPadMatrix_def {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    zeroPadMatrix N M = Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ M i₁ j) (fun _ ↦ 0) i := by
  rfl

@[simp]
theorem zeroPadMatrix_castAdd {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) : zeroPadMatrix N M (Fin.castAdd N i) j = M i j := by
  simp [zeroPadMatrix_def]

@[simp]
theorem zeroPadMatrix_natAdd {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin N) (j : Fin p) : zeroPadMatrix N M (Fin.natAdd n i) j = 0 := by
  simp [zeroPadMatrix_def]

/-- Gram products are preserved under `Stiefel.zeroPadMatrix`. -/
@[simp]
theorem transpose_zeroPadMatrix_mul {n p q : ℕ} (N : ℕ) (M₁ : Matrix (Fin n) (Fin p) ℝ)
    (M₂ : Matrix (Fin n) (Fin q) ℝ) : (zeroPadMatrix N M₁)ᵀ * zeroPadMatrix N M₂ = M₁ᵀ * M₂ := by
  ext j₁ j₂; simp [Matrix.mul_apply, Fin.sum_univ_add]

/-- Continuous linear map bundling of `Stiefel.zeroPadMatrix`. -/
def zeroPadMatrixCLM (n p N : ℕ) :
    Matrix (Fin n) (Fin p) ℝ →L[ℝ] Matrix (Fin (n + N)) (Fin p) ℝ :=
  LinearMap.mkContinuous
    { toFun := zeroPadMatrix N
      map_add' := fun _ _ ↦ by
        ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp
      map_smul' := fun _ _ ↦ by
        ext i j; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp }
    1 fun M ↦ by
      rw [one_mul]; refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, transpose_zeroPadMatrix_mul]

@[simp]
theorem zeroPadMatrixCLM_apply {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    zeroPadMatrixCLM n p N M = zeroPadMatrix N M := by rfl

/-- `Stiefel.zeroPadMatrix` preserves the Frobenius norm. -/
@[simp]
theorem norm_zeroPadMatrix {n p : ℕ} (N : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    ‖zeroPadMatrix N M‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frob_norm_sq_eq_trace, frob_norm_sq_eq_trace, transpose_zeroPadMatrix_mul]

/-- `Stiefel.zeroPadMatrix` preserves `Stiefel.betaAmbientBilin` for all $\beta \in \mathbb{R}$. -/
theorem betaAmbientBilin_zeroPadMatrix {n p : ℕ} (N : ℕ) (β : ℝ)
    (M Δ₁ Δ₂ : Matrix (Fin n) (Fin p) ℝ) :
    betaAmbientBilin (Fin (n + N)) p β (zeroPadMatrix N M)
        (zeroPadMatrix N Δ₁) (zeroPadMatrix N Δ₂) = betaAmbientBilin (Fin n) p β M Δ₁ Δ₂ := by
  rw [betaAmbientBilin_apply, betaAmbientBilin_apply]
  have hexp (k : ℕ) (X A B : Matrix (Fin k) (Fin p) ℝ) :
      Aᵀ * (1 - (1 - β) • (X * Xᵀ)) * B = Aᵀ * B - (1 - β) • ((Aᵀ * X) * (Xᵀ * B)) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [hexp, hexp]; simp only [transpose_zeroPadMatrix_mul]

/-- Row-augmentation map $\iota_N : \mathrm{St}(n, p) \to \mathrm{St}(n + N, p)$ appending $N$
zero rows to an orthonormal $p$-frame. -/
def zeroPadRows {n p : ℕ} (N : ℕ) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    TauCeti.stiefel (EuclideanSpace ℝ (Fin (n + N))) p :=
  ofMatrix (zeroPadMatrix N (toMatrix U)) <| by
    rw [transpose_zeroPadMatrix_mul, transpose_toMatrix_mul_self]

@[simp]
theorem toMatrix_zeroPadRows {n p : ℕ} (N : ℕ)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    toMatrix (zeroPadRows N U) = zeroPadMatrix N (toMatrix U) := toMatrix_ofMatrix _ _

@[simp]
theorem zeroPadRows_zero {n p : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    zeroPadRows 0 U = U := by
  apply toMatrix_injective; rw [toMatrix_zeroPadRows]; ext i j
  exact zeroPadMatrix_castAdd 0 (toMatrix U) i j

/-- `Stiefel.zeroPadRows N` is real-analytic (`ContMDiff ... r` for every `r : ℕ∞ω`). -/
theorem contMDiff_zeroPadRows {n p : ℕ} (N : ℕ) {r : ℕ∞ω} :
    ContMDiff (modelCorners (EuclideanSpace ℝ (Fin n)) p)
      (modelCorners (EuclideanSpace ℝ (Fin (n + N))) p) r
      (zeroPadRows N : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p → _) :=
  codRestrict_stiefel_of_matrix
    ((zeroPadMatrixCLM n p N).contDiff.contMDiff.comp contMDiff_toMatrix) fun U ↦ by
      dsimp only [Function.comp_apply]
      rw [zeroPadMatrixCLM_apply, transpose_zeroPadMatrix_mul, transpose_toMatrix_mul_self]

/-- `Stiefel.zeroPadRows N` preserves `Stiefel.betaPathELength` on $[0, 1]$ for `C^1` curves. -/
theorem betaPathELength_zeroPadRows {n p : ℕ} (N : ℕ) {β : ℝ} (hβ : 0 < β)
    {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1)) :
    betaPathELength (Fin (n + N)) p β hβ (zeroPadRows N ∘ γ) 0 1 =
      betaPathELength (Fin n) p β hβ γ 0 1 := by
  have hγN : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ (Fin (n + N))) p) 1
      (zeroPadRows N ∘ γ) (Icc 0 1) := (contMDiff_zeroPadRows N (r := 1)).comp_contMDiffOn hγ
  rw [betaPathELength_eq_ofReal_betaCurveLength hβ hγN,
    betaPathELength_eq_ofReal_betaCurveLength hβ hγ, betaCurveLength_def, betaCurveLength_def]
  congr 1
  have hmat : toMatrix ∘ (zeroPadRows N ∘ γ) = zeroPadMatrixCLM n p N ∘ (toMatrix ∘ γ) := by
    funext t; simp only [Function.comp_apply, toMatrix_zeroPadRows, zeroPadMatrixCLM_apply]
  rw [hmat, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hγt := hγ.contMDiffAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hdiff : DifferentiableAt ℝ (toMatrix ∘ γ) t :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1) (γ t)).comp t hγt)).differentiableAt
      one_ne_zero
  have hderiv : deriv (⇑(zeroPadMatrixCLM n p N) ∘ (toMatrix ∘ γ)) t =
      zeroPadMatrix N (deriv (toMatrix ∘ γ) t) := by
    simpa [Function.comp_def] using
      ((zeroPadMatrixCLM n p N).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
  simp only [Function.comp_apply, zeroPadMatrixCLM_apply, hderiv, betaAmbientBilin_zeroPadMatrix]

/-- **Unconditional row-augmentation upper bound (`betaEDist`).** -/
theorem betaEDist_zeroPadRows_le {n p : ℕ} (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    betaEDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) ≤
      betaEDist (Fin n) p β hβ U Ũ := by
  rw [betaEDist_def (Fin n)]
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γW h0 h1 hγW ↦ ?_
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦ (γW t).ofWithMetric
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1) :=
    TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγW
  have hγW_eq : (fun t ↦ toWithBeta hβ (γ t)) = γW :=
    funext fun t ↦ toWithBeta_ofWithMetric (γW t)
  rw [← hγW_eq, ← betaPathELength_def, ← betaPathELength_zeroPadRows N hβ hγ]
  exact betaEDist_le_betaPathELength hβ ((contMDiff_zeroPadRows N (r := 1)).comp_contMDiffOn hγ)
    (congrArg (zeroPadRows N) (by simpa [γ] using congrArg TauCeti.WithMetric.ofWithMetric h0))
    (congrArg (zeroPadRows N) (by simpa [γ] using congrArg TauCeti.WithMetric.ofWithMetric h1))

/-- **Unconditional row-augmentation upper bound (`betaDist`)** on path components. -/
theorem betaDist_zeroPadRows_le_of_joined {n p : ℕ} (N : ℕ) {β : ℝ} (hβ : 0 < β)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hJ : Joined U Ũ) :
    betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) ≤
      betaDist (Fin n) p β hβ U Ũ := by
  rw [betaDist_def, betaDist_def]
  exact ENNReal.toReal_mono (betaEDist_lt_top_of_joined hβ hJ).ne
    (betaEDist_zeroPadRows_le N hβ U Ũ)

/-- When $p < n$, `betaDist` never increases under row augmentation for any $U, \tilde{U}$. -/
theorem betaDist_zeroPadRows_le_of_lt {n p : ℕ} (hpn : p < n) (N : ℕ) {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) ≤
      betaDist (Fin n) p β hβ U Ũ := by
  let _ := pathConnectedSpace_stiefel_euclidean hpn
  exact betaDist_zeroPadRows_le_of_joined N hβ (PathConnectedSpace.joined U Ũ)

/-- **Unconditional base case $N = 0$**: appending zero rows preserves `betaEDist` identically. -/
theorem betaEDist_zeroPadRows_zero {n p : ℕ} {β : ℝ} (hβ : 0 < β)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    betaEDist (Fin (n + 0)) p β hβ (zeroPadRows 0 U) (zeroPadRows 0 Ũ) =
      betaEDist (Fin n) p β hβ U Ũ := by simp

/-- **Row-augmentation conjecture for Stiefel $\beta$-metrics** (Mataigne, Absil, and Miolane
2026): for all $1 \le p \le n$, $N \in \mathbb{N}$, and $\beta \in (0, 1]$, appending $N$ zero rows
preserves `betaDist` between Stiefel frames in the same path component. -/
def RowAugmentationConjecture : Prop :=
  ∀ (n p N : ℕ), 1 ≤ p → p ≤ n → ∀ (β : ℝ) (hβ : 0 < β), β ≤ 1 →
    ∀ (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p), Joined U Ũ →
      betaDist (Fin n) p β hβ U Ũ =
        betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ)

theorem rowAugmentationConjecture_def :
    RowAugmentationConjecture =
      ∀ (n p N : ℕ), 1 ≤ p → p ≤ n → ∀ (β : ℝ) (hβ : 0 < β), β ≤ 1 →
        ∀ (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p), Joined U Ũ →
          betaDist (Fin n) p β hβ U Ũ =
            betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) := by rfl

@[simp]
theorem rowAugmentationConjecture_iff :
    RowAugmentationConjecture ↔
      ∀ (n p N : ℕ), 1 ≤ p → p ≤ n → ∀ (β : ℝ) (hβ : 0 < β), β ≤ 1 →
        ∀ (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p), Joined U Ũ →
          betaDist (Fin n) p β hβ U Ũ =
            betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) := by rfl

/-- Under `Stiefel.RowAugmentationConjecture`, when $1 \le p < n$, row augmentation preserves
`betaDist` between all pairs $U, \tilde{U}$ for every $\beta \in (0, 1]$. -/
theorem RowAugmentationConjecture.betaDist_zeroPadRows_eq_of_lt
    (hconj : RowAugmentationConjecture) {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) (N : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    betaDist (Fin n) p β hβ U Ũ =
      betaDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) := by
  let _ := pathConnectedSpace_stiefel_euclidean hpn
  exact hconj n p N hp hpn.le β hβ hβ1 U Ũ (PathConnectedSpace.joined U Ũ)

/-- Under `Stiefel.RowAugmentationConjecture`, row augmentation preserves `betaEDist` on path
components for all $1 \le p \le n$ and $\beta \in (0, 1]$. -/
theorem RowAugmentationConjecture.betaEDist_zeroPadRows_eq_of_joined
    (hconj : RowAugmentationConjecture) {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (N : ℕ)
    {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hJ : Joined U Ũ) :
    betaEDist (Fin n) p β hβ U Ũ =
      betaEDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) := by
  have hlt1 : betaEDist (Fin n) p β hβ U Ũ < ⊤ := betaEDist_lt_top_of_joined hβ hJ
  have hlt2 : betaEDist (Fin (n + N)) p β hβ (zeroPadRows N U) (zeroPadRows N Ũ) < ⊤ :=
    (betaEDist_zeroPadRows_le N hβ U Ũ).trans_lt hlt1
  have heq := hconj n p N hp hpn β hβ hβ1 U Ũ hJ
  rw [betaDist_def, betaDist_def] at heq
  exact (ENNReal.toReal_eq_toReal_iff' hlt1.ne hlt2.ne).mp heq

/-- **Hypothesis-sharpness witness ($p = n = 1, N = 1$):** omitting `Joined U Ũ` when $p = n$
falsifies distance preservation under row augmentation, because $\pm 1 \in \mathrm{St}(1, 1)$ lie
in distinct components (`betaEDist = ⊤`, `betaDist = 0`) whereas $\pm e_1 \in \mathrm{St}(2, 1)$
lie at positive finite distance. -/
theorem betaDist_zeroPadRows_ne_fin11 {β : ℝ} (hβ : 0 < β) :
    ∃ U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1,
      ¬ Joined U Ũ ∧ betaEDist (Fin 1) 1 β hβ U Ũ = ⊤ ∧
        betaDist (Fin 1) 1 β hβ U Ũ ≠
          betaDist (Fin (1 + 1)) 1 β hβ (zeroPadRows 1 U) (zeroPadRows 1 Ũ) := by
  let U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1 := ofMatrix 1 (by simp)
  let Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1 := ofMatrix (-1) (by simp)
  have hnotJ : ¬ Joined U Ũ := by
    rintro ⟨γ⟩
    let ev : TauCeti.stiefel (EuclideanSpace ℝ (Fin 1)) 1 → ℝ := fun W ↦ toMatrix W 0 0
    have hev_cont : Continuous ev :=
      ((Matrix.entryLinearMap ℝ ℝ (0 : Fin 1)
        (0 : Fin 1)).toContinuousLinearMap).continuous.comp
        (contMDiff_toMatrix (ι := Fin 1) (p := 1) (r := 0)).continuous
    have hev_sq : ∀ W, ev W * ev W = 1 := fun W ↦ by
      simpa [ev, Matrix.mul_apply] using congr_fun (congr_fun (transpose_toMatrix_mul_self W) 0) 0
    let f : ℝ → ℝ := fun t ↦ ev (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    obtain ⟨t, _, hft⟩ := intermediate_value_Icc' zero_le_one
      (hev_cont.comp (γ.continuous.comp continuous_projIcc)).continuousOn
      (by simp [f, ev, U, Ũ] : (0 : ℝ) ∈ Icc (f 1) (f 0))
    have hsq := hev_sq (γ (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    have hft' : f t = 0 := hft
    change f t * f t = 1 at hsq; rw [hft', mul_zero] at hsq; norm_num at hsq
  have hedist_top : betaEDist (Fin 1) 1 β hβ U Ũ = ⊤ := by
    by_contra hne; exact hnotJ (joined_of_betaEDist_lt_top (lt_top_iff_ne_top.mpr hne))
  refine ⟨U, Ũ, hnotJ, hedist_top, ?_⟩
  rw [betaDist_def (Fin 1), hedist_top, ENNReal.toReal_top]; intro hzero
  obtain ⟨Q, A, B, _, _, _, hexp, hsq⟩ :=
    exists_minimizing_betaGeodesic_of_card_gt (show 1 < Fintype.card (Fin (1 + 1)) by simp) hβ
      (zeroPadRows 1 U) (zeroPadRows 1 Ũ)
  rw [← hzero, zero_pow two_ne_zero] at hsq
  have hA0 : A = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]))
  have hB0 : B = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]))
  have hgen0 : betaGeodesicGenerator A B β = 0 := by simp [betaGeodesicGenerator_def, hA0, hB0]
  rw [betaGeodesicMatrix_def, hgen0, hA0] at hexp
  simp only [smul_zero, NormedSpace.exp_zero, Matrix.mul_one, Matrix.fromCols_mul_fromRows,
    Matrix.mul_zero, add_zero] at hexp
  have h00 := congr_fun (congr_fun hexp (Fin.castAdd 1 (0 : Fin 1))) 0
  rw [toMatrix_zeroPadRows, toMatrix_zeroPadRows, zeroPadMatrix_castAdd, zeroPadMatrix_castAdd,
    toMatrix_ofMatrix, toMatrix_ofMatrix] at h00
  norm_num at h00

end RowAugmentation

end Stiefel

end
