module

public import PaperLib.Geometry.BlaschkePetkantschin.AffineGrassmannian
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceDeterminant
public import PaperLib.Geometry.BlaschkePetkantschin.TupleBlaschkePetkantschin

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Linear Span Blaschke–Petkantschin Formula and Block Gram Factorization

This module develops block subspace factorization of the tuple parallelepiped Gram volume
`EuclideanSpace.tupleGramVol`, the linear intersection Blaschke–Petkantschin sphere-product
constant `EuclideanSpace.bpInterConst`, and the linear span Blaschke–Petkantschin formula
`EuclideanSpace.lintegral_span_blaschke_petkantschin` on Euclidean Grassmannians under standard
Lean axioms.

## Main declarations

- `EuclideanSpace.tupleGramVol_append`, `EuclideanSpace.tupleGramVol_sumElim_comp`
- `EuclideanSpace.bpSphereConst_eq_prod_sphereArea_div`, `EuclideanSpace.bpInterConst`,
  `EuclideanSpace.bpInterConst_def`, `EuclideanSpace.bpInterConst_pos`,
  `EuclideanSpace.bpInterConst_nonneg`, `EuclideanSpace.bpInterConst_ne_zero`,
  `EuclideanSpace.bpInterConst_eq_prod_sphereArea_div`
- `EuclideanSpace.Grassmannian.measurable_lintegral_containedIn_pair`,
  `EuclideanSpace.lintegral_span_blaschke_petkantschin`,
  `EuclideanSpace.probMeasure_prod_subspaceDet_eq_zero_of_le`

## References

* Emil Dare, Markus Kiderlen, Christoph Thäle, *A Blaschke–Petkantschin formula for linear and
  affine subspaces with application to intersection probabilities*, arXiv:2404.14253 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix ProbabilityTheory

namespace EuclideanSpace

/-! ### 1. Block Subspace Factorization of `tupleGramVol` -/

section BlockTupleGram

private lemma tupleGramVol_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {u : Fin m → E} (hu : Orthonormal ℝ u) : tupleGramVol u = 1 := by
  have hG : (Matrix.of fun i j : Fin m ↦ ⟪u i, u j⟫_ℝ) = 1 := by
    ext i j; simp [orthonormal_iff_ite.mp hu i j, Matrix.one_apply]
  rw [tupleGramVol_def, hG, Matrix.det_one, Real.sqrt_one]

/-- Block subspace factorization of `tupleGramVol` under tuple concatenation `Fin.append`:
for any `x : Fin a → E` and `y : Fin b → E` with `a + b ≤ finrank ℝ E`,
`tupleGramVol (Fin.append x y)` equals `tupleGramVol x * tupleGramVol y` times the relative
subspace determinant `subspaceDet (span x) (span y)`. -/
theorem tupleGramVol_append {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : ℕ} (hab : a + b ≤ Module.finrank ℝ E)
    (x : Fin a → E) (y : Fin b → E) :
    tupleGramVol (Fin.append x y) =
      tupleGramVol x * tupleGramVol y *
        subspaceDet (Submodule.span ℝ (Set.range x)) (Submodule.span ℝ (Set.range y)) := by
  by_cases hx : LinearIndependent ℝ x
  · by_cases hy : LinearIndependent ℝ y
    · let SA := Submodule.span ℝ (Set.range x)
      let SB := Submodule.span ℝ (Set.range y)
      have hdimA : Module.finrank ℝ SA = a := by simpa [SA] using finrank_span_eq_card hx
      have hdimB : Module.finrank ℝ SB = b := by simpa [SB] using finrank_span_eq_card hy
      have hdimAB : Module.finrank ℝ SA + Module.finrank ℝ SB ≤ Module.finrank ℝ E := by omega
      let bA : OrthonormalBasis (Fin a) ℝ SA :=
        (stdOrthonormalBasis ℝ SA).reindex (finCongr hdimA)
      let bB : OrthonormalBasis (Fin b) ℝ SB :=
        (stdOrthonormalBasis ℝ SB).reindex (finCongr hdimB)
      let u : Fin a → E := fun i ↦ (bA i : E)
      let v : Fin b → E := fun j ↦ (bB j : E)
      have hu_orth : Orthonormal ℝ u := bA.orthonormal.comp_linearIsometry SA.subtypeₗᵢ
      have hv_orth : Orthonormal ℝ v := bB.orthonormal.comp_linearIsometry SB.subtypeₗᵢ
      let Rx : Matrix (Fin a) (Fin a) ℝ := Matrix.of fun i k ↦ ⟪u i, x k⟫_ℝ
      let Ry : Matrix (Fin b) (Fin b) ℝ := Matrix.of fun j l ↦ ⟪v j, y l⟫_ℝ
      have hx_expand : x = fun k ↦ ∑ i : Fin a, Rx i k • u i := funext fun k ↦ by
        simpa [Rx, u] using (congrArg (Subtype.val : SA → E)
          (bA.sum_repr' ⟨x k, Submodule.subset_span ⟨k, rfl⟩⟩)).symm
      have hy_expand : y = fun l ↦ ∑ j : Fin b, Ry j l • v j := funext fun l ↦ by
        simpa [Ry, v] using (congrArg (Subtype.val : SB → E)
          (bB.sum_repr' ⟨y l, Submodule.subset_span ⟨l, rfl⟩⟩)).symm
      have hvol_x : tupleGramVol x = |Rx.det| := by
        conv_lhs => rw [hx_expand]
        rw [tupleGramVol_linearCombination, tupleGramVol_orthonormal hu_orth, mul_one]
      have hvol_y : tupleGramVol y = |Ry.det| := by
        conv_lhs => rw [hy_expand]
        rw [tupleGramVol_linearCombination, tupleGramVol_orthonormal hv_orth, mul_one]
      let R : Matrix (Fin (a + b)) (Fin (a + b)) ℝ :=
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Rx 0 0 Ry)
      have hdet_R : |R.det| = tupleGramVol x * tupleGramVol y := by
        rw [hvol_x, hvol_y, ← abs_mul]
        congr 1; dsimp only [R]; rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
      have happ_expand : Fin.append x y =
          fun q : Fin (a + b) ↦ ∑ p : Fin (a + b), R p q • Fin.append u v p := by
        funext q; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q; rw [← finSumFinEquiv.sum_comp]
        rcases s with k | l
        · simp only [finSumFinEquiv_apply_left, Fin.append_left, Fintype.sum_sum_type, R,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          simpa [u, Fin.append_left] using congrFun hx_expand k
        · simp only [finSumFinEquiv_apply_right, Fin.append_right, Fintype.sum_sum_type, R,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
          simpa [v, Fin.append_right] using congrFun hy_expand l
      have hvol_uv : tupleGramVol (Fin.append u v) = subspaceDet SA SB := by
        have hsq : tupleGramVol (Fin.append u v) ^ 2 = subspaceDet SA SB ^ 2 := by
          let M : Matrix (Fin a) (Fin b) ℝ := Matrix.of fun i j ↦ ⟪u i, v j⟫_ℝ
          let _ : Invertible (1 : Matrix (Fin b) (Fin b) ℝ) := invertibleOne
          have hG : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
              (Matrix.of fun p q : Fin (a + b) ↦ ⟪Fin.append u v p, Fin.append u v q⟫_ℝ) =
              Matrix.fromBlocks 1 M Mᵀ 1 := by
            ext (i | j) (i' | j')
            · simp [orthonormal_iff_ite.mp hu_orth i i', Matrix.one_apply]
            · simp [M]
            · simp [M, real_inner_comm]
            · simp [orthonormal_iff_ite.mp hv_orth j j', Matrix.one_apply]
          rw [tupleGramVol_sq, ← Matrix.det_reindex_self finSumFinEquiv.symm, hG,
            Matrix.det_fromBlocks₂₂, Matrix.det_one, one_mul, invOf_one, Matrix.mul_one,
            subspaceDet_sq_eq_det_one_sub_mul_transpose hdimAB bA bB]
        exact (sq_eq_sq₀ (tupleGramVol_nonneg _) (subspaceDet_nonneg SA SB)).mp hsq
      conv_lhs => rw [happ_expand]
      rw [tupleGramVol_linearCombination, hdet_R, hvol_uv]
    · have hnot : ¬ LinearIndependent ℝ (Fin.append x y) := fun h ↦
        hy (by simpa [Function.comp_def, Fin.append_right] using
          h.comp (Fin.natAdd a) (Fin.natAdd_injective b a))
      rw [(tupleGramVol_eq_zero_iff (Fin.append x y)).mpr hnot,
        (tupleGramVol_eq_zero_iff y).mpr hy, mul_zero, zero_mul]
  · have hnot : ¬ LinearIndependent ℝ (Fin.append x y) := fun h ↦
      hx (by simpa [Function.comp_def, Fin.append_left] using
        h.comp (Fin.castAdd b) (Fin.castAdd_injective a b))
    rw [(tupleGramVol_eq_zero_iff (Fin.append x y)).mpr hnot,
      (tupleGramVol_eq_zero_iff x).mpr hx, zero_mul, zero_mul]

/-- Reindexed `Sum.elim` form of block subspace factorization for `tupleGramVol`. -/
theorem tupleGramVol_sumElim_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a b m : ℕ} (hab : a + b ≤ Module.finrank ℝ E)
    (σ : Fin m ≃ Fin a ⊕ Fin b) (x : Fin a → E) (y : Fin b → E) :
    tupleGramVol (Sum.elim x y ∘ σ) =
      tupleGramVol x * tupleGramVol y *
        subspaceDet (Submodule.span ℝ (Set.range x)) (Submodule.span ℝ (Set.range y)) := by
  have heq : Sum.elim x y ∘ σ = Fin.append x y ∘ (σ.trans finSumFinEquiv) := by
    funext k; rcases h : σ k with i | j <;> simp [Function.comp_apply, h]
  rw [heq, tupleGramVol_reindex, tupleGramVol_append hab]

end BlockTupleGram

/-! ### 2. Sphere-Product Expansion and Intersection Constant `bpInterConst` -/

section Constants

/-- Expansion of `bpSphereConst n m` ($m \le n$) as a ratio of cumulative sphere-area products
$\Omega_k = \prod_{j=0}^{k-1} \omega_{j+1}$. -/
theorem bpSphereConst_eq_prod_sphereArea_div {n m : ℕ} (hm : m ≤ n) :
    bpSphereConst n m =
      (∏ j ∈ Finset.range n, sphereArea (j + 1)) /
        ((∏ j ∈ Finset.range m, sphereArea (j + 1)) *
          (∏ j ∈ Finset.range (n - m), sphereArea (j + 1))) := by
  have hpos : ∀ k : ℕ, 0 < ∏ j ∈ Finset.range k, sphereArea (j + 1) := fun k ↦
    Finset.prod_pos fun j _ ↦ sphereArea_pos (Nat.succ_pos j)
  have hsplit : ∏ j ∈ Finset.range n, sphereArea (j + 1) =
      (∏ j ∈ Finset.range (n - m), sphereArea (j + 1)) *
        (∏ j ∈ Finset.range m, sphereArea (n - m + j + 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    exact Finset.prod_range_add (fun j ↦ sphereArea (j + 1)) (n - m) m
  rw [bpSphereConst_def, Finset.prod_div_distrib, hsplit]
  field_simp [(hpos (n - m)).ne']

/-- The linear intersection Blaschke–Petkantschin sphere-product constant
$\bar{b}(n, q, \gamma) :=
b_{n, n - \gamma}\,\frac{b_{n - \gamma, n - q}\,b_{n - \gamma, q - \gamma}}
{b_{n, n - q}\,b_{n, q - \gamma}}$. -/
def bpInterConst (n q γ : ℕ) : ℝ :=
  bpSphereConst n (n - γ) *
    ((bpSphereConst (n - γ) (n - q) * bpSphereConst (n - γ) (q - γ)) /
      (bpSphereConst n (n - q) * bpSphereConst n (q - γ)))

/-- Definitional unfolding of `EuclideanSpace.bpInterConst`. -/
theorem bpInterConst_def (n q γ : ℕ) :
    bpInterConst n q γ =
      bpSphereConst n (n - γ) *
        ((bpSphereConst (n - γ) (n - q) * bpSphereConst (n - γ) (q - γ)) /
          (bpSphereConst n (n - q) * bpSphereConst n (q - γ))) := by rfl

/-- `bpInterConst n q γ` is strictly positive for all `n, q, γ : ℕ`. -/
theorem bpInterConst_pos (n q γ : ℕ) : 0 < bpInterConst n q γ :=
  mul_pos (bpSphereConst_pos _ _)
    (div_pos (mul_pos (bpSphereConst_pos _ _) (bpSphereConst_pos _ _))
      (mul_pos (bpSphereConst_pos _ _) (bpSphereConst_pos _ _)))

/-- `bpInterConst n q γ` is nonnegative for all `n, q, γ : ℕ`. -/
theorem bpInterConst_nonneg (n q γ : ℕ) : 0 ≤ bpInterConst n q γ :=
  (bpInterConst_pos n q γ).le

/-- `bpInterConst n q γ` is nonzero for all `n, q, γ : ℕ`. -/
theorem bpInterConst_ne_zero (n q γ : ℕ) : bpInterConst n q γ ≠ 0 :=
  (bpInterConst_pos n q γ).ne'

/-- Cumulative sphere-area product expansion of `bpInterConst n q γ` for $\gamma \le q \le n$. -/
theorem bpInterConst_eq_prod_sphereArea_div {n q γ : ℕ} (hγq : γ ≤ q) (hqn : q ≤ n) :
    bpInterConst n q γ =
      ((∏ j ∈ Finset.range (n - γ), sphereArea (j + 1)) *
          (∏ j ∈ Finset.range q, sphereArea (j + 1)) *
          (∏ j ∈ Finset.range (n - q + γ), sphereArea (j + 1))) /
        ((∏ j ∈ Finset.range n, sphereArea (j + 1)) *
          (∏ j ∈ Finset.range γ, sphereArea (j + 1)) *
          (∏ j ∈ Finset.range (n - q), sphereArea (j + 1)) *
          (∏ j ∈ Finset.range (q - γ), sphereArea (j + 1))) := by
  let Ω : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, sphereArea (j + 1)
  have hΩ : ∀ k : ℕ, Ω k ≠ 0 := fun k ↦
    (Finset.prod_pos fun j _ ↦ sphereArea_pos (Nat.succ_pos j)).ne'
  rw [bpInterConst_def, bpSphereConst_eq_prod_sphereArea_div (Nat.sub_le n γ),
    bpSphereConst_eq_prod_sphereArea_div (Nat.sub_le_sub_left hγq n),
    bpSphereConst_eq_prod_sphereArea_div (Nat.sub_le_sub_right hqn γ),
    bpSphereConst_eq_prod_sphereArea_div (Nat.sub_le n q),
    bpSphereConst_eq_prod_sphereArea_div ((Nat.sub_le q γ).trans hqn),
    show n - (n - γ) = γ by omega, show n - γ - (n - q) = q - γ by omega,
    show n - γ - (q - γ) = n - q by omega, show n - (n - q) = q by omega,
    show n - (q - γ) = n - q + γ by omega]
  change Ω n / (Ω (n - γ) * Ω γ) *
      (Ω (n - γ) / (Ω (n - q) * Ω (q - γ)) * (Ω (n - γ) / (Ω (q - γ) * Ω (n - q))) /
        (Ω n / (Ω (n - q) * Ω q) * (Ω n / (Ω (q - γ) * Ω (n - q + γ))))) =
      Ω (n - γ) * Ω q * Ω (n - q + γ) / (Ω n * Ω γ * Ω (n - q) * Ω (q - γ))
  have h1 := hΩ n; have h2 := hΩ (n - γ); have h3 := hΩ γ
  have h4 := hΩ (n - q); have h5 := hΩ (q - γ); have h6 := hΩ q; have h7 := hΩ (n - q + γ)
  field_simp

end Constants

/-! ### 3. Linear Span Blaschke–Petkantschin Formula (Schneider–Weil Theorem 7.2.1) -/

section LinearSpanBP

private def tupleGaussianWeight {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (x : Fin m → E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(∑ i : Fin m, ‖x i‖ ^ 2) / 2))

@[fun_prop] private lemma measurable_tupleGaussianWeight {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} : Measurable (tupleGaussianWeight : (Fin m → E) → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (continuous_norm.measurable.comp (continuous_apply i).measurable).pow_const 2).neg).div_const
      2))

private lemma tupleGaussianWeight_coe_submodule {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (K : Submodule ℝ E) (y : Fin m → K) :
    tupleGaussianWeight (fun i ↦ (y i : E)) = tupleGaussianWeight y := by
  simp only [tupleGaussianWeight, Submodule.norm_coe]

private lemma tupleGaussianWeight_append {E : Type*} [NormedAddCommGroup E]
    {a b : ℕ} (x : Fin a → E) (y : Fin b → E) :
    tupleGaussianWeight (Fin.append x y) = tupleGaussianWeight x * tupleGaussianWeight y := by
  have hsum : ∑ p : Fin (a + b), ‖Fin.append x y p‖ ^ 2 =
      (∑ i : Fin a, ‖x i‖ ^ 2) + ∑ j : Fin b, ‖y j‖ ^ 2 := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp
  simp only [tupleGaussianWeight, hsum, neg_add, add_div, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_pos _).le

private lemma measurePreserving_pi_linearIsometryEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
    [BorelSpace E₂] (m : ℕ) (e : E₁ ≃ₗᵢ[ℝ] E₂) :
    MeasurePreserving (fun y : Fin m → E₁ ↦ fun i ↦ e (y i)) volume volume := by
  simpa [volume_pi] using volume_preserving_pi (fun _ : Fin m ↦ e.measurePreserving)

private lemma measurePreserving_finAppend {V : Type*} [MeasurableSpace V] (a b : ℕ)
    (μ : Measure V) [SigmaFinite μ] :
    MeasurePreserving (fun p : (Fin a → V) × (Fin b → V) ↦ Fin.append p.1 p.2)
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) (Measure.pi fun _ ↦ μ) := by
  let φ₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) ↦ V) finSumFinEquiv
  let φ₂ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ V)).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (a + b) ↦ μ) finSumFinEquiv
  have h2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin a ⊕ Fin b ↦ μ)
  have happ : φ₁ ∘ φ₂ = fun p : (Fin a → V) × (Fin b → V) ↦ Fin.append p.1 p.2 := by
    funext p q; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q
    change φ₁ (φ₂ p) (finSumFinEquiv s) = _; dsimp only [φ₁]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases s with i | j <;> simp [φ₂, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  exact happ ▸ h1.comp h2

private lemma measurePreserving_finAppend_volume (V : Type*) [MeasureSpace V]
    [SigmaFinite (volume : Measure V)] (a b : ℕ) :
    MeasurePreserving (fun p : (Fin a → V) × (Fin b → V) ↦ Fin.append p.1 p.2)
      volume volume := by
  rw [Measure.volume_eq_prod]
  simpa [volume_pi] using measurePreserving_finAppend a b (volume : Measure V)

private noncomputable def gaussianGramMoment (k e : ℕ) : ℝ≥0∞ :=
  ∫⁻ y : Fin k → EuclideanSpace ℝ (Fin k),
    ENNReal.ofReal (tupleGramVol y ^ e) * tupleGaussianWeight y ∂volume

private lemma lintegral_gaussianGramMoment_subspace {n k : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hK : Module.finrank ℝ K = k) (e : ℕ) :
    ∫⁻ y : Fin k → K, ENNReal.ofReal (tupleGramVol y ^ e) * tupleGaussianWeight y ∂volume =
      gaussianGramMoment k e := by
  let φ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] K :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hK)).repr.symm
  have hmp := measurePreserving_pi_linearIsometryEquiv k φ
  have hm : Measurable fun y : Fin k → K ↦
      ENNReal.ofReal (tupleGramVol y ^ e) * tupleGaussianWeight y := by fun_prop
  rw [← hmp.map_eq, lintegral_map hm hmp.measurable, gaussianGramMoment]
  refine lintegral_congr fun y ↦ ?_
  change ENNReal.ofReal (tupleGramVol (φ.toLinearIsometry ∘ y) ^ e) * _ = _
  rw [tupleGramVol_comp_linearIsometry φ.toLinearIsometry y]
  simp [tupleGaussianWeight, φ.norm_map]

private lemma gaussianGramMoment_pos {k e : ℕ} : 0 < gaussianGramMoment k e := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · have heq : gaussianGramMoment 0 e =
        ∫⁻ _ : Fin 0 → EuclideanSpace ℝ (Fin 0), ENNReal.ofReal 1 ∂volume :=
      lintegral_congr fun y ↦ by simp [tupleGaussianWeight]
    rw [heq, lintegral_const, volume_pi, Measure.pi_of_empty, measure_univ]; simp
  let G : (Fin k → EuclideanSpace ℝ (Fin k)) → ℝ := fun z ↦
    tupleGramVol z ^ e * Real.exp (-(∑ i : Fin k, ‖z i‖ ^ 2) / 2)
  have hc_sum : Continuous fun z : Fin k → EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k, ‖z i‖ ^ 2 := by
    have h : ∀ s : Finset (Fin k),
        Continuous fun z : Fin k → EuclideanSpace ℝ (Fin k) ↦ ∑ i ∈ s, ‖z i‖ ^ 2 := fun s ↦ by
      classical
      exact Finset.induction_on s (by simpa using continuous_const) fun i s hi ih ↦ by
        simp_rw [Finset.sum_insert hi]
        exact ((continuous_norm.comp (continuous_apply i)).pow 2).add ih
    exact h Finset.univ
  have hc : Continuous G :=
    (continuous_tupleGramVol.pow e).mul (Real.continuous_exp.comp ((hc_sum.neg).div_const 2))
  have hm : Measurable fun y : Fin k → EuclideanSpace ℝ (Fin k) ↦
      ENNReal.ofReal (tupleGramVol y ^ e) * tupleGaussianWeight y := by fun_prop
  rw [gaussianGramMoment, lintegral_pos_iff_support hm]
  have hsupp_ae : ∀ᵐ y : Fin k → EuclideanSpace ℝ (Fin k) ∂volume, 0 < G y := by
    filter_upwards [ae_linearIndependent_volume (n := k) (m := k) le_rfl] with y hy
    exact mul_pos (pow_pos ((tupleGramVol_pos_iff_linearIndependent y).mpr hy) e) (Real.exp_pos _)
  have hnebot : (ae (volume : Measure (Fin k → EuclideanSpace ℝ (Fin k)))).NeBot :=
    ae_neBot.mpr (Measure.measure_univ_pos.mp (isOpen_univ.measure_pos volume Set.univ_nonempty))
  obtain ⟨y₀, hy₀⟩ := let _ := hnebot; hsupp_ae.exists
  have hsub : (Function.support fun z ↦
      ENNReal.ofReal (tupleGramVol z ^ e) * tupleGaussianWeight z) = {z | 0 < G z} := by
    ext z; simp only [Function.mem_support, ne_eq, mul_eq_zero, ENNReal.ofReal_eq_zero, not_or,
      not_le, Set.mem_ofPred_eq, tupleGaussianWeight, G]
    exact ⟨fun ⟨h1, h2⟩ ↦ mul_pos h1 h2,
      fun h ↦ ⟨pos_of_mul_pos_left h (Real.exp_pos _).le, Real.exp_pos _⟩⟩
  change 0 < volume (Function.support fun z ↦
    ENNReal.ofReal (tupleGramVol z ^ e) * tupleGaussianWeight z)
  rw [hsub]; exact (isOpen_lt continuous_const hc).measure_pos volume ⟨y₀, hy₀⟩

private lemma tupleGramVol_le_prod_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (x : Fin m → E) : tupleGramVol x ≤ ∏ i : Fin m, ‖x i‖ := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsnoc : x = Fin.snoc (fun i : Fin k ↦ x i.castSucc) (x (Fin.last k)) := by
      funext j; refine Fin.lastCases ?_ ?_ j <;> simp
    conv_lhs => rw [hsnoc, tupleGramVol_snoc]
    have hproj := Submodule.norm_starProjection_apply_le
      (Submodule.span ℝ (Set.range fun i : Fin k ↦ x i.castSucc))ᗮ (x (Fin.last k))
    exact (mul_le_mul (ih _) hproj (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (Fin.prod_univ_castSucc (fun i ↦ ‖x i‖)).symm

private lemma lintegral_fin_prod {V : Type*} [MeasureSpace V] (μ : Measure V) [SigmaFinite μ]
    {g : V → ℝ≥0∞} (hg : Measurable g) (m : ℕ) :
    ∫⁻ f : Fin m → V, (∏ p : Fin m, g (f p)) ∂(Measure.pi fun _ ↦ μ) =
      (∫⁻ t : V, g t ∂μ) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, Measure.pi_of_empty]
    have h1 : (fun _ : Fin 0 → V ↦ (1 : ℝ≥0∞)) = fun f ↦ ∏ p : Fin 0, g (f p) :=
      funext fun _ ↦ by simp
    rw [← h1, lintegral_const, measure_univ, mul_one]
  | succ k ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
    have hm : Measurable fun p : V × (Fin k → V) ↦ g p.1 * ∏ j : Fin k, g (p.2 j) :=
      (hg.comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ ↦ hg.comp ((measurable_pi_apply j).comp measurable_snd))
    have hsplit : ∀ f : Fin (k + 1) → V,
        (∏ p : Fin (k + 1), g (f p)) = g (f 0) * ∏ j : Fin k, g (f j.succ) := fun f ↦
      Fin.prod_univ_succ (fun p ↦ g (f p))
    simp_rw [hsplit]
    change (∫⁻ f : Fin (k + 1) → V,
        (fun p : V × (Fin k → V) ↦ g p.1 * ∏ j : Fin k, g (p.2 j))
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ V) 0 f) ∂Measure.pi fun _ ↦ μ) = _
    rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
    change (∫⁻ p : V × (Fin k → V), g p.1 * ∏ j : Fin k, g (p.2 j)
        ∂(μ.prod (Measure.pi fun _ ↦ μ))) = _
    rw [lintegral_prod_mul (f := g) (g := fun v : Fin k → V ↦ ∏ j : Fin k, g (v j))
        hg.aemeasurable
        (Finset.measurable_prod _ fun j _ ↦ hg.comp (measurable_pi_apply j)).aemeasurable,
      ih, pow_succ']

private lemma gaussianGramMoment_lt_top {k e : ℕ} : gaussianGramMoment k e < ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have heq : gaussianGramMoment 0 e =
        ∫⁻ _ : Fin 0 → EuclideanSpace ℝ (Fin 0), ENNReal.ofReal 1 ∂volume :=
      lintegral_congr fun y ↦ by simp [tupleGaussianWeight]
    rw [heq, lintegral_const, volume_pi, Measure.pi_of_empty, measure_univ]; simp
  have hint1 : Integrable (fun t : ℝ ↦ |t| ^ (e * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (e * k)] : (-1 : ℝ) < (e * k : ℕ))).norm
    refine h1.mono' (((continuous_abs.pow (e * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) _) (Real.exp_pos _).le),
      Real.rpow_natCast, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow,
      Real.norm_eq_abs]
  have hint_prod : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (e * k) * Real.exp (-(t ^ 2) / 2)) := by
    have hg := ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).add
      hint1).const_mul (2 ^ (e * k) : ℝ)
    refine hg.mono' (((continuous_const.add continuous_abs).pow (e * k)).mul
        (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_pos _).le)]
    have h1 : (1 + |t|) ^ (e * k) ≤ (2 * max 1 |t|) ^ (e * k) :=
      pow_le_pow_left₀ (by positivity) (by linarith [le_max_left 1 |t|, le_max_right 1 |t|]) _
    have h2 : (max 1 |t|) ^ (e * k) ≤ 1 + |t| ^ (e * k) := by
      rcases le_total 1 |t| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg t) (e * k)]
    rw [show -(t ^ 2) / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]
    calc (1 + |t|) ^ (e * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
        ≤ (2 * max 1 |t|) ^ (e * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 2 ^ (e * k) * ((max 1 |t|) ^ (e * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ (e * k) * ((1 + |t| ^ (e * k)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
            (by positivity)
      _ = 2 ^ (e * k) * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) +
            |t| ^ (e * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ring
  let g1 : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal ((1 + |t|) ^ (e * k) * Real.exp (-(t ^ 2) / 2))
  have hg1_meas : Measurable g1 := ENNReal.measurable_ofReal.comp
    (((continuous_const.add continuous_abs).pow (e * k)).mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2))).measurable
  have hg1_lt : ∫⁻ t : ℝ, g1 t ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
      (Filter.Eventually.of_forall fun t ↦ mul_nonneg (pow_nonneg (by positivity) _)
        (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  let hrow : (Fin k → ℝ) → ℝ≥0∞ := fun r ↦ ∏ j : Fin k, g1 (r j)
  have hhrow_meas : Measurable hrow :=
    Finset.measurable_prod _ fun j _ ↦ hg1_meas.comp (measurable_pi_apply j)
  have hnorm_le : ∀ y : Fin k → EuclideanSpace ℝ (Fin k),
      ENNReal.ofReal (tupleGramVol y ^ e) * tupleGaussianWeight y ≤
        ∏ i : Fin k, hrow ((y i).ofLp) := fun y ↦ by
    have hvol : tupleGramVol y ≤ ∏ i : Fin k, ∏ j : Fin k, (1 + |(y i).ofLp j|) := by
      refine (tupleGramVol_le_prod_norm y).trans (Finset.prod_le_prod₀
        (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_)
      have hsq : ‖y i‖ ^ 2 ≤ (∑ j : Fin k, |(y i).ofLp j|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using
          Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j ↦ |(y i).ofLp j|)
            fun j _ ↦ abs_nonneg _
      have hsum_le : ‖y i‖ ≤ ∑ j : Fin k, |(y i).ofLp j| :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq
      have hle_prod : 1 + ∑ j : Fin k, |(y i).ofLp j| ≤ ∏ j : Fin k, (1 + |(y i).ofLp j|) := by
        clear hsq hsum_le
        induction Finset.univ (α := Fin k) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.prod_insert hj]
          have h1 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 1 + |(y i).ofLp j|)
          nlinarith [abs_nonneg ((y i).ofLp j),
            Finset.sum_nonneg fun r (_ : r ∈ s) ↦ abs_nonneg ((y i).ofLp r)]
      linarith
    have hvol_ek : tupleGramVol y ^ e ≤
        ∏ i : Fin k, ∏ j : Fin k, (1 + |(y i).ofLp j|) ^ (e * k) := by
      calc tupleGramVol y ^ e
          ≤ (∏ i : Fin k, ∏ j : Fin k, (1 + |(y i).ofLp j|)) ^ e :=
            pow_le_pow_left₀ (tupleGramVol_nonneg y) hvol e
        _ = ∏ i : Fin k, ∏ j : Fin k, (1 + |(y i).ofLp j|) ^ e := by
            simp only [Finset.prod_pow]
        _ ≤ ∏ i : Fin k, ∏ j : Fin k, (1 + |(y i).ofLp j|) ^ (e * k) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
              fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
            have hge : 1 ≤ 1 + |(y i).ofLp j| := by linarith [abs_nonneg ((y i).ofLp j)]
            rw [pow_mul]; exact le_self_pow₀ (one_le_pow₀ hge) hk.ne'
    have hexp : Real.exp (-(∑ i : Fin k, ‖y i‖ ^ 2) / 2) =
        ∏ i : Fin k, ∏ j : Fin k, Real.exp (-((y i).ofLp j ^ 2) / 2) := by
      have hsq : -(∑ i : Fin k, ‖y i‖ ^ 2) / 2 =
          ∑ i : Fin k, ∑ j : Fin k, -((y i).ofLp j ^ 2) / 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_div,
          Finset.sum_neg_distrib]
      rw [hsq, Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ Real.exp_sum _ _
    rw [tupleGaussianWeight, ← ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg y) e)]
    have hrow_eq : ∀ i : Fin k, hrow (y i).ofLp = ENNReal.ofReal (∏ j : Fin k,
        (1 + |(y i).ofLp j|) ^ (e * k) * Real.exp (-((y i).ofLp j ^ 2) / 2)) := fun i ↦ by
      simp_rw [hrow, g1]
      exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        mul_nonneg (by positivity) (Real.exp_pos _).le).symm
    simp_rw [hrow_eq]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [Finset.prod_mul_distrib, ← hexp]
    exact mul_le_mul_of_nonneg_right hvol_ek (Real.exp_pos _).le
  have h1 : MeasurePreserving (fun y : Fin k → EuclideanSpace ℝ (Fin k) ↦ fun i ↦ (y i).ofLp)
      volume (Measure.pi fun _ ↦ (volume : Measure (Fin k → ℝ))) := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ fun _ ↦ PiLp.volume_preserving_ofLp (Fin k)
  have hm_prod : Measurable fun r : Fin k → Fin k → ℝ ↦ ∏ i : Fin k, hrow (r i) :=
    Finset.measurable_prod _ fun i _ ↦ hhrow_meas.comp (measurable_pi_apply i)
  calc gaussianGramMoment k e
      ≤ ∫⁻ y : Fin k → EuclideanSpace ℝ (Fin k), (∏ i : Fin k, hrow (y i).ofLp) ∂volume :=
        lintegral_mono hnorm_le
    _ = ∫⁻ r : Fin k → Fin k → ℝ, (∏ i : Fin k, hrow (r i))
          ∂(Measure.pi fun _ ↦ (volume : Measure (Fin k → ℝ))) := by
        rw [← h1.map_eq, lintegral_map hm_prod h1.measurable]
    _ = (∫⁻ x : Fin k → ℝ, hrow x ∂(Measure.pi fun _ ↦ volume)) ^ k :=
        lintegral_fin_prod (volume : Measure (Fin k → ℝ)) hhrow_meas k
    _ = ((∫⁻ t : ℝ, g1 t ∂volume) ^ k) ^ k := by
        rw [lintegral_fin_prod (volume : Measure ℝ) hg1_meas k]
    _ < ⊤ := ENNReal.pow_lt_top (ENNReal.pow_lt_top hg1_lt)

private noncomputable def tupleSpanGrassmannian (n k : ℕ) (hk : k ≤ n)
    (x : Fin k → EuclideanSpace ℝ (Fin n)) : Grassmannian n k := by
  classical
  exact if h : LinearIndependent ℝ x then
    ⟨Submodule.span ℝ (Set.range x), by simpa using finrank_span_eq_card h⟩
  else Grassmannian.stdCoord n k hk

private lemma tupleSpanGrassmannian_of_linearIndependent {n k : ℕ} (hk : k ≤ n)
    {x : Fin k → EuclideanSpace ℝ (Fin n)} (hx : LinearIndependent ℝ x) :
    (tupleSpanGrassmannian n k hk x).toSubmodule = Submodule.span ℝ (Set.range x) := by
  classical
  simp only [tupleSpanGrassmannian, dite_eq_left hx]

private lemma ae_tupleSpanGrassmannian_sub {n m : ℕ} (hm : m ≤ n) (H : Grassmannian n m) :
    ∀ᵐ w : Fin m → H.toSubmodule ∂volume, tupleSpanGrassmannian n m hm (fun i ↦ (w i).val) = H := by
  filter_upwards [ae_linearIndependent_volume_of_le_finrank (E := H.toSubmodule)
    H.finrank_eq.ge] with w hw
  have hw_emb : LinearIndependent ℝ (fun i : Fin m ↦ (w i).val) :=
    hw.map' H.toSubmodule.subtype (Submodule.ker_subtype _)
  apply Grassmannian.ext; rw [tupleSpanGrassmannian_of_linearIndependent hm hw_emb]
  have htop : Submodule.span ℝ (Set.range w) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hw, Fintype.card_fin, H.finrank_eq]
  have hmap := congrArg (Submodule.map H.toSubmodule.subtype) htop
  rw [Submodule.map_span,
    show H.toSubmodule.subtype '' Set.range w = Set.range fun i ↦ (w i).val by ext v; simp,
    Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap

private lemma measurable_tupleSpanGrassmannian (n k : ℕ) (hk : k ≤ n) :
    Measurable (tupleSpanGrassmannian n k hk) := by
  classical
  let toMat : (Fin k → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin k) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ (x j).ofLp i
  have hm_mat : Measurable toMat := by
    rw [Matrix.measurable_iff]; intro i j
    exact ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
      (measurable_pi_apply j)).eval
  have heq : tupleSpanGrassmannian n k hk =
      fun x ↦ (Grassmannian.measurableEquivProjectionGrassmannian n k).symm
        (rangeProjOrStd n k hk (toMat x)) := funext fun x ↦ by
    have hrange : LinearMap.range
        ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ (toMat x).mulVecLin) =
        Submodule.span ℝ (Set.range x) := by
      ext v; simp only [LinearMap.mem_range, LinearMap.comp_apply, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨c, rfl⟩
        have hv : ((EuclideanSpace.equiv (Fin n) ℝ).symm (toMat x *ᵥ c) :
            EuclideanSpace ℝ (Fin n)) = ∑ j : Fin k, c j • x j := by
          ext i; simp [toMat, Matrix.mulVec, dotProduct, mul_comm]
        change ((EuclideanSpace.equiv (Fin n) ℝ).symm (toMat x *ᵥ c) :
          EuclideanSpace ℝ (Fin n)) ∈ Submodule.span ℝ (Set.range x)
        rw [hv]; exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩
      · intro hv; rw [Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨c, rfl⟩; refine ⟨c, ?_⟩; ext i
        simp [toMat, Matrix.mulVec, dotProduct, mul_comm]
    have hli : LinearIndependent ℝ x ↔
        Module.finrank ℝ (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
          (toMat x).mulVecLin)) = k := by
      rw [hrange]
      exact ⟨fun hx ↦ by simpa using finrank_span_eq_card hx,
        fun hdim ↦ linearIndependent_iff_card_eq_finrank_span.mpr
          (by simpa [Set.finrank] using hdim.symm)⟩
    apply Grassmannian.ext
    by_cases hx : LinearIndependent ℝ x
    · simp only [tupleSpanGrassmannian, dite_eq_left hx]
      change Submodule.span ℝ (Set.range x) =
        LinearMap.range (rangeProjOrStd n k hk (toMat x)).val.toLinearMap
      rw [coe_rangeProjOrStd_of_finrank_eq hk (hli.mp hx), Submodule.range_starProjection, hrange]
    · have hrank : Module.finrank ℝ (LinearMap.range
          ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ (toMat x).mulVecLin)) ≠ k :=
        fun h ↦ hx (hli.mpr h)
      simp only [tupleSpanGrassmannian, dite_eq_right hx, rangeProjOrStd_of_finrank_ne hk hrank]
      change (Grassmannian.stdCoord n k hk).toSubmodule =
        LinearMap.range (stdCoordProj n k hk).val.toLinearMap
      rw [range_stdCoordProj]; rfl
  rw [heq]
  exact (Grassmannian.measurableEquivProjectionGrassmannian n k).symm.measurable.comp
    ((measurable_rangeProjOrStd n k hk).comp hm_mat)

private abbrev spanL (n a b : ℕ) (hab : a + b ≤ n) :=
  tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)

private abbrev spanR (n a b : ℕ) (hab : a + b ≤ n) :=
  tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)

private lemma measurable_spanL (n a b : ℕ) (hab : a + b ≤ n) : Measurable (spanL n a b hab) :=
  measurable_tupleSpanGrassmannian n a _

private lemma measurable_spanR (n a b : ℕ) (hab : a + b ≤ n) : Measurable (spanR n a b hab) :=
  measurable_tupleSpanGrassmannian n b _

private lemma lintegral_gaussian_slice_cancel {n m : ℕ} (hm : m ≤ n) (H : Grassmannian n m)
    (e_exp : ℕ) (c_const : ℝ≥0∞) (Φ : Grassmannian n m → ℝ≥0∞)
    (f : (Fin m → H.toSubmodule) → ℝ≥0∞)
    (hf : f =ᵐ[volume] fun w ↦ c_const * Φ (tupleSpanGrassmannian n m hm (fun i ↦ (w i).val)) *
      (ENNReal.ofReal (tupleGramVol w ^ e_exp) * tupleGaussianWeight w)) :
    ∫⁻ w : Fin m → H.toSubmodule, f w ∂volume =
      c_const * gaussianGramMoment m e_exp * Φ H := by
  have hae : f =ᵐ[volume] fun w ↦ (c_const * Φ H) *
      (ENNReal.ofReal (tupleGramVol w ^ e_exp) * tupleGaussianWeight w) := by
    filter_upwards [hf, ae_tupleSpanGrassmannian_sub hm H] with w hfw hw; rw [hfw, hw]
  have hm_w : Measurable fun w : Fin m → H.toSubmodule ↦
      ENNReal.ofReal (tupleGramVol w ^ e_exp) * tupleGaussianWeight w := by fun_prop
  rw [lintegral_congr_ae hae, lintegral_const_mul _ hm_w,
    lintegral_gaussianGramMoment_subspace H.toSubmodule H.finrank_eq e_exp]
  ring

private lemma lintegral_subspace_bp_containedIn {n d m : ℕ} (hd1 : 1 ≤ d) (hm1 : 1 ≤ m)
    (hmd : m ≤ d) (hdn : d ≤ n) (K : Grassmannian n d) (hKd : Module.finrank ℝ K.toSubmodule = d)
    {g : (Fin m → K.toSubmodule) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : Fin m → K.toSubmodule, g z ∂volume =
      ENNReal.ofReal (bpSphereConst d m) *
        ∫⁻ H : Grassmannian.ContainedIn K.toSubmodule m,
          (∫⁻ w : Fin m → H.val.toSubmodule,
            g (fun i ↦ ⟨(w i).val, H.property (w i).property⟩) * ENNReal.ofReal (tupleGramVol w ^
                (d - m))
            ∂volume)
          ∂Grassmannian.containedInProbMeasure K.toSubmodule m (hmd.trans_eq hKd.symm) := by
  let φ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] K.toSubmodule :=
    ((stdOrthonormalBasis ℝ K.toSubmodule).reindex (finCongr hKd)).repr.symm
  have hmp_m := measurePreserving_pi_linearIsometryEquiv m φ
  have hgm : Measurable fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ g (fun i ↦ φ (z i)) :=
    hg.comp hmp_m.measurable
  rw [← hmp_m.map_eq, lintegral_map hg hmp_m.measurable,
    lintegral_tuple_blaschke_petkantschin hd1 hm1 hmd hgm,
    Grassmannian.containedInProbMeasure_eq_map_embedContainedIn φ hmd (hmd.trans_eq hKd.symm)]
  have hslice : Measurable fun H : Grassmannian.ContainedIn K.toSubmodule m ↦
      ∫⁻ w : Fin m → H.val.toSubmodule,
        g (fun i ↦ ⟨(w i).val, H.property (w i).property⟩) * ENNReal.ofReal (tupleGramVol w ^
            (d - m))
        ∂volume := by
    let g_ext : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun x ↦
      g (fun i ↦ ⟨K.toSubmodule.starProjection (x i),
        Submodule.starProjection_apply_mem K.toSubmodule (x i)⟩) *
        ENNReal.ofReal (tupleGramVol x ^ (d - m))
    have hproj : Continuous fun x : Fin m → EuclideanSpace ℝ (Fin n) ↦
        (fun i : Fin m ↦ (⟨K.toSubmodule.starProjection (x i),
          Submodule.starProjection_apply_mem K.toSubmodule (x i)⟩ : K.toSubmodule)) :=
      continuous_pi fun i ↦
        (K.toSubmodule.starProjection.continuous.comp (continuous_apply i)).subtype_mk _
    have hm_ext : Measurable g_ext :=
      (hg.comp hproj.measurable).mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
    have hraw : Measurable fun H : Grassmannian.ContainedIn K.toSubmodule m ↦
        ∫⁻ y : Fin m → H.val.toSubmodule, g_ext (fun i ↦ (y i).val) ∂volume :=
      (measurable_lintegral_grassmannian_slice (hmd.trans hdn) hm_ext).comp measurable_subtypeVal
    have heq : (fun H : Grassmannian.ContainedIn K.toSubmodule m ↦
          ∫⁻ y : Fin m → H.val.toSubmodule, g_ext (fun i ↦ (y i).val) ∂volume) =
        fun H ↦ ∫⁻ w : Fin m → H.val.toSubmodule,
          g (fun i ↦ ⟨(w i).val, H.property (w i).property⟩) * ENNReal.ofReal (tupleGramVol w ^
              (d - m))
          ∂volume := funext fun H ↦ lintegral_congr fun w ↦ by
      have hw : (fun i : Fin m ↦ (⟨K.toSubmodule.starProjection (w i).val,
          Submodule.starProjection_apply_mem K.toSubmodule (w i).val⟩ : K.toSubmodule)) =
          fun i ↦ ⟨(w i).val, H.property (w i).property⟩ :=
        funext fun i ↦ Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (H.property
            (w i).property))
      simp only [g_ext, hw, tupleGramVol_coe_submodule]
    rwa [heq] at hraw
  rw [lintegral_map hslice (Grassmannian.embedContainedIn φ).continuous.measurable]
  congr 1; refine lintegral_congr fun W ↦ ?_
  let eW : W.toSubmodule ≃ₗᵢ[ℝ] (Grassmannian.embedContainedIn φ W).val.toSubmodule :=
    LinearIsometry.toLinearIsometryEquiv
      { toFun := fun w ↦ ⟨(φ w.val).val, by
          rw [Grassmannian.toSubmodule_embedContainedIn]; exact ⟨w.val, w.property, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp)
        norm_map' := fun w ↦ φ.norm_map w.val }
      (W.finrank_eq.trans (Grassmannian.embedContainedIn φ W).val.finrank_eq.symm)
  have hmpW := measurePreserving_pi_linearIsometryEquiv m eW
  have hmw : Measurable fun w : Fin m → (Grassmannian.embedContainedIn φ W).val.toSubmodule ↦
      g (fun i ↦ ⟨(w i).val, (Grassmannian.embedContainedIn φ W).property (w i).property⟩) *
        ENNReal.ofReal (tupleGramVol w ^ (d - m)) := by
    have hsub_c : Continuous fun z : Fin m → (Grassmannian.embedContainedIn φ W).val.toSubmodule ↦
        (fun i : Fin m ↦ (⟨(z i).val, (Grassmannian.embedContainedIn φ W).property (z i).property⟩ :
          K.toSubmodule)) :=
      continuous_pi fun i ↦ (continuous_subtypeVal.comp (continuous_apply i)).subtype_mk _
    exact (hg.comp hsub_c.measurable).mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal)
  rw [← hmpW.map_eq, lintegral_map hmw hmpW.measurable]
  refine lintegral_congr fun y ↦ ?_
  have heW : (fun i : Fin m ↦ (⟨(eW (y i)).val,
      (Grassmannian.embedContainedIn φ W).property (eW (y i)).property⟩ : K.toSubmodule)) =
      fun i ↦ φ (y i).val := funext fun _ ↦ Subtype.ext rfl
  have hvol : tupleGramVol (fun i ↦ eW (y i)) = tupleGramVol y := by
    change tupleGramVol (eW.toLinearIsometry ∘ y) = tupleGramVol y
    exact tupleGramVol_comp_linearIsometry eW.toLinearIsometry y
  change _ = g (fun i ↦ ⟨(eW (y i)).val, _⟩) *
    ENNReal.ofReal (tupleGramVol (fun i ↦ eW (y i)) ^ (d - m))
  rw [heW, hvol]

private lemma lintegral_containedIn_pair_eq_gaussian {n a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hab : a + b ≤ n) (e : ℕ) {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞} (hF : Measurable F)
    (K : Grassmannian n (a + b)) :
    ENNReal.ofReal (bpSphereConst (a + b) a * bpSphereConst (a + b) b) *
        gaussianGramMoment a (b + e) * gaussianGramMoment b (a + e) *
        (∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
            F (A.val, B.val) * ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ e)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule b
              ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule a
            ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)) =
      ∫⁻ x : Fin a → K.toSubmodule, ∫⁻ y : Fin b → K.toSubmodule,
        F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab) (fun i ↦ (x i).val),
           tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab) (fun j ↦ (y j).val)) *
          ENNReal.ofReal (tupleGramVol (Fin.append x y) ^ e) *
          (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume := by
  let ha_n := (Nat.le_add_right a b).trans hab
  let hb_n := (Nat.le_add_left b a).trans hab
  let e_a := tupleSpanGrassmannian n a ha_n
  let e_b := tupleSpanGrassmannian n b hb_n
  have he_a : Measurable e_a := measurable_tupleSpanGrassmannian n a ha_n
  have he_b : Measurable e_b := measurable_tupleSpanGrassmannian n b hb_n
  have hcoe_a : Measurable fun x : Fin a → K.toSubmodule ↦ fun i : Fin a ↦ (x i).val :=
    Measurable.of_eval fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)
  have hcoe_b : Measurable fun y : Fin b → K.toSubmodule ↦ fun j : Fin b ↦ (y j).val :=
    Measurable.of_eval fun j ↦ measurable_subtypeVal.comp (measurable_pi_apply j)
  have hRHS_factor : ∀ (x : Fin a → K.toSubmodule) (y : Fin b → K.toSubmodule),
      LinearIndependent ℝ x → LinearIndependent ℝ y →
      tupleGramVol (Fin.append x y) ^ e =
        tupleGramVol x ^ e * tupleGramVol y ^ e *
          subspaceDet (e_a (fun i ↦ (x i).val)).toSubmodule
            (e_b (fun j ↦ (y j).val)).toSubmodule ^ e := fun x y hx hy ↦ by
    have hx_emb : LinearIndependent ℝ (fun i : Fin a ↦ (x i).val) :=
      hx.map' K.toSubmodule.subtype (Submodule.ker_subtype _)
    have hy_emb : LinearIndependent ℝ (fun j : Fin b ↦ (y j).val) :=
      hy.map' K.toSubmodule.subtype (Submodule.ker_subtype _)
    have hcomap : ∀ {m : ℕ} (hm : m ≤ n) (z : Fin m → K.toSubmodule),
        LinearIndependent ℝ (fun i ↦ (z i).val) →
        Submodule.span ℝ (Set.range z) =
          (tupleSpanGrassmannian n m hm (fun i ↦ (z i).val)).toSubmodule.comap
            K.toSubmodule.subtype := fun {m} hm z hz_emb ↦ by
      rw [tupleSpanGrassmannian_of_linearIndependent hm hz_emb]
      have hmap : (Submodule.span ℝ (Set.range z)).map K.toSubmodule.subtype =
          Submodule.span ℝ (Set.range fun i ↦ (z i).val) := by
        rw [Submodule.map_span]; congr 1; ext v; simp
      ext w; rw [Submodule.mem_comap, Submodule.coe_subtype, ← hmap]
      exact ⟨fun hw ↦ Submodule.mem_map_of_mem hw, fun ⟨u, hu, heqw⟩ ↦ Subtype.ext heqw ▸ hu⟩
    have hAx : (e_a (fun i ↦ (x i).val)).toSubmodule ≤ K.toSubmodule := by
      rw [tupleSpanGrassmannian_of_linearIndependent ha_n hx_emb]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (x i).property)
    have hBy : (e_b (fun j ↦ (y j).val)).toSubmodule ≤ K.toSubmodule := by
      rw [tupleSpanGrassmannian_of_linearIndependent hb_n hy_emb]
      exact Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (y j).property)
    have hdim_sub : Module.finrank ℝ (e_a (fun i ↦ (x i).val)).toSubmodule +
        Module.finrank ℝ (e_b (fun j ↦ (y j).val)).toSubmodule ≤
        Module.finrank ℝ K.toSubmodule := by
      rw [(e_a _).finrank_eq, (e_b _).finrank_eq, K.finrank_eq]
    rw [tupleGramVol_append K.finrank_eq.ge, hcomap ha_n x hx_emb, hcomap hb_n y hy_emb,
      ← subspaceDet_of_le hAx hBy hdim_sub, mul_pow, mul_pow]
  let G_inner : (Fin a → K.toSubmodule) → (Fin b → K.toSubmodule) → ℝ≥0∞ := fun x y ↦
    F (e_a (fun i ↦ (x i).val), e_b (fun j ↦ (y j).val)) *
      ENNReal.ofReal (subspaceDet (e_a (fun i ↦ (x i).val)).toSubmodule
        (e_b (fun j ↦ (y j).val)).toSubmodule ^ e) *
      ENNReal.ofReal (tupleGramVol x ^ e * tupleGramVol y ^ e) *
      (tupleGaussianWeight x * tupleGaussianWeight y)
  have hRHS_congr : ∫⁻ x : Fin a → K.toSubmodule, ∫⁻ y : Fin b → K.toSubmodule,
        F (e_a (fun i ↦ (x i).val), e_b (fun j ↦ (y j).val)) *
          ENNReal.ofReal (tupleGramVol (Fin.append x y) ^ e) *
          (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume =
      ∫⁻ x : Fin a → K.toSubmodule, ∫⁻ y : Fin b → K.toSubmodule, G_inner x y ∂volume ∂volume := by
    refine lintegral_congr_ae
      ((ae_linearIndependent_volume_of_le_finrank (E := K.toSubmodule)
        (by rw [K.finrank_eq]; omega)).mono fun x hx ↦ lintegral_congr_ae
      ((ae_linearIndependent_volume_of_le_finrank (E := K.toSubmodule)
        (by rw [K.finrank_eq]; omega)).mono fun y hy ↦ ?_))
    dsimp only [G_inner]
    rw [hRHS_factor x y hx hy,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (tupleGramVol_nonneg x) _)
        (pow_nonneg (tupleGramVol_nonneg y) _))]
    ring
  rw [hRHS_congr]
  have hinner_eval : ∀ x : Fin a → K.toSubmodule,
      ∫⁻ y : Fin b → K.toSubmodule, G_inner x y ∂volume =
      ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
        (ENNReal.ofReal (tupleGramVol x ^ e) * tupleGaussianWeight x) *
        ∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
          F (e_a (fun i ↦ (x i).val), B.val) *
            ENNReal.ofReal (subspaceDet (e_a (fun i ↦ (x i).val)).toSubmodule B.val.toSubmodule ^ e)
          ∂Grassmannian.containedInProbMeasure K.toSubmodule b
            ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm) := fun x ↦ by
    let A := e_a (fun i ↦ (x i).val)
    let g_y : (Fin b → K.toSubmodule) → ℝ≥0∞ := fun y ↦ G_inner x y
    have hgy_meas : Measurable g_y := by
      have hm_y : Measurable fun y : Fin b → K.toSubmodule ↦ e_b (fun j ↦ (y j).val) :=
        he_b.comp hcoe_b
      have hdet_m : Measurable fun y : Fin b → K.toSubmodule ↦
          ENNReal.ofReal (subspaceDet A.toSubmodule (e_b (fun j ↦ (y j).val)).toSubmodule ^ e) :=
        (((measurable_subspaceDet_grassmannian n a b).comp
          (measurable_const.prodMk hm_y)).pow_const e).ennreal_ofReal
      have hvol_m : Measurable fun y : Fin b → K.toSubmodule ↦
          ENNReal.ofReal (tupleGramVol x ^ e * tupleGramVol y ^ e) :=
        (measurable_const.mul (measurable_tupleGramVol.pow_const e)).ennreal_ofReal
      exact (((hF.comp (measurable_const.prodMk hm_y)).mul hdet_m).mul hvol_m).mul
        (measurable_const.mul measurable_tupleGaussianWeight)
    rw [lintegral_subspace_bp_containedIn (by omega : 1 ≤ a + b) hb1 (Nat.le_add_left b a) hab K
      K.finrank_eq hgy_meas]
    have hcongr_B : ∀ B : Grassmannian.ContainedIn K.toSubmodule b,
        (∫⁻ w : Fin b → B.val.toSubmodule,
          g_y (fun j ↦ ⟨(w j).val, B.property (w j).property⟩) * ENNReal.ofReal (tupleGramVol w ^
              ((a + b) - b))
          ∂volume) =
        (ENNReal.ofReal (tupleGramVol x ^ e) * tupleGaussianWeight x) *
          gaussianGramMoment b (a + e) *
          (F (A, B.val) * ENNReal.ofReal (subspaceDet A.toSubmodule B.val.toSubmodule ^ e)) :=
      fun B ↦ by
      let Φ_B : Grassmannian n b → ℝ≥0∞ := fun H ↦
        F (A, H) * ENNReal.ofReal (subspaceDet A.toSubmodule H.toSubmodule ^ e)
      exact lintegral_gaussian_slice_cancel hb_n B.val (a + e)
        (ENNReal.ofReal (tupleGramVol x ^ e) * tupleGaussianWeight x) Φ_B _
        (Filter.Eventually.of_forall fun w ↦ by
          have hvol_eq : tupleGramVol (fun j : Fin b ↦
              (⟨(w j).val, B.property (w j).property⟩ : K.toSubmodule)) = tupleGramVol w := by
            rw [← tupleGramVol_coe_submodule K.toSubmodule,
              ← tupleGramVol_coe_submodule B.val.toSubmodule]
          have hwt_eq : tupleGaussianWeight (fun j : Fin b ↦
              (⟨(w j).val, B.property (w j).property⟩ : K.toSubmodule)) =
                  tupleGaussianWeight w := by
            simp [tupleGaussianWeight]
          have hpow_b : ENNReal.ofReal (tupleGramVol w ^ e) *
              ENNReal.ofReal (tupleGramVol w ^ ((a + b) - b)) =
              ENNReal.ofReal (tupleGramVol w ^ (a + e)) := by
            rw [← ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg w) _), ← pow_add,
              show e + ((a + b) - b) = a + e by omega]
          dsimp only [g_y, G_inner, A, Φ_B, e_b]
          rw [hvol_eq, hwt_eq, ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg x) _)]
          calc F (e_a fun i ↦ (x i).val, tupleSpanGrassmannian n b hb_n fun j ↦ (w j).val) *
                ENNReal.ofReal (subspaceDet (e_a fun i ↦ (x i).val).toSubmodule
                  (tupleSpanGrassmannian n b hb_n fun j ↦ (w j).val).toSubmodule ^ e) *
                (ENNReal.ofReal (tupleGramVol x ^ e) * ENNReal.ofReal (tupleGramVol w ^ e)) *
                (tupleGaussianWeight x * tupleGaussianWeight w) *
                ENNReal.ofReal (tupleGramVol w ^ ((a + b) - b))
              = (ENNReal.ofReal (tupleGramVol x ^ e) * tupleGaussianWeight x) *
                  (F (e_a fun i ↦ (x i).val, tupleSpanGrassmannian n b hb_n fun j ↦ (w j).val) *
                    ENNReal.ofReal (subspaceDet (e_a fun i ↦ (x i).val).toSubmodule
                      (tupleSpanGrassmannian n b hb_n fun j ↦ (w j).val).toSubmodule ^ e)) *
                  ((ENNReal.ofReal (tupleGramVol w ^ e) *
                    ENNReal.ofReal (tupleGramVol w ^ ((a + b) - b))) * tupleGaussianWeight w) := by
                ring
            _ = _ := by rw [hpow_b])
    simp_rw [hcongr_B]
    have hB_meas : Measurable fun B : Grassmannian.ContainedIn K.toSubmodule b ↦
        F (A, B.val) * ENNReal.ofReal (subspaceDet A.toSubmodule B.val.toSubmodule ^ e) :=
      (hF.comp (measurable_const.prodMk measurable_subtypeVal)).mul
        (((measurable_subspaceDet_grassmannian n a b).comp
          (measurable_const.prodMk measurable_subtypeVal)).pow_const _).ennreal_ofReal
    rw [lintegral_const_mul _ hB_meas]; ring
  simp_rw [hinner_eval]
  let hA_fn : Grassmannian n a → ℝ≥0∞ := fun A ↦
    ∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
      F (A, B.val) * ENNReal.ofReal (subspaceDet A.toSubmodule B.val.toSubmodule ^ e)
      ∂Grassmannian.containedInProbMeasure K.toSubmodule b
        ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm)
  have hhA_meas : Measurable hA_fn :=
    ((hF.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).mul
      (((measurable_subspaceDet_grassmannian n a b).comp
        (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).pow_const
          _).ennreal_ofReal).lintegral_prod_right'
  have hg_x : Measurable fun x : Fin a → K.toSubmodule ↦
      ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
        (ENNReal.ofReal (tupleGramVol x ^ e) * tupleGaussianWeight x) *
        hA_fn (e_a (fun i ↦ (x i).val)) :=
    ((measurable_const.mul ((measurable_tupleGramVol.pow_const _).ennreal_ofReal.mul
      measurable_tupleGaussianWeight))).mul (hhA_meas.comp (he_a.comp hcoe_a))
  rw [lintegral_subspace_bp_containedIn (by omega : 1 ≤ a + b) ha1 (Nat.le_add_right a b) hab K
    K.finrank_eq hg_x]
  have hcongr_A : ∀ A : Grassmannian.ContainedIn K.toSubmodule a,
      (∫⁻ w : Fin a → A.val.toSubmodule,
        ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
          (ENNReal.ofReal (tupleGramVol (fun i : Fin a ↦
            (⟨(w i).val, A.property (w i).property⟩ : K.toSubmodule)) ^ e) *
            tupleGaussianWeight (fun i : Fin a ↦ (⟨(w i).val, A.property
                (w i).property⟩ : K.toSubmodule))) *
          hA_fn (e_a (fun i ↦ (w i).val)) *
          ENNReal.ofReal (tupleGramVol w ^ ((a + b) - a)) ∂volume) =
      (ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
        gaussianGramMoment a (b + e)) * hA_fn A.val := fun A ↦
    lintegral_gaussian_slice_cancel ha_n A.val (b + e)
      (ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e)) hA_fn _
      (Filter.Eventually.of_forall fun w ↦ by
        have hvol_eq : tupleGramVol (fun i : Fin a ↦
            (⟨(w i).val, A.property (w i).property⟩ : K.toSubmodule)) = tupleGramVol w := by
          rw [← tupleGramVol_coe_submodule K.toSubmodule,
            ← tupleGramVol_coe_submodule A.val.toSubmodule]
        have hwt_eq : tupleGaussianWeight (fun i : Fin a ↦
            (⟨(w i).val, A.property (w i).property⟩ : K.toSubmodule)) = tupleGaussianWeight w := by
          simp [tupleGaussianWeight]
        have hpow_a : ENNReal.ofReal (tupleGramVol w ^ e) *
            ENNReal.ofReal (tupleGramVol w ^ ((a + b) - a)) =
            ENNReal.ofReal (tupleGramVol w ^ (b + e)) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg (tupleGramVol_nonneg w) _), ← pow_add,
            show e + ((a + b) - a) = b + e by omega]
        dsimp only [e_a]; rw [hvol_eq, hwt_eq]
        calc ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
              (ENNReal.ofReal (tupleGramVol w ^ e) * tupleGaussianWeight w) *
              hA_fn (tupleSpanGrassmannian n a ha_n fun i ↦ (w i).val) *
              ENNReal.ofReal (tupleGramVol w ^ ((a + b) - a))
            = (ENNReal.ofReal (bpSphereConst (a + b) b) * gaussianGramMoment b (a + e) *
                hA_fn (tupleSpanGrassmannian n a ha_n fun i ↦ (w i).val)) *
              ((ENNReal.ofReal (tupleGramVol w ^ e) *
                ENNReal.ofReal (tupleGramVol w ^ ((a + b) - a))) * tupleGaussianWeight w) := by ring
          _ = _ := by rw [hpow_a])
  simp_rw [hcongr_A]
  have hhA_sub : Measurable fun A : Grassmannian.ContainedIn K.toSubmodule a ↦ hA_fn A.val :=
    hhA_meas.comp measurable_subtypeVal
  rw [lintegral_const_mul _ hhA_sub]
  symm; rw [ENNReal.ofReal_mul (bpSphereConst_nonneg _ _)]; ring

private lemma lintegral_gaussian_pair_eq_probMeasure {n a b : ℕ} (hn : 1 ≤ n) (ha1 : 1 ≤ a)
    (hb1 : 1 ≤ b) (hab : a + b ≤ n) {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ x : Fin a → EuclideanSpace ℝ (Fin n),
        ∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
          F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab) x,
             tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab) y) *
            (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume) =
      ENNReal.ofReal (bpSphereConst n a * bpSphereConst n b) *
        gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b) *
        ∫⁻ A : Grassmannian n a, ∫⁻ B : Grassmannian n b, F (A, B)
          ∂Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab)
        ∂Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab) := by
  let ha_n : a ≤ n := (Nat.le_add_right a b).trans hab
  let hb_n : b ≤ n := (Nat.le_add_left b a).trans hab
  let e_a := spanL n a b hab; let e_b := spanR n a b hab
  have he_a := measurable_spanL n a b hab; have he_b := measurable_spanR n a b hab
  have hinner : ∀ x : Fin a → EuclideanSpace ℝ (Fin n),
      (∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
        F (e_a x, e_b y) * (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume) =
      ENNReal.ofReal (bpSphereConst n b) * tupleGaussianWeight x * gaussianGramMoment b (n - b) *
        ∫⁻ B : Grassmannian n b, F (e_a x, B) ∂Grassmannian.probMeasure n b hb_n := fun x ↦ by
    have hm_y : Measurable fun y : Fin b → EuclideanSpace ℝ (Fin n) ↦
        F (e_a x, e_b y) * (tupleGaussianWeight x * tupleGaussianWeight y) :=
      (hF.comp (measurable_const.prodMk he_b)).mul
        (measurable_const.mul measurable_tupleGaussianWeight)
    rw [lintegral_tuple_blaschke_petkantschin hn hb1 hb_n hm_y]
    have hB : ∀ B : Grassmannian n b,
        (∫⁻ w : Fin b → B.toSubmodule,
          F (e_a x, e_b (fun j ↦ (w j).val)) *
            (tupleGaussianWeight x * tupleGaussianWeight (fun j ↦ (w j).val)) *
            ENNReal.ofReal (tupleGramVol w ^ (n - b)) ∂volume) =
        (tupleGaussianWeight x * gaussianGramMoment b (n - b)) * F (e_a x, B) := fun B ↦
      lintegral_gaussian_slice_cancel hb_n B (n - b) (tupleGaussianWeight x)
        (fun H ↦ F (e_a x, H)) _ (Filter.Eventually.of_forall fun w ↦ by
          dsimp only [e_b]
          rw [tupleGaussianWeight_coe_submodule]; ring)
    simp_rw [hB]
    have hmB : Measurable fun B : Grassmannian n b ↦ F (e_a x, B) :=
      hF.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul (tupleGaussianWeight x * gaussianGramMoment b (n - b)) hmB]; ring
  change (∫⁻ x : Fin a → EuclideanSpace ℝ (Fin n),
      ∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
        F (e_a x, e_b y) * (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume) = _
  simp_rw [hinner]
  let hA_fn : Grassmannian n a → ℝ≥0∞ := fun A ↦
    ∫⁻ B : Grassmannian n b, F (A, B) ∂Grassmannian.probMeasure n b hb_n
  have hhA_meas : Measurable hA_fn := hF.lintegral_prod_right'
  have hm_x : Measurable fun x : Fin a → EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (bpSphereConst n b) * tupleGaussianWeight x * gaussianGramMoment b (n - b) *
        hA_fn (e_a x) :=
    ((measurable_const.mul measurable_tupleGaussianWeight).mul measurable_const).mul
      (hhA_meas.comp he_a)
  rw [lintegral_tuple_blaschke_petkantschin hn ha1 ha_n hm_x]
  have hA : ∀ A : Grassmannian n a,
      (∫⁻ w : Fin a → A.toSubmodule,
        ENNReal.ofReal (bpSphereConst n b) * tupleGaussianWeight (fun i ↦ (w i).val) *
          gaussianGramMoment b (n - b) * hA_fn (e_a (fun i ↦ (w i).val)) *
          ENNReal.ofReal (tupleGramVol w ^ (n - a)) ∂volume) =
      (ENNReal.ofReal (bpSphereConst n b) * gaussianGramMoment b (n - b) *
        gaussianGramMoment a (n - a)) * hA_fn A := fun A ↦
    lintegral_gaussian_slice_cancel ha_n A (n - a)
      (ENNReal.ofReal (bpSphereConst n b) * gaussianGramMoment b (n - b)) hA_fn _
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [e_a]
        rw [tupleGaussianWeight_coe_submodule]; ring)
  simp_rw [hA]
  rw [lintegral_const_mul _ hhA_meas, ENNReal.ofReal_mul (bpSphereConst_nonneg _ _)]; ring

private def grassmannianCast {n r s : ℕ} (h : r = s) : Grassmannian n r ≃ₜ Grassmannian n s where
  toFun L := ⟨L.toSubmodule, L.finrank_eq.trans h⟩
  invFun M := ⟨M.toSubmodule, M.finrank_eq.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by subst h; exact continuous_id
  continuous_invFun := by subst h; exact continuous_id

private lemma lintegral_append_gaussian_eq {n a b : ℕ} (hab : a + b ≤ n)
    {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : Fin a → EuclideanSpace ℝ (Fin n),
        ∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
          F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab) x,
             tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab) y) *
            (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume) =
      ∫⁻ z : Fin (a + b) → EuclideanSpace ℝ (Fin n),
        F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
            (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
           tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
            (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) *
          tupleGaussianWeight z ∂volume := by
  let e_a := tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
  let e_b := tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
  have he_a : Measurable e_a := measurable_tupleSpanGrassmannian n a _
  have he_b : Measurable e_b := measurable_tupleSpanGrassmannian n b _
  let g_z : (Fin (a + b) → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun z ↦
    F (e_a (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
       e_b (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) * tupleGaussianWeight z
  have hg_z : Measurable g_z :=
    (hF.comp ((he_a.comp (Measurable.of_eval fun i ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inl i)))).prodMk
      (he_b.comp (Measurable.of_eval fun j ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inr j)))))).mul
      measurable_tupleGaussianWeight
  have hm_prod : Measurable fun p : (Fin a → EuclideanSpace ℝ (Fin n)) ×
      (Fin b → EuclideanSpace ℝ (Fin n)) ↦
      F (e_a p.1, e_b p.2) * (tupleGaussianWeight p.1 * tupleGaussianWeight p.2) :=
    (hF.comp ((he_a.comp measurable_fst).prodMk (he_b.comp measurable_snd))).mul
      ((measurable_tupleGaussianWeight.comp measurable_fst).mul
        (measurable_tupleGaussianWeight.comp measurable_snd))
  have hmp_app := measurePreserving_finAppend_volume (EuclideanSpace ℝ (Fin n)) a b
  rw [← lintegral_prod _ hm_prod.aemeasurable, ← hmp_app.map_eq,
    lintegral_map hg_z hmp_app.measurable]
  refine lintegral_congr fun p ↦ ?_
  simp only [g_z, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
    Fin.append_right, tupleGaussianWeight_append]

private lemma lintegral_append_subspace_eq {n a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : a + b ≤ n)
    (e : ℕ) {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞} (hF : Measurable F)
    (K : Grassmannian n (a + b)) :
    ∫⁻ z : Fin (a + b) → K.toSubmodule,
      F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
          (fun i ↦ (z (finSumFinEquiv (Sum.inl i))).val),
         tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
          (fun j ↦ (z (finSumFinEquiv (Sum.inr j))).val)) *
        tupleGaussianWeight (fun i ↦ (z i).val) *
        ENNReal.ofReal (tupleGramVol z ^ e) ∂volume =
      ENNReal.ofReal (bpSphereConst (a + b) a * bpSphereConst (a + b) b) *
        gaussianGramMoment a (b + e) * gaussianGramMoment b (a + e) *
        ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
            F (A.val, B.val) * ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ e)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule b
              ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule a
            ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm) := by
  let e_a := spanL n a b hab; let e_b := spanR n a b hab
  have he_a := measurable_spanL n a b hab; have he_b := measurable_spanR n a b hab
  have hmpK := measurePreserving_finAppend_volume K.toSubmodule a b
  have hm_z : Measurable fun z : Fin (a + b) → K.toSubmodule ↦
      F (e_a (fun i ↦ (z (finSumFinEquiv (Sum.inl i))).val),
         e_b (fun j ↦ (z (finSumFinEquiv (Sum.inr j))).val)) *
        tupleGaussianWeight (fun i ↦ (z i).val) * ENNReal.ofReal (tupleGramVol z ^ e) := by
    have hcoe_z : Measurable fun z : Fin (a + b) → K.toSubmodule ↦ fun i ↦ (z i).val :=
      Measurable.of_eval fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i)
    have h1 := he_a.comp (Measurable.of_eval fun i ↦
      (measurable_pi_apply (finSumFinEquiv (Sum.inl i))).comp hcoe_z)
    have h2 := he_b.comp (Measurable.of_eval fun j ↦
      (measurable_pi_apply (finSumFinEquiv (Sum.inr j))).comp hcoe_z)
    exact ((hF.comp (h1.prodMk h2)).mul (measurable_tupleGaussianWeight.comp hcoe_z)).mul
      ((measurable_tupleGramVol.pow_const e).ennreal_ofReal)
  have hm_p : Measurable fun p : (Fin a → K.toSubmodule) × (Fin b → K.toSubmodule) ↦
      F (e_a (fun i ↦ (p.1 i).val), e_b (fun j ↦ (p.2 j).val)) *
        ENNReal.ofReal (tupleGramVol (Fin.append p.1 p.2) ^ e) *
        (tupleGaussianWeight p.1 * tupleGaussianWeight p.2) := by
    have h1 : Measurable fun p : (Fin a → K.toSubmodule) × (Fin b → K.toSubmodule) ↦
        e_a (fun i ↦ (p.1 i).val) := he_a.comp (Measurable.of_eval fun i ↦
      measurable_subtypeVal.comp ((measurable_pi_apply i).comp measurable_fst))
    have h2 : Measurable fun p : (Fin a → K.toSubmodule) × (Fin b → K.toSubmodule) ↦
        e_b (fun j ↦ (p.2 j).val) := he_b.comp (Measurable.of_eval fun j ↦
      measurable_subtypeVal.comp ((measurable_pi_apply j).comp measurable_snd))
    exact ((hF.comp (h1.prodMk h2)).mul
      (((measurable_tupleGramVol.comp hmpK.measurable).pow_const e).ennreal_ofReal)).mul
      ((measurable_tupleGaussianWeight.comp measurable_fst).mul
        (measurable_tupleGaussianWeight.comp measurable_snd))
  rw [← hmpK.map_eq, lintegral_map hm_z hmpK.measurable]
  have hcongr : (fun p : (Fin a → K.toSubmodule) × (Fin b → K.toSubmodule) ↦
        F (e_a (fun i ↦ (Fin.append p.1 p.2 (finSumFinEquiv (Sum.inl i))).val),
           e_b (fun j ↦ (Fin.append p.1 p.2 (finSumFinEquiv (Sum.inr j))).val)) *
          tupleGaussianWeight (fun i ↦ (Fin.append p.1 p.2 i).val) *
          ENNReal.ofReal (tupleGramVol (Fin.append p.1 p.2) ^ e)) =
      fun p ↦ F (e_a (fun i ↦ (p.1 i).val), e_b (fun j ↦ (p.2 j).val)) *
        ENNReal.ofReal (tupleGramVol (Fin.append p.1 p.2) ^ e) *
        (tupleGaussianWeight p.1 * tupleGaussianWeight p.2) := funext fun p ↦ by
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
      Fin.append_right, tupleGaussianWeight_coe_submodule, tupleGaussianWeight_append]; ring
  rw [Measure.volume_eq_prod]
  change (∫⁻ p : (Fin a → K.toSubmodule) × (Fin b → K.toSubmodule), _ ∂volume.prod volume) = _
  rw [hcongr, lintegral_prod _ hm_p.aemeasurable]
  exact (lintegral_containedIn_pair_eq_gaussian ha1 hb1 hab e hF K).symm

/-- Borel measurability of the nested contained-pair Grassmannian integral
`K ↦ ∫⁻ A : ContainedIn K.toSubmodule a, ∫⁻ B : ContainedIn K.toSubmodule b, F (A.1, B.1)`. -/
theorem Grassmannian.measurable_lintegral_containedIn_pair {n a b : ℕ}
    (ha : a ≤ a + b) (hb : b ≤ a + b) (hab : a + b ≤ n)
    {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun K : Grassmannian n (a + b) ↦
      ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
        (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b, F (A.val, B.val)
          ∂Grassmannian.containedInProbMeasure K.toSubmodule b (hb.trans_eq K.finrank_eq.symm))
        ∂Grassmannian.containedInProbMeasure K.toSubmodule a
          (ha.trans_eq K.finrank_eq.symm) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · let castK : Grassmannian n (0 + b) ≃ₜ Grassmannian n b := grassmannianCast (zero_add b)
    have hzero : ∀ K : Grassmannian n (0 + b),
        (∫⁻ A : Grassmannian.ContainedIn K.toSubmodule 0,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b, F (A.val, B.val)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule b (hb.trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule 0
            (ha.trans_eq K.finrank_eq.symm)) =
          F (Grassmannian.stdCoord n 0 (Nat.zero_le n), castK K) := fun K ↦ by
      let A₀ : Grassmannian.ContainedIn K.toSubmodule 0 :=
        ⟨Grassmannian.stdCoord n 0 (Nat.zero_le n), fun x hx ↦ by
          rw [Grassmannian.toSubmodule_stdCoord,
            Submodule.finrank_eq_zero.mp (finrank_stdCoordSubspace n 0 (Nat.zero_le n))] at hx
          rw [hx]; exact K.toSubmodule.zero_mem⟩
      have _ : Unique (Grassmannian.ContainedIn K.toSubmodule 0) :=
        ⟨⟨A₀⟩, fun _ ↦ Subtype.ext ((Grassmannian.subsingleton_zero n).elim _ _)⟩
      have hsingle : ∀ B : Grassmannian.ContainedIn K.toSubmodule b, B.val = castK K := fun B ↦
        Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq B.property
          (by rw [B.val.finrank_eq, (castK K).finrank_eq]))
      rw [lintegral_unique]; simp only [measure_univ, mul_one]
      simp_rw [hsingle, lintegral_const, measure_univ, mul_one]
      exact congrArg (fun x ↦ F (x, castK K)) ((Grassmannian.subsingleton_zero n).elim _ _)
    simp_rw [hzero]; exact hF.comp (measurable_const.prodMk castK.continuous.measurable)
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · let castK : Grassmannian n (a + 0) ≃ₜ Grassmannian n a := grassmannianCast (add_zero a)
    have hzero : ∀ K : Grassmannian n (a + 0),
        (∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule 0, F (A.val, B.val)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule 0 (hb.trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule a
            (ha.trans_eq K.finrank_eq.symm)) =
          F (castK K, Grassmannian.stdCoord n 0 (Nat.zero_le n)) := fun K ↦ by
      let B₀ : Grassmannian.ContainedIn K.toSubmodule 0 :=
        ⟨Grassmannian.stdCoord n 0 (Nat.zero_le n), fun x hx ↦ by
          rw [Grassmannian.toSubmodule_stdCoord,
            Submodule.finrank_eq_zero.mp (finrank_stdCoordSubspace n 0 (Nat.zero_le n))] at hx
          rw [hx]; exact K.toSubmodule.zero_mem⟩
      have _ : Unique (Grassmannian.ContainedIn K.toSubmodule 0) :=
        ⟨⟨B₀⟩, fun _ ↦ Subtype.ext ((Grassmannian.subsingleton_zero n).elim _ _)⟩
      have hB_l : ∀ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule 0, F (A.val, B.val)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule 0 (hb.trans_eq K.finrank_eq.symm)) =
            F (A.val, Grassmannian.stdCoord n 0 (Nat.zero_le n)) := fun A ↦ by
        rw [lintegral_unique]; simp only [measure_univ, mul_one]
        exact congrArg (fun x ↦ F (A.val, x)) ((Grassmannian.subsingleton_zero n).elim _ _)
      have hA_l : ∀ A : Grassmannian.ContainedIn K.toSubmodule a, A.val = castK K := fun A ↦
        Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq A.property
          (by rw [A.val.finrank_eq, (castK K).finrank_eq]))
      simp_rw [hB_l, hA_l, lintegral_const, measure_univ, mul_one]
    simp_rw [hzero]; exact hF.comp (castK.continuous.measurable.prodMk measurable_const)
  have hm1 := measurable_tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
  have hm2 := measurable_tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
  let Φ_z : (Fin (a + b) → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun z ↦
    F (tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
        (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
       tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
        (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) * tupleGaussianWeight z
  have hF'_meas : Measurable Φ_z :=
    (hF.comp ((hm1.comp (Measurable.of_eval fun i ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inl i)))).prodMk
      (hm2.comp (Measurable.of_eval fun j ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inr j)))))).mul
      measurable_tupleGaussianWeight
  have hslice := measurable_lintegral_grassmannian_slice (m := a + b) (q := a + b) hab hF'_meas
  let c := ENNReal.ofReal (bpSphereConst (a + b) a * bpSphereConst (a + b) b) *
    gaussianGramMoment a (b + 0) * gaussianGramMoment b (a + 0)
  have hc_pos : 0 < c := ENNReal.mul_pos (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (mul_pos (bpSphereConst_pos _ _) (bpSphereConst_pos _ _))).ne'
    gaussianGramMoment_pos.ne').ne' gaussianGramMoment_pos.ne'
  have hc_ne_top : c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top gaussianGramMoment_lt_top.ne)
      gaussianGramMoment_lt_top.ne
  have h_eq : ∀ K : Grassmannian n (a + b),
      (∫⁻ z : Fin (a + b) → K.toSubmodule, Φ_z (fun i ↦ (z i).val) ∂volume) =
      c * (∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b, F (A.val, B.val)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule b (hb.trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule a
            (ha.trans_eq K.finrank_eq.symm)) := fun K ↦ by
    have hsub := lintegral_append_subspace_eq ha1 hb1 hab 0 hF K
    simpa only [Φ_z, pow_zero, ENNReal.ofReal_one, mul_one] using hsub
  have hmeas_eq : (fun K : Grassmannian n (a + b) ↦
        ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
          (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b, F (A.val, B.val)
            ∂Grassmannian.containedInProbMeasure K.toSubmodule b (hb.trans_eq K.finrank_eq.symm))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule a
            (ha.trans_eq K.finrank_eq.symm)) =
      fun K ↦ c⁻¹ * ∫⁻ z : Fin (a + b) → K.toSubmodule, Φ_z (fun i ↦ (z i).val) ∂volume := by
    funext K; rw [h_eq K, ← mul_assoc, ENNReal.inv_mul_cancel hc_pos.ne' hc_ne_top, one_mul]
  rw [hmeas_eq]; exact measurable_const.mul hslice

/-- **Linear Span Blaschke–Petkantschin Formula** (Schneider–Weil 2008, Theorem 7.2.1):
for `1 ≤ n`, `1 ≤ a`, `1 ≤ b`, `a + b ≤ n`, and Borel measurable
`F : Grassmannian n a × Grassmannian n b → ℝ≥0∞`,
disintegration of the product Haar measure along the joint span `K ∈ Grassmannian n (a + b)`. -/
theorem lintegral_span_blaschke_petkantschin {n a b : ℕ} (hn : 1 ≤ n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hab : a + b ≤ n) {F : Grassmannian n a × Grassmannian n b → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ A : Grassmannian n a, ∫⁻ B : Grassmannian n b, F (A, B)
        ∂Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab)
      ∂Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab) =
      ENNReal.ofReal (bpSphereConst n (a + b) * bpSphereConst (a + b) a * bpSphereConst (a + b) b /
          (bpSphereConst n a * bpSphereConst n b)) *
        ∫⁻ K : Grassmannian n (a + b),
          ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
            (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n - (a + b)))
              ∂Grassmannian.containedInProbMeasure K.toSubmodule b
                ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
            ∂Grassmannian.containedInProbMeasure K.toSubmodule a
              ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)
          ∂Grassmannian.probMeasure n (a + b) hab := by
  let e_a := tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
  let e_b := tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
  have he_a : Measurable e_a := measurable_tupleSpanGrassmannian n a _
  have he_b : Measurable e_b := measurable_tupleSpanGrassmannian n b _
  let I : ℝ≥0∞ := ∫⁻ x : Fin a → EuclideanSpace ℝ (Fin n),
      ∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
        F (e_a x, e_b y) * (tupleGaussianWeight x * tupleGaussianWeight y) ∂volume ∂volume
  have hLHS : I = ENNReal.ofReal (bpSphereConst n a * bpSphereConst n b) *
      gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b) *
      ∫⁻ A : Grassmannian n a, ∫⁻ B : Grassmannian n b, F (A, B)
        ∂Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab)
      ∂Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab) :=
    lintegral_gaussian_pair_eq_probMeasure hn ha1 hb1 hab hF
  let g_z : (Fin (a + b) → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun z ↦
    F (e_a (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
       e_b (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) * tupleGaussianWeight z
  have hg_z : Measurable g_z :=
    (hF.comp ((he_a.comp (Measurable.of_eval fun i ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inl i)))).prodMk
      (he_b.comp (Measurable.of_eval fun j ↦
        measurable_pi_apply (finSumFinEquiv (Sum.inr j)))))).mul
      measurable_tupleGaussianWeight
  have hI_z : I = ∫⁻ z : Fin (a + b) → EuclideanSpace ℝ (Fin n), g_z z ∂volume :=
    lintegral_append_gaussian_eq hab hF
  have hRHS : I =
      ENNReal.ofReal (bpSphereConst n (a + b) * bpSphereConst (a + b) a * bpSphereConst (a + b) b) *
        gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b) *
        ∫⁻ K : Grassmannian n (a + b),
          ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
            (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n - (a + b)))
              ∂Grassmannian.containedInProbMeasure K.toSubmodule b
                ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
            ∂Grassmannian.containedInProbMeasure K.toSubmodule a
              ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)
          ∂Grassmannian.probMeasure n (a + b) hab := by
    rw [hI_z, lintegral_tuple_blaschke_petkantschin hn (by omega : 1 ≤ a + b) hab hg_z]
    have hslice_K : ∀ K : Grassmannian n (a + b),
        (∫⁻ z : Fin (a + b) → K.toSubmodule,
          g_z (fun i ↦ (z i).val) * ENNReal.ofReal (tupleGramVol z ^ (n - (a + b))) ∂volume) =
        (ENNReal.ofReal (bpSphereConst (a + b) a * bpSphereConst (a + b) b) *
          gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b)) *
          (∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
            (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
              F (A.val, B.val) *
                ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n - (a + b)))
              ∂Grassmannian.containedInProbMeasure K.toSubmodule b
                ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
            ∂Grassmannian.containedInProbMeasure K.toSubmodule a
              ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)) := fun K ↦ by
      have hsub := lintegral_append_subspace_eq ha1 hb1 hab (n - (a + b)) hF K
      rwa [show b + (n - (a + b)) = n - a by omega,
        show a + (n - (a + b)) = n - b by omega] at hsub
    simp_rw [hslice_K]
    let Φ_K : Grassmannian n (a + b) → ℝ≥0∞ := fun K ↦
      ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
        (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
          F (A.val, B.val) *
            ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n - (a + b)))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule b
            ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
        ∂Grassmannian.containedInProbMeasure K.toSubmodule a
          ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)
    have hΦ_K : Measurable Φ_K :=
      Grassmannian.measurable_lintegral_containedIn_pair (Nat.le_add_right a b)
        (Nat.le_add_left b a) hab (hF.mul (((measurable_subspaceDet_grassmannian n a b).pow_const
          _).ennreal_ofReal))
    rw [lintegral_const_mul _ hΦ_K, ← mul_assoc (ENNReal.ofReal (bpSphereConst n (a + b))),
      ← mul_assoc (ENNReal.ofReal (bpSphereConst n (a + b))),
      ← mul_assoc (ENNReal.ofReal (bpSphereConst n (a + b))),
      ← ENNReal.ofReal_mul (bpSphereConst_nonneg _ _), mul_assoc (bpSphereConst n (a + b))]
  let M_const := ENNReal.ofReal (bpSphereConst n a * bpSphereConst n b) *
    gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b)
  have hcancel : M_const ≠ 0 ∧ M_const ≠ ⊤ :=
    ⟨mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr
        (mul_pos (bpSphereConst_pos _ _) (bpSphereConst_pos _ _))).ne'
      gaussianGramMoment_pos.ne') gaussianGramMoment_pos.ne',
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top gaussianGramMoment_lt_top.ne)
        gaussianGramMoment_lt_top.ne⟩
  have hfac : ENNReal.ofReal
      (bpSphereConst n (a + b) * bpSphereConst (a + b) a * bpSphereConst (a + b) b) =
      ENNReal.ofReal (bpSphereConst n a * bpSphereConst n b) *
      ENNReal.ofReal (bpSphereConst n (a + b) * bpSphereConst (a + b) a * bpSphereConst (a + b) b /
        (bpSphereConst n a * bpSphereConst n b)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg (bpSphereConst_nonneg _ _) (bpSphereConst_nonneg _ _)),
      mul_div_cancel₀ _ (mul_ne_zero (bpSphereConst_ne_zero _ _) (bpSphereConst_ne_zero _ _))]
  let c0 := ENNReal.ofReal (bpSphereConst n (a + b) * bpSphereConst (a + b) a *
    bpSphereConst (a + b) b / (bpSphereConst n a * bpSphereConst n b))
  let R := ∫⁻ K : Grassmannian n (a + b),
      ∫⁻ A : Grassmannian.ContainedIn K.toSubmodule a,
        (∫⁻ B : Grassmannian.ContainedIn K.toSubmodule b,
          F (A.val, B.val) *
            ENNReal.ofReal (subspaceDet A.val.toSubmodule B.val.toSubmodule ^ (n - (a + b)))
          ∂Grassmannian.containedInProbMeasure K.toSubmodule b
            ((Nat.le_add_left b a).trans_eq K.finrank_eq.symm))
        ∂Grassmannian.containedInProbMeasure K.toSubmodule a
          ((Nat.le_add_right a b).trans_eq K.finrank_eq.symm)
      ∂Grassmannian.probMeasure n (a + b) hab
  have heq_I := hLHS.symm.trans hRHS
  change M_const * _ = _ at heq_I
  have hR : ENNReal.ofReal (bpSphereConst n (a + b) * bpSphereConst (a + b) a *
        bpSphereConst (a + b) b) * gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b) *
      R = M_const * (c0 * R) := by
    rw [hfac]; dsimp only [M_const, c0]; ring
  exact (ENNReal.mul_right_inj hcancel.1 hcancel.2).mp (heq_I.trans hR)

/-- For $a + b \le n$, almost every pair `(A, B)` under `probMeasure n a × probMeasure n b`
has `Disjoint A.toSubmodule B.toSubmodule`
(equivalently `subspaceDet A.toSubmodule B.toSubmodule ≠ 0`). -/
theorem probMeasure_prod_subspaceDet_eq_zero_of_le {n a b : ℕ} (hab : a + b ≤ n) :
    ((Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab)).prod
      (Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab)))
      {p : Grassmannian n a × Grassmannian n b |
        subspaceDet p.1.toSubmodule p.2.toSubmodule = 0} = 0 := by
  let S : Set (Grassmannian n a × Grassmannian n b) :=
    {p | subspaceDet p.1.toSubmodule p.2.toSubmodule = 0}
  have hS : MeasurableSet S :=
    (measurable_subspaceDet_grassmannian n a b) (MeasurableSet.singleton 0)
  rw [Measure.prod_apply hS]
  rcases Nat.eq_zero_or_pos a with rfl | ha1
  · refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mpr
      (Filter.Eventually.of_forall fun A ↦ by
        have hsub : Prod.mk A ⁻¹' S = ∅ := by
          ext B; simp [S, Submodule.finrank_eq_zero.mp A.finrank_eq]
        simp [hsub])
  rcases Nat.eq_zero_or_pos b with rfl | hb1
  · refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mpr
      (Filter.Eventually.of_forall fun A ↦ by
        have hsub : Prod.mk A ⁻¹' S = ∅ := by
          ext B; simp [S, Submodule.finrank_eq_zero.mp B.finrank_eq]
        simp [hsub])
  have hn : 1 ≤ n := by omega
  let F : Grassmannian n a × Grassmannian n b → ℝ≥0∞ := S.indicator 1
  have hF : Measurable F := measurable_const.indicator hS
  have hLHS : ∫⁻ A : Grassmannian n a, ∫⁻ B : Grassmannian n b, F (A, B)
        ∂Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab)
      ∂Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab) =
      ∫⁻ A : Grassmannian n a,
        Grassmannian.probMeasure n b ((Nat.le_add_left b a).trans hab) (Prod.mk A ⁻¹' S)
        ∂Grassmannian.probMeasure n a ((Nat.le_add_right a b).trans hab) :=
    lintegral_congr fun A ↦ by rw [← lintegral_indicator_one (measurable_prodMk_left hS)]; rfl
  rw [← hLHS]
  let e_a := tupleSpanGrassmannian n a ((Nat.le_add_right a b).trans hab)
  let e_b := tupleSpanGrassmannian n b ((Nat.le_add_left b a).trans hab)
  let g_z : (Fin (a + b) → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ := fun z ↦
    F (e_a (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
       e_b (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) * tupleGaussianWeight z
  have hae_zero : g_z =ᵐ[volume] 0 := by
    filter_upwards [ae_linearIndependent_volume (n := n) (m := a + b) hab] with z hz
    have hx : LinearIndependent ℝ (fun i ↦ z (finSumFinEquiv (Sum.inl i))) :=
      hz.comp _ (finSumFinEquiv.injective.comp Sum.inl_injective)
    have hy : LinearIndependent ℝ (fun j ↦ z (finSumFinEquiv (Sum.inr j))) :=
      hz.comp _ (finSumFinEquiv.injective.comp Sum.inr_injective)
    have hpos_vol : 0 < tupleGramVol z := (tupleGramVol_pos_iff_linearIndependent z).mpr hz
    have hsub_pos : 0 < subspaceDet
        (e_a (fun i ↦ z (finSumFinEquiv (Sum.inl i)))).toSubmodule
        (e_b (fun j ↦ z (finSumFinEquiv (Sum.inr j)))).toSubmodule := by
      have happ : Fin.append (fun i ↦ z (finSumFinEquiv (Sum.inl i)))
          (fun j ↦ z (finSumFinEquiv (Sum.inr j))) = z := by
        funext q; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective q; rcases s with i | j <;> simp
      have hfact := tupleGramVol_append (E := EuclideanSpace ℝ (Fin n))
        (by rw [finrank_euclideanSpace_fin]; exact hab)
        (fun i ↦ z (finSumFinEquiv (Sum.inl i)))
        (fun j ↦ z (finSumFinEquiv (Sum.inr j)))
      rw [happ] at hfact
      rw [tupleSpanGrassmannian_of_linearIndependent ((Nat.le_add_right a b).trans hab) hx,
        tupleSpanGrassmannian_of_linearIndependent ((Nat.le_add_left b a).trans hab) hy]
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (subspaceDet_nonneg _ _)
      rw [h0, mul_zero] at hfact; linarith
    have hnot : (e_a (fun i ↦ z (finSumFinEquiv (Sum.inl i))),
        e_b (fun j ↦ z (finSumFinEquiv (Sum.inr j)))) ∉ S :=
      fun hmem ↦ hsub_pos.ne' hmem
    change F _ * tupleGaussianWeight z = 0
    simp only [F, Set.indicator_of_notMem hnot, zero_mul]
  have hI_eq := lintegral_gaussian_pair_eq_probMeasure hn ha1 hb1 hab hF
  have hI_z := lintegral_append_gaussian_eq hab hF
  have hI_zero : (∫⁻ x : Fin a → EuclideanSpace ℝ (Fin n),
      ∫⁻ y : Fin b → EuclideanSpace ℝ (Fin n),
        F (e_a x, e_b y) * (tupleGaussianWeight x * tupleGaussianWeight y)
        ∂volume ∂volume) = 0 := by
    rw [hI_z]; exact (lintegral_congr_ae hae_zero).trans lintegral_zero
  have hcancel : ENNReal.ofReal (bpSphereConst n a * bpSphereConst n b) *
      gaussianGramMoment a (n - a) * gaussianGramMoment b (n - b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr
        (mul_pos (bpSphereConst_pos _ _) (bpSphereConst_pos _ _))).ne'
      gaussianGramMoment_pos.ne') gaussianGramMoment_pos.ne'
  rw [hI_zero] at hI_eq
  exact (mul_eq_zero.mp hI_eq.symm).resolve_left hcancel

end LinearSpanBP

end EuclideanSpace

end
