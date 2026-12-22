module

public import PaperLib.Optimization.Conic.HermitianSemidefinite

import PaperLib.Analysis.Matrix.OperatorInterpolation
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Quadratic Trace Lifting, Rank-One Hermitian Characterization, and SDR Upper Bounds

Reusable complex Hermitian trace-lifting identities, rank-one positive-semidefinite matrix
characterizations, entrywise unit-modulus projection, and semidefinite relaxation (SDR) bounds
for non-convex unit-modulus quadratic optimization over `Matrix n n ℂ`.

## Main definitions

- `PaperLib.Optimization.unitModulusNormalize`: entrywise projection onto the unit circle in `ℂ`
  (mapping `0` to `1` and nonzero `z` to `z / ‖z‖`).

## Main results

- **Complex quadratic trace lifting (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.isHermitian_vecMulVec_self`,
  `PaperLib.Matrix.mul_vecMulVec_self_conjTranspose`,
  `PaperLib.Matrix.hermTraceInner_vecMulVec_self`,
  `PaperLib.Matrix.hermTraceInner_vecMulVec_self_right`,
  `PaperLib.Matrix.hermTraceInner_mul_vecMulVec_conjTranspose_eq`,
  `PaperLib.Matrix.hermTraceInner_weightedSum_vecMulVec`,
  `PaperLib.Matrix.hermTraceInner_weightedSum_mul_vecMulVec_conjTranspose`,
  `PaperLib.Matrix.HermFrobenius.inner_outerSelf_outerSelf`.
- **Rank-one Hermitian PSD characterization (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.posSemidef_and_rank_eq_one_iff_exists_vecMulVec_ne_zero`,
  `PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus`,
  `PaperLib.Matrix.vecMulVec_self_eq_iff_exists_unit_smul`,
  `PaperLib.Matrix.HermFrobenius.posSemidef_and_rank_le_one_iff_exists_outerSelf`,
  `PaperLib.Matrix.HermFrobenius.posSemidef_and_rank_eq_one_iff_exists_outerSelf_ne_zero`.
- **Unit-modulus projection and SDR bounds (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.unitModulusNormalize_def`,
  `PaperLib.Optimization.norm_unitModulusNormalize`,
  `PaperLib.Optimization.normSq_unitModulusNormalize`,
  `PaperLib.Optimization.unitModulusNormalize_eq_self_of_norm_eq_one`,
  `PaperLib.Optimization.unitModulusNormalize_eq_self`,
  `PaperLib.Optimization.posSemidef_vecMulVec_unitModulusNormalize`,
  `PaperLib.Optimization.rank_vecMulVec_unitModulusNormalize`,
  `PaperLib.Optimization.diag_vecMulVec_unitModulusNormalize`,
  `PaperLib.Optimization.image_rankOne_diag_one_eq_image_unitModulus`,
  `PaperLib.Optimization.sSup_rankOne_le_sSup_sdr`,
  `PaperLib.Optimization.sSup_rankOne_eq_sSup_sdr_of_rank_one_opt`,
  `PaperLib.Optimization.sSup_rankOne_eq_sSup_sdr_of_sSup_eq`.

## References

- Z.-Q. Luo, W.-K. Ma, A. M.-C. So, Y. Ye, and S.-Z. Zhang,
  *Semidefinite Relaxation of Quadratic Optimization Problems*,
  IEEE Signal Processing Magazine 27(3) (2010), 20–34,
  `doi:10.1109/msp.2010.936019`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press (2012), `doi:10.1017/cbo9781139020411`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*,
  Cambridge University Press (2004), `doi:10.1017/cbo9780511804441`.
* Jinlei Xu, Zhengyu Zhu, Zheng Chu, Hehao Niu, Pei Xiao, et al., *Sum Secrecy Rate Maximization
  for IRS-aided Multi-Cluster MIMO-NOMA Terahertz Systems*, arXiv:2305.08527 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Complex quadratic trace lifting identities -/

section QuadraticTraceLifting

/-- A rank-one outer product `Matrix.vecMulVec x (star x)` is Hermitian. -/
theorem isHermitian_vecMulVec_self {n : Type*} (x : n → ℂ) :
    (_root_.Matrix.vecMulVec x (star x)).IsHermitian := by
  ext i j
  simp [_root_.Matrix.conjTranspose_apply, _root_.Matrix.vecMulVec_apply, mul_comm]

/-- Left–right conjugation of a rank-one outer product `v v*` by `G` equals `(G *ᵥ v) (G *ᵥ v)*`. -/
theorem mul_vecMulVec_self_conjTranspose {n m : Type*} [Fintype m]
    (G : _root_.Matrix n m ℂ) (v : m → ℂ) :
    G * _root_.Matrix.vecMulVec v (star v) * Gᴴ =
      _root_.Matrix.vecMulVec (G *ᵥ v) (star (G *ᵥ v)) := by
  ext i j
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.vecMulVec_apply,
    _root_.Matrix.conjTranspose_apply, _root_.Matrix.mulVec, dotProduct, Pi.star_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Real Frobenius trace pairing of two rank-one outer products `x x*` and `y y*` equals
`‖star y ⬝ᵥ x‖ ^ 2`. -/
theorem hermTraceInner_vecMulVec_self {n : Type*} [Fintype n] (x y : n → ℂ) :
    hermTraceInner (_root_.Matrix.vecMulVec x (star x)) (_root_.Matrix.vecMulVec y (star y)) =
      ‖star y ⬝ᵥ x‖ ^ 2 := by
  rw [hermTraceInner_def, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
    ← Complex.mul_conj]
  congr 1
  simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, _root_.Matrix.mul_apply,
    _root_.Matrix.vecMulVec_apply, dotProduct, Pi.star_apply, starRingEnd_apply, map_sum,
    map_mul, star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Real Frobenius trace pairing of a matrix `A` with a rank-one outer product `θ θ*` equals
`(star θ ⬝ᵥ A *ᵥ θ).re`. -/
theorem hermTraceInner_vecMulVec_self_right {n : Type*} [Fintype n]
    (A : _root_.Matrix n n ℂ) (θ : n → ℂ) :
    hermTraceInner A (_root_.Matrix.vecMulVec θ (star θ)) = (star θ ⬝ᵥ A *ᵥ θ).re := by
  rw [hermTraceInner_def]
  congr 1
  simp only [_root_.Matrix.trace, _root_.Matrix.diag_apply, _root_.Matrix.mul_apply,
    _root_.Matrix.vecMulVec_apply, dotProduct, _root_.Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic trace lifting identity: `‖star θ ⬝ᵥ (G *ᵥ v)‖ ^ 2` equals the real Frobenius
trace pairing of `G * Matrix.vecMulVec v (star v) * Gᴴ` with `Matrix.vecMulVec θ (star θ)`. -/
theorem hermTraceInner_mul_vecMulVec_conjTranspose_eq {n m : Type*} [Fintype n] [Fintype m]
    (G : _root_.Matrix n m ℂ) (v : m → ℂ) (θ : n → ℂ) :
    ‖star θ ⬝ᵥ (G *ᵥ v)‖ ^ 2 =
      hermTraceInner (G * _root_.Matrix.vecMulVec v (star v) * Gᴴ)
        (_root_.Matrix.vecMulVec θ (star θ)) := by
  rw [mul_vecMulVec_self_conjTranspose, hermTraceInner_vecMulVec_self]

/-- Linear trace lifting for a real-weighted finite sum of rank-one outer products
`∑ k ∈ s, w k • Matrix.vecMulVec (G *ᵥ v k) (star (G *ᵥ v k))` paired with `θ θ*`. -/
theorem hermTraceInner_weightedSum_vecMulVec {ι n m : Type*} [Fintype n] [Fintype m]
    (s : Finset ι) (w : ι → ℝ) (G : _root_.Matrix n m ℂ) (v : ι → m → ℂ) (θ : n → ℂ) :
    hermTraceInner (∑ k ∈ s, w k • _root_.Matrix.vecMulVec (G *ᵥ v k) (star (G *ᵥ v k)))
        (_root_.Matrix.vecMulVec θ (star θ)) =
      ∑ k ∈ s, w k * ‖star θ ⬝ᵥ (G *ᵥ v k)‖ ^ 2 := by
  rw [hermTraceInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hermTraceInner_smul_left, hermTraceInner_vecMulVec_self]

/-- Linear trace lifting for a real-weighted finite sum of conjugated rank-one outer products
`∑ k ∈ s, w k • (G k * Matrix.vecMulVec (v k) (star (v k)) * (G k)ᴴ)` paired with `θ θ*`. -/
theorem hermTraceInner_weightedSum_mul_vecMulVec_conjTranspose {ι n m : Type*}
    [Fintype n] [Fintype m] (s : Finset ι) (w : ι → ℝ) (G : ι → _root_.Matrix n m ℂ)
    (v : ι → m → ℂ) (θ : n → ℂ) :
    hermTraceInner
        (∑ k ∈ s, w k • (G k * _root_.Matrix.vecMulVec (v k) (star (v k)) * (G k)ᴴ))
        (_root_.Matrix.vecMulVec θ (star θ)) =
      ∑ k ∈ s, w k * ‖star θ ⬝ᵥ (G k *ᵥ v k)‖ ^ 2 := by
  rw [hermTraceInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hermTraceInner_smul_left, ← hermTraceInner_mul_vecMulVec_conjTranspose_eq]

/-- Real Frobenius inner product of `Matrix.HermFrobenius.outerSelf u` and
`Matrix.HermFrobenius.outerSelf v` equals `‖star v.ofLp ⬝ᵥ u.ofLp‖ ^ 2`. -/
theorem HermFrobenius.inner_outerSelf_outerSelf {n : Type*} [Fintype n]
    (u v : EuclideanSpace ℂ n) :
    inner ℝ (_root_.Matrix.HermFrobenius.outerSelf u)
      (_root_.Matrix.HermFrobenius.outerSelf v) = ‖star v.ofLp ⬝ᵥ u.ofLp‖ ^ 2 := by
  rw [_root_.Matrix.HermFrobenius.inner_eq_re_trace_mul,
    _root_.Matrix.HermFrobenius.toMatrix_outerSelf,
    _root_.Matrix.HermFrobenius.toMatrix_outerSelf, ← hermTraceInner_def,
    hermTraceInner_vecMulVec_self]

end QuadraticTraceLifting

/-! ### Rank-one complex Hermitian PSD characterization -/

section RankOneCharacterization

/-- A complex `n × n` matrix `X` is positive semidefinite with `X.rank = 1` if and only if
`X = Matrix.vecMulVec θ (star θ)` for some nonzero `θ : n → ℂ`. -/
theorem posSemidef_and_rank_eq_one_iff_exists_vecMulVec_ne_zero {n : Type*} [Finite n]
    {X : _root_.Matrix n n ℂ} :
    X.PosSemidef ∧ X.rank = 1 ↔
      ∃ θ : n → ℂ, θ ≠ 0 ∧ X = _root_.Matrix.vecMulVec θ (star θ) := by
  refine ⟨fun ⟨hpsd, hrank⟩ ↦ ?_, fun ⟨θ, hθ, hX⟩ ↦ ?_⟩
  · obtain ⟨θ, rfl⟩ := posSemidef_and_rank_le_one_iff_exists_vecMulVec.mp ⟨hpsd, hrank.le⟩
    refine ⟨θ, fun h0 ↦ ?_, rfl⟩
    subst h0
    have hzero : _root_.Matrix.vecMulVec (0 : n → ℂ) (star (0 : n → ℂ)) = 0 := by
      ext i j; simp
    rw [hzero, _root_.Matrix.rank_zero] at hrank
    exact one_ne_zero hrank.symm
  · obtain ⟨hpsd, hle⟩ := posSemidef_and_rank_le_one_iff_exists_vecMulVec.mpr ⟨θ, hX⟩
    refine ⟨hpsd, le_antisymm hle ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hθ
    have hi₀' : θ i₀ ≠ 0 := hi₀
    let emb : Fin 1 ↪ n := ⟨fun _ ↦ i₀, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    refine _root_.Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨emb, emb, ?_⟩
    simp only [_root_.Matrix.submatrix_apply, _root_.Matrix.det_fin_one, emb, hX,
      _root_.Matrix.vecMulVec_apply, Pi.star_apply]
    exact mul_ne_zero hi₀' (star_ne_zero.mpr hi₀')

/-- For a nonempty finite index type `n`, a complex `n × n` matrix `X` is positive semidefinite of
rank `1` with all diagonal entries equal to `1` if and only if `X = Matrix.vecMulVec θ (star θ)`
for some unit-modulus vector `θ : n → ℂ` (`∀ i, ‖θ i‖ = 1`). -/
theorem posSemidef_rank_one_diag_one_iff_unit_modulus {n : Type*} [Finite n] [Nonempty n]
    {X : _root_.Matrix n n ℂ} :
    X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ↔
      ∃ θ : n → ℂ, (∀ i, ‖θ i‖ = 1) ∧ X = _root_.Matrix.vecMulVec θ (star θ) := by
  refine ⟨fun ⟨hpsd, hrank, hdiag⟩ ↦ ?_, fun ⟨θ, hnorm, hX⟩ ↦ ?_⟩
  · obtain ⟨θ, _, rfl⟩ :=
      posSemidef_and_rank_eq_one_iff_exists_vecMulVec_ne_zero.mp ⟨hpsd, hrank⟩
    refine ⟨θ, fun i ↦ ?_, rfl⟩
    have hii : (θ i * star (θ i)).re = (1 : ℂ).re :=
      congrArg Complex.re (by simpa [_root_.Matrix.vecMulVec_apply] using hdiag i)
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
      Complex.normSq_eq_norm_sq] at hii
    nlinarith [norm_nonneg (θ i)]
  · have i₀ : n := Classical.arbitrary n
    have hθ : θ ≠ 0 := fun h0 ↦ by
      have hn := hnorm i₀
      rw [h0, Pi.zero_apply, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨hpsd, hrank⟩ :=
      posSemidef_and_rank_eq_one_iff_exists_vecMulVec_ne_zero.mpr ⟨θ, hθ, hX⟩
    refine ⟨hpsd, hrank, fun i ↦ ?_⟩
    rw [hX, _root_.Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hnorm i, one_pow, Complex.ofReal_one]

/-- Two complex vectors have the same rank-one Hermitian outer product `θ₁ θ₁* = θ₂ θ₂*` if and
only if they differ by a global unit-modulus scalar phase `θ₂ = α • θ₁` (`‖α‖ = 1`). -/
theorem vecMulVec_self_eq_iff_exists_unit_smul {n : Type*} {θ₁ θ₂ : n → ℂ} :
    _root_.Matrix.vecMulVec θ₁ (star θ₁) = _root_.Matrix.vecMulVec θ₂ (star θ₂) ↔
      ∃ α : ℂ, ‖α‖ = 1 ∧ θ₂ = α • θ₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨α, hα, hθ⟩ ↦ ?_⟩
  · by_cases h1 : θ₁ = 0
    · refine ⟨1, norm_one, ?_⟩
      ext i
      have hii : θ₁ i * star (θ₁ i) = θ₂ i * star (θ₂ i) := by
        simpa [_root_.Matrix.vecMulVec_apply] using congrFun (congrFun h i) i
      rw [h1, Pi.zero_apply, zero_mul, eq_comm] at hii
      rcases mul_eq_zero.mp hii with h2 | h2
      · simp [h1, h2]
      · simp [h1, star_eq_zero.mp h2]
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h1
      have hi₀' : θ₁ i₀ ≠ 0 := hi₀
      have hii : θ₁ i₀ * star (θ₁ i₀) = θ₂ i₀ * star (θ₂ i₀) := by
        simpa [_root_.Matrix.vecMulVec_apply] using congrFun (congrFun h i₀) i₀
      have hne2 : θ₂ i₀ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hii
        exact mul_ne_zero hi₀' (star_ne_zero.mpr hi₀') hii
      refine ⟨θ₂ i₀ / θ₁ i₀, ?_, ?_⟩
      · have hn2 : ‖θ₁ i₀‖ ^ 2 = ‖θ₂ i₀‖ ^ 2 := by
          have hre := congrArg Complex.re hii
          rw [RCLike.star_def, Complex.mul_conj, Complex.mul_conj, Complex.ofReal_re,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hre
          exact hre
        have hn : ‖θ₂ i₀‖ = ‖θ₁ i₀‖ := by nlinarith [norm_nonneg (θ₁ i₀), norm_nonneg (θ₂ i₀)]
        rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hi₀')]
      · ext j
        have hij : θ₁ j * star (θ₁ i₀) = θ₂ j * star (θ₂ i₀) := by
          simpa [_root_.Matrix.vecMulVec_apply] using congrFun (congrFun h j) i₀
        have hconj2 : star (θ₂ i₀) ≠ 0 := star_ne_zero.mpr hne2
        simp only [Pi.smul_apply, smul_eq_mul]
        symm
        calc (θ₂ i₀ / θ₁ i₀) * θ₁ j
            = ((θ₂ i₀ * star (θ₂ i₀)) * θ₁ j) / (θ₁ i₀ * star (θ₂ i₀)) := by
                field_simp
          _ = ((θ₁ i₀ * star (θ₁ i₀)) * θ₁ j) / (θ₁ i₀ * star (θ₂ i₀)) := by rw [hii]
          _ = (θ₁ j * star (θ₁ i₀)) / star (θ₂ i₀) := by field_simp
          _ = (θ₂ j * star (θ₂ i₀)) / star (θ₂ i₀) := by rw [hij]
          _ = θ₂ j := by field_simp
  · subst hθ
    ext i j
    simp only [_root_.Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    have hmul : α * star α = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα, one_pow,
        Complex.ofReal_one]
    calc θ₁ i * star (θ₁ j)
        = θ₁ i * 1 * star (θ₁ j) := by ring
      _ = θ₁ i * (α * star α) * star (θ₁ j) := by rw [hmul]
      _ = α * θ₁ i * (star (θ₁ j) * star α) := by ring

/-- An element `X : Matrix.HermFrobenius n` is positive semidefinite with `X.toMatrix.rank ≤ 1`
if and only if `X = Matrix.HermFrobenius.outerSelf v` for some `v : EuclideanSpace ℂ n`. -/
theorem HermFrobenius.posSemidef_and_rank_le_one_iff_exists_outerSelf {n : Type*} [Finite n]
    {X : _root_.Matrix.HermFrobenius n} :
    X.toMatrix.PosSemidef ∧ X.toMatrix.rank ≤ 1 ↔
      ∃ v : EuclideanSpace ℂ n, X = _root_.Matrix.HermFrobenius.outerSelf v := by
  rw [posSemidef_and_rank_le_one_iff_exists_vecMulVec]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨WithLp.toLp 2 θ, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨v.ofLp, ?_⟩⟩
  · apply _root_.Matrix.HermFrobenius.toMatrix_injective
    rw [_root_.Matrix.HermFrobenius.toMatrix_outerSelf]
    exact hθ
  · rw [hv, _root_.Matrix.HermFrobenius.toMatrix_outerSelf]

/-- An element `X : Matrix.HermFrobenius n` is positive semidefinite with `X.toMatrix.rank = 1`
if and only if `X = Matrix.HermFrobenius.outerSelf v` for some nonzero `v : EuclideanSpace ℂ n`. -/
theorem HermFrobenius.posSemidef_and_rank_eq_one_iff_exists_outerSelf_ne_zero {n : Type*}
    [Finite n] {X : _root_.Matrix.HermFrobenius n} :
    X.toMatrix.PosSemidef ∧ X.toMatrix.rank = 1 ↔
      ∃ v : EuclideanSpace ℂ n, v ≠ 0 ∧ X = _root_.Matrix.HermFrobenius.outerSelf v := by
  rw [posSemidef_and_rank_eq_one_iff_exists_vecMulVec_ne_zero]
  refine ⟨fun ⟨θ, hθ, hX⟩ ↦ ⟨WithLp.toLp 2 θ, fun h0 ↦ hθ (congrArg WithLp.ofLp h0), ?_⟩,
    fun ⟨v, hv, hX⟩ ↦ ⟨v.ofLp, fun h0 ↦ hv (WithLp.ofLp_injective 2 h0), ?_⟩⟩
  · apply _root_.Matrix.HermFrobenius.toMatrix_injective
    rw [_root_.Matrix.HermFrobenius.toMatrix_outerSelf]
    exact hX
  · rw [hX, _root_.Matrix.HermFrobenius.toMatrix_outerSelf]

end RankOneCharacterization

end PaperLib.Matrix

/-! ### Unit-modulus projection and semidefinite relaxation (SDR) bounds -/

namespace PaperLib.Optimization

section UnitModulusAndSDR

/-- Entrywise unit-modulus projection $\Pi_{\mathbb{T}^n}(\theta) \in \mathbb{C}^n$, mapping `0`
to `1` and nonzero entries `z` to `z / ‖z‖`. -/
noncomputable def unitModulusNormalize {n : Type*} (θ : n → ℂ) (i : n) : ℂ :=
  if θ i = 0 then 1 else θ i / (‖θ i‖ : ℂ)

/-- Definitional expansion of `PaperLib.Optimization.unitModulusNormalize`. -/
theorem unitModulusNormalize_def {n : Type*} (θ : n → ℂ) (i : n) :
    unitModulusNormalize θ i = if θ i = 0 then 1 else θ i / (‖θ i‖ : ℂ) := by rfl

/-- Every entry of `PaperLib.Optimization.unitModulusNormalize θ` has unit modulus. -/
@[simp] theorem norm_unitModulusNormalize {n : Type*} (θ : n → ℂ) (i : n) :
    ‖unitModulusNormalize θ i‖ = 1 := by
  rw [unitModulusNormalize_def]
  split_ifs with h
  · simp
  · have hn : ‖θ i‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]

/-- Every entry of `PaperLib.Optimization.unitModulusNormalize θ` has squared modulus `1`. -/
@[simp] theorem normSq_unitModulusNormalize {n : Type*} (θ : n → ℂ) (i : n) :
    Complex.normSq (unitModulusNormalize θ i) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_unitModulusNormalize, one_pow]

/-- `PaperLib.Optimization.unitModulusNormalize` fixes any coordinate that already has unit
modulus. -/
theorem unitModulusNormalize_eq_self_of_norm_eq_one {n : Type*} {θ : n → ℂ} {i : n}
    (h : ‖θ i‖ = 1) : unitModulusNormalize θ i = θ i := by
  have hne : θ i ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [unitModulusNormalize_def]
  split_ifs with h0
  · exact False.elim (hne h0)
  · rw [h, Complex.ofReal_one, div_one]

/-- `PaperLib.Optimization.unitModulusNormalize` is the identity on unit-modulus vectors. -/
theorem unitModulusNormalize_eq_self {n : Type*} {θ : n → ℂ} (h : ∀ i, ‖θ i‖ = 1) :
    unitModulusNormalize θ = θ :=
  funext fun i ↦ unitModulusNormalize_eq_self_of_norm_eq_one (h i)

/-- The outer product of `PaperLib.Optimization.unitModulusNormalize θ` is positive
semidefinite. -/
theorem posSemidef_vecMulVec_unitModulusNormalize {n : Type*} (θ : n → ℂ) :
    (Matrix.vecMulVec (unitModulusNormalize θ) (star (unitModulusNormalize θ))).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (unitModulusNormalize θ)

/-- For nonempty finite `n`, the outer product of `PaperLib.Optimization.unitModulusNormalize θ`
has rank `1`. -/
theorem rank_vecMulVec_unitModulusNormalize {n : Type*} [Finite n] [Nonempty n] (θ : n → ℂ) :
    (Matrix.vecMulVec (unitModulusNormalize θ) (star (unitModulusNormalize θ))).rank = 1 :=
  (PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus.mpr
    ⟨unitModulusNormalize θ, norm_unitModulusNormalize θ, rfl⟩).2.1

/-- Every diagonal entry of the outer product of `PaperLib.Optimization.unitModulusNormalize θ`
is `1`. -/
@[simp] theorem diag_vecMulVec_unitModulusNormalize {n : Type*} (θ : n → ℂ) (i : n) :
    Matrix.vecMulVec (unitModulusNormalize θ) (star (unitModulusNormalize θ)) i i = 1 := by
  rw [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
    normSq_unitModulusNormalize, Complex.ofReal_one]

/-- Objective image equivalence between rank-one unit-diagonal Hermitian PSD matrices and
unit-modulus vectors `θ : n → ℂ` for nonempty finite `n`. -/
theorem image_rankOne_diag_one_eq_image_unitModulus {n : Type*} [Finite n] [Nonempty n]
    (φ : Matrix n n ℂ → ℝ) (C : Matrix n n ℂ → Prop) :
    φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X} =
      (fun θ : n → ℂ ↦ φ (Matrix.vecMulVec θ (star θ))) ''
        {θ : n → ℂ | (∀ i, ‖θ i‖ = 1) ∧ C (Matrix.vecMulVec θ (star θ))} := by
  ext r
  constructor
  · rintro ⟨X, ⟨hpsd, hrank, hdiag, hC⟩, rfl⟩
    obtain ⟨θ, hnorm, rfl⟩ :=
      PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus.mp ⟨hpsd, hrank, hdiag⟩
    exact ⟨θ, ⟨hnorm, hC⟩, rfl⟩
  · rintro ⟨θ, ⟨hnorm, hC⟩, rfl⟩
    obtain ⟨hpsd, hrank, hdiag⟩ :=
      PaperLib.Matrix.posSemidef_rank_one_diag_one_iff_unit_modulus.mpr ⟨θ, hnorm, rfl⟩
    exact ⟨Matrix.vecMulVec θ (star θ), ⟨hpsd, hrank, hdiag, hC⟩, rfl⟩

/-- Semidefinite relaxation (SDR) upper bound: dropping `X.rank = 1` from the unit-diagonal
Hermitian PSD feasible set `{X | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}` cannot decrease the
supremum of `φ`. -/
theorem sSup_rankOne_le_sSup_sdr {n : Type*}
    (φ : Matrix n n ℂ → ℝ) (C : Matrix n n ℂ → Prop)
    (hbdd : BddAbove (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}))
    (hne : {X : Matrix n n ℂ | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X}.Nonempty) :
    sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X}) ≤
      sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}) :=
  csSup_le_csSup hbdd (hne.image φ) (Set.image_mono fun _ hX ↦ ⟨hX.1, hX.2.2.1, hX.2.2.2⟩)

/-- Exactness of semidefinite relaxation (SDR): if an SDR maximizer `XStar` has `XStar.rank = 1`,
then the rank-one supremum equals the SDR supremum. -/
theorem sSup_rankOne_eq_sSup_sdr_of_rank_one_opt {n : Type*}
    (φ : Matrix n n ℂ → ℝ) (C : Matrix n n ℂ → Prop) (XStar : Matrix n n ℂ)
    (hpsd : XStar.PosSemidef) (hrank : XStar.rank = 1)
    (hdiag : ∀ i, XStar i i = 1) (hC : C XStar)
    (hmax : IsMaxOn φ {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X} XStar) :
    sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X}) =
      sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}) := by
  let S_sdr : Set (Matrix n n ℂ) := {X | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}
  let S_r1 : Set (Matrix n n ℂ) := {X | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X}
  have hX_sdr : XStar ∈ S_sdr := ⟨hpsd, hdiag, hC⟩
  have hX_r1 : XStar ∈ S_r1 := ⟨hpsd, hrank, hdiag, hC⟩
  have hne_sdr : (φ '' S_sdr).Nonempty := ⟨φ XStar, XStar, hX_sdr, rfl⟩
  have hmem_r1 : φ XStar ∈ φ '' S_r1 := ⟨XStar, hX_r1, rfl⟩
  have hbdd_sdr : BddAbove (φ '' S_sdr) := ⟨φ XStar, by rintro _ ⟨X, hX, rfl⟩; exact hmax hX⟩
  have hbdd_r1 : BddAbove (φ '' S_r1) :=
    hbdd_sdr.mono (Set.image_mono (s := S_r1) (t := S_sdr) fun _ hX ↦ ⟨hX.1, hX.2.2.1, hX.2.2.2⟩)
  refine le_antisymm (sSup_rankOne_le_sSup_sdr φ C hbdd_sdr ⟨XStar, hpsd, hrank, hdiag, hC⟩) ?_
  calc sSup (φ '' S_sdr)
      ≤ φ XStar := csSup_le hne_sdr (by rintro _ ⟨X, hX, rfl⟩; exact hmax hX)
    _ ≤ sSup (φ '' S_r1) := le_csSup hbdd_r1 hmem_r1

/-- Exactness of semidefinite relaxation (SDR) stated directly via attainment of the relaxed
supremum `φ XStar = sSup (φ '' S_sdr)` by a rank-one feasible matrix `XStar`. -/
theorem sSup_rankOne_eq_sSup_sdr_of_sSup_eq {n : Type*}
    (φ : Matrix n n ℂ → ℝ) (C : Matrix n n ℂ → Prop) (XStar : Matrix n n ℂ)
    (hbdd : BddAbove (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}))
    (hpsd : XStar.PosSemidef) (hrank : XStar.rank = 1)
    (hdiag : ∀ i, XStar i i = 1) (hC : C XStar)
    (hatt : φ XStar = sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X})) :
    sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ X.rank = 1 ∧ (∀ i, X i i = 1) ∧ C X}) =
      sSup (φ '' {X : Matrix n n ℂ | X.PosSemidef ∧ (∀ i, X i i = 1) ∧ C X}) := by
  refine sSup_rankOne_eq_sSup_sdr_of_rank_one_opt φ C XStar hpsd hrank hdiag hC fun X hX ↦ ?_
  rw [hatt]
  exact le_csSup hbdd ⟨X, hX, rfl⟩

end UnitModulusAndSDR

end PaperLib.Optimization
