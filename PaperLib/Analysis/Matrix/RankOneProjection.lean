module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.OperatorInterpolation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Rank-One Hermitian Compression and Positive Semidefinite Trace Dominance

This module develops the rank-one semidefinite relaxation (SDR) projection / compression operator
`Matrix.rankOneCompress V G = (((hermTraceInner G V)⁻¹ : ℝ) : ℂ) • (V * G * V)` on complex square
matrices `V, G : Matrix n n ℂ`, together with general trace monotonicity and trace-product bounds
for complex positive semidefinite matrices.

When `V` is positive semidefinite and `G = (c : ℂ) • vecMulVec h (star h)` (`c > 0`) is a
positively scaled rank-one Hermitian outer product, `rankOneCompress V G` is positive
semidefinite; moreover, whenever `hermTraceInner G V ≠ 0`, `rankOneCompress V G` has rank `1`,
is Loewner-dominated by `V` (`rankOneCompress V G ≤ V`, proved via Cauchy–Schwarz on
`CFC.sqrt V *ᵥ x` and `CFC.sqrt V *ᵥ h` in `EuclideanSpace ℂ n`), and preserves the trace pairing
`hermTraceInner G (rankOneCompress V G) = hermTraceInner G V`.

In the second part, we establish left and right Loewner monotonicity of `Matrix.hermTraceInner`
against PSD matrices, the spectral trace domination `B ≤ ((B.trace.re : ℝ) : ℂ) • 1`, the PSD
trace-product inequality `hermTraceInner A B ≤ A.trace.re * B.trace.re`, Gram factorization
`V = W * Wᴴ` via `CFC.sqrt V`, and the exact real-cast trace identity
`(A * B).trace = ((hermTraceInner A B : ℝ) : ℂ)` for Hermitian matrices. Finally, explicit `Fin 2`
witnesses demonstrate non-vacuity and sharpness at zero trace pairing.

## Main declarations

* `Matrix.rankOneCompress`, `Matrix.rankOneCompress_def`, `Matrix.rankOneCompress_zero_left`,
  `Matrix.rankOneCompress_zero_right`, `Matrix.rankOneCompress_smul_right`: rank-one compression
  operator, definitional unfolding, zero evaluation, and positive right-scaling invariance.
* `Matrix.mul_vecMulVec_mul_eq_vecMulVec_of_isHermitian`, `Matrix.rankOneCompress_vecMulVec_eq`,
  `Matrix.isHermitian_rankOneCompress`, `Matrix.posSemidef_rankOneCompress`,
  `Matrix.rank_rankOneCompress_eq_one`, `Matrix.posSemidef_sub_rankOneCompress`,
  `Matrix.rankOneCompress_le`, `Matrix.hermTraceInner_rankOneCompress_eq`: outer-product
  simplification, Hermiticity, positive semidefiniteness, rank-one attainment, Loewner dominance,
  and trace-pairing preservation.
* `Matrix.PosSemidef.hermTraceInner_mono_right`, `Matrix.PosSemidef.hermTraceInner_mono_left`,
  `Matrix.PosSemidef.le_ofReal_trace_re_smul_one`,
  `Matrix.PosSemidef.hermTraceInner_le_trace_mul_trace`,
  `Matrix.PosSemidef.exists_eq_mul_conjTranspose`,
  `Matrix.IsHermitian.trace_mul_eq_ofReal_hermTraceInner`: PSD trace monotonicity, trace-identity
  Loewner bound, trace-product bound, `W * Wᴴ` factorization, and Hermitian product trace cast.
* `Matrix.rankOneCompress_witness_fin_two`,
  `Matrix.rankOneCompress_zero_sharpness_witness_fin_two`: concrete `Fin 2` non-vacuity and
  zero-trace sharpness witnesses.

## References

* Thanh-Nha To, Trung Quang Pham, Dang Y Hoang, Hoang-Lai Pham, Tuan Anh Pham, *Max-Min Secrecy
  Rate Optimization for Secure ISAC Networks: Global Optimization and Low-Complexity Algorithm*,
  arXiv:2606.13582 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Rank-One Hermitian Compression -/

section RankOneCompress

variable {n : Type*} [Fintype n]

/-- Rank-one SDR projection / compression of `V` along `G`, defined by
`(((hermTraceInner G V)⁻¹ : ℝ) : ℂ) • (V * G * V)`. When `hermTraceInner G V = 0`, Lean's
totalized inverse `0⁻¹ = 0` yields `0`. -/
noncomputable def rankOneCompress (V G : Matrix n n ℂ) : Matrix n n ℂ :=
  (((hermTraceInner G V)⁻¹ : ℝ) : ℂ) • (V * G * V)

/-- Definitional formula for `Matrix.rankOneCompress`. -/
theorem rankOneCompress_def (V G : Matrix n n ℂ) :
    rankOneCompress V G = (((hermTraceInner G V)⁻¹ : ℝ) : ℂ) • (V * G * V) :=
  rfl

@[simp, grind =]
theorem rankOneCompress_zero_left (G : Matrix n n ℂ) :
    rankOneCompress 0 G = 0 := by
  simp [rankOneCompress_def]

@[simp, grind =]
theorem rankOneCompress_zero_right (V : Matrix n n ℂ) :
    rankOneCompress V 0 = 0 := by
  simp [rankOneCompress_def]

omit [Fintype n] in
private lemma ofReal_smul_eq_real_smul (r : ℝ) (M : Matrix n n ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

private lemma hermTraceInner_ofReal_smul_left (c : ℝ) (G V : Matrix n n ℂ) :
    hermTraceInner ((c : ℂ) • G) V = c * hermTraceInner G V := by
  rw [ofReal_smul_eq_real_smul, hermTraceInner_smul_left]

/-- Positive right-scaling invariance of `Matrix.rankOneCompress`: scaling `G` by a strictly
positive real constant leaves `rankOneCompress V G` unchanged. -/
theorem rankOneCompress_smul_right {V G : Matrix n n ℂ} {c : ℝ} (hc : 0 < c) :
    rankOneCompress V ((c : ℂ) • G) = rankOneCompress V G := by
  have hs : (c * hermTraceInner G V)⁻¹ * c = (hermTraceInner G V)⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  rw [rankOneCompress_def, rankOneCompress_def, hermTraceInner_ofReal_smul_left,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, hs]

/-- When `V` is Hermitian, conjugating a rank-one outer product `vecMulVec h (star h)` by `V`
equals the rank-one outer product `vecMulVec (V *ᵥ h) (star (V *ᵥ h))`. -/
theorem mul_vecMulVec_mul_eq_vecMulVec_of_isHermitian {V : Matrix n n ℂ} (hV : V.IsHermitian)
    (h : n → ℂ) :
    V * vecMulVec h (star h) * V = vecMulVec (V *ᵥ h) (star (V *ᵥ h)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec, hV.eq]

/-- Outer-product normal form of `rankOneCompress V G` when `V` is Hermitian and
`G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`. -/
theorem rankOneCompress_vecMulVec_eq {V G : Matrix n n ℂ} (hV : V.IsHermitian) {h : n → ℂ}
    {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h)) :
    rankOneCompress V G =
      (((hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℝ) : ℂ) •
        vecMulVec (V *ᵥ h) (star (V *ᵥ h)) := by
  rw [hG, rankOneCompress_smul_right hc, rankOneCompress_def,
    mul_vecMulVec_mul_eq_vecMulVec_of_isHermitian hV]

/-- `Matrix.rankOneCompress V G` is Hermitian whenever `V` and `G` are Hermitian. -/
theorem isHermitian_rankOneCompress {V G : Matrix n n ℂ} (hV : V.IsHermitian)
    (hG : G.IsHermitian) :
    (rankOneCompress V G).IsHermitian := by
  rw [rankOneCompress_def, ofReal_smul_eq_real_smul]
  refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
  simpa only [hV.eq] using
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_conjTranspose_mul_mul V hG)

/-- When `V` is positive semidefinite and `G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`,
`rankOneCompress V G` is positive semidefinite (including at `hermTraceInner G V = 0`). -/
theorem posSemidef_rankOneCompress {V G : Matrix n n ℂ} (hV : V.PosSemidef) {h : n → ℂ}
    {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h)) :
    (rankOneCompress V G).PosSemidef := by
  rw [rankOneCompress_vecMulVec_eq hV.isHermitian hc hG, ofReal_smul_eq_real_smul]
  have htr_nonneg : 0 ≤ hermTraceInner (vecMulVec h (star h)) V :=
    (posSemidef_vecMulVec_self_star h).hermTraceInner_nonneg hV
  exact (posSemidef_vecMulVec_self_star (V *ᵥ h)).smul (inv_nonneg.mpr htr_nonneg)

private lemma hermTraceInner_vecMulVec_self_star_eq_re_dotProduct (V : Matrix n n ℂ) (h : n → ℂ) :
    hermTraceInner (vecMulVec h (star h)) V = (star h ⬝ᵥ (V *ᵥ h)).re := by
  rw [hermTraceInner_def, trace_vecMulVec_mul]

private lemma star_dotProduct_mulVec_ofReal_re {V : Matrix n n ℂ} (hV : V.IsHermitian)
    (h : n → ℂ) :
    star h ⬝ᵥ (V *ᵥ h) = (((star h ⬝ᵥ (V *ᵥ h)).re : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (by simpa only [RCLike.star_def] using
    hV.star_dotProduct_mulVec_comm h h)).symm

private lemma hermTraceInner_vecMulVec_pos_of_ne_zero {V G : Matrix n n ℂ} (hV : V.PosSemidef)
    {h : n → ℂ} {c : ℝ} (hG : G = (c : ℂ) • vecMulVec h (star h))
    (hne : hermTraceInner G V ≠ 0) :
    0 < hermTraceInner (vecMulVec h (star h)) V := by
  have hnonneg : 0 ≤ hermTraceInner (vecMulVec h (star h)) V :=
    (posSemidef_vecMulVec_self_star h).hermTraceInner_nonneg hV
  have ht_ne : hermTraceInner (vecMulVec h (star h)) V ≠ 0 := by
    intro h0
    apply hne
    rw [hG, hermTraceInner_ofReal_smul_left, h0, mul_zero]
  exact hnonneg.lt_of_ne' ht_ne

private lemma rankOneCompress_eq_outer_scaled {V G : Matrix n n ℂ} (hV : V.PosSemidef)
    {h : n → ℂ} {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h)) :
    let s : ℝ := Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹
    let u : n → ℂ := (s : ℂ) • (V *ᵥ h)
    rankOneCompress V G = vecMulVec u (star u) := by
  intro s u
  have htr_nonneg : 0 ≤ hermTraceInner (vecMulVec h (star h)) V :=
    (posSemidef_vecMulVec_self_star h).hermTraceInner_nonneg hV
  have hinv_nonneg : 0 ≤ (hermTraceInner (vecMulVec h (star h)) V)⁻¹ := inv_nonneg.mpr htr_nonneg
  rw [rankOneCompress_vecMulVec_eq hV.isHermitian hc hG]
  ext i j
  simp only [u, s, Pi.smul_apply, Pi.star_apply, smul_eq_mul, vecMulVec_apply,
    RCLike.star_def, map_mul, Complex.conj_ofReal]
  have hsq :
      (Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ) *
        (Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ) =
      (((hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hinv_nonneg]
  calc
    (((hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℝ) : ℂ) *
        ((V *ᵥ h) i * starRingEnd ℂ ((V *ᵥ h) j))
        = ((Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ) *
            (Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ)) *
          ((V *ᵥ h) i * starRingEnd ℂ ((V *ᵥ h) j)) := by rw [hsq]
    _ = ((Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ) * (V *ᵥ h) i) *
          ((Real.sqrt (hermTraceInner (vecMulVec h (star h)) V)⁻¹ : ℂ) *
            starRingEnd ℂ ((V *ᵥ h) j)) := by ring

/-- When `V` is positive semidefinite, `G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`, and
`hermTraceInner G V ≠ 0`, `rankOneCompress V G` has exact rank `1`. -/
theorem rank_rankOneCompress_eq_one {V G : Matrix n n ℂ} (hV : V.PosSemidef) {h : n → ℂ}
    {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h))
    (hne : hermTraceInner G V ≠ 0) :
    (rankOneCompress V G).rank = 1 := by
  let t := hermTraceInner (vecMulVec h (star h)) V
  let s := Real.sqrt t⁻¹
  let u : n → ℂ := (s : ℂ) • (V *ᵥ h)
  have hcomp : rankOneCompress V G = vecMulVec u (star u) :=
    rankOneCompress_eq_outer_scaled hV hc hG
  rw [hcomp]
  refine le_antisymm (rank_vecMulVec_le u (star u)) ?_
  have ht_pos : 0 < t := hermTraceInner_vecMulVec_pos_of_ne_zero hV hG hne
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr ht_pos)
  have hVh_dot_ne : star h ⬝ᵥ (V *ᵥ h) ≠ 0 := by
    intro h0
    have hre : t = 0 := by
      rw [show t = hermTraceInner (vecMulVec h (star h)) V from rfl,
        hermTraceInner_vecMulVec_self_star_eq_re_dotProduct, h0, Complex.zero_re]
    exact ht_pos.ne' hre
  have hhu : star h ⬝ᵥ u ≠ 0 := by
    change star h ⬝ᵥ ((s : ℂ) • (V *ᵥ h)) ≠ 0
    rw [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') hVh_dot_ne
  have hu_ne : u ≠ 0 := fun hu0 ↦ hhu (by rw [hu0, dotProduct_zero])
  have hstar_dot_ne : star u ⬝ᵥ h ≠ 0 := by
    intro h0
    apply hhu
    have hconj : star (star u ⬝ᵥ h) = 0 := by rw [h0, star_zero]
    rwa [star_dotProduct, star_star] at hconj
  have hmulVec_ne : vecMulVec u (star u) *ᵥ h ≠ 0 := by
    rw [vecMulVec_mulVec]
    exact smul_ne_zero (by simpa using hstar_dot_ne) hu_ne
  by_contra hlt
  have hr0 : (vecMulVec u (star u)).rank = 0 := by omega
  have hbot : LinearMap.range (vecMulVec u (star u)).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin _).trans hr0)
  have hmem : vecMulVec u (star u) *ᵥ h ∈ LinearMap.range (vecMulVec u (star u)).mulVecLin :=
    ⟨h, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmulVec_ne hmem

/-- Loewner difference positivity: when `V` is positive semidefinite,
`G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`, and `hermTraceInner G V ≠ 0`, the matrix
`V - rankOneCompress V G` is positive semidefinite. -/
theorem posSemidef_sub_rankOneCompress {V G : Matrix n n ℂ} (hV : V.PosSemidef) {h : n → ℂ}
    {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h))
    (hne : hermTraceInner G V ≠ 0) :
    (V - rankOneCompress V G).PosSemidef := by
  classical
  let t := hermTraceInner (vecMulVec h (star h)) V
  have ht_pos : 0 < t := hermTraceInner_vecMulVec_pos_of_ne_zero hV hG hne
  have hHerm : (V - rankOneCompress V G).IsHermitian :=
    hV.isHermitian.sub (posSemidef_rankOneCompress hV hc hG).isHermitian
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  let R := CFC.sqrt V
  have hR : R.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg V)).isHermitian
  have hRR : R * R = V := CFC.sqrt_mul_sqrt_self V hV.nonneg
  let ξ : EuclideanSpace ℂ n := WithLp.toLp 2 (R *ᵥ x)
  let η : EuclideanSpace ℂ n := WithLp.toLp 2 (R *ᵥ h)
  have hinner_eq (a b : n → ℂ) :
      star (R *ᵥ a) ⬝ᵥ (R *ᵥ b) = star a ⬝ᵥ (V *ᵥ b) := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hR.eq, hRR, ← dotProduct_mulVec]
  have hinner_ξη : ⟪ξ, η⟫_ℂ = star x ⬝ᵥ (V *ᵥ h) := by
    simpa only [ξ, η, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, RCLike.star_def,
      dotProduct, mul_comm] using hinner_eq x h
  have hξ_inner : ⟪ξ, ξ⟫_ℂ = star x ⬝ᵥ (V *ᵥ x) := by
    simpa only [ξ, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, RCLike.star_def,
      dotProduct, mul_comm] using hinner_eq x x
  have hξ_norm : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ (V *ᵥ x) := by
    rw [← hξ_inner, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hη_inner : ⟪η, η⟫_ℂ = star h ⬝ᵥ (V *ᵥ h) := by
    simpa only [η, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, RCLike.star_def,
      dotProduct, mul_comm] using hinner_eq h h
  have hη_norm : ‖η‖ ^ 2 = t := by
    have h1 : ((‖η‖ ^ 2 : ℝ) : ℂ) = star h ⬝ᵥ (V *ᵥ h) := by
      rw [← hη_inner, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h2 : ‖η‖ ^ 2 = (star h ⬝ᵥ (V *ᵥ h)).re := by
      have := congrArg Complex.re h1
      simpa only [Complex.ofReal_re] using this
    rw [h2, ← hermTraceInner_vecMulVec_self_star_eq_re_dotProduct]
  have houter_quad :
      star x ⬝ᵥ (vecMulVec (V *ᵥ h) (star (V *ᵥ h)) *ᵥ x) =
        ((‖⟪ξ, η⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_comm]
    have hconj : star (V *ᵥ h) ⬝ᵥ x = starRingEnd ℂ ⟪ξ, η⟫_ℂ := by
      rw [hinner_ξη]
      simpa only [RCLike.star_def, star_star] using star_dotProduct (V *ᵥ h) x
    rw [← hinner_ξη, hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht_def : hermTraceInner (vecMulVec h (star h)) V = t := rfl
  have hquad :
      star x ⬝ᵥ ((V - rankOneCompress V G) *ᵥ x) =
        ((‖ξ‖ ^ 2 - t⁻¹ * ‖⟪ξ, η⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, dotProduct_sub, rankOneCompress_vecMulVec_eq hV.isHermitian hc hG,
      smul_mulVec, dotProduct_smul, smul_eq_mul, ht_def, ← hξ_norm, houter_quad]
    push_cast
    rfl
  rw [hquad, Complex.zero_le_real, sub_nonneg]
  have hcs : ‖⟪ξ, η⟫_ℂ‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖η‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm ξ η) 2
  rw [hη_norm] at hcs
  calc
    t⁻¹ * ‖⟪ξ, η⟫_ℂ‖ ^ 2 ≤ t⁻¹ * (‖ξ‖ ^ 2 * t) :=
      mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr ht_pos.le)
    _ = ‖ξ‖ ^ 2 := by
      rw [mul_left_comm, inv_mul_cancel₀ ht_pos.ne', mul_one]

/-- Loewner dominance: when `V` is positive semidefinite,
`G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`, and `hermTraceInner G V ≠ 0`,
`rankOneCompress V G ≤ V`. -/
theorem rankOneCompress_le {V G : Matrix n n ℂ} (hV : V.PosSemidef) {h : n → ℂ} {c : ℝ}
    (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h)) (hne : hermTraceInner G V ≠ 0) :
    rankOneCompress V G ≤ V :=
  Matrix.le_iff.mpr (posSemidef_sub_rankOneCompress hV hc hG hne)

/-- Trace-pairing preservation: when `V` is positive semidefinite,
`G = (c : ℂ) • vecMulVec h (star h)` with `0 < c`, and `hermTraceInner G V ≠ 0`,
`hermTraceInner G (rankOneCompress V G) = hermTraceInner G V`. -/
theorem hermTraceInner_rankOneCompress_eq {V G : Matrix n n ℂ} (hV : V.PosSemidef) {h : n → ℂ}
    {c : ℝ} (hc : 0 < c) (hG : G = (c : ℂ) • vecMulVec h (star h))
    (hne : hermTraceInner G V ≠ 0) :
    hermTraceInner G (rankOneCompress V G) = hermTraceInner G V := by
  let t := hermTraceInner (vecMulVec h (star h)) V
  have ht_pos : 0 < t := hermTraceInner_vecMulVec_pos_of_ne_zero hV hG hne
  have htr_outer :
      hermTraceInner (vecMulVec h (star h)) (vecMulVec (V *ᵥ h) (star (V *ᵥ h))) = t * t := by
    rw [hermTraceInner_def, trace_mul_vecMulVec, vecMulVec_mulVec, dotProduct_smul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    have h1 : star (V *ᵥ h) ⬝ᵥ h = (t : ℂ) := by
      have hre : star (V *ᵥ h) ⬝ᵥ h = star h ⬝ᵥ (V *ᵥ h) := by
        rw [star_mulVec, dotProduct_mulVec, hV.isHermitian.eq]
      rw [hre, star_dotProduct_mulVec_ofReal_re hV.isHermitian h,
        ← hermTraceInner_vecMulVec_self_star_eq_re_dotProduct]
    have h2 : star h ⬝ᵥ (V *ᵥ h) = (t : ℂ) := by
      rw [star_dotProduct_mulVec_ofReal_re hV.isHermitian h,
        ← hermTraceInner_vecMulVec_self_star_eq_re_dotProduct]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [rankOneCompress_vecMulVec_eq hV.isHermitian hc hG, hG,
    ofReal_smul_eq_real_smul, ofReal_smul_eq_real_smul,
    hermTraceInner_smul_left, hermTraceInner_smul_right, htr_outer, hermTraceInner_smul_left]
  change c * (t⁻¹ * (t * t)) = c * t
  rw [← mul_assoc t⁻¹ t t, inv_mul_cancel₀ ht_pos.ne', one_mul]

end RankOneCompress

/-! ### 2. PSD Trace Monotonicity and Product Bound -/

section TraceDominance

variable {n : Type*} [Fintype n]

/-- Right Loewner monotonicity of `Matrix.hermTraceInner` against a positive semidefinite
matrix `M`: if `A ≤ B`, then `hermTraceInner M A ≤ hermTraceInner M B`. -/
theorem PosSemidef.hermTraceInner_mono_right {M A B : Matrix n n ℂ} (hM : M.PosSemidef)
    (hAB : A ≤ B) :
    hermTraceInner M A ≤ hermTraceInner M B := by
  have hnonneg : 0 ≤ hermTraceInner M (B - A) :=
    hM.hermTraceInner_nonneg (Matrix.le_iff.mp hAB)
  rw [hermTraceInner_sub_right] at hnonneg
  linarith

/-- Left Loewner monotonicity of `Matrix.hermTraceInner` against a positive semidefinite
matrix `M`: if `A ≤ B`, then `hermTraceInner A M ≤ hermTraceInner B M`. -/
theorem PosSemidef.hermTraceInner_mono_left {M A B : Matrix n n ℂ} (hM : M.PosSemidef)
    (hAB : A ≤ B) :
    hermTraceInner A M ≤ hermTraceInner B M := by
  rw [hermTraceInner_comm A M, hermTraceInner_comm B M]
  exact hM.hermTraceInner_mono_right hAB

/-- Every complex positive semidefinite matrix `B` is Loewner-dominated by
`((B.trace.re : ℝ) : ℂ) • 1`. -/
theorem PosSemidef.le_ofReal_trace_re_smul_one [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.PosSemidef) :
    B ≤ ((B.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rw [Matrix.le_iff]
  let U := hB.isHermitian.eigenvectorUnitary
  have htr : B.trace.re = ∑ i : n, hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.trace_eq_sum_eigenvalues]
    rw [← RCLike.re_to_complex, map_sum]
    simp only [RCLike.ofReal_re]
  have heig_le (i : n) : hB.isHermitian.eigenvalues i ≤ B.trace.re := by
    rw [htr]
    exact Finset.single_le_sum (fun j _ ↦ hB.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdiag :
      diagonal (fun i : n ↦ ((B.trace.re - hB.isHermitian.eigenvalues i : ℝ) : ℂ)) =
        ((B.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
          diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hsub :
      ((B.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) - B =
        Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
          (diagonal fun i : n ↦ ((B.trace.re - hB.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hdiag, map_sub, map_smul, map_one, ← hB.isHermitian.spectral_theorem]
  rw [hsub, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
  have hD :
      (diagonal fun i : n ↦ ((B.trace.re - hB.isHermitian.eigenvalues i : ℝ) : ℂ)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun i ↦
      Iff.mpr RCLike.ofReal_nonneg (sub_nonneg.mpr (heig_le i))
  exact hD.mul_mul_conjTranspose_same (U : Matrix n n ℂ)

/-- Trace product bound for complex positive semidefinite matrices:
`hermTraceInner A B ≤ A.trace.re * B.trace.re`. -/
theorem PosSemidef.hermTraceInner_le_trace_mul_trace {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    hermTraceInner A B ≤ A.trace.re * B.trace.re := by
  classical
  have hle := hA.hermTraceInner_mono_right hB.le_ofReal_trace_re_smul_one
  have hsmul : ((B.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) = B.trace.re • (1 : Matrix n n ℂ) := by
    ext i j
    simp [Complex.real_smul]
  rw [hsmul, hermTraceInner_smul_right, hermTraceInner_def A 1, Matrix.mul_one, mul_comm] at hle
  exact hle

/-- Every complex positive semidefinite matrix `V` factors as `V = W * Wᴴ` (via `CFC.sqrt V`). -/
theorem PosSemidef.exists_eq_mul_conjTranspose {V : Matrix n n ℂ} (hV : V.PosSemidef) :
    ∃ W : Matrix n n ℂ, V = W * Wᴴ := by
  classical
  have hR : (CFC.sqrt V).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg V)).isHermitian
  refine ⟨CFC.sqrt V, ?_⟩
  rw [hR.eq, CFC.sqrt_mul_sqrt_self V hV.nonneg]

/-- For Hermitian matrices `A` and `B`, `(A * B).trace` is the real cast of
`hermTraceInner A B`. -/
theorem IsHermitian.trace_mul_eq_ofReal_hermTraceInner {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((hermTraceInner A B : ℝ) : ℂ) := by
  rw [hermTraceInner_def]
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  calc
    starRingEnd ℂ (A * B).trace = ((A * B)ᴴ).trace := (Matrix.trace_conjTranspose (A * B)).symm
    _ = (Bᴴ * Aᴴ).trace := by rw [conjTranspose_mul]
    _ = (B * A).trace := by rw [hA.eq, hB.eq]
    _ = (A * B).trace := Matrix.trace_mul_comm B A

end TraceDominance

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma fin_two_spd_posSemidef :
    (Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1)).PosSemidef := by
  let V : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1)
  have hHerm : V.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ (V *ᵥ x) =
        star (x 0 + x 1) * (x 0 + x 1) + star (x 0) * x 0 + star (x 1) * x 1 := by
    simp only [V, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
      RCLike.star_def, map_add]
    norm_num
    ring
  rw [hquad]
  exact add_nonneg (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
    (star_mul_self_nonneg _)

/-- Positive non-vacuity witness on `Fin 2`: compressing the full-rank SPD matrix
`V = Matrix.of (fun i j ↦ if i = j then 2 else 1)` against `G = vecMulVec ![1, 0] (star ![1, 0])`
produces a rank-`1` PSD matrix `rankOneCompress V G ≤ V` with `V.rank = 2` and preserved trace
pairing `hermTraceInner G (rankOneCompress V G) = hermTraceInner G V = 2`. -/
theorem rankOneCompress_witness_fin_two :
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1)
    let h : Fin 2 → ℂ := ![1, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec h (star h)
    V.PosSemidef ∧ V.rank = 2 ∧
      (rankOneCompress V G).PosSemidef ∧ (rankOneCompress V G).rank = 1 ∧
      rankOneCompress V G ≤ V ∧
      hermTraceInner G (rankOneCompress V G) = hermTraceInner G V ∧
      hermTraceInner G V = 2 := by
  intro V h G
  have hV : V.PosSemidef := fin_two_spd_posSemidef
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [V]
    norm_num
  have hVrank : V.rank = 2 := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  have hG : G = (1 : ℂ) • vecMulVec h (star h) := by
    rw [one_smul]
  have htr_val : hermTraceInner G V = 2 := by
    rw [hermTraceInner_def, trace_vecMulVec_mul]
    simp [h, V, dotProduct, mulVec, Fin.sum_univ_two]
  have hne : hermTraceInner G V ≠ 0 := by
    rw [htr_val]
    norm_num
  refine ⟨hV, hVrank, posSemidef_rankOneCompress hV zero_lt_one hG,
    rank_rankOneCompress_eq_one hV zero_lt_one hG hne,
    rankOneCompress_le hV zero_lt_one hG hne,
    hermTraceInner_rankOneCompress_eq hV zero_lt_one hG hne, htr_val⟩

/-- Sharpness witness at zero trace pairing on `Fin 2`: for `V = 0` and the nonzero rank-`1` PSD
matrix `G = vecMulVec ![1, 0] (star ![1, 0])`, one has `hermTraceInner G V = 0` and
`(rankOneCompress 0 G).rank = 0 ≠ 1`. -/
theorem rankOneCompress_zero_sharpness_witness_fin_two :
    let h : Fin 2 → ℂ := ![1, 0]
    let G : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec h (star h)
    G.PosSemidef ∧ G.rank = 1 ∧
      hermTraceInner G (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      (rankOneCompress (0 : Matrix (Fin 2) (Fin 2) ℂ) G).rank = 0 ∧
      (rankOneCompress (0 : Matrix (Fin 2) (Fin 2) ℂ) G).rank ≠ 1 := by
  intro h G
  have hG_psd : G.PosSemidef := posSemidef_vecMulVec_self_star h
  have hG_rank : G.rank = 1 := by
    refine le_antisymm (rank_vecMulVec_le h (star h)) ?_
    have hmul : G *ᵥ h ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [G, h, mulVec, dotProduct, Fin.sum_univ_two] at h00
    by_contra hlt
    have hr0 : G.rank = 0 := by omega
    have hbot : LinearMap.range G.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp ((Matrix.finrank_range_mulVecLin G).trans hr0)
    have hmem : G *ᵥ h ∈ LinearMap.range G.mulVecLin := ⟨h, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmul hmem
  have h0_rank : (rankOneCompress (0 : Matrix (Fin 2) (Fin 2) ℂ) G).rank = 0 := by
    rw [rankOneCompress_zero_left, rank_zero]
  refine ⟨hG_psd, hG_rank, hermTraceInner_zero_right G, h0_rank, ?_⟩
  omega

end Witnesses

end Matrix
