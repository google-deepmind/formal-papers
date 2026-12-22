module

public import PaperLib.Analysis.InnerProductSpace.EqualNormFrame

import Mathlib.Algebra.Order.Floor.Ring

/-!
# First-Order Sigma--Delta Quantization, Midrise Alphabets, and FUNTF Error Bounds

Midrise uniform scalar quantization alphabets, the canonical midrise quantizer, first-order
Sigma--Delta ($\Sigma\Delta$) quantization sequences, frame variation along permutations, finite
unit-norm tight frame (FUNTF) reconstruction constants, and the Benedetto--Powell--Yılmaz
summation-by-parts error bound for first-order $\Sigma\Delta$ quantization on finite-dimensional
real inner product spaces.

## Main definitions

- `PaperLib.InformationTheory.midriseAlphabet`, `PaperLib.InformationTheory.IsMidriseQuantizer`,
  `PaperLib.InformationTheory.canonicalMidriseQuantizer`:
  $2K$-level midrise quantization alphabet and canonical midrise scalar quantizer.
- `PaperLib.InformationTheory.sigmaDeltaState`, `PaperLib.InformationTheory.sigmaDeltaOutput`,
  `PaperLib.InformationTheory.frameVariation`, `PaperLib.InformationTheory.sigmaDeltaApprox`:
  first-order $\Sigma\Delta$ state/output iteration, frame variation along a permutation, and
  linear FUNTF reconstruction.

## Main results

- `PaperLib.FiniteFrame.IsTight.card_eq_mul_finrank`,
  `PaperLib.FiniteFrame.IsTight.card_pos_of_unitNorm`,
  `PaperLib.FiniteFrame.IsTight.const_eq_card_div_finrank_of_unitNorm`,
  `PaperLib.FiniteFrame.IsTight.sum_inner_smul_eq`,
  `PaperLib.FiniteFrame.IsTight.sum_inner_smul_of_unitNorm`,
  `PaperLib.FiniteFrame.IsTight.canonicalDual_eq_inv_smul`,
  `PaperLib.FiniteFrame.IsTight.canonicalDual_of_unitNorm`:
  frame constant `A = N / d`, canonical dual `Φ̃ i = (d / N) • Φ i`, and reconstruction laws for
  unit-norm tight frames.
- `PaperLib.InformationTheory.midrise_cell_bound`:
  nearest-point cell error bound `δ / 2` on `[-K * δ, K * δ]`.
- `PaperLib.InformationTheory.sigmaDeltaState_abs_le`,
  `PaperLib.InformationTheory.sigmaDeltaOutput_mem_midriseAlphabet`,
  `PaperLib.InformationTheory.sigmaDeltaApprox_error_le`:
  auxiliary state bound `|u_k| ≤ δ / 2` and the Benedetto--Powell--Yılmaz reconstruction error
  bound `‖x - x̄‖ ≤ (δ * d / (2 * N)) * (σ(F, p) + 1)`.

## References

- J. J. Benedetto and M. Fickus, *Finite normalized tight frames*, Adv. Comput. Math. **18**
  (2003), 357–385. DOI: `10.1023/a:1021323312367`.
- I. Daubechies and R. DeVore, *Approximating a bandlimited function using very coarsely quantized
  data: a family of stable sigma-delta modulators of arbitrary order*, Ann. of Math. **158**
  (2003), 679–710. DOI: `10.4007/annals.2003.158.679`.
- J. J. Benedetto, A. M. Powell, and Ö. Yılmaz, *Sigma-delta quantization and finite frames*,
  IEEE ICASSP (2004). DOI: `10.1109/icassp.2004.1326700`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003.
  DOI: `10.1007/978-0-8176-8224-8`.
- S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Birkhäuser, 2018.
  DOI: `10.1007/978-0-8176-4815-2`.
* Wojciech Czaja, Sanghoon Na, *Frame Quantization of Neural Networks*, arXiv:2404.08131 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open FiniteFrame
open scoped InnerProductSpace

namespace PaperLib.FiniteFrame

/-! ### Tight and Unit-Norm Tight Frame Reconstruction Identities -/

section TightFrameReconstruction

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- In any real inner product space, an `A`-tight finite frame `Φ : ι → E` satisfies
`∑ i, ⟪Φ i, x⟫_ℝ • Φ i = A • x` for every `x : E`. -/
theorem IsTight.sum_inner_smul_eq {A : ℝ} {Φ : ι → E} (hΦ : IsTight ℝ A Φ) (x : E) :
    ∑ i : ι, ⟪Φ i, x⟫_ℝ • Φ i = A • x := by
  let S : E →ₗ[ℝ] E := TauCeti.frameOperator ℝ Φ - A • LinearMap.id
  have hS_quad : ∀ u : E, ⟪S u, u⟫_ℝ = 0 := fun u ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, sub_eq_zero]
    rw [← RCLike.re_to_real (x := ⟪TauCeti.frameOperator ℝ Φ u, u⟫_ℝ),
      TauCeti.re_inner_frameOperator_apply_self]
    simpa [Real.norm_eq_abs, sq_abs] using hΦ.sum_norm_inner_sq u
  have hS_zero : ∀ u v : E, ⟪S u, v⟫_ℝ = 0 := fun u v ↦ by
    have hadd := hS_quad (u + v)
    have hS_symm : ⟪u, S v⟫_ℝ = ⟪S u, v⟫_ℝ := by
      simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      rw [TauCeti.isSymmetric_frameOperator Φ u v]
    have hS_symm' : ⟪S v, u⟫_ℝ = ⟪S u, v⟫_ℝ := by rw [real_inner_comm, hS_symm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hS_quad u, hS_quad v,
      hS_symm'] at hadd
    linarith
  have hxx : S x = 0 := inner_self_eq_zero.mp (hS_zero x (S x))
  have hsub := sub_eq_zero.mp hxx
  simpa [S, TauCeti.frameOperator_apply] using hsub

/-- Every `A`-tight finite frame `Φ : ι → E` in a real inner product space reconstructs every
`x : E` via `A⁻¹ • ∑ i, ⟪Φ i, x⟫_ℝ • Φ i = x`. -/
theorem IsTight.inv_smul_sum_inner_smul {A : ℝ} {Φ : ι → E} (hΦ : IsTight ℝ A Φ) (x : E) :
    A⁻¹ • ∑ i : ι, ⟪Φ i, x⟫_ℝ • Φ i = x := by
  rw [IsTight.sum_inner_smul_eq hΦ x, inv_smul_smul₀ hΦ.pos.ne']

end TightFrameReconstruction

section UnitNormTightConstant

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- **FUNTF trace-dimension law.** For any finite `A`-tight unit-norm frame `Φ : ι → E` in a
finite-dimensional inner product space over `𝕜`, `|ι| = A * finrank 𝕜 E`. -/
theorem IsTight.card_eq_mul_finrank {A : ℝ} {Φ : ι → E} (hΦ : IsTight 𝕜 A Φ)
    (hunit : ∀ i : ι, ‖Φ i‖ = 1) :
    (Fintype.card ι : ℝ) = A * (finrank 𝕜 E : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hΦ.pos
  let Ψ : ι → E := fun i ↦ (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Φ i
  have hΨ_parseval : IsParseval 𝕜 Ψ := fun x ↦ by
    have hterm : ∀ i : ι, ‖⟪Ψ i, x⟫_𝕜‖ ^ 2 = A⁻¹ * ‖⟪Φ i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
      rw [show Ψ i = (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Φ i from rfl, inner_smul_left,
        RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow, inv_pow, Real.sq_sqrt hΦ.pos.le]
    simp_rw [hterm, ← Finset.mul_sum, hΦ.sum_norm_inner_sq x]
    rw [← mul_assoc, inv_mul_cancel₀ hΦ.pos.ne', one_mul]
  have hΨ_norm_sq : ∀ i : ι, ‖Ψ i‖ ^ 2 = A⁻¹ := fun i ↦ by
    rw [show Ψ i = (((Real.sqrt A)⁻¹ : ℝ) : 𝕜) • Φ i from rfl, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (inv_pos.mpr hsqrt_pos), hunit i, mul_one, inv_pow, Real.sq_sqrt hΦ.pos.le]
  have htrace := hΨ_parseval.sum_norm_sq_eq_finrank
  simp_rw [hΨ_norm_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htrace
  calc
    (Fintype.card ι : ℝ) = (Fintype.card ι : ℝ) * A⁻¹ * A := by field_simp [hΦ.pos.ne']
    _ = (finrank 𝕜 E : ℝ) * A := by rw [htrace]
    _ = A * (finrank 𝕜 E : ℝ) := mul_comm _ _

/-- Any finite `A`-tight unit-norm frame in a positive-dimensional space has `0 < Fintype.card ι`.
-/
theorem IsTight.card_pos_of_unitNorm {A : ℝ} {Φ : ι → E} (hΦ : IsTight 𝕜 A Φ)
    (hunit : ∀ i : ι, ‖Φ i‖ = 1) (hd : 0 < finrank 𝕜 E) :
    0 < Fintype.card ι := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    rw [IsTight.card_eq_mul_finrank hΦ hunit]
    exact mul_pos hΦ.pos (Nat.cast_pos.mpr hd)
  exact_mod_cast hcard

/-- In a positive-dimensional finite-dimensional inner product space, an `A`-tight unit-norm frame
has frame constant `A = Fintype.card ι / finrank 𝕜 E`. -/
theorem IsTight.const_eq_card_div_finrank_of_unitNorm {A : ℝ} {Φ : ι → E} (hΦ : IsTight 𝕜 A Φ)
    (hunit : ∀ i : ι, ‖Φ i‖ = 1) (hd : 0 < finrank 𝕜 E) :
    A = (Fintype.card ι : ℝ) / (finrank 𝕜 E : ℝ) := by
  have hd_pos : (0 : ℝ) < (finrank 𝕜 E : ℝ) := Nat.cast_pos.mpr hd
  exact (eq_div_iff hd_pos.ne').mpr (IsTight.card_eq_mul_finrank hΦ hunit).symm

end UnitNormTightConstant

section RealUnitNormTightDual

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

/-- In a finite-dimensional real inner product space, the canonical dual of an `A`-tight frame `Φ`
is `A⁻¹ • Φ i`. -/
theorem IsTight.canonicalDual_eq_inv_smul {A : ℝ} {Φ : ι → E} (hΦ : IsTight ℝ A Φ) (i : ι) :
    canonicalDual ℝ Φ i = A⁻¹ • Φ i := by
  have hS : frameOp ℝ Φ = A • (1 : E →L[ℝ] E) :=
    (isTight_iff_frameOp_eq_smul_one.mp hΦ).2
  have hsa : IsSelfAdjoint (frameOp ℝ Φ) := isSelfAdjoint_frameOp Φ
  have happ : frameOp ℝ Φ (Φ i) = A • Φ i := by
    rw [hS, smul_apply, one_apply_eq_self]
  have hinv := ContinuousLinearMap.invSqrt_apply_of_apply_eq_smul hsa happ
  rw [canonicalDual_apply, ContinuousLinearMap.comp_apply, hinv, map_smul, hinv, smul_smul]
  change ((Real.sqrt A)⁻¹ * (Real.sqrt A)⁻¹) • Φ i = A⁻¹ • Φ i
  rw [← mul_inv, ← sq, Real.sq_sqrt hΦ.pos.le]

/-- In a positive-dimensional finite-dimensional real inner product space, the canonical dual of a
unit-norm tight frame `Φ` is `(finrank ℝ E / Fintype.card ι) • Φ i`. -/
theorem IsTight.canonicalDual_of_unitNorm {A : ℝ} {Φ : ι → E} (hΦ : IsTight ℝ A Φ)
    (hunit : ∀ i : ι, ‖Φ i‖ = 1) (hd : 0 < finrank ℝ E) (i : ι) :
    canonicalDual ℝ Φ i = ((finrank ℝ E : ℝ) / (Fintype.card ι : ℝ)) • Φ i := by
  rw [IsTight.canonicalDual_eq_inv_smul hΦ i,
    IsTight.const_eq_card_div_finrank_of_unitNorm hΦ hunit hd, inv_div]

/-- In a positive-dimensional finite-dimensional real inner product space, any unit-norm tight
frame `Φ` satisfies `((finrank ℝ E : ℝ) / (Fintype.card ι : ℝ)) • ∑ i, ⟪Φ i, x⟫_ℝ • Φ i = x`. -/
theorem IsTight.sum_inner_smul_of_unitNorm {A : ℝ} {Φ : ι → E} (hΦ : IsTight ℝ A Φ)
    (hunit : ∀ i : ι, ‖Φ i‖ = 1) (hd : 0 < finrank ℝ E) (x : E) :
    ((finrank ℝ E : ℝ) / (Fintype.card ι : ℝ)) • ∑ i : ι, ⟪Φ i, x⟫_ℝ • Φ i = x := by
  rw [← inv_div (Fintype.card ι : ℝ) (finrank ℝ E : ℝ),
    ← IsTight.const_eq_card_div_finrank_of_unitNorm hΦ hunit hd]
  exact IsTight.inv_smul_sum_inner_smul hΦ x

end RealUnitNormTightDual

end PaperLib.FiniteFrame

namespace PaperLib.InformationTheory

/-! ### Midrise Quantization Alphabets and Quantizers -/

section Midrise

/-- The `2K`-level midrise quantization alphabet with step size `δ`:
`A_K^δ = {(-K + 1/2 + j) * δ : 0 ≤ j < 2 * K}`. -/
def midriseAlphabet (K : ℕ) (δ : ℝ) : Set ℝ :=
  { q : ℝ | ∃ j : Fin (2 * K), q = (-(K : ℝ) + 1 / 2 + (j : ℝ)) * δ }

/-- Definitional equation for `PaperLib.InformationTheory.midriseAlphabet`. -/
theorem midriseAlphabet_def (K : ℕ) (δ : ℝ) :
    midriseAlphabet K δ =
      { q : ℝ | ∃ j : Fin (2 * K), q = (-(K : ℝ) + 1 / 2 + (j : ℝ)) * δ } := by rfl

/-- Membership characterization for `PaperLib.InformationTheory.midriseAlphabet`. -/
@[grind =]
theorem mem_midriseAlphabet_iff {K : ℕ} {δ q : ℝ} :
    q ∈ midriseAlphabet K δ ↔ ∃ j : Fin (2 * K), q = (-(K : ℝ) + 1 / 2 + (j : ℝ)) * δ :=
  Iff.rfl

/-- For `K = 0`, the midrise alphabet is empty. -/
@[simp]
theorem midriseAlphabet_zero (δ : ℝ) : midriseAlphabet 0 δ = ∅ := by
  ext q
  simp [mem_midriseAlphabet_iff]

/-- For `K = 1` (1-bit quantization), the midrise alphabet is `{-(δ / 2), δ / 2}`. -/
@[simp]
theorem midriseAlphabet_one (δ : ℝ) : midriseAlphabet 1 δ = {-(δ / 2), δ / 2} := by
  ext q
  simp only [mem_midriseAlphabet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left; norm_num; ring
    · right; norm_num; ring
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num; ring⟩
    · exact ⟨1, by norm_num; ring⟩

/-- A scalar quantizer `Q : ℝ → ℝ` is a `2K`-level midrise uniform scalar quantizer with step size
`δ` if every output lies in `midriseAlphabet K δ` and achieves minimum distance to
`midriseAlphabet K δ`. -/
def IsMidriseQuantizer (K : ℕ) (δ : ℝ) (Q : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, Q u ∈ midriseAlphabet K δ) ∧
    ∀ u : ℝ, ∀ q ∈ midriseAlphabet K δ, |u - Q u| ≤ |u - q|

/-- Definitional equation for `PaperLib.InformationTheory.IsMidriseQuantizer`. -/
theorem isMidriseQuantizer_def (K : ℕ) (δ : ℝ) (Q : ℝ → ℝ) :
    IsMidriseQuantizer K δ Q =
      ((∀ u : ℝ, Q u ∈ midriseAlphabet K δ) ∧
        ∀ u : ℝ, ∀ q ∈ midriseAlphabet K δ, |u - Q u| ≤ |u - q|) := by rfl

/-- Characterization of `PaperLib.InformationTheory.IsMidriseQuantizer`. -/
@[grind =]
theorem isMidriseQuantizer_iff {K : ℕ} {δ : ℝ} {Q : ℝ → ℝ} :
    IsMidriseQuantizer K δ Q ↔
      (∀ u : ℝ, Q u ∈ midriseAlphabet K δ) ∧
        ∀ u : ℝ, ∀ q ∈ midriseAlphabet K δ, |u - Q u| ≤ |u - q| := Iff.rfl

/-- Every output of a midrise quantizer lies in `midriseAlphabet K δ`. -/
theorem IsMidriseQuantizer.map_mem {K : ℕ} {δ : ℝ} {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) (u : ℝ) : Q u ∈ midriseAlphabet K δ :=
  hQ.1 u

/-- Every midrise quantizer attains minimal Euclidean distance to `midriseAlphabet K δ`. -/
theorem IsMidriseQuantizer.dist_le {K : ℕ} {δ : ℝ} {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) (u : ℝ) {q : ℝ} (hq : q ∈ midriseAlphabet K δ) :
    |u - Q u| ≤ |u - q| :=
  hQ.2 u q hq

/-- Any `2K`-level midrise quantizer forces `1 ≤ K`. -/
theorem IsMidriseQuantizer.one_le {K : ℕ} {δ : ℝ} {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) : 1 ≤ K := by
  obtain ⟨j, _⟩ := (mem_midriseAlphabet_iff.mp (hQ.map_mem 0))
  have hpos : 0 < 2 * K := j.pos
  omega

private lemma midrise_nearest_bin_error {K : ℕ} (hK : 1 ≤ K) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ (2 * K : ℝ)) :
    let j0 : ℕ := min (2 * K - 1) (Int.toNat ⌊t⌋)
    |t - ((j0 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  intro j0
  by_cases htop : t = (2 * K : ℝ)
  · have hfl : Int.toNat ⌊t⌋ = 2 * K := by
      rw [htop]
      have : (2 * K : ℝ) = ((2 * K : ℕ) : ℝ) := by norm_num
      rw [this, Int.floor_natCast]
      exact Int.toNat_natCast (2 * K)
    have hj0 : j0 = 2 * K - 1 := by simp [j0, hfl]
    rw [hj0, htop]
    have hK1 : ((2 * K - 1 : ℕ) : ℝ) = (2 * K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hK1, show (2 * (K : ℝ) - ((2 * (K : ℝ) - 1) + 1 / 2)) = 1 / 2 by ring]
    norm_num
  · have ht_lt : t < (2 * K : ℝ) := lt_of_le_of_ne ht1 htop
    have hfl_nn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr ht0
    have hfl_lt : ⌊t⌋ < (2 * K : ℤ) := by
      rw [← Int.cast_lt (R := ℝ)]
      exact (Int.floor_le t).trans_lt (by exact_mod_cast ht_lt)
    have hnat_le : Int.toNat ⌊t⌋ ≤ 2 * K - 1 := by omega
    have hj0 : j0 = Int.toNat ⌊t⌋ := min_eq_right hnat_le
    have hcast : (j0 : ℝ) = (⌊t⌋ : ℝ) := by
      rw [hj0]
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hlo : (j0 : ℝ) ≤ t := hcast ▸ Int.floor_le t
    have hhi : t < (j0 : ℝ) + 1 := hcast ▸ Int.lt_floor_add_one t
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Midrise cell error bound.** For any `2K`-level midrise uniform scalar quantizer `Q` with step
size `δ > 0`, every `u` with `|u| ≤ K * δ` satisfies `|u - Q u| ≤ δ / 2`. -/
theorem midrise_cell_bound {K : ℕ} {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) {u : ℝ} (hu : |u| ≤ K * δ) :
    |u - Q u| ≤ δ / 2 := by
  have hK : 1 ≤ K := hQ.one_le
  set t : ℝ := u / δ + (K : ℝ)
  have hu_bounds : -(K : ℝ) * δ ≤ u ∧ u ≤ (K : ℝ) * δ := by
    have h := abs_le.mp hu
    exact ⟨by linarith [h.1], h.2⟩
  have ht0 : 0 ≤ t := by
    have hdiv : -(K : ℝ) ≤ u / δ := (le_div_iff₀ hδ).mpr hu_bounds.1
    linarith
  have ht1 : t ≤ (2 * K : ℝ) := by
    have hdiv : u / δ ≤ (K : ℝ) := (div_le_iff₀ hδ).mpr hu_bounds.2
    linarith
  let j0 : ℕ := min (2 * K - 1) (Int.toNat ⌊t⌋)
  have hj0_lt : j0 < 2 * K := by
    change min (2 * K - 1) (Int.toNat ⌊t⌋) < 2 * K
    omega
  let j : Fin (2 * K) := ⟨j0, hj0_lt⟩
  let q : ℝ := (-(K : ℝ) + 1 / 2 + (j : ℝ)) * δ
  have hq_mem : q ∈ midriseAlphabet K δ := mem_midriseAlphabet_iff.mpr ⟨j, rfl⟩
  have herr_t : |t - ((j0 : ℝ) + 1 / 2)| ≤ 1 / 2 := midrise_nearest_bin_error hK ht0 ht1
  have hsub_eq : u - q = δ * (t - ((j0 : ℝ) + 1 / 2)) := by
    simp only [q, j, t]
    field_simp [hδ.ne']
    ring
  have hq_le : |u - q| ≤ δ / 2 := by
    rw [hsub_eq, abs_mul, abs_of_pos hδ]
    linarith [mul_le_mul_of_nonneg_left herr_t hδ.le]
  exact (hQ.dist_le u hq_mem).trans hq_le

/-- Canonical `2K`-level midrise uniform scalar quantizer with step size `δ`, mapping `u` to the
nearest bin center `( -K + 1/2 + j ) * δ` (clamped at the endpoints `j = 0` and `j = 2K - 1`). -/
def canonicalMidriseQuantizer (K : ℕ) (δ : ℝ) (u : ℝ) : ℝ :=
  let j0 : ℕ := min (2 * K - 1) (Int.toNat ⌊u / δ + (K : ℝ)⌋)
  (-(K : ℝ) + 1 / 2 + (j0 : ℝ)) * δ

/-- Definitional equation for `PaperLib.InformationTheory.canonicalMidriseQuantizer`. -/
theorem canonicalMidriseQuantizer_def (K : ℕ) (δ u : ℝ) :
    canonicalMidriseQuantizer K δ u =
      (-(K : ℝ) + 1 / 2 + ((min (2 * K - 1) (Int.toNat ⌊u / δ + (K : ℝ)⌋) : ℕ) : ℝ)) * δ := by
  rfl

/-- Every value of `canonicalMidriseQuantizer K δ` belongs to `midriseAlphabet K δ` when
`1 ≤ K`. -/
theorem canonicalMidriseQuantizer_mem {K : ℕ} (hK : 1 ≤ K) (δ u : ℝ) :
    canonicalMidriseQuantizer K δ u ∈ midriseAlphabet K δ := by
  let j0 : ℕ := min (2 * K - 1) (Int.toNat ⌊u / δ + (K : ℝ)⌋)
  have hj0 : j0 < 2 * K := by
    change min (2 * K - 1) (Int.toNat ⌊u / δ + (K : ℝ)⌋) < 2 * K
    omega
  exact mem_midriseAlphabet_iff.mpr ⟨⟨j0, hj0⟩, rfl⟩

/-- When `1 ≤ K` and `0 < δ`, `canonicalMidriseQuantizer K δ` is a `2K`-level midrise uniform
scalar quantizer with step size `δ`. -/
theorem isMidriseQuantizer_canonicalMidriseQuantizer {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    IsMidriseQuantizer K δ (canonicalMidriseQuantizer K δ) := by
  refine ⟨fun u ↦ canonicalMidriseQuantizer_mem hK δ u, fun u q hq ↦ ?_⟩
  obtain ⟨j', rfl⟩ := mem_midriseAlphabet_iff.mp hq
  set t : ℝ := u / δ + (K : ℝ)
  let j0 : ℕ := min (2 * K - 1) (Int.toNat ⌊t⌋)
  have hdiff0 : u - canonicalMidriseQuantizer K δ u = δ * (t - ((j0 : ℝ) + 1 / 2)) := by
    rw [canonicalMidriseQuantizer_def]
    simp only [t, j0]
    field_simp [hδ.ne']
    ring
  have hdiff' : u - (-(K : ℝ) + 1 / 2 + (j' : ℝ)) * δ = δ * (t - ((j' : ℝ) + 1 / 2)) := by
    simp only [t]
    field_simp [hδ.ne']
    ring
  rw [hdiff0, hdiff', abs_mul, abs_mul, abs_of_pos hδ]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  by_cases hlt0 : t ≤ 0
  · have hfl : ⌊t⌋ ≤ 0 := Int.floor_nonpos hlt0
    have hnat : Int.toNat ⌊t⌋ = 0 := Int.toNat_of_nonpos hfl
    have hj0_zero : j0 = 0 := by simp [j0, hnat]
    rw [hj0_zero, Nat.cast_zero, zero_add]
    have hj'_nn : (0 : ℝ) ≤ (j' : ℝ) := Nat.cast_nonneg _
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hj'_nn])]
    linarith [hj'_nn]
  · push Not at hlt0
    by_cases hgt : (2 * K : ℝ) ≤ t
    · have hfl : (2 * K : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by exact_mod_cast hgt)
      have hj0_top : j0 = 2 * K - 1 := by simp [j0]; omega
      rw [hj0_top]
      have hcast : ((2 * K - 1 : ℕ) : ℝ) = (2 * K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hj'_le : (j' : ℝ) ≤ (2 * K : ℝ) - 1 := by
        have hlt : j'.val < 2 * K := j'.isLt
        have : (j'.val : ℝ) ≤ ((2 * K - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j'.val ≤ 2 * K - 1)
        linarith
      rw [hcast]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · push Not at hgt
      have herr0 : |t - ((j0 : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        midrise_nearest_bin_error hK hlt0.le hgt.le
      have hfl_nn : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr hlt0.le
      have hfl_lt : ⌊t⌋ < (2 * K : ℤ) := by
        rw [← Int.cast_lt (R := ℝ)]
        exact (Int.floor_le t).trans_lt (by exact_mod_cast hgt)
      have hj0_eq : j0 = Int.toNat ⌊t⌋ := min_eq_right (by omega)
      have hcast : (j0 : ℝ) = (⌊t⌋ : ℝ) := by
        rw [hj0_eq]
        exact_mod_cast Int.toNat_of_nonneg hfl_nn
      have hlo : (j0 : ℝ) ≤ t := hcast ▸ Int.floor_le t
      have hhi : t < (j0 : ℝ) + 1 := hcast ▸ Int.lt_floor_add_one t
      rcases lt_trichotomy (j' : ℕ) j0 with hlt | heq | hgt'
      · have hj'_le : (j' : ℝ) ≤ (j0 : ℝ) - 1 := by
          have : (j' : ℝ) + 1 ≤ (j0 : ℝ) := by exact_mod_cast hlt
          linarith
        have hpos : 0 ≤ t - ((j' : ℝ) + 1 / 2) := by linarith
        rw [abs_of_nonneg hpos]
        linarith
      · rw [heq]
      · have hj'_ge : (j0 : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hgt'
        have hnonpos : t - ((j' : ℝ) + 1 / 2) ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos]
        linarith

end Midrise

/-! ### First-Order Sigma--Delta Quantization and Benedetto--Powell--Yılmaz Error Bound -/

section SigmaDelta

/-- Auxiliary state sequence `u₀, u₁, ..., u_N` of first-order $\Sigma\Delta$ quantization with
scalar quantizer `Q`, permutation `p`, and input sequence `x : Fin N → ℝ` (`u₀ = 0`, and
`u_{k+1} = u_k + x_{p(k)} - Q(u_k + x_{p(k)})` for `k < N`). -/
def sigmaDeltaState {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k < N then
      let prev := sigmaDeltaState Q p x k
      prev + x (p ⟨k, hk⟩) - Q (prev + x (p ⟨k, hk⟩))
    else
      sigmaDeltaState Q p x k

@[simp, grind =]
theorem sigmaDeltaState_zero {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    sigmaDeltaState Q p x 0 = 0 := by rfl

/-- Quantized output sequence `q_k = Q(u_k + x_{p(k)})` of first-order $\Sigma\Delta$
quantization. -/
def sigmaDeltaOutput {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (k : Fin N) : ℝ :=
  Q (sigmaDeltaState Q p x k.val + x (p k))

/-- Definitional equation for `PaperLib.InformationTheory.sigmaDeltaOutput`. -/
theorem sigmaDeltaOutput_def {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (k : Fin N) :
    sigmaDeltaOutput Q p x k = Q (sigmaDeltaState Q p x k.val + x (p k)) := by rfl

/-- State update identity `u_{k+1} = u_k + x_{p(k)} - q_k` for `k : Fin N`. -/
@[simp, grind =]
theorem sigmaDeltaState_succ {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (k : Fin N) :
    sigmaDeltaState Q p x (k.val + 1) =
      sigmaDeltaState Q p x k.val + x (p k) - sigmaDeltaOutput Q p x k := by
  dsimp only [sigmaDeltaState]
  simp only [k.isLt, ↓reduceDIte, sigmaDeltaOutput_def]

/-- Difference identity `x_{p(k)} - q_k = u_{k+1} - u_k` for first-order $\Sigma\Delta$
quantization. -/
theorem input_sub_sigmaDeltaOutput_eq {N : ℕ} (Q : ℝ → ℝ) (p : Equiv.Perm (Fin N))
    (x : Fin N → ℝ) (k : Fin N) :
    x (p k) - sigmaDeltaOutput Q p x k =
      sigmaDeltaState Q p x (k.val + 1) - sigmaDeltaState Q p x k.val := by
  rw [sigmaDeltaState_succ]
  ring

/-- Every quantized output `sigmaDeltaOutput Q p x k` belongs to `midriseAlphabet K δ` whenever `Q`
is a `2K`-level midrise quantizer with step size `δ`. -/
theorem sigmaDeltaOutput_mem_midriseAlphabet {K N : ℕ} {δ : ℝ} {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) (p : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (k : Fin N) :
    sigmaDeltaOutput Q p x k ∈ midriseAlphabet K δ :=
  hQ.map_mem _

/-- **State boundedness.** If `Q` is a `2K`-level midrise quantizer with step size `δ > 0` and
every input satisfies `|x_i| ≤ (K - 1/2) * δ`, then every $\Sigma\Delta$ state satisfies
`|sigmaDeltaState Q p x k| ≤ δ / 2`. -/
theorem sigmaDeltaState_abs_le {K N : ℕ} {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ}
    (hQ : IsMidriseQuantizer K δ Q) (p : Equiv.Perm (Fin N)) {x : Fin N → ℝ}
    (hx : ∀ i : Fin N, |x i| ≤ ((K : ℝ) - 1 / 2) * δ) (k : ℕ) :
    |sigmaDeltaState Q p x k| ≤ δ / 2 := by
  induction k with
  | zero =>
    rw [sigmaDeltaState_zero, abs_zero]
    linarith
  | succ k ih =>
    by_cases hk : k < N
    · let kf : Fin N := ⟨k, hk⟩
      have hstep : sigmaDeltaState Q p x (k + 1) =
          (sigmaDeltaState Q p x k + x (p kf)) - Q (sigmaDeltaState Q p x k + x (p kf)) := by
        simpa [kf, sigmaDeltaOutput_def] using sigmaDeltaState_succ Q p x kf
      have harg : |sigmaDeltaState Q p x k + x (p kf)| ≤ (K : ℝ) * δ := by
        calc
          |sigmaDeltaState Q p x k + x (p kf)|
              ≤ |sigmaDeltaState Q p x k| + |x (p kf)| := abs_add_le _ _
          _ ≤ δ / 2 + ((K : ℝ) - 1 / 2) * δ := add_le_add ih (hx (p kf))
          _ = (K : ℝ) * δ := by ring
      rw [hstep]
      exact midrise_cell_bound hδ hQ harg
    · simp only [sigmaDeltaState, hk, ↓reduceDIte]
      exact ih

/-- **Frame variation** `σ(F, p) = ∑ k=0..N-2, ‖F (p k) - F (p (k+1))‖` of a finite family
`F : Fin N → E` along permutation `p : Equiv.Perm (Fin N)`. -/
def frameVariation {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (F : Fin N → E) (p : Equiv.Perm (Fin N)) : ℝ :=
  ∑ k : Fin (N - 1), ‖F (p ⟨k.val, by omega⟩) - F (p ⟨k.val + 1, by omega⟩)‖

/-- Definitional equation for `PaperLib.InformationTheory.frameVariation`. -/
theorem frameVariation_def {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (F : Fin N → E) (p : Equiv.Perm (Fin N)) :
    frameVariation F p =
      ∑ k : Fin (N - 1), ‖F (p ⟨k.val, by omega⟩) - F (p ⟨k.val + 1, by omega⟩)‖ := by rfl

/-- Frame variation is nonnegative. -/
theorem frameVariation_nonneg {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (F : Fin N → E) (p : Equiv.Perm (Fin N)) :
    0 ≤ frameVariation F p :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Frame variation vanishes when `N ≤ 1`. -/
theorem frameVariation_eq_zero_of_le_one {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (hN : N ≤ 1) (F : Fin N → E) (p : Equiv.Perm (Fin N)) :
    frameVariation F p = 0 := by
  have hsub : N - 1 = 0 := by omega
  simp [frameVariation_def, hsub]

/-- First-order $\Sigma\Delta$ quantized frame reconstruction
`x̄ = (d / N) • ∑ k, q_k • F (p k)` for a finite family `F : Fin N → E` in a real inner product
space `E` of dimension `d = finrank ℝ E`. -/
def sigmaDeltaApprox {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (F : Fin N → E) (p : Equiv.Perm (Fin N)) (Q : ℝ → ℝ) (x : E) : E :=
  let coeff : Fin N → ℝ := fun i ↦ ⟪x, F i⟫_ℝ
  ((finrank ℝ E : ℝ) / (N : ℝ)) •
    ∑ k : Fin N, sigmaDeltaOutput Q p coeff k • F (p k)

/-- Definitional equation for `PaperLib.InformationTheory.sigmaDeltaApprox`. -/
theorem sigmaDeltaApprox_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (F : Fin N → E) (p : Equiv.Perm (Fin N)) (Q : ℝ → ℝ) (x : E) :
    sigmaDeltaApprox F p Q x =
      ((finrank ℝ E : ℝ) / (N : ℝ)) •
        ∑ k : Fin N, sigmaDeltaOutput Q p (fun i ↦ ⟪x, F i⟫_ℝ) k • F (p k) := by
  rfl

/-- Summation by parts on `Fin (n + 1)` with initial state `u 0 = 0`. -/
private lemma sum_sub_smul_eq_summation_by_parts {E : Type*} [NormedAddCommGroup E]
    [Module ℝ E] (u : ℕ → ℝ) (hu0 : u 0 = 0) :
    ∀ (n : ℕ) (v : Fin (n + 1) → E),
      ∑ k : Fin (n + 1), (u (k.val + 1) - u k.val) • v k =
        u (n + 1) • v (Fin.last n) +
          ∑ k : Fin n, u (k.val + 1) • (v k.castSucc - v k.succ)
  | 0, v => by
    simp [hu0]
  | n + 1, v => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc]
    rw [sum_sub_smul_eq_summation_by_parts u hu0 n (fun k ↦ v k.castSucc)]
    have hsplit : ∑ k : Fin (n + 1), u (k.val + 1) • (v k.castSucc - v k.succ) =
        (∑ k : Fin n, u (k.val + 1) • (v k.castSucc.castSucc - v k.succ.castSucc)) +
          u (n + 1) • (v (Fin.last n).castSucc - v (Fin.last n).succ) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.val_castSucc, Fin.val_last]
      congr 1
    rw [hsplit]
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
    simp only [Fin.val_last, hlast, smul_sub, sub_smul]
    abel

/-- **Summation-by-parts residual formula.** Under a finite unit-norm tight frame `F : Fin N → E`
with `N ≥ 1` (`0 < d = finrank ℝ E`), the error `x - sigmaDeltaApprox F p Q x` equals the
scaled summation-by-parts sum of `(u_{k+1} - u_k) • F (p k)`. -/
theorem sub_sigmaDeltaApprox_eq_summation_by_parts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {A : ℝ}
    {F : Fin (n + 1) → E} (hF : IsTight ℝ A F) (hunit : ∀ i, ‖F i‖ = 1)
    (hd : 0 < finrank ℝ E) (p : Equiv.Perm (Fin (n + 1))) (Q : ℝ → ℝ) (x : E) :
    let u := sigmaDeltaState Q p (fun i ↦ ⟪x, F i⟫_ℝ)
    x - sigmaDeltaApprox F p Q x =
      ((finrank ℝ E : ℝ) / ((n + 1 : ℕ) : ℝ)) •
        (u (n + 1) • F (p (Fin.last n)) +
          ∑ k : Fin n, u (k.val + 1) • (F (p k.castSucc) - F (p k.succ))) := by
  intro u
  have hx_rec : ((finrank ℝ E : ℝ) / ((n + 1 : ℕ) : ℝ)) •
      ∑ k : Fin (n + 1), ⟪x, F (p k)⟫_ℝ • F (p k) = x := by
    have hsum := PaperLib.FiniteFrame.IsTight.sum_inner_smul_of_unitNorm hF hunit hd x
    have hperm : ∑ k : Fin (n + 1), ⟪x, F (p k)⟫_ℝ • F (p k) =
        ∑ i : Fin (n + 1), ⟪F i, x⟫_ℝ • F i := by
      simpa [real_inner_comm] using Equiv.sum_comp p (fun i ↦ ⟪F i, x⟫_ℝ • F i)
    simpa [Fintype.card_fin, hperm] using hsum
  nth_rw 1 [← hx_rec]
  rw [sigmaDeltaApprox_def, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have hterm : ∀ k : Fin (n + 1),
      ⟪x, F (p k)⟫_ℝ • F (p k) - sigmaDeltaOutput Q p (fun i ↦ ⟪x, F i⟫_ℝ) k • F (p k) =
        (u (k.val + 1) - u k.val) • F (p k) := fun k ↦ by
    change ((fun i ↦ ⟪x, F i⟫_ℝ) (p k)) • F (p k) - _ = _
    rw [← sub_smul, input_sub_sigmaDeltaOutput_eq Q p (fun i ↦ ⟪x, F i⟫_ℝ) k]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  exact sum_sub_smul_eq_summation_by_parts u (sigmaDeltaState_zero Q p _) n (fun k ↦ F (p k))

/-- **Benedetto--Powell--Yılmaz first-order $\Sigma\Delta$ error bound.** Let `E` be a real
inner product space of dimension `d = finrank ℝ E ≥ 1`, let `F : Fin N → E` be an `A`-tight
unit-norm frame, let `p : Equiv.Perm (Fin N)`, let `Q` be a `2K`-level midrise uniform scalar
quantizer with step size `δ > 0`, and let `x ∈ E` satisfy `‖x‖ ≤ (K - 1/2) * δ`. Then
`‖x - sigmaDeltaApprox F p Q x‖ ≤ (δ * d / (2 * N)) * (frameVariation F p + 1)`. -/
theorem sigmaDeltaApprox_error_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {N K : ℕ} {A δ : ℝ}
    {F : Fin N → E} (hF : IsTight ℝ A F) (hunit : ∀ i : Fin N, ‖F i‖ = 1)
    (hd : 0 < finrank ℝ E) (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    (p : Equiv.Perm (Fin N)) {x : E} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox F p Q x‖ ≤
      (δ * (finrank ℝ E : ℝ) / (2 * (N : ℝ))) * (frameVariation F p + 1) := by
  have hNpos : 0 < N := by
    simpa [Fintype.card_fin] using PaperLib.FiniteFrame.IsTight.card_pos_of_unitNorm hF hunit hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  let coeff : Fin (n + 1) → ℝ := fun i ↦ ⟪x, F i⟫_ℝ
  have hcoeff : ∀ i : Fin (n + 1), |coeff i| ≤ ((K : ℝ) - 1 / 2) * δ := fun i ↦ by
    have hcs : |⟪x, F i⟫_ℝ| ≤ ‖x‖ * ‖F i‖ := abs_real_inner_le_norm x (F i)
    rw [hunit i, mul_one] at hcs
    exact hcs.trans hx
  have hu_bound : ∀ k : ℕ, |sigmaDeltaState Q p coeff k| ≤ δ / 2 :=
    sigmaDeltaState_abs_le hδ hQ p hcoeff
  rw [sub_sigmaDeltaApprox_eq_summation_by_parts hF hunit hd p Q x]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hnorm_sum :
      ‖sigmaDeltaState Q p coeff (n + 1) • F (p (Fin.last n)) +
          ∑ k : Fin n,
            sigmaDeltaState Q p coeff (k.val + 1) • (F (p k.castSucc) - F (p k.succ))‖ ≤
        (δ / 2) * (frameVariation F p + 1) := by
    have h1 : ‖sigmaDeltaState Q p coeff (n + 1) • F (p (Fin.last n))‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, hunit _, mul_one]
      exact hu_bound (n + 1)
    have h2 :
        ‖∑ k : Fin n,
            sigmaDeltaState Q p coeff (k.val + 1) • (F (p k.castSucc) - F (p k.succ))‖ ≤
          (δ / 2) * frameVariation F p := by
      calc
        ‖∑ k : Fin n,
            sigmaDeltaState Q p coeff (k.val + 1) • (F (p k.castSucc) - F (p k.succ))‖
            ≤ ∑ k : Fin n,
                ‖sigmaDeltaState Q p coeff (k.val + 1) •
                  (F (p k.castSucc) - F (p k.succ))‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin n, (δ / 2) * ‖F (p k.castSucc) - F (p k.succ)‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hu_bound (k.val + 1)) (norm_nonneg _)
        _ = (δ / 2) * frameVariation F p := by
              rw [← Finset.mul_sum, frameVariation_def]
              simp only [Nat.add_one_sub_one]
              rfl
    calc
      ‖sigmaDeltaState Q p coeff (n + 1) • F (p (Fin.last n)) +
          ∑ k : Fin n,
            sigmaDeltaState Q p coeff (k.val + 1) • (F (p k.castSucc) - F (p k.succ))‖
          ≤ ‖sigmaDeltaState Q p coeff (n + 1) • F (p (Fin.last n))‖ +
              ‖∑ k : Fin n,
                sigmaDeltaState Q p coeff (k.val + 1) •
                  (F (p k.castSucc) - F (p k.succ))‖ := norm_add_le _ _
      _ ≤ δ / 2 + (δ / 2) * frameVariation F p := add_le_add h1 h2
      _ = (δ / 2) * (frameVariation F p + 1) := by ring
  calc
    (finrank ℝ E : ℝ) / ((n + 1 : ℕ) : ℝ) *
        ‖sigmaDeltaState Q p coeff (n + 1) • F (p (Fin.last n)) +
          ∑ k : Fin n,
            sigmaDeltaState Q p coeff (k.val + 1) • (F (p k.castSucc) - F (p k.succ))‖
        ≤ (finrank ℝ E : ℝ) / ((n + 1 : ℕ) : ℝ) * ((δ / 2) * (frameVariation F p + 1)) :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ = (δ * (finrank ℝ E : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) * (frameVariation F p + 1) := by ring

end SigmaDelta

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Mercedes--Benz unit-norm `3`-frame in `EuclideanSpace ℝ (Fin 2)`. -/
def mercedesBenzUnitFrameFinTwo : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]

/-- Every vector of `mercedesBenzUnitFrameFinTwo` has unit Euclidean norm. -/
theorem norm_mercedesBenzUnitFrameFinTwo (i : Fin 3) :
    ‖mercedesBenzUnitFrameFinTwo i‖ = 1 := by
  have hsq : ‖mercedesBenzUnitFrameFinTwo i‖ ^ 2 = 1 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases i <;>
      simp only [mercedesBenzUnitFrameFinTwo, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    · norm_num
    · nlinarith [hs3]
    · nlinarith [hs3]
  have hnonneg : 0 ≤ ‖mercedesBenzUnitFrameFinTwo i‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖mercedesBenzUnitFrameFinTwo i‖ - 1)]

/-- `mercedesBenzUnitFrameFinTwo` is a `(3 / 2)`-tight unit-norm frame in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_mercedesBenzUnitFrameFinTwo :
    IsTight ℝ (3 / 2) mercedesBenzUnitFrameFinTwo := by
  refine ⟨by norm_num, fun x ↦ ?_⟩
  have h0 : ⟪mercedesBenzUnitFrameFinTwo 0, x⟫_ℝ = x 0 := by
    simp [mercedesBenzUnitFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h1 : ⟪mercedesBenzUnitFrameFinTwo 1, x⟫_ℝ =
      -(1 / 2) * x 0 + (Real.sqrt 3 / 2) * x 1 := by
    simp [mercedesBenzUnitFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  have h2 : ⟪mercedesBenzUnitFrameFinTwo 2, x⟫_ℝ =
      -(1 / 2) * x 0 - (Real.sqrt 3 / 2) * x 1 := by
    simp [mercedesBenzUnitFrameFinTwo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_three, h0, h1, h2, hnorm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hs3]

/-- Separation witness: the cell error bound `midrise_cell_bound` fails outside `[-K * δ, K * δ]`
when `u = (K + 1) * δ` (`δ > 0`, `1 ≤ K`). -/
theorem exists_not_midrise_cell_bound_outside {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q) :
    ∃ u : ℝ, δ / 2 < |u - Q u| := by
  refine ⟨((K : ℝ) + 1) * δ, ?_⟩
  obtain ⟨j, hj⟩ := hQ.map_mem (((K : ℝ) + 1) * δ)
  rw [hj]
  have hj_le : (j : ℝ) ≤ (2 * K : ℝ) - 1 := by
    have : j.val ≤ 2 * K - 1 := by omega
    have hsub : ((2 * K - 1 : ℕ) : ℝ) = (2 * K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hcast : (j.val : ℝ) ≤ ((2 * K - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hdiff : ((K : ℝ) + 1) * δ - (-(K : ℝ) + 1 / 2 + (j : ℝ)) * δ =
      ((2 * (K : ℝ) + 1 / 2) - (j : ℝ)) * δ := by ring
  rw [hdiff, abs_mul, abs_of_pos hδ]
  have hpos : (3 / 2 : ℝ) ≤ (2 * (K : ℝ) + 1 / 2) - (j : ℝ) := by linarith
  rw [abs_of_nonneg (by linarith [hpos])]
  nlinarith [hpos]

end Witnesses

end PaperLib.InformationTheory
