module

public import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
public import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Ultraweak Normality of Tracial States and Standard Representations

This module establishes ultraweak norm-limit normality for faithful tracial states on Type II₁
factors, proves spectral layer-cake approximation and projection generation for commutants, and
proves Tomita's bounded commutation theorem `R(N)' = L(N)` for any standard representation of an
ultraweakly normal faithful tracial state `σ` on a concrete von Neumann algebra `N`, together with
existence of a standard representation for any tracial state via the GNS construction.

## Main declarations

* `VonNeumannAlgebra.restrictPositiveLinearMap`: restriction of a positive linear functional to a
  von Neumann subalgebra.
* `VonNeumannAlgebra.vectorFunctional`: vector functional `x ↦ ⟪ζ, x ζ⟫_ℂ` on a concrete von
  Neumann algebra.
* `VonNeumannAlgebra.IsUltraweakNormLimit`: norm-limit characterization of ultraweak continuity
  by finite sums of vector functionals.
* `VonNeumannAlgebra.layer_cake_bounds`: algebraic spectral layer-cake upper and lower bounds for
  positive elements of a corner `p M p`.
* `VonNeumannAlgebra.commute_of_forall_starProjection`: an operator commuting with every projection
  of a concrete von Neumann algebra `D` belongs to `D'`.
* `VonNeumannAlgebra.isUltraweakNormLimit_of_isTypeII1Factor`: every faithful tracial state on a
  Type II₁ factor is an ultraweak norm limit of finite vector sums.
* `VonNeumannAlgebra.leftRep_double_commutant`: bicommutant identity for the left representation
  of a concrete von Neumann algebra.
* `VonNeumannAlgebra.mem_range_of_commute_rightRep`: Tomita's bounded commutation theorem
  `R(N)' = L(N)` for any standard representation `(K, L, J, R, Ω)` of an ultraweakly normal
  faithful tracial state `σ`.
* `VonNeumannAlgebra.exists_standardRep`: existence of a standard representation `(K, L, J, R, Ω)`
  for any tracial state `σ` on a concrete von Neumann algebra `N`.
* `VonNeumannAlgebra.commute_of_forall_unitary`: commuting with all unitaries under a unital
  `ℂ`-algebra homomorphism from a unital C⋆-algebra implies commuting with the entire image.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder NNReal ENNReal

namespace VonNeumannAlgebra

/-! ### Section 1: Positive Linear Functionals and Ultraweak Norm Limits -/

section PositiveLinearMapHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Restriction of a positive linear functional on `M` to a von Neumann subalgebra `N ≤ M`. -/
noncomputable def restrictPositiveLinearMap {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (φ : M →ₚ[ℂ] ℂ) : N →ₚ[ℂ] ℂ where
  toFun x := φ (inclusion hNM x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by rw [map_smul, map_smul]; rfl
  monotone' x y hxy := φ.monotone (Subtype.coe_le_coe.mp (Subtype.coe_le_coe.mpr hxy))

/-- Evaluation of the restricted positive linear functional `restrictPositiveLinearMap hNM φ`. -/
@[simp]
lemma restrictPositiveLinearMap_apply {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    (φ : M →ₚ[ℂ] ℂ) (x : N) :
    restrictPositiveLinearMap hNM φ x = φ (inclusion hNM x) := rfl

/-- The restriction of a tracial state to a von Neumann subalgebra is a tracial state. -/
lemma isTracialState_restrictPositiveLinearMap {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    (restrictPositiveLinearMap hNM τ).IsTracialState :=
  ⟨hτ.map_one, fun x y ↦ hτ.map_mul_comm (inclusion hNM x) (inclusion hNM y)⟩

/-- The restriction of a faithful positive linear functional to a subalgebra is faithful. -/
lemma isFaithful_restrictPositiveLinearMap {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    (restrictPositiveLinearMap hNM τ).IsFaithful := fun x h0 ↦ by
  have h1 : τ (star (inclusion hNM x) * inclusion hNM x) = 0 := by
    simpa [restrictPositiveLinearMap_apply, map_mul, map_star] using h0
  exact Subtype.ext (congrArg (Subtype.val : M → H →L[ℂ] H) (hfaith (inclusion hNM x) h1))

/-- The vector functional `x ↦ ⟪ζ, x ζ⟫_ℂ` on a concrete von Neumann algebra `M`. -/
noncomputable def vectorFunctional (M : VonNeumannAlgebra H) (ζ : H) : M →ₚ[ℂ] ℂ where
  toFun x := ⟪ζ, x.val ζ⟫_ℂ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  monotone' x y hxy := by
    rw [← sub_nonneg, ← inner_sub_right]
    have hpos : (y.val - x.val).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hxy))
    simpa [sub_apply] using hpos.inner_nonneg_right ζ

/-- Evaluation of the vector functional `vectorFunctional M ζ` at an element of `M`. -/
@[simp]
lemma vectorFunctional_apply (M : VonNeumannAlgebra H) (ζ : H) (x : M) :
    vectorFunctional M ζ x = ⟪ζ, x.val ζ⟫_ℂ := rfl

/-- A positive linear functional `φ` on `M` is an ultraweak norm limit if it can be approximated
in operator norm by finite sums of vector functionals `x ↦ ∑ i, ⟪η i, x (ξ i)⟫_ℂ`. -/
def IsUltraweakNormLimit {M : VonNeumannAlgebra H} (φ : M →ₚ[ℂ] ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (η ξ : Fin n → H),
    ∀ x : M, ‖φ x - ∑ i : Fin n, ⟪η i, x.val (ξ i)⟫_ℂ‖ ≤ ε * ‖x‖

/-- Ultraweak norm-limit normality passes immediately to any von Neumann subalgebra. -/
lemma IsUltraweakNormLimit.restrict {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {φ : M →ₚ[ℂ] ℂ} (hφ : IsUltraweakNormLimit φ) :
    IsUltraweakNormLimit (restrictPositiveLinearMap hNM φ) := fun ε hε ↦ by
  obtain ⟨n, η, ξ, h⟩ := hφ ε hε
  exact ⟨n, η, ξ, fun x ↦ h (inclusion hNM x)⟩

/-- Norm of a nonnegative complex number equals its real part. -/
private lemma norm_eq_re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have hre : 0 ≤ z.re := (Complex.le_def.mp hz).1
  have him : z.im = 0 := (Complex.le_def.mp hz).2.symm
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  conv_lhs => rw [hz_eq]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

/-- Tracial Cauchy–Schwarz bound against a projection: `‖τ (x * p)‖ ≤ ‖x‖ * √(τ p).re`. -/
lemma norm_apply_mul_proj_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x p : A) (hp : IsStarProjection p) :
    ‖τ (x * p)‖ ≤ ‖x‖ * Real.sqrt (τ p).re := by
  have hcs := PositiveLinearMap.norm_map_star_mul_le τ (star x) p
  rw [star_star] at hcs
  have hx_bound : Real.sqrt ‖τ (x * star x)‖ ≤ ‖x‖ := by
    have hle : x * star x ≤ (‖x‖ ^ 2 : ℝ) • (1 : A) := by
      have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul (a := (1 : A)) (b := x * star x)
        (hb := IsSelfAdjoint.mul_star_self x)
      have hnorm_xx : ‖x * star x‖ = ‖x‖ ^ 2 := by
        have h := CStarRing.norm_star_mul_self (x := star x)
        rw [star_star, norm_star, ← sq] at h
        exact h
      simpa [hnorm_xx] using h1
    have hτle : τ (x * star x) ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      have h2 := OrderHomClass.mono τ hle
      simpa [← Complex.coe_smul, hτ.map_one] using h2
    have hnn : 0 ≤ τ (x * star x) := τ.map_nonneg (mul_star_self_nonneg x)
    have hre : ‖τ (x * star x)‖ ≤ ‖x‖ ^ 2 := by
      rw [norm_eq_re_of_nonneg hnn]
      simpa [← Complex.ofReal_pow] using (Complex.le_def.mp hτle).1
    exact (Real.sqrt_le_sqrt hre).trans_eq (Real.sqrt_sq (norm_nonneg x))
  have hp_eq : ‖τ (star p * p)‖ = (τ p).re := by
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    exact norm_eq_re_of_nonneg (τ.map_nonneg hp.nonneg)
  rw [hp_eq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hx_bound (Real.sqrt_nonneg _))

end PositiveLinearMapHelpers

/-! ### Section 2: Layer-Cake Spectral Bounds and Ultraweak Normality on Type II₁ Factors -/

section Normality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma le_norm_smul_one {M : VonNeumannAlgebra H} {y : M} (hy : 0 ≤ y) :
    y ≤ (‖y‖ : ℂ) • (1 : M) := by
  rw [← sub_nonneg, ← Subtype.coe_le_coe]
  change (0 : H →L[ℂ] H) ≤ (‖y‖ : ℂ) • (1 : H →L[ℂ] H) - y.val
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hy_pos : y.val.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hy)
  intro v
  have hv := (ContinuousLinearMap.isPositive_iff_complex y.val).mp hy_pos v
  have hval : ⟪((‖y‖ : ℂ) • (1 : H →L[ℂ] H) - y.val) v, v⟫_ℂ =
      ((‖y‖ * ‖v‖ ^ 2 - (⟪y.val v, v⟫_ℂ).re : ℝ) : ℂ) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, ← hv.1]
    simp [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [hval]
  refine ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re], ?_⟩
  simp only [RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg]
  have hre : (⟪y.val v, v⟫_ℂ).re ≤ ‖⟪y.val v, v⟫_ℂ‖ := Complex.re_le_norm _
  calc (⟪y.val v, v⟫_ℂ).re ≤ ‖⟪y.val v, v⟫_ℂ‖ := hre
    _ ≤ ‖y.val v‖ * ‖v‖ := norm_inner_le_norm _ _
    _ ≤ (‖y.val‖ * ‖v‖) * ‖v‖ := by gcongr; exact y.val.le_opNorm v
    _ = ‖y‖ * ‖v‖ ^ 2 := by change (‖y‖ * ‖v‖) * ‖v‖ = ‖y‖ * ‖v‖ ^ 2; ring

private lemma spectralProjLe_mul_of_le {M : VonNeumannAlgebra H} {y : M} (hy : 0 ≤ y)
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    spectralProjLe y hy lam₁ * spectralProjLe y hy lam₂ = spectralProjLe y hy lam₁ := by
  apply Subtype.ext
  let a : H →L[ℂ] H := y
  let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hy).isSelfAdjoint.isStarNormal
  change a.spectralPVM.proj (spectralSetLe a lam₁) (measurableSet_spectralSetLe a lam₁) *
      a.spectralPVM.proj (spectralSetLe a lam₂) (measurableSet_spectralSetLe a lam₂) =
      a.spectralPVM.proj (spectralSetLe a lam₁) (measurableSet_spectralSetLe a lam₁)
  refine a.spectralPVM.proj_mul_eq_left_of_subset ?_ _ _
  intro z hz
  exact ⟨hz.1, hz.2.trans h⟩

private lemma commute_spectralProjLe_spectralProjLe {M : VonNeumannAlgebra H} {y : M} (hy : 0 ≤ y)
    (lam₁ lam₂ : ℝ) :
    Commute (spectralProjLe y hy lam₁) (spectralProjLe y hy lam₂) := by
  rw [commute_iff_eq]
  apply Subtype.ext
  let a : H →L[ℂ] H := y
  let _ : IsStarNormal a := (Subtype.coe_le_coe.mpr hy).isSelfAdjoint.isStarNormal
  exact a.spectralPVM.proj_mul_comm _ _ _ _

private lemma projLe_spectralProjGt_of_le {M : VonNeumannAlgebra H} {y : M} (hy : 0 ≤ y)
    {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    StarProjection.ProjLe (spectralProjGt y hy lam₂) (spectralProjGt y hy lam₁) := by
  rw [StarProjection.projLe_iff, spectralProjGt_def, spectralProjGt_def, mul_sub, sub_mul, sub_mul]
  simp only [one_mul, mul_one]
  rw [(commute_spectralProjLe_spectralProjLe hy lam₂ lam₁).eq, spectralProjLe_mul_of_le hy h]
  abel

private lemma isStarProjection_mul_of_commute {M : Type*} [Ring M] [StarRing M] {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hcomm : Commute p q) :
    IsStarProjection (p * q) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc q, ← hcomm.eq, mul_assoc p,
      hq.isIdempotentElem.eq, ← mul_assoc, hp.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      hcomm.eq]⟩

private lemma projLe_zero_left {M : Type*} [Ring M] (p : M) : StarProjection.ProjLe (0 : M) p := by
  rw [StarProjection.projLe_iff, zero_mul]

private lemma projLe_sub_right {M : Type*} [Ring M] [Star M] {p q : M} (hq : IsStarProjection q)
    (hpq : StarProjection.ProjLe p q) : StarProjection.ProjLe (q - p) q := by
  rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, hpq.mul_eq]

private lemma spectralProjGt_projLe_of_corner {M : VonNeumannAlgebra H} {p y : M}
    (hp : IsStarProjection p) (hy : 0 ≤ y) (hpy : p * y * p = y) {lam : ℝ} (hlam : 0 < lam) :
    StarProjection.ProjLe (spectralProjGt y hy lam) p := by
  have hpy_l : p * y = y := by
    rw [← hpy, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
  have hpy_r : y * p = y := by
    rw [← hpy, mul_assoc, hp.isIdempotentElem.eq]
  have hcomm_p : Commute p y := by rw [commute_iff_eq, hpy_l, hpy_r]
  have hcomm_le : Commute p (spectralProjLe y hy lam) :=
    commute_spectralProjLe_of_commute hy hcomm_p lam
  let e := spectralProjGt y hy lam
  have he : IsStarProjection e := isStarProjection_spectralProjGt y hy lam
  have hcomm_e : Commute p e := (Commute.one_right p).sub_right hcomm_le
  have hcomm_1p : Commute (1 - p) e := (Commute.one_left e).sub_left hcomm_e
  have hlow : (lam : ℂ) • e ≤ e * y * e := le_spectralProjGt_mul y hy lam
  have hconj := star_left_conjugate_le_conjugate hlow (1 - p)
  have h1p_sa : star (1 - p) = 1 - p := hp.one_sub.isSelfAdjoint.star_eq
  have h1p_y : (1 - p) * y = 0 := by rw [sub_mul, one_mul, hpy_l, sub_self]
  have hrhs_zero : star (1 - p) * (e * y * e) * (1 - p) = 0 := by
    calc star (1 - p) * (e * y * e) * (1 - p)
        = (1 - p) * e * y * e * (1 - p) := by rw [h1p_sa]; simp only [mul_assoc]
      _ = e * ((1 - p) * y) * e * (1 - p) := by rw [hcomm_1p.eq]; simp only [mul_assoc]
      _ = 0 := by rw [h1p_y, mul_zero, zero_mul, zero_mul]
  have hlhs_eq : star (1 - p) * ((lam : ℂ) • e) * (1 - p) = (lam : ℂ) • ((1 - p) * e) := by
    rw [h1p_sa, mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm_1p.symm.eq, ← mul_assoc,
      hp.one_sub.isIdempotentElem.eq]
  rw [hrhs_zero, hlhs_eq] at hconj
  have hprod_proj : IsStarProjection ((1 - p) * e) :=
    isStarProjection_mul_of_commute hp.one_sub he hcomm_1p
  have hnn : 0 ≤ (lam : ℂ) • ((1 - p) * e) := by
    have hlam_c : (0 : ℂ) ≤ (lam : ℂ) := Complex.zero_le_real.mpr hlam.le
    exact smul_nonneg hlam_c hprod_proj.nonneg
  have hzero_smul : (lam : ℂ) • ((1 - p) * e) = 0 := le_antisymm hconj hnn
  have hzero : (1 - p) * e = 0 :=
    (smul_eq_zero.mp hzero_smul).resolve_left (Complex.ofReal_ne_zero.mpr hlam.ne')
  rw [StarProjection.projLe_iff]
  have h1 : e - p * e = 0 := by simpa [sub_mul] using hzero
  rw [← hcomm_e.eq]
  exact (sub_eq_zero.mp h1).symm

private lemma spectralProjGt_eq_zero_of_norm_le {M : VonNeumannAlgebra H} {y : M} (hy : 0 ≤ y)
    {lam : ℝ} (hlam : ‖y‖ ≤ lam) :
    spectralProjGt y hy lam = 0 := by
  have hle_M : y ≤ (lam : ℂ) • (1 : M) := by
    refine (le_norm_smul_one hy).trans ?_
    rw [← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
    exact smul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hlam))
      (IsStarProjection.one M).nonneg
  rw [spectralProjGt_def, spectralProjLe_eq_one_of_le hy hle_M, sub_self]

/-- Algebraic spectral layer-cake bounds for a positive element `y ∈ p M p`. -/
theorem layer_cake_bounds {M : VonNeumannAlgebra H} {p y : M}
    (hp : IsStarProjection p) (hy : 0 ≤ y) (hpy : p * y * p = y) {n : ℕ} (hn : 0 < n) :
    let δ : ℝ := ‖y‖ / n
    let e : Fin n → M := fun k ↦ spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)
    (∀ k : Fin n, StarProjection.ProjLe (e k) p) ∧
    (δ : ℂ) • (∑ k : Fin n, e k) ≤ y ∧
    y ≤ (δ : ℂ) • p + (δ : ℂ) • (∑ k : Fin n, e k) := by
  intro δ e
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_nonneg : 0 ≤ δ := div_nonneg (norm_nonneg y) hn_pos.le
  by_cases hy0 : y = 0
  · subst hy0
    have hδ0 : δ = 0 := by simp [δ]
    have he0 : ∀ k : Fin n, e k = 0 := fun k ↦
      spectralProjGt_eq_zero_of_norm_le hy (by simp [hδ0])
    refine ⟨fun k ↦ by rw [he0 k]; exact projLe_zero_left p, ?_, ?_⟩
    · simp [hδ0]
    · simp [hδ0]
  have hδ_pos : 0 < δ := div_pos (norm_pos_iff.mpr hy0) hn_pos
  have he_le_p : ∀ k : Fin n, StarProjection.ProjLe (e k) p := fun k ↦
    spectralProjGt_projLe_of_corner hp hy hpy (mul_pos (by positivity) hδ_pos)
  have hn_δ : (n : ℝ) * δ = ‖y‖ := by
    dsimp [δ]; exact mul_div_cancel₀ _ hn_pos.ne'
  let f : ℕ → M := fun j ↦
    if j = 0 then p else if j ≤ n then spectralProjGt y hy ((j : ℝ) * δ) else 0
  have hf0 : f 0 = p := by simp [f]
  have hfn : f n = 0 := by
    have hn0 : n ≠ 0 := hn.ne'
    simp only [f, hn0, ↓reduceIte, le_rfl]
    exact spectralProjGt_eq_zero_of_norm_le hy (by rw [hn_δ])
  have hf_succ : ∀ k : Fin n, f (k.val + 1) = e k := fun k ↦ by
    have hle : k.val + 1 ≤ n := k.isLt
    simp [f, e, hle]
  have hf_proj : ∀ j ≤ n, IsStarProjection (f j) := fun j hj ↦ by
    by_cases h0 : j = 0
    · simp [f, h0, hp]
    · simp [f, h0, hj, isStarProjection_spectralProjGt]
  have hf_le : ∀ j : Fin n, StarProjection.ProjLe (f (j.val + 1)) (f j.val) := fun j ↦ by
    by_cases h0 : j.val = 0
    · rw [hf_succ j, h0, hf0]
      exact he_le_p j
    · rw [hf_succ j]
      simp only [f, h0, ↓reduceIte, j.isLt.le]
      refine projLe_spectralProjGt_of_le hy ?_
      have h1 : (j.val : ℝ) ≤ (j.val : ℝ) + 1 := by linarith
      exact mul_le_mul_of_nonneg_right h1 hδ_pos.le
  let s : Fin n → M := fun j ↦ f j.val - f (j.val + 1)
  have hs_proj : ∀ j : Fin n, IsStarProjection (s j) := fun j ↦
    (hf_le j).isStarProjection_sub (hf_proj (j.val + 1) j.isLt) (hf_proj j.val j.isLt.le)
  have hpy_l : p * y = y := by rw [← hpy, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
  have hpy_r : y * p = y := by rw [← hpy, mul_assoc, hp.isIdempotentElem.eq]
  have hf_comm : ∀ j ≤ n, Commute (f j) y := fun j hj ↦ by
    by_cases h0 : j = 0
    · simp [f, h0, commute_iff_eq, hpy_l, hpy_r]
    · simp only [f, h0, ↓reduceIte, hj]
      exact (Commute.one_left y).sub_left
        (commute_spectralProjLe_of_commute hy (Commute.refl y) _).symm
  have hs_comm : ∀ j : Fin n, Commute (s j) y := fun j ↦
    (hf_comm j.val j.isLt.le).sub_left (hf_comm (j.val + 1) j.isLt)
  have hsum_s : ∑ j : Fin n, s j = p := by
    have ht : ∀ (m : ℕ) (g : ℕ → M), ∑ j : Fin m, (g j.val - g (j.val + 1)) = g 0 - g m := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        abel
    rw [show ∑ j : Fin n, s j = ∑ j : Fin n, (f j.val - f (j.val + 1)) from rfl, ht n f,
      hf0, hfn, sub_zero]
  have hsum_sy : ∑ j : Fin n, s j * y * s j = y := by
    have hterm : ∀ j : Fin n, s j * y * s j = s j * y := fun j ↦ by
      rw [mul_assoc, ← (hs_comm j).eq, ← mul_assoc, (hs_proj j).isIdempotentElem.eq]
    simp_rw [hterm, ← Finset.sum_mul, hsum_s, hpy_l]
  have hsum_js : ∑ j : Fin n, ((j : ℕ) : ℂ) • s j = ∑ k : Fin n, e k := by
    have haux : ∀ (m : ℕ) (g : ℕ → M),
        ∑ j : Fin m, ((j : ℕ) : ℂ) • (g j.val - g (j.val + 1)) =
          (∑ k : Fin m, g (k.val + 1)) - (m : ℂ) • g m := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]
        simp only [smul_sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    have h1 := haux n f
    rw [hfn, smul_zero, sub_zero] at h1
    simpa [s, hf_succ] using h1
  have hs_le : ∀ j : Fin n, s j * y * s j ≤ ((((j : ℕ) + 1 : ℝ) * δ : ℝ) : ℂ) • s j := fun j ↦ by
    set q := spectralProjLe y hy (((j : ℕ) + 1 : ℝ) * δ)
    have hq_proj : IsStarProjection q := isStarProjection_spectralProjLe y hy _
    have hsq : s j * q = s j := by
      have hej : f (j.val + 1) = 1 - q := by
        rw [hf_succ j]; rfl
      have hfq : f j.val * (1 - q) = 1 - q := by
        rw [← hej, (hf_le j).mul_eq_right (hf_proj (j.val + 1) j.isLt) (hf_proj j.val j.isLt.le)]
      have hsub : f j.val - f j.val * q = 1 - q := by simpa [mul_sub] using hfq
      have hfq_eq : f j.val * q = f j.val - (1 - q) := by
        rw [← hsub]; abel
      have hq_idem : (1 - q) * q = 0 := by
        rw [sub_mul, one_mul, hq_proj.isIdempotentElem.eq, sub_self]
      dsimp [s]
      rw [sub_mul, hej, hfq_eq, hq_idem, sub_zero]
    have hqs : q * s j = s j := by
      have hstar := congrArg star hsq
      rw [star_mul, (hs_proj j).isSelfAdjoint.star_eq, hq_proj.isSelfAdjoint.star_eq] at hstar
      exact hstar
    have hconj := star_left_conjugate_le_conjugate
      (spectralProjLe_mul_le y hy (((j : ℕ) + 1 : ℝ) * δ)) (s j)
    change star (s j) * (q * y * q) * s j ≤
      star (s j) * (((((j : ℕ) + 1 : ℝ) * δ : ℝ) : ℂ) • q) * s j at hconj
    have hlhs : s j * (q * y * q) * s j = s j * y * s j := by
      calc s j * (q * y * q) * s j = (s j * q) * y * (q * s j) := by simp only [mul_assoc]
        _ = s j * y * s j := by rw [hsq, hqs]
    have hrhs : s j * q * s j = s j := by rw [hsq, (hs_proj j).isIdempotentElem.eq]
    rw [(hs_proj j).isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, hlhs, hrhs] at hconj
    exact hconj
  have hs_ge : ∀ j : Fin n, ((((j : ℕ) : ℝ) * δ : ℝ) : ℂ) • s j ≤ s j * y * s j := fun j ↦ by
    by_cases h0 : j.val = 0
    · simp only [h0, Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_smul]
      have h := star_left_conjugate_le_conjugate hy (s j)
      simpa [(hs_proj j).isSelfAdjoint.star_eq] using h
    · set g := spectralProjGt y hy ((j.val : ℝ) * δ)
      have hg_proj : IsStarProjection g := isStarProjection_spectralProjGt y hy _
      have hfj : f j.val = g := by simp [f, g, h0, j.isLt.le]
      have hsg : s j * g = s j := by
        have hle1 : StarProjection.ProjLe (s j) (f j.val) :=
          projLe_sub_right (hf_proj j.val j.isLt.le) (hf_le j)
        rw [← hfj]
        exact hle1.mul_eq
      have hgs : g * s j = s j := by
        have hstar := congrArg star hsg
        rw [star_mul, (hs_proj j).isSelfAdjoint.star_eq, hg_proj.isSelfAdjoint.star_eq] at hstar
        exact hstar
      have hconj := star_left_conjugate_le_conjugate
        (le_spectralProjGt_mul y hy ((j.val : ℝ) * δ)) (s j)
      change star (s j) * (((((j : ℕ) : ℝ) * δ : ℝ) : ℂ) • g) * s j ≤
        star (s j) * (g * y * g) * s j at hconj
      have hlhs : s j * g * s j = s j := by rw [hsg, (hs_proj j).isIdempotentElem.eq]
      have hrhs : s j * (g * y * g) * s j = s j * y * s j := by
        calc s j * (g * y * g) * s j = (s j * g) * y * (g * s j) := by simp only [mul_assoc]
          _ = s j * y * s j := by rw [hsg, hgs]
      rw [(hs_proj j).isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, hlhs, hrhs] at hconj
      exact hconj
  refine ⟨he_le_p, ?_, ?_⟩
  · calc (δ : ℂ) • (∑ k : Fin n, e k)
        = (δ : ℂ) • (∑ j : Fin n, ((j : ℕ) : ℂ) • s j) := by rw [hsum_js]
      _ = ∑ j : Fin n, ((((j : ℕ) : ℝ) * δ : ℝ) : ℂ) • s j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm]
      _ ≤ ∑ j : Fin n, s j * y * s j := Finset.sum_le_sum fun j _ ↦ hs_ge j
      _ = y := hsum_sy
  · calc y = ∑ j : Fin n, s j * y * s j := hsum_sy.symm
      _ ≤ ∑ j : Fin n, ((((j : ℕ) + 1 : ℝ) * δ : ℝ) : ℂ) • s j :=
          Finset.sum_le_sum fun j _ ↦ hs_le j
      _ = (δ : ℂ) • (∑ j : Fin n, s j) + (δ : ℂ) • (∑ j : Fin n, ((j : ℕ) : ℂ) • s j) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, ← add_smul]
          congr 1
          push_cast
          ring
      _ = (δ : ℂ) • p + (δ : ℂ) • (∑ k : Fin n, e k) := by rw [hsum_s, hsum_js]

/-- An operator commuting with every `*`-projection in a concrete von Neumann algebra `D`
belongs to the commutant `D'`. -/
theorem commute_of_forall_starProjection {D : VonNeumannAlgebra H} {x : H →L[ℂ] H}
    (hx : ∀ q : D, IsStarProjection q → Commute x q.val) :
    x ∈ D.commutant := by
  have hpos : ∀ y : D, 0 ≤ y → Commute x y.val := fun y hy ↦ by
    rw [commute_iff_eq]
    by_contra hne
    let err : ℝ := ‖x * y.val - y.val * x‖
    have herr : 0 < err := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * ‖x‖ + 1) * ‖y‖ / err)
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    obtain ⟨_, hlow, hup⟩ := layer_cake_bounds (.one D) hy (by simp) hn_pos
    let δ : ℝ := ‖y‖ / (n + 1 : ℕ)
    let a : D := (δ : ℂ) • ∑ k : Fin (n + 1), spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)
    have h0_le : 0 ≤ y - a := sub_nonneg.mpr hlow
    have hle_δ : y - a ≤ (δ : ℂ) • (1 : D) := by
      have hup' : y ≤ (δ : ℂ) • (1 : D) + a := hup
      exact sub_le_iff_le_add.mpr hup'
    have hnorm_ya : ‖y - a‖ ≤ δ := by
      have h1 := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_δ h0_le
      have h2 : ‖(δ : ℂ) • (1 : D)‖ ≤ δ := by
        rw [norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg (norm_nonneg y) (Nat.cast_nonneg _))]
        exact mul_le_of_le_one_right (div_nonneg (norm_nonneg y) (Nat.cast_nonneg _))
          (by
            by_cases hnt : Nontrivial D
            · simp
            · have hsub := not_nontrivial_iff_subsingleton.mp hnt
              rw [hsub.elim (1 : D) 0, norm_zero]
              exact zero_le_one)
      exact h1.trans h2
    have hcomm_a : Commute x a.val := by
      have ha_coe : a.val = (δ : ℂ) • ∑ k : Fin (n + 1),
          (spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)).val := by
        change (δ : ℂ) • D.toStarSubalgebra.subtype (∑ k : Fin (n + 1),
          spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)) = _
        rw [map_sum]
        rfl
      rw [ha_coe]
      refine (Commute.sum_right _ _ _ fun k _ ↦
        hx _ (isStarProjection_spectralProjGt y hy _)).smul_right (δ : ℂ)
    have hdiff : x * y.val - y.val * x = x * (y.val - a.val) - (y.val - a.val) * x := by
      rw [mul_sub, sub_mul, hcomm_a.eq]; abel
    have hbound : err ≤ 2 * ‖x‖ * δ := by
      dsimp [err]
      rw [hdiff]
      calc ‖x * (y.val - a.val) - (y.val - a.val) * x‖
          ≤ ‖x * (y.val - a.val)‖ + ‖(y.val - a.val) * x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ * ‖y.val - a.val‖ + ‖y.val - a.val‖ * ‖x‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖x‖ * ‖y - a‖ := by change _ = 2 * ‖x‖ * ‖y.val - a.val‖; ring
        _ ≤ 2 * ‖x‖ * δ := by gcongr
    have hlt : 2 * ‖x‖ * δ < err := by
      have hn1 : (2 * ‖x‖ + 1) * ‖y‖ / err < (n + 1 : ℕ) := by push_cast; linarith
      have hmul : (2 * ‖x‖ + 1) * ‖y‖ < (n + 1 : ℕ) * err := (div_lt_iff₀ herr).mp hn1
      have hdiv : (2 * ‖x‖ + 1) * δ < err := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
        change (2 * ‖x‖ + 1) * ‖y‖ < err * (n + 1 : ℕ)
        linarith
      have hle' : 2 * ‖x‖ * δ ≤ (2 * ‖x‖ + 1) * δ :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg y) (Nat.cast_nonneg _))
      linarith
    linarith
  have hsa : ∀ h : D, IsSelfAdjoint h → Commute x h.val := fun h hh ↦ by
    have hshift : 0 ≤ h + (‖h‖ : ℂ) • (1 : D) := by
      have hneg : 0 ≤ (‖h‖ : ℂ) • (1 : D) - (-h) := by
        have h1 : -h ≤ (‖-h‖ : ℂ) • (1 : D) := by
          rw [← sub_nonneg, ← Subtype.coe_le_coe]
          change (0 : H →L[ℂ] H) ≤ (‖-h‖ : ℂ) • (1 : H →L[ℂ] H) - (-h.val)
          rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
          intro v
          have hsym : (⟪h.val v, v⟫_ℂ).im = 0 := by
            have hconj : starRingEnd ℂ ⟪h.val v, v⟫_ℂ = ⟪h.val v, v⟫_ℂ := by
              rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint,
                show star h.val = h.val from congrArg Subtype.val hh.star_eq]
            exact Complex.conj_eq_iff_im.mp hconj
          have hreal : ((⟪h.val v, v⟫_ℂ).re : ℂ) = ⟪h.val v, v⟫_ℂ :=
            Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hsym)
          have hval : ⟪((‖-h‖ : ℂ) • (1 : H →L[ℂ] H) - (-h.val)) v, v⟫_ℂ =
              ((‖h‖ * ‖v‖ ^ 2 + (⟪h.val v, v⟫_ℂ).re : ℝ) : ℂ) := by
            rw [sub_neg_eq_add, add_apply, smul_apply, one_apply_eq_self, inner_add_left,
              inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_neg, ← hreal]
            simp [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
          rw [hval]
          refine ⟨by rw [RCLike.re_to_complex, Complex.ofReal_re], ?_⟩
          simp only [RCLike.re_to_complex, Complex.ofReal_re]
          have hre : -(⟪h.val v, v⟫_ℂ).re ≤ ‖⟪h.val v, v⟫_ℂ‖ := by
            have := neg_le_of_abs_le (Complex.abs_re_le_norm ⟪h.val v, v⟫_ℂ)
            linarith
          have hnb : ‖⟪h.val v, v⟫_ℂ‖ ≤ ‖h‖ * ‖v‖ ^ 2 := by
            calc ‖⟪h.val v, v⟫_ℂ‖ ≤ ‖h.val v‖ * ‖v‖ := norm_inner_le_norm _ _
              _ ≤ (‖h.val‖ * ‖v‖) * ‖v‖ := by gcongr; exact h.val.le_opNorm v
              _ = ‖h‖ * ‖v‖ ^ 2 := by change (‖h‖ * ‖v‖) * ‖v‖ = ‖h‖ * ‖v‖ ^ 2; ring
          linarith
        rw [norm_neg] at h1
        exact sub_nonneg.mpr h1
      simpa [sub_neg_eq_add, add_comm] using hneg
    have hc1 := hpos (h + (‖h‖ : ℂ) • (1 : D)) hshift
    have hc2 : Commute x ((‖h‖ : ℂ) • (1 : H →L[ℂ] H)) := (Commute.one_right x).smul_right _
    have hsub := hc1.sub_right hc2
    simpa [add_sub_cancel_right] using hsub
  rw [mem_commutant_iff]
  intro d hd
  let dD : D := ⟨d, hd⟩
  let half : ℂ := (2 : ℂ)⁻¹
  have hhalf_conj : starRingEnd ℂ half = half := by dsimp [half]; rw [map_inv₀, map_ofNat]
  let d₁ : D := half • (dD + star dD)
  let d₂ : D := (-(half * Complex.I)) • (dD - star dD)
  have hd₁_sa : IsSelfAdjoint d₁ := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, hhalf_conj, star_add, star_star, add_comm]
  have hd₂_sa : IsSelfAdjoint d₂ := by
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, map_neg, map_mul, hhalf_conj,
      Complex.conj_I, star_sub, star_star, mul_neg, neg_neg]
    dsimp [d₂]
    rw [neg_smul, ← smul_neg, neg_sub]
  have hd_eq : d = d₁.val + Complex.I • d₂.val := by
    have hc : Complex.I * (-(half * Complex.I)) = half := by
      rw [mul_neg, ← mul_assoc, mul_comm Complex.I half, mul_assoc, Complex.I_mul_I, mul_neg_one,
        neg_neg]
    have hh : half + half = 1 := by norm_num [half]
    have hD : d₁ + Complex.I • d₂ = dD := by
      calc d₁ + Complex.I • d₂
          = half • dD + half • star dD + (half • dD - half • star dD) := by
            dsimp [d₁, d₂]; rw [smul_smul, hc, smul_add, smul_sub]
        _ = (half + half) • dD := by rw [add_smul]; abel
        _ = dD := by rw [hh, one_smul]
    exact (congrArg Subtype.val hD).symm
  rw [hd_eq]
  exact ((hsa d₁ hd₁_sa).add_right ((hsa d₂ hd₂_sa).smul_right Complex.I)).symm.eq

private lemma positiveLinearMap_le_of_projLe {M : VonNeumannAlgebra H} {φ₁ φ₂ : M →ₚ[ℂ] ℂ}
    {p : M} (hp : IsStarProjection p)
    (hproj : ∀ r : M, IsStarProjection r → StarProjection.ProjLe r p → (φ₁ r).re ≤ (φ₂ r).re)
    {x : M} (hx : 0 ≤ x) :
    (φ₁ (p * x * p)).re ≤ (φ₂ (p * x * p)).re := by
  let y : M := p * x * p
  have hy : 0 ≤ y := by
    have h := star_left_conjugate_le_conjugate hx p
    simpa [y, hp.isSelfAdjoint.star_eq] using h
  have hpy : p * y * p = y := by
    simp only [y, ← mul_assoc, hp.isIdempotentElem.eq]
    rw [mul_assoc (p * x) p p, hp.isIdempotentElem.eq]
  have hstep : ∀ n : ℕ, 0 < n →
      (φ₁ y).re ≤ (‖y‖ / n) * (φ₁ p).re + (φ₂ y).re := fun n hn ↦ by
    obtain ⟨he_le, hlow, hup⟩ := layer_cake_bounds hp hy hpy hn
    let δ : ℝ := ‖y‖ / n
    let e : Fin n → M := fun k ↦ spectralProjGt y hy (((k : ℕ) + 1 : ℝ) * δ)
    have hδ : 0 ≤ δ := div_nonneg (norm_nonneg y) (Nat.cast_nonneg n)
    have h1 : (φ₁ y).re ≤ δ * (φ₁ p).re + δ * ∑ k : Fin n, (φ₁ (e k)).re := by
      have hle := (Complex.le_def.mp (OrderHomClass.mono φ₁ hup)).1
      simp only [map_add, map_smul, map_sum, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul,
        Complex.re_sum] at hle
      exact hle
    have h2 : ∑ k : Fin n, (φ₁ (e k)).re ≤ ∑ k : Fin n, (φ₂ (e k)).re :=
      Finset.sum_le_sum fun k _ ↦ hproj (e k) (isStarProjection_spectralProjGt y hy _) (he_le k)
    have h3 : δ * ∑ k : Fin n, (φ₂ (e k)).re ≤ (φ₂ y).re := by
      have hle := (Complex.le_def.mp (OrderHomClass.mono φ₂ hlow)).1
      simp only [map_smul, map_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_sum] at hle
      exact hle
    have hmul := mul_le_mul_of_nonneg_left h2 hδ
    linarith
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (φ₁ y).re - (φ₂ y).re
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (‖y‖ * (φ₁ p).re / ε)
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  have hn1 : ‖y‖ * (φ₁ p).re / ε < (n + 1 : ℕ) := by
    push_cast; linarith
  have hmul : ‖y‖ * (φ₁ p).re < (n + 1 : ℕ) * ε := (div_lt_iff₀ hε).mp hn1
  have hdiv : ‖y‖ * (φ₁ p).re / (n + 1 : ℕ) < ε :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
  have hb := hstep (n + 1) hn_pos
  have hmul_div : ‖y‖ / (n + 1 : ℕ) * (φ₁ p).re = ‖y‖ * (φ₁ p).re / (n + 1 : ℕ) := by ring
  rw [hmul_div] at hb
  linarith

private lemma projLe_projSupFamily_of_forall_projLe {M : VonNeumannAlgebra H} {ι : Type*}
    (q : ι → M) (hq : ∀ i, IsStarProjection (q i)) {e : M} (he : IsStarProjection e)
    (hle : ∀ i, StarProjection.ProjLe (q i) e) :
    StarProjection.ProjLe (projSupFamily q) e := by
  rw [StarProjection.projLe_iff]
  apply Subtype.ext
  have he_coe : IsStarProjection (e : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val he.isIdempotentElem.eq, congrArg Subtype.val he.isSelfAdjoint.star_eq⟩
  obtain ⟨_, he_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp he_coe
  have hsub : (⨆ i, ((q i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure ≤
      (e : H →L[ℂ] H).range := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
      Submodule.topologicalClosure_minimal _ ?_
        (ContinuousLinearMap.IsIdempotentElem.isClosed_range he_coe.isIdempotentElem))
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range he_coe.isIdempotentElem)
    rintro _ ⟨x, rfl⟩
    have hmul : (e : H →L[ℂ] H) ((q i : H →L[ℂ] H) x) = (q i : H →L[ℂ] H) x := by
      have h := congrArg (fun z : M ↦ (z : H →L[ℂ] H) x) ((hle i).mul_eq_right (hq i) he)
      simpa using h
    exact ⟨(q i : H →L[ℂ] H) x, hmul⟩
  have hproj := (Submodule.projLe_starProjection_iff
    (U := (⨆ i, ((q i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure)
    (V := (e : H →L[ℂ] H).range)).mpr hsub
  rwa [StarProjection.projLe_iff, ← he_eq, ← projSupFamily_def] at hproj

private lemma projLe_projSupFamily_mem {M : VonNeumannAlgebra H} {ι : Type*}
    (q : ι → M) (hq : ∀ i, IsStarProjection (q i)) (j : ι) :
    StarProjection.ProjLe (q j) (projSupFamily q) := by
  rw [StarProjection.projLe_iff]
  apply Subtype.ext
  have hqj_coe : IsStarProjection (q j : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val (hq j).isIdempotentElem.eq,
      congrArg Subtype.val (hq j).isSelfAdjoint.star_eq⟩
  obtain ⟨_, hqj_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqj_coe
  have hsub : (q j : H →L[ℂ] H).range ≤
      (⨆ i : ι, ((q i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure :=
    (Submodule.le_topologicalClosure _).trans
      ((le_iSup (fun i : ι ↦ ((q i : M) : H →L[ℂ] H).range.topologicalClosure) j).trans
        (Submodule.le_topologicalClosure _))
  have hle' := (Submodule.projLe_starProjection_iff (U := (q j : H →L[ℂ] H).range)
    (V := (⨆ i : ι, ((q i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure)).mpr hsub
  rwa [StarProjection.projLe_iff, ← hqj_eq, ← projSupFamily_def] at hle'

private lemma exists_maximal_orth_proj_family {M : VonNeumannAlgebra H} (P : M → Prop) :
    ∃ s : Set M,
      (∀ q ∈ s, IsStarProjection q ∧ q ≠ 0 ∧ P q) ∧
      (∀ q₁ ∈ s, ∀ q₂ ∈ s, q₁ ≠ q₂ → q₁ * q₂ = 0) ∧
      ∀ r : M, IsStarProjection r → r ≠ 0 → P r → (∀ q ∈ s, r * q = 0) → False := by
  let 𝒮 : Set (Set M) :=
    {s | (∀ q ∈ s, IsStarProjection q ∧ q ≠ 0 ∧ P q) ∧
      (∀ q₁ ∈ s, ∀ q₂ ∈ s, q₁ ≠ q₂ → q₁ * q₂ = 0)}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := fun ch hch htot ↦ by
    refine ⟨⋃₀ ch, ⟨fun q ⟨s, hs, hqs⟩ ↦ (hch hs).1 q hqs, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro q₁ ⟨s₁, hs₁, hq₁⟩ q₂ ⟨s₂, hs₂, hq₂⟩ hne
    rcases htot.total hs₁ hs₂ with h12 | h21
    · exact (hch hs₂).2 q₁ (h12 hq₁) q₂ hq₂ hne
    · exact (hch hs₁).2 q₁ hq₁ q₂ (h21 hq₂) hne
  obtain ⟨s, hs_mem, hs_max⟩ := zorn_subset 𝒮 hchain
  refine ⟨s, hs_mem.1, hs_mem.2, fun r hr hr0 hPr hr_orth ↦ ?_⟩
  have hr_not_mem : r ∉ s := fun hrs ↦ by
    have h := hr_orth r hrs
    rw [hr.isIdempotentElem.eq] at h
    exact hr0 h
  have hins : insert r s ∈ 𝒮 := by
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hqs
      · exact ⟨hr, hr0, hPr⟩
      · exact hs_mem.1 q hqs
    · intro q₁ hq₁ q₂ hq₂ hne
      rcases Set.mem_insert_iff.mp hq₁ with rfl | h₁ <;>
        rcases Set.mem_insert_iff.mp hq₂ with rfl | h₂
      · exact absurd rfl hne
      · exact hr_orth q₂ h₂
      · have hstar := congrArg star (hr_orth q₁ h₁)
        simpa [star_mul, hr.isSelfAdjoint.star_eq, (hs_mem.1 q₁ h₁).1.isSelfAdjoint.star_eq]
          using hstar
      · exact hs_mem.2 q₁ h₁ q₂ h₂ hne
  exact hr_not_mem (hs_max hins (Set.subset_insert r s) (Set.mem_insert r s))

private lemma mul_eq_zero_of_projLe_sub_projSupFamily {M : VonNeumannAlgebra H}
    {s : Set M} (hs : ∀ q ∈ s, IsStarProjection q) {e r : M} (he : IsStarProjection e)
    (hle : ∀ q ∈ s, StarProjection.ProjLe q e)
    (hrp : StarProjection.ProjLe r (e - projSupFamily (fun x : s ↦ (x : M)))) :
    ∀ q ∈ s, r * q = 0 := fun q hq ↦ by
  let fam : s → M := fun x ↦ x.val
  have hq_proj : IsStarProjection (projSupFamily fam) := isStarProjection_projSupFamily fam
  have hq_le : StarProjection.ProjLe (projSupFamily fam) e :=
    projLe_projSupFamily_of_forall_projLe fam (fun x ↦ hs x.val x.property) he
        (fun x ↦ hle x.val x.property)
  have hq_le_sup : StarProjection.ProjLe q (projSupFamily fam) :=
    projLe_projSupFamily_mem fam (fun x ↦ hs x.val x.property) ⟨q, hq⟩
  have hpq : (e - projSupFamily fam) * projSupFamily fam = 0 := by
    rw [sub_mul, hq_le.mul_eq_right hq_proj he, hq_proj.isIdempotentElem.eq, sub_self]
  calc r * q = (r * (e - projSupFamily fam)) * (projSupFamily fam * q) := by
        rw [hrp.mul_eq, hq_le_sup.mul_eq_right (hs q hq) hq_proj]
    _ = r * ((e - projSupFamily fam) * projSupFamily fam) * q := by simp only [mul_assoc]
    _ = 0 := by rw [hpq, mul_zero, zero_mul]

private lemma exists_proj_dom_vector {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {e : M} (he : IsStarProjection e) (he0 : e ≠ 0) :
    ∃ p : M, IsStarProjection p ∧ StarProjection.ProjLe p e ∧ p ≠ 0 ∧
      ∃ ξ : H, ∀ x : M, 0 ≤ x → (τ (p * x * p)).re ≤ (⟪ξ, x.val ξ⟫_ℂ).re := by
  have he_coe : (e : H →L[ℂ] H) ≠ 0 := fun h ↦ he0 (Subtype.ext h)
  obtain ⟨ζ₀, hζ₀⟩ : ∃ ζ₀ : H, e.val ζ₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact he_coe (ContinuousLinearMap.ext h)
  have hτe_nn : 0 ≤ (τ e).re := (positiveLinearMap_map_proj_nonneg_im_zero τ he).1
  let c : ℝ := Real.sqrt (((τ e).re + 1) / ‖e.val ζ₀‖ ^ 2)
  let ζ : H := (c : ℂ) • (e.val ζ₀)
  have heζ : e.val ζ = ζ := by
    change e.val ((c : ℂ) • e.val ζ₀) = (c : ℂ) • e.val ζ₀
    rw [map_smul, ← mul_apply_eq_comp,
      show e.val * e.val = e.val from congrArg Subtype.val he.isIdempotentElem.eq]
  let ω : M →ₚ[ℂ] ℂ := vectorFunctional M ζ
  have hωe : (τ e).re < (ω e).re := by
    have hnorm : ‖ζ‖ ^ 2 = (τ e).re + 1 := by
      change ‖(c : ℂ) • e.val ζ₀‖ ^ 2 = (τ e).re + 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg (by linarith) (sq_nonneg _)),
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ₀))]
    have hre : (ω e).re = ‖ζ‖ ^ 2 := by
      change (⟪ζ, e.val ζ⟫_ℂ).re = ‖ζ‖ ^ 2
      rw [heζ, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    linarith
  obtain ⟨s, hs_mem, hs_orth, hs_max⟩ := exists_maximal_orth_proj_family
    (fun q : M ↦ StarProjection.ProjLe q e ∧ (ω q).re ≤ (τ q).re)
  let fam : s → M := fun x ↦ x.val
  let q_sup : M := projSupFamily fam
  have hq_proj : IsStarProjection q_sup := isStarProjection_projSupFamily fam
  have hq_le : StarProjection.ProjLe q_sup e :=
    projLe_projSupFamily_of_forall_projLe fam (fun x ↦ (hs_mem x.val x.property).1) he
      fun x ↦ (hs_mem x.val x.property).2.2.1
  have hωq_le : (ω q_sup).re ≤ (τ q_sup).re := by
    have hsot := projSupFamily_hasSum_of_pairwise_mul_eq_zero (M := M) fam
      (fun x ↦ (hs_mem x.val x.property).1)
      (fun x y hxy ↦ hs_orth x.val x.property y.val y.property (fun h ↦ hxy (Subtype.ext h))) ζ
    have hcont : Continuous (fun v : H ↦ (⟪ζ, v⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    have htend := hcont.continuousAt.tendsto.comp hsot
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun F ↦ ?_)
    change (⟪ζ, ∑ x ∈ F, ((fam x : M) : H →L[ℂ] H) ζ⟫_ℂ).re ≤ (τ q_sup).re
    rw [inner_sum, Complex.re_sum]
    have h1 : ∑ x ∈ F, (⟪ζ, ((fam x : M) : H →L[ℂ] H) ζ⟫_ℂ).re ≤ ∑ x ∈ F, (τ (fam x)).re :=
      Finset.sum_le_sum fun x _ ↦ (hs_mem x.val x.property).2.2.2
    obtain ⟨hF_proj, hF_le⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero fam
      (fun x ↦ (hs_mem x.val x.property).1)
      (fun x y hxy ↦ hs_orth x.val x.property y.val y.property (fun h ↦ hxy (Subtype.ext h))) F
    have h2 := positiveLinearMap_re_le_of_projLe τ hF_proj hq_proj hF_le
    rw [map_sum, Complex.re_sum] at h2
    exact h1.trans h2
  let p : M := e - q_sup
  have hp : IsStarProjection p := hq_le.isStarProjection_sub hq_proj he
  have hp_le : StarProjection.ProjLe p e := projLe_sub_right he hq_le
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have heq : e = q_sup := sub_eq_zero.mp h0
    rw [heq] at hωe
    linarith
  have hdom_proj : ∀ r : M, IsStarProjection r → StarProjection.ProjLe r p →
      (τ r).re ≤ (ω r).re := fun r hr hrp ↦ by
    by_cases hr0 : r = 0
    · simp [hr0]
    by_contra hlt
    push Not at hlt
    have hr_orth : ∀ q ∈ s, r * q = 0 :=
      mul_eq_zero_of_projLe_sub_projSupFamily (fun q hq ↦ (hs_mem q hq).1) he
        (fun q hq ↦ (hs_mem q hq).2.2.1) hrp
    exact hs_max r hr hr0 ⟨hrp.trans hp_le, hlt.le⟩ hr_orth
  refine ⟨p, hp, hp_le, hp_ne, p.val ζ, fun x hx ↦ ?_⟩
  have hle := positiveLinearMap_le_of_projLe hp hdom_proj hx
  have hinner : ⟪ζ, (p * x * p).val ζ⟫_ℂ = ⟪p.val ζ, x.val (p.val ζ)⟫_ℂ := by
    change ⟪ζ, p.val (x.val (p.val ζ))⟫_ℂ = ⟪p.val ζ, x.val (p.val ζ)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      show star p.val = p.val from congrArg Subtype.val hp.isSelfAdjoint.star_eq]
  change (τ (p * x * p)).re ≤ (⟪ζ, (p * x * p).val ζ⟫_ℂ).re at hle
  rw [hinner] at hle
  exact hle

private lemma exists_vector_pair_of_proj_dom {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {p : M} (hp : IsStarProjection p) {ξ : H}
    (hdom : ∀ x : M, 0 ≤ x → (τ (p * x * p)).re ≤ (⟪ξ, x.val ξ⟫_ℂ).re) :
    ∃ η : H, ∀ x : M, τ (x * p) = ⟪η, x.val ξ⟫_ℂ := by
  let e_lin : M →ₗ[ℂ] H :=
    { toFun := fun x ↦ x.val ξ
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  let K : Submodule ℂ H := (LinearMap.range e_lin).topologicalClosure
  have _ : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let e_K : M →ₗ[ℂ] K :=
    { toFun := fun x ↦ ⟨x.val ξ, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  have hdense : DenseRange e_K := by
    rw [denseRange_iff_closure_range]
    ext ⟨v, hv⟩
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hv' : v ∈ closure (LinearMap.range e_lin : Set H) := hv
    obtain ⟨w, ⟨x, rfl⟩, hw⟩ := Metric.mem_closure_iff.mp hv' ε hε
    exact ⟨e_K x, ⟨x, rfl⟩, hw⟩
  let f_lin : M →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ τ (x * p)
      map_add' := fun x y ↦ by rw [add_mul, map_add]
      map_smul' := fun c x ↦ by rw [smul_mul_assoc, map_smul]; rfl }
  have hnorm : ∀ x : M, ‖f_lin x‖ ≤ 1 * ‖e_K x‖ := fun x ↦ by
    rw [one_mul]
    have hcs := PositiveLinearMap.norm_map_star_mul_le τ (1 : M) (x * p)
    rw [star_one, one_mul, one_mul, hτ.map_one, norm_one, Real.sqrt_one, one_mul] at hcs
    have hnn : 0 ≤ τ (star (x * p) * (x * p)) := τ.map_nonneg (star_mul_self_nonneg (x * p))
    have hre : ‖τ (star (x * p) * (x * p))‖ ≤ ‖e_K x‖ ^ 2 := by
      rw [norm_eq_re_of_nonneg hnn, star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc p]
      have hd := hdom (star x * x) (star_mul_self_nonneg x)
      have hinner : (⟪ξ, (star x * x).val ξ⟫_ℂ).re = ‖e_K x‖ ^ 2 := by
        change (⟪ξ, (star x.val) (x.val ξ)⟫_ℂ).re = ‖x.val ξ‖ ^ 2
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      rw [hinner] at hd
      simpa [mul_assoc] using hd
    exact hcs.trans ((Real.sqrt_le_sqrt hre).trans_eq (Real.sqrt_sq (norm_nonneg _)))
  let L : K →L[ℂ] ℂ := f_lin.extendOfNorm e_K
  let ηK : K := (InnerProductSpace.toDual ℂ K).symm L
  refine ⟨ηK.val, fun x ↦ ?_⟩
  have h1 : L (e_K x) = f_lin x := LinearMap.extendOfNorm_eq hdense ⟨1, hnorm⟩ x
  have h2 : ⟪ηK, e_K x⟫_ℂ = L (e_K x) := InnerProductSpace.toDual_symm_apply
  exact h1.symm.trans h2.symm

/-- Every faithful tracial state on a Type II₁ factor is an ultraweak norm limit of finite sums of
vector functionals. -/
theorem isUltraweakNormLimit_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful) :
    IsUltraweakNormLimit τ := by
  obtain ⟨s, hs_mem, hs_orth, hs_max⟩ := exists_maximal_orth_proj_family
    (fun p : M ↦ ∃ η ξ : H, ∀ x : M, τ (x * p) = ⟪η, x.val ξ⟫_ℂ)
  let fam : s → M := fun x ↦ x.val
  let q_sup : M := projSupFamily fam
  have hq_proj : IsStarProjection q_sup := isStarProjection_projSupFamily fam
  have hq_eq_one : q_sup = 1 := by
    by_contra hne
    let e : M := 1 - q_sup
    have he : IsStarProjection e := hq_proj.one_sub
    have he0 : e ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    obtain ⟨p, hp, hpe, hp0, ξ, hdom⟩ := exists_proj_dom_vector (τ := τ) he he0
    obtain ⟨η, hη⟩ := exists_vector_pair_of_proj_dom hτ hp hdom
    have hp_orth : ∀ q ∈ s, p * q = 0 :=
      mul_eq_zero_of_projLe_sub_projSupFamily (fun q hq ↦ (hs_mem q hq).1) (.one M)
        (fun q _ ↦ by rw [StarProjection.projLe_iff, mul_one]) hpe
    exact hs_max p hp hp0 ⟨η, ξ, hη⟩ hp_orth
  have hhasSum : HasSum (fun x : s ↦ (τ (fam x)).re) 1 := by
    have h := hasSum_trace_projSupFamily_of_pairwise_mul_eq_zero hTM hτ hfaith fam
      (fun x ↦ (hs_mem x.val x.property).1)
      (fun x y hxy ↦ hs_orth x.val x.property y.val y.property (fun h ↦ hxy (Subtype.ext h)))
    have hval : (τ (projSupFamily fam)).re = 1 := by
      change (τ q_sup).re = 1
      rw [hq_eq_one, hτ.map_one, Complex.one_re]
    rwa [hval] at h
  intro ε hε
  obtain ⟨F, hF⟩ : ∃ F : Finset s, 1 - ε ^ 2 < ∑ x ∈ F, (τ (fam x)).re := by
    by_contra h
    push Not at h
    have hle := hhasSum.summable.tsum_le_of_sum_le h
    rw [hhasSum.tsum_eq] at hle
    nlinarith [sq_pos_of_pos hε]
  let pF : M := ∑ y ∈ F, fam y
  have hpF : IsStarProjection pF :=
    (isStarProjection_finset_sum_of_pairwise_mul_eq_zero fam
      (fun y ↦ (hs_mem y.val y.property).1)
      (fun y₁ y₂ hne ↦ hs_orth y₁.val y₁.property y₂.val y₂.property (fun h ↦ hne
          (Subtype.ext h))) F).1
  have hrem_lt : (τ (1 - pF)).re < ε ^ 2 := by
    rw [map_sub, hτ.map_one, map_sum, Complex.sub_re, Complex.one_re, Complex.re_sum]
    linarith
  choose η_of ξ_of hpair using fun y : s ↦ (hs_mem y.val y.property).2.2
  let eFin : F ≃ Fin F.card := F.equivFin
  refine ⟨F.card, fun i ↦ η_of (eFin.symm i).val, fun i ↦ ξ_of (eFin.symm i).val, fun x ↦ ?_⟩
  have hsum_eq : ∑ i : Fin F.card, ⟪η_of (eFin.symm i).val, x.val (ξ_of (eFin.symm i).val)⟫_ℂ =
      τ (x * pF) := by
    calc ∑ i : Fin F.card, ⟪η_of (eFin.symm i).val, x.val (ξ_of (eFin.symm i).val)⟫_ℂ
        = ∑ y : F, ⟪η_of y.val, x.val (ξ_of y.val)⟫_ℂ :=
          Fintype.sum_equiv eFin.symm _ _ fun _ ↦ rfl
      _ = ∑ y ∈ F, ⟪η_of y, x.val (ξ_of y)⟫_ℂ :=
          Finset.sum_coe_sort F (fun y ↦ ⟪η_of y, x.val (ξ_of y)⟫_ℂ)
      _ = ∑ y ∈ F, τ (x * y.val) := Finset.sum_congr rfl fun y _ ↦ (hpair y x).symm
      _ = τ (x * pF) := by rw [Finset.mul_sum, map_sum]
  rw [hsum_eq, ← map_sub, show x - x * pF = x * (1 - pF) by rw [mul_sub, mul_one]]
  have hbound := norm_apply_mul_proj_le hτ x (1 - pF) hpF.one_sub
  have hsqrt : Real.sqrt (τ (1 - pF)).re ≤ ε := by
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt hrem_lt.le
  calc ‖τ (x * (1 - pF))‖ ≤ ‖x‖ * Real.sqrt (τ (1 - pF)).re := hbound
    _ ≤ ‖x‖ * ε := mul_le_mul_of_nonneg_left hsqrt (norm_nonneg x)
    _ = ε * ‖x‖ := mul_comm _ _

end Normality

/-! ### Section 3: Abstract Standard Representations and Tomita Bounded Commutation -/

section AbstractStandardRep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- For a faithful functional `σ`, any cyclic representation realizing `⟪L a Ω, L b Ω⟫ = σ (a⋆ b)`
is injective and isometric. -/
lemma leftRep_injective_of_inner {N : VonNeumannAlgebra H} {σ : N →ₚ[ℂ] ℂ}
    (hfaith : σ.IsFaithful) (L : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : N, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b)) :
    Function.Injective L := by
  intro a b hab
  have h0 : L (a - b) Ω = 0 := by rw [map_sub, hab, sub_self, zero_apply]
  have hsq : σ (star (a - b) * (a - b)) = 0 := by
    rw [← hinner (a - b) (a - b), h0, inner_zero_left]
  exact sub_eq_zero.mp (hfaith (a - b) hsq)

/-- The image `L(N)` of an ultraweakly normal faithful tracial state in any cyclic representation
realizing `⟪L a Ω, L b Ω⟫ = σ (a⋆ b)` equals its double commutant `L(N)''`. -/
theorem leftRep_double_commutant {N : VonNeumannAlgebra H} {σ : N →ₚ[ℂ] ℂ}
    (hσ : σ.IsTracialState) (hfaith : σ.IsFaithful) (huw : IsUltraweakNormLimit σ)
    (L : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : N, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b))
    (hdense : DenseRange (fun a : N ↦ L a Ω)) :
    (L.range : Set (K →L[ℂ] K)).centralizer.centralizer = (L.range : Set (K →L[ℂ] K)) := by
  have hL_inj : Function.Injective L := leftRep_injective_of_inner hfaith L Ω hinner
  have hL_norm : ∀ a : N, ‖L a‖ = ‖a‖ := NonUnitalStarAlgHom.norm_map L hL_inj
  let S : StarSubalgebra ℂ (K →L[ℂ] K) := L.range
  let U : Set (H →WOT[ℂ] H) :=
    ContinuousLinearMapWOT.ofCLM '' ((N : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 1)
  have hU_cpt : IsCompact U := N.isCompact_image_ofCLM_inter_closedBall 0 1
  have hU_mem : ∀ T : U, ContinuousLinearMapWOT.toCLM T.val ∈ N ∧
      ‖ContinuousLinearMapWOT.toCLM T.val‖ ≤ 1 := fun ⟨_, ⟨A, ⟨hAN, hAb⟩, rfl⟩⟩ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hAb
    exact ⟨hAN, hAb⟩
  let g : U → (K →WOT[ℂ] K) := fun T ↦
    ContinuousLinearMapWOT.ofCLM (L ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩)
  have hg_cont : Continuous g := by
    rw [ContinuousLinearMapWOT.continuous_iff]
    intro ξ η
    rw [continuous_iff_continuousAt]
    intro T₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨a, ha⟩ : ∃ a : N, ‖L a Ω - η‖ < ε / (12 * (‖ξ‖ + 1)) := by
      have hr : 0 < ε / (12 * (‖ξ‖ + 1)) := div_pos hε (by positivity)
      obtain ⟨_, ⟨a, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hdense η) (ε / (12 * (‖ξ‖ + 1))) hr
      exact ⟨a, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩
    obtain ⟨b, hb⟩ : ∃ b : N, ‖L b Ω - ξ‖ < ε / (12 * (‖L a Ω‖ + 1)) := by
      have hr : 0 < ε / (12 * (‖L a Ω‖ + 1)) := div_pos hε (by positivity)
      obtain ⟨_, ⟨b, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hdense ξ) (ε / (12 * (‖L a Ω‖ + 1))) hr
      exact ⟨b, by rwa [dist_eq_norm, norm_sub_rev] at hdist⟩
    let c : N := b * star a
    have hδ_pos : 0 < ε / (6 * (‖c‖ + 1)) := div_pos hε (by positivity)
    obtain ⟨n, v, w, hvw⟩ := huw (ε / (6 * (‖c‖ + 1))) hδ_pos
    let φ : (H →WOT[ℂ] H) → ℂ := fun T ↦
      ∑ i : Fin n, ⟪(star c).val (v i), ContinuousLinearMapWOT.toCLM T (w i)⟫_ℂ
    have hφ_cont : Continuous φ := by
      have hterm : ∀ i : Fin n,
          Continuous (fun T : H →WOT[ℂ] H ↦
            ⟪(star c).val (v i), ContinuousLinearMapWOT.toCLM T (w i)⟫_ℂ) :=
        fun i ↦ ContinuousLinearMapWOT.continuous_inner_apply continuous_id (w i) ((star c).val
            (v i))
      have hsum : ∀ s : Finset (Fin n),
          Continuous (fun T : H →WOT[ℂ] H ↦
            ∑ i ∈ s, ⟪(star c).val (v i), ContinuousLinearMapWOT.toCLM T (w i)⟫_ℂ) := fun s ↦ by
        refine Finset.induction_on s (by simpa using continuous_const) fun i s' hi ih ↦ ?_
        convert (hterm i).add ih using 1
        ext T
        exact Finset.sum_insert hi
      exact hsum Finset.univ
    have happrox : ∀ T : U, ‖⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - φ T.val‖ < ε / 3 := by
      intro T
      let x : N := ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩
      have hx_norm : ‖x‖ ≤ 1 := (hU_mem T).2
      have hL_le : ‖L x‖ ≤ 1 := (hL_norm x).le.trans hx_norm
      have h1 : ‖⟪η, L x ξ⟫_ℂ - ⟪L a Ω, L x (L b Ω)⟫_ℂ‖ < ε / 6 := by
        have hsplit : ⟪η, L x ξ⟫_ℂ - ⟪L a Ω, L x (L b Ω)⟫_ℂ =
            ⟪η - L a Ω, L x ξ⟫_ℂ + ⟪L a Ω, L x (ξ - L b Ω)⟫_ℂ := by
          rw [inner_sub_left, map_sub, inner_sub_right]; ring
        rw [hsplit]
        have ht1 : ‖⟪η - L a Ω, L x ξ⟫_ℂ‖ < ε / 12 := by
          have hb1 : ‖η - L a Ω‖ < ε / (12 * (‖ξ‖ + 1)) := by rwa [norm_sub_rev]
          calc ‖⟪η - L a Ω, L x ξ⟫_ℂ‖
              ≤ ‖η - L a Ω‖ * ‖L x ξ‖ := norm_inner_le_norm _ _
            _ ≤ ‖η - L a Ω‖ * (1 * ‖ξ‖) := by gcongr; exact (L x).le_of_opNorm_le hL_le ξ
            _ ≤ ‖η - L a Ω‖ * (‖ξ‖ + 1) := by rw [one_mul]; gcongr; linarith
            _ < (ε / (12 * (‖ξ‖ + 1))) * (‖ξ‖ + 1) :=
                mul_lt_mul_of_pos_right hb1 (by positivity)
            _ = ε / 12 := by field_simp
        have ht2 : ‖⟪L a Ω, L x (ξ - L b Ω)⟫_ℂ‖ < ε / 12 := by
          have hb2 : ‖ξ - L b Ω‖ < ε / (12 * (‖L a Ω‖ + 1)) := by rwa [norm_sub_rev]
          calc ‖⟪L a Ω, L x (ξ - L b Ω)⟫_ℂ‖
              ≤ ‖L a Ω‖ * ‖L x (ξ - L b Ω)‖ := norm_inner_le_norm _ _
            _ ≤ ‖L a Ω‖ * (1 * ‖ξ - L b Ω‖) := by gcongr; exact (L x).le_of_opNorm_le hL_le _
            _ ≤ (‖L a Ω‖ + 1) * ‖ξ - L b Ω‖ := by rw [one_mul]; gcongr; linarith
            _ < (‖L a Ω‖ + 1) * (ε / (12 * (‖L a Ω‖ + 1))) :=
                mul_lt_mul_of_pos_left hb2 (by positivity)
            _ = ε / 12 := by field_simp
        exact (norm_add_le _ _).trans_lt (by linarith)
      have h2 : ‖⟪L a Ω, L x (L b Ω)⟫_ℂ - φ T.val‖ < ε / 6 := by
        have hinner' : ⟪L a Ω, L x (L b Ω)⟫_ℂ = σ (c * x) := by
          rw [← mul_apply_eq_comp, ← map_mul, hinner, ← mul_assoc, hσ.map_mul_comm, mul_assoc]
        have hφx : φ T.val = ∑ i : Fin n, ⟪v i, (c * x).val (w i)⟫_ℂ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪(star c.val) (v i), x.val (w i)⟫_ℂ = ⟪v i, c.val (x.val (w i))⟫_ℂ
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        rw [hinner', hφx]
        calc ‖σ (c * x) - ∑ i : Fin n, ⟪v i, (c * x).val (w i)⟫_ℂ‖
            ≤ (ε / (6 * (‖c‖ + 1))) * ‖c * x‖ := hvw (c * x)
          _ ≤ (ε / (6 * (‖c‖ + 1))) * (‖c‖ * ‖x‖) := by gcongr; exact norm_mul_le c x
          _ ≤ (ε / (6 * (‖c‖ + 1))) * (‖c‖ * 1) := by gcongr
          _ < (ε / (6 * (‖c‖ + 1))) * (‖c‖ + 1) := by
              rw [mul_one]
              exact mul_lt_mul_of_pos_left (by linarith) hδ_pos
          _ = ε / 6 := by field_simp
      have htri := norm_add_le (⟪η, L x ξ⟫_ℂ - ⟪L a Ω, L x (L b Ω)⟫_ℂ)
        (⟪L a Ω, L x (L b Ω)⟫_ℂ - φ T.val)
      rw [sub_add_sub_cancel] at htri
      exact htri.trans_lt (by linarith)
    have hnbhd : {T : U | dist (φ T.val) (φ T₀.val) < ε / 3} ∈ 𝓝 T₀ := by
      have hc : Continuous (fun T : U ↦ φ T.val) := hφ_cont.comp continuous_subtypeVal
      exact (Metric.tendsto_nhds.mp hc.continuousAt) (ε / 3) (by linarith)
    have hsub : {T : U | dist (φ T.val) (φ T₀.val) < ε / 3} ⊆
        {T : U | dist ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ
          ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ < ε} := fun T hT ↦ by
      have ha1 := happrox T
      have ha0 := happrox T₀
      change dist (φ T.val) (φ T₀.val) < ε / 3 at hT
      change dist ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ
        ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ < ε
      rw [dist_eq_norm] at hT ⊢
      have hsplit : ⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ -
            ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ =
          (⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - φ T.val) + (φ T.val - φ T₀.val) +
            (φ T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ) := by ring
      rw [hsplit]
      have ha0' : ‖φ T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ < ε / 3 := by
        rwa [norm_sub_rev]
      calc ‖(⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - φ T.val) + (φ T.val - φ T₀.val) +
              (φ T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ)‖
          ≤ ‖(⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - φ T.val) + (φ T.val - φ T₀.val)‖ +
              ‖φ T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖⟪η, ContinuousLinearMapWOT.toCLM (g T) ξ⟫_ℂ - φ T.val‖ + ‖φ T.val - φ T₀.val‖ +
              ‖φ T₀.val - ⟪η, ContinuousLinearMapWOT.toCLM (g T₀) ξ⟫_ℂ‖ := by
            gcongr; exact norm_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact Filter.mem_of_superset hnbhd hsub
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU_cpt
  have hrange_cpt : IsCompact (Set.range g) := isCompact_range hg_cont
  have himg : Set.range g =
      ContinuousLinearMapWOT.ofCLM '' ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    ext W
    constructor
    · rintro ⟨T, rfl⟩
      let x : N := ⟨ContinuousLinearMapWOT.toCLM T.val, (hU_mem T).1⟩
      refine ⟨L x, ⟨⟨x, rfl⟩, ?_⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, hL_norm x]
      exact (hU_mem T).2
    · rintro ⟨_, ⟨⟨x, rfl⟩, hball⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hball
      change ‖L x‖ ≤ 1 at hball
      rw [hL_norm x] at hball
      have hTU : ContinuousLinearMapWOT.ofCLM x.val ∈ U :=
        ⟨x.val, ⟨x.property, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
      exact ⟨⟨ContinuousLinearMapWOT.ofCLM x.val, hTU⟩, rfl⟩
  have hclosed_ball : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1)) :=
    himg ▸ hrange_cpt.isClosed
  have hball_eq : ((S : Set (K →L[ℂ] K)).centralizer.centralizer ∩ Metric.closedBall 0 1) =
      ((S : Set (K →L[ℂ] K)) ∩ Metric.closedBall 0 1) := by
    have hcl := S.closure_image_ofCLM_inter_closedBall 1
    rw [hclosed_ball.closure_eq] at hcl
    exact (Set.image_injective.mpr ContinuousLinearMapWOT.ofCLM_injective) hcl.symm
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro T hT
  let r : ℝ := ‖T‖ + 1
  have hr : 0 < r := by positivity
  let T₁ : K →L[ℂ] K := ((r⁻¹ : ℝ) : ℂ) • T
  have hT₁_cc : T₁ ∈ (S : Set (K →L[ℂ] K)).centralizer.centralizer := fun W hW ↦ by
    simp only [T₁, smul_mul_assoc, mul_smul_comm, hT W hW]
  have hT₁_ball : T₁ ∈ Metric.closedBall (0 : K →L[ℂ] K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
    linarith
  have hT₁_mem : T₁ ∈ S := (hball_eq ▸ Set.mem_inter hT₁_cc hT₁_ball).1
  have hT_eq : T = (r : ℂ) • T₁ := by
    dsimp [T₁]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hT_eq]
  exact SMulMemClass.smul_mem _ hT₁_mem

/-- **Tomita's bounded commutation theorem** for any concrete standard representation
`(K, L, J, R, Ω)` of an ultraweakly normal faithful tracial state `σ`: every bounded operator on
`K` commuting with `R(N)` belongs to `L(N)`. -/
theorem mem_range_of_commute_rightRep {N : VonNeumannAlgebra H} {σ : N →ₚ[ℂ] ℂ}
    (hσ : σ.IsTracialState) (hfaith : σ.IsFaithful) (huw : IsUltraweakNormLimit σ)
    (L : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : N → (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : N, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b))
    (hdense : DenseRange (fun a : N ↦ L a Ω))
    (hJ_L : ∀ a : N, J (L a Ω) = L (star a) Ω)
    (hR_def : ∀ a : N, ∀ ξ : K, R a ξ = J (L (star a) (J ξ)))
    {T : K →L[ℂ] K} (hT : ∀ b : N, Commute T (R b)) :
    ∃ a : N, T = L a := by
  have hJ_inv : ∀ ξ : K, J (J ξ) = ξ := fun ξ ↦ by
    refine hdense.induction ?_
      (isClosed_eq (J.continuous.comp J.continuous) continuous_id) ξ
    rintro _ ⟨a, rfl⟩
    rw [hJ_L, hJ_L, star_star]
  have hJ_inner : ∀ ξ η : K, ⟪J ξ, J η⟫_ℂ = ⟪η, ξ⟫_ℂ := fun ξ η ↦ by
    refine hdense.induction ?_
      (isClosed_eq (J.continuous.inner continuous_const) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner J.continuous) (continuous_id.inner continuous_const)) η
    rintro _ ⟨b, rfl⟩
    rw [hJ_L, hJ_L, hinner, hinner, star_star, hσ.map_mul_comm]
  have hR_L : ∀ a b : N, R a (L b Ω) = L (b * a) Ω := fun a b ↦ by
    rw [hR_def, hJ_L, ← mul_apply_eq_comp, ← map_mul, hJ_L, star_mul, star_star, star_star]
  have hR_Ω : ∀ a : N, R a Ω = L a Ω := fun a ↦ by
    have h := hR_L a 1
    simpa [map_one] using h
  have hR_star : ∀ a : N, R (star a) = star (R a) := fun a ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ξ η
    calc ⟪R (star a) ξ, η⟫_ℂ
        = ⟪J η, L a (J ξ)⟫_ℂ := by rw [hR_def, star_star, ← hJ_inner, hJ_inv]
      _ = ⟪L (star a) (J η), J ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            ← map_star]
      _ = ⟪ξ, R a η⟫_ℂ := by rw [hR_def, ← hJ_inner, hJ_inv]
  have hcomm_LR : ∀ a b : N, Commute (L a) (R b) := fun a b ↦ by
    rw [commute_iff_eq]
    ext ξ
    refine hdense.induction ?_
      (isClosed_eq (L a * R b).continuous (R b * L a).continuous) ξ
    rintro _ ⟨c, rfl⟩
    change L a (R b (L c Ω)) = R b (L a (L c Ω))
    rw [hR_L, show L a (L (c * b) Ω) = L (a * (c * b)) Ω by rw [map_mul L a (c * b)]; rfl,
      show L a (L c Ω) = L (a * c) Ω by rw [map_mul L a c]; rfl, hR_L, mul_assoc]
  have hJ_fix_R : ∀ A : K →L[ℂ] K, IsSelfAdjoint A → (∀ b : N, Commute A (R b)) →
      J (A Ω) = A Ω := fun A hAsa hAR ↦ by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪J (A Ω), L a Ω⟫_ℂ
        = ⟪J (L a Ω), A Ω⟫_ℂ := by rw [← hJ_inner, hJ_inv]
      _ = ⟪R (star a) Ω, A Ω⟫_ℂ := by rw [hJ_L, hR_Ω]
      _ = ⟪Ω, R a (A Ω)⟫_ℂ := by
          rw [hR_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪Ω, A (R a Ω)⟫_ℂ := by
          have hc := DFunLike.congr_fun (hAR a).eq Ω
          simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪Ω, v⟫_ℂ) hc.symm
      _ = ⟪A Ω, L a Ω⟫_ℂ := by
          rw [hR_Ω, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
  have hJ_fix_L : ∀ B : K →L[ℂ] K, IsSelfAdjoint B → (∀ a : N, Commute B (L a)) →
      J (B Ω) = B Ω := fun B hBsa hBL ↦ by
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪J (B Ω), L a Ω⟫_ℂ
        = ⟪L (star a) Ω, B Ω⟫_ℂ := by rw [← hJ_inner, hJ_inv, hJ_L]
      _ = ⟪Ω, L a (B Ω)⟫_ℂ := by
          rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪Ω, B (L a Ω)⟫_ℂ := by
          have hc := DFunLike.congr_fun (hBL a).eq Ω
          simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪Ω, v⟫_ℂ) hc.symm
      _ = ⟪B Ω, L a Ω⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hBsa.star_eq]
  have hcomm_vec_sa : ∀ A B : K →L[ℂ] K, IsSelfAdjoint A → IsSelfAdjoint B →
      (∀ b : N, Commute A (R b)) → (∀ a : N, Commute B (L a)) → B (A Ω) = A (B Ω) := by
    intro A B hAsa hBsa hAR hBL
    refine ext_inner_right ℂ fun ξ ↦ ?_
    refine hdense.induction ?_
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ξ
    rintro _ ⟨a, rfl⟩
    calc ⟪B (A Ω), L a Ω⟫_ℂ
        = ⟪A Ω, B (L a Ω)⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
              hBsa.star_eq]
      _ = ⟪A Ω, L a (B Ω)⟫_ℂ := by
            have hc := DFunLike.congr_fun (hBL a).eq Ω
            simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪A Ω, v⟫_ℂ) hc
      _ = ⟪J (L a (B Ω)), J (A Ω)⟫_ℂ := by rw [hJ_inner]
      _ = ⟪R (star a) (B Ω), A Ω⟫_ℂ := by
            rw [hJ_fix_R A hAsa hAR, hR_def, star_star, hJ_fix_L B hBsa hBL]
      _ = ⟪B Ω, R a (A Ω)⟫_ℂ := by
            rw [hR_star, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪B Ω, A (R a Ω)⟫_ℂ := by
            have hc := DFunLike.congr_fun (hAR a).eq Ω
            simpa [mul_apply_eq_comp] using congrArg (fun v ↦ ⟪B Ω, v⟫_ℂ) hc.symm
      _ = ⟪A (B Ω), L a Ω⟫_ℂ := by
            rw [hR_Ω, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hAsa.star_eq]
  let half : ℂ := (2 : ℂ)⁻¹
  have hhalf_conj : starRingEnd ℂ half = half := by dsimp [half]; rw [map_inv₀, map_ofNat]
  have hsplit_sa : ∀ X : K →L[ℂ] K,
      ∃ X₁ X₂ : K →L[ℂ] K, IsSelfAdjoint X₁ ∧ IsSelfAdjoint X₂ ∧
        X₁ = half • (X + star X) ∧
        X₂ = (-(half * Complex.I)) • (X - star X) ∧
        X = X₁ + Complex.I • X₂ := fun X ↦ by
    refine ⟨half • (X + star X), (-(half * Complex.I)) • (X - star X), ?_, ?_, rfl, rfl, ?_⟩
    · rw [IsSelfAdjoint, star_smul, RCLike.star_def, hhalf_conj, star_add, star_star, add_comm]
    · rw [IsSelfAdjoint, star_smul, RCLike.star_def, map_neg, map_mul, hhalf_conj,
        Complex.conj_I, star_sub, star_star, mul_neg, neg_neg, neg_smul, ← smul_neg, neg_sub]
    · have hc : Complex.I * (-(half * Complex.I)) = half := by
        rw [mul_neg, ← mul_assoc, mul_comm Complex.I half, mul_assoc, Complex.I_mul_I, mul_neg_one,
          neg_neg]
      have hh : half + half = 1 := by norm_num [half]
      calc X = (half + half) • X := by rw [hh, one_smul]
        _ = half • X + half • star X + (half • X - half • star X) := by rw [add_smul]; abel
        _ = half • (X + star X) + Complex.I • ((-(half * Complex.I)) • (X - star X)) := by
            rw [smul_smul, hc, smul_add, smul_sub]
  have hcomm_vec : ∀ A B : K →L[ℂ] K,
      (∀ b : N, Commute A (R b)) → (∀ a : N, Commute B (L a)) → B (A Ω) = A (B Ω) := by
    intro A B hAR hBL
    have hAR_star : ∀ b : N, Commute (star A) (R b) := fun b ↦ by
      have h := congrArg star (hAR (star b)).eq
      simpa [commute_iff_eq, star_mul, hR_star] using h.symm
    have hBL_star : ∀ a : N, Commute (star B) (L a) := fun a ↦ by
      have h := congrArg star (hBL (star a)).eq
      simpa [commute_iff_eq, star_mul, map_star] using h.symm
    obtain ⟨A₁, A₂, hA₁_sa, hA₂_sa, hA₁_def, hA₂_def, hA_eq⟩ := hsplit_sa A
    obtain ⟨B₁, B₂, hB₁_sa, hB₂_sa, hB₁_def, hB₂_def, hB_eq⟩ := hsplit_sa B
    have hA₁R : ∀ b : N, Commute A₁ (R b) := fun b ↦
      hA₁_def ▸ ((hAR b).add_left (hAR_star b)).smul_left _
    have hA₂R : ∀ b : N, Commute A₂ (R b) := fun b ↦
      hA₂_def ▸ ((hAR b).sub_left (hAR_star b)).smul_left _
    have hB₁L : ∀ a : N, Commute B₁ (L a) := fun a ↦
      hB₁_def ▸ ((hBL a).add_left (hBL_star a)).smul_left _
    have hB₂L : ∀ a : N, Commute B₂ (L a) := fun a ↦
      hB₂_def ▸ ((hBL a).sub_left (hBL_star a)).smul_left _
    have h11 := hcomm_vec_sa A₁ B₁ hA₁_sa hB₁_sa hA₁R hB₁L
    have h12 := hcomm_vec_sa A₁ B₂ hA₁_sa hB₂_sa hA₁R hB₂L
    have h21 := hcomm_vec_sa A₂ B₁ hA₂_sa hB₁_sa hA₂R hB₁L
    have h22 := hcomm_vec_sa A₂ B₂ hA₂_sa hB₂_sa hA₂R hB₂L
    rw [hA_eq, hB_eq]
    simp only [add_apply, smul_apply, map_add, map_smul, h11, h12, h21, h22]
    module
  have hT_cc : T ∈ (L.range : Set (K →L[ℂ] K)).centralizer.centralizer := by
    intro B hB
    have hBL : ∀ a : N, Commute B (L a) := fun a ↦ (hB (L a) ⟨a, rfl⟩).symm
    ext ξ
    refine hdense.induction ?_ (isClosed_eq (B * T).continuous (T * B).continuous) ξ
    rintro _ ⟨b, rfl⟩
    have hTbR : ∀ c : N, Commute (T * L b) (R c) := fun c ↦
      (hT c).mul_left (hcomm_LR b c)
    have hvec := hcomm_vec (T * L b) B hTbR hBL
    have hBb := DFunLike.congr_fun (hBL b).eq Ω
    simp only [mul_apply_eq_comp] at hvec hBb ⊢
    calc B (T (L b Ω)) = T (L b (B Ω)) := hvec
      _ = T (B (L b Ω)) := by rw [← hBb]
  rw [leftRep_double_commutant hσ hfaith huw L Ω hinner hdense] at hT_cc
  rcases hT_cc with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

end AbstractStandardRep

/-! ### Section 4: Existence of a Standard Representation via GNS -/

section GNSExistence

private lemma gns_exists_standardRep_aux.{u} {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {σ : A →ₚ[ℂ] ℂ} (hσ : σ.IsTracialState) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (L : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : A → (K →L[ℂ] K)) (Ω : K),
      (∀ a b : A, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b)) ∧
      DenseRange (fun a : A ↦ L a Ω) ∧
      (∀ a : A, J (L a Ω) = L (star a) Ω) ∧
      (∀ a : A, ∀ ξ : K, R a ξ = J (L (star a) (J ξ))) := by
  have hnorm_star : ∀ a : A, ‖σ.toGNS (star a)‖ = ‖σ.toGNS a‖ := fun a ↦ by
    have hsq : (‖σ.toGNS (star a)‖ ^ 2 : ℂ) = (‖σ.toGNS a‖ ^ 2 : ℂ) := by
      simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
        PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, star_star]
      exact hσ.map_mul_comm a (star a)
    have hsq_r : ‖σ.toGNS (star a)‖ ^ 2 = ‖σ.toGNS a‖ ^ 2 := by
      exact_mod_cast hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r
  let J : σ.GNS →ₗᵢ⋆[ℂ] σ.GNS :=
    LinearMap.extendOfIsometry
      { toFun := fun a ↦ σ.toGNS (star a)
        map_add' := fun a b ↦ by rw [star_add, map_add]
        map_smul' := fun c a ↦ by rw [star_smul, map_smul]; rfl }
      (e := σ.toGNS.toLinearMap)
      σ.denseRange_toGNS
      hnorm_star
  let R : A → (σ.GNS →L[ℂ] σ.GNS) := fun a ↦
    J.toContinuousLinearMap.comp ((σ.gnsStarAlgHom (star a)).comp J.toContinuousLinearMap)
  have hL_Ω : ∀ a : A, σ.gnsStarAlgHom a σ.gnsVector = σ.toGNS a := fun a ↦ by
    rw [PositiveLinearMap.toGNS_apply]
    exact σ.gnsNonUnitalStarAlgHom_apply_gnsVector a
  refine ⟨σ.GNS, inferInstance, inferInstance, inferInstance, σ.gnsStarAlgHom, J, R, σ.gnsVector,
    fun a b ↦ σ.inner_gnsStarAlgHom_gnsVector a b,
    σ.denseRange_gnsStarAlgHom_gnsVector,
    fun a ↦ ?_,
    fun _ _ ↦ rfl⟩
  rw [hL_Ω a, hL_Ω (star a)]
  exact LinearMap.extendOfIsometry_eq _ _ _ a

/-- Existence of a complete standard representation `(K, L, J, R, Ω)` for any tracial state
`σ` on a concrete von Neumann algebra `N`. -/
theorem exists_standardRep.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : VonNeumannAlgebra H} {σ : N →ₚ[ℂ] ℂ}
    (hσ : σ.IsTracialState) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (L : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (R : N → (K →L[ℂ] K)) (Ω : K),
      (∀ a b : N, ⟪L a Ω, L b Ω⟫_ℂ = σ (star a * b)) ∧
      DenseRange (fun a : N ↦ L a Ω) ∧
      (∀ a : N, J (L a Ω) = L (star a) Ω) ∧
      (∀ a : N, ∀ ξ : K, R a ξ = J (L (star a) (J ξ))) :=
  gns_exists_standardRep_aux hσ

/-- If an element of a `ℂ`-algebra `B` commutes with the image of every unitary of a unital
C⋆-algebra `A` under a unital `ℂ`-algebra homomorphism `φ`, then it commutes with the entire
image of `φ`. -/
theorem commute_of_forall_unitary {A B : Type*} [CStarAlgebra A] [Ring B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) {T : B} (hT : ∀ u : unitary A, Commute T (φ u.val)) (a : A) :
    Commute T (φ a) := by
  obtain ⟨u, c, rfl, -⟩ := CStarAlgebra.exists_sum_four_unitary a
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun i _ ↦ ?_
  rw [map_smul]
  exact (hT (u i)).smul_right (c i)

end GNSExistence

end VonNeumannAlgebra
