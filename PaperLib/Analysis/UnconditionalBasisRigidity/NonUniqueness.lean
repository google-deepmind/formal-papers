module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Analysis.BanachLocalTheory.TypeCotype
import PaperLib.Analysis.UnconditionalBasisRigidity.ClassicalTriad
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import TauCeti.Analysis.Normed.Lp.MapCLM

/-!
# Symmetry Obstructions, Direct-Sum Failure, and Pełczyński's $\ell^4$ Non-Uniqueness

This module establishes the negative rigidity theory of unconditional Schauder bases:
1. **Symmetry & direct sums**: uniqueness forces symmetry; for `IsEmpty (X ≃L[𝕜] Y)`,
   `b₁.interleave b₂` is non-symmetric and `X × Y` fails `HasUniqueUnconditionalBasis`.
2. **Sequence products**: `ℓ^p × ℓ^q` (`1 ≤ p < q < ∞`) and `C₀ × ℓ^1`, `C₀ × ℓ^2`, `ℓ^1 × ℓ^2`
   admit normalized unconditional bases while failing `HasUniqueUnconditionalBasis`.
3. **Rademacher $L^4$ projections**: `TauCeti.rademacherL4Embed` and `TauCeti.rademacherL4Proj`
   satisfy `Q_m ∘ J_m = id`, `‖a‖ ≤ ‖J_m a‖ ≤ 3^(1/4) ‖a‖`, and `‖Q_m f‖ ≤ ‖f‖`.
4. **Pełczyński's `ℓ^4(ℕ, ℝ)` decomposition**: `lp.pelczynskiL4Decomp` constructs
   `(lp (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 × ℓ^4(ℕ, ℝ)) ≃L[ℝ] ℓ^4(ℕ, ℝ)`, yielding
   `lp.pelczynskiL4Basis` not permutatively equivalent to `lp.unconditionalBasis`.

## Main declarations

- `NormedSpace.HasUniqueUnconditionalBasis.isSymmetric`,
  `UnconditionalSchauderBasis.not_isSymmetric_interleave`,
  `NormedSpace.not_hasUniqueUnconditionalBasis_prod`
- `lp.isEmpty_continuousLinearEquiv_of_lt`, `lp.exists_isNormalized_unconditionalBasis_prod`,
  `lp.not_hasUniqueUnconditionalBasis_prod_of_lt`,
  `ZeroAtInftyContinuousMap.not_hasUniqueUnconditionalBasis_prod_lp_one`,
  `ZeroAtInftyContinuousMap.not_hasUniqueUnconditionalBasis_prod_lp_two`,
  `lp.not_hasUniqueUnconditionalBasis_one_prod_two`
- `TauCeti.rademacherL4Embed`, `TauCeti.rademacherL4Proj`,
  `TauCeti.rademacherL4Proj_comp_rademacherL4Embed`, `TauCeti.norm_le_norm_rademacherL4Embed`,
  `TauCeti.norm_rademacherL4Embed_le`, `TauCeti.norm_rademacherL4Proj_apply_le`,
  `TauCeti.norm_rademacherL4Proj_le`
- `lp.pelczynskiL4Decomp`, `lp.pelczynskiL4BlockBasis`, `lp.pelczynskiL4IndexEquiv`,
  `lp.pelczynskiL4Basis`, `lp.not_isPermutativelyEquivalent_pelczynskiL4Basis`,
  `lp.exists_not_isPermutativelyEquivalent_lp_four`,
  `lp.not_hasPermutativelyUniqueUnconditionalBasis_lp_four`,
  `lp.not_hasUniqueUnconditionalBasis_lp_four`
-/

public section

noncomputable section

open Filter Finset Function NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace lp

/-- `(1 : ℝ≥0∞) ≤ 4`, recorded as a scoped `Fact` instance for `L^4` sequence and hypercube
spaces. -/
scoped instance instFactOneLeFourENNReal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

end lp

open scoped lp

/-! ### Section 1: Automatic symmetry and interleaved direct-sum failure -/

namespace NormedSpace

/-- Under `HasUniqueUnconditionalBasis β 𝕜 X`, every normalized unconditional basis is symmetric. -/
theorem HasUniqueUnconditionalBasis.isSymmetric {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : HasUniqueUnconditionalBasis β 𝕜 X)
    {b : UnconditionalSchauderBasis β 𝕜 X} (hb : b.IsNormalized) : b.IsSymmetric :=
  (UnconditionalSchauderBasis.isSymmetric_def b).2 fun e ↦
    hasUniqueUnconditionalBasis_def.1 h (b.reindex e) b
      (UnconditionalSchauderBasis.IsNormalized.reindex hb e) hb

end NormedSpace

namespace UnconditionalSchauderBasis

private def paritySwap : ℕ ≃ ℕ :=
  Equiv.natSumNatEquivNat.symm.trans ((Equiv.sumComm ℕ ℕ).trans Equiv.natSumNatEquivNat)

private lemma paritySwap_symm_two_mul_add_one (n : ℕ) : paritySwap.symm (2 * n + 1) = 2 * n := by
  simp [paritySwap]

/-- For `IsEmpty (X ≃L[𝕜] Y)`, `b₁.interleave b₂` on `X × Y` is not symmetric. -/
theorem not_isSymmetric_interleave {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (b₁ : UnconditionalSchauderBasis ℕ 𝕜 X) (b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y)
    (hXY : IsEmpty (X ≃L[𝕜] Y)) : ¬ (b₁.interleave b₂).IsSymmetric := by
  intro hsymm
  obtain ⟨T, hT⟩ := GeneralSchauderBasis.isEquivalent_def _ _ |>.1
    ((isSymmetric_def _).1 hsymm paritySwap)
  have hT_odd (n : ℕ) : T (b₁ n, 0) = (0, b₂ n) := by
    have h := hT (2 * n + 1)
    rwa [coe_reindex, Function.comp_apply, paritySwap_symm_two_mul_add_one, interleave_two_mul,
      interleave_two_mul_add_one] at h
  let U : X →L[𝕜] Y :=
    (ContinuousLinearMap.snd 𝕜 X Y).comp ((T : X × Y →L[𝕜] X × Y).comp (.inl 𝕜 X Y))
  let V : Y →L[𝕜] X :=
    (ContinuousLinearMap.fst 𝕜 X Y).comp ((T.symm : X × Y →L[𝕜] X × Y).comp (.inr 𝕜 X Y))
  have hT_fst_zero :
      (ContinuousLinearMap.fst 𝕜 X Y).comp ((T : X × Y →L[𝕜] X × Y).comp (.inl 𝕜 X Y)) = 0 :=
    ContinuousLinearMap.ext_on b₁.dense_span (by rintro _ ⟨n, rfl⟩; simp [hT_odd n])
  have hT_inl (x : X) : T (x, 0) = (0, U x) := Prod.ext (DFunLike.congr_fun hT_fst_zero x) rfl
  have hTsymm_snd_zero :
      (ContinuousLinearMap.snd 𝕜 X Y).comp ((T.symm : X × Y →L[𝕜] X × Y).comp (.inr 𝕜 X Y)) = 0 :=
    ContinuousLinearMap.ext_on b₂.dense_span (by
      rintro _ ⟨n, rfl⟩; simp [T.symm_apply_eq.mpr (hT_odd n).symm])
  have hTsymm_inr (y : Y) : T.symm (0, y) = (V y, 0) :=
    Prod.ext rfl (DFunLike.congr_fun hTsymm_snd_zero y)
  refine hXY.false (ContinuousLinearEquiv.ofContinuousLinearMap U V
    (ContinuousLinearMap.ext fun y ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_))
  · have h1 := T.apply_symm_apply (0, y); rw [hTsymm_inr y, hT_inl (V y)] at h1
    exact congrArg Prod.snd h1
  · have h1 := T.symm_apply_apply (x, 0); rw [hT_inl x, hTsymm_inr (U x)] at h1
    exact congrArg Prod.fst h1

end UnconditionalSchauderBasis

namespace NormedSpace

/-- Non-isomorphic spaces with normalized `ℕ`-bases yield `¬ HasUniqueUnconditionalBasis ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_prod {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {b₁ : UnconditionalSchauderBasis ℕ 𝕜 X} {b₂ : UnconditionalSchauderBasis ℕ 𝕜 Y}
    (hb₁ : b₁.IsNormalized) (hb₂ : b₂.IsNormalized) (hXY : IsEmpty (X ≃L[𝕜] Y)) :
    ¬ HasUniqueUnconditionalBasis ℕ 𝕜 (X × Y) :=
  fun h ↦ b₁.not_isSymmetric_interleave b₂ hXY
    (h.isSymmetric (UnconditionalSchauderBasis.IsNormalized.interleave hb₁ hb₂))

end NormedSpace

/-! ### Section 2: Failure of unconditional basis uniqueness on `ℓ^p × ℓ^q` and triad products -/

namespace lp

private lemma hasCotype_two_lp_of_le_two {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr₂ : r ≤ 2) :
    TauCeti.HasCotype ℓ^r(ℕ, ℝ) 2 (Real.toNNReal √2) := by
  have hr_ne_zero : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hr₂
  have hp_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne_zero hr_top
  have hp1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top (Fact.out : 1 ≤ r)
  have hp_le_two : r.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hr₂
  set s : ℝ := 2 / r.toReal
  have hs1 : 1 ≤ s := (one_le_div hp_pos).2 hp_le_two
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hs_fact : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs1⟩
  have hs_toReal : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs0.le
  rw [TauCeti.hasCotype_iff]; intro n y; rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hfin (F : Finset ℕ) :
      (∑ i : Fin n, (∑ k ∈ F, ‖y i k‖ ^ r.toReal) ^ s) ^ (1 / s) ≤
        (√2 * TauCeti.rademacherSecondMoment y) ^ r.toReal := by
    let u : ℕ → PiLp (ENNReal.ofReal s) (fun _ : Fin n ↦ ℝ) :=
      fun k ↦ WithLp.toLp (ENNReal.ofReal s) (fun i : Fin n ↦ ‖y i k‖ ^ r.toReal)
    have hlhs : ‖∑ k ∈ F, u k‖ =
        (∑ i : Fin n, (∑ k ∈ F, ‖y i k‖ ^ r.toReal) ^ s) ^ (1 / s) := by
      rw [PiLp.norm_eq_sum (by rwa [hs_toReal]), hs_toReal]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      have hsum_apply : (∑ k ∈ F, u k).ofLp i = ∑ k ∈ F, ‖y i k‖ ^ r.toReal :=
        map_sum ({ toFun := fun v ↦ v.ofLp i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
          PiLp (ENNReal.ofReal s) (fun _ : Fin n ↦ ℝ) →+ ℝ) u F
      rw [hsum_apply,
        Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    have hterm (k : ℕ) : ‖u k‖ ≤ (√2) ^ r.toReal *
        𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • (y i k)‖ ^ r.toReal := by
      have hu : ‖u k‖ = ‖WithLp.toLp 2 (fun i : Fin n ↦ y i k)‖ ^ r.toReal := by
        rw [PiLp.norm_eq_sum (by rwa [hs_toReal]), hs_toReal, PiLp.norm_eq_of_L2,
          Real.sqrt_eq_rpow, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
          show 1 / 2 * r.toReal = 1 / s by dsimp [s]; field_simp [hp_pos.ne']]
        congr 1; refine sum_congr rfl fun i _ ↦ ?_
        change |‖y i k‖ ^ r.toReal| ^ s = ‖y i k‖ ^ 2
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (norm_nonneg _),
          show r.toReal * s = 2 by dsimp [s]; field_simp [hp_pos.ne'], Real.rpow_two]
      have hkh :=
        PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
          (y · k)
      rw [one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 two_pos), mul_comm] at hkh
      have hpow := Real.rpow_le_rpow (PiLp.norm_nonneg' _) (hkh.trans
        (mul_le_mul_of_nonneg_left (TauCeti.rademacherMoment_mono zero_lt_one hp1 _)
          (Real.sqrt_nonneg 2))) hp_pos.le
      rwa [Real.mul_rpow (Real.sqrt_nonneg 2) (TauCeti.rademacherMoment_nonneg_khintchine _ _),
        TauCeti.rademacherMoment_rpow_khintchine hp_pos.ne', ← hu] at hpow
    have hstep1 : ∑ k ∈ F, ‖u k‖ ≤ (√2) ^ r.toReal *
        𝔼 ε : Fin n → ℤˣ, ∑ k ∈ F, ‖(∑ i : Fin n, ε i • y i) k‖ ^ r.toReal := by
      refine (sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
      rw [← mul_sum, ← expect_sum_comm]
      congr 1; refine expect_congr rfl fun ε _ ↦ sum_congr rfl fun k _ ↦ ?_
      change _ = ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) r k (∑ i : Fin n, ε i • y i)‖ ^ r.toReal
      rw [map_sum]; simp [Units.smul_def]
    have hstep2 : (√2) ^ r.toReal *
        𝔼 ε : Fin n → ℤˣ, ∑ k ∈ F, ‖(∑ i : Fin n, ε i • y i) k‖ ^ r.toReal ≤
        (√2 * TauCeti.rademacherSecondMoment y) ^ r.toReal := by
      refine (mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦
        lp.sum_rpow_le_norm_rpow hp_pos (∑ i, ε i • y i) F) (by positivity)).trans ?_
      rw [← TauCeti.rademacherMoment_rpow_khintchine hp_pos.ne',
        ← Real.mul_rpow (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg_khintchine _ _)]
      refine Real.rpow_le_rpow
        (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherMoment_nonneg_khintchine _ _))
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hp_pos.le
      simpa using TauCeti.rademacherMoment_mono hp_pos hp_le_two y
    exact (hlhs ▸ norm_sum_le F u).trans (hstep1.trans hstep2)
  have htend : Tendsto
      (fun F : Finset ℕ ↦ (∑ i : Fin n, (∑ k ∈ F, ‖y i k‖ ^ r.toReal) ^ s) ^ (1 / s))
      atTop (𝓝 (‖WithLp.toLp 2 y‖ ^ r.toReal)) := by
    have htarget : ‖WithLp.toLp 2 y‖ ^ r.toReal =
        (∑ i : Fin n, (‖y i‖ ^ r.toReal) ^ s) ^ (1 / s) := by
      rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
        show 1 / 2 * r.toReal = 1 / s by dsimp [s]; field_simp [hp_pos.ne']]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _),
        show r.toReal * s = 2 by dsimp [s]; field_simp [hp_pos.ne'], Real.rpow_two]
    rw [htarget]
    refine ((Real.continuousAt_rpow_const _ (1 / s) (Or.inr (by positivity))).tendsto).comp
      (tendsto_finsetSum univ fun i _ ↦
        ((Real.continuousAt_rpow_const _ s (Or.inr hs0.le)).tendsto).comp ?_)
    rw [lp.norm_rpow_eq_tsum hp_pos (y i)]
    exact ((lp.memℓp (y i)).summable hp_pos).hasSum
  exact (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
    (mul_nonneg (Real.sqrt_nonneg _) (TauCeti.rademacherSecondMoment_nonneg y)) hp_pos).1
    (le_of_tendsto htend (Eventually.of_forall hfin))

/-- For exponents `1 ≤ p < q < ∞`, `ℓ^p(ℕ, ℝ)` and `ℓ^q(ℕ, ℝ)` are not `ℝ`-linearly isomorphic. -/
theorem isEmpty_continuousLinearEquiv_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (hq : q ≠ ∞) : IsEmpty (ℓ^p(ℕ, ℝ) ≃L[ℝ] ℓ^q(ℕ, ℝ)) :=
  ⟨fun U ↦ by
    have hp : p ≠ ∞ := ne_top_of_lt hpq
    rcases le_or_gt q 2 with hq2 | hq2
    · exact hpq.not_ge
        (((TauCeti.hasType_lp (𝕜 := ℝ) (κ := ℕ) hq2).of_continuousLinearEquiv U).le_of_lp hp)
    · rcases le_total p 2 with hp2 | h2p
      · exact hq2.not_ge
          (((hasCotype_two_lp_of_le_two hp2).of_continuousLinearEquiv U.symm).le_of_lp hq)
      · exact hpq.not_ge (((TauCeti.hasCotype_lp (𝕜 := ℝ) (κ := ℕ) h2p hp).of_continuousLinearEquiv
          U.symm).le_of_lp hq)⟩

/-- For `1 ≤ p, q < ∞`, `ℓ^p(ℕ, ℝ) × ℓ^q(ℕ, ℝ)` admits a normalized unconditional basis. -/
theorem exists_isNormalized_unconditionalBasis_prod {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ∞) (hq : q ≠ ∞) :
    ∃ b : UnconditionalSchauderBasis ℕ ℝ (ℓ^p(ℕ, ℝ) × ℓ^q(ℕ, ℝ)), b.IsNormalized :=
  ⟨(lp.unconditionalBasis hp).interleave (lp.unconditionalBasis hq),
    UnconditionalSchauderBasis.IsNormalized.interleave
      (lp.isNormalized_unconditionalBasis hp) (lp.isNormalized_unconditionalBasis hq)⟩

/-- For `1 ≤ p < q < ∞`, `ℓ^p(ℕ, ℝ) × ℓ^q(ℕ, ℝ)` fails `HasUniqueUnconditionalBasis ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_prod_of_lt {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p < q) (hq : q ≠ ∞) :
    ¬ NormedSpace.HasUniqueUnconditionalBasis ℕ ℝ (ℓ^p(ℕ, ℝ) × ℓ^q(ℕ, ℝ)) :=
  NormedSpace.not_hasUniqueUnconditionalBasis_prod
    (lp.isNormalized_unconditionalBasis (ne_top_of_lt hpq))
    (lp.isNormalized_unconditionalBasis hq) (lp.isEmpty_continuousLinearEquiv_of_lt hpq hq)

end lp

section TriadProducts

namespace ZeroAtInftyContinuousMap

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)` admits a normalized `ℕ`-indexed unconditional basis. -/
theorem exists_isNormalized_unconditionalBasis_prod_lp_one {𝕜 : Type*} [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)), b.IsNormalized :=
  ⟨unconditionalBasis.interleave (lp.unconditionalBasis ENNReal.one_ne_top),
    UnconditionalSchauderBasis.IsNormalized.interleave isNormalized_unconditionalBasis
      (lp.isNormalized_unconditionalBasis ENNReal.one_ne_top)⟩

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)` fails `HasUniqueUnconditionalBasis ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_prod_lp_one {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasUniqueUnconditionalBasis ℕ 𝕜 (C₀(ℕ, 𝕜) × ℓ^1(ℕ, 𝕜)) :=
  NormedSpace.not_hasUniqueUnconditionalBasis_prod isNormalized_unconditionalBasis
    (lp.isNormalized_unconditionalBasis ENNReal.one_ne_top) isEmpty_continuousLinearEquiv_lp_one

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)` admits a normalized `ℕ`-indexed unconditional basis. -/
theorem exists_isNormalized_unconditionalBasis_prod_lp_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (C₀(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)), b.IsNormalized :=
  ⟨unconditionalBasis.interleave (lp.unconditionalBasis ENNReal.ofNat_ne_top),
    UnconditionalSchauderBasis.IsNormalized.interleave isNormalized_unconditionalBasis
      (lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top)⟩

/-- Over `ℝ` or `ℂ`, `C₀(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)` fails `HasUniqueUnconditionalBasis ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_prod_lp_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasUniqueUnconditionalBasis ℕ 𝕜 (C₀(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)) :=
  NormedSpace.not_hasUniqueUnconditionalBasis_prod isNormalized_unconditionalBasis
    (lp.isNormalized_unconditionalBasis ENNReal.ofNat_ne_top) isEmpty_continuousLinearEquiv_lp_two

end ZeroAtInftyContinuousMap

namespace lp

/-- Over `ℝ` or `ℂ`, `ℓ^1(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)` admits a normalized `ℕ`-indexed unconditional basis. -/
theorem exists_isNormalized_unconditionalBasis_one_prod_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ b : UnconditionalSchauderBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)), b.IsNormalized :=
  ⟨(unconditionalBasis ENNReal.one_ne_top).interleave (unconditionalBasis ENNReal.ofNat_ne_top),
    UnconditionalSchauderBasis.IsNormalized.interleave
      (isNormalized_unconditionalBasis ENNReal.one_ne_top)
      (isNormalized_unconditionalBasis ENNReal.ofNat_ne_top)⟩

/-- Over `ℝ` or `ℂ`, `ℓ^1(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)` fails `HasUniqueUnconditionalBasis ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_one_prod_two {𝕜 : Type*} [RCLike 𝕜] :
    ¬ NormedSpace.HasUniqueUnconditionalBasis ℕ 𝕜 (ℓ^1(ℕ, 𝕜) × ℓ^2(ℕ, 𝕜)) :=
  NormedSpace.not_hasUniqueUnconditionalBasis_prod
    (isNormalized_unconditionalBasis ENNReal.one_ne_top)
    (isNormalized_unconditionalBasis ENNReal.ofNat_ne_top) isEmpty_continuousLinearEquiv_one_two

end lp

end TriadProducts

/-! ### Section 3: Complemented Rademacher Hilbert subspaces in discrete $L^4$ hypercubes -/

private lemma piLp_four_norm_pow_four {ι : Type*} [Fintype ι] (x : PiLp 4 (fun _ : ι ↦ ℝ)) :
    ‖x‖ ^ 4 = ∑ i : ι, (x i) ^ 4 := by
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hp4 : ‖x‖ ^ (4 : ℝ) = ∑ i : ι, ‖x i‖ ^ (4 : ℝ) := by
    rw [PiLp.norm_eq_sum (by rw [h4]; positivity), h4,
      ← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  rw [← Real.rpow_ofNat ‖x‖ 4, hp4]
  exact sum_congr rfl fun i _ ↦ by
    rw [Real.rpow_ofNat, Real.norm_eq_abs, (by decide : Even 4).pow_abs]

namespace TauCeti

/-- The Rademacher linear embedding `J_m : ℓ^2_m(ℝ) →L[ℝ] ℓ^4(Ω_m, ℝ)` into `Ω_m = Fin m → ℤˣ`. -/
def rademacherL4Embed (m : ℕ) :
    PiLp 2 (fun _ : Fin m ↦ ℝ) →L[ℝ] PiLp 4 (fun _ : Fin m → ℤˣ ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ WithLp.toLp 4 fun ε ↦ (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ k, a.ofLp k * (ε k : ℝ)
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by
        simp only [PiLp.add_apply, add_mul, sum_add_distrib, mul_add]
      map_smul' := fun c a ↦ PiLp.ext fun ε ↦ by
        change (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ k, (c * a.ofLp k) * (ε k : ℝ) =
          c * ((2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ k, a.ofLp k * (ε k : ℝ))
        simp_rw [mul_assoc c]; rw [← mul_sum, mul_left_comm] }

/-- Evaluating `rademacherL4Embed m a` at sign vector `ε` gives
`2 ^ (-(m : ℝ) / 4) * ∑ k, a k * (ε k : ℝ)`. -/
@[simp, grind =] theorem rademacherL4Embed_apply (m : ℕ) (a : PiLp 2 (fun _ : Fin m ↦ ℝ))
    (ε : Fin m → ℤˣ) :
    rademacherL4Embed m a ε = (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ k : Fin m, a k * (ε k : ℝ) := (rfl)

/-- The Rademacher linear projection `Q_m : ℓ^4(Ω_m, ℝ) →L[ℝ] ℓ^2_m(ℝ)` scaled by `2^(-3m/4)`. -/
def rademacherL4Proj (m : ℕ) :
    PiLp 4 (fun _ : Fin m → ℤˣ ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f ↦ WithLp.toLp 2 fun k ↦
        (2 : ℝ) ^ (-3 * (m : ℝ) / 4) * ∑ ε, (ε k : ℝ) * f.ofLp ε
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ by simp only [PiLp.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c f ↦ PiLp.ext fun k ↦ by
        change (2 : ℝ) ^ (-3 * (m : ℝ) / 4) * ∑ ε : Fin m → ℤˣ, (ε k : ℝ) * (c * f.ofLp ε) =
          c * ((2 : ℝ) ^ (-3 * (m : ℝ) / 4) * ∑ ε : Fin m → ℤˣ, (ε k : ℝ) * f.ofLp ε)
        simp_rw [show ∀ ε : Fin m → ℤˣ, (ε k : ℝ) * (c * f.ofLp ε) = c * ((ε k : ℝ) * f.ofLp ε)
          from fun _ ↦ by ring, ← mul_sum, mul_left_comm] }

/-- Evaluating `rademacherL4Proj m f` at coordinate `k` gives
`2 ^ (-3 * (m : ℝ) / 4) * ∑ ε, (ε k : ℝ) * f ε`. -/
@[simp, grind =] theorem rademacherL4Proj_apply (m : ℕ) (f : PiLp 4 (fun _ : Fin m → ℤˣ ↦ ℝ))
    (k : Fin m) :
    rademacherL4Proj m f k = (2 : ℝ) ^ (-3 * (m : ℝ) / 4) * ∑ ε : Fin m → ℤˣ, (ε k : ℝ) * f ε :=
  (rfl)

/-- `rademacherL4Proj m` is a left inverse to `rademacherL4Embed m`. -/
@[simp, grind =] theorem rademacherL4Proj_comp_rademacherL4Embed (m : ℕ) :
    (rademacherL4Proj m).comp (rademacherL4Embed m) =
      ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin m ↦ ℝ)) := by
  ext a k; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    rademacherL4Proj_apply, rademacherL4Embed_apply]
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = (2 : ℝ) ^ m := by simp
  have hpow : (2 : ℝ) ^ (-3 * (m : ℝ) / 4) * (2 : ℝ) ^ (-(m : ℝ) / 4) = ((2 : ℝ) ^ m)⁻¹ := by
    rw [← Real.rpow_add two_pos, show -3 * (m : ℝ) / 4 + -(m : ℝ) / 4 = -(m : ℝ) by ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have hsum : (∑ ε : Fin m → ℤˣ, (ε k : ℝ) * ((2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ j, a j * (ε j : ℝ))) =
      (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ j, a j * ∑ ε : Fin m → ℤˣ, (ε k : ℝ) * (ε j : ℝ) := by
    rw [show (∑ ε : Fin m → ℤˣ, (ε k : ℝ) * ((2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ j, a j * (ε j : ℝ))) =
        ∑ ε : Fin m → ℤˣ, (2 : ℝ) ^ (-(m : ℝ) / 4) * ∑ j, a j * ((ε k : ℝ) * (ε j : ℝ)) from
      sum_congr rfl fun _ _ ↦ by
        rw [← mul_left_comm, mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring,
      ← mul_sum, sum_comm]
    congr 1; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  have horth (j : Fin m) :
      (∑ ε : Fin m → ℤˣ, (ε k : ℝ) * (ε j : ℝ)) = (2 : ℝ) ^ m * if k = j then 1 else 0 := by
    have hexp := expect_units_apply_mul_apply (ι := Fin m) k j
    rw [Fintype.expect_eq_sum_div_card, hcard, div_eq_iff (by positivity)] at hexp; linarith
  rw [hsum, ← mul_assoc, hpow]; simp_rw [horth]
  rw [show (∑ j : Fin m, a j * ((2 : ℝ) ^ m * if k = j then 1 else 0)) =
      ∑ j : Fin m, (2 : ℝ) ^ m * (if k = j then a j else 0) from
    sum_congr rfl fun _ _ ↦ by split_ifs <;> ring, ← mul_sum,
    inv_mul_cancel_left₀ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  simp

private lemma norm_rademacherL4Embed_pow_four (m : ℕ) (a : PiLp 2 (fun _ : Fin m ↦ ℝ)) :
    ‖rademacherL4Embed m a‖ ^ 4 = 𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * a k) ^ 4 := by
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = (2 : ℝ) ^ m := by simp
  have hpow : ((2 : ℝ) ^ (-(m : ℝ) / 4)) ^ 4 = ((2 : ℝ) ^ m)⁻¹ := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
      show -(m : ℝ) / 4 * 4 = -(m : ℝ) by ring, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [piLp_four_norm_pow_four, Fintype.expect_eq_sum_div_card, hcard, div_eq_inv_mul, ← hpow,
    mul_sum]
  exact sum_congr rfl fun ε _ ↦ by
    rw [rademacherL4Embed_apply, mul_pow]; congr 2; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Lower norm bound `‖a‖ ≤ ‖rademacherL4Embed m a‖` for all `a ∈ ℓ^2_m(ℝ)`. -/
theorem norm_le_norm_rademacherL4Embed (m : ℕ) (a : PiLp 2 (fun _ : Fin m ↦ ℝ)) :
    ‖a‖ ≤ ‖rademacherL4Embed m a‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 4 ≠ 0)).1 ?_
  rw [norm_rademacherL4Embed_pow_four]
  have h2 : ‖a‖ ^ 2 = 𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * a k) ^ 2 := by
    have hexp := expect_norm_sum_units_smul_sq ℝ (fun k : Fin m ↦ a k)
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) a
    simp only [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] at hexp hsq
    exact hsq.trans hexp.symm
  have hcs := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → ℤˣ))
    (fun _ ↦ (1 : ℝ)) (fun ε ↦ (∑ k : Fin m, (ε k : ℝ) * a k) ^ 2)
  simp only [one_mul, one_pow, expect_const univ_nonempty,
    show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun _ ↦ by ring] at hcs
  rwa [show ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 by ring, h2]

/-- Khintchine upper norm bound `‖rademacherL4Embed m a‖ ≤ 3^(1/4) * ‖a‖` for all `a ∈ ℓ^2_m(ℝ)`. -/
theorem norm_rademacherL4Embed_le (m : ℕ) (a : PiLp 2 (fun _ : Fin m ↦ ℝ)) :
    ‖rademacherL4Embed m a‖ ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ‖a‖ := by
  have h3 : 0 ≤ (3 : ℝ) ^ (1 / 4 : ℝ) * ‖a‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) h3 (by decide : 4 ≠ 0)).1 ?_
  rw [norm_rademacherL4Embed_pow_four, mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 4,
    ← Real.rpow_mul (by positivity), show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  exact expect_sum_units_smul_pow_four_le (fun k : Fin m ↦ a k)

/-- Contractive norm bound `‖rademacherL4Proj m f‖ ≤ ‖f‖` for all `f ∈ ℓ^4(Ω_m, ℝ)`. -/
theorem norm_rademacherL4Proj_apply_le (m : ℕ) (f : PiLp 4 (fun _ : Fin m → ℤˣ ↦ ℝ)) :
    ‖rademacherL4Proj m f‖ ≤ ‖f‖ := by
  set b := rademacherL4Proj m f
  rcases (norm_nonneg b).eq_or_lt with hb0 | hb_pos
  · exact hb0 ▸ norm_nonneg f
  refine le_of_mul_le_mul_left ?_ hb_pos
  have hcard : (Fintype.card (Fin m → ℤˣ) : ℝ) = (2 : ℝ) ^ m := by simp
  have hb_sq : ‖b‖ * ‖b‖ = ∑ k : Fin m, b k * rademacherL4Proj m f k := by
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) b
    rw [sq] at hsq; exact hsq.trans (sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq])
  set g : (Fin m → ℤˣ) → ℝ := fun ε ↦ (2 : ℝ) ^ ((m : ℝ) / 4) * f ε
  have hg4 : 𝔼 ε : Fin m → ℤˣ, g ε ^ 4 = ‖f‖ ^ 4 := by
    have hpow : ((2 : ℝ) ^ ((m : ℝ) / 4)) ^ 4 = (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
        show (m : ℝ) / 4 * 4 = (m : ℝ) by ring, Real.rpow_natCast]
    rw [Fintype.expect_eq_sum_div_card, hcard, piLp_four_norm_pow_four,
      div_eq_iff (by positivity), sum_mul]
    exact sum_congr rfl fun _ _ ↦ by dsimp [g]; rw [mul_pow, hpow, mul_comm]
  have hpair : ∑ k : Fin m, b k * rademacherL4Proj m f k =
      𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * b k) * g ε := by
    have hpow : (2 : ℝ) ^ (-3 * (m : ℝ) / 4) = ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ ((m : ℝ) / 4) := by
      rw [← Real.rpow_natCast 2 m, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
      congr 1; ring
    rw [Fintype.expect_eq_sum_div_card, hcard, div_eq_inv_mul]
    simp_rw [rademacherL4Proj_apply, hpow]
    calc _ = ∑ k : Fin m, ((2 : ℝ) ^ m)⁻¹ * ∑ ε : Fin m → ℤˣ,
            ((ε k : ℝ) * b k) * ((2 : ℝ) ^ ((m : ℝ) / 4) * f ε) :=
          sum_congr rfl fun k _ ↦ by
            rw [mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun ε _ ↦ by dsimp; ring
      _ = ((2 : ℝ) ^ m)⁻¹ * ∑ ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * b k) * g ε := by
          rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun ε _ ↦ (sum_mul _ _ _).symm
  have hcs1 : (𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * b k) * g ε) ≤
      ‖b‖ * √(𝔼 ε : Fin m → ℤˣ, g ε ^ 2) := by
    have h1 := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → ℤˣ))
      (fun ε ↦ ∑ k : Fin m, (ε k : ℝ) * b k) g
    have hb2 : 𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * b k) ^ 2 = ‖b‖ ^ 2 := by
      have hexp := expect_norm_sum_units_smul_sq ℝ (fun k : Fin m ↦ b k)
      have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) b
      simp only [Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] at hexp hsq
      exact hexp.trans hsq.symm
    rw [hb2] at h1
    rcases le_or_gt (𝔼 ε : Fin m → ℤˣ, (∑ k : Fin m, (ε k : ℝ) * b k) * g ε) 0 with hneg | hpos
    · exact hneg.trans (by positivity)
    exact (sq_le_sq₀ hpos.le (by positivity)).1
      (by rwa [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)])
  have hcs2 : √(𝔼 ε : Fin m → ℤˣ, g ε ^ 2) ≤ ‖f‖ := by
    have h2 := expect_mul_sq_le_sq_mul_sq (univ : Finset (Fin m → ℤˣ))
      (fun _ ↦ (1 : ℝ)) (fun ε ↦ g ε ^ 2)
    have hp4 : ∀ ε : Fin m → ℤˣ, (g ε ^ 2) ^ 2 = g ε ^ 4 := fun _ ↦ by ring
    simp only [one_mul, one_pow, expect_const univ_nonempty, hp4, hg4] at h2
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg f,
      (sq_le_sq₀ (expect_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg ‖f‖)).1
        (by rwa [show (‖f‖ ^ 2) ^ 2 = ‖f‖ ^ 4 by ring])⟩
  exact (hb_sq.trans hpair).trans_le (hcs1.trans (mul_le_mul_of_nonneg_left hcs2 hb_pos.le))

/-- Operator norm bound `‖rademacherL4Proj m‖ ≤ 1`. -/
theorem norm_rademacherL4Proj_le (m : ℕ) : ‖rademacherL4Proj m‖ ≤ 1 :=
  (rademacherL4Proj m).opNorm_le_bound zero_le_one fun f ↦ by
    simpa using norm_rademacherL4Proj_apply_le m f

end TauCeti

/-! ### Section 4: Pełczyński's decomposition of `ℓ^4(ℕ, ℝ)` and permutative non-uniqueness -/

namespace lp

private abbrev CubeIdx : Type := Σ p : ℕ × ℕ, (Fin (p.2 + 1) → ℤˣ)

private abbrev CubeSpace : Type := lp (fun p : ℕ × ℕ ↦ PiLp 4 (fun _ : Fin (p.2 + 1) → ℤˣ ↦ ℝ)) 4

private abbrev HilbInf : Type := lp (fun p : ℕ × ℕ ↦ PiLp 2 (fun _ : Fin (p.2 + 1) ↦ ℝ)) 4

private abbrev HilbSeq : Type := lp (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4

private abbrev BlockIdx : Type := Σ k : ℕ, Fin (k + 1)

private instance : Infinite CubeIdx :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨(n, 0), fun _ ↦ 1⟩ : CubeIdx))
    (fun _ _ h ↦ by injection h with hp _; injection hp)

private instance : Infinite (BlockIdx ⊕ ℕ) := Infinite.of_injective Sum.inr Sum.inr_injective

private def natEquivCubeIdx : ℕ ≃ CubeIdx :=
  (nonempty_equiv_of_countable (α := ℕ) (β := CubeIdx)).some

/-- Enumeration `((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ) ≃ ℕ` reindexing the basis of `G × ℓ^4(ℕ, ℝ)`. -/
def pelczynskiL4IndexEquiv : ((Σ k : ℕ, Fin (k + 1)) ⊕ ℕ) ≃ ℕ :=
  (nonempty_equiv_of_countable (α := BlockIdx ⊕ ℕ) (β := ℕ)).some

private def l4EquivCubeSpace : ℓ^4(ℕ, ℝ) ≃ₗᵢ[ℝ] CubeSpace := by
  let e := natEquivCubeIdx
  have h4 : 0 < (4 : ℝ≥0∞).toReal := by norm_num
  have h4' : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hsum_to (x : ℓ^4(ℕ, ℝ)) (s : Finset (ℕ × ℕ)) :
      ∑ p ∈ s,
        ‖WithLp.toLp 4 (fun ε : Fin (p.2 + 1) → ℤˣ ↦ x (e.symm ⟨p, ε⟩))‖ ^ (4 : ℝ≥0∞).toReal ≤
          ‖x‖ ^ (4 : ℝ≥0∞).toReal := by
    let S : Finset ℕ := (s.sigma fun _ ↦ univ).map e.symm.toEmbedding
    have hsum : ∑ p ∈ s,
        ‖WithLp.toLp 4 (fun ε : Fin (p.2 + 1) → ℤˣ ↦ x (e.symm ⟨p, ε⟩))‖ ^ (4 : ℝ≥0∞).toReal =
        ∑ n ∈ S, ‖x n‖ ^ (4 : ℝ≥0∞).toReal := by
      rw [h4']; simp only [S, sum_map, Function.Embedding.coeFn_mk, sum_sigma]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [Real.rpow_ofNat, piLp_four_norm_pow_four]
      exact sum_congr rfl fun _ _ ↦ by
        rw [Real.rpow_ofNat, Real.norm_eq_abs, (by decide : Even 4).pow_abs]
    exact hsum.le.trans (lp.sum_rpow_le_norm_rpow h4 x S)
  have hsum_inv (y : CubeSpace) (s : Finset ℕ) :
      ∑ n ∈ s, ‖(y (e n).1).ofLp (e n).2‖ ^ (4 : ℝ≥0∞).toReal ≤ ‖y‖ ^ (4 : ℝ≥0∞).toReal := by
    classical
    let P : Finset (ℕ × ℕ) := s.image fun n ↦ (e n).1
    let T : Finset CubeIdx := P.sigma fun _ ↦ univ
    have hsub : s.map e.toEmbedding ⊆ T := fun q hq ↦ by
      obtain ⟨n, hn, rfl⟩ := mem_map.1 hq; exact mem_sigma.2 ⟨mem_image_of_mem _ hn, mem_univ _⟩
    have hsum : ∑ q ∈ T, ‖(y q.1).ofLp q.2‖ ^ (4 : ℝ≥0∞).toReal =
        ∑ p ∈ P, ‖y p‖ ^ (4 : ℝ≥0∞).toReal := by
      rw [sum_sigma, h4']; refine sum_congr rfl fun p _ ↦ ?_
      rw [Real.rpow_ofNat, piLp_four_norm_pow_four]
      exact sum_congr rfl fun _ _ ↦ by
        rw [Real.rpow_ofNat, Real.norm_eq_abs, (by decide : Even 4).pow_abs]
    exact ((sum_map s e.toEmbedding _).symm.le.trans
      (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)).trans
      (hsum.le.trans (lp.sum_rpow_le_norm_rpow h4 y P))
  refine
    { toFun := fun x ↦ ⟨fun p ↦ WithLp.toLp 4 (fun ε ↦ x (e.symm ⟨p, ε⟩)), memℓp_gen' (hsum_to x)⟩
      invFun := fun y ↦ ⟨fun n ↦ (y (e n).1).ofLp (e n).2, memℓp_gen' (hsum_inv y)⟩
      left_inv := fun x ↦ by ext n; simp
      right_inv := fun y ↦ by
        ext p ε; change (y (e (e.symm ⟨p, ε⟩)).1).ofLp (e (e.symm ⟨p, ε⟩)).2 = _
        rw [e.apply_symm_apply]
      map_add' := fun _ _ ↦ by ext p ε; rfl, map_smul' := fun _ _ ↦ by ext p ε; rfl
      norm_map' := fun x ↦ ?_ }
  let y : CubeSpace := ⟨fun p ↦ WithLp.toLp 4 (fun ε ↦ x (e.symm ⟨p, ε⟩)), memℓp_gen' (hsum_to x)⟩
  refine le_antisymm (lp.norm_le_of_forall_sum_le h4 (norm_nonneg x) (hsum_to x))
    (lp.norm_le_of_forall_sum_le h4 (norm_nonneg y) fun s ↦ ?_)
  simp_rw [show ∀ n, x n = (y (e n).1).ofLp (e n).2 from fun _ ↦ by simp [y]]; exact hsum_inv y s

private def cubeSpaceEmbed : HilbInf →L[ℝ] CubeSpace :=
  lp.mapCLM 4 (fun p : ℕ × ℕ ↦ TauCeti.rademacherL4Embed (p.2 + 1))
    (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ)) fun p ↦
      (TauCeti.rademacherL4Embed (p.2 + 1)).opNorm_le_bound (by positivity)
        (TauCeti.norm_rademacherL4Embed_le (p.2 + 1))

private def cubeSpaceProj : CubeSpace →L[ℝ] HilbInf :=
  lp.mapCLM 4 (fun p : ℕ × ℕ ↦ TauCeti.rademacherL4Proj (p.2 + 1)) zero_le_one
    fun p ↦ TauCeti.norm_rademacherL4Proj_le (p.2 + 1)

private lemma rightInverse_cubeSpaceEmbed_cubeSpaceProj :
    Function.RightInverse cubeSpaceEmbed cubeSpaceProj := fun h ↦ by
  have hc3 : (0 : ℝ) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hcomp : cubeSpaceProj.comp cubeSpaceEmbed = ContinuousLinearMap.id ℝ HilbInf := by
    rw [cubeSpaceProj, cubeSpaceEmbed,
      ← lp.mapCLM_comp (fun p : ℕ × ℕ ↦ TauCeti.rademacherL4Proj (p.2 + 1))
        (fun p : ℕ × ℕ ↦ TauCeti.rademacherL4Embed (p.2 + 1)) zero_le_one
        (fun p ↦ TauCeti.norm_rademacherL4Proj_le (p.2 + 1)) hc3
        (fun p ↦ (TauCeti.rademacherL4Embed (p.2 + 1)).opNorm_le_bound hc3
          (TauCeti.norm_rademacherL4Embed_le (p.2 + 1))) zero_le_one
        (fun _ ↦ by
          rw [TauCeti.rademacherL4Proj_comp_rademacherL4Embed]
          exact ContinuousLinearMap.norm_id_le)]
    simp_rw [TauCeti.rademacherL4Proj_comp_rademacherL4Embed]
    exact lp.mapCLM_id zero_le_one fun _ ↦ ContinuousLinearMap.norm_id_le
  exact DFunLike.congr_fun hcomp h

private def cubeSpaceSplit : CubeSpace ≃L[ℝ] HilbInf × cubeSpaceProj.ker :=
  ContinuousLinearEquiv.equivOfRightInverse cubeSpaceProj cubeSpaceEmbed
    rightInverse_cubeSpaceEmbed_cubeSpaceProj

private def natProdSumEquiv : ℕ × ℕ ≃ ℕ ⊕ (ℕ × ℕ) where
  toFun p := match p.1 with | 0 => Sum.inl p.2 | n + 1 => Sum.inr (n, p.2)
  invFun s := match s with | Sum.inl k => (0, k) | Sum.inr (n, k) => (n + 1, k)
  left_inv p := by rcases p with ⟨_ | n, k⟩ <;> rfl
  right_inv s := by rcases s with k | ⟨n, k⟩ <;> rfl

private def hilbInfSplit : HilbInf ≃L[ℝ] HilbSeq × HilbInf := by
  have h4 : 0 < (4 : ℝ≥0∞).toReal := by norm_num
  have hsum_fst (h : HilbInf) (s : Finset ℕ) :
      ∑ k ∈ s, ‖h (0, k)‖ ^ (4 : ℝ≥0∞).toReal ≤ ‖h‖ ^ (4 : ℝ≥0∞).toReal := by
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun k ↦ (0, k), fun _ _ h0 ↦ by injection h0⟩
    exact (sum_map s emb fun p ↦ ‖h p‖ ^ (4 : ℝ≥0∞).toReal).symm.le.trans
      (lp.sum_rpow_le_norm_rpow h4 h (s.map emb))
  have hsum_snd (h : HilbInf) (s : Finset (ℕ × ℕ)) :
      ∑ p ∈ s, ‖h (p.1 + 1, p.2)‖ ^ (4 : ℝ≥0∞).toReal ≤ ‖h‖ ^ (4 : ℝ≥0∞).toReal := by
    let emb : ℕ × ℕ ↪ ℕ × ℕ := ⟨fun p ↦ (p.1 + 1, p.2),
      fun ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ heq ↦ by injection heq with hn hk; exact Prod.ext (Nat.succ.inj hn) hk⟩
    exact (sum_map s emb fun q ↦ ‖h q‖ ^ (4 : ℝ≥0∞).toReal).symm.le.trans
      (lp.sum_rpow_le_norm_rpow h4 h (s.map emb))
  let splitFun (z : HilbSeq × HilbInf) : ∀ p : ℕ × ℕ, PiLp 2 (fun _ : Fin (p.2 + 1) ↦ ℝ) :=
    fun p ↦ match p.1 with | 0 => z.1 p.2 | n + 1 => z.2 (n, p.2)
  have hbound_inv (z : HilbSeq × HilbInf) (s : Finset (ℕ × ℕ)) :
      ∑ p ∈ s, ‖splitFun z p‖ ^ (4 : ℝ≥0∞).toReal ≤
        ‖z.1‖ ^ (4 : ℝ≥0∞).toReal + ‖z.2‖ ^ (4 : ℝ≥0∞).toReal := by
    let t := s.map natProdSumEquiv.toEmbedding
    have h1 : ∑ p ∈ s, ‖splitFun z p‖ ^ (4 : ℝ≥0∞).toReal =
        ∑ u ∈ t, Sum.elim (fun k ↦ ‖z.1 k‖ ^ (4 : ℝ≥0∞).toReal)
          (fun q ↦ ‖z.2 q‖ ^ (4 : ℝ≥0∞).toReal) u := by
      rw [sum_map]; refine sum_congr rfl fun p _ ↦ ?_; rcases p with ⟨_ | n, k⟩ <;> rfl
    rw [h1, ← Finset.toLeft_disjSum_toRight (u := t), sum_disjSum]
    exact add_le_add (lp.sum_rpow_le_norm_rpow h4 z.1 t.toLeft)
      (lp.sum_rpow_le_norm_rpow h4 z.2 t.toRight)
  let F : HilbInf →L[ℝ] HilbSeq × HilbInf :=
    (LinearMap.mkContinuous
      { toFun := fun h ↦ ⟨fun k ↦ h (0, k), memℓp_gen' (hsum_fst h)⟩
        map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
      1 fun h ↦ by simpa using lp.norm_le_of_forall_sum_le h4 (norm_nonneg h) (hsum_fst h)).prod
    (LinearMap.mkContinuous
      { toFun := fun h ↦ ⟨fun p ↦ h (p.1 + 1, p.2), memℓp_gen' (hsum_snd h)⟩
        map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
      1 fun h ↦ by simpa using lp.norm_le_of_forall_sum_le h4 (norm_nonneg h) (hsum_snd h))
  let invObj (z : HilbSeq × HilbInf) : HilbInf := ⟨splitFun z, memℓp_gen' (hbound_inv z)⟩
  let G_map : HilbSeq × HilbInf →L[ℝ] HilbInf :=
    LinearMap.mkContinuous
      { toFun := invObj
        map_add' := fun _ _ ↦ by ext ⟨n, _⟩ _; cases n <;> rfl
        map_smul' := fun _ _ ↦ by ext ⟨n, _⟩ _; cases n <;> rfl }
      2 fun z ↦ lp.norm_le_of_forall_sum_le h4 (by positivity) fun s ↦ by
        have h4' : (4 : ℝ≥0∞).toReal = 4 := by norm_num
        have hz1 : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
        have hz2 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
        calc ∑ p ∈ s, ‖(invObj z) p‖ ^ (4 : ℝ≥0∞).toReal
            ≤ ‖z.1‖ ^ (4 : ℝ≥0∞).toReal + ‖z.2‖ ^ (4 : ℝ≥0∞).toReal := hbound_inv z s
          _ ≤ ‖z‖ ^ 4 + ‖z‖ ^ 4 := by rw [h4', Real.rpow_ofNat, Real.rpow_ofNat]; gcongr
          _ ≤ (2 * ‖z‖) ^ (4 : ℝ≥0∞).toReal := by
              rw [h4', Real.rpow_ofNat]; nlinarith [pow_nonneg (norm_nonneg z) 4]
  exact ContinuousLinearEquiv.ofContinuousLinearMap F G_map
    (ContinuousLinearMap.ext fun _ ↦ by ext <;> rfl)
    (ContinuousLinearMap.ext fun _ ↦ by ext ⟨n, _⟩ _; cases n <;> rfl)

/-- **Pełczyński's decomposition of `ℓ^4(ℕ, ℝ)`.** Topological `ℝ`-linear isomorphism between
`G × ℓ^4(ℕ, ℝ)` and `ℓ^4(ℕ, ℝ)` for `G = (⨁_{k=0}^∞ ℓ^2_{k+1}(ℝ))_{ℓ^4}`. -/
def pelczynskiL4Decomp :
    (lp (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 × ℓ^4(ℕ, ℝ)) ≃L[ℝ] ℓ^4(ℕ, ℝ) :=
  let eL4 : ℓ^4(ℕ, ℝ) ≃L[ℝ] CubeSpace := l4EquivCubeSpace.toContinuousLinearEquiv
  (((ContinuousLinearEquiv.refl ℝ HilbSeq).prodCongr (eL4.trans cubeSpaceSplit)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ HilbSeq HilbInf cubeSpaceProj.ker).symm).trans
    (((hilbInfSplit.symm.prodCongr (ContinuousLinearEquiv.refl ℝ cubeSpaceProj.ker)).trans
      cubeSpaceSplit.symm).trans eL4.symm)

/-- Existence form of Pełczyński's decomposition of `ℓ^4(ℕ, ℝ)`. -/
theorem nonempty_pelczynskiL4Decomp :
    Nonempty ((lp (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 × ℓ^4(ℕ, ℝ)) ≃L[ℝ] ℓ^4(ℕ, ℝ)) :=
  ⟨pelczynskiL4Decomp⟩

/-- Block-coordinate unconditional basis of `lp (fun k ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4`. -/
def pelczynskiL4BlockBasis :
    UnconditionalSchauderBasis (Σ k : ℕ, Fin (k + 1)) ℝ
      (lp (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4) where
  basis q := lp.single (E := fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 q.1
    (PiLp.single 2 q.2 1)
  coord q :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q.1 + 1) ↦ ℝ) q.2).comp
      (lp.evalCLM ℝ (fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 q.1)
  ortho p q := by
    classical
    simp only [ContinuousLinearMap.comp_apply, lp.evalCLM_apply, PiLp.proj_apply]
    rcases eq_or_ne p.1 q.1 with hk | hk
    · cases p with | mk kp ip =>
      cases q with | mk kq iq =>
      dsimp at hk; subst hk; simp [lp.single_apply, Pi.single_apply]
    · rw [lp.single_apply_ne 4 q.1 _ hk]
      simp [show p ≠ q from fun h ↦ hk (congrArg Sigma.fst h)]
  expansion x := by
    classical
    have h4 : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have h4_pos : 0 < (4 : ℝ≥0∞).toReal := by norm_num
    set E := fun k : ℕ ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)
    have hterm_apply (q : BlockIdx) (k : ℕ) (i : Fin (k + 1)) :
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q.1 + 1) ↦ ℝ) q.2).comp
            (lp.evalCLM ℝ E 4 q.1) x) •
          lp.single (E := E) 4 q.1 (PiLp.single 2 q.2 (1 : ℝ))) k i =
          if q = ⟨k, i⟩ then x k i else 0 := by
      change (x q.1 q.2 • (lp.single (E := E) 4 q.1 (PiLp.single 2 q.2 (1 : ℝ)) k)) i = _
      rcases eq_or_ne k q.1 with hk | hk
      · cases q with | mk kq iq =>
        dsimp at hk; subst hk
        rw [lp.single_apply_self, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
        by_cases hi : i = iq
        · subst hi; simp
        · simp [hi, show (⟨k, iq⟩ : BlockIdx) ≠ ⟨k, i⟩ from
            fun h ↦ hi (eq_of_heq (Sigma.mk.inj_iff.1 h).2).symm]
      · rw [lp.single_apply_ne 4 q.1 _ hk]
        simp [show q ≠ ⟨k, i⟩ from fun h ↦ hk (congrArg Sigma.fst h).symm]
    have hcauchy : Summable fun q : BlockIdx ↦
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q.1 + 1) ↦ ℝ) q.2).comp
            (lp.evalCLM ℝ E 4 q.1) x) •
          lp.single (E := E) 4 q.1 (PiLp.single 2 q.2 (1 : ℝ)) := by
      refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
      obtain ⟨K, hK⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp x).summable h4_pos)
        (ε ^ 4) (pow_pos hε 4)
      refine ⟨K.sigma fun _ ↦ univ, fun B hB ↦ ?_⟩
      let P : Finset ℕ := B.image Sigma.fst
      have hPK : Disjoint P K := Finset.disjoint_left.2 fun k hkP hkK ↦ by
        obtain ⟨q, hqB, rfl⟩ := mem_image.1 hkP
        exact Finset.disjoint_left.1 hB hqB (mem_sigma.2 ⟨hkK, mem_univ _⟩)
      let g : ∀ k : ℕ, E k := fun k ↦
        WithLp.toLp 2 (fun i : Fin (k + 1) ↦ if (⟨k, i⟩ : BlockIdx) ∈ B then x k i else 0)
      have hB_eq : (∑ q ∈ B,
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (q.1 + 1) ↦ ℝ) q.2).comp
              (lp.evalCLM ℝ E 4 q.1) x) •
            lp.single (E := E) 4 q.1 (PiLp.single 2 q.2 (1 : ℝ))) =
          ∑ k ∈ P, lp.single (E := E) 4 k (g k) := by
        ext k i
        rw [← PiLp.proj_apply (𝕜 := ℝ) (p := 2) (β := fun _ : Fin (k + 1) ↦ ℝ) i,
          ← lp.evalCLM_apply (𝕜 := ℝ) k, map_sum, map_sum,
          ← PiLp.proj_apply (𝕜 := ℝ) (p := 2) (β := fun _ : Fin (k + 1) ↦ ℝ) i,
          ← lp.evalCLM_apply (𝕜 := ℝ) k, map_sum, map_sum]
        simp_rw [lp.evalCLM_apply, PiLp.proj_apply, hterm_apply]
        have hrhs : (∑ k' ∈ P, (lp.single (E := E) 4 k' (g k') k) i) =
            if (⟨k, i⟩ : BlockIdx) ∈ B then x k i else 0 := by
          by_cases hkP : k ∈ P
          · rw [sum_eq_single k (fun k' _ hk' ↦ by rw [lp.single_apply_ne 4 k' _ hk'.symm]; rfl)
              (fun h ↦ absurd hkP h), lp.single_apply_self]
          · rw [sum_eq_zero fun k' hk' ↦ by
              have hne : k ≠ k' := fun hkk' ↦ hkP (hkk' ▸ hk')
              rw [lp.single_apply_ne 4 k' _ hne]; rfl]
            simp [show (⟨k, i⟩ : BlockIdx) ∉ B from fun hq ↦ hkP (mem_image_of_mem _ hq)]
        rw [hrhs]; simp
      have hg_le (k : ℕ) : ‖g k‖ ≤ ‖x k‖ := PiLp.norm_mono fun i ↦ by dsimp [g]; split_ifs <;> simp
      have h4' : (4 : ℝ≥0∞).toReal = 4 := by norm_num
      have hpow := lp.norm_sum_single h4_pos g P
      rw [hB_eq]; refine lt_of_pow_lt_pow_left₀ 4 hε.le ?_
      rw [← Real.rpow_ofNat _ 4, ← h4', hpow]
      refine (sum_le_sum fun k _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hg_le k) h4_pos.le).trans_lt
        ?_
      have hK_P := hK P hPK
      rwa [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hK_P
    refine HasSum.sigma_of_hasSum (g := fun k ↦ lp.single (E := E) 4 k (x k))
      (lp.hasSum_single h4 x) (fun k ↦ ?_) hcauchy
    have hx_eq : ∑ i : Fin (k + 1),
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (k + 1) ↦ ℝ) i).comp
            (lp.evalCLM ℝ E 4 k) x) •
          lp.single (E := E) 4 k (PiLp.single 2 i (1 : ℝ))) = lp.single (E := E) 4 k (x k) := by
      ext k' j
      rw [← PiLp.proj_apply (𝕜 := ℝ) (p := 2) (β := fun _ : Fin (k' + 1) ↦ ℝ) j,
        ← lp.evalCLM_apply (𝕜 := ℝ) k', map_sum, map_sum]
      simp_rw [lp.evalCLM_apply, PiLp.proj_apply, hterm_apply (⟨k, _⟩) k' j]
      rcases eq_or_ne k' k with rfl | hk'
      · rw [lp.single_apply_self]
        simp_rw [show ∀ i : Fin (k' + 1), ((⟨k', i⟩ : BlockIdx) = ⟨k', j⟩) ↔ i = j from fun _ ↦
          ⟨fun h ↦ eq_of_heq (Sigma.mk.inj_iff.1 h).2, fun h ↦ h ▸ rfl⟩]; simp
      · rw [lp.single_apply_ne 4 k _ hk', PiLp.zero_apply]
        exact sum_eq_zero fun i _ ↦ by
          simp [show (⟨k, i⟩ : BlockIdx) ≠ ⟨k', j⟩ from fun h ↦ hk' (congrArg Sigma.fst h).symm]
    rw [← hx_eq]; exact hasSum_fintype _

/-- Evaluating `pelczynskiL4BlockBasis` at `q = ⟨k, i⟩` gives the `k`-th block `ℓ^4` injection of
`PiLp.single 2 i 1`. -/
@[simp, grind =] theorem pelczynskiL4BlockBasis_apply (q : Σ k : ℕ, Fin (k + 1)) :
    pelczynskiL4BlockBasis q =
      lp.single (E := fun k ↦ PiLp 2 (fun _ : Fin (k + 1) ↦ ℝ)) 4 q.1 (PiLp.single 2 q.2 1) := (rfl)

/-- `pelczynskiL4BlockBasis` is normalized. -/
theorem isNormalized_pelczynskiL4BlockBasis : pelczynskiL4BlockBasis.IsNormalized := by
  rw [GeneralSchauderBasis.isNormalized_iff]; intro q
  rw [pelczynskiL4BlockBasis_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 4),
    PiLp.norm_single, norm_one]

/-- Pełczyński's normalized unconditional basis of `ℓ^4(ℕ, ℝ)` via `pelczynskiL4Decomp`. -/
def pelczynskiL4Basis : UnconditionalSchauderBasis ℕ ℝ ℓ^4(ℕ, ℝ) :=
  (((pelczynskiL4BlockBasis.prod (lp.unconditionalBasis (by norm_num))).reindex
    pelczynskiL4IndexEquiv).map pelczynskiL4Decomp).normalize

/-- Definitional formula for `pelczynskiL4Basis` as the normalized transport of the reindexed
product basis along `pelczynskiL4Decomp`. -/
theorem pelczynskiL4Basis_def :
    pelczynskiL4Basis =
      (((pelczynskiL4BlockBasis.prod (lp.unconditionalBasis (by norm_num))).reindex
        pelczynskiL4IndexEquiv).map pelczynskiL4Decomp).normalize := (rfl)

/-- `pelczynskiL4Basis` is normalized. -/
theorem isNormalized_pelczynskiL4Basis : pelczynskiL4Basis.IsNormalized := by
  rw [pelczynskiL4Basis_def]; exact GeneralSchauderBasis.isNormalized_normalize _

/-- The canonical basis of `ℓ^4(ℕ, ℝ)` is not permutatively equivalent to `pelczynskiL4Basis`. -/
theorem not_isPermutativelyEquivalent_pelczynskiL4Basis :
    ¬ (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 4) (by norm_num)).IsPermutativelyEquivalent
        pelczynskiL4Basis := by
  set b₁ := lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := 4) (by norm_num)
  set b_prod := (pelczynskiL4BlockBasis.prod b₁).reindex pelczynskiL4IndexEquiv
  have hb_prod_norm : b_prod.IsNormalized := UnconditionalSchauderBasis.IsNormalized.reindex
    (UnconditionalSchauderBasis.IsNormalized.prod isNormalized_pelczynskiL4BlockBasis
      (lp.isNormalized_unconditionalBasis (by norm_num))) pelczynskiL4IndexEquiv
  set b_map : UnconditionalSchauderBasis ℕ ℝ ℓ^4(ℕ, ℝ) := b_prod.map pelczynskiL4Decomp
  have heq_norm : b_map.IsEquivalent pelczynskiL4Basis := pelczynskiL4Basis_def ▸
    (UnconditionalSchauderBasis.isEquivalent_normalize_iff_isSeminormalized b_map).2
      (hb_prod_norm.isSeminormalized.map pelczynskiL4Decomp)
  intro hperm
  obtain ⟨π, hπ⟩ := UnconditionalSchauderBasis.isPermutativelyEquivalent_def _ _ |>.1 hperm
  obtain ⟨c, hc, _, _, hbounds⟩ :=
    (UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds b_prod (b₁.reindex π)).1
      (((b_prod.isEquivalent_map_right pelczynskiL4Decomp).trans heq_norm).trans hπ.symm)
  obtain ⟨k, hk⟩ := exists_nat_gt (c ^ 4)⁻¹
  set m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_gt : (c ^ 4)⁻¹ < (m : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
  let emb : Fin m ↪ ℕ :=
    ⟨fun i ↦ pelczynskiL4IndexEquiv (Sum.inl ⟨k, i⟩), fun i₁ i₂ h ↦
      eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl.inj (pelczynskiL4IndexEquiv.injective h))).2⟩
  let S : Finset ℕ := (univ : Finset (Fin m)).map emb
  have hlow_S := (hbounds S (fun _ ↦ 1)).1
  have hb_prod_apply (i : Fin m) : b_prod (emb i) =
      (lp.single (E := fun r : ℕ ↦ PiLp 2 (fun _ : Fin (r + 1) ↦ ℝ)) 4 k
        (PiLp.single 2 i (1 : ℝ)), (0 : ℓ^4(ℕ, ℝ))) := by
    have hcoe := congrFun ((pelczynskiL4BlockBasis.prod b₁).coe_reindex pelczynskiL4IndexEquiv)
      (emb i)
    rw [hcoe, Function.comp_apply, show pelczynskiL4IndexEquiv.symm (emb i) = Sum.inl ⟨k, i⟩ from
      Equiv.symm_apply_apply _ _, UnconditionalSchauderBasis.prod_inl, pelczynskiL4BlockBasis_apply]
  have hlhs : ‖∑ j ∈ S, (1 : ℝ) • b_prod j‖ = √(m : ℝ) := by
    simp only [S, one_smul, sum_map]; simp_rw [hb_prod_apply]
    set S_L : PiLp 2 (fun _ : Fin m ↦ ℝ) →L[ℝ] HilbSeq :=
      lp.singleContinuousLinearMap ℝ (fun r : ℕ ↦ PiLp 2 (fun _ : Fin (r + 1) ↦ ℝ)) 4 k
    have hsum_eq : (∑ i : Fin m, (S_L (PiLp.single 2 i (1 : ℝ)), (0 : ℓ^4(ℕ, ℝ)))) =
        (S_L (WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))), (0 : ℓ^4(ℕ, ℝ))) := by
      refine Prod.ext ?_ (by rw [Prod.snd_sum]; simp)
      rw [Prod.fst_sum, ← map_sum S_L]; congr 1; ext j
      rw [← PiLp.proj_apply (𝕜 := ℝ) (p := 2) (β := fun _ : Fin m ↦ ℝ) j, map_sum]
      simp
    change ‖∑ i : Fin m, (S_L (PiLp.single 2 i (1 : ℝ)), (0 : ℓ^4(ℕ, ℝ)))‖ = √(m : ℝ)
    rw [hsum_eq, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
      lp.singleContinuousLinearMap_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 4)]
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    simp only [Real.norm_eq_abs, abs_one, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsq
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hrhs : ‖∑ j ∈ S, (1 : ℝ) • (b₁.reindex π) j‖ = (m : ℝ) ^ (1 / 4 : ℝ) := by
    simp only [one_smul, UnconditionalSchauderBasis.coe_reindex, Function.comp_apply]
    simp_rw [show ∀ j : ℕ, b₁ (π.symm j) = lp.single (E := fun _ : ℕ ↦ ℝ) 4 (π.symm j) (1 : ℝ)
      from fun _ ↦ lp.unconditionalBasis_apply _ _]
    let T : Finset ℕ := S.map π.symm.toEmbedding
    have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
    have hcard_T : T.card = m := by simp [T, S]
    have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := 4)
      (by rw [h4]; positivity) (fun _ : ℕ ↦ (1 : ℝ)) T
    rw [h4, show ∑ r ∈ T, ‖(1 : ℝ)‖ ^ (4 : ℝ) = (m : ℝ) by simp [hcard_T]] at hpow
    rw [show (∑ j ∈ S, lp.single (E := fun _ : ℕ ↦ ℝ) 4 (π.symm j) (1 : ℝ)) =
        ∑ r ∈ T, lp.single (E := fun _ : ℕ ↦ ℝ) 4 r ((fun _ : ℕ ↦ (1 : ℝ)) r) by simp [T],
      ← hpow, ← Real.rpow_mul (norm_nonneg _),
      show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hlhs, hrhs] at hlow_S
  have hpow4 := pow_le_pow_left₀ (by positivity) hlow_S 4
  rw [mul_pow, show (√(m : ℝ)) ^ 4 = ((√(m : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt hm_pos.le,
    ← Real.rpow_natCast ((m : ℝ) ^ _) 4, ← Real.rpow_mul hm_pos.le,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one] at hpow4
  nlinarith [(inv_lt_iff_one_lt_mul₀ (pow_pos hc 4)).1 hm_gt]

/-- `ℓ^4(ℕ, ℝ)` admits two normalized unconditional bases that are not permutatively equivalent. -/
theorem exists_not_isPermutativelyEquivalent_lp_four :
    ∃ b₁ b₂ : UnconditionalSchauderBasis ℕ ℝ ℓ^4(ℕ, ℝ),
      b₁.IsNormalized ∧ b₂.IsNormalized ∧ ¬ b₁.IsPermutativelyEquivalent b₂ :=
  ⟨unconditionalBasis (by norm_num), pelczynskiL4Basis,
    isNormalized_unconditionalBasis (by norm_num), isNormalized_pelczynskiL4Basis,
    not_isPermutativelyEquivalent_pelczynskiL4Basis⟩

/-- `ℓ^4(ℕ, ℝ)` fails `HasPermutativelyUniqueUnconditionalBasis` over `ℕ`. -/
theorem not_hasPermutativelyUniqueUnconditionalBasis_lp_four :
    ¬ NormedSpace.HasPermutativelyUniqueUnconditionalBasis ℕ ℝ ℓ^4(ℕ, ℝ) :=
  fun h ↦ not_isPermutativelyEquivalent_pelczynskiL4Basis
    (NormedSpace.hasPermutativelyUniqueUnconditionalBasis_def.1 h
      (unconditionalBasis (by norm_num)) pelczynskiL4Basis
      (isNormalized_unconditionalBasis (by norm_num)) isNormalized_pelczynskiL4Basis)

/-- `ℓ^4(ℕ, ℝ)` fails `HasUniqueUnconditionalBasis` over `ℕ`. -/
theorem not_hasUniqueUnconditionalBasis_lp_four :
    ¬ NormedSpace.HasUniqueUnconditionalBasis ℕ ℝ ℓ^4(ℕ, ℝ) :=
  fun h ↦ not_hasPermutativelyUniqueUnconditionalBasis_lp_four
    h.hasPermutativelyUniqueUnconditionalBasis

end lp

end
