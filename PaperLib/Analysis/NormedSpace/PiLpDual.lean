module

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Basic

import PaperLib.Geometry.Metric.BusemannSpace
import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Basic.ENNReal.Holder
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Duality, Extreme Points, Reflexivity, and Smoothness of Finite $\ell^p$-Products

This module develops the strong dual, Hölder equality, unit-ball extreme-point, reflexivity, and
norm-smoothness theory for finite $\ell^p$-products `PiLp p Y` over `𝕜 ∈ {ℝ, ℂ}`.

For Hölder conjugate exponents `p, q ∈ [1, ∞]` (`ENNReal.HolderConjugate p q`) and a finite family
`Y : ι → Type*` of seminormed `𝕜`-spaces, the canonical bilinear pairing
`PiLp.dualPairing φ y = ∑ i : ι, φ i (y i)` satisfies Hölder's inequality
`‖PiLp.dualPairing φ y‖ ≤ ‖φ‖ * ‖y‖` across all three exponent regimes `(1, ∞)`, `(∞, 1)`, and
`1 < p, q < ∞`, and induces the canonical `𝕜`-linear isometric equivalence
`PiLp.dualLinearIsometryEquiv :`
`PiLp q (fun i ↦ StrongDual 𝕜 (Y i)) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p Y)`.

When equality `PiLp.dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)` holds, every coordinate saturates
`φ i (y i) = (‖φ i‖ * ‖y i‖ : 𝕜)` (`PiLp.apply_eq_norm_mul_norm_of_dualPairing_eq`), together with
the sharp norm-alignment laws `‖φ i‖ ^ q * ‖y‖ ^ p = ‖φ‖ ^ q * ‖y i‖ ^ p` for `1 < p < ∞` and
`‖φ i‖ = ‖φ‖` on the support of `y` for `p = 1`.

For the closed unit ball of `PiLp q Z` over real normed spaces `Z i`, extreme points split
coordinatewise at `q = ∞` (`PiLp.mem_extremePoints_closedBall_infty_iff`) and are characterized
for `1 < q < ∞` by unit norm together with extremity of every normalized nonzero coordinate
(`PiLp.mem_extremePoints_closedBall_iff_of_one_lt`). Finally, reflexivity of `PiLp p Y` is
equivalent to coordinatewise reflexivity (`PiLp.surjective_inclusionInDoubleDual_iff`), and
`PiLp p (fun _ : ι ↦ 𝕜)` has a smooth norm whenever `1 < p < ∞` (`PiLp.isSmoothNorm_of_one_lt`),
contrasting with non-smoothness at `p = 1` and `p = ∞`.

## Main declarations

* `PiLp.dualPairing`, `PiLp.norm_dualPairing_le`: canonical bilinear pairing and Hölder bound
  across all exponent regimes.
* `PiLp.dualLinearIsometryEquiv`, `PiLp.dualContinuousLinearEquiv`: canonical isometric and
  continuous linear identifications of `StrongDual 𝕜 (PiLp p Y)` with
  `PiLp q (fun i ↦ StrongDual 𝕜 (Y i))`.
* `PiLp.apply_eq_norm_mul_norm_of_dualPairing_eq`, `PiLp.norm_apply_rpow_eq_of_dualPairing_eq`,
  `PiLp.norm_apply_eq_of_dualPairing_eq`, `PiLp.norm_apply_eq_of_dualPairing_eq_one`: Hölder
  equality alignment conditions.
* `PiLp.extremePoints_closedBall_infty`, `PiLp.mem_extremePoints_closedBall_infty_iff`,
  `PiLp.mem_extremePoints_closedBall_iff_of_one_lt`,
  `PiLp.mem_extremePoints_closedBall_iff_of_one_lt_or_subsingleton`: extreme points of closed unit
  balls in `PiLp q Z`.
* `PiLp.surjective_inclusionInDoubleDual`, `PiLp.surjective_inclusionInDoubleDual_iff`,
  `PiLp.isSmoothNorm_of_one_lt`: reflexivity transfer and smoothness of finite `ℓ^p` norms for
  `1 < p < ∞`.
* `PiLp.dualLinearIsometryEquiv_fin_two_witness`, `PiLp.extremePoints_closedBall_fin_two_witness`,
  `PiLp.not_isSmoothNorm_piLp_one_fin_two`, `PiLp.not_isSmoothNorm_piLp_infty_fin_two`: concrete
  two-dimensional witnesses and endpoint sharpness results.

## References

* Arpita Mal, *Min-max relations for tuples of operators in terms of component spaces*,
  arXiv:2503.10128 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal

namespace PiLp

/-! ### Canonical pairing and Hölder inequality -/

section DualPairing

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
  {p q : ℝ≥0∞}

/-- The canonical `𝕜`-bilinear pairing between `φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))` and
`y : PiLp p Y`, defined by `∑ i : ι, φ i (y i)`. -/
def dualPairing (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) : 𝕜 :=
  ∑ i : ι, φ i (y i)

/-- Defining coordinate-sum formula for `PiLp.dualPairing`. -/
theorem dualPairing_def (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    dualPairing φ y = ∑ i : ι, φ i (y i) := by
  rfl

/-- Component-sum evaluation for `PiLp.dualPairing`. -/
@[simp, grind =]
theorem dualPairing_apply (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    dualPairing φ y = ∑ i : ι, φ i (y i) := by
  rfl

/-- Evaluating `PiLp.dualPairing` against a single-coordinate primal vector
`PiLp.single p i v`. -/
theorem dualPairing_single_right [DecidableEq ι]
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (i : ι) (v : Y i) :
    dualPairing φ (PiLp.single p i v) = φ i v := by
  rw [dualPairing_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [PiLp.single_eq_of_ne _ hj, map_zero]

/-- Evaluating `PiLp.dualPairing` at a single-coordinate dual functional `PiLp.single q i ψ`. -/
theorem dualPairing_single_left [DecidableEq ι]
    (i : ι) (ψ : StrongDual 𝕜 (Y i)) (y : PiLp p Y) :
    dualPairing (PiLp.single q i ψ) y = ψ (y i) := by
  rw [dualPairing_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    rw [PiLp.single_eq_of_ne _ hj, _root_.zero_apply]

/-- Componentwise Hölder bound for the norm product sum `∑ i : ι, ‖φ i‖ * ‖y i‖` over all three
exponent regimes `p = 1`, `p = ∞`, and `1 < p < ∞`. -/
theorem sum_norm_mul_norm_le [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    ∑ i : ι, ‖φ i‖ * ‖y i‖ ≤ ‖φ‖ * ‖y‖ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    calc
      ∑ i : ι, ‖φ i‖ * ‖y i‖ ≤ ∑ i : ι, ‖φ i‖ * ‖y‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg (φ i))
      _ = (∑ i : ι, ‖φ i‖) * ‖y‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖φ‖ * ‖y‖ := by rw [PiLp.norm_eq_of_L1]
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      calc
        ∑ i : ι, ‖φ i‖ * ‖y i‖ ≤ ∑ i : ι, ‖φ‖ * ‖y i‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le φ i) (norm_nonneg (y i))
        _ = ‖φ‖ * ∑ i : ι, ‖y i‖ := (Finset.mul_sum _ _ _).symm
        _ = ‖φ‖ * ‖y‖ := by rw [PiLp.norm_eq_of_L1]
    · have hpq : p.toReal.HolderConjugate q.toReal :=
        ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
      have hp0 : 0 < p.toReal := hpq.pos
      have hq0 : 0 < q.toReal := hpq.symm.pos
      calc
        ∑ i : ι, ‖φ i‖ * ‖y i‖
          ≤ (∑ i : ι, ‖φ i‖ ^ q.toReal) ^ (1 / q.toReal) *
              (∑ i : ι, ‖y i‖ ^ p.toReal) ^ (1 / p.toReal) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm
              (fun i _ ↦ norm_nonneg (φ i)) (fun i _ ↦ norm_nonneg (y i))
        _ = ‖φ‖ * ‖y‖ := by
            rw [PiLp.norm_eq_sum hq0, PiLp.norm_eq_sum hp0]

/-- **Hölder inequality** for `PiLp.dualPairing`: `‖dualPairing φ y‖ ≤ ‖φ‖ * ‖y‖` for all
conjugate exponents `p, q ∈ [1, ∞]`. -/
theorem norm_dualPairing_le [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    ‖dualPairing φ y‖ ≤ ‖φ‖ * ‖y‖ := by
  calc
    ‖dualPairing φ y‖ = ‖∑ i : ι, φ i (y i)‖ := rfl
    _ ≤ ∑ i : ι, ‖φ i (y i)‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, ‖φ i‖ * ‖y i‖ := Finset.sum_le_sum fun i _ ↦ (φ i).le_opNorm (y i)
    _ ≤ ‖φ‖ * ‖y‖ := sum_norm_mul_norm_le φ y

end DualPairing

/-! ### Linear isometric equivalence for the strong dual of `PiLp p Y` -/

section DualEquiv

private lemma exists_unit_re_apply_gt {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : StrongDual 𝕜 E) (hf : 0 < ‖f‖) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ w : E, ‖w‖ = 1 ∧ RCLike.im (f w) = 0 ∧ θ * ‖f‖ < RCLike.re (f w) := by
  have hlt_norm : θ * ‖f‖ < ‖f‖ := mul_lt_of_lt_one_left hf hθ1
  have hnot : ¬ ∀ u : E, ‖f u‖ ≤ (θ * ‖f‖) * ‖u‖ := by
    intro hle
    exact (not_le_of_gt hlt_norm) (f.opNorm_le_bound (mul_nonneg hθ0 (norm_nonneg f)) hle)
  push Not at hnot
  obtain ⟨u, hu⟩ := hnot
  have hfu_pos : 0 < ‖f u‖ :=
    (mul_nonneg (mul_nonneg hθ0 (norm_nonneg f)) (norm_nonneg u)).trans_lt hu
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    have hu0 : ‖u‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg u)
    have h0 := f.le_opNorm u
    rw [hu0, mul_zero] at h0
    linarith
  let u₁ : E := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hfu₁_gt : θ * ‖f‖ < ‖f u₁‖ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_eq_div, lt_div_iff₀ hu_pos]
    exact hu
  have hfu₁_pos : 0 < ‖f u₁‖ := (mul_nonneg hθ0 (norm_nonneg f)).trans_lt hfu₁_gt
  have hfu₁_ne : f u₁ ≠ 0 := norm_ne_zero_iff.mp hfu₁_pos.ne'
  let c : 𝕜 := (‖f u₁‖ : 𝕜) / f u₁
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg hfu₁_pos.le, div_self hfu₁_pos.ne']
  refine ⟨c • u₁, ?_, ?_, ?_⟩
  · rw [norm_smul, hc_norm, one_mul, hu₁_norm]
  · have hfc : f (c • u₁) = (‖f u₁‖ : 𝕜) := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu₁_ne]
    rw [hfc, RCLike.ofReal_im]
  · have hfc : f (c • u₁) = (‖f u₁‖ : 𝕜) := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfu₁_ne]
    rwa [hfc, RCLike.ofReal_re]

private lemma piLp_single_smul {𝕜 ι : Type*} [DecidableEq ι] [Semiring 𝕜]
    {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, Module 𝕜 (Y i)]
    (p : ℝ≥0∞) (i : ι) (c : 𝕜) (v : Y i) :
    c • (PiLp.single p i v : PiLp p Y) = PiLp.single p i (c • v) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private lemma piLp_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] (p : ℝ≥0∞) (y : PiLp p Y) :
    (∑ i : ι, PiLp.single p i (y i)) = y := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [PiLp.ofLp_single, Pi.single_eq_of_ne hij.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

section EquivDefs

variable (𝕜 : Type*) {ι : Type*} [Fintype ι] (Y : ι → Type*) [RCLike 𝕜]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
  (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

private noncomputable def dualPairingCLM
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) : StrongDual 𝕜 (PiLp p Y) :=
  LinearMap.mkContinuous
    ({ toFun := fun y ↦ dualPairing φ y
       map_add' := fun x y ↦ by simp [dualPairing_apply, Finset.sum_add_distrib]
       map_smul' := fun c y ↦ by simp [dualPairing_apply, Finset.mul_sum] } :
        PiLp p Y →ₗ[𝕜] 𝕜)
    ‖φ‖
    fun y ↦ norm_dualPairing_le φ y

private lemma dualPairingCLM_apply
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    dualPairingCLM 𝕜 Y p q φ y = dualPairing φ y := by
  rfl

private lemma dualPairingCLM_norm_eq
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) :
    ‖dualPairingCLM 𝕜 Y p q φ‖ = ‖φ‖ := by
  let Φ : StrongDual 𝕜 (PiLp p Y) := dualPairingCLM 𝕜 Y p q φ
  change ‖Φ‖ = ‖φ‖
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _) ?_
  by_cases hφ : ‖φ‖ = 0
  · rw [hφ]
    exact norm_nonneg _
  · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ)
    by_contra hlt
    push Not at hlt
    rcases eq_or_ne q ∞ with rfl | hq_top
    · obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl
      have hne : Nonempty ι := by
        by_contra hmt
        rw [not_nonempty_iff] at hmt
        have hzero : ‖φ‖ = 0 := by
          rw [PiLp.norm_eq_ciSup]
          exact Real.iSup_of_isEmpty _
        exact hφ hzero
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.univ.exists_max_image (fun i : ι ↦ ‖φ i‖) Finset.univ_nonempty
      have hφ_eq : ‖φ‖ = ‖φ i₀‖ := by
        rw [PiLp.norm_eq_ciSup]
        exact le_antisymm (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
          (le_ciSup (Set.finite_range fun i : ι ↦ ‖φ i‖).bddAbove i₀)
      have hi₀_pos : 0 < ‖φ i₀‖ := hφ_eq ▸ hφ_pos
      have hΦ_lt : ‖Φ‖ < ‖φ i₀‖ := hφ_eq ▸ hlt
      let θ : ℝ := (‖Φ‖ / ‖φ i₀‖ + 1) / 2
      have hdiv : ‖Φ‖ / ‖φ i₀‖ < 1 := (div_lt_one hi₀_pos).mpr hΦ_lt
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ < 1 := by dsimp [θ]; linarith
      have hΦ_lt_θ : ‖Φ‖ < θ * ‖φ i₀‖ := by
        rw [← div_lt_iff₀ hi₀_pos]
        dsimp [θ]
        linarith
      obtain ⟨w, hw_norm, _, hw_re⟩ :=
        exists_unit_re_apply_gt (φ i₀) hi₀_pos hθ0 hθ1
      classical
      let x : PiLp 1 Y := PiLp.single 1 i₀ w
      have hx_norm : ‖x‖ = 1 := by simp [x, hw_norm]
      have hΦx : Φ x = φ i₀ w := dualPairing_single_right φ i₀ w
      have hre_le : RCLike.re (φ i₀ w) ≤ ‖Φ‖ := by
        calc
          RCLike.re (φ i₀ w) ≤ ‖φ i₀ w‖ := RCLike.re_le_norm _
          _ = ‖Φ x‖ := by rw [hΦx]
          _ ≤ ‖Φ‖ * ‖x‖ := Φ.le_opNorm x
          _ = ‖Φ‖ := by rw [hx_norm, mul_one]
      linarith
    · rcases eq_or_ne p ∞ with rfl | hp_top
      · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
        let θ : ℝ := (‖Φ‖ / ‖φ‖ + 1) / 2
        have hdiv : ‖Φ‖ / ‖φ‖ < 1 := (div_lt_one hφ_pos).mpr hlt
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ < 1 := by dsimp [θ]; linarith
        have hΦ_lt_θ : ‖Φ‖ < θ * ‖φ‖ := by
          rw [← div_lt_iff₀ hφ_pos]
          dsimp [θ]
          linarith
        have hex : ∀ i : ι, ∃ wi : Y i,
            ‖wi‖ ≤ 1 ∧ RCLike.im (φ i wi) = 0 ∧ θ * ‖φ i‖ ≤ RCLike.re (φ i wi) := by
          intro i
          by_cases hi : ‖φ i‖ = 0
          · exact ⟨0, by simp, by simp, by simp [hi]⟩
          · have hi_pos : 0 < ‖φ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
            obtain ⟨wi, hwn, hwi, hwr⟩ := exists_unit_re_apply_gt (φ i) hi_pos hθ0 hθ1
            exact ⟨wi, hwn.le, hwi, hwr.le⟩
        choose w hw_norm hw_im hw_re using hex
        let x : PiLp ∞ Y := WithLp.toLp ∞ w
        have : Nonempty ι := by
          by_contra hmt
          rw [not_nonempty_iff] at hmt
          have hzero : ‖φ‖ = 0 := by rw [PiLp.norm_eq_of_L1]; simp
          exact hφ hzero
        have hx_norm : ‖x‖ ≤ 1 := by
          rw [PiLp.norm_eq_ciSup]
          exact ciSup_le fun i ↦ hw_norm i
        have hsum_re : θ * ‖φ‖ ≤ RCLike.re (Φ x) := by
          calc
            θ * ‖φ‖ = θ * ∑ i : ι, ‖φ i‖ := by rw [PiLp.norm_eq_of_L1]
            _ = ∑ i : ι, θ * ‖φ i‖ := Finset.mul_sum _ _ _
            _ ≤ ∑ i : ι, RCLike.re (φ i (w i)) := Finset.sum_le_sum fun i _ ↦ hw_re i
            _ = RCLike.re (Φ x) := by
              change _ = RCLike.re (∑ i : ι, φ i (w i))
              rw [map_sum]
        have hre_le : RCLike.re (Φ x) ≤ ‖Φ‖ := by
          calc
            RCLike.re (Φ x) ≤ ‖Φ x‖ := RCLike.re_le_norm _
            _ ≤ ‖Φ‖ * ‖x‖ := Φ.le_opNorm x
            _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg Φ)
            _ = ‖Φ‖ := mul_one _
        linarith
      · have hpq : p.toReal.HolderConjugate q.toReal :=
          ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
        have hp0 : 0 < p.toReal := hpq.pos
        have hq0 : 0 < q.toReal := hpq.symm.pos
        let θ : ℝ := (‖Φ‖ / ‖φ‖ + 1) / 2
        have hdiv : ‖Φ‖ / ‖φ‖ < 1 := (div_lt_one hφ_pos).mpr hlt
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ < 1 := by dsimp [θ]; linarith
        have hΦ_lt_θ : ‖Φ‖ < θ * ‖φ‖ := by
          rw [← div_lt_iff₀ hφ_pos]
          dsimp [θ]
          linarith
        have hex : ∀ i : ι, ∃ xi : Y i,
            ‖xi‖ = ‖φ i‖ ^ (q.toReal - 1) ∧ θ * ‖φ i‖ ^ q.toReal ≤ RCLike.re (φ i xi) := by
          intro i
          by_cases hi : ‖φ i‖ = 0
          · refine ⟨0, ?_, ?_⟩
            · rw [norm_zero, hi, Real.zero_rpow hpq.symm.sub_one_pos.ne']
            · rw [map_zero, map_zero, hi, Real.zero_rpow hq0.ne', mul_zero]
          · have hi_pos : 0 < ‖φ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
            obtain ⟨wi, hwn, _, hwr⟩ := exists_unit_re_apply_gt (φ i) hi_pos hθ0 hθ1
            let s : ℝ := ‖φ i‖ ^ (q.toReal - 1)
            have hs_nonneg : 0 ≤ s := Real.rpow_nonneg hi_pos.le _
            refine ⟨(s : 𝕜) • wi, ?_, ?_⟩
            · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hs_nonneg, hwn, mul_one]
            · rw [map_smul, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
                zero_mul, sub_zero]
              calc
                θ * ‖φ i‖ ^ q.toReal = θ * (‖φ i‖ ^ (q.toReal - 1) * ‖φ i‖) := by
                  rw [Real.rpow_sub_one hi_pos.ne', div_mul_cancel₀ _ hi_pos.ne']
                _ = s * (θ * ‖φ i‖) := by ring
                _ ≤ s * RCLike.re (φ i wi) := mul_le_mul_of_nonneg_left hwr.le hs_nonneg
        choose x hx_norm hx_re using hex
        let xLp : PiLp p Y := WithLp.toLp p x
        have hxLp_sum : ∑ i : ι, ‖x i‖ ^ p.toReal = ‖φ‖ ^ q.toReal := by
          calc
            ∑ i : ι, ‖x i‖ ^ p.toReal
              = ∑ i : ι, (‖φ i‖ ^ (q.toReal - 1)) ^ p.toReal := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hx_norm i]
            _ = ∑ i : ι, ‖φ i‖ ^ q.toReal := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Real.rpow_mul (norm_nonneg (φ i)), hpq.symm.sub_one_mul_conj]
            _ = ‖φ‖ ^ q.toReal := by
                rw [PiLp.norm_eq_sum hq0, one_div,
                  Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq0.ne']
        have hxLp_norm : ‖xLp‖ = ‖φ‖ ^ (q.toReal - 1) := by
          rw [PiLp.norm_eq_sum hp0]
          change (∑ i : ι, ‖x i‖ ^ p.toReal) ^ (1 / p.toReal) = _
          rw [hxLp_sum, ← Real.rpow_mul hφ_pos.le, one_div, ← div_eq_mul_inv,
            hpq.symm.div_conj_eq_sub_one]
        have hxLp_pos : 0 < ‖xLp‖ := by
          rw [hxLp_norm]
          exact Real.rpow_pos_of_pos hφ_pos _
        have hsum_re : θ * ‖φ‖ ^ q.toReal ≤ RCLike.re (Φ xLp) := by
          have hφ_pow : ‖φ‖ ^ q.toReal = ∑ i : ι, ‖φ i‖ ^ q.toReal := by
            rw [PiLp.norm_eq_sum hq0, one_div,
              Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq0.ne']
          calc
            θ * ‖φ‖ ^ q.toReal = ∑ i : ι, θ * ‖φ i‖ ^ q.toReal := by
              rw [hφ_pow, Finset.mul_sum]
            _ ≤ ∑ i : ι, RCLike.re (φ i (x i)) := Finset.sum_le_sum fun i _ ↦ hx_re i
            _ = RCLike.re (Φ xLp) := by
              change _ = RCLike.re (∑ i : ι, φ i (x i))
              rw [map_sum]
        have hΦ_ge : (θ * ‖φ‖) * ‖xLp‖ ≤ RCLike.re (Φ xLp) := by
          calc
            (θ * ‖φ‖) * ‖xLp‖ = θ * (‖φ‖ * ‖φ‖ ^ (q.toReal - 1)) := by
              rw [hxLp_norm]; ring
            _ = θ * ‖φ‖ ^ q.toReal := by
              rw [mul_comm ‖φ‖, Real.rpow_sub_one hφ_pos.ne', div_mul_cancel₀ _ hφ_pos.ne']
            _ ≤ RCLike.re (Φ xLp) := hsum_re
        have hΦ_le : RCLike.re (Φ xLp) ≤ ‖Φ‖ * ‖xLp‖ :=
          (RCLike.re_le_norm (Φ xLp)).trans (Φ.le_opNorm xLp)
        have hcontra : θ * ‖φ‖ ≤ ‖Φ‖ := le_of_mul_le_mul_right (hΦ_ge.trans hΦ_le) hxLp_pos
        linarith

private noncomputable def dualPairingInv
    (ψ : StrongDual 𝕜 (PiLp p Y)) : PiLp q (fun i ↦ StrongDual 𝕜 (Y i)) := by
  classical
  exact WithLp.toLp q fun i : ι ↦
    LinearMap.mkContinuous
      ({ toFun := fun v ↦ ψ (PiLp.single p i v)
         map_add' := fun u v ↦ by simp [PiLp.single_add]
         map_smul' := fun c v ↦ by
           rw [RingHom.id_apply, ← piLp_single_smul, map_smul] } : Y i →ₗ[𝕜] 𝕜)
      ‖ψ‖
      fun v ↦ by simpa [PiLp.norm_single] using ψ.le_opNorm (PiLp.single p i v)

omit [Fact (1 ≤ q)] [p.HolderConjugate q] in
private lemma dualPairingInv_apply [DecidableEq ι]
    (ψ : StrongDual 𝕜 (PiLp p Y)) (i : ι) (v : Y i) :
    dualPairingInv 𝕜 Y p q ψ i v = ψ (PiLp.single p i v) := by
  dsimp [dualPairingInv]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The canonical `𝕜`-linear isometric equivalence identifying
`PiLp q (fun i ↦ StrongDual 𝕜 (Y i))` with `StrongDual 𝕜 (PiLp p Y)` via `PiLp.dualPairing`. -/
noncomputable def dualLinearIsometryEquiv :
    PiLp q (fun i ↦ StrongDual 𝕜 (Y i)) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp p Y) where
  toFun := dualPairingCLM 𝕜 Y p q
  invFun := dualPairingInv 𝕜 Y p q
  left_inv φ := by
    classical
    ext i v
    rw [dualPairingInv_apply, dualPairingCLM_apply, dualPairing_single_right]
  right_inv ψ := by
    classical
    ext y
    rw [dualPairingCLM_apply, dualPairing_apply]
    simp_rw [dualPairingInv_apply (𝕜 := 𝕜) (Y := Y) (p := p) (q := q)]
    rw [← map_sum, piLp_sum_single]
  map_add' φ₁ φ₂ := by
    ext y
    simp only [_root_.add_apply, dualPairingCLM_apply, dualPairing_apply,
      PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext y
    simp only [RingHom.id_apply, _root_.smul_apply, dualPairingCLM_apply,
      dualPairing_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  norm_map' := dualPairingCLM_norm_eq 𝕜 Y p q

/-- The continuous `𝕜`-linear equivalence underlying `PiLp.dualLinearIsometryEquiv`. -/
noncomputable abbrev dualContinuousLinearEquiv :
    PiLp q (fun i ↦ StrongDual 𝕜 (Y i)) ≃L[𝕜] StrongDual 𝕜 (PiLp p Y) :=
  (dualLinearIsometryEquiv 𝕜 Y p q).toContinuousLinearEquiv

end EquivDefs

section EquivAPI

variable {𝕜 ι : Type*} [Fintype ι] {Y : ι → Type*} [RCLike 𝕜]
  [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- Forward evaluation formula for `PiLp.dualLinearIsometryEquiv`. -/
@[simp, grind =]
theorem dualLinearIsometryEquiv_apply
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    dualLinearIsometryEquiv 𝕜 Y p q φ y = ∑ i : ι, φ i (y i) := by
  rfl

/-- Bridge expressing `PiLp.dualLinearIsometryEquiv` in terms of `PiLp.dualPairing`. -/
theorem dualLinearIsometryEquiv_apply_eq_pairing
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (y : PiLp p Y) :
    dualLinearIsometryEquiv 𝕜 Y p q φ y = dualPairing φ y := by
  rfl

/-- Forward evaluation of `PiLp.dualLinearIsometryEquiv` at a single-coordinate vector
`PiLp.single p i v`. -/
theorem dualLinearIsometryEquiv_apply_single [DecidableEq ι]
    (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) (i : ι) (v : Y i) :
    dualLinearIsometryEquiv 𝕜 Y p q φ (PiLp.single p i v) = φ i v :=
  dualPairing_single_right φ i v

/-- Forward evaluation of a single-coordinate dual functional `PiLp.single q i ψ`. -/
theorem dualLinearIsometryEquiv_single_apply [DecidableEq ι]
    (i : ι) (ψ : StrongDual 𝕜 (Y i)) (y : PiLp p Y) :
    dualLinearIsometryEquiv 𝕜 Y p q (PiLp.single q i ψ) y = ψ (y i) :=
  dualPairing_single_left i ψ y

/-- Componentwise evaluation of `(PiLp.dualLinearIsometryEquiv 𝕜 Y p q).symm` via
`PiLp.single p`. -/
@[simp, grind =]
theorem dualLinearIsometryEquiv_symm_apply [DecidableEq ι]
    (ψ : StrongDual 𝕜 (PiLp p Y)) (i : ι) (v : Y i) :
    ((dualLinearIsometryEquiv 𝕜 Y p q).symm ψ) i v = ψ (PiLp.single p i v) := by
  have h := dualLinearIsometryEquiv_apply_single (p := p) (q := q)
    ((dualLinearIsometryEquiv 𝕜 Y p q).symm ψ) i v
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Operator norm preservation under `PiLp.dualLinearIsometryEquiv`. -/
theorem norm_dualLinearIsometryEquiv (φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))) :
    ‖dualLinearIsometryEquiv 𝕜 Y p q φ‖ = ‖φ‖ :=
  (dualLinearIsometryEquiv 𝕜 Y p q).norm_map φ

end EquivAPI

end DualEquiv

/-! ### Hölder equality conditions for `PiLp.dualPairing` -/

section HolderEquality

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

private lemma sum_re_and_sum_norm_eq_of_dualPairing_eq
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp p Y}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) :
    (∀ i, RCLike.re (φ i (y i)) = ‖φ i‖ * ‖y i‖) ∧
      ∑ i : ι, ‖φ i‖ * ‖y i‖ = ‖φ‖ * ‖y‖ := by
  have hre : ∑ i : ι, RCLike.re (φ i (y i)) = ‖φ‖ * ‖y‖ := by
    have := congrArg RCLike.re h
    simpa [dualPairing_apply, map_sum, RCLike.ofReal_re] using this
  have hle1 : ∀ i : ι, RCLike.re (φ i (y i)) ≤ ‖φ i‖ * ‖y i‖ := fun i ↦
    (RCLike.re_le_norm (φ i (y i))).trans ((φ i).le_opNorm (y i))
  have hsum1 : ∑ i : ι, RCLike.re (φ i (y i)) ≤ ∑ i : ι, ‖φ i‖ * ‖y i‖ :=
    Finset.sum_le_sum fun i _ ↦ hle1 i
  have hsum2 : ∑ i : ι, ‖φ i‖ * ‖y i‖ ≤ ‖φ‖ * ‖y‖ := sum_norm_mul_norm_le φ y
  have hsum_eq1 : ∑ i : ι, RCLike.re (φ i (y i)) = ∑ i : ι, ‖φ i‖ * ‖y i‖ :=
    le_antisymm hsum1 (hre ▸ hsum2)
  have hsum_eq2 : ∑ i : ι, ‖φ i‖ * ‖y i‖ = ‖φ‖ * ‖y‖ :=
    le_antisymm hsum2 (hre ▸ hsum1)
  have hpt : ∀ i ∈ (Finset.univ : Finset ι), RCLike.re (φ i (y i)) = ‖φ i‖ * ‖y i‖ :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle1 i).mp hsum_eq1
  exact ⟨fun i ↦ hpt i (Finset.mem_univ i), hsum_eq2⟩

/-- If `dualPairing φ y = ‖φ‖ * ‖y‖`, then every coordinate realizes its real Hölder bound
`RCLike.re (φ i (y i)) = ‖φ i‖ * ‖y i‖`. -/
theorem re_apply_eq_norm_mul_norm_of_dualPairing_eq
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp p Y}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) (i : ι) :
    RCLike.re (φ i (y i)) = ‖φ i‖ * ‖y i‖ :=
  (sum_re_and_sum_norm_eq_of_dualPairing_eq h).1 i

/-- **Coordinate alignment in Hölder equality**: if `dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, then
`φ i (y i) = (‖φ i‖ * ‖y i‖ : 𝕜)` for every `i : ι`. -/
theorem apply_eq_norm_mul_norm_of_dualPairing_eq
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp p Y}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) :
    ∀ i : ι, φ i (y i) = (‖φ i‖ * ‖y i‖ : 𝕜) := by
  intro i
  have hre : RCLike.re (φ i (y i)) = ‖φ i‖ * ‖y i‖ :=
    re_apply_eq_norm_mul_norm_of_dualPairing_eq h i
  have hnorm_le : ‖φ i (y i)‖ ≤ RCLike.re (φ i (y i)) :=
    hre.symm ▸ (φ i).le_opNorm (y i)
  have hsq : ‖φ i (y i)‖ ^ 2 ≤ RCLike.re (φ i (y i)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [RCLike.norm_sq_eq_def] at hsq
  have him_sq : RCLike.im (φ i (y i)) ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have him : RCLike.im (φ i (y i)) = 0 := sq_eq_zero_iff.mp him_sq
  apply RCLike.ext
  · simp [hre]
  · simp [him]

/-- **Hölder norm-ratio equality (`1 < p < ∞`)**: if `dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, then for
every coordinate `i`, `‖φ i‖ ^ q.toReal * ‖y‖ ^ p.toReal = ‖φ‖ ^ q.toReal * ‖y i‖ ^ p.toReal`. -/
theorem norm_apply_rpow_eq_of_dualPairing_eq (hp : 1 < p) (hp_top : p ≠ ∞)
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp p Y}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) :
    ∀ i : ι, ‖φ i‖ ^ q.toReal * ‖y‖ ^ p.toReal = ‖φ‖ ^ q.toReal * ‖y i‖ ^ p.toReal := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp.ne'
  have hpq : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hp0 : 0 < p.toReal := hpq.pos
  have hq0 : 0 < q.toReal := hpq.symm.pos
  intro i
  by_cases hφ : ‖φ‖ = 0
  · have hφi : ‖φ i‖ = 0 := le_antisymm (hφ ▸ PiLp.norm_apply_le φ i) (norm_nonneg _)
    simp [hφ, hφi, hq0.ne']
  · by_cases hy : ‖y‖ = 0
    · have hyi : ‖y i‖ = 0 := le_antisymm (hy ▸ PiLp.norm_apply_le y i) (norm_nonneg _)
      simp [hy, hyi, hp0.ne']
    · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hφ)
      have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
      have hsum_eq : ∑ j : ι, ‖φ j‖ * ‖y j‖ = ‖φ‖ * ‖y‖ :=
        (sum_re_and_sum_norm_eq_of_dualPairing_eq h).2
      let a : ι → ℝ := fun j ↦ ‖y j‖ / ‖y‖
      let b : ι → ℝ := fun j ↦ ‖φ j‖ / ‖φ‖
      have ha : ∀ j, 0 ≤ a j := fun j ↦ div_nonneg (norm_nonneg _) hy_pos.le
      have hb : ∀ j, 0 ≤ b j := fun j ↦ div_nonneg (norm_nonneg _) hφ_pos.le
      have hsum_a : ∑ j : ι, a j ^ p.toReal = 1 := by
        calc
          ∑ j : ι, (‖y j‖ / ‖y‖) ^ p.toReal
            = ∑ j : ι, ‖y j‖ ^ p.toReal / ‖y‖ ^ p.toReal := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.div_rpow (norm_nonneg _) hy_pos.le]
          _ = (∑ j : ι, ‖y j‖ ^ p.toReal) / ‖y‖ ^ p.toReal := (Finset.sum_div _ _ _).symm
          _ = ‖y‖ ^ p.toReal / ‖y‖ ^ p.toReal := by
              rw [PiLp.norm_eq_sum hp0, one_div,
                Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hp0.ne']
          _ = 1 := div_self (Real.rpow_pos_of_pos hy_pos _).ne'
      have hsum_b : ∑ j : ι, b j ^ q.toReal = 1 := by
        calc
          ∑ j : ι, (‖φ j‖ / ‖φ‖) ^ q.toReal
            = ∑ j : ι, ‖φ j‖ ^ q.toReal / ‖φ‖ ^ q.toReal := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Real.div_rpow (norm_nonneg _) hφ_pos.le]
          _ = (∑ j : ι, ‖φ j‖ ^ q.toReal) / ‖φ‖ ^ q.toReal := (Finset.sum_div _ _ _).symm
          _ = ‖φ‖ ^ q.toReal / ‖φ‖ ^ q.toReal := by
              rw [PiLp.norm_eq_sum hq0, one_div,
                Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq0.ne']
          _ = 1 := div_self (Real.rpow_pos_of_pos hφ_pos _).ne'
      have hsum_ab : ∑ j : ι, a j * b j = 1 := by
        calc
          ∑ j : ι, (‖y j‖ / ‖y‖) * (‖φ j‖ / ‖φ‖)
            = (∑ j : ι, ‖φ j‖ * ‖y j‖) / (‖φ‖ * ‖y‖) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (‖φ‖ * ‖y‖) / (‖φ‖ * ‖y‖) := by rw [hsum_eq]
          _ = 1 := div_self (mul_pos hφ_pos hy_pos).ne'
      have hYoung_le : ∀ j ∈ (Finset.univ : Finset ι),
          a j * b j ≤ a j ^ p.toReal / p.toReal + b j ^ q.toReal / q.toReal := fun j _ ↦
        Real.young_inequality_of_nonneg (ha j) (hb j) hpq
      have hYoung_sum :
          ∑ j : ι, a j * b j =
            ∑ j : ι, (a j ^ p.toReal / p.toReal + b j ^ q.toReal / q.toReal) := by
        rw [hsum_ab, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
          hsum_a, hsum_b, one_div, one_div, hpq.inv_add_inv_eq_one]
      have hYoung_eq : a i * b i = a i ^ p.toReal / p.toReal + b i ^ q.toReal / q.toReal :=
        (Finset.sum_eq_sum_iff_of_le hYoung_le).mp hYoung_sum i (Finset.mem_univ i)
      have hrpow_eq : a i ^ p.toReal = b i ^ q.toReal :=
        (Real.young_inequality_eq_iff_of_nonneg (ha i) (hb i) hpq).mp hYoung_eq
      dsimp only [a, b] at hrpow_eq
      rw [Real.div_rpow (norm_nonneg _) hy_pos.le,
        Real.div_rpow (norm_nonneg _) hφ_pos.le] at hrpow_eq
      have hden_y : ‖y‖ ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hy_pos _).ne'
      have hden_φ : ‖φ‖ ^ q.toReal ≠ 0 := (Real.rpow_pos_of_pos hφ_pos _).ne'
      calc
        ‖φ i‖ ^ q.toReal * ‖y‖ ^ p.toReal
          = (‖φ i‖ ^ q.toReal / ‖φ‖ ^ q.toReal) * ‖φ‖ ^ q.toReal * ‖y‖ ^ p.toReal := by
            rw [div_mul_cancel₀ _ hden_φ]
        _ = (‖y i‖ ^ p.toReal / ‖y‖ ^ p.toReal) * ‖φ‖ ^ q.toReal * ‖y‖ ^ p.toReal := by
            rw [hrpow_eq]
        _ = ‖φ‖ ^ q.toReal * ‖y i‖ ^ p.toReal := by
            rw [mul_assoc, mul_comm (‖φ‖ ^ q.toReal), ← mul_assoc, div_mul_cancel₀ _ hden_y,
              mul_comm]

/-- **Hölder norm formula (`1 < p < ∞`, seminormed version)**: when `‖y‖ ≠ 0` and
`dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, each dual coordinate has norm
`‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1)`. -/
theorem norm_apply_eq_of_dualPairing_eq_of_norm_ne_zero (hp : 1 < p) (hp_top : p ≠ ∞)
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp p Y}
    (hy : ‖y‖ ≠ 0) (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) :
    ∀ i : ι, ‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1) := by
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp.ne'
  have hpq : p.toReal.HolderConjugate q.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top hp_top hq_top
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  have hq0 : 0 < q.toReal := hpq.symm.pos
  intro i
  have hpow := norm_apply_rpow_eq_of_dualPairing_eq hp hp_top h i
  have hdiv : ‖φ i‖ ^ q.toReal = (‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1)) ^ q.toReal := by
    rw [Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hy_pos.le) _),
      ← Real.rpow_mul (div_nonneg (norm_nonneg _) hy_pos.le),
      hpq.sub_one_mul_conj, Real.div_rpow (norm_nonneg _) hy_pos.le, ← mul_div_assoc,
      eq_div_iff (Real.rpow_pos_of_pos hy_pos _).ne']
    exact hpow
  have h1 : ‖φ i‖ = (‖φ i‖ ^ q.toReal) ^ q.toReal⁻¹ :=
    (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
  have h2 :
      ‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1) =
        ((‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1)) ^ q.toReal) ^ q.toReal⁻¹ :=
    (Real.rpow_rpow_inv (by positivity) hq0.ne').symm
  rw [h1, h2, hdiv]

/-- **Hölder norm formula (`1 < p < ∞`)**: in normed coordinate spaces, if `y ≠ 0` and
`dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, then `‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1)`. -/
theorem norm_apply_eq_of_dualPairing_eq {Z : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    {φ : PiLp q (fun i ↦ StrongDual 𝕜 (Z i))} {y : PiLp p Z}
    (hy : y ≠ 0) (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) :
    ∀ i : ι, ‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ (p.toReal - 1) :=
  norm_apply_eq_of_dualPairing_eq_of_norm_ne_zero hp hp_top (norm_ne_zero_iff.mpr hy) h

/-- **Hölder norm saturation (`p = 1`, `q = ∞`, seminormed version)**: when `p = 1`, `q = ∞`,
`dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, and `0 < ‖y i‖`, one has `‖φ i‖ = ‖φ‖`. -/
theorem norm_apply_eq_of_dualPairing_eq_one_of_norm_pos
    {φ : PiLp ∞ (fun i ↦ StrongDual 𝕜 (Y i))} {y : PiLp 1 Y}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) {i : ι} (hyi : 0 < ‖y i‖) :
    ‖φ i‖ = ‖φ‖ := by
  have hsum_eq : ∑ j : ι, ‖φ j‖ * ‖y j‖ = ‖φ‖ * ‖y‖ :=
    (sum_re_and_sum_norm_eq_of_dualPairing_eq h).2
  have hle : ∀ j : ι, ‖φ j‖ * ‖y j‖ ≤ ‖φ‖ * ‖y j‖ := fun j ↦
    mul_le_mul_of_nonneg_right (PiLp.norm_apply_le φ j) (norm_nonneg (y j))
  have hsum_rhs : ∑ j : ι, ‖φ j‖ * ‖y j‖ = ∑ j : ι, ‖φ‖ * ‖y j‖ := by
    rw [hsum_eq, ← Finset.mul_sum, PiLp.norm_eq_of_L1]
  have hpt : ‖φ i‖ * ‖y i‖ = ‖φ‖ * ‖y i‖ :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hle j).mp hsum_rhs i (Finset.mem_univ i)
  exact mul_right_cancel₀ hyi.ne' hpt

/-- **Hölder norm saturation (`p = 1`, `q = ∞`)**: in normed coordinate spaces, when `p = 1`,
`q = ∞`, `dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)`, and `y i ≠ 0`, one has `‖φ i‖ = ‖φ‖`. -/
theorem norm_apply_eq_of_dualPairing_eq_one {Z : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    {φ : PiLp ∞ (fun i ↦ StrongDual 𝕜 (Z i))} {y : PiLp 1 Z}
    (h : dualPairing φ y = (‖φ‖ * ‖y‖ : 𝕜)) {i : ι} (hyi : y i ≠ 0) :
    ‖φ i‖ = ‖φ‖ :=
  norm_apply_eq_of_dualPairing_eq_one_of_norm_pos h (norm_pos_iff.mpr hyi)

end HolderEquality

/-! ### Extreme points of the closed unit ball in `PiLp q Z` -/

section ExtremePoints

variable {ι : Type*} [Fintype ι] {Z : ι → Type*}

section LinftyExtreme

variable [∀ i, SeminormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]

/-- The extreme points of the closed unit ball of `PiLp ∞ Z` correspond under `WithLp.linearEquiv`
to the product of the extreme points of the coordinate closed unit balls. -/
theorem extremePoints_closedBall_infty :
    (Metric.closedBall (0 : PiLp ∞ Z) 1).extremePoints ℝ =
      (WithLp.linearEquiv ∞ ℝ (∀ i, Z i)).symm ''
        Set.univ.pi (fun i ↦ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ) := by
  let e := WithLp.linearEquiv ∞ ℝ (∀ i, Z i)
  have him : e '' Metric.closedBall (0 : PiLp ∞ Z) 1 =
      Set.univ.pi (fun i ↦ Metric.closedBall (0 : Z i) 1) := by
    ext g
    simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, Set.mem_univ_pi, e]
    constructor
    · rintro ⟨f, hf, rfl⟩ i
      exact (PiLp.norm_apply_le f i).trans hf
    · intro hg
      refine ⟨WithLp.toLp ∞ g, ?_, rfl⟩
      rw [PiLp.norm_toLp]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hg
  have hcomp : e '' (Metric.closedBall (0 : PiLp ∞ Z) 1).extremePoints ℝ =
      Set.univ.pi (fun i ↦ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ) := by
    rw [image_extremePoints, him, extremePoints_pi]
  calc
    (Metric.closedBall (0 : PiLp ∞ Z) 1).extremePoints ℝ
      = e.symm '' (e '' (Metric.closedBall (0 : PiLp ∞ Z) 1).extremePoints ℝ) := by
        ext f
        simp [e]
    _ = e.symm '' Set.univ.pi (fun i ↦ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ) := by
        rw [hcomp]

/-- Membership characterization for extreme points of the closed unit ball of `PiLp ∞ Z`:
`f` is extreme if and only if each coordinate `f i` is extreme in the closed unit ball of
`Z i`. -/
theorem mem_extremePoints_closedBall_infty_iff (f : PiLp ∞ Z) :
    f ∈ (Metric.closedBall (0 : PiLp ∞ Z) 1).extremePoints ℝ ↔
      ∀ i, f i ∈ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ := by
  rw [extremePoints_closedBall_infty]
  constructor
  · rintro ⟨g, hg, rfl⟩ i
    exact hg i (Set.mem_univ i)
  · intro hf
    exact ⟨WithLp.ofLp f, fun i _ ↦ hf i, rfl⟩

end LinftyExtreme

section FiniteQExtreme

variable [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]

/-- In any nontrivial `PiLp q Z` (`1 ≤ q ≤ ∞`), every extreme point of the closed unit ball has
unit norm. -/
theorem norm_eq_one_of_mem_extremePoints_closedBall {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Nontrivial (PiLp q Z)] {f : PiLp q Z}
    (hf : f ∈ (Metric.closedBall (0 : PiLp q Z) 1).extremePoints ℝ) :
    ‖f‖ = 1 := by
  have hle : ‖f‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset hf
  refine hle.eq_or_lt.resolve_right fun hlt ↦ ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : PiLp q Z)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let r : ℝ := (1 - ‖f‖) / ‖v‖
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hlt) hv_pos
  let w : PiLp q Z := r • v
  have hw_norm : ‖w‖ = 1 - ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, div_mul_cancel₀ _ hv_pos.ne']
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact (sub_pos.mpr hlt).ne')
  have hf1 : f + w ∈ Metric.closedBall (0 : PiLp q Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖f + w‖ ≤ ‖f‖ + ‖w‖ := norm_add_le f w
      _ = 1 := by rw [hw_norm]; ring
  have hf2 : f - w ∈ Metric.closedBall (0 : PiLp q Z) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖f - w‖ ≤ ‖f‖ + ‖w‖ := norm_sub_le f w
      _ = 1 := by rw [hw_norm]; ring
  have hseg : f ∈ openSegment ℝ (f + w) (f - w) := by
    refine ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add, smul_sub]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
    module
  have heq := ((mem_extremePoints.mp hf).2 (f + w) hf1 (f - w) hf2 hseg).1
  exact hw_ne (add_left_cancel (heq.trans (add_zero f).symm))

/-- Sufficient condition for extreme points of the closed unit ball of `PiLp q Z` (`1 < q < ∞`)
without any `Nontrivial` assumption: if `‖f‖ = 1` and every nonzero coordinate normalizes to an
extreme point of the coordinate unit ball, then `f` is extreme. -/
theorem mem_extremePoints_closedBall_of_one_lt {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) {f : PiLp q Z} (hf_norm : ‖f‖ = 1)
    (hcoord : ∀ i : ι, f i ≠ 0 →
      ‖f i‖⁻¹ • f i ∈ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ) :
    f ∈ (Metric.closedBall (0 : PiLp q Z) 1).extremePoints ℝ := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq_real
  have hconv := strictConvexOn_rpow hq_real
  rw [mem_extremePoints]
  refine ⟨by simp [Metric.mem_closedBall, dist_zero_right, hf_norm], ?_⟩
  rintro g₁ hg₁ g₂ hg₂ ⟨a, b, ha, hb, hab, hcomb⟩
  have hg₁_norm : ‖g₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg₁
  have hg₂_norm : ‖g₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hg₂
  have hsum_eq (u : PiLp q Z) : ∑ i : ι, ‖u i‖ ^ q.toReal = ‖u‖ ^ q.toReal := by
    rw [PiLp.norm_eq_sum hq0, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hq0.ne']
  have htri_pow (i : ι) : ‖f i‖ ^ q.toReal ≤ (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal := by
    have hfi : ‖f i‖ ≤ a * ‖g₁ i‖ + b * ‖g₂ i‖ := by
      calc
        ‖f i‖ = ‖a • g₁ i + b • g₂ i‖ := by
          have := congrArg (fun x : PiLp q Z ↦ x i) hcomb
          simpa using congrArg norm this.symm
        _ ≤ ‖a • g₁ i‖ + ‖b • g₂ i‖ := norm_add_le _ _
        _ = a * ‖g₁ i‖ + b * ‖g₂ i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    exact Real.rpow_le_rpow (norm_nonneg _) hfi hq0.le
  have hconv_le (i : ι) :
      (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal ≤ a * ‖g₁ i‖ ^ q.toReal + b * ‖g₂ i‖ ^ q.toReal :=
    hconv.convexOn.2 (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _))
      ha.le hb.le hab
  have hsum1 : ∑ i : ι, ‖f i‖ ^ q.toReal ≤ ∑ i : ι, (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal :=
    Finset.sum_le_sum fun i _ ↦ htri_pow i
  have hsum2 :
      ∑ i : ι, (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal ≤
        ∑ i : ι, (a * ‖g₁ i‖ ^ q.toReal + b * ‖g₂ i‖ ^ q.toReal) :=
    Finset.sum_le_sum fun i _ ↦ hconv_le i
  have hrhs_le :
      ∑ i : ι, (a * ‖g₁ i‖ ^ q.toReal + b * ‖g₂ i‖ ^ q.toReal) ≤ 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_eq g₁, hsum_eq g₂]
    have hg₁_pow : ‖g₁‖ ^ q.toReal ≤ 1 := Real.rpow_le_one (norm_nonneg _) hg₁_norm hq0.le
    have hg₂_pow : ‖g₂‖ ^ q.toReal ≤ 1 := Real.rpow_le_one (norm_nonneg _) hg₂_norm hq0.le
    nlinarith
  have hlhs_one : ∑ i : ι, ‖f i‖ ^ q.toReal = 1 := by
    rw [hsum_eq f, hf_norm, Real.one_rpow]
  have hsum_eq1 :
      ∑ i : ι, ‖f i‖ ^ q.toReal = ∑ i : ι, (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal :=
    le_antisymm hsum1 (hlhs_one ▸ hsum2.trans hrhs_le)
  have hsum_eq2 :
      ∑ i : ι, (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal =
        ∑ i : ι, (a * ‖g₁ i‖ ^ q.toReal + b * ‖g₂ i‖ ^ q.toReal) :=
    le_antisymm hsum2 (by linarith [hlhs_one, hsum1, hrhs_le])
  have hpt1 : ∀ i : ι, ‖f i‖ ^ q.toReal = (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal := fun i ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ htri_pow j).mp hsum_eq1 i (Finset.mem_univ i)
  have hpt2 :
      ∀ i : ι, (a * ‖g₁ i‖ + b * ‖g₂ i‖) ^ q.toReal =
        a * ‖g₁ i‖ ^ q.toReal + b * ‖g₂ i‖ ^ q.toReal := fun i ↦
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hconv_le j).mp hsum_eq2 i (Finset.mem_univ i)
  have hnorm_eq : ∀ i : ι, ‖g₁ i‖ = ‖f i‖ ∧ ‖g₂ i‖ = ‖f i‖ := by
    intro i
    have h12 : ‖g₁ i‖ = ‖g₂ i‖ := by
      by_contra hne
      have hstrict := hconv.2 (Set.mem_Ici.mpr (norm_nonneg _)) (Set.mem_Ici.mpr (norm_nonneg _))
        hne ha hb hab
      simp only [smul_eq_mul] at hstrict
      linarith [hpt2 i]
    have hpow_f : ‖f i‖ ^ q.toReal = ‖g₁ i‖ ^ q.toReal := by
      have hlin : a * ‖g₁ i‖ + b * ‖g₂ i‖ = ‖g₁ i‖ := by
        rw [← h12, ← add_mul, hab, one_mul]
      simpa [hlin] using hpt1 i
    have hf_g1 : ‖f i‖ = ‖g₁ i‖ := by
      calc
        ‖f i‖ = (‖f i‖ ^ q.toReal) ^ q.toReal⁻¹ :=
          (Real.rpow_rpow_inv (norm_nonneg _) hq0.ne').symm
        _ = (‖g₁ i‖ ^ q.toReal) ^ q.toReal⁻¹ := by rw [hpow_f]
        _ = ‖g₁ i‖ := Real.rpow_rpow_inv (norm_nonneg _) hq0.ne'
    exact ⟨hf_g1.symm, h12.symm.trans hf_g1.symm⟩
  have hcoord_eq : ∀ i : ι, g₁ i = f i ∧ g₂ i = f i := by
    intro i
    rcases eq_or_ne (f i) 0 with hfi | hfi
    · have hg10 : ‖g₁ i‖ = 0 := (hnorm_eq i).1.trans (by simp [hfi])
      have hg20 : ‖g₂ i‖ = 0 := (hnorm_eq i).2.trans (by simp [hfi])
      exact ⟨(norm_eq_zero.mp hg10).trans hfi.symm, (norm_eq_zero.mp hg20).trans hfi.symm⟩
    · have hfi_pos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
      let u₁ : Z i := ‖f i‖⁻¹ • g₁ i
      let u₂ : Z i := ‖f i‖⁻¹ • g₂ i
      have hu₁ : u₁ ∈ Metric.closedBall (0 : Z i) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le), (hnorm_eq i).1,
          inv_mul_cancel₀ hfi_pos.ne']
      have hu₂ : u₂ ∈ Metric.closedBall (0 : Z i) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le), (hnorm_eq i).2,
          inv_mul_cancel₀ hfi_pos.ne']
      have hseg_i : ‖f i‖⁻¹ • f i ∈ openSegment ℝ u₁ u₂ := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        calc
          a • u₁ + b • u₂ = a • (‖f i‖⁻¹ • g₁ i) + b • (‖f i‖⁻¹ • g₂ i) := rfl
          _ = ‖f i‖⁻¹ • (a • g₁ i + b • g₂ i) := by
            rw [smul_comm a ‖f i‖⁻¹, smul_comm b ‖f i‖⁻¹, ← smul_add]
          _ = ‖f i‖⁻¹ • f i := by
            have := congrArg (fun x : PiLp q Z ↦ x i) hcomb
            simpa using congrArg (‖f i‖⁻¹ • ·) this
      obtain ⟨h1u, h2u⟩ := (mem_extremePoints.mp (hcoord i hfi)).2 u₁ hu₁ u₂ hu₂ hseg_i
      have h1g : g₁ i = f i := by
        have := congrArg (‖f i‖ • ·) h1u
        simpa [u₁, smul_smul, mul_inv_cancel₀ hfi_pos.ne'] using this
      have h2g : g₂ i = f i := by
        have := congrArg (‖f i‖ • ·) h2u
        simpa [u₂, smul_smul, mul_inv_cancel₀ hfi_pos.ne'] using this
      exact ⟨h1g, h2g⟩
  exact ⟨PiLp.ext fun i ↦ (hcoord_eq i).1, PiLp.ext fun i ↦ (hcoord_eq i).2⟩

/-- Extreme-point characterization on the closed unit ball of `PiLp q Z` (`1 < q < ∞`) valid
without assuming `Nontrivial (PiLp q Z)` (including subsingletons such as empty index sets). -/
theorem mem_extremePoints_closedBall_iff_of_one_lt_or_subsingleton {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) (f : PiLp q Z) :
    f ∈ (Metric.closedBall (0 : PiLp q Z) 1).extremePoints ℝ ↔
      (Subsingleton (PiLp q Z) ∨ ‖f‖ = 1) ∧
        ∀ i : ι, f i ≠ 0 → ‖f i‖⁻¹ • f i ∈ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ := by
  constructor
  · intro hf
    have hnorm : Subsingleton (PiLp q Z) ∨ ‖f‖ = 1 := by
      by_cases hsub : Subsingleton (PiLp q Z)
      · exact Or.inl hsub
      · have : Nontrivial (PiLp q Z) := not_subsingleton_iff_nontrivial.mp hsub
        exact Or.inr (norm_eq_one_of_mem_extremePoints_closedBall hf)
    refine ⟨hnorm, fun i hfi ↦ ?_⟩
    have hfi_pos : 0 < ‖f i‖ := norm_pos_iff.mpr hfi
    let u : Z i := ‖f i‖⁻¹ • f i
    have hu_mem : u ∈ Metric.closedBall (0 : Z i) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hfi_pos.le), inv_mul_cancel₀ hfi_pos.ne']
    rw [mem_extremePoints]
    refine ⟨hu_mem, ?_⟩
    rintro u₁ hu₁ u₂ hu₂ ⟨a, b, ha, hb, hab, hseg⟩
    have hu₁_norm : ‖u₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
    have hu₂_norm : ‖u₂‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
    have hf_le : ‖f‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using extremePoints_subset hf
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hq_top
    classical
    let g₁ : PiLp q Z := f - PiLp.single q i (f i) + PiLp.single q i (‖f i‖ • u₁)
    let g₂ : PiLp q Z := f - PiLp.single q i (f i) + PiLp.single q i (‖f i‖ • u₂)
    have hg_le : ∀ {w : Z i}, ‖w‖ ≤ 1 →
        f - PiLp.single q i (f i) + PiLp.single q i (‖f i‖ • w) ∈
          Metric.closedBall (0 : PiLp q Z) 1 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_sum hq_pos]
      have hsum_le :
          (∑ j : ι, ‖(f - PiLp.single q i (f i) + PiLp.single q i (‖f i‖ • w)) j‖ ^ q.toReal) ≤
            ∑ j : ι, ‖f j‖ ^ q.toReal := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j = i
        · subst hj
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.single_eq_same, sub_self, zero_add]
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq_pos.le
          rw [norm_smul, Real.norm_of_nonneg hfi_pos.le]
          exact mul_le_of_le_one_right hfi_pos.le hw
        · simp [hj]
      have hf_sum : (∑ j : ι, ‖f j‖ ^ q.toReal) ^ (1 / q.toReal) ≤ 1 := by
        simpa [PiLp.norm_eq_sum hq_pos] using hf_le
      calc
        (∑ j : ι, ‖(f - PiLp.single q i (f i) + PiLp.single q i (‖f i‖ • w)) j‖ ^ q.toReal) ^
            (1 / q.toReal)
          ≤ (∑ j : ι, ‖f j‖ ^ q.toReal) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
        _ ≤ 1 := hf_sum
    have hg₁ : g₁ ∈ Metric.closedBall (0 : PiLp q Z) 1 := hg_le hu₁_norm
    have hg₂ : g₂ ∈ Metric.closedBall (0 : PiLp q Z) 1 := hg_le hu₂_norm
    have hf_seg : f ∈ openSegment ℝ g₁ g₂ := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [g₁, g₂, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same,
          sub_self, zero_add]
        calc
          a • (‖f j‖ • u₁) + b • (‖f j‖ • u₂)
            = ‖f j‖ • (a • u₁ + b • u₂) := by
              rw [smul_comm a ‖f j‖, smul_comm b ‖f j‖, ← smul_add]
          _ = ‖f j‖ • (‖f j‖⁻¹ • f j) := by rw [hseg]
          _ = f j := by rw [smul_smul, mul_inv_cancel₀ hfi_pos.ne', one_smul]
      · simp [g₁, g₂, hj, ← add_smul, hab]
    obtain ⟨h1g, h2g⟩ := (mem_extremePoints.mp hf).2 g₁ hg₁ g₂ hg₂ hf_seg
    have h1i : ‖f i‖ • u₁ = f i := by
      have := congrArg (fun x : PiLp q Z ↦ x i) h1g
      simpa [g₁] using this
    have h2i : ‖f i‖ • u₂ = f i := by
      have := congrArg (fun x : PiLp q Z ↦ x i) h2g
      simpa [g₂] using this
    refine ⟨?_, ?_⟩
    · have := congrArg (‖f i‖⁻¹ • ·) h1i
      simpa [u, smul_smul, inv_mul_cancel₀ hfi_pos.ne'] using this
    · have := congrArg (‖f i‖⁻¹ • ·) h2i
      simpa [u, smul_smul, inv_mul_cancel₀ hfi_pos.ne'] using this
  · rintro ⟨hsub | hf_norm, hcoord⟩
    · have : Subsingleton (PiLp q Z) := hsub
      rw [Set.extremePoints_eq_self]
      rw [Metric.mem_closedBall, dist_zero_right, Subsingleton.elim f 0, norm_zero]
      exact zero_le_one
    · exact mem_extremePoints_closedBall_of_one_lt hq hq_top hf_norm hcoord

/-- **Extreme points of the closed unit ball of `PiLp q Z` (`1 < q < ∞`)**: in any nontrivial
finite `ℓ^q`-product of real normed spaces (`1 < q < ∞`), `f` is an extreme point of the closed
unit ball if and only if `‖f‖ = 1` and every nonzero coordinate `f i` normalizes to an extreme
point of the closed unit ball of `Z i`. -/
theorem mem_extremePoints_closedBall_iff_of_one_lt {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Nontrivial (PiLp q Z)] (hq : 1 < q) (hq_top : q ≠ ∞) (f : PiLp q Z) :
    f ∈ (Metric.closedBall (0 : PiLp q Z) 1).extremePoints ℝ ↔
      ‖f‖ = 1 ∧
        ∀ i : ι, f i ≠ 0 → ‖f i‖⁻¹ • f i ∈ (Metric.closedBall (0 : Z i) 1).extremePoints ℝ := by
  rw [mem_extremePoints_closedBall_iff_of_one_lt_or_subsingleton hq hq_top f]
  simp [not_subsingleton]

end FiniteQExtreme

end ExtremePoints

/-! ### Reflexivity and smoothness of finite `ℓ^p` spaces -/

section ReflexiveSmoothness

private noncomputable def piSingleCLM {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] (Y : ι → Type*)
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)] (i : ι) :
    Y i →L[𝕜] ∀ j : ι, Y j :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ Pi.single i v
       map_add' := fun u v ↦ by simp [Pi.single_add]
       map_smul' := fun c v ↦ by
         ext j
         by_cases hj : j = i
         · subst hj
           simp
         · simp [hj] } : Y i →ₗ[𝕜] ∀ j : ι, Y j)
    1
    fun v ↦ by
      rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
      intro j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]

private lemma pi_sum_piSingleCLM {𝕜 ι : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] {Y : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)] (y : ∀ j : ι, Y j) :
    (∑ i : ι, piSingleCLM (𝕜 := 𝕜) Y i (y i)) = y := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [piSingleCLM]
  · intro i _ hij
    simp [piSingleCLM, hij.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

private lemma surjective_inclusionInDoubleDual_pi_iff {𝕜 ι : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕜] {Y : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (∀ i : ι, Y i)) ↔
      ∀ i : ι, Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Y i)) := by
  classical
  constructor
  · intro hPi i Φi
    let compSingle : StrongDual 𝕜 (∀ j, Y j) →L[𝕜] StrongDual 𝕜 (Y i) :=
      ContinuousLinearMap.precomp 𝕜 (piSingleCLM Y i)
    let Φ : StrongDual 𝕜 (StrongDual 𝕜 (∀ j, Y j)) := Φi.comp compSingle
    obtain ⟨y, hy⟩ := hPi Φ
    refine ⟨y i, ContinuousLinearMap.ext fun g ↦ ?_⟩
    let ψ : StrongDual 𝕜 (∀ j, Y j) := g.comp (ContinuousLinearMap.proj i)
    have hψ : ψ y = Φ ψ := congrArg (fun ξ : StrongDual 𝕜 (StrongDual 𝕜 (∀ j, Y j)) ↦ ξ ψ) hy
    have hcomp : compSingle ψ = g := by
      ext v
      simp [compSingle, ψ, piSingleCLM]
    simpa [NormedSpace.dual_def, ψ, Φ, hcomp] using hψ
  · intro hY Φ
    have hy : ∀ i : ι, ∃ yi : Y i,
        NormedSpace.inclusionInDoubleDual 𝕜 (Y i) yi =
          Φ.comp (ContinuousLinearMap.precomp 𝕜 (ContinuousLinearMap.proj i)) := by
      intro i
      exact hY i _
    choose y hy_eq using hy
    refine ⟨y, ContinuousLinearMap.ext fun ψ ↦ ?_⟩
    have hψ_decomp :
        ψ = ∑ i : ι, (ψ.comp (piSingleCLM Y i)).comp (ContinuousLinearMap.proj i) := by
      ext x
      calc
        ψ x = ψ (∑ i : ι, piSingleCLM (𝕜 := 𝕜) Y i (x i)) := by rw [pi_sum_piSingleCLM]
        _ = ∑ i : ι, ψ (piSingleCLM Y i (x i)) := map_sum ψ _ _
        _ = (∑ i : ι, (ψ.comp (piSingleCLM Y i)).comp (ContinuousLinearMap.proj i)) x := by
          simp
    calc
      NormedSpace.inclusionInDoubleDual 𝕜 (∀ i : ι, Y i) y ψ = ψ y := rfl
      _ = ∑ i : ι, ψ (piSingleCLM Y i (y i)) := by
        calc
          ψ y = ψ (∑ i : ι, piSingleCLM (𝕜 := 𝕜) Y i (y i)) := by rw [pi_sum_piSingleCLM]
          _ = ∑ i : ι, ψ (piSingleCLM Y i (y i)) := map_sum ψ _ _
      _ = ∑ i : ι,
            Φ ((ψ.comp (piSingleCLM Y i)).comp (ContinuousLinearMap.proj i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := congrArg
          (fun ξ : StrongDual 𝕜 (StrongDual 𝕜 (Y i)) ↦ ξ (ψ.comp (piSingleCLM Y i)))
          (hy_eq i)
        simpa [NormedSpace.dual_def] using this
      _ = Φ (∑ i : ι, (ψ.comp (piSingleCLM Y i)).comp (ContinuousLinearMap.proj i)) :=
        (map_sum Φ _ _).symm
      _ = Φ ψ := by rw [← hψ_decomp]

/-- **Reflexivity equivalence for `PiLp p Y`**: a finite `ℓ^p`-product (`1 ≤ p ≤ ∞`) is reflexive
if and only if every coordinate space `Y i` is reflexive. -/
theorem surjective_inclusionInDoubleDual_iff {𝕜 ι : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕜] {Y : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (PiLp p Y)) ↔
      ∀ i : ι, Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Y i)) := by
  rw [ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff
    (PiLp.continuousLinearEquiv p 𝕜 Y)]
  exact surjective_inclusionInDoubleDual_pi_iff

/-- **Reflexivity of finite `ℓ^p`-products**: if every coordinate space `Y i` is reflexive, then
so is `PiLp p Y` (`1 ≤ p ≤ ∞`). -/
theorem surjective_inclusionInDoubleDual {𝕜 ι : Type*} [Fintype ι]
    [NontriviallyNormedField 𝕜] {Y : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hY : ∀ i : ι, Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (Y i))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (PiLp p Y)) :=
  surjective_inclusionInDoubleDual_iff.mpr hY

private lemma strictConvexSpace_rclike (𝕜 : Type*) [RCLike 𝕜] :
    StrictConvexSpace ℝ 𝕜 := by
  refine StrictConvexSpace.of_norm_add_ne_two fun {x y} hx hy hne hxy ↦ hne ?_
  have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    simp only [RCLike.norm_sq_eq_def, map_add, map_sub]
    ring
  rw [hx, hy, hxy] at hpara
  have hsub_sq : ‖x - y‖ ^ 2 = 0 := by linarith
  have hsub : ‖x - y‖ = 0 := sq_eq_zero_iff.mp hsub_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub)

/-- **Smoothness of finite `ℓ^p` norms (`1 < p < ∞`)**: for `𝕜 ∈ {ℝ, ℂ}` and `1 < p < ∞`, the
finite `ℓ^p`-product `PiLp p (fun _ : ι ↦ 𝕜)` has a smooth norm. -/
theorem isSmoothNorm_of_one_lt {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    NormedSpace.IsSmoothNorm (PiLp p (fun _ : ι ↦ 𝕜)) := by
  let q : ℝ≥0∞ := p.conjExponent
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp hp_top.lt_top
  have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp.ne'
  let _ : StrictConvexSpace ℝ 𝕜 := strictConvexSpace_rclike 𝕜
  have hstrict_q : StrictConvexSpace ℝ (PiLp q (fun _ : ι ↦ 𝕜)) :=
    PiLp.strictConvexSpace hq hq_top
  let eScalar : StrongDual 𝕜 𝕜 ≃ₗᵢ[𝕜] 𝕜 :=
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm
  let eCoord :
      PiLp q (fun _ : ι ↦ StrongDual 𝕜 𝕜) ≃ₗᵢ[𝕜] PiLp q (fun _ : ι ↦ 𝕜) :=
    LinearIsometryEquiv.piLpCongrRight q (fun _ ↦ eScalar)
  let eDual :
      StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) ≃ₗᵢ[𝕜] PiLp q (fun _ : ι ↦ 𝕜) :=
    (dualLinearIsometryEquiv 𝕜 (fun _ : ι ↦ 𝕜) p q).symm.trans eCoord
  let eDualℝ :
      StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) ≃ₗᵢ[ℝ] PiLp q (fun _ : ι ↦ 𝕜) :=
    { eDual.toLinearEquiv.restrictScalars ℝ with norm_map' := eDual.norm_map }
  let _ : StrictConvexSpace ℝ (StrongDual 𝕜 (PiLp p (fun _ : ι ↦ 𝕜))) :=
    eDualℝ.strictConvexSpace_iff.mpr hstrict_q
  exact NormedSpace.isSmoothNorm_of_strictConvexSpace_strongDual 𝕜

end ReflexiveSmoothness

/-! ### Concrete two-dimensional witnesses and endpoint sharpness -/

section Witnesses

/-- Active witness on `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`: the `(3, 4)` functional and vector satisfy
`‖φ‖ = 5`, `‖y‖ = 5`, `dualPairing φ y = 25 = ‖φ‖ * ‖y‖`,
`‖dualLinearIsometryEquiv ℝ (fun _ : Fin 2 ↦ ℝ) 2 2 φ‖ = 5`, and coordinate alignment
`‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ (2 - 1)`. -/
theorem dualLinearIsometryEquiv_fin_two_witness :
    ∃ (φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ))
      (y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ‖φ‖ = 5 ∧ ‖y‖ = 5 ∧
      dualPairing φ y = ‖φ‖ * ‖y‖ ∧
      ‖dualLinearIsometryEquiv ℝ (fun _ : Fin 2 ↦ ℝ) 2 2 φ‖ = 5 ∧
      (∀ i : Fin 2, ‖φ i‖ = ‖φ‖ * (‖y i‖ / ‖y‖) ^ ((2 : ℝ≥0∞).toReal - 1)) := by
  let idR : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  let φ : PiLp 2 (fun _ : Fin 2 ↦ StrongDual ℝ ℝ) :=
    WithLp.toLp 2 ![(3 : ℝ) • idR, (4 : ℝ) • idR]
  let y : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(3 : ℝ), (4 : ℝ)]
  have hφ : ‖φ‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖φ 0‖ = 3 := by simp [φ, idR, norm_smul]
    have h1 : ‖φ 1‖ = 4 := by simp [φ, idR, norm_smul]
    rw [h0, h1, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy : ‖y‖ = 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖y 0‖ = 3 := by simp [y]
    have h1 : ‖y 1‖ = 4 := by simp [y]
    rw [h0, h1, show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; norm_num)
  have hpair : dualPairing φ y = ‖φ‖ * ‖y‖ := by
    rw [dualPairing_apply, Fin.sum_univ_two, hφ, hy]
    simp [φ, y, idR]
    norm_num
  refine ⟨φ, y, hφ, hy, hpair, ?_, ?_⟩
  · rw [norm_dualLinearIsometryEquiv, hφ]
  · exact norm_apply_eq_of_dualPairing_eq (by norm_num) (by norm_num) hy_ne hpair

/-- Active witness separating `ℓ^2_2` and `ℓ^∞_2` unit-ball extreme points: the non-axis point
`(3 / 5, 4 / 5)` is extreme in the closed unit ball of `PiLp 2 (fun _ : Fin 2 ↦ ℝ)`, whereas
`(1, 1 / 2)` has norm `1` in `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` yet fails to be an extreme point. -/
theorem extremePoints_closedBall_fin_two_witness :
    WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)] ∈
        (Metric.closedBall (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ ∧
      (‖WithLp.toLp ∞ ![(1 : ℝ), (1 / 2 : ℝ)]‖ = 1 ∧
        WithLp.toLp ∞ ![(1 : ℝ), (1 / 2 : ℝ)] ∉
          (Metric.closedBall (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ) := by
  let x₂ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![(3 / 5 : ℝ), (4 / 5 : ℝ)]
  have hx₂_norm : ‖x₂‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖x₂ 0‖ = 3 / 5 := by simp [x₂]
    have h1 : ‖x₂ 1‖ = 4 / 5 := by simp [x₂]
    rw [h0, h1, show (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]
  have hx₂_ext : x₂ ∈ (Metric.closedBall (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    rw [mem_extremePoints_closedBall_iff_of_one_lt (by norm_num) (by norm_num)]
    refine ⟨hx₂_norm, fun i hi ↦ ?_⟩
    have hunit : |‖x₂ i‖⁻¹ • x₂ i| = 1 := by
      simpa [Real.norm_eq_abs] using show ‖‖x₂ i‖⁻¹ • x₂ i‖ = 1 by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)]
    rw [mem_extremePoints]
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hunit.le,
      ?_⟩
    rintro u₁ hu₁ u₂ hu₂ ⟨a, b, ha, hb, hab, hseg⟩
    have hu₁' : |u₁| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
    have hu₂' : |u₂| ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₂
    rw [abs_le] at hu₁' hu₂'
    simp only [smul_eq_mul] at hunit hseg ⊢
    rcases eq_or_eq_neg_of_abs_eq hunit with hval | hval
    · rw [hval] at hseg
      exact ⟨(by nlinarith : u₁ = 1).trans hval.symm, (by nlinarith : u₂ = 1).trans hval.symm⟩
    · rw [hval] at hseg
      exact ⟨(by nlinarith : u₁ = -1).trans hval.symm, (by nlinarith : u₂ = -1).trans hval.symm⟩
  let xInf : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![(1 : ℝ), (1 / 2 : ℝ)]
  have hxInf_norm : ‖xInf‖ = 1 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · simp [xInf]
      · simp [xInf]; norm_num
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [xInf])
  have hxInf_not :
      xInf ∉ (Metric.closedBall (0 : PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) 1).extremePoints ℝ := by
    rw [mem_extremePoints_closedBall_infty_iff]
    intro hall
    have h1 := hall 1
    have hmem0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by simp
    have hmem1 : (1 : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := by simp
    have hseg : xInf 1 ∈ openSegment ℝ (0 : ℝ) 1 := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      simp [xInf]
    have heq := ((mem_extremePoints.mp h1).2 0 hmem0 1 hmem1 hseg).1
    simp [xInf] at heq
  exact ⟨hx₂_ext, hxInf_norm, hxInf_not⟩

/-- Sharpness at `p = 1`: `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` does not have a smooth norm. -/
theorem not_isSmoothNorm_piLp_one_fin_two :
    ¬ NormedSpace.IsSmoothNorm (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) := by
  rw [NormedSpace.isSmoothNorm_iff_isBirkhoffOrthogonal_add_right ℝ]
  intro hadd
  let x : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), (0 : ℝ)]
  let y : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(0 : ℝ), (1 : ℝ)]
  let z : PiLp 1 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 1 ![(1 : ℝ), (-1 : ℝ)]
  have hx_norm : ‖x‖ = 1 := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [x]
  have hy : NormedSpace.IsBirkhoffOrthogonal ℝ x y := by
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rw [hx_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num [abs_nonneg c]
  have hz : NormedSpace.IsBirkhoffOrthogonal ℝ x z := by
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    rw [hx_norm, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, x, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have htri : (1 : ℝ) ≤ |1 + c * 1| + |0 + c * (-1)| := by
      have h1 := abs_sub (1 + c) c
      simpa using h1
    simpa using htri
  have hsum : y + z = x := by
    ext i
    fin_cases i <;> simp [x, y, z]
  have hxx : NormedSpace.IsBirkhoffOrthogonal ℝ x x := hsum ▸ hadd x y z hy hz
  rw [NormedSpace.isBirkhoffOrthogonal_self_iff, hx_norm] at hxx
  exact one_ne_zero hxx

/-- Sharpness at `p = ∞`: `PiLp ∞ (fun _ : Fin 2 ↦ ℝ)` does not have a smooth norm. -/
theorem not_isSmoothNorm_piLp_infty_fin_two :
    ¬ NormedSpace.IsSmoothNorm (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := by
  rw [(PiLp.equivₗᵢ (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)).isSmoothNorm_iff]
  exact NormedSpace.not_isSmoothNorm_pi_fin_two

end Witnesses

end PiLp
