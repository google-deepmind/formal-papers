module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Continuous Dual and Reflexivity of `ℓ^p` Direct Sums

Let `E : ι → Type*` be a family of normed spaces over `𝕜` (`[RCLike 𝕜]`). For Hölder conjugate
exponents `p, q ∈ [1, ∞]` with `q < ∞`, the continuous dual of the `ℓ^q`-direct sum `lp E q`
is isometrically isomorphic to the `ℓ^p`-direct sum `lp (fun i ↦ StrongDual 𝕜 (E i)) p` via
the natural series pairing `(a, x) ↦ ∑' i, a i (x i)`. The inverse sends a functional `f` to
its coordinate components `fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)`.

Consequently, for `1 < p < ∞`, the `ℓ^p`-direct sum `lp E p` is reflexive whenever every
summand `E i` is reflexive (`lp.surjective_inclusionInDoubleDual_of_forall`), and in fact
reflexivity of `lp E p` is equivalent to reflexivity of all summands `E i`
(`lp.surjective_inclusionInDoubleDual_directSum_iff`). Moreover, weak convergence in `lp E p`
implies weak convergence in each coordinate space `E i` (`lp.tendsto_eval_toWeakSpace`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `ContinuousLinearMap.norm_comp_lpSingle_le`: each coordinate restriction
  `f.comp (lp.singleContinuousLinearMap 𝕜 E q i)` has norm at most `‖f‖`.
* `ContinuousLinearMap.hasSum_comp_lpSingle`: for `q < ∞`, every functional `f` on `lp E q`
  is represented by its coordinate series
  `∑' i, f.comp (lp.singleContinuousLinearMap 𝕜 E q i) (x i)`.
* `ContinuousLinearMap.sum_norm_comp_lpSingle_rpow_le`: for `1 < p, q < ∞`, finite `p`-th
  power sums of coordinate restriction norms are bounded by `‖f‖ ^ p.toReal`.
* `lp.directSumDualEquiv`: the isometric equivalence
  `lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q)` for `q < ∞`.
* `lp.directSumDualEquiv_apply`, `lp.directSumDualEquiv_apply_single`,
  `lp.directSumDualEquiv_symm_apply`: evaluation and coordinate-restriction API for
  `lp.directSumDualEquiv`.
* `ContinuousLinearMap.norm_rpow_eq_tsum_norm_comp_lpSingle_rpow`,
  `ContinuousLinearMap.norm_eq_ciSup_norm_comp_lpSingle`: exact dual norm formulas on `lp E q`
  for `1 < q < ∞` and `q = 1`.
* `lp.surjective_inclusionInDoubleDual_of_forall`,
  `lp.surjective_inclusionInDoubleDual_eval`,
  `lp.surjective_inclusionInDoubleDual_directSum_iff`: reflexivity of `lp E p` for `1 < p < ∞`
  in terms of reflexivity of the fibers `E i`.
* `lp.tendsto_eval_toWeakSpace`: coordinate projections preserve weak convergence.
* `lp.realFinTwo_l2_surjective_inclusionInDoubleDual`,
  `lp.natReal_l2_directSumDualEquiv_witness`,
  `lp.not_surjective_inclusionInDoubleDual_of_ellOne_fiber`: concrete positive witnesses and
  a negative witness showing reflexivity fails if a single fiber is `ℓ¹`.

## References

* Tim Dalby, *$X^*$ with weak* uniform Kadec-Klee property has Property($K^*$)*,
  arXiv:2005.08493 (2020) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace ContinuousLinearMap

section Basic

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq ι]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The restriction of a continuous linear functional `f` on `lp E q` to the `i`-th summand
`E i` has operator norm at most `‖f‖`. -/
theorem norm_comp_lpSingle_le (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ≤ ‖f‖ := by
  refine opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
  simpa [lp.norm_single (zero_lt_one.trans_le Fact.out)] using f.le_opNorm (lp.single q i x)

/-- For `q < ∞`, every continuous linear functional `f` on `lp E q` is represented by the
unconditionally convergent series of its coordinate restrictions evaluated at `x i`. -/
theorem hasSum_comp_lpSingle (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) (x : lp E q) :
    HasSum (fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i) (x i)) (f x) := by
  convert (lp.hasSum_single hq x).map f f.continuous using 1
  ext i
  rfl

end Basic

section HolderBound

variable {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq ι]
  {p q : ℝ≥0∞} [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the coordinate restrictions of a continuous
linear functional `f` on `lp E q` satisfy `∑ i ∈ s, ‖f ∘ singleᵢ‖ ^ p ≤ ‖f‖ ^ p` on every
finite subset `s` of `ι`. -/
theorem sum_norm_comp_lpSingle_rpow_le (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (s : Finset ι) :
    ∑ i ∈ s, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have h := ENNReal.HolderConjugate.toReal_of_ne_top hp hq
  have hp₀ : 0 < p.toReal := h.pos
  have hp₁ : 1 < p.toReal := h.lt
  have hq₀ : 0 < q.toReal := h.symm.pos
  have hq₁ : 1 < q.toReal := h.symm.lt
  let fᵢ : (i : ι) → StrongDual 𝕜 (E i) := fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)
  let S : ℝ := ∑ i ∈ s, ‖fᵢ i‖ ^ p.toReal
  have hc_bound : ∀ c : ℝ, 0 < c → c < 1 → c ^ p.toReal * S ≤ ‖f‖ ^ p.toReal := by
    intro c hc0 hc1
    have hpick : ∀ i : ι, ∃ (u : E i) (t : ℝ),
        ‖u‖ ≤ 1 ∧ 0 ≤ t ∧ c * ‖fᵢ i‖ ≤ t ∧ fᵢ i u = (t : 𝕜) := by
      intro i
      by_cases hfi : fᵢ i = 0
      · refine ⟨0, 0, by norm_num, le_rfl, ?_, by simp [hfi]⟩
        simp [hfi]
      · have hpos : 0 < ‖fᵢ i‖ := norm_pos_iff.2 hfi
        have hr0 : 0 ≤ c * ‖fᵢ i‖ := mul_nonneg hc0.le hpos.le
        have hr1 : c * ‖fᵢ i‖ < ‖fᵢ i‖ := mul_lt_of_lt_one_left hpos hc1
        obtain ⟨z, hz⟩ := exists_mul_lt_of_lt_opNorm (fᵢ i) hr0 hr1
        have hz_ne : z ≠ 0 := by
          rintro rfl
          simp only [norm_zero, mul_zero, map_zero] at hz
          exact lt_irrefl 0 hz
        have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
        obtain ⟨a, ha, haz⟩ := RCLike.exists_norm_eq_mul_self (fᵢ i z)
        refine ⟨((‖z‖⁻¹ : ℝ) : 𝕜) • a • z, ‖fᵢ i z‖ / ‖z‖, ?_, ?_, ?_, ?_⟩
        · rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hzn), ha, one_mul,
            inv_mul_cancel₀ hzn.ne']
        · positivity
        · exact (le_div_iff₀ hzn).2 hz.le
        · rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← haz, ← RCLike.ofReal_mul,
            inv_mul_eq_div]
    choose u t hu ht0 hct hfu using hpick
    let x : ∀ i, E i := fun i ↦ ((t i ^ (p.toReal - 1) : ℝ) : 𝕜) • u i
    let v : lp E q := ∑ i ∈ s, lp.single q i (x i)
    let T : ℝ := ∑ i ∈ s, t i ^ p.toReal
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ht0 i) _
    have htpow (i : ι) : t i ^ (p.toReal - 1) * t i = t i ^ p.toReal := by
      calc t i ^ (p.toReal - 1) * t i
          = t i ^ (p.toReal - 1) * t i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = t i ^ ((p.toReal - 1) + 1) := (Real.rpow_add' (ht0 i) (by linarith)).symm
        _ = t i ^ p.toReal := by ring_nf
    have hfx (i : ι) : f (lp.single q i (x i)) = ((t i ^ p.toReal : ℝ) : 𝕜) := by
      change fᵢ i (x i) = ((t i ^ p.toReal : ℝ) : 𝕜)
      dsimp only [x]
      rw [map_smul, smul_eq_mul, hfu i, ← RCLike.ofReal_mul, htpow i]
    have hfv : f v = (T : 𝕜) := by
      simp [v, T, map_sum, hfx]
    have hxnorm (i : ι) : ‖x i‖ ^ q.toReal ≤ t i ^ p.toReal := by
      have hxle : ‖x i‖ ≤ t i ^ (p.toReal - 1) := by
        dsimp only [x]
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (ht0 i) _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (ht0 i) _) (hu i)
      calc ‖x i‖ ^ q.toReal
          ≤ (t i ^ (p.toReal - 1)) ^ q.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) hxle hq₀.le
        _ = t i ^ ((p.toReal - 1) * q.toReal) := (Real.rpow_mul (ht0 i) _ _).symm
        _ = t i ^ p.toReal := by rw [h.sub_one_mul_conj]
    have hv_pow : ‖v‖ ^ q.toReal ≤ T := by
      rw [lp.norm_sum_single (zero_lt_one.trans hq₁)]
      exact Finset.sum_le_sum fun i _ ↦ hxnorm i
    have hv_le : ‖v‖ ≤ T ^ q.toReal⁻¹ := by
      have h1 : (‖v‖ ^ q.toReal) ^ q.toReal⁻¹ = ‖v‖ := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq₀.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hv_pow (inv_nonneg.2 hq₀.le)
    have hT_le_fv : T ≤ ‖f‖ * ‖v‖ := by
      calc T = ‖(T : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg hT0]
        _ = ‖f v‖ := by rw [hfv]
        _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm v
    have hT_le : T ≤ ‖f‖ ^ p.toReal := by
      rcases hT0.eq_or_lt with hT_eq | hT_pos
      · rw [← hT_eq]
        positivity
      · have hprod : T ^ p.toReal⁻¹ * T ^ q.toReal⁻¹ ≤ ‖f‖ * T ^ q.toReal⁻¹ := by
          calc T ^ p.toReal⁻¹ * T ^ q.toReal⁻¹
              = T ^ (p.toReal⁻¹ + q.toReal⁻¹) := (Real.rpow_add hT_pos _ _).symm
            _ = T := by rw [h.inv_add_inv_eq_one, Real.rpow_one]
            _ ≤ ‖f‖ * ‖v‖ := hT_le_fv
            _ ≤ ‖f‖ * T ^ q.toReal⁻¹ := by gcongr
        have hroot : T ^ p.toReal⁻¹ ≤ ‖f‖ :=
          le_of_mul_le_mul_right hprod (Real.rpow_pos_of_pos hT_pos _)
        calc T = (T ^ p.toReal⁻¹) ^ p.toReal := by
              rw [← Real.rpow_mul hT_pos.le, inv_mul_cancel₀ hp₀.ne', Real.rpow_one]
          _ ≤ ‖f‖ ^ p.toReal := Real.rpow_le_rpow (by positivity) hroot hp₀.le
    calc c ^ p.toReal * S
        = ∑ i ∈ s, c ^ p.toReal * ‖fᵢ i‖ ^ p.toReal := by simp [S, Finset.mul_sum]
      _ ≤ ∑ i ∈ s, t i ^ p.toReal := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Real.mul_rpow hc0.le (norm_nonneg _)]
          exact Real.rpow_le_rpow (by positivity) (hct i) hp₀.le
      _ = T := rfl
      _ ≤ ‖f‖ ^ p.toReal := hT_le
  have htend : Tendsto (fun c : ℝ ↦ c ^ p.toReal * S) (𝓝[<] 1) (𝓝 S) := by
    have hcont : ContinuousAt (fun c : ℝ ↦ c ^ p.toReal * S) 1 :=
      (continuousAt_id.rpow_const (Or.inl one_ne_zero)).mul_const S
    simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with
    c hc0 hc1
  exact hc_bound c hc0 hc1

end HolderBound

end ContinuousLinearMap

namespace lp

variable {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

section Coordinates

variable [DecidableEq ι]

/-- The coordinate restrictions of a functional on `lp E q`, `q < ∞`, form an `ℓᵖ`-family. -/
private theorem memℓp_comp_lpSingle (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) :
    Memℓp (fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖f‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact f.norm_comp_lpSingle_le i
  · exact memℓp_gen' (f.sum_norm_comp_lpSingle_rpow_le hp hq)

/-- An `ℓᵖ`-family consisting of the coordinate restrictions of a functional `f` on `lp E q`,
`q < ∞`, has `ℓᵖ` norm at most `‖f‖`. -/
private theorem norm_le_of_forall_eq_comp_lpSingle (hq : q ≠ ∞)
    (f : StrongDual 𝕜 (lp E q)) (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p)
    (ha : ∀ i, a i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i)) : ‖a‖ ≤ ‖f‖ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact norm_le_of_forall_le (norm_nonneg f) fun i ↦ ha i ▸ f.norm_comp_lpSingle_le i
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp
    refine norm_le_of_forall_sum_le hp₀ (norm_nonneg f) fun s ↦ ?_
    simpa only [ha] using f.sum_norm_comp_lpSingle_rpow_le hp hq s

end Coordinates

variable (𝕜 E p q)

/-- The isometric duality equivalence between `lp (fun i ↦ StrongDual 𝕜 (E i)) p` and the
continuous dual `StrongDual 𝕜 (lp E q)` for Hölder conjugate exponents `p` and `q` with `q < ∞`.
It sends `a` to the functional `x ↦ ∑' i, a i (x i)`. -/
def directSumDualEquiv (hq : q ≠ ∞) :
    lp (fun i ↦ StrongDual 𝕜 (E i)) p ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp E q) := by
  classical
  let B : (i : ι) → StrongDual 𝕜 (E i) →L[𝕜] E i →L[𝕜] 𝕜 :=
    fun i ↦ ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 (E i))
  have hB : ∀ i, ‖B i‖ ≤ ((1 : NNReal) : ℝ) := fun _ ↦ by
    simpa only [NNReal.coe_one] using ContinuousLinearMap.norm_id_le
  let P : lp (fun i ↦ StrongDual 𝕜 (E i)) p →L[𝕜] StrongDual 𝕜 (lp E q) :=
    dualPairing (𝕜 := 𝕜) p q B hB
  have hP (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) :
      (P a).comp (lp.singleContinuousLinearMap 𝕜 E q i) = a i := by
    ext z
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      P, dualPairing_apply, B, ContinuousLinearMap.id_apply]
    refine (tsum_eq_single i fun j hj ↦ ?_).trans (by simp [Pi.single_eq_same])
    simp [Pi.single_eq_of_ne hj]
  have hnorm (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) : ‖P a‖ = ‖a‖ := by
    refine le_antisymm ((P.le_opNorm a).trans ?_)
      (norm_le_of_forall_eq_comp_lpSingle hq (P a) a fun i ↦ (hP a i).symm)
    simpa only [NNReal.coe_one, one_mul] using
      mul_le_mul_of_nonneg_right (norm_dualPairing (p := p) (q := q) B hB) (norm_nonneg a)
  refine LinearIsometryEquiv.ofSurjective { P.toLinearMap with norm_map' := hnorm } fun f ↦ ?_
  refine ⟨⟨fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i),
    memℓp_comp_lpSingle hq f⟩, ContinuousLinearMap.ext fun x ↦ ?_⟩
  simp only [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, P, dualPairing_apply,
    B, ContinuousLinearMap.id_apply]
  exact (f.hasSum_comp_lpSingle hq x).tsum_eq

variable {𝕜 E p q}

/-- The forward duality map `lp.directSumDualEquiv` acts by the coordinate series pairing
`a x ↦ ∑' i, a i (x i)`. -/
theorem directSumDualEquiv_apply (hq : q ≠ ∞) (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p)
    (x : lp E q) : directSumDualEquiv 𝕜 E p q hq a x = ∑' i, a i (x i) := by
  rfl

section SingleAPI

variable [DecidableEq ι]

/-- On a single-coordinate vector, `lp.directSumDualEquiv` evaluates the corresponding functional
component. -/
@[simp]
theorem directSumDualEquiv_apply_single (hq : q ≠ ∞)
    (a : lp (fun i ↦ StrongDual 𝕜 (E i)) p) (i : ι) (z : E i) :
    directSumDualEquiv 𝕜 E p q hq a (lp.single q i z) = a i z := by
  rw [directSumDualEquiv_apply]
  refine (tsum_eq_single i fun j hj ↦ ?_).trans (by simp [Pi.single_eq_same])
  simp [Pi.single_eq_of_ne hj]

/-- The inverse of `lp.directSumDualEquiv` sends a functional `f` to its family of coordinate
restrictions `fun i ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E q i)`. -/
@[simp]
theorem directSumDualEquiv_symm_apply (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) (i : ι) :
    (directSumDualEquiv 𝕜 E p q hq).symm f i = f.comp (lp.singleContinuousLinearMap 𝕜 E q i) := by
  ext z
  have h := DFunLike.congr_fun
    ((directSumDualEquiv 𝕜 E p q hq).apply_symm_apply f) (lp.single q i z)
  simpa only [directSumDualEquiv_apply_single, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply] using h

end SingleAPI

end lp

namespace ContinuousLinearMap

section NormFormulas

variable {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [DecidableEq ι]

/-- For Hölder conjugate exponents `1 < p, q < ∞`, the `p`-th power of the norm of a continuous
linear functional `f` on `lp E q` equals
`∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal`. -/
theorem norm_rpow_eq_tsum_norm_comp_lpSingle_rpow {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞) (f : StrongDual 𝕜 (lp E q)) :
    ‖f‖ ^ p.toReal = ∑' i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E q i)‖ ^ p.toReal := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  rw [← (lp.directSumDualEquiv 𝕜 E p q hq).symm.norm_map f,
    lp.norm_rpow_eq_tsum (ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp)]
  simp only [lp.directSumDualEquiv_symm_apply]

/-- The norm of a continuous linear functional `f` on `lp E 1` equals the supremum of the norms of
its coordinate restrictions `‖f.comp (lp.singleContinuousLinearMap 𝕜 E 1 i)‖`. -/
theorem norm_eq_ciSup_norm_comp_lpSingle (f : StrongDual 𝕜 (lp E 1)) :
    ‖f‖ = ⨆ i, ‖f.comp (lp.singleContinuousLinearMap 𝕜 E 1 i)‖ := by
  rw [← (lp.directSumDualEquiv 𝕜 E ∞ 1 ENNReal.one_ne_top).symm.norm_map f, lp.norm_eq_ciSup]
  simp only [lp.directSumDualEquiv_symm_apply]

end NormFormulas

end ContinuousLinearMap

namespace lp

section Reflexivity

open Function NormedSpace

/-- For `1 < p < ∞`, an `ℓᵖ`-direct sum `lp E p` over `RCLike` scalars is reflexive whenever every
summand `E i` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_forall {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞)
    (hE : ∀ i, Surjective (inclusionInDoubleDual 𝕜 (E i))) :
    Surjective (inclusionInDoubleDual 𝕜 (lp E p)) := by
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have hq : p.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ p).2 hp₁).ne
  let D := directSumDualEquiv 𝕜 E p.conjExponent p hp
  let D' := directSumDualEquiv 𝕜 (fun i ↦ StrongDual 𝕜 (E i)) p p.conjExponent hq
  intro Φ
  set φ := Φ.comp D.toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ := D'.symm φ
  choose x hx using fun i ↦ hE i (Ψ i)
  have hx_mem : Memℓp x p := by
    refine (lp.memℓp Ψ).norm.mono fun i ↦ ?_
    rw [← (inclusionInDoubleDualLi 𝕜 (E := E i)).norm_map (x i)]
    change ‖inclusionInDoubleDual 𝕜 (E i) (x i)‖ ≤ ‖Ψ i‖
    rw [hx i]
  refine ⟨⟨x, hx_mem⟩, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨a, rfl⟩ := D.surjective f
  have h1 : inclusionInDoubleDual 𝕜 (lp E p) ⟨x, hx_mem⟩ (D a) = ∑' i, a i (x i) := by
    rw [dual_def]
    exact directSumDualEquiv_apply hp a ⟨x, hx_mem⟩
  have h2 : Φ (D a) = ∑' i, a i (x i) := by
    calc Φ (D a) = φ a := rfl
      _ = D' Ψ a := by simp [Ψ]
      _ = ∑' i, Ψ i (a i) := directSumDualEquiv_apply hq Ψ a
      _ = ∑' i, inclusionInDoubleDual 𝕜 (E i) (x i) (a i) := by simp [hx]
      _ = ∑' i, a i (x i) := by simp [dual_def]
  exact h1.trans h2.symm

/-- If an `ℓᵖ`-direct sum `lp E p` (`1 ≤ p ≤ ∞`) is reflexive, then every summand `E i` is
reflexive. -/
theorem surjective_inclusionInDoubleDual_eval {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hlp : Surjective (inclusionInDoubleDual 𝕜 (lp E p))) (i : ι) :
    Surjective (inclusionInDoubleDual 𝕜 (E i)) := by
  classical
  intro Ψ
  let incl : StrongDual 𝕜 (lp E p) →L[𝕜] StrongDual 𝕜 (E i) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ f.comp (lp.singleContinuousLinearMap 𝕜 E p i)
        map_add' := fun f g ↦ ContinuousLinearMap.add_comp _ _ _
        map_smul' := fun c f ↦ ContinuousLinearMap.smul_comp _ _ _ }
      1 fun f ↦ by simpa using f.norm_comp_lpSingle_le i
  obtain ⟨x, hx⟩ := hlp (Ψ.comp incl)
  refine ⟨x i, ContinuousLinearMap.ext fun g ↦ ?_⟩
  let f : StrongDual 𝕜 (lp E p) := g.comp (lp.evalCLM 𝕜 E p i)
  have hfg : incl f = g := by
    ext z
    simp [incl, f, lp.evalCLM_apply]
  calc inclusionInDoubleDual 𝕜 (E i) (x i) g = g (x i) := rfl
    _ = f x := rfl
    _ = inclusionInDoubleDual 𝕜 (lp E p) x f := rfl
    _ = (Ψ.comp incl) f := by rw [hx]
    _ = Ψ g := by simp [hfg]

/-- For `1 < p < ∞`, an `ℓᵖ`-direct sum `lp E p` over `RCLike` scalars is reflexive if and only
if every summand `E i` is reflexive. -/
theorem surjective_inclusionInDoubleDual_directSum_iff {𝕜 ι : Type*} [RCLike 𝕜] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp₁ : 1 < p) (hp : p ≠ ∞) :
    Surjective (inclusionInDoubleDual 𝕜 (lp E p)) ↔
      ∀ i, Surjective (inclusionInDoubleDual 𝕜 (E i)) :=
  ⟨surjective_inclusionInDoubleDual_eval, surjective_inclusionInDoubleDual_of_forall hp₁ hp⟩

end Reflexivity

section WeakConvergence

variable {𝕜 ι α : Type*} [NormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : Filter α} {u : α → lp E p} {x : lp E p}

/-- Weak convergence in an `ℓᵖ`-direct sum `lp E p` implies weak convergence in every coordinate
summand `E i`. -/
theorem tendsto_eval_toWeakSpace (i : ι)
    (h : Tendsto (fun n ↦ toWeakSpace 𝕜 (lp E p) (u n)) l (𝓝 (toWeakSpace 𝕜 (lp E p) x))) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 (E i) (u n i)) l (𝓝 (toWeakSpace 𝕜 (E i) (x i))) := by
  refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun f ↦ ?_
  exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 h (f.comp (lp.evalCLM 𝕜 E p i))

end WeakConvergence

section Witnesses

open Function NormedSpace

/-- Positive reflexivity witness: the two-dimensional real Hilbert space `lp (fun _ : Fin 2 ↦ ℝ) 2`
is reflexive via `lp.surjective_inclusionInDoubleDual_of_forall`. -/
theorem realFinTwo_l2_surjective_inclusionInDoubleDual :
    Surjective (inclusionInDoubleDual ℝ (lp (fun _ : Fin 2 ↦ ℝ) 2)) :=
  surjective_inclusionInDoubleDual_of_forall (by norm_num) (by norm_num) fun _ ↦
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional

/-- Positive duality witness: on `lp (fun _ : ℕ ↦ ℝ) 2`, `lp.directSumDualEquiv` pairs the
unit coordinate functional `lp.single 2 0 (ContinuousLinearMap.id ℝ ℝ)` isometrically with unit
norm against `lp.single 2 0 1`. -/
theorem natReal_l2_directSumDualEquiv_witness :
    let E : ℕ → Type := fun _ ↦ ℝ
    let D := directSumDualEquiv ℝ E 2 2 (by norm_num)
    let a : lp (fun _ : ℕ ↦ StrongDual ℝ ℝ) 2 :=
      lp.single 2 0 (ContinuousLinearMap.id ℝ ℝ)
    let x : lp E 2 := lp.single 2 0 (1 : ℝ)
    D a x = 1 ∧ ‖D a‖ = 1 := by
  intro E D a x
  constructor
  · simp [D, a, x]
    rfl
  · rw [D.norm_map a]
    simp [a, lp.norm_single]

/-- If any summand `E i` fails to be reflexive, then the `ℓᵖ`-direct sum `lp E p` (`1 ≤ p ≤ ∞`)
fails to be reflexive. -/
theorem not_surjective_inclusionInDoubleDual_of_exists_not_surjective
    {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : ∃ i, ¬ Surjective (inclusionInDoubleDual 𝕜 (E i))) :
    ¬ Surjective (inclusionInDoubleDual 𝕜 (lp E p)) :=
  fun hlp ↦ let ⟨i, hi⟩ := h; hi (surjective_inclusionInDoubleDual_eval hlp i)

/-- Negative reflexivity witness: if the summands of `lp E p` (`1 ≤ p ≤ ∞`, including the
otherwise reflexive range `1 < p < ∞` such as `p = 2`) are the non-reflexive sequence space
`ℓ¹(ℕ, ℝ)`, then `lp E p` fails to be reflexive. -/
theorem not_surjective_inclusionInDoubleDual_of_ellOne_fiber {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let E : Fin 2 → Type := fun _ ↦ lp (fun _ : ℕ ↦ ℝ) 1
    ¬ Surjective (inclusionInDoubleDual ℝ (lp E p)) := by
  intro E hsurj
  exact lp.not_surjective_inclusionInDoubleDual_one (𝕜 := ℝ) (ι := ℕ)
    (surjective_inclusionInDoubleDual_eval hsurj 0)

end Witnesses

end lp
