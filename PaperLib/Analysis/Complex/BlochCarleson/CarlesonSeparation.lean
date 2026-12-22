module

public import PaperLib.Analysis.Complex.BlochCarleson.JonesInterpolation

import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

/-!
# Carleson's Interpolating Sequence Characterization and Hayman–Newman Separation

Carleson's three-way equivalence characterizing $H^\infty(\mathbb{D})$ interpolating sequences via
uniform Blaschke separation and weak separation plus the Carleson measure condition, together with
the Hayman–Newman exponential radial separation criterion and its harmonic radial sharpness
counterexample.

## Main declarations

* `Complex.IsUniformlySeparatedSeq.isCarlesonSeqWith`,
  `Complex.IsUniformlySeparatedSeq.isCarlesonSeq`,
  `Complex.IsUniformlySeparatedSeq.isHInftyInterpolatingSeq`,
  `Complex.IsHInftyInterpolatingSeq.isUniformlySeparatedSeq`: individual implications between
  $H^\infty(\mathbb{D})$ interpolation, uniform Blaschke separation, and the Carleson condition.
* `Complex.isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq`,
  `Complex.isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq`,
  `Complex.isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq`: Carleson's full
  characterization of $H^\infty(\mathbb{D})$ interpolating sequences.
* `Complex.strictMono_norm_of_one_sub_norm_succ_div_le`,
  `Complex.injective_of_one_sub_norm_succ_div_le`,
  `Complex.isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le`,
  `Complex.isHInftyInterpolatingSeq_of_one_sub_norm_succ_div_le`: sufficiency of exponential radial
  decay for strict norm monotonicity, injectivity, uniform Blaschke separation, and
  $H^\infty(\mathbb{D})$ interpolation.
* `Complex.exists_one_sub_succ_div_le_of_strictMono_of_isWeaklySeparatedSeq`,
  `Complex.exists_one_sub_succ_div_le_of_strictMono_of_isUniformlySeparatedSeq`,
  `Complex.isUniformlySeparatedSeq_ofReal_iff_exists_one_sub_succ_div_le`: necessity of
  exponential radial decay for strictly increasing radial sequences.
* `Complex.harmonicRadialSeq`, `Complex.harmonicRadialSeq_mem_Ico`,
  `Complex.strictMono_harmonicRadialSeq`, `Complex.tendsto_one_sub_harmonicRadialSeq_succ_div`,
  `Complex.not_isWeaklySeparatedSeq_harmonicRadialSeq`,
  `Complex.not_isUniformlySeparatedSeq_harmonicRadialSeq`,
  `Complex.not_isHInftyInterpolatingSeq_harmonicRadialSeq`: sub-exponential harmonic radial
  sharpness witness $r_k = 1 - \frac{1}{k + 2}$.

## References

* Nabin Kumar Sahu, Vishesh Kumar, *Dynamical Representation of Frames in Tensor Product of
  Hardy Spaces*, arXiv:2308.11330 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### 1. Carleson's Characterization of $H^\infty(\mathbb{D})$ Interpolating Sequences -/

section CarlesonCharacterization

private lemma multipliable_and_le_tprod_of_forall_finset_prod_ge {α : Type*} {f : α → ℝ} {δ : ℝ}
    (hf1 : ∀ a, f a ≤ 1) (hδ : 0 < δ)
    (hprod : ∀ s : Finset α, δ ≤ ∏ a ∈ s, f a) :
    Multipliable f ∧ δ ≤ ∏' a, f a := by
  have hf_ge : ∀ a : α, δ ≤ f a := fun a ↦ by simpa using hprod {a}
  have hf_pos : ∀ a : α, 0 < f a := fun a ↦ hδ.trans_le (hf_ge a)
  have hu : Summable (fun a : α ↦ -Real.log (f a)) := by
    refine summable_of_sum_le
      (fun a ↦ neg_nonneg.mpr (Real.log_nonpos (hf_pos a).le (hf1 a)))
      (c := -Real.log δ) fun s ↦ ?_
    have hexp : δ ≤ Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
      calc δ ≤ ∏ a ∈ s, f a := hprod s
        _ = ∏ a ∈ s, Real.exp (Real.log (f a)) :=
            Finset.prod_congr rfl fun a _ ↦ (Real.exp_log (hf_pos a)).symm
        _ = Real.exp (-∑ a ∈ s, -Real.log (f a)) := by
            rw [← Finset.sum_neg_distrib, ← Real.exp_sum]
            congr 1; exact Finset.sum_congr rfl fun a _ ↦ (neg_neg _).symm
    have hlog := Real.log_le_log hδ hexp
    rw [Real.log_exp] at hlog
    linarith
  have hhp : HasProd f (Real.exp (-∑' a : α, -Real.log (f a))) :=
    hu.hasSum.neg.rexp.congr fun s ↦ Finset.prod_congr rfl fun a _ ↦ by
      dsimp [Function.comp]; rw [neg_neg, Real.exp_log (hf_pos a)]
  exact ⟨hhp.multipliable, ge_of_tendsto hhp.multipliable.hasProd (Eventually.of_forall hprod)⟩

/-- Quantitative Carleson bound for a $\delta$-uniformly Blaschke separated sequence: if every
punctured pseudo-hyperbolic product of `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` is at least `δ > 0`,
then `z` satisfies `IsCarlesonSeqWith (2 * (8 + 232 * Real.log (1 / min δ 1))) z`. -/
theorem IsUniformlySeparatedSeq.isCarlesonSeqWith {z : ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hsep : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) ∧
        δ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) :
    IsCarlesonSeqWith (2 * (8 + 232 * Real.log (1 / min δ 1))) z := by
  let δ₀ : ℝ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ₀_le : δ₀ ≤ 1 := min_le_right _ _
  have hlog_nn : 0 ≤ Real.log (1 / δ₀) :=
    Real.log_nonneg (one_le_div hδ₀_pos |>.mpr hδ₀_le)
  refine isCarlesonSeqWith_iff_summable_tsum_le.mpr ⟨by positivity, hz, fun w hw ↦ ?_⟩
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let ζ : ℕ → ℂ := fun k ↦ (z k - w) / (1 - starRingEnd ℂ w * z k)
  have hζ_ball : ∀ k : ℕ, ζ k ∈ ball (0 : ℂ) 1 := fun k ↦
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hw_lt (hz k)
  have hζ_norm : ∀ k : ℕ, ‖ζ k‖ = TauCeti.pseudoHyperbolicExpr w (z k) := fun k ↦ by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hζ_sep : ∀ k : ℕ,
      (Multipliable fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (ζ j.val) (ζ k)) ∧
        δ₀ ≤ ∏' j : {j : ℕ // j ≠ k}, TauCeti.pseudoHyperbolicExpr (ζ j.val) (ζ k) := fun k ↦ by
    have heq : (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (ζ j.val) (ζ k)) =
        (fun j : {j : ℕ // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z k)) := by
      ext j
      exact TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one hw_lt (hz j.val)
          (hz k)
    rw [heq]
    exact ⟨(hsep k).1, (min_le_left _ _).trans (hsep k).2⟩
  have hζ_bl : IsBlaschkeSeq ζ :=
    (isUniformlySeparatedSeq_iff.mpr ⟨hζ_ball, δ₀, hδ₀_pos, hζ_sep⟩).isBlaschkeSeq
  have hsum_one_sub : Summable (fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k)) := by
    simpa only [hζ_norm] using (isBlaschkeSeq_iff.mp hζ_bl).2
  have htsum_le : (∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z k))) ≤
      8 + 232 * Real.log (1 / δ₀) := by
    simpa only [hζ_norm] using
      tsum_one_sub_norm_le_of_isUniformlySeparatedSeq hδ₀_pos hδ₀_le hζ_ball hζ_sep
  have hterm_nn : ∀ k : ℕ, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 := fun k ↦
    sub_nonneg.mpr <| sq_le_one_iff₀ (TauCeti.pseudoHyperbolicExpr_nonneg _ _) |>.mpr
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hz k)).le
  have hterm_le : ∀ k : ℕ, 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 ≤
      2 * (1 - TauCeti.pseudoHyperbolicExpr w (z k)) := fun k ↦ by
    have hlt := (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw (hz k)).le
    nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w (z k)]
  have hsum_sq : Summable (fun k : ℕ ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2) :=
    (hsum_one_sub.mul_left 2).of_nonneg_of_le hterm_nn hterm_le
  refine ⟨hsum_sq, ?_⟩
  calc (∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2))
      ≤ ∑' k : ℕ, 2 * (1 - TauCeti.pseudoHyperbolicExpr w (z k)) :=
        hsum_sq.tsum_le_tsum hterm_le (hsum_one_sub.mul_left 2)
    _ = 2 * ∑' k : ℕ, (1 - TauCeti.pseudoHyperbolicExpr w (z k)) := tsum_mul_left
    _ ≤ 2 * (8 + 232 * Real.log (1 / δ₀)) :=
        mul_le_mul_of_nonneg_left htsum_le zero_le_two

/-- Every uniformly Blaschke separated sequence in `Metric.ball (0 : ℂ) 1` is a Carleson
sequence. -/
theorem IsUniformlySeparatedSeq.isCarlesonSeq {z : ℕ → ℂ} (hz : IsUniformlySeparatedSeq z) :
    IsCarlesonSeq z := by
  obtain ⟨hzb, δ, hδ, hsep⟩ := isUniformlySeparatedSeq_iff.mp hz
  exact (IsUniformlySeparatedSeq.isCarlesonSeqWith hδ hzb hsep).isCarlesonSeq

/-- Every uniformly Blaschke separated sequence in `Metric.ball (0 : ℂ) 1` is an
$H^\infty(\mathbb{D})$-interpolating sequence. -/
theorem IsUniformlySeparatedSeq.isHInftyInterpolatingSeq {z : ℕ → ℂ}
    (hz : IsUniformlySeparatedSeq z) : IsHInftyInterpolatingSeq z :=
  isHInftyInterpolatingSeq_of_weaklySeparated_of_carleson hz.isWeaklySeparatedSeq hz.isCarlesonSeq

private lemma exists_holomorphic_quotient_moebiusFactor {f : ℂ → ℂ} {M : ℝ} {a : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M)
    (ha : a ∈ ball (0 : ℂ) 1) (hfa : f a = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ ≤ M) ∧
      (∀ w ∈ ball (0 : ℂ) 1, f w = ((w - a) / (1 - starRingEnd ℂ a * w)) * q w) := by
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hneg_lt : ‖-a‖ < 1 := by simpa using ha_lt
  let ψ : ℂ → ℂ := fun ξ ↦ (ξ - (-a)) / (1 - starRingEnd ℂ (-a) * ξ)
  let φ : ℂ → ℂ := fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w)
  let g : ℂ → ℂ := f ∘ ψ
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_lt
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := hf.comp hψ_diff hψ_maps
  have hg0 : g 0 = 0 := by simp [g, ψ, hfa]
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (closedBall (g 0) M) := fun ξ hξ ↦ by
    rw [hg0, mem_closedBall_zero_iff]
    exact hM (ψ ξ) (hψ_maps hξ)
  have hd_diff : DifferentiableOn ℂ (dslope g 0) (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg_diff
  refine ⟨dslope g 0 ∘ φ, hd_diff.comp hφ_diff hφ_maps, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · simpa only [Function.comp_apply, div_one] using
      Complex.norm_dslope_le_div_of_mapsTo_ball hg_diff hg_maps (hφ_maps hw)
  · have hslope := sub_smul_dslope g 0 (φ w)
    rw [sub_zero, smul_eq_mul, hg0, sub_zero] at hslope
    have hinv : ψ (φ w) = w :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt hw
    dsimp only [Function.comp_apply]
    rw [hslope]
    dsimp only [g, Function.comp_apply]
    rw [hinv]

private lemma norm_le_mul_finset_prod_pseudoHyperbolicExpr {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    {n : ℕ} (s : Finset {j : ℕ // j ≠ n}) {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hbound : ∀ w ∈ ball (0 : ℂ) 1, ‖f w‖ ≤ M)
    (hzero : ∀ j ∈ s, f (z j.val) = 0) :
    ‖f (z n)‖ ≤ M * ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z n) := by
  suffices hfac : ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ ≤ M) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        f w = (∏ j ∈ s, (w - z j.val) / (1 - starRingEnd ℂ (z j.val) * w)) * q w) by
    obtain ⟨q, -, hq_le, hq_eq⟩ := hfac
    rw [hq_eq (z n) (hz n), norm_mul, Complex.norm_prod]
    have hprod_eq : (∏ j ∈ s, ‖(z n - z j.val) / (1 - starRingEnd ℂ (z j.val) * z n)‖) =
        ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z n) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [← TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_comm]
    rw [hprod_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq_le (z n) (hz n))
      (Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, hbound, fun w _ ↦ by simp⟩
  | @insert j₀ s hj₀ ih =>
    obtain ⟨q₀, hq₀_diff, hq₀_le, hq₀_eq⟩ :=
      ih (fun j hj ↦ hzero j (Finset.mem_insert_of_mem hj))
    have hq₀_zero : q₀ (z j₀.val) = 0 := by
      have hf0 : f (z j₀.val) = 0 := hzero j₀ (Finset.mem_insert_self j₀ s)
      rw [hq₀_eq (z j₀.val) (hz j₀.val)] at hf0
      have hp_ne : (∏ j ∈ s, (z j₀.val - z j.val) / (1 -
          starRingEnd ℂ (z j.val) * z j₀.val)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ div_ne_zero ?_ ?_
        · exact sub_ne_zero.mpr fun heq ↦ hj₀ (Subtype.ext (hinj heq) ▸ hj)
        · exact TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (hz j₀.val) (hz j.val)
      exact (mul_eq_zero.mp hf0).resolve_left hp_ne
    obtain ⟨q₁, hq₁_diff, hq₁_le, hq₁_eq⟩ :=
      exists_holomorphic_quotient_moebiusFactor hq₀_diff hq₀_le (hz j₀.val) hq₀_zero
    refine ⟨q₁, hq₁_diff, hq₁_le, fun w hw ↦ ?_⟩
    rw [hq₀_eq w hw, hq₁_eq w hw, Finset.prod_insert hj₀]
    ring

/-- Every $H^\infty(\mathbb{D})$-interpolating sequence in `Metric.ball (0 : ℂ) 1` is uniformly
Blaschke separated (`IsUniformlySeparatedSeq`), proved via Banach's open mapping theorem on the
restriction operator $H^\infty_b(\mathbb{D}) \to \ell^\infty(\mathbb{N})$ and finite Blaschke
product division. -/
theorem IsHInftyInterpolatingSeq.isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : IsHInftyInterpolatingSeq z) : IsUniformlySeparatedSeq z := by
  have hinj : Function.Injective z := hz.injective
  obtain ⟨hzb, hinterp⟩ := isHInftyInterpolatingSeq_iff.mp hz
  let resLM : HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ :=
    { toFun := fun F ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun k : ℕ ↦ F.val ⟨z k, hzb k⟩) continuous_of_discreteTopology ‖F‖
        (fun k ↦ BoundedContinuousFunction.norm_coe_le_norm F.val ⟨z k, hzb k⟩)
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
  let R : HInftyBanachAlg (ball (0 : ℂ) 1) →L[ℂ] BoundedContinuousFunction ℕ ℂ :=
    resLM.mkContinuous 1 fun F ↦ by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg F)).mpr fun k ↦
        BoundedContinuousFunction.norm_coe_le_norm F.val ⟨z k, hzb k⟩
  have hsurj : Function.Surjective R := fun y ↦ by
    obtain ⟨φ, hφ_bh, hφ_eq⟩ := hinterp y
      ⟨‖y‖, fun k ↦ BoundedContinuousFunction.norm_coe_le_norm y k⟩
    refine ⟨toHInftyBanachAlg hφ_bh, ?_⟩
    ext k
    exact hφ_eq k
  obtain ⟨C, hC_pos, hpre⟩ := R.exists_preimage_norm_le hsurj
  refine isUniformlySeparatedSeq_iff.mpr ⟨hzb, C⁻¹, inv_pos.mpr hC_pos, fun n ↦ ?_⟩
  let e_n : BoundedContinuousFunction ℕ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun k : ℕ ↦ if k = n then (1 : ℂ) else 0) continuous_of_discreteTopology 1
    (fun k ↦ by split_ifs <;> simp)
  have hen_norm : ‖e_n‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).mpr fun k ↦ by
    change ‖if k = n then (1 : ℂ) else 0‖ ≤ 1
    split_ifs <;> simp
  obtain ⟨Fn, hFn_eq, hFn_norm⟩ := hpre e_n
  have hFn_le : ‖Fn‖ ≤ C := hFn_norm.trans (by nlinarith)
  have hFn_val : ∀ k : ℕ, bcfZeroExtend Fn.val (z k) = if k = n then 1 else 0 := fun k ↦ by
    rw [bcfZeroExtend_of_mem Fn.val (hzb k)]
    exact DFunLike.congr_fun hFn_eq k
  refine multipliable_and_le_tprod_of_forall_finset_prod_ge
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb j.val) (hzb n)).le)
    (inv_pos.mpr hC_pos) fun s ↦ ?_
  have h1 : (1 : ℝ) ≤ C * ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z n) := by
    have hle := norm_le_mul_finset_prod_pseudoHyperbolicExpr hzb hinj s
      (isBoundedHolomorphicOn_bcfZeroExtend Fn).differentiableOn
      (fun w _ ↦ (norm_bcfZeroExtend_le_norm Fn w).trans hFn_le)
      (fun j _ ↦ by simp [hFn_val j.val, j.property])
    simpa [hFn_val n] using hle
  rwa [inv_le_iff_one_le_mul₀' hC_pos]

/-- **Carleson's Characterization (Part 1)**: a sequence `z : ℕ → ℂ` is
$H^\infty(\mathbb{D})$-interpolating if and only if it is uniformly Blaschke separated. -/
theorem isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq {z : ℕ → ℂ} :
    IsHInftyInterpolatingSeq z ↔ IsUniformlySeparatedSeq z :=
  ⟨IsHInftyInterpolatingSeq.isUniformlySeparatedSeq,
    IsUniformlySeparatedSeq.isHInftyInterpolatingSeq⟩

/-- **Carleson's Characterization (Part 2)**: a sequence `z : ℕ → ℂ` is uniformly Blaschke separated
if and only if it is both weakly separated and a Carleson sequence. -/
theorem isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq {z : ℕ → ℂ} :
    IsUniformlySeparatedSeq z ↔ IsWeaklySeparatedSeq z ∧ IsCarlesonSeq z :=
  ⟨fun hz ↦ ⟨hz.isWeaklySeparatedSeq, hz.isCarlesonSeq⟩,
    fun ⟨hw, hc⟩ ↦ hw.isUniformlySeparatedSeq_of_isCarlesonSeq hc⟩

/-- **Carleson's Characterization (Part 3)**: a sequence `z : ℕ → ℂ` is
$H^\infty(\mathbb{D})$-interpolating if and only if it is both weakly separated and a Carleson
sequence. -/
theorem isHInftyInterpolatingSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq {z : ℕ → ℂ} :
    IsHInftyInterpolatingSeq z ↔ IsWeaklySeparatedSeq z ∧ IsCarlesonSeq z :=
  isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq.trans
    isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq

end CarlesonCharacterization

/-! ### 2. Hayman–Newman Exponential Radial Separation Criterion -/

section HaymanNewman

private lemma one_sub_norm_le_pow_mul {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc0 : 0 ≤ c)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) {m l : ℕ} (hml : m ≤ l) :
    1 - ‖z l‖ ≤ c ^ (l - m) * (1 - ‖z m‖) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hml
  clear hml
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have hpos : 0 < 1 - ‖z (m + d)‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz (m + d)))
    have hstep : 1 - ‖z (m + d + 1)‖ ≤ c * (1 - ‖z (m + d)‖) :=
      (div_le_iff₀ hpos).mp (hsep (m + d))
    calc 1 - ‖z (m + (d + 1))‖
        = 1 - ‖z (m + d + 1)‖ := by rw [Nat.add_assoc]
      _ ≤ c * (1 - ‖z (m + d)‖) := hstep
      _ ≤ c * (c ^ d * (1 - ‖z m‖)) := mul_le_mul_of_nonneg_left ih hc0
      _ = c ^ (d + 1) * (1 - ‖z m‖) := by rw [pow_succ', mul_assoc]

/-- **Hayman–Newman Criterion (Strict Norm Monotonicity)**: if `z : ℕ → ℂ` lies in
`Metric.ball (0 : ℂ) 1` and `(1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c` for some `c ∈ Ioo (0 : ℝ) 1`,
then `k ↦ ‖z k‖` is strictly increasing. -/
theorem strictMono_norm_of_one_sub_norm_succ_div_le {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) :
    StrictMono (fun k : ℕ ↦ ‖z k‖) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hpos : 0 < 1 - ‖z k‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hz k))
    have hle : 1 - ‖z (k + 1)‖ ≤ c * (1 - ‖z k‖) := (div_le_iff₀ hpos).mp (hsep k)
    have hlt : c * (1 - ‖z k‖) < 1 * (1 - ‖z k‖) := mul_lt_mul_of_pos_right hc.2 hpos
    linarith

/-- **Hayman–Newman Criterion (Injectivity)**: any sequence `z : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1` satisfying `(1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c` with `c ∈ Ioo (0 : ℝ) 1`
is injective. -/
theorem injective_of_one_sub_norm_succ_div_le {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) :
    Function.Injective z :=
  fun _ _ h ↦ (strictMono_norm_of_one_sub_norm_succ_div_le hz hc hsep).injective (congrArg norm h)

private lemma one_sub_pow_div_one_add_pow_le_pseudoHyperbolicExpr {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) {l m : ℕ} (hlm : l ≠ m) :
    (1 - c ^ Int.natAbs ((l : ℤ) - (m : ℤ))) /
        (1 + c ^ Int.natAbs ((l : ℤ) - (m : ℤ))) ≤
      TauCeti.pseudoHyperbolicExpr (z l) (z m) := by
  have hlt_case : ∀ {a b : ℕ}, a < b →
      (1 - c ^ (b - a)) / (1 + c ^ (b - a)) ≤ TauCeti.pseudoHyperbolicExpr (z b) (z a) :=
    fun {a b} hab ↦ by
      have ha_lt : ‖z a‖ < 1 := mem_ball_zero_iff.mp (hz a)
      have hb_lt : ‖z b‖ < 1 := mem_ball_zero_iff.mp (hz b)
      have ha_pos : 0 < 1 - ‖z a‖ := sub_pos.mpr ha_lt
      have hcd_lt : c ^ (b - a) < 1 := pow_lt_one₀ hc.1.le hc.2 (by omega)
      have hcd_pos : 0 < c ^ (b - a) := pow_pos hc.1 _
      have hdecay : 1 - ‖z b‖ ≤ c ^ (b - a) * (1 - ‖z a‖) :=
        one_sub_norm_le_pow_mul hz hc.1.le hsep hab.le
      have hnum_ge : (1 - c ^ (b - a)) * (1 - ‖z a‖) ≤ |‖z b‖ - ‖z a‖| := by
        have hsub_ge : (1 - c ^ (b - a)) * (1 - ‖z a‖) ≤ ‖z b‖ - ‖z a‖ := by linarith
        exact hsub_ge.trans (le_abs_self _)
      have hden_le : 1 - ‖z b‖ * ‖z a‖ ≤ (1 + c ^ (b - a)) * (1 - ‖z a‖) := by
        have h1 : 1 - ‖z b‖ * ‖z a‖ = (1 - ‖z b‖) + ‖z b‖ * (1 - ‖z a‖) := by ring
        have h2 : ‖z b‖ * (1 - ‖z a‖) ≤ 1 * (1 - ‖z a‖) :=
          mul_le_mul_of_nonneg_right hb_lt.le ha_pos.le
        linarith
      have hden_pos : 0 < 1 - ‖z b‖ * ‖z a‖ := by nlinarith [norm_nonneg (z b), norm_nonneg (z a)]
      calc (1 - c ^ (b - a)) / (1 + c ^ (b - a))
          = ((1 - c ^ (b - a)) * (1 - ‖z a‖)) / ((1 + c ^ (b - a)) * (1 - ‖z a‖)) :=
            (mul_div_mul_right _ _ ha_pos.ne').symm
        _ ≤ |‖z b‖ - ‖z a‖| / (1 - ‖z b‖ * ‖z a‖) :=
            div_le_div₀ (abs_nonneg _) hnum_ge hden_pos hden_le
        _ ≤ TauCeti.pseudoHyperbolicExpr (z b) (z a) :=
            TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one hb_lt ha_lt
  rcases Nat.lt_or_gt_of_ne hlm with hlt | hgt
  · have hd : Int.natAbs ((l : ℤ) - (m : ℤ)) = m - l := by omega
    rw [hd, TauCeti.pseudoHyperbolicExpr_comm]
    exact hlt_case hlt
  · have hd : Int.natAbs ((l : ℤ) - (m : ℤ)) = l - m := by omega
    rw [hd]
    exact hlt_case hgt

/-- **Hayman–Newman Exponential Radial Separation Theorem (Part i)**: if `z : ℕ → ℂ` lies in
`Metric.ball (0 : ℂ) 1` and `(1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c` for some `c ∈ Ioo (0 : ℝ) 1`,
then `z` is uniformly Blaschke separated (`IsUniformlySeparatedSeq z`). -/
theorem isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) :
    IsUniformlySeparatedSeq z := by
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  let q : ℕ → ℝ := fun N ↦ (1 - c ^ (N + 1)) / (1 + c ^ (N + 1))
  have hq_ge : ∀ N : ℕ, (1 - c) / (1 + c) ≤ q N := fun N ↦ by
    dsimp only [q]
    have hpow_le : c ^ (N + 1) ≤ c := by
      simpa using pow_le_pow_of_le_one hc0.le hc1.le (Nat.succ_pos N)
    have hpow_nn : 0 ≤ c ^ (N + 1) := pow_nonneg hc0.le _
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hq0_pos : 0 < (1 - c) / (1 + c) := div_pos h1c (by linarith)
  have hq_pos : ∀ N : ℕ, 0 < q N := fun N ↦ hq0_pos.trans_le (hq_ge N)
  have hq_lt_one : ∀ N : ℕ, q N < 1 := fun N ↦ by
    dsimp only [q]
    have hp : 0 < c ^ (N + 1) := pow_pos hc0 _
    rw [div_lt_one (by linarith)]
    linarith
  let α : ℝ := ((1 - c) / (1 + c)) ^ 2
  have hα_pos : 0 < α := sq_pos_of_pos hq0_pos
  let δ_c : ℝ := Real.exp (-((4 * c) / (α * (1 - c))))
  have hq_sq_finset : ∀ S : Finset ℕ, δ_c ≤ ∏ N ∈ S, q N ^ 2 := fun S ↦ by
    have hlog_sum : ∑ N ∈ S, -Real.log (q N ^ 2) ≤ (4 * c) / (α * (1 - c)) := by
      have hterm : ∀ N : ℕ, -Real.log (q N ^ 2) ≤ (4 / α) * c ^ (N + 1) := fun N ↦ by
        have hsq_pos : 0 < q N ^ 2 := sq_pos_of_pos (hq_pos N)
        have hsq_ge : α ≤ q N ^ 2 := pow_le_pow_left₀ hq0_pos.le (hq_ge N) 2
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
        rw [Real.log_inv, inv_eq_one_div, div_sub_one hsq_pos.ne'] at h1
        have h1_sub : 1 - q N ^ 2 ≤ 4 * c ^ (N + 1) := by
          dsimp only [q]
          have hp : 0 < c ^ (N + 1) := pow_pos hc0 _
          rw [div_pow, one_sub_div (pow_ne_zero 2 (by linarith)), div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (c ^ (N + 1))]
        have h2 : (1 - q N ^ 2) / q N ^ 2 ≤ (4 * c ^ (N + 1)) / α :=
          div_le_div₀ (by positivity) h1_sub hα_pos hsq_ge
        exact h1.trans (h2.trans_eq (by ring))
      have hgeom : Summable (fun N : ℕ ↦ (4 / α) * (c * c ^ N)) :=
        ((summable_geometric_of_lt_one hc0.le hc1).mul_left c).mul_left (4 / α)
      calc ∑ N ∈ S, -Real.log (q N ^ 2)
          ≤ ∑ N ∈ S, (4 / α) * (c * c ^ N) := Finset.sum_le_sum fun N _ ↦ by
            simpa only [pow_succ'] using hterm N
        _ ≤ ∑' N : ℕ, (4 / α) * (c * c ^ N) :=
            hgeom.sum_le_tsum S fun N _ ↦ by positivity
        _ = (4 / α) * (c * (1 - c)⁻¹) := by
            rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hc0.le hc1]
        _ = (4 * c) / (α * (1 - c)) := by field_simp [hα_pos.ne', h1c.ne']
    calc δ_c ≤ Real.exp (-∑ N ∈ S, -Real.log (q N ^ 2)) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog_sum)
      _ = ∏ N ∈ S, Real.exp (Real.log (q N ^ 2)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
          exact Finset.prod_congr rfl fun N _ ↦ by rw [neg_neg]
      _ = ∏ N ∈ S, q N ^ 2 :=
          Finset.prod_congr rfl fun N _ ↦ Real.exp_log (sq_pos_of_pos (hq_pos N))
  refine isUniformlySeparatedSeq_iff.mpr ⟨hz, δ_c, Real.exp_pos _, fun m ↦ ?_⟩
  refine multipliable_and_le_tprod_of_forall_finset_prod_ge
    (fun j ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz j.val) (hz m)).le)
    (Real.exp_pos _) fun s ↦ ?_
  classical
  let φ : {j : ℕ // j ≠ m} → ℕ × Bool :=
    fun j ↦ (Int.natAbs ((j.val : ℤ) - (m : ℤ)) - 1, decide (m < j.val))
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only [φ] at h1 h2
    have hne₁ : j₁.val ≠ m := j₁.property
    have hne₂ : j₂.val ≠ m := j₂.property
    by_cases hlt₁ : m < j₁.val <;> simp only [hlt₁, decide_true, decide_false] at h2
    · have hlt₂ : m < j₂.val := of_decide_eq_true h2.symm
      exact Subtype.ext (by omega)
    · have hlt₂ : ¬ m < j₂.val := of_decide_eq_false h2.symm
      exact Subtype.ext (by omega)
  let S : Finset ℕ := s.image (fun j ↦ (φ j).1)
  have hsub : s.map ⟨φ, hφ_inj⟩ ⊆ S ×ˢ (Finset.univ : Finset Bool) := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨j, hjs, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hjs, Finset.mem_univ _⟩
  calc δ_c ≤ ∏ N ∈ S, q N ^ 2 := hq_sq_finset S
    _ = ∏ p ∈ S ×ˢ (Finset.univ : Finset Bool), q p.1 := by
        rw [Finset.prod_product]
        refine Finset.prod_congr rfl fun N _ ↦ ?_
        simp [sq]
    _ ≤ ∏ p ∈ s.map ⟨φ, hφ_inj⟩, q p.1 :=
        Finset.prod_le_prod_of_subset_of_le_one₀ hsub
          (fun p _ ↦ (hq_pos p.1).le) (fun p _ _ ↦ (hq_lt_one p.1).le)
    _ = ∏ j ∈ s, q (φ j).1 := Finset.prod_map s ⟨φ, hφ_inj⟩ (fun p ↦ q p.1)
    _ ≤ ∏ j ∈ s, TauCeti.pseudoHyperbolicExpr (z j.val) (z m) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ (hq_pos (φ j).1).le) fun j _ ↦ ?_
        have hd : (φ j).1 + 1 = Int.natAbs ((j.val : ℤ) - (m : ℤ)) := by
          dsimp only [φ]
          have := j.property
          omega
        dsimp only [q]
        rw [hd]
        exact one_sub_pow_div_one_add_pow_le_pseudoHyperbolicExpr hz hc hsep j.property

/-- Any sequence `z : ℕ → ℂ` in `Metric.ball (0 : ℂ) 1` satisfying exponential radial decay
`(1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c` for some `c ∈ Ioo (0 : ℝ) 1` is an
$H^\infty(\mathbb{D})$-interpolating sequence. -/
theorem isHInftyInterpolatingSeq_of_one_sub_norm_succ_div_le {z : ℕ → ℂ} {c : ℝ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ k : ℕ, (1 - ‖z (k + 1)‖) / (1 - ‖z k‖) ≤ c) :
    IsHInftyInterpolatingSeq z :=
  (isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hz hc hsep).isHInftyInterpolatingSeq

/-- **Hayman–Newman Exponential Radial Separation Theorem (Part ii)**: if `r : ℕ → ℝ` is strictly
increasing in `Ico (0 : ℝ) 1` and `k ↦ (r k : ℂ)` is weakly separated, then there exists
`c ∈ Ioo (0 : ℝ) 1` such that `(1 - r (k + 1)) / (1 - r k) ≤ c` for all `k : ℕ`. -/
theorem exists_one_sub_succ_div_le_of_strictMono_of_isWeaklySeparatedSeq {r : ℕ → ℝ}
    (hr : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1) (hmono : StrictMono r)
    (hsep : IsWeaklySeparatedSeq (fun k : ℕ ↦ (r k : ℂ))) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, (1 - r (k + 1)) / (1 - r k) ≤ c := by
  obtain ⟨hzb, δ, hδ_pos, hpair⟩ := isWeaklySeparatedSeq_iff.mp hsep
  have hδ_lt_one : δ < 1 :=
    (hpair 1 0 one_ne_zero).trans_lt
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hzb 1) (hzb 0))
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun k ↦ ?_⟩
  have hrk := hr k
  have hrk1 := hr (k + 1)
  have hlt : r k < r (k + 1) := hmono (Nat.lt_succ_self k)
  have hden_pos : 0 < 1 - r k * r (k + 1) := by nlinarith [hrk.1, hrk.2, hrk1.1, hrk1.2]
  have hrho : TauCeti.pseudoHyperbolicExpr (r (k + 1) : ℂ) (r k : ℂ) =
      (r (k + 1) - r k) / (1 - r k * r (k + 1)) := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), Complex.conj_ofReal,
      show (1 : ℂ) - (r k : ℂ) * (r (k + 1) : ℂ) = ((1 - r k * r (k + 1) : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_of_nonneg hden_pos.le]
  have hge : δ * (1 - r k * r (k + 1)) ≤ r (k + 1) - r k := by
    have h1 := hpair (k + 1) k (Nat.succ_ne_self k)
    rw [hrho, le_div_iff₀ hden_pos] at h1
    exact h1
  rw [div_le_iff₀ (sub_pos.mpr hrk.2)]
  have hid : (1 - r (k + 1)) * (1 + δ * r k) =
      (1 - δ) * (1 - r k) - (r (k + 1) - r k - δ * (1 - r k * r (k + 1))) := by ring
  have hprod_ge : 1 - r (k + 1) ≤ (1 - r (k + 1)) * (1 + δ * r k) :=
    le_mul_of_one_le_right (sub_nonneg.mpr hrk1.2.le) (by nlinarith [hrk.1])
  linarith

/-- If `r : ℕ → ℝ` is strictly increasing in `Ico (0 : ℝ) 1` and `k ↦ (r k : ℂ)` is uniformly
Blaschke separated, then there exists `c ∈ Ioo (0 : ℝ) 1` such that
`(1 - r (k + 1)) / (1 - r k) ≤ c` for all `k : ℕ`. -/
theorem exists_one_sub_succ_div_le_of_strictMono_of_isUniformlySeparatedSeq {r : ℕ → ℝ}
    (hr : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1) (hmono : StrictMono r)
    (hsep : IsUniformlySeparatedSeq (fun k : ℕ ↦ (r k : ℂ))) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, (1 - r (k + 1)) / (1 - r k) ≤ c :=
  exists_one_sub_succ_div_le_of_strictMono_of_isWeaklySeparatedSeq hr hmono
    hsep.isWeaklySeparatedSeq

/-- **Hayman–Newman Equivalence for Monotone Radial Sequences**: for any strictly increasing
sequence `r : ℕ → ℝ` in `Ico (0 : ℝ) 1`, the radial sequence `k ↦ (r k : ℂ)` is uniformly Blaschke
separated if and only if `∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, (1 - r (k + 1)) / (1 - r k) ≤ c`. -/
theorem isUniformlySeparatedSeq_ofReal_iff_exists_one_sub_succ_div_le {r : ℕ → ℝ}
    (hr : ∀ k : ℕ, r k ∈ Ico (0 : ℝ) 1) (hmono : StrictMono r) :
    IsUniformlySeparatedSeq (fun k : ℕ ↦ (r k : ℂ)) ↔
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, (1 - r (k + 1)) / (1 - r k) ≤ c := by
  refine ⟨exists_one_sub_succ_div_le_of_strictMono_of_isUniformlySeparatedSeq hr hmono, ?_⟩
  rintro ⟨c, hc, hle⟩
  have hnorm : ∀ k : ℕ, ‖(r k : ℂ)‖ = r k := fun k ↦ Complex.norm_of_nonneg (hr k).1
  have hzb : ∀ k : ℕ, (r k : ℂ) ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff, hnorm k]
    exact (hr k).2
  exact isUniformlySeparatedSeq_of_one_sub_norm_succ_div_le hzb hc fun k ↦ by
    simpa only [hnorm] using hle k

/-! ### 3. Harmonic Radial Counterexample -/

/-- The strictly increasing harmonic radial sequence $r_k = 1 - \frac{1}{k + 2} \in [0, 1)$,
serving as the canonical sub-exponential boundary-approach counterexample to weak and uniform
Blaschke separation. -/
noncomputable def harmonicRadialSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

lemma harmonicRadialSeq_def (k : ℕ) : harmonicRadialSeq k = 1 - 1 / ((k : ℝ) + 2) := rfl

@[simp, grind =]
lemma harmonicRadialSeq_zero : harmonicRadialSeq 0 = 1 / 2 := by
  rw [harmonicRadialSeq_def]
  norm_num

@[simp, grind =]
lemma one_sub_harmonicRadialSeq (k : ℕ) : 1 - harmonicRadialSeq k = 1 / ((k : ℝ) + 2) := by
  rw [harmonicRadialSeq_def, sub_sub_cancel]

/-- Every term of `harmonicRadialSeq` lies in `Ico (0 : ℝ) 1`. -/
theorem harmonicRadialSeq_mem_Ico (k : ℕ) : harmonicRadialSeq k ∈ Ico (0 : ℝ) 1 := by
  rw [harmonicRadialSeq_def]
  have hden : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hle : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hden
  have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- The harmonic radial sequence `harmonicRadialSeq` is strictly increasing. -/
theorem strictMono_harmonicRadialSeq : StrictMono harmonicRadialSeq :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [harmonicRadialSeq_def, harmonicRadialSeq_def]
    push_cast
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt : 1 / ((k : ℝ) + 1 + 2) < 1 / ((k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt hpos (by linarith)
    linarith

/-- Sub-exponential radial decay of `harmonicRadialSeq`: the consecutive boundary-distance ratio
`(1 - harmonicRadialSeq (k + 1)) / (1 - harmonicRadialSeq k)` tends to `1` as `k → ∞`. -/
theorem tendsto_one_sub_harmonicRadialSeq_succ_div :
    Tendsto (fun k : ℕ ↦ (1 - harmonicRadialSeq (k + 1)) / (1 - harmonicRadialSeq k))
      atTop (𝓝 1) := by
  have heq : (fun k : ℕ ↦ (1 - harmonicRadialSeq (k + 1)) / (1 - harmonicRadialSeq k)) =
      fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 3) := by
    ext k
    rw [one_sub_harmonicRadialSeq, one_sub_harmonicRadialSeq]
    push_cast
    have hne : ((k : ℝ) + 1 + 2) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hne, hne2]
    ring
  rw [heq]
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub h0

/-- **Hayman–Newman Sharpness (Weak Separation Failure)**: the harmonic radial sequence
`k ↦ (harmonicRadialSeq k : ℂ)` is not weakly separated. -/
theorem not_isWeaklySeparatedSeq_harmonicRadialSeq :
    ¬ IsWeaklySeparatedSeq (fun k : ℕ ↦ (harmonicRadialSeq k : ℂ)) := by
  intro hsep
  obtain ⟨c, hc, hle⟩ := exists_one_sub_succ_div_le_of_strictMono_of_isWeaklySeparatedSeq
    harmonicRadialSeq_mem_Ico strictMono_harmonicRadialSeq hsep
  have h1 : (1 : ℝ) ≤ c :=
    le_of_tendsto tendsto_one_sub_harmonicRadialSeq_succ_div (Eventually.of_forall hle)
  linarith [hc.2]

/-- **Hayman–Newman Sharpness (Uniform Separation Failure)**: the harmonic radial sequence
`k ↦ (harmonicRadialSeq k : ℂ)` is not uniformly Blaschke separated. -/
theorem not_isUniformlySeparatedSeq_harmonicRadialSeq :
    ¬ IsUniformlySeparatedSeq (fun k : ℕ ↦ (harmonicRadialSeq k : ℂ)) :=
  fun h ↦ not_isWeaklySeparatedSeq_harmonicRadialSeq h.isWeaklySeparatedSeq

/-- The harmonic radial sequence `k ↦ (harmonicRadialSeq k : ℂ)` is not an
$H^\infty(\mathbb{D})$-interpolating sequence. -/
theorem not_isHInftyInterpolatingSeq_harmonicRadialSeq :
    ¬ IsHInftyInterpolatingSeq (fun k : ℕ ↦ (harmonicRadialSeq k : ℂ)) :=
  fun h ↦ not_isUniformlySeparatedSeq_harmonicRadialSeq h.isUniformlySeparatedSeq

end HaymanNewman

end Complex
