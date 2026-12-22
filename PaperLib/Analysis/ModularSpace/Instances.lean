module

public import PaperLib.Analysis.ModularSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Canonical Function Modular Instances and Separation Witnesses

This module constructs four canonical Nakano–Musielak function modulars separating homogeneity,
global versus small-scale doubling (`Δ_k` / `Δ_2`), and the Fatou property:

1. **Power-of-norm modulars (`powerNormModular`)**: `u ↦ ENNReal.ofReal (‖u‖ ^ p)` on a normed
   `𝕜`-space `E` for `1 ≤ p`, which is convex, satisfies global Fatou and `HasDelta2 (2 ^ p)`,
   coincides topologically and Cauchy-wise with the norm of `E`
   (`IsCompleteSpace ↔ CompleteSpace E`), and fails positive `1`-homogeneity whenever `1 < p` and
   `Nontrivial E`.
2. **Exponential Orlicz sequence modular (`expOrliczSeqModular`)**:
   `u ↦ ∑' n : ℕ, ENNReal.ofReal (Real.exp |u n| - 1)` on `ℕ → ℝ`, which is convex, satisfies
   global Fatou and completeness (`IsCompleteSpace`), has modular space `ℓ¹(ℕ)`
   (`u ∈ space ↔ Summable (fun n ↦ |u n|)`), and fails global `Δ_2`.
3. **Nakano variable-exponent sequence modular (`nakanoVarSeqModular`)**:
   `u ↦ ∑' n : ℕ, ENNReal.ofReal (|u n| ^ (n + 1))` on `ℕ → ℝ`, which is convex, satisfies global
   Fatou and completeness (`IsCompleteSpace`), strictly separates `C_ρ` from `space`, fails `Δ_k`
   for every `1 < k`, and exhibits a sequence `Pi.single k (3 / 4 : ℝ)` converging to `0` whose
   double fails to converge to `0`.
4. **Piecewise real jump modular (`jumpModular`)**: `u ↦ ENNReal.ofReal (if |u| < 1 then |u| else
   2 * |u|)` on `ℝ`, which has `space = ⊤`, coincides with Euclidean convergence and completeness,
   satisfies optimal `HasDelta2 4`, is non-convex, and fails the Fatou property.

## Main declarations

* `FunctionModular.powerNormModular`: power-of-norm modular `‖u‖ ^ p` (`1 ≤ p`), with convexity,
  `space_powerNormModular`, `tendsto_powerNormModular_iff`, `isCauchySeq_powerNormModular_iff`,
  `isCompleteSpace_powerNormModular_iff`, `tendsto_apply_of_tendsto_powerNormModular`,
  `hasGlobalFatou_powerNormModular`, `hasDelta2_powerNormModular`,
  `two_mul_powerNormModular_lt_powerNormModular_two_smul`, and
  `not_posHomogeneous_powerNormModular`.
* `FunctionModular.expOrliczSeqModular`: exponential Orlicz sequence modular on `ℕ → ℝ`, with
  convexity, `hasGlobalFatou_expOrliczSeqModular`, `mem_space_expOrliczSeqModular_iff`,
  `isCompleteSpace_expOrliczSeqModular`, and `not_hasDelta2_expOrliczSeqModular`.
* `FunctionModular.nakanoVarSeqModular`: Nakano variable-exponent sequence modular on `ℕ → ℝ`,
  with convexity, `hasGlobalFatou_nakanoVarSeqModular`, `isCompleteSpace_nakanoVarSeqModular`,
  `not_hasDeltaK_nakanoVarSeqModular`, `not_hasDelta2_nakanoVarSeqModular`, and convergence without
  doubling on `Pi.single k (3 / 4 : ℝ)`.
* `FunctionModular.jumpModular`: jump-discontinuous modular on `ℝ`, with `space_jumpModular`,
  `tendsto_jumpModular_iff`, `isCompleteSpace_jumpModular`, `hasDelta2_jumpModular`,
  `not_isConvex_jumpModular`, and `not_hasFatouProperty_jumpModular`.

## References

* Abderrahman Baza, Mohamed Rossafi, *On the stability of radical functional equation in modular
  space*, arXiv:2408.10225 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace FunctionModular

section SequenceHelpers

private lemma abs_lin_comb_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s t : ℝ) :
    |a * s + b * t| ≤ a * |s| + b * |t| :=
  (abs_add_le (a * s) (b * t)).trans_eq
    (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

private lemma tsum_le_liminf_tsum_of_tendsto {g : ℕ → ℕ → ℝ≥0∞} {g₀ : ℕ → ℝ≥0∞}
    (hg : ∀ n, Filter.Tendsto (fun k ↦ g k n) Filter.atTop (𝓝 (g₀ n))) :
    ∑' n : ℕ, g₀ n ≤ Filter.liminf (fun k ↦ ∑' n : ℕ, g k n) Filter.atTop := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← (tendsto_finsetSum (Finset.range N) fun n _ ↦ hg n).liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall fun _ ↦ sum_le_tsum (Finset.range N))

private lemma isComplete_univ_seq_of_coord (ρ : FunctionModular ℝ (ℕ → ℝ))
    (f : ℕ → ℝ → ℝ≥0∞) (hρ : ∀ w : ℕ → ℝ, ρ w = ∑' n : ℕ, f n (w n))
    (hf_cont : ∀ n : ℕ, Continuous (f n))
    (hcauchy : ∀ u : ℕ → ℕ → ℝ, ρ.IsCauchySeq u → ∀ n : ℕ, CauchySeq (fun k ↦ u k n)) :
    ρ.IsComplete Set.univ := by
  rw [ρ.isComplete_iff]
  intro u _ hu
  choose x hx using fun n ↦ cauchySeq_tendsto_of_complete (hcauchy u hu n)
  refine ⟨x, Set.mem_univ _, ρ.tendsto_iff.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_)⟩
  rcases ρ.isCauchySeq_iff.1 hu ε hε with ⟨K, hK⟩
  refine Filter.eventually_atTop.2 ⟨K, fun m hm ↦ ?_⟩
  rw [hρ]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  have hsub : Filter.Tendsto (fun k ↦ ∑ n ∈ Finset.range N, f n (u m n - u k n)) Filter.atTop
      (𝓝 (∑ n ∈ Finset.range N, f n (u m n - x n))) :=
    tendsto_finsetSum (Finset.range N) fun n _ ↦
      ((hf_cont n).tendsto (u m n - x n)).comp (tendsto_const_nhds.sub (hx n))
  refine le_of_tendsto hsub (Filter.eventually_atTop.2 ⟨K, fun k hk ↦ ?_⟩)
  exact (sum_le_tsum (Finset.range N)).trans
    ((hρ (u m - u k)).symm.trans (ρ.map_sub_rev (u m) (u k)) ▸ (hK m hm k hk).le)

private lemma isCompleteSpace_of_isComplete_univ (ρ : FunctionModular ℝ (ℕ → ℝ)) [ρ.IsConvex]
    (hcomp : ρ.IsComplete Set.univ) : ρ.IsCompleteSpace := by
  rw [ρ.isCompleteSpace_def, ρ.isComplete_iff]
  intro u hu hc
  obtain ⟨x, -, hx⟩ := (ρ.isComplete_iff.1 hcomp) u (fun _ ↦ Set.mem_univ _) hc
  rcases Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 (ρ.tendsto_iff.1 hx)) 1 one_pos)
    with ⟨K, hK⟩
  have hdiff_mem : u K - x ∈ ρ.space :=
    ρ.mem_space_of_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hK K le_rfl))
  exact ⟨x, sub_sub_cancel (u K) x ▸ ρ.space.sub_mem (hu K) hdiff_mem, hx⟩

private lemma tsum_ofReal_convex_le {φ : ℕ → ℝ → ℝ} (h_nonneg : ∀ n t, 0 ≤ φ n |t|)
    (h_conv : ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ s t : ℝ,
      φ n |a * s + b * t| ≤ a * φ n |s| + b * φ n |t|)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℕ → ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (φ n |((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) n|) ≤
      ENNReal.ofReal a * ∑' n : ℕ, ENNReal.ofReal (φ n |u n|) +
        ENNReal.ofReal b * ∑' n : ℕ, ENNReal.ofReal (φ n |v n|) := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun n ↦ ?_
  rw [show ((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) n = a * u n + b * v n by simp]
  refine (ENNReal.ofReal_le_ofReal (h_conv n ha hb hab (u n) (v n))).trans_eq ?_
  rw [ENNReal.ofReal_add (mul_nonneg ha (h_nonneg n (u n))) (mul_nonneg hb (h_nonneg n (v n))),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

private lemma tsum_ofReal_smul_add_le {φ : ℕ → ℝ → ℝ} (h_nonneg : ∀ n t, 0 ≤ φ n |t|)
    (h_conv : ∀ (n : ℕ) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ s t : ℝ,
      φ n |a * s + b * t| ≤ a * φ n |s| + b * φ n |t|)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : ℕ → ℝ) :
    ∑' n : ℕ, ENNReal.ofReal (φ n |((RCLike.ofReal a : ℝ) • u + (RCLike.ofReal b : ℝ) • v) n|) ≤
      (∑' n : ℕ, ENNReal.ofReal (φ n |u n|)) + ∑' n : ℕ, ENNReal.ofReal (φ n |v n|) :=
  (tsum_ofReal_convex_le h_nonneg h_conv ha hb hab u v).trans
    (add_le_add (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith)))
      (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (by linarith))))

end SequenceHelpers

/-! ### Power-of-Norm Modulars on Normed Spaces -/

section PowerNormModular

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma norm_rpow_nonneg (u : E) (p : ℝ) : 0 ≤ ‖u‖ ^ p :=
  Real.rpow_nonneg (norm_nonneg u) p

private lemma norm_rpow_eq_zero_iff {p : ℝ} (hp : 1 ≤ p) (u : E) : ‖u‖ ^ p = 0 ↔ u = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [Real.rpow_eq_zero (norm_nonneg u) hp0, norm_eq_zero]

private lemma norm_rpow_smul_add_le {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (u v : E) :
    ‖(RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v‖ ^ p ≤ a * ‖u‖ ^ p + b * ‖v‖ ^ p := by
  have hnorm : ‖(RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal,
        abs_of_nonneg ha, abs_of_nonneg hb])
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.2 (norm_nonneg u))
    (Set.mem_Ici.2 (norm_nonneg v)) ha hb hab
  simpa only [smul_eq_mul] using
    (Real.rpow_le_rpow (norm_nonneg _) hnorm (zero_le_one.trans hp)).trans hconv

/-- The power-of-norm convex function modular `u ↦ ENNReal.ofReal (‖u‖ ^ p)` on a normed
`𝕜`-space `E` for exponent `1 ≤ p`. -/
noncomputable def powerNormModular (p : ℝ) (hp : 1 ≤ p) : FunctionModular 𝕜 E :=
  ofRealFun (fun u : E ↦ ‖u‖ ^ p) (fun u ↦ by exact norm_rpow_nonneg u p)
    (fun u ↦ by exact norm_rpow_eq_zero_iff hp u)
    (fun {α} hα u ↦ by rw [norm_smul, hα, one_mul])
    (fun {a b} ha hb hab u v ↦ by
      calc
        ‖(RCLike.ofReal a : 𝕜) • u + (RCLike.ofReal b : 𝕜) • v‖ ^ p
            ≤ a * ‖u‖ ^ p + b * ‖v‖ ^ p := norm_rpow_smul_add_le hp ha hb hab u v
        _ ≤ 1 * ‖u‖ ^ p + 1 * ‖v‖ ^ p := by gcongr <;> linarith
        _ = ‖u‖ ^ p + ‖v‖ ^ p := by ring)

/-- Definitional unfolding of `FunctionModular.powerNormModular` on elements of `E`. -/
theorem powerNormModular_def {p : ℝ} (hp : 1 ≤ p) (u : E) :
    powerNormModular (𝕜 := 𝕜) (E := E) p hp u = ENNReal.ofReal (‖u‖ ^ p) := rfl

@[simp, grind =] theorem powerNormModular_apply {p : ℝ} (hp : 1 ≤ p) (u : E) :
    powerNormModular (𝕜 := 𝕜) (E := E) p hp u = ENNReal.ofReal (‖u‖ ^ p) := rfl

/-- `powerNormModular p hp` takes only finite values (`≠ ⊤`). -/
theorem powerNormModular_ne_top {p : ℝ} (hp : 1 ≤ p) (u : E) :
    powerNormModular (𝕜 := 𝕜) (E := E) p hp u ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `powerNormModular p hp` is a convex function modular for `1 ≤ p`. -/
instance instIsConvexPowerNormModular {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).IsConvex :=
  isConvex_ofRealFun _ _ _ _ _ fun ha hb hab u v ↦ norm_rpow_smul_add_le hp ha hb hab u v

/-- The modular vector space of `powerNormModular p hp` is the entire space `⊤`. -/
@[simp] theorem space_powerNormModular {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).space = ⊤ :=
  (powerNormModular p hp).space_eq_top_of_ne_top (powerNormModular_ne_top hp)

/-- Modular convergence for `powerNormModular p hp` coincides with norm convergence in `E`. -/
theorem tendsto_powerNormModular_iff {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {u : ι → E}
    {l : Filter ι} {x : E} :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).Tendsto u l x ↔ Filter.Tendsto u l (𝓝 x) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [tendsto_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : Filter.Tendsto (fun i ↦ ‖u i - x‖ ^ p) l (𝓝 0) := by
      have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
      simpa [Function.comp_def, powerNormModular_apply, norm_rpow_nonneg] using ht
    have hinv := hreal.rpow_const_nhds_zero (inv_pos.2 hp_pos)
    refine hinv.congr fun i ↦ ?_
    exact Real.rpow_rpow_inv (norm_nonneg (u i - x)) hp_pos.ne'
  · have hpow : Filter.Tendsto (fun i ↦ ‖u i - x‖ ^ p) l (𝓝 0) := h.rpow_const_nhds_zero hp_pos
    simpa [Function.comp_def, powerNormModular_apply] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hpow

/-- Modular Cauchy sequences for `powerNormModular p hp` coincide with metric `CauchySeq` in `E`. -/
theorem isCauchySeq_powerNormModular_iff {p : ℝ} (hp : 1 ≤ p) {u : ℕ → E} :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).IsCauchySeq u ↔ CauchySeq u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [(powerNormModular (𝕜 := 𝕜) (E := E) p hp).isCauchySeq_iff, Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h (ENNReal.ofReal (ε ^ p)) (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hε p)) with
      ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hpow : ‖u m - u n‖ ^ p < ε ^ p :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hε p)).1 (hN n hn m hm)
    exact (Real.rpow_lt_rpow_iff (norm_nonneg (u m - u n)) hε.le hp_pos).1 hpow
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ _ _ ↦ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      have hδ : 0 < ε.toReal ^ p⁻¹ := Real.rpow_pos_of_pos hpos p⁻¹
      rcases h (ε.toReal ^ p⁻¹) hδ with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [powerNormModular_apply, ← ENNReal.ofReal_toReal htop]
      have hdist : ‖u n - u m‖ < ε.toReal ^ p⁻¹ := by
        simpa [dist_eq_norm] using hN n hn m hm
      have hpow : ‖u n - u m‖ ^ p < (ε.toReal ^ p⁻¹) ^ p :=
        Real.rpow_lt_rpow (norm_nonneg _) hdist hp_pos
      rw [Real.rpow_inv_rpow hpos.le hp_pos.ne'] at hpow
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hpow

/-- `powerNormModular p hp` is a complete modular space if and only if `E` is complete. -/
theorem isCompleteSpace_powerNormModular_iff {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).IsCompleteSpace ↔ CompleteSpace E := by
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h ↦ ?_⟩
  · have hc : (powerNormModular (𝕜 := 𝕜) (E := E) p hp).IsCauchySeq u :=
      (isCauchySeq_powerNormModular_iff hp).2 hu
    rw [isCompleteSpace_def, isComplete_iff] at h
    obtain ⟨x, -, hx⟩ := h u (fun _ ↦ by simp) hc
    exact ⟨x, (tendsto_powerNormModular_iff hp).1 hx⟩
  · rw [isCompleteSpace_def, isComplete_iff]
    intro u _ hc
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((isCauchySeq_powerNormModular_iff hp).1 hc)
    exact ⟨x, by simp, (tendsto_powerNormModular_iff hp).2 hx⟩

/-- Every Banach space `E` over `𝕜` is a complete modular space under `powerNormModular p hp`. -/
theorem isCompleteSpace_powerNormModular [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).IsCompleteSpace :=
  (isCompleteSpace_powerNormModular_iff hp).2 inferInstance

/-- Sequential continuity of `powerNormModular p hp` with respect to its own modular convergence:
if `u` `ρ_p`-converges to `x`, then `ρ_p (u i) → ρ_p x`. -/
theorem tendsto_apply_of_tendsto_powerNormModular {p : ℝ} (hp : 1 ≤ p) {ι : Type*} {u : ι → E}
    {l : Filter ι} {x : E} (ht : (powerNormModular (𝕜 := 𝕜) (E := E) p hp).Tendsto u l x) :
    Filter.Tendsto (fun i ↦ powerNormModular (𝕜 := 𝕜) (E := E) p hp (u i)) l
      (𝓝 (powerNormModular (𝕜 := 𝕜) (E := E) p hp x)) := by
  have hcont : Continuous fun y : E ↦ ENNReal.ofReal (‖y‖ ^ p) :=
    ENNReal.continuous_ofReal.comp
      ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp continuous_norm)
  simpa only [powerNormModular_apply, Function.comp_def] using
    (hcont.tendsto x).comp ((tendsto_powerNormModular_iff hp).1 ht)

/-- `powerNormModular p hp` satisfies the global Fatou property on `E`. -/
theorem hasGlobalFatou_powerNormModular {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).HasGlobalFatou := by
  rw [hasGlobalFatou_iff]
  intro u x ht
  exact (tendsto_apply_of_tendsto_powerNormModular hp ht).liminf_eq.symm.le

/-- Homogeneity of `powerNormModular p hp`: scaling `u` by `c : 𝕜` scales the modular by
`ENNReal.ofReal (‖c‖ ^ p)`. -/
theorem powerNormModular_smul {p : ℝ} (hp : 1 ≤ p) (c : 𝕜) (u : E) :
    powerNormModular (𝕜 := 𝕜) (E := E) p hp (c • u) =
      ENNReal.ofReal (‖c‖ ^ p) * powerNormModular (𝕜 := 𝕜) (E := E) p hp u := by
  simp only [powerNormModular_apply, norm_smul]
  rw [Real.mul_rpow (norm_nonneg c) (norm_nonneg u),
    ENNReal.ofReal_mul (norm_rpow_nonneg _ p)]

/-- For every `k > 0`, `powerNormModular p hp` satisfies `HasDeltaK k (k ^ p)`. -/
theorem hasDeltaK_powerNormModular {p : ℝ} (hp : 1 ≤ p) {k : ℝ} (hk : 0 < k) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).HasDeltaK k (k ^ p) := by
  refine ⟨Real.rpow_pos_of_pos hk p, fun u _ ↦ ?_⟩
  rw [powerNormModular_smul hp, RCLike.norm_ofReal, abs_of_pos hk]

/-- `powerNormModular p hp` satisfies the `Δ_2`-condition with constant `2 ^ p`. -/
theorem hasDelta2_powerNormModular {p : ℝ} (hp : 1 ≤ p) :
    (powerNormModular (𝕜 := 𝕜) (E := E) p hp).HasDelta2 (2 ^ p) :=
  hasDeltaK_powerNormModular hp two_pos

/-- For `1 < p` and any nonzero `u : E`, doubling strictly exceeds `2`-scaling:
`2 * ρ_p u < ρ_p ((2 : 𝕜) • u)`. -/
theorem two_mul_powerNormModular_lt_powerNormModular_two_smul {p : ℝ} (hp : 1 < p) {u : E}
    (hu : u ≠ 0) :
    2 * powerNormModular (𝕜 := 𝕜) (E := E) p hp.le u <
      powerNormModular (𝕜 := 𝕜) (E := E) p hp.le ((2 : 𝕜) • u) := by
  have hu_pos : 0 < ‖u‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.2 hu) p
  have hpow : (2 : ℝ) < 2 ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [powerNormModular_smul hp.le, RCLike.norm_ofNat, powerNormModular_apply, h2,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Real.rpow_pos_of_pos two_pos p) hu_pos)).2
    (mul_lt_mul_of_pos_right hpow hu_pos)

/-- Whenever `1 < p` and `E` is nontrivial, `powerNormModular p hp` is not positively
`1`-homogeneous. -/
theorem not_posHomogeneous_powerNormModular [Nontrivial E] {p : ℝ} (hp : 1 < p) :
    ∃ (r : ℝ) (u : E), 0 < r ∧
      powerNormModular (𝕜 := 𝕜) (E := E) p hp.le ((RCLike.ofReal r : 𝕜) • u) ≠
        ENNReal.ofReal r * powerNormModular (𝕜 := 𝕜) (E := E) p hp.le u := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨2, u, two_pos, ?_⟩
  have hlt := two_mul_powerNormModular_lt_powerNormModular_two_smul (𝕜 := 𝕜) hp hu
  have h2k : (RCLike.ofReal 2 : 𝕜) = 2 := by simp [map_ofNat]
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  rw [h2k, h2]
  exact hlt.ne'

end PowerNormModular

/-! ### Exponential Orlicz Sequence Modular -/

section ExpOrliczSeqModular

private lemma exp_abs_sub_one_nonneg (t : ℝ) : 0 ≤ Real.exp |t| - 1 :=
  sub_nonneg.2 (Real.one_le_exp (abs_nonneg t))

private lemma exp_abs_sub_one_eq_zero_iff (t : ℝ) : Real.exp |t| - 1 = 0 ↔ t = 0 := by
  rw [sub_eq_zero, Real.exp_eq_one_iff, abs_eq_zero]

private lemma abs_le_exp_abs_sub_one (t : ℝ) : |t| ≤ Real.exp |t| - 1 := by
  linarith [Real.add_one_le_exp |t|]

private lemma exp_abs_sub_one_le_exp_one_mul_abs {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp |t| - 1 ≤ Real.exp 1 * |t| := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.2 ht) (abs_nonneg t) (by ring)
  have heq : (1 - |t|) • (0 : ℝ) + |t| • (1 : ℝ) = |t| := by simp only [smul_eq_mul]; ring
  rw [heq, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hconv
  linarith [abs_nonneg t]

private lemma exp_abs_sub_one_convex {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (s t : ℝ) :
    Real.exp |a * s + b * t| - 1 ≤ a * (Real.exp |s| - 1) + b * (Real.exp |t| - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ |s|) (Set.mem_univ |t|) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hexp := (Real.exp_le_exp.2 (abs_lin_comb_le ha hb s t)).trans hconv
  linarith

/-- Exponential Orlicz sequence modular `u ↦ ∑' n : ℕ, ENNReal.ofReal (Real.exp |u n| - 1)` on
`ℕ → ℝ`. -/
noncomputable def expOrliczSeqModular : FunctionModular ℝ (ℕ → ℝ) where
  toFun u := ∑' n : ℕ, ENNReal.ofReal (Real.exp |u n| - 1)
  map_eq_zero_iff' u := by
    rw [tsum_eq_zero_iff]
    refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n ↦ by simp [h]⟩
    have hn := ENNReal.ofReal_eq_zero.1 (h n)
    exact (exp_abs_sub_one_eq_zero_iff (u n)).1 (le_antisymm hn (exp_abs_sub_one_nonneg (u n)))
  map_smul_of_norm_eq_one' {α} hα u := by
    refine tsum_congr fun n ↦ ?_
    have hα' : |α| = 1 := by simpa only [Real.norm_eq_abs] using hα
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, hα', one_mul]
  map_smul_add_le' ha hb hab u v := by
    exact tsum_ofReal_smul_add_le (φ := fun _ r ↦ Real.exp r - 1)
      (fun _ t ↦ exp_abs_sub_one_nonneg t)
      (fun _ {_ _} ha' hb' hab' s t ↦ exp_abs_sub_one_convex ha' hb' hab' s t) ha hb hab u v

/-- Definitional unfolding of `FunctionModular.expOrliczSeqModular` on sequences `u : ℕ → ℝ`. -/
theorem expOrliczSeqModular_def (u : ℕ → ℝ) :
    expOrliczSeqModular u = ∑' n : ℕ, ENNReal.ofReal (Real.exp |u n| - 1) := rfl

@[simp, grind =] theorem expOrliczSeqModular_apply (u : ℕ → ℝ) :
    expOrliczSeqModular u = ∑' n : ℕ, ENNReal.ofReal (Real.exp |u n| - 1) := rfl

/-- `expOrliczSeqModular` is a convex function modular. -/
instance instIsConvexExpOrliczSeqModular : expOrliczSeqModular.IsConvex where
  map_smul_add_le_convex ha hb hab u v := by
    exact tsum_ofReal_convex_le (φ := fun _ r ↦ Real.exp r - 1)
      (fun _ t ↦ exp_abs_sub_one_nonneg t)
      (fun _ {_ _} ha' hb' hab' s t ↦ exp_abs_sub_one_convex ha' hb' hab' s t) ha hb hab u v

private lemma expOrlicz_coord_tendsto_of_tendsto {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (ht : expOrliczSeqModular.Tendsto u Filter.atTop x) (n : ℕ) :
    Filter.Tendsto (fun k ↦ u k n) Filter.atTop (𝓝 (x n)) := by
  have hlim : Filter.Tendsto (fun k ↦ expOrliczSeqModular (u k - x)) Filter.atTop (𝓝 0) :=
    expOrliczSeqModular.tendsto_iff.1 ht
  have hle : ∀ k, ENNReal.ofReal |u k n - x n| ≤ expOrliczSeqModular (u k - x) := fun k ↦
    (ENNReal.ofReal_le_ofReal (abs_le_exp_abs_sub_one (u k n - x n))).trans
      (le_tsum (fun m ↦ ENNReal.ofReal (Real.exp |(u k - x) m| - 1)) n)
  have h0 : Filter.Tendsto (fun k ↦ ENNReal.ofReal |u k n - x n|) Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le) hle
  have hnorm : Filter.Tendsto (fun k ↦ ‖u k n - x n‖) Filter.atTop (𝓝 0) := by
    have ht' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero,
      Real.norm_eq_abs] using ht'
  exact tendsto_iff_norm_sub_tendsto_zero.2 hnorm

/-- `expOrliczSeqModular` satisfies the global Fatou property on `ℕ → ℝ`. -/
theorem hasGlobalFatou_expOrliczSeqModular : expOrliczSeqModular.HasGlobalFatou := by
  rw [expOrliczSeqModular.hasGlobalFatou_iff]
  intro u x ht
  have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (Real.exp |t| - 1) :=
    ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_abs).sub continuous_const)
  have hcoord : ∀ n : ℕ, Filter.Tendsto (fun k ↦ ENNReal.ofReal (Real.exp |u k n| - 1))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.exp |x n| - 1))) :=
    fun n ↦ (hcont.tendsto (x n)).comp (expOrlicz_coord_tendsto_of_tendsto ht n)
  simpa only [expOrliczSeqModular_apply] using tsum_le_liminf_tsum_of_tendsto hcoord

/-- Lower bound controlling the `ℓ¹` sum by `expOrliczSeqModular u` for every `u : ℕ → ℝ`. -/
theorem tsum_abs_le_expOrliczSeqModular (u : ℕ → ℝ) :
    ∑' n : ℕ, ENNReal.ofReal |u n| ≤ expOrliczSeqModular u :=
  tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (abs_le_exp_abs_sub_one (u n))

/-- Small-scale upper bound: if `∑' n, ENNReal.ofReal |u n| ≤ 1`, then
`expOrliczSeqModular u ≤ ENNReal.ofReal (Real.exp 1) * ∑' n, ENNReal.ofReal |u n|`. -/
theorem expOrliczSeqModular_le_exp_one_mul_tsum_abs {u : ℕ → ℝ}
    (h1 : ∑' n : ℕ, ENNReal.ofReal |u n| ≤ 1) :
    expOrliczSeqModular u ≤ ENNReal.ofReal (Real.exp 1) * ∑' n : ℕ, ENNReal.ofReal |u n| := by
  rw [expOrliczSeqModular_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n ↦ ?_
  have hle1 : |u n| ≤ 1 := by
    have hle : ENNReal.ofReal |u n| ≤ ENNReal.ofReal 1 := by
      simpa only [ENNReal.ofReal_one] using (le_tsum (fun m ↦ ENNReal.ofReal |u m|) n).trans h1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hle
  refine (ENNReal.ofReal_le_ofReal (exp_abs_sub_one_le_exp_one_mul_abs hle1)).trans_eq ?_
  exact ENNReal.ofReal_mul (Real.exp_pos 1).le

/-- Finiteness characterization of `expOrliczSeqModular`: `expOrliczSeqModular u ≠ ⊤` if and only
if `u` is absolutely summable (`Summable (fun n ↦ |u n|)`). -/
theorem expOrliczSeqModular_ne_top_iff {u : ℕ → ℝ} :
    expOrliczSeqModular u ≠ ⊤ ↔ Summable (fun n ↦ |u n|) := by
  refine ⟨fun htop ↦ ?_, fun hsum ↦ ?_⟩
  · have hle_top : ∑' n : ℕ, ENNReal.ofReal |u n| ≠ ⊤ :=
      ne_top_of_le_ne_top htop (tsum_abs_le_expOrliczSeqModular u)
    have htoReal : Summable fun n ↦ (ENNReal.ofReal |u n|).toReal := ENNReal.summable_toReal hle_top
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
  · have htend : Filter.Tendsto (fun n ↦ |u n|) Filter.atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    rcases Filter.eventually_atTop.1 (htend.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)) with
      ⟨N, hN⟩
    have htail : Summable fun n : ℕ ↦ Real.exp |u (n + N)| - 1 := by
      refine Summable.of_nonneg_of_le (fun n ↦ exp_abs_sub_one_nonneg _) (fun n ↦ ?_)
        ((hsum.comp_injective (add_left_injective N)).mul_left (Real.exp 1))
      have hle1 : |u (n + N)| ≤ 1 := by
        have hball := hN (n + N) (Nat.le_add_left N n)
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_abs] using hball.le
      exact exp_abs_sub_one_le_exp_one_mul_abs hle1
    have hfull : Summable fun n : ℕ ↦ Real.exp |u n| - 1 := (summable_nat_add_iff N).1 htail
    simpa only [expOrliczSeqModular_apply] using hfull.tsum_ofReal_ne_top

/-- Membership characterization for `expOrliczSeqModular.space`: `u ∈ expOrliczSeqModular.space` if
and only if `Summable (fun n ↦ |u n|)`. -/
theorem mem_space_expOrliczSeqModular_iff {u : ℕ → ℝ} :
    u ∈ expOrliczSeqModular.space ↔ Summable (fun n ↦ |u n|) := by
  rw [expOrliczSeqModular.mem_space_iff_exists_smul_ne_top]
  refine ⟨fun ⟨r, hr, htop⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · have hr_eq : (RCLike.ofReal r : ℝ) • u = fun n ↦ r * u n := by ext n; simp
    have hsum_r : Summable fun n ↦ |r * u n| := expOrliczSeqModular_ne_top_iff.1 (hr_eq ▸ htop)
    have hmul : Summable fun n ↦ r⁻¹ * |r * u n| := hsum_r.mul_left r⁻¹
    refine hmul.congr fun n ↦ ?_
    rw [abs_mul, abs_of_pos hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  · exact ⟨1, one_pos, by simpa only [RCLike.ofReal_real_eq_id, id_eq, one_smul] using
      expOrliczSeqModular_ne_top_iff.2 hsum⟩

/-- Modular convergence for `expOrliczSeqModular` coincides with `ℓ¹` convergence in `ℝ≥0∞`. -/
theorem tendsto_expOrliczSeqModular_iff {ι : Type*} {u : ι → ℕ → ℝ} {l : Filter ι} {x : ℕ → ℝ} :
    expOrliczSeqModular.Tendsto u l x ↔
      Filter.Tendsto (fun i ↦ ∑' n : ℕ, ENNReal.ofReal |u i n - x n|) l (𝓝 0) := by
  rw [expOrliczSeqModular.tendsto_iff]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun i ↦ tsum_abs_le_expOrliczSeqModular (u i - x)), fun h ↦ ?_⟩
  have hmul : Filter.Tendsto
      (fun i ↦ ENNReal.ofReal (Real.exp 1) * ∑' n : ℕ, ENNReal.ofReal |u i n - x n|) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) 1 one_pos] with i hi
  exact expOrliczSeqModular_le_exp_one_mul_tsum_abs hi

/-- Modular Cauchy sequences for `expOrliczSeqModular` coincide with `ℓ¹` Cauchy sequences. -/
theorem isCauchySeq_expOrliczSeqModular_iff {u : ℕ → ℕ → ℝ} :
    expOrliczSeqModular.IsCauchySeq u ↔
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ∑' n : ℕ, ENNReal.ofReal |u p.1 n - u p.2 n|)
        Filter.atTop (𝓝 0) := by
  rw [expOrliczSeqModular.isCauchySeq_def]
  refine ⟨fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ bot_le) (fun p ↦ tsum_abs_le_expOrliczSeqModular (u p.1 - u p.2)), fun h ↦ ?_⟩
  have hmul : Filter.Tendsto (fun p : ℕ × ℕ ↦
      ENNReal.ofReal (Real.exp 1) * ∑' n : ℕ, ENNReal.ofReal |u p.1 n - u p.2 n|)
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 h) 1 one_pos] with p hp
  exact expOrliczSeqModular_le_exp_one_mul_tsum_abs hp

/-- The ambient sequence space `ℕ → ℝ` is `expOrliczSeqModular`-complete. -/
theorem isComplete_univ_expOrliczSeqModular : expOrliczSeqModular.IsComplete Set.univ := by
  refine isComplete_univ_seq_of_coord expOrliczSeqModular
    (fun _ t ↦ ENNReal.ofReal (Real.exp |t| - 1)) (fun _ ↦ rfl)
    (fun _ ↦ ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp continuous_abs).sub continuous_const))
    fun u hu n ↦ ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rcases expOrliczSeqModular.isCauchySeq_iff.1 hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with
    ⟨N, hN⟩
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : ENNReal.ofReal |u m n - u k n| ≤ expOrliczSeqModular (u m - u k) :=
    (ENNReal.ofReal_le_ofReal (abs_le_exp_abs_sub_one _)).trans
      (le_tsum (fun j ↦ ENNReal.ofReal (Real.exp |(u m - u k) j| - 1)) n)
  exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (hle.trans_lt (hN k hk m hm))

/-- `expOrliczSeqModular` is a complete modular space on `expOrliczSeqModular.space`. -/
theorem isCompleteSpace_expOrliczSeqModular : expOrliczSeqModular.IsCompleteSpace :=
  isCompleteSpace_of_isComplete_univ expOrliczSeqModular isComplete_univ_expOrliczSeqModular

private lemma expOrliczSeqModular_single_zero (r : ℝ) :
    expOrliczSeqModular (Pi.single 0 r) = ENNReal.ofReal (Real.exp |r| - 1) := by
  rw [expOrliczSeqModular_apply, tsum_eq_single 0]
  · simp only [Pi.single_eq_same]
  · intro n hn
    simp only [Pi.single_eq_of_ne hn, abs_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero]

/-- `expOrliczSeqModular` fails the global `Δ_2`-condition for every constant `τ : ℝ`. -/
theorem not_hasDelta2_expOrliczSeqModular : ∀ τ : ℝ, ¬ expOrliczSeqModular.HasDelta2 τ := by
  intro τ hΔ
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 τ)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans ((le_max_left 1 τ).trans_lt hm)
  have hmτ : τ < m := (le_max_right 1 τ).trans_lt hm
  let u : ℕ → ℝ := Pi.single 0 (m : ℝ)
  have hu_val : expOrliczSeqModular u = ENNReal.ofReal (Real.exp (m : ℝ) - 1) := by
    rw [expOrliczSeqModular_single_zero, abs_of_pos hm0]
  have hu_mem : u ∈ expOrliczSeqModular.space :=
    expOrliczSeqModular.mem_space_of_ne_top (hu_val ▸ ENNReal.ofReal_ne_top)
  have h2u_val : expOrliczSeqModular ((2 : ℝ) • u) = ENNReal.ofReal (Real.exp (2 * m) - 1) := by
    rw [show (2 : ℝ) • u = Pi.single 0 (2 * (m : ℝ)) by
      ext n; simp only [u, Pi.smul_apply, smul_eq_mul, Pi.single_apply]; split_ifs <;> ring,
      expOrliczSeqModular_single_zero, abs_of_pos (mul_pos two_pos hm0)]
  have hle := hΔ.two_smul_le hu_mem
  rw [h2u_val, hu_val, ← ENNReal.ofReal_mul hΔ.pos.le] at hle
  have hreal : Real.exp (2 * m) - 1 ≤ τ * (Real.exp (m : ℝ) - 1) :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hΔ.pos.le (sub_nonneg.2 (Real.one_le_exp hm0.le)))).1 hle
  have hfac : Real.exp (2 * m) - 1 = (Real.exp (m : ℝ) + 1) * (Real.exp (m : ℝ) - 1) := by
    rw [two_mul, Real.exp_add]; ring
  have hle_exp : Real.exp (m : ℝ) + 1 ≤ τ :=
    le_of_mul_le_mul_right (hfac ▸ hreal) (sub_pos.2 (Real.one_lt_exp_iff.2 hm0))
  linarith [Real.add_one_le_exp (m : ℝ)]

end ExpOrliczSeqModular

/-! ### Nakano's Variable-Exponent Sequence Modular -/

section NakanoVarSeqModular

private lemma abs_pow_succ_convex (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (s t : ℝ) :
    |a * s + b * t| ^ (n + 1) ≤ a * |s| ^ (n + 1) + b * |t| ^ (n + 1) := by
  have hconv := (convexOn_pow (n + 1)).2 (Set.mem_Ici.2 (abs_nonneg s))
    (Set.mem_Ici.2 (abs_nonneg t)) ha hb hab
  simpa only [smul_eq_mul] using
    (pow_le_pow_left₀ (abs_nonneg _) (abs_lin_comb_le ha hb s t) (n + 1)).trans hconv

/-- Nakano's variable-exponent sequence modular `u ↦ ∑' n : ℕ, ENNReal.ofReal (|u n| ^ (n + 1))`
on `ℕ → ℝ`. -/
noncomputable def nakanoVarSeqModular : FunctionModular ℝ (ℕ → ℝ) where
  toFun u := ∑' n : ℕ, ENNReal.ofReal (|u n| ^ (n + 1))
  map_eq_zero_iff' u := by
    rw [tsum_eq_zero_iff]
    refine ⟨fun h ↦ funext fun n ↦ ?_, fun h n ↦ by simp [h]⟩
    have hn := ENNReal.ofReal_eq_zero.1 (h n)
    have hpow : |u n| ^ (n + 1) = 0 := le_antisymm hn (pow_nonneg (abs_nonneg _) _)
    exact abs_eq_zero.1 ((pow_eq_zero_iff (Nat.succ_ne_zero n)).1 hpow)
  map_smul_of_norm_eq_one' {α} hα u := by
    refine tsum_congr fun n ↦ ?_
    have hα' : |α| = 1 := by simpa only [Real.norm_eq_abs] using hα
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, hα', one_mul]
  map_smul_add_le' ha hb hab u v := by
    exact tsum_ofReal_smul_add_le (φ := fun n r ↦ r ^ (n + 1))
      (fun n t ↦ pow_nonneg (abs_nonneg t) (n + 1))
      (fun n {_ _} ha' hb' hab' s t ↦ abs_pow_succ_convex n ha' hb' hab' s t) ha hb hab u v

/-- Definitional unfolding of `FunctionModular.nakanoVarSeqModular` on sequences `u : ℕ → ℝ`. -/
theorem nakanoVarSeqModular_def (u : ℕ → ℝ) :
    nakanoVarSeqModular u = ∑' n : ℕ, ENNReal.ofReal (|u n| ^ (n + 1)) := rfl

@[simp, grind =] theorem nakanoVarSeqModular_apply (u : ℕ → ℝ) :
    nakanoVarSeqModular u = ∑' n : ℕ, ENNReal.ofReal (|u n| ^ (n + 1)) := rfl

/-- `nakanoVarSeqModular` is a convex function modular. -/
instance instIsConvexNakanoVarSeqModular : nakanoVarSeqModular.IsConvex where
  map_smul_add_le_convex ha hb hab u v := by
    exact tsum_ofReal_convex_le (φ := fun n r ↦ r ^ (n + 1))
      (fun n t ↦ pow_nonneg (abs_nonneg t) (n + 1))
      (fun n {_ _} ha' hb' hab' s t ↦ abs_pow_succ_convex n ha' hb' hab' s t) ha hb hab u v

private lemma nakanoVar_coord_tendsto_of_tendsto {u : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (ht : nakanoVarSeqModular.Tendsto u Filter.atTop x) (n : ℕ) :
    Filter.Tendsto (fun k ↦ u k n) Filter.atTop (𝓝 (x n)) := by
  have hlim : Filter.Tendsto (fun k ↦ nakanoVarSeqModular (u k - x)) Filter.atTop (𝓝 0) :=
    nakanoVarSeqModular.tendsto_iff.1 ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hεp : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ (n + 1)) :=
    ENNReal.ofReal_pos.2 (pow_pos hε (n + 1))
  rcases Filter.eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hεp)) with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : ENNReal.ofReal (|u k n - x n| ^ (n + 1)) ≤ nakanoVarSeqModular (u k - x) :=
    le_tsum (fun m ↦ ENNReal.ofReal (|(u k - x) m| ^ (m + 1))) n
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε (n + 1))).1 (hle.trans_lt (hK k hk))
  exact lt_of_pow_lt_pow_left₀ (n + 1) hε.le hlt

/-- `nakanoVarSeqModular` satisfies the global Fatou property on `ℕ → ℝ`. -/
theorem hasGlobalFatou_nakanoVarSeqModular : nakanoVarSeqModular.HasGlobalFatou := by
  rw [nakanoVarSeqModular.hasGlobalFatou_iff]
  intro u x ht
  have hcont : ∀ n : ℕ, Continuous fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (n + 1)) := fun n ↦
    ENNReal.continuous_ofReal.comp ((continuous_abs).pow (n + 1))
  have hcoord : ∀ n : ℕ, Filter.Tendsto (fun k ↦ ENNReal.ofReal (|u k n| ^ (n + 1)))
      Filter.atTop (𝓝 (ENNReal.ofReal (|x n| ^ (n + 1)))) :=
    fun n ↦ ((hcont n).tendsto (x n)).comp (nakanoVar_coord_tendsto_of_tendsto ht n)
  simpa only [nakanoVarSeqModular_apply] using tsum_le_liminf_tsum_of_tendsto hcoord

/-- The constant-`1` sequence has infinite `nakanoVarSeqModular` value yet belongs to
`nakanoVarSeqModular.space`, showing strictness of `C_ρ ⊊ Y_ρ`. -/
theorem nakanoVarSeqModular_const_one_eq_top :
    nakanoVarSeqModular (fun _ : ℕ ↦ (1 : ℝ)) = ⊤ := by
  simp only [nakanoVarSeqModular_apply, abs_one, one_pow, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- The constant-`1` sequence lies in `nakanoVarSeqModular.space`. -/
theorem const_one_mem_space_nakanoVarSeqModular :
    (fun _ : ℕ ↦ (1 : ℝ)) ∈ nakanoVarSeqModular.space := by
  rw [nakanoVarSeqModular.mem_space_iff_exists_smul_ne_top]
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hsum : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [show ((RCLike.ofReal (1 / 2) : ℝ) • fun _ : ℕ ↦ (1 : ℝ)) = fun _ : ℕ ↦ (1 / 2 : ℝ) by
    ext n; simp, nakanoVarSeqModular_apply]
  simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hsum.tsum_ofReal_ne_top

/-- The ambient sequence space `ℕ → ℝ` is `nakanoVarSeqModular`-complete. -/
theorem isComplete_univ_nakanoVarSeqModular : nakanoVarSeqModular.IsComplete Set.univ := by
  refine isComplete_univ_seq_of_coord nakanoVarSeqModular
    (fun n t ↦ ENNReal.ofReal (|t| ^ (n + 1))) (fun _ ↦ rfl)
    (fun n ↦ ENNReal.continuous_ofReal.comp ((continuous_abs).pow (n + 1)))
    fun u hu n ↦ ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rcases nakanoVarSeqModular.isCauchySeq_iff.1 hu (ENNReal.ofReal (ε ^ (n + 1)))
      (ENNReal.ofReal_pos.2 (pow_pos hε (n + 1))) with ⟨N, hN⟩
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  rw [Real.dist_eq]
  have hle : ENNReal.ofReal (|u m n - u k n| ^ (n + 1)) ≤ nakanoVarSeqModular (u m - u k) :=
    le_tsum (fun j ↦ ENNReal.ofReal (|(u m - u k) j| ^ (j + 1))) n
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε (n + 1))).1 (hle.trans_lt (hN k hk m hm))
  exact lt_of_pow_lt_pow_left₀ (n + 1) hε.le hlt

/-- `nakanoVarSeqModular` is a complete modular space on `nakanoVarSeqModular.space`. -/
theorem isCompleteSpace_nakanoVarSeqModular : nakanoVarSeqModular.IsCompleteSpace :=
  isCompleteSpace_of_isComplete_univ nakanoVarSeqModular isComplete_univ_nakanoVarSeqModular

private lemma nakanoVarSeqModular_single (k : ℕ) (c : ℝ) :
    nakanoVarSeqModular (Pi.single k c) = ENNReal.ofReal (|c| ^ (k + 1)) := by
  rw [nakanoVarSeqModular_apply, tsum_eq_single k]
  · simp only [Pi.single_eq_same]
  · intro n hn
    simp only [Pi.single_eq_of_ne hn, abs_zero, zero_pow (Nat.succ_ne_zero n), ENNReal.ofReal_zero]

/-- For every `k > 1` and every `τ : ℝ`, `nakanoVarSeqModular` fails the `Δ_k`-condition. -/
theorem not_hasDeltaK_nakanoVarSeqModular {k τ : ℝ} (hk : 1 < k) :
    ¬ nakanoVarSeqModular.HasDeltaK k τ := by
  intro hΔ
  have hk0 : 0 < k := zero_lt_one.trans hk
  obtain ⟨n, hn⟩ := exists_lt_of_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt hk) 1 τ
  have he_mem : Pi.single n (1 : ℝ) ∈ nakanoVarSeqModular.space :=
    nakanoVarSeqModular.mem_space_of_ne_top (by
      rw [nakanoVarSeqModular_single]; exact ENNReal.ofReal_ne_top)
  have hle := hΔ.smul_le he_mem
  rw [show (RCLike.ofReal k : ℝ) • Pi.single n (1 : ℝ) = Pi.single n k by
      ext m; simp only [RCLike.ofReal_real_eq_id, id_eq, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]; split_ifs <;> ring,
    nakanoVarSeqModular_single, nakanoVarSeqModular_single, abs_one, one_pow,
    ENNReal.ofReal_one, mul_one, abs_of_pos hk0] at hle
  have hle' : k ^ (n + 1) ≤ τ := (ENNReal.ofReal_le_ofReal_iff hΔ.pos.le).1 hle
  exact not_le_of_gt hn.2
    ((le_mul_of_one_le_right (pow_nonneg hk0.le n) hk.le).trans (pow_succ k n ▸ hle'))

/-- `nakanoVarSeqModular` fails the `Δ_2`-condition for every constant `τ : ℝ`. -/
theorem not_hasDelta2_nakanoVarSeqModular : ∀ τ : ℝ, ¬ nakanoVarSeqModular.HasDelta2 τ :=
  fun _ ↦ not_hasDeltaK_nakanoVarSeqModular one_lt_two

/-- Every basis multiple `Pi.single k (3 / 4 : ℝ)` lies in `nakanoVarSeqModular.space`. -/
theorem single_three_fourths_mem_space_nakanoVarSeqModular (k : ℕ) :
    Pi.single k (3 / 4 : ℝ) ∈ nakanoVarSeqModular.space :=
  nakanoVarSeqModular.mem_space_of_ne_top (by
    rw [nakanoVarSeqModular_single]; exact ENNReal.ofReal_ne_top)

/-- The sequence `Pi.single k (3 / 4 : ℝ)` converges to `0` with respect to
`nakanoVarSeqModular`. -/
theorem tendsto_single_three_fourths_nakanoVarSeqModular :
    nakanoVarSeqModular.Tendsto (fun k : ℕ ↦ Pi.single k (3 / 4 : ℝ)) Filter.atTop 0 := by
  rw [nakanoVarSeqModular.tendsto_iff]
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 1)))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hpow
  exact hlim.congr fun k ↦ by
    rw [sub_zero, nakanoVarSeqModular_single, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]

/-- Although `Pi.single k (3 / 4 : ℝ)` `nakanoVarSeqModular`-converges to `0`, its double
`(2 : ℝ) • Pi.single k (3 / 4 : ℝ)` fails to `nakanoVarSeqModular`-converge to `0`. -/
theorem not_tendsto_two_smul_single_three_fourths_nakanoVarSeqModular :
    ¬ nakanoVarSeqModular.Tendsto (fun k : ℕ ↦ (2 : ℝ) • Pi.single k (3 / 4 : ℝ))
      Filter.atTop 0 := by
  rw [nakanoVarSeqModular.tendsto_iff]
  intro hlim
  refine one_ne_zero (le_bot_iff.1 (ge_of_tendsto' hlim fun k ↦ ?_))
  rw [show (2 : ℝ) • Pi.single k (3 / 4 : ℝ) - 0 = Pi.single k (3 / 2 : ℝ) by
      ext n; simp only [sub_zero, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> norm_num,
    nakanoVarSeqModular_single, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := k + 1))

/-- The interlaced sequence `(-1)^m * (3 / 4) * e^{(m / 2)}` lies in `nakanoVarSeqModular.space`
and `nakanoVarSeqModular`-converges to `0` without being `nakanoVarSeqModular`-Cauchy. -/
theorem exists_mem_space_tendsto_zero_not_isCauchySeq_nakanoVarSeqModular :
    ∃ v : ℕ → ℕ → ℝ, (∀ m, v m ∈ nakanoVarSeqModular.space) ∧
      nakanoVarSeqModular.Tendsto v Filter.atTop 0 ∧ ¬ nakanoVarSeqModular.IsCauchySeq v := by
  let v : ℕ → ℕ → ℝ := fun m ↦
    if Even m then Pi.single (m / 2) (3 / 4 : ℝ) else -Pi.single (m / 2) (3 / 4 : ℝ)
  refine ⟨v, fun m ↦ ?_, ?_, ?_⟩
  · by_cases hm : Even m <;>
      simp only [v, hm, ↓reduceIte, single_three_fourths_mem_space_nakanoVarSeqModular,
        nakanoVarSeqModular.space.neg_mem]
  · rw [nakanoVarSeqModular.tendsto_iff]
    have hsub : ∀ m, nakanoVarSeqModular (v m - 0) =
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (m / 2 + 1)) := fun m ↦ by
      rw [sub_zero]
      by_cases hm : Even m <;>
        simp only [v, hm, ↓reduceIte, nakanoVarSeqModular.map_neg, nakanoVarSeqModular_single,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have hdiv : Filter.Tendsto (fun m : ℕ ↦ m / 2 + 1) Filter.atTop Filter.atTop :=
      tendsto_atTop_atTop.2 fun N ↦ ⟨2 * N, fun m hm ↦ by omega⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).comp hdiv
    have hlim : Filter.Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((3 / 4 : ℝ) ^ (m / 2 + 1)))
        Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hpow
    exact hlim.congr fun m ↦ (hsub m).symm
  · intro hc
    rcases nakanoVarSeqModular.isCauchySeq_iff.1 hc 1 one_pos with ⟨N, hN⟩
    have hdiff := hN (2 * N + 1) (by omega) (2 * N) (by omega)
    have hval : v (2 * N) - v (2 * N + 1) = Pi.single N (3 / 2 : ℝ) := by
      simp only [v, even_two_mul N, Nat.not_even_bit1, ↓reduceIte, Nat.mul_div_right N two_pos,
        show (2 * N + 1) / 2 = N by omega, sub_neg_eq_add]
      ext j; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
    rw [hval, nakanoVarSeqModular_single, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hdiff
    exact not_lt_of_ge (by simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := N + 1))) hdiff

end NakanoVarSeqModular

/-! ### Piecewise Jump Modular Failing the Fatou Property -/

section JumpModular

private noncomputable def jumpVal (u : ℝ) : ℝ :=
  if |u| < 1 then |u| else 2 * |u|

private lemma jumpVal_nonneg (u : ℝ) : 0 ≤ jumpVal u := by
  dsimp only [jumpVal]; split_ifs <;> positivity

private lemma abs_le_jumpVal (u : ℝ) : |u| ≤ jumpVal u := by
  dsimp only [jumpVal]; split_ifs with h
  · exact le_rfl
  · linarith [abs_nonneg u]

private lemma jumpVal_le_two_abs (u : ℝ) : jumpVal u ≤ 2 * |u| := by
  dsimp only [jumpVal]; split_ifs with h
  · linarith [abs_nonneg u]
  · exact le_rfl

private lemma jumpVal_eq_zero_iff (u : ℝ) : jumpVal u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ abs_eq_zero.1 (le_antisymm ((abs_le_jumpVal u).trans_eq h) (abs_nonneg u)),
    fun h ↦ by simp [jumpVal, h]⟩

private lemma jumpVal_smul_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℝ) :
    jumpVal (a * u + b * v) ≤ jumpVal u + jumpVal v := by
  have htri : |a * u + b * v| ≤ a * |u| + b * |v| := abs_lin_comb_le ha hb u v
  by_cases hlt : |a * u + b * v| < 1
  · calc
      jumpVal (a * u + b * v) = |a * u + b * v| := ite_eq_left hlt
      _ ≤ a * |u| + b * |v| := htri
      _ ≤ 1 * |u| + 1 * |v| := by gcongr <;> linarith
      _ = |u| + |v| := by ring
      _ ≤ jumpVal u + jumpVal v := add_le_add (abs_le_jumpVal u) (abs_le_jumpVal v)
  · have hmax : a * |u| + b * |v| ≤ max |u| |v| := by
      calc
        a * |u| + b * |v| ≤ a * max |u| |v| + b * max |u| |v| := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = (a + b) * max |u| |v| := by ring
        _ = max |u| |v| := by rw [hab, one_mul]
    have hmax_ge : 1 ≤ max |u| |v| := (not_lt.1 hlt).trans (htri.trans hmax)
    have h2 : jumpVal (a * u + b * v) ≤ 2 * max |u| |v| := by
      rw [jumpVal, ite_eq_right hlt]
      exact mul_le_mul_of_nonneg_left (htri.trans hmax) zero_le_two
    rcases le_total |u| |v| with huv | hvu
    · have hv_eq : jumpVal v = 2 * max |u| |v| := by
        rw [jumpVal, ite_eq_right (not_lt.2 ((max_eq_right huv) ▸ hmax_ge)), max_eq_right huv]
      linarith [jumpVal_nonneg u]
    · have hu_eq : jumpVal u = 2 * max |u| |v| := by
        rw [jumpVal, ite_eq_right (not_lt.2 ((max_eq_left hvu) ▸ hmax_ge)), max_eq_left hvu]
      linarith [jumpVal_nonneg v]

/-- Jump-discontinuous real modular `u ↦ ENNReal.ofReal (if |u| < 1 then |u| else 2 * |u|)` on
`ℝ`, which satisfies `Δ_2` and completeness while failing convexity and the Fatou property. -/
noncomputable def jumpModular : FunctionModular ℝ ℝ :=
  ofRealFun (fun u : ℝ ↦ if |u| < 1 then |u| else 2 * |u|)
    (fun u ↦ by exact jumpVal_nonneg u)
    (fun u ↦ by exact jumpVal_eq_zero_iff u)
    (fun {α} hα u ↦ by
      have hα' : |α| = 1 := by simpa only [Real.norm_eq_abs] using hα
      rw [smul_eq_mul, abs_mul, hα', one_mul])
    (fun {a b} ha hb hab u v ↦ by
      have h := jumpVal_smul_add_le ha hb hab u v
      dsimp only [jumpVal] at h
      simpa only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul] using h)

/-- Definitional unfolding of `FunctionModular.jumpModular` on real numbers `u : ℝ`. -/
theorem jumpModular_def (u : ℝ) :
    jumpModular u = ENNReal.ofReal (if |u| < 1 then |u| else 2 * |u|) := rfl

@[simp, grind =] theorem jumpModular_apply (u : ℝ) :
    jumpModular u = ENNReal.ofReal (if |u| < 1 then |u| else 2 * |u|) := rfl

/-- Lower linear bound `ENNReal.ofReal |u| ≤ jumpModular u`. -/
theorem abs_le_jumpModular (u : ℝ) : ENNReal.ofReal |u| ≤ jumpModular u := by
  rw [jumpModular_apply]; exact ENNReal.ofReal_le_ofReal (abs_le_jumpVal u)

/-- Upper linear bound `jumpModular u ≤ ENNReal.ofReal (2 * |u|)`. -/
theorem jumpModular_le_two_abs (u : ℝ) : jumpModular u ≤ ENNReal.ofReal (2 * |u|) := by
  rw [jumpModular_apply]; exact ENNReal.ofReal_le_ofReal (jumpVal_le_two_abs u)

/-- `jumpModular` takes only finite values (`≠ ⊤`). -/
theorem jumpModular_ne_top (u : ℝ) : jumpModular u ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- `jumpModular` is not a convex modular (`jumpModular 1 = 2 > 7 / 4`). -/
theorem not_isConvex_jumpModular : ¬ jumpModular.IsConvex := by
  intro hconv
  have hle := hconv.map_smul_add_le_convex (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    (1 / 2 : ℝ) (3 / 2 : ℝ)
  rw [show (RCLike.ofReal (1 / 2) : ℝ) • (1 / 2 : ℝ) +
      (RCLike.ofReal (1 / 2) : ℝ) • (3 / 2 : ℝ) = 1 by
      simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]; norm_num,
    jumpModular_apply, jumpModular_apply, jumpModular_apply,
    show (if |(1 : ℝ)| < 1 then |(1 : ℝ)| else 2 * |(1 : ℝ)|) = 2 by norm_num,
    show (if |(1 / 2 : ℝ)| < 1 then |(1 / 2 : ℝ)| else 2 * |(1 / 2 : ℝ)|) = 1 / 2 by norm_num,
    show (if |(3 / 2 : ℝ)| < 1 then |(3 / 2 : ℝ)| else 2 * |(3 / 2 : ℝ)|) = 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hle
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hle
  norm_num at hreal

/-- The modular vector space of `jumpModular` is the whole space `⊤`. -/
@[simp] theorem space_jumpModular : jumpModular.space = ⊤ := by
  refine eq_top_iff.2 fun u _ ↦ jumpModular.mem_space_iff.2 ?_
  have hcont : Continuous fun c : ℝ ↦ ENNReal.ofReal (2 * |c| * |u|) :=
    ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_abs).mul continuous_const)
  have hlim : Filter.Tendsto (fun c : ℝ ↦ ENNReal.ofReal (2 * |c| * |u|)) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero, mul_zero, zero_mul, ENNReal.ofReal_zero] using hcont.tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
    fun c ↦ (jumpModular_le_two_abs (c • u)).trans_eq ?_
  rw [smul_eq_mul, abs_mul, mul_assoc]

/-- Modular convergence for `jumpModular` coincides with Euclidean convergence on `ℝ`. -/
theorem tendsto_jumpModular_iff {ι : Type*} {u : ι → ℝ} {l : Filter ι} {x : ℝ} :
    jumpModular.Tendsto u l x ↔ Filter.Tendsto u l (𝓝 x) := by
  rw [jumpModular.tendsto_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
      fun i ↦ abs_le_jumpModular (u i - x)
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero,
      Real.norm_eq_abs] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
  · have hcont : Continuous fun t : ℝ ↦ ENNReal.ofReal (2 * t) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id')
    have h2 : Filter.Tendsto (fun i ↦ ENNReal.ofReal (2 * |u i - x|)) l (𝓝 0) := by
      simpa only [Function.comp_def, Real.norm_eq_abs, mul_zero, ENNReal.ofReal_zero] using
        (hcont.tendsto 0).comp h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le)
      fun i ↦ jumpModular_le_two_abs (u i - x)

/-- Modular Cauchy sequences for `jumpModular` coincide with Euclidean Cauchy sequences on `ℝ`. -/
theorem isCauchySeq_jumpModular_iff {u : ℕ → ℝ} :
    jumpModular.IsCauchySeq u ↔ CauchySeq u := by
  rw [jumpModular.isCauchySeq_iff, Metric.cauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1
        ((abs_le_jumpModular (u m - u n)).trans_lt (hN n hn m hm))⟩
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ _ _ ↦ ENNReal.ofReal_lt_top⟩
    · rcases h (ε.toReal / 2) (half_pos (ENNReal.toReal_pos hε.ne' htop)) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist : |u n - u m| < ε.toReal / 2 := by simpa only [Real.dist_eq] using hN n hn m hm
      rw [← ENNReal.ofReal_toReal htop]
      exact (jumpModular_le_two_abs (u n - u m)).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' htop)).2 (by linarith))

/-- `jumpModular` is a complete modular space on `ℝ`. -/
theorem isCompleteSpace_jumpModular : jumpModular.IsCompleteSpace := by
  rw [jumpModular.isCompleteSpace_def, jumpModular.isComplete_iff]
  intro u _ hc
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (isCauchySeq_jumpModular_iff.1 hc)
  exact ⟨x, by simp, tendsto_jumpModular_iff.2 hx⟩

/-- `jumpModular` satisfies the `Δ_2`-condition with constant `4`. -/
theorem hasDelta2_jumpModular : jumpModular.HasDelta2 4 := by
  rw [jumpModular.hasDelta2_iff]
  refine ⟨by norm_num, fun u _ ↦ ?_⟩
  calc
    jumpModular ((2 : ℝ) • u) ≤ ENNReal.ofReal (2 * |(2 : ℝ) • u|) :=
      jumpModular_le_two_abs ((2 : ℝ) • u)
    _ = ENNReal.ofReal 4 * ENNReal.ofReal |u| := by
      rw [smul_eq_mul, abs_mul, abs_of_pos two_pos, ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    _ ≤ ENNReal.ofReal 4 * jumpModular u := mul_le_mul_right (abs_le_jumpModular u) _

/-- `4` is the sharp `Δ_2`-constant for `jumpModular`. -/
theorem le_of_hasDelta2_jumpModular {τ : ℝ} (hΔ : jumpModular.HasDelta2 τ) : 4 ≤ τ := by
  have hle := hΔ.two_real_smul_le (u := (1 / 2 : ℝ)) (by simp)
  rw [show jumpModular ((2 : ℝ) • (1 / 2 : ℝ)) = ENNReal.ofReal 2 by
      rw [smul_eq_mul, jumpModular_apply]; norm_num,
    show jumpModular (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2) by rw [jumpModular_apply]; norm_num,
    ← ENNReal.ofReal_mul hΔ.pos.le] at hle
  linarith [(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΔ.pos.le (by norm_num))).1 hle]

/-- `jumpModular` fails the Fatou property on `jumpModular.space = ⊤`. -/
theorem not_hasFatouProperty_jumpModular : ¬ jumpModular.HasFatouProperty := by
  intro hF
  let u : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 1) := by
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [u, sub_zero] using tendsto_const_nhds.sub hdiv
  have hbound : ∀ n : ℕ, jumpModular (u n) ≤ 1 := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (one_div_pos.2 hn_pos)
    have hnonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
      have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
        (div_le_one hn_pos).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have habs : |u n| < 1 := by simpa only [u, abs_of_nonneg hnonneg] using hlt1
    rw [jumpModular_apply, ite_eq_left habs, abs_of_nonneg hnonneg]
    exact ENNReal.ofReal_le_one.2 hlt1.le
  have hle : jumpModular (1 : ℝ) ≤ 1 :=
    hF.le_of_eventually_le (fun _ ↦ by simp) (by simp)
      (tendsto_jumpModular_iff.2 hu_tendsto) (.of_forall hbound)
  rw [show jumpModular (1 : ℝ) = 2 by rw [jumpModular_apply]; norm_num] at hle
  exact absurd hle (by norm_num)

/-- `jumpModular` fails the global Fatou property on `ℝ`. -/
theorem not_hasGlobalFatou_jumpModular : ¬ jumpModular.HasGlobalFatou :=
  fun h ↦ not_hasFatouProperty_jumpModular h.hasFatouProperty

end JumpModular

end FunctionModular
