/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.OrliczFunction
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Musielak–Orlicz Modular Sequence Spaces, Luxemburg Norm, and Schauder Basis

Musielak–Orlicz modular sequence spaces over an arbitrary index type `ι` and scalar field `𝕜`
with `[RCLike 𝕜]` (`ℝ` or `ℂ`), parameterized by a family `Φ : ι → OrliczFun`.

## Main definitions

* `PaperLib.MusielakOrliczSeq.seqModular`, `PaperLib.MusielakOrliczSeq.modularSeqClass`: sequence
  modular `∑' m, ENNReal.ofReal (Φ m ‖p m‖)` and modular class `c_Φ`.
* `PaperLib.MusielakOrliczSeq.MemLargeModularSeq`, `PaperLib.MusielakOrliczSeq.luxemburgNorm`,
  `PaperLib.MusielakOrliczSeq.LargeModularSeq`,
  `PaperLib.MusielakOrliczSeq.largeModularSeqSubmodule`: Luxemburg gauge norm and large modular
  sequence Banach space `ℓ_Φ`.
* `PaperLib.MusielakOrliczSeq.MemSmallModularSeq`, `PaperLib.MusielakOrliczSeq.SmallModularSeq`,
  `PaperLib.MusielakOrliczSeq.smallModularSeqSubmodule`,
  `PaperLib.MusielakOrliczSeq.SmallModularSeq.toLarge`,
  `PaperLib.MusielakOrliczSeq.SmallModularSeq.toLargeLI`: small modular sequence Banach space `h_Φ`
  and its isometric embedding into `ℓ_Φ`.
* `PaperLib.MusielakOrliczSeq.SmallModularSeq.single`,
  `PaperLib.MusielakOrliczSeq.SmallModularSeq.coordCLM`,
  `PaperLib.MusielakOrliczSeq.SmallModularSeq.unconditionalBasis`: canonical unit vectors,
  continuous coordinate functionals, and unconditional Schauder basis of `h_Φ`.

## Main results

* `PaperLib.MusielakOrliczSeq.seqModular_lt_top_iff`,
  `PaperLib.MusielakOrliczSeq.seqModular_le_one_iff`,
  `PaperLib.MusielakOrliczSeq.smul_add_smul_mem_modularSeqClass`,
  `PaperLib.MusielakOrliczSeq.convex_modularSeqClass`: monotonicity, convexity, balancedness, and
  summability characterizations of `seqModular` and `modularSeqClass`.
* `PaperLib.MusielakOrliczSeq.luxemburgNorm_le_iff`,
  `PaperLib.MusielakOrliczSeq.LargeModularSeq.norm_le_iff_seqModular_le_one`,
  `PaperLib.MusielakOrliczSeq.span_modularSeqClass_eq_largeModularSeqSubmodule`: Banach space
  completeness of `ℓ_Φ`, Luxemburg unit-ball characterization, and
  `Submodule.span 𝕜 (modularSeqClass Φ 𝕜) = largeModularSeqSubmodule Φ 𝕜`.
* `PaperLib.MusielakOrliczSeq.SmallModularSeq.isClosed_range_toLarge`,
  `PaperLib.MusielakOrliczSeq.le_smallModularSeqSubmodule_of_subset_modularSeqClass`: closedness
  and completeness of `h_Φ ⊆ ℓ_Φ` and maximality inside `modularSeqClass Φ 𝕜`.
* `PaperLib.MusielakOrliczSeq.SmallModularSeq.norm_single`,
  `PaperLib.MusielakOrliczSeq.SmallModularSeq.norm_sub_proj_le_of_tail_le_one`: exact basis norm
  `‖single m‖ = ((Φ m).inv 1)⁻¹` and tail projection bounds.
* `PaperLib.MusielakOrliczSeq.luxemburgNorm_weighted_power`,
  `PaperLib.MusielakOrliczSeq.luxemburgNorm_weighted_power_rpow`: weighted `ℓ^α` Luxemburg norm
  formulas (`1 ≤ α`, `μ m > 0`).

## References

* [J. Musielak, *Orlicz Spaces and Modular Spaces*, Springer, 1983, doi:10.1007/bfb0072210]
* [J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  doi:10.1007/978-3-642-66557-8]
* [J. Y. T. Woo, *On modular sequence spaces*, Studia Mathematica 48 (1973), no. 3, 271–289,
  doi:10.4064/sm-48-3-271-289]
* [A. Kamińska, *Uniform rotundity of Musielak-Orlicz sequence spaces*, Journal of Approximation
  Theory 47 (1986), no. 4, 302–322, doi:10.1016/0021-9045(86)90020-1]
* [M. Denker and H. Hudzik, *Uniformly non-l n (1) Musielak-Orlicz sequence spaces*, Proceedings
  Mathematical Sciences 101 (1991), no. 2, 71–86, doi:10.1007/bf02868018]
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace PaperLib.MusielakOrliczSeq

/-! ### Sequence Modular and Modular Sequence Class -/

section Modular

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- The extended Musielak–Orlicz sequence modular `∑' m, ENNReal.ofReal (Φ m ‖p m‖)`. -/
@[expose]
def seqModular (Φ : ι → OrliczFun) (p : ι → 𝕜) : ℝ≥0∞ := ∑' m, ENNReal.ofReal (Φ m ‖p m‖)

/-- Definitional unfolding of `PaperLib.MusielakOrliczSeq.seqModular`. -/
theorem seqModular_def (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    seqModular Φ p = ∑' m, ENNReal.ofReal (Φ m ‖p m‖) := rfl

@[simp] theorem seqModular_zero (Φ : ι → OrliczFun) : seqModular Φ (0 : ι → 𝕜) = 0 := by
  simp [seqModular_def]

@[simp] theorem seqModular_neg (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    seqModular Φ (-p) = seqModular Φ p := by simp [seqModular_def]

/-- `seqModular Φ p` is finite iff `m ↦ Φ m ‖p m‖` is summable in `ℝ`. -/
theorem seqModular_lt_top_iff (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    seqModular Φ p < ∞ ↔ Summable fun m ↦ Φ m ‖p m‖ := by
  rw [seqModular_def]
  exact ⟨fun h ↦ (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h.ne)).congr
    fun m ↦ Real.coe_toNNReal _ ((Φ m).nonneg (norm_nonneg _)), Summable.tsum_ofReal_lt_top⟩

/-- For summable `m ↦ Φ m ‖p m‖`, `seqModular Φ p` equals `ENNReal.ofReal` of its real sum. -/
theorem seqModular_eq_ofReal_tsum {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (h : Summable fun m ↦ Φ m ‖p m‖) : seqModular Φ p = ENNReal.ofReal (∑' m, Φ m ‖p m‖) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (Φ m).nonneg (norm_nonneg _)) h).symm

/-- `seqModular Φ p ≤ 1` iff `m ↦ Φ m ‖p m‖` is summable with sum at most `1`. -/
theorem seqModular_le_one_iff (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    seqModular Φ p ≤ 1 ↔ Summable (fun m ↦ Φ m ‖p m‖) ∧ ∑' m, Φ m ‖p m‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hsum, hle⟩ ↦ by
    rw [seqModular_eq_ofReal_tsum hsum, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle⟩
  have hsum := (seqModular_lt_top_iff Φ p).1 (h.trans_lt ENNReal.one_lt_top)
  rw [seqModular_eq_ofReal_tsum hsum, ← ENNReal.ofReal_one] at h
  exact ⟨hsum, (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h⟩

/-- Coordinatewise norm domination implies monotonicity of `seqModular`. -/
theorem seqModular_mono {Φ : ι → OrliczFun} {p q : ι → 𝕜} (h : ∀ m, ‖p m‖ ≤ ‖q m‖) :
    seqModular Φ p ≤ seqModular Φ q :=
  tsum_le_tsum fun m ↦
    ENNReal.ofReal_le_ofReal <| (Φ m).monotoneOn (norm_nonneg _) (norm_nonneg _) (h m)

private lemma real_smul_eq_ofReal_smul (a : ℝ) (p : ι → 𝕜) :
    (fun m ↦ a • p m) = (RCLike.ofReal a : 𝕜) • p := by
  ext m; simp [RCLike.real_smul_eq_coe_mul]

private lemma orliczFun_balanced_convex (Φ : OrliczFun) {a b x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Φ (a * x + b * y) ≤ a * Φ x + b * Φ y := by
  set s : ℝ := a + b
  rcases eq_or_lt_of_le (add_nonneg ha hb : 0 ≤ s) with hs0 | hspos
  · simp [le_antisymm (by linarith) ha, le_antisymm (by linarith) hb]
  · have hcancel : ∀ u v : ℝ, s * ((a / s) * u + (b / s) * v) = a * u + b * v := fun u v ↦ by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hspos.ne',
        mul_div_cancel₀ _ hspos.ne']
    rw [← hcancel x y]
    exact (Φ.map_mul_le hspos.le hab (by positivity)).trans <|
      (mul_le_mul_of_nonneg_left (Φ.convex_comb_le (div_nonneg ha hspos.le)
        (div_nonneg hb hspos.le) (by rw [← add_div, div_self hspos.ne']) hx hy) hspos.le).trans_eq
        (hcancel (Φ x) (Φ y))

private lemma seqModular_smul_add_smul_le (Φ : ι → OrliczFun) {a b : 𝕜}
    (hab : ‖a‖ + ‖b‖ ≤ 1) (p q : ι → 𝕜) :
    seqModular Φ (a • p + b • q) ≤
      ENNReal.ofReal ‖a‖ * seqModular Φ p + ENNReal.ofReal ‖b‖ * seqModular Φ q := by
  rw [seqModular_def, seqModular_def, seqModular_def,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun m ↦ ?_
  have h1 := (Φ m).monotoneOn (norm_nonneg _)
    (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (by simpa only [Pi.add_apply, Pi.smul_apply, norm_smul]
      using norm_add_le (a • p m) (b • q m))
  have h2 := orliczFun_balanced_convex (Φ m) (norm_nonneg a) (norm_nonneg b) hab
    (norm_nonneg (p m)) (norm_nonneg (q m))
  exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg (norm_nonneg a) ((Φ m).nonneg (norm_nonneg _)))
        (mul_nonneg (norm_nonneg b) ((Φ m).nonneg (norm_nonneg _))),
      ENNReal.ofReal_mul (norm_nonneg a), ENNReal.ofReal_mul (norm_nonneg b)])

private lemma seqModular_real_convex_le (Φ : ι → OrliczFun) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (p q : ι → 𝕜) :
    seqModular Φ (a • p + b • q) ≤
      ENNReal.ofReal a * seqModular Φ p + ENNReal.ofReal b * seqModular Φ q := by
  change seqModular Φ ((fun m ↦ a • p m) + (fun m ↦ b • q m)) ≤ _
  rw [real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul]
  have hnorm : ‖(RCLike.ofReal a : 𝕜)‖ + ‖(RCLike.ofReal b : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb, hab]
  simpa [RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb] using
    seqModular_smul_add_smul_le Φ hnorm p q

/-- Midpoint convexity of `seqModular`:
`seqModular Φ ((2⁻¹ : ℝ) • (p + q)) ≤ (seqModular Φ p + seqModular Φ q) / 2`. -/
theorem seqModular_add_le_half (Φ : ι → OrliczFun) (p q : ι → 𝕜) :
    seqModular Φ ((2⁻¹ : ℝ) • (p + q)) ≤ (seqModular Φ p + seqModular Φ q) / 2 := by
  rw [smul_add]
  refine (seqModular_real_convex_le Φ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
    (by norm_num) p q).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, div_eq_mul_inv, add_mul,
    mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_comm _ (2 : ℝ≥0∞)⁻¹]

/-- Star-shaped scaling: for `‖c‖ ≤ 1`,
`seqModular Φ (c • p) ≤ ENNReal.ofReal ‖c‖ * seqModular Φ p`. -/
theorem seqModular_smul_le (Φ : ι → OrliczFun) {c : 𝕜} (hc : ‖c‖ ≤ 1) (p : ι → 𝕜) :
    seqModular Φ (c • p) ≤ ENNReal.ofReal ‖c‖ * seqModular Φ p := by
  simpa using seqModular_smul_add_smul_le Φ (a := c) (b := (0 : 𝕜)) (by simpa using hc) p 0

private lemma norm_inv_real_smul {ρ : ℝ} (hρ : 0 < ρ) (x : 𝕜) : ‖(ρ⁻¹ : ℝ) • x‖ = ‖x‖ / ρ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_eq_div]

private lemma seqModular_inv_smul_anti (Φ : ι → OrliczFun) (p : ι → 𝕜)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h : ρ₁ ≤ ρ₂) :
    seqModular Φ (fun m ↦ (ρ₂⁻¹ : ℝ) • p m) ≤ seqModular Φ (fun m ↦ (ρ₁⁻¹ : ℝ) • p m) :=
  seqModular_mono fun m ↦ by
    rw [norm_inv_real_smul (hρ₁.trans_le h), norm_inv_real_smul hρ₁]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hρ₁ h

private lemma seqModular_inv_smul_eq (Φ : ι → OrliczFun) {c : 𝕜} (hc : c ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ) (p : ι → 𝕜) :
    seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • (c • p) m) =
      seqModular Φ (fun m ↦ ((ρ / ‖c‖)⁻¹ : ℝ) • p m) := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine le_antisymm (seqModular_mono fun m ↦ ?_) (seqModular_mono fun m ↦ ?_) <;>
    (rw [norm_inv_real_smul hρ, norm_inv_real_smul (div_pos hρ hcpos), Pi.smul_apply, norm_smul];
      exact le_of_eq (by field_simp [hcpos.ne', hρ.ne']))

private lemma tsum_ofReal_le_one_of_tendsto {Φ : ι → OrliczFun}
    {f : ℕ → ι → ℝ} {g : ι → ℝ} (hf0 : ∀ n m, 0 ≤ f n m) (hg0 : ∀ m, 0 ≤ g m)
    (htend : ∀ m, Tendsto (fun n ↦ f n m) atTop (𝓝 (g m)))
    (hle : ∀ᶠ n in atTop, ∑' m, ENNReal.ofReal (Φ m (f n m)) ≤ 1) :
    ∑' m, ENNReal.ofReal (Φ m (g m)) ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun A ↦ ?_
  have htend_sum :
      Tendsto (fun n ↦ ∑ m ∈ A, Φ m (f n m)) atTop (𝓝 (∑ m ∈ A, Φ m (g m))) := by
    classical
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((Φ a).continuousOn (g a) (hg0 a)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend a)
          (Eventually.of_forall fun n ↦ hf0 n a))).add ih
  have hle_ev : ∀ᶠ n in atTop, ∑ m ∈ A, Φ m (f n m) ≤ 1 := by
    filter_upwards [hle] with n hn
    have hfin := (sum_le_tsum (f := fun m ↦ ENNReal.ofReal (Φ m (f n m))) A).trans hn
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (Φ m).nonneg (hf0 n m)),
      ← ENNReal.ofReal_one] at hfin
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hfin
  simpa only [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (Φ m).nonneg (hg0 m)),
    ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (le_of_tendsto htend_sum hle_ev)

end Modular

section ModularClass

variable {ι : Type*}

/-- The modular sequence class `c_Φ = {p : ι → 𝕜 | seqModular Φ p < ∞}`. -/
@[expose]
def modularSeqClass (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜] : Set (ι → 𝕜) :=
  {p | seqModular Φ p < ∞}

variable {𝕜 : Type*} [RCLike 𝕜]

@[simp, grind =] theorem mem_modularSeqClass_iff (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    p ∈ modularSeqClass Φ 𝕜 ↔ seqModular Φ p < ∞ := Iff.rfl

/-- Membership in `modularSeqClass Φ 𝕜` iff `m ↦ Φ m ‖p m‖` is summable. -/
theorem mem_modularSeqClass_iff_summable (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    p ∈ modularSeqClass Φ 𝕜 ↔ Summable fun m ↦ Φ m ‖p m‖ := seqModular_lt_top_iff Φ p

/-- The zero sequence belongs to `modularSeqClass Φ 𝕜`. -/
theorem zero_mem_modularSeqClass (Φ : ι → OrliczFun) :
    (0 : ι → 𝕜) ∈ modularSeqClass Φ 𝕜 := by simp [mem_modularSeqClass_iff]

/-- Balanced convexity of `modularSeqClass Φ 𝕜`: if `‖a‖ + ‖b‖ ≤ 1`, then `a • p + b • q ∈ c_Φ`. -/
theorem smul_add_smul_mem_modularSeqClass {Φ : ι → OrliczFun} {a b : 𝕜}
    (hab : ‖a‖ + ‖b‖ ≤ 1) {p q : ι → 𝕜}
    (hp : p ∈ modularSeqClass Φ 𝕜) (hq : q ∈ modularSeqClass Φ 𝕜) :
    a • p + b • q ∈ modularSeqClass Φ 𝕜 :=
  (seqModular_smul_add_smul_le Φ hab p q).trans_lt <| ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq⟩

/-- `modularSeqClass Φ 𝕜` is a convex subset of `ι → 𝕜` over `ℝ`. -/
theorem convex_modularSeqClass (Φ : ι → OrliczFun) : Convex ℝ (modularSeqClass Φ 𝕜) := by
  intro p hp q hq a b ha hb hab
  change (fun m ↦ a • p m) + (fun m ↦ b • q m) ∈ modularSeqClass Φ 𝕜
  rw [real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul]
  exact smul_add_smul_mem_modularSeqClass
    (by rw [RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg ha, abs_of_nonneg hb, hab]) hp hq

end ModularClass

/-! ### Luxemburg Gauge Norm and Large Modular Sequence Space -/

section LuxemburgNorm

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Membership predicate for the large Musielak–Orlicz sequence space `ℓ_Φ`. -/
@[expose]
def MemLargeModularSeq (Φ : ι → OrliczFun) (p : ι → 𝕜) : Prop :=
  ∃ ρ > (0 : ℝ), seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) < ∞

/-- Definitional unfolding of `MemLargeModularSeq`. -/
theorem memLargeModularSeq_iff (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    MemLargeModularSeq Φ p ↔
      ∃ ρ > (0 : ℝ), seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) < ∞ := Iff.rfl

/-- Summability characterization of `MemLargeModularSeq`. -/
theorem memLargeModularSeq_iff_summable (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    MemLargeModularSeq Φ p ↔ ∃ ρ > (0 : ℝ), Summable fun m ↦ Φ m (‖p m‖ / ρ) :=
  exists_congr fun ρ ↦ and_congr_right fun hρ ↦ by
    rw [seqModular_lt_top_iff]; simp only [norm_inv_real_smul hρ]

/-- Characterization of `MemLargeModularSeq` via a scaling with modular at most `1`. -/
theorem memLargeModularSeq_iff_exists_le_one (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    MemLargeModularSeq Φ p ↔
      ∃ ρ > (0 : ℝ), seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1 := by
  refine ⟨?_, fun ⟨ρ, hρ, hle⟩ ↦ ⟨ρ, hρ, hle.trans_lt ENNReal.one_lt_top⟩⟩
  rintro ⟨ρ₀, hρ₀, hfin⟩
  set M : ℝ := (seqModular Φ (fun m ↦ (ρ₀⁻¹ : ℝ) • p m)).toReal
  set c : ℝ := max 1 M
  have hc0 : 0 < c := zero_lt_one.trans_le (le_max_left 1 M)
  refine ⟨c * ρ₀, mul_pos hc0 hρ₀, ?_⟩
  rw [show (fun m ↦ ((c * ρ₀)⁻¹ : ℝ) • p m) =
      (RCLike.ofReal c⁻¹ : 𝕜) • (fun m ↦ (ρ₀⁻¹ : ℝ) • p m) by
    ext m; rw [Pi.smul_apply, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, mul_inv, mul_smul]]
  have hnorm : ‖(RCLike.ofReal c⁻¹ : 𝕜)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hc0.le)]
    exact inv_le_one_of_one_le₀ (le_max_left 1 M)
  refine (seqModular_smul_le Φ hnorm _).trans ?_
  rw [RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.2 hc0.le), ← ENNReal.ofReal_toReal hfin.ne,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    ((inv_mul_le_iff₀ hc0).2 ((le_max_right 1 M).trans_eq (mul_one c).symm))

/-- The Luxemburg gauge norm `inf {ρ > 0 | seqModular Φ (ρ⁻¹ • p) ≤ 1}` on `ι → 𝕜`. -/
@[expose]
def luxemburgNorm (Φ : ι → OrliczFun) (p : ι → 𝕜) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1}

/-- Definitional unfolding of `PaperLib.MusielakOrliczSeq.luxemburgNorm`. -/
theorem luxemburgNorm_def (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    luxemburgNorm Φ p =
      sInf {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1} := rfl

/-- `luxemburgNorm Φ p` is always nonnegative. -/
theorem luxemburgNorm_nonneg (Φ : ι → OrliczFun) (p : ι → 𝕜) : 0 ≤ luxemburgNorm Φ p :=
  Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any `ρ > 0` with `seqModular Φ (ρ⁻¹ • p) ≤ 1` bounds `luxemburgNorm Φ p` above. -/
theorem luxemburgNorm_le_of_seqModular_le_one {Φ : ι → OrliczFun} {p : ι → 𝕜} {ρ : ℝ}
    (hρ : 0 < ρ) (h : seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1) : luxemburgNorm Φ p ≤ ρ :=
  csInf_le ⟨0, fun _ h' ↦ h'.1.le⟩ ⟨hρ, h⟩

@[simp] theorem luxemburgNorm_zero (Φ : ι → OrliczFun) : luxemburgNorm Φ (0 : ι → 𝕜) = 0 :=
  le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    rw [zero_add]; exact luxemburgNorm_le_of_seqModular_le_one hε (by simp [seqModular_def]))
    (luxemburgNorm_nonneg Φ 0)

/-- Attainment of the Luxemburg unit-ball inequality when `luxemburgNorm Φ p > 0`. -/
theorem seqModular_div_luxemburgNorm_le_one {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hpos : 0 < luxemburgNorm Φ p) :
    seqModular Φ (fun m ↦ ((luxemburgNorm Φ p)⁻¹ : ℝ) • p m) ≤ 1 := by
  set S : Set ℝ := {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1}
  set L : ℝ := luxemburgNorm Φ p
  have hSne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hpos.ne' (by simp [L, luxemburgNorm_def, S, h])
  have hρn : ∀ n : ℕ, 0 < L + (1 : ℝ) / ((n : ℝ) + 1) := fun _ ↦ add_pos hpos (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ L + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := L)).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [seqModular_def]; simp_rw [norm_inv_real_smul hpos]
  refine tsum_ofReal_le_one_of_tendsto
    (f := fun n m ↦ ‖p m‖ / (L + (1 : ℝ) / ((n : ℝ) + 1))) (g := fun m ↦ ‖p m‖ / L)
    (fun n _ ↦ div_nonneg (norm_nonneg _) (hρn n).le) (fun _ ↦ div_nonneg (norm_nonneg _) hpos.le)
    (fun _ ↦ tendsto_const_nhds.div htend hpos.ne') (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨ρ', hρ'S, hρ'lt⟩ := exists_lt_of_csInf_lt hSne
    (lt_add_of_pos_right L (by positivity) : L < L + 1 / ((n : ℝ) + 1))
  simpa only [seqModular_def, norm_inv_real_smul (hρn n)] using
    (seqModular_inv_smul_anti Φ p hρ'S.1 hρ'lt.le).trans hρ'S.2

/-- Equivalence between `luxemburgNorm Φ p ≤ κ` and `seqModular Φ (κ⁻¹ • p) ≤ 1`. -/
theorem luxemburgNorm_le_iff {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) {κ : ℝ} (hκ : 0 < κ) :
    luxemburgNorm Φ p ≤ κ ↔ seqModular Φ (fun m ↦ (κ⁻¹ : ℝ) • p m) ≤ 1 := by
  refine ⟨fun hle ↦ ?_, luxemburgNorm_le_of_seqModular_le_one hκ⟩
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg Φ p) with h0 | hpos
  · obtain ⟨ρ, hρ, hmod⟩ := (memLargeModularSeq_iff_exists_le_one Φ p).1 hp
    set S : Set ℝ := {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1}
    obtain ⟨ρ', hρ'S, hρ'lt⟩ := exists_lt_of_csInf_lt (⟨ρ, hρ, hmod⟩ : S.Nonempty)
      (by rw [← luxemburgNorm_def, ← h0]; exact hκ : sInf S < κ)
    exact (seqModular_inv_smul_anti Φ p hρ'S.1 hρ'lt.le).trans hρ'S.2
  · exact (seqModular_inv_smul_anti Φ p hpos hle).trans (seqModular_div_luxemburgNorm_le_one hpos)

/-- Coordinate bound: `‖p m‖ ≤ (Φ m).inv 1 * luxemburgNorm Φ p` on `ℓ_Φ`. -/
theorem norm_coord_le_inv_one_mul_luxemburgNorm {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) (m : ι) : ‖p m‖ ≤ (Φ m).inv 1 * luxemburgNorm Φ p := by
  have hinv_pos : 0 < (Φ m).inv 1 := (Φ m).inv_pos_of_pos zero_lt_one
  obtain ⟨ρ₀, hρ₀, hmod₀⟩ := (memLargeModularSeq_iff_exists_le_one Φ p).1 hp
  have hlb : ‖p m‖ / (Φ m).inv 1 ≤ luxemburgNorm Φ p := by
    rw [luxemburgNorm_def]
    refine le_csInf ⟨ρ₀, hρ₀, hmod₀⟩ fun ρ ⟨hρpos, hρmod⟩ ↦ ?_
    have hm : ENNReal.ofReal (Φ m (‖p m‖ / ρ)) ≤ ENNReal.ofReal 1 := by
      simpa only [norm_inv_real_smul hρpos, ENNReal.ofReal_one] using
        (le_tsum (f := fun k ↦ ENNReal.ofReal (Φ k ‖(ρ⁻¹ : ℝ) • p k‖)) m).trans hρmod
    have hdiv := ((Φ m).le_inv_iff zero_le_one (div_nonneg (norm_nonneg _) hρpos.le)).2
      ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hm)
    exact (div_le_iff₀ hinv_pos).2 (by linarith [(div_le_iff₀ hρpos).1 hdiv])
  linarith [(div_le_iff₀ hinv_pos).1 hlb]

/-- Definiteness of `luxemburgNorm` on `ℓ_Φ`: `luxemburgNorm Φ p = 0 ↔ p = 0`. -/
theorem luxemburgNorm_eq_zero_iff {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) : luxemburgNorm Φ p = 0 ↔ p = 0 :=
  ⟨fun h0 ↦ funext fun m ↦ norm_le_zero_iff.1 <| by
    have h := norm_coord_le_inv_one_mul_luxemburgNorm hp m; rwa [h0, mul_zero] at h,
    fun h ↦ by simp [h]⟩

/-- Unit-ball modular dominance: if `p ∈ ℓ_Φ` and `luxemburgNorm Φ p ≤ 1`, then
`seqModular Φ p ≤ ENNReal.ofReal (luxemburgNorm Φ p)`. -/
theorem seqModular_le_luxemburgNorm {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) (hle : luxemburgNorm Φ p ≤ 1) :
    seqModular Φ p ≤ ENNReal.ofReal (luxemburgNorm Φ p) := by
  rcases eq_or_lt_of_le (luxemburgNorm_nonneg Φ p) with h0 | hpos
  · simp [(luxemburgNorm_eq_zero_iff hp).1 h0.symm]
  · set L : ℝ := luxemburgNorm Φ p
    have hnormL : ‖(RCLike.ofReal L : 𝕜)‖ ≤ 1 := by
      rwa [RCLike.norm_ofReal, abs_of_nonneg hpos.le]
    rw [show p = (RCLike.ofReal L : 𝕜) • (fun m ↦ (L⁻¹ : ℝ) • p m) by
      ext m; simp only [Pi.smul_apply, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, smul_smul,
        mul_inv_cancel₀ hpos.ne', one_smul]]
    refine (seqModular_smul_le Φ hnormL _).trans ?_
    rw [RCLike.norm_ofReal, abs_of_nonneg hpos.le]
    exact (mul_le_mul_of_nonneg_left (seqModular_div_luxemburgNorm_le_one hpos) zero_le).trans_eq
      (mul_one _)

/-- Absolute homogeneity: `luxemburgNorm Φ (c • p) = ‖c‖ * luxemburgNorm Φ p`. -/
theorem luxemburgNorm_smul (Φ : ι → OrliczFun) (c : 𝕜) (p : ι → 𝕜) :
    luxemburgNorm Φ (c • p) = ‖c‖ * luxemburgNorm Φ p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    set Sp : Set ℝ := {ρ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1}
    set Scp : Set ℝ := {ρ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • (c • p) m) ≤ 1}
    have hset : Scp = ‖c‖ • Sp := by
      ext ρ; simp only [Scp, Sp, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hρ, hmod⟩ ↦ ⟨ρ / ‖c‖, ⟨div_pos hρ hcpos,
        (seqModular_inv_smul_eq Φ hc hρ p).symm.trans_le hmod⟩, mul_div_cancel₀ ρ hcpos.ne'⟩,
        fun ⟨ρ', ⟨hρ', hmod⟩, hEq⟩ ↦ ?_⟩
      subst hEq
      refine ⟨mul_pos hcpos hρ', (seqModular_inv_smul_eq Φ hc (mul_pos hcpos hρ') p).trans_le ?_⟩
      rwa [mul_div_cancel_left₀ ρ' hcpos.ne']
    rw [luxemburgNorm_def, luxemburgNorm_def]
    change sInf Scp = ‖c‖ * sInf Sp
    rw [hset, Real.sInf_smul_of_nonneg hcpos.le, smul_eq_mul]

private lemma seqModular_add_div_le_one {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hp : seqModular Φ (fun m ↦ (ρ₁⁻¹ : ℝ) • p m) ≤ 1)
    (hq : seqModular Φ (fun m ↦ (ρ₂⁻¹ : ℝ) • q m) ≤ 1) :
    seqModular Φ (fun m ↦ ((ρ₁ + ρ₂)⁻¹ : ℝ) • (p + q) m) ≤ 1 := by
  have hsum : 0 < ρ₁ + ρ₂ := add_pos hρ₁ hρ₂
  have hab : ρ₁ / (ρ₁ + ρ₂) + ρ₂ / (ρ₁ + ρ₂) = 1 := by rw [← add_div, div_self hsum.ne']
  rw [show (fun m ↦ ((ρ₁ + ρ₂)⁻¹ : ℝ) • (p + q) m) =
      (ρ₁ / (ρ₁ + ρ₂)) • (fun m ↦ (ρ₁⁻¹ : ℝ) • p m) +
        (ρ₂ / (ρ₁ + ρ₂)) • (fun m ↦ (ρ₂⁻¹ : ℝ) • q m) by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_smul, smul_add, div_mul_eq_mul_div,
      mul_inv_cancel₀ hρ₁.ne', mul_inv_cancel₀ hρ₂.ne', one_div]]
  refine (seqModular_real_convex_le Φ (div_nonneg hρ₁.le hsum.le)
    (div_nonneg hρ₂.le hsum.le) hab _ _).trans <|
    (add_le_add (mul_le_mul_of_nonneg_left hp zero_le)
      (mul_le_mul_of_nonneg_left hq zero_le)).trans_eq ?_
  rw [mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg hρ₁.le hsum.le)
    (div_nonneg hρ₂.le hsum.le), hab, ENNReal.ofReal_one]

/-- Triangle inequality for `luxemburgNorm` on the large modular sequence space. -/
theorem luxemburgNorm_add_le {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) (hq : MemLargeModularSeq Φ q) :
    luxemburgNorm Φ (p + q) ≤ luxemburgNorm Φ p + luxemburgNorm Φ q := by
  obtain ⟨ρ₁, hρ₁, hmod₁⟩ := (memLargeModularSeq_iff_exists_le_one Φ p).1 hp
  obtain ⟨ρ₂, hρ₂, hmod₂⟩ := (memLargeModularSeq_iff_exists_le_one Φ q).1 hq
  have h1 : ∀ r₂ ∈ {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • q m) ≤ 1},
      luxemburgNorm Φ (p + q) - r₂ ≤ luxemburgNorm Φ p := fun r₂ hr₂ ↦ by
    rw [luxemburgNorm_def]
    exact le_csInf ⟨ρ₁, hρ₁, hmod₁⟩ fun r₁ hr₁ ↦ sub_le_iff_le_add.2 <|
      luxemburgNorm_le_of_seqModular_le_one (add_pos hr₁.1 hr₂.1)
        (seqModular_add_div_le_one hr₁.1 hr₂.1 hr₁.2 hr₂.2)
  have h2 : luxemburgNorm Φ (p + q) - luxemburgNorm Φ p ≤ luxemburgNorm Φ q := by
    rw [luxemburgNorm_def]
    exact le_csInf ⟨ρ₂, hρ₂, hmod₂⟩ fun r₂ hr₂ ↦ sub_le_comm.1 (h1 r₂ hr₂)
  linarith

/-- Closure of `MemLargeModularSeq` under zero. -/
theorem MemLargeModularSeq.zero (Φ : ι → OrliczFun) : MemLargeModularSeq Φ (0 : ι → 𝕜) :=
  ⟨1, zero_lt_one, by simp [seqModular_def]⟩

/-- Closure of `MemLargeModularSeq` under addition. -/
theorem MemLargeModularSeq.add {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) (hq : MemLargeModularSeq Φ q) :
    MemLargeModularSeq Φ (p + q) := by
  obtain ⟨ρ₁, hρ₁, hmod₁⟩ := (memLargeModularSeq_iff_exists_le_one Φ p).1 hp
  obtain ⟨ρ₂, hρ₂, hmod₂⟩ := (memLargeModularSeq_iff_exists_le_one Φ q).1 hq
  exact (memLargeModularSeq_iff_exists_le_one Φ (p + q)).2
    ⟨ρ₁ + ρ₂, add_pos hρ₁ hρ₂, seqModular_add_div_le_one hρ₁ hρ₂ hmod₁ hmod₂⟩

/-- Closure of `MemLargeModularSeq` under negation. -/
theorem MemLargeModularSeq.neg {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) : MemLargeModularSeq Φ (-p) := by
  obtain ⟨ρ, hρ, hmod⟩ := hp
  refine ⟨ρ, hρ, ?_⟩
  rwa [show (fun m ↦ (ρ⁻¹ : ℝ) • (-p) m) = -(fun m ↦ (ρ⁻¹ : ℝ) • p m) by ext m; simp,
    seqModular_neg]

/-- Closure of `MemLargeModularSeq` under subtraction. -/
theorem MemLargeModularSeq.sub {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    (hp : MemLargeModularSeq Φ p) (hq : MemLargeModularSeq Φ q) :
    MemLargeModularSeq Φ (p - q) := by simpa only [sub_eq_add_neg] using hp.add hq.neg

/-- Closure of `MemLargeModularSeq` under scalar multiplication. -/
theorem MemLargeModularSeq.smul {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (c : 𝕜) (hp : MemLargeModularSeq Φ p) : MemLargeModularSeq Φ (c • p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemLargeModularSeq.zero (𝕜 := 𝕜) Φ
  · obtain ⟨ρ, hρ, hmod⟩ := hp
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    refine ⟨‖c‖ * ρ, mul_pos hcpos hρ, ?_⟩
    rwa [seqModular_inv_smul_eq Φ hc (mul_pos hcpos hρ) p, mul_div_cancel_left₀ ρ hcpos.ne']

end LuxemburgNorm

/-! ### Large Musielak–Orlicz Sequence Space `LargeModularSeq` -/

section LargeSpace

variable {ι : Type*}

/-- The large Musielak–Orlicz modular sequence space `ℓ_Φ(ι, 𝕜)` with Luxemburg norm. -/
@[ext]
structure LargeModularSeq (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying sequence `ι → 𝕜`. -/
  toFun : ι → 𝕜
  /-- Membership in the large Musielak–Orlicz sequence space. -/
  mem' : MemLargeModularSeq Φ toFun

namespace LargeModularSeq

variable {𝕜 : Type*} [RCLike 𝕜] {Φ : ι → OrliczFun}

instance : FunLike (LargeModularSeq Φ 𝕜) ι 𝕜 where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

@[simp] theorem coe_mk (p : ι → 𝕜) (hp : MemLargeModularSeq Φ p) (m : ι) :
    (⟨p, hp⟩ : LargeModularSeq Φ 𝕜) m = p m := rfl

/-- Every element of `LargeModularSeq Φ 𝕜` satisfies `MemLargeModularSeq`. -/
theorem memLargeModularSeq (p : LargeModularSeq Φ 𝕜) : MemLargeModularSeq Φ p := p.mem'

instance : Zero (LargeModularSeq Φ 𝕜) := ⟨⟨0, MemLargeModularSeq.zero Φ⟩⟩

instance : Add (LargeModularSeq Φ 𝕜) := ⟨fun p q ↦ ⟨p + q, p.mem'.add q.mem'⟩⟩

instance : Neg (LargeModularSeq Φ 𝕜) := ⟨fun p ↦ ⟨-p, p.mem'.neg⟩⟩

instance : Sub (LargeModularSeq Φ 𝕜) := ⟨fun p q ↦ ⟨p - q, p.mem'.sub q.mem'⟩⟩

instance : SMul 𝕜 (LargeModularSeq Φ 𝕜) := ⟨fun c p ↦ ⟨c • ⇑p, p.mem'.smul c⟩⟩

instance : AddCommGroup (LargeModularSeq Φ 𝕜) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext m; exact add_assoc _ _ _
  zero_add _ := by ext m; exact zero_add _
  add_zero _ := by ext m; exact add_zero _
  neg_add_cancel _ := by ext m; exact neg_add_cancel _
  add_comm _ _ := by ext m; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext m; exact sub_eq_add_neg _ _

instance : Module 𝕜 (LargeModularSeq Φ 𝕜) :=
  DFunLike.coe_injective.module 𝕜
    ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem coe_zero (m : ι) : (0 : LargeModularSeq Φ 𝕜) m = 0 := rfl

@[simp] theorem coe_add (p q : LargeModularSeq Φ 𝕜) (m : ι) : (p + q) m = p m + q m := rfl

@[simp] theorem coe_neg (p : LargeModularSeq Φ 𝕜) (m : ι) : (-p) m = -(p m) := rfl

@[simp] theorem coe_sub (p q : LargeModularSeq Φ 𝕜) (m : ι) : (p - q) m = p m - q m := rfl

@[simp] theorem coe_smul (c : 𝕜) (p : LargeModularSeq Φ 𝕜) (m : ι) : (c • p) m = c * p m := rfl

@[simp] theorem coe_sum {α : Type*} (s : Finset α) (f : α → LargeModularSeq Φ 𝕜) (m : ι) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
  map_sum (⟨⟨fun p : LargeModularSeq Φ 𝕜 ↦ p m, rfl⟩, fun _ _ ↦ rfl⟩ :
    LargeModularSeq Φ 𝕜 →+ 𝕜) f s

/-- `NormedAddCommGroup` structure on `LargeModularSeq Φ 𝕜` via the Luxemburg norm. -/
instance : NormedAddCommGroup (LargeModularSeq Φ 𝕜) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun p ↦ luxemburgNorm Φ p
      map_zero' := luxemburgNorm_zero Φ
      add_le' := fun p q ↦ luxemburgNorm_add_le p.mem' q.mem'
      neg' := fun p ↦ by
        rw [show ⇑(-p) = (-1 : 𝕜) • (⇑p : ι → 𝕜) by ext m; simp, luxemburgNorm_smul]; simp
      eq_zero_of_map_eq_zero' := fun p hp ↦
        DFunLike.ext p 0 fun m ↦ congr_fun ((luxemburgNorm_eq_zero_iff p.mem').1 hp) m }

/-- Definitional formula for the norm on `LargeModularSeq Φ 𝕜`. -/
theorem norm_def (p : LargeModularSeq Φ 𝕜) : ‖p‖ = luxemburgNorm Φ p := rfl

/-- `NormedSpace 𝕜` structure on `LargeModularSeq Φ 𝕜`. -/
instance : NormedSpace 𝕜 (LargeModularSeq Φ 𝕜) where
  norm_smul_le c p := by rw [norm_def, norm_def]; exact (luxemburgNorm_smul Φ c p).le

/-- Norm-modular equivalence on `LargeModularSeq Φ 𝕜`: for `κ > 0`,
`‖p‖ ≤ κ ↔ seqModular Φ (κ⁻¹ • p) ≤ 1`. -/
theorem norm_le_iff_seqModular_le_one {κ : ℝ} (hκ : 0 < κ) (p : LargeModularSeq Φ 𝕜) :
    ‖p‖ ≤ κ ↔ seqModular Φ (fun m ↦ (κ⁻¹ : ℝ) • p m) ≤ 1 := luxemburgNorm_le_iff p.mem' hκ

/-- Unit-sphere modular bound for nonzero `p : LargeModularSeq Φ 𝕜`. -/
theorem seqModular_div_norm_le_one {p : LargeModularSeq Φ 𝕜} (hp : p ≠ 0) :
    seqModular Φ (fun m ↦ (‖p‖⁻¹ : ℝ) • p m) ≤ 1 :=
  seqModular_div_luxemburgNorm_le_one (norm_pos_iff.2 hp)

/-- Unit-ball modular dominance: if `‖p‖ ≤ 1`, `seqModular Φ p ≤ ENNReal.ofReal ‖p‖`. -/
theorem seqModular_le_norm {p : LargeModularSeq Φ 𝕜} (hp : ‖p‖ ≤ 1) :
    seqModular Φ p ≤ ENNReal.ofReal ‖p‖ := seqModular_le_luxemburgNorm p.mem' hp

/-- Coordinate evaluation bound: `‖p m‖ ≤ (Φ m).inv 1 * ‖p‖`. -/
theorem norm_apply_le_inv_one_mul_norm (p : LargeModularSeq Φ 𝕜) (m : ι) :
    ‖p m‖ ≤ (Φ m).inv 1 * ‖p‖ := norm_coord_le_inv_one_mul_luxemburgNorm p.mem' m

private lemma cauchySeq_apply {u : ℕ → LargeModularSeq Φ 𝕜} (hu : CauchySeq u) (m : ι) :
    CauchySeq fun n ↦ u n m := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  have hinv_pos : 0 < (Φ m).inv 1 := (Φ m).inv_pos_of_pos zero_lt_one
  obtain ⟨N, hN⟩ := hu (ε / (Φ m).inv 1) (div_pos hε hinv_pos)
  refine ⟨N, fun n hn k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hdist : ‖u n - u k‖ < ε / (Φ m).inv 1 := by simpa only [dist_eq_norm] using hN n hn k hk
  have hcoord : ‖u n m - u k m‖ ≤ (Φ m).inv 1 * ‖u n - u k‖ := by
    simpa only [coe_sub] using norm_apply_le_inv_one_mul_norm (u n - u k) m
  exact hcoord.trans_lt <|
    (mul_lt_mul_of_pos_left hdist hinv_pos).trans_eq (mul_div_cancel₀ ε hinv_pos.ne')

private lemma seqModular_sub_lim_le_one {u : ℕ → LargeModularSeq Φ 𝕜} (hu : CauchySeq u)
    {q : ι → 𝕜} (hq : ∀ m, Tendsto (fun n ↦ u n m) atTop (𝓝 (q m))) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, seqModular Φ (fun m ↦ (ε⁻¹ : ℝ) • (u n m - q m)) ≤ 1 := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [seqModular_def]; simp_rw [norm_inv_real_smul hε]
  refine tsum_ofReal_le_one_of_tendsto (f := fun k m ↦ ‖u n m - u k m‖ / ε)
    (g := fun m ↦ ‖u n m - q m‖ / ε) (fun _ _ ↦ div_nonneg (norm_nonneg _) hε.le)
    (fun _ ↦ div_nonneg (norm_nonneg _) hε.le)
    (fun m ↦ ((tendsto_const_nhds.sub (hq m)).norm).div_const ε) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmod := (norm_le_iff_seqModular_le_one hε (u n - u k)).1
    (by simpa only [dist_eq_norm] using (hN n hn k hk).le)
  rw [seqModular_def] at hmod; simpa only [coe_sub, norm_inv_real_smul hε] using hmod

/-- Completeness of the large Musielak–Orlicz sequence space `LargeModularSeq Φ 𝕜`. -/
instance : CompleteSpace (LargeModularSeq Φ 𝕜) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlim : ∀ m : ι, ∃ x : 𝕜, Tendsto (fun n ↦ u n m) atTop (𝓝 x) :=
    fun m ↦ cauchySeq_tendsto_of_complete (cauchySeq_apply hu m)
  let q : ι → 𝕜 := fun m ↦ (hlim m).choose
  have hq : ∀ m : ι, Tendsto (fun n ↦ u n m) atTop (𝓝 (q m)) := fun m ↦ (hlim m).choose_spec
  obtain ⟨N₁, hN₁⟩ := seqModular_sub_lim_le_one hu hq zero_lt_one
  have hq_mem : MemLargeModularSeq Φ q := by
    have hsub := (memLargeModularSeq_iff_exists_le_one Φ (fun m ↦ u N₁ m - q m)).2
      ⟨1, zero_lt_one, hN₁ N₁ le_rfl⟩
    rw [show q = ⇑(u N₁) - (fun m ↦ u N₁ m - q m) by ext m; simp]
    exact (u N₁).mem'.sub hsub
  let qlim : LargeModularSeq Φ 𝕜 := ⟨q, hq_mem⟩
  refine ⟨qlim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := seqModular_sub_lim_le_one hu hq (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact ((norm_le_iff_seqModular_le_one (half_pos hε) (u n - qlim)).2
    (by simpa only [coe_sub, qlim, coe_mk] using hN n hn)).trans_lt (half_lt_self hε)

end LargeModularSeq

/-- The large Musielak–Orlicz sequence space viewed as a `𝕜`-submodule of `ι → 𝕜`. -/
@[expose]
def largeModularSeqSubmodule (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (ι → 𝕜) where
  carrier := {p | MemLargeModularSeq Φ p}
  add_mem' hp hq := hp.add hq
  zero_mem' := MemLargeModularSeq.zero Φ
  smul_mem' c _ hp := hp.smul c

@[simp, grind =] theorem mem_largeModularSeqSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    p ∈ largeModularSeqSubmodule Φ 𝕜 ↔ MemLargeModularSeq Φ p := Iff.rfl

/-- The `𝕜`-linear span of `modularSeqClass Φ 𝕜` is `largeModularSeqSubmodule Φ 𝕜`. -/
theorem span_modularSeqClass_eq_largeModularSeqSubmodule (Φ : ι → OrliczFun) (𝕜 : Type*)
    [RCLike 𝕜] : Submodule.span 𝕜 (modularSeqClass Φ 𝕜) = largeModularSeqSubmodule Φ 𝕜 := by
  refine le_antisymm (Submodule.span_le.2 fun p hp ↦ ⟨1, zero_lt_one, by simpa using hp⟩) ?_
  intro p ⟨ρ, hρ, hmod⟩
  set q : ι → 𝕜 := (RCLike.ofReal ρ⁻¹ : 𝕜) • p
  have hq_mem : q ∈ modularSeqClass Φ 𝕜 := by
    rwa [mem_modularSeqClass_iff, show q = fun m ↦ (ρ⁻¹ : ℝ) • p m from
      (real_smul_eq_ofReal_smul ρ⁻¹ p).symm]
  rw [show p = (RCLike.ofReal ρ : 𝕜) • q by
    ext m; simp only [q, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hρ.ne', map_one, one_mul]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hq_mem)

end LargeSpace

/-! ### Small Modular Sequence Space `SmallModularSeq` and Unconditional Schauder Basis -/

section SmallPred

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Membership predicate for the small Musielak–Orlicz sequence space `h_Φ`. -/
@[expose]
def MemSmallModularSeq (Φ : ι → OrliczFun) (p : ι → 𝕜) : Prop :=
  ∀ ρ > (0 : ℝ), seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) < ∞

/-- Definitional unfolding of `MemSmallModularSeq`. -/
theorem memSmallModularSeq_iff (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    MemSmallModularSeq Φ p ↔
      ∀ ρ > (0 : ℝ), seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) < ∞ := Iff.rfl

/-- Summability characterization of `MemSmallModularSeq`. -/
theorem memSmallModularSeq_iff_summable (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    MemSmallModularSeq Φ p ↔ ∀ ρ > (0 : ℝ), Summable fun m ↦ Φ m (‖p m‖ / ρ) :=
  forall_congr' fun ρ ↦ imp_congr_right fun hρ ↦ by
    rw [seqModular_lt_top_iff]; simp only [norm_inv_real_smul hρ]

/-- Every element of `h_Φ` belongs to `modularSeqClass Φ 𝕜`. -/
theorem MemSmallModularSeq.mem_modularSeqClass {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemSmallModularSeq Φ p) : p ∈ modularSeqClass Φ 𝕜 := by
  simpa [mem_modularSeqClass_iff] using hp 1 zero_lt_one

/-- Every element of `h_Φ` belongs to `ℓ_Φ`. -/
theorem MemSmallModularSeq.memLargeModularSeq {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemSmallModularSeq Φ p) : MemLargeModularSeq Φ p := ⟨1, zero_lt_one, hp 1 zero_lt_one⟩

/-- Closure of `MemSmallModularSeq` under zero. -/
theorem MemSmallModularSeq.zero (Φ : ι → OrliczFun) : MemSmallModularSeq Φ (0 : ι → 𝕜) :=
  fun _ _ ↦ by simp [seqModular_def]

/-- Closure of `MemSmallModularSeq` under addition. -/
theorem MemSmallModularSeq.add {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    (hp : MemSmallModularSeq Φ p) (hq : MemSmallModularSeq Φ q) :
    MemSmallModularSeq Φ (p + q) := by
  intro ρ hρ
  rw [show (fun m ↦ (ρ⁻¹ : ℝ) • (p + q) m) =
      (2⁻¹ : ℝ) • ((fun m ↦ ((ρ / 2)⁻¹ : ℝ) • p m) + (fun m ↦ ((ρ / 2)⁻¹ : ℝ) • q m)) by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_smul, inv_div]
    rw [show (2⁻¹ : ℝ) * (2 / ρ) = ρ⁻¹ by ring]]
  exact (seqModular_add_le_half Φ _ _).trans_lt <| ENNReal.div_lt_top
    (ENNReal.add_lt_top.2 ⟨hp (ρ / 2) (half_pos hρ), hq (ρ / 2) (half_pos hρ)⟩).ne (by norm_num)

/-- Closure of `MemSmallModularSeq` under negation. -/
theorem MemSmallModularSeq.neg {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (hp : MemSmallModularSeq Φ p) : MemSmallModularSeq Φ (-p) := fun ρ hρ ↦ by
  rw [show (fun m ↦ (ρ⁻¹ : ℝ) • (-p) m) = -(fun m ↦ (ρ⁻¹ : ℝ) • p m) by ext m; simp,
    seqModular_neg]
  exact hp ρ hρ

/-- Closure of `MemSmallModularSeq` under subtraction. -/
theorem MemSmallModularSeq.sub {Φ : ι → OrliczFun} {p q : ι → 𝕜}
    (hp : MemSmallModularSeq Φ p) (hq : MemSmallModularSeq Φ q) :
    MemSmallModularSeq Φ (p - q) := by simpa only [sub_eq_add_neg] using hp.add hq.neg

/-- Closure of `MemSmallModularSeq` under scalar multiplication. -/
theorem MemSmallModularSeq.smul {Φ : ι → OrliczFun} {p : ι → 𝕜}
    (c : 𝕜) (hp : MemSmallModularSeq Φ p) : MemSmallModularSeq Φ (c • p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using MemSmallModularSeq.zero (𝕜 := 𝕜) Φ
  · intro ρ hρ; rw [seqModular_inv_smul_eq Φ hc hρ p]
    exact hp (ρ / ‖c‖) (div_pos hρ (norm_pos_iff.2 hc))

end SmallPred

section SmallSpace

variable {ι : Type*}

/-- The small Musielak–Orlicz modular sequence space `h_Φ(ι, 𝕜)` with Luxemburg norm. -/
@[ext]
structure SmallModularSeq (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying sequence `ι → 𝕜`. -/
  toFun : ι → 𝕜
  /-- Membership in the small Musielak–Orlicz sequence space. -/
  mem' : MemSmallModularSeq Φ toFun

namespace SmallModularSeq

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {Φ : ι → OrliczFun}

instance : FunLike (SmallModularSeq Φ 𝕜) ι 𝕜 where
  coe p := p.toFun
  coe_injective p q h := by cases p; cases q; congr

@[simp] theorem coe_mk (p : ι → 𝕜) (hp : MemSmallModularSeq Φ p) (m : ι) :
    (⟨p, hp⟩ : SmallModularSeq Φ 𝕜) m = p m := rfl

/-- Every element of `SmallModularSeq Φ 𝕜` satisfies `MemSmallModularSeq`. -/
theorem memSmallModularSeq (p : SmallModularSeq Φ 𝕜) : MemSmallModularSeq Φ p := p.mem'

instance : Zero (SmallModularSeq Φ 𝕜) := ⟨⟨0, MemSmallModularSeq.zero Φ⟩⟩

instance : Add (SmallModularSeq Φ 𝕜) := ⟨fun p q ↦ ⟨p + q, p.mem'.add q.mem'⟩⟩

instance : Neg (SmallModularSeq Φ 𝕜) := ⟨fun p ↦ ⟨-p, p.mem'.neg⟩⟩

instance : Sub (SmallModularSeq Φ 𝕜) := ⟨fun p q ↦ ⟨p - q, p.mem'.sub q.mem'⟩⟩

instance : SMul 𝕜 (SmallModularSeq Φ 𝕜) := ⟨fun c p ↦ ⟨c • ⇑p, p.mem'.smul c⟩⟩

instance : AddCommGroup (SmallModularSeq Φ 𝕜) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext m; exact add_assoc _ _ _
  zero_add _ := by ext m; exact zero_add _
  add_zero _ := by ext m; exact add_zero _
  neg_add_cancel _ := by ext m; exact neg_add_cancel _
  add_comm _ _ := by ext m; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext m; exact sub_eq_add_neg _ _

instance : Module 𝕜 (SmallModularSeq Φ 𝕜) :=
  DFunLike.coe_injective.module 𝕜
    ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] theorem coe_zero (m : ι) : (0 : SmallModularSeq Φ 𝕜) m = 0 := rfl

@[simp] theorem coe_add (p q : SmallModularSeq Φ 𝕜) (m : ι) : (p + q) m = p m + q m := rfl

@[simp] theorem coe_neg (p : SmallModularSeq Φ 𝕜) (m : ι) : (-p) m = -(p m) := rfl

@[simp] theorem coe_sub (p q : SmallModularSeq Φ 𝕜) (m : ι) : (p - q) m = p m - q m := rfl

@[simp] theorem coe_smul (c : 𝕜) (p : SmallModularSeq Φ 𝕜) (m : ι) : (c • p) m = c * p m := rfl

@[simp] theorem coe_sum {α : Type*} (s : Finset α) (f : α → SmallModularSeq Φ 𝕜) (m : ι) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m :=
  map_sum (⟨⟨fun p : SmallModularSeq Φ 𝕜 ↦ p m, rfl⟩, fun _ _ ↦ rfl⟩ :
    SmallModularSeq Φ 𝕜 →+ 𝕜) f s

/-- `NormedAddCommGroup` structure on `SmallModularSeq Φ 𝕜` via the Luxemburg norm. -/
instance : NormedAddCommGroup (SmallModularSeq Φ 𝕜) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := fun p ↦ luxemburgNorm Φ p
      map_zero' := luxemburgNorm_zero Φ
      add_le' := fun p q ↦
        luxemburgNorm_add_le p.mem'.memLargeModularSeq q.mem'.memLargeModularSeq
      neg' := fun p ↦ by
        rw [show ⇑(-p) = (-1 : 𝕜) • (⇑p : ι → 𝕜) by ext m; simp, luxemburgNorm_smul]; simp
      eq_zero_of_map_eq_zero' := fun p hp ↦ DFunLike.ext p 0 fun m ↦
        congr_fun ((luxemburgNorm_eq_zero_iff p.mem'.memLargeModularSeq).1 hp) m }

/-- Definitional formula for the norm on `SmallModularSeq Φ 𝕜`. -/
theorem norm_def (p : SmallModularSeq Φ 𝕜) : ‖p‖ = luxemburgNorm Φ p := rfl

/-- `NormedSpace 𝕜` structure on `SmallModularSeq Φ 𝕜`. -/
instance : NormedSpace 𝕜 (SmallModularSeq Φ 𝕜) where
  norm_smul_le c p := by rw [norm_def, norm_def]; exact (luxemburgNorm_smul Φ c p).le

/-- Norm-modular equivalence on `SmallModularSeq Φ 𝕜`: for `κ > 0`,
`‖p‖ ≤ κ ↔ seqModular Φ (κ⁻¹ • p) ≤ 1`. -/
theorem norm_le_iff_seqModular_le_one {κ : ℝ} (hκ : 0 < κ) (p : SmallModularSeq Φ 𝕜) :
    ‖p‖ ≤ κ ↔ seqModular Φ (fun m ↦ (κ⁻¹ : ℝ) • p m) ≤ 1 :=
  luxemburgNorm_le_iff p.mem'.memLargeModularSeq hκ

/-- Canonical inclusion of `SmallModularSeq Φ 𝕜` into `LargeModularSeq Φ 𝕜`. -/
@[expose]
def toLarge (p : SmallModularSeq Φ 𝕜) : LargeModularSeq Φ 𝕜 := ⟨p, p.mem'.memLargeModularSeq⟩

@[simp] theorem toLarge_apply (p : SmallModularSeq Φ 𝕜) (m : ι) : p.toLarge m = p m := rfl

/-- Canonical linear isometry `SmallModularSeq Φ 𝕜 →ₗᵢ[𝕜] LargeModularSeq Φ 𝕜`. -/
@[expose]
def toLargeLI : SmallModularSeq Φ 𝕜 →ₗᵢ[𝕜] LargeModularSeq Φ 𝕜 where
  toFun := toLarge
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem toLargeLI_apply (p : SmallModularSeq Φ 𝕜) : toLargeLI p = p.toLarge := rfl

/-- The image of `SmallModularSeq Φ 𝕜` in `LargeModularSeq Φ 𝕜` is closed. -/
theorem isClosed_range_toLarge :
    IsClosed (Set.range (SmallModularSeq.toLarge (Φ := Φ) (𝕜 := 𝕜))) := by
  rw [← closure_subset_iff_isClosed]
  intro q hq
  refine ⟨⟨q, fun ρ hρ ↦ ?_⟩, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, hdist⟩ := Metric.mem_closure_iff.1 hq (ρ / 2) (half_pos hρ)
  have hdiff := (LargeModularSeq.norm_le_iff_seqModular_le_one (half_pos hρ) (q - p.toLarge)).1
    (dist_eq_norm q p.toLarge ▸ hdist.le)
  rw [show (fun m ↦ (ρ⁻¹ : ℝ) • q m) =
      (2⁻¹ : ℝ) • ((fun m ↦ ((ρ / 2)⁻¹ : ℝ) • (q - p.toLarge) m) +
        (fun m ↦ ((ρ / 2)⁻¹ : ℝ) • p m)) by
    ext m; simp only [Pi.add_apply, Pi.smul_apply, LargeModularSeq.coe_sub, toLarge_apply,
      smul_add, smul_smul, inv_div]
    rw [show (2⁻¹ : ℝ) * (2 / ρ) = ρ⁻¹ by ring, ← smul_add, sub_add_cancel]]
  exact (seqModular_add_le_half Φ _ _).trans_lt <| ENNReal.div_lt_top (ENNReal.add_lt_top.2
    ⟨hdiff.trans_lt ENNReal.one_lt_top, p.mem' (ρ / 2) (half_pos hρ)⟩).ne (by norm_num)

/-- Completeness of the small Musielak–Orlicz sequence space `SmallModularSeq Φ 𝕜`. -/
instance : CompleteSpace (SmallModularSeq Φ 𝕜) :=
  (completeSpace_iff_isComplete_range
    (toLargeLI (Φ := Φ) (𝕜 := 𝕜)).isometry.isUniformInducing).2 isClosed_range_toLarge.isComplete

end Basic

/-! ### Canonical Unit Vectors and Unconditional Schauder Basis -/

section Basis

variable (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜]

/-- The `m`-th canonical unit vector in `SmallModularSeq Φ 𝕜`. -/
@[expose]
def single (m : ι) : SmallModularSeq Φ 𝕜 where
  toFun k := by classical exact if k = m then 1 else 0
  mem' := fun _ _ ↦ by
    classical
    rw [seqModular_def, tsum_eq_single m]
    · exact ENNReal.ofReal_lt_top
    · intro k hk; simp [hk]

@[simp] theorem single_apply_self (m : ι) : single Φ 𝕜 m m = 1 := by
  classical exact ite_eq_left rfl

/-- Coordinate evaluation of `SmallModularSeq.single Φ 𝕜 m` off the diagonal `k ≠ m`. -/
theorem single_apply_ne {m k : ι} (h : k ≠ m) : single Φ 𝕜 m k = 0 := by
  classical exact ite_eq_right h

@[simp] theorem single_apply [DecidableEq ι] (m k : ι) :
    single Φ 𝕜 m k = (Pi.single m (1 : 𝕜) : ι → 𝕜) k := by
  by_cases h : k = m
  · subst h; simp
  · simp [single_apply_ne Φ 𝕜 h, Pi.single_eq_of_ne h]

/-- Exact Luxemburg norm of the `m`-th canonical unit vector:
`‖SmallModularSeq.single Φ 𝕜 m‖ = ((Φ m).inv 1)⁻¹`. -/
theorem norm_single (m : ι) : ‖single Φ 𝕜 m‖ = ((Φ m).inv 1)⁻¹ := by
  have hinv_pos : 0 < (Φ m).inv 1 := (Φ m).inv_pos_of_pos zero_lt_one
  have hmod_eq : ∀ {ρ : ℝ}, 0 < ρ →
      seqModular Φ (fun k ↦ (ρ⁻¹ : ℝ) • single Φ 𝕜 m k) = ENNReal.ofReal (Φ m ρ⁻¹) :=
    fun hρ ↦ by
      rw [seqModular_def, tsum_eq_single m]
      · rw [single_apply_self, norm_inv_real_smul hρ, norm_one, one_div]
      · intro k hk; simp [single_apply_ne Φ 𝕜 hk]
  have hset : {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun k ↦ (ρ⁻¹ : ℝ) • single Φ 𝕜 m k) ≤ 1} =
      Ici ((Φ m).inv 1)⁻¹ := by
    ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun ⟨hρ, hmod⟩ ↦ ?_, fun hge ↦ ?_⟩
    · rw [hmod_eq hρ, ← ENNReal.ofReal_one] at hmod
      exact (inv_le_comm₀ hρ hinv_pos).1 <| ((Φ m).le_inv_iff zero_le_one (inv_nonneg.2 hρ.le)).2
        ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hmod)
    · have hρ : 0 < ρ := (inv_pos.2 hinv_pos).trans_le hge
      refine ⟨hρ, by rw [hmod_eq hρ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal <|
        ((Φ m).le_inv_iff zero_le_one (inv_nonneg.2 hρ.le)).1 ((inv_le_comm₀ hρ hinv_pos).2 hge)⟩
  rw [norm_def, luxemburgNorm_def, hset, csInf_Ici]

/-- The `m`-th continuous coordinate functional on `SmallModularSeq Φ 𝕜`. -/
@[expose]
def coordCLM (m : ι) : StrongDual 𝕜 (SmallModularSeq Φ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p m, map_add' := fun p q ↦ coe_add p q m,
      map_smul' := fun c p ↦ by simp [coe_smul] }
    ((Φ m).inv 1)
    (fun p ↦ norm_coord_le_inv_one_mul_luxemburgNorm p.mem'.memLargeModularSeq m)

@[simp] theorem coordCLM_apply (m : ι) (p : SmallModularSeq Φ 𝕜) : coordCLM Φ 𝕜 m p = p m := rfl

/-- Operator norm bound for `coordCLM Φ 𝕜 m`: `‖coordCLM Φ 𝕜 m‖ ≤ (Φ m).inv 1`. -/
theorem norm_coordCLM_le (m : ι) : ‖coordCLM Φ 𝕜 m‖ ≤ (Φ m).inv 1 :=
  LinearMap.mkContinuous_norm_le _ ((Φ m).inv_nonneg 1) _

end Basis

section TailSum

variable {Φ : ι → OrliczFun} {𝕜 : Type*} [RCLike 𝕜]

/-- Tail approximation bound: if the tail modular of `p` outside `A` at scale `r > 0` is at most
`1`, then `‖p - ∑ m ∈ A, p m • single Φ 𝕜 m‖ ≤ r`. -/
theorem norm_sub_sum_single_le_of_tail_le_one (p : SmallModularSeq Φ 𝕜) (A : Finset ι)
    {r : ℝ} (hr : 0 < r)
    (htail : ∑' m : {m : ι // m ∉ A}, ENNReal.ofReal (Φ m (‖p m‖ / r)) ≤ 1) :
    ‖p - ∑ m ∈ A, p m • single Φ 𝕜 m‖ ≤ r := by
  classical
  rw [norm_le_iff_seqModular_le_one hr, seqModular_def]
  have hval : ∀ k : ι,
      ENNReal.ofReal (Φ k ‖(r⁻¹ : ℝ) • (p - ∑ m ∈ A, p m • single Φ 𝕜 m) k‖) =
        if k ∈ A then 0 else ENNReal.ofReal (Φ k (‖p k‖ / r)) := fun k ↦ by
    rw [coe_sub, coe_sum, show (∑ m ∈ A, (p m • single Φ 𝕜 m) k) = if k ∈ A then p k else 0 by
      simp [coe_smul, single_apply, Pi.single_apply]]
    split_ifs with hk
    · simp
    · rw [sub_zero, norm_inv_real_smul hr]
  simp_rw [hval]
  rw [← sum_add_tsum_compl A, Finset.sum_eq_zero (fun k hk ↦ ite_eq_left hk), zero_add]
  let e : ↑(A : Set ι)ᶜ ≃ {m : ι // m ∉ A} := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.not
  rwa [show (∑' m : ↑(A : Set ι)ᶜ,
        if (m : ι) ∈ A then (0 : ℝ≥0∞) else ENNReal.ofReal (Φ m (‖p m‖ / r))) =
      ∑' m : {m : ι // m ∉ A}, ENNReal.ofReal (Φ m (‖p m‖ / r)) by
    rw [← e.tsum_eq]; exact tsum_congr fun m ↦ ite_eq_right (Finset.mem_coe.not.1 m.property)]

end TailSum

section UnconditionalBasis

variable (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜]

/-- The canonical unconditional Schauder basis of `SmallModularSeq Φ 𝕜`. -/
@[expose]
def unconditionalBasis : UnconditionalSchauderBasis ι 𝕜 (SmallModularSeq Φ 𝕜) where
  basis := single Φ 𝕜
  coord := coordCLM Φ 𝕜
  ortho i j := by classical simp [coordCLM_apply, single_apply]
  expansion p := by
    classical
    change Tendsto (fun A : Finset ι ↦ ∑ m ∈ A, p m • single Φ 𝕜 m) atTop (𝓝 p)
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hr : 0 < ε / 2 := half_pos hε
    have hsum : Summable fun m ↦ Φ m (‖p m‖ / (ε / 2)) :=
      (memSmallModularSeq_iff_summable Φ p).1 p.mem' (ε / 2) hr
    obtain ⟨A₀, hA₀⟩ := Metric.tendsto_atTop.1 hsum.hasSum 1 zero_lt_one
    refine ⟨A₀, fun A hA ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    let e : ↑(A : Set ι)ᶜ ≃ {m : ι // m ∉ A} := Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe.not
    have htail_real : ∑' m : {m : ι // m ∉ A}, Φ m (‖p m‖ / (ε / 2)) ≤ 1 := by
      have hadd := hsum.sum_add_tsum_compl (s := A)
      have heq : ∑' m : {m : ι // m ∉ A}, Φ m (‖p m‖ / (ε / 2)) =
          ∑' m : ↑(A : Set ι)ᶜ, Φ m (‖p m‖ / (ε / 2)) := (e.tsum_eq _).symm
      have hdist := hA₀ A hA; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have htail_enn :
        ∑' m : {m : ι // m ∉ A}, ENNReal.ofReal (Φ m (‖p m‖ / (ε / 2))) ≤ 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m : {m : ι // m ∉ A} ↦ (Φ m.val).nonneg (div_nonneg (norm_nonneg _) hr.le))
        (hsum.comp_injective (Subtype.val_injective (p := fun m : ι ↦ m ∉ A))),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal htail_real
    exact (norm_sub_sum_single_le_of_tail_le_one p A hr htail_enn).trans_lt (half_lt_self hε)

@[simp] theorem unconditionalBasis_apply (m : ι) : unconditionalBasis Φ 𝕜 m = single Φ 𝕜 m := rfl

@[simp] theorem unconditionalBasis_coord (m : ι) :
    (unconditionalBasis Φ 𝕜).coord m = coordCLM Φ 𝕜 m := rfl

end UnconditionalBasis

/-- Tail approximation bound for projections of `SmallModularSeq.unconditionalBasis`. -/
theorem norm_sub_proj_le_of_tail_le_one {Φ : ι → OrliczFun} {𝕜 : Type*} [RCLike 𝕜]
    (p : SmallModularSeq Φ 𝕜) (A : Finset ι) {r : ℝ} (hr : 0 < r)
    (htail : ∑' m : {m : ι // m ∉ A}, ENNReal.ofReal (Φ m (‖p m‖ / r)) ≤ 1) :
    ‖p - (unconditionalBasis Φ 𝕜).proj A p‖ ≤ r := by
  simpa [GeneralSchauderBasis.proj_apply] using
    norm_sub_sum_single_le_of_tail_le_one p A hr htail

end SmallModularSeq

/-- The small Musielak–Orlicz sequence space viewed as a `𝕜`-submodule of `ι → 𝕜`. -/
@[expose]
def smallModularSeqSubmodule (Φ : ι → OrliczFun) (𝕜 : Type*) [RCLike 𝕜] :
    Submodule 𝕜 (ι → 𝕜) where
  carrier := {p | MemSmallModularSeq Φ p}
  add_mem' hp hq := hp.add hq
  zero_mem' := MemSmallModularSeq.zero Φ
  smul_mem' c _ hp := hp.smul c

@[simp, grind =] theorem mem_smallModularSeqSubmodule_iff {𝕜 : Type*} [RCLike 𝕜]
    (Φ : ι → OrliczFun) (p : ι → 𝕜) :
    p ∈ smallModularSeqSubmodule Φ 𝕜 ↔ MemSmallModularSeq Φ p := Iff.rfl

/-- Maximality of `smallModularSeqSubmodule Φ 𝕜` among `𝕜`-submodules inside `c_Φ`. -/
theorem le_smallModularSeqSubmodule_of_subset_modularSeqClass {𝕜 : Type*} [RCLike 𝕜]
    (Φ : ι → OrliczFun) (S : Submodule 𝕜 (ι → 𝕜))
    (hS : (S : Set (ι → 𝕜)) ⊆ modularSeqClass Φ 𝕜) : S ≤ smallModularSeqSubmodule Φ 𝕜 := by
  intro p hp ρ _
  have hmem := hS (S.smul_mem (RCLike.ofReal ρ⁻¹) hp)
  rwa [mem_modularSeqClass_iff, ← real_smul_eq_ofReal_smul] at hmem

end SmallSpace

/-! ### Weighted Power Norm Formula and Non-Vacuity Witnesses -/

section WeightedPower

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Membership characterization for weighted power Orlicz families `Φ m = μ m • (· ^ α)`. -/
theorem memLargeModularSeq_weighted_power_iff {α : ℝ} (hα : 1 ≤ α)
    {μ : ι → ℝ} (hμ : ∀ m, 0 < μ m) (p : ι → 𝕜) :
    MemLargeModularSeq (fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)) p ↔
      Summable fun m ↦ μ m * ‖p m‖ ^ α := by
  rw [memLargeModularSeq_iff_summable]
  refine ⟨fun ⟨ρ, hρ, hsum⟩ ↦ ?_, fun hsum ↦ ⟨1, zero_lt_one, by simpa using hsum⟩⟩
  refine (hsum.mul_left (ρ ^ α)).congr fun m ↦ ?_
  simp only [OrliczFun.smul_apply, OrliczFun.power_apply,
    Real.div_rpow (norm_nonneg (p m)) hρ.le α]
  field_simp [(Real.rpow_pos_of_pos hρ α).ne']

/-- Explicit Luxemburg norm formula for weighted power Orlicz families
`Φ m = μ m • (· ^ α)` (`1 ≤ α`, `0 < μ m`). -/
theorem luxemburgNorm_weighted_power {α : ℝ} (hα : 1 ≤ α) {μ : ι → ℝ} (hμ : ∀ m, 0 < μ m)
    {p : ι → 𝕜}
    (hp : MemLargeModularSeq (fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)) p) :
    luxemburgNorm (fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)) p =
      (∑' m, μ m * ‖p m‖ ^ α) ^ (1 / α) := by
  let Φ : ι → OrliczFun := fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)
  change luxemburgNorm Φ p = _
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hsum := (memLargeModularSeq_weighted_power_iff hα hμ p).1 hp
  set S : ℝ := ∑' m, μ m * ‖p m‖ ^ α
  have hS0 : 0 ≤ S :=
    tsum_nonneg fun m ↦ mul_nonneg (hμ m).le (Real.rpow_nonneg (norm_nonneg _) α)
  have hmod_eq : ∀ {ρ : ℝ}, 0 < ρ →
      seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) = ENNReal.ofReal (S / ρ ^ α) := fun {ρ} hρ ↦ by
    have hsum_ρ : Summable fun m ↦ μ m * (‖p m‖ / ρ) ^ α :=
      (hsum.mul_right (ρ ^ α)⁻¹).congr fun m ↦ by
        rw [Real.div_rpow (norm_nonneg (p m)) hρ.le α]; ring
    rw [seqModular_eq_ofReal_tsum (by
      simpa only [Φ, norm_inv_real_smul hρ, OrliczFun.smul_apply, OrliczFun.power_apply]
        using hsum_ρ), div_eq_mul_inv, ← tsum_mul_right]
    exact congrArg ENNReal.ofReal (tsum_congr fun m ↦ by
      rw [norm_inv_real_smul hρ, OrliczFun.smul_apply, OrliczFun.power_apply,
        Real.div_rpow (norm_nonneg (p m)) hρ.le α]; ring)
  rw [luxemburgNorm_def]
  rcases eq_or_lt_of_le hS0 with hSzero | hSpos
  · have hset : {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1} = Ioi 0 := by
      ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
      exact ⟨fun h ↦ h.1, fun hρ ↦ ⟨hρ, by
        rw [hmod_eq hρ, ← hSzero, zero_div, ENNReal.ofReal_zero]; exact zero_le_one⟩⟩
    rw [hset, csInf_Ioi, ← hSzero, Real.zero_rpow (one_div_pos.2 hα0).ne']
  · have hset :
        {ρ : ℝ | 0 < ρ ∧ seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤ 1} = Ici (S ^ (1 / α)) := by
      ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
      refine ⟨fun ⟨hρ, hmod⟩ ↦ ?_, fun hge ↦ ?_⟩
      · rw [hmod_eq hρ, ← ENNReal.ofReal_one] at hmod
        have hle := (div_le_one (Real.rpow_pos_of_pos hρ α)).1
          ((ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hmod)
        exact (Real.rpow_le_rpow hS0 hle (one_div_pos.2 hα0).le).trans_eq
          (by rw [← Real.rpow_mul hρ.le, mul_one_div_cancel hα0.ne', Real.rpow_one])
      · have hρ : 0 < ρ := (Real.rpow_pos_of_pos hSpos _).trans_le hge
        have hS_le : S ≤ ρ ^ α := by
          have hpow : (S ^ (1 / α)) ^ α = S := by
            rw [← Real.rpow_mul hS0, one_div_mul_cancel hα0.ne', Real.rpow_one]
          exact hpow.symm.trans_le (Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hge hα0.le)
        refine ⟨hρ, ?_⟩
        rw [hmod_eq hρ, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal ((div_le_one (Real.rpow_pos_of_pos hρ α)).2 hS_le)
    rw [hset, csInf_Ici]

/-- Power identity: `(luxemburgNorm Φ p) ^ α = ∑' m, μ m * ‖p m‖ ^ α`. -/
theorem luxemburgNorm_weighted_power_rpow {α : ℝ} (hα : 1 ≤ α) {μ : ι → ℝ} (hμ : ∀ m, 0 < μ m)
    {p : ι → 𝕜}
    (hp : MemLargeModularSeq (fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)) p) :
    (luxemburgNorm (fun m ↦ (OrliczFun.power α hα).smul (μ m) (hμ m)) p) ^ α =
      ∑' m, μ m * ‖p m‖ ^ α := by
  have hS0 : 0 ≤ ∑' m, μ m * ‖p m‖ ^ α :=
    tsum_nonneg fun m ↦ mul_nonneg (hμ m).le (Real.rpow_nonneg (norm_nonneg _) α)
  rw [luxemburgNorm_weighted_power hα hμ hp, ← Real.rpow_mul hS0,
    one_div_mul_cancel (zero_lt_one.trans_le hα).ne', Real.rpow_one]

end WeightedPower

section Witnesses

/-- Positive witness on `ι = ℤ`, `𝕜 = ℂ`: `single 0` belongs to `SmallModularSeq` for
`Φ m = t ↦ t ^ 2` and has Luxemburg norm `1`. -/
theorem norm_single_zero_power_two_int_complex :
    ‖SmallModularSeq.single (fun _ : ℤ ↦ OrliczFun.power 2 (by norm_num)) ℂ 0‖ = 1 := by
  rw [SmallModularSeq.norm_single, OrliczFun.inv_power_one, inv_one]

/-- Negative witness on `ι = ℤ`, `𝕜 = ℂ`: `m ↦ 1` is not in `LargeModularSeq` for
`Φ m = t ↦ t ^ 2`. -/
theorem not_memLargeModularSeq_const_one_power_two_int_complex :
    ¬ MemLargeModularSeq
        (fun _ : ℤ ↦ OrliczFun.power 2 (by norm_num)) (fun _ : ℤ ↦ (1 : ℂ)) := by
  rw [memLargeModularSeq_iff_summable]
  rintro ⟨ρ, hρ, hsum⟩
  rw [show (fun _ : ℤ ↦ (OrliczFun.power 2 (by norm_num)) (‖(1 : ℂ)‖ / ρ)) =
    fun _ : ℤ ↦ (1 / ρ) ^ (2 : ℝ) by ext _; simp] at hsum
  exact (Real.rpow_pos_of_pos (one_div_pos.2 hρ) 2).ne' ((summable_const_iff _).1 hsum)

end Witnesses

end PaperLib.MusielakOrliczSeq
