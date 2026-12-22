module

public import PaperLib.Analysis.Normed.BanachLattice.OrderContinuity
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import TauCeti.MeasureTheory.Function.Lp.Order
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Concrete Witnesses for Order-Continuous Norms and KB-Spaces

This module supplies canonical Banach-lattice witnesses separating `HasOrderContinuousNorm`,
`IsMonotonicallyComplete`, and `IsKBSpace`:

1. **`Lᵖ` spaces (`1 ≤ p < ∞`) are KB-spaces**:
   - `MeasureTheory.Lp.isKBSpace`: for any measure space `(α, μ)` and `1 ≤ p` with `p ≠ ⊤`,
     `MeasureTheory.Lp ℝ p μ` is a KB-space (and hence has order-continuous norm and is
     monotonically complete).
2. **`C₀(X, E)` solid norm and ordered module instances, and `c₀ = C₀(ℕ, ℝ)`**:
   - `ZeroAtInftyContinuousMap.instHasSolidNorm`, `ZeroAtInftyContinuousMap.instPosSMulMono`,
     `ZeroAtInftyContinuousMap.instSMulPosMono`: pointwise solid-norm and ordered-module structure
     on `C₀(X, E)`.
   - `ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat`: `C₀(ℕ, ℝ)` has order-continuous norm.
   - `ZeroAtInftyContinuousMap.not_isKBSpace_nat` and
     `ZeroAtInftyContinuousMap.not_isMonotonicallyComplete_nat`: `C₀(ℕ, ℝ)` is neither a KB-space
     nor monotonically complete.
3. **`ℓ^∞ = ℕ →ᵇ ℝ` fails order continuity**:
   - `BoundedContinuousFunction.not_hasOrderContinuousNorm_nat`: `ℕ →ᵇ ℝ` does not have
     order-continuous norm (while being monotonically complete via pointwise suprema).

## Main declarations

- `MeasureTheory.Lp.isKBSpace`, `MeasureTheory.Lp.hasOrderContinuousNorm`,
  `MeasureTheory.Lp.isMonotonicallyComplete`
- `ZeroAtInftyContinuousMap.instHasSolidNorm`, `ZeroAtInftyContinuousMap.instPosSMulMono`,
  `ZeroAtInftyContinuousMap.instSMulPosMono`,
  `ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat`,
  `ZeroAtInftyContinuousMap.not_isKBSpace_nat`,
  `ZeroAtInftyContinuousMap.not_isMonotonicallyComplete_nat`
- `BoundedContinuousFunction.not_hasOrderContinuousNorm_nat`

## References

* Eduard Emelyanov, *On collectively L-weakly compact sets of operators*, arXiv:2407.10455
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty BoundedContinuousFunction

/-! ### `Lᵖ(μ)` (`1 ≤ p < ∞`) Is a KB-Space -/

section LpKBSpace

namespace MeasureTheory.Lp

/-- For any measure `μ` and finite exponent `1 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` is a KB-space:
every monotone norm-bounded sequence in the positive cone converges in `Lᵖ`-norm (by monotone
convergence of `∫⁻ |f_n|^p dμ` and `Lᵖ` dominated convergence). -/
theorem isKBSpace {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : IsKBSpace (Lp ℝ p μ) := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun f hf_mono hf0 hbdd ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hae0 : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 ≤ (f n : α → ℝ) x :=
    ae_all_iff.mpr fun n ↦ (Lp.coeFn_nonneg (f := f n)).mpr (hf0 n)
  have hae_mono : ∀ᵐ x ∂μ, ∀ m n : ℕ, m ≤ n → (f m : α → ℝ) x ≤ (f n : α → ℝ) x := by
    refine ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ ?_
    by_cases hmn : m ≤ n
    · filter_upwards [(Lp.coeFn_le (f := f m) (g := f n)).mpr (hf_mono hmn)] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hmn
  let g_enn : α → ℝ≥0∞ := fun x ↦ ⨆ n : ℕ, ENNReal.ofReal ((f n : α → ℝ) x)
  have hfn_meas : ∀ n : ℕ, AEMeasurable (fun x ↦ (ENNReal.ofReal ((f n : α → ℝ) x)) ^ p.toReal) μ :=
    fun n ↦ ((Lp.aestronglyMeasurable (f n)).aemeasurable.ennreal_ofReal).pow_const p.toReal
  have hfn_mono_ae :
      ∀ᵐ x ∂μ, Monotone (fun n : ℕ ↦ (ENNReal.ofReal ((f n : α → ℝ) x)) ^ p.toReal) := by
    filter_upwards [hae_mono] with x hx m n hmn
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hx m n hmn)) hr_pos.le
  have hlint_fn : ∀ n : ℕ, ∫⁻ x, (ENNReal.ofReal ((f n : α → ℝ) x)) ^ p.toReal ∂μ ≤
      (ENNReal.ofReal C) ^ p.toReal := fun n ↦ by
    have hcongr : (fun x ↦ (ENNReal.ofReal ((f n : α → ℝ) x)) ^ p.toReal) =ᵐ[μ]
        (fun x ↦ ‖(f n : α → ℝ) x‖ₑ ^ p.toReal) := by
      filter_upwards [hae0] with x hx
      rw [Real.eNorm_eq_ofReal (hx n)]
    rw [lintegral_congr_ae hcongr]
    have heLp : eLpNorm (f n : α → ℝ) p μ ≤ ENNReal.ofReal C := by
      have h1 : (eLpNorm (f n : α → ℝ) p μ).toReal ≤ C := by
        rw [← Lp.norm_def (f n)]
        exact hC (f n) ⟨n, rfl⟩
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f n))]
      exact ENNReal.ofReal_le_ofReal h1
    have hpow := ENNReal.rpow_le_rpow heLp hr_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable (f n)),
      ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  have hlint_g : ∫⁻ x, (g_enn x) ^ p.toReal ∂μ ≤ (ENNReal.ofReal C) ^ p.toReal := by
    have hcomm : (fun x ↦ (g_enn x) ^ p.toReal) =
        fun x ↦ ⨆ n : ℕ, (ENNReal.ofReal ((f n : α → ℝ) x)) ^ p.toReal := by
      ext x
      exact ENNReal.iSup_rpow_of_pos hr_pos (fun n ↦ ENNReal.ofReal ((f n : α → ℝ) x))
    rw [hcomm, lintegral_iSup' hfn_meas hfn_mono_ae]
    exact iSup_le hlint_fn
  have hlint_lt_top : ∫⁻ x, (g_enn x) ^ p.toReal ∂μ < ∞ :=
    hlint_g.trans_lt (ENNReal.rpow_lt_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
  have hg_lt_top : ∀ᵐ x ∂μ, g_enn x < ∞ := by
    have hpow_meas : AEMeasurable (fun x ↦ (g_enn x) ^ p.toReal) μ :=
      (AEMeasurable.iSup fun n ↦
        (Lp.aestronglyMeasurable (f n)).aemeasurable.ennreal_ofReal).pow_const p.toReal
    filter_upwards [ae_lt_top' hpow_meas hlint_lt_top.ne] with x hx
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hx
    exact lt_irrefl ∞ hx
  let g : α → ℝ := fun x ↦ (g_enn x).toReal
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (f n : α → ℝ) x) atTop (𝓝 (g x)) := by
    filter_upwards [hae0, hae_mono, hg_lt_top] with x hx0 hxm htop
    have hlim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f n : α → ℝ) x)) atTop (𝓝 (g_enn x)) :=
      tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal (hxm m n hmn)
    have hlim_real : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal ((f n : α → ℝ) x)).toReal) atTop
        (𝓝 (g_enn x).toReal) :=
      (ENNReal.continuousAt_toReal htop.ne).tendsto.comp hlim_enn
    exact hlim_real.congr fun n ↦ ENNReal.toReal_ofReal (hx0 n)
  have hg_meas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ Lp.aestronglyMeasurable (f n)) hae_lim
  have hg_mem : MemLp g p μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hg_meas]
    have hcongr : (fun x ↦ ‖g x‖ₑ ^ p.toReal) =ᵐ[μ] (fun x ↦ (g_enn x) ^ p.toReal) := by
      filter_upwards [hg_lt_top] with x hx
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
    rw [lintegral_congr_ae hcongr]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt_top.ne
  have hdom : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖(f n : α → ℝ) x - g x‖ₑ ≤ (1 : ℝ≥0) * ‖g x‖ₑ := fun n ↦ by
    filter_upwards [hae0, hg_lt_top] with x hx0 htop
    have hle_g : (f n : α → ℝ) x ≤ g x := by
      have h1 := ENNReal.toReal_mono htop.ne
        (le_iSup (fun k ↦ ENNReal.ofReal ((f k : α → ℝ) x)) n)
      rwa [ENNReal.toReal_ofReal (hx0 n)] at h1
    rw [ENNReal.coe_one, one_mul, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    exact ⟨by linarith [hx0 n], by linarith [hx0 n]⟩
  have heLp_lim : Tendsto (fun n : ℕ ↦ eLpNorm ((f n : α → ℝ) - g) p μ) atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hp
      (Filter.Eventually.of_forall fun n ↦ Lp.aestronglyMeasurable (f n))
      hg_mem (C := 1) (Filter.Eventually.of_forall hdom) hae_lim
  refine ⟨hg_mem.toLp g, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ n : ℕ, ‖f n - hg_mem.toLp g‖ = (eLpNorm ((f n : α → ℝ) - g) p μ).toReal :=
    fun n ↦ by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (f n) (hg_mem.toLp g), hg_mem.coeFn_toLp] with x hsub hg_eq
      rw [hsub, Pi.sub_apply, Pi.sub_apply, hg_eq]
  simp_rw [hnorm_eq]
  have hcomp : Tendsto (fun n : ℕ ↦ (eLpNorm ((f n : α → ℝ) - g) p μ).toReal) atTop
      (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp heLp_lim
  simpa using hcomp

/-- For any measure `μ` and finite exponent `1 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` has
order-continuous norm. -/
theorem hasOrderContinuousNorm {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : HasOrderContinuousNorm (Lp ℝ p μ) :=
  have : IsKBSpace (Lp ℝ p μ) := isKBSpace hp
  IsKBSpace.hasOrderContinuousNorm

/-- For any measure `μ` and finite exponent `1 ≤ p < ∞`, `MeasureTheory.Lp ℝ p μ` is monotonically
complete. -/
theorem isMonotonicallyComplete {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) : IsMonotonicallyComplete (Lp ℝ p μ) :=
  have : IsKBSpace (Lp ℝ p μ) := isKBSpace hp
  IsKBSpace.isMonotonicallyComplete

end MeasureTheory.Lp

end LpKBSpace

/-! ### Solid Norm on `C₀(X, E)` and the `c₀ = C₀(ℕ, ℝ)` Witness -/

section ZeroAtInftyWitness

namespace ZeroAtInftyContinuousMap

section SolidNormInstances

variable {X E : Type*} [TopologicalSpace X]

/-- Pointwise solid-norm instance on `C₀(X, E)`. -/
instance instHasSolidNorm [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] : HasSolidNorm C₀(X, E) where
  solid {f g} hfg := by
    refine (norm_le (norm_nonneg g)).mpr fun x ↦ ?_
    have hx : |f x| ≤ |g x| := by
      simpa only [abs_apply] using le_def.mp hfg x
    exact (HasSolidNorm.solid hx).trans (norm_coe_le_norm g x)

/-- Pointwise `PosSMulMono` instance on `C₀(X, E)`. -/
instance instPosSMulMono {R : Type*} [Zero R] [PartialOrder R] [TopologicalSpace E] [Zero E]
    [PartialOrder E] [SMulZeroClass R E] [ContinuousConstSMul R E] [PosSMulMono R E] :
    PosSMulMono R C₀(X, E) where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg x :=
    smul_le_smul_of_nonneg_left (le_def.mp hfg x) hc

/-- Pointwise `SMulPosMono` instance on `C₀(X, E)`. -/
instance instSMulPosMono {R : Type*} [PartialOrder R] [TopologicalSpace E] [Zero E]
    [PartialOrder E] [SMulZeroClass R E] [ContinuousConstSMul R E] [SMulPosMono R E] :
    SMulPosMono R C₀(X, E) where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd x :=
    smul_le_smul_of_nonneg_right hcd (le_def.mp hf x)

end SolidNormInstances

/-- **`c₀ = C₀(ℕ, ℝ)` has order-continuous norm**: every order-bounded increasing sequence in
`C₀(ℕ, ℝ)_+` converges uniformly (in sup-norm) to its pointwise supremum in `C₀(ℕ, ℝ)`. -/
theorem hasOrderContinuousNorm_nat : HasOrderContinuousNorm C₀(ℕ, ℝ) := by
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun f hf_mono hf0 hbdd ↦ ?_
  obtain ⟨b, hb⟩ := hbdd
  have hle_b : ∀ n k, f n k ≤ b k := fun n k ↦ le_def.mp (hb ⟨n, rfl⟩) k
  have h0_le : ∀ n k, 0 ≤ f n k := fun n k ↦ le_def.mp (hf0 n) k
  have hbdd_k : ∀ k : ℕ, BddAbove (range fun n : ℕ ↦ f n k) := fun k ↦
    ⟨b k, by rintro _ ⟨n, rfl⟩; exact hle_b n k⟩
  let g_fun : ℕ → ℝ := fun k ↦ ⨆ n : ℕ, f n k
  have hg_lim : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ f n k) atTop (𝓝 (g_fun k)) := fun k ↦
    tendsto_atTop_ciSup (fun _ _ h ↦ le_def.mp (hf_mono h) k) (hbdd_k k)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g_fun k := fun k ↦ (h0_le 0 k).trans (le_ciSup (hbdd_k k) 0)
  have hg_le_b : ∀ k : ℕ, g_fun k ≤ b k := fun k ↦ ciSup_le fun n ↦ hle_b n k
  have hg_zero : Tendsto g_fun cofinite (𝓝 0) :=
    squeeze_zero hg_nonneg hg_le_b b.tendsto_cofinite
  let g : C₀(ℕ, ℝ) := mkOfDiscrete g_fun hg_zero
  refine ⟨g, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hb_atTop : Tendsto (fun k : ℕ ↦ b k) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]; exact b.tendsto_cofinite
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((Metric.tendsto_nhds.mp hb_atTop) (ε / 2) (half_pos hε))
  have htail : ∀ k ≥ K, b k < ε / 2 := fun k hk ↦ by
    have h1 := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((h0_le 0 k).trans (hle_b 0 k))] at h1
    exact h1
  have hhead : ∀ k < K, ∃ N : ℕ, ∀ n ≥ N, g_fun k - f n k < ε / 2 := fun k _ ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp (hg_lim k)) (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (le_ciSup (hbdd_k k) n))] at h1
    exact h1
  choose N hN using hhead
  let N₀ : ℕ := (Finset.range K).sup fun k ↦ if hk : k < K then N k hk else 0
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le (half_pos hε).le).mpr fun k ↦ ?_).trans_lt (half_lt_self hε)
  have heval : (f n - g) k = f n k - g_fun k := by
    rw [FunLike.coe_sub, Pi.sub_apply, coe_mkOfDiscrete]
  rw [heval, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (le_ciSup (hbdd_k k) n))]
  by_cases hk : k < K
  · have hNk : N k hk ≤ N₀ := by
      have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hk
      have hle := Finset.le_sup (f := fun j ↦ if hj : j < K then N j hj else 0) hmem
      rw [dite_eq_left_of_eq_true (eq_true hk)] at hle
      exact hle
    exact (hN k hk n (hNk.trans hn)).le
  · have hge : K ≤ k := not_lt.mp hk
    have h1 : g_fun k - f n k ≤ b k := by linarith [hg_le_b k, h0_le n k]
    exact h1.trans (htail k hge).le

/-- **`c₀ = C₀(ℕ, ℝ)` is not monotonically complete**: the increasing sequence of partial sums
`f_n = ∑_{k < n} e_k` is norm-bounded (`‖f_n‖ ≤ 1`), yet admits no upper bound in `C₀(ℕ, ℝ)`. -/
theorem not_isMonotonicallyComplete_nat : ¬ IsMonotonicallyComplete C₀(ℕ, ℝ) := by
  intro hMC
  let f : ℕ → C₀(ℕ, ℝ) := fun n ↦ ∑ k ∈ Finset.range n, single k (1 : ℝ)
  have hf_apply : ∀ n k, f n k = if k < n then 1 else 0 := fun n k ↦ by
    dsimp [f]
    rw [sum_single_apply]
    simp only [Finset.mem_range]
  have hf_nonneg : ∀ x ∈ range f, 0 ≤ x := by
    rintro _ ⟨n, rfl⟩
    refine le_def.mpr fun k ↦ ?_
    rw [hf_apply]
    split_ifs <;> norm_num
  have hf_mono : Monotone f := fun m n hmn ↦ le_def.mpr fun k ↦ by
    rw [hf_apply, hf_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hf_dir : DirectedOn (· ≤ ·) (range f) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f (max m n), ⟨max m n, rfl⟩, hf_mono (le_max_left m n), hf_mono (le_max_right m n)⟩
  have hf_bdd : Bornology.IsBounded (range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (norm_le zero_le_one).mpr fun k ↦ ?_
    rw [hf_apply]
    split_ifs <;> simp
  obtain ⟨u, hu⟩ := hMC.exists_isLUB (range_nonempty f) hf_nonneg hf_dir hf_bdd
  have hu_ge_one : ∀ k : ℕ, 1 ≤ u k := fun k ↦ by
    have hle : f (k + 1) ≤ u := hu.1 ⟨k + 1, rfl⟩
    have hk := le_def.mp hle k
    rw [hf_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self k) h] at hk
    exact hk
  have hu_atTop : Tendsto (fun k : ℕ ↦ u k) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]; exact u.tendsto_cofinite
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hu_atTop hu_ge_one
  linarith

/-- **`c₀ = C₀(ℕ, ℝ)` is not a KB-space** (showing `HasOrderContinuousNorm` is strictly weaker than
`IsKBSpace`). -/
theorem not_isKBSpace_nat : ¬ IsKBSpace C₀(ℕ, ℝ) := fun hKB ↦
  not_isMonotonicallyComplete_nat (@IsKBSpace.isMonotonicallyComplete C₀(ℕ, ℝ) _ _ _ hKB)

end ZeroAtInftyContinuousMap

end ZeroAtInftyWitness

/-! ### `ℓ^∞ = ℕ →ᵇ ℝ` Does Not Have Order-Continuous Norm -/

section BoundedContinuousWitness

namespace BoundedContinuousFunction

/-- **`ℓ^∞ = ℕ →ᵇ ℝ` does not have order-continuous norm**: the increasing sequence of indicator
functions `f_n = 1_{[0, n)}` is bounded above by `1` in `ℕ →ᵇ ℝ`, yet `‖f_{n+1} - f_n‖ = 1` for
every `n`, so `(f_n)` does not converge in norm. -/
theorem not_hasOrderContinuousNorm_nat : ¬ HasOrderContinuousNorm (ℕ →ᵇ ℝ) := by
  intro hOC
  let f : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfBound
      ⟨fun k ↦ if k < n then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
      fun k j ↦ by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        split_ifs <;> norm_num
  have hf_apply : ∀ n k, f n k = if k < n then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have hf_mono : Monotone f := fun m n hmn k ↦ by
    change f m k ≤ f n k
    rw [hf_apply, hf_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hf_bdd : BddAbove (range f) := by
    refine ⟨BoundedContinuousFunction.const ℕ (1 : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩ k
    change f n k ≤ BoundedContinuousFunction.const ℕ (1 : ℝ) k
    rw [hf_apply, BoundedContinuousFunction.const_apply]
    split_ifs <;> norm_num
  obtain ⟨u, hu⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hf_mono hf_bdd
  have hdiff : Tendsto (fun n ↦ ‖f (n + 1) - f n‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hu.comp (tendsto_add_atTop_nat 1)).sub hu).norm
  have hge1 : ∀ n : ℕ, 1 ≤ ‖f (n + 1) - f n‖ := fun n ↦ by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (f (n + 1) - f n) n
    simpa [hf_apply] using h1
  have : (1 : ℝ) ≤ 0 := ge_of_tendsto' hdiff hge1
  linarith

end BoundedContinuousFunction

end BoundedContinuousWitness

end
