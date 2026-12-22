module

public import PaperLib.Algebra.ContinuedFractions.ConsecutiveProductPressure
public import PaperLib.Algebra.ContinuedFractions.BandDimension
public import PaperLib.Algebra.ContinuedFractions.LuczakDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Algebra.ContinuedFractions.LuczakWeighted
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Upper Bounds and Super-Exponential Dimensions for Consecutive Partial-Quotient Products

This module introduces the continued-fraction limsup sets of reals in `[0, 1)` whose consecutive
blocks of `m` partial quotients have large products,
$$E_m(\psi) = \Bigl\{x \in [0, 1) \;\Big|\;
  \exists^{\infty} n,\; \psi(n) \le \prod_{i=1}^{m} a_{n+i}(x)\Bigr\},$$
together with the geometric-threshold specialization `consecutiveProdConstSet m B`, the single
partial-quotient set `singleQuotientSet ψ`, and the exponential and double-exponential lower
growth rates `expGrowthRate ψ` and `doubleExpGrowthRate ψ`.

1. **Sets and growth rates**: `consecutiveProdSet`, `consecutiveProdConstSet`,
   `singleQuotientSet`, `expGrowthRate`, `doubleExpGrowthRate`, index-shift invariance
   (`consecutiveProdSet_one_eq_singleQuotientSet_shift`, `expGrowthRate_shift`,
   `doubleExpGrowthRate_shift`), and `Filter.liminf` threshold extraction lemmas.
2. **Pressure upper bound (`dimH_consecutiveProdConstSet_le`)**: for `1 ≤ m` and `1 ≤ B`,
   $$\dim_H\bigl(E_m(n \mapsto B^n)\bigr) \le s(m, \mathbb{N}_{\ge 1}, B).$$
   For any $s \in (s(m, \mathbb{N}_{\ge 1}, B), 1)$, decomposing each exceedance at the minimal
   index $k \in \{1, \dots, m\}$ with $\prod_{i=1}^k a_{n+i}(x) \ge B^{n \beta_k(m, s)}$,
   summing over sub-threshold middle tuples via `Nat.sum_inv_rpow_strictBoundedProdTuples`,
   applying the exact balance identity `hwxBeta_balance`, and combining with exponential decay
   `eventually_hwxLevelSum_le_exp_of_hwxCritDim_lt` yields $\dim_H \le s$.
3. **Super-exponential regime**: when `expGrowthRate ψ = ⊤`, exact Hausdorff dimensions
   $\frac{1}{1 + b}$ for `doubleExpGrowthRate ψ = Real.log b` ($1 < b$), $\frac{1}{2}$ for
   `doubleExpGrowthRate ψ ≤ 0`, and $0$ for `doubleExpGrowthRate ψ = ⊤`.

## Axioms

All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Mumtaz Hussain, Bixuan Li, Nikita Shulga, *Metrical properties of the product of partial
  quotients with geometric mean in continued fractions*, arXiv:2309.00353 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### Target Sets and Growth Rates -/

section BasicSets

/-- The set of reals `x ∈ [0, 1)` for which the product of `m` consecutive continued-fraction
partial quotients satisfies `ψ n ≤ ∏ i ∈ Finset.Icc 1 m, a_{n+i}(x)` for infinitely many `n`. -/
def consecutiveProdSet (m : ℕ) (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, ψ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)}

/-- Definitional unfolding of `GenContFract.consecutiveProdSet`. -/
theorem consecutiveProdSet_def (m : ℕ) (ψ : ℕ → ℝ) :
    consecutiveProdSet m ψ =
      {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, ψ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} := by rfl

/-- Membership characterization for `GenContFract.consecutiveProdSet`. -/
@[simp, grind =]
theorem mem_consecutiveProdSet_iff {m : ℕ} {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ consecutiveProdSet m ψ ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop, ψ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) := Iff.rfl

/-- Inclusion `consecutiveProdSet m ψ ⊆ [0, 1)`. -/
theorem consecutiveProdSet_subset_Ico (m : ℕ) (ψ : ℕ → ℝ) :
    consecutiveProdSet m ψ ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `consecutiveProdSet m` under eventual comparison `ψ₁ ≤ᶠ[atTop] ψ₂`. -/
theorem consecutiveProdSet_mono_of_eventually_le {m : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hle : ψ₁ ≤ᶠ[atTop] ψ₂) :
    consecutiveProdSet m ψ₂ ⊆ consecutiveProdSet m ψ₁ := by
  intro x ⟨hx, hfreq⟩
  exact ⟨hx, (hfreq.and_eventually hle).mono fun n ⟨h2, h12⟩ ↦ h12.trans h2⟩

/-- Antitonicity of `consecutiveProdSet m` in the threshold function `ψ`. -/
theorem consecutiveProdSet_anti_func {m : ℕ} {ψ₁ ψ₂ : ℕ → ℝ} (hle : ∀ n, ψ₁ n ≤ ψ₂ n) :
    consecutiveProdSet m ψ₂ ⊆ consecutiveProdSet m ψ₁ :=
  consecutiveProdSet_mono_of_eventually_le (Eventually.of_forall hle)

/-- Geometric-threshold consecutive-product set
`{x ∈ [0, 1) | ∃ᶠ n, B ^ n ≤ ∏_{i=1}^m a_{n+i}(x)}`. -/
def consecutiveProdConstSet (m : ℕ) (B : ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)}

/-- Definitional unfolding of `GenContFract.consecutiveProdConstSet`. -/
theorem consecutiveProdConstSet_def (m : ℕ) (B : ℝ) :
    consecutiveProdConstSet m B =
      {x ∈ Ico (0 : ℝ) 1 |
        ∃ᶠ n in atTop, B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ)} := by rfl

/-- Membership characterization for `GenContFract.consecutiveProdConstSet`. -/
@[simp, grind =]
theorem mem_consecutiveProdConstSet_iff {m : ℕ} {B x : ℝ} :
    x ∈ consecutiveProdConstSet m B ↔
      x ∈ Ico (0 : ℝ) 1 ∧
        ∃ᶠ n in atTop, B ^ n ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) := Iff.rfl

/-- Inclusion `consecutiveProdConstSet m B ⊆ [0, 1)`. -/
theorem consecutiveProdConstSet_subset_Ico (m : ℕ) (B : ℝ) :
    consecutiveProdConstSet m B ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Antitonicity of `consecutiveProdConstSet m` in `B ≥ 0`. -/
theorem consecutiveProdConstSet_anti {m : ℕ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    consecutiveProdConstSet m B₂ ⊆ consecutiveProdConstSet m B₁ :=
  consecutiveProdSet_anti_func fun n ↦ pow_le_pow_left₀ hB₁ hB n

/-- Identification `consecutiveProdSet m (fun n ↦ B ^ n) = consecutiveProdConstSet m B`. -/
theorem consecutiveProdSet_pow_eq (m : ℕ) (B : ℝ) :
    consecutiveProdSet m (fun n ↦ B ^ n) = consecutiveProdConstSet m B := by rfl

/-- The single partial-quotient limsup set
`{x ∈ [0, 1) | ∃ᶠ n, ψ n ≤ a_n(x)}`. -/
def singleQuotientSet (ψ : ℕ → ℝ) : Set ℝ :=
  {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, ψ n ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `GenContFract.singleQuotientSet`. -/
theorem singleQuotientSet_def (ψ : ℕ → ℝ) :
    singleQuotientSet ψ = {x ∈ Ico (0 : ℝ) 1 | ∃ᶠ n in atTop, ψ n ≤ (cfDigit x n : ℝ)} := by rfl

/-- Membership characterization for `GenContFract.singleQuotientSet`. -/
@[simp, grind =]
theorem mem_singleQuotientSet_iff {ψ : ℕ → ℝ} {x : ℝ} :
    x ∈ singleQuotientSet ψ ↔
      x ∈ Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, ψ n ≤ (cfDigit x n : ℝ) := Iff.rfl

/-- Inclusion `singleQuotientSet ψ ⊆ [0, 1)`. -/
theorem singleQuotientSet_subset_Ico (ψ : ℕ → ℝ) : singleQuotientSet ψ ⊆ Ico (0 : ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `singleQuotientSet` under eventual comparison `ψ₁ ≤ᶠ[atTop] ψ₂`. -/
theorem singleQuotientSet_mono_of_eventually_le {ψ₁ ψ₂ : ℕ → ℝ} (hle : ψ₁ ≤ᶠ[atTop] ψ₂) :
    singleQuotientSet ψ₂ ⊆ singleQuotientSet ψ₁ := by
  intro x ⟨hx, hfreq⟩
  exact ⟨hx, (hfreq.and_eventually hle).mono fun n ⟨h2, h12⟩ ↦ h12.trans h2⟩

/-- For `m = 1`, `consecutiveProdSet 1 ψ` coincides with `singleQuotientSet (fun n ↦ ψ (n - 1))`. -/
theorem consecutiveProdSet_one_eq_singleQuotientSet_shift (ψ : ℕ → ℝ) :
    consecutiveProdSet 1 ψ = singleQuotientSet (fun n ↦ ψ (n - 1)) := by
  ext x
  simp only [mem_consecutiveProdSet_iff, mem_singleQuotientSet_iff, Finset.Icc_self,
    Finset.prod_singleton, frequently_atTop]
  constructor
  · rintro ⟨hx, hfreq⟩
    refine ⟨hx, fun N ↦ ?_⟩
    obtain ⟨n, hn, hle⟩ := hfreq N
    exact ⟨n + 1, by omega, by simpa using hle⟩
  · rintro ⟨hx, hfreq⟩
    refine ⟨hx, fun N ↦ ?_⟩
    obtain ⟨k, hk, hle⟩ := hfreq (N + 1)
    exact ⟨k - 1, by omega, by simpa [show k - 1 + 1 = k by omega] using hle⟩

/-- Identification of `singleQuotientSet (fun n ↦ c ^ (b ^ n))` with `superExpSingleSet b c`. -/
theorem singleQuotientSet_rpow_pow_eq_superExpSingleSet (b c : ℝ) :
    singleQuotientSet (fun n ↦ c ^ (b ^ n)) = superExpSingleSet b c := by
  ext x; simp [mem_singleQuotientSet_iff, mem_superExpSingleSet_iff]

/-- Exponential lower growth rate `liminf_{n → ∞} (log (ψ n) / n)` in `EReal`. -/
noncomputable def expGrowthRate (ψ : ℕ → ℝ) : EReal :=
  Filter.liminf (fun n : ℕ ↦ ((Real.log (ψ n) / (n : ℝ) : ℝ) : EReal)) atTop

/-- Definitional unfolding of `GenContFract.expGrowthRate`. -/
theorem expGrowthRate_def (ψ : ℕ → ℝ) :
    expGrowthRate ψ =
      Filter.liminf (fun n : ℕ ↦ ((Real.log (ψ n) / (n : ℝ) : ℝ) : EReal)) atTop := by rfl

/-- Double-exponential lower growth rate
`liminf_{n → ∞} (log (log (ψ n)) / n)` in `EReal`, sending indices with `ψ n ≤ 1` to `⊥`. -/
noncomputable def doubleExpGrowthRate (ψ : ℕ → ℝ) : EReal :=
  Filter.liminf
    (fun n : ℕ ↦ if 1 < ψ n then ((Real.log (Real.log (ψ n)) / (n : ℝ) : ℝ) : EReal) else ⊥)
    atTop

/-- Definitional unfolding of `GenContFract.doubleExpGrowthRate`. -/
theorem doubleExpGrowthRate_def (ψ : ℕ → ℝ) :
    doubleExpGrowthRate ψ =
      Filter.liminf
        (fun n : ℕ ↦ if 1 < ψ n then ((Real.log (Real.log (ψ n)) / (n : ℝ) : ℝ) : EReal) else ⊥)
        atTop := by rfl

end BasicSets

/-! ### Growth-Rate Shift Invariance and Threshold Extraction -/

section GrowthRates

private lemma liminf_ereal_shift_sub_one (f : ℕ → EReal) :
    Filter.liminf (fun n : ℕ ↦ f (n - 1)) atTop = Filter.liminf f atTop := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun z hz ↦ ?_
    have hev : ∀ᶠ k : ℕ in atTop, z < f k := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hz)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa using hN (k + 1) (by omega)⟩
    cases hL : Filter.liminf (fun n : ℕ ↦ f (n - 1)) atTop using EReal.rec with
    | bot => rw [hL] at hz; exact absurd hz (not_lt_of_ge bot_le)
    | top =>
      cases z using EReal.rec with
      | bot =>
        have h0 : (0 : EReal) ≤ Filter.liminf f atTop := by
          obtain ⟨N, hN⟩ := eventually_atTop.mp
            (eventually_lt_of_lt_liminf (hL ▸ EReal.coe_lt_top (0 : ℝ)))
          exact le_liminf_of_le (by isBoundedDefault)
            (eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa using (hN (k + 1) (by omega)).le⟩)
        exact lt_of_lt_of_le (EReal.bot_lt_coe 0) h0
      | top => exact absurd hz (not_lt_of_ge le_top)
      | coe a =>
        have h1 : ((a + 1 : ℝ) : EReal) ≤ Filter.liminf f atTop := by
          obtain ⟨N, hN⟩ := eventually_atTop.mp
            (eventually_lt_of_lt_liminf (hL ▸ EReal.coe_lt_top (a + 1)))
          exact le_liminf_of_le (by isBoundedDefault)
            (eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa using (hN (k + 1) (by omega)).le⟩)
        exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h1
    | coe L =>
      obtain ⟨b, hzb, hbL⟩ := exists_between (hL ▸ hz)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (hL.symm ▸ hbL))
      have hb_le : b ≤ Filter.liminf f atTop :=
        le_liminf_of_le (by isBoundedDefault)
          (eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa using (hN (k + 1) (by omega)).le⟩)
      exact hzb.trans_le hb_le
  · refine le_of_forall_lt fun z hz ↦ ?_
    obtain ⟨b, hzb, hbL⟩ := exists_between hz
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hbL)
    have hb_le : b ≤ Filter.liminf (fun n : ℕ ↦ f (n - 1)) atTop :=
      le_liminf_of_le (by isBoundedDefault)
        (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ (hN (n - 1) (by omega)).le⟩)
    exact hzb.trans_le hb_le

private lemma liminf_ereal_option_mul_tendsto_one (p : ℕ → Prop) [DecidablePred p]
    (u c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) :
    Filter.liminf (fun n : ℕ ↦ if p n then ((c n * u n : ℝ) : EReal) else ⊥) atTop =
      Filter.liminf (fun n : ℕ ↦ if p n then ((u n : ℝ) : EReal) else ⊥) atTop := by
  let G : ℕ → EReal := fun n ↦ if p n then ((u n : ℝ) : EReal) else ⊥
  have hle : ∀ (v d : ℕ → ℝ), Tendsto d atTop (𝓝 1) →
      Filter.liminf (fun n ↦ if p n then ((v n : ℝ) : EReal) else ⊥) atTop ≤
        Filter.liminf (fun n ↦ if p n then ((d n * v n : ℝ) : EReal) else ⊥) atTop := by
    intro v d hd
    have hcoe : ∀ a : ℝ,
        (a : EReal) < Filter.liminf (fun n ↦ if p n then ((v n : ℝ) : EReal) else ⊥) atTop →
        (a : EReal) <
          Filter.liminf (fun n ↦ if p n then ((d n * v n : ℝ) : EReal) else ⊥) atTop := by
      intro a ha
      have hex : ∃ b : ℝ, a < b ∧
          (b : EReal) < Filter.liminf (fun n ↦ if p n then ((v n : ℝ) : EReal) else ⊥) atTop := by
        cases hL : Filter.liminf (fun n ↦ if p n then ((v n : ℝ) : EReal) else ⊥) atTop
            using EReal.rec with
        | bot => rw [hL] at ha; exact absurd ha (not_lt_of_ge bot_le)
        | top => exact ⟨a + 1, by linarith, EReal.coe_lt_top _⟩
        | coe L =>
          rw [hL, EReal.coe_lt_coe_iff] at ha
          exact ⟨(a + L) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      obtain ⟨b, hab, hbL⟩ := hex
      have hev_v : ∀ᶠ n in atTop, p n ∧ b < v n := by
        refine (eventually_lt_of_lt_liminf hbL).mono fun n hn ↦ ?_
        by_cases hpn : p n
        · simp only [hpn, ↓reduceIte, EReal.coe_lt_coe_iff] at hn; exact ⟨hpn, hn⟩
        · simp only [hpn, ↓reduceIte] at hn; exact absurd hn (not_lt_of_ge bot_le)
      have hmid : ((a + b) / 2 : ℝ) < b := by linarith
      have hev_d' : ∀ᶠ n in atTop, 0 < d n ∧ (a + b) / 2 < d n * b :=
        (hd.eventually (Ioi_mem_nhds zero_lt_one)).and
          ((hd.mul_const b).eventually (Ioi_mem_nhds (by simpa using hmid)))
      have hge' : (((a + b) / 2 : ℝ) : EReal) ≤
          Filter.liminf (fun n ↦ if p n then ((d n * v n : ℝ) : EReal) else ⊥) atTop := by
        refine le_liminf_of_le (by isBoundedDefault) ?_
        refine (hev_v.and hev_d').mono fun n ⟨⟨hpn, hbv⟩, ⟨hd0, hdb⟩⟩ ↦ ?_
        simp only [hpn, ↓reduceIte, EReal.coe_le_coe_iff]
        exact (hdb.trans (mul_lt_mul_of_pos_left hbv hd0)).le
      exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hge'
    refine le_of_forall_lt fun z hz ↦ ?_
    induction z using EReal.rec with
    | bot =>
      cases hL : Filter.liminf (fun n ↦ if p n then ((v n : ℝ) : EReal) else ⊥) atTop
          using EReal.rec with
      | bot => rw [hL] at hz; exact absurd hz (not_lt_of_ge bot_le)
      | top => exact (EReal.bot_lt_coe 0).trans (hcoe 0 (hL ▸ EReal.coe_lt_top 0))
      | coe L =>
        exact (EReal.bot_lt_coe (L - 1)).trans
          (hcoe (L - 1) (hL ▸ EReal.coe_lt_coe_iff.mpr (by linarith)))
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe a => exact hcoe a hz
  refine le_antisymm ?_ (hle u c hc)
  have hc_inv : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 1) := by
    simpa using hc.inv₀ one_ne_zero
  have hback := hle (fun n ↦ c n * u n) (fun n ↦ (c n)⁻¹) hc_inv
  have hev_eq : (fun n ↦ if p n then (((c n)⁻¹ * (c n * u n) : ℝ) : EReal) else ⊥) =ᶠ[atTop] G := by
    refine (hc.eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
    simp only [G]
    by_cases hpn : p n
    · simp only [hpn, ↓reduceIte]; congr 1; field_simp [hn.ne']
    · simp [hpn]
  exact hback.trans_eq (liminf_congr hev_eq)

private lemma tendsto_sub_one_div_self :
    Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have heq : (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ) := by
    refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
    dsimp only
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn0]
  rw [tendsto_congr' heq]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Index-shift invariance of `expGrowthRate`. -/
theorem expGrowthRate_shift (ψ : ℕ → ℝ) :
    expGrowthRate (fun n ↦ ψ (n - 1)) = expGrowthRate ψ := by
  classical
  rw [expGrowthRate_def, expGrowthRate_def]
  have hev : (fun n : ℕ ↦ ((Real.log (ψ (n - 1)) / (n : ℝ) : ℝ) : EReal)) =ᶠ[atTop]
      fun n : ℕ ↦ if True then
        (((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (Real.log (ψ (n - 1)) / ((n - 1 : ℕ) : ℝ)) : ℝ) : EReal)
      else ⊥ := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [↓reduceIte]; congr 1; field_simp [h1]
  rw [liminf_congr hev,
    liminf_ereal_option_mul_tendsto_one (fun _ ↦ True)
      (fun n ↦ Real.log (ψ (n - 1)) / ((n - 1 : ℕ) : ℝ)) _ tendsto_sub_one_div_self]
  simpa only [↓reduceIte] using
    liminf_ereal_shift_sub_one (fun k ↦ ((Real.log (ψ k) / (k : ℝ) : ℝ) : EReal))

/-- Index-shift invariance of `doubleExpGrowthRate`. -/
theorem doubleExpGrowthRate_shift (ψ : ℕ → ℝ) :
    doubleExpGrowthRate (fun n ↦ ψ (n - 1)) = doubleExpGrowthRate ψ := by
  classical
  rw [doubleExpGrowthRate_def, doubleExpGrowthRate_def]
  have hev : (fun n : ℕ ↦ if 1 < ψ (n - 1) then
        ((Real.log (Real.log (ψ (n - 1))) / (n : ℝ) : ℝ) : EReal) else ⊥) =ᶠ[atTop]
      fun n : ℕ ↦ if 1 < ψ (n - 1) then
        (((((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          (Real.log (Real.log (ψ (n - 1))) / ((n - 1 : ℕ) : ℝ)) : ℝ) : EReal)
      else ⊥ := by
    refine (eventually_ge_atTop 2).mono fun n hn ↦ ?_
    have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases h : 1 < ψ (n - 1)
    · simp only [h, ↓reduceIte]; congr 1; field_simp [h1]
    · simp [h]
  rw [liminf_congr hev,
    liminf_ereal_option_mul_tendsto_one (fun n ↦ 1 < ψ (n - 1))
      (fun n ↦ Real.log (Real.log (ψ (n - 1))) / ((n - 1 : ℕ) : ℝ)) _ tendsto_sub_one_div_self]
  exact liminf_ereal_shift_sub_one
    (fun k ↦ if 1 < ψ k then ((Real.log (Real.log (ψ k)) / (k : ℝ) : ℝ) : EReal) else ⊥)

/-- If `∀ᶠ n, 0 < ψ n` and `(Real.log B : EReal) < expGrowthRate ψ` with `0 < B`, then
eventually `B ^ n ≤ ψ n`. -/
theorem eventually_pow_le_of_lt_expGrowthRate {ψ : ℕ → ℝ} (hψ : ∀ᶠ n in atTop, 0 < ψ n)
    {B : ℝ} (hB : 0 < B) (hgt : (Real.log B : EReal) < expGrowthRate ψ) :
    ∀ᶠ n in atTop, B ^ n ≤ ψ n := by
  have hev := eventually_lt_of_lt_liminf hgt
  refine (hev.and (hψ.and (eventually_ge_atTop 1))).mono fun n ⟨hlt, hpos, hn⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : Real.log B * (n : ℝ) < Real.log (ψ n) :=
    (lt_div_iff₀ hn_pos).mp (EReal.coe_lt_coe_iff.mp hlt)
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hpos] at hexp
  have hBn : B ^ n = Real.exp (Real.log B * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB]
  rw [hBn]; exact hexp.le

/-- If `∀ᶠ n, 0 < ψ n` and `expGrowthRate ψ < (Real.log B : EReal)` with `0 < B`, then
frequently `ψ n ≤ B ^ n`. -/
theorem frequently_le_pow_of_expGrowthRate_lt {ψ : ℕ → ℝ} (hψ : ∀ᶠ n in atTop, 0 < ψ n)
    {B : ℝ} (hB : 0 < B) (hlt : expGrowthRate ψ < (Real.log B : EReal)) :
    ∃ᶠ n in atTop, ψ n ≤ B ^ n := by
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  refine (hfreq.and_eventually (hψ.and (eventually_ge_atTop 1))).mono fun n ⟨hlog, hpos, hn⟩ ↦ ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : Real.log (ψ n) < Real.log B * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp (EReal.coe_lt_coe_iff.mp hlog)
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log hpos] at hexp
  have hBn : B ^ n = Real.exp (Real.log B * (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB]
  rw [hBn]; exact hexp.le

/-- If `0 < b` and `(Real.log b : EReal) < doubleExpGrowthRate ψ`, then eventually
`Real.exp (b ^ n) ≤ ψ n`. -/
theorem eventually_exp_pow_le_of_lt_doubleExpGrowthRate {ψ : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hgt : (Real.log b : EReal) < doubleExpGrowthRate ψ) :
    ∀ᶠ n in atTop, Real.exp (b ^ n) ≤ ψ n := by
  have hev := eventually_lt_of_lt_liminf hgt
  refine (hev.and (eventually_ge_atTop 1)).mono fun n ⟨hlt, hn⟩ ↦ ?_
  by_cases h1 : 1 < ψ n
  · simp only [h1, ↓reduceIte, EReal.coe_lt_coe_iff] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog1 : Real.log b * (n : ℝ) < Real.log (Real.log (ψ n)) := (lt_div_iff₀ hn_pos).mp hlt
    have hlog_pos : 0 < Real.log (ψ n) := Real.log_pos h1
    have hbn : b ^ n < Real.log (ψ n) := by
      have hexp := Real.exp_lt_exp.mpr hlog1
      rwa [Real.exp_log hlog_pos, ← Real.rpow_def_of_pos hb, Real.rpow_natCast] at hexp
    have hpsi : Real.exp (b ^ n) < ψ n := by
      have hexp := Real.exp_lt_exp.mpr hbn
      rwa [Real.exp_log (zero_lt_one.trans h1)] at hexp
    exact hpsi.le
  · simp only [h1, ↓reduceIte] at hlt
    exact absurd hlt (not_lt_of_ge bot_le)

/-- If `0 < b` and `doubleExpGrowthRate ψ < (Real.log b : EReal)`, then frequently
`ψ n ≤ Real.exp (b ^ n)`. -/
theorem frequently_le_exp_pow_of_doubleExpGrowthRate_lt {ψ : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hlt : doubleExpGrowthRate ψ < (Real.log b : EReal)) :
    ∃ᶠ n in atTop, ψ n ≤ Real.exp (b ^ n) := by
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hlog, hn⟩ ↦ ?_
  by_cases h1 : 1 < ψ n
  · simp only [h1, ↓reduceIte, EReal.coe_lt_coe_iff] at hlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : Real.log (Real.log (ψ n)) < Real.log b * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlog
    have hlog_pos : 0 < Real.log (ψ n) := Real.log_pos h1
    have hbn : Real.log (ψ n) < b ^ n := by
      have hexp := Real.exp_lt_exp.mpr hmul
      rwa [Real.exp_log hlog_pos, ← Real.rpow_def_of_pos hb, Real.rpow_natCast] at hexp
    have hpsi : ψ n < Real.exp (b ^ n) := by
      have hexp := Real.exp_lt_exp.mpr hbn
      rwa [Real.exp_log (zero_lt_one.trans h1)] at hexp
    exact hpsi.le
  · push Not at h1
    exact h1.trans (Real.one_le_exp (pow_nonneg hb.le n))

end GrowthRates

/-! ### Pressure Upper Bound (`dimH_consecutiveProdConstSet_le`) -/

section UpperBound

private noncomputable def hwxMidTuples (m : ℕ) (B s : ℝ) (n r : ℕ) : Finset (Fin r → ℕ) :=
  if r = 0 then Nat.boundedProdTuples 1 r
  else Nat.strictBoundedProdTuples (B ^ ((n : ℝ) * hwxBeta m s r)) r

private def hwxConcatSeq {n r : ℕ} (w : Fin n → Ici (1 : ℕ)) (v : Fin r → ℕ) (j : ℕ) : ℕ :=
  if h1 : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val
  else if h2 : n + 1 ≤ j ∧ j ≤ n + r then v ⟨j - n - 1, by omega⟩
  else 1

private lemma hwxConcatSeq_left {n r : ℕ} (w : Fin n → Ici (1 : ℕ)) (v : Fin r → ℕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    hwxConcatSeq w v j = (w ⟨j - 1, by omega⟩).val := by
  simp only [hwxConcatSeq, hj1, hjn, and_self, ↓reduceDIte]

private lemma hwxConcatSeq_mid {n r : ℕ} (w : Fin n → Ici (1 : ℕ)) (v : Fin r → ℕ)
    {j : ℕ} (hj1 : n + 1 ≤ j) (hjr : j ≤ n + r) :
    hwxConcatSeq w v j = v ⟨j - n - 1, by omega⟩ := by
  have hnot : ¬ (1 ≤ j ∧ j ≤ n) := by omega
  simp only [hwxConcatSeq, hnot, ↓reduceDIte, hj1, hjr, and_self]

private lemma one_le_hwxConcatSeq {n r : ℕ} (w : Fin n → Ici (1 : ℕ)) {v : Fin r → ℕ}
    (hv : ∀ i, 1 ≤ v i) (j : ℕ) : 1 ≤ hwxConcatSeq w v j := by
  dsimp only [hwxConcatSeq]
  split_ifs with h1 h2
  · exact (w ⟨j - 1, by omega⟩).property
  · exact hv _
  · exact le_rfl

private lemma one_le_of_mem_hwxMidTuples {m n r : ℕ} {B s : ℝ} {v : Fin r → ℕ}
    (hv : v ∈ hwxMidTuples m B s n r) (i : Fin r) : 1 ≤ v i := by
  dsimp only [hwxMidTuples] at hv
  split_ifs at hv with hr
  · exact Fin.elim0 (hr ▸ i)
  · exact (Nat.mem_strictBoundedProdTuples_iff.mp hv).1 i

private lemma ediam_cylinderTailUnion_eq_volume {a : ℕ → ℕ} {l M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ l → 1 ≤ a j) (hM : 1 ≤ M) :
    Metric.ediam (cylinderTailUnion a l M) = volume (cylinderTailUnion a l M) := by
  rcases Nat.even_or_odd l with he | ho
  · rw [cylinderTailUnion_of_even ha he hM, Real.ediam_Ioc, Real.volume_Ioc]
  · rw [cylinderTailUnion_of_odd ha ho hM, Real.ediam_Ico, Real.volume_Ico]

private lemma cfDenSeq_hwxConcatSeq_ge {n r : ℕ} (w : Fin n → Ici (1 : ℕ)) {v : Fin r → ℕ} :
    cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n *
        ∏ i : Fin r, v i ≤ cfDenSeq (hwxConcatSeq w v) (n + r) := by
  have h1 := cfDenSeq_mul_le (hwxConcatSeq w v) n r
  have hleft : cfDenSeq (hwxConcatSeq w v) n =
      cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n :=
    cfDenSeq_congr fun j hj1 hjn ↦ by
      rw [hwxConcatSeq_left w v hj1 hjn]
      simp only [hj1, hjn, and_self, ↓reduceDIte]
  have hright : ∏ i : Fin r, v i ≤ cfDenSeq (fun i ↦ hwxConcatSeq w v (n + i)) r := by
    have hprod := prod_le_cfDen (R := ℕ) (b := fun i ↦ hwxConcatSeq w v (n + (i + 1))) (n := r)
      fun _ _ ↦ Nat.zero_le _
    rw [cfDenSeq_def]
    refine le_trans ?_ hprod
    refine le_of_eq <| Finset.prod_bij (fun (i : Fin r) _ ↦ i.val)
      (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
    rw [hwxConcatSeq_mid w v (by omega) (by omega)]
    congr 1; apply Fin.ext; simp
  rw [hleft] at h1
  exact (Nat.mul_le_mul_left _ hright).trans h1

private noncomputable def hwxUpperCutoff (m : ℕ) (B s : ℝ) (n r : ℕ) (v : Fin r → ℕ) : ℕ :=
  max 1 ⌈B ^ ((n : ℝ) * hwxBeta m s (r + 1)) / ∏ i : Fin r, (v i : ℝ)⌉₊

private noncomputable def hwxUpperTube (m : ℕ) (B s : ℝ)
    (p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val)) : Set ℝ :=
  cylinderTailUnion (hwxConcatSeq p.2.2.1 p.2.2.2.val) (p.1 + p.2.1.val)
    (hwxUpperCutoff m B s p.1 p.2.1.val p.2.2.2.val)

private noncomputable def hwxUpperTerm (m : ℕ) (B s : ℝ)
    (p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val)) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ p.1 then (p.2.2.1 ⟨j - 1, by omega⟩).val else 1)
        p.1 : ℝ) ^ (-2 * s) *
      (∏ i : Fin p.2.1.val, (p.2.2.2.val i : ℝ)) ^ (-s) *
      B ^ (-(s * hwxBeta m s (p.2.1.val + 1)) * (p.1 : ℝ)))

private lemma hwxUpperTube_ediam_le_real {m : ℕ} (_hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (_hs0 : 0 < s) (_hs1 : s < 1)
    (p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val)) :
    Metric.ediam (hwxUpperTube m B s p) ≤
      ENNReal.ofReal
        (1 / ((cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ p.1 then
                (p.2.2.1 ⟨j - 1, by omega⟩).val else 1) p.1 : ℝ) ^ 2 *
          (∏ i : Fin p.2.1.val, (p.2.2.2.val i : ℝ)) *
          B ^ ((p.1 : ℝ) * hwxBeta m s (p.2.1.val + 1)))) := by
  rcases p with ⟨n, k, w, v⟩
  have hv1 : ∀ i, 1 ≤ v.val i := one_le_of_mem_hwxMidTuples v.property
  have ha : ∀ j, 1 ≤ j → j ≤ n + k.val → 1 ≤ hwxConcatSeq w v.val j :=
    fun j _ _ ↦ one_le_hwxConcatSeq w hv1 j
  have hM1 : 1 ≤ hwxUpperCutoff m B s n k.val v.val := le_max_left _ _
  dsimp only [hwxUpperTube]
  rw [ediam_cylinderTailUnion_eq_volume ha hM1, volume_cylinderTailUnion ha hM1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hB_pos : 0 < B := zero_lt_one.trans hB
  set qn : ℝ :=
    (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ)
  set pv : ℝ := ∏ i : Fin k.val, (v.val i : ℝ)
  set qnr : ℝ := (cfDenSeq (hwxConcatSeq w v.val) (n + k.val) : ℝ)
  set T : ℝ := B ^ ((n : ℝ) * hwxBeta m s (k.val + 1))
  have hqn_pos : 0 < qn := by
    dsimp only [qn]
    exact_mod_cast cfDenSeq_pos (n := n) fun j hj1 hjn ↦ by
      simp only [hj1, hjn, and_self, ↓reduceDIte]; exact (w ⟨j - 1, by omega⟩).property
  have hpv_pos : 0 < pv := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hv1 i)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hB_pos _
  have hq_ge : qn * pv ≤ qnr := by
    have hnat := cfDenSeq_hwxConcatSeq_ge w (v := v.val)
    have hcast : (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n :
        ℝ) * (∏ i : Fin k.val, (v.val i : ℝ)) ≤
        (cfDenSeq (hwxConcatSeq w v.val) (n + k.val) : ℝ) := by
      exact_mod_cast hnat
    exact hcast
  have hM_ge : T / pv ≤ (hwxUpperCutoff m B s n k.val v.val : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev (hwxConcatSeq w v.val) (n + k.val) := Nat.cast_nonneg _
  have hqnr_pos : 0 < qnr := (mul_pos hqn_pos hpv_pos).trans_le hq_ge
  have hden_le : qn ^ 2 * pv * T ≤
      qnr * ((hwxUpperCutoff m B s n k.val v.val : ℝ) * qnr +
        (cfDenPrev (hwxConcatSeq w v.val) (n + k.val) : ℝ)) := by
    have hsq : (qn * pv) ^ 2 ≤ qnr ^ 2 :=
      pow_le_pow_left₀ (mul_pos hqn_pos hpv_pos).le hq_ge 2
    have hmul : (qn * pv) ^ 2 * (T / pv) ≤
        qnr ^ 2 * (hwxUpperCutoff m B s n k.val v.val : ℝ) :=
      mul_le_mul hsq hM_ge (div_nonneg hT_pos.le hpv_pos.le) (sq_nonneg qnr)
    have heq : (qn * pv) ^ 2 * (T / pv) = qn ^ 2 * pv * T := by
      field_simp [hpv_pos.ne']
    rw [heq] at hmul
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma hwxUpperTube_ediam_rpow_le {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (hs0 : 0 < s) (hs1 : s < 1)
    (p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val)) :
    Metric.ediam (hwxUpperTube m B s p) ^ s ≤ hwxUpperTerm m B s p := by
  have h1 := ENNReal.rpow_le_rpow (hwxUpperTube_ediam_le_real hm hB hs0 hs1 p) hs0.le
  refine h1.trans_eq ?_
  rcases p with ⟨n, k, w, v⟩
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hv1 : ∀ i, 1 ≤ v.val i := one_le_of_mem_hwxMidTuples v.property
  set qn : ℝ :=
    (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ)
  set pv : ℝ := ∏ i : Fin k.val, (v.val i : ℝ)
  have hqn_pos : 0 < qn := by
    dsimp only [qn]
    exact_mod_cast cfDenSeq_pos (n := n) fun j hj1 hjn ↦ by
      simp only [hj1, hjn, and_self, ↓reduceDIte]; exact (w ⟨j - 1, by omega⟩).property
  have hpv_pos : 0 < pv := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hv1 i)
  have hT_pos : 0 < B ^ ((n : ℝ) * hwxBeta m s (k.val + 1)) := Real.rpow_pos_of_pos hB_pos _
  dsimp only [hwxUpperTerm]
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 1
  rw [one_div, Real.inv_rpow (by positivity),
    Real.mul_rpow (by positivity) hT_pos.le,
    Real.mul_rpow (by positivity) hpv_pos.le,
    mul_inv, mul_inv, ← Real.rpow_natCast qn 2, ← Real.rpow_mul hqn_pos.le,
    ← Real.rpow_neg hqn_pos.le, ← Real.rpow_neg hpv_pos.le,
    ← Real.rpow_mul hB_pos.le, ← Real.rpow_neg hB_pos.le]
  congr 1
  · congr 1; congr 1; ring
  · congr 1; ring

private lemma hwxUpperTube_ediam_le_scale {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (hs0 : 0 < s) (hs1 : s < 1) (N : ℕ)
    (p : {p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val) //
      N + 2 ≤ p.1}) :
    Metric.ediam (hwxUpperTube m B s p.val) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
  refine (hwxUpperTube_ediam_le_real hm hB hs0 hs1 p.val).trans (ENNReal.ofReal_le_ofReal ?_)
  rcases p with ⟨⟨n, k, w, v⟩, hn⟩
  dsimp only at hn ⊢
  have hv1 : ∀ i, 1 ≤ v.val i := one_le_of_mem_hwxMidTuples v.property
  have hpv1 : (1 : ℝ) ≤ ∏ i : Fin k.val, (v.val i : ℝ) :=
    Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun i _ ↦ by exact_mod_cast hv1 i
  have hT1 : (1 : ℝ) ≤ B ^ ((n : ℝ) * hwxBeta m s (k.val + 1)) :=
    Real.one_le_rpow hB.le
      (mul_nonneg (Nat.cast_nonneg n) (hwxBeta_nonneg hm hs0 hs1.le (k.val + 1)))
  have hq_ge : (2 : ℝ) ^ ((n - 1) / 2) ≤
      (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) := by
    exact_mod_cast two_pow_div_two_le_cfDenSeq (n := n)
      (a := fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1)
      fun j hj1 hjn ↦ by simp only [hj1, hjn, and_self, ↓reduceDIte]; exact (w ⟨j -
          1, by omega⟩).property
  have h2N : (2 : ℝ) ^ N ≤
      (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧
          j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) ^ 2 := by
    have hpow : (2 : ℝ) ^ (2 * ((n - 1) / 2)) ≤
        (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then
          (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) ^ 2 := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hq_ge 2
    exact (pow_le_pow_right₀ (by norm_num) (by omega : N ≤ 2 * ((n - 1) / 2))).trans hpow
  have hden : (2 : ℝ) ^ N ≤
      (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) ^ 2 *
        (∏ i : Fin k.val, (v.val i : ℝ)) * B ^ ((n : ℝ) * hwxBeta m s (k.val + 1)) := by
    calc (2 : ℝ) ^ N ≤
          (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then
            (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) ^ 2 * 1 * 1 := by linarith
      _ ≤ _ := by gcongr
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hden

private lemma hwxUpper_cov {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B) (hs0 : 0 < s) (N : ℕ) :
    consecutiveProdConstSet m B ⊆
      ⋃ p : {p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val) //
        N + 2 ≤ p.1}, hwxUpperTube m B s p.val := by
  intro x hx
  obtain ⟨hx01, hfreq⟩ := mem_consecutiveProdConstSet_iff.mp hx
  have hirr : Irrational x := by
    rw [irrational_iff_frequently_one_le_cfDigit hx01]
    rw [frequently_atTop] at hfreq ⊢
    intro M₀
    obtain ⟨n, hn, hprod⟩ := hfreq (max M₀ 1)
    have hgt1 : (1 : ℝ) < ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) :=
      (one_lt_pow₀ hB (by omega)).trans_le hprod
    have hex : ∃ i ∈ Finset.Icc 1 m, 1 ≤ cfDigit x (n + i) := by
      by_contra hno; push Not at hno
      have h0 : ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) = 0 := by
        refine Finset.prod_eq_zero (i := 1) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) ?_
        have := hno 1 (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
        exact_mod_cast Nat.lt_one_iff.mp this
      linarith
    obtain ⟨i, hi, hdi⟩ := hex
    have hi1 := (Finset.mem_Icc.mp hi).1
    exact ⟨n + i, by omega, hdi⟩
  have h1_dig : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx01).mp hirr
  obtain ⟨n, hprod_n, hn_ge⟩ := (hfreq.and_eventually (eventually_ge_atTop (N + 2))).exists
  let K : Finset ℕ := (Finset.Icc 1 m).filter fun j ↦
    B ^ ((n : ℝ) * hwxBeta m s j) ≤ ∏ i ∈ Finset.Icc 1 j, (cfDigit x (n + i) : ℝ)
  have hm_mem : m ∈ K := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩
    rw [hwxBeta_self hm hs0, mul_one, Real.rpow_natCast]
    exact hprod_n
  let j₀ : ℕ := K.min' ⟨m, hm_mem⟩
  have hj₀_mem := Finset.min'_mem K ⟨m, hm_mem⟩
  have hj₀1 : 1 ≤ j₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1).1
  have hj₀m : j₀ ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_mem).1).2
  have hj₀_ge : B ^ ((n : ℝ) * hwxBeta m s j₀) ≤
      ∏ i ∈ Finset.Icc 1 j₀, (cfDigit x (n + i) : ℝ) := (Finset.mem_filter.mp hj₀_mem).2
  let k : Fin m := ⟨j₀ - 1, by omega⟩
  let w : Fin n → Ici (1 : ℕ) := fun i ↦ ⟨cfDigit x (i.val + 1), h1_dig (i.val + 1) (by omega)⟩
  let v : Fin k.val → ℕ := fun i ↦ cfDigit x (n + i.val + 1)
  have hv_prod : ∏ i : Fin k.val, (v i : ℝ) =
      ∏ i ∈ Finset.Icc 1 k.val, (cfDigit x (n + i) : ℝ) := by
    dsimp only [v]
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ (cfDigit x (n + i + 1) : ℝ))]
    refine Finset.prod_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega), by
        have := Finset.mem_Icc.mp hb; omega⟩)
      fun i _ ↦ by ring_nf
  have hv_mem : v ∈ hwxMidTuples m B s n k.val := by
    dsimp only [hwxMidTuples]
    split_ifs with hk0
    · rw [Nat.mem_boundedProdTuples_iff]
      refine ⟨fun i ↦ Fin.elim0 (hk0 ▸ i), ?_⟩
      rw [Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hk0 ▸ i)]
    · rw [Nat.mem_strictBoundedProdTuples_iff]
      refine ⟨fun i ↦ h1_dig _ (by omega), ?_⟩
      rw [hv_prod]
      by_contra hge; push Not at hge
      have hmin : j₀ ≤ k.val := Finset.min'_le K k.val
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)
      dsimp only [k] at hmin; omega
  have hprod_split : ∏ i ∈ Finset.Icc 1 j₀, (cfDigit x (n + i) : ℝ) =
      (∏ i : Fin k.val, (v i : ℝ)) * (cfDigit x (n + k.val + 1) : ℝ) := by
    have hIcc : Finset.Icc 1 j₀ = insert j₀ (Finset.Icc 1 k.val) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, k]; omega
    rw [hIcc, Finset.prod_insert (by simp [k]; omega), hv_prod, mul_comm,
      show n + k.val + 1 = n + j₀ by dsimp only [k]; omega]
  have hpv_pos : 0 < ∏ i : Fin k.val, (v i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (h1_dig _ (by omega))
  have hdig_ge : hwxUpperCutoff m B s n k.val v ≤ cfDigit x (n + k.val + 1) := by
    dsimp only [hwxUpperCutoff]
    refine max_le (h1_dig _ (by omega)) (Nat.ceil_le.mpr ?_)
    rw [div_le_iff₀ hpv_pos]
    rw [show k.val + 1 = j₀ by dsimp only [k]; omega]
    linarith [hprod_split ▸ hj₀_ge]
  refine Set.mem_iUnion.mpr ⟨⟨⟨n, k, w, ⟨v, hv_mem⟩⟩, hn_ge⟩, ?_⟩
  dsimp only [hwxUpperTube]
  rw [cylinderTailUnion_def]
  refine Set.mem_iUnion₂.mpr ⟨cfDigit x (n + k.val + 1), hdig_ge, ?_⟩
  refine mem_cylinder_of_cfDigit_eq hx01 (fun j hj1 hjle ↦ ?_) (fun j hj1 hjle ↦ ?_)
  · by_cases hje : j = n + k.val + 1
    · rw [hje, Function.update_self]; exact h1_dig _ (by omega)
    · rw [Function.update_of_ne hje]; exact one_le_hwxConcatSeq w (fun i ↦ h1_dig _ (by omega)) j
  · by_cases hje : j = n + k.val + 1
    · rw [hje, Function.update_self]
    · rw [Function.update_of_ne hje]
      by_cases hjn : j ≤ n
      · rw [hwxConcatSeq_left w v hj1 hjn]; dsimp only [w]; congr 1; omega
      · rw [hwxConcatSeq_mid w v (by omega) (by omega)]; dsimp only [v]; congr 1; omega

private lemma hwxUpper_mid_sum_le {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) (k : Fin m) :
    (∑' v : ↥(hwxMidTuples m B s n k.val),
        ENNReal.ofReal ((∏ i : Fin k.val, (v.val i : ℝ)) ^ (-s) *
          B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ)))) ≤
      ENNReal.ofReal ((1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m *
        B ^ (-hwxFactor m s * (n : ℝ))) := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hlogB_nn : 0 ≤ (n : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hB).le
  have htsum_eq : (∑' v : ↥(hwxMidTuples m B s n k.val),
      ENNReal.ofReal ((∏ i : Fin k.val, (v.val i : ℝ)) ^ (-s) *
        B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ)))) =
      ENNReal.ofReal (∑ v ∈ hwxMidTuples m B s n k.val,
        (∏ i : Fin k.val, (v i : ℝ)) ^ (-s) *
          B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ))) := by
    rw [tsum_fintype, Finset.sum_coe_sort (hwxMidTuples m B s n k.val)
      (fun v ↦ ENNReal.ofReal ((∏ i : Fin k.val, (v i : ℝ)) ^ (-s) *
        B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ)))),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  rw [htsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbal := hwxBeta_balance m hs0.ne' (by omega : 1 ≤ k.val + 1)
  simp only [Nat.add_sub_cancel] at hbal
  rcases Nat.eq_zero_or_pos k.val with hk0 | hk1
  · have hS0 : hwxMidTuples m B s n k.val = {fun i ↦ Fin.elim0 (hk0 ▸ i)} := by
      ext v; dsimp only [hwxMidTuples]
      simp only [hk0, ↓reduceIte, Nat.mem_boundedProdTuples_iff, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 (hk0 ▸ i), ?_⟩
      rintro rfl
      refine ⟨fun i ↦ Fin.elim0 (hk0 ▸ i), ?_⟩
      rw [Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hk0 ▸ i)]
    rw [hS0, Finset.sum_singleton, Finset.prod_eq_one fun i _ ↦ Fin.elim0 (hk0 ▸ i),
      Real.one_rpow, one_mul]
    rw [hk0, hwxBeta_zero, mul_zero, sub_zero] at hbal
    rw [show -(s * hwxBeta m s (k.val + 1)) * (n : ℝ) = -hwxFactor m s * (n : ℝ) by
      rw [hk0, hbal]]
    have h1C : 1 ≤ 1 / (1 - s) := (one_le_div h1s_pos).mpr (by linarith)
    have h1P : 1 ≤ (1 + (n : ℝ) * Real.log B) ^ m := one_le_pow₀ (by linarith)
    have hBnn : 0 ≤ B ^ (-hwxFactor m s * (n : ℝ)) := Real.rpow_nonneg hB_pos.le _
    calc B ^ (-hwxFactor m s * (n : ℝ))
        ≤ (1 / (1 - s)) * 1 * B ^ (-hwxFactor m s * (n : ℝ)) := by nlinarith
      _ ≤ (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m * B ^ (-hwxFactor m s * (n : ℝ)) := by
          gcongr
  · have hS_eq : hwxMidTuples m B s n k.val =
        Nat.strictBoundedProdTuples (B ^ ((n : ℝ) * hwxBeta m s k.val)) k.val := by
      dsimp only [hwxMidTuples]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [hS_eq, ← Finset.sum_mul]
    set X : ℝ := B ^ ((n : ℝ) * hwxBeta m s k.val)
    have hX1 : 1 ≤ X := Real.one_le_rpow hB.le
      (mul_nonneg (Nat.cast_nonneg n) (hwxBeta_nonneg hm hs0 hs1.le k.val))
    have hweighted := Nat.sum_inv_rpow_strictBoundedProdTuples hs0 hs1 hX1 hk1
    have hlogX : 1 + Real.log X ≤ 1 + (n : ℝ) * Real.log B := by
      have hβle : hwxBeta m s k.val ≤ 1 := hwxBeta_le_one hm hs0 hs1.le k.isLt.le
      have hlog_eq : Real.log X = (n : ℝ) * hwxBeta m s k.val * Real.log B :=
        Real.log_rpow hB_pos _
      rw [hlog_eq]
      have hlogB_nn' : 0 ≤ Real.log B := (Real.log_pos hB).le
      have : (n : ℝ) * hwxBeta m s k.val * Real.log B ≤ (n : ℝ) * 1 * Real.log B := by gcongr
      linarith
    have hlogX_nn : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX1]
    have hpow_log : (1 + Real.log X) ^ (k.val - 1) ≤ (1 + (n : ℝ) * Real.log B) ^ m :=
      (pow_le_pow_left₀ hlogX_nn hlogX _).trans
        (pow_le_pow_right₀ (by linarith) (by omega : k.val - 1 ≤ m))
    have hB_comb : X ^ (1 - s) * B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ)) =
        B ^ (-hwxFactor m s * (n : ℝ)) := by
      dsimp only [X]
      rw [← Real.rpow_mul hB_pos.le, ← Real.rpow_add hB_pos]
      congr 1; rw [← hbal]; ring
    calc (∑ v ∈ Nat.strictBoundedProdTuples X k.val, (∏ i : Fin k.val, (v i : ℝ)) ^ (-s)) *
            B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ))
        ≤ ((1 / (1 - s)) * X ^ (1 - s) * (1 + Real.log X) ^ (k.val - 1)) *
            B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hweighted (Real.rpow_nonneg hB_pos.le _)
      _ = (1 / (1 - s)) * (1 + Real.log X) ^ (k.val - 1) *
            (X ^ (1 - s) * B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ))) := by ring
      _ = (1 / (1 - s)) * (1 + Real.log X) ^ (k.val - 1) * B ^ (-hwxFactor m s * (n : ℝ)) := by
          rw [hB_comb]
      _ ≤ (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m * B ^ (-hwxFactor m s * (n : ℝ)) := by
          gcongr

private lemma hwxUpper_level_n_sum_le {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (hs0 : 0 < s) (hs1 : s < 1) (n : ℕ) :
    (∑' k : Fin m, ∑' wv : (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val),
        hwxUpperTerm m B s ⟨n, k, wv⟩) ≤
      ENNReal.ofReal ((m : ℝ) * (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
        hwxLevelSum m (Ici 1) B s n := by
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hlogB_nn : 0 ≤ (n : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hB).le
  have hk_bound : ∀ k : Fin m,
      (∑' wv : (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val),
        hwxUpperTerm m B s ⟨n, k, wv⟩) ≤
      ENNReal.ofReal ((1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
        hwxLevelSum m (Ici 1) B s n := by
    intro k
    rw [tsum_prod']
    have hsplit : ∀ (w : Fin n → Ici (1 : ℕ)),
        (∑' v : ↥(hwxMidTuples m B s n k.val), hwxUpperTerm m B s ⟨n, k, w, v⟩) ≤
        ENNReal.ofReal ((1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
          ENNReal.ofReal ((cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then
              (w ⟨j - 1, by omega⟩).val else 1) n : ℝ) ^ (-2 * s) *
            B ^ (-hwxFactor m s * (n : ℝ))) := by
      intro w
      set qn : ℝ :=
        (cfDenSeq (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then (w ⟨j - 1, by omega⟩).val else 1) n : ℝ)
      have hfac : ∀ v : ↥(hwxMidTuples m B s n k.val),
          hwxUpperTerm m B s ⟨n, k, w, v⟩ =
          ENNReal.ofReal (qn ^ (-2 * s)) *
            ENNReal.ofReal ((∏ i : Fin k.val, (v.val i : ℝ)) ^ (-s) *
              B ^ (-(s * hwxBeta m s (k.val + 1)) * (n : ℝ))) := fun v ↦ by
        dsimp only [hwxUpperTerm]
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      simp_rw [hfac]
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (hwxUpper_mid_sum_le hm hB hs0 hs1 n k) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    refine (tsum_le_tsum hsplit).trans_eq ?_
    rw [ENNReal.tsum_mul_left, hwxLevelSum_def]
  calc (∑' k : Fin m, ∑' wv : (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val),
          hwxUpperTerm m B s ⟨n, k, wv⟩)
      = ∑ k : Fin m, ∑' wv : (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val),
          hwxUpperTerm m B s ⟨n, k, wv⟩ := tsum_fintype _
    _ ≤ ∑ _k : Fin m, ENNReal.ofReal ((1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
          hwxLevelSum m (Ici 1) B s n := Finset.sum_le_sum fun k _ ↦ hk_bound k
    _ = ENNReal.ofReal ((m : ℝ) * (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
          hwxLevelSum m (Ici 1) B s n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1; congr 1; ring

private lemma summable_poly_mul_exp_neg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (m : ℕ) :
    Summable fun n : ℕ ↦ (1 + (n : ℝ) * a) ^ m * Real.exp (-c * (n : ℝ)) := by
  have he_lt : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-(c / 2))) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le he_lt
  have h0 : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ) * a) ^ m * Real.exp (-(c / 2) * (n : ℝ)))
      atTop (𝓝 0) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by positivity : 0 < c / 2) tendsto_natCast_atTop_atTop)
      exact h.congr fun n ↦ by simp [neg_mul]
    · have hbase : Tendsto
          (fun n : ℕ ↦ (1 + (n : ℝ) * a) * Real.exp (-(c / (2 * (m + 1))) * (n : ℝ)))
          atTop (𝓝 0) := by
        have hpos : 0 < c / (2 * ((m : ℝ) + 1)) := by positivity
        have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-(c / (2 * ((m : ℝ) + 1))) * (n : ℝ)))
            atTop (𝓝 0) := by
          have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop)
          exact h.congr fun n ↦ by simp [neg_mul]
        have h2 : Tendsto
            (fun n : ℕ ↦ (n : ℝ) * Real.exp (-(c / (2 * ((m : ℝ) + 1))) * (n : ℝ)))
            atTop (𝓝 0) := by
          have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
            (Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop)
          have h' := h.const_mul (c / (2 * ((m : ℝ) + 1)))⁻¹
          rw [mul_zero] at h'
          refine h'.congr fun n ↦ ?_
          simp only [Function.comp_def, pow_one, neg_mul]
          field_simp [hpos.ne']
        simpa using (h1.add (h2.const_mul a)).congr fun n ↦ by ring_nf
      have hpow : Tendsto
          (fun n : ℕ ↦ ((1 + (n : ℝ) * a) * Real.exp (-(c / (2 * (m + 1))) * (n : ℝ))) ^ m)
          atTop (𝓝 0) := by
        simpa [zero_pow hm.ne'] using hbase.pow m
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hpow
      rw [mul_pow, ← Real.exp_natCast_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hmul : (m : ℝ) * (c / (2 * ((m : ℝ) + 1))) ≤ c / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds zero_lt_one))
  refine (summable_nat_add_iff N₀).mp ?_
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_nat_add_iff N₀).mpr hgeom)
  have hle1 : (1 + ((n + N₀ : ℕ) : ℝ) * a) ^ m * Real.exp (-(c / 2) * ((n + N₀ : ℕ) : ℝ)) ≤ 1 :=
    (hN₀ (n + N₀) (by omega)).le
  have hexp : Real.exp (-c * ((n + N₀ : ℕ) : ℝ)) =
      Real.exp (-(c / 2) * ((n + N₀ : ℕ) : ℝ)) * (Real.exp (-(c / 2))) ^ (n + N₀) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
  rw [hexp, ← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le _) hle1

private lemma hwx_upper_bound_at_s {m : ℕ} (hm : 1 ≤ m) {B s : ℝ} (hB : 1 < B)
    (hs_lo : hwxCritDim m (Ici 1) B < s) (hs1 : s < 1) :
    dimH (consecutiveProdConstSet m B) ≤ ENNReal.ofReal s := by
  have hs0 : 0 < s := (lt_trans (by norm_num) (one_half_lt_hwxCritDim hm hB.le)).trans hs_lo
  obtain ⟨c, hc, hev_exp⟩ := eventually_hwxLevelSum_le_exp_of_hwxCritDim_lt hm hB.le hs_lo
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_exp
  have hsumm : Summable fun n : ℕ ↦
      ((m : ℝ) * (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) * Real.exp (-c * (n : ℝ)) := by
    have h := (summable_poly_mul_exp_neg (Real.log_pos hB).le hc m).mul_left
      ((m : ℝ) * (1 / (1 - s)))
    exact h.congr fun n ↦ by ring
  let M : ℝ≥0∞ := ENNReal.ofReal (∑' n : ℕ,
    ((m : ℝ) * (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) * Real.exp (-c * (n : ℝ)))
  let ι : ℕ → Type := fun N ↦
    {p : Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val) //
      max (N + 2) N₁ ≤ p.1}
  have hr_tend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum (ι := ι) hs0.le hr_tend
    (fun _ p ↦ hwxUpperTube m B s p.val) (M := M) ENNReal.ofReal_ne_top ?_ ?_ ?_
  · intro N p
    exact hwxUpperTube_ediam_le_scale hm hB hs0 hs1 N ⟨p.val, (le_max_left _ _).trans p.property⟩
  · intro N
    have hsub := hwxUpper_cov hm hB hs0 (max N N₁)
    refine hsub.trans ?_
    rintro x hx
    obtain ⟨⟨p, hp⟩, hxp⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨⟨p, ?_⟩, hxp⟩
    exact max_le (by omega) (by omega)
  · intro N
    have h1 : (∑' p : ι N, Metric.ediam (hwxUpperTube m B s p.val) ^ s) ≤
        ∑' p : ι N, hwxUpperTerm m B s p.val :=
      tsum_le_tsum fun p ↦ hwxUpperTube_ediam_rpow_le hm hB hs0 hs1 p.val
    let g : (Σ n : ℕ, Σ k : Fin m, (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val)) → ℝ≥0∞ :=
      fun p ↦ if N₁ ≤ p.1 then hwxUpperTerm m B s p else 0
    have h2 : (∑' p : ι N, hwxUpperTerm m B s p.val) ≤ ∑' p, g p := by
      have hle' : (∑' p : ι N, hwxUpperTerm m B s p.val) = ∑' p : ι N, g p.val :=
        tsum_congr fun p ↦ by
          simp only [g, (le_max_right _ _).trans p.property, ↓reduceIte]
      rw [hle']
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective g
    have h3 : (∑' p, g p) = ∑' n : ℕ, if N₁ ≤ n then
        ∑' k : Fin m, ∑' wv : (Fin n → Ici (1 : ℕ)) × ↥(hwxMidTuples m B s n k.val),
          hwxUpperTerm m B s ⟨n, k, wv⟩ else 0 := by
      rw [tsum_sigma']
      refine tsum_congr fun n ↦ ?_
      by_cases hn : N₁ ≤ n
      · simp only [g, hn, ↓reduceIte]; exact tsum_sigma' _
      · simp [g, hn]
    have hnn : ∀ n : ℕ, 0 ≤ ((m : ℝ) * (1 / (1 - s)) * (1 + (n : ℝ) * Real.log B) ^ m) *
        Real.exp (-c * (n : ℝ)) := fun n ↦ by
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hlog : 0 ≤ (n : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hB).le
      positivity
    refine (h1.trans h2).trans (h3.trans_le ?_)
    dsimp only [M]
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    refine tsum_le_tsum fun n ↦ ?_
    by_cases hn : N₁ ≤ n
    · simp only [hn, ↓reduceIte]
      refine (hwxUpper_level_n_sum_le hm hB hs0 hs1 n).trans ?_
      refine (mul_le_mul_right (hN₁ n hn) _).trans_eq ?_
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hlog : 0 ≤ (n : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg n) (Real.log_pos hB).le
      rw [← ENNReal.ofReal_mul (by positivity)]
    · simp [hn]

/-- **Pressure upper bound for consecutive partial-quotient products**: for `1 ≤ m` and `1 ≤ B`,
`dimH (consecutiveProdConstSet m B) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B)`. -/
theorem dimH_consecutiveProdConstSet_le {m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    dimH (consecutiveProdConstSet m B) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B) := by
  rcases eq_or_lt_of_le hB with rfl | hB1
  · rw [hwxCritDim_one hm, ENNReal.ofReal_one]; exact Dynamics.dimH_le_one _
  · by_contra! hgt
    have hlt1 : ENNReal.ofReal (hwxCritDim m (Ici 1) B) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (hwxCritDim_lt_one hm hB1)
    obtain ⟨u, hu_lo, hu_hi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (lt_min hgt hlt1)
    have hcrit_nn : 0 ≤ hwxCritDim m (Ici 1) B :=
      le_trans (by norm_num) (one_half_lt_hwxCritDim hm hB).le
    have hs_lo : hwxCritDim m (Ici 1) B < (u : ℝ) :=
      (ENNReal.ofReal_lt_coe_iff hcrit_nn).mp hu_lo
    have hs_hi : (u : ℝ) < 1 := by
      have hlt := lt_of_lt_of_le hu_hi (min_le_right _ _)
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt
    have hdim_gt : ENNReal.ofReal (u : ℝ) < dimH (consecutiveProdConstSet m B) := by
      simpa [ENNReal.ofReal_coe_nnreal] using lt_of_lt_of_le hu_hi (min_le_left _ _)
    exact not_le_of_gt hdim_gt (hwx_upper_bound_at_s hm hB1 hs_lo hs_hi)

/-- Upper bound for `consecutiveProdSet m ψ` whenever `∀ᶠ n, 0 < ψ n` and
`(Real.log B : EReal) ≤ expGrowthRate ψ` with `1 ≤ B`. -/
theorem dimH_consecutiveProdSet_le_of_le_expGrowthRate {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) {B : ℝ} (hB : 1 ≤ B)
    (hB_le : (Real.log B : EReal) ≤ expGrowthRate ψ) :
    dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B) := by
  rcases eq_or_lt_of_le hB with rfl | hB1
  · rw [hwxCritDim_one hm, ENNReal.ofReal_one]; exact Dynamics.dimH_le_one _
  · have hbound : ∀ B₁ ∈ Ioo (1 : ℝ) B,
        dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B₁) := by
      intro B₁ ⟨h1, hlt⟩
      have hlt_rate : (Real.log B₁ : EReal) < expGrowthRate ψ :=
        (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans h1) hlt)).trans_le hB_le
      have hsub : consecutiveProdSet m ψ ⊆ consecutiveProdConstSet m B₁ :=
        consecutiveProdSet_mono_of_eventually_le
          (eventually_pow_le_of_lt_expGrowthRate hψ (zero_lt_one.trans h1) hlt_rate)
      exact (dimH_mono hsub).trans (dimH_consecutiveProdConstSet_le hm h1.le)
    have htend : Tendsto (fun B₁ : ℝ ↦ ENNReal.ofReal (hwxCritDim m (Ici 1) B₁))
        (𝓝[<] B) (𝓝 (ENNReal.ofReal (hwxCritDim m (Ici 1) B))) := by
      have hcont : ContinuousWithinAt (hwxCritDim m (Ici 1)) (Ici 1) B :=
        continuousOn_hwxCritDim hm B hB
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hcont.tendsto.mono_left (nhdsWithin_le_of_mem
          (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
            ⟨Ioi 1, Ioi_mem_nhds hB1, fun x ⟨hx1, _⟩ ↦ hx1.le⟩))))
    have hev : ∀ᶠ B₁ in 𝓝[<] B,
        dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B₁) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hB1)] with B₁ hlt h1
      exact hbound B₁ ⟨h1, hlt⟩
    exact ge_of_tendsto htend hev

end UpperBound

/-! ### Super-Exponential Regime (`expGrowthRate ψ = ⊤`) -/

section SuperExponential

private lemma exists_factor_ge_of_pow_le_prod {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} {t : ℝ}
    (_ht : 0 ≤ t) (ha : ∀ i ∈ Finset.Icc 1 m, 0 ≤ a i)
    (hle : t ^ m ≤ ∏ i ∈ Finset.Icc 1 m, a i) :
    ∃ i ∈ Finset.Icc 1 m, t ≤ a i := by
  by_contra hno; push Not at hno
  have h1m : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
  have hprod_lt : ∏ i ∈ Finset.Icc 1 m, a i < t ^ m := by
    rw [← Finset.mul_prod_erase _ _ h1m]
    have herase : ∏ i ∈ (Finset.Icc 1 m).erase 1, a i ≤ t ^ (m - 1) := by
      have hcard : ((Finset.Icc 1 m).erase 1).card = m - 1 := by
        rw [Finset.card_erase_of_mem h1m, Nat.card_Icc]; omega
      calc ∏ i ∈ (Finset.Icc 1 m).erase 1, a i
          ≤ ∏ _i ∈ (Finset.Icc 1 m).erase 1, t :=
            Finset.prod_le_prod₀ (fun i hi ↦ ha i (Finset.mem_of_mem_erase hi))
              (fun i hi ↦ (hno i (Finset.mem_of_mem_erase hi)).le)
        _ = t ^ (m - 1) := by rw [Finset.prod_const, hcard]
    have ht_pos : 0 < t := lt_of_le_of_lt (ha 1 h1m) (hno 1 h1m)
    have hpow_eq : t * t ^ (m - 1) = t ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    calc a 1 * ∏ i ∈ (Finset.Icc 1 m).erase 1, a i
        ≤ a 1 * t ^ (m - 1) := mul_le_mul_of_nonneg_left herase (ha 1 h1m)
      _ < t * t ^ (m - 1) := mul_lt_mul_of_pos_right (hno 1 h1m) (pow_pos ht_pos _)
      _ = t ^ m := hpow_eq
  linarith

/-- Lower bound in the super-exponential regime: for `1 ≤ m` and `1 ≤ b`, if
`doubleExpGrowthRate ψ ≤ (Real.log b : EReal)`, then
`ENNReal.ofReal (1 / (1 + b)) ≤ dimH (consecutiveProdSet m ψ)`. -/
theorem le_dimH_consecutiveProdSet_of_doubleExpGrowthRate_le {m : ℕ} (hm : 1 ≤ m)
    {ψ : ℕ → ℝ} {b : ℝ} (hb : 1 ≤ b) (hle : doubleExpGrowthRate ψ ≤ (Real.log b : EReal)) :
    ENNReal.ofReal (1 / (1 + b)) ≤ dimH (consecutiveProdSet m ψ) := by
  have hbound : ∀ b' : ℝ, b < b' →
      ENNReal.ofReal (1 / (b' + 1)) ≤ dimH (consecutiveProdSet m ψ) := by
    intro b' hbb'
    have hb'1 : 1 < b' := hb.trans_lt hbb'
    have hlt : doubleExpGrowthRate ψ < (Real.log b' : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log (zero_lt_one.trans_le hb) hbb'))
    have hfreq := frequently_le_exp_pow_of_doubleExpGrowthRate_lt (zero_lt_one.trans hb'1) hlt
    have hsub : allSuperExpSingleSet b' (Real.exp 1) ⊆ consecutiveProdSet m ψ := by
      intro x hx
      obtain ⟨hx01, hall⟩ := mem_allSuperExpSingleSet_iff.mp hx
      have hirr : Irrational x := irrational_of_mem_allSuperExpSingleSet (Real.exp_pos 1) hx
      have h1_dig : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
        (irrational_iff_forall_one_le_cfDigit hx01).mp hirr
      refine ⟨hx01, hfreq.mono fun n hn ↦ ?_⟩
      have hpow : b' ^ n ≤ b' ^ (n + 1) := pow_le_pow_right₀ hb'1.le (Nat.le_succ n)
      have h1 : Real.exp (b' ^ n) ≤ (cfDigit x (n + 1) : ℝ) := by
        calc Real.exp (b' ^ n) ≤ Real.exp (b' ^ (n + 1)) := Real.exp_le_exp.mpr hpow
          _ = (Real.exp 1) ^ (b' ^ (n + 1)) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
          _ ≤ (cfDigit x (n + 1) : ℝ) := hall (n + 1) (Nat.succ_pos n)
      have hprod : (cfDigit x (n + 1) : ℝ) ≤ ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) := by
        have hmem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
        rw [← Finset.mul_prod_erase _ _ hmem]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _)
          (Finset.prod_induction _ (fun y ↦ (1 : ℝ) ≤ y)
            (fun _ _ ha hb₁ ↦ one_le_mul_of_one_le_of_one_le ha hb₁) le_rfl
            fun i hi ↦ by
              have hi1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).1
              exact_mod_cast h1_dig (n + i) (by omega))
      exact hn.trans (h1.trans hprod)
    exact (dimH_allSuperExpSingleSet hb'1 (Real.one_lt_exp_iff.mpr zero_lt_one)).symm.le.trans
      (dimH_mono hsub)
  have htend : Tendsto (fun b' : ℝ ↦ ENNReal.ofReal (1 / (b' + 1))) (𝓝[>] b)
      (𝓝 (ENNReal.ofReal (1 / (1 + b)))) := by
    have hcont : ContinuousAt (fun b' : ℝ ↦ ENNReal.ofReal (1 / (b' + 1))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith))
    rw [show 1 + b = b + 1 by ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun b' hb' ↦ hbound b' hb')

/-- Upper bound in the super-exponential regime: for `1 ≤ m` and `1 < b`, if
`(Real.log b : EReal) ≤ doubleExpGrowthRate ψ`, then
`dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (1 / (1 + b))`. -/
theorem dimH_consecutiveProdSet_le_of_le_doubleExpGrowthRate {m : ℕ} (hm : 1 ≤ m)
    {ψ : ℕ → ℝ} {b : ℝ} (hb : 1 < b) (hle : (Real.log b : EReal) ≤ doubleExpGrowthRate ψ) :
    dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (1 / (1 + b)) := by
  have hbound : ∀ b₂ ∈ Ioo (1 : ℝ) b,
      dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (1 / (b₂ + 1)) := by
    intro b₂ ⟨hb₂1, hb₂b⟩
    set b₁ : ℝ := (b₂ + b) / 2
    have hb₂_lt_b₁ : b₂ < b₁ := by dsimp only [b₁]; linarith
    have hb₁_lt_b : b₁ < b := by dsimp only [b₁]; linarith
    have hb₁_pos : 0 < b₁ := by linarith
    have hlt : (Real.log b₁ : EReal) < doubleExpGrowthRate ψ :=
      (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hb₁_pos hb₁_lt_b)).trans_le hle
    have hev_psi := eventually_exp_pow_le_of_lt_doubleExpGrowthRate hb₁_pos hlt
    have hr_lt : b₂ / b₁ < 1 := (div_lt_one hb₁_pos).mpr hb₂_lt_b₁
    have hmul_tend : Tendsto (fun n : ℕ ↦ ((m : ℝ) * b₂ ^ m) * (b₂ / b₁) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul ((m : ℝ) * b₂ ^ m)
    have hev_dom : ∀ᶠ n : ℕ in atTop, (m : ℝ) * b₂ ^ (n + m) ≤ b₁ ^ n := by
      refine (hmul_tend.eventually (gt_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
      have hb₁n : 0 < b₁ ^ n := pow_pos hb₁_pos n
      have h1 : ((m : ℝ) * b₂ ^ m) * (b₂ ^ n / b₁ ^ n) < 1 := by
        simpa [div_pow] using hn
      have h2 := (mul_lt_mul_of_pos_right h1 hb₁n).le
      rw [one_mul, mul_assoc, div_mul_cancel₀ _ hb₁n.ne', mul_assoc, ← pow_add, add_comm m n] at h2
      exact h2
    have hsub : consecutiveProdSet m ψ ⊆ superExpSingleSet b₂ (Real.exp 1) := by
      intro x ⟨hx01, hfreq⟩
      rw [mem_superExpSingleSet_iff]
      refine ⟨hx01, ?_⟩
      rw [frequently_atTop]
      intro N₀
      obtain ⟨n, ⟨⟨hprod, hpsi, hdom⟩, hn_ge⟩⟩ :=
        ((hfreq.and_eventually (hev_psi.and hev_dom)).and_eventually
          (eventually_ge_atTop N₀)).exists
      have hpow_le : (Real.exp (b₂ ^ (n + m))) ^ m ≤
          ∏ i ∈ Finset.Icc 1 m, (cfDigit x (n + i) : ℝ) := by
        rw [← Real.exp_natCast_mul]
        exact (Real.exp_le_exp.mpr hdom).trans (hpsi.trans hprod)
      obtain ⟨i, hi, hdi⟩ := exists_factor_ge_of_pow_le_prod hm (Real.exp_pos _).le
        (fun i _ ↦ Nat.cast_nonneg _) hpow_le
      have hi1 := (Finset.mem_Icc.mp hi).1
      have him := (Finset.mem_Icc.mp hi).2
      refine ⟨n + i, by omega, ?_⟩
      rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      exact (Real.exp_le_exp.mpr (pow_le_pow_right₀ hb₂1.le (by omega))).trans hdi
    exact (dimH_mono hsub).trans
      (dimH_superExpSingleSet hb₂1 (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  have htend : Tendsto (fun b₂ : ℝ ↦ ENNReal.ofReal (1 / (b₂ + 1))) (𝓝[<] b)
      (𝓝 (ENNReal.ofReal (1 / (1 + b)))) := by
    have hcont : ContinuousAt (fun b₂ : ℝ ↦ ENNReal.ofReal (1 / (b₂ + 1))) b :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith))
    rw [show 1 + b = b + 1 by ring]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ b₂ in 𝓝[<] b,
      dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (1 / (b₂ + 1)) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb)] with b₂ hlt h1
    exact hbound b₂ ⟨h1, hlt⟩
  exact ge_of_tendsto htend hev

/-- Exact Hausdorff dimension `1 / (1 + b)` when `doubleExpGrowthRate ψ = Real.log b` (`1 < b`). -/
theorem dimH_consecutiveProdSet_of_doubleExp_gt_one {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    {b : ℝ} (hb : 1 < b) (hd : doubleExpGrowthRate ψ = (Real.log b : EReal)) :
    dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (1 / (1 + b)) :=
  le_antisymm
    (dimH_consecutiveProdSet_le_of_le_doubleExpGrowthRate hm hb hd.ge)
    (le_dimH_consecutiveProdSet_of_doubleExpGrowthRate_le hm hb.le hd.le)

/-- Exact Hausdorff dimension `1 / 2` when `expGrowthRate ψ = ⊤` and
`doubleExpGrowthRate ψ ≤ 0` (the `b = 1` super-exponential boundary). -/
theorem dimH_consecutiveProdSet_of_doubleExp_le_zero {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hψ : ∀ᶠ n in atTop, 0 < ψ n) (hexp : expGrowthRate ψ = ⊤)
    (hd : doubleExpGrowthRate ψ ≤ 0) :
    dimH (consecutiveProdSet m ψ) = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ ?_
  · have hbound : ∀ B : ℝ, 1 ≤ B →
        dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (hwxCritDim m (Ici 1) B) := fun B hB ↦
      dimH_consecutiveProdSet_le_of_le_expGrowthRate hm hψ hB (hexp ▸ le_top)
    have htend : Tendsto (fun B : ℝ ↦ ENNReal.ofReal (hwxCritDim m (Ici 1) B))
        atTop (𝓝 (ENNReal.ofReal (1 / 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_hwxCritDim_atTop hm)
    exact ge_of_tendsto htend ((eventually_ge_atTop (1 : ℝ)).mono hbound)
  · have h1 := le_dimH_consecutiveProdSet_of_doubleExpGrowthRate_le hm (b := 1) le_rfl
      (by simpa [Real.log_one] using hd)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h1

/-- Exact Hausdorff dimension `0` when `doubleExpGrowthRate ψ = ⊤` (`b = ∞`). -/
theorem dimH_consecutiveProdSet_of_doubleExp_top {m : ℕ} (hm : 1 ≤ m) {ψ : ℕ → ℝ}
    (hd : doubleExpGrowthRate ψ = ⊤) :
    dimH (consecutiveProdSet m ψ) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  have hbound : ∀ b : ℝ, 1 < b →
      dimH (consecutiveProdSet m ψ) ≤ ENNReal.ofReal (1 / (1 + b)) := fun b hb ↦
    dimH_consecutiveProdSet_le_of_le_doubleExpGrowthRate hm hb (hd ▸ le_top)
  have htend : Tendsto (fun b : ℝ ↦ ENNReal.ofReal (1 / (1 + b))) atTop (𝓝 0) := by
    have hadd : Tendsto (fun b : ℝ ↦ 1 + b) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero.comp hadd |>.congr fun b ↦ (one_div _).symm)
  exact ge_of_tendsto htend ((eventually_gt_atTop (1 : ℝ)).mono hbound)

end SuperExponential

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete upper-bound witness at `m = 2, B = 1` and `m = 2, B = 2`. -/
theorem consecutiveProdConstSet_upper_witness :
    dimH (consecutiveProdConstSet 2 1) ≤ 1 ∧
      dimH (consecutiveProdConstSet 2 2) ≤ ENNReal.ofReal (hwxCritDim 2 (Ici 1) 2) := by
  refine ⟨?_, dimH_consecutiveProdConstSet_le (by omega) (by norm_num)⟩
  simpa [hwxCritDim_one (by omega : 1 ≤ 2)] using
    dimH_consecutiveProdConstSet_le (m := 2) (by omega) (B := 1) le_rfl

/-- Concrete super-exponential evaluation: for `ψ n = Real.exp (2 ^ n)`,
`doubleExpGrowthRate ψ = Real.log 2` and `dimH (consecutiveProdSet 2 ψ) = 1 / 3`. -/
theorem consecutiveProdSet_doubleExp_two_witness :
    doubleExpGrowthRate (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n)) = (Real.log 2 : EReal) ∧
      dimH (consecutiveProdSet 2 (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n))) =
        ENNReal.ofReal (1 / 3) := by
  have hd : doubleExpGrowthRate (fun n : ℕ ↦ Real.exp ((2 : ℝ) ^ n)) = (Real.log 2 : EReal) := by
    rw [doubleExpGrowthRate_def]
    have hev : (fun n : ℕ ↦ if 1 < Real.exp ((2 : ℝ) ^ n) then
        ((Real.log (Real.log (Real.exp ((2 : ℝ) ^ n))) / (n : ℝ) : ℝ) : EReal) else ⊥) =ᶠ[atTop]
        fun _ : ℕ ↦ (Real.log 2 : EReal) := by
      refine (eventually_ge_atTop 1).mono fun n hn ↦ ?_
      have h1 : 1 < Real.exp ((2 : ℝ) ^ n) := Real.one_lt_exp_iff.mpr (by positivity)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [h1, ↓reduceIte, Real.log_exp, Real.log_pow]
      congr 1; field_simp [hn0]
    rw [liminf_congr hev, liminf_const]
  refine ⟨hd, ?_⟩
  simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
    dimH_consecutiveProdSet_of_doubleExp_gt_one (by omega : 1 ≤ 2) (by norm_num : (1 : ℝ) < 2) hd

end Witnesses

end GenContFract
