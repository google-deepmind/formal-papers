module

public import PaperLib.Analysis.Gabor.Basic

import PaperLib.Analysis.Gabor.ZakTransform
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

/-!
# Gabor Analysis: Phase-Space Subset Systems, the HRT Conjecture, and Linear Independence

Time-frequency shift systems over arbitrary subsets of phase space $\mathbb{R}^2$, the canonical
Heil–Ramanathan–Topiwala (HRT) open conjecture (`Prop`), and unconditional linear independence
theorems under standard Lean axioms for nontrivial finite exponential sums (`ae_ne_zero_exp_sum`,
`linearIndependent_exp_mul_I`), collinear and two-point configurations
(`heil_ramanathan_topiwala_same_translate`, `heil_ramanathan_topiwala_same_modulate`,
`heil_ramanathan_topiwala_collinear`, `heil_ramanathan_topiwala_pair`), and integer or
integer-density rectangular lattices via the unitary Zak transform (`linnell_int_lattice`,
`linnell_scaled_int_lattice`, `linearIndependent_gaborSystemLp_one_one`).

## Main declarations

- Subset Gabor systems (`Gabor`): `gaborSubsetSystemLp`, `gaborSubsetSystemLp_def`,
  `gaborSubsetSystemLp_apply`, `linearIndependent_gaborSubsetSystemLp_mono`,
  `not_linearIndependent_gaborSubsetSystemLp_zero`.
- HRT conjecture (`Gabor`): `HRTConjecture`, `hrtConjecture_def`, `hrtConjecture_iff`,
  `HRTConjecture.linearIndependent_finset`, `HRTConjecture.linearIndependent_of_injective`,
  `HRTConjecture.linearIndependent_neg_modulate`.
- Unconditional HRT cases (`Gabor`): `ae_ne_zero_exp_sum`, `linearIndependent_exp_mul_I`,
  `heil_ramanathan_topiwala_same_translate`, `heil_ramanathan_topiwala_same_modulate`,
  `heil_ramanathan_topiwala_collinear`, `heil_ramanathan_topiwala_pair`, `linnell_int_lattice`,
  `linnell_scaled_int_lattice`, `linearIndependent_gaborSystemLp_one_one`.

## References

* Kasso A. Okoudjou, Vignon Oussa, *The HRT conjecture for two classes of special
  configurations*, arXiv:2110.04053 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### 1. Arbitrary Phase-Space Subset Gabor Systems -/

/-- The Gabor system `{M_{p.2} T_{p.1} g}_{p ∈ Λ}` in `L²(ℝ, ℂ)` over `Λ ⊆ ℝ × ℝ`. -/
def gaborSubsetSystemLp (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ)) :
    ↥Λ → Lp ℂ 2 (volume : Measure ℝ) := fun p ↦ timeFreqShiftLp p.val.1 p.val.2 g

/-- Definitional unfolding of `Gabor.gaborSubsetSystemLp`. -/
theorem gaborSubsetSystemLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Λ : Set (ℝ × ℝ)) :
    gaborSubsetSystemLp g Λ = fun p ↦ timeFreqShiftLp p.val.1 p.val.2 g := by rfl

/-- Pointwise evaluation of `Gabor.gaborSubsetSystemLp` at `p : ↥Λ`. -/
@[simp, grind =] theorem gaborSubsetSystemLp_apply (g : Lp ℂ 2 (volume : Measure ℝ))
    (Λ : Set (ℝ × ℝ)) (p : ↥Λ) : gaborSubsetSystemLp g Λ p = timeFreqShiftLp p.val.1 p.val.2 g := by
  rfl

/-- Restricting a linearly independent phase-space Gabor system to `Λ₁ ⊆ Λ₂` preserves
`ℂ`-linear independence. -/
theorem linearIndependent_gaborSubsetSystemLp_mono {g : Lp ℂ 2 (volume : Measure ℝ)}
    {Λ₁ Λ₂ : Set (ℝ × ℝ)} (hsub : Λ₁ ⊆ Λ₂)
    (hli : LinearIndependent ℂ (gaborSubsetSystemLp g Λ₂)) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ₁) :=
  hli.comp (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Sharpness witness for `g ≠ 0`: on any nonempty `Λ ⊆ ℝ × ℝ`, `gaborSubsetSystemLp 0 Λ` is
not linearly independent. -/
theorem not_linearIndependent_gaborSubsetSystemLp_zero {Λ : Set (ℝ × ℝ)} (hΛ : Λ.Nonempty) :
    ¬ LinearIndependent ℂ (gaborSubsetSystemLp 0 Λ) := by
  obtain ⟨p, hp⟩ := hΛ; exact fun hli ↦ hli.ne_zero (⟨p, hp⟩ : ↥Λ) (by simp)

/-! ### 2. The Heil–Ramanathan–Topiwala Conjecture -/

/-- **Heil–Ramanathan–Topiwala (HRT) Conjecture** (C. Heil, J. Ramanathan, and P. Topiwala,
"Linear independence of time-frequency translates", *Proc. Amer. Math. Soc.* **124** (1996),
no. 9, 2787–2795): for every finite subset `Λ ⊆ ℝ × ℝ` and every nonzero window `g ∈ L²(ℝ, ℂ)`,
the family `{M_y T_x g}_{(x, y) ∈ Λ}` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
def HRTConjecture : Prop :=
  ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (g : Lp ℂ 2 (volume : Measure ℝ)), g ≠ 0 → LinearIndependent ℂ (gaborSubsetSystemLp g Λ)

/-- Definitional equality for `Gabor.HRTConjecture`. -/
theorem hrtConjecture_def : HRTConjecture = ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (g : Lp ℂ 2 (volume : Measure ℝ)), g ≠ 0 →
      LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by rfl

/-- Unfolding equivalence for `Gabor.HRTConjecture`. -/
@[simp, grind =] theorem hrtConjecture_iff : HRTConjecture ↔ ∀ (Λ : Set (ℝ × ℝ)), Λ.Finite →
    ∀ (g : Lp ℂ 2 (volume : Measure ℝ)), g ≠ 0 →
      LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := Iff.rfl

/-- Specialization of `HRTConjecture` to a `Finset (ℝ × ℝ)` of time-frequency nodes. -/
theorem HRTConjecture.linearIndependent_finset (h : HRTConjecture) (Λ : Finset (ℝ × ℝ))
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (fun p : ↥Λ ↦ timeFreqShiftLp p.val.1 p.val.2 g) :=
  (h (Λ : Set (ℝ × ℝ)) Λ.finite_toSet g hg).comp
      (fun p : ↥Λ ↦ ⟨p.val, Finset.mem_coe.mpr p.property⟩)
    (fun _ _ hpq ↦ Subtype.ext (congrArg Subtype.val hpq))

/-- Specialization of `HRTConjecture` to any finite index type `ι` injecting into `ℝ × ℝ`. -/
theorem HRTConjecture.linearIndependent_of_injective (h : HRTConjecture) {ι : Type*} [Finite ι]
    {p : ι → ℝ × ℝ} (hp : Function.Injective p) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (fun i : ι ↦ timeFreqShiftLp (p i).1 (p i).2 g) :=
  (h (Set.range p) (Set.finite_range p) g hg).comp (Set.rangeFactorization p)
    (fun _ _ hij ↦ hp (congrArg Subtype.val hij))

/-- Under `HRTConjecture`, negating the frequency coordinates `(x, y) ↦ (x, -y)` over any finite
subset `Λ ⊆ ℝ × ℝ` yields a `ℂ`-linearly independent family `{M_{-y} T_x g}_{(x, y) ∈ Λ}`. -/
theorem HRTConjecture.linearIndependent_neg_modulate (h : HRTConjecture) {Λ : Set (ℝ × ℝ)}
    (hΛ : Λ.Finite) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (fun p : ↥Λ ↦ timeFreqShiftLp p.val.1 (-p.val.2) g) := by
  have : Finite ↥Λ := hΛ.to_subtype
  refine h.linearIndependent_of_injective (p := fun p : ↥Λ ↦ (p.val.1, -p.val.2))
    (fun p q hpq ↦ ?_) hg
  exact Subtype.ext (Prod.ext (Prod.mk.inj hpq).1 (neg_injective (Prod.mk.inj hpq).2))

/-! ### 3. Zero-Measure Zero Sets of Nonzero Exponential Sums -/

private lemma countable_zeros_of_differentiable_ne_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hne : F ≠ 0) : ({z : ℂ | F z = 0}).Countable := by
  have hA : AnalyticOnNhd ℂ F univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hF
  have hisol : ∀ z ∈ {ζ : ℂ | F ζ = 0}, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, F w = 0 → w = z := fun z _ ↦ by
    rcases (hA z trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_loc
    · exact False.elim (hne (funext fun w ↦ hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ trivial hzero (mem_univ w)))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_loc
      obtain ⟨r, hr, hball⟩ := hne_loc
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun w hw hFw ↦ ?_⟩
      by_contra hne_wz; exact hball (Metric.mem_ball.mp hw) hne_wz hFw
  rw [show ({ζ : ℂ | F ζ = 0}) = ⋃ k : ℕ, ({ζ : ℂ | F ζ = 0} ∩ Metric.closedBall 0 k) by
    ext ζ; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_closedBall,
      dist_zero_right]
    exact ⟨fun h ↦ ⟨Nat.ceil ‖ζ‖, h, Nat.le_ceil ‖ζ‖⟩, fun ⟨_, h, _⟩ ↦ h⟩]
  refine Set.countable_iUnion fun k ↦ ?_
  have hK : IsCompact ({ζ : ℂ | F ζ = 0} ∩ Metric.closedBall 0 k) :=
    (isCompact_closedBall (0 : ℂ) k).inter_left (isClosed_eq hF.continuous continuous_const)
  choose U hU_open hzU hU_uniq using hisol
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : {ζ : ℂ | F ζ = 0} ↦ U z.val z.property)
    (fun z ↦ hU_open z.val z.property) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz.1⟩, hzU z hz.1⟩)
  exact ((t.finite_toSet.image Subtype.val).subset fun w hw ↦ by
    obtain ⟨z, hz_mem, hwU⟩ := mem_iUnion₂.mp (ht hw)
    exact ⟨z, hz_mem, (hU_uniq z.val z.property w hwU hw.1).symm⟩).countable

private lemma entire_exp_sum_ne_zero {S : Finset ℝ} (hS : S.Nonempty) {c : ℝ → ℂ}
    (hc : ∀ ω ∈ S, c ω ≠ 0) :
    (fun z : ℂ ↦ ∑ ω ∈ S, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)) ≠ 0 := by
  let ωMax : ℝ := S.max' hS
  have hωMax : ωMax ∈ S := Finset.max'_mem S hS
  have hlim : Tendsto (fun y : ℝ ↦
      Complex.exp (-(2 * Real.pi * ωMax * y : ℝ)) *
        ∑ ω ∈ S, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (-Complex.I * (y : ℂ))))
      atTop (𝓝 (c ωMax)) := by
    have hrew : ∀ y : ℝ, Complex.exp (-(2 * Real.pi * ωMax * y : ℝ)) *
        ∑ ω ∈ S, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (-Complex.I * (y : ℂ))) =
        c ωMax + ∑ ω ∈ S.erase ωMax,
          c ω * Complex.exp ((2 * Real.pi * (ω - ωMax) * y : ℝ) : ℂ) := fun y ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase S _ hωMax]; congr 1
      · rw [mul_left_comm, ← Complex.exp_add, show (-(2 * Real.pi * ωMax * y : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * (ωMax : ℂ) * (-Complex.I * (y : ℂ)) = 0 by
          push_cast; linear_combination -2 * (Real.pi : ℂ) * (ωMax : ℂ) * (y : ℂ) * Complex.I_sq,
          Complex.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast
        linear_combination -2 * (Real.pi : ℂ) * (ω : ℂ) * (y : ℂ) * Complex.I_sq
    simp_rw [hrew]; rw [show 𝓝 (c ωMax) = 𝓝 (c ωMax + ∑ _ ∈ S.erase ωMax, (0 : ℂ)) by simp]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun ω hω ↦ ?_)
    have hω_lt : ω < ωMax := lt_of_le_of_ne
      (Finset.le_max' S ω (Finset.mem_of_mem_erase hω)) (Finset.ne_of_mem_erase hω)
    have hexp_r : Tendsto (fun y : ℝ ↦ Real.exp (2 * Real.pi * (ω - ωMax) * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id)
    have hexp_c : Tendsto (fun y : ℝ ↦ Complex.exp ((2 * Real.pi * (ω - ωMax) * y : ℝ) : ℂ))
        atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hexp_r).congr (fun y ↦ by
        simp only [Function.comp_apply, Complex.ofReal_exp]) |>.trans (by simp)
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp_c
  obtain ⟨y, hy⟩ := (hlim.eventually_ne (hc ωMax hωMax)).exists
  intro hzero; have hval := congrFun hzero (-Complex.I * (y : ℂ))
  simp only [Pi.zero_apply] at hval; exact hy (by rw [hval, mul_zero])

/-- Any finite exponential sum `t ↦ ∑ ω ∈ S, c ω * exp (2π i ω t)` on `ℝ` with at least one
nonzero coefficient `c ω ≠ 0` (`ω ∈ S`) is nonzero almost everywhere wrt Lebesgue `volume`. -/
theorem ae_ne_zero_exp_sum {S : Finset ℝ} {c : ℝ → ℂ} (hS : ∃ ω ∈ S, c ω ≠ 0) :
    ∀ᵐ t : ℝ ∂volume,
      ∑ ω ∈ S, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ)) ≠ 0 := by
  classical
  let S' : Finset ℝ := S.filter fun ω ↦ c ω ≠ 0
  obtain ⟨ω₀, hω₀S, hcω₀⟩ := hS
  have hS' : S'.Nonempty := ⟨ω₀, Finset.mem_filter.mpr ⟨hω₀S, hcω₀⟩⟩
  have hsum_eq : ∀ z : ℂ, ∑ ω ∈ S, c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) =
      ∑ ω ∈ S', c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z) := fun z ↦
    (Finset.sum_filter_of_ne fun _ _ hne ↦ left_ne_zero_of_mul hne).symm
  let F : ℂ → ℂ := fun z ↦ ∑ ω ∈ S', c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)
  have hF_diff : Differentiable ℂ F := by
    change Differentiable ℂ
      (fun z : ℂ ↦ ∑ ω ∈ S', c ω * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * z)); fun_prop
  have hF_ne : F ≠ 0 := entire_exp_sum_ne_zero hS' fun _ hω ↦ (Finset.mem_filter.mp hω).2
  have hae : ∀ᵐ t : ℝ ∂volume, F (t : ℂ) ≠ 0 := ae_iff.mpr (by
    simpa only [Set.preimage, Set.mem_ofPred_eq, not_not] using
      ((countable_zeros_of_differentiable_ne_zero hF_diff hF_ne).preimage
        Complex.ofReal_injective).measure_zero (volume : Measure ℝ))
  exact hae.mono fun t ht ↦ by rwa [hsum_eq (t : ℂ)]

/-- Continuous planar characters `ω ↦ (fun t : ℝ ↦ exp (2π i ω t))` indexed by `ω ∈ ℝ` are
`ℂ`-linearly independent in `ℝ → ℂ`. -/
theorem linearIndependent_exp_mul_I : LinearIndependent ℂ
    (fun ω : ℝ ↦ fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) := by
  rw [linearIndependent_iff]; intro l hl; by_contra hl_ne
  obtain ⟨ω₀, hω₀⟩ := Finsupp.support_nonempty_iff.mpr hl_ne
  obtain ⟨t, ht⟩ := (ae_ne_zero_exp_sum (S := l.support) (c := l)
    ⟨ω₀, hω₀, Finsupp.mem_support_iff.mp hω₀⟩).exists
  have hval := congrFun hl t; simp only [Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval; exact ht hval

/-! ### 4. Unconditional Collinear Linear Independence (Heil–Ramanathan–Topiwala) -/

private lemma linearIndependent_linearIsometryEquiv_iff {ι E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (e : E₁ ≃ₗᵢ[ℂ] E₂) {v : ι → E₁} :
    LinearIndependent ℂ (fun i ↦ e (v i)) ↔ LinearIndependent ℂ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map' e.toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)⟩
  have h' := h.map' e.symm.toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  convert h' using 1; ext i; exact (e.symm_apply_apply (v i)).symm

private lemma linearIndependent_smul_iff {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    {v : ι → E} {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) :
    LinearIndependent ℂ (fun i ↦ c i • v i) ↔ LinearIndependent ℂ v := by
  classical
  simp only [linearIndependent_iff']
  refine ⟨fun hli s a hsum i hi ↦ ?_, fun hli s a hsum i hi ↦ ?_⟩
  · have hsum' : ∑ j ∈ s, (a j * (c j)⁻¹) • (c j • v j) = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hc j), mul_one]).trans hsum
    exact (mul_eq_zero.mp (hli s _ hsum' i hi)).resolve_right (inv_ne_zero (hc i))
  · have hsum' : ∑ j ∈ s, (a j * c j) • v j = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]).trans hsum
    exact (mul_eq_zero.mp (hli s _ hsum' i hi)).resolve_right (hc i)

private lemma coeFn_sum_smul_modulateLp (S : Finset ℝ) (c : ℝ → ℂ)
    (h : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ b ∈ S, c b • modulateLp b h) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦
      (∑ b ∈ S, c b * Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (t : ℂ))) * h t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_mul]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  | @insert b S hb ih =>
    rw [Finset.sum_insert hb]
    filter_upwards [Lp.coeFn_add (c b • modulateLp b h) (∑ b' ∈ S, c b' • modulateLp b' h),
      Lp.coeFn_smul (c b) (modulateLp b h), coeFn_modulateLp b h, ih] with t hadd hsmul hmod hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmod, modulateFun_apply, hsum,
      Finset.sum_insert hb]; ring

private lemma linearIndependent_modulateLp {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : h ≠ 0) :
    LinearIndependent ℂ (fun b : ℝ ↦ modulateLp b h) := by
  rw [linearIndependent_iff]; intro l hl; by_contra hl_ne
  obtain ⟨b₀, hb₀⟩ := Finsupp.support_nonempty_iff.mpr hl_ne
  have hl_sum : ∑ b ∈ l.support, l b • modulateLp b h = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hae_exp := ae_ne_zero_exp_sum (S := l.support) (c := l)
    ⟨b₀, hb₀, Finsupp.mem_support_iff.mp hb₀⟩
  have hzero_sum : (⇑(∑ b ∈ l.support, l b • modulateLp b h) : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [hl_sum]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  exact hh (Lp.ext (by
    filter_upwards [coeFn_sum_smul_modulateLp l.support l h, hzero_sum, hae_exp,
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t h1 h2 hne h0
    rw [h0]; exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hne))

/-- **Vertical-line HRT theorem**: if `Λ ⊆ ℝ × ℝ` lies on a vertical line `p.1 = x₀`, then for
every nonzero `g ∈ L²(ℝ, ℂ)`, `gaborSubsetSystemLp g Λ` is `ℂ`-linearly independent. -/
theorem heil_ramanathan_topiwala_same_translate {Λ : Set (ℝ × ℝ)} {x₀ : ℝ}
    (hΛ : ∀ p ∈ Λ, p.1 = x₀) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  have htr_ne : translateLp x₀ g ≠ 0 := fun h0 ↦
    hg ((translateLp x₀).injective (by simpa only [map_zero] using h0))
  rw [show gaborSubsetSystemLp g Λ = fun p : ↥Λ ↦ modulateLp p.val.2 (translateLp x₀ g) from
    funext fun p ↦ by rw [gaborSubsetSystemLp_apply, hΛ p.val p.property, timeFreqShiftLp_apply]]
  exact (linearIndependent_modulateLp htr_ne).comp (fun p : ↥Λ ↦ p.val.2) fun p q hpq ↦
    Subtype.ext (Prod.ext ((hΛ p.val p.property).trans (hΛ q.val q.property).symm) hpq)

/-- **Horizontal-line HRT theorem**: if `Λ ⊆ ℝ × ℝ` lies on a horizontal line `p.2 = y₀`, then
for every nonzero `g ∈ L²(ℝ, ℂ)`, `gaborSubsetSystemLp g Λ` is `ℂ`-linearly independent. -/
theorem heil_ramanathan_topiwala_same_modulate {Λ : Set (ℝ × ℝ)} {y₀ : ℝ}
    (hΛ : ∀ p ∈ Λ, p.2 = y₀) {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  have hFg : F g ≠ 0 := fun h0 ↦ hg (F.injective (by simpa only [map_zero] using h0))
  rw [← linearIndependent_linearIsometryEquiv_iff F, show (fun p : ↥Λ ↦
      F (gaborSubsetSystemLp g Λ p)) = fun p : ↥Λ ↦
        Complex.exp (2 * Real.pi * Complex.I * (p.val.1 : ℂ) * (p.val.2 : ℂ)) •
          timeFreqShiftLp p.val.2 (-p.val.1) (F g) from funext fun p ↦
        fourierTransform_timeFreqShiftLp p.val.1 p.val.2 g,
    linearIndependent_smul_iff (fun _ ↦ Complex.exp_ne_zero _)]
  have hΛ' : ∀ r ∈ (fun q : ℝ × ℝ ↦ (q.2, -q.1)) '' Λ, r.1 = y₀ := by
    rintro _ ⟨q, hq, rfl⟩; exact hΛ q hq
  exact (heil_ramanathan_topiwala_same_translate hΛ' hFg).comp
    (fun p : ↥Λ ↦ ⟨(p.val.2, -p.val.1), ⟨p.val, p.property, rfl⟩⟩) fun p q hpq ↦
      Subtype.ext (Prod.ext (neg_injective (Prod.mk.inj (congrArg Subtype.val hpq)).2)
        (Prod.mk.inj (congrArg Subtype.val hpq)).1)

private def quadChirpFun (s t : ℝ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (s : ℂ) * (t : ℂ) ^ 2)

private lemma norm_quadChirpFun (s t : ℝ) : ‖quadChirpFun s t‖ = 1 := by
  rw [quadChirpFun, show (Real.pi : ℂ) * Complex.I * (s : ℂ) * (t : ℂ) ^ 2 =
    ((Real.pi * s * t ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma memLp_top_quadChirpFun (s : ℝ) : MemLp (quadChirpFun s) ⊤ (volume : Measure ℝ) :=
  have hc : Continuous (quadChirpFun s) := by
    change Continuous fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * (s : ℂ) * (t : ℂ) ^ 2)
    fun_prop
  memLp_top_of_bound hc.aestronglyMeasurable 1 (.of_forall fun t ↦ (norm_quadChirpFun s t).le)

private def quadChirpSymbol (s : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_quadChirpFun s).toLp (quadChirpFun s)

private lemma coeFn_quadChirpSymbol (s : ℝ) :
    (⇑(quadChirpSymbol s) : ℝ → ℂ) =ᵐ[volume] quadChirpFun s :=
  (memLp_top_quadChirpFun s).coeFn_toLp

private lemma quadChirpSymbol_comp_cancel (s₁ s₂ : ℝ) (h : s₁ + s₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (p := 2) (quadChirpSymbol s₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (p := 2) (quadChirpSymbol s₂) =
        ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(quadChirpSymbol s₁ * quadChirpSymbol s₂) : ℝ → ℂ) =ᵐ[volume] fun _ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (quadChirpSymbol s₁) (quadChirpSymbol s₂),
      coeFn_quadChirpSymbol s₁, coeFn_quadChirpSymbol s₂] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, quadChirpFun, quadChirpFun, ← Complex.exp_add,
      show (Real.pi : ℂ) * Complex.I * (s₁ : ℂ) * (t : ℂ) ^ 2 +
          (Real.pi : ℂ) * Complex.I * (s₂ : ℂ) * (t : ℂ) ^ 2 = 0 by
        have hs : (s₁ : ℂ) + (s₂ : ℂ) = 0 := by exact_mod_cast h
        linear_combination (Real.pi : ℂ) * Complex.I * (t : ℂ) ^ 2 * hs, Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

private def quadChirpLp (s : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (quadChirpSymbol s)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_quadChirpSymbol s).mono fun t ht ↦ by rw [ht, norm_quadChirpFun]) }
    (Lp.multiplicationOperator (E := ℂ) (quadChirpSymbol (-s))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (quadChirpSymbol_comp_cancel s (-s) (add_neg_cancel s))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (quadChirpSymbol_comp_cancel (-s) s (neg_add_cancel s))) f)

private lemma coeFn_quadChirpLp (s : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(quadChirpLp s f) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ quadChirpFun s t * f t := by
  filter_upwards [Lp.multiplicationOperator_ae (quadChirpSymbol s) f,
    coeFn_quadChirpSymbol s] with t hx hu
  simpa only [quadChirpLp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, smul_eq_mul, hu] using hx

private lemma quadChirpLp_timeFreqShiftLp (s a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    quadChirpLp s (timeFreqShiftLp a b f) =
      Complex.exp (-Real.pi * Complex.I * (s : ℂ) * (a : ℂ) ^ 2) •
        timeFreqShiftLp a (b + s * a) (quadChirpLp s f) := Lp.ext (by
  have hqmp := (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving
  filter_upwards [coeFn_quadChirpLp s (timeFreqShiftLp a b f), coeFn_timeFreqShiftLp a b f,
    Lp.coeFn_smul (Complex.exp (-Real.pi * Complex.I * (s : ℂ) * (a : ℂ) ^ 2))
      (timeFreqShiftLp a (b + s * a) (quadChirpLp s f)),
    coeFn_timeFreqShiftLp a (b + s * a) (quadChirpLp s f),
    hqmp.ae_eq_comp (coeFn_quadChirpLp s f)] with t h1 h2 h3 h4 h5
  simp only [Function.comp_apply, timeFreqShiftFun_apply, Pi.smul_apply, smul_eq_mul,
    quadChirpFun] at h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add,
    ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

/-- **Collinear HRT theorem** (Heil–Ramanathan–Topiwala, Proposition 1): if `Λ ⊆ ℝ × ℝ` lies on
an affine line `a * p.1 + b * p.2 = c` with `(a, b) ≠ (0, 0)`, then for every nonzero
`g ∈ L²(ℝ, ℂ)`, `gaborSubsetSystemLp g Λ` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem heil_ramanathan_topiwala_collinear {Λ : Set (ℝ × ℝ)}
    (hline : ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ p ∈ Λ, a * p.1 + b * p.2 = c)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  obtain ⟨a, b, c, hab, hΛ⟩ := hline
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
    refine heil_ramanathan_topiwala_same_translate (x₀ := c / a) (fun p hp ↦ ?_) hg
    have hp_eq := hΛ p hp; rw [hb, zero_mul, add_zero] at hp_eq
    exact eq_div_of_mul_eq ha (by linarith : p.1 * a = c)
  · let s : ℝ := -a / b; let y₀ : ℝ := c / b
    have hp2 : ∀ p ∈ Λ, p.2 = s * p.1 + y₀ := fun p hp ↦ by
      have hp_eq := hΛ p hp; dsimp only [s, y₀]; field_simp [hb]; linarith
    let U := quadChirpLp (-s)
    have hUg : U g ≠ 0 := fun h0 ↦ hg (U.injective (by simpa only [map_zero] using h0))
    rw [← linearIndependent_linearIsometryEquiv_iff U, show (fun p : ↥Λ ↦
        U (gaborSubsetSystemLp g Λ p)) = fun p : ↥Λ ↦
          Complex.exp (-Real.pi * Complex.I * ↑(-s) * (p.val.1 : ℂ) ^ 2) •
            timeFreqShiftLp p.val.1 y₀ (U g) from funext fun p ↦ by
          rw [gaborSubsetSystemLp_apply, quadChirpLp_timeFreqShiftLp (-s) p.val.1 p.val.2 g,
            hp2 p.val p.property]; congr 2; ring_nf,
      linearIndependent_smul_iff (fun _ ↦ Complex.exp_ne_zero _)]
    have hΛ' : ∀ r ∈ (fun q : ℝ × ℝ ↦ (q.1, y₀)) '' Λ, r.2 = y₀ := by rintro _ ⟨_, _, rfl⟩; rfl
    exact (heil_ramanathan_topiwala_same_modulate hΛ' hUg).comp
      (fun p : ↥Λ ↦ ⟨(p.val.1, y₀), ⟨p.val, p.property, rfl⟩⟩) fun p q hpq ↦ by
        have hx : p.val.1 = q.val.1 := (Prod.mk.inj (congrArg Subtype.val hpq)).1
        exact Subtype.ext (Prod.ext hx ((hp2 p.val p.property).trans
            (by rw [hx, ← hp2 q.val q.property])))

/-- Any at-most-two-point subset `Λ ⊆ {p₁, p₂}` in `ℝ × ℝ` satisfies HRT unconditionally for
every nonzero window `g ∈ L²(ℝ, ℂ)`. -/
theorem heil_ramanathan_topiwala_pair {p₁ p₂ : ℝ × ℝ} {Λ : Set (ℝ × ℝ)} (hΛ : Λ ⊆ {p₁, p₂})
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  refine heil_ramanathan_topiwala_collinear ?_ hg
  by_cases hp : p₁ = p₂
  · refine ⟨1, 0, p₁.1, Or.inl one_ne_zero, fun p hpΛ ↦ ?_⟩
    rcases hΛ hpΛ with rfl | hmem; · ring
    rw [Set.mem_singleton_iff.mp hmem, ← hp]; ring
  · refine ⟨p₂.2 - p₁.2, p₁.1 - p₂.1, (p₂.2 - p₁.2) * p₁.1 + (p₁.1 - p₂.1) * p₁.2, ?_, ?_⟩
    · by_contra h0; push Not at h0
      exact hp (Prod.ext (sub_eq_zero.mp h0.2) (sub_eq_zero.mp h0.1).symm)
    · intro p hpΛ; rcases hΛ hpΛ with rfl | hmem; · ring
      rw [Set.mem_singleton_iff.mp hmem]; ring

/-! ### 5. Unconditional Integer-Lattice Linear Independence via the Zak Transform -/

private lemma coeFn_sum_smul_zakTransformLp_int {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (k m : ι → ℤ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(∑ i ∈ s, c i • zakTransformLp (timeFreqShiftLp (k i : ℝ) (m i : ℝ) g)) : ℝ × ℝ → ℂ)
      =ᵐ[unitSquareMeasure] fun q : ℝ × ℝ ↦
        (∑ i ∈ s, c i *
          Complex.exp (2 * Real.pi * Complex.I * ((m i : ℂ) * q.1 - (k i : ℂ) * q.2))) *
        zakTransformLp g q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_mul]; exact Lp.coeFn_zero ℂ 2 unitSquareMeasure
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • zakTransformLp (timeFreqShiftLp (k i : ℝ) (m i : ℝ) g))
        (∑ j ∈ s, c j • zakTransformLp (timeFreqShiftLp (k j : ℝ) (m j : ℝ) g)),
      Lp.coeFn_smul (c i) (zakTransformLp (timeFreqShiftLp (k i : ℝ) (m i : ℝ) g)),
      coeFn_zakTransformLp_timeFreqShiftLp_int (k i) (m i) g, ih]
      with q hadd hsmul hzak hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hzak, hsum, Finset.sum_insert hi]
    ring

private lemma ae_unitSquareMeasure_ne_zero_trig_poly {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {c : ι → ℂ} (hc : ∀ i ∈ s, c i ≠ 0) (k m : ι → ℤ)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, k i = k j → m i = m j → i = j) :
    ∀ᵐ q : ℝ × ℝ ∂unitSquareMeasure, ∑ i ∈ s, c i *
      Complex.exp (2 * Real.pi * Complex.I * ((m i : ℂ) * q.1 - (k i : ℂ) * q.2)) ≠ 0 := by
  classical
  let P : ℝ × ℝ → ℂ := fun q ↦
    ∑ i ∈ s, c i * Complex.exp (2 * Real.pi * Complex.I * ((m i : ℂ) * q.1 - (k i : ℂ) * q.2))
  let Kx : Finset ℝ := s.image fun i ↦ (-(k i : ℝ))
  let A : ℝ → ℝ → ℂ := fun κ t ↦ ∑ i ∈ s.filter (fun i ↦ (-(k i : ℝ)) = κ),
    c i * Complex.exp (2 * Real.pi * Complex.I * ((m i : ℝ) : ℂ) * (t : ℂ))
  have hP_fiber : ∀ t x : ℝ,
      P (t, x) = ∑ κ ∈ Kx, A κ t * Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (x : ℂ)) := by
    intro t x; dsimp only [P, Kx, A]
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦
      Finset.mem_image_of_mem (fun j ↦ -(k j : ℝ)) hi)]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← (Finset.mem_filter.mp hi).2, mul_assoc (c i), ← Complex.exp_add]
    congr 2; push_cast; ring
  obtain ⟨i₀, hi₀⟩ := hs; let κ₀ : ℝ := -(k i₀ : ℝ)
  have hκ₀_mem : κ₀ ∈ Kx := Finset.mem_image_of_mem (fun j ↦ -(k j : ℝ)) hi₀
  let s₀ : Finset ι := s.filter fun i ↦ (-(k i : ℝ)) = κ₀
  have hi₀_s₀ : i₀ ∈ s₀ := Finset.mem_filter.mpr ⟨hi₀, rfl⟩
  let M₀ : Finset ℝ := s₀.image fun i ↦ (m i : ℝ)
  let b₀ : ℝ → ℂ := fun μ ↦ ∑ i ∈ s₀.filter (fun i ↦ (m i : ℝ) = μ), c i
  have hA₀_eq : ∀ t : ℝ,
      A κ₀ t = ∑ μ ∈ M₀, b₀ μ * Complex.exp (2 * Real.pi * Complex.I * (μ : ℂ) * (t : ℂ)) := by
    intro t; dsimp only [A, M₀, b₀, s₀]
    rw [← Finset.sum_fiberwise_of_maps_to (fun i hi ↦
      Finset.mem_image_of_mem (fun j ↦ (m j : ℝ)) hi)]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have hb₀_i₀ : b₀ (m i₀ : ℝ) = c i₀ := by
    have hfilter_eq : s₀.filter (fun i ↦ (m i : ℝ) = (m i₀ : ℝ)) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_singleton, s₀, κ₀]
      refine ⟨fun ⟨⟨his, hk_eq⟩, hm_eq⟩ ↦ hinj i his i₀ hi₀
        (Int.cast_injective (neg_injective hk_eq)) (Int.cast_injective hm_eq), ?_⟩
      rintro rfl; exact ⟨⟨hi₀, rfl⟩, rfl⟩
    dsimp only [b₀]; rw [hfilter_eq, Finset.sum_singleton]
  have hae_A₀ : ∀ᵐ t : ℝ ∂volume, A κ₀ t ≠ 0 :=
    (ae_ne_zero_exp_sum (S := M₀) (c := b₀) ⟨(m i₀ : ℝ),
      Finset.mem_image_of_mem (fun j ↦ (m j : ℝ)) hi₀_s₀, hb₀_i₀.symm ▸ hc i₀ hi₀⟩).mono
      fun t ht ↦ by rwa [hA₀_eq t]
  have hZ_meas : MeasurableSet {q : ℝ × ℝ | P q = 0} :=
    (isClosed_eq (by dsimp only [P]; fun_prop : Continuous P) continuous_const).measurableSet
  rw [ae_iff, show {q : ℝ × ℝ | ¬ P q ≠ 0} = {q : ℝ × ℝ | P q = 0} by ext; simp,
    unitSquareMeasure_def, Measure.prod_apply hZ_meas]
  have hae_slice : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (Prod.mk t ⁻¹' {q : ℝ × ℝ | P q = 0}) = 0 := by
    refine (ae_restrict_of_ae hae_A₀).mono fun t ht ↦ ?_
    have hae_x := ae_ne_zero_exp_sum (S := Kx) (c := fun κ ↦ A κ t) ⟨κ₀, hκ₀_mem, ht⟩
    rw [ae_iff] at hae_x
    have hvol_zero : volume (Prod.mk t ⁻¹' {q : ℝ × ℝ | P q = 0}) = 0 := by
      rwa [show Prod.mk t ⁻¹' {q : ℝ × ℝ | P q = 0} = {x : ℝ | ¬ ∑ κ ∈ Kx,
        A κ t * Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * (x : ℂ)) ≠ 0} by
          ext x; simp only [mem_preimage, Set.mem_ofPred_eq, hP_fiber t x, not_not]]
    exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hvol_zero)
  exact (lintegral_congr_ae hae_slice).trans lintegral_zero

/-- **Integer-lattice Gabor linear independence** (integer-lattice case of Linnell's theorem via
the Zak transform): if `Λ ⊆ ℝ × ℝ` is contained in `ℤ × ℤ`, then for every nonzero window
`g ∈ L²(ℝ, ℂ)`, `gaborSubsetSystemLp g Λ` is `ℂ`-linearly independent in `L²(ℝ, ℂ)`. -/
theorem linnell_int_lattice {Λ : Set (ℝ × ℝ)}
    (hΛ : ∀ p ∈ Λ, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)))
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  choose k m hkm using fun p : ↥Λ ↦ hΛ p.val p.property
  rw [linearIndependent_iff]; intro l hl; by_contra hl_ne
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl_ne
  have hl_sum : ∑ p ∈ l.support, l p • timeFreqShiftLp (k p : ℝ) (m p : ℝ) g = 0 := by
    have h0 : ∑ p ∈ l.support, l p • gaborSubsetSystemLp g Λ p = 0 := by
      simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hl
    exact (Finset.sum_congr rfl fun p _ ↦ by rw [gaborSubsetSystemLp_apply, hkm p]).trans h0
  have hZ_ae_zero :
      (⇑(∑ p ∈ l.support, l p • zakTransformLp (timeFreqShiftLp (k p : ℝ) (m p : ℝ) g)) :
        ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] 0 := by
    have hZ_sum :
        ∑ p ∈ l.support, l p • zakTransformLp (timeFreqShiftLp (k p : ℝ) (m p : ℝ) g) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using congrArg zakTransformLp hl_sum
    rw [hZ_sum]; exact Lp.coeFn_zero ℂ 2 unitSquareMeasure
  have hae_poly := ae_unitSquareMeasure_ne_zero_trig_poly hs
    (fun _ hp ↦ Finsupp.mem_support_iff.mp hp) k m
    (fun p _ q _ hkp hmp ↦ Subtype.ext ((hkm p).trans (by rw [hkp, hmp]; exact (hkm q).symm)))
  have hZg_zero : zakTransformLp g = 0 := Lp.ext (by
    filter_upwards [coeFn_sum_smul_zakTransformLp_int l.support l k m g, hZ_ae_zero, hae_poly,
      Lp.coeFn_zero ℂ 2 unitSquareMeasure] with q h1 h2 hne h0
    rw [h0]; exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hne)
  exact hg (zakTransformLp.injective (by simpa only [map_zero] using hZg_zero))

/-- Dilation extension of `linnell_int_lattice`: if `α ≠ 0`, `α * β = (d : ℝ)` for `d : ℤ`, and
every node in `Λ ⊆ ℝ × ℝ` has the form `(α * k, β * m)` with `k, m : ℤ`, then for every nonzero
window `g ∈ L²(ℝ, ℂ)`, `gaborSubsetSystemLp g Λ` is `ℂ`-linearly independent. -/
theorem linnell_scaled_int_lattice {α β : ℝ} (hα : α ≠ 0) {d : ℤ} (hd : α * β = (d : ℝ))
    {Λ : Set (ℝ × ℝ)} (hΛ : ∀ p ∈ Λ, ∃ k m : ℤ, p = (α * (k : ℝ), β * (m : ℝ)))
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSubsetSystemLp g Λ) := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ α hα
  have hDg : D g ≠ 0 := fun h0 ↦ hg (D.injective (by simpa only [map_zero] using h0))
  rw [← linearIndependent_linearIsometryEquiv_iff D, show (fun p : ↥Λ ↦
      D (gaborSubsetSystemLp g Λ p)) =
          fun p : ↥Λ ↦ timeFreqShiftLp (p.val.1 / α) (α * p.val.2) (D g)
      from funext fun p ↦ dilateLinearIsometryEquiv_timeFreqShiftLp hα p.val.1 p.val.2 g]
  have hΛ' : ∀ r ∈ (fun q : ℝ × ℝ ↦ (q.1 / α, α * q.2)) '' Λ,
      ∃ k m : ℤ, r = ((k : ℝ), (m : ℝ)) := fun _ ⟨q, hq, hqr⟩ ↦ by
    obtain ⟨k, m, rfl⟩ := hΛ q hq
    exact ⟨k, d * m, hqr.symm.trans (Prod.ext (mul_div_cancel_left₀ (k : ℝ) hα)
      (by push_cast; rw [← mul_assoc, hd]))⟩
  exact (linnell_int_lattice hΛ' hDg).comp
    (fun p : ↥Λ ↦ ⟨(p.val.1 / α, α * p.val.2), ⟨p.val, p.property, rfl⟩⟩) fun p q hpq ↦ by
      have hval := Prod.mk.inj (congrArg Subtype.val hpq)
      have h1 : p.val.1 = q.val.1 := by
        simpa only [div_mul_cancel₀ _ hα] using congrArg (· * α) hval.1
      exact Subtype.ext (Prod.ext h1 (mul_left_cancel₀ hα hval.2))

/-- For every nonzero window `g ∈ L²(ℝ, ℂ)`, the full unit-lattice Gabor system
`gaborSystemLp g 1 1 : ℤ × ℤ → L²(ℝ, ℂ)` is `ℂ`-linearly independent. -/
theorem linearIndependent_gaborSystemLp_one_one {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : g ≠ 0) :
    LinearIndependent ℂ (gaborSystemLp g 1 1) := by
  let Λ : Set (ℝ × ℝ) := Set.range fun km : ℤ × ℤ ↦ ((km.1 : ℝ), (km.2 : ℝ))
  have hΛ : ∀ p ∈ Λ, ∃ k m : ℤ, p = ((k : ℝ), (m : ℝ)) := fun _ ⟨km, hkm⟩ ↦ ⟨km.1, km.2, hkm.symm⟩
  have hli := (linnell_int_lattice hΛ hg).comp
    (Set.rangeFactorization fun km : ℤ × ℤ ↦ ((km.1 : ℝ), (km.2 : ℝ)))
    (fun _ _ h ↦ Prod.ext (Int.cast_injective (Prod.mk.inj (congrArg Subtype.val h)).1)
      (Int.cast_injective (Prod.mk.inj (congrArg Subtype.val h)).2))
  convert hli using 1; ext km : 1; simp [gaborSystemLp_apply]

end Gabor
