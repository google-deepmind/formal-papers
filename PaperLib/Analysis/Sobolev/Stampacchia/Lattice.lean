module

public import TauCeti.Analysis.Sobolev.W1p.Truncation

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Banach Lattice Calculus on `W^{1,p}`

For `1 ≤ p < ∞`, weak Sobolev spaces `W^{1,p}(Ω, μ)` on arbitrary open subsets `Ω` of a
finite-dimensional real inner product space `E` carry a nonlinear Banach-lattice calculus without
finite-measure or boundary-regularity assumptions on `Ω`. This module defines the three-valued
Borel sign `realSign` and develops the Sobolev lattice operations (`negPart`, `abs`, `sup`, `inf`),
their almost-everywhere values and weak gradients, norm preservation for `|u|`, exact `p`-th power
energy conservation `‖u ⊔ v‖^p + ‖u ⊓ v‖^p = ‖u‖^p + ‖v‖^p`, norm continuity, and stability of
`w1p0Submodule`, together with dominated-convergence and jet-norm comparison criteria on `W^{1,p}`.

## Main declarations

* `TauCeti.realSign`, `TauCeti.realSign_def`, `TauCeti.realSign_zero`, `TauCeti.realSign_of_pos`,
  `TauCeti.realSign_of_neg`, `TauCeti.realSign_neg`, `TauCeti.abs_realSign_le_one`,
  `TauCeti.realSign_mul_self_eq_abs`, `TauCeti.measurable_realSign`: three-valued Borel sign.
* `TauCeti.W1p.jet_norm_le_of_value_gradient_le`, `TauCeti.W1p.norm_le_of_value_gradient_le`,
  `TauCeti.W1p.tendsto_jet_Lp_of_dominated`: jet-norm comparison and Vitali dominated convergence.
* `TauCeti.W1p.posPartAbove_zero_input`, `TauCeti.W1p.negPart`, `TauCeti.W1p.abs`,
  `TauCeti.W1p.sup`, `TauCeti.W1p.inf`, and their algebraic, a.e. value, and weak-gradient
  identities.
* `TauCeti.W1p.norm_gradient_abs_ae`, `TauCeti.W1p.norm_abs`,
  `TauCeti.W1p.norm_sup_rpow_add_norm_inf_rpow`: modulus isometry and `p`-th power lattice energy
  conservation.
* `TauCeti.W1p.continuous_negPart`, `TauCeti.W1p.continuous_abs`, `TauCeti.W1p.continuous_sup`,
  `TauCeti.W1p.continuous_inf`, `TauCeti.W1p.negPart_mem_w1p0Submodule`,
  `TauCeti.W1p.abs_mem_w1p0Submodule`, `TauCeti.W1p.sup_mem_w1p0Submodule`,
  `TauCeti.W1p.inf_mem_w1p0Submodule`: norm continuity and `W^{1,p}_0` stability.

## References

* Emilia Anna Alfano, Luisa Fattorusso, Lubomira Softova, *Boundedness of the solutions of a
  kind of nonlinear parabolic systems*, arXiv:2201.13166 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Three-valued Borel sign -/

/-- Borel sign `sgn₀ : ℝ → ℝ`, equal to `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

/-- Definitional formula for `TauCeti.realSign`. -/
theorem realSign_def (t : ℝ) : realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := rfl

/-- The Borel sign vanishes at `0`. -/
@[simp, grind =] theorem realSign_zero : realSign 0 = 0 := by simp [realSign_def]

/-- On `(0, ∞)`, `realSign` evaluates to `1`. -/
theorem realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by simp [realSign_def, ht]

/-- On `(-∞, 0)`, `realSign` evaluates to `-1`. -/
theorem realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [realSign_def, not_lt.mpr ht.le, ht]

/-- The Borel sign `realSign` is an odd function on `ℝ`. -/
@[simp, grind =] theorem realSign_neg (t : ℝ) : realSign (-t) = -realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, realSign_of_pos (neg_pos.mpr ht), neg_neg]
  · simp
  · rw [realSign_of_pos ht, realSign_of_neg (neg_lt_zero.mpr ht)]

/-- The Borel sign `realSign` has modulus bounded by `1`. -/
theorem abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [realSign_of_neg ht]
  · simp
  · simp [realSign_of_pos ht]

/-- Multiplying `realSign t` by `t` recovers `|t|`. -/
@[simp, grind =] theorem realSign_mul_self_eq_abs (t : ℝ) : realSign t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [realSign_of_neg ht, abs_of_neg ht]
  · simp
  · simp [realSign_of_pos ht, abs_of_pos ht]

/-- The Borel sign function `realSign` is measurable. -/
theorem measurable_realSign : Measurable realSign :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-! ### Jet-norm comparison and Vitali dominated convergence in `W^{1,p}` -/

section JetComparison

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] {mu : Measure E}
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Vitali dominated convergence in `Sobolev1JetLp`: pointwise a.e. convergence dominated by a
norm-convergent sequence in `L^p(Ω, μ)` implies `L^p` convergence for `1 ≤ p < ∞`. -/
theorem W1p.tendsto_jet_Lp_of_dominated {g : ℕ → Sobolev1JetLp mu Omega p}
    {g₀ f₀ : Sobolev1JetLp mu Omega p} {f : ℕ → Sobolev1JetLp mu Omega p} (hp : p ≠ ∞)
    (hf : Tendsto f atTop (𝓝 f₀))
    (hdom : ∀ n, ∀ᵐ x ∂mu.restrict Omega, ‖g n x‖ ≤ ‖f n x‖)
    (hae : ∀ᵐ x ∂mu.restrict Omega, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto g atTop (𝓝 g₀) := by
  have hvitali := (tendstoInMeasure_iff_tendsto_Lp (Fact.out : 1 ≤ p) hp
    (fun n ↦ Lp.memLp (f n)) (Lp.memLp f₀)).mpr ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hf)
  have hui : UnifIntegrable (fun n x ↦ g n x) p (mu.restrict Omega) :=
    hvitali.2.1.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  have hut : UnifTight (fun n x ↦ g n x) p (mu.restrict Omega) :=
    hvitali.2.2.ae_mono (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) fun n ↦
      (hdom n).mono fun _ hx ↦ by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr <|
    tendsto_Lp_of_tendsto_ae (Fact.out : 1 ≤ p) hp
      (fun n ↦ (Lp.memLp (g n)).aestronglyMeasurable) (Lp.memLp g₀) hui hut hae

variable [InnerProductSpace ℝ E] [BorelSpace E] [mu.IsAddHaarMeasure]

/-- Pointwise a.e. comparison of Sobolev jet norms from componentwise bounds on value and weak
gradient. -/
theorem W1p.jet_norm_le_of_value_gradient_le (u v : W1p mu Omega p) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x‖ ≤ C * ‖W1p.value v x‖)
    (hg : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient u x‖ ≤ C * ‖W1p.gradient v x‖) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(u : Sobolev1JetLp mu Omega p) x‖ ≤ C * ‖(v : Sobolev1JetLp mu Omega p) x‖ := by
  filter_upwards [W1p.norm_apply_sq_ae u, W1p.norm_apply_sq_ae v, hv, hg] with x hsq1 hsq2 hvx hgx
  have hsq : ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ 2 ≤
      (C * ‖(v : Sobolev1JetLp mu Omega p) x‖) ^ 2 := by
    rw [hsq1, mul_pow, hsq2, mul_add]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hvx 2, pow_le_pow_left₀ (norm_nonneg _) hgx 2]
  have hnn : 0 ≤ C * ‖(v : Sobolev1JetLp mu Omega p) x‖ := mul_nonneg hC (norm_nonneg _)
  rwa [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnn] at hsq

/-- Global `W^{1,p}` norm monotonicity from a.e. pointwise comparison of value and weak gradient. -/
theorem W1p.norm_le_of_value_gradient_le (u v : W1p mu Omega p)
    (hv : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.value u x‖ ≤ ‖W1p.value v x‖)
    (hg : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient u x‖ ≤ ‖W1p.gradient v x‖) :
    ‖u‖ ≤ ‖v‖ := by
  change ‖(u : Sobolev1JetLp mu Omega p)‖ ≤ ‖(v : Sobolev1JetLp mu Omega p)‖
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [W1p.jet_norm_le_of_value_gradient_le u v zero_le_one
    (hv.mono fun _ hx ↦ by simpa only [one_mul] using hx)
    (hg.mono fun _ hx ↦ by simpa only [one_mul] using hx)] with x hx
  rwa [one_mul] at hx

private theorem norm_rpow_eq_integral_jet (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ‖u‖ ^ p.toReal = ∫ x in Omega, ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal ∂mu := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmem := Lp.memLp (u : Sobolev1JetLp mu Omega p)
  have hI : 0 ≤ ∫ x, ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal ∂mu.restrict Omega :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  change ‖(u : Sobolev1JetLp mu Omega p)‖ ^ p.toReal = _
  rw [Lp.norm_def, hmem.eLpNorm_eq_integral_rpow_norm hp0 hp,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), Real.rpow_inv_rpow hI hpr.ne']

end JetComparison

/-! ### Banach lattice operations on `W^{1,p}` -/

section Lattice

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem value_posPart_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.posPart hp u)) =ᵐ[mu.restrict Omega] fun x ↦ max (W1p.value u x) 0 :=
  W1p.value_posPart hp u ▸ Lp.coeFn_posPart (W1p.value u)

private theorem ext_value_ae {u v : W1p mu Omega p}
    (h : ⇑(W1p.value u) =ᵐ[mu.restrict Omega] ⇑(W1p.value v)) : u = v :=
  W1p.ext_value (Lp.ext h)

/-- For `0 ≤ k`, the shifted positive part `(0 - k)⁺` of `0 ∈ W^{1,p}(Ω, μ)` is `0`. -/
@[simp, grind =] theorem W1p.posPartAbove_zero_input (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k) :
    W1p.posPartAbove hp hk (0 : W1p mu Omega p) = 0 := by
  refine ext_value_ae ?_
  have h0 : W1p.value (0 : W1p mu Omega p) = 0 := map_zero W1p.value
  filter_upwards [W1p.value_posPartAbove_ae hp hk (0 : W1p mu Omega p),
    Lp.coeFn_zero ℝ p (mu.restrict Omega)] with x hx hz
  rw [hx, h0, hz, Pi.zero_apply, zero_sub, max_eq_right (neg_nonpos.mpr hk)]

/-- The negative-part operator `u⁻ = (-u)⁺` on `W^{1,p}(Ω, μ)` for `p ≠ ∞`. -/
def W1p.negPart (hp : p ≠ ∞) (u : W1p mu Omega p) : W1p mu Omega p := W1p.posPart hp (-u)

/-- Definitional formula for `TauCeti.W1p.negPart`. -/
theorem W1p.negPart_def (hp : p ≠ ∞) (u : W1p mu Omega p) :
    W1p.negPart hp u = W1p.posPart hp (-u) := rfl

/-- The modulus operator `|u| = u⁺ + u⁻` on `W^{1,p}(Ω, μ)` for `p ≠ ∞`. -/
def W1p.abs (hp : p ≠ ∞) (u : W1p mu Omega p) : W1p mu Omega p :=
  W1p.posPart hp u + W1p.negPart hp u

/-- Definitional formula for `TauCeti.W1p.abs`. -/
theorem W1p.abs_def (hp : p ≠ ∞) (u : W1p mu Omega p) :
    W1p.abs hp u = W1p.posPart hp u + W1p.negPart hp u := rfl

/-- The pointwise supremum `u ⊔ v = v + (u - v)⁺` on `W^{1,p}(Ω, μ)` for `p ≠ ∞`. -/
def W1p.sup (hp : p ≠ ∞) (u v : W1p mu Omega p) : W1p mu Omega p := v + W1p.posPart hp (u - v)

/-- Definitional formula for `TauCeti.W1p.sup`. -/
theorem W1p.sup_def (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    W1p.sup hp u v = v + W1p.posPart hp (u - v) := rfl

/-- The pointwise infimum `u ⊓ v = v - (v - u)⁺` on `W^{1,p}(Ω, μ)` for `p ≠ ∞`. -/
def W1p.inf (hp : p ≠ ∞) (u v : W1p mu Omega p) : W1p mu Omega p := v - W1p.posPart hp (v - u)

/-- Definitional formula for `TauCeti.W1p.inf`. -/
theorem W1p.inf_def (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    W1p.inf hp u v = v - W1p.posPart hp (v - u) := rfl

/-- Pointwise value of `W1p.negPart` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.value_negPart_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.negPart hp u)) =ᵐ[mu.restrict Omega] fun x ↦ max (-W1p.value u x) 0 := by
  rw [W1p.negPart_def]
  filter_upwards [value_posPart_ae hp (-u), W1p.value_neg_ae u] with x hx hneg
  rw [hx, hneg, Pi.neg_apply]

/-- Weak gradient of `W1p.negPart` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.gradient_negPart_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.negPart hp u)) =ᵐ[mu.restrict Omega]
      fun x ↦ -({y | W1p.value u y < 0}.indicator (⇑(W1p.gradient u)) x) := by
  rw [W1p.negPart_def]
  filter_upwards [W1p.gradient_posPart_ae hp (-u), W1p.value_neg_ae u,
    map_neg W1p.gradient u ▸ Lp.coeFn_neg (W1p.gradient u)] with x hx hv hg
  rw [hx]
  by_cases hlt : W1p.value u x < 0
  · rw [indicator_of_mem (by rw [mem_ofPred_eq, hv, Pi.neg_apply]; exact neg_pos.mpr hlt), hg,
      Pi.neg_apply, indicator_of_mem hlt]
  · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hv, Pi.neg_apply]; linarith [not_lt.mp hlt]),
      indicator_of_notMem hlt, neg_zero]

/-- Pointwise value of `W1p.abs` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.value_abs_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.abs hp u)) =ᵐ[mu.restrict Omega] fun x ↦ |W1p.value u x| := by
  rw [W1p.abs_def]
  filter_upwards [W1p.value_add_ae (W1p.posPart hp u) (W1p.negPart hp u),
    value_posPart_ae hp u, W1p.value_negPart_ae hp u] with x hadd hpv hnv
  rw [hadd, Pi.add_apply, hpv, hnv]
  rcases le_or_gt 0 (W1p.value u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_add, abs_of_neg h]

/-- Weak gradient of `W1p.abs` almost everywhere on `(Ω, μ)` in terms of `realSign`. -/
@[simp] theorem W1p.gradient_abs_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.abs hp u)) =ᵐ[mu.restrict Omega]
      fun x ↦ realSign (W1p.value u x) • W1p.gradient u x := by
  rw [W1p.abs_def, map_add]
  filter_upwards [Lp.coeFn_add (W1p.gradient (W1p.posPart hp u))
      (W1p.gradient (W1p.negPart hp u)),
    W1p.gradient_posPart_ae hp u, W1p.gradient_negPart_ae hp u] with x hadd hpg hng
  rw [hadd, Pi.add_apply, hpg, hng]
  rcases lt_trichotomy (W1p.value u x) 0 with hlt | heq | hgt
  · rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hlt,
      realSign_of_neg hlt, zero_add, neg_one_smul]
  · rw [indicator_of_notMem (by simp [heq]), indicator_of_notMem (by simp [heq]),
      heq, realSign_zero, zero_smul, neg_zero, add_zero]
  · rw [indicator_of_mem hgt, indicator_of_notMem (not_lt.mpr hgt.le),
      realSign_of_pos hgt, neg_zero, add_zero, one_smul]

/-- Pointwise value of `W1p.sup` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.value_sup_ae (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    ⇑(W1p.value (W1p.sup hp u v)) =ᵐ[mu.restrict Omega]
      fun x ↦ max (W1p.value u x) (W1p.value v x) := by
  rw [W1p.sup_def]
  filter_upwards [W1p.value_add_ae v (W1p.posPart hp (u - v)),
    value_posPart_ae hp (u - v), W1p.value_sub_ae u v] with x hadd hpv hsub
  rw [hadd, Pi.add_apply, hpv, hsub, Pi.sub_apply]
  rcases le_or_gt (W1p.value u x) (W1p.value v x) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), add_zero, max_eq_right h]
  · rw [max_eq_left (sub_nonneg.mpr h.le), add_sub_cancel, max_eq_left h.le]

/-- Weak gradient of `W1p.sup` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.gradient_sup_ae (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.sup hp u v)) =ᵐ[mu.restrict Omega]
      fun x ↦ {y | W1p.value v y < W1p.value u y}.indicator (⇑(W1p.gradient u)) x +
        {y | W1p.value u y ≤ W1p.value v y}.indicator (⇑(W1p.gradient v)) x := by
  rw [W1p.sup_def, map_add]
  filter_upwards [Lp.coeFn_add (W1p.gradient v) (W1p.gradient (W1p.posPart hp (u - v))),
    W1p.gradient_posPart_ae hp (u - v), W1p.value_sub_ae u v,
    map_sub W1p.gradient u v ▸ Lp.coeFn_sub (W1p.gradient u) (W1p.gradient v)]
    with x hadd hpg hvsub hgs
  rw [hadd, Pi.add_apply, hpg]
  by_cases hlt : W1p.value v x < W1p.value u x
  · rw [indicator_of_mem (by rw [mem_ofPred_eq, hvsub, Pi.sub_apply]; exact sub_pos.mpr hlt), hgs,
      Pi.sub_apply, indicator_of_mem hlt, indicator_of_notMem (not_le.mpr hlt), add_zero,
      add_sub_cancel]
  · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hvsub, Pi.sub_apply]; linarith [not_lt.mp hlt]),
      indicator_of_notMem hlt, indicator_of_mem (not_lt.mp hlt), add_zero, zero_add]

/-- Pointwise value of `W1p.inf` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.value_inf_ae (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    ⇑(W1p.value (W1p.inf hp u v)) =ᵐ[mu.restrict Omega]
      fun x ↦ min (W1p.value u x) (W1p.value v x) := by
  rw [W1p.inf_def]
  filter_upwards [W1p.value_sub_ae v (W1p.posPart hp (v - u)),
    value_posPart_ae hp (v - u), W1p.value_sub_ae v u] with x hsub hpv hvsub
  rw [hsub, Pi.sub_apply, hpv, hvsub, Pi.sub_apply]
  rcases le_or_gt (W1p.value u x) (W1p.value v x) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h.le), sub_zero, min_eq_right h.le]

/-- Weak gradient of `W1p.inf` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.gradient_inf_ae (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.inf hp u v)) =ᵐ[mu.restrict Omega]
      fun x ↦ {y | W1p.value u y < W1p.value v y}.indicator (⇑(W1p.gradient u)) x +
        {y | W1p.value v y ≤ W1p.value u y}.indicator (⇑(W1p.gradient v)) x := by
  rw [W1p.inf_def, map_sub]
  filter_upwards [Lp.coeFn_sub (W1p.gradient v) (W1p.gradient (W1p.posPart hp (v - u))),
    W1p.gradient_posPart_ae hp (v - u), W1p.value_sub_ae v u,
    map_sub W1p.gradient v u ▸ Lp.coeFn_sub (W1p.gradient v) (W1p.gradient u)]
    with x hsub hpg hvsub hgs
  rw [hsub, Pi.sub_apply, hpg]
  by_cases hlt : W1p.value u x < W1p.value v x
  · rw [indicator_of_mem (by rw [mem_ofPred_eq, hvsub, Pi.sub_apply]; exact sub_pos.mpr hlt), hgs,
      Pi.sub_apply, indicator_of_mem hlt, indicator_of_notMem (not_le.mpr hlt), add_zero,
      sub_sub_cancel]
  · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hvsub, Pi.sub_apply]; linarith [not_lt.mp hlt]),
      indicator_of_notMem hlt, indicator_of_mem (not_lt.mp hlt), sub_zero, zero_add]

/-- The negative part of `0 ∈ W^{1,p}(Ω, μ)` is `0`. -/
@[simp, grind =] theorem W1p.negPart_zero (hp : p ≠ ∞) :
    W1p.negPart hp (0 : W1p mu Omega p) = 0 := by rw [W1p.negPart_def, neg_zero, W1p.posPart_zero]

/-- The modulus of `0 ∈ W^{1,p}(Ω, μ)` is `0`. -/
@[simp, grind =] theorem W1p.abs_zero (hp : p ≠ ∞) : W1p.abs hp (0 : W1p mu Omega p) = 0 := by
  rw [W1p.abs_def, W1p.posPart_zero, W1p.negPart_zero, add_zero]

/-- Evenness `|-u| = |u|` of `W1p.abs` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.abs_neg (hp : p ≠ ∞) (u : W1p mu Omega p) :
    W1p.abs hp (-u) = W1p.abs hp u := by
  rw [W1p.abs_def, W1p.abs_def, W1p.negPart_def, W1p.negPart_def, neg_neg, add_comm]

/-- Jordan decomposition `u⁺ - u⁻ = u` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.posPart_sub_negPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    W1p.posPart hp u - W1p.negPart hp u = u := by
  refine ext_value_ae ?_
  filter_upwards [W1p.value_sub_ae (W1p.posPart hp u) (W1p.negPart hp u),
    value_posPart_ae hp u, W1p.value_negPart_ae hp u] with x hsub hpv hnv
  rw [hsub, Pi.sub_apply, hpv, hnv]
  rcases le_or_gt 0 (W1p.value u x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]

/-- Commutativity of `W1p.sup`. -/
theorem W1p.sup_comm (hp : p ≠ ∞) (u v : W1p mu Omega p) : W1p.sup hp u v = W1p.sup hp v u := by
  refine ext_value_ae ?_
  filter_upwards [W1p.value_sup_ae hp u v, W1p.value_sup_ae hp v u] with x h1 h2
  rw [h1, h2, max_comm]

/-- Commutativity of `W1p.inf`. -/
theorem W1p.inf_comm (hp : p ≠ ∞) (u v : W1p mu Omega p) : W1p.inf hp u v = W1p.inf hp v u := by
  refine ext_value_ae ?_
  filter_upwards [W1p.value_inf_ae hp u v, W1p.value_inf_ae hp v u] with x h1 h2
  rw [h1, h2, min_comm]

/-- Idempotence `u ⊔ u = u` of `W1p.sup` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.sup_idem (hp : p ≠ ∞) (u : W1p mu Omega p) : W1p.sup hp u u = u := by
  rw [W1p.sup_def, sub_self, W1p.posPart_zero, add_zero]

/-- Idempotence `u ⊓ u = u` of `W1p.inf` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.inf_idem (hp : p ≠ ∞) (u : W1p mu Omega p) : W1p.inf hp u u = u := by
  rw [W1p.inf_def, sub_self, W1p.posPart_zero, sub_zero]

/-- Lattice sum identity `(u ⊔ v) + (u ⊓ v) = u + v` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.sup_add_inf (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    W1p.sup hp u v + W1p.inf hp u v = u + v := by
  refine ext_value_ae ?_
  filter_upwards [W1p.value_add_ae (W1p.sup hp u v) (W1p.inf hp u v),
    W1p.value_sup_ae hp u v, W1p.value_inf_ae hp u v, W1p.value_add_ae u v]
    with x hadd hsup hinf huv
  rw [hadd, Pi.add_apply, hsup, hinf, huv, Pi.add_apply, max_add_min]

/-- Lattice difference identity `(u ⊔ v) - (u ⊓ v) = |u - v|` in `W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.sup_sub_inf_eq_abs_sub (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    W1p.sup hp u v - W1p.inf hp u v = W1p.abs hp (u - v) := by
  refine ext_value_ae ?_
  filter_upwards [W1p.value_sub_ae (W1p.sup hp u v) (W1p.inf hp u v),
    W1p.value_sup_ae hp u v, W1p.value_inf_ae hp u v,
    W1p.value_abs_ae hp (u - v), W1p.value_sub_ae u v]
    with x hsub hsup hinf habs huv
  rw [hsub, Pi.sub_apply, hsup, hinf, habs, huv, Pi.sub_apply]
  rcases le_or_gt (W1p.value u x) (W1p.value v x) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [max_eq_left h.le, min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]

/-- Almost everywhere on `(Ω, μ)`, `‖∇|u|(x)‖ = ‖∇u(x)‖`. -/
theorem W1p.norm_gradient_abs_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega, ‖W1p.gradient (W1p.abs hp u) x‖ = ‖W1p.gradient u x‖ := by
  filter_upwards [W1p.gradient_abs_ae hp u, W1p.gradient_ae_eq_zero_on_level_set hp u 0]
    with x hgrad hlev
  rw [hgrad, norm_smul, Real.norm_eq_abs]
  rcases lt_trichotomy (W1p.value u x) 0 with hlt | heq | hgt
  · rw [realSign_of_neg hlt, _root_.abs_neg, abs_one, one_mul]
  · rw [hlev heq, norm_zero, mul_zero]
  · rw [realSign_of_pos hgt, abs_one, one_mul]

private theorem jet_norm_eq_ae_abs (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖(W1p.abs hp u : Sobolev1JetLp mu Omega p) x‖ = ‖(u : Sobolev1JetLp mu Omega p) x‖ := by
  filter_upwards [W1p.norm_apply_sq_ae (W1p.abs hp u), W1p.norm_apply_sq_ae u,
    W1p.value_abs_ae hp u, W1p.norm_gradient_abs_ae hp u] with x hsq1 hsq2 hv hg
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hsq1, hsq2, hv, hg, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]

/-- Taking the modulus preserves the `W^{1,p}(Ω, μ)` jet norm. -/
-- Rewrite before `Submodule.coe_norm` pushes the norm inside `Sobolev1JetLp`.
@[simp↓] theorem W1p.norm_abs (hp : p ≠ ∞) (u : W1p mu Omega p) : ‖W1p.abs hp u‖ = ‖u‖ :=
  le_antisymm
    (Lp.norm_le_norm_of_ae_le ((jet_norm_eq_ae_abs hp u).mono fun _ hx ↦ hx.le))
    (Lp.norm_le_norm_of_ae_le ((jet_norm_eq_ae_abs hp u).mono fun _ hx ↦ hx.ge))

/-- Exact `p`-th power energy conservation `‖u ⊔ v‖^p + ‖u ⊓ v‖^p = ‖u‖^p + ‖v‖^p`. -/
theorem W1p.norm_sup_rpow_add_norm_inf_rpow (hp : p ≠ ∞) (u v : W1p mu Omega p) :
    ‖W1p.sup hp u v‖ ^ p.toReal + ‖W1p.inf hp u v‖ ^ p.toReal =
      ‖u‖ ^ p.toReal + ‖v‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hint (w : W1p mu Omega p) :
      Integrable (fun x ↦ ‖(w : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal) (mu.restrict Omega) :=
    (Lp.memLp (w : Sobolev1JetLp mu Omega p)).integrable_norm_rpow hp0 hp
  rw [norm_rpow_eq_integral_jet hp (W1p.sup hp u v),
    norm_rpow_eq_integral_jet hp (W1p.inf hp u v),
    norm_rpow_eq_integral_jet hp u, norm_rpow_eq_integral_jet hp v,
    ← integral_add (hint (W1p.sup hp u v)) (hint (W1p.inf hp u v)),
    ← integral_add (hint u) (hint v)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.norm_apply_sq_ae (W1p.sup hp u v),
    W1p.norm_apply_sq_ae (W1p.inf hp u v), W1p.norm_apply_sq_ae u, W1p.norm_apply_sq_ae v,
    W1p.value_sup_ae hp u v, W1p.value_inf_ae hp u v,
    W1p.gradient_sup_ae hp u v, W1p.gradient_inf_ae hp u v,
    W1p.gradient_ae_eq_on_eq hp u v]
    with x hsq_sup hsq_inf hsq_u hsq_v hv_sup hv_inf hg_sup hg_inf hgeq
  change ‖(W1p.sup hp u v : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal +
      ‖(W1p.inf hp u v : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal =
    ‖(u : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal +
      ‖(v : Sobolev1JetLp mu Omega p) x‖ ^ p.toReal
  rcases le_or_gt (W1p.value u x) (W1p.value v x) with hle | hgt
  · have hsup_eq : ‖(W1p.sup hp u v : Sobolev1JetLp mu Omega p) x‖ =
        ‖(v : Sobolev1JetLp mu Omega p) x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [hsq_sup, hsq_v, hv_sup, max_eq_right hle, hg_sup,
          indicator_of_notMem (not_lt.mpr hle), indicator_of_mem hle, zero_add]
    have hinf_eq : ‖(W1p.inf hp u v : Sobolev1JetLp mu Omega p) x‖ =
        ‖(u : Sobolev1JetLp mu Omega p) x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsq_inf, hsq_u, hv_inf, min_eq_left hle, hg_inf]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [indicator_of_notMem (by simp [heq]), indicator_of_mem heq.ge, zero_add, hgeq heq]
      · rw [indicator_of_mem hlt, indicator_of_notMem (not_le.mpr hlt), add_zero]
    rw [hsup_eq, hinf_eq, add_comm]
  · have hsup_eq : ‖(W1p.sup hp u v : Sobolev1JetLp mu Omega p) x‖ =
        ‖(u : Sobolev1JetLp mu Omega p) x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [hsq_sup, hsq_u, hv_sup, max_eq_left hgt.le, hg_sup,
          indicator_of_mem hgt, indicator_of_notMem (not_le.mpr hgt), add_zero]
    have hinf_eq : ‖(W1p.inf hp u v : Sobolev1JetLp mu Omega p) x‖ =
        ‖(v : Sobolev1JetLp mu Omega p) x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [hsq_inf, hsq_v, hv_inf, min_eq_right hgt.le, hg_inf,
          indicator_of_notMem (not_lt.mpr hgt.le), indicator_of_mem hgt.le, zero_add]
    rw [hsup_eq, hinf_eq]

/-- Continuity of `W1p.negPart` in the `W^{1,p}` norm. -/
theorem W1p.continuous_negPart (hp : p ≠ ∞) :
    Continuous (W1p.negPart (mu := mu) (Omega := Omega) hp) :=
  (W1p.continuous_posPart hp).comp continuous_neg

/-- Continuity of `W1p.abs` in the `W^{1,p}` norm. -/
theorem W1p.continuous_abs (hp : p ≠ ∞) : Continuous (W1p.abs (mu := mu) (Omega := Omega) hp) :=
  (W1p.continuous_posPart hp).add (W1p.continuous_negPart hp)

/-- Continuity of `W1p.sup` in the product `W^{1,p} × W^{1,p}` topology. -/
theorem W1p.continuous_sup (hp : p ≠ ∞) :
    Continuous (fun uv : W1p mu Omega p × W1p mu Omega p ↦ W1p.sup hp uv.1 uv.2) :=
  continuous_snd.add ((W1p.continuous_posPart hp).comp (continuous_fst.sub continuous_snd))

/-- Continuity of `W1p.inf` in the product `W^{1,p} × W^{1,p}` topology. -/
theorem W1p.continuous_inf (hp : p ≠ ∞) :
    Continuous (fun uv : W1p mu Omega p × W1p mu Omega p ↦ W1p.inf hp uv.1 uv.2) :=
  continuous_snd.sub ((W1p.continuous_posPart hp).comp (continuous_snd.sub continuous_fst))

/-- Stability of `w1p0Submodule` under `W1p.negPart`. -/
theorem W1p.negPart_mem_w1p0Submodule (hp : p ≠ ∞) {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) : W1p.negPart hp u ∈ w1p0Submodule mu Omega p :=
  W1p.posPart_mem_w1p0Submodule hp ((w1p0Submodule mu Omega p).neg_mem hu)

/-- Stability of `w1p0Submodule` under `W1p.abs`. -/
theorem W1p.abs_mem_w1p0Submodule (hp : p ≠ ∞) {u : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) : W1p.abs hp u ∈ w1p0Submodule mu Omega p :=
  (w1p0Submodule mu Omega p).add_mem (W1p.posPart_mem_w1p0Submodule hp hu)
    (W1p.negPart_mem_w1p0Submodule hp hu)

/-- Stability of `w1p0Submodule` under `W1p.sup`. -/
theorem W1p.sup_mem_w1p0Submodule (hp : p ≠ ∞) {u v : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) (hv : v ∈ w1p0Submodule mu Omega p) :
    W1p.sup hp u v ∈ w1p0Submodule mu Omega p :=
  (w1p0Submodule mu Omega p).add_mem hv
    (W1p.posPart_mem_w1p0Submodule hp ((w1p0Submodule mu Omega p).sub_mem hu hv))

/-- Stability of `w1p0Submodule` under `W1p.inf`. -/
theorem W1p.inf_mem_w1p0Submodule (hp : p ≠ ∞) {u v : W1p mu Omega p}
    (hu : u ∈ w1p0Submodule mu Omega p) (hv : v ∈ w1p0Submodule mu Omega p) :
    W1p.inf hp u v ∈ w1p0Submodule mu Omega p :=
  (w1p0Submodule mu Omega p).sub_mem hv
    (W1p.posPart_mem_w1p0Submodule hp ((w1p0Submodule mu Omega p).sub_mem hv hu))

end Lattice

end TauCeti

end
