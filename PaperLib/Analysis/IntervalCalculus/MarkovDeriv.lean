module

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Markov Calculus and Markov's Mean-Value Theorem

This module develops one-dimensional interval differentiation in the sense of Markov (1979) for
functions `f : ℝ → NonemptyInterval ℝ`:

1. **Markov derivative** (`HasMarkovDerivWithinAt`, `HasMarkovDerivAt`, `MarkovDifferentiableAt`,
   `MarkovDifferentiableOn`, `markovDerivWithin`, `markovDeriv`): convergence of the Markov
   difference quotient `(y - x)⁻¹ • (f y ⊖ₘ f x)` in the supremum metric on `NonemptyInterval ℝ`.
2. **Uniqueness, continuity, midpoint differentiability, and algebra**: uniqueness of Markov
   derivatives, continuity at points of Markov differentiability (`HasMarkovDerivAt.continuousAt`),
   ordinary differentiability of the midpoint `t ↦ ((f t).fst + (f t).snd) / 2`, affine
   reparametrization (`HasMarkovDerivAt.comp_affine`), and the endpoint-differentiability bridge
   (`HasMarkovDerivAt.of_endpoints`, `HasMarkovDerivAt.of_unordered_endpoints`) including crossing
   points where the endpoint functions meet.
3. **Metric and remainder characterizations**: equivalence of `HasMarkovDerivAt` with
   `dist (f (x + h) ⊖ₘ f x) (h • f') = o(|h|)` and with the Markov-remainder expansion
   `(f (x + h) ⊖ₘ f x) ⊖ₘ (h • f') = |h| • E h` (`E h → 0`), alongside separating counterexamples
   to unscaled and Minkowski-additive remainder formulations.
4. **Markov's Mean-Value Theorem** (`markovSub_subset_iUnion_smul_markovDeriv_Ioo`,
   `markovSub_subset_iUnion_smul_markovDeriv_Icc`): for `p < q`, `ContinuousOn f (Set.Icc p q)`,
   and `∀ ξ ∈ Set.Ioo p q, HasMarkovDerivAt f (f' ξ) ξ`,
   `f q ⊖ₘ f p ⊆ ⋃ ξ ∈ Set.Ioo p q, (q - p) • f' ξ`.

## Main declarations

* `NonemptyInterval.HasMarkovDerivWithinAt`, `NonemptyInterval.HasMarkovDerivAt`,
  `NonemptyInterval.MarkovDifferentiableAt`, `NonemptyInterval.MarkovDifferentiableOn`,
  `NonemptyInterval.markovDerivWithin`, `NonemptyInterval.markovDeriv`.
* `NonemptyInterval.HasMarkovDerivAt.unique`, `NonemptyInterval.HasMarkovDerivAt.continuousAt`,
  `NonemptyInterval.HasMarkovDerivAt.midpoint_hasDerivAt`,
  `NonemptyInterval.HasMarkovDerivAt.of_endpoints`,
  `NonemptyInterval.HasMarkovDerivAt.of_unordered_endpoints`,
  `NonemptyInterval.HasMarkovDerivAt.comp_affine`.
* `NonemptyInterval.hasMarkovDerivAt_iff_tendsto_dist`,
  `NonemptyInterval.hasMarkovDerivAt_iff_markovSub_remainder`.
* `NonemptyInterval.exists_continuous_not_hasMarkovDerivAt`,
  `NonemptyInterval.exists_hasMarkovDerivAt_no_add_remainder`.
* `NonemptyInterval.markovSub_subset_iUnion_smul_markovDeriv_Ioo`,
  `NonemptyInterval.markovSub_subset_iUnion_smul_markovDeriv_Icc`.

## References

* Priyanka Roy, Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*,
  arXiv:1907.09940 (2019) (source licensed under CC BY 4.0).
-/

open Set Filter Topology

namespace NonemptyInterval

/-! ### Private real-analysis helpers -/

private lemma continuous_norm_interval : Continuous (fun a : NonemptyInterval ℝ ↦ ‖a‖) := by
  rw [show (fun a : NonemptyInterval ℝ ↦ ‖a‖) = fun a ↦ dist a 0 from funext norm_eq_dist_zero]
  exact continuous_id.dist continuous_const

private lemma mul_min_nonpos' {c x y : ℝ} (hc : c ≤ 0) :
    c * min x y = max (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hc)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hc)]

private lemma mul_max_nonpos' {c x y : ℝ} (hc : c ≤ 0) :
    c * max x y = min (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hc)]
  · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hc)]

private lemma min_sub_const_eq (u v c : ℝ) : min u v - c = min (u - c) (v - c) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h c)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h c)]

private lemma max_sub_const_eq (u v c : ℝ) : max u v - c = max (u - c) (v - c) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, max_eq_right (sub_le_sub_right h c)]
  · rw [max_eq_left h, max_eq_left (sub_le_sub_right h c)]

private lemma min_add_max_eq (u v : ℝ) : min u v + max u v = u + v := by
  rcases le_total u v with h | h <;> simp [h, add_comm]

private lemma fst_add_snd_markovSub (a b : NonemptyInterval ℝ) :
    (markovSub a b).fst + (markovSub a b).snd = (a.fst - b.fst) + (a.snd - b.snd) :=
  min_add_max_eq _ _

private lemma fst_add_snd_smul (c : ℝ) (a : NonemptyInterval ℝ) :
    (c • a).fst + (c • a).snd = c * (a.fst + a.snd) := by
  rw [fst_smul, snd_smul, min_add_max_eq, mul_add]

private lemma strictMonoOn_Ioo_of_local {u : ℝ → ℝ} {p q : ℝ}
    (hc : ContinuousOn u (Icc p q))
    (hloc : ∀ ξ ∈ Ioo p q, ∃ δ > 0, (∀ y ∈ Ioo (ξ - δ) ξ, u y < u ξ) ∧
      (∀ y ∈ Ioo ξ (ξ + δ), u ξ < u y)) :
    StrictMonoOn u (Ioo p q) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Icc p q := Icc_subset_Icc ha.1.le hb.2.le
  have hsub_oo : Icc a b ⊆ Ioo p q := Icc_subset_Ioo ha.1 hb.2
  obtain ⟨c, hc_mem, hc_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ (hc.mono hsub)
  have hcb : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hc_mem.2 hne
    obtain ⟨δ, hδ, _, hpos⟩ := hloc c (hsub_oo hc_mem)
    set y := min b (c + δ / 2)
    have hy_mem : y ∈ Icc a b := ⟨hc_mem.1.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩
    have hy_oo : y ∈ Ioo c (c + δ) :=
      ⟨lt_min hlt (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    exact (hpos y hy_oo).not_ge (hc_max hy_mem)
  obtain ⟨δ, hδ, _, hpos⟩ := hloc a ha
  set y := min b (a + δ / 2)
  have hy_mem : y ∈ Icc a b := ⟨le_min hab.le (by linarith), min_le_left _ _⟩
  have hy_oo : y ∈ Ioo a (a + δ) :=
    ⟨lt_min hab (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  exact (hpos y hy_oo).trans_le (hcb ▸ hc_max hy_mem)

private lemma lt_endpoints_of_local_inc {u : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
    (hc : ContinuousOn u (Icc p q))
    (hloc : ∀ ξ ∈ Ioo p q, ∃ δ > 0, (∀ y ∈ Ioo (ξ - δ) ξ, u y < u ξ) ∧
      (∀ y ∈ Ioo ξ (ξ + δ), u ξ < u y)) :
    u p < u q := by
  have hs := strictMonoOn_Ioo_of_local hc hloc
  set m₁ := (2 * p + q) / 3
  set m₂ := (p + 2 * q) / 3
  have hm1_oo : m₁ ∈ Ioo p q := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm2_oo : m₂ ∈ Ioo p q := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hm12 : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hpm1 : u p ≤ u m₁ := by
    have hIoo_mem : Ioo p m₁ ∈ 𝓝[>] p := Ioo_mem_nhdsGT hm1_oo.1
    have h_ev : ∀ᶠ y in 𝓝[>] p, u y ≤ u m₁ := by
      filter_upwards [hIoo_mem] with y hy
      exact (hs ⟨hy.1, hy.2.trans hm1_oo.2⟩ hm1_oo hy.2).le
    have hlim : Tendsto u (𝓝[>] p) (𝓝 (u p)) :=
      (hc p (left_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Iio q, isOpen_Iio, hpq,
          fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2.le, hx1.le⟩⟩))
    exact le_of_tendsto hlim h_ev
  have hm2q : u m₂ ≤ u q := by
    have hIoo_mem : Ioo m₂ q ∈ 𝓝[<] q := Ioo_mem_nhdsLT hm2_oo.2
    have h_ev : ∀ᶠ y in 𝓝[<] q, u m₂ ≤ u y := by
      filter_upwards [hIoo_mem] with y hy
      exact (hs hm2_oo ⟨hm2_oo.1.trans hy.1, hy.2⟩ hy.1).le
    have hlim : Tendsto u (𝓝[<] q) (𝓝 (u q)) :=
      (hc q (right_mem_Icc.mpr hpq.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Ioi p, isOpen_Ioi, hpq,
          fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1.le, hx2.le⟩⟩))
    exact ge_of_tendsto hlim h_ev
  exact lt_of_le_of_lt hpm1 (lt_of_lt_of_le (hs hm1_oo hm2_oo hm12) hm2q)

public section

/-! ### Definitions and basic API -/

/-- `f : ℝ → NonemptyInterval ℝ` has Markov derivative `f'` at `x` within `s` if the Markov
difference quotient `(y - x)⁻¹ • markovSub (f y) (f x)` tends to `f'` along `𝓝[s \ {x}] x`. -/
@[expose]
def HasMarkovDerivWithinAt (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ)
    (s : Set ℝ) (x : ℝ) : Prop :=
  Tendsto (fun y ↦ (y - x)⁻¹ • markovSub (f y) (f x)) (𝓝[s \ {x}] x) (𝓝 f')

/-- `f : ℝ → NonemptyInterval ℝ` has Markov derivative `f'` at `x` if `HasMarkovDerivWithinAt`
holds on `Set.univ`. -/
@[expose]
def HasMarkovDerivAt (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ) (x : ℝ) : Prop :=
  HasMarkovDerivWithinAt f f' Set.univ x

/-- `f : ℝ → NonemptyInterval ℝ` is Markov differentiable at `x` if it admits some Markov
derivative at `x`. -/
@[expose]
def MarkovDifferentiableAt (f : ℝ → NonemptyInterval ℝ) (x : ℝ) : Prop :=
  ∃ f', HasMarkovDerivAt f f' x

/-- `f : ℝ → NonemptyInterval ℝ` is Markov differentiable on `s` if it admits a Markov
derivative within `s` at every point of `s`. -/
@[expose]
def MarkovDifferentiableOn (f : ℝ → NonemptyInterval ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∃ f', HasMarkovDerivWithinAt f f' s x

/-- The Markov derivative of `f` at `x` within `s`, defined via `Filter.limUnder`. -/
@[expose]
noncomputable def markovDerivWithin (f : ℝ → NonemptyInterval ℝ) (s : Set ℝ) (x : ℝ) :
    NonemptyInterval ℝ :=
  Filter.limUnder (𝓝[s \ {x}] x) (fun y ↦ (y - x)⁻¹ • markovSub (f y) (f x))

/-- The Markov derivative `f'(x)` of `f : ℝ → NonemptyInterval ℝ` at `x`. -/
@[expose]
noncomputable def markovDeriv (f : ℝ → NonemptyInterval ℝ) (x : ℝ) : NonemptyInterval ℝ :=
  markovDerivWithin f Set.univ x

theorem hasMarkovDerivWithinAt_def (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ)
    (s : Set ℝ) (x : ℝ) :
    HasMarkovDerivWithinAt f f' s x ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • markovSub (f y) (f x)) (𝓝[s \ {x}] x) (𝓝 f') := Iff.rfl

theorem hasMarkovDerivAt_def (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ) (x : ℝ) :
    HasMarkovDerivAt f f' x ↔ HasMarkovDerivWithinAt f f' Set.univ x := Iff.rfl

@[simp]
theorem hasMarkovDerivWithinAt_univ (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ)
    (x : ℝ) :
    HasMarkovDerivWithinAt f f' Set.univ x ↔ HasMarkovDerivAt f f' x := Iff.rfl

@[simp]
theorem markovDerivWithin_univ (f : ℝ → NonemptyInterval ℝ) (x : ℝ) :
    markovDerivWithin f Set.univ x = markovDeriv f x := rfl

theorem hasMarkovDerivAt_iff_tendsto_nhdsNE {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} :
    HasMarkovDerivAt f f' x ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • markovSub (f y) (f x)) (𝓝[≠] x) (𝓝 f') := by
  simp only [HasMarkovDerivAt, HasMarkovDerivWithinAt, ← compl_eq_univ_sdiff]

theorem hasMarkovDerivAt_iff_tendsto_add_zero {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} :
    HasMarkovDerivAt f f' x ↔
      Tendsto (fun h ↦ h⁻¹ • markovSub (f (x + h)) (f x)) (𝓝[≠] 0) (𝓝 f') := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE]
  have hmap : 𝓝[≠] x = Filter.map (fun h : ℝ ↦ x + h) (𝓝[≠] 0) := by simp
  rw [hmap, Filter.tendsto_map'_iff]
  simp [Function.comp_def]

theorem HasMarkovDerivWithinAt.mono {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ}
    {s t : Set ℝ} {x : ℝ} (h : HasMarkovDerivWithinAt f f' t x) (hst : s ⊆ t) :
    HasMarkovDerivWithinAt f f' s x :=
  h.mono_left (nhdsWithin_mono x (sdiff_subset_sdiff_left hst))

theorem HasMarkovDerivAt.hasMarkovDerivWithinAt {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {s : Set ℝ} {x : ℝ} (h : HasMarkovDerivAt f f' x) :
    HasMarkovDerivWithinAt f f' s x :=
  h.mono (subset_univ s)

theorem HasMarkovDerivAt.unique {f : ℝ → NonemptyInterval ℝ} {f₁' f₂' : NonemptyInterval ℝ}
    {x : ℝ} (h₁ : HasMarkovDerivAt f f₁' x) (h₂ : HasMarkovDerivAt f f₂' x) : f₁' = f₂' :=
  tendsto_nhds_unique (hasMarkovDerivAt_iff_tendsto_nhdsNE.mp h₁)
    (hasMarkovDerivAt_iff_tendsto_nhdsNE.mp h₂)

theorem HasMarkovDerivAt.markovDeriv {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ}
    {x : ℝ} (h : HasMarkovDerivAt f f' x) : markovDeriv f x = f' := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE] at h
  change Filter.limUnder (𝓝[Set.univ \ {x}] x) _ = f'
  simp_rw [← compl_eq_univ_sdiff]
  exact h.limUnder_eq

theorem MarkovDifferentiableAt.hasMarkovDerivAt {f : ℝ → NonemptyInterval ℝ} {x : ℝ}
    (h : MarkovDifferentiableAt f x) : HasMarkovDerivAt f (markovDeriv f x) x := by
  rcases h with ⟨f', hf'⟩
  rwa [hf'.markovDeriv]

theorem HasMarkovDerivAt.markovDifferentiableAt {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} (h : HasMarkovDerivAt f f' x) :
    MarkovDifferentiableAt f x :=
  ⟨f', h⟩

theorem HasMarkovDerivAt.congr_of_eventuallyEq {f g : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} (h : HasMarkovDerivAt f f' x)
    (hfg : f =ᶠ[𝓝 x] g) : HasMarkovDerivAt g f' x := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE] at h ⊢
  have hfx : f x = g x := hfg.eq_of_nhds
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfg] with y hy
  rw [hy, hfx]

theorem hasMarkovDerivAt_const (c : NonemptyInterval ℝ) (x : ℝ) :
    HasMarkovDerivAt (fun _ ↦ c) 0 x := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE]
  simp only [markovSub_self, smul_zero, tendsto_const_nhds]

@[simp]
theorem hasMarkovDerivAt_const_iff {c f' : NonemptyInterval ℝ} {x : ℝ} :
    HasMarkovDerivAt (fun _ ↦ c) f' x ↔ f' = 0 :=
  ⟨fun h ↦ h.unique (hasMarkovDerivAt_const c x), fun h ↦ h ▸ hasMarkovDerivAt_const c x⟩

@[simp]
theorem markovDeriv_const (c : NonemptyInterval ℝ) (x : ℝ) :
    markovDeriv (fun _ ↦ c) x = 0 :=
  (hasMarkovDerivAt_const c x).markovDeriv

theorem HasMarkovDerivAt.const_smul {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ}
    {x : ℝ} (c : ℝ) (h : HasMarkovDerivAt f f' x) :
    HasMarkovDerivAt (fun y ↦ c • f y) (c • f') x := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE] at h ⊢
  have hcont : Tendsto (fun q : NonemptyInterval ℝ ↦ c • q) (𝓝 f') (𝓝 (c • f')) :=
    (continuous_smul.comp (continuous_const.prodMk continuous_id)).tendsto f'
  refine (hcont.comp h).congr fun y ↦ ?_
  dsimp only [Function.comp_def]
  rw [← smul_markovSub, ← mul_smul_real, ← mul_smul_real, mul_comm c]

theorem HasMarkovDerivAt.neg {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {x : ℝ}
    (h : HasMarkovDerivAt f f' x) : HasMarkovDerivAt (fun y ↦ -f y) (-f') x := by
  simpa only [← neg_one_smul] using h.const_smul (-1)

theorem HasMarkovDerivAt.pure_of_hasDerivAt {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasMarkovDerivAt (fun y ↦ pure (g y)) (pure g') x := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE]
  have hslope := hg.tendsto_slope
  refine ((continuous_pure.tendsto g').comp hslope).congr fun y ↦ ?_
  simp [slope_def_field, markovSub_pure, smul_pure, div_eq_inv_mul]

theorem HasMarkovDerivAt.continuousAt {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ}
    {x : ℝ} (h : HasMarkovDerivAt f f' x) : ContinuousAt f x := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp h
  have hsub : Tendsto (fun y : ℝ ↦ y - x) (𝓝 x) (𝓝 0) :=
    (continuous_sub_right x).tendsto' x 0 (sub_self x)
  have habs : Tendsto (fun y : ℝ ↦ |y - x|) (𝓝[≠] x) (𝓝 0) :=
    ((continuous_abs.tendsto' 0 0 abs_zero).comp hsub).mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun y ↦ |y - x| * ‖(y - x)⁻¹ • markovSub (f y) (f x)‖)
      (𝓝[≠] x) (𝓝 (0 * ‖f'‖)) :=
    habs.mul ((continuous_norm_interval.tendsto f').comp hlim)
  rw [zero_mul] at hmul
  have hdist : Tendsto (fun y ↦ dist (f y) (f x)) (𝓝[≠] x) (𝓝 0) := by
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hy
    rw [norm_smul, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hsub_ne), one_mul,
      norm_markovSub]
  have hev : ∀ᶠ y in 𝓝[≠] x, dist (f y) (f x) < ε := hdist (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with y hy
  by_cases hyx : y = x
  · subst hyx; simpa using hε
  · exact hy hyx

theorem HasMarkovDerivAt.midpoint_hasDerivAt {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} (h : HasMarkovDerivAt f f' x) :
    HasDerivAt (fun t ↦ ((f t).fst + (f t).snd) / 2) ((f'.fst + f'.snd) / 2) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp h
  have hcont : Continuous (fun a : NonemptyInterval ℝ ↦ (a.fst + a.snd) / 2) :=
    (continuous_fst.add continuous_snd).div_const 2
  refine ((hcont.tendsto f').comp hlim).congr fun y ↦ ?_
  dsimp only [Function.comp_def]
  rw [fst_add_snd_smul, fst_add_snd_markovSub, slope_def_field]
  ring

theorem HasMarkovDerivAt.comp_affine {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ}
    {a b t : ℝ} (h : HasMarkovDerivAt f f' (a * t + b)) :
    HasMarkovDerivAt (fun s ↦ f (a * s + b)) (a • f') t := by
  rw [hasMarkovDerivAt_iff_tendsto_add_zero] at h ⊢
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_mul, zero_add, markovSub_self, smul_zero, zero_smul, tendsto_const_nhds]
  · have hmap : Tendsto (fun s : ℝ ↦ a * s) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun s : ℝ ↦ a * s) (𝓝 0) (𝓝 0) :=
          (continuous_const_mul a).tendsto' 0 0 (mul_zero a)
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        exact mul_ne_zero ha hs
    have hcont : Continuous (fun q : NonemptyInterval ℝ ↦ a • q) :=
      continuous_smul.comp (continuous_const.prodMk continuous_id)
    have hcomp := (hcont.tendsto f').comp (h.comp hmap)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (_ : s ≠ 0)
    dsimp only [Function.comp_def]
    rw [← mul_smul_real, mul_inv_rev, mul_comm s⁻¹ a⁻¹, ← mul_assoc,
      mul_inv_cancel₀ ha, one_mul, mul_add, add_right_comm]

theorem HasMarkovDerivAt.of_endpoints {f : ℝ → NonemptyInterval ℝ} {a b x : ℝ}
    (hfst : HasDerivAt (fun t ↦ (f t).fst) a x) (hsnd : HasDerivAt (fun t ↦ (f t).snd) b x) :
    HasMarkovDerivAt f (unordered a b) x := by
  rw [hasMarkovDerivAt_iff_tendsto_nhdsNE]
  have h1 := hfst.tendsto_slope
  have h2 := hsnd.tendsto_slope
  have hpair : Tendsto (fun y ↦ (slope (fun t ↦ (f t).fst) x y, slope (fun t ↦ (f t).snd) x y))
      (𝓝[≠] x) (𝓝 (a, b)) := h1.prodMk_nhds h2
  refine ((continuous_unordered.tendsto (a, b)).comp hpair).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (_ : y ≠ x)
  dsimp only [Function.comp_def]
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x)⁻¹ with hinv | hinv
  · rw [smul_of_nonneg hinv]
    ext
    · simp only [fst_unordered, fst_markovSub]
      exact (mul_min_of_nonneg _ _ hinv).symm
    · simp only [snd_unordered, snd_markovSub]
      exact (mul_max_of_nonneg _ _ hinv).symm
  · rw [smul_of_nonpos hinv]
    ext
    · simp only [fst_unordered, snd_markovSub]
      exact (mul_max_nonpos' hinv).symm
    · simp only [snd_unordered, fst_markovSub]
      exact (mul_min_nonpos' hinv).symm

theorem HasMarkovDerivAt.of_unordered_endpoints {g h : ℝ → ℝ} {a b x : ℝ}
    (hg : HasDerivAt g a x) (hh : HasDerivAt h b x) :
    HasMarkovDerivAt (fun t ↦ unordered (g t) (h t)) (unordered a b) x := by
  rcases lt_trichotomy (g x) (h x) with hlt | heq | hgt
  · have hev : ∀ᶠ t in 𝓝 x, g t ≤ h t := by
      have hsub : ContinuousAt (fun t ↦ g t - h t) x := hg.continuousAt.sub hh.continuousAt
      exact (hsub.eventually (Iio_mem_nhds (sub_neg.mpr hlt))).mono
        fun t ht ↦ sub_nonpos.mp (le_of_lt ht)
    have hfst : HasDerivAt (fun t ↦ (unordered (g t) (h t)).fst) a x := by
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [fst_unordered, min_eq_left ht]
    have hsnd : HasDerivAt (fun t ↦ (unordered (g t) (h t)).snd) b x := by
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [snd_unordered, max_eq_right ht]
    exact HasMarkovDerivAt.of_endpoints hfst hsnd
  · rw [hasMarkovDerivAt_iff_tendsto_nhdsNE]
    have hpair : Tendsto (fun y ↦ (slope g x y, slope h x y)) (𝓝[≠] x) (𝓝 (a, b)) :=
      hg.tendsto_slope.prodMk_nhds hh.tendsto_slope
    refine ((continuous_unordered.tendsto (a, b)).comp hpair).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (_ : y ≠ x)
    dsimp only [Function.comp_def]
    simp only [slope_def_field, div_eq_inv_mul]
    have hmsub : markovSub (unordered (g y) (h y)) (unordered (g x) (h x)) =
        unordered (g y - g x) (h y - h x) := by
      rw [markovSub_def, fst_unordered, snd_unordered, fst_unordered, snd_unordered,
        ← heq, min_self, max_self, min_sub_const_eq, max_sub_const_eq]
      rcases le_total (g y - g x) (h y - g x) with hle | hle <;> simp [hle]
    rw [hmsub]
    rcases le_total 0 (y - x)⁻¹ with hinv | hinv
    · rw [smul_of_nonneg hinv]
      ext
      · simp only [fst_unordered]
        exact (mul_min_of_nonneg _ _ hinv).symm
      · simp only [snd_unordered]
        exact (mul_max_of_nonneg _ _ hinv).symm
    · rw [smul_of_nonpos hinv]
      ext
      · simp only [fst_unordered, snd_unordered]
        exact (mul_max_nonpos' hinv).symm
      · simp only [snd_unordered, fst_unordered]
        exact (mul_min_nonpos' hinv).symm
  · have hev : ∀ᶠ t in 𝓝 x, h t ≤ g t := by
      have hsub : ContinuousAt (fun t ↦ h t - g t) x := hh.continuousAt.sub hg.continuousAt
      exact (hsub.eventually (Iio_mem_nhds (sub_neg.mpr hgt))).mono
        fun t ht ↦ sub_nonpos.mp (le_of_lt ht)
    have hfst : HasDerivAt (fun t ↦ (unordered (g t) (h t)).fst) b x := by
      refine hh.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [fst_unordered, min_eq_right ht]
    have hsnd : HasDerivAt (fun t ↦ (unordered (g t) (h t)).snd) a x := by
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      rw [snd_unordered, max_eq_left ht]
    rw [unordered_comm]
    exact HasMarkovDerivAt.of_endpoints hfst hsnd

/-! ### Metric and remainder characterizations -/

/-- `HasMarkovDerivAt f f' x` is equivalent to
`dist (f (x + h) ⊖ₘ f x) (h • f') = o(|h|)` as `h → 0` (`h ≠ 0`). -/
theorem hasMarkovDerivAt_iff_tendsto_dist {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} :
    HasMarkovDerivAt f f' x ↔
      Tendsto (fun h ↦ |h|⁻¹ * dist (markovSub (f (x + h)) (f x)) (h • f')) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasMarkovDerivAt_iff_tendsto_add_zero, tendsto_iff_dist_tendsto_zero]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  have heq : f' = h⁻¹ • (h • f') := by
    rw [← mul_smul_real, inv_mul_cancel₀ hh, one_smul]
  nth_rw 1 [heq]
  rw [dist_smul, abs_inv]

/-- `HasMarkovDerivAt f f' x` is equivalent to the existence of `E : ℝ → NonemptyInterval ℝ`
tending to `0` at `0` such that `(f (x + h) ⊖ₘ f x) ⊖ₘ (h • f') = |h| • E h` near `0`. -/
theorem hasMarkovDerivAt_iff_markovSub_remainder {f : ℝ → NonemptyInterval ℝ}
    {f' : NonemptyInterval ℝ} {x : ℝ} :
    HasMarkovDerivAt f f' x ↔
      ∃ E : ℝ → NonemptyInterval ℝ, Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ᶠ h in 𝓝 0, markovSub (markovSub (f (x + h)) (f x)) (h • f') = |h| • E h := by
  rw [hasMarkovDerivAt_iff_tendsto_dist]
  constructor
  · intro hlim
    refine ⟨fun h ↦ |h|⁻¹ • markovSub (markovSub (f (x + h)) (f x)) (h • f'), ?_, ?_⟩
    · rw [Metric.tendsto_nhds]
      intro ε hε
      have hev := Metric.tendsto_nhds.mp hlim ε hε
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with h hh
      by_cases hh0 : h = 0
      · subst hh0; simpa using hε
      · have hlt := hh hh0
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg h)) dist_nonneg)] at hlt
        rw [← norm_eq_dist_zero, norm_smul, abs_inv, abs_abs, norm_markovSub]
        exact hlt
    · filter_upwards with h
      by_cases hh : h = 0
      · subst hh; simp
      · rw [← mul_smul_real, mul_inv_cancel₀ (abs_ne_zero.mpr hh), one_smul]
  · rintro ⟨E, hE, heq⟩
    have hnorm : Tendsto (fun h ↦ ‖E h‖) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (continuous_norm_interval.tendsto 0).comp hE
    refine (hnorm.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
    rw [← norm_markovSub, hh, norm_smul, abs_abs, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hh0), one_mul]

/-! ### Counterexamples to unscaled and Minkowski-additive remainder formulations -/

/-- Counterexample showing that dropping the `|h|` scaling factor in the remainder allows
non-differentiable continuous interval functions: `t ↦ pure |t|` satisfies
`(f h ⊖ₘ f 0) = h • 0 + E h` with `E h → 0`, yet is not Markov differentiable at `0`. -/
theorem exists_continuous_not_hasMarkovDerivAt :
    ∃ f : ℝ → NonemptyInterval ℝ, Continuous f ∧
      (∃ E : ℝ → NonemptyInterval ℝ, Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ h, markovSub (f h) (f 0) = h • 0 + E h) ∧
      ¬ MarkovDifferentiableAt f 0 := by
  let f : ℝ → NonemptyInterval ℝ := fun t ↦ pure |t|
  refine ⟨f, continuous_pure.comp continuous_abs, ⟨f, ?_, fun h ↦ by simp [f]⟩, ?_⟩
  · simpa [f, Function.comp_def] using
      (continuous_pure.comp continuous_abs).tendsto' 0 0 (by simp)
  · rintro ⟨f', hf'⟩
    rw [hasMarkovDerivAt_iff_tendsto_add_zero] at hf'
    have hpos : Tendsto (fun h : ℝ ↦ h⁻¹ • markovSub (f (0 + h)) (f 0)) (𝓝[>] 0) (𝓝 f') :=
      hf'.mono_left (nhdsGT_le_nhdsNE 0)
    have hneg : Tendsto (fun h : ℝ ↦ h⁻¹ • markovSub (f (0 + h)) (f 0)) (𝓝[<] 0) (𝓝 f') :=
      hf'.mono_left (nhdsLT_le_nhdsNE 0)
    have heq1 : Tendsto (fun _ : ℝ ↦ pure (1 : ℝ)) (𝓝[>] 0) (𝓝 f') := by
      refine hpos.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [f, abs_of_pos hh, smul_pure, inv_mul_cancel₀ hh.ne']
    have heq2 : Tendsto (fun _ : ℝ ↦ pure (-1 : ℝ)) (𝓝[<] 0) (𝓝 f') := by
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      simp [f, abs_of_neg hh, smul_pure, mul_neg, inv_mul_cancel₀ hh.ne]
    have h1 : f' = pure 1 := tendsto_nhds_unique heq1 tendsto_const_nhds
    have h2 : f' = pure (-1) := tendsto_nhds_unique heq2 tendsto_const_nhds
    have hcontr := pure_injective (h1.symm.trans h2)
    norm_num at hcontr

/-- Counterexample showing that writing Minkowski addition `=` + `+` instead of `⊖ₘ` on the LHS
fails even for smooth polynomial interval functions: `f t = [0, t ^ 2 + t + 1]` is Markov
differentiable at `0` with `f'(0) = [0, 1]`, yet for every `h ∈ (-1, 0)` no `E ∈ NonemptyInterval ℝ`
satisfies `f h ⊖ₘ f 0 = h • f'(0) + E`. -/
theorem exists_hasMarkovDerivAt_no_add_remainder :
    ∃ (f : ℝ → NonemptyInterval ℝ) (f' : NonemptyInterval ℝ),
      HasMarkovDerivAt f f' 0 ∧
      ∀ h ∈ Ioo (-1 : ℝ) 0, ¬ ∃ E : NonemptyInterval ℝ, markovSub (f h) (f 0) = h • f' + E := by
  let f : ℝ → NonemptyInterval ℝ := fun t ↦
    ⟨(0, t ^ 2 + t + 1), by nlinarith [sq_nonneg (t + 1 / 2)]⟩
  let f' : NonemptyInterval ℝ := ⟨(0, 1), zero_le_one⟩
  have hderiv : HasMarkovDerivAt f f' 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (f t).fst) 0 0 := hasDerivAt_const 0 0
    have h2 : HasDerivAt (fun t : ℝ ↦ (f t).snd) 1 0 := by
      have hd := (((hasDerivAt_id (0 : ℝ)).pow 2).add (hasDerivAt_id 0)).add_const 1
      simpa [f] using hd.congr_deriv (by norm_num)
    simpa [f', unordered_of_le zero_le_one] using HasMarkovDerivAt.of_endpoints h1 h2
  refine ⟨f, f', hderiv, fun h hh ⟨E, hE⟩ ↦ ?_⟩
  have hlt1 : h ^ 2 + h < 0 := by nlinarith [hh.1, hh.2]
  have hsmul : h • f' = ⟨(h, 0), hh.2.le⟩ := by
    rw [smul_of_nonpos hh.2.le]
    ext <;> simp [f']
  have hm : markovSub (f h) (f 0) = ⟨(h ^ 2 + h, 0), hlt1.le⟩ := by
    rw [markovSub_def]
    have hsub1 : (f h).fst - (f 0).fst = 0 := by simp [f]
    have hsub2 : (f h).snd - (f 0).snd = h ^ 2 + h := by simp [f]
    rw [hsub1, hsub2, unordered_of_ge hlt1.le]
  rw [hm, hsmul] at hE
  have hfst := congrArg (fun x : NonemptyInterval ℝ ↦ x.fst) hE
  have hsnd := congrArg (fun x : NonemptyInterval ℝ ↦ x.snd) hE
  change h ^ 2 + h = h + E.fst at hfst
  change (0 : ℝ) = 0 + E.snd at hsnd
  have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh.2.ne
  linarith [E.fst_le_snd]

/-! ### Markov's Mean-Value Theorem -/

/-- **Markov's Mean-Value Inclusion Theorem** (Markov 1979, Theorem 9):
if `p < q`, `f : ℝ → NonemptyInterval ℝ` is continuous on `[p, q]`, and `f` has Markov derivative
`f' ξ` at every `ξ ∈ (p, q)`, then `f q ⊖ₘ f p ⊆ ⋃ ξ ∈ (p, q), (q - p) • f' ξ`. -/
theorem markovSub_subset_iUnion_smul_markovDeriv_Ioo {f f' : ℝ → NonemptyInterval ℝ} {p q : ℝ}
    (hpq : p < q) (hc : ContinuousOn f (Icc p q))
    (hd : ∀ ξ ∈ Ioo p q, HasMarkovDerivAt f (f' ξ) ξ) :
    ((markovSub (f q) (f p) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Ioo p q, (((q - p) • f' ξ : NonemptyInterval ℝ) : Set ℝ) := by
  intro z hz
  set c := z / (q - p)
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  have hz_eq : z = (q - p) * c := (mul_div_cancel₀ z hqp).symm
  suffices hmem : ∃ ξ ∈ Ioo p q, c ∈ f' ξ by
    rcases hmem with ⟨ξ, hξ, hcξ⟩
    exact mem_iUnion₂.mpr ⟨ξ, hξ, hz_eq ▸ smul_mem_smul hcξ⟩
  by_contra hnot
  push Not at hnot
  let u : ℝ → ℝ := fun t ↦ (f t).fst - c * t
  let v : ℝ → ℝ := fun t ↦ (f t).snd - c * t
  let m : ℝ → ℝ := fun t ↦ ((f t).fst + (f t).snd) / 2 - c * t
  have huc : ContinuousOn u (Icc p q) :=
    (continuous_fst.comp_continuousOn hc).sub (continuous_const.mul continuous_id).continuousOn
  have hvc : ContinuousOn v (Icc p q) :=
    (continuous_snd.comp_continuousOn hc).sub (continuous_const.mul continuous_id).continuousOn
  have hm_deriv : ∀ ξ ∈ Ioo p q,
      HasDerivWithinAt m (((f' ξ).fst + (f' ξ).snd) / 2 - c) (Ioo p q) ξ := by
    intro ξ hξ
    have hm_at : HasDerivAt m (((f' ξ).fst + (f' ξ).snd) / 2 - c) ξ :=
      ((hd ξ hξ).midpoint_hasDerivAt).sub (by simpa using (hasDerivAt_id ξ).const_mul c)
    exact hm_at.hasDerivWithinAt
  have hsign : (∀ ξ ∈ Ioo p q, c < (f' ξ).fst) ∨ (∀ ξ ∈ Ioo p q, (f' ξ).snd < c) := by
    by_contra hboth
    rw [not_or] at hboth
    rcases hboth with ⟨h1, h2⟩
    push Not at h1 h2
    rcases h1 with ⟨ξ₂, hξ₂, hle₂⟩
    rcases h2 with ⟨ξ₁, hξ₁, hle₁⟩
    have hnot1 := hnot ξ₁ hξ₁
    have hnot2 := hnot ξ₂ hξ₂
    have hlt1 : c < (f' ξ₁).fst := by
      rcases lt_or_ge c (f' ξ₁).fst with hlt | hge
      · exact hlt
      · exact absurd ⟨hge, hle₁⟩ hnot1
    have hlt2 : (f' ξ₂).snd < c := by
      rcases lt_or_ge (f' ξ₂).snd c with hlt | hge
      · exact hlt
      · exact absurd ⟨hle₂, hge⟩ hnot2
    let m' : ℝ → ℝ := fun ξ ↦ ((f' ξ).fst + (f' ξ).snd) / 2 - c
    have hm1_pos : 0 < m' ξ₁ := by dsimp only [m']; linarith [(f' ξ₁).fst_le_snd]
    have hm2_neg : m' ξ₂ < 0 := by dsimp only [m']; linarith [(f' ξ₂).fst_le_snd]
    have hord := ordConnected_Ioo.image_hasDerivWithinAt hm_deriv
    have h0_mem : (0 : ℝ) ∈ m' '' Ioo p q :=
      hord.out ⟨ξ₂, hξ₂, rfl⟩ ⟨ξ₁, hξ₁, rfl⟩ ⟨hm2_neg.le, hm1_pos.le⟩
    rcases h0_mem with ⟨ξ₀, hξ₀, hξ₀_eq⟩
    rcases lt_or_ge c (f' ξ₀).fst with ha | ha
    · have : 0 < m' ξ₀ := by dsimp only [m']; linarith [(f' ξ₀).fst_le_snd]
      linarith
    · rcases lt_or_ge (f' ξ₀).snd c with hb | hb
      · have : m' ξ₀ < 0 := by dsimp only [m']; linarith [(f' ξ₀).fst_le_snd]
        linarith
      · exact hnot ξ₀ hξ₀ ⟨ha, hb⟩
  have hprod : (u q - u p) * (v q - v p) ≤ 0 := by
    have hmin_le : min ((f q).fst - (f p).fst) ((f q).snd - (f p).snd) ≤ z := hz.1
    have hle_max : z ≤ max ((f q).fst - (f p).fst) ((f q).snd - (f p).snd) := hz.2
    have hu_sub : u q - u p = ((f q).fst - (f p).fst) - z := by
      dsimp only [u]; rw [hz_eq]; ring
    have hv_sub : v q - v p = ((f q).snd - (f p).snd) - z := by
      dsimp only [v]; rw [hz_eq]; ring
    rw [hu_sub, hv_sub]
    rcases le_total ((f q).fst - (f p).fst) ((f q).snd - (f p).snd) with h | h
    · rw [min_eq_left h] at hmin_le
      rw [max_eq_right h] at hle_max
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmin_le) (sub_nonneg.mpr hle_max)
    · rw [min_eq_right h] at hmin_le
      rw [max_eq_left h] at hle_max
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle_max) (sub_nonpos.mpr hmin_le)
  rcases hsign with hpos | hneg
  · have hloc_uv : ∀ ξ ∈ Ioo p q, ∃ δ > 0,
        (∀ y ∈ Ioo (ξ - δ) ξ, u y < u ξ ∧ v y < v ξ) ∧
        (∀ y ∈ Ioo ξ (ξ + δ), u ξ < u y ∧ v ξ < v y) := by
      intro ξ hξ
      have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp (hd ξ hξ)
      have hfst_lim : Tendsto (fun y ↦ ((y - ξ)⁻¹ • markovSub (f y) (f ξ)).fst)
          (𝓝[≠] ξ) (𝓝 (f' ξ).fst) :=
        (continuous_fst.tendsto (f' ξ)).comp hlim
      have hev : ∀ᶠ y in 𝓝[≠] ξ, c < ((y - ξ)⁻¹ • markovSub (f y) (f ξ)).fst :=
        hfst_lim (lt_mem_nhds (hpos ξ hξ))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hne : y ≠ ξ := hy.2.ne
        have hdist : dist y ξ < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        have hlt := hball hdist hne
        have hsub_neg : y - ξ < 0 := sub_neg.mpr hy.2
        have hinv_neg : (y - ξ)⁻¹ < 0 := inv_lt_zero.mpr hsub_neg
        rw [smul_of_nonpos hinv_neg.le] at hlt
        change c < (y - ξ)⁻¹ * (markovSub (f y) (f ξ)).snd at hlt
        have hmul : (markovSub (f y) (f ξ)).snd < c * (y - ξ) := by
          have h1 := mul_lt_mul_of_neg_left hlt hsub_neg
          rw [← mul_assoc, mul_inv_cancel₀ hsub_neg.ne, one_mul, mul_comm (y - ξ) c] at h1
          exact h1
        rw [snd_markovSub, max_lt_iff] at hmul
        exact ⟨by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩
      · have hne : y ≠ ξ := hy.1.ne'
        have hdist : dist y ξ < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        have hlt := hball hdist hne
        have hsub_pos : 0 < y - ξ := sub_pos.mpr hy.1
        have hinv_pos : 0 < (y - ξ)⁻¹ := inv_pos.mpr hsub_pos
        rw [smul_of_nonneg hinv_pos.le] at hlt
        change c < (y - ξ)⁻¹ * (markovSub (f y) (f ξ)).fst at hlt
        have hmul : c * (y - ξ) < (markovSub (f y) (f ξ)).fst := by
          have h1 := mul_lt_mul_of_pos_left hlt hsub_pos
          rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul, mul_comm (y - ξ) c] at h1
          exact h1
        rw [fst_markovSub, lt_min_iff] at hmul
        exact ⟨by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩
    have hu_lt : u p < u q := lt_endpoints_of_local_inc hpq huc fun ξ hξ ↦
      let ⟨δ, hδ, h1, h2⟩ := hloc_uv ξ hξ
      ⟨δ, hδ, fun y hy ↦ (h1 y hy).1, fun y hy ↦ (h2 y hy).1⟩
    have hv_lt : v p < v q := lt_endpoints_of_local_inc hpq hvc fun ξ hξ ↦
      let ⟨δ, hδ, h1, h2⟩ := hloc_uv ξ hξ
      ⟨δ, hδ, fun y hy ↦ (h1 y hy).2, fun y hy ↦ (h2 y hy).2⟩
    have hpos_prod : 0 < (u q - u p) * (v q - v p) :=
      mul_pos (sub_pos.mpr hu_lt) (sub_pos.mpr hv_lt)
    linarith
  · have hloc_uv : ∀ ξ ∈ Ioo p q, ∃ δ > 0,
        (∀ y ∈ Ioo (ξ - δ) ξ, -u y < -u ξ ∧ -v y < -v ξ) ∧
        (∀ y ∈ Ioo ξ (ξ + δ), -u ξ < -u y ∧ -v ξ < -v y) := by
      intro ξ hξ
      have hlim := hasMarkovDerivAt_iff_tendsto_nhdsNE.mp (hd ξ hξ)
      have hsnd_lim : Tendsto (fun y ↦ ((y - ξ)⁻¹ • markovSub (f y) (f ξ)).snd)
          (𝓝[≠] ξ) (𝓝 (f' ξ).snd) :=
        (continuous_snd.tendsto (f' ξ)).comp hlim
      have hev : ∀ᶠ y in 𝓝[≠] ξ, ((y - ξ)⁻¹ • markovSub (f y) (f ξ)).snd < c :=
        hsnd_lim (gt_mem_nhds (hneg ξ hξ))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hne : y ≠ ξ := hy.2.ne
        have hdist : dist y ξ < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        have hlt := hball hdist hne
        have hsub_neg : y - ξ < 0 := sub_neg.mpr hy.2
        have hinv_neg : (y - ξ)⁻¹ < 0 := inv_lt_zero.mpr hsub_neg
        rw [smul_of_nonpos hinv_neg.le] at hlt
        change (y - ξ)⁻¹ * (markovSub (f y) (f ξ)).fst < c at hlt
        have hmul : c * (y - ξ) < (markovSub (f y) (f ξ)).fst := by
          have h1 := mul_lt_mul_of_neg_left hlt hsub_neg
          rw [← mul_assoc, mul_inv_cancel₀ hsub_neg.ne, one_mul, mul_comm (y - ξ) c] at h1
          exact h1
        rw [fst_markovSub, lt_min_iff] at hmul
        exact ⟨by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩
      · have hne : y ≠ ξ := hy.1.ne'
        have hdist : dist y ξ < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
        have hlt := hball hdist hne
        have hsub_pos : 0 < y - ξ := sub_pos.mpr hy.1
        have hinv_pos : 0 < (y - ξ)⁻¹ := inv_pos.mpr hsub_pos
        rw [smul_of_nonneg hinv_pos.le] at hlt
        change (y - ξ)⁻¹ * (markovSub (f y) (f ξ)).snd < c at hlt
        have hmul : (markovSub (f y) (f ξ)).snd < c * (y - ξ) := by
          have h1 := mul_lt_mul_of_pos_left hlt hsub_pos
          rw [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul, mul_comm (y - ξ) c] at h1
          exact h1
        rw [snd_markovSub, max_lt_iff] at hmul
        exact ⟨by dsimp only [u]; linarith, by dsimp only [v]; linarith⟩
    have hu_lt : -u p < -u q := lt_endpoints_of_local_inc (u := fun t ↦ -u t) hpq huc.neg
      fun ξ hξ ↦ let ⟨δ, hδ, h1, h2⟩ := hloc_uv ξ hξ
      ⟨δ, hδ, fun y hy ↦ (h1 y hy).1, fun y hy ↦ (h2 y hy).1⟩
    have hv_lt : -v p < -v q := lt_endpoints_of_local_inc (u := fun t ↦ -v t) hpq hvc.neg
      fun ξ hξ ↦ let ⟨δ, hδ, h1, h2⟩ := hloc_uv ξ hξ
      ⟨δ, hδ, fun y hy ↦ (h1 y hy).2, fun y hy ↦ (h2 y hy).2⟩
    have hpos_prod : 0 < (u q - u p) * (v q - v p) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith

/-- Closed-interval form of Markov's Mean-Value Inclusion Theorem (`p ≤ q`):
if `f` is Markov differentiable on `[p, q]`, then `f q ⊖ₘ f p ⊆ ⋃ ξ ∈ [p, q], (q - p) • f' ξ`. -/
theorem markovSub_subset_iUnion_smul_markovDeriv_Icc {f f' : ℝ → NonemptyInterval ℝ} {p q : ℝ}
    (hpq : p ≤ q) (hd : ∀ ξ ∈ Icc p q, HasMarkovDerivAt f (f' ξ) ξ) :
    ((markovSub (f q) (f p) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ ξ ∈ Icc p q, (((q - p) • f' ξ : NonemptyInterval ℝ) : Set ℝ) := by
  rcases hpq.eq_or_lt with rfl | hpq_lt
  · intro z hz
    simp only [markovSub_self, coe_zero, Set.mem_zero] at hz
    subst hz
    refine mem_iUnion₂.mpr ⟨p, left_mem_Icc.mpr le_rfl, ?_⟩
    simp
  · have hc : ContinuousOn f (Icc p q) := fun ξ hξ ↦ (hd ξ hξ).continuousAt.continuousWithinAt
    have hIoo := markovSub_subset_iUnion_smul_markovDeriv_Ioo hpq_lt hc
      fun ξ hξ ↦ hd ξ (Ioo_subset_Icc_self hξ)
    intro z hz
    obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (hIoo hz)
    exact mem_iUnion₂.mpr ⟨ξ, Ioo_subset_Icc_self hξ, hzξ⟩

end

end NonemptyInterval
