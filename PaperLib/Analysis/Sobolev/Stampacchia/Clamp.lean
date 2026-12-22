module

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice

/-!
# Two-Sided Stampacchia Clamping and Piecewise-`C¹` Corner Splines on `W^{1,p}`

For `1 ≤ p < ∞`, this module develops two-sided Stampacchia clamping `T_{a,b}(u)` (`a ≤ 0 ≤ b`)
and origin-anchored piecewise-`C¹` corner spline compositions on `W^{1,p}(Ω, μ)` for arbitrary
open subsets `Ω` of a finite-dimensional real inner product space `E`, establishing a.e. value and
weak-gradient formulas, norm contraction and `M → ∞` norm approximation, continuity of smooth and
piecewise-`C¹` Lipschitz compositions, and stability of the Dirichlet subspace `w1p0Submodule`.

## Main declarations

* `TauCeti.cornerSpline`, `TauCeti.cornerSpline_def`, `TauCeti.cornerSpline_zero_of_nonneg`:
  origin-anchored piecewise-`C¹` corner splines.
* `TauCeti.W1p.clamp`, `TauCeti.W1p.clamp_def`, `TauCeti.W1p.clamp_zero_zero`,
  `TauCeti.W1p.value_clamp_ae`, `TauCeti.W1p.gradient_clamp_ae`, `TauCeti.W1p.norm_clamp_le`,
  `TauCeti.W1p.continuous_clamp`, `TauCeti.W1p.clamp_mem_w1p0Submodule`,
  `TauCeti.W1p.tendsto_clamp_nat_atTop`, `TauCeti.W1p.tendsto_clamp_atTop`: two-sided Stampacchia
  clamping, norm contraction, continuity, `W^{1,p}_0` stability, and `atTop` norm convergence.
* `TauCeti.W1p.continuous_contDiffComp`: norm continuity of smooth Lipschitz composition.
* `TauCeti.W1p.cornerSplineComp`, `TauCeti.W1p.cornerSplineComp_def`,
  `TauCeti.W1p.value_cornerSplineComp_ae`, `TauCeti.W1p.eq_cornerSplineComp_of_value_ae_eq`,
  `TauCeti.W1p.gradient_cornerSplineComp_ae`,
  `TauCeti.W1p.gradient_cornerSplineComp_ae_eq_zero_on_upperKnot`,
  `TauCeti.W1p.gradient_cornerSplineComp_ae_eq_zero_on_lowerKnot`,
  `TauCeti.W1p.continuous_cornerSplineComp`, `TauCeti.W1p.cornerSplineComp_mem_w1p0Submodule`:
  piecewise-`C¹` corner chain rule, continuity, and Dirichlet stability.

## References

* Flank D. M. Bezerra, Silvia Sastre-Gómez, *Non-autonomous problem for a $2m$-th order
  semilinear nonlocal parabolic equation*, arXiv:2507.20257 (2025) (source licensed under CC0
  1.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Origin-anchored piecewise-`C¹` corner splines -/

/-- Origin-anchored spline `G₀ t + ∑ i, c i * max (t - a i) 0 + ∑ j, d j * max (-t - b j) 0`. -/
def cornerSpline {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (G₀ : ℝ → ℝ)
    (a c : ι₁ → ℝ) (b d : ι₂ → ℝ) (t : ℝ) : ℝ :=
  G₀ t + (∑ i : ι₁, c i * max (t - a i) 0) + ∑ j : ι₂, d j * max (-t - b j) 0

/-- Definitional formula for `TauCeti.cornerSpline`. -/
theorem cornerSpline_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (G₀ : ℝ → ℝ)
    (a c : ι₁ → ℝ) (b d : ι₂ → ℝ) (t : ℝ) :
    cornerSpline G₀ a c b d t =
      G₀ t + (∑ i : ι₁, c i * max (t - a i) 0) + ∑ j : ι₂, d j * max (-t - b j) 0 := rfl

/-- An origin-anchored corner spline with nonnegative knots vanishes at `0`. -/
@[simp, grind =]
theorem cornerSpline_zero_of_nonneg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ}
    (hG₀ : G₀ 0 = 0) {a c : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) {b d : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) :
    cornerSpline G₀ a c b d 0 = 0 := by
  rw [cornerSpline_def, hG₀, zero_add,
    Finset.sum_eq_zero fun i _ ↦ by rw [zero_sub, max_eq_right (neg_nonpos.mpr (ha i)), mul_zero],
    Finset.sum_eq_zero fun j _ ↦ by
      rw [neg_zero, zero_sub, max_eq_right (neg_nonpos.mpr (hb j)), mul_zero], add_zero]

/-! ### Two-sided Stampacchia clamping on `W^{1,p}` -/

section ClampAndSpline

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

private theorem value_posPart_ae (hp : p ≠ ∞) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.posPart hp u)) =ᵐ[mu.restrict Omega] fun x ↦ max (W1p.value u x) 0 :=
  W1p.value_posPart hp u ▸ Lp.coeFn_posPart (W1p.value u)

private theorem ext_value_ae {u v : W1p mu Omega p}
    (h : ⇑(W1p.value u) =ᵐ[mu.restrict Omega] ⇑(W1p.value v)) : u = v :=
  W1p.ext_value (Lp.ext h)

/-- Two-sided Stampacchia clamping `T_{a,b}(u)` on `W^{1,p}(Ω, μ)` for `p ≠ ∞` and `a ≤ 0 ≤ b`. -/
def W1p.clamp (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p mu Omega p) : W1p mu Omega p :=
  (W1p.posPart hp u - W1p.posPartAbove hp hb u) -
    (W1p.negPart hp u - W1p.posPartAbove hp (neg_nonneg.mpr ha) (-u))

/-- Definitional formula for `TauCeti.W1p.clamp`. -/
theorem W1p.clamp_def (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p mu Omega p) :
    W1p.clamp hp ha hb u =
      (W1p.posPart hp u - W1p.posPartAbove hp hb u) -
        (W1p.negPart hp u - W1p.posPartAbove hp (neg_nonneg.mpr ha) (-u)) := rfl

/-- Clamping to `[0, 0]` annihilates every `u ∈ W^{1,p}(Ω, μ)`. -/
@[simp, grind =] theorem W1p.clamp_zero_zero (hp : p ≠ ∞) (u : W1p mu Omega p) :
    W1p.clamp hp le_rfl le_rfl u = 0 := by
  rw [W1p.clamp_def, W1p.posPartAbove_zero, sub_self, zero_sub, W1p.negPart_def]
  have h0 : W1p.posPartAbove hp (neg_nonneg.mpr (le_refl (0 : ℝ))) (-u) = W1p.posPart hp (-u) := by
    refine ext_value_ae ?_
    filter_upwards [W1p.value_posPartAbove_ae hp (neg_nonneg.mpr (le_refl (0 : ℝ))) (-u),
      value_posPart_ae hp (-u)] with x h1 h2
    rw [h1, h2, neg_zero, sub_zero]
  rw [h0, sub_self, neg_zero]

private lemma clamp_scalar_identity {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (t : ℝ) :
    (max t 0 - max (t - b) 0) - (max (-t) 0 - max (-t - -a) 0) = min (max t a) b := by
  rcases lt_or_ge t a with hta | hta
  · rw [max_eq_right (hta.le.trans ha), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_right hta.le, min_eq_left (ha.trans hb)]; ring
  · rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left hta, min_eq_left (ht0.le.trans hb)]; ring
    · rcases le_or_gt t b with htb | htb
      · rw [max_eq_left ht0, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left hta, min_eq_left htb]; ring
      · rw [max_eq_left ht0, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left hta, min_eq_right htb.le]; ring

/-- Pointwise value of `W1p.clamp` almost everywhere on `(Ω, μ)`. -/
@[simp] theorem W1p.value_clamp_ae (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.clamp hp ha hb u)) =ᵐ[mu.restrict Omega]
      fun x ↦ min (max (W1p.value u x) a) b := by
  rw [W1p.clamp_def]
  set A := W1p.posPart hp u - W1p.posPartAbove hp hb u
  set B := W1p.negPart hp u - W1p.posPartAbove hp (neg_nonneg.mpr ha) (-u)
  filter_upwards [W1p.value_sub_ae A B,
    W1p.value_sub_ae (W1p.posPart hp u) (W1p.posPartAbove hp hb u),
    W1p.value_sub_ae (W1p.negPart hp u) (W1p.posPartAbove hp (neg_nonneg.mpr ha) (-u)),
    value_posPart_ae hp u, W1p.value_posPartAbove_ae hp hb u, W1p.value_negPart_ae hp u,
    W1p.value_posPartAbove_ae hp (neg_nonneg.mpr ha) (-u), W1p.value_neg_ae u]
    with x hAB hA hB hpv hpb hnv hpa hneg
  rw [hAB, Pi.sub_apply, hA, Pi.sub_apply, hB, Pi.sub_apply, hpv, hpb, hnv, hpa,
    hneg, Pi.neg_apply]
  exact clamp_scalar_identity ha hb (W1p.value u x)

/-- Weak gradient of `W1p.clamp` almost everywhere on `(Ω, μ)`: `{a < u < b}.indicator (∇u)`. -/
@[simp] theorem W1p.gradient_clamp_ae (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.clamp hp ha hb u)) =ᵐ[mu.restrict Omega]
      {x | a < W1p.value u x ∧ W1p.value u x < b}.indicator ⇑(W1p.gradient u) := by
  rw [W1p.clamp_def, map_sub, map_sub, map_sub]
  set g1 := W1p.gradient (W1p.posPart hp u)
  set g2 := W1p.gradient (W1p.posPartAbove hp hb u)
  set g3 := W1p.gradient (W1p.negPart hp u)
  set g4 := W1p.gradient (W1p.posPartAbove hp (neg_nonneg.mpr ha) (-u))
  filter_upwards [Lp.coeFn_sub (g1 - g2) (g3 - g4), Lp.coeFn_sub g1 g2, Lp.coeFn_sub g3 g4,
    W1p.gradient_posPart_ae hp u, W1p.gradient_posPartAbove_ae hp hb u,
    W1p.gradient_negPart_ae hp u, W1p.gradient_posPartAbove_ae hp (neg_nonneg.mpr ha) (-u),
    W1p.value_neg_ae u, map_neg W1p.gradient u ▸ Lp.coeFn_neg (W1p.gradient u),
    W1p.gradient_ae_eq_zero_on_level_set hp u 0, W1p.gradient_ae_eq_zero_on_level_set hp u a,
    W1p.gradient_ae_eq_zero_on_level_set hp u b]
    with x hsub h12 h34 hg1 hg2 hg3 hg4 hvneg hgn hz0 hza hzb
  rw [hsub, Pi.sub_apply, h12, Pi.sub_apply, h34, Pi.sub_apply, hg1, hg2, hg3, hg4]
  have hneg_ind : {y | -a < W1p.value (-u) y}.indicator (⇑(W1p.gradient (-u))) x =
      if W1p.value u x < a then -W1p.gradient u x else 0 := by
    by_cases hlt : W1p.value u x < a
    · rw [indicator_of_mem (by rw [mem_ofPred_eq, hvneg, Pi.neg_apply]; linarith),
        hgn, Pi.neg_apply, ite_eq_left hlt]
    · rw [indicator_of_notMem (by
        rw [mem_ofPred_eq, hvneg, Pi.neg_apply]; linarith [not_lt.mp hlt]),
        ite_eq_right hlt]
  rw [hneg_ind]
  simp only [Set.indicator_apply, mem_ofPred_eq]
  rcases lt_trichotomy (W1p.value u x) a with hta | heqa | hta
  · simp [not_lt.mpr (hta.le.trans ha), not_lt.mpr ((hta.le.trans ha).trans hb),
      hta.trans_le ha, hta, not_lt.mpr hta.le]
  · simp [hza heqa]
  · rcases lt_trichotomy (W1p.value u x) 0 with ht0 | heq0 | ht0
    · simp [not_lt.mpr ht0.le, not_lt.mpr (ht0.le.trans hb), ht0, not_lt.mpr hta.le, hta,
        ht0.trans_le hb]
    · simp [hz0 heq0]
    · rcases lt_trichotomy (W1p.value u x) b with htb | heqb | htb
      · simp [ht0, not_lt.mpr htb.le, not_lt.mpr ht0.le, not_lt.mpr hta.le, hta, htb]
      · simp [hzb heqb]
      · simp [ht0, htb, not_lt.mpr ht0.le, not_lt.mpr hta.le, not_lt.mpr htb.le]

/-- Two-sided Stampacchia clamping is a norm contraction on `W^{1,p}(Ω, μ)`. -/
theorem W1p.norm_clamp_le (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p mu Omega p) : ‖W1p.clamp hp ha hb u‖ ≤ ‖u‖ :=
  W1p.norm_le_of_value_gradient_le (W1p.clamp hp ha hb u) u
    ((W1p.value_clamp_ae hp ha hb u).mono fun x hv ↦ by
      rw [hv, Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_le.mpr ⟨le_min ((neg_abs_le _).trans (le_max_left _ _))
        ((neg_nonpos.mpr (abs_nonneg _)).trans hb),
        min_le_of_left_le (max_le (le_abs_self _) (ha.trans (abs_nonneg _)))⟩)
    ((W1p.gradient_clamp_ae hp ha hb u).mono fun _ hg ↦ hg ▸ norm_indicator_le_norm_self _ _)

/-- Continuity of `W1p.clamp` in the `W^{1,p}` norm. -/
theorem W1p.continuous_clamp (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Continuous (W1p.clamp (mu := mu) (Omega := Omega) hp ha hb) :=
  ((W1p.continuous_posPart hp).sub (W1p.continuous_posPartAbove hp hb)).sub
    ((W1p.continuous_negPart hp).sub
      ((W1p.continuous_posPartAbove hp (neg_nonneg.mpr ha)).comp continuous_neg))

/-- Stability of `w1p0Submodule` under `W1p.clamp`. -/
theorem W1p.clamp_mem_w1p0Submodule (hp : p ≠ ∞) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.clamp hp ha hb u ∈ w1p0Submodule mu Omega p :=
  (w1p0Submodule mu Omega p).sub_mem
    ((w1p0Submodule mu Omega p).sub_mem (W1p.posPart_mem_w1p0Submodule hp hu)
      (W1p.posPartAbove_mem_w1p0Submodule hp hb hu))
    ((w1p0Submodule mu Omega p).sub_mem (W1p.negPart_mem_w1p0Submodule hp hu)
      (W1p.posPartAbove_mem_w1p0Submodule hp (neg_nonneg.mpr ha)
        ((w1p0Submodule mu Omega p).neg_mem hu)))

private theorem sub_clamp_symm_eq (hp : p ≠ ∞) {M : ℝ} (hM : 0 ≤ M) (u : W1p mu Omega p) :
    u - W1p.clamp hp (neg_nonpos.mpr hM) hM u =
      W1p.posPartAbove hp hM u - W1p.posPartAbove hp hM (-u) := by
  have hnegM : W1p.posPartAbove hp (neg_nonneg.mpr (neg_nonpos.mpr hM)) (-u) =
      W1p.posPartAbove hp hM (-u) := by
    refine ext_value_ae ?_
    filter_upwards [W1p.value_posPartAbove_ae hp (neg_nonneg.mpr (neg_nonpos.mpr hM)) (-u),
      W1p.value_posPartAbove_ae hp hM (-u)] with x h1 h2
    rw [h1, h2, neg_neg]
  rw [W1p.clamp_def, hnegM]
  have h1 : u = W1p.posPart hp u - W1p.negPart hp u := (W1p.posPart_sub_negPart hp u).symm
  nth_rw 1 [h1]; abel

private theorem norm_posPartAbove_antitone (hp : p ≠ ∞) {k l : ℝ} (hk : 0 ≤ k) (hkl : k ≤ l)
    (u : W1p mu Omega p) :
    ‖W1p.posPartAbove hp (hk.trans hkl) u‖ ≤ ‖W1p.posPartAbove hp hk u‖ :=
  W1p.norm_le_of_value_gradient_le (W1p.posPartAbove hp (hk.trans hkl) u)
    (W1p.posPartAbove hp hk u)
    (((W1p.value_posPartAbove_ae hp (hk.trans hkl) u).and
      (W1p.value_posPartAbove_ae hp hk u)).mono fun x ⟨hv1, hv2⟩ ↦ by
      rw [hv1, hv2, Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (sub_le_sub_left hkl _) le_rfl)
    (((W1p.gradient_posPartAbove_ae hp (hk.trans hkl) u).and
      (W1p.gradient_posPartAbove_ae hp hk u)).mono fun x ⟨hg1, hg2⟩ ↦ by
      rw [hg1, hg2]
      by_cases hl : l < W1p.value u x
      · rw [indicator_of_mem hl, indicator_of_mem (hkl.trans_lt hl)]
      · rw [indicator_of_notMem hl, norm_zero]; exact norm_nonneg _)

private theorem tendsto_posPartAbove_nat_atTop (hp : p ≠ ∞) (u : W1p mu Omega p) :
    Tendsto (fun k : ℕ ↦ W1p.posPartAbove hp (Nat.cast_nonneg k) u) atTop (𝓝 0) := by
  refine tendsto_subtype_rng.mpr <| W1p.tendsto_jet_Lp_of_dominated hp
    (f := fun _ ↦ (u : Sobolev1JetLp mu Omega p)) tendsto_const_nhds (fun k ↦ ?_) ?_
  · filter_upwards [W1p.jet_norm_le_of_value_gradient_le
      (W1p.posPartAbove hp (Nat.cast_nonneg k) u) u zero_le_one
      ((W1p.value_posPartAbove_ae hp (Nat.cast_nonneg k) u).mono fun x hv ↦ by
        rw [hv, one_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        exact max_le ((sub_le_self _ (Nat.cast_nonneg k)).trans (le_abs_self _)) (abs_nonneg _))
      ((W1p.gradient_posPartAbove_ae hp (Nat.cast_nonneg k) u).mono fun _ hg ↦ by
        rw [hg, one_mul]; exact norm_indicator_le_norm_self _ _)] with _ hx
    simpa only [one_mul] using hx
  · filter_upwards [Lp.coeFn_zero (Sobolev1Jet E) p (mu.restrict Omega),
      ae_all_iff.mpr (fun k : ℕ ↦
        W1p.coe_ae_eq_toLp_value_gradient (W1p.posPartAbove hp (Nat.cast_nonneg k) u)),
      ae_all_iff.mpr (fun k : ℕ ↦ W1p.value_posPartAbove_ae hp (Nat.cast_nonneg k) u),
      ae_all_iff.mpr (fun k : ℕ ↦ W1p.gradient_posPartAbove_ae hp (Nat.cast_nonneg k) u)]
      with x hx0 hjet hv hg
    change Tendsto (fun n ↦ (W1p.posPartAbove hp (Nat.cast_nonneg n) u :
      Sobolev1JetLp mu Omega p) x) atTop (𝓝 ((0 : Sobolev1JetLp mu Omega p) x))
    rw [hx0, Pi.zero_apply]
    obtain ⟨N, hN⟩ := exists_nat_gt (W1p.value u x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hlt : W1p.value u x < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
    rw [hjet k, hv k, hg k, max_eq_right (sub_nonpos.mpr hlt.le),
      indicator_of_notMem (not_lt.mpr hlt.le)]; rfl

private theorem tendsto_posPartAbove_real_atTop (hp : p ≠ ∞) (u : W1p mu Omega p) :
    Tendsto (fun M : ℝ ↦ W1p.posPartAbove hp (le_max_right M 0) u) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnat : Tendsto (fun k : ℕ ↦ ‖W1p.posPartAbove hp (Nat.cast_nonneg k) u‖) atTop (𝓝 0) := by
    simpa [sub_zero] using
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_posPartAbove_nat_atTop hp u)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hnat.comp tendsto_nat_floor_atTop)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
  rw [sub_zero]
  exact norm_posPartAbove_antitone hp (Nat.cast_nonneg ⌊M⌋₊)
    ((Nat.floor_le hM).trans (le_max_left M 0)) u

/-- Stampacchia clamping norm convergence `T_{-k, k}(u) → u` in `W^{1,p}(Ω, μ)` as `k → ∞`. -/
theorem W1p.tendsto_clamp_nat_atTop (hp : p ≠ ∞) (u : W1p mu Omega p) :
    Tendsto (fun k : ℕ ↦
      W1p.clamp hp (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u) atTop (𝓝 u) := by
  have hdiff : Tendsto (fun k : ℕ ↦ u -
      W1p.clamp hp (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u) atTop (𝓝 0) := by
    simp_rw [sub_clamp_symm_eq hp (Nat.cast_nonneg _) u]
    simpa using (tendsto_posPartAbove_nat_atTop hp u).sub (tendsto_posPartAbove_nat_atTop hp (-u))
  simpa [sub_sub_cancel] using (tendsto_const_nhds (x := u)).sub hdiff

/-- Continuous-threshold Stampacchia clamping convergence `T_{-M, M}(u) → u` as `M → +∞`. -/
theorem W1p.tendsto_clamp_atTop (hp : p ≠ ∞) (u : W1p mu Omega p) :
    Tendsto (fun M : ℝ ↦
      W1p.clamp hp (neg_nonpos.mpr (le_max_right M 0)) (le_max_right M 0) u) atTop (𝓝 u) := by
  have hdiff : Tendsto (fun M : ℝ ↦ u -
      W1p.clamp hp (neg_nonpos.mpr (le_max_right M 0)) (le_max_right M 0) u) atTop (𝓝 0) := by
    simp_rw [sub_clamp_symm_eq hp (le_max_right _ 0) u]
    simpa using (tendsto_posPartAbove_real_atTop hp u).sub (tendsto_posPartAbove_real_atTop hp (-u))
  simpa [sub_sub_cancel] using (tendsto_const_nhds (x := u)).sub hdiff

/-! ### Piecewise-`C¹` corner spline chain rule, continuity, and Dirichlet stability -/

/-- Norm continuity of smooth Lipschitz composition `W1p.contDiffComp` on `W^{1,p}(Ω, μ)`. -/
theorem W1p.continuous_contDiffComp {F : ℝ → ℝ} {M : ℝ≥0} (hp : p ≠ ∞)
    (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (hF0 : F 0 = 0) :
    Continuous (W1p.contDiffComp (mu := mu) (Omega := Omega) hp hF hM hF0) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM
  have hcont_d : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  rw [continuous_iff_seqContinuous]
  intro a u ha
  apply tendsto_subtype_rng.mpr
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hsrc : Tendsto (fun n ↦ (a (ns n) : Sobolev1JetLp mu Omega p)) atTop
      (𝓝 (u : Sobolev1JetLp mu Omega p)) := (tendsto_subtype_rng.mp ha).comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hsrc).exists_seq_tendsto_ae
  refine ⟨ms, W1p.tendsto_jet_Lp_of_dominated hp
    (f := fun n ↦ (M : ℝ) • (a (ns (ms n)) : Sobolev1JetLp mu Omega p))
    ((hsrc.comp hms.tendsto_atTop).const_smul (M : ℝ)) (fun n ↦ ?_) ?_⟩
  · filter_upwards [W1p.jet_norm_le_of_value_gradient_le
      (W1p.contDiffComp hp hF hM hF0 (a (ns (ms n)))) (a (ns (ms n))) M.coe_nonneg
      ((W1p.value_contDiffComp_ae hp hF hM hF0 (a (ns (ms n)))).mono fun x hv ↦ by
        rw [hv]
        simpa [hF0, dist_zero_right] using hlip.dist_le_mul (W1p.value (a (ns (ms n))) x) 0)
      ((W1p.gradient_contDiffComp_ae hp hF hM hF0 (a (ns (ms n)))).mono fun x hg ↦ by
        rw [hg, norm_smul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [← NNReal.coe_le_coe] using hM (W1p.value (a (ns (ms n))) x)) (norm_nonneg _)),
      Lp.coeFn_smul (M : ℝ) (a (ns (ms n)) : Sobolev1JetLp mu Omega p)] with x hle hsmul
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
    exact hle
  · let jetMap : Sobolev1Jet E → Sobolev1Jet E :=
      fun z ↦ WithLp.toLp 2 (F z.fst, deriv F z.fst • z.snd)
    have hcont_jet : Continuous jetMap :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        ((hF.continuous.comp (WithLp.continuous_fst 2 ℝ E)).prodMk
          ((hcont_d.comp (WithLp.continuous_fst 2 ℝ E)).smul (WithLp.continuous_snd 2 ℝ E)))
    have hjet_eq (w : W1p mu Omega p) :
        ∀ᵐ x ∂mu.restrict Omega,
          (W1p.contDiffComp hp hF hM hF0 w : Sobolev1JetLp mu Omega p) x =
            jetMap ((w : Sobolev1JetLp mu Omega p) x) := by
      filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (W1p.contDiffComp hp hF hM hF0 w),
        W1p.coe_ae_eq_toLp_value_gradient w, W1p.value_contDiffComp_ae hp hF hM hF0 w,
        W1p.gradient_contDiffComp_ae hp hF hM hF0 w] with x hj1 hj2 hv hg
      rw [hj1, hv, hg, hj2]; rfl
    filter_upwards [hae, ae_all_iff.mpr (fun n ↦ hjet_eq (a (ns (ms n)))), hjet_eq u]
      with x hx hgn hu_eq
    rw [hu_eq]
    exact ((hcont_jet.tendsto _).comp hx).congr' (Eventually.of_forall fun n ↦ (hgn n).symm)

/-- Sobolev composition `G_⋆(u)` with an origin-anchored spline `cornerSpline G₀ a c b d`. -/
def W1p.cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ} {M : ℝ≥0}
    (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M) (hG₀0 : G₀ 0 = 0)
    {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) : W1p mu Omega p :=
  W1p.contDiffComp hp hG₀ hM hG₀0 u +
    (∑ i : ι₁, c i • W1p.posPartAbove hp (ha i) u) +
    ∑ j : ι₂, d j • W1p.posPartAbove hp (hb j) (-u)

/-- Definitional formula for `TauCeti.W1p.cornerSplineComp`. -/
theorem W1p.cornerSplineComp_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ}
    {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) :
    W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u =
      W1p.contDiffComp hp hG₀ hM hG₀0 u +
        (∑ i : ι₁, c i • W1p.posPartAbove hp (ha i) u) +
        ∑ j : ι₂, d j • W1p.posPartAbove hp (hb j) (-u) := rfl

/-- Almost everywhere value of `W1p.cornerSplineComp` via `cornerSpline G₀ a c b d`. -/
@[simp] theorem W1p.value_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ}
    {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) :
    ⇑(W1p.value (W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u)) =ᵐ[mu.restrict Omega]
      fun x ↦ cornerSpline G₀ a c b d (W1p.value u x) := by
  rw [W1p.cornerSplineComp_def]
  set T₀ := W1p.contDiffComp hp hG₀ hM hG₀0 u
  set S₁ := ∑ i : ι₁, c i • W1p.posPartAbove hp (ha i) u
  set S₂ := ∑ j : ι₂, d j • W1p.posPartAbove hp (hb j) (-u)
  filter_upwards [W1p.value_add_ae (T₀ + S₁) S₂, W1p.value_add_ae T₀ S₁,
    W1p.value_contDiffComp_ae hp hG₀ hM hG₀0 u,
    W1p.value_finsetSum_ae Finset.univ (fun i ↦ c i • W1p.posPartAbove hp (ha i) u),
    W1p.value_finsetSum_ae Finset.univ (fun j ↦ d j • W1p.posPartAbove hp (hb j) (-u)),
    ae_all_iff.mpr (fun i ↦ W1p.value_smul_ae (c i) (W1p.posPartAbove hp (ha i) u)),
    ae_all_iff.mpr (fun j ↦ W1p.value_smul_ae (d j) (W1p.posPartAbove hp (hb j) (-u))),
    ae_all_iff.mpr (fun i ↦ W1p.value_posPartAbove_ae hp (ha i) u),
    ae_all_iff.mpr (fun j ↦ W1p.value_posPartAbove_ae hp (hb j) (-u)), W1p.value_neg_ae u]
    with x h12 h01 hT₀ hS₁ hS₂ hc₁ hd₂ hp₁ hp₂ hneg
  rw [h12, Pi.add_apply, h01, Pi.add_apply, hT₀, hS₁, hS₂, cornerSpline_def]
  have heq1 : (∑ i : ι₁, W1p.value (c i • W1p.posPartAbove hp (ha i) u) x) =
      ∑ i : ι₁, c i * max (W1p.value u x - a i) 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hc₁ i, Pi.smul_apply, hp₁ i, smul_eq_mul]
  have heq2 : (∑ j : ι₂, W1p.value (d j • W1p.posPartAbove hp (hb j) (-u)) x) =
      ∑ j : ι₂, d j * max (-W1p.value u x - b j) 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hd₂ j, Pi.smul_apply, hp₂ j, hneg, Pi.neg_apply, smul_eq_mul]
  rw [heq1, heq2]

/-- Uniqueness of `W1p.cornerSplineComp` by its almost-everywhere pointwise value on `(Ω, μ)`. -/
theorem W1p.eq_cornerSplineComp_of_value_ae_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u w : W1p mu Omega p)
    (hw : ⇑(W1p.value w) =ᵐ[mu.restrict Omega]
      fun x ↦ cornerSpline G₀ a c b d (W1p.value u x)) :
    w = W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u :=
  W1p.ext_value (Lp.ext (hw.trans
    (W1p.value_cornerSplineComp_ae hp hG₀ hM hG₀0 ha c hb d u).symm))

/-- Piecewise-`C¹` corner chain rule: explicit weak gradient of `W1p.cornerSplineComp` a.e. -/
@[simp] theorem W1p.gradient_cornerSplineComp_ae {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ}
    {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) :
    ⇑(W1p.gradient (W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u)) =ᵐ[mu.restrict Omega]
      fun x ↦ (deriv G₀ (W1p.value u x) +
        (∑ i : ι₁, c i * ({y | a i < W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x)) -
        ∑ j : ι₂, d j * ({y | W1p.value u y < -b j}.indicator (fun _ ↦ (1 : ℝ)) x)) •
          W1p.gradient u x := by
  rw [W1p.cornerSplineComp_def]
  set T₀ := W1p.contDiffComp hp hG₀ hM hG₀0 u
  set S₁ := ∑ i : ι₁, c i • W1p.posPartAbove hp (ha i) u
  set S₂ := ∑ j : ι₂, d j • W1p.posPartAbove hp (hb j) (-u)
  have hgS₁ : W1p.gradient S₁ = ∑ i : ι₁, c i • W1p.gradient (W1p.posPartAbove hp (ha i) u) := by
    simp only [S₁, map_sum, map_smul]
  have hgS₂ : W1p.gradient S₂ =
      ∑ j : ι₂, d j • W1p.gradient (W1p.posPartAbove hp (hb j) (-u)) := by
    simp only [S₂, map_sum, map_smul]
  rw [map_add, map_add, hgS₁, hgS₂]
  set g₁ := fun i : ι₁ ↦ W1p.gradient (W1p.posPartAbove hp (ha i) u)
  set g₂ := fun j : ι₂ ↦ W1p.gradient (W1p.posPartAbove hp (hb j) (-u))
  filter_upwards [Lp.coeFn_add (W1p.gradient T₀ + ∑ i, c i • g₁ i) (∑ j, d j • g₂ j),
    Lp.coeFn_add (W1p.gradient T₀) (∑ i, c i • g₁ i),
    W1p.gradient_contDiffComp_ae hp hG₀ hM hG₀0 u,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • g₁ i),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j ↦ d j • g₂ j),
    ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul (c i) (g₁ i)),
    ae_all_iff.mpr (fun j ↦ Lp.coeFn_smul (d j) (g₂ j)),
    ae_all_iff.mpr (fun i ↦ W1p.gradient_posPartAbove_ae hp (ha i) u),
    ae_all_iff.mpr (fun j ↦ W1p.gradient_posPartAbove_ae hp (hb j) (-u)),
    W1p.value_neg_ae u, map_neg W1p.gradient u ▸ Lp.coeFn_neg (W1p.gradient u)]
    with x h12 h01 hg0 hsum1 hsum2 hsmul1 hsmul2 hgpos1 hgpos2 hvneg hgn
  rw [h12, Pi.add_apply, h01, Pi.add_apply, hg0, hsum1, hsum2, sub_smul, add_smul,
    Finset.sum_smul, Finset.sum_smul]
  have heq1 : (∑ i : ι₁, (c i • W1p.gradient (W1p.posPartAbove hp (ha i) u)) x) =
      ∑ i : ι₁, (c i * {y | a i < W1p.value u y}.indicator (fun _ ↦ (1 : ℝ)) x) •
        W1p.gradient u x :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hsmul1 i, Pi.smul_apply, hgpos1 i]
      by_cases hi : a i < W1p.value u x <;> simp [hi]
  have heq2 : (∑ j : ι₂, (d j • W1p.gradient (W1p.posPartAbove hp (hb j) (-u))) x) =
      -(∑ j : ι₂, (d j * {y | W1p.value u y < -b j}.indicator (fun _ ↦ (1 : ℝ)) x) •
        W1p.gradient u x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsmul2 j, Pi.smul_apply, hgpos2 j]
    by_cases hj : W1p.value u x < -b j
    · rw [indicator_of_mem (by rw [mem_ofPred_eq, hvneg, Pi.neg_apply]; linarith),
        hgn, Pi.neg_apply, indicator_of_mem hj, mul_one, smul_neg]
    · rw [indicator_of_notMem (by rw [mem_ofPred_eq, hvneg, Pi.neg_apply]; linarith [not_lt.mp hj]),
        indicator_of_notMem hj, mul_zero, smul_zero, zero_smul, neg_zero]
  rw [heq1, heq2, sub_eq_add_neg]

/-- Weak gradient of `W1p.cornerSplineComp` vanishes a.e. on upper knot level sets `{u = a i}`. -/
theorem W1p.gradient_cornerSplineComp_ae_eq_zero_on_upperKnot {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ} {M : ℝ≥0} (hp : p ≠ ∞)
    (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M) (hG₀0 : G₀ 0 = 0)
    {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) (i₀ : ι₁) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = a i₀ →
      W1p.gradient (W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u) x = 0 := by
  filter_upwards [W1p.gradient_cornerSplineComp_ae hp hG₀ hM hG₀0 ha c hb d u,
    W1p.gradient_ae_eq_zero_on_level_set hp u (a i₀)] with x hgrad hlev hux
  rw [hgrad, hlev hux, smul_zero]

/-- Weak gradient of `W1p.cornerSplineComp` vanishes a.e. on lower knot level sets `{u = -b j}`. -/
theorem W1p.gradient_cornerSplineComp_ae_eq_zero_on_lowerKnot {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ} {M : ℝ≥0} (hp : p ≠ ∞)
    (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M) (hG₀0 : G₀ 0 = 0)
    {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) (u : W1p mu Omega p) (j₀ : ι₂) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = -b j₀ →
      W1p.gradient (W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u) x = 0 := by
  filter_upwards [W1p.gradient_cornerSplineComp_ae hp hG₀ hM hG₀0 ha c hb d u,
    W1p.gradient_ae_eq_zero_on_level_set hp u (-b j₀)] with x hgrad hlev hux
  rw [hgrad, hlev hux, smul_zero]

private lemma continuous_finsetSum_of_continuous {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [AddCommMonoid Y] [ContinuousAdd Y] (s : Finset ι)
    {f : ι → X → Y} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Norm continuity of `W1p.cornerSplineComp` on `W^{1,p}(Ω, μ)`. -/
theorem W1p.continuous_cornerSplineComp {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {G₀ : ℝ → ℝ}
    {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀) (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M)
    (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i) (c : ι₁ → ℝ)
    {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ) :
    Continuous (W1p.cornerSplineComp (mu := mu) (Omega := Omega) hp hG₀ hM hG₀0 ha c hb d) :=
  ((W1p.continuous_contDiffComp hp hG₀ hM hG₀0).add
    (continuous_finsetSum_of_continuous Finset.univ fun i _ ↦
      (W1p.continuous_posPartAbove hp (ha i)).const_smul (c i))).add
    (continuous_finsetSum_of_continuous Finset.univ fun j _ ↦
      ((W1p.continuous_posPartAbove hp (hb j)).comp continuous_neg).const_smul (d j))

/-- Stability of `w1p0Submodule` under `W1p.cornerSplineComp`. -/
theorem W1p.cornerSplineComp_mem_w1p0Submodule {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {G₀ : ℝ → ℝ} {M : ℝ≥0} (hp : p ≠ ∞) (hG₀ : ContDiff ℝ 1 G₀)
    (hM : ∀ t, ‖deriv G₀ t‖₊ ≤ M) (hG₀0 : G₀ 0 = 0) {a : ι₁ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (c : ι₁ → ℝ) {b : ι₂ → ℝ} (hb : ∀ j, 0 ≤ b j) (d : ι₂ → ℝ)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.cornerSplineComp hp hG₀ hM hG₀0 ha c hb d u ∈ w1p0Submodule mu Omega p := by
  let S := (w1p0Submodule mu Omega p).toSubmodule
  exact S.add_mem (S.add_mem (W1p.contDiffComp_mem_w1p0Submodule hp hG₀ hM hG₀0 hu)
    (S.sum_mem fun i _ ↦ S.smul_mem (c i) (W1p.posPartAbove_mem_w1p0Submodule hp (ha i) hu)))
    (S.sum_mem fun j _ ↦ S.smul_mem (d j)
      (W1p.posPartAbove_mem_w1p0Submodule hp (hb j) (S.neg_mem hu)))

end ClampAndSpline

end TauCeti

end
