module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import PaperLib.Analysis.BoundedVariation.PVariation.Regulated
public import PaperLib.Analysis.BoundedVariation.Helly.Selection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Variable-Exponent Wiener Bounded Variation: Exponent Bounds, Regularity, and Selection

Characterization of uniform upper and lower exponent bounds via subinterval harmonic means,
one-sided limits and countable discontinuity locus for functions of finite variable-exponent
Wiener variation, failure of reverse superadditivity under local infimal exponent drops, and
Helly's selection theorem in $WBV_{p(\cdot)}[a, b]$.

## Main declarations

- `VariableWiener.SubInterval`: nondegenerate closed subintervals `[c, d] ⊆ [a, b]`.
- `VariableWiener.iInf_harmonicMeanExp_gt_one_and_bddAbove_iff`: equivalence between uniform
  essential bounds `1 < m ≤ p ≤ M` a.e. on `[a, b]` and `1 < inf_Q p̄(Q)` together with
  boundedness above of `{p̄(Q)}`.
- `VariableWiener.exists_tendsto_left_of_hasFiniteVarWBV`,
  `VariableWiener.exists_tendsto_right_of_hasFiniteVarWBV`: existence of finite left and right
  limits for functions of finite variable-exponent variation when `p` is bounded a.e.
- `VariableWiener.countable_not_continuousWithinAt_of_hasFiniteVarWBV`: countability of the
  relative discontinuity set on `[a, b]` for bounded measurable exponents.
- `VariableWiener.pBarInf`, `VariableWiener.pBarInf_def`, `VariableWiener.one_le_pBarInf`,
  `VariableWiener.pBarInf_le_of_mem`, `VariableWiener.exists_varWBV_gt_mul_add_of_pBarInf_lt`:
  pointwise infimal harmonic-mean exponent and failure of reverse superadditivity across
  `x ∈ (a, b)`.
- `VariableWiener.helly_selection_varWBV`: Helly's selection theorem for uniformly bounded
  infinite families of bounded variable-exponent Wiener variation on `[a, b]`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

namespace VariableWiener

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Essential and harmonic-mean exponent bounds -/

/-- Nondegenerate closed subintervals `[c, d] ⊆ [a, b]` represented as ordered pairs `(c, d)`. -/
abbrev SubInterval (a b : ℝ) : Type :=
  {q : ℝ × ℝ // a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b}

private lemma nonempty_subInterval {a b : ℝ} (hab : a < b) : Nonempty (SubInterval a b) :=
  ⟨⟨(a, b), le_rfl, hab, le_rfl⟩⟩

private lemma bddBelow_harmonicMeanExp_subInterval {a b : ℝ} {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    BddBelow (Set.range fun q : SubInterval a b ↦ harmonicMeanExp p q.val.1 q.val.2) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, rfl⟩
  exact one_le_harmonicMeanExp q.property.1 q.property.2.1 q.property.2.2 hp hp1

private lemma one_le_of_ae_one_le_and_le {a b M : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M) : 1 ≤ M := by
  by_contra hnot
  have hfalse : ∀ᵐ x ∂(volume.restrict (Icc a b)), False :=
    hpM.mono fun _ ⟨h1, hM⟩ ↦ hnot (h1.trans hM)
  have hvol : volume (Icc a b) = 0 := by
    simpa [Measure.restrict_apply' measurableSet_Icc] using ae_iff.mp hfalse
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
  exact hab.not_ge hvol

/-- Equivalence between uniform essential exponent bounds `1 < m ≤ p ≤ M` a.e. on `[a, b]` and
having both `1 < ⨅ q, harmonicMeanExp p q.1.1 q.1.2` and `BddAbove` of the range of
`harmonicMeanExp p` over all nondegenerate closed subintervals `[q.1, q.2] ⊆ [a, b]`. -/
theorem iInf_harmonicMeanExp_gt_one_and_bddAbove_iff {a b : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    (1 < ⨅ q : SubInterval a b, harmonicMeanExp p q.val.1 q.val.2 ∧
      BddAbove (Set.range fun q : SubInterval a b ↦ harmonicMeanExp p q.val.1 q.val.2)) ↔
    ∃ m M : ℝ, 1 < m ∧ ∀ᵐ x ∂(volume.restrict (Icc a b)), m ≤ p x ∧ p x ≤ M := by
  have : Nonempty (SubInterval a b) := nonempty_subInterval hab
  have h_bddBelow : BddBelow
      (Set.range fun q : SubInterval a b ↦ harmonicMeanExp p q.val.1 q.val.2) :=
    bddBelow_harmonicMeanExp_subInterval hp hp1
  constructor
  · rintro ⟨h_inf, h_bdd⟩
    set m : ℝ := ⨅ q : SubInterval a b, harmonicMeanExp p q.val.1 q.val.2
    set M : ℝ := ⨆ q : SubInterval a b, harmonicMeanExp p q.val.1 q.val.2
    have hm_pos : 0 < m := zero_lt_one.trans h_inf
    have hm_le : ∀ q : SubInterval a b, m ≤ harmonicMeanExp p q.val.1 q.val.2 :=
      fun q ↦ ciInf_le h_bddBelow q
    have h_leM : ∀ q : SubInterval a b, harmonicMeanExp p q.val.1 q.val.2 ≤ M :=
      fun q ↦ le_ciSup h_bdd q
    have hM_pos : 0 < M :=
      hm_pos.trans_le ((hm_le ⟨(a, b), le_rfl, hab, le_rfl⟩).trans
        (h_leM ⟨(a, b), le_rfl, hab, le_rfl⟩))
    have hint : IntervalIntegrable (fun t ↦ (p t)⁻¹) volume a b :=
      intervalIntegrable_inv_of_ae_one_le le_rfl hab.le le_rfl hp hp1
    have hderiv : ∀ᵐ x, x ∈ uIcc a b → ∀ c ∈ uIcc a b,
        HasDerivAt (fun y ↦ ∫ t in c..y, (p t)⁻¹) (p x)⁻¹ x :=
      hint.ae_hasDerivAt_integral
    have hae_ne_a : ∀ᵐ x, x ≠ a := ae_iff.mpr (by simp)
    have hae_ne_b : ∀ᵐ x, x ≠ b := ae_iff.mpr (by simp)
    refine ⟨m, M, h_inf, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_imp_of_ae_restrict hp1, hderiv, hae_ne_a, hae_ne_b]
      with x hx1 hxd hxa hxb hxicc
    have hp1x : 1 ≤ p x := hx1 hxicc
    have hax : a < x := lt_of_le_of_ne hxicc.1 hxa.symm
    have hxb_lt : x < b := lt_of_le_of_ne hxicc.2 hxb
    have hderiv_x : HasDerivAt (fun y ↦ ∫ t in a..y, (p t)⁻¹) (p x)⁻¹ x :=
      hxd (uIcc_of_le hab.le ▸ hxicc) a (uIcc_of_le hab.le ▸ left_mem_Icc.mpr hab.le)
    let y : ℕ → ℝ := fun n ↦ x + (b - x) / ((n : ℝ) + 2)
    have hy_gt : ∀ n : ℕ, x < y n := fun n ↦
      lt_add_of_pos_right x (div_pos (sub_pos.mpr hxb_lt) (by positivity))
    have hy_lt : ∀ n : ℕ, y n < b := fun n ↦ by
      have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (b - x) / ((n : ℝ) + 2) < b - x :=
        div_lt_self (sub_pos.mpr hxb_lt) hn2
      dsimp only [y]; linarith
    have hy_tendsto : Tendsto y atTop (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ (hy_gt n).ne')
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := b - x)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hslope_tendsto :
        Tendsto (fun n ↦ slope (fun z ↦ ∫ t in a..z, (p t)⁻¹) x (y n)) atTop (𝓝 (p x)⁻¹) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_x).comp hy_tendsto
    have hslope_mem : ∀ n : ℕ,
        slope (fun z ↦ ∫ t in a..z, (p t)⁻¹) x (y n) ∈ Icc M⁻¹ m⁻¹ := fun n ↦ by
      let q : SubInterval a b := ⟨(x, y n), hax.le, hy_gt n, (hy_lt n).le⟩
      have hint_ax : IntervalIntegrable (fun t ↦ (p t)⁻¹) volume a x :=
        intervalIntegrable_inv_of_ae_one_le le_rfl hax.le hxb_lt.le hp hp1
      have hint_ay : IntervalIntegrable (fun t ↦ (p t)⁻¹) volume a (y n) :=
        intervalIntegrable_inv_of_ae_one_le le_rfl (hax.trans (hy_gt n)).le (hy_lt n).le hp hp1
      have hsub_int : (∫ t in a..(y n), (p t)⁻¹) - (∫ t in a..x, (p t)⁻¹) =
          ∫ t in x..(y n), (p t)⁻¹ :=
        intervalIntegral.integral_interval_sub_left hint_ay hint_ax
      have hslope_eq : slope (fun z ↦ ∫ t in a..z, (p t)⁻¹) x (y n) =
          (harmonicMeanExp p x (y n))⁻¹ := by
        rw [slope_def_field, hsub_int, div_eq_inv_mul, harmonicMeanExp_def, inv_inv]
      rw [hslope_eq]
      have hqm : m ≤ harmonicMeanExp p x (y n) := hm_le q
      have hqM : harmonicMeanExp p x (y n) ≤ M := h_leM q
      have hq_pos : 0 < harmonicMeanExp p x (y n) := hm_pos.trans_le hqm
      exact ⟨inv_anti₀ hq_pos hqM, inv_anti₀ hm_pos hqm⟩
    have hinv_mem : (p x)⁻¹ ∈ Icc M⁻¹ m⁻¹ :=
      isClosed_Icc.mem_of_tendsto hslope_tendsto (Eventually.of_forall hslope_mem)
    have hpx_pos : 0 < p x := zero_lt_one.trans_le hp1x
    have hinv_pos : 0 < (p x)⁻¹ := inv_pos.mpr hpx_pos
    exact ⟨((inv_inv m).symm.trans_le (inv_anti₀ hinv_pos hinv_mem.2)).trans_eq (inv_inv (p x)),
      ((inv_inv (p x)).symm.trans_le (inv_anti₀ (inv_pos.mpr hM_pos) hinv_mem.1)).trans_eq
        (inv_inv M)⟩
  · rintro ⟨m, M, hm1, hmM⟩
    have hmp : ∀ᵐ x ∂(volume.restrict (Icc a b)), m ≤ p x := hmM.mono fun _ h ↦ h.1
    have hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M := hmM.mono fun _ h ↦ h.2
    refine ⟨hm1.trans_le (le_ciInf fun q ↦ ?_), ⟨M, ?_⟩⟩
    · exact le_harmonicMeanExp_of_ae_le q.property.1 q.property.2.1 q.property.2.2 hp hp1 hmp
    · rintro _ ⟨q, rfl⟩
      exact harmonicMeanExp_le_of_ae_le_const q.property.1 q.property.2.1 q.property.2.2 hp hp1 hpM

/-! ### One-sided limits and countable discontinuity locus -/

private lemma exists_tendsto_left_of_hasFinitePVariationOn {M : ℝ} (hM : 0 < M)
    {f : ℝ → ℝ} {a x : ℝ} (hax : a < x) (hf : HasFinitePVariationOn M f (Icc a x)) :
    ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L) := by
  by_contra hnot
  have hncauchy : ¬ Cauchy (Filter.map f (𝓝[<] x)) := fun hcauchy ↦
    hnot (CompleteSpace.complete hcauchy)
  rw [Metric.cauchy_iff] at hncauchy
  push Not at hncauchy
  have hne : (Filter.map f (𝓝[<] x)).NeBot := (nhdsWithin_Iio_neBot (le_rfl : x ≤ x)).map f
  obtain ⟨ε, hε, hosc⟩ := hncauchy hne
  have hstep : ∀ u : {u : ℝ // a ≤ u ∧ u < x},
      ∃ p : ℝ × ℝ, u.val < p.1 ∧ p.1 < p.2 ∧ p.2 < x ∧ ε ≤ dist (f p.2) (f p.1) := by
    rintro ⟨u, _, hux⟩
    obtain ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, hyd⟩ :=
      hosc (f '' Ioo u x) (Filter.image_mem_map (Ioo_mem_nhdsLT hux))
    rcases lt_trichotomy y₁ y₂ with hy12 | rfl | hy21
    · exact ⟨(y₁, y₂), hy₁.1, hy12, hy₂.2, by rw [dist_comm]; exact hyd⟩
    · simp only [dist_self] at hyd; exact absurd hyd hε.not_ge
    · exact ⟨(y₂, y₁), hy₂.1, hy21, hy₁.2, hyd⟩
  choose step hstep₁ hstep₂ hstep₃ hstep_dist using hstep
  let pair : ℕ → {p : ℝ × ℝ // a ≤ p.2 ∧ p.2 < x} :=
    Nat.rec
      (let q := step ⟨a, le_rfl, hax⟩
       ⟨q, le_rfl.trans ((hstep₁ ⟨a, le_rfl, hax⟩).trans (hstep₂ ⟨a, le_rfl, hax⟩)).le,
         hstep₃ ⟨a, le_rfl, hax⟩⟩)
      fun _ prev ↦
        let u : {u : ℝ // a ≤ u ∧ u < x} := ⟨prev.val.2, prev.property⟩
        ⟨step u, prev.property.1.trans ((hstep₁ u).trans (hstep₂ u)).le, hstep₃ u⟩
  have hpair_lt : ∀ k : ℕ, (pair k).val.1 < (pair k).val.2 := fun k ↦ by
    rcases k with _ | k <;> [exact hstep₂ ⟨a, le_rfl, hax⟩; exact hstep₂ ⟨(pair k).val.2,
        (pair k).property⟩]
  have hpair_ge : ∀ k : ℕ, a ≤ (pair k).val.1 := fun k ↦ by
    rcases k with _ | k
    · exact (hstep₁ ⟨a, le_rfl, hax⟩).le
    · exact (pair k).property.1.trans (hstep₁ ⟨(pair k).val.2, (pair k).property⟩).le
  have hpair_dist : ∀ k : ℕ, ε ≤ dist (f (pair k).val.2) (f (pair k).val.1) := fun k ↦ by
    rcases k with _ | k
    · exact hstep_dist ⟨a, le_rfl, hax⟩
    · exact hstep_dist ⟨(pair k).val.2, (pair k).property⟩
  let u : ℕ → ℝ := fun n ↦ if n % 2 = 0 then (pair (n / 2)).val.1 else (pair (n / 2)).val.2
  have hu_even : ∀ k : ℕ, u (2 * k) = (pair k).val.1 := fun k ↦ by simp [u]
  have hu_odd : ∀ k : ℕ, u (2 * k + 1) = (pair k).val.2 := fun k ↦ by
    simp [u, Nat.mul_add_div zero_lt_two]
  have hu_lt_succ : ∀ n : ℕ, u n < u (n + 1) := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hu_even, hu_odd]; exact hpair_lt k
    · rw [hu_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, hu_even]
      exact hstep₁ ⟨(pair k).val.2, (pair k).property⟩
  have hu_strict : StrictMono u := strictMono_nat_of_lt_succ hu_lt_succ
  have hu_mem : ∀ n : ℕ, u n ∈ Icc a x := fun n ↦ by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hu_even]
      exact ⟨hpair_ge k, ((hpair_lt k).trans (pair k).property.2).le⟩
    · rw [hu_odd]
      exact ⟨(pair k).property.1, (pair k).property.2.le⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (pVariationSeminorm M f (Icc a x) ^ M / ε ^ M)
  have hεM : 0 < ε ^ M := Real.rpow_pos_of_pos hε M
  have hN_mul : pVariationSeminorm M f (Icc a x) ^ M < (N : ℝ) * ε ^ M :=
    (div_lt_iff₀ hεM).mp hN
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k, fun _ _ h ↦ by dsimp at h; omega⟩
  have hsub : (Finset.range N).map emb ⊆ Finset.range (2 * N) := fun m hm ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_range] at hk ⊢; change 2 * k < 2 * N; omega
  have hterm : ∀ k : ℕ, ε ^ M ≤ dist (f (u (2 * k + 1))) (f (u (2 * k))) ^ M := fun k ↦ by
    rw [hu_odd, hu_even]
    exact Real.rpow_le_rpow hε.le (hpair_dist k) hM.le
  have hlow : (N : ℝ) * ε ^ M ≤ pVariationSeminorm M f (Icc a x) ^ M := calc
    (N : ℝ) * ε ^ M = ∑ _k ∈ Finset.range N, ε ^ M := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range N, dist (f (u (2 * k + 1))) (f (u (2 * k))) ^ M :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ m ∈ (Finset.range N).map emb, dist (f (u (m + 1))) (f (u m)) ^ M := by
      rw [Finset.sum_map]; rfl
    _ ≤ ∑ m ∈ Finset.range (2 * N), dist (f (u (m + 1))) (f (u m)) ^ M :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg dist_nonneg M
    _ ≤ pVariationSeminorm M f (Icc a x) ^ M :=
      hf.sum_dist_rpow_le hM (hu_strict.monotone.monotoneOn _) fun i _ ↦ hu_mem i
  linarith

/-- Existence of finite left limits on `(a, b]` for functions of finite variable-exponent Wiener
variation when `1 ≤ p ≤ M` a.e. on `[a, b]`. -/
theorem exists_tendsto_left_of_hasFiniteVarWBV {a b M : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : Measurable p)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    ∀ x ∈ Ioc a b, ∃ L : ℝ, Tendsto f (𝓝[<] x) (𝓝 L) := by
  intro x hx
  have hM1 : 1 ≤ M := one_le_of_ae_one_le_and_le hab hpM
  have hfM : HasFinitePVariationOn M f (Icc a x) :=
    (hf.hasFinitePVariationOn hM1 hp (hpM.mono fun _ h ↦ h.1) (hpM.mono fun _ h ↦ h.2)).mono
      (Icc_subset_Icc_right hx.2)
  exact exists_tendsto_left_of_hasFinitePVariationOn (zero_lt_one.trans_le hM1) hx.1 hfM

/-- Existence of finite right limits on `[a, b)` for functions of finite variable-exponent Wiener
variation when `1 ≤ p ≤ M` a.e. on `[a, b]`. -/
theorem exists_tendsto_right_of_hasFiniteVarWBV {a b M : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : Measurable p)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    ∀ x ∈ Ico a b, ∃ R : ℝ, Tendsto f (𝓝[>] x) (𝓝 R) := by
  intro x hx
  have hM1 : 1 ≤ M := one_le_of_ae_one_le_and_le hab hpM
  have hfM : HasFinitePVariationOn M f (Icc a b) :=
    hf.hasFinitePVariationOn hM1 hp (hpM.mono fun _ h ↦ h.1) (hpM.mono fun _ h ↦ h.2)
  let g : ℝ → ℝ := fun t ↦ f (-t)
  have hg_pvar : HasFinitePVariationOn M g (Icc (-b) (-x)) := by
    have hanti : AntitoneOn (fun t : ℝ ↦ -t) (Icc (-b) (-x)) :=
      fun _ _ _ _ htu ↦ neg_le_neg htu
    have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc (-b) (-x)) (Icc a b) := fun t ht ↦
      ⟨hx.1.trans (le_neg.mpr ht.2), neg_le.mp ht.1⟩
    rw [hasFinitePVariationOn_iff]
    exact ne_top_of_le_ne_top (hasFinitePVariationOn_iff.mp hfM)
      (ePVariationOn.comp_le_of_antitoneOn f _ hanti hmaps)
  obtain ⟨R, hR⟩ := exists_tendsto_left_of_hasFinitePVariationOn
    (zero_lt_one.trans_le hM1) (neg_lt_neg hx.2) hg_pvar
  refine ⟨R, ?_⟩
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] x) (𝓝[<] (-x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_lt_neg ht
  simpa only [Function.comp_def, g, neg_neg] using hR.comp hneg

/-- Countability of the set of relative discontinuity points in `[a, b]` for functions of finite
variable-exponent Wiener variation when `1 ≤ p ≤ M` a.e. on `[a, b]`. -/
theorem countable_not_continuousWithinAt_of_hasFiniteVarWBV {a b M : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : Measurable p)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    {x : ℝ | x ∈ Icc a b ∧ ¬ ContinuousWithinAt f (Icc a b) x}.Countable := by
  have hM1 : 1 ≤ M := one_le_of_ae_one_le_and_le hab hpM
  exact (hf.hasFinitePVariationOn hM1 hp (hpM.mono fun _ h ↦ h.1)
    (hpM.mono fun _ h ↦ h.2)).countable_not_continuousWithinAt (zero_lt_one.trans_le hM1)

/-! ### Pointwise infimal exponents and failure of reverse superadditivity -/

/-- Pointwise infimal harmonic-mean exponent of `p` over all nondegenerate closed subintervals
`[c, d] ⊆ [u, v]` containing `x`. -/
noncomputable def pBarInf (p : ℝ → ℝ) (x u v : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ c d : ℝ, u ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ v ∧ c < d ∧ r = harmonicMeanExp p c d}

/-- Unfolding identity for `pBarInf`. -/
@[simp, grind =]
theorem pBarInf_def (p : ℝ → ℝ) (x u v : ℝ) :
    pBarInf p x u v =
      sInf {r : ℝ | ∃ c d : ℝ, u ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ v ∧ c < d ∧
        r = harmonicMeanExp p c d} := rfl

private lemma pBarInf_bddBelow {a b u v : ℝ} (hau : a ≤ u) (hvb : v ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) (x : ℝ) :
    BddBelow {r : ℝ | ∃ c d : ℝ, u ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ v ∧ c < d ∧
      r = harmonicMeanExp p c d} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨c, d, huc, _, _, hdv, hcd, rfl⟩
  exact one_le_harmonicMeanExp (hau.trans huc) hcd (hdv.trans hvb) hp hp1

private lemma pBarInf_nonempty {x u v : ℝ} (hux : u ≤ x) (hxv : x ≤ v) (huv : u < v) (p : ℝ → ℝ) :
    {r : ℝ | ∃ c d : ℝ, u ≤ c ∧ c ≤ x ∧ x ≤ d ∧ d ≤ v ∧ c < d ∧
      r = harmonicMeanExp p c d}.Nonempty :=
  ⟨harmonicMeanExp p u v, u, v, le_rfl, hux, hxv, le_rfl, huv, rfl⟩

/-- When `1 ≤ p` a.e. on `[a, b]` and `a ≤ u ≤ x ≤ v ≤ b` with `u < v`, `1 ≤ pBarInf p x u v`. -/
theorem one_le_pBarInf {a b x u v : ℝ} (hau : a ≤ u) (hux : u ≤ x) (hxv : x ≤ v) (hvb : v ≤ b)
    (huv : u < v) {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) : 1 ≤ pBarInf p x u v := by
  rw [pBarInf_def]
  refine le_csInf (pBarInf_nonempty hux hxv huv p) ?_
  rintro _ ⟨c, d, huc, _, _, hdv, hcd, rfl⟩
  exact one_le_harmonicMeanExp (hau.trans huc) hcd (hdv.trans hvb) hp hp1

/-- For any `[c, d] ⊆ [u, v]` containing `x` with `c < d`,
`pBarInf p x u v ≤ harmonicMeanExp p c d`. -/
theorem pBarInf_le_of_mem {a b x u v c d : ℝ} (hau : a ≤ u) (hvb : v ≤ b)
    (huc : u ≤ c) (hcx : c ≤ x) (hxd : x ≤ d) (hdv : d ≤ v) (hcd : c < d)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    pBarInf p x u v ≤ harmonicMeanExp p c d := by
  rw [pBarInf_def]
  exact csInf_le (pBarInf_bddBelow hau hvb hp hp1 x) ⟨c, d, huc, hcx, hxd, hdv, hcd, rfl⟩

private lemma integral_inv_nonneg_and_le {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    0 ≤ ∫ t in u..v, (p t)⁻¹ ∧ (∫ t in u..v, (p t)⁻¹) ≤ v - u := by
  have hint := intervalIntegrable_inv_of_ae_one_le hau huv hvb hp hp1
  have hae : ∀ᵐ t ∂(volume.restrict (Icc u v)), 1 ≤ p t :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc hau hvb) le_rfl) hp1
  refine ⟨?_, ?_⟩
  · simpa only [intervalIntegral.integral_const, smul_zero] using
      intervalIntegral.integral_mono_ae_restrict huv intervalIntegrable_const hint
        (hae.mono fun t ht ↦ inv_nonneg.mpr (zero_lt_one.trans_le ht).le)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
      intervalIntegral.integral_mono_ae_restrict huv hint intervalIntegrable_const
        (hae.mono fun t ht ↦ inv_le_one_of_one_le₀ ht)

private lemma tendsto_harmonicMeanExp_right {a b c d₀ : ℝ} (hac : a ≤ c) (hcd₀ : c < d₀)
    (hd₀b : d₀ < b) {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    Tendsto (fun n : ℕ ↦ harmonicMeanExp p c (d₀ + (b - d₀) / ((n : ℝ) + 2)))
      atTop (𝓝 (harmonicMeanExp p c d₀)) := by
  let d : ℕ → ℝ := fun n ↦ d₀ + (b - d₀) / ((n : ℝ) + 2)
  have hd_gt : ∀ n : ℕ, d₀ < d n := fun n ↦
    lt_add_of_pos_right d₀ (div_pos (sub_pos.mpr hd₀b) (by positivity))
  have hd_lt : ∀ n : ℕ, d n < b := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (b - d₀) / ((n : ℝ) + 2) < b - d₀ := div_lt_self (sub_pos.mpr hd₀b) hn2
    dsimp only [d]; linarith
  have hd_tendsto : Tendsto d atTop (𝓝 d₀) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := d₀)).add
      ((tendsto_const_nhds (x := b - d₀)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hnorm : ∀ n : ℕ,
      ‖(∫ t in c..(d n), (p t)⁻¹) - (∫ t in c..d₀, (p t)⁻¹)‖ ≤ d n - d₀ := fun n ↦ by
    have hint_dn :=
      intervalIntegrable_inv_of_ae_one_le hac (hcd₀.trans (hd_gt n)).le (hd_lt n).le hp hp1
    have hint_d₀ := intervalIntegrable_inv_of_ae_one_le hac hcd₀.le hd₀b.le hp hp1
    obtain ⟨h_nn, h_le⟩ :=
      integral_inv_nonneg_and_le (hac.trans hcd₀.le) (hd_gt n).le (hd_lt n).le hp hp1
    rw [intervalIntegral.integral_interval_sub_left hint_dn hint_d₀, Real.norm_of_nonneg h_nn]
    exact h_le
  have hint_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ t in c..(d n), (p t)⁻¹) atTop (𝓝 (∫ t in c..d₀, (p t)⁻¹)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm (by simpa using hd_tendsto.sub_const d₀))
  have h_ne : (d₀ - c)⁻¹ * ∫ t in c..d₀, (p t)⁻¹ ≠ 0 := fun h0 ↦ by
    have h1 := one_le_harmonicMeanExp hac hcd₀ hd₀b.le hp hp1
    rw [harmonicMeanExp_def, h0, inv_zero] at h1
    linarith
  simp only [harmonicMeanExp_def]
  exact (((hd_tendsto.sub_const c).inv₀ (sub_pos.mpr hcd₀).ne').mul hint_tendsto).inv₀ h_ne

private lemma tendsto_harmonicMeanExp_left {a b c₀ d : ℝ} (hac₀ : a < c₀) (hc₀d : c₀ < d)
    (hdb : d ≤ b) {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    Tendsto (fun n : ℕ ↦ harmonicMeanExp p (c₀ - (c₀ - a) / ((n : ℝ) + 2)) d)
      atTop (𝓝 (harmonicMeanExp p c₀ d)) := by
  let c : ℕ → ℝ := fun n ↦ c₀ - (c₀ - a) / ((n : ℝ) + 2)
  have hc_gt : ∀ n : ℕ, a < c n := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (c₀ - a) / ((n : ℝ) + 2) < c₀ - a := div_lt_self (sub_pos.mpr hac₀) hn2
    dsimp only [c]; linarith
  have hc_lt : ∀ n : ℕ, c n < c₀ := fun n ↦
    sub_lt_self c₀ (div_pos (sub_pos.mpr hac₀) (by positivity))
  have hc_tendsto : Tendsto c atTop (𝓝 c₀) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c₀)).sub
      ((tendsto_const_nhds (x := c₀ - a)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hnorm : ∀ n : ℕ,
      ‖(∫ t in (c n)..d, (p t)⁻¹) - (∫ t in c₀..d, (p t)⁻¹)‖ ≤ c₀ - c n := fun n ↦ by
    have hint_cn :=
      intervalIntegrable_inv_of_ae_one_le (hc_gt n).le (hc_lt n).le (hc₀d.le.trans hdb) hp hp1
    have hint_c₀ := intervalIntegrable_inv_of_ae_one_le hac₀.le hc₀d.le hdb hp hp1
    have hsub : (∫ t in (c n)..d, (p t)⁻¹) - (∫ t in c₀..d, (p t)⁻¹) =
        ∫ t in (c n)..c₀, (p t)⁻¹ :=
      sub_eq_of_eq_add (intervalIntegral.integral_add_adjacent_intervals hint_cn hint_c₀).symm
    obtain ⟨h_nn, h_le⟩ :=
      integral_inv_nonneg_and_le (hc_gt n).le (hc_lt n).le (hc₀d.le.trans hdb) hp hp1
    rw [hsub, Real.norm_of_nonneg h_nn]
    exact h_le
  have hint_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ t in (c n)..d, (p t)⁻¹) atTop (𝓝 (∫ t in c₀..d, (p t)⁻¹)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm
        (by simpa only [sub_self] using (tendsto_const_nhds (x := c₀)).sub hc_tendsto))
  have h_ne : (d - c₀)⁻¹ * ∫ t in c₀..d, (p t)⁻¹ ≠ 0 := fun h0 ↦ by
    have h1 := one_le_harmonicMeanExp hac₀.le hc₀d hdb hp hp1
    rw [harmonicMeanExp_def, h0, inv_zero] at h1
    linarith
  simp only [harmonicMeanExp_def]
  exact (((tendsto_const_nhds.sub hc_tendsto).inv₀
    (sub_pos.mpr hc₀d).ne').mul hint_tendsto).inv₀ h_ne

private lemma eVarWBV_monotoneOn_le {a b : ℝ} (hab : a < b) {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc a b)) (hf_le1 : f b - f a ≤ 1) :
    eVarWBV p f a b ≤ ENNReal.ofReal (f b - f a) := by
  rw [eVarWBV_le_iff]
  intro P
  have hterm : ∀ k : Fin P.n,
      ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal (f (P.right k) - f (P.left k)) := fun k ↦ by
    have hnn : 0 ≤ f (P.right k) - f (P.left k) :=
      sub_nonneg.mpr (hf_mono (P.mem_Icc_left k) (P.mem_Icc_right k) (P.left_le_right k))
    have hle1 : f (P.right k) - f (P.left k) ≤ 1 :=
      (sub_le_sub
        (hf_mono (P.mem_Icc_right k) (right_mem_Icc.mpr hab.le) (P.mem_Icc_right k).2)
        (hf_mono (left_mem_Icc.mpr hab.le) (P.mem_Icc_left k) (P.mem_Icc_left k).1)).trans hf_le1
    have hq1 : 1 ≤ harmonicMeanExp p (P.left k) (P.right k) :=
      one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
        (P.mem_Icc_right k).2 hp hp1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_nonneg hnn]
    exact (Real.rpow_le_rpow_of_exponent_ge' hnn hle1 zero_le_one hq1).trans_eq (Real.rpow_one _)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    sub_nonneg.mpr (hf_mono (P.mem_Icc_left k) (P.mem_Icc_right k) (P.left_le_right k))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_fin_eq_sum_range]
  let g : ℕ → ℝ := fun i ↦ if hi : i < P.n + 1 then f (P.pts ⟨i, hi⟩) else 0
  have hsum_eq :
      (∑ i ∈ Finset.range P.n,
        if hi : i < P.n then f (P.right ⟨i, hi⟩) - f (P.left ⟨i, hi⟩) else 0) =
      ∑ i ∈ Finset.range P.n, (g (i + 1) - g i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < P.n := Finset.mem_range.mp hi
    simp only [dite_eq_left hi_lt, g, dite_eq_left (Nat.lt_succ_of_lt hi_lt),
      dite_eq_left (Nat.succ_lt_succ hi_lt)]
    rfl
  rw [hsum_eq, Finset.sum_range_sub g P.n]
  simp only [g, dite_eq_left (Nat.lt_succ_self P.n), dite_eq_left (Nat.succ_pos P.n), P.right_eq]
  change f b - f (P.pts 0) ≤ f b - f a
  rw [P.left_eq]

private lemma hasFiniteVarWBV_step {a b δ : ℝ} (hab : a < b) (hδ1 : δ < 1) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Icc a b)) (hfa : f a = 0) (hfb : f b = δ) :
    HasFiniteVarWBV p f a b := by
  rw [hasFiniteVarWBV_iff]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eVarWBV_monotoneOn_le hab hp hp1 hf_mono (by rw [hfb, hfa, sub_zero]; exact hδ1.le))

private lemma rpow_le_varWBV_step {a b c d δ : ℝ} {p f : ℝ → ℝ}
    (hfin : HasFiniteVarWBV p f a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hfc : f c = 0) (hfd : f d = δ) (hδ0 : 0 < δ) :
    δ ^ harmonicMeanExp p c d ≤ varWBV p f a b := by
  have hrpow := rpow_dist_le_eVarWBV p f hac hcd hdb
  rw [hfd, hfc, sub_zero, abs_of_pos hδ0] at hrpow
  rw [varWBV_def]
  exact (ENNReal.toReal_mono hfin hrpow).trans_eq'
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hδ0.le _))

private lemma varWBV_step_right_props {a x b δ c d' : ℝ} (hax : a < x) (hxb : x < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hac : a ≤ c) (hcx : c < x) (hxd' : x < d') (hd'b : d' ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ x then 0 else δ
    f a = 0 ∧ HasFiniteVarWBV p f a b ∧ varWBV p f a x = 0 ∧
      varWBV p f x b ≤ δ ^ pBarInf p x x b ∧ δ ^ harmonicMeanExp p c d' ≤ varWBV p f a b := by
  intro f
  have hf_mono : MonotoneOn f (Icc a b) := fun u _ v _ huv ↦ by
    dsimp only [f]; split_ifs with hu hv hv <;> [exact le_rfl; exact hδ0.le; linarith; exact le_rfl]
  have hfa : f a = 0 := ite_eq_left hax.le
  have hfin : HasFiniteVarWBV p f a b := hasFiniteVarWBV_step (hax.trans hxb) hδ1 hp hp1 hf_mono
    hfa (ite_eq_right (not_le.mpr hxb))
  have hax_eq : eVarWBV p f a x = 0 := by
    rw [eVarWBV_def, ENNReal.iSup_eq_zero]
    intro P
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
      ((P.mem_Icc_right k).2.trans hxb.le) hp hp1
    dsimp only [f]
    rw [ite_eq_left (P.mem_Icc_right k).2, ite_eq_left (P.mem_Icc_left k).2, sub_self, abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero]
  have hxb_le : eVarWBV p f x b ≤ ENNReal.ofReal (δ ^ pBarInf p x x b) := by
    rw [eVarWBV_le_iff]
    intro P
    let k₀ : Fin P.n := ⟨0, P.hn⟩
    have hother : ∀ k : Fin P.n, k ≠ k₀ →
        ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
          harmonicMeanExp p (P.left k) (P.right k)) = 0 := fun k hk ↦ by
      have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk (Fin.ext h)
      have hxL : x < P.left k := P.left_eq.symm.trans_lt (P.strictMono (Fin.mk_lt_mk.mpr hk0))
      have hq := one_le_harmonicMeanExp (hax.le.trans (P.mem_Icc_left k).1) (P.left_lt_right k)
        (P.mem_Icc_right k).2 hp hp1
      dsimp only [f]
      rw [ite_eq_right (not_le.mpr (hxL.trans (P.left_lt_right k))), ite_eq_right (not_le.mpr hxL),
        sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero]
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ hother k hk) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    have hk₀x : P.left k₀ ≤ x :=
      (congrArg P.pts (Fin.ext rfl : k₀.castSucc = 0)).trans_le P.left_eq.le
    have hlt : x < P.right k₀ :=
      P.left_eq.symm.trans_lt (P.strictMono (Fin.mk_lt_mk.mpr (Nat.succ_pos 0)))
    dsimp only [f]
    rw [ite_eq_right (not_le.mpr hlt), ite_eq_left hk₀x, sub_zero, abs_of_pos hδ0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le
      (pBarInf_le_of_mem hax.le le_rfl (P.mem_Icc_left k₀).1 hk₀x
        ((P.mem_Icc_left k₀).1.trans (P.left_le_right k₀)) (P.mem_Icc_right k₀).2
        (P.left_lt_right k₀) hp hp1))
  refine ⟨hfa, hfin, by rw [varWBV_def, hax_eq, ENNReal.toReal_zero], ?_,
    rpow_le_varWBV_step hfin hac (hcx.trans hxd') hd'b (ite_eq_left hcx.le)
      (ite_eq_right (not_le.mpr hxd')) hδ0⟩
  rw [varWBV_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hxb_le).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hδ0.le _))

private lemma varWBV_step_left_props {a x b δ c' d : ℝ} (hax : a < x) (hxb : x < b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hac' : a ≤ c') (hc'x : c' < x) (hxd : x < d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t) :
    let f : ℝ → ℝ := fun t ↦ if t < x then 0 else δ
    f a = 0 ∧ HasFiniteVarWBV p f a b ∧ varWBV p f x b = 0 ∧
      varWBV p f a x ≤ δ ^ pBarInf p x a x ∧ δ ^ harmonicMeanExp p c' d ≤ varWBV p f a b := by
  intro f
  have hf_mono : MonotoneOn f (Icc a b) := fun u _ v _ huv ↦ by
    dsimp only [f]; split_ifs with hu hv hv <;> [exact le_rfl; exact hδ0.le; linarith; exact le_rfl]
  have hfa : f a = 0 := ite_eq_left hax
  have hfin : HasFiniteVarWBV p f a b := hasFiniteVarWBV_step (hax.trans hxb) hδ1 hp hp1 hf_mono
    hfa (ite_eq_right (not_lt.mpr hxb.le))
  have hxb_eq : eVarWBV p f x b = 0 := by
    rw [eVarWBV_def, ENNReal.iSup_eq_zero]
    intro P
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hq := one_le_harmonicMeanExp (hax.le.trans (P.mem_Icc_left k).1) (P.left_lt_right k)
      (P.mem_Icc_right k).2 hp hp1
    dsimp only [f]
    rw [ite_eq_right (not_lt.mpr (P.mem_Icc_right k).1),
      ite_eq_right (not_lt.mpr (P.mem_Icc_left k).1), sub_self, abs_zero,
      Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero]
  have hax_le : eVarWBV p f a x ≤ ENNReal.ofReal (δ ^ pBarInf p x a x) := by
    rw [eVarWBV_le_iff]
    intro P
    let k₁ : Fin P.n := ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩
    have hother : ∀ k : Fin P.n, k ≠ k₁ →
        ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
          harmonicMeanExp p (P.left k) (P.right k)) = 0 := fun k hk ↦ by
      have hk_lt : k.val < P.n - 1 :=
        Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt k.isLt) (fun h ↦ hk (Fin.ext h))
      have hRx : P.right k < x :=
        (P.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_of_lt_sub hk_lt))).trans_eq P.right_eq
      have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
        ((P.mem_Icc_right k).2.trans hxb.le) hp hp1
      dsimp only [f]
      rw [ite_eq_left hRx, ite_eq_left ((P.left_lt_right k).trans hRx), sub_self, abs_zero,
        Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero]
    rw [Finset.sum_eq_single k₁ (fun k _ hk ↦ hother k hk)
      (fun h ↦ absurd (Finset.mem_univ k₁) h)]
    have hlast : (k₁.succ : Fin (P.n + 1)) = ⟨P.n, Nat.lt_succ_self P.n⟩ :=
      Fin.ext (Nat.sub_add_cancel P.hn)
    have hk₁x : x ≤ P.right k₁ := P.right_eq.symm.trans_le (congrArg P.pts hlast.symm).le
    have hlt : P.left k₁ < x :=
      (P.strictMono k₁.castSucc_lt_succ).trans_eq ((congrArg P.pts hlast).trans P.right_eq)
    dsimp only [f]
    rw [ite_eq_right (not_lt.mpr hk₁x), ite_eq_left hlt, sub_zero, abs_of_pos hδ0]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le
      (pBarInf_le_of_mem le_rfl hxb.le (P.mem_Icc_left k₁).1 (P.mem_Icc_left k₁).2
        hk₁x (P.mem_Icc_right k₁).2 (P.left_lt_right k₁) hp hp1))
  refine ⟨hfa, hfin, by rw [varWBV_def, hxb_eq, ENNReal.toReal_zero], ?_,
    rpow_le_varWBV_step hfin hac' (hc'x.trans hxd) hdb (ite_eq_left hc'x)
      (ite_eq_right (not_lt.mpr hxd.le)) hδ0⟩
  rw [varWBV_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hax_le).trans_eq
    (ENNReal.toReal_ofReal (Real.rpow_nonneg hδ0.le _))

private lemma exists_delta_mul_rpow_lt_rpow {C q_lo q_hi : ℝ} (hC : 1 ≤ C) (hq : q_lo < q_hi) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C * δ ^ q_hi < δ ^ q_lo := by
  have h2C_pos : 0 < (2 * C)⁻¹ := by positivity
  let δ : ℝ := (2 * C)⁻¹ ^ (1 / (q_hi - q_lo))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos h2C_pos _
  refine ⟨δ, hδ_pos, Real.rpow_lt_one h2C_pos.le (inv_lt_one_of_one_lt₀ (by linarith))
    (by positivity), ?_⟩
  have hδ_pow : δ ^ (q_hi - q_lo) = (2 * C)⁻¹ := by
    dsimp only [δ]
    rw [← Real.rpow_mul h2C_pos.le, one_div_mul_cancel (sub_pos.mpr hq).ne', Real.rpow_one]
  rw [(add_sub_cancel q_lo q_hi).symm, Real.rpow_add hδ_pos, hδ_pow,
    show C * (δ ^ q_lo * (2 * C)⁻¹) = (1 / 2 : ℝ) * δ ^ q_lo by
      have : C ≠ 0 := (zero_lt_one.trans_le hC).ne'; field_simp]
  exact mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hδ_pos _) (by norm_num)

/-- Failure of reverse superadditivity across an interior point `x ∈ (a, b)`: whenever the infimal
harmonic-mean exponent `pBarInf p x a b` over subintervals containing `x` is strictly smaller than
`max (pBarInf p x a x) (pBarInf p x x b)`, the ratio
`varWBV p f a b / (varWBV p f a x + varWBV p f x b)` can be made arbitrarily large. -/
theorem exists_varWBV_gt_mul_add_of_pBarInf_lt {a x b : ℝ} (hax : a < x) (hxb : x < b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ t ∂(volume.restrict (Icc a b)), 1 ≤ p t)
    (hlt : pBarInf p x a b < max (pBarInf p x a x) (pBarInf p x x b))
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ f : ℝ → ℝ, f a = 0 ∧ HasFiniteVarWBV p f a b ∧
      C * (varWBV p f a x + varWBV p f x b) < varWBV p f a b := by
  have hab : a < b := hax.trans hxb
  rcases lt_max_iff.mp hlt with hlt_left | hlt_right
  · obtain ⟨r, ⟨c, d, hac, hcx, hxd, hdb, hcd, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (pBarInf_nonempty hax.le hxb.le hab p) hlt_left
    have hxd_lt : x < d := by
      by_contra hnot
      have hdx : d = x := le_antisymm (not_lt.mp hnot) hxd
      subst hdx
      exact (pBarInf_le_of_mem le_rfl hxb.le hac hcx le_rfl le_rfl hcd hp hp1).not_gt hr
    have hex_c' : ∃ c' : ℝ, a ≤ c' ∧ c' < x ∧ harmonicMeanExp p c' d < pBarInf p x a x := by
      rcases hcx.eq_or_lt with hcx_eq | hcx_lt
      · rw [hcx_eq] at hcd hr
        obtain ⟨n, hn⟩ :=
          ((tendsto_harmonicMeanExp_left hax hxd_lt hdb hp hp1).eventually_lt_const hr).exists
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hac' : a < x - (x - a) / ((n : ℝ) + 2) := by
          have := div_lt_self (sub_pos.mpr hax) hn2; linarith
        exact ⟨_, hac'.le, sub_lt_self x (div_pos (sub_pos.mpr hax) (by positivity)), hn⟩
      · exact ⟨c, hac, hcx_lt, hr⟩
    obtain ⟨c', hac', hc'x, hq'⟩ := hex_c'
    obtain ⟨δ, hδ0, hδ1, hδ_ineq⟩ := exists_delta_mul_rpow_lt_rpow hC hq'
    obtain ⟨hfa, hfin, hxb_var, hax_var, hlow⟩ :=
      varWBV_step_left_props hax hxb hδ0 hδ1 hac' hc'x hxd_lt hdb hp hp1
    refine ⟨fun t ↦ if t < x then 0 else δ, hfa, hfin, ?_⟩
    rw [hxb_var, add_zero]
    exact ((mul_le_mul_of_nonneg_left hax_var (zero_le_one.trans hC)).trans_lt hδ_ineq).trans_le
      hlow
  · obtain ⟨r, ⟨c, d, hac, hcx, hxd, hdb, hcd, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt (pBarInf_nonempty hax.le hxb.le hab p) hlt_right
    have hcx_lt : c < x := by
      by_contra hnot
      have hcx_eq : c = x := le_antisymm hcx (not_lt.mp hnot)
      subst hcx_eq
      exact (pBarInf_le_of_mem hax.le le_rfl le_rfl le_rfl hxd hdb hcd hp hp1).not_gt hr
    have hex_d' : ∃ d' : ℝ, x < d' ∧ d' ≤ b ∧ harmonicMeanExp p c d' < pBarInf p x x b := by
      rcases hxd.eq_or_lt with hxd_eq | hxd_lt
      · rw [← hxd_eq] at hcd hr
        obtain ⟨n, hn⟩ :=
          ((tendsto_harmonicMeanExp_right hac hcd hxb hp hp1).eventually_lt_const hr).exists
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hd'b : x + (b - x) / ((n : ℝ) + 2) < b := by
          have := div_lt_self (sub_pos.mpr hxb) hn2; linarith
        exact ⟨_, lt_add_of_pos_right x (div_pos (sub_pos.mpr hxb) (by positivity)), hd'b.le, hn⟩
      · exact ⟨d, hxd_lt, hdb, hr⟩
    obtain ⟨d', hxd', hd'b, hq'⟩ := hex_d'
    obtain ⟨δ, hδ0, hδ1, hδ_ineq⟩ := exists_delta_mul_rpow_lt_rpow hC hq'
    obtain ⟨hfa, hfin, hax_var, hxb_var, hlow⟩ :=
      varWBV_step_right_props hax hxb hδ0 hδ1 hac hcx_lt hxd' hd'b hp hp1
    refine ⟨fun t ↦ if t ≤ x then 0 else δ, hfa, hfin, ?_⟩
    rw [hax_var, zero_add]
    exact ((mul_le_mul_of_nonneg_left hxb_var (zero_le_one.trans hC)).trans_lt hδ_ineq).trans_le
      hlow

/-! ### Helly's selection principle in `WBV_{p(·)}[a, b]` -/

private lemma exists_subseq_tendsto_on_countable {D : Set ℝ} (hD : D.Countable)
    {g : ℕ → ℝ → ℝ} {B : ℝ} (hB : ∀ n, ∀ x ∈ D, |g n x| ≤ B) :
    ∃ (ψ : ℕ → ℕ) (l : ℝ → ℝ), StrictMono ψ ∧
      ∀ x ∈ D, Tendsto (fun k ↦ g (ψ k) x) atTop (𝓝 (l x)) := by
  classical
  have : Countable D := hD.to_subtype
  obtain ⟨l₀, -, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_univ_pi fun _ : D ↦ isCompact_Icc (a := -B) (b := B)).isSeqCompact
      (fun n d _ ↦ abs_le.mp (hB n d.val d.property))
  refine ⟨ψ, fun x ↦ if hx : x ∈ D then l₀ ⟨x, hx⟩ else 0, hψ_mono, fun x hx ↦ ?_⟩
  dsimp only; rw [dite_eq_left hx]
  exact (tendsto_pi_nhds.mp hψ_tendsto) ⟨x, hx⟩

private lemma monotoneOn_Icc_hasFinitePVariationOn_one {a b B : ℝ} {F : ℝ → ℝ}
    (hmono : MonotoneOn F (Icc a b)) (hB : ∀ t ∈ Icc a b, |F t| ≤ B) :
    HasFinitePVariationOn 1 F (Icc a b) := by
  refine hasFinitePVariationOn_of_sum_dist_rpow_le zero_lt_one (C := 2 * max B 0) ?_
  intro n u hu hus
  have hterm : ∀ i ∈ Finset.range n,
      dist (F (u (i + 1))) (F (u i)) ^ (1 : ℝ) = F (u (i + 1)) - F (u i) := fun i hi ↦ by
    have hi_lt : i < n := Finset.mem_range.mp hi
    rw [Real.rpow_one, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (hmono (hus i hi_lt.le) (hus (i + 1) hi_lt) (hu hi_lt.le hi_lt (Nat.le_succ i))))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun i ↦ F (u i)) n]
  have hFn : F (u n) ≤ max B 0 := (abs_le.mp (hB (u n) (hus n le_rfl))).2.trans (le_max_left B 0)
  have hF0 : -(max B 0) ≤ F (u 0) :=
    (neg_le_neg (le_max_left B 0)).trans (abs_le.mp (hB (u 0) (hus 0 (Nat.zero_le n)))).1
  linarith

private lemma cauchySeq_at_continuousWithinAt_varWBV {a b M V : ℝ} (hM1 : 1 ≤ M)
    {p : ℝ → ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M)
    {f₁ : ℕ → ℝ → ℝ} (hf₁_var : ∀ k, eVarWBV p (f₁ k) a b ≤ ENNReal.ofReal V)
    {F_lim : ℝ → ℝ}
    (hF_conv : ∀ t ∈ Icc a b, Tendsto (fun k ↦ varWBV p (f₁ k) a t) atTop (𝓝 (F_lim t)))
    {E : Set ℝ} (haE : a ∈ E) (hbE : b ∈ E)
    (hE_dense : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ q ∈ E, x < q ∧ q < y)
    {g₀ : ℝ → ℝ} (hg₀_conv : ∀ q ∈ E, Tendsto (fun k ↦ f₁ k q) atTop (𝓝 (g₀ q)))
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Icc a b) (ht₀_cont : ContinuousWithinAt F_lim (Icc a b) t₀) :
    CauchySeq (fun k ↦ f₁ k t₀) := by
  by_cases ht₀E : t₀ ∈ E
  · exact (hg₀_conv t₀ ht₀E).cauchySeq
  have hat₀ : a < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun h ↦ ht₀E (h ▸ haE))
  have ht₀b : t₀ < b := lt_of_le_of_ne ht₀_mem.2 (fun h ↦ ht₀E (h ▸ hbE))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let δ₀ : ℝ := min 1 ((ε / 3) ^ M)
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) M)
  obtain ⟨δ₁, hδ₁, hcont_ball⟩ :=
    Metric.continuousWithinAt_iff.mp ht₀_cont (δ₀ / 3) (by positivity)
  obtain ⟨q, hqE, ht₀q, hq_min⟩ := hE_dense t₀ (min b (t₀ + δ₁)) ht₀_mem.1
    (lt_min ht₀b (lt_add_of_pos_right t₀ hδ₁)) (min_le_left _ _)
  have hqb : q < b := hq_min.trans_le (min_le_left _ _)
  have hq_icc : q ∈ Icc a b := ⟨hat₀.le.trans ht₀q.le, hqb.le⟩
  have hq_dist : dist q t₀ < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀q)]
    linarith [hq_min.trans_le (min_le_right _ _)]
  have hF_diff : dist (F_lim q) (F_lim t₀) < δ₀ / 3 := hcont_ball hq_icc hq_dist
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hF_conv q hq_icc) (δ₀ / 3) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hF_conv t₀ ht₀_mem) (δ₀ / 3) (by positivity)
  obtain ⟨K₃, hK₃⟩ := Metric.cauchySeq_iff.mp (hg₀_conv q hqE).cauchySeq (ε / 3) (by positivity)
  let K : ℕ := max K₁ (max K₂ K₃)
  have hstep_dist : ∀ k, K ≤ k → dist (f₁ k t₀) (f₁ k q) < ε / 3 := fun k hk ↦ by
    have h_add : eVarWBV p (f₁ k) a t₀ + eVarWBV p (f₁ k) t₀ q ≤ eVarWBV p (f₁ k) a q :=
      eVarWBV_add_le p (f₁ k) hat₀ ht₀q
    have h_fin_q : eVarWBV p (f₁ k) a q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVarWBV_mono p (f₁ k) le_rfl hqb.le).trans (hf₁_var k))
    have h_fin_t₀ : eVarWBV p (f₁ k) a t₀ ≠ ⊤ :=
      ne_top_of_le_ne_top h_fin_q (eVarWBV_mono_left p (f₁ k) hat₀.le ht₀q.le)
    have h_fin_t₀q : eVarWBV p (f₁ k) t₀ q ≠ ⊤ :=
      ne_top_of_le_ne_top h_fin_q (eVarWBV_mono_right p (f₁ k) hat₀.le ht₀q.le)
    have hvar_sub : varWBV p (f₁ k) t₀ q ≤ varWBV p (f₁ k) a q - varWBV p (f₁ k) a t₀ := by
      have htoReal := ENNReal.toReal_mono h_fin_q h_add
      rw [ENNReal.toReal_add h_fin_t₀ h_fin_t₀q] at htoReal
      rw [varWBV_def, varWBV_def, varWBV_def]
      linarith
    have hk1 : K₁ ≤ k := hk.trans' (le_max_left _ _)
    have hk2 : K₂ ≤ k := hk.trans' ((le_max_left K₂ K₃).trans (le_max_right _ _))
    have h1 : varWBV p (f₁ k) a q - F_lim q < δ₀ / 3 :=
      (abs_lt.mp (by simpa only [Real.dist_eq] using hK₁ k hk1)).2
    have h2 : F_lim q - F_lim t₀ < δ₀ / 3 :=
      (abs_lt.mp (by simpa only [Real.dist_eq] using hF_diff)).2
    have h3 : -(δ₀ / 3) < varWBV p (f₁ k) a t₀ - F_lim t₀ :=
      (abs_lt.mp (by simpa only [Real.dist_eq] using hK₂ k hk2)).1
    have hvar_lt : varWBV p (f₁ k) t₀ q < δ₀ := by linarith
    set r : ℝ := harmonicMeanExp p t₀ q
    have hr1 : 1 ≤ r := one_le_harmonicMeanExp hat₀.le ht₀q hqb.le hp hp1
    have hrM : r ≤ M := harmonicMeanExp_le_of_ae_le_const hat₀.le ht₀q hqb.le hp hp1 hpM
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrpow_le : |f₁ k q - f₁ k t₀| ^ r ≤ varWBV p (f₁ k) t₀ q := by
      have hle := rpow_dist_le_eVarWBV p (f₁ k) le_rfl ht₀q le_rfl
      rw [varWBV_def]
      exact (ENNReal.toReal_mono h_fin_t₀q hle).trans_eq'
        (ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _))
    have hrpow_lt : |f₁ k q - f₁ k t₀| ^ r < δ₀ := hrpow_le.trans_lt hvar_lt
    have had_le1 : |f₁ k q - f₁ k t₀| ≤ 1 := by
      by_contra hnot
      push Not at hnot
      exact (Real.one_lt_rpow hnot hr_pos).not_ge (hrpow_lt.le.trans (min_le_left _ _))
    have hrpowM_lt : |f₁ k q - f₁ k t₀| ^ M < (ε / 3) ^ M :=
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) had_le1 hr_pos.le hrM).trans_lt
        (hrpow_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_sub_comm]
    by_contra hnot
    push Not at hnot
    exact hrpowM_lt.not_ge (Real.rpow_le_rpow (by positivity) hnot hM_pos.le)
  refine ⟨K, fun j hj k hk ↦ ?_⟩
  have h1 := hstep_dist j hj
  have hk3j : K₃ ≤ j := hj.trans' ((le_max_right K₂ K₃).trans (le_max_right _ _))
  have hk3k : K₃ ≤ k := hk.trans' ((le_max_right K₂ K₃).trans (le_max_right _ _))
  have h2 := hK₃ j hk3j k hk3k
  have h3 : dist (f₁ k q) (f₁ k t₀) < ε / 3 := by rw [dist_comm]; exact hstep_dist k hk
  calc dist (f₁ j t₀) (f₁ k t₀)
      ≤ dist (f₁ j t₀) (f₁ j q) + dist (f₁ j q) (f₁ k q) + dist (f₁ k q) (f₁ k t₀) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

/-- **Helly's selection theorem in `WBV_{p(·)}[a, b]`**: if `S` is an infinite set of functions on
`[a, b]` that is uniformly bounded on `[a, b]` and has uniformly bounded `eVarWBV p f a b`
(`≤ ENNReal.ofReal V`), where `1 ≤ p ≤ M` a.e. on `[a, b]`, then there exist an injective sequence
`u : ℕ → ℝ → ℝ` in `S` and a function `g : ℝ → ℝ` with `eVarWBV p g a b ≤ ENNReal.ofReal V`
(and `g a = 0` whenever every `f ∈ S` satisfies `f a = 0`) such that `u n t → g t` pointwise for
all `t ∈ [a, b]`. -/
theorem helly_selection_varWBV {a b M : ℝ} (hab : a < b)
    {p : ℝ → ℝ} (hp : Measurable p)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x ∧ p x ≤ M)
    {S : Set (ℝ → ℝ)} (hS_inf : S.Infinite)
    (hB : ∃ B : ℝ, ∀ f ∈ S, ∀ t ∈ Icc a b, |f t| ≤ B)
    {V : ℝ} (hV : ∀ f ∈ S, eVarWBV p f a b ≤ ENNReal.ofReal V) :
    ∃ (u : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, u n ∈ S) ∧ Function.Injective u ∧
      eVarWBV p g a b ≤ ENNReal.ofReal V ∧
      ((∀ f ∈ S, f a = 0) → g a = 0) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n ↦ u n t) atTop (𝓝 (g t)) := by
  classical
  have : Infinite S := hS_inf.to_subtype
  let f₀ : ℕ → ℝ → ℝ := fun n ↦ (Infinite.natEmbedding S n).val
  have hf₀_mem : ∀ n, f₀ n ∈ S := fun n ↦ (Infinite.natEmbedding S n).property
  have hf₀_inj : Function.Injective f₀ :=
    Subtype.val_injective.comp (Infinite.natEmbedding S).injective
  have hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x := hpM.mono fun _ h ↦ h.1
  have hpM_le : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M := hpM.mono fun _ h ↦ h.2
  have hM1 : 1 ≤ M := one_le_of_ae_one_le_and_le hab hpM
  let F : ℕ → ℝ → ℝ := fun n t ↦ varWBV p (f₀ n) a t
  have hF_mono : ∀ n, MonotoneOn (F n) (Icc a b) := fun n x hx y hy hxy ↦ by
    have h_fin : eVarWBV p (f₀ n) a y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVarWBV_mono p (f₀ n) le_rfl hy.2).trans (hV (f₀ n) (hf₀_mem n)))
    exact ENNReal.toReal_mono h_fin (eVarWBV_mono_left p (f₀ n) hx.1 hxy)
  have hF_bdd : ∀ n, ∀ t ∈ Icc a b, |F n t| ≤ max V 0 := fun n t ht ↦ by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eVarWBV_mono p (f₀ n) le_rfl ht.2).trans (hV (f₀ n) (hf₀_mem n)))
    refine abs_le.mpr ⟨(neg_nonpos.mpr (le_max_right V 0)).trans ENNReal.toReal_nonneg, ?_⟩
    rcases le_total 0 V with hV0 | hV0
    · rw [ENNReal.toReal_ofReal hV0] at h1; exact h1.trans (le_max_left V 0)
    · rw [ENNReal.ofReal_of_nonpos hV0, ENNReal.toReal_zero] at h1
      exact h1.trans (le_max_right V 0)
  obtain ⟨φ₁, F_lim, hφ₁, hF_lim_mono, hF_lim_bdd, hF_conv⟩ :=
    MonotoneOn.exists_subseq_tendsto_Icc hF_mono hF_bdd
  obtain ⟨B, hB⟩ := hB
  let E : Set ℝ := ((Rat.cast : ℚ → ℝ) '' univ ∩ Icc a b) ∪ {a, b}
  have hE_count : E.Countable :=
    ((countable_univ.image _).mono inter_subset_left).union ((countable_singleton b).insert a)
  have hE_sub : E ⊆ Icc a b := fun t ht ↦ by
    rcases ht with ⟨_, ht⟩ | rfl | rfl <;> [exact ht; exact left_mem_Icc.mpr hab.le;
      exact right_mem_Icc.mpr hab.le]
  obtain ⟨φ₂, g₀, hφ₂, hg₀_conv⟩ := exists_subseq_tendsto_on_countable hE_count
    (g := fun k ↦ f₀ (φ₁ k)) (fun k t ht ↦ hB (f₀ (φ₁ k)) (hf₀_mem _) t (hE_sub ht))
  let f₁ : ℕ → ℝ → ℝ := fun k ↦ f₀ (φ₁ (φ₂ k))
  have hF₁_conv : ∀ t ∈ Icc a b, Tendsto (fun k ↦ varWBV p (f₁ k) a t) atTop (𝓝 (F_lim t)) :=
    fun t ht ↦ (hF_conv t ht).comp hφ₂.tendsto_atTop
  let D_disc : Set ℝ := {t : ℝ | t ∈ Icc a b ∧ ¬ ContinuousWithinAt F_lim (Icc a b) t}
  have hD_count : D_disc.Countable :=
    (monotoneOn_Icc_hasFinitePVariationOn_one hF_lim_mono
      hF_lim_bdd).countable_not_continuousWithinAt zero_lt_one
  obtain ⟨φ₃, g₁, hφ₃, hg₁_conv⟩ := exists_subseq_tendsto_on_countable hD_count
    (g := f₁) (fun k t ht ↦ hB (f₁ k) (hf₀_mem _) t ht.1)
  let u : ℕ → ℝ → ℝ := fun k ↦ f₁ (φ₃ k)
  have hE_dense : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ q ∈ E, x < q ∧ q < y := fun x y hax hxy hyb ↦
    let ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    ⟨(q : ℝ), Or.inl ⟨⟨q, mem_univ q, rfl⟩, hax.trans hxq.le, hqy.le.trans hyb⟩, hxq, hqy⟩
  have hex_lim : ∀ t ∈ Icc a b, ∃ L : ℝ, Tendsto (fun k ↦ u k t) atTop (𝓝 L) := fun t ht ↦ by
    by_cases ht_cont : ContinuousWithinAt F_lim (Icc a b) t
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_at_continuousWithinAt_varWBV hM1 hp hp1 hpM_le
          (fun k ↦ hV (f₁ k) (hf₀_mem _)) hF₁_conv (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
          hE_dense hg₀_conv ht ht_cont)
      exact ⟨L, hL.comp hφ₃.tendsto_atTop⟩
    · exact ⟨g₁ t, hg₁_conv t ⟨ht, ht_cont⟩⟩
  let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc a b then Classical.choose (hex_lim t ht) else 0
  have hg_conv : ∀ t ∈ Icc a b, Tendsto (fun k ↦ u k t) atTop (𝓝 (g t)) := fun t ht ↦ by
    dsimp only [g]; rw [dite_eq_left ht]; exact Classical.choose_spec (hex_lim t ht)
  refine ⟨u, g, fun _ ↦ hf₀_mem _, hf₀_inj.comp (hφ₁.injective.comp
    (hφ₂.injective.comp hφ₃.injective)),
    eVarWBV_le_of_tendsto hp hp1 hg_conv (Eventually.of_forall fun _ ↦ hV _ (hf₀_mem _)),
    fun h0 ↦ tendsto_nhds_unique (hg_conv a (left_mem_Icc.mpr hab.le)) ?_, hg_conv⟩
  simp only [h0 (u _) (hf₀_mem _), tendsto_const_nhds]

end

end VariableWiener
