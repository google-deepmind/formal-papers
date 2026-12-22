module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Topology.EMetricSpace.LocalLipschitzConstant

/-!
# Big and Local Lipschitz Derivatives on Extended Pseudometric Spaces

This module extends `TauCeti.Topology.EMetricSpace.LocalLipschitzConstant` with ball-supremum
and finiteness characterizations of the big Lipschitz derivative `TauCeti.localLipschitzConstant`
($\mathrm{Lip}\, f(x)$), the $G_\delta$ theorem for its infinite locus on continuous maps, and
the theory of the local Lipschitz derivative `TauCeti.localLipschitzDeriv`
($\mathbb{L}\mathrm{ip}\, f(x)$) on extended pseudometric spaces.

## Main declarations

- `TauCeti.localLipschitzConstant_eq_limsup_eball`,
  `TauCeti.localLipschitzConstant_eq_limsup_ball`: ball-supremum $\limsup_{r \to 0^+}$ formulas
  for `TauCeti.localLipschitzConstant`.
- `Continuous.isGδ_setOf_localLipschitzConstant_eq_top`: for a continuous map between extended
  pseudometric spaces, $\{x \mid \mathrm{Lip}\, f(x) = \infty\}$ is a $G_\delta$ set.
- `TauCeti.localLipschitzConstant_congr`,
  `TauCeti.localLipschitzConstant_le_of_eventually_dist_le`,
  `TauCeti.localLipschitzConstant_eq_top_iff`,
  `TauCeti.localLipschitzConstant_lt_top_iff_exists_eventually_dist_le`,
  `TauCeti.localLipschitzConstant_neg`: local congruence, real-distance bounds, finiteness and
  infinity characterizations, and negation invariance for `TauCeti.localLipschitzConstant`.
- `TauCeti.localLipschitzDeriv`, `TauCeti.localLipschitzDeriv_def`,
  `TauCeti.localLipschitzDeriv_eq_limsup_prod`, `TauCeti.localLipschitzDeriv_eq_iInf_ball`:
  the local Lipschitz derivative $\mathbb{L}\mathrm{ip}\, f(x)$, its punctured-product upper limit
  characterization, and its real-ball infimum formula.
- `TauCeti.localLipschitzConstant_le_localLipschitzDeriv`,
  `TauCeti.upperSemicontinuous_localLipschitzDeriv`,
  `TauCeti.isClosed_setOf_localLipschitzDeriv_eq_top`: comparison with the big Lipschitz
  derivative, upper semicontinuity, and closedness of
  $\{x \mid \mathbb{L}\mathrm{ip}\, f(x) = \infty\}$.
- `LipschitzOnWith.localLipschitzDeriv_le`, `LipschitzWith.localLipschitzDeriv_le`,
  `TauCeti.localLipschitzDeriv_const`, `TauCeti.localLipschitzDeriv_congr`,
  `TauCeti.localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith`,
  `TauCeti.locallyLipschitz_iff_forall_localLipschitzDeriv_lt_top`,
  `TauCeti.localLipschitzDeriv_add_le`, `TauCeti.localLipschitzDeriv_neg`,
  `TauCeti.localLipschitzDeriv_const_smul`: Lipschitz bounds, local congruence, equivalence with
  `LocallyLipschitz`, and seminormed-group calculus for `TauCeti.localLipschitzDeriv`.
- `TauCeti.localLipschitzConstant_id_real`, `TauCeti.localLipschitzDeriv_id_real`,
  `TauCeti.localLipschitzConstant_sqrt_abs_zero`, `TauCeti.localLipschitzDeriv_sqrt_abs_zero`,
  `TauCeti.localLipschitzDeriv_sqrt_abs_one_lt_top`: nontrivial real-line witnesses.

## References

* Oleksandr V. Maslyuchenko, Ziemowit M. Wójcicki, *Classification of Lipschitz derivatives in
  terms of semicontinuity and the Baire limit functions*, arXiv:2509.20849 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section LocalLipschitzConstant

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Two functions that agree on a neighbourhood of `x` have the same big Lipschitz derivative at
`x`. -/
theorem localLipschitzConstant_congr {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    localLipschitzConstant f x = localLipschitzConstant g x := by
  have hfx : f x = g x := h.self_of_nhds
  rw [localLipschitzConstant_def, localLipschitzConstant_def]
  refine limsup_congr ?_
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  rw [hy, hfx]

/-- The big Lipschitz derivative `TauCeti.localLipschitzConstant` of `f` at `x` equals the upper
limit as `r → 0⁺` of the supremum of `edist (f u) (f x) / r` over the open extended ball
`Metric.eball x r`. -/
theorem localLipschitzConstant_eq_limsup_eball (f : X → Y) (x : X) :
    localLipschitzConstant f x =
      limsup (fun r : ℝ≥0∞ ↦ ⨆ (u : X) (_ : u ∈ Metric.eball x r), edist (f u) (f x) / r)
        (𝓝[>] 0) := by
  set g : ℝ≥0∞ → ℝ≥0∞ :=
    fun r ↦ ⨆ (u : X) (_ : u ∈ Metric.eball x r), edist (f u) (f x) / r
  by_cases hsep : ∀ y, edist y x = 0 → edist (f y) (f x) = 0
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      by_cases hb0 : b = 0
      · simp [hb0]
      obtain ⟨c, hbc, hcL⟩ := exists_between hb
      have hb_top : b ≠ ⊤ := ne_top_of_lt (hbc.trans hcL)
      refine le_limsup_of_frequently_le ?_
      rw [(nhdsGT_basis_of_exists_gt (⟨1, zero_lt_one⟩ : ∃ r : ℝ≥0∞, 0 < r)).frequently_iff]
      intro ε hε
      let ε' : ℝ≥0∞ := min ε 1
      have hε'0 : 0 < ε' := lt_min hε zero_lt_one
      have hbasis := Metric.nhdsWithin_basis_eball (x := x) (s := ({x} : Set X)ᶜ)
      rw [localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup] at hcL
      have hlt : c < ⨆ y ∈ Metric.eball x ε' ∩ {x}ᶜ, edist (f y) (f x) / edist y x :=
        lt_of_lt_of_le hcL (iInf₂_le ε' hε'0)
      rcases lt_iSup_iff.1 hlt with ⟨y, hy⟩
      rcases lt_iSup_iff.1 hy with ⟨hy_mem, hyc⟩
      have hd0 : edist y x ≠ 0 := by
        intro h0
        simp [h0, hsep y h0] at hyc
      have hd_lt_ε' : edist y x < ε' := Metric.mem_eball.1 hy_mem.1
      have hd_top : edist y x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hd_lt_ε' (min_le_right _ _))
      have hmul_c : c * edist y x ≤ edist (f y) (f x) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hd_top)).1 hyc.le
      have hbd_lt : b * edist y x < c * edist y x := by
        simpa [mul_comm] using ENNReal.mul_lt_mul_right hd0 hd_top hbc
      have hd_lt_div : edist y x < c * edist y x / b := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hb_top), mul_comm]
        exact hbd_lt
      obtain ⟨r, hdr, hr_lt⟩ := exists_between (lt_min hd_lt_ε' hd_lt_div)
      have hr0 : 0 < r := lt_of_le_of_lt (zero_le (a := edist y x)) hdr
      have hr_ε' : r < ε' := lt_of_lt_of_le hr_lt (min_le_left _ _)
      have hr_top : r ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr_ε' (min_le_right _ _))
      refine ⟨r, ⟨hr0, lt_of_lt_of_le hr_ε' (min_le_left _ _)⟩, ?_⟩
      have hbr : b * r ≤ c * edist y x := by
        have h1 : r ≤ c * edist y x / b := (lt_of_lt_of_le hr_lt (min_le_right _ _)).le
        simpa [mul_comm] using (ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hb_top)).1 h1
      have hle_div : b ≤ edist (f y) (f x) / r :=
        (ENNReal.le_div_iff_mul_le (Or.inl hr0.ne') (Or.inl hr_top)).2 (hbr.trans hmul_c)
      exact hle_div.trans (le_iSup₂_of_le y (Metric.mem_eball.2 hdr) le_rfl)
    · have hbasis := Metric.nhdsWithin_basis_eball (x := x) (s := ({x} : Set X)ᶜ)
      rw [localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup]
      refine le_iInf₂ fun ε hε ↦ limsup_le_of_le (h := ?_)
      filter_upwards [Ioo_mem_nhdsGT hε] with r ⟨_, hrε⟩
      refine iSup₂_le fun u hu ↦ ?_
      by_cases hu0 : edist u x = 0
      · simp [hsep u hu0]
      · have hux : u ≠ x := fun h ↦ hu0 (by simp [h])
        have hu_mem : u ∈ Metric.eball x ε ∩ {x}ᶜ :=
          ⟨Metric.mem_eball.2 ((Metric.mem_eball.1 hu).trans hrε), hux⟩
        exact (ENNReal.div_le_div_left (Metric.mem_eball.1 hu).le _).trans
          (le_iSup₂_of_le u hu_mem le_rfl)
  · push Not at hsep
    rcases hsep with ⟨y, hy0, hfy⟩
    have hyx : y ≠ x := fun h ↦ hfy (by simp [h])
    have hL : localLipschitzConstant f x = ⊤ := by
      have hbasis := Metric.nhdsWithin_basis_eball (x := x) (s := ({x} : Set X)ᶜ)
      rw [localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup]
      refine top_le_iff.1 (le_iInf₂ fun ε hε ↦ ?_)
      have hy_mem : y ∈ Metric.eball x ε ∩ {x}ᶜ :=
        ⟨Metric.mem_eball.2 (by simpa [hy0] using hε), hyx⟩
      refine le_trans ?_ (le_iSup₂_of_le y hy_mem le_rfl)
      rw [hy0, ENNReal.div_zero hfy]
    have hR : limsup g (𝓝[>] 0) = ⊤ := by
      refine eq_top_iff.2 (le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_)
      by_cases hM0 : M = 0
      · simp [hM0]
      have hM_top : M ≠ ⊤ := ne_top_of_lt hM
      have hdiv_pos : 0 < edist (f y) (f x) / M := ENNReal.div_pos hfy hM_top
      have hmin_pos : 0 < min (edist (f y) (f x) / M) 1 := lt_min hdiv_pos zero_lt_one
      refine le_limsup_of_frequently_le (Eventually.frequently ?_)
      filter_upwards [Ioo_mem_nhdsGT hmin_pos] with r ⟨hr0, hr_lt⟩
      have hr_top : r ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hr_lt (min_le_right _ _))
      have hMr : M * r ≤ edist (f y) (f x) := by
        have hr_le : r ≤ edist (f y) (f x) / M := (lt_of_lt_of_le hr_lt (min_le_left _ _)).le
        simpa [mul_comm] using (ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl hM_top)).1 hr_le
      have hle : M ≤ edist (f y) (f x) / r :=
        (ENNReal.le_div_iff_mul_le (Or.inl hr0.ne') (Or.inl hr_top)).2 hMr
      exact hle.trans (le_iSup₂_of_le y (Metric.mem_eball.2 (by simpa [hy0] using hr0)) le_rfl)
    rw [hL, hR]

/-- For a continuous map `f` between extended pseudometric spaces, the set of points where the big
Lipschitz derivative `TauCeti.localLipschitzConstant f` equals `⊤` is a $G_\delta$ set. -/
theorem _root_.Continuous.isGδ_setOf_localLipschitzConstant_eq_top {f : X → Y}
    (hf : Continuous f) : IsGδ {x : X | localLipschitzConstant f x = ⊤} := by
  have hsep : ∀ x y : X, edist y x = 0 → edist (f y) (f x) = 0 := fun x y h ↦
    ((EMetric.inseparable_iff.2 h).map hf).edist_eq_zero
  have hset : {x : X | localLipschitzConstant f x = ⊤} =
      ⋂ n : ℕ, ⋂ m : ℕ,
        {x : X | (m : ℝ≥0∞) <
          ⨆ (y : X) (_ : edist y x < ((n : ℝ≥0∞) + 1)⁻¹), edist (f y) (f x) / edist y x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    rw [localLipschitzConstant_eq_iInf_iSup (hsep x), iInf_eq_top]
    constructor
    · intro h n m
      rw [h n]
      exact ENNReal.natCast_lt_top m
    · intro h n
      refine eq_top_iff.2 (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ne_top_of_lt ha)
      exact hm.le.trans (h n m).le
  rw [hset]
  refine IsGδ.iInter fun n ↦ IsGδ.iInter_of_isOpen fun m ↦ ?_
  exact (hf.lowerSemicontinuous_iSup_edist_div ((n : ℝ≥0∞) + 1)⁻¹).isOpen_preimage (m : ℝ≥0∞)

end LocalLipschitzConstant

section PseudoMetricLocalLipschitzConstant

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The big Lipschitz derivative `TauCeti.localLipschitzConstant` of `f` at `x` equals the upper
limit as `r → 0⁺` over real radii `r : ℝ` of the supremum of
`edist (f u) (f x) / ENNReal.ofReal r` over the open ball `Metric.ball x r`. -/
theorem localLipschitzConstant_eq_limsup_ball (f : X → Y) (x : X) :
    localLipschitzConstant f x =
      limsup (fun r : ℝ ↦ ⨆ (u : X) (_ : u ∈ Metric.ball x r),
        edist (f u) (f x) / ENNReal.ofReal r) (𝓝[>] 0) := by
  rw [localLipschitzConstant_eq_limsup_eball]
  have hmap : Filter.map ENNReal.ofReal (𝓝[>] (0 : ℝ)) = 𝓝[>] (0 : ℝ≥0∞) := by
    refine le_antisymm ?_ ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
        exact ENNReal.ofReal_pos.2 hr
    · intro s hs
      rw [Filter.mem_map] at *
      rw [(nhdsGT_basis (0 : ℝ)).mem_iff] at hs
      rcases hs with ⟨ε, hε, hsub⟩
      refine Filter.mem_of_superset (Ioo_mem_nhdsGT (ENNReal.ofReal_pos.2 hε)) ?_
      intro r ⟨hr0, hrε⟩
      have hr_top : r ≠ ⊤ := ne_top_of_lt (hrε.trans ENNReal.ofReal_lt_top)
      have htr : r.toReal ∈ Ioo (0 : ℝ) ε := by
        refine ⟨ENNReal.toReal_pos hr0.ne' hr_top, ?_⟩
        exact (ENNReal.lt_ofReal_iff_toReal_lt hr_top).1 hrε
      have hmem := hsub htr
      simpa [ENNReal.ofReal_toReal hr_top] using hmem
  rw [← hmap, ← limsup_comp]
  refine limsup_congr ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine iSup_congr fun u ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  simp [Metric.mem_ball]

/-- If `dist (f u) (f x) ≤ C * dist u x` holds near `x` for some `C ≥ 0`, then
`TauCeti.localLipschitzConstant f x ≤ ENNReal.ofReal C`. -/
theorem localLipschitzConstant_le_of_eventually_dist_le {f : X → Y} {x : X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ u in 𝓝 x, dist (f u) (f x) ≤ C * dist u x) :
    localLipschitzConstant f x ≤ ENNReal.ofReal C := by
  refine localLipschitzConstant_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds h] with u hu
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal hu

/-- The big Lipschitz derivative `TauCeti.localLipschitzConstant f x` equals `⊤` if and only if
every real slope `M` is strictly exceeded inside every positive-radius punctured ball around `x`. -/
theorem localLipschitzConstant_eq_top_iff {f : X → Y} {x : X} :
    localLipschitzConstant f x = ⊤ ↔
      ∀ M : ℝ, ∀ ε > 0, ∃ u ∈ Metric.ball x ε, u ≠ x ∧ M * dist u x < dist (f u) (f x) := by
  have hbasis := Metric.nhdsWithin_basis_ball (x := x) (s := ({x} : Set X)ᶜ)
  rw [localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup]
  constructor
  · intro h M ε hε
    let K : ℝ := max M 0
    have hK : 0 ≤ K := le_max_right M 0
    have hlt : ENNReal.ofReal K < ⨆ u ∈ Metric.ball x ε ∩ {x}ᶜ, edist (f u) (f x) / edist u x := by
      have htop : (⨆ u ∈ Metric.ball x ε ∩ {x}ᶜ, edist (f u) (f x) / edist u x) = ⊤ :=
        top_le_iff.1 (h ▸ iInf₂_le ε hε)
      rw [htop]
      exact ENNReal.ofReal_lt_top
    rcases lt_iSup_iff.1 hlt with ⟨u, hu⟩
    rcases lt_iSup_iff.1 hu with ⟨⟨hu_ball, hux⟩, hquot⟩
    refine ⟨u, hu_ball, hux, ?_⟩
    by_cases hd0 : dist u x = 0
    · have hfy_pos : 0 < dist (f u) (f x) := by
        by_contra! hle
        have hfy0 : dist (f u) (f x) = 0 := le_antisymm hle dist_nonneg
        simp [edist_dist, hd0, hfy0] at hquot
      simpa [hd0] using hfy_pos
    · have hd_pos : 0 < dist u x := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hed0 : edist u x ≠ 0 := by
        rw [edist_dist]
        exact (ENNReal.ofReal_pos.2 hd_pos).ne'
      have hed_top : edist u x ≠ ⊤ := edist_ne_top u x
      have hmul : ENNReal.ofReal K * edist u x < edist (f u) (f x) :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl hed0) (Or.inl hed_top)).1 hquot
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hK] at hmul
      have hK_lt : K * dist u x < dist (f u) (f x) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (mul_nonneg hK dist_nonneg)
          (by
            by_contra! hle
            exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hmul))).1 hmul
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left M 0) dist_nonneg) hK_lt
  · intro h
    refine eq_top_iff.2 (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
    refine le_iInf₂ fun ε hε ↦ ?_
    rcases h a.toReal ε hε with ⟨u, hu_ball, hux, hlt⟩
    refine le_trans ?_ (le_iSup₂_of_le u ⟨hu_ball, hux⟩ le_rfl)
    by_cases hd0 : dist u x = 0
    · have hfy_pos : 0 < dist (f u) (f x) := by simpa [hd0] using hlt
      have hfy_ne : edist (f u) (f x) ≠ 0 := by
        rw [edist_dist]
        exact (ENNReal.ofReal_pos.2 hfy_pos).ne'
      have hed0 : edist u x = 0 := by simp [edist_dist, hd0]
      rw [hed0, ENNReal.div_zero hfy_ne]
      exact le_top
    · have hd_pos : 0 < dist u x := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hed0 : edist u x ≠ 0 := by
        rw [edist_dist]
        exact (ENNReal.ofReal_pos.2 hd_pos).ne'
      have hed_top : edist u x ≠ ⊤ := edist_ne_top u x
      refine (ENNReal.le_div_iff_mul_le (Or.inl hed0) (Or.inl hed_top)).2 ?_
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt ha), edist_dist, edist_dist,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hlt.le

/-- The big Lipschitz derivative `TauCeti.localLipschitzConstant f x` is finite if and only if
there exists a nonnegative constant `C` such that `dist (f u) (f x) ≤ C * dist u x` near `x`. -/
theorem localLipschitzConstant_lt_top_iff_exists_eventually_dist_le {f : X → Y} {x : X} :
    localLipschitzConstant f x < ⊤ ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 x, dist (f u) (f x) ≤ C * dist u x := by
  constructor
  · intro h
    have hne : ¬ localLipschitzConstant f x = ⊤ := ne_top_of_lt h
    rw [localLipschitzConstant_eq_top_iff] at hne
    push Not at hne
    rcases hne with ⟨M, ε, hε, hbound⟩
    refine ⟨max M 0, le_max_right M 0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hε] with u hu
    by_cases hux : u = x
    · subst hux
      simp
    · exact (hbound u hu hux).trans
        (mul_le_mul_of_nonneg_right (le_max_left M 0) dist_nonneg)
  · rintro ⟨C, hC, h⟩
    exact (localLipschitzConstant_le_of_eventually_dist_le hC h).trans_lt ENNReal.ofReal_lt_top

end PseudoMetricLocalLipschitzConstant

section NormedLocalLipschitzConstant

variable {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]

/-- Negating a function preserves its big Lipschitz derivative. -/
@[simp]
theorem localLipschitzConstant_neg (f : X → E) (x : X) :
    localLipschitzConstant (-f) x = localLipschitzConstant f x := by
  simp only [localLipschitzConstant_def, Pi.neg_apply, edist_neg_neg]

end NormedLocalLipschitzConstant

section LocalLipschitzDeriv

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- The *local Lipschitz derivative* of `f` at `x`: the infimum over positive radii `r` of the
supremum of difference quotients `edist (f u) (f v) / edist u v` for distinct points `u, v` in the
open extended ball `Metric.eball x r`. -/
def localLipschitzDeriv (f : X → Y) (x : X) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0∞) (_ : 0 < r),
    ⨆ (u ∈ Metric.eball x r) (v ∈ Metric.eball x r) (_ : u ≠ v),
      edist (f u) (f v) / edist u v

/-- The defining infimum-supremum formula for `TauCeti.localLipschitzDeriv`. -/
theorem localLipschitzDeriv_def (f : X → Y) (x : X) :
    localLipschitzDeriv f x =
      ⨅ (r : ℝ≥0∞) (_ : 0 < r),
        ⨆ (u ∈ Metric.eball x r) (v ∈ Metric.eball x r) (_ : u ≠ v),
          edist (f u) (f v) / edist u v :=
  (rfl)

/-- The local Lipschitz derivative of `f` at `x` equals the upper limit of
`edist (f p.1) (f p.2) / edist p.1 p.2` along the punctured product neighbourhood filter
`𝓝[(Set.diagonal X)ᶜ] (x, x)`. -/
theorem localLipschitzDeriv_eq_limsup_prod (f : X → Y) (x : X) :
    localLipschitzDeriv f x =
      limsup (fun p : X × X ↦ edist (f p.1) (f p.2) / edist p.1 p.2)
        (𝓝[(Set.diagonal X)ᶜ] (x, x)) := by
  have hbasis := Metric.nhdsWithin_basis_eball (x := (x, x)) (s := (Set.diagonal X)ᶜ)
  rw [localLipschitzDeriv_def, hbasis.limsup_eq_iInf_iSup]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hp : (u, v) ∈ Metric.eball (x, x) r ∩ (Set.diagonal X)ᶜ := by
      refine ⟨?_, huv⟩
      rw [Metric.mem_eball, Prod.edist_eq, max_lt_iff]
      exact ⟨Metric.mem_eball.1 hu, Metric.mem_eball.1 hv⟩
    exact le_iSup₂_of_le (u, v) hp le_rfl
  · refine iSup₂_le fun p hp ↦ ?_
    rcases hp with ⟨hp_ball, hp_diag⟩
    rw [Metric.mem_eball, Prod.edist_eq, max_lt_iff] at hp_ball
    exact le_iSup₂_of_le p.1 (Metric.mem_eball.2 hp_ball.1)
      (le_iSup₂_of_le p.2 (Metric.mem_eball.2 hp_ball.2) (le_iSup_of_le hp_diag le_rfl))

/-- The big Lipschitz derivative is bounded above by the local Lipschitz derivative. -/
theorem localLipschitzConstant_le_localLipschitzDeriv (f : X → Y) (x : X) :
    localLipschitzConstant f x ≤ localLipschitzDeriv f x := by
  have hbasis := Metric.nhdsWithin_basis_eball (x := x) (s := ({x} : Set X)ᶜ)
  rw [localLipschitzConstant_def, hbasis.limsup_eq_iInf_iSup, localLipschitzDeriv_def]
  refine iInf_mono fun r ↦ iInf_mono fun hr ↦ iSup₂_le fun u hu ↦ ?_
  have hx : x ∈ Metric.eball x r := Metric.mem_eball_self hr
  exact le_iSup₂_of_le u hu.1 (le_iSup₂_of_le x hx (le_iSup_of_le hu.2 le_rfl))

/-- The local Lipschitz derivative `TauCeti.localLipschitzDeriv f` is always upper semicontinuous,
with no continuity assumption on `f`. -/
theorem upperSemicontinuous_localLipschitzDeriv (f : X → Y) :
    UpperSemicontinuous (localLipschitzDeriv f) := by
  intro x c hc
  rw [localLipschitzDeriv_def] at hc
  rcases iInf_lt_iff.1 hc with ⟨r, hr⟩
  rcases iInf_lt_iff.1 hr with ⟨hr0, hsup⟩
  let r₀ : ℝ≥0∞ := min r 1
  have hr₀_pos : 0 < r₀ := lt_min hr0 zero_lt_one
  let r' : ℝ≥0∞ := r₀ / 2
  have hr'_pos : 0 < r' := ENNReal.div_pos hr₀_pos.ne' (by norm_num)
  filter_upwards [Metric.eball_mem_nhds x hr'_pos] with y hy
  have hsub : Metric.eball y r' ⊆ Metric.eball x r := fun u hu ↦ by
    rw [Metric.mem_eball] at hu hy ⊢
    calc
      edist u x ≤ edist u y + edist y x := edist_triangle u y x
      _ < r' + r' := ENNReal.add_lt_add hu hy
      _ = r₀ := ENNReal.add_halves r₀
      _ ≤ r := min_le_left r 1
  refine lt_of_le_of_lt ?_ hsup
  refine (iInf₂_le r' hr'_pos).trans ?_
  exact iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦
    le_iSup₂_of_le u (hsub hu) (le_iSup₂_of_le v (hsub hv) (le_iSup_of_le huv le_rfl))

/-- The set of points where `TauCeti.localLipschitzDeriv f` equals `⊤` is closed. -/
theorem isClosed_setOf_localLipschitzDeriv_eq_top (f : X → Y) :
    IsClosed {x : X | localLipschitzDeriv f x = ⊤} := by
  have hset : {x : X | localLipschitzDeriv f x = ⊤} =
      {x : X | ⊤ ≤ localLipschitzDeriv f x} := by
    ext x
    simp
  rw [hset]
  exact (upperSemicontinuous_localLipschitzDeriv f).isClosed_preimage ⊤

/-- If `f` is `K`-Lipschitz on a neighbourhood `s` of `x`, then
`TauCeti.localLipschitzDeriv f x ≤ K`. -/
theorem _root_.LipschitzOnWith.localLipschitzDeriv_le {K : ℝ≥0} {s : Set X} {f : X → Y} {x : X}
    (hf : LipschitzOnWith K f s) (hs : s ∈ 𝓝 x) : localLipschitzDeriv f x ≤ K := by
  rcases Metric.nhds_basis_eball.mem_iff.1 hs with ⟨r, hr, hsub⟩
  rw [localLipschitzDeriv_def]
  refine (iInf₂_le r hr).trans ?_
  refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun _ ↦ ?_
  exact ENNReal.div_le_of_le_mul (hf (hsub hu) (hsub hv))

/-- The local Lipschitz derivative of a globally `K`-Lipschitz map is at most `K` everywhere. -/
theorem _root_.LipschitzWith.localLipschitzDeriv_le {K : ℝ≥0} {f : X → Y}
    (hf : LipschitzWith K f) (x : X) : localLipschitzDeriv f x ≤ K :=
  hf.lipschitzOnWith.localLipschitzDeriv_le univ_mem

/-- A constant map has local Lipschitz derivative `0`. -/
@[simp]
theorem localLipschitzDeriv_const (c : Y) (x : X) :
    localLipschitzDeriv (fun _ : X ↦ c) x = 0 :=
  nonpos_iff_eq_zero.1 <| (LipschitzWith.const c).localLipschitzDeriv_le x

/-- Two functions that agree on a neighbourhood of `x` have the same local Lipschitz derivative at
`x`. -/
theorem localLipschitzDeriv_congr {f g : X → Y} {x : X} (h : f =ᶠ[𝓝 x] g) :
    localLipschitzDeriv f x = localLipschitzDeriv g x := by
  rw [localLipschitzDeriv_eq_limsup_prod, localLipschitzDeriv_eq_limsup_prod]
  refine limsup_congr ?_
  have hprod : ∀ᶠ p : X × X in 𝓝 (x, x), f p.1 = g p.1 ∧ f p.2 = g p.2 := by
    rw [nhds_prod_eq]
    exact h.prod_mk h
  filter_upwards [nhdsWithin_le_nhds hprod] with p ⟨h1, h2⟩
  rw [h1, h2]

/-- The local Lipschitz derivative of `f` at `x` is finite if and only if `f` is `K`-Lipschitz on
some neighbourhood of `x` for some `K : ℝ≥0`. -/
theorem localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith {f : X → Y} {x : X} :
    localLipschitzDeriv f x < ⊤ ↔ ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s := by
  constructor
  · intro h
    let K : ℝ≥0 := (localLipschitzDeriv f x).toNNReal + 1
    have hltK : localLipschitzDeriv f x < K := by
      rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ne_top_of_lt h), ENNReal.coe_one]
      exact ENNReal.lt_add_right (ne_top_of_lt h) one_ne_zero
    rw [localLipschitzDeriv_def] at hltK
    rcases iInf_lt_iff.1 hltK with ⟨r, hr⟩
    rcases iInf_lt_iff.1 hr with ⟨hr0, hsup⟩
    let r₀ : ℝ≥0∞ := min r 1
    have hr₀_pos : 0 < r₀ := lt_min hr0 zero_lt_one
    refine ⟨K, Metric.eball x r₀, Metric.eball_mem_nhds x hr₀_pos, fun u hu v hv ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      simp
    · have hu_r : u ∈ Metric.eball x r := Metric.eball_subset_eball (min_le_left r 1) hu
      have hv_r : v ∈ Metric.eball x r := Metric.eball_subset_eball (min_le_left r 1) hv
      have hq : edist (f u) (f v) / edist u v ≤ K := by
        refine le_trans ?_ hsup.le
        exact le_iSup₂_of_le u hu_r
          (le_iSup₂_of_le v hv_r (le_iSup (fun _ : u ≠ v ↦ edist (f u) (f v) / edist u v) huv))
      by_cases hed0 : edist u v = 0
      · have hfy0 : edist (f u) (f v) = 0 := by
          by_contra hne
          rw [hed0, ENNReal.div_zero hne] at hq
          exact ENNReal.coe_ne_top (top_le_iff.1 hq)
        simp [hfy0]
      · have hed_top : edist u v ≠ ⊤ := by
          have hu1 : edist u x < 1 := lt_of_lt_of_le (Metric.mem_eball.1 hu) (min_le_right r 1)
          have hv1 : edist v x < 1 := lt_of_lt_of_le (Metric.mem_eball.1 hv) (min_le_right r 1)
          exact ne_top_of_lt <| lt_of_le_of_lt (edist_triangle_right u v x)
            (ENNReal.add_lt_top.2
              ⟨lt_trans hu1 ENNReal.one_lt_top, lt_trans hv1 ENNReal.one_lt_top⟩)
        exact (ENNReal.div_le_iff_le_mul (Or.inl hed0) (Or.inl hed_top)).1 hq
  · rintro ⟨K, s, hs, hf⟩
    exact (hf.localLipschitzDeriv_le hs).trans_lt ENNReal.coe_lt_top

/-- A map between extended pseudometric spaces is `LocallyLipschitz` if and only if its local
Lipschitz derivative is finite at every point. -/
theorem locallyLipschitz_iff_forall_localLipschitzDeriv_lt_top {f : X → Y} :
    LocallyLipschitz f ↔ ∀ x, localLipschitzDeriv f x < ⊤ :=
  forall_congr' fun _ ↦ localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith.symm

end LocalLipschitzDeriv

section PseudoMetricLocalLipschitzDeriv

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]

/-- On a pseudometric domain, `TauCeti.localLipschitzDeriv f x` is the infimum over positive real
radii `r : ℝ` of the supremum of difference quotients over `Metric.ball x r`. -/
theorem localLipschitzDeriv_eq_iInf_ball (f : X → Y) (x : X) :
    localLipschitzDeriv f x =
      ⨅ (r : ℝ) (_ : 0 < r),
        ⨆ (u ∈ Metric.ball x r) (v ∈ Metric.ball x r) (_ : u ≠ v),
          edist (f u) (f v) / edist u v := by
  rw [localLipschitzDeriv_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun r hr ↦ (iInf₂_le (ENNReal.ofReal r) (ENNReal.ofReal_pos.2 hr)).trans ?_
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hu' : u ∈ Metric.ball x r := by
      simpa [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
        using hu
    have hv' : v ∈ Metric.ball x r := by
      simpa [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hr]
        using hv
    exact le_iSup₂_of_le u hu' (le_iSup₂_of_le v hv' (le_iSup_of_le huv le_rfl))
  · refine le_iInf₂ fun r hr ↦ ?_
    let r₀ : ℝ≥0∞ := min r 1
    have hr₀_pos : 0 < r₀ := lt_min hr zero_lt_one
    have hr₀_top : r₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right r 1)
    have hr_real_pos : 0 < r₀.toReal := ENNReal.toReal_pos hr₀_pos.ne' hr₀_top
    refine (iInf₂_le r₀.toReal hr_real_pos).trans ?_
    refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun huv ↦ ?_
    have hu' : u ∈ Metric.eball x r := by
      have hu₀ : u ∈ Metric.eball x r₀ := by
        rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hr₀_top]
        exact Metric.mem_ball.1 hu
      exact Metric.eball_subset_eball (min_le_left r 1) hu₀
    have hv' : v ∈ Metric.eball x r := by
      have hv₀ : v ∈ Metric.eball x r₀ := by
        rw [Metric.mem_eball, edist_dist, ENNReal.ofReal_lt_iff_lt_toReal dist_nonneg hr₀_top]
        exact Metric.mem_ball.1 hv
      exact Metric.eball_subset_eball (min_le_left r 1) hv₀
    exact le_iSup₂_of_le u hu' (le_iSup₂_of_le v hv' (le_iSup_of_le huv le_rfl))

end PseudoMetricLocalLipschitzDeriv

section NormedLocalLipschitzDeriv

variable {X E : Type*} [PseudoEMetricSpace X] [SeminormedAddCommGroup E]

/-- The local Lipschitz derivative of a sum is at most the sum of the local Lipschitz
derivatives. -/
theorem localLipschitzDeriv_add_le (f g : X → E) (x : X) :
    localLipschitzDeriv (f + g) x ≤ localLipschitzDeriv f x + localLipschitzDeriv g x := by
  rw [localLipschitzDeriv_eq_limsup_prod, localLipschitzDeriv_eq_limsup_prod,
    localLipschitzDeriv_eq_limsup_prod]
  refine (limsup_le_limsup (Eventually.of_forall fun p ↦ ?_)).trans
    (ENNReal.limsup_add_le _ _)
  simp only [Pi.add_apply, ← ENNReal.add_div]
  exact ENNReal.div_le_div_right (edist_add_add_le _ _ _ _) _

/-- Negating a function preserves its local Lipschitz derivative. -/
@[simp]
theorem localLipschitzDeriv_neg (f : X → E) (x : X) :
    localLipschitzDeriv (-f) x = localLipschitzDeriv f x := by
  simp only [localLipschitzDeriv_def, Pi.neg_apply, edist_neg_neg]

/-- The local Lipschitz derivative is positively homogeneous: scaling a map by `c` scales its local
Lipschitz derivative by `‖c‖ₑ`. -/
@[simp]
theorem localLipschitzDeriv_const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] (c : 𝕜) (f : X → E) (x : X) :
    localLipschitzDeriv (c • f) x = ‖c‖ₑ * localLipschitzDeriv f x := by
  simp only [localLipschitzDeriv_eq_limsup_prod, Pi.smul_apply, edist_smul₀, ENNReal.smul_def,
    smul_eq_mul, mul_div_assoc]
  rw [eNorm_eq_nnNorm, ENNReal.limsup_const_mul_of_ne_top ENNReal.coe_ne_top]

end NormedLocalLipschitzDeriv

section RealWitnesses

/-- The identity map on `ℝ` has big Lipschitz derivative `1` at every point. -/
theorem localLipschitzConstant_id_real (x : ℝ) :
    localLipschitzConstant (id : ℝ → ℝ) x = 1 := by
  refine le_antisymm (by simpa using LipschitzWith.id.localLipschitzConstant_le x) ?_
  rw [localLipschitzConstant_def]
  refine le_limsup_of_frequently_le (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
  have h0 : edist y x ≠ 0 := (edist_pos.2 hy).ne'
  simp only [id_eq]
  rw [ENNReal.div_self h0 (edist_ne_top y x)]

/-- The identity map on `ℝ` has local Lipschitz derivative `1` at every point. -/
theorem localLipschitzDeriv_id_real (x : ℝ) :
    localLipschitzDeriv (id : ℝ → ℝ) x = 1 :=
  le_antisymm (by simpa using LipschitzWith.id.localLipschitzDeriv_le x)
    ((localLipschitzConstant_id_real x).symm.trans_le
      (localLipschitzConstant_le_localLipschitzDeriv _ _))

/-- The map `x ↦ Real.sqrt |x|` on `ℝ` has infinite big Lipschitz derivative at `0`. -/
theorem localLipschitzConstant_sqrt_abs_zero :
    localLipschitzConstant (fun x : ℝ ↦ Real.sqrt |x|) 0 = ⊤ := by
  rw [localLipschitzConstant_eq_top_iff]
  intro M ε hε
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by positivity
  let u : ℝ := min (ε / 2) (1 / (2 * K) ^ 2)
  have hu_pos : 0 < u := lt_min (half_pos hε) (by positivity)
  have hu_lt_ε : u < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hu_le : u ≤ 1 / (2 * K) ^ 2 := min_le_right _ _
  refine ⟨u, ?_, hu_pos.ne', ?_⟩
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hu_pos] using hu_lt_ε
  · have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu_pos
    have hsqrt_le : Real.sqrt u ≤ 1 / (2 * K) := by
      calc
        Real.sqrt u ≤ Real.sqrt (1 / (2 * K) ^ 2) := Real.sqrt_le_sqrt hu_le
        _ = 1 / (2 * K) := by
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have hMK : M * Real.sqrt u < 1 := by
      have hMleK : M ≤ K := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
      calc
        M * Real.sqrt u ≤ K * Real.sqrt u := mul_le_mul_of_nonneg_right hMleK hsqrt_pos.le
        _ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hsqrt_le hK.le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have hmul : M * u < Real.sqrt u := by
      calc
        M * u = (M * Real.sqrt u) * Real.sqrt u := by
          rw [mul_assoc, Real.mul_self_sqrt hu_pos.le]
        _ < 1 * Real.sqrt u := mul_lt_mul_of_pos_right hMK hsqrt_pos
        _ = Real.sqrt u := one_mul _
    simpa [Real.dist_eq, abs_of_pos hu_pos, abs_of_nonneg (Real.sqrt_nonneg u)] using hmul

/-- The map `x ↦ Real.sqrt |x|` on `ℝ` has infinite local Lipschitz derivative at `0`. -/
theorem localLipschitzDeriv_sqrt_abs_zero :
    localLipschitzDeriv (fun x : ℝ ↦ Real.sqrt |x|) 0 = ⊤ :=
  top_le_iff.1 <| localLipschitzConstant_sqrt_abs_zero.symm.trans_le
    (localLipschitzConstant_le_localLipschitzDeriv _ _)

/-- The map `x ↦ Real.sqrt |x|` on `ℝ` has finite local Lipschitz derivative at `1`. -/
theorem localLipschitzDeriv_sqrt_abs_one_lt_top :
    localLipschitzDeriv (fun x : ℝ ↦ Real.sqrt |x|) 1 < ⊤ := by
  rw [localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith]
  refine ⟨1, Metric.ball (1 : ℝ) (1 / 2), Metric.ball_mem_nhds 1 (by norm_num), ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  have hu' : (1 / 2 : ℝ) < u := by
    have := abs_lt.1 (Metric.mem_ball.1 hu)
    linarith
  have hv' : (1 / 2 : ℝ) < v := by
    have := abs_lt.1 (Metric.mem_ball.1 hv)
    linarith
  have hsu : (1 / 2 : ℝ) < Real.sqrt u := by
    have h : ((1 / 2 : ℝ) ^ 2) < u := by linarith
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt u := Real.sqrt_lt_sqrt (by norm_num) h
  have hsv : (1 / 2 : ℝ) < Real.sqrt v := by
    have h : ((1 / 2 : ℝ) ^ 2) < v := by linarith
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt v := Real.sqrt_lt_sqrt (by norm_num) h
  have hsum : (1 : ℝ) ≤ Real.sqrt u + Real.sqrt v := by linarith
  have hprod : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt u + Real.sqrt v), ← abs_mul, mul_comm,
      ← sq_sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hle : |Real.sqrt u - Real.sqrt v| ≤ |u - v| := by
    calc
      |Real.sqrt u - Real.sqrt v| = |Real.sqrt u - Real.sqrt v| * 1 := (mul_one _).symm
      _ ≤ |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |u - v| := hprod
  simpa [Real.dist_eq, abs_of_pos (by linarith : 0 < u), abs_of_pos (by linarith : 0 < v)] using hle

end RealWitnesses

end TauCeti
