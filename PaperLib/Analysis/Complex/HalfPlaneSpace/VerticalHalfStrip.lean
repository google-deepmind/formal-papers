module

public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Phragmén–Lindelöf Principle on Vertical Half-Strips

This module extends `PhragmenLindelof` with the Phragmén–Lindelöf maximum principle on upper and
lower vertical half-strips `{z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}` and
`{z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}` for functions valued in any complex normed space
`E : Type*`, assuming double-exponential growth of inner exponential rate strictly less than
`π / (b - a)` as the imaginary part tends to `+∞` (respectively `-∞`) and uniform norm bounds on
the three boundary components (the two vertical rays and the horizontal base segment).

## Main declarations

* `PhragmenLindelof.vertical_half_strip_upper_of_isBigO`: Phragmén–Lindelöf norm bound on a
  closed upper vertical half-strip under a `=O` double-exponential growth hypothesis as
  `z.im → +∞`.
* `PhragmenLindelof.vertical_half_strip_upper`: Phragmén–Lindelöf norm bound on a closed upper
  vertical half-strip under an explicit pointwise bound
  `‖f z‖ ≤ A * Real.exp (B * Real.exp (K * |z.im|))` with `K < π / (b - a)`.
* `PhragmenLindelof.eq_zero_on_vertical_half_strip_upper`,
  `PhragmenLindelof.eqOn_vertical_half_strip_upper`: vanishing and coincidence criteria on a
  closed upper vertical half-strip.
* `PhragmenLindelof.vertical_half_strip_lower_of_isBigO`,
  `PhragmenLindelof.vertical_half_strip_lower`,
  `PhragmenLindelof.eq_zero_on_vertical_half_strip_lower`,
  `PhragmenLindelof.eqOn_vertical_half_strip_lower`: analogous principles on a closed lower
  vertical half-strip, deduced by reflection `z ↦ -z`.

## References

* João Fontinha, Jorge Buescu, Jaouen Ramalho, *Laplace measure transitions and ghosts for
  meromorphic functions*, arXiv:2604.04162 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Asymptotics Complex
open scoped Topology Real

namespace PhragmenLindelof

private lemma norm_exp_neg_mul_exp_neg_I_mul_le {a b d c' ε : ℝ}
    (hc'₀ : 0 < c') (hc'π : c' * ((b - a) / 2) < π / 2) (hε : 0 < ε)
    {w : ℂ} (hwa : a ≤ w.re) (hwb : w.re ≤ b) :
    ‖Complex.exp (-(ε : ℂ) * Complex.exp
      (-I * (c' : ℂ) * (w - (((a + b) / 2 : ℝ) + (d : ℂ) * I))))‖ ≤
      Real.exp (-(ε * Real.cos (c' * ((b - a) / 2))) * Real.exp (c' * (w.im - d))) := by
  let z₀ : ℂ := ((a + b) / 2 : ℝ) + (d : ℂ) * I
  let ζ : ℂ := -I * (c' : ℂ) * (w - z₀)
  have hζ_re : ζ.re = c' * (w.im - d) := by
    simp [ζ, z₀, Complex.mul_re, Complex.mul_im]
  have hζ_im : ζ.im = -(c' * (w.re - (a + b) / 2)) := by
    simp [ζ, z₀, Complex.mul_re, Complex.mul_im]
  have h_abs : |c' * (w.re - (a + b) / 2)| ≤ c' * ((b - a) / 2) := by
    rw [_root_.abs_mul, abs_of_pos hc'₀]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hc'₀.le
  have h_cos :
      Real.cos (c' * ((b - a) / 2)) ≤ Real.cos (c' * (w.re - (a + b) / 2)) := by
    rw [← Real.cos_abs (c' * (w.re - (a + b) / 2))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (hc'π.le.trans (by linarith [Real.pi_pos])) h_abs
  have hexp_pos : 0 < Real.exp (c' * (w.im - d)) := Real.exp_pos _
  have hnorm :
      ‖Complex.exp (-(ε : ℂ) * Complex.exp ζ)‖ =
        Real.exp (-ε * (Real.exp (c' * (w.im - d)) *
          Real.cos (c' * (w.re - (a + b) / 2)))) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.exp_re, hζ_re, hζ_im,
      Real.cos_neg]
  rw [hnorm, Real.exp_le_exp]
  nlinarith [mul_pos hε hexp_pos]

private lemma tendsto_exp_neg_mul_exp_add_mul_exp_add_log_atTop {δ d c' c B A : ℝ}
    (hδ : 0 < δ) (hc'₀ : 0 < c') (hcc' : c < c') (hA : 0 < A) :
    Tendsto
      (fun R : ℝ ↦ Real.exp (-δ * Real.exp (c' * (R - d))) *
        (A * Real.exp (B * Real.exp (c * R))))
      atTop (𝓝 0) := by
  let δ' : ℝ := δ * Real.exp (-c' * d)
  have hδ' : 0 < δ' := mul_pos hδ (Real.exp_pos _)
  have h_eq :
      (fun R : ℝ ↦ Real.exp (-δ * Real.exp (c' * (R - d))) *
        (A * Real.exp (B * Real.exp (c * R)))) =
      fun R : ℝ ↦ Real.exp (-δ' * Real.exp (c' * R) + B * Real.exp (c * R) + Real.log A) := by
    ext R
    have hexp_d : Real.exp (c' * (R - d)) = Real.exp (-c' * d) * Real.exp (c' * R) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.exp (-δ * Real.exp (c' * (R - d))) * (A * Real.exp (B * Real.exp (c * R)))
        = Real.exp (-δ' * Real.exp (c' * R)) *
            (Real.exp (Real.log A) * Real.exp (B * Real.exp (c * R))) := by
          rw [hexp_d, Real.exp_log hA]
          congr 1
          rw [show -δ * (Real.exp (-c' * d) * Real.exp (c' * R)) = -δ' * Real.exp (c' * R) by
            dsimp [δ']; ring]
      _ = Real.exp (-δ' * Real.exp (c' * R) + B * Real.exp (c * R) + Real.log A) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
  rw [h_eq]
  refine Real.tendsto_exp_atBot.comp ?_
  have h_factor :
      (fun R : ℝ ↦ -δ' * Real.exp (c' * R) + B * Real.exp (c * R)) =
      fun R : ℝ ↦ (-δ' + B * (Real.exp ((c' - c) * R))⁻¹) * Real.exp (c' * R) := by
    ext R
    rw [← Real.exp_neg, add_mul, mul_assoc, ← Real.exp_add,
      show -((c' - c) * R) + c' * R = c * R by ring]
  refine Tendsto.atBot_add ?_ tendsto_const_nhds
  rw [h_factor]
  have h_lim :
      Tendsto (fun R : ℝ ↦ -δ' + B * (Real.exp ((c' - c) * R))⁻¹) atTop (𝓝 (-δ' + B * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    exact tendsto_inv_atTop_zero.comp <|
      Real.tendsto_exp_atTop.comp <| tendsto_id.const_mul_atTop (sub_pos.mpr hcc')
  rw [mul_zero, add_zero] at h_lim
  exact h_lim.neg_mul_atTop (neg_lt_zero.mpr hδ') <|
    Real.tendsto_exp_atTop.comp <| tendsto_id.const_mul_atTop hc'₀

/-- **Phragmén–Lindelöf principle** on an upper vertical half-strip
`U = {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}`, with a `=O` double-exponential growth
assumption as `z.im → +∞`.

Let `f : ℂ → E` be differentiable on `U` and continuous on its closure, satisfy
`f =O[comap im atTop ⊓ 𝓟 U] fun z ↦ Real.exp (B * Real.exp (c * |z.im|))` for some
`c < π / (b - a)` and `B : ℝ`, and satisfy `‖f z‖ ≤ M` along the two vertical boundary rays
`z.re = a`, `z.re = b` (`d ≤ z.im`) and the bottom segment `z.im = d` (`a ≤ z.re ≤ b`).
Then `‖f z‖ ≤ M` on the entire closed upper vertical half-strip. -/
theorem vertical_half_strip_upper_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d M : ℝ} (hab : a < b)
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im})
    (hB : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hbound_a : ∀ z : ℂ, z.re = a → d ≤ z.im → ‖f z‖ ≤ M)
    (hbound_b : ∀ z : ℂ, z.re = b → d ≤ z.im → ‖f z‖ ≤ M)
    (hbound_d : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → ‖f z‖ ≤ M) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → d ≤ z.im → ‖f z‖ ≤ M := by
  intro z hza hzb hzd
  rcases eq_or_lt_of_le hza with hza_eq | hza_lt
  · exact hbound_a z hza_eq.symm hzd
  rcases eq_or_lt_of_le hzb with hzb_eq | hzb_lt
  · exact hbound_b z hzb_eq hzd
  rcases eq_or_lt_of_le hzd with hzd_eq | hzd_lt
  · exact hbound_d z hza_lt.le hzb_lt.le hzd_eq.symm
  wlog hM : 0 < M generalizing M
  · refine le_of_forall_gt_imp_ge_of_dense fun M' hM' ↦
      this (fun w hwa hwd ↦ (hbound_a w hwa hwd).trans hM'.le)
        (fun w hwb hwd ↦ (hbound_b w hwb hwd).trans hM'.le)
        (fun w hwa hwb hwd ↦ (hbound_d w hwa hwb hwd).trans hM'.le) ?_
    have hw₀ : ‖f ((a : ℂ) + (d : ℂ) * I)‖ ≤ M := hbound_a _ (by simp) (by simp)
    exact ((norm_nonneg _).trans hw₀).trans_lt hM'
  rcases hB with ⟨c, hc, B, hO⟩
  have hπ : 0 < π / (b - a) := div_pos Real.pi_pos (sub_pos.mpr hab)
  obtain ⟨c', hc', hc'π⟩ := exists_between (max_lt hc hπ)
  rcases max_lt_iff.mp hc' with ⟨hcc', hc'₀⟩
  have hc'θ : c' * ((b - a) / 2) < π / 2 := by
    have hmul : c' * (b - a) < π := (lt_div_iff₀ (sub_pos.mpr hab)).mp hc'π
    linarith
  have hcos_pos : 0 < Real.cos (c' * ((b - a) / 2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hc'₀ (half_pos (sub_pos.mpr hab)), Real.pi_pos],
      hc'θ⟩
  let z₀ : ℂ := ((a + b) / 2 : ℝ) + (d : ℂ) * I
  let g : ℝ → ℂ → ℂ := fun ε w ↦ Complex.exp (-(ε : ℂ) * Complex.exp (-I * (c' : ℂ) * (w - z₀)))
  suffices ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ‖g ε z • f z‖ ≤ M by
    refine le_of_tendsto (Tendsto.mono_left ?_ nhdsWithin_le_nhds) this
    have hcont : Continuous fun ε : ℝ ↦ ‖g ε z • f z‖ := by
      dsimp [g]
      fun_prop
    simpa [g] using hcont.tendsto 0
  filter_upwards [self_mem_nhdsWithin] with ε hε₀
  change 0 < ε at hε₀
  let δ : ℝ := ε * Real.cos (c' * ((b - a) / 2))
  have hδ : 0 < δ := mul_pos hε₀ hcos_pos
  have hg_bound : ∀ w : ℂ, a ≤ w.re → w.re ≤ b →
      ‖g ε w‖ ≤ Real.exp (-δ * Real.exp (c' * (w.im - d))) :=
    fun w hwa hwb ↦ norm_exp_neg_mul_exp_neg_I_mul_le hc'₀ hc'θ hε₀ hwa hwb
  have hg_one : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → ‖g ε w‖ ≤ 1 := fun w hwa hwb ↦
    (hg_bound w hwa hwb).trans <|
      Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le)
        (Real.exp_pos _).le
  rcases hO.exists_pos with ⟨A, hA₀, hA⟩
  have hA_ev : ∀ᶠ w in comap im atTop,
      a < w.re ∧ w.re < b ∧ d < w.im →
        ‖f w‖ ≤ A * Real.exp (B * Real.exp (c * |w.im|)) := by
    have hA' := eventually_inf_principal.mp hA.bound
    refine hA'.mono fun w hw hmem ↦ ?_
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hw hmem
  have hA_top : ∀ᶠ R : ℝ in atTop, ∀ w : ℂ, w.im = R → a < w.re ∧ w.re < b ∧ d < w.im →
      ‖f w‖ ≤ A * Real.exp (B * Real.exp (c * |w.im|)) := eventually_comap.mp hA_ev
  have h_tend := tendsto_exp_neg_mul_exp_add_mul_exp_add_log_atTop (d := d) (B := B)
    hδ hc'₀ hcc' hA₀
  obtain ⟨R, ⟨⟨hRz, hRpos⟩, hAR⟩, hRM⟩ :
      ∃ R : ℝ, ((max d z.im < R ∧ 0 < R) ∧
        ∀ w : ℂ, w.im = R → a < w.re ∧ w.re < b ∧ d < w.im →
          ‖f w‖ ≤ A * Real.exp (B * Real.exp (c * |w.im|))) ∧
        Real.exp (-δ * Real.exp (c' * (R - d))) * (A * Real.exp (B * Real.exp (c * R))) ≤ M :=
    ((((eventually_gt_atTop (max d z.im)).and (eventually_gt_atTop (0 : ℝ))).and hA_top).and
      (h_tend.eventually (ge_mem_nhds hM))).exists
  have hdR : d < R := (le_max_left d z.im).trans_lt hRz
  have hzR : z.im < R := (le_max_right d z.im).trans_lt hRz
  have hgd : Differentiable ℂ (g ε) := by
    dsimp [g]
    fun_prop
  have hsub : Ioo a b ×ℂ Ioo d R ⊆ {w : ℂ | a < w.re ∧ w.re < b ∧ d < w.im} := by
    intro w hw
    rw [mem_reProdIm] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2.1⟩
  have hdiff : DiffContOnCl ℂ (fun w ↦ g ε w • f w) (Ioo a b ×ℂ Ioo d R) :=
    (hgd.diffContOnCl.smul hfd).mono hsub
  have hbnd : Bornology.IsBounded (Ioo a b ×ℂ Ioo d R) :=
    (Metric.isBounded_Ioo a b).reProdIm (Metric.isBounded_Ioo d R)
  refine norm_le_of_forall_mem_frontier_norm_le hbnd hdiff (fun w hw ↦ ?_) ?_
  · rw [frontier_reProdIm, closure_Ioo hab.ne, frontier_Ioo hab, closure_Ioo hdR.ne,
      frontier_Ioo hdR] at hw
    have hre_cc : w.re ∈ Icc a b := by
      rcases hw with ⟨hwre, _⟩ | ⟨hwre, _⟩
      · exact hwre
      · rcases hwre with rfl | rfl
        · exact left_mem_Icc.mpr hab.le
        · exact right_mem_Icc.mpr hab.le
    have him_cc : w.im ∈ Icc d R := by
      rcases hw with ⟨_, hwim⟩ | ⟨_, hwim⟩
      · rcases hwim with rfl | rfl
        · exact left_mem_Icc.mpr hdR.le
        · exact right_mem_Icc.mpr hdR.le
      · exact hwim
    by_cases h_side : w.re = a ∨ w.re = b
    · rw [norm_smul, ← one_mul M]
      refine mul_le_mul (hg_one w hre_cc.1 hre_cc.2) ?_ (norm_nonneg _) zero_le_one
      rcases h_side with hwa | hwb
      · exact hbound_a w hwa him_cc.1
      · exact hbound_b w hwb him_cc.1
    · by_cases h_bot : w.im = d
      · rw [norm_smul, ← one_mul M]
        exact mul_le_mul (hg_one w hre_cc.1 hre_cc.2)
          (hbound_d w hre_cc.1 hre_cc.2 h_bot) (norm_nonneg _) zero_le_one
      · have hw_top : w.im = R := by
          rcases hw with ⟨_, hwim⟩ | ⟨hwre, _⟩
          · exact Or.resolve_left hwim h_bot
          · exact absurd hwre h_side
        have hw_re_oo : a < w.re ∧ w.re < b := by
          push Not at h_side
          exact ⟨lt_of_le_of_ne hre_cc.1 h_side.1.symm, lt_of_le_of_ne hre_cc.2 h_side.2⟩
        have hw_mem : a < w.re ∧ w.re < b ∧ d < w.im :=
          ⟨hw_re_oo.1, hw_re_oo.2, hw_top ▸ hdR⟩
        have hf_w : ‖f w‖ ≤ A * Real.exp (B * Real.exp (c * R)) := by
          have := hAR w hw_top hw_mem
          rwa [hw_top, abs_of_pos hRpos] at this
        have hg_w : ‖g ε w‖ ≤ Real.exp (-δ * Real.exp (c' * (R - d))) := by
          simpa only [hw_top] using hg_bound w hre_cc.1 hre_cc.2
        rw [norm_smul]
        exact (mul_le_mul hg_w hf_w (norm_nonneg _) (Real.exp_pos _).le).trans hRM
  · rw [closure_reProdIm, closure_Ioo hab.ne, closure_Ioo hdR.ne, mem_reProdIm]
    exact ⟨⟨hza_lt.le, hzb_lt.le⟩, ⟨hzd_lt.le, hzR.le⟩⟩

/-- **Phragmén–Lindelöf principle** on an upper vertical half-strip
`U = {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}` with explicit double-exponential growth bound
`‖f z‖ ≤ A * Real.exp (B * Real.exp (K * |z.im|))` for some `K < π / (b - a)`.

If `f : ℂ → E` is differentiable on `U`, continuous on its closure, bounded in norm by `M` on the
two vertical boundary rays `z.re = a`, `z.re = b` (`d ≤ z.im`) and on the horizontal base
segment `z.im = d` (`a ≤ z.re ≤ b`), then `‖f z‖ ≤ M` throughout the closed upper vertical
half-strip `{z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ d ≤ z.im}`. -/
theorem vertical_half_strip_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d M K A B : ℝ} (hab : a < b) (hK : K < π / (b - a))
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im})
    (hbound_a : ∀ z : ℂ, z.re = a → d ≤ z.im → ‖f z‖ ≤ M)
    (hbound_b : ∀ z : ℂ, z.re = b → d ≤ z.im → ‖f z‖ ≤ M)
    (hbound_d : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → ‖f z‖ ≤ M)
    (hgrowth : ∀ z : ℂ, a < z.re → z.re < b → d < z.im →
      ‖f z‖ ≤ A * Real.exp (B * Real.exp (K * |z.im|))) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → d ≤ z.im → ‖f z‖ ≤ M := by
  refine vertical_half_strip_upper_of_isBigO hab hfd ⟨K, hK, B, ?_⟩ hbound_a hbound_b hbound_d
  refine IsBigO.of_bound |A| ?_
  refine eventually_inf_principal.mpr <| Eventually.of_forall fun z hz ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hgrowth z hz.1 hz.2.1 hz.2.2).trans <|
    mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le

/-- **Phragmén–Lindelöf vanishing principle** on a closed upper vertical half-strip: if `f`
vanishes along the two vertical boundary rays and the horizontal base segment of
`{z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}` and satisfies the `=O` double-exponential growth
bound as `z.im → +∞`, then `f = 0` on the closed upper vertical half-strip. -/
theorem eq_zero_on_vertical_half_strip_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d : ℝ} (hab : a < b)
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im})
    (hB : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → d ≤ z.im → f z = 0)
    (hb : ∀ z : ℂ, z.re = b → d ≤ z.im → f z = 0)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → f z = 0) :
    EqOn f 0 {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ d ≤ z.im} := fun z hz ↦
  norm_le_zero_iff.mp <|
    vertical_half_strip_upper_of_isBigO hab hfd hB
      (fun w hwa hwd ↦ (ha w hwa hwd).symm ▸ norm_zero.le)
      (fun w hwb hwd ↦ (hb w hwb hwd).symm ▸ norm_zero.le)
      (fun w hwa hwb hwd ↦ (hd w hwa hwb hwd).symm ▸ norm_zero.le) z hz.1 hz.2.1 hz.2.2

/-- **Phragmén–Lindelöf uniqueness principle** on a closed upper vertical half-strip: if two
functions `f` and `g` satisfy the `=O` double-exponential growth bound as `z.im → +∞` and agree on
the boundary of the upper vertical half-strip, then they agree on the closed upper vertical
half-strip. -/
theorem eqOn_vertical_half_strip_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {a b d : ℝ} (hab : a < b)
    (hdf : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im})
    (hBf : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hdg : DiffContOnCl ℂ g {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im})
    (hBg : ∃ c < π / (b - a), ∃ B,
      g =O[comap im atTop ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ d < z.im}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → d ≤ z.im → f z = g z)
    (hb : ∀ z : ℂ, z.re = b → d ≤ z.im → f z = g z)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → f z = g z) :
    EqOn f g {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ d ≤ z.im} := fun _ hz ↦
  sub_eq_zero.mp <|
    eq_zero_on_vertical_half_strip_upper hab (hdf.sub hdg) (isBigO_sub_exp_exp hBf hBg)
      (fun w hwa hwd ↦ sub_eq_zero.mpr (ha w hwa hwd))
      (fun w hwb hwd ↦ sub_eq_zero.mpr (hb w hwb hwd))
      (fun w hwa hwb hwd ↦ sub_eq_zero.mpr (hd w hwa hwb hwd)) hz

/-- **Phragmén–Lindelöf principle** on a lower vertical half-strip
`U = {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}`, with a `=O` double-exponential growth
assumption as `z.im → -∞`. Deduced from `PhragmenLindelof.vertical_half_strip_upper_of_isBigO` by
reflection `z ↦ -z`. -/
theorem vertical_half_strip_lower_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d M : ℝ} (hab : a < b)
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d})
    (hB : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atBot ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hbound_a : ∀ z : ℂ, z.re = a → z.im ≤ d → ‖f z‖ ≤ M)
    (hbound_b : ∀ z : ℂ, z.re = b → z.im ≤ d → ‖f z‖ ≤ M)
    (hbound_d : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → ‖f z‖ ≤ M) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im ≤ d → ‖f z‖ ≤ M := by
  intro z hza hzb hzd
  have H : MapsTo Neg.neg {w : ℂ | -b < w.re ∧ w.re < -a ∧ -d < w.im}
      {w : ℂ | a < w.re ∧ w.re < b ∧ w.im < d} := fun w hw ↦ by
    simp only [mem_ofPred_eq, neg_re, neg_im]
    exact ⟨by linarith [hw.2.1], by linarith [hw.1], by linarith [hw.2.2]⟩
  have hcomp : DiffContOnCl ℂ (fun w ↦ f (-w)) {w : ℂ | -b < w.re ∧ w.re < -a ∧ -d < w.im} :=
    hfd.comp differentiable_neg.diffContOnCl H
  rcases hB with ⟨c, hc, B, hO⟩
  have hc' : c < π / (-a - -b) := by simpa only [sub_neg_eq_add, neg_add_eq_sub] using hc
  have htend :
      Tendsto Neg.neg (comap im atTop ⊓ 𝓟 {w : ℂ | -b < w.re ∧ w.re < -a ∧ -d < w.im})
        (comap im atBot ⊓ 𝓟 {w : ℂ | a < w.re ∧ w.re < b ∧ w.im < d}) := by
    refine (tendsto_comap_iff.mpr ?_).inf H.tendsto
    simpa only [Function.comp_def, neg_im] using tendsto_neg_atTop_atBot.comp tendsto_comap
  have hO' :
      (fun w ↦ f (-w)) =O[comap im atTop ⊓ 𝓟 {w : ℂ | -b < w.re ∧ w.re < -a ∧ -d < w.im}]
        fun w ↦ Real.exp (B * Real.exp (c * |w.im|)) := by
    simpa only [Function.comp_def, neg_im, abs_neg] using hO.comp_tendsto htend
  have h_upper :=
    vertical_half_strip_upper_of_isBigO (f := fun w ↦ f (-w)) (a := -b) (b := -a) (d := -d)
      (neg_lt_neg hab) hcomp ⟨c, hc', B, hO'⟩
      (fun w hwb hwd ↦ hbound_b (-w) (by simp [hwb]) (by simp; linarith))
      (fun w hwa hwd ↦ hbound_a (-w) (by simp [hwa]) (by simp; linarith))
      (fun w hwb hwa hwd ↦ hbound_d (-w) (by simp; linarith) (by simp; linarith) (by simp [hwd]))
      (-z) (by simp [hzb]) (by simp [hza]) (by simp [hzd])
  simpa only [neg_neg] using h_upper

/-- **Phragmén–Lindelöf principle** on a lower vertical half-strip
`U = {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}` with explicit double-exponential growth bound
`‖f z‖ ≤ A * Real.exp (B * Real.exp (K * |z.im|))` for some `K < π / (b - a)`.

Deduced from `PhragmenLindelof.vertical_half_strip_upper` by reflection `z ↦ -z`. -/
theorem vertical_half_strip_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d M K A B : ℝ} (hab : a < b) (hK : K < π / (b - a))
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d})
    (hbound_a : ∀ z : ℂ, z.re = a → z.im ≤ d → ‖f z‖ ≤ M)
    (hbound_b : ∀ z : ℂ, z.re = b → z.im ≤ d → ‖f z‖ ≤ M)
    (hbound_d : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → ‖f z‖ ≤ M)
    (hgrowth : ∀ z : ℂ, a < z.re → z.re < b → z.im < d →
      ‖f z‖ ≤ A * Real.exp (B * Real.exp (K * |z.im|))) :
    ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im ≤ d → ‖f z‖ ≤ M := by
  refine vertical_half_strip_lower_of_isBigO hab hfd ⟨K, hK, B, ?_⟩ hbound_a hbound_b hbound_d
  refine IsBigO.of_bound |A| ?_
  refine eventually_inf_principal.mpr <| Eventually.of_forall fun z hz ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (hgrowth z hz.1 hz.2.1 hz.2.2).trans <|
    mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le

/-- **Phragmén–Lindelöf vanishing principle** on a closed lower vertical half-strip. -/
theorem eq_zero_on_vertical_half_strip_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {a b d : ℝ} (hab : a < b)
    (hfd : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d})
    (hB : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atBot ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → z.im ≤ d → f z = 0)
    (hb : ∀ z : ℂ, z.re = b → z.im ≤ d → f z = 0)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → f z = 0) :
    EqOn f 0 {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im ≤ d} := fun z hz ↦
  norm_le_zero_iff.mp <|
    vertical_half_strip_lower_of_isBigO hab hfd hB
      (fun w hwa hwd ↦ (ha w hwa hwd).symm ▸ norm_zero.le)
      (fun w hwb hwd ↦ (hb w hwb hwd).symm ▸ norm_zero.le)
      (fun w hwa hwb hwd ↦ (hd w hwa hwb hwd).symm ▸ norm_zero.le) z hz.1 hz.2.1 hz.2.2

/-- **Phragmén–Lindelöf uniqueness principle** on a closed lower vertical half-strip. -/
theorem eqOn_vertical_half_strip_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {a b d : ℝ} (hab : a < b)
    (hdf : DiffContOnCl ℂ f {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d})
    (hBf : ∃ c < π / (b - a), ∃ B,
      f =O[comap im atBot ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (hdg : DiffContOnCl ℂ g {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d})
    (hBg : ∃ c < π / (b - a), ∃ B,
      g =O[comap im atBot ⊓ 𝓟 {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < d}]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)))
    (ha : ∀ z : ℂ, z.re = a → z.im ≤ d → f z = g z)
    (hb : ∀ z : ℂ, z.re = b → z.im ≤ d → f z = g z)
    (hd : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z.im = d → f z = g z) :
    EqOn f g {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ z.im ≤ d} := fun _ hz ↦
  sub_eq_zero.mp <|
    eq_zero_on_vertical_half_strip_lower hab (hdf.sub hdg) (isBigO_sub_exp_exp hBf hBg)
      (fun w hwa hwd ↦ sub_eq_zero.mpr (ha w hwa hwd))
      (fun w hwb hwd ↦ sub_eq_zero.mpr (hb w hwb hwd))
      (fun w hwa hwb hwd ↦ sub_eq_zero.mpr (hd w hwa hwb hwd)) hz

end PhragmenLindelof
