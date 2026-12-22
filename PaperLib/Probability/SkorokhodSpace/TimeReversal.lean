module

public import PaperLib.Probability.SkorokhodSpace.Cylindrical

/-!
# Left-Limit Time Reversal on Skorokhod $J_1$ Spaces

This module develops left-limit extraction and càdlàg left-limit time reversal on both the
compact-interval Skorokhod space `ProbabilityTheory.SkorokhodD01` ($\mathcal{D}[0, 1]$) and the
half-line Skorokhod space `ProbabilityTheory.SkorokhodSpace ℝ` ($D([0, \infty), \mathbb{R})$).

## Main declarations

- **Left limits on `[0, 1]`**: `SkorokhodD01.leftLim`, `SkorokhodD01.leftLim_zero`,
  `SkorokhodD01.tendsto_nhdsLT_leftLim`, `SkorokhodD01.leftLim_eq_of_tendsto_nhdsLT`,
  `SkorokhodD01.leftLim_eq_apply_of_continuousAt`, `SkorokhodD01.leftLim_const`,
  `SkorokhodD01.leftLim_ofContinuous`, `SkorokhodD01.abs_leftLim_sub_le_iSup_abs_sub`.
- **Reflected time changes**: `TimeChange01.reflect`, `TimeChange01.reflect_reflect`,
  `TimeChange01.reflect_one`, `TimeChange01.reflect_mul`, `TimeChange01.reflect_inv`,
  `timeChangeDist_reflect`.
- **Left-limit time reversal on $\mathcal{D}[0, 1]$**: `SkorokhodD01.timeReversal`,
  `SkorokhodD01.timeReversalLinearMap`, `SkorokhodD01.leftLim_timeReversal`,
  `SkorokhodD01.timeReversal_timeReversal_eq_iff`,
  `SkorokhodD01.exists_not_continuous_timeReversal_involutive`,
  `SkorokhodD01.exists_timeReversal_timeReversal_ne`, `skorokhodJ1Cost_timeReversal_reflect_le`,
  `skorokhodJ1Dist_timeReversal_le`, `lipschitzWith_timeReversal`, `continuous_timeReversal`,
  `measurable_timeReversal`, `skorokhodJ1Dist_timeReversal_eq`.
- **Half-line left limits, horizon-$T$ reversal, and bridges**: `SkorokhodSpace.leftLim`,
  `SkorokhodSpace.measurable_leftLim`, `SkorokhodSpace.timeReversalAt`,
  `SkorokhodSpace.timeReversalAtLinearMap`, `SkorokhodSpace.measurable_timeReversalAt`,
  `SkorokhodSpace.toSkorokhodD01`, `SkorokhodD01.toSkorokhodSpace`,
  `SkorokhodSpace.measurable_toSkorokhodD01`, `SkorokhodD01.continuous_toSkorokhodSpace`,
  `SkorokhodSpace.continuousAt_toSkorokhodD01_of_continuousAt`,
  `SkorokhodSpace.timeReversal_toSkorokhodD01`,
  `SkorokhodSpace.continuousAt_timeReversalAt_of_continuousAt`,
  `SkorokhodSpace.not_continuousAt_timeReversalAt_one_indicator_Ici_one`.

## References

* Benoît Henry, Sylvie Méléard, Viet Chi Tran, *Time reversal of spinal processes for linear and
  non-linear branching processes near stationarity*, arXiv:2201.05223 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

/-! ### Part 1: Left-Limit Extraction on $[0, 1]$ -/

namespace SkorokhodD01

section LeftLim

/-- The left limit $f(t-) = \lim_{s \uparrow t} f(s)$ of $f \in \mathcal{D}[0, 1]$ at
$t \in [0, 1]$, defined to equal $f(0)$ at $t = 0$. -/
noncomputable def leftLim (f : SkorokhodD01) (t : I) : ℝ :=
  Function.leftLim f t

lemma leftLim_def (f : SkorokhodD01) (t : I) : f.leftLim t = Function.leftLim f t := rfl

@[simp, grind =]
lemma leftLim_zero (f : SkorokhodD01) : f.leftLim 0 = f 0 :=
  leftLim_eq_of_isBot fun _ ↦ unitInterval.nonneg'

/-- For $t > 0$ in `[0, 1]`, $f(s)$ converges to `f.leftLim t` along `𝓝[<] t`. -/
lemma tendsto_nhdsLT_leftLim (f : SkorokhodD01) {t : I} (ht : 0 < t) :
    Tendsto f (𝓝[<] t) (𝓝 (f.leftLim t)) :=
  tendsto_leftLim_of_tendsto (f.isCadlag.exists_tendsto_nhdsLT ht)

/-- Uniqueness of the left limit on `[0, 1]`: for $t > 0$, if $f(s) \to L$ along `𝓝[<] t`, then
`f.leftLim t = L`. -/
lemma leftLim_eq_of_tendsto_nhdsLT (f : SkorokhodD01) {t : I} (ht : 0 < t) {L : ℝ}
    (hL : Tendsto f (𝓝[<] t) (𝓝 L)) : f.leftLim t = L := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto hL

/-- At any continuity point $t \in [0, 1]$ of $f \in \mathcal{D}[0, 1]$, `f.leftLim t = f t`. -/
lemma leftLim_eq_apply_of_continuousAt (f : SkorokhodD01) {t : I} (hc : ContinuousAt f t) :
    f.leftLim t = f t :=
  hc.continuousWithinAt.leftLim_eq

@[simp, grind =]
lemma leftLim_const (c : ℝ) (t : I) : (const c).leftLim t = c :=
  (const c).leftLim_eq_apply_of_continuousAt continuous_const.continuousAt

@[simp, grind =]
lemma zero_leftLim (t : I) : (0 : SkorokhodD01).leftLim t = 0 := leftLim_const 0 t

@[simp, grind =]
lemma leftLim_ofContinuous (g : C(I, ℝ)) (t : I) : (ofContinuous g).leftLim t = g t :=
  (ofContinuous g).leftLim_eq_apply_of_continuousAt g.continuous.continuousAt

lemma leftLim_add (f g : SkorokhodD01) (t : I) : (f + g).leftLim t = f.leftLim t + g.leftLim t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht; · rw [← ht]; simp
  exact (f + g).leftLim_eq_of_tendsto_nhdsLT ht
    ((f.tendsto_nhdsLT_leftLim ht).add (g.tendsto_nhdsLT_leftLim ht))

lemma leftLim_neg (f : SkorokhodD01) (t : I) : (-f).leftLim t = -f.leftLim t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht; · rw [← ht]; simp
  exact (-f).leftLim_eq_of_tendsto_nhdsLT ht (f.tendsto_nhdsLT_leftLim ht).neg

lemma leftLim_sub (f g : SkorokhodD01) (t : I) : (f - g).leftLim t = f.leftLim t - g.leftLim t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht; · rw [← ht]; simp
  exact (f - g).leftLim_eq_of_tendsto_nhdsLT ht
    ((f.tendsto_nhdsLT_leftLim ht).sub (g.tendsto_nhdsLT_leftLim ht))

lemma leftLim_smul (c : ℝ) (f : SkorokhodD01) (t : I) : (c • f).leftLim t = c * f.leftLim t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht; · rw [← ht]; simp
  exact (c • f).leftLim_eq_of_tendsto_nhdsLT ht ((f.tendsto_nhdsLT_leftLim ht).const_mul c)

/-- A uniform pointwise bound $|f(s)| \le B$ on $[0, 1]$ transfers to $|f(t-)| \le B$. -/
lemma abs_leftLim_le_of_forall {f : SkorokhodD01} {B : ℝ} (hB : ∀ s : I, |f s| ≤ B) (t : I) :
    |f.leftLim t| ≤ B := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
  · rw [← ht, leftLim_zero]; exact hB 0
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (f.tendsto_nhdsLT_leftLim ht))
      (Eventually.of_forall hB)

/-- Supremum difference bound for left limits of two paths in `SkorokhodD01`. -/
lemma abs_leftLim_sub_le_iSup_abs_sub (f g : SkorokhodD01) (t : I) :
    |f.leftLim t - g.leftLim t| ≤ ⨆ s : I, |f s - g s| := by
  rw [← leftLim_sub]
  exact abs_leftLim_le_of_forall (fun s ↦ le_ciSup (f - g).isCadlag.abs.bddAbove s) t

end LeftLim

end SkorokhodD01

/-! ### Part 2: Reflected Time Changes on $[0, 1]$ -/

namespace TimeChange01

/-- Conjugation of a time change $\lambda \in \Lambda$ by the unit-interval reflection
$\sigma(s) = 1 - s$, given by $\lambda^{\mathrm{rev}}(s) = 1 - \lambda(1 - s)$. -/
def reflect (lam : TimeChange01) : TimeChange01 where
  toHomeomorph :=
    (unitInterval.symmHomeomorph.trans lam.toHomeomorph).trans unitInterval.symmHomeomorph
  strictMono' _ _ hab :=
    unitInterval.strictAnti_symm (lam.strictMono (unitInterval.strictAnti_symm hab))

@[simp, grind =]
lemma reflect_apply (lam : TimeChange01) (s : I) : lam.reflect s = σ (lam (σ s)) := rfl

lemma coe_reflect_apply (lam : TimeChange01) (s : I) :
    (lam.reflect s : ℝ) = 1 - (lam (σ s) : ℝ) := rfl

@[simp]
lemma reflect_reflect (lam : TimeChange01) : lam.reflect.reflect = lam := by ext s; simp

@[simp]
lemma reflect_one : (1 : TimeChange01).reflect = 1 := by ext s; simp

@[simp]
lemma reflect_mul (lam mu : TimeChange01) : (lam * mu).reflect = lam.reflect * mu.reflect := by
  ext s; simp

@[simp]
lemma reflect_inv (lam : TimeChange01) : lam⁻¹.reflect = lam.reflect⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← reflect_mul, inv_mul_cancel, reflect_one]

end TimeChange01

/-- Reflection conjugation preserves the time distortion `timeChangeDist`. -/
@[simp]
lemma timeChangeDist_reflect (lam : TimeChange01) :
    timeChangeDist lam.reflect = timeChangeDist lam := by
  rw [timeChangeDist_def, timeChangeDist_def, ← unitInterval.symmHomeomorph.toEquiv.iSup_comp]
  congr 1; ext t
  change |(σ (lam (σ (σ t))) : ℝ) - (σ t : ℝ)| = |(lam t : ℝ) - (t : ℝ)|
  rw [unitInterval.symm_symm, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
    show (1 - (lam t : ℝ)) - (1 - (t : ℝ)) = -((lam t : ℝ) - (t : ℝ)) by ring, abs_neg]

/-! ### Part 3: Left-Limit Time Reversal on $\mathcal{D}[0, 1]$ -/

namespace SkorokhodD01

section TimeReversal

private lemma tendsto_leftLim_symm_nhdsGT (f : SkorokhodD01) (s : I) :
    Tendsto (fun u : I ↦ f.leftLim (σ u)) (𝓝[>] s) (𝓝 (f.leftLim (σ s))) := by
  have hcont : ContinuousWithinAt (Function.leftLim f) (Iic (σ s)) (σ s) :=
    continuousWithinAt_leftLim_Iic (f.toIsCadlag.tendsto_nhdsLT_leftLim (σ s))
  have hsymm : Tendsto (σ : I → I) (𝓝[>] s) (𝓝[≤] (σ s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((unitInterval.continuous_symm.continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hu ↦ (unitInterval.strictAnti_symm hu).le)
  exact hcont.tendsto.comp hsymm

private lemma tendsto_leftLim_symm_nhdsLT (f : SkorokhodD01) {s : I} (hs : 0 < s) :
    Tendsto (fun u : I ↦ f.leftLim (σ u)) (𝓝[<] s) (𝓝 (f (σ s))) := by
  have hs1 : σ s < 1 := by simpa using unitInterval.strictAnti_symm hs
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp (f.isCadlag.tendsto_nhdsGT hs1)
      (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun u hus hdu ↦ ?_⟩
  have hsu : σ s < σ u := unitInterval.strictAnti_symm hus
  have hu0 : 0 < σ u := lt_of_le_of_lt unitInterval.nonneg' hsu
  have hdu_symm : (σ u : ℝ) - (σ s : ℝ) < δ := by
    have h1 : (s : ℝ) - (u : ℝ) < δ := by
      rw [← abs_of_pos (sub_pos.mpr (show (u : ℝ) < (s : ℝ) from hus))]
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hdu
      exact hdu
    simpa [unitInterval.coe_symm_eq] using h1
  have hle : |f.leftLim (σ u) - f (σ s)| ≤ ε / 2 := by
    have : (𝓝[<] (σ u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu0⟩
    refine le_of_tendsto ((f.tendsto_nhdsLT_leftLim hu0).sub tendsto_const_nhds).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hsu] with v hv
    have hdv : dist v (σ s) < δ := by
      change |(v : ℝ) - (σ s : ℝ)| < δ
      rw [abs_of_pos (sub_pos.mpr (show (σ s : ℝ) < (v : ℝ) from hv.1))]
      linarith [show (v : ℝ) < (σ u : ℝ) from hv.2]
    simpa [Real.dist_eq] using (hδ_lt hv.1 hdv).le
  simpa [Real.dist_eq] using hle.trans_lt (half_lt_self hε)

/-- For any $f \in \mathcal{D}[0, 1]$, the left-limit reflected path $s \mapsto f((1 - s)-)$ is
càdlàg on $[0, 1]$. -/
lemma isCadlagOnIcc_leftLim_symm (f : SkorokhodD01) :
    IsCadlagOnIcc (fun s : I ↦ f.leftLim (σ s)) :=
  ⟨fun s _ ↦ tendsto_leftLim_symm_nhdsGT f s,
    fun s hs ↦ ⟨f (σ s), tendsto_leftLim_symm_nhdsLT f hs⟩⟩

/-- Left-limit time reversal $\mathcal{R}(f)(s) = f((1 - s)-)$ on $\mathcal{D}[0, 1]$, agreeing
with $f(0)$ at $s = 1$ and $\lim_{\varepsilon \downarrow 0} f(1 - s - \varepsilon)$ for $s < 1$. -/
noncomputable def timeReversal (f : SkorokhodD01) : SkorokhodD01 :=
  ⟨fun s : I ↦ f.leftLim (σ s), isCadlagOnIcc_leftLim_symm f⟩

lemma timeReversal_def (f : SkorokhodD01) :
    f.timeReversal = ⟨fun s : I ↦ f.leftLim (σ s), isCadlagOnIcc_leftLim_symm f⟩ := rfl

@[simp, grind =]
lemma timeReversal_apply (f : SkorokhodD01) (s : I) :
    f.timeReversal s = f.leftLim (σ s) := rfl

@[grind =]
lemma timeReversal_one (f : SkorokhodD01) : f.timeReversal 1 = f 0 := by simp

lemma timeReversal_zero_apply (f : SkorokhodD01) : f.timeReversal 0 = f.leftLim 1 := by simp

/-- For every $s < 1$ in `[0, 1]`, $f(u)$ converges to `f.timeReversal s` along `𝓝[<] (σ s)`. -/
lemma tendsto_nhdsLT_symm_timeReversal (f : SkorokhodD01) {s : I} (hs : s < 1) :
    Tendsto f (𝓝[<] (σ s)) (𝓝 (f.timeReversal s)) :=
  f.tendsto_nhdsLT_leftLim (by simpa using unitInterval.strictAnti_symm hs)

/-- For every $s < 1$ in `[0, 1]`, `f.timeReversal s` equals `limUnder (𝓝[<] (σ s)) f`. -/
lemma timeReversal_eq_limUnder_of_lt_one (f : SkorokhodD01) {s : I} (hs : s < 1) :
    f.timeReversal s = limUnder (𝓝[<] (σ s)) f := by
  have : (𝓝[<] (σ s)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, by simpa using unitInterval.strictAnti_symm hs⟩
  exact ((f.tendsto_nhdsLT_symm_timeReversal hs).limUnder_eq).symm

/-- Explicit $\varepsilon \downarrow 0$ limit characterization of `timeReversal`: for every
$s \in [0, 1)$, $\mathcal{R}(f)(s) = \lim_{\varepsilon \downarrow 0} f(1 - s - \varepsilon)$. -/
theorem tendsto_nhdsGT_zero_timeReversal (f : SkorokhodD01) {s : I} (hs : s < 1) :
    Tendsto (fun ε : ℝ ↦ f (Set.projIcc 0 1 zero_le_one (1 - (s : ℝ) - ε)))
      (𝓝[>] 0) (𝓝 (f.timeReversal s)) := by
  refine (f.tendsto_nhdsLT_symm_timeReversal hs).comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hlim : Tendsto (fun ε : ℝ ↦ Set.projIcc 0 1 zero_le_one (1 - (s : ℝ) - ε))
        (𝓝 0) (𝓝 (Set.projIcc 0 1 zero_le_one (1 - (s : ℝ) - 0))) :=
      (continuous_projIcc.comp (continuous_const.sub continuous_id)).continuousAt
    rw [sub_zero, ← unitInterval.coe_symm_eq, Set.projIcc_of_mem zero_le_one (σ s).property,
      Subtype.coe_eta] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hs1 : 0 < 1 - (s : ℝ) := sub_pos.mpr hs
    filter_upwards [Ioo_mem_nhdsGT hs1] with ε hε
    change (Set.projIcc 0 1 zero_le_one (1 - (s : ℝ) - ε) : ℝ) < (σ s : ℝ)
    have hmem : 1 - (s : ℝ) - ε ∈ I := ⟨by linarith [hε.2], by linarith [hε.1, s.property.1]⟩
    rw [congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem), unitInterval.coe_symm_eq]
    linarith [hε.1]

/-- Exact left-limit reciprocity: for every $s \in (0, 1]$, `f.timeReversal.leftLim s = f (σ s)`. -/
lemma leftLim_timeReversal (f : SkorokhodD01) {s : I} (hs : 0 < s) :
    f.timeReversal.leftLim s = f (σ s) :=
  f.timeReversal.leftLim_eq_of_tendsto_nhdsLT hs (tendsto_leftLim_symm_nhdsLT f hs)

/-- Applying `timeReversal` twice recovers $f(t)$ at every point $t \in [0, 1)$. -/
lemma timeReversal_timeReversal_of_lt_one (f : SkorokhodD01) {t : I} (ht : t < 1) :
    f.timeReversal.timeReversal t = f t := by
  have ht' : 0 < σ t := by simpa using unitInterval.strictAnti_symm ht
  rw [timeReversal_apply, leftLim_timeReversal f ht', unitInterval.symm_symm]

/-- Applying `timeReversal` twice evaluates at $t = 1$ to the left limit $f(1-)$. -/
lemma timeReversal_timeReversal_one (f : SkorokhodD01) :
    f.timeReversal.timeReversal 1 = f.leftLim 1 := by
  simp

/-- Involution criterion: $\mathcal{R}(\mathcal{R}(f)) = f$ if and only if $f$ is continuous at the
right endpoint $1$ (that is, $f(1-) = f(1)$). -/
theorem timeReversal_timeReversal_eq_iff (f : SkorokhodD01) :
    f.timeReversal.timeReversal = f ↔ f.leftLim 1 = f 1 := by
  constructor
  · intro h; simpa using congrArg (fun g : SkorokhodD01 ↦ g 1) h
  · intro h; ext t
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht
    · simpa using h
    · exact timeReversal_timeReversal_of_lt_one f ht

/-- If $f \in \mathcal{D}[0, 1]$ is continuous at $1$, then `f.timeReversal.timeReversal = f`. -/
lemma timeReversal_timeReversal_of_continuousAt_one {f : SkorokhodD01} (hf : ContinuousAt f 1) :
    f.timeReversal.timeReversal = f :=
  (timeReversal_timeReversal_eq_iff f).mpr (f.leftLim_eq_apply_of_continuousAt hf)

@[simp]
lemma timeReversal_const (c : ℝ) : (const c).timeReversal = const c := by ext s; simp

@[simp]
lemma timeReversal_zero : (0 : SkorokhodD01).timeReversal = 0 := timeReversal_const 0

@[simp]
lemma timeReversal_ofContinuous (g : C(I, ℝ)) :
    (ofContinuous g).timeReversal =
      ofContinuous (g.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩) := by ext s; simp

lemma timeReversal_timeReversal_ofContinuous (g : C(I, ℝ)) :
    (ofContinuous g).timeReversal.timeReversal = ofContinuous g :=
  timeReversal_timeReversal_of_continuousAt_one g.continuous.continuousAt

@[simp]
lemma timeReversal_add (f g : SkorokhodD01) :
    (f + g).timeReversal = f.timeReversal + g.timeReversal := by ext s; simp [leftLim_add]

@[simp]
lemma timeReversal_neg (f : SkorokhodD01) : (-f).timeReversal = -f.timeReversal := by
  ext s; simp [leftLim_neg]

@[simp]
lemma timeReversal_sub (f g : SkorokhodD01) :
    (f - g).timeReversal = f.timeReversal - g.timeReversal := by ext s; simp [leftLim_sub]

@[simp]
lemma timeReversal_smul (c : ℝ) (f : SkorokhodD01) :
    (c • f).timeReversal = c • f.timeReversal := by ext s; simp [leftLim_smul]

/-- Left-limit time reversal as a bundled $\mathbb{R}$-linear map on `SkorokhodD01`. -/
noncomputable def timeReversalLinearMap : SkorokhodD01 →ₗ[ℝ] SkorokhodD01 where
  toFun := timeReversal
  map_add' := timeReversal_add
  map_smul' := timeReversal_smul

@[simp, grind =]
lemma timeReversalLinearMap_apply (f : SkorokhodD01) :
    timeReversalLinearMap f = f.timeReversal := rfl

private lemma half_sub_inv_mem_I (n : ℕ) : (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) ∈ I :=
  ⟨by linarith [show (1 : ℝ) / ((n : ℝ) + 4) ≤ 1 / 4 by gcongr; linarith],
    by linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < (n : ℝ) + 4)]⟩

private lemma tendsto_half_sub_inv :
    Tendsto (fun n : ℕ ↦ (⟨1 / 2 - 1 / ((n : ℝ) + 4), half_sub_inv_mem_I n⟩ : I))
      atTop (𝓝 ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [tendsto_subtype_rng]
  change Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4)) atTop (𝓝 (1 / 2 : ℝ))
  have h := tendsto_const_nhds (x := (1 / 2 : ℝ)).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3))
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

/-- Nontriviality witness for `timeReversal` on discontinuous paths: the indicator
$\mathbf{1}_{[1/2, 1]} \in \mathcal{D}[0, 1]$ is discontinuous, has discontinuous time reversal
$\mathbf{1}_{[0, 1/2)}$, and is fixed by $\mathcal{R}^2$. -/
theorem exists_not_continuous_timeReversal_involutive :
    ∃ f : SkorokhodD01, ¬ Continuous f ∧ ¬ Continuous f.timeReversal ∧
      f.timeReversal.timeReversal = f := by
  let f : SkorokhodD01 :=
    ⟨fun t : I ↦ if (1 / 2 : ℝ) ≤ t.val then 1 else 0, isCadlagOnIcc_indicator_Ici_half⟩
  let t0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hf_not : ¬ Continuous f := by
    intro hc
    have hval := (hc.continuousAt (x := t0)).tendsto.comp tendsto_half_sub_inv
    have hconst : (fun n : ℕ ↦ f ⟨1 / 2 - 1 / ((n : ℝ) + 4), half_sub_inv_mem_I n⟩) =
        fun _ ↦ 0 := funext fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hlt : (1 / 2 : ℝ) - 1 / ((n : ℝ) + 4) < 1 / 2 := sub_lt_self _ (div_pos zero_lt_one hpos)
      change (if (1 / 2 : ℝ) ≤ 1 / 2 - 1 / ((n : ℝ) + 4) then (1 : ℝ) else 0) = 0
      split_ifs <;> linarith
    have ft0 : f t0 = 1 := by change (if (1 / 2 : ℝ) ≤ 1 / 2 then (1 : ℝ) else 0) = 1; norm_num
    rw [Function.comp_def, hconst, ft0] at hval
    exact one_ne_zero (tendsto_nhds_unique hval tendsto_const_nhds)
  have hf_inv : f.timeReversal.timeReversal = f := by
    refine (timeReversal_timeReversal_eq_iff f).mpr ?_
    refine f.leftLim_eq_of_tendsto_nhdsLT (by norm_num) (tendsto_const_nhds.congr' ?_)
    have hopen : IsOpen {s : I | (1 / 2 : ℝ) < s.val} :=
      isOpen_lt continuous_const continuous_subtypeVal
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by norm_num))] with s hs
    change (if (1 / 2 : ℝ) ≤ (1 : I).val then (1 : ℝ) else 0) =
      if (1 / 2 : ℝ) ≤ s.val then 1 else 0
    have hs' : (1 / 2 : ℝ) < s.val := hs
    split_ifs <;> first | rfl | exfalso; linarith [show (1 / 2 : ℝ) ≤ (1 : I).val by norm_num]
  have hrev_not : ¬ Continuous f.timeReversal := by
    intro hcr
    have h0 : (0 : I) < t0 := by rw [← Subtype.coe_lt_coe]; norm_num [t0]
    have hleft_t0 : f.leftLim t0 = 0 := by
      refine f.leftLim_eq_of_tendsto_nhdsLT h0 (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hslt : (s : ℝ) < 1 / 2 := hs
      change (0 : ℝ) = if (1 / 2 : ℝ) ≤ s.val then 1 else 0
      split_ifs <;> first | rfl | linarith
    have hrev_t0 : f.timeReversal t0 = 0 := by
      rw [timeReversal_apply, show σ t0 = t0 from Subtype.ext (by norm_num [t0]), hleft_t0]
    have hval := (hcr.continuousAt (x := t0)).tendsto.comp tendsto_half_sub_inv
    have hconst : (fun n : ℕ ↦
        f.timeReversal ⟨1 / 2 - 1 / ((n : ℝ) + 4), half_sub_inv_mem_I n⟩) = fun _ ↦ 1 := by
      ext n
      let s : I := ⟨1 / 2 - 1 / ((n : ℝ) + 4), half_sub_inv_mem_I n⟩
      have hs_gt : (1 / 2 : ℝ) < (σ s : ℝ) := by
        simp only [unitInterval.coe_symm_eq, s]
        linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
      have hs_pos : 0 < σ s := by rw [← Subtype.coe_lt_coe]; change (0 : ℝ) < (σ s : ℝ); linarith
      refine f.leftLim_eq_of_tendsto_nhdsLT hs_pos (tendsto_const_nhds.congr' ?_)
      have hopen : IsOpen {u : I | (1 / 2 : ℝ) < u.val} :=
        isOpen_lt continuous_const continuous_subtypeVal
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hs_gt)] with u hu
      have hu' : (1 / 2 : ℝ) < u.val := hu
      change (1 : ℝ) = if (1 / 2 : ℝ) ≤ u.val then 1 else 0
      split_ifs <;> first | rfl | linarith
    rw [Function.comp_def, hconst, hrev_t0] at hval
    exact zero_ne_one (tendsto_nhds_unique hval tendsto_const_nhds)
  exact ⟨f, hf_not, hrev_not, hf_inv⟩

private lemma isCadlagOnIcc_indicator_singleton_one :
    IsCadlagOnIcc (fun t : I ↦ if t = 1 then (1 : ℝ) else 0) := by
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · have hopen : IsOpen {s : I | s < 1} := isOpen_lt continuous_id continuous_const
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht)] with s hs
    simp [ne_of_lt ht, ne_of_lt hs]
  · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hlt : s < 1 := lt_of_lt_of_le hs unitInterval.le_one'
    simp [ne_of_lt hlt]

/-- Boundary-jump witness: for $f = \mathbf{1}_{\{1\}} \in \mathcal{D}[0, 1]$,
$f(1-) = 0 \neq 1 = f(1)$, so $\mathcal{R}(\mathcal{R}(f)) \neq f$. -/
theorem exists_timeReversal_timeReversal_ne :
    ∃ f : SkorokhodD01, f.timeReversal.timeReversal ≠ f := by
  let f : SkorokhodD01 :=
    ⟨fun t : I ↦ if t = 1 then (1 : ℝ) else 0, isCadlagOnIcc_indicator_singleton_one⟩
  refine ⟨f, fun h ↦ ?_⟩
  have h1 := (timeReversal_timeReversal_eq_iff f).mp h
  have hleft : f.leftLim 1 = 0 := by
    refine f.leftLim_eq_of_tendsto_nhdsLT zero_lt_one (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := ne_of_lt hs
    simp [f, hs']
  have hf1 : f 1 = 1 := by simp [f]
  linarith

end TimeReversal

end SkorokhodD01

section LipschitzAndMeasurable

open SkorokhodD01

/-- Cost contraction under reflected time changes:
`skorokhodJ1Cost f.timeReversal g.timeReversal lam.reflect ≤ skorokhodJ1Cost f g lam`. -/
lemma skorokhodJ1Cost_timeReversal_reflect_le (f g : SkorokhodD01) (lam : TimeChange01) :
    skorokhodJ1Cost f.timeReversal g.timeReversal lam.reflect ≤ skorokhodJ1Cost f g lam := by
  rw [skorokhodJ1Cost_def, skorokhodJ1Cost_def, timeChangeDist_reflect]
  refine max_le (le_max_left _ _) (le_trans (ciSup_le fun s ↦ ?_) (le_max_right _ _))
  let u : I := σ s
  have hrew : |f.timeReversal (lam.reflect s) - g.timeReversal s| =
      |f.leftLim (lam u) - g.leftLim u| := by simp [u]
  rw [hrew]
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := u)) with hu | hu
  · rw [← hu, lam.map_zero, leftLim_zero, leftLim_zero]
    simpa using le_ciSup (f.bddAbove_range_abs_sub_comp g lam) 0
  · have hlam_pos : 0 < lam u := by simpa using lam.strictMono hu
    have h_tendsto : Tendsto (fun v : I ↦ |f (lam v) - g v|) (𝓝[<] u)
        (𝓝 |f.leftLim (lam u) - g.leftLim u|) :=
      (((f.tendsto_nhdsLT_leftLim hlam_pos).comp (lam.tendsto_nhdsLT u)).sub
        (g.tendsto_nhdsLT_leftLim hu)).abs
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
    exact le_of_tendsto h_tendsto
      (Eventually.of_forall fun v ↦ le_ciSup (f.bddAbove_range_abs_sub_comp g lam) v)

/-- Left-limit time reversal is 1-Lipschitz with respect to `skorokhodJ1Dist`:
`d_{J_1}(\mathcal{R}(f), \mathcal{R}(g)) \le d_{J_1}(f, g)`. -/
theorem skorokhodJ1Dist_timeReversal_le (f g : SkorokhodD01) :
    skorokhodJ1Dist f.timeReversal g.timeReversal ≤ skorokhodJ1Dist f g :=
  le_ciInf fun lam ↦
    (skorokhodJ1Dist_le_cost f.timeReversal g.timeReversal lam.reflect).trans
      (skorokhodJ1Cost_timeReversal_reflect_le f g lam)

/-- Left-limit time reversal is 1-Lipschitz on `(SkorokhodD01, d_{J_1})`. -/
theorem lipschitzWith_timeReversal : LipschitzWith 1 timeReversal :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    simpa [SkorokhodD01.dist_eq] using skorokhodJ1Dist_timeReversal_le f g

/-- Left-limit time reversal is continuous on `(SkorokhodD01, d_{J_1})`. -/
@[continuity, fun_prop]
theorem continuous_timeReversal : Continuous timeReversal :=
  lipschitzWith_timeReversal.continuous

/-- Left-limit time reversal is Borel measurable on `SkorokhodD01`. -/
@[fun_prop]
theorem measurable_timeReversal : Measurable timeReversal :=
  continuous_timeReversal.measurable

/-- Left-limit time reversal is an exact $J_1$-isometry on the subspace of paths continuous at
$t = 1$. -/
theorem skorokhodJ1Dist_timeReversal_eq {f g : SkorokhodD01}
    (hf : f.leftLim 1 = f 1) (hg : g.leftLim 1 = g 1) :
    skorokhodJ1Dist f.timeReversal g.timeReversal = skorokhodJ1Dist f g := by
  refine le_antisymm (skorokhodJ1Dist_timeReversal_le f g) ?_
  have hback := skorokhodJ1Dist_timeReversal_le f.timeReversal g.timeReversal
  rwa [(timeReversal_timeReversal_eq_iff f).mpr hf,
    (timeReversal_timeReversal_eq_iff g).mpr hg] at hback

end LipschitzAndMeasurable

/-! ### Part 4: Half-Line Left Limits, Horizon-$T$ Time Reversal, and Finite-Horizon Bridges -/

namespace SkorokhodSpace

section HalfLineLeftLim

/-- The left limit $x(t-) = \lim_{s \uparrow t} x(s)$ of a càdlàg path `x : SkorokhodSpace E` at
$t \in \mathbb{R}_{\ge 0}$, equal to $x(0)$ at $t = 0$. -/
noncomputable def leftLim {E : Type*} [TopologicalSpace E] (x : SkorokhodSpace E) (t : ℝ≥0) : E :=
  Function.leftLim x t

lemma leftLim_def {E : Type*} [TopologicalSpace E] (x : SkorokhodSpace E) (t : ℝ≥0) :
    x.leftLim t = Function.leftLim x t := rfl

@[simp, grind =]
lemma leftLim_zero {E : Type*} [TopologicalSpace E] (x : SkorokhodSpace E) :
    x.leftLim 0 = x 0 := leftLim_eq_of_isBot isBot_bot

/-- For $t > 0$ in $\mathbb{R}_{\ge 0}$, $x(s)$ converges to `x.leftLim t` along `𝓝[<] t`. -/
lemma tendsto_nhdsLT_leftLim {E : Type*} [TopologicalSpace E] (x : SkorokhodSpace E)
    {t : ℝ≥0} (ht : 0 < t) : Tendsto x (𝓝[<] t) (𝓝 (x.leftLim t)) := by
  let _ := ht; exact x.isCadlag.tendsto_nhdsLT_leftLim t

/-- Uniqueness of the left limit on $\mathbb{R}_{\ge 0}$: for $t > 0$, if $x(s) \to L$ along
`𝓝[<] t`, then `x.leftLim t = L`. -/
lemma leftLim_eq_of_tendsto_nhdsLT {E : Type*} [TopologicalSpace E] [T2Space E]
    (x : SkorokhodSpace E) {t : ℝ≥0} (ht : 0 < t) {L : E} (hL : Tendsto x (𝓝[<] t) (𝓝 L)) :
    x.leftLim t = L := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto hL

/-- At any continuity point $t \in \mathbb{R}_{\ge 0}$ of `x : SkorokhodSpace E`,
`x.leftLim t = x t`. -/
lemma leftLim_eq_apply_of_continuousAt {E : Type*} [TopologicalSpace E] [T2Space E]
    (x : SkorokhodSpace E) {t : ℝ≥0} (hc : ContinuousAt x t) : x.leftLim t = x t :=
  hc.continuousWithinAt.leftLim_eq

@[simp, grind =]
lemma leftLim_const {E : Type*} [TopologicalSpace E] [T2Space E] (c : E) (t : ℝ≥0) :
    (const c).leftLim t = c :=
  (const c).leftLim_eq_apply_of_continuousAt continuous_const.continuousAt

@[simp, grind =]
lemma leftLim_ofContinuous {E : Type*} [TopologicalSpace E] [T2Space E]
    (g : C(ℝ≥0, E)) (t : ℝ≥0) : (ofContinuous g).leftLim t = g t :=
  (ofContinuous g).leftLim_eq_apply_of_continuousAt g.continuous.continuousAt

lemma leftLim_add {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] (x y : SkorokhodSpace E) (t : ℝ≥0) :
    (x + y).leftLim t = x.leftLim t + y.leftLim t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht; · simp
  exact (x + y).leftLim_eq_of_tendsto_nhdsLT ht
    ((x.tendsto_nhdsLT_leftLim ht).add (y.tendsto_nhdsLT_leftLim ht))

lemma leftLim_neg {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] (x : SkorokhodSpace E) (t : ℝ≥0) :
    (-x).leftLim t = -x.leftLim t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht; · simp
  exact (-x).leftLim_eq_of_tendsto_nhdsLT ht (x.tendsto_nhdsLT_leftLim ht).neg

lemma leftLim_sub {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    [IsTopologicalAddGroup E] (x y : SkorokhodSpace E) (t : ℝ≥0) :
    (x - y).leftLim t = x.leftLim t - y.leftLim t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht; · simp
  exact (x - y).leftLim_eq_of_tendsto_nhdsLT ht
    ((x.tendsto_nhdsLT_leftLim ht).sub (y.tendsto_nhdsLT_leftLim ht))

lemma leftLim_smul {R E : Type*} [SMul R E] [TopologicalSpace E] [T2Space E]
    [ContinuousConstSMul R E] (c : R) (x : SkorokhodSpace E) (t : ℝ≥0) :
    (c • x).leftLim t = c • x.leftLim t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht; · simp
  exact (c • x).leftLim_eq_of_tendsto_nhdsLT ht ((x.tendsto_nhdsLT_leftLim ht).const_smul c)

/-- For every fixed time $t \in \mathbb{R}_{\ge 0}$, the left-limit functional $x \mapsto x(t-)$
is Borel measurable on `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem measurable_leftLim (t : ℝ≥0) :
    Measurable (fun x : SkorokhodSpace ℝ ↦ x.leftLim t) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simpa using measurable_eval (0 : ℝ≥0)
  · let seq : ℕ → ℝ≥0 := fun n ↦ t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
    have hseq_lt : ∀ n : ℕ, seq n < t := fun n ↦ by
      simpa [seq] using mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _)) ht
    have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
        ext n; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [heq]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hseq_tendsto : Tendsto seq atTop (𝓝[<] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hseq_lt)
      rw [← NNReal.tendsto_coe]; simpa [seq] using tendsto_const_nhds.mul hratio
    refine measurable_of_tendsto_metrizable (fun n ↦ measurable_eval (seq n)) ?_
    rw [tendsto_pi_nhds]; exact fun x ↦ (x.tendsto_nhdsLT_leftLim ht).comp hseq_tendsto

end HalfLineLeftLim

section HorizonTimeReversal

private lemma tendsto_leftLim_tsub_nhdsLT (x : SkorokhodSpace ℝ) {T s : ℝ≥0}
    (hsT : s ≤ T) :
    Tendsto (fun u : ℝ≥0 ↦ x.leftLim (T - u)) (𝓝[<] s) (𝓝 (x (T - s))) := by
  have hright := x.isRightContinuous (T - s)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp hright (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ, hδ, fun u hus hdu ↦ ?_⟩
  have huT : u < T := lt_of_lt_of_le hus hsT
  have hlt_sub : T - s < T - u := tsub_lt_tsub_left_of_le hsT hus
  have hpos_sub : 0 < T - u := lt_of_le_of_lt zero_le hlt_sub
  have hle : |x.leftLim (T - u) - x (T - s)| ≤ ε / 2 := by
    have : (𝓝[<] (T - u)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos_sub⟩
    refine le_of_tendsto ((x.tendsto_nhdsLT_leftLim hpos_sub).sub tendsto_const_nhds).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hlt_sub] with v hv
    have hdv : dist v (T - s) < δ := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv.1))]
      have h1 : (s : ℝ) - (u : ℝ) < δ := by
        rw [← abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hus))]
        simpa [NNReal.dist_eq, abs_sub_comm] using hdu
      have h2 : (v : ℝ) < (T : ℝ) - (u : ℝ) := by
        simpa [NNReal.coe_sub huT.le] using NNReal.coe_lt_coe.mpr hv.2
      rw [NNReal.coe_sub hsT]; linarith
    simpa [Real.dist_eq] using (hδ_lt hv.1 hdv).le
  simpa [Real.dist_eq] using hle.trans_lt (half_lt_self hε)

/-- For any $T \in \mathbb{R}_{\ge 0}$ and $x \in D([0, \infty), \mathbb{R})$, the horizon-$T$
left-limit time reversal $s \mapsto \mathbf{1}_{s < T} x((T - s)-) + \mathbf{1}_{s \ge T} x(0)$
is càdlàg on $\mathbb{R}_{\ge 0}$. -/
lemma isCadlag_timeReversalAt (T : ℝ≥0) (x : SkorokhodSpace ℝ) :
    IsCadlag (fun s : ℝ≥0 ↦ if s < T then x.leftLim (T - s) else x 0) where
  isRightContinuous s := by
    by_cases hs : s < T
    · have hcont : ContinuousWithinAt (Function.leftLim x) (Iic (T - s)) (T - s) :=
        continuousWithinAt_leftLim_Iic (x.isCadlag.tendsto_nhdsLT_leftLim (T - s))
      have hsub : Tendsto (fun u : ℝ≥0 ↦ T - u) (𝓝[>] s) (𝓝[≤] (T - s)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_const.sub continuous_id).continuousAt (x := s)).tendsto.mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hu ↦
            tsub_le_tsub_left (le_of_lt (show s < _ from hu)) T)
      rw [ContinuousWithinAt]; split_ifs
      refine (hcont.tendsto.comp hsub).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hs] with u hu; simp [hu.2, leftLim_def]
    · rw [ContinuousWithinAt]; split_ifs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      split_ifs with h
      · exact absurd h (not_lt.mpr ((not_lt.mp hs).trans (le_of_lt hu)))
      · rfl
  tendsto_nhdsLT s := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | _
    · exact ⟨x 0, by
        rw [show Iio (0 : ℝ≥0) = ∅ by ext u; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · rcases le_or_gt s T with hsT | hTs
      · refine ⟨x (T - s), (tendsto_leftLim_tsub_nhdsLT x hsT).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        split_ifs with h <;> first | rfl | exact absurd (lt_of_lt_of_le hu hsT) h
      · refine ⟨x 0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hTs] with u hu; simp [not_lt.mpr hu.1.le]

/-- Horizon-$T$ left-limit time reversal on `SkorokhodSpace ℝ`:
`timeReversalAt T x s = x.leftLim (T - s)` for $s < T$, and `x 0` for $T \le s$. -/
noncomputable def timeReversalAt (T : ℝ≥0) (x : SkorokhodSpace ℝ) : SkorokhodSpace ℝ :=
  ⟨fun s : ℝ≥0 ↦ if s < T then x.leftLim (T - s) else x 0, isCadlag_timeReversalAt T x⟩

lemma timeReversalAt_def (T : ℝ≥0) (x : SkorokhodSpace ℝ) :
    timeReversalAt T x =
      ⟨fun s : ℝ≥0 ↦ if s < T then x.leftLim (T - s) else x 0, isCadlag_timeReversalAt T x⟩ := rfl

@[simp, grind =]
lemma timeReversalAt_apply (T : ℝ≥0) (x : SkorokhodSpace ℝ) (s : ℝ≥0) :
    timeReversalAt T x s = if s < T then x.leftLim (T - s) else x 0 := rfl

lemma timeReversalAt_apply_of_lt {T : ℝ≥0} (x : SkorokhodSpace ℝ) {s : ℝ≥0} (hs : s < T) :
    timeReversalAt T x s = x.leftLim (T - s) := by simp [hs]

lemma timeReversalAt_apply_of_le {T : ℝ≥0} (x : SkorokhodSpace ℝ) {s : ℝ≥0} (hs : T ≤ s) :
    timeReversalAt T x s = x 0 := by simp [not_lt.mpr hs]

@[simp]
lemma timeReversalAt_zero (x : SkorokhodSpace ℝ) : timeReversalAt 0 x = const (x 0) := by
  ext s; simp

@[simp]
lemma timeReversalAt_const (T : ℝ≥0) (c : ℝ) : timeReversalAt T (const c) = const c := by
  ext s; simp only [timeReversalAt_apply, const_apply]; split_ifs <;> simp

@[simp]
lemma timeReversalAt_zero_path (T : ℝ≥0) : timeReversalAt T (0 : SkorokhodSpace ℝ) = 0 :=
  timeReversalAt_const T 0

@[simp]
lemma timeReversalAt_add (T : ℝ≥0) (x y : SkorokhodSpace ℝ) :
    timeReversalAt T (x + y) = timeReversalAt T x + timeReversalAt T y := by
  ext s; simp only [timeReversalAt_apply, add_apply]; split_ifs <;> simp [leftLim_add]

@[simp]
lemma timeReversalAt_neg (T : ℝ≥0) (x : SkorokhodSpace ℝ) :
    timeReversalAt T (-x) = -timeReversalAt T x := by
  ext s; simp only [timeReversalAt_apply, neg_apply]; split_ifs <;> simp [leftLim_neg]

@[simp]
lemma timeReversalAt_sub (T : ℝ≥0) (x y : SkorokhodSpace ℝ) :
    timeReversalAt T (x - y) = timeReversalAt T x - timeReversalAt T y := by
  ext s; simp only [timeReversalAt_apply, sub_apply]; split_ifs <;> simp [leftLim_sub]

@[simp]
lemma timeReversalAt_smul (T : ℝ≥0) (c : ℝ) (x : SkorokhodSpace ℝ) :
    timeReversalAt T (c • x) = c • timeReversalAt T x := by
  ext s; simp only [timeReversalAt_apply, smul_apply]
  split_ifs <;> simp [leftLim_smul, smul_eq_mul]

/-- Horizon-$T$ left-limit time reversal as a bundled $\mathbb{R}$-linear map on
`SkorokhodSpace ℝ`. -/
noncomputable def timeReversalAtLinearMap (T : ℝ≥0) : SkorokhodSpace ℝ →ₗ[ℝ] SkorokhodSpace ℝ where
  toFun := timeReversalAt T
  map_add' := timeReversalAt_add T
  map_smul' := timeReversalAt_smul T

@[simp, grind =]
lemma timeReversalAtLinearMap_apply (T : ℝ≥0) (x : SkorokhodSpace ℝ) :
    timeReversalAtLinearMap T x = timeReversalAt T x := rfl

/-- For every horizon $T \ge 0$, `timeReversalAt T` is Borel measurable on `SkorokhodSpace ℝ`. -/
@[fun_prop]
theorem measurable_timeReversalAt (T : ℝ≥0) : Measurable (timeReversalAt T) := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    rw [show instMeasurableSpace = cylindricalMeasurableSpace from
      instMeasurableSpace_eq_cylindricalMeasurableSpace, cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun x : SkorokhodSpace ℝ ↦ timeReversalAt T x s)
  by_cases hs : s < T
  · simpa only [timeReversalAt_apply_of_lt _ hs] using measurable_leftLim (T - s)
  · simpa only [timeReversalAt_apply_of_le _ (not_lt.mp hs)] using measurable_eval (0 : ℝ≥0)

/-- Exact left-limit reciprocity for `timeReversalAt T` on `(0, T]`. -/
lemma leftLim_timeReversalAt_of_le {T : ℝ≥0} (x : SkorokhodSpace ℝ) {s : ℝ≥0}
    (hs0 : 0 < s) (hsT : s ≤ T) :
    (timeReversalAt T x).leftLim s = x (T - s) := by
  refine (timeReversalAt T x).leftLim_eq_of_tendsto_nhdsLT hs0
    ((tendsto_leftLim_tsub_nhdsLT x hsT).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [timeReversalAt_apply_of_lt _ (lt_of_lt_of_le hu hsT)]

lemma timeReversalAt_timeReversalAt_of_lt {T : ℝ≥0} (x : SkorokhodSpace ℝ) {t : ℝ≥0}
    (ht : t < T) :
    timeReversalAt T (timeReversalAt T x) t = x t := by
  have hpos : 0 < T - t := tsub_pos_of_lt ht
  rw [timeReversalAt_apply_of_lt _ ht, leftLim_timeReversalAt_of_le x hpos tsub_le_self,
    tsub_tsub_cancel_of_le ht.le]

lemma timeReversalAt_timeReversalAt_of_le {T : ℝ≥0} (x : SkorokhodSpace ℝ) {t : ℝ≥0}
    (ht : T ≤ t) :
    timeReversalAt T (timeReversalAt T x) t = x.leftLim T := by
  rw [timeReversalAt_apply_of_le _ ht]
  by_cases hT : T = 0
  · subst hT; simp
  · rw [timeReversalAt_apply_of_lt _ (pos_iff_ne_zero.mpr hT), tsub_zero]

end HorizonTimeReversal

section FiniteHorizonBridge

private lemma coe_toNNReal_mul {u : ℝ} (hu : 0 ≤ u) (T : ℝ≥0) :
    (Real.toNNReal (u * (T : ℝ)) : ℝ) = u * (T : ℝ) :=
  Real.coe_toNNReal _ (mul_nonneg hu (NNReal.coe_nonneg T))

private lemma toNNReal_mul_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (T : ℝ≥0) :
    Real.toNNReal (u * (T : ℝ)) ≤ T := by
  rw [← NNReal.coe_le_coe, coe_toNNReal_mul hu0]
  exact mul_le_of_le_one_left (NNReal.coe_nonneg T) hu1

private lemma coe_projIcc_of_mem {x : ℝ} (hx : x ∈ I) :
    (Set.projIcc 0 1 zero_le_one x : ℝ) = x :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hx)

private lemma projIcc_eq_one_of_div_le {t T : ℝ≥0} (hT : 0 < T) (hge : T ≤ t) :
    Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ)) = 1 :=
  Set.projIcc_of_right_le zero_le_one
    ((one_le_div (show (0 : ℝ) < (T : ℝ) from hT)).mpr (NNReal.coe_le_coe.mpr hge))

/-- For any $T > 0$ and $x \in D([0, \infty), \mathbb{R})$, the rescaled restriction
$u \mapsto x(u T)$ is càdlàg on $[0, 1]$. -/
lemma isCadlagOnIcc_toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T) (x : SkorokhodSpace ℝ) :
    IsCadlagOnIcc (fun u : I ↦ x (Real.toNNReal (u.val * (T : ℝ)))) := by
  let φ : I → ℝ≥0 := fun u ↦ Real.toNNReal (u.val * (T : ℝ))
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_mono : StrictMono φ := fun u v huv ↦ by
    dsimp only [φ]
    rw [← NNReal.coe_lt_coe, coe_toNNReal_mul u.property.1, coe_toNNReal_mul v.property.1]
    exact mul_lt_mul_of_pos_right huv hT
  refine ⟨fun u _ ↦ ?_, fun u hu ↦ ?_⟩
  · refine (x.isRightContinuous (φ u)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hφ_cont.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv; exact hφ_mono hv
  · have hpos : 0 < φ u := by
      dsimp only [φ]
      rw [← NNReal.coe_lt_coe, NNReal.coe_zero, coe_toNNReal_mul u.property.1]
      exact mul_pos hu hT
    refine ⟨x.leftLim (φ u), (x.tendsto_nhdsLT_leftLim hpos).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hφ_cont.continuousAt (x := u)).tendsto.mono_left nhdsWithin_le_nhds) ?_)⟩
    filter_upwards [self_mem_nhdsWithin] with v hv; exact hφ_mono hv

/-- Finite-horizon restriction map $D([0, \infty), \mathbb{R}) \to \mathcal{D}[0, 1]$ at scale
$T > 0$, given by $u \mapsto x(u T)$. -/
noncomputable def toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T) (x : SkorokhodSpace ℝ) : SkorokhodD01 :=
  ⟨fun u : I ↦ x (Real.toNNReal (u.val * (T : ℝ))), isCadlagOnIcc_toSkorokhodD01 T hT x⟩

@[simp, grind =]
lemma toSkorokhodD01_apply (T : ℝ≥0) (hT : 0 < T) (x : SkorokhodSpace ℝ) (u : I) :
    x.toSkorokhodD01 T hT u = x (Real.toNNReal (u.val * (T : ℝ))) := rfl

/-- Borel measurability of the finite-horizon restriction map `toSkorokhodD01 T hT`. -/
@[fun_prop]
theorem measurable_toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T) :
    Measurable (toSkorokhodD01 T hT) := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    rw [show SkorokhodD01.instMeasurableSpace = SkorokhodD01.cylindricalMeasurableSpace from
      SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodD01.cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun u ↦ ?_
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact measurable_eval (Real.toNNReal (u.val * (T : ℝ)))

/-- For any $T > 0$ and $f \in \mathcal{D}[0, 1]$, the clamped extension
$t \mapsto f(\min(t / T, 1))$ is càdlàg on $\mathbb{R}_{\ge 0}$. -/
lemma isCadlag_toSkorokhodSpace (T : ℝ≥0) (hT : 0 < T) (f : SkorokhodD01) :
    IsCadlag (fun t : ℝ≥0 ↦ f (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ)))) where
  isRightContinuous t := by
    by_cases ht : t < T
    · have ht_div : (t : ℝ) / (T : ℝ) < 1 := (div_lt_one hT).mpr ht
      have ht_mem : (t : ℝ) / (T : ℝ) ∈ I := ⟨div_nonneg t.val_nonneg T.val_nonneg, ht_div.le⟩
      let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))
      have hu_coe : (u : ℝ) = (t : ℝ) / (T : ℝ) := coe_projIcc_of_mem ht_mem
      have hu_lt : u < 1 := by rw [← Subtype.coe_lt_coe, hu_coe]; exact ht_div
      refine (f.isCadlag.tendsto_nhdsGT hu_lt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_projIcc.comp
            (NNReal.continuous_coe.div_const (T : ℝ))).continuousAt (x := t)).tendsto.mono_left
            nhdsWithin_le_nhds) ?_)
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      have hs_mem : (s : ℝ) / (T : ℝ) ∈ I :=
          ⟨div_nonneg s.val_nonneg T.val_nonneg, ((div_lt_one hT).mpr hs.2).le⟩
      change (u : ℝ) < (Set.projIcc 0 1 zero_le_one ((s : ℝ) / (T : ℝ)) : ℝ)
      rw [hu_coe, coe_projIcc_of_mem hs_mem]; exact div_lt_div_of_pos_right hs.1 hT
    · have hge : T ≤ t := not_lt.mp ht
      rw [ContinuousWithinAt, projIcc_eq_one_of_div_le hT hge]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [projIcc_eq_one_of_div_le hT (hge.trans hs.le)]
  tendsto_nhdsLT t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · exact ⟨f 0, by
        rw [show Iio (0 : ℝ≥0) = ∅ by ext s; simp, nhdsWithin_empty]; exact tendsto_bot⟩
    · rcases le_or_gt t T with htT | hTt
      · have ht_mem : (t : ℝ) / (T : ℝ) ∈ I :=
          ⟨div_nonneg t.val_nonneg T.val_nonneg, (div_le_one hT).mpr htT⟩
        let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))
        have hu_coe : (u : ℝ) = (t : ℝ) / (T : ℝ) := coe_projIcc_of_mem ht_mem
        have hu0 : 0 < u := by rw [← Subtype.coe_lt_coe, hu_coe]; exact div_pos ht0 hT
        refine ⟨f.leftLim u, (f.tendsto_nhdsLT_leftLim hu0).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_projIcc.comp
              (NNReal.continuous_coe.div_const (T : ℝ))).continuousAt (x := t)).tendsto.mono_left
              nhdsWithin_le_nhds) ?_)⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_mem : (s : ℝ) / (T : ℝ) ∈ I :=
          ⟨div_nonneg s.val_nonneg T.val_nonneg, (div_le_one hT).mpr ((lt_of_lt_of_le hs htT).le)⟩
        change (Set.projIcc 0 1 zero_le_one ((s : ℝ) / (T : ℝ)) : ℝ) < (u : ℝ)
        rw [hu_coe, coe_projIcc_of_mem hs_mem]; exact div_lt_div_of_pos_right hs hT
      · refine ⟨f 1, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hTt] with s hs
        rw [projIcc_eq_one_of_div_le hT hs.1.le]

end FiniteHorizonBridge

end SkorokhodSpace

namespace SkorokhodD01

/-- Canonical extension of $f \in \mathcal{D}[0, 1]$ to $D([0, \infty), \mathbb{R})$ at horizon
$T > 0$, given by $t \mapsto f(\min(t / T, 1))$. -/
noncomputable def toSkorokhodSpace (T : ℝ≥0) (hT : 0 < T) (f : SkorokhodD01) :
    SkorokhodSpace ℝ :=
  ⟨fun t : ℝ≥0 ↦ f (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))),
    SkorokhodSpace.isCadlag_toSkorokhodSpace T hT f⟩

@[simp, grind =]
lemma toSkorokhodSpace_apply (T : ℝ≥0) (hT : 0 < T) (f : SkorokhodD01) (t : ℝ≥0) :
    f.toSkorokhodSpace T hT t = f (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))) := rfl

private noncomputable def scaleTimeChange (T : ℝ≥0) (hT : 0 < T) (lam : TimeChange01) :
    SkorokhodSpace.TimeChange := by
  let mk : TimeChange01 → ℝ≥0 → ℝ≥0 := fun mu t ↦
    if t ≤ T then T * Real.toNNReal (mu (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))) : ℝ)
    else t
  have hleT : ∀ (mu : TimeChange01) (t : ℝ≥0),
      T * Real.toNNReal (mu (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))) : ℝ) ≤ T :=
    fun mu _ ↦ by simpa using mul_le_mul_of_nonneg_left (Real.toNNReal_le_one.mpr
        (mu _).property.2) T.val_nonneg
  have hmono : ∀ mu : TimeChange01, Monotone (mk mu) := fun mu s t hst ↦ by
    dsimp only [mk]; split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left (Real.toNNReal_mono (Subtype.coe_le_coe.mpr (mu.monotone
        (Set.monotone_projIcc zero_le_one (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr hst)
          T.val_nonneg))))) T.val_nonneg
    · exact (hleT mu s).trans (le_of_not_ge h2)
    · exact (h1 (hst.trans h2)).elim
    · exact hst
  have hinv : ∀ mu : TimeChange01, ∀ t : ℝ≥0, mk mu⁻¹ (mk mu t) = t := fun mu t ↦ by
    dsimp only [mk]; by_cases ht : t ≤ T
    · simp only [ht, hleT mu t, ↓reduceIte]
      let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))
      have hdiv : ((T * Real.toNNReal (mu u : ℝ) : ℝ≥0) : ℝ) / (T : ℝ) = (mu u : ℝ) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (mu u).property.1,
          mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hT.ne')]
      apply NNReal.coe_injective
      change ((T * Real.toNNReal (mu⁻¹ (Set.projIcc 0 1 zero_le_one
        (((T * Real.toNNReal (mu u : ℝ) : ℝ≥0) : ℝ) / (T : ℝ))) : ℝ) : ℝ≥0) : ℝ) = (t : ℝ)
      rw [hdiv, Set.projIcc_of_mem zero_le_one (mu u).property, Subtype.coe_eta,
        TimeChange01.inv_apply_apply]
      have ht_mem : (t : ℝ) / (T : ℝ) ∈ I :=
          ⟨div_nonneg t.val_nonneg T.val_nonneg, (div_le_one hT).mpr ht⟩
      rw [show (u : ℝ) = (t : ℝ) / (T : ℝ) from SkorokhodSpace.coe_projIcc_of_mem ht_mem,
        NNReal.coe_mul, Real.coe_toNNReal _ ht_mem.1,
        mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hT.ne')]
    · simp only [ht, ↓reduceIte]
  exact
    { toFun := mk lam, invFun := mk lam⁻¹, left_inv := hinv lam
      right_inv := fun t ↦ by simpa using hinv lam⁻¹ t
      map_rel_iff' := fun {s t} ↦
        ⟨fun h ↦ by simpa [hinv lam s, hinv lam t] using hmono lam⁻¹ h, fun h ↦ hmono lam h⟩ }

/-- The extension map `SkorokhodD01.toSkorokhodSpace T hT` is continuous with respect to the
Skorokhod $J_1$ topologies on $\mathcal{D}[0, 1]$ and $D([0, \infty), \mathbb{R})$. -/
@[continuity, fun_prop]
theorem continuous_toSkorokhodSpace (T : ℝ≥0) (hT : 0 < T) :
    Continuous (toSkorokhodSpace T hT) := by
  rw [continuous_iff_continuousAt]; intro f
  rw [ContinuousAt, SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]; intro S ε hε
  let M : ℝ := max (T : ℝ) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [Metric.ball_mem_nhds f (div_pos hε hM)] with g hg
  have hdist : skorokhodJ1Dist f g < ε / M := by
    simpa [Metric.mem_ball, dist_comm, SkorokhodD01.dist_eq] using hg
  rcases exists_timeChange01_skorokhodJ1Cost_lt hdist with ⟨lam, hlam⟩
  let γ : SkorokhodSpace.TimeChange := scaleTimeChange T hT lam
  have hγ_le : ∀ {t : ℝ≥0}, t ≤ T →
      (γ t : ℝ) = (T : ℝ) * (lam (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))) : ℝ) := by
    intro t ht
    change ((if t ≤ T then T * Real.toNNReal (lam _ : ℝ) else t : ℝ≥0) : ℝ) = _
    simp [ht, Real.coe_toNNReal _ (lam _).property.1]
  refine ⟨γ, (max_le (SkorokhodSpace.timeDistortion_le fun t _ ↦ ?_)
    (SkorokhodSpace.distSupAt_le fun t _ ↦ ?_)).trans_lt
      ((mul_lt_mul_of_pos_left hlam hM).trans_eq (mul_div_cancel₀ ε hM.ne'))⟩
  · by_cases ht : t ≤ T
    · have hu_mem : (t : ℝ) / (T : ℝ) ∈ I :=
        ⟨div_nonneg t.val_nonneg T.val_nonneg, (div_le_one hT).mpr ht⟩
      let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))
      rw [hγ_le ht,
        show (T : ℝ) * (lam u : ℝ) - (t : ℝ) = (T : ℝ) * ((lam u : ℝ) - (u : ℝ)) by
          rw [SkorokhodSpace.coe_projIcc_of_mem hu_mem]
          field_simp [(NNReal.coe_ne_zero.mpr hT.ne')],
        abs_mul, abs_of_pos (show (0 : ℝ) < (T : ℝ) from hT)]
      exact mul_le_mul (le_max_left _ _)
        (abs_timeChange_sub_le_skorokhodJ1Cost f g lam u) (abs_nonneg _) hM.le
    · have hγt : γ t = t := by change (if t ≤ T then _ else t) = t; simp [ht]
      rw [hγt, sub_self, abs_zero]
      exact mul_nonneg hM.le (skorokhodJ1Cost_nonneg f g lam)
  · by_cases ht : t ≤ T
    · let u : I := Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))
      have hproj_γ : Set.projIcc 0 1 zero_le_one ((γ t : ℝ) / (T : ℝ)) = lam u := Subtype.ext (by
        rw [hγ_le ht, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.mpr hT.ne'),
          SkorokhodSpace.coe_projIcc_of_mem (lam u).property])
      simp only [toSkorokhodSpace_apply, Real.dist_eq, hproj_γ]
      exact (abs_apply_sub_le_skorokhodJ1Cost f g lam u).trans
        (le_mul_of_one_le_left (skorokhodJ1Cost_nonneg f g lam) (le_max_right _ _))
    · have hγt : γ t = t := by change (if t ≤ T then _ else t) = t; simp [ht]
      rw [toSkorokhodSpace_apply, toSkorokhodSpace_apply, Real.dist_eq, hγt,
        SkorokhodSpace.projIcc_eq_one_of_div_le hT (not_le.mp ht).le]
      have h1 := abs_apply_sub_le_skorokhodJ1Cost f g lam 1
      rw [lam.map_one] at h1
      exact h1.trans (le_mul_of_one_le_left (skorokhodJ1Cost_nonneg f g lam) (le_max_right _ _))

end SkorokhodD01

namespace SkorokhodSpace

section BridgeTheorems

@[simp]
lemma toSkorokhodD01_toSkorokhodSpace (T : ℝ≥0) (hT : 0 < T) (f : SkorokhodD01) :
    (f.toSkorokhodSpace T hT).toSkorokhodD01 T hT = f := by
  ext u; simp only [toSkorokhodD01_apply, SkorokhodD01.toSkorokhodSpace_apply]
  congr 1; exact Subtype.ext (by
    rw [coe_toNNReal_mul u.property.1, mul_div_cancel_right₀ _ (NNReal.coe_ne_zero.mpr hT.ne'),
      coe_projIcc_of_mem u.property])

private noncomputable def pwPiece (a b : ℝ) (T : ℝ≥0) (γ : TimeChange) (u : ℝ) : ℝ :=
  if u ≤ a then (γ (Real.toNNReal (u * (T : ℝ))) : ℝ) / (T : ℝ)
  else b + (1 - b) / (1 - a) * (u - a)

private lemma pwPiece_monotoneOn {a b : ℝ} {T : ℝ≥0} {γ : TimeChange} (hT : 0 < T)
    (ha1 : a < 1) (hb1 : b < 1) (hγa : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) = (T : ℝ) * b) :
    MonotoneOn (pwPiece a b T γ) (Set.Ici 0) := by
  intro u _ v _ huv; unfold pwPiece
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h1b : 0 < 1 - b := sub_pos.mpr hb1
  split_ifs with h1 h2 h2
  · exact div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr
      (γ.monotone (Real.toNNReal_mono (mul_le_mul_of_nonneg_right huv T.val_nonneg)))) T.val_nonneg
  · have hle : (γ (Real.toNNReal (u * (T : ℝ))) : ℝ) / (T : ℝ) ≤ b :=
      (div_le_iff₀' (show (0 : ℝ) < (T : ℝ) from hT)).mpr
        ((NNReal.coe_le_coe.mpr (γ.monotone (Real.toNNReal_mono
          (mul_le_mul_of_nonneg_right h1 T.val_nonneg)))).trans_eq hγa)
    exact hle.trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg h1b.le h1a.le) (sub_nonneg.mpr (le_of_not_ge h2))))
  · exact (h1 (huv.trans h2)).elim
  · gcongr

private lemma pwPiece_mem_I {a b : ℝ} {T : ℝ≥0} {γ : TimeChange} (hT : 0 < T)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb1 : b < 1)
    (hγa : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) = (T : ℝ) * b) (u : I) :
    pwPiece a b T γ u.val ∈ I := by
  have hγ0 : γ 0 = 0 :=
    le_antisymm (by simpa using γ.monotone (zero_le : (0 : ℝ≥0) ≤ γ.symm 0)) zero_le
  have hmono := pwPiece_monotoneOn hT ha1 hb1 hγa
  have h0 : pwPiece a b T γ 0 = 0 := by simp [pwPiece, ha0, hγ0]
  have h1 : pwPiece a b T γ 1 = 1 := by
    simp only [pwPiece, not_le.mpr ha1, ↓reduceIte, div_mul_cancel₀ _ (sub_pos.mpr ha1).ne']; ring
  exact ⟨h0.symm.trans_le (hmono le_rfl u.property.1 u.property.1),
      (hmono u.property.1 zero_le_one u.property.2).trans_eq h1⟩

private lemma pwPiece_comp {a b : ℝ} {T : ℝ≥0} {γ : TimeChange} (hT : 0 < T)
    (ha1 : a < 1) (hb1 : b < 1) (hγa : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) = (T : ℝ) * b)
    (u : I) :
    pwPiece b a T γ.symm (pwPiece a b T γ u.val) = u.val := by
  unfold pwPiece; have hT_pos : (0 : ℝ) < (T : ℝ) := hT
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h1b : 0 < 1 - b := sub_pos.mpr hb1
  by_cases hu : u.val ≤ a
  · have hfb : (γ (Real.toNNReal (u.val * (T : ℝ))) : ℝ) / (T : ℝ) ≤ b :=
      (div_le_iff₀' hT_pos).mpr
        ((NNReal.coe_le_coe.mpr (γ.monotone (Real.toNNReal_mono
          (mul_le_mul_of_nonneg_right hu T.val_nonneg)))).trans_eq hγa)
    simp only [hu, hfb, ↓reduceIte]
    rw [show Real.toNNReal ((γ (Real.toNNReal (u.val * (T : ℝ))) : ℝ) / (T : ℝ) * (T : ℝ)) =
        γ (Real.toNNReal (u.val * (T : ℝ))) by
          rw [div_mul_cancel₀ _ hT_pos.ne', Real.toNNReal_coe],
      γ.symm_apply_apply, coe_toNNReal_mul u.property.1, mul_div_cancel_right₀ _ hT_pos.ne']
  · have hgt : b < b + (1 - b) / (1 - a) * (u.val - a) :=
      lt_add_of_pos_right b (mul_pos (div_pos h1b h1a) (sub_pos.mpr (lt_of_not_ge hu)))
    simp only [hu, not_le.mpr hgt, ↓reduceIte]
    have h1a' := h1a.ne'; have h1b' := h1b.ne'; field_simp [h1a', h1b']; ring

private noncomputable def restrictHalfLineTimeChange01 (T : ℝ≥0) (hT : 0 < T) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (γ : TimeChange)
    (hγ_lt : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) < (T : ℝ)) : TimeChange01 := by
  let b : ℝ := (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) / (T : ℝ)
  have hb0 : 0 ≤ b := div_nonneg (NNReal.coe_nonneg _) T.val_nonneg
  have hb1 : b < 1 := (div_lt_one (show (0 : ℝ) < (T : ℝ) from hT)).mpr hγ_lt
  have hγa : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) = (T : ℝ) * b :=
    (mul_div_cancel₀ _ (NNReal.coe_ne_zero.mpr hT.ne')).symm
  have hγsb : (γ.symm (Real.toNNReal (b * (T : ℝ))) : ℝ) = (T : ℝ) * a := by
    rw [show Real.toNNReal (b * (T : ℝ)) = γ (Real.toNNReal (a * (T : ℝ))) from
      NNReal.coe_injective (by
        rw [coe_toNNReal_mul hb0, div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr hT.ne')]),
      γ.symm_apply_apply, coe_toNNReal_mul ha0]; ring
  let e : I ≃o I :=
    { toFun := fun u ↦ ⟨pwPiece a b T γ u.val, pwPiece_mem_I hT ha0 ha1 hb1 hγa u⟩
      invFun := fun v ↦ ⟨pwPiece b a T γ.symm v.val, pwPiece_mem_I hT hb0 hb1 ha1 hγsb v⟩
      left_inv := fun u ↦ Subtype.ext (pwPiece_comp hT ha1 hb1 hγa u)
      right_inv := fun v ↦ Subtype.ext (pwPiece_comp hT hb1 ha1 hγsb v)
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
          have h' := pwPiece_monotoneOn hT hb1 ha1 hγsb (pwPiece_mem_I hT ha0 ha1 hb1 hγa u).1
            (pwPiece_mem_I hT ha0 ha1 hb1 hγa v).1 h
          simpa [pwPiece_comp hT ha1 hb1 hγa] using h',
        fun h ↦ pwPiece_monotoneOn hT ha1 hb1 hγa u.property.1 v.property.1 h⟩ }
  exact ⟨e.toHomeomorph, e.strictMono⟩

/-- The finite-horizon restriction `toSkorokhodD01 T hT` ($T > 0$) is $J_1$-continuous at every
path `x : SkorokhodSpace ℝ` that is continuous at $T$. -/
theorem continuousAt_toSkorokhodD01_of_continuousAt {T : ℝ≥0} (hT : 0 < T)
    {x : SkorokhodSpace ℝ} (hx : ContinuousAt x T) :
    ContinuousAt (toSkorokhodD01 T hT) x := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  rcases Metric.continuousAt_iff.mp hx (ε / 6) (by positivity) with ⟨δ, hδ, hxδ⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := hT
  let δ₀ : ℝ := min (1 / 4) (δ / (4 * (T : ℝ)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hδ (by positivity))
  let a : ℝ := 1 - δ₀
  have ha0 : 0 ≤ a := by linarith [(min_le_left _ _ : δ₀ ≤ 1 / 4)]
  have ha1 : a < 1 := by linarith
  have haT : a * (T : ℝ) = (T : ℝ) - (T : ℝ) * δ₀ := by dsimp only [a]; ring
  let η : ℝ := min ((T : ℝ) * δ₀ / 2) (min (ε / 6) ((T : ℝ) * ε / 2))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_le1 : η ≤ (T : ℝ) * δ₀ / 2 := min_le_left _ _
  filter_upwards [(nhds_hasBasis x).mem_of_mem (i := (T, η)) hη_pos] with y ⟨γ, hγ⟩
  have hγ_a : |(γ (Real.toNNReal (a * (T : ℝ))) : ℝ) - (a * (T : ℝ))| < η := by
    have h1 := (abs_coe_sub_le_timeDistortion γ (toNNReal_mul_le ha0 ha1.le T)).trans_lt
      ((timeDistortion_le_skorokhodCostAt x y T γ).trans_lt hγ)
    rwa [coe_toNNReal_mul ha0] at h1
  have hγ_lt : (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) < (T : ℝ) := by
    linarith [(abs_lt.mp hγ_a).2]
  let lam : TimeChange01 := restrictHalfLineTimeChange01 T hT a ha0 ha1 γ hγ_lt
  let b : ℝ := (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) / (T : ℝ)
  have hbT : b * (T : ℝ) = (γ (Real.toNNReal (a * (T : ℝ))) : ℝ) := by
    dsimp only [b]; exact div_mul_cancel₀ _ hT_pos.ne'
  have hba : |b - a| ≤ η / (T : ℝ) := by
    rw [show b - a = ((γ (Real.toNNReal (a * (T : ℝ))) : ℝ) - a * (T : ℝ)) / (T : ℝ) by
        dsimp only [b]; field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos]
    exact div_le_div_of_nonneg_right hγ_a.le hT_pos.le
  have hηT : η / (T : ℝ) ≤ ε / 2 :=
    (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
      hT_pos.le).trans_eq (by field_simp [hT_pos.ne'])
  have h_time : ∀ u : I, |(lam u : ℝ) - (u : ℝ)| ≤ ε / 2 := fun u ↦ by
    change |pwPiece a b T γ u.val - (u : ℝ)| ≤ ε / 2; unfold pwPiece; by_cases hu : u.val ≤ a
    · simp only [hu, ↓reduceIte]
      have hdt := (abs_coe_sub_le_timeDistortion γ
          (toNNReal_mul_le u.property.1 u.property.2 T)).trans
        ((timeDistortion_le_skorokhodCostAt x y T γ).trans hγ.le)
      rw [coe_toNNReal_mul u.property.1] at hdt
      rw [show (γ (Real.toNNReal (u.val * (T : ℝ))) : ℝ) / (T : ℝ) - (u : ℝ) =
          ((γ (Real.toNNReal (u.val * (T : ℝ))) : ℝ) - u.val * (T : ℝ)) / (T : ℝ) by
          field_simp [hT_pos.ne'], abs_div, abs_of_pos hT_pos]
      exact (div_le_div_of_nonneg_right hdt hT_pos.le).trans hηT
    · simp only [hu, ↓reduceIte]
      have h1a : 0 < 1 - a := sub_pos.mpr ha1; let α : ℝ := (1 - u.val) / (1 - a)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr u.property.2) h1a.le
      have hα1 : α ≤ 1 := (div_le_one h1a).mpr (by linarith [not_le.mp hu])
      rw [show b + (1 - b) / (1 - a) * (u.val - a) - u.val = α * (b - a) by
          dsimp only [α]; field_simp [h1a.ne']; ring, abs_mul, abs_of_nonneg hα0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hα1).trans (hba.trans hηT)
  have h_val : ∀ u : I, |x.toSkorokhodD01 T hT (lam u) - y.toSkorokhodD01 T hT u| ≤ ε / 2 := by
    intro u; simp only [toSkorokhodD01_apply]
    have hxy : |x (γ (Real.toNNReal (u.val * (T : ℝ)))) - y (Real.toNNReal (u.val * (T : ℝ)))| ≤
        η := by
      simpa [Real.dist_eq] using ((dist_le_distSupAt x y γ
        (toNNReal_mul_le u.property.1 u.property.2 T)).trans
          (distSupAt_le_skorokhodCostAt x y T γ)).trans hγ.le
    by_cases hu : u.val ≤ a
    · have hlam_u : (lam u : ℝ) = (γ (Real.toNNReal (u.val * (T : ℝ))) : ℝ) / (T : ℝ) := by
        change pwPiece a b T γ u.val = _; simp [pwPiece, hu]
      rw [show Real.toNNReal ((lam u : ℝ) * (T : ℝ)) = γ (Real.toNNReal (u.val * (T : ℝ))) from
        NNReal.coe_injective (by
          rw [coe_toNNReal_mul (lam u).property.1, hlam_u, div_mul_cancel₀ _ hT_pos.ne'])]
      exact hxy.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    · have hu_gt : a < u.val := not_le.mp hu
      have hTδ : 2 * (T : ℝ) * δ₀ < δ := by
        have hmul : 4 * (T : ℝ) * δ₀ ≤ δ :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (mul_div_cancel₀ δ (by positivity))
        linarith [mul_pos hT_pos hδ₀_pos]
      have hTδ₀ : 0 < (T : ℝ) * δ₀ := mul_pos hT_pos hδ₀_pos
      have hlam_ge : b ≤ (lam u : ℝ) :=
        (show (lam ⟨a, ha0, ha1.le⟩ : ℝ) = b by change pwPiece a b T γ a = b; simp [pwPiece, b]) ▸
          lam.monotone hu_gt.le
      have h1 : dist (Real.toNNReal ((lam u : ℝ) * (T : ℝ))) T < δ := by
        rw [NNReal.dist_eq, coe_toNNReal_mul (lam u).property.1, abs_lt]
        have hb_lo : a * (T : ℝ) - η < b * (T : ℝ) := by rw [hbT]; linarith [(abs_lt.mp hγ_a).1]
        have h_lo : (T : ℝ) - 2 * (T : ℝ) * δ₀ < (lam u : ℝ) * (T : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_right hlam_ge hT_pos.le]
        exact ⟨by linarith, by linarith [mul_le_of_le_one_left hT_pos.le (lam u).property.2]⟩
      have h2 : dist (γ (Real.toNNReal (u.val * (T : ℝ)))) T < δ := by
        rw [NNReal.dist_eq, abs_lt]
        have hdt := (abs_coe_sub_le_timeDistortion γ
            (toNNReal_mul_le u.property.1 u.property.2 T)).trans_lt
          ((timeDistortion_le_skorokhodCostAt x y T γ).trans_lt hγ)
        rw [coe_toNNReal_mul u.property.1, abs_lt] at hdt
        have hu_lo : (T : ℝ) - (T : ℝ) * δ₀ < u.val * (T : ℝ) := by
          linarith [mul_lt_mul_of_pos_right hu_gt hT_pos]
        exact ⟨by linarith, by linarith [mul_le_of_le_one_left hT_pos.le u.property.2]⟩
      have hx1 : |x (Real.toNNReal ((lam u : ℝ) * (T : ℝ))) - x T| < ε / 6 := by
        simpa [Real.dist_eq] using hxδ h1
      have hx2 : |x (γ (Real.toNNReal (u.val * (T : ℝ)))) - x T| < ε / 6 := by
        simpa [Real.dist_eq] using hxδ h2
      have hxy' : |x (γ (Real.toNNReal (u.val * (T : ℝ)))) - y (Real.toNNReal (u.val * (T : ℝ)))|
          ≤ ε / 6 := hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [abs_sub_le (x (Real.toNNReal ((lam u : ℝ) * (T : ℝ)))) (x T)
          (x (γ (Real.toNNReal (u.val * (T : ℝ))))),
        abs_sub_comm (x T) (x (γ (Real.toNNReal (u.val * (T : ℝ))))),
        abs_sub_le (x (Real.toNNReal ((lam u : ℝ) * (T : ℝ))))
          (x (γ (Real.toNNReal (u.val * (T : ℝ))))) (y (Real.toNNReal (u.val * (T : ℝ))))]
  rw [dist_comm, SkorokhodD01.dist_eq]
  exact (skorokhodJ1Dist_le_cost (x.toSkorokhodD01 T hT) (y.toSkorokhodD01 T hT) lam).trans_lt
    ((skorokhodJ1Cost_le h_time h_val).trans_lt (half_lt_self hε))

/-- Exact intertwining between `SkorokhodD01.timeReversal` and `SkorokhodSpace.timeReversalAt T`
under the finite-horizon restriction `toSkorokhodD01 T hT`. -/
theorem timeReversal_toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T) (x : SkorokhodSpace ℝ) :
    (x.toSkorokhodD01 T hT).timeReversal = (timeReversalAt T x).toSkorokhodD01 T hT := by
  ext u; rw [SkorokhodD01.timeReversal_apply, toSkorokhodD01_apply]
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := u)) with rfl | hu1
  · have hT_eq : Real.toNNReal ((1 : I).val * (T : ℝ)) = T := by simp
    rw [unitInterval.symm_one, SkorokhodD01.leftLim_zero, toSkorokhodD01_apply, hT_eq,
      timeReversalAt_apply_of_le _ le_rfl]; simp
  · have hu_pos : 0 < σ u := by simpa using unitInterval.strictAnti_symm hu1
    let φ : I → ℝ≥0 := fun v ↦ Real.toNNReal (v.val * (T : ℝ))
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_mono : StrictMono φ := fun a b hab ↦ by
      dsimp only [φ]; rw [← NNReal.coe_lt_coe, coe_toNNReal_mul a.property.1, coe_toNNReal_mul
          b.property.1]
      exact mul_lt_mul_of_pos_right hab hT
    have hφ_lt : φ u < T := by
      dsimp only [φ]; rw [← NNReal.coe_lt_coe, coe_toNNReal_mul u.property.1]
      exact mul_lt_of_lt_one_left hT hu1
    have hφ_sub : T - φ u = φ (σ u) := NNReal.coe_injective (by
      rw [NNReal.coe_sub hφ_lt.le]; dsimp only [φ]
      rw [coe_toNNReal_mul u.property.1, coe_toNNReal_mul
          (σ u).property.1, unitInterval.coe_symm_eq]; ring)
    rw [timeReversalAt_apply_of_lt _ hφ_lt]
    change (x.toSkorokhodD01 T hT).leftLim (σ u) = x.leftLim (T - φ u)
    rw [hφ_sub]
    refine (x.toSkorokhodD01 T hT).leftLim_eq_of_tendsto_nhdsLT hu_pos ?_
    have hφ_pos : 0 < φ (σ u) := by
      dsimp only [φ]; rw [← NNReal.coe_lt_coe, NNReal.coe_zero, coe_toNNReal_mul (σ u).property.1]
      exact mul_pos hu_pos hT
    refine (x.tendsto_nhdsLT_leftLim hφ_pos).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hφ_cont.continuousAt (x := σ u)).tendsto.mono_left nhdsWithin_le_nhds) ?_)
    filter_upwards [self_mem_nhdsWithin] with v hv; exact hφ_mono hv

/-- Factoring `timeReversalAt T` ($T > 0$) through `toSkorokhodD01`, `SkorokhodD01.timeReversal`,
and `SkorokhodD01.toSkorokhodSpace`. -/
theorem toSkorokhodSpace_timeReversal_toSkorokhodD01 (T : ℝ≥0) (hT : 0 < T) (x : SkorokhodSpace ℝ) :
    (x.toSkorokhodD01 T hT).timeReversal.toSkorokhodSpace T hT = timeReversalAt T x := by
  rw [timeReversal_toSkorokhodD01 T hT x]; ext t
  by_cases ht : t < T
  · have ht_mem : (t : ℝ) / (T : ℝ) ∈ I :=
      ⟨div_nonneg t.val_nonneg T.val_nonneg, (div_le_one hT).mpr ht.le⟩
    simp only [SkorokhodD01.toSkorokhodSpace_apply, toSkorokhodD01_apply]
    congr 1; refine NNReal.coe_injective ?_
    rw [coe_toNNReal_mul (Set.projIcc 0 1 zero_le_one ((t : ℝ) / (T : ℝ))).property.1,
      coe_projIcc_of_mem ht_mem, div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr hT.ne')]
  · have hge : T ≤ t := not_lt.mp ht
    rw [SkorokhodD01.toSkorokhodSpace_apply, projIcc_eq_one_of_div_le hT hge,
      toSkorokhodD01_apply, timeReversalAt_apply_of_le _ hge]
    have hT_eq : Real.toNNReal ((1 : I).val * (T : ℝ)) = T := by simp
    rw [hT_eq, timeReversalAt_apply_of_le _ le_rfl]

private lemma continuous_eval_zero_nnreal : Continuous (fun y : SkorokhodSpace ℝ ↦ y 0) := by
  rw [continuous_iff_continuousAt]; intro z
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [(nhds_hasBasis z).mem_of_mem (i := (0, ε)) hε] with y ⟨γ, hγ⟩
  have hγ0 : γ 0 = 0 :=
    le_antisymm (by simpa using γ.monotone (zero_le : (0 : ℝ≥0) ≤ γ.symm 0)) zero_le
  simpa [Real.dist_eq, hγ0, dist_comm] using
    ((dist_le_distSupAt z y γ le_rfl).trans (distSupAt_le_skorokhodCostAt z y 0 γ)).trans_lt hγ

/-- Horizon-$T$ left-limit time reversal `timeReversalAt T` is $J_1$-continuous at every path
`x : SkorokhodSpace ℝ` that is continuous at $T$. -/
theorem continuousAt_timeReversalAt_of_continuousAt {T : ℝ≥0} {x : SkorokhodSpace ℝ}
    (hx : ContinuousAt x T) :
    ContinuousAt (timeReversalAt T) x := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · have heq : timeReversalAt 0 = fun y : SkorokhodSpace ℝ ↦ const (y 0) := by ext y s; simp
    have hconst : Continuous (fun c : ℝ ↦ (const c : SkorokhodSpace ℝ)) := by
      rw [continuous_iff_continuousAt]; intro c
      exact tendsto_of_uniformOn_Iic fun S ε hε ↦ by
        filter_upwards [Metric.ball_mem_nhds c hε] with d hd t _
        simpa [Metric.mem_ball] using hd
    rw [heq]; exact hconst.continuousAt.comp continuous_eval_zero_nnreal.continuousAt
  · have heq : timeReversalAt T = (SkorokhodD01.toSkorokhodSpace T hT) ∘
        (SkorokhodD01.timeReversal ∘ toSkorokhodD01 T hT) := by
      ext y t
      exact (congrArg (fun z : SkorokhodSpace ℝ ↦ z t)
        (toSkorokhodSpace_timeReversal_toSkorokhodD01 T hT y)).symm
    rw [heq]
    exact (SkorokhodD01.continuous_toSkorokhodSpace T hT).continuousAt.comp
      (continuous_timeReversal.continuousAt.comp
        (continuousAt_toSkorokhodD01_of_continuousAt hT hx))

private noncomputable def shiftA (n : ℕ) : ℝ≥0 := Real.toNNReal (1 - 1 / ((n : ℝ) + 2))

private noncomputable def shiftB (n : ℕ) : ℝ≥0 := Real.toNNReal (1 / ((n : ℝ) + 2))

private lemma shiftB_coe (n : ℕ) : (shiftB n : ℝ) = 1 / ((n : ℝ) + 2) :=
  Real.coe_toNNReal _ (by positivity)

private lemma shiftA_coe (n : ℕ) : (shiftA n : ℝ) = 1 - 1 / ((n : ℝ) + 2) :=
  Real.coe_toNNReal _ (by linarith [show (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 by gcongr; linarith])

private lemma shiftA_pos (n : ℕ) : 0 < shiftA n := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_zero, shiftA_coe]
  linarith [show (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 by gcongr; linarith]

private lemma shiftA_add_shiftB (n : ℕ) : shiftA n + shiftB n = 1 :=
  NNReal.coe_injective (by rw [NNReal.coe_add, NNReal.coe_one, shiftA_coe, shiftB_coe]; ring)

private lemma isCadlag_indicator_Ici_sub (n : ℕ) :
    IsCadlag (fun t : ℝ≥0 ↦ if shiftA n ≤ t then (1 : ℝ) else 0) := by
  have heq : (fun t : ℝ≥0 ↦ if shiftA n ≤ t then (1 : ℝ) else 0) =
      (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then (1 : ℝ) else 0) ∘ (fun t : ℝ≥0 ↦ t / shiftA n) := by
    ext t; simp [one_le_div (shiftA_pos n)]
  rw [heq]
  exact isCadlag_comp_continuous_strictMono isCadlag_indicator_Ici_one
    (continuous_id.div_const (shiftA n)) (fun _ _ hst ↦ div_lt_div_of_pos_right hst (shiftA_pos n))

private noncomputable def shiftJumpTimeChange (n : ℕ) : TimeChange := by
  let a : ℝ≥0 := shiftA n; let b : ℝ≥0 := shiftB n
  have ha_pos : 0 < a := shiftA_pos n; have hab : a + b = 1 := shiftA_add_shiftB n
  have hb_le1 : b ≤ 1 := by rw [← hab]; exact le_add_self
  have hab_coe : (a : ℝ) + (b : ℝ) = 1 := by
    simpa [NNReal.coe_add] using congrArg NNReal.toReal hab
  let fwd : ℝ≥0 → ℝ≥0 := fun t ↦ if t ≤ a then t / a else t + b
  let bwd : ℝ≥0 → ℝ≥0 := fun s ↦ if s ≤ 1 then a * s else s - b
  have hinv1 : ∀ t : ℝ≥0, bwd (fwd t) = t := fun t ↦ by
    dsimp only [fwd, bwd]; by_cases ht : t ≤ a
    · simp only [ht, (div_le_one ha_pos).mpr ht, ↓reduceIte]; exact mul_div_cancel₀ _ ha_pos.ne'
    · have hnot : ¬ t + b ≤ 1 := not_le.mpr (by rw [← hab]; gcongr; exact not_le.mp ht)
      simp only [ht, hnot, ↓reduceIte, add_tsub_cancel_right]
  have hinv2 : ∀ s : ℝ≥0, fwd (bwd s) = s := fun s ↦ by
    dsimp only [fwd, bwd]; by_cases hs : s ≤ 1
    · have has : a * s ≤ a := by simpa using mul_le_mul_of_nonneg_left hs a.val_nonneg
      simp only [hs, has, ↓reduceIte]; exact mul_div_cancel_left₀ _ ha_pos.ne'
    · have hs1 : 1 < s := not_le.mp hs; have hbt : b ≤ s := hb_le1.trans hs1.le
      have hnot : ¬ s - b ≤ a := not_le.mpr (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub hbt]
        linarith [show (1 : ℝ) < (s : ℝ) by simpa using NNReal.coe_lt_coe.mpr hs1])
      simp only [hs, hnot, ↓reduceIte, tsub_add_cancel_of_le hbt]
  have hmono : Monotone fwd := fun s t hst ↦ by
    dsimp only [fwd]; split_ifs with h1 h2 h2
    · exact div_le_div_of_nonneg_right hst a.val_nonneg
    · exact ((div_le_one ha_pos).mpr h1).trans (by rw [← hab]; have := (not_le.mp h2).le; gcongr)
    · exact (h1 (hst.trans h2)).elim
    · gcongr
  have hmono_bwd : Monotone bwd := fun s t hst ↦ by
    dsimp only [bwd]; split_ifs with h1 h2 h2
    · exact mul_le_mul_of_nonneg_left hst a.val_nonneg
    · have hbt : b ≤ t := hb_le1.trans (not_le.mp h2).le
      refine (show a * s ≤
          a by simpa using mul_le_mul_of_nonneg_left h1 a.val_nonneg).trans (le_of_lt ?_)
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hbt]
      linarith [show (1 : ℝ) < (t : ℝ) by simpa using NNReal.coe_lt_coe.mpr (not_le.mp h2)]
    · exact (h1 (hst.trans h2)).elim
    · exact tsub_le_tsub_right hst b
  exact
    { toFun := fwd, invFun := bwd, left_inv := hinv1, right_inv := hinv2
      map_rel_iff' := fun {s t} ↦
        ⟨fun h ↦ by simpa [hinv1 s, hinv1 t] using hmono_bwd h, fun h ↦ hmono h⟩ }

/-- Sharpness counterexample: `timeReversalAt 1` is not $J_1$-continuous at the step path
$\mathbf{1}_{[1, \infty)} \in D([0, \infty), \mathbb{R})$ (which jumps at the horizon $T = 1$). -/
theorem not_continuousAt_timeReversalAt_one_indicator_Ici_one :
    ¬ ContinuousAt (timeReversalAt 1)
      ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩ := by
  intro hc
  let x₀ : SkorokhodSpace ℝ :=
    ⟨fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_one⟩
  let x : ℕ → SkorokhodSpace ℝ := fun n ↦
    ⟨fun t : ℝ≥0 ↦ if shiftA n ≤ t then (1 : ℝ) else 0, isCadlag_indicator_Ici_sub n⟩
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_iff_forall_skorokhodCostAt]; intro T ε hε
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    let γ : TimeChange := shiftJumpTimeChange n; have ha_pos := shiftA_pos n
    have hab_coe : (shiftA n : ℝ) + (shiftB n : ℝ) = 1 := by
      simpa [NNReal.coe_add] using congrArg NNReal.toReal (shiftA_add_shiftB n)
    have hγ_dist : ∀ t : ℝ≥0, |(γ t : ℝ) - (t : ℝ)| ≤ (shiftB n : ℝ) := fun t ↦ by
      change |(if t ≤ shiftA n then t / shiftA n else t + shiftB n : ℝ≥0) - (t : ℝ)| ≤ _
      by_cases ht : t ≤ shiftA n
      · simp only [ht, ↓reduceIte, NNReal.coe_div]
        have hdiv_le : (t : ℝ) / (shiftA n : ℝ) ≤ 1 :=
          (div_le_one (NNReal.coe_pos.mpr ha_pos)).mpr (NNReal.coe_le_coe.mpr ht)
        have h1a : 1 - (shiftA n : ℝ) = (shiftB n : ℝ) := by linarith
        have heq : (t : ℝ) / (shiftA n : ℝ) - (t : ℝ) =
            ((t : ℝ) / (shiftA n : ℝ)) * (shiftB n : ℝ) := by
          rw [← h1a]; field_simp [(NNReal.coe_pos.mpr ha_pos).ne']
        rw [heq, abs_of_nonneg (mul_nonneg (div_nonneg (NNReal.coe_nonneg t)
          (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _))]
        exact mul_le_of_le_one_left (NNReal.coe_nonneg _) hdiv_le
      · simp only [ht, ↓reduceIte, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    have hγ_val : ∀ t : ℝ≥0, x₀ (γ t) = x n t := fun t ↦ by
      have hge_iff : 1 ≤ γ t ↔ shiftA n ≤ t := by
        change 1 ≤ (if t ≤ shiftA n then t / shiftA n else t + shiftB n) ↔ shiftA n ≤ t
        by_cases ht : t ≤ shiftA n
        · simp only [ht, ↓reduceIte, one_le_div ha_pos]
        · have hat : shiftA n ≤ t := (not_le.mp ht).le
          simp only [ht, ↓reduceIte, hat, iff_true]
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
          linarith [NNReal.coe_lt_coe.mpr (not_le.mp ht)]
      simp only [x₀, x, coe_mk, hge_iff]
    have hb_lt : (shiftB n : ℝ) < ε := by
      rw [shiftB_coe]
      exact (one_div_le_one_div_of_le (by positivity)
        (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)).trans_lt hN
    refine ⟨γ, (max_le (timeDistortion_le fun t _ ↦ hγ_dist t)
      (distSupAt_le fun t _ ↦ by rw [hγ_val t, dist_self]; exact
          (shiftB n).val_nonneg)).trans_lt hb_lt⟩
  have hrev_x0 : timeReversalAt 1 x₀ = 0 := by
    ext s; by_cases hs : s < 1
    · rw [timeReversalAt_apply_of_lt _ hs, zero_apply]
      refine x₀.leftLim_eq_of_tendsto_nhdsLT (tsub_pos_of_lt hs) (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hlt : u < 1 := lt_of_lt_of_le hu tsub_le_self
      change (0 : ℝ) = if (1 : ℝ≥0) ≤ u then 1 else 0
      split_ifs with h <;> first | exact absurd hlt (not_lt.mpr h) | rfl
    · simp [timeReversalAt_apply_of_le _ (not_lt.mp hs), x₀]
  have h0_tendsto :=
    continuous_eval_zero_nnreal.continuousAt.tendsto.comp (hc.tendsto.comp hx_tendsto)
  have h0_const : (fun n : ℕ ↦ timeReversalAt 1 (x n) 0) = fun _ ↦ 1 := by
    ext n; simp only [timeReversalAt_apply_of_lt _ zero_lt_one, tsub_zero]
    refine (x n).leftLim_eq_of_tendsto_nhdsLT zero_lt_one (tendsto_const_nhds.congr' ?_)
    have ha_lt : shiftA n < 1 := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_one, shiftA_coe]
      linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with u hu
    change (1 : ℝ) = if shiftA n ≤ u then 1 else 0
    split_ifs with h <;> first | rfl | exact absurd hu.1.le h
  rw [hrev_x0] at h0_tendsto
  change Tendsto (fun n : ℕ ↦ timeReversalAt 1 (x n) 0) atTop (𝓝 ((0 : SkorokhodSpace ℝ) 0))
    at h0_tendsto
  rw [h0_const, zero_apply] at h0_tendsto
  exact zero_ne_one (tendsto_nhds_unique h0_tendsto tendsto_const_nhds)

end BridgeTheorems

end SkorokhodSpace

end ProbabilityTheory
