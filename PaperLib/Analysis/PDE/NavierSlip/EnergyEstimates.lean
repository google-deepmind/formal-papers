module

public import PaperLib.Analysis.PDE.ChannelStokes.StripEmbeddings
public import PaperLib.Analysis.PDE.NavierSlip.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Channel Slab Energy, Trace, and Shear Estimates

Periodic $H^2 \hookrightarrow L^\infty$ Sobolev embedding on channel slabs, convective $H^2$ and
$L^2$ bilinear estimates, Stokes–Navier-slip integration by parts, boundary trace inequalities on
$\mathbb{R} \times [-1, 1]$, convective skew-symmetry and Young's-inequality difference bounds,
and global nonlinear planar and cosine shear eigenmode solutions (standard Lean axioms).

## Main declarations

* `NavierSlip.periodicSupConst`, `NavierSlip.tendsto_interior_pt2`,
  `NavierSlip.seq_interior_mem_channelStrip`, `NavierSlip.norm_le_mul_cellH2Norm`,
  `NavierSlip.cellL2Norm_directionalConvection_le`: periodic $H^2$ supremum embedding and
  bilinear convective $H^2$ bound.
* `NavierSlip.periodicCell_integral_div_eq`, `NavierSlip.pointwiseDiv_eq_coord_sum`,
  `NavierSlip.continuousOn_laplacian_of_contDiffOn`, `NavierSlip.continuousOn_sum_fderiv_sq`,
  `NavierSlip.periodicCell_stokes_ibp`: divergence theorem on the period cell and
  Stokes–Navier-slip integration by parts.
* `NavierSlip.oneD_trace_sq_le`, `NavierSlip.periodicCell_boundary_trace_le`: $1\mathrm{D}$
  and periodic slab boundary trace inequalities.
* `NavierSlip.convective_ibp_skew`, `NavierSlip.abs_integral_convective_diff_le`: convective
  skew-symmetry and energy-dissipation difference bound.
* `NavierSlip.isGlobalPeriodicNavierSlipSolution_planarShear`,
  `NavierSlip.isGlobalPeriodicNavierSlipSolution_cosShear`: nonlinear planar shear eigenmode and
  cosine shear base-case global solutions.

## References

* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace NavierSlip

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def prodToE2 : ℝ × ℝ ≃ᵐ E2 :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToE2_apply (q : ℝ × ℝ) : prodToE2 q = pt2 q.1 q.2 := by
  ext i; fin_cases i <;> simp [prodToE2]

private theorem measurePreserving_prodToE2 :
    MeasurePreserving prodToE2 (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

private theorem integrable_norm_sq_of_memLp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  simpa using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

/-! ### Slice norm-splitting, periodic $H^2 \hookrightarrow L^\infty$, and convective bounds -/

private theorem lp_norm_sq_slice_le_add {F : Type*} [NormedAddCommGroup F]
    {c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e)
    (f : Lp F 2 (volume.restrict (channelSlice c e : Set _)))
    (f₁ : Lp F 2 (volume.restrict (channelSlice c d : Set _)))
    (f₂ : Lp F 2 (volume.restrict (channelSlice d e : Set _)))
    (hf₁ : (f₁ : E2 → F) =ᵐ[volume.restrict (channelSlice c d : Set _)] f)
    (hf₂ : (f₂ : E2 → F) =ᵐ[volume.restrict (channelSlice d e : Set _)] f) :
    ‖f‖ ^ 2 ≤ ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 := by
  let Sce : Set E2 := channelSlice c e; let Scd : Set E2 := channelSlice c d
  let Sde : Set E2 := channelSlice d e
  have hline : volume (Sce \ (Scd ∪ Sde)) = 0 := measure_mono_null
    (t := prodToE2.symm ⁻¹' (({d} : Set ℝ) ×ˢ Ioo (-1 : ℝ) 1)) (fun x ⟨hx, hnot⟩ ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
      rcases lt_trichotomy (x 0) d with h | hxd | h
      · exact absurd (Or.inl (mem_channelSlice_iff.2 ⟨hx.1, h, hx.2.2⟩)) hnot
      · rw [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, show prodToE2.symm x =
          (x 0, x 1) from prodToE2.injective (by rw [prodToE2.apply_symm_apply, prodToE2_apply,
            pt2_coords])]; exact ⟨hxd, hx.2.2⟩
      · exact absurd (Or.inr (mem_channelSlice_iff.2 ⟨h, hx.2.1, hx.2.2⟩)) hnot)
    (by rw [measurePreserving_prodToE2.symm.measure_preimage ((measurableSet_singleton d).prod
      measurableSet_Ioo).nullMeasurableSet, Measure.prod_prod]; simp)
  have hae : (Scd ∪ Sde : Set _) =ᵐ[volume] Sce := ae_eq_set.2
    ⟨measure_mono_null (sdiff_eq_empty.2 (union_subset (channelSlice_mono le_rfl hde)
      (channelSlice_mono hcd le_rfl)) ▸ Subset.rfl) measure_empty, hline⟩
  have hint := integrable_norm_sq_of_memLp (Lp.memLp f)
  have heq {S} (f' : Lp F 2 (volume.restrict S)) (h : (f' : E2 → F) =ᵐ[volume.restrict S] f) :
      ∫ x in S, ‖f x‖ ^ 2 = ‖f'‖ ^ 2 :=
    (integral_congr_ae (by filter_upwards [h] with x hx; rw [hx])).symm.trans
      (Lp.integral_norm_sq_eq_norm_sq f')
  rw [← Lp.integral_norm_sq_eq_norm_sq f]; change ∫ x in Sce, ‖f x‖ ^ 2 ≤ _
  rw [← setIntegral_congr_set hae, setIntegral_union (Set.disjoint_left.2 fun x h1 h2 ↦ by
        rw [SetLike.mem_coe, mem_channelSlice_iff] at h1 h2; linarith [h1.2.1, h2.1])
      (measurableSet_channelSlice d e) (IntegrableOn.mono_set hint (channelSlice_mono le_rfl hde))
      (IntegrableOn.mono_set hint (channelSlice_mono hcd le_rfl)), heq f₁ hf₁, heq f₂ hf₂]

private theorem wkp_norm_sq_slice_le_add : ∀ (m : ℕ) {c d e : ℝ} (hcd : c ≤ d) (hde : d ≤ e)
    (u : Wkp volume (channelSlice c e) 2 m), ‖u‖ ^ 2 ≤
      ‖Wkp.restrictL (channelSlice_mono le_rfl hde) m u‖ ^ 2 +
      ‖Wkp.restrictL (channelSlice_mono hcd le_rfl) m u‖ ^ 2
  | 0, _, _, _, hcd, hde, u => lp_norm_sq_slice_le_add hcd hde u _ _
      (by simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae _ 0 u)
      (by simpa only [Wkp.value_zero] using Wkp.value_restrictL_ae _ 0 u)
  | m + 1, c, d, e, hcd, hde, u => by
      set h₁ := channelSlice_mono (a₁ := c) (a₂ := c) le_rfl hde
      set h₂ := channelSlice_mono (b₁ := e) (b₂ := e) hcd le_rfl
      have hlow := wkp_norm_sq_slice_le_add m hcd hde (Wkp.lowerOrder m u)
      have hgr := lp_norm_sq_slice_le_add hcd hde (Wkp.iteratedGradient m u) _ _
        (Wkp.iteratedGradient_restrictL_ae h₁ m u) (Wkp.iteratedGradient_restrictL_ae h₂ m u)
      rw [← Wkp.lowerOrder_restrictL h₁ m u, ← Wkp.lowerOrder_restrictL h₂ m u] at hlow
      have hn {S : Opens E2} (v : Wkp volume S 2 (m + 1)) :=
        Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m v
      linarith [hn u, hn (Wkp.restrictL h₁ (m + 1) u), hn (Wkp.restrictL h₂ (m + 1) u)]

private theorem norm_sliceWkp_mul_period_sq_le {L : ℝ} (hL : 0 < L) {m : ℕ} {f : E2 → ℝ}
    (hper : IsHorizPeriodic L f) (hf : IsInLocalWkp m f) (k : ℕ) :
    ‖sliceWkp hf 0 (((k + 1 : ℕ) : ℝ) * (2 * Real.pi * L))‖ ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ‖sliceWkp hf 0 (2 * Real.pi * L)‖ ^ 2 := by
  set P := 2 * Real.pi * L; have hP : 0 < P := by positivity
  induction k with
  | zero => rw [Nat.zero_add, Nat.cast_one, one_mul, one_mul]
  | succ n ih =>
      set a := ((n + 1 : ℕ) : ℝ) * P; set b := ((n + 2 : ℕ) : ℝ) * P
      have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith
      have hsplit := wkp_norm_sq_slice_le_add m (by positivity : 0 ≤ a) hab (sliceWkp hf 0 b)
      rw [restrictL_sliceWkp hf le_rfl hab, restrictL_sliceWkp hf (by positivity : 0 ≤ a) le_rfl]
        at hsplit
      have hmp : MeasurePreserving (· + horizShift (-a)) (volume.restrict (channelSlice a b :
          Set _)) (volume.restrict (channelSlice (a + -a) (b + -a) : Set _)) :=
        (preimage_add_horizShift_channelSlice (-a) a b) ▸ (measurePreserving_add_right
          volume _).restrict_preimage (measurableSet_channelSlice _ _)
      have hshift : sliceWkp hf a b =
          translateXSlice (-a) a b m (sliceWkp hf (a + -a) (b + -a)) := by
        refine sliceWkp_eq_of_value_ae_eq _ ?_
        filter_upwards [value_translateXSlice_ae (-a) a b m _,
          hmp.quasiMeasurePreserving.ae (value_sliceWkp_ae hf (a + -a) (b + -a))] with x hx1 hx2
        rw [hx1, hx2, show -a = ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * P by
          dsimp [a, P]; push_cast; ring, hper.add_horizShift_int (-((n + 1 : ℕ) : ℤ)) x]
      rw [hshift, LinearIsometryEquiv.norm_map, add_neg_cancel,
        show b + -a = P by dsimp [a, b]; push_cast; ring] at hsplit
      rw [show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]; linarith

private theorem norm_sliceWkp_unit_le_mul_period {L : ℝ} (hL : 0 < L) {m : ℕ} {f : E2 → ℝ}
    (hper : IsHorizPeriodic L f) (hf : IsInLocalWkp m f) {a : ℝ} (ha0 : 0 ≤ a)
    {N : ℕ} (haN : a + 1 ≤ ((N + 1 : ℕ) : ℝ) * (2 * Real.pi * L)) :
    ‖sliceWkp hf a (a + 1)‖ ≤ ((N + 1 : ℕ) : ℝ) * ‖sliceWkp hf 0 (2 * Real.pi * L)‖ := by
  have hle := Real.sqrt_le_sqrt (norm_sliceWkp_mul_period_sq_le hL hper hf N)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at hle
  have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  exact (show ‖sliceWkp hf a (a + 1)‖ ≤ ‖sliceWkp hf 0 (((N + 1 : ℕ) : ℝ) * (2 * Real.pi * L))‖
    from by rw [← restrictL_sliceWkp hf ha0 haN]; exact Wkp.norm_restrictL_le _ m _).trans
    (hle.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)))

/-- Vertical interior approximation sequence `(x₀, (1 - 1/(n+2)) x₁) → x` as `n → ∞`. -/
theorem tendsto_interior_pt2 (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun n : ℕ ↦ pt2 (x 0) ((1 - 1 / ((n : ℝ) + 2)) * x 1)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x 1) atTop (𝓝 (x 1)) := by
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul tendsto_const_nhds
  simpa only [Function.comp_def, pt2_coords] using
    (contDiff_pt2_uncurry.continuous.tendsto (x 0, x 1)).comp (tendsto_const_nhds.prodMk_nhds h1)

/-- Each point along the interior approximation sequence of `x ∈ closedChannelStrip` lies inside
the open `channelStrip`. -/
theorem seq_interior_mem_channelStrip {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedChannelStrip) (n : ℕ) :
    pt2 (x 0) ((1 - 1 / ((n : ℝ) + 2)) * x 1) ∈
      (channelStrip : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [SetLike.mem_coe, mem_channelStrip_iff]; have hx1 := mem_closedChannelStrip_iff.1 hx
  have hlt1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> simp only [pt2_apply_one] <;>
    nlinarith [(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))]

/-- Dimensionless periodic $H^2 \hookrightarrow L^\infty$ embedding constant on the channel slab
of horizontal period $2\pi L$. -/
def periodicSupConst (L : ℝ) : ℝ :=
  Real.sqrt 2 * ‖sliceH2ToLInftyZero‖ * ((Nat.ceil (2 / (2 * Real.pi * L)) + 2 : ℕ) : ℝ)

/-- Definitional formula for `periodicSupConst`. -/
theorem periodicSupConst_def :
    periodicSupConst = fun L : ℝ ↦
      Real.sqrt 2 * ‖sliceH2ToLInftyZero‖ * ((Nat.ceil (2 / (2 * Real.pi * L)) + 2 : ℕ) : ℝ) := by
  unfold periodicSupConst; rfl

/-- Evaluation formula for `periodicSupConst`. -/
@[simp, grind =]
theorem periodicSupConst_apply (L : ℝ) :
    periodicSupConst L =
      Real.sqrt 2 * ‖sliceH2ToLInftyZero‖ * ((Nat.ceil (2 / (2 * Real.pi * L)) + 2 : ℕ) : ℝ) := by
  unfold periodicSupConst; rfl

/-- Nonnegativity of `periodicSupConst L` for every `L : ℝ`. -/
theorem periodicSupConst_nonneg (L : ℝ) : 0 ≤ periodicSupConst L := by
  rw [periodicSupConst_apply]; positivity

/-- **Periodic 2D $H^2 \hookrightarrow L^\infty$ Supremum Estimate.** Any continuous horizontally
$2\pi L$-periodic vector field in $H^2_{\mathrm{loc}}$ satisfies
`‖v x‖ ≤ (periodicSupConst L + 1) * cellH2Norm L v` on `closedChannelStrip`. -/
theorem norm_le_mul_cellH2Norm {L : ℝ} (hL : 0 < L)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv_cont : ContinuousOn v closedChannelStrip) (hv_per : IsHorizPeriodic L v)
    (hv : IsInChannelH2 v) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedChannelStrip) :
    ‖v x‖ ≤ (periodicSupConst L + 1) * cellH2Norm L v := by
  set P := 2 * Real.pi * L; have hP : 0 < P := by positivity
  set N : ℕ := Nat.ceil (2 / P) + 1
  have hNP : 2 + P ≤ ((N + 1 : ℕ) : ℝ) * P := by
    linarith [(div_le_iff₀ hP).1 (Nat.le_ceil (2 / P)), show ((N + 1 : ℕ) : ℝ) * P =
      (Nat.ceil (2 / P) : ℝ) * P + 2 * P by dsimp [N]; push_cast; ring]
  set K0 := ‖sliceH2ToLInftyZero‖ * ((N + 1 : ℕ) : ℝ) * cellH2Norm L v
  have hK0_nn : 0 ≤ K0 := mul_nonneg (by positivity) (cellH2Norm_nonneg L v)
  have hint_bound : ∀ y ∈ (channelStrip : Set _), ∀ i : Fin 2, |v y i| ≤ K0 := by
    intro y hy i; rw [SetLike.mem_coe, mem_channelStrip_iff] at hy
    set m : ℤ := ⌊(y 0 - 1) / P⌋; set y₁ : ℝ := y 0 - (m : ℝ) * P
    have hy₁_lo : 1 ≤ y₁ := by linarith [(le_div_iff₀ hP).1 (Int.floor_le ((y 0 - 1) / P))]
    have hy₁_hi : y₁ < 1 + P := by
      linarith [(div_lt_iff₀ hP).1 (Int.lt_floor_add_one ((y 0 - 1) / P))]
    set a := y₁ - 1 / 2; set y' := pt2 y₁ (y 1)
    have hy'_eq : v y' = v y := (show y' = y + horizShift (((-m : ℤ) : ℝ) * P) by
      ext j; fin_cases j <;> simp [y', y₁, sub_eq_add_neg]) ▸ hv_per.add_horizShift_int (-m) y
    have hy'_mem : y' ∈ channelSlice a (a + 1) := mem_channelSlice_iff.2 ⟨by simp [y', a],
      by simp [y', a]; linarith, by simpa [y'] using hy.1, by simpa [y'] using hy.2⟩
    set wSlice := sliceWkp (isInChannelH2_iff.1 hv i) a (a + 1)
    have hw_norm : ‖wSlice‖ ≤ ((N + 1 : ℕ) : ℝ) * cellH2Norm L v :=
      (norm_sliceWkp_unit_le_mul_period hL (N := N)
        (isHorizPeriodic_iff.2 fun s t ↦ by dsimp only; rw [isHorizPeriodic_iff.1 hv_per s t])
        (isInChannelH2_iff.1 hv i) (by dsimp [a]; linarith) (by dsimp [a]; linarith)).trans <| by
        rw [← cellH2Vec_apply L hv i, cellH2Norm_of_isInChannelH2 L hv]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (cellH2Vec L hv) i) (by positivity)
    have hae_B : ∀ᵐ z ∂volume.restrict (channelSlice a (a + 1) : Set _), |v z i| ≤ K0 := by
      filter_upwards [Lp.ae_norm_le_norm_top (sliceH2ToLInfty a wSlice),
        sliceH2ToLInfty_ae a wSlice, value_sliceWkp_ae (isInChannelH2_iff.1 hv i) a (a + 1)]
        with z hz1 hz2 hz3
      rw [Real.norm_eq_abs, hz2, hz3] at hz1; exact hz1.trans ((norm_sliceH2ToLInfty_le a
        wSlice).trans (by dsimp [K0]; nlinarith [norm_nonneg sliceH2ToLInftyZero]))
    rw [← hy'_eq]; by_contra hgt; push Not at hgt
    obtain ⟨W, hW_open, hUW⟩ := continuousOn_iff'.1 (continuous_abs.comp_continuousOn
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hv_cont).mono
        ((channelSlice_subset_channelStrip a (a + 1)).trans
          channelStrip_subset_closedChannelStrip))) (Set.Ioi K0) isOpen_Ioi
    exact ((by rw [← hUW, Set.inter_comm] : _ = W ∩ _) ▸ hW_open.inter
      (channelSlice a (a + 1)).isOpen).measure_ne_zero volume ⟨y', hy'_mem, hgt⟩
      (measure_mono_null (fun z hz ↦ Set.mem_inter (not_le.2 hz.2) hz.1)
        (by simpa only [Measure.restrict_apply' (measurableSet_channelSlice a (a + 1))] using
          ae_iff.1 hae_B))
  have hx_comp (i : Fin 2) : |v x i| ≤ K0 := le_of_tendsto
    ((continuous_abs.continuousAt.tendsto.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      i).continuous.continuousAt.tendsto.comp (hv_cont x hx))).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_interior_pt2 x)
        (Filter.Eventually.of_forall fun n ↦ channelStrip_subset_closedChannelStrip
          (seq_interior_mem_channelStrip hx n))))
    (Filter.Eventually.of_forall fun n ↦ hint_bound _ (seq_interior_mem_channelStrip hx n) i)
  have hsq : ‖v x‖ ^ 2 ≤ (periodicSupConst L * cellH2Norm L v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, show periodicSupConst L * cellH2Norm L v =
      Real.sqrt 2 * K0 by rw [periodicSupConst_apply]; dsimp [K0, N, P]; push_cast; ring,
      mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [(sq_le_sq₀ (abs_nonneg _) hK0_nn).2
      (hx_comp 0), (sq_le_sq₀ (abs_nonneg _) hK0_nn).2 (hx_comp 1), sq_abs (v x 0),
      sq_abs (v x 1)]
  nlinarith [cellH2Norm_nonneg L v, (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (periodicSupConst_nonneg L) (cellH2Norm_nonneg L v))).1 hsq]

/-- **Periodic 2D Convective $H^2$ Estimate.** For every $L > 0$, there exists a constant
$C_{\mathrm{conv}} > 0$ depending only on $L$ such that for every open neighborhood
$U \supseteq \mathbb{R} \times [-1, 1]$ and all $2\pi L$-periodic $C^2$ vector fields $u, w$ on
$U$, `cellL2Norm L (directionalConvection u w) ≤ C_conv * cellH2Norm L u * cellH2Norm L w`. -/
theorem cellL2Norm_directionalConvection_le {L : ℝ} (hL : 0 < L) :
    ∃ C_conv : ℝ, 0 < C_conv ∧ ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsOpen U → closedChannelStrip ⊆ U → ContDiffOn ℝ 2 u U → ContDiffOn ℝ 2 w U →
        IsHorizPeriodic L u → IsHorizPeriodic L w →
        cellL2Norm L (directionalConvection u w) ≤ C_conv * cellH2Norm L u * cellH2Norm L w := by
  refine ⟨Real.sqrt 2 * (periodicSupConst L + 1),
    mul_pos (by positivity) (by linarith [periodicSupConst_nonneg L]),
    fun {U u w} hU hstrip hu_cd hw_cd hu_per _ ↦ ?_⟩
  have hu_h2 := isInChannelH2_of_contDiffOn hU hstrip hu_cd
  have hw_h2 := isInChannelH2_of_contDiffOn hU hstrip hw_cd
  let μL := volume.restrict (periodicCell L : Set E2)
  set Mu := (periodicSupConst L + 1) * cellH2Norm L u
  have hMu_nn : 0 ≤ Mu :=
    mul_nonneg (by linarith [periodicSupConst_nonneg L]) (cellH2Norm_nonneg L u)
  have hw_cell (i : Fin 2) : ContDiffOn ℝ 2 (fun z ↦ w z i) (periodicCell L : Set _) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw_cd).mono
      ((periodicCell_subset_closedChannelStrip L).trans hstrip)
  have hw_ae (i : Fin 2) : (Wkp.value 2 (cellH2Vec L hw_h2 i) : E2 → ℝ) =ᵐ[μL] fun z ↦ w z i :=
    cellH2Vec_apply L hw_h2 i ▸
      value_sliceWkp_ae (isInChannelH2_iff.1 hw_h2 i) 0 (2 * Real.pi * L)
  have hw_memLp (i : Fin 2) := Wkp.memLp_iteratedFDeriv_of_contDiffOn 2
    (cellH2Vec L hw_h2 i) (hw_cell i) (hw_ae i) 1 (by norm_num)
  have hconv_int : Integrable (fun x ↦ ‖directionalConvection u w x‖ ^ 2) μL :=
    integrableOn_periodicCell_of_continuousOn L ((((funext fun x ↦ directionalConvection_apply
      u w x : directionalConvection u w = fun x ↦ fderiv ℝ w x (u x)) ▸
      ((hw_cd.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply
        hu_cd.continuousOn)).norm.pow 2).mono hstrip)
  have hpt : ∀ x ∈ (periodicCell L : Set E2), ‖directionalConvection u w x‖ ^ 2 ≤
      Mu ^ 2 * (‖iteratedFDeriv ℝ 1 (fun z ↦ w z 0) x‖ ^ 2 +
        ‖iteratedFDeriv ℝ 1 (fun z ↦ w z 1) x‖ ^ 2) := fun x hx ↦ by
    have hdw := (hw_cd.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hstrip (periodicCell_subset_closedChannelStrip L hx)))
    have hci (i : Fin 2) : |(fderiv ℝ w x (u x)) i| ^ 2 ≤
        Mu ^ 2 * ‖iteratedFDeriv ℝ 1 (fun z ↦ w z i) x‖ ^ 2 := by
      have hc_app : fderiv ℝ (fun z ↦ w z i) x (u x) = (fderiv ℝ w x (u x)) i :=
        DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          hdw.hasFDerivAt).fderiv (u x)
      have h1 : |(fderiv ℝ w x (u x)) i| ≤ ‖iteratedFDeriv ℝ 1 (fun z ↦ w z i) x‖ * Mu := by
        rw [← hc_app, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
        exact (ContinuousLinearMap.le_opNorm _ (u x)).trans (mul_le_mul_of_nonneg_left
          (norm_le_mul_cellH2Norm hL (hu_cd.continuousOn.mono hstrip) hu_per hu_h2
            (periodicCell_subset_closedChannelStrip L hx)) (norm_nonneg _))
      linarith [(sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hMu_nn)).2 h1,
        mul_pow ‖iteratedFDeriv ℝ 1 (fun z ↦ w z i) x‖ Mu 2]
    rw [directionalConvection_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs] at hci ⊢; linarith [hci 0, hci 1]
  have htoLp_le (i : Fin 2) : ‖(hw_memLp i).toLp _‖ ^ 2 ≤ (cellH2Norm L w) ^ 2 := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (MemLp.coeFn_toLp (hw_memLp i))]
    exact (sq_le_sq₀ lpNorm_nonneg (cellH2Norm_nonneg L w)).2
      ((Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 (cellH2Vec L hw_h2 i) (hw_cell i) (hw_ae i) 1
        (by norm_num)).trans ((norm_le_pi_norm (cellH2Vec L hw_h2) i).trans
          (cellH2Norm_of_isInChannelH2 L hw_h2).symm.le))
  have hi_w (i : Fin 2) := integrable_norm_sq_of_memLp (hw_memLp i)
  have hsq_le :
      cellL2NormSq L (directionalConvection u w) ≤ 2 * Mu ^ 2 * (cellH2Norm L w) ^ 2 := by
    rw [cellL2NormSq_apply, ← (setIntegral_channelSlice_eq_iterated (c := 0)
      (d := 2 * Real.pi * L) (by positivity) hconv_int).1]
    refine (integral_mono_ae hconv_int (((hi_w 0).add (hi_w 1)).const_mul (Mu ^ 2))
      ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
        (Filter.Eventually.of_forall hpt))).trans ?_
    rw [integral_const_mul]; simp only [Pi.add_apply]
    rw [integral_add (hi_w 0) (hi_w 1), ← MemLp.norm_toLp_sq (hw_memLp 0),
      ← MemLp.norm_toLp_sq (hw_memLp 1)]
    nlinarith [sq_nonneg Mu, htoLp_le 0, htoLp_le 1]
  rw [cellL2Norm_apply]
  refine (Real.sqrt_le_sqrt (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq_le
    : cellL2NormSq L (directionalConvection u w) ≤
      (Real.sqrt 2 * Mu * cellH2Norm L w) ^ 2)).trans_eq
    (by rw [Real.sqrt_sq (mul_nonneg (by positivity) (cellH2Norm_nonneg L w))]; dsimp [Mu]; ring)

/-! ### Period-cell divergence identity and Stokes–Navier-slip integration by parts -/

/-- Divergence theorem on the periodic channel cell $(0, 2\pi L) \times (-1, 1)$ for a
horizontally $2\pi L$-periodic $C^1$ vector field `F`. -/
theorem periodicCell_integral_div_eq {L : ℝ} (hL : 0 ≤ L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffOn ℝ 1 F U) (hper : IsHorizPeriodic L F) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ((fderiv ℝ F (pt2 x₁ x₂) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 +
        (fderiv ℝ F (pt2 x₁ x₂) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1)) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (F (pt2 x₁ 1) 1 - F (pt2 x₁ (-1)) 1) := by
  let d (j : Fin 2) (x : E2) : ℝ := (fderiv ℝ F x (EuclideanSpace.single j 1)) j
  have hd_cont (j : Fin 2) : ContinuousOn (d j) closedChannelStrip :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).mono hstrip
  have hd_int (j : Fin 2) := integrableOn_periodicCell_of_continuousOn L (hd_cont j)
  have hsum_eq :=
    (setIntegral_channelSlice_eq_iterated (by positivity) ((hd_int 0).add (hd_int 1))).1
  simp only [Pi.add_apply] at hsum_eq
  change (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      (d 0 (pt2 x₁ x₂) + d 1 (pt2 x₁ x₂))) = _
  rw [← hsum_eq, integral_add (hd_int 0) (hd_int 1),
    (setIntegral_channelSlice_eq_iterated (by positivity) (hd_int 0)).2,
    (setIntegral_channelSlice_eq_iterated (by positivity) (hd_int 1)).1, show
      (∫ x₂ in (-1 : ℝ)..1, ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), d 0 (pt2 x₁ x₂)) = 0 from
      (intervalIntegral.integral_congr fun x₂ hx₂ ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx₂
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_coord_pt2_left
          hU hstrip hF 0 s x₂ hx₂) (ContinuousOn.intervalIntegrable fun s _ ↦ ((hd_cont
          0).comp_continuous (contDiff_pt2_uncurry.continuous.comp (continuous_id.prodMk
          continuous_const)) fun _ ↦ mem_closedChannelStrip_iff.2 (by simpa using
          hx₂)).continuousWithinAt), show F (pt2 (2 * Real.pi * L) x₂) 0 = F (pt2 0 x₂) 0 by
          simpa only [zero_add] using congrArg (· 0) (isHorizPeriodic_iff.1 hper 0 x₂),
          sub_self]).trans intervalIntegral.integral_zero, zero_add]
  refine intervalIntegral.integral_congr fun x₁ hx₁ ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hasDerivAt_coord_pt2_right hU
      hstrip hF 1 x₁ y (by rwa [Set.uIcc_of_le (by norm_num)] at hy))
      ((intervalIntegrable_iterated_of_continuousOn hL (hd_cont 1)).1 x₁ hx₁)

/-- Coordinate expansion of the pointwise divergence on `EuclideanSpace ℝ (Fin 2)`. -/
theorem pointwiseDiv_eq_coord_sum
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    pointwiseDiv u x =
      (fderiv ℝ u x (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 +
        (fderiv ℝ u x (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 1 := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two]; simp [EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.single_apply]

private def stokesFluxField (μ : ℝ) (w : E2 → E2) (r : E2 → ℝ) (z : E2) : E2 :=
  let Fi (i : Fin 2) : E2 :=
    (w z i * (fderiv ℝ w z e₀) i) • e₀ + (w z i * (fderiv ℝ w z e₁) i) • e₁
  r z • w z - μ • (Fi 0 + Fi 1)

private theorem stokes_ibp_pointwise {μ : ℝ} {U : Set E2} {w : E2 → E2} {r : E2 → ℝ}
    (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hw_fd_cd : ContDiffOn ℝ 1 (fderiv ℝ w) U) {x : E2} (hx_U : x ∈ U)
    (hdiv0 : (fderiv ℝ w x e₀) 0 + (fderiv ℝ w x e₁) 1 = 0) :
    (fderiv ℝ (stokesFluxField μ w r) x e₀) 0 + (fderiv ℝ (stokesFluxField μ w r) x e₁) 1 =
      ⟪∇ r x - μ • Δ w x, w x⟫_ℝ -
        μ * ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2 := by
  let Fi (i : Fin 2) (z : E2) : E2 :=
    (w z i * (fderiv ℝ w z e₀) i) • e₀ + (w z i * (fderiv ℝ w z e₁) i) • e₁
  have hdr := (hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx_U)
  have hdw :=
    ((hw.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx_U)
  have hdfw := (hw_fd_cd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx_U)
  have hdFi (i : Fin 2) : HasFDerivAt (Fi i) _ x :=
    let hp (j : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      hdw.hasFDerivAt).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hdfw.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))).hasFDerivAt)
    ((hp 0).smul_const e₀).add ((hp 1).smul_const e₁)
  have hFi_div (i : Fin 2) : (fderiv ℝ (Fi i) x e₀) 0 + (fderiv ℝ (Fi i) x e₁) 1 =
      ((fderiv ℝ w x e₀) i) ^ 2 + ((fderiv ℝ w x e₁) i) ^ 2 + w x i *
        ((fderiv ℝ (fun z ↦ fderiv ℝ w z e₀) x e₀) i +
          (fderiv ℝ (fun z ↦ fderiv ℝ w z e₁) x e₁) i) := by rw [(hdFi i).fderiv]; simp; ring
  have hgrad : ⟪∇ r x, w x⟫_ℝ = fderiv ℝ r x e₀ * w x 0 + fderiv ℝ r x e₁ * w x 1 := by
    rw [inner_gradient_left, show w x = w x 0 • e₀ + w x 1 • e₁ by ext k; fin_cases k <;> simp]
    simp [smul_eq_mul, mul_comm]
  have hlap_in : ⟪Δ w x, w x⟫_ℝ = w x 0 * ((fderiv ℝ (fun z ↦ fderiv ℝ w z e₀) x e₀) 0 +
      (fderiv ℝ (fun z ↦ fderiv ℝ w z e₁) x e₁) 0) + w x 1 *
      ((fderiv ℝ (fun z ↦ fderiv ℝ w z e₀) x e₀) 1 +
        (fderiv ℝ (fun z ↦ fderiv ℝ w z e₁) x e₁) 1) := by
    rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdfw,
      PiLp.inner_apply, Fin.sum_univ_two]; simp [EuclideanSpace.basisFun_apply]
  have hfd : fderiv ℝ (stokesFluxField μ w r) x =
      (r x • fderiv ℝ w x + (fderiv ℝ r x).smulRight (w x)) -
        μ • (fderiv ℝ (Fi 0) x + fderiv ℝ (Fi 1) x) :=
    ((hdr.hasFDerivAt.smul hdw.hasFDerivAt).sub (((hdFi 0).differentiableAt.hasFDerivAt.add
      (hdFi 1).differentiableAt.hasFDerivAt).const_smul μ)).fderiv
  rw [inner_sub_left, real_inner_smul_left, hgrad, hlap_in, hfd]
  simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Fin.sum_univ_two]
  have h0 := hFi_div 0; have h1 := hFi_div 1
  dsimp only [e₀, e₁] at h0 h1 hdiv0 ⊢; linear_combination r x * hdiv0 - μ * h0 - μ * h1

/-- Continuity of the vector Laplacian `Δ w` on an open set `U` when `fderiv ℝ w` is `C^1` on
`U`. -/
theorem continuousOn_laplacian_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hU : IsOpen U)
    (hw_fd : ContDiffOn ℝ 1 (fderiv ℝ w) U) : ContinuousOn (Δ w) U := by
  have hpart (j : Fin 2) : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y
      (EuclideanSpace.single j (1 : ℝ))) x (EuclideanSpace.single j (1 : ℝ))) U :=
    ((hw_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j (1 : ℝ)))
      ).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ((hpart 0).add (hpart 1)).congr fun x hx ↦ ?_
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    ((hw_fd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)), Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]

/-- Continuity of the weighted Frobenius squared gradient norm
`μ * ∑ i, ∑ j, ((fderiv ℝ w x (single j 1)) i) ^ 2` on `closedChannelStrip`. -/
theorem continuousOn_sum_fderiv_sq {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hstrip : closedChannelStrip ⊆ U) (hw_fd : ContDiffOn ℝ 1 (fderiv ℝ w) U) (μ : ℝ) :
    ContinuousOn (fun x ↦ μ * ∑ i : Fin 2, ∑ j : Fin 2,
      ((fderiv ℝ w x (EuclideanSpace.single j (1 : ℝ))) i) ^ 2) closedChannelStrip := by
  have hc (i j : Fin 2) : ContinuousOn (fun x ↦
      ((fderiv ℝ w x (EuclideanSpace.single j (1 : ℝ))) i) ^ 2) closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hw_fd.continuousOn.clm_apply continuousOn_const)).pow 2).mono hstrip
  simp only [Fin.sum_univ_two]
  exact continuousOn_const.mul (((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1)))

private theorem contDiffOn_stokesFluxField {μ : ℝ} {U : Set E2} {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U) (hw_fd : ContDiffOn ℝ 1 (fderiv ℝ w) U) :
    ContDiffOn ℝ 1 (stokesFluxField μ w r) U := by
  have hcomp (i j : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    (hw.of_le one_le_two)).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
    (hw_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))))
  have hFi (i : Fin 2) := ((hcomp i 0).smul (contDiffOn_const (c := e₀))).add
    ((hcomp i 1).smul (contDiffOn_const (c := e₁)))
  exact (hr.smul (hw.of_le one_le_two)).sub ((contDiffOn_const (c := μ)).smul
    ((hFi 0).add (hFi 1)))

private theorem intervalIntegrable_pt2_zero_sq {L : ℝ} {U : Set E2}
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    IntervalIntegrable (fun x₁ ↦ (w (pt2 x₁ y) 0) ^ 2) volume 0 (2 * Real.pi * L) :=
  Continuous.intervalIntegrable ((((EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 2)).continuous.comp_continuousOn hw.continuousOn).comp_continuous
    (contDiff_pt2_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ ↦ hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))).pow 2) _ _

/-- **2D Periodic Slab Stokes–Navier-Slip Integration by Parts.** For any $2\pi L$-periodic
divergence-free $C^2$ velocity field $w$ satisfying the Navier-slip boundary conditions and any
$2\pi L$-periodic $C^1$ pressure $r$ on an open neighborhood
$U \supseteq \mathbb{R} \times [-1, 1]$, testing $\nabla r - \mu \Delta w$ against $w$ on the
period cell yields the bulk Dirichlet dissipation minus the boundary slip terms. -/
theorem periodicCell_stokes_ibp {L μ : ℝ} {Ξ : ℝ × ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hL : 0 < L) (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hbc : IsNavierSlipVelocity L μ Ξ w) (hr_per : IsHorizPeriodic L r) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) =
      μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) -
      Ξ.2 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2) -
      Ξ.1 * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2) := by
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hper_w := (isNavierSlipVelocity_iff.1 hbc).1
  have hibp := periodicCell_integral_div_eq hL.le hU hstrip
    (contDiffOn_stokesFluxField (μ := μ) hw hr hw_fd) (isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp only [stokesFluxField, isHorizPeriodic_iff.1 hr_per x₁ x₂,
        isHorizPeriodic_iff.1 hper_w x₁ x₂, isHorizPeriodic_iff.1 hper_w.fderiv x₁ x₂])
  have hcA : ContinuousOn (fun x ↦ ⟪∇ r x - μ • Δ w x, w x⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hr.continuousOn_fderiv_of_isOpen hU le_rfl)).sub ((continuousOn_const (c := μ)).smul
      (continuousOn_laplacian_of_contDiffOn hU hw_fd))).inner hw.continuousOn |>.mono hstrip
  have hiA := intervalIntegrable_iterated_of_continuousOn hL.le hcA
  have hiB :=
    intervalIntegrable_iterated_of_continuousOn hL.le (continuousOn_sum_fderiv_sq hstrip hw_fd μ)
  have hslice : ∀ x₁ ∈ Set.uIcc 0 (2 * Real.pi * L),
      (∫ x₂ in (-1 : ℝ)..1, ((fderiv ℝ (stokesFluxField μ w r) (pt2 x₁ x₂) e₀) 0 +
        (fderiv ℝ (stokesFluxField μ w r) (pt2 x₁ x₂) e₁) 1)) =
      (∫ x₂ in (-1 : ℝ)..1, ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) -
      ∫ x₂ in (-1 : ℝ)..1, μ * ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2 := fun x₁ hx₁ ↦ by
    rw [← intervalIntegral.integral_sub (hiA.1 x₁ hx₁) (hiB.1 x₁ hx₁)]
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
    have hx_cs : pt2 x₁ x₂ ∈ (channelStrip : Set _) := mem_channelStrip_iff.2 (by simpa using hx₂)
    exact stokes_ibp_pointwise hU hw hr hw_fd
      (hstrip (channelStrip_subset_closedChannelStrip hx_cs))
      (by simpa only [pointwiseDiv_eq_coord_sum] using hdiv.pointwiseDiv_eq_zero hx_cs)
  rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_sub hiA.2 hiB.2] at hibp
  simp_rw [intervalIntegral.integral_const_mul] at hibp
  have hbdry (x₁ : ℝ) : stokesFluxField μ w r (pt2 x₁ 1) 1 -
      stokesFluxField μ w r (pt2 x₁ (-1)) 1 = -(Ξ.2 * (w (pt2 x₁ 1) 0) ^ 2 +
        Ξ.1 * (w (pt2 x₁ (-1)) 0) ^ 2) := by
    have hs := (isNavierSlipVelocity_iff.1 hbc).2 x₁
    have hval (y : ℝ) (hy0 : w (pt2 x₁ y) 1 = 0) (hyI : y ∈ Set.Icc (-1 : ℝ) 1) :
        stokesFluxField μ w r (pt2 x₁ y) 1 =
          -μ * (w (pt2 x₁ y) 0 * deriv (fun s ↦ w (pt2 x₁ s) 0) y) := by
      simp [stokesFluxField, hy0,
        (hasDerivAt_coord_pt2_right hU hstrip (hw.of_le one_le_two) 0 x₁ y hyI).deriv.symm]
    rw [hval 1 hs.1 ⟨by norm_num, le_rfl⟩, hval (-1) hs.2.1 ⟨le_rfl, by norm_num⟩]
    linear_combination -(w (pt2 x₁ 1) 0) * hs.2.2.2.2.1 + (w (pt2 x₁ (-1)) 0) * hs.2.2.2.2.2
  have hbd {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :=
    (intervalIntegrable_pt2_zero_sq (L := L) hstrip (hw.of_le one_le_two) hy).const_mul c
  rw [intervalIntegral.integral_congr fun x₁ _ ↦ hbdry x₁, intervalIntegral.integral_neg,
    intervalIntegral.integral_add (hbd ⟨by norm_num, le_rfl⟩ _) (hbd ⟨le_rfl, by norm_num⟩ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hibp; linarith

/-! ### Trace inequalities and convective skew-symmetry and difference bounds -/

/-- **1D Trace Interpolation Inequality on `[-1, 1]`.** For any `C^1` function `g` on an open
neighborhood `V ⊇ [-1, 1]` and every `ε > 0`, `g 1 ^ 2 + g (-1) ^ 2` is bounded by
`ε * ∫ y in (-1)..1, (deriv g y) ^ 2 + (1 + 4 / ε) * ∫ y in (-1)..1, (g y) ^ 2`. -/
theorem oneD_trace_sq_le {g : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V)
    (hI : Set.Icc (-1 : ℝ) 1 ⊆ V) (hg : ContDiffOn ℝ 1 g V) (ε : ℝ) (hε : 0 < ε) :
    g 1 ^ 2 + g (-1) ^ 2 ≤ ε * (∫ y in (-1 : ℝ)..1, (deriv g y) ^ 2) +
      (1 + 4 / ε) * (∫ y in (-1 : ℝ)..1, (g y) ^ 2) := by
  have hd_cont := (hg.continuousOn_deriv_of_isOpen hV le_rfl).mono hI
  have hg_cont := hg.continuousOn.mono hI
  have hig1 : IntervalIntegrable (fun y ↦ |g y| * |deriv g y|) volume (-1) 1 :=
    (hg_cont.abs.mul hd_cont.abs).intervalIntegrable_of_Icc (by norm_num)
  have hid : IntervalIntegrable (fun y ↦ (deriv g y) ^ 2) volume (-1) 1 :=
    (hd_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  have hig : IntervalIntegrable (fun y ↦ (g y) ^ 2) volume (-1) 1 :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc (by norm_num)
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(-1 : ℝ), by norm_num, by norm_num⟩
    (hg_cont.pow 2)
  have hgc_le : 2 * (g c) ^ 2 ≤ ∫ y in (-1 : ℝ)..1, (g y) ^ 2 :=
    (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring : (2 : ℝ) * (g c) ^ 2 =
      ∫ _ in (-1 : ℝ)..1, (g c) ^ 2) ▸ intervalIntegral.integral_mono_on (by norm_num)
      (continuousOn_const.intervalIntegrable_of_Icc (by norm_num)) hig fun _ hy ↦ hmin hy
  have hpt (b : ℝ) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
      (g b) ^ 2 ≤ (g c) ^ 2 + 2 * ∫ y in (-1 : ℝ)..1, |g y| * |deriv g y| := by
    have hftc : (g b) ^ 2 - (g c) ^ 2 = ∫ y in c..b, 2 * g y * deriv g y := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ (g y) ^ 2)
        (fun y hy ↦ ?_) ?_).symm
      · convert ((hg.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hI
          (Set.uIcc_subset_Icc hc hb hy)))).hasDerivAt.pow 2 using 1; ring
      · exact (((continuousOn_const.mul hg_cont).mul hd_cont).intervalIntegrable_of_Icc
          (by norm_num)).mono_set
          (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ Set.uIcc_subset_Icc hc hb)
    have habs : ∫ y in c..b, 2 * g y * deriv g y ≤
        2 * ∫ y in (-1 : ℝ)..1, |g y| * |deriv g y| := by
      have hid_abs {u v : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hv : v ∈ Set.Icc (-1 : ℝ) 1)
          (huv : u ≤ v) : ∫ y in u..v, |2 * g y * deriv g y| ≤
            2 * ∫ y in (-1 : ℝ)..1, |g y| * |deriv g y| := by
        simp_rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
          intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le (by norm_num)]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hig1.1 (Filter.Eventually.of_forall
          fun _ ↦ by positivity) (Filter.Eventually.of_forall fun _ hx ↦
            Set.Ioc_subset_Ioc hu.1 hv.2 hx)) (by norm_num)
      rcases le_total c b with h | h
      · exact (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs h).trans
          (hid_abs hc hb h))
      · rw [intervalIntegral.integral_symm b c]; exact (neg_le_abs _).trans
          ((intervalIntegral.abs_integral_le_integral_abs h).trans (hid_abs hb hc h))
    linarith
  have hyoung : 4 * ∫ y in (-1 : ℝ)..1, |g y| * |deriv g y| ≤
      ε * (∫ y in (-1 : ℝ)..1, (deriv g y) ^ 2) + (4 / ε) * (∫ y in (-1 : ℝ)..1, (g y) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (hid.const_mul ε) (hig.const_mul (4 / ε))]
    refine intervalIntegral.integral_mono_on (by norm_num) (hig1.const_mul 4)
      ((hid.const_mul ε).add (hig.const_mul (4 / ε))) fun y _ ↦ le_of_mul_le_mul_left (by
        rw [mul_add, (by field_simp [hε.ne'] : ε * ((4 / ε) * (g y) ^ 2) = 4 * (g y) ^ 2)]
        linarith [sq_nonneg (ε * |deriv g y| - 2 * |g y|), show (ε * |deriv g y| - 2 * |g y|) ^ 2
          = ε * (ε * deriv g y ^ 2) + 4 * g y ^ 2 - ε * (4 * (|g y| * |deriv g y|)) by
            simp only [sub_sq, mul_pow, sq_abs]; ring]) hε
  linarith [hpt 1 ⟨by norm_num, le_rfl⟩, hpt (-1) ⟨le_rfl, by norm_num⟩, hgc_le, hyoung]

/-- **Periodic Slab Boundary Trace Inequality.** Integrating `oneD_trace_sq_le` along
`[0, 2πL]` bounds the tangential boundary $L^2$ trace on `x₂ = ±1` by `ε` times the vertical
derivative energy plus `(1 + 4 / ε)` times `cellL2NormSq L w`. -/
theorem periodicCell_boundary_trace_le {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffOn ℝ 1 w U) (ε : ℝ) (hε : 0 < ε) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2) ≤
      ε * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0) ^ 2) +
      (1 + 4 / ε) * cellL2NormSq L w := by
  have hw0 : ContDiffOn ℝ 1 (fun z ↦ w z 0) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hw
  have hc_der : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₁) 0) ^ 2) closedChannelStrip :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hw.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).pow 2).mono
      hstrip)
  have hid := intervalIntegrable_iterated_of_continuousOn hL.le hc_der
  have hiw := intervalIntegrable_iterated_of_continuousOn hL.le
    (show ContinuousOn (fun z ↦ ‖w z‖ ^ 2) _ from (hw.continuousOn.norm.pow 2).mono hstrip)
  have hi_top := intervalIntegrable_pt2_zero_sq (L := L) hstrip hw ⟨by norm_num, le_rfl⟩
  have hi_bot := intervalIntegrable_pt2_zero_sq (L := L) hstrip hw ⟨le_rfl, by norm_num⟩
  rw [← intervalIntegral.integral_add hi_top hi_bot, cellL2NormSq_apply,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hid.2.const_mul ε) (hiw.2.const_mul (1 + 4 / ε))]
  refine intervalIntegral.integral_mono_on (by positivity) (hi_top.add hi_bot)
    ((hid.2.const_mul ε).add (hiw.2.const_mul (1 + 4 / ε))) fun x₁ hx₁ ↦ ?_
  let V : Set ℝ := (fun y : ℝ ↦ pt2 x₁ y) ⁻¹' U
  have hV : IsOpen V :=
    hU.preimage (contDiff_pt2_uncurry.continuous.comp (continuous_const.prodMk continuous_id))
  have hI : Set.Icc (-1 : ℝ) 1 ⊆ V :=
    fun y hy ↦ hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))
  have hg : ContDiffOn ℝ 1 (fun y ↦ w (pt2 x₁ y) 0) V := hw0.comp ((contDiff_pt2_uncurry.comp
    (contDiff_const.prodMk contDiff_id)).of_le (by simp)).contDiffOn (fun _ hy ↦ hy)
  have hi_der : ∫ y in (-1 : ℝ)..1, (deriv (fun s ↦ w (pt2 x₁ s) 0) y) ^ 2 =
      ∫ y in (-1 : ℝ)..1, ((fderiv ℝ w (pt2 x₁ y) e₁) 0) ^ 2 :=
    intervalIntegral.integral_congr fun y hy ↦ by rw [(hasDerivAt_coord_pt2_right hU hstrip hw 0
      x₁ y (by rwa [Set.uIcc_of_le (by norm_num)] at hy)).deriv]
  have hi_sq : ∫ y in (-1 : ℝ)..1, (w (pt2 x₁ y) 0) ^ 2 ≤
      ∫ y in (-1 : ℝ)..1, ‖w (pt2 x₁ y)‖ ^ 2 := intervalIntegral.integral_mono_on (by norm_num)
    (((hg.continuousOn.mono hI).pow 2).intervalIntegrable_of_Icc (by norm_num))
    (hiw.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun y _ ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖w (pt2 x₁ y) 1‖]
  nlinarith [oneD_trace_sq_le hV hI hg ε hε, hi_der, hi_sq, hε.le,
    show (0 : ℝ) ≤ 1 + 4 / ε by positivity]

private def convFluxField (u₂ w : E2 → E2) (z : E2) : E2 := ⟪u₂ z, w z⟫_ℝ • w z

/-- **Convective Skew-Symmetry on the Periodic Slab.** For a horizontally $2\pi L$-periodic,
divergence-free, impermeable $C^1$ difference field `w` and a $2\pi L$-periodic $C^1$ field `u₂`,
integrating `⟪directionalConvection w u₂, w⟫` over `periodicCell L` negates to
`⟪directionalConvection w w, u₂⟫`. -/
theorem convective_ibp_skew {L : ℝ} (hL : 0 < L) {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u₂ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₂ : ContDiffOn ℝ 1 u₂ U) (hw : ContDiffOn ℝ 1 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_per : IsHorizPeriodic L w) (hu₂_per : IsHorizPeriodic L u₂)
    (hw_top : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0) (hw_bot : ∀ x₁ : ℝ, w (pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection w u₂ (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) =
      -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w w (pt2 x₁ x₂), u₂ (pt2 x₁ x₂)⟫_ℝ) := by
  have hflux_cd : ContDiffOn ℝ 1 (convFluxField u₂ w) U := (hu₂.inner ℝ hw).smul hw
  have hibp := periodicCell_integral_div_eq hL.le hU hstrip hflux_cd (isHorizPeriodic_iff.2 fun
    x₁ x₂ ↦ by simp only [convFluxField, isHorizPeriodic_iff.1 hu₂_per x₁ x₂,
      isHorizPeriodic_iff.1 hw_per x₁ x₂])
  have hrhs0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (convFluxField u₂ w (pt2 x₁ 1) 1 -
      convFluxField u₂ w (pt2 x₁ (-1)) 1)) = 0 := (intervalIntegral.integral_congr fun x₁ _ ↦
    by simp [convFluxField, hw_top x₁, hw_bot x₁]).trans intervalIntegral.integral_zero
  rw [hrhs0] at hibp
  have hpt : ∀ x ∈ (periodicCell L : Set E2),
      (fderiv ℝ (convFluxField u₂ w) x e₀) 0 + (fderiv ℝ (convFluxField u₂ w) x e₁) 1 =
        ⟪directionalConvection w u₂ x, w x⟫_ℝ + ⟪directionalConvection w w x, u₂ x⟫_ℝ := by
    intro x hx; have hxU := hstrip (periodicCell_subset_closedChannelStrip L hx)
    have hdu := (hu₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hdw := (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hin := hdu.hasFDerivAt.inner ℝ hdw.hasFDerivAt
    have htot : fderiv ℝ (convFluxField u₂ w) x =
        ⟪u₂ x, w x⟫_ℝ • fderiv ℝ w x + (fderiv ℝ (fun z ↦ ⟪u₂ z, w z⟫_ℝ) x).smulRight (w x) :=
      (hin.smul hdw.hasFDerivAt).fderiv.trans (by rw [hin.fderiv])
    have hdiv0 : (fderiv ℝ w x e₀) 0 + (fderiv ℝ w x e₁) 1 = 0 := by
      simpa only [pointwiseDiv_eq_coord_sum] using
        hdiv.pointwiseDiv_eq_zero (channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx)
    have hinner_d (v : E2) : fderiv ℝ (fun z ↦ ⟪u₂ z, w z⟫_ℝ) x v = ⟪u₂ x, fderiv ℝ w x v⟫_ℝ +
        ⟪fderiv ℝ u₂ x v, w x⟫_ℝ := by rw [hin.fderiv]; simp only [ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    have hw_exp : w x = w x 0 • e₀ + w x 1 • e₁ := by ext k; fin_cases k <;> simp
    have hmap (f : E2 → E2) : fderiv ℝ f x (w x) = w x 0 • fderiv ℝ f x e₀ + w x 1 •
        fderiv ℝ f x e₁ := by conv_lhs => rw [hw_exp, map_add, map_smul, map_smul]
    have hinn (a b : E2) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [htot, directionalConvection_apply, directionalConvection_apply, hmap u₂, hmap w]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hinner_d e₀, hinner_d e₁]; simp only [hinn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (u₂ x 0 * w x 0 + u₂ x 1 * w x 1) * hdiv0
  have hc_conv (f : E2 → E2) (hf : ContDiffOn ℝ 1 f U) := ((funext fun z ↦
    directionalConvection_apply w f z : directionalConvection w f = fun z ↦ fderiv ℝ f z (w z)) ▸
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hw.continuousOn)).mono hstrip
  have hiA := integrableOn_periodicCell_of_continuousOn L
    ((hc_conv u₂ hu₂).inner (hw.continuousOn.mono hstrip))
  have hiB := integrableOn_periodicCell_of_continuousOn L
    ((hc_conv w hw).inner (hu₂.continuousOn.mono hstrip))
  have hcF (j : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
    ((hflux_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ))))).mono hstrip
  have hiF : IntegrableOn (fun z ↦ (fderiv ℝ (convFluxField u₂ w) z e₀) 0 +
      (fderiv ℝ (convFluxField u₂ w) z e₁) 1) (periodicCell L : Set E2) volume :=
    integrableOn_periodicCell_of_continuousOn L ((hcF 0).add (hcF 1))
  rw [← (setIntegral_channelSlice_eq_iterated (by positivity) hiA).1,
    ← (setIntegral_channelSlice_eq_iterated (by positivity) hiB).1]
  rw [← (setIntegral_channelSlice_eq_iterated (by positivity) hiF).1] at hibp
  linarith [hibp, (integral_add hiA hiB).symm ▸ setIntegral_congr_fun
    (measurableSet_channelSlice _ _) hpt]

private theorem norm_fderiv_sq_eq_sum (T : E2 →L[ℝ] E2) (v : E2) :
    ‖T v‖ ^ 2 ≤
      (∑ i : Fin 2, ∑ j : Fin 2, ((T (EuclideanSpace.single j 1)) i) ^ 2) * ‖v‖ ^ 2 := by
  have hv : v = v 0 • e₀ + v 1 • e₁ := by ext k; fin_cases k <;> simp
  have hTv (i : Fin 2) : (T v) i = v 0 * (T e₀) i + v 1 * (T e₁) i := by
    conv_lhs => rw [hv, map_add, map_smul, map_smul]; simp [mul_comm]
  have hcs (i : Fin 2) :
      ((T v) i) ^ 2 ≤ (((T e₀) i) ^ 2 + ((T e₁) i) ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
    rw [hTv i]; nlinarith [sq_nonneg (v 0 * (T e₁) i - v 1 * (T e₀) i)]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hcs ⊢; linarith [hcs 0, hcs 1]

/-- **Convective Difference Energy Bound.** Combining skew-symmetry, the periodic
$H^2 \hookrightarrow L^\infty$ estimate, and Young's inequality absorbs the gradient term of
`w = u₁ - u₂` with weight `μ / 2` and leaves a `cellL2NormSq L w` term weighted by
`((periodicSupConst L + 1) * cellH2Norm L u₂) ^ 2 / (2 * μ)`. -/
theorem abs_integral_convective_diff_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u₂ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu₂ : ContDiffOn ℝ 2 u₂ U) (hw : ContDiffOn ℝ 2 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hw_per : IsHorizPeriodic L w) (hw_top : ∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0)
    (hw_bot : ∀ x₁ : ℝ, w (pt2 x₁ (-1)) 1 = 0) (hu₂_per : IsHorizPeriodic L u₂) :
    |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w u₂ (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ| ≤
      (μ / 2) * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) +
      (((periodicSupConst L + 1) * cellH2Norm L u₂) ^ 2 / (2 * μ)) * cellL2NormSq L w := by
  rw [convective_ibp_skew hL hU hstrip (hu₂.of_le one_le_two) (hw.of_le one_le_two)
    hdiv hw_per hu₂_per hw_top hw_bot, abs_neg]
  set M := (periodicSupConst L + 1) * cellH2Norm L u₂
  have hM_nn : 0 ≤ M :=
    mul_nonneg (by linarith [periodicSupConst_nonneg L]) (cellH2Norm_nonneg L u₂)
  have hu₂_h2 := isInChannelH2_of_contDiffOn hU hstrip hu₂
  let d2 (z : E2) : ℝ :=
    (μ / 2) * ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w z (EuclideanSpace.single j 1)) i) ^ 2
  let w2 (z : E2) : ℝ := (M ^ 2 / (2 * μ)) * ‖w z‖ ^ 2
  have hc_orig : ContinuousOn (fun z ↦ ⟪directionalConvection w w z, u₂ z⟫_ℝ)
      closedChannelStrip := (((funext fun z ↦ directionalConvection_apply w w z :
    directionalConvection w w = fun z ↦ fderiv ℝ w z (w z)) ▸ ((hw.continuousOn_fderiv_of_isOpen
    hU one_le_two).clm_apply hw.continuousOn)).inner hu₂.continuousOn).mono hstrip
  have hpt : ∀ z ∈ (periodicCell L : Set E2),
      |⟪directionalConvection w w z, u₂ z⟫_ℝ| ≤ d2 z + w2 z := fun z hz ↦ by
    have hin : |⟪directionalConvection w w z, u₂ z⟫_ℝ| ≤ ‖fderiv ℝ w z (w z)‖ * M := by
      rw [directionalConvection_apply, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_le_mul_cellH2Norm hL
        (hu₂.continuousOn.mono hstrip) hu₂_per hu₂_h2
        (periodicCell_subset_closedChannelStrip L hz)) (norm_nonneg _))
    set D := ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w z (EuclideanSpace.single j 1)) i) ^ 2
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : (‖fderiv ℝ w z (w z)‖ * M) ^ 2 ≤ (D * ‖w z‖ ^ 2) * M ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (norm_fderiv_sq_eq_sum _ _) (sq_nonneg M)
    have hsq_D := Real.sq_sqrt hD_nn
    have hm1 : ‖fderiv ℝ w z (w z)‖ * M ≤ Real.sqrt D * ‖w z‖ * M := by
      nlinarith [sq_nonneg (Real.sqrt D * ‖w z‖ * M), (by rw [mul_pow, mul_pow, hsq_D] :
        (Real.sqrt D * ‖w z‖ * M) ^ 2 = (D * ‖w z‖ ^ 2) * M ^ 2),
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg D) (norm_nonneg (w z))) hM_nn]
    have hle2 : 2 * (Real.sqrt D * ‖w z‖ * M) ≤ μ * D + (M ^ 2 / μ) * ‖w z‖ ^ 2 :=
      le_of_mul_le_mul_left (by
        rw [mul_add, (by field_simp [hμ.ne'] : μ * ((M ^ 2 / μ) * ‖w z‖ ^ 2) = M ^ 2 * ‖w z‖ ^ 2)]
        linarith [sq_nonneg (μ * Real.sqrt D - M * ‖w z‖),
          show (μ * Real.sqrt D - M * ‖w z‖) ^ 2 =
            μ * (μ * D) + M ^ 2 * ‖w z‖ ^ 2 - μ * (2 * (Real.sqrt D * ‖w z‖ * M)) by
            rw [sub_sq, mul_pow, mul_pow, hsq_D]; ring]) hμ
    have h3 : w2 z = (M ^ 2 / μ * ‖w z‖ ^ 2) / 2 := by dsimp [w2]; ring
    dsimp [d2, D] at *; linarith
  have hP : 0 ≤ 2 * Real.pi * L := by positivity
  have hi_d2 := integrableOn_periodicCell_of_continuousOn L (continuousOn_sum_fderiv_sq hstrip
    (hw.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)) (μ / 2))
  have hi_w2 : IntegrableOn w2 (periodicCell L : Set E2) volume :=
    integrableOn_periodicCell_of_continuousOn L ((continuousOn_const (c := M ^ 2 /
      (2 * μ))).mul ((hw.continuousOn.norm.pow 2).mono hstrip))
  have hi_orig := integrableOn_periodicCell_of_continuousOn L hc_orig
  have hmono_set := (integral_add hi_d2 hi_w2) ▸ setIntegral_mono_ae_restrict
    (integrableOn_periodicCell_of_continuousOn L hc_orig.abs) (hi_d2.add hi_w2)
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2 (Filter.Eventually.of_forall hpt))
  have habs_int : |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w w (pt2 x₁ x₂), u₂ (pt2 x₁ x₂)⟫_ℝ| ≤
      ∫ z in (periodicCell L : Set E2), |⟪directionalConvection w w z, u₂ z⟫_ℝ| := by
    rw [← (setIntegral_channelSlice_eq_iterated hP hi_orig).1, ← Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (periodicCell L : Set E2))
      (fun z ↦ ⟪directionalConvection w w z, u₂ z⟫_ℝ)
  rw [(setIntegral_channelSlice_eq_iterated hP hi_d2).1,
    (setIntegral_channelSlice_eq_iterated hP hi_w2).1] at hmono_set
  simp only [w2, intervalIntegral.integral_const_mul, ← cellL2NormSq_apply] at hmono_set
  linarith [habs_int, hmono_set]

/-! ### Nonlinear planar shear and cosine shear global solutions -/

private theorem laplacian_planarShearVelocity {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : E2) :
    Δ (planarShearVelocity ψ) x = deriv (deriv ψ) (x 1) • e₀ := by
  have hψ1 := hψ.differentiable (by simp)
  have hdψ := (contDiff_infty_iff_deriv.1 hψ).2.differentiable (by simp)
  let L₀ : E2 →L[ℝ] E2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₀
  have hfd_eq : fderiv ℝ (planarShearVelocity ψ) = fun y ↦ deriv ψ (y 1) • L₀ := by
    ext y z i; rw [fderiv_planarShearVelocity (hψ1 (y 1))]; fin_cases i <;> simp [L₀, mul_comm]
  have hd_comp : HasFDerivAt (fun y : E2 ↦ deriv ψ (y 1))
      (deriv (deriv ψ) (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    HasDerivAt.comp_hasFDerivAt (f := fun y : E2 ↦ y 1) x (hdψ (x 1)).hasDerivAt
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    (hfd_eq ▸ (hd_comp.smul_const L₀).differentiableAt), Fin.sum_univ_two]
  have hf0 : (fun y : E2 ↦ (deriv ψ (y 1) • L₀) e₀) = fun _ ↦ 0 := by
    ext y i; fin_cases i <;> simp [L₀]
  have hf1 : (fun y : E2 ↦ (deriv ψ (y 1) • L₀) e₁) = fun y ↦ deriv ψ (y 1) • e₀ := by
    ext y i; fin_cases i <;> simp [L₀]
  simp only [EuclideanSpace.basisFun_apply, hfd_eq]
  rw [hf0, hf1, fderiv_const_apply, (hd_comp.smul_const e₀).fderiv]; simp

/-- **Planar Shear Eigenmode Global Solution.** Any smooth cross-channel profile
$\psi \in C^\infty(\mathbb{R})$ satisfying $\lambda \psi - \mu \psi'' = 0$ on $(-1, 1)$ and the
Navier-slip boundary conditions $\mu \psi'(1) = \xi_+ \psi(1)$,
$\mu \psi'(-1) = -\xi_- \psi(-1)$ generates an exact global solution
$u(t, x) = e^{\lambda t} (\psi(x_2), 0)$, $q = 0$ of the nonlinear periodic Navier-slip system. -/
theorem isGlobalPeriodicNavierSlipSolution_planarShear (L μ lam : ℝ) (Ξ : ℝ × ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (heq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, lam * ψ y - μ * deriv (deriv ψ) y = 0)
    (htop : μ * deriv ψ 1 = Ξ.2 * ψ 1) (hbot : μ * deriv ψ (-1) = -Ξ.1 * ψ (-1)) :
    IsGlobalPeriodicNavierSlipSolution L μ Ξ (planarShearVelocity ψ)
      (fun p ↦ Real.exp (lam * p.1) • planarShearVelocity ψ p.2) 0 := by
  have hψ1 := hψ.differentiable (by simp)
  have hdψ := (contDiff_infty_iff_deriv.1 hψ).2.differentiable (by simp)
  rw [isGlobalPeriodicNavierSlipSolution_iff]
  refine ⟨fun x _ ↦ by simp, ?_, ?_, fun _ _ ↦ isHorizPeriodic_iff.2 fun _ _ ↦ rfl,
    ⟨Set.univ, isOpen_univ, subset_univ _, ?_, contDiffOn_const⟩, ?_⟩
  · rw [isClassicalNavierStokesOn_iff]; intro t _; set c := Real.exp (lam * t)
    have hcψ : ContDiff ℝ (⊤ : ℕ∞) (fun s ↦ c * ψ s) := contDiff_const.mul hψ
    have hu_eq : (fun x ↦ c • planarShearVelocity ψ x) =
        planarShearVelocity (fun s ↦ c * ψ s) := by ext x i; fin_cases i <;> simp
    refine ⟨hu_eq ▸ ((contDiff_planarShearVelocity hcψ).of_le (by simp)).contDiffOn,
      hu_eq ▸ isClassicalDivergenceFreeOn_planarShearVelocity hcψ _, differentiableOn_const 0,
      fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_channelStrip_iff] at hx
    have hdt : HasDerivAt (fun s ↦ Real.exp (lam * s) • planarShearVelocity ψ x)
        ((lam * c) • planarShearVelocity ψ x) t := by
      simpa [c, mul_comm] using
        (((hasDerivAt_id t).const_mul lam).exp).smul_const (planarShearVelocity ψ x)
    have hlap : Δ (fun y ↦ c • planarShearVelocity ψ y) x = (c * deriv (deriv ψ) (x 1)) • e₀ := by
      rw [hu_eq, laplacian_planarShearVelocity hcψ, show deriv (fun s ↦ c * ψ s) = fun s ↦
        c * deriv ψ s from funext fun s ↦ deriv_const_mul c (hψ1 s), deriv_const_mul c (hdψ _)]
    have hconv := hu_eq ▸ directionalConvection_planarShearVelocity_self
      (hcψ.differentiable (by simp) (x 1))
    refine ⟨hdt.differentiableAt, ?_⟩
    simp only [Pi.zero_apply]
    rw [hdt.deriv, hconv, hlap, show ∇ (fun _ : E2 ↦ (0 : ℝ)) x = 0 by simp [gradient]]
    ext i; fin_cases i <;> simp [e₀]
    linear_combination c * heq (x 1) hx
  · intro t _; set c := Real.exp (lam * t)
    refine isNavierSlipVelocity_iff.2
      ⟨isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by ext i; fin_cases i <;> simp, fun x₁ ↦ ?_⟩
    have hfx : (fun y ↦ (c • planarShearVelocity ψ (pt2 x₁ y)) 0) = fun y ↦ c * ψ y :=
      funext fun y ↦ by simp
    refine ⟨by simp, by simp, hfx ▸ (hψ1 1).const_mul c, hfx ▸ (hψ1 (-1)).const_mul c,
      ?_, ?_⟩ <;> rw [hfx, deriv_const_mul c (hψ1 _)] <;>
      simp only [PiLp.smul_apply, planarShearVelocity_apply_zero, pt2_apply_one, smul_eq_mul]
    · linear_combination c * htop
    · linear_combination c * hbot
  · exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
      ((contDiff_planarShearVelocity hψ).comp contDiff_snd)).of_le (by simp)).contDiffOn
  · have hψ_h2 := isInChannelH2_of_contDiff ((contDiff_planarShearVelocity hψ).of_le (by simp))
    let hH2 : ∀ t : Set.Ici (0 : ℝ), IsInChannelH2 (fun x ↦ Real.exp (lam * t.val) •
        planarShearVelocity ψ x) := fun t ↦
      isInChannelH2_iff.2 fun i ↦ (isInChannelH2_iff.1 hψ_h2 i).smul (Real.exp (lam * t.val))
    have hvec : (fun t : Set.Ici (0 : ℝ) ↦ cellH2Vec L (hH2 t)) = fun t ↦ Real.exp (lam * t.val) •
        cellH2Vec L hψ_h2 := by
      ext t i; rw [Pi.smul_apply, cellH2Vec_apply, cellH2Vec_apply]
      exact sliceWkp_smul _ (isInChannelH2_iff.1 hψ_h2 i) _ _
    exact ⟨hH2, hvec ▸ (Real.continuous_exp.comp
      (continuous_const.mul continuous_subtypeVal)).smul continuous_const⟩

/-- **Nontrivial Nonlinear Cosine Shear Mode ($\Xi = (0, 0)$).** For every amplitude
$c \in \mathbb{R}$, $u(t, x) = e^{-\mu \pi^2 t} (c \cos(\pi x_2), 0)$ with $q = 0$ is a global
periodic Navier-slip solution with zero slip ($\Xi = (0, 0)$). -/
theorem isGlobalPeriodicNavierSlipSolution_cosShear (L μ c : ℝ) :
    IsGlobalPeriodicNavierSlipSolution L μ (0, 0)
      (planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y)))
      (fun p ↦ Real.exp (-μ * Real.pi ^ 2 * p.1) •
        planarShearVelocity (fun y ↦ c * Real.cos (Real.pi * y)) p.2) 0 := by
  let ψ : ℝ → ℝ := fun y ↦ c * Real.cos (Real.pi * y)
  have hd1 : deriv ψ = fun y ↦ -c * Real.pi * Real.sin (Real.pi * y) := funext fun y ↦
    ((((hasDerivAt_id y).const_mul Real.pi).cos).const_mul c).deriv.trans (by simp; ring)
  have hd2 : deriv (deriv ψ) = fun y ↦ -c * Real.pi ^ 2 * Real.cos (Real.pi * y) :=
    funext fun y ↦ by rw [hd1]; exact ((((hasDerivAt_id y).const_mul Real.pi).sin).const_mul
      (-c * Real.pi)).deriv.trans (by simp; ring)
  exact isGlobalPeriodicNavierSlipSolution_planarShear L μ (-μ * Real.pi ^ 2) (0, 0)
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
    (fun y _ ↦ by rw [hd2]; dsimp [ψ]; ring)
    (by rw [hd1]; simp [Real.sin_pi]) (by rw [hd1]; simp [Real.sin_pi])

end NavierSlip
