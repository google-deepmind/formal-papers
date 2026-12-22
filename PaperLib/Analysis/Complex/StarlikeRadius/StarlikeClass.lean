module

public import PaperLib.Analysis.UnivalentFunctions.Starlike
import PaperLib.Analysis.UnivalentFunctions.Subordination

/-!
# Ma–Minda Starlike Radii on Subdiscs and Classical Kernels

Foundational framework for Ma–Minda starlike radii $R_{\mathcal{S}^*(\varphi)}(\mathcal{M})$ on
open subdiscs `Metric.ball (0 : ℂ) r` built on `Complex.IsMaMindaStarlike`, smallest positive roots
of continuous radius polynomials in `(0, 1)`, the twelve classical Ma–Minda starlike kernels, and
the eleven associated starlike subclasses.

## Main declarations

- Ma–Minda starlikeness on subdiscs and starlike radii:
  `PaperLib.Complex.isMaMindaStarlike_iff_mapsTo`,
  `PaperLib.Complex.not_isMaMindaStarlike_const`, `PaperLib.Complex.IsMaMindaStarlikeOnBall`,
  `PaperLib.Complex.IsMaMindaStarlikeOnBall.mono`,
  `PaperLib.Complex.isMaMindaStarlikeOnBall_iff_mapsTo`, `PaperLib.Complex.starlikeRadius`,
  `PaperLib.Complex.starlikeRadius_eq_of_tight`,
  `PaperLib.Complex.isMaMindaStarlike_starlikeOrderKernel_iff`.
- Smallest unit-interval roots: `PaperLib.Complex.smallestRootInUnitInterval`,
  `PaperLib.Complex.smallestRootInUnitInterval_mem`,
  `PaperLib.Complex.smallestRootInUnitInterval_eq_zero`,
  `PaperLib.Complex.smallestRootInUnitInterval_lt_zero_of_lt`,
  `PaperLib.Complex.smallestRootInUnitInterval_le_of_nonneg`.
- Canonical Ma–Minda starlike kernels: `PaperLib.Complex.starlikeOrderKernel`,
  `PaperLib.Complex.lemniscateKernel`, `PaperLib.Complex.artanhDivSqrt`,
  `PaperLib.Complex.parabolicKernel`, `PaperLib.Complex.exponentialKernel`,
  `PaperLib.Complex.cardioidKernel`, `PaperLib.Complex.sineKernel`, `PaperLib.Complex.luneKernel`,
  `PaperLib.Complex.rationalStarKernel`, `PaperLib.Complex.leftLemniscateKernel`,
  `PaperLib.Complex.stronglyStarlikeKernel`, `PaperLib.Complex.nephroidKernel`,
  `PaperLib.Complex.sigmoidKernel`.
- Classical Ma–Minda starlike subclasses: `PaperLib.Complex.IsLemniscateStarlike`,
  `PaperLib.Complex.IsParabolicStarlike`, `PaperLib.Complex.IsExponentialStarlike`,
  `PaperLib.Complex.IsCardioidStarlike`, `PaperLib.Complex.IsSineStarlike`,
  `PaperLib.Complex.IsLuneStarlike`, `PaperLib.Complex.IsRationalStarlike`,
  `PaperLib.Complex.IsLeftLemniscateStarlike`, `PaperLib.Complex.IsStronglyStarlike`,
  `PaperLib.Complex.IsNephroidStarlike`, `PaperLib.Complex.IsSigmoidStarlike`.

## References

* James A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer Berlin Heidelberg
  (1958), `doi:10.1007/978-3-642-88563-1`, ISBN 9783642885631.
* Glenn Schober, *Univalent Functions–Selected Topics*, Springer Berlin Heidelberg (1975),
  `doi:10.1007/bfb0077279`, ISBN 9783540073918.
* A. W. Goodman, *On uniformly starlike functions*, Journal of Mathematical Analysis and
  Applications 155(2) (1991), 364–370, `doi:10.1016/0022-247x(91)90006-l`.
* Frode Rønning, *Uniformly convex functions and a corresponding class of starlike functions*,
  Proceedings of the American Mathematical Society 118(1) (1993), 189–196,
  `doi:10.1090/s0002-9939-1993-1128729-7`.
* Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*,
  Birkhäuser Basel (1994), `doi:10.1007/978-3-0348-8520-1`, ISBN 9783034885201.
* Rosihan M. Ali, Naveen K. Jain, and V. Ravichandran, *Radii of starlikeness associated with the
  lemniscate of Bernoulli and the left-half plane*, Applied Mathematics and Computation 218(11)
  (2011), 6557–6565, `doi:10.1016/j.amc.2011.12.033`.
* Rajni Mendiratta, Sumit Nagpal, and V. Ravichandran, *On a Subclass of Strongly Starlike
  Functions Associated with Exponential Function*, Bulletin of the Malaysian Mathematical Sciences
  Society 38(1) (2015), 365–386, `doi:10.1007/s40840-014-0026-8`.
* Kanika Sharma, Naveen Kumar Jain, and V. Ravichandran, *Starlike functions associated with a
  cardioid*, Afrika Matematika 27(5–6) (2016), 923–939, `doi:10.1007/s13370-015-0387-7`.
* Kanika Khatter, V. Ravichandran, and S. Sivaprasad Kumar, *Starlike functions associated with
  exponential function and the lemniscate of Bernoulli*, Revista de la Real Academia de Ciencias
  Exactas, Físicas y Naturales. Serie A. Matemáticas 113(1) (2017), 233–253,
  `doi:10.1007/s13398-017-0466-8`.
* Rahim Kargar, Ali Ebadian, and Janusz Sokół, *On Booth lemniscate and starlike functions*,
  Analysis and Mathematical Physics 9(1) (2017), 143–154, `doi:10.1007/s13324-017-0187-3`.
* Derek K. Thomas, Nikola Tuneski, and Allu Vasudevarao, *Univalent Functions*, De Gruyter
  (2018), `doi:10.1515/9783110560961`, ISBN 9783110560961.
* N. E. Cho, V. Kumar, S. S. Kumar, and V. Ravichandran, *Radius Problems for Starlike Functions
  Associated with the Sine Function*, Bulletin of the Iranian Mathematical Society 45(1) (2018),
  213–232, `doi:10.1007/s41980-018-0127-5`.
* Priyanka Goel and S. Sivaprasad Kumar, *Certain Class of Starlike Functions Associated with
  Modified Sigmoid Function*, Bulletin of the Malaysian Mathematical Sciences Society 43(1) (2019),
  957–991, `doi:10.1007/s40840-019-00784-y`.
* Swati Anand, Naveen Kumar Jain, Sushil Kumar, *Generalized radius problems for quotient
  functions having fixed second coefficient*, arXiv:2203.08683 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.Complex Filter Metric Set Topology

namespace PaperLib.Complex

/-! ### Private scaling helpers -/

private lemma mul_mem_ball_of_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
  calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
    _ < 1 := by simpa using mem_ball_zero_iff.mp hz

private lemma mul_mem_ball_of_mem_ball_one {r : ℝ} (hr0 : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
  simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0

private lemma inv_mul_mem_ball_one {r : ℝ} (hr0 : 0 < r) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) r) : (r : ℂ)⁻¹ * w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le]
  calc r⁻¹ * ‖w‖ < r⁻¹ * r := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) (inv_pos.mpr hr0)
    _ = 1 := inv_mul_cancel₀ hr0.ne'

private lemma deriv_scale_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {r : ℝ} (hr0 : 0 < r) :
    deriv (fun w : ℂ ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) 0 = 1 := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  have hf0_d : HasDerivAt f 1 ((r : ℂ) * 0) := by
    rw [mul_zero, ← hf.deriv_zero]
    exact (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_self one_pos))).hasDerivAt
  have hlin0 : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) (0 : ℂ) := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)
  have hcomp0 : HasDerivAt (fun w : ℂ ↦ f ((r : ℂ) * w)) (1 * (r : ℂ)) (0 : ℂ) :=
    hf0_d.comp (0 : ℂ) hlin0
  exact ((hcomp0.const_mul (r : ℂ)⁻¹).congr_deriv (by rw [one_mul, inv_mul_cancel₀ hrC])).deriv

private lemma isNormalizedAnalytic_scale {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsNormalizedAnalytic (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := by
  have hmaps : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun _ hz ↦ mul_mem_ball_of_le_one hr0 hr1 hz
  have hdiff : DifferentiableOn ℂ (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) (Metric.ball 0 1) :=
    (differentiableOn_const _).mul
      (hf.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id) hmaps)
  exact isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [hf.map_zero], deriv_scale_zero hf hr0⟩

private lemma dslope_scale_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {r : ℝ} (hr0 : 0 < r)
    (z : ℂ) :
    dslope (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) 0 z = dslope f 0 ((r : ℂ) * z) := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero, dslope_same, dslope_same, deriv_scale_zero hf hr0, hf.deriv_zero]
  · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero hrC hz0
    rw [dslope_of_ne _ hz0, dslope_of_ne _ hrz, slope_def_field, slope_def_field,
      mul_zero, hf.map_zero, mul_zero, sub_zero, sub_zero, sub_zero, sub_zero]
    field_simp [hrC, hz0]

private lemma logDerivNormalized_scale_eq {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)) z =
      logDerivNormalized f ((r : ℂ) * z) := by
  let g : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * w)
  have hds : dslope g 0 = fun w ↦ dslope f 0 ((r : ℂ) * w) := funext (dslope_scale_eq hf hr0)
  have hrz : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := mul_mem_ball_of_le_one hr0 hr1 hz
  have hfd : HasDerivAt (dslope f 0) (deriv (dslope f 0) ((r : ℂ) * z)) ((r : ℂ) * z) :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds hrz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ (r : ℂ) * w) (r : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul (r : ℂ)
  have hgd : HasDerivAt (dslope g 0) (deriv (dslope f 0) ((r : ℂ) * z) * (r : ℂ)) z := by
    rw [hds]
    exact hfd.comp z hlin
  rw [logDerivNormalized_def, logDerivNormalized_def, hgd.deriv, hds]
  dsimp only
  ring

/-! ### Additional `Complex.IsMaMindaStarlike` characterizations -/

section MaMindaStarlike

/-- **Univalent image characterization of `Complex.IsMaMindaStarlike`.** When `φ` is holomorphic
and injective on `Metric.ball (0 : ℂ) 1` with `φ 0 = 1`, `IsMaMindaStarlike φ f` holds if and only
if `IsNormalizedAnalytic f`, `dslope f 0` does not vanish on `Metric.ball (0 : ℂ) 1`, and
`logDerivNormalized f` maps `Metric.ball (0 : ℂ) 1` into `φ '' Metric.ball 0 1`. -/
theorem isMaMindaStarlike_iff_mapsTo {φ f : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) :
    IsMaMindaStarlike φ f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, logDerivNormalized f z ∈ φ '' Metric.ball 0 1 := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz ↦ hf.dslope_ne_zero hz, fun z hz ↦
    hf.isSubordinate.image_subset ⟨z, hz, rfl⟩⟩, fun ⟨hfA, hne, hmaps⟩ ↦ ?_⟩
  refine isMaMindaStarlike_iff.mpr
    ⟨hfA, hne, (isSubordinate_iff_of_injOn ?_ hφ_diff hφ_inj).mpr ⟨?_, ?_⟩⟩
  · exact differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn hne
  · rw [logDerivNormalized_zero, hφ0]
  · rintro _ ⟨z, hz, rfl⟩
    exact hmaps z hz

/-- No constant function belongs to `Complex.IsMaMindaStarlike φ`. -/
theorem not_isMaMindaStarlike_const (φ : ℂ → ℂ) (c : ℂ) :
    ¬ IsMaMindaStarlike φ (fun _ ↦ c) := fun hf ↦
  not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

end MaMindaStarlike

/-! ### Ma–Minda starlikeness on subdiscs and starlike radius -/

section MaMindaStarlikeRadius

/-- Ma–Minda starlikeness of `f` on the disc `Metric.ball (0 : ℂ) r` (`0 < r ≤ 1`):
`IsNormalizedAnalytic f` together with `IsMaMindaStarlike φ` for the normalized rescaling
`z ↦ r⁻¹ * f (r * z)`. -/
def IsMaMindaStarlikeOnBall (φ : ℂ → ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ r ≤ 1 ∧ IsNormalizedAnalytic f ∧
    IsMaMindaStarlike φ (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z))

theorem isMaMindaStarlikeOnBall_def (φ : ℂ → ℂ) (r : ℝ) (f : ℂ → ℂ) :
    IsMaMindaStarlikeOnBall φ r f ↔
      0 < r ∧ r ≤ 1 ∧ IsNormalizedAnalytic f ∧
        IsMaMindaStarlike φ (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := Iff.rfl

@[grind =]
theorem isMaMindaStarlikeOnBall_iff (φ : ℂ → ℂ) (r : ℝ) (f : ℂ → ℂ) :
    IsMaMindaStarlikeOnBall φ r f ↔
      0 < r ∧ r ≤ 1 ∧ IsNormalizedAnalytic f ∧
        IsMaMindaStarlike φ (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := Iff.rfl

/-- Every `IsMaMindaStarlikeOnBall φ r f` has positive radius `0 < r`. -/
theorem IsMaMindaStarlikeOnBall.pos {φ : ℂ → ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r f) : 0 < r := hf.1

/-- Every `IsMaMindaStarlikeOnBall φ r f` has radius `r ≤ 1`. -/
theorem IsMaMindaStarlikeOnBall.le_one {φ : ℂ → ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r f) : r ≤ 1 := hf.2.1

/-- Every `IsMaMindaStarlikeOnBall φ r f` satisfies `Complex.IsNormalizedAnalytic f`. -/
theorem IsMaMindaStarlikeOnBall.isNormalizedAnalytic {φ : ℂ → ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r f) : IsNormalizedAnalytic f := hf.2.2.1

/-- Every `IsMaMindaStarlikeOnBall φ r f` satisfies `IsMaMindaStarlike φ` for its normalized
rescaling `z ↦ r⁻¹ * f (r * z)`. -/
theorem IsMaMindaStarlikeOnBall.isMaMindaStarlike {φ : ℂ → ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r f) :
    IsMaMindaStarlike φ (fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)) := hf.2.2.2

/-- At `r = 1`, `PaperLib.Complex.IsMaMindaStarlikeOnBall φ 1 f` coincides with
`Complex.IsMaMindaStarlike φ f`. -/
theorem isMaMindaStarlikeOnBall_one_iff {φ f : ℂ → ℂ} :
    IsMaMindaStarlikeOnBall φ 1 f ↔ IsMaMindaStarlike φ f := by
  refine ⟨fun h ↦ h.2.2.2.congr fun z _ ↦ by simp, fun hf ↦ ?_⟩
  refine ⟨zero_lt_one, le_rfl, hf.isNormalizedAnalytic, hf.congr fun z _ ↦ by simp⟩

/-- Monotonicity of `PaperLib.Complex.IsMaMindaStarlikeOnBall` under shrinking the radius
(`0 < r₁ ≤ r₂ ≤ 1`). -/
theorem IsMaMindaStarlikeOnBall.mono {φ : ℂ → ℂ} {r₁ r₂ : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r₂ f) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    IsMaMindaStarlikeOnBall φ r₁ f := by
  have hr₂ : 0 < r₂ := hf.1
  have hr₁_le : r₁ ≤ 1 := h12.trans hf.2.1
  have hfA : IsNormalizedAnalytic f := hf.2.2.1
  let c : ℂ := ((r₁ / r₂ : ℝ) : ℂ)
  have hc_norm : ‖c‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg (div_nonneg hr₁.le hr₂.le)]
    exact (div_le_one hr₂).mpr h12
  have hc_maps : Set.MapsTo (fun z : ℂ ↦ c * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul]
      calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc_norm (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hω : IsSchwarzMap (fun z : ℂ ↦ c * z) :=
    isSchwarzMap_iff.mpr ⟨(differentiableOn_const c).mul differentiableOn_id, hc_maps, mul_zero c⟩
  have hcr : ∀ z : ℂ, (r₁ : ℂ) * z = (r₂ : ℂ) * (c * z) := fun z ↦ by
    dsimp only [c]
    push_cast
    field_simp [hr₂.ne']
  refine ⟨hr₁, hr₁_le, hfA,
    isMaMindaStarlike_iff.mpr ⟨isNormalizedAnalytic_scale hfA hr₁ hr₁_le, fun z hz ↦ ?_, ?_⟩⟩
  · rw [dslope_scale_eq hfA hr₁, hcr z, ← dslope_scale_eq hfA hr₂]
    exact hf.2.2.2.dslope_ne_zero (hc_maps hz)
  · have hsub12 :
        IsSubordinate (logDerivNormalized (fun w ↦ (r₁ : ℂ)⁻¹ * f ((r₁ : ℂ) * w)))
          (logDerivNormalized (fun w ↦ (r₂ : ℂ)⁻¹ * f ((r₂ : ℂ) * w))) := by
      refine isSubordinate_iff.mpr ⟨fun z ↦ c * z, hω, fun z hz ↦ ?_⟩
      dsimp only [Function.comp_apply]
      rw [logDerivNormalized_scale_eq hfA hr₁ hr₁_le hz,
        logDerivNormalized_scale_eq hfA hr₂ hf.2.1 (hc_maps hz), hcr z]
    exact hsub12.trans hf.2.2.2.isSubordinate

/-- **Univalent image characterization on `Metric.ball (0 : ℂ) r`.** When `φ` is holomorphic and
injective on `Metric.ball (0 : ℂ) 1` with `φ 0 = 1`, `IsMaMindaStarlikeOnBall φ r f` holds if and
only if `0 < r ≤ 1`, `IsNormalizedAnalytic f`, `dslope f 0` does not vanish on `Metric.ball 0 r`,
and `logDerivNormalized f` maps `Metric.ball 0 r` into `φ '' Metric.ball 0 1`. -/
theorem isMaMindaStarlikeOnBall_iff_mapsTo {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    {r : ℝ} {f : ℂ → ℂ} :
    IsMaMindaStarlikeOnBall φ r f ↔
      0 < r ∧ r ≤ 1 ∧ IsNormalizedAnalytic f ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r, dslope f 0 w ≠ 0) ∧
        ∀ w ∈ Metric.ball (0 : ℂ) r, logDerivNormalized f w ∈ φ '' Metric.ball 0 1 := by
  constructor
  · rintro ⟨hr0, hr1, hfA, hstar⟩
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
    obtain ⟨-, hne, hmaps⟩ := (isMaMindaStarlike_iff_mapsTo hφ_diff hφ_inj hφ0).mp hstar
    refine ⟨hr0, hr1, hfA, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hz := inv_mul_mem_ball_one hr0 hw
      have hds := hne ((r : ℂ)⁻¹ * w) hz
      rwa [dslope_scale_eq hfA hr0, mul_inv_cancel_left₀ hrC] at hds
    · have hz := inv_mul_mem_ball_one hr0 hw
      have hlg := hmaps ((r : ℂ)⁻¹ * w) hz
      rwa [logDerivNormalized_scale_eq hfA hr0 hr1 hz, mul_inv_cancel_left₀ hrC] at hlg
  · rintro ⟨hr0, hr1, hfA, hne, hmaps⟩
    refine ⟨hr0, hr1, hfA, (isMaMindaStarlike_iff_mapsTo hφ_diff hφ_inj hφ0).mpr
      ⟨isNormalizedAnalytic_scale hfA hr0 hr1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
    · rw [dslope_scale_eq hfA hr0]
      exact hne ((r : ℂ) * z) (mul_mem_ball_of_mem_ball_one hr0 hz)
    · rw [logDerivNormalized_scale_eq hfA hr0 hr1 hz]
      exact hmaps ((r : ℂ) * z) (mul_mem_ball_of_mem_ball_one hr0 hz)

/-- Congruence of `PaperLib.Complex.IsMaMindaStarlikeOnBall` in `f` on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsMaMindaStarlikeOnBall.congr {φ : ℂ → ℂ} {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ r f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsMaMindaStarlikeOnBall φ r f₂ := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1.congr heq, hf.2.2.2.congr fun z hz ↦ ?_⟩
  dsimp only
  rw [heq (mul_mem_ball_of_le_one hf.1 hf.2.1 hz)]

/-- Congruence of `PaperLib.Complex.IsMaMindaStarlikeOnBall` in `φ` on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsMaMindaStarlikeOnBall.congr_right {φ₁ φ₂ : ℂ → ℂ} {r : ℝ} {f : ℂ → ℂ}
    (hf : IsMaMindaStarlikeOnBall φ₁ r f) (heq : Set.EqOn φ₁ φ₂ (Metric.ball 0 1)) :
    IsMaMindaStarlikeOnBall φ₂ r f :=
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.congr_subord heq⟩

/-- The `S*(φ)`-starlike radius `R_{S*(φ)}(M)` of a family `M : Set (ℂ → ℂ)`: the supremum of all
radii `r ∈ (0, 1]` such that every `f ∈ M` is Ma–Minda starlike with kernel `φ` on
`Metric.ball (0 : ℂ) r`. -/
noncomputable def starlikeRadius (φ : ℂ → ℂ) (M : Set (ℂ → ℂ)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ M, IsMaMindaStarlikeOnBall φ r f}

theorem starlikeRadius_def (φ : ℂ → ℂ) (M : Set (ℂ → ℂ)) :
    starlikeRadius φ M =
      sSup {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ M, IsMaMindaStarlikeOnBall φ r f} := by
  rw [starlikeRadius]

/-- The starlike radius `PaperLib.Complex.starlikeRadius φ M` is always nonnegative. -/
theorem starlikeRadius_nonneg (φ : ℂ → ℂ) (M : Set (ℂ → ℂ)) : 0 ≤ starlikeRadius φ M :=
  Real.sSup_nonneg fun _ h ↦ h.1.le

/-- The starlike radius `PaperLib.Complex.starlikeRadius φ M` is at most `1`. -/
theorem starlikeRadius_le_one (φ : ℂ → ℂ) (M : Set (ℂ → ℂ)) : starlikeRadius φ M ≤ 1 :=
  Real.sSup_le (fun _ h ↦ h.2.1) zero_le_one

/-- Lower bound on `PaperLib.Complex.starlikeRadius φ M` from uniform subdisc Ma–Minda starlikeness
at radius `r ∈ (0, 1]`. -/
theorem le_starlikeRadius_of_forall {φ : ℂ → ℂ} {M : Set (ℂ → ℂ)} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hM : ∀ f ∈ M, IsMaMindaStarlikeOnBall φ r f) :
    r ≤ starlikeRadius φ M :=
  le_csSup ⟨1, fun _ h ↦ h.2.1⟩ ⟨hr0, hr1, hM⟩

/-- Upper bound on `PaperLib.Complex.starlikeRadius φ M` from a counterexample at positive radius
`r`. -/
theorem starlikeRadius_le_of_exists_not {φ : ℂ → ℂ} {M : Set (ℂ → ℂ)} {r : ℝ} (hr0 : 0 < r)
    (hex : ∃ f ∈ M, ¬ IsMaMindaStarlikeOnBall φ r f) : starlikeRadius φ M ≤ r := by
  refine Real.sSup_le (fun s hs ↦ le_of_not_gt fun hrs ↦ ?_) hr0.le
  obtain ⟨f, hfM, hnot⟩ := hex
  exact hnot ((hs.2.2 f hfM).mono hr0 hrs.le)

/-- Exact characterization of `PaperLib.Complex.starlikeRadius φ M` from a lower bound at `r₀` and
sharpness for all larger radii `r ∈ (r₀, 1]`. -/
theorem starlikeRadius_eq_of_tight {φ : ℂ → ℂ} {M : Set (ℂ → ℂ)} {r₀ : ℝ} (hr0 : 0 < r₀)
    (hr1 : r₀ ≤ 1) (hlow : ∀ f ∈ M, IsMaMindaStarlikeOnBall φ r₀ f)
    (hupp : ∀ r, r₀ < r → r ≤ 1 → ∃ f ∈ M, ¬ IsMaMindaStarlikeOnBall φ r f) :
    starlikeRadius φ M = r₀ := by
  refine le_antisymm ?_ (le_starlikeRadius_of_forall hr0 hr1 hlow)
  refine Real.sSup_le (fun s hs ↦ le_of_not_gt fun hrs ↦ ?_) hr0.le
  obtain ⟨f, hfM, hnot⟩ := hupp s hrs hs.2.1
  exact hnot (hs.2.2 f hfM)

/-- The starlike radius of the empty family equals `1`. -/
theorem starlikeRadius_empty (φ : ℂ → ℂ) : starlikeRadius φ ∅ = 1 :=
  le_antisymm (starlikeRadius_le_one φ ∅)
    (le_starlikeRadius_of_forall zero_lt_one le_rfl fun _ hf ↦ False.elim hf)

/-- Congruence of `PaperLib.Complex.starlikeRadius` in `φ` on `Metric.ball (0 : ℂ) 1`. -/
theorem starlikeRadius_congr_kernel {φ₁ φ₂ : ℂ → ℂ} (heq : Set.EqOn φ₁ φ₂ (Metric.ball 0 1))
    (M : Set (ℂ → ℂ)) : starlikeRadius φ₁ M = starlikeRadius φ₂ M := by
  simp only [starlikeRadius_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun f hf ↦ (h3 f hf).congr_right heq⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun f hf ↦ (h3 f hf).congr_right heq.symm⟩⟩

/-- Antitonicity of `PaperLib.Complex.starlikeRadius` with respect to set inclusion `M₁ ⊆ M₂`. -/
theorem starlikeRadius_anti {φ : ℂ → ℂ} {M₁ M₂ : Set (ℂ → ℂ)} (hsub : M₁ ⊆ M₂) :
    starlikeRadius φ M₂ ≤ starlikeRadius φ M₁ :=
  Real.sSup_le (fun _ hr ↦ le_starlikeRadius_of_forall hr.1 hr.2.1 fun f hf ↦ hr.2.2 f (hsub hf))
    (starlikeRadius_nonneg φ M₁)

/-- Positive witness: for any `φ` with `φ 0 = 1`, `PaperLib.Complex.starlikeRadius φ {id} = 1`. -/
theorem starlikeRadius_singleton_id_of_map_zero {φ : ℂ → ℂ} (hφ0 : φ 0 = 1) :
    starlikeRadius φ {id} = 1 :=
  le_antisymm (starlikeRadius_le_one φ {id})
    (le_starlikeRadius_of_forall zero_lt_one le_rfl fun _ hf ↦ by
      rw [Set.mem_singleton_iff.mp hf]
      exact isMaMindaStarlikeOnBall_one_iff.mpr (isMaMindaStarlike_id_of_map_zero_eq_one hφ0))

/-- Negative witness: `PaperLib.Complex.starlikeRadius φ {fun _ ↦ 0} = 0`. -/
theorem starlikeRadius_singleton_const_zero (φ : ℂ → ℂ) :
    starlikeRadius φ {fun _ ↦ 0} = 0 := by
  have hempty : {r : ℝ | 0 < r ∧ r ≤ 1 ∧ ∀ f ∈ ({fun _ ↦ 0} : Set (ℂ → ℂ)),
      IsMaMindaStarlikeOnBall φ r f} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ h
    exact not_isNormalizedAnalytic_const 0 (h _ rfl).2.2.1
  rw [starlikeRadius_def, hempty, Real.sSup_empty]

end MaMindaStarlikeRadius

/-! ### Smallest positive root of a continuous function in `(0, 1)` -/

section SmallestRoot

/-- The smallest root of `P : ℝ → ℝ` in `(0, 1)`, defined as
`sInf {r : ℝ | 0 < r ∧ r < 1 ∧ P r = 0}`. -/
noncomputable def smallestRootInUnitInterval (P : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ P r = 0}

theorem smallestRootInUnitInterval_def (P : ℝ → ℝ) :
    smallestRootInUnitInterval P = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ P r = 0} := by
  rw [smallestRootInUnitInterval]

private lemma smallestRoot_set_nonempty_of_neg_pos {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : P 0 < 0) (h1 : 0 < P 1) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, P r = 0 := by
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0.le, h1.le⟩
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun heq ↦ ?_, lt_of_le_of_ne hr.2 fun heq ↦ ?_⟩, hr0⟩
  · subst heq; linarith
  · subst heq; linarith

/-- General root membership in `(0, 1)`: if `P` is continuous on `[0, 1]`, `P 0 ≠ 0`, and `P` has
at least one root in `(0, 1)`, then `smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem smallestRootInUnitInterval_mem_of_exists {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : P 0 ≠ 0)
    (hex : ∃ r ∈ Set.Ioo (0 : ℝ) 1, P r = 0) :
    smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ P r = 0}
  obtain ⟨r₁, hr₁, hr₁0⟩ := hex
  have hne : S.Nonempty := ⟨r₁, hr₁.1, hr₁.2, hr₁0⟩
  have hbdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hclos : sInf S ∈ closure S := csInf_mem_closure hne hbdd
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 ∩ P ⁻¹' {0} := fun _ h ↦ ⟨⟨h.1.le, h.2.1.le⟩, h.2.2⟩
  have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ P ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hmem : sInf S ∈ Set.Icc (0 : ℝ) 1 ∩ P ⁻¹' {0} :=
    hclosed.closure_subset_iff.mpr hS_sub hclos
  have hne0 : sInf S ≠ 0 := fun heq ↦ h0 (by simpa [heq] using hmem.2)
  exact ⟨lt_of_le_of_ne hmem.1.1 hne0.symm, (csInf_le hbdd ⟨hr₁.1, hr₁.2, hr₁0⟩).trans_lt hr₁.2⟩

/-- General zero evaluation: if `P` is continuous on `[0, 1]` and has at least one root in
`(0, 1)`, then `P (smallestRootInUnitInterval P) = 0`. -/
theorem smallestRootInUnitInterval_eq_zero_of_exists {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (hex : ∃ r ∈ Set.Ioo (0 : ℝ) 1, P r = 0) :
    P (smallestRootInUnitInterval P) = 0 := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ P r = 0}
  obtain ⟨r₁, hr₁, hr₁0⟩ := hex
  have hclos : sInf S ∈ closure S := csInf_mem_closure ⟨r₁, hr₁.1, hr₁.2, hr₁0⟩
    ⟨0, fun _ h ↦ h.1.le⟩
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 ∩ P ⁻¹' {0} := fun _ h ↦ ⟨⟨h.1.le, h.2.1.le⟩, h.2.2⟩
  have hclosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ P ⁻¹' {0}) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact (hclosed.closure_subset_iff.mpr hS_sub hclos).2

/-- If `P` is continuous on `[0, 1]` with `P 0 < 0` and `0 < P 1`, then
`smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem smallestRootInUnitInterval_mem {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : P 0 < 0) (h1 : 0 < P 1) : smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 :=
  smallestRootInUnitInterval_mem_of_exists hcont h0.ne
    (smallestRoot_set_nonempty_of_neg_pos hcont h0 h1)

/-- If `P` is continuous on `[0, 1]` with `P 0 < 0` and `0 < P 1`, then
`P (smallestRootInUnitInterval P) = 0`. -/
theorem smallestRootInUnitInterval_eq_zero {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : P 0 < 0) (h1 : 0 < P 1) : P (smallestRootInUnitInterval P) = 0 :=
  smallestRootInUnitInterval_eq_zero_of_exists hcont
    (smallestRoot_set_nonempty_of_neg_pos hcont h0 h1)

/-- Below `smallestRootInUnitInterval P`, any continuous `P` on `[0, 1]` with `P 0 < 0` stays
strictly negative on `[0, smallestRootInUnitInterval P)`. -/
theorem smallestRootInUnitInterval_lt_zero_of_lt {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : P 0 < 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < smallestRootInUnitInterval P) : P r < 0 := by
  by_contra! hnonneg
  let S : Set ℝ := {s : ℝ | 0 < s ∧ s < 1 ∧ P s = 0}
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Set.not_nonempty_iff_eq_empty] at hS_empty
    have hinf0 : smallestRootInUnitInterval P = 0 := by
      rw [smallestRootInUnitInterval_def]
      change sInf S = 0
      rw [hS_empty, Real.sInf_empty]
    linarith
  obtain ⟨s₁, hs₁⟩ := hS_ne
  have hbdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  have hr1 : r < 1 := hr.trans_le ((csInf_le hbdd hs₁).trans hs₁.2.1.le)
  have hpos_r : 0 < r := lt_of_le_of_ne hr0 fun heq ↦ by subst heq; linarith
  rcases eq_or_lt_of_le hnonneg with hPr0 | hPr_pos
  · exact hr.not_ge (csInf_le hbdd ⟨hpos_r, hr1, hPr0.symm⟩)
  · have hsub : Set.Icc (0 : ℝ) r ⊆ Set.Icc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.trans hr1.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hr0 (hcont.mono hsub) ⟨h0.le, hPr_pos.le⟩
    have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun heq ↦ by subst heq; linarith
    have hc_lt : c < 1 := hc.2.trans_lt hr1
    have hc_mem : c ∈ S := ⟨hc_pos, hc_lt, hc0⟩
    exact ((csInf_le hbdd hc_mem).trans hc.2).not_gt hr

/-- If `P` is continuous on `[0, 1]` with `P 0 < 0` and `0 ≤ P r` for some `r ≥ 0`, then
`smallestRootInUnitInterval P ≤ r`. -/
theorem smallestRootInUnitInterval_le_of_nonneg {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : P 0 < 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hPr : 0 ≤ P r) : smallestRootInUnitInterval P ≤ r := by
  by_contra! hlt
  exact (smallestRootInUnitInterval_lt_zero_of_lt hcont h0 hr0 hlt).not_ge hPr

/-- Benchmark witness: the smallest unit-interval root of `r ↦ 2 * r - 1` lies in `(0, 1)` and
equals `1 / 2`. -/
theorem smallestRootInUnitInterval_two_mul_sub_one :
    smallestRootInUnitInterval (fun r : ℝ ↦ 2 * r - 1) = 1 / 2 := by
  have heq := smallestRootInUnitInterval_eq_zero (P := fun r : ℝ ↦ 2 * r - 1)
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
    (by norm_num) (by norm_num)
  linarith

end SmallestRoot

/-! ### Classical Ma–Minda starlike kernels -/

section ClassicalKernels

/-- The starlike-of-order-`α` kernel `(1 + (1 - 2α)z) / (1 - z)`. -/
noncomputable def starlikeOrderKernel (α : ℝ) (z : ℂ) : ℂ :=
  (1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z)

theorem starlikeOrderKernel_def (α : ℝ) :
    starlikeOrderKernel α = fun z ↦ (1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z) := by
  ext z
  rw [starlikeOrderKernel]

@[simp, grind =]
theorem starlikeOrderKernel_apply (α : ℝ) (z : ℂ) :
    starlikeOrderKernel α z = (1 + ((1 - 2 * α : ℝ) : ℂ) * z) / (1 - z) := by
  rw [starlikeOrderKernel]

/-- At `z = 0`, `PaperLib.Complex.starlikeOrderKernel α 0 = 1`. -/
theorem starlikeOrderKernel_zero (α : ℝ) : starlikeOrderKernel α 0 = 1 := by simp

/-- At `α = 0`, `PaperLib.Complex.starlikeOrderKernel 0` equals `Complex.cayleyCaratheodoryKernel`.
-/
theorem starlikeOrderKernel_zero_eq : starlikeOrderKernel 0 = cayleyCaratheodoryKernel := by
  ext z
  simp [starlikeOrderKernel_apply, cayleyCaratheodoryKernel_apply]

/-- For `α < 1`, `Complex.IsMaMindaStarlike (PaperLib.Complex.starlikeOrderKernel α)` coincides
with `Complex.IsStarlikeOfOrder α`. -/
theorem isMaMindaStarlike_starlikeOrderKernel_iff {α : ℝ} (hα : α < 1) {f : ℂ → ℂ} :
    IsMaMindaStarlike (starlikeOrderKernel α) f ↔ IsStarlikeOfOrder α f := by
  rw [isMaMindaStarlike_iff]
  constructor
  · rintro ⟨hfA, hne, hsub⟩
    obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hsub
    refine isStarlikeOfOrder_iff.mpr
      ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hne, fun z hz ↦ ?_⟩
    have hω1 : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω1).ne_zero
    have hcar := isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos (hω.mapsTo hz)
    have hrel : logDerivNormalized f z =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel (ω z) := by
      have heq := hsub hz
      dsimp only [Function.comp_apply] at heq
      rw [heq, starlikeOrderKernel_apply, cayleyCaratheodoryKernel_apply]
      push_cast
      field_simp [h1ω]
      ring
    rw [hrel, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith [sub_pos.mpr hα]
  · intro hf
    rw [isStarlikeOfOrder_iff] at hf
    have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf.1
    have hcar := (isStarlikeOfOrder_iff.mpr hf).isNormalizedCaratheodory
    obtain ⟨ω, hω_diff, hω0, hω_norm, hp_eq⟩ := isNormalizedCaratheodory_iff_exists_schwarz.mp hcar
    have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
      ⟨hω_diff, fun z hz ↦ mem_ball_zero_iff.mpr
        ((hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
    refine ⟨hfA, hf.2.1, isSubordinate_iff.mpr ⟨ω, hω, fun z hz ↦ ?_⟩⟩
    dsimp only [Function.comp_apply]
    have hω1 : ‖ω z‖ < 1 := mem_ball_zero_iff.mp (hω.mapsTo hz)
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hω1).ne_zero
    have h1α : (1 - α : ℝ) ≠ 0 := (sub_pos.mpr hα).ne'
    have hpz := hp_eq z hz
    rw [starlikeOrderKernel_apply]
    have hmul := congrArg (fun u : ℂ ↦ ((1 - α : ℝ) : ℂ) * u + (α : ℂ)) hpz
    have hL : ((1 - α : ℝ) : ℂ) * ((logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) +
        (α : ℂ) = logDerivNormalized f z := by
      have h1αC : ((1 - α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1α
      field_simp [h1αC]
      ring
    rw [hL] at hmul
    rw [hmul]
    push_cast
    field_simp [h1ω]
    ring

/-- The lemniscate of Bernoulli kernel `φ_L(z) = exp((1 / 2) * log (1 + z))`. -/
noncomputable def lemniscateKernel (z : ℂ) : ℂ :=
  _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z))

theorem lemniscateKernel_def :
    lemniscateKernel = fun z ↦ _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z)) := by
  ext z
  rw [lemniscateKernel]

@[simp, grind =]
theorem lemniscateKernel_apply (z : ℂ) :
    lemniscateKernel z = _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z)) := by
  rw [lemniscateKernel]

/-- At `z = 0`, `PaperLib.Complex.lemniscateKernel 0 = 1`. -/
theorem lemniscateKernel_zero : lemniscateKernel 0 = 1 := by simp

/-- The analytic power-series branch `artanh(√z) / √z = ∑_{n=0}^∞ z^n / (2n + 1)` on the unit
disc. -/
noncomputable def artanhDivSqrt (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((2 * n + 1 : ℕ) : ℂ)

theorem artanhDivSqrt_def :
    artanhDivSqrt = fun z ↦ ∑' n : ℕ, z ^ n / ((2 * n + 1 : ℕ) : ℂ) := by
  ext z
  rw [artanhDivSqrt]

@[simp, grind =]
theorem artanhDivSqrt_apply (z : ℂ) :
    artanhDivSqrt z = ∑' n : ℕ, z ^ n / ((2 * n + 1 : ℕ) : ℂ) := by
  rw [artanhDivSqrt]

/-- At `z = 0`, `PaperLib.Complex.artanhDivSqrt 0 = 1`. -/
theorem artanhDivSqrt_zero : artanhDivSqrt 0 = 1 := by
  rw [artanhDivSqrt_apply, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- The parabolic starlike kernel `φ_p(z) = 1 + (8 / π²) * z * (artanhDivSqrt z)²`. -/
noncomputable def parabolicKernel (z : ℂ) : ℂ :=
  1 + (8 / ((Real.pi : ℂ) ^ 2)) * z * (artanhDivSqrt z) ^ 2

theorem parabolicKernel_def :
    parabolicKernel = fun z ↦ 1 + (8 / ((Real.pi : ℂ) ^ 2)) * z * (artanhDivSqrt z) ^ 2 := by
  ext z
  rw [parabolicKernel]

@[simp, grind =]
theorem parabolicKernel_apply (z : ℂ) :
    parabolicKernel z = 1 + (8 / ((Real.pi : ℂ) ^ 2)) * z * (artanhDivSqrt z) ^ 2 := by
  rw [parabolicKernel]

/-- At `z = 0`, `PaperLib.Complex.parabolicKernel 0 = 1`. -/
theorem parabolicKernel_zero : parabolicKernel 0 = 1 := by simp

/-- The exponential starlike kernel `φ_e(z) = exp z`. -/
noncomputable def exponentialKernel (z : ℂ) : ℂ := _root_.Complex.exp z

theorem exponentialKernel_def : exponentialKernel = fun z ↦ _root_.Complex.exp z := by
  ext z
  rw [exponentialKernel]

@[simp, grind =]
theorem exponentialKernel_apply (z : ℂ) : exponentialKernel z = _root_.Complex.exp z := by
  rw [exponentialKernel]

/-- At `z = 0`, `PaperLib.Complex.exponentialKernel 0 = 1`. -/
theorem exponentialKernel_zero : exponentialKernel 0 = 1 := by simp

/-- The cardioid starlike kernel `φ_c(z) = 1 + (4 / 3) * z + (2 / 3) * z²`. -/
noncomputable def cardioidKernel (z : ℂ) : ℂ := 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2

theorem cardioidKernel_def :
    cardioidKernel = fun z ↦ 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 := by
  ext z
  rw [cardioidKernel]

@[simp, grind =]
theorem cardioidKernel_apply (z : ℂ) :
    cardioidKernel z = 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 := by
  rw [cardioidKernel]

/-- At `z = 0`, `PaperLib.Complex.cardioidKernel 0 = 1`. -/
theorem cardioidKernel_zero : cardioidKernel 0 = 1 := by simp

/-- The sine starlike kernel `φ_sin(z) = 1 + sin z`. -/
noncomputable def sineKernel (z : ℂ) : ℂ := 1 + _root_.Complex.sin z

theorem sineKernel_def : sineKernel = fun z ↦ 1 + _root_.Complex.sin z := by
  ext z
  rw [sineKernel]

@[simp, grind =]
theorem sineKernel_apply (z : ℂ) : sineKernel z = 1 + _root_.Complex.sin z := by
  rw [sineKernel]

/-- At `z = 0`, `PaperLib.Complex.sineKernel 0 = 1`. -/
theorem sineKernel_zero : sineKernel 0 = 1 := by simp

/-- The lune starlike kernel `φ_☾(z) = z + exp((1 / 2) * log (1 + z²))`. -/
noncomputable def luneKernel (z : ℂ) : ℂ :=
  z + _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z ^ 2))

theorem luneKernel_def :
    luneKernel = fun z ↦
      z + _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z ^ 2)) := by
  ext z
  rw [luneKernel]

@[simp, grind =]
theorem luneKernel_apply (z : ℂ) :
    luneKernel z = z + _root_.Complex.exp ((1 / 2 : ℂ) * _root_.Complex.log (1 + z ^ 2)) := by
  rw [luneKernel]

/-- At `z = 0`, `PaperLib.Complex.luneKernel 0 = 1`. -/
theorem luneKernel_zero : luneKernel 0 = 1 := by simp

/-- The rational starlike kernel `φ_R(z) = 1 + z * (k + z) / (k * (k - z))` where `k = √2 + 1`.
-/
noncomputable def rationalStarKernel (z : ℂ) : ℂ :=
  let k : ℂ := ((Real.sqrt 2 + 1 : ℝ) : ℂ)
  1 + z * (k + z) / (k * (k - z))

theorem rationalStarKernel_def :
    rationalStarKernel = fun z ↦
      let k : ℂ := ((Real.sqrt 2 + 1 : ℝ) : ℂ)
      1 + z * (k + z) / (k * (k - z)) := by
  ext z
  rw [rationalStarKernel]

@[simp, grind =]
theorem rationalStarKernel_apply (z : ℂ) :
    rationalStarKernel z =
      1 + z * (((Real.sqrt 2 + 1 : ℝ) : ℂ) + z) /
        (((Real.sqrt 2 + 1 : ℝ) : ℂ) * (((Real.sqrt 2 + 1 : ℝ) : ℂ) - z)) := by
  rw [rationalStarKernel]

/-- At `z = 0`, `PaperLib.Complex.rationalStarKernel 0 = 1`. -/
theorem rationalStarKernel_zero : rationalStarKernel 0 = 1 := by simp

/-- The left-lemniscate starlike kernel
`φ_RL(z) = √2 - (√2 - 1) * exp((1 / 2) * log ((1 - z) / (1 + 2(√2 - 1)z)))`. -/
noncomputable def leftLemniscateKernel (z : ℂ) : ℂ :=
  (Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
    _root_.Complex.exp ((1 / 2 : ℂ) *
      _root_.Complex.log ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z)))

theorem leftLemniscateKernel_def :
    leftLemniscateKernel = fun z ↦
      (Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        _root_.Complex.exp ((1 / 2 : ℂ) *
          _root_.Complex.log ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z))) := by
  ext z
  rw [leftLemniscateKernel]

@[simp, grind =]
theorem leftLemniscateKernel_apply (z : ℂ) :
    leftLemniscateKernel z =
      (Real.sqrt 2 : ℂ) - ((Real.sqrt 2 - 1 : ℝ) : ℂ) *
        _root_.Complex.exp ((1 / 2 : ℂ) *
          _root_.Complex.log ((1 - z) / (1 + ((2 * (Real.sqrt 2 - 1) : ℝ) : ℂ) * z))) := by
  rw [leftLemniscateKernel]

/-- At `z = 0`, `PaperLib.Complex.leftLemniscateKernel 0 = 1`. -/
theorem leftLemniscateKernel_zero : leftLemniscateKernel 0 = 1 := by
  rw [leftLemniscateKernel_apply]
  simp only [sub_zero, mul_zero, add_zero, div_one, _root_.Complex.log_one, mul_zero,
    _root_.Complex.exp_zero, mul_one]
  push_cast
  ring

/-- The strongly starlike kernel `φ_γ(z) = exp(γ * log ((1 + z) / (1 - z)))`. -/
noncomputable def stronglyStarlikeKernel (γ : ℝ) (z : ℂ) : ℂ :=
  _root_.Complex.exp ((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z)))

theorem stronglyStarlikeKernel_def (γ : ℝ) :
    stronglyStarlikeKernel γ = fun z ↦
      _root_.Complex.exp ((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))) := by
  ext z
  rw [stronglyStarlikeKernel]

@[simp, grind =]
theorem stronglyStarlikeKernel_apply (γ : ℝ) (z : ℂ) :
    stronglyStarlikeKernel γ z =
      _root_.Complex.exp ((γ : ℂ) * _root_.Complex.log ((1 + z) / (1 - z))) := by
  rw [stronglyStarlikeKernel]

/-- At `z = 0`, `PaperLib.Complex.stronglyStarlikeKernel γ 0 = 1`. -/
theorem stronglyStarlikeKernel_zero (γ : ℝ) : stronglyStarlikeKernel γ 0 = 1 := by simp

/-- The nephroid starlike kernel `φ_Ne(z) = 1 + z - z³ / 3`. -/
noncomputable def nephroidKernel (z : ℂ) : ℂ := 1 + z - z ^ 3 / 3

theorem nephroidKernel_def : nephroidKernel = fun z ↦ 1 + z - z ^ 3 / 3 := by
  ext z
  rw [nephroidKernel]

@[simp, grind =]
theorem nephroidKernel_apply (z : ℂ) : nephroidKernel z = 1 + z - z ^ 3 / 3 := by
  rw [nephroidKernel]

/-- At `z = 0`, `PaperLib.Complex.nephroidKernel 0 = 1`. -/
theorem nephroidKernel_zero : nephroidKernel 0 = 1 := by simp

/-- The sigmoid starlike kernel `φ_SG(z) = 2 / (1 + exp (-z))`. -/
noncomputable def sigmoidKernel (z : ℂ) : ℂ := 2 / (1 + _root_.Complex.exp (-z))

theorem sigmoidKernel_def : sigmoidKernel = fun z ↦ 2 / (1 + _root_.Complex.exp (-z)) := by
  ext z
  rw [sigmoidKernel]

@[simp, grind =]
theorem sigmoidKernel_apply (z : ℂ) : sigmoidKernel z = 2 / (1 + _root_.Complex.exp (-z)) := by
  rw [sigmoidKernel]

/-- At `z = 0`, `PaperLib.Complex.sigmoidKernel 0 = 1`. -/
theorem sigmoidKernel_zero : sigmoidKernel 0 = 1 := by
  rw [sigmoidKernel_apply]
  norm_num

end ClassicalKernels

/-! ### Classical Ma–Minda starlike subclasses -/

section Subclasses

/-- The class $\mathcal{S}^*_L$ of lemniscate starlike functions
(`IsMaMindaStarlike lemniscateKernel`). -/
def IsLemniscateStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike lemniscateKernel f

theorem isLemniscateStarlike_def (f : ℂ → ℂ) :
    IsLemniscateStarlike f ↔ IsMaMindaStarlike lemniscateKernel f := Iff.rfl

@[simp, grind =]
theorem isLemniscateStarlike_iff (f : ℂ → ℂ) :
    IsLemniscateStarlike f ↔ IsMaMindaStarlike lemniscateKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsLemniscateStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLemniscateStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLemniscateStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLemniscateStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is lemniscate starlike. -/
theorem isLemniscateStarlike_id : IsLemniscateStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one lemniscateKernel_zero

/-- Negative witness: the constant zero map is not lemniscate starlike. -/
theorem not_isLemniscateStarlike_const_zero : ¬ IsLemniscateStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}_p$ of parabolic starlike functions (`IsMaMindaStarlike parabolicKernel`).
-/
def IsParabolicStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike parabolicKernel f

theorem isParabolicStarlike_def (f : ℂ → ℂ) :
    IsParabolicStarlike f ↔ IsMaMindaStarlike parabolicKernel f := Iff.rfl

@[simp, grind =]
theorem isParabolicStarlike_iff (f : ℂ → ℂ) :
    IsParabolicStarlike f ↔ IsMaMindaStarlike parabolicKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsParabolicStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsParabolicStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsParabolicStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsParabolicStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is parabolic starlike. -/
theorem isParabolicStarlike_id : IsParabolicStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one parabolicKernel_zero

/-- Negative witness: the constant zero map is not parabolic starlike. -/
theorem not_isParabolicStarlike_const_zero : ¬ IsParabolicStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_e$ of exponential starlike functions
(`IsMaMindaStarlike exponentialKernel`). -/
def IsExponentialStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike exponentialKernel f

theorem isExponentialStarlike_def (f : ℂ → ℂ) :
    IsExponentialStarlike f ↔ IsMaMindaStarlike exponentialKernel f := Iff.rfl

@[simp, grind =]
theorem isExponentialStarlike_iff (f : ℂ → ℂ) :
    IsExponentialStarlike f ↔ IsMaMindaStarlike exponentialKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsExponentialStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsExponentialStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsExponentialStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsExponentialStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is exponential starlike. -/
theorem isExponentialStarlike_id : IsExponentialStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one exponentialKernel_zero

/-- Negative witness: the constant zero map is not exponential starlike. -/
theorem not_isExponentialStarlike_const_zero : ¬ IsExponentialStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_c$ of cardioid starlike functions (`IsMaMindaStarlike cardioidKernel`).
-/
def IsCardioidStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike cardioidKernel f

theorem isCardioidStarlike_def (f : ℂ → ℂ) :
    IsCardioidStarlike f ↔ IsMaMindaStarlike cardioidKernel f := Iff.rfl

@[simp, grind =]
theorem isCardioidStarlike_iff (f : ℂ → ℂ) :
    IsCardioidStarlike f ↔ IsMaMindaStarlike cardioidKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsCardioidStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsCardioidStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsCardioidStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsCardioidStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is cardioid starlike. -/
theorem isCardioidStarlike_id : IsCardioidStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one cardioidKernel_zero

/-- Negative witness: the constant zero map is not cardioid starlike. -/
theorem not_isCardioidStarlike_const_zero : ¬ IsCardioidStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_{\sin}$ of sine starlike functions (`IsMaMindaStarlike sineKernel`).
-/
def IsSineStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike sineKernel f

theorem isSineStarlike_def (f : ℂ → ℂ) :
    IsSineStarlike f ↔ IsMaMindaStarlike sineKernel f := Iff.rfl

@[simp, grind =]
theorem isSineStarlike_iff (f : ℂ → ℂ) :
    IsSineStarlike f ↔ IsMaMindaStarlike sineKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsSineStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSineStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsSineStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSineStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is sine starlike. -/
theorem isSineStarlike_id : IsSineStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one sineKernel_zero

/-- Negative witness: the constant zero map is not sine starlike. -/
theorem not_isSineStarlike_const_zero : ¬ IsSineStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_{\leftmoon}$ of lune starlike functions
(`IsMaMindaStarlike luneKernel`). -/
def IsLuneStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike luneKernel f

theorem isLuneStarlike_def (f : ℂ → ℂ) :
    IsLuneStarlike f ↔ IsMaMindaStarlike luneKernel f := Iff.rfl

@[simp, grind =]
theorem isLuneStarlike_iff (f : ℂ → ℂ) :
    IsLuneStarlike f ↔ IsMaMindaStarlike luneKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsLuneStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLuneStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLuneStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLuneStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is lune starlike. -/
theorem isLuneStarlike_id : IsLuneStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one luneKernel_zero

/-- Negative witness: the constant zero map is not lune starlike. -/
theorem not_isLuneStarlike_const_zero : ¬ IsLuneStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_R$ of rational starlike functions
(`IsMaMindaStarlike rationalStarKernel`). -/
def IsRationalStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike rationalStarKernel f

theorem isRationalStarlike_def (f : ℂ → ℂ) :
    IsRationalStarlike f ↔ IsMaMindaStarlike rationalStarKernel f := Iff.rfl

@[simp, grind =]
theorem isRationalStarlike_iff (f : ℂ → ℂ) :
    IsRationalStarlike f ↔ IsMaMindaStarlike rationalStarKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsRationalStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsRationalStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsRationalStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsRationalStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is rational starlike. -/
theorem isRationalStarlike_id : IsRationalStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one rationalStarKernel_zero

/-- Negative witness: the constant zero map is not rational starlike. -/
theorem not_isRationalStarlike_const_zero : ¬ IsRationalStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_{RL}$ of left-lemniscate starlike functions
(`IsMaMindaStarlike leftLemniscateKernel`). -/
def IsLeftLemniscateStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike leftLemniscateKernel f

theorem isLeftLemniscateStarlike_def (f : ℂ → ℂ) :
    IsLeftLemniscateStarlike f ↔ IsMaMindaStarlike leftLemniscateKernel f := Iff.rfl

@[simp, grind =]
theorem isLeftLemniscateStarlike_iff (f : ℂ → ℂ) :
    IsLeftLemniscateStarlike f ↔ IsMaMindaStarlike leftLemniscateKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsLeftLemniscateStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsLeftLemniscateStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsLeftLemniscateStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsLeftLemniscateStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is left-lemniscate starlike. -/
theorem isLeftLemniscateStarlike_id : IsLeftLemniscateStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one leftLemniscateKernel_zero

/-- Negative witness: the constant zero map is not left-lemniscate starlike. -/
theorem not_isLeftLemniscateStarlike_const_zero : ¬ IsLeftLemniscateStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_\gamma$ of strongly starlike functions of order `γ`
(`IsMaMindaStarlike (stronglyStarlikeKernel γ)`). -/
def IsStronglyStarlike (γ : ℝ) (f : ℂ → ℂ) : Prop :=
  IsMaMindaStarlike (stronglyStarlikeKernel γ) f

theorem isStronglyStarlike_def (γ : ℝ) (f : ℂ → ℂ) :
    IsStronglyStarlike γ f ↔ IsMaMindaStarlike (stronglyStarlikeKernel γ) f := Iff.rfl

@[simp, grind =]
theorem isStronglyStarlike_iff (γ : ℝ) (f : ℂ → ℂ) :
    IsStronglyStarlike γ f ↔ IsMaMindaStarlike (stronglyStarlikeKernel γ) f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsStronglyStarlike γ` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStronglyStarlike.congr {γ : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsStronglyStarlike γ f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStronglyStarlike γ f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is strongly starlike of every order `γ`. -/
theorem isStronglyStarlike_id (γ : ℝ) : IsStronglyStarlike γ id :=
  isMaMindaStarlike_id_of_map_zero_eq_one (stronglyStarlikeKernel_zero γ)

/-- Negative witness: the constant zero map is not strongly starlike of any order `γ`. -/
theorem not_isStronglyStarlike_const_zero (γ : ℝ) : ¬ IsStronglyStarlike γ (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_{N_e}$ of nephroid starlike functions
(`IsMaMindaStarlike nephroidKernel`). -/
def IsNephroidStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike nephroidKernel f

theorem isNephroidStarlike_def (f : ℂ → ℂ) :
    IsNephroidStarlike f ↔ IsMaMindaStarlike nephroidKernel f := Iff.rfl

@[simp, grind =]
theorem isNephroidStarlike_iff (f : ℂ → ℂ) :
    IsNephroidStarlike f ↔ IsMaMindaStarlike nephroidKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsNephroidStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsNephroidStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsNephroidStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsNephroidStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is nephroid starlike. -/
theorem isNephroidStarlike_id : IsNephroidStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one nephroidKernel_zero

/-- Negative witness: the constant zero map is not nephroid starlike. -/
theorem not_isNephroidStarlike_const_zero : ¬ IsNephroidStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

/-- The class $\mathcal{S}^*_{SG}$ of sigmoid starlike functions
(`IsMaMindaStarlike sigmoidKernel`). -/
def IsSigmoidStarlike (f : ℂ → ℂ) : Prop := IsMaMindaStarlike sigmoidKernel f

theorem isSigmoidStarlike_def (f : ℂ → ℂ) :
    IsSigmoidStarlike f ↔ IsMaMindaStarlike sigmoidKernel f := Iff.rfl

@[simp, grind =]
theorem isSigmoidStarlike_iff (f : ℂ → ℂ) :
    IsSigmoidStarlike f ↔ IsMaMindaStarlike sigmoidKernel f := Iff.rfl

/-- Congruence of `PaperLib.Complex.IsSigmoidStarlike` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSigmoidStarlike.congr {f₁ f₂ : ℂ → ℂ} (hf : IsSigmoidStarlike f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsSigmoidStarlike f₂ :=
  IsMaMindaStarlike.congr hf heq

/-- Positive witness: `id` is sigmoid starlike. -/
theorem isSigmoidStarlike_id : IsSigmoidStarlike id :=
  isMaMindaStarlike_id_of_map_zero_eq_one sigmoidKernel_zero

/-- Negative witness: the constant zero map is not sigmoid starlike. -/
theorem not_isSigmoidStarlike_const_zero : ¬ IsSigmoidStarlike (fun _ ↦ 0) :=
  not_isMaMindaStarlike_const _ 0

end Subclasses

end PaperLib.Complex
