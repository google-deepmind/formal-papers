module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Wiener's Doubly Invariant Subspace Theorem

This module develops basic theory for doubly invariant (reducing) subspaces of bounded linear
operators on complex Hilbert spaces, range and uniqueness properties of indicator multiplication
operators $M_{\mathbf{1}_\sigma}$ on $L^2_\mu$, Wiener's characterization of subspaces invariant
under a dense $*$-subalgebra of $C(\alpha, \mathbb{C})$, and Wiener's doubly invariant subspace
theorem for the bilateral shift $M_z$ on $L^2_\mu(\mathbb{T})$. All proofs use only the standard
Lean axioms.

## Main declarations

- `ContinuousLinearMap.IsDoublyInvariant`, `ContinuousLinearMap.isDoublyInvariant_def`,
  `ContinuousLinearMap.isDoublyInvariant_iff`,
  `ContinuousLinearMap.isDoublyInvariant_iff_image_eq_of_unitary`: doubly invariant subspaces and
  characterization for unitary operators.
- `MeasureTheory.range_multiplicationOperator_indicatorConstLp_eq`,
  `MeasureTheory.indicatorConstLp_ae_eq_of_range_eq`: range and $\mu$-a.e. support uniqueness of
  indicator multiplication operators on $L^2_\mu$.
- `MeasureTheory.doublyInvariant_of_starSubalgebra_dense`: Wiener representation of closed
  subspaces invariant under a uniformly dense $*$-subalgebra of $C(\alpha, \mathbb{C})$.
- `MeasureTheory.shiftCircleOp`, `MeasureTheory.shiftCircleOp_def`,
  `MeasureTheory.adjoint_shiftCircleOp`, `MeasureTheory.isDoublyInvariant_shiftCircleOp_iff`,
  `MeasureTheory.wiener_doublyInvariant_circle`,
  `MeasureTheory.wiener_doublyInvariant_circle_doublyInvariant`: bilateral shift on
  $L^2_\mu(\mathbb{T})$ and Wiener's doubly invariant subspace theorem on the unit circle.
-/

public section

noncomputable section

open Filter Topology InnerProductSpace

namespace ContinuousLinearMap

/-- A submodule `E` of a complex Hilbert space `H` is *doubly invariant* under a bounded linear
operator `T : H →L[ℂ] H` if `E` is invariant under both `T` and its Hilbert-space adjoint `T†`. -/
@[expose] def IsDoublyInvariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (E : Submodule ℂ H) : Prop :=
  E.map T.toLinearMap ≤ E ∧ E.map (ContinuousLinearMap.adjoint T).toLinearMap ≤ E

/-- Definitional unfolding of `ContinuousLinearMap.IsDoublyInvariant`. -/
theorem isDoublyInvariant_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (E : Submodule ℂ H) :
    IsDoublyInvariant T E ↔
      E.map T.toLinearMap ≤ E ∧ E.map (ContinuousLinearMap.adjoint T).toLinearMap ≤ E :=
  Iff.rfl

/-- Elementwise characterization of `ContinuousLinearMap.IsDoublyInvariant`. -/
@[simp] theorem isDoublyInvariant_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (E : Submodule ℂ H) :
    IsDoublyInvariant T E ↔
      (∀ x ∈ E, T x ∈ E) ∧ (∀ x ∈ E, ContinuousLinearMap.adjoint T x ∈ E) := by
  simp only [isDoublyInvariant_def, Submodule.map_le_iff_le_comap]
  rfl

/-- For a unitary operator `T` on a complex Hilbert space (`T† ∘ T = I` and `T ∘ T† = I`),
double invariance of a submodule `E` is equivalent to `T '' E = E`. -/
theorem isDoublyInvariant_iff_image_eq_of_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hadj_comp : ContinuousLinearMap.adjoint T ∘L T = ContinuousLinearMap.id ℂ H)
    (hcomp_adj : T ∘L ContinuousLinearMap.adjoint T = ContinuousLinearMap.id ℂ H)
    (E : Submodule ℂ H) :
    IsDoublyInvariant T E ↔ Set.image T (E : Set H) = (E : Set H) := by
  rw [isDoublyInvariant_iff]
  constructor
  · rintro ⟨hT, hadj⟩
    ext y
    simp only [Set.mem_image, SetLike.mem_coe]
    refine ⟨?_, fun hy ↦ ⟨ContinuousLinearMap.adjoint T y, hadj y hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hT x hx
    · simpa using DFunLike.congr_fun hcomp_adj y
  · intro himg
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← SetLike.mem_coe, ← himg]
      exact ⟨x, hx, rfl⟩
    · rw [← SetLike.mem_coe, ← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h := DFunLike.congr_fun hadj_comp x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      rwa [h]

end ContinuousLinearMap

namespace MeasureTheory

section MultiplicationOps

variable {alpha : Type*} [MeasurableSpace alpha]

private theorem multiplicationOperator_cts_one [TopologicalSpace alpha] [CompactSpace alpha]
    [BorelSpace alpha] (mu : Measure alpha) [IsFiniteMeasure mu] (g : Lp ℂ 2 mu) :
    Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (1 : C(alpha, ℂ))) g = g := by
  ext
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ (1 : C(alpha, ℂ))) g,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) (1 : C(alpha, ℂ))] with x hmul h1
  rw [hmul, h1, one_apply, one_smul]

private theorem multiplicationOperator_cts_mul [TopologicalSpace alpha] [CompactSpace alpha]
    [BorelSpace alpha] (mu : Measure alpha) [IsFiniteMeasure mu]
    (p q : C(alpha, ℂ)) (g : Lp ℂ 2 mu) :
    Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (p * q)) g =
      Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p)
        (Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ q) g) := by
  ext
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ (p * q)) g,
    Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ p)
      (Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ q) g),
    Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ q) g,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) (p * q),
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) p,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) q] with x hpq hp hq h1 h2 h3
  rw [hpq, h1, mul_apply, hp, h2, hq, h3, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

/-- The range of multiplication by $\mathbf{1}_\sigma$ on $L^2_\mu(\alpha)$ consists of
all $f \in L^2_\mu(\alpha)$ vanishing $\mu$-almost everywhere outside $\sigma$. -/
theorem range_multiplicationOperator_indicatorConstLp_eq (mu : Measure alpha)
    [IsFiniteMeasure mu] {sigma : Set alpha} (hsigma : MeasurableSet sigma) :
    Set.range (Lp.multiplicationOperator
      (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))) =
      {f : Lp ℂ 2 mu | ∀ᵐ x ∂mu, x ∈ sigmaᶜ → (f : alpha → ℂ) x = 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨?_, fun hf ↦ ⟨f, ?_⟩⟩
  · rintro ⟨g, rfl⟩
    filter_upwards [Lp.multiplicationOperator_ae
        (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ)) g,
      indicatorConstLp_coeFn (p := ⊤) (μ := mu) (s := sigma) (hs := hsigma)
        (hμs := measure_ne_top mu sigma) (c := (1 : ℂ))] with x hmul hind hx
    rw [hmul, hind, Set.indicator_of_notMem hx, zero_smul]
  · ext
    filter_upwards [Lp.multiplicationOperator_ae
        (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ)) f,
      indicatorConstLp_coeFn (p := ⊤) (μ := mu) (s := sigma) (hs := hsigma)
        (hμs := measure_ne_top mu sigma) (c := (1 : ℂ)), hf] with x hmul hind hfx
    rw [hmul, hind]
    by_cases hx : x ∈ sigma <;> simp [hx, hfx]

/-- Uniqueness up to $\mu$-null sets of the supporting set $\sigma$ of an indicator
multiplication range $M_{\mathbf{1}_\sigma} L^2_\mu(\alpha)$. -/
theorem indicatorConstLp_ae_eq_of_range_eq (mu : Measure alpha) [IsFiniteMeasure mu]
    {sigma1 sigma2 : Set alpha} (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2)
    (hrange : Set.range (Lp.multiplicationOperator (E := ℂ) (p := 2)
      (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ))) =
      Set.range (Lp.multiplicationOperator (E := ℂ) (p := 2)
        (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ)))) :
    sigma1 =ᵐ[mu] sigma2 := by
  let u : Lp ℂ 2 mu := (memLp_const (1 : ℂ)).toLp (fun _ : alpha ↦ (1 : ℂ))
  have hu : (u : alpha → ℂ) =ᵐ[mu] fun _ ↦ (1 : ℂ) := MemLp.coeFn_toLp _
  have hmem12 : Lp.multiplicationOperator
      (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ)) u ∈
      Set.range (Lp.multiplicationOperator (E := ℂ) (p := 2)
        (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ))) := by
    rw [← hrange]; exact ⟨u, rfl⟩
  have hmem21 : Lp.multiplicationOperator
      (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ)) u ∈
      Set.range (Lp.multiplicationOperator (E := ℂ) (p := 2)
        (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ))) := by
    rw [hrange]; exact ⟨u, rfl⟩
  rw [range_multiplicationOperator_indicatorConstLp_eq mu h2, Set.mem_ofPred_eq] at hmem12
  rw [range_multiplicationOperator_indicatorConstLp_eq mu h1, Set.mem_ofPred_eq] at hmem21
  have hae : ∀ᵐ x ∂mu, x ∈ sigma1 ↔ x ∈ sigma2 := by
    filter_upwards [hmem12, hmem21,
      Lp.multiplicationOperator_ae
        (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ)) u,
      indicatorConstLp_coeFn (p := ⊤) (μ := mu) (s := sigma1) (hs := h1)
        (hμs := measure_ne_top mu sigma1) (c := (1 : ℂ)),
      Lp.multiplicationOperator_ae
        (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ)) u,
      indicatorConstLp_coeFn (p := ⊤) (μ := mu) (s := sigma2) (hs := h2)
        (hμs := measure_ne_top mu sigma2) (c := (1 : ℂ)),
      hu] with x h12 h21 hm1 hi1 hm2 hi2 hux
    refine ⟨fun hx1 ↦ by_contra fun hx2 ↦ ?_, fun hx2 ↦ by_contra fun hx1 ↦ ?_⟩
    · have h0 := h12 hx2
      rw [hm1, hi1, hux, Set.indicator_of_mem hx1, smul_eq_mul, mul_one] at h0
      exact one_ne_zero h0
    · have h0 := h21 hx1
      rw [hm2, hi2, hux, Set.indicator_of_mem hx2, smul_eq_mul, mul_one] at h0
      exact one_ne_zero h0
  filter_upwards [hae] with x hx
  exact hx

end MultiplicationOps

section DenseStarSubalgebra

variable {alpha : Type*} [TopologicalSpace alpha] [CompactSpace alpha] [T2Space alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]

private theorem denseRange_toLp2_starSubalgebra (mu : Measure alpha)
    [IsFiniteMeasure mu] [mu.WeaklyRegular]
    (A : StarSubalgebra ℂ C(alpha, ℂ)) (hdenseA : DenseRange (Subtype.val : A → C(alpha, ℂ))) :
    DenseRange (fun f : A ↦ ContinuousMap.toLp 2 mu ℂ f.val) :=
  (ContinuousMap.toLp_denseRange (α := alpha) (E := ℂ) (p := 2) (μ := mu) (𝕜 := ℂ)
    (by norm_num)).comp hdenseA (ContinuousMap.toLp 2 mu ℂ).continuous

private theorem eq_zero_of_inner_starSubalgebra_eq_zero (mu : Measure alpha)
    [IsFiniteMeasure mu] [mu.WeaklyRegular]
    (A : StarSubalgebra ℂ C(alpha, ℂ)) (hdenseA : DenseRange (Subtype.val : A → C(alpha, ℂ)))
    (h : Lp ℂ 2 mu) (horth : ∀ f ∈ A, ⟪ContinuousMap.toLp 2 mu ℂ f, h⟫_ℂ = 0) :
    h = 0 := by
  have hcont : Continuous (fun g : Lp ℂ 2 mu ↦ ⟪g, h⟫_ℂ) :=
    Continuous.inner continuous_id continuous_const
  have hall : ∀ g : Lp ℂ 2 mu, ⟪g, h⟫_ℂ = 0 := fun g ↦
    (denseRange_toLp2_starSubalgebra mu A hdenseA).induction_on
      (p := fun u : Lp ℂ 2 mu ↦ ⟪u, h⟫_ℂ = 0) g (isClosed_eq hcont continuous_const)
      fun ⟨f, hf⟩ ↦ horth f hf
  exact inner_self_eq_zero.mp (hall h)

private def clampUnitDisk (z : ℂ) : ℂ := ((max (1 : ℝ) ‖z‖)⁻¹ : ℝ) • z

private theorem continuous_clampUnitDisk : Continuous clampUnitDisk :=
  ((continuous_const.max continuous_norm).inv₀ fun z : ℂ ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖))).smul continuous_id

private theorem norm_clampUnitDisk_le_one (z : ℂ) : ‖clampUnitDisk z‖ ≤ 1 := by
  have hpos : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖z‖)
  rw [clampUnitDisk, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_eq_div, div_le_one hpos]
  exact le_max_right 1 ‖z‖

private theorem clampUnitDisk_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : clampUnitDisk z = z := by
  simp [clampUnitDisk, max_eq_left hz]

private theorem ae_eq_zero_of_integral_starSubalgebra_mul_eq_zero (mu : Measure alpha)
    [IsFiniteMeasure mu] [mu.WeaklyRegular]
    (A : StarSubalgebra ℂ C(alpha, ℂ)) (hdenseA : DenseRange (Subtype.val : A → C(alpha, ℂ)))
    {h : alpha → ℂ} (hh : Integrable h mu)
    (horth : ∀ f ∈ A, ∫ x, f x * h x ∂mu = 0) :
    h =ᵐ[mu] 0 := by
  let G : C(alpha, ℂ) → ℂ := fun g ↦ ∫ x, g x * h x ∂mu
  have hG_cont : Continuous G := by
    refine Metric.continuous_iff.mpr fun g ε hε ↦ ?_
    let C : ℝ := ∫ x, ‖h x‖ ∂mu
    have hC_nonneg : 0 ≤ C := integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨ε / (C + 1), div_pos hε (by positivity), fun g' hg' ↦ ?_⟩
    rw [dist_eq_norm, show G g' - G g = ∫ x, (g' x - g x) * h x ∂mu by
      rw [← integral_sub
        (hh.bdd_mul g'.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ g'.norm_coe_le_norm x))
        (hh.bdd_mul g.continuous.aestronglyMeasurable (ae_of_all _ fun x ↦ g.norm_coe_le_norm x))]
      congr 1 with x; ring]
    calc
      ‖∫ x, (g' x - g x) * h x ∂mu‖ ≤ ∫ x, ‖(g' x - g x) * h x‖ ∂mu :=
        norm_integral_le_integral_norm _
      _ = ∫ x, ‖g' x - g x‖ * ‖h x‖ ∂mu := by congr 1 with x; exact norm_mul _ _
      _ ≤ ∫ x, dist g' g * ‖h x‖ ∂mu := by
        refine integral_mono
          ((hh.norm.const_mul (dist g' g)).mono'
            ((g'.continuous.sub g.continuous).norm.aestronglyMeasurable.mul
              hh.norm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_))
          (hh.norm.const_mul (dist g' g))
          (fun x ↦ mul_le_mul_of_nonneg_right
            ((dist_eq_norm (g' x) (g x)).symm.trans_le (ContinuousMap.dist_apply_le_dist x))
            (norm_nonneg _))
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right
          ((dist_eq_norm (g' x) (g x)).symm.trans_le (ContinuousMap.dist_apply_le_dist x))
          (norm_nonneg _)
      _ = dist g' g * C := integral_const_mul _ _
      _ < (ε / (C + 1)) * (C + 1) := by nlinarith [dist_nonneg (x := g') (y := g)]
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hall_cts : ∀ g : C(alpha, ℂ), ∫ x, g x * h x ∂mu = 0 := fun g ↦
    hdenseA.induction_on (p := fun u : C(alpha, ℂ) ↦ G u = 0) g
      (isClosed_eq hG_cont continuous_const) fun ⟨f, hf⟩ ↦ horth f hf
  let h0 : alpha → ℂ := hh.1.mk h
  have hh0_meas : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  have hh_ae : h =ᵐ[mu] h0 := hh.1.ae_eq_mk
  let u : alpha → ℂ := fun x ↦ if h0 x = 0 then 0 else star (h0 x) / (‖h0 x‖ : ℂ)
  have hu_meas : Measurable u :=
    Measurable.ite (hh0_meas (measurableSet_singleton 0)) measurable_const
      ((continuous_star.measurable.comp hh0_meas).div
        (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.comp hh0_meas)))
  have hu_norm : ∀ x, ‖u x‖ ≤ 1 := by
    intro x; dsimp [u]; split_ifs with hx
    · simp
    · simp [div_self (norm_ne_zero_iff.mpr hx)]
  have hu_memLp : MemLp u 1 mu :=
    MemLp.of_bound hu_meas.aestronglyMeasurable 1 (ae_of_all _ hu_norm)
  let uL1 : Lp ℂ 1 mu := hu_memLp.toLp u
  have hu_closure : uL1 ∈ closure (Set.range (ContinuousMap.toLp 1 mu ℂ)) := by
    rw [(ContinuousMap.toLp_denseRange (α := alpha) (E := ℂ) (p := 1) (μ := mu) (𝕜 := ℂ)
      ENNReal.one_ne_top).closure_range]; trivial
  obtain ⟨fseq, hfseq_mem, hfseq_lim⟩ := mem_closure_iff_seq_limit.mp hu_closure
  choose gseq hgseq_eq using hfseq_mem
  have hglim : Tendsto (fun n ↦ ContinuousMap.toLp 1 mu ℂ (gseq n)) atTop (𝓝 uL1) := by
    simpa only [hgseq_eq] using hfseq_lim
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hglim).exists_seq_tendsto_ae
  have hae_g : ∀ᵐ x ∂mu, Tendsto (fun i ↦ gseq (ns i) x) atTop (𝓝 (u x)) := by
    have h1 : ∀ᵐ x ∂mu, ∀ i, (ContinuousMap.toLp 1 mu ℂ (gseq (ns i)) : alpha → ℂ) x =
        gseq (ns i) x :=
      ae_all_iff.mpr fun i ↦ ContinuousMap.coeFn_toLp (p := 1) (μ := mu) (𝕜 := ℂ) (gseq (ns i))
    filter_upwards [hns_ae, h1, MemLp.coeFn_toLp hu_memLp] with x hx hgi huL1
    rw [huL1] at hx; exact hx.congr fun i ↦ hgi i
  let gClamp : ℕ → C(alpha, ℂ) := fun i ↦
    ⟨fun x ↦ clampUnitDisk (gseq (ns i) x), continuous_clampUnitDisk.comp (gseq (ns i)).continuous⟩
  have hlim_int : Tendsto (fun i ↦ ∫ x, gClamp i x * h x ∂mu) atTop (𝓝 (∫ x, u x * h x ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖)
      (fun i ↦ (hh.bdd_mul (gClamp i).continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ norm_clampUnitDisk_le_one _)).aestronglyMeasurable)
      hh.norm (fun i ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_clampUnitDisk_le_one _)
    · filter_upwards [hae_g] with x hx
      rw [← clampUnitDisk_of_norm_le_one (hu_norm x)]
      exact ((continuous_clampUnitDisk.tendsto (u x)).comp hx).mul tendsto_const_nhds
  have hint_u_zero : ∫ x, u x * h x ∂mu = 0 := by
    have h0seq : (fun i ↦ ∫ x, gClamp i x * h x ∂mu) = fun _ ↦ 0 := by
      ext i; exact hall_cts (gClamp i)
    rw [h0seq] at hlim_int
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hu_mul_h0 : ∀ x, u x * h0 x = (‖h0 x‖ : ℂ) := by
    intro x; dsimp [u]; split_ifs with hx
    · simp [hx]
    · have hnorm_ne : (‖h0 x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hint_norm_zero : ∫ x, ‖h0 x‖ ∂mu = 0 := by
    have hcongr : ∫ x, u x * h x ∂mu = ∫ x, ((‖h0 x‖ : ℝ) : ℂ) ∂mu := by
      refine integral_congr_ae ?_; filter_upwards [hh_ae] with x hx; rw [hx, hu_mul_h0 x]
    rw [hcongr] at hint_u_zero
    have hre : Complex.reCLM (∫ x, ((‖h0 x‖ : ℝ) : ℂ) ∂mu) = 0 := by rw [hint_u_zero, map_zero]
    exact (Complex.reCLM.integral_comp_comm ((hh.congr hh_ae).norm.ofReal)).trans hre
  have hnorm_ae : (fun x ↦ ‖h0 x‖) =ᵐ[mu] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hh.congr hh_ae).norm).mp hint_norm_zero
  filter_upwards [hh_ae, hnorm_ae] with x hx hnx
  rw [hx]; exact norm_eq_zero.mp hnx

/-- **Wiener's subspace representation for dense $*$-subalgebras**: on a compact Hausdorff Borel
space $\alpha$ equipped with a finite weakly regular Borel measure $\mu$, any closed subspace
$E \subset L^2_\mu(\alpha)$ invariant under multiplication by a norm-dense $*$-subalgebra
$A \subset C(\alpha, \mathbb{C})$ has the form $E = M_{\mathbf{1}_\sigma} L^2_\mu(\alpha)$ for a
$\mu$-a.e. unique measurable set $\sigma \subset \alpha$. -/
theorem doublyInvariant_of_starSubalgebra_dense (mu : Measure alpha)
    [IsFiniteMeasure mu] [mu.WeaklyRegular]
    (E : Submodule ℂ (Lp ℂ 2 mu)) (hE : IsClosed (E : Set (Lp ℂ 2 mu)))
    {A : StarSubalgebra ℂ C(alpha, ℂ)} (hA : A.topologicalClosure = ⊤)
    (hinv : ∀ p ∈ A, ∀ g ∈ E,
      Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p) g ∈ E) :
    (∃ (sigma : Set alpha) (hsigma : MeasurableSet sigma),
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))) ∧
      (E : Set (Lp ℂ 2 mu)) =
        {f : Lp ℂ 2 mu | ∀ᵐ x ∂mu, x ∈ sigmaᶜ → (f : alpha → ℂ) x = 0}) ∧
    (∀ sigma1 sigma2 : Set alpha,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ))) →
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ))) →
      sigma1 =ᵐ[mu] sigma2) := by
  have : CompleteSpace E := hE.completeSpace_coe
  have hdenseA : DenseRange (Subtype.val : A → C(alpha, ℂ)) := by
    rw [denseRange_iff_closure_range, Subtype.range_coe]
    have htop := congrArg (fun S : StarSubalgebra ℂ C(alpha, ℂ) ↦ (S : Set C(alpha, ℂ))) hA
    simpa [StarSubalgebra.topologicalClosure_coe] using htop
  let oneL2 : Lp ℂ 2 mu := ContinuousMap.toLp 2 mu ℂ 1
  let f : Lp ℂ 2 mu := E.starProjection oneL2
  have hf_mem : f ∈ E := E.starProjection_apply_mem oneL2
  have horth_f : ∀ p ∈ A,
      ∫ x, p x * ((f : alpha → ℂ) x * (1 - star ((f : alpha → ℂ) x))) ∂mu = 0 := by
    intro p hp
    have hinner : ⟪oneL2 - f, Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p) f⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero oneL2 _ (hinv p hp f hf_mem)
    rw [MeasureTheory.L2.inner_def] at hinner
    have hcongr : ∫ x, ⟪((oneL2 - f : Lp ℂ 2 mu) : alpha → ℂ) x,
        (Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p) f : alpha → ℂ) x⟫_ℂ ∂mu =
        ∫ x, p x * ((f : alpha → ℂ) x * (1 - star ((f : alpha → ℂ) x))) ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub oneL2 f,
        ContinuousMap.coeFn_toLp (p := 2) (μ := mu) (𝕜 := ℂ) (1 : C(alpha, ℂ)),
        Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ p) f,
        ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) p] with x hsub h1 hmul hp_ae
      simp only [hsub, Pi.sub_apply, oneL2, h1, one_apply, hmul, hp_ae, smul_eq_mul,
        RCLike.inner_apply, map_sub, map_one, RCLike.star_def]
      ring
    rwa [hcongr] at hinner
  have hint_f : Integrable (fun x ↦ (f : alpha → ℂ) x * (1 - star ((f : alpha → ℂ) x))) mu :=
    (Lp.memLp f).integrable_mul ((memLp_const (1 : ℂ)).sub (Lp.memLp f).star)
  have hf_idem : ∀ᵐ x ∂mu, (f : alpha → ℂ) x * (1 - star ((f : alpha → ℂ) x)) = 0 :=
    ae_eq_zero_of_integral_starSubalgebra_mul_eq_zero mu A hdenseA hint_f horth_f
  let sigma : Set alpha := {x : alpha | (f : alpha → ℂ) x = 1}
  have hsigma : MeasurableSet sigma :=
    (Lp.stronglyMeasurable f).measurable (measurableSet_singleton 1)
  have hf_ae_ind : (f : alpha → ℂ) =ᵐ[mu] sigma.indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hf_idem] with x hx
    rcases mul_eq_zero.mp hx with h0 | h1
    · rw [h0, Set.indicator_of_notMem (by simp [sigma, h0])]
    · have hstar : star ((f : alpha → ℂ) x) = 1 := (sub_eq_zero.mp h1).symm
      have hx_eq : (f : alpha → ℂ) x = 1 := by simpa using congrArg star hstar
      rw [hx_eq, Set.indicator_of_mem (show x ∈ sigma from hx_eq)]
  let indOp : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
    Lp.multiplicationOperator (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))
  have hind_coe :
      (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ) : alpha → ℂ) =ᵐ[mu]
        sigma.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hsub1 : Set.range indOp ⊆ (E : Set (Lp ℂ 2 mu)) := by
    rintro _ ⟨g, rfl⟩
    refine (denseRange_toLp2_starSubalgebra mu A hdenseA).induction_on
      (p := fun u : Lp ℂ 2 mu ↦ indOp u ∈ E) g (hE.preimage indOp.continuous) ?_
    rintro ⟨p, hp⟩
    have heq_pf : indOp (ContinuousMap.toLp 2 mu ℂ p) =
        Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p) f := by
      ext
      filter_upwards [Lp.multiplicationOperator_ae
          (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))
          (ContinuousMap.toLp 2 mu ℂ p),
        hind_coe,
        ContinuousMap.coeFn_toLp (p := 2) (μ := mu) (𝕜 := ℂ) p,
        Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ p) f,
        ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) p,
        hf_ae_ind] with x h1 h2 h3 h4 h5 h6
      rw [h1, h2, h3, h4, h5, h6, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [heq_pf]; exact hinv p hp f hf_mem
  have hsub2 : (E : Set (Lp ℂ 2 mu)) ⊆ Set.range indOp := by
    intro g hg
    let r : Lp ℂ 2 mu := g - indOp g
    have hr_mem : r ∈ E := E.sub_mem hg (hsub1 ⟨g, rfl⟩)
    have hr_ae : ∀ᵐ x ∂mu,
        (r : alpha → ℂ) x * (1 - sigma.indicator (fun _ ↦ (1 : ℂ)) x) = (r : alpha → ℂ) x := by
      filter_upwards [Lp.coeFn_sub g (indOp g),
        Lp.multiplicationOperator_ae
          (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ)) g,
        hind_coe] with x hsub hmul hind
      simp only [r, indOp, hsub, Pi.sub_apply, hmul, hind, smul_eq_mul]
      by_cases hx : x ∈ sigma <;> simp [hx]
    have horth_r : ∀ p ∈ A, ⟪ContinuousMap.toLp 2 mu ℂ p, r⟫_ℂ = 0 := by
      intro p hp
      have hinner :
          ⟪oneL2 - f, Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (star p)) r⟫_ℂ = 0 :=
        Submodule.starProjection_inner_eq_zero oneL2 _ (hinv (star p) (star_mem hp) r hr_mem)
      rw [MeasureTheory.L2.inner_def] at hinner ⊢
      have hcongr : ∫ x, ⟪((oneL2 - f : Lp ℂ 2 mu) : alpha → ℂ) x,
          (Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (star p)) r : alpha → ℂ) x⟫_ℂ ∂mu =
          ∫ x, ⟪(ContinuousMap.toLp 2 mu ℂ p : alpha → ℂ) x, (r : alpha → ℂ) x⟫_ℂ ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub oneL2 f,
          ContinuousMap.coeFn_toLp (p := 2) (μ := mu) (𝕜 := ℂ) (1 : C(alpha, ℂ)),
          Lp.multiplicationOperator_ae (ContinuousMap.toLp ⊤ mu ℂ (star p)) r,
          ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu) (𝕜 := ℂ) (star p),
          ContinuousMap.coeFn_toLp (p := 2) (μ := mu) (𝕜 := ℂ) p,
          hf_ae_ind, hr_ae] with x hsub h1 hmul hsp hp_ae hfind hra
        simp only [hsub, Pi.sub_apply, oneL2, h1, one_apply, hmul, hsp,
          ContinuousMap.star_apply, hp_ae, hfind, smul_eq_mul, RCLike.inner_apply, map_sub,
          map_one, RCLike.star_def]
        have hreal : (starRingEnd ℂ) (sigma.indicator (fun _ ↦ (1 : ℂ)) x) =
            sigma.indicator (fun _ ↦ (1 : ℂ)) x := by by_cases hx : x ∈ sigma <;> simp [hx]
        rw [hreal]
        calc
          (starRingEnd ℂ) (p x) * (r : alpha → ℂ) x * (1 - sigma.indicator (fun _ ↦ (1 : ℂ)) x) =
              (starRingEnd ℂ) (p x) *
                ((r : alpha → ℂ) x * (1 - sigma.indicator (fun _ ↦ (1 : ℂ)) x)) := by ring
          _ = (starRingEnd ℂ) (p x) * (r : alpha → ℂ) x := by rw [hra]
          _ = (r : alpha → ℂ) x * (starRingEnd ℂ) (p x) := mul_comm _ _
      rwa [hcongr] at hinner
    have hr_zero : r = 0 := eq_zero_of_inner_starSubalgebra_eq_zero mu A hdenseA r horth_r
    exact ⟨g, (sub_eq_zero.mp hr_zero).symm⟩
  have heq_range : (E : Set (Lp ℂ 2 mu)) = Set.range indOp := Set.Subset.antisymm hsub2 hsub1
  refine ⟨⟨sigma, hsigma, heq_range,
      heq_range.trans (range_multiplicationOperator_indicatorConstLp_eq mu hsigma)⟩,
    fun sigma1 sigma2 h1 h2 hr1 hr2 ↦
      indicatorConstLp_ae_eq_of_range_eq mu h1 h2 (hr1.symm.trans hr2)⟩

end DenseStarSubalgebra

section CircleShift

private theorem circleCoord_star_mul :
    star (⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ : C(Circle, ℂ)) *
      ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ = 1 := by
  ext z
  change star (z : ℂ) * (z : ℂ) = 1
  rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private theorem circleCoord_mul_star :
    (⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ : C(Circle, ℂ)) *
      star ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩ = 1 := by
  rw [mul_comm, circleCoord_star_mul]

/-- The bilateral shift operator $M_z : L^2_\mu(\mathbb{T}) \to L^2_\mu(\mathbb{T})$ on the
unit circle `Circle`, defined by pointwise multiplication with $z \mapsto (z : \mathbb{C})$. -/
@[expose] def shiftCircleOp {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] : Lp ℂ 2 mu →L[ℂ] Lp ℂ 2 mu :=
  Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ
    ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩)

/-- Definitional unfolding of `MeasureTheory.shiftCircleOp`. -/
theorem shiftCircleOp_def {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] :
    shiftCircleOp mu = Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ
      ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩) :=
  rfl

/-- The Hilbert-space adjoint of `MeasureTheory.shiftCircleOp` on $L^2_\mu(\mathbb{T})$ is
multiplication by the conjugate character $z \mapsto \overline{(z : \mathbb{C})}$. -/
theorem adjoint_shiftCircleOp {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] :
    ContinuousLinearMap.adjoint (shiftCircleOp mu) =
      Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ
        (star ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩)) := by
  rw [shiftCircleOp_def, Lp.adjoint_multiplicationOperator]
  congr 1

private theorem adjoint_comp_shiftCircleOp {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] :
    ContinuousLinearMap.adjoint (shiftCircleOp mu) ∘L shiftCircleOp mu =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 mu) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    adjoint_shiftCircleOp, shiftCircleOp_def, ← multiplicationOperator_cts_mul mu _ _ g,
    circleCoord_star_mul, multiplicationOperator_cts_one mu g]

private theorem shiftCircleOp_comp_adjoint {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu] :
    shiftCircleOp mu ∘L ContinuousLinearMap.adjoint (shiftCircleOp mu) =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 mu) := by
  refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    adjoint_shiftCircleOp, shiftCircleOp_def, ← multiplicationOperator_cts_mul mu _ _ g,
    circleCoord_mul_star, multiplicationOperator_cts_one mu g]

/-- On $L^2_\mu(\mathbb{T})$, double invariance of a submodule `E` under
`MeasureTheory.shiftCircleOp` is equivalent to `shiftCircleOp mu '' E = E`. -/
theorem isDoublyInvariant_shiftCircleOp_iff {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) :
    ContinuousLinearMap.IsDoublyInvariant (shiftCircleOp mu) E ↔
      Set.image (shiftCircleOp mu) (E : Set (Lp ℂ 2 mu)) = (E : Set (Lp ℂ 2 mu)) :=
  ContinuousLinearMap.isDoublyInvariant_iff_image_eq_of_unitary (shiftCircleOp mu)
    (adjoint_comp_shiftCircleOp mu) (shiftCircleOp_comp_adjoint mu) E

/-- **Wiener's theorem on the unit circle**: for any finite Borel measure $\mu$ on $\mathbb{T}$
and any closed subspace $E \subset L^2_\mu(\mathbb{T})$, we have $M_z E = E$ if and only if
there exists a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{T}$ such that
$$E = M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{T})
  = \{f \in L^2_\mu(\mathbb{T}) : f = 0\;\mu\text{-a.e. on }\mathbb{T}\setminus\sigma\}.$$ -/
theorem wiener_doublyInvariant_circle {mC : MeasurableSpace Circle} [@BorelSpace Circle _ mC]
    (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) (hE : IsClosed (E : Set (Lp ℂ 2 mu))) :
    (Set.image (shiftCircleOp mu) (E : Set (Lp ℂ 2 mu)) = (E : Set (Lp ℂ 2 mu))) ↔
    (∃ (sigma : Set Circle) (hsigma : MeasurableSet sigma),
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))) ∧
      (E : Set (Lp ℂ 2 mu)) =
        {f : Lp ℂ 2 mu | ∀ᵐ z ∂mu, z ∈ sigmaᶜ → f z = 0}) ∧
    (∀ sigma1 sigma2 : Set Circle,
      ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ))) →
      (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
        (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ))) →
      sigma1 =ᵐ[mu] sigma2) := by
  have : mu.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure mu
  let cid : C(Circle, ℂ) := ⟨fun z : Circle ↦ (z : ℂ), continuous_subtypeVal⟩
  have hshift_def : shiftCircleOp mu = Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ cid) :=
    shiftCircleOp_def mu
  constructor
  · intro hinv_shift
    have hinv_star : ∀ g ∈ E,
        Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (star cid)) g ∈ E := by
      intro g hg
      have hg' : g ∈ Set.image (shiftCircleOp mu) (E : Set (Lp ℂ 2 mu)) := by rwa [hinv_shift]
      obtain ⟨h, hh, rfl⟩ := hg'
      rw [hshift_def, ← multiplicationOperator_cts_mul mu (star cid) cid h,
        circleCoord_star_mul, multiplicationOperator_cts_one mu h]
      exact hh
    let A0 : Subalgebra ℂ C(Circle, ℂ) :=
      { carrier := {p : C(Circle, ℂ) |
          ∀ g ∈ E, Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ p) g ∈ E}
        mul_mem' := fun {x y} hx hy g hg ↦ by
          rw [multiplicationOperator_cts_mul mu x y g]; exact hx _ (hy g hg)
        one_mem' := fun g hg ↦ by rw [multiplicationOperator_cts_one mu g]; exact hg
        add_mem' := fun {x y} hx hy g hg ↦ by
          rw [map_add, Lp.multiplicationOperator_add, add_apply]
          exact E.add_mem (hx g hg) (hy g hg)
        zero_mem' := fun g _ ↦ by
          rw [map_zero, Lp.multiplicationOperator_zero, zero_apply]
          exact E.zero_mem
        algebraMap_mem' := fun c g hg ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Lp.multiplicationOperator_smul,
            smul_apply, multiplicationOperator_cts_one mu g]
          exact E.smul_mem c hg }
    have hadj_le : (StarAlgebra.adjoin ℂ ({cid} : Set C(Circle, ℂ))).toSubalgebra ≤ A0 := by
      rw [StarAlgebra.adjoin_toSubalgebra]
      refine Algebra.adjoin_le ?_
      rintro x (hx | hx)
      · rcases Set.mem_singleton_iff.mp hx with rfl
        intro g hg
        rw [← SetLike.mem_coe, ← hshift_def, ← hinv_shift]
        exact ⟨g, hg, rfl⟩
      · have hx' : star x = cid := Set.mem_singleton_iff.mp hx
        have hxeq : x = star cid := by simpa using congrArg star hx'
        rw [hxeq]; exact hinv_star
    refine doublyInvariant_of_starSubalgebra_dense mu E hE
      (A := StarAlgebra.adjoin ℂ ({cid} : Set C(Circle, ℂ))) ?_ fun p hp ↦ hadj_le hp
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro z1 z2 hne
    exact ⟨cid, ⟨cid, StarAlgebra.subset_adjoin ℂ ({cid} : Set C(Circle, ℂ))
      (Set.mem_singleton _), rfl⟩, Subtype.coe_ne_coe.mpr hne⟩
  · rintro ⟨⟨sigma, hsigma, hrange, -⟩, -⟩
    have hcomm (phi : Lp ℂ 2 mu) :
        Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ cid)
          (Lp.multiplicationOperator
            (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ)) phi) =
          Lp.multiplicationOperator
            (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))
            (Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ cid) phi) :=
      DFunLike.congr_fun
        (Lp.commute_multiplicationOperator (E := ℂ) (ContinuousMap.toLp ⊤ mu ℂ cid)
          (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))).eq phi
    ext f
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨g, hg, rfl⟩
      rw [← SetLike.mem_coe, hrange] at hg ⊢
      obtain ⟨phi, rfl⟩ := hg
      refine ⟨shiftCircleOp mu phi, ?_⟩
      rw [hshift_def]
      exact (hcomm phi).symm
    · intro hf
      rw [← SetLike.mem_coe, hrange] at hf
      obtain ⟨phi, rfl⟩ := hf
      let psi : Lp ℂ 2 mu := Lp.multiplicationOperator (ContinuousMap.toLp ⊤ mu ℂ (star cid)) phi
      refine ⟨Lp.multiplicationOperator
          (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ)) psi, ?_, ?_⟩
      · rw [← SetLike.mem_coe, hrange]; exact ⟨psi, rfl⟩
      · rw [hshift_def, hcomm psi]
        dsimp [psi]
        rw [← multiplicationOperator_cts_mul mu cid (star cid) phi,
          circleCoord_mul_star, multiplicationOperator_cts_one mu phi]

/-- **Wiener's theorem on the unit circle** formulated in terms of double invariance under $M_z$
and $M_z^\dagger$: a closed subspace $E \subset L^2_\mu(\mathbb{T})$ is doubly invariant under
`MeasureTheory.shiftCircleOp` if and only if $E = M_{\mathbf{1}_\sigma} L^2_\mu(\mathbb{T})$
for a $\mu$-a.e. unique measurable set $\sigma \subset \mathbb{T}$. -/
theorem wiener_doublyInvariant_circle_doublyInvariant {mC : MeasurableSpace Circle}
    [@BorelSpace Circle _ mC] (mu : Measure Circle) [IsFiniteMeasure mu]
    (E : Submodule ℂ (Lp ℂ 2 mu)) (hE : IsClosed (E : Set (Lp ℂ 2 mu))) :
    ContinuousLinearMap.IsDoublyInvariant (shiftCircleOp mu) E ↔
      (∃ (sigma : Set Circle) (hsigma : MeasurableSet sigma),
        (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
          (indicatorConstLp ⊤ hsigma (measure_ne_top mu sigma) (1 : ℂ))) ∧
        (E : Set (Lp ℂ 2 mu)) =
          {f : Lp ℂ 2 mu | ∀ᵐ z ∂mu, z ∈ sigmaᶜ → f z = 0}) ∧
      (∀ sigma1 sigma2 : Set Circle,
        ∀ (h1 : MeasurableSet sigma1) (h2 : MeasurableSet sigma2),
        (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
          (indicatorConstLp ⊤ h1 (measure_ne_top mu sigma1) (1 : ℂ))) →
        (E : Set (Lp ℂ 2 mu)) = Set.range (Lp.multiplicationOperator
          (indicatorConstLp ⊤ h2 (measure_ne_top mu sigma2) (1 : ℂ))) →
        sigma1 =ᵐ[mu] sigma2) :=
  (isDoublyInvariant_shiftCircleOp_iff mu E).trans (wiener_doublyInvariant_circle mu E hE)

end CircleShift

end MeasureTheory

end

end
