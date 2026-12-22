module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Flat Periodic Euclidean Torus

The flat $L$-periodic torus $\mathbb{T}_L^\iota = (\mathbb{R} / L\mathbb{Z})^\iota$ modeled
as `PiLp 2 (fun _ : ι ↦ AddCircle L)` with its Euclidean quotient metric, canonical quotient map
`EuclideanSpace ℝ ι → PeriodicTorus ι L`, symmetric fundamental-domain lift to $(-L/2, L/2]^\iota$,
normalized Haar probability measure, $L^{|\iota|}$-normalized volume measure, translation and
negation invariance, local isometry and local volume preservation from $\mathbb{R}^\iota$, and
compactness.

## Main declarations

* `EuclideanGeometry.PeriodicTorus`: the flat $L$-periodic torus
  `PiLp 2 (fun _ : ι ↦ AddCircle L)`.
* `EuclideanGeometry.periodicTorusMk`, `EuclideanGeometry.periodicTorusMkAddHom`,
  `EuclideanGeometry.periodicTorusLift`: canonical quotient map from `EuclideanSpace ℝ ι` and
  measurable right-inverse lift onto the symmetric fundamental box $(-L/2, L/2]^\iota$.
* `EuclideanGeometry.norm_coe_addCircle_le_abs`,
  `EuclideanGeometry.dist_periodicTorusMk_le`,
  `EuclideanGeometry.dist_periodicTorusMk_eq_of_abs_le`,
  `EuclideanGeometry.injOn_periodicTorusMk_box`: global 1-Lipschitz projection, local isometry
  for coordinatewise differences at most $L/2$, and injectivity on fundamental cubes.
* `EuclideanGeometry.periodicTorusUniform`, `EuclideanGeometry.periodicTorusVolume`,
  `EuclideanGeometry.periodicTorusVolume_eq_smul_periodicTorusUniform`,
  `EuclideanGeometry.periodicTorusVolume_univ`,
  `EuclideanGeometry.periodicTorusVolume_real_univ`,
  `EuclideanGeometry.integral_periodicTorusVolume_eq_smul_uniform`: probability and volume measures
  on `PeriodicTorus ι L` and their normalization relation.
* `EuclideanGeometry.measurePreserving_add_left_periodicTorusUniform`,
  `EuclideanGeometry.measurePreserving_add_right_periodicTorusUniform`,
  `EuclideanGeometry.measurePreserving_neg_periodicTorusUniform`,
  `EuclideanGeometry.periodicTorusUniform_vadd_eq`,
  `EuclideanGeometry.periodicTorusVolume_vadd_eq`,
  `EuclideanGeometry.periodicTorusVolume_neg_eq`: translation and negation invariance.
* `EuclideanGeometry.measurePreserving_periodicTorusLift`,
  `EuclideanGeometry.measurePreserving_periodicTorusMk_box`,
  `EuclideanGeometry.periodicTorusVolume_image_periodicTorusMk_eq`,
  `EuclideanGeometry.periodicTorusVolume_image_periodicTorusMk_box_translate`,
  `EuclideanGeometry.periodicTorusVolume_image_periodicTorusMk_le`: local volume preservation and
  global projection volume contraction.
* `EuclideanGeometry.compactSpace_periodicTorus`,
  `EuclideanGeometry.periodicTorusVolume_real_univ_fin3_two`,
  `EuclideanGeometry.periodicTorus_fin3_two_witness`: compactness and concrete $3$-dimensional
  witnesses on $\mathbb{T}_2^3$.

## Source correspondence

* Textbook references: G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*,
  2nd ed., Wiley, 1999, Ch. 8; M. Berger, *Geometry I*, Springer, 1987, Ch. 9;
  I. Chavel, *Riemannian Geometry: A Modern Introduction*, 2nd ed., Cambridge, 2006, Ch. I.

## References

* Nan Chen, Quanling Deng, Samuel N. Stechmann, *Superfloe Parameterization with Physics
  Constraints for Uncertainty Quantification of Sea Ice Floes*, arXiv:2105.13569 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace EuclideanGeometry

/-! ### Carrier, Quotient Map, and Symmetric Fundamental-Domain Lift -/

/-- The flat $L$-periodic Euclidean torus $(\mathbb{R} / L\mathbb{Z})^\iota$ endowed with the
$\ell^2$ product metric on coordinates. -/
abbrev PeriodicTorus (ι : Type*) (L : ℝ) : Type _ :=
  PiLp 2 (fun _ : ι ↦ AddCircle L)

section Maps

variable {ι : Type*} (L : ℝ)

/-- Canonical quotient map projecting a vector in `EuclideanSpace ℝ ι` coordinatewise onto the
periodic torus `PeriodicTorus ι L`. -/
def periodicTorusMk (x : EuclideanSpace ℝ ι) : PeriodicTorus ι L :=
  WithLp.toLp 2 (fun i ↦ (x i : AddCircle L))

/-- Unfolding identity for `EuclideanGeometry.periodicTorusMk`. -/
theorem periodicTorusMk_def (x : EuclideanSpace ℝ ι) :
    periodicTorusMk L x = WithLp.toLp 2 (fun i ↦ (x i : AddCircle L)) := by
  rfl

@[simp]
theorem periodicTorusMk_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    periodicTorusMk L x i = (x i : AddCircle L) := by
  rfl

@[simp]
theorem periodicTorusMk_zero : periodicTorusMk (ι := ι) L 0 = 0 := by
  ext i
  rfl

@[simp]
theorem periodicTorusMk_add (x y : EuclideanSpace ℝ ι) :
    periodicTorusMk L (x + y) = periodicTorusMk L x + periodicTorusMk L y := by
  ext i
  rfl

@[simp]
theorem periodicTorusMk_neg (x : EuclideanSpace ℝ ι) :
    periodicTorusMk L (-x) = -periodicTorusMk L x := by
  ext i
  rfl

@[simp]
theorem periodicTorusMk_sub (x y : EuclideanSpace ℝ ι) :
    periodicTorusMk L (x - y) = periodicTorusMk L x - periodicTorusMk L y := by
  ext i
  rfl

/-- Canonical quotient map `EuclideanSpace ℝ ι →+ PeriodicTorus ι L` as an additive group
homomorphism. -/
def periodicTorusMkAddHom (ι : Type*) (L : ℝ) :
    EuclideanSpace ℝ ι →+ PeriodicTorus ι L where
  toFun := periodicTorusMk L
  map_zero' := periodicTorusMk_zero L
  map_add' := periodicTorusMk_add L

/-- Unfolding identity for `EuclideanGeometry.periodicTorusMkAddHom`. -/
theorem periodicTorusMkAddHom_def (ι : Type*) (L : ℝ) :
    periodicTorusMkAddHom ι L =
      { toFun := periodicTorusMk L
        map_zero' := periodicTorusMk_zero L
        map_add' := periodicTorusMk_add L } := by
  rfl

@[simp]
theorem periodicTorusMkAddHom_apply (x : EuclideanSpace ℝ ι) :
    periodicTorusMkAddHom ι L x = periodicTorusMk L x := by
  rfl

/-- Surjectivity of `EuclideanGeometry.periodicTorusMk`. -/
theorem periodicTorusMk_surjective :
    Function.Surjective (periodicTorusMk (ι := ι) L) := by
  intro p
  choose f hf using fun i ↦ QuotientAddGroup.mk_surjective (p i)
  refine ⟨WithLp.toLp 2 f, PiLp.ext fun i ↦ ?_⟩
  simpa using hf i

/-- Continuity of `EuclideanGeometry.periodicTorusMk`. -/
@[fun_prop, continuity]
theorem continuous_periodicTorusMk : Continuous (periodicTorusMk (ι := ι) L) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι ↦ AddCircle L)).comp (continuous_pi fun i ↦ ?_)
  exact (AddCircle.continuous_mk' L).comp (PiLp.continuous_apply 2 _ i)

/-- Measurability of `EuclideanGeometry.periodicTorusMk`. -/
@[fun_prop]
theorem measurable_periodicTorusMk : Measurable (periodicTorusMk (ι := ι) L) :=
  (WithLp.measurable_toLp 2 _).comp <| measurable_pi_iff.mpr fun i ↦
    QuotientAddGroup.measurable_coe.comp ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))

/-- Measurable right-inverse lift sending each torus point coordinatewise into the symmetric
half-open fundamental cube $(-L/2, L/2]^\iota$ in `EuclideanSpace ℝ ι`. -/
def periodicTorusLift [Fact (0 < L)] (p : PeriodicTorus ι L) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (AddCircle.equivIoc L (-L / 2) (p i) : ℝ)

/-- Unfolding identity for `EuclideanGeometry.periodicTorusLift`. -/
theorem periodicTorusLift_def [Fact (0 < L)] (p : PeriodicTorus ι L) :
    periodicTorusLift L p = WithLp.toLp 2 fun i ↦ (AddCircle.equivIoc L (-L / 2) (p i) : ℝ) := by
  rfl

@[simp]
theorem periodicTorusLift_apply [Fact (0 < L)] (p : PeriodicTorus ι L) (i : ι) :
    periodicTorusLift L p i = (AddCircle.equivIoc L (-L / 2) (p i) : ℝ) := by
  rfl

/-- Every coordinate of `EuclideanGeometry.periodicTorusLift` lies in $(-L/2, L/2]$. -/
theorem periodicTorusLift_mem_Ioc [Fact (0 < L)] (p : PeriodicTorus ι L) (i : ι) :
    periodicTorusLift L p i ∈ Set.Ioc (-L / 2) (L / 2) := by
  have hmem : (AddCircle.equivIoc L (-L / 2) (p i) : ℝ) ∈ Set.Ioc (-L / 2) (-L / 2 + L) :=
    (AddCircle.equivIoc L (-L / 2) (p i)).property
  rw [periodicTorusLift_apply]
  exact ⟨hmem.1, by linarith [hmem.2]⟩

@[simp]
theorem periodicTorusMk_periodicTorusLift [Fact (0 < L)] (p : PeriodicTorus ι L) :
    periodicTorusMk L (periodicTorusLift L p) = p := by
  ext i
  simp

/-- On the symmetric fundamental cube $(-L/2, L/2]^\iota$, `EuclideanGeometry.periodicTorusLift`
is a left inverse to `EuclideanGeometry.periodicTorusMk`. -/
theorem periodicTorusLift_periodicTorusMk {L : ℝ} [Fact (0 < L)] {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)) :
    periodicTorusLift L (periodicTorusMk L x) = x := by
  ext i
  have hmem : x i ∈ Set.Ioc (-L / 2) (-L / 2 + L) := by
    have h := hx i
    rwa [show -L / 2 + L = L / 2 by ring]
  simpa [periodicTorusLift_apply, periodicTorusMk_apply] using
    AddCircle.equivIoc_coe_of_mem (p := L) (a := -L / 2) hmem

/-- Measurability of `EuclideanGeometry.periodicTorusLift`. -/
@[fun_prop]
theorem measurable_periodicTorusLift [Fact (0 < L)] :
    Measurable (periodicTorusLift (ι := ι) L) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact measurable_subtypeVal.comp <|
    (AddCircle.measurableEquivIoc L (-L / 2)).measurable.comp
      ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))

end Maps

/-! ### Quotient Metric, Local Isometry, and Fundamental-Cube Injectivity -/

section Metric

variable {ι : Type*}

/-- The quotient norm on `AddCircle L` of a real number `t` is bounded above by `|t|`. -/
theorem norm_coe_addCircle_le_abs (L t : ℝ) : ‖(t : AddCircle L)‖ ≤ |t| := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · rcases le_or_gt |t| (|L| / 2) with ht | ht
    · rw [(AddCircle.norm_coe_eq_abs_iff L hL).mpr ht]
    · exact (AddCircle.norm_le_half_period L hL).trans ht.le

/-- The quotient projection `EuclideanGeometry.periodicTorusMk` is 1-Lipschitz. -/
theorem dist_periodicTorusMk_le [Fintype ι] (L : ℝ) (x y : EuclideanSpace ℝ ι) :
    dist (periodicTorusMk L x) (periodicTorusMk L y) ≤ dist x y := by
  rw [PiLp.dist_eq_of_L2, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : dist (periodicTorusMk L x i) (periodicTorusMk L y i) ≤ dist (x i) (y i) := by
    rw [periodicTorusMk_apply, periodicTorusMk_apply, dist_eq_norm,
      ← AddCircle.coe_sub, Real.dist_eq]
    exact norm_coe_addCircle_le_abs L (x i - y i)
  exact pow_le_pow_left₀ dist_nonneg hi 2

/-- Local isometry of `EuclideanGeometry.periodicTorusMk`: whenever every coordinate difference
satisfies $|x_i - y_i| \le L/2$, the torus distance equals the Euclidean distance. -/
theorem dist_periodicTorusMk_eq_of_abs_le [Fintype ι] {L : ℝ} [Fact (0 < L)]
    {x y : EuclideanSpace ℝ ι} (hxy : ∀ i, |x i - y i| ≤ L / 2) :
    dist (periodicTorusMk L x) (periodicTorusMk L y) = dist x y := by
  have hL : 0 < L := Fact.out
  rw [PiLp.dist_eq_of_L2, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hi : dist (periodicTorusMk L x i) (periodicTorusMk L y i) = dist (x i) (y i) := by
    rw [periodicTorusMk_apply, periodicTorusMk_apply, dist_eq_norm,
      ← AddCircle.coe_sub, Real.dist_eq, (AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr]
    simpa [abs_of_pos hL] using hxy i
  rw [hi]

/-- Distance-ball criterion for local isometry: `dist x y ≤ L / 2` implies equality of torus
and Euclidean distances. -/
theorem dist_periodicTorusMk_eq_of_dist_le [Fintype ι] {L : ℝ} [Fact (0 < L)]
    {x y : EuclideanSpace ℝ ι} (hxy : dist x y ≤ L / 2) :
    dist (periodicTorusMk L x) (periodicTorusMk L y) = dist x y := by
  refine dist_periodicTorusMk_eq_of_abs_le fun i ↦ ?_
  have hi : ‖(x - y) i‖ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) i
  rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hi
  exact hi.trans hxy

/-- Injectivity of `EuclideanGeometry.periodicTorusMk` on any shifted half-open fundamental box
$\prod_i (c_i, c_i + L]$. -/
theorem injOn_periodicTorusMk_Ioc {L : ℝ} (hL : 0 < L) (c : ι → ℝ) :
    Set.InjOn (periodicTorusMk (ι := ι) L) {x | ∀ i, x i ∈ Set.Ioc (c i) (c i + L)} := by
  have : Fact (0 < L) := ⟨hL⟩
  intro x hx y hy hxy
  ext i
  have hi : (x i : AddCircle L) = (y i : AddCircle L) := congrArg (fun p ↦ p i) hxy
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hx i) (hy i)).mp hi

/-- Injectivity of `EuclideanGeometry.periodicTorusMk` on the symmetric fundamental box
$(-L/2, L/2]^\iota$. -/
theorem injOn_periodicTorusMk_box {L : ℝ} (hL : 0 < L) :
    Set.InjOn (periodicTorusMk (ι := ι) L) {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} := by
  have hbox : {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} =
      {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (-L / 2 + L)} := by
    ext x
    simp [show -L / 2 + L = L / 2 by ring]
  rw [hbox]
  exact injOn_periodicTorusMk_Ioc hL (fun _ ↦ -L / 2)

/-- Injectivity of `EuclideanGeometry.periodicTorusMk` on the open symmetric box
$(-L/2, L/2)^\iota$. -/
theorem injOn_periodicTorusMk_openBox {L : ℝ} (hL : 0 < L) :
    Set.InjOn (periodicTorusMk (ι := ι) L) {x | ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2)} := by
  have hsub : {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2)} ⊆
      {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} :=
    fun _ hx i ↦ Set.Ioo_subset_Ioc_self (hx i)
  exact (injOn_periodicTorusMk_box hL).mono hsub

/-- Injectivity of `EuclideanGeometry.periodicTorusMk` on $\{x \mid \forall i, |x_i| < L / 2\}$. -/
theorem injOn_periodicTorusMk_abs_lt {L : ℝ} (hL : 0 < L) :
    Set.InjOn (periodicTorusMk (ι := ι) L) {x | ∀ i, |x i| < L / 2} := by
  have hset : {x : EuclideanSpace ℝ ι | ∀ i, |x i| < L / 2} =
      {x | ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2)} := by
    ext x
    simp [abs_lt, neg_div]
  rw [hset]
  exact injOn_periodicTorusMk_openBox hL

end Metric

/-! ### Uniform Probability Measure and Torus Volume Measure -/

section Measures

variable (ι : Type*) [Fintype ι] (L : ℝ) [Fact (0 < L)]

/-- Normalized Haar probability measure on `PeriodicTorus ι L`, defined as the pushforward of
the product of `AddCircle.haarAddCircle` along `WithLp.toLp 2`. -/
def periodicTorusUniform : Measure (PeriodicTorus ι L) :=
  (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
    (WithLp.equiv 2 (ι → AddCircle L)).symm

/-- Canonical Euclidean volume measure on `PeriodicTorus ι L` (total mass $L^{|\iota|}$),
defined as the pushforward of the product of `volume` on `AddCircle L`. -/
def periodicTorusVolume : Measure (PeriodicTorus ι L) :=
  (Measure.pi fun _ : ι ↦ (volume : Measure (AddCircle L))).map
    (WithLp.equiv 2 (ι → AddCircle L)).symm

/-- Unfolding identity for `EuclideanGeometry.periodicTorusUniform`. -/
theorem periodicTorusUniform_def :
    periodicTorusUniform ι L =
      (Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))).map
        (WithLp.equiv 2 (ι → AddCircle L)).symm := by
  rfl

/-- Unfolding identity for `EuclideanGeometry.periodicTorusVolume`. -/
theorem periodicTorusVolume_def :
    periodicTorusVolume ι L =
      (Measure.pi fun _ : ι ↦ (volume : Measure (AddCircle L))).map
        (WithLp.equiv 2 (ι → AddCircle L)).symm := by
  rfl

/-- Evaluation of `EuclideanGeometry.periodicTorusUniform` on any set `s`. -/
theorem periodicTorusUniform_apply (s : Set (PeriodicTorus ι L)) :
    periodicTorusUniform ι L s =
      Measure.pi (fun _ : ι ↦ (AddCircle.haarAddCircle : Measure (AddCircle L)))
        (WithLp.toLp 2 ⁻¹' s) := by
  rw [periodicTorusUniform_def]
  exact (MeasurableEquiv.toLp 2 (ι → AddCircle L)).map_apply s

/-- Evaluation of `EuclideanGeometry.periodicTorusVolume` on any set `s`. -/
theorem periodicTorusVolume_apply (s : Set (PeriodicTorus ι L)) :
    periodicTorusVolume ι L s =
      Measure.pi (fun _ : ι ↦ (volume : Measure (AddCircle L))) (WithLp.toLp 2 ⁻¹' s) := by
  rw [periodicTorusVolume_def]
  exact (MeasurableEquiv.toLp 2 (ι → AddCircle L)).map_apply s

@[simp]
theorem periodicTorusUniform_preimage_ofLp_pi (s : ι → Set (AddCircle L)) :
    periodicTorusUniform ι L (WithLp.ofLp ⁻¹' Set.pi Set.univ s) =
      ∏ i, AddCircle.haarAddCircle (s i) := by
  rw [periodicTorusUniform_apply]
  have hpre : WithLp.toLp 2 ⁻¹' (WithLp.ofLp ⁻¹' Set.pi Set.univ s) = Set.pi Set.univ s := rfl
  rw [hpre, Measure.pi_pi]

@[simp]
theorem periodicTorusVolume_preimage_ofLp_pi (s : ι → Set (AddCircle L)) :
    periodicTorusVolume ι L (WithLp.ofLp ⁻¹' Set.pi Set.univ s) = ∏ i, volume (s i) := by
  rw [periodicTorusVolume_apply]
  have hpre : WithLp.toLp 2 ⁻¹' (WithLp.ofLp ⁻¹' Set.pi Set.univ s) = Set.pi Set.univ s := rfl
  rw [hpre, Measure.pi_pi]

/-- `EuclideanGeometry.periodicTorusUniform` is a probability measure. -/
instance isProbabilityMeasure_periodicTorusUniform :
    IsProbabilityMeasure (periodicTorusUniform ι L) := by
  rw [periodicTorusUniform_def]
  infer_instance

/-- `EuclideanGeometry.periodicTorusVolume` is a finite measure. -/
instance isFiniteMeasure_periodicTorusVolume :
    IsFiniteMeasure (periodicTorusVolume ι L) := by
  rw [periodicTorusVolume_def]
  exact Measure.isFiniteMeasure_map _ _

private lemma pi_const_smul {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : (i : ι) → Measure (α i)) [∀ i, SigmaFinite (μ i)] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun i ↦ c • μ i) = c ^ Fintype.card ι • Measure.pi μ := by
  have hsf : ∀ i, SigmaFinite (c • μ i) := fun i ↦
    ⟨⟨{ set := (μ i).toFiniteSpanningSetsIn.set
        set_mem := fun _ ↦ Set.mem_univ _
        finite := fun n ↦ ENNReal.mul_lt_top hc.lt_top
          ((μ i).toFiniteSpanningSetsIn.finite n)
        spanning := (μ i).toFiniteSpanningSetsIn.spanning }⟩⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]

/-- The volume measure on `PeriodicTorus ι L` equals $L^{|\iota|}$ times the normalized Haar
probability measure `EuclideanGeometry.periodicTorusUniform`. -/
theorem periodicTorusVolume_eq_smul_periodicTorusUniform :
    periodicTorusVolume ι L =
      ENNReal.ofReal (L ^ Fintype.card ι) • periodicTorusUniform ι L := by
  have hL : 0 < L := Fact.out
  rw [periodicTorusVolume_def, periodicTorusUniform_def]
  have hpi :
      Measure.pi (fun _ : ι ↦ (volume : Measure (AddCircle L))) =
        ENNReal.ofReal (L ^ Fintype.card ι) •
          Measure.pi (fun _ : ι ↦ (AddCircle.haarAddCircle : Measure (AddCircle L))) := by
    have hvol : (fun _ : ι ↦ (volume : Measure (AddCircle L))) =
        fun _ : ι ↦ ENNReal.ofReal L • (AddCircle.haarAddCircle : Measure (AddCircle L)) :=
      funext fun _ ↦ AddCircle.volume_eq_smul_haarAddCircle
    rw [hvol, pi_const_smul _ _ (ENNReal.ofReal L) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_pow hL.le]
  rw [hpi]
  exact Measure.map_smul _ (MeasurableEquiv.toLp 2 (ι → AddCircle L)).measurable.aemeasurable

@[simp]
theorem periodicTorusVolume_univ :
    periodicTorusVolume ι L Set.univ = ENNReal.ofReal (L ^ Fintype.card ι) := by
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform, smul_apply, measure_univ,
    smul_eq_mul, mul_one]

/-- Real-valued total volume of `PeriodicTorus ι L` is $L^{|\iota|}$. -/
theorem periodicTorusVolume_real_univ :
    (periodicTorusVolume ι L).real Set.univ = L ^ Fintype.card ι := by
  have hL : 0 < L := Fact.out
  rw [Measure.real_def, periodicTorusVolume_univ, ENNReal.toReal_ofReal (pow_nonneg hL.le _)]

/-- Bochner integration against `EuclideanGeometry.periodicTorusVolume` equals $L^{|\iota|}$ times
integration against `EuclideanGeometry.periodicTorusUniform`. -/
theorem integral_periodicTorusVolume_eq_smul_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus ι L → E) :
    ∫ x, f x ∂(periodicTorusVolume ι L) =
      (L ^ Fintype.card ι) • ∫ x, f x ∂(periodicTorusUniform ι L) := by
  have hL : 0 < L := Fact.out
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hL.le _)]

/-- Lebesgue integration against `EuclideanGeometry.periodicTorusVolume` equals $L^{|\iota|}$ times
Lebesgue integration against `EuclideanGeometry.periodicTorusUniform`. -/
theorem lintegral_periodicTorusVolume_eq_smul_uniform (f : PeriodicTorus ι L → ℝ≥0∞) :
    ∫⁻ x, f x ∂(periodicTorusVolume ι L) =
      ENNReal.ofReal (L ^ Fintype.card ι) * ∫⁻ x, f x ∂(periodicTorusUniform ι L) := by
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform, lintegral_smul_measure, smul_eq_mul]

end Measures

/-! ### Translation and Negation Invariance -/

section Invariance

variable {ι : Type*} [Fintype ι] (L : ℝ) [Fact (0 < L)]

omit [Fact (0 < L)] in
private lemma measurePreserving_pi_toLp_of_invariant
    (μ : Measure (AddCircle L)) [SigmaFinite μ] [IsAddLeftInvariant μ] [IsNegInvariant μ] :
    let e := MeasurableEquiv.toLp 2 (ι → AddCircle L)
    let ν := (Measure.pi fun _ : ι ↦ μ).map e
    (∀ a : PeriodicTorus ι L, MeasurePreserving (a + ·) ν ν) ∧
      (∀ a : PeriodicTorus ι L, MeasurePreserving (· + a) ν ν) ∧
      MeasurePreserving (- ·) ν ν := by
  intro e ν
  have he : MeasurePreserving e (Measure.pi fun _ : ι ↦ μ) ν :=
    e.measurable.measurePreserving _
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, ?_⟩
  · have hpi := MeasureTheory.measurePreserving_add_left (Measure.pi fun _ : ι ↦ μ) (WithLp.ofLp a)
    convert he.comp (hpi.comp he.symm) using 1
    ext p
    simp [e, WithLp.toLp_add]
  · have hpi := MeasureTheory.measurePreserving_add_right (Measure.pi fun _ : ι ↦ μ) (WithLp.ofLp a)
    convert he.comp (hpi.comp he.symm) using 1
    ext p
    simp [e, WithLp.toLp_add]
  · have hpi := Measure.measurePreserving_neg (Measure.pi fun _ : ι ↦ μ)
    convert he.comp (hpi.comp he.symm) using 1
    ext p
    simp [e, WithLp.toLp_neg]

/-- Left translation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusUniform`. -/
theorem measurePreserving_add_left_periodicTorusUniform (a : PeriodicTorus ι L) :
    MeasurePreserving (a + ·) (periodicTorusUniform ι L) (periodicTorusUniform ι L) := by
  rw [periodicTorusUniform_def]
  exact (measurePreserving_pi_toLp_of_invariant L _).1 a

/-- Right translation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusUniform`. -/
theorem measurePreserving_add_right_periodicTorusUniform (a : PeriodicTorus ι L) :
    MeasurePreserving (· + a) (periodicTorusUniform ι L) (periodicTorusUniform ι L) := by
  rw [periodicTorusUniform_def]
  exact (measurePreserving_pi_toLp_of_invariant L _).2.1 a

/-- Negation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusUniform`. -/
theorem measurePreserving_neg_periodicTorusUniform :
    MeasurePreserving (- ·) (periodicTorusUniform ι L) (periodicTorusUniform ι L) := by
  rw [periodicTorusUniform_def]
  exact (measurePreserving_pi_toLp_of_invariant L _).2.2

/-- Left translation invariance of `EuclideanGeometry.periodicTorusUniform`. -/
instance isAddLeftInvariant_periodicTorusUniform :
    (periodicTorusUniform ι L).IsAddLeftInvariant :=
  ⟨fun a ↦ (measurePreserving_add_left_periodicTorusUniform L a).map_eq⟩

/-- Negation invariance of `EuclideanGeometry.periodicTorusUniform`. -/
instance isNegInvariant_periodicTorusUniform :
    (periodicTorusUniform ι L).IsNegInvariant :=
  ⟨(measurePreserving_neg_periodicTorusUniform L).map_eq⟩

/-- Left translation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusVolume`. -/
theorem measurePreserving_add_left_periodicTorusVolume (a : PeriodicTorus ι L) :
    MeasurePreserving (a + ·) (periodicTorusVolume ι L) (periodicTorusVolume ι L) := by
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform]
  exact (measurePreserving_add_left_periodicTorusUniform L a).smul_measure _

/-- Right translation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusVolume`. -/
theorem measurePreserving_add_right_periodicTorusVolume (a : PeriodicTorus ι L) :
    MeasurePreserving (· + a) (periodicTorusVolume ι L) (periodicTorusVolume ι L) := by
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform]
  exact (measurePreserving_add_right_periodicTorusUniform L a).smul_measure _

/-- Negation on `PeriodicTorus ι L` preserves `EuclideanGeometry.periodicTorusVolume`. -/
theorem measurePreserving_neg_periodicTorusVolume :
    MeasurePreserving (- ·) (periodicTorusVolume ι L) (periodicTorusVolume ι L) := by
  rw [periodicTorusVolume_eq_smul_periodicTorusUniform]
  exact (measurePreserving_neg_periodicTorusUniform L).smul_measure _

/-- Left translation invariance of `EuclideanGeometry.periodicTorusVolume`. -/
instance isAddLeftInvariant_periodicTorusVolume :
    (periodicTorusVolume ι L).IsAddLeftInvariant :=
  ⟨fun a ↦ (measurePreserving_add_left_periodicTorusVolume L a).map_eq⟩

/-- Negation invariance of `EuclideanGeometry.periodicTorusVolume`. -/
instance isNegInvariant_periodicTorusVolume :
    (periodicTorusVolume ι L).IsNegInvariant :=
  ⟨(measurePreserving_neg_periodicTorusVolume L).map_eq⟩

/-- `EuclideanGeometry.periodicTorusUniform` is invariant under translating arbitrary sets. -/
theorem periodicTorusUniform_vadd_eq (a : PeriodicTorus ι L) (s : Set (PeriodicTorus ι L)) :
    periodicTorusUniform ι L (a +ᵥ s) = periodicTorusUniform ι L s :=
  measure_vadd (periodicTorusUniform ι L) a s

/-- `EuclideanGeometry.periodicTorusUniform` is invariant under negating arbitrary sets. -/
theorem periodicTorusUniform_neg_eq (s : Set (PeriodicTorus ι L)) :
    periodicTorusUniform ι L (-s) = periodicTorusUniform ι L s :=
  Measure.measure_neg (periodicTorusUniform ι L) s

/-- `EuclideanGeometry.periodicTorusVolume` is invariant under translating arbitrary sets. -/
theorem periodicTorusVolume_vadd_eq (a : PeriodicTorus ι L) (s : Set (PeriodicTorus ι L)) :
    periodicTorusVolume ι L (a +ᵥ s) = periodicTorusVolume ι L s :=
  measure_vadd (periodicTorusVolume ι L) a s

/-- `EuclideanGeometry.periodicTorusVolume` is invariant under negating arbitrary sets. -/
theorem periodicTorusVolume_neg_eq (s : Set (PeriodicTorus ι L)) :
    periodicTorusVolume ι L (-s) = periodicTorusVolume ι L s :=
  Measure.measure_neg (periodicTorusVolume ι L) s

end Invariance

/-! ### Local Volume Preservation from `EuclideanSpace ℝ ι` -/

section LocalVolumeHelpers

variable {ι : Type*} (L : ℝ)

private lemma measurableSet_fundamentalBox [Countable ι] :
    MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} := by
  have hpi : {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} =
      WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ : ι ↦ Set.Ioc (-L / 2) (L / 2) := by
    ext x
    simp
  rw [hpi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage (WithLp.measurable_ofLp 2 _)

private noncomputable def latticeShift (k : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (k i : ℝ) * L

private lemma periodicTorusMk_latticeShift (k : ι → ℤ) :
    periodicTorusMk L (latticeShift L k) = 0 := by
  ext i
  rw [periodicTorusMk_apply, PiLp.zero_apply, latticeShift, PiLp.toLp_apply,
    AddCircle.coe_eq_zero_iff]
  exact ⟨k i, by simp [zsmul_eq_mul]⟩

private lemma mem_vadd_fundamentalBox_iff (x : EuclideanSpace ℝ ι) (k : ι → ℤ) :
    x ∈ latticeShift L k +ᵥ {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ioc (-L / 2) (L / 2)} ↔
      ∀ i, x i - (k i : ℝ) * L ∈ Set.Ioc (-L / 2) (L / 2) := by
  simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    simpa [latticeShift, PiLp.toLp_apply] using hy i
  · intro hx
    refine ⟨x - latticeShift L k, fun i ↦ ?_, by simp⟩
    simpa [latticeShift, PiLp.toLp_apply] using hx i

private lemma iUnion_vadd_fundamentalBox [Fact (0 < L)] :
    (⋃ k : ι → ℤ,
      latticeShift L k +ᵥ {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ioc (-L / 2) (L / 2)}) =
      Set.univ := by
  have hL : 0 < L := Fact.out
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  choose k hk using fun i ↦ existsUnique_add_zsmul_mem_Ioc hL (x i) (-L / 2)
  refine ⟨fun i ↦ -(k i), (mem_vadd_fundamentalBox_iff L x _).mpr fun i ↦ ?_⟩
  have hmem := (hk i).1
  rw [show -L / 2 + L = L / 2 by ring] at hmem
  rw [Int.cast_neg, neg_mul, sub_neg_eq_add]
  simpa [zsmul_eq_mul] using hmem

private lemma pairwiseDisjoint_vadd_fundamentalBox [Fact (0 < L)] :
    Pairwise (Function.onFun Disjoint fun k : ι → ℤ ↦
      latticeShift L k +ᵥ {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Ioc (-L / 2) (L / 2)}) := by
  have hL : 0 < L := Fact.out
  intro k₁ k₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_vadd_fundamentalBox_iff] at hx₁ hx₂
  apply hne
  ext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt1 : (k₁ i : ℝ) - k₂ i < 1 :=
    (mul_lt_iff_lt_one_left hL).mp (by rw [mul_comm]; linarith [h1.1, h2.2])
  have hlt2 : (k₂ i : ℝ) - k₁ i < 1 :=
    (mul_lt_iff_lt_one_left hL).mp (by rw [mul_comm]; linarith [h2.1, h1.2])
  have hle1 : k₁ i - k₂ i < 1 := by exact_mod_cast hlt1
  have hle2 : k₂ i - k₁ i < 1 := by exact_mod_cast hlt2
  omega

end LocalVolumeHelpers

section LocalVolume

variable {ι : Type*} [Fintype ι] (L : ℝ) [Fact (0 < L)]

/-- The quotient projection `EuclideanGeometry.periodicTorusMk` restricts to a measure-preserving
map from Euclidean volume restricted to $(-L/2, L/2]^\iota$ onto
`EuclideanGeometry.periodicTorusVolume`. -/
theorem measurePreserving_periodicTorusMk_box :
    MeasurePreserving (periodicTorusMk (ι := ι) L)
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict
        {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)})
      (periodicTorusVolume ι L) := by
  let Q : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}
  let B : Set (ι → ℝ) := Set.pi Set.univ fun _ : ι ↦ Set.Ioc (-L / 2) (L / 2)
  have hQ : Q = WithLp.ofLp ⁻¹' B := by
    ext x
    simp [Q, B]
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ)
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict Q)
      ((Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict B) := by
    rw [hQ]
    exact (PiLp.volume_preserving_ofLp ι).restrict_preimage hB
  have hrest : (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict B =
      Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (-L / 2) (L / 2)) :=
    Measure.restrict_pi_pi _ _
  have hmk_i : MeasurePreserving ((↑) : ℝ → AddCircle L)
      ((volume : Measure ℝ).restrict (Set.Ioc (-L / 2) (L / 2)))
      (volume : Measure (AddCircle L)) := by
    have hm := AddCircle.measurePreserving_mk L (-L / 2)
    rwa [show -L / 2 + L = L / 2 by ring] at hm
  have h2 : MeasurePreserving (fun (x : ι → ℝ) i ↦ (x i : AddCircle L))
      ((Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).restrict B)
      (Measure.pi fun _ : ι ↦ (volume : Measure (AddCircle L))) := by
    rw [hrest]
    exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ hmk_i
  have h3 : MeasurePreserving (WithLp.toLp 2 : (ι → AddCircle L) → PeriodicTorus ι L)
      (Measure.pi fun _ : ι ↦ (volume : Measure (AddCircle L)))
      (periodicTorusVolume ι L) := by
    rw [periodicTorusVolume_def]
    exact (MeasurableEquiv.toLp 2 (ι → AddCircle L)).measurable.measurePreserving _
  exact h3.comp (h2.comp h1)

/-- The symmetric fundamental-domain lift `EuclideanGeometry.periodicTorusLift` is
measure-preserving from `EuclideanGeometry.periodicTorusVolume` to Euclidean volume restricted to
$(-L/2, L/2]^\iota$. -/
theorem measurePreserving_periodicTorusLift :
    MeasurePreserving (periodicTorusLift (ι := ι) L)
      (periodicTorusVolume ι L)
      ((volume : Measure (EuclideanSpace ℝ ι)).restrict
        {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}) := by
  refine ⟨measurable_periodicTorusLift L, ?_⟩
  rw [← (measurePreserving_periodicTorusMk_box L).map_eq,
    Measure.map_map (measurable_periodicTorusLift L) (measurable_periodicTorusMk L)]
  have hae : (periodicTorusLift (ι := ι) L ∘ periodicTorusMk (ι := ι) L) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ ι)).restrict
        {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}] id := by
    filter_upwards [ae_restrict_mem (measurableSet_fundamentalBox L)] with x hx
    exact periodicTorusLift_periodicTorusMk hx
  rw [Measure.map_congr hae, Measure.map_id]

omit [Fintype ι] in
private lemma periodicTorusLiftEmbedding [Countable ι] :
    MeasurableEmbedding (periodicTorusLift (ι := ι) L) := by
  let Q : Set (EuclideanSpace ℝ ι) := {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}
  have hm : Measurable (fun p : PeriodicTorus ι L ↦
      (⟨periodicTorusLift L p, fun i ↦ periodicTorusLift_mem_Ioc L p i⟩ : ↥Q)) :=
    (measurable_periodicTorusLift L).subtype_mk
  let e : PeriodicTorus ι L ≃ᵐ ↥Q :=
    { toFun := fun p ↦ ⟨periodicTorusLift L p, fun i ↦ periodicTorusLift_mem_Ioc L p i⟩
      invFun := fun x ↦ periodicTorusMk L x.val
      left_inv := fun p ↦ periodicTorusMk_periodicTorusLift L p
      right_inv := fun x ↦ Subtype.ext (periodicTorusLift_periodicTorusMk x.property)
      measurable_toFun := hm
      measurable_invFun := (measurable_periodicTorusMk L).comp measurable_subtypeVal }
  have hcomp : periodicTorusLift (ι := ι) L = Subtype.val ∘ e := rfl
  rw [hcomp]
  exact (MeasurableEmbedding.subtypeVal (measurableSet_fundamentalBox L)).comp
    e.measurableEmbedding

/-- For any subset `s` of the symmetric fundamental cube $(-L/2, L/2]^\iota$ (without requiring
measurability of `s`), the torus volume of `periodicTorusMk L '' s` equals `volume s`. -/
theorem periodicTorusVolume_image_periodicTorusMk_eq {s : Set (EuclideanSpace ℝ ι)}
    (hs : s ⊆ {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}) :
    periodicTorusVolume ι L (periodicTorusMk L '' s) = volume s := by
  have himg : periodicTorusMk L '' s = (periodicTorusLift L) ⁻¹' s := by
    ext p
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [periodicTorusLift_periodicTorusMk (hs hx)] using hx
    · intro hp
      exact ⟨periodicTorusLift L p, hp, periodicTorusMk_periodicTorusLift L p⟩
  rw [himg, ← (periodicTorusLiftEmbedding L).map_apply (periodicTorusVolume ι L) s,
    (measurePreserving_periodicTorusLift L).map_eq,
    Measure.restrict_apply' (measurableSet_fundamentalBox L),
    Set.inter_eq_self_of_subset_left hs]

/-- Shifted-cube volume preservation: for any `c : EuclideanSpace ℝ ι` and any
`s ⊆ (-L/2, L/2]^\iota`, the torus volume of `periodicTorusMk L '' (c +ᵥ s)` equals `volume s`. -/
theorem periodicTorusVolume_image_periodicTorusMk_box_translate (c : EuclideanSpace ℝ ι)
    {s : Set (EuclideanSpace ℝ ι)} (hs : s ⊆ {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)}) :
    periodicTorusVolume ι L (periodicTorusMk L '' (c +ᵥ s)) = volume s := by
  have himg : periodicTorusMk L '' (c +ᵥ s) =
      periodicTorusMk L c +ᵥ (periodicTorusMk L '' s) := by
    ext p
    simp only [Set.mem_image, Set.mem_vadd_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨periodicTorusMk L x, ⟨x, hx, rfl⟩, (periodicTorusMk_add L c x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c + x, ⟨x, hx, rfl⟩, periodicTorusMk_add L c x⟩
  rw [himg, periodicTorusVolume_vadd_eq, periodicTorusVolume_image_periodicTorusMk_eq L hs]

/-- For any subset `s` of a general shifted fundamental box $\prod_i (a_i, a_i + L]$, the torus
volume of `periodicTorusMk L '' s` equals `volume s`. -/
theorem periodicTorusVolume_image_periodicTorusMk_Ioc (a : ι → ℝ) {s : Set (EuclideanSpace ℝ ι)}
    (hs : s ⊆ {x | ∀ i, x i ∈ Set.Ioc (a i) (a i + L)}) :
    periodicTorusVolume ι L (periodicTorusMk L '' s) = volume s := by
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ a i + L / 2
  let t : Set (EuclideanSpace ℝ ι) := (-c) +ᵥ s
  have ht : t ⊆ {x | ∀ i, x i ∈ Set.Ioc (-L / 2) (L / 2)} := by
    intro y hy i
    obtain ⟨x, hx, rfl⟩ := hy
    have hxi := hs hx i
    simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, c]
    constructor <;> linarith [hxi.1, hxi.2]
  have hst : c +ᵥ t = s := by simp [t]
  calc
    periodicTorusVolume ι L (periodicTorusMk L '' s)
        = periodicTorusVolume ι L (periodicTorusMk L '' (c +ᵥ t)) := by rw [hst]
    _ = volume t := periodicTorusVolume_image_periodicTorusMk_box_translate L c ht
    _ = volume s := by
        conv_rhs => rw [← hst]
        exact (measure_vadd (volume : Measure (EuclideanSpace ℝ ι)) c t).symm

/-- Global projection volume contraction: for every measurable set `s` in `EuclideanSpace ℝ ι`,
the torus volume of `periodicTorusMk L '' s` is at most `volume s`. -/
theorem periodicTorusVolume_image_periodicTorusMk_le {s : Set (EuclideanSpace ℝ ι)}
    (hs : MeasurableSet s) :
    periodicTorusVolume ι L (periodicTorusMk L '' s) ≤ volume s := by
  let Q : Set (EuclideanSpace ℝ ι) := {y | ∀ i, y i ∈ Set.Ioc (-L / 2) (L / 2)}
  let piece : (ι → ℤ) → Set (EuclideanSpace ℝ ι) := fun k ↦ s ∩ (latticeShift L k +ᵥ Q)
  have hs_eq : s = ⋃ k : ι → ℤ, piece k := by
    rw [← Set.inter_iUnion, iUnion_vadd_fundamentalBox, Set.inter_univ]
  have himg_eq : periodicTorusMk L '' s = ⋃ k : ι → ℤ, periodicTorusMk L '' piece k := by
    conv_lhs => rw [hs_eq]
    exact Set.image_iUnion
  have hpiece_meas : ∀ k : ι → ℤ, MeasurableSet (piece k) := fun k ↦
    hs.inter ((measurableSet_fundamentalBox L).const_vadd _)
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece) :=
    (pairwiseDisjoint_vadd_fundamentalBox L).mono fun _ _ h ↦ h.mono inf_le_right inf_le_right
  have hpiece_vol : ∀ k : ι → ℤ,
      periodicTorusVolume ι L (periodicTorusMk L '' piece k) = volume (piece k) := by
    intro k
    let tk : Set (EuclideanSpace ℝ ι) := (-latticeShift L k) +ᵥ piece k
    have htk_sub : tk ⊆ Q := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxQ : x ∈ latticeShift L k +ᵥ Q := hx.2
      obtain ⟨z, hz, hzx⟩ := hxQ
      simpa [tk, ← hzx] using hz
    have htk_img : periodicTorusMk L '' piece k = periodicTorusMk L '' tk := by
      ext p
      simp only [Set.mem_image, tk, Set.mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨-latticeShift L k + x, ⟨x, hx, rfl⟩, ?_⟩
        simp [periodicTorusMk_latticeShift]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        simp [periodicTorusMk_latticeShift]
    rw [htk_img, periodicTorusVolume_image_periodicTorusMk_eq L htk_sub]
    exact measure_vadd (volume : Measure (EuclideanSpace ℝ ι)) (-latticeShift L k) (piece k)
  calc
    periodicTorusVolume ι L (periodicTorusMk L '' s)
        = periodicTorusVolume ι L (⋃ k : ι → ℤ, periodicTorusMk L '' piece k) := by rw [himg_eq]
    _ ≤ ∑' k : ι → ℤ, periodicTorusVolume ι L (periodicTorusMk L '' piece k) :=
        measure_iUnion_le _
    _ = ∑' k : ι → ℤ, volume (piece k) := tsum_congr hpiece_vol
    _ = volume (⋃ k : ι → ℤ, piece k) := (measure_iUnion hpiece_disj hpiece_meas).symm
    _ = volume s := by rw [← hs_eq]

end LocalVolume

/-! ### Compactness and Concrete 3-Dimensional Witnesses -/

section CompactnessAndWitnesses

/-- When `0 < L`, `PeriodicTorus ι L` is a compact topological space for any index type `ι`. -/
theorem compactSpace_periodicTorus (ι : Type*) (L : ℝ) [Fact (0 < L)] :
    CompactSpace (PeriodicTorus ι L) :=
  (PiLp.homeomorph 2 (fun _ : ι ↦ AddCircle L)).symm.compactSpace

/-- Concrete $3$-dimensional witness: the periodic torus $\mathbb{T}_2^3$ of period $L = 2$ has
real total volume $8$. -/
theorem periodicTorusVolume_real_univ_fin3_two :
    let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    (periodicTorusVolume (Fin 3) 2).real Set.univ = 8 := by
  let _ : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  dsimp only
  rw [periodicTorusVolume_real_univ]
  norm_num

/-- Concrete $3$-dimensional metric and periodicity witness on $\mathbb{T}_2^3$ ($L = 2$):
local distances agree with Euclidean distance when coordinatewise differences are at most $1$,
whereas wrap-around occurs at $(7/4, 0, 0)$ (torus distance $1/4 < 7/4$) and periodicity holds
at $(2, 0, 0)$. -/
theorem periodicTorus_fin3_two_witness :
    let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[(0 : ℝ), 0, 0]
    let x₁ : EuclideanSpace ℝ (Fin 3) := !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2]
    let x₂ : EuclideanSpace ℝ (Fin 3) := !₂[(7 / 4 : ℝ), 0, 0]
    let x₃ : EuclideanSpace ℝ (Fin 3) := !₂[(2 : ℝ), 0, 0]
    dist (periodicTorusMk 2 x₀) (periodicTorusMk 2 x₁) = dist x₀ x₁ ∧
      dist (periodicTorusMk 2 x₀) (periodicTorusMk 2 x₂) = 1 / 4 ∧
      dist x₀ x₂ = 7 / 4 ∧
      periodicTorusMk 2 x₃ = periodicTorusMk 2 x₀ := by
  have : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  intro x₀ x₁ x₂ x₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine dist_periodicTorusMk_eq_of_abs_le fun i ↦ ?_
    fin_cases i <;> norm_num [x₀, x₁]
  · rw [PiLp.dist_eq_of_L2, Fin.sum_univ_three]
    have h0 : dist (periodicTorusMk 2 x₀ 0) (periodicTorusMk 2 x₂ 0) = 1 / 4 := by
      simp only [periodicTorusMk_apply, dist_eq_norm, ← AddCircle.coe_sub]
      have hx : x₀ 0 - x₂ 0 = (-7 / 4 : ℝ) := by norm_num [x₀, x₂]
      have hwrap :
          ((-7 / 4 : ℝ) : AddCircle (2 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (2 : ℝ)) := by
        rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
        exact ⟨-1, by norm_num⟩
      rw [hx, hwrap, (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num)).mpr (by norm_num)]
      norm_num
    have h1 : dist (periodicTorusMk 2 x₀ 1) (periodicTorusMk 2 x₂ 1) = 0 := by
      simp [x₀, x₂]
    have h2 : dist (periodicTorusMk 2 x₀ 2) (periodicTorusMk 2 x₂ 2) = 0 := by
      simp [x₀, x₂]
    rw [h0, h1, h2]
    have hsq : (1 / 4 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    have h0 : dist (x₀ 0) (x₂ 0) = 7 / 4 := by norm_num [x₀, x₂, Real.dist_eq]
    have h1 : dist (x₀ 1) (x₂ 1) = 0 := by simp [x₀, x₂]
    have h2 : dist (x₀ 2) (x₂ 2) = 0 := by simp [x₀, x₂]
    rw [h0, h1, h2]
    have hsq : (7 / 4 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (7 / 4 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  · ext i
    fin_cases i <;> dsimp
    · simp only [periodicTorusMk_apply, x₃, x₀]
      norm_num
    · simp [x₃, x₀]
    · simp [x₃, x₀]

end CompactnessAndWitnesses

end EuclideanGeometry
