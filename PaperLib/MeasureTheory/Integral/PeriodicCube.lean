module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Periodic Calculus, Integration by Parts, and $L^p$ Density on the Unit Cube

Develops $\mathbb{Z}^d$-periodic calculus and integration on $Q = [0, 1]^d \subset \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`): shift invariance of integrals and $L^p(Q)$ norms, periodic IBP and
divergence theorem, spacetime cylinder Fubini and FTC, smooth $\mathbb{Z}^d$-periodization,
$L^r(Q)$ density of $C^\infty$ $\mathbb{Z}^d$-periodic functions ($1 \le r < \infty$), and
weak/weak-strong convergence transfer.

## Main declarations

- `unitCubeIcc`, `unitCubeIco`, `zLatticeVec`, `zLattice`,
  `isAddFundamentalDomain_vadd_unitCubeIco`.
- `IsZPeriodic`, `IsZPeriodic.fderiv`, `IsZPeriodic.convolution_right`,
  `IsZPeriodic.setIntegral_vadd_unitCube`, `IsZPeriodic.setIntegral_unitCube_add_right`,
  `IsZPeriodic.eLpNorm_unitCube_add_right`, `IsZPeriodic.setIntegral_centeredUnitCube`.
- `integral_unitCube_fderiv_single_eq_zero`, `integral_unitCube_fderiv_bilinear_eq_neg`,
  `integral_unitCube_fderiv_mul_eq_neg`, `integral_unitCube_fderiv_inner_eq_neg`,
  `integral_unitCube_div_eq_zero`, `integral_unitCube_div_mul_eq_neg_sum`, `periodicCylinder`,
  `intervalIntegral_integral_unitCube_deriv_eq_sub`.
- `periodize`, `isZPeriodic_periodize`, `contDiff_periodize`,
  `integral_unitCube_periodize_smul_eq_integral`, `unitPeriodicExtend`,
  `exists_contDiff_isZPeriodic_eLpNorm_sub_lt`, `exists_contDiff_isZPeriodic_eLpNorm_toReal_sub_lt`,
  `tendsto_integral_unitCube_inner_of_contDiff_isZPeriodic`,
  `tendsto_integral_unitCube_inner_weak_strong`, `exists_contDiff_isZPeriodic_nonconst`,
  `exists_contDiff_not_isZPeriodic_integral_fderiv_ne_zero`.
-/

@[expose] public section

open Filter Metric Set
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Unit Cube, Half-Open Cube, and the $\mathbb{Z}^d$ Lattice -/

section UnitCubeAndLattice

/-- The closed unit cube $Q = [0, 1]^d \subset \mathbb{R}^d$. -/
def unitCubeIcc (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCubeIcc_def (d : ℕ) :
    unitCubeIcc d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_unitCubeIcc_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeIcc d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- The half-open unit cube $Q_\circ = [0, 1)^d \subset \mathbb{R}^d$. -/
def unitCubeIco (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

lemma unitCubeIco_def (d : ℕ) :
    unitCubeIco d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_unitCubeIco_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeIco d ↔ ∀ i, x i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

lemma unitCubeIco_subset_unitCubeIcc (d : ℕ) : unitCubeIco d ⊆ unitCubeIcc d :=
  fun _ hx i ↦ Ico_subset_Icc_self (hx i)

lemma zero_mem_unitCubeIcc (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCubeIcc d :=
  fun _ ↦ left_mem_Icc.mpr zero_le_one

lemma nonempty_unitCubeIcc (d : ℕ) : (unitCubeIcc d).Nonempty := ⟨0, zero_mem_unitCubeIcc d⟩

private lemma euclideanBox_eq_preimage (d : ℕ) (I : Set ℝ) :
    {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl

private lemma isCompact_euclideanBox (d : ℕ) (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} := by
  rw [euclideanBox_eq_preimage]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma volume_euclideanBox {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I) :
    volume ({x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I}) = volume I ^ d := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹' (Set.univ.pi fun _ : Fin d ↦ I) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ hI).nullMeasurableSet, volume_pi_pi]; simp

/-- The unit cube $Q = [0, 1]^d$ is compact. -/
theorem isCompact_unitCubeIcc (d : ℕ) : IsCompact (unitCubeIcc d) := isCompact_euclideanBox d 0 1

theorem isClosed_unitCubeIcc (d : ℕ) : IsClosed (unitCubeIcc d) :=
  (isCompact_unitCubeIcc d).isClosed

theorem measurableSet_unitCubeIcc (d : ℕ) : MeasurableSet (unitCubeIcc d) :=
  (isClosed_unitCubeIcc d).measurableSet

theorem measurableSet_unitCubeIco (d : ℕ) : MeasurableSet (unitCubeIco d) := by
  rw [unitCubeIco_def, euclideanBox_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

/-- The closed unit cube $Q = [0, 1]^d$ has Lebesgue measure $1$. -/
@[simp] theorem volume_unitCubeIcc (d : ℕ) : volume (unitCubeIcc d) = 1 := by
  rw [unitCubeIcc_def, volume_euclideanBox measurableSet_Icc]; simp

/-- The half-open unit cube $Q_\circ = [0, 1)^d$ has Lebesgue measure $1$. -/
@[simp] theorem volume_unitCubeIco (d : ℕ) : volume (unitCubeIco d) = 1 := by
  rw [unitCubeIco_def, volume_euclideanBox measurableSet_Ico]; simp

/-- The half-open and closed unit cubes coincide almost everywhere. -/
theorem unitCubeIco_ae_eq_unitCubeIcc (d : ℕ) : unitCubeIco d =ᵐ[volume] unitCubeIcc d := by
  rw [ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr (unitCubeIco_subset_unitCubeIcc d)], by
    rw [measure_sdiff (unitCubeIco_subset_unitCubeIcc d)
      (measurableSet_unitCubeIco d).nullMeasurableSet (by simp)]; simp⟩

/-- Backward-compatibility abbreviation for `MeasureTheory.unitCubeIcc`. -/
abbrev unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := unitCubeIcc d

lemma unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

lemma mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

lemma unitCubeIco_subset_unitCube (d : ℕ) : unitCubeIco d ⊆ unitCube d :=
  unitCubeIco_subset_unitCubeIcc d

lemma zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d :=
  zero_mem_unitCubeIcc d

lemma nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := nonempty_unitCubeIcc d

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := isCompact_unitCubeIcc d

theorem isClosed_unitCube (d : ℕ) : IsClosed (unitCube d) := isClosed_unitCubeIcc d

theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) :=
  measurableSet_unitCubeIcc d

theorem volume_unitCube (d : ℕ) : volume (unitCube d) = 1 := volume_unitCubeIcc d

theorem unitCubeIco_ae_eq_unitCube (d : ℕ) : unitCubeIco d =ᵐ[volume] unitCube d :=
  unitCubeIco_ae_eq_unitCubeIcc d

theorem volume_restrict_unitCubeIco_eq (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIco d) =
      volume.restrict (unitCubeIcc d) :=
  Measure.restrict_congr_set (unitCubeIco_ae_eq_unitCubeIcc d)

instance instIsProbabilityMeasureRestrictUnitCubeIcc (d : ℕ) :
    IsProbabilityMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (unitCubeIcc d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIcc]⟩

/-- Canonical embedding of an integer lattice vector $k \in \mathbb{Z}^d$ into $\mathbb{R}^d$. -/
def zLatticeVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (k i : ℝ))

lemma zLatticeVec_def {d : ℕ} (k : Fin d → ℤ) :
    zLatticeVec k = WithLp.toLp 2 (fun i ↦ (k i : ℝ)) := rfl

@[simp, grind =] lemma zLatticeVec_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    zLatticeVec k i = (k i : ℝ) := rfl

@[simp] lemma zLatticeVec_zero (d : ℕ) : zLatticeVec (0 : Fin d → ℤ) = 0 := by ext i; simp

@[simp] lemma zLatticeVec_add {d : ℕ} (k₁ k₂ : Fin d → ℤ) :
    zLatticeVec (k₁ + k₂) = zLatticeVec k₁ + zLatticeVec k₂ := by ext i; simp

@[simp] lemma zLatticeVec_neg {d : ℕ} (k : Fin d → ℤ) : zLatticeVec (-k) = -zLatticeVec k := by
  ext i; simp

@[simp] lemma zLatticeVec_sub {d : ℕ} (k₁ k₂ : Fin d → ℤ) :
    zLatticeVec (k₁ - k₂) = zLatticeVec k₁ - zLatticeVec k₂ := by ext i; simp

lemma zLatticeVec_injective (d : ℕ) : Function.Injective (@zLatticeVec d) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h)

lemma zLatticeVec_single_one {d : ℕ} [DecidableEq (Fin d)] (k : Fin d) :
    zLatticeVec (Pi.single k (1 : ℤ)) = EuclideanSpace.single k 1 := by
  ext i; by_cases h : i = k <;> simp [EuclideanSpace.single, h]

/-- The additive subgroup $\mathbb{Z}^d \subset \mathbb{R}^d$. -/
def zLattice (d : ℕ) : AddSubgroup (EuclideanSpace ℝ (Fin d)) where
  carrier := Set.range (@zLatticeVec d)
  zero_mem' := ⟨0, zLatticeVec_zero d⟩
  add_mem' := by rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩; exact ⟨k₁ + k₂, zLatticeVec_add k₁ k₂⟩
  neg_mem' := by rintro _ ⟨k, rfl⟩; exact ⟨-k, zLatticeVec_neg k⟩

lemma zLattice_def (d : ℕ) :
    (zLattice d : Set (EuclideanSpace ℝ (Fin d))) = Set.range zLatticeVec := rfl

@[simp, grind =] lemma mem_zLattice_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ zLattice d ↔ ∃ k : Fin d → ℤ, zLatticeVec k = v := Iff.rfl

/-- Bijection between `Fin d → ℤ` and the lattice subgroup `zLattice d`. -/
noncomputable def zLatticeEquiv (d : ℕ) : (Fin d → ℤ) ≃ zLattice d :=
  Equiv.ofBijective (fun k ↦ ⟨zLatticeVec k, k, rfl⟩)
    ⟨fun _ _ h ↦ zLatticeVec_injective d (congrArg Subtype.val h),
     fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

@[simp] lemma zLatticeEquiv_apply {d : ℕ} (k : Fin d → ℤ) :
    ((zLatticeEquiv d k : zLattice d) : EuclideanSpace ℝ (Fin d)) = zLatticeVec k := rfl

instance instCountableZLattice (d : ℕ) : Countable (zLattice d) :=
  (zLatticeEquiv d).countable_iff.mp inferInstance

/-- Every translated cube $a + [0, 1)^d$ is an additive fundamental domain for $\mathbb{Z}^d$. -/
theorem isAddFundamentalDomain_vadd_unitCubeIco {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    IsAddFundamentalDomain (zLattice d) (a +ᵥ unitCubeIco d) volume := by
  refine IsAddFundamentalDomain.mk' ((measurableSet_unitCubeIco d).const_vadd a).nullMeasurableSet
    fun x ↦ ⟨⟨zLatticeVec (fun i ↦ -⌊x i - a i⌋), _, rfl⟩, ?_, ?_⟩
  · refine ⟨x + zLatticeVec (fun i ↦ -⌊x i - a i⌋) - a, fun i ↦ ?_, by change a + _ = _ + x; abel⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, zLatticeVec_apply, Int.cast_neg]
    exact ⟨by linarith [Int.floor_le (x i - a i)], by linarith [Int.lt_floor_add_one (x i - a i)]⟩
  · rintro ⟨_, k, rfl⟩ ⟨y, hy, hyx⟩
    refine Subtype.ext (congrArg zLatticeVec (funext fun i ↦ ?_))
    change a + y = zLatticeVec k + x at hyx
    have hc : a i + y i = (k i : ℝ) + x i := by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hyx
    have hfl : ⌊x i - a i⌋ = -k i := Int.floor_eq_iff.mpr
      ⟨by push_cast; linarith [(hy i).1], by push_cast; linarith [(hy i).2]⟩
    omega

/-- The half-open unit cube $[0, 1)^d$ is an additive fundamental domain for $\mathbb{Z}^d$. -/
theorem isAddFundamentalDomain_unitCubeIco (d : ℕ) :
    IsAddFundamentalDomain (zLattice d) (unitCubeIco d) volume := by
  simpa using isAddFundamentalDomain_vadd_unitCubeIco (0 : EuclideanSpace ℝ (Fin d))

private lemma vadd_unitCubeIco_ae_eq_vadd_unitCube {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    a +ᵥ unitCubeIco d =ᵐ[volume] a +ᵥ unitCubeIcc d := by
  have hs : ∀ s t : Set (EuclideanSpace ℝ (Fin d)), (a +ᵥ s) \ (a +ᵥ t) = a +ᵥ (s \ t) :=
    fun _ _ ↦ by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
  exact ae_eq_set.mp (unitCubeIco_ae_eq_unitCubeIcc d)

private noncomputable def zBox (d : ℕ) (R : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((⌈R⌉₊ + 1 : ℕ) : ℤ)) ((⌈R⌉₊ + 1 : ℕ) : ℤ)

private lemma mem_zBox_of_abs_le {d : ℕ} {k : Fin d → ℤ} {R : ℝ} (h : ∀ i, |(k i : ℝ)| ≤ R) :
    k ∈ zBox d R := Fintype.mem_piFinset.mpr fun i ↦ by
  have habs := abs_le.mp ((h i).trans (Nat.le_ceil R))
  exact Finset.mem_Icc.mpr
    ⟨by exact_mod_cast (by push_cast; linarith : (-((⌈R⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ (k i : ℝ)),
     by exact_mod_cast (by push_cast; linarith : (k i : ℝ) ≤ ((⌈R⌉₊ + 1 : ℕ) : ℝ))⟩
end UnitCubeAndLattice

/-! ### 2. $\mathbb{Z}^d$-Periodicity and Shift Invariance -/

section ZPeriodic
variable {d : ℕ}

/-- A function $u : \mathbb{R}^d \to F$ is $\mathbb{Z}^d$-periodic if $u(x + k) = u(x)$. -/
def IsZPeriodic {F : Type*} (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ x (k : Fin d → ℤ), u (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = u x

@[simp, grind =] lemma isZPeriodic_iff {F : Type*} (u : EuclideanSpace ℝ (Fin d) → F) :
    IsZPeriodic u ↔ ∀ x (k : Fin d → ℤ), u (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) = u x :=
  Iff.rfl
section ZPeriodicAlgebra
variable {F : Type*} {u v : EuclideanSpace ℝ (Fin d) → F}
lemma IsZPeriodic.apply_zLatticeVec (hu : IsZPeriodic u) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : u (x + zLatticeVec k) = u x := hu x k

lemma IsZPeriodic.apply_sub_zLatticeVec (hu : IsZPeriodic u) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : u (x - zLatticeVec k) = u x := by
  rw [sub_eq_add_neg, ← zLatticeVec_neg]; exact hu x (-k)

lemma IsZPeriodic.apply_vadd_zLattice (hu : IsZPeriodic u) (g : zLattice d)
    (x : EuclideanSpace ℝ (Fin d)) : u (g +ᵥ x) = u x := by
  obtain ⟨k, hk⟩ := g.property; change u ((g : EuclideanSpace ℝ (Fin d)) + x) = u x
  rw [← hk, add_comm]; exact hu x k

lemma isZPeriodic_const (c : F) : IsZPeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ _ ↦ rfl

lemma isZPeriodic_zero [Zero F] : IsZPeriodic (0 : EuclideanSpace ℝ (Fin d) → F) := fun _ _ ↦ rfl

lemma IsZPeriodic.comp {G : Type*} (hu : IsZPeriodic u) (g : F → G) : IsZPeriodic (g ∘ u) :=
  fun x k ↦ congrArg g (hu x k)

lemma IsZPeriodic.comp_add_right (hu : IsZPeriodic u) (h : EuclideanSpace ℝ (Fin d)) :
    IsZPeriodic (fun x ↦ u (x + h)) := fun x k ↦ by dsimp only; rw [add_right_comm, hu]

lemma IsZPeriodic.add [Add F] (hu : IsZPeriodic u) (hv : IsZPeriodic v) :
    IsZPeriodic (fun x ↦ u x + v x) := fun x k ↦ by dsimp only; rw [hu x k, hv x k]

lemma IsZPeriodic.neg [Neg F] (hu : IsZPeriodic u) : IsZPeriodic (fun x ↦ -u x) :=
  fun x k ↦ by dsimp only; rw [hu x k]

lemma IsZPeriodic.sub [Sub F] (hu : IsZPeriodic u) (hv : IsZPeriodic v) :
    IsZPeriodic (fun x ↦ u x - v x) := fun x k ↦ by dsimp only; rw [hu x k, hv x k]

lemma IsZPeriodic.smul {R : Type*} [SMul R F] {a : EuclideanSpace ℝ (Fin d) → R}
    (ha : IsZPeriodic a) (hu : IsZPeriodic u) : IsZPeriodic (fun x ↦ a x • u x) :=
  fun x k ↦ by dsimp only; rw [ha x k, hu x k]

lemma IsZPeriodic.mul {R : Type*} [Mul R] {a b : EuclideanSpace ℝ (Fin d) → R}
    (ha : IsZPeriodic a) (hb : IsZPeriodic b) : IsZPeriodic (fun x ↦ a x * b x) :=
  fun x k ↦ by dsimp only; rw [ha x k, hb x k]

lemma IsZPeriodic.inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : EuclideanSpace ℝ (Fin d) → H} (ha : IsZPeriodic a) (hb : IsZPeriodic b) :
    IsZPeriodic (fun x ↦ ⟪a x, b x⟫_ℝ) := fun x k ↦ by dsimp only; rw [ha x k, hb x k]
end ZPeriodicAlgebra
section ZPeriodicDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : EuclideanSpace ℝ (Fin d) → E}
/-- The Fréchet derivative of a $\mathbb{Z}^d$-periodic function is $\mathbb{Z}^d$-periodic. -/
theorem IsZPeriodic.fderiv (hu : IsZPeriodic u) : IsZPeriodic (_root_.fderiv ℝ u) := fun x k ↦ by
  have hfd := congrArg (fun g : EuclideanSpace ℝ (Fin d) → E ↦ _root_.fderiv ℝ g x)
    (funext fun y ↦ hu y k)
  rwa [fderiv_comp_add_right] at hfd

/-- Every directional derivative of a $\mathbb{Z}^d$-periodic map is $\mathbb{Z}^d$-periodic. -/
theorem IsZPeriodic.fderiv_apply (hu : IsZPeriodic u) (v : EuclideanSpace ℝ (Fin d)) :
    IsZPeriodic (fun x ↦ _root_.fderiv ℝ u x v) := fun x k ↦ by dsimp only; rw [hu.fderiv x k]
end ZPeriodicDiff
/-- Convolving any kernel with a $\mathbb{Z}^d$-periodic function is $\mathbb{Z}^d$-periodic. -/
theorem IsZPeriodic.convolution_right {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] (L : E₁ →L[ℝ] E₂ →L[ℝ] E₃)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → E₁)
    {u : EuclideanSpace ℝ (Fin d) → E₂} (hu : IsZPeriodic u) : IsZPeriodic (f ⋆[L, μ] u) :=
  fun x k ↦ by
    simp only [convolution_def]; congr 1 with t
    rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, hu]

private lemma image_add_right_unitCube (h : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ x + h) '' unitCubeIcc d = h +ᵥ unitCubeIcc d := by
  ext y; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]

private lemma measurePreserving_add_right_unitCube (h : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (fun x ↦ x + h) (volume.restrict (unitCubeIcc d))
      (volume.restrict (h +ᵥ unitCubeIcc d)) := by
  rw [← image_add_right_unitCube]
  exact (measurePreserving_add_right volume h).restrict_image_emb
    (measurableEmbedding_addRight h) (unitCubeIcc d)

/-- Lower Lebesgue integral of a $\mathbb{Z}^d$-periodic function is invariant on shifted cubes. -/
theorem IsZPeriodic.setLIntegral_vadd_unitCube {u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hu : IsZPeriodic u) (a : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x in a +ᵥ unitCubeIcc d, u x = ∫⁻ x in unitCubeIcc d, u x := by
  rw [← setLIntegral_congr (vadd_unitCubeIco_ae_eq_vadd_unitCube a),
    ← setLIntegral_congr (unitCubeIco_ae_eq_unitCubeIcc d)]
  exact (isAddFundamentalDomain_vadd_unitCubeIco a).setLIntegral_eq
    (isAddFundamentalDomain_unitCubeIco d) u hu.apply_vadd_zLattice

/-- Translation invariance of the lower Lebesgue integral over the unit cube. -/
theorem IsZPeriodic.setLIntegral_unitCube_add_right {u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hu : IsZPeriodic u) (h : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x in unitCubeIcc d, u (x + h) = ∫⁻ x in unitCubeIcc d, u x := by
  rw [← hu.setLIntegral_vadd_unitCube h, ← image_add_right_unitCube]
  exact (measurePreserving_add_right volume h).setLIntegral_comp_emb
    (measurableEmbedding_addRight h) u (unitCubeIcc d)

/-- Almost-everywhere properties of a $\mathbb{Z}^d$-periodic map are shift-invariant on cubes. -/
theorem IsZPeriodic.ae_restrict_vadd_unitCube_iff {F : Type*} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsZPeriodic u) (P : F → Prop) (a : EuclideanSpace ℝ (Fin d)) :
    (∀ᵐ x ∂volume.restrict (a +ᵥ unitCubeIcc d), P (u x)) ↔
      (∀ᵐ x ∂volume.restrict (unitCubeIcc d), P (u x)) := by
  rw [Measure.restrict_congr_set (vadd_unitCubeIco_ae_eq_vadd_unitCube a).symm,
    ← volume_restrict_unitCubeIco_eq, ae_restrict_iff' ((measurableSet_unitCubeIco d).const_vadd a),
    ae_restrict_iff' (measurableSet_unitCubeIco d), ae_iff, ae_iff]
  set N : Set (EuclideanSpace ℝ (Fin d)) := {x | ¬ P (u x)}
  have hN : ∀ g : zLattice d, g +ᵥ N = N := fun g ↦ by
    ext x; simp only [mem_vadd_set_iff_neg_vadd_mem, Set.mem_ofPred_eq, N]
    rw [hu.apply_vadd_zLattice (-g) x]
  have hrew : ∀ s : Set (EuclideanSpace ℝ (Fin d)), {x | ¬ (x ∈ s → P (u x))} = N ∩ s :=
    fun _ ↦ by ext x; simp [N, and_comm]
  rw [hrew, hrew]
  exact ⟨fun h ↦ measure_mono_null Set.inter_subset_left
      ((isAddFundamentalDomain_vadd_unitCubeIco a).measure_zero_of_invariant N hN h),
    fun h ↦ measure_mono_null Set.inter_subset_left
      ((isAddFundamentalDomain_unitCubeIco d).measure_zero_of_invariant N hN h)⟩

private lemma aestronglyMeasurable_vadd_unitCube_iff {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsZPeriodic u) (a : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable u (volume.restrict (a +ᵥ unitCubeIcc d)) ↔
      AEStronglyMeasurable u (volume.restrict (unitCubeIcc d)) := by
  rw [Measure.restrict_congr_set (vadd_unitCubeIco_ae_eq_vadd_unitCube a).symm,
    ← volume_restrict_unitCubeIco_eq]
  exact (isAddFundamentalDomain_vadd_unitCubeIco a).aestronglyMeasurable_on_iff
    (isAddFundamentalDomain_unitCubeIco d) hu.apply_vadd_zLattice

section ZPeriodicLp
variable {E : Type*} [NormedAddCommGroup E] {u : EuclideanSpace ℝ (Fin d) → E}
/-- The $L^p$ seminorm of a $\mathbb{Z}^d$-periodic function is invariant on shifted cubes. -/
theorem IsZPeriodic.eLpNorm_vadd_unitCube (hu : IsZPeriodic u) (p : ℝ≥0∞)
    (a : EuclideanSpace ℝ (Fin d)) :
    eLpNorm u p (volume.restrict (a +ᵥ unitCubeIcc d)) =
      eLpNorm u p (volume.restrict (unitCubeIcc d)) := by
  by_cases hm : AEStronglyMeasurable u (volume.restrict (a +ᵥ unitCubeIcc d))
  · have hm₀ := (aestronglyMeasurable_vadd_unitCube_iff hu a).mp hm
    by_cases hp0 : p = 0
    · rw [hp0, eLpNorm_exponent_zero hm, eLpNorm_exponent_zero hm₀]
    by_cases hptop : p = ⊤
    · rw [hptop, eLpNorm_exponent_top hm, eLpNorm_exponent_top hm₀]
      simp only [eLpNormEssSup, essSup_eq_sInf]; congr 1; ext c
      simpa only [Set.mem_ofPred_eq, ae_iff, not_le] using
        hu.ae_restrict_vadd_unitCube_iff (fun y ↦ ‖y‖ₑ ≤ c) a
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm₀]
      congr 1; exact (hu.comp (fun y ↦ ‖y‖ₑ ^ p.toReal)).setLIntegral_vadd_unitCube a
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable
      (fun h ↦ hm ((aestronglyMeasurable_vadd_unitCube_iff hu a).mpr h))]

/-- Translation invariance of the $L^p(Q)$ seminorm for $\mathbb{Z}^d$-periodic functions. -/
theorem IsZPeriodic.eLpNorm_unitCube_add_right (hu : IsZPeriodic u) (p : ℝ≥0∞)
    (h : EuclideanSpace ℝ (Fin d)) :
    eLpNorm (fun x ↦ u (x + h)) p (volume.restrict (unitCubeIcc d)) =
      eLpNorm u p (volume.restrict (unitCubeIcc d)) := by
  rw [← hu.eLpNorm_vadd_unitCube p h, ← (measurePreserving_add_right_unitCube h).map_eq]
  exact ((measurableEmbedding_addRight h).eLpNorm_map_measure (g := u) (p := p)).symm

/-- `MemLp` membership of a $\mathbb{Z}^d$-periodic function is invariant on shifted cubes. -/
theorem IsZPeriodic.memLp_vadd_unitCube_iff (hu : IsZPeriodic u) {p : ℝ≥0∞}
    (a : EuclideanSpace ℝ (Fin d)) :
    MemLp u p (volume.restrict (a +ᵥ unitCubeIcc d)) ↔
      MemLp u p (volume.restrict (unitCubeIcc d)) := by
  have : IsFiniteMeasure (volume.restrict (a +ᵥ unitCubeIcc d)) := ⟨by simp⟩
  rw [memLp_iff_eLpNorm_of_isFiniteMeasure, memLp_iff_eLpNorm_of_isFiniteMeasure,
    hu.eLpNorm_vadd_unitCube p a]

/-- Translation invariance of `MemLp` over $Q$ for $\mathbb{Z}^d$-periodic functions. -/
theorem IsZPeriodic.memLp_unitCube_add_right_iff (hu : IsZPeriodic u) {p : ℝ≥0∞}
    (h : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ u (x + h)) p (volume.restrict (unitCubeIcc d)) ↔
      MemLp u p (volume.restrict (unitCubeIcc d)) := by
  rw [← hu.memLp_vadd_unitCube_iff (p := p) h, ← (measurePreserving_add_right_unitCube h).map_eq]
  exact ((measurableEmbedding_addRight h).memLp_map_measure_iff (g := u) (p := p)).symm

theorem IsZPeriodic.integrableOn_vadd_unitCube_iff (hu : IsZPeriodic u)
    (a : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn u (a +ᵥ unitCubeIcc d) volume ↔ IntegrableOn u (unitCubeIcc d) volume := by
  simpa only [IntegrableOn, ← memLp_one_iff_integrable] using hu.memLp_vadd_unitCube_iff (p := 1) a

theorem IsZPeriodic.integrableOn_unitCube_add_right_iff (hu : IsZPeriodic u)
    (h : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun x ↦ u (x + h)) (unitCubeIcc d) volume ↔
      IntegrableOn u (unitCubeIcc d) volume := by
  simpa only [IntegrableOn, ← memLp_one_iff_integrable] using
    hu.memLp_unitCube_add_right_iff (p := 1) h

/-- A $\mathbb{Z}^d$-periodic function in $L^p(Q)$ belongs to $L^p(S)$ on every bounded set $S$. -/
theorem IsZPeriodic.memLp_of_isBounded (hu : IsZPeriodic u) {p : ℝ≥0∞}
    (hLp : MemLp u p (volume.restrict (unitCubeIcc d)))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    MemLp u p (volume.restrict s) := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall 0
  have hS : s ⊆ ⋃ k ∈ zBox d (max R 0 + 1), zLatticeVec k +ᵥ unitCubeIcc d := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨fun i ↦ ⌊x i⌋, mem_zBox_of_abs_le fun i ↦ abs_le.mpr (by
      have hx' := abs_le.mp ((PiLp.norm_apply_le x i).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)))
      exact ⟨by linarith [Int.sub_one_lt_floor (x i)], by linarith [Int.floor_le (x i)]⟩),
      ⟨x - zLatticeVec (fun i ↦ ⌊x i⌋), fun i ↦ by
        simp only [PiLp.sub_apply, zLatticeVec_apply, Set.mem_Icc]
        exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩,
        by simp [vadd_eq_add]⟩⟩
  have hunion : ∀ S : Finset (Fin d → ℤ),
      MemLp u p (volume.restrict (⋃ k ∈ S, zLatticeVec k +ᵥ unitCubeIcc d)) := by
    classical intro S; induction S using Finset.induction_on with
    | empty => simp [MemLp]
    | insert a t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (((hu.memLp_vadd_unitCube_iff (zLatticeVec a)).mpr hLp).add_measure ih).mono_measure
        (Measure.restrict_union_le _ _)
  exact (hunion _).mono_measure (Measure.restrict_mono hS le_rfl)

/-- A $\mathbb{Z}^d$-periodic function integrable on $Q$ is locally integrable on $\mathbb{R}^d$. -/
theorem IsZPeriodic.locallyIntegrable_of_integrableOn_unitCube (hu : IsZPeriodic u)
    (hint : IntegrableOn u (unitCubeIcc d) volume) : LocallyIntegrable u volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦ by
    rw [IntegrableOn, ← memLp_one_iff_integrable]
    exact hu.memLp_of_isBounded (memLp_one_iff_integrable.mpr hint) hK.isBounded
variable [NormedSpace ℝ E]
/-- Bochner integral of a $\mathbb{Z}^d$-periodic function is invariant on shifted cubes. -/
theorem IsZPeriodic.setIntegral_vadd_unitCube (hu : IsZPeriodic u) (a : EuclideanSpace ℝ (Fin d)) :
    ∫ x in a +ᵥ unitCubeIcc d, u x = ∫ x in unitCubeIcc d, u x := by
  rw [← setIntegral_congr_set (vadd_unitCubeIco_ae_eq_vadd_unitCube a),
    ← setIntegral_congr_set (unitCubeIco_ae_eq_unitCubeIcc d)]
  exact (isAddFundamentalDomain_vadd_unitCubeIco a).setIntegral_eq
    (isAddFundamentalDomain_unitCubeIco d) hu.apply_vadd_zLattice

/-- Translation invariance of the Bochner integral: $\int_Q u(x + h)\,dx = \int_Q u(x)\,dx$. -/
theorem IsZPeriodic.setIntegral_unitCube_add_right (hu : IsZPeriodic u)
    (h : EuclideanSpace ℝ (Fin d)) :
    ∫ x in unitCubeIcc d, u (x + h) = ∫ x in unitCubeIcc d, u x := by
  rw [← (measurePreserving_add_right volume h).setIntegral_image_emb
    (measurableEmbedding_addRight h) u (unitCubeIcc d), image_add_right_unitCube]
  exact hu.setIntegral_vadd_unitCube h

/-- Integral of a $\mathbb{Z}^d$-periodic map over $[-1/2, 1/2]^d$ equals its integral over $Q$. -/
theorem IsZPeriodic.setIntegral_centeredUnitCube (hu : IsZPeriodic u) :
    ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}, u x =
      ∫ x in unitCubeIcc d, u x := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ -(1 / 2 : ℝ))
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} =
      a +ᵥ unitCubeIcc d by
    ext x; simp only [Set.mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      mem_unitCubeIcc_iff, PiLp.add_apply, PiLp.neg_apply, a, Set.mem_Icc]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩]
  exact hu.setIntegral_vadd_unitCube a
end ZPeriodicLp
end ZPeriodic

/-! ### 3. Periodic Integration by Parts, Divergence Theorem, and Spacetime Cylinder -/

section PeriodicIBPAndCylinder
variable {d : ℕ}

/-- Every partial derivative of a $C^1$ $\mathbb{Z}^d$-periodic map has zero integral on $Q$. -/
theorem integral_unitCube_fderiv_single_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : EuclideanSpace ℝ (Fin d) → E} (hu : ContDiff ℝ 1 u)
    (hper : IsZPeriodic u) (k : Fin d) :
    ∫ x in unitCubeIcc d, fderiv ℝ u x (EuclideanSpace.single k 1) = 0 := by
  classical
  cases d with
  | zero => exact Fin.elim0 k
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    let Qn : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1
    have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Qn) = unitCubeIcc (n + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, mem_unitCubeIcc_iff, Qn, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      refine ⟨fun ⟨hk, hrest⟩ i ↦ ?_, fun hx ↦ ⟨hx k, fun j ↦ hx (k.succAbove j)⟩⟩
      rcases eq_or_ne i k with rfl | hik
      · exact hk
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik; exact hrest j
    let g : EuclideanSpace ℝ (Fin (n + 1)) → E := fun x ↦ fderiv ℝ u x (EuclideanSpace.single k 1)
    have hg_cont : Continuous g := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsymm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := by
      have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ k.insertNth (α := fun _ ↦ ℝ) p.1 p.2) :=
        continuous_pi fun i ↦ by
          rcases eq_or_ne i k with rfl | hik
          · simpa using continuous_fst
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply j).comp continuous_snd
      exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1
    have hcomp_eq :
        ∫ x in unitCubeIcc (n + 1), g x = ∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Qn, g (e.symm p) :=
      by simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
        hmp.setIntegral_preimage_emb e.measurableEmbedding (g ∘ e.symm) (Set.Icc (0 : ℝ) 1 ×ˢ Qn)
    have hint : IntegrableOn (fun p ↦ g (e.symm p)) (Set.Icc (0 : ℝ) 1 ×ˢ Qn) volume :=
      (hg_cont.comp hsymm_cont).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
    rw [hcomp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
    rw [integral_prod_symm _ hint]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ e.symm (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single k 1 := fun t ↦ by
      ext i; change k.insertNth (α := fun _ ↦ ℝ) t y i =
        k.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (EuclideanSpace.single k 1) i
      rcases eq_or_ne i k with rfl | hik
      · simp [EuclideanSpace.single]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        simp [EuclideanSpace.single, Fin.succAbove_ne k j]
    have hu_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ u (γ s)) (g (γ t)) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (EuclideanSpace.single k 1)).const_add (γ 0)
      rw [show (fun s : ℝ ↦ γ 0 + s • EuclideanSpace.single k 1) = γ from
        funext fun s ↦ (hγ_eq s).symm] at hlin
      exact (hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hlin
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hu_deriv t)
        ((hg_cont.comp (hsymm_cont.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
          0 1),
      show γ 1 = γ 0 + zLatticeVec (Pi.single k (1 : ℤ)) by
        rw [hγ_eq 1, one_smul, zLatticeVec_single_one], hper.apply_zLatticeVec, sub_self]

/-- General bilinear periodic integration by parts on $Q = [0, 1]^d$. -/
theorem integral_unitCube_fderiv_bilinear_eq_neg {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [CompleteSpace E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : EuclideanSpace ℝ (Fin d) → E₁}
    {g : EuclideanSpace ℝ (Fin d) → E₂} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfp : IsZPeriodic f) (hgp : IsZPeriodic g) (k : Fin d) :
    ∫ x in unitCubeIcc d, B (fderiv ℝ f x (EuclideanSpace.single k 1)) (g x) =
      - ∫ x in unitCubeIcc d, B (f x) (fderiv ℝ g x (EuclideanSpace.single k 1)) := by
  have hprod : ContDiff ℝ 1 (fun x ↦ B (f x) (g x)) := (B.contDiff.comp hf).clm_apply hg
  have hvanish := integral_unitCube_fderiv_single_eq_zero hprod
    (fun x m ↦ by dsimp only; rw [hfp x m, hgp x m]) k
  have hderiv : ∀ x, fderiv ℝ (fun y ↦ B (f y) (g y)) x (EuclideanSpace.single k 1) =
      B (fderiv ℝ f x (EuclideanSpace.single k 1)) (g x) +
        B (f x) (fderiv ℝ g x (EuclideanSpace.single k 1)) := fun x ↦ by
    have hcomp := (B.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt).clm_apply
      (hg.differentiable one_ne_zero x).hasFDerivAt
    simpa [add_comm] using congrArg
      (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] E₃ ↦ L (EuclideanSpace.single k 1)) hcomp.fderiv
  have hi₁ : IntegrableOn (fun x ↦ B (fderiv ℝ f x (EuclideanSpace.single k 1)) (g x))
      (unitCubeIcc d) volume := (B.isBoundedBilinearMap.continuous.comp
      (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).prodMk
        hg.continuous)).continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)
  have hi₂ : IntegrableOn (fun x ↦ B (f x) (fderiv ℝ g x (EuclideanSpace.single k 1)))
      (unitCubeIcc d) volume := (B.isBoundedBilinearMap.continuous.comp
      (hf.continuous.prodMk ((hg.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))).continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)
  simp_rw [hderiv] at hvanish; rw [integral_add hi₁ hi₂] at hvanish
  exact eq_neg_of_add_eq_zero_left hvanish

/-- Scalar periodic integration by parts on $Q = [0, 1]^d$. -/
theorem integral_unitCube_fderiv_mul_eq_neg {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfp : IsZPeriodic f) (hgp : IsZPeriodic g)
    (k : Fin d) : ∫ x in unitCubeIcc d, fderiv ℝ f x (EuclideanSpace.single k 1) * g x =
      - ∫ x in unitCubeIcc d, f x * fderiv ℝ g x (EuclideanSpace.single k 1) :=
  integral_unitCube_fderiv_bilinear_eq_neg (ContinuousLinearMap.mul ℝ ℝ) hf hg hfp hgp k

/-- Scalar-vector periodic integration by parts on $Q = [0, 1]^d$. -/
theorem integral_unitCube_fderiv_smul_eq_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → E}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfp : IsZPeriodic f) (hgp : IsZPeriodic g)
    (k : Fin d) : ∫ x in unitCubeIcc d, fderiv ℝ f x (EuclideanSpace.single k 1) • g x =
      - ∫ x in unitCubeIcc d, f x • fderiv ℝ g x (EuclideanSpace.single k 1) :=
  integral_unitCube_fderiv_bilinear_eq_neg (ContinuousLinearMap.lsmul ℝ ℝ) hf hg hfp hgp k

/-- Inner-product periodic integration by parts on $Q = [0, 1]^d$. -/
theorem integral_unitCube_fderiv_inner_eq_neg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {F G : EuclideanSpace ℝ (Fin d) → H}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hFp : IsZPeriodic F) (hGp : IsZPeriodic G)
    (k : Fin d) : ∫ x in unitCubeIcc d, ⟪fderiv ℝ F x (EuclideanSpace.single k 1), G x⟫_ℝ =
      - ∫ x in unitCubeIcc d, ⟪F x, fderiv ℝ G x (EuclideanSpace.single k 1)⟫_ℝ :=
  integral_unitCube_fderiv_bilinear_eq_neg (innerSL ℝ) hF hG hFp hGp k

/-- Periodic divergence–gradient integration by parts on $Q = [0, 1]^d$. -/
theorem integral_unitCube_div_mul_eq_neg_sum
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ)
    (hFp : IsZPeriodic F) (hφp : IsZPeriodic φ) :
    ∫ x in unitCubeIcc d, (∑ k : Fin d, fderiv ℝ F x (EuclideanSpace.single k 1) k) * φ x =
      - ∫ x in unitCubeIcc d, ∑ k : Fin d, F x k * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
  have hfc : ∀ (k : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ F x (EuclideanSpace.single k 1) k =
        fderiv ℝ (fun y ↦ F y k) x (EuclideanSpace.single k 1) := fun k x ↦
    (congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp x
        (hF.differentiable one_ne_zero x).hasFDerivAt).fderiv).symm
  have hi₁ : ∀ k : Fin d,
      IntegrableOn (fun x ↦ fderiv ℝ F x (EuclideanSpace.single k 1) k * φ x)
        (unitCubeIcc d) volume :=
    fun k ↦ (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)).mul
        hφ.continuous).continuousOn.integrableOn_compact (isCompact_unitCubeIcc d)
  have hi₂ : ∀ k : Fin d,
      IntegrableOn (fun x ↦ F x k * fderiv ℝ φ x (EuclideanSpace.single k 1))
        (unitCubeIcc d) volume :=
    fun k ↦ (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hF.continuous).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn
      |>.integrableOn_compact (isCompact_unitCubeIcc d)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ hi₁ k, integral_finsetSum _ fun k _ ↦ hi₂ k,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [hfc k]
  exact integral_unitCube_fderiv_mul_eq_neg ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hF) hφ
    (hFp.comp (fun v ↦ v k)) hφp k

/-- Periodic divergence theorem on $Q = [0, 1]^d$: $\int_Q \mathrm{div}\, F = 0$. -/
theorem integral_unitCube_div_eq_zero
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hFp : IsZPeriodic F) :
    ∫ x in unitCubeIcc d, ∑ k : Fin d, fderiv ℝ F x (EuclideanSpace.single k 1) k = 0 := by
  simpa using integral_unitCube_div_mul_eq_neg_sum hF
    (contDiff_const (c := (1 : ℝ))) hFp (isZPeriodic_const 1)

/-- The periodic spacetime cylinder $(s, \tau) \times [0, 1]^d$. -/
def periodicCylinder (d : ℕ) (s τ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  Set.Ioo s τ ×ˢ unitCubeIcc d

lemma periodicCylinder_def (d : ℕ) (s τ : ℝ) :
    periodicCylinder d s τ = Set.Ioo s τ ×ˢ unitCubeIcc d := rfl

@[simp, grind =] lemma mem_periodicCylinder_iff {s τ : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    p ∈ periodicCylinder d s τ ↔ p.1 ∈ Set.Ioo s τ ∧ p.2 ∈ unitCubeIcc d := Iff.rfl

theorem measurableSet_periodicCylinder (d : ℕ) (s τ : ℝ) :
    MeasurableSet (periodicCylinder d s τ) := measurableSet_Ioo.prod (measurableSet_unitCubeIcc d)

@[simp] theorem volume_periodicCylinder (d : ℕ) (s τ : ℝ) :
    volume (periodicCylinder d s τ) = ENNReal.ofReal (τ - s) := by
  rw [periodicCylinder_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    volume_unitCubeIcc, mul_one]

/-- Fubini's theorem on the periodic spacetime cylinder: time outer, space inner. -/
theorem integral_periodicCylinder_eq_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s τ : ℝ} (hsτ : s ≤ τ)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → E} (hΦ : IntegrableOn Φ (periodicCylinder d s τ) volume) :
    ∫ p in periodicCylinder d s τ, Φ p = ∫ t in s..τ, ∫ x in unitCubeIcc d, Φ (t, x) := by
  rw [periodicCylinder_def, Measure.volume_eq_prod] at hΦ ⊢
  rw [setIntegral_prod _ hΦ, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hsτ]

/-- Fubini's theorem on the periodic spacetime cylinder: space outer, time inner. -/
theorem integral_periodicCylinder_eq_integral_intervalIntegral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s τ : ℝ} (hsτ : s ≤ τ)
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → E} (hΦ : IntegrableOn Φ (periodicCylinder d s τ) volume) :
    ∫ p in periodicCylinder d s τ, Φ p = ∫ x in unitCubeIcc d, ∫ t in s..τ, Φ (t, x) := by
  rw [periodicCylinder_def, Measure.volume_eq_prod] at hΦ ⊢
  rw [IntegrableOn, ← Measure.prod_restrict] at hΦ
  rw [← Measure.prod_restrict, integral_prod_symm _ hΦ]
  congr 1 with x; rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hsτ]

/-- Spacetime FTC: $\int_s^\tau \int_Q \partial_t \Phi = \int_Q \Phi(\tau) - \int_Q \Phi(s)$. -/
theorem intervalIntegral_integral_unitCube_deriv_eq_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Φ : ℝ × EuclideanSpace ℝ (Fin d) → E} (hΦ : ContDiff ℝ 1 Φ) (s τ : ℝ) :
    ∫ t in s..τ, ∫ x in unitCubeIcc d, deriv (fun r ↦ Φ (r, x)) t =
      (∫ x in unitCubeIcc d, Φ (τ, x)) - ∫ x in unitCubeIcc d, Φ (s, x) := by
  have hγ : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
    fun t x ↦ HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → E := fun p ↦ fderiv ℝ Φ p (1, 0)
  have hg_cont : Continuous g := (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hderiv_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun r ↦ Φ (r, x)) t = g (t, x) :=
    fun t x ↦ ((hΦ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (hγ t x)).deriv
  have hfub : ∀ a b : ℝ, a ≤ b →
      ∫ t in a..b, ∫ x in unitCubeIcc d, g (t, x) = ∫ x in unitCubeIcc d, ∫ t in a..b, g (t, x) :=
    fun a b hab ↦ by
      have hint : IntegrableOn g (periodicCylinder d a b) volume :=
        (hg_cont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_unitCubeIcc d))).mono_set
          (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
      rw [← integral_periodicCylinder_eq_intervalIntegral hab hint,
        integral_periodicCylinder_eq_integral_intervalIntegral hab hint]
  have hswap : ∫ t in s..τ, ∫ x in unitCubeIcc d, g (t, x) =
      ∫ x in unitCubeIcc d, ∫ t in s..τ, g (t, x) := by
    rcases le_total s τ with hle | hle
    · exact hfub s τ hle
    · rw [intervalIntegral.integral_symm, hfub τ s hle, ← integral_neg]
      congr 1 with x; rw [intervalIntegral.integral_symm, neg_neg]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d), ∫ t in s..τ, g (t, x) = Φ (τ, x) - Φ (s, x) :=
    fun x ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hΦ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t (hγ t x))
      ((hg_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable s τ)
  have hslice : ∀ r : ℝ, IntegrableOn (fun x ↦ Φ (r, x)) (unitCubeIcc d) volume := fun r ↦
    (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_unitCubeIcc d)
  simp_rw [hderiv_eq]; rw [hswap]; simp_rw [hinner]; exact integral_sub (hslice τ) (hslice s)

/-- Spacetime integration by parts in time for inner-product pairings on the unit cube. -/
theorem intervalIntegral_integral_unitCube_deriv_inner_eq_sub {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ Ψ : ℝ × EuclideanSpace ℝ (Fin d) → H} (hΦ : ContDiff ℝ 1 Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (s τ : ℝ) :
    ∫ t in s..τ, ∫ x in unitCubeIcc d,
        (⟪deriv (fun r ↦ Φ (r, x)) t, Ψ (t, x)⟫_ℝ + ⟪Φ (t, x), deriv (fun r ↦ Ψ (r, x)) t⟫_ℝ) =
      (∫ x in unitCubeIcc d, ⟪Φ (τ, x), Ψ (τ, x)⟫_ℝ) -
        ∫ x in unitCubeIcc d, ⟪Φ (s, x), Ψ (s, x)⟫_ℝ := by
  have hdt : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
      deriv (fun r ↦ ⟪Φ (r, x), Ψ (r, x)⟫_ℝ) t =
        ⟪deriv (fun r ↦ Φ (r, x)) t, Ψ (t, x)⟫_ℝ + ⟪Φ (t, x), deriv (fun r ↦ Ψ (r, x)) t⟫_ℝ :=
    fun t x ↦ by
      have hγ := HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t x)
      have h1 : HasDerivAt (fun r ↦ Φ (r, x)) (fderiv ℝ Φ (t, x) (1, 0)) t :=
        (hΦ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t hγ
      have h2 : HasDerivAt (fun r ↦ Ψ (r, x)) (fderiv ℝ Ψ (t, x) (1, 0)) t :=
        (hΨ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t hγ
      rw [(h1.inner ℝ h2).deriv, h1.deriv, h2.deriv, add_comm]
  simpa only [hdt] using intervalIntegral_integral_unitCube_deriv_eq_sub (hΦ.inner ℝ hΨ) s τ
end PeriodicIBPAndCylinder

/-! ### 4. Smooth $\mathbb{Z}^d$-Periodization and Periodic Extension -/

section PeriodizationAndExtension
variable {d : ℕ}

section Periodize
variable {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
/-- The $\mathbb{Z}^d$-periodization $\sum_{k \in \mathbb{Z}^d} \varphi(x + k)$. -/
noncomputable def periodize (φ : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F := ∑' k : Fin d → ℤ, φ (x + zLatticeVec k)

lemma periodize_def (φ : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    periodize φ x = ∑' k : Fin d → ℤ, φ (x + WithLp.toLp 2 (fun i ↦ (k i : ℝ))) := rfl

/-- The $\mathbb{Z}^d$-periodization of any function is $\mathbb{Z}^d$-periodic. -/
theorem isZPeriodic_periodize (φ : EuclideanSpace ℝ (Fin d) → F) : IsZPeriodic (periodize φ) :=
  fun x m ↦ by
    simp only [periodize, ← zLatticeVec_def]
    rw [show (fun k : Fin d → ℤ ↦ φ (x + zLatticeVec m + zLatticeVec k)) =
      fun k ↦ φ (x + zLatticeVec (m + k)) from funext fun k ↦ by rw [add_assoc, ← zLatticeVec_add]]
    exact (Equiv.addLeft m).tsum_eq (fun k ↦ φ (x + zLatticeVec k))

/-- On any bounded set, `periodize φ` of a compactly supported `φ` is a finite sum. -/
theorem exists_finset_periodize_eq_sum {φ : EuclideanSpace ℝ (Fin d) → F}
    (hφ : HasCompactSupport φ) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) :
    ∃ S : Finset (Fin d → ℤ), (∀ x ∈ s, ∀ k ∉ S, φ (x + zLatticeVec k) = 0) ∧
      (∀ x ∈ s, periodize φ x = ∑ k ∈ S, φ (x + zLatticeVec k)) := by
  obtain ⟨R₁, hR₁⟩ := hφ.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hs.subset_closedBall 0
  have hzero : ∀ x ∈ s, ∀ k ∉ zBox d (max R₁ 0 + max R₂ 0), φ (x + zLatticeVec k) = 0 := by
    intro x hx k hk; by_contra hne
    have hnk : ‖zLatticeVec k‖ ≤ max R₁ 0 + max R₂ 0 := by
      rw [show zLatticeVec k = (x + zLatticeVec k) - x by abel]
      exact (norm_sub_le _ _).trans (add_le_add
        ((mem_closedBall_zero_iff.mp (hR₁ (subset_tsupport φ hne))).trans (le_max_left R₁ 0))
        ((mem_closedBall_zero_iff.mp (hR₂ hx)).trans (le_max_left R₂ 0)))
    exact hk (mem_zBox_of_abs_le fun i ↦
      (by simpa using PiLp.norm_apply_le (zLatticeVec k) i : |(k i : ℝ)| ≤ ‖zLatticeVec k‖).trans
        hnk)
  exact ⟨_, hzero, fun x hx ↦ by rw [periodize, tsum_eq_sum fun k hk ↦ hzero x hx k hk]⟩
end Periodize

/-- The $\mathbb{Z}^d$-periodization of a compactly supported $C^n$ function is $C^n$. -/
theorem contDiff_periodize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {φ : EuclideanSpace ℝ (Fin d) → E}
    (hsupp : HasCompactSupport φ) (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (periodize φ) := by
  rw [contDiff_iff_contDiffAt]; intro x₀
  obtain ⟨S, _, hS⟩ := exists_finset_periodize_eq_sum hsupp (isBounded_ball (x := x₀) (r := 1))
  exact (ContDiff.sum fun _ _ ↦ hφ.comp (contDiff_id.add contDiff_const)).contDiffAt
    |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds x₀ zero_lt_one) fun x hx ↦ hS x hx)

/-- Folding identity: $\int_Q \mathrm{Per}(\varphi)\, u = \int_{\mathbb{R}^d} \varphi\, u$. -/
theorem integral_unitCube_periodize_smul_eq_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : HasCompactSupport φ) (hφ : Continuous φ) {u : EuclideanSpace ℝ (Fin d) → E}
    (hper : IsZPeriodic u) (hu : IntegrableOn u (unitCubeIcc d) volume) :
    ∫ x in unitCubeIcc d, periodize φ x • u x = ∫ x, φ x • u x := by
  obtain ⟨S, hzero, hsum⟩ :=
    exists_finset_periodize_eq_sum hsupp (isCompact_unitCubeIcc d).isBounded
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ
  have hsmul : ∀ {s : Set (EuclideanSpace ℝ (Fin d))} {ψ : EuclideanSpace ℝ (Fin d) → ℝ},
      Continuous ψ → (∀ x, ‖ψ x‖ ≤ C) → IntegrableOn u s volume →
      IntegrableOn (fun x ↦ ψ x • u x) s volume := fun hψ hψC hu' ↦
    Integrable.mono' (hu'.norm.const_mul C) (hψ.aestronglyMeasurable.smul hu'.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hψC x) (norm_nonneg _))
  have hterm_int : ∀ k : Fin d → ℤ,
      IntegrableOn (fun x ↦ φ (x + zLatticeVec k) • u x) (unitCubeIcc d) volume := fun k ↦
    hsmul (hφ.comp (continuous_id.add continuous_const)) (fun x ↦ hC (x + zLatticeVec k)) hu
  have hglob : Integrable (fun x ↦ φ x • u x) volume :=
    (integrableOn_iff_integrable_of_support_subset
      fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [h0])).mp
      (hsmul hφ hC (by rw [IntegrableOn, ← memLp_one_iff_integrable]
                       exact hper.memLp_of_isBounded (memLp_one_iff_integrable.mpr hu)
                         hsupp.isBounded))
  rw [(isAddFundamentalDomain_unitCubeIco d).integral_eq_tsum'' (fun x ↦ φ x • u x) hglob,
    ← (zLatticeEquiv d).tsum_eq]
  have hterm_eq : ∀ k : Fin d → ℤ,
      ∫ x in unitCubeIco d, φ (zLatticeEquiv d k +ᵥ x) • u (zLatticeEquiv d k +ᵥ x) =
        ∫ x in unitCubeIcc d, φ (x + zLatticeVec k) • u x := fun k ↦ by
    rw [setIntegral_congr_set (unitCubeIco_ae_eq_unitCubeIcc d)]
    refine setIntegral_congr_fun (measurableSet_unitCubeIcc d) fun x _ ↦ ?_
    rw [show (zLatticeEquiv d k : zLattice d) +ᵥ x = x + zLatticeVec k from add_comm _ _,
      hper.apply_zLatticeVec]
  simp_rw [hterm_eq]
  rw [tsum_eq_sum (s := S) fun k hk ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [hzero x hx k hk, zero_smul], ← integral_finsetSum _ fun k _ ↦ hterm_int k]
  exact setIntegral_congr_fun (measurableSet_unitCubeIcc d) fun x hx ↦ by
    rw [hsum x hx, Finset.sum_smul]

/-- Real-valued folding identity for $\mathbb{Z}^d$-periodization. -/
theorem integral_unitCube_periodize_mul_eq_integral {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : HasCompactSupport φ) (hφ : Continuous φ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hper : IsZPeriodic u) (hu : IntegrableOn u (unitCubeIcc d) volume) :
    ∫ x in unitCubeIcc d, periodize φ x * u x = ∫ x, φ x * u x :=
  integral_unitCube_periodize_smul_eq_integral hsupp hφ hper hu
section PeriodicExtend
variable {F : Type*} (f : EuclideanSpace ℝ (Fin d) → F)
/-- Canonical $\mathbb{Z}^d$-periodic extension of a function from $[0, 1)^d$ to $\mathbb{R}^d$. -/
noncomputable def unitPeriodicExtend (x : EuclideanSpace ℝ (Fin d)) : F :=
  f (WithLp.toLp 2 (fun i ↦ Int.fract (x i)))

lemma unitPeriodicExtend_def (x : EuclideanSpace ℝ (Fin d)) :
    unitPeriodicExtend f x = f (WithLp.toLp 2 (fun i ↦ Int.fract (x i))) := rfl

theorem isZPeriodic_unitPeriodicExtend : IsZPeriodic (unitPeriodicExtend f) := fun _ _ ↦ by
  simp only [unitPeriodicExtend, PiLp.add_apply, Int.fract_add_intCast]

lemma unitPeriodicExtend_eq_of_mem_unitCubeIco {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCubeIco d) :
    unitPeriodicExtend f x = f x := by
  rw [unitPeriodicExtend]; congr 1; ext i; exact Int.fract_eq_self.mpr (hx i)

lemma unitPeriodicExtend_ae_eq_restrict_unitCubeIcc :
    unitPeriodicExtend f =ᵐ[volume.restrict (unitCubeIcc d)] f := by
  rw [← volume_restrict_unitCubeIco_eq]
  exact ae_restrict_of_forall_mem (measurableSet_unitCubeIco d)
    fun _ hx ↦ unitPeriodicExtend_eq_of_mem_unitCubeIco f hx
end PeriodicExtend
end PeriodizationAndExtension

/-! ### 5. Density of Smooth $\mathbb{Z}^d$-Periodic Functions in $L^r(Q)$ and Weak Transfer -/

section SmoothPeriodicDensityAndWeakTransfer
variable {d : ℕ}
section SmoothPeriodicDensity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : ℝ≥0∞} [Fact (1 ≤ r)]
/-- **Density of $C^\infty$ $\mathbb{Z}^d$-periodic functions in $L^r(Q)$ ($1 \le r < \infty$).** -/
theorem exists_contDiff_isZPeriodic_eLpNorm_sub_lt (hr : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f r (volume.restrict (unitCubeIcc d)))
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : EuclideanSpace ℝ (Fin d) → E,
      ContDiff ℝ ∞ g ∧ IsZPeriodic g ∧ eLpNorm (f - g) r (volume.restrict (unitCubeIcc d)) < δ := by
  let F : EuclideanSpace ℝ (Fin d) → E := unitPeriodicExtend f
  have hF_per : IsZPeriodic F := isZPeriodic_unitPeriodicExtend f
  have hF_ae : F =ᵐ[volume.restrict (unitCubeIcc d)] f :=
    unitPeriodicExtend_ae_eq_restrict_unitCubeIcc f
  have hF_Lp : MemLp F r (volume.restrict (unitCubeIcc d)) := hf.ae_eq hF_ae.symm
  let B : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, y i ∈ Set.Icc (-1 : ℝ) 2}
  have hB : IsCompact B := isCompact_euclideanBox d (-1) 2
  have hFB_Lp : MemLp (B.indicator F) r volume :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).mpr
      (hF_per.memLp_of_isBounded hF_Lp hB.isBounded)
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  obtain ⟨n, hn⟩ := ((TauCeti.tendsto_eLpNorm_normed_convolution_sub (phi := φ) hr
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by dsimp [φ]; push_cast; ring) hFB_Lp).eventually (Iio_mem_nhds hδ)).exists
  let g : EuclideanSpace ℝ (Fin d) → E :=
    (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F
  have hg_eq : ∀ x ∈ unitCubeIcc d,
      g x = ((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B.indicator F) x := by
    intro x hx; simp only [g, convolution_def, ContinuousLinearMap.lsmul_apply]; congr 1 with t
    by_cases ht : (φ n).normed volume t = 0
    · simp [ht]
    · have htnorm : ‖t‖ ≤ 1 := (mem_ball_zero_iff.mp (by
        rwa [← (φ n).support_normed_eq (μ := volume)])).le.trans
        (by change 1 / ((n : ℝ) + 2) ≤ 1; rw [div_le_one (by positivity)]; linarith)
      refine congrArg _ (Set.indicator_of_mem (fun i ↦ ?_) F).symm
      have hti := abs_le.mp ((PiLp.norm_apply_le t i).trans htnorm)
      exact ⟨by simp only [PiLp.sub_apply]; linarith [(hx i).1, hti.2],
             by simp only [PiLp.sub_apply]; linarith [(hx i).2, hti.1]⟩
  have hsub_ae : f - g =ᵐ[volume.restrict (unitCubeIcc d)]
      -((φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] B.indicator F -
        B.indicator F) := by
    filter_upwards [hF_ae, ae_restrict_mem (measurableSet_unitCubeIcc d)] with x hFx hxQ
    have hxB : x ∈ B := fun i ↦ ⟨by linarith [(hxQ i).1], by linarith [(hxQ i).2]⟩
    simp only [Pi.sub_apply, Pi.neg_apply, neg_sub, Set.indicator_of_mem hxB, ← hg_eq x hxQ, hFx]
  refine ⟨g, (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed
    (hF_per.locallyIntegrable_of_integrableOn_unitCube
      (memLp_one_iff_integrable.mp (hF_Lp.mono_exponent Fact.out))),
    hF_per.convolution_right _ volume _, ?_⟩
  rw [eLpNorm_congr_ae hsub_ae, eLpNorm_neg]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hn

/-- Real-norm form of $L^r(Q)$ density of smooth $\mathbb{Z}^d$-periodic functions. -/
theorem exists_contDiff_isZPeriodic_eLpNorm_toReal_sub_lt (hr : r ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f r (volume.restrict (unitCubeIcc d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ ∞ g ∧ IsZPeriodic g ∧
      (eLpNorm (f - g) r (volume.restrict (unitCubeIcc d))).toReal < ε := by
  obtain ⟨g, hcd, hper, hlt⟩ :=
    exists_contDiff_isZPeriodic_eLpNorm_sub_lt hr hf (ENNReal.ofReal_pos.mpr hε)
  exact ⟨g, hcd, hper, ENNReal.toReal_lt_of_lt_ofReal hlt⟩
end SmoothPeriodicDensity

section WeakTransfer
variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p p' : ℝ≥0∞} [hpq : p.HolderConjugate p']
private lemma integral_unitCube_inner_sub_right {v w₁ w₂ : EuclideanSpace ℝ (Fin d) → E}
    (hv : MemLp v p (volume.restrict (unitCubeIcc d)))
    (hw₁ : MemLp w₁ p' (volume.restrict (unitCubeIcc d)))
    (hw₂ : MemLp w₂ p' (volume.restrict (unitCubeIcc d))) :
    (∫ x in unitCubeIcc d, ⟪v x, w₁ x⟫_ℝ) - (∫ x in unitCubeIcc d, ⟪v x, w₂ x⟫_ℝ) =
      ∫ x in unitCubeIcc d, ⟪v x, (w₁ - w₂) x⟫_ℝ := by
  have hint : ∀ {w : EuclideanSpace ℝ (Fin d) → E}, MemLp w p' (volume.restrict (unitCubeIcc d)) →
      Integrable (fun x ↦ ⟪v x, w x⟫_ℝ) (volume.restrict (unitCubeIcc d)) := fun {w} hw ↦
    Integrable.mono' (MemLp.integrable_mul (p := p) (q := p') hv.norm hw.norm)
      (hv.aestronglyMeasurable.inner hw.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (v x) (w x))
  rw [← integral_sub (hint hw₁) (hint hw₂)]; congr 1 with x; rw [Pi.sub_apply, inner_sub_right]

private lemma norm_integral_inner_le_toReal {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {v w : EuclideanSpace ℝ (Fin d) → E} (hv : eLpNorm v p μ ≠ ⊤) (hw : eLpNorm w p' μ ≠ ⊤) :
    ‖∫ x, ⟪v x, w x⟫_ℝ ∂μ‖ ≤ (eLpNorm v p μ).toReal * (eLpNorm w p' μ).toReal := by
  have h := TauCeti.enorm_integral_inner_le (𝕜 := ℝ) (μ := μ) (p := p) (q := p') (u := v) (v := w)
  simpa [ENNReal.toReal_mul, toReal_eNorm] using ENNReal.toReal_mono (ENNReal.mul_ne_top hv hw) h
section
variable [CompleteSpace E] {u : ι → EuclideanSpace ℝ (Fin d) → E}
  {u₀ : EuclideanSpace ℝ (Fin d) → E} {M : ℝ≥0} (hp1 : 1 < p)
  (hu_mem : ∀ᶠ i in l, MemLp (u i) p (volume.restrict (unitCubeIcc d)))
  (hu_bd : ∀ᶠ i in l, eLpNorm (u i) p (volume.restrict (unitCubeIcc d)) ≤ M)
  (hu₀ : MemLp u₀ p (volume.restrict (unitCubeIcc d)))
include hpq hp1 hu_mem hu_bd hu₀
/-- **Weak convergence transfer** from $C^\infty$ $\mathbb{Z}^d$-periodic tests to $L^{p'}(Q)$. -/
theorem tendsto_integral_unitCube_inner_of_contDiff_isZPeriodic
    (htest : ∀ φ : EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ ∞ φ → IsZPeriodic φ →
      Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, φ x⟫_ℝ) l
        (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, φ x⟫_ℝ)))
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hψ : MemLp ψ p' (volume.restrict (unitCubeIcc d))) :
    Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, ψ x⟫_ℝ) l
      (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, ψ x⟫_ℝ)) := by
  have hp'_ne_top : p' ≠ ⊤ := fun htop ↦ hp1.ne' (by
    have h1 := hpq.inv_add_inv_eq_one; rw [htop] at h1; simpa using h1)
  have : Fact (1 ≤ p') := ⟨hpq.symm.one_le⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  set μQ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (unitCubeIcc d)
  set K : ℝ := (M : ℝ) + (eLpNorm u₀ p μQ).toReal + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨φ, hφ_cd, hφ_per, hφ_close⟩ := exists_contDiff_isZPeriodic_eLpNorm_sub_lt hp'_ne_top hψ
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / (3 * K)))
  have hφ_Lp : MemLp φ p' μQ := MemLp.of_bound hφ_cd.continuous.aestronglyMeasurable
    (sSup (Set.image (fun x ↦ ‖φ x‖) (unitCubeIcc d)))
    (ae_restrict_of_forall_mem (measurableSet_unitCubeIcc d) fun x hx ↦
      le_csSup ((isCompact_unitCubeIcc d).image hφ_cd.continuous.norm).bddAbove ⟨x, hx, rfl⟩)
  filter_upwards [hu_mem, hu_bd, Metric.tendsto_nhds.mp (htest φ hφ_cd hφ_per) (ε / 3)
    (by positivity)] with i hi_mem hi_bd hi_φ
  let I (v w : EuclideanSpace ℝ (Fin d) → E) : ℝ := ∫ x in unitCubeIcc d, ⟪v x, w x⟫_ℝ
  have hbd : ∀ {v : EuclideanSpace ℝ (Fin d) → E}, MemLp v p μQ →
      (eLpNorm v p μQ).toReal ≤ K → |I v (ψ - φ)| < ε / 3 := fun {v} hv hle ↦ by
    rw [← Real.norm_eq_abs]
    exact ((norm_integral_inner_le_toReal hv.eLpNorm_lt_top.ne
        (hψ.sub hφ_Lp).eLpNorm_lt_top.ne).trans
      (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg)).trans_lt
      (by simpa [show K * (ε / (3 * K)) = ε / 3 by field_simp] using
        mul_lt_mul_of_pos_left (ENNReal.toReal_lt_of_lt_ofReal hφ_close) hK_pos)
  have hbd_i := hbd hi_mem (by
    have hm : (eLpNorm (u i) p μQ).toReal ≤ (M : ℝ) := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hi_bd
    dsimp [K]; linarith [ENNReal.toReal_nonneg (a := eLpNorm u₀ p μQ)])
  have hbd_0 := hbd hu₀ (by dsimp [K]; linarith [M.coe_nonneg])
  change |I (u i) φ - I u₀ φ| < ε / 3 at hi_φ; change |I (u i) ψ - I u₀ ψ| < ε
  rw [show I (u i) ψ - I u₀ ψ = I (u i) (ψ - φ) + (I (u i) φ - I u₀ φ) - I u₀ (ψ - φ) by
    dsimp only [I]; rw [← integral_unitCube_inner_sub_right hi_mem hψ hφ_Lp,
      ← integral_unitCube_inner_sub_right hu₀ hψ hφ_Lp]; ring]
  linarith [abs_sub (I (u i) (ψ - φ) + (I (u i) φ - I u₀ φ)) (I u₀ (ψ - φ)),
    abs_add_le (I (u i) (ψ - φ)) (I (u i) φ - I u₀ φ)]

/-- Weak convergence transfer from $C^1$ $\mathbb{Z}^d$-periodic test functions to $L^{p'}(Q)$. -/
theorem tendsto_integral_unitCube_inner_of_contDiff_one_isZPeriodic
    (htest : ∀ φ : EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ 1 φ → IsZPeriodic φ →
      Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, φ x⟫_ℝ) l
        (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, φ x⟫_ℝ)))
    {ψ : EuclideanSpace ℝ (Fin d) → E} (hψ : MemLp ψ p' (volume.restrict (unitCubeIcc d))) :
    Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, ψ x⟫_ℝ) l
      (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, ψ x⟫_ℝ)) :=
  tendsto_integral_unitCube_inner_of_contDiff_isZPeriodic hp1 hu_mem hu_bd hu₀
    (fun φ hφ hper ↦ htest φ (hφ.of_le (by simp)) hper) hψ

/-- **Weak–strong pairing convergence on $Q = [0, 1]^d$**: weak convergence against smooth
$\mathbb{Z}^d$-periodic tests with uniform $L^p(Q)$ bound plus strong $L^{p'}(Q)$ convergence. -/
theorem tendsto_integral_unitCube_inner_weak_strong
    (htest : ∀ φ : EuclideanSpace ℝ (Fin d) → E, ContDiff ℝ ∞ φ → IsZPeriodic φ →
      Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, φ x⟫_ℝ) l
        (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, φ x⟫_ℝ)))
    {ψSeq : ι → EuclideanSpace ℝ (Fin d) → E} {ψ : EuclideanSpace ℝ (Fin d) → E}
    (hψ_mem : ∀ᶠ i in l, MemLp (ψSeq i) p' (volume.restrict (unitCubeIcc d)))
    (hψ : MemLp ψ p' (volume.restrict (unitCubeIcc d)))
    (hψ_lim : Tendsto (fun i ↦ eLpNorm (ψSeq i - ψ) p' (volume.restrict (unitCubeIcc d)))
      l (nhds 0)) :
    Tendsto (fun i ↦ ∫ x in unitCubeIcc d, ⟪u i x, ψSeq i x⟫_ℝ) l
      (nhds (∫ x in unitCubeIcc d, ⟪u₀ x, ψ x⟫_ℝ)) := by
  have hweak :=
    tendsto_integral_unitCube_inner_of_contDiff_isZPeriodic hp1 hu_mem hu_bd hu₀ htest hψ
  have hdiff : Tendsto
      (fun i ↦ (∫ x in unitCubeIcc d, ⟪u i x, ψSeq i x⟫_ℝ) - ∫ x in unitCubeIcc d, ⟪u i x, ψ x⟫_ℝ)
      l (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hψ_lim).const_mul
        (M : ℝ))
    filter_upwards [hu_mem, hu_bd, hψ_mem] with i hi_mem hi_bd hi_ψ
    rw [integral_unitCube_inner_sub_right hi_mem hi_ψ hψ]
    exact (norm_integral_inner_le_toReal hi_mem.eLpNorm_lt_top.ne
      (hi_ψ.sub hψ).eLpNorm_lt_top.ne).trans
      (mul_le_mul_of_nonneg_right (by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hi_bd)
        ENNReal.toReal_nonneg)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hweak
end
end WeakTransfer
end SmoothPeriodicDensityAndWeakTransfer

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
/-- Positive witness: $\sin(2\pi x_0)$ is smooth, $\mathbb{Z}^{d+1}$-periodic, nonconstant. -/
theorem exists_contDiff_isZPeriodic_nonconst (d : ℕ) :
    ∃ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ, ContDiff ℝ ∞ u ∧ IsZPeriodic u ∧
      u 0 ≠ u (EuclideanSpace.single 0 (1 / 4 : ℝ)) ∧
      ∫ x in unitCubeIcc (d + 1), fderiv ℝ u x (EuclideanSpace.single 0 1) = 0 := by
  let u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ Real.sin (2 * Real.pi * x 0)
  have hcd : ContDiff ℝ ∞ u := Real.contDiff_sin.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).contDiff)
  have hper : IsZPeriodic u := fun x k ↦ by
    simp only [u, PiLp.add_apply, mul_add]
    rw [show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℤ) * (2 * Real.pi) by ring]
    exact Real.sin_add_int_mul_two_pi (2 * Real.pi * x 0) (k 0)
  refine ⟨u, hcd, hper, ?_, integral_unitCube_fderiv_single_eq_zero (hcd.of_le (by simp)) hper 0⟩
  simp only [u, PiLp.zero_apply, mul_zero, Real.sin_zero, EuclideanSpace.single, PiLp.ofLp_single,
    Pi.single_eq_same]
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num

/-- Sharpness witness: $u(x) = x_0$ fails periodicity and has $\int_Q \partial_0 u = 1$. -/
theorem exists_contDiff_not_isZPeriodic_integral_fderiv_ne_zero (d : ℕ) :
    ∃ u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ, ContDiff ℝ ∞ u ∧ ¬ IsZPeriodic u ∧
      ∫ x in unitCubeIcc (d + 1), fderiv ℝ u x (EuclideanSpace.single 0 1) = 1 := by
  let u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x ↦ x 0
  have hfd : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      fderiv ℝ u x (EuclideanSpace.single 0 1) = 1 := fun x ↦ by
    have : fderiv ℝ u x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt.fderiv
    rw [this]; simp [EuclideanSpace.single]
  refine ⟨u, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).contDiff, fun hper ↦ by
    have h1 := hper 0 (Pi.single 0 1); simp [u] at h1, ?_⟩
  simp_rw [hfd]; simp [Measure.real]
end Witnesses
end MeasureTheory
