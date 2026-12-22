module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta

import PaperLib.MeasureTheory.Integral.OrthantSpherical.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Euler Spherical Coordinates on $\mathbb{R}^d$ and Radial Beta Integrals

This module defines standard Euler hyperspherical coordinates on `EuclideanSpace ℝ (Fin d)` for
$d \ge 2$, establishes the unit-sphere norm identity, Jacobian bounds, Lebesgue (`lintegral`) and
Bochner (`integral`) change-of-variables formulas over the angular box
$\Pi^{d-1} = [0, \pi]^{d-2} \times [0, 2\pi]$ and radial half-line $(0, \infty)$, and evaluates
the radial Beta integral $\int_0^\infty \rho^{\alpha - 1} (1 - c \rho^\gamma)_+^{\beta - 1}\,d\rho$.

## Main declarations

* `MeasureTheory.sphericalBox`: the angular domain $[0, \pi]^{d-2} \times [0, 2\pi]$ inside
  `Fin (d - 1) → ℝ`.
* `MeasureTheory.sphericalDir`, `MeasureTheory.sphericalDir_norm_sq`,
  `MeasureTheory.norm_sphericalDir`: the unit direction vector on $S^{d-1} \subset \mathbb{R}^d$
  and proof that it has Euclidean norm $1$.
* `MeasureTheory.sphericalCoord`: the spherical coordinate map `(ρ, ω) ↦ ρ • sphericalDir d ω`.
* `MeasureTheory.sphericalJacobian`, `MeasureTheory.sphericalJacobian_nonneg`,
  `MeasureTheory.sphericalJacobian_le_one`: the angular Jacobian factor
  $\prod_{k=0}^{d-3} \sin^{d-2-k}(\omega_k)$ and its bounds in $[0, 1]$.
* `MeasureTheory.lintegral_eq_spherical`, `MeasureTheory.integral_eq_spherical`: Lebesgue and
  Bochner spherical change-of-variables formulas on `EuclideanSpace ℝ (Fin d)` for $d \ge 2$.
* `MeasureTheory.integral_rpow_mul_one_sub_rpow_Ioo`,
  `MeasureTheory.integral_rpow_mul_one_sub_rpow_posPart`,
  `MeasureTheory.lintegral_rpow_mul_one_sub_rpow_posPart`: one-dimensional radial Beta integral
  formulas in interval, Bochner, and `ENNReal` forms.

## References

* Konstantin Yu. Osipenko, *Recovery of differential operators from a noisy Fourier transform*,
  arXiv:2404.03917 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal Real Topology
open Set Real

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Angular Box, Unit Direction, Spherical Map, and Jacobian -/

/-- The Euler angular box $\Pi^{d-1} = [0, \pi]^{d-2} \times [0, 2\pi]$ inside `Fin (d - 1) → ℝ`.
For $d \ge 2$, the first $d - 2$ polar angles lie in $[0, \pi]$ and the final azimuthal angle lies
in $[0, 2\pi]$. -/
@[expose] def sphericalBox (d : ℕ) : Set (Fin (d - 1) → ℝ) :=
  {ω | ∀ k : Fin (d - 1),
    if k.val + 1 < d - 1 then ω k ∈ Set.Icc 0 Real.pi else ω k ∈ Set.Icc 0 (2 * Real.pi)}

theorem sphericalBox_def (d : ℕ) :
    sphericalBox d =
      {ω | ∀ k : Fin (d - 1),
        if k.val + 1 < d - 1 then ω k ∈ Set.Icc 0 Real.pi else ω k ∈ Set.Icc 0 (2 * Real.pi)} :=
  rfl

@[simp]
theorem mem_sphericalBox {d : ℕ} {ω : Fin (d - 1) → ℝ} :
    ω ∈ sphericalBox d ↔
      ∀ k : Fin (d - 1),
        if k.val + 1 < d - 1 then ω k ∈ Set.Icc 0 Real.pi else ω k ∈ Set.Icc 0 (2 * Real.pi) :=
  Iff.rfl

theorem measurableSet_sphericalBox (d : ℕ) : MeasurableSet (sphericalBox d) := by
  have heq : sphericalBox d = ⋂ k : Fin (d - 1),
      {ω : Fin (d - 1) → ℝ |
        if k.val + 1 < d - 1 then ω k ∈ Set.Icc 0 Real.pi else ω k ∈ Set.Icc 0 (2 * Real.pi)} := by
    ext ω; simp [sphericalBox]
  rw [heq]; refine MeasurableSet.iInter fun k ↦ ?_
  by_cases hk : k.val + 1 < d - 1 <;>
    simp only [hk, ↓reduceIte] <;> exact measurableSet_Icc.preimage (measurable_pi_apply k)

/-- The unit direction vector in `EuclideanSpace ℝ (Fin d)` parametrized by Euler angles
`ω : Fin (d - 1) → ℝ`:
* for $j = 0$, $\cos(\omega_0)$;
* for $0 < j < d - 1$, $(\prod_{i < j} \sin(\omega_i)) \cos(\omega_j)$;
* for $j = d - 1$, $\prod_{i < d - 1} \sin(\omega_i)$. -/
def sphericalDir (d : ℕ) (ω : Fin (d - 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if hj : j.val + 1 < d then
      (∏ i ∈ Finset.Iio (⟨j.val, by omega⟩ : Fin (d - 1)), Real.sin (ω i)) *
        Real.cos (ω ⟨j.val, by omega⟩)
    else
      ∏ i : Fin (d - 1), Real.sin (ω i)

theorem sphericalDir_def (d : ℕ) (ω : Fin (d - 1) → ℝ) :
    sphericalDir d ω =
      WithLp.toLp 2 fun j : Fin d ↦
        if hj : j.val + 1 < d then
          (∏ i ∈ Finset.Iio (⟨j.val, by omega⟩ : Fin (d - 1)), Real.sin (ω i)) *
            Real.cos (ω ⟨j.val, by omega⟩)
        else
          ∏ i : Fin (d - 1), Real.sin (ω i) := by
  simp only [sphericalDir]

@[simp]
theorem sphericalDir_apply_of_lt {d : ℕ} (ω : Fin (d - 1) → ℝ) {j : Fin d} (hj : j.val + 1 < d) :
    sphericalDir d ω j =
      (∏ i ∈ Finset.Iio (⟨j.val, by omega⟩ : Fin (d - 1)), Real.sin (ω i)) *
        Real.cos (ω ⟨j.val, by omega⟩) := by
  simp [sphericalDir, hj]

@[simp]
theorem sphericalDir_apply_last {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) :
    sphericalDir d ω ⟨d - 1, by omega⟩ = ∏ i : Fin (d - 1), Real.sin (ω i) := by
  have hnot : ¬ ((d - 1) + 1 < d) := by omega
  simp [sphericalDir, hnot]

@[simp]
theorem sphericalDir_zero {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) :
    sphericalDir d ω ⟨0, by omega⟩ = Real.cos (ω ⟨0, by omega⟩) := by
  have hlt : 0 + 1 < d := by omega
  have hempty : Finset.Iio (⟨0, by omega⟩ : Fin (d - 1)) = ∅ := by ext i; simp [Fin.lt_def]
  simp [sphericalDir, hlt, hempty]

private lemma sphericalDir_succ_succ (m : ℕ) (ω : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    sphericalDir (m + 2) ω k.succ =
      Real.sin (ω 0) * sphericalDir (m + 1) (Fin.tail ω) k := by
  by_cases hk : k.val + 1 < m + 1
  · have hks : k.succ.val + 1 < m + 2 := by simp; omega
    rw [sphericalDir_apply_of_lt (d := m + 2) ω (j := k.succ) hks,
      sphericalDir_apply_of_lt (d := m + 1) (Fin.tail ω) (j := k) hk]
    have hprod :
        ∏ i ∈ Finset.Iio (⟨k.succ.val, by omega⟩ : Fin (m + 2 - 1)), Real.sin (ω i) =
          Real.sin (ω 0) *
            ∏ i ∈ Finset.Iio (⟨k.val, by omega⟩ : Fin (m + 1 - 1)), Real.sin (Fin.tail ω i) := by
      let z0 : Fin (m + 2 - 1) := ⟨0, by omega⟩
      have hmem0 : z0 ∈ Finset.Iio (⟨k.succ.val, by omega⟩ : Fin (m + 2 - 1)) := by
        simp [z0, Fin.lt_def]
      rw [← Finset.mul_prod_erase _ _ hmem0]; congr 1; symm
      refine Finset.prod_bij (fun i _ ↦ i.succ) ?_ (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_
        (fun _ _ ↦ rfl)
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_Iio, Fin.lt_def, Fin.val_succ, ne_eq,
          Fin.ext_iff, z0] at hi ⊢; omega
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_Iio, Fin.lt_def, z0] at hi
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi.1
        exact ⟨r, by simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_succ] at hi ⊢; omega, rfl⟩
    have hcos : Real.cos (ω ⟨k.succ.val, by omega⟩) =
        Real.cos (Fin.tail ω ⟨k.val, by omega⟩) := by congr 1
    rw [hprod, hcos]; ring
  · have hnot1 : ¬ (k.succ.val + 1 < m + 2) := by simp; omega
    have hnot2 : ¬ (k.val + 1 < m + 1) := hk
    change (if hj : k.succ.val + 1 < m + 2 then _ else _) =
      Real.sin (ω 0) * (if hj : k.val + 1 < m + 1 then _ else _)
    simp only [hnot1, hnot2, ↓reduceDIte, Fin.tail]
    exact Fin.prod_univ_succ fun i ↦ Real.sin (ω i)

private lemma sphericalDir_norm_sq_aux :
    ∀ (m : ℕ) (ω : Fin m → ℝ), ∑ j : Fin (m + 1), (sphericalDir (m + 1) ω j) ^ 2 = 1
  | 0, ω => by rw [Fin.sum_univ_one]; simp [sphericalDir]
  | m + 1, ω => by
      have h0 : sphericalDir (m + 2) ω 0 = Real.cos (ω 0) :=
        sphericalDir_zero (d := m + 2) (by omega) ω
      rw [Fin.sum_univ_succ, h0]
      simp_rw [sphericalDir_succ_succ m ω, mul_pow, ← Finset.mul_sum]
      rw [sphericalDir_norm_sq_aux m (Fin.tail ω), mul_one, add_comm]
      exact Real.sin_sq_add_cos_sq (ω 0)

/-- The coordinates of `sphericalDir d ω` have sum of squares equal to `1` for every `d ≥ 2`. -/
theorem sphericalDir_norm_sq {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) :
    ∑ j : Fin d, (sphericalDir d ω j) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simpa using sphericalDir_norm_sq_aux m ω

/-- For `d ≥ 2` and any angular tuple `ω`, `sphericalDir d ω` has Euclidean norm `1`. -/
theorem norm_sphericalDir {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) :
    ‖sphericalDir d ω‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [sphericalDir_norm_sq hd ω, Real.sqrt_one]

/-- The spherical coordinate map `(ρ, ω) ↦ ρ • sphericalDir d ω` into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def sphericalCoord (d : ℕ) (ρ : ℝ) (ω : Fin (d - 1) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  ρ • sphericalDir d ω

theorem sphericalCoord_def (d : ℕ) (ρ : ℝ) (ω : Fin (d - 1) → ℝ) :
    sphericalCoord d ρ ω = ρ • sphericalDir d ω :=
  rfl

@[simp]
theorem sphericalCoord_apply (d : ℕ) (ρ : ℝ) (ω : Fin (d - 1) → ℝ) (j : Fin d) :
    sphericalCoord d ρ ω j = ρ * sphericalDir d ω j :=
  rfl

theorem norm_sphericalCoord {d : ℕ} (hd : 2 ≤ d) (ρ : ℝ) (ω : Fin (d - 1) → ℝ) :
    ‖sphericalCoord d ρ ω‖ = |ρ| := by
  rw [sphericalCoord_def, norm_smul, norm_sphericalDir hd ω, Real.norm_eq_abs, mul_one]

/-- The angular spherical Jacobian factor
`∏ k : Fin (d - 2), (Real.sin (ω ⟨k.1, _⟩)) ^ (d - 2 - k.1)`. -/
@[expose] def sphericalJacobian (d : ℕ) (ω : Fin (d - 1) → ℝ) : ℝ :=
  ∏ k : Fin (d - 2), (Real.sin (ω ⟨k.val, by omega⟩)) ^ (d - 2 - k.val)

theorem sphericalJacobian_def (d : ℕ) (ω : Fin (d - 1) → ℝ) :
    sphericalJacobian d ω =
      ∏ k : Fin (d - 2), (Real.sin (ω ⟨k.val, by omega⟩)) ^ (d - 2 - k.val) :=
  rfl

private lemma sin_angle_mem_Icc {d : ℕ} (hd : 2 ≤ d) {ω : Fin (d - 1) → ℝ}
    (hω : ω ∈ sphericalBox d) (k : Fin (d - 2)) :
    0 ≤ Real.sin (ω ⟨k.val, by omega⟩) ∧ Real.sin (ω ⟨k.val, by omega⟩) ≤ 1 := by
  have hk : (⟨k.val, by omega⟩ : Fin (d - 1)).val + 1 < d - 1 := by have : 2 ≤ d := hd; simp; omega
  have hmem := hω ⟨k.val, by omega⟩
  simp only [hk, ↓reduceIte, Set.mem_Icc] at hmem
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2, Real.sin_le_one _⟩

/-- On `sphericalBox d` (`d ≥ 2`), the angular spherical Jacobian is nonnegative. -/
theorem sphericalJacobian_nonneg {d : ℕ} (hd : 2 ≤ d) {ω : Fin (d - 1) → ℝ}
    (hω : ω ∈ sphericalBox d) : 0 ≤ sphericalJacobian d ω := by
  rw [sphericalJacobian_def]
  exact Finset.prod_nonneg fun k _ ↦ pow_nonneg (sin_angle_mem_Icc hd hω k).1 _

/-- On `sphericalBox d` (`d ≥ 2`), the angular spherical Jacobian is at most `1`. -/
theorem sphericalJacobian_le_one {d : ℕ} (hd : 2 ≤ d) {ω : Fin (d - 1) → ℝ}
    (hω : ω ∈ sphericalBox d) : sphericalJacobian d ω ≤ 1 := by
  rw [sphericalJacobian_def]
  refine (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
    (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (mul_one 1)⟩)
    ⟨zero_le_one, le_rfl⟩ fun k _ ↦ ?_).2
  obtain ⟨h0, h1⟩ := sin_angle_mem_Icc hd hω k
  exact ⟨pow_nonneg h0 _, pow_le_one₀ h0 h1⟩

private lemma continuous_sphericalDir (d : ℕ) : Continuous (sphericalDir d) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j.val + 1 < d <;> simp only [hj, ↓reduceDIte] <;> fun_prop

private lemma measurable_sphericalCoord_pair (d : ℕ) :
    Measurable (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalCoord d p.1 p.2) :=
  (continuous_fst.smul ((continuous_sphericalDir d).comp continuous_snd)).measurable

private def sphericalWeight (d : ℕ) (p : ℝ × (Fin (d - 1) → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (p.1 ^ (d - 1) * sphericalJacobian d p.2)

private lemma measurable_sphericalWeight (d : ℕ) : Measurable (sphericalWeight d) := by
  have hjac : Continuous (sphericalJacobian d) := by unfold sphericalJacobian; fun_prop
  exact ENNReal.measurable_ofReal.comp
    ((measurable_fst.pow_const _).mul (hjac.measurable.comp measurable_snd))

/-! ### Orthant Reflection and Angular Chart Helpers -/

private def signFlip (m : ℕ) (s : Fin m → Bool) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ if s j then x j else -x j

private lemma signFlip_involutive (m : ℕ) (s : Fin m → Bool) :
    Function.Involutive (signFlip m s) := by
  intro x; ext j; simp only [signFlip]; cases s j <;> simp

private lemma measurable_signFlip (m : ℕ) (s : Fin m → Bool) : Measurable (signFlip m s) :=
  measurable_pi_iff.mpr fun j ↦ by
    cases hs : s j <;> simp only [signFlip, hs, Bool.false_eq_true, ↓reduceIte]
    · exact (measurable_pi_apply j).neg
    · exact measurable_pi_apply j

private lemma measurePreserving_signFlip (m : ℕ) (s : Fin m → Bool) :
    MeasurePreserving (signFlip m s) volume volume := by
  have hpi := MeasureTheory.volume_preserving_pi
    (f := fun j : Fin m ↦ if s j then (id : ℝ → ℝ) else Neg.neg)
    (fun j ↦ by
      cases s j
      · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
      · simpa using MeasurePreserving.id (volume : Measure ℝ))
  convert hpi using 1; ext x j; simp only [signFlip]; cases s j <;> simp

private def signedOrthant (m : ℕ) (s : Fin m → Bool) : Set (Fin m → ℝ) :=
  {x | ∀ j, if s j then 0 < x j else x j < 0}

private lemma measurableSet_signedOrthant (m : ℕ) (s : Fin m → Bool) :
    MeasurableSet (signedOrthant m s) := by
  have heq : signedOrthant m s =
      ⋂ j : Fin m, {x : Fin m → ℝ | if s j then 0 < x j else x j < 0} := by
    ext x; simp [signedOrthant]
  rw [heq]; refine MeasurableSet.iInter fun j ↦ ?_
  cases hs : s j <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact measurableSet_Iio.preimage (measurable_pi_apply j)
  · exact measurableSet_Ioi.preimage (measurable_pi_apply j)

private lemma image_signFlip_posOrthant (m : ℕ) (s : Fin m → Bool) :
    signFlip m s '' posOrthant m = signedOrthant m s := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩ j; have hyj : 0 < y j := hy j; cases hs : s j <;> simp [signFlip, hs, hyj]
  · intro hx; refine ⟨signFlip m s x, fun j ↦ ?_, signFlip_involutive m s x⟩
    have hxj := hx j; cases hs : s j <;> simp_all [signFlip]

private lemma pairwiseDisjoint_signedOrthant (m : ℕ) :
    Pairwise (Function.onFun Disjoint (signedOrthant m)) := by
  intro s₁ s₂ hne; dsimp [Function.onFun]; rw [Set.disjoint_left]
  intro x hx₁ hx₂; apply hne; ext j; have h1 := hx₁ j; have h2 := hx₂ j
  cases hs₁ : s₁ j <;> cases hs₂ : s₂ j <;> simp_all <;> linarith

private lemma iUnion_signedOrthant (m : ℕ) :
    (⋃ s : Fin m → Bool, signedOrthant m s) = {x : Fin m → ℝ | ∀ j, x j ≠ 0} := by
  ext x; simp only [Set.mem_iUnion, signedOrthant, Set.mem_ofPred_eq]; constructor
  · rintro ⟨s, hs⟩ j; have hxj := hs j; cases hsj : s j <;> simp_all [ne_of_gt, ne_of_lt]
  · intro hx; refine ⟨fun j ↦ decide (0 < x j), fun j ↦ ?_⟩
    rcases lt_trichotomy (x j) 0 with hlt | heq | hgt
    · simp [hlt, hlt.not_gt]
    · exact absurd heq (hx j)
    · simp [hgt]

private lemma volume_coord_eq_zero (m : ℕ) (j : Fin m) (c : ℝ) :
    (volume : Measure (Fin m → ℝ)) {x | x j = c} = 0 := by
  have heq : ({x : Fin m → ℝ | x j = c}) =
      Set.univ.pi (Function.update (fun _ : Fin m ↦ (Set.univ : Set ℝ)) j {c}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hij : i = j
      · subst hij; simpa using h
      · simp [hij]
    · intro h; simpa using h j
  rw [heq]; change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma lintegral_finset_sum_le_top {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_eq_sum_posOrthant (m : ℕ) (g : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ x : Fin m → ℝ, g x = ∑ s : Fin m → Bool, ∫⁻ x in posOrthant m, g (signFlip m s x) := by
  have hae : ∀ᵐ x : Fin m → ℝ ∂volume, ∀ j, x j ≠ 0 :=
    ae_all_iff.mpr fun j ↦ ae_iff.mpr (by simpa using volume_coord_eq_zero m j 0)
  have huniv : ∫⁻ x : Fin m → ℝ, g x = ∫⁻ x in (⋃ s : Fin m → Bool, signedOrthant m s), g x := by
    rw [iUnion_signedOrthant, ← setLIntegral_univ]
    refine setLIntegral_congr ?_; filter_upwards [hae] with x hx; simp [hx]
  rw [huniv, lintegral_iUnion (measurableSet_signedOrthant m) (pairwiseDisjoint_signedOrthant m),
    tsum_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← image_signFlip_posOrthant m s]
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
    { toFun := signFlip m s, invFun := signFlip m s,
      left_inv := signFlip_involutive m s, right_inv := signFlip_involutive m s,
      measurable_toFun := measurable_signFlip m s, measurable_invFun := measurable_signFlip m s }
  have h1 := (measurePreserving_signFlip m s).setLIntegral_comp_preimage_emb e.measurableEmbedding
    g (signFlip m s '' posOrthant m)
  rw [Set.preimage_image_eq _ (signFlip_involutive m s).injective] at h1; exact h1.symm

private def chartCenter (n : ℕ) (s : Fin (n + 2) → Bool) (i : Fin (n + 1)) : ℝ :=
  if _ : i.val < n then Real.pi / 2
  else if s (Fin.last (n + 1)) then Real.pi / 2 else 3 * Real.pi / 2

private def chartSign (n : ℕ) (s : Fin (n + 2) → Bool) (i : Fin (n + 1)) : Bool :=
  if _ : i.val < n then s i.castSucc
  else if s (Fin.castSucc (Fin.last n)) then s (Fin.last (n + 1)) else !(s (Fin.last (n + 1)))

private def angleChart (n : ℕ) (s : Fin (n + 2) → Bool) (θ : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ if chartSign n s i then chartCenter n s i - θ i else chartCenter n s i + θ i

private def angleChartInv (n : ℕ) (s : Fin (n + 2) → Bool) (ω : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun i ↦ if chartSign n s i then chartCenter n s i - ω i else ω i - chartCenter n s i

private lemma angleChart_left_inv (n : ℕ) (s : Fin (n + 2) → Bool) :
    Function.LeftInverse (angleChartInv n s) (angleChart n s) := by
  intro θ; ext i; simp only [angleChartInv, angleChart]; cases chartSign n s i <;> simp

private lemma angleChart_right_inv (n : ℕ) (s : Fin (n + 2) → Bool) :
    Function.RightInverse (angleChartInv n s) (angleChart n s) := by
  intro ω; ext i; simp only [angleChartInv, angleChart]; cases chartSign n s i <;> simp

private lemma measurePreserving_angleChart (n : ℕ) (s : Fin (n + 2) → Bool) :
    MeasurePreserving (angleChart n s) volume volume := by
  have hpi := MeasureTheory.volume_preserving_pi
    (f := fun i ↦ if chartSign n s i then (chartCenter n s i - ·) else (chartCenter n s i + ·))
    (fun i ↦ by
      cases hs : chartSign n s i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact measurePreserving_add_left (volume : Measure ℝ) _
      · exact Measure.measurePreserving_sub_left (volume : Measure ℝ) _)
  convert hpi using 1; ext θ i; cases hs : chartSign n s i <;> simp [angleChart, hs]

private lemma sin_angleChart_castSucc (n : ℕ) (s : Fin (n + 2) → Bool) (θ : Fin (n + 1) → ℝ)
    (k : Fin n) : Real.sin (angleChart n s θ k.castSucc) = Real.cos (θ k.castSucc) := by
  have hk : k.castSucc.val < n := k.isLt
  simp only [angleChart, chartCenter, chartSign, hk, ↓reduceDIte]
  cases s k.castSucc.castSucc <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Real.sin_pi_div_two_sub, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private lemma cos_angleChart_castSucc (n : ℕ) (s : Fin (n + 2) → Bool) (θ : Fin (n + 1) → ℝ)
    (k : Fin n) : Real.cos (angleChart n s θ k.castSucc) =
      if s k.castSucc.castSucc then Real.sin (θ k.castSucc) else -Real.sin (θ k.castSucc) := by
  have hk : k.castSucc.val < n := k.isLt
  simp only [angleChart, chartCenter, chartSign, hk, ↓reduceDIte]
  cases s k.castSucc.castSucc <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Real.cos_pi_div_two_sub, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

private lemma sin_angleChart_last (n : ℕ) (s : Fin (n + 2) → Bool) (θ : Fin (n + 1) → ℝ) :
    Real.sin (angleChart n s θ (Fin.last n)) =
      if s (Fin.last (n + 1)) then Real.cos (θ (Fin.last n))
      else -Real.cos (θ (Fin.last n)) := by
  have hnot : ¬ (Fin.last n).val < n := by simp
  simp only [angleChart, chartCenter, chartSign, hnot, ↓reduceDIte]
  cases s (Fin.castSucc (Fin.last n)) <;> cases s (Fin.last (n + 1)) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h : 3 * Real.pi / 2 - θ (Fin.last n) = (Real.pi / 2 - θ (Fin.last n)) + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two_sub]
  · rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  · have h : 3 * Real.pi / 2 + θ (Fin.last n) = (Real.pi / 2 + θ (Fin.last n)) + Real.pi := by ring
    rw [h, Real.sin_add_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  · exact Real.sin_pi_div_two_sub _

private lemma cos_angleChart_last (n : ℕ) (s : Fin (n + 2) → Bool) (θ : Fin (n + 1) → ℝ) :
    Real.cos (angleChart n s θ (Fin.last n)) =
      if s (Fin.last n).castSucc then Real.sin (θ (Fin.last n))
      else -Real.sin (θ (Fin.last n)) := by
  have hnot : ¬ (Fin.last n).val < n := by simp
  simp only [angleChart, chartCenter, chartSign, hnot, ↓reduceDIte]
  cases s (Fin.castSucc (Fin.last n)) <;> cases s (Fin.last (n + 1)) <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  · have h : 3 * Real.pi / 2 - θ (Fin.last n) = (Real.pi / 2 - θ (Fin.last n)) + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  · rw [Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  · have h : 3 * Real.pi / 2 + θ (Fin.last n) = (Real.pi / 2 + θ (Fin.last n)) + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  · exact Real.cos_pi_div_two_sub _

private lemma sphericalCoord_angleChart (n : ℕ) (s : Fin (n + 2) → Bool) (ρ : ℝ)
    (θ : Fin (n + 1) → ℝ) :
    sphericalCoord (n + 2) ρ (angleChart n s θ) =
      WithLp.toLp 2 (signFlip (n + 2) s (orthantSpherical (n + 1) ρ θ)) := by
  ext j; simp only [sphericalCoord_apply, signFlip]
  by_cases hlast : j = Fin.last (n + 1)
  · rw [hlast]
    have hlast_eq : (Fin.last (n + 1) : Fin (n + 2)) = ⟨n + 2 - 1, by omega⟩ := rfl
    conv_lhs => rw [hlast_eq, sphericalDir_apply_last (d := n + 2) (by omega)]
    rw [orthantSpherical_last]
    have hfin : (∏ i : Fin (n + 2 - 1), Real.sin (angleChart n s θ i)) =
        ∏ i : Fin (n + 1), Real.sin (angleChart n s θ i) := rfl
    rw [hfin, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp_rw [sin_angleChart_castSucc n s θ]; rw [sin_angleChart_last]
    cases s (Fin.last (n + 1)) <;> simp
  · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
    have hm_lt : m.castSucc.val + 1 < n + 2 := by simp; omega
    rw [sphericalDir_apply_of_lt (d := n + 2) (angleChart n s θ) (j := m.castSucc) hm_lt,
      orthantSpherical_castSucc]
    have hidx : (⟨m.castSucc.val, by omega⟩ : Fin (n + 2 - 1)) = m := by ext; rfl
    rw [hidx]
    have hprod : ∏ i ∈ Finset.Iio m, Real.sin (angleChart n s θ i) =
        ∏ i ∈ Finset.Iio m, Real.cos (θ i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Iio, Fin.lt_def] at hi
      exact sin_angleChart_castSucc n s θ ⟨i.val, lt_of_lt_of_le hi (Nat.le_of_lt_succ m.isLt)⟩
    change ρ * ((∏ i ∈ Finset.Iio m, Real.sin (angleChart n s θ i)) *
      Real.cos (angleChart n s θ m)) = _
    rw [hprod]
    by_cases hmn : m = Fin.last n
    · rw [hmn, cos_angleChart_last]; cases s (Fin.last n).castSucc <;> simp <;> ring
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hmn
      rw [cos_angleChart_castSucc]; cases s k.castSucc.castSucc <;> simp <;> ring

private lemma orthantSphericalJacobian_eq_sphericalJacobian :
    ∀ (n : ℕ) (s : Fin (n + 2) → Bool) (ρ : ℝ) (θ : Fin (n + 1) → ℝ),
      orthantSphericalJacobian (n + 1) ρ θ =
        ρ ^ (n + 1) * sphericalJacobian (n + 2) (angleChart n s θ)
  | 0, s, ρ, θ => by
      rw [orthantSphericalJacobian_succ, orthantSphericalJacobian_zero, mul_one, pow_one]
      simp [sphericalJacobian]
  | n + 1, s, ρ, θ => by
      rw [orthantSphericalJacobian_succ]
      let s' : Fin (n + 2) → Bool := fun j ↦ s ⟨j.val + 1, by omega⟩
      have htail : angleChart n s' (Fin.tail θ) = Fin.tail (angleChart (n + 1) s θ) := by
        ext i; by_cases hi : i.val < n
        · have his : i.succ.val < n + 1 := Nat.succ_lt_succ hi
          simp only [angleChart, chartCenter, chartSign, hi, his, ↓reduceDIte, Fin.tail, s']; rfl
        · have hnot : ¬ (i.succ.val < n + 1) := by simp; omega
          simp only [angleChart, chartCenter, chartSign, hi, hnot, ↓reduceDIte, Fin.tail, s']; rfl
      rw [orthantSphericalJacobian_eq_sphericalJacobian n s' (ρ * Real.cos (θ 0)) (Fin.tail θ),
        htail, mul_pow, pow_succ]
      have hjac : sphericalJacobian (n + 1 + 2) (angleChart (n + 1) s θ) =
          Real.sin (angleChart (n + 1) s θ 0) ^ (n + 1) *
            sphericalJacobian (n + 2) (Fin.tail (angleChart (n + 1) s θ)) := by
        rw [sphericalJacobian_def, sphericalJacobian_def]
        have hfin : (∏ k : Fin (n + 1 + 2 - 2),
            Real.sin (angleChart (n + 1) s θ ⟨k.val, by omega⟩) ^ (n + 1 + 2 - 2 - k.val)) =
            ∏ k : Fin (n + 1), Real.sin (angleChart (n + 1) s θ k.castSucc) ^ (n + 1 - k.val) := rfl
        have hfin2 : (∏ k : Fin (n + 2 - 2),
            Real.sin (Fin.tail (angleChart (n + 1) s θ) ⟨k.val, by omega⟩) ^ (n + 2 - 2 - k.val)) =
            ∏ k : Fin n, Real.sin (angleChart (n + 1) s θ k.succ.castSucc) ^ (n - k.val) := rfl
        rw [hfin, hfin2, Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.val_zero, Nat.sub_zero, Fin.castSucc_succ, Fin.val_succ]
        congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hsub : n + 1 - (k.val + 1) = n - k.val := by omega
        rw [hsub]
      have h0eq : (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc := rfl
      rw [hjac, h0eq, sin_angleChart_castSucc (n + 1) s θ 0]; ring

private def chartCell (n : ℕ) (s : Fin (n + 2) → Bool) : Set (Fin (n + 1) → ℝ) :=
  angleChart n s '' orthantAngleBox (n + 1)

private def angleCell (n : ℕ) (s : Fin (n + 2) → Bool) (i : Fin (n + 1)) : Set ℝ :=
  if chartSign n s i then Set.Ioo (chartCenter n s i - Real.pi / 2) (chartCenter n s i)
  else Set.Ioo (chartCenter n s i) (chartCenter n s i + Real.pi / 2)

private lemma chartCell_eq_univ_pi (n : ℕ) (s : Fin (n + 2) → Bool) :
    chartCell n s = Set.univ.pi (angleCell n s) := by
  ext ω
  simp only [chartCell, Set.mem_image, mem_orthantAngleBox, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · rintro ⟨θ, hθ, rfl⟩ i; have hti := hθ i
    cases hs : chartSign n s i <;>
      simp only [angleChart, angleCell, hs, Bool.false_eq_true, ↓reduceIte] at hti ⊢ <;>
      rw [Set.mem_Ioo] at hti ⊢ <;> constructor <;> linarith
  · intro hω; refine ⟨angleChartInv n s ω, fun i ↦ ?_, angleChart_right_inv n s ω⟩
    have hωi := hω i
    cases hs : chartSign n s i <;>
      simp only [angleChartInv, angleCell, hs, Bool.false_eq_true, ↓reduceIte] at hωi ⊢ <;>
      rw [Set.mem_Ioo] at hωi ⊢ <;> constructor <;> linarith

private lemma measurableSet_chartCell (n : ℕ) (s : Fin (n + 2) → Bool) :
    MeasurableSet (chartCell n s) := by
  rw [chartCell_eq_univ_pi]; refine MeasurableSet.univ_pi fun i ↦ ?_
  cases chartSign n s i <;> simp [angleCell, measurableSet_Ioo]

private lemma chartCell_subset_sphericalBox (n : ℕ) (s : Fin (n + 2) → Bool) :
    chartCell n s ⊆ sphericalBox (n + 2) := by
  rw [chartCell_eq_univ_pi]; intro ω hω k; have hkω := hω k (Set.mem_univ k)
  by_cases hk : k.val < n
  · have hk1 : k.val + 1 < n + 2 - 1 := by omega
    simp only [hk1, ↓reduceIte, angleCell, chartCenter, hk, ↓reduceDIte] at hkω ⊢
    cases hs : chartSign n s k <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hkω <;>
      rw [Set.mem_Ioo] at hkω <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · have hk1 : ¬ (k.val + 1 < n + 2 - 1) := by omega
    simp only [hk1, ↓reduceIte, angleCell, chartCenter, hk, ↓reduceDIte] at hkω ⊢
    cases hs1 : s (Fin.last (n + 1)) <;> cases hs2 : chartSign n s k <;>
      simp only [hs1, hs2, Bool.false_eq_true, ↓reduceIte] at hkω <;>
      rw [Set.mem_Ioo] at hkω <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma pairwiseDisjoint_chartCell (n : ℕ) :
    Pairwise (Function.onFun Disjoint (chartCell n)) := by
  intro s₁ s₂ hne; dsimp [Function.onFun]
  rw [chartCell_eq_univ_pi, chartCell_eq_univ_pi, Set.disjoint_left]
  intro ω h₁ h₂; apply hne; ext j
  have hlast1 := h₁ (Fin.last n) (Set.mem_univ _)
  have hlast2 := h₂ (Fin.last n) (Set.mem_univ _)
  have hnot : ¬ (Fin.last n).val < n := by simp
  simp only [angleCell, chartCenter, chartSign, hnot, ↓reduceDIte] at hlast1 hlast2
  by_cases hj : j.val < n
  · obtain ⟨k, rfl⟩ : ∃ k : Fin n, k.castSucc.castSucc = j := ⟨⟨j.val, hj⟩, by ext; rfl⟩
    have hkj1 := h₁ k.castSucc (Set.mem_univ _)
    have hkj2 := h₂ k.castSucc (Set.mem_univ _)
    have hklt : k.castSucc.val < n := k.isLt
    simp only [angleCell, chartCenter, chartSign, hklt, ↓reduceDIte] at hkj1 hkj2
    cases hs₁ : s₁ k.castSucc.castSucc <;> cases hs₂ : s₂ k.castSucc.castSucc <;>
      simp only [hs₁, hs₂, Bool.false_eq_true, ↓reduceIte] at hkj1 hkj2 <;>
      rw [Set.mem_Ioo] at hkj1 hkj2 <;> linarith
  · have hj_eq : j = Fin.castSucc (Fin.last n) ∨ j = Fin.last (n + 1) := by
      rcases eq_or_ne j.val n with hjn | hjn
      · exact Or.inl (Fin.ext hjn)
      · exact Or.inr (Fin.ext (by simp; omega))
    generalize hb₁a : s₁ (Fin.castSucc (Fin.last n)) = b₁a at hlast1 hj_eq ⊢
    generalize hb₁b : s₁ (Fin.last (n + 1)) = b₁b at hlast1 hj_eq ⊢
    generalize hb₂a : s₂ (Fin.castSucc (Fin.last n)) = b₂a at hlast2 hj_eq ⊢
    generalize hb₂b : s₂ (Fin.last (n + 1)) = b₂b at hlast2 hj_eq ⊢
    cases b₁a <;> cases b₁b <;> cases b₂a <;> cases b₂b <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        Set.mem_Ioo] at hlast1 hlast2 <;>
      (rcases hj_eq with rfl | rfl <;> simp only [hb₁a, hb₁b, hb₂a, hb₂b]) <;> linarith

private lemma ae_mem_iUnion_chartCell (n : ℕ) :
    ∀ᵐ ω ∂volume.restrict (sphericalBox (n + 2)), ω ∈ ⋃ s : Fin (n + 2) → Bool, chartCell n s := by
  have hae_all : ∀ᵐ ω : Fin (n + 1) → ℝ ∂volume, ∀ i : Fin (n + 1),
      ω i ≠ 0 ∧ ω i ≠ Real.pi / 2 ∧ ω i ≠ Real.pi ∧
        ω i ≠ 3 * Real.pi / 2 ∧ ω i ≠ 2 * Real.pi := by
    rw [ae_all_iff]; intro i
    have havoid : ∀ c : ℝ, ∀ᵐ ω : Fin (n + 1) → ℝ ∂volume, ω i ≠ c := fun c ↦
      ae_iff.mpr (by simpa using volume_coord_eq_zero (n + 1) i c)
    exact (havoid 0).and ((havoid (Real.pi / 2)).and ((havoid Real.pi).and
      ((havoid (3 * Real.pi / 2)).and (havoid (2 * Real.pi)))))
  refine (ae_restrict_iff' (measurableSet_sphericalBox (n + 2))).mpr ?_
  filter_upwards [hae_all] with ω hω hbox
  let s : Fin (n + 2) → Bool := fun j ↦
    if _ : j.val < n then decide (ω ⟨j.val, by omega⟩ < Real.pi / 2)
    else if _ : j.val = n then
      decide (ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n))
    else decide (ω (Fin.last n) < Real.pi)
  refine Set.mem_iUnion.mpr ⟨s, ?_⟩
  rw [chartCell_eq_univ_pi]; intro i _
  obtain ⟨hne0, hne_pi2, hne_pi, hne_3pi2, hne_2pi⟩ := hω i
  have hbi := hbox i
  by_cases hi : i.val < n
  · have hi1 : i.val + 1 < n + 2 - 1 := by omega
    simp only [hi1, ↓reduceIte, Set.mem_Icc] at hbi
    have hilt : i.castSucc.val < n := hi
    dsimp only [angleCell, chartCenter, chartSign, s]
    simp only [hi, hilt, ↓reduceDIte]
    by_cases hlt : ω i < Real.pi / 2
    · have hlt' : ω ⟨i.castSucc.val, by omega⟩ < Real.pi / 2 := hlt
      simp only [hlt', decide_true, ↓reduceIte]
      rw [Set.mem_Ioo]; constructor <;> linarith [lt_of_le_of_ne hbi.1 (Ne.symm hne0)]
    · have hlt' : ¬ ω ⟨i.castSucc.val, by omega⟩ < Real.pi / 2 := hlt
      simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [Set.mem_Ioo]; constructor <;>
        linarith [lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne_pi2), lt_of_le_of_ne hbi.2 hne_pi]
  · have hilast : i = Fin.last n := by ext; simp; omega
    subst hilast
    have hi1 : ¬ ((Fin.last n).val + 1 < n + 2 - 1) := by omega
    simp only [hi1, ↓reduceIte, Set.mem_Icc] at hbi
    have hnot2 : ¬ (Fin.last (n + 1)).val < n := by simp
    have hne2 : (Fin.last (n + 1)).val ≠ n := by simp
    have hs1 : s (Fin.castSucc (Fin.last n)) =
        decide (ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n)) := by
      simp only [s, Fin.val_castSucc, Fin.val_last, lt_irrefl n, ↓reduceDIte]
    have hs2 : s (Fin.last (n + 1)) = decide (ω (Fin.last n) < Real.pi) := by
      simp only [s, hnot2, hne2, ↓reduceDIte]
    simp only [angleCell, chartCenter, chartSign, hi, ↓reduceDIte, hs1, hs2]
    have h0 : 0 < ω (Fin.last n) := lt_of_le_of_ne hbi.1 (Ne.symm hne0)
    have h2pi : ω (Fin.last n) < 2 * Real.pi := lt_of_le_of_ne hbi.2 hne_2pi
    by_cases hpi : ω (Fin.last n) < Real.pi
    · by_cases hpi2 : ω (Fin.last n) < Real.pi / 2
      · have hor : ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n) := Or.inl hpi2
        simp only [hpi, hor, decide_true, ↓reduceIte]
        rw [Set.mem_Ioo]; constructor <;> linarith
      · have hnor : ¬ (ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n)) := by
          push Not; exact ⟨not_lt.mp hpi2, by linarith [Real.pi_pos]⟩
        simp only [hpi, hnor, decide_true, decide_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [Set.mem_Ioo]; constructor
        · have := lt_of_le_of_ne (not_lt.mp hpi2) (Ne.symm hne_pi2); linarith
        · linarith
    · by_cases h3pi2 : 3 * Real.pi / 2 < ω (Fin.last n)
      · have hor : ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n) := Or.inr h3pi2
        simp only [hpi, hor, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Set.mem_Ioo]; constructor <;> linarith
      · have hnor : ¬ (ω (Fin.last n) < Real.pi / 2 ∨ 3 * Real.pi / 2 < ω (Fin.last n)) := by
          push Not; exact ⟨by linarith [Real.pi_pos], not_lt.mp h3pi2⟩
        simp only [hpi, hnor, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [Set.mem_Ioo]; constructor
        · have := lt_of_le_of_ne (not_lt.mp hpi) (Ne.symm hne_pi); linarith
        · have := lt_of_le_of_ne (not_lt.mp h3pi2) hne_3pi2; linarith

private lemma measurableEmbedding_angleChart (n : ℕ) (s : Fin (n + 2) → Bool) :
    MeasurableEmbedding (angleChart n s) := by
  have hmeas_to : Measurable (angleChart n s) := measurable_pi_iff.mpr fun i ↦ by
    cases hs : chartSign n s i <;> simp only [angleChart, hs, Bool.false_eq_true, ↓reduceIte]
    · exact (measurable_pi_apply i).const_add _
    · exact (measurable_pi_apply i).const_sub _
  have hmeas_inv : Measurable (angleChartInv n s) := measurable_pi_iff.mpr fun i ↦ by
    cases hs : chartSign n s i <;> simp only [angleChartInv, hs, Bool.false_eq_true, ↓reduceIte]
    · exact (measurable_pi_apply i).sub_const _
    · exact (measurable_pi_apply i).const_sub _
  let e : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    { toFun := angleChart n s, invFun := angleChartInv n s,
      left_inv := angleChart_left_inv n s, right_inv := angleChart_right_inv n s,
      measurable_toFun := hmeas_to, measurable_invFun := hmeas_inv }
  exact e.measurableEmbedding

/-! ### Spherical Change of Variables on `EuclideanSpace ℝ (Fin d)` -/

private def sphericalWeightMeasure (d : ℕ) : Measure (ℝ × (Fin (d - 1) → ℝ)) :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))).withDensity
    (sphericalWeight d)

private lemma map_sphericalCoord_withDensity {d : ℕ} (hd : 2 ≤ d) :
    Measure.map (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalCoord d p.1 p.2)
      (sphericalWeightMeasure d) = volume := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  ext s hs
  have hmeas_coord := measurable_sphericalCoord_pair (n + 2)
  have hmeas_w := measurable_sphericalWeight (n + 2)
  rw [Measure.map_apply hmeas_coord hs, sphericalWeightMeasure,
    withDensity_apply _ (hmeas_coord hs), ← lintegral_indicator (hmeas_coord hs)]
  let f : EuclideanSpace ℝ (Fin (n + 2)) → ℝ≥0∞ := s.indicator 1
  have hf : Measurable f := measurable_one.indicator hs
  have hmeas_prod : Measurable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      sphericalWeight (n + 2) p * f (sphericalCoord (n + 2) p.1 p.2)) :=
    hmeas_w.mul (hf.comp hmeas_coord)
  have h_eq_prod :
      (∫⁻ p, ((fun p ↦ sphericalCoord (n + 2) p.1 p.2) ⁻¹' s).indicator (sphericalWeight (n + 2)) p
        ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox (n + 2))))) =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ω in sphericalBox (n + 2),
        sphericalWeight (n + 2) (ρ, ω) * f (sphericalCoord (n + 2) ρ ω) := by
    rw [lintegral_prod _ (hmeas_w.indicator (hmeas_coord hs)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦
      setLIntegral_congr_fun (measurableSet_sphericalBox (n + 2)) fun ω _ ↦ ?_
    by_cases hmem : sphericalCoord (n + 2) ρ ω ∈ s <;> simp [f, hmem]
  rw [h_eq_prod, ← lintegral_indicator_one hs]
  change _ = ∫⁻ x : EuclideanSpace ℝ (Fin (n + 2)), f x
  have hlp : ∫⁻ x : EuclideanSpace ℝ (Fin (n + 2)), f x =
      ∫⁻ x : Fin (n + 2) → ℝ, f (WithLp.toLp 2 x) := by
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 2))).symm
    exact (hmp.lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 2) → ℝ)).measurableEmbedding f).symm
  let g : (Fin (n + 2) → ℝ) → ℝ≥0∞ := fun x ↦ f (WithLp.toLp 2 x)
  have hg : Measurable g := hf.comp (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) ↦ ℝ)).measurable
  rw [hlp, lintegral_eq_sum_posOrthant (n + 2) g]
  have horth : ∀ b : Fin (n + 2) → Bool,
      (∫⁻ x in posOrthant (n + 2), g (signFlip (n + 2) b x)) =
      ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ω in chartCell n b,
        sphericalWeight (n + 2) (ρ, ω) * f (sphericalCoord (n + 2) ρ ω) := by
    intro b
    rw [lintegral_posOrthant_eq_orthantSpherical_iter (n + 1)
      (f := fun x ↦ g (signFlip (n + 2) b x))
      (hg.comp (measurable_signFlip (n + 2) b)).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _hρ ↦ ?_
    let hρ_fn : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun ω ↦
      sphericalWeight (n + 2) (ρ, ω) * f (sphericalCoord (n + 2) ρ ω)
    have hpull := (measurePreserving_angleChart n b).setLIntegral_comp_preimage_emb
      (measurableEmbedding_angleChart n b) hρ_fn (chartCell n b)
    rw [chartCell, Set.preimage_image_eq _ (angleChart_left_inv n b).injective,
      ← chartCell] at hpull
    rw [← hpull]; refine setLIntegral_congr_fun (measurableSet_orthantAngleBox (n + 1)) fun θ _ ↦ ?_
    dsimp only [hρ_fn, g, sphericalWeight]
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, orthantSphericalJacobian_eq_sphericalJacobian n b ρ θ,
      sphericalCoord_angleChart n b ρ θ]
  simp_rw [horth]
  rw [← lintegral_finset_sum_le_top (volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ _
    (fun b _ ↦ hmeas_prod.lintegral_prod_right' (ν := volume.restrict (chartCell n b)))]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_).symm
  let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun ω ↦
    sphericalWeight (n + 2) (ρ, ω) * f (sphericalCoord (n + 2) ρ ω)
  have hF : Measurable F := hmeas_prod.comp (measurable_const.prodMk measurable_id)
  have hsum_ind : (∑ b : Fin (n + 2) → Bool, ∫⁻ ω in chartCell n b, F ω) =
      ∫⁻ ω, ∑ b : Fin (n + 2) → Bool, (chartCell n b).indicator F ω := by
    simp_rw [← lintegral_indicator (measurableSet_chartCell n _)]
    exact (lintegral_finset_sum_le_top volume Finset.univ _
      (fun b _ ↦ hF.indicator (measurableSet_chartCell n b))).symm
  have hiUnion_ind : (∫⁻ ω, ∑ b : Fin (n + 2) → Bool, (chartCell n b).indicator F ω) =
      ∫⁻ ω in ⋃ b : Fin (n + 2) → Bool, chartCell n b, F ω := by
    rw [← lintegral_indicator (MeasurableSet.iUnion (measurableSet_chartCell n))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hmem : ω ∈ ⋃ b : Fin (n + 2) → Bool, chartCell n b
    · rw [Set.indicator_of_mem hmem]; obtain ⟨b₀, hb₀⟩ := Set.mem_iUnion.mp hmem
      rw [Finset.sum_eq_single b₀]
      · exact Set.indicator_of_mem hb₀ F
      · intro b _ hbne; exact Set.indicator_of_notMem (fun h ↦
          Set.disjoint_left.mp (pairwiseDisjoint_chartCell n hbne) h hb₀) F
      · intro h; exact absurd (Finset.mem_univ b₀) h
    · rw [Set.indicator_of_notMem hmem]; exact Finset.sum_eq_zero fun b _ ↦
        Set.indicator_of_notMem (fun h ↦ hmem (Set.mem_iUnion.mpr ⟨b, h⟩)) F
  rw [hsum_ind, hiUnion_ind]
  refine (lintegral_mono_set (Set.iUnion_subset (chartCell_subset_sphericalBox n))).antisymm ?_
  have hbox_ind :
      (∫⁻ x : Fin (n + 1) → ℝ in sphericalBox (n + 2), F x) =
        ∫⁻ x : Fin (n + 1) → ℝ, (sphericalBox (n + 2)).indicator F x :=
    (lintegral_indicator (measurableSet_sphericalBox (n + 2)) F).symm
  rw [hbox_ind, ← lintegral_indicator (MeasurableSet.iUnion (measurableSet_chartCell n)) F]
  refine lintegral_mono_ae ?_
  have hae : ∀ᵐ ω : Fin (n + 1) → ℝ ∂volume,
      ω ∈ sphericalBox (n + 2) → ω ∈ ⋃ b : Fin (n + 2) → Bool, chartCell n b :=
    (ae_restrict_iff' (measurableSet_sphericalBox (n + 2))).mp (ae_mem_iUnion_chartCell n)
  filter_upwards [hae] with ω hω
  by_cases hbox : ω ∈ sphericalBox (n + 2)
  · rw [Set.indicator_of_mem hbox, Set.indicator_of_mem (hω hbox)]
  · rw [Set.indicator_of_notMem hbox]; exact bot_le

/-- Lebesgue (`lintegral`) spherical change-of-variables formula on `EuclideanSpace ℝ (Fin d)`
for every `d ≥ 2` and every measurable `f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞`. -/
theorem lintegral_eq_spherical {d : ℕ} (hd : 2 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), f x =
      ∫⁻ ω in sphericalBox d,
        ENNReal.ofReal (sphericalJacobian d ω) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * f (sphericalCoord d ρ ω) := by
  have hmeas_coord := measurable_sphericalCoord_pair d
  have hmeas_w := measurable_sphericalWeight d
  have hmeas_prod := hmeas_w.mul (hf.comp hmeas_coord)
  calc
    ∫⁻ x : EuclideanSpace ℝ (Fin d), f x
      = ∫⁻ p : ℝ × (Fin (d - 1) → ℝ), f (sphericalCoord d p.1 p.2)
          ∂(sphericalWeightMeasure d) := by
          rw [← map_sphericalCoord_withDensity hd, lintegral_map hf hmeas_coord]
    _ = ∫⁻ p, sphericalWeight d p * f (sphericalCoord d p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))) :=
          lintegral_withDensity_eq_lintegral_mul _ hmeas_w (hf.comp hmeas_coord)
    _ = ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ ω in sphericalBox d,
          sphericalWeight d (ρ, ω) * f (sphericalCoord d ρ ω) :=
          lintegral_prod _ hmeas_prod.aemeasurable
    _ = ∫⁻ ω in sphericalBox d, ∫⁻ ρ in Set.Ioi (0 : ℝ),
          sphericalWeight d (ρ, ω) * f (sphericalCoord d ρ ω) :=
          lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ ω in sphericalBox d,
          ENNReal.ofReal (sphericalJacobian d ω) *
            ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) * f (sphericalCoord d ρ ω) := by
          refine setLIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦ ?_
          have hmeas_rho : Measurable (fun ρ : ℝ ↦
              ENNReal.ofReal (ρ ^ (d - 1)) * f (sphericalCoord d ρ ω)) :=
            (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul
              (hf.comp (hmeas_coord.comp (measurable_id.prodMk measurable_const)))
          rw [← lintegral_const_mul _ hmeas_rho]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
          dsimp only [sphericalWeight]
          rw [ENNReal.ofReal_mul (pow_nonneg hρ.le _), mul_comm (ENNReal.ofReal (_ ^ _)), mul_assoc]

/-- Bochner spherical change-of-variables formula on `EuclideanSpace ℝ (Fin d)` for every `d ≥ 2`
and every integrable `f : EuclideanSpace ℝ (Fin d) → E` into any real normed space `E`. -/
theorem integral_eq_spherical {d : ℕ} (hd : 2 ≤ d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin d) → E} (hf : Integrable f) :
    ∫ x : EuclideanSpace ℝ (Fin d), f x =
      ∫ ω in sphericalBox d,
        sphericalJacobian d ω •
          ∫ ρ in Set.Ioi (0 : ℝ), (ρ ^ (d - 1)) • f (sphericalCoord d ρ ω) := by
  have hmeas_coord := measurable_sphericalCoord_pair d
  have hmeas_w := measurable_sphericalWeight d
  have hmap := map_sphericalCoord_withDensity hd
  have hf_map_ae : AEStronglyMeasurable f
      (Measure.map (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ sphericalCoord d p.1 p.2)
        (sphericalWeightMeasure d)) := by rw [hmap]; exact hf.aestronglyMeasurable
  have hf_map : Integrable (fun p : ℝ × (Fin (d - 1) → ℝ) ↦ f (sphericalCoord d p.1 p.2))
      (sphericalWeightMeasure d) :=
    (integrable_map_measure hf_map_ae hmeas_coord.aemeasurable).mp (by rwa [hmap])
  have hae_dom : ∀ᵐ p : ℝ × (Fin (d - 1) → ℝ)
      ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))),
      p ∈ Set.Ioi (0 : ℝ) ×ˢ sphericalBox d := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_sphericalBox d))
  have hf_prod : Integrable (fun p : ℝ × (Fin (d - 1) → ℝ) ↦
      (p.1 ^ (d - 1) * sphericalJacobian d p.2) • f (sphericalCoord d p.1 p.2))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))) := by
    refine ((integrable_withDensity_iff_integrable_smul' hmeas_w
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hf_map).congr ?_
    filter_upwards [hae_dom] with p hp
    dsimp only [sphericalWeight]
    rw [ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg hp.1.le _) (sphericalJacobian_nonneg hd hp.2))]
  calc
    ∫ x : EuclideanSpace ℝ (Fin d), f x
      = ∫ p : ℝ × (Fin (d - 1) → ℝ), f (sphericalCoord d p.1 p.2)
          ∂(sphericalWeightMeasure d) := by
          have h := integral_map hmeas_coord.aemeasurable hf_map_ae; rwa [hmap] at h
    _ = ∫ p : ℝ × (Fin (d - 1) → ℝ),
          (sphericalWeight d p).toReal • f (sphericalCoord d p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))) :=
          integral_withDensity_eq_integral_toReal_smul hmeas_w
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _
    _ = ∫ p : ℝ × (Fin (d - 1) → ℝ),
          (p.1 ^ (d - 1) * sphericalJacobian d p.2) • f (sphericalCoord d p.1 p.2)
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (sphericalBox d))) := by
          refine integral_congr_ae ?_; filter_upwards [hae_dom] with p hp
          dsimp only [sphericalWeight]
          rw [ENNReal.toReal_ofReal
            (mul_nonneg (pow_nonneg hp.1.le _) (sphericalJacobian_nonneg hd hp.2))]
    _ = ∫ ρ in Set.Ioi (0 : ℝ), ∫ ω in sphericalBox d,
          (ρ ^ (d - 1) * sphericalJacobian d ω) • f (sphericalCoord d ρ ω) :=
          integral_prod _ hf_prod
    _ = ∫ ω in sphericalBox d, ∫ ρ in Set.Ioi (0 : ℝ),
          (ρ ^ (d - 1) * sphericalJacobian d ω) • f (sphericalCoord d ρ ω) :=
          integral_integral_swap hf_prod
    _ = ∫ ω in sphericalBox d,
          sphericalJacobian d ω •
            ∫ ρ in Set.Ioi (0 : ℝ), (ρ ^ (d - 1)) • f (sphericalCoord d ρ ω) := by
          refine setIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦ ?_
          simp_rw [mul_comm _ (sphericalJacobian d ω), mul_smul]
          exact integral_smul (sphericalJacobian d ω) _

/-! ### One-Dimensional Radial Beta Integral -/

private lemma image_rpow_Ioo_zero_one_local {p : ℝ} (hp : 0 < p) :
    (fun t : ℝ ↦ t ^ p) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Real.rpow_pos_of_pos ht.1 _, by simpa using Real.rpow_lt_rpow ht.1.le ht.2 hp⟩
  · intro hy; refine ⟨y ^ p⁻¹, ⟨Real.rpow_pos_of_pos hy.1 _,
      by simpa using Real.rpow_lt_rpow hy.1.le hy.2 (inv_pos.mpr hp)⟩, ?_⟩
    dsimp only; rw [← Real.rpow_mul hy.1.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]

private def radialBetaMap (γ c : ℝ) (t : ℝ) : ℝ := c ^ (-1 / γ) * t ^ (1 / γ)

private lemma c_mul_rpow_neg_inv_eq_one {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    c * (c ^ (-1 / γ)) ^ γ = 1 := by
  rw [← Real.rpow_mul hc.le, neg_div, one_div, neg_mul, inv_mul_cancel₀ hγ.ne',
    Real.rpow_neg_one, mul_inv_cancel₀ hc.ne']

private lemma radialBetaMap_spec {α β γ c : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hc : 0 < c) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (radialBetaMap γ c)
        (c ^ (-1 / γ) * ((1 / γ) * t ^ (1 / γ - 1))) (Set.Ioo 0 1) t) ∧
    Set.InjOn (radialBetaMap γ c) (Set.Ioo 0 1) ∧
    radialBetaMap γ c '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (c ^ (-1 / γ)) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      |c ^ (-1 / γ) * ((1 / γ) * t ^ (1 / γ - 1))| •
        ((radialBetaMap γ c t) ^ (α - 1) * (1 - c * (radialBetaMap γ c t) ^ γ) ^ (β - 1)) =
      (c ^ (-α / γ) / γ) * (t ^ (α / γ - 1) * (1 - t) ^ (β - 1)) := by
  set R : ℝ := c ^ (-1 / γ)
  have hR : 0 < R := Real.rpow_pos_of_pos hc _
  have hRpow : c * R ^ γ = 1 := c_mul_rpow_neg_inv_eq_one hγ hc
  have hRalpha : R * R ^ (α - 1) = c ^ (-α / γ) := by
    rw [← Real.rpow_one_add' hR.le (by linarith : 1 + (α - 1) ≠ 0), add_sub_cancel]
    dsimp [R]; rw [← Real.rpow_mul hc.le, neg_div, one_div, neg_mul, inv_mul_eq_div, neg_div]
  refine ⟨fun t ht ↦ ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).const_mul R).hasDerivWithinAt,
    fun t₁ ht₁ t₂ ht₂ h ↦ (Real.rpow_left_injOn (one_div_pos.mpr hγ).ne') ht₁.1.le ht₂.1.le
      (mul_left_cancel₀ hR.ne' h), ?_, fun t ht ↦ ?_⟩
  · have hpow := image_rpow_Ioo_zero_one_local (one_div_pos.mpr hγ)
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; have htp : t ^ (1 / γ) ∈ Set.Ioo (0 : ℝ) 1 := hpow ▸ ⟨t, ht, rfl⟩
      dsimp only [radialBetaMap]
      exact ⟨mul_pos hR htp.1, by simpa using mul_lt_mul_of_pos_left htp.2 hR⟩
    · intro hy
      have hydiv : y / R ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hy.1 hR, (div_lt_one hR).mpr hy.2⟩
      rw [← hpow] at hydiv; obtain ⟨t, ht, hteq⟩ := hydiv; dsimp only at hteq
      exact ⟨t, ht, by dsimp only [radialBetaMap]; rw [hteq, mul_div_cancel₀ _ hR.ne']⟩
  · have ht0 : 0 < t := ht.1; rw [smul_eq_mul, abs_of_pos (by positivity)]
    have h1 : c * (radialBetaMap γ c t) ^ γ = t := by
      dsimp [radialBetaMap]; rw [Real.mul_rpow hR.le (Real.rpow_nonneg ht0.le _), ← mul_assoc,
        hRpow, one_mul, ← Real.rpow_mul ht0.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
    have h2 : (radialBetaMap γ c t) ^ (α - 1) = R ^ (α - 1) * t ^ ((α - 1) / γ) := by
      dsimp [radialBetaMap]; rw [Real.mul_rpow hR.le (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le, one_div_mul_eq_div]
    have h3 : t ^ (1 / γ - 1) * t ^ ((α - 1) / γ) = t ^ (α / γ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; field_simp; ring
    rw [h1, h2]; calc
      R * (1 / γ * t ^ (1 / γ - 1)) * (R ^ (α - 1) * t ^ ((α - 1) / γ) * (1 - t) ^ (β - 1))
        = (R * R ^ (α - 1)) / γ *
            ((t ^ (1 / γ - 1) * t ^ ((α - 1) / γ)) * (1 - t) ^ (β - 1)) := by ring
      _ = (c ^ (-α / γ) / γ) * (t ^ (α / γ - 1) * (1 - t) ^ (β - 1)) := by rw [hRalpha, h3]

/-- Indicator-free interval form of the one-dimensional radial Beta integral on
`(0, c ^ (-1 / γ))`, valid for all positive `α, β, γ, c` (including `β = 1`). -/
theorem integral_rpow_mul_one_sub_rpow_Ioo {α β γ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hc : 0 < c) :
    ∫ ρ in Set.Ioo (0 : ℝ) (c ^ (-1 / γ)), ρ ^ (α - 1) * (1 - c * ρ ^ γ) ^ (β - 1) =
      c ^ (-α / γ) / γ * ProbabilityTheory.beta (α / γ) β := by
  obtain ⟨hderiv, hinj, himg, hval⟩ := radialBetaMap_spec (β := β) hα hγ hc
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun ρ : ℝ ↦ ρ ^ (α - 1) * (1 - c * ρ ^ γ) ^ (β - 1))
  rw [himg] at hcov; rw [hcov, setIntegral_congr_fun measurableSet_Ioo hval, integral_const_mul]
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (div_pos hα hγ) hβ
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hbeta
  rw [hbeta]

private lemma radialBeta_eqOn_zero_Ici {α β γ c : ℝ} (hβ1 : β ≠ 1) (hγ : 0 < γ) (hc : 0 < c) :
    EqOn (fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) 0
      (Set.Ici (c ^ (-1 / γ))) := by
  have hR : 0 < c ^ (-1 / γ) := Real.rpow_pos_of_pos hc _
  intro ρ hρ
  have hge : 1 ≤ c * ρ ^ γ := (c_mul_rpow_neg_inv_eq_one hγ hc).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hρ hγ.le) hc.le)
  simp [max_eq_left (sub_nonpos.mpr hge), Real.zero_rpow (sub_ne_zero.mpr hβ1)]

private lemma integrableOn_rpow_mul_one_sub_rpow_posPart {α β γ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≠ 1) (hγ : 0 < γ) (hc : 0 < c) :
    IntegrableOn (fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1))
      (Set.Ioi (0 : ℝ)) := by
  set R : ℝ := c ^ (-1 / γ); have hR : 0 < R := Real.rpow_pos_of_pos hc _
  obtain ⟨hderiv, hinj, himg, hval⟩ := radialBetaMap_spec (β := β) hα hγ hc
  have hint_Ioo : IntegrableOn (fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1))
      (Set.Ioo 0 R) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    have h01 : IntegrableOn (fun t : ℝ ↦ t ^ (α / γ - 1) * (1 - t) ^ (β - 1)) (Set.Ioo 0 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨div_pos hα hγ, hβ⟩
    refine IntegrableOn.congr_fun (h01.const_mul (c ^ (-α / γ) / γ))
      (fun t ht ↦ ?_) measurableSet_Ioo
    have hmem : radialBetaMap γ c t ∈ Set.Ioo 0 R := himg ▸ ⟨t, ht, rfl⟩
    have hlt : c * (radialBetaMap γ c t) ^ γ < 1 :=
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hmem.1.le hmem.2 hγ) hc).trans_eq
        (c_mul_rpow_neg_inv_eq_one hγ hc)
    rw [max_eq_right (sub_nonneg.mpr hlt.le), hval t ht]
  rw [← Set.Ioo_union_Ici_eq_Ioi hR]
  exact hint_Ioo.union
    (integrableOn_zero.congr_fun (radialBeta_eqOn_zero_Ici hβ1 hγ hc).symm measurableSet_Ici)

/-- One-dimensional radial Beta integral in Bochner form: for `0 < α, β, γ, c` with `β ≠ 1`,
`∫ ρ in Ioi 0, ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1) =
  c ^ (-α / γ) / γ * beta (α / γ) β`. -/
theorem integral_rpow_mul_one_sub_rpow_posPart {α β γ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≠ 1) (hγ : 0 < γ) (hc : 0 < c) :
    ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1) =
      c ^ (-α / γ) / γ * ProbabilityTheory.beta (α / γ) β := by
  set R : ℝ := c ^ (-1 / γ); have hR : 0 < R := Real.rpow_pos_of_pos hc _
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) R) (Set.Ici R) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₂ hx₁.2
  have hint1 := (integrableOn_rpow_mul_one_sub_rpow_posPart hα hβ hβ1 hγ hc).mono_set
    (Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) R ⊆ Set.Ioi 0)
  have hzero := radialBeta_eqOn_zero_Ici (α := α) hβ1 hγ hc
  rw [← Set.Ioo_union_Ici_eq_Ioi hR, setIntegral_union hdisj measurableSet_Ici hint1
    (integrableOn_zero.congr_fun hzero.symm measurableSet_Ici),
    setIntegral_congr_fun measurableSet_Ici hzero]
  simp only [Pi.zero_apply, integral_zero, add_zero]
  have hcongr :
      (∫ ρ in Set.Ioo (0 : ℝ) R, ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) =
      ∫ ρ in Set.Ioo (0 : ℝ) R, ρ ^ (α - 1) * (1 - c * ρ ^ γ) ^ (β - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    have hlt : c * ρ ^ γ < 1 :=
      (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hρ.1.le hρ.2 hγ) hc).trans_eq
        (c_mul_rpow_neg_inv_eq_one hγ hc)
    rw [max_eq_right (sub_nonneg.mpr hlt.le)]
  rw [hcongr, integral_rpow_mul_one_sub_rpow_Ioo hα hβ hγ hc]

/-- One-dimensional radial Beta integral in `ENNReal` (`lintegral`) form: for `0 < α, β, γ, c`
with `β ≠ 1`,
`∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) =
  ENNReal.ofReal (c ^ (-α / γ) / γ * beta (α / γ) β)`. -/
theorem lintegral_rpow_mul_one_sub_rpow_posPart {α β γ c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≠ 1) (hγ : 0 < γ) (hc : 0 < c) :
    ∫⁻ ρ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1)) =
      ENNReal.ofReal (c ^ (-α / γ) / γ * ProbabilityTheory.beta (α / γ) β) := by
  have hint := integrableOn_rpow_mul_one_sub_rpow_posPart hα hβ hβ1 hγ hc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun ρ : ℝ ↦ ρ ^ (α - 1) * (max 0 (1 - c * ρ ^ γ)) ^ (β - 1) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun ρ hρ ↦
      mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (le_max_left _ _) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_rpow_mul_one_sub_rpow_posPart hα hβ hβ1 hγ hc]

end MeasureTheory
