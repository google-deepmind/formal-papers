/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Bochner.DiscreteGroup
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete

/-!
# Bogolyubov's Theorem on `ℤⁿ` and `ℝⁿ`

Multi-dimensional relative density and Bohr neighborhoods on `ℤⁿ` (`Fin n → ℤ`) and `ℝⁿ`
(`EuclideanSpace ℝ (Fin n)`), together with Bogolyubov's theorem (1939) on Bohr neighborhoods
inside `(B - B) + (B - B)` and `(A - A) + (A - A) + B_δ(0)`.

## Main declarations

* **Relative density**: `IsRelativelyDenseEuclid`, `isRelativelyDenseEuclid_fin_one_iff`,
  `IsRelativelyDenseInt`.
* **Bohr neighborhoods**: `bohrNeighborhood`, `bohrNeighborhoodModTwoPi`,
  `bohrNeighborhoodModTwoPi_subset_bohrNeighborhood_of_lt`,
  `bohrNeighborhoodModTwoPi_subset_bohrNeighborhood`,
  `bohrNeighborhood_subset_bohrNeighborhoodModTwoPi`, `isRelativelyDenseEuclid_bohrNeighborhood`,
  `isRelativelyDenseEuclid_bohrNeighborhoodModTwoPi`.
* **Bogolyubov's theorem**: `bogolyubov_int_pi`, `bogolyubov_euclidean`.

## References

* N. Bogoliouboff, *Sur quelques propriétés arithmétiques des presque-périodes*,
  Ann. Chaire Phys. Math. Kiev **4** (1939), 185–205.
* E. Følner, *Generalization of a theorem of Bogoliouboff to topological abelian groups*,
  Math. Scand. **2** (1954), 5–18.
* W. Rudin, *Fourier Analysis on Groups*, Interscience, 1962.
* B. Chaouchi, M. Kostić, D. Velinov, *Metrical almost periodicity: Levitan and Bebutov
  concepts*, arXiv:2209.13576 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal NNReal

namespace AlmostPeriodic

/-! ### 1. Relative Density on `ℝⁿ` and `ℤⁿ` -/

/-- Relative density of `A ⊆ EuclideanSpace ℝ (Fin n)`: closed balls of radius `l > 0` meet `A`. -/
def IsRelativelyDenseEuclid {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ l > 0, ∀ t₀ : EuclideanSpace ℝ (Fin n), (A ∩ Metric.closedBall t₀ l).Nonempty

/-- Definitional unfolding of `IsRelativelyDenseEuclid`. -/
theorem isRelativelyDenseEuclid_def {n : ℕ} (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsRelativelyDenseEuclid A =
      (∃ l > 0, ∀ t₀ : EuclideanSpace ℝ (Fin n), (A ∩ Metric.closedBall t₀ l).Nonempty) := by rfl

/-- Characterization of `IsRelativelyDenseEuclid`. -/
theorem isRelativelyDenseEuclid_iff {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} :
    IsRelativelyDenseEuclid A ↔
      ∃ l > 0, ∀ t₀ : EuclideanSpace ℝ (Fin n), (A ∩ Metric.closedBall t₀ l).Nonempty := by rfl

/-- Relative density in `EuclideanSpace ℝ (Fin n)` is monotone under set inclusion. -/
theorem IsRelativelyDenseEuclid.mono {n : ℕ} {A₁ A₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsRelativelyDenseEuclid A₁) (hsub : A₁ ⊆ A₂) : IsRelativelyDenseEuclid A₂ :=
  let ⟨l, hl, h⟩ := hA; ⟨l, hl, fun t₀ ↦ (h t₀).mono (Set.inter_subset_inter_left _ hsub)⟩

/-- Every relatively dense subset of `EuclideanSpace ℝ (Fin n)` is nonempty. -/
theorem IsRelativelyDenseEuclid.nonempty {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsRelativelyDenseEuclid A) : A.Nonempty :=
  let ⟨_, _, h⟩ := hA; let ⟨a, ha, _⟩ := h 0; ⟨a, ha⟩

/-- The empty set is never relatively dense in `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isRelativelyDenseEuclid_empty (n : ℕ) :
    ¬ IsRelativelyDenseEuclid (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- The ambient Euclidean space `EuclideanSpace ℝ (Fin n)` is relatively dense in itself. -/
theorem isRelativelyDenseEuclid_univ (n : ℕ) :
    IsRelativelyDenseEuclid (Set.univ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨1, zero_lt_one, fun t₀ ↦ ⟨t₀, trivial, Metric.mem_closedBall_self zero_le_one⟩⟩

/-- In dimension `1`, `IsRelativelyDenseEuclid` agrees with `IsRelativelyDense` via `x ↦ x 0`. -/
theorem isRelativelyDenseEuclid_fin_one_iff (A : Set (EuclideanSpace ℝ (Fin 1))) :
    IsRelativelyDenseEuclid A ↔
      IsRelativelyDense ((fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' A) := by
  rw [isRelativelyDenseEuclid_iff, isRelativelyDense_iff]
  refine ⟨fun ⟨l, hl, h⟩ ↦ ⟨2 * l, by positivity, fun α ↦ ?_⟩,
    fun ⟨ℓ, hℓ, h⟩ ↦ ⟨ℓ, hℓ, fun t₀ ↦ ?_⟩⟩
  · let t₀ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ α + l)
    obtain ⟨a, haA, haball⟩ := h t₀
    have hball : ‖a - t₀‖ ≤ l := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp haball
    have hd : |a 0 - (α + l)| ≤ l := by simpa [t₀] using (PiLp.norm_apply_le (a - t₀) 0).trans hball
    exact ⟨a 0, ⟨a, haA, rfl⟩, by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩
  · obtain ⟨_, ⟨a, haA, rfl⟩, hy1, hy2⟩ := h (t₀ 0)
    refine ⟨a, haA, Metric.mem_closedBall.mpr ?_⟩; rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Relative density of `B ⊆ Fin n → ℤ`: every `ℓ^∞`-cube of radius `L > 0` in `ℕ` meets `B`. -/
def IsRelativelyDenseInt {n : ℕ} (B : Set (Fin n → ℤ)) : Prop :=
  ∃ L : ℕ, 0 < L ∧ ∀ m₀ : Fin n → ℤ, ∃ b ∈ B, ∀ j, |b j - m₀ j| ≤ L

/-- Definitional unfolding of `IsRelativelyDenseInt`. -/
theorem isRelativelyDenseInt_def {n : ℕ} (B : Set (Fin n → ℤ)) : IsRelativelyDenseInt B =
    (∃ L : ℕ, 0 < L ∧ ∀ m₀ : Fin n → ℤ, ∃ b ∈ B, ∀ j, |b j - m₀ j| ≤ L) := by rfl

/-- Characterization of `IsRelativelyDenseInt`. -/
theorem isRelativelyDenseInt_iff {n : ℕ} {B : Set (Fin n → ℤ)} :
    IsRelativelyDenseInt B ↔
      ∃ L : ℕ, 0 < L ∧ ∀ m₀ : Fin n → ℤ, ∃ b ∈ B, ∀ j, |b j - m₀ j| ≤ L := by rfl

/-- Relative density in `Fin n → ℤ` is monotone under set inclusion. -/
theorem IsRelativelyDenseInt.mono {n : ℕ} {B₁ B₂ : Set (Fin n → ℤ)}
    (hB : IsRelativelyDenseInt B₁) (hsub : B₁ ⊆ B₂) : IsRelativelyDenseInt B₂ :=
  let ⟨L, hL, h⟩ := hB; ⟨L, hL, fun m₀ ↦ let ⟨b, hb, hjb⟩ := h m₀; ⟨b, hsub hb, hjb⟩⟩

/-- Every relatively dense subset of `Fin n → ℤ` is nonempty. -/
theorem IsRelativelyDenseInt.nonempty {n : ℕ} {B : Set (Fin n → ℤ)}
    (hB : IsRelativelyDenseInt B) : B.Nonempty :=
  let ⟨_, _, h⟩ := hB; let ⟨b, hb, _⟩ := h 0; ⟨b, hb⟩

/-- The empty set is never relatively dense in `Fin n → ℤ`. -/
theorem not_isRelativelyDenseInt_empty (n : ℕ) : ¬ IsRelativelyDenseInt (∅ : Set (Fin n → ℤ)) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

/-- The full integer lattice `Fin n → ℤ` is relatively dense in itself. -/
theorem isRelativelyDenseInt_univ (n : ℕ) : IsRelativelyDenseInt (Set.univ : Set (Fin n → ℤ)) :=
  ⟨1, zero_lt_one, fun m₀ ↦ ⟨m₀, trivial, fun _ ↦ by simp⟩⟩

/-! ### 2. Bohr Neighborhoods on `ℝⁿ` -/

/-- Chordal Bohr neighborhood `{τ | ∀ ω ∈ Ω, ‖exp(i ⟨ω, τ⟩) - 1‖ < η}` in `ℝⁿ`. -/
def bohrNeighborhood {n : ℕ} (Ω : Finset (EuclideanSpace ℝ (Fin n))) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {τ | ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η}

/-- Definitional unfolding of `bohrNeighborhood`. -/
theorem bohrNeighborhood_def {n : ℕ} (Ω : Finset (EuclideanSpace ℝ (Fin n))) (η : ℝ) :
    bohrNeighborhood Ω η =
      {τ | ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} := by rfl

/-- Membership in `bohrNeighborhood`. -/
@[simp, grind =] theorem mem_bohrNeighborhood_iff {n : ℕ} {Ω : Finset (EuclideanSpace ℝ (Fin n))}
    {η : ℝ} {τ : EuclideanSpace ℝ (Fin n)} : τ ∈ bohrNeighborhood Ω η ↔
      ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η := by rfl

/-- Additive modulo-`2π` Bohr neighborhood `{τ | ∀ ω ∈ Ω, ∃ m : ℤ, |⟨ω, τ⟩ - 2πm| ≤ δ}`. -/
def bohrNeighborhoodModTwoPi {n : ℕ} (Ω : Finset (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {τ | ∀ ω ∈ Ω, ∃ m : ℤ, |inner ℝ ω τ - 2 * Real.pi * m| ≤ δ}

/-- Definitional unfolding of `bohrNeighborhoodModTwoPi`. -/
theorem bohrNeighborhoodModTwoPi_def {n : ℕ} (Ω : Finset (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    bohrNeighborhoodModTwoPi Ω δ =
      {τ | ∀ ω ∈ Ω, ∃ m : ℤ, |inner ℝ ω τ - 2 * Real.pi * m| ≤ δ} := by rfl

/-- Membership in `bohrNeighborhoodModTwoPi`. -/
@[simp, grind =] theorem mem_bohrNeighborhoodModTwoPi_iff {n : ℕ}
    {Ω : Finset (EuclideanSpace ℝ (Fin n))} {δ : ℝ} {τ : EuclideanSpace ℝ (Fin n)} :
    τ ∈ bohrNeighborhoodModTwoPi Ω δ ↔
      ∀ ω ∈ Ω, ∃ m : ℤ, |inner ℝ ω τ - 2 * Real.pi * m| ≤ δ := by rfl

private lemma norm_exp_I_mul_ofReal_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hexp : Complex.exp (Complex.I * (t : ℂ)) - 1 =
      ((Real.cos t - 1 : ℝ) : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hnsq : Complex.normSq (Complex.exp (Complex.I * (t : ℂ)) - 1) ≤ t ^ 2 := by
    rw [hexp, Complex.normSq_add_mul_I]
    have hc2 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring]
      exact Real.cos_two_mul' (t / 2)
    have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (Real.abs_sin_le_abs (x := t / 2))
    linarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (t / 2)]
  have hsqrt := Real.sqrt_le_sqrt hnsq; rwa [← Complex.norm_def, Real.sqrt_sq_eq_abs] at hsqrt

private lemma norm_exp_I_mul_sub_eq (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ =
      ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ := by
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * (b : ℂ)) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]; congr 2; simp only [Complex.ofReal_sub]; ring
  rw [hfac, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma exists_chordal_radius_for_modTwoPi {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ < η →
      ∃ m : ℤ, |t - 2 * Real.pi * m| ≤ δ := by
  have hcont : ContinuousAt Complex.arg (1 : ℂ) := Complex.continuousAt_arg (Or.inl (by simp))
  obtain ⟨η, hη, harg⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  refine ⟨η, hη, fun t ht ↦ ?_⟩; set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hz_dist : dist z 1 < η := by simpa [dist_eq_norm, z] using ht
  have harg_lt : |Complex.arg z| < δ := by simpa [Real.dist_eq, Complex.arg_one] using harg hz_dist
  have h1 := Complex.norm_mul_exp_arg_mul_I z
  rw [show ‖z‖ = 1 by dsimp [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t,
    Complex.ofReal_one, one_mul] at h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1.symm
  have hm' : ((t - 2 * Real.pi * m - Complex.arg z : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) -
      ((Complex.arg z : ℂ) * Complex.I + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [sub_eq_zero.mpr hm] at hm'
  exact ⟨m, (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp hm').resolve_right Complex.I_ne_zero))) ▸ harg_lt.le⟩

/-- Modulo-`2π` Bohr neighborhood of tolerance `δ < η` lies in `bohrNeighborhood Ω η`. -/
theorem bohrNeighborhoodModTwoPi_subset_bohrNeighborhood_of_lt {n : ℕ}
    (Ω : Finset (EuclideanSpace ℝ (Fin n))) {δ η : ℝ} (hδη : δ < η) :
    bohrNeighborhoodModTwoPi Ω δ ⊆ bohrNeighborhood Ω η := fun τ hτ ↦
  mem_bohrNeighborhood_iff.mpr fun ω hω ↦ by
    obtain ⟨m, hm⟩ := (mem_bohrNeighborhoodModTwoPi_iff.mp hτ) ω hω
    set r : ℝ := inner ℝ ω τ - 2 * Real.pi * m
    rw [Complex.exp_eq_exp_iff_exists_int.mpr ⟨m,
      show Complex.I * (inner ℝ ω τ : ℂ) = Complex.I * (r : ℂ) + m * (2 * Real.pi * Complex.I) by
        dsimp [r]; push_cast; ring⟩]
    exact (norm_exp_I_mul_ofReal_sub_one_le r).trans_lt (hm.trans_lt hδη)

/-- Every chordal Bohr neighborhood contains a modulo-`2π` Bohr neighborhood. -/
theorem bohrNeighborhoodModTwoPi_subset_bohrNeighborhood {n : ℕ}
    (Ω : Finset (EuclideanSpace ℝ (Fin n))) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, bohrNeighborhoodModTwoPi Ω δ ⊆ bohrNeighborhood Ω η :=
  ⟨η / 2, half_pos hη, bohrNeighborhoodModTwoPi_subset_bohrNeighborhood_of_lt Ω (half_lt_self hη)⟩

/-- Every modulo-`2π` Bohr neighborhood contains a chordal Bohr neighborhood. -/
theorem bohrNeighborhood_subset_bohrNeighborhoodModTwoPi {n : ℕ}
    (Ω : Finset (EuclideanSpace ℝ (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, bohrNeighborhood Ω η ⊆ bohrNeighborhoodModTwoPi Ω δ := by
  obtain ⟨η, hη, h⟩ := exists_chordal_radius_for_modTwoPi hδ
  exact ⟨η, hη, fun τ hτ ↦ mem_bohrNeighborhoodModTwoPi_iff.mpr fun ω hω ↦
    h (inner ℝ ω τ) ((mem_bohrNeighborhood_iff.mp hτ) ω hω)⟩

/-- Chordal Bohr neighborhoods of positive radius in `ℝⁿ` are relatively dense. -/
theorem isRelativelyDenseEuclid_bohrNeighborhood {n : ℕ}
    (Ω : Finset (EuclideanSpace ℝ (Fin n))) {η : ℝ} (hη : 0 < η) :
    IsRelativelyDenseEuclid (bohrNeighborhood Ω η) := by
  let Φ : EuclideanSpace ℝ (Fin n) → (Ω → Circle) := fun x ω ↦ Circle.exp (inner ℝ ω.val x)
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ.totallyBounded.subset (Set.subset_univ (Set.range Φ))) (η / 2) (half_pos hη)
  let T' : Set (Ω → Circle) := {z ∈ T | (Set.range Φ ∩ Metric.ball z (η / 2)).Nonempty}
  have hT'_fin : T'.Finite := hT_fin.subset fun _ hz ↦ hz.1; have : Finite T' := hT'_fin.to_subtype
  choose pickVal hpickVal using fun z : T' ↦ z.property.2
  choose pickPt hpickPt using fun z : T' ↦ (hpickVal z).1
  let S : Finset (EuclideanSpace ℝ (Fin n)) := (Set.finite_range pickPt).toFinset
  refine ⟨1 + ∑ s ∈ S, ‖s‖, by linarith [Finset.sum_nonneg (s := S) fun x _ ↦ norm_nonneg x],
    fun t₀ ↦ ?_⟩
  obtain ⟨z, hzT, hzt₀⟩ := Set.mem_iUnion₂.mp (hT_cov ⟨t₀, rfl⟩)
  let z' : T' := ⟨z, hzT, ⟨Φ t₀, ⟨t₀, rfl⟩, hzt₀⟩⟩; set s := pickPt z'
  have hsS : s ∈ S := (Set.Finite.mem_toFinset _).mpr ⟨z', rfl⟩
  refine ⟨t₀ - s, ⟨mem_bohrNeighborhood_iff.mpr fun ω hω ↦ ?_, ?_⟩⟩
  · have hd1 : dist (Φ t₀) z < η / 2 := Metric.mem_ball.mp hzt₀
    have hd2 : dist (Φ s) z < η / 2 := by rw [hpickPt z']; exact Metric.mem_ball.mp (hpickVal z').2
    have hdist : dist (Φ t₀ ⟨ω, hω⟩) (Φ s ⟨ω, hω⟩) < η :=
      (dist_le_pi_dist (Φ t₀) (Φ s) ⟨ω, hω⟩).trans_lt
        (by linarith [dist_triangle (Φ t₀) z (Φ s), dist_comm z (Φ s)])
    rw [show dist (Φ t₀ ⟨ω, hω⟩) (Φ s ⟨ω, hω⟩) =
        ‖(Circle.exp (inner ℝ ω t₀) : ℂ) - (Circle.exp (inner ℝ ω s) : ℂ)‖ from
      dist_eq_norm (Circle.exp (inner ℝ ω t₀) : ℂ) (Circle.exp (inner ℝ ω s) : ℂ),
      Circle.coe_exp, Circle.coe_exp, mul_comm _ Complex.I,
      mul_comm (inner ℝ ω s : ℂ) Complex.I, norm_exp_I_mul_sub_eq, ← inner_sub_right] at hdist
    exact hdist
  · rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith [Finset.single_le_sum (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
      (fun _ _ ↦ norm_nonneg _) hsS]

/-- Modulo-`2π` Bohr neighborhoods of tolerance `δ > 0` in `ℝⁿ` are relatively dense. -/
theorem isRelativelyDenseEuclid_bohrNeighborhoodModTwoPi {n : ℕ}
    (Ω : Finset (EuclideanSpace ℝ (Fin n))) {δ : ℝ} (hδ : 0 < δ) :
    IsRelativelyDenseEuclid (bohrNeighborhoodModTwoPi Ω δ) := by
  obtain ⟨η, hη, hsub⟩ := bohrNeighborhood_subset_bohrNeighborhoodModTwoPi Ω hδ
  exact (isRelativelyDenseEuclid_bohrNeighborhood Ω hη).mono hsub

/-! ### 3. Bogolyubov's Theorem on `ℤⁿ` -/

section BogolyubovInt
local notation:max "DualZN(" n ")" => PontryaginDual (Multiplicative (Fin n → ℤ))
local notation:max "ofZ(" x ")" => Multiplicative.ofAdd x
local notation:max "Box(" n ", " M ")" => Fin n → Fin M

private def bcfShift {n : ℕ} (a : Fin n → ℤ) (φ : (Fin n → ℤ) →ᵇ ℝ) : (Fin n → ℤ) →ᵇ ℝ :=
  φ.compContinuous ⟨fun m ↦ m + a, continuous_of_discreteTopology⟩

private lemma bcfShift_apply {n : ℕ} (a : Fin n → ℤ) (φ : (Fin n → ℤ) →ᵇ ℝ) (m : Fin n → ℤ) :
    bcfShift a φ m = φ (m + a) := rfl

private lemma exists_addInvariantMean (n : ℕ) : ∃ M : ((Fin n → ℤ) →ᵇ ℝ) →ₚ[ℝ] ℝ,
    M 1 = 1 ∧ ∀ (a : Fin n → ℤ) (φ : (Fin n → ℤ) →ᵇ ℝ), M (bcfShift a φ) = M φ := by
  let G := Multiplicative (Fin n → ℤ)
  obtain ⟨M₀, hM₀_one, hM₀_inv⟩ :=
    (TauCeti.amenable_iff_exists_boundedContinuousFunction_mean G).mp TauCeti.Amenable.of_commGroup
  let lift : ((Fin n → ℤ) →ᵇ ℝ) → (G →ᵇ ℝ) :=
    fun φ ↦ φ.compContinuous ⟨Multiplicative.toAdd, continuous_of_discreteTopology⟩
  refine ⟨{ toFun := fun φ ↦ M₀ (lift φ)
            map_add' := fun φ ψ ↦ by
              rw [show lift (φ + ψ) = lift φ + lift ψ by ext; simp [lift], map_add]
            map_smul' := fun r φ ↦ by
              rw [show lift (r • φ) = r • lift φ by ext; simp [lift], map_smul]; rfl
            monotone' := fun _ _ h ↦ OrderHomClass.mono M₀ fun x ↦ h x.toAdd },
    (congrArg M₀ (by ext; simp [lift] : lift 1 = 1)).trans hM₀_one, fun a φ ↦ ?_⟩
  have hshift : lift (bcfShift a φ) =
      (lift φ).compContinuous (ContinuousMap.mulLeft ((ofZ(a))⁻¹)⁻¹) := by
    ext x; simp only [lift, bcfShift, BoundedContinuousFunction.compContinuous_apply,
      ContinuousMap.coe_mk, inv_inv, add_comm]
    have hm : (ContinuousMap.mulLeft ofZ(a)) x = ofZ(a) * x := rfl; rw [hm, toAdd_mul, toAdd_ofAdd]
  exact (congrArg M₀ hshift).trans (hM₀_inv (ofZ(a))⁻¹ (lift φ))

private noncomputable def bcfInd {n : ℕ} (B : Set (Fin n → ℤ)) : (Fin n → ℤ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun m ↦ by classical exact if m ∈ B then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
    (fun _ _ ↦ by classical dsimp; split_ifs <;> norm_num)

private lemma bcfInd_nonneg {n : ℕ} (B : Set (Fin n → ℤ)) (m : Fin n → ℤ) : 0 ≤ bcfInd B m := by
  dsimp [bcfInd]; split_ifs <;> norm_num

private lemma bcfInd_ne_zero_mem {n : ℕ} {B : Set (Fin n → ℤ)} {m : Fin n → ℤ}
    (h : bcfInd B m ≠ 0) : m ∈ B := by
  dsimp [bcfInd] at h; split_ifs at h with hm
  · exact hm
  · exact False.elim (h rfl)

private lemma bcfInd_of_mem {n : ℕ} {B : Set (Fin n → ℤ)} {m : Fin n → ℤ} (hm : m ∈ B) :
    bcfInd B m = 1 := by dsimp [bcfInd]; split_ifs; rfl

private def boxVec {n M : ℕ} (u : Box(n, M)) : Fin n → ℤ := fun j ↦ (u j : ℤ)

private lemma mean_bcfInd_pos {n : ℕ} {B : Set (Fin n → ℤ)} (hB : IsRelativelyDenseInt B)
    (M : ((Fin n → ℤ) →ᵇ ℝ) →ₚ[ℝ] ℝ) (hM_one : M 1 = 1)
    (hM_inv : ∀ a φ, M (bcfShift a φ) = M φ) : 0 < M (bcfInd B) := by
  obtain ⟨L, _, hBL⟩ := hB
  let S : (Fin n → ℤ) →ᵇ ℝ := ∑ u : Box(n, 2 * L + 1), bcfShift (boxVec u) (bcfInd B)
  have hle : (1 : (Fin n → ℤ) →ᵇ ℝ) ≤ S := fun m ↦ by
    change (1 : ℝ) ≤ S m; obtain ⟨b, hbB, hbdist⟩ := hBL (fun j ↦ m j + (L : ℤ))
    have hnn : ∀ j, 0 ≤ b j - m j := fun j ↦ by linarith [(abs_le.mp (hbdist j)).1]
    have hlt : ∀ j, (b j - m j).toNat < 2 * L + 1 := fun j ↦ Int.ofNat_lt.mp (by
      rw [Int.toNat_of_nonneg (hnn j)]; push_cast; linarith [(abs_le.mp (hbdist j)).2])
    let u₀ : Box(n, 2 * L + 1) := fun j ↦ ⟨(b j - m j).toNat, hlt j⟩
    have hterm : bcfShift (boxVec u₀) (bcfInd B) m = 1 := by
      rw [bcfShift_apply, show m + boxVec u₀ = b by
        ext j; simp [boxVec, u₀, Int.toNat_of_nonneg (hnn j)], bcfInd_of_mem hbB]
    have hsum : S m = ∑ u : Box(n, 2 * L + 1), bcfShift (boxVec u) (bcfInd B) m := by simp [S]
    rw [hsum, ← hterm]; exact Finset.single_le_sum
      (f := fun u : Box(n, 2 * L + 1) ↦ bcfShift (boxVec u) (bcfInd B) m)
      (fun _ _ ↦ bcfInd_nonneg B _) (Finset.mem_univ u₀)
  have hM_le : (1 : ℝ) ≤ M S := hM_one ▸ OrderHomClass.mono M hle
  have hMS : M S = ((2 * L + 1 : ℕ) ^ n : ℝ) * M (bcfInd B) := by
    simp only [S, map_sum, hM_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (hMS ▸ hM_le)) (by positivity)

private lemma isPositiveDefiniteSub_corr {n : ℕ} (φ : (Fin n → ℤ) →ᵇ ℝ)
    (M : ((Fin n → ℤ) →ᵇ ℝ) →ₚ[ℝ] ℝ) (hM_inv : ∀ a ψ, M (bcfShift a ψ) = M ψ) :
    TauCeti.IsPositiveDefiniteSub (fun x : Fin n → ℤ ↦ (M (bcfShift x φ * φ) : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]; intro k c v
  have hshift : ∀ p q : Fin k,
      M (bcfShift (v p - v q) φ * φ) = M (bcfShift (v p) φ * bcfShift (v q) φ) := fun p q ↦
    (hM_inv (v q) (bcfShift (v p - v q) φ * φ)).symm.trans
      (congrArg M (by ext m; simp [bcfShift_apply, add_assoc]))
  simp_rw [hshift]; let Z : (Fin n → ℤ) → ℂ := fun m ↦ ∑ p : Fin k, c p * (φ (m + v p) : ℂ)
  let P : Fin k → Fin k → (Fin n → ℤ) →ᵇ ℝ := fun p q ↦ bcfShift (v p) φ * bcfShift (v q) φ
  let Qre : (Fin n → ℤ) →ᵇ ℝ := ∑ p, ∑ q, (c p * conj (c q)).re • P p q
  let Qim : (Fin n → ℤ) →ᵇ ℝ := ∑ p, ∑ q, (c p * conj (c q)).im • P p q
  have hZ : ∀ m, (Complex.normSq (Z m) : ℂ) =
      ∑ p, ∑ q, c p * conj (c q) * ((φ (m + v p) * φ (m + v q) : ℝ) : ℂ) := fun m ↦ by
    rw [← Complex.mul_conj]
    simp only [Z, map_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Complex.nonneg_iff]; refine ⟨?_, ?_⟩
  · rw [show (∑ p, ∑ q, c p * conj (c q) * (M (P p q) : ℂ)).re = M Qre by
      simp [Qre, map_sum, map_smul]]
    refine map_nonneg M fun m ↦ ?_
    have hQre : Qre m = Complex.normSq (Z m) := by
      simpa [Qre, P, bcfShift_apply] using (congrArg Complex.re (hZ m)).symm
    change 0 ≤ Qre m; exact hQre ▸ Complex.normSq_nonneg _
  · rw [show (∑ p, ∑ q, c p * conj (c q) * (M (P p q) : ℂ)).im = M Qim by
      simp [Qim, map_sum, map_smul]]
    rw [show Qim = 0 by ext m; simpa [Qim, P, bcfShift_apply] using
      (congrArg Complex.im (hZ m)).symm, map_zero]

private lemma corr_fejer_lower_bound {n : ℕ} (φ : (Fin n → ℤ) →ᵇ ℝ)
    (M : ((Fin n → ℤ) →ᵇ ℝ) →ₚ[ℝ] ℝ) (hM_one : M 1 = 1)
    (hM_inv : ∀ a ψ, M (bcfShift a ψ) = M ψ) (N : ℕ) : (M φ) ^ 2 ≤ (((N + 1 : ℝ) ^ n) ^ 2)⁻¹ *
      ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1), M (bcfShift (boxVec u - boxVec v) φ * φ) := by
  set K : ℝ := (N + 1 : ℝ) ^ n; have hK : 0 < K := by positivity
  let S : (Fin n → ℤ) →ᵇ ℝ := K⁻¹ • ∑ u : Box(n, N + 1), bcfShift (boxVec u) φ
  have hMS : M S = M φ := by
    simp only [S, map_smul, map_sum, hM_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [show (((N + 1) ^ n : ℕ) : ℝ) = K by simp [K], inv_mul_cancel_left₀ hK.ne']
  set α : ℝ := M φ
  have hsq : 0 ≤ M ((S - α • (1 : (Fin n → ℤ) →ᵇ ℝ)) * (S - α • 1)) := map_nonneg M fun m ↦ by
    change 0 ≤ ((S - α • (1 : (Fin n → ℤ) →ᵇ ℝ)) m) * ((S - α • 1) m); exact mul_self_nonneg _
  have hexp : (S - α • (1 : (Fin n → ℤ) →ᵇ ℝ)) * (S - α • 1) = S * S - (2 * α) • S + (α ^ 2) • 1 :=
    by ext m; change (S m - α * 1) * (S m - α * 1) = S m * S m - (2 * α) * S m + α ^ 2 * 1; ring
  have h2 : M ((2 * α) • S) = (2 * α) * M S := by rw [map_smul, smul_eq_mul]
  have h3 : M ((α ^ 2) • (1 : (Fin n → ℤ) →ᵇ ℝ)) = α ^ 2 * M 1 := by rw [map_smul, smul_eq_mul]
  have hlin : M ((S - α • (1 : (Fin n → ℤ) →ᵇ ℝ)) * (S - α • 1)) =
      M (S * S) - (2 * α) * M S + α ^ 2 * M 1 := by rw [hexp, map_add, map_sub, h2, h3]
  rw [hMS, hM_one] at hlin
  have hSS : S * S = (K ^ 2)⁻¹ • ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
      bcfShift (boxVec u) φ * bcfShift (boxVec v) φ := by
    ext m; change S m * S m = (K ^ 2)⁻¹ *
      (∑ u, ∑ v, bcfShift (boxVec u) φ * bcfShift (boxVec v) φ) m
    simp only [S, smul_apply, FunLike.coe_sum, Finset.sum_apply, mul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, show K⁻¹ * K⁻¹ = (K ^ 2)⁻¹ by ring, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hMSS : M (S * S) = (K ^ 2)⁻¹ * ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
      M (bcfShift (boxVec u - boxVec v) φ * φ) := by
    rw [hSS, map_smul, smul_eq_mul, map_sum]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← show bcfShift (boxVec v) (bcfShift (boxVec u - boxVec v) φ * φ) =
      bcfShift (boxVec u) φ * bcfShift (boxVec v) φ by ext m; simp [bcfShift_apply, add_assoc],
      hM_inv]
  linarith

private noncomputable def charAngle {n : ℕ} (χ : DualZN(n)) : Fin n → ℝ :=
  fun j ↦ Complex.arg (χ ofZ(Pi.single j 1) : ℂ)

private lemma char_eval_eq_prod {n : ℕ} (χ : DualZN(n)) (m : Fin n → ℤ) :
    (χ ofZ(m) : ℂ) = ∏ j : Fin n, (χ ofZ(Pi.single j 1) : ℂ) ^ (m j) := by
  have hsum : ∀ s : Finset (Fin n), (χ ofZ(∑ j ∈ s, m j • Pi.single j (1 : ℤ)) : ℂ) =
      ∏ j ∈ s, (χ ofZ(Pi.single j 1) : ℂ) ^ (m j) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ofAdd_add, map_mul, Circle.coe_mul, ih,
        ofAdd_zsmul, map_zpow, Circle.coe_zpow]
  conv_lhs => rw [show m = ∑ j : Fin n, m j • Pi.single j (1 : ℤ) by ext i; simp [Pi.single_apply]]
  exact hsum Finset.univ

private lemma char_eval_eq_exp_charAngle {n : ℕ} (χ : DualZN(n)) (m : Fin n → ℤ) :
    (χ ofZ(m) : ℂ) = Complex.exp (Complex.I * (∑ j : Fin n, charAngle χ j * (m j : ℝ) : ℝ)) := by
  rw [char_eval_eq_prod]; have hc : ∀ j : Fin n, (χ ofZ(Pi.single j 1) : ℂ) ^ (m j) =
      Complex.exp (Complex.I * (charAngle χ j * (m j : ℝ) : ℝ)) := fun j ↦ by
    set z : Circle := χ ofZ(Pi.single j 1); have h1 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h1; rw [← h1, ← Complex.exp_intCast_mul]
    congr 1; dsimp [charAngle, z]; simp only [Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  simp_rw [hc, ← Complex.exp_sum]; congr 1
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]

private noncomputable def fejer {n : ℕ} (N : ℕ) (χ : DualZN(n)) : ℝ :=
  ‖((((N + 1 : ℝ) ^ n : ℝ) : ℂ))⁻¹ * ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ)‖ ^ 2

private lemma fejer_def {n : ℕ} (N : ℕ) (χ : DualZN(n)) : fejer N χ =
    ‖((((N + 1 : ℝ) ^ n : ℝ) : ℂ))⁻¹ * ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ)‖ ^ 2 := rfl

private lemma continuous_fejer {n : ℕ} (N : ℕ) : Continuous (fejer (n := n) N) := by
  unfold fejer; fun_prop

private lemma fejer_nonneg {n : ℕ} (N : ℕ) (χ : DualZN(n)) : 0 ≤ fejer N χ := sq_nonneg _

private lemma fejer_le_one {n : ℕ} (N : ℕ) (χ : DualZN(n)) : fejer N χ ≤ 1 := by
  rw [fejer_def]; set K : ℝ := (N + 1 : ℝ) ^ n; have hK : 0 < K := by positivity
  have hs : ‖∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ)‖ ≤ K :=
    (norm_sum_le _ _).trans_eq (by simp [K, Circle.norm_coe])
  have hn : ‖(K : ℂ)⁻¹ * ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hK.le]; exact inv_mul_le_one_of_le₀ hs hK.le
  nlinarith [norm_nonneg ((K : ℂ)⁻¹ * ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ))]

private lemma fejer_eq_double_sum {n : ℕ} (N : ℕ) (χ : DualZN(n)) : (fejer N χ : ℂ) =
    ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹ * ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
      (χ ofZ(boxVec u - boxVec v) : ℂ) := by
  rw [fejer_def]; set S : ℂ := ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ)
  set K : ℝ := (N + 1 : ℝ) ^ n
  rw [show ((‖(K : ℂ)⁻¹ * S‖ ^ 2 : ℝ) : ℂ) = ((K : ℂ)⁻¹ * S) * conj ((K : ℂ)⁻¹ * S) by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj], map_mul, map_inv₀, Complex.conj_ofReal]
  have hSS : S * conj S = ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
      (χ ofZ(boxVec u - boxVec v) : ℂ) := by
    simp only [S, map_sum]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← map_inv, ← map_mul, ← ofAdd_neg,
      ← ofAdd_add, sub_eq_add_neg]
  rw [show (K : ℂ)⁻¹ * S * ((K : ℂ)⁻¹ * conj S) = (((K ^ 2 : ℝ) : ℂ))⁻¹ * (S * conj S) by
    push_cast; ring, hSS]

private lemma tendsto_fejer {n : ℕ} (χ : DualZN(n)) :
    Tendsto (fun N ↦ fejer N χ) atTop (𝓝 (by classical exact if χ = 1 then 1 else 0)) := by
  classical
  by_cases hχ : χ = 1
  · subst hχ; simp only [↓reduceIte]
    have heq : ∀ N : ℕ, fejer N (1 : DualZN(n)) = 1 := fun N ↦ by
      rw [fejer_def]; set K : ℝ := (N + 1 : ℝ) ^ n; have hK_pos : 0 < K := by positivity
      have hs1 : ∑ u : Box(n, N + 1), ((1 : DualZN(n)) ofZ(boxVec u) : ℂ) = (K : ℂ) := by simp [K]
      rw [hs1, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hK_pos.ne')]; norm_num
    simp_rw [heq]; exact tendsto_const_nhds
  · simp only [hχ, ↓reduceIte]
    have hex_j : ∃ j₀ : Fin n, χ ofZ(Pi.single j₀ 1) ≠ 1 := by
      by_contra hall; push Not at hall; apply hχ; ext x
      rw [PontryaginDual.one_apply, Circle.coe_one, ← ofAdd_toAdd x, char_eval_eq_prod]; simp [hall]
    obtain ⟨j₀, hj₀⟩ := hex_j; set z₀ : ℂ := (χ ofZ(Pi.single j₀ 1) : ℂ)
    have hz₀_ne : z₀ ≠ 1 := fun h1 ↦ hj₀ (Subtype.ext h1)
    have hprod : ∀ N : ℕ, ((((N + 1 : ℝ) ^ n : ℝ) : ℂ))⁻¹ *
        ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ) = ∏ j : Fin n, (((N + 1 : ℝ) : ℂ)⁻¹ *
          ∑ k : Fin (N + 1), (χ ofZ(Pi.single j 1) : ℂ) ^ (k : ℕ)) := fun N ↦ by
      have hs : ∑ u : Box(n, N + 1), (χ ofZ(boxVec u) : ℂ) =
          ∏ j : Fin n, ∑ k : Fin (N + 1), (χ ofZ(Pi.single j 1) : ℂ) ^ (k : ℕ) := by
        rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [char_eval_eq_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp [boxVec]
      rw [hs, Finset.prod_mul_distrib]; simp
    have hbound : ∀ N : ℕ, fejer N χ ≤ ((2 / ‖z₀ - 1‖) * ((N : ℝ) + 1)⁻¹) ^ 2 := fun N ↦ by
      rw [fejer_def, hprod N, norm_prod]; have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hfac : ∀ j : Fin n,
          ‖(((N + 1 : ℝ) : ℂ)⁻¹ * ∑ k : Fin (N + 1), (χ ofZ(Pi.single j 1) : ℂ) ^ (k : ℕ))‖ ≤ 1 :=
        fun j ↦ by
          rw [norm_mul, norm_inv, Complex.norm_of_nonneg hN.le]
          exact inv_mul_le_one_of_le₀
            ((norm_sum_le _ _).trans_eq (by simp [Circle.norm_coe])) hN.le
      have hj₀ : ‖(((N + 1 : ℝ) : ℂ)⁻¹ * ∑ k : Fin (N + 1), z₀ ^ (k : ℕ))‖ ≤
          (2 / ‖z₀ - 1‖) * ((N : ℝ) + 1)⁻¹ := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ z₀ ^ m) (N + 1), geom_sum_eq hz₀_ne, norm_mul,
          norm_inv, Complex.norm_of_nonneg hN.le, norm_div]
        have hnum : ‖z₀ ^ (N + 1) - 1‖ ≤ 2 := (norm_sub_le _ _).trans_eq
          (by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]; norm_num)
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (norm_nonneg _))
          (inv_nonneg.mpr hN.le)).trans_eq (mul_comm _ _)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase := Finset.prod_le_one₀ (s := Finset.univ.erase j₀)
        (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hfac j)
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        ((mul_le_of_le_one_right (norm_nonneg _) herase).trans hj₀) 2
    have h1 : Tendsto (fun N : ℕ ↦ (2 / ‖z₀ - 1‖) * ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := 2 / ‖z₀ - 1‖)).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    exact squeeze_zero (fun N ↦ fejer_nonneg N χ) hbound (by simpa using h1.pow 2)

private lemma continuous_evalC {n : ℕ} (x : Fin n → ℤ) :
    Continuous (fun χ : DualZN(n) ↦ (χ ofZ(x) : ℂ)) :=
  TauCeti.PontryaginDual.continuous_coe_eval_const _

private lemma continuous_finset_sum_aux {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_of_continuous {X ι E : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hint : ∀ g : X → E, Continuous g → Integrable g μ := fun g hg ↦
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hint _ (hf a (Finset.mem_insert_self a s)))
      (hint _ (continuous_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pontryagin_fejer_limit {n : ℕ} [MeasurableSpace (DualZN(n))] [BorelSpace (DualZN(n))]
    (μ : FiniteMeasure (DualZN(n))) (g : (Fin n → ℤ) → ℂ)
    (hg_int : ∀ x, g x = ∫ χ, (χ ofZ(x) : ℂ) ∂μ.toMeasure) :
    AEStronglyMeasurable (fun χ ↦ μ.toMeasure.real {χ}) μ.toMeasure ∧
      (∀ N, ((∫ ψ, fejer N ψ ∂μ.toMeasure : ℝ) : ℂ) = ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1), g (boxVec u - boxVec v)) ∧
      ∀ m : Fin n → ℤ, Tendsto (fun N : ℕ ↦ ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹ *
        ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
          g (m - (boxVec u - boxVec v)) * g (boxVec u - boxVec v)) atTop
        (𝓝 (∫ χ, (χ ofZ(m) : ℂ) * (μ.toMeasure.real {χ} : ℂ) ∂μ.toMeasure)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ψ, fejer N ψ ∂μ.toMeasure) atTop (𝓝 (μ.toMeasure.real {1})) := by
  let w : DualZN(n) → ℝ := fun χ ↦ μ.toMeasure.real {χ}
  let W : ℕ → DualZN(n) → ℝ := fun N χ ↦ ∫ ψ, fejer N (χ⁻¹ * ψ) ∂μ.toMeasure
  have hW_tendsto : ∀ χ₀, Tendsto (fun N ↦ W N χ₀) atTop (𝓝 (w χ₀)) := fun χ₀ ↦ by
    have hlim : ∀ ψ, Tendsto (fun N ↦ fejer N (χ₀⁻¹ * ψ)) atTop
        (𝓝 (Set.indicator {χ₀} (fun _ ↦ (1 : ℝ)) ψ)) := fun ψ ↦ by
      by_cases hψ : ψ = χ₀
      · rw [hψ, Set.indicator_of_mem (Set.mem_singleton χ₀), inv_mul_cancel]
        simpa using tendsto_fejer (1 : DualZN(n))
      · have hnot : ψ ∉ ({χ₀} : Set (DualZN(n))) := hψ
        have hne : χ₀⁻¹ * ψ ≠ 1 := by rwa [ne_eq, inv_mul_eq_one, eq_comm]
        rw [Set.indicator_of_notMem hnot]; simpa [hne] using tendsto_fejer (χ₀⁻¹ * ψ)
    have hmeas : ∀ N, AEStronglyMeasurable (fun ψ ↦ fejer N (χ₀⁻¹ * ψ)) μ.toMeasure := fun N ↦
      ((continuous_fejer N).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    have hdom : ∀ N, ∀ᵐ ψ ∂μ.toMeasure, ‖fejer N (χ₀⁻¹ * ψ)‖ ≤ (1 : ℝ) := fun N ↦ .of_forall fun _ ↦
      by rw [Real.norm_of_nonneg (fejer_nonneg N _)]; exact fejer_le_one N _
    have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
      (integrable_const 1) hdom (.of_forall hlim)
    have hind : ∫ ψ, Set.indicator {χ₀} (fun _ ↦ (1 : ℝ)) ψ ∂μ.toMeasure = w χ₀ := by simp [w]
    rwa [hind] at ht
  have hW_eq : ∀ (N : ℕ) (χ : DualZN(n)), (W N χ : ℂ) = ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1),
        conj (χ ofZ(boxVec u - boxVec v) : ℂ) * g (boxVec u - boxVec v) := fun N χ ↦ by
    rw [show (W N χ : ℂ) = ∫ ψ, (fejer N (χ⁻¹ * ψ) : ℂ) ∂μ.toMeasure from
      (integral_ofReal (f := fun ψ ↦ fejer N (χ⁻¹ * ψ))).symm]; simp_rw [fejer_eq_double_sum N]
    have hc : ∀ u v : Box(n, N + 1), Continuous (fun ψ : DualZN(n) ↦
        ((χ⁻¹ * ψ) ofZ(boxVec u - boxVec v) : ℂ)) :=
      fun _ _ ↦ (continuous_evalC _).comp (continuous_const.mul continuous_id)
    rw [integral_const_mul, integral_finset_sum_of_continuous _ fun u _ ↦
      continuous_finset_sum_aux _ fun v _ ↦ hc u v]; congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finset_sum_of_continuous _ fun v _ ↦ hc u v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_; set y := boxVec u - boxVec v
    have hm : ∀ ψ : DualZN(n), ((χ⁻¹ * ψ) ofZ(y) : ℂ) = conj (χ ofZ(y) : ℂ) * (ψ ofZ(y) : ℂ) :=
      fun ψ ↦ by rw [show (χ⁻¹ * ψ) _ = (χ _)⁻¹ * ψ _ from rfl, Circle.coe_mul,
        Circle.coe_inv_eq_conj]
    simp_rw [hm, integral_const_mul, ← hg_int y]
  have hW_cont : ∀ N, Continuous (W N) := fun N ↦ by
    have hc : Continuous fun χ ↦ (W N χ : ℂ) := by
      simp_rw [hW_eq N]; exact continuous_const.mul (continuous_finset_sum_aux _ fun _ _ ↦
        continuous_finset_sum_aux _ fun _ _ ↦
          (Complex.continuous_conj.comp (continuous_evalC _)).mul continuous_const)
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hc
  have hW_nn : ∀ N χ, 0 ≤ W N χ := fun N _ ↦ integral_nonneg fun _ ↦ fejer_nonneg N _
  have hW_le : ∀ N χ, W N χ ≤ μ.toMeasure.real Set.univ := fun N χ ↦
    (integral_mono_ae (((continuous_fejer N).comp
      (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (integrable_const 1) (.of_forall fun _ ↦ fejer_le_one N _)).trans_eq (by simp)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (hW_cont N).aestronglyMeasurable)
    (.of_forall hW_tendsto), fun N ↦ ?_, fun m ↦ ⟨?_, by simpa [W, w] using hW_tendsto 1⟩⟩
  · simpa [W, PontryaginDual.one_apply, Circle.coe_one] using hW_eq N 1
  · have hH_eq : ∀ N : ℕ, ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹ * ∑ u : Box(n, N + 1),
        ∑ v : Box(n, N + 1), g (m - (boxVec u - boxVec v)) * g (boxVec u - boxVec v) =
          ∫ χ, (χ ofZ(m) : ℂ) * (W N χ : ℂ) ∂μ.toMeasure := fun N ↦ by
      have hc : ∀ u v : Box(n, N + 1), Continuous (fun χ : DualZN(n) ↦ (χ ofZ(m) : ℂ) *
          conj (χ ofZ(boxVec u - boxVec v) : ℂ) * g (boxVec u - boxVec v)) := fun _ _ ↦
        ((continuous_evalC _).mul (Complex.continuous_conj.comp (continuous_evalC _))).mul
          continuous_const
      simp_rw [hW_eq N, ← mul_assoc, mul_comm _ ((((N + 1 : ℝ) ^ n) ^ 2 : ℝ) : ℂ)⁻¹, mul_assoc]
      rw [integral_const_mul]; congr 1; simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [integral_finset_sum_of_continuous _ fun u _ ↦
        continuous_finset_sum_aux _ fun v _ ↦ hc u v]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_finset_sum_of_continuous _ fun v _ ↦ hc u v]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; set y := boxVec u - boxVec v
      have hsub : ∀ χ : DualZN(n), (χ ofZ(m) : ℂ) * conj (χ ofZ(y) : ℂ) = (χ ofZ(m - y) : ℂ) :=
        fun χ ↦ by rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← map_inv, ← map_mul,
          ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
      simp_rw [hsub, integral_mul_const, ← hg_int (m - y)]
    simp_rw [hH_eq]; exact tendsto_integral_of_dominated_convergence (fun _ ↦ μ.toMeasure.real univ)
      (fun N ↦ ((continuous_evalC _).mul
        (Complex.continuous_ofReal.comp (hW_cont N))).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ .of_forall fun χ ↦ by
        rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg (hW_nn N χ)]
        exact hW_le N χ)
      (.of_forall fun χ ↦ tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (hW_tendsto χ)))

private lemma exists_finset_atoms_gt {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (hw_aesm : AEStronglyMeasurable (fun x ↦ ν.real {x}) ν)
    (hw_int : Integrable (fun x ↦ ν.real {x}) ν) (hc₀_pos : 0 < ∫ x, ν.real {x} ∂ν) :
    ∃ F : Finset X, MeasurableSet (F : Set X) ∧
      (3 / 4 : ℝ) * (∫ x, ν.real {x} ∂ν) < ∫ x in (F : Set X), ν.real {x} ∂ν ∧
      ∫ x in (F : Set X)ᶜ, ν.real {x} ∂ν < (1 / 4 : ℝ) * (∫ x, ν.real {x} ∂ν) := by
  classical let w : X → ℝ := fun x ↦ ν.real {x}; set c₀ : ℝ := ∫ x, w x ∂ν
  let S_atom : ℕ → Set X := fun k ↦ {x | ((k : ℝ) + 1)⁻¹ ≤ w x}
  have hS_fin : ∀ k : ℕ, (S_atom k).Finite := fun k ↦
    (MeasureTheory.Measure.finite_const_le_meas_of_disjoint_iUnion ν
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
      (As := fun x : X ↦ ({x} : Set X)) (fun _ ↦ isClosed_singleton.measurableSet)
      (fun _ _ hne ↦ Set.disjoint_singleton.mpr hne) (measure_ne_top ν _)).subset fun x hx ↦ by
        have hle := ENNReal.ofReal_le_ofReal hx; dsimp only [w] at hle
        rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν {x})] at hle
  have hS_meas : ∀ k, MeasurableSet (S_atom k) := fun k ↦ (hS_fin k).isClosed.measurableSet
  have hS_tendsto : Tendsto (fun k ↦ ∫ x, Set.indicator (S_atom k) w x ∂ν) atTop (𝓝 c₀) := by
    refine tendsto_integral_of_dominated_convergence w (fun k ↦ hw_aesm.indicator (hS_meas k))
      hw_int (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ S_atom k <;> simp [hx, Real.norm_of_nonneg measureReal_nonneg, w]
    · by_cases hw0 : w x = 0
      · have hnot : ∀ k, x ∉ S_atom k := fun k hk ↦ by
          linarith [(by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹),
            (show ((k : ℝ) + 1)⁻¹ ≤ w x from hk)]
        simp [hnot, hw0]
      · have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hev := (ht0.eventually (gt_mem_nhds
          (lt_of_le_of_ne measureReal_nonneg (Ne.symm hw0)))).mono fun _ hk ↦ hk.le
        exact Tendsto.congr' (hev.mono fun _ hk ↦ (Set.indicator_of_mem hk w).symm)
          tendsto_const_nhds
  obtain ⟨k₀, hk₀⟩ :=
    (hS_tendsto.eventually (lt_mem_nhds (by linarith : (3 / 4 : ℝ) * c₀ < c₀))).exists
  let F : Finset X := (hS_fin k₀).toFinset
  have hF_coe : (F : Set X) = S_atom k₀ := (hS_fin k₀).coe_toFinset
  have hF_meas : MeasurableSet (F : Set X) := hF_coe ▸ hS_meas k₀
  have hAF : (3 / 4 : ℝ) * c₀ < ∫ x in (F : Set X), w x ∂ν := by
    rwa [← integral_indicator hF_meas, hF_coe]
  exact ⟨F, hF_meas, hAF, by linarith [integral_add_compl hF_meas hw_int]⟩

/-- **Bogolyubov's theorem on `ℤⁿ`.** For every relatively dense subset `B ⊆ Fin n → ℤ`, there
exist a finite set of frequency vectors `Θ ⊆ Fin n → ℝ` and a chordal radius `η > 0` such that
every `m : Fin n → ℤ` in the corresponding Bohr neighborhood belongs to `(B - B) + (B - B)`. -/
theorem bogolyubov_int_pi {n : ℕ} {B : Set (Fin n → ℤ)} (hB : IsRelativelyDenseInt B) :
    ∃ (Θ : Finset (Fin n → ℝ)) (η : ℝ), 0 < η ∧ ∀ m : Fin n → ℤ,
      (∀ θ ∈ Θ, ‖Complex.exp (Complex.I * (∑ j, θ j * (m j : ℝ) : ℝ)) - 1‖ < η) →
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, m = b₁ - b₂ + b₃ - b₄ := by
  classical obtain ⟨M, hM_one, hM_inv⟩ := exists_addInvariantMean n
  let φ : (Fin n → ℤ) →ᵇ ℝ := bcfInd B; have hα_pos : 0 < M φ := mean_bcfInd_pos hB M hM_one hM_inv
  let corr : (Fin n → ℤ) → ℝ := fun x ↦ M (bcfShift x φ * φ)
  let g : (Fin n → ℤ) → ℂ := fun x ↦ (corr x : ℂ)
  have hg_supp : ∀ x, g x ≠ 0 → ∃ b₁ ∈ B, ∃ b₂ ∈ B, x = b₁ - b₂ := fun x hgx ↦ by
    have hprod_ne : bcfShift x φ * φ ≠ 0 := fun h0 ↦ hgx (by simp [g, corr, h0])
    have hex_m : ∃ m, (bcfShift x φ * φ) m ≠ 0 := by
      by_contra hall; push Not at hall; exact hprod_ne (BoundedContinuousFunction.ext hall)
    obtain ⟨m, hm⟩ := hex_m; rw [mul_apply, bcfShift_apply] at hm
    exact ⟨m + x, bcfInd_ne_zero_mem (left_ne_zero_of_mul hm),
      m, bcfInd_ne_zero_mem (right_ne_zero_of_mul hm), by abel⟩
  let _ : MeasurableSpace (DualZN(n)) := borel _; have _ : BorelSpace (DualZN(n)) := ⟨rfl⟩
  obtain ⟨μ, _, hμ_eq⟩ := (TauCeti.isPositiveDefiniteSub_iff_exists_pontryaginMeasureTransform_eq
    g).mp (isPositiveDefiniteSub_corr φ M hM_inv)
  obtain ⟨hw_aesm, hW1_eq, hconv⟩ := pontryagin_fejer_limit μ g fun x ↦ by
    rw [← hμ_eq, FiniteMeasure.pontryaginMeasureTransform_apply]
  have hμ_one_ge : (M φ) ^ 2 ≤ μ.toMeasure.real {1} :=
    ge_of_tendsto (hconv 0).2 (Eventually.of_forall fun N ↦ by
      have heq : ∫ ψ, fejer N ψ ∂μ.toMeasure = (((N + 1 : ℝ) ^ n) ^ 2)⁻¹ *
          ∑ u : Box(n, N + 1), ∑ v : Box(n, N + 1), corr (boxVec u - boxVec v) :=
        Complex.ofReal_injective (by rw [hW1_eq N]; simp [g])
      rw [heq]; exact corr_fejer_lower_bound φ M hM_one hM_inv N)
  have hw_int : Integrable (fun χ ↦ μ.toMeasure.real {χ}) μ.toMeasure :=
    (integrable_const (μ.toMeasure.real Set.univ)).mono' hw_aesm (.of_forall fun χ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (Set.subset_univ _))
  have hc₀_pos : 0 < ∫ χ, μ.toMeasure.real {χ} ∂μ.toMeasure := by
    have hsub := setIntegral_le_integral (s := ({1} : Set (DualZN(n)))) hw_int
      (.of_forall fun _ ↦ measureReal_nonneg)
    have h1 : ∫ χ in ({1} : Set (DualZN(n))), μ.toMeasure.real {χ} ∂μ.toMeasure =
        (μ.toMeasure.real {1}) ^ 2 := by
      rw [setIntegral_congr_fun (measurableSet_singleton 1) (g := fun _ ↦ μ.toMeasure.real {1})
        fun χ hχ ↦ by rw [Set.mem_singleton_iff.mp hχ], setIntegral_const, smul_eq_mul]; ring
    linarith [sq_pos_of_pos ((sq_pos_of_pos hα_pos).trans_le hμ_one_ge)]
  obtain ⟨F, hF_meas, hAF, hBF⟩ := exists_finset_atoms_gt μ.toMeasure hw_aesm hw_int hc₀_pos
  refine ⟨F.image charAngle, 1 / 4, by norm_num, fun m hm_bohr ↦ ?_⟩
  have hchar_F : ∀ χ ∈ F, (3 / 4 : ℝ) ≤ (χ ofZ(m) : ℂ).re := fun χ hχF ↦ by
    have hlt : ‖(χ ofZ(m) : ℂ) - 1‖ < 1 / 4 := by
      rw [char_eval_eq_exp_charAngle]
      exact hm_bohr (charAngle χ) (Finset.mem_image_of_mem charAngle hχF)
    have hre : |(χ ofZ(m) : ℂ).re - 1| ≤ ‖(χ ofZ(m) : ℂ) - 1‖ := by
      simpa using Complex.abs_re_le_norm ((χ ofZ(m) : ℂ) - 1)
    linarith [(abs_le.mp (hre.trans hlt.le)).1]
  let f_re : DualZN(n) → ℝ := fun χ ↦ (χ ofZ(m) : ℂ).re * μ.toMeasure.real {χ}
  have hf_re_int : Integrable f_re μ.toMeasure :=
    hw_int.mono' (((Complex.continuous_re.comp (continuous_evalC _)).aestronglyMeasurable).mul
      hw_aesm) (.of_forall fun χ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
        exact mul_le_of_le_one_left measureReal_nonneg
          ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)))
  have hre_pos : 0 < (∫ χ, (χ ofZ(m) : ℂ) * (μ.toMeasure.real {χ} : ℂ) ∂μ.toMeasure).re := by
    have hint_prod : Integrable (fun χ ↦ (χ ofZ(m) : ℂ) * (μ.toMeasure.real {χ} : ℂ)) μ.toMeasure :=
      hw_int.mono' ((continuous_evalC _).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hw_aesm.aemeasurable))
        (.of_forall fun χ ↦ by
          rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg measureReal_nonneg])
    have hre_eq : (∫ χ, (χ ofZ(m) : ℂ) * (μ.toMeasure.real {χ} : ℂ) ∂μ.toMeasure).re =
        ∫ χ, f_re χ ∂μ.toMeasure := by
      simpa [f_re] using (Complex.reCLM.integral_comp_comm hint_prod).symm
    rw [hre_eq, ← integral_add_compl hF_meas hf_re_int]
    have h1 : (3 / 4 : ℝ) * (∫ χ in (F : Set _), μ.toMeasure.real {χ} ∂μ.toMeasure) ≤
        ∫ χ in (F : Set _), f_re χ ∂μ.toMeasure := by
      rw [← integral_const_mul]; exact setIntegral_mono_on (hw_int.const_mul (3 / 4)).integrableOn
        hf_re_int.integrableOn hF_meas fun χ hχ ↦ mul_le_mul_of_nonneg_right
          (hchar_F χ (Finset.mem_coe.mp hχ)) measureReal_nonneg
    have h2 : -(∫ χ in (F : Set _)ᶜ, μ.toMeasure.real {χ} ∂μ.toMeasure) ≤
        ∫ χ in (F : Set _)ᶜ, f_re χ ∂μ.toMeasure := by
      rw [← integral_neg]; exact setIntegral_mono_on hw_int.neg.integrableOn hf_re_int.integrableOn
        hF_meas.compl fun χ _ ↦ by
          dsimp only [f_re]; have hge : -1 ≤ (χ ofZ(m) : ℂ).re :=
            (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe (χ ofZ(m))))).1
          nlinarith [(measureReal_nonneg : 0 ≤ μ.toMeasure.real {χ})]
    linarith
  obtain ⟨N₀, hN₀⟩ := ((Complex.continuous_re.continuousAt.tendsto.comp
    (hconv m).1).eventually (lt_mem_nhds hre_pos)).exists
  have hex_uv : ∃ u v : Box(n, N₀ + 1),
      g (m - (boxVec u - boxVec v)) * g (boxVec u - boxVec v) ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hN₀
  obtain ⟨u, v, huv⟩ := hex_uv
  obtain ⟨b₁, hb₁, b₂, hb₂, h12⟩ := hg_supp _ (left_ne_zero_of_mul huv)
  obtain ⟨b₃, hb₃, b₄, hb₄, h34⟩ := hg_supp _ (right_ne_zero_of_mul huv)
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, b₄, hb₄, ?_⟩
  calc m = (m - (boxVec u - boxVec v)) + (boxVec u - boxVec v) := by abel
    _ = b₁ - b₂ + b₃ - b₄ := by rw [h12, h34]; abel

end BogolyubovInt

/-! ### 4. Bogolyubov's Theorem on `ℝⁿ` -/

private lemma discretize_isRelativelyDenseInt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsRelativelyDenseEuclid A) {h : ℝ} (hh_pos : 0 < h) :
    IsRelativelyDenseInt
      {m : Fin n → ℤ | ∃ a ∈ A, ∀ j : Fin n, (m j : ℝ) * h ≤ a j ∧ a j < ((m j : ℝ) + 1) * h} := by
  obtain ⟨l, _, hAl⟩ := hA; let L : ℕ := ⌈l / h⌉₊ + 1; refine ⟨L, Nat.succ_pos _, fun m₀ ↦ ?_⟩
  let t₀ : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ (m₀ j : ℝ) * h
  obtain ⟨a, haA, haball⟩ := hAl t₀; let b : Fin n → ℤ := fun j ↦ ⌊a j / h⌋
  refine ⟨b, ⟨a, haA, fun j ↦ ⟨?_, ?_⟩⟩, fun j ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_right (Int.floor_le (a j / h)) hh_pos.le
    rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
  · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (a j / h)) hh_pos
    rwa [div_mul_cancel₀ _ hh_pos.ne'] at this
  · have hball : ‖a - t₀‖ ≤ l := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp haball
    have hcoord : |a j - (m₀ j : ℝ) * h| ≤ l := by
      simpa [t₀] using (PiLp.norm_apply_le (a - t₀) j).trans hball
    have hdiv : |a j / h - (m₀ j : ℝ)| ≤ l / h := by
      rw [show a j / h - (m₀ j : ℝ) = (a j - (m₀ j : ℝ) * h) / h by
        rw [sub_div, mul_div_cancel_right₀ _ hh_pos.ne'], abs_div, abs_of_pos hh_pos]
      exact div_le_div_of_nonneg_right hcoord hh_pos.le
    have hfl : |(b j : ℝ) - a j / h| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one (a j / h)], by linarith [Int.floor_le (a j / h)]⟩
    have hreal : |((b j - m₀ j : ℤ) : ℝ)| ≤ (L : ℝ) := by
      calc |((b j - m₀ j : ℤ) : ℝ)|
          = |((b j : ℝ) - a j / h) + (a j / h - (m₀ j : ℝ))| := by push_cast; ring_nf
        _ ≤ 1 + (⌈l / h⌉₊ : ℝ) := (abs_add_le _ _).trans
          (add_le_add hfl (hdiv.trans (Nat.le_ceil (l / h))))
        _ = (L : ℝ) := by dsimp [L]; push_cast; ring
    have habsZ : ((|b j - m₀ j| : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by
      simpa only [Int.cast_abs, Int.cast_natCast] using hreal
    exact Int.cast_le.mp habsZ

/-- **Bogolyubov's theorem on `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`).** For every relatively dense
subset `A ⊆ EuclideanSpace ℝ (Fin n)` and every error radius `δ > 0`, there exist a finite set of
frequencies `Ω ⊆ EuclideanSpace ℝ (Fin n)` and a chordal radius `η > 0` such that every shift
`τ ∈ bohrNeighborhood Ω η` admits a decomposition `τ = a₁ - a₂ + a₃ - a₄ + z` with
`a₁, a₂, a₃, a₄ ∈ A` and `z ∈ Metric.closedBall 0 δ`. -/
theorem bogolyubov_euclidean {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsRelativelyDenseEuclid A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Finset (EuclideanSpace ℝ (Fin n))) (η : ℝ), 0 < η ∧ ∀ τ ∈ bohrNeighborhood Ω η,
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
        ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ, τ = a₁ - a₂ + a₃ - a₄ + z := by
  classical have hdenom_pos : 0 < 10 * Real.sqrt n + 1 := by positivity
  set h : ℝ := δ / (10 * Real.sqrt n + 1); have hh_pos : 0 < h := div_pos hδ hdenom_pos
  obtain ⟨Θ, η₀, hη₀_pos, hΘ⟩ := bogolyubov_int_pi (discretize_isRelativelyDenseInt hA hh_pos)
  let MΘ : ℝ := 1 + ∑ θ ∈ Θ, ∑ j : Fin n, |θ j|
  have hMΘ_pos : 0 < MΘ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun θ _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (θ j))
  set δ₁ : ℝ := min 1 (η₀ / (4 * MΘ))
  have hδ₁_pos : 0 < δ₁ := lt_min zero_lt_one (div_pos hη₀_pos (by positivity))
  obtain ⟨η₁, hη₁_pos, hη₁_mod⟩ :=
    exists_chordal_radius_for_modTwoPi (mul_pos Real.two_pi_pos hδ₁_pos)
  let ωCoord : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ ((2 * Real.pi) / h) • EuclideanSpace.single j (1 : ℝ)
  let ωFreq : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun θ ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun j ↦ θ j / h
  refine ⟨(Finset.univ.image ωCoord) ∪ (Θ.image ωFreq), min η₁ (η₀ / 2),
    lt_min hη₁_pos (half_pos hη₀_pos), fun τ hτ ↦ ?_⟩; rw [mem_bohrNeighborhood_iff] at hτ
  have hcoord_approx : ∀ j : Fin n, ∃ k : ℤ, |τ j / h - (k : ℝ)| ≤ δ₁ := fun j ↦ by
    have hlt := (hτ (ωCoord j) (Finset.mem_union_left _
      (Finset.mem_image_of_mem ωCoord (Finset.mem_univ j)))).trans_le (min_le_left _ _)
    rw [show inner ℝ (ωCoord j) τ = 2 * Real.pi * (τ j / h) by
      simp [ωCoord, inner_smul_left, EuclideanSpace.inner_single_left]; ring] at hlt
    obtain ⟨k, hk⟩ := hη₁_mod (2 * Real.pi * (τ j / h)) hlt
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos] at hk
    exact ⟨k, le_of_mul_le_mul_left hk Real.two_pi_pos⟩
  choose m hm using hcoord_approx
  have hm_bohr : ∀ θ ∈ Θ,
      ‖Complex.exp (Complex.I * (∑ j : Fin n, θ j * (m j : ℝ) : ℝ)) - 1‖ < η₀ := fun θ hθ ↦ by
    have hlt_τ := (hτ (ωFreq θ) (Finset.mem_union_right _
      (Finset.mem_image_of_mem ωFreq hθ))).trans_le (min_le_right _ _)
    have hinner : inner ℝ (ωFreq θ) τ = ∑ j : Fin n, (θ j / h) * τ j := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [ωFreq, mul_comm]
    have hdiff_le : |(∑ j : Fin n, θ j * (m j : ℝ)) - inner ℝ (ωFreq θ) τ| ≤ η₀ / 4 := by
      rw [hinner, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n, |θ j * (m j : ℝ) - (θ j / h) * τ j| ≤ |θ j| * δ₁ := fun j ↦ by
        rw [show θ j * (m j : ℝ) - (θ j / h) * τ j = -(θ j * (τ j / h - (m j : ℝ))) by ring,
          abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left (hm j) (abs_nonneg _)
      have hsum_θ : ∑ j : Fin n, |θ j| ≤ MΘ := by
        linarith [Finset.single_le_sum (f := fun ψ : Fin n → ℝ ↦ ∑ j : Fin n, |ψ j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hθ]
      calc |∑ j : Fin n, (θ j * (m j : ℝ) - (θ j / h) * τ j)|
          ≤ (∑ j : Fin n, |θ j|) * δ₁ := ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ hterm j)).trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ MΘ * (η₀ / (4 * MΘ)) := mul_le_mul hsum_θ (min_le_right _ _) hδ₁_pos.le hMΘ_pos.le
        _ = η₀ / 4 := by field_simp [hMΘ_pos.ne']
    have hexp_diff : ‖Complex.exp (Complex.I * ((∑ j : Fin n, θ j * (m j : ℝ) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * (inner ℝ (ωFreq θ) τ : ℂ))‖ ≤ η₀ / 4 := by
      rw [norm_exp_I_mul_sub_eq]; exact (norm_exp_I_mul_ofReal_sub_one_le _).trans hdiff_le
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (Complex.exp (Complex.I * (inner ℝ (ωFreq θ) τ : ℂ))) _).trans_lt
      (by linarith [add_lt_add_of_le_of_lt hexp_diff hlt_τ])
  obtain ⟨b₁, ⟨a₁, ha₁, hb₁⟩, b₂, ⟨a₂, ha₂, hb₂⟩, b₃, ⟨a₃, ha₃, hb₃⟩, b₄, ⟨a₄, ha₄, hb₄⟩, hm_eq⟩ :=
    hΘ m hm_bohr
  let z : EuclideanSpace ℝ (Fin n) := τ - (a₁ - a₂ + a₃ - a₄)
  refine ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, z, ?_, by dsimp [z]; abel⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz_coord : ∀ j : Fin n, |z j| ≤ 5 * h := fun j ↦ by
    have hτj : |τ j - (m j : ℝ) * h| ≤ h := by
      rw [show τ j - (m j : ℝ) * h = (τ j / h - (m j : ℝ)) * h by
        rw [sub_mul, div_mul_cancel₀ _ hh_pos.ne'], abs_mul, abs_of_pos hh_pos]
      exact mul_le_of_le_one_left hh_pos.le ((hm j).trans (min_le_left _ _))
    have ha_err : ∀ {a : EuclideanSpace ℝ (Fin n)} {b : Fin n → ℤ},
        (b j : ℝ) * h ≤ a j ∧ a j < ((b j : ℝ) + 1) * h → |a j - (b j : ℝ) * h| ≤ h :=
      fun ⟨hlo, hhi⟩ ↦ abs_le.mpr ⟨by linarith, by linarith⟩
    have hmj : (m j : ℝ) = (b₁ j : ℝ) - b₂ j + b₃ j - b₄ j := by
      have := congr_fun hm_eq j; simp only [Pi.add_apply, Pi.sub_apply] at this; exact_mod_cast this
    have hz_decomp : z j = (τ j - (m j : ℝ) * h) - (a₁ j - (b₁ j : ℝ) * h) +
        (a₂ j - (b₂ j : ℝ) * h) - (a₃ j - (b₃ j : ℝ) * h) + (a₄ j - (b₄ j : ℝ) * h) := by
      change τ j - (a₁ j - a₂ j + a₃ j - a₄ j) = _; rw [hmj]; ring
    have e1 := ha_err (hb₁ j); have e2 := ha_err (hb₂ j)
    have e3 := ha_err (hb₃ j); have e4 := ha_err (hb₄ j)
    rw [abs_le] at hτj e1 e2 e3 e4 ⊢; exact ⟨by linarith, by linarith⟩
  have hnorm_sq : ‖z‖ ^ 2 ≤ (5 * Real.sqrt n * h) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ j : Fin n, ‖z j‖ ^ 2 ≤ ∑ _ : Fin n, (5 * h) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_coord j) 2
      _ = (5 * Real.sqrt n * h) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
          ring_nf; rw [hsqn]; ring
  have hz_le : ‖z‖ ≤ 5 * Real.sqrt n * h := by
    nlinarith [norm_nonneg z, (by positivity : 0 ≤ 5 * Real.sqrt n * h)]
  refine hz_le.trans ?_
  dsimp [h]; rw [← mul_div_assoc, div_le_iff₀ hdenom_pos]
  nlinarith [Real.sqrt_nonneg n, hδ.le]

end AlmostPeriodic
