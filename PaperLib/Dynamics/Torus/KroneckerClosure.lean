module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
public import TauCeti.LinearAlgebra.Unimodular

/-!
# Kronecker Equidistribution and Line Containment in Lifted Orbit Closures

This module develops discrete Kronecker--Weyl equidistribution and forward-orbit density on the
unit additive torus `UnitAddTorus d` under non-resonant translations, primitive module elements and
basis $\mathbb{Z}$-lattices, Kronecker's line-containment dichotomy for lifted modulo-$\mathbb{Z}$
orbit closures $S(\theta) = \mathbb{Z}\theta + \mathbb{Z}^\iota \subseteq \mathbb{R}^\iota$, and
primitive directional constancy of continuous lattice-periodic functions under irrational shifts.

## Main declarations

- `UnitAddTorus.torusMk`, `UnitAddTorus.torusMkAddMonoidHom`, `UnitAddTorus.IsNonResonantModZ`
- `UnitAddTorus.tendsto_cesaro_add_nsmul_mFourier_of_isNonResonantModZ`,
  `UnitAddTorus.tendsto_cesaro_mFourier_of_isNonResonantModZ`,
  `UnitAddTorus.tendsto_cesaro_add_nsmul_continuousMap_complex_of_isNonResonantModZ`,
  `UnitAddTorus.tendsto_cesaro_continuousMap_complex_of_isNonResonantModZ`,
  `UnitAddTorus.denseRange_add_nsmul_torusMk_of_isNonResonantModZ`,
  `UnitAddTorus.denseRange_nsmul_torusMk_of_isNonResonantModZ`
- `Module.isUnimodular_int_iff`, `Module.IsUnimodular.neg`,
  `ZLattice.basisLattice`, `ZLattice.IsLatticePeriodic`
- `Dynamics.modZOrbitSet`, `Dynamics.modZRelationSubmodule`
- `Dynamics.isClosed_modZOrbitSet_of_forall_rat`,
  `Dynamics.closure_modZOrbitSet_eq_self_of_forall_rat`,
  `Dynamics.not_exists_line_subset_closure_modZOrbitSet_of_forall_rat`,
  `Dynamics.exists_primitive_line_subset_closure_modZOrbitSet`,
  `Dynamics.kronecker_line_closure_modZOrbitSet_tfae`
- `Dynamics.exists_primitive_line_const_of_zPeriodic`,
  `Dynamics.exists_primitive_basisLattice_line_const_of_isLatticePeriodic`

## References

* Yuchen He, Hongkai Zhao, Yimin Zhong, *How much can one learn a partial differential equation
  from its solution?*, arXiv:2204.04602 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace UnitAddTorus

section TorusMk

variable {d : Type*}

/-- Coordinatewise quotient projection `d → ℝ → UnitAddTorus d`. -/
def torusMk (x : d → ℝ) : UnitAddTorus d := fun i ↦ (x i : UnitAddCircle)

/-- Definitional formula for `UnitAddTorus.torusMk`. -/
lemma torusMk_def (x : d → ℝ) : torusMk x = fun i ↦ (x i : UnitAddCircle) := rfl

/-- Coordinate evaluation of `UnitAddTorus.torusMk` at `i : d`. -/
@[simp, grind =] lemma torusMk_apply (x : d → ℝ) (i : d) : torusMk x i = (x i : UnitAddCircle) :=
  rfl

/-- `UnitAddTorus.torusMk` sends `0` to `0`. -/
@[simp] lemma torusMk_zero : torusMk (0 : d → ℝ) = 0 := by ext i; simp

/-- `UnitAddTorus.torusMk` preserves addition. -/
lemma torusMk_add (x y : d → ℝ) : torusMk (x + y) = torusMk x + torusMk y := by ext i; simp

/-- `UnitAddTorus.torusMk` preserves negation. -/
lemma torusMk_neg (x : d → ℝ) : torusMk (-x) = -torusMk x := by ext i; simp

/-- `UnitAddTorus.torusMk` preserves subtraction. -/
lemma torusMk_sub (x y : d → ℝ) : torusMk (x - y) = torusMk x - torusMk y := by ext i; simp

/-- `UnitAddTorus.torusMk` commutes with `ℕ`-scalar multiplication. -/
lemma torusMk_nsmul (m : ℕ) (x : d → ℝ) : torusMk (m • x) = m • torusMk x := by ext i; simp

/-- `UnitAddTorus.torusMk` commutes with `ℤ`-scalar multiplication. -/
lemma torusMk_zsmul (m : ℤ) (x : d → ℝ) : torusMk (m • x) = m • torusMk x := by ext i; simp

/-- `UnitAddTorus.torusMk` vanishes on integer coordinate vectors. -/
@[simp] lemma torusMk_intCast (z : d → ℤ) : torusMk (fun i ↦ (z i : ℝ)) = 0 := by ext i; simp

/-- `UnitAddTorus.torusMk` is invariant under adding an integer coordinate vector. -/
@[simp] lemma torusMk_add_intCast (x : d → ℝ) (z : d → ℤ) :
    torusMk (x + fun i ↦ (z i : ℝ)) = torusMk x := by rw [torusMk_add, torusMk_intCast, add_zero]

/-- `UnitAddTorus.torusMk` bundled as an additive homomorphism `(d → ℝ) →+ UnitAddTorus d`. -/
def torusMkAddMonoidHom (d : Type*) : (d → ℝ) →+ UnitAddTorus d where
  toFun := torusMk
  map_zero' := torusMk_zero
  map_add' := torusMk_add

/-- Underlying function of `UnitAddTorus.torusMkAddMonoidHom d`. -/
lemma coe_torusMkAddMonoidHom (d : Type*) : ⇑(torusMkAddMonoidHom d) = torusMk := rfl

/-- Evaluation of `UnitAddTorus.torusMkAddMonoidHom d` agrees with `UnitAddTorus.torusMk`. -/
@[simp, grind =] lemma torusMkAddMonoidHom_apply (x : d → ℝ) :
    torusMkAddMonoidHom d x = torusMk x := rfl

/-- `UnitAddTorus.torusMk` is an open quotient map from `d → ℝ` onto `UnitAddTorus d`. -/
theorem isOpenQuotientMap_torusMk : IsOpenQuotientMap (torusMk (d := d)) :=
  TauCeti.UnitAddTorus.isOpenQuotientMap_coe

/-- `UnitAddTorus.torusMk` is continuous. -/
@[fun_prop] theorem continuous_torusMk : Continuous (torusMk (d := d)) :=
  isOpenQuotientMap_torusMk.continuous

/-- `UnitAddTorus.torusMk` is surjective. -/
theorem surjective_torusMk : Function.Surjective (torusMk (d := d)) :=
  TauCeti.UnitAddTorus.surjective_coe

/-- Two vectors in `d → ℝ` have equal torus image iff they differ by an integer vector. -/
theorem torusMk_eq_iff {x y : d → ℝ} :
    torusMk x = torusMk y ↔ ∃ m : d → ℤ, y = x + fun i ↦ (m i : ℝ) :=
  TauCeti.UnitAddTorus.coe_eq_coe_iff

/-- `torusMk x = 0` if and only if `x` is an integer coordinate vector. -/
theorem torusMk_eq_zero_iff {x : d → ℝ} : torusMk x = 0 ↔ ∃ z : d → ℤ, x = fun i ↦ (z i : ℝ) := by
  rw [← torusMk_zero, eq_comm, torusMk_eq_iff]; simp

end TorusMk

section FourierAndNonResonance

open Filter MeasureTheory Submodule
open scoped Topology

variable {d : Type*} [Fintype d]

/-- Evaluation of `mFourier k` on `torusMk x` as $\exp(2\pi i \sum_{j \in d} k_j x_j)$. -/
theorem mFourier_torusMk (k : d → ℤ) (x : d → ℝ) :
    mFourier k (torusMk x) = Complex.exp (2 * Real.pi * Complex.I * ∑ j : d, (k j : ℂ) * x j) :=
  TauCeti.UnitAddTorus.mFourier_coe_apply k x

/-- Along `ℕ`-multiples of a torus element, `mFourier k` raises its value to the `m`-th power. -/
theorem mFourier_nsmul (k : d → ℤ) (m : ℕ) (x : UnitAddTorus d) :
    mFourier k (m • x) = mFourier k x ^ m := by
  induction m with
  | zero => simp [mFourier]
  | succ m ih => rw [succ_nsmul, mFourier_apply_add, ih, pow_succ]

/-- `mFourier k (torusMk α) = 1` if and only if $\sum_{j \in d} k_j \alpha_j \in \mathbb{Z}$. -/
theorem mFourier_torusMk_eq_one_iff {k : d → ℤ} {α : d → ℝ} :
    mFourier k (torusMk α) = 1 ↔ ∃ m : ℤ, ∑ j : d, (k j : ℝ) * α j = (m : ℝ) := by
  rw [mFourier_torusMk, Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcast : (∑ j : d, (k j : ℂ) * (α j : ℂ)) = ((∑ j : d, (k j : ℝ) * α j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, Complex.ofReal_inj.mp
      (mul_left_cancel₀ h2pi (by rw [hm, mul_comm]; push_cast; rfl))⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, by rw [hm, mul_comm]; push_cast; rfl⟩⟩

/-- A frequency vector `α : d → ℝ` over finite `d` is *non-resonant modulo `ℤ^d`* if
$\sum_{j \in d} \gamma_j \alpha_j \notin \mathbb{Z}$ for all nonzero $\gamma \in \mathbb{Z}^d$. -/
def IsNonResonantModZ (α : d → ℝ) : Prop :=
  ∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ)

/-- Definitional equality for `UnitAddTorus.IsNonResonantModZ`. -/
lemma isNonResonantModZ_def (α : d → ℝ) :
    IsNonResonantModZ α = (∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ)) := rfl

/-- Characterization of `UnitAddTorus.IsNonResonantModZ α` by non-integrality of all nontrivial
integer linear combinations of coordinates of `α`. -/
@[simp, grind =] lemma isNonResonantModZ_iff {α : d → ℝ} :
    IsNonResonantModZ α ↔ ∀ γ : d → ℤ, γ ≠ 0 → ∀ m : ℤ, ∑ j : d, (γ j : ℝ) * α j ≠ (m : ℝ) :=
  Iff.rfl

/-- `IsNonResonantModZ α` holds iff `mFourier k (torusMk α) ≠ 1` for every `k ≠ 0`. -/
theorem isNonResonantModZ_iff_mFourier_torusMk_ne_one {α : d → ℝ} :
    IsNonResonantModZ α ↔ ∀ k : d → ℤ, k ≠ 0 → mFourier k (torusMk α) ≠ 1 := by
  simp [isNonResonantModZ_iff, ne_eq, mFourier_torusMk_eq_one_iff]

/-- In dimension $1$ (`Fin 1`), `fun _ ↦ √2` is non-resonant modulo $\mathbb{Z}$. -/
theorem isNonResonantModZ_const_sqrt_two_fin_one : IsNonResonantModZ (fun _ : Fin 1 ↦ √2) := by
  intro γ hγ m hm; simp only [Fin.sum_univ_one] at hm
  have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (by ext i; rw [Fin.eq_zero i, h0]; rfl)
  exact irrational_sqrt_two.ne_rational m (γ 0)
    (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))

/-- Positive non-vacuity witness for `UnitAddTorus.IsNonResonantModZ` on `Fin 1 → ℝ`. -/
theorem exists_isNonResonantModZ_fin_one : ∃ α : Fin 1 → ℝ, IsNonResonantModZ α :=
  ⟨fun _ ↦ √2, isNonResonantModZ_const_sqrt_two_fin_one⟩

/-- On any nonempty finite index type `d`, `0` is resonant modulo $\mathbb{Z}^d$. -/
theorem not_isNonResonantModZ_zero [Nonempty d] : ¬ IsNonResonantModZ (0 : d → ℝ) := by
  rcases ‹Nonempty d› with ⟨j₀⟩
  exact fun h0 ↦ h0 (fun _ ↦ 1) (fun heq ↦ one_ne_zero (congr_fun heq j₀)) 0 (by simp)

/-- Non-tautology witness for `UnitAddTorus.IsNonResonantModZ` on any nonempty finite `d`. -/
theorem exists_not_isNonResonantModZ [Nonempty d] : ∃ α : d → ℝ, ¬ IsNonResonantModZ α :=
  ⟨0, not_isNonResonantModZ_zero⟩

/-- On an empty index type `d`, every `α : d → ℝ` is vacuously non-resonant modulo `ℤ^d`. -/
theorem isNonResonantModZ_of_isEmpty [IsEmpty d] (α : d → ℝ) : IsNonResonantModZ α :=
  fun γ hγ ↦ False.elim (hγ (Subsingleton.elim γ 0))

/-- Discrete Cesàro equidistribution of `mFourier k` along `m ↦ m • torusMk α`. -/
theorem tendsto_cesaro_mFourier_of_isNonResonantModZ {α : d → ℝ} (hα : IsNonResonantModZ α)
    (k : d → ℤ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (m • torusMk α))
      atTop (𝓝 (∫ y : UnitAddTorus d, mFourier k y)) := by
  rw [TauCeti.UnitAddTorus.integral_mFourier]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, mFourier_zero, one_apply, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm
  · simp only [hk, ↓reduceIte]
    let z : ℂ := mFourier k (torusMk α)
    have hz1 : z ≠ 1 := isNonResonantModZ_iff_mFourier_torusMk_ne_one.mp hα k hk
    have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1.symm)
    have hbound : ∀ N : ℕ, ‖∑ m ∈ Finset.range N, mFourier k (m • torusMk α)‖ ≤ 2 / ‖1 - z‖ := by
      intro N; simp_rw [mFourier_nsmul]
      have hgeom : (z - 1) * ∑ m ∈ Finset.range N, z ^ m = z ^ N - 1 := by
        simpa [mul_comm] using geom_sum_mul z N
      rw [le_div_iff₀ hpos, mul_comm, norm_sub_rev 1 z, ← norm_mul, hgeom]
      calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_mFourier_apply, one_pow, norm_one]; norm_num
    have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖1 - z‖)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖1 - z‖)
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_) hlim
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hbound N) (by positivity)

/-- Discrete Cesàro equidistribution of `mFourier k` along `m ↦ x₀ + m • torusMk α`. -/
theorem tendsto_cesaro_add_nsmul_mFourier_of_isNonResonantModZ {α : d → ℝ}
    (hα : IsNonResonantModZ α) (x₀ : UnitAddTorus d) (k : d → ℤ) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, mFourier k (x₀ + m • torusMk α))
      atTop (𝓝 (∫ y : UnitAddTorus d, mFourier k y)) := by
  have hint : mFourier k x₀ * (∫ y : UnitAddTorus d, mFourier k y) =
      ∫ y : UnitAddTorus d, mFourier k y := by
    rw [TauCeti.UnitAddTorus.integral_mFourier]; by_cases hk : k = 0 <;> simp [hk, mFourier_zero]
  rw [← hint]
  refine ((tendsto_cesaro_mFourier_of_isNonResonantModZ hα k).const_mul (mFourier k x₀)).congr
    fun N ↦ ?_
  simp only [mFourier_apply_add, ← Finset.mul_sum, mul_left_comm]

private lemma integrable_continuousMap_unitAddTorus (f : C(UnitAddTorus d, ℂ)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma tendsto_cesaro_span_mFourier_of_isNonResonantModZ {α : d → ℝ}
    (hα : IsNonResonantModZ α) {P : C(UnitAddTorus d, ℂ)}
    (hP : P ∈ span ℂ (Set.range (mFourier (d := d)))) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, P (m • torusMk α))
      atTop (𝓝 (∫ y : UnitAddTorus d, P y)) := by
  induction hP using Submodule.span_induction with
  | mem g hg => rcases hg with ⟨k, rfl⟩; exact tendsto_cesaro_mFourier_of_isNonResonantModZ hα k
  | zero => simp
  | add f g _ _ ihf ihg =>
    simp only [add_apply, Finset.sum_add_distrib, mul_add,
      integral_add (integrable_continuousMap_unitAddTorus f)
        (integrable_continuousMap_unitAddTorus g)]
    exact ihf.add ihg
  | smul c f _ ihf =>
    have h_int : (∫ y : UnitAddTorus d, (c • f) y) = c * ∫ y, f y := by
      simpa only [smul_apply, smul_eq_mul] using
        integral_const_mul c (fun y : UnitAddTorus d ↦ f y)
    rw [h_int]; refine (ihf.const_mul c).congr fun N ↦ ?_
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- **Discrete Kronecker--Weyl equidistribution** at base point `0`: Cesàro averages of
`F : C(UnitAddTorus d, ℂ)` along `m ↦ m • torusMk α` converge to `∫ y, F y`. -/
theorem tendsto_cesaro_continuousMap_complex_of_isNonResonantModZ {α : d → ℝ}
    (hα : IsNonResonantModZ α) (F : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (m • torusMk α))
      atTop (𝓝 (∫ y : UnitAddTorus d, F y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hcl : F ∈ (span ℂ (Set.range (mFourier (d := d)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]; trivial
  obtain ⟨P, hP_mem, hFP⟩ := Metric.mem_closure_iff.mp hcl (ε / 3) (by positivity)
  rw [dist_eq_norm] at hFP
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_cesaro_span_mFourier_of_isNonResonantModZ hα hP_mem) (ε / 3) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_of_max_le_right hN))
  have hP_N : ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (m • torusMk α)) -
      ∫ y : UnitAddTorus d, P y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N (le_of_max_le_left hN)
  have h1 : ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (m • torusMk α)‖ ≤ ‖F - P‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ m ∈ Finset.range N, (F - P) (m • torusMk α)‖ ≤ (N : ℝ) * ‖F - P‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ (F - P).norm_coe_le_norm _).trans_eq
        (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  have h2 : ‖∫ y : UnitAddTorus d, (F - P) y‖ ≤ ‖F - P‖ := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
        (C := ‖F - P‖) (Eventually.of_forall fun y ↦ (F - P).norm_coe_le_norm y)
  have he1 : (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (m • torusMk α) =
      (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, F (m • torusMk α)) -
      (N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (m • torusMk α)) := by
    simp only [sub_apply, Finset.sum_sub_distrib, mul_sub]
  have he2 : ∫ y : UnitAddTorus d, (F - P) y = (∫ y, F y) - ∫ y, P y :=
    integral_sub (integrable_continuousMap_unitAddTorus F)
      (integrable_continuousMap_unitAddTorus P)
  rw [dist_eq_norm]
  calc ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, F (m • torusMk α)) - ∫ y, F y‖
      = ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (m • torusMk α)) +
          ((N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (m • torusMk α)) - ∫ y, P y) -
          ∫ y, (F - P) y‖ := by rw [he1, he2]; ring_nf
    _ ≤ ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, (F - P) (m • torusMk α)‖ +
          ‖(N : ℂ)⁻¹ * (∑ m ∈ Finset.range N, P (m • torusMk α)) - ∫ y, P y‖ +
          ‖∫ y, (F - P) y‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε := by linarith

/-- **Discrete Kronecker--Weyl equidistribution** from base point `x₀`: Cesàro averages of
`F : C(UnitAddTorus d, ℂ)` along `m ↦ x₀ + m • torusMk α` converge to `∫ y, F y`. -/
theorem tendsto_cesaro_add_nsmul_continuousMap_complex_of_isNonResonantModZ {α : d → ℝ}
    (hα : IsNonResonantModZ α) (x₀ : UnitAddTorus d) (F : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, F (x₀ + m • torusMk α))
      atTop (𝓝 (∫ y : UnitAddTorus d, F y)) := by
  let Fx₀ : C(UnitAddTorus d, ℂ) := F.comp ⟨fun y ↦ x₀ + y, continuous_const.add continuous_id⟩
  have hlim := tendsto_cesaro_continuousMap_complex_of_isNonResonantModZ hα Fx₀
  rwa [show (∫ y : UnitAddTorus d, Fx₀ y) = ∫ y, F y from
    integral_add_left_eq_self (fun y : UnitAddTorus d ↦ F y) x₀] at hlim

/-- **Kronecker's forward-orbit density theorem** from base point `x₀`: if $\alpha \in \mathbb{R}^d$
satisfies `IsNonResonantModZ`, then `{x₀ + m • torusMk α | m : ℕ}` is dense in `UnitAddTorus d`. -/
theorem denseRange_add_nsmul_torusMk_of_isNonResonantModZ {α : d → ℝ}
    (hα : IsNonResonantModZ α) (x₀ : UnitAddTorus d) :
    DenseRange (fun m : ℕ ↦ x₀ + m • torusMk α) := by
  rw [denseRange_iff_closure_range]; ext z₀; simp only [Set.mem_univ, iff_true]; by_contra hz₀
  obtain ⟨f, hf_zero, hf_one, hf_Icc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure isClosed_singleton (Set.disjoint_singleton_right.mpr hz₀)
  have hf_z₀ : f z₀ ≠ 0 := by rw [hf_one (Set.mem_singleton z₀)]; exact one_ne_zero
  have hint_pos : 0 < ∫ z : UnitAddTorus d, f z :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (.of_compactSpace _) (fun z ↦ (hf_Icc z).1) hf_z₀
  let Fc : C(UnitAddTorus d, ℂ) := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h_avg_zero : ∀ N : ℕ,
      (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, Fc (x₀ + m • torusMk α) = 0 := fun N ↦ by
    rw [Finset.sum_eq_zero fun m _ ↦ by
      simp only [Fc, ContinuousMap.coe_mk, Complex.ofReal_eq_zero]
      exact hf_zero (subset_closure ⟨m, rfl⟩), mul_zero]
  have hint_zero_c : ∫ z : UnitAddTorus d, Fc z = 0 :=
    tendsto_nhds_unique
      (tendsto_cesaro_add_nsmul_continuousMap_complex_of_isNonResonantModZ hα x₀ Fc)
      (tendsto_const_nhds.congr fun N ↦ (h_avg_zero N).symm)
  exact hint_pos.ne' (Complex.ofReal_eq_zero.mp (integral_ofReal.symm.trans hint_zero_c))

/-- **Kronecker's forward-orbit density theorem** at base point `0`: if $\alpha \in \mathbb{R}^d$
satisfies `IsNonResonantModZ`, then `{m • torusMk α | m : ℕ}` is dense in `UnitAddTorus d`. -/
theorem denseRange_nsmul_torusMk_of_isNonResonantModZ {α : d → ℝ} (hα : IsNonResonantModZ α) :
    DenseRange (fun m : ℕ ↦ m • torusMk α) := by
  simpa only [zero_add] using denseRange_add_nsmul_torusMk_of_isNonResonantModZ hα 0

end FourierAndNonResonance

end UnitAddTorus

namespace Module

/-- An element `w` of an additive abelian group `M` is `ℤ`-unimodular (primitive) iff `φ w = 1`
for some additive homomorphism `φ : M →+ ℤ`. -/
theorem isUnimodular_int_iff {M : Type*} [AddCommGroup M] {w : M} :
    Module.IsUnimodular ℤ w ↔ ∃ φ : M →+ ℤ, φ w = 1 := by
  rw [Module.isUnimodular_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.toAddMonoidHom, hf⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ.toIntLinearMap, hφ⟩⟩

/-- Zero is never `R`-unimodular over a nontrivial semiring `R`. -/
theorem not_isUnimodular_zero (R M : Type*) [Semiring R] [Nontrivial R] [AddCommMonoid M]
    [Module R M] : ¬ Module.IsUnimodular R (0 : M) :=
  fun hv ↦ hv.ne_zero rfl

/-- Negation preserves `R`-unimodularity in a module over a ring `R`. -/
theorem IsUnimodular.neg {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {v : M}
    (hv : Module.IsUnimodular R v) : Module.IsUnimodular R (-v) := by
  rcases Module.isUnimodular_iff.mp hv with ⟨f, hf⟩
  exact Module.isUnimodular_of_apply_eq_one (f := -f) (by simp [hf])

/-- `-v` is `R`-unimodular if and only if `v` is `R`-unimodular. -/
@[simp] theorem isUnimodular_neg_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {v : M} : Module.IsUnimodular R (-v) ↔ Module.IsUnimodular R v :=
  ⟨fun h ↦ neg_neg v ▸ h.neg, IsUnimodular.neg⟩

/-- Additive group isomorphisms preserve `ℤ`-unimodularity (primitivity). -/
theorem IsUnimodular.map_addEquiv_int {M M' : Type*} [AddCommGroup M] [AddCommGroup M'] {w : M}
    (hw : Module.IsUnimodular ℤ w) (e : M ≃+ M') : Module.IsUnimodular ℤ (e w) := by
  rcases isUnimodular_int_iff.mp hw with ⟨φ, hφ⟩
  exact isUnimodular_int_iff.mpr ⟨φ.comp e.symm.toAddMonoidHom, by simp [hφ]⟩

/-- Additive group isomorphisms preserve and reflect `ℤ`-unimodularity (primitivity). -/
@[simp] theorem _root_.AddEquiv.isUnimodular_int_apply_iff {M M' : Type*} [AddCommGroup M]
    [AddCommGroup M'] (e : M ≃+ M') {w : M} :
    Module.IsUnimodular ℤ (e w) ↔ Module.IsUnimodular ℤ w :=
  ⟨fun h ↦ by simpa using h.map_addEquiv_int e.symm, fun h ↦ h.map_addEquiv_int e⟩

/-- Every standard basis vector `Pi.single i₀ 1` in `ι → R` is `R`-unimodular. -/
theorem isUnimodular_pi_single_one {R ι : Type*} [Semiring R] [DecidableEq ι] (i₀ : ι) :
    Module.IsUnimodular R (Pi.single i₀ (1 : R) : ι → R) :=
  Module.isUnimodular_of_apply_eq_one (f := LinearMap.proj i₀) (by simp)

/-- Positive non-vacuity witness for `Module.IsUnimodular` on `ι → R` for nonempty `ι`. -/
theorem exists_isUnimodular_pi {R ι : Type*} [Semiring R] [Nonempty ι] :
    ∃ w : ι → R, Module.IsUnimodular R w := by
  classical rcases ‹Nonempty ι› with ⟨i₀⟩; exact ⟨Pi.single i₀ 1, isUnimodular_pi_single_one i₀⟩

/-- No even multiple `2 • w` in an additive abelian group `M` is `ℤ`-unimodular (primitive). -/
theorem not_isUnimodular_int_two_nsmul {M : Type*} [AddCommGroup M] (w : M) :
    ¬ Module.IsUnimodular ℤ (2 • w) := by
  intro hw; rcases isUnimodular_int_iff.mp hw with ⟨φ, hφ⟩
  rw [map_nsmul, nsmul_eq_mul] at hφ; omega

/-- Non-tautology witness on `ι → ℤ` for nonempty `ι`: a nonzero non-primitive vector exists. -/
theorem exists_ne_zero_and_not_isUnimodular_int {ι : Type*} [Nonempty ι] :
    ∃ w : ι → ℤ, w ≠ 0 ∧ ¬ Module.IsUnimodular ℤ w := by
  rcases ‹Nonempty ι› with ⟨i₀⟩
  refine ⟨2 • fun _ ↦ 1, fun h0 ↦ ?_, not_isUnimodular_int_two_nsmul _⟩
  have hi₀ := congr_fun h0 i₀; simp at hi₀

end Module

namespace ZLattice

section BasisLattice

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Basis `ℤ`-lattice $\Lambda(b) = \mathrm{span}_{\mathbb{Z}}(\mathrm{range}\,b) \le E$ of `b`. -/
noncomputable def basisLattice (b : Module.Basis ι ℝ E) : Submodule ℤ E :=
  Submodule.span ℤ (Set.range b)

/-- Definitional formula for `ZLattice.basisLattice b` as the `ℤ`-span of `Set.range b`. -/
lemma basisLattice_def (b : Module.Basis ι ℝ E) : basisLattice b = Submodule.span ℤ (Set.range b) :=
  rfl

/-- Every basis element `b i` belongs to `ZLattice.basisLattice b`. -/
lemma basis_mem_basisLattice (b : Module.Basis ι ℝ E) (i : ι) : b i ∈ basisLattice b :=
  Submodule.subset_span (Set.mem_range_self i)

/-- Coordinate characterization of `ZLattice.basisLattice b` via `b.repr`. -/
theorem mem_basisLattice_iff_repr (b : Module.Basis ι ℝ E) {x : E} :
    x ∈ basisLattice b ↔ ∀ i : ι, ∃ z : ℤ, (z : ℝ) = b.repr x i := b.mem_span_iff_repr_mem ℤ x

/-- Finite-sum characterization of `ZLattice.basisLattice b` when `ι` is finite: `x` lies in
`basisLattice b` iff $x = \sum_{i \in \iota} z_i b_i$ for some `z : ι → ℤ`. -/
@[simp, grind =] theorem mem_basisLattice_iff [Fintype ι] (b : Module.Basis ι ℝ E) {x : E} :
    x ∈ basisLattice b ↔ ∃ z : ι → ℤ, x = ∑ i : ι, z i • b i := by
  rw [mem_basisLattice_iff_repr]; refine ⟨fun h ↦ ?_, ?_⟩
  · choose z hz using h; refine ⟨z, ?_⟩; conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← hz i, Int.cast_smul_eq_zsmul]
  · rintro ⟨z, rfl⟩ i; classical
    have hsum : (∑ j : ι, z j • b j) = ∑ j : ι, (z j : ℝ) • b j :=
      Finset.sum_congr rfl fun j _ ↦ (Int.cast_smul_eq_zsmul ℝ (z j) (b j)).symm
    refine ⟨z i, ?_⟩
    rw [hsum, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Finsupp.single_eq_of_ne hji.symm]
    · simp

/-- Non-vacuity witness for `ZLattice.basisLattice` on nonempty `ι`. -/
theorem exists_mem_basisLattice_ne_zero [Nonempty ι] (b : Module.Basis ι ℝ E) :
    ∃ x : E, x ∈ basisLattice b ∧ x ≠ 0 :=
  let ⟨i₀⟩ := ‹Nonempty ι›; ⟨b i₀, basis_mem_basisLattice b i₀, b.ne_zero i₀⟩

/-- Non-tautology witness for `ZLattice.basisLattice` on nonempty `ι`. -/
theorem exists_notMem_basisLattice [Nonempty ι] (b : Module.Basis ι ℝ E) :
    ∃ x : E, x ∉ basisLattice b := by
  rcases ‹Nonempty ι› with ⟨i₀⟩; refine ⟨(1 / 2 : ℝ) • b i₀, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := (mem_basisLattice_iff_repr b).mp h i₀
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at hz
  have h2z : 2 * z = 1 := Int.cast_injective (by push_cast; linarith : ((2 * z : ℤ) : ℝ) = (1 : ℤ))
  omega

end BasisLattice

section LatticePeriodic

section Add

variable {E Y S : Type*} [Add E] [SetLike S E]

/-- `f : E → Y` is *`Λ`-periodic* if `f (x + v) = f x` for all `x : E` and `v ∈ Λ`. -/
def IsLatticePeriodic (Λ : S) (f : E → Y) : Prop := ∀ x : E, ∀ v ∈ Λ, f (x + v) = f x

/-- Definitional equality for `ZLattice.IsLatticePeriodic`. -/
lemma isLatticePeriodic_def (Λ : S) (f : E → Y) :
    IsLatticePeriodic Λ f = (∀ x : E, ∀ v ∈ Λ, f (x + v) = f x) := rfl

/-- Characterization of `ZLattice.IsLatticePeriodic Λ f` as shift invariance under all `v ∈ Λ`. -/
@[simp, grind =] lemma isLatticePeriodic_iff {Λ : S} {f : E → Y} :
    IsLatticePeriodic Λ f ↔ ∀ x : E, ∀ v ∈ Λ, f (x + v) = f x := Iff.rfl

/-- Every constant map is `Λ`-periodic. -/
theorem isLatticePeriodic_const (Λ : S) (c : Y) : IsLatticePeriodic Λ (fun _ : E ↦ c) :=
  fun _ _ _ ↦ rfl

end Add

/-- A `Λ`-periodic map on an additive group `E` with additive subgroup `Λ` is invariant under
subtracting elements of `Λ`. -/
theorem IsLatticePeriodic.sub {E Y S : Type*} [AddGroup E] [SetLike S E] [AddSubgroupClass S E]
    {Λ : S} {f : E → Y} (hf : IsLatticePeriodic Λ f) (x : E) {v : E}
    (hv : v ∈ Λ) : f (x - v) = f x := by rw [sub_eq_add_neg, hf x (-v) (neg_mem hv)]

end LatticePeriodic

/-- Non-constant periodic witness: `ℝ → UnitAddCircle` is periodic modulo `ℤ`. -/
theorem isLatticePeriodic_coe_unitAddCircle :
    IsLatticePeriodic (AddSubgroup.zmultiples (1 : ℝ)) (fun x : ℝ ↦ (x : UnitAddCircle)) := by
  intro x v hv; rcases AddSubgroup.mem_zmultiples_iff.mp hv with ⟨m, rfl⟩; simp

/-- Non-periodic witness: `id : ℝ → ℝ` is not periodic modulo `ℤ`. -/
theorem not_isLatticePeriodic_zmultiples_one_id :
    ¬ IsLatticePeriodic (AddSubgroup.zmultiples (1 : ℝ)) (id : ℝ → ℝ) := by
  intro h; have h01 := h 0 1 (AddSubgroup.mem_zmultiples 1); norm_num at h01

end ZLattice

namespace Dynamics

section ModZOrbitAndRelations

/-- For any index type `ι` and `θ : ι → ℝ`, `Dynamics.modZOrbitSet θ` is the lifted modulo-`ℤ`
orbit set $S(\theta) = \{m\theta + z \mid m \in \mathbb{Z},\; z \in \mathbb{Z}^\iota\}$. -/
def modZOrbitSet {ι : Type*} (θ : ι → ℝ) : Set (ι → ℝ) :=
  {y : ι → ℝ | ∃ (m : ℤ) (z : ι → ℤ), y = fun i ↦ (m : ℝ) * θ i + (z i : ℝ)}

/-- Definitional equality for `Dynamics.modZOrbitSet`. -/
lemma modZOrbitSet_def {ι : Type*} (θ : ι → ℝ) :
    modZOrbitSet θ = {y : ι → ℝ | ∃ (m : ℤ) (z : ι → ℤ), y = fun i ↦ (m : ℝ) * θ i + (z i : ℝ)} :=
  rfl

/-- Membership characterization of `Dynamics.modZOrbitSet θ`. -/
@[simp, grind =] lemma mem_modZOrbitSet_iff {ι : Type*} {θ y : ι → ℝ} :
    y ∈ modZOrbitSet θ ↔ ∃ (m : ℤ) (z : ι → ℤ), y = fun i ↦ (m : ℝ) * θ i + (z i : ℝ) := Iff.rfl

/-- `0` belongs to `Dynamics.modZOrbitSet θ`. -/
lemma zero_mem_modZOrbitSet {ι : Type*} (θ : ι → ℝ) : (0 : ι → ℝ) ∈ modZOrbitSet θ :=
  ⟨0, 0, by ext i; simp⟩

/-- `θ` belongs to `Dynamics.modZOrbitSet θ`. -/
lemma self_mem_modZOrbitSet {ι : Type*} (θ : ι → ℝ) : θ ∈ modZOrbitSet θ := ⟨1, 0, by ext i; simp⟩

/-- Every integer vector `z : ι → ℤ` cast to `ι → ℝ` belongs to `Dynamics.modZOrbitSet θ`. -/
lemma intCast_mem_modZOrbitSet {ι : Type*} (θ : ι → ℝ) (z : ι → ℤ) :
    (fun i : ι ↦ (z i : ℝ)) ∈ modZOrbitSet θ := ⟨0, z, by ext i; simp⟩

/-- Non-vacuity witness on nonempty `ι`: `modZOrbitSet θ` contains a nonzero vector. -/
theorem exists_mem_modZOrbitSet_ne_zero {ι : Type*} [Nonempty ι] (θ : ι → ℝ) :
    ∃ y : ι → ℝ, y ∈ modZOrbitSet θ ∧ y ≠ 0 :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  ⟨fun _ ↦ 1, ⟨0, fun _ ↦ 1, by ext i; simp⟩, fun h0 ↦ one_ne_zero (congr_fun h0 i₀)⟩

/-- Non-tautology witness on nonempty `ι`: `fun _ ↦ 1 / 2` does not belong to `modZOrbitSet 0`. -/
theorem exists_notMem_modZOrbitSet {ι : Type*} [Nonempty ι] :
    ∃ y : ι → ℝ, y ∉ modZOrbitSet (0 : ι → ℝ) := by
  rcases ‹Nonempty ι› with ⟨i₀⟩; refine ⟨fun _ ↦ (1 / 2 : ℝ), fun ⟨m, z, hy⟩ ↦ ?_⟩
  have hi := congr_fun hy i₀; simp only [Pi.zero_apply, mul_zero, zero_add] at hi
  have h2z : (1 : ℤ) = 2 * z i₀ :=
    Int.cast_injective (by push_cast; linarith : ((1 : ℤ) : ℝ) = ((2 * z i₀ : ℤ) : ℝ))
  omega

/-- For finite `ι` and `θ : ι → ℝ`, `Dynamics.modZRelationSubmodule θ` is the integer relation
submodule $L(\theta) = \{k \in \mathbb{Z}^\iota \mid \exists m \in \mathbb{Z},\;
\sum_{i \in \iota} k_i \theta_i = m\} \le \mathbb{Z}^\iota$. -/
def modZRelationSubmodule {ι : Type*} [Fintype ι] (θ : ι → ℝ) : Submodule ℤ (ι → ℤ) where
  carrier := {k : ι → ℤ | ∃ m : ℤ, ∑ i : ι, (k i : ℝ) * θ i = (m : ℝ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨ma, hma⟩ ⟨mb, hmb⟩ ↦ ⟨ma + mb, by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hma, hmb]⟩
  smul_mem' c := fun ⟨ma, hma⟩ ↦ ⟨c * ma, by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
    rw [← hma, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩

/-- Underlying carrier set of `Dynamics.modZRelationSubmodule θ`. -/
@[simp, grind =] lemma coe_modZRelationSubmodule {ι : Type*} [Fintype ι] (θ : ι → ℝ) :
    ((modZRelationSubmodule θ : Submodule ℤ (ι → ℤ)) : Set (ι → ℤ)) =
      {k : ι → ℤ | ∃ m : ℤ, ∑ i : ι, (k i : ℝ) * θ i = (m : ℝ)} := rfl

/-- Membership characterization of `Dynamics.modZRelationSubmodule θ`. -/
@[simp, grind =] lemma mem_modZRelationSubmodule_iff {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    {k : ι → ℤ} : k ∈ modZRelationSubmodule θ ↔ ∃ m : ℤ, ∑ i : ι, (k i : ℝ) * θ i = (m : ℝ) :=
  Iff.rfl

/-- `modZRelationSubmodule θ = ⊥` if and only if `UnitAddTorus.IsNonResonantModZ θ`. -/
theorem modZRelationSubmodule_eq_bot_iff_isNonResonantModZ {ι : Type*} [Fintype ι] {θ : ι → ℝ} :
    modZRelationSubmodule θ = ⊥ ↔ UnitAddTorus.IsNonResonantModZ θ := by
  rw [Submodule.eq_bot_iff, UnitAddTorus.isNonResonantModZ_iff]
  exact ⟨fun h γ hγ m hm ↦ hγ (h γ ⟨m, hm⟩), fun h k ⟨m, hm⟩ ↦ by by_contra hk; exact h k hk m hm⟩

/-- Non-vacuity witness on finite nonempty `ι`: `modZRelationSubmodule 0` has a nonzero element. -/
theorem exists_mem_modZRelationSubmodule_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ k : ι → ℤ, k ∈ modZRelationSubmodule (0 : ι → ℝ) ∧ k ≠ 0 :=
  let ⟨i₀⟩ := ‹Nonempty ι›; ⟨fun _ ↦ 1, ⟨0, by simp⟩, fun h0 ↦ one_ne_zero (congr_fun h0 i₀)⟩

/-- Non-tautology witness on finite nonempty `ι`: `modZRelationSubmodule θ ≠ ⊤` for `θ = √2`. -/
theorem exists_notMem_modZRelationSubmodule {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ (θ : ι → ℝ) (k : ι → ℤ), k ∉ modZRelationSubmodule θ := by
  classical
  rcases ‹Nonempty ι› with ⟨i₀⟩
  let k : ι → ℤ := Pi.single i₀ 1
  refine ⟨fun _ ↦ √2, k, fun ⟨m, hm⟩ ↦ ?_⟩
  have hsum : ∑ i : ι, (k i : ℝ) * √2 = √2 := by
    rw [Finset.sum_eq_single i₀]
    · simp [k]
    · intro i _ hi; simp [k, Pi.single_eq_of_ne hi]
    · simp
  exact irrational_sqrt_two ⟨m, by simpa [hsum] using hm.symm⟩

end ModZOrbitAndRelations

section KroneckerAndPeriodic

open Module Submodule Matrix UnitAddTorus ZLattice

private lemma exists_pos_nat_mul_mem_int_of_forall_rat {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : ∀ i : ι, ¬ Irrational (θ i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ y ∈ modZOrbitSet θ, ∀ i : ι, ∃ a : ℤ, (D : ℝ) * y i = (a : ℝ) := by
  classical
  cases nonempty_fintype ι
  choose q hq using fun i ↦ exists_rat_of_not_irrational (hθ i)
  let D : ℕ := ∏ i : ι, (q i).den
  let p : ι → ℤ := fun s ↦ (∏ t ∈ Finset.univ.erase s, (q t).den : ℕ) * (q s).num
  refine ⟨D, Finset.prod_pos fun i _ ↦ (q i).den_pos, ?_⟩
  rintro y ⟨m, z, rfl⟩ i
  have hpi : (D : ℝ) * θ i = (p i : ℝ) := by
    rw [hq i]; exact_mod_cast (by
      dsimp [D, p]; push_cast
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), mul_assoc, Rat.den_mul_eq_num]
      : (D : ℚ) * q i = (p i : ℚ))
  exact ⟨m * p i + (D : ℤ) * z i, by push_cast; linear_combination (m : ℝ) * hpi⟩

/-- If every coordinate of $\theta \in \mathbb{R}^\iota$ over a finite index type `ι` is rational,
then `Dynamics.modZOrbitSet θ` is closed in `ι → ℝ`. -/
theorem isClosed_modZOrbitSet_of_forall_rat {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : ∀ i : ι, ¬ Irrational (θ i)) : IsClosed (modZOrbitSet θ) := by
  cases nonempty_fintype ι
  obtain ⟨D, hD_pos, hsub_grid⟩ := exists_pos_nat_mul_mem_int_of_forall_rat hθ
  have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  rw [← closure_subset_iff_isClosed]; intro x hx
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx (1 / (2 * (D : ℝ))) (by positivity)
  suffices hxy : x = y by rwa [hxy]
  by_contra hne
  have hex_i : ∃ i : ι, x i ≠ y i := by by_contra! hall; exact hne (funext hall)
  rcases hex_i with ⟨i₀, hi₀⟩
  obtain ⟨y', hy'_mem, hy'_dist⟩ := Metric.mem_closure_iff.mp hx
    (min (1 / (2 * (D : ℝ))) (|x i₀ - y i₀| / 2))
    (lt_min (by positivity) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hi₀))))
  have hne_yy' : y i₀ ≠ y' i₀ := fun heq ↦ by
    have hd : |x i₀ - y' i₀| < |x i₀ - y i₀| / 2 :=
      ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y' i₀)).trans_lt
        (hy'_dist.trans_le (min_le_right _ _))
    rw [← heq] at hd; linarith [abs_nonneg (x i₀ - y i₀)]
  obtain ⟨a, ha⟩ := hsub_grid y hy_mem i₀; obtain ⟨a', ha'⟩ := hsub_grid y' hy'_mem i₀
  have hane : a ≠ a' := fun haeq ↦ hne_yy' (mul_left_cancel₀ hD_posR.ne' (by rw [ha, ha', haeq]))
  have hge1 : (1 : ℝ) ≤ |(a : ℝ) - (a' : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hane)
  have hd1 : |x i₀ - y i₀| < 1 / (2 * (D : ℝ)) :=
    ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y i₀)).trans_lt hy_dist
  have hd2 : |x i₀ - y' i₀| < 1 / (2 * (D : ℝ)) :=
    ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y' i₀)).trans_lt
      (hy'_dist.trans_le (min_le_left _ _))
  have hdiff : |y i₀ - y' i₀| < 1 / (D : ℝ) := by
    calc |y i₀ - y' i₀| ≤ |y i₀ - x i₀| + |x i₀ - y' i₀| := abs_sub_le _ _ _
      _ = |x i₀ - y i₀| + |x i₀ - y' i₀| := by rw [abs_sub_comm]
      _ < 1 / (2 * (D : ℝ)) + 1 / (2 * (D : ℝ)) := add_lt_add hd1 hd2
      _ = 1 / (D : ℝ) := by field_simp; ring
  have hlt1 : |(a : ℝ) - (a' : ℝ)| < 1 := by
    rw [← ha, ← ha', ← mul_sub, abs_mul, abs_of_pos hD_posR]
    exact (mul_lt_mul_of_pos_left hdiff hD_posR).trans_eq (mul_one_div_cancel hD_posR.ne')
  linarith

/-- When all coordinates of $\theta \in \mathbb{R}^\iota$ over finite `ι` are rational,
$\overline{S(\theta)} = S(\theta)$. -/
theorem closure_modZOrbitSet_eq_self_of_forall_rat {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : ∀ i : ι, ¬ Irrational (θ i)) : closure (modZOrbitSet θ) = modZOrbitSet θ :=
  (isClosed_modZOrbitSet_of_forall_rat hθ).closure_eq

/-- When all coordinates of $\theta \in \mathbb{R}^\iota$ over finite `ι` are rational,
$\overline{S(\theta)}$ contains no nonzero real line $\mathbb{R}v$. -/
theorem not_exists_line_subset_closure_modZOrbitSet_of_forall_rat {ι : Type*} [Finite ι]
    {θ : ι → ℝ} (hθ : ∀ i : ι, ¬ Irrational (θ i)) :
    ¬ ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ closure (modZOrbitSet θ) := by
  rintro ⟨v, hv_ne, hv_line⟩
  rw [closure_modZOrbitSet_eq_self_of_forall_rat hθ] at hv_line
  obtain ⟨D, hD_pos, hsub_grid⟩ := exists_pos_nat_mul_mem_int_of_forall_rat hθ
  have hD_posR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hex_i : ∃ i : ι, v i ≠ 0 := by by_contra! hall; exact hv_ne (funext hall)
  rcases hex_i with ⟨i₀, hi₀⟩
  let t : ℝ := 1 / (2 * (D : ℝ) * |v i₀|)
  obtain ⟨a, ha⟩ := hsub_grid (t • v) (hv_line t) i₀
  simp only [Pi.smul_apply, smul_eq_mul] at ha
  have habs : |(a : ℝ)| = 1 / 2 := by
    rw [← ha, abs_mul, abs_mul, abs_of_pos hD_posR, abs_of_pos (by positivity : 0 < t)]
    have hv_abs : |v i₀| ≠ 0 := abs_ne_zero.mpr hi₀; dsimp [t]; field_simp [hD_posR.ne', hv_abs]
  have h2a_int : |(2 * a : ℤ)| = 1 := by
    exact_mod_cast (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), habs]; ring :
      |(2 * (a : ℝ))| = 1)
  rcases abs_cases (2 * a) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

private lemma exists_int_approx_of_torusMk_dist_lt {d : ℕ} {α yTarget : Fin d → ℝ}
    {m_nat : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hm_dist : dist (torusMk yTarget) (m_nat • torusMk α) < δ / 2) (idx : Fin d) :
    ∃ z : ℤ, |((m_nat : ℝ) * α idx + (z : ℝ)) - yTarget idx| < δ := by
  have hle := (dist_le_pi_dist (torusMk yTarget) (m_nat • torusMk α) idx).trans_lt hm_dist
  have hmk : (m_nat • torusMk α) idx = QuotientAddGroup.mk ((m_nat : ℝ) * α idx) := by
    simp [torusMk_apply]
  rw [dist_comm, dist_eq_norm, hmk, torusMk_apply, ← QuotientAddGroup.mk_sub] at hle
  obtain ⟨s, hs_mem, hs_norm⟩ := QuotientAddGroup.exists_norm_add_lt
    (AddSubgroup.zmultiples (1 : ℝ)) (((m_nat : ℝ) * α idx) - yTarget idx) (half_pos hδ_pos)
  rcases AddSubgroup.mem_zmultiples_iff.mp hs_mem with ⟨z, rfl⟩
  simp only [zsmul_one, Real.norm_eq_abs] at hs_norm; refine ⟨z, ?_⟩
  calc |((m_nat : ℝ) * α idx + (z : ℝ)) - yTarget idx|
      = |(((m_nat : ℝ) * α idx) - yTarget idx) + (z : ℝ)| := by ring_nf
    _ < ‖(QuotientAddGroup.mk (((m_nat : ℝ) * α idx) - yTarget idx) : UnitAddCircle)‖ + δ / 2 :=
        hs_norm
    _ < δ := by linarith

private lemma exists_snf_nonresonant_reduction {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∃ i₀ : Fin n, Irrational (θ i₀)) :
    ∃ (d : ℕ) (u : Basis (Fin n) ℤ (Fin n → ℤ)) (B : Matrix (Fin n) (Fin n) ℤ)
      (S : Finset (Fin n)) (eSc : Fin d ≃ ↑Sᶜ) (N : ℕ), 0 < d ∧ 0 < N ∧
      (∀ (x : Fin n → ℝ) (i : Fin n),
        x i = ∑ j : Fin n, (B j i : ℝ) * ∑ k : Fin n, (u j k : ℝ) * x k) ∧
      (∀ j j' : Fin n, ∑ i : Fin n, u j i * B j' i = if j' = j then 1 else 0) ∧
      (∀ j ∈ S, ∃ m : ℤ, ∑ i : Fin n, (u j i : ℝ) * ((N : ℝ) * θ i) = (m : ℝ)) ∧
      IsNonResonantModZ (fun idx : Fin d ↦
        ∑ i : Fin n, (u (eSc idx).val i : ℝ) * ((N : ℝ) * θ i)) := by
  let L := modZRelationSubmodule θ
  obtain ⟨r, snf⟩ := L.smithNormalForm (Pi.basisFun ℤ (Fin n))
  have hr_le : r ≤ n := by simpa using Fintype.card_le_of_injective snf.f snf.f.injective
  have ha_ne : ∀ s : Fin r, snf.a s ≠ 0 := fun s ha0 ↦
    snf.bN.ne_zero s (Subtype.ext (by rw [snf.snf s, ha0, zero_smul] : (snf.bN s : Fin n → ℤ) = 0))
  let A : Matrix (Fin n) (Fin n) ℤ := (Pi.basisFun ℤ (Fin n)).toMatrix snf.bM
  let B : Matrix (Fin n) (Fin n) ℤ := snf.bM.toMatrix (Pi.basisFun ℤ (Fin n))
  have hA_apply : ∀ k j : Fin n, A k j = snf.bM j k := fun k j ↦ by
    simp [A, Module.Basis.toMatrix_apply]
  have hAB : A * B = 1 := by simp [A, B]
  have hBA : B * A = 1 := by simp [A, B]
  have hreconstruct : ∀ (x : Fin n → ℝ) (i : Fin n),
      x i = ∑ j : Fin n, (B j i : ℝ) * ∑ k : Fin n, (snf.bM j k : ℝ) * x k := fun x i ↦ by
    calc x i = ∑ k : Fin n, ((A * B) k i : ℝ) * x k := by simp [hAB, Matrix.one_apply]
      _ = ∑ k : Fin n, (∑ j : Fin n, (snf.bM j k : ℝ) * (B j i : ℝ)) * x k := by
          simp [Matrix.mul_apply, hA_apply]
      _ = ∑ j : Fin n, (B j i : ℝ) * ∑ k : Fin n, (snf.bM j k : ℝ) * x k := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hr_lt : r < n := by
    by_contra! hge
    have hsurj : Function.Surjective snf.f :=
      (Finite.injective_iff_surjective_of_equiv (finCongr (le_antisymm hr_le hge))).mp
        snf.f.injective
    have hrat_bM : ∀ j : Fin n, ∃ q : ℚ, ∑ i : Fin n, (snf.bM j i : ℝ) * θ i = (q : ℝ) := by
      intro j; obtain ⟨s, rfl⟩ := hsurj j
      have hmem : snf.a s • snf.bM (snf.f s) ∈ L := by rw [← snf.snf s]; exact (snf.bN s).property
      rcases hmem with ⟨m, hm⟩
      have hmul : (snf.a s : ℝ) * ∑ i : Fin n, (snf.bM (snf.f s) i : ℝ) * θ i = (m : ℝ) := by
        rw [Finset.mul_sum]; simpa [Pi.smul_apply, mul_assoc] using hm
      exact ⟨(m : ℚ) / (snf.a s : ℚ), by
        push_cast; exact eq_div_of_mul_eq (Int.cast_ne_zero.mpr (ha_ne s)) (by linarith)⟩
    rcases hθ with ⟨i₀, hi₀⟩; choose q hq using hrat_bM
    have hi₀_eq : θ i₀ = ∑ j : Fin n, (B j i₀ : ℝ) * (q j : ℝ) := by
      rw [hreconstruct θ i₀]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hq j]
    exact hi₀ ⟨∑ j : Fin n, (B j i₀ : ℚ) * q j, by push_cast; exact hi₀_eq.symm⟩
  let S : Finset (Fin n) := Finset.univ.map snf.f
  have hcardSc : Sᶜ.card = n - r := by rw [Finset.card_compl, Fintype.card_fin]; simp [S]
  let eSc : Fin (n - r) ≃ ↑Sᶜ := (Sᶜ.orderIsoOfFin hcardSc).toEquiv
  have hpair : ∀ j j' : Fin n, ∑ i : Fin n, snf.bM j i * B j' i = if j' = j then 1 else 0 := by
    intro j j'; have h := congr_fun (congr_fun hBA j') j
    rw [Matrix.mul_apply, Matrix.one_apply] at h; simpa [hA_apply, mul_comm] using h
  let N : ℕ := ∏ s : Fin r, (snf.a s).natAbs
  have hN_pos : 0 < N := Finset.prod_pos fun s _ ↦ Int.natAbs_pos.mpr (ha_ne s)
  have hθ'_S : ∀ j ∈ S, ∃ m : ℤ, ∑ i : Fin n, (snf.bM j i : ℝ) * ((N : ℝ) * θ i) = (m : ℝ) := by
    intro j hj; rcases Finset.mem_map.mp hj with ⟨s, -, rfl⟩
    obtain ⟨q_div, hq_div⟩ : snf.a s ∣ (N : ℤ) :=
      Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ (Finset.mem_univ s)))
    have hmem : (N : ℤ) • snf.bM (snf.f s) ∈ L := by
      rw [hq_div, mul_comm, mul_smul,
        ← snf.snf s]; exact Submodule.smul_mem L q_div (snf.bN s).property
    rcases hmem with ⟨m, hm⟩
    exact ⟨m, by simpa [Pi.smul_apply, mul_assoc, mul_left_comm] using hm⟩
  refine ⟨n - r, snf.bM, B, S, eSc, N, Nat.sub_pos_of_lt hr_lt, hN_pos, hreconstruct, hpair,
    hθ'_S, fun γ hγ m hm ↦ ?_⟩
  let g : Fin (n - r) → Fin n := fun idx ↦ (eSc idx).val
  have hg_notMem : ∀ idx, g idx ∉ S := fun idx ↦ Finset.mem_compl.mp (eSc idx).property
  have hg_inj : Function.Injective g := fun x y hxy ↦ eSc.injective (Subtype.ext hxy)
  let k0 : Fin n → ℤ := ∑ idx : Fin (n - r), γ idx • snf.bM (g idx)
  have hk_mem : (N : ℤ) • k0 ∈ L := ⟨m, by
    rw [← hm]; simp only [k0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun i _ ↦
      by ring⟩
  let kSub : L := ⟨(N : ℤ) • k0, hk_mem⟩
  have hcL : ∑ s : Fin r, snf.bN.repr kSub s • (snf.bN s : Fin n → ℤ) = (N : ℤ) • k0 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congr_arg Subtype.val (snf.bN.sum_repr kSub)
  refine hγ (funext fun idx ↦ ?_)
  have hlhs : snf.bM.repr ((N : ℤ) • k0) (g idx) = (N : ℤ) * γ idx := by
    simp only [k0, map_smul, map_sum, FunLike.coe_smul, FunLike.coe_sum,
      Pi.smul_apply, Finset.sum_apply, Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single idx]
    · simp
    · intro idx' _ hne; simp [show g idx' ≠ g idx from fun h ↦ hne (hg_inj h)]
    · simp
  have hrhs :
      snf.bM.repr (∑ s : Fin r, snf.bN.repr kSub s • (snf.bN s : Fin n → ℤ)) (g idx) = 0 := by
    simp only [snf.snf, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Basis.repr_self, smul_eq_mul]
    exact Finset.sum_eq_zero fun s _ ↦ by
      simp [show snf.f s ≠ g idx from
        fun h ↦ hg_notMem idx (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, h⟩)]
  rw [← hcL] at hlhs
  exact (mul_eq_zero.mp (hlhs.symm.trans hrhs)).resolve_left (Int.natCast_ne_zero.mpr hN_pos.ne')

private lemma exists_primitive_line_subset_closure_modZOrbitSet_fin {n : ℕ} {θ : Fin n → ℝ}
    (hθ : ∃ i₀ : Fin n, Irrational (θ i₀)) :
    ∃ w : Fin n → ℤ, Module.IsUnimodular ℤ w ∧
      ∀ t : ℝ, (fun i : Fin n ↦ t * (w i : ℝ)) ∈ closure (modZOrbitSet θ) := by
  obtain ⟨d, u, B, S, eSc, N, hd_pos, -, hreconstruct, hpair, hθ'_S, hα⟩ :=
    exists_snf_nonresonant_reduction hθ
  let g : Fin d → Fin n := fun idx ↦ (eSc idx).val
  have hg_notMem : ∀ idx : Fin d, g idx ∉ S := fun idx ↦ Finset.mem_compl.mp (eSc idx).property
  have hg_inj : Function.Injective g := fun x y hxy ↦ eSc.injective (Subtype.ext hxy)
  let α : Fin d → ℝ := fun idx ↦ ∑ i : Fin n, (u (g idx) i : ℝ) * ((N : ℝ) * θ i)
  let idx₀ : Fin d := ⟨0, hd_pos⟩
  let w : Fin n → ℤ := fun i ↦ B (g idx₀) i
  have hw_prim : Module.IsUnimodular ℤ w := Module.isUnimodular_int_iff.mpr
    ⟨{ toFun := fun x ↦ ∑ i : Fin n, u (g idx₀) i * x i, map_zero' := by simp,
       map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib] },
     by simpa [w] using hpair (g idx₀) (g idx₀)⟩
  refine ⟨w, hw_prim, fun t ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  let Mbound : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |(B j i : ℝ)|
  have hMbound_pos : 0 < Mbound := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |(B j i : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let δ : ℝ := ε / Mbound
  have hδ_pos : 0 < δ := div_pos hε hMbound_pos
  let yTarget : Fin d → ℝ := Pi.single idx₀ t
  obtain ⟨m_nat, hm_dist⟩ := Metric.denseRange_iff.mp
    (denseRange_nsmul_torusMk_of_isNonResonantModZ hα) (torusMk yTarget) (δ / 2) (half_pos hδ_pos)
  choose zSc hzSc using exists_int_approx_of_torusMk_dist_lt hδ_pos hm_dist
  choose mS hmS using hθ'_S
  let z_dual : Fin n → ℤ := fun j ↦
    if hj : j ∈ S then -(m_nat : ℤ) * mS j hj else zSc (eSc.symm ⟨j, Finset.mem_compl.mpr hj⟩)
  let z : Fin n → ℤ := fun i ↦ ∑ j : Fin n, B j i * z_dual j
  have hz_pair : ∀ j : Fin n, ∑ i : Fin n, u j i * z i = z_dual j := fun j ↦ by
    calc ∑ i : Fin n, u j i * z i
        = ∑ j' : Fin n, z_dual j' * ∑ i : Fin n, u j i * B j' i := by
          simp only [z, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = z_dual j := by simp [hpair]
  let m_tot : ℤ := (m_nat : ℤ) * (N : ℤ)
  let yApprox : Fin n → ℝ := fun i ↦ (m_tot : ℝ) * θ i + (z i : ℝ)
  refine ⟨yApprox, ⟨m_tot, z, rfl⟩, (dist_pi_lt_iff hε).mpr fun i ↦ ?_⟩
  let diffVec : Fin n → ℝ := fun k ↦ yApprox k - t * (w k : ℝ)
  have hdiff_u : ∀ j : Fin n, |∑ k : Fin n, (u j k : ℝ) * diffVec k| ≤ δ := fun j ↦ by
    have hz_real : ∑ k : Fin n, (u j k : ℝ) * (z k : ℝ) = (z_dual j : ℝ) := by
      exact_mod_cast hz_pair j
    have hw_real : ∑ k : Fin n, (u j k : ℝ) * (w k : ℝ) = if g idx₀ = j then 1 else 0 := by
      simpa [w] using congr_arg (Int.cast : ℤ → ℝ) (hpair j (g idx₀))
    have hexpand : ∑ k : Fin n, (u j k : ℝ) * diffVec k =
        (m_nat : ℝ) * (∑ k : Fin n, (u j k : ℝ) * ((N : ℝ) * θ k)) + (z_dual j : ℝ) -
        t * (if g idx₀ = j then 1 else 0) := by
      rw [← hz_real, ← hw_real]
      simp only [diffVec, yApprox, m_tot, Finset.mul_sum, Int.cast_mul, Int.cast_natCast,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hexpand]
    by_cases hj : j ∈ S
    · have hgj : g idx₀ ≠ j := fun h ↦ hg_notMem idx₀ (h ▸ hj)
      simp only [z_dual, hj, ↓reduceDIte, hmS j hj, hgj, ↓reduceIte, mul_zero, sub_zero,
        Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      ring_nf; rw [abs_zero]; exact hδ_pos.le
    · let idx : Fin d := eSc.symm ⟨j, Finset.mem_compl.mpr hj⟩
      have hg_idx : g idx = j := by simp [g, idx]
      have hyT : yTarget idx = t * (if g idx₀ = j then 1 else 0) := by
        by_cases h0 : idx = idx₀
        · simp [yTarget, h0, show g idx₀ = j by rw [← h0, hg_idx]]
        · simp [yTarget, Pi.single_eq_of_ne h0,
            show g idx₀ ≠ j by rw [← hg_idx]; exact fun h ↦ h0 (hg_inj h.symm)]
      simp only [z_dual, hj, ↓reduceDIte]
      rw [← (by simp [α, hg_idx] : α idx = ∑ k : Fin n, (u j k : ℝ) * ((N : ℝ) * θ k)), ← hyT]
      exact (hzSc idx).le
  rw [Real.dist_eq, abs_sub_comm]; change |diffVec i| < ε; rw [hreconstruct diffVec i]
  calc |∑ j : Fin n, (B j i : ℝ) * ∑ k : Fin n, (u j k : ℝ) * diffVec k|
      ≤ ∑ j : Fin n, |(B j i : ℝ) * ∑ k : Fin n, (u j k : ℝ) * diffVec k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, |(B j i : ℝ)| * δ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_u j) (abs_nonneg _)
    _ = (∑ j : Fin n, |(B j i : ℝ)|) * δ := (Finset.sum_mul _ _ _).symm
    _ < Mbound * δ := mul_lt_mul_of_pos_right (by
        have hle_sum := Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin n, |(B j i' : ℝ)|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        linarith) hδ_pos
    _ = ε := mul_div_cancel₀ ε hMbound_pos.ne'

/-- **Kronecker primitive-line theorem**: if $\theta \in \mathbb{R}^\iota$ over finite `ι` has an
irrational coordinate, then there exists a primitive `w : ι → ℤ` such that the real line
`t ↦ fun i ↦ t * (w i : ℝ)` lies in `closure (modZOrbitSet θ)`. -/
theorem exists_primitive_line_subset_closure_modZOrbitSet {ι : Type*} [Finite ι] {θ : ι → ℝ}
    (hθ : ∃ i₀ : ι, Irrational (θ i₀)) :
    ∃ w : ι → ℤ, Module.IsUnimodular ℤ w ∧
      ∀ t : ℝ, (fun i : ι ↦ t * (w i : ℝ)) ∈ closure (modZOrbitSet θ) := by
  cases nonempty_fintype ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rcases hθ with ⟨i₀, hi₀⟩
  obtain ⟨w_fin, hw_prim_fin, hw_line_fin⟩ :=
    exists_primitive_line_subset_closure_modZOrbitSet_fin
      (θ := θ ∘ e.symm) ⟨e i₀, by simpa using hi₀⟩
  rcases Module.isUnimodular_int_iff.mp hw_prim_fin with ⟨φ, hφ⟩
  have hw_prim : Module.IsUnimodular ℤ (w_fin ∘ e) :=
    Module.isUnimodular_int_iff.mpr
      ⟨AddMonoidHom.mk' (fun x ↦ φ (x ∘ e.symm)) fun x y ↦ φ.map_add (x ∘ e.symm) (y ∘ e.symm),
        by simpa [Function.comp_def] using hφ⟩
  refine ⟨w_fin ∘ e, hw_prim, fun t ↦ ?_⟩
  let reidx : (Fin (Fintype.card ι) → ℝ) → (ι → ℝ) := fun u i ↦ u (e i)
  have h_img : reidx '' modZOrbitSet (θ ∘ e.symm) ⊆ modZOrbitSet θ := by
    rintro _ ⟨y, ⟨m, z_fin, rfl⟩, rfl⟩; exact ⟨m, z_fin ∘ e, by ext i; simp [reidx]⟩
  exact closure_mono h_img (image_closure_subset_closure_image
    (continuous_pi fun i ↦ continuous_apply (e i)) ⟨_, hw_line_fin t, rfl⟩)

/-- **Kronecker line-containment dichotomy** (`List.TFAE`) for $S(\theta)$: irrational coordinate
of `θ`, primitive integer line in $\overline{S(\theta)}$, or nonzero real line in
$\overline{S(\theta)}$. -/
theorem kronecker_line_closure_modZOrbitSet_tfae {ι : Type*} [Finite ι] (θ : ι → ℝ) :
    List.TFAE [∃ i₀ : ι, Irrational (θ i₀),
      ∃ w : ι → ℤ, Module.IsUnimodular ℤ w ∧
        ∀ t : ℝ, (fun i : ι ↦ t * (w i : ℝ)) ∈ closure (modZOrbitSet θ),
      ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ closure (modZOrbitSet θ)] := by
  tfae_have 1 → 2 := exists_primitive_line_subset_closure_modZOrbitSet
  tfae_have 2 → 3 := by
    rintro ⟨w, hw_prim, hw_line⟩
    refine ⟨fun i : ι ↦ (w i : ℝ), fun h0 ↦ hw_prim.ne_zero ?_, hw_line⟩
    ext i; exact Int.cast_injective (by simpa using congr_fun h0 i : (w i : ℝ) = ((0 : ℤ) : ℝ))
  tfae_have 3 → 1 := fun h3 ↦ by
    by_contra! hrat; exact not_exists_line_subset_closure_modZOrbitSet_of_forall_rat hrat h3
  tfae_finish

/-- If `f : (ι → ℝ) → Y` into a Hausdorff space `Y` over finite `ι` is continuous,
$\mathbb{Z}^\iota$-periodic, and `θ`-periodic for `θ : ι → ℝ` with an irrational coordinate, then
`f` is constant along a primitive integer line `t ↦ x + t • fun i ↦ (w i : ℝ)`. -/
theorem exists_primitive_line_const_of_zPeriodic {ι Y : Type*} [Finite ι]
    [TopologicalSpace Y] [T2Space Y] {f : (ι → ℝ) → Y} (hf_cont : Continuous f)
    (hf_int : ∀ (x : ι → ℝ) (z : ι → ℤ), f (x + fun i ↦ (z i : ℝ)) = f x)
    {θ : ι → ℝ} (hf_θ : ∀ x : ι → ℝ, f (x + θ) = f x) (hθ : ∃ i₀ : ι, Irrational (θ i₀)) :
    ∃ w : ι → ℤ, Module.IsUnimodular ℤ w ∧
      ∀ (t : ℝ) (x : ι → ℝ), f (x + t • fun i : ι ↦ (w i : ℝ)) = f x := by
  have hf_zsmul : ∀ (m : ℤ) (x : ι → ℝ), f (x + (m : ℝ) • θ) = f x := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ n ih =>
      intro x; rw [show x + (((n : ℤ) + 1 : ℤ) : ℝ) • θ = (x + ((n : ℤ) : ℝ) • θ) + θ by
        ext i; push_cast; simp [Pi.add_apply, Pi.smul_apply]; ring, hf_θ, ih]
    | pred n ih =>
      intro x; rw [← hf_θ, show (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) • θ) + θ =
        x + ((-(n : ℤ) : ℤ) : ℝ) • θ by ext i; push_cast; simp [Pi.add_apply, Pi.smul_apply]; ring,
        ih]
  have hf_orbit : ∀ (x : ι → ℝ), ∀ y ∈ modZOrbitSet θ, f (x + y) = f x := by
    rintro x y ⟨m, z, rfl⟩
    have hsplit : (x + fun i ↦ (m : ℝ) * θ i + (z i : ℝ)) =
        (x + (m : ℝ) • θ) + fun i ↦ (z i : ℝ) := by
      ext i; simp [Pi.add_apply, Pi.smul_apply, add_assoc]
    rw [hsplit, hf_int, hf_zsmul]
  obtain ⟨w, hw_prim, hw_line⟩ := exists_primitive_line_subset_closure_modZOrbitSet hθ
  refine ⟨w, hw_prim, fun t x ↦ ?_⟩
  have hclosed : IsClosed {y : ι → ℝ | f (x + y) = f x} :=
    isClosed_eq (hf_cont.comp (continuous_const.add continuous_id)) continuous_const
  exact hclosed.closure_subset_iff.mpr (hf_orbit x) (hw_line t)

/-- If `f : E → Y` on a topological real vector space `E` with finite basis `b : Basis ι ℝ E` into
a Hausdorff space `Y` is continuous, `basisLattice b`-periodic, and invariant under `h : E` with an
irrational coordinate `b.repr h i₀`, then there exists a primitive `w : ι → ℤ` such that
$v = \sum_{i \in \iota} w_i b_i \in \Lambda(b) \setminus \{0\}$ satisfies `f (x + t • v) = f x` for
all `t : ℝ` and `x : E`. -/
theorem exists_primitive_basisLattice_line_const_of_isLatticePeriodic {ι E Y : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [TopologicalSpace Y] [T2Space Y] (b : Basis ι ℝ E) {f : E → Y} (hf_cont : Continuous f)
    (hf_per : IsLatticePeriodic (basisLattice b) f)
    {h : E} (hf_h : ∀ x : E, f (x + h) = f x) (hh_irr : ∃ i₀ : ι, Irrational (b.repr h i₀)) :
    ∃ w : ι → ℤ, Module.IsUnimodular ℤ w ∧
      (∑ i : ι, w i • b i) ∈ basisLattice b ∧ (∑ i : ι, w i • b i) ≠ 0 ∧
      ∀ (t : ℝ) (x : E), f (x + t • ∑ i : ι, w i • b i) = f x := by
  let Ψ : (ι → ℝ) → E := fun c ↦ ∑ i : ι, c i • b i
  have hΨ_cont : Continuous Ψ :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hΨ_add : ∀ c d : ι → ℝ, Ψ (c + d) = Ψ c + Ψ d := fun c d ↦ by
    simp only [Ψ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  let g : (ι → ℝ) → Y := f ∘ Ψ
  have hg_int : ∀ (c : ι → ℝ) (z : ι → ℤ), g (c + fun i ↦ (z i : ℝ)) = g c := fun c z ↦ by
    dsimp [g]; rw [hΨ_add]
    refine hf_per (Ψ c) (Ψ fun i ↦ (z i : ℝ)) ((mem_basisLattice_iff b).mpr ⟨z, ?_⟩)
    exact Finset.sum_congr rfl fun i _ ↦ Int.cast_smul_eq_zsmul ℝ (z i) (b i)
  let θ : ι → ℝ := fun i ↦ b.repr h i
  have hg_θ : ∀ c : ι → ℝ, g (c + θ) = g c := fun c ↦ by
    dsimp [g]; rw [hΨ_add, show Ψ θ = h from b.sum_repr h, hf_h]
  obtain ⟨w, hw_prim, hw_const⟩ :=
    exists_primitive_line_const_of_zPeriodic (hf_cont.comp hΨ_cont) hg_int hg_θ hh_irr
  have hv_mem : (∑ i : ι, w i • b i) ∈ basisLattice b := (mem_basisLattice_iff b).mpr ⟨w, rfl⟩
  have hv_ne : (∑ i : ι, w i • b i) ≠ 0 := fun hv0 ↦ hw_prim.ne_zero <| by
    have hvR : (∑ i : ι, (w i : ℝ) • b i) = 0 := by simpa only [Int.cast_smul_eq_zsmul] using hv0
    ext j; classical
    have hj := congr_arg (fun x ↦ b.repr x j) hvR
    simp only [map_sum, map_smul, Basis.repr_self, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero, FunLike.coe_zero, Pi.zero_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [Finsupp.single_eq_same, mul_one] at hj; exact Int.cast_eq_zero.mp hj
    · intro i _ hij; simp [Finsupp.single_eq_of_ne hij.symm]
    · simp
  refine ⟨w, hw_prim, hv_mem, hv_ne, fun t x ↦ ?_⟩
  let c : ι → ℝ := fun i ↦ b.repr x i
  have hΨ_w : Ψ (t • fun i : ι ↦ (w i : ℝ)) = t • ∑ i : ι, w i • b i := by
    dsimp [Ψ]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul, Int.cast_smul_eq_zsmul]
  have hstep := hw_const t c
  dsimp [g] at hstep
  rwa [hΨ_add, show Ψ c = x from b.sum_repr x, hΨ_w] at hstep

end KroneckerAndPeriodic

end Dynamics
