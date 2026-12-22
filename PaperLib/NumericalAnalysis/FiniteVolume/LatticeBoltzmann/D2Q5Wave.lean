module

public import PaperLib.NumericalAnalysis.FiniteVolume.LatticeBoltzmann.Equilibrium
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# D2Q5 Lattice Boltzmann Model for the Two-Dimensional Discrete Wave Equation

Formalizes Chopard's two-dimensional five-velocity (`D2Q5`) Lattice Boltzmann model for the linear
wave equation on `ℤ × ℤ`: opposite-direction involution, lattice velocity shifts and moment
identities, local wave equilibrium, parameter admissibility, BGK collision at `τ = Δt / 2`, exact
involutivity, and derivation of the second-order finite-difference wave equation in lattice and
physical units.

## Main definitions

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Opp`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5OppEquiv`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Shift`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5Vel`: D2Q5 opposite-direction involution,
  integer lattice shifts, and Euclidean velocities.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5WaveStencil`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.waveEqDist`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.waveEqDistOf`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.IsWaveEqAdmissible`: D2Q5 quadrature stencil, local
  wave equilibrium, and parameter admissibility.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.waveBgkCollision`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.IsD2Q5WaveSolution`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.discreteLaplacian2D`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.waveSpeedFromParam`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.d2q5WaveEvolve`: BGK collision operator, discrete
  solution predicate, five-point discrete Laplacian, physical wave speed, and recursive
  time-evolution operator.

## Main results

* `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroDensity_waveEqDist`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroVelocity_waveEqDist`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.secondMoment_waveEqDist`: zeroth-, first-, and
  isotropic second-order moment identities for `waveEqDist`.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroDensity_waveBgkCollision`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.macroVelocity_waveBgkCollision`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.waveBgkCollision_chopard_involutive`: mass and
  momentum conservation of the BGK collision operator, opposite-direction reduction at `τ = Δt / 2`,
  and exact involutivity.
* `PaperLib.NumericalAnalysis.LatticeBoltzmann.chopard_discrete_wave_equation`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.chopard_discrete_wave_equation_scaled`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.isD2Q5WaveSolution_d2q5WaveEvolve`,
  `PaperLib.NumericalAnalysis.LatticeBoltzmann.exists_nontrivial_isD2Q5WaveSolution`: discrete 2D
  wave equation in lattice and physical units with wave speed `c_w = (Δh / Δt) √(2a)` and
  nontrivial constructive trajectory.

## References

* G. Yan, *A Lattice Boltzmann Equation for Waves*, Journal of Computational Physics 161 (2000),
  61–69, doi:10.1006/jcph.2000.6486.
* S. Succi, *The Lattice Boltzmann Equation for Fluid Dynamics and Beyond*,
  Oxford University Press, 2001, doi:10.1093/oso/9780198503989.001.0001.
* Y. H. Qian, D. d'Humières, and P. Lallemand,
  *Lattice BGK Models for Navier-Stokes Equation*, Europhysics Letters 17 (1992), 479–484,
  doi:10.1209/0295-5075/17/6/001.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, doi:10.1137/1.9780898717839.
* Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, *A Lattice Boltzmann
  Method for Elastic Solids Under Plane Strain Deformation*, arXiv:2301.00228 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.LatticeBoltzmann

open scoped InnerProductSpace

/-! ### 1. D2Q5 Lattice Geometry, Opposite Directions, and Velocity Moments -/

section LatticeGeometry

/-- Opposite-direction involution on the five D2Q5 velocity indices:
`0 ↦ 0`, `1 ↦ 3`, `2 ↦ 4`, `3 ↦ 1`, `4 ↦ 2`. -/
@[expose] def d2q5Opp : Fin 5 → Fin 5 := ![0, 3, 4, 1, 2]

theorem d2q5Opp_def : d2q5Opp = ![0, 3, 4, 1, 2] := rfl

@[simp, grind =]
theorem d2q5Opp_d2q5Opp (α : Fin 5) : d2q5Opp (d2q5Opp α) = α := by fin_cases α <;> rfl

@[simp, grind =]
theorem d2q5Opp_eq_zero_iff (α : Fin 5) : d2q5Opp α = 0 ↔ α = 0 := by fin_cases α <;> decide

theorem d2q5Opp_ne_zero {α : Fin 5} (hα : α ≠ 0) : d2q5Opp α ≠ 0 :=
  fun h ↦ hα ((d2q5Opp_eq_zero_iff α).mp h)

/-- Equivalence on `Fin 5` induced by `d2q5Opp`. -/
@[expose] def d2q5OppEquiv : Fin 5 ≃ Fin 5 where
  toFun := d2q5Opp
  invFun := d2q5Opp
  left_inv := d2q5Opp_d2q5Opp
  right_inv := d2q5Opp_d2q5Opp

/-- Integer lattice displacement vectors on `ℤ × ℤ` for the D2Q5 stencil:
`e_0 = (0,0)`, `e_1 = (1,0)`, `e_2 = (0,1)`, `e_3 = (-1,0)`, `e_4 = (0,-1)`. -/
@[expose] def d2q5Shift : Fin 5 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)]

theorem d2q5Shift_def : d2q5Shift = ![(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)] := rfl

@[simp, grind =]
theorem d2q5Shift_opp (α : Fin 5) :
    d2q5Shift (d2q5Opp α) = (-(d2q5Shift α).1, -(d2q5Shift α).2) := by fin_cases α <;> rfl

/-- Discrete Euclidean velocity vector `v_α = c e_α ∈ EuclideanSpace ℝ (Fin 2)` for the D2Q5
lattice at lattice speed `c = Δh / Δt`. -/
@[expose] def d2q5Vel (c : ℝ) (α : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c * ((d2q5Shift α).1 : ℝ), c * ((d2q5Shift α).2 : ℝ)]

theorem d2q5Vel_def (c : ℝ) (α : Fin 5) :
    d2q5Vel c α = WithLp.toLp 2 ![c * ((d2q5Shift α).1 : ℝ), c * ((d2q5Shift α).2 : ℝ)] := rfl

@[simp, grind =]
theorem d2q5Vel_zero_coord (c : ℝ) (α : Fin 5) : d2q5Vel c α 0 = c * ((d2q5Shift α).1 : ℝ) := rfl

@[simp, grind =]
theorem d2q5Vel_one_coord (c : ℝ) (α : Fin 5) : d2q5Vel c α 1 = c * ((d2q5Shift α).2 : ℝ) := rfl

@[simp, grind =]
theorem d2q5Vel_opp (c : ℝ) (α : Fin 5) : d2q5Vel c (d2q5Opp α) = -d2q5Vel c α := by
  ext i; fin_cases i <;> fin_cases α <;> simp [d2q5Vel, d2q5Opp, d2q5Shift]

/-- Coordinate expansion of `⟪d2q5Vel c α, J⟫_ℝ`. -/
theorem inner_d2q5Vel (c : ℝ) (α : Fin 5) (J : EuclideanSpace ℝ (Fin 2)) :
    ⟪d2q5Vel c α, J⟫_ℝ = c * ((d2q5Shift α).1 : ℝ) * J 0 + c * ((d2q5Shift α).2 : ℝ) * J 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

@[simp]
theorem sum_d2q5Vel (c : ℝ) : ∑ α : Fin 5, d2q5Vel c α = 0 := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_five, d2q5Vel, d2q5Shift]

theorem sum_inner_d2q5Vel (c : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 5, ⟪d2q5Vel c α, J⟫_ℝ = 0 := by
  simp [inner_d2q5Vel, Fin.sum_univ_five, d2q5Shift]

/-- Second-order isotropy of the unweighted D2Q5 velocity set:
`∑ α, v_{α,i} v_{α,j} = 2 c² δ_{ij}`. -/
theorem sum_d2q5Vel_mul_d2q5Vel (c : ℝ) (i j : Fin 2) :
    ∑ α : Fin 5, d2q5Vel c α i * d2q5Vel c α j = if i = j then 2 * c ^ 2 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_five, d2q5Vel, d2q5Shift] <;> ring

/-- Vector reconstruction identity `∑ α, ⟪v_α, J⟫_ℝ • v_α = (2 c²) • J`. -/
theorem sum_inner_d2q5Vel_smul (c : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    ∑ α : Fin 5, ⟪d2q5Vel c α, J⟫_ℝ • d2q5Vel c α = (2 * c ^ 2) • J := by
  ext i
  fin_cases i <;>
    · simp only [Fin.sum_univ_five, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_d2q5Vel]
      simp [d2q5Vel, d2q5Shift]; ring

end LatticeGeometry

/-! ### 2. D2Q5 Wave Stencil, Equilibrium Distribution, and Parameter Admissibility -/

section Equilibrium

/-- Five-velocity two-dimensional lattice quadrature stencil for the wave model with rest weight
`a₀`, cardinal weights `a`, and lattice velocity scale `c`. -/
@[expose] def d2q5WaveStencil (a₀ a c : ℝ) : LatticeStencil 2 5 where
  vel := d2q5Vel c
  weight := ![a₀, a, a, a, a]

theorem d2q5WaveStencil_def (a₀ a c : ℝ) :
    d2q5WaveStencil a₀ a c = { vel := d2q5Vel c, weight := ![a₀, a, a, a, a] } := rfl

@[simp, grind =]
theorem d2q5WaveStencil_vel (a₀ a c : ℝ) : (d2q5WaveStencil a₀ a c).vel = d2q5Vel c := rfl

@[simp, grind =]
theorem d2q5WaveStencil_weight (a₀ a c : ℝ) :
    (d2q5WaveStencil a₀ a c).weight = ![a₀, a, a, a, a] := rfl

/-- Explicit coordinate formula for the macroscopic momentum vector on `d2q5WaveStencil`. -/
theorem macroVelocity_d2q5WaveStencil (a₀ a c : ℝ) (f : Fin 5 → ℝ) :
    macroVelocity (d2q5WaveStencil a₀ a c) f =
      WithLp.toLp 2 ![c * (f 1 - f 3), c * (f 2 - f 4)] := by
  ext i; fin_cases i <;> simp [macroVelocity_apply, Fin.sum_univ_five, d2q5Shift] <;> ring

@[grind =]
theorem macroVelocity_d2q5WaveStencil_zero (a₀ a c : ℝ) (f : Fin 5 → ℝ) :
    macroVelocity (d2q5WaveStencil a₀ a c) f 0 = c * (f 1 - f 3) := by
  rw [macroVelocity_d2q5WaveStencil]; rfl

@[grind =]
theorem macroVelocity_d2q5WaveStencil_one (a₀ a c : ℝ) (f : Fin 5 → ℝ) :
    macroVelocity (d2q5WaveStencil a₀ a c) f 1 = c * (f 2 - f 4) := by
  rw [macroVelocity_d2q5WaveStencil]; rfl

/-- Chopard's D2Q5 local equilibrium distribution parameterized by rest weight `a₀`, cardinal weight
`a`, flux coefficient `b`, lattice speed `c`, scalar field `u`, and flux vector `J`. -/
@[expose] noncomputable def waveEqDist (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2))
    (α : Fin 5) : ℝ :=
  if α = 0 then a₀ * u else a * u + b * (⟪d2q5Vel c α, J⟫_ℝ / (2 * c ^ 2))

theorem waveEqDist_def (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) (α : Fin 5) :
    waveEqDist a₀ a b c u J α =
      if α = 0 then a₀ * u else a * u + b * (⟪d2q5Vel c α, J⟫_ℝ / (2 * c ^ 2)) := rfl

@[simp, grind =]
theorem waveEqDist_zero (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    waveEqDist a₀ a b c u J 0 = a₀ * u := by simp [waveEqDist]

theorem waveEqDist_of_ne_zero {α : Fin 5} (hα : α ≠ 0) (a₀ a b c u : ℝ)
    (J : EuclideanSpace ℝ (Fin 2)) :
    waveEqDist a₀ a b c u J α = a * u + b * (⟪d2q5Vel c α, J⟫_ℝ / (2 * c ^ 2)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hα

/-- Local equilibrium distribution evaluated at the macroscopic density and momentum of `f`. -/
@[expose] noncomputable def waveEqDistOf (a₀ a b c : ℝ) (f : Fin 5 → ℝ) : Fin 5 → ℝ :=
  waveEqDist a₀ a b c (macroDensity f) (macroVelocity (d2q5WaveStencil a₀ a c) f)

theorem waveEqDistOf_def (a₀ a b c : ℝ) (f : Fin 5 → ℝ) :
    waveEqDistOf a₀ a b c f =
      waveEqDist a₀ a b c (macroDensity f) (macroVelocity (d2q5WaveStencil a₀ a c) f) := rfl

/-- Zeroth moment of `waveEqDist` equals `(a₀ + 4a) u`. -/
theorem macroDensity_waveEqDist (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) :
    macroDensity (waveEqDist a₀ a b c u J) = (a₀ + 4 * a) * u := by
  simp [macroDensity_def, waveEqDist, inner_d2q5Vel, Fin.sum_univ_five, d2q5Shift]; ring

/-- `waveEqDist` reproduces arbitrary densities `u` for all `(u, J)` iff `a₀ + 4a = 1`. -/
theorem macroDensity_waveEqDist_forall_iff (a₀ a b c : ℝ) :
    (∀ (u : ℝ) (J : EuclideanSpace ℝ (Fin 2)), macroDensity (waveEqDist a₀ a b c u J) = u) ↔
      a₀ + 4 * a = 1 := by
  refine ⟨fun h ↦ ?_, fun h u J ↦ by rw [macroDensity_waveEqDist, h, one_mul]⟩
  have h1 := h 1 0; rw [macroDensity_waveEqDist, mul_one] at h1; exact h1

/-- First moment of `waveEqDist` equals `b • J` whenever `c ≠ 0`. -/
theorem macroVelocity_waveEqDist (a₀ a b : ℝ) {c : ℝ} (hc : c ≠ 0) (u : ℝ)
    (J : EuclideanSpace ℝ (Fin 2)) :
    macroVelocity (d2q5WaveStencil a₀ a c) (waveEqDist a₀ a b c u J) = b • J := by
  have hc2 : 2 * c ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  ext i
  fin_cases i <;>
    · simp [macroVelocity_d2q5WaveStencil, waveEqDist, inner_d2q5Vel, d2q5Shift]
      field_simp [hc2]; ring

/-- For `c ≠ 0`, `waveEqDist` reproduces arbitrary fluxes `J` for all `(u, J)` iff `b = 1`. -/
theorem macroVelocity_waveEqDist_forall_iff (a₀ a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∀ (u : ℝ) (J : EuclideanSpace ℝ (Fin 2)),
      macroVelocity (d2q5WaveStencil a₀ a c) (waveEqDist a₀ a b c u J) = J) ↔ b = 1 := by
  refine ⟨fun h ↦ ?_, fun h u J ↦ by rw [macroVelocity_waveEqDist a₀ a b hc, h, one_smul]⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h 0 (EuclideanSpace.single 0 1))
  rw [macroVelocity_waveEqDist a₀ a b hc] at h1
  simpa [PiLp.smul_apply, PiLp.single_apply] using h1

/-- Isotropic second-order momentum flux tensor of `waveEqDist`:
`∑ α, v_{α,i} v_{α,j} f^{eq}_α(u, J) = 2 a c² u δ_{ij}`. -/
theorem secondMoment_waveEqDist (a₀ a b c u : ℝ) (J : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    ∑ α : Fin 5, d2q5Vel c α i * d2q5Vel c α j * waveEqDist a₀ a b c u J α =
      if i = j then 2 * a * c ^ 2 * u else 0 := by
  fin_cases i <;> fin_cases j
  · simp only [Fin.sum_univ_five, waveEqDist, inner_d2q5Vel]; simp [d2q5Vel, d2q5Shift]; ring
  · simp only [Fin.sum_univ_five, waveEqDist, inner_d2q5Vel]; simp [d2q5Vel, d2q5Shift]
  · simp only [Fin.sum_univ_five, waveEqDist, inner_d2q5Vel]; simp [d2q5Vel, d2q5Shift]
  · simp only [Fin.sum_univ_five, waveEqDist, inner_d2q5Vel]; simp [d2q5Vel, d2q5Shift]; ring

/-- Admissibility conditions on the D2Q5 wave equilibrium parameters `(a₀, a, b)`. -/
structure IsWaveEqAdmissible (a₀ a b : ℝ) : Prop where
  b_eq_one : b = 1
  weight_sum : a₀ + 4 * a = 1
  a₀_nonneg : 0 ≤ a₀
  a_nonneg : 0 ≤ a

theorem isWaveEqAdmissible_iff (a₀ a b : ℝ) :
    IsWaveEqAdmissible a₀ a b ↔ b = 1 ∧ a₀ + 4 * a = 1 ∧ 0 ≤ a₀ ∧ 0 ≤ a :=
  ⟨fun h ↦ ⟨h.b_eq_one, h.weight_sum, h.a₀_nonneg, h.a_nonneg⟩,
    fun ⟨hb, hw, ha0, ha⟩ ↦ ⟨hb, hw, ha0, ha⟩⟩

theorem IsWaveEqAdmissible.a_le_quarter {a₀ a b : ℝ} (h : IsWaveEqAdmissible a₀ a b) :
    a ≤ 1 / 4 := by linarith [h.weight_sum, h.a₀_nonneg]

theorem IsWaveEqAdmissible.a₀_eq_one_sub_four_mul {a₀ a b : ℝ} (h : IsWaveEqAdmissible a₀ a b) :
    a₀ = 1 - 4 * a := by linarith [h.weight_sum]

theorem isWaveEqAdmissible_of_a_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    IsWaveEqAdmissible (1 - 4 * a) a 1 where
  b_eq_one := rfl
  weight_sum := by ring
  a₀_nonneg := by linarith [ha.2]
  a_nonneg := ha.1

theorem exists_isWaveEqAdmissible : ∃ a₀ a b : ℝ, IsWaveEqAdmissible a₀ a b :=
  ⟨1 / 3, 1 / 6, 1, by norm_num [isWaveEqAdmissible_iff]⟩

theorem exists_not_isWaveEqAdmissible : ∃ a₀ a b : ℝ, ¬IsWaveEqAdmissible a₀ a b :=
  ⟨0, 0, 0, by norm_num [isWaveEqAdmissible_iff]⟩

end Equilibrium

/-! ### 3. BGK Collision, Chopard Over-Relaxation, and Involution -/

section Collision

/-- Single-relaxation-time BGK collision operator for the D2Q5 wave scheme:
`Ω_α(f) = f_α - (Δt / τ) (f_α - f^{eq}_α(f))`. -/
@[expose] noncomputable def waveBgkCollision (dt tau a₀ a b c : ℝ) (f : Fin 5 → ℝ)
    (α : Fin 5) : ℝ :=
  f α - (dt / tau) * (f α - waveEqDistOf a₀ a b c f α)

theorem waveBgkCollision_def (dt tau a₀ a b c : ℝ) (f : Fin 5 → ℝ) (α : Fin 5) :
    waveBgkCollision dt tau a₀ a b c f α =
      f α - (dt / tau) * (f α - waveEqDistOf a₀ a b c f α) := rfl

/-- At `τ = Δt / 2` (`Δt ≠ 0`), over-relaxation gives `Ω_α(f) = 2 f^{eq}_α(f) - f_α`. -/
theorem waveBgkCollision_chopard {dt : ℝ} (hdt : dt ≠ 0) (a₀ a b c : ℝ) (f : Fin 5 → ℝ)
    (α : Fin 5) :
    waveBgkCollision dt (dt / 2) a₀ a b c f α = 2 * waveEqDistOf a₀ a b c f α - f α := by
  rw [waveBgkCollision_def]; have hdiv : dt / (dt / 2) = 2 := by field_simp [hdt]
  rw [hdiv]; ring

/-- Mass conservation of the D2Q5 BGK collision operator for admissible parameters. -/
theorem macroDensity_waveBgkCollision (dt tau : ℝ) {a₀ a b : ℝ} (h : IsWaveEqAdmissible a₀ a b)
    (c : ℝ) (f : Fin 5 → ℝ) :
    macroDensity (waveBgkCollision dt tau a₀ a b c f) = macroDensity f := by
  have heq : macroDensity (waveEqDistOf a₀ a b c f) = macroDensity f := by
    rw [waveEqDistOf_def, macroDensity_waveEqDist, h.weight_sum, one_mul]
  calc
    macroDensity (waveBgkCollision dt tau a₀ a b c f)
      = ∑ α : Fin 5, (f α - (dt / tau) * (f α - waveEqDistOf a₀ a b c f α)) := rfl
    _ = macroDensity f - (dt / tau) * (macroDensity f -
      macroDensity (waveEqDistOf a₀ a b c f)) := by
      simp [macroDensity_def, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = macroDensity f := by rw [heq]; ring

/-- Momentum conservation of the D2Q5 BGK collision operator for admissible parameters (`c ≠ 0`). -/
theorem macroVelocity_waveBgkCollision (dt tau : ℝ) {a₀ a b : ℝ} (h : IsWaveEqAdmissible a₀ a b)
    {c : ℝ} (hc : c ≠ 0) (f : Fin 5 → ℝ) :
    macroVelocity (d2q5WaveStencil a₀ a c) (waveBgkCollision dt tau a₀ a b c f) =
      macroVelocity (d2q5WaveStencil a₀ a c) f := by
  have heq : macroVelocity (d2q5WaveStencil a₀ a c) (waveEqDistOf a₀ a b c f) =
      macroVelocity (d2q5WaveStencil a₀ a c) f := by
    rw [waveEqDistOf_def, macroVelocity_waveEqDist a₀ a b hc, h.b_eq_one, one_smul]
  ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq
  simp only [macroVelocity_apply, d2q5WaveStencil_vel, waveBgkCollision_def] at hi ⊢
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hterm :
      (∑ α : Fin 5,
        (d2q5Vel c α i * (f α - (dt / tau) * (f α - waveEqDistOf a₀ a b c f α)) -
          d2q5Vel c α i * f α)) =
        -(dt / tau) *
          ((∑ α : Fin 5, d2q5Vel c α i * f α) -
            ∑ α : Fin 5, d2q5Vel c α i * waveEqDistOf a₀ a b c f α) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hterm, hi, sub_self, mul_zero]

/-- Opposite-direction evaluation of `waveEqDistOf` for nonzero velocity directions `α ≠ 0`. -/
theorem waveEqDistOf_of_ne_zero {α : Fin 5} (hα : α ≠ 0) (a₀ a b : ℝ) {c : ℝ} (hc : c ≠ 0)
    (f : Fin 5 → ℝ) :
    waveEqDistOf a₀ a b c f α = a * macroDensity f + b * ((f α - f (d2q5Opp α)) / 2) := by
  have hc2 : 2 * c ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)
  rw [waveEqDistOf_def, waveEqDist_of_ne_zero hα, inner_d2q5Vel,
    macroVelocity_d2q5WaveStencil_zero, macroVelocity_d2q5WaveStencil_one]
  congr 2
  fin_cases α
  · exact absurd rfl hα
  · simp [d2q5Shift, d2q5Opp]; field_simp [hc2]
  · simp [d2q5Shift, d2q5Opp]; field_simp [hc2]
  · simp [d2q5Shift, d2q5Opp]; field_simp [hc2]; ring
  · simp [d2q5Shift, d2q5Opp]; field_simp [hc2]; ring

/-- Closed-form Chopard collision rule for nonzero directions `α ≠ 0`:
`Ω_α(f) = 2 a ρ(f) - f_{\bar{α}}`. -/
theorem waveBgkCollision_chopard_of_ne_zero {dt : ℝ} (hdt : dt ≠ 0) {α : Fin 5} (hα : α ≠ 0)
    {a₀ a b : ℝ} (h : IsWaveEqAdmissible a₀ a b) {c : ℝ} (hc : c ≠ 0) (f : Fin 5 → ℝ) :
    waveBgkCollision dt (dt / 2) a₀ a b c f α = 2 * a * macroDensity f - f (d2q5Opp α) := by
  rw [waveBgkCollision_chopard hdt, waveEqDistOf_of_ne_zero hα a₀ a b hc, h.b_eq_one]; ring

/-- At `τ = Δt / 2`, Chopard's D2Q5 collision operator is an exact involution: `Ω(Ω(f)) = f`. -/
theorem waveBgkCollision_chopard_involutive {dt : ℝ} (hdt : dt ≠ 0) {a₀ a b : ℝ}
    (h : IsWaveEqAdmissible a₀ a b) {c : ℝ} (hc : c ≠ 0) (f : Fin 5 → ℝ) :
    waveBgkCollision dt (dt / 2) a₀ a b c (waveBgkCollision dt (dt / 2) a₀ a b c f) = f := by
  have hmass := macroDensity_waveBgkCollision dt (dt / 2) h c f
  ext α
  by_cases hα : α = 0
  · subst hα; simp [waveBgkCollision_chopard hdt, waveEqDistOf_def, hmass]
  · rw [waveBgkCollision_chopard_of_ne_zero hdt hα h hc,
      waveBgkCollision_chopard_of_ne_zero hdt (d2q5Opp_ne_zero hα) h hc,
      d2q5Opp_d2q5Opp, hmass]; ring

end Collision

/-! ### 4. Lattice Boltzmann Wave Evolution and Chopard's Discrete Wave Equation -/

section DiscreteWaveEquation

/-- Full discrete-time Lattice Boltzmann evolution predicate on `ℤ × ℤ`. -/
@[expose] def IsD2Q5WaveSolution (dt tau a₀ a b c : ℝ) (F : ℕ → ℤ × ℤ → Fin 5 → ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℤ × ℤ) (α : Fin 5),
    F (n + 1) (x.1 + (d2q5Shift α).1, x.2 + (d2q5Shift α).2) α =
      waveBgkCollision dt tau a₀ a b c (F n x) α

theorem isD2Q5WaveSolution_iff (dt tau a₀ a b c : ℝ) (F : ℕ → ℤ × ℤ → Fin 5 → ℝ) :
    IsD2Q5WaveSolution dt tau a₀ a b c F ↔
      ∀ (n : ℕ) (x : ℤ × ℤ) (α : Fin 5),
        F (n + 1) (x.1 + (d2q5Shift α).1, x.2 + (d2q5Shift α).2) α =
          waveBgkCollision dt tau a₀ a b c (F n x) α := Iff.rfl

/-- Standard five-point discrete Laplacian on `ℤ × ℤ`. -/
@[expose] def discreteLaplacian2D (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  u (x.1 + 1, x.2) + u (x.1 - 1, x.2) + u (x.1, x.2 + 1) + u (x.1, x.2 - 1) - 4 * u x

theorem discreteLaplacian2D_def (u : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    discreteLaplacian2D u x =
      u (x.1 + 1, x.2) + u (x.1 - 1, x.2) + u (x.1, x.2 + 1) + u (x.1, x.2 - 1) - 4 * u x := rfl

private lemma d2q5_pull_step {dt tau a₀ a b c : ℝ} {F : ℕ → ℤ × ℤ → Fin 5 → ℝ}
    (hF : IsD2Q5WaveSolution dt tau a₀ a b c F) (n : ℕ) (x : ℤ × ℤ) (α : Fin 5) :
    F (n + 1) x α =
      waveBgkCollision dt tau a₀ a b c
        (F n (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2)) α := by
  simpa only [sub_add_cancel] using hF n (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) α

private lemma d2q5_backtrack_step {dt tau a₀ a b c : ℝ} {F : ℕ → ℤ × ℤ → Fin 5 → ℝ}
    (hF : IsD2Q5WaveSolution dt tau a₀ a b c F) (n : ℕ) (x : ℤ × ℤ) (α : Fin 5) :
    F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α) =
      waveBgkCollision dt tau a₀ a b c (F n x) (d2q5Opp α) := by
  have h := hF n x (d2q5Opp α)
  have hpt : (x.1 + (d2q5Shift (d2q5Opp α)).1, x.2 + (d2q5Shift (d2q5Opp α)).2) =
      (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) := by
    simp [d2q5Shift_opp, sub_eq_add_neg]
  rwa [hpt] at h

/-- **Chopard's Discrete Wave Equation (Lattice Units)**: For any D2Q5 solution `F` with
admissible parameters `(a₀, a, b)` at `τ = Δt / 2` (`Δt ≠ 0`, `c ≠ 0`), the macroscopic density
`u(n, x) = ∑ α, F(n, x, α)` satisfies
`u(n + 2, x) - 2 u(n + 1, x) + u(n, x) = 2 a Δ_disc u(n + 1)(x)`. -/
theorem chopard_discrete_wave_equation {dt a₀ a b c : ℝ} (hdt : dt ≠ 0) (hc : c ≠ 0)
    (h : IsWaveEqAdmissible a₀ a b) {F : ℕ → ℤ × ℤ → Fin 5 → ℝ}
    (hF : IsD2Q5WaveSolution dt (dt / 2) a₀ a b c F) (n : ℕ) (x : ℤ × ℤ) :
    macroDensity (F (n + 2) x) - 2 * macroDensity (F (n + 1) x) + macroDensity (F n x) =
      2 * a * discreteLaplacian2D (fun y ↦ macroDensity (F (n + 1) y)) x := by
  set u : ℕ → ℤ × ℤ → ℝ := fun m y ↦ macroDensity (F m y)
  have h0 : F (n + 2) x 0 = 2 * a₀ * u (n + 1) x - F (n + 1) x 0 := by
    rw [d2q5_pull_step hF (n + 1) x 0, waveBgkCollision_chopard hdt]
    simp [u, waveEqDistOf_def, d2q5Shift]; ring
  have hne : ∀ {α : Fin 5}, α ≠ 0 →
      F (n + 2) x α =
        2 * a * u (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) -
          F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α) := fun {α} hα ↦ by
    rw [d2q5_pull_step hF (n + 1) x α, waveBgkCollision_chopard_of_ne_zero hdt hα h hc]
  have hback_sum :
      (∑ α : Fin 5, F (n + 1) (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2) (d2q5Opp α)) =
        u n x := by
    simp_rw [d2q5_backtrack_step hF n x]
    change (∑ α : Fin 5, waveBgkCollision dt (dt / 2) a₀ a b c (F n x) (d2q5OppEquiv α)) = u n x
    rw [d2q5OppEquiv.sum_comp (fun β ↦ waveBgkCollision dt (dt / 2) a₀ a b c (F n x) β)]
    exact macroDensity_waveBgkCollision dt (dt / 2) h c (F n x)
  have hun : u n x =
      F (n + 1) x 0 +
        (F (n + 1) (x.1 - 1, x.2) 3 + F (n + 1) (x.1, x.2 - 1) 4 +
          F (n + 1) (x.1 + 1, x.2) 1 + F (n + 1) (x.1, x.2 + 1) 2) := by
    rw [← hback_sum]; simp [Fin.sum_univ_five, d2q5Shift, d2q5Opp, sub_eq_add_neg]; ring
  have hu2 : u (n + 2) x =
      F (n + 2) x 0 + (F (n + 2) x 1 + F (n + 2) x 2 + F (n + 2) x 3 + F (n + 2) x 4) := by
    simp [u, macroDensity_def, Fin.sum_univ_five]; ring
  change u (n + 2) x - 2 * u (n + 1) x + u n x =
    2 * a * discreteLaplacian2D (fun y ↦ u (n + 1) y) x
  rw [hu2, h0, hne (by decide : (1 : Fin 5) ≠ 0), hne (by decide : (2 : Fin 5) ≠ 0),
    hne (by decide : (3 : Fin 5) ≠ 0), hne (by decide : (4 : Fin 5) ≠ 0), hun]
  simp only [d2q5Shift, d2q5Opp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    sub_zero, sub_neg_eq_add]
  rw [h.a₀_eq_one_sub_four_mul, discreteLaplacian2D_def]; ring

/-- Physical wave propagation speed `c_w = (Δh / Δt) √(2a)`. -/
@[expose] noncomputable def waveSpeedFromParam (a dh dt : ℝ) : ℝ :=
  (dh / dt) * Real.sqrt (2 * a)

theorem waveSpeedFromParam_def (a dh dt : ℝ) :
    waveSpeedFromParam a dh dt = (dh / dt) * Real.sqrt (2 * a) := rfl

theorem waveSpeedFromParam_sq {a : ℝ} (ha : 0 ≤ a) (dh dt : ℝ) :
    waveSpeedFromParam a dh dt ^ 2 = 2 * a * (dh / dt) ^ 2 := by
  rw [waveSpeedFromParam_def, mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two ha)]; ring

theorem waveSpeedFromParam_nonneg {dh dt : ℝ} (hdh : 0 ≤ dh) (hdt : 0 ≤ dt) (a : ℝ) :
    0 ≤ waveSpeedFromParam a dh dt :=
  mul_nonneg (div_nonneg hdh hdt) (Real.sqrt_nonneg _)

/-- **Chopard's Discrete Wave Equation (Physical Units)**: With lattice speed `c = Δh / Δt`
(`Δt ≠ 0`, `Δh ≠ 0`), the macroscopic density satisfies
`(u(n + 2, x) - 2 u(n + 1, x) + u(n, x)) / Δt² = c_w² (Δ_disc u(n + 1)(x) / Δh²)`. -/
theorem chopard_discrete_wave_equation_scaled {dt dh a₀ a b : ℝ} (hdt : dt ≠ 0) (hdh : dh ≠ 0)
    (h : IsWaveEqAdmissible a₀ a b) {F : ℕ → ℤ × ℤ → Fin 5 → ℝ}
    (hF : IsD2Q5WaveSolution dt (dt / 2) a₀ a b (dh / dt) F) (n : ℕ) (x : ℤ × ℤ) :
    (macroDensity (F (n + 2) x) - 2 * macroDensity (F (n + 1) x) + macroDensity (F n x)) /
        dt ^ 2 =
      waveSpeedFromParam a dh dt ^ 2 *
        (discreteLaplacian2D (fun y ↦ macroDensity (F (n + 1) y)) x / dh ^ 2) := by
  have hlat := chopard_discrete_wave_equation hdt (div_ne_zero hdh hdt) h hF n x
  rw [hlat, waveSpeedFromParam_sq h.a_nonneg]; field_simp [hdt, hdh]

/-- Recursive discrete-time evolution operator on `ℤ × ℤ` advancing `F₀`. -/
@[expose] noncomputable def d2q5WaveEvolve (dt tau a₀ a b c : ℝ) (F₀ : ℤ × ℤ → Fin 5 → ℝ) :
    ℕ → ℤ × ℤ → Fin 5 → ℝ
  | 0, x, α => F₀ x α
  | n + 1, x, α =>
    waveBgkCollision dt tau a₀ a b c
      (d2q5WaveEvolve dt tau a₀ a b c F₀ n (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2)) α

@[simp]
theorem d2q5WaveEvolve_zero (dt tau a₀ a b c : ℝ) (F₀ : ℤ × ℤ → Fin 5 → ℝ)
    (x : ℤ × ℤ) (α : Fin 5) : d2q5WaveEvolve dt tau a₀ a b c F₀ 0 x α = F₀ x α := rfl

theorem d2q5WaveEvolve_succ (dt tau a₀ a b c : ℝ) (F₀ : ℤ × ℤ → Fin 5 → ℝ)
    (n : ℕ) (x : ℤ × ℤ) (α : Fin 5) :
    d2q5WaveEvolve dt tau a₀ a b c F₀ (n + 1) x α =
      waveBgkCollision dt tau a₀ a b c
        (d2q5WaveEvolve dt tau a₀ a b c F₀ n
          (x.1 - (d2q5Shift α).1, x.2 - (d2q5Shift α).2)) α := rfl

/-- The trajectory generated by `d2q5WaveEvolve` solves the D2Q5 scheme for any `F₀`. -/
theorem isD2Q5WaveSolution_d2q5WaveEvolve (dt tau a₀ a b c : ℝ) (F₀ : ℤ × ℤ → Fin 5 → ℝ) :
    IsD2Q5WaveSolution dt tau a₀ a b c (d2q5WaveEvolve dt tau a₀ a b c F₀) := by
  intro n x α; rw [d2q5WaveEvolve_succ]; simp only [add_sub_cancel_right]

/-- Constructive non-vacuity witness: for every nonzero `Δt` and `Δh`, there exist admissible
parameters `(a₀, a, 1)` and a trajectory `F` with nonzero, spatially non-constant initial
macroscopic density solving the D2Q5 scheme and the scaled discrete wave equation. -/
theorem exists_nontrivial_isD2Q5WaveSolution {dt dh : ℝ} (hdt : dt ≠ 0) (hdh : dh ≠ 0) :
    ∃ (a₀ a : ℝ) (F : ℕ → ℤ × ℤ → Fin 5 → ℝ),
      IsWaveEqAdmissible a₀ a 1 ∧
      IsD2Q5WaveSolution dt (dt / 2) a₀ a 1 (dh / dt) F ∧
      macroDensity (F 0 (0, 0)) ≠ 0 ∧
      macroDensity (F 0 (0, 0)) ≠ macroDensity (F 0 (1, 0)) ∧
      ∀ (n : ℕ) (x : ℤ × ℤ),
        (macroDensity (F (n + 2) x) - 2 * macroDensity (F (n + 1) x) + macroDensity (F n x)) /
            dt ^ 2 =
          waveSpeedFromParam a dh dt ^ 2 *
            (discreteLaplacian2D (fun y ↦ macroDensity (F (n + 1) y)) x / dh ^ 2) := by
  let F₀ : ℤ × ℤ → Fin 5 → ℝ := fun x α ↦ if x = (0, 0) ∧ α = 0 then 1 else 0
  let F := d2q5WaveEvolve dt (dt / 2) (1 / 3) (1 / 6) 1 (dh / dt) F₀
  have hadm : IsWaveEqAdmissible (1 / 3) (1 / 6) 1 := by norm_num [isWaveEqAdmissible_iff]
  have hsol : IsD2Q5WaveSolution dt (dt / 2) (1 / 3) (1 / 6) 1 (dh / dt) F :=
    isD2Q5WaveSolution_d2q5WaveEvolve dt (dt / 2) (1 / 3) (1 / 6) 1 (dh / dt) F₀
  have hu0 : macroDensity (F 0 (0, 0)) = 1 := by simp [F, F₀, macroDensity_def]
  have hu1 : macroDensity (F 0 (1, 0)) = 0 := by simp [F, F₀, macroDensity_def]
  exact ⟨1 / 3, 1 / 6, F, hadm, hsol, by rw [hu0]; exact one_ne_zero,
    by rw [hu0, hu1]; exact one_ne_zero,
    chopard_discrete_wave_equation_scaled hdt hdh hadm hsol⟩

end DiscreteWaveEquation

end PaperLib.NumericalAnalysis.LatticeBoltzmann
