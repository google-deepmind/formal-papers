module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RankOneLattice
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.UnanchoredSobolev
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration Lattices, Dual-Lattice Fourier Error, and Korobov Quality Expansions

General `d`-dimensional integration lattices `L ≤ ℝ^d` containing `ℤ^d`, unit-cube node sets
`L ∩ [0, 1)^d`, dual integer lattices `L^⊥ ≤ ℤ^d`, exact lattice character orthogonality,
rank-one integration lattices with coprime generating vectors, unit-cube Fourier coefficients and
dual-lattice quadrature error expansions, worst-case error and sharpness on the Korobov class
`E_α(c)`, and the general (`α > 1`) and Bernoulli polynomial (`α = 2m`) expansions of
`P_{α, n, d}(z)`.

## Main declarations

- `QMC.toUnitAddTorus`, `QMC.fractVec`, `QMC.mFourier_toUnitAddTorus`.
- `QMC.IsIntegrationLattice`, `QMC.latticeUnitPoints`, `QMC.dualIntLattice`,
  `QMC.mem_dualIntLattice_iff_mFourier`, `QMC.avg_mFourier_integrationLattice`.
- `QMC.rankOneNode`, `QMC.rankOneSubgroup`, `QMC.isIntegrationLattice_rankOneSubgroup`,
  `QMC.mem_dualIntLattice_rankOneSubgroup`, `QMC.injective_rankOneNode_of_coprime`,
  `QMC.image_rankOneNode_eq_latticeUnitPoints`, `QMC.card_latticeUnitPoints_rankOneSubgroup`.
- `QMC.cubeFourierCoeff`, `QMC.setIntegral_unitCube_mFourier`, `QMC.cubeFourierCoeff_eq_of_tsum`,
  `QMC.integrationLattice_fourier_error`, `QMC.rankOneLattice_fourier_error`,
  `QMC.rankOneLattice_fourier_error_real`.
- `QMC.barInt`, `QMC.prodBarInt`, `QMC.korobovQualityP`, `QMC.korobovClass_error_le`,
  `QMC.exists_korobovClass_attains_bound`, `QMC.korobovQualityP_eq_prod`,
  `QMC.korobovQualityP_even_eq_bernoulli`, `QMC.witness_integrationLattice_dimTwo`.

## Source correspondence

- I. H. Sloan and S. Joe (1994), *Lattice Methods for Multiple Integration*, Oxford University
  Press, Ch. 2 and Theorem 1.
- J. Dick, F. Y. Kuo, and I. H. Sloan (2013), *Acta Numerica* 22, §5.1 and Theorem 5.2.
- H. Niederreiter (1992), *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, Ch. 5.

## References

* Huicong Zhong, Xiaobing Feng, *An efficient implementation algorithm for quasi-Monte Carlo
  approximations of high-dimensional integrals*, arXiv:2404.08867 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open scoped BigOperators ComplexConjugate
open Finset MeasureTheory Set

namespace QMC

/-! ### 1. Torus projection and componentwise fractional part -/

section TorusAndFract
variable {d : ℕ}

/-- Coordinatewise quotient projection `ℝ^d → UnitAddTorus (Fin d)`. -/
noncomputable def toUnitAddTorus (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun j ↦ (x j : UnitAddCircle)

lemma toUnitAddTorus_def (x : Fin d → ℝ) :
    toUnitAddTorus x = fun j ↦ (x j : UnitAddCircle) := by rfl

@[simp, grind =] lemma toUnitAddTorus_apply (x : Fin d → ℝ) (j : Fin d) :
    toUnitAddTorus x j = (x j : UnitAddCircle) := by rfl

@[simp, grind =] lemma toUnitAddTorus_zero : toUnitAddTorus (0 : Fin d → ℝ) = 0 := by
  ext j; simp [toUnitAddTorus]

lemma toUnitAddTorus_add (x y : Fin d → ℝ) :
    toUnitAddTorus (x + y) = toUnitAddTorus x + toUnitAddTorus y := by
  ext j; exact QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) (x j) (y j)

private lemma toUnitAddTorus_sub (x y : Fin d → ℝ) :
    toUnitAddTorus (x - y) = toUnitAddTorus x - toUnitAddTorus y := by
  ext j; exact QuotientAddGroup.mk_sub (AddSubgroup.zmultiples (1 : ℝ)) (x j) (y j)

@[simp] lemma toUnitAddTorus_intCast (m : Fin d → ℤ) :
    toUnitAddTorus (fun j : Fin d ↦ (m j : ℝ)) = 0 := by
  ext j; exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨m j, by simp⟩

/-- Componentwise fractional part `x ↦ (x_j - ⌊x_j⌋)_{j < d}` mapping `ℝ^d` into `[0, 1)^d`. -/
@[expose] noncomputable def fractVec (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ Int.fract (x j)

lemma fractVec_def (x : Fin d → ℝ) : fractVec x = fun j ↦ Int.fract (x j) := by rfl

@[simp, grind =] lemma fractVec_apply (x : Fin d → ℝ) (j : Fin d) :
    fractVec x j = Int.fract (x j) := by rfl

@[simp, grind =] lemma fractVec_zero : fractVec (0 : Fin d → ℝ) = 0 := by ext j; simp [fractVec]

lemma fractVec_mem_halfOpenUnitCube (x : Fin d → ℝ) : fractVec x ∈ halfOpenUnitCube d :=
  fun j _ ↦ ⟨Int.fract_nonneg (x j), Int.fract_lt_one (x j)⟩

lemma fractVec_mem_unitCube (x : Fin d → ℝ) : fractVec x ∈ unitCube d :=
  fun j _ ↦ ⟨Int.fract_nonneg (x j), (Int.fract_lt_one (x j)).le⟩

private lemma halfOpenUnitCube_subset_unitCube : halfOpenUnitCube d ⊆ unitCube d :=
  fun _ hx j hj ↦ Ico_subset_Icc_self (hx j hj)

lemma fractVec_eq_self_of_mem_halfOpenUnitCube {x : Fin d → ℝ} (hx : x ∈ halfOpenUnitCube d) :
    fractVec x = x := by
  ext j; exact Int.fract_eq_self.2 ⟨(hx j (mem_univ j)).1, (hx j (mem_univ j)).2⟩

@[simp, grind =] lemma toUnitAddTorus_fractVec (x : Fin d → ℝ) :
    toUnitAddTorus (fractVec x) = toUnitAddTorus x := by
  have hsub : fractVec x = x - fun j : Fin d ↦ (⌊x j⌋ : ℝ) := by
    ext j; rw [fractVec_apply, Int.fract]; rfl
  rw [hsub, toUnitAddTorus_sub, toUnitAddTorus_intCast, sub_zero]

/-- Explicit complex exponential formula for `UnitAddTorus.mFourier h (toUnitAddTorus x)`. -/
theorem mFourier_toUnitAddTorus (h : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier h (toUnitAddTorus x) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hcoord : ∀ j : Fin d, AddCircle.fourier (h j) (toUnitAddTorus x j) =
      Complex.exp (2 * Real.pi * Complex.I * ((h j : ℂ) * (x j : ℂ))) := fun j ↦ by
    rw [toUnitAddTorus_apply, AddCircle.fourier_coe_apply]; congr 1; push_cast; ring
  simp_rw [hcoord, ← Complex.exp_sum, mul_sum]

private lemma mFourier_toUnitAddTorus_add (h : Fin d → ℤ) (x y : Fin d → ℝ) :
    UnitAddTorus.mFourier h (toUnitAddTorus (x + y)) =
      UnitAddTorus.mFourier h (toUnitAddTorus x) * UnitAddTorus.mFourier h (toUnitAddTorus y) := by
  rw [mFourier_toUnitAddTorus, mFourier_toUnitAddTorus, mFourier_toUnitAddTorus, ← Complex.exp_add]
  congr 1; simp only [Pi.add_apply, Complex.ofReal_add, mul_add, sum_add_distrib]

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_mFourier_toUnitAddTorus (h : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖UnitAddTorus.mFourier h (toUnitAddTorus x)‖ = 1 := by
  rw [mFourier_toUnitAddTorus, show (∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) =
    ((∑ j : Fin d, (h j : ℝ) * x j : ℝ) : ℂ) by push_cast; rfl]
  exact norm_exp_two_pi_I_mul_real _

private lemma continuous_toUnitAddTorus : Continuous (toUnitAddTorus (d := d)) :=
  continuous_pi fun j ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply j)

end TorusAndFract

/-! ### 2. Integration lattices, dual integer lattices, and character orthogonality -/

section IntegrationLattice
variable {d : ℕ}

/-- An additive subgroup `L ≤ ℝ^d` is an integration lattice if it contains `ℤ^d` and intersects
the half-open unit cube `[0, 1)^d` in finitely many nodes. -/
structure IsIntegrationLattice (L : AddSubgroup (Fin d → ℝ)) : Prop where
  /-- Containment of the standard integer lattice `ℤ^d` inside `L`. -/
  int_mem : ∀ h : Fin d → ℤ, (fun j : Fin d ↦ (h j : ℝ)) ∈ L
  /-- Finiteness of the node set `L ∩ [0, 1)^d`. -/
  finite_halfOpen : ((L : Set (Fin d → ℝ)) ∩ halfOpenUnitCube d).Finite

/-- The finite set of quadrature nodes `L ∩ [0, 1)^d` of `L ≤ ℝ^d` (defaulting to `∅`). -/
noncomputable def latticeUnitPoints (L : AddSubgroup (Fin d → ℝ)) : Finset (Fin d → ℝ) := by
  classical
  exact if hf : ((L : Set (Fin d → ℝ)) ∩ halfOpenUnitCube d).Finite then hf.toFinset else ∅

lemma latticeUnitPoints_def (L : AddSubgroup (Fin d → ℝ)) :
    latticeUnitPoints L = by
      classical
      exact if hf : ((L : Set (Fin d → ℝ)) ∩ halfOpenUnitCube d).Finite then hf.toFinset else ∅ :=
  by rfl

@[simp, grind =] lemma mem_latticeUnitPoints {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) {x : Fin d → ℝ} :
    x ∈ latticeUnitPoints L ↔ x ∈ L ∧ x ∈ halfOpenUnitCube d := by
  classical simp [latticeUnitPoints, hL.finite_halfOpen]

lemma zero_mem_latticeUnitPoints {L : AddSubgroup (Fin d → ℝ)} (hL : IsIntegrationLattice L) :
    (0 : Fin d → ℝ) ∈ latticeUnitPoints L :=
  (mem_latticeUnitPoints hL).2 ⟨L.zero_mem, fun _ _ ↦ by simp⟩

lemma card_latticeUnitPoints_pos {L : AddSubgroup (Fin d → ℝ)} (hL : IsIntegrationLattice L) :
    0 < (latticeUnitPoints L).card := card_pos.2 ⟨0, zero_mem_latticeUnitPoints hL⟩

lemma fractVec_mem_latticeUnitPoints {L : AddSubgroup (Fin d → ℝ)} (hL : IsIntegrationLattice L)
    {x : Fin d → ℝ} (hx : x ∈ L) : fractVec x ∈ latticeUnitPoints L := by
  have hsub : fractVec x = x - fun j : Fin d ↦ (⌊x j⌋ : ℝ) := by
    ext j; rw [fractVec_apply, Int.fract]; rfl
  exact (mem_latticeUnitPoints hL).2 ⟨hsub ▸ L.sub_mem hx (hL.int_mem _),
    fractVec_mem_halfOpenUnitCube x⟩

private lemma fractVec_fractVec_add_sub (x x₀ : Fin d → ℝ) :
    fractVec (fractVec (x + x₀) - x₀) = fractVec x := by
  ext j; simp only [fractVec_apply, Pi.sub_apply, Pi.add_apply]
  rw [show Int.fract (x j + x₀ j) - x₀ j = x j + ((-⌊x j + x₀ j⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring]
  exact Int.fract_add_intCast (x j) (-⌊x j + x₀ j⌋)

/-- Torus translation `x ↦ fractVec (x + x₀)` permutes `latticeUnitPoints L` for any `x₀ ∈ L`. -/
theorem bijOn_latticeUnitPoints_fractVec_add {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ L) :
    Set.BijOn (fun x ↦ fractVec (x + x₀)) (latticeUnitPoints L) (latticeUnitPoints L) := by
  refine ⟨fun x hx ↦ fractVec_mem_latticeUnitPoints hL
      (L.add_mem ((mem_latticeUnitPoints hL).1 hx).1 hx₀),
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun y hy ↦ ⟨fractVec (y - x₀),
      fractVec_mem_latticeUnitPoints hL (L.sub_mem ((mem_latticeUnitPoints hL).1 hy).1 hx₀), ?_⟩⟩
  · dsimp only at heq
    rw [← fractVec_eq_self_of_mem_halfOpenUnitCube ((mem_latticeUnitPoints hL).1 hx₁).2,
      ← fractVec_fractVec_add_sub x₁ x₀, heq, fractVec_fractVec_add_sub,
      fractVec_eq_self_of_mem_halfOpenUnitCube ((mem_latticeUnitPoints hL).1 hx₂).2]
  · simpa [sub_eq_add_neg,
      fractVec_eq_self_of_mem_halfOpenUnitCube ((mem_latticeUnitPoints hL).1 hy).2] using
      fractVec_fractVec_add_sub y (-x₀)

/-- Invariance of sums over `latticeUnitPoints L` under translation modulo `1` by `x₀ ∈ L`. -/
theorem sum_latticeUnitPoints_fractVec_add {M : Type*} [AddCommMonoid M]
    {L : AddSubgroup (Fin d → ℝ)} (hL : IsIntegrationLattice L) {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ L)
    (g : (Fin d → ℝ) → M) :
    ∑ x ∈ latticeUnitPoints L, g (fractVec (x + x₀)) = ∑ x ∈ latticeUnitPoints L, g x :=
  Finset.sum_bij (fun x _ ↦ fractVec (x + x₀))
    (fun _ hx ↦ (bijOn_latticeUnitPoints_fractVec_add hL hx₀).mapsTo hx)
    (fun _ hx₁ _ hx₂ h ↦ (bijOn_latticeUnitPoints_fractVec_add hL hx₀).injOn hx₁ hx₂ h)
    (fun _ hy ↦ by
      rcases (bijOn_latticeUnitPoints_fractVec_add hL hx₀).surjOn hy with ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩) (fun _ _ ↦ rfl)

/-- The dual integer lattice `L^⊥ = {h ∈ ℤ^d | ∀ x ∈ L, ⟨h, x⟩ ∈ ℤ}` of `L ≤ ℝ^d`. -/
def dualIntLattice (L : AddSubgroup (Fin d → ℝ)) : AddSubgroup (Fin d → ℤ) where
  carrier := {h : Fin d → ℤ | ∀ x ∈ L, ∃ m : ℤ, ∑ j : Fin d, (h j : ℝ) * x j = (m : ℝ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {h₁ h₂} hh₁ hh₂ x hx := by
    rcases hh₁ x hx with ⟨m₁, hm₁⟩; rcases hh₂ x hx with ⟨m₂, hm₂⟩
    exact ⟨m₁ + m₂, by simp [add_mul, sum_add_distrib, hm₁, hm₂]⟩
  neg_mem' {_} hh x hx := by rcases hh x hx with ⟨m, hm⟩; exact ⟨-m, by simp [sum_neg_distrib, hm]⟩

lemma dualIntLattice_def (L : AddSubgroup (Fin d → ℝ)) :
    (dualIntLattice L : Set (Fin d → ℤ)) =
      {h : Fin d → ℤ | ∀ x ∈ L, ∃ m : ℤ, ∑ j : Fin d, (h j : ℝ) * x j = (m : ℝ)} := by rfl

@[simp, grind =] lemma mem_dualIntLattice {L : AddSubgroup (Fin d → ℝ)} {h : Fin d → ℤ} :
    h ∈ dualIntLattice L ↔ ∀ x ∈ L, ∃ m : ℤ, ∑ j : Fin d, (h j : ℝ) * x j = (m : ℝ) := by rfl

private lemma mFourier_toUnitAddTorus_eq_one_iff (h : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier h (toUnitAddTorus x) = 1 ↔
      ∃ m : ℤ, ∑ j : Fin d, (h j : ℝ) * x j = (m : ℝ) := by
  rw [mFourier_toUnitAddTorus, Complex.exp_eq_one_iff]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m, Complex.ofReal_inj.1 ?_⟩, fun ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  · simpa using mul_left_cancel₀ h2pi (hm.trans (mul_comm _ _))
  · rw [show (∑ j : Fin d, (h j : ℂ) * (x j : ℂ)) = (m : ℂ) by exact_mod_cast hm, mul_comm]

/-- Dual-lattice membership is equivalent to triviality of `mFourier h` on `latticeUnitPoints L`. -/
theorem mem_dualIntLattice_iff_mFourier {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) (h : Fin d → ℤ) :
    h ∈ dualIntLattice L ↔
      ∀ x ∈ latticeUnitPoints L, UnitAddTorus.mFourier h (toUnitAddTorus x) = 1 := by
  rw [mem_dualIntLattice]
  refine ⟨fun hh x hx ↦ (mFourier_toUnitAddTorus_eq_one_iff h x).2
    (hh x ((mem_latticeUnitPoints hL).1 hx).1), fun hh x hx ↦ ?_⟩
  have hfx := hh (fractVec x) (fractVec_mem_latticeUnitPoints hL hx)
  rw [toUnitAddTorus_fractVec] at hfx; exact (mFourier_toUnitAddTorus_eq_one_iff h x).1 hfx

/-- Exact character orthogonality on a general integration lattice `L ≤ ℝ^d`. -/
theorem avg_mFourier_integrationLattice {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) (h : Fin d → ℤ) [Decidable (h ∈ dualIntLattice L)] :
    (((latticeUnitPoints L).card : ℂ))⁻¹ *
        ∑ x ∈ latticeUnitPoints L, UnitAddTorus.mFourier h (toUnitAddTorus x) =
      if h ∈ dualIntLattice L then 1 else 0 := by
  split_ifs with hh
  · rw [sum_congr rfl ((mem_dualIntLattice_iff_mFourier hL h).1 hh), sum_const, nsmul_one,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_latticeUnitPoints_pos hL).ne')]
  · have hnot := mt (mem_dualIntLattice_iff_mFourier hL h).2 hh; push Not at hnot
    rcases hnot with ⟨x₀, hx₀, hne1⟩
    set S : ℂ := ∑ x ∈ latticeUnitPoints L, UnitAddTorus.mFourier h (toUnitAddTorus x)
    have hshift : S = S * UnitAddTorus.mFourier h (toUnitAddTorus x₀) := by
      calc
        S = ∑ x ∈ latticeUnitPoints L,
              UnitAddTorus.mFourier h (toUnitAddTorus (fractVec (x + x₀))) :=
            (sum_latticeUnitPoints_fractVec_add hL ((mem_latticeUnitPoints hL).1 hx₀).1 _).symm
        _ = ∑ x ∈ latticeUnitPoints L, UnitAddTorus.mFourier h (toUnitAddTorus x) *
              UnitAddTorus.mFourier h (toUnitAddTorus x₀) := sum_congr rfl fun _ _ ↦ by
            rw [toUnitAddTorus_fractVec, mFourier_toUnitAddTorus_add]
        _ = S * UnitAddTorus.mFourier h (toUnitAddTorus x₀) := (sum_mul _ _ _).symm
    have hS0 : S = 0 := (mul_eq_zero.1 (by linear_combination hshift :
      S * (1 - UnitAddTorus.mFourier h (toUnitAddTorus x₀)) = 0)).resolve_right
        (sub_ne_zero.2 hne1.symm)
    simp [S, hS0]

end IntegrationLattice

/-! ### 3. Rank-one integration lattices as `IsIntegrationLattice` -/

section RankOneIntegrationLattice
variable {d : ℕ}

/-- The `i`-th quadrature node `({i z_1 / n}, ..., {i z_d / n}) ∈ [0, 1)^d`. -/
noncomputable def rankOneNode (n : ℕ) (z : Fin d → ℤ) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ Int.fract ((i : ℝ) * (z j : ℝ) / (n : ℝ))

lemma rankOneNode_def (n : ℕ) (z : Fin d → ℤ) (i : ℕ) :
    rankOneNode n z i = fun j ↦ Int.fract ((i : ℝ) * (z j : ℝ) / (n : ℝ)) := by rfl

@[simp, grind =] lemma rankOneNode_apply (n : ℕ) (z : Fin d → ℤ) (i : ℕ) (j : Fin d) :
    rankOneNode n z i j = Int.fract ((i : ℝ) * (z j : ℝ) / (n : ℝ)) := by rfl

@[simp, grind =] lemma rankOneNode_zero (n : ℕ) (z : Fin d → ℤ) : rankOneNode n z 0 = 0 := by
  ext j; simp [rankOneNode]

lemma rankOneNode_mem_halfOpenUnitCube (n : ℕ) (z : Fin d → ℤ) (i : ℕ) :
    rankOneNode n z i ∈ halfOpenUnitCube d := fractVec_mem_halfOpenUnitCube _

/-- Projection of `rankOneNode n z i` to `UnitAddTorus (Fin d)` recovers
`rankOneLatticePoint n z i`. -/
theorem toUnitAddTorus_rankOneNode (n : ℕ) (z : Fin d → ℤ) (i : ℕ) :
    toUnitAddTorus (rankOneNode n z i) = rankOneLatticePoint n z i := by
  change toUnitAddTorus (fractVec (fun j ↦ (i : ℝ) * (z j : ℝ) / (n : ℝ))) = _
  rw [toUnitAddTorus_fractVec]; ext j; simp only [toUnitAddTorus_apply, rankOneLatticePoint_apply]
  congr 1; ring

/-- The additive subgroup `(1 / n) ℤ · z + ℤ^d ≤ ℝ^d` generated by `z` with modulus `n`. -/
noncomputable def rankOneSubgroup (n : ℕ) (z : Fin d → ℤ) : AddSubgroup (Fin d → ℝ) where
  carrier := {x : Fin d → ℝ | ∃ (k : ℤ) (m : Fin d → ℤ),
    ∀ j : Fin d, x j = (k : ℝ) * (z j : ℝ) / (n : ℝ) + (m j : ℝ)}
  zero_mem' := ⟨0, 0, fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨k₁, m₁, h₁⟩ ⟨k₂, m₂, h₂⟩
    exact ⟨k₁ + k₂, m₁ + m₂, fun j ↦ by simp only [Pi.add_apply, h₁ j, h₂ j, Int.cast_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨k, m, h⟩; exact ⟨-k, -m, fun j ↦ by simp only [Pi.neg_apply, h j, Int.cast_neg]; ring⟩

lemma rankOneSubgroup_def (n : ℕ) (z : Fin d → ℤ) :
    (rankOneSubgroup n z : Set (Fin d → ℝ)) = {x : Fin d → ℝ | ∃ (k : ℤ) (m : Fin d → ℤ),
      ∀ j : Fin d, x j = (k : ℝ) * (z j : ℝ) / (n : ℝ) + (m j : ℝ)} := by rfl

@[simp, grind =] lemma mem_rankOneSubgroup {n : ℕ} {z : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ rankOneSubgroup n z ↔ ∃ (k : ℤ) (m : Fin d → ℤ),
      ∀ j : Fin d, x j = (k : ℝ) * (z j : ℝ) / (n : ℝ) + (m j : ℝ) := by rfl

private lemma rankOneSubgroup_halfOpen_eq_node {n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    {x : Fin d → ℝ} (hxL : x ∈ rankOneSubgroup n z) (hxC : x ∈ halfOpenUnitCube d) :
    ∃ i ∈ Finset.range n, x = rankOneNode n z i := by
  rcases hxL with ⟨k, m, hkm⟩
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let r : ℕ := (k % (n : ℤ)).toNat
  have hr_cast : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hnZ.ne')
  refine ⟨r, mem_range.2 (by have := Int.emod_lt_of_pos k hnZ; omega), ?_⟩
  rw [← fractVec_eq_self_of_mem_halfOpenUnitCube hxC]; ext j
  rw [fractVec_apply, rankOneNode_apply, hkm j]
  have hk_div : (k : ℝ) = (n : ℝ) * ((k / (n : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
    exact_mod_cast (show k = (n : ℤ) * (k / (n : ℤ)) + (r : ℤ) by
      rw [hr_cast]; exact (Int.mul_ediv_add_emod k (n : ℤ)).symm)
  rw [show (k : ℝ) * (z j : ℝ) / (n : ℝ) + (m j : ℝ) =
      (r : ℝ) * (z j : ℝ) / (n : ℝ) + (((k / (n : ℤ)) * z j + m j : ℤ) : ℝ) by
    rw [hk_div]; push_cast; field_simp [hnR]; ring, Int.fract_add_intCast]

/-- For every `n > 0` and `z : Fin d → ℤ`, `rankOneSubgroup n z` is an integration lattice. -/
theorem isIntegrationLattice_rankOneSubgroup {n : ℕ} (hn : 0 < n) (z : Fin d → ℤ) :
    IsIntegrationLattice (rankOneSubgroup n z) where
  int_mem h := ⟨0, h, fun _ ↦ by simp⟩
  finite_halfOpen := (((Finset.range n).image (rankOneNode n z)).finite_toSet).subset fun _ hx ↦ by
    rcases rankOneSubgroup_halfOpen_eq_node hn z hx.1 hx.2 with ⟨i, hi, rfl⟩
    exact mem_coe.2 (Finset.mem_image.2 ⟨i, hi, rfl⟩)

/-- A frequency `h ∈ ℤ^d` lies in `dualIntLattice (rankOneSubgroup n z)` (`n > 0`) iff
`n ∣ ⟨h, z⟩`. -/
theorem mem_dualIntLattice_rankOneSubgroup {n : ℕ} (hn : 0 < n) (z h : Fin d → ℤ) :
    h ∈ dualIntLattice (rankOneSubgroup n z) ↔ (n : ℤ) ∣ intDot h z := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [mem_dualIntLattice]; refine ⟨fun hh ↦ ?_, fun ⟨q, hq⟩ x ⟨k, m, hkm⟩ ↦ ?_⟩
  · rcases hh (fun j ↦ (1 : ℝ) * (z j : ℝ) / (n : ℝ) + ((0 : ℤ) : ℝ)) ⟨1, 0, fun _ ↦ by simp⟩ with
      ⟨q, hq⟩
    have h1 : (∑ j : Fin d, (h j : ℝ) * (z j : ℝ)) / (n : ℝ) = (q : ℝ) := by
      simpa [sum_div, mul_div_assoc] using hq
    refine ⟨q, (Int.cast_inj (α := ℝ)).1 ?_⟩
    rw [intDot_def]; push_cast; rw [← h1]; field_simp [hnR]
  · refine ⟨k * q + intDot h m, ?_⟩
    have hdot_z : ∑ j : Fin d, (h j : ℝ) * (z j : ℝ) = (n : ℝ) * (q : ℝ) := by
      simpa [intDot_def] using
        (show (intDot h z : ℝ) = (((n : ℤ) * q : ℤ) : ℝ) by exact_mod_cast hq)
    have hlin : ∀ j : Fin d, (h j : ℝ) * ((k : ℝ) * (z j : ℝ) / (n : ℝ) + (m j : ℝ)) =
        (k : ℝ) * ((h j : ℝ) * (z j : ℝ)) / (n : ℝ) + (h j : ℝ) * (m j : ℝ) := fun _ ↦ by ring
    simp_rw [hkm, hlin, sum_add_distrib, ← sum_div, ← mul_sum, hdot_z]
    rw [intDot_def]; push_cast; field_simp [hnR]

private lemma dvd_mul_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n a : ℕ}
    (h : ∀ j ∈ s, n ∣ a * f j) : n ∣ a * s.gcd f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s _ ih =>
    rw [Finset.gcd_insert]; change n ∣ a * Nat.gcd (f j) (s.gcd f); rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (h j (mem_insert_self j s)) (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- When `gcd(|z_1|, ..., |z_d|, n) = 1` and `n > 0`, `i ↦ rankOneNode n z i.1` is injective on
`Fin n`. -/
theorem injective_rankOneNode_of_coprime {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hcop : Nat.Coprime (Finset.univ.gcd fun j : Fin d ↦ (z j).natAbs) n) :
    Function.Injective (fun i : Fin n ↦ rankOneNode n z i.val) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  intro i₁ i₂ heq
  let δ : ℤ := (i₁.val : ℤ) - (i₂.val : ℤ)
  have hdvd_coord : ∀ j : Fin d, n ∣ δ.natAbs * (z j).natAbs := fun j ↦ by
    have hj := congr_fun heq j; simp only [rankOneNode_apply] at hj
    let u₁ : ℝ := (i₁.val : ℝ) * (z j : ℝ) / (n : ℝ)
    let u₂ : ℝ := (i₂.val : ℝ) * (z j : ℝ) / (n : ℝ)
    let q : ℤ := ⌊u₁⌋ - ⌊u₂⌋
    have hdiff : (δ : ℝ) * (z j : ℝ) / (n : ℝ) = (q : ℝ) := by
      have hsub : u₁ - u₂ = (q : ℝ) := by
        rw [show u₁ = Int.fract u₁ + ⌊u₁⌋ by rw [Int.fract]; ring,
          show u₂ = Int.fract u₂ + ⌊u₂⌋ by rw [Int.fract]; ring,
          show Int.fract u₁ = Int.fract u₂ from hj]; push_cast [q]; ring
      simpa [δ, u₁, u₂, sub_mul, sub_div] using hsub
    have hR : ((δ * z j : ℤ) : ℝ) = (((n : ℤ) * q : ℤ) : ℝ) := by
      push_cast; rw [← hdiff]; field_simp [hnR]
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 ⟨q, Int.cast_inj.1 hR⟩
  have hdvd_δ : n ∣ δ.natAbs := hcop.symm.dvd_of_dvd_mul_right
    (dvd_mul_finset_gcd Finset.univ _ fun j _ ↦ hdvd_coord j)
  have hzero : δ.natAbs = 0 :=
    Nat.eq_zero_of_dvd_of_lt hdvd_δ (by have := i₁.isLt; have := i₂.isLt; omega)
  exact Fin.ext (by omega)

/-- For `n > 0`, the image of `Fin n` under `rankOneNode n z` equals
`latticeUnitPoints (rankOneSubgroup n z)`. -/
theorem image_rankOneNode_eq_latticeUnitPoints {n : ℕ} (hn : 0 < n) (z : Fin d → ℤ) :
    (Finset.univ : Finset (Fin n)).image (fun i : Fin n ↦ rankOneNode n z i.val) =
      latticeUnitPoints (rankOneSubgroup n z) := by
  ext x; rw [Finset.mem_image, mem_latticeUnitPoints (isIntegrationLattice_rankOneSubgroup hn z)]
  refine ⟨fun ⟨i, _, h⟩ ↦ h ▸ ⟨⟨(i.val : ℤ), fun j ↦ -⌊(i.val : ℝ) * (z j : ℝ) /
      (n : ℝ)⌋, fun j ↦ by
      simp only [rankOneNode_apply, Int.fract, Int.cast_natCast, Int.cast_neg]; ring⟩,
    rankOneNode_mem_halfOpenUnitCube n z i.val⟩, fun ⟨hxL, hxC⟩ ↦ ?_⟩
  rcases rankOneSubgroup_halfOpen_eq_node hn z hxL hxC with ⟨i, hi, rfl⟩
  exact ⟨⟨i, mem_range.1 hi⟩, mem_univ _, rfl⟩

/-- When `gcd(|z_1|, ..., |z_d|, n) = 1` and `n > 0`, `rankOneSubgroup n z` has `n` nodes in
`[0, 1)^d`. -/
theorem card_latticeUnitPoints_rankOneSubgroup {n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hcop : Nat.Coprime (Finset.univ.gcd fun j : Fin d ↦ (z j).natAbs) n) :
    (latticeUnitPoints (rankOneSubgroup n z)).card = n := by
  rw [← image_rankOneNode_eq_latticeUnitPoints hn z,
    card_image_of_injective _ (injective_rankOneNode_of_coprime hn hcop), card_fin]

end RankOneIntegrationLattice

/-! ### 4. Unit-cube Fourier coefficients and dual-lattice quadrature error -/

section FourierError
variable {d : ℕ}

/-- The `h`-th Fourier coefficient `∫_{x ∈ [0, 1]^d} f(x) e^{-2πi ⟨h, x⟩} dx` on `[0, 1]^d`. -/
noncomputable def cubeFourierCoeff (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) : ℂ :=
  ∫ x in unitCube d, f x * UnitAddTorus.mFourier (-h) (toUnitAddTorus x)

lemma cubeFourierCoeff_def (f : (Fin d → ℝ) → ℂ) (h : Fin d → ℤ) :
    cubeFourierCoeff f h =
      ∫ x in unitCube d, f x * UnitAddTorus.mFourier (-h) (toUnitAddTorus x) := by rfl

@[simp, grind =] lemma cubeFourierCoeff_zero (f : (Fin d → ℝ) → ℂ) :
    cubeFourierCoeff f 0 = ∫ x in unitCube d, f x := by
  rw [cubeFourierCoeff_def]; simp_rw [neg_zero, mFourier_toUnitAddTorus]; simp

private lemma intervalIntegral_exp_two_pi_I_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ c⁻¹ * Complex.exp (c * (u : ℂ)))
        (Complex.exp (c * (t : ℂ))) t := fun t _ ↦
      (((hasDerivAt_id' t).ofReal_comp.const_mul c).congr_deriv (mul_one c)).cexp.const_mul c⁻¹
        |>.congr_deriv (by field_simp [hc])
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp (c * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1),
      show Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 by
        rw [Complex.ofReal_one, mul_one, show c = (k : ℂ) * (2 * Real.pi * Complex.I) by
          dsimp [c]; ring]; exact Complex.exp_int_mul_two_pi_mul_I k]
    simp

/-- Unit-cube integral of `UnitAddTorus.mFourier h (toUnitAddTorus x)`. -/
theorem setIntegral_unitCube_mFourier :
    ∀ {d : ℕ} (h : Fin d → ℤ),
      ∫ x in unitCube d, UnitAddTorus.mFourier h (toUnitAddTorus x) = if h = 0 then 1 else 0
  | 0, h => by rw [setIntegral_unitCube_zero, Subsingleton.elim h 0, mFourier_toUnitAddTorus]; simp
  | s + 1, h => by
    have hcont : Continuous (fun x ↦ UnitAddTorus.mFourier h (toUnitAddTorus x)) :=
      (UnitAddTorus.mFourier h).continuous.comp continuous_toUnitAddTorus
    rw [setIntegral_unitCube_succ (integrableOn_unitCube_of_continuousOn hcont.continuousOn)]
    have hcons : ∀ (t : ℝ) (y : Fin s → ℝ),
        UnitAddTorus.mFourier h (toUnitAddTorus (Fin.cons t y)) =
          Complex.exp (2 * Real.pi * Complex.I * (h 0 : ℂ) * (t : ℂ)) *
            UnitAddTorus.mFourier (Fin.tail h) (toUnitAddTorus y) := fun t y ↦ by
      rw [mFourier_toUnitAddTorus, mFourier_toUnitAddTorus, Fin.sum_univ_succ, mul_add,
        Complex.exp_add]; simp [Fin.tail, mul_assoc]
    simp_rw [hcons, integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral_exp_two_pi_I_int, setIntegral_unitCube_mFourier (Fin.tail h)]
    by_cases hh : h = 0
    · subst hh; have htail0 : Fin.tail (0 : Fin (s + 1) → ℤ) = 0 := rfl; simp [htail0]
    · by_cases h0 : h 0 = 0
      · have htail : Fin.tail h ≠ 0 := fun ht ↦ hh <| by
          rw [← Fin.cons_self_tail h, h0, ht]; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        simp [hh, h0, htail]
      · simp [hh, h0]

/-- Term-by-term Fourier coefficient recovery on `[0, 1]^d` for an absolutely summable series. -/
theorem cubeFourierCoeff_eq_of_tsum {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      f x = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x))
    (k : Fin d → ℤ) : cubeFourierCoeff f k = c k := by
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ :=
    fun h x ↦ c h * UnitAddTorus.mFourier (h - k) (toUnitAddTorus x)
  have hF_int : ∀ h, Integrable (F h) (volume.restrict (unitCube d)) := fun h ↦
    integrableOn_unitCube_of_continuousOn
      (continuous_const.mul ((UnitAddTorus.mFourier (h - k)).continuous.comp
        continuous_toUnitAddTorus)).continuousOn
  have hF_norm : ∀ h, ∫ x in unitCube d, ‖F h x‖ = ‖c h‖ := fun h ↦ by
    have hpt : ∀ x, ‖F h x‖ = ‖c h‖ := fun x ↦ by simp [F, norm_mFourier_toUnitAddTorus]
    simp_rw [hpt, setIntegral_const, Measure.real, volume_unitCube, ENNReal.toReal_one, one_smul]
  have hcongr : ∫ x in unitCube d, f x * UnitAddTorus.mFourier (-k) (toUnitAddTorus x) =
      ∫ x in unitCube d, ∑' h : Fin d → ℤ, F h x :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun x hx ↦ by
      rw [hf x hx, ← tsum_mul_right]; refine tsum_congr fun h ↦ ?_
      simp only [F, mul_assoc]; congr 1
      rw [mFourier_toUnitAddTorus, mFourier_toUnitAddTorus, mFourier_toUnitAddTorus,
        ← Complex.exp_add]
      congr 1; rw [← mul_add, ← sum_add_distrib]
      congr 1; exact sum_congr rfl fun _ _ ↦ by
        simp only [Pi.neg_apply, Pi.sub_apply]; push_cast; ring
  rw [cubeFourierCoeff_def, hcongr,
    ← (hasSum_integral_of_summable_integral_norm hF_int (by simpa only [hF_norm] using hc)).tsum_eq]
  have hterm : ∀ h : Fin d → ℤ, ∫ x in unitCube d, F h x = if h = k then c k else 0 := fun h ↦ by
    simp only [F, integral_const_mul, setIntegral_unitCube_mFourier, sub_eq_zero]
    split_ifs with hhk <;> simp [hhk]
  simp_rw [hterm, tsum_ite_eq]

/-- For an absolutely summable Fourier series on `[0, 1]^d`, the unit-cube integral equals `c 0`. -/
theorem setIntegral_unitCube_eq_zero_mode {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      f x = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) :
    ∫ x in unitCube d, f x = c 0 := by simpa using cubeFourierCoeff_eq_of_tsum hc hf 0

private lemma tsum_ite_sub_zero (P : (Fin d → ℤ) → Prop) [DecidablePred P] (hP0 : P 0)
    {c : (Fin d → ℤ) → ℂ} (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖) :
    (∑' h : Fin d → ℤ, if P h then c h else 0) - c 0 =
      ∑' h : Fin d → ℤ, if P h ∧ h ≠ 0 then c h else 0 := by
  have hp : Summable fun h : Fin d → ℤ ↦ if P h then c h else 0 :=
    Summable.of_norm <| hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by
      split_ifs <;> simp [norm_nonneg]
  rw [hp.tsum_eq_add_tsum_ite 0]; simp only [hP0, ↓reduceIte, add_sub_cancel_left]
  exact tsum_congr fun h ↦ by by_cases hh0 : h = 0 <;> by_cases hph : P h <;> simp [hh0, hph]

/-- Exact dual-lattice quadrature error formula (`ite` form) for an integration lattice `L`. -/
theorem integrationLattice_fourier_error_ite {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) [DecidablePred (· ∈ dualIntLattice L)]
    {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ} (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      f x = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) :
    (((latticeUnitPoints L).card : ℂ)⁻¹ * ∑ x ∈ latticeUnitPoints L, f x) -
        ∫ x in unitCube d, f x =
      ∑' h : Fin d → ℤ, if h ∈ dualIntLattice L ∧ h ≠ 0 then c h else 0 := by
  have hsum_x : ∀ x : Fin d → ℝ,
      Summable fun h : Fin d → ℤ ↦ c h * UnitAddTorus.mFourier h (toUnitAddTorus x) := fun _ ↦
    Summable.of_norm (by simpa [norm_mFourier_toUnitAddTorus] using hc)
  rw [sum_congr rfl (fun x hx ↦ hf x
      (halfOpenUnitCube_subset_unitCube ((mem_latticeUnitPoints hL).1 hx).2)),
    ← Summable.tsum_finsetSum (fun x _ ↦ hsum_x x), ← tsum_mul_left,
    show (fun h : Fin d → ℤ ↦ ((latticeUnitPoints L).card : ℂ)⁻¹ *
        ∑ x ∈ latticeUnitPoints L, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) =
      fun h ↦ if h ∈ dualIntLattice L then c h else 0 from funext fun h ↦ by
        rw [← mul_sum, mul_left_comm, avg_mFourier_integrationLattice hL h]; split_ifs <;> simp,
    setIntegral_unitCube_eq_zero_mode hc hf]
  exact tsum_ite_sub_zero (· ∈ dualIntLattice L) (dualIntLattice L).zero_mem hc

/-- Exact dual-lattice quadrature error formula (subtype `tsum` form) for `L`. -/
theorem integrationLattice_fourier_error {L : AddSubgroup (Fin d → ℝ)}
    (hL : IsIntegrationLattice L) {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      f x = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) :
    (((latticeUnitPoints L).card : ℂ)⁻¹ * ∑ x ∈ latticeUnitPoints L, f x) -
        ∫ x in unitCube d, f x =
      ∑' h : {h : Fin d → ℤ // h ∈ dualIntLattice L ∧ h ≠ 0}, c h.val := by
  classical
  rw [integrationLattice_fourier_error_ite hL hc hf]; symm
  exact (_root_.tsum_subtype {h : Fin d → ℤ | h ∈ dualIntLattice L ∧ h ≠ 0} c).trans
    (tsum_congr fun _ ↦ by simp [Set.indicator_apply])

/-- Exact rank-one lattice Fourier quadrature error formula over `{h ≠ 0 | n ∣ ⟨h, z⟩}`. -/
theorem rankOneLattice_fourier_error {n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℂ} {c : (Fin d → ℤ) → ℂ} (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      f x = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) :
    ((n : ℂ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x =
      ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, c h.val := by
  have hsum_i : ∀ i : Fin n,
      Summable fun h : Fin d → ℤ ↦ c h * UnitAddTorus.mFourier h (rankOneLatticePoint n z i.val) :=
    fun i ↦ Summable.of_norm (by
      simpa [← toUnitAddTorus_rankOneNode n z i.val, norm_mFourier_toUnitAddTorus] using hc)
  rw [sum_congr rfl (fun i _ ↦ (hf (rankOneNode n z i.val)
        (halfOpenUnitCube_subset_unitCube (rankOneNode_mem_halfOpenUnitCube n z i.val))).trans
      (tsum_congr fun _ ↦ by rw [toUnitAddTorus_rankOneNode])),
    ← Summable.tsum_finsetSum (fun i _ ↦ hsum_i i), ← tsum_mul_left,
    show (fun h : Fin d → ℤ ↦ (n : ℂ)⁻¹ *
        ∑ i : Fin n, c h * UnitAddTorus.mFourier h (rankOneLatticePoint n z i.val)) =
      fun h ↦ if (n : ℤ) ∣ intDot h z then c h else 0 from funext fun h ↦ by
        rw [← mul_sum, mul_left_comm, avg_mFourier_rankOneLattice hn h z]; split_ifs <;> simp,
    setIntegral_unitCube_eq_zero_mode hc hf,
    tsum_ite_sub_zero (fun h ↦ (n : ℤ) ∣ intDot h z) (by simp) hc]
  symm; refine (_root_.tsum_subtype {h : Fin d → ℤ | h ≠ 0 ∧ (n : ℤ) ∣ intDot h z} c).trans ?_
  exact tsum_congr fun h ↦ by by_cases hh0 : h = 0 <;> by_cases hhd : (n : ℤ) ∣ intDot h z <;>
    simp [hh0, hhd]

/-- Real-valued specialization of `rankOneLattice_fourier_error`. -/
theorem rankOneLattice_fourier_error_real {n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} {c : (Fin d → ℤ) → ℂ} (hc : Summable fun h : Fin d → ℤ ↦ ‖c h‖)
    (hf : ∀ x ∈ unitCube d,
      (f x : ℂ) = ∑' h : Fin d → ℤ, c h * UnitAddTorus.mFourier h (toUnitAddTorus x)) :
    ((((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x : ℝ) : ℂ) =
        (∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, c h.val) ∧
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x =
        (∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, c h.val).re := by
  have hC := rankOneLattice_fourier_error hn z (f := fun x ↦ (f x : ℂ)) hc hf
  have hcast : ((((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) -
        ∫ x in unitCube d, f x : ℝ) : ℂ) =
      ((n : ℂ)⁻¹ * ∑ i : Fin n, (f (rankOneNode n z i.val) : ℂ)) -
        ∫ x in unitCube d, (f x : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, integral_complex_ofReal]
  rw [← hcast] at hC
  exact ⟨hC, by rw [← hC, Complex.ofReal_re]⟩

end FourierError

/-! ### 5. Korobov class `E_α(c)` and `P_{α, n, d}(z)` quality expansions -/

section KorobovQuality
variable {d : ℕ}

/-- Modified absolute value `max 1 |k|` on `ℤ` used in classical Korobov weights. -/
def barInt (k : ℤ) : ℝ := max 1 |(k : ℝ)|

lemma barInt_def (k : ℤ) : barInt k = max 1 |(k : ℝ)| := by rfl

@[simp, grind =] lemma barInt_zero : barInt 0 = 1 := by simp [barInt]

@[simp, grind =] lemma barInt_neg (k : ℤ) : barInt (-k) = barInt k := by simp [barInt]

lemma barInt_eq_abs_of_ne_zero {k : ℤ} (hk : k ≠ 0) : barInt k = |(k : ℝ)| :=
  max_eq_right (by exact_mod_cast Int.one_le_abs hk)

private lemma barInt_pos (k : ℤ) : 0 < barInt k := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Coordinatewise product `∏ j : Fin d, max 1 |h_j|` on `ℤ^d`. -/
def prodBarInt (h : Fin d → ℤ) : ℝ := ∏ j : Fin d, barInt (h j)

lemma prodBarInt_def (h : Fin d → ℤ) : prodBarInt h = ∏ j : Fin d, barInt (h j) := by rfl

@[simp, grind =] lemma prodBarInt_zero : prodBarInt (0 : Fin d → ℤ) = 1 := by simp [prodBarInt]

@[simp, grind =] lemma prodBarInt_neg (h : Fin d → ℤ) : prodBarInt (-h) = prodBarInt h := by
  simp [prodBarInt]

private lemma prodBarInt_pos (h : Fin d → ℤ) : 0 < prodBarInt h :=
  prod_pos fun j _ ↦ barInt_pos (h j)

private lemma summable_prodBarInt_rpow_inv {α : ℝ} (hα : 1 < α) :
    Summable fun h : Fin d → ℤ ↦ ((prodBarInt h) ^ α)⁻¹ := by
  have heq : ∀ h : Fin d → ℤ, (prodBarInt h) ^ α = korobovWeight (α / 2) (fun _ ↦ 1) h := fun h ↦ by
    rw [prodBarInt_def, ← Real.finsetProd_rpow _ _ (fun j _ ↦ (barInt_pos (h j)).le),
      korobovWeight_def, inv_one, one_mul, show 2 * (α / 2) = α by ring,
      ← prod_subset (subset_univ (intVecSupport h)) fun j _ hj ↦ by
        have h0 : h j = 0 := by simpa [mem_intVecSupport] using hj
        simp [h0]]
    exact prod_congr rfl fun j hj ↦ by rw [barInt_eq_abs_of_ne_zero (mem_intVecSupport.1 hj)]
  simp_rw [heq]; exact summable_korobovWeight_inv (by linarith) (fun _ ↦ zero_lt_one)

/-- The Korobov lattice quality quantity `P_{α, n, d}(z)`. -/
noncomputable def korobovQualityP (α : ℝ) (n : ℕ) (z : Fin d → ℤ) : ℝ :=
  ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, ((prodBarInt h.val) ^ α)⁻¹

lemma korobovQualityP_def (α : ℝ) (n : ℕ) (z : Fin d → ℤ) :
    korobovQualityP α n z =
      ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, ((prodBarInt h.val) ^ α)⁻¹ := by rfl

/-- Quadrature error bound on the Korobov class `E_α(c)` (`α > 1`, `c ≥ 0`, `n > 0`). -/
theorem korobovClass_error_le {α c : ℝ} {n : ℕ} (hα : 1 < α) (hc : 0 ≤ c) (hn : 0 < n)
    (z : Fin d → ℤ) {f : (Fin d → ℝ) → ℝ} {coeff : (Fin d → ℤ) → ℂ}
    (hf : ∀ x ∈ unitCube d,
      (f x : ℂ) = ∑' h : Fin d → ℤ, coeff h * UnitAddTorus.mFourier h (toUnitAddTorus x))
    (hbd : ∀ h : Fin d → ℤ, h ≠ 0 → ‖coeff h‖ ≤ c / (prodBarInt h) ^ α) :
    |((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x| ≤
      c * korobovQualityP α n z := by
  have hc_sum : Summable fun h : Fin d → ℤ ↦ ‖coeff h‖ :=
    ((summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
        simp [Finset.notMem_singleton.1 hh] :
        Summable fun h : Fin d → ℤ ↦ if h = 0 then ‖coeff 0‖ else 0).add
      ((summable_prodBarInt_rpow_inv hα).mul_left c)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun h ↦ by
        by_cases hh : h = 0
        · subst hh; simp only [↓reduceIte, le_add_iff_nonneg_right]
          exact mul_nonneg hc (inv_nonneg.2 (Real.rpow_nonneg (prodBarInt_pos 0).le α))
        · simp only [hh, ↓reduceIte, zero_add, ← div_eq_mul_inv]; exact hbd h hh
  have herr := (rankOneLattice_fourier_error_real hn z hc_sum hf).1
  have hsub : Summable fun h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z} ↦ ‖coeff h.val‖ :=
    hc_sum.comp_injective Subtype.val_injective
  have hkor : Summable fun h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z} ↦
      ((prodBarInt h.val) ^ α)⁻¹ :=
    (summable_prodBarInt_rpow_inv hα).comp_injective Subtype.val_injective
  calc
    |((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x|
        = ‖∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, coeff h.val‖ :=
          (Complex.norm_real _).symm.trans (congrArg norm herr)
    _ ≤ ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, ‖coeff h.val‖ :=
        norm_tsum_le_tsum_norm hsub
    _ ≤ ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}, c * ((prodBarInt h.val) ^ α)⁻¹ :=
        hsub.tsum_le_tsum (fun h ↦ by simpa [div_eq_mul_inv] using hbd h.val h.property.1)
            (hkor.mul_left c)
    _ = c * korobovQualityP α n z := by rw [tsum_mul_left, korobovQualityP_def]

/-- Sharpness of `korobovClass_error_le`: there exists a continuous `f : (Fin d → ℝ) → ℝ` in
`E_α(c)` whose rank-one lattice error equals `c * korobovQualityP α n z`. -/
theorem exists_korobovClass_attains_bound {α c : ℝ} {n : ℕ} (hα : 1 < α) (hc : 0 ≤ c)
    (hn : 0 < n) (z : Fin d → ℤ) :
    ∃ (f : (Fin d → ℝ) → ℝ) (coeff : (Fin d → ℤ) → ℂ),
      Continuous f ∧
      (∀ x ∈ unitCube d,
        (f x : ℂ) = ∑' h : Fin d → ℤ, coeff h * UnitAddTorus.mFourier h (toUnitAddTorus x)) ∧
      (∀ h : Fin d → ℤ, h ≠ 0 → ‖coeff h‖ ≤ c / (prodBarInt h) ^ α) ∧
      ((n : ℝ)⁻¹ * ∑ i : Fin n, f (rankOneNode n z i.val)) - ∫ x in unitCube d, f x =
        c * korobovQualityP α n z := by
  classical
  let coeff : (Fin d → ℤ) → ℂ := fun h ↦
    if h ≠ 0 ∧ (n : ℤ) ∣ intDot h z then ((c / (prodBarInt h) ^ α : ℝ) : ℂ) else 0
  have hbd_all : ∀ h : Fin d → ℤ, ‖coeff h‖ ≤ c * ((prodBarInt h) ^ α)⁻¹ := fun h ↦ by
    have hnn : 0 ≤ c / (prodBarInt h) ^ α :=
      div_nonneg hc (Real.rpow_nonneg (prodBarInt_pos h).le α)
    dsimp only [coeff]; split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hnn, div_eq_mul_inv]
    · rw [norm_zero, ← div_eq_mul_inv]; exact hnn
  have hc_sum : Summable fun h : Fin d → ℤ ↦ ‖coeff h‖ :=
    ((summable_prodBarInt_rpow_inv hα).mul_left c).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_all
  let G : (Fin d → ℝ) → ℂ := fun x ↦
    ∑' h : Fin d → ℤ, coeff h * UnitAddTorus.mFourier h (toUnitAddTorus x)
  have hG_cont : Continuous G := continuous_tsum
    (fun h ↦ continuous_const.mul ((UnitAddTorus.mFourier h).continuous.comp
      continuous_toUnitAddTorus)) hc_sum (fun _ _ ↦ by simp [norm_mFourier_toUnitAddTorus])
  have hG_real : ∀ x : Fin d → ℝ, ((G x).re : ℂ) = G x := fun x ↦ Complex.conj_eq_iff_re.1 <| by
    change Complex.conjCLE (G x) = G x; dsimp only [G]
    rw [Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
    refine tsum_congr fun h ↦ ?_
    simp only [Complex.conjCLE_apply, Equiv.neg_apply, map_mul]
    have hc_symm : conj (coeff (-h)) = coeff h := by
      by_cases hh0 : h = 0 <;> by_cases hhd : (n : ℤ) ∣ intDot h z <;>
        simp [coeff, hh0, hhd, intDot_neg_left, prodBarInt_neg]
    rw [hc_symm, mFourier_toUnitAddTorus, mFourier_toUnitAddTorus, ← Complex.exp_conj]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_neg, map_sum, map_ofNat, map_intCast,
      Complex.conj_ofReal, Complex.conj_I, neg_mul, sum_neg_distrib]
    ring
  refine ⟨fun x ↦ (G x).re, coeff, Complex.continuous_re.comp hG_cont, fun x _ ↦ hG_real x,
    fun h _ ↦ by simpa [div_eq_mul_inv] using hbd_all h, ?_⟩
  rw [(rankOneLattice_fourier_error_real hn z hc_sum (fun x _ ↦ hG_real x)).2,
    show (fun h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ intDot h z} ↦ coeff h.val) =
      fun h ↦ ((c * ((prodBarInt h.val) ^ α)⁻¹ : ℝ) : ℂ) from
      funext fun h ↦ by simp [coeff, h.property.1, h.property.2, div_eq_mul_inv],
    ← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left, korobovQualityP_def]

private lemma summable_norm_fin_pi_prod :
    ∀ {d : ℕ} (b : Fin d → ℤ → ℂ) (_ : ∀ j : Fin d, Summable fun m : ℤ ↦ ‖b j m‖),
      Summable fun h : Fin d → ℤ ↦ ‖∏ j : Fin d, b j (h j)‖
  | 0, _, _ => by have : Unique (Fin 0 → ℤ) := inferInstance; exact (hasSum_fintype _).summable
  | r + 1, b, hb => by
    let e := Fin.consEquiv (fun _ : Fin (r + 1) ↦ ℤ)
    refine (((hb 0).mul_norm (summable_norm_fin_pi_prod (fun j m ↦ b j.succ m)
      (fun j ↦ hb j.succ))).comp_injective e.symm.injective).congr fun h ↦ ?_
    dsimp only [Function.comp_apply]
    conv_rhs => rw [← e.apply_symm_apply h]
    simp [e, Fin.prod_univ_succ, Fin.tail]

private lemma tsum_fin_pi_prod_complex :
    ∀ {d : ℕ} (a : Fin d → ℤ → ℂ) (_ : ∀ j : Fin d, Summable fun m : ℤ ↦ ‖a j m‖),
      (∏ j : Fin d, ∑' m : ℤ, a j m) = ∑' h : Fin d → ℤ, ∏ j : Fin d, a j (h j)
  | 0, _, _ => by have : Unique (Fin 0 → ℤ) := inferInstance; rw [tsum_fintype]; simp
  | s + 1, a, ha => by
    rw [Fin.prod_univ_succ, tsum_fin_pi_prod_complex (fun j m ↦ a j.succ m) (fun j ↦ ha j.succ),
      tsum_mul_tsum_of_summable_norm (ha 0)
        (summable_norm_fin_pi_prod (fun j m ↦ a j.succ m) (fun j ↦ ha j.succ)),
      ← (Fin.consEquiv (fun _ : Fin (s + 1) ↦ ℤ)).tsum_eq]
    exact tsum_congr fun ⟨_, _⟩ ↦ by simp [Fin.prod_univ_succ]

private noncomputable def korobovModeSum (α : ℝ) (n k : ℕ) (z : ℤ) : ℂ :=
  ∑' h : {h : ℤ // h ≠ 0},
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (h.val : ℂ) * (z : ℂ) / (n : ℂ)) /
      ((|(h.val : ℝ)| ^ α : ℝ) : ℂ)

/-- General product expansion of `korobovQualityP α n z` (`α > 1`, `n > 0`). -/
theorem korobovQualityP_eq_prod {α : ℝ} {n : ℕ} (hα : 1 < α) (hn : 0 < n) (z : Fin d → ℤ) :
    korobovQualityP α n z =
      -1 + (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d,
        (1 + (∑' h : {h : ℤ // h ≠ 0},
          Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (h.val : ℂ) * (z j : ℂ) / (n : ℂ)) /
            ((|(h.val : ℝ)| ^ α : ℝ) : ℂ)).re) := by
  let a : Fin n → Fin d → ℤ → ℂ := fun k j m ↦ (((barInt m ^ α)⁻¹ : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) * (z j : ℂ) / (n : ℂ))
  have ha_norm : ∀ (k : Fin n) (j : Fin d), Summable fun m : ℤ ↦ ‖a k j m‖ := fun k j ↦ by
    refine ((Equiv.funUnique (Fin 1) ℤ).symm.summable_iff.2
      (summable_prodBarInt_rpow_inv (d := 1) hα)).congr fun m ↦ ?_
    have hexp : ‖Complex.exp
        (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) * (z j : ℂ) / (n : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) * (z j : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (((k.val : ℝ) * (m : ℝ) * (z j : ℝ) / (n : ℝ) : ℝ) : ℂ) by
          push_cast; ring]
      exact norm_exp_two_pi_I_mul_real _
    simp [a, prodBarInt, hexp, abs_of_nonneg (Real.rpow_nonneg (barInt_pos m).le α)]
  have ha_tsum : ∀ (k : Fin n) (j : Fin d),
      (∑' m : ℤ, a k j m) = 1 + korobovModeSum α n k.val (z j) := fun k j ↦ by
    rw [(ha_norm k j).of_norm.tsum_eq_add_tsum_ite 0, show a k j 0 = 1 by simp [a]]; congr 1; symm
    refine (_root_.tsum_subtype {h : ℤ | h ≠ 0} (fun m : ℤ ↦
      Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) * (z j : ℂ) / (n : ℂ)) /
        ((|(m : ℝ)| ^ α : ℝ) : ℂ))).trans (tsum_congr fun m ↦ ?_)
    by_cases hm : m = 0 <;> simp [hm, a, barInt_eq_abs_of_ne_zero, div_eq_mul_inv, mul_comm]
  have hS_real : ∀ (k : Fin n) (j : Fin d),
      ((korobovModeSum α n k.val (z j)).re : ℂ) = korobovModeSum α n k.val (z j) :=
    fun k j ↦ Complex.conj_eq_iff_re.1 <| by
      change Complex.conjCLE (korobovModeSum α n k.val (z j)) = korobovModeSum α n k.val (z j)
      let negSub : {h : ℤ // h ≠ 0} ≃ {h : ℤ // h ≠ 0} :=
        Equiv.subtypeEquiv (Equiv.neg ℤ) (fun x ↦ (neg_ne_zero (a := x)).symm)
      rw [korobovModeSum, Complex.conjCLE.map_tsum, ← negSub.tsum_eq]
      refine tsum_congr fun h ↦ ?_
      have hval : (negSub h).val = -h.val := rfl
      simp only [Complex.conjCLE_apply, hval, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal,
        Int.cast_neg, abs_neg]
      congr 2
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, map_intCast]
      ring
  have hprod_term : ∀ (k : Fin n) (h : Fin d → ℤ), (∏ j : Fin d, a k j (h j)) =
      (((prodBarInt h ^ α)⁻¹ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (intDot h z : ℂ) / (n : ℂ)) :=
    fun k h ↦ by
      simp only [a, prod_mul_distrib, ← Complex.exp_sum]; congr 1
      · rw [← Complex.ofReal_prod]; congr 1
        rw [prod_inv_distrib, Real.finsetProd_rpow _ _ (fun j _ ↦ (barInt_pos (h j)).le),
          ← prodBarInt_def]
      · congr 1; rw [intDot_def]; push_cast; rw [mul_sum, sum_div]
        exact sum_congr rfl fun _ _ ↦ by ring
  have hsum_k : ∀ k : Fin n, Summable fun h : Fin d → ℤ ↦ ∏ j : Fin d, a k j (h j) := fun k ↦ by
    simp_rw [hprod_term k]; refine Summable.of_norm ((summable_prodBarInt_rpow_inv hα).congr ?_)
    intro h
    have hexp : ‖Complex.exp
        (2 * Real.pi * Complex.I * (k.val : ℂ) * (intDot h z : ℂ) / (n : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * (k.val : ℂ) * (intDot h z : ℂ) / (n : ℂ) =
        2 * Real.pi * Complex.I * (((k.val : ℝ) * (intDot h z : ℝ) / (n : ℝ) : ℝ) : ℂ) by
          push_cast; ring]
      exact norm_exp_two_pi_I_mul_real _
    simp [hexp, abs_of_nonneg (Real.rpow_nonneg (prodBarInt_pos h).le α)]
  have havg_C : ((n : ℂ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d, (1 + korobovModeSum α n k.val (z j))) - 1 =
      (korobovQualityP α n z : ℂ) := by
    simp_rw [← ha_tsum, tsum_fin_pi_prod_complex _ (ha_norm _)]
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum_k k), ← tsum_mul_left,
      show (fun h : Fin d → ℤ ↦ (n : ℂ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d, a k j (h j)) =
        fun h ↦ if (n : ℤ) ∣ intDot h z then (((prodBarInt h ^ α)⁻¹ : ℝ) : ℂ) else 0 from
        funext fun h ↦ by
          rw [sum_congr rfl fun k _ ↦ hprod_term k h, ← mul_sum, mul_left_comm,
            avg_exp_rankOneLattice hn (intDot h z)]
          split_ifs <;> simp,
      show (1 : ℂ) = (((prodBarInt (0 : Fin d → ℤ) ^ α)⁻¹ : ℝ) : ℂ) by simp,
      tsum_ite_sub_zero (fun h ↦ (n : ℤ) ∣ intDot h z) (by simp)
        ((summable_prodBarInt_rpow_inv hα).congr fun h ↦ by
          simp [abs_of_nonneg (Real.rpow_nonneg (prodBarInt_pos h).le α)]),
      korobovQualityP_def, Complex.ofReal_tsum]
    symm; refine (_root_.tsum_subtype {h : Fin d → ℤ | h ≠ 0 ∧ (n : ℤ) ∣ intDot h z}
      (fun h : Fin d → ℤ ↦ (((prodBarInt h ^ α)⁻¹ : ℝ) : ℂ))).trans ?_
    exact tsum_congr fun h ↦ by by_cases hh0 : h = 0 <;> by_cases hhd : (n : ℤ) ∣ intDot h z <;>
      simp [hh0, hhd]
  have hcast : ((((n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d,
        (1 + (korobovModeSum α n k.val (z j)).re)) - 1 : ℝ) : ℂ) =
      ((n : ℂ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d, (1 + korobovModeSum α n k.val (z j))) - 1 := by
    simp [hS_real]
  have hR := Complex.ofReal_inj.1 (hcast.trans havg_C)
  change korobovQualityP α n z = -1 + (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d,
    (1 + (korobovModeSum α n k.val (z j)).re)
  linarith

/-- Bernoulli polynomial closed form for `korobovQualityP (2m) n z` (`m ≥ 1`, `n > 0`). -/
theorem korobovQualityP_even_eq_bernoulli {m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (z : Fin d → ℤ) :
    korobovQualityP ((2 * m : ℕ) : ℝ) n z =
      -1 + (n : ℝ)⁻¹ * (1 + 2 * realZeta ((2 * m : ℕ) : ℝ)) ^ d +
        (n : ℝ)⁻¹ * ∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
          ∏ j : Fin d,
            (1 + (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) *
              bernoulliFun (2 * m) (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ)))) := by
  have h2m : (1 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * m)
  rw [korobovQualityP_eq_prod h2m hn z]
  change -1 + (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d,
      (1 + (korobovModeSum ((2 * m : ℕ) : ℝ) n k.val (z j)).re) = _
  rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (⟨0, hn⟩ : Fin n)), mul_add, ← add_assoc]
  have hk0 : ∀ j : Fin d, (korobovModeSum ((2 * m : ℕ) : ℝ) n 0 (z j)).re =
      2 * realZeta ((2 * m : ℕ) : ℝ) := fun j ↦ by
    have h1 : korobovModeSum ((2 * m : ℕ) : ℝ) n 0 (z j) =
        ∑' h : {h : ℤ // h ≠ 0}, (((|(h.val : ℝ)| ^ ((2 * m : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) :=
      tsum_congr fun _ ↦ by simp [div_eq_inv_mul]
    rw [h1, ← Complex.ofReal_tsum, Complex.ofReal_re, ← tsum_int_nonzero_abs_rpow_neg h2m]
    exact (_root_.tsum_subtype {h : ℤ | h ≠ 0}
      (fun h : ℤ ↦ (|(h : ℝ)| ^ ((2 * m : ℕ) : ℝ))⁻¹)).trans
      (tsum_congr fun h ↦ by by_cases hh : h = 0 <;> simp [hh])
  have hber : ∀ (k : Fin n) (j : Fin d), (korobovModeSum ((2 * m : ℕ) : ℝ) n k.val (z j)).re =
      (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) *
        bernoulliFun (2 * m) (Int.fract ((k.val : ℝ) * (z j : ℝ) / (n : ℝ))) := fun k j ↦ by
    set u : ℝ := (k.val : ℝ) * (z j : ℝ) / (n : ℝ)
    set t : ℝ := Int.fract u
    have hbase := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2 * m) (by omega)
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have ht_coe : (t : UnitAddCircle) = (u : UnitAddCircle) :=
      congr_fun (toUnitAddTorus_fractVec (fun _ : Fin 1 ↦ u)) 0
    have htsum : korobovModeSum ((2 * m : ℕ) : ℝ) n k.val (z j) =
        ∑' h : ℤ, 1 / (h : ℂ) ^ (2 * m) * AddCircle.fourier h (t : UnitAddCircle) := by
      rw [korobovModeSum]
      refine (_root_.tsum_subtype {h : ℤ | h ≠ 0} (fun h : ℤ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (h : ℂ) * (z j : ℂ) / (n : ℂ)) /
          ((|(h : ℝ)| ^ ((2 * m : ℕ) : ℝ) : ℝ) : ℂ))).trans (tsum_congr fun h ↦ ?_)
      by_cases hh : h = 0
      · subst hh; simp [show 2 * m ≠ 0 by omega]
      · rw [Set.indicator_of_mem hh, ht_coe, AddCircle.fourier_coe_apply, Real.rpow_natCast,
          show |(h : ℝ)| ^ (2 * m) = (h : ℝ) ^ (2 * m) by rw [pow_mul, sq_abs, ← pow_mul],
          one_div, div_eq_inv_mul]
        push_cast; congr 2; dsimp [u]; push_cast; ring
    have hrhs : -(2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
          (bernoulliFun (2 * m) t : ℂ) =
        (((-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) *
          bernoulliFun (2 * m) t : ℝ) : ℂ) := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m) =
        (2 * (Real.pi : ℂ)) ^ (2 * m) * (-1 : ℂ) ^ m by
          rw [mul_pow, pow_mul Complex.I 2 m, Complex.I_sq], pow_succ (-1 : ℝ) m]
      push_cast; ring
    rw [htsum, hbase.tsum_eq, hrhs, Complex.ofReal_re]
  simp only [hk0, prod_const, card_fin]
  congr 2; exact sum_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦ by rw [hber k j]

/-- Concrete two-dimensional witness (`d = 2`, `n = 2`, `z = ![1, 1]`): `rankOneSubgroup 2 ![1, 1]`
is a `2`-node integration lattice with nontrivial dual and non-dual frequencies and exact closed
form `korobovQualityP 2 2 ![1, 1] = -1 + 2⁻¹ * (1 + π² / 3)² + 2⁻¹ * (1 - π² / 6)²`. -/
theorem witness_integrationLattice_dimTwo :
    let z : Fin 2 → ℤ := ![1, 1]
    IsIntegrationLattice (rankOneSubgroup 2 z) ∧
      (latticeUnitPoints (rankOneSubgroup 2 z)).card = 2 ∧
      (![1, 1] : Fin 2 → ℤ) ∈ dualIntLattice (rankOneSubgroup 2 z) ∧
      (![1, 0] : Fin 2 → ℤ) ∉ dualIntLattice (rankOneSubgroup 2 z) ∧
      korobovQualityP 2 2 z =
        -1 + (2 : ℝ)⁻¹ * (1 + Real.pi ^ 2 / 3) ^ 2 +
          (2 : ℝ)⁻¹ * (1 - Real.pi ^ 2 / 6) ^ 2 := by
  dsimp only
  let z : Fin 2 → ℤ := ![1, 1]
  have hn : 0 < 2 := by omega
  have hcop : Nat.Coprime (Finset.univ.gcd fun j : Fin 2 ↦ (z j).natAbs) 2 := by
    rw [show (Finset.univ.gcd fun j : Fin 2 ↦ (z j).natAbs) = 1 by decide]; decide
  have hzeta2 : realZeta 2 = Real.pi ^ 2 / 6 := by
    rw [realZeta_def]; simpa [Real.rpow_two, one_div] using
      ((hasSum_nat_add_iff' 1).2 hasSum_zeta_two).tsum_eq
  have hev := korobovQualityP_even_eq_bernoulli (d := 2) (m := 1) (n := 2) le_rfl hn z
  have herase : (Finset.univ : Finset (Fin 2)).erase ⟨0, hn⟩ = {1} := by
    change (Finset.univ : Finset (Fin 2)).erase 0 = {1}; decide
  have hfract : Int.fract ((1 : ℝ) * (1 : ℝ) / (2 : ℝ)) = 1 / 2 := by
    rw [one_mul]; exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
  refine ⟨isIntegrationLattice_rankOneSubgroup hn z,
    card_latticeUnitPoints_rankOneSubgroup hn hcop,
    (mem_dualIntLattice_rankOneSubgroup hn z ![1, 1]).2 (by decide),
    fun hm ↦ (by decide : ¬(2 : ℤ) ∣ intDot (![1, 0] : Fin 2 → ℤ) z)
      ((mem_dualIntLattice_rankOneSubgroup hn z ![1, 0]).1 hm), ?_⟩
  simpa only [Nat.mul_one, Nat.cast_ofNat] using hev.trans (by
    rw [Nat.mul_one, Nat.cast_ofNat, hzeta2, herase, sum_singleton]
    simp only [Fin.prod_univ_two, z, Fin.val_one, Nat.cast_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, hfract, bernoulliFun_two]
    norm_num [Nat.factorial]; ring)

end KorobovQuality

end QMC
