module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Expansive Dilations, Anisotropic Balls, and Step Homogeneous Quasi-Norms

This module develops the foundational geometry of expansive linear dilations on finite-dimensional
real normed spaces: expansive dilations equipped with an absorbing open bounded symmetric convex
canonical ellipsoid `B_0`, the nested family of dilated balls `B_k = A^k(B_0)` and annular shells
`R_k = B_k \ B_{k - 1}` for `k ∈ ℤ`, Haar measure scaling `μ(B_k) = |det A|^k μ(B_0)`, the step
homogeneous quasi-norm `ρ_A(x) = |det A|^{j(x)}` associated with the shell decomposition, and the
concrete diagonal expansive dilation on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `MeasureTheory.ExpansiveDilation`: an invertible linear map `A : E ≃ₗ[ℝ] E` on a
  finite-dimensional real normed space equipped with a canonical ellipsoid `B_0`, radial expansion
  factor `r > 1`, doubling step `m ≥ 1`, and `|det A| > 1`.
* `MeasureTheory.ExpansiveDilation.base`, `MeasureTheory.ExpansiveDilation.one_lt_base`: the
  dilation determinant base `b = |det A| > 1`.
* `MeasureTheory.ExpansiveDilation.ball`, `MeasureTheory.ExpansiveDilation.shell`,
  `MeasureTheory.ExpansiveDilation.ball_mono`, `MeasureTheory.ExpansiveDilation.ball_add_subset`,
  `MeasureTheory.ExpansiveDilation.iUnion_ball_eq_univ`,
  `MeasureTheory.ExpansiveDilation.iInter_ball_eq_singleton_zero`,
  `MeasureTheory.ExpansiveDilation.iUnion_shell_eq_compl_zero`,
  `MeasureTheory.ExpansiveDilation.volume_ball`: dilated balls, disjoint annular shells, covering
  and intersection identities, doubling addition, and Haar measure scaling.
* `MeasureTheory.ExpansiveDilation.shellIndex`, `MeasureTheory.ExpansiveDilation.quasiNorm`,
  `MeasureTheory.ExpansiveDilation.quasiNorm_map_apply`,
  `MeasureTheory.ExpansiveDilation.quasiNorm_add_le`,
  `MeasureTheory.ExpansiveDilation.quasiNorm_sub_ge`: the shell index and step homogeneous
  quasi-norm with scaling, quasi-triangle, and reverse quasi-triangle inequalities.
* `MeasureTheory.ExpansiveDilation.ofDiagonal`, `MeasureTheory.ExpansiveDilation.ofDiagonal_base`:
  diagonal expansive dilations on `EuclideanSpace ℝ (Fin d)` with eigenvalues `|λ_i| > 1`.

## Formalization notes

* None.

## References

* Mehvish Sultan, Amjad Hussain, Babar Sultan, Tariq Mahmood, *Atomic decomposition of
  anisotropic Herz-Amalgam spaces and boundedness of sublinear operators*, arXiv:2607.01260
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace MeasureTheory

/-! ### 1. Expansive Dilations (`def:herz-expansive-dilation`) -/

/-- An expansive linear dilation on a finite-dimensional real normed space `E`, consisting of a
linear automorphism `A : E ≃ₗ[ℝ] E` with `|det A| > 1` together with an open, bounded, symmetric,
convex canonical ellipsoid `B_0 ⊆ E` containing `0`, an expansion factor `r > 1` satisfying
`B_0 ⊆ r • B_0 ⊆ A(B_0)`, and a doubling step `m ≥ 1` satisfying `B_0 + B_0 ⊆ A^m(B_0)`. -/
@[ext]
structure ExpansiveDilation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  /-- The underlying linear automorphism `A : E ≃ₗ[ℝ] E`. -/
  toLinearEquiv : E ≃ₗ[ℝ] E
  /-- The canonical absorbing ellipsoid `B_0 ⊆ E`. -/
  ellipsoid : Set E
  /-- A radial expansion factor `r > 1` with `B_0 ⊆ r • B_0 ⊆ A(B_0)`. -/
  expansiveFactor : ℝ
  /-- An integer doubling step `m ≥ 1` with `B_0 + B_0 ⊆ A^m(B_0)`. -/
  doublingStep : ℕ
  /-- The canonical ellipsoid `B_0` is open. -/
  isOpen_ellipsoid : IsOpen ellipsoid
  /-- The canonical ellipsoid `B_0` is bounded. -/
  isBounded_ellipsoid : Bornology.IsBounded ellipsoid
  /-- The origin belongs to `B_0`. -/
  zero_mem_ellipsoid : (0 : E) ∈ ellipsoid
  /-- The canonical ellipsoid `B_0` is symmetric (`-B_0 ⊆ B_0`). -/
  ellipsoid_symmetric : ∀ ⦃x : E⦄, x ∈ ellipsoid → -x ∈ ellipsoid
  /-- The canonical ellipsoid `B_0` is convex. -/
  ellipsoid_convex : Convex ℝ ellipsoid
  /-- The radial expansion factor exceeds `1`. -/
  one_lt_expansiveFactor : 1 < expansiveFactor
  /-- Radial inclusion `B_0 ⊆ r • B_0`. -/
  ellipsoid_subset_smul : ellipsoid ⊆ expansiveFactor • ellipsoid
  /-- Expansion inclusion `r • B_0 ⊆ A(B_0)`. -/
  smul_ellipsoid_subset_image : expansiveFactor • ellipsoid ⊆ toLinearEquiv '' ellipsoid
  /-- The doubling step is at least `1`. -/
  one_le_doublingStep : 1 ≤ doublingStep
  /-- Doubling inclusion `B_0 + B_0 ⊆ A^m(B_0)`. -/
  add_ellipsoid_subset_iterate :
    ∀ ⦃x y : E⦄, x ∈ ellipsoid → y ∈ ellipsoid →
      x + y ∈ (toLinearEquiv ^ doublingStep) '' ellipsoid
  /-- The absolute determinant `|det A|` exceeds `1`. -/
  one_lt_abs_det : 1 < |LinearMap.det (toLinearEquiv : E →ₗ[ℝ] E)|

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant base `b = |det A| > 1` of an expansive dilation `A`. -/
noncomputable def ExpansiveDilation.base (A : ExpansiveDilation E) : ℝ :=
  |LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E)|

theorem ExpansiveDilation.base_def (A : ExpansiveDilation E) :
    A.base = |LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E)| := by
  unfold ExpansiveDilation.base
  rfl

/-- The determinant base of an expansive dilation strictly exceeds `1`. -/
theorem ExpansiveDilation.one_lt_base (A : ExpansiveDilation E) : 1 < A.base :=
  A.one_lt_abs_det

/-- The determinant base of an expansive dilation is strictly positive. -/
theorem ExpansiveDilation.base_pos (A : ExpansiveDilation E) : 0 < A.base :=
  zero_lt_one.trans A.one_lt_base

private lemma ExpansiveDilation.base_nonneg (A : ExpansiveDilation E) : 0 ≤ A.base :=
  A.base_pos.le

private lemma ExpansiveDilation.base_ne_zero (A : ExpansiveDilation E) : A.base ≠ 0 :=
  A.base_pos.ne'

private lemma ExpansiveDilation.one_le_base (A : ExpansiveDilation E) : 1 ≤ A.base :=
  A.one_lt_base.le

/-! ### 2. Dilated Balls and Annular Shells (`prop:herz-anisotropic-balls`) -/

/-- The `k`-th dilated ball `B_k = A^k(B_0)` for `k : ℤ`. -/
def ExpansiveDilation.ball (A : ExpansiveDilation E) (k : ℤ) : Set E :=
  (A.toLinearEquiv ^ k) '' A.ellipsoid

/-- The `k`-th dilated annular shell `R_k = B_k \ B_{k - 1}` for `k : ℤ`. -/
def ExpansiveDilation.shell (A : ExpansiveDilation E) (k : ℤ) : Set E :=
  A.ball k \ A.ball (k - 1)

theorem ExpansiveDilation.ball_def (A : ExpansiveDilation E) (k : ℤ) :
    A.ball k = (A.toLinearEquiv ^ k) '' A.ellipsoid := by
  unfold ExpansiveDilation.ball
  rfl

theorem ExpansiveDilation.shell_def (A : ExpansiveDilation E) (k : ℤ) :
    A.shell k = A.ball k \ A.ball (k - 1) := by
  unfold ExpansiveDilation.shell
  rfl

@[simp, grind =]
theorem ExpansiveDilation.ball_zero (A : ExpansiveDilation E) : A.ball 0 = A.ellipsoid := by
  simp [ExpansiveDilation.ball_def]

@[simp, grind =]
theorem ExpansiveDilation.mem_shell_iff {A : ExpansiveDilation E} {k : ℤ} {x : E} :
    x ∈ A.shell k ↔ x ∈ A.ball k ∧ x ∉ A.ball (k - 1) := Iff.rfl

theorem ExpansiveDilation.mem_ball_iff {A : ExpansiveDilation E} {k : ℤ} {x : E} :
    x ∈ A.ball k ↔ (A.toLinearEquiv ^ (-k)) x ∈ A.ellipsoid := by
  rw [ExpansiveDilation.ball_def, Set.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hinv : (A.toLinearEquiv ^ (-k)) ((A.toLinearEquiv ^ k) y) = y := by
      rw [← mul_apply_eq_comp, ← zpow_add, neg_add_cancel, zpow_zero]
      rfl
    rwa [hinv]
  · intro hx
    refine ⟨(A.toLinearEquiv ^ (-k)) x, hx, ?_⟩
    rw [← mul_apply_eq_comp, ← zpow_add, add_neg_cancel, zpow_zero]
    rfl

/-- The origin belongs to every dilated ball `B_k`. -/
theorem ExpansiveDilation.zero_mem_ball (A : ExpansiveDilation E) (k : ℤ) :
    (0 : E) ∈ A.ball k :=
  ⟨0, A.zero_mem_ellipsoid, map_zero _⟩

/-- Every dilated ball `B_k` is open in `E`. -/
theorem ExpansiveDilation.isOpen_ball (A : ExpansiveDilation E) (k : ℤ) :
    IsOpen (A.ball k) := by
  let e : E ≃L[ℝ] E := (A.toLinearEquiv ^ k).toContinuousLinearEquiv
  have he : ((A.toLinearEquiv ^ k) '' A.ellipsoid) = e '' A.ellipsoid := rfl
  rw [ExpansiveDilation.ball_def, he]
  exact e.toHomeomorph.isOpenMap A.ellipsoid A.isOpen_ellipsoid

/-- Every dilated ball `B_k` is Borel measurable. -/
theorem ExpansiveDilation.measurableSet_ball (A : ExpansiveDilation E)
    [MeasurableSpace E] [BorelSpace E] (k : ℤ) : MeasurableSet (A.ball k) :=
  (A.isOpen_ball k).measurableSet

/-- Every dilated annular shell `R_k` is Borel measurable. -/
theorem ExpansiveDilation.measurableSet_shell (A : ExpansiveDilation E)
    [MeasurableSpace E] [BorelSpace E] (k : ℤ) : MeasurableSet (A.shell k) :=
  (A.measurableSet_ball k).diff (A.measurableSet_ball (k - 1))

/-- Every dilated ball `B_k` is symmetric (`-B_k ⊆ B_k`). -/
theorem ExpansiveDilation.ball_symmetric (A : ExpansiveDilation E) (k : ℤ) ⦃x : E⦄
    (hx : x ∈ A.ball k) : -x ∈ A.ball k := by
  rcases hx with ⟨y, hy, rfl⟩
  exact ⟨-y, A.ellipsoid_symmetric hy, map_neg _ y⟩

private lemma ExpansiveDilation.ball_subset_ball_succ (A : ExpansiveDilation E) (k : ℤ) :
    A.ball k ⊆ A.ball (k + 1) := by
  rintro x ⟨y, hy, rfl⟩
  have hy' : y ∈ A.toLinearEquiv '' A.ellipsoid :=
    A.smul_ellipsoid_subset_image (A.ellipsoid_subset_smul hy)
  rcases hy' with ⟨z, hz, rfl⟩
  refine ⟨z, hz, ?_⟩
  rw [← mul_apply_eq_comp, ← zpow_add_one]

private lemma ExpansiveDilation.ball_subset_ball_add_nat (A : ExpansiveDilation E) (k : ℤ)
    (n : ℕ) : A.ball k ⊆ A.ball (k + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : A.ball (k + (n : ℤ)) ⊆ A.ball (k + ((n + 1 : ℕ) : ℤ)) := by
      have hcast : k + ((n + 1 : ℕ) : ℤ) = k + (n : ℤ) + 1 := by push_cast; ring
      rw [hcast]
      exact A.ball_subset_ball_succ (k + (n : ℤ))
    exact ih.trans hstep

/-- The dilated balls `B_k` are nested monotonically in `k : ℤ`. -/
theorem ExpansiveDilation.ball_mono (A : ExpansiveDilation E) : Monotone A.ball := by
  intro k l hkl
  have hcast : l = k + ((l - k).toNat : ℤ) := by
    have hnn : ((l - k).toNat : ℤ) = l - k := Int.toNat_of_nonneg (sub_nonneg.mpr hkl)
    linarith
  rw [hcast]
  exact A.ball_subset_ball_add_nat k (l - k).toNat

/-- If `k ≤ l`, then `B_k ⊆ B_l`. -/
theorem ExpansiveDilation.ball_subset_ball_of_le (A : ExpansiveDilation E) {k l : ℤ}
    (hkl : k ≤ l) : A.ball k ⊆ A.ball l :=
  A.ball_mono hkl

/-- Every annular shell `R_k` is contained in the ball `B_k`. -/
theorem ExpansiveDilation.shell_subset_ball (A : ExpansiveDilation E) (k : ℤ) :
    A.shell k ⊆ A.ball k :=
  Set.sdiff_subset

/-- The annular shells `R_k` (`k : ℤ`) are pairwise disjoint. -/
theorem ExpansiveDilation.pairwiseDisjoint_shell (A : ExpansiveDilation E) :
    Pairwise (fun k l ↦ Disjoint (A.shell k) (A.shell l)) := by
  have hlt : ∀ {k l : ℤ}, k < l → Disjoint (A.shell k) (A.shell l) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hxk hxl
    exact hxl.2 (A.ball_mono (Int.le_sub_one_of_lt hkl) hxk.1)
  intro k l hne
  rcases lt_trichotomy k l with h | rfl | h
  · exact hlt h
  · exact (hne rfl).elim
  · exact (hlt h).symm

/-- Addition of two elements in `B_k` lands in `B_{k + m}` where `m = A.doublingStep`. -/
theorem ExpansiveDilation.ball_add_subset (A : ExpansiveDilation E) (k : ℤ) {x y : E}
    (hx : x ∈ A.ball k) (hy : y ∈ A.ball k) :
    x + y ∈ A.ball (k + (A.doublingStep : ℤ)) := by
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  rcases A.add_ellipsoid_subset_iterate hu hv with ⟨w, hw, hwuv⟩
  refine ⟨w, hw, ?_⟩
  rw [← map_add, ← hwuv, ← mul_apply_eq_comp, zpow_add, zpow_natCast]

private lemma ExpansiveDilation.smul_pow_ellipsoid_subset_ball_nat
    (A : ExpansiveDilation E) (n : ℕ) :
    (A.expansiveFactor ^ n) • A.ellipsoid ⊆ A.ball (n : ℤ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rintro _ ⟨y, hy, rfl⟩
    have hry : A.expansiveFactor • y ∈ A.toLinearEquiv '' A.ellipsoid :=
      A.smul_ellipsoid_subset_image ⟨y, hy, rfl⟩
    rcases hry with ⟨z, hz, hzy⟩
    have hzn : A.expansiveFactor ^ n • z ∈ A.ball (n : ℤ) := ih ⟨z, hz, rfl⟩
    rcases hzn with ⟨w, hw, hwn⟩
    refine ⟨w, hw, ?_⟩
    dsimp only
    have hpow : (A.expansiveFactor ^ (n + 1)) • y =
        A.toLinearEquiv ((A.toLinearEquiv ^ (n : ℤ)) w) := by
      calc
        (A.expansiveFactor ^ (n + 1)) • y
            = (A.expansiveFactor ^ n * A.expansiveFactor) • y := by rw [pow_succ]
        _ = (A.expansiveFactor ^ n) • (A.expansiveFactor • y) := mul_smul _ _ _
        _ = (A.expansiveFactor ^ n) • A.toLinearEquiv z := by rw [hzy]
        _ = A.toLinearEquiv ((A.expansiveFactor ^ n) • z) := (map_smul _ _ _).symm
        _ = A.toLinearEquiv ((A.toLinearEquiv ^ (n : ℤ)) w) := by rw [hwn]
    rw [hpow, ← mul_apply_eq_comp]
    congr 1
    push_cast
    rw [zpow_add_one]
    exact (Commute.self_zpow A.toLinearEquiv (n : ℤ)).symm

/-- The union of all dilated balls `B_k` (`k : ℤ`) is the entire space `E`. -/
theorem ExpansiveDilation.iUnion_ball_eq_univ (A : ExpansiveDilation E) :
    ⋃ k : ℤ, A.ball k = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hrpos : 0 < A.expansiveFactor := zero_lt_one.trans A.one_lt_expansiveFactor
  have hrinv_nonneg : 0 ≤ A.expansiveFactor⁻¹ := inv_nonneg.mpr hrpos.le
  have hrinv_lt : A.expansiveFactor⁻¹ < 1 := inv_lt_one_of_one_lt₀ A.one_lt_expansiveFactor
  have htend : Tendsto (fun n : ℕ ↦ (A.expansiveFactor⁻¹) ^ n • x) atTop (𝓝 (0 : E)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrinv_nonneg hrinv_lt).smul_const x
  have hnhds : A.ellipsoid ∈ 𝓝 (0 : E) :=
    A.isOpen_ellipsoid.mem_nhds A.zero_mem_ellipsoid
  obtain ⟨n, hn⟩ := (htend.eventually hnhds).exists
  have hmem : x ∈ (A.expansiveFactor ^ n) • A.ellipsoid := by
    refine ⟨(A.expansiveFactor⁻¹) ^ n • x, hn, ?_⟩
    dsimp only
    rw [← mul_smul, ← mul_pow, mul_inv_cancel₀ hrpos.ne', one_pow, one_smul]
  exact Set.mem_iUnion.mpr ⟨(n : ℤ), A.smul_pow_ellipsoid_subset_ball_nat n hmem⟩

/-- The intersection of all dilated balls `B_k` (`k : ℤ`) is `{0}`. -/
theorem ExpansiveDilation.iInter_ball_eq_singleton_zero (A : ExpansiveDilation E) :
    ⋂ k : ℤ, A.ball k = {0} := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [Set.mem_singleton_iff]
    by_contra hx0
    obtain ⟨C, hC⟩ := A.isBounded_ellipsoid.exists_norm_le
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hbound : ∀ n : ℕ, A.expansiveFactor ^ n * ‖x‖ ≤ C := by
      intro n
      have hxn : x ∈ A.ball (-(n : ℤ)) := Set.mem_iInter.mp hx (-(n : ℤ))
      rw [ExpansiveDilation.mem_ball_iff, neg_neg] at hxn
      have hsmul : (A.expansiveFactor ^ n) • ((A.toLinearEquiv ^ (n : ℤ)) x) ∈ A.ball (n : ℤ) :=
        A.smul_pow_ellipsoid_subset_ball_nat n ⟨_, hxn, rfl⟩
      rw [← map_smul, ExpansiveDilation.ball_def, Set.mem_image] at hsmul
      rcases hsmul with ⟨y, hy, hy_eq⟩
      have hmem_ell : (A.expansiveFactor ^ n) • x ∈ A.ellipsoid := by
        have hinj := (A.toLinearEquiv ^ (n : ℤ)).injective hy_eq
        rwa [← hinj]
      have hle := hC _ hmem_ell
      have hrnonneg : 0 ≤ A.expansiveFactor ^ n :=
        pow_nonneg (zero_lt_one.trans A.one_lt_expansiveFactor).le n
      rwa [norm_smul, Real.norm_of_nonneg hrnonneg] at hle
    have htend : Tendsto (fun n : ℕ ↦ A.expansiveFactor ^ n * ‖x‖) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt A.one_lt_expansiveFactor).atTop_mul_const hnorm_pos
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (C + 1)).exists
    linarith [hbound n]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.mem_iInter.mpr A.zero_mem_ball

/-- The union of all dilated annular shells `R_k` (`k : ℤ`) is `E \ {0}`. -/
theorem ExpansiveDilation.iUnion_shell_eq_compl_zero (A : ExpansiveDilation E) :
    ⋃ k : ℤ, A.shell k = ({0} : Set E)ᶜ := by
  ext x
  simp only [Set.mem_iUnion, ExpansiveDilation.mem_shell_iff, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, _, hnot⟩ rfl
    exact hnot (A.zero_mem_ball (k - 1))
  · intro hx0
    classical
    have huniv : x ∈ ⋃ k : ℤ, A.ball k := by rw [A.iUnion_ball_eq_univ]; trivial
    obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp huniv
    have hinter : x ∉ ⋂ k : ℤ, A.ball k := by
      rw [A.iInter_ball_eq_singleton_zero, Set.mem_singleton_iff]
      exact hx0
    rw [Set.mem_iInter, not_forall] at hinter
    obtain ⟨k₀, hk₀⟩ := hinter
    have hlt : k₀ < k₁ := by
      by_contra hle
      exact hk₀ (A.ball_mono (not_lt.mp hle) hk₁)
    let P : ℕ → Prop := fun n ↦ x ∈ A.ball (k₀ + (n : ℤ))
    have hexP : ∃ n : ℕ, P n := by
      refine ⟨(k₁ - k₀).toNat, ?_⟩
      dsimp [P]
      have hcast : ((k₁ - k₀).toNat : ℤ) = k₁ - k₀ := Int.toNat_of_nonneg (by omega)
      rw [hcast, add_sub_cancel]
      exact hk₁
    let n : ℕ := Nat.find hexP
    have hn : P n := Nat.find_spec hexP
    have hn0 : n ≠ 0 := by
      intro h0
      have : x ∈ A.ball k₀ := by simpa [P, h0] using hn
      exact hk₀ this
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hm : ¬ P m := Nat.find_min hexP (by omega)
    have hmsucc : P (m + 1) := by simpa [hm_eq] using hn
    refine ⟨k₀ + ((m + 1 : ℕ) : ℤ), hmsucc, ?_⟩
    have hsub : k₀ + ((m + 1 : ℕ) : ℤ) - 1 = k₀ + (m : ℤ) := by push_cast; ring
    rwa [hsub]

/-- Haar measure scaling of dilated balls: `μ(B_k) = |det A|^k μ(B_0)`. -/
theorem ExpansiveDilation.volume_ball (A : ExpansiveDilation E)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ (A.ball k) = ENNReal.ofReal (A.base ^ k) * μ A.ellipsoid := by
  have himg : (A.toLinearEquiv ^ k) '' A.ellipsoid =
      ((A.toLinearEquiv ^ k : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) '' A.ellipsoid := rfl
  rw [ExpansiveDilation.ball_def, himg,
    Measure.addHaar_image_linearMap μ ((A.toLinearEquiv ^ k : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) A.ellipsoid]
  congr 2
  have hdet : LinearMap.det ((A.toLinearEquiv ^ k : E ≃ₗ[ℝ] E) : E →ₗ[ℝ] E) =
      (LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E)) ^ k := by
    rw [← LinearEquiv.coe_det, map_zpow, Units.val_zpow_eq_zpow_val, LinearEquiv.coe_det]
  rw [hdet, abs_zpow, ExpansiveDilation.base_def]

/-! ### 3. Shell Index and Step Homogeneous Quasi-Norm (`thm:herz-step-quasinorm`) -/

private lemma ExpansiveDilation.exists_mem_shell_succ (A : ExpansiveDilation E) {x : E}
    (hx : x ≠ 0) : ∃ j : ℤ, x ∈ A.shell (j + 1) := by
  have hx' : x ∈ ({0} : Set E)ᶜ := by simpa using hx
  rw [← A.iUnion_shell_eq_compl_zero, Set.mem_iUnion] at hx'
  rcases hx' with ⟨k, hk⟩
  exact ⟨k - 1, by simpa using hk⟩

/-- The unique integer shell index `j(x)` satisfying `x ∈ R_{j(x) + 1}` for `x ≠ 0`, and `0` for
`x = 0`. -/
noncomputable def ExpansiveDilation.shellIndex (A : ExpansiveDilation E) (x : E) : ℤ := by
  classical
  exact if hx : x = 0 then 0 else Classical.choose (A.exists_mem_shell_succ hx)

@[simp, grind =]
theorem ExpansiveDilation.shellIndex_zero (A : ExpansiveDilation E) : A.shellIndex 0 = 0 := by
  classical
  unfold ExpansiveDilation.shellIndex
  split_ifs with h0
  · rfl
  · exact (h0 rfl).elim

/-- Every nonzero `x : E` belongs to the annular shell `R_{j(x) + 1}`. -/
theorem ExpansiveDilation.mem_shell_shellIndex_add_one {A : ExpansiveDilation E} {x : E}
    (hx : x ≠ 0) : x ∈ A.shell (A.shellIndex x + 1) := by
  classical
  have hdef : A.shellIndex x = Classical.choose (A.exists_mem_shell_succ hx) := by
    unfold ExpansiveDilation.shellIndex
    split_ifs with h0
    · exact (hx h0).elim
    · rfl
  rw [hdef]
  exact Classical.choose_spec (A.exists_mem_shell_succ hx)

/-- Uniqueness of the shell index: if `x ∈ R_k`, then `j(x) = k - 1`. -/
theorem ExpansiveDilation.shellIndex_eq_of_mem_shell {A : ExpansiveDilation E} {k : ℤ} {x : E}
    (hx : x ∈ A.shell k) : A.shellIndex x = k - 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx.2 (A.zero_mem_ball (k - 1))
  have hmem := A.mem_shell_shellIndex_add_one hx0
  have heq : A.shellIndex x + 1 = k := by
    by_contra hne
    exact Set.disjoint_left.mp (A.pairwiseDisjoint_shell hne) hmem hx
  omega

private lemma ExpansiveDilation.mem_ball_shellIndex_add_one {A : ExpansiveDilation E} {x : E}
    (hx : x ≠ 0) : x ∈ A.ball (A.shellIndex x + 1) :=
  (A.mem_shell_shellIndex_add_one hx).1

private lemma ExpansiveDilation.not_mem_ball_shellIndex {A : ExpansiveDilation E} {x : E}
    (hx : x ≠ 0) : x ∉ A.ball (A.shellIndex x) := by
  simpa using (A.mem_shell_shellIndex_add_one hx).2

/-- The step homogeneous quasi-norm `ρ_A(x) = |det A|^{j(x)}` for `x ≠ 0` and `ρ_A(0) = 0`. -/
noncomputable def ExpansiveDilation.quasiNorm (A : ExpansiveDilation E) (x : E) : ℝ := by
  classical
  exact if x = 0 then 0 else A.base ^ (A.shellIndex x)

theorem ExpansiveDilation.quasiNorm_def (A : ExpansiveDilation E) (x : E) :
    A.quasiNorm x = by classical exact if x = 0 then 0 else A.base ^ (A.shellIndex x) := by
  classical
  unfold ExpansiveDilation.quasiNorm
  rfl

private lemma ExpansiveDilation.quasiNorm_eq_zpow {A : ExpansiveDilation E} {x : E}
    (hx : x ≠ 0) : A.quasiNorm x = A.base ^ (A.shellIndex x) := by
  classical
  rw [ExpansiveDilation.quasiNorm_def]
  split_ifs with h0
  · exact (hx h0).elim
  · rfl

@[simp, grind =]
theorem ExpansiveDilation.quasiNorm_zero (A : ExpansiveDilation E) : A.quasiNorm 0 = 0 := by
  classical
  rw [ExpansiveDilation.quasiNorm_def]
  split_ifs with h0
  · rfl
  · exact (h0 rfl).elim

/-- The step homogeneous quasi-norm is strictly positive away from `0`. -/
theorem ExpansiveDilation.quasiNorm_pos {A : ExpansiveDilation E} {x : E} (hx : x ≠ 0) :
    0 < A.quasiNorm x := by
  rw [A.quasiNorm_eq_zpow hx]
  exact zpow_pos A.base_pos _

/-- The step homogeneous quasi-norm is everywhere non-negative. -/
theorem ExpansiveDilation.quasiNorm_nonneg (A : ExpansiveDilation E) (x : E) :
    0 ≤ A.quasiNorm x := by
  by_cases hx : x = 0
  · subst hx
    rw [A.quasiNorm_zero]
  · exact (A.quasiNorm_pos hx).le

@[simp, grind =]
theorem ExpansiveDilation.quasiNorm_eq_zero_iff {A : ExpansiveDilation E} {x : E} :
    A.quasiNorm x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (A.quasiNorm_pos hx).ne' h, fun h ↦ h ▸ A.quasiNorm_zero⟩

@[simp, grind =]
theorem ExpansiveDilation.quasiNorm_neg (A : ExpansiveDilation E) (x : E) :
    A.quasiNorm (-x) = A.quasiNorm x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hmem : -x ∈ A.shell (A.shellIndex x + 1) := by
      have hs := A.mem_shell_shellIndex_add_one hx
      refine ⟨A.ball_symmetric _ hs.1, fun hneg ↦ hs.2 ?_⟩
      simpa using A.ball_symmetric _ hneg
    have hidx : A.shellIndex (-x) = A.shellIndex x := by
      linarith [A.shellIndex_eq_of_mem_shell hmem]
    have hneg0 : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [A.quasiNorm_eq_zpow hneg0, A.quasiNorm_eq_zpow hx, hidx]

/-- On the shell `R_k`, the step homogeneous quasi-norm takes the constant value `|det A|^{k - 1}`.
-/
theorem ExpansiveDilation.quasiNorm_mem_shell {A : ExpansiveDilation E} {k : ℤ} {x : E}
    (hx : x ∈ A.shell k) : A.quasiNorm x = A.base ^ (k - 1) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx.2 (A.zero_mem_ball (k - 1))
  rw [A.quasiNorm_eq_zpow hx0, A.shellIndex_eq_of_mem_shell hx]

/-- Every point `x ∈ B_k` satisfies `ρ_A(x) ≤ |det A|^{k - 1}`. -/
theorem ExpansiveDilation.quasiNorm_le_of_mem_ball {A : ExpansiveDilation E} {k : ℤ} {x : E}
    (hx : x ∈ A.ball k) : A.quasiNorm x ≤ A.base ^ (k - 1) := by
  by_cases hx0 : x = 0
  · rw [hx0, A.quasiNorm_zero]
    exact zpow_nonneg A.base_nonneg _
  · have hnot : x ∉ A.ball (A.shellIndex x) := A.not_mem_ball_shellIndex hx0
    have hlt : A.shellIndex x < k := by
      by_contra hle
      exact hnot (A.ball_mono (not_lt.mp hle) hx)
    rw [A.quasiNorm_eq_zpow hx0]
    exact zpow_le_zpow_right₀ A.one_le_base (Int.le_sub_one_of_lt hlt)

/-- One-step homogeneity: `ρ_A(A x) = |det A| · ρ_A(x)`. -/
@[simp, grind =]
theorem ExpansiveDilation.quasiNorm_map_apply (A : ExpansiveDilation E) (x : E) :
    A.quasiNorm (A.toLinearEquiv x) = A.base * A.quasiNorm x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hmap_mem : ∀ m : ℤ, ∀ y : E, y ∈ A.ball m ↔ A.toLinearEquiv y ∈ A.ball (m + 1) := by
      intro m y
      rw [ExpansiveDilation.mem_ball_iff, ExpansiveDilation.mem_ball_iff]
      have hcomp : (A.toLinearEquiv ^ (-(m + 1))) (A.toLinearEquiv y) =
          (A.toLinearEquiv ^ (-m)) y := by
        rw [← mul_apply_eq_comp]
        congr 1
        rw [← zpow_add_one]
        congr 1
        ring
      rw [hcomp]
    have hshell : A.toLinearEquiv x ∈ A.shell (A.shellIndex x + 2) := by
      have hs := A.mem_shell_shellIndex_add_one hx
      refine ⟨?_, ?_⟩
      · have h1 := (hmap_mem (A.shellIndex x + 1) x).mp hs.1
        rwa [add_assoc, one_add_one_eq_two] at h1
      · intro h2
        have hsub : A.shellIndex x + 2 - 1 = A.shellIndex x + 1 := by ring
        rw [hsub] at h2
        have hmem0 : x ∈ A.ball (A.shellIndex x) := (hmap_mem (A.shellIndex x) x).mpr h2
        exact hs.2 (by simpa using hmem0)
    rw [ExpansiveDilation.quasiNorm_mem_shell hshell, A.quasiNorm_eq_zpow hx]
    have hsub : A.shellIndex x + 2 - 1 = A.shellIndex x + 1 := by ring
    rw [hsub, zpow_add_one₀ A.base_ne_zero, mul_comm]

/-- Quasi-triangle inequality: `ρ_A(x + y) ≤ |det A|^m (ρ_A(x) + ρ_A(y))`. -/
theorem ExpansiveDilation.quasiNorm_add_le (A : ExpansiveDilation E) (x y : E) :
    A.quasiNorm (x + y) ≤ A.base ^ A.doublingStep * (A.quasiNorm x + A.quasiNorm y) := by
  have hpow_ge_one : (1 : ℝ) ≤ A.base ^ A.doublingStep := one_le_pow₀ A.one_le_base
  by_cases hx : x = 0
  · subst hx
    rw [zero_add, A.quasiNorm_zero, zero_add]
    exact le_mul_of_one_le_left (A.quasiNorm_nonneg y) hpow_ge_one
  · by_cases hy : y = 0
    · subst hy
      rw [add_zero, A.quasiNorm_zero, add_zero]
      exact le_mul_of_one_le_left (A.quasiNorm_nonneg x) hpow_ge_one
    · set j : ℤ := max (A.shellIndex x) (A.shellIndex y)
      have hx_ball : x ∈ A.ball (j + 1) :=
        A.ball_mono (by omega) (A.mem_ball_shellIndex_add_one hx)
      have hy_ball : y ∈ A.ball (j + 1) :=
        A.ball_mono (by omega) (A.mem_ball_shellIndex_add_one hy)
      have hxy_ball : x + y ∈ A.ball (j + 1 + (A.doublingStep : ℤ)) :=
        A.ball_add_subset (j + 1) hx_ball hy_ball
      have hxy_le : A.quasiNorm (x + y) ≤ A.base ^ (j + (A.doublingStep : ℤ)) := by
        have h := A.quasiNorm_le_of_mem_ball hxy_ball
        have hsub : j + 1 + (A.doublingStep : ℤ) - 1 = j + (A.doublingStep : ℤ) := by ring
        rwa [hsub] at h
      have hmax_le : A.base ^ j ≤ A.quasiNorm x + A.quasiNorm y := by
        rw [A.quasiNorm_eq_zpow hx, A.quasiNorm_eq_zpow hy]
        rcases le_total (A.shellIndex x) (A.shellIndex y) with hle | hle
        · have hj : j = A.shellIndex y := max_eq_right hle
          rw [hj]
          exact le_add_of_nonneg_left (zpow_nonneg A.base_nonneg _)
        · have hj : j = A.shellIndex x := max_eq_left hle
          rw [hj]
          exact le_add_of_nonneg_right (zpow_nonneg A.base_nonneg _)
      calc
        A.quasiNorm (x + y) ≤ A.base ^ (j + (A.doublingStep : ℤ)) := hxy_le
        _ = A.base ^ A.doublingStep * A.base ^ j := by
          rw [zpow_add₀ A.base_ne_zero, zpow_natCast, mul_comm]
        _ ≤ A.base ^ A.doublingStep * (A.quasiNorm x + A.quasiNorm y) :=
          mul_le_mul_of_nonneg_left hmax_le (pow_nonneg A.base_nonneg _)

/-- Reverse quasi-triangle lower bound for well-separated scales `j ≤ k - m - 1`. -/
theorem ExpansiveDilation.quasiNorm_sub_ge (A : ExpansiveDilation E) {k j : ℤ}
    (hjk : j ≤ k - (A.doublingStep : ℤ) - 1) {x y : E}
    (hx : x ∈ A.shell k) (hy : y ∈ A.ball j) :
    A.base ^ (-(A.doublingStep : ℤ)) * (1 - 1 / A.base) * A.quasiNorm x ≤
      A.quasiNorm (x - y) := by
  let m : ℤ := (A.doublingStep : ℤ)
  have htri : A.quasiNorm x ≤ A.base ^ A.doublingStep * (A.quasiNorm (x - y) + A.quasiNorm y) := by
    simpa [sub_add_cancel] using A.quasiNorm_add_le (x - y) y
  have hm_pos : 0 < A.base ^ (-m) := zpow_pos A.base_pos _
  have hmul : A.base ^ (-m) * A.quasiNorm x ≤ A.quasiNorm (x - y) + A.quasiNorm y := by
    have h1 := mul_le_mul_of_nonneg_left htri hm_pos.le
    have hcancel : A.base ^ (-m) * A.base ^ A.doublingStep = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ A.base_ne_zero, neg_add_cancel, zpow_zero]
    rwa [← mul_assoc, hcancel, one_mul] at h1
  have hy_le : A.quasiNorm y ≤ A.base ^ (k - m - 2) :=
    (A.quasiNorm_le_of_mem_ball hy).trans (zpow_le_zpow_right₀ A.one_le_base (by omega))
  have hx_eq : A.quasiNorm x = A.base ^ (k - 1) := A.quasiNorm_mem_shell hx
  rw [hx_eq] at hmul
  have hident :
      A.base ^ (-m) * (1 - 1 / A.base) * A.base ^ (k - 1) =
        A.base ^ (-m) * A.base ^ (k - 1) - A.base ^ (k - m - 2) := by
    have hsplit : A.base ^ (k - m - 2) = A.base ^ (-m) * (A.base ^ (k - 1) * A.base⁻¹) := by
      have hk : k - m - 2 = -m + (k - 1 + (-1)) := by ring
      rw [hk, zpow_add₀ A.base_ne_zero, zpow_add₀ A.base_ne_zero, zpow_neg_one]
    rw [hsplit, one_div]
    ring
  rw [hx_eq, hident]
  linarith

end Basic

/-! ### 4. Diagonal Expansive Dilations on Euclidean Space (`ex:herz-diagonal-dilation`) -/

section Diagonal

private lemma diagonal_toEuclideanLin_apply {d : ℕ} (v : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Matrix.diagonal v).toEuclideanLin x i = v i * x i := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec_diagonal]

private noncomputable def diagonalLinearEquiv {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.ofLinearMap
    (Matrix.diagonal lam).toEuclideanLin
    (Matrix.diagonal (fun i ↦ (lam i)⁻¹)).toEuclideanLin
    (by
      ext x i
      have hne : lam i ≠ 0 := abs_pos.mp (zero_lt_one.trans (hlam i))
      simp [diagonal_toEuclideanLin_apply, mul_inv_cancel_left₀ hne])
    (by
      ext x i
      have hne : lam i ≠ 0 := abs_pos.mp (zero_lt_one.trans (hlam i))
      simp [diagonal_toEuclideanLin_apply, inv_mul_cancel_left₀ hne])

private lemma diagonalLinearEquiv_symm_apply {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 1 < |lam i|)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (diagonalLinearEquiv lam hlam).symm x i = (lam i)⁻¹ * x i := by
  simp [diagonalLinearEquiv, diagonal_toEuclideanLin_apply]

private lemma diagonalLinearEquiv_pow_symm_apply {d : ℕ} (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((diagonalLinearEquiv lam hlam) ^ m).symm x i = ((lam i)⁻¹) ^ m * x i := by
  induction m generalizing x with
  | zero =>
    simp [pow_zero]
    rfl
  | succ m ih =>
    have hpow : (diagonalLinearEquiv lam hlam) ^ (m + 1) =
        (diagonalLinearEquiv lam hlam) ^ m * diagonalLinearEquiv lam hlam := pow_succ _ m
    rw [hpow]
    change (diagonalLinearEquiv lam hlam).symm (((diagonalLinearEquiv lam hlam) ^ m).symm x) i = _
    rw [diagonalLinearEquiv_symm_apply, ih, pow_succ', mul_assoc]

private noncomputable def diagonalInfFactor {d : ℕ} [NeZero d] (lam : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |lam i|)

private lemma one_lt_diagonalInfFactor {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) : 1 < diagonalInfFactor lam :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlam i

private lemma diagonalInfFactor_le {d : ℕ} [NeZero d] (lam : Fin d → ℝ) (i : Fin d) :
    diagonalInfFactor lam ≤ |lam i| :=
  Finset.inf'_le _ (Finset.mem_univ i)

private noncomputable def diagonalDoublingStep {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) : ℕ := by
  classical
  have hr := one_lt_diagonalInfFactor lam hlam
  have hex : ∃ m : ℕ, 1 ≤ m ∧ 2 ≤ (diagonalInfFactor lam) ^ m := by
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr) 2).exists
    exact ⟨n + 1, Nat.le_add_left 1 n, hn.trans (pow_le_pow_right₀ hr.le (Nat.le_succ n))⟩
  exact Nat.find hex

private lemma diagonalDoublingStep_spec {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) :
    1 ≤ diagonalDoublingStep lam hlam ∧
      2 ≤ (diagonalInfFactor lam) ^ diagonalDoublingStep lam hlam := by
  classical
  exact Nat.find_spec (p := fun m ↦ 1 ≤ m ∧ 2 ≤ (diagonalInfFactor lam) ^ m) _

/-- A diagonal expansive dilation on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) with eigenvalues
`lam : Fin d → ℝ` satisfying `1 < |lam i|` for all `i`, using the Euclidean unit ball as the
canonical ellipsoid and `min_i |lam i|` as the radial expansion factor. -/
noncomputable def ExpansiveDilation.ofDiagonal {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) : ExpansiveDilation (EuclideanSpace ℝ (Fin d)) where
  toLinearEquiv := diagonalLinearEquiv lam hlam
  ellipsoid := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  expansiveFactor := diagonalInfFactor lam
  doublingStep := diagonalDoublingStep lam hlam
  isOpen_ellipsoid := Metric.isOpen_ball
  isBounded_ellipsoid := Metric.isBounded_ball
  zero_mem_ellipsoid := Metric.mem_ball_self zero_lt_one
  ellipsoid_symmetric _ hx := by simpa [Metric.mem_ball, dist_zero_right] using hx
  ellipsoid_convex := convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1
  one_lt_expansiveFactor := one_lt_diagonalInfFactor lam hlam
  ellipsoid_subset_smul := by
    intro x hx
    have hr := one_lt_diagonalInfFactor lam hlam
    have hrpos : 0 < diagonalInfFactor lam := zero_lt_one.trans hr
    refine ⟨(diagonalInfFactor lam)⁻¹ • x, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
      rw [Metric.mem_ball, dist_zero_right] at hx
      calc
        (diagonalInfFactor lam)⁻¹ * ‖x‖ ≤ 1 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr.le) (norm_nonneg x)
        _ = ‖x‖ := one_mul _
        _ < 1 := hx
    · dsimp only
      rw [← mul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  smul_ellipsoid_subset_image := by
    rintro _ ⟨x, hx, rfl⟩
    have hrpos : 0 < diagonalInfFactor lam :=
      zero_lt_one.trans (one_lt_diagonalInfFactor lam hlam)
    refine ⟨(diagonalLinearEquiv lam hlam).symm (diagonalInfFactor lam • x), ?_,
      LinearEquiv.apply_symm_apply _ _⟩
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hsq : ‖(diagonalLinearEquiv lam hlam).symm (diagonalInfFactor lam • x)‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [diagonalLinearEquiv_symm_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hrpos]
      have hli_pos : 0 < |lam i| := zero_lt_one.trans (hlam i)
      have hcoord : |lam i|⁻¹ * (diagonalInfFactor lam * |x i|) ≤ |x i| := by
        calc
          |lam i|⁻¹ * (diagonalInfFactor lam * |x i|)
              = (diagonalInfFactor lam / |lam i|) * |x i| := by ring
          _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right
                ((div_le_one hli_pos).mpr (diagonalInfFactor_le lam i)) (abs_nonneg _)
          _ = |x i| := one_mul _
      have hnonneg : 0 ≤ |lam i|⁻¹ * (diagonalInfFactor lam * |x i|) := by positivity
      exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hcoord
    nlinarith [norm_nonneg ((diagonalLinearEquiv lam hlam).symm (diagonalInfFactor lam • x)),
      norm_nonneg x]
  one_le_doublingStep := (diagonalDoublingStep_spec lam hlam).1
  add_ellipsoid_subset_iterate := by
    intro x y hx hy
    let m : ℕ := diagonalDoublingStep lam hlam
    let r : ℝ := diagonalInfFactor lam
    have hr : 1 < r := one_lt_diagonalInfFactor lam hlam
    have hrpos : 0 < r := zero_lt_one.trans hr
    have h2 : 2 ≤ r ^ m := (diagonalDoublingStep_spec lam hlam).2
    refine ⟨((diagonalLinearEquiv lam hlam) ^ m).symm (x + y), ?_, LinearEquiv.apply_symm_apply _ _⟩
    rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
    have hsq : ‖((diagonalLinearEquiv lam hlam) ^ m).symm (x + y)‖ ^ 2 ≤
        ((r⁻¹) ^ m * ‖x + y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [diagonalLinearEquiv_pow_symm_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_pow, abs_inv]
      have hpow_le : (|lam i|⁻¹) ^ m ≤ (r⁻¹) ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _))
          (inv_anti₀ hrpos (diagonalInfFactor_le lam i)) m
      have hcoord : (|lam i|⁻¹) ^ m * |(x + y) i| ≤ (r⁻¹) ^ m * |(x + y) i| :=
        mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      have hnonneg : 0 ≤ (|lam i|⁻¹) ^ m * |(x + y) i| := by positivity
      have hrhs_nonneg : 0 ≤ (r⁻¹) ^ m * |(x + y) i| := by positivity
      calc
        ((|lam i|⁻¹) ^ m * |(x + y) i|) ^ 2 ≤ ((r⁻¹) ^ m * |(x + y) i|) ^ 2 :=
          sq_le_sq' (by linarith) hcoord
        _ = ((r⁻¹) ^ m) ^ 2 * |(x + y) i| ^ 2 := by ring
    have hxy : ‖x + y‖ < 2 := by
      calc
        ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
        _ < 1 + 1 := add_lt_add hx hy
        _ = 2 := one_add_one_eq_two
    have hnonneg_lhs : 0 ≤ ‖((diagonalLinearEquiv lam hlam) ^ m).symm (x + y)‖ := norm_nonneg _
    have hnonneg_rhs : 0 ≤ (r⁻¹) ^ m * ‖x + y‖ := by positivity
    have hnorm_le : ‖((diagonalLinearEquiv lam hlam) ^ m).symm (x + y)‖ ≤ (r⁻¹) ^ m * ‖x + y‖ := by
      nlinarith
    calc
      ‖((diagonalLinearEquiv lam hlam) ^ m).symm (x + y)‖
          ≤ (r⁻¹) ^ m * ‖x + y‖ := hnorm_le
      _ < (r⁻¹) ^ m * 2 :=
        mul_lt_mul_of_pos_left hxy (pow_pos (inv_pos.mpr hrpos) m)
      _ ≤ (r⁻¹) ^ m * r ^ m :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.mpr hrpos.le) m)
      _ = (r⁻¹ * r) ^ m := by rw [← mul_pow]
      _ = 1 := by rw [inv_mul_cancel₀ hrpos.ne', one_pow]
  one_lt_abs_det := by
    have hdet : LinearMap.det ((diagonalLinearEquiv lam hlam :
        EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
        ∏ i : Fin d, lam i := by
      change LinearMap.det (Matrix.diagonal lam).toEuclideanLin = ∏ i : Fin d, lam i
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal]
    rw [hdet, Finset.abs_prod]
    have hr := one_lt_diagonalInfFactor lam hlam
    have hpow_le : (diagonalInfFactor lam) ^ (Finset.univ : Finset (Fin d)).card ≤
        ∏ i : Fin d, |lam i| := by
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.card_insert_of_notMem hi, pow_succ', Finset.prod_insert hi]
        exact mul_le_mul (diagonalInfFactor_le lam i) ih
          (pow_nonneg (zero_lt_one.trans hr).le _) (abs_nonneg _)
    rw [Finset.card_fin] at hpow_le
    exact (one_lt_pow₀ hr (NeZero.ne d)).trans_le hpow_le

@[simp, grind =]
theorem ExpansiveDilation.ofDiagonal_ellipsoid {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) :
    (ofDiagonal lam hlam).ellipsoid = Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  unfold ExpansiveDilation.ofDiagonal
  rfl

@[simp, grind =]
theorem ExpansiveDilation.ofDiagonal_expansiveFactor {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) :
    (ofDiagonal lam hlam).expansiveFactor =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |lam i|) := by
  unfold ExpansiveDilation.ofDiagonal
  rfl

/-- The determinant base of a diagonal expansive dilation is `∏ i, |lam i|`. -/
@[simp, grind =]
theorem ExpansiveDilation.ofDiagonal_base {d : ℕ} [NeZero d] (lam : Fin d → ℝ)
    (hlam : ∀ i, 1 < |lam i|) :
    (ofDiagonal lam hlam).base = ∏ i : Fin d, |lam i| := by
  rw [ExpansiveDilation.base_def]
  have hdet : LinearMap.det (((ofDiagonal lam hlam).toLinearEquiv :
      EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∏ i : Fin d, lam i := by
    unfold ExpansiveDilation.ofDiagonal
    change LinearMap.det (Matrix.diagonal lam).toEuclideanLin = ∏ i : Fin d, lam i
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_diagonal]
  rw [hdet, Finset.abs_prod]

end Diagonal

end MeasureTheory
