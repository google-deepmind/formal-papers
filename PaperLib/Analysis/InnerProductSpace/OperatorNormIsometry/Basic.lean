module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Maximal Partial Isometries, Halmos Problem 107, and the Russo–Dye Theorem

This module develops the operator-theoretic foundations for surjective operator-norm isometries
and unitarily invariant norm preservers on the algebra `H →L[ℂ] H` of bounded linear operators on
a complex Hilbert space `H`:

1. **Maximal partial isometries** (`ContinuousLinearMap.IsMaximalPartialIsometry`): an operator
   `u : H →L[ℂ] H` satisfying `u† ∘L u = 1 ∨ u ∘L u† = 1`, i.e., an isometry or co-isometry.
   Every maximal partial isometry is a partial isometry, and the class is closed under adjoints
   and contains every unitary operator (`LinearIsometryEquiv`). Concrete positive and negative
   witnesses are supplied on `lp (fun _ : ℕ ↦ ℂ) 2` (the unilateral shift) and
   `EuclideanSpace ℂ (Fin 2)` (a rank-one orthogonal projection).
2. **Halmos Problem 107**
   (`ContinuousLinearMap.mem_extremePoints_closedBall_iff_isMaximalPartialIsometry`):
   the extreme points of the closed operator-norm unit ball `Metric.closedBall (0 : H →L[ℂ] H) 1`
   are precisely the maximal partial isometries.
3. **Russo–Dye theorem** (`ContinuousLinearMap.mem_closure_convexHull_unitary_of_norm_lt_one`,
   `ContinuousLinearMap.closedBall_subset_closure_convexHull_unitary`): via the Potapov–Harris
   Möbius unitary transform `ζ ↦ -T + √(1 - T T†) (ζ (1 - ζ T†)⁻¹) √(1 - T† T)` averaged over
   roots of unity, every strict contraction—and hence every contraction in the closed unit
   ball—lies in the operator-norm closure of the real convex hull of the unitary operators on `H`.
4. **Operator-norm contractivity and isometry from unitaries**
   (`ContinuousLinearMap.opNorm_le_of_maps_unitary_to_closedBall`,
   `ContinuousLinearMap.opNorm_eq_of_maps_unitary_to_closedBall`,
   `ContinuousLinearMap.opNorm_eq_of_maps_maximalPartialIsometry`): any continuous `ℝ`-linear map
   sending unitaries into the closed unit ball is a contraction for the operator norm, so any
   bicontinuous `ℝ`-linear bijection preserving unitaries (or maximal partial isometries) is an
   operator-norm isometry.

## Main declarations

* `ContinuousLinearMap.IsMaximalPartialIsometry`,
  `ContinuousLinearMap.isMaximalPartialIsometry_def`,
  `ContinuousLinearMap.isMaximalPartialIsometry_iff`: definition and defining equivalences for
  maximal partial isometries on a complex Hilbert space.
* `ContinuousLinearMap.IsMaximalPartialIsometry.isPartialIsometry`,
  `ContinuousLinearMap.IsMaximalPartialIsometry.adjoint`,
  `ContinuousLinearMap.isMaximalPartialIsometry_adjoint_iff`,
  `ContinuousLinearMap.IsMaximalPartialIsometry.norm_le_one`,
  `ContinuousLinearMap.IsMaximalPartialIsometry.norm_eq_one`,
  `ContinuousLinearMap.isMaximalPartialIsometry_of_mem_unitary`,
  `ContinuousLinearMap.isMaximalPartialIsometry_of_linearIsometryEquiv`: core API.
* `ContinuousLinearMap.unilateralShift`,
  `ContinuousLinearMap.isMaximalPartialIsometry_unilateralShift`,
  `ContinuousLinearMap.not_isMaximalPartialIsometry_rankOne_finTwo`: positive and negative
  witnesses.
* `ContinuousLinearMap.mem_extremePoints_closedBall_iff_isMaximalPartialIsometry`:
  Halmos Problem 107 characterizing the extreme points of `Metric.closedBall (0 : H →L[ℂ] H) 1`.
* `ContinuousLinearMap.mem_closure_convexHull_unitary_of_norm_lt_one`,
  `ContinuousLinearMap.closedBall_subset_closure_convexHull_unitary`,
  `ContinuousLinearMap.closure_convexHull_unitary_eq_closedBall`:
  the Russo–Dye theorem for `H →L[ℂ] H`.
* `ContinuousLinearMap.opNorm_le_of_maps_unitary_to_closedBall`,
  `ContinuousLinearMap.opNorm_eq_of_maps_unitary_to_closedBall`,
  `ContinuousLinearMap.opNorm_eq_of_maps_maximalPartialIsometry`:
  operator-norm preservation from mapping unitaries or maximal partial isometries.

## References

* P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Springer (1982), Problem 107.
* B. Russo and H. A. Dye, *A note on unitary operators in C*-algebras*, Duke Math. J. 33 (1966),
  413–416.
* L. A. Harris, *Banach algebras with involution and Möbius transformations*, J. Funct. Anal.
  11 (1972), 1–16.
* Jor-Ting Chan, Chi-Kwong Li, *Unitarily invariant Norms on Operators*, arXiv:2112.13656 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace ComplexConjugate Topology
open Filter Metric Set
open InnerProductSpace (rankOne rankOne_apply)

namespace ContinuousLinearMap

/-! ### Maximal Partial Isometries -/

section MaximalPartialIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `u : H →L[ℂ] H` on a complex Hilbert space is a **maximal partial isometry**
if it is either an isometry (`u† ∘L u = 1`) or a co-isometry (`u ∘L u† = 1`). -/
def IsMaximalPartialIsometry (u : H →L[ℂ] H) : Prop :=
  u† ∘L u = 1 ∨ u ∘L u† = 1

/-- Definitional equation for `ContinuousLinearMap.IsMaximalPartialIsometry`. -/
theorem isMaximalPartialIsometry_def (u : H →L[ℂ] H) :
    u.IsMaximalPartialIsometry = (u† ∘L u = 1 ∨ u ∘L u† = 1) := by
  rfl

/-- Characterization of `ContinuousLinearMap.IsMaximalPartialIsometry`. -/
@[simp, grind =]
theorem isMaximalPartialIsometry_iff {u : H →L[ℂ] H} :
    u.IsMaximalPartialIsometry ↔ u† ∘L u = 1 ∨ u ∘L u† = 1 := by
  rfl

/-- Every maximal partial isometry is a partial isometry (`u ∘L u† ∘L u = u`). -/
theorem IsMaximalPartialIsometry.isPartialIsometry {u : H →L[ℂ] H}
    (hu : u.IsMaximalPartialIsometry) : u.IsPartialIsometry := by
  rw [isPartialIsometry_iff]
  rcases hu with h | h
  · rw [h, one_def, comp_id]
  · rw [← comp_assoc, h, one_def, id_comp]

/-- The adjoint of a maximal partial isometry is a maximal partial isometry. -/
theorem IsMaximalPartialIsometry.adjoint {u : H →L[ℂ] H}
    (hu : u.IsMaximalPartialIsometry) : (u†).IsMaximalPartialIsometry := by
  rcases hu with h | h
  · exact Or.inr (by rwa [adjoint_adjoint])
  · exact Or.inl (by rwa [adjoint_adjoint])

/-- A bounded operator is a maximal partial isometry iff its adjoint is. -/
theorem isMaximalPartialIsometry_adjoint_iff {u : H →L[ℂ] H} :
    (u†).IsMaximalPartialIsometry ↔ u.IsMaximalPartialIsometry :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using h.adjoint, IsMaximalPartialIsometry.adjoint⟩

/-- Every maximal partial isometry has operator norm at most `1`. -/
theorem IsMaximalPartialIsometry.norm_le_one {u : H →L[ℂ] H}
    (hu : u.IsMaximalPartialIsometry) : ‖u‖ ≤ 1 := by
  rcases hu with h | h
  · rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint u,
      ← self_comp_adjoint_le_one_iff, adjoint_adjoint, h]
  · rw [← self_comp_adjoint_le_one_iff, h]

/-- On a nontrivial complex Hilbert space, every maximal partial isometry has operator norm `1`. -/
theorem IsMaximalPartialIsometry.norm_eq_one [Nontrivial H] {u : H →L[ℂ] H}
    (hu : u.IsMaximalPartialIsometry) : ‖u‖ = 1 := by
  refine le_antisymm hu.norm_le_one ?_
  have h1 : (1 : ℝ) ≤ ‖u‖ * ‖u‖ := by
    rcases hu with h | h
    · calc (1 : ℝ) = ‖(1 : H →L[ℂ] H)‖ := norm_one.symm
        _ = ‖u† ∘L u‖ := by rw [h]
        _ ≤ ‖u†‖ * ‖u‖ := opNorm_comp_le _ _
        _ = ‖u‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
    · calc (1 : ℝ) = ‖(1 : H →L[ℂ] H)‖ := norm_one.symm
        _ = ‖u ∘L u†‖ := by rw [h]
        _ ≤ ‖u‖ * ‖u†‖ := opNorm_comp_le _ _
        _ = ‖u‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
  nlinarith [norm_nonneg u]

/-- Every unitary operator is a maximal partial isometry. -/
theorem isMaximalPartialIsometry_of_mem_unitary {u : H →L[ℂ] H}
    (hu : u ∈ unitary (H →L[ℂ] H)) : u.IsMaximalPartialIsometry :=
  Or.inl (by simpa only [star_eq_adjoint, mul_def] using hu.1)

/-- Every unitary equivalence (`H ≃ₗᵢ[ℂ] H`) defines a maximal partial isometry. -/
theorem isMaximalPartialIsometry_of_linearIsometryEquiv (U : H ≃ₗᵢ[ℂ] H) :
    (U : H →L[ℂ] H).IsMaximalPartialIsometry := by
  left
  ext x
  simp [LinearIsometryEquiv.adjoint_eq_symm]

end MaximalPartialIsometry

/-! ### Positive and Negative Witnesses for `IsMaximalPartialIsometry` -/

section Witnesses

/-- The unilateral right shift `S` on `ℓ²(ℕ, ℂ)`, acting by `(S x) 0 = 0` and
`(S x) (n + 1) = x n`. -/
noncomputable def unilateralShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  have hg : {n : ℕ | 1 ≤ n}.InjOn (fun n : ℕ ↦ n - 1) := fun _ hm _ hn h ↦ tsub_inj_left hm hn h
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨{n : ℕ | 1 ≤ n}.indicator (x ∘ fun n ↦ n - 1),
        (lp.memℓp x).indicator_comp hg⟩
      map_add' := fun x y ↦ by
        ext n
        change {n : ℕ | 1 ≤ n}.indicator ((x + y : lp (fun _ : ℕ ↦ ℂ) 2) ∘ fun n ↦ n - 1) n =
          {n : ℕ | 1 ≤ n}.indicator (x ∘ fun n ↦ n - 1) n +
            {n : ℕ | 1 ≤ n}.indicator (y ∘ fun n ↦ n - 1) n
        by_cases hn : 1 ≤ n
        · simp [hn]
        · simp [hn]
      map_smul' := fun c x ↦ by
        ext n
        change {n : ℕ | 1 ≤ n}.indicator ((c • x : lp (fun _ : ℕ ↦ ℂ) 2) ∘ fun n ↦ n - 1) n =
          c • {n : ℕ | 1 ≤ n}.indicator (x ∘ fun n ↦ n - 1) n
        by_cases hn : 1 ≤ n
        · simp [hn]
        · simp [hn] }
    1
    (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp hg fun _ ↦ rfl)

/-- Definitional equation for `ContinuousLinearMap.unilateralShift`. -/
theorem unilateralShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralShift x n = {k : ℕ | 1 ≤ k}.indicator (x ∘ fun k ↦ k - 1) n := by
  rfl

/-- Evaluation of `unilateralShift` at coordinate `0`. -/
@[simp, grind =]
theorem unilateralShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralShift x 0 = 0 := by
  simp [unilateralShift_def]

/-- Evaluation of `unilateralShift` at coordinate `n + 1`. -/
@[simp, grind =]
theorem unilateralShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralShift x (n + 1) = x n := by
  simp [unilateralShift_def]

/-- Positive witness: the unilateral right shift `S` on `ℓ²(ℕ, ℂ)` is a non-unitary maximal
partial isometry (`S† ∘L S = 1` and `S ∘L S† ≠ 1`). -/
theorem isMaximalPartialIsometry_unilateralShift :
    unilateralShift.IsMaximalPartialIsometry ∧
      unilateralShift† ∘L unilateralShift = 1 ∧
      unilateralShift ∘L unilateralShift† ≠ 1 := by
  have hiso : unilateralShift† ∘L unilateralShift = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, one_def, id_apply, adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hsum := lp.summable_inner (𝕜 := ℂ) (unilateralShift y) (unilateralShift x)
    rw [← hsum.sum_add_tsum_nat_add 1]
    simp [unilateralShift_apply_zero, unilateralShift_apply_succ]
  have hne : unilateralShift ∘L unilateralShift† ≠ 1 := by
    intro h
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f 0)
      (DFunLike.congr_fun h e₀)
    simp only [comp_apply, unilateralShift_apply_zero, one_def, id_apply, e₀,
      lp.single_apply_self] at h0
    exact zero_ne_one h0
  exact ⟨Or.inl hiso, hiso, hne⟩

/-- Negative witness: on `EuclideanSpace ℂ (Fin 2)`, the rank-one orthogonal projection onto the
first coordinate vector is a partial isometry that is not a maximal partial isometry. -/
theorem not_isMaximalPartialIsometry_rankOne_finTwo :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let P : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := rankOne ℂ e₀ e₀
    P.IsPartialIsometry ∧ ¬ P.IsMaximalPartialIsometry := by
  intro e₀ P
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hinner01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hPadj : P† = P := by
    refine ((eq_adjoint_iff P P).mpr fun x y ↦ ?_).symm
    simp only [P, rankOne_apply, inner_smul_left, inner_smul_right]
    rw [← inner_conj_symm x e₀, ← inner_conj_symm e₀ y]
    ring
  have hPP : P ∘L P = P := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [P, rankOne_apply, he₀]
  have hP_ne_one : P ≠ 1 := by
    intro h
    have h1 := DFunLike.congr_fun h e₁
    simp only [P, rankOne_apply, hinner01, zero_smul, one_def, id_apply] at h1
    have hnorm := congrArg norm h1
    rw [norm_zero, he₁] at hnorm
    exact zero_ne_one hnorm
  refine ⟨by rw [isPartialIsometry_iff, hPadj, hPP, hPP], ?_⟩
  rw [isMaximalPartialIsometry_iff, hPadj, hPP]
  exact fun h ↦ h.elim hP_ne_one hP_ne_one

end Witnesses

/-! ### Halmos Problem 107: Extreme Points of the Closed Unit Ball -/

section Halmos107

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `u` satisfying `u† ∘L u = 1` (an isometry) is an extreme point of the closed
operator-norm unit ball `Metric.closedBall (0 : H →L[ℂ] H) 1`. -/
private lemma mem_extremePoints_closedBall_of_adjoint_comp_self_eq_one {u : H →L[ℂ] H}
    (hu : u† ∘L u = 1) :
    u ∈ extremePoints ℝ (Metric.closedBall (0 : H →L[ℂ] H) 1) := by
  have hu_norm : ∀ x : H, ‖u x‖ = ‖x‖ := fun x ↦ by
    have hsq : ‖u x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪u x, u x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← adjoint_inner_right, ← comp_apply, hu, one_def, id_apply]
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
      exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [mem_extremePoints_iff_left]
  refine ⟨mem_closedBall_zero_iff.mpr
      (IsMaximalPartialIsometry.norm_le_one (Or.inl hu)),
    fun a ha b hb ⟨t, s, ht, hs, hts, hmix⟩ ↦ ?_⟩
  rw [mem_closedBall_zero_iff] at ha hb
  ext x
  have hax : ‖a x‖ ≤ ‖x‖ := by simpa using a.le_of_opNorm_le ha x
  have hbx : ‖b x‖ ≤ ‖x‖ := by simpa using b.le_of_opNorm_le hb x
  have hux : ‖u x‖ = ‖x‖ := hu_norm x
  have hlin : t • a x + s • b x = u x := by
    have := DFunLike.congr_fun hmix x
    simpa only [add_apply, smul_apply] using this
  have hre_a : RCLike.re ⟪u x, a x⟫_ℂ ≤ ‖x‖ ^ 2 := by
    calc RCLike.re ⟪u x, a x⟫_ℂ ≤ ‖⟪u x, a x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u x‖ * ‖a x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by rw [hux]; gcongr
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  have hre_b : RCLike.re ⟪u x, b x⟫_ℂ ≤ ‖x‖ ^ 2 := by
    calc RCLike.re ⟪u x, b x⟫_ℂ ≤ ‖⟪u x, b x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u x‖ * ‖b x‖ := norm_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by rw [hux]; gcongr
      _ = ‖x‖ ^ 2 := (sq ‖x‖).symm
  have hre_sum : t * RCLike.re ⟪u x, a x⟫_ℂ + s * RCLike.re ⟪u x, b x⟫_ℂ = ‖x‖ ^ 2 := by
    have h1 : RCLike.re ⟪u x, t • a x + s • b x⟫_ℂ = ‖u x‖ ^ 2 := by
      rw [hlin, inner_self_eq_norm_sq]
    have ht_smul : t • a x = (t : ℂ) • a x := rfl
    have hs_smul : s • b x = (s : ℂ) • b x := rfl
    rw [inner_add_right, map_add, ht_smul, hs_smul, inner_smul_right, inner_smul_right] at h1
    simpa [hux, Complex.mul_re] using h1
  have hre_a_eq : RCLike.re ⟪u x, a x⟫_ℂ = ‖x‖ ^ 2 := by
    nlinarith
  have hdiff : ‖a x - u x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_re_symm (a x) (u x), hre_a_eq, hux]
    have hsq : ‖a x‖ ^ 2 ≤ ‖x‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hax
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hdiff (sq_nonneg _))))

/-- Every maximal partial isometry is an extreme point of the closed operator-norm unit ball. -/
private lemma IsMaximalPartialIsometry.mem_extremePoints_closedBall {u : H →L[ℂ] H}
    (hu : u.IsMaximalPartialIsometry) :
    u ∈ extremePoints ℝ (Metric.closedBall (0 : H →L[ℂ] H) 1) := by
  rcases hu with h | h
  · exact mem_extremePoints_closedBall_of_adjoint_comp_self_eq_one h
  · have hadj : u† ∈ extremePoints ℝ (Metric.closedBall (0 : H →L[ℂ] H) 1) :=
      mem_extremePoints_closedBall_of_adjoint_comp_self_eq_one (by rwa [adjoint_adjoint])
    rw [mem_extremePoints_iff_left] at hadj ⊢
    refine ⟨mem_closedBall_zero_iff.mpr
        (IsMaximalPartialIsometry.norm_le_one (Or.inr h)),
      fun a ha b hb ⟨t, s, ht, hs, hts, hmix⟩ ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at ha hb
    have hmix_adj : t • a† + s • b† = u† := by
      have := congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)) hmix
      have ht_smul : ContinuousLinearMap.adjoint (t • a) = t • a† := by
        change ContinuousLinearMap.adjoint ((t : ℂ) • a) = (t : ℂ) • a†
        rw [map_smulₛₗ, Complex.conj_ofReal]
      have hs_smul : ContinuousLinearMap.adjoint (s • b) = s • b† := by
        change ContinuousLinearMap.adjoint ((s : ℂ) • b) = (s : ℂ) • b†
        rw [map_smulₛₗ, Complex.conj_ofReal]
      rwa [map_add, ht_smul, hs_smul] at this
    have ha_adj : a† = u† := hadj.2 (a†) (by simpa [mem_closedBall_zero_iff] using ha)
      (b†) (by simpa [mem_closedBall_zero_iff] using hb) ⟨t, s, ht, hs, hts, hmix_adj⟩
    simpa only [adjoint_adjoint] using
      congrArg (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)) ha_adj

/-- **Halmos Problem 107.** The extreme points of the closed operator-norm unit ball in `H →L[ℂ] H`
are precisely the maximal partial isometries (`u† ∘L u = 1 ∨ u ∘L u† = 1`). -/
theorem mem_extremePoints_closedBall_iff_isMaximalPartialIsometry {u : H →L[ℂ] H} :
    u ∈ extremePoints ℝ (Metric.closedBall (0 : H →L[ℂ] H) 1) ↔
      u.IsMaximalPartialIsometry := by
  refine ⟨fun hu ↦ ?_, IsMaximalPartialIsometry.mem_extremePoints_closedBall⟩
  have hu_le : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu.1
  -- Step 1: `u` is a partial isometry, proved via the perturbation `b = (1 / 2) • u ∘L (1 - u† u)`.
  set T : H →L[ℂ] H := u† ∘L u
  set S : H →L[ℂ] H := 1 - T
  have hT_pos : T.IsPositive := isPositive_adjoint_comp_self u
  have hS_pos : S.IsPositive := by
    have hT_le : T ≤ 1 := by
      have h1 : u† ∘L (u†)† ≤ 1 :=
        (self_comp_adjoint_le_one_iff (u†)).mpr (by rwa [LinearIsometryEquiv.norm_map])
      simpa only [adjoint_adjoint] using h1
    exact le_def.mp hT_le
  have hT_adj : T† = T := hT_pos.isSelfAdjoint.adjoint_eq
  have hS_adj : S† = S := hS_pos.isSelfAdjoint.adjoint_eq
  set b : H →L[ℂ] H := ((2 : ℂ)⁻¹) • (u ∘L S)
  have hbadj : b† = ((2 : ℂ)⁻¹) • (S ∘L u†) := by
    simp [b, map_smulₛₗ, adjoint_comp, hS_adj, map_inv₀, map_ofNat]
  have hT_eq : T = 1 - S := by simp [S]
  have hub_add : ‖u + b‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (u + b),
      ← self_comp_adjoint_le_one_iff, adjoint_adjoint, le_def]
    have hident : 1 - (u + b)† ∘L (u + b) =
        ((4 : ℂ)⁻¹) • ((3 : ℂ) • (S† ∘L S) + S† ∘L S ∘L S) := by
      have hprod : (u + b)† ∘L (u + b) =
          T + ((2 : ℂ)⁻¹) • (T ∘L S) + ((2 : ℂ)⁻¹) • (S ∘L T) +
            ((4 : ℂ)⁻¹) • (S ∘L T ∘L S) := by
        rw [map_add, hbadj, add_comp, comp_add, comp_add]
        have hc1 : u† ∘L b = ((2 : ℂ)⁻¹) • (T ∘L S) := by
          ext x; simp [b, T]
        have hc2 : (((2 : ℂ)⁻¹) • (S ∘L u†)) ∘L u = ((2 : ℂ)⁻¹) • (S ∘L T) := by
          ext x; simp [T]
        have hc3 : (((2 : ℂ)⁻¹) • (S ∘L u†)) ∘L b = ((4 : ℂ)⁻¹) • (S ∘L T ∘L S) := by
          ext x; simp only [b, T, comp_apply, smul_apply, map_smul, smul_smul]; norm_num
        rw [hc1, hc2, hc3]
        change T + ((2 : ℂ)⁻¹) • (T ∘L S) +
            (((2 : ℂ)⁻¹) • (S ∘L T) + ((4 : ℂ)⁻¹) • (S ∘L T ∘L S)) =
          T + ((2 : ℂ)⁻¹) • (T ∘L S) + ((2 : ℂ)⁻¹) • (S ∘L T) + ((4 : ℂ)⁻¹) • (S ∘L T ∘L S)
        abel
      rw [hprod, hS_adj, hT_eq]
      simp only [sub_comp, comp_sub, one_def, id_comp, comp_id]
      ext x
      simp only [sub_apply, add_apply, smul_apply, comp_apply, id_apply]
      module
    rw [hident]
    have h3 : ((3 : ℂ) • (S† ∘L S)).IsPositive :=
      (isPositive_adjoint_comp_self S).smul_of_nonneg (by
        rw [← Complex.ofReal_ofNat]; exact RCLike.ofReal_nonneg.mpr (by norm_num))
    have hSSS : (S† ∘L S ∘L S).IsPositive := hS_pos.adjoint_conj S
    exact (h3.add hSSS).smul_of_nonneg (by
      rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (by norm_num)))
  have hub_sub : ‖u - b‖ ≤ 1 := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (u - b),
      ← self_comp_adjoint_le_one_iff, adjoint_adjoint, le_def]
    have hident : 1 - (u - b)† ∘L (u - b) =
        ((4 : ℂ)⁻¹) • ((3 : ℂ) • S + (5 : ℂ) • (T† ∘L S ∘L T) +
          (5 : ℂ) • (S† ∘L T ∘L S) + S† ∘L S ∘L S) := by
      have hprod : (u - b)† ∘L (u - b) =
          T - ((2 : ℂ)⁻¹) • (T ∘L S) - ((2 : ℂ)⁻¹) • (S ∘L T) +
            ((4 : ℂ)⁻¹) • (S ∘L T ∘L S) := by
        rw [map_sub, hbadj, sub_comp, comp_sub, comp_sub]
        have hc1 : u† ∘L b = ((2 : ℂ)⁻¹) • (T ∘L S) := by
          ext x; simp [b, T]
        have hc2 : (((2 : ℂ)⁻¹) • (S ∘L u†)) ∘L u = ((2 : ℂ)⁻¹) • (S ∘L T) := by
          ext x; simp [T]
        have hc3 : (((2 : ℂ)⁻¹) • (S ∘L u†)) ∘L b = ((4 : ℂ)⁻¹) • (S ∘L T ∘L S) := by
          ext x; simp only [b, T, comp_apply, smul_apply, map_smul, smul_smul]; norm_num
        rw [hc1, hc2, hc3]
        change T - ((2 : ℂ)⁻¹) • (T ∘L S) -
            (((2 : ℂ)⁻¹) • (S ∘L T) - ((4 : ℂ)⁻¹) • (S ∘L T ∘L S)) =
          T - ((2 : ℂ)⁻¹) • (T ∘L S) - ((2 : ℂ)⁻¹) • (S ∘L T) + ((4 : ℂ)⁻¹) • (S ∘L T ∘L S)
        abel
      rw [hprod, hS_adj, hT_adj, hT_eq]
      simp only [sub_comp, comp_sub, one_def, id_comp, comp_id]
      ext x
      simp only [sub_apply, add_apply, smul_apply, comp_apply, id_apply]
      module
    rw [hident]
    have h1 : ((3 : ℂ) • S).IsPositive := hS_pos.smul_of_nonneg (by
      rw [← Complex.ofReal_ofNat]; exact RCLike.ofReal_nonneg.mpr (by norm_num))
    have h2 : ((5 : ℂ) • (T† ∘L S ∘L T)).IsPositive :=
      (hS_pos.adjoint_conj T).smul_of_nonneg (by
        rw [← Complex.ofReal_ofNat]; exact RCLike.ofReal_nonneg.mpr (by norm_num))
    have h3 : ((5 : ℂ) • (S† ∘L T ∘L S)).IsPositive :=
      (hT_pos.adjoint_conj S).smul_of_nonneg (by
        rw [← Complex.ofReal_ofNat]; exact RCLike.ofReal_nonneg.mpr (by norm_num))
    have h4 : (S† ∘L S ∘L S).IsPositive := hS_pos.adjoint_conj S
    exact (((h1.add h2).add h3).add h4).smul_of_nonneg (by
      rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (by norm_num)))
  have hb_eq_zero : b = 0 := by
    have hmid : u ∈ openSegment ℝ (u + b) (u - b) := by
      refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
      ext x
      simp only [add_apply, sub_apply, smul_apply]
      module
    have heq := (mem_extremePoints_iff_left.mp hu).2 (u + b)
      (mem_closedBall_zero_iff.mpr hub_add) (u - b) (mem_closedBall_zero_iff.mpr hub_sub) hmid
    exact add_eq_left.mp heq
  have hu_pi : u.IsPartialIsometry := by
    have huS : u ∘L S = 0 := by
      have h2 := congrArg ((2 : ℂ) • ·) hb_eq_zero
      simpa only [b, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
        smul_zero] using h2
    rw [isPartialIsometry_iff]
    have : u - u ∘L u† ∘L u = 0 := by
      simpa only [S, T, comp_sub, one_def, comp_id, comp_assoc] using huS
    exact (sub_eq_zero.mp this).symm
  -- Step 2: If neither `u† ∘L u = 1` nor `u ∘L u† = 1`, perturb `u` by `rankOne ℂ y x`.
  by_contra hnot
  rw [isMaximalPartialIsometry_iff, not_or] at hnot
  obtain ⟨hker_ne, hrange_ne⟩ := hnot
  have hker_nontriv : u.ker ≠ ⊥ := by
    intro hbot
    apply hker_ne
    ext z
    rw [hu_pi.adjoint_comp_self_eq_starProjection, one_def, id_apply,
      Submodule.starProjection_eq_self_iff]
    intro w hw
    rw [hbot, Submodule.mem_bot] at hw
    rw [hw, inner_zero_left]
  have hker_adj_nontriv : (u†).ker ≠ ⊥ := by
    intro hbot
    apply hrange_ne
    have hproj := hu_pi.adjoint.adjoint_comp_self_eq_starProjection
    rw [adjoint_adjoint] at hproj
    ext z
    rw [hproj, one_def, id_apply, Submodule.starProjection_eq_self_iff]
    intro w hw
    rw [hbot, Submodule.mem_bot] at hw
    rw [hw, inner_zero_left]
  obtain ⟨x₀, hx₀_ker, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
  obtain ⟨y₀, hy₀_ker, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_adj_nontriv
  set x : H := ((‖x₀‖ : ℂ)⁻¹) • x₀
  set y : H := ((‖y₀‖ : ℂ)⁻¹) • y₀
  have hx_norm : ‖x‖ = 1 := by
    simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]
  have hy_norm : ‖y‖ = 1 := by
    simp [y, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀_ne)]
  have hx_ker : x ∈ u.ker := Submodule.smul_mem _ _ hx₀_ker
  have hy_ker : y ∈ (u†).ker := Submodule.smul_mem _ _ hy₀_ker
  set p : H →L[ℂ] H := rankOne ℂ y x
  have hbound : ∀ (ε : ℂ), ‖ε‖ = 1 → ‖u + ε • p‖ ≤ 1 := fun ε hε ↦ by
    refine opNorm_le_iff zero_le_one |>.mpr fun z ↦ ?_
    rw [one_mul]
    set z_ker : H := u.ker.starProjection z
    set z_init : H := u.kerᗮ.starProjection z
    have hz_eq : z = z_ker + z_init := by
      have := Submodule.starProjection_add_starProjection_orthogonal (K := u.ker) z
      simpa only [z_ker, z_init] using this.symm
    have hz_ker_mem : z_ker ∈ u.ker := Submodule.starProjection_apply_mem _ z
    have hz_init_mem : z_init ∈ u.kerᗮ := Submodule.starProjection_apply_mem _ z
    have huz_ker : u z_ker = 0 := hz_ker_mem
    have hpz_init : p z_init = 0 := by
      rw [rankOne_apply, Submodule.inner_right_of_mem_orthogonal hx_ker hz_init_mem, zero_smul]
    have hpyth_z : ‖z_ker‖ ^ 2 + ‖z_init‖ ^ 2 = ‖z‖ ^ 2 := by
      have horth : ⟪z_ker, z_init⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hz_ker_mem hz_init_mem
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z_ker z_init horth
      simpa only [← sq, ← hz_eq] using h.symm
    have horth_out : ⟪u z_init, ε • p z_ker⟫_ℂ = 0 := by
      rw [inner_smul_right, rankOne_apply, inner_smul_right, ← adjoint_inner_right,
        show (u†) y = 0 from hy_ker, inner_zero_right, mul_zero, mul_zero]
    have hsum : (u + ε • p) z = u z_init + ε • p z_ker := by
      rw [add_apply, smul_apply, hz_eq, map_add, map_add, huz_ker, zero_add, hpz_init, add_zero]
    have hsq_out : ‖(u + ε • p) z‖ ^ 2 = ‖u z_init‖ ^ 2 + ‖ε • p z_ker‖ ^ 2 := by
      rw [hsum]
      simpa only [← sq] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (u z_init) (ε • p z_ker) horth_out
    have hp_norm : ‖p‖ = 1 := by rw [InnerProductSpace.norm_rankOne, hy_norm, hx_norm, mul_one]
    have h1 : ‖u z_init‖ ≤ ‖z_init‖ := by simpa using u.le_of_opNorm_le hu_le z_init
    have h2 : ‖ε • p z_ker‖ ≤ ‖z_ker‖ := by
      rw [norm_smul, hε, one_mul]
      simpa [hp_norm] using p.le_opNorm z_ker
    have hsq_le : ‖(u + ε • p) z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hsq_out, ← hpyth_z]
      have ha : ‖u z_init‖ ^ 2 ≤ ‖z_init‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
      have hb : ‖ε • p z_ker‖ ^ 2 ≤ ‖z_ker‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h2
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hup_add : ‖u + p‖ ≤ 1 := by simpa using hbound 1 (by simp)
  have hup_sub : ‖u - p‖ ≤ 1 := by simpa [sub_eq_add_neg] using hbound (-1) (by simp)
  have hmid : u ∈ openSegment ℝ (u + p) (u - p) := by
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    ext z
    simp only [add_apply, sub_apply, smul_apply]
    module
  have hp_zero : p = 0 := add_eq_left.mp ((mem_extremePoints_iff_left.mp hu).2
    (u + p) (mem_closedBall_zero_iff.mpr hup_add)
    (u - p) (mem_closedBall_zero_iff.mpr hup_sub) hmid)
  have hpx : p x = y := by
    simp [p, rankOne_apply, inner_self_eq_norm_sq_to_K, hx_norm]
  rw [hp_zero, zero_apply] at hpx
  have := congrArg norm hpx
  rw [norm_zero, hy_norm] at this
  exact zero_ne_one this

end Halmos107

/-! ### Russo–Dye Theorem via Potapov–Harris Möbius Unitaries -/

section RussoDye

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Intertwining of real polynomials with an intertwining operator: if `T ∘L A = B ∘L T`, then
`T ∘L aeval A p = aeval B p ∘L T`. -/
private lemma mul_aeval_eq_aeval_mul {A B T : H →L[ℂ] H} (h : T * A = B * T)
    (p : Polynomial ℝ) : T * Polynomial.aeval A p = Polynomial.aeval B p * T := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      mul_smul_comm, one_mul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc]

/-- Intertwining of `CFC.sqrt`: if `0 ≤ A`, `0 ≤ B`, and `T * A = B * T`, then
`T * CFC.sqrt A = CFC.sqrt B * T`. -/
private lemma mul_cfcSqrt_eq_cfcSqrt_mul {A B T : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : T * A = B * T) :
    T * CFC.sqrt A = CFC.sqrt B * T := by
  nontriviality H
  have hA_sa : IsSelfAdjoint A := hA.isSelfAdjoint
  have hB_sa : IsSelfAdjoint B := hB.isSelfAdjoint
  set M : ℝ := max ‖A‖ ‖B‖
  have hspecA : spectrum ℝ A ⊆ Set.Icc 0 M := fun r hr ↦
    ⟨spectrum_nonneg_of_nonneg hA hr, by
      have h1 := spectrum.norm_le_norm_of_mem hr
      rw [Real.norm_eq_abs, abs_of_nonneg (spectrum_nonneg_of_nonneg hA hr)] at h1
      exact h1.trans (le_max_left _ _)⟩
  have hspecB : spectrum ℝ B ⊆ Set.Icc 0 M := fun r hr ↦
    ⟨spectrum_nonneg_of_nonneg hB hr, by
      have h1 := spectrum.norm_le_norm_of_mem hr
      rw [Real.norm_eq_abs, abs_of_nonneg (spectrum_nonneg_of_nonneg hB hr)] at h1
      exact h1.trans (le_max_right _ _)⟩
  rw [CFC.sqrt_eq_real_sqrt A hA, CFC.sqrt_eq_real_sqrt B hB, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  set δ : ℝ := ε / (2 * (‖T‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 M Real.sqrt
    Real.continuous_sqrt.continuousOn δ hδ
  have hp_sub_A : ‖cfc Real.sqrt A - Polynomial.aeval A p‖ ≤ δ := by
    rw [← cfc_polynomial p A hA_sa, ← cfc_sub Real.sqrt p.eval A]
    refine norm_cfc_le hδ.le fun r hr ↦ ?_
    have hmem : r ∈ Set.Icc 0 M := hspecA hr
    simpa [Real.norm_eq_abs, abs_sub_comm] using (hp r hmem).le
  have hp_sub_B : ‖cfc Real.sqrt B - Polynomial.aeval B p‖ ≤ δ := by
    rw [← cfc_polynomial p B hB_sa, ← cfc_sub Real.sqrt p.eval B]
    refine norm_cfc_le hδ.le fun r hr ↦ ?_
    have hmem : r ∈ Set.Icc 0 M := hspecB hr
    simpa [Real.norm_eq_abs, abs_sub_comm] using (hp r hmem).le
  have hsplit : T * cfc Real.sqrt A - cfc Real.sqrt B * T =
      T * (cfc Real.sqrt A - Polynomial.aeval A p) -
        (cfc Real.sqrt B - Polynomial.aeval B p) * T := by
    have := mul_aeval_eq_aeval_mul h p
    rw [mul_sub, sub_mul, this]
    abel
  rw [hsplit]
  calc ‖T * (cfc Real.sqrt A - Polynomial.aeval A p) -
          (cfc Real.sqrt B - Polynomial.aeval B p) * T‖
      ≤ ‖T * (cfc Real.sqrt A - Polynomial.aeval A p)‖ +
          ‖(cfc Real.sqrt B - Polynomial.aeval B p) * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖cfc Real.sqrt A - Polynomial.aeval A p‖ +
          ‖cfc Real.sqrt B - Polynomial.aeval B p‖ * ‖T‖ := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_mul_le _ _
    _ ≤ ‖T‖ * δ + δ * ‖T‖ := by gcongr
    _ = 2 * ‖T‖ * δ := by ring
    _ ≤ 2 * (‖T‖ + 1) * δ := by gcongr; linarith
    _ = ε := by
        dsimp only [δ]
        field_simp [show ‖T‖ + 1 ≠ 0 by positivity]


/-- Left unitarity of the Potapov–Harris Möbius transform: for `‖T‖ < 1` and `‖ζ‖ = 1`,
`U(T, ζ) = -T + √(1 - T T†) (ζ (1 - ζ T†)⁻¹) √(1 - T† T)` satisfies `star U * U = 1`. -/
private lemma star_mul_potapovHarris_eq_one {T : H →L[ℂ] H} (hT : ‖T‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let U : H →L[ℂ] H := -T + CFC.sqrt (1 - T ∘L T†) * (ζ • Ring.inverse (1 - ζ • T†)) *
      CFC.sqrt (1 - T† ∘L T)
    star U * U = 1 := by
  intro U
  have hpos1 : 0 ≤ 1 - T ∘L T† :=
    sub_nonneg.mpr ((self_comp_adjoint_le_one_iff T).mpr hT.le)
  have hpos2 : 0 ≤ 1 - T† ∘L T := by
    have hTadj : ‖T†‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hT.le
    simpa only [adjoint_adjoint] using
      sub_nonneg.mpr ((self_comp_adjoint_le_one_iff (T†)).mpr hTadj)
  set S₁ : H →L[ℂ] H := CFC.sqrt (1 - T ∘L T†)
  set S₂ : H →L[ℂ] H := CFC.sqrt (1 - T† ∘L T)
  have hS₁_sq : S₁ * S₁ = 1 - T * T† := CFC.sqrt_mul_sqrt_self _ hpos1
  have hS₂_sq : S₂ * S₂ = 1 - T† * T := CFC.sqrt_mul_sqrt_self _ hpos2
  have hS₁_sa : star S₁ = S₁ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hS₂_sa : star S₂ = S₂ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hT_inter : T * S₂ = S₁ * T :=
    mul_cfcSqrt_eq_cfcSqrt_mul hpos2 hpos1 (by
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_def, comp_assoc])
  have hTadj_inter : T† * S₁ = S₂ * T† := by
    have := congrArg star hT_inter
    simpa only [star_mul, hS₁_sa, hS₂_sa, star_eq_adjoint] using this.symm
  have hnorm_ζTadj : ‖ζ • T†‖ < 1 := by
    rw [norm_smul, hζ, one_mul, LinearIsometryEquiv.norm_map]; exact hT
  have hunit : IsUnit (1 - ζ • T†) := isUnit_one_sub_of_norm_lt_one hnorm_ζTadj
  set B : H →L[ℂ] H := Ring.inverse (1 - ζ • T†)
  have hB_left : (1 - ζ • T†) * B = 1 := Ring.mul_inverse_cancel _ hunit
  have hB_right : B * (1 - ζ • T†) = 1 := Ring.inverse_mul_cancel _ hunit
  have hBstar_left : star B * (1 - conj ζ • T) = 1 := by
    have := congrArg star hB_left
    simpa only [star_mul, star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint,
      RCLike.star_def] using this
  have hBstar_right : (1 - conj ζ • T) * star B = 1 := by
    have := congrArg star hB_right
    simpa only [star_mul, star_sub, star_one, star_smul, star_eq_adjoint, adjoint_adjoint,
      RCLike.star_def] using this
  have hζ_mul : ζ * conj ζ = 1 := by rw [Complex.mul_conj', hζ, Complex.ofReal_one, one_pow]
  have hζ_mul' : conj ζ * ζ = 1 := by rw [mul_comm, hζ_mul]
  have hcore : star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T) = 1 := by
    have hmid : (1 - conj ζ • T) *
        (star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T)) *
        (1 - ζ • T†) = (1 - conj ζ • T) * (1 - ζ • T†) := by
      have h1 : (1 - conj ζ • T) * (star B * (1 - T * T†) * B) * (1 - ζ • T†) =
          1 - T * T† := by
        calc (1 - conj ζ • T) * (star B * (1 - T * T†) * B) * (1 - ζ • T†)
            = ((1 - conj ζ • T) * star B) * (1 - T * T†) * (B * (1 - ζ • T†)) := by
                simp only [mul_assoc]
          _ = 1 - T * T† := by rw [hBstar_right, hB_right, one_mul, mul_one]
      have h2 : (1 - conj ζ • T) * (ζ • (T† * B)) * (1 - ζ • T†) =
          ζ • T† - T * T† := by
        calc (1 - conj ζ • T) * (ζ • (T† * B)) * (1 - ζ • T†)
            = (1 - conj ζ • T) * (ζ • T†) * (B * (1 - ζ • T†)) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (1 - conj ζ • T) * (ζ • T†) := by rw [hB_right, mul_one]
          _ = ζ • T† - (conj ζ * ζ) • (T * T†) := by
                rw [sub_mul, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = ζ • T† - T * T† := by rw [hζ_mul', one_smul]
      have h3 : (1 - conj ζ • T) * (conj ζ • (star B * T)) * (1 - ζ • T†) =
          conj ζ • T - T * T† := by
        calc (1 - conj ζ • T) * (conj ζ • (star B * T)) * (1 - ζ • T†)
            = ((1 - conj ζ • T) * star B) * (conj ζ • T) * (1 - ζ • T†) := by
                simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
          _ = (conj ζ • T) * (1 - ζ • T†) := by rw [hBstar_right, one_mul]
          _ = conj ζ • T - (conj ζ * ζ) • (T * T†) := by
                rw [mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
          _ = conj ζ • T - T * T† := by rw [hζ_mul', one_smul]
      have hrhs : (1 - conj ζ • T) * (1 - ζ • T†) =
          1 - ζ • T† - conj ζ • T + T * T† := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_smul, hζ_mul', one_smul]
        abel
      have hdist : ∀ L X Y Z R : H →L[ℂ] H,
          L * (X - Y - Z) * R = L * X * R - L * Y * R - L * Z * R := fun L X Y Z R ↦ by
        simp only [mul_sub, sub_mul]
      rw [hdist, h1, h2, h3, hrhs]
      abel
    calc star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T)
        = (star B * (1 - conj ζ • T)) *
            (star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T)) *
            ((1 - ζ • T†) * B) := by rw [hBstar_left, hB_left, one_mul, mul_one]
      _ = star B * ((1 - conj ζ • T) *
            (star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T)) *
            (1 - ζ • T†)) * B := by simp only [mul_assoc]
      _ = star B * ((1 - conj ζ • T) * (1 - ζ • T†)) * B := by rw [hmid]
      _ = (star B * (1 - conj ζ • T)) * ((1 - ζ • T†) * B) := by simp only [mul_assoc]
      _ = 1 := by rw [hBstar_left, hB_left, one_mul]
  have hU : U = -T + ζ • (S₁ * B * S₂) := by
    simp only [U, S₁, S₂, B, mul_smul_comm, smul_mul_assoc]
  have hUstar : star U = -T† + conj ζ • (S₂ * star B * S₁) := by
    rw [hU, star_add, star_neg, star_smul, star_mul, star_mul, hS₁_sa, hS₂_sa,
      star_eq_adjoint, RCLike.star_def, mul_assoc]
  have ht1 : T† * (S₁ * B * S₂) = S₂ * (T† * B) * S₂ := by
    calc T† * (S₁ * B * S₂) = (T† * S₁) * B * S₂ := by simp only [mul_assoc]
      _ = (S₂ * T†) * B * S₂ := by rw [hTadj_inter]
      _ = S₂ * (T† * B) * S₂ := by simp only [mul_assoc]
  have ht2 : (S₂ * star B * S₁) * T = S₂ * (star B * T) * S₂ := by
    calc (S₂ * star B * S₁) * T = S₂ * star B * (S₁ * T) := by simp only [mul_assoc]
      _ = S₂ * star B * (T * S₂) := by rw [← hT_inter]
      _ = S₂ * (star B * T) * S₂ := by simp only [mul_assoc]
  have ht3 : (S₂ * star B * S₁) * (S₁ * B * S₂) = S₂ * (star B * (1 - T * T†) * B) * S₂ := by
    calc (S₂ * star B * S₁) * (S₁ * B * S₂)
        = S₂ * star B * (S₁ * S₁) * B * S₂ := by simp only [mul_assoc]
      _ = S₂ * star B * (1 - T * T†) * B * S₂ := by rw [hS₁_sq]
      _ = S₂ * (star B * (1 - T * T†) * B) * S₂ := by simp only [mul_assoc]
  calc star U * U
      = (-T† + conj ζ • (S₂ * star B * S₁)) * (-T + ζ • (S₁ * B * S₂)) := by rw [hUstar, hU]
    _ = T† * T - ζ • (T† * (S₁ * B * S₂)) - conj ζ • ((S₂ * star B * S₁) * T) +
          (conj ζ * ζ) • ((S₂ * star B * S₁) * (S₁ * B * S₂)) := by
        rw [add_mul, mul_add, mul_add, neg_mul, mul_neg, neg_neg, neg_mul, mul_neg,
          smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
        abel
    _ = T† * T + S₂ * (star B * (1 - T * T†) * B - ζ • (T† * B) - conj ζ • (star B * T)) * S₂ := by
        rw [hζ_mul', one_smul, ht1, ht2, ht3]
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        abel
    _ = T† * T + S₂ * S₂ := by rw [hcore, mul_one]
    _ = 1 := by rw [hS₂_sq]; abel

/-- The Potapov–Harris Möbius unitary transform of a strict contraction `T` (`‖T‖ < 1`) at a
unimodular scalar `ζ` (`‖ζ‖ = 1`):
`U(ζ) = -T + √(1 - T T†) (ζ (1 - ζ T†)⁻¹) √(1 - T† T)` is unitary. -/
private lemma potapovHarris_mem_unitary {T : H →L[ℂ] H} (hT : ‖T‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    -T + CFC.sqrt (1 - T ∘L T†) * (ζ • Ring.inverse (1 - ζ • T†)) *
      CFC.sqrt (1 - T† ∘L T) ∈ unitary (H →L[ℂ] H) := by
  set U : H →L[ℂ] H := -T + CFC.sqrt (1 - T ∘L T†) * (ζ • Ring.inverse (1 - ζ • T†)) *
    CFC.sqrt (1 - T† ∘L T)
  refine ⟨star_mul_potapovHarris_eq_one hT hζ, ?_⟩
  have hTadj : ‖T†‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hT
  have hζconj : ‖conj ζ‖ = 1 := by rw [RCLike.norm_conj]; exact hζ
  have hUstar_eq : star U =
      -T† + CFC.sqrt (1 - T† ∘L T††) * (conj ζ • Ring.inverse (1 - conj ζ • T††)) *
        CFC.sqrt (1 - T†† ∘L T†) := by
    have hS₁_sa : star (CFC.sqrt (1 - T ∘L T†)) = CFC.sqrt (1 - T ∘L T†) :=
      (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hS₂_sa : star (CFC.sqrt (1 - T† ∘L T)) = CFC.sqrt (1 - T† ∘L T) :=
      (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hinv_star : star (Ring.inverse (1 - ζ • T†)) = Ring.inverse (1 - conj ζ • T) := by
      rw [← Ring.inverse_star]
      simp [star_eq_adjoint, RCLike.star_def]
    simp only [U, star_add, star_neg, star_mul, star_smul, hS₁_sa, hS₂_sa, hinv_star,
      star_eq_adjoint, adjoint_adjoint, RCLike.star_def, mul_assoc]
  have hright := star_mul_potapovHarris_eq_one hTadj hζconj
  simpa only [← hUstar_eq, star_star] using hright

/-- **Russo–Dye theorem (strict contractions).** Every operator `T : H →L[ℂ] H` on a complex
Hilbert space with `‖T‖ < 1` lies in the operator-norm closure of the real convex hull of the
unitary operators `unitary (H →L[ℂ] H)`. -/
theorem mem_closure_convexHull_unitary_of_norm_lt_one {T : H →L[ℂ] H} (hT : ‖T‖ < 1) :
    T ∈ closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  -- Apply the Potapov–Harris Möbius average to `A = -T` (which also satisfies `‖A‖ < 1`).
  set A : H →L[ℂ] H := -T
  have hA : ‖A‖ < 1 := by simpa [A] using hT
  have hA_adj_norm : ‖A†‖ < 1 := by rw [LinearIsometryEquiv.norm_map]; exact hA
  set S₁ : H →L[ℂ] H := CFC.sqrt (1 - A ∘L A†)
  set S₂ : H →L[ℂ] H := CFC.sqrt (1 - A† ∘L A)
  let U : ℂ → H →L[ℂ] H := fun ζ ↦ -A + S₁ * (ζ • Ring.inverse (1 - ζ • A†)) * S₂
  -- Average `U` over the `(n + 2)`-th roots of unity.
  let avg : ℕ → H →L[ℂ] H := fun n ↦
    (((n + 2 : ℕ) : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 2),
      U (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ)))
  have hmem : ∀ n : ℕ, avg n ∈ convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) := fun n ↦ by
    have hN_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    rw [convexHull_eq]
    refine ⟨ℕ, Finset.range (n + 2), fun _ ↦ ((n + 2 : ℕ) : ℝ)⁻¹,
      fun k ↦ U (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ))),
      fun _ _ ↦ by positivity, ?_, fun k _ ↦ ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne']
    · refine potapovHarris_mem_unitary hA ?_
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) / ((n + 2 : ℕ) : ℂ) =
          (((2 * Real.pi * (k : ℝ) / ((n + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    · simp only [avg, Finset.centerMass, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_inv_cancel₀ hN_pos.ne', inv_one, one_smul, Finset.smul_sum]
  -- Estimate `‖avg n - T‖ ≤ ‖S₁‖ * ‖S₂‖ * ‖A‖ ^ (n + 1) / (1 - ‖A‖)`.
  have hbound : ∀ n : ℕ, ‖avg n - T‖ ≤ ‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖)) := fun n ↦ by
    set N : ℕ := n + 2
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
    have hω_pow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) = ω ^ k := fun k ↦ by
      rw [← Complex.exp_natCast_mul]
      congr 1
      ring
    have hω_norm : ‖ω‖ = 1 := by
      have harg : 2 * Real.pi * Complex.I / (N : ℂ) =
          (((2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show ω = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) from rfl, harg,
        Complex.norm_exp_ofReal_mul_I]
    have hω_pow_N : ω ^ N = 1 := by
      rw [← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I := by
        field_simp [hN_ne]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hsum_zero : ∀ d : ℕ, 1 ≤ d → d < N → ∑ k ∈ Finset.range N, (ω ^ d) ^ k = 0 :=
        fun d hd1 hdN ↦ by
      have hne : ω ^ d ≠ 1 := by
        intro h1
        rw [← Complex.exp_natCast_mul] at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hre : ((d : ℝ) / (N : ℝ)) = (m : ℝ) := by
          have him := congrArg Complex.im hm
          have h1' : (d : ℝ) * (2 * Real.pi / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
            have hl : ((d : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))).im =
                (d : ℝ) * (2 * Real.pi / (N : ℝ)) := by
              have : (d : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
                  (((d : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.mul_I_im, Complex.ofReal_re]
            have hr : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
              have : (m : ℂ) * (2 * Real.pi * Complex.I) =
                  (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.mul_I_im, Complex.ofReal_re]
            linarith
          have h2pi : 2 * Real.pi ≠ 0 := by positivity
          exact mul_right_cancel₀ h2pi (by rw [← h1']; ring)
        have hpos : (0 : ℝ) < (m : ℝ) := by
          rw [← hre]; exact div_pos (Nat.cast_pos.mpr (by omega)) hN_pos
        have hlt : (m : ℝ) < 1 := by
          rw [← hre, div_lt_one hN_pos]; exact Nat.cast_lt.mpr hdN
        have hm1 : 1 ≤ m := Int.cast_pos.mp hpos
        have hm0 : m < 1 := by exact_mod_cast hlt
        omega
      have hgeom := geom_sum_mul (ω ^ d) N
      have hpow : (ω ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω_pow_N, one_pow]
      rw [hpow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)
    -- Expand `ζ • Ring.inverse (1 - ζ • A†)` to order `n + 1 = N - 1`.
    have hexpand : ∀ k : ℕ,
        U (ω ^ k) - T =
          S₁ * ((∑ m ∈ Finset.range (n + 1), ((ω ^ (m + 1)) ^ k) • (A†) ^ m) +
            ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) * Ring.inverse (1 - (ω ^ k) • A†)))) * S₂ :=
        fun k ↦ by
      have hωk_norm : ‖ω ^ k‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
      have hlt : ‖(ω ^ k) • A†‖ < 1 := by rw [norm_smul, hωk_norm, one_mul]; exact hA_adj_norm
      have hser := NormedRing.inverse_one_sub_nth_order' (n + 1) hlt
      have hTA : -A = T := neg_neg T
      have hUsub : U (ω ^ k) - T = S₁ * ((ω ^ k) • Ring.inverse (1 - (ω ^ k) • A†)) * S₂ := by
        simp [U, hTA]
      rw [hUsub]
      conv_lhs => rw [hser]
      rw [smul_add, Finset.smul_sum]
      congr 1
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [smul_pow, smul_smul, ← pow_succ', ← pow_mul, mul_comm k (m + 1), pow_mul]
      · rw [smul_pow, smul_mul_assoc, smul_smul, ← pow_succ']
    -- Average the expansion over `k ∈ Finset.range N`: all polynomial terms vanish!
    have hdiff : avg n - T =
        ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N,
          S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
            Ring.inverse (1 - (ω ^ k) • A†))) * S₂ := by
      have hT_avg : T = ((N : ℝ)⁻¹) • ∑ _k ∈ Finset.range N, T := by
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
          inv_mul_cancel₀ hN_pos.ne', one_smul]
      have h1 : avg n - T = ((N : ℝ)⁻¹) • ∑ k ∈ Finset.range N, (U (ω ^ k) - T) := by
        conv_lhs => rw [hT_avg]
        rw [← smul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [N, hω_pow]
      rw [h1]
      congr 1
      simp_rw [hexpand, mul_add, add_mul, Finset.sum_add_distrib]
      have hvanish : ∑ k ∈ Finset.range N,
          S₁ * (∑ m ∈ Finset.range (n + 1), ((ω ^ (m + 1)) ^ k) • (A†) ^ m) * S₂ = 0 := by
        have hswap : ∑ k ∈ Finset.range N,
            S₁ * (∑ m ∈ Finset.range (n + 1), ((ω ^ (m + 1)) ^ k) • (A†) ^ m) * S₂ =
            S₁ * (∑ m ∈ Finset.range (n + 1),
              (∑ k ∈ Finset.range N, (ω ^ (m + 1)) ^ k) • (A†) ^ m) * S₂ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_smul]
        rw [hswap]
        have hzero : ∑ m ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range N, (ω ^ (m + 1)) ^ k) • (A†) ^ m = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          rw [hsum_zero (m + 1) (by omega) (by omega), zero_smul]
        rw [hzero, mul_zero, zero_mul]
      rw [hvanish, zero_add]
    -- Bound each remainder term by `‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖))`.
    have hterm : ∀ k ∈ Finset.range N,
        ‖S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
          Ring.inverse (1 - (ω ^ k) • A†))) * S₂‖ ≤
          ‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖)) := fun k _ ↦ by
      have hωk_norm : ‖ω ^ k‖ = 1 := by rw [norm_pow, hω_norm, one_pow]
      have hlt : ‖(ω ^ k) • A†‖ < 1 := by rw [norm_smul, hωk_norm, one_mul]; exact hA_adj_norm
      have hinv_le : ‖Ring.inverse (1 - (ω ^ k) • A†)‖ ≤ (1 - ‖A‖)⁻¹ := by
        have hunit := isUnit_one_sub_of_norm_lt_one hlt
        set B : H →L[ℂ] H := Ring.inverse (1 - (ω ^ k) • A†)
        have hB : B - ((ω ^ k) • A†) * B = 1 := by
          have := Ring.mul_inverse_cancel (1 - (ω ^ k) • A†) hunit
          rwa [sub_mul, one_mul] at this
        have h1 : ‖B‖ - ‖((ω ^ k) • A†) * B‖ ≤ ‖(1 : H →L[ℂ] H)‖ := by
          rw [← hB]; exact norm_sub_norm_le _ _
        have h2 : ‖((ω ^ k) • A†) * B‖ ≤ ‖A‖ * ‖B‖ := by
          calc ‖((ω ^ k) • A†) * B‖ ≤ ‖(ω ^ k) • A†‖ * ‖B‖ := norm_mul_le _ _
            _ = ‖A‖ * ‖B‖ := by rw [norm_smul, hωk_norm, one_mul, LinearIsometryEquiv.norm_map]
        have h3 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by simp
        have h4 : (1 - ‖A‖) * ‖B‖ ≤ 1 := by nlinarith
        rw [← one_div, le_div_iff₀' (sub_pos.mpr hA)]
        exact h4
      have hpow_le : ‖(A†) ^ (n + 1)‖ ≤ ‖A‖ ^ (n + 1) := by
        calc ‖(A†) ^ (n + 1)‖ ≤ ‖A†‖ ^ (n + 1) := norm_pow_le' _ (Nat.succ_pos n)
          _ = ‖A‖ ^ (n + 1) := by rw [LinearIsometryEquiv.norm_map]
      have hω_pow_norm : ‖(ω ^ k) ^ (n + 2)‖ = 1 := by rw [norm_pow, hωk_norm, one_pow]
      calc ‖S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
              Ring.inverse (1 - (ω ^ k) • A†))) * S₂‖
          ≤ ‖S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
              Ring.inverse (1 - (ω ^ k) • A†)))‖ * ‖S₂‖ := norm_mul_le _ _
        _ ≤ (‖S₁‖ * ‖(ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
              Ring.inverse (1 - (ω ^ k) • A†))‖) * ‖S₂‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖S₁‖ * ‖(A†) ^ (n + 1) * Ring.inverse (1 - (ω ^ k) • A†)‖ * ‖S₂‖ := by
              rw [norm_smul, hω_pow_norm, one_mul]
        _ ≤ ‖S₁‖ * (‖(A†) ^ (n + 1)‖ * ‖Ring.inverse (1 - (ω ^ k) • A†)‖) * ‖S₂‖ := by
              gcongr; exact norm_mul_le _ _
        _ ≤ ‖S₁‖ * (‖A‖ ^ (n + 1) * (1 - ‖A‖)⁻¹) * ‖S₂‖ := by gcongr
        _ = ‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖)) := by rw [div_eq_mul_inv]; ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N,
            S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
              Ring.inverse (1 - (ω ^ k) • A†))) * S₂‖
        ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖S₁ * ((ω ^ k) ^ (n + 2) • ((A†) ^ (n + 1) *
              Ring.inverse (1 - (ω ^ k) • A†))) * S₂‖ := by gcongr; exact norm_sum_le _ _
      _ ≤ (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N,
            (‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖))) := by gcongr with k hk; exact hterm k hk
      _ = ‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖)) := by
            simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  -- Conclude `avg n → T` as `n → ∞`, so `T ∈ closure (convexHull ℝ unitary)`.
  have htend_rhs : Tendsto (fun n : ℕ ↦ ‖S₁‖ * ‖S₂‖ * (‖A‖ ^ (n + 1) / (1 - ‖A‖)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ‖A‖ ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA).comp (tendsto_add_atTop_nat 1)
    have h1 := (hpow.div_const (1 - ‖A‖)).const_mul (‖S₁‖ * ‖S₂‖)
    simpa only [zero_div, mul_zero] using h1
  have htend_norm : Tendsto (fun n : ℕ ↦ ‖avg n - T‖) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ norm_nonneg _) hbound htend_rhs
  have htend : Tendsto avg atTop (𝓝 T) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

/-- **Russo–Dye theorem.** The closed operator-norm unit ball `Metric.closedBall (0 : H →L[ℂ] H) 1`
is contained in the closure of the real convex hull of `unitary (H →L[ℂ] H)`. -/
theorem closedBall_subset_closure_convexHull_unitary :
    Metric.closedBall (0 : H →L[ℂ] H) 1 ⊆
      closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  intro T hT
  rw [mem_closedBall_zero_iff] at hT
  let seq : ℕ → H →L[ℂ] H := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) • T
  have hmem : ∀ n : ℕ, seq n ∈ closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) :=
      fun n ↦ by
    refine mem_closure_convexHull_unitary_of_norm_lt_one ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr hpos
    have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hinv_lt.le)]
    nlinarith [norm_nonneg T]
  have htend : Tendsto seq atTop (𝓝 T) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcoef : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa only [one_smul] using hcoef.smul (tendsto_const_nhds (x := T))
  exact isClosed_closure.mem_of_tendsto htend (Eventually.of_forall hmem)

/-- **Russo–Dye equality.** The closure of the real convex hull of the unitary operators in
`H →L[ℂ] H` equals the closed operator-norm unit ball `Metric.closedBall (0 : H →L[ℂ] H) 1`. -/
theorem closure_convexHull_unitary_eq_closedBall :
    closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) =
      Metric.closedBall (0 : H →L[ℂ] H) 1 := by
  refine subset_antisymm ?_ closedBall_subset_closure_convexHull_unitary
  refine closure_minimal (convexHull_min ?_ (convex_closedBall (0 : H →L[ℂ] H) 1))
    isClosed_closedBall
  intro U hU
  exact mem_closedBall_zero_iff.mpr (isMaximalPartialIsometry_of_mem_unitary hU).norm_le_one

/-! ### Operator-Norm Contractivity and Isometry from Unitary or Maximal-Partial-Isometry Maps -/

/-- By the Russo–Dye theorem, any continuous `ℝ`-linear map `Ψ : (H →L[ℂ] H) →ₗ[ℝ] (H →L[ℂ] H)`
sending every unitary operator into the closed unit ball is a contraction (`‖Ψ A‖ ≤ ‖A‖`). -/
theorem opNorm_le_of_maps_unitary_to_closedBall (Ψ : (H →L[ℂ] H) →ₗ[ℝ] (H →L[ℂ] H))
    (hcont : Continuous Ψ)
    (hunit : ∀ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) → ‖Ψ U‖ ≤ 1) (A : H →L[ℂ] H) :
    ‖Ψ A‖ ≤ ‖A‖ := by
  have hball : ∀ B : H →L[ℂ] H, ‖B‖ ≤ 1 → ‖Ψ B‖ ≤ 1 := fun B hB ↦ by
    have hmem : B ∈ closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) :=
      closedBall_subset_closure_convexHull_unitary (mem_closedBall_zero_iff.mpr hB)
    have hpre : convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) ⊆
        Ψ ⁻¹' Metric.closedBall (0 : H →L[ℂ] H) 1 := by
      refine convexHull_min (fun U hU ↦ mem_closedBall_zero_iff.mpr (hunit U hU)) ?_
      exact (convex_closedBall (0 : H →L[ℂ] H) 1).linear_preimage Ψ
    have hclos : closure (convexHull ℝ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H))) ⊆
        Ψ ⁻¹' Metric.closedBall (0 : H →L[ℂ] H) 1 :=
      closure_minimal hpre (isClosed_closedBall.preimage hcont)
    exact mem_closedBall_zero_iff.mp (hclos hmem)
  by_cases hA : A = 0
  · simp [hA]
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
    have hunitA : ‖‖A‖⁻¹ • A‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have h1 := hball (‖A‖⁻¹ • A) hunitA
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos, mul_one] at h1
    exact h1

/-- Any bicontinuous `ℝ`-linear bijection `Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)` such that both `Ψ`
and `Ψ.symm` send unitaries into the closed unit ball is an operator-norm isometry. -/
theorem opNorm_eq_of_maps_unitary_to_closedBall (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hcont : Continuous Ψ) (hcont_inv : Continuous Ψ.symm)
    (hunit : ∀ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) → ‖Ψ U‖ ≤ 1)
    (hunit_inv : ∀ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) → ‖Ψ.symm U‖ ≤ 1)
    (A : H →L[ℂ] H) : ‖Ψ A‖ = ‖A‖ := by
  refine le_antisymm
    (opNorm_le_of_maps_unitary_to_closedBall Ψ.toLinearMap hcont hunit A) ?_
  have hback := opNorm_le_of_maps_unitary_to_closedBall Ψ.symm.toLinearMap hcont_inv hunit_inv (Ψ A)
  simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] using hback

/-- Any bicontinuous `ℝ`-linear bijection `Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H)` preserving maximal
partial isometries (`(Ψ U).IsMaximalPartialIsometry ↔ U.IsMaximalPartialIsometry`) is an
operator-norm isometry. -/
theorem opNorm_eq_of_maps_maximalPartialIsometry (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hcont : Continuous Ψ) (hcont_inv : Continuous Ψ.symm)
    (hmpi : ∀ U : H →L[ℂ] H, (Ψ U).IsMaximalPartialIsometry ↔ U.IsMaximalPartialIsometry)
    (A : H →L[ℂ] H) : ‖Ψ A‖ = ‖A‖ := by
  refine opNorm_eq_of_maps_unitary_to_closedBall Ψ hcont hcont_inv ?_ ?_ A
  · intro U hU
    exact ((hmpi U).mpr (isMaximalPartialIsometry_of_mem_unitary hU)).norm_le_one
  · intro U hU
    have hmpi_symm : (Ψ.symm U).IsMaximalPartialIsometry := by
      rw [← hmpi (Ψ.symm U), Ψ.apply_symm_apply]
      exact isMaximalPartialIsometry_of_mem_unitary hU
    exact hmpi_symm.norm_le_one

end RussoDye

end ContinuousLinearMap
