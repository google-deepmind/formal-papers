module

public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Complex.Polynomial.GaussLucas

/-!
# Sendov's Conjecture, Critical-Point Radii, and Gauss--Lucas Bounds

This module develops the mathematical foundations for Sendov's conjecture over normed fields and
$\mathbb{C}$, organizing unit-disk root loci, Sendov bounds, the directed root-to-critical-point
radius, canonical open-conjecture predicates, and unconditional results in Lean with standard
axioms:

1. **Unit-disk root loci (`Polynomial.HasUnitDiskRoots`)**:
   `f.HasUnitDiskRoots` holds when every root `z : K` of `f : K[X]` satisfies `‖z‖ ≤ 1`, with
   scaling invariance, monomial and linear-factor characterizations, and multiplicativity over
   products and finite linear factorizations.
2. **Sendov bounds (`Polynomial.SatisfiesSendovBound`)**:
   `f.SatisfiesSendovBound r` asserts that every root `z` of `f` lies within distance `r` of at
   least one root `w` of `f.derivative`, with radius monotonicity, scaling invariance, and the
   closed-ball reformulation.
3. **Critical-point radius (`Polynomial.sendovRadius`)**:
   the minimax distance `sSup ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) ''
   f.rootSet K)`, proved unconditionally nonnegative and invariant under nonzero scalar multiples,
   and shown over any algebraically closed normed field of characteristic zero with
   `2 ≤ f.natDegree` to satisfy root-set finiteness/nonemptiness, exact threshold equivalence
   (`Polynomial.sendovRadius_le_iff` for all `r : ℝ`, `Polynomial.lt_sendovRadius_iff`), minimax
   attainment (`Polynomial.exists_isRoot_forall_sendovRadius_le_and_exists_eq`), and equality
   characterization (`Polynomial.sendovRadius_eq_iff`).
4. **Canonical conjecture predicates
   (`Polynomial.SendovConjectureAt`, `Polynomial.SendovConjecture`)**:
   fixed-degree and universal formulations of Sendov's conjecture over `ℂ`, equivalences between
   degree-indexed, non-monic, and linear-factor product formulations, and the conditional bound
   `Polynomial.sendovRadius_le_one_of_sendovConjecture`.
5. **Unconditional theorems under standard Lean axioms**:
   degree-`1` failure (`Polynomial.not_sendovConjectureAt_one`), the Gauss--Lucas radius-`2` bound
   (`Polynomial.satisfiesSendovBound_two_of_hasUnitDiskRoots`,
   `Polynomial.sendovRadius_le_two_of_hasUnitDiskRoots`), complete resolution in degree `2`
   (`Polynomial.satisfiesSendovBound_one_of_natDegree_eq_two`, `Polynomial.sendovConjectureAt_two`),
   and exact extremal radii on `X ^ n - 1` and `X ^ n` (`Polynomial.sendovRadius_X_pow_sub_one`,
   `Polynomial.sendovRadius_X_pow`).

## Main declarations

* `Polynomial.HasUnitDiskRoots`, `Polynomial.hasUnitDiskRoots_def`,
  `Polynomial.hasUnitDiskRoots_C_mul`, `Polynomial.hasUnitDiskRoots_X_pow`,
  `Polynomial.hasUnitDiskRoots_X`, `Polynomial.hasUnitDiskRoots_X_sub_C_iff`,
  `Polynomial.hasUnitDiskRoots_mul_iff`, `Polynomial.hasUnitDiskRoots_prod_X_sub_C_iff`.
* `Polynomial.SatisfiesSendovBound`, `Polynomial.satisfiesSendovBound_def`,
  `Polynomial.SatisfiesSendovBound.mono`, `Polynomial.satisfiesSendovBound_C_mul_iff`,
  `Polynomial.satisfiesSendovBound_iff_mem_closedBall`.
* `Polynomial.sendovRadius`, `Polynomial.sendovRadius_def`, `Polynomial.sendovRadius_nonneg`,
  `Polynomial.sendovRadius_C_mul`, `Polynomial.rootSet_nonempty`,
  `Polynomial.rootSet_derivative_nonempty`, `Polynomial.sendovRadius_le_iff`,
  `Polynomial.lt_sendovRadius_iff`,
  `Polynomial.exists_isRoot_forall_sendovRadius_le_and_exists_eq`, `Polynomial.sendovRadius_eq_iff`.
* `Polynomial.SendovConjectureAt`, `Polynomial.SendovConjecture`,
  `Polynomial.sendovConjectureAt_def`, `Polynomial.sendovConjecture_def`,
  `Polynomial.sendovConjecture_iff_forall_at`, `Polynomial.sendovConjecture_iff_nonmonic`,
  `Polynomial.sendovConjecture_iff_prod_X_sub_C`,
  `Polynomial.sendovRadius_le_one_of_sendovConjecture`.
* `Polynomial.not_sendovConjectureAt_one`,
  `Polynomial.satisfiesSendovBound_two_of_hasUnitDiskRoots`,
  `Polynomial.sendovRadius_le_two_of_hasUnitDiskRoots`,
  `Polynomial.satisfiesSendovBound_one_of_natDegree_eq_two`, `Polynomial.sendovConjectureAt_two`,
  `Polynomial.sendovRadius_X_pow_sub_one`, `Polynomial.sendovRadius_X_pow`.

## References

* Daebeom Choi, Seewoo Lee, *Non-archimedean Sendov's Conjecture*, arXiv:2106.11155 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section UnitDiskRoots

variable {K : Type*} [NormedField K]

/-- A polynomial `f : K[X]` over a normed field `K` has unit-disk roots if every root `z : K` of
`f` satisfies `‖z‖ ≤ 1`. -/
def HasUnitDiskRoots (f : K[X]) : Prop :=
  ∀ z : K, f.IsRoot z → ‖z‖ ≤ 1

/-- Unfolding characterization of `Polynomial.HasUnitDiskRoots`. -/
theorem hasUnitDiskRoots_def (f : K[X]) :
    f.HasUnitDiskRoots ↔ ∀ z : K, f.IsRoot z → ‖z‖ ≤ 1 :=
  Iff.rfl

/-- Multiplying a polynomial by a nonzero scalar preserves `HasUnitDiskRoots`. -/
@[simp, grind =]
theorem hasUnitDiskRoots_C_mul {c : K} (hc : c ≠ 0) (f : K[X]) :
    (C c * f).HasUnitDiskRoots ↔ f.HasUnitDiskRoots := by
  simp only [hasUnitDiskRoots_def, IsRoot.def, eval_mul, eval_C, mul_eq_zero, hc, false_or]

/-- Every monomial `X ^ n` has unit-disk roots (`0` is its sole possible root). -/
theorem hasUnitDiskRoots_X_pow (n : ℕ) : (X ^ n : K[X]).HasUnitDiskRoots := by
  intro z hz
  rcases eq_or_ne n 0 with rfl | hn
  · simp [IsRoot.def] at hz
  · rw [IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff hn] at hz
    simp [hz]

/-- The indeterminate `X` has unit-disk roots. -/
@[simp]
theorem hasUnitDiskRoots_X : (X : K[X]).HasUnitDiskRoots := by
  simpa using hasUnitDiskRoots_X_pow (K := K) 1

/-- A linear polynomial `X - C a` has unit-disk roots if and only if `‖a‖ ≤ 1`. -/
@[simp, grind =]
theorem hasUnitDiskRoots_X_sub_C_iff (a : K) :
    (X - C a).HasUnitDiskRoots ↔ ‖a‖ ≤ 1 := by
  simp only [hasUnitDiskRoots_def, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero,
    forall_eq]

/-- A product `f * g` over a normed field has unit-disk roots if and only if both `f` and `g`
have unit-disk roots. -/
theorem hasUnitDiskRoots_mul_iff (f g : K[X]) :
    (f * g).HasUnitDiskRoots ↔ f.HasUnitDiskRoots ∧ g.HasUnitDiskRoots := by
  simp only [hasUnitDiskRoots_def, IsRoot.def, eval_mul, mul_eq_zero, or_imp, forall_and]

/-- A finite product `∏ i ∈ s, (X - C (z i))` has unit-disk roots if and only if `‖z i‖ ≤ 1` for
every `i ∈ s`. -/
theorem hasUnitDiskRoots_prod_X_sub_C_iff {ι : Type*} (s : Finset ι) (z : ι → K) :
    (∏ i ∈ s, (X - C (z i))).HasUnitDiskRoots ↔ ∀ i ∈ s, ‖z i‖ ≤ 1 := by
  simp only [hasUnitDiskRoots_def, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff, eval_sub,
    eval_X, eval_C, sub_eq_zero]
  exact ⟨fun h i hi ↦ h (z i) ⟨i, hi, rfl⟩,
    fun h w ⟨i, hi, hw⟩ ↦ hw ▸ h i hi⟩

end UnitDiskRoots

section SendovBound

variable {K : Type*} [NormedField K]

/-- A polynomial `f : K[X]` satisfies the Sendov bound at radius `r : ℝ` if every root `z : K` of
`f` lies within distance `r` of some root `w : K` of `f.derivative`. -/
def SatisfiesSendovBound (f : K[X]) (r : ℝ) : Prop :=
  ∀ z : K, f.IsRoot z → ∃ w : K, f.derivative.IsRoot w ∧ ‖w - z‖ ≤ r

/-- Unfolding characterization of `Polynomial.SatisfiesSendovBound`. -/
theorem satisfiesSendovBound_def (f : K[X]) (r : ℝ) :
    f.SatisfiesSendovBound r ↔
      ∀ z : K, f.IsRoot z → ∃ w : K, f.derivative.IsRoot w ∧ ‖w - z‖ ≤ r :=
  Iff.rfl

/-- Monotonicity of `Polynomial.SatisfiesSendovBound` in the radius parameter `r`. -/
theorem SatisfiesSendovBound.mono {f : K[X]} {r₁ r₂ : ℝ} (h : f.SatisfiesSendovBound r₁)
    (hr : r₁ ≤ r₂) : f.SatisfiesSendovBound r₂ :=
  fun z hz ↦ let ⟨w, hw, hle⟩ := h z hz; ⟨w, hw, hle.trans hr⟩

/-- Multiplying a polynomial by a nonzero scalar preserves `Polynomial.SatisfiesSendovBound`. -/
@[simp, grind =]
theorem satisfiesSendovBound_C_mul_iff {c : K} (hc : c ≠ 0) (f : K[X]) (r : ℝ) :
    (C c * f).SatisfiesSendovBound r ↔ f.SatisfiesSendovBound r := by
  simp only [satisfiesSendovBound_def, derivative_C_mul, IsRoot.def, eval_mul, eval_C,
    mul_eq_zero, hc, false_or]

/-- Equivalence between `Polynomial.SatisfiesSendovBound` and membership of a critical point in
the closed metric ball `Metric.closedBall z r` around each root `z`. -/
theorem satisfiesSendovBound_iff_mem_closedBall (f : K[X]) (r : ℝ) :
    f.SatisfiesSendovBound r ↔
      ∀ z : K, f.IsRoot z → ∃ w : K, f.derivative.IsRoot w ∧ w ∈ Metric.closedBall z r := by
  simp only [satisfiesSendovBound_def, Metric.mem_closedBall, dist_eq_norm]

end SendovBound

section SendovRadius

/-- The directed root-to-critical-point Hausdorff radius (Sendov radius) of a polynomial `f : K[X]`
over a normed field `K`:
`sup_{z ∈ f.rootSet K} inf_{w ∈ f.derivative.rootSet K} ‖w - z‖`. -/
noncomputable def sendovRadius {K : Type*} [NormedField K] (f : K[X]) : ℝ :=
  sSup ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K)

/-- Unfolding equation for `Polynomial.sendovRadius`. -/
theorem sendovRadius_def {K : Type*} [NormedField K] (f : K[X]) :
    f.sendovRadius =
      sSup ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K) :=
  rfl

/-- Unconditionally over any normed field `K` and any polynomial `f : K[X]`,
`0 ≤ f.sendovRadius`. -/
theorem sendovRadius_nonneg {K : Type*} [NormedField K] (f : K[X]) : 0 ≤ f.sendovRadius := by
  rw [sendovRadius_def]
  have hinf_nonneg : ∀ z : K, 0 ≤ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) := by
    intro z
    by_cases hne : ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K).Nonempty
    · exact le_csInf hne fun x hx ↦ by
        rcases hx with ⟨w, -, rfl⟩
        exact norm_nonneg _
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  by_cases hf : (f.rootSet K).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hf
    have hbdd : BddAbove
        ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K) :=
      ((f.rootSet_finite K).image _).bddAbove
    exact (hinf_nonneg z₀).trans (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hf, Set.image_empty, Real.sSup_empty]

private lemma rootSet_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (f : K[X]) :
    (C c * f).rootSet K = f.rootSet K := by
  ext z
  by_cases hf : f = 0
  · simp [hf]
  · have hcf : C c * f ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hf
    simp [mem_rootSet_of_ne, hcf, hf, hc]

/-- Multiplying a polynomial by a nonzero scalar preserves `Polynomial.sendovRadius`. -/
@[simp, grind =]
theorem sendovRadius_C_mul {K : Type*} [NormedField K] {c : K} (hc : c ≠ 0) (f : K[X]) :
    (C c * f).sendovRadius = f.sendovRadius := by
  rw [sendovRadius_def, sendovRadius_def, derivative_C_mul, rootSet_C_mul hc, rootSet_C_mul hc]

/-- Over an algebraically closed field `K`, every polynomial of degree at least `1` has a nonempty
root set in `K`. -/
theorem rootSet_nonempty {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) : (f.rootSet K).Nonempty := by
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f hdeg.ne'
  exact ⟨z, (mem_rootSet_of_ne hne).mpr (by simpa using hz)⟩

/-- Over an algebraically closed field `K` of characteristic `0`, every polynomial of degree at
least `2` has a nonempty critical-point set `(f.derivative.rootSet K)`. -/
theorem rootSet_derivative_nonempty {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {f : K[X]} (hf : 2 ≤ f.natDegree) : (f.derivative.rootSet K).Nonempty := by
  apply rootSet_nonempty
  rw [natDegree_derivative]
  omega

private lemma ne_zero_of_two_le_natDegree {K : Type*} [Semiring K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) : f ≠ 0 := by
  intro h0
  simp [h0] at hf

private lemma derivative_ne_zero_of_two_le_natDegree {K : Type*} [Field K] [CharZero K]
    {f : K[X]} (hf : 2 ≤ f.natDegree) : f.derivative ≠ 0 := by
  rw [derivative_ne_zero]
  omega

private lemma mem_rootSet_iff_isRoot {K : Type*} [Field K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) {z : K} :
    z ∈ f.rootSet K ↔ f.IsRoot z := by
  rw [mem_rootSet_of_ne (ne_zero_of_two_le_natDegree hf), coe_aeval_eq_eval, IsRoot.def]

private lemma mem_rootSet_derivative_iff_isRoot {K : Type*} [Field K] [CharZero K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) {w : K} :
    w ∈ f.derivative.rootSet K ↔ f.derivative.IsRoot w := by
  rw [mem_rootSet_of_ne (derivative_ne_zero_of_two_le_natDegree hf), coe_aeval_eq_eval,
    IsRoot.def]

section Attainment

variable {K : Type*} [NormedField K] [IsAlgClosed K] [CharZero K] {f : K[X]}

private lemma sInf_dist_mem (hf : 2 ≤ f.natDegree) (z : K) :
    sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) ∈
      (fun w ↦ ‖w - z‖) '' f.derivative.rootSet K :=
  ((rootSet_derivative_nonempty hf).image _).csInf_mem ((f.derivative.rootSet_finite K).image _)

private lemma sInf_dist_le_iff (hf : 2 ≤ f.natDegree) (z : K) (r : ℝ) :
    sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) ≤ r ↔
      ∃ w : K, f.derivative.IsRoot w ∧ ‖w - z‖ ≤ r := by
  constructor
  · intro hle
    obtain ⟨w, hw, heq⟩ := sInf_dist_mem hf z
    exact ⟨w, (mem_rootSet_derivative_iff_isRoot hf).mp hw, heq.trans_le hle⟩
  · rintro ⟨w, hw, hle⟩
    have hbdd : BddBelow ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) :=
      ((f.derivative.rootSet_finite K).image _).bddBelow
    exact (csInf_le hbdd ⟨w, (mem_rootSet_derivative_iff_isRoot hf).mpr hw, rfl⟩).trans hle

/-- Over an algebraically closed normed field of characteristic `0`, for `2 ≤ f.natDegree` and
every `r : ℝ`, `f.sendovRadius ≤ r` if and only if `f.SatisfiesSendovBound r`. -/
theorem sendovRadius_le_iff (hf : 2 ≤ f.natDegree) {r : ℝ} :
    f.sendovRadius ≤ r ↔ f.SatisfiesSendovBound r := by
  let S := (fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K
  have hS_ne : S.Nonempty := (rootSet_nonempty (by omega : 1 ≤ f.natDegree)).image _
  have hS_bdd : BddAbove S := ((f.rootSet_finite K).image _).bddAbove
  rw [sendovRadius_def, csSup_le_iff hS_bdd hS_ne, satisfiesSendovBound_def]
  constructor
  · intro h z hz
    exact (sInf_dist_le_iff hf z r).mp (h _ ⟨z, (mem_rootSet_iff_isRoot hf).mpr hz, rfl⟩)
  · rintro h _ ⟨z, hz, rfl⟩
    exact (sInf_dist_le_iff hf z r).mpr (h z ((mem_rootSet_iff_isRoot hf).mp hz))

/-- Over an algebraically closed normed field of characteristic `0`, for `2 ≤ f.natDegree` and
every `r : ℝ`, `r < f.sendovRadius` if and only if some root `z` of `f` has `r < ‖w - z‖` for
every critical point `w` of `f`. -/
theorem lt_sendovRadius_iff (hf : 2 ≤ f.natDegree) {r : ℝ} :
    r < f.sendovRadius ↔
      ∃ z : K, f.IsRoot z ∧ ∀ w : K, f.derivative.IsRoot w → r < ‖w - z‖ := by
  rw [← not_le, sendovRadius_le_iff hf, satisfiesSendovBound_def]
  push Not
  rfl

/-- Over an algebraically closed normed field of characteristic `0` and for `2 ≤ f.natDegree`,
the Sendov radius `f.sendovRadius` is attained by a root `z` of `f` and a critical point `w` of
`f` minimizing `‖w - z‖`. -/
theorem exists_isRoot_forall_sendovRadius_le_and_exists_eq (hf : 2 ≤ f.natDegree) :
    ∃ z : K, f.IsRoot z ∧
      (∀ w : K, f.derivative.IsRoot w → f.sendovRadius ≤ ‖w - z‖) ∧
      ∃ w : K, f.derivative.IsRoot w ∧ ‖w - z‖ = f.sendovRadius := by
  let S := (fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K
  have hS_ne : S.Nonempty := (rootSet_nonempty (by omega : 1 ≤ f.natDegree)).image _
  have hS_fin : S.Finite := (f.rootSet_finite K).image _
  obtain ⟨z, hz, hz_eq⟩ := hS_ne.csSup_mem hS_fin
  rw [← sendovRadius_def] at hz_eq
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := sInf_dist_mem hf z
  have hbdd : BddBelow ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) :=
    ((f.derivative.rootSet_finite K).image _).bddBelow
  refine ⟨z, (mem_rootSet_iff_isRoot hf).mp hz, fun w hw ↦ ?_, w₀,
    (mem_rootSet_derivative_iff_isRoot hf).mp hw₀, ?_⟩
  · rw [← hz_eq]
    exact csInf_le hbdd ⟨w, (mem_rootSet_derivative_iff_isRoot hf).mpr hw, rfl⟩
  · dsimp only at hz_eq hw₀_eq
    rw [hw₀_eq, hz_eq]

/-- Over an algebraically closed normed field of characteristic `0` and for `2 ≤ f.natDegree`,
`f.sendovRadius = r` if and only if `f` satisfies the Sendov bound at radius `r` and some root `z`
of `f` is at distance at least `r` from every critical point of `f`. -/
theorem sendovRadius_eq_iff (hf : 2 ≤ f.natDegree) {r : ℝ} :
    f.sendovRadius = r ↔ f.SatisfiesSendovBound r ∧
      ∃ z : K, f.IsRoot z ∧ ∀ w : K, f.derivative.IsRoot w → r ≤ ‖w - z‖ := by
  constructor
  · rintro rfl
    obtain ⟨z, hz, hle, -⟩ := exists_isRoot_forall_sendovRadius_le_and_exists_eq hf
    exact ⟨(sendovRadius_le_iff hf).mp le_rfl, z, hz, hle⟩
  · rintro ⟨hbound, z, hz, hge⟩
    refine le_antisymm ((sendovRadius_le_iff hf).mpr hbound) ?_
    have hinf : r ≤ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K) := by
      refine le_csInf ((rootSet_derivative_nonempty hf).image _) ?_
      rintro x ⟨w, hw, rfl⟩
      exact hge w ((mem_rootSet_derivative_iff_isRoot hf).mp hw)
    have hbdd : BddAbove
        ((fun z ↦ sInf ((fun w ↦ ‖w - z‖) '' f.derivative.rootSet K)) '' f.rootSet K) :=
      ((f.rootSet_finite K).image _).bddAbove
    exact hinf.trans (le_csSup hbdd ⟨z, (mem_rootSet_iff_isRoot hf).mpr hz, rfl⟩)

end Attainment

end SendovRadius

section Conjecture

/-- **Degree-`n` Sendov conjecture**: every monic polynomial `f : ℂ[X]` of degree `n` whose roots
all lie in the closed unit disk satisfies `f.SatisfiesSendovBound 1`.

Proven unconditionally for `n ≤ 8` (Brown--Xiang, *J. Math. Anal. Appl.* 232 (1999), 272--292)
and for all sufficiently large `n` (Tao, *Forum Math. Pi* 10 (2022), arXiv:2012.04125). -/
def SendovConjectureAt (n : ℕ) : Prop :=
  ∀ f : ℂ[X], f.Monic → f.natDegree = n → f.HasUnitDiskRoots → f.SatisfiesSendovBound 1

/-- Unfolding characterization of `Polynomial.SendovConjectureAt`. -/
theorem sendovConjectureAt_def (n : ℕ) :
    SendovConjectureAt n ↔
      ∀ f : ℂ[X], f.Monic → f.natDegree = n → f.HasUnitDiskRoots → f.SatisfiesSendovBound 1 :=
  Iff.rfl

/-- **Sendov's conjecture** (Marden, *Amer. Math. Monthly* 90 (1983), 267--276): every monic
complex polynomial `f : ℂ[X]` of degree at least `2` with all roots in the closed unit disk
has at least one critical point within distance `1` of each of its roots. -/
def SendovConjecture : Prop :=
  ∀ f : ℂ[X], f.Monic → 2 ≤ f.natDegree → f.HasUnitDiskRoots → f.SatisfiesSendovBound 1

/-- Unfolding characterization of `Polynomial.SendovConjecture`. -/
theorem sendovConjecture_def :
    SendovConjecture ↔
      ∀ f : ℂ[X], f.Monic → 2 ≤ f.natDegree → f.HasUnitDiskRoots → f.SatisfiesSendovBound 1 :=
  Iff.rfl

/-- `Polynomial.SendovConjecture` holds if and only if `Polynomial.SendovConjectureAt n` holds for
every `n ≥ 2`. -/
theorem sendovConjecture_iff_forall_at :
    SendovConjecture ↔ ∀ n : ℕ, 2 ≤ n → SendovConjectureAt n :=
  ⟨fun h _ hn f hmon hdeg hroots ↦ h f hmon (by omega) hroots,
    fun h f hmon hdeg hroots ↦ h f.natDegree hdeg f hmon rfl hroots⟩

/-- `Polynomial.SendovConjecture` is equivalent to its formulation for arbitrary (not necessarily
monic) complex polynomials of degree at least `2` with unit-disk roots. -/
theorem sendovConjecture_iff_nonmonic :
    SendovConjecture ↔
      ∀ f : ℂ[X], 2 ≤ f.natDegree → f.HasUnitDiskRoots → f.SatisfiesSendovBound 1 := by
  refine ⟨fun h f hf hroots ↦ ?_, fun h f _ hf hroots ↦ h f hf hroots⟩
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hinv : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
  let g : ℂ[X] := C f.leadingCoeff⁻¹ * f
  have hg_monic : g.Monic := by
    simpa [g, mul_comm] using monic_mul_leadingCoeff_inv hf0
  have hg_deg : 2 ≤ g.natDegree := by
    simpa [g, natDegree_C_mul hinv] using hf
  have hg_roots : g.HasUnitDiskRoots := (hasUnitDiskRoots_C_mul hinv f).mpr hroots
  exact (satisfiesSendovBound_C_mul_iff hinv f 1).mp (h g hg_monic hg_deg hg_roots)

/-- `Polynomial.SendovConjecture` is equivalent to the explicit linear-factor product formulation
indexed by tuples `z : Fin n → ℂ` with `‖z k‖ ≤ 1`. -/
theorem sendovConjecture_iff_prod_X_sub_C :
    SendovConjecture ↔
      ∀ (n : ℕ), 2 ≤ n → ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ ≤ 1) →
        ∀ k : Fin n, ∃ w : ℂ,
          (∏ i : Fin n, (X - C (z i))).derivative.IsRoot w ∧ ‖w - z k‖ ≤ 1 := by
  constructor
  · intro h n hn z hz k
    let f : ℂ[X] := ∏ i : Fin n, (X - C (z i))
    have hf_monic : f.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (z i)
    have hf_deg : 2 ≤ f.natDegree := by
      have hdeg : f.natDegree = n := by
        simp [f]
      omega
    have hf_roots : f.HasUnitDiskRoots :=
      (hasUnitDiskRoots_prod_X_sub_C_iff Finset.univ z).mpr fun i _ ↦ hz i
    have hzk : f.IsRoot (z k) := by
      rw [IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    exact h f hf_monic hf_deg hf_roots (z k) hzk
  · intro h f hmon hf_deg hroots z₀ hz₀
    have hf0 : f ≠ 0 := hmon.ne_zero
    have hcard : f.roots.card = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
    let e : Fin f.natDegree ≃ f.roots.ToType :=
      Fintype.equivOfCardEq (by simp [hcard])
    let r : Fin f.natDegree → ℂ := fun i ↦ (e i).1
    have hmult : Finset.univ.val.map r = f.roots := by
      have h1 : Finset.univ.val.map r =
          (Finset.univ.val.map e).map (fun x : f.roots.ToType ↦ (x : ℂ)) := by
        rw [Multiset.map_map]
        rfl
      rw [h1, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]
    have hprod : ∏ i : Fin f.natDegree, (X - C (r i)) = f := by
      rw [Finset.prod_eq_multiset_prod,
        show Finset.univ.val.map (fun i ↦ X - C (r i)) =
          (Finset.univ.val.map r).map (fun a ↦ X - C a) by rw [Multiset.map_map]; rfl,
        hmult, ← (IsAlgClosed.splits f).eq_prod_roots_of_monic hmon]
    have hr_bound : ∀ k : Fin f.natDegree, ‖r k‖ ≤ 1 := fun k ↦
      hroots (r k) ((mem_roots hf0).mp (hmult ▸ Multiset.mem_map_of_mem r (Finset.mem_univ k)))
    obtain ⟨k, -, hzk⟩ := Multiset.mem_map.mp (hmult ▸ (mem_roots hf0).mpr hz₀)
    obtain ⟨w, hw, hle⟩ := h f.natDegree hf_deg r hr_bound k
    rw [hprod] at hw
    rw [hzk] at hle
    exact ⟨w, hw, hle⟩

/-- Conditional on `Polynomial.SendovConjecture`, every complex polynomial of degree at least `2`
with unit-disk roots has Sendov radius at most `1`. -/
theorem sendovRadius_le_one_of_sendovConjecture (h : SendovConjecture) {f : ℂ[X]}
    (hf : 2 ≤ f.natDegree) (hroots : f.HasUnitDiskRoots) : f.sendovRadius ≤ 1 :=
  (sendovRadius_le_iff hf).mpr ((sendovConjecture_iff_nonmonic.mp h) f hf hroots)

end Conjecture

section Unconditional

/-- The degree-`1` Sendov conjecture is false, as witnessed by `f = X : ℂ[X]`. -/
theorem not_sendovConjectureAt_one : ¬ SendovConjectureAt 1 := by
  intro h
  obtain ⟨w, hw, -⟩ :=
    h (X : ℂ[X]) monic_X natDegree_X hasUnitDiskRoots_X 0 (by simp [IsRoot.def])
  simp [IsRoot.def] at hw

/-- **Gauss--Lucas radius-`2` bound**: unconditionally under standard Lean axioms, every
complex polynomial `f : ℂ[X]` of degree at least `2` with unit-disk roots satisfies the Sendov
bound at radius `2`. -/
theorem satisfiesSendovBound_two_of_hasUnitDiskRoots {f : ℂ[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) : f.SatisfiesSendovBound 2 := by
  have hdeg_pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hd_ne : f.derivative ≠ 0 := by
    rw [derivative_ne_zero]
    omega
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  obtain ⟨w, hw⟩ := rootSet_derivative_nonempty hf
  have hsub : f.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro ζ hζ
    rw [mem_rootSet_of_ne hf_ne, coe_aeval_eq_eval] at hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hroots ζ hζ
  have hw_ball : w ∈ Metric.closedBall (0 : ℂ) 1 :=
    (convex_closedBall (0 : ℂ) 1).convexHull_subset_iff.mpr hsub
      (rootSet_derivative_subset_convexHull_rootSet hdeg_pos hw)
  rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
  rw [mem_rootSet_of_ne hd_ne, coe_aeval_eq_eval] at hw
  intro z hz
  refine ⟨w, hw, ?_⟩
  calc
    ‖w - z‖ ≤ ‖w‖ + ‖z‖ := norm_sub_le w z
    _ ≤ 1 + 1 := add_le_add hw_ball (hroots z hz)
    _ = 2 := by norm_num

/-- **Gauss--Lucas radius-`2` bound on `sendovRadius`**: unconditionally in Lean with standard
axioms, every complex polynomial `f : ℂ[X]` of degree at least `2` with unit-disk roots satisfies
`f.sendovRadius ≤ 2`. -/
theorem sendovRadius_le_two_of_hasUnitDiskRoots {f : ℂ[X]} (hf : 2 ≤ f.natDegree)
    (hroots : f.HasUnitDiskRoots) : f.sendovRadius ≤ 2 :=
  (sendovRadius_le_iff hf).mpr (satisfiesSendovBound_two_of_hasUnitDiskRoots hf hroots)

/-- **Unconditional degree-`2` Sendov bound**: every complex polynomial `f : ℂ[X]` of degree `2`
with unit-disk roots satisfies `f.SatisfiesSendovBound 1`. -/
theorem satisfiesSendovBound_one_of_natDegree_eq_two {f : ℂ[X]} (hf : f.natDegree = 2)
    (hroots : f.HasUnitDiskRoots) : f.SatisfiesSendovBound 1 := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
  have hcard : f.roots.card = 2 :=
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans hf
  obtain ⟨z₁, z₂, hroots_eq⟩ := Multiset.card_eq_two.mp hcard
  have hf_eq : f = C f.leadingCoeff * ((X - C z₁) * (X - C z₂)) := by
    conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, hroots_eq]
    simp
  have hg_roots : ((X - C z₁) * (X - C z₂)).HasUnitDiskRoots := by
    rw [hf_eq] at hroots
    exact (hasUnitDiskRoots_C_mul hlc _).mp hroots
  have hz₁ : ‖z₁‖ ≤ 1 := hg_roots z₁ (by simp [IsRoot.def])
  have hz₂ : ‖z₂‖ ≤ 1 := hg_roots z₂ (by simp [IsRoot.def])
  rw [hf_eq, satisfiesSendovBound_C_mul_iff hlc]
  intro z hz
  have hz_or : z = z₁ ∨ z = z₂ := by
    simpa [IsRoot.def, sub_eq_zero] using hz
  refine ⟨(z₁ + z₂) / 2, ?_, ?_⟩
  · simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      mul_one, IsRoot.def, eval_add, eval_sub, eval_X, eval_C]
    ring
  · rcases hz_or with hz1 | hz2
    · rw [hz1]
      have hdiff : (z₁ + z₂) / 2 - z₁ = (z₂ - z₁) / 2 := by ring
      rw [hdiff, norm_div, Complex.norm_ofNat]
      linarith [norm_sub_le z₂ z₁]
    · rw [hz2]
      have hdiff : (z₁ + z₂) / 2 - z₂ = (z₁ - z₂) / 2 := by ring
      rw [hdiff, norm_div, Complex.norm_ofNat]
      linarith [norm_sub_le z₁ z₂]

/-- **Unconditional degree-`2` Sendov conjecture**: `Polynomial.SendovConjectureAt 2` holds in
standard Lean axioms. -/
theorem sendovConjectureAt_two : SendovConjectureAt 2 :=
  fun _ _ hf_deg hroots ↦ satisfiesSendovBound_one_of_natDegree_eq_two hf_deg hroots

/-- For every `n ≥ 2`, the cyclotomic polynomial `X ^ n - 1 : ℂ[X]` has Sendov radius `1`,
showing sharpness of the conjectural bound in `Polynomial.SendovConjecture`. -/
theorem sendovRadius_X_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - 1 : ℂ[X]).sendovRadius = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hdeg : 2 ≤ (X ^ n - 1 : ℂ[X]).natDegree := by
    rw [← C_1, natDegree_X_pow_sub_C]
    exact hn
  have hderiv : (X ^ n - 1 : ℂ[X]).derivative = C (n : ℂ) * X ^ (n - 1) := by
    simp [derivative_sub, derivative_X_pow]
  rw [sendovRadius_eq_iff hdeg]
  refine ⟨fun z hz ↦ ?_, 1, ?_, fun w hw ↦ ?_⟩
  · have hzn : z ^ n = 1 := sub_eq_zero.mp (by simpa [IsRoot.def] using hz)
    have hnorm : ‖z‖ = 1 := by
      have hp : ‖z‖ ^ n = 1 := by rw [← norm_pow, hzn, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn0).mp hp
    refine ⟨0, ?_, ?_⟩
    · rw [IsRoot.def, hderiv, eval_mul, eval_C, eval_pow, eval_X, zero_pow hn1, mul_zero]
    · simp [hnorm]
  · simp [IsRoot.def]
  · rw [IsRoot.def, hderiv, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero] at hw
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hw0 : w = 0 := (pow_eq_zero_iff hn1).mp (hw.resolve_left hnC)
    simp [hw0]

/-- For every `n ≥ 2`, the monomial `X ^ n : ℂ[X]` has Sendov radius `0`. -/
theorem sendovRadius_X_pow {n : ℕ} (hn : 2 ≤ n) : (X ^ n : ℂ[X]).sendovRadius = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hdeg : 2 ≤ (X ^ n : ℂ[X]).natDegree := by
    simpa [natDegree_X_pow] using hn
  rw [sendovRadius_eq_iff hdeg]
  refine ⟨fun z hz ↦ ?_, 0, by simp [IsRoot.def, zero_pow hn0], fun w _ ↦ norm_nonneg _⟩
  have hz0 : z = 0 := (pow_eq_zero_iff hn0).mp (by simpa [IsRoot.def] using hz)
  refine ⟨0, ?_, by simp [hz0]⟩
  simp [IsRoot.def, derivative_X_pow, zero_pow hn1]

end Unconditional

end Polynomial
