module

public import PaperLib.Analysis.InnerProductSpace.NumericalRangeCompression
public import PaperLib.Analysis.Matrix.JointNumericalRange
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Operator Isotropic Cones and Real Hermitian Joint Numerical Ranges

For continuous linear operators on complex inner product spaces `H` (without finite-dimensionality
assumptions), this module develops:
1. The nonzero isotropic cone $S_0(M) = \{x \in H \setminus \{0\} : \langle x, M x \rangle = 0\}$,
   scalar invariance, and adjoint symmetry $S_0(M^*) = S_0(M)$.
2. Hausdorff's path-connectedness theorem for the isotropic unit sphere
   $\{h \in H : \|h\| = 1,\, \langle h, S h \rangle = 0\}$ of an arbitrary self-adjoint operator `S`
   on a complex Hilbert space.
3. The operator Lyubich–Markus / Au-Yeung–Tsing theorem: whenever `3 ≤ Module.rank ℂ H` (possibly
   infinite-dimensional), every pair of vectors in `M.isotropicCone` (and in the isotropic unit
   sphere) is joined by a continuous path, via isometric lifting from a `3`-dimensional span and
   `Matrix.joinedIn_isotropicCone`.
4. The real Hermitian joint numerical range
   $W_{\mathbb{R}}(T) = \{w : \iota \to \mathbb{R} \mid \exists h,\ \|h\| = 1 \land
   \forall i,\ \mathrm{Re}\,\langle T_i h, h \rangle = w_i\}$: basic equivalences, subsingleton and
   nonemptiness characterizations, identification with `Matrix.hermitianJointNumericalRange`,
   path-connectedness of complex unit spheres `Metric.sphere (0 : H) 1`, and path-connectedness /
   preconnectedness of `hermitianJointNumericalRange T`.
5. Concrete witnesses: failure of path-connectedness at rank `2` on `EuclideanSpace ℂ (Fin 2)` and
   positive rank-at-least-three witness on the infinite-dimensional Hilbert space
   `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

- `ContinuousLinearMap.isotropicCone`, `ContinuousLinearMap.isotropicCone_def`,
  `ContinuousLinearMap.mem_isotropicCone_iff`, `ContinuousLinearMap.smul_mem_isotropicCone`,
  `ContinuousLinearMap.isotropicCone_adjoint`: operator isotropic cone and basic properties.
- `ContinuousLinearMap.joinedIn_unitSphere_inner_eq_zero_of_isSelfAdjoint`,
  `ContinuousLinearMap.isPathConnected_unitSphere_inner_eq_zero_of_isSelfAdjoint`: Hausdorff
  self-adjoint isotropic unit-sphere path-connectedness.
- `ContinuousLinearMap.joinedIn_isotropicCone`,
  `ContinuousLinearMap.isPathConnected_isotropicCone_of_nonempty`,
  `ContinuousLinearMap.joinedIn_unitSphere_inner_eq_zero_of_rank_ge_three`,
  `ContinuousLinearMap.isPathConnected_unitSphere_inner_eq_zero_of_rank_ge_three`: operator
  Lyubich–Markus / Au-Yeung–Tsing path-connectedness for `3 ≤ Module.rank ℂ H`.
- `ContinuousLinearMap.hermitianJointNumericalRange`,
  `ContinuousLinearMap.hermitianJointNumericalRange_def`,
  `ContinuousLinearMap.mem_hermitianJointNumericalRange_iff`,
  `ContinuousLinearMap.mem_hermitianJointNumericalRange_iff_inner_right`,
  `ContinuousLinearMap.mem_hermitianJointNumericalRange_iff_of_isSelfAdjoint`,
  `ContinuousLinearMap.hermitianJointNumericalRange_eq_empty_of_subsingleton`,
  `ContinuousLinearMap.hermitianJointNumericalRange_nonempty_iff`,
  `ContinuousLinearMap.hermitianJointNumericalRange_toEuclideanCLM`,
  `ContinuousLinearMap.isPathConnected_unitSphere_complex`,
  `ContinuousLinearMap.isPathConnected_hermitianJointNumericalRange`,
  `ContinuousLinearMap.isPreconnected_hermitianJointNumericalRange`: real Hermitian joint numerical
  range API and connectedness.
- `ContinuousLinearMap.isotropicCone_toEuclideanCLM`,
  `ContinuousLinearMap.exists_mem_isotropicCone_not_joinedIn_fin_two`,
  `ContinuousLinearMap.not_isPathConnected_isotropicCone_single_fin_two`,
  `ContinuousLinearMap.three_le_rank_lp_two_complex`,
  `ContinuousLinearMap.aleph0_le_rank_lp_two_complex`: rank-two sharpness and
  infinite-dimensional positive witness.

## References

* Beatrice Maier, Tim Netzer, *A Note on the Carathéodory Number of the Joint Numerical Range*,
  arXiv:2409.04444 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ContinuousLinearMap

/-! ### 1. Operator Isotropic Cone and Self-Adjoint Isotropic Sphere -/

section IsotropicConeDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The nonzero isotropic cone `{x : H | x ≠ 0 ∧ ⟪x, M x⟫_ℂ = 0}` of a bounded complex linear
operator `M : H →L[ℂ] H`. -/
def isotropicCone (M : H →L[ℂ] H) : Set H :=
  {x | x ≠ 0 ∧ ⟪x, M x⟫_ℂ = 0}

/-- Definitional expansion of `ContinuousLinearMap.isotropicCone`. -/
theorem isotropicCone_def (M : H →L[ℂ] H) :
    M.isotropicCone = {x | x ≠ 0 ∧ ⟪x, M x⟫_ℂ = 0} := rfl

/-- Membership characterization for `ContinuousLinearMap.isotropicCone`. -/
@[simp, grind =]
theorem mem_isotropicCone_iff {M : H →L[ℂ] H} {x : H} :
    x ∈ M.isotropicCone ↔ x ≠ 0 ∧ ⟪x, M x⟫_ℂ = 0 := Iff.rfl

/-- `M.isotropicCone` is invariant under nonzero complex scalar multiplication. -/
theorem smul_mem_isotropicCone {M : H →L[ℂ] H} {x : H} (hx : x ∈ M.isotropicCone)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ M.isotropicCone :=
  ⟨smul_ne_zero hc hx.1, by
    rw [map_smul, inner_smul_left, inner_smul_right, hx.2, mul_zero, mul_zero]⟩

/-- On a complex Hilbert space, taking the Hilbert-space adjoint preserves the isotropic cone:
`M.adjoint.isotropicCone = M.isotropicCone`. -/
@[simp]
theorem isotropicCone_adjoint [CompleteSpace H] (M : H →L[ℂ] H) :
    M.adjoint.isotropicCone = M.isotropicCone := by
  ext x
  simp only [mem_isotropicCone_iff, adjoint_inner_right, ← inner_conj_symm x (M x),
    starRingEnd_apply, star_eq_zero]

end IsotropicConeDefs

section HausdorffSelfAdjoint

private lemma rank_real_complex_gt_one : (1 : Cardinal) < Module.rank ℝ ℂ := by
  have hli : LinearIndependent ℝ ![((1 : ℂ)), Complex.I] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := by
      simpa [Fin.sum_univ_two, Complex.real_smul] using hg
    have hg0 : g 0 = 0 := by simpa using congrArg Complex.re hsum
    have hg1 : g 1 = 0 := by simpa using congrArg Complex.im hsum
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have h2 : ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ ℂ :=
    Module.le_rank_iff.mpr ⟨![(1 : ℂ), Complex.I], hli⟩
  exact lt_of_lt_of_le (by norm_num) h2

private lemma norm_inv_smul_eq_one_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x : H} (hx : x ≠ 0) :
    ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    inv_mul_cancel₀ hpos.ne']

private lemma joinedIn_unitSphere_inner_eq_zero_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (M : H →L[ℂ] H) {h : H}
    (hh : h ∈ {x : H | ‖x‖ = 1 ∧ ⟪x, M x⟫_ℂ = 0}) {c : ℂ} (hc : ‖c‖ = 1) :
    JoinedIn {x : H | ‖x‖ = 1 ∧ ⟪x, M x⟫_ℂ = 0} h (c • h) := by
  have hpc : IsPathConnected (Metric.sphere (0 : ℂ) 1) :=
    isPathConnected_sphere rank_real_complex_gt_one (0 : ℂ) zero_le_one
  have h1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hc' : c ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hc
  have hmap := (hpc.joinedIn 1 h1 c hc').map (f := fun z : ℂ ↦ z • h)
    (Continuous.continuousOn (by fun_prop))
  rw [one_smul] at hmap
  refine hmap.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ = 1 := by simpa using hz
  exact ⟨by rw [norm_smul, hz1, hh.1, mul_one],
    (M.inner_smul_apply_self_eq_of_norm_eq_one hz1 h).trans hh.2⟩

/-- **Hausdorff single self-adjoint isotropic sphere path-connectedness**: for any self-adjoint
bounded linear operator `S : H →L[ℂ] H` on a complex Hilbert space `H`, any two unit vectors in
`{h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0}` are joined by a continuous path inside that set. -/
theorem joinedIn_unitSphere_inner_eq_zero_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    {h₀ h₁ : H} (hh₀ : h₀ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0})
    (hh₁ : h₁ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0}) :
    JoinedIn {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0} h₀ h₁ := by
  let K : Set H := {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0}
  by_cases hcol : ∃ c : ℂ, h₁ = c • h₀
  · obtain ⟨c, rfl⟩ := hcol
    have hc : ‖c‖ = 1 := by simpa [norm_smul, hh₀.1] using hh₁.1
    exact joinedIn_unitSphere_inner_eq_zero_smul S hh₀ hc
  · push Not at hcol
    let z : ℂ := ⟪h₀, S h₁⟫_ℂ
    let ω : ℂ := if z = 0 then 1 else Complex.I * star z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]
      split_ifs with hz
      · exact norm_one
      · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z), div_self hnz]
    have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
    have hωz_re : (ω * z).re = 0 := by
      dsimp only [ω]
      split_ifs with hz
      · simp [hz]
      · have hcz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        have hsq : star z * z = (‖z‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        have hprod : Complex.I * star z / (‖z‖ : ℂ) * z = Complex.I * (‖z‖ : ℂ) := by
          calc
            Complex.I * star z / (‖z‖ : ℂ) * z
                = Complex.I * (star z * z) / (‖z‖ : ℂ) := by ring
            _ = Complex.I * (‖z‖ : ℂ) ^ 2 / (‖z‖ : ℂ) := by rw [hsq]
            _ = Complex.I * (‖z‖ : ℂ) := by field_simp [hcz]
        rw [hprod]
        simp
    have hωz_sum : ω * z + star (ω * z) = 0 := by
      rw [Complex.star_def, Complex.add_conj, hωz_re]
      simp
    have hS_sym : ⟪ω • h₁, S h₀⟫_ℂ = star ⟪h₀, S (ω • h₁)⟫_ℂ := by
      calc
        ⟪ω • h₁, S h₀⟫_ℂ = ⟪S.adjoint (ω • h₁), h₀⟫_ℂ :=
          (adjoint_inner_left S h₀ (ω • h₁)).symm
        _ = ⟪S (ω • h₁), h₀⟫_ℂ := by rw [← star_eq_adjoint, hS.star_eq]
        _ = star ⟪h₀, S (ω • h₁)⟫_ℂ := (inner_conj_symm (S (ω • h₁)) h₀).symm
    have hcross : ⟪h₀, S (ω • h₁)⟫_ℂ + ⟪ω • h₁, S h₀⟫_ℂ = 0 := by
      rw [hS_sym, map_smul, inner_smul_right]
      exact hωz_sum
    let u : ℝ → H := fun t ↦ ((1 - t : ℝ) : ℂ) • h₀ + (t : ℂ) • (ω • h₁)
    have hu_ne : ∀ t : ℝ, u t ≠ 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · have hh0_eq : h₀ = 0 := by simpa [u, ht0] using ht
        exact absurd hh0_eq (by intro h0; simp [h0] at hh₀)
      · have htω : (t : ℂ) * ω ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) hω_ne
        have hvec : ((t : ℂ) * ω) • h₁ = (-((1 - t : ℝ) : ℂ)) • h₀ := by
          have hadd : ((1 - t : ℝ) : ℂ) • h₀ + ((t : ℂ) * ω) • h₁ = 0 := by
            simpa [u, smul_smul] using ht
          rw [eq_neg_of_add_eq_zero_right hadd, neg_smul]
        refine hcol (((t : ℂ) * ω)⁻¹ * (-((1 - t : ℝ) : ℂ))) ?_
        calc
          h₁ = ((t : ℂ) * ω)⁻¹ • (((t : ℂ) * ω) • h₁) := (inv_smul_smul₀ htω h₁).symm
          _ = (((t : ℂ) * ω)⁻¹ * (-((1 - t : ℝ) : ℂ))) • h₀ := by rw [hvec, smul_smul]
    have hu_iso : ∀ t : ℝ, ⟪u t, S (u t)⟫_ℂ = 0 := by
      intro t
      have hexp : ⟪u t, S (u t)⟫_ℂ =
          ((1 - t : ℝ) : ℂ) ^ 2 * ⟪h₀, S h₀⟫_ℂ +
            ((1 - t : ℝ) : ℂ) * (t : ℂ) * (⟪h₀, S (ω • h₁)⟫_ℂ + ⟪ω • h₁, S h₀⟫_ℂ) +
            (t : ℂ) ^ 2 * ⟪ω • h₁, S (ω • h₁)⟫_ℂ := by
        simp only [u, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal]
        ring
      have hωh1_iso : ⟪ω • h₁, S (ω • h₁)⟫_ℂ = 0 :=
        (S.inner_smul_apply_self_eq_of_norm_eq_one hω_norm h₁).trans hh₁.2
      rw [hexp, hh₀.2, hcross, hωh1_iso, mul_zero, mul_zero, mul_zero, add_zero, zero_add]
    let γ₀ : ℝ → H := fun t ↦ (‖u t‖ : ℂ)⁻¹ • u t
    have hu_cont : Continuous u := by fun_prop
    have hγ₀_cont : Continuous γ₀ :=
      Continuous.smul (Continuous.inv₀ (Complex.continuous_ofReal.comp hu_cont.norm)
        fun t ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hu_ne t))) hu_cont
    have hγ₀_0 : γ₀ 0 = h₀ := by
      simp [γ₀, u, hh₀.1]
    have hγ₀_1 : γ₀ 1 = ω • h₁ := by
      have hnorm_ωh1 : ‖ω • h₁‖ = 1 := by rw [norm_smul, hω_norm, hh₁.1, mul_one]
      simp [γ₀, u, hnorm_ωh1]
    have h0_to_ωh1 : JoinedIn K h₀ (ω • h₁) := by
      refine JoinedIn.ofLine hγ₀_cont.continuousOn hγ₀_0 hγ₀_1 ?_
      rintro _ ⟨t, _, rfl⟩
      have hnorm1 : ‖γ₀ t‖ = 1 := norm_inv_smul_eq_one_complex (hu_ne t)
      have hiso1 : ⟪γ₀ t, S (γ₀ t)⟫_ℂ = 0 := by
        simp only [γ₀, map_smul, inner_smul_left, inner_smul_right, hu_iso t, mul_zero]
      exact ⟨hnorm1, hiso1⟩
    exact h0_to_ωh1.trans (joinedIn_unitSphere_inner_eq_zero_smul S hh₁ hω_norm).symm

/-- Whenever `{h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0}` is nonempty for a self-adjoint operator `S` on
a complex Hilbert space `H`, it is path-connected. -/
theorem isPathConnected_unitSphere_inner_eq_zero_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hne : {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0}.Nonempty) :
    IsPathConnected {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0} :=
  let ⟨h₀, hh₀⟩ := hne
  ⟨h₀, hh₀, fun {_} hh₁ ↦ joinedIn_unitSphere_inner_eq_zero_of_isSelfAdjoint hS hh₀ hh₁⟩

end HausdorffSelfAdjoint

/-! ### 2. Operator Isotropic-Cone Path-Connectedness for `3 ≤ Module.rank ℂ H` -/

section OperatorIsotropicConePathConnected

private lemma joinedIn_isotropicCone_smul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : H →L[ℂ] H} {x : H} (hx : x ∈ M.isotropicCone)
    {c : ℂ} (hc : c ≠ 0) : JoinedIn M.isotropicCone x (c • x) := by
  have hpc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank rank_real_complex_gt_one 0
  have h1 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := by simp
  have hc' : c ∈ ({0}ᶜ : Set ℂ) := by simpa using hc
  have hmap := (hpc.joinedIn 1 h1 c hc').map (f := fun z : ℂ ↦ z • x)
    (Continuous.continuousOn (by fun_prop))
  rw [one_smul] at hmap
  refine hmap.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact smul_mem_isotropicCone hx (by simpa using hz)

/-- **Operator Lyubich–Markus / Au-Yeung–Tsing isotropic-cone path-connectedness**: on any
complex normed inner product space `H` with `3 ≤ Module.rank ℂ H` (possibly infinite-dimensional),
any two vectors in `M.isotropicCone` are joined by a continuous path inside `M.isotropicCone`. -/
theorem joinedIn_isotropicCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {M : H →L[ℂ] H} {x y : H}
    (hx : x ∈ M.isotropicCone) (hy : y ∈ M.isotropicCone) :
    JoinedIn M.isotropicCone x y := by
  by_cases hcol : ∃ c : ℂ, y = c • x
  · obtain ⟨c, rfl⟩ := hcol
    exact joinedIn_isotropicCone_smul hx (fun hc0 ↦ hy.1 (by simp [hc0]))
  · push Not at hcol
    have hxy : LinearIndependent ℂ ![x, y] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hy_eq : y = (-((g 1)⁻¹ * g 0)) • x := by
          have h1' : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hsum
          have h2 := congrArg ((g 1)⁻¹ • ·) h1'
          rw [inv_smul_smul₀ h1, smul_neg, smul_smul, ← neg_smul] at h2
          exact h2
        exact hcol _ hy_eq
      have hg0 : g 0 = 0 := by
        have h0 : g 0 • x = 0 := by simpa [hg1] using hsum
        exact (smul_eq_zero.mp h0).resolve_right hx.1
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    let U : Submodule ℂ H := Submodule.span ℂ ({x, y} : Set H)
    have hfinU : FiniteDimensional ℂ U :=
      FiniteDimensional.span_of_finite ℂ (Set.toFinite ({x, y} : Set H))
    have hrankU : Module.rank ℂ U = 2 := by
      rw [← Module.finrank_eq_rank ℂ U, Submodule.finrank_span_pair_of_linearIndependent hxy]
      norm_num
    have hz_ex : ∃ z : H, z ∉ U := by
      by_contra hnot
      push Not at hnot
      have hUtop : U = ⊤ := Submodule.eq_top_iff'.mpr hnot
      have hrankH : Module.rank ℂ H = 2 := by
        calc
          Module.rank ℂ H = Module.rank ℂ (⊤ : Submodule ℂ H) :=
            (Submodule.topEquiv (R := ℂ) (M := H)).rank_eq.symm
          _ = Module.rank ℂ U := by rw [hUtop]
          _ = 2 := hrankU
      rw [hrankH] at hH
      norm_num at hH
    obtain ⟨z, hz⟩ := hz_ex
    have hxyz : LinearIndependent ℂ ![x, y, z] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • x + g 1 • y + g 2 • z = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hg
      have hg2 : g 2 = 0 := by
        by_contra h2
        have hz_eq : z = (-((g 2)⁻¹ * g 0)) • x + (-((g 2)⁻¹ * g 1)) • y := by
          have h1 : g 2 • z = -(g 0 • x + g 1 • y) :=
            eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hsum)
          have h2' := congrArg ((g 2)⁻¹ • ·) h1
          rw [inv_smul_smul₀ h2, smul_neg, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul,
            ← neg_smul] at h2'
          exact h2'
        refine hz ?_
        rw [hz_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hxy0 : g 0 • x + g 1 • y = 0 := by simpa [hg2] using hsum
      have h01 := (Fintype.linearIndependent_iff.mp hxy) ![g 0, g 1]
        (by simpa [Fin.sum_univ_two] using hxy0)
      intro i
      fin_cases i
      · exact h01 0
      · exact h01 1
      · exact hg2
    let W : Submodule ℂ H := Submodule.span ℂ (Set.range ![x, y, z])
    have hfinW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hW : Module.finrank ℂ W = 3 := by
      dsimp only [W]
      rw [finrank_span_eq_card hxyz, Fintype.card_fin]
    let V : EuclideanSpace ℂ (Fin 3) →ₗᵢ[ℂ] H := W.euclideanIsometryOfFinrank hW
    have hxW : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
    have hyW : y ∈ W := Submodule.subset_span ⟨1, rfl⟩
    have hrangeV := Submodule.range_euclideanIsometryOfFinrank W hW
    obtain ⟨x₀, hx₀_eq⟩ : ∃ x₀ : EuclideanSpace ℂ (Fin 3), V x₀ = x := by
      have hx_range : x ∈ LinearMap.range V.toLinearMap := by rwa [hrangeV]
      simpa using hx_range
    obtain ⟨y₀, hy₀_eq⟩ : ∃ y₀ : EuclideanSpace ℂ (Fin 3), V y₀ = y := by
      have hy_range : y ∈ LinearMap.range V.toLinearMap := by rwa [hrangeV]
      simpa using hy_range
    let e : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ ⟪V (e i), M (V (e j))⟫_ℂ
    have hB_inner (u : EuclideanSpace ℂ (Fin 3)) :
        ⟪u, B.toEuclideanLin u⟫_ℂ = ⟪V u, M (V u)⟫_ℂ := by
      have hu_eq : u = ∑ i : Fin 3, u i • e i := by
        ext k
        fin_cases k <;> simp [e, Fin.sum_univ_three]
      have hLHS : ⟪u, B.toEuclideanLin u⟫_ℂ =
          ∑ i : Fin 3, star (u i) * ∑ j : Fin 3, B i j * u j := by
        simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
          Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hV_sum : V u = ∑ i : Fin 3, u i • V (e i) := by
        conv_lhs => rw [hu_eq, map_sum]
        simp only [map_smul]
      have hMV_sum : M (V u) = ∑ j : Fin 3, u j • M (V (e j)) := by
        rw [hV_sum, map_sum]
        simp only [map_smul]
      have hRHS : ⟪V u, M (V u)⟫_ℂ =
          ∑ i : Fin 3, star (u i) * ∑ j : Fin 3, B i j * u j := by
        rw [hMV_sum, hV_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right, starRingEnd_apply]
        simp only [B, Matrix.of_apply]
        ring
      exact hLHS.trans hRHS.symm
    have hx₀_cone : x₀ ∈ B.isotropicCone := by
      refine (Matrix.mem_isotropicCone_iff).mpr ⟨fun h0 ↦ hx.1 ?_, ?_⟩
      · rw [← hx₀_eq, h0, map_zero]
      · rw [hB_inner, hx₀_eq]
        exact hx.2
    have hy₀_cone : y₀ ∈ B.isotropicCone := by
      refine (Matrix.mem_isotropicCone_iff).mpr ⟨fun h0 ↦ hy.1 ?_, ?_⟩
      · rw [← hy₀_eq, h0, map_zero]
      · rw [hB_inner, hy₀_eq]
        exact hy.2
    have hjoinB := Matrix.joinedIn_isotropicCone (by norm_num : 3 ≤ Fintype.card (Fin 3))
      hx₀_cone hy₀_cone
    have hmap := hjoinB.map (f := V) V.continuous.continuousOn
    rw [hx₀_eq, hy₀_eq] at hmap
    refine hmap.mono ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [Matrix.mem_isotropicCone_iff] at hu
    refine (mem_isotropicCone_iff).mpr ⟨fun h0 ↦ hu.1 ?_, ?_⟩
    · exact norm_eq_zero.mp (by rw [← V.norm_map u, h0, norm_zero])
    · rw [← hB_inner]
      exact hu.2

/-- Whenever `3 ≤ Module.rank ℂ H` and `M.isotropicCone` is nonempty, `M.isotropicCone` is
path-connected. -/
theorem isPathConnected_isotropicCone_of_nonempty {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {M : H →L[ℂ] H}
    (hne : M.isotropicCone.Nonempty) : IsPathConnected M.isotropicCone :=
  let ⟨x, hx⟩ := hne
  ⟨x, hx, fun {_} hy ↦ joinedIn_isotropicCone hH hx hy⟩

/-- When `3 ≤ Module.rank ℂ H`, any two unit isotropic vectors of `M : H →L[ℂ] H` are joined by
a continuous path inside the isotropic unit sphere `{h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0}`. -/
theorem joinedIn_unitSphere_inner_eq_zero_of_rank_ge_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {M : H →L[ℂ] H}
    {h₀ h₁ : H} (hh₀ : h₀ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0})
    (hh₁ : h₁ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0}) :
    JoinedIn {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0} h₀ h₁ := by
  have h0_ne : h₀ ≠ 0 := fun h ↦ by simp [h] at hh₀
  have h1_ne : h₁ ≠ 0 := fun h ↦ by simp [h] at hh₁
  have hjoin := joinedIn_isotropicCone hH
    ((mem_isotropicCone_iff).mpr ⟨h0_ne, hh₀.2⟩) ((mem_isotropicCone_iff).mpr ⟨h1_ne, hh₁.2⟩)
  let normalize : H → H := fun x ↦ (‖x‖ : ℂ)⁻¹ • x
  have hcont : ContinuousOn normalize M.isotropicCone :=
    ContinuousOn.smul
      (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp continuous_norm).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx.1))
      continuousOn_id
  have hmap := hjoin.map hcont
  have hn0 : normalize h₀ = h₀ := by simp [normalize, hh₀.1]
  have hn1 : normalize h₁ = h₁ := by simp [normalize, hh₁.1]
  rw [hn0, hn1] at hmap
  refine hmap.mono ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_isotropicCone_iff] at hx
  refine ⟨norm_inv_smul_eq_one_complex hx.1, ?_⟩
  simp only [normalize, map_smul, inner_smul_left, inner_smul_right, hx.2, mul_zero]

/-- Whenever `3 ≤ Module.rank ℂ H` and `{h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0}` is nonempty, it is
path-connected. -/
theorem isPathConnected_unitSphere_inner_eq_zero_of_rank_ge_three {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (hH : (3 : Cardinal) ≤ Module.rank ℂ H)
    {M : H →L[ℂ] H} (hne : {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0}.Nonempty) :
    IsPathConnected {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0} :=
  let ⟨h₀, hh₀⟩ := hne
  ⟨h₀, hh₀, fun {_} hh₁ ↦ joinedIn_unitSphere_inner_eq_zero_of_rank_ge_three hH hh₀ hh₁⟩

end OperatorIsotropicConePathConnected

/-! ### 3. Operator Real Hermitian Joint Numerical Range -/

section HermitianJointNumericalRange

/-- The real Hermitian joint numerical range
`{w : ι → ℝ | ∃ h : H, ‖h‖ = 1 ∧ ∀ i, (⟪T i h, h⟫_ℂ).re = w i}` of a family of bounded complex
linear operators `T : ι → (H →L[ℂ] H)`. -/
def hermitianJointNumericalRange {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ι → (H →L[ℂ] H)) : Set (ι → ℝ) :=
  {w | ∃ h : H, ‖h‖ = 1 ∧ ∀ i, (⟪T i h, h⟫_ℂ).re = w i}

/-- Definitional expansion of `ContinuousLinearMap.hermitianJointNumericalRange`. -/
theorem hermitianJointNumericalRange_def {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : ι → (H →L[ℂ] H)) :
    hermitianJointNumericalRange T = {w | ∃ h : H, ‖h‖ = 1 ∧ ∀ i, (⟪T i h, h⟫_ℂ).re = w i} :=
  rfl

/-- Membership characterization for `ContinuousLinearMap.hermitianJointNumericalRange`. -/
@[simp, grind =]
theorem mem_hermitianJointNumericalRange_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : ι → (H →L[ℂ] H)} {w : ι → ℝ} :
    w ∈ hermitianJointNumericalRange T ↔ ∃ h : H, ‖h‖ = 1 ∧ ∀ i, (⟪T i h, h⟫_ℂ).re = w i :=
  Iff.rfl

/-- Right-slot inner-product characterization of `hermitianJointNumericalRange`. -/
theorem mem_hermitianJointNumericalRange_iff_inner_right {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : ι → (H →L[ℂ] H)} {w : ι → ℝ} :
    w ∈ hermitianJointNumericalRange T ↔ ∃ h : H, ‖h‖ = 1 ∧ ∀ i, (⟪h, T i h⟫_ℂ).re = w i := by
  simp only [mem_hermitianJointNumericalRange_iff]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← inner_conj_symm (T i h) h, Complex.conj_re]

/-- For a family of self-adjoint operators `T` on a complex Hilbert space, `w` lies in
`hermitianJointNumericalRange T` if and only if `⟪T i h, h⟫_ℂ = (w i : ℂ)` for some unit vector
`h`. -/
theorem mem_hermitianJointNumericalRange_iff_of_isSelfAdjoint {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : ι → (H →L[ℂ] H)} (hT : ∀ i, IsSelfAdjoint (T i)) {w : ι → ℝ} :
    w ∈ hermitianJointNumericalRange T ↔ ∃ h : H, ‖h‖ = 1 ∧ ∀ i, ⟪T i h, h⟫_ℂ = (w i : ℂ) := by
  simp only [mem_hermitianJointNumericalRange_iff]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have him : (⟪T i h, h⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    calc
      starRingEnd ℂ ⟪T i h, h⟫_ℂ = ⟪h, T i h⟫_ℂ := inner_conj_symm h (T i h)
      _ = ⟪h, (T i).adjoint h⟫_ℂ := by rw [← star_eq_adjoint, (hT i).star_eq]
      _ = ⟪T i h, h⟫_ℂ := adjoint_inner_right (T i) h h
  exact ⟨fun hr ↦ Complex.ext hr (by simp [him]), fun hc ↦ by simpa using congrArg Complex.re hc⟩

/-- On a subsingleton complex inner product space, `hermitianJointNumericalRange T = ∅`. -/
@[simp]
theorem hermitianJointNumericalRange_eq_empty_of_subsingleton {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Subsingleton H] (T : ι → (H →L[ℂ] H)) :
    hermitianJointNumericalRange T = ∅ := by
  ext w
  simp only [mem_hermitianJointNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun h hh ↦ absurd hh (by rw [Subsingleton.elim h 0, norm_zero]; exact zero_ne_one)

/-- `hermitianJointNumericalRange T` is nonempty if and only if `H` is nontrivial. -/
@[simp]
theorem hermitianJointNumericalRange_nonempty_iff {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : ι → (H →L[ℂ] H)) :
    (hermitianJointNumericalRange T).Nonempty ↔ Nontrivial H := by
  refine ⟨fun ⟨_, h, hh, _⟩ ↦ ?_, fun _ ↦ ?_⟩
  · refine ⟨⟨h, 0, fun h0 ↦ ?_⟩⟩
    simp [h0] at hh
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    exact ⟨fun i ↦ (⟪T i ((‖v‖ : ℂ)⁻¹ • v), (‖v‖ : ℂ)⁻¹ • v⟫_ℂ).re,
      (‖v‖ : ℂ)⁻¹ • v, norm_inv_smul_eq_one_complex hv, fun _ ↦ rfl⟩

/-- `hermitianJointNumericalRange` of Euclidean operators `Matrix.toEuclideanCLM` equals
`Matrix.hermitianJointNumericalRange`. -/
theorem hermitianJointNumericalRange_toEuclideanCLM {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) :
    hermitianJointNumericalRange (fun i ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (A i)) =
      Matrix.hermitianJointNumericalRange A := by
  ext w
  rw [mem_hermitianJointNumericalRange_iff_inner_right, Matrix.mem_hermitianJointNumericalRange_iff]
  rfl

/-- The unit sphere `Metric.sphere (0 : H) 1` of any nontrivial complex normed inner product space
`H` is path-connected. -/
theorem isPathConnected_unitSphere_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] :
    IsPathConnected (Metric.sphere (0 : H) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hli : LinearIndependent ℝ ![x, Complex.I • x] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ((g 0 : ℂ) + (g 1 : ℂ) * Complex.I) • x = 0 := by
      have h0 : g 0 • x + g 1 • (Complex.I • x) = 0 := by
        simpa [Fin.sum_univ_two] using hg
      rwa [← Complex.coe_smul (g 0) x, ← Complex.coe_smul (g 1) (Complex.I • x), smul_smul,
        ← add_smul] at h0
    have hc0 : (g 0 : ℂ) + (g 1 : ℂ) * Complex.I = 0 := (smul_eq_zero.mp hsum).resolve_right hx
    have hg0 : g 0 = 0 := by simpa using congrArg Complex.re hc0
    have hg1 : g 1 = 0 := by simpa using congrArg Complex.im hc0
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hrank : (1 : Cardinal) < Module.rank ℝ H :=
    lt_of_lt_of_le (by norm_num) (Module.le_rank_iff.mpr ⟨![x, Complex.I • x], hli⟩)
  exact isPathConnected_sphere hrank (0 : H) zero_le_one

/-- On any nontrivial complex normed inner product space `H`, `hermitianJointNumericalRange T` is
path-connected. -/
theorem isPathConnected_hermitianJointNumericalRange {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Nontrivial H] (T : ι → (H →L[ℂ] H)) :
    IsPathConnected (hermitianJointNumericalRange T) := by
  have himg : hermitianJointNumericalRange T =
      (fun (h : H) i ↦ (⟪T i h, h⟫_ℂ).re) '' Metric.sphere (0 : H) 1 := by
    ext w
    simp [mem_hermitianJointNumericalRange_iff, funext_iff]
  rw [himg]
  exact isPathConnected_unitSphere_complex.image
    (continuous_pi fun i ↦ Complex.continuous_re.comp ((T i).continuous.inner continuous_id))

/-- On any complex normed inner product space `H` (including subsingletons),
`hermitianJointNumericalRange T` is preconnected. -/
theorem isPreconnected_hermitianJointNumericalRange {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : ι → (H →L[ℂ] H)) :
    IsPreconnected (hermitianJointNumericalRange T) := by
  by_cases hH : Subsingleton H
  · simp [isPreconnected_empty]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    exact (isPathConnected_hermitianJointNumericalRange T).isConnected.isPreconnected

end HermitianJointNumericalRange

/-! ### 4. Rank-Two Sharpness and Infinite-Dimensional Witnesses -/

section Witnesses

/-- Passing from a complex square matrix `A` to `Matrix.toEuclideanCLM A` preserves the isotropic
cone. -/
@[simp]
theorem isotropicCone_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).isotropicCone = A.isotropicCone := by
  ext x
  simp only [mem_isotropicCone_iff, Matrix.mem_isotropicCone_iff]
  rfl

/-- **Sharpness at rank `2`**: on `EuclideanSpace ℂ (Fin 2)`, the operator
`Matrix.toEuclideanCLM (Matrix.single (0 : Fin 2) (1 : Fin 2) (2 : ℂ))` has two isotropic vectors
that cannot be joined by any continuous path inside its isotropic cone. -/
theorem exists_mem_isotropicCone_not_joinedIn_fin_two :
    let M : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single 0 1 2)
    ∃ x ∈ M.isotropicCone, ∃ y ∈ M.isotropicCone, ¬ JoinedIn M.isotropicCone x y := by
  simpa only [isotropicCone_toEuclideanCLM] using
    Matrix.exists_mem_isotropicCone_not_joinedIn_fin_two

/-- The nonempty isotropic cone of `Matrix.toEuclideanCLM (Matrix.single 0 1 (2 : ℂ))` on
`EuclideanSpace ℂ (Fin 2)` is not path-connected. -/
theorem not_isPathConnected_isotropicCone_single_fin_two :
    ¬ IsPathConnected
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.single 0 1 2)).isotropicCone :=
  fun hpc ↦ by
    obtain ⟨x, hx, y, hy, hnot⟩ := exists_mem_isotropicCone_not_joinedIn_fin_two
    exact hnot (hpc.joinedIn x hx y hy)

/-- **Infinite-dimensional positive witness**: the complex Hilbert sequence space
`lp (fun _ : ℕ ↦ ℂ) 2` has `3 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)`, witnessing that
`joinedIn_isotropicCone` applies to infinite-dimensional Hilbert spaces where `Module.finrank`
vanishes. -/
theorem three_le_rank_lp_two_complex :
    (3 : Cardinal) ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  let v : Fin 3 → lp (fun _ : ℕ ↦ ℂ) 2 := ![lp.single 2 0 1, lp.single 2 1 1, lp.single 2 2 1]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f (j : ℕ)) hg
    rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_zero, Pi.zero_apply] at hcoord
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hcoord
    fin_cases j <;> simpa [v, Fin.sum_univ_three, lp.single_apply, Pi.single_apply] using hcoord
  simpa using hli.cardinal_le_rank

/-- The complex Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2` has rank at least `Cardinal.aleph0`.
-/
theorem aleph0_le_rank_lp_two_complex :
    Cardinal.aleph0 ≤ Module.rank ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s g hg n hn
    have hcoord := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hg
    rw [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_zero, Pi.zero_apply] at hcoord
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, e, lp.single_apply,
      Pi.single_apply] at hcoord
    simpa [hn] using hcoord
  exact hli.aleph0_le_rank

end Witnesses

end ContinuousLinearMap
