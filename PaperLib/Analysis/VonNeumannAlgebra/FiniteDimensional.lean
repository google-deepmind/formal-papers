module

public import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot

import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Finite-Dimensional Concrete Von Neumann Algebras and the Powers–Størmer Vector Bound

This module establishes the spatial Artin–Wedderburn Type $\mathrm{I}_n$ factor decomposition
of every finite-dimensional concrete von Neumann algebra `M : VonNeumannAlgebra H` acting on an
arbitrary complex Hilbert space `H` (possibly infinite-dimensional or non-separable), together
with the finite-dimensional Powers–Størmer trace inequality and vector-functional bound.

## Main declarations

- `StarSubalgebra.centralizer_centralizer_eq_self_of_finiteDimensional`,
  `StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional`: finite-dimensional unital
  `⋆`-subalgebras of `H →L[ℂ] H` are WOT-closed von Neumann algebras.
- `VonNeumannAlgebra.finite_spectrum_real_of_finiteDimensional`,
  `VonNeumannAlgebra.exists_spectral_decomp_of_finiteDimensional`: finite-dimensional spectral
  decomposition in `M`.
- `VonNeumannAlgebra.IsMinimalProj`, `VonNeumannAlgebra.isMinimalProj_iff_corner_eq_scalars`,
  `VonNeumannAlgebra.exists_sum_minimalProj_of_finiteDimensional`,
  `VonNeumannAlgebra.exists_central_decomp_of_finiteDimensional`: minimal projections, scalar
  corner characterization, and central decomposition.
- `VonNeumannAlgebra.exists_matrixUnits_of_isMinimalProj_center`,
  `VonNeumannAlgebra.exists_matrixUnits_of_isFactor_finiteDimensional`,
  `VonNeumannAlgebra.exists_starAlgEquiv_matrix_of_isFactor_finiteDimensional`,
  `VonNeumannAlgebra.norm_sum_matrixUnits_le`,
  `VonNeumannAlgebra.lift_starProjection_mem_commutant`: spatial matrix units, Type $\mathrm{I}_n$
  factor isomorphism, Euclidean operator-norm domination, and commutant projection lifting.
- `LinearMap.powersStormer_trace_ineq`,
  `VonNeumannAlgebra.exists_proj_and_contraction_vectorFunctional_bound_of_finiteDimensional`:
  finite-dimensional Powers–Størmer trace inequality and vector-functional bound.
-/

@[expose] public section

open scoped InnerProductSpace InnerProduct Matrix

/-! ### Section 1: Finite-Dimensional `StarSubalgebra` as a `VonNeumannAlgebra` -/

namespace StarSubalgebra

section FiniteDimensionalVNA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every finite-dimensional unital `⋆`-subalgebra of bounded operators on an arbitrary complex
Hilbert space is weak-operator closed and therefore equals its double commutant. -/
theorem centralizer_centralizer_eq_self_of_finiteDimensional
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ S] :
    (S : Set (H →L[ℂ] H)).centralizer.centralizer = S := by
  rw [S.double_commutant_iff_isClosed_image_ofCLM]
  let e : (H →L[ℂ] H) ≃ₗ[ℂ] (H →WOT[ℂ] H) :=
    (ContinuousLinearMapWOT.linearEquiv ℂ (E := H) (F := H)).symm
  let W : Submodule ℂ (H →WOT[ℂ] H) := S.toSubalgebra.toSubmodule.map e.toLinearMap
  have hW : (W : Set (H →WOT[ℂ] H)) =
      ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H)) := by
    ext T; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h⟩⟩
  exact hW ▸ W.isClosed_of_finiteDimensional

/-- Promote a finite-dimensional unital `⋆`-subalgebra of `H →L[ℂ] H` to a concrete
`VonNeumannAlgebra H`. -/
noncomputable def toVonNeumannAlgebraOfFiniteDimensional
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ S] : VonNeumannAlgebra H where
  toStarSubalgebra := S
  centralizer_centralizer' := S.centralizer_centralizer_eq_self_of_finiteDimensional

/-- Definitional unfolding of `StarSubalgebra.toVonNeumannAlgebraOfFiniteDimensional`. -/
theorem toVonNeumannAlgebraOfFiniteDimensional_def
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ S] :
    S.toVonNeumannAlgebraOfFiniteDimensional.toStarSubalgebra = S := rfl

@[simp] theorem coe_toVonNeumannAlgebraOfFiniteDimensional
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ S] :
    (S.toVonNeumannAlgebraOfFiniteDimensional : Set (H →L[ℂ] H)) = S := rfl

@[simp, grind =] theorem mem_toVonNeumannAlgebraOfFiniteDimensional
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ S] {T : H →L[ℂ] H} :
    T ∈ S.toVonNeumannAlgebraOfFiniteDimensional ↔ T ∈ S := Iff.rfl

end FiniteDimensionalVNA
end StarSubalgebra

/-! ### Section 2: Finite-Dimensional Spectral Decomposition in `M` -/

namespace VonNeumannAlgebra
section SpectralDecomp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma polynomial_eval_eq_zero_of_aeval_eq_zero_of_mem_spectrum {a : H →L[ℂ] H}
    {P : Polynomial ℂ} (hP : Polynomial.aeval a P = 0) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    P.eval z = 0 := by
  by_contra hne
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp : (P - Polynomial.C (P.eval z)).IsRoot z)
  have haev := congrArg (Polynomial.aeval a) hQ
  simp only [map_sub, hP, zero_sub, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at haev
  have hmul : (algebraMap ℂ (H →L[ℂ] H) z - a) * Polynomial.aeval a Q =
      algebraMap ℂ (H →L[ℂ] H) (P.eval z) := by rw [← neg_sub a, neg_mul, ← haev, neg_neg]
  have hcomm : Commute (algebraMap ℂ (H →L[ℂ] H) z - a) (Polynomial.aeval a Q) :=
    (Algebra.commute_algebraMap_left z _).sub_left (calc
      a * Polynomial.aeval a Q = Polynomial.aeval a (Polynomial.X * Q) := by simp
      _ = Polynomial.aeval a Q * a := by rw [mul_comm]; simp)
  refine hz ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - a, (P.eval z)⁻¹ • Polynomial.aeval a Q, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, hmul]; simp [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne]
  · rw [smul_mul_assoc, ← hcomm.eq, hmul]
    simp [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne]

/-- Every element of a finite-dimensional concrete von Neumann algebra has finite real spectrum. -/
theorem finite_spectrum_real_of_finiteDimensional {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {a : H →L[ℂ] H} (ha : a ∈ M) : (spectrum ℝ a).Finite := by
  obtain ⟨P, hPmonic, hPa⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) (⟨a, ha⟩ : M)
  let ι : M →ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.toSubalgebra.val
  have hPa' : Polynomial.aeval a P = 0 :=
    (Polynomial.aeval_algHom_apply ι (⟨a, ha⟩ : M) P).trans ((congrArg ι hPa).trans (map_zero ι))
  refine (P.roots.toFinset.finite_toSet.subset ?_).of_finite_image Complex.ofReal_injective.injOn
  rintro _ ⟨r, hr, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPmonic.ne_zero]
  exact polynomial_eval_eq_zero_of_aeval_eq_zero_of_mem_spectrum hPa'
    (by simpa using (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := a)).mpr hr)

private lemma continuousOn_of_finite_real {s : Set ℝ} (hs : s.Finite) (f : ℝ → ℝ) :
    ContinuousOn f s := by
  have : Finite s := hs.to_subtype
  have : DiscreteTopology s := Finite.instDiscreteTopology
  exact continuousOn_iff_continuous_domRestrict.mpr continuous_of_discreteTopology

/-- **Finite-dimensional spectral theorem inside `M`.** Every self-adjoint operator `a` in a
finite-dimensional concrete von Neumann algebra `M` decomposes as a finite linear combination
`a = ∑ μ ∈ S, (μ : ℂ) • e μ` of pairwise orthogonal nonzero `*`-projections `e μ ∈ M` summing to
`1`, indexed by `S = spectrum ℝ a`. -/
theorem exists_spectral_decomp_of_finiteDimensional {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {a : H →L[ℂ] H} (haM : a ∈ M) (ha : IsSelfAdjoint a) :
    ∃ (S : Finset ℝ) (e : ℝ → H →L[ℂ] H),
      (S : Set ℝ) = spectrum ℝ a ∧
      (∀ μ ∈ S, e μ ∈ M ∧ IsStarProjection (e μ) ∧ e μ ≠ 0) ∧
      (∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → e μ * e ν = 0) ∧
      (∑ μ ∈ S, e μ = 1) ∧ (∑ μ ∈ S, (μ : ℂ) • e μ = a) ∧
      (∀ μ ∈ S, a * e μ = (μ : ℂ) • e μ) := by
  classical
  have hfin : (spectrum ℝ a).Finite := finite_spectrum_real_of_finiteDimensional haM
  let S : Finset ℝ := hfin.toFinset
  have hS : (S : Set ℝ) = spectrum ℝ a := hfin.coe_toFinset
  let ind : ℝ → ℝ → ℝ := fun μ ↦ Set.indicator {μ} (fun _ ↦ (1 : ℝ))
  have hind_cont : ∀ μ, ContinuousOn (ind μ) (spectrum ℝ a) :=
    fun μ ↦ continuousOn_of_finite_real hfin (ind μ)
  have hsum_single : ∀ {g : ℝ → ℝ → ℝ} {x : ℝ}, x ∈ spectrum ℝ a →
      (∀ b ∈ S, b ≠ x → g b x = 0) → (∑ μ ∈ S, g μ) x = g x x := fun hx hzero ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single _ hzero
      (fun hnot ↦ (hnot (Finset.mem_coe.mp (hS.symm ▸ hx))).elim)]
  refine ⟨S, fun μ ↦ cfc (ind μ) a, hS, fun μ hμ ↦ ⟨M.cfc_mem (ind μ) haM, ⟨?_, ?_⟩, fun h0 ↦ ?_⟩,
    fun μ _ ν _ hne ↦ ?_, ?_, ?_, fun μ _ ↦ ?_⟩
  · change cfc (ind μ) a * cfc (ind μ) a = cfc (ind μ) a
    rw [← cfc_mul (ind μ) (ind μ) a (hind_cont μ) (hind_cont μ)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = μ <;> simp [ind, hx]
  · change star (cfc (ind μ) a) = cfc (ind μ) a
    rw [← cfc_star (ind μ) a]; exact cfc_congr fun x _ ↦ by simp [ind]
  · have heq : cfc (ind μ) a = cfc (fun _ : ℝ ↦ (0 : ℝ)) a := by simpa [cfc_const_zero] using h0
    have hon := eqOn_of_cfc_eq_cfc heq (hind_cont μ) continuousOn_const ha
      (hS ▸ Finset.mem_coe.mpr hμ)
    simp [ind] at hon
  · rw [← cfc_mul (ind μ) (ind ν) a (hind_cont μ) (hind_cont ν),
      cfc_congr (g := fun _ ↦ (0 : ℝ)) (fun x _ ↦ by by_cases hxm : x = μ <;> simp [ind, hxm, hne]),
      cfc_const_zero]
  · rw [← cfc_sum ind a S (fun μ _ ↦ hind_cont μ),
      cfc_congr (g := fun _ ↦ (1 : ℝ)) (fun x hx ↦ by
        rw [hsum_single hx fun b _ hbx ↦ by simp [ind, Ne.symm hbx]]; simp [ind]),
      cfc_const_one (R := ℝ) (a := a) ha]
  · have hsmul : ∀ μ : ℝ, (μ : ℂ) • cfc (ind μ) a = cfc (fun x ↦ μ * ind μ x) a := fun μ ↦ by
      rw [Complex.coe_smul, ← cfc_const_mul μ (ind μ) a (hind_cont μ)]
    simp_rw [hsmul]
    rw [← cfc_sum (fun μ x ↦ μ * ind μ x) a S (fun μ _ ↦ continuousOn_of_finite_real hfin _),
      cfc_congr (g := id) (fun x hx ↦ by
        rw [hsum_single hx fun b _ hbx ↦ by simp [ind, Ne.symm hbx]]; simp [ind]),
      cfc_id ℝ (a := a) ha]
  · have hlhs : a * cfc (ind μ) a = cfc (id : ℝ → ℝ) a * cfc (ind μ) a := by
      rw [cfc_id ℝ (a := a) ha]
    rw [Complex.coe_smul, ← cfc_const_mul μ (ind μ) a (hind_cont μ),
      hlhs, ← cfc_mul (id : ℝ → ℝ) (ind μ) a continuousOn_id (hind_cont μ)]
    exact cfc_congr fun x _ ↦ by by_cases hx : x = μ <;> simp [ind, hx]

end SpectralDecomp

/-! ### Section 3: Minimal Projections and Central Decomposition -/

section MinimalAndCentral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarProjection_sum_of_pairwise_orth {ι : Type*} (s : Finset ι)
    (e : ι → H →L[ℂ] H) (hproj : ∀ i ∈ s, IsStarProjection (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) :
    IsStarProjection (∑ i ∈ s, e i) :=
  ⟨by change (∑ i ∈ s, e i) * (∑ j ∈ s, e j) = ∑ i ∈ s, e i
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun j hj hji ↦ horth i hi j hj (Ne.symm hji)) (fun h ↦ (h hi).elim)]
      exact (hproj i hi).isIdempotentElem.eq,
   by change star (∑ i ∈ s, e i) = ∑ i ∈ s, e i
      rw [star_sum]; exact Finset.sum_congr rfl fun i hi ↦ (hproj i hi).isSelfAdjoint.star_eq⟩

private lemma mul_eq_self_of_sum_orthogonal_proj {ι : Type*} {s : Finset ι} {e : ι → H →L[ℂ] H}
    {r : H →L[ℂ] H} (hproj : ∀ i ∈ s, IsStarProjection (e i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → e i * e j = 0) (hsum : ∑ i ∈ s, e i = r)
    {i : ι} (hi : i ∈ s) : e i * r = e i ∧ r * e i = e i := by
  subst hsum
  exact ⟨by rw [Finset.mul_sum, Finset.sum_eq_single i
              (fun k hk hki ↦ horth i hi k hk (Ne.symm hki)) (fun h ↦ (h hi).elim),
              (hproj i hi).isIdempotentElem.eq],
         by rw [Finset.sum_mul, Finset.sum_eq_single i
              (fun k hk hki ↦ horth k hk i hi hki) (fun h ↦ (h hi).elim),
              (hproj i hi).isIdempotentElem.eq]⟩

private lemma isStarProjection_sub_of_mul_eq {r q : H →L[ℂ] H}
    (hr : IsStarProjection r) (hq : IsStarProjection q) (hqr : q * r = q) :
    IsStarProjection (r - q) ∧ r * q = q ∧ (r - q) * r = r - q ∧ r * (r - q) = r - q ∧
      q * (r - q) = 0 ∧ (r - q) * q = 0 := by
  have hrq : r * q = q := by
    simpa [star_mul, hr.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hqr
  refine ⟨⟨?_, by change star (r - q) = r - q
                  rw [star_sub, hr.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩,
    hrq, by simp [sub_mul, hr.isIdempotentElem.eq, hqr],
    by simp [mul_sub, hr.isIdempotentElem.eq, hrq], by simp [mul_sub, hqr, hq.isIdempotentElem.eq],
    by simp [sub_mul, hrq, hq.isIdempotentElem.eq]⟩
  change (r - q) * (r - q) = r - q
  rw [sub_mul, mul_sub, mul_sub, hr.isIdempotentElem.eq, hrq, hqr, hq.isIdempotentElem.eq]; abel

/-- A `*`-projection `p ∈ M` is **minimal** in a concrete von Neumann algebra `M` if `p ≠ 0` and
every `*`-projection `q ∈ M` with `q * p = q` equals `0` or `p`. -/
def IsMinimalProj (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧ ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p

/-- Definitional unfolding of `VonNeumannAlgebra.IsMinimalProj`. -/
theorem isMinimalProj_def (M : VonNeumannAlgebra H) (p : H →L[ℂ] H) :
    M.IsMinimalProj p = (p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p) := rfl

@[simp, grind =] theorem isMinimalProj_iff {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} :
    M.IsMinimalProj p ↔ p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q ∈ M, IsStarProjection q → q * p = q → q = 0 ∨ q = p := Iff.rfl

/-- Bridge between `VonNeumannAlgebra.IsMinimalProj` and `StarProjection.IsMinimalProjection`
on the subtype carrier `M`. -/
theorem isMinimalProj_iff_starProjection_isMinimalProjection
    {M : VonNeumannAlgebra H} {p : H →L[ℂ] H} (hp : p ∈ M) :
    M.IsMinimalProj p ↔ StarProjection.IsMinimalProjection (⟨p, hp⟩ : M) := by
  rw [isMinimalProj_iff, StarProjection.isMinimalProjection_iff]
  have hisp : ∀ {x : H →L[ℂ] H} (hx : x ∈ M),
      IsStarProjection (⟨x, hx⟩ : M) ↔ IsStarProjection x := fun _ ↦
    ⟨fun h ↦ ⟨congrArg Subtype.val h.isIdempotentElem, congrArg Subtype.val h.isSelfAdjoint⟩,
      fun h ↦ ⟨Subtype.ext h.isIdempotentElem, Subtype.ext h.isSelfAdjoint⟩⟩
  exact ⟨fun ⟨_, hproj, hne, hmin⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), (hisp hp).mpr hproj,
      fun q hq hqp ↦ (hmin q q.property ((hisp q.property).mp hq) (congrArg Subtype.val hqp)).imp
        Subtype.ext Subtype.ext⟩,
    fun ⟨hne, hproj, hmin⟩ ↦ ⟨hp, (hisp hp).mp hproj, fun h ↦ hne (Subtype.ext h),
      fun q hqM hq hqp ↦ (hmin ⟨q, hqM⟩ ((hisp hqM).mpr hq) (Subtype.ext hqp)).imp
        (congrArg Subtype.val) (congrArg Subtype.val)⟩⟩

/-- In a finite-dimensional von Neumann algebra `M`, a projection `p ∈ M` is minimal if and only
if the corner `p M p` consists solely of scalar multiples of `p`. -/
theorem isMinimalProj_iff_corner_eq_scalars {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {p : H →L[ℂ] H} :
    M.IsMinimalProj p ↔
      p ∈ M ∧ IsStarProjection p ∧ p ≠ 0 ∧ ∀ a ∈ M, ∃ c : ℂ, p * a * p = c • p := by
  rw [isMinimalProj_iff]
  refine ⟨fun ⟨hpM, hp, hpne, hmin⟩ ↦ ⟨hpM, hp, hpne, fun a haM ↦ ?_⟩,
    fun ⟨hpM, hp, hpne, hcorner⟩ ↦ ⟨hpM, hp, hpne, fun q hqM hq hqp ↦ ?_⟩⟩
  · have hcorner_sa : ∀ b ∈ M, IsSelfAdjoint b → ∃ c : ℂ, p * b * p = c • p := fun b hbM hb ↦ by
      let x : H →L[ℂ] H := p * b * p
      have hx_sa : IsSelfAdjoint x := by
        change star (p * b * p) = p * b * p
        simp [star_mul, hp.isSelfAdjoint.star_eq, hb.star_eq, mul_assoc]
      have hpx : p * x = x := by simp [x, ← mul_assoc, hp.isIdempotentElem.eq]
      obtain ⟨S, e, _, heM, horth, _, hsum, hmul⟩ :=
        exists_spectral_decomp_of_finiteDimensional (mul_mem (mul_mem hpM hbM) hpM) hx_sa
      have he_le : ∀ μ ∈ S, μ ≠ 0 → e μ = p := fun μ hμ hμ0 ↦ by
        have h1 : (μ : ℂ) • (p * e μ) = (μ : ℂ) • e μ := by
          rw [← mul_smul_comm, ← hmul μ hμ, ← mul_assoc, hpx, hmul μ hμ]
        have hpe := smul_right_injective (H →L[ℂ] H) (Complex.ofReal_ne_zero.mpr hμ0) h1
        have hep : e μ * p = e μ := by
          simpa [star_mul, hp.isSelfAdjoint.star_eq,
            (heM μ hμ).2.1.isSelfAdjoint.star_eq] using congrArg star hpe
        exact (hmin (e μ) (heM μ hμ).1 (heM μ hμ).2.1 hep).resolve_left (heM μ hμ).2.2
      by_cases hne0 : ∃ μ ∈ S, μ ≠ 0
      · obtain ⟨μ₀, hμ₀S, hμ₀ne⟩ := hne0
        refine ⟨(μ₀ : ℂ), hsum.symm.trans ?_⟩
        rw [Finset.sum_eq_single μ₀, he_le μ₀ hμ₀S hμ₀ne]
        · intro ν hνS hνne
          by_cases hν0 : ν = 0
          · simp [hν0]
          · have h1 := horth ν hνS μ₀ hμ₀S hνne
            rw [he_le ν hνS hν0, he_le μ₀ hμ₀S hμ₀ne, hp.isIdempotentElem.eq] at h1
            exact (hpne h1).elim
        · exact fun hnot ↦ (hnot hμ₀S).elim
      · push Not at hne0
        exact ⟨0, hsum.symm.trans ((Finset.sum_eq_zero fun μ hμ ↦ by simp [hne0 μ hμ]).trans
          (zero_smul ℂ p).symm)⟩
    let b₁ : H →L[ℂ] H := (2⁻¹ : ℂ) • (a + star a)
    let b₂ : H →L[ℂ] H := (-(2⁻¹ : ℂ) * Complex.I) • (a - star a)
    obtain ⟨c₁, hc₁⟩ := hcorner_sa b₁ (SMulMemClass.smul_mem _ (add_mem haM (star_mem haM)))
      (by change star b₁ = b₁; simp [b₁, star_smul, star_add, add_comm])
    obtain ⟨c₂, hc₂⟩ := hcorner_sa b₂ (SMulMemClass.smul_mem _ (sub_mem haM (star_mem haM)))
      (by change star b₂ = b₂; simp [b₂, star_smul, neg_mul, smul_sub, sub_eq_add_neg, add_comm])
    have ha_eq : a = b₁ + Complex.I • b₂ := by
      simp only [b₁, b₂, smul_smul, smul_add, smul_sub]
      have hI : Complex.I * (-(2⁻¹ : ℂ) * Complex.I) = (2⁻¹ : ℂ) := by
        rw [mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
      have h2 : (2⁻¹ : ℂ) • a + (2⁻¹ : ℂ) • a = a := by rw [← add_smul]; norm_num
      rw [hI]; exact h2.symm.trans (by abel)
    exact ⟨c₁ + Complex.I * c₂, by rw [ha_eq, mul_add, add_mul, mul_smul_comm Complex.I p b₂,
      smul_mul_assoc Complex.I (p * b₂) p, hc₁, hc₂, smul_smul, ← add_smul]⟩
  · have hpq : p * q = q := (isStarProjection_sub_of_mul_eq hp hq hqp).2.1
    obtain ⟨c, hc⟩ := hcorner q hqM
    have hq_eq : q = c • p := by rw [← hpq, ← hqp, ← mul_assoc, hc]
    have hc_idem : (c * c - c) • p = 0 := by
      have hqq := hq.isIdempotentElem.eq
      rw [hq_eq, smul_mul_assoc, mul_smul_comm, smul_smul, hp.isIdempotentElem.eq] at hqq
      rw [sub_smul, hqq, sub_self]
    rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hc_idem).resolve_right hpne :
        c * (c - 1) = 0) with rfl | hc1
    · left; simp [hq_eq]
    · right; simp [hq_eq, sub_eq_zero.mp hc1]

private def cornerSubmodule (M : VonNeumannAlgebra H) (r : H →L[ℂ] H) : Submodule ℂ M where
  carrier := {x : M | r * (x : H →L[ℂ] H) * r = x}
  add_mem' {x y} hx hy := by
    change r * ((x : H →L[ℂ] H) + y) * r = (x : H →L[ℂ] H) + y; rw [mul_add, add_mul, hx, hy]
  zero_mem' := by change r * (0 : H →L[ℂ] H) * r = 0; simp
  smul_mem' c {x} hx := by
    change r * (c • (x : H →L[ℂ] H)) * r = c • (x : H →L[ℂ] H)
    rw [mul_smul_comm, smul_mul_assoc, hx]

private lemma finrank_cornerSubmodule_lt_of_subproj {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {r s t : H →L[ℂ] H}
    (hsr : s * r = s) (hrs : r * s = s) (htM : t ∈ M) (htne : t ≠ 0)
    (hrt : r * t * r = t) (hst : s * t = 0) :
    Module.finrank ℂ (cornerSubmodule M s) < Module.finrank ℂ (cornerSubmodule M r) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx ↦ ?_) (fun heq ↦ ?_))
  · change r * (x : H →L[ℂ] H) * r = x
    have hx' : s * (x : H →L[ℂ] H) * s = x := hx
    calc r * (x : H →L[ℂ] H) * r = r * (s * (x : H →L[ℂ] H) * s) * r := by rw [hx']
      _ = (r * s) * (x : H →L[ℂ] H) * (s * r) := by simp [mul_assoc]
      _ = x := by rw [hrs, hsr, hx']
  · have hmem : (⟨t, htM⟩ : M) ∈ cornerSubmodule M r := hrt
    rw [← heq] at hmem; have hmem' : s * t * s = t := hmem
    rw [hst, zero_mul] at hmem'; exact htne hmem'.symm

/-- Every `*`-projection `r` in a finite-dimensional concrete von Neumann algebra `M` decomposes as
a finite sum of pairwise orthogonal minimal projections in `M`. -/
theorem exists_sum_minimalProj_of_finiteDimensional {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {r : H →L[ℂ] H} (hrM : r ∈ M) (hr : IsStarProjection r) :
    ∃ (n : ℕ) (e : Fin n → H →L[ℂ] H),
      (∀ i, M.IsMinimalProj (e i)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = r := by
  suffices h : ∀ (d : ℕ) (r : H →L[ℂ] H), r ∈ M → IsStarProjection r →
      Module.finrank ℂ (cornerSubmodule M r) = d →
      ∃ (n : ℕ) (e : Fin n → H →L[ℂ] H),
        (∀ i, M.IsMinimalProj (e i)) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧ ∑ i, e i = r from
    h _ r hrM hr rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hrM hr hd
    by_cases hr0 : r = 0
    · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hr0]⟩
    · by_cases hmin : M.IsMinimalProj r
      · exact ⟨1, fun _ ↦ r, fun _ ↦ hmin,
          fun i j hne ↦ (hne (Subsingleton.elim i j)).elim, by simp⟩
      · rw [isMinimalProj_iff] at hmin; push Not at hmin
        obtain ⟨q, hqM, hq, hqr, hq0, hqne⟩ := hmin hrM hr hr0
        obtain ⟨hq', hrq, hq'r, hrq', hqq', hq'q⟩ := isStarProjection_sub_of_mul_eq hr hq hqr
        let q' := r - q
        have hlt_q : Module.finrank ℂ (cornerSubmodule M q) < d := hd ▸
          finrank_cornerSubmodule_lt_of_subproj hqr hrq (sub_mem hrM hqM)
            (sub_ne_zero.mpr (Ne.symm hqne)) (by rw [hrq', hq'r]) hqq'
        have hlt_q' : Module.finrank ℂ (cornerSubmodule M q') < d := hd ▸
          finrank_cornerSubmodule_lt_of_subproj hq'r hrq' hqM hq0 (by rw [hrq, hqr]) hq'q
        obtain ⟨n₁, e₁, hmin₁, horth₁, hsum₁⟩ := ih _ hlt_q q hqM hq rfl
        obtain ⟨n₂, e₂, hmin₂, horth₂, hsum₂⟩ := ih _ hlt_q' q' (sub_mem hrM hqM) hq' rfl
        have h₁ := fun i ↦ mul_eq_self_of_sum_orthogonal_proj (fun k _ ↦ (hmin₁ k).2.1)
          (fun k _ l _ ↦ horth₁ k l) hsum₁ (Finset.mem_univ i)
        have h₂ := fun j ↦ mul_eq_self_of_sum_orthogonal_proj (fun k _ ↦ (hmin₂ k).2.1)
          (fun k _ l _ ↦ horth₂ k l) hsum₂ (Finset.mem_univ j)
        refine ⟨n₁ + n₂, Fin.append e₁ e₂, fun k ↦ Fin.addCases (fun i ↦ by simpa using hmin₁ i)
          (fun j ↦ by simpa using hmin₂ j) k, fun k l ↦ ?_, ?_⟩
        · refine Fin.addCases (fun i ↦ Fin.addCases (fun j hne ↦ ?_) (fun j _ ↦ ?_) l)
            (fun i ↦ Fin.addCases (fun j _ ↦ ?_) (fun j hne ↦ ?_) l) k
          · simpa [Fin.append_left] using horth₁ i j fun h ↦ hne (congrArg (Fin.castAdd n₂) h)
          · simp only [Fin.append_left, Fin.append_right]
            rw [← (h₁ i).1, ← (h₂ j).2, mul_assoc (e₁ i), ← mul_assoc q, hqq', zero_mul, mul_zero]
          · simp only [Fin.append_right, Fin.append_left]
            rw [← (h₂ i).1, ← (h₁ j).2, mul_assoc (e₂ i), ← mul_assoc q', hq'q, zero_mul, mul_zero]
          · simpa [Fin.append_right] using horth₂ i j fun h ↦ hne (congrArg (Fin.natAdd n₁) h)
        · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right, hsum₁, hsum₂, q']

/-- **Central decomposition of a finite-dimensional von Neumann algebra.** The identity decomposes
as a finite sum `1 = ∑ k, z k` of pairwise orthogonal minimal projections in the center `M.center`.
-/
theorem exists_central_decomp_of_finiteDimensional (M : VonNeumannAlgebra H)
    [FiniteDimensional ℂ M] :
    ∃ (r : ℕ) (z : Fin r → H →L[ℂ] H),
      (∀ k, M.center.IsMinimalProj (z k)) ∧ (∀ k l, k ≠ l → z k * z l = 0) ∧ ∑ k, z k = 1 := by
  have : FiniteDimensional ℂ M.center := FiniteDimensional.of_injective
    (⟨⟨fun x ↦ ⟨x.val, M.center_le x.property⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : M.center →ₗ[ℂ] M)
    fun x y h ↦ Subtype.ext (congrArg (Subtype.val : M → H →L[ℂ] H) h)
  exact exists_sum_minimalProj_of_finiteDimensional (M := M.center)
    (one_mem _) (IsStarProjection.one _)

/-- On a nontrivial Hilbert space, `1` is a minimal central projection of any factor `M`. -/
theorem isMinimalProj_one_center_of_isFactor {M : VonNeumannAlgebra H} [Nontrivial H]
    (hfac : M.IsFactor) : M.center.IsMinimalProj 1 := by
  rw [isMinimalProj_iff]
  refine ⟨one_mem _, IsStarProjection.one _, one_ne_zero, fun q hqM hq _ ↦ ?_⟩
  rw [hfac, mem_bot] at hqM; obtain ⟨c, rfl⟩ := hqM
  have hidem : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by
    have h := hq.isIdempotentElem.eq
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_smul, mul_one] at h
    rw [sub_smul, h, sub_self]
  rcases mul_eq_zero.mp (by linear_combination (smul_eq_zero.mp hidem).resolve_right one_ne_zero :
      c * (c - 1) = 0) with rfl | hc1
  · left; simp
  · right; simp [sub_eq_zero.mp hc1]

end MinimalAndCentral

/-! ### Section 4: Spatial Matrix Units and Type $\mathrm{I}_n$ Factorization -/

section MatrixUnits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_le_one_of_isStarProjection {p : H →L[ℂ] H} (hp : IsStarProjection p) :
    ‖p‖ ≤ 1 := by
  by_cases h0 : ‖p‖ = 0
  · linarith
  · have hsq : ‖p‖ * ‖p‖ = ‖p‖ := by
      rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    linarith [mul_left_cancel₀ h0 (hsq.trans (mul_one ‖p‖).symm)]

omit [CompleteSpace H] in
private lemma norm_sum_sq_of_pairwise_inner_eq_zero {ι : Type*} (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hC : ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    calc ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ)
        = ⟪∑ i ∈ s, f i, ∑ j ∈ s, f j⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      _ = ∑ i ∈ s, ∑ j ∈ s, ⟪f i, f j⟫_ℂ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
      _ = ((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
            push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj (Ne.symm hji))
              (fun h ↦ (h hi).elim), inner_self_eq_norm_sq_to_K]
            norm_cast
  exact_mod_cast hC

private lemma inner_isStarProjection_eq_norm_sq {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (x : H) : ⟪x, p x⟫_ℂ = ((‖p x‖ ^ 2 : ℝ) : ℂ) := by
  calc ⟪x, p x⟫_ℂ = ⟪x, (star p) (p x)⟫_ℂ := by
        rw [hp.isSelfAdjoint.star_eq]
        exact congrArg (⟪x, ·⟫_ℂ) (congr($hp.isIdempotentElem.eq x)).symm
    _ = ((‖p x‖ ^ 2 : ℝ) : ℂ) := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; norm_cast

private lemma norm_sum_orthogonal_isStarProjection_sq {ι : Type*} (s : Finset ι)
    (q : ι → H →L[ℂ] H) (hq : ∀ i ∈ s, IsStarProjection (q i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i * q j = 0) (x : H) :
    ‖(∑ i ∈ s, q i) x‖ ^ 2 = ∑ i ∈ s, ‖q i x‖ ^ 2 := by
  have hsum_proj := isStarProjection_sum_of_pairwise_orth s q hq horth
  have hC : ((‖(∑ i ∈ s, q i) x‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ s, ‖q i x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_isStarProjection_eq_norm_sq hsum_proj x, sum_apply, inner_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i hi ↦ inner_isStarProjection_eq_norm_sq (hq i hi) x
  exact_mod_cast hC

private lemma mul_init_of_star_mul_self {v e₀ : H →L[ℂ] H} (he₀ : IsStarProjection e₀)
    (hinit : star v * v = e₀) : v * e₀ = v := by
  have h : star (v * (1 - e₀)) * (v * (1 - e₀)) = 0 := by
    simp only [star_mul, star_sub, star_one, he₀.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (star v), hinit, mul_sub, mul_one, he₀.isIdempotentElem.eq, sub_self, mul_zero]
  have hn := CStarRing.norm_star_mul_self (x := v * (1 - e₀))
  rw [h, norm_zero, ← sq] at hn
  exact (sub_eq_zero.mp (by simpa [mul_sub] using norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))).symm

private lemma matrixUnit_mul_matrixUnit {n : ℕ} {e₀ : H →L[ℂ] H} (he₀ : IsStarProjection e₀)
    {v : Fin n → H →L[ℂ] H} (hinit : ∀ i, star (v i) * v i = e₀)
    (horth : ∀ i j, i ≠ j → star (v i) * v j = 0) (a b c d : Fin n) :
    (v a * star (v b)) * (v c * star (v d)) = if b = c then v a * star (v d) else 0 := by
  by_cases hbc : b = c
  · subst hbc; simp only [↓reduceIte]
    calc (v a * star (v b)) * (v b * star (v d))
        = (v a * (star (v b) * v b)) * star (v d) := by simp [mul_assoc]
      _ = v a * star (v d) := by rw [hinit b, mul_init_of_star_mul_self he₀ (hinit a)]
  · simp only [hbc, ↓reduceIte]
    calc (v a * star (v b)) * (v c * star (v d))
        = v a * (star (v b) * v c) * star (v d) := by simp [mul_assoc]
      _ = 0 := by rw [horth b c hbc, mul_zero, zero_mul]

private lemma star_mul_self_eq_norm_sq_smul_of_isMinimalProj
    {M : VonNeumannAlgebra H} [FiniteDimensional ℂ M] {e₀ : H →L[ℂ] H}
    (he₀ : M.IsMinimalProj e₀) {a : H →L[ℂ] H} (haM : a ∈ M) (hae₀ : a * e₀ = a) :
    star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) • e₀ := by
  have he₀_star_a : e₀ * star a = star a := by
    simpa [star_mul, he₀.2.1.isSelfAdjoint.star_eq] using congrArg star hae₀
  have hcorner : e₀ * (star a * a) * e₀ = star a * a := by
    rw [mul_assoc, mul_assoc, hae₀, ← mul_assoc, he₀_star_a]
  obtain ⟨c, hc⟩ := (isMinimalProj_iff_corner_eq_scalars.mp he₀).2.2.2 (star a * a)
    (mul_mem (star_mem haM) haM)
  rw [hcorner] at hc
  have hne : ∃ v : H, e₀ v ≠ 0 := by
    by_contra hall; push Not at hall; exact he₀.2.2.1 (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hne
  have hpos : (0 : ℝ) < ‖e₀ v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hinner_self : ⟪v, (star a * a) v⟫_ℂ = ((‖a v‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪v, (star a) (a v)⟫_ℂ = ((‖a v‖ ^ 2 : ℝ) : ℂ)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; norm_cast
  have hinner : ⟪v, (star a * a) v⟫_ℂ = c * ((‖e₀ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hc, smul_apply, inner_smul_right, inner_isStarProjection_eq_norm_sq he₀.2.1]
  have hcim : c.im = 0 := by
    have him := congrArg Complex.im (hinner_self.symm.trans hinner)
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hpos.ne'
  have hcre : 0 ≤ c.re := by
    have hre := congrArg Complex.re (hinner_self.symm.trans hinner)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    exact nonneg_of_mul_nonneg_left (hre ▸ sq_nonneg _) hpos
  have hnorm_e₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ * ‖e₀‖ = ‖e₀‖ := by
      rw [← CStarRing.norm_star_mul_self, he₀.2.1.isSelfAdjoint.star_eq,
        he₀.2.1.isIdempotentElem.eq]
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr he₀.2.2.1) (hsq.trans (mul_one ‖e₀‖).symm)
  have hnorm_c : ‖a‖ ^ 2 = c.re := by
    calc ‖a‖ ^ 2 = ‖star a * a‖ := by rw [CStarRing.norm_star_mul_self, sq]
      _ = ‖c‖ := by rw [hc, norm_smul, hnorm_e₀, mul_one]
      _ = c.re := by rw [Complex.norm_eq_sqrt_sq_add_sq, hcim]; simp [Real.sqrt_sq hcre]
  have hc_eq : c = ((‖a‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by rw [Complex.ofReal_re, hnorm_c]) (by rw [Complex.ofReal_im, hcim])
  rw [hc, hc_eq]

/-- **Spatial matrix-unit decomposition under a minimal central projection.** For any minimal
projection `z ∈ M.center` of a finite-dimensional von Neumann algebra `M`, there exist `n > 0`
and partial isometries `v : Fin n → H →L[ℂ] H` in `M` with common initial projection
`e₀ = star (v 0) * v 0` minimal in `M`, pairwise orthogonal final projections
`e i = v i * star (v i)` summing to `z`, and unique matrix-unit expansion
`z * T = ∑ i, ∑ j, C i j • (v i * star (v j))` for every `T ∈ M`. -/
theorem exists_matrixUnits_of_isMinimalProj_center {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {z : H →L[ℂ] H} (hz : M.center.IsMinimalProj z) :
    ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → H →L[ℂ] H),
      (∀ i, v i ∈ M) ∧ M.IsMinimalProj (star (v ⟨0, ‹0 < n›⟩) * v ⟨0, ‹0 < n›⟩) ∧
      (∀ i, star (v i) * v i = star (v ⟨0, ‹0 < n›⟩) * v ⟨0, ‹0 < n›⟩) ∧
      (∀ i j, i ≠ j → star (v i) * v j = 0) ∧ (∑ i, v i * star (v i) = z) ∧
      (∀ T ∈ M, ∃! C : Matrix (Fin n) (Fin n) ℂ,
        z * T = ∑ i, ∑ j, C i j • (v i * star (v j))) := by
  classical
  obtain ⟨n, e, hmin, horth, hsum⟩ :=
    exists_sum_minimalProj_of_finiteDimensional (M.center_le hz.1) hz.2.1
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦
    by subst h0; exact hz.2.2.1 (by simpa using hsum.symm)
  let i0 : Fin n := ⟨0, hn⟩
  have hez_pair := fun i ↦ mul_eq_self_of_sum_orthogonal_proj (fun k _ ↦ (hmin k).2.1)
    (fun k _ l _ ↦ horth k l) hsum (Finset.mem_univ i)
  have hez : ∀ i, e i * z = e i := fun i ↦ (hez_pair i).1
  have hze : ∀ i, z * e i = e i := fun i ↦ (hez_pair i).2
  have hconn : ∀ i : Fin n, ∃ a ∈ M, e i * a * e i0 ≠ 0 := by
    let S : Finset (Fin n) := Finset.univ.filter fun m ↦ ∃ a ∈ M, e m * a * e i0 ≠ 0
    have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, one_mem M,
      by simpa [(hmin i0).2.1.isIdempotentElem.eq] using (hmin i0).2.2.1⟩
    let q : H →L[ℂ] H := ∑ m ∈ S, e m
    have hq_proj : IsStarProjection q := isStarProjection_sum_of_pairwise_orth S e
      (fun m _ ↦ (hmin m).2.1) (fun m _ k _ ↦ horth m k)
    have hqne : q ≠ 0 := fun hq0 ↦ (hmin i0).2.2.1 <| by
      have h1 : q * e i0 = e i0 := (mul_eq_self_of_sum_orthogonal_proj (fun m _ ↦ (hmin m).2.1)
        (fun m _ k _ ↦ horth m k) (rfl : ∑ m ∈ S, e m = q) hi0S).2
      simpa [hq0] using h1.symm
    have hqz : q * z = q := by
      simp only [q, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ hez m
    have hzq : z * q = q := by
      simp only [q, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ hze m
    have hcross : ∀ m ∉ S, ∀ l ∈ S, ∀ x ∈ M, e m * x * e l = 0 := fun m hm l hl x hxM ↦ by
      by_contra hne
      obtain ⟨_, a, haM, ha⟩ := Finset.mem_filter.mp hl
      have h1 := star_mul_self_eq_norm_sq_smul_of_isMinimalProj (hmin l)
        (mul_mem (mul_mem (hmin m).1 hxM) (hmin l).1)
        (by simp [mul_assoc, (hmin l).2.1.isIdempotentElem.eq])
      have h2 : (e l * a * e i0) * star (e l * a * e i0) =
          ((‖star (e l * a * e i0)‖ ^ 2 : ℝ) : ℂ) • e l := by
        simpa [star_star] using star_mul_self_eq_norm_sq_smul_of_isMinimalProj (hmin l)
          (star_mem (mul_mem (mul_mem (hmin l).1 haM) (hmin i0).1))
          (by simp [star_mul, (hmin l).2.1.isSelfAdjoint.star_eq,
            (hmin l).2.1.isIdempotentElem.eq, mul_assoc])
      have hprod_ne : (e m * x * e l) * (e l * a * e i0) ≠ 0 := fun hzero ↦ by
        have h3 : (star (e m * x * e l) * (e m * x * e l)) *
            ((e l * a * e i0) * star (e l * a * e i0)) = 0 := by
          calc _ = star (e m * x * e l) * ((e m * x * e l) * (e l * a * e i0)) *
                star (e l * a * e i0) := by simp [mul_assoc]
            _ = 0 := by rw [hzero, mul_zero, zero_mul]
        rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul,
          (hmin l).2.1.isIdempotentElem.eq] at h3
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)))
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (star_ne_zero.mpr ha))))
          ((smul_eq_zero.mp h3).resolve_right (hmin l).2.2.1)
      refine hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x * e l * a,
        mul_mem (mul_mem hxM (hmin l).1) haM, fun h0 ↦ hprod_ne ?_⟩)
      calc (e m * x * e l) * (e l * a * e i0)
          = e m * x * (e l * e l) * a * e i0 := by simp [mul_assoc]
        _ = 0 := by rw [(hmin l).2.1.isIdempotentElem.eq]; simpa [mul_assoc] using h0
    have hq_center : q ∈ M.center := by
      rw [mem_center_iff, mem_commutant_iff]
      refine ⟨sum_mem fun m _ ↦ (hmin m).1, fun x hxM ↦ ?_⟩
      have hzq_sub : z - q = ∑ m ∈ Sᶜ, e m := by rw [← hsum, ← Finset.sum_add_sum_compl S e]; abel
      have hzero_block : ∀ y ∈ M, (z - q) * y * q = 0 := fun y hyM ↦ by
        rw [hzq_sub]; simp only [q, Finset.sum_mul]
        exact Finset.sum_eq_zero fun m hm ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun l hl ↦ hcross m (Finset.mem_compl.mp hm) l hl y hyM
      have h1 : z * x * q = q * x * q :=
        sub_eq_zero.mp (by simpa [sub_mul] using hzero_block x hxM)
      have h2 : q * x * z = q * x * q := sub_eq_zero.mp <| by
        simpa [mul_sub, star_mul, star_sub, hz.2.1.isSelfAdjoint.star_eq,
          hq_proj.isSelfAdjoint.star_eq, mul_assoc] using
          congrArg star (hzero_block (star x) (star_mem hxM))
      have hxz : x * z = z * x := (mul_comm_of_mem_center hz.1 hxM).symm
      calc x * q = (x * z) * q := by rw [mul_assoc, hzq]
        _ = q * (z * x) := by rw [hxz, h1, ← h2, mul_assoc, hxz]
        _ = q * x := by rw [← mul_assoc, hqz]
    have hq_eq_z : q = z := (hz.2.2.2 q hq_center hq_proj hqz).resolve_left hqne
    intro i; by_contra hi
    have hiS : i ∉ S := by simpa [S] using hi
    refine (hmin i).2.2.1 ?_
    rw [← hze i, ← hq_eq_z]; simp only [q, Finset.sum_mul]
    exact Finset.sum_eq_zero fun m hm ↦ horth m i (fun h ↦ hiS (h ▸ hm))
  choose a haM ha_ne using hconn
  let v : Fin n → H →L[ℂ] H := fun i ↦
    if i = i0 then e i0 else ((‖e i * a i * e i0‖⁻¹ : ℝ) : ℂ) • (e i * a i * e i0)
  have hvM : ∀ i, v i ∈ M := fun i ↦ by
    by_cases hi : i = i0
    · simpa [v, hi] using (hmin i0).1
    · simp only [v, hi, ↓reduceIte]
      exact SMulMemClass.smul_mem _ (mul_mem (mul_mem (hmin i).1 (haM i)) (hmin i0).1)
  have hv_left : ∀ i, e i * v i = v i := fun i ↦ by
    by_cases hi : i = i0 <;> simp [v, hi, ← mul_assoc, (hmin _).2.1.isIdempotentElem.eq]
  have hv_right : ∀ i, v i * e i0 = v i := fun i ↦ by
    by_cases hi : i = i0 <;> simp [v, hi, mul_assoc, (hmin i0).2.1.isIdempotentElem.eq]
  have hinv_sq : ∀ i, (((‖e i * a i * e i0‖⁻¹ : ℝ) : ℂ) * ((‖e i * a i * e i0‖⁻¹ : ℝ) : ℂ)) *
      ((‖e i * a i * e i0‖ ^ 2 : ℝ) : ℂ) = 1 := fun i ↦ by
    have hpos : ‖e i * a i * e i0‖ ≠ 0 := norm_ne_zero_iff.mpr (ha_ne i)
    exact_mod_cast (by field_simp [hpos] :
      (‖e i * a i * e i0‖⁻¹ * ‖e i * a i * e i0‖⁻¹) * ‖e i * a i * e i0‖ ^ 2 = 1)
  have hv_star_mul : ∀ i, star (v i) * v i = e i0 := fun i ↦ by
    by_cases hi : i = i0
    · subst hi; simp [v, (hmin i0).2.1.isSelfAdjoint.star_eq, (hmin i0).2.1.isIdempotentElem.eq]
    · simp only [v, hi, ↓reduceIte, star_smul, RCLike.star_def, Complex.conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [star_mul_self_eq_norm_sq_smul_of_isMinimalProj (hmin i0)
        (mul_mem (mul_mem (hmin i).1 (haM i)) (hmin i0).1)
        (by simp [mul_assoc, (hmin i0).2.1.isIdempotentElem.eq]), smul_smul, hinv_sq i, one_smul]
  have hv_mul_star : ∀ i, v i * star (v i) = e i := fun i ↦ by
    by_cases hi : i = i0
    · subst hi; simp [v, (hmin i0).2.1.isSelfAdjoint.star_eq, (hmin i0).2.1.isIdempotentElem.eq]
    · have h := star_mul_self_eq_norm_sq_smul_of_isMinimalProj (hmin i)
        (star_mem (mul_mem (mul_mem (hmin i).1 (haM i)) (hmin i0).1))
        (by simp [star_mul, (hmin i).2.1.isSelfAdjoint.star_eq,
          (hmin i).2.1.isIdempotentElem.eq, mul_assoc])
      simp only [star_star, norm_star] at h
      simp only [v, hi, ↓reduceIte, star_smul, RCLike.star_def, Complex.conj_ofReal,
        smul_mul_assoc, mul_smul_comm, smul_smul, h, ← mul_assoc, hinv_sq i, one_smul]
  have hv_orth : ∀ i j, i ≠ j → star (v i) * v j = 0 := fun i j hij ↦ by
    have hsi : star (v i) = star (v i) * e i := by
      simpa [star_mul, (hmin i).2.1.isSelfAdjoint.star_eq] using congrArg star (hv_left i).symm
    rw [hsi, ← hv_left j, mul_assoc (star (v i)), ← mul_assoc (e i), horth i j hij,
      zero_mul, mul_zero]
  refine ⟨n, hn, v, hvM, hv_star_mul i0 ▸ hmin i0, fun i ↦ by rw [hv_star_mul i, hv_star_mul i0],
    hv_orth, by simpa [hv_mul_star] using hsum, fun T hTM ↦ ?_⟩
  choose C hC using fun i j ↦ (isMinimalProj_iff_corner_eq_scalars.mp (hmin i0)).2.2.2
    (star (v i) * T * v j) (mul_mem (mul_mem (star_mem (hvM i)) hTM) (hvM j))
  have he_star : ∀ i, e i0 * star (v i) = star (v i) := fun i ↦ by
    simpa [star_mul, (hmin i0).2.1.isSelfAdjoint.star_eq] using congrArg star (hv_right i)
  have hc_eq : ∀ i j, star (v i) * T * v j = C i j • e i0 := fun i j ↦ by
    calc star (v i) * T * v j = (e i0 * star (v i)) * T * (v j * e i0) := by
          rw [he_star i, hv_right j]
      _ = e i0 * (star (v i) * T * v j) * e i0 := by simp [mul_assoc]
      _ = C i j • e i0 := hC i j
  refine ⟨C, ?_, fun D hD ↦ ?_⟩
  · have hterm : ∀ i j, e i * T * e j = C i j • (v i * star (v j)) := fun i j ↦ by
      calc e i * T * e j = v i * (star (v i) * T * v j) * star (v j) := by
            rw [← hv_mul_star i, ← hv_mul_star j]; simp [mul_assoc]
        _ = C i j • (v i * star (v j)) := by
            rw [hc_eq i j, mul_smul_comm, smul_mul_assoc, hv_right i]
    calc z * T = (∑ i, e i) * T * (∑ j, e j) := by
          rw [hsum, mul_assoc, ← mul_comm_of_mem_center hz.1 hTM, ← mul_assoc,
            hz.2.1.isIdempotentElem.eq]
      _ = ∑ i, ∑ j, C i j • (v i * star (v j)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  · ext i j
    have hproj : star (v i) * (z * T) * v j = D i j • e i0 := by
      rw [hD, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
        · simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc]
          rw [hv_star_mul i, mul_assoc, hv_star_mul j, (hmin i0).2.1.isIdempotentElem.eq]
        · exact fun l _ hlj ↦ by
            simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hv_orth l j hlj, mul_zero,
              smul_zero]
        · exact fun h ↦ (h (Finset.mem_univ j)).elim
      · intro k _ hki; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_eq_zero fun l _ ↦ by
          simp only [mul_smul_comm, ← mul_assoc, hv_orth i k (Ne.symm hki), zero_mul, smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ i)).elim
    have hsi : star (v i) * z = star (v i) := by
      have h1 : star (v i) * e i = star (v i) := by
        simpa [star_mul, (hmin i).2.1.isSelfAdjoint.star_eq] using congrArg star (hv_left i)
      rw [← h1, mul_assoc, hez i]
    have hsub : (D i j - C i j) • e i0 = 0 := by
      rw [sub_smul, ← hproj, ← hc_eq i j, ← mul_assoc, hsi, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hmin i0).2.2.1)

/-- **Spatial Type $\mathrm{I}_n$ factorization of a finite-dimensional factor.** Every
finite-dimensional concrete factor `M : VonNeumannAlgebra H` on a nontrivial Hilbert space `H`
admits a full system of spatial matrix units `u i j = v i * star (v j)` in `M` with
`∑ i, u i i = 1`. -/
theorem exists_matrixUnits_of_isFactor_finiteDimensional {M : VonNeumannAlgebra H}
    [Nontrivial H] [FiniteDimensional ℂ M] (hfac : M.IsFactor) :
    ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → H →L[ℂ] H),
      (∀ i, v i ∈ M) ∧ M.IsMinimalProj (star (v ⟨0, ‹0 < n›⟩) * v ⟨0, ‹0 < n›⟩) ∧
      (∀ i, star (v i) * v i = star (v ⟨0, ‹0 < n›⟩) * v ⟨0, ‹0 < n›⟩) ∧
      (∀ i j, i ≠ j → star (v i) * v j = 0) ∧ (∑ i, v i * star (v i) = 1) ∧
      (∀ T ∈ M, ∃! C : Matrix (Fin n) (Fin n) ℂ,
        T = ∑ i, ∑ j, C i j • (v i * star (v j))) := by
  obtain ⟨n, hn, v, hvM, hmin, hinit, horth, hsum, hexp⟩ :=
    exists_matrixUnits_of_isMinimalProj_center (isMinimalProj_one_center_of_isFactor hfac)
  exact ⟨n, hn, v, hvM, hmin, hinit, horth, hsum, fun T hT ↦ by simpa using hexp T hT⟩

/-- Every finite-dimensional concrete factor `M : VonNeumannAlgebra H` on a nontrivial Hilbert space
is `*`-isomorphic to `Matrix (Fin n) (Fin n) ℂ` for some `n > 0`. -/
theorem exists_starAlgEquiv_matrix_of_isFactor_finiteDimensional {M : VonNeumannAlgebra H}
    [Nontrivial H] [FiniteDimensional ℂ M] (hfac : M.IsFactor) :
    ∃ n : ℕ, 0 < n ∧ Nonempty (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] M) := by
  classical
  obtain ⟨n, hn, v, hvM, hmin, hinit, horth, hsum, hexp⟩ :=
    exists_matrixUnits_of_isFactor_finiteDimensional hfac
  let Φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M :=
    { toFun := fun C ↦ ⟨∑ i, ∑ j, C i j • (v i * star (v j)), sum_mem fun i _ ↦ sum_mem fun j _ ↦
        SMulMemClass.smul_mem _ (mul_mem (hvM i) (star_mem (hvM j)))⟩
      map_one' := Subtype.ext <| by
        change ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℂ) i j • (v i * star (v j)) = 1
        rw [← hsum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp [Matrix.one_apply_eq]
      map_mul' := fun C D ↦ Subtype.ext <| by
        change ∑ i, ∑ l, (C * D) i l • (v i * star (v l)) =
          (∑ i, ∑ j, C i j • (v i * star (v j))) * (∑ k, ∑ l, D k l • (v k * star (v l)))
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        have hrhs : (∑ j, (C i j • (v i * star (v j))) *
            ∑ k, ∑ l, D k l • (v k * star (v l))) =
            ∑ j, ∑ l, (C i j * D j l) • (v i * star (v l)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum, Finset.sum_eq_single j]
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [smul_mul_assoc, mul_smul_comm, smul_smul,
                matrixUnit_mul_matrixUnit hmin.2.1 hinit horth i j j l,
                ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
            · intro k _ hkj; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun l _ ↦ by
                rw [smul_mul_assoc, mul_smul_comm,
                  matrixUnit_mul_matrixUnit hmin.2.1 hinit horth i j k l,
                  ite_eq_right_iff.mpr fun h ↦ (hkj h.symm).elim, smul_zero, smul_zero]
            · exact fun h ↦ (h (Finset.mem_univ j)).elim
        rw [hrhs, Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_apply, Finset.sum_smul]
      map_zero' := Subtype.ext (by simp)
      map_add' := fun C D ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (C i j + D i j) • (v i * star (v j)) =
          (∑ i, ∑ j, C i j • (v i * star (v j))) + ∑ i, ∑ j, D i j • (v i * star (v j))
        simp [add_smul, Finset.sum_add_distrib]
      commutes' := fun c ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c) i j • (v i * star (v j)) =
          c • (1 : H →L[ℂ] H)
        rw [← hsum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne (Ne.symm hji)])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_eq]
      map_star' := fun C ↦ Subtype.ext <| by
        change ∑ i, ∑ j, (star C) i j • (v i * star (v j)) =
          star (∑ i, ∑ j, C i j • (v i * star (v j)))
        rw [star_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.star_apply, star_smul] }
  refine ⟨n, hn, ⟨StarAlgEquiv.ofBijective Φ ⟨fun C D hCD ↦ ?_, fun T ↦ ?_⟩⟩⟩
  · obtain ⟨_, _, huniq⟩ := hexp (Φ D).val (Φ D).property
    exact (huniq C (congrArg Subtype.val hCD.symm)).trans (huniq D rfl).symm
  · obtain ⟨C, hC, _⟩ := hexp T.val T.property; exact ⟨C, Subtype.ext hC.symm⟩

/-- **Operator-norm domination for spatial matrix-unit combinations.** Given partial isometries
`v : Fin n → H →L[ℂ] H` with common initial projection `e₀` and pairwise orthogonal ranges, the
operator norm of `∑ i, ∑ j, C i j • (v i * star (v j))` on `H` is bounded above by the Euclidean
operator norm `‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C‖`. -/
theorem norm_sum_matrixUnits_le {n : ℕ} {e₀ : H →L[ℂ] H} (he₀ : IsStarProjection e₀)
    {v : Fin n → H →L[ℂ] H} (hinit : ∀ i, star (v i) * v i = e₀)
    (horth : ∀ i j, i ≠ j → star (v i) * v j = 0) (C : Matrix (Fin n) (Fin n) ℂ) :
    ‖∑ i, ∑ j, C i j • (v i * star (v j))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C‖ := by
  classical
  let T_C := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_C) fun x ↦ ?_
  let w : Fin n → H := fun j ↦ star (v j) x
  have hv_inner : ∀ i k (a b : H), ⟪v i a, v k b⟫_ℂ = if i = k then ⟪a, e₀ b⟫_ℂ else 0 := by
    intro i k a b
    have hcomp : (star (v i)) ((v k) b) = (star (v i) * v k) b := rfl
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hcomp]
    by_cases h : i = k <;> simp [h, hinit, horth]
  have hv_norm_sq : ∀ i (a : H), ‖v i a‖ ^ 2 ≤ ‖a‖ ^ 2 := fun i a ↦ by
    have h1 : ⟪a, e₀ a⟫_ℂ = ((‖v i a‖ ^ 2 : ℝ) : ℂ) := by
      have h := (hv_inner i i a a).symm
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, inner_self_eq_norm_sq_to_K] at h
      exact h.trans (by norm_cast)
    have heq : ‖v i a‖ ^ 2 = ‖e₀ a‖ ^ 2 :=
      Complex.ofReal_injective (h1.symm.trans (inner_isStarProjection_eq_norm_sq he₀ a))
    have hle : ‖e₀ a‖ ≤ ‖a‖ := (e₀.le_opNorm a).trans
      ((mul_le_mul_of_nonneg_right (norm_le_one_of_isStarProjection he₀) (norm_nonneg a)).trans_eq
        (one_mul ‖a‖))
    exact heq ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnorm_Ax_sq : ‖(∑ i, ∑ j, C i j • (v i * star (v j))) x‖ ^ 2 ≤
      ∑ i, ‖∑ j, C i j • w j‖ ^ 2 := by
    have hsum_apply : (∑ i, ∑ j, C i j • (v i * star (v j))) x = ∑ i, v i (∑ j, C i j • w j) := by
      simp only [sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_apply, map_smul]; rfl
    rw [hsum_apply, norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ _
      (fun i _ k _ hik ↦ by rw [hv_inner i k, ite_eq_right_iff.mpr fun h ↦ (hik h).elim])]
    exact Finset.sum_le_sum fun i _ ↦ hv_norm_sq i _
  have hsum_w_sq : ∑ j, ‖w j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let P : H →L[ℂ] H := ∑ j, v j * star (v j)
    have hP : IsStarProjection P := isStarProjection_sum_of_pairwise_orth Finset.univ
      (fun j ↦ v j * star (v j))
      (fun i _ ↦ ⟨by change (v i * star (v i)) * (v i * star (v i)) = v i * star (v i)
                     simpa using matrixUnit_mul_matrixUnit he₀ hinit horth i i i i,
        by change star (v i * star (v i)) = v i * star (v i); simp [star_mul]⟩)
      (fun i _ k _ hik ↦ by simpa [hik] using matrixUnit_mul_matrixUnit he₀ hinit horth i i k k)
    have hPw : (∑ j, ‖w j‖ ^ 2 : ℝ) = ‖P x‖ ^ 2 := by
      have hC : ((∑ j, ‖w j‖ ^ 2 : ℝ) : ℂ) = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_isStarProjection_eq_norm_sq hP x]
        simp only [P, sum_apply, inner_sum]; push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Function.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, inner_self_eq_norm_sq_to_K]; simp [w]
      exact_mod_cast hC
    have hle : ‖P x‖ ≤ ‖x‖ := (P.le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (norm_le_one_of_isStarProjection hP) (norm_nonneg x)).trans_eq
        (one_mul ‖x‖))
    exact hPw ▸ pow_le_pow_left₀ (norm_nonneg _) hle 2
  let E : Submodule ℂ H := Submodule.span ℂ (Set.range w)
  have : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  let b := stdOrthonormalBasis ℂ E
  let wE : Fin n → E := fun j ↦ ⟨w j, Submodule.subset_span ⟨j, rfl⟩⟩
  have hparseval : ∀ u : E, ‖(u : H)‖ ^ 2 = ∑ α, ‖⟪b α, u⟫_ℂ‖ ^ 2 :=
    fun u ↦ by simpa [Submodule.norm_coe] using (b.sum_sq_norm_inner_right u).symm
  have hstep : ∑ i, ‖∑ j, C i j • w j‖ ^ 2 ≤ ‖T_C‖ ^ 2 * ∑ j, ‖w j‖ ^ 2 := by
    have hlhs : ∑ i, ‖∑ j, C i j • w j‖ ^ 2 = ∑ α, ∑ i, ‖∑ j, C i j * ⟪b α, wE j⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoe : (∑ j, C i j • w j) = ((∑ j, C i j • wE j : E) : H) := by simp [wE]
      rw [hcoe, hparseval]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [inner_sum, inner_smul_right]
    have hrhs : ∑ j, ‖w j‖ ^ 2 = ∑ α, ∑ j, ‖⟪b α, wE j⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ hparseval (wE j)
    rw [hlhs, hrhs, Finset.mul_sum]; refine Finset.sum_le_sum fun α _ ↦ ?_
    let ξ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ ⟪b α, wE j⟫_ℂ)
    have hnorm1 : ∑ i, ‖∑ j, C i j * ⟪b α, wE j⟫_ℂ‖ ^ 2 = ‖T_C ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hTξ : (T_C ξ).ofLp i = ∑ j, C i j * ⟪b α, wE j⟫_ℂ := by
        simp [T_C, ξ, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct]
      change ‖∑ j, C i j * ⟪b α, wE j⟫_ℂ‖ ^ 2 = ‖(T_C ξ).ofLp i‖ ^ 2; rw [hTξ]
    rw [hnorm1, ← EuclideanSpace.norm_sq_eq ξ, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T_C.le_opNorm ξ) 2
  have hsq : ‖(∑ i, ∑ j, C i j • (v i * star (v j))) x‖ ^ 2 ≤ (‖T_C‖ * ‖x‖) ^ 2 :=
    hnorm_Ax_sq.trans (hstep.trans ((by gcongr : ‖T_C‖ ^ 2 * ∑ j, ‖w j‖ ^ 2 ≤
      ‖T_C‖ ^ 2 * ‖x‖ ^ 2).trans_eq (mul_pow _ _ _).symm))
  nlinarith [norm_nonneg ((∑ i, ∑ j, C i j • (v i * star (v j))) x),
    mul_nonneg (norm_nonneg T_C) (norm_nonneg x)]

/-- **Commutant projection lifting.** Given spatial matrix units `v i * star (v j)` under a
minimal central projection `z` with common initial projection `e₀`, lifting any `*`-projection
`P ≤ e₀` to `Q = ∑ i, v i * P * star (v i)` yields a `*`-projection `Q ∈ M.commutant` with
`Q * z = Q` and `z * Q = Q`. -/
theorem lift_starProjection_mem_commutant {M : VonNeumannAlgebra H} {n : ℕ}
    {z e₀ P : H →L[ℂ] H} (hz : z ∈ M.center) {v : Fin n → H →L[ℂ] H}
    (hinit : ∀ i, star (v i) * v i = e₀) (horth : ∀ i j, i ≠ j → star (v i) * v j = 0)
    (hsum : ∑ i, v i * star (v i) = z)
    (hexp : ∀ T ∈ M, ∃ C : Matrix (Fin n) (Fin n) ℂ,
      z * T = ∑ i, ∑ j, C i j • (v i * star (v j)))
    (hP : IsStarProjection P) (he₀P : e₀ * P = P) :
    let Q := ∑ i, v i * P * star (v i)
    IsStarProjection Q ∧ Q * z = Q ∧ z * Q = Q ∧ Q ∈ M.commutant := by
  intro Q
  by_cases hn : n = 0
  · subst hn; have hQ0 : Q = 0 := by simp [Q]
    exact ⟨hQ0 ▸ IsStarProjection.zero _, by simp [hQ0], by simp [hQ0], hQ0 ▸ zero_mem _⟩
  · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have he₀_sa : star e₀ = e₀ := by rw [← hinit i0, star_mul, star_star]
    have hPe₀ : P * e₀ = P := by
      simpa [star_mul, he₀_sa, hP.isSelfAdjoint.star_eq] using congrArg star he₀P
    have hmul_PP : ∀ i k : Fin n, (v i * P * star (v i)) * (v k * P * star (v k)) =
        if i = k then v i * P * star (v k) else 0 := fun i k ↦ by
      rw [mul_assoc (v i * P), ← mul_assoc (star (v i)) (v k * P), ← mul_assoc (star (v i))]
      by_cases hik : i = k
      · subst hik; rw [hinit i, he₀P, ← mul_assoc (v i * P), mul_assoc (v i),
          hP.isIdempotentElem.eq]; simp
      · simp [hik, horth i k hik]
    have hmul_Pu : ∀ i k b : Fin n, (v i * P * star (v i)) * (v k * star (v b)) =
        if i = k then v i * P * star (v b) else 0 := fun i k b ↦ by
      rw [mul_assoc (v i * P), ← mul_assoc (star (v i))]
      by_cases hik : i = k
      · subst hik; rw [hinit i, ← mul_assoc (v i * P), mul_assoc (v i), hPe₀]; simp
      · simp [hik, horth i k hik]
    have hmul_uP : ∀ a b i : Fin n, (v a * star (v b)) * (v i * P * star (v i)) =
        if b = i then v a * P * star (v i) else 0 := fun a b i ↦ by
      rw [mul_assoc (v a), ← mul_assoc (star (v b)) (v i * P), ← mul_assoc (star (v b))]
      by_cases hbi : b = i
      · subst hbi; rw [hinit b, he₀P, ← mul_assoc]; simp
      · simp [hbi, horth b i hbi]
    have hQ_proj : IsStarProjection Q := isStarProjection_sum_of_pairwise_orth Finset.univ
      (fun i ↦ v i * P * star (v i))
      (fun i _ ↦ ⟨by change (v i * P * star (v i)) * (v i * P * star (v i)) = v i * P * star (v i)
                     simpa using hmul_PP i i,
        by change star (v i * P * star (v i)) = v i * P * star (v i)
           simp [star_mul, hP.isSelfAdjoint.star_eq, mul_assoc]⟩)
      (fun i _ k _ hik ↦ by simpa [hik] using hmul_PP i k)
    have hQz : Q * z = Q := by
      rw [← hsum]; simp only [Q, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i
        (fun k _ hki ↦ by simpa [Ne.symm hki] using hmul_Pu i k k)
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simpa using hmul_Pu i i i
    have hzQ : z * Q = Q := by
      have hz_sa : star z = z := by
        rw [← hsum, star_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [star_mul]
      simpa [star_mul, hz_sa, hQ_proj.isSelfAdjoint.star_eq] using congrArg star hQz
    have hcomm_u : ∀ a b : Fin n, (v a * star (v b)) * Q = Q * (v a * star (v b)) := fun a b ↦ by
      have hl : (v a * star (v b)) * Q = v a * P * star (v b) := by
        simp only [Q, Finset.mul_sum]
        rw [Finset.sum_eq_single b (fun i _ hib ↦ by simpa [Ne.symm hib] using hmul_uP a b i)
          (fun h ↦ (h (Finset.mem_univ b)).elim)]
        simpa using hmul_uP a b b
      have hr : Q * (v a * star (v b)) = v a * P * star (v b) := by
        simp only [Q, Finset.sum_mul]
        rw [Finset.sum_eq_single a (fun i _ hia ↦ by simpa [hia] using hmul_Pu i a b)
          (fun h ↦ (h (Finset.mem_univ a)).elim)]
        simpa using hmul_Pu a a b
      exact hl.trans hr.symm
    refine ⟨hQ_proj, hQz, hzQ, mem_commutant_iff.mpr fun T hTM ↦ ?_⟩
    obtain ⟨C, hC⟩ := hexp T hTM
    have hzT_comm : (z * T) * Q = Q * (z * T) := by
      rw [hC, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_mul_assoc, mul_smul_comm, hcomm_u a b]
    calc T * Q = (T * z) * Q := by rw [mul_assoc, hzQ]
      _ = Q * T := by rw [← mul_comm_of_mem_center hz hTM, hzT_comm, ← mul_assoc, hQz]

end MatrixUnits
end VonNeumannAlgebra

/-! ### Section 5: Finite-Dimensional Powers–Størmer Trace Inequality and Vector Bound -/

namespace LinearMap
section PowersStormerFinite

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private lemma IsSymmetric.operatorAbs_eq_cfc_abs {L : E →ₗ[ℂ] E} (hL : L.IsSymmetric) :
    L.operatorAbs = hL.cfc abs := by
  refine (IsPositive.eq_operatorAbs (hL.isPositive_cfc_iff.mpr fun _ _ ↦ abs_nonneg _) ?_).symm
  change hL.cfc abs * hL.cfc abs = L.adjoint * L
  have hsq : (abs * abs : ℝ → ℝ) = (_root_.id * _root_.id : ℝ → ℝ) := by
    ext x; simp [Pi.mul_apply, abs_mul_abs_self]
  rw [← hL.cfc_mul, hL.adjoint_eq, hsq, hL.cfc_mul, hL.cfc_id]

/-- **Finite-dimensional Powers–Størmer trace inequality.** For any two positive endomorphisms
`S, T : E →ₗ[ℂ] E` on a finite-dimensional complex inner product space `E`,
$$\mathrm{Re}\,\mathrm{Tr}(S) + \mathrm{Re}\,\mathrm{Tr}(T) - \mathrm{Re}\,\mathrm{Tr}(|T - S|)
\le 2\,\mathrm{Re}\,\mathrm{Tr}(\sqrt{S}\,\sqrt{T}).$$ -/
theorem powersStormer_trace_ineq {S T : E →ₗ[ℂ] E} (hS : S.IsPositive) (hT : T.IsPositive) :
    (S.trace ℂ E).re + (T.trace ℂ E).re - ((T - S).operatorAbs.trace ℂ E).re ≤
      2 * ((hS.sqrt * hT.sqrt).trace ℂ E).re := by
  let A : E →ₗ[ℂ] E := hS.sqrt; let B : E →ₗ[ℂ] E := hT.sqrt
  have hAA : A * A = S := hS.sqrt_sq; have hBB : B * B = T := hT.sqrt_sq
  have hAB_sym : (A - B).IsSymmetric := hS.sqrt_isSymmetric.sub hT.sqrt_isSymmetric
  have hTS_sym : (T - S).IsSymmetric := hT.isSymmetric.sub hS.isSymmetric
  let sgn : ℝ → ℝ := fun μ ↦ if 0 ≤ μ then 1 else -1
  let R : E →ₗ[ℂ] E := hAB_sym.cfc sgn
  have hR_sym : R.IsSymmetric := hAB_sym.isSymmetric_cfc sgn
  have hR_norm : ∀ w : E, ‖R w‖ ≤ ‖w‖ := fun w ↦ by
    simpa [R] using hAB_sym.norm_cfc_apply_le sgn (c := 1)
      (fun μ _ ↦ by by_cases hμ : 0 ≤ μ <;> simp [sgn, hμ]) w
  have hST_eq : S - T = (2⁻¹ : ℂ) • ((A - B) * (A + B) + (A + B) * (A - B)) := by
    have hprod : (A - B) * (A + B) + (A + B) * (A - B) = (2 : ℂ) • (S - T) := by
      rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, hAA, hBB, two_smul]; abel
    rw [hprod, smul_smul]; norm_num
  let g := hAB_sym.eigenvectorBasis rfl; let μ := hAB_sym.eigenvalues rfl
  have hg_one : ∀ a, ⟪g a, g a⟫_ℂ = 1 := fun a ↦ by
    rw [inner_self_eq_norm_sq_to_K, g.orthonormal.1 a]; norm_num
  have hlower : (S.trace ℂ E).re + (T.trace ℂ E).re - 2 * ((A * B).trace ℂ E).re ≤
      ((R * (S - T)).trace ℂ E).re := by
    have htr_diff : (S.trace ℂ E).re + (T.trace ℂ E).re - 2 * ((A * B).trace ℂ E).re =
        ∑ a, μ a ^ 2 := by
      have hsq : ((A - B) * (A - B)).trace ℂ E =
          S.trace ℂ E + T.trace ℂ E - (2 : ℂ) * (A * B).trace ℂ E := by
        have hexp : (A - B) * (A - B) = S + T - (A * B + B * A) := by
          rw [sub_mul, mul_sub, mul_sub, hAA, hBB]; abel
        rw [hexp, map_sub, map_add, map_add, LinearMap.trace_mul_comm (R := ℂ) B A, two_mul]
      have hre := congrArg Complex.re hsq
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero] at hre
      rw [← hre, LinearMap.trace_eq_sum_inner ((A - B) * (A - B)) g, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have heig : (A - B) (g a) = (μ a : ℂ) • g a := hAB_sym.apply_eigenvectorBasis rfl a
      rw [mul_apply_eq_comp, heig, map_smul, heig, smul_smul, inner_smul_right, hg_one a,
        mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [htr_diff, LinearMap.trace_eq_sum_inner (R * (S - T)) g, Complex.re_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have heig : (A - B) (g a) = (μ a : ℂ) • g a := hAB_sym.apply_eigenvectorBasis rfl a
    have hRg : R (g a) = (sgn (μ a) : ℂ) • g a := hAB_sym.cfc_apply_eigenvectorBasis rfl sgn a
    have hterm : ⟪g a, (R * (S - T)) (g a)⟫_ℂ = ((|μ a| : ℝ) : ℂ) * ⟪g a, (A + B) (g a)⟫_ℂ := by
      have h1 : ⟪g a, (A - B) ((A + B) (g a))⟫_ℂ = (μ a : ℂ) * ⟪g a, (A + B) (g a)⟫_ℂ := by
        rw [← hAB_sym (g a) ((A + B) (g a)), heig, inner_smul_left, Complex.conj_ofReal]
      have h2 : ⟪g a, (A + B) ((A - B) (g a))⟫_ℂ = (μ a : ℂ) * ⟪g a, (A + B) (g a)⟫_ℂ := by
        rw [heig, map_smul, inner_smul_right]
      have habs : sgn (μ a) * μ a = |μ a| := by
        by_cases h : 0 ≤ μ a
        · simp [sgn, h, abs_of_nonneg h]
        · simp [sgn, h, abs_of_neg (lt_of_not_ge h)]
      calc ⟪g a, (R * (S - T)) (g a)⟫_ℂ
          = (sgn (μ a) : ℂ) * ((2⁻¹ : ℂ) *
              (⟪g a, (A - B) ((A + B) (g a))⟫_ℂ + ⟪g a, (A + B) ((A - B) (g a))⟫_ℂ)) := by
              rw [mul_apply_eq_comp, ← hR_sym (g a) ((S - T) (g a)), hRg, hST_eq,
                LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
                inner_smul_left, inner_smul_right, inner_add_right, Complex.conj_ofReal]
        _ = ((|μ a| : ℝ) : ℂ) * ⟪g a, (A + B) (g a)⟫_ℂ := by rw [h1, h2, ← habs]; push_cast; ring
    have hre_term : (⟪g a, (R * (S - T)) (g a)⟫_ℂ).re =
        |μ a| * ((⟪g a, A (g a)⟫_ℂ).re + (⟪g a, B (g a)⟫_ℂ).re) := by
      rw [hterm, LinearMap.add_apply, inner_add_right, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    have hA_nonneg : 0 ≤ (⟪g a, A (g a)⟫_ℂ).re := by
      simpa [hS.sqrt_isSymmetric (g a) (g a)] using hS.sqrt_isPositive.re_inner_nonneg_left (g a)
    have hB_nonneg : 0 ≤ (⟪g a, B (g a)⟫_ℂ).re := by
      simpa [hT.sqrt_isSymmetric (g a) (g a)] using hT.sqrt_isPositive.re_inner_nonneg_left (g a)
    have hdiff_mu : (⟪g a, A (g a)⟫_ℂ).re - (⟪g a, B (g a)⟫_ℂ).re = μ a := by
      have h : ⟪g a, (A - B) (g a)⟫_ℂ = (μ a : ℂ) := by
        rw [heig, inner_smul_right, hg_one a, mul_one]
      simpa [LinearMap.sub_apply, inner_sub_right] using congrArg Complex.re h
    have habs_le : |μ a| ≤ (⟪g a, A (g a)⟫_ℂ).re + (⟪g a, B (g a)⟫_ℂ).re := by
      rw [← hdiff_mu, abs_le]; constructor <;> linarith
    rw [hre_term, ← sq_abs, sq]; exact mul_le_mul_of_nonneg_left habs_le (abs_nonneg (μ a))
  let f := hTS_sym.eigenvectorBasis rfl; let lam := hTS_sym.eigenvalues rfl
  have hupper : ((R * (S - T)).trace ℂ E).re ≤ ((T - S).operatorAbs.trace ℂ E).re := by
    have hneg : S - T = -(T - S) := by abel
    rw [hneg, mul_neg, map_neg, Complex.neg_re, hTS_sym.operatorAbs_eq_cfc_abs,
      LinearMap.trace_eq_sum_inner (R * (T - S)) f,
      LinearMap.trace_eq_sum_inner (hTS_sym.cfc abs) f,
      Complex.re_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have heig : (T - S) (f b) = (lam b : ℂ) • f b := hTS_sym.apply_eigenvectorBasis rfl b
    have heig_abs : hTS_sym.cfc abs (f b) = ((|lam b| : ℝ) : ℂ) • f b :=
      hTS_sym.cfc_apply_eigenvectorBasis rfl abs b
    have hf_one : ⟪f b, f b⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, f.orthonormal.1 b]; norm_num
    rw [mul_apply_eq_comp, heig, map_smul, inner_smul_right, heig_abs, inner_smul_right, hf_one,
      mul_one, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have hRf : |(⟪f b, R (f b)⟫_ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans <| by
        have hf1 : ‖f b‖ = 1 := f.orthonormal.1 b
        nlinarith [(hR_norm (f b)).trans_eq hf1])
    have hle : -(lam b * (⟪f b, R (f b)⟫_ℂ).re) ≤ |lam b| * |(⟪f b, R (f b)⟫_ℂ).re| := by
      simpa [abs_neg, abs_mul] using le_abs_self (-(lam b * (⟪f b, R (f b)⟫_ℂ).re))
    nlinarith [abs_nonneg (lam b)]
  linarith

end PowersStormerFinite
end LinearMap

namespace VonNeumannAlgebra
section VectorFunctionalBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_polarFactor_apply_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) (x : E) : ‖L.polarFactor x‖ ≤ ‖x‖ := by
  obtain ⟨u, hu, v, hv, rfl⟩ := L.ker.exists_add_mem_mem_orthogonal x
  rw [map_add, L.polarFactor_apply_of_mem_ker hu, zero_add, L.norm_polarFactor_apply hv]
  nlinarith [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v
    (L.ker.inner_right_of_mem_orthogonal hu hv), norm_nonneg u, norm_nonneg v, norm_nonneg (u + v)]

private lemma exists_proj_and_contraction_of_isMinimalProj_center {M : VonNeumannAlgebra H}
    [FiniteDimensional ℂ M] {z : H →L[ℂ] H} (hz : M.center.IsMinimalProj z) (x y : H) :
    ∃ Q ∈ M.commutant, IsStarProjection Q ∧ Q * z = Q ∧ z * Q = Q ∧
      ∃ A ∈ M, ‖A‖ ≤ 1 ∧ z * A = A ∧ A * z = A ∧
        ‖(z - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 ≤ ‖⟪y, A x⟫_ℂ‖ := by
  classical
  obtain ⟨n, hn, v, hvM, hmin_e₀, hinit, horth, hsum, hexp⟩ :=
    exists_matrixUnits_of_isMinimalProj_center hz
  let e₀ : H →L[ℂ] H := star (v ⟨0, hn⟩) * v ⟨0, hn⟩
  have he₀ : IsStarProjection e₀ := hmin_e₀.2.1
  have he₀_sv : ∀ i, e₀ * star (v i) = star (v i) := fun i ↦ by
    simpa [star_mul, he₀.isSelfAdjoint.star_eq] using
      congrArg star (mul_init_of_star_mul_self he₀ (hinit i))
  let x_vec : Fin n → H := fun i ↦ star (v i) x; let y_vec : Fin n → H := fun i ↦ star (v i) y
  let W₀ : Submodule ℂ H := Submodule.span ℂ (Set.range x_vec ∪ Set.range y_vec)
  have : FiniteDimensional ℂ W₀ :=
    FiniteDimensional.span_of_finite ℂ ((Set.finite_range x_vec).union (Set.finite_range y_vec))
  have he₀_W₀ : ∀ w ∈ W₀, e₀ w = w := fun w hw ↦ by
    refine Submodule.span_induction ?_ (map_zero e₀)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb]) (fun c a _ ha ↦ by rw [map_smul, ha]) hw
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> [exact congr($(he₀_sv i) x); exact congr($(he₀_sv i) y)]
  let xW : Fin n → W₀ := fun i ↦ ⟨x_vec i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let yW : Fin n → W₀ := fun i ↦ ⟨y_vec i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  let mkAnalysis (uW : Fin n → W₀) : W₀ →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun i ↦ ⟪uW i, w⟫_ℂ)
      map_add' := fun a b ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c a ↦ by ext i; simp [inner_smul_right] }
  let Fx := mkAnalysis xW; let Fy := mkAnalysis yW; let δ := EuclideanSpace.basisFun (Fin n) ℂ
  have hadj_mk : ∀ (uW : Fin n → W₀) (i : Fin n), (mkAnalysis uW).adjoint (δ i) = uW i :=
    fun uW i ↦ ext_inner_right ℂ fun w ↦ by
      rw [LinearMap.adjoint_inner_left]
      simp [mkAnalysis, δ, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
  have hS := LinearMap.isPositive_adjoint_comp_self Fx
  have hT := LinearMap.isPositive_adjoint_comp_self Fy
  let S : W₀ →ₗ[ℂ] W₀ := Fx.adjoint ∘ₗ Fx; let T : W₀ →ₗ[ℂ] W₀ := Fy.adjoint ∘ₗ Fy
  have hTS : (T - S).IsSymmetric := hT.isSymmetric.sub hS.isSymmetric
  let negInd : ℝ → ℝ := fun μ ↦ if μ < 0 then 1 else 0
  let p₀ : W₀ →ₗ[ℂ] W₀ := hTS.cfc negInd
  have hp₀_sym : p₀.IsSymmetric := hTS.isSymmetric_cfc negInd
  have hp₀_idem : p₀ * p₀ = p₀ := by
    rw [← hTS.cfc_mul]; exact hTS.cfc_congr fun μ _ ↦ by by_cases h : μ < 0 <;> simp [negInd, h]
  let P : H →L[ℂ] H := W₀.subtypeL ∘L p₀.toContinuousLinearMap ∘L W₀.orthogonalProjectionOnto
  have hP_W₀ : ∀ w : W₀, P (w : H) = (p₀ w : H) := fun w ↦ by
    change (p₀ (W₀.orthogonalProjectionOnto (w : H)) : H) = (p₀ w : H)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hP_proj : IsStarProjection P :=
    ⟨ContinuousLinearMap.ext fun u ↦ by
      change P (p₀ (W₀.orthogonalProjectionOnto u) : H) = (p₀ (W₀.orthogonalProjectionOnto u) : H)
      rw [hP_W₀]; exact congrArg Subtype.val (congr($hp₀_idem (W₀.orthogonalProjectionOnto u))),
     by change star P = P
        rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
        intro a b; change ⟪(p₀ (W₀.orthogonalProjectionOnto a) : H), b⟫_ℂ =
          ⟪a, (p₀ (W₀.orthogonalProjectionOnto b) : H)⟫_ℂ
        rw [← W₀.inner_orthogonalProjectionOnto_eq_of_mem_left,
          ← W₀.inner_orthogonalProjectionOnto_eq_of_mem_right, hp₀_sym]⟩
  have he₀P : e₀ * P = P := ContinuousLinearMap.ext fun u ↦
    he₀_W₀ (P u) (p₀ (W₀.orthogonalProjectionOnto u)).property
  let Q : H →L[ℂ] H := ∑ i, v i * P * star (v i)
  obtain ⟨hQ_proj, hQz, hzQ, hQcomm⟩ := lift_starProjection_mem_commutant hz.1 hinit horth hsum
    (fun U hUM ↦ ⟨(hexp U hUM).choose, (hexp U hUM).choose_spec.1⟩) hP_proj he₀P
  have hgram_rk : ∀ uW : Fin n → W₀, (mkAnalysis uW).adjoint ∘ₗ mkAnalysis uW =
      ∑ i, (InnerProductSpace.rankOne ℂ (uW i) (uW i) : W₀ →ₗ[ℂ] W₀) := fun uW ↦
    LinearMap.ext fun w ↦ by
      rw [LinearMap.comp_apply, ← δ.sum_repr' (mkAnalysis uW w), map_sum]
      simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, ← LinearMap.adjoint_inner_left, hadj_mk]
  have htr_rk : ∀ (L : W₀ →ₗ[ℂ] W₀) (uW : Fin n → W₀), (∑ i, ⟪uW i, L (uW i)⟫_ℂ) =
      (L * ((mkAnalysis uW).adjoint ∘ₗ mkAnalysis uW)).trace ℂ W₀ := fun L uW ↦ by
    rw [hgram_rk uW, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrk : L * (InnerProductSpace.rankOne ℂ (uW i) (uW i) : W₀ →ₗ[ℂ] W₀) =
        (InnerProductSpace.rankOne ℂ (L (uW i)) (uW i) : W₀ →ₗ[ℂ] W₀) := by
      ext w; simp [mul_apply_eq_comp, InnerProductSpace.rankOne_apply]
    rw [hrk, InnerProductSpace.trace_rankOne]
  have hinner_vPv : ∀ (u : H) (uW : Fin n → W₀), (∀ i, (uW i : H) = star (v i) u) →
      ∀ i, ⟪u, (v i * P * star (v i)) u⟫_ℂ = ⟪uW i, p₀ (uW i)⟫_ℂ := fun u uW huW i ↦ by
    change ⟪u, (v i) (P ((star (v i)) u))⟫_ℂ = ⟪uW i, p₀ (uW i)⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← huW i,
      hP_W₀ (uW i), W₀.coe_inner]
  have hQy_sq : ‖Q y‖ ^ 2 = ((p₀ * T).trace ℂ W₀).re := by
    have hC : ((‖Q y‖ ^ 2 : ℝ) : ℂ) = (p₀ * T).trace ℂ W₀ := by
      rw [← inner_isStarProjection_eq_norm_sq hQ_proj y]
      simp only [sum_apply, inner_sum, hinner_vPv y yW (fun _ ↦ rfl)]; exact htr_rk p₀ yW
    exact (congrArg Complex.re hC).symm ▸ Complex.ofReal_re _
  have hzQx_sq : ‖(z - Q) x‖ ^ 2 = (((1 - p₀) * S).trace ℂ W₀).re := by
    have hzQ_proj := (isStarProjection_sub_of_mul_eq hz.2.1 hQ_proj hQz).1
    have hC : ((‖(z - Q) x‖ ^ 2 : ℝ) : ℂ) = ((1 - p₀) * S).trace ℂ W₀ := by
      rw [← inner_isStarProjection_eq_norm_sq hzQ_proj x]
      have hz_sum : z - Q = ∑ i, (v i * star (v i) - v i * P * star (v i)) := by
        rw [← hsum, ← Finset.sum_sub_distrib]
      rw [hz_sum, sum_apply, inner_sum]
      have hterm : ∀ i, ⟪x, (v i * star (v i) - v i * P * star (v i)) x⟫_ℂ =
          ⟪xW i, (1 - p₀) (xW i)⟫_ℂ := fun i ↦ by
        rw [sub_apply, inner_sub_right, hinner_vPv x xW (fun _ ↦ rfl) i]
        have h1 : ⟪x, (v i * star (v i)) x⟫_ℂ = ⟪xW i, xW i⟫_ℂ := by
          change ⟪x, (v i) ((star (v i)) x)⟫_ℂ = ⟪xW i, xW i⟫_ℂ
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
          exact (W₀.coe_inner (xW i) (xW i)).symm
        rw [h1, ← inner_sub_right]; rfl
      simp_rw [hterm]; exact htr_rk (1 - p₀) xW
    exact (congrArg Complex.re hC).symm ▸ Complex.ofReal_re _
  have hsum_sq_eq : ‖(z - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 =
      ((S.trace ℂ W₀).re + (T.trace ℂ W₀).re - ((T - S).operatorAbs.trace ℂ W₀).re) / 2 := by
    rw [hzQx_sq, hQy_sq]
    have halg : (1 - p₀) * S + p₀ * T = S + p₀ * (T - S) := by rw [sub_mul, one_mul, mul_sub]; abel
    have hp₀_TS : p₀ * (T - S) = (2⁻¹ : ℂ) • ((T - S) - (T - S).operatorAbs) := by
      have h1 : p₀ * (T - S) = hTS.cfc (negInd * _root_.id) :=
        (hTS.eq_cfc_iff _).mpr fun μ w hw ↦ by
          rw [mul_apply_eq_comp, hw, map_smul, hTS.cfc_apply_of_apply_eq_smul negInd hw,
            smul_smul, Pi.mul_apply, id_eq]; congr 1; push_cast; ring
      have h2 : (2⁻¹ : ℂ) • ((T - S) - (T - S).operatorAbs) =
          hTS.cfc (fun μ ↦ (μ - |μ|) / 2) := by
        rw [hTS.operatorAbs_eq_cfc_abs]; refine (hTS.eq_cfc_iff _).mpr fun μ w hw ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.sub_apply, hw,
          hTS.cfc_apply_of_apply_eq_smul abs hw, ← sub_smul, smul_smul]; congr 1; push_cast; ring
      rw [h1, h2]; refine hTS.cfc_congr fun μ _ ↦ ?_
      by_cases h : μ < 0
      · simp [negInd, h, abs_of_neg h]
      · simp [negInd, h, abs_of_nonneg (le_of_not_gt h)]
    have htr := congrArg (fun L : W₀ →ₗ[ℂ] W₀ ↦ (L.trace ℂ W₀).re) halg
    simp only [map_add, Complex.add_re] at htr; rw [htr, hp₀_TS, map_smul, map_sub]
    simp only [Algebra.smul_def, Complex.mul_re, Complex.sub_re]; norm_num; ring
  let V₁ := Fx.polarFactor; let V₂ := Fy.polarFactor; let L_mat := V₂ ∘ₗ V₁.adjoint
  let C : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ starRingEnd ℂ ⟪δ i, L_mat (δ j)⟫_ℂ
  let A : H →L[ℂ] H := ∑ i, ∑ j, C i j • (v i * star (v j))
  have hAM : A ∈ M := sum_mem fun i _ ↦ sum_mem fun j _ ↦
    SMulMemClass.smul_mem _ (mul_mem (hvM i) (star_mem (hvM j)))
  have hzA : z * A = A := by
    rw [← hsum]; change (∑ k, v k * star (v k)) * (∑ i, ∑ j, C i j • (v i * star (v j))) = _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, Finset.sum_mul, Finset.sum_eq_single i
      (fun k _ hki ↦ by simp [matrixUnit_mul_matrixUnit he₀ hinit horth k k i j, hki])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]
    simp [matrixUnit_mul_matrixUnit he₀ hinit horth i i i j]
  have hAz : A * z = A := (mul_comm_of_mem_center hz.1 hAM).symm.trans hzA
  have hnorm_C : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    rw [one_mul]
    let ξ_conj : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (ξ.ofLp j))
    have hnorm_conj : ‖ξ_conj‖ = ‖ξ‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [ξ_conj]
    have hL_coord : ∀ i, ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C) ξ).ofLp i =
        starRingEnd ℂ ((L_mat ξ_conj).ofLp i) := fun i ↦ by
      have hrepr : ξ_conj = ∑ j, ξ_conj.ofLp j • δ j := by
        ext k; simp [δ, EuclideanSpace.basisFun_apply, Pi.single_apply]
      have hLi : (L_mat ξ_conj).ofLp i = ⟪δ i, L_mat ξ_conj⟫_ℂ := by
        simp [δ, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, hLi, hrepr, map_sum, inner_sum]
      simp only [C, map_smul, inner_smul_right, map_sum, map_mul, ξ_conj,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hnorm_eq : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C) ξ‖ = ‖L_mat ξ_conj‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hL_coord i, RCLike.norm_conj]
    rw [hnorm_eq]
    calc ‖V₂ (V₁.adjoint ξ_conj)‖ ≤ ‖V₁.adjoint ξ_conj‖ := norm_polarFactor_apply_le Fy _
      _ = ‖Fx.adjoint.polarFactor ξ_conj‖ := by rw [← Fx.polarFactor_adjoint]
      _ ≤ ‖ξ_conj‖ := norm_polarFactor_apply_le Fx.adjoint _
      _ = ‖ξ‖ := hnorm_conj
  have hnorm_A : ‖A‖ ≤ 1 := (norm_sum_matrixUnits_le he₀ hinit horth C).trans hnorm_C
  have hinner_Ax : ⟪y, A x⟫_ℂ = (hS.sqrt * hT.sqrt).trace ℂ W₀ := by
    have hA_expand : ⟪y, A x⟫_ℂ = ∑ i, ∑ j, C i j * ⟪yW i, xW j⟫_ℂ := by
      simp only [A, sum_apply, smul_apply, inner_sum, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; change ⟪y, (v i) ((star (v j)) x)⟫_ℂ = ⟪yW i, xW j⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]; rfl
    have hxW_eq : ∀ j, xW j = Fx.operatorAbs (V₁.adjoint (δ j)) := fun j ↦
      (hadj_mk xW j).symm.trans (Fx.operatorAbs_apply_adjoint_polarFactor_apply (δ j)).symm
    have hyW_eq : ∀ i, yW i = Fy.operatorAbs (V₂.adjoint (δ i)) := fun i ↦
      (hadj_mk yW i).symm.trans (Fy.operatorAbs_apply_adjoint_polarFactor_apply (δ i)).symm
    have hsum_j : ∀ j, (∑ i, C i j * ⟪yW i, xW j⟫_ℂ) =
        ⟪V₁.adjoint (δ j),
          (V₂.adjoint ∘ₗ V₂ ∘ₗ Fy.operatorAbs ∘ₗ Fx.operatorAbs) (V₁.adjoint (δ j))⟫_ℂ := fun j ↦ by
      have hterm : ∀ i, C i j * ⟪yW i, xW j⟫_ℂ = ⟪L_mat (δ j), δ i⟫_ℂ *
          ⟪δ i, V₂ (Fy.operatorAbs (Fx.operatorAbs (V₁.adjoint (δ j))))⟫_ℂ := fun i ↦ by
        simp only [C, inner_conj_symm]; congr 1
        rw [hyW_eq i, hxW_eq j, Fy.isSymmetric_operatorAbs, LinearMap.adjoint_inner_left]
      simp_rw [hterm]
      have hpars : ∑ i, ⟪L_mat (δ j), δ i⟫_ℂ *
          ⟪δ i, V₂ (Fy.operatorAbs (Fx.operatorAbs (V₁.adjoint (δ j))))⟫_ℂ =
          ⟪L_mat (δ j), V₂ (Fy.operatorAbs (Fx.operatorAbs (V₁.adjoint (δ j))))⟫_ℂ := by
        conv_rhs => rw [← δ.sum_repr' (V₂ (Fy.operatorAbs (Fx.operatorAbs (V₁.adjoint (δ j)))))]
        rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
      rw [hpars]
      change ⟪V₂ (V₁.adjoint (δ j)), V₂ (Fy.operatorAbs (Fx.operatorAbs (V₁.adjoint (δ j))))⟫_ℂ = _
      rw [← LinearMap.adjoint_inner_right]; rfl
    rw [hA_expand, Finset.sum_comm]; simp_rw [hsum_j]
    have hV₂_abs : V₂.adjoint ∘ₗ (V₂ ∘ₗ Fy.operatorAbs) = Fy.operatorAbs := by
      rw [Fy.polarFactor_comp_operatorAbs, Fy.adjoint_polarFactor_comp]
    have hV₁_abs : Fx.operatorAbs ∘ₗ V₁.adjoint ∘ₗ V₁ = Fx.operatorAbs := by
      have h : V₁.adjoint ∘ₗ (V₁ ∘ₗ Fx.operatorAbs) = Fx.operatorAbs := by
        rw [Fx.polarFactor_comp_operatorAbs, Fx.adjoint_polarFactor_comp]
      simpa [LinearMap.adjoint_comp, Fx.isPositive_operatorAbs.adjoint_eq, LinearMap.comp_assoc]
        using congrArg LinearMap.adjoint h
    have hsimp : V₂.adjoint ∘ₗ V₂ ∘ₗ Fy.operatorAbs ∘ₗ Fx.operatorAbs =
        Fy.operatorAbs ∘ₗ Fx.operatorAbs := LinearMap.ext fun w ↦ congr($hV₂_abs (Fx.operatorAbs w))
    rw [hsimp]
    let K : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] W₀ := Fy.operatorAbs ∘ₗ Fx.operatorAbs ∘ₗ V₁.adjoint
    have htr1 : (∑ j, ⟪V₁.adjoint (δ j), (Fy.operatorAbs ∘ₗ Fx.operatorAbs) (V₁.adjoint (δ j))⟫_ℂ) =
        (V₁ ∘ₗ K).trace ℂ (EuclideanSpace ℂ (Fin n)) := by
      rw [LinearMap.trace_eq_sum_inner _ δ]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]; rfl
    have hKV₁ : K ∘ₗ V₁ = Fy.operatorAbs ∘ₗ Fx.operatorAbs :=
      LinearMap.ext fun w ↦ congrArg Fy.operatorAbs (congr($hV₁_abs w))
    calc (∑ j, ⟪V₁.adjoint (δ j), (Fy.operatorAbs ∘ₗ Fx.operatorAbs) (V₁.adjoint (δ j))⟫_ℂ)
        = (K ∘ₗ V₁).trace ℂ W₀ := htr1.trans (LinearMap.trace_comp_comm' K V₁)
      _ = (Fx.operatorAbs ∘ₗ Fy.operatorAbs).trace ℂ W₀ := by
            rw [hKV₁]; exact LinearMap.trace_comp_comm' Fx.operatorAbs Fy.operatorAbs
      _ = (hS.sqrt * hT.sqrt).trace ℂ W₀ := by
            rw [LinearMap.IsPositive.eq_operatorAbs hS.sqrt_isPositive hS.sqrt_sq,
              LinearMap.IsPositive.eq_operatorAbs hT.sqrt_isPositive hT.sqrt_sq]; rfl
  refine ⟨Q, hQcomm, hQ_proj, hQz, hzQ, A, hAM, hnorm_A, hzA, hAz, ?_⟩
  have hle_re : ‖(z - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 ≤ ((hS.sqrt * hT.sqrt).trace ℂ W₀).re := by
    rw [hsum_sq_eq]; linarith [LinearMap.powersStormer_trace_ineq hS hT]
  exact hle_re.trans (by rw [← hinner_Ax]; exact Complex.re_le_norm _)

/-- **Finite-dimensional Powers–Størmer vector-functional bound.** For every finite-dimensional
concrete von Neumann algebra `M : VonNeumannAlgebra H` on any complex Hilbert space `H` and every
pair of vectors `x, y : H`, there exist a `*`-projection `Q ∈ M.commutant` and a contraction `A ∈ M`
(`‖A‖ ≤ 1`) such that
$$\|(1 - Q) x\|^2 + \|Q y\|^2 \le \|\langle y, A x \rangle_{\mathbb{C}}\|.$$ -/
theorem exists_proj_and_contraction_vectorFunctional_bound_of_finiteDimensional
    (M : VonNeumannAlgebra H) [FiniteDimensional ℂ M] (x y : H) :
    ∃ Q ∈ M.commutant, IsStarProjection Q ∧
      ∃ A ∈ M, ‖A‖ ≤ 1 ∧ ‖(1 - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 ≤ ‖⟪y, A x⟫_ℂ‖ := by
  classical
  obtain ⟨r, z, hz_min, hz_orth, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  choose Q hQcomm hQ_proj hQz hzQ A hAM hAnorm hzA hAz hbound using
    fun k ↦ exists_proj_and_contraction_of_isMinimalProj_center (hz_min k) x y
  let θ : Fin r → ℂ := fun k ↦
    if ⟪y, A k x⟫_ℂ = 0 then 1 else ((‖⟪y, A k x⟫_ℂ‖ : ℝ) : ℂ) / ⟪y, A k x⟫_ℂ
  have hθ_norm : ∀ k, ‖θ k‖ = 1 := fun k ↦ by
    by_cases h0 : ⟪y, A k x⟫_ℂ = 0
    · simp [θ, h0]
    · simp only [θ, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hθ_mul : ∀ k, θ k * ⟪y, A k x⟫_ℂ = ((‖⟪y, A k x⟫_ℂ‖ : ℝ) : ℂ) := fun k ↦ by
    by_cases h0 : ⟪y, A k x⟫_ℂ = 0 <;> [simp [θ, h0]; simp [θ, h0, div_mul_cancel₀ _ h0]]
  let Q_tot : H →L[ℂ] H := ∑ k, Q k; let A_tot : H →L[ℂ] H := ∑ k, θ k • A k
  have hQ_orth : ∀ k l, k ≠ l → Q k * Q l = 0 := fun k l hkl ↦ by
    rw [← hQz k, ← hzQ l, mul_assoc (Q k), ← mul_assoc (z k), hz_orth k l hkl, zero_mul, mul_zero]
  have hQ_tot_proj : IsStarProjection Q_tot :=
    isStarProjection_sum_of_pairwise_orth Finset.univ Q (fun k _ ↦ hQ_proj k)
      (fun k _ l _ ↦ hQ_orth k l)
  have hA_tot_norm : ‖A_tot‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    rw [one_mul]
    have hu_sum : ∑ k, ‖z k u‖ ^ 2 = ‖u‖ ^ 2 := by
      have h := norm_sum_orthogonal_isStarProjection_sq Finset.univ z
        (fun k _ ↦ (hz_min k).2.1) (fun k _ l _ ↦ hz_orth k l) u
      rw [hz_sum, one_apply_eq_self] at h; exact h.symm
    have hAu_sq : ‖A_tot u‖ ^ 2 = ∑ k, ‖(θ k • A k) u‖ ^ 2 := by
      rw [sum_apply _ _ u]
      refine norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ _ fun k _ l _ hkl ↦ ?_
      change ⟪θ k • A k u, θ l • A l u⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, ← hzA k, ← hzA l, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change _ * (_ * ⟪A k u, (star (z k) * z l) (A l u)⟫_ℂ) = 0
      rw [(hz_min k).2.1.isSelfAdjoint.star_eq, hz_orth k l hkl, zero_apply, inner_zero_right,
        mul_zero, mul_zero]
    have hterm_le : ∀ k, ‖(θ k • A k) u‖ ^ 2 ≤ ‖z k u‖ ^ 2 := fun k ↦ by
      have heq : (θ k • A k) u = θ k • A k (z k u) := by
        rw [smul_apply]; exact congrArg (θ k • ·) (congr($(hAz k) u)).symm
      rw [heq, norm_smul, hθ_norm k, one_mul]
      have hle : ‖A k (z k u)‖ ≤ ‖z k u‖ := (A k |>.le_opNorm (z k u)).trans
        ((mul_le_mul_of_nonneg_right (hAnorm k) (norm_nonneg _)).trans_eq (one_mul _))
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq : ‖A_tot u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hAu_sq, ← hu_sum]; exact Finset.sum_le_sum fun k _ ↦ hterm_le k
    nlinarith [norm_nonneg (A_tot u), norm_nonneg u]
  have hzQ_orth : ∀ k l, k ≠ l → (z k - Q k) * (z l - Q l) = 0 := fun k l hkl ↦ by
    have h1 := isStarProjection_sub_of_mul_eq (hz_min k).2.1 (hQ_proj k) (hQz k)
    have h2 := isStarProjection_sub_of_mul_eq (hz_min l).2.1 (hQ_proj l) (hQz l)
    rw [← h1.2.2.1, ← h2.2.2.2.1, mul_assoc (z k - Q k), ← mul_assoc (z k),
      hz_orth k l hkl, zero_mul, mul_zero]
  have hx_sq : ‖(1 - Q_tot) x‖ ^ 2 = ∑ k, ‖(z k - Q k) x‖ ^ 2 := by
    have h1_sub_Q : 1 - Q_tot = ∑ k, (z k - Q k) := by rw [← hz_sum, ← Finset.sum_sub_distrib]
    rw [h1_sub_Q]
    exact norm_sum_orthogonal_isStarProjection_sq Finset.univ (fun k ↦ z k - Q k)
      (fun k _ ↦ (isStarProjection_sub_of_mul_eq (hz_min k).2.1 (hQ_proj k) (hQz k)).1)
      (fun k _ l _ ↦ hzQ_orth k l) x
  have hy_sq : ‖Q_tot y‖ ^ 2 = ∑ k, ‖Q k y‖ ^ 2 :=
    norm_sum_orthogonal_isStarProjection_sq Finset.univ Q (fun k _ ↦ hQ_proj k)
      (fun k _ l _ ↦ hQ_orth k l) y
  have hinner_tot : ‖⟪y, A_tot x⟫_ℂ‖ = ∑ k, ‖⟪y, A k x⟫_ℂ‖ := by
    have hval : ⟪y, A_tot x⟫_ℂ = ((∑ k, ‖⟪y, A k x⟫_ℂ‖ : ℝ) : ℂ) := by
      simp [A_tot, sum_apply, smul_apply, inner_sum, inner_smul_right, hθ_mul]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)]
  refine ⟨Q_tot, sum_mem fun k _ ↦ hQcomm k, hQ_tot_proj,
    A_tot, sum_mem fun k _ ↦ SMulMemClass.smul_mem _ (hAM k), hA_tot_norm, ?_⟩
  rw [hx_sq, hy_sq, ← Finset.sum_add_distrib, hinner_tot]
  exact Finset.sum_le_sum fun k _ ↦ hbound k

end VectorFunctionalBound

/-! ### Section 6: Concrete `[Nontrivial]` Two-Dimensional Witnesses -/

section ConcreteWitnesses

/-- The diagonal von Neumann algebra on `EuclideanSpace ℂ (Fin 2)` is finite-dimensional. -/
instance instFiniteDimensionalDiagVonNeumannAlgebra :
    FiniteDimensional ℂ diagVonNeumannAlgebra :=
  FiniteDimensional.of_injective
    diagVonNeumannAlgebra.toStarSubalgebra.toSubalgebra.toSubmodule.subtype Subtype.val_injective

/-- Positive `[Nontrivial]` witness: `diagTwoStarAlgHom ![1, 0]` is a minimal projection in
`diagVonNeumannAlgebra` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isMinimalProj_diagVonNeumannAlgebra_proj₀ :
    diagVonNeumannAlgebra.IsMinimalProj (diagTwoStarAlgHom ![1, 0]) := by
  rw [isMinimalProj_iff_corner_eq_scalars]
  have hp_proj : IsStarProjection (diagTwoStarAlgHom ![1, 0]) :=
    ⟨by change diagTwoStarAlgHom ![1, 0] * diagTwoStarAlgHom ![1, 0] = diagTwoStarAlgHom ![1, 0]
        rw [← map_mul]; congr 1; ext i; fin_cases i <;> simp,
     by change star (diagTwoStarAlgHom ![1, 0]) = diagTwoStarAlgHom ![1, 0]
        rw [← map_star]; congr 1; ext i; fin_cases i <;> simp⟩
  have hp_ne : diagTwoStarAlgHom ![1, 0] ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun h (PiLp.single 2 (0 : Fin 2) (1 : ℂ)))
    simp at h0
  refine ⟨⟨![1, 0], rfl⟩, hp_proj, hp_ne, fun a ha ↦ ?_⟩
  obtain ⟨d, hd⟩ := mem_diagVonNeumannAlgebra_iff.mp ha
  have ha_eq : a = diagTwoStarAlgHom d := by
    ext v i; exact (hd v i).trans (diagTwoStarAlgHom_apply d v i).symm
  exact ⟨d 0, by rw [ha_eq, ← map_mul, ← map_mul]; ext v i; fin_cases i <;> simp⟩

/-- Negative `[Nontrivial]` witness: the identity operator `1` is a `*`-projection in
`diagVonNeumannAlgebra` on `EuclideanSpace ℂ (Fin 2)` that is **not** minimal. -/
theorem not_isMinimalProj_diagVonNeumannAlgebra_one :
    ¬ diagVonNeumannAlgebra.IsMinimalProj 1 := by
  rw [isMinimalProj_iff]; rintro ⟨_, _, _, hmin⟩
  have hmin_q := isMinimalProj_diagVonNeumannAlgebra_proj₀
  rcases hmin _ hmin_q.1 hmin_q.2.1 (mul_one _) with hq0 | hq1
  · exact hmin_q.2.2.1 hq0
  · have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
      (DFunLike.congr_fun hq1 (PiLp.single 2 (1 : Fin 2) (1 : ℂ)))
    simp at h1

/-- Concrete non-vacuity witness for the Powers–Størmer vector-functional bound on the non-factor
algebra `diagVonNeumannAlgebra` and on the Type $\mathrm{I}_2$ factor `⊤` over
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_proj_and_contraction_diagVonNeumannAlgebra_and_top
    (x y : EuclideanSpace ℂ (Fin 2)) :
    (∃ Q ∈ diagVonNeumannAlgebra.commutant, IsStarProjection Q ∧
      ∃ A ∈ diagVonNeumannAlgebra, ‖A‖ ≤ 1 ∧ ‖(1 - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 ≤ ‖⟪y, A x⟫_ℂ‖) ∧
    (∃ Q ∈ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).commutant, IsStarProjection Q ∧
      ∃ A ∈ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
        ‖A‖ ≤ 1 ∧ ‖(1 - Q) x‖ ^ 2 + ‖Q y‖ ^ 2 ≤ ‖⟪y, A x⟫_ℂ‖) := by
  let topAlg : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)) := ⊤
  have : FiniteDimensional ℂ topAlg :=
    FiniteDimensional.of_injective topAlg.toStarSubalgebra.toSubalgebra.toSubmodule.subtype
      Subtype.val_injective
  exact ⟨exists_proj_and_contraction_vectorFunctional_bound_of_finiteDimensional
      diagVonNeumannAlgebra x y,
    exists_proj_and_contraction_vectorFunctional_bound_of_finiteDimensional topAlg x y⟩

end ConcreteWitnesses
end VonNeumannAlgebra
