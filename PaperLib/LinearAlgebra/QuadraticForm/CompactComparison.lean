module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Compact Comparison of Positive-Definite Forms and Hermitian Congruence Orbits

This module develops two reusable (under standard Lean axioms) analytical and linear-algebraic
toolkits for real quadratic forms and Hermitian positive-semidefinite matrices:

1. **Continuity, Cauchy–Schwarz, and uniform comparison of quadratic forms**: every real quadratic
   form on a finite-dimensional real normed space is continuous (`QuadraticForm.continuous`), any
   positive-definite form dominates every other form (`QuadraticForm.exists_abs_le_mul_of_posDef`)
   and is uniformly comparable to any other positive-definite form
   (`QuadraticForm.exists_pos_mul_le_of_posDef`). Over arbitrary real vector spaces (without
   finite-dimensionality), nonnegative quadratic forms satisfy Cauchy–Schwarz for their polar map
   (`QuadraticForm.abs_polar_le_two_mul_sqrt_mul_sqrt`) and a translation perturbation bound
   (`QuadraticForm.abs_add_sub_le`); on finite-dimensional real normed spaces, linear functionals
   and compact continuous families of linear functionals are uniformly dominated by the square root
   of a positive-definite quadratic form
   (`QuadraticForm.exists_abs_linear_le_mul_sqrt_of_posDef`,
   `QuadraticForm.exists_uniform_linear_bound_of_compact`).
2. **Hermitian positive-semidefinite cone self-duality and finite congruence orbits**: over any
   `RCLike` scalar field `𝕜` (covering both `ℝ` and `ℂ`), the real trace inner product
   `Matrix.hermitianTraceInner` is self-adjoint under Hermitian congruence
   (`Matrix.hermitianTraceInner_conjTranspose_mul_mul`), makes the Hermitian positive-semidefinite
   cone self-dual (`Matrix.posSemidef_iff_forall_hermitianTraceInner_nonneg`), and congruence by
   `GL_n(𝕜)` puts every positive-semidefinite matrix into canonical rank-diagonal form
   (`Matrix.posSemidef_exists_unit_congr_diagonal_rank`). Consequently, two positive-semidefinite
   matrices lie in the same congruence orbit if and only if they have the same rank
   (`Matrix.posSemidef_exists_unit_congr_iff_rank_eq`), and finite products of positive-semidefinite
   matrix cones remain self-dual (`Matrix.piPosSemidef_iff_forall_sum_hermitianTraceInner_nonneg`)
   with finitely many congruence orbits (`Matrix.finite_congrOrbits_posSemidef`,
   `Matrix.finite_congrOrbits_piPosSemidef`).

## Main declarations

- `QuadraticForm.continuous`: continuity of a real quadratic form on a finite-dimensional real
  normed space.
- `QuadraticForm.exists_abs_le_mul_of_posDef`: domination of an arbitrary quadratic form by a
  positive-definite quadratic form.
- `QuadraticForm.exists_pos_mul_le_of_posDef`: two-sided uniform equivalence of two
  positive-definite quadratic forms.
- `QuadraticForm.abs_polar_le_two_mul_sqrt_mul_sqrt`: Cauchy–Schwarz inequality for the polar
  pairing of a nonnegative real quadratic form.
- `QuadraticForm.abs_add_sub_le`: translation increment bound for a nonnegative real quadratic form.
- `QuadraticForm.exists_abs_linear_le_mul_sqrt_of_posDef`: domination of a real linear functional
  by the square root of a positive-definite quadratic form.
- `QuadraticForm.exists_uniform_linear_bound_of_compact`: uniform square-root domination for a
  compact continuous family of real linear functionals.
- `Matrix.hermitianTraceInner`: real part of the Frobenius trace product `Re Tr(X Y)`.
- `Matrix.hermitianTraceInner_conjTranspose_mul_mul`: congruence adjointness of
  `Matrix.hermitianTraceInner`.
- `Matrix.posSemidef_iff_forall_hermitianTraceInner_nonneg`: self-duality of the Hermitian
  positive-semidefinite matrix cone.
- `Matrix.posSemidef_exists_unit_congr_diagonal_rank`: `GL_n(𝕜)` congruence normal form of a
  positive-semidefinite matrix.
- `Matrix.posSemidef_exists_unit_congr_iff_rank_eq`: rank classification of `GL_n(𝕜)` congruence
  orbits on the positive-semidefinite cone.
- `Matrix.posSemidefCongrSetoid` / `Matrix.finite_congrOrbits_posSemidef`: finiteness of
  `GL_n(𝕜)` congruence orbits on the positive-semidefinite cone.
- `Matrix.piPosSemidef_iff_forall_sum_hermitianTraceInner_nonneg` /
  `Matrix.piPosSemidefCongrSetoid` / `Matrix.finite_congrOrbits_piPosSemidef`: self-duality and
  finiteness of congruence orbits for finite products of Hermitian positive-semidefinite cones.

## References

- N. Bourbaki, *Algèbre. Chapitre IX*, Springer, 2007 (ISBN: 978-3-540-35338-6).
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004
  (DOI: 10.1017/cbo9780511804441).
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012
  (DOI: 10.1017/cbo9781139020411).
-/

public section

open scoped Matrix ComplexOrder

namespace QuadraticForm

/-! ### Cauchy–Schwarz and translation bounds on arbitrary real vector spaces -/

section GeneralReal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Cauchy–Schwarz inequality for a nonnegative real quadratic form.**
If `Q : QuadraticForm ℝ V` is nonnegative everywhere, then its polar bilinear pairing satisfies
`|polar Q u v| ≤ 2 * √(Q u) * √(Q v)` for all `u, v : V`. -/
theorem abs_polar_le_two_mul_sqrt_mul_sqrt {Q : QuadraticForm ℝ V} (hQ : ∀ v : V, 0 ≤ Q v)
    (u v : V) :
    |QuadraticMap.polar Q u v| ≤ 2 * Real.sqrt (Q u) * Real.sqrt (Q v) := by
  have hdisc : (QuadraticMap.polar Q u v) ^ 2 ≤ 4 * Q u * Q v := by
    have hpoly : ∀ t : ℝ, 0 ≤ Q u * t ^ 2 + QuadraticMap.polar Q u v * t + Q v := by
      intro t
      have h := hQ (t • u + v)
      have hexp : Q (t • u + v) = Q u * t ^ 2 + QuadraticMap.polar Q u v * t + Q v := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.polar_smul_left,
          smul_eq_mul, smul_eq_mul]
        ring
      linarith
    by_cases hu : Q u = 0
    · have hlin : ∀ t : ℝ, 0 ≤ QuadraticMap.polar Q u v * t + Q v := fun t ↦ by
        simpa [hu] using hpoly t
      have hp0 : QuadraticMap.polar Q u v = 0 := by
        by_contra hne
        have h := hlin (-(Q v + 1) / QuadraticMap.polar Q u v)
        have hmul : QuadraticMap.polar Q u v * (-(Q v + 1) / QuadraticMap.polar Q u v) =
            -(Q v + 1) := mul_div_cancel₀ _ hne
        linarith
      simp [hu, hp0]
    · have hupos : 0 < Q u := lt_of_le_of_ne (hQ u) (Ne.symm hu)
      have h := hpoly (-(QuadraticMap.polar Q u v) / (2 * Q u))
      have hmul : 4 * Q u * (Q u * (-(QuadraticMap.polar Q u v) / (2 * Q u)) ^ 2 +
          QuadraticMap.polar Q u v * (-(QuadraticMap.polar Q u v) / (2 * Q u)) + Q v) =
          4 * Q u * Q v - (QuadraticMap.polar Q u v) ^ 2 := by
        field_simp [hu]
        ring
      have hnonneg : 0 ≤ 4 * Q u * Q v - (QuadraticMap.polar Q u v) ^ 2 := by
        rw [← hmul]
        exact mul_nonneg (by positivity) h
      linarith
  have hrhs_nonneg : 0 ≤ 2 * Real.sqrt (Q u) * Real.sqrt (Q v) := by positivity
  have hsq : |QuadraticMap.polar Q u v| ^ 2 ≤ (2 * Real.sqrt (Q u) * Real.sqrt (Q v)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hQ u), Real.sq_sqrt (hQ v)]
    linarith
  exact le_of_sq_le_sq hsq hrhs_nonneg

/-- **Translation increment bound for a nonnegative real quadratic form.**
If `Q : QuadraticForm ℝ V` is nonnegative everywhere, then
`|Q (v + a) - Q v| ≤ Q a + 2 * √(Q a) * √(Q v)` for all `v, a : V`. -/
theorem abs_add_sub_le {Q : QuadraticForm ℝ V} (hQ : ∀ v : V, 0 ≤ Q v) (v a : V) :
    |Q (v + a) - Q v| ≤ Q a + 2 * Real.sqrt (Q a) * Real.sqrt (Q v) := by
  have hsub : Q (v + a) - Q v = Q a + QuadraticMap.polar Q a v := by
    rw [QuadraticMap.map_add Q, QuadraticMap.polar_comm]
    ring
  rw [hsub]
  calc
    |Q a + QuadraticMap.polar Q a v|
      ≤ |Q a| + |QuadraticMap.polar Q a v| := abs_add_le _ _
    _ = Q a + |QuadraticMap.polar Q a v| := by rw [abs_of_nonneg (hQ a)]
    _ ≤ Q a + 2 * Real.sqrt (Q a) * Real.sqrt (Q v) :=
        add_le_add_right (abs_polar_le_two_mul_sqrt_mul_sqrt hQ a v) (Q a)

end GeneralReal

/-! ### Continuity and compact comparison on finite-dimensional real normed spaces -/

section FiniteDimReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every quadratic form on a finite-dimensional real normed vector space is continuous. -/
theorem continuous (Q : QuadraticForm ℝ V) : Continuous Q := by
  classical
  let b := Module.finBasis ℝ V
  let n := Module.finrank ℝ V
  let B : LinearMap.BilinForm ℝ V := QuadraticMap.associated (R := ℝ) Q
  have hformula : ∀ v : V,
      Q v = ∑ j : Fin n, ∑ i : Fin n,
        ((b.repr v i : ℝ) * (b.repr v j : ℝ)) * B (b i) (b j) := by
    intro v
    have hassoc : Q v = B v v := by
      exact (QuadraticMap.associated_eq_self_apply ℝ Q v).symm
    rw [hassoc]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  have hcont_repr : Continuous fun v : V ↦ ⇑(b.repr v) := b.continuous_coe_repr
  have hcont_coord : ∀ i : Fin n, Continuous fun v : V ↦ b.repr v i := fun i ↦
    (continuous_apply i).comp hcont_repr
  have hcont_sum : Continuous fun v : V ↦
      ∑ j : Fin n, ∑ i : Fin n,
        (b.repr v i * b.repr v j) * B (b i) (b j) := by
    fun_prop
  exact hcont_sum.congr fun v ↦ (hformula v).symm

omit [FiniteDimensional ℝ V] in
/-- On any nontrivial real normed space, the unit sphere is nonempty. -/
private theorem sphere_one_nonempty [Nontrivial V] : (Metric.sphere (0 : V) 1).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  exact ⟨‖v₀‖⁻¹ • v₀, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Any element of the unit sphere is nonzero. -/
private theorem ne_zero_of_mem_sphere_one {u : V} (hu : u ∈ Metric.sphere (0 : V) 1) : u ≠ 0 := by
  intro h
  have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  simp [h] at hnorm

/-- **Uniform domination by a positive-definite quadratic form.**
On a finite-dimensional real normed space, if `Q₁` is positive definite and `Q₂` is any quadratic
form, then there exists `C > 0` such that `|Q₂ v| ≤ C * Q₁ v` for all `v : V`. -/
theorem exists_abs_le_mul_of_posDef {Q₁ Q₂ : QuadraticForm ℝ V} (hQ₁ : Q₁.PosDef) :
    ∃ C > 0, ∀ v : V, |Q₂ v| ≤ C * Q₁ v := by
  by_cases hsub : Subsingleton V
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := sphere_one_nonempty
    have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
    obtain ⟨u₁, hu₁, hmin⟩ := hS_comp.exists_isMinOn hS_ne Q₁.continuous.continuousOn
    obtain ⟨u₂, _, hmax⟩ := hS_comp.exists_isMaxOn hS_ne Q₂.continuous.abs.continuousOn
    have hm_pos : 0 < Q₁ u₁ := hQ₁ u₁ (ne_zero_of_mem_sphere_one hu₁)
    let M : ℝ := |Q₂ u₂| + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨M / Q₁ u₁, div_pos hM_pos hm_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : V := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
      have hQ₁u : Q₁ u₁ ≤ Q₁ u := hmin hu_mem
      have hQ₂u : |Q₂ u| ≤ M := by
        have hle : |Q₂ u| ≤ |Q₂ u₂| := hmax hu_mem
        linarith
      have hratio : |Q₂ u| ≤ (M / Q₁ u₁) * Q₁ u := by
        have h1 : M ≤ (M / Q₁ u₁) * Q₁ u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; nlinarith
        exact hQ₂u.trans h1
      have hQ₂v : |Q₂ v| = ‖v‖ * ‖v‖ * |Q₂ u| := by
        conv_lhs => rw [hv_eq]
        rw [QuadraticMap.map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (mul_self_nonneg ‖v‖)]
      have hQ₁v : Q₁ v = ‖v‖ * ‖v‖ * Q₁ u := by
        conv_lhs => rw [hv_eq]
        rw [QuadraticMap.map_smul, smul_eq_mul]
      rw [hQ₂v, hQ₁v]
      calc
        ‖v‖ * ‖v‖ * |Q₂ u| ≤ ‖v‖ * ‖v‖ * ((M / Q₁ u₁) * Q₁ u) :=
          mul_le_mul_of_nonneg_left hratio (mul_self_nonneg ‖v‖)
        _ = M / Q₁ u₁ * (‖v‖ * ‖v‖ * Q₁ u) := by ring

/-- **Two-sided uniform comparison of positive-definite quadratic forms.**
Any two positive-definite quadratic forms on a finite-dimensional real normed space are uniformly
equivalent up to positive scalar factors. -/
theorem exists_pos_mul_le_of_posDef {Q₁ Q₂ : QuadraticForm ℝ V}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) :
    ∃ c > 0, ∃ C > 0, ∀ v : V, c * Q₁ v ≤ Q₂ v ∧ Q₂ v ≤ C * Q₁ v := by
  obtain ⟨C, hC, hupper⟩ := exists_abs_le_mul_of_posDef (Q₂ := Q₂) hQ₁
  obtain ⟨C', hC', hlower⟩ := exists_abs_le_mul_of_posDef (Q₂ := Q₁) hQ₂
  refine ⟨C'⁻¹, inv_pos.mpr hC', C, hC, fun v ↦ ⟨?_, (le_abs_self (Q₂ v)).trans (hupper v)⟩⟩
  rw [inv_mul_le_iff₀ hC']
  exact (le_abs_self (Q₁ v)).trans (hlower v)

/-- **Square-root domination of a linear functional by a positive-definite quadratic form.**
For any positive-definite quadratic form `Q` and linear functional `ℓ` on a finite-dimensional real
normed space, there exists `C ≥ 0` such that `|ℓ v| ≤ C * √(Q v)` for all `v : V`. -/
theorem exists_abs_linear_le_mul_sqrt_of_posDef {Q : QuadraticForm ℝ V} (hQ : Q.PosDef)
    (ℓ : V →ₗ[ℝ] ℝ) :
    ∃ C ≥ 0, ∀ v : V, |ℓ v| ≤ C * Real.sqrt (Q v) := by
  let Qℓ : QuadraticForm ℝ V := QuadraticMap.sq.comp ℓ
  obtain ⟨M, hM, hdom⟩ := exists_abs_le_mul_of_posDef (Q₂ := Qℓ) hQ
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun v ↦ ?_⟩
  have hsq_le : |ℓ v| ^ 2 ≤ (Real.sqrt M * Real.sqrt (Q v)) ^ 2 := by
    have h1 : (ℓ v) ^ 2 ≤ M * Q v := by
      have h := hdom v
      have hQℓv : Qℓ v = (ℓ v) ^ 2 := by simp [Qℓ, sq]
      rwa [hQℓv, abs_of_nonneg (sq_nonneg (ℓ v))] at h
    rw [sq_abs, mul_pow, Real.sq_sqrt hM.le, Real.sq_sqrt (hQ.nonneg v)]
    exact h1
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- **Uniform square-root domination for a compact continuous family of linear functionals.**
If `T` is a compact topological space, `ℓ : T → V →ₗ[ℝ] ℝ` is jointly continuous in `(t, v)`, and
`Q : QuadraticForm ℝ V` is positive definite, then there exists `C ≥ 0` such that
`|ℓ t v| ≤ C * √(Q v)` for all `t : T` and `v : V`. -/
theorem exists_uniform_linear_bound_of_compact {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) (ℓ : T → V →ₗ[ℝ] ℝ)
    (hℓ : Continuous fun p : T × V ↦ ℓ p.1 p.2) :
    ∃ C ≥ 0, ∀ t : T, ∀ v : V, |ℓ t v| ≤ C * Real.sqrt (Q v) := by
  by_cases hsub : Subsingleton V
  · refine ⟨0, le_rfl, fun _ v ↦ ?_⟩
    simp [Subsingleton.elim v 0]
  · by_cases hT : IsEmpty T
    · exact ⟨0, le_rfl, fun t ↦ (hT.false t).elim⟩
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      have : Nonempty T := not_isEmpty_iff.mp hT
      have hS_ne : (Metric.sphere (0 : V) 1).Nonempty := sphere_one_nonempty
      have hS_comp : IsCompact (Metric.sphere (0 : V) 1) := isCompact_sphere 0 1
      obtain ⟨u₁, hu₁, hmin⟩ := hS_comp.exists_isMinOn hS_ne Q.continuous.continuousOn
      have hm_pos : 0 < Q u₁ := hQ u₁ (ne_zero_of_mem_sphere_one hu₁)
      have hTS_comp : IsCompact (Set.univ ×ˢ Metric.sphere (0 : V) 1 : Set (T × V)) :=
        isCompact_univ.prod hS_comp
      have hTS_ne : (Set.univ ×ˢ Metric.sphere (0 : V) 1 : Set (T × V)).Nonempty :=
        Set.univ_nonempty.prod hS_ne
      obtain ⟨p₀, _, hmax⟩ := hTS_comp.exists_isMaxOn hTS_ne hℓ.abs.continuousOn
      let M : ℝ := |ℓ p₀.1 p₀.2|
      have hsqrt_pos : 0 < Real.sqrt (Q u₁) := Real.sqrt_pos.mpr hm_pos
      refine ⟨M / Real.sqrt (Q u₁), div_nonneg (abs_nonneg _) hsqrt_pos.le, fun t v ↦ ?_⟩
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : V := ‖v‖⁻¹ • v
        have hu_mem : u ∈ Metric.sphere (0 : V) 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
        have hQu : Real.sqrt (Q u₁) ≤ Real.sqrt (Q u) := Real.sqrt_le_sqrt (hmin hu_mem)
        have hℓu : |ℓ t u| ≤ M := hmax (Set.mk_mem_prod (Set.mem_univ t) hu_mem)
        have hbound_u : |ℓ t u| ≤ (M / Real.sqrt (Q u₁)) * Real.sqrt (Q u) := by
          have h1 : M ≤ (M / Real.sqrt (Q u₁)) * Real.sqrt (Q u) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
            exact mul_le_mul_of_nonneg_left hQu (abs_nonneg _)
          exact hℓu.trans h1
        have hℓv : |ℓ t v| = ‖v‖ * |ℓ t u| := by
          conv_lhs => rw [hv_eq]
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hnv]
        have hQv : Real.sqrt (Q v) = ‖v‖ * Real.sqrt (Q u) := by
          conv_lhs => rw [hv_eq]
          rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, Real.sqrt_mul (sq_nonneg ‖v‖),
            Real.sqrt_sq hnv.le]
        rw [hℓv, hQv]
        calc
          ‖v‖ * |ℓ t u| ≤ ‖v‖ * ((M / Real.sqrt (Q u₁)) * Real.sqrt (Q u)) :=
            mul_le_mul_of_nonneg_left hbound_u hnv.le
          _ = M / Real.sqrt (Q u₁) * (‖v‖ * Real.sqrt (Q u)) := by ring

end FiniteDimReal

end QuadraticForm

/-! ### Hermitian PSD cone self-duality and finite `GL` congruence orbits -/

namespace Matrix

section HermitianTrace

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- Real trace inner product `Re Tr(X Y)` on `n × n` matrices over an `RCLike` field `𝕜`. -/
@[expose] def hermitianTraceInner (X Y : Matrix (Fin n) (Fin n) 𝕜) : ℝ :=
  RCLike.re (X * Y).trace

/-- Definitional unfolding lemma for `Matrix.hermitianTraceInner`. -/
theorem hermitianTraceInner_def (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner X Y = RCLike.re (X * Y).trace :=
  rfl

@[simp, grind =]
theorem hermitianTraceInner_zero_left (Y : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner (0 : Matrix (Fin n) (Fin n) 𝕜) Y = 0 := by
  simp [hermitianTraceInner_def]

@[simp, grind =]
theorem hermitianTraceInner_zero_right (X : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner X (0 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
  simp [hermitianTraceInner_def]

@[simp, grind =]
theorem hermitianTraceInner_add_left (X₁ X₂ Y : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner (X₁ + X₂) Y = hermitianTraceInner X₁ Y + hermitianTraceInner X₂ Y := by
  simp [hermitianTraceInner_def, add_mul]

@[simp, grind =]
theorem hermitianTraceInner_add_right (X Y₁ Y₂ : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner X (Y₁ + Y₂) = hermitianTraceInner X Y₁ + hermitianTraceInner X Y₂ := by
  simp [hermitianTraceInner_def, mul_add]

theorem hermitianTraceInner_comm (X Y : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner X Y = hermitianTraceInner Y X := by
  rw [hermitianTraceInner_def, hermitianTraceInner_def, Matrix.trace_mul_comm]

/-- Adjointness of `Matrix.hermitianTraceInner` under Hermitian congruence:
`⟨uᴴ X u, Y⟩ = ⟨X, u Y uᴴ⟩`. -/
theorem hermitianTraceInner_conjTranspose_mul_mul (u X Y : Matrix (Fin n) (Fin n) 𝕜) :
    hermitianTraceInner (uᴴ * X * u) Y = hermitianTraceInner X (u * Y * uᴴ) := by
  simp only [hermitianTraceInner_def]
  congr 1
  calc
    (uᴴ * X * u * Y).trace = (uᴴ * (X * (u * Y))).trace := by simp only [Matrix.mul_assoc]
    _ = (X * (u * Y) * uᴴ).trace := Matrix.trace_mul_comm uᴴ (X * (u * Y))
    _ = (X * (u * Y * uᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- Trace pairing of a matrix with a rank-one outer product `x ⊗ xᴴ` equals `Re ⟨x, X x⟩`. -/
private theorem hermitianTraceInner_vecMulVec_self_star (X : Matrix (Fin n) (Fin n) 𝕜)
    (x : Fin n → 𝕜) :
    hermitianTraceInner X (Matrix.vecMulVec x (star x)) = RCLike.re (star x ⬝ᵥ (X *ᵥ x)) := by
  simp only [hermitianTraceInner_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Unit congruence cancels under left multiplication by the inverse unit. -/
private theorem unit_inv_congr_cancel (u : (Matrix (Fin n) (Fin n) 𝕜)ˣ)
    (X : Matrix (Fin n) (Fin n) 𝕜) :
    ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
      ((u : Matrix (Fin n) (Fin n) 𝕜) * X * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ = X := by
  have hL : ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
      (u : Matrix (Fin n) (Fin n) 𝕜) = 1 := Units.inv_mul u
  have hR : (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
      ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
  calc
    ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
        ((u : Matrix (Fin n) (Fin n) 𝕜) * X * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
        ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ
      = (((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
          (u : Matrix (Fin n) (Fin n) 𝕜)) * X *
          ((u : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [hL, hR]
    _ = X := by simp

/-- **Self-duality of the Hermitian positive-semidefinite cone.**
A Hermitian matrix `X` over an `RCLike` field `𝕜` is positive semidefinite if and only if
`Re Tr(X Y) ≥ 0` for every positive-semidefinite matrix `Y`. -/
theorem posSemidef_iff_forall_hermitianTraceInner_nonneg {X : Matrix (Fin n) (Fin n) 𝕜}
    (hX : X.IsHermitian) :
    X.PosSemidef ↔ ∀ Y : Matrix (Fin n) (Fin n) 𝕜, Y.PosSemidef → 0 ≤ hermitianTraceInner X Y := by
  constructor
  · intro hXpsd Y hYpsd
    let U : Matrix (Fin n) (Fin n) 𝕜 := hYpsd.isHermitian.eigenvectorUnitary
    have hYspec : Y = U * Matrix.diagonal (RCLike.ofReal ∘ hYpsd.isHermitian.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hYpsd.isHermitian.spectral_theorem
    rw [hYspec, ← hermitianTraceInner_conjTranspose_mul_mul]
    have hUXU : (Uᴴ * X * U).PosSemidef := hXpsd.conjTranspose_mul_mul_same U
    simp only [hermitianTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      Function.comp_apply, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hdiag_nonneg : 0 ≤ (Uᴴ * X * U) i i := hUXU.diag_nonneg
    have hdiag_re : 0 ≤ RCLike.re ((Uᴴ * X * U) i i) := (RCLike.nonneg_iff.mp hdiag_nonneg).1
    have heig_nonneg : 0 ≤ hYpsd.isHermitian.eigenvalues i := hYpsd.eigenvalues_nonneg i
    rw [mul_comm, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
    exact mul_nonneg heig_nonneg hdiag_re
  · intro hforall
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX fun x ↦ ?_
    have hre : 0 ≤ RCLike.re (star x ⬝ᵥ (X *ᵥ x)) := by
      rw [← hermitianTraceInner_vecMulVec_self_star]
      exact hforall (Matrix.vecMulVec x (star x)) (Matrix.posSemidef_vecMulVec_self_star x)
    have him : RCLike.im (star x ⬝ᵥ (X *ᵥ x)) = 0 := by
      have hself : star (star x ⬝ᵥ (X *ᵥ x)) = star x ⬝ᵥ (X *ᵥ x) := by
        calc
          star (star x ⬝ᵥ (X *ᵥ x)) = star (X *ᵥ x) ⬝ᵥ x := by
            rw [← star_dotProduct]
          _ = (star x ᵥ* Xᴴ) ⬝ᵥ x := by rw [star_mulVec]
          _ = star x ⬝ᵥ (Xᴴ *ᵥ x) := (Matrix.dotProduct_mulVec (star x) Xᴴ x).symm
          _ = star x ⬝ᵥ (X *ᵥ x) := by rw [hX.eq]
      exact RCLike.conj_eq_iff_im.mp (by simpa using hself)
    exact RCLike.nonneg_iff.mpr ⟨hre, him⟩

/-- **Canonical rank-diagonal congruence normal form for Hermitian PSD matrices.**
Every positive-semidefinite matrix `X : Matrix (Fin n) (Fin n) 𝕜` is congruent via a unit
`u : (Matrix (Fin n) (Fin n) 𝕜)ˣ` to the diagonal matrix with `X.rank` leading ones and zeros
elsewhere. -/
theorem posSemidef_exists_unit_congr_diagonal_rank {X : Matrix (Fin n) (Fin n) 𝕜}
    (hX : X.PosSemidef) :
    ∃ u : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
      (u : Matrix (Fin n) (Fin n) 𝕜) * X * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
        Matrix.diagonal (fun i : Fin n ↦ if i.val < X.rank then (1 : 𝕜) else 0) := by
  classical
  let hH := hX.isHermitian
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ hX.eigenvalues_nonneg i
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ lam i ≠ 0
  have hcard_s : s.card = X.rank := by
    rw [hH.rank_eq_card_non_zero_eigs]
    simpa [s, lam] using (Fintype.card_subtype (fun i : Fin n ↦ lam i ≠ 0)).symm
  let t : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val < X.rank
  have hcard_t : t.card = X.rank := by
    have hrank_le : X.rank ≤ n := by
      simpa using X.rank_le_width
    have hbij : t.card = (Finset.range X.rank).card := by
      refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        have hk' : k < X.rank := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_of_lt_of_le hk' hrank_le⟩, ?_, rfl⟩
        simp [t, hk']
    simpa using hbij
  have hcard_eq : s.card = t.card := hcard_s.trans hcard_t.symm
  have he₁_nonempty : Nonempty ({i : Fin n // i ∈ s} ≃ {i : Fin n // i ∈ t}) :=
    ⟨Finset.equivOfCardEq hcard_eq⟩
  have he₂_nonempty : Nonempty ({i : Fin n // i ∉ s} ≃ {i : Fin n // i ∉ t}) := by
    have hcard_not : Fintype.card {i : Fin n // i ∉ s} = Fintype.card {i : Fin n // i ∉ t} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_eq]
    exact ⟨Fintype.equivOfCardEq hcard_not⟩
  obtain ⟨e₁⟩ := he₁_nonempty
  obtain ⟨e₂⟩ := he₂_nonempty
  let σ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ t)))
  have hσ_mem : ∀ i : Fin n, σ i ∈ t ↔ i ∈ s := by
    intro i
    by_cases hi : i ∈ s
    · have h1 : σ i = (e₁ ⟨i, hi⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [h1]
      exact ⟨fun _ ↦ hi, fun _ ↦ (e₁ ⟨i, hi⟩).property⟩
    · have h1 : σ i = (e₂ ⟨i, hi⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [h1]
      have hnot : (e₂ ⟨i, hi⟩).val ∉ t := (e₂ ⟨i, hi⟩).property
      exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (hi h).elim⟩
  let P : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ if i = σ j then (1 : 𝕜) else 0
  let Pinv : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ if i = σ.symm j then (1 : 𝕜) else 0
  have hP_mul_Pinv : P * Pinv = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ σ.symm i = σ.symm j := fun h ↦ hij (σ.symm.injective h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ σ k := fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPinv_mul_P : Pinv * P = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ σ i = σ j := fun h ↦ hij (σ.injective h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ σ.symm k := fun h ↦ hk (σ.symm.eq_symm_apply.mpr h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hP_unit : IsUnit P := ⟨⟨P, Pinv, hP_mul_Pinv, hPinv_mul_P⟩, rfl⟩
  let d : Fin n → 𝕜 := fun i ↦
    if lam i = 0 then (1 : 𝕜) else RCLike.ofReal (Real.sqrt (lam i))⁻¹
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := by
    intro i
    by_cases hi : lam i = 0
    · simp [d, hi]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
      have hsqrt_ne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      simp [d, hi, hsqrt_ne]
  let D : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal d
  have hD_unit : IsUnit D := by
    refine (Matrix.isUnit_iff_isUnit_det D).mpr ?_
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd_ne i
  let U : Matrix (Fin n) (Fin n) 𝕜 := hH.eigenvectorUnitary
  have hUstar_unit : IsUnit Uᴴ := by
    have h : Uᴴ = ((star hH.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) 𝕜) :
        Matrix (Fin n) (Fin n) 𝕜) := rfl
    rw [h]
    exact Unitary.isUnit_coe
  have hM_unit : IsUnit (P * D * Uᴴ) := (hP_unit.mul hD_unit).mul hUstar_unit
  refine ⟨hM_unit.unit, ?_⟩
  have hcoe : (hM_unit.unit : Matrix (Fin n) (Fin n) 𝕜) = P * D * Uᴴ := hM_unit.unit_spec
  rw [hcoe]
  have hconj : (P * D * Uᴴ)ᴴ = U * Dᴴ * Pᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj]
  have hspec : Uᴴ * X * U = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    simpa [U, lam, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hD_step : D * Matrix.diagonal (RCLike.ofReal ∘ lam) * Dᴴ =
      Matrix.diagonal (fun i : Fin n ↦ if lam i = 0 then (0 : 𝕜) else 1) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : lam i = 0
    · simp [d, hi]
    · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm hi)
      have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i := Real.mul_self_sqrt hpos.le
      simp only [d, hi, ↓reduceIte, Function.comp_apply, Pi.star_apply, RCLike.star_def,
        RCLike.conj_ofReal]
      rw [← map_mul, ← map_mul]
      have hreal : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
        have hsne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        field_simp [hsne]
        linarith
      rw [hreal, map_one]
  have hP_conj : ∀ w : Fin n → 𝕜,
      P * Matrix.diagonal w * Pᴴ = Matrix.diagonal (fun i : Fin n ↦ w (σ.symm i)) := by
    intro w
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    have hsum1 : ∀ k : Fin n,
        (∑ l : Fin n, (if i = σ l then (1 : 𝕜) else 0) * (if l = k then w l else 0)) =
          if i = σ k then w k else 0 := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [hlk]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    simp_rw [hsum1]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have hik : i ≠ σ k := fun h ↦ hk (σ.eq_symm_apply.mpr h.symm)
      simp [hik]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  calc
    P * D * Uᴴ * X * (U * Dᴴ * Pᴴ)
      = P * (D * (Uᴴ * X * U) * Dᴴ) * Pᴴ := by simp only [Matrix.mul_assoc]
    _ = P * (D * Matrix.diagonal (RCLike.ofReal ∘ lam) * Dᴴ) * Pᴴ := by rw [hspec]
    _ = P * Matrix.diagonal (fun i : Fin n ↦ if lam i = 0 then (0 : 𝕜) else 1) * Pᴴ := by
        rw [hD_step]
    _ = Matrix.diagonal (fun i : Fin n ↦ if lam (σ.symm i) = 0 then (0 : 𝕜) else 1) :=
        hP_conj _
    _ = Matrix.diagonal (fun i : Fin n ↦ if i.val < X.rank then (1 : 𝕜) else 0) := by
        congr 1
        funext i
        have hmem_iff : i.val < X.rank ↔ lam (σ.symm i) ≠ 0 := by
          have h1 : σ (σ.symm i) ∈ t ↔ σ.symm i ∈ s := hσ_mem (σ.symm i)
          simpa [s, t] using h1
        by_cases hlt : i.val < X.rank
        · have hne : lam (σ.symm i) ≠ 0 := hmem_iff.mp hlt
          simp [hlt, hne]
        · have heq : lam (σ.symm i) = 0 := not_not.mp (mt hmem_iff.mpr hlt)
          simp [hlt, heq]

/-- **Rank classification of `GL_n(𝕜)` congruence orbits on Hermitian PSD matrices.**
Two positive-semidefinite matrices `X` and `Y` over an `RCLike` field `𝕜` are congruent via a unit
`u : (Matrix (Fin n) (Fin n) 𝕜)ˣ` if and only if `X.rank = Y.rank`. -/
theorem posSemidef_exists_unit_congr_iff_rank_eq {X Y : Matrix (Fin n) (Fin n) 𝕜}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (∃ u : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
      (u : Matrix (Fin n) (Fin n) 𝕜) * X * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ = Y) ↔
      X.rank = Y.rank := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : ((u : Matrix (Fin n) (Fin n) 𝕜) * X).rank = X.rank :=
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_iff_isUnit_det _ |>.mp u.isUnit)
    have hconj_unit : IsUnit (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
      refine ⟨⟨(u : Matrix (Fin n) (Fin n) 𝕜)ᴴ, ((u⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) :
          Matrix (Fin n) (Fin n) 𝕜)ᴴ, ?_, ?_⟩, rfl⟩
      · rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
      · rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    have h2 : ((u : Matrix (Fin n) (Fin n) 𝕜) * X * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ).rank =
        ((u : Matrix (Fin n) (Fin n) 𝕜) * X).rank :=
      Matrix.rank_mul_eq_left_of_isUnit_det _ _
        (Matrix.isUnit_iff_isUnit_det _ |>.mp hconj_unit)
    rw [← hu, h2, h1]
  · intro hrank
    obtain ⟨u₁, hu₁⟩ := posSemidef_exists_unit_congr_diagonal_rank hX
    obtain ⟨u₂, hu₂⟩ := posSemidef_exists_unit_congr_diagonal_rank hY
    refine ⟨u₂⁻¹ * u₁, ?_⟩
    have h1 : (u₁ : Matrix (Fin n) (Fin n) 𝕜) * X * (u₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ =
        (u₂ : Matrix (Fin n) (Fin n) 𝕜) * Y * (u₂ : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
      rw [hu₁, hu₂, hrank]
    have hcoe : ((u₂⁻¹ * u₁ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) =
        ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
          (u₁ : Matrix (Fin n) (Fin n) 𝕜) := rfl
    rw [hcoe, Matrix.conjTranspose_mul]
    calc
      ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
          (u₁ : Matrix (Fin n) (Fin n) 𝕜) * X *
          ((u₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ *
            ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ)
        = ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
            ((u₁ : Matrix (Fin n) (Fin n) 𝕜) * X * (u₁ : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜) *
            ((u₂ : Matrix (Fin n) (Fin n) 𝕜) * Y * (u₂ : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *
            ((u₂⁻¹ : (Matrix (Fin n) (Fin n) 𝕜)ˣ) : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
            rw [h1]
      _ = Y := unit_inv_congr_cancel u₂ Y

end HermitianTrace

/-- The `GL_n(𝕜)` Hermitian congruence equivalence relation on the subtype of positive-semidefinite
`n × n` matrices. -/
@[expose] def posSemidefCongrSetoid (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Setoid {X : Matrix (Fin n) (Fin n) 𝕜 // X.PosSemidef} where
  r X Y := ∃ u : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
    (u : Matrix (Fin n) (Fin n) 𝕜) * X.val * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ = Y.val
  iseqv := by
    refine ⟨fun X ↦ ⟨1, by simp⟩, fun ⟨u, hu⟩ ↦ ⟨u⁻¹, ?_⟩, ?_⟩
    · rw [← hu]
      exact unit_inv_congr_cancel u _
    · rintro X Y Z ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      refine ⟨u₂ * u₁, ?_⟩
      change ((u₂ : Matrix _ _ _) * (u₁ : Matrix _ _ _)) * X.val *
        ((u₂ : Matrix _ _ _) * (u₁ : Matrix _ _ _))ᴴ = Z.val
      rw [Matrix.conjTranspose_mul]
      calc
        (u₂ : Matrix _ _ _) * (u₁ : Matrix _ _ _) * X.val *
            ((u₁ : Matrix _ _ _)ᴴ * (u₂ : Matrix _ _ _)ᴴ)
          = (u₂ : Matrix _ _ _) * ((u₁ : Matrix _ _ _) * X.val * (u₁ : Matrix _ _ _)ᴴ) *
              (u₂ : Matrix _ _ _)ᴴ := by simp only [Matrix.mul_assoc]
        _ = Z.val := by rw [hu₁, hu₂]

/-- Definitional characterization of `Matrix.posSemidefCongrSetoid`. -/
@[simp]
theorem posSemidefCongrSetoid_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X Y : {X : Matrix (Fin n) (Fin n) 𝕜 // X.PosSemidef}) :
    (posSemidefCongrSetoid n 𝕜).r X Y ↔
      ∃ u : (Matrix (Fin n) (Fin n) 𝕜)ˣ,
        (u : Matrix (Fin n) (Fin n) 𝕜) * X.val * (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ = Y.val :=
  Iff.rfl

/-- **Finiteness of `GL_n(𝕜)` congruence orbits on the Hermitian PSD cone.**
The orbit space `Quotient (Matrix.posSemidefCongrSetoid n 𝕜)` injects into `Fin (n + 1)` via
matrix rank and is therefore finite. -/
theorem finite_congrOrbits_posSemidef (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Finite (Quotient (posSemidefCongrSetoid n 𝕜)) := by
  let f : Quotient (posSemidefCongrSetoid n 𝕜) → Fin (n + 1) :=
    Quotient.lift (fun X ↦ ⟨X.val.rank, Nat.lt_succ_of_le (by simpa using X.val.rank_le_width)⟩)
      (fun X Y hXY ↦
        Fin.ext ((posSemidef_exists_unit_congr_iff_rank_eq X.property Y.property).mp hXY))
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun X Y h ↦ ?_) hq
    exact Quotient.sound ((posSemidef_exists_unit_congr_iff_rank_eq X.property Y.property).mpr
      (congrArg Fin.val h))
  exact Finite.of_injective f hf

/-! ### Finite products of Hermitian PSD cones: self-duality and finite congruence orbits -/

/-- **Self-duality of a finite product of Hermitian PSD cones.**
A tuple `X : ∀ j : ι, Matrix (Fin (d j)) (Fin (d j)) 𝕜` of Hermitian matrices has every component
positive semidefinite if and only if `∑ j, hermitianTraceInner (X j) (Y j) ≥ 0` for every tuple `Y`
of positive-semidefinite matrices. -/
theorem piPosSemidef_iff_forall_sum_hermitianTraceInner_nonneg {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {X : ∀ j : ι, Matrix (Fin (d j)) (Fin (d j)) 𝕜} (hX : ∀ j : ι, (X j).IsHermitian) :
    (∀ j : ι, (X j).PosSemidef) ↔
      ∀ Y : ∀ j : ι, Matrix (Fin (d j)) (Fin (d j)) 𝕜,
        (∀ j : ι, (Y j).PosSemidef) → 0 ≤ ∑ j : ι, hermitianTraceInner (X j) (Y j) := by
  classical
  constructor
  · intro hXpsd Y hYpsd
    exact Finset.sum_nonneg fun j _ ↦
      (posSemidef_iff_forall_hermitianTraceInner_nonneg (hX j)).mp (hXpsd j) (Y j) (hYpsd j)
  · intro hforall j
    refine (posSemidef_iff_forall_hermitianTraceInner_nonneg (hX j)).mpr fun Yj hYj ↦ ?_
    let Y : ∀ k : ι, Matrix (Fin (d k)) (Fin (d k)) 𝕜 := Pi.single j Yj
    have hYpsd : ∀ k : ι, (Y k).PosSemidef := fun k ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Y] using hYj
      · simp [Y, Pi.single_eq_of_ne hk, Matrix.PosSemidef.zero]
    have hsum := hforall Y hYpsd
    have hsingle : ∑ k : ι, hermitianTraceInner (X k) (Y k) = hermitianTraceInner (X j) Yj := by
      rw [Finset.sum_eq_single j]
      · simp [Y]
      · intro k _ hkj; simp [Y, Pi.single_eq_of_ne hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    linarith

/-- Componentwise `∏ j, GL_{d j}(𝕜)` congruence equivalence relation on the product of Hermitian
positive-semidefinite matrix cones. -/
@[expose] def piPosSemidefCongrSetoid {ι : Type*} (d : ι → ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    Setoid {X : ∀ j : ι, Matrix (Fin (d j)) (Fin (d j)) 𝕜 // ∀ j : ι, (X j).PosSemidef} where
  r X Y := ∃ u : ∀ j : ι, (Matrix (Fin (d j)) (Fin (d j)) 𝕜)ˣ,
    ∀ j : ι, (u j : Matrix (Fin (d j)) (Fin (d j)) 𝕜) * X.val j *
      (u j : Matrix (Fin (d j)) (Fin (d j)) 𝕜)ᴴ = Y.val j
  iseqv := by
    refine ⟨fun _ ↦ ⟨fun _ ↦ 1, fun _ ↦ by simp⟩, fun ⟨u, hu⟩ ↦ ⟨fun j ↦ (u j)⁻¹, fun j ↦ ?_⟩, ?_⟩
    · rw [← hu j]
      exact unit_inv_congr_cancel (u j) _
    · rintro X Y Z ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
      refine ⟨fun j ↦ u₂ j * u₁ j, fun j ↦ ?_⟩
      change ((u₂ j : Matrix _ _ _) * (u₁ j : Matrix _ _ _)) * X.val j *
        ((u₂ j : Matrix _ _ _) * (u₁ j : Matrix _ _ _))ᴴ = Z.val j
      rw [Matrix.conjTranspose_mul]
      calc
        (u₂ j : Matrix _ _ _) * (u₁ j : Matrix _ _ _) * X.val j *
            ((u₁ j : Matrix _ _ _)ᴴ * (u₂ j : Matrix _ _ _)ᴴ)
          = (u₂ j : Matrix _ _ _) * ((u₁ j : Matrix _ _ _) * X.val j * (u₁ j : Matrix _ _ _)ᴴ) *
              (u₂ j : Matrix _ _ _)ᴴ := by simp only [Matrix.mul_assoc]
        _ = Z.val j := by rw [hu₁ j, hu₂ j]

/-- Definitional characterization of `Matrix.piPosSemidefCongrSetoid`. -/
@[simp]
theorem piPosSemidefCongrSetoid_iff {ι : Type*} {d : ι → ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (X Y : {X : ∀ j : ι, Matrix (Fin (d j)) (Fin (d j)) 𝕜 // ∀ j : ι, (X j).PosSemidef}) :
    (piPosSemidefCongrSetoid d 𝕜).r X Y ↔
      ∃ u : ∀ j : ι, (Matrix (Fin (d j)) (Fin (d j)) 𝕜)ˣ,
        ∀ j : ι, (u j : Matrix (Fin (d j)) (Fin (d j)) 𝕜) * X.val j *
          (u j : Matrix (Fin (d j)) (Fin (d j)) 𝕜)ᴴ = Y.val j :=
  Iff.rfl

/-- **Finiteness of congruence orbits on a finite product of Hermitian PSD cones.**
The orbit space `Quotient (Matrix.piPosSemidefCongrSetoid d 𝕜)` injects into
`∀ j : ι, Fin (d j + 1)` via componentwise matrix rank and is therefore finite. -/
theorem finite_congrOrbits_piPosSemidef {ι : Type*} [Finite ι] (d : ι → ℕ) (𝕜 : Type*)
    [RCLike 𝕜] :
    Finite (Quotient (piPosSemidefCongrSetoid d 𝕜)) := by
  let f : Quotient (piPosSemidefCongrSetoid d 𝕜) → (∀ j : ι, Fin (d j + 1)) :=
    Quotient.lift
      (fun X j ↦ ⟨(X.val j).rank, Nat.lt_succ_of_le (by simpa using (X.val j).rank_le_width)⟩)
      (fun X Y ⟨u, hu⟩ ↦ funext fun j ↦
        Fin.ext ((posSemidef_exists_unit_congr_iff_rank_eq (X.property j) (Y.property j)).mp ⟨u j,
          hu j⟩))
  have hf : Function.Injective f := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun X Y h ↦ Quotient.sound ?_) hq
    exact Classical.axiomOfChoice fun j ↦
      (posSemidef_exists_unit_congr_iff_rank_eq (X.property j) (Y.property j)).mpr
        (congrArg Fin.val (congrFun h j))
  exact Finite.of_injective f hf

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `Fin 2 → ℝ`: two explicit positive-definite quadratic forms
`x₀² + x₁²` and `2 x₀² + 5 x₁²` with sharp comparison constants `c = 2`, `C = 5`. -/
private theorem exists_pos_mul_le_of_posDef_finTwo_witness :
    let Q₁ : QuadraticForm ℝ (Fin 2 → ℝ) := QuadraticMap.weightedSumSquares ℝ ![1, 1]
    let Q₂ : QuadraticForm ℝ (Fin 2 → ℝ) := QuadraticMap.weightedSumSquares ℝ ![2, 5]
    Q₁.PosDef ∧ Q₂.PosDef ∧
      ∀ v : Fin 2 → ℝ, 2 * Q₁ v ≤ Q₂ v ∧ Q₂ v ≤ 5 * Q₁ v := by
  have hQ₁_eval : ∀ v : Fin 2 → ℝ,
      QuadraticMap.weightedSumSquares ℝ ![1, 1] v = v 0 * v 0 + v 1 * v 1 := fun v ↦ by
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  have hQ₂_eval : ∀ v : Fin 2 → ℝ,
      QuadraticMap.weightedSumSquares ℝ ![2, 5] v = 2 * (v 0 * v 0) + 5 * (v 1 * v 1) := fun v ↦ by
    simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  have hne_finTwo : ∀ v : Fin 2 → ℝ, v ≠ 0 → v 0 ≠ 0 ∨ v 1 ≠ 0 := fun v hv ↦ by
    by_contra h
    push Not at h
    exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v ↦ ?_⟩
  · rw [hQ₁_eval]
    rcases hne_finTwo v hv with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (v 0)]
  · rw [hQ₂_eval]
    rcases hne_finTwo v hv with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (v 0)]
  · rw [hQ₁_eval, hQ₂_eval]
    constructor <;> nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

/-- Concrete non-vacuity witness in `Matrix (Fin 2) (Fin 2) ℂ`: the three diagonal PSD matrices
of ranks `0`, `1`, and `2` represent three pairwise distinct `GL_2(ℂ)` congruence orbits. -/
private theorem posSemidef_finTwo_complex_orbits_witness :
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
    let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let X₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    X₀.PosSemidef ∧ X₁.PosSemidef ∧ X₂.PosSemidef ∧
      X₀.rank = 0 ∧ X₁.rank = 1 ∧ X₂.rank = 2 ∧
      ¬ (∃ u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
          (u : Matrix _ _ _) * X₀ * (u : Matrix _ _ _)ᴴ = X₁) ∧
      ¬ (∃ u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
          (u : Matrix _ _ _) * X₁ * (u : Matrix _ _ _)ᴴ = X₂) := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hX₀ : X₀.PosSemidef := Matrix.PosSemidef.zero
  have hX₁ : X₁.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hX₂ : X₂.PosSemidef := Matrix.PosSemidef.one
  have hr₀ : X₀.rank = 0 := Matrix.rank_zero
  have hr₁ : X₁.rank = 1 := by
    rw [show X₁ = Matrix.diagonal (![1, 0] : Fin 2 → ℂ) from rfl, Matrix.rank_diagonal]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, by simp⟩, fun ⟨i, hi⟩ ↦ by
      fin_cases i
      · rfl
      · simp at hi⟩
  have hr₂ : X₂.rank = 2 := by simp [X₂]
  refine ⟨hX₀, hX₁, hX₂, hr₀, hr₁, hr₂, ?_, ?_⟩
  · rw [posSemidef_exists_unit_congr_iff_rank_eq hX₀ hX₁, hr₀, hr₁]; omega
  · rw [posSemidef_exists_unit_congr_iff_rank_eq hX₁ hX₂, hr₁, hr₂]; omega

end Witnesses

end Matrix
