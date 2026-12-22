module

public import PaperLib.Algebra.LinearRecurrence.Basic
public import TauCeti.Algebra.LinearRecurrence.Nondegenerate

/-!
# Annihilator Ideals and Minimal Linear Recurrences

This module develops the polynomial annihilator ideal of a sequence under the forward shift
operator over a commutative ring and constructs the canonical minimal polynomial and minimal
linear recurrence of a sequence over a field.

Over a field `K`, the univariate polynomial ring `K[X]` is a principal ideal domain, so the shift
annihilator ideal `annihilatorIdeal u` has a unique normalized generator `minCharPoly u` (monic
when `u` is C-finite and `0` otherwise). Passing to `minRecurrence u = ofMonic (minCharPoly u)`
yields the universal minimal-order recurrence annihilating a C-finite sequence `u`, preserves
nondegeneracy from any annihilating recurrence, and identifies `(minRecurrence u).order` with the
`K`-vector-space dimension of the span of all forward shifts of `u`.

## Main declarations

* `LinearRecurrence.annihilatorIdeal`: the ideal of polynomials in `R[X]` annihilating `u` via the
  forward shift operator.
* `LinearRecurrence.mem_annihilatorIdeal_iff`, `LinearRecurrence.charPoly_mem_annihilatorIdeal_iff`:
  membership characterizations for `annihilatorIdeal`.
* `LinearRecurrence.minCharPoly`, `LinearRecurrence.minRecurrence`: the normalized generator of
  `annihilatorIdeal u` over a field `K` and its associated minimal linear recurrence.
* `LinearRecurrence.minCharPoly_dvd_iff_mem_annihilatorIdeal`,
  `LinearRecurrence.minCharPoly_dvd_charPoly_iff`,
  `LinearRecurrence.isSolution_minRecurrence`,
  `LinearRecurrence.isSolution_minRecurrence_iff`: universal divisibility and solution properties.
* `LinearRecurrence.minRecurrence_order_le`, `LinearRecurrence.minRecurrence_order_eq_iff`:
  order minimality and uniqueness of `minRecurrence u`.
* `LinearRecurrence.IsNondegenerate.minRecurrence`: transfer of nondegeneracy from any
  annihilating recurrence to `minRecurrence u`.
* `LinearRecurrence.finite_span_shift`, `LinearRecurrence.minRecurrence_order_eq_finrank`:
  finite-dimensionality of the shift span of a C-finite sequence and equality of its `finrank`
  with `(minRecurrence u).order`.

## References

* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Shift annihilator ideal over a commutative ring -/

/-- The shift annihilator ideal `𝔞(u) ◁ R[X]` of a sequence `u : ℕ → R`, consisting of all
polynomials `P ∈ R[X]` whose evaluation at the forward-shift operator `u ↦ (n ↦ u (n + 1))`
annihilates `u`. -/
def annihilatorIdeal (u : ℕ → R) : Ideal R[X] where
  carrier := { P : R[X] | aeval (LinearMap.funLeft R R Nat.succ) P u = 0 }
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := by
    change aeval (LinearMap.funLeft R R Nat.succ) (P + Q) u = 0
    rw [map_add, LinearMap.add_apply, hP, hQ, add_zero]
  smul_mem' P {Q} hQ := by
    change aeval (LinearMap.funLeft R R Nat.succ) (P * Q) u = 0
    rw [map_mul, mul_apply_eq_comp, hQ, map_zero]

/-- Explicit ideal constructor formula for `LinearRecurrence.annihilatorIdeal`. -/
theorem annihilatorIdeal_def (u : ℕ → R) :
    (annihilatorIdeal u : Set R[X]) =
      { P : R[X] | aeval (LinearMap.funLeft R R Nat.succ) P u = 0 } := by
  rfl

/-- A polynomial `P ∈ R[X]` belongs to `annihilatorIdeal u` if and only if `P` evaluated at the
forward-shift endomorphism sends `u` to `0`. -/
@[simp, grind =]
theorem mem_annihilatorIdeal_iff {u : ℕ → R} {P : R[X]} :
    P ∈ annihilatorIdeal u ↔ aeval (LinearMap.funLeft R R Nat.succ) P u = 0 := by
  rfl

/-- The characteristic polynomial of a linear recurrence `E` belongs to `annihilatorIdeal u` if
and only if `u` is a solution of `E`. -/
@[grind =]
theorem charPoly_mem_annihilatorIdeal_iff (E : LinearRecurrence R) (u : ℕ → R) :
    E.charPoly ∈ annihilatorIdeal u ↔ E.IsSolution u := by
  rw [mem_annihilatorIdeal_iff, E.isSolution_iff_aeval_charPoly_apply]

/-- The shift annihilator ideal of the zero sequence is the unit ideal `⊤`. -/
@[simp]
theorem annihilatorIdeal_zero : annihilatorIdeal (0 : ℕ → R) = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_annihilatorIdeal_iff, map_one, one_apply_eq_self]

/-- Every polynomial annihilating `u` also annihilates every forward shift `n ↦ u (n + k)`. -/
theorem annihilatorIdeal_le_shift (u : ℕ → R) (k : ℕ) :
    annihilatorIdeal u ≤ annihilatorIdeal (fun n ↦ u (n + k)) := by
  intro P hP
  rw [mem_annihilatorIdeal_iff] at hP ⊢
  let S := LinearMap.funLeft R R Nat.succ
  calc
    aeval S P (fun n ↦ u (n + k)) = aeval S P ((S ^ k) u) := by rw [funLeft_succ_pow_apply]
    _ = (aeval S P * aeval S (X ^ k : R[X])) u := by rw [map_pow, aeval_X, mul_apply_eq_comp]
    _ = aeval S ((X ^ k : R[X]) * P) u := by rw [← map_mul, mul_comm]
    _ = aeval S (X ^ k : R[X]) (aeval S P u) := by rw [map_mul, mul_apply_eq_comp]
    _ = 0 := by rw [hP, map_zero]

/-- The intersection of the annihilator ideals of `u` and `v` is contained in the annihilator
ideal of `u + v`. -/
theorem annihilatorIdeal_inf_le_add (u v : ℕ → R) :
    annihilatorIdeal u ⊓ annihilatorIdeal v ≤ annihilatorIdeal (u + v) := by
  intro P hP
  rcases Submodule.mem_inf.mp hP with ⟨hPu, hPv⟩
  rw [mem_annihilatorIdeal_iff] at hPu hPv ⊢
  rw [map_add, hPu, hPv, add_zero]

end CommRing

section Field

variable {K : Type*} [Field K]

/-! ### Minimal polynomial and minimal recurrence over a field -/

/-- The minimal characteristic polynomial `μ_u ∈ K[X]` of a sequence `u : ℕ → K`, defined as the
leading-coefficient-normalized generator of the principal ideal `annihilatorIdeal u`. When `u` is
C-finite, `minCharPoly u` is monic; when `u` is not C-finite, `minCharPoly u = 0`. -/
noncomputable def minCharPoly (u : ℕ → K) : K[X] :=
  let g := Submodule.IsPrincipal.generator (annihilatorIdeal u)
  g * C g.leadingCoeff⁻¹

/-- Explicit generator-normalization formula for `LinearRecurrence.minCharPoly`. -/
theorem minCharPoly_def (u : ℕ → K) :
    minCharPoly u = Submodule.IsPrincipal.generator (annihilatorIdeal u) *
      C (Submodule.IsPrincipal.generator (annihilatorIdeal u)).leadingCoeff⁻¹ := by
  rfl

/-- Over a field with decidable equality, `minCharPoly u` agrees with `normalize` applied to the
principal-ideal generator of `annihilatorIdeal u`. -/
theorem minCharPoly_eq_normalize [DecidableEq K] (u : ℕ → K) :
    minCharPoly u = normalize (Submodule.IsPrincipal.generator (annihilatorIdeal u)) := by
  rw [minCharPoly_def]
  set g := Submodule.IsPrincipal.generator (annihilatorIdeal u)
  by_cases hg : g = 0
  · simp [hg]
  · rw [normalize_apply, coe_normUnit_of_ne_zero hg]

/-- The minimal linear recurrence `E_min(u)` of a sequence `u : ℕ → K`, defined as the recurrence
associated to `minCharPoly u`. -/
noncomputable def minRecurrence (u : ℕ → K) : LinearRecurrence K :=
  ofMonic (minCharPoly u)

/-- Explicit definition of `LinearRecurrence.minRecurrence` via `ofMonic` and `minCharPoly`. -/
theorem minRecurrence_def (u : ℕ → K) :
    minRecurrence u = ofMonic (minCharPoly u) := by
  rfl

/-- The order of `minRecurrence u` equals `(minCharPoly u).natDegree`. -/
@[simp, grind =]
theorem minRecurrence_order (u : ℕ → K) :
    (minRecurrence u).order = (minCharPoly u).natDegree := by
  rw [minRecurrence_def, ofMonic_order]

/-- The principal ideal generated by `minCharPoly u` is `annihilatorIdeal u`. -/
@[simp]
theorem span_minCharPoly (u : ℕ → K) :
    Ideal.span {minCharPoly u} = annihilatorIdeal u := by
  rw [minCharPoly_def]
  set g := Submodule.IsPrincipal.generator (annihilatorIdeal u)
  by_cases hg : g = 0
  · simp only [hg, zero_mul]
    have hspan := Submodule.IsPrincipal.span_singleton_generator (annihilatorIdeal u)
    change Ideal.span {g} = annihilatorIdeal u at hspan
    rwa [hg] at hspan
  · have hunit : IsUnit (C g.leadingCoeff⁻¹ : K[X]) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg)))
    rw [Ideal.span_singleton_mul_right_unit hunit]
    exact Submodule.IsPrincipal.span_singleton_generator (annihilatorIdeal u)

/-- Universal divisibility for `minCharPoly u`: a polynomial `P ∈ K[X]` belongs to
`annihilatorIdeal u` if and only if `minCharPoly u` divides `P`. -/
@[simp, grind =]
theorem minCharPoly_dvd_iff_mem_annihilatorIdeal {u : ℕ → K} {P : K[X]} :
    minCharPoly u ∣ P ↔ P ∈ annihilatorIdeal u := by
  rw [← span_minCharPoly u, Ideal.mem_span_singleton]

/-- A sequence `u : ℕ → K` solves a linear recurrence `E` if and only if `minCharPoly u` divides
`E.charPoly`. -/
@[grind =]
theorem minCharPoly_dvd_charPoly_iff (E : LinearRecurrence K) (u : ℕ → K) :
    minCharPoly u ∣ E.charPoly ↔ E.IsSolution u := by
  rw [minCharPoly_dvd_iff_mem_annihilatorIdeal, charPoly_mem_annihilatorIdeal_iff]

/-- Over a field `K`, `annihilatorIdeal u` is nonzero if and only if `u` is C-finite. -/
theorem annihilatorIdeal_ne_bot_iff (u : ℕ → K) :
    annihilatorIdeal u ≠ ⊥ ↔ IsCFinite u := by
  constructor
  · intro hne
    obtain ⟨P, hPmem, hP0⟩ := (Submodule.ne_bot_iff _).mp hne
    have hmon : (P * C P.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hP0
    have hmem : P * C P.leadingCoeff⁻¹ ∈ annihilatorIdeal u :=
      Ideal.mul_mem_right _ _ hPmem
    rw [mem_annihilatorIdeal_iff, ← isSolution_ofMonic_iff hmon] at hmem
    exact hmem.isCFinite
  · intro hu hbot
    rw [isCFinite_iff] at hu
    obtain ⟨E, hE⟩ := hu
    have hmem : E.charPoly ∈ annihilatorIdeal u :=
      (charPoly_mem_annihilatorIdeal_iff E u).mpr hE
    rw [hbot, Ideal.mem_bot] at hmem
    exact E.charPoly_monic.ne_zero hmem

/-- Over a field `K`, `annihilatorIdeal u` is the zero ideal if and only if `u` is not C-finite. -/
@[simp]
theorem annihilatorIdeal_eq_bot_iff (u : ℕ → K) :
    annihilatorIdeal u = ⊥ ↔ ¬ IsCFinite u := by
  rw [← not_iff_not, ← ne_eq, annihilatorIdeal_ne_bot_iff, not_not]

/-- Over a field `K`, `minCharPoly u = 0` if and only if `u` is not C-finite. -/
@[simp]
theorem minCharPoly_eq_zero_iff (u : ℕ → K) :
    minCharPoly u = 0 ↔ ¬ IsCFinite u := by
  rw [← annihilatorIdeal_eq_bot_iff, ← span_minCharPoly, Ideal.span_singleton_eq_bot]

/-- Over a field `K`, `minCharPoly u ≠ 0` if and only if `u` is C-finite. -/
theorem minCharPoly_ne_zero_iff (u : ℕ → K) :
    minCharPoly u ≠ 0 ↔ IsCFinite u := by
  rw [ne_eq, minCharPoly_eq_zero_iff, not_not]

/-- For every C-finite sequence `u : ℕ → K`, its minimal characteristic polynomial `minCharPoly u`
is monic. -/
theorem monic_minCharPoly {u : ℕ → K} (hu : IsCFinite u) :
    (minCharPoly u).Monic := by
  have hne : minCharPoly u ≠ 0 := (minCharPoly_ne_zero_iff u).mpr hu
  have hg : Submodule.IsPrincipal.generator (annihilatorIdeal u) ≠ 0 := by
    intro hg0
    apply hne
    rw [minCharPoly_def, hg0, zero_mul]
  rw [minCharPoly_def]
  exact monic_mul_leadingCoeff_inv hg

/-- For every C-finite sequence `u : ℕ → K`, the characteristic polynomial of `minRecurrence u`
is `minCharPoly u`. -/
theorem charPoly_minRecurrence {u : ℕ → K} (hu : IsCFinite u) :
    (minRecurrence u).charPoly = minCharPoly u := by
  rw [minRecurrence_def, charPoly_ofMonic (monic_minCharPoly hu)]

/-- Every C-finite sequence `u : ℕ → K` solves its minimal linear recurrence `minRecurrence u`. -/
theorem isSolution_minRecurrence {u : ℕ → K} (hu : IsCFinite u) :
    (minRecurrence u).IsSolution u := by
  rw [← minCharPoly_dvd_charPoly_iff, charPoly_minRecurrence hu]

/-- Over a field `K`, a sequence `u : ℕ → K` solves `minRecurrence u` if and only if `u` is
C-finite. -/
@[simp]
theorem isSolution_minRecurrence_iff (u : ℕ → K) :
    (minRecurrence u).IsSolution u ↔ IsCFinite u :=
  ⟨IsSolution.isCFinite, isSolution_minRecurrence⟩

/-! ### Order minimality, uniqueness, and nondegeneracy inheritance -/

/-- If `u : ℕ → K` solves a linear recurrence `E`, then `(minRecurrence u).order ≤ E.order`. -/
theorem minRecurrence_order_le {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u) :
    (minRecurrence u).order ≤ E.order := by
  have hdvd : minCharPoly u ∣ E.charPoly := (minCharPoly_dvd_charPoly_iff E u).mpr hu
  have hdeg : E.charPoly.natDegree = E.order :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  rw [minRecurrence_order, ← hdeg]
  exact Polynomial.natDegree_le_of_dvd hdvd E.charPoly_monic.ne_zero

/-- Among linear recurrences `E` over `K` annihilating `u`, `minRecurrence u` is uniquely
characterized by attaining the minimal order: `(minRecurrence u).order = E.order` if and only if
`E = minRecurrence u`. -/
theorem minRecurrence_order_eq_iff {E : LinearRecurrence K} {u : ℕ → K} (hu : E.IsSolution u) :
    (minRecurrence u).order = E.order ↔ E = minRecurrence u := by
  constructor
  · intro hord
    have hcf : IsCFinite u := hu.isCFinite
    have hmon : (minCharPoly u).Monic := monic_minCharPoly hcf
    obtain ⟨Q, hQ⟩ := (minCharPoly_dvd_charPoly_iff E u).mpr hu
    have hQ_monic : Q.Monic := hmon.of_mul_monic_left (hQ ▸ E.charPoly_monic)
    have hdegE : E.charPoly.natDegree = E.order :=
      natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
    have hdeg_mul : E.charPoly.natDegree = (minCharPoly u).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQ_monic.ne_zero]
    rw [minRecurrence_order] at hord
    have hQ_deg : Q.natDegree = 0 := by omega
    have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
    have hchar : E.charPoly = minCharPoly u := by rw [hQ, hQ_one, mul_one]
    rw [← ofMonic_charPoly E, hchar, ← minRecurrence_def]
  · rintro rfl
    rfl

/-- If `u : ℕ → K` solves a nondegenerate linear recurrence `E`, then `minRecurrence u` is also
nondegenerate. -/
theorem IsNondegenerate.minRecurrence {E : LinearRecurrence K} {u : ℕ → K}
    (hE : E.IsNondegenerate) (hu : E.IsSolution u) :
    (LinearRecurrence.minRecurrence u).IsNondegenerate := by
  refine hE.of_dvd ?_
  rw [charPoly_minRecurrence hu.isCFinite]
  exact (minCharPoly_dvd_charPoly_iff E u).mpr hu

/-! ### Dimension of the forward-shift span -/

private noncomputable def evalShiftLinearMap (u : ℕ → K) : K[X] →ₗ[K] (ℕ → K) where
  toFun P := aeval (LinearMap.funLeft K K Nat.succ) P u
  map_add' P Q := by rw [map_add, LinearMap.add_apply]
  map_smul' c P := by
    rw [AlgHom.map_smul_of_tower, LinearMap.smul_apply, RingHom.id_apply]

private lemma ker_evalShiftLinearMap (u : ℕ → K) :
    LinearMap.ker (evalShiftLinearMap u) =
      (Ideal.span {minCharPoly u}).restrictScalars K := by
  ext P
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, span_minCharPoly,
    mem_annihilatorIdeal_iff]
  rfl

private lemma range_evalShiftLinearMap (u : ℕ → K) :
    LinearMap.range (evalShiftLinearMap u) =
      Submodule.span K (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k)) := by
  apply le_antisymm
  · rintro _ ⟨P, rfl⟩
    change aeval (LinearMap.funLeft K K Nat.succ) P u ∈ _
    rw [P.as_sum_range, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, funLeft_succ_pow_apply]
    exact Submodule.smul_mem _ (P.coeff i) (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨X ^ k, ?_⟩
    change aeval (LinearMap.funLeft K K Nat.succ) (X ^ k) u = _
    rw [map_pow, aeval_X, funLeft_succ_pow_apply]

private noncomputable def adjoinRootEquivSpanShift (u : ℕ → K) :
    AdjoinRoot (minCharPoly u) ≃ₗ[K]
      Submodule.span K (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k)) :=
  (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {minCharPoly u})).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (ker_evalShiftLinearMap u).symm).trans <|
      (evalShiftLinearMap u).quotKerEquivRange.trans <|
        LinearEquiv.ofEq _ _ (range_evalShiftLinearMap u)

/-- For every C-finite sequence `u : ℕ → K`, the `K`-subspace spanned by all forward shifts
`n ↦ u (n + k)` (`k : ℕ`) is finite-dimensional. -/
theorem finite_span_shift {u : ℕ → K} (hu : IsCFinite u) :
    Module.Finite K (Submodule.span K (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k))) := by
  have hne : minCharPoly u ≠ 0 := (minCharPoly_ne_zero_iff u).mpr hu
  have hbasis := (AdjoinRoot.powerBasis hne).basis.map (adjoinRootEquivSpanShift u)
  exact Module.Finite.of_basis hbasis

/-- **Minimal order equals shift-span dimension.** For every C-finite sequence `u : ℕ → K`, the
order of its minimal linear recurrence equals the `K`-vector-space dimension of the span of all
forward shifts `n ↦ u (n + k)` (`k : ℕ`). -/
theorem minRecurrence_order_eq_finrank {u : ℕ → K} (hu : IsCFinite u) :
    (minRecurrence u).order =
      Module.finrank K (Submodule.span K (Set.range fun k : ℕ ↦ fun n : ℕ ↦ u (n + k))) := by
  have hne : minCharPoly u ≠ 0 := (minCharPoly_ne_zero_iff u).mpr hu
  let b := (AdjoinRoot.powerBasis hne).basis.map (adjoinRootEquivSpanShift u)
  rw [Module.finrank_eq_card_basis b, AdjoinRoot.powerBasis_dim, Fintype.card_fin,
    minRecurrence_order]

end Field

/-! ### Non-vacuity and strict-minimality witnesses on `ℚ` -/

/-- Non-vacuous witness on `ℚ`: the constant sequence `u = 1` solves the order-`2` recurrence
`⟨2, ![-1, 2]⟩`, while its minimal characteristic polynomial is `X - 1` and its minimal
recurrence has strictly smaller order `(minRecurrence u).order = 1 < 2`. -/
example :
    let u : ℕ → ℚ := fun _ ↦ 1
    let E : LinearRecurrence ℚ := ⟨2, ![-1, 2]⟩
    E.IsSolution u ∧ minCharPoly u = X - 1 ∧ (minRecurrence u).order = 1 ∧
      (minRecurrence u).order < E.order := by
  dsimp only
  set u : ℕ → ℚ := fun _ ↦ 1
  set E : LinearRecurrence ℚ := ⟨2, ![-1, 2]⟩
  have hsol : E.IsSolution u := fun n ↦ by
    change (1 : ℚ) = ∑ x : Fin 2, ![-1, 2] x * 1
    norm_num [Fin.sum_univ_two]
  have hX1_mem : (X - 1 : ℚ[X]) ∈ annihilatorIdeal u := by
    rw [mem_annihilatorIdeal_iff]
    ext n
    simp [u]
  have hdvd : minCharPoly u ∣ (X - 1 : ℚ[X]) :=
    minCharPoly_dvd_iff_mem_annihilatorIdeal.mpr hX1_mem
  have hmon : (minCharPoly u).Monic := monic_minCharPoly hsol.isCFinite
  have hX1_monic : (X - 1 : ℚ[X]).Monic := monic_X_sub_C 1
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_monic : Q.Monic := hmon.of_mul_monic_left (hQ ▸ hX1_monic)
  have hdeg_sum : (minCharPoly u).natDegree + Q.natDegree = 1 := by
    have h := congrArg Polynomial.natDegree hQ
    rw [← C_1, natDegree_X_sub_C, Polynomial.natDegree_mul hmon.ne_zero hQ_monic.ne_zero] at h
    exact h.symm
  have hdeg_pos : 0 < (minCharPoly u).natDegree := by
    by_contra hle
    have hdeg0 : (minCharPoly u).natDegree = 0 := Nat.eq_zero_of_not_pos hle
    have hone : minCharPoly u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg0
    have h1_mem : (1 : ℚ[X]) ∈ annihilatorIdeal u := by
      rw [← hone, ← minCharPoly_dvd_iff_mem_annihilatorIdeal]
    rw [mem_annihilatorIdeal_iff, map_one, one_apply_eq_self] at h1_mem
    exact one_ne_zero (congrFun h1_mem 0)
  have hQ_deg : Q.natDegree = 0 := by omega
  have hQ_one : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg
  have hmin : minCharPoly u = X - 1 := by rw [hQ, hQ_one, mul_one]
  have hord : (minRecurrence u).order = 1 := by
    rw [minRecurrence_order, hmin, ← C_1, natDegree_X_sub_C]
  exact ⟨hsol, hmin, hord, by rw [hord]; decide⟩

/-- Non-tautology witness on `ℚ`: the indicator sequence of powers of `2` in `ℚ` is not C-finite,
so its minimal characteristic polynomial vanishes (`minCharPoly u = 0`). -/
example : ∃ u : ℕ → ℚ, ¬ IsCFinite u ∧ minCharPoly u = 0 := by
  classical
  let u : ℕ → ℚ := fun n ↦ if ∃ k : ℕ, n = 2 ^ k then 1 else 0
  have hnot : ¬ IsCFinite u := by
    rw [isCFinite_iff]
    rintro ⟨E, hu⟩
    set d := E.order
    have hd : d < 2 ^ (d + 1) :=
      (Nat.lt_pow_self (by omega)).trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
    have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
    set n := 2 ^ (d + 2) - d
    have hnd : n + d = 2 ^ (d + 2) := Nat.sub_add_cancel (by omega)
    have hun : u (n + d) = 1 := by
      rw [hnd]
      exact ite_eq_left ⟨d + 2, rfl⟩
    have hui (i : Fin d) : u (n + i) = 0 := by
      have hi : (i : ℕ) < d := i.isLt
      have hlo : 2 ^ (d + 1) < n + i := by omega
      have hhi : n + i < 2 ^ (d + 2) := by omega
      refine ite_eq_right ?_
      rintro ⟨k, hk⟩
      rcases le_or_gt k (d + 1) with hk_le | hk_gt
      · have hk_pow : 2 ^ k ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) hk_le
        omega
      · have hk_pow : 2 ^ (d + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_gt
        omega
    have hrec := hu n
    rw [hun, Finset.sum_eq_zero (fun i _ ↦ by rw [hui i, mul_zero])] at hrec
    exact one_ne_zero hrec
  exact ⟨u, hnot, (minCharPoly_eq_zero_iff u).mpr hnot⟩

end LinearRecurrence
