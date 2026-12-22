module

public import TauCeti.Algebra.LinearRecurrence.ClosedForm

/-!
# Basic Theory of Linear Recurrences

This module develops foundational structural properties of homogeneous linear recurrences over
commutative semirings, commutative rings, and characteristic-zero fields, extending
`Mathlib.Algebra.LinearRecurrence` and `TauCeti.Algebra.LinearRecurrence.ClosedForm`.

We establish shift invariance and finite generation of the solution submodule, functorial
pushforward of linear recurrences along ring homomorphisms, the inverse correspondence between
linear recurrences and monic characteristic polynomials, inclusion of solution spaces under
characteristic-polynomial divisibility, reduction of zero characteristic roots by sequence
shifting, the general exponential-polynomial closed form without the nonzero constant-term
hypothesis, and the C-finite sequence predicate with concrete witnesses over `ℤ`.

## Main declarations

* `LinearRecurrence.IsSolution.shift`, `LinearRecurrence.shift_mem_solSpace`: shift invariance of
  solutions and the solution submodule.
* `LinearRecurrence.toInit_apply`, `LinearRecurrence.toInit_symm_apply_coe`: evaluation simp API
  for `LinearRecurrence.toInit`.
* `LinearRecurrence.solSpace_fg`: finite generation of the solution submodule over any commutative
  semiring.
* `LinearRecurrence.map_id`, `LinearRecurrence.map_comp`: functoriality of `LinearRecurrence.map`
  along ring homomorphisms.
* `LinearRecurrence.charPoly_order_zero`, `LinearRecurrence.charPoly_coeff_of_lt`,
  `LinearRecurrence.charPoly_coeff_zero_of_order_pos`: degree-zero and coefficient formulas for
  the characteristic polynomial.
* `LinearRecurrence.ofMonic`, `LinearRecurrence.charPoly_ofMonic`,
  `LinearRecurrence.ofMonic_charPoly`, `LinearRecurrence.isSolution_ofMonic_iff`: canonical
  linear recurrence associated to a monic polynomial.
* `LinearRecurrence.IsSolution.of_charPoly_dvd`, `LinearRecurrence.solSpace_le_of_charPoly_dvd`,
  `LinearRecurrence.solSpace_eq_of_charPoly_eq`: monotonicity of solution spaces under
  divisibility of characteristic polynomials.
* `LinearRecurrence.isSolution_iff_shift_of_charPoly_eq_X_pow_mul`: characterization of solutions
  when `X ^ k` factors out of the characteristic polynomial.
* `LinearRecurrence.IsCFinite`, `LinearRecurrence.isCFinite_iff`,
  `LinearRecurrence.exists_isCFinite_int`, `LinearRecurrence.exists_not_isCFinite_int`: predicate
  for C-finite sequences and nontrivial positive and negative witnesses on `ℤ`.
* `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero`:
  general closed form of solutions past the multiplicity of `0` as a characteristic root.

## Source correspondence

* `def:monic-recurrence`: `LinearRecurrence.ofMonic`, `LinearRecurrence.charPoly_ofMonic`,
  `LinearRecurrence.ofMonic_charPoly`
* `lem:shift-invariance`: `LinearRecurrence.IsSolution.shift`,
  `LinearRecurrence.shift_mem_solSpace`, `LinearRecurrence.solSpace_fg`
* `prop:charpoly-divisibility`: `LinearRecurrence.IsSolution.of_charPoly_dvd`,
  `LinearRecurrence.solSpace_le_of_charPoly_dvd`, `LinearRecurrence.map_id`,
  `LinearRecurrence.map_comp`
* `prop:zero-root-shift`: `LinearRecurrence.isSolution_iff_shift_of_charPoly_eq_X_pow_mul`
* `thm:general-closed-form`:
  `LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero`
* `def:c-finite-sequence`: `LinearRecurrence.IsCFinite`, `LinearRecurrence.isCFinite_iff`

## References

* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

namespace LinearRecurrence

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Shifting a solution of a linear recurrence `E` by `k` steps produces another solution of `E`. -/
theorem IsSolution.shift {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u) (k : ℕ) :
    E.IsSolution (fun n ↦ u (n + k)) :=
  fun n ↦ by simpa only [add_right_comm _ _ k] using hu (n + k)

/-- The solution submodule `E.solSpace` is invariant under shifting sequences by `k` steps. -/
theorem shift_mem_solSpace {E : LinearRecurrence R} {u : ℕ → R} (hu : u ∈ E.solSpace) (k : ℕ) :
    (fun n ↦ u (n + k)) ∈ E.solSpace :=
  (E.is_sol_iff_mem_solSpace _).mp <| ((E.is_sol_iff_mem_solSpace u).mpr hu).shift k

/-- Evaluating `E.toInit u` at `i : Fin E.order` returns the `i`-th term of `u`. -/
@[simp, grind =]
theorem toInit_apply (E : LinearRecurrence R) (u : E.solSpace) (i : Fin E.order) :
    E.toInit u i = u.val i :=
  rfl

/-- The underlying sequence of `E.toInit.symm init` is `E.mkSol init`. -/
@[simp, grind =]
theorem toInit_symm_apply_coe (E : LinearRecurrence R) (init : Fin E.order → R) :
    (E.toInit.symm init : ℕ → R) = E.mkSol init :=
  rfl

/-- The solution submodule `E.solSpace` of a linear recurrence over a commutative semiring is
finitely generated. -/
theorem solSpace_fg (E : LinearRecurrence R) : E.solSpace.FG := by
  have : Module.Finite R E.solSpace := Module.Finite.of_basis E.basis
  exact Submodule.FG.of_finite

/-- Pushing a linear recurrence forward along the identity ring homomorphism is the identity. -/
@[simp]
theorem map_id (E : LinearRecurrence R) : E.map (RingHom.id R) = E := by
  rcases E with ⟨d, c⟩
  rw [map_mk]
  rfl

/-- Functoriality of `LinearRecurrence.map` with respect to composition of ring homomorphisms. -/
theorem map_comp {S T : Type*} [CommSemiring S] [CommSemiring T] (g : S →+* T) (f : R →+* S)
    (E : LinearRecurrence R) :
    (E.map f).map g = E.map (g.comp f) := by
  rcases E with ⟨d, c⟩
  rw [map_mk, map_mk, map_mk]
  rfl

/-- A sequence `u : ℕ → R` is C-finite (constant-recursive) if it satisfies some homogeneous
linear recurrence over `R`. -/
def IsCFinite (u : ℕ → R) : Prop :=
  ∃ E : LinearRecurrence R, E.IsSolution u

/-- Defining characterization of `LinearRecurrence.IsCFinite`. -/
@[simp, grind =]
theorem isCFinite_iff (u : ℕ → R) :
    IsCFinite u ↔ ∃ E : LinearRecurrence R, E.IsSolution u :=
  Iff.rfl

/-- Every solution of a linear recurrence `E` is C-finite. -/
theorem IsSolution.isCFinite {E : LinearRecurrence R} {u : ℕ → R} (hu : E.IsSolution u) :
    IsCFinite u :=
  ⟨E, hu⟩

/-- Shifting a C-finite sequence by `k` steps preserves C-finiteness. -/
theorem IsCFinite.shift {u : ℕ → R} (hu : IsCFinite u) (k : ℕ) :
    IsCFinite (fun n ↦ u (n + k)) := by
  obtain ⟨E, hE⟩ := hu
  exact (hE.shift k).isCFinite

/-- Pushing a C-finite sequence forward along a ring homomorphism preserves C-finiteness. -/
theorem IsCFinite.map {S : Type*} [CommSemiring S] (f : R →+* S) {u : ℕ → R} (hu : IsCFinite u) :
    IsCFinite (f ∘ u) := by
  obtain ⟨E, hE⟩ := hu
  exact (hE.map f).isCFinite

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Every order-zero linear recurrence has characteristic polynomial `1`. -/
@[simp]
theorem charPoly_order_zero (c : Fin 0 → R) :
    (⟨0, c⟩ : LinearRecurrence R).charPoly = 1 := by
  simp [charPoly]

/-- For `k < E.order`, the degree-`k` coefficient of `E.charPoly` is `-E.coeffs ⟨k, hk⟩`. -/
theorem charPoly_coeff_of_lt {E : LinearRecurrence R} {k : ℕ} (hk : k < E.order) :
    E.charPoly.coeff k = -E.coeffs ⟨k, hk⟩ := by
  rw [charPoly, coeff_sub, coeff_monomial, Finsupp.single_apply, ite_eq_right hk.ne, zero_sub,
    finsetSum_coeff]
  have hsum : ∑ i : Fin E.order, (monomial (i : ℕ) (E.coeffs i)).coeff k = E.coeffs ⟨k, hk⟩ := by
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hne
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      exact fun hval ↦ hne (Fin.ext hval.symm)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum]

/-- When `E` has positive order, the constant term of `E.charPoly` is `-E.coeffs ⟨0, h⟩`. -/
theorem charPoly_coeff_zero_of_order_pos {E : LinearRecurrence R} (h : 0 < E.order) :
    E.charPoly.coeff 0 = -E.coeffs ⟨0, h⟩ :=
  charPoly_coeff_of_lt h

/-- The linear recurrence of order `P.natDegree` associated to a polynomial `P : R[X]`, with
coefficients `-P.coeff i` for `i < P.natDegree`. When `P` is monic, its characteristic polynomial
is `P`. -/
@[expose]
noncomputable def ofMonic (P : R[X]) : LinearRecurrence R :=
  ⟨P.natDegree, fun i ↦ -P.coeff i⟩

/-- Explicit constructor formula for `LinearRecurrence.ofMonic`. -/
theorem ofMonic_def (P : R[X]) :
    ofMonic P = ⟨P.natDegree, fun i ↦ -P.coeff i⟩ :=
  rfl

/-- The order of `ofMonic P` equals `P.natDegree`. -/
@[simp, grind =]
theorem ofMonic_order (P : R[X]) :
    (ofMonic P).order = P.natDegree :=
  rfl

/-- The `i`-th recurrence coefficient of `ofMonic P` is `-P.coeff i`. -/
@[simp, grind =]
theorem ofMonic_coeffs (P : R[X]) (i : Fin (ofMonic P).order) :
    (ofMonic P).coeffs i = -P.coeff i :=
  rfl

/-- For every monic polynomial `P` over a commutative ring, the characteristic polynomial of
`ofMonic P` equals `P`. -/
@[simp]
theorem charPoly_ofMonic {P : R[X]} (hP : P.Monic) :
    (ofMonic P).charPoly = P := by
  ext k
  rcases lt_trichotomy k P.natDegree with hk | rfl | hk
  · have hk' : k < (ofMonic P).order := (ofMonic_order P).symm ▸ hk
    rw [charPoly_coeff_of_lt hk', ofMonic_coeffs, neg_neg]
  · change ((monomial P.natDegree 1 : R[X]) -
        ∑ i : Fin P.natDegree, monomial (i : ℕ) (-P.coeff i)).coeff P.natDegree =
      P.coeff P.natDegree
    rw [coeff_sub, coeff_monomial, Finsupp.single_eq_same, finsetSum_coeff, hP.coeff_natDegree,
      sub_eq_self]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right i.isLt.ne']
  · rw [coeff_eq_zero_of_natDegree_lt hk]
    change ((monomial P.natDegree 1 : R[X]) -
        ∑ i : Fin P.natDegree, monomial (i : ℕ) (-P.coeff i)).coeff k = 0
    rw [coeff_sub, coeff_monomial, Finsupp.single_apply, ite_eq_right hk.ne', zero_sub,
      finsetSum_coeff, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (i.isLt.trans hk).ne']

/-- Over a nontrivial commutative ring, `ofMonic` is a left inverse to `charPoly`. -/
@[simp]
theorem ofMonic_charPoly [Nontrivial R] (E : LinearRecurrence R) :
    ofMonic E.charPoly = E := by
  suffices ∀ P : R[X], P.natDegree = E.order →
      (∀ i : Fin E.order, -P.coeff i = E.coeffs i) → ofMonic P = E from
    this E.charPoly (natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order) fun i ↦ by
      rw [charPoly_coeff_of_lt i.isLt, neg_neg]
  rcases E with ⟨d, c⟩
  rintro P rfl hcoeff
  rw [ofMonic_def]
  congr
  funext i
  exact hcoeff i

/-- A sequence `u` solves `ofMonic P` for a monic polynomial `P` if and only if `P` evaluated at
the forward shift operator annihilates `u`. -/
theorem isSolution_ofMonic_iff {P : R[X]} (hP : P.Monic) {u : ℕ → R} :
    (ofMonic P).IsSolution u ↔ Polynomial.aeval (LinearMap.funLeft R R Nat.succ) P u = 0 := by
  rw [(ofMonic P).isSolution_iff_aeval_charPoly_apply, charPoly_ofMonic hP]

/-- If `E₁.charPoly` divides `E₂.charPoly`, then every solution of `E₁` is also a solution of
`E₂`. -/
theorem IsSolution.of_charPoly_dvd {E₁ E₂ : LinearRecurrence R}
    (hdvd : E₁.charPoly ∣ E₂.charPoly) {u : ℕ → R} (hu : E₁.IsSolution u) :
    E₂.IsSolution u := by
  obtain ⟨q, hq⟩ := hdvd
  rw [E₂.isSolution_iff_aeval_charPoly_apply, hq, mul_comm, map_mul, mul_apply_eq_comp,
    (E₁.isSolution_iff_aeval_charPoly_apply).mp hu, map_zero]

/-- Divisibility of characteristic polynomials induces inclusion of solution submodules. -/
theorem solSpace_le_of_charPoly_dvd {E₁ E₂ : LinearRecurrence R}
    (hdvd : E₁.charPoly ∣ E₂.charPoly) :
    E₁.solSpace ≤ E₂.solSpace :=
  fun u hu ↦ (E₂.is_sol_iff_mem_solSpace u).mp <|
    ((E₁.is_sol_iff_mem_solSpace u).mpr hu).of_charPoly_dvd hdvd

/-- Linear recurrences with equal characteristic polynomials have identical solution submodules. -/
theorem solSpace_eq_of_charPoly_eq {E₁ E₂ : LinearRecurrence R}
    (h : E₁.charPoly = E₂.charPoly) :
    E₁.solSpace = E₂.solSpace :=
  le_antisymm (solSpace_le_of_charPoly_dvd h.dvd) (solSpace_le_of_charPoly_dvd h.symm.dvd)

/-- Iterating the forward shift endomorphism `k` times translates indices by `k`. -/
@[simp]
theorem funLeft_succ_pow_apply (k : ℕ) (u : ℕ → R) :
    ((LinearMap.funLeft R R Nat.succ) ^ k) u = fun n ↦ u (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext n
    rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih]
    exact congrArg u (Nat.succ_add n k)

/-- If `E.charPoly = X ^ k * g` with `g` monic, then `u` solves `E` if and only if the `k`-shifted
sequence `n ↦ u (n + k)` solves `ofMonic g`. -/
theorem isSolution_iff_shift_of_charPoly_eq_X_pow_mul {E : LinearRecurrence R} {k : ℕ} {g : R[X]}
    (hg : g.Monic) (hchar : E.charPoly = X ^ k * g) {u : ℕ → R} :
    E.IsSolution u ↔ (ofMonic g).IsSolution (fun n ↦ u (n + k)) := by
  rw [E.isSolution_iff_aeval_charPoly_apply, isSolution_ofMonic_iff hg, hchar, mul_comm, map_mul,
    mul_apply_eq_comp, map_pow, aeval_X, funLeft_succ_pow_apply]

end CommRing

section Witnesses

/-- Non-vacuity witness: there exists a nonzero C-finite integer sequence. -/
theorem exists_isCFinite_int : ∃ u : ℕ → ℤ, IsCFinite u ∧ u ≠ 0 := by
  refine ⟨fun _ ↦ 1, ⟨⟨1, ![1]⟩, fun n ↦ ?_⟩, ?_⟩
  · simp
  · intro h
    have h0 : (1 : ℤ) = 0 := congrFun h 0
    exact one_ne_zero h0

/-- Non-tautology witness: there exists an integer sequence that is not C-finite (the indicator
sequence of powers of `2`, whose gaps between `1`s exceed any fixed recurrence order). -/
theorem exists_not_isCFinite_int : ∃ u : ℕ → ℤ, ¬ IsCFinite u := by
  classical
  let u : ℕ → ℤ := fun n ↦ if ∃ k : ℕ, n = 2 ^ k then 1 else 0
  refine ⟨u, ?_⟩
  rintro ⟨E, hu⟩
  set d := E.order
  have hd : d < 2 ^ (d + 1) := by
    calc d < 2 ^ d := Nat.lt_pow_self (by omega)
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
  have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
  set n := 2 ^ (d + 2) - d
  have hnd : n + d = 2 ^ (d + 2) := Nat.sub_add_cancel (by omega)
  have hun : u (n + d) = 1 := by
    simp only [u, hnd]
    exact ite_eq_left ⟨d + 2, rfl⟩
  have hui (i : Fin d) : u (n + i) = 0 := by
    have hi : (i : ℕ) < d := i.isLt
    have hlo : 2 ^ (d + 1) < n + i := by omega
    have hhi : n + i < 2 ^ (d + 2) := by omega
    simp only [u]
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

end Witnesses

section Field

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- **General closed form of a linear recurrence.** Over a characteristic-zero field `K`, if
`E.charPoly` splits, then a sequence `u : ℕ → K` solves `E` if and only if there exist polynomials
`P θ` for the nonzero characteristic roots `θ` with `(P θ).degree < E.charPoly.rootMultiplicity θ`
such that `u n = ∑ θ ∈ E.charPoly.roots.toFinset.erase 0, (P θ).eval (n : K) * θ ^ n` for all
`n ≥ E.charPoly.rootMultiplicity 0`. No hypothesis on `E.charPoly.coeff 0` is required. -/
theorem isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
    (E : LinearRecurrence K) (hsplit : E.charPoly.Splits) {u : ℕ → K} :
    E.IsSolution u ↔ ∃ P : K → K[X],
      (∀ θ ∈ E.charPoly.roots, θ ≠ 0 → (P θ).degree < E.charPoly.rootMultiplicity θ) ∧
        ∀ n : ℕ, E.charPoly.rootMultiplicity 0 ≤ n →
          u n = ∑ θ ∈ E.charPoly.roots.toFinset.erase 0, (P θ).eval (n : K) * θ ^ n := by
  set k := E.charPoly.rootMultiplicity 0
  have hE0 : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
  obtain ⟨g, hchar, hndvd⟩ := E.charPoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hE0 0
  simp only [map_zero, sub_zero] at hchar hndvd
  have hg_monic : g.Monic := by
    have hprod : (X ^ k * g).Monic := hchar ▸ E.charPoly_monic
    exact (monic_X_pow k).of_mul_monic_left hprod
  have hg0 : g.coeff 0 ≠ 0 := fun h0 ↦ hndvd (X_dvd_iff.mpr h0)
  have hmult_eq {θ : K} (hθ0 : θ ≠ 0) :
      g.rootMultiplicity θ = E.charPoly.rootMultiplicity θ := by
    have hX0 : (X ^ k : K[X]).rootMultiplicity θ = 0 :=
      rootMultiplicity_eq_zero fun hroot ↦ pow_ne_zero k hθ0 (by simpa using hroot)
    rw [hchar, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k X_ne_zero) hg_monic.ne_zero),
      hX0, zero_add]
  have hroots_eq : g.roots.toFinset = E.charPoly.roots.toFinset.erase 0 := by
    ext θ
    simp only [Multiset.mem_toFinset, mem_erase, ne_eq, mem_roots hg_monic.ne_zero,
      mem_roots hE0]
    constructor
    · intro hroot
      have hθ0 : θ ≠ 0 := by
        rintro rfl
        exact hg0 (coeff_zero_eq_eval_zero g ▸ hroot)
      refine ⟨hθ0, ?_⟩
      rw [IsRoot.def, hchar, eval_mul, hroot.eq_zero, mul_zero]
    · rintro ⟨hθ0, hroot⟩
      rw [IsRoot.def, hchar, eval_mul, eval_pow, eval_X] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (pow_ne_zero k hθ0)
  constructor
  · intro hu
    have hshift : (ofMonic g).IsSolution (fun m ↦ u (m + k)) :=
      (isSolution_iff_shift_of_charPoly_eq_X_pow_mul hg_monic hchar).mp hu
    have hg_split : (ofMonic g).charPoly.Splits := by
      rw [charPoly_ofMonic hg_monic]
      exact hsplit.of_dvd hE0 ⟨X ^ k, by rw [hchar, mul_comm]⟩
    have hg_c0 : (ofMonic g).charPoly.coeff 0 ≠ 0 := by
      rwa [charPoly_ofMonic hg_monic]
    obtain ⟨Q, hQdeg, hQeq⟩ := (ofMonic g).exists_eq_sum_eval_mul_pow hg_split hg_c0 hshift
    simp only [charPoly_ofMonic hg_monic] at hQdeg hQeq
    refine ⟨fun θ ↦ (θ ^ k)⁻¹ • taylor (-(k : K)) (Q θ), ?_, ?_⟩
    · intro θ hθ hθ0
      have hθg : θ ∈ g.roots := by
        rw [← Multiset.mem_toFinset, hroots_eq]
        exact mem_erase.mpr ⟨hθ0, Multiset.mem_toFinset.mpr hθ⟩
      rw [← hmult_eq hθ0]
      exact ((degree_smul_le _ _).trans_eq (degree_taylor (Q θ) (-(k : K)))).trans_lt (hQdeg θ hθg)
    · intro n hkn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, (Nat.sub_add_cancel hkn).symm⟩
      rw [hQeq m, hroots_eq]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      have hθ0 : θ ≠ 0 := (mem_erase.mp hθ).1
      simp only [smul_eq_C_mul, eval_mul, eval_C, taylor_apply, eval_comp, eval_add, eval_X,
        Nat.cast_add, add_neg_cancel_right, pow_add]
      calc (Q θ).eval (m : K) * θ ^ m
          = (Q θ).eval (m : K) * θ ^ m * ((θ ^ k)⁻¹ * θ ^ k) := by
            rw [inv_mul_cancel₀ (pow_ne_zero k hθ0), mul_one]
        _ = (θ ^ k)⁻¹ * (Q θ).eval (m : K) * (θ ^ m * θ ^ k) := by ring
  · rintro ⟨P, hPdeg, hPeq⟩
    let v : ℕ → K := fun n ↦
      ∑ θ ∈ E.charPoly.roots.toFinset.erase 0, (P θ).eval (n : K) * θ ^ n
    have hv_sol : E.IsSolution v := by
      have hv_sum : v = ∑ θ ∈ E.charPoly.roots.toFinset.erase 0,
          fun n : ℕ ↦ (P θ).eval (n : K) * θ ^ n := by
        ext n
        simp [v, Finset.sum_apply]
      rw [E.is_sol_iff_mem_solSpace, hv_sum]
      refine Submodule.sum_mem _ fun θ hθ ↦ ?_
      obtain ⟨hθ0, hθr⟩ := mem_erase.mp hθ
      exact E.isSolution_eval_mul_pow (hPdeg θ (Multiset.mem_toFinset.mp hθr) hθ0)
    have hv_shift : (ofMonic g).IsSolution (fun m ↦ v (m + k)) :=
      (isSolution_iff_shift_of_charPoly_eq_X_pow_mul hg_monic hchar).mp hv_sol
    have huv_shift : (fun m ↦ u (m + k)) = (fun m ↦ v (m + k)) := by
      ext m
      exact hPeq (m + k) (Nat.le_add_left k m)
    exact (isSolution_iff_shift_of_charPoly_eq_X_pow_mul hg_monic hchar).mpr (huv_shift ▸ hv_shift)

end Field

end LinearRecurrence
