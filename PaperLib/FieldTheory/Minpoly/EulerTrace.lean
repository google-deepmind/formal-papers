module

public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands

/-!
# Euler's Trace Identities, Quotient-Polynomial Bases, and Monogenic Complementary Modules

For a commutative ring `R`, a commutative `R`-algebra `S`, and an integral element `x : S`, Mathlib
defines the quotient polynomial `minpolyDiv R x : S[X]` obtained by dividing `(minpoly R x).map
(algebraMap R S)` by `X - C x`. We construct `PowerBasis.minpolyDivBasis` directly from the
coefficients of `minpolyDiv R pb.gen` without any separability or domain hypothesis on `R` or `S`,
relate it over separable field extensions to `pb.basis.traceDual`, deduce Euler's Kronecker-delta
trace identities, polynomial subleading-coefficient extraction, boundary degree-`n` trace formulas,
and Lagrange trace expansions (for `PowerBasis K L`, primitive elements, and simple extensions
`K⟮α⟯`), together with Dedekind's three-way characterization of the complementary module of any
monogenic subalgebra `A[α]` over an integrally closed domain `A`.

## Main declarations

- **Quotient-polynomial bases**: `PowerBasis.minpolyDivBasis`, `PowerBasis.minpolyDivBasis_def`,
  `PowerBasis.minpolyDivBasis_apply`, `PowerBasis.coe_minpolyDivBasis`,
  `PowerBasis.span_coeff_minpolyDiv_fin`, `PowerBasis.linearIndependent_coeff_minpolyDiv`,
  `PowerBasis.traceDual_basis_eq_smul_minpolyDivBasis`,
  `PowerBasis.minpolyDivBasis_eq_smul_traceDual`,
  `PowerBasis.trace_minpolyDivBasis_mul_pow_div_derivative_minpoly`.
- **Euler's trace formulas**: `IsSeparable.aeval_derivative_minpoly_ne_zero`,
  `PowerBasis.trace_gen_pow_div_derivative_minpoly`,
  `PowerBasis.trace_gen_pow_div_derivative_minpoly_eq_zero`,
  `PowerBasis.trace_gen_pow_sub_one_div_derivative_minpoly`,
  `PowerBasis.trace_inv_derivative_minpoly`, `PowerBasis.trace_aeval_div_derivative_minpoly`,
  `PowerBasis.trace_gen_pow_dim_div_derivative_minpoly_eq_neg_nextCoeff`,
  `PowerBasis.trace_gen_pow_dim_div_derivative_minpoly`,
  `IntermediateField.AdjoinSimple.trace_gen_pow_div_derivative_minpoly`,
  `IntermediateField.AdjoinSimple.trace_aeval_div_derivative_minpoly`,
  `IntermediateField.AdjoinSimple.trace_gen_pow_natDegree_div_derivative_minpoly_eq_neg_nextCoeff`,
  `IntermediateField.AdjoinSimple.trace_gen_pow_natDegree_div_derivative_minpoly`,
  `Algebra.trace_pow_div_derivative_minpoly`, `Algebra.trace_pow_div_derivative_minpoly_eq_zero`,
  `Algebra.trace_pow_finrank_sub_one_div_derivative_minpoly`,
  `Algebra.trace_inv_derivative_minpoly`, `Algebra.trace_aeval_div_derivative_minpoly`,
  `Algebra.trace_pow_finrank_div_derivative_minpoly_eq_neg_nextCoeff`,
  `Algebra.trace_pow_finrank_div_derivative_minpoly`.
- **Lagrange trace expansions**: `PowerBasis.eq_sum_trace_mul_coeff_minpolyDiv_smul_pow`,
  `PowerBasis.eq_sum_trace_mul_pow_smul_coeff_minpolyDiv`,
  `Algebra.eq_sum_trace_mul_coeff_minpolyDiv_smul_pow`,
  `Algebra.eq_sum_trace_mul_pow_smul_coeff_minpolyDiv`,
  `Algebra.aeval_derivative_minpoly_mul_eq_sum_trace_smul_coeff_minpolyDiv`.
- **Monogenic complementary modules & witnesses**: `Algebra.mem_traceDual_adjoin_singleton_tfae`,
  `Algebra.forall_trace_mul_mem_range_iff_forall_lt_natDegree`,
  `Algebra.forall_trace_mul_mem_range_iff_aeval_derivative_minpoly_mul_mem_adjoin`,
  `Algebra.forall_lt_trace_mul_mem_range_iff_aeval_derivative_minpoly_mul_mem_adjoin`,
  `Algebra.mem_dualSubmodule_adjoin_singleton_iff`,
  `Algebra.dualSubmodule_adjoin_singleton_eq_inv_derivative_minpoly_smul`,
  `Algebra.dualSubmodule_adjoin_singleton_eq_map_mulLeft_inv_derivative_minpoly`,
  `Algebra.euler_trace_and_complementary_module_quad_rat_witness`.

## References

* Vito Napolitano, Olga Polverino, Paolo Santonastaso, Ferdinando Zullo, *Classifications and
  constructions of minimum size linear sets*, arXiv:2201.02003 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Polynomial Module Algebra IntermediateField
open scoped Pointwise

/-! ### Nonvanishing of minimal-polynomial derivatives and quotient-polynomial bases -/

section DerivativeNeZero

variable {K A : Type*} [Field K] [Ring A] [Nontrivial A] [Algebra K A]

/-- For a separable element `α` of a nontrivial (possibly noncommutative) ring `A` over a field
`K`, the formal derivative of `minpoly K α` does not vanish at `α`. -/
theorem IsSeparable.aeval_derivative_minpoly_ne_zero {α : A} (hα : IsSeparable K α) :
    aeval α (derivative (minpoly K α)) ≠ 0 := by
  intro hd
  obtain ⟨a, b, hab⟩ := hα
  have he := congr_arg (aeval α) hab
  simp only [map_add, map_mul, minpoly.aeval, hd, mul_zero, add_zero, map_one, zero_ne_one] at he

end DerivativeNeZero

namespace PowerBasis

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (pb : PowerBasis R S)

/-- For any power basis `pb` of a commutative `R`-algebra `S`, the first `pb.dim` coefficients of
the quotient polynomial `minpolyDiv R pb.gen` span `S` as an `R`-module. -/
theorem span_coeff_minpolyDiv_fin :
    Submodule.span R (Set.range fun i : Fin pb.dim ↦ (minpolyDiv R pb.gen).coeff i) = ⊤ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : Nontrivial R := (algebraMap R S).domain_nontrivial
  rw [← Algebra.top_toSubmodule, ← pb.adjoin_gen_eq_top,
    ← span_coeff_minpolyDiv pb.isIntegral_gen]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i < pb.dim
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · have hdeg := natDegree_minpolyDiv_succ pb.isIntegral_gen
      rw [pb.natDegree_minpoly] at hdeg
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact zero_mem _

/-- For any power basis `pb` of a commutative `R`-algebra `S`, the first `pb.dim` coefficients of
`minpolyDiv R pb.gen` are `R`-linearly independent in `S`. -/
theorem linearIndependent_coeff_minpolyDiv :
    LinearIndependent R (fun i : Fin pb.dim ↦ (minpolyDiv R pb.gen).coeff i) := by
  let T : S →ₗ[R] S := pb.basis.constr R fun i : Fin pb.dim ↦ (minpolyDiv R pb.gen).coeff i
  have hrange : LinearMap.range T = ⊤ := by
    rw [Basis.constr_range, pb.span_coeff_minpolyDiv_fin]
  have : Module.Finite R S := pb.finite
  have hinj : Function.Injective T :=
    OrzechProperty.injective_of_surjective_endomorphism T (LinearMap.range_eq_top.mp hrange)
  have hli := pb.basis.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr hinj)
  have hcomp : T ∘ pb.basis = fun i : Fin pb.dim ↦ (minpolyDiv R pb.gen).coeff i := by
    ext i
    exact pb.basis.constr_basis R _ i
  rwa [hcomp] at hli

/-- The explicit `R`-basis of `S` formed by the coefficients `(minpolyDiv R pb.gen).coeff i`
(`i : Fin pb.dim`) of the quotient polynomial `minpoly R pb.gen / (X - pb.gen)`, valid for any
power basis over an arbitrary commutative ring without separability assumptions. -/
noncomputable def minpolyDivBasis : Basis (Fin pb.dim) R S :=
  Basis.mk pb.linearIndependent_coeff_minpolyDiv pb.span_coeff_minpolyDiv_fin.ge

/-- Explicit `Basis.mk` presentation of `PowerBasis.minpolyDivBasis`. -/
theorem minpolyDivBasis_def :
    pb.minpolyDivBasis =
      Basis.mk pb.linearIndependent_coeff_minpolyDiv pb.span_coeff_minpolyDiv_fin.ge := by
  rw [minpolyDivBasis]

/-- Evaluating `pb.minpolyDivBasis` at `i : Fin pb.dim` yields `(minpolyDiv R pb.gen).coeff i`. -/
@[simp, grind =]
theorem minpolyDivBasis_apply (i : Fin pb.dim) :
    pb.minpolyDivBasis i = (minpolyDiv R pb.gen).coeff i :=
  Basis.mk_apply _ _ i

/-- Coercion of `pb.minpolyDivBasis` evaluates `(minpolyDiv R pb.gen).coeff`. -/
theorem coe_minpolyDivBasis :
    ⇑pb.minpolyDivBasis = fun i : Fin pb.dim ↦ (minpolyDiv R pb.gen).coeff i :=
  funext pb.minpolyDivBasis_apply

end CommRing

/-! ### Euler's trace formulas and Lagrange expansions for a `PowerBasis` -/

section Field

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L]
  (pb : PowerBasis K L)

/-- In a finite separable field extension with power basis `pb`, each vector of the trace-dual
basis `pb.basis.traceDual` equals the corresponding vector of `pb.minpolyDivBasis` divided by
`aeval pb.gen (derivative (minpoly K pb.gen))`. -/
theorem traceDual_basis_eq_smul_minpolyDivBasis [FiniteDimensional K L] (i : Fin pb.dim) :
    pb.basis.traceDual i =
      (aeval pb.gen (derivative (minpoly K pb.gen)))⁻¹ * pb.minpolyDivBasis i := by
  rw [Basis.traceDual_powerBasis_eq, minpolyDivBasis_apply, div_eq_inv_mul]

/-- In a finite separable field extension with power basis `pb`, each coefficient
`pb.minpolyDivBasis i` equals `aeval pb.gen (derivative (minpoly K pb.gen))` times
`pb.basis.traceDual i`. -/
theorem minpolyDivBasis_eq_smul_traceDual [FiniteDimensional K L] (i : Fin pb.dim) :
    pb.minpolyDivBasis i =
      aeval pb.gen (derivative (minpoly K pb.gen)) * pb.basis.traceDual i := by
  have hne : aeval pb.gen (derivative (minpoly K pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K pb.gen).aeval_derivative_minpoly_ne_zero
  rw [Basis.traceDual_powerBasis_eq, minpolyDivBasis_apply, mul_div_cancel₀ _ hne]

/-- Orthogonality of `pb.minpolyDivBasis` and powers of `pb.gen` under the trace pairing divided by
`aeval pb.gen (derivative (minpoly K pb.gen))`. -/
theorem trace_minpolyDivBasis_mul_pow_div_derivative_minpoly (i j : Fin pb.dim) :
    Algebra.trace K L
      (pb.minpolyDivBasis i * pb.gen ^ (j : ℕ) /
        aeval pb.gen (derivative (minpoly K pb.gen))) =
      if j = i then 1 else 0 := by
  have : FiniteDimensional K L := pb.finite
  have hdual := pb.basis.traceDual_eq_iff.mp rfl i j
  rw [Basis.traceDual_powerBasis_eq, pb.basis_eq_pow, traceForm_apply, div_mul_eq_mul_div,
    ← minpolyDivBasis_apply] at hdual
  exact hdual

/-- **Euler's Kronecker-delta trace formula** for a power basis `pb : PowerBasis K L` of a
separable field extension: for `r < pb.dim`, the trace of
`pb.gen ^ r / aeval pb.gen (derivative (minpoly K pb.gen))` equals `1` if `r = pb.dim - 1` and `0`
otherwise. -/
theorem trace_gen_pow_div_derivative_minpoly {r : ℕ} (hr : r < pb.dim) :
    Algebra.trace K L (pb.gen ^ r / aeval pb.gen (derivative (minpoly K pb.gen))) =
      if r = pb.dim - 1 then 1 else 0 := by
  have hpos : 0 < pb.dim := pb.dim_pos
  let i : Fin pb.dim := ⟨pb.dim - 1, Nat.sub_lt hpos Nat.one_pos⟩
  let j : Fin pb.dim := ⟨r, hr⟩
  have h := pb.trace_minpolyDivBasis_mul_pow_div_derivative_minpoly i j
  have hdeg : (minpolyDiv K pb.gen).natDegree = pb.dim - 1 := by
    have := natDegree_minpolyDiv_succ pb.isIntegral_gen
    rw [pb.natDegree_minpoly] at this
    omega
  have hcoeff : pb.minpolyDivBasis i = 1 := by
    rw [minpolyDivBasis_apply]
    change (minpolyDiv K pb.gen).coeff (pb.dim - 1) = 1
    rw [← hdeg]
    exact (minpolyDiv_monic pb.isIntegral_gen).leadingCoeff
  rw [hcoeff, one_mul] at h
  simpa [i, j, Fin.ext_iff] using h

/-- For `r + 1 < pb.dim`, Euler's trace `Tr_{L/K}(pb.gen ^ r / f'(pb.gen))` vanishes. -/
theorem trace_gen_pow_div_derivative_minpoly_eq_zero {r : ℕ} (hr : r + 1 < pb.dim) :
    Algebra.trace K L (pb.gen ^ r / aeval pb.gen (derivative (minpoly K pb.gen))) = 0 := by
  rw [pb.trace_gen_pow_div_derivative_minpoly (by omega), ite_eq_right_iff]
  omega

/-- At the subleading exponent `r = pb.dim - 1`, Euler's trace equals `1`. -/
theorem trace_gen_pow_sub_one_div_derivative_minpoly :
    Algebra.trace K L
      (pb.gen ^ (pb.dim - 1) / aeval pb.gen (derivative (minpoly K pb.gen))) = 1 := by
  have hpos : 0 < pb.dim := pb.dim_pos
  rw [pb.trace_gen_pow_div_derivative_minpoly (Nat.sub_lt hpos Nat.one_pos), ite_eq_left_iff]
  intro h
  exact absurd rfl h

/-- When `1 < pb.dim`, the reciprocal `f'(pb.gen)⁻¹` has trace zero. -/
theorem trace_inv_derivative_minpoly (hdim : 1 < pb.dim) :
    Algebra.trace K L (aeval pb.gen (derivative (minpoly K pb.gen)))⁻¹ = 0 := by
  simpa [pow_zero, one_div] using pb.trace_gen_pow_div_derivative_minpoly_eq_zero (r := 0) hdim

/-- **Euler's polynomial coefficient-extraction formula** for `pb : PowerBasis K L`: for every
polynomial `g : K[X]` with `g.natDegree < pb.dim` (including `g = 0`), the trace of
`aeval pb.gen g / aeval pb.gen (derivative (minpoly K pb.gen))` equals `g.coeff (pb.dim - 1)`. -/
theorem trace_aeval_div_derivative_minpoly {g : K[X]} (hg : g.natDegree < pb.dim) :
    Algebra.trace K L (aeval pb.gen g / aeval pb.gen (derivative (minpoly K pb.gen))) =
      g.coeff (pb.dim - 1) := by
  have hpos : 0 < pb.dim := pb.dim_pos
  rw [aeval_eq_sum_range' hg]
  simp_rw [div_eq_mul_inv, Finset.sum_mul, smul_mul_assoc, ← div_eq_mul_inv, map_sum, map_smul,
    smul_eq_mul]
  have hsum : ∑ i ∈ Finset.range pb.dim,
      g.coeff i * Algebra.trace K L (pb.gen ^ i / aeval pb.gen (derivative (minpoly K pb.gen))) =
      ∑ i ∈ Finset.range pb.dim, g.coeff i * (if i = pb.dim - 1 then 1 else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [pb.trace_gen_pow_div_derivative_minpoly (Finset.mem_range.mp hi)]
  rw [hsum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range, ite_eq_left_iff]
  intro h
  exact absurd (Nat.sub_lt hpos Nat.one_pos) h

/-- At the boundary exponent `r = pb.dim`, the trace of
`pb.gen ^ pb.dim / aeval pb.gen (derivative (minpoly K pb.gen))` equals
`-(minpoly K pb.gen).nextCoeff`. -/
theorem trace_gen_pow_dim_div_derivative_minpoly_eq_neg_nextCoeff :
    Algebra.trace K L (pb.gen ^ pb.dim / aeval pb.gen (derivative (minpoly K pb.gen))) =
      -(minpoly K pb.gen).nextCoeff := by
  have hpos : 0 < pb.dim := pb.dim_pos
  let h : K[X] := X ^ pb.dim - minpoly K pb.gen
  have hh_deg : h.natDegree < pb.dim := by
    by_cases hh0 : h = 0
    · simpa [hh0] using hpos
    · have hmonic : (minpoly K pb.gen).Monic := minpoly.monic pb.isIntegral_gen
      have hdeg_eq : (minpoly K pb.gen).natDegree = pb.dim := pb.natDegree_minpoly
      refine (natDegree_lt_iff_degree_lt hh0).mpr ?_
      rw [degree_lt_iff_coeff_zero]
      intro m hm
      have hm_nat : pb.dim ≤ m := by exact_mod_cast hm
      rw [coeff_sub]
      rcases eq_or_lt_of_le hm_nat with rfl | hgt
      · rw [coeff_X_pow_self, ← hdeg_eq, ← leadingCoeff, hmonic.leadingCoeff, sub_self]
      · rw [coeff_X_pow, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hgt.ne',
          coeff_eq_zero_of_natDegree_lt (hdeg_eq ▸ hgt), sub_zero]
  have hh_aeval : aeval pb.gen h = pb.gen ^ pb.dim := by
    simp [h, minpoly.aeval]
  rw [← hh_aeval, pb.trace_aeval_div_derivative_minpoly hh_deg]
  have hdeg_pos : 0 < (minpoly K pb.gen).natDegree := by simpa using hpos
  rw [nextCoeff_of_natDegree_pos hdeg_pos, pb.natDegree_minpoly]
  have hne : pb.dim - 1 ≠ pb.dim := by omega
  simp [h, coeff_X_pow, hne]

/-- At the boundary exponent `r = pb.dim`, the trace of
`pb.gen ^ pb.dim / aeval pb.gen (derivative (minpoly K pb.gen))` equals `Algebra.trace K L pb.gen`.
-/
theorem trace_gen_pow_dim_div_derivative_minpoly :
    Algebra.trace K L (pb.gen ^ pb.dim / aeval pb.gen (derivative (minpoly K pb.gen))) =
      Algebra.trace K L pb.gen := by
  rw [pb.trace_gen_pow_dim_div_derivative_minpoly_eq_neg_nextCoeff,
    pb.trace_gen_eq_nextCoeff_minpoly]

/-- **First Lagrange trace expansion** for `pb : PowerBasis K L`: every element `y : L` expands in
the power basis `(1, pb.gen, …, pb.gen ^ (pb.dim - 1))` with `i`-th coordinate
`Tr_{L/K}(y * (minpolyDiv K pb.gen).coeff i / f'(pb.gen))`. -/
theorem eq_sum_trace_mul_coeff_minpolyDiv_smul_pow (y : L) :
    y = ∑ i ∈ Finset.range pb.dim,
      Algebra.trace K L
        (y * (minpolyDiv K pb.gen).coeff i / aeval pb.gen (derivative (minpoly K pb.gen))) •
        pb.gen ^ i := by
  have : FiniteDimensional K L := pb.finite
  conv_lhs => rw [← pb.basis.sum_equivFun y]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pb.basis_eq_pow]
  congr 1
  have hinv : pb.basis.traceDual.traceDual = pb.basis := Basis.traceDual_involutive K L pb.basis
  have hrepr : pb.basis.repr y i = Algebra.traceForm K L y (pb.basis.traceDual i) := by
    conv_lhs => rw [← hinv]
    exact pb.basis.traceDual.traceDual_repr_apply y i
  rw [Basis.equivFun_apply, hrepr, traceForm_apply, Basis.traceDual_powerBasis_eq, mul_div_assoc]

/-- **Second Lagrange trace expansion** for `pb : PowerBasis K L`: every element `y : L` expands in
the trace-dual basis `((minpolyDiv K pb.gen).coeff i / f'(pb.gen))` with `i`-th coordinate
`Tr_{L/K}(y * pb.gen ^ i)`. -/
theorem eq_sum_trace_mul_pow_smul_coeff_minpolyDiv (y : L) :
    y = ∑ i ∈ Finset.range pb.dim,
      Algebra.trace K L (y * pb.gen ^ i) •
        ((minpolyDiv K pb.gen).coeff i / aeval pb.gen (derivative (minpoly K pb.gen))) := by
  have : FiniteDimensional K L := pb.finite
  conv_lhs => rw [← pb.basis.traceDual.sum_equivFun y]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Basis.equivFun_apply, Basis.traceDual_repr_apply, traceForm_apply, pb.basis_eq_pow,
    Basis.traceDual_powerBasis_eq]

end Field

end PowerBasis

/-! ### Intrinsic simple-extension Euler trace formulas on `K⟮α⟯` -/

namespace IntermediateField.AdjoinSimple

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Intrinsic Euler polynomial coefficient-extraction formula on `K⟮α⟯` for any separable
element `α : L` and any `g : K[X]` with `g.natDegree < (minpoly K α).natDegree`. -/
theorem trace_aeval_div_derivative_minpoly {α : L} (hα : IsSeparable K α)
    {g : K[X]} (hg : g.natDegree < (minpoly K α).natDegree) :
    Algebra.trace K K⟮α⟯
      (aeval (AdjoinSimple.gen K α) g /
        aeval (AdjoinSimple.gen K α) (derivative (minpoly K α))) =
      g.coeff ((minpoly K α).natDegree - 1) := by
  have : Algebra.IsSeparable K K⟮α⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hα
  let pb : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hα.isIntegral
  have h := pb.trace_aeval_div_derivative_minpoly
    (by rwa [IntermediateField.adjoin.powerBasis_dim])
  rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    IntermediateField.adjoin.powerBasis_dim] at h

/-- Intrinsic Euler Kronecker-delta trace formula on the simple extension `K⟮α⟯` generated by
any separable element `α : L` (without assuming `K⟮α⟯ = ⊤`). -/
theorem trace_gen_pow_div_derivative_minpoly {α : L} (hα : IsSeparable K α)
    {r : ℕ} (hr : r < (minpoly K α).natDegree) :
    Algebra.trace K K⟮α⟯
      (AdjoinSimple.gen K α ^ r / aeval (AdjoinSimple.gen K α) (derivative (minpoly K α))) =
      if r = (minpoly K α).natDegree - 1 then 1 else 0 := by
  have hx : AdjoinSimple.gen K α ^ r = aeval (AdjoinSimple.gen K α) (X ^ r : K[X]) := by simp
  rw [hx, trace_aeval_div_derivative_minpoly hα (by simpa using hr), coeff_X_pow]
  simp only [eq_comm]

/-- Intrinsic boundary Euler trace formula on `K⟮α⟯` at exponent `(minpoly K α).natDegree`,
identifying the trace with `-(minpoly K α).nextCoeff`. -/
theorem trace_gen_pow_natDegree_div_derivative_minpoly_eq_neg_nextCoeff
    {α : L} (hα : IsSeparable K α) :
    Algebra.trace K K⟮α⟯
      (AdjoinSimple.gen K α ^ (minpoly K α).natDegree /
        aeval (AdjoinSimple.gen K α) (derivative (minpoly K α))) =
      -(minpoly K α).nextCoeff := by
  have : Algebra.IsSeparable K K⟮α⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).mpr hα
  let pb : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hα.isIntegral
  have h := pb.trace_gen_pow_dim_div_derivative_minpoly_eq_neg_nextCoeff
  rwa [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    IntermediateField.adjoin.powerBasis_dim] at h

/-- Intrinsic boundary Euler trace formula on `K⟮α⟯` at exponent `(minpoly K α).natDegree`,
identifying the trace with `Algebra.trace K K⟮α⟯ (AdjoinSimple.gen K α)`. -/
theorem trace_gen_pow_natDegree_div_derivative_minpoly {α : L} (hα : IsSeparable K α) :
    Algebra.trace K K⟮α⟯
      (AdjoinSimple.gen K α ^ (minpoly K α).natDegree /
        aeval (AdjoinSimple.gen K α) (derivative (minpoly K α))) =
      Algebra.trace K K⟮α⟯ (AdjoinSimple.gen K α) := by
  rw [trace_gen_pow_natDegree_div_derivative_minpoly_eq_neg_nextCoeff hα,
    trace_adjoinSimpleGen hα.isIntegral]

end IntermediateField.AdjoinSimple

/-! ### Euler's trace formulas and Lagrange expansions for primitive elements (`K⟮α⟯ = ⊤`) -/

namespace Algebra

section PrimitiveElement

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

private noncomputable def powerBasisOfAdjoinEqTop {α : L} (hα : K⟮α⟯ = ⊤) :
    PowerBasis K L :=
  (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral α)).map
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)

@[simp]
private lemma powerBasisOfAdjoinEqTop_gen {α : L} (hα : K⟮α⟯ = ⊤) :
    (powerBasisOfAdjoinEqTop hα).gen = α := by
  simp [powerBasisOfAdjoinEqTop, IntermediateField.adjoin.powerBasis_gen]

@[simp]
private lemma powerBasisOfAdjoinEqTop_dim {α : L} (hα : K⟮α⟯ = ⊤) :
    (powerBasisOfAdjoinEqTop hα).dim = Module.finrank K L :=
  (powerBasisOfAdjoinEqTop hα).finrank.symm

variable [Algebra.IsSeparable K L]

/-- **Euler's Kronecker-delta trace formula** for a primitive element `K⟮α⟯ = ⊤` of a finite
separable field extension `L / K`: for `r < Module.finrank K L`,
`Tr_{L/K}(α ^ r / f'(α)) = 1` if `r = Module.finrank K L - 1` and `0` otherwise. -/
theorem trace_pow_div_derivative_minpoly {α : L} (hα : K⟮α⟯ = ⊤)
    {r : ℕ} (hr : r < Module.finrank K L) :
    Algebra.trace K L (α ^ r / aeval α (derivative (minpoly K α))) =
      if r = Module.finrank K L - 1 then 1 else 0 := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_gen_pow_div_derivative_minpoly
    (by simpa using hr)

/-- For `r + 1 < Module.finrank K L`, `Tr_{L/K}(α ^ r / f'(α)) = 0` for any primitive element
`K⟮α⟯ = ⊤` of a finite separable field extension. -/
theorem trace_pow_div_derivative_minpoly_eq_zero {α : L} (hα : K⟮α⟯ = ⊤)
    {r : ℕ} (hr : r + 1 < Module.finrank K L) :
    Algebra.trace K L (α ^ r / aeval α (derivative (minpoly K α))) = 0 := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_gen_pow_div_derivative_minpoly_eq_zero
    (by simpa using hr)

/-- At exponent `r = Module.finrank K L - 1`, `Tr_{L/K}(α ^ (Module.finrank K L - 1) / f'(α)) = 1`
for any primitive element `K⟮α⟯ = ⊤` of a finite separable field extension. -/
theorem trace_pow_finrank_sub_one_div_derivative_minpoly {α : L} (hα : K⟮α⟯ = ⊤) :
    Algebra.trace K L
      (α ^ (Module.finrank K L - 1) / aeval α (derivative (minpoly K α))) = 1 := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_gen_pow_sub_one_div_derivative_minpoly

/-- When `1 < Module.finrank K L` and `K⟮α⟯ = ⊤`, `f'(α)⁻¹` has trace zero. -/
theorem trace_inv_derivative_minpoly {α : L} (hα : K⟮α⟯ = ⊤)
    (hfin : 1 < Module.finrank K L) :
    Algebra.trace K L (aeval α (derivative (minpoly K α)))⁻¹ = 0 := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_inv_derivative_minpoly (by simpa using hfin)

/-- **Euler's polynomial coefficient-extraction formula** for `K⟮α⟯ = ⊤` in
a finite separable extension `L / K`: for `g : K[X]` with `g.natDegree < Module.finrank K L`,
`Tr_{L/K}(aeval α g / f'(α)) = g.coeff (Module.finrank K L - 1)`. -/
theorem trace_aeval_div_derivative_minpoly {α : L} (hα : K⟮α⟯ = ⊤)
    {g : K[X]} (hg : g.natDegree < Module.finrank K L) :
    Algebra.trace K L (aeval α g / aeval α (derivative (minpoly K α))) =
      g.coeff (Module.finrank K L - 1) := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_aeval_div_derivative_minpoly
    (by simpa using hg)

/-- At the boundary exponent `r = Module.finrank K L`,
`Tr_{L/K}(α ^ Module.finrank K L / f'(α)) = -(minpoly K α).nextCoeff`. -/
theorem trace_pow_finrank_div_derivative_minpoly_eq_neg_nextCoeff {α : L} (hα : K⟮α⟯ = ⊤) :
    Algebra.trace K L (α ^ Module.finrank K L / aeval α (derivative (minpoly K α))) =
      -(minpoly K α).nextCoeff := by
  simpa using
    (powerBasisOfAdjoinEqTop hα).trace_gen_pow_dim_div_derivative_minpoly_eq_neg_nextCoeff

/-- At the boundary exponent `r = Module.finrank K L`,
`Tr_{L/K}(α ^ Module.finrank K L / f'(α)) = Algebra.trace K L α`. -/
theorem trace_pow_finrank_div_derivative_minpoly {α : L} (hα : K⟮α⟯ = ⊤) :
    Algebra.trace K L (α ^ Module.finrank K L / aeval α (derivative (minpoly K α))) =
      Algebra.trace K L α := by
  simpa using (powerBasisOfAdjoinEqTop hα).trace_gen_pow_dim_div_derivative_minpoly

/-- **First Lagrange trace expansion** for a primitive element `K⟮α⟯ = ⊤`:
every `y : L` expands in `(1, α, …, α ^ (n - 1))` with `i`-th coordinate
`Tr_{L/K}(y * (minpolyDiv K α).coeff i / f'(α))`. -/
theorem eq_sum_trace_mul_coeff_minpolyDiv_smul_pow {α : L} (hα : K⟮α⟯ = ⊤) (y : L) :
    y = ∑ i ∈ Finset.range (Module.finrank K L),
      Algebra.trace K L
        (y * (minpolyDiv K α).coeff i / aeval α (derivative (minpoly K α))) • α ^ i := by
  simpa using (powerBasisOfAdjoinEqTop hα).eq_sum_trace_mul_coeff_minpolyDiv_smul_pow y

/-- **Second Lagrange trace expansion** for a primitive element `K⟮α⟯ = ⊤`:
every `y : L` expands in `((minpolyDiv K α).coeff i / f'(α))` with `i`-th
coordinate `Tr_{L/K}(y * α ^ i)`. -/
theorem eq_sum_trace_mul_pow_smul_coeff_minpolyDiv {α : L} (hα : K⟮α⟯ = ⊤) (y : L) :
    y = ∑ i ∈ Finset.range (Module.finrank K L),
      Algebra.trace K L (y * α ^ i) •
        ((minpolyDiv K α).coeff i / aeval α (derivative (minpoly K α))) := by
  simpa using (powerBasisOfAdjoinEqTop hα).eq_sum_trace_mul_pow_smul_coeff_minpolyDiv y

end PrimitiveElement

/-! ### Monogenic complementary module over an integrally closed domain -/

section ComplementaryModule

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Over an integrally closed domain `A` with fraction field `K`, if `α : L` is integral over `A`
and generates the finite separable extension `L / K`, multiplying `y : L` by
`aeval α (derivative (minpoly A α))` expands `y` in the `minpolyDiv A α` basis with scalar
coefficients `Tr_{L/K}(y * α ^ i)`. -/
theorem aeval_derivative_minpoly_mul_eq_sum_trace_smul_coeff_minpolyDiv
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) (y : L) :
    aeval α (derivative (minpoly A α)) * y =
      ∑ i ∈ Finset.range (minpoly A α).natDegree,
        Algebra.trace K L (y * α ^ i) • (minpolyDiv A α).coeff i := by
  have hminpoly : minpoly K α = (minpoly A α).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hα
  have hdeg : Module.finrank K L = (minpoly A α).natDegree := by
    rw [← powerBasisOfAdjoinEqTop_dim hgen, ← (powerBasisOfAdjoinEqTop hgen).natDegree_minpoly,
      powerBasisOfAdjoinEqTop_gen, hminpoly, (minpoly.monic hα).natDegree_map (algebraMap A K)]
  have hderiv : aeval α (derivative (minpoly A α)) = aeval α (derivative (minpoly K α)) := by
    rw [hminpoly, derivative_map, aeval_map_algebraMap]
  have hne : aeval α (derivative (minpoly K α)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K α).aeval_derivative_minpoly_ne_zero
  conv_lhs => rw [eq_sum_trace_mul_pow_smul_coeff_minpolyDiv hgen y]
  rw [hdeg, Finset.mul_sum, hderiv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← minpolyDiv_eq_of_isIntegrallyClosed K hα, mul_smul_comm, mul_div_cancel₀ _ hne]

/-- **Dedekind's Monogenic Complementary-Module Theorem** over an arbitrary integrally closed
integral domain `A` with fraction field `K`: for an element `α : L` integral over `A` generating a
finite separable extension `L / K` (`K⟮α⟯ = ⊤`), the following conditions on `y : L` are
equivalent:
1. `Tr_{L/K}(y * z)` lies in `A` (embedded in `K`) for every `z ∈ A[α]`;
2. `Tr_{L/K}(y * α ^ i)` lies in `A` for every `0 ≤ i < (minpoly A α).natDegree`;
3. `aeval α (derivative (minpoly A α)) * y ∈ A[α]`. -/
theorem mem_traceDual_adjoin_singleton_tfae {α : L} (hα : IsIntegral A α)
    (hgen : K⟮α⟯ = ⊤) (y : L) :
    List.TFAE
      [∀ z ∈ Algebra.adjoin A ({α} : Set L),
          Algebra.trace K L (y * z) ∈ Set.range (algebraMap A K),
       ∀ i < (minpoly A α).natDegree,
          Algebra.trace K L (y * α ^ i) ∈ Set.range (algebraMap A K),
       aeval α (derivative (minpoly A α)) * y ∈ Algebra.adjoin A ({α} : Set L)] := by
  let pb := powerBasisOfAdjoinEqTop hgen
  have hpb_gen : pb.gen = α := powerBasisOfAdjoinEqTop_gen hgen
  have hminpoly : minpoly K α = (minpoly A α).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hα
  have hpb_dim : pb.dim = (minpoly A α).natDegree := by
    rw [← pb.natDegree_minpoly, hpb_gen, hminpoly,
      (minpoly.monic hα).natDegree_map (algebraMap A K)]
  have hli : LinearIndependent K (fun i : Fin pb.dim ↦ (minpolyDiv A α).coeff i) := by
    have := pb.minpolyDivBasis.linearIndependent
    simpa only [PowerBasis.coe_minpolyDivBasis, hpb_gen,
      ← minpolyDiv_eq_of_isIntegrallyClosed K hα] using this
  have hexp : aeval α (derivative (minpoly A α)) * y =
      ∑ i : Fin pb.dim, Algebra.trace K L (y * α ^ (i : ℕ)) • (minpolyDiv A α).coeff i := by
    rw [aeval_derivative_minpoly_mul_eq_sum_trace_smul_coeff_minpolyDiv hα hgen y, ← hpb_dim,
      ← Fin.sum_univ_eq_sum_range]
  tfae_have 1 → 2 := fun h i _ ↦
    h (α ^ i) (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton A α) i)
  tfae_have 2 → 3 := by
    intro h
    rw [hexp]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := h i (hpb_dim ▸ i.isLt)
    rw [← ha, IsScalarTower.algebraMap_smul]
    exact Subalgebra.smul_mem _ (coeff_minpolyDiv_mem_adjoin α i) a
  tfae_have 3 → 2 := by
    intro h i hi
    rw [← Subalgebra.mem_toSubmodule, ← span_coeff_minpolyDiv hα] at h
    have hspanA : Submodule.span A (Set.range (minpolyDiv A α).coeff) =
        Submodule.span A (Set.range fun j : Fin pb.dim ↦ (minpolyDiv A α).coeff j) := by
      apply le_antisymm <;> rw [Submodule.span_le]
      · rintro _ ⟨j, rfl⟩
        by_cases hj : j < pb.dim
        · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
        · have hdeg := natDegree_minpolyDiv_succ hα
          rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          exact zero_mem _
      · rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j, rfl⟩
    rw [hspanA, Submodule.mem_span_range_iff_exists_fun] at h
    obtain ⟨c, hc⟩ := h
    rw [hexp] at hc
    have hc' : ∑ j : Fin pb.dim, (algebraMap A K (c j)) • (minpolyDiv A α).coeff j =
        ∑ j : Fin pb.dim,
          Algebra.trace K L (y * α ^ (j : ℕ)) • (minpolyDiv A α).coeff j := by
      simpa [IsScalarTower.algebraMap_smul] using hc
    have heq := Fintype.linearIndependent_iff.mp hli
      (fun j ↦ algebraMap A K (c j) - Algebra.trace K L (y * α ^ (j : ℕ))) (by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hc', sub_self]) ⟨i, hpb_dim.symm ▸ hi⟩
    exact ⟨c ⟨i, hpb_dim.symm ▸ hi⟩, sub_eq_zero.mp heq⟩
  tfae_have 2 → 1 := by
    intro h z hz
    rw [← Subalgebra.mem_toSubmodule,
      ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic hα) (minpoly.aeval A α)] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ hp
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact h i hi
    · rw [mul_zero, map_zero]
      exact ⟨0, map_zero _⟩
    · rintro u v _ _ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, by rw [map_add, ha, hb, mul_add, map_add]⟩
    · rintro a u _ ⟨b, hb⟩
      refine ⟨a * b, ?_⟩
      rw [map_mul, hb, mul_smul_comm, LinearMap.map_smul_of_tower, Algebra.smul_def]
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (ii)`: `y` pairs integrally into `A` with every `z ∈ A[α]` if
and only if `Tr_{L/K}(y * α ^ i)` lies in `A` for all `i < (minpoly A α).natDegree`. -/
theorem forall_trace_mul_mem_range_iff_forall_lt_natDegree
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) {y : L} :
    (∀ z ∈ Algebra.adjoin A ({α} : Set L),
        Algebra.trace K L (y * z) ∈ Set.range (algebraMap A K)) ↔
      ∀ i < (minpoly A α).natDegree,
        Algebra.trace K L (y * α ^ i) ∈ Set.range (algebraMap A K) :=
  (mem_traceDual_adjoin_singleton_tfae (K := K) hα hgen y).out 1 2

/-- Pairwise equivalence `(i) ↔ (iii)`: `y` pairs integrally into `A` with every `z ∈ A[α]` if
and only if `aeval α (derivative (minpoly A α)) * y ∈ A[α]`. -/
theorem forall_trace_mul_mem_range_iff_aeval_derivative_minpoly_mul_mem_adjoin
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) {y : L} :
    (∀ z ∈ Algebra.adjoin A ({α} : Set L),
        Algebra.trace K L (y * z) ∈ Set.range (algebraMap A K)) ↔
      aeval α (derivative (minpoly A α)) * y ∈ Algebra.adjoin A ({α} : Set L) :=
  (mem_traceDual_adjoin_singleton_tfae (K := K) hα hgen y).out 1 3

/-- Pairwise equivalence `(ii) ↔ (iii)`: `Tr_{L/K}(y * α ^ i)` lies in `A` for every
`i < (minpoly A α).natDegree` iff `aeval α (derivative (minpoly A α)) * y ∈ A[α]`. -/
theorem forall_lt_trace_mul_mem_range_iff_aeval_derivative_minpoly_mul_mem_adjoin
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) {y : L} :
    (∀ i < (minpoly A α).natDegree,
        Algebra.trace K L (y * α ^ i) ∈ Set.range (algebraMap A K)) ↔
      aeval α (derivative (minpoly A α)) * y ∈ Algebra.adjoin A ({α} : Set L) :=
  (mem_traceDual_adjoin_singleton_tfae (K := K) hα hgen y).out 2 3

/-- Elementwise membership criterion for the complementary `A`-submodule
`(Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule A[α])` via `minpoly A α`. -/
theorem mem_dualSubmodule_adjoin_singleton_iff
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) {y : L} :
    y ∈ (Algebra.traceForm K L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin A ({α} : Set L))) ↔
      aeval α (derivative (minpoly A α)) * y ∈ Algebra.adjoin A ({α} : Set L) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  simp_rw [traceForm_apply, Subalgebra.mem_toSubmodule, Submodule.mem_one]
  exact forall_trace_mul_mem_range_iff_aeval_derivative_minpoly_mul_mem_adjoin (K := K) hα hgen

/-- Over any integrally closed domain `A` with fraction field `K`, the trace-dual complementary
`A`-submodule of a monogenic subalgebra `A[α]` (`K⟮α⟯ = ⊤`) equals
`(aeval α (derivative (minpoly A α)))⁻¹ • A[α]`. -/
theorem dualSubmodule_adjoin_singleton_eq_inv_derivative_minpoly_smul
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) :
    (Algebra.traceForm K L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin A ({α} : Set L))) =
      (aeval α (derivative (minpoly A α)))⁻¹ •
        Subalgebra.toSubmodule (Algebra.adjoin A ({α} : Set L)) := by
  have hderiv : aeval α (derivative (minpoly A α)) = aeval α (derivative (minpoly K α)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hα, derivative_map, aeval_map_algebraMap]
  have hne : aeval α (derivative (minpoly A α)) ≠ 0 := by
    rw [hderiv]
    exact (Algebra.IsSeparable.isSeparable K α).aeval_derivative_minpoly_ne_zero
  ext y
  rw [mem_dualSubmodule_adjoin_singleton_iff (K := K) hα hgen,
    Submodule.mem_smul_iff_inv_mul_mem (inv_ne_zero hne), inv_inv]
  rfl

/-- Submodule image presentation of the monogenic complementary module:
`A[α]^\vee = Submodule.map ((LinearMap.mulLeft K (f'(α))⁻¹).restrictScalars A) A[α]`. -/
theorem dualSubmodule_adjoin_singleton_eq_map_mulLeft_inv_derivative_minpoly
    {α : L} (hα : IsIntegral A α) (hgen : K⟮α⟯ = ⊤) :
    (Algebra.traceForm K L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin A ({α} : Set L))) =
      (Subalgebra.toSubmodule (Algebra.adjoin A ({α} : Set L))).map
        ((LinearMap.mulLeft K (aeval α (derivative (minpoly A α)))⁻¹).restrictScalars A) := by
  rw [dualSubmodule_adjoin_singleton_eq_inv_derivative_minpoly_smul (K := K) hα hgen]
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map]
  rfl

end ComplementaryModule

/-! ### Domain-authentic `[Nontrivial]` witnesses over `ℤ` and `ℚ` -/

section Witnesses

private lemma euler_quad_rat_witness_aux {L : Type} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] (hfin : Module.finrank ℚ L = 2) {r : L} (hr2 : r ^ 2 = 2)
    (hminr : minpoly ℚ r = X ^ 2 - C 2) :
    let α : L := 2 * r
    IsIntegral ℤ α ∧ ℚ⟮α⟯ = ⊤ ∧
      Algebra.trace ℚ L (aeval α (derivative (minpoly ℚ α)))⁻¹ = 0 ∧
      Algebra.trace ℚ L (α / aeval α (derivative (minpoly ℚ α))) = 1 ∧
      (1 / 2 : L) ∉ Algebra.adjoin ℤ ({α} : Set L) ∧
      (1 / 2 : L) ∈ (Algebra.traceForm ℚ L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({α} : Set L))) ∧
      (1 / 4 : L) ∉ (Algebra.traceForm ℚ L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({α} : Set L))) := by
  intro α
  have h2ne : (2 : L) ≠ 0 := map_ofNat (algebraMap ℚ L) 2 ▸
    (map_ne_zero_iff (algebraMap ℚ L) (algebraMap ℚ L).injective).mpr (by norm_num)
  have hr_top : ℚ⟮r⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    have hdeg2 : (X ^ 2 - C (2 : ℚ)).natDegree = 2 := by compute_degree!
    rw [IntermediateField.finrank_top',
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r), hminr, hdeg2, hfin]
  let pb : PowerBasis ℚ L := powerBasisOfAdjoinEqTop hr_top
  have hpb_dim : pb.dim = 2 := by rw [powerBasisOfAdjoinEqTop_dim hr_top, hfin]
  have hα2 : α ^ 2 = 8 := by dsimp [α]; linear_combination 4 * hr2
  have hint : IsIntegral ℤ α := ⟨X ^ 2 - 8, by monicity!, by
    rw [← aeval_def, map_sub, map_pow, aeval_X, map_ofNat, hα2, sub_self]⟩
  have htop : ℚ⟮α⟯ = ⊤ := by
    rw [_root_.eq_top_iff, ← hr_top, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hr_eq : r = (2⁻¹ : L) * α := by
      dsimp [α]; rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    rw [hr_eq]
    exact mul_mem (inv_mem (ofNat_mem _ 2)) (IntermediateField.mem_adjoin_simple_self ℚ α)
  have hminQ : minpoly ℚ α = X ^ 2 - C 8 := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral α))
      (by monicity!) (minpoly.dvd ℚ α ?_) ?_).symm
    · rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, hα2, sub_self]
    · rw [← powerBasisOfAdjoinEqTop_gen htop, (powerBasisOfAdjoinEqTop htop).natDegree_minpoly,
        powerBasisOfAdjoinEqTop_dim htop, hfin]
      compute_degree!
  have hminZ : minpoly ℤ α = X ^ 2 - 8 := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, hminQ]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
      C_ofNat]
  have hderiv : aeval α (derivative (minpoly ℤ α)) = 2 * α := by
    rw [hminZ]
    simp only [derivative_sub, derivative_X_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      derivative_ofNat, sub_zero, map_mul, map_ofNat, aeval_X]
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  have hb0 : pb.basis i0 = 1 := by rw [pb.basis_eq_pow, pow_zero]
  have hb1 : pb.basis i1 = r := by
    rw [pb.basis_eq_pow, pow_one, powerBasisOfAdjoinEqTop_gen hr_top]
  have h10 : pb.basis.repr 1 i0 = 1 := by rw [← hb0, pb.basis.repr_self, Finsupp.single_eq_same]
  have hrepr_11 : pb.basis.repr 1 i1 = 0 := by
    rw [← hb0, pb.basis.repr_self, Finsupp.single_eq_of_ne (by simp [i0, i1, Fin.ext_iff])]
  have hrepr_r0 : pb.basis.repr r i0 = 0 := by
    rw [← hb1, pb.basis.repr_self, Finsupp.single_eq_of_ne (by simp [i0, i1, Fin.ext_iff])]
  have hr1 : pb.basis.repr r i1 = 1 := by rw [← hb1, pb.basis.repr_self, Finsupp.single_eq_same]
  have hα_smul : α = (2 : ℚ) • r := by rw [Algebra.smul_def, map_ofNat]
  have hadj_coords : ∀ z ∈ Algebra.adjoin ℤ ({α} : Set L),
      (∃ a : ℤ, (a : ℚ) = pb.basis.repr z i0) ∧
        (∃ b : ℤ, (2 * b : ℤ) = pb.basis.repr z i1) := by
    intro z hz
    rw [← Subalgebra.mem_toSubmodule,
      ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic hint) (minpoly.aeval ℤ α),
      hminZ, show (X ^ 2 - 8 : ℤ[X]).natDegree = 2 by compute_degree!] at hz
    refine Submodule.span_induction ?_ ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩ ?_ ?_ hz
    · rintro _ hp
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hp
      obtain ⟨k, hk, rfl⟩ := hp
      interval_cases k
      · exact ⟨⟨1, by simp [h10]⟩, ⟨0, by simp [hrepr_11]⟩⟩
      · exact ⟨⟨0, by rw [pow_one, hα_smul, map_smul, smul_apply, hrepr_r0, smul_zero,
            Int.cast_zero]⟩,
          ⟨1, by rw [pow_one, hα_smul, map_smul, smul_apply, hr1, smul_eq_mul,
            mul_one]; norm_num⟩⟩
    · rintro u v _ _ ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
      exact ⟨⟨a1 + a2, by rw [map_add, add_apply, ← ha1, ← ha2, Int.cast_add]⟩,
        ⟨b1 + b2, by rw [map_add, add_apply, ← hb1, ← hb2]; push_cast; ring⟩⟩
    · rintro c u _ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have hsmul : c • u = (c : ℚ) • u := (IsScalarTower.algebraMap_smul ℚ c u).symm
      exact ⟨⟨c * a, by
          rw [hsmul, map_smul, smul_apply, smul_eq_mul, ← ha, Int.cast_mul]⟩,
        ⟨c * b, by
          rw [hsmul, map_smul, smul_apply, smul_eq_mul, ← hb]; push_cast; ring⟩⟩
  refine ⟨hint, htop, trace_inv_derivative_minpoly htop (by omega),
    by simpa [hfin] using trace_pow_finrank_sub_one_div_derivative_minpoly htop, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨⟨a, ha⟩, _⟩ := hadj_coords _ hmem
    have hhalf : (1 / 2 : L) = (2⁻¹ : ℚ) • (1 : L) := by
      rw [Algebra.smul_def, map_inv₀, map_ofNat, mul_one, one_div]
    rw [hhalf, map_smul, smul_apply, h10, smul_eq_mul, mul_one] at ha
    have : (2 * a : ℤ) = 1 := by exact_mod_cast (show (2 : ℚ) * a = 1 by linarith)
    omega
  · rw [mem_dualSubmodule_adjoin_singleton_iff (K := ℚ) hint htop, hderiv,
      show (2 * α) * (1 / 2 : L) = α by
        rw [one_div, mul_comm (2 : L) α, mul_assoc, mul_inv_cancel₀ h2ne, mul_one]]
    exact Algebra.self_mem_adjoin_singleton ℤ α
  · rw [mem_dualSubmodule_adjoin_singleton_iff (K := ℚ) hint htop, hderiv]
    have h4ne : (4 : L) ≠ 0 := by rw [show (4 : L) = 2 * 2 by ring]; exact mul_ne_zero h2ne h2ne
    rw [show (2 * α) * (1 / 4 : L) = r by
      dsimp [α]
      rw [one_div, show (2 : L) * (2 * r) = r * 4 by ring, mul_assoc, mul_inv_cancel₀ h4ne,
        mul_one]]
    intro hmem
    obtain ⟨_, ⟨b, hb⟩⟩ := hadj_coords _ hmem
    rw [hr1] at hb
    have : (2 * b : ℤ) = 1 := by exact_mod_cast hb
    omega

/-- Domain-authentic `[Nontrivial]` witness over `ℤ` and `ℚ`: in `L = ℚ⟮√2⟯`, the order
`ℤ[α]` (`α = 2 √2`, `minpoly ℤ α = X ^ 2 - 8`) satisfies Euler's trace identities and
separates `y₁ = 1 / 2 ∈ ℤ[α]^\vee \setminus ℤ[α]` from `y₂ = 1 / 4 ∉ ℤ[α]^\vee`. -/
theorem euler_trace_and_complementary_module_quad_rat_witness :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (_ : Algebra.IsSeparable ℚ L) (α y₁ y₂ : L),
      IsIntegral ℤ α ∧ ℚ⟮α⟯ = ⊤ ∧ Module.finrank ℚ L = 2 ∧
      Algebra.trace ℚ L (aeval α (derivative (minpoly ℚ α)))⁻¹ = 0 ∧
      Algebra.trace ℚ L (α / aeval α (derivative (minpoly ℚ α))) = 1 ∧
      y₁ ∉ Algebra.adjoin ℤ ({α} : Set L) ∧
      y₁ ∈ (Algebra.traceForm ℚ L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({α} : Set L))) ∧
      y₂ ∉ (Algebra.traceForm ℚ L).dualSubmodule
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ ({α} : Set L))) := by
  let f : ℚ[X] := X ^ 2 - C 2
  have hf_irr : Irreducible f := by
    simpa using TauCeti.Multiquadratic.irreducible_X_sq_sub_C_natCast_of_prime Nat.prime_two
  have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
  have hnat : (f.map (algebraMap ℚ f.SplittingField)).natDegree = 2 := by
    rw [natDegree_map, hf_deg]
  have hf_map_deg : (f.map (algebraMap ℚ f.SplittingField)).degree ≠ 0 := by
    rw [degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat)]; simp [hnat]
  obtain ⟨rE, hrE_eval⟩ := (SplittingField.splits f).exists_eval_eq_zero hf_map_deg
  rw [eval_map, ← aeval_def] at hrE_eval
  have hrE2 : rE ^ 2 = 2 := by
    have hsub : aeval rE (X ^ 2 - C (2 : ℚ)) = 0 := hrE_eval
    rwa [map_sub, map_pow, aeval_X, aeval_C, map_ofNat, sub_eq_zero] at hsub
  have hminrE : minpoly ℚ rE = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr hrE_eval (by dsimp [f]; monicity!)).symm
  let L : Type := ℚ⟮rE⟯
  let r : L := AdjoinSimple.gen ℚ rE
  have hr2 : r ^ 2 = 2 := (algebraMap L f.SplittingField).injective
    (by rw [map_pow, map_ofNat, AdjoinSimple.algebraMap_gen]; exact hrE2)
  have hint_rE : IsIntegral ℚ rE := Algebra.IsIntegral.isIntegral rE
  have hFD : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional hint_rE
  have hfin : Module.finrank ℚ L = 2 := by
    rw [IntermediateField.adjoin.finrank hint_rE, hminrE, hf_deg]
  obtain ⟨hint, htop, htr0, htr1, hy1_not, hy1_mem, hy2_not⟩ :=
    euler_quad_rat_witness_aux hfin hr2 (by rw [IntermediateField.minpoly_gen, hminrE])
  exact ⟨L, inferInstance, inferInstance, hFD, inferInstance, 2 * r, 1 / 2, 1 / 4,
    hint, htop, hfin, htr0, htr1, hy1_not, hy1_mem, hy2_not⟩

end Witnesses

end Algebra

end
