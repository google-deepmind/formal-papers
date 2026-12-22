module

public import PaperLib.LinearAlgebra.Trace.Intertwining
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FixedSubmodule

import PaperLib.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.FixedSubmodule.FiniteOrder
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Finite-Order Reynolds Projectors and Symmetry-Adapted Maxwell–Calladine Counting

Building on the subquotient intertwiners, inner-product conjugacies, and short-exact trace
additivity in `PaperLib.LinearAlgebra.Trace.Intertwining`, this module develops:
1. Finite-order Reynolds averaging operators `Module.End.reynoldsProjector A n` over a field `K`,
   their range (`A.eigenspace 1` and `A.fixedSubmodule`) and idempotence whenever `(n : K) ≠ 0`
   and `A ^ n = 1`, the character-averaging formula for `finrank K (A.eigenspace 1)`, and
   short-exact additivity of `1`-eigenspace dimensions on invariant subspaces and quotients in
   characteristic zero.
2. Symmetry-adapted Maxwell–Calladine fixed-subspace counting equations in unreduced, relative
   (`R₀ ≤ ker T`), and inner-product / Hilbert-adjoint forms, together with strict
   relative-kernel dimension positivity, symmetry-invariant kernel mode existence outside `R₀`,
   and an active concrete witness over `ℚ`.

## Main declarations

* `Module.End.reynoldsProjector`, `Module.End.range_reynoldsProjector_eq_eigenspace_one`,
  `Module.End.isIdempotentElem_reynoldsProjector`,
  `Module.End.finrank_eigenspace_one_eq_reynolds_trace`,
  `Module.End.finrank_eigenspace_one_eq_add_quotient`: finite-order Reynolds projector and
  `1`-eigenspace dimension formulas.
* `LinearMap.IsIntertwining.eigenspace_one_kerEndo_sub_cokerEndo_eq`,
  `LinearMap.IsIntertwining.eigenspace_one_relKerEndo_sub_cokerEndo_eq`,
  `LinearMap.IsIntertwining.eigenspace_one_relKerOrthogonalEndo_sub_kerAdjointEndo_eq`,
  `LinearMap.IsIntertwining.finrank_eigenspace_one_relKerEndo_pos_of_lt`,
  `LinearMap.IsIntertwining.exists_mem_ker_fixed_notMem_of_lt`,
  `LinearMap.exists_maxwell_calladine_mode_rat`: symmetry-adapted Maxwell–Calladine counting
  equations, invariant kernel mode existence, and active rational witness.

## References

* Bernd Schulze, Cameron Millar, Arek Mazurek, William Baker, *States of self-stress in
  symmetric frameworks and applications*, arXiv:2108.06620 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

/-! ### Finite-order Reynolds projectors and symmetry-adapted Maxwell–Calladine counting -/

namespace Module.End

section ReynoldsField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Finite-order Reynolds averaging operator `(n : K)⁻¹ • ∑ k ∈ Finset.range n, A ^ k`
associated to `A : Module.End K V` and `n : ℕ`. -/
noncomputable def reynoldsProjector (A : Module.End K V) (n : ℕ) : Module.End K V :=
  (n : K)⁻¹ • ∑ k ∈ Finset.range n, A ^ k

/-- Explicit sum formula for `Module.End.reynoldsProjector`. -/
theorem reynoldsProjector_def (A : Module.End K V) (n : ℕ) :
    A.reynoldsProjector n = (n : K)⁻¹ • ∑ k ∈ Finset.range n, A ^ k := rfl

/-- Pointwise evaluation of `Module.End.reynoldsProjector A n` on a vector `v : V`. -/
@[simp, grind =]
theorem reynoldsProjector_apply (A : Module.End K V) (n : ℕ) (v : V) :
    A.reynoldsProjector n v = (n : K)⁻¹ • ∑ k ∈ Finset.range n, (A ^ k) v := by
  simp [reynoldsProjector_def, LinearMap.sum_apply]

/-- For `n = 0`, `Module.End.reynoldsProjector A 0` is the zero endomorphism. -/
@[simp]
theorem reynoldsProjector_zero (A : Module.End K V) : A.reynoldsProjector 0 = 0 := by
  simp [reynoldsProjector_def]

/-- For `n = 1`, `Module.End.reynoldsProjector A 1` is the identity endomorphism `1`. -/
@[simp]
theorem reynoldsProjector_one (A : Module.End K V) : A.reynoldsProjector 1 = 1 := by
  simp [reynoldsProjector_def]

/-- Over any field `K` in which `(n : K) ≠ 0`, if `A ^ n = 1`, then the range of
`A.reynoldsProjector n` is `A.eigenspace 1`. -/
theorem range_reynoldsProjector_eq_eigenspace_one {A : Module.End K V} {n : ℕ}
    (hn : (n : K) ≠ 0) (hA : A ^ n = 1) :
    LinearMap.range (A.reynoldsProjector n) = A.eigenspace 1 := by
  rw [A.eigenspace_one_eq_fixedSubmodule]
  refine le_antisymm ?_ fun v hv ↦ ⟨v, ?_⟩
  · rintro _ ⟨v, rfl⟩
    rw [reynoldsProjector_apply, ← A.coe_fixedNorm hA]
    exact A.fixedSubmodule.smul_mem _ (A.fixedNorm hA v).property
  · rw [reynoldsProjector_apply, ← A.coe_fixedNorm hA]
    change (n : K)⁻¹ • (A.fixedNorm hA (⟨v, hv⟩ : A.fixedSubmodule) : V) = v
    rw [A.fixedNorm_coe hA, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul K,
      smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Over any field `K` in which `(n : K) ≠ 0`, if `A ^ n = 1`, then the range of
`A.reynoldsProjector n` is `A.fixedSubmodule`. -/
theorem range_reynoldsProjector_eq_fixedSubmodule {A : Module.End K V} {n : ℕ}
    (hn : (n : K) ≠ 0) (hA : A ^ n = 1) :
    LinearMap.range (A.reynoldsProjector n) = A.fixedSubmodule :=
  (range_reynoldsProjector_eq_eigenspace_one hn hA).trans A.eigenspace_one_eq_fixedSubmodule

/-- Over any field `K` in which `(n : K) ≠ 0`, if `A ^ n = 1`, then `A.reynoldsProjector n` is an
idempotent endomorphism. -/
theorem isIdempotentElem_reynoldsProjector {A : Module.End K V} {n : ℕ}
    (hn : (n : K) ≠ 0) (hA : A ^ n = 1) : IsIdempotentElem (A.reynoldsProjector n) := by
  rw [IsIdempotentElem, mul_eq_comp, reynoldsProjector_def, ← A.subtype_comp_fixedNorm hA,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (A.fixedNorm hA), A.fixedNorm_comp_subtype hA,
    LinearMap.smul_comp, LinearMap.id_comp, LinearMap.comp_smul,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul, inv_mul_cancel_right₀ hn]

/-- Character-averaging formula for the `1`-eigenspace dimension on a finite-dimensional `K`-vector
space whenever `(n : K) ≠ 0` and `A ^ n = 1`. -/
theorem finrank_eigenspace_one_eq_reynolds_trace [FiniteDimensional K V]
    {A : Module.End K V} {n : ℕ} (hn : (n : K) ≠ 0) (hA : A ^ n = 1) :
    (Module.finrank K (A.eigenspace 1) : K) =
      (n : K)⁻¹ * ∑ k ∈ Finset.range n, LinearMap.trace K V (A ^ k) := by
  rw [← range_reynoldsProjector_eq_eigenspace_one hn hA,
    ← LinearMap.trace_eq_finrank_range_of_isIdempotentElem
      (isIdempotentElem_reynoldsProjector hn hA),
    reynoldsProjector_def, map_smul, map_sum, smul_eq_mul]

end ReynoldsField

section ReynoldsCharZero

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- In characteristic zero, if `0 < n` and `A ^ n = 1`, then the range of `A.reynoldsProjector n`
equals `A.eigenspace 1`. -/
theorem range_reynoldsProjector_eq_eigenspace_one_of_pos {A : Module.End K V} {n : ℕ}
    (hn : 0 < n) (hA : A ^ n = 1) : LinearMap.range (A.reynoldsProjector n) = A.eigenspace 1 :=
  range_reynoldsProjector_eq_eigenspace_one (Nat.cast_ne_zero.mpr hn.ne') hA

/-- In characteristic zero, if `0 < n` and `A ^ n = 1`, then the range of `A.reynoldsProjector n`
equals `A.fixedSubmodule`. -/
theorem range_reynoldsProjector_eq_fixedSubmodule_of_pos {A : Module.End K V} {n : ℕ}
    (hn : 0 < n) (hA : A ^ n = 1) : LinearMap.range (A.reynoldsProjector n) = A.fixedSubmodule :=
  range_reynoldsProjector_eq_fixedSubmodule (Nat.cast_ne_zero.mpr hn.ne') hA

/-- In characteristic zero, if `0 < n` and `A ^ n = 1`, then `A.reynoldsProjector n` is
idempotent. -/
theorem isIdempotentElem_reynoldsProjector_of_pos {A : Module.End K V} {n : ℕ}
    (hn : 0 < n) (hA : A ^ n = 1) : IsIdempotentElem (A.reynoldsProjector n) :=
  isIdempotentElem_reynoldsProjector (Nat.cast_ne_zero.mpr hn.ne') hA

/-- In characteristic zero on a finite-dimensional `K`-vector space, if `0 < n` and
`A ^ n = 1`, then
`(finrank K (A.eigenspace 1) : K) = (n : K)⁻¹ * ∑ k ∈ Finset.range n, trace K V (A ^ k)`. -/
theorem finrank_eigenspace_one_eq_reynolds_trace_of_pos [FiniteDimensional K V]
    {A : Module.End K V} {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) :
    (Module.finrank K (A.eigenspace 1) : K) =
      (n : K)⁻¹ * ∑ k ∈ Finset.range n, LinearMap.trace K V (A ^ k) :=
  finrank_eigenspace_one_eq_reynolds_trace (Nat.cast_ne_zero.mpr hn.ne') hA

/-- Short-exact additivity of `1`-eigenspace dimensions for finite-order endomorphisms in
characteristic zero: if `0 < n`, `A ^ n = 1`, and `U ≤ V` is `A`-invariant, then
`finrank K (eigenspace (U.mapQ U A hU) 1) + finrank K (eigenspace (A.restrict hU) 1) =
finrank K (A.eigenspace 1)`. -/
theorem finrank_eigenspace_one_eq_add_quotient [FiniteDimensional K V]
    {A : Module.End K V} {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1)
    (U : Submodule K V) (hU : ∀ x ∈ U, A x ∈ U) :
    Module.finrank K (eigenspace (U.mapQ U A hU) 1) +
      Module.finrank K (eigenspace (A.restrict hU) 1) =
      Module.finrank K (A.eigenspace 1) := by
  have hAn_res : (A.restrict hU) ^ n = 1 := by
    rw [pow_restrict n hU]; ext; simp [hA]
  have hAn_quot : (U.mapQ U A hU) ^ n = 1 := by
    rw [← U.mapQ_pow hU n]; ext; simp [hA]
  apply Nat.cast_injective (R := K)
  rw [Nat.cast_add, finrank_eigenspace_one_eq_reynolds_trace_of_pos hn hAn_quot,
    finrank_eigenspace_one_eq_reynolds_trace_of_pos hn hAn_res,
    finrank_eigenspace_one_eq_reynolds_trace_of_pos hn hA, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← U.mapQ_pow hU k, pow_restrict k hU]
  exact LinearMap.trace_quotient_add_restrict U (A ^ k) _

end ReynoldsCharZero

end Module.End

namespace LinearMap

section MaxwellCalladine

variable {K V W : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {A : Module.End K V} {B : Module.End K W} {T : V →ₗ[K] W}

/-- **Unreduced symmetry-adapted Maxwell–Calladine index equation.** In characteristic zero, if
`T : V →ₗ[K] W` intertwines `(A, B)` with `A ^ n = 1` and `B ^ n = 1` (`0 < n`), then
`finrank K (eigenspace hf.kerEndo 1) - finrank K (eigenspace hf.cokerEndo 1) =
finrank K (A.eigenspace 1) - finrank K (B.eigenspace 1)` in `ℤ`. -/
theorem IsIntertwining.eigenspace_one_kerEndo_sub_cokerEndo_eq
    (hf : IsIntertwining A B T) {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) (hB : B ^ n = 1) :
    (Module.finrank K (Module.End.eigenspace hf.kerEndo 1) : ℤ) -
      (Module.finrank K (Module.End.eigenspace hf.cokerEndo 1) : ℤ) =
      (Module.finrank K (A.eigenspace 1) : ℤ) -
        (Module.finrank K (B.eigenspace 1) : ℤ) := by
  have hdom :=
    Module.End.finrank_eigenspace_one_eq_add_quotient hn hA (ker T)
      (fun x hx ↦ hf.map_ker_le (Submodule.mem_map_of_mem hx))
  have hcod :=
    Module.End.finrank_eigenspace_one_eq_add_quotient hn hB (range T)
      (fun y hy ↦ hf.map_range_le (Submodule.mem_map_of_mem hy))
  have hker_res :
      A.restrict (fun x hx ↦ hf.map_ker_le (Submodule.mem_map_of_mem hx)) = hf.kerEndo := by
    ext; rfl
  have hrng_res :
      B.restrict (fun y hy ↦ hf.map_range_le (Submodule.mem_map_of_mem hy)) = hf.rangeEndo := by
    ext; rfl
  rw [hker_res] at hdom
  rw [← cokerMapOfCompEq_def T T A B (Eq.symm hf), ← hf.cokerEndo_def, hrng_res,
    ← hf.conj_quotKerEquivRange_eq_rangeEndo,
    Module.End.eigenspace_conj, LinearEquiv.finrank_map_eq] at hcod
  omega

/-- **Relative symmetry-adapted Maxwell–Calladine equation.** Modulo an `A`-invariant subspace
`R₀ ≤ ker T`, the fixed-subspace index satisfies
`finrank K ((hf.relKerEndo hAR₀).eigenspace 1) - finrank K (eigenspace hf.cokerEndo 1) =
finrank K (A.eigenspace 1) - finrank K (B.eigenspace 1) -
finrank K (eigenspace (A.restrict hAR₀) 1)` in `ℤ`. -/
theorem IsIntertwining.eigenspace_one_relKerEndo_sub_cokerEndo_eq
    (hf : IsIntertwining A B T) {R₀ : Submodule K V}
    (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) (hB : B ^ n = 1) :
    (Module.finrank K ((hf.relKerEndo hAR₀).eigenspace 1) : ℤ) -
      (Module.finrank K (Module.End.eigenspace hf.cokerEndo 1) : ℤ) =
      (Module.finrank K (A.eigenspace 1) : ℤ) -
        (Module.finrank K (B.eigenspace 1) : ℤ) -
        (Module.finrank K (Module.End.eigenspace (A.restrict hAR₀) 1) : ℤ) := by
  have hker_pow : (hf.kerEndo : Module.End K (ker T)) ^ n = 1 := by
    rw [← hf.kerEndo_pow n]; ext; simp [hA]
  have hrel :=
    Module.End.finrank_eigenspace_one_eq_add_quotient hn hker_pow
      (R₀.submoduleOf (ker T)) (hf.submoduleOf_ker_le_comap hAR₀)
  rw [← hf.relKerEndo_def hAR₀] at hrel
  rw [← hf.conj_submoduleOfEquivOfLe hR₀ hAR₀,
    Module.End.eigenspace_conj, LinearEquiv.finrank_map_eq]
  have hkc := hf.eigenspace_one_kerEndo_sub_cokerEndo_eq hn hA hB
  omega

/-- Strict positivity of the symmetry-invariant relative kernel dimension whenever
`finrank K (B.eigenspace 1) + finrank K (eigenspace (A.restrict hAR₀) 1) <
finrank K (A.eigenspace 1)`. -/
theorem IsIntertwining.finrank_eigenspace_one_relKerEndo_pos_of_lt
    (hf : IsIntertwining A B T) {R₀ : Submodule K V}
    (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) (hB : B ^ n = 1)
    (hlt : Module.finrank K (B.eigenspace 1) +
      Module.finrank K (Module.End.eigenspace (A.restrict hAR₀) 1) <
      Module.finrank K (A.eigenspace 1)) :
    0 < Module.finrank K ((hf.relKerEndo hAR₀).eigenspace 1) := by
  have heq := hf.eigenspace_one_relKerEndo_sub_cokerEndo_eq hR₀ hAR₀ hn hA hB
  omega

/-- **Symmetry-invariant kernel mode existence.** Under the hypotheses of the relative
Maxwell–Calladine theorem, if
`finrank K (B.eigenspace 1) + finrank K (eigenspace (A.restrict hAR₀) 1) <
finrank K (A.eigenspace 1)`, then there exists `v ∈ ker T` fixed by `A` (`A v = v`) with
`v ∉ R₀`. -/
theorem IsIntertwining.exists_mem_ker_fixed_notMem_of_lt
    (hf : IsIntertwining A B T) {R₀ : Submodule K V}
    (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) (hB : B ^ n = 1)
    (hlt : Module.finrank K (B.eigenspace 1) +
      Module.finrank K (Module.End.eigenspace (A.restrict hAR₀) 1) <
      Module.finrank K (A.eigenspace 1)) :
    ∃ v : V, v ∈ ker T ∧ A v = v ∧ v ∉ R₀ := by
  have hpos := hf.finrank_eigenspace_one_relKerEndo_pos_of_lt hR₀ hAR₀ hn hA hB hlt
  have hne : ((hf.relKerEndo hAR₀).eigenspace 1) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  induction q using Submodule.Quotient.induction_on with | _ x =>
  let P := Module.End.reynoldsProjector (hf.kerEndo : Module.End K (ker T)) n
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hker_pow : (hf.kerEndo : Module.End K (ker T)) ^ n = 1 := by
    rw [← hf.kerEndo_pow n]; ext; simp [hA]
  have hmk_pow (k : ℕ) :
      (R₀.submoduleOf (ker T)).mkQ ((hf.kerEndo ^ k) x) = (R₀.submoduleOf (ker T)).mkQ x := by
    rw [← hf.kerEndo_pow k, Submodule.mkQ_apply,
      ← (hf.pow k).relKerEndo_mk (mapsTo_pow_of_mapsTo hAR₀ k), hf.relKerEndo_pow hAR₀ k]
    exact (hf.relKerEndo hAR₀).pow_apply_of_mem_fixedSubmodule
      ((hf.relKerEndo hAR₀).eigenspace_one_eq_fixedSubmodule ▸ hq_mem) k
  have hmk_P : (R₀.submoduleOf (ker T)).mkQ (P x) = (R₀.submoduleOf (ker T)).mkQ x := by
    simp only [P, Module.End.reynoldsProjector_apply, map_smul, map_sum, hmk_pow,
      Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  refine ⟨(P x : V), (P x).property, ?_, fun hxR₀ ↦ ?_⟩
  · have hmem : P x ∈ Module.End.eigenspace (hf.kerEndo : Module.End K (ker T)) 1 := by
      rw [← Module.End.range_reynoldsProjector_eq_eigenspace_one hn0 hker_pow]
      exact ⟨x, rfl⟩
    simpa using congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hmem)
  · exact hq_ne (hmk_P.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hxR₀))

end MaxwellCalladine

section MaxwellCalladineInnerProduct

/-- **Inner-product / Hilbert-adjoint-kernel form of the symmetry-adapted Maxwell–Calladine
equation** on finite-dimensional inner product spaces over `𝕜` (`RCLike 𝕜`). -/
theorem IsIntertwining.eigenspace_one_relKerOrthogonalEndo_sub_kerAdjointEndo_eq
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {A : Module.End 𝕜 V} {B : Module.End 𝕜 W} {T : V →ₗ[𝕜] W}
    (hf : IsIntertwining A B T) {R₀ : Submodule 𝕜 V}
    (hR₀ : R₀ ≤ ker T) (hAR₀ : ∀ x ∈ R₀, A x ∈ R₀)
    (hAperp : ∀ x ∈ R₀ᗮ, A x ∈ R₀ᗮ)
    (hBperp : ∀ y ∈ (range T)ᗮ, B y ∈ (range T)ᗮ)
    {n : ℕ} (hn : 0 < n) (hA : A ^ n = 1) (hB : B ^ n = 1) :
    (Module.finrank 𝕜 ((hf.relKerOrthogonalEndo hAperp).eigenspace 1) : ℤ) -
      (Module.finrank 𝕜 ((T.kerAdjointEndo B hBperp).eigenspace 1) : ℤ) =
      (Module.finrank 𝕜 (A.eigenspace 1) : ℤ) -
        (Module.finrank 𝕜 (B.eigenspace 1) : ℤ) -
        (Module.finrank 𝕜 (Module.End.eigenspace (A.restrict hAR₀) 1) : ℤ) := by
  rw [← hf.conj_relKerEndo_eq_relKerOrthogonalEndo hR₀ hAR₀ hAperp,
    ← hf.conj_cokerEndo_eq_kerAdjointEndo hBperp,
    Module.End.eigenspace_conj, Module.End.eigenspace_conj,
    LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
  exact hf.eigenspace_one_relKerEndo_sub_cokerEndo_eq hR₀ hAR₀ hn hA hB

end MaxwellCalladineInnerProduct

section MaxwellCalladineWitness

/-- Active concrete witness on `(ℚ × ℚ) →ₗ[ℚ] ℚ` activating the hypotheses of
`LinearMap.IsIntertwining.exists_mem_ker_fixed_notMem_of_lt`. -/
theorem exists_maxwell_calladine_mode_rat :
    ∃ (A : Module.End ℚ (ℚ × ℚ)) (B : Module.End ℚ ℚ)
      (T : (ℚ × ℚ) →ₗ[ℚ] ℚ),
      IsIntertwining A B T ∧ A ^ 2 = 1 ∧ B ^ 2 = 1 ∧
      Module.finrank ℚ (B.eigenspace 1) +
        Module.finrank ℚ
          (Module.End.eigenspace
            (A.restrict (p := (⊥ : Submodule ℚ (ℚ × ℚ)))
              (fun _ hx ↦ hx.symm ▸ A.map_zero)) 1) <
        Module.finrank ℚ (A.eigenspace 1) ∧
      ∃ v : ℚ × ℚ, v ∈ ker T ∧ A v = v ∧ v ≠ 0 := by
  let A : Module.End ℚ (ℚ × ℚ) := (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  let B : Module.End ℚ ℚ := -1
  let T : (ℚ × ℚ) →ₗ[ℚ] ℚ := fst ℚ ℚ ℚ - snd ℚ ℚ ℚ
  have hf : IsIntertwining A B T := LinearMap.ext fun ⟨x, y⟩ ↦ by simp [A, B, T]
  have hA2 : A ^ 2 = 1 := LinearMap.ext fun ⟨x, y⟩ ↦ by simp [A, sq]
  have hB2 : B ^ 2 = 1 := LinearMap.ext fun u ↦ by simp [B, sq]
  have hB_bot : B.eigenspace 1 = ⊥ := by
    ext u
    simp only [Module.End.mem_eigenspace_iff, one_smul, Submodule.mem_bot]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hu : -u = u := by simpa [B] using h
    linarith
  have : Nontrivial ↥(A.eigenspace 1) :=
    ⟨⟨(1, 1), by simp [A]⟩, 0,
      fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Subtype.val) h)⟩
  have hlt :
      Module.finrank ℚ (B.eigenspace 1) +
        Module.finrank ℚ
          (Module.End.eigenspace
            (A.restrict (p := (⊥ : Submodule ℚ (ℚ × ℚ)))
              (fun _ hx ↦ hx.symm ▸ A.map_zero)) 1) <
        Module.finrank ℚ (A.eigenspace 1) := by
    rw [hB_bot, finrank_bot, Module.finrank_eq_zero_of_subsingleton, zero_add]
    exact Module.finrank_pos
  obtain ⟨v, hv_ker, hv_fix, hv_notMem⟩ :=
    hf.exists_mem_ker_fixed_notMem_of_lt (R₀ := ⊥) bot_le
      (fun _ hx ↦ hx.symm ▸ A.map_zero) two_pos hA2 hB2 hlt
  exact ⟨A, B, T, hf, hA2, hB2, hlt, v, hv_ker, hv_fix, by simpa using hv_notMem⟩

end MaxwellCalladineWitness

end LinearMap
