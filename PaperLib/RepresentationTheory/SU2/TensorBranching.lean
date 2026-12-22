module

public import PaperLib.RepresentationTheory.SU2.SatoTate
public import PaperLib.RepresentationTheory.SU2.Sl2StarRep
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.SU2.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Power

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import PaperLib.RepresentationTheory.Tensor.Power
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import TauCeti.RepresentationTheory.Rep.DirectSum.Character

/-!
# Spin-$1/2$ Tensor-Power $\mathfrak{sl}_2$ System and $\mathrm{SU}(2)$ Ballot Branching

This module instantiates `Sl2StarRep.IsSl2StarRep` on the $n$-site spin-$1/2$ Hilbert space
`EuclideanSpace ℂ (Fin n → Fin 2)` and establishes the Haar character multiplicity and
representation-level ballot branching law for $(\mathbb{C}^2)^{\otimes n}$:

1. **Collective spin-$1/2$ tensor operators (`Sl2StarRep`)**:
   the weight helper `Sl2StarRep.spinHalfSzWeight` and collective generators
   `Sl2StarRep.spinHalfTensorSz`, `Sl2StarRep.spinHalfTensorSp`, `Sl2StarRep.spinHalfTensorSm`,
   together with `Sl2StarRep.spinHalfTensorStarRep` (`IsSl2StarRep`), the exact binomial
   weight-space dimension `Sl2StarRep.finrank_eigenspace_spinHalfTensorSz`, the ballot
   highest-weight multiplicity `Sl2StarRep.finrank_sector_top_spinHalfTensor`, and explicit
   non-vacuity witnesses for $n = 2, 3, 4$.
2. **$\mathrm{SU}(2)$ Haar character multiplicities and ballot branching (`Sl2StarRep`)**:
   exact inner products of $(\mathrm{tr}\, g)^n$, `((symPower 1).tensorPower n).character`,
   and `(Representation.tensorPower ((TauCeti.stdRep ℂ 2).comp toGL) n).character` against
   `(symPower twoS).character`, together with the representation-level direct-sum isomorphisms
   `Sl2StarRep.nonempty_tensorPower_stdRep_equiv` and
   `Sl2StarRep.nonempty_tensorPower_symPower_one_equiv`.

## Main declarations

* `Sl2StarRep.spinHalfSzWeight`, `Sl2StarRep.spinHalfSzWeight_def`,
  `Sl2StarRep.spinHalfSzWeight_apply`: magnetic weight sum of a binary spin configuration.
* `Sl2StarRep.spinHalfTensorSz`, `Sl2StarRep.spinHalfTensorSp`, `Sl2StarRep.spinHalfTensorSm`,
  `Sl2StarRep.spinHalfTensorStarRep`: collective $\mathfrak{sl}_2$ $*$-representation on
  `EuclideanSpace ℂ (Fin n → Fin 2)`.
* `Sl2StarRep.finrank_eigenspace_spinHalfTensorSz`,
  `Sl2StarRep.finrank_sector_top_spinHalfTensor`: weight-space binomial formula and highest-weight
  ballot multiplicity on `EuclideanSpace ℂ (Fin n → Fin 2)`.
* `Sl2StarRep.finrank_sector_top_spinHalfTensor_two_zero`,
  `Sl2StarRep.spinHalfTensor_fin2_singlet_mem_sector`,
  `Sl2StarRep.finrank_sector_top_spinHalfTensor_three_one`,
  `Sl2StarRep.finrank_sector_top_spinHalfTensor_four_zero`: nontrivial $n = 2, 3, 4$ witnesses.
* `Sl2StarRep.integral_trace_pow_mul_conj_character_symPower`,
  `Sl2StarRep.integral_character_tensorPower_symPower_one_mul_conj`,
  `Sl2StarRep.integral_character_tensorPower_stdRep_mul_conj`,
  `Sl2StarRep.ballotMultiplicity_tensor_spin`: Haar character multiplicity formulas for
  $(\mathbb{C}^2)^{\otimes n}$.
* `Sl2StarRep.nonempty_tensorPower_stdRep_equiv`,
  `Sl2StarRep.nonempty_tensorPower_symPower_one_equiv`: representation-level ballot branching
  isomorphisms in `Sl2StarRep`.

## References

* Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling,
  *Solving one-body ensemble N-representability problems with spin*, arXiv:2412.01805 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate InnerProductSpace

namespace Sl2StarRep

section SpinHalfTensor

/-- Collective spin-projection weight `∑ i, (± 1/2)` of a spin-`1/2` configuration `σ`. -/
noncomputable def spinHalfSzWeight (n : ℕ) (σ : Fin n → Fin 2) : ℝ :=
  ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Definitional unfolding of `Sl2StarRep.spinHalfSzWeight`. -/
theorem spinHalfSzWeight_def (n : ℕ) :
    spinHalfSzWeight n = fun σ ↦ ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

/-- Pointwise evaluation of `Sl2StarRep.spinHalfSzWeight`. -/
@[simp, grind =]
theorem spinHalfSzWeight_apply (n : ℕ) (σ : Fin n → Fin 2) :
    spinHalfSzWeight n σ = ∑ i : Fin n, if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
  rfl

private def countDown {n : ℕ} (σ : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ σ i = 1).card

private theorem two_mul_spinHalfSzWeight {n : ℕ} (σ : Fin n → Fin 2) :
    2 * spinHalfSzWeight n σ = ((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) := by
  have hterm : ∀ i : Fin n,
      (if σ i = 0 then (1 : ℝ) else -1) = 1 - 2 * (if σ i = 1 then (1 : ℝ) else 0) :=
    fun i ↦ by
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]; norm_num
  have hsum :
      2 * spinHalfSzWeight n σ = ∑ i : Fin n, (if σ i = 0 then (1 : ℝ) else -1) := by
    rw [spinHalfSzWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, countDown]
  push_cast
  ring

/-- Collective spin-`z` operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSz (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ
  map_add' u v := by ext σ; simp [mul_add]
  map_smul' c v := by ext σ; simp; ring

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSz`. -/
theorem spinHalfTensorSz_def (n : ℕ) :
    (spinHalfTensorSz n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦ ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSz`. -/
@[simp, grind =]
theorem spinHalfTensorSz_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSz n v σ = ((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ := by
  rfl

/-- Collective raising operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSp (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSp`. -/
theorem spinHalfTensorSp_def (n : ℕ) :
    (spinHalfTensorSp n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSp`. -/
@[simp, grind =]
theorem spinHalfTensorSp_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSp n v σ =
      ∑ i : Fin n, if σ i = 0 then v (Function.update σ i 1) else 0 := by
  rfl

/-- Collective lowering operator on the `n`-site spin-`1/2` Hilbert space. -/
noncomputable def spinHalfTensorSm (n : ℕ) :
    EuclideanSpace ℂ (Fin n → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin n → Fin 2) where
  toFun v := WithLp.toLp 2 fun σ ↦
    ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0
  map_add' u v := by
    ext σ
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext σ
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Definitional unfolding of `Sl2StarRep.spinHalfTensorSm`. -/
theorem spinHalfTensorSm_def (n : ℕ) :
    (spinHalfTensorSm n :
        EuclideanSpace ℂ (Fin n → Fin 2) → EuclideanSpace ℂ (Fin n → Fin 2)) =
      fun v ↦ WithLp.toLp 2 fun σ ↦
        ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

/-- Coordinatewise action of `Sl2StarRep.spinHalfTensorSm`. -/
@[simp, grind =]
theorem spinHalfTensorSm_apply (n : ℕ) (v : EuclideanSpace ℂ (Fin n → Fin 2))
    (σ : Fin n → Fin 2) :
    spinHalfTensorSm n v σ =
      ∑ i : Fin n, if σ i = 1 then v (Function.update σ i 0) else 0 := by
  rfl

private def flipAt {n : ℕ} (i : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  invFun σ := Function.update σ i (if σ i = 0 then 1 else 0)
  left_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]
  right_inv σ := funext fun j ↦ by
    by_cases hj : j = i
    · subst hj
      rcases (by omega : σ j = 0 ∨ σ j = 1) with hi | hi <;> simp [hi]
    · simp [Function.update_of_ne hj]

private theorem spinHalfSzWeight_update {n : ℕ} (σ : Fin n → Fin 2) {i : Fin n} (b c : Fin 2)
    (hb : σ i = b) :
    spinHalfSzWeight n (Function.update σ i c) =
      spinHalfSzWeight n σ - (if b = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) +
        (if c = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) := by
  rw [spinHalfSzWeight_apply, spinHalfSzWeight_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ j ∈ Finset.univ.erase i,
      (if Function.update σ i c j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, (if σ j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, Function.update_self, hb]
  ring

/-- The $n$-site spin-$1/2$ operators form a Hermitian $\mathfrak{sl}_2$ $*$-representation. -/
theorem spinHalfTensorStarRep (n : ℕ) :
    IsSl2StarRep (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n) where
  sz_isSymmetric x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSz_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  sp_adjoint_sm x y := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, spinHalfTensorSp_apply,
      spinHalfTensorSm_apply]
    simp_rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (flipAt i) _ _ fun σ ↦ ?_
    rcases (by omega : σ i = 0 ∨ σ i = 1) with hσ | hσ
    · have hfl1 : flipAt i σ i = 1 := by simp [flipAt, hσ]
      have hfl2 : Function.update σ i 1 = flipAt i σ := by ext j; simp [flipAt, hσ]
      have hfl3 : Function.update (flipAt i σ) i 0 = σ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hσ]
        · simp [flipAt, Function.update_of_ne hj]
      simp [hσ, hfl1, hfl2, hfl3]
    · simp [hσ, show flipAt i σ i = 0 by simp [flipAt, hσ]]
  comm_sp_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      PiLp.smul_apply, smul_eq_mul, spinHalfTensorSp_apply, spinHalfTensorSm_apply,
      spinHalfTensorSz_apply, spinHalfSzWeight_apply, Complex.ofReal_sum, Finset.sum_mul]
    let off : Fin n → Fin n → ℂ := fun i j ↦
      if i = j then 0 else if σ i = 0 ∧ σ j = 1 then
        v (Function.update (Function.update σ i 1) j 0) else 0
    have hsp : (∑ i : Fin n, if σ i = 0 then ∑ j : Fin n,
        if Function.update σ i 1 j = 1 then
          v (Function.update (Function.update σ i 1) j 0) else 0 else 0) =
        (∑ i : Fin n, if σ i = 0 then v σ else 0) +
          ∑ i : Fin n, ∑ j : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : σ i = 0
      · have hsplit : ∀ f : Fin n → ℂ, ∑ j : Fin n, f j =
            f i + ∑ j : Fin n, if i = j then 0 else f j := fun f ↦ by
          rw [show f i = ∑ j : Fin n, if i = j then f i else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h0, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ i 1) i 0 = σ by
            ext k; by_cases hk : k = i <;> simp [hk, h0]]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h0, Function.update_of_ne (Ne.symm hij)]
      · simp [h0, off]
    have hsm : (∑ j : Fin n, if σ j = 1 then ∑ i : Fin n,
        if Function.update σ j 0 i = 0 then
          v (Function.update (Function.update σ j 0) i 1) else 0 else 0) =
        (∑ j : Fin n, if σ j = 1 then v σ else 0) +
          ∑ j : Fin n, ∑ i : Fin n, off i j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h1 : σ j = 1
      · have hsplit : ∀ f : Fin n → ℂ, ∑ i : Fin n, f i =
            f j + ∑ i : Fin n, if i = j then 0 else f i := fun f ↦ by
          rw [show f j = ∑ i : Fin n, if i = j then f j else 0 by simp,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j <;> simp [hij]
        simp only [h1, ↓reduceIte]
        rw [hsplit]
        congr 1
        · simp [show Function.update (Function.update σ j 0) j 1 = σ by
            ext k; by_cases hk : k = j <;> simp [hk, h1]]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · simp [hij, off]
          · simp [hij, off, h1, Function.update_comm hij]
      · simp [h1, off]
    rw [hsp, hsm, Finset.sum_comm (f := off)]
    have hsub : (∑ i : Fin n, if σ i = 0 then v σ else 0) -
        (∑ i : Fin n, if σ i = 1 then v σ else 0) =
        (2 : ℂ) * ∑ i : Fin n,
          ((if σ i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) : ℝ) : ℂ) * v σ := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (by omega : σ i = 0 ∨ σ i = 1) with hi | hi <;> simp [hi]
    rw [add_sub_add_comm, sub_self, add_zero, hsub]
  comm_sz_sp := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, spinHalfTensorSz_apply,
      spinHalfTensorSp_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : σ i = 0
    · simp only [h0, ↓reduceIte, spinHalfSzWeight_update σ 0 1 h0]
      push_cast
      ring
    · simp only [h0, ↓reduceIte, mul_zero, sub_self]
  comm_sz_sm := by
    ext v σ
    simp only [LinearMap.sub_apply, PiLp.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      PiLp.neg_apply, spinHalfTensorSz_apply, spinHalfTensorSm_apply, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : σ i = 1
    · simp only [h1, ↓reduceIte, spinHalfSzWeight_update σ 1 0 h1]
      push_cast
      ring
    · simp only [h1, ↓reduceIte, mul_zero, sub_self, neg_zero]

/-- Weight-space dimension of `(2 • spinHalfTensorSz n)` at `twoM : ℤ`. -/
theorem finrank_eigenspace_spinHalfTensorSz (n : ℕ) (twoM : ℤ) :
    Module.finrank ℂ (Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ)) =
      if 0 ≤ (n : ℤ) - twoM ∧ Even ((n : ℤ) - twoM) then
        n.choose (((n : ℤ) - twoM).toNat / 2)
      else 0 := by
  let S := { σ : Fin n → Fin 2 // ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM }
  have hmem : ∀ v : EuclideanSpace ℂ (Fin n → Fin 2),
      v ∈ Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ↔
        ∀ σ : Fin n → Fin 2, ((n : ℤ) - 2 * (countDown σ : ℤ)) ≠ twoM → v σ = 0 := by
    intro v
    rw [Module.End.mem_eigenspace_iff, PiLp.ext_iff]
    refine forall_congr' fun σ ↦ ?_
    have hdiag : ((2 : ℂ) • spinHalfTensorSz n) v σ =
        (((n : ℤ) - 2 * (countDown σ : ℤ) : ℤ) : ℂ) * v σ := by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, spinHalfTensorSz_apply, smul_eq_mul]
      rw [show (2 : ℂ) * (((spinHalfSzWeight n σ : ℝ) : ℂ) * v σ) =
        (((2 * spinHalfSzWeight n σ : ℝ) : ℂ)) * v σ by push_cast; ring,
        two_mul_spinHalfSzWeight]
      push_cast
      rfl
    rw [hdiag, PiLp.smul_apply, smul_eq_mul]
    refine ⟨fun h heq ↦ ?_, fun h ↦ by
      by_cases heq : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
      · rw [heq]
      · simp [h heq]⟩
    have hdiff : ((((n : ℤ) - 2 * (countDown σ : ℤ) - twoM : ℤ) : ℂ)) * v σ = 0 := by
      rw [Int.cast_sub, sub_mul, h, sub_self]
    exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr heq))
  let e : Module.End.eigenspace ((2 : ℂ) • spinHalfTensorSz n) (twoM : ℂ) ≃ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v σ ↦ v.val σ.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦
        ⟨WithLp.toLp 2 fun σ ↦ if hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM then
          f ⟨σ, hs⟩ else 0, (hmem _).mpr fun σ hne ↦ by simp [hne]⟩
      left_inv := fun v ↦ Subtype.ext <| PiLp.ext fun σ ↦ by
        by_cases hs : ((n : ℤ) - 2 * (countDown σ : ℤ)) = twoM
        · simp [hs]
        · simp [hs, (hmem v.val).mp v.property σ hs]
      right_inv := fun f ↦ funext fun ⟨σ, hs⟩ ↦ by simp [hs] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  split_ifs with hpar
  · let k := ((n : ℤ) - twoM).toNat / 2
    have hk : twoM = (n : ℤ) - 2 * (k : ℤ) := by rcases hpar.2 with ⟨r, hr⟩; omega
    let equiv : S ≃ (Finset.univ.powersetCard k : Finset (Finset (Fin n))) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨Finset.univ.filter fun i ↦ σ i = 1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by change countDown σ = k; omega⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨fun i ↦ if i ∈ s then 1 else 0, by
          have hcd : countDown (fun i ↦ if i ∈ s then 1 else 0) = s.card := by
            simp only [countDown]
            congr 1
            ext i
            simp
          rw [hcd, (Finset.mem_powersetCard.mp hs).2, ← hk]⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| funext fun i ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h1
          · exact h1.symm
          · exact Fin.ext (by omega)
        right_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by ext i; simp }
    rw [Fintype.card_congr equiv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨σ, hσ⟩ ↦ hpar
      ⟨by have hcd_le : countDown σ ≤ n := by
            simpa [countDown] using
              Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ σ i = 1)
          omega, ⟨(countDown σ : ℤ), by omega⟩⟩⟩

/-- Highest-weight dimension in the `n`-site spin-`1/2` system equals the ballot multiplicity. -/
theorem finrank_sector_top_spinHalfTensor (n twoS : ℕ) :
    Module.finrank ℂ
        (sector (spinHalfTensorSz n) (spinHalfTensorSp n) (spinHalfTensorSm n)
          twoS (twoS : ℤ)) =
      if twoS ≤ n ∧ Even (n - twoS) then
        TauCeti.SU2.ballotMultiplicity n ((n - twoS) / 2)
      else 0 := by
  have hrn := (spinHalfTensorStarRep n).finrank_sector_top_add_finrank_eigenspace twoS
  have hw0 := finrank_eigenspace_spinHalfTensorSz n (twoS : ℤ)
  have hw2 := finrank_eigenspace_spinHalfTensorSz n ((twoS : ℤ) + 2)
  rw [show (twoS : ℂ) + 2 = (((twoS : ℤ) + 2 : ℤ) : ℂ) by push_cast; rfl,
    show (twoS : ℂ) = ((twoS : ℤ) : ℂ) by norm_cast] at hrn
  rw [hw0, hw2] at hrn
  split_ifs with hpar
  · have hcond0 : 0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS) := by
      rcases hpar.2 with ⟨r, hr⟩
      exact ⟨by omega, ⟨r, by omega⟩⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond0 h),
      show ((n : ℤ) - twoS).toNat / 2 = (n - twoS) / 2 by omega] at hrn
    rcases eq_or_ne twoS n with hEq | hne
    · subst twoS
      have hcond2 : ¬ (0 ≤ (n : ℤ) - ((n : ℤ) + 2) ∧ Even ((n : ℤ) - ((n : ℤ) + 2))) := by
        intro h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond2)] at hrn
      simp only [Nat.sub_self, Nat.zero_div, Nat.choose_zero_right, add_zero] at hrn
      rw [Nat.sub_self, Nat.zero_div, TauCeti.SU2.ballotMultiplicity_zero]
      omega
    · have hlt : twoS < n := lt_of_le_of_ne hpar.1 hne
      have hcond2 :
          0 ≤ (n : ℤ) - ((twoS : ℤ) + 2) ∧ Even ((n : ℤ) - ((twoS : ℤ) + 2)) := by
        rcases hpar.2 with ⟨r, hr⟩
        exact ⟨by omega, ⟨r - 1, by omega⟩⟩
      have hkpos : 1 ≤ (n - twoS) / 2 := by rcases hpar.2 with ⟨r, hr⟩; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h),
        show ((n : ℤ) - ((twoS : ℤ) + 2)).toNat / 2 = (n - twoS) / 2 - 1 by omega,
        hk, Nat.add_sub_cancel, ← hk] at hrn
      rw [hk, TauCeti.SU2.ballotMultiplicity_succ, ← hk]
      omega
  · have hcond0 : ¬ (0 ≤ (n : ℤ) - twoS ∧ Even ((n : ℤ) - twoS)) := by
      rintro ⟨h0, ⟨r, hr⟩⟩
      exact hpar ⟨by omega, ⟨r.toNat, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond0)] at hrn
    omega

/-- Nontrivial `Fin 2` witness: the spin-`0` singlet sector has dimension `1`. -/
theorem finrank_sector_top_spinHalfTensor_two_zero :
    Module.finrank ℂ
        (sector (spinHalfTensorSz 2) (spinHalfTensorSp 2) (spinHalfTensorSm 2) 0 0) = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, finrank_sector_top_spinHalfTensor]
  simp only [TauCeti.SU2.ballotMultiplicity_succ]
  decide

/-- Explicit nonzero singlet witness `|01⟩ - |10⟩` in `sector ... 0 0` for `n = 2`. -/
theorem spinHalfTensor_fin2_singlet_mem_sector :
    let ψ : EuclideanSpace ℂ (Fin 2 → Fin 2) := WithLp.toLp 2 fun σ ↦
      if σ 0 = 0 ∧ σ 1 = 1 then 1 else if σ 0 = 1 ∧ σ 1 = 0 then -1 else 0
    ψ ≠ 0 ∧ ψ ∈ sector (spinHalfTensorSz 2) (spinHalfTensorSp 2) (spinHalfTensorSm 2) 0 0 := by
  intro ψ
  refine ⟨fun h0 ↦ ?_, ((spinHalfTensorStarRep 2).mem_sector_top_iff_sp_eq_zero).mpr ⟨?_, ?_⟩⟩
  · have hval := congrArg (fun x : EuclideanSpace ℂ (Fin 2 → Fin 2) ↦ x ![0, 1]) h0
    simp [ψ] at hval
  · ext σ
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1 <;>
      simp [ψ, spinHalfTensorSp_apply, Fin.sum_univ_two, Function.update, h0, h1]
  · ext σ
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
      rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1 <;>
      simp [ψ, spinHalfTensorSz_apply, spinHalfSzWeight_apply, Fin.sum_univ_two, h0, h1]

/-- Nontrivial `Fin 3` witness: spin-`1/2` in three sites has multiplicity `2`. -/
theorem finrank_sector_top_spinHalfTensor_three_one :
    Module.finrank ℂ
        (sector (spinHalfTensorSz 3) (spinHalfTensorSp 3) (spinHalfTensorSm 3) 1 1) = 2 := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, finrank_sector_top_spinHalfTensor]
  simp only [TauCeti.SU2.ballotMultiplicity_succ]
  decide

/-- Nontrivial `Fin 4` witness: spin-`0` in four sites has multiplicity `2`. -/
theorem finrank_sector_top_spinHalfTensor_four_zero :
    Module.finrank ℂ
        (sector (spinHalfTensorSz 4) (spinHalfTensorSp 4) (spinHalfTensorSm 4) 0 0) = 2 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, finrank_sector_top_spinHalfTensor]
  simp only [TauCeti.SU2.ballotMultiplicity_succ]
  decide

end SpinHalfTensor

section BallotBranching

open MeasureTheory TauCeti TauCeti.SU2
open scoped DirectSum TensorProduct

/-- **Haar character multiplicity formula** for `(ℂ²)^{⊗ n}` against `(symPower twoS).character`. -/
theorem integral_trace_pow_mul_conj_character_symPower (n twoS : ℕ) :
    ∫ g : SU2, (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n *
        (starRingEnd ℂ) ((symPower twoS).character g) ∂haarProb SU2 =
      if twoS ≤ n ∧ Even (n - twoS) then
        (ballotMultiplicity n ((n - twoS) / 2) : ℂ)
      else 0 := by
  simp_rw [trace_pow_eq_sum_ballotMultiplicity, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_finsetSum (Finset.range (n / 2 + 1))
    (f := fun k g ↦ (ballotMultiplicity n k : ℂ) *
      ((symPower (n - 2 * k)).character g * (starRingEnd ℂ) ((symPower twoS).character g)))
    fun k _ ↦ (continuous_const.mul ((continuous_character_symPower _).mul
      (Complex.continuous_conj.comp
        (continuous_character_symPower _)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_const_mul, integral_character_symPower_mul_conj]
  split_ifs with hpar
  · let k₀ := (n - twoS) / 2
    have hk₀_lt : k₀ ∈ Finset.range (n / 2 + 1) := by
      rw [Finset.mem_range]
      rcases hpar.2 with ⟨r, hr⟩
      omega
    rw [Finset.sum_eq_single k₀]
    · dsimp only [k₀]
      simp [show n - 2 * ((n - twoS) / 2) = twoS by rcases hpar.2 with ⟨r, hr⟩; omega]
    · intro k hk hne
      have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero]
    · exact fun h ↦ absurd hk₀_lt h
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    have hne : n - 2 * k ≠ twoS := fun heq ↦ hpar ⟨by omega, ⟨k, by omega⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- **Tensor-power character inner product** for `(symPower 1).tensorPower n`. -/
theorem integral_character_tensorPower_symPower_one_mul_conj (n twoS : ℕ) :
    ∫ g : SU2, ((symPower 1).tensorPower n).character g *
        (starRingEnd ℂ) ((symPower twoS).character g) ∂haarProb SU2 =
      if twoS ≤ n ∧ Even (n - twoS) then
        (ballotMultiplicity n ((n - twoS) / 2) : ℂ)
      else 0 := by
  simp_rw [Representation.char_tensorPower, character_symPower_one_eq_trace]
  exact integral_trace_pow_mul_conj_character_symPower n twoS

private theorem character_stdRep_comp_toGL (g : SU2) :
    Representation.character ((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _) g =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← coe_toGL g, ← TauCeti.char_stdRep]
  rfl

/-- **Tensor-power character inner product** for `(TauCeti.stdRep ℂ 2).comp toGL`. -/
theorem integral_character_tensorPower_stdRep_mul_conj (n twoS : ℕ) :
    ∫ g : SU2, (Representation.tensorPower ((TauCeti.stdRep ℂ 2).comp toGL) n).character g *
        (starRingEnd ℂ) ((symPower twoS).character g) ∂haarProb SU2 =
      if twoS ≤ n ∧ Even (n - twoS) then
        (ballotMultiplicity n ((n - twoS) / 2) : ℂ)
      else 0 := by
  simp_rw [Representation.char_tensorPower]
  have htr : ∀ g : SU2,
      Representation.character ((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _) g =
        Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := character_stdRep_comp_toGL
  simp_rw [htr]
  exact integral_trace_pow_mul_conj_character_symPower n twoS

/-- Positivity and binomial-difference formula for `ballotMultiplicity n ((n - twoS) / 2)`. -/
theorem ballotMultiplicity_tensor_spin (n twoS : ℕ) (hle : twoS ≤ n) (heven : Even (n - twoS)) :
    0 < ballotMultiplicity n ((n - twoS) / 2) ∧
      ballotMultiplicity n ((n - twoS) / 2) =
        if twoS = n then 1
        else n.choose ((n - twoS) / 2) - n.choose ((n - twoS) / 2 - 1) := by
  refine ⟨ballotMultiplicity_pos (by omega), ?_⟩
  rw [ballotMultiplicity_def]
  rcases heven with ⟨r, hr⟩
  split_ifs <;> first | rfl | omega

private noncomputable def stdTensorPowerModel (n : ℕ) :
    ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin n → Fin 2)) :=
  .ofMonoidHom
    { toFun g :=
        LinearMap.toContinuousLinearMap
          { toFun v := WithLp.toLp 2 fun σ : Fin n → Fin 2 ↦
              ∑ τ : Fin n → Fin 2,
                (∏ i : Fin n, (g : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i)) * v τ
            map_add' u v := by ext σ; simp [mul_add, Finset.sum_add_distrib]
            map_smul' c v := by
              ext σ
              simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              ring }
      map_one' := by
        ext v σ
        change (∑ τ : Fin n → Fin 2, (∏ i : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i)) *
          v τ) = v σ
        rw [Finset.sum_eq_single σ]
        · simp
        · intro τ _ hne
          obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
            by_contra! hall
            exact hne (funext fun i ↦ (hall i).symm)
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ σ) h
      map_mul' g h := by
        ext v σ
        change (∑ τ : Fin n → Fin 2,
          (∏ i : Fin n, ((g : Matrix (Fin 2) (Fin 2) ℂ) *
            (h : Matrix (Fin 2) (Fin 2) ℂ)) (σ i) (τ i)) * v τ) =
          ∑ ρ : Fin n → Fin 2, (∏ i : Fin n, (g : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (ρ i)) *
            ∑ τ : Fin n → Fin 2, (∏ i : Fin n, (h : Matrix (Fin 2) (Fin 2) ℂ) (ρ i) (τ i)) * v τ
        simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
        simp_rw [Finset.prod_mul_distrib, mul_assoc] }

private theorem continuous_stdTensorPowerModel (n : ℕ) : Continuous (stdTensorPowerModel n) := by
  refine continuous_clm_apply.2 fun v ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n → Fin 2 ↦ ℂ)).comp (continuous_pi fun σ ↦ ?_)
  induction (Finset.univ : Finset (Fin n → Fin 2)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert τ s hτ ih =>
      simp only [Finset.sum_insert hτ]
      refine Continuous.add (Continuous.mul ?_ continuous_const) ih
      clear ih
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert i t hi ihp =>
          simp only [Finset.prod_insert hi]
          refine Continuous.mul ?_ ihp
          exact (continuous_apply (τ i)).comp ((continuous_apply (σ i)).comp continuous_subtypeVal)

private noncomputable def stdTensorPowerEquiv (n : ℕ) :
    (Representation.tensorPower
      (((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _)) n).Equiv
      (stdTensorPowerModel n).toRepresentation :=
  let b := Basis.piTensorProduct fun _ : Fin n ↦ Pi.basisFun ℂ (Fin 2)
  let e := b.equiv (EuclideanSpace.basisFun (Fin n → Fin 2) ℂ).toBasis (Equiv.refl _)
  Representation.Equiv.mk e fun g ↦ b.ext fun τ ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hL : (Representation.tensorPower
        ((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _) n g) (b τ) =
        ∑ σ : Fin n → Fin 2,
          (∏ i : Fin n, (g : Matrix (Fin 2) (Fin 2) ℂ) (σ i) (τ i)) • b σ := by
      rw [Representation.tensorPower_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
        ← b.sum_repr (PiTensorProduct.tprod ℂ _)]
      refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· • b σ) ?_
      rw [Basis.piTensorProduct_repr_tprod_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Pi.basisFun_repr, MonoidHom.comp_apply, TauCeti.stdRep_apply_apply, coe_toGL,
        Pi.basisFun_apply, Matrix.mulVec_single]
      simp only [Pi.smul_apply, MulOpposite.op_one, one_smul, Matrix.col_apply]
    rw [hL, map_sum, show e (b τ) = EuclideanSpace.basisFun (Fin n → Fin 2) ℂ τ by
      simp [e, Module.Basis.equiv_apply]]
    ext ρ
    have heval : ∀ σ, (e (b σ)) ρ = if ρ = σ then 1 else 0 := fun σ ↦ by
      rw [show e (b σ) = EuclideanSpace.basisFun (Fin n → Fin 2) ℂ σ by
        simp [e, Module.Basis.equiv_apply], EuclideanSpace.basisFun_apply]
      exact PiLp.single_apply 2 ℂ σ 1 ρ
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul, heval,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change _ = ∑ σ : Fin n → Fin 2,
      (∏ i : Fin n, (g : Matrix (Fin 2) (Fin 2) ℂ) (ρ i) (σ i)) *
        (EuclideanSpace.basisFun (Fin n → Fin 2) ℂ τ) σ
    rw [Finset.sum_eq_single τ]
    · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, ↓reduceIte, mul_one]
    · intro σ _ hne
      simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, hne, ↓reduceIte, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ τ) h

private noncomputable def contPiSymPower {ι : Type*} (d : ι → ℕ) :
    ContRepresentation ℂ SU2 (∀ i, EuclideanSpace ℂ (Fin (d i + 1))) :=
  .ofMonoidHom
    { toFun g :=
        ContinuousLinearMap.pi fun i ↦ symPowerModel (d i) g ∘L ContinuousLinearMap.proj i
      map_one' := by ext x i; simp
      map_mul' g h := by ext x i; simp }

private theorem continuous_contPiSymPower {ι : Type*} [Finite ι] (d : ι → ℕ) :
    Continuous (contPiSymPower d) := by
  cases nonempty_fintype ι
  refine continuous_clm_apply.2 fun x ↦ continuous_pi fun i ↦
    (continuous_clm_apply.1 (continuous_symPowerModel (d i)) (x i)).congr fun _ ↦ rfl

private noncomputable def directSumSymPowerModelEquivPi {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    (Representation.directSum fun i ↦ (symPowerModel (d i)).toRepresentation).Equiv
      (contPiSymPower d).toRepresentation :=
  Representation.Equiv.mk
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i ↦ EuclideanSpace ℂ (Fin (d i + 1)))
    fun g ↦ LinearMap.ext fun x ↦ funext fun j ↦ by
      have h := LinearMap.congr_fun
        (Representation.conj_directSum_linearEquivFunOnFintype
          (fun i ↦ (symPowerModel (d i)).toRepresentation) g)
        (DirectSum.linearEquivFunOnFintype ℂ ι _ x)
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply] at h
      exact congrFun h j

private noncomputable def directSumSymPowerCongr {ι : Type*} [DecidableEq ι] (d : ι → ℕ) :
    (Representation.directSum fun i ↦ symPower (d i)).Equiv
      (Representation.directSum fun i ↦ (symPowerModel (d i)).toRepresentation) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap
      (DirectSum.lmap fun i ↦ (symPowerModelEquiv (d i)).toLinearMap)
      (DirectSum.lmap fun i ↦ (symPowerModelEquiv (d i)).symm.toLinearMap)
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, Representation.Equiv.coe_toLinearMap,
          LinearMap.id_apply, (symPowerModelEquiv (d i)).apply_symm_apply])
      (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, DirectSum.lmap_lof, Representation.Equiv.coe_toLinearMap,
          LinearMap.id_apply, (symPowerModelEquiv (d i)).symm_apply_apply]))
    fun g ↦ DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun v ↦ by
      have hi := LinearMap.congr_fun
        ((symPowerModelEquiv (d i)).toIntertwiningMap.isIntertwining' g) v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap,
        Representation.directSum_apply, DirectSum.lmap_lof]
      exact congrArg (DirectSum.lof ℂ ι (fun j ↦ EuclideanSpace ℂ (Fin (d j + 1))) i) hi

/-- **Ballot branching of `(ℂ²)^{⊗ n}`** (representation-level isomorphism for `stdRep`). -/
theorem nonempty_tensorPower_stdRep_equiv (n : ℕ) :
    Nonempty ((Representation.tensorPower
      (((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _)) n).Equiv
      (Representation.directSum
        fun p : Σ k : Fin (n / 2 + 1), Fin (ballotMultiplicity n k.val) ↦
          symPower (n - 2 * p.1.val))) := by
  let ι := Σ k : Fin (n / 2 + 1), Fin (ballotMultiplicity n k.val)
  let d : ι → ℕ := fun p ↦ n - 2 * p.1.val
  let πL := stdTensorPowerModel n
  let πR := contPiSymPower d
  have hπL : Continuous πL := continuous_stdTensorPowerModel n
  have hπR : Continuous πR := continuous_contPiSymPower d
  have hchar : ∀ g : SU2, ContRepresentation.character πL hπL g =
      ContRepresentation.character πR hπR g := fun g ↦ by
    have hL : ContRepresentation.character πL hπL g =
        (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) ^ n := by
      rw [congrFun (ContRepresentation.coe_character πL hπL) g,
        ← congrFun (Representation.char_iso (stdTensorPowerEquiv n)) g,
        Representation.char_tensorPower, character_stdRep_comp_toGL]
    have hR : ContRepresentation.character πR hπR g =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (ballotMultiplicity n k : ℂ) * (symPower (n - 2 * k)).character g := by
      rw [congrFun (ContRepresentation.coe_character πR hπR) g,
        ← congrFun (Representation.char_iso (directSumSymPowerModelEquivPi d)) g,
        Representation.char_directSum]
      have hterm : ∑ p : ι, (symPowerModel (d p)).toRepresentation.character g =
          ∑ p : ι, (symPower (d p)).character g :=
        Finset.sum_congr rfl fun p _ ↦
          (congrFun (Representation.char_iso (symPowerModelEquiv (d p))) g).symm
      rw [hterm, Fintype.sum_sigma]
      dsimp only [d]
      rw [show (∑ x : Fin (n / 2 + 1), ∑ _y : Fin (ballotMultiplicity n x.val),
          (symPower (n - 2 * x.val)).character g) =
          ∑ x : Fin (n / 2 + 1),
            (ballotMultiplicity n x.val : ℂ) * (symPower (n - 2 * x.val)).character g from
        Finset.sum_congr rfl fun x _ ↦ by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]]
      exact Fin.sum_univ_eq_sum_range
        (fun k ↦ (ballotMultiplicity n k : ℂ) * (symPower (n - 2 * k)).character g) (n / 2 + 1)
    rw [hL, hR, trace_pow_eq_sum_ballotMultiplicity]
  obtain ⟨emid⟩ := (nonempty_equiv_iff_character_eq πL hπL πR hπR).mpr hchar
  exact ⟨(stdTensorPowerEquiv n).trans
    (emid.trans ((directSumSymPowerModelEquivPi d).symm.trans (directSumSymPowerCongr d).symm))⟩

/-- **Ballot branching of `(Sym¹(ℂ²))^{⊗ n}`** (representation-level isomorphism). -/
theorem nonempty_tensorPower_symPower_one_equiv (n : ℕ) :
    Nonempty (((symPower 1).tensorPower n).Equiv
      (Representation.directSum
        fun p : Σ k : Fin (n / 2 + 1), Fin (ballotMultiplicity n k.val) ↦
          symPower (n - 2 * p.1.val))) := by
  have h1 : Nonempty ((symPower 1).Equiv
      (((TauCeti.stdRep ℂ 2).comp toGL : Representation ℂ SU2 _))) := by
    have hchar : ∀ g : SU2, ContRepresentation.character (symPowerModel 1)
        (continuous_symPowerModel 1) g =
        ContRepresentation.character (stdTensorPowerModel 1)
          (continuous_stdTensorPowerModel 1) g := fun g ↦ by
      rw [congrFun (ContRepresentation.coe_character (symPowerModel 1) _) g,
        ← congrFun (Representation.char_iso (symPowerModelEquiv 1)) g,
        character_symPower_one_eq_trace,
        congrFun (ContRepresentation.coe_character (stdTensorPowerModel 1) _) g,
        ← congrFun (Representation.char_iso (stdTensorPowerEquiv 1)) g,
        Representation.char_tensorPower, pow_one, character_stdRep_comp_toGL]
    obtain ⟨e⟩ := (nonempty_equiv_iff_character_eq _ _ _ _).mpr hchar
    exact ⟨(symPowerModelEquiv 1).trans
      (e.trans ((stdTensorPowerEquiv 1).symm.trans (Representation.tensorPowerOneEquiv _)))⟩
  obtain ⟨e1⟩ := h1
  obtain ⟨en⟩ := nonempty_tensorPower_stdRep_equiv n
  exact ⟨(Representation.Equiv.tensorPower e1 n).trans en⟩

end BallotBranching

end Sl2StarRep
