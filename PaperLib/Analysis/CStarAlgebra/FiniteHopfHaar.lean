module

public import PaperLib.Algebra.HopfAlgebra.Maschke
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Examples
public import TauCeti.Analysis.StarAlgebra.GNS.FiniteDimensional
public import TauCeti.Analysis.StarAlgebra.GNS.Hopf

import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.KacTraciality
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.HopfAlgebra.Frobenius
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.CStarAlgebra.State.Space
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Van Daele's Haar State and Kac Antipode on Finite Hopf $C^*$-Algebras

Following A. Van Daele, *The Haar measure on finite quantum groups*, Proc. Amer. Math. Soc. 125
(1997), 3489–3500, and S. L. Woronowicz, *Compact matrix pseudogroups*, Comm. Math. Phys. 111
(1987), 613–665, this module establishes:

1. **Tensor products of positive $*$-functionals** (`TauCeti.StarPositiveFunctional.tensorProduct`)
   via Gram matrix factorization, together with preservation of GNS faithfulness
   (`TauCeti.StarPositiveFunctional.nullSubmodule_tensorProduct_eq_bot`).
2. **Normalized self-adjoint two-sided integral projections**
   (`HopfAlgebra.cstarIntegralProj`), Maschke semisimplicity
   (`HopfAlgebra.isSemisimpleRing_of_finiteHopfCStar`), and unimodularity
   (`HopfAlgebra.isUnimodular_of_finiteHopfCStar`) for finite Hopf $C^*$-algebras.
3. **Van Daele's Haar state theorem** (`HopfAlgebra.existsUnique_isHaarState_of_finiteHopfCStar`,
   `HopfAlgebra.finiteHaarState`), proving existence, uniqueness, two-sided slice invariance,
   antipode invariance, and faithfulness (`HopfAlgebra.nullSubmodule_finiteHaarState`).
4. **Kac antipode involutivity and traciality** (`HopfAlgebra.isKacAntipode_of_finiteHopfCStar`,
   `HopfAlgebra.antipode_antipode_of_finiteHopfCStar`,
   `HopfAlgebra.antipode_star_of_finiteHopfCStar`,
   `HopfAlgebra.inverseAntipode_eq_antipode_of_finiteHopfCStar`,
   `HopfAlgebra.finiteHaarState_mul_comm`), plus the non-commutative finite group algebra witness
   $\mathbb{C}[S_3]$ (`HopfAlgebra.exists_noncomm_finiteHopfCStar_permFin3`).

## Main declarations

* `TauCeti.StarPositiveFunctional.tensorProduct`,
  `TauCeti.StarPositiveFunctional.nullSubmodule_tensorProduct_eq_bot`,
  `TauCeti.StarPositiveFunctional.tensorProduct_star_mul_self_eq_zero_iff`.
* `HopfAlgebra.exists_cstarIntegralProj_of_finiteHopfCStar`, `HopfAlgebra.cstarIntegralProj`,
  `HopfAlgebra.cstarIntegralProj_spec`, `HopfAlgebra.isSemisimpleRing_of_finiteHopfCStar`,
  `HopfAlgebra.isUnimodular_of_finiteHopfCStar`.
* `HopfAlgebra.existsUnique_isHaarState_of_finiteHopfCStar`, `HopfAlgebra.finiteHaarState`,
  `HopfAlgebra.finiteHaarState_isHaarState`, `HopfAlgebra.hasHaarState_of_finiteHopfCStar`,
  `HopfAlgebra.nullSubmodule_finiteHaarState`.
* `HopfAlgebra.isKacAntipode_of_finiteHopfCStar`,
  `HopfAlgebra.antipode_antipode_of_finiteHopfCStar`,
  `HopfAlgebra.antipode_star_of_finiteHopfCStar`,
  `HopfAlgebra.inverseAntipode_eq_antipode_of_finiteHopfCStar`,
  `HopfAlgebra.finiteHaarState_mul_comm`,
  `HopfAlgebra.exists_noncomm_finiteHopfCStar_permFin3`.

## References

* Ming Liu, Li Ning Jiang, Guo Sheng Zhang, *Pairing and Quantum Double of Finite Hopf
  C*-Algebras*, arXiv:0908.1046 (2009) (source licensed under CC BY 3.0).
-/

public section

open scoped ComplexOrder TensorProduct Coalgebra

/-! ### 1. Tensor Products of Positive $*$-Functionals -/

namespace TauCeti.StarPositiveFunctional

section TensorProduct

variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

/-- Tensor product `φA ⊗ φB : StarPositiveFunctional (A ⊗[ℂ] B)` extending
`a ⊗ₜ[ℂ] b ↦ φA a * φB b`, with algebraic positivity proved via Gram matrix factorization. -/
noncomputable def tensorProduct (φA : StarPositiveFunctional A) (φB : StarPositiveFunctional B) :
    StarPositiveFunctional (A ⊗[ℂ] B) where
  toLinearMap := LinearMap.mul' ℂ ℂ ∘ₗ _root_.TensorProduct.map φA.toLinearMap φB.toLinearMap
  square_nonneg x := by
    classical
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (R := ℂ) x
    let ι := s
    let a : ι → A := fun i ↦ i.val.1
    let b : ι → B := fun i ↦ i.val.2
    have hx : x = ∑ i : ι, a i ⊗ₜ[ℂ] b i := by
      rw [hs, ← Finset.sum_attach s fun p ↦ p.1 ⊗ₜ[ℂ] p.2]
      rfl
    let G : Matrix ι ι ℂ := Matrix.of fun i j ↦ φA (star (a i) * a j)
    have hG_herm : G.IsHermitian := by
      ext i j
      simp [G, φA.star_apply_star_mul]
    have hG_psd : G.PosSemidef := by
      refine ⟨hG_herm, fun v ↦ ?_⟩
      let u : A := v.sum fun i vi ↦ vi • a i
      have hsum : (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * G i j * vj) = φA (star u * u) := by
        simp only [u, Finsupp.sum, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum,
          smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul, G, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum]
      exact φA.square_nonneg u
    obtain ⟨P, hP⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG_psd
    have hG_entry (i j : ι) : φA (star (a i) * a j) = ∑ k : ι, star (P k i) * P k j := by
      simpa [G, Matrix.mul_apply] using congrFun (congrFun hP i) j
    have hLHS : (LinearMap.mul' ℂ ℂ ∘ₗ _root_.TensorProduct.map φA.toLinearMap φB.toLinearMap)
        (star x * x) =
        ∑ k : ι, ∑ i : ι, ∑ j : ι, star (P k i) * P k j * φB (star (b i) * b j) := by
      rw [hx]
      simp only [star_sum, TensorProduct.star_tmul, Finset.sum_mul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, map_sum, LinearMap.comp_apply,
        _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, toLinearMap_apply]
      calc ∑ j : ι, ∑ i : ι, φA (star (a i) * a j) * φB (star (b i) * b j)
          = ∑ j : ι, ∑ i : ι, ∑ k : ι, star (P k i) * P k j * φB (star (b i) * b j) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hG_entry i j, Finset.sum_mul]
        _ = ∑ j : ι, ∑ k : ι, ∑ i : ι, star (P k i) * P k j * φB (star (b i) * b j) :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
        _ = ∑ k : ι, ∑ j : ι, ∑ i : ι, star (P k i) * P k j * φB (star (b i) * b j) :=
              Finset.sum_comm
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, star (P k i) * P k j * φB (star (b i) * b j) :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    have hRHS : (∑ k : ι, φB (star (∑ i : ι, P k i • b i) * (∑ j : ι, P k j • b j))) =
        ∑ k : ι, ∑ i : ι, ∑ j : ι, star (P k i) * P k j * φB (star (b i) * b j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hLHS, ← hRHS]
    exact Finset.sum_induction (fun k ↦ φB (star (∑ i : ι, P k i • b i) * (∑ j : ι, P k j • b j)))
      (fun z ↦ 0 ≤ z) (fun _ _ ha hb ↦ add_nonneg ha hb) le_rfl fun k _ ↦ φB.square_nonneg _

/-- Definitional unfolding of the linear map underlying
`TauCeti.StarPositiveFunctional.tensorProduct`. -/
theorem tensorProduct_def (φA : StarPositiveFunctional A) (φB : StarPositiveFunctional B) :
    (φA.tensorProduct φB).toLinearMap =
      LinearMap.mul' ℂ ℂ ∘ₗ _root_.TensorProduct.map φA.toLinearMap φB.toLinearMap := by rfl

/-- Evaluation of `TauCeti.StarPositiveFunctional.tensorProduct` on a pure tensor `a ⊗ₜ[ℂ] b`. -/
@[simp, grind =]
theorem tensorProduct_tmul (φA : StarPositiveFunctional A) (φB : StarPositiveFunctional B)
    (a : A) (b : B) : φA.tensorProduct φB (a ⊗ₜ[ℂ] b) = φA a * φB b := by rfl

/-- Evaluation of `(φA.tensorProduct φB).toLinearMap` on a pure tensor `a ⊗ₜ[ℂ] b`. -/
theorem tensorProduct_toLinearMap_tmul (φA : StarPositiveFunctional A)
    (φB : StarPositiveFunctional B) (a : A) (b : B) :
    (φA.tensorProduct φB).toLinearMap (a ⊗ₜ[ℂ] b) = φA a * φB b := by rfl

/-- Faithfulness (`nullSubmodule = ⊥`) is preserved under `StarPositiveFunctional.tensorProduct`. -/
theorem nullSubmodule_tensorProduct_eq_bot {φA : StarPositiveFunctional A}
    {φB : StarPositiveFunctional B} (hA : φA.nullSubmodule = ⊥) (hB : φB.nullSubmodule = ⊥) :
    (φA.tensorProduct φB).nullSubmodule = ⊥ := by
  classical
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Submodule.mem_bot]
  have hpair : ∀ y : A ⊗[ℂ] B, (φA.tensorProduct φB) (star y * x) = 0 :=
    (mem_nullSubmodule (φA.tensorProduct φB) x).mp hx
  let ℬ := Module.Free.chooseBasis ℂ B
  obtain ⟨c, hc⟩ := TensorProduct.eq_repr_basis_right ℬ x
  have hcx : x = ∑ i ∈ c.support, c i ⊗ₜ[ℂ] ℬ i := by simpa [Finsupp.sum] using hc.symm
  have hcoeff (a' : A) (i : _) : φA (star a' * c i) = 0 := by
    by_cases hi : i ∈ c.support
    · let z : B := ∑ j ∈ c.support, φA (star a' * c j) • ℬ j
      have hz0 : z = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hB, mem_nullSubmodule]
        intro b'
        have hp := hpair (a' ⊗ₜ[ℂ] b')
        rw [hcx, TensorProduct.star_tmul, Finset.mul_sum, map_sum] at hp
        simpa [z, Finset.mul_sum, mul_smul_comm] using hp
      have hcoord := congrArg (ℬ.coord i) hz0
      simpa [z, map_sum, Module.Basis.coord_apply, Finsupp.single_apply, hi, eq_comm] using hcoord
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hc_zero (i : _) : c i = 0 := by
    rw [← Submodule.mem_bot (R := ℂ), ← hA, mem_nullSubmodule]
    exact fun a' ↦ hcoeff a' i
  rw [hcx]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [hc_zero i]

/-- A tensor product of faithful positive functionals detects zero via squares. -/
theorem tensorProduct_star_mul_self_eq_zero_iff {φA : StarPositiveFunctional A}
    {φB : StarPositiveFunctional B} (hA : φA.nullSubmodule = ⊥) (hB : φB.nullSubmodule = ⊥)
    (x : A ⊗[ℂ] B) : (φA.tensorProduct φB) (star x * x) = 0 ↔ x = 0 :=
  apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot _
    (nullSubmodule_tensorProduct_eq_bot hA hB) x

end TensorProduct

end TauCeti.StarPositiveFunctional

/-! ### 2. Integral Projections, Semisimplicity, and Unimodularity -/

namespace HopfAlgebra

@[instance_reducible]
private noncomputable def toCStarAlgebraOfHopf {A : Type*} [NormedRing A] [StarRing A]
    [CompleteSpace A] [CStarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A] [IsBoundedSMul ℂ A] :
    CStarAlgebra A where
  toNormedAlgebra :=
    { __ := (inferInstance : Algebra ℂ A)
      norm_smul_le := norm_smul_le }
  star_smul := star_smul

private def comulStarAlgHomAux (A : Type*) [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] : A →⋆ₐ[ℂ] A ⊗[ℂ] A where
  __ := Bialgebra.comulAlgHom ℂ A
  map_star' := TauCeti.StarCoalgebra.comul_star

private lemma comulStarAlgHomAux_apply {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] (a : A) :
    comulStarAlgHomAux A a = Coalgebra.comul (R := ℂ) a := rfl

section IntegralProjection

private lemma exists_nonzero_leftIntegral (A : Type*) [Ring A] [HopfAlgebra ℂ A]
    [FiniteDimensional ℂ A] :
    ∃ t : A, t ∈ TauCeti.leftIntegral ℂ A ∧ t ≠ 0 := by
  have hnt : Nontrivial (TauCeti.leftIntegral ℂ A) :=
    Module.nontrivial_of_finrank_pos
      (by rw [TauCeti.finrank_leftIntegral ℂ A]; exact Nat.zero_lt_one)
  obtain ⟨t, ht⟩ := exists_ne (0 : TauCeti.leftIntegral ℂ A)
  exact ⟨t.val, t.property, fun h0 ↦ ht (Subtype.ext h0)⟩

private lemma exists_cstarIntegralProj (A : Type*) [NormedRing A] [StarRing A] [CStarRing A]
    [HopfAlgebra ℂ A] [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] [FiniteDimensional ℂ A] :
    ∃ e : A, e ∈ TauCeti.leftIntegral ℂ A ∧ e ∈ TauCeti.rightIntegral ℂ A ∧
      IsSelfAdjoint e ∧ Coalgebra.counit (R := ℂ) e = 1 := by
  obtain ⟨t, ht_mem, ht_ne⟩ := exists_nonzero_leftIntegral A
  let q : A := t * star t
  have hq_ne : q ≠ 0 := fun hq0 ↦ ht_ne (mul_star_self_eq_zero.mp hq0)
  have hq_star : star q = q := by simp [q]
  have hq_left : q ∈ TauCeti.leftIntegral ℂ A := by
    rw [TauCeti.mem_leftIntegral_iff]; intro a
    rw [← mul_assoc, TauCeti.mem_leftIntegral_iff.mp ht_mem a, smul_mul_assoc]
  have hq_right : q ∈ TauCeti.rightIntegral ℂ A := by
    rw [TauCeti.mem_rightIntegral_iff]; intro a
    apply star_injective
    rw [star_mul, hq_star, TauCeti.mem_leftIntegral_iff.mp hq_left (star a), star_smul,
      TauCeti.StarCoalgebra.counit_star, hq_star]
  have hcounit_ne : Coalgebra.counit (R := ℂ) q ≠ 0 := by
    intro h0
    have hqq : star q * q = 0 := by
      rw [hq_star, TauCeti.mem_leftIntegral_iff.mp hq_left q, h0, zero_smul]
    exact hq_ne (star_mul_self_eq_zero.mp hqq)
  have hcounit_star : star (Coalgebra.counit (R := ℂ) q) = Coalgebra.counit (R := ℂ) q := by
    rw [← TauCeti.StarCoalgebra.counit_star, hq_star]
  let c : ℂ := (Coalgebra.counit (R := ℂ) q)⁻¹
  have hc_star : star c = c := by simp [c, hcounit_star]
  refine ⟨c • q, (TauCeti.leftIntegral ℂ A).smul_mem c hq_left,
    (TauCeti.rightIntegral ℂ A).smul_mem c hq_right, ?_, ?_⟩
  · change star (c • q) = c • q; rw [star_smul, hc_star, hq_star]
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hcounit_ne]

variable (A : Type*) [NormedRing A] [StarRing A] [CStarRing A] [HopfAlgebra ℂ A]
  [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] [FiniteDimensional ℂ A]

/-- Existence of a normalized self-adjoint two-sided integral projection in any finite-dimensional
complex normed `⋆`-algebra `A` satisfying the `C⋆`-identity and equipped with a complex Hopf
`⋆`-algebra structure. -/
theorem exists_cstarIntegralProj_of_finiteHopfCStar :
    ∃ e : A, e ∈ TauCeti.leftIntegral ℂ A ∧ e ∈ TauCeti.rightIntegral ℂ A ∧
      IsSelfAdjoint e ∧ Coalgebra.counit (R := ℂ) e = 1 :=
  exists_cstarIntegralProj A

/-- Normalized self-adjoint two-sided integral projection in a finite Hopf `C⋆`-algebra `A`. -/
noncomputable def cstarIntegralProj : A :=
  (exists_cstarIntegralProj_of_finiteHopfCStar A).choose

/-- Specification of `HopfAlgebra.cstarIntegralProj A`: two-sided integral, self-adjoint, with
counit `1`. -/
theorem cstarIntegralProj_spec :
    cstarIntegralProj A ∈ TauCeti.leftIntegral ℂ A ∧
      cstarIntegralProj A ∈ TauCeti.rightIntegral ℂ A ∧
      IsSelfAdjoint (cstarIntegralProj A) ∧
      Coalgebra.counit (R := ℂ) (cstarIntegralProj A) = 1 :=
  (exists_cstarIntegralProj_of_finiteHopfCStar A).choose_spec

variable {A}

/-- `HopfAlgebra.cstarIntegralProj A` lies in the left integral submodule. -/
theorem cstarIntegralProj_mem_leftIntegral : cstarIntegralProj A ∈ TauCeti.leftIntegral ℂ A :=
  (cstarIntegralProj_spec A).1

/-- `HopfAlgebra.cstarIntegralProj A` lies in the right integral submodule. -/
theorem cstarIntegralProj_mem_rightIntegral : cstarIntegralProj A ∈ TauCeti.rightIntegral ℂ A :=
  (cstarIntegralProj_spec A).2.1

/-- `HopfAlgebra.cstarIntegralProj A` is self-adjoint (`star e₀ = e₀`). -/
@[simp, grind =]
theorem star_cstarIntegralProj : star (cstarIntegralProj A) = cstarIntegralProj A :=
  (cstarIntegralProj_spec A).2.2.1.star_eq

/-- `HopfAlgebra.cstarIntegralProj A` has counit `1`. -/
@[simp, grind =]
theorem counit_cstarIntegralProj :
    Coalgebra.counit (R := ℂ) (cstarIntegralProj A) = 1 :=
  (cstarIntegralProj_spec A).2.2.2

/-- Left absorption: `a * cstarIntegralProj A = Coalgebra.counit a • cstarIntegralProj A`. -/
@[simp, grind =]
theorem mul_cstarIntegralProj (a : A) :
    a * cstarIntegralProj A = Coalgebra.counit (R := ℂ) a • cstarIntegralProj A :=
  TauCeti.mem_leftIntegral_iff.mp (cstarIntegralProj_mem_leftIntegral (A := A)) a

/-- Right absorption: `cstarIntegralProj A * a = Coalgebra.counit a • cstarIntegralProj A`. -/
@[simp, grind =]
theorem cstarIntegralProj_mul (a : A) :
    cstarIntegralProj A * a = Coalgebra.counit (R := ℂ) a • cstarIntegralProj A :=
  TauCeti.mem_rightIntegral_iff.mp (cstarIntegralProj_mem_rightIntegral (A := A)) a

/-- Idempotency of the integral projection:
`cstarIntegralProj A * cstarIntegralProj A = cstarIntegralProj A`. -/
theorem cstarIntegralProj_mul_self :
    cstarIntegralProj A * cstarIntegralProj A = cstarIntegralProj A := by
  rw [mul_cstarIntegralProj, counit_cstarIntegralProj, one_smul]

/-- `HopfAlgebra.cstarIntegralProj A` is fixed by the antipode. -/
@[simp, grind =]
theorem antipode_cstarIntegralProj :
    antipode ℂ (cstarIntegralProj A) = cstarIntegralProj A := by
  have hR : antipode ℂ (cstarIntegralProj A) ∈ TauCeti.rightIntegral ℂ A :=
    TauCeti.antipode_mem_rightIntegral cstarIntegralProj_mem_leftIntegral
  calc antipode ℂ (cstarIntegralProj A)
      = Coalgebra.counit (R := ℂ) (cstarIntegralProj A) • antipode ℂ (cstarIntegralProj A) := by
          simp
    _ = antipode ℂ (cstarIntegralProj A) * cstarIntegralProj A :=
          (TauCeti.mem_rightIntegral_iff.mp hR (cstarIntegralProj A)).symm
    _ = Coalgebra.counit (R := ℂ) (antipode ℂ (cstarIntegralProj A)) • cstarIntegralProj A :=
          mul_cstarIntegralProj _
    _ = cstarIntegralProj A := by simp

/-- `HopfAlgebra.cstarIntegralProj A` is nonzero. -/
theorem cstarIntegralProj_ne_zero : cstarIntegralProj A ≠ 0 := fun h0 ↦
  zero_ne_one (α := ℂ) <| by simpa [h0] using counit_cstarIntegralProj (A := A)

variable (A)

/-- Every finite Hopf `C⋆`-algebra is a semisimple ring (by Maschke's theorem). -/
theorem isSemisimpleRing_of_finiteHopfCStar : IsSemisimpleRing A :=
  (isSemisimpleRing_iff_exists_leftIntegral_counit_eq_one ℂ).mpr
    ⟨cstarIntegralProj A, cstarIntegralProj_mem_leftIntegral, counit_cstarIntegralProj⟩

/-- Every finite Hopf `C⋆`-algebra is unimodular. -/
theorem isUnimodular_of_finiteHopfCStar : TauCeti.IsUnimodular ℂ A :=
  @isUnimodular_of_isSemisimpleRing ℂ A _ _ _ (isSemisimpleRing_of_finiteHopfCStar A)

end IntegralProjection

/-! ### 3. Faithful States and Finite Spectrum Helpers -/

section FaithfulStateAndSpectral

private noncomputable def stateToSPF {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    TauCeti.StarPositiveFunctional A where
  toLinearMap := (WeakDual.toStrongDual φ).toLinearMap
  square_nonneg a := TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg a)

private lemma stateToSPF_apply {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    stateToSPF φ hφ a = φ a := rfl

private lemma exists_character_norm_eq {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (x : A) (hx : 0 ≤ x) :
    ∃ χ : WeakDual.characterSpace ℂ (StarAlgebra.elemental ℂ x),
      χ ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩ = (‖x‖ : ℂ) := by
  have : IsStarNormal x := hx.isSelfAdjoint.isStarNormal
  let B := StarAlgebra.elemental ℂ x
  have : IsClosed (B : Set A) := StarAlgebra.elemental.isClosed ℂ x
  have hx_spec : (‖x‖ : ℂ) ∈ spectrum ℂ (⟨x, StarAlgebra.elemental.self_mem ℂ x⟩ : B) := by
    have hmem := spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg x hx)
    rwa [StarSubalgebra.spectrum_eq (S := B)]
  exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hx_spec

private lemma exists_state_star_mul_self_pos {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (a : A) :
    ∃ φ ∈ TauCeti.stateSpace A, φ (star a * a) = (‖a‖ ^ 2 : ℂ) := by
  let x : A := star a * a
  have hx_nn : 0 ≤ x := star_mul_self_nonneg a
  have : IsStarNormal x := hx_nn.isSelfAdjoint.isStarNormal
  have hx_norm : ‖x‖ = ‖a‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
  let B := StarAlgebra.elemental ℂ x
  obtain ⟨χ, hχ⟩ := exists_character_norm_eq x hx_nn
  let gB : B.toSubalgebra.toSubmodule →L[ℂ] ℂ :=
    ⟨(WeakDual.toStrongDual (χ : WeakDual ℂ B)).toLinearMap,
      (WeakDual.toStrongDual (χ : WeakDual ℂ B)).cont⟩
  have hgB_norm : ‖gB‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦
    ((WeakDual.toStrongDual (χ : WeakDual ℂ B)).le_opNorm y).trans <|
      mul_le_mul_of_nonneg_right (by simpa using WeakDual.CharacterSpace.norm_toStrongDual_le_one χ)
        (norm_nonneg _)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq B.toSubalgebra.toSubmodule gB
  have hg1 : g 1 = 1 := (hg_ext ⟨1, B.one_mem⟩).trans (map_one χ)
  have hgnorm1 : ‖g‖ = 1 :=
    le_antisymm (hg_norm.trans_le hgB_norm) (by simpa [hg1] using g.le_opNorm 1)
  let ψ : WeakDual ℂ A := StrongDual.toWeakDual g
  have hψ_norm : ‖WeakDual.toStrongDual ψ‖ = 1 := by change ‖g‖ = 1; exact hgnorm1
  refine ⟨ψ, TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨hψ_norm, hg1⟩, ?_⟩
  have hgx : g x = χ ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩ :=
    hg_ext ⟨x, StarAlgebra.elemental.self_mem ℂ x⟩
  change g x = (‖a‖ ^ 2 : ℂ)
  rw [hgx, hχ, hx_norm, Complex.ofReal_pow]

private lemma exists_faithful_state_aux {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [FiniteDimensional ℂ A] [Nontrivial A] :
    ∀ (n : ℕ) (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A),
      Module.finrank ℂ (stateToSPF φ hφ).nullSubmodule ≤ n →
      ∃ ω : WeakDual ℂ A, ∃ hω : ω ∈ TauCeti.stateSpace A,
        (stateToSPF ω hω).nullSubmodule = ⊥ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ hφ hn
    by_cases hbot : (stateToSPF φ hφ).nullSubmodule = ⊥
    · exact ⟨φ, hφ, hbot⟩
    · obtain ⟨a, ha_mem, ha_ne⟩ := (Submodule.ne_bot_iff _).mp hbot
      obtain ⟨ψ, hψ, hψa⟩ := exists_state_star_mul_self_pos a
      let φ' : WeakDual ℂ A := (1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • ψ
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hφ' : φ' ∈ TauCeti.stateSpace A :=
        TauCeti.convex_stateSpace hφ hψ hhalf hhalf (by norm_num)
      have hle : (stateToSPF φ' hφ').nullSubmodule ≤ (stateToSPF φ hφ).nullSubmodule := by
        intro x hx
        rw [TauCeti.StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero]
          at hx ⊢
        have h1 : 0 ≤ φ (star x * x) :=
          TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg x)
        have h2 : 0 ≤ ψ (star x * x) :=
          TauCeti.map_nonneg_of_mem_stateSpace hψ (star_mul_self_nonneg x)
        have hsum : (1 / 2 : ℂ) * φ (star x * x) + (1 / 2 : ℂ) * ψ (star x * x) = 0 := by
          have hx' : ((1 / 2 : ℝ) • WeakDual.toStrongDual φ +
              (1 / 2 : ℝ) • WeakDual.toStrongDual ψ) (star x * x) = 0 := hx
          simpa [Complex.real_smul] using hx'
        have hre : (1 / 2 : ℝ) * (φ (star x * x)).re + (1 / 2 : ℝ) * (ψ (star x * x)).re = 0 := by
          simpa using congrArg Complex.re hsum
        have hre1 : (φ (star x * x)).re = 0 := by
          nlinarith [(Complex.nonneg_iff.mp h1).1, (Complex.nonneg_iff.mp h2).1]
        exact Complex.ext hre1 (Complex.nonneg_iff.mp h1).2.symm
      have hlt : (stateToSPF φ' hφ').nullSubmodule < (stateToSPF φ hφ).nullSubmodule := by
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have ha_mem' : a ∈ (stateToSPF φ' hφ').nullSubmodule := heq ▸ ha_mem
        rw [TauCeti.StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero]
          at ha_mem ha_mem'
        have hsum : (1 / 2 : ℂ) * φ (star a * a) + (1 / 2 : ℂ) * ψ (star a * a) = 0 := by
          have ha' : ((1 / 2 : ℝ) • WeakDual.toStrongDual φ +
              (1 / 2 : ℝ) • WeakDual.toStrongDual ψ) (star a * a) = 0 := ha_mem'
          simpa [Complex.real_smul] using ha'
        rw [show φ (star a * a) = 0 from ha_mem, mul_zero, zero_add, hψa] at hsum
        have hnorm0 : ‖a‖ = 0 := by
          rcases mul_eq_zero.mp hsum with h12 | hpow
          · norm_num at h12
          · rw [← Complex.ofReal_pow, Complex.ofReal_eq_zero] at hpow
            exact sq_eq_zero_iff.mp hpow
        exact ha_ne (norm_eq_zero.mp hnorm0)
      have hfin_lt : Module.finrank ℂ (stateToSPF φ' hφ').nullSubmodule <
          Module.finrank ℂ (stateToSPF φ hφ).nullSubmodule :=
        Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ (lt_of_lt_of_le hfin_lt hn) φ' hφ' le_rfl

private lemma exists_faithful_state {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [FiniteDimensional ℂ A] [Nontrivial A] :
    ∃ ω : WeakDual ℂ A, ∃ hω : ω ∈ TauCeti.stateSpace A,
      (stateToSPF ω hω).nullSubmodule = ⊥ := by
  obtain ⟨φ, hφ⟩ := TauCeti.stateSpace_nonempty (A := A)
  exact exists_faithful_state_aux (Module.finrank ℂ A) φ hφ (Submodule.finrank_le _)

private lemma spectrum_finite_of_finiteDimensional {A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] (a : A) : (spectrum ℝ a).Finite := by
  let mulCLM : A →L[ℂ] A := (LinearMap.mulLeft ℂ a).toContinuousLinearMap
  have hsub : spectrum ℂ a ⊆ spectrum ℂ mulCLM := by
    intro μ hμ
    rw [spectrum.mem_iff] at hμ ⊢
    intro hunit
    apply hμ
    obtain ⟨u, hu⟩ := hunit
    let y : A := ((u⁻¹ : (A →L[ℂ] A)ˣ) : A →L[ℂ] A) 1
    have hy_right : (algebraMap ℂ A μ - a) * y = 1 := by
      have h1 : (u : A →L[ℂ] A) y = 1 := congrArg (fun T : A →L[ℂ] A ↦ T 1) u.mul_inv
      rw [hu] at h1
      simpa [mulCLM, Algebra.algebraMap_eq_smul_one, sub_mul] using h1
    have hy_inj : Function.Injective (LinearMap.mulLeft ℂ y) := by
      intro z₁ z₂ hz
      have h1 := congrArg ((algebraMap ℂ A μ - a) * ·) hz
      simpa [← mul_assoc, hy_right] using h1
    have hy_surj : Function.Surjective (LinearMap.mulLeft ℂ y) :=
      LinearMap.injective_iff_surjective.mp hy_inj
    obtain ⟨z, hz⟩ := hy_surj 1
    have hz_eq : algebraMap ℂ A μ - a = z := by
      calc algebraMap ℂ A μ - a = (algebraMap ℂ A μ - a) * (y * z) := by
            rw [LinearMap.mulLeft_apply] at hz; rw [hz, mul_one]
        _ = ((algebraMap ℂ A μ - a) * y) * z := (mul_assoc _ _ _).symm
        _ = z := by rw [hy_right, one_mul]
    refine ⟨⟨algebraMap ℂ A μ - a, y, hy_right, ?_⟩, rfl⟩
    rw [hz_eq]; exact hz
  have hfinC : (spectrum ℂ a).Finite :=
    (ContinuousLinearMap.finite_spectrum ℂ mulCLM).subset hsub
  exact hfinC.preimage Complex.ofReal_injective.injOn

end FaithfulStateAndSpectral

/-! ### 4. Van Daele's Haar State and Kac Antipode Involutivity -/

section HaarStateAndKac

private lemma nontrivial_of_hopfAlgebra {A : Type*} [Semiring A] [HopfAlgebra ℂ A] :
    Nontrivial A :=
  ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := ℂ) <| by
    simpa only [Bialgebra.counit_one, map_zero] using congrArg (Coalgebra.counit (R := ℂ)) h10⟩⟩

private lemma finrank_ker_dualMap_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (g : V →ₗ[ℂ] V) :
    Module.finrank ℂ (LinearMap.ker g.dualMap) = Module.finrank ℂ (LinearMap.ker g) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := LinearMap.finrank_range_add_finrank_ker g.dualMap
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h2
  omega

variable {A : Type*} [NormedRing A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [HopfAlgebra ℂ A] [StarModule ℂ A] [IsBoundedSMul ℂ A] [TauCeti.StarCoalgebra ℂ A]
  [FiniteDimensional ℂ A]

private lemma selfAdjoint_mem_span_one_of_rightSlice_eq
    (ωspf : TauCeti.StarPositiveFunctional A) (hω1 : ωspf 1 = 1)
    (hω_faith : ωspf.nullSubmodule = ⊥) {a : A} (ha_sa : IsSelfAdjoint a)
    (ha_fix : (TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)) a =
      a) : a ∈ Submodule.span ℂ {(1 : A)} := by
  let _ : CStarAlgebra A := toCStarAlgebraOfHopf
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have _ : Nontrivial A := nontrivial_of_hopfAlgebra (A := A)
  let Rω : A →ₗ[ℂ] A :=
    TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
  have hRω1 : Rω 1 = 1 := by simp [Rω, Algebra.TensorProduct.one_def, hω1]
  have hspec_fin : (spectrum ℝ a).Finite := spectrum_finite_of_finiteDimensional a
  have hspec_ne : (spectrum ℝ a).Nonempty :=
    ContinuousFunctionalCalculus.spectrum_nonempty a ha_sa
  let M : ℝ := hspec_fin.toFinset.max' ((Set.Finite.toFinset_nonempty hspec_fin).mpr hspec_ne)
  have hM_mem : M ∈ spectrum ℝ a :=
    (Set.Finite.mem_toFinset hspec_fin).mp (Finset.max'_mem _ _)
  have hM_ge : ∀ t ∈ spectrum ℝ a, t ≤ M := fun t ht ↦
    Finset.le_max' _ _ ((Set.Finite.mem_toFinset hspec_fin).mpr ht)
  let p : A := cfc (Set.indicator {M} (1 : ℝ → ℝ)) a
  have hp_sa : IsSelfAdjoint p := (TauCeti.isStarProjection_cfc_indicator a {M}).isSelfAdjoint
  have hp_ne : p ≠ 0 := by
    intro hp0
    have h0 : cfcHom (R := ℝ) (a := a) ha_sa
        ⟨_, (hspec_fin.continuousOn (Set.indicator {M} (1 : ℝ → ℝ))).domRestrict⟩ =
        cfcHom (R := ℝ) (a := a) ha_sa 0 := by
      rw [map_zero, ← cfc_apply (f := Set.indicator {M} (1 : ℝ → ℝ)) (a := a)
        (ha := ha_sa) (hf := hspec_fin.continuousOn _)]
      exact hp0
    have h10 := congrArg (fun f : C(spectrum ℝ a, ℝ) ↦ f ⟨M, hM_mem⟩) (cfcHom_injective ha_sa h0)
    simp at h10
  let b : A := algebraMap ℝ A M - a
  have hb_nn : 0 ≤ b := sub_nonneg.mpr <| le_algebraMap_of_spectrum_le hM_ge
  have hbp : b * p = 0 := by
    have hb_cfc : b = cfc (fun t : ℝ ↦ M - t) a := by
      rw [cfc_sub (f := fun _ ↦ M) (g := fun t ↦ t) (a := a)
        continuousOn_const continuousOn_id, cfc_const M a, cfc_id' ℝ a ha_sa]
    have hmul : b * p = cfc (fun t : ℝ ↦ (M - t) * Set.indicator {M} (1 : ℝ → ℝ) t) a := by
      rw [hb_cfc, ← cfc_mul (fun t : ℝ ↦ M - t) (Set.indicator {M} (1 : ℝ → ℝ)) a
        (continuousOn_const.sub continuousOn_id) (hspec_fin.continuousOn _)]
    rw [hmul, show (fun t : ℝ ↦ (M - t) * Set.indicator {M} (1 : ℝ → ℝ) t) = 0 from by
      ext t; by_cases ht : t = M <;> simp [ht], cfc_zero ℝ a]
  have hb_eq : b = (M : ℂ) • (1 : A) - a := by simp [b, Algebra.algebraMap_eq_smul_one]
  have hRω_b : Rω b = b := by rw [hb_eq, map_sub, map_smul, hRω1, ha_fix]
  have hpbp : p * Rω b * p = 0 := by rw [hRω_b, mul_assoc, hbp, mul_zero]
  let c : A := CFC.sqrt b
  have hc_sa : IsSelfAdjoint c := (CFC.sqrt_nonneg b).isSelfAdjoint
  have hcc : star c * c = b := by rw [hc_sa.star_eq, CFC.sqrt_mul_sqrt_self b hb_nn]
  let X : A ⊗[ℂ] A := Coalgebra.comul (R := ℂ) c * (p ⊗ₜ[ℂ] (1 : A))
  have hX_sq : star X * X = (p ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) b *
      (p ⊗ₜ[ℂ] (1 : A)) := by
    calc star X * X
        = ((p ⊗ₜ[ℂ] (1 : A)) * star (Coalgebra.comul (R := ℂ) c)) *
            (Coalgebra.comul (R := ℂ) c * (p ⊗ₜ[ℂ] (1 : A))) := by
              simp only [X, star_mul, TensorProduct.star_tmul, hp_sa.star_eq, star_one]
      _ = (p ⊗ₜ[ℂ] (1 : A)) * (Coalgebra.comul (R := ℂ) (star c) *
            Coalgebra.comul (R := ℂ) c) * (p ⊗ₜ[ℂ] (1 : A)) := by
              simp only [TauCeti.StarCoalgebra.comul_star, mul_assoc]
      _ = (p ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) b * (p ⊗ₜ[ℂ] (1 : A)) := by
              rw [← Bialgebra.comul_mul, hcc]
  let ω₂ := ωspf.tensorProduct ωspf
  have hω₂_zero : ω₂ (star X * X) = 0 := by
    let rb := ℛ ℂ b
    have hRω_rb : Rω b = ∑ i ∈ rb.index, ωspf (rb.right i) • rb.left i := by
      simp [Rω, ← rb.eq, map_sum, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
    have hcalc : ω₂ ((p ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul (R := ℂ) b * (p ⊗ₜ[ℂ] (1 : A))) =
        ωspf (p * Rω b * p) := by
      rw [hRω_rb, ← rb.eq, Finset.mul_sum, Finset.sum_mul, map_sum]
      simp only [ω₂, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TauCeti.StarPositiveFunctional.tensorProduct_tmul, Finset.mul_sum, Finset.sum_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hX_sq, hcalc, hpbp, map_zero]
  have hX_zero : X = 0 :=
    (ωspf.tensorProduct_star_mul_self_eq_zero_iff hω_faith hω_faith X).mp hω₂_zero
  have hcp_zero : c ⊗ₜ[ℂ] p = 0 := by
    apply (TauCeti.HopfAlgebra.comulMulLeftEquiv (R := ℂ)
      TauCeti.HopfAlgebra.antipode_bijective).injective
    rw [TauCeti.HopfAlgebra.comulMulLeftEquiv_tmul, map_zero]
    exact hX_zero
  obtain ⟨ψ, hψp⟩ := Module.Projective.exists_dual_eq_one ℂ hp_ne
  have hc_zero : c = 0 := by
    have h1 := congrArg (fun t : A ⊗[ℂ] A ↦ TensorProduct.rid ℂ A (ψ.lTensor A t)) hcp_zero
    simpa [hψp] using h1
  have hb_zero : b = 0 := by rw [← hcc, hc_zero, mul_zero]
  have ha_eq : a = (M : ℂ) • (1 : A) := by
    have := sub_eq_zero.mp hb_zero
    rw [Algebra.algebraMap_eq_smul_one] at this
    simpa [Complex.real_smul] using this.symm
  exact Submodule.mem_span_singleton.mpr ⟨(M : ℂ), ha_eq.symm⟩

private lemma rightSlice_eq_span_one (ωspf : TauCeti.StarPositiveFunctional A)
    (hω1 : ωspf 1 = 1) (hω_faith : ωspf.nullSubmodule = ⊥) :
    let Rω : A →ₗ[ℂ] A :=
      TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
    LinearMap.ker (Rω - LinearMap.id) = Submodule.span ℂ {(1 : A)} := by
  let Rω : A →ₗ[ℂ] A :=
    TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
  have hRω1 : Rω 1 = 1 := by simp [Rω, Algebra.TensorProduct.one_def, hω1]
  have hRω_star (x : A) : Rω (star x) = star (Rω x) := by
    let rx := ℛ ℂ x
    let hs := rx.star
    calc Rω (star x)
        = ∑ i ∈ rx.index, ωspf (star (rx.right i)) • star (rx.left i) := by
            simp [Rω, ← hs.eq, map_sum, hs]
      _ = ∑ i ∈ rx.index, star (ωspf (rx.right i)) • star (rx.left i) := by
            simp [ωspf.map_star]
      _ = star (Rω x) := by simp [Rω, ← rx.eq, map_sum, star_sum, star_smul]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro a ha
    have ha_fix : Rω a = a := sub_eq_zero.mp (LinearMap.mem_ker.mp ha)
    have ha_star_fix : Rω (star a) = star a := by rw [hRω_star, ha_fix]
    let a_re : A := (2 : ℂ)⁻¹ • (a + star a)
    let a_im : A := (-(2 : ℂ)⁻¹ * Complex.I) • (a - star a)
    have hre_sa : IsSelfAdjoint a_re := by
      change star a_re = a_re
      simp only [a_re, star_smul, star_add, star_star, add_comm]
      congr 1; norm_num
    have him_sa : IsSelfAdjoint a_im := by
      change star a_im = a_im
      have hc : star (-(2 : ℂ)⁻¹ * Complex.I) = -(-(2 : ℂ)⁻¹ * Complex.I) := by
        simp [Complex.conj_I]
      rw [star_smul, star_sub, star_star, hc, neg_smul, ← smul_neg, neg_sub]
    have hre_fix : Rω a_re = a_re := by simp [a_re, ha_fix, ha_star_fix]
    have him_fix : Rω a_im = a_im := by simp [a_im, ha_fix, ha_star_fix]
    have ha_decomp : a_re + Complex.I • a_im = a := by
      simp only [a_re, a_im, smul_smul, smul_add, smul_sub]
      have hc1 : Complex.I * (-(2 : ℂ)⁻¹ * Complex.I) = (2 : ℂ)⁻¹ := by
        calc Complex.I * (-(2 : ℂ)⁻¹ * Complex.I)
            = -(2 : ℂ)⁻¹ * (Complex.I * Complex.I) := by ring
          _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
      rw [hc1]
      module
    rw [← ha_decomp]
    exact Submodule.add_mem _ (selfAdjoint_mem_span_one_of_rightSlice_eq ωspf hω1 hω_faith hre_sa
      hre_fix) (Submodule.smul_mem _ Complex.I
        (selfAdjoint_mem_span_one_of_rightSlice_eq ωspf hω1 hω_faith him_sa him_fix))
  · rintro _ rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hRω1,
      sub_self]

private lemma exists_rightSlice_fixed_state
    (ωspf : TauCeti.StarPositiveFunctional A) (hω1 : ωspf 1 = 1) :
    let Rω : A →ₗ[ℂ] A :=
      TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
    ∃ φspf : TauCeti.StarPositiveFunctional A, φspf 1 = 1 ∧
      ∀ a : A, φspf (Rω a) = φspf a := by
  let _ : CStarAlgebra A := toCStarAlgebraOfHopf
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have _ : Nontrivial A := nontrivial_of_hopfAlgebra (A := A)
  let Rω : A →ₗ[ℂ] A :=
    TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
  let RωCLM : A →L[ℂ] A := Rω.toContinuousLinearMap
  let convRight : WeakDual ℂ A → WeakDual ℂ A :=
    fun ψ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual ψ).comp RωCLM)
  have hconvRight_apply (ψ : WeakDual ℂ A) (a : A) : convRight ψ a = ψ (Rω a) := rfl
  have hconvRight_cont : Continuous convRight :=
    WeakDual.continuous_of_continuous_eval fun a ↦ WeakDual.continuous_eval continuous_id (Rω a)
  have hconvRight_maps : Set.MapsTo convRight (TauCeti.stateSpace A) (TauCeti.stateSpace A) := by
    intro ψ hψ
    let ψspf := stateToSPF ψ hψ
    let compSPF : TauCeti.StarPositiveFunctional A :=
      (ψspf.tensorProduct ωspf).comp (comulStarAlgHomAux A)
    have hcomp_val (a : A) : convRight ψ a = compSPF a := by
      rw [hconvRight_apply]
      dsimp only [Rω, compSPF]
      rw [TauCeti.StarPositiveFunctional.comp_apply, comulStarAlgHomAux_apply, LinearMap.comp_apply,
        LinearMap.comp_apply]
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.inductionOn with
      | add u v hu hv =>
          simp only [map_add]
          exact congrArg₂ (· + ·) hu hv
      | tmul x y =>
          simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul,
            TauCeti.StarPositiveFunctional.tensorProduct_tmul, map_smul, smul_eq_mul]
          dsimp only [ψspf]
          rw [stateToSPF_apply, mul_comm]
          rfl
    refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
      rw [hcomp_val]
      exact compSPF.square_nonneg b
    · rw [hcomp_val]
      dsimp only [compSPF]
      rw [TauCeti.StarPositiveFunctional.comp_apply, map_one, Algebra.TensorProduct.one_def,
        TauCeti.StarPositiveFunctional.tensorProduct_tmul, stateToSPF_apply,
        TauCeti.map_one_of_mem_stateSpace hψ, hω1, mul_one]
  obtain ⟨ψ₀, hψ₀_mem⟩ := TauCeti.stateSpace_nonempty (A := A)
  let ωPow : ℕ → WeakDual ℂ A := Nat.rec ψ₀ fun _ prev ↦ convRight prev
  have hωPow_mem : ∀ n : ℕ, ωPow n ∈ TauCeti.stateSpace A :=
    fun n ↦ Nat.rec hψ₀_mem (fun _ ih ↦ hconvRight_maps ih) n
  let cesaro : ℕ → WeakDual ℂ A :=
    fun n ↦ (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), ωPow k
  have hcesaro_apply (n : ℕ) (a : A) :
      cesaro n a = (((n : ℝ) + 1)⁻¹ : ℂ) * ∑ k ∈ Finset.range (n + 1), ωPow k a := by
    change (((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), WeakDual.toStrongDual (ωPow k)) a = _
    simp [Complex.real_smul]
  have hcesaro_mem (n : ℕ) : cesaro n ∈ TauCeti.stateSpace A := by
    refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun a ha ↦ ?_, ?_⟩
    · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ωPow k a :=
        Finset.sum_induction (fun k ↦ ωPow k a) (fun z ↦ 0 ≤ z)
          (fun _ _ ha hb ↦ add_nonneg ha hb) le_rfl fun k _ ↦
          TauCeti.map_nonneg_of_mem_stateSpace (hωPow_mem k) ha
      have hn_nn : (0 : ℂ) ≤ (((n : ℝ) + 1)⁻¹ : ℝ) := by rw [Complex.zero_le_real]; positivity
      rw [hcesaro_apply]
      simpa using mul_nonneg hn_nn hsum_nn
    · have hsum1 : ∑ k ∈ Finset.range (n + 1), ωPow k 1 = (((n : ℝ) + 1 : ℝ) : ℂ) := by
        simp [TauCeti.map_one_of_mem_stateSpace (hωPow_mem _)]
      rw [hcesaro_apply, hsum1]
      push_cast
      exact inv_mul_cancel₀ (by positivity : ((n : ℂ) + 1) ≠ 0)
  have hconv_cesaro (n : ℕ) (a : A) :
      (convRight (cesaro n) - cesaro n) a =
        (((n : ℝ) + 1)⁻¹ : ℂ) * (ωPow (n + 1) a - ωPow 0 a) := by
    have hL : convRight (cesaro n) a =
        (((n : ℝ) + 1)⁻¹ : ℂ) * ∑ k ∈ Finset.range (n + 1), ωPow (k + 1) a := by
      rw [hconvRight_apply, hcesaro_apply]; rfl
    have hR : cesaro n a = (((n : ℝ) + 1)⁻¹ : ℂ) * ∑ k ∈ Finset.range (n + 1), ωPow k a :=
      hcesaro_apply n a
    change convRight (cesaro n) a - cesaro n a = _
    rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ ωPow k a) (n + 1)]
  have hdiff_tendsto :
      Filter.Tendsto (fun n ↦ convRight (cesaro n) - cesaro n) Filter.atTop (nhds 0) := by
    refine WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun a ↦ ?_
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹ : ℂ) * (ωPow (n + 1) a - ωPow 0 a))
        Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (‖a‖ + ‖a‖))
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · calc ‖(((n : ℝ) + 1)⁻¹ : ℂ) * (ωPow (n + 1) a - ωPow 0 a)‖
            = ((n : ℝ) + 1)⁻¹ * ‖ωPow (n + 1) a - ωPow 0 a‖ := by
                rw [norm_mul, norm_inv]
                have hn : ‖((n : ℝ) + 1 : ℂ)‖ = (n : ℝ) + 1 := by
                  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
                    Real.norm_of_nonneg (by positivity)]
                rw [hn]
          _ ≤ ((n : ℝ) + 1)⁻¹ * (‖ωPow (n + 1) a‖ + ‖ωPow 0 a‖) := by
                gcongr; exact norm_sub_le _ _
          _ ≤ ((n : ℝ) + 1)⁻¹ * (‖a‖ + ‖a‖) := by
                gcongr
                · exact TauCeti.norm_apply_le_of_mem_stateSpace (hωPow_mem (n + 1)) a
                · exact TauCeti.norm_apply_le_of_mem_stateSpace (hωPow_mem 0) a
      · simpa using (tendsto_const_nhds (x := ‖a‖ + ‖a‖)).mul
          tendsto_one_div_add_atTop_nhds_zero_nat |>.congr fun n ↦ by ring
    change Filter.Tendsto (fun i ↦ (convRight (cesaro i) - cesaro i) a) Filter.atTop
      (nhds ((0 : WeakDual ℂ A) a))
    rw [show (0 : WeakDual ℂ A) a = 0 from rfl]
    exact hlim.congr fun n ↦ (hconv_cesaro n a).symm
  obtain ⟨U, hU_le⟩ := Ultrafilter.exists_le (Filter.atTop : Filter ℕ)
  have hU_mem : ↑(U.map cesaro) ≤ Filter.principal (TauCeti.stateSpace A) := by
    calc ↑(U.map cesaro) = Filter.map cesaro (U : Filter ℕ) := rfl
      _ ≤ Filter.map cesaro Filter.atTop := Filter.map_mono hU_le
      _ ≤ Filter.principal (TauCeti.stateSpace A) :=
            Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hcesaro_mem)
  obtain ⟨φ, hφ_mem, hφ_lim⟩ :=
    TauCeti.isCompact_stateSpace.ultrafilter_le_nhds (U.map cesaro) hU_mem
  have hφ_lim' : Filter.Tendsto cesaro (U : Filter ℕ) (nhds φ) := hφ_lim
  have hT_lim1 : Filter.Tendsto (fun n ↦ convRight (cesaro n)) (U : Filter ℕ)
      (nhds (convRight φ)) := hconvRight_cont.continuousAt.tendsto.comp hφ_lim'
  have hT_lim2 : Filter.Tendsto (fun n ↦ convRight (cesaro n)) (U : Filter ℕ) (nhds φ) := by
    have hsub := hdiff_tendsto.mono_left hU_le
    simpa using hφ_lim'.add hsub
  have hφ_fix : convRight φ = φ := tendsto_nhds_unique hT_lim1 hT_lim2
  exact ⟨stateToSPF φ hφ_mem, TauCeti.map_one_of_mem_stateSpace hφ_mem,
    fun a ↦ DFunLike.congr_fun hφ_fix a⟩

/-- Existence and uniqueness of Van Daele's Haar state on any finite Hopf `C⋆`-algebra `A`. -/
theorem existsUnique_isHaarState_of_finiteHopfCStar :
    ∃! φ : TauCeti.StarPositiveFunctional A, φ.IsHaarState := by
  let _ : CStarAlgebra A := toCStarAlgebraOfHopf
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have _ : Nontrivial A := nontrivial_of_hopfAlgebra (A := A)
  obtain ⟨ω, hω_mem, hω_faith⟩ := exists_faithful_state (A := A)
  let ωspf := stateToSPF ω hω_mem
  have hω1 : ωspf 1 = 1 := TauCeti.map_one_of_mem_stateSpace hω_mem
  let Rω : A →ₗ[ℂ] A :=
    TensorProduct.rid ℂ A ∘ₗ ωspf.toLinearMap.lTensor A ∘ₗ Coalgebra.comul (R := ℂ)
  obtain ⟨φspf, hφ1, hφ_fix⟩ := exists_rightSlice_fixed_state ωspf hω1
  have hker_eq : LinearMap.ker (Rω.dualMap - LinearMap.id) = TauCeti.rightCointegrals ℂ A := by
    have hle : TauCeti.rightCointegrals ℂ A ≤ LinearMap.ker (Rω.dualMap - LinearMap.id) := by
      intro ψ hψ
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      ext a
      have hconv := (TauCeti.mem_rightCointegrals ψ).mp hψ |>.convMul
        (WithConv.toConv ωspf.toLinearMap)
      have hev := congrArg (fun f : TauCeti.ConvolutionDual ℂ A ↦ f.ofConv a) hconv
      rw [TauCeti.ConvolutionDual.mul_apply_eq_lTensor, WithConv.ofConv_toConv,
        WithConv.ofConv_toConv, TauCeti.StarPositiveFunctional.toLinearMap_apply, hω1, one_smul]
        at hev
      exact hev
    have hdim_ker : Module.finrank ℂ (LinearMap.ker (Rω.dualMap - LinearMap.id)) = 1 := by
      have hsub : (Rω - LinearMap.id).dualMap = Rω.dualMap - LinearMap.id := by
        ext ψ a; simp
      rw [← hsub, finrank_ker_dualMap_eq, rightSlice_eq_span_one ωspf hω1 hω_faith,
        finrank_span_singleton (one_ne_zero : (1 : A) ≠ 0)]
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [TauCeti.finrank_rightCointegrals, hdim_ker])).symm
  have hφ_coint : φspf.toLinearMap ∈ TauCeti.rightCointegrals ℂ A := by
    rw [← hker_eq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    ext a
    exact hφ_fix a
  have hφ_haar : φspf.IsHaarState :=
    TauCeti.StarPositiveFunctional.isHaarState_of_isRightInvariantIntegral hφ1
      (LinearMap.isRightInvariantIntegral_iff.mpr
        ((TauCeti.isRightCointegral_def _).mp ((TauCeti.mem_rightCointegrals _).mp hφ_coint)))
  exact ⟨φspf, hφ_haar, fun ψ hψ ↦ hψ.eq hφ_haar⟩

variable (A)

/-- Van Daele's canonical Haar state on a finite Hopf `C⋆`-algebra `A`. -/
noncomputable def finiteHaarState : TauCeti.StarPositiveFunctional A :=
  (existsUnique_isHaarState_of_finiteHopfCStar (A := A)).choose

/-- Specification of `HopfAlgebra.finiteHaarState A`: it is a Woronowicz Haar state on `A`. -/
theorem finiteHaarState_isHaarState : (finiteHaarState A).IsHaarState :=
  (existsUnique_isHaarState_of_finiteHopfCStar (A := A)).choose_spec.1

/-- Every finite Hopf `C⋆`-algebra is an algebraic compact quantum group (`HasHaarState A`). -/
theorem hasHaarState_of_finiteHopfCStar : HasHaarState A :=
  ⟨finiteHaarState A, finiteHaarState_isHaarState A⟩

variable {A}

/-- Normalization `finiteHaarState A 1 = 1`. -/
@[simp, grind =]
theorem finiteHaarState_one : finiteHaarState A 1 = 1 :=
  (finiteHaarState_isHaarState A).map_one

/-- Right-invariance slice identity for `HopfAlgebra.finiteHaarState A`. -/
theorem finiteHaarState_rTensor_comul (a : A) :
    TensorProduct.lid ℂ A
        ((finiteHaarState A).toLinearMap.rTensor A (Coalgebra.comul (R := ℂ) a)) =
      finiteHaarState A a • (1 : A) :=
  LinearMap.isRightInvariantIntegral_iff.mp
    (finiteHaarState_isHaarState A).isRightInvariantIntegral a

/-- Left-invariance slice identity for `HopfAlgebra.finiteHaarState A`. -/
theorem finiteHaarState_lTensor_comul (a : A) :
    TensorProduct.rid ℂ A
        ((finiteHaarState A).toLinearMap.lTensor A (Coalgebra.comul (R := ℂ) a)) =
      finiteHaarState A a • (1 : A) :=
  LinearMap.isLeftInvariantIntegral_iff.mp
    (finiteHaarState_isHaarState A).isLeftInvariantIntegral a

/-- Antipode invariance `finiteHaarState A (antipode ℂ a) = finiteHaarState A a`. -/
@[simp, grind =]
theorem finiteHaarState_antipode (a : A) :
    finiteHaarState A (antipode ℂ a) = finiteHaarState A a :=
  (finiteHaarState_isHaarState A).map_antipode a

/-- Faithfulness of `HopfAlgebra.finiteHaarState A`: its GNS null space is `⊥`. -/
theorem nullSubmodule_finiteHaarState : (finiteHaarState A).nullSubmodule = ⊥ :=
  (finiteHaarState A).nullSubmodule_eq_bot_of_isRightInvariantIntegral
    (finiteHaarState_isHaarState A).isRightInvariantIntegral
    (finiteHaarState_isHaarState A).toLinearMap_ne_zero

private lemma finiteHaarState_mul_comm_inverseAntipode_sq (a b : A) :
    let hS := TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)
    let Sinv := TauCeti.HopfAlgebra.inverseAntipode hS
    finiteHaarState A (b * a) = finiteHaarState A (a * Sinv (Sinv b)) := by
  classical
  let φ := finiteHaarState A
  let e₀ : A := cstarIntegralProj A
  have he₀_pos : 0 < φ e₀ := by
    have hsq : φ (star e₀ * e₀) = φ e₀ := by
      rw [star_cstarIntegralProj, cstarIntegralProj_mul_self]
    rw [← hsq]
    exact φ.apply_star_mul_self_pos_of_nullSubmodule_eq_bot
      (nullSubmodule_finiteHaarState (A := A)) cstarIntegralProj_ne_zero
  have he₀_ne : φ e₀ ≠ 0 := he₀_pos.ne'
  let φ₀ : A →ₗ[ℂ] ℂ := (φ e₀)⁻¹ • φ.toLinearMap
  have hφ₀_e₀ : φ₀ e₀ = 1 := by simp [φ₀, inv_mul_cancel₀ he₀_ne]
  have hφ₀_R : φ₀.IsRightInvariantIntegral := by
    rw [LinearMap.isRightInvariantIntegral_iff]
    intro x
    have h := congrArg ((φ e₀)⁻¹ • ·) (finiteHaarState_rTensor_comul x)
    simp only [φ₀, LinearMap.rTensor_smul, map_smul, smul_smul, LinearMap.smul_apply] at h ⊢
    exact h
  let hS := TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)
  let Sinv : A →ₗ[ℂ] A := TauCeti.HopfAlgebra.inverseAntipode hS
  let Sinv2 : A →ₗ[ℂ] A := Sinv.comp Sinv
  have hS_Sinv (x : A) : antipode ℂ (Sinv x) = x :=
    TauCeti.HopfAlgebra.antipode_inverseAntipode hS x
  have hSinv_S (x : A) : Sinv (antipode ℂ x) = x :=
    TauCeti.HopfAlgebra.inverseAntipode_antipode hS x
  have hSinv_mul (x y : A) : Sinv (x * y) = Sinv y * Sinv x :=
    TauCeti.HopfAlgebra.inverseAntipode_mul hS x y
  have hSinv2_mul (x y : A) : Sinv2 (x * y) = Sinv2 x * Sinv2 y := by simp [Sinv2, hSinv_mul]
  let r := ℛ ℂ e₀
  have hrecon (x : A) : ∑ i ∈ r.index, φ₀ (x * r.left i) • antipode ℂ (r.right i) = x :=
    hφ₀_R.sum_apply_mul_smul_antipode cstarIntegralProj_mem_leftIntegral hφ₀_e₀ r x
  have hSinv_recon (x : A) : Sinv x = ∑ i ∈ r.index, φ₀ (x * r.left i) • r.right i := by
    have h := congrArg Sinv (hrecon x)
    simp only [map_sum, map_smul, hSinv_S] at h
    exact h.symm
  have hr_sum : ∑ i ∈ r.index, Sinv (r.right i) * r.left i = 1 := by
    apply hS.injective
    rw [map_sum, antipode_one]
    have hterm (i : _) :
        antipode ℂ (Sinv (r.right i) * r.left i) = antipode ℂ (r.left i) * r.right i := by
      rw [antipode_mul_antidistrib, hS_Sinv]
    simp_rw [hterm]
    rw [sum_antipode_mul_eq_smul r, counit_cstarIntegralProj, one_smul]
  have htrace (x : A) : φ₀ x = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x ∘ₗ Sinv2) := by
    have heq : LinearMap.mulLeft ℂ x ∘ₗ Sinv2 =
        ∑ i ∈ r.index, (φ₀ ∘ₗ LinearMap.mulRight ℂ (r.left i)).smulRight
          (x * Sinv (r.right i)) := by
      ext y
      have h2 := congrArg (fun z ↦ x * Sinv z) (hSinv_recon y)
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm] at h2
      simpa [Sinv2, LinearMap.sum_apply, LinearMap.smulRight_apply] using h2
    rw [heq, map_sum]
    simp_rw [LinearMap.trace_smulRight, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc,
      ← map_sum, ← Finset.mul_sum, hr_sum, mul_one]
  have hmod0 : φ₀ (b * a) = φ₀ (a * Sinv2 b) := by
    have h1 : LinearMap.mulLeft ℂ (b * a) ∘ₗ Sinv2 =
        LinearMap.mulLeft ℂ b ∘ₗ (LinearMap.mulLeft ℂ a ∘ₗ Sinv2) := by
      ext x; simp
    have h2 : (LinearMap.mulLeft ℂ a ∘ₗ Sinv2) ∘ₗ LinearMap.mulLeft ℂ b =
        LinearMap.mulLeft ℂ (a * Sinv2 b) ∘ₗ Sinv2 := by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, hSinv2_mul, mul_assoc]
    rw [htrace (b * a), h1, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm,
      Module.End.mul_eq_comp, h2, ← htrace (a * Sinv2 b)]
  have h := congrArg (φ e₀ * ·) hmod0
  change φ e₀ * ((φ e₀)⁻¹ * φ (b * a)) = φ e₀ * ((φ e₀)⁻¹ * φ (a * Sinv (Sinv b))) at h
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ he₀_ne, one_mul, one_mul] at h

variable (A)

/-- Every finite Hopf `C⋆`-algebra has an involutive Kac-type antipode (`S² = id`). -/
theorem isKacAntipode_of_finiteHopfCStar : IsKacAntipode ℂ A := by
  let φ := finiteHaarState A
  let hS := TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)
  let S : A →ₗ[ℂ] A := antipode ℂ
  let Sinv : A →ₗ[ℂ] A := TauCeti.HopfAlgebra.inverseAntipode hS
  let S2 : A →ₗ[ℂ] A := S.comp S
  let Sinv2 : A →ₗ[ℂ] A := Sinv.comp Sinv
  have hS_Sinv (x : A) : antipode ℂ (Sinv x) = x :=
    TauCeti.HopfAlgebra.antipode_inverseAntipode hS x
  have hSinv_S (x : A) : Sinv (antipode ℂ x) = x :=
    TauCeti.HopfAlgebra.inverseAntipode_antipode hS x
  have hmod (a b : A) : φ (b * a) = φ (a * Sinv2 b) :=
    finiteHaarState_mul_comm_inverseAntipode_sq a b
  have hmod2 (a b : A) : φ (b * a) = φ (a * S2 b) := by
    calc φ (b * a)
        = φ (antipode ℂ (b * a)) := (finiteHaarState_antipode (b * a)).symm
      _ = φ (antipode ℂ a * antipode ℂ b) := by rw [antipode_mul_antidistrib]
      _ = φ (antipode ℂ b * Sinv2 (antipode ℂ a)) := hmod (antipode ℂ b) (antipode ℂ a)
      _ = φ (antipode ℂ b * Sinv a) := by simp [Sinv2, hSinv_S]
      _ = φ (antipode ℂ (antipode ℂ b * Sinv a)) := (finiteHaarState_antipode _).symm
      _ = φ (a * S2 b) := by rw [antipode_mul_antidistrib, hS_Sinv]; rfl
  have hS2_eq_Sinv2 (b : A) : S2 b = Sinv2 b := by
    rw [← sub_eq_zero, ← φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot
      (nullSubmodule_finiteHaarState (A := A))]
    have hdiff := (hmod2 (star (S2 b - Sinv2 b)) b).symm.trans (hmod (star (S2 b - Sinv2 b)) b)
    rw [← sub_eq_zero, ← map_sub, ← mul_sub] at hdiff
    exact hdiff
  have hS4 (b : A) : S2 (S2 b) = b := by
    have h1 : S2 (S2 b) = S2 (Sinv2 b) := congrArg S2 (hS2_eq_Sinv2 b)
    rw [h1]
    change antipode ℂ (antipode ℂ (Sinv (Sinv b))) = b
    simp [hS_Sinv]
  have hS2_star (x : A) : S2 (star x) = star (S2 x) := by
    rw [hS2_eq_Sinv2]
    have h1 (y : A) : Sinv (star y) = star (antipode ℂ y) := by
      have h := congrArg star (TauCeti.HopfAlgebra.star_antipode_star_antipode (R := ℂ) y)
      rw [star_star] at h
      apply hS.injective
      rw [hS_Sinv, ← h]
    have h2 : Sinv (star (antipode ℂ x)) = star (antipode ℂ (antipode ℂ x)) := by
      apply hS.injective
      rw [hS_Sinv]
      have h := congrArg star
        (TauCeti.HopfAlgebra.star_antipode_star_antipode (R := ℂ) (antipode ℂ x))
      rw [star_star] at h
      exact h.symm
    change Sinv (Sinv (star x)) = star (S (S x))
    rw [h1 x]
    exact h2
  have hmod_S2 (u v : A) : φ (S2 u * v) = φ (v * u) := by
    calc φ (S2 u * v) = φ (v * S2 (S2 u)) := hmod2 v (S2 u)
      _ = φ (v * u) := by rw [hS4 u]
  rw [isKacAntipode_iff]
  intro a
  let x : A := a - S2 a
  have hS2_x : S2 x = -x := by simp only [x, map_sub, hS4, neg_sub]
  have hS2_star_x : S2 (star x) = -star x := by rw [hS2_star, hS2_x, star_neg]
  have hzero : φ (star x * x) + φ (x * star x) = 0 := by
    have h := hmod_S2 (star x) x
    rw [hS2_star_x, neg_mul, map_neg] at h
    linear_combination -h
  have hpos1 : 0 ≤ φ (star x * x) := φ.square_nonneg x
  have hpos2 : 0 ≤ φ (x * star x) := by simpa using φ.square_nonneg (star x)
  have hre_sum : (φ (star x * x)).re + (φ (x * star x)).re = 0 := by
    simpa using congrArg Complex.re hzero
  have hx_sq : φ (star x * x) = 0 := by
    have hre0 : (φ (star x * x)).re = 0 := by
      nlinarith [(Complex.nonneg_iff.mp hpos1).1, (Complex.nonneg_iff.mp hpos2).1]
    exact Complex.ext hre0 (Complex.nonneg_iff.mp hpos1).2.symm
  have hx0 : x = 0 :=
    (φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot
      (nullSubmodule_finiteHaarState (A := A)) x).mp hx_sq
  exact (sub_eq_zero.mp hx0).symm

variable {A}

/-- Pointwise antipode involutivity `antipode ℂ (antipode ℂ a) = a` in any finite Hopf
`C⋆`-algebra `A`. -/
theorem antipode_antipode_of_finiteHopfCStar (a : A) :
    antipode ℂ (antipode ℂ a) = a :=
  (isKacAntipode_of_finiteHopfCStar A).antipode_antipode a

/-- In any finite Hopf `C⋆`-algebra `A`, the antipode commutes with involution:
`antipode ℂ (star a) = star (antipode ℂ a)`. -/
theorem antipode_star_of_finiteHopfCStar (a : A) :
    antipode ℂ (star a) = star (antipode ℂ a) :=
  (isKacAntipode_iff_antipode_star (R := ℂ) (A := A)).mp (isKacAntipode_of_finiteHopfCStar A) a

/-- In any finite Hopf `C⋆`-algebra `A`, `inverseAntipode` coincides with `antipode ℂ`. -/
theorem inverseAntipode_eq_antipode_of_finiteHopfCStar :
    TauCeti.HopfAlgebra.inverseAntipode
      (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)) = antipode ℂ := by
  ext a
  apply (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := A)).injective
  rw [TauCeti.HopfAlgebra.antipode_inverseAntipode, antipode_antipode_of_finiteHopfCStar]

/-- Traciality of Van Daele's Haar state: `finiteHaarState A (a * b) = finiteHaarState A (b * a)`.
-/
theorem finiteHaarState_mul_comm (a b : A) :
    finiteHaarState A (a * b) = finiteHaarState A (b * a) :=
  (finiteHaarState_isHaarState A).map_mul_comm_of_isKacAntipode
    (isKacAntipode_of_finiteHopfCStar A) a b

end HaarStateAndKac

/-! ### 5. Non-Commutative Finite Group Algebra Witness -/

section Benchmarks

open scoped MonoidAlgebra

/-- Finite-dimensionality of `MonoidAlgebra ℂ (Equiv.Perm (Fin 3))` over `ℂ`. -/
local instance instFiniteDimensionalMonoidAlgebraPermFin3 :
    FiniteDimensional ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  Module.Finite.of_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ)

/-- Finite-dimensional GNS `C⋆`-algebra structure on `MonoidAlgebra ℂ (Equiv.Perm (Fin 3))`
induced by `MonoidAlgebra.haarState (Equiv.Perm (Fin 3))`. -/
@[instance_reducible]
noncomputable local instance instCStarAlgebraMonoidAlgebraPermFin3 :
    CStarAlgebra (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  let φ := MonoidAlgebra.haarState (Equiv.Perm (Fin 3))
  let hφ : φ.nullSubmodule = ⊥ :=
    φ.nullSubmodule_eq_bot_of_isRightInvariantIntegral
      (MonoidAlgebra.isHaarState_haarState (Equiv.Perm (Fin 3))).isRightInvariantIntegral
      (MonoidAlgebra.isHaarState_haarState (Equiv.Perm (Fin 3))).toLinearMap_ne_zero
  let π := φ.boundedRepresentation fun a ↦ (φ.leftMul a).continuous_of_finiteDimensional
  let _ := NormedRing.induced (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) π
    (φ.boundedRepresentation_injective_of_nullSubmodule_eq_bot _ hφ)
  let _ := NormedAlgebra.induced ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) π
  let _ : CompleteSpace (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    FiniteDimensional.completeSpace ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
  have hnorm (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) : ‖π a‖ * ‖π a‖ ≤ ‖π (star a * a)‖ := by
    rw [map_mul, StarHomClass.map_star]
    exact @CStarRing.norm_mul_self_le (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
      inferInstance inferInstance inferInstance (π a)
  { norm_mul_self_le := hnorm }

/-- Concrete non-commutative finite Hopf `C⋆`-algebra witness on
`MonoidAlgebra ℂ (Equiv.Perm (Fin 3))`: it is nontrivial, finite-dimensional, of Kac type
(`S² = id`), non-commutative, and its canonical `finiteHaarState` agrees with
`MonoidAlgebra.haarState (Equiv.Perm (Fin 3))`. -/
theorem exists_noncomm_finiteHopfCStar_permFin3 :
    Nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      FiniteDimensional ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      IsKacAntipode ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      (∃ a b : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)), a * b ≠ b * a) ∧
      finiteHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
        MonoidAlgebra.haarState (Equiv.Perm (Fin 3)) := by
  refine ⟨inferInstance, inferInstance, isKacAntipode_of_finiteHopfCStar _, ?_, ?_⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    refine ⟨MonoidAlgebra.single σ 1, MonoidAlgebra.single τ 1, fun h ↦ ?_⟩
    have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ x.coeff (σ * τ)) h
    have hne : σ * τ ≠ τ * σ := by decide
    simp [MonoidAlgebra.single_mul_single, hne] at hcoeff
  · exact (finiteHaarState_isHaarState _).eq
      (MonoidAlgebra.isHaarState_haarState (Equiv.Perm (Fin 3)))

end Benchmarks

end HopfAlgebra
