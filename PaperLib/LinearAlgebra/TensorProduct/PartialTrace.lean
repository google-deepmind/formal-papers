/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement

import Mathlib.LinearAlgebra.Contraction
import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Coordinate-Free and Bounded-Operator Partial Trace on Tensor Products

This module unifies the coordinate-free algebraic partial trace on tensor products of modules with
the bounded-operator partial trace calculus on tensor products of inner product spaces, together
with partial ket–bra operators, finite overcomplete systems, Uhlmann–Schrödinger purification
equivalence, and the two-qubit Bell state. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LinearMap.partialTraceRight`, `PaperLib.LinearMap.partialTraceLeft`: coordinate-free
  right and left partial trace `R`-linear maps on endomorphisms of `M ⊗[R] N` over a finite
  projective factor.
* `PaperLib.ContinuousLinearMap.partialKetRight`, `PaperLib.ContinuousLinearMap.partialBraRight`,
  `PaperLib.ContinuousLinearMap.partialKetLeft`, `PaperLib.ContinuousLinearMap.partialBraLeft`:
  right and left partial ket and partial bra continuous linear maps on `H₁ ⊗[ℂ] H₂`.
* `PaperLib.ContinuousLinearMap.IsOvercompleteSystem`: finite frame condition
  $\sum_j |\xi_j\rangle\langle\xi_j| = \mathrm{id}_H$.
* `PaperLib.ContinuousLinearMap.partialTraceRight`,
  `PaperLib.ContinuousLinearMap.partialTraceLeft`: bounded-operator partial traces
  $\mathrm{Tr}_{H_2}$ and $\mathrm{Tr}_{H_1}$ tracing out a finite-dimensional tensor factor.
* `PaperLib.ContinuousLinearMap.bellState`: the canonical maximally entangled two-qubit Bell state
  $\frac{1}{\sqrt{2}}(|0\rangle \otimes |0\rangle + |1\rangle \otimes |1\rangle)$.

## Main results

* `PaperLib.LinearMap.partialTraceRight_map`, `PaperLib.LinearMap.partialTraceLeft_map`,
  `PaperLib.LinearMap.partialTraceRight_id`, `PaperLib.LinearMap.partialTraceLeft_id`: action of
  algebraic partial traces on factorized endomorphisms and identities.
* `PaperLib.LinearMap.trace_comp_partialTraceRight`,
  `PaperLib.LinearMap.trace_comp_partialTraceLeft`,
  `PaperLib.LinearMap.trace_partialTraceRight`, `PaperLib.LinearMap.trace_partialTraceLeft`:
  universal trace-duality identities and full trace preservation.
* `PaperLib.LinearMap.inner_partialTraceRight_eq_sum`,
  `PaperLib.LinearMap.inner_partialTraceLeft_eq_sum`,
  `PaperLib.LinearMap.IsSymmetric.partialTraceRight`,
  `PaperLib.LinearMap.IsSymmetric.partialTraceLeft`,
  `PaperLib.LinearMap.IsPositive.partialTraceRight`,
  `PaperLib.LinearMap.IsPositive.partialTraceLeft`,
  `PaperLib.LinearMap.inner_partialTraceRight_rankOne_comp_map_id_rankOne`,
  `PaperLib.LinearMap.inner_partialTraceLeft_rankOne_comp_map_rankOne_id`: orthonormal Kraus
  expansions, symmetry and positivity preservation, and pure-state rank-one contractions over any
  `RCLike 𝕜`.
* `PaperLib.ContinuousLinearMap.inner_partialKetRight_eq`,
  `PaperLib.ContinuousLinearMap.adjoint_partialKetRight`,
  `PaperLib.ContinuousLinearMap.partialBraRight_comp_partialKetRight`,
  `PaperLib.ContinuousLinearMap.isStarProjection_partialKetRight_comp_partialBraRight`,
  `PaperLib.ContinuousLinearMap.range_partialKetRight_comp_partialBraRight` (and left counterparts):
  adjunction, contraction, projection, range, and tensor-intertwining identities.
* `PaperLib.ContinuousLinearMap.toLinearMap_partialTraceRight`,
  `PaperLib.ContinuousLinearMap.toLinearMap_partialTraceLeft`: exact agreement between the
  bounded-operator partial traces and the coordinate-free algebraic partial traces.
* `PaperLib.ContinuousLinearMap.partialTraceRight_eq_sum_of_isOvercompleteSystem`,
  `PaperLib.ContinuousLinearMap.partialTraceLeft_eq_sum_of_isOvercompleteSystem`,
  `PaperLib.ContinuousLinearMap.eq_partialTraceRight_iff_forall_trace`,
  `PaperLib.ContinuousLinearMap.partialTraceRight_rTensor_comp_rTensor`,
  `PaperLib.ContinuousLinearMap.partialTraceRight_lTensor_conj`,
  `PaperLib.ContinuousLinearMap.isPositive_partialTraceRight`,
  `PaperLib.ContinuousLinearMap.isDensityOperator_partialTraceRight` (and left counterparts):
  overcomplete-system independence, uniqueness from trace duality, bimodule compatibility,
  unitary conjugation invariance, and preservation of positivity and density operators.
* `PaperLib.ContinuousLinearMap.exists_linearIsometry_of_partialTraceRight_rankOne_eq`,
  `PaperLib.ContinuousLinearMap.purification_unitary_equiv`: isometric and unitary equivalence of
  purifications (Uhlmann–Schrödinger theorem).
* `PaperLib.ContinuousLinearMap.partialTraceRight_bellState`,
  `PaperLib.ContinuousLinearMap.partialTraceLeft_bellState`,
  `PaperLib.ContinuousLinearMap.not_isIdempotentElem_partialTraceRight_bellState`: maximally mixed
  reduced states and entanglement witness for the two-qubit Bell state.

## References

* N. Bourbaki, *Algebra I, Chapters 1–3*, Springer-Verlag, 1998, ISBN `3-540-64243-9`.
* R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2009,
  `doi:10.1515/9781400827787`.
* A. E. Rastegin, *Relations for certain symmetric norms and anti-norms before and after partial
  trace*, J. Stat. Phys. **148** (2012), 1040–1053, `doi:10.1007/s10955-012-0569-8`.
* K. Filipiak, D. Klein, and E. Vojtková, *The properties of partial trace and block trace
  operators of partitioned matrices*, Electron. J. Linear Algebra **34** (2018), 41–57,
  `doi:10.13001/1081-3810.3688`.
* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  `doi:10.1017/9781316848142`, ISBN `978-1-107-18056-7`.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th anniversary
  ed., Cambridge University Press, 2010, ISBN `978-1-107-00217-3`.
* R. Horodecki, P. Horodecki, M. Horodecki, and K. Horodecki, *Quantum entanglement*,
  Rev. Mod. Phys. **81** (2009), no. 2, 865–942, `doi:10.1103/revmodphys.81.865`.
* Abrar Ahmed Naqash, Fardeen Ahmad Sofi, Mohammad Haris Khan, Sundus Abdi, *Solving a Nonlinear
  Eigenvalue Equation in Quantum Information Theory: A Hybrid Approach to Entanglement
  Quantification*, arXiv:2511.11300 (2025) (source licensed under CC BY 4.0).

## Tags

partial trace, tensor product, partial ket, partial bra, overcomplete system, purification,
Uhlmann theorem, Bell state, bipartite quantum system, density operator
-/

public section

noncomputable section

open scoped InnerProductSpace TensorProduct ComplexOrder

namespace PaperLib

/-! ### Coordinate-free algebraic and inner-product partial trace on `LinearMap` -/

namespace LinearMap

section Algebraic

variable (R M N : Type*) [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section Right

variable [Module.Projective R N] [Module.Finite R N]

private def partialTraceRightEval : (N →ₗ[R] M ⊗[R] N) →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ
    _root_.LinearMap.lTensor M (_root_.LinearMap.trace R N) ∘ₗ
    (lTensorHomEquivHomLTensor R N M N).symm.toLinearMap

private lemma partialTraceRightEval_apply_tmul (m : M) (g : N →ₗ[R] N) :
    partialTraceRightEval R M N (lTensorHomEquivHomLTensor R N M N (m ⊗ₜ[R] g)) =
      (_root_.LinearMap.trace R N g) • m := by
  rw [partialTraceRightEval]
  simp only [_root_.LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, _root_.LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- Coordinate-free right partial trace `Tr_N : End_R(M ⊗_R N) →ₗ[R] End_R(M)` over a finite
projective `R`-module `N`, characterized on factorized maps by
`partialTraceRight R M N (TensorProduct.map f g) = (LinearMap.trace R N g) • f`. -/
def partialTraceRight : (M ⊗[R] N →ₗ[R] M ⊗[R] N) →ₗ[R] (M →ₗ[R] M) where
  toFun W :=
    partialTraceRightEval R M N ∘ₗ (_root_.LinearMap.compRight R W ∘ₗ TensorProduct.mk R M N)
  map_add' W₁ W₂ := by
    ext m
    simp only [_root_.LinearMap.coe_comp, Function.comp_apply, _root_.LinearMap.add_apply]
    have h : W₁ ∘ₗ TensorProduct.mk R M N m + W₂ ∘ₗ TensorProduct.mk R M N m =
        (W₁ + W₂) ∘ₗ TensorProduct.mk R M N m := by
      ext n; simp
    change partialTraceRightEval R M N ((W₁ + W₂) ∘ₗ TensorProduct.mk R M N m) =
      partialTraceRightEval R M N (W₁ ∘ₗ TensorProduct.mk R M N m) +
        partialTraceRightEval R M N (W₂ ∘ₗ TensorProduct.mk R M N m)
    rw [← h, map_add]
  map_smul' c W := by
    ext m
    simp only [_root_.LinearMap.coe_comp, Function.comp_apply, _root_.LinearMap.smul_apply,
      RingHom.id_apply]
    have h : c • (W ∘ₗ TensorProduct.mk R M N m) = (c • W) ∘ₗ TensorProduct.mk R M N m := by
      ext n; simp
    change partialTraceRightEval R M N ((c • W) ∘ₗ TensorProduct.mk R M N m) =
      c • partialTraceRightEval R M N (W ∘ₗ TensorProduct.mk R M N m)
    rw [← h, map_smul]

variable {R M N}

/-- Action of `PaperLib.LinearMap.partialTraceRight` on `TensorProduct.map f g`:
`Tr_N(f ⊗ g) = Tr_N(g) • f`. -/
@[simp]
theorem partialTraceRight_map (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    partialTraceRight R M N (TensorProduct.map f g) = (_root_.LinearMap.trace R N g) • f := by
  ext m
  have hfg : TensorProduct.map f g ∘ₗ TensorProduct.mk R M N m =
      lTensorHomEquivHomLTensor R N M N (f m ⊗ₜ[R] g) := by
    ext n
    simp [TensorProduct.lTensorHomToHomLTensor]
  change partialTraceRightEval R M N (TensorProduct.map f g ∘ₗ TensorProduct.mk R M N m) =
    ((_root_.LinearMap.trace R N g) • f) m
  rw [hfg, partialTraceRightEval_apply_tmul, _root_.LinearMap.smul_apply]

end Right

section RightFree

variable {R M N} [Module.Free R N] [Module.Finite R N]

/-- Right partial trace of the identity operator on `M ⊗[R] N` when `N` is finite free. -/
theorem partialTraceRight_id :
    partialTraceRight R M N _root_.LinearMap.id =
      (Module.finrank R N : R) • _root_.LinearMap.id := by
  rw [← TensorProduct.map_id, partialTraceRight_map, _root_.LinearMap.trace_id]

end RightFree

section Left

variable [Module.Projective R M] [Module.Finite R M]

/-- Coordinate-free left partial trace `Tr_M : End_R(M ⊗_R N) →ₗ[R] End_R(N)` over a finite
projective `R`-module `M`, obtained from `partialTraceRight` via `TensorProduct.comm`. -/
def partialTraceLeft : (M ⊗[R] N →ₗ[R] M ⊗[R] N) →ₗ[R] (N →ₗ[R] N) where
  toFun W := partialTraceRight R N M
    ((TensorProduct.comm R M N).toLinearMap ∘ₗ W ∘ₗ (TensorProduct.comm R N M).toLinearMap)
  map_add' W₁ W₂ := by
    have h : (TensorProduct.comm R M N).toLinearMap ∘ₗ (W₁ + W₂) ∘ₗ
          (TensorProduct.comm R N M).toLinearMap =
        ((TensorProduct.comm R M N).toLinearMap ∘ₗ W₁ ∘ₗ (TensorProduct.comm R N M).toLinearMap) +
          ((TensorProduct.comm R M N).toLinearMap ∘ₗ W₂ ∘ₗ
            (TensorProduct.comm R N M).toLinearMap) := by
      ext z; simp
    rw [h, map_add]
  map_smul' c W := by
    have h : (TensorProduct.comm R M N).toLinearMap ∘ₗ (c • W) ∘ₗ
          (TensorProduct.comm R N M).toLinearMap =
        c • ((TensorProduct.comm R M N).toLinearMap ∘ₗ W ∘ₗ
          (TensorProduct.comm R N M).toLinearMap) := by
      ext z; simp
    rw [h, map_smul, RingHom.id_apply]

variable {R M N}

/-- Action of `PaperLib.LinearMap.partialTraceLeft` on `TensorProduct.map f g`:
`Tr_M(f ⊗ g) = Tr_M(f) • g`. -/
@[simp]
theorem partialTraceLeft_map (f : M →ₗ[R] M) (g : N →ₗ[R] N) :
    partialTraceLeft R M N (TensorProduct.map f g) = (_root_.LinearMap.trace R M f) • g := by
  have hcomm : (TensorProduct.comm R M N).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ
      (TensorProduct.comm R N M).toLinearMap = TensorProduct.map g f := by
    apply TensorProduct.ext'
    intro n m
    simp
  change partialTraceRight R N M
      ((TensorProduct.comm R M N).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ
        (TensorProduct.comm R N M).toLinearMap) = _
  rw [hcomm, partialTraceRight_map]

end Left

section LeftFree

variable {R M N} [Module.Free R M] [Module.Finite R M]

/-- Left partial trace of the identity operator on `M ⊗[R] N` when `M` is finite free. -/
theorem partialTraceLeft_id :
    partialTraceLeft R M N _root_.LinearMap.id =
      (Module.finrank R M : R) • _root_.LinearMap.id := by
  rw [← TensorProduct.map_id, partialTraceLeft_map, _root_.LinearMap.trace_id]

end LeftFree

section BothFiniteFree

variable {R M N}
variable [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]

/-- Universal trace-duality identity for `partialTraceRight`:
`Tr_M(S ∘ Tr_N(W)) = Tr_{M ⊗ N}((S ⊗ id_N) ∘ W)`. -/
theorem trace_comp_partialTraceRight (S : M →ₗ[R] M) (W : M ⊗[R] N →ₗ[R] M ⊗[R] N) :
    _root_.LinearMap.trace R M (S ∘ₗ partialTraceRight R M N W) =
      _root_.LinearMap.trace R (M ⊗[R] N) (TensorProduct.map S _root_.LinearMap.id ∘ₗ W) := by
  obtain ⟨T, rfl⟩ := (homTensorHomEquiv R M N M N).surjective W
  induction T using TensorProduct.inductionOn with
  | tmul f g =>
    have hmap : homTensorHomEquiv R M N M N (f ⊗ₜ[R] g) = TensorProduct.map f g := by
      ext m n; simp
    rw [hmap, partialTraceRight_map, _root_.LinearMap.comp_smul, map_smul, smul_eq_mul,
      ← TensorProduct.map_comp, _root_.LinearMap.id_comp, _root_.LinearMap.trace_tensorProduct',
      mul_comm]
  | add x y ihx ihy =>
    rw [map_add, map_add, _root_.LinearMap.comp_add, map_add, _root_.LinearMap.comp_add, map_add,
      ihx, ihy]

/-- Universal trace-duality identity for `partialTraceLeft`:
`Tr_N(S ∘ Tr_M(W)) = Tr_{M ⊗ N}((id_M ⊗ S) ∘ W)`. -/
theorem trace_comp_partialTraceLeft (S : N →ₗ[R] N) (W : M ⊗[R] N →ₗ[R] M ⊗[R] N) :
    _root_.LinearMap.trace R N (S ∘ₗ partialTraceLeft R M N W) =
      _root_.LinearMap.trace R (M ⊗[R] N) (TensorProduct.map _root_.LinearMap.id S ∘ₗ W) := by
  obtain ⟨T, rfl⟩ := (homTensorHomEquiv R M N M N).surjective W
  induction T using TensorProduct.inductionOn with
  | tmul f g =>
    have hmap : homTensorHomEquiv R M N M N (f ⊗ₜ[R] g) = TensorProduct.map f g := by
      ext m n; simp
    rw [hmap, partialTraceLeft_map, _root_.LinearMap.comp_smul, map_smul, smul_eq_mul,
      ← TensorProduct.map_comp, _root_.LinearMap.id_comp, _root_.LinearMap.trace_tensorProduct']
  | add x y ihx ihy =>
    rw [map_add, map_add, _root_.LinearMap.comp_add, map_add, _root_.LinearMap.comp_add, map_add,
      ihx, ihy]

/-- Full trace preservation under `partialTraceRight`: `Tr_M(Tr_N(W)) = Tr_{M ⊗ N}(W)`. -/
@[simp]
theorem trace_partialTraceRight (W : M ⊗[R] N →ₗ[R] M ⊗[R] N) :
    _root_.LinearMap.trace R M (partialTraceRight R M N W) =
      _root_.LinearMap.trace R (M ⊗[R] N) W := by
  simpa using trace_comp_partialTraceRight (_root_.LinearMap.id : M →ₗ[R] M) W

/-- Full trace preservation under `partialTraceLeft`: `Tr_N(Tr_M(W)) = Tr_{M ⊗ N}(W)`. -/
@[simp]
theorem trace_partialTraceLeft (W : M ⊗[R] N →ₗ[R] M ⊗[R] N) :
    _root_.LinearMap.trace R N (partialTraceLeft R M N W) =
      _root_.LinearMap.trace R (M ⊗[R] N) W := by
  simpa using trace_comp_partialTraceLeft (_root_.LinearMap.id : N →ₗ[R] N) W

end BothFiniteFree

end Algebraic

section Hilbert

open InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private lemma trace_rankOne_comp (x y : E) (T : E →ₗ[𝕜] E) :
    _root_.LinearMap.trace 𝕜 E ((rankOne 𝕜 y x).toLinearMap ∘ₗ T) = ⟪x, T y⟫_𝕜 := by
  have hcomp : (rankOne 𝕜 y x).toLinearMap ∘ₗ T = ((innerₛₗ 𝕜 x).comp T).smulRight y := by
    ext z
    simp
  rw [hcomp, _root_.LinearMap.trace_smulRight]
  simp

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
private lemma tensorProduct_map_rankOne (x y : E) (u v : F) :
    TensorProduct.map (rankOne 𝕜 y x).toLinearMap (rankOne 𝕜 v u).toLinearMap =
      (rankOne 𝕜 (y ⊗ₜ[𝕜] v) (x ⊗ₜ[𝕜] u)).toLinearMap := by
  apply TensorProduct.ext'
  intro a b
  simp only [TensorProduct.map_tmul, _root_.ContinuousLinearMap.coe_coe, rankOne_apply,
    TensorProduct.inner_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    mul_comm]

/-- Orthonormal Kraus-sum formula for matrix elements of `partialTraceRight`:
`⟪x, partialTraceRight 𝕜 E F W y⟫_𝕜 = ∑ k, ⟪x ⊗ₜ b k, W (y ⊗ₜ b k)⟫_𝕜`. -/
theorem inner_partialTraceRight_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 F)
    (W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) (x y : E) :
    ⟪x, partialTraceRight 𝕜 E F W y⟫_𝕜 = ∑ k : ι, ⟪x ⊗ₜ[𝕜] b k, W (y ⊗ₜ[𝕜] b k)⟫_𝕜 := by
  rw [← trace_rankOne_comp x y (partialTraceRight 𝕜 E F W), trace_comp_partialTraceRight]
  have hid : (_root_.LinearMap.id : F →ₗ[𝕜] F) =
      ∑ k : ι, (rankOne 𝕜 (b k) (b k)).toLinearMap := by
    have hclm := b.sum_rankOne_eq_id
    ext v
    have hv := DFunLike.congr_fun hclm v
    simpa [_root_.LinearMap.sum_apply, sum_apply] using hv.symm
  have hcomp :
      TensorProduct.map (rankOne 𝕜 y x).toLinearMap (_root_.LinearMap.id : F →ₗ[𝕜] F) ∘ₗ W =
      ∑ k : ι, ((rankOne 𝕜 (y ⊗ₜ[𝕜] b k) (x ⊗ₜ[𝕜] b k)).toLinearMap ∘ₗ W) := by
    have hmap : TensorProduct.map (rankOne 𝕜 y x).toLinearMap (_root_.LinearMap.id : F →ₗ[𝕜] F) =
        ∑ k : ι, (rankOne 𝕜 (y ⊗ₜ[𝕜] b k) (x ⊗ₜ[𝕜] b k)).toLinearMap := by
      rw [hid]
      apply TensorProduct.ext'
      intro a c
      rw [TensorProduct.map_tmul, _root_.LinearMap.sum_apply, _root_.LinearMap.sum_apply,
        TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TensorProduct.map_tmul, tensorProduct_map_rankOne]
    rw [hmap]
    ext z
    simp [_root_.LinearMap.sum_apply]
  rw [hcomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact trace_rankOne_comp (x ⊗ₜ[𝕜] b k) (y ⊗ₜ[𝕜] b k) W

/-- Orthonormal Kraus-sum formula for matrix elements of `partialTraceLeft`:
`⟪u, partialTraceLeft 𝕜 E F W v⟫_𝕜 = ∑ k, ⟪b k ⊗ₜ u, W (b k ⊗ₜ v)⟫_𝕜`. -/
theorem inner_partialTraceLeft_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F) (u v : F) :
    ⟪u, partialTraceLeft 𝕜 E F W v⟫_𝕜 = ∑ k : ι, ⟪b k ⊗ₜ[𝕜] u, W (b k ⊗ₜ[𝕜] v)⟫_𝕜 := by
  change ⟪u, partialTraceRight 𝕜 F E
      ((TensorProduct.comm 𝕜 E F).toLinearMap ∘ₗ W ∘ₗ (TensorProduct.comm 𝕜 F E).toLinearMap) v⟫_𝕜 =
    _
  rw [inner_partialTraceRight_eq_sum b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiso : ∀ z₁ z₂ : E ⊗[𝕜] F,
      ⟪TensorProduct.comm 𝕜 E F z₁, TensorProduct.comm 𝕜 E F z₂⟫_𝕜 = ⟪z₁, z₂⟫_𝕜 := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul a₁ c₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul a₂ c₂ => simp [TensorProduct.inner_tmul, mul_comm]
      | add p q ihp ihq => rw [map_add, inner_add_right, inner_add_right, ihp, ihq]
    | add p q ihp ihq => rw [map_add, inner_add_left, inner_add_left, ihp, ihq]
  have h1 : u ⊗ₜ[𝕜] b k = TensorProduct.comm 𝕜 E F (b k ⊗ₜ[𝕜] u) := rfl
  rw [h1]
  simpa using hiso (b k ⊗ₜ[𝕜] u) (W (b k ⊗ₜ[𝕜] v))

/-- `partialTraceRight` preserves symmetric linear operators (`LinearMap.IsSymmetric`). -/
theorem IsSymmetric.partialTraceRight {W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hW : W.IsSymmetric) :
    (partialTraceRight 𝕜 E F W).IsSymmetric := by
  let b := stdOrthonormalBasis 𝕜 F
  intro x y
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_partialTraceRight_eq_sum b, inner_partialTraceRight_eq_sum b, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_conj_symm, hW (x ⊗ₜ[𝕜] b k) (y ⊗ₜ[𝕜] b k)]

/-- `partialTraceLeft` preserves symmetric linear operators (`LinearMap.IsSymmetric`). -/
theorem IsSymmetric.partialTraceLeft {W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hW : W.IsSymmetric) :
    (partialTraceLeft 𝕜 E F W).IsSymmetric := by
  let b := stdOrthonormalBasis 𝕜 E
  intro u v
  conv_lhs => rw [← inner_conj_symm]
  rw [inner_partialTraceLeft_eq_sum b, inner_partialTraceLeft_eq_sum b, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_conj_symm, hW (b k ⊗ₜ[𝕜] u) (b k ⊗ₜ[𝕜] v)]

/-- `partialTraceRight` preserves positive semidefinite operators (`LinearMap.IsPositive`). -/
theorem IsPositive.partialTraceRight {W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hW : W.IsPositive) :
    (partialTraceRight 𝕜 E F W).IsPositive := by
  refine ⟨IsSymmetric.partialTraceRight hW.isSymmetric, fun x ↦ ?_⟩
  let b := stdOrthonormalBasis 𝕜 F
  rw [IsSymmetric.partialTraceRight hW.isSymmetric x x, inner_partialTraceRight_eq_sum b, map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact hW.re_inner_nonneg_right (x ⊗ₜ[𝕜] b k)

/-- `partialTraceLeft` preserves positive semidefinite operators (`LinearMap.IsPositive`). -/
theorem IsPositive.partialTraceLeft {W : E ⊗[𝕜] F →ₗ[𝕜] E ⊗[𝕜] F} (hW : W.IsPositive) :
    (partialTraceLeft 𝕜 E F W).IsPositive := by
  refine ⟨IsSymmetric.partialTraceLeft hW.isSymmetric, fun u ↦ ?_⟩
  let b := stdOrthonormalBasis 𝕜 E
  rw [IsSymmetric.partialTraceLeft hW.isSymmetric u u, inner_partialTraceLeft_eq_sum b, map_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact hW.re_inner_nonneg_right (b k ⊗ₜ[𝕜] u)

/-- Matrix elements of `Tr_F(|ψ⟩⟨ψ| ∘ (id_E ⊗ |φ⟩⟨φ|))`:
`⟪x, Tr_F(|ψ⟩⟨ψ| (id_E ⊗ |φ⟩⟨φ|)) y⟫_𝕜 = ⟪x ⊗ₜ φ, ψ⟫_𝕜 * ⟪ψ, y ⊗ₜ φ⟫_𝕜`. -/
theorem inner_partialTraceRight_rankOne_comp_map_id_rankOne
    (ψ : E ⊗[𝕜] F) (φ : F) (x y : E) :
    ⟪x, partialTraceRight 𝕜 E F
      ((rankOne 𝕜 ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map _root_.LinearMap.id (rankOne 𝕜 φ φ).toLinearMap) y⟫_𝕜 =
      ⟪x ⊗ₜ[𝕜] φ, ψ⟫_𝕜 * ⟪ψ, y ⊗ₜ[𝕜] φ⟫_𝕜 := by
  rw [← trace_rankOne_comp x y, trace_comp_partialTraceRight]
  have hcyc : _root_.LinearMap.trace 𝕜 (E ⊗[𝕜] F)
      (TensorProduct.map (rankOne 𝕜 y x).toLinearMap _root_.LinearMap.id ∘ₗ
        ((rankOne 𝕜 ψ ψ).toLinearMap ∘ₗ
          TensorProduct.map _root_.LinearMap.id (rankOne 𝕜 φ φ).toLinearMap)) =
      _root_.LinearMap.trace 𝕜 (E ⊗[𝕜] F)
        ((TensorProduct.map _root_.LinearMap.id (rankOne 𝕜 φ φ).toLinearMap ∘ₗ
            TensorProduct.map (rankOne 𝕜 y x).toLinearMap _root_.LinearMap.id) ∘ₗ
          (rankOne 𝕜 ψ ψ).toLinearMap) := by
    rw [← _root_.LinearMap.comp_assoc]
    exact _root_.LinearMap.trace_comp_comm' _ _
  rw [hcyc, ← TensorProduct.map_comp, _root_.LinearMap.id_comp, _root_.LinearMap.comp_id,
    tensorProduct_map_rankOne]
  have hcomp : (rankOne 𝕜 (y ⊗ₜ[𝕜] φ) (x ⊗ₜ[𝕜] φ)).toLinearMap ∘ₗ (rankOne 𝕜 ψ ψ).toLinearMap =
      ⟪x ⊗ₜ[𝕜] φ, ψ⟫_𝕜 • (rankOne 𝕜 (y ⊗ₜ[𝕜] φ) ψ).toLinearMap := by
    ext z
    simp [smul_smul, mul_comm]
  rw [hcomp, map_smul, smul_eq_mul]
  congr 1
  exact InnerProductSpace.trace_rankOne (y ⊗ₜ[𝕜] φ) ψ

/-- Matrix elements of `Tr_E(|ψ⟩⟨ψ| ∘ (|φ⟩⟨φ| ⊗ id_F))`:
`⟪u, Tr_E(|ψ⟩⟨ψ| (|φ⟩⟨φ| ⊗ id_F)) v⟫_𝕜 = ⟪φ ⊗ₜ u, ψ⟫_𝕜 * ⟪ψ, φ ⊗ₜ v⟫_𝕜`. -/
theorem inner_partialTraceLeft_rankOne_comp_map_rankOne_id
    (ψ : E ⊗[𝕜] F) (φ : E) (u v : F) :
    ⟪u, partialTraceLeft 𝕜 E F
      ((rankOne 𝕜 ψ ψ).toLinearMap ∘ₗ
        TensorProduct.map (rankOne 𝕜 φ φ).toLinearMap _root_.LinearMap.id) v⟫_𝕜 =
      ⟪φ ⊗ₜ[𝕜] u, ψ⟫_𝕜 * ⟪ψ, φ ⊗ₜ[𝕜] v⟫_𝕜 := by
  rw [← trace_rankOne_comp u v, trace_comp_partialTraceLeft]
  have hcyc : _root_.LinearMap.trace 𝕜 (E ⊗[𝕜] F)
      (TensorProduct.map _root_.LinearMap.id (rankOne 𝕜 v u).toLinearMap ∘ₗ
        ((rankOne 𝕜 ψ ψ).toLinearMap ∘ₗ
          TensorProduct.map (rankOne 𝕜 φ φ).toLinearMap _root_.LinearMap.id)) =
      _root_.LinearMap.trace 𝕜 (E ⊗[𝕜] F)
        ((TensorProduct.map (rankOne 𝕜 φ φ).toLinearMap _root_.LinearMap.id ∘ₗ
            TensorProduct.map _root_.LinearMap.id (rankOne 𝕜 v u).toLinearMap) ∘ₗ
          (rankOne 𝕜 ψ ψ).toLinearMap) := by
    rw [← _root_.LinearMap.comp_assoc]
    exact _root_.LinearMap.trace_comp_comm' _ _
  rw [hcyc, ← TensorProduct.map_comp, _root_.LinearMap.id_comp, _root_.LinearMap.comp_id,
    tensorProduct_map_rankOne]
  have hcomp : (rankOne 𝕜 (φ ⊗ₜ[𝕜] v) (φ ⊗ₜ[𝕜] u)).toLinearMap ∘ₗ (rankOne 𝕜 ψ ψ).toLinearMap =
      ⟪φ ⊗ₜ[𝕜] u, ψ⟫_𝕜 • (rankOne 𝕜 (φ ⊗ₜ[𝕜] v) ψ).toLinearMap := by
    ext z
    simp [smul_smul, mul_comm]
  rw [hcomp, map_smul, smul_eq_mul]
  congr 1
  exact InnerProductSpace.trace_rankOne (φ ⊗ₜ[𝕜] v) ψ

end Hilbert

section HilbertWitness

/-- Non-vacuity witness on two qubits: the right partial trace of the identity operator on
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)` equals `2 • LinearMap.id`. -/
theorem partialTraceRight_id_fin_two :
    partialTraceRight ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) _root_.LinearMap.id =
      (2 : ℂ) • _root_.LinearMap.id := by
  rw [partialTraceRight_id]
  simp [finrank_euclideanSpace]

end HilbertWitness

end LinearMap

/-! ### Partial ket–bra operators, overcomplete systems, bounded-operator partial trace,
and purification equivalence -/

namespace ContinuousLinearMap

open TensorProduct
open _root_.ContinuousLinearMap (coe_inj comp_assoc comp_apply coe_coe adjoint_inner_left
  adjoint_comp adjoint_adjoint star_eq_adjoint toLinearMap_mul isPositive_toLinearMap_iff
  smul_comp id_comp comp_add add_comp rTensor_tmul lTensor_tmul)
open InnerProductSpace (rankOne rankOne_apply trace_mul_rankOne trace_rankOne_mul)
open _root_.LinearMap (trace trace_eq_sum_inner trace_mul_comm)
open OrthonormalBasis (tensorProduct_apply)

section PartialKetBra

variable {H₁ H₁' H₂ H₂' : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂] [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂']

variable (H₁) in
/-- Right partial ket $|\xi\rangle_R : H_1 \toL[\mathbb{C}] H_1 \otimes_{\mathbb{C}} H_2$. -/
def partialKetRight (ξ : H₂) : H₁ →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  (mkL ℂ H₁ H₂).flip ξ

/-- Pointwise evaluation of `partialKetRight`. -/
@[simp, grind =]
lemma partialKetRight_apply (ξ : H₂) (ψ : H₁) :
    partialKetRight H₁ ξ ψ = ψ ⊗ₜ[ℂ] ξ := by
  rfl

variable (H₁) in
/-- Right partial bra $\langle\xi|_R : H_1 \otimes_{\mathbb{C}} H_2 \toL[\mathbb{C}] H_1$. -/
def partialBraRight (ξ : H₂) : (H₁ ⊗[ℂ] H₂) →L[ℂ] H₁ :=
  (ridIsometry ℂ H₁ : (H₁ ⊗[ℂ] ℂ) →L[ℂ] H₁) ∘L (innerSL ℂ ξ).lTensor H₁

/-- Evaluation of `partialBraRight` on a pure tensor $\psi \otimes \eta$. -/
@[simp, grind =]
lemma partialBraRight_tmul (ξ : H₂) (ψ : H₁) (η : H₂) :
    partialBraRight H₁ ξ (ψ ⊗ₜ[ℂ] η) = ⟪ξ, η⟫_ℂ • ψ := by
  simp [partialBraRight]

variable (H₂) in
/-- Left partial ket $|\xi\rangle_L : H_2 \toL[\mathbb{C}] H_1 \otimes_{\mathbb{C}} H_2$. -/
def partialKetLeft (ξ : H₁) : H₂ →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  mkL ℂ H₁ H₂ ξ

/-- Pointwise evaluation of `partialKetLeft`. -/
@[simp, grind =]
lemma partialKetLeft_apply (ξ : H₁) (ψ : H₂) :
    partialKetLeft H₂ ξ ψ = ξ ⊗ₜ[ℂ] ψ := by
  rfl

variable (H₂) in
/-- Left partial bra $\langle\xi|_L : H_1 \otimes_{\mathbb{C}} H_2 \toL[\mathbb{C}] H_2$. -/
def partialBraLeft (ξ : H₁) : (H₁ ⊗[ℂ] H₂) →L[ℂ] H₂ :=
  (lidIsometry ℂ H₂ : (ℂ ⊗[ℂ] H₂) →L[ℂ] H₂) ∘L (innerSL ℂ ξ).rTensor H₂

/-- Evaluation of `partialBraLeft` on a pure tensor $\eta \otimes \psi$. -/
@[simp, grind =]
lemma partialBraLeft_tmul (ξ η : H₁) (ψ : H₂) :
    partialBraLeft H₂ ξ (η ⊗ₜ[ℂ] ψ) = ⟪ξ, η⟫_ℂ • ψ := by
  simp [partialBraLeft]

private lemma partialKetLeft_eq_comm_comp (ξ : H₁) :
    partialKetLeft H₂ ξ =
      (commIsometry ℂ H₂ H₁ : (H₂ ⊗[ℂ] H₁) →L[ℂ] (H₁ ⊗[ℂ] H₂)) ∘L partialKetRight H₂ ξ := by
  ext ψ
  simp

private lemma partialBraLeft_eq_comp_comm (ξ : H₁) :
    partialBraLeft H₂ ξ =
      partialBraRight H₂ ξ ∘L (commIsometry ℂ H₁ H₂ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₂ ⊗[ℂ] H₁)) :=
  coe_inj.mp <| ext' fun _ _ ↦ by simp

/-- Inner-product adjunction between `partialKetRight` and `partialBraRight`. -/
theorem inner_partialKetRight_eq (ξ : H₂) (φ : H₁ ⊗[ℂ] H₂) (ψ : H₁) :
    ⟪φ, partialKetRight H₁ ξ ψ⟫_ℂ = ⟪partialBraRight H₁ ξ φ, ψ⟫_ℂ :=
  φ.inductionOn (fun _ _ ↦ by simp [inner_smul_left, inner_conj_symm, mul_comm])
    (fun _ _ hu hv ↦ by rw [inner_add_left, map_add, inner_add_left, hu, hv])

/-- Inner-product adjunction between `partialKetLeft` and `partialBraLeft`. -/
theorem inner_partialKetLeft_eq (ξ : H₁) (φ : H₁ ⊗[ℂ] H₂) (ψ : H₂) :
    ⟪φ, partialKetLeft H₂ ξ ψ⟫_ℂ = ⟪partialBraLeft H₂ ξ φ, ψ⟫_ℂ :=
  φ.inductionOn (fun _ _ ↦ by simp [inner_smul_left, inner_conj_symm])
    (fun _ _ hu hv ↦ by rw [inner_add_left, map_add, inner_add_left, hu, hv])

private lemma inner_partialBraRight_eq (ξ : H₂) (ψ : H₁) (φ : H₁ ⊗[ℂ] H₂) :
    ⟪ψ, partialBraRight H₁ ξ φ⟫_ℂ = ⟪partialKetRight H₁ ξ ψ, φ⟫_ℂ :=
  φ.inductionOn (fun _ _ ↦ by simp [inner_smul_right, mul_comm])
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_right, inner_add_right, hu, hv])

private lemma inner_partialBraLeft_eq (ξ : H₁) (ψ : H₂) (φ : H₁ ⊗[ℂ] H₂) :
    ⟪ψ, partialBraLeft H₂ ξ φ⟫_ℂ = ⟪partialKetLeft H₂ ξ ψ, φ⟫_ℂ :=
  φ.inductionOn (fun _ _ ↦ by simp [inner_smul_right])
    (fun _ _ hu hv ↦ by rw [map_add, inner_add_right, inner_add_right, hu, hv])

/-- Hilbert-space adjoint of `partialKetRight`. -/
@[simp]
theorem adjoint_partialKetRight [CompleteSpace H₁] [CompleteSpace (H₁ ⊗[ℂ] H₂)] (ξ : H₂) :
    (partialKetRight H₁ ξ).adjoint = partialBraRight H₁ ξ := by
  ext φ
  exact ext_inner_right ℂ fun ψ ↦ by rw [adjoint_inner_left, inner_partialKetRight_eq]

/-- Hilbert-space adjoint of `partialBraRight`. -/
@[simp]
theorem adjoint_partialBraRight [CompleteSpace H₁] [CompleteSpace (H₁ ⊗[ℂ] H₂)] (ξ : H₂) :
    (partialBraRight H₁ ξ).adjoint = partialKetRight H₁ ξ := by
  rw [← adjoint_partialKetRight, adjoint_adjoint]

/-- Hilbert-space adjoint of `partialKetLeft`. -/
@[simp]
theorem adjoint_partialKetLeft [CompleteSpace H₂] [CompleteSpace (H₁ ⊗[ℂ] H₂)] (ξ : H₁) :
    (partialKetLeft H₂ ξ).adjoint = partialBraLeft H₂ ξ := by
  ext φ
  exact ext_inner_right ℂ fun ψ ↦ by rw [adjoint_inner_left, inner_partialKetLeft_eq]

/-- Hilbert-space adjoint of `partialBraLeft`. -/
@[simp]
theorem adjoint_partialBraLeft [CompleteSpace H₂] [CompleteSpace (H₁ ⊗[ℂ] H₂)] (ξ : H₁) :
    (partialBraLeft H₂ ξ).adjoint = partialKetLeft H₂ ξ := by
  rw [← adjoint_partialKetLeft, adjoint_adjoint]

/-- Right partial bra–ket contraction scales the identity on $H_1$. -/
@[simp]
theorem partialBraRight_comp_partialKetRight (η ξ : H₂) :
    partialBraRight H₁ η ∘L partialKetRight H₁ ξ = ⟪η, ξ⟫_ℂ • .id ℂ H₁ := by
  ext ψ
  simp

/-- Left partial bra–ket contraction scales the identity on $H_2$. -/
@[simp]
theorem partialBraLeft_comp_partialKetLeft (η ξ : H₁) :
    partialBraLeft H₂ η ∘L partialKetLeft H₂ ξ = ⟪η, ξ⟫_ℂ • .id ℂ H₂ := by
  ext ψ
  simp

/-- For $\|\xi\| = 1$, `partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ` is a $*$-projection. -/
theorem isStarProjection_partialKetRight_comp_partialBraRight
    [CompleteSpace H₁] [CompleteSpace (H₁ ⊗[ℂ] H₂)] {ξ : H₂} (hξ : ‖ξ‖ = 1) :
    IsStarProjection (partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ) := by
  have h1 : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]
    simp
  refine ⟨?_, by simp [IsSelfAdjoint, star_eq_adjoint, adjoint_comp]⟩
  change (partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ) ∘L _ = _
  rw [comp_assoc, ← comp_assoc (partialBraRight H₁ ξ), partialBraRight_comp_partialKetRight, h1,
    one_smul, id_comp]

/-- For $\|\xi\| = 1$, `partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ` is a $*$-projection. -/
theorem isStarProjection_partialKetLeft_comp_partialBraLeft
    [CompleteSpace H₂] [CompleteSpace (H₁ ⊗[ℂ] H₂)] {ξ : H₁} (hξ : ‖ξ‖ = 1) :
    IsStarProjection (partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ) := by
  have h1 : ⟪ξ, ξ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hξ]
    simp
  refine ⟨?_, by simp [IsSelfAdjoint, star_eq_adjoint, adjoint_comp]⟩
  change (partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ) ∘L _ = _
  rw [comp_assoc, ← comp_assoc (partialBraLeft H₂ ξ), partialBraLeft_comp_partialKetLeft, h1,
    one_smul, id_comp]

/-- Range characterization for `partialKetRight H₁ ξ`. -/
theorem mem_range_partialKetRight_iff {ξ : H₂} {x : H₁ ⊗[ℂ] H₂} :
    x ∈ _root_.LinearMap.range (partialKetRight H₁ ξ).toLinearMap ↔ ∃ ψ : H₁, x = ψ ⊗ₜ[ℂ] ξ := by
  simp [eq_comm]

/-- Range equality for `partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ`. -/
theorem range_partialKetRight_comp_partialBraRight (ξ : H₂) :
    _root_.LinearMap.range (partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ).toLinearMap =
      _root_.LinearMap.range (partialKetRight H₁ ξ).toLinearMap := by
  refine le_antisymm (_root_.LinearMap.range_comp_le_range _ _) ?_
  by_cases hξ : ξ = 0
  · subst hξ
    rintro _ ⟨ψ, rfl⟩
    exact ⟨0, by simp⟩
  · have hne : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
    rintro _ ⟨ψ, rfl⟩
    exact ⟨(⟪ξ, ξ⟫_ℂ)⁻¹ • (ψ ⊗ₜ[ℂ] ξ), by
      simp only [coe_coe, comp_apply, map_smul, partialBraRight_tmul, partialKetRight_apply,
        smul_smul, inv_mul_cancel₀ hne, one_smul]⟩

/-- Membership in the range of `partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ`. -/
theorem mem_range_partialKetRight_comp_partialBraRight_iff {ξ : H₂} {x : H₁ ⊗[ℂ] H₂} :
    x ∈ _root_.LinearMap.range (partialKetRight H₁ ξ ∘L partialBraRight H₁ ξ).toLinearMap ↔
      ∃ ψ : H₁, x = ψ ⊗ₜ[ℂ] ξ := by
  rw [range_partialKetRight_comp_partialBraRight, mem_range_partialKetRight_iff]

/-- Range characterization for `partialKetLeft H₂ ξ`. -/
theorem mem_range_partialKetLeft_iff {ξ : H₁} {x : H₁ ⊗[ℂ] H₂} :
    x ∈ _root_.LinearMap.range (partialKetLeft H₂ ξ).toLinearMap ↔ ∃ ψ : H₂, x = ξ ⊗ₜ[ℂ] ψ := by
  simp [eq_comm]

/-- Range equality for `partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ`. -/
theorem range_partialKetLeft_comp_partialBraLeft (ξ : H₁) :
    _root_.LinearMap.range (partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ).toLinearMap =
      _root_.LinearMap.range (partialKetLeft H₂ ξ).toLinearMap := by
  refine le_antisymm (_root_.LinearMap.range_comp_le_range _ _) ?_
  by_cases hξ : ξ = 0
  · subst hξ
    rintro _ ⟨ψ, rfl⟩
    exact ⟨0, by simp⟩
  · have hne : ⟪ξ, ξ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hξ
    rintro _ ⟨ψ, rfl⟩
    exact ⟨(⟪ξ, ξ⟫_ℂ)⁻¹ • (ξ ⊗ₜ[ℂ] ψ), by
      simp only [coe_coe, comp_apply, map_smul, partialBraLeft_tmul, partialKetLeft_apply,
        smul_smul, inv_mul_cancel₀ hne, one_smul]⟩

/-- Membership in the range of `partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ`. -/
theorem mem_range_partialKetLeft_comp_partialBraLeft_iff {ξ : H₁} {x : H₁ ⊗[ℂ] H₂} :
    x ∈ _root_.LinearMap.range (partialKetLeft H₂ ξ ∘L partialBraLeft H₂ ξ).toLinearMap ↔
      ∃ ψ : H₂, x = ξ ⊗ₜ[ℂ] ψ := by
  rw [range_partialKetLeft_comp_partialBraLeft, mem_range_partialKetLeft_iff]

/-- Intertwining of `partialKetRight` with a continuous linear map on $H_1$. -/
theorem partialKetRight_comp (X : H₁ →L[ℂ] H₁') (ξ : H₂) :
    partialKetRight H₁' ξ ∘L X = X.rTensor H₂ ∘L partialKetRight H₁ ξ := by
  ext ψ
  simp

/-- Intertwining of `partialBraRight` with a continuous linear map on $H_1$. -/
theorem comp_partialBraRight (X : H₁ →L[ℂ] H₁') (ξ : H₂) :
    X ∘L partialBraRight H₁ ξ = partialBraRight H₁' ξ ∘L X.rTensor H₂ :=
  coe_inj.mp <| ext' fun _ _ ↦ by simp

/-- Intertwining of `TensorProduct.mapL X Y` with `partialKetRight`. -/
theorem mapL_comp_partialKetRight (X : H₁ →L[ℂ] H₁') (Y : H₂ →L[ℂ] H₂') (ξ : H₂) :
    mapL X Y ∘L partialKetRight H₁ ξ = partialKetRight H₁' (Y ξ) ∘L X := by
  ext ψ
  simp

/-- Intertwining of `partialBraRight` with `TensorProduct.mapL X Y`. -/
theorem partialBraRight_comp_mapL [CompleteSpace H₂] [CompleteSpace H₂']
    (X : H₁ →L[ℂ] H₁') (Y : H₂ →L[ℂ] H₂') (η : H₂') :
    partialBraRight H₁' η ∘L mapL X Y = X ∘L partialBraRight H₁ (Y.adjoint η) :=
  coe_inj.mp <| ext' fun _ _ ↦ by simp [adjoint_inner_left]

/-- Intertwining of `partialKetLeft` with a continuous linear map on $H_2$. -/
theorem partialKetLeft_comp (Y : H₂ →L[ℂ] H₂') (ξ : H₁) :
    partialKetLeft H₂' ξ ∘L Y = Y.lTensor H₁ ∘L partialKetLeft H₂ ξ := by
  ext ψ
  simp

/-- Intertwining of `partialBraLeft` with a continuous linear map on $H_2$. -/
theorem comp_partialBraLeft (Y : H₂ →L[ℂ] H₂') (ξ : H₁) :
    Y ∘L partialBraLeft H₂ ξ = partialBraLeft H₂' ξ ∘L Y.lTensor H₁ :=
  coe_inj.mp <| ext' fun _ _ ↦ by simp

/-- Intertwining of `TensorProduct.mapL X Y` with `partialKetLeft`. -/
theorem mapL_comp_partialKetLeft (X : H₁ →L[ℂ] H₁') (Y : H₂ →L[ℂ] H₂') (ξ : H₁) :
    mapL X Y ∘L partialKetLeft H₂ ξ = partialKetLeft H₂' (X ξ) ∘L Y := by
  ext ψ
  simp

/-- Intertwining of `partialBraLeft` with `TensorProduct.mapL X Y`. -/
theorem partialBraLeft_comp_mapL [CompleteSpace H₁] [CompleteSpace H₁']
    (X : H₁ →L[ℂ] H₁') (Y : H₂ →L[ℂ] H₂') (η : H₁') :
    partialBraLeft H₂' η ∘L mapL X Y = Y ∘L partialBraLeft H₂ (X.adjoint η) :=
  coe_inj.mp <| ext' fun _ _ ↦ by simp [adjoint_inner_left]

end PartialKetBra

section OvercompleteSystems

variable {ι : Type*} [Fintype ι] {H H₁ H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Finite family $\xi$ satisfying $\sum_j |\xi_j\rangle\langle\xi_j| = \mathrm{id}_H$. -/
def IsOvercompleteSystem (ξ : ι → H) : Prop :=
  ∑ j, rankOne ℂ (ξ j) (ξ j) = .id ℂ H

/-- Unfolding equivalence for `IsOvercompleteSystem`. -/
@[grind =]
lemma isOvercompleteSystem_iff (ξ : ι → H) :
    IsOvercompleteSystem ξ ↔ ∑ j, rankOne ℂ (ξ j) (ξ j) = .id ℂ H :=
  Iff.rfl

/-- Pointwise vector expansion characterization of `IsOvercompleteSystem`. -/
theorem isOvercompleteSystem_iff_forall (ξ : ι → H) :
    IsOvercompleteSystem ξ ↔ ∀ ψ : H, ∑ j, ⟪ξ j, ψ⟫_ℂ • ξ j = ψ := by
  simp [isOvercompleteSystem_iff, _root_.ContinuousLinearMap.ext_iff]

/-- Every finite orthonormal basis of $H$ forms an overcomplete system. -/
theorem isOvercompleteSystem_orthonormalBasis (b : OrthonormalBasis ι ℂ H) :
    IsOvercompleteSystem b :=
  (isOvercompleteSystem_iff_forall b).mpr b.sum_repr'

/-- Bipartite resolution of the identity from an overcomplete system on $H_2$. -/
theorem sum_partialKetRight_comp_partialBraRight_of_isOvercompleteSystem {ξ : ι → H₂}
    (hξ : IsOvercompleteSystem ξ) :
    ∑ j, partialKetRight H₁ (ξ j) ∘L partialBraRight H₁ (ξ j) = .id ℂ (H₁ ⊗[ℂ] H₂) :=
  coe_inj.mp <| ext' fun x y ↦ by
    rw [coe_coe, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [comp_apply, partialBraRight_tmul, partialKetRight_apply, smul_tmul, ← tmul_sum,
      (isOvercompleteSystem_iff_forall ξ).mp hξ y]
    rfl

/-- Bipartite resolution of the identity from an overcomplete system on $H_1$. -/
theorem sum_partialKetLeft_comp_partialBraLeft_of_isOvercompleteSystem {ξ : ι → H₁}
    (hξ : IsOvercompleteSystem ξ) :
    ∑ j, partialKetLeft H₂ (ξ j) ∘L partialBraLeft H₂ (ξ j) = .id ℂ (H₁ ⊗[ℂ] H₂) :=
  coe_inj.mp <| ext' fun x y ↦ by
    rw [coe_coe, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [comp_apply, partialBraLeft_tmul, partialKetLeft_apply, ← smul_tmul, ← sum_tmul,
      (isOvercompleteSystem_iff_forall ξ).mp hξ x]
    rfl

end OvercompleteSystems

section PartialTrace

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma sum_partialBraRight_comp_partialKetRight_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ξ : ι → H₂} {η : κ → H₂} (hξ : IsOvercompleteSystem ξ) (hη : IsOvercompleteSystem η)
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    ∑ i, partialBraRight H₁ (ξ i) ∘L X ∘L partialKetRight H₁ (ξ i) =
      ∑ j, partialBraRight H₁ (η j) ∘L X ∘L partialKetRight H₁ (η j) := by
  ext x
  refine ext_inner_right ℂ fun y ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, comp_apply, sum_inner, partialKetRight_apply]
  have h1 (i : ι) : ⟪partialBraRight H₁ (ξ i) (X (x ⊗ₜ[ℂ] ξ i)), y⟫_ℂ =
      ∑ j, ⟪ξ i, η j⟫_ℂ * ⟪partialBraRight H₁ (ξ i) (X (x ⊗ₜ[ℂ] η j)), y⟫_ℂ := by
    have hx : X (x ⊗ₜ[ℂ] ξ i) = ∑ j, ⟪η j, ξ i⟫_ℂ • X (x ⊗ₜ[ℂ] η j) := by
      conv_lhs => rw [← (isOvercompleteSystem_iff_forall η).mp hη (ξ i), tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [tmul_smul, map_smul]
    rw [hx, map_sum, sum_inner]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, inner_smul_left, inner_conj_symm]
  have h2 (j : κ) : ⟪partialBraRight H₁ (η j) (X (x ⊗ₜ[ℂ] η j)), y⟫_ℂ =
      ∑ i, ⟪ξ i, η j⟫_ℂ * ⟪partialBraRight H₁ (ξ i) (X (x ⊗ₜ[ℂ] η j)), y⟫_ℂ := by
    rw [← inner_partialKetRight_eq, partialKetRight_apply]
    have hy : y ⊗ₜ[ℂ] η j = ∑ i, (⟪ξ i, η j⟫_ℂ • y) ⊗ₜ[ℂ] ξ i := by
      conv_lhs => rw [← (isOvercompleteSystem_iff_forall ξ).mp hξ (η j), tmul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (smul_tmul _ _ _).symm
    rw [hy, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← partialKetRight_apply (ξ i), inner_partialKetRight_eq, inner_smul_right]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Right bounded-operator partial trace $\mathrm{Tr}_{H_2}$ tracing out a finite-dimensional
$H_2$, valid without finite-dimensionality assumptions on $H_1$. -/
def partialTraceRight [FiniteDimensional ℂ H₂] :
    ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ] (H₁ →L[ℂ] H₁) where
  toFun X := ∑ i, partialBraRight H₁ (stdOrthonormalBasis ℂ H₂ i) ∘L X ∘L
    partialKetRight H₁ (stdOrthonormalBasis ℂ H₂ i)
  map_add' _ _ := by simp [comp_add, add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private lemma partialTraceRight_eq_sum_std [FiniteDimensional ℂ H₂]
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceRight X = ∑ i, partialBraRight H₁ (stdOrthonormalBasis ℂ H₂ i) ∘L X ∘L
      partialKetRight H₁ (stdOrthonormalBasis ℂ H₂ i) :=
  rfl

/-- Left bounded-operator partial trace $\mathrm{Tr}_{H_1}$ tracing out a finite-dimensional
$H_1$, valid without finite-dimensionality assumptions on $H_2$. -/
def partialTraceLeft [FiniteDimensional ℂ H₁] :
    ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) →ₗ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun X := ∑ i, partialBraLeft H₂ (stdOrthonormalBasis ℂ H₁ i) ∘L X ∘L
    partialKetLeft H₂ (stdOrthonormalBasis ℂ H₁ i)
  map_add' _ _ := by simp [comp_add, add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private lemma partialTraceLeft_eq_sum_std [FiniteDimensional ℂ H₁]
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceLeft X = ∑ i, partialBraLeft H₂ (stdOrthonormalBasis ℂ H₁ i) ∘L X ∘L
      partialKetLeft H₂ (stdOrthonormalBasis ℂ H₁ i) :=
  rfl

private lemma partialTraceLeft_eq_partialTraceRight_comm [FiniteDimensional ℂ H₁]
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceLeft X = partialTraceRight
      ((commIsometry ℂ H₁ H₂ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₂ ⊗[ℂ] H₁)) ∘L X ∘L
        (commIsometry ℂ H₂ H₁ : (H₂ ⊗[ℂ] H₁) →L[ℂ] (H₁ ⊗[ℂ] H₂))) := by
  rw [partialTraceLeft_eq_sum_std, partialTraceRight_eq_sum_std]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialBraLeft_eq_comp_comm, partialKetLeft_eq_comm_comp]
  simp only [comp_assoc]

/-- Overcomplete sum representation of `partialTraceRight`. -/
theorem partialTraceRight_eq_sum_of_isOvercompleteSystem [FiniteDimensional ℂ H₂]
    {ι : Type*} [Fintype ι] {ξ : ι → H₂} (hξ : IsOvercompleteSystem ξ)
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceRight X = ∑ j, partialBraRight H₁ (ξ j) ∘L X ∘L partialKetRight H₁ (ξ j) :=
  sum_partialBraRight_comp_partialKetRight_eq
    (isOvercompleteSystem_orthonormalBasis (stdOrthonormalBasis ℂ H₂)) hξ X

/-- Overcomplete sum representation of `partialTraceLeft`. -/
theorem partialTraceLeft_eq_sum_of_isOvercompleteSystem [FiniteDimensional ℂ H₁]
    {ι : Type*} [Fintype ι] {ξ : ι → H₁} (hξ : IsOvercompleteSystem ξ)
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceLeft X = ∑ j, partialBraLeft H₂ (ξ j) ∘L X ∘L partialKetLeft H₂ (ξ j) := by
  rw [partialTraceLeft_eq_partialTraceRight_comm,
    partialTraceRight_eq_sum_of_isOvercompleteSystem hξ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialBraLeft_eq_comp_comm, partialKetLeft_eq_comm_comp]
  simp only [comp_assoc]

/-- Exact bridge: the underlying linear map of `PaperLib.ContinuousLinearMap.partialTraceRight`
equals the coordinate-free algebraic partial trace `PaperLib.LinearMap.partialTraceRight`, even
when `H₁` is infinite-dimensional. -/
theorem toLinearMap_partialTraceRight [FiniteDimensional ℂ H₂]
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceRight X).toLinearMap =
      PaperLib.LinearMap.partialTraceRight ℂ H₁ H₂ X.toLinearMap := by
  let b := stdOrthonormalBasis ℂ H₂
  have hid := sum_partialKetRight_comp_partialBraRight_of_isOvercompleteSystem (H₁ := H₁)
    (isOvercompleteSystem_orthonormalBasis b)
  ext m
  have hf : X.toLinearMap ∘ₗ TensorProduct.mk ℂ H₁ H₂ m =
      lTensorHomEquivHomLTensor ℂ H₂ H₁ H₂
        (∑ i, ∑ j, partialBraRight H₁ (b j) (X (m ⊗ₜ[ℂ] b i)) ⊗ₜ[ℂ]
          (rankOne ℂ (b j) (b i)).toLinearMap) := by
    ext v
    have hv : X (m ⊗ₜ[ℂ] v) = ∑ i, ⟪b i, v⟫_ℂ • X (m ⊗ₜ[ℂ] b i) := by
      conv_lhs => rw [← b.sum_repr' v, tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [tmul_smul, map_smul]
    have hsplit (z : H₁ ⊗[ℂ] H₂) : z = ∑ j, partialBraRight H₁ (b j) z ⊗ₜ[ℂ] b j := by
      have hz := DFunLike.congr_fun hid z
      simpa [FunLike.coe_sum, Finset.sum_apply] using hz.symm
    simp only [_root_.LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply, coe_coe,
      map_sum, _root_.LinearMap.sum_apply]
    rw [hv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hsplit (X (m ⊗ₜ[ℂ] b i)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [TensorProduct.lTensorHomToHomLTensor]
  have htr (i j : Fin (Module.finrank ℂ H₂)) :
      trace ℂ H₂ (rankOne ℂ (b j) (b i)).toLinearMap = if i = j then 1 else 0 := by
    rw [InnerProductSpace.trace_rankOne]
    simpa [eq_comm] using b.inner_eq_ite (i := i) (j := j)
  change (partialTraceRight X) m =
    PaperLib.LinearMap.partialTraceRightEval ℂ H₁ H₂
      (X.toLinearMap ∘ₗ TensorProduct.mk ℂ H₁ H₂ m)
  rw [partialTraceRight_eq_sum_std, hf, map_sum (lTensorHomEquivHomLTensor ℂ H₂ H₁ H₂), map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, comp_apply, partialKetRight_apply]
  symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum (lTensorHomEquivHomLTensor ℂ H₂ H₁ H₂), map_sum]
  have hterm : ∑ j, PaperLib.LinearMap.partialTraceRightEval ℂ H₁ H₂
      (lTensorHomEquivHomLTensor ℂ H₂ H₁ H₂
        (partialBraRight H₁ (b j) (X (m ⊗ₜ[ℂ] b i)) ⊗ₜ[ℂ]
          (rankOne ℂ (b j) (b i)).toLinearMap)) =
      ∑ j, (if i = j then (1 : ℂ) else 0) • partialBraRight H₁ (b j) (X (m ⊗ₜ[ℂ] b i)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PaperLib.LinearMap.partialTraceRightEval_apply_tmul, htr]
  rw [hterm]
  simp [b]

/-- Exact bridge: the underlying linear map of `PaperLib.ContinuousLinearMap.partialTraceLeft`
equals the coordinate-free algebraic partial trace `PaperLib.LinearMap.partialTraceLeft`, even
when `H₂` is infinite-dimensional. -/
theorem toLinearMap_partialTraceLeft [FiniteDimensional ℂ H₁]
    (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceLeft X).toLinearMap =
      PaperLib.LinearMap.partialTraceLeft ℂ H₁ H₂ X.toLinearMap := by
  rw [partialTraceLeft_eq_partialTraceRight_comm, toLinearMap_partialTraceRight]
  rfl

/-- Right partial trace of $A \otimes B$ equals $\mathrm{Tr}(B)\,A$. -/
@[simp]
theorem partialTraceRight_mapL [FiniteDimensional ℂ H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    partialTraceRight (mapL A B) = (trace ℂ H₂ B.toLinearMap) • A := by
  apply coe_inj.mp
  rw [toLinearMap_partialTraceRight, _root_.ContinuousLinearMap.toLinearMap_smul]
  simp

/-- Left partial trace of $A \otimes B$ equals $\mathrm{Tr}(A)\,B$. -/
@[simp]
theorem partialTraceLeft_mapL [FiniteDimensional ℂ H₁]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) :
    partialTraceLeft (mapL A B) = (trace ℂ H₁ A.toLinearMap) • B := by
  apply coe_inj.mp
  rw [toLinearMap_partialTraceLeft, _root_.ContinuousLinearMap.toLinearMap_smul]
  simp

/-- Bimodule compatibility of `partialTraceRight` with operators on $H_1$. -/
theorem partialTraceRight_rTensor_comp_rTensor [FiniteDimensional ℂ H₂]
    (A A' : H₁ →L[ℂ] H₁) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceRight (A.rTensor H₂ ∘L X ∘L A'.rTensor H₂) = A ∘L partialTraceRight X ∘L A' := by
  ext x
  simp only [partialTraceRight_eq_sum_std, FunLike.coe_sum, Finset.sum_apply, comp_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hL := DFunLike.congr_fun (comp_partialBraRight A (stdOrthonormalBasis ℂ H₂ j))
  have hR := DFunLike.congr_fun (partialKetRight_comp A' (stdOrthonormalBasis ℂ H₂ j)) x
  simp only [comp_apply] at hL hR
  rw [← hR, ← hL]

/-- Bimodule compatibility of `partialTraceLeft` with operators on $H_2$. -/
theorem partialTraceLeft_lTensor_comp_lTensor [FiniteDimensional ℂ H₁]
    (B B' : H₂ →L[ℂ] H₂) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceLeft (B.lTensor H₁ ∘L X ∘L B'.lTensor H₁) = B ∘L partialTraceLeft X ∘L B' := by
  ext y
  simp only [partialTraceLeft_eq_sum_std, FunLike.coe_sum, Finset.sum_apply, comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hL := DFunLike.congr_fun (comp_partialBraLeft B (stdOrthonormalBasis ℂ H₁ i))
  have hR := DFunLike.congr_fun (partialKetLeft_comp B' (stdOrthonormalBasis ℂ H₁ i)) y
  simp only [comp_apply] at hL hR
  rw [← hR, ← hL]

/-- Unitary conjugation invariance of `partialTraceRight` on $H_2$. -/
theorem partialTraceRight_lTensor_conj [FiniteDimensional ℂ H₂]
    (U₂ : H₂ ≃ₗᵢ[ℂ] H₂) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceRight ((U₂ : H₂ →L[ℂ] H₂).lTensor H₁ ∘L X ∘L
      (U₂.symm : H₂ →L[ℂ] H₂).lTensor H₁) = partialTraceRight X := by
  rw [partialTraceRight_eq_sum_std, partialTraceRight_eq_sum_of_isOvercompleteSystem
    (isOvercompleteSystem_orthonormalBasis ((stdOrthonormalBasis ℂ H₂).map U₂.symm))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hk : (U₂.symm : H₂ →L[ℂ] H₂).lTensor H₁ ∘L
      partialKetRight H₁ (stdOrthonormalBasis ℂ H₂ j) =
      partialKetRight H₁ (((stdOrthonormalBasis ℂ H₂).map U₂.symm) j) := by
    ext x
    simp
  have hb : partialBraRight H₁ (stdOrthonormalBasis ℂ H₂ j) ∘L (U₂ : H₂ →L[ℂ] H₂).lTensor H₁ =
      partialBraRight H₁ (((stdOrthonormalBasis ℂ H₂).map U₂.symm) j) :=
    coe_inj.mp <| ext' fun _ _ ↦ by simp [LinearIsometryEquiv.inner_map_eq_flip]
  simp only [comp_assoc, hk]
  rw [← comp_assoc, hb]

/-- Unitary conjugation invariance of `partialTraceLeft` on $H_1$. -/
theorem partialTraceLeft_rTensor_conj [FiniteDimensional ℂ H₁]
    (U₁ : H₁ ≃ₗᵢ[ℂ] H₁) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceLeft ((U₁ : H₁ →L[ℂ] H₁).rTensor H₂ ∘L X ∘L
      (U₁.symm : H₁ →L[ℂ] H₁).rTensor H₂) = partialTraceLeft X := by
  let S₁ := (commIsometry ℂ H₁ H₂ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₂ ⊗[ℂ] H₁))
  let S₂ := (commIsometry ℂ H₂ H₁ : (H₂ ⊗[ℂ] H₁) →L[ℂ] (H₁ ⊗[ℂ] H₂))
  have h1 : S₁ ∘L (U₁ : H₁ →L[ℂ] H₁).rTensor H₂ = (U₁ : H₁ →L[ℂ] H₁).lTensor H₂ ∘L S₁ :=
    coe_inj.mp <| ext' fun _ _ ↦ rfl
  have h2 : (U₁.symm : H₁ →L[ℂ] H₁).rTensor H₂ ∘L S₂ = S₂ ∘L (U₁.symm : H₁ →L[ℂ] H₁).lTensor H₂ :=
    coe_inj.mp <| ext' fun _ _ ↦ rfl
  rw [partialTraceLeft_eq_partialTraceRight_comm, partialTraceLeft_eq_partialTraceRight_comm X]
  change partialTraceRight (S₁ ∘L _ ∘L S₂) = partialTraceRight (S₁ ∘L X ∘L S₂)
  rw [← comp_assoc, ← comp_assoc, h1]
  simp only [comp_assoc, h2]
  simpa only [comp_assoc] using partialTraceRight_lTensor_conj U₁ (S₁ ∘L X ∘L S₂)

/-- `partialTraceRight` commutes with the Hilbert-space adjoint. -/
@[simp]
theorem adjoint_partialTraceRight [CompleteSpace H₁] [CompleteSpace (H₁ ⊗[ℂ] H₂)]
    [FiniteDimensional ℂ H₂] (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceRight X).adjoint = partialTraceRight X.adjoint := by
  rw [partialTraceRight_eq_sum_std, partialTraceRight_eq_sum_std, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [adjoint_comp, comp_assoc]

/-- `partialTraceLeft` commutes with the Hilbert-space adjoint. -/
@[simp]
theorem adjoint_partialTraceLeft [CompleteSpace H₂] [CompleteSpace (H₁ ⊗[ℂ] H₂)]
    [FiniteDimensional ℂ H₁] (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (partialTraceLeft X).adjoint = partialTraceLeft X.adjoint := by
  rw [partialTraceLeft_eq_sum_std, partialTraceLeft_eq_sum_std, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [adjoint_comp, comp_assoc]

/-- `partialTraceRight` preserves operator positivity (without requiring
`FiniteDimensional ℂ H₁`). -/
theorem isPositive_partialTraceRight [FiniteDimensional ℂ H₂]
    {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hX : X.IsPositive) :
    (partialTraceRight X).IsPositive := by
  have hsum (u : H₁) : (partialTraceRight X : H₁ →ₗ[ℂ] H₁) u = ∑ j,
      partialBraRight H₁ (stdOrthonormalBasis ℂ H₂ j)
        (X (partialKetRight H₁ (stdOrthonormalBasis ℂ H₂ j) u)) := by
    rw [partialTraceRight_eq_sum_std]
    simp
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪(partialTraceRight X : H₁ →ₗ[ℂ] H₁) u, v⟫_ℂ =
      ⟪u, (partialTraceRight X : H₁ →ₗ[ℂ] H₁) v⟫_ℂ
    rw [hsum u, hsum v, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← inner_partialKetRight_eq, inner_partialBraRight_eq]
    exact hX.isSymmetric _ _
  · change 0 ≤ RCLike.re ⟪(partialTraceRight X : H₁ →ₗ[ℂ] H₁) u, u⟫_ℂ
    rw [hsum u, sum_inner, map_sum]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [← inner_partialKetRight_eq]
      exact hX.re_inner_nonneg_left _

/-- `partialTraceLeft` preserves operator positivity (without requiring
`FiniteDimensional ℂ H₂`). -/
theorem isPositive_partialTraceLeft [FiniteDimensional ℂ H₁]
    {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hX : X.IsPositive) :
    (partialTraceLeft X).IsPositive := by
  rw [partialTraceLeft_eq_partialTraceRight_comm]
  refine isPositive_partialTraceRight ?_
  rw [← isPositive_toLinearMap_iff]
  exact (_root_.LinearMap.isPositive_linearIsometryEquiv_conj_iff (commIsometry ℂ H₁ H₂)).mpr
    ((isPositive_toLinearMap_iff X).mp hX)

section TraceDuality

variable [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]

/-- Commuted right trace duality: $\mathrm{Tr}(A\,\mathrm{Tr}_{H_2}(X)) =
\mathrm{Tr}((A \otimes I)\,X)$. -/
theorem trace_mul_partialTraceRight (A : H₁ →L[ℂ] H₁) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    trace ℂ H₁ (A * partialTraceRight X).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (A.rTensor H₂ * X).toLinearMap := by
  have hr : (A.rTensor H₂).toLinearMap = TensorProduct.map A.toLinearMap _root_.LinearMap.id :=
    ext' fun _ _ ↦ rfl
  rw [toLinearMap_mul, toLinearMap_partialTraceRight, toLinearMap_mul, hr]
  exact PaperLib.LinearMap.trace_comp_partialTraceRight A.toLinearMap X.toLinearMap

/-- Right trace duality: $\mathrm{Tr}(\mathrm{Tr}_{H_2}(X)\,A) = \mathrm{Tr}(X(A \otimes I))$. -/
theorem trace_partialTraceRight_mul (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) (A : H₁ →L[ℂ] H₁) :
    trace ℂ H₁ (partialTraceRight X * A).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (X * A.rTensor H₂).toLinearMap := by
  rw [toLinearMap_mul, trace_mul_comm, ← toLinearMap_mul, trace_mul_partialTraceRight,
    toLinearMap_mul, trace_mul_comm, ← toLinearMap_mul]

/-- Commuted left trace duality: $\mathrm{Tr}(B\,\mathrm{Tr}_{H_1}(X)) =
\mathrm{Tr}((I \otimes B)\,X)$. -/
theorem trace_mul_partialTraceLeft (B : H₂ →L[ℂ] H₂) (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    trace ℂ H₂ (B * partialTraceLeft X).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (B.lTensor H₁ * X).toLinearMap := by
  have hl : (B.lTensor H₁).toLinearMap = TensorProduct.map _root_.LinearMap.id B.toLinearMap :=
    ext' fun _ _ ↦ rfl
  rw [toLinearMap_mul, toLinearMap_partialTraceLeft, toLinearMap_mul, hl]
  exact PaperLib.LinearMap.trace_comp_partialTraceLeft B.toLinearMap X.toLinearMap

/-- Left trace duality: $\mathrm{Tr}(\mathrm{Tr}_{H_1}(X)\,B) = \mathrm{Tr}(X(I \otimes B))$. -/
theorem trace_partialTraceLeft_mul (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) (B : H₂ →L[ℂ] H₂) :
    trace ℂ H₂ (partialTraceLeft X * B).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (X * B.lTensor H₁).toLinearMap := by
  rw [toLinearMap_mul, trace_mul_comm, ← toLinearMap_mul, trace_mul_partialTraceLeft,
    toLinearMap_mul, trace_mul_comm, ← toLinearMap_mul]

/-- Uniqueness of `partialTraceRight X` from trace duality. -/
theorem eq_partialTraceRight_iff_forall_trace
    {Y : H₁ →L[ℂ] H₁} {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} :
    Y = partialTraceRight X ↔ ∀ A : H₁ →L[ℂ] H₁, trace ℂ H₁ (Y * A).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (X * A.rTensor H₂).toLinearMap := by
  refine ⟨fun h A ↦ h ▸ trace_partialTraceRight_mul X A, fun h ↦ ?_⟩
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [← trace_mul_rankOne Y x y, ← trace_mul_rankOne (partialTraceRight X) x y, ← toLinearMap_mul,
    ← toLinearMap_mul, h (rankOne ℂ x y), trace_partialTraceRight_mul]

/-- Uniqueness of `partialTraceLeft X` from trace duality. -/
theorem eq_partialTraceLeft_iff_forall_trace
    {Y : H₂ →L[ℂ] H₂} {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} :
    Y = partialTraceLeft X ↔ ∀ B : H₂ →L[ℂ] H₂, trace ℂ H₂ (Y * B).toLinearMap =
      trace ℂ (H₁ ⊗[ℂ] H₂) (X * B.lTensor H₁).toLinearMap := by
  refine ⟨fun h B ↦ h ▸ trace_partialTraceLeft_mul X B, fun h ↦ ?_⟩
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [← trace_mul_rankOne Y x y, ← trace_mul_rankOne (partialTraceLeft X) x y, ← toLinearMap_mul,
    ← toLinearMap_mul, h (rankOne ℂ x y), trace_partialTraceLeft_mul]

/-- `partialTraceRight` preserves the full algebraic trace. -/
@[simp]
theorem trace_partialTraceRight (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    trace ℂ H₁ (partialTraceRight X).toLinearMap = trace ℂ (H₁ ⊗[ℂ] H₂) X.toLinearMap := by
  rw [toLinearMap_partialTraceRight, PaperLib.LinearMap.trace_partialTraceRight]

/-- `partialTraceLeft` preserves the full algebraic trace. -/
@[simp]
theorem trace_partialTraceLeft (X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    trace ℂ H₂ (partialTraceLeft X).toLinearMap = trace ℂ (H₁ ⊗[ℂ] H₂) X.toLinearMap := by
  rw [toLinearMap_partialTraceLeft, PaperLib.LinearMap.trace_partialTraceLeft]

/-- `partialTraceRight` maps bipartite density operators to reduced density operators on $H_1$. -/
theorem isDensityOperator_partialTraceRight
    {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)}
    (hX : QuantumInformation.IsDensityOperator X.toLinearMap) :
    QuantumInformation.IsDensityOperator (partialTraceRight X).toLinearMap :=
  ⟨(isPositive_toLinearMap_iff _).mpr
    (isPositive_partialTraceRight ((isPositive_toLinearMap_iff X).mp hX.isPositive)),
    by rw [trace_partialTraceRight, hX.trace_eq_one]⟩

/-- `partialTraceLeft` maps bipartite density operators to reduced density operators on $H_2$. -/
theorem isDensityOperator_partialTraceLeft
    {X : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)}
    (hX : QuantumInformation.IsDensityOperator X.toLinearMap) :
    QuantumInformation.IsDensityOperator (partialTraceLeft X).toLinearMap :=
  ⟨(isPositive_toLinearMap_iff _).mpr
    (isPositive_partialTraceLeft ((isPositive_toLinearMap_iff X).mp hX.isPositive)),
    by rw [trace_partialTraceLeft, hX.trace_eq_one]⟩

end TraceDuality

end PartialTrace

section PurificationAndBell

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [FiniteDimensional ℂ H₃]

/-- Matrix-element identity for a right-traced pure-state reduced operator. -/
theorem inner_partialTraceRight_rankOne (φ : H₁ ⊗[ℂ] H₂) (x y : H₁) :
    ⟪y, partialTraceRight (rankOne ℂ φ φ) x⟫_ℂ =
      ⟪partialBraLeft H₂ x φ, partialBraLeft H₂ y φ⟫_ℂ := by
  have hr : (rankOne ℂ x y).rTensor H₂ = partialKetLeft H₂ x ∘L partialBraLeft H₂ y :=
    coe_inj.mp <| ext' fun _ _ ↦ by simp [smul_tmul]
  rw [← trace_mul_rankOne (partialTraceRight _) x y, ← toLinearMap_mul,
    trace_partialTraceRight_mul, toLinearMap_mul, trace_rankOne_mul, hr, comp_apply,
    inner_partialKetLeft_eq]

/-- Matrix-element identity for a left-traced pure-state reduced operator. -/
theorem inner_partialTraceLeft_rankOne (φ : H₁ ⊗[ℂ] H₂) (x y : H₂) :
    ⟪y, partialTraceLeft (rankOne ℂ φ φ) x⟫_ℂ =
      ⟪partialBraRight H₁ x φ, partialBraRight H₁ y φ⟫_ℂ := by
  have hl : (rankOne ℂ x y).lTensor H₁ = partialKetRight H₁ x ∘L partialBraRight H₁ y :=
    coe_inj.mp <| ext' fun _ _ ↦ by simp [tmul_smul]
  rw [← trace_mul_rankOne (partialTraceLeft _) x y, ← toLinearMap_mul, trace_partialTraceLeft_mul,
    toLinearMap_mul, trace_rankOne_mul, hl, comp_apply, inner_partialKetRight_eq]

/-- Isometric invariance of the left reduced operator under $I \otimes R$. -/
theorem partialTraceRight_rankOne_lTensor (R : H₂ →ₗᵢ[ℂ] H₃) (φ : H₁ ⊗[ℂ] H₂) :
    partialTraceRight (rankOne ℂ (R.lTensor H₁ φ) (R.lTensor H₁ φ)) =
      partialTraceRight (rankOne ℂ φ φ) := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  have hb (z : H₁) : partialBraLeft H₃ z (R.lTensor H₁ φ) = R (partialBraLeft H₂ z φ) := by
    simpa using (DFunLike.congr_fun (comp_partialBraLeft R.toContinuousLinearMap z) φ).symm
  rw [inner_partialTraceRight_rankOne, inner_partialTraceRight_rankOne, hb x, hb y,
    R.inner_map_map]

/-- Isometric invariance of the right reduced operator under $R \otimes I$. -/
theorem partialTraceLeft_rankOne_rTensor (R : H₁ →ₗᵢ[ℂ] H₃) (φ : H₁ ⊗[ℂ] H₂) :
    partialTraceLeft (rankOne ℂ (R.rTensor H₂ φ) (R.rTensor H₂ φ)) =
      partialTraceLeft (rankOne ℂ φ φ) := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  have hb (z : H₂) : partialBraRight H₃ z (R.rTensor H₂ φ) = R (partialBraRight H₁ z φ) := by
    simpa using (DFunLike.congr_fun (comp_partialBraRight R.toContinuousLinearMap z) φ).symm
  rw [inner_partialTraceLeft_rankOne, inner_partialTraceLeft_rankOne, hb x, hb y, R.inner_map_map]

/-- **Isometric equivalence of purifications.** Equal reduced states on $H_1$ with
$\dim_{\mathbb{C}} H_2 \le \dim_{\mathbb{C}} H_3$ imply $(\mathrm{id}_{H_1} \otimes R)\varphi_1 =
\varphi_2$ for a linear isometry $R : H_2 \toₗᵢ[\mathbb{C}] H_3$. -/
theorem exists_linearIsometry_of_partialTraceRight_rankOne_eq
    {φ₁ : H₁ ⊗[ℂ] H₂} {φ₂ : H₁ ⊗[ℂ] H₃} (hdim : Module.finrank ℂ H₂ ≤ Module.finrank ℂ H₃)
    (h : partialTraceRight (rankOne ℂ φ₁ φ₁) = partialTraceRight (rankOne ℂ φ₂ φ₂)) :
    ∃ R : H₂ →ₗᵢ[ℂ] H₃, R.lTensor H₁ φ₁ = φ₂ := by
  obtain ⟨L⟩ : Nonempty (H₂ →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ H₃))) :=
    EuclideanSpace.nonempty_linearIsometry_iff_finrank_le.mpr (by simpa using hdim)
  let J : H₂ →ₗᵢ[ℂ] H₃ := (stdOrthonormalBasis ℂ H₃).repr.symm.toLinearIsometry.comp L
  have hgram (x y : H₁) : ⟪J (partialBraLeft H₂ x φ₁), J (partialBraLeft H₂ y φ₁)⟫_ℂ =
      ⟪partialBraLeft H₃ x φ₂, partialBraLeft H₃ y φ₂⟫_ℂ := by
    rw [J.inner_map_map, ← inner_partialTraceRight_rankOne, h, inner_partialTraceRight_rankOne]
  obtain ⟨U₃, hU₃⟩ := TauCeti.exists_linearIsometryEquiv_of_inner_eq hgram
  let R : H₂ →ₗᵢ[ℂ] H₃ := U₃.toLinearIsometry.comp J
  refine ⟨R, TensorProduct.ext_iff_inner_left.mpr fun x y ↦ ?_⟩
  have hR : partialBraLeft H₃ x (R.lTensor H₁ φ₁) = partialBraLeft H₃ x φ₂ := by
    refine Eq.trans ?_ (hU₃ x)
    simpa [R] using (DFunLike.congr_fun (comp_partialBraLeft R.toContinuousLinearMap x) φ₁).symm
  rw [← partialKetLeft_apply, ← inner_partialBraLeft_eq, hR, inner_partialBraLeft_eq]

/-- **Uhlmann–Schrödinger unitary equivalence of purifications.** Equal reduced states on $H_1$
are equivalent to unitary equivalence on the purifying factor $H_2$. -/
theorem purification_unitary_equiv (φ₁ φ₂ : H₁ ⊗[ℂ] H₂) :
    partialTraceRight (rankOne ℂ φ₁ φ₁) = partialTraceRight (rankOne ℂ φ₂ φ₂) ↔
      ∃ U₂ : H₂ ≃ₗᵢ[ℂ] H₂, U₂.lTensor H₁ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨U₂, hU⟩ ↦
    hU ▸ (partialTraceRight_rankOne_lTensor U₂.toLinearIsometry φ₁).symm⟩
  obtain ⟨R, hR⟩ := exists_linearIsometry_of_partialTraceRight_rankOne_eq le_rfl h
  let U₂ : H₂ ≃ₗᵢ[ℂ] H₂ := R.toLinearIsometryEquiv rfl
  refine ⟨U₂, ?_⟩
  change U₂.toLinearIsometry.lTensor H₁ φ₁ = φ₂
  rwa [show U₂.toLinearIsometry = R by ext; rfl]

/-- Canonical maximally entangled two-qubit Bell state
$\frac{1}{\sqrt{2}}(|0\rangle \otimes |0\rangle + |1\rangle \otimes |1\rangle)$. -/
@[expose]
def bellState : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    (EuclideanSpace.basisFun (Fin 2) ℂ 0 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      EuclideanSpace.basisFun (Fin 2) ℂ 1 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 1)

private def bellUnnorm : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℂ 0 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 0 +
    EuclideanSpace.basisFun (Fin 2) ℂ 1 ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ 1

/-- The two-qubit Bell state has unit norm. -/
@[simp]
theorem norm_bellState : ‖bellState‖ = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have ho : ⟪b 0 ⊗ₜ[ℂ] b 0, b 1 ⊗ₜ[ℂ] b 1⟫_ℂ = 0 := by
    simp [b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have hn : ‖bellUnnorm‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), sq, bellUnnorm,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho]
    norm_num [TensorProduct.norm_tmul, OrthonormalBasis.norm_eq_one]
  change ‖((Real.sqrt 2 : ℂ)⁻¹) • bellUnnorm‖ = 1
  rw [norm_smul, hn, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The rank-one projector onto `bellState` is a bipartite density operator. -/
theorem isDensityOperator_bellState :
    QuantumInformation.IsDensityOperator (rankOne ℂ bellState bellState).toLinearMap :=
  QuantumInformation.isDensityOperator_rankOne norm_bellState

private lemma rankOne_bellState :
    rankOne ℂ bellState bellState = (1 / 2 : ℂ) • rankOne ℂ bellUnnorm bellUnnorm := by
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hbell : bellState = ((Real.sqrt 2 : ℂ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℂ 0) ⊗ₜ[ℂ]
      EuclideanSpace.basisFun (Fin 2) ℂ 0 +
      ((Real.sqrt 2 : ℂ)⁻¹ • EuclideanSpace.basisFun (Fin 2) ℂ 1) ⊗ₜ[ℂ]
      EuclideanSpace.basisFun (Fin 2) ℂ 1 := by
    simp [bellState, smul_add, smul_tmul']
  refine coe_inj.mp <| ext' fun u v ↦ ?_
  change ⟪bellState, u ⊗ₜ[ℂ] v⟫_ℂ • bellState =
    (1 / 2 : ℂ) • (⟪bellUnnorm, u ⊗ₜ[ℂ] v⟫_ℂ • bellUnnorm)
  have hinner : ⟪bellState, u ⊗ₜ[ℂ] v⟫_ℂ = (Real.sqrt 2 : ℂ)⁻¹ * ⟪bellUnnorm, u ⊗ₜ[ℂ] v⟫_ℂ := by
    rw [hbell, bellUnnorm]
    simp only [inner_add_left, TensorProduct.inner_tmul, inner_smul_left, map_inv₀,
      Complex.conj_ofReal]
    ring
  rw [hinner, bellState, ← bellUnnorm, smul_smul, smul_smul,
    mul_right_comm _ _ ((Real.sqrt 2 : ℂ)⁻¹), h2]

/-- Tracing out the right qubit of `bellState` yields $\frac{1}{2}\,\mathrm{id}$. -/
@[simp]
theorem partialTraceRight_bellState : partialTraceRight (rankOne ℂ bellState bellState) =
    (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have hb : IsOvercompleteSystem b := isOvercompleteSystem_orthonormalBasis b
  have hbr (ξ : EuclideanSpace ℂ (Fin 2)) : partialBraRight _ ξ ∘L rankOne ℂ bellUnnorm bellUnnorm
      ∘L partialKetRight _ ξ = rankOne ℂ (partialBraRight _ ξ bellUnnorm)
        (partialBraRight _ ξ bellUnnorm) := by
    ext x
    simp only [comp_apply, rankOne_apply, map_smul]
    rw [inner_partialKetRight_eq]
  rw [rankOne_bellState, map_smul, partialTraceRight_eq_sum_of_isOvercompleteSystem hb]
  simp_rw [hbr]
  have h0 : partialBraRight (EuclideanSpace ℂ (Fin 2)) (b 0) bellUnnorm = b 0 := by
    simp [bellUnnorm, b, -EuclideanSpace.basisFun_apply]
  have h1 : partialBraRight (EuclideanSpace ℂ (Fin 2)) (b 1) bellUnnorm = b 1 := by
    simp [bellUnnorm, b, -EuclideanSpace.basisFun_apply]
  have hs := (isOvercompleteSystem_iff b).mp hb
  rw [Fin.sum_univ_two] at hs ⊢
  rw [h0, h1, hs]
  rfl

/-- Tracing out the left qubit of `bellState` yields $\frac{1}{2}\,\mathrm{id}$. -/
@[simp]
theorem partialTraceLeft_bellState : partialTraceLeft (rankOne ℂ bellState bellState) =
    (1 / 2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  let S := commIsometry ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
  have hS : S bellState = bellState := by
    simp [S, bellState]
  have hconj : (S : _ →L[ℂ] _) ∘L rankOne ℂ bellState bellState ∘L (S : _ →L[ℂ] _) =
      rankOne ℂ bellState bellState := by
    ext z
    simp only [comp_apply, rankOne_apply, map_smul]
    have hi : ⟪bellState, S z⟫_ℂ = ⟪bellState, z⟫_ℂ := by
      conv_lhs => rw [← hS]
      exact S.inner_map_map bellState z
    rw [show (S : _ →L[ℂ] _) bellState = bellState from hS]
    exact congrArg (· • bellState) hi
  rw [partialTraceLeft_eq_partialTraceRight_comm, hconj, partialTraceRight_bellState]

/-- Entanglement witness: the reduced state of `bellState` is not idempotent. -/
theorem not_isIdempotentElem_partialTraceRight_bellState :
    ¬ IsIdempotentElem (partialTraceRight (rankOne ℂ bellState bellState)) := by
  rw [partialTraceRight_bellState]
  intro h
  have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
    (DFunLike.congr_fun h.eq (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
  simp at h0

end PurificationAndBell

end ContinuousLinearMap

end PaperLib

end
