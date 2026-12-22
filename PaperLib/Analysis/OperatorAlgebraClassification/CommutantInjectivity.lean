module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Analysis.VonNeumannAlgebra.InjectivityPermanence
public import PaperLib.Analysis.OperatorAlgebraClassification.TomitaConjugation

public import TauCeti.Analysis.InnerProductSpace.Amplification
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.Projection.ExtendByZero
public import TauCeti.Analysis.VonNeumannAlgebra.MatrixAmplification

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Commutant Invariance of Von Neumann Algebra Injectivity

This module establishes the general commutant invariance theorem for concrete von Neumann algebras
acting on an arbitrary complex Hilbert space: a concrete von Neumann algebra `M` is injective if
and only if its commutant `M.commutant` is injective.

## Main declarations

- `VonNeumannAlgebra.cpConj`: completely positive conjugation map `T ↦ V† ∘ T ∘ V` (kept while
  `TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order` is absent from `upstream_flat`;
  superseded upstream by `ContinuousLinearMap.conjAdjoint`).
- `VonNeumannAlgebra.reduceVNA`, `VonNeumannAlgebra.IsInjective.reduceVNA`: reduced von Neumann
  algebras $p M p$ on closed subspaces $K = p H$ and permanence of injectivity.
- `VonNeumannAlgebra.Hn`, `VonNeumannAlgebra.matrixVNA`, `VonNeumannAlgebra.diagVNA`,
  `VonNeumannAlgebra.diagVNAEquiv`, `VonNeumannAlgebra.IsInjective.matrixVNA`: finite matrix
  amplification $M_n(M)$ and diagonal amplification $M \otimes 1_n$, commutant duality
  $(M \otimes 1_n)' = M_n(M')$, and permanence of injectivity under matrix amplification.
- `VonNeumannAlgebra.commSpanClosure`, `VonNeumannAlgebra.compressionCommutantEquiv`,
  `VonNeumannAlgebra.compressionCommutantEquivOfTop`,
  `VonNeumannAlgebra.IsInjective.commutant_reduceVNA`: the compression commutant theorem
  $(p' M' p')' \cong z M z$ for $p' \in M'$, where $z \in Z(M)$ is the central cover projection
  of $p'$.
- `VonNeumannAlgebra.finCyclicSubspace`, `VonNeumannAlgebra.isInjective_reduceVNA_finCyclic`,
  `VonNeumannAlgebra.isInjective_commutant_of_isInjective`,
  `VonNeumannAlgebra.connes_injective_commutant_iff_proof`: proof of
  `M.IsInjective ↔ M.commutant.IsInjective` combining Tomita's modular conjugation, finite cyclic
  sum reductions, and WOT-limit permanence of injectivity.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace InnerProduct Topology
open Filter Metric TauCeti

namespace VonNeumannAlgebra

section SubspaceReduction

variable {H K₁ K₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- Completely positive conjugation `T ↦ V† ∘ T ∘ V` induced by a bounded linear map `V`. -/
def cpConj (V : K₁ →L[ℂ] K₂) : (K₂ →L[ℂ] K₂) →CP (K₁ →L[ℂ] K₁) where
  toLinearMap :=
    { toFun := fun T ↦ V.adjoint.comp (T.comp V)
      map_add' := fun T S ↦ ContinuousLinearMap.ext fun x ↦ by simp
      map_smul' := fun c T ↦ ContinuousLinearMap.ext fun x ↦ by simp }
  map_cstarMatrix_nonneg' _ M hM := by
    refine CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mpr fun ξ ↦ ?_
    simpa only [CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] using
      (CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp hM) fun i ↦ V (ξ i)

/-- Evaluation of `cpConj V` at an operator `T`. -/
@[simp] theorem cpConj_apply (V : K₁ →L[ℂ] K₂) (T : K₂ →L[ℂ] K₂) :
    cpConj V T = V.adjoint.comp (T.comp V) := by rfl

private def cpComp' {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) : A →CP C :=
  CompletelyPositiveMap.ofIsNPositive (g.toLinearMap.comp f.toLinearMap) fun n ↦
    (g.isNPositive n).comp (f.isNPositive n)

private lemma cpComp'_apply {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) (a : A) : cpComp' g f a = g (f a) := by
  simp [cpComp', CompletelyPositiveMap.coe_ofIsNPositive]

private lemma compression_extendByZero (K : Submodule ℂ H) [CompleteSpace K] (S : K →L[ℂ] K) :
    (K.extendByZero S).compression K.subtypeL = S := by
  rw [ContinuousLinearMap.compression_def, Submodule.adjoint_subtypeL]
  exact K.orthogonalProjectionOnto_comp_extendByZero_comp_subtypeL S

private lemma extendByZero_compression (K : Submodule ℂ H) [CompleteSpace K] (T : H →L[ℂ] H) :
    K.extendByZero (T.compression K.subtypeL) = K.starProjection * T * K.starProjection := by
  rw [ContinuousLinearMap.compression_def, Submodule.adjoint_subtypeL,
    ← K.starProjection_mul_mul_starProjection_eq_extendByZero]

private lemma norm_compression_subtypeL_le (K : Submodule ℂ H) [CompleteSpace K] (T : H →L[ℂ] H) :
    ‖T.compression K.subtypeL‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
  calc ‖T.compression K.subtypeL x‖
      = ‖K.orthogonalProjectionOnto (T x.val)‖ := by
        rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]; rfl
    _ ≤ ‖T x.val‖ := K.norm_orthogonalProjectionOnto_apply_le (T x.val)
    _ ≤ ‖T‖ * ‖x.val‖ := T.le_opNorm x.val
    _ = ‖T‖ * ‖x‖ := rfl

omit [CompleteSpace H] in
private lemma mapsTo_of_commute_starProjection {K : Submodule ℂ H} [CompleteSpace K]
    {T : H →L[ℂ] H} (hT : K.starProjection * T = T * K.starProjection) :
    ∀ x ∈ K, T x ∈ K := fun x hx ↦ by
  refine Submodule.starProjection_eq_self_iff.mp ?_
  calc K.starProjection (T x) = (K.starProjection * T) x := rfl
    _ = (T * K.starProjection) x := by rw [hT]
    _ = T (K.starProjection x) := rfl
    _ = T x := by rw [Submodule.starProjection_eq_self_iff.mpr hx]

private lemma compression_subtypeL_apply_of_commute {K : Submodule ℂ H} [CompleteSpace K]
    {T : H →L[ℂ] H} (hT : K.starProjection * T = T * K.starProjection) (x : K) :
    (T.compression K.subtypeL x : H) = T x.val :=
  T.coe_compression_subtypeL_apply K x
    (mapsTo_of_commute_starProjection hT x.val x.property)

private lemma compression_subtypeL_mul_of_commute {K : Submodule ℂ H} [CompleteSpace K]
    {T₁ T₂ : H →L[ℂ] H} (hT₂ : K.starProjection * T₂ = T₂ * K.starProjection) :
    (T₁ * T₂).compression K.subtypeL =
      T₁.compression K.subtypeL * T₂.compression K.subtypeL :=
  T₂.compression_comp_of_invariant T₁ K
    (mapsTo_of_commute_starProjection hT₂)

/-- The **reduced von Neumann algebra** $p M p$ on a closed subspace `K` with
$p = P_K \in M$. -/
def reduceVNA (M : VonNeumannAlgebra H) (K : Submodule ℂ H) [CompleteSpace K]
    (hpM : K.starProjection ∈ M) : VonNeumannAlgebra K where
  toStarSubalgebra :=
    { carrier := {S | K.extendByZero S ∈ M}
      mul_mem' := fun h₁ h₂ ↦ by
        change K.extendByZero _ ∈ M; rw [map_mul]; exact mul_mem h₁ h₂
      one_mem' := by change K.extendByZero 1 ∈ M; rw [K.extendByZero_one]; exact hpM
      add_mem' := fun h₁ h₂ ↦ by
        change K.extendByZero _ ∈ M; rw [map_add]; exact add_mem h₁ h₂
      zero_mem' := by change K.extendByZero 0 ∈ M; rw [map_zero]; exact zero_mem M
      algebraMap_mem' := fun c ↦ by
        change K.extendByZero _ ∈ M
        rw [Algebra.algebraMap_eq_smul_one, map_smul, K.extendByZero_one]
        exact SMulMemClass.smul_mem c hpM
      star_mem' := fun hS ↦ by
        change K.extendByZero _ ∈ M; rw [map_star]; exact star_mem hS }
  centralizer_centralizer' := by
    let C : Set (K →L[ℂ] K) := {S | K.extendByZero S ∈ M}
    refine Set.Subset.antisymm (fun S hS ↦ ?_) Set.subset_centralizer_centralizer
    change K.extendByZero S ∈ M
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro B hB
    have hBp : Commute K.starProjection B := mem_commutant_iff.mp hB K.starProjection hpM
    have hcomp : B.compression K.subtypeL ∈ C.centralizer := fun A hA ↦ by
      have hAB : Commute (K.extendByZero A) B := mem_commutant_iff.mp hB _ hA
      simpa [ContinuousLinearMap.compression_def, Submodule.adjoint_subtypeL] using
        ((K.commute_extendByZero_iff_of_commute hBp A).mp hAB).eq
    have hBS : Commute S (K.orthogonalProjectionOnto ∘L B ∘L K.subtypeL) := by
      simpa [ContinuousLinearMap.compression_def, Submodule.adjoint_subtypeL, Commute,
        SemiconjBy] using (hS (B.compression K.subtypeL) hcomp).symm
    exact ((K.commute_extendByZero_iff_of_commute hBp S).mpr hBS).eq.symm

/-- Membership characterization for the reduced von Neumann algebra `reduceVNA M K hpM`. -/
@[simp] theorem mem_reduceVNA_iff {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [CompleteSpace K] {hpM : K.starProjection ∈ M} {S : K →L[ℂ] K} :
    S ∈ reduceVNA M K hpM ↔ K.extendByZero S ∈ M := Iff.rfl

/-- Compressing any operator `T ∈ M` to `K` lands in the reduced von Neumann algebra
`reduceVNA M K hpM`. -/
theorem compression_mem_reduceVNA {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [CompleteSpace K] (hpM : K.starProjection ∈ M)
    {T : H →L[ℂ] H} (hT : T ∈ M) : T.compression K.subtypeL ∈ reduceVNA M K hpM := by
  rw [mem_reduceVNA_iff, extendByZero_compression]
  exact mul_mem (mul_mem hpM hT) hpM

/-- **Reduced-algebra permanence of injectivity:** if `M` is injective and `K.starProjection ∈ M`,
then `reduceVNA M K hpM` is injective. -/
theorem IsInjective.reduceVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {K : Submodule ℂ H} [CompleteSpace K]
    (hpM : K.starProjection ∈ M) : (reduceVNA M K hpM).IsInjective := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let E0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    cpComp' (CompletelyPositiveMap.ofClass M.toStarSubalgebra.subtype) E.toCompletelyPositiveMap
  let Φ : (K →L[ℂ] K) →CP (K →L[ℂ] K) :=
    cpComp' (cpConj K.subtypeL) (cpComp' E0 (CompletelyPositiveMap.ofClass K.extendByZero))
  have hΦ_eq (S : K →L[ℂ] K) : Φ S = (E (K.extendByZero S)).val.compression K.subtypeL := by
    simp only [Φ, E0, cpComp'_apply, cpConj_apply, ContinuousLinearMap.compression_def]
    rfl
  refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Φ (fun S ↦ ?_) (fun S hS ↦ ?_)
  · rw [hΦ_eq]
    exact compression_mem_reduceVNA hpM (E (K.extendByZero S)).property
  · rw [hΦ_eq]
    have hEq : E (K.extendByZero S) = ⟨K.extendByZero S, hS⟩ :=
      E.map_inclusion ⟨K.extendByZero S, hS⟩
    rw [hEq, compression_extendByZero]

end SubspaceReduction

section MatrixAmplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The $n$-fold Hilbert space direct sum $H^{\oplus n}$. -/
abbrev Hn (H : Type*) (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ H)

private lemma piLpEntry_comm_diag {n : ℕ} (T : Hn H n →L[ℂ] Hn H n) (a : H →L[ℂ] H) :
    T * PiLp.diagStarAlgHom ℂ H (Fin n) a = PiLp.diagStarAlgHom ℂ H (Fin n) a * T ↔
      ∀ i j : Fin n, T.piLpEntry i j * a = a * T.piLpEntry i j := by
  constructor
  · intro h i j
    simpa [ContinuousLinearMap.piLpEntry_mul_diagStarAlgHom,
      ContinuousLinearMap.piLpEntry_diagStarAlgHom_mul] using
      congrArg (fun S : Hn H n →L[ℂ] Hn H n ↦ S.piLpEntry i j) h
  · intro h
    exact ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
      simpa [ContinuousLinearMap.piLpEntry_mul_diagStarAlgHom,
        ContinuousLinearMap.piLpEntry_diagStarAlgHom_mul] using h i j

private lemma centralizer_diag_set (M : VonNeumannAlgebra H) (n : ℕ) :
    ({T : Hn H n →L[ℂ] Hn H n | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}).centralizer =
      (M.commutant.toStarSubalgebra.piLpMatrix (Fin n) : Set _) := by
  ext T
  simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq, SetLike.mem_coe,
    StarSubalgebra.mem_piLpMatrix]
  constructor
  · intro h i j
    change T.piLpEntry i j ∈ M.commutant
    rw [mem_commutant_iff]
    intro a ha
    have hc := (h (PiLp.diagStarAlgHom ℂ H (Fin n) a) ⟨a, ha, rfl⟩).symm
    exact ((piLpEntry_comm_diag T a).mp hc i j).symm
  · rintro h _ ⟨a, ha, rfl⟩
    exact ((piLpEntry_comm_diag T a).mpr fun i j ↦
      (mem_commutant_iff.mp (h i j) a ha).symm).symm

private lemma centralizer_matrix_set (M : VonNeumannAlgebra H) (n : ℕ) :
    (M.toStarSubalgebra.piLpMatrix (Fin n) : Set _).centralizer =
      {T : Hn H n →L[ℂ] Hn H n |
        ∃ a ∈ M.commutant, T = PiLp.diagStarAlgHom ℂ H (Fin n) a} := by
  ext T
  rw [StarSubalgebra.mem_centralizer_piLpMatrix_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hoff, hdiag, hcomm⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, M.commutant.zero_mem, Subsingleton.elim _ _⟩
    · refine ⟨T.piLpEntry ⟨0, hn⟩ ⟨0, hn⟩, mem_commutant_iff.mpr fun a ha ↦ hcomm ⟨0, hn⟩ a ha,
        ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_⟩
      rw [ContinuousLinearMap.piLpEntry_diagStarAlgHom]
      split_ifs with h
      · subst h; exact hdiag i ⟨0, hn⟩
      · exact hoff i j h
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i j hij ↦ by simp [ContinuousLinearMap.piLpEntry_diagStarAlgHom, hij],
      fun i j ↦ by simp [ContinuousLinearMap.piLpEntry_diagStarAlgHom],
      fun i ↦ by
        rw [ContinuousLinearMap.piLpEntry_diagStarAlgHom]
        simp only [↓reduceIte]
        exact fun b hb ↦ mem_commutant_iff.mp ha b hb⟩

/-- The $n \times n$ matrix von Neumann algebra $M_n(M)$ on `Hn H n`. -/
def matrixVNA (M : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (Hn H n) where
  toStarSubalgebra := M.toStarSubalgebra.piLpMatrix (Fin n)
  centralizer_centralizer' := by
    ext T
    simpa [StarSubalgebra.mem_piLpMatrix, M.centralizer_centralizer] using
      M.toStarSubalgebra.mem_centralizer_centralizer_piLpMatrix_iff (ι := Fin n) (T := T)

/-- The diagonal amplification von Neumann algebra $M \otimes 1_n$ on `Hn H n`. -/
def diagVNA (M : VonNeumannAlgebra H) (n : ℕ) : VonNeumannAlgebra (Hn H n) where
  toStarSubalgebra :=
    { carrier := {T | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, (map_mul _ a b).symm⟩
      one_mem' := ⟨1, M.one_mem, (map_one _).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, add_mem ha hb, (map_add _ a b).symm⟩
      zero_mem' := ⟨0, M.zero_mem, (map_zero _).symm⟩
      algebraMap_mem' := fun c ↦
        ⟨algebraMap ℂ (H →L[ℂ] H) c, M.algebraMap_mem c,
          ((PiLp.diagStarAlgHom ℂ H (Fin n)).commutes c).symm⟩
      star_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨star a, star_mem ha, (map_star _ a).symm⟩ }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      {T : Hn H n →L[ℂ] Hn H n | ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a}) = _
    rw [centralizer_diag_set M n, centralizer_matrix_set M.commutant n, M.commutant_commutant]

/-- Membership characterization for the matrix von Neumann algebra `matrixVNA M n`. -/
@[grind =] theorem mem_matrixVNA_iff {M : VonNeumannAlgebra H} {n : ℕ}
    {T : Hn H n →L[ℂ] Hn H n} :
    T ∈ matrixVNA M n ↔ ∀ i j : Fin n, T.piLpEntry i j ∈ M :=
  M.toStarSubalgebra.mem_piLpMatrix

/-- Membership characterization for the diagonal amplification `diagVNA M n`. -/
@[grind =] theorem mem_diagVNA_iff {M : VonNeumannAlgebra H} {n : ℕ}
    {T : Hn H n →L[ℂ] Hn H n} :
    T ∈ diagVNA M n ↔ ∃ a ∈ M, T = PiLp.diagStarAlgHom ℂ H (Fin n) a := Iff.rfl

/-- The commutant of the diagonal amplification $M \otimes 1_n$ is the matrix algebra
$M_n(M')$. -/
theorem commutant_diagVNA (M : VonNeumannAlgebra H) (n : ℕ) :
    (diagVNA M n).commutant = matrixVNA M.commutant n := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]
  exact centralizer_diag_set M n

/-- The commutant of the matrix algebra $M_n(M)$ is the diagonal amplification $M' \otimes 1_n$. -/
theorem commutant_matrixVNA (M : VonNeumannAlgebra H) (n : ℕ) :
    (matrixVNA M n).commutant = diagVNA M.commutant n := by
  rw [← SetLike.coe_set_eq, VonNeumannAlgebra.coe_commutant]
  exact centralizer_matrix_set M n

/-- Canonical `⋆`-isomorphism $M \simeq M \otimes 1_n$ for $n > 0$. -/
def diagVNAEquiv (M : VonNeumannAlgebra H) {n : ℕ} (hn : 0 < n) :
    M ≃⋆ₐ[ℂ] diagVNA M n where
  toFun a := ⟨PiLp.diagStarAlgHom ℂ H (Fin n) a.val, ⟨a.val, a.property, rfl⟩⟩
  invFun T := ⟨T.val.piLpEntry ⟨0, hn⟩ ⟨0, hn⟩, by
    obtain ⟨a, ha, hEq⟩ := T.property
    rw [hEq, ContinuousLinearMap.piLpEntry_diagStarAlgHom]
    simpa using ha⟩
  left_inv a := Subtype.ext <| by
    simp [ContinuousLinearMap.piLpEntry_diagStarAlgHom]
  right_inv T := Subtype.ext <| by
    obtain ⟨a, ha, hEq⟩ := T.property
    simp [hEq, ContinuousLinearMap.piLpEntry_diagStarAlgHom]
  map_mul' a b := Subtype.ext (map_mul (PiLp.diagStarAlgHom ℂ H (Fin n)) a.val b.val)
  map_add' a b := Subtype.ext (map_add (PiLp.diagStarAlgHom ℂ H (Fin n)) a.val b.val)
  map_smul' c a := Subtype.ext (map_smul (PiLp.diagStarAlgHom ℂ H (Fin n)) c a.val)
  map_star' a := Subtype.ext (map_star (PiLp.diagStarAlgHom ℂ H (Fin n)) a.val)

/-- **Matrix amplification permanence of injectivity:** if `M` is injective, then `matrixVNA M n`
is injective for every $n \in \mathbb{N}$. -/
theorem IsInjective.matrixVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective) (n : ℕ) :
    (matrixVNA M n).IsInjective := by
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let E0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    cpComp' (CompletelyPositiveMap.ofClass M.toStarSubalgebra.subtype) E.toCompletelyPositiveMap
  have hE0 (a : H →L[ℂ] H) : E0 a = (E a).val := by
    simp only [E0, cpComp'_apply, CompletelyPositiveMap.coe_ofClass]
    rfl
  let Φlin : (Hn H n →L[ℂ] Hn H n) →ₗ[ℂ] (Hn H n →L[ℂ] Hn H n) :=
    { toFun := fun T ↦ ContinuousLinearMap.ofPiLpEntries (fun i j ↦ E0 (T.piLpEntry i j))
      map_add' := fun T S ↦ ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
        simp [ContinuousLinearMap.piLpEntry_add]
      map_smul' := fun c T ↦ ContinuousLinearMap.ext_piLpEntry fun i j ↦ by
        simp [ContinuousLinearMap.piLpEntry_smul] }
  let Φ : (Hn H n →L[ℂ] Hn H n) →CP (Hn H n →L[ℂ] Hn H n) :=
    { toLinearMap := Φlin
      map_cstarMatrix_nonneg' := fun k Y hY ↦ by
        rw [CStarMatrix.nonneg_iff_forall_sum_inner_nonneg] at hY ⊢
        intro v
        let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
        let Z : CStarMatrix (Fin (k * n)) (Fin (k * n)) (H →L[ℂ] H) :=
          CStarMatrix.ofMatrix fun r s ↦ (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2
        have hZ_apply (r s : Fin (k * n)) :
            Z r s = (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2 := rfl
        have hZ : 0 ≤ Z := by
          rw [CStarMatrix.nonneg_iff_forall_sum_inner_nonneg]
          intro w
          let u : Fin k → Hn H n := fun p ↦ WithLp.toLp 2 (fun i ↦ w (e.symm (p, i)))
          have heq : (∑ r : Fin (k * n), ∑ s : Fin (k * n), ⟪w r, Z r s (w s)⟫_ℂ) =
              ∑ p : Fin k, ∑ q : Fin k, ⟪u p, Y p q (u q)⟫_ℂ := by
            rw [← e.symm.sum_comp]
            simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp only [PiLp.inner_apply, (Y p q).apply_eq_sum_piLpEntry, inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hZ_apply, u, ContinuousLinearMap.piLpEntry_apply]
          rw [heq]
          exact hY u
        have hEZ : 0 ≤ Z.map E0 := E0.map_cstarMatrix_nonneg Z hZ
        have hval :=
          (CStarMatrix.nonneg_iff_forall_sum_inner_nonneg.mp hEZ) (fun r ↦ v (e r).1 (e r).2)
        have heq2 : (∑ r : Fin (k * n), ∑ s : Fin (k * n),
            ⟪v (e r).1 (e r).2, (Z.map E0) r s (v (e s).1 (e s).2)⟫_ℂ) =
            ∑ p : Fin k, ∑ q : Fin k, ⟪v p, Φlin (Y p q) (v q)⟫_ℂ := by
          rw [← e.symm.sum_comp]
          simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [PiLp.inner_apply, Φlin, LinearMap.coe_mk, AddHom.coe_mk,
            ContinuousLinearMap.ofPiLpEntries_apply, inner_sum, CStarMatrix.map_apply,
            hZ_apply, e.apply_symm_apply]
        rwa [heq2] at hval }
  refine PaperLib.VonNeumannAlgebra.isInjective_of_ucp_projection Φ
    (fun T ↦ mem_matrixVNA_iff.mpr fun i j ↦ ?_) (fun T hT ↦ ?_)
  · change (ContinuousLinearMap.ofPiLpEntries (fun r s ↦ E0 (T.piLpEntry r s))).piLpEntry i j ∈ M
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, hE0]
    exact (E (T.piLpEntry i j)).property
  · change ContinuousLinearMap.ofPiLpEntries (fun r s ↦ E0 (T.piLpEntry r s)) = T
    rw [mem_matrixVNA_iff] at hT
    refine ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries, hE0]
    exact congrArg Subtype.val (E.map_inclusion ⟨T.piLpEntry i j, hT i j⟩)

end MatrixAmplification

section CompressionCommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation map from finitely supported `M'`-indexed families in `K` into `H`. -/
def commEval (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    (M.commutant →₀ K) →ₗ[ℂ] H :=
  Finsupp.lsum ℂ fun b' : M.commutant ↦ b'.val.toLinearMap.comp K.subtype

/-- Evaluation of `commEval M K` on a single generator `Finsupp.single b' k`. -/
theorem commEval_single (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    (b' : M.commutant) (k : K) :
    commEval M K (Finsupp.single b' k) = b'.val k.val := by
  simp [commEval]

/-- The central support subspace $\overline{\mathrm{span}(M' K)}$ of a subspace `K`. -/
def commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) : Submodule ℂ H :=
  (LinearMap.range (commEval M K)).topologicalClosure

/-- The central support subspace `commSpanClosure M K` is norm-closed in `H`. -/
theorem isClosed_commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    IsClosed (commSpanClosure M K : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the closed central support subspace `commSpanClosure M K`. -/
instance instCompleteSpaceCommSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    CompleteSpace (commSpanClosure M K) :=
  (isClosed_commSpanClosure M K).completeSpace_coe

/-- Existence of the orthogonal projection onto `commSpanClosure M K`. -/
instance instHasOrthogonalProjectionCommSpanClosure (M : VonNeumannAlgebra H)
    (K : Submodule ℂ H) : (commSpanClosure M K).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (commSpanClosure M K)

/-- Every subspace `K` is contained in its central support subspace `commSpanClosure M K`. -/
theorem le_commSpanClosure (M : VonNeumannAlgebra H) (K : Submodule ℂ H) :
    K ≤ commSpanClosure M K := by
  intro k hk
  refine Submodule.le_topologicalClosure _ ⟨Finsupp.single ⟨1, M.commutant.one_mem⟩ ⟨k, hk⟩, ?_⟩
  simp [commEval_single]

private lemma starProjection_comm_of_invariant {U : Submodule ℂ H} [U.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hT : ∀ x ∈ U, T x ∈ U) (hTs : ∀ x ∈ U, star T x ∈ U) :
    T * U.starProjection = U.starProjection * T := by
  have hPTP : U.starProjection * T * U.starProjection = T * U.starProjection := by
    ext x
    change U.starProjection (T (U.starProjection x)) = T (U.starProjection x)
    exact Submodule.starProjection_eq_self_iff.mpr (hT _ (Submodule.starProjection_apply_mem U x))
  have hPsTP : U.starProjection * star T * U.starProjection = star T * U.starProjection := by
    ext x
    change U.starProjection (star T (U.starProjection x)) = star T (U.starProjection x)
    exact Submodule.starProjection_eq_self_iff.mpr (hTs _ (Submodule.starProjection_apply_mem U x))
  have hPT : U.starProjection * T = U.starProjection * T * U.starProjection := by
    have h := congrArg star hPsTP
    simp only [star_mul, star_star, (isSelfAdjoint_starProjection U).star_eq, mul_assoc] at h
    simpa [mul_assoc] using h.symm
  exact hPTP.symm.trans hPT.symm

/-- If `K.starProjection ∈ M.commutant`, then the orthogonal projection onto
`commSpanClosure M K` lies in the center $M \cap M'$. -/
theorem commSpanClosure_starProjection_mem (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [K.HasOrthogonalProjection] (hpM' : K.starProjection ∈ M.commutant) :
    (commSpanClosure M K).starProjection ∈ M ∧
      (commSpanClosure M K).starProjection ∈ M.commutant := by
  have hinv_comm (c' : H →L[ℂ] H) (hc' : c' ∈ M.commutant) :
      ∀ y ∈ commSpanClosure M K, c' y ∈ commSpanClosure M K := by
    have hle : commSpanClosure M K ≤ (commSpanClosure M K).comap c'.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_commSpanClosure M K).preimage c'.continuous)
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hmap : c' (commEval M K x) =
          commEval M K
            (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩ k) := by
        rw [Finsupp.sum, map_sum]
        simp only [commEval_single]
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
          mul_apply_eq_comp]
      rw [hmap]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    exact fun y hy ↦ hle hy
  have hinv_M (a : H →L[ℂ] H) (ha : a ∈ M) :
      ∀ y ∈ commSpanClosure M K, a y ∈ commSpanClosure M K := by
    have haK : ∀ k : K, a k.val ∈ K := fun k ↦ by
      have hcomm := mem_commutant_iff.mp hpM' a ha
      have h1 : K.starProjection (a k.val) = a k.val := by
        calc K.starProjection (a k.val) = (K.starProjection * a) k.val := rfl
          _ = (a * K.starProjection) k.val := by rw [← hcomm]
          _ = a (K.starProjection k.val) := rfl
          _ = a k.val := by rw [Submodule.starProjection_eq_self_iff.mpr k.property]
      exact Submodule.starProjection_eq_self_iff.mp h1
    have hle : commSpanClosure M K ≤ (commSpanClosure M K).comap a.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_commSpanClosure M K).preimage a.continuous)
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
      have hmap : a (commEval M K x) =
          commEval M K (x.sum fun b' k ↦ Finsupp.single b' ⟨a k.val, haK k⟩) := by
        rw [Finsupp.sum, map_sum]
        simp only [commEval_single]
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
          LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        simpa [mul_apply_eq_comp] using
          DFunLike.congr_fun (mem_commutant_iff.mp b'.property a ha) (x b').val
      rw [hmap]
      exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩
    exact fun y hy ↦ hle hy
  refine ⟨?_, ?_⟩
  · have hmem : (commSpanClosure M K).starProjection ∈ M.commutant.commutant := by
      rw [mem_commutant_iff]
      intro c' hc'
      exact starProjection_comm_of_invariant (hinv_comm c' hc') (hinv_comm (star c') (star_mem hc'))
    rwa [M.commutant_commutant] at hmem
  · rw [mem_commutant_iff]
    intro a ha
    exact starProjection_comm_of_invariant (hinv_M a ha) (hinv_M (star a) (star_mem ha))

private lemma compression_norm_bound {M : VonNeumannAlgebra H} {K : Submodule ℂ H}
    [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    {T : K →L[ℂ] K} (hT : T ∈ (reduceVNA M.commutant K hpM').commutant)
    {n : ℕ} (b' : Fin n → H →L[ℂ] H) (hb' : ∀ i, b' i ∈ M.commutant) (k : Fin n → K) :
    ‖∑ i : Fin n, b' i (T (k i)).val‖ ≤ ‖T‖ * ‖∑ i : Fin n, b' i (k i).val‖ := by
  let N := reduceVNA M.commutant K hpM'
  let S : Hn K n →L[ℂ] Hn K n :=
    ContinuousLinearMap.ofPiLpEntries (fun i j ↦ (star (b' i) * b' j).compression K.subtypeL)
  have hS_mem : S ∈ matrixVNA N n := mem_matrixVNA_iff.mpr fun i j ↦ by
    rw [ContinuousLinearMap.piLpEntry_ofPiLpEntries]
    exact compression_mem_reduceVNA hpM' (mul_mem (star_mem (hb' i)) (hb' j))
  have hS_inner (v : Hn K n) :
      ⟪v, S v⟫_ℂ = ⟪∑ i : Fin n, b' i (v i).val, ∑ j : Fin n, b' j (v j).val⟫_ℂ := by
    rw [sum_inner]
    simp only [PiLp.inner_apply, S, ContinuousLinearMap.ofPiLpEntries_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.inner_compression_apply, Submodule.subtypeL_apply,
      Submodule.subtypeL_apply, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint]
    refine ContinuousLinearMap.ext_piLpEntry fun i j ↦ ?_
    rw [ContinuousLinearMap.piLpEntry_star, ContinuousLinearMap.piLpEntry_ofPiLpEntries,
      ContinuousLinearMap.piLpEntry_ofPiLpEntries, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_compression, ← ContinuousLinearMap.star_eq_adjoint,
      star_mul, star_star]
  have hS_nonneg : 0 ≤ S := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
    refine ⟨hS_sa, fun v ↦ ?_⟩
    have hsym : ⟪S v, v⟫_ℂ = ⟪v, S v⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS_sa v v
    rw [hsym, hS_inner v, Complex.nonneg_iff]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), by simpa using (inner_self_im (𝕜 := ℂ) _).symm⟩
  let A : Hn K n →L[ℂ] Hn K n := cfc Real.sqrt S
  have hA_mem : A ∈ matrixVNA N n := VonNeumannAlgebra.cfc_mem Real.sqrt hS_mem
  have hA_sa : IsSelfAdjoint A := cfc_predicate Real.sqrt S
  have hA_sq : A * A = S := by
    have hcont : ContinuousOn Real.sqrt (spectrum ℝ S) := Real.continuous_sqrt.continuousOn
    rw [← cfc_mul Real.sqrt Real.sqrt S hcont hcont]
    have heq : cfc (fun r : ℝ ↦ Real.sqrt r * Real.sqrt r) S = cfc (fun r : ℝ ↦ r) S :=
      cfc_congr fun r hr ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hS_nonneg hr)
    rw [heq, cfc_id' ℝ S]
  let D : Hn K n →L[ℂ] Hn K n := PiLp.diagStarAlgHom ℂ K (Fin n) T
  have hD_comm : D * A = A * D := by
    have hD_mem : D ∈ (matrixVNA N n).commutant := by
      rw [commutant_matrixVNA]; exact ⟨T, hT, rfl⟩
    exact (mem_commutant_iff.mp hD_mem A hA_mem).symm
  have hD_norm (w : Hn K n) : ‖D w‖ ≤ ‖T‖ * ‖w‖ := by
    have hsq : ‖D w‖ ^ 2 ≤ (‖T‖ * ‖w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖T (w i)‖ ≤ ‖T‖ * ‖w i‖ := T.le_opNorm (w i)
      have h2 : ‖(D w) i‖ = ‖T (w i)‖ := by simp [D, PiLp.diagStarAlgHom_apply]
      rw [h2]
      nlinarith [norm_nonneg (T (w i)), norm_nonneg T, norm_nonneg (w i)]
    nlinarith [norm_nonneg (D w), mul_nonneg (norm_nonneg T) (norm_nonneg w)]
  let kv : Hn K n := WithLp.toLp 2 k
  have hsq_lhs : ‖∑ i : Fin n, b' i (T (k i)).val‖ ^ 2 = ‖A (D kv)‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq,
      ← mul_apply_eq_comp, hA_sq, hS_inner (D kv)]
    simp [D, kv, PiLp.diagStarAlgHom_apply]
  have hsq_rhs : ‖∑ i : Fin n, b' i (k i).val‖ ^ 2 = ‖A kv‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq,
      ← mul_apply_eq_comp, hA_sq, hS_inner kv]
  have hsq : ‖∑ i : Fin n, b' i (T (k i)).val‖ ^ 2 ≤
      (‖T‖ * ‖∑ i : Fin n, b' i (k i).val‖) ^ 2 := by
    rw [hsq_lhs, mul_pow, hsq_rhs]
    have hAD : A (D kv) = D (A kv) := by
      simpa [mul_apply_eq_comp] using (DFunLike.congr_fun hD_comm kv).symm
    rw [hAD]
    have hnd := hD_norm (A kv)
    nlinarith [norm_nonneg (D (A kv)), norm_nonneg T, norm_nonneg (A kv)]
  nlinarith [norm_nonneg (∑ i : Fin n, b' i (T (k i)).val),
    mul_nonneg (norm_nonneg T) (norm_nonneg (∑ i : Fin n, b' i (k i).val))]

/-- **Compression commutant theorem:** for a closed subspace `K` with $p' = P_K \in M'$ and
central support $L = \overline{\mathrm{span}(M' K)}$ ($z = P_L \in Z(M)$), compression
$a \mapsto P_K a P_K$ gives a `⋆`-isomorphism $z M z \simeq (p' M' p')'$. -/
def compressionCommutantEquiv (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant) :
    reduceVNA M (commSpanClosure M K) (commSpanClosure_starProjection_mem M K hpM').1 ≃⋆ₐ[ℂ]
      (reduceVNA M.commutant K hpM').commutant := by
  let L := commSpanClosure M K
  let hzM : L.starProjection ∈ M := (commSpanClosure_starProjection_mem M K hpM').1
  let N := reduceVNA M.commutant K hpM'
  have hcomp_mem (a : H →L[ℂ] H) (ha : a ∈ M) : a.compression K.subtypeL ∈ N.commutant := by
    rw [mem_commutant_iff]
    intro B hB
    have hpK : Commute K.starProjection a := (mem_commutant_iff.mp hpM' a ha).symm
    have hBa : Commute (K.extendByZero B) a := (mem_commutant_iff.mp hB a ha).symm
    simpa [ContinuousLinearMap.compression_def, Submodule.adjoint_subtypeL] using
      ((K.commute_extendByZero_iff_of_commute hpK B).mp hBa).eq
  let φ : reduceVNA M L hzM →⋆ₐ[ℂ] N.commutant :=
    { toFun := fun S ↦ ⟨(L.extendByZero S.val).compression K.subtypeL, hcomp_mem _ S.property⟩
      map_one' := Subtype.ext <| by
        change (L.extendByZero 1).compression K.subtypeL = 1
        rw [L.extendByZero_one]
        ext k
        rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
        change (K.orthogonalProjectionOnto (L.starProjection k.val) : H) = k.val
        rw [Submodule.starProjection_eq_self_iff.mpr (le_commSpanClosure M K k.property),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_mul' := fun S₁ S₂ ↦ Subtype.ext <| by
        change (L.extendByZero (S₁.val * S₂.val)).compression K.subtypeL =
          (L.extendByZero S₁.val).compression K.subtypeL *
            (L.extendByZero S₂.val).compression K.subtypeL
        rw [map_mul]
        exact compression_subtypeL_mul_of_commute
          (mem_commutant_iff.mp hpM' (L.extendByZero S₂.val) S₂.property).symm
      map_zero' := Subtype.ext <| by
        change (L.extendByZero 0).compression K.subtypeL = 0
        rw [map_zero, ContinuousLinearMap.compression_zero]
      map_add' := fun S₁ S₂ ↦ Subtype.ext <| by
        change (L.extendByZero (S₁.val + S₂.val)).compression K.subtypeL =
          (L.extendByZero S₁.val).compression K.subtypeL +
            (L.extendByZero S₂.val).compression K.subtypeL
        rw [map_add, ContinuousLinearMap.compression_add]
      commutes' := fun c ↦ Subtype.ext <| by
        change (L.extendByZero (algebraMap ℂ (L →L[ℂ] L) c)).compression K.subtypeL =
          algebraMap ℂ (K →L[ℂ] K) c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
          L.extendByZero_one, ContinuousLinearMap.compression_smul]
        congr 1
        ext k
        rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
        change (K.orthogonalProjectionOnto (L.starProjection k.val) : H) = k.val
        rw [Submodule.starProjection_eq_self_iff.mpr (le_commSpanClosure M K k.property),
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_star' := fun S ↦ Subtype.ext <| by
        change (L.extendByZero (star S.val)).compression K.subtypeL =
          star ((L.extendByZero S.val).compression K.subtypeL)
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_compression] }
  have hφ_inj : Function.Injective φ := by
    intro S₁ S₂ hEq
    have hdiff : (L.extendByZero (S₁.val - S₂.val)).compression K.subtypeL = 0 := by
      have h1 : (L.extendByZero S₁.val).compression K.subtypeL =
          (L.extendByZero S₂.val).compression K.subtypeL := congrArg Subtype.val hEq
      rw [map_sub, ContinuousLinearMap.compression_sub, h1, sub_self]
    let a : H →L[ℂ] H := L.extendByZero (S₁.val - S₂.val)
    have haM : a ∈ M := by
      change L.extendByZero (S₁.val - S₂.val) ∈ M
      rw [map_sub]; exact sub_mem S₁.property S₂.property
    have haK (k : K) : a k.val = 0 := by
      have h1 := compression_subtypeL_apply_of_commute (mem_commutant_iff.mp hpM' a haM).symm k
      have h2 : (a.compression K.subtypeL k : H) = 0 := by
        change ((L.extendByZero (S₁.val - S₂.val)).compression K.subtypeL k : H) = 0
        rw [hdiff]; rfl
      exact h1.symm.trans h2
    have hker : L ≤ LinearMap.ker (a : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ ?_ a.isClosed_ker
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      change a (commEval M K x) = 0
      simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp b'.property a haM) (x b').val
      simpa [mul_apply_eq_comp, haK (x b')] using hcomm
    apply Subtype.ext
    rw [← sub_eq_zero]
    ext y
    have hy0 : a y.val = 0 := hker y.property
    have hya : a y.val = ((S₁.val - S₂.val) y : H) := L.extendByZero_apply_coe (S₁.val - S₂.val) y
    exact hya.symm.trans hy0
  have hφ_surj : Function.Surjective φ := by
    intro ⟨T, hT⟩
    let e : (M.commutant →₀ K) →ₗ[ℂ] L :=
      (commEval M K).codRestrict L fun x ↦ Submodule.le_topologicalClosure _ ⟨x, rfl⟩
    have he_dense : DenseRange e := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      intro y
      have hy : y.val ∈ closure (LinearMap.range (commEval M K) : Set H) := by
        have hmem : y.val ∈ ((LinearMap.range (commEval M K)).topologicalClosure : Set H) :=
            y.property
        rwa [Submodule.topologicalClosure_coe] at hmem
      rw [Metric.mem_closure_iff] at hy ⊢
      intro ε hε
      obtain ⟨w, ⟨x, rfl⟩, hdist⟩ := hy ε hε
      exact ⟨e x, ⟨x, rfl⟩, hdist⟩
    let f : (M.commutant →₀ K) →ₗ[ℂ] L :=
      e.comp (Finsupp.mapRange.linearMap T.toLinearMap)
    have hbound (x : M.commutant →₀ K) : ‖f x‖ ≤ ‖T‖ * ‖e x‖ := by
      let s := x.support
      let eqv : Fin s.card ≃ s := s.equivFin.symm
      have hf_eq : (f x : H) = ∑ i : Fin s.card, (eqv i).val.val (T (x (eqv i).val)).val := by
        change commEval M K (x.mapRange T (map_zero T)) = _
        simp only [commEval, Finsupp.lsum_apply]
        rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum]
        simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        rw [← Finset.sum_coe_sort s fun b' ↦ b'.val (T (x b')).val, ← eqv.sum_comp]
      have he_eq : (e x : H) = ∑ i : Fin s.card, (eqv i).val.val (x (eqv i).val).val := by
        change commEval M K x = _
        simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, Submodule.coe_subtype]
        rw [← Finset.sum_coe_sort s fun b' ↦ b'.val (x b').val, ← eqv.sum_comp]
      change ‖(f x : H)‖ ≤ ‖T‖ * ‖(e x : H)‖
      rw [hf_eq, he_eq]
      exact compression_norm_bound hpM' hT (fun i ↦ (eqv i).val.val) (fun i ↦ (eqv i).val.property)
        (fun i ↦ x (eqv i).val)
    let aL : L →L[ℂ] L := f.extendOfNorm e
    have haL_e (x : M.commutant →₀ K) : aL (e x) = f x :=
      LinearMap.extendOfNorm_eq he_dense ⟨‖T‖, hbound⟩ x
    let a : H →L[ℂ] H := L.extendByZero aL
    have ha_mem : a ∈ M := by
      rw [← M.commutant_commutant, mem_commutant_iff]
      intro c' hc'
      have hcL_comm : L.starProjection * c' = c' * L.starProjection :=
        mem_commutant_iff.mp hc' L.starProjection hzM
      have hcL_on_L (y : L) : a (c' y.val) = c' (a y.val) := by
        have hclosed : IsClosed {y : L | a (c' y.val) = c' (a y.val)} :=
          isClosed_eq (a.continuous.comp (c'.continuous.comp continuous_subtypeVal))
            (c'.continuous.comp (a.continuous.comp continuous_subtypeVal))
        have hsub : Set.range e ⊆ {y : L | a (c' y.val) = c' (a y.val)} := by
          rintro _ ⟨x, rfl⟩
          have ha_ex (z : M.commutant →₀ K) : a (e z).val = (f z).val := by
            rw [show a = L.extendByZero aL from rfl, L.extendByZero_apply_coe, haL_e z]
          have hce : c' (e x).val =
              (e (x.sum fun b' k ↦
                Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩ k)).val := by
            change c' (commEval M K x) =
              commEval M K (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩
                  k)
            rw [Finsupp.sum, map_sum]
            simp only [commEval_single]
            simp only [commEval, Finsupp.lsum_apply, Finsupp.sum, map_sum,
              LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
              mul_apply_eq_comp]
          have hcf : c' (f x).val =
              (f (x.sum fun b' k ↦
                Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩ k)).val := by
            have hsum : f (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩
                k) =
                ∑ b' ∈ x.support, f (Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩
                    (x b')) := by
              rw [Finsupp.sum, map_sum]
            change c' (f x).val =
              L.subtype (f (x.sum fun b' k ↦ Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩
                  k))
            rw [hsum, map_sum]
            change c' (commEval M K (x.mapRange T (map_zero T))) =
              ∑ b' ∈ x.support, commEval M K
                ((Finsupp.single ⟨c' * b'.val, mul_mem hc' b'.property⟩ (x b')).mapRange T
                    (map_zero T))
            simp only [Finsupp.mapRange_single, commEval_single]
            simp only [commEval, Finsupp.lsum_apply]
            rw [Finsupp.sum_mapRange_index (by intro _; simp), Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            simp [mul_apply_eq_comp]
          change a (c' (e x).val) = c' (a (e x).val)
          rw [hce, ha_ex, ← hcf, ← ha_ex]
        exact closure_minimal hsub hclosed (he_dense y)
      ext v
      have hv_decomp : v = L.starProjection v + (v - L.starProjection v) := by abel
      have h1 : a (c' (L.starProjection v)) = c' (a (L.starProjection v)) :=
        hcL_on_L ⟨L.starProjection v, Submodule.starProjection_apply_mem L v⟩
      have h2 : a (c' (v - L.starProjection v)) = 0 := by
        have hP0 : L.starProjection (c' (v - L.starProjection v)) = 0 := by
          calc L.starProjection (c' (v - L.starProjection v))
              = (L.starProjection * c') (v - L.starProjection v) := rfl
            _ = c' (L.starProjection (v - L.starProjection v)) := by rw [hcL_comm]; rfl
            _ = c' (L.starProjection v - (L.starProjection * L.starProjection) v) := by
                rw [map_sub]; rfl
            _ = 0 := by
                rw [(Submodule.isIdempotentElem_starProjection L).eq, sub_self, map_zero]
        have horth : L.orthogonalProjectionOnto (c' (v - L.starProjection v)) = 0 :=
          Subtype.ext hP0
        simp only [a, Submodule.extendByZero_apply, horth, map_zero, ZeroMemClass.coe_zero]
      have h3 : a (v - L.starProjection v) = 0 := by
        have hP0 : L.starProjection (v - L.starProjection v) = 0 := by
          rw [map_sub]
          have := DFunLike.congr_fun (Submodule.isIdempotentElem_starProjection L).eq v
          simp
        have horth : L.orthogonalProjectionOnto (v - L.starProjection v) = 0 :=
          Subtype.ext hP0
        simp only [a, Submodule.extendByZero_apply, horth, map_zero, ZeroMemClass.coe_zero]
      calc (c' * a) v = c' (a (L.starProjection v + (v - L.starProjection v))) := by
            rw [← hv_decomp]; rfl
        _ = c' (a (L.starProjection v)) := by rw [map_add, h3, add_zero]
        _ = a (c' (L.starProjection v)) := h1.symm
        _ = a (c' (L.starProjection v + (v - L.starProjection v))) := by
            rw [map_add, map_add, h2, add_zero]
        _ = (a * c') v := by rw [← hv_decomp]; rfl
    refine ⟨⟨aL, ha_mem⟩, Subtype.ext ?_⟩
    change a.compression K.subtypeL = T
    ext k
    have hk_eq : (e (Finsupp.single ⟨1, M.commutant.one_mem⟩ k) : H) = k.val := by
      change commEval M K (Finsupp.single ⟨1, M.commutant.one_mem⟩ k) = k.val
      simp [commEval_single]
    have ha_k : a k.val = (T k).val := by
      have h1 : a (e (Finsupp.single ⟨1, M.commutant.one_mem⟩ k)).val =
          (f (Finsupp.single ⟨1, M.commutant.one_mem⟩ k)).val := by
        rw [show a = L.extendByZero aL from rfl, L.extendByZero_apply_coe, haL_e]
      rw [hk_eq] at h1
      rw [h1]
      change commEval M K ((Finsupp.single ⟨1, M.commutant.one_mem⟩ k).mapRange T (map_zero T)) = _
      rw [Finsupp.mapRange_single, commEval_single]
      simp
    rw [ContinuousLinearMap.compression_apply, Submodule.adjoint_subtypeL]
    change (K.orthogonalProjectionOnto (a k.val) : H) = (T k).val
    rw [ha_k, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact StarAlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Explicit compression formula for `compressionCommutantEquiv M K hpM'`. -/
theorem compressionCommutantEquiv_apply (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (S : reduceVNA M (commSpanClosure M K) (commSpanClosure_starProjection_mem M K hpM').1) :
    (compressionCommutantEquiv M K hpM' S).val =
        ((commSpanClosure M K).extendByZero S.val).compression K.subtypeL := by
  rfl

/-- If `M` is injective and $P_K \in M'$, then $(P_K M' P_K)'$ is injective. -/
theorem IsInjective.commutant_reduceVNA {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {K : Submodule ℂ H} [CompleteSpace K]
    (hpM' : K.starProjection ∈ M.commutant) :
    (M.commutant.reduceVNA K hpM').commutant.IsInjective :=
  PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv
    (hM.reduceVNA (commSpanClosure_starProjection_mem M K hpM').1)
    (compressionCommutantEquiv M K hpM')

/-- When `commSpanClosure M K = ⊤` (for example when `K` contains a separating vector of `M`),
the reduced commutant `(reduceVNA M.commutant K hpM').commutant` is `⋆`-isomorphic to `M`. -/
def compressionCommutantEquivOfTop (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (htop : commSpanClosure M K = ⊤) :
    M ≃⋆ₐ[ℂ] (reduceVNA M.commutant K hpM').commutant := by
  let L := commSpanClosure M K
  let hzM : L.starProjection ∈ M := (commSpanClosure_starProjection_mem M K hpM').1
  have hP1 : L.starProjection = 1 := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (by rw [show L = ⊤ from htop]; trivial)
  let eTop : M ≃⋆ₐ[ℂ] reduceVNA M L hzM :=
    { toFun := fun a ↦ ⟨a.val.compression L.subtypeL, compression_mem_reduceVNA hzM a.property⟩
      invFun := fun S ↦ ⟨L.extendByZero S.val, S.property⟩
      left_inv := fun a ↦ Subtype.ext <| by
        change L.extendByZero (a.val.compression L.subtypeL) = a.val
        rw [extendByZero_compression, hP1, one_mul, mul_one]
      right_inv := fun S ↦ Subtype.ext (compression_extendByZero L S.val)
      map_mul' := fun a b ↦ Subtype.ext <|
        compression_subtypeL_mul_of_commute (by rw [hP1, one_mul, mul_one])
      map_add' := fun a b ↦ Subtype.ext (ContinuousLinearMap.compression_add _ _ _)
      map_smul' := fun c a ↦ Subtype.ext (ContinuousLinearMap.compression_smul _ _ _)
      map_star' := fun a ↦ Subtype.ext <| by
        change (star a.val).compression L.subtypeL = star (a.val.compression L.subtypeL)
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_compression] }
  exact eTop.trans (compressionCommutantEquiv M K hpM')

/-- Explicit compression formula for `compressionCommutantEquivOfTop M K hpM' htop`. -/
theorem compressionCommutantEquivOfTop_apply (M : VonNeumannAlgebra H) (K : Submodule ℂ H)
    [CompleteSpace K] (hpM' : K.starProjection ∈ M.commutant)
    (htop : commSpanClosure M K = ⊤) (a : M) :
    (compressionCommutantEquivOfTop M K hpM' htop a).val = a.val.compression K.subtypeL := by
  change ((commSpanClosure M K).extendByZero
      (a.val.compression (commSpanClosure M K).subtypeL)).compression K.subtypeL =
    a.val.compression K.subtypeL
  have hP1 : (commSpanClosure M K).starProjection = 1 := by
    ext v
    exact Submodule.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)
  rw [extendByZero_compression, hP1, one_mul, mul_one]

end CompressionCommutant

section CommutantInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The closed subspace generated by finitely many $M$-cyclic subspaces. -/
def finCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) : Submodule ℂ H :=
  (⨆ ξ ∈ F, M.cyclicSubspace ξ).topologicalClosure

/-- The finite cyclic sum subspace `finCyclicSubspace M F` is norm-closed in `H`. -/
theorem isClosed_finCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    IsClosed (finCyclicSubspace M F : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the closed finite cyclic sum subspace `finCyclicSubspace M F`. -/
instance instCompleteSpaceFinCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    CompleteSpace (finCyclicSubspace M F) :=
  (isClosed_finCyclicSubspace M F).completeSpace_coe

/-- Existence of the orthogonal projection onto `finCyclicSubspace M F`. -/
instance instHasOrthogonalProjectionFinCyclicSubspace (M : VonNeumannAlgebra H) (F : Finset H) :
    (finCyclicSubspace M F).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finCyclicSubspace M F)

/-- Each cyclic subspace `M.cyclicSubspace ξ` for `ξ ∈ F` is contained in
`finCyclicSubspace M F`. -/
theorem cyclicSubspace_le_finCyclicSubspace (M : VonNeumannAlgebra H) {F : Finset H}
    {ξ : H} (hξ : ξ ∈ F) : M.cyclicSubspace ξ ≤ finCyclicSubspace M F :=
  (le_iSup₂ (f := fun x (_ : x ∈ F) ↦ M.cyclicSubspace x) ξ hξ).trans
    (Submodule.le_topologicalClosure _)

/-- Every vector `ξ ∈ F` belongs to `finCyclicSubspace M F`. -/
theorem mem_finCyclicSubspace_of_mem (M : VonNeumannAlgebra H) {F : Finset H}
    {ξ : H} (hξ : ξ ∈ F) : ξ ∈ finCyclicSubspace M F :=
  cyclicSubspace_le_finCyclicSubspace M hξ (M.self_mem_cyclicSubspace ξ)

/-- The orthogonal projection onto `finCyclicSubspace M F` lies in the commutant `M.commutant`. -/
theorem starProjection_finCyclicSubspace_mem_commutant (M : VonNeumannAlgebra H) (F : Finset H) :
    (finCyclicSubspace M F).starProjection ∈ M.commutant := by
  have hinv (a : H →L[ℂ] H) (ha : a ∈ M) :
      ∀ y ∈ finCyclicSubspace M F, a y ∈ finCyclicSubspace M F := by
    have hle : finCyclicSubspace M F ≤ (finCyclicSubspace M F).comap a.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_finCyclicSubspace M F).preimage a.continuous)
      refine iSup₂_le fun ξ hξ y hy ↦ ?_
      have hsub : (M.cyclicSubspace ξ : Set H) ⊆
          ((finCyclicSubspace M F).comap a.toLinearMap : Set H) := by
        rw [M.coe_cyclicSubspace ξ]
        refine closure_minimal ?_ ((isClosed_finCyclicSubspace M F).preimage a.continuous)
        rintro _ ⟨s, hs, rfl⟩
        change a (s ξ) ∈ finCyclicSubspace M F
        rw [← mul_apply_eq_comp]
        exact cyclicSubspace_le_finCyclicSubspace M hξ
          (M.apply_mem_cyclicSubspace (mul_mem ha hs) ξ)
      exact hsub hy
    exact fun y hy ↦ hle hy
  rw [mem_commutant_iff]
  intro a ha
  exact starProjection_comm_of_invariant (hinv a ha) (hinv (star a) (star_mem ha))

/-- For every nonempty finite subset `F ⊆ H`, if `M` is injective then the reduced commutant
`reduceVNA M.commutant (finCyclicSubspace M F)` is injective. -/
theorem isInjective_reduceVNA_finCyclic {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    {F : Finset H} (hF : F.Nonempty) :
    (reduceVNA M.commutant (finCyclicSubspace M F)
      (starProjection_finCyclicSubspace_mem_commutant M F)).IsInjective := by
  let K := finCyclicSubspace M F
  let hpF' : K.starProjection ∈ M.commutant := starProjection_finCyclicSubspace_mem_commutant M F
  let N := reduceVNA M.commutant K hpF'
  have hN'_inj : N.commutant.IsInjective := hM.commutant_reduceVNA hpF'
  let n : ℕ := F.card
  have hn : 0 < n := hF.card_pos
  let eqv : Fin n ≃ F := F.equivFin.symm
  let D : VonNeumannAlgebra (Hn K n) := diagVNA N n
  have hD'_inj : D.commutant.IsInjective := by
    rw [commutant_diagVNA]
    exact hN'_inj.matrixVNA n
  let Ξ : Hn K n := WithLp.toLp 2 fun i ↦
    ⟨(eqv i).val, mem_finCyclicSubspace_of_mem M (eqv i).property⟩
  have hΞ_sep : D.IsSeparatingVector Ξ := by
    rw [isSeparatingVector_iff]
    rintro d ⟨S, hSN, rfl⟩ h0
    have hS0 : S = 0 := by
      have hker : K ≤ LinearMap.ker (K.extendByZero S : H →ₗ[ℂ] H) := by
        refine Submodule.topologicalClosure_minimal _ ?_ (K.extendByZero S).isClosed_ker
        refine iSup₂_le fun ξ hξ ↦ ?_
        have hSξ : K.extendByZero S ξ = 0 := by
          let i : Fin n := eqv.symm ⟨ξ, hξ⟩
          have hi := congrArg (fun v : Hn K n ↦ (v i : H)) h0
          have hξ_eq : (eqv i).val = ξ := congrArg Subtype.val (eqv.apply_symm_apply ⟨ξ, hξ⟩)
          have hsub : Ξ i = ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩ := Subtype.ext hξ_eq
          have h1 : (S ⟨ξ, mem_finCyclicSubspace_of_mem M hξ⟩ : H) = 0 := by
            simpa [PiLp.diagStarAlgHom_apply, hsub] using hi
          rw [K.extendByZero_apply_of_mem S (mem_finCyclicSubspace_of_mem M hξ)]
          exact h1
        intro y hy
        have hsub : (M.cyclicSubspace ξ : Set H) ⊆
            (LinearMap.ker (K.extendByZero S : H →ₗ[ℂ] H) : Set H) := by
          rw [M.coe_cyclicSubspace ξ]
          refine closure_minimal ?_ (K.extendByZero S).isClosed_ker
          rintro _ ⟨a, ha, rfl⟩
          change K.extendByZero S (a ξ) = 0
          have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hSN a ha) ξ
          simpa [mul_apply_eq_comp, hSξ] using hcomm.symm
        exact hsub hy
      ext y
      have hy0 : K.extendByZero S y.val = 0 := hker y.property
      simpa [K.extendByZero_apply_coe] using hy0
    rw [hS0, map_zero]
  let L := D.cyclicSubspace Ξ
  have hL_closed : IsClosed (L : Set (Hn K n)) := D.isClosed_cyclicSubspace Ξ
  have : CompleteSpace L := hL_closed.completeSpace_coe
  let hL' : L.starProjection ∈ D.commutant := D.starProjection_cyclicSubspace_mem_commutant Ξ
  let Ntilde : VonNeumannAlgebra L := (reduceVNA D.commutant L hL').commutant
  have htop : commSpanClosure D L = ⊤ := by
    rw [eq_top_iff]
    have hcyc' : D.commutant.IsCyclicVector Ξ :=
      D.isSeparatingVector_iff_isCyclicVector_commutant.mp hΞ_sep
    rw [isCyclicVector_iff] at hcyc'
    rw [← hcyc']
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_commSpanClosure D L)
    rintro _ ⟨b', hb', rfl⟩
    refine Submodule.le_topologicalClosure _
      ⟨Finsupp.single ⟨b', hb'⟩ ⟨Ξ, D.self_mem_cyclicSubspace Ξ⟩, ?_⟩
    simp [commEval_single]
  let eD : D ≃⋆ₐ[ℂ] Ntilde := compressionCommutantEquivOfTop D L hL' htop
  let ΞL : L := ⟨Ξ, D.self_mem_cyclicSubspace Ξ⟩
  have hΞL_cyc : Ntilde.IsCyclicVector ΞL := by
    rw [isCyclicVector_iff, eq_top_iff]
    intro y _
    rw [← SetLike.mem_coe, Ntilde.coe_cyclicSubspace, Metric.mem_closure_iff]
    intro ε hε
    have hy : y.val ∈ closure ((fun d : Hn K n →L[ℂ] Hn K n ↦ d Ξ) '' (D : Set _)) := by
      have := y.property
      rwa [← SetLike.mem_coe, D.coe_cyclicSubspace] at this
    obtain ⟨_, ⟨d, hd, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hy ε hε
    have hd_mem : d.compression L.subtypeL ∈ Ntilde := by
      rw [← compressionCommutantEquivOfTop_apply D L hL' htop ⟨d, hd⟩]
      exact (eD ⟨d, hd⟩).property
    have hact : (d.compression L.subtypeL ΞL : Hn K n) = d Ξ :=
      compression_subtypeL_apply_of_commute (mem_commutant_iff.mp hL' d hd).symm ΞL
    refine ⟨d.compression L.subtypeL ΞL, ⟨d.compression L.subtypeL, hd_mem, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, hact]
    exact hdist
  have hΞL_sep : Ntilde.IsSeparatingVector ΞL := by
    rw [isSeparatingVector_iff]
    intro S hS h0
    obtain ⟨⟨d, hd⟩, hdeq⟩ := eD.surjective ⟨S, hS⟩
    have hS_eq : S = d.compression L.subtypeL :=
      (congrArg Subtype.val hdeq.symm).trans
        (compressionCommutantEquivOfTop_apply D L hL' htop ⟨d, hd⟩)
    have hd0 : d Ξ = 0 := by
      have h1 := compression_subtypeL_apply_of_commute (mem_commutant_iff.mp hL' d hd).symm ΞL
      rw [← hS_eq, h0] at h1
      exact h1.symm
    have hd_zero : d = 0 := hΞ_sep hd hd0
    rw [hS_eq, hd_zero, ContinuousLinearMap.compression_zero]
  have hNtilde'_inj : Ntilde.commutant.IsInjective := by
    change (reduceVNA D.commutant L hL').commutant.commutant.IsInjective
    rw [VonNeumannAlgebra.commutant_commutant]
    exact hD'_inj.reduceVNA hL'
  have hΞL_cyc' : Ntilde.commutant.IsCyclicVector ΞL :=
    Ntilde.isSeparatingVector_iff_isCyclicVector_commutant.mp hΞL_sep
  have hΞL_sep' : Ntilde.commutant.IsSeparatingVector ΞL :=
    Ntilde.isCyclicVector_iff_isSeparatingVector_commutant.mp hΞL_cyc
  obtain ⟨J, hJ_inv, hJ_inner, hJ_mem⟩ := exists_tomita_conjugation hΞL_cyc' hΞL_sep'
  have hNtilde_inj : Ntilde.IsInjective := by
    have h := PaperLib.VonNeumannAlgebra.IsInjective.commutant_of_antiunitary
      hNtilde'_inj J hJ_inv hJ_inner hJ_mem
    rwa [Ntilde.commutant_commutant] at h
  exact (PaperLib.VonNeumannAlgebra.isInjective_iff_of_starAlgEquiv
    ((diagVNAEquiv N hn).trans eD)).mpr hNtilde_inj

/-- If a concrete von Neumann algebra `M` is injective, then its commutant `M.commutant` is
injective. -/
theorem isInjective_commutant_of_isInjective {M : VonNeumannAlgebra H} (hM : M.IsInjective) :
    M.commutant.IsInjective := by
  classical
  have hex (F : Finset H) : ∃ Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H),
      (∀ T : H →L[ℂ] H, Φ T ∈ M.commutant) ∧
      (∀ T : H →L[ℂ] H, ‖Φ T‖ ≤ ‖T‖) ∧
      (F.Nonempty → ∀ b' ∈ M.commutant,
        Φ b' = (finCyclicSubspace M F).starProjection * b' *
          (finCyclicSubspace M F).starProjection) := by
    by_cases hF : F.Nonempty
    · let K := finCyclicSubspace M F
      let hpF' : K.starProjection ∈ M.commutant :=
        starProjection_finCyclicSubspace_mem_commutant M F
      obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp (isInjective_reduceVNA_finCyclic hM hF)
      let E0 : (K →L[ℂ] K) →CP (K →L[ℂ] K) :=
        cpComp' (CompletelyPositiveMap.ofClass
          (reduceVNA M.commutant K hpF').toStarSubalgebra.subtype) E.toCompletelyPositiveMap
      let Φ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
        cpComp' (CompletelyPositiveMap.ofClass K.extendByZero) (cpComp' E0 (cpConj K.subtypeL))
      have hΦ_eq (T : H →L[ℂ] H) :
          Φ T = K.extendByZero (E (T.compression K.subtypeL)).val := by
        simp only [Φ, E0, cpComp'_apply, cpConj_apply, ContinuousLinearMap.compression_def]
        rfl
      refine ⟨Φ, fun T ↦ ?_, fun T ↦ ?_, fun _ b' hb' ↦ ?_⟩
      · rw [hΦ_eq]
        exact (E (T.compression K.subtypeL)).property
      · rw [hΦ_eq, K.norm_extendByZero]
        calc ‖(E (T.compression K.subtypeL)).val‖
            ≤ ‖T.compression K.subtypeL‖ := E.norm_map_le (T.compression K.subtypeL)
          _ ≤ ‖T‖ := norm_compression_subtypeL_le K T
      · rw [hΦ_eq]
        have hEq : E (b'.compression K.subtypeL) =
            ⟨b'.compression K.subtypeL, compression_mem_reduceVNA hpF' hb'⟩ :=
          E.map_inclusion ⟨b'.compression K.subtypeL, compression_mem_reduceVNA hpF' hb'⟩
        rw [hEq, extendByZero_compression]
    · let Φ0 : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
        CompletelyPositiveMap.ofIsNPositive (0 : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H))
          TauCeti.IsNPositive.zero
      exact ⟨Φ0, fun _ ↦ by simp [Φ0],
        fun T ↦ by simp [Φ0], fun hne ↦ (hF hne).elim⟩
  choose Φ hΦ_mem hΦ_norm hΦ_fix using hex
  refine PaperLib.VonNeumannAlgebra.isInjective_of_cp_wot_approx Φ hΦ_mem hΦ_norm
    fun b' hb' ξ η ↦ ?_
  refine tendsto_atTop_of_eventually_const (i₀ := ({ξ, η} : Finset H)) fun F hF ↦ ?_
  have hξ : ξ ∈ F := hF (by simp)
  have hη : η ∈ F := hF (by simp)
  have hne : F.Nonempty := ⟨ξ, hξ⟩
  rw [hΦ_fix F hne b' hb']
  have hPξ : (finCyclicSubspace M F).starProjection ξ = ξ :=
    Submodule.starProjection_eq_self_iff.mpr (mem_finCyclicSubspace_of_mem M hξ)
  have hPη : (finCyclicSubspace M F).starProjection η = η :=
    Submodule.starProjection_eq_self_iff.mpr (mem_finCyclicSubspace_of_mem M hη)
  change ⟪ξ, (finCyclicSubspace M F).starProjection
    (b' ((finCyclicSubspace M F).starProjection η))⟫_ℂ = ⟪ξ, b' η⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_starProjection (finCyclicSubspace M F)).adjoint_eq, hPξ, hPη]

/-- **Commutant invariance of injectivity:** a concrete von Neumann algebra `M` is injective if
and only if its commutant `M.commutant` is injective. -/
theorem connes_injective_commutant_iff_proof (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.commutant.IsInjective :=
  ⟨isInjective_commutant_of_isInjective, fun h ↦ by
    simpa [M.commutant_commutant] using isInjective_commutant_of_isInjective h⟩

end CommutantInvariance

end VonNeumannAlgebra

end
