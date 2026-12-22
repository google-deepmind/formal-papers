module

public import PaperLib.Geometry.Manifold.Haantjes.Diagonal
public import PaperLib.Geometry.Manifold.Haantjes.Torsion
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import TauCeti.Geometry.Symplectic.Standard.Compatible
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Haantjes Algebras, Symplectic-Haantjes Manifolds, and Haantjes Chains

This module develops `C^∞(M)`-algebras of Haantjes operators (`HaantjesAlgebra`),
symplectic-Haantjes (`ωℋ`) manifolds, evenness of generalized eigenspaces for symplectically
self-adjoint operators, transpose actions on smooth one-forms, Haantjes chains, and the
associated invariant codistribution and annihilator distribution under standard Lean axioms.

## Main declarations

* `Haantjes.HaantjesAlgebra`, `Haantjes.HaantjesAlgebra.IsAbelian`,
  `Haantjes.HaantjesAlgebra.IsGeneratedByBasis`: `C^∞(M)`-subalgebras of Haantjes operators,
  commutativity, and free generating bases.
* `Haantjes.diagonalHaantjesAlgebra`, `Haantjes.exists_haantjesAlgebra_euclideanSpace`: global
  diagonal Haantjes algebras and a non-degenerate witness on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`).
* `Haantjes.IsSymplecticCompatible`, `Haantjes.IsSymplecticHaantjes`: algebraic compatibility
  between a smooth two-form and an operator field or Haantjes algebra.
* `Haantjes.even_finrank_ker_pow_sub_of_symplectic_selfAdjoint`,
  `Haantjes.IsSymplecticHaantjes.even_finrank_ker_pow_sub`,
  `Haantjes.IsSymplecticHaantjes.card_eigenvalues_le`: evenness of all generalized eigenspaces
  and the resulting bound on distinct eigenvalues.
* `Haantjes.OperatorField.transposeOneForm`, `Haantjes.GeneratesHaantjesChain`,
  `Haantjes.haantjesCodistribution`, `Haantjes.haantjesAnnihilatorDistribution`,
  `Haantjes.haantjesCodistribution_map_precomp_le`: transpose of one-forms, Haantjes chains,
  codistribution invariance, and a witness on standard symplectic phase space.

## Source correspondence

* Tempesta, P. and Tondo, G. (2021), "Haantjes algebras and diagonalization", *Journal of
  Geometry and Physics* **160**, 103968: `def:haantjes-algebra-algebra`.
* Tempesta, P. and Tondo, G. (2022), *Annali di Matematica Pura ed Applicata* **201**, 57–90:
  `def:haantjes-algebra-symplectic`, `thm:haantjes-algebra-even-rank`,
  `def:haantjes-algebra-chain`, `thm:haantjes-algebra-codistribution-invariant`.
* Reyes, E., Tempesta, P. and Tondo, G. (2023), *Journal of Nonlinear Science* **33**, 66:
  `def:haantjes-algebra-algebra`.

## References

* Ondřej Kubů, Piergiulio Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and
  Gravitation*, arXiv:2509.19950 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set Topology
open scoped ContDiff InnerProductSpace

namespace Haantjes

section Helpers

private theorem submodule_coe_sum {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S : Submodule R M) {ι : Type*} (s : Finset ι) (f : ι → S) :
    ((∑ i ∈ s, f i : S) : M) = ∑ i ∈ s, (f i : M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem operatorField_sum_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {ι : Type*} (s : Finset ι) (K : ι → OperatorField I M) (x : M) :
    (∑ i ∈ s, K i : OperatorField I M) x = ∑ i ∈ s, K i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, OperatorField.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, OperatorField.add_apply, ih, Finset.sum_insert ha]

private theorem fin1_update_eq {V : Type*} (u v : V) :
    (fun _ : Fin 1 ↦ v) = Function.update (fun _ : Fin 1 ↦ u) 0 v := by
  ext i; fin_cases i; rfl

end Helpers

section HaantjesAlgebraSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H]

/-- A Haantjes algebra on a smooth manifold `M` is a `C^∞(M)`-subalgebra of smooth `(1, 1)`-
operator fields whose elements are all Haantjes operators. -/
structure HaantjesAlgebra (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying `C^∞(M)`-subalgebra of smooth operator fields. -/
  toSubalgebra : Subalgebra C^∞⟮I, M; ℝ⟯ (OperatorField I M)
  /-- Every operator field in the subalgebra is a Haantjes operator. -/
  isHaantjesOperator_mem' : ∀ K ∈ toSubalgebra, IsHaantjesOperator K

variable {M : Type*} {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace HaantjesAlgebra

instance instSetLike : SetLike (HaantjesAlgebra I M) (OperatorField I M) where
  coe ℋ := ℋ.toSubalgebra
  coe_injective := by rintro ⟨A, _⟩ ⟨B, _⟩ h; congr; exact SetLike.coe_injective h

@[simp]
theorem mem_toSubalgebra (ℋ : HaantjesAlgebra I M) (K : OperatorField I M) :
    K ∈ ℋ.toSubalgebra ↔ K ∈ ℋ := Iff.rfl

@[ext]
theorem ext {ℋ₁ ℋ₂ : HaantjesAlgebra I M} (h : ∀ K, K ∈ ℋ₁ ↔ K ∈ ℋ₂) : ℋ₁ = ℋ₂ :=
  SetLike.ext h

/-- The underlying `C^∞(M)`-submodule of a Haantjes algebra. -/
def toSubmodule (ℋ : HaantjesAlgebra I M) : Submodule C^∞⟮I, M; ℝ⟯ (OperatorField I M) :=
  ℋ.toSubalgebra.toSubmodule

@[simp]
theorem mem_toSubmodule (ℋ : HaantjesAlgebra I M) (K : OperatorField I M) :
    K ∈ ℋ.toSubmodule ↔ K ∈ ℋ := by rfl

/-- Every element of a Haantjes algebra is a Haantjes operator. -/
theorem isHaantjesOperator {ℋ : HaantjesAlgebra I M} {K : OperatorField I M} (hK : K ∈ ℋ) :
    IsHaantjesOperator K :=
  ℋ.isHaantjesOperator_mem' K hK

theorem zero_mem (ℋ : HaantjesAlgebra I M) : (0 : OperatorField I M) ∈ ℋ :=
  ℋ.toSubalgebra.zero_mem

theorem one_mem (ℋ : HaantjesAlgebra I M) : (1 : OperatorField I M) ∈ ℋ :=
  ℋ.toSubalgebra.one_mem

theorem add_mem {ℋ : HaantjesAlgebra I M} {K₁ K₂ : OperatorField I M}
    (h₁ : K₁ ∈ ℋ) (h₂ : K₂ ∈ ℋ) : K₁ + K₂ ∈ ℋ :=
  ℋ.toSubalgebra.add_mem h₁ h₂

theorem neg_mem {ℋ : HaantjesAlgebra I M} {K : OperatorField I M} (hK : K ∈ ℋ) : -K ∈ ℋ :=
  ℋ.toSubalgebra.neg_mem hK

theorem sub_mem {ℋ : HaantjesAlgebra I M} {K₁ K₂ : OperatorField I M}
    (h₁ : K₁ ∈ ℋ) (h₂ : K₂ ∈ ℋ) : K₁ - K₂ ∈ ℋ :=
  ℋ.toSubalgebra.sub_mem h₁ h₂

theorem mul_mem {ℋ : HaantjesAlgebra I M} {K₁ K₂ : OperatorField I M}
    (h₁ : K₁ ∈ ℋ) (h₂ : K₂ ∈ ℋ) : K₁ * K₂ ∈ ℋ :=
  ℋ.toSubalgebra.mul_mem h₁ h₂

theorem pow_mem {ℋ : HaantjesAlgebra I M} {K : OperatorField I M} (hK : K ∈ ℋ) (n : ℕ) :
    K ^ n ∈ ℋ :=
  ℋ.toSubalgebra.pow_mem hK n

theorem smul_mem {ℋ : HaantjesAlgebra I M} (c : ℝ) {K : OperatorField I M} (hK : K ∈ ℋ) :
    c • K ∈ ℋ := by
  have h : c • K = (ContMDiffMap.const c : C^∞⟮I, M; ℝ⟯) • K := by
    ext x v
    rw [OperatorField.smul_apply, smul_apply, OperatorField.smul_contMDiffMap_apply, smul_apply]
    rfl
  rw [h]
  exact ℋ.toSubalgebra.smul_mem hK (ContMDiffMap.const c)

theorem smul_contMDiffMap_mem {ℋ : HaantjesAlgebra I M} (f : C^∞⟮I, M; ℝ⟯)
    {K : OperatorField I M} (hK : K ∈ ℋ) : f • K ∈ ℋ :=
  ℋ.toSubalgebra.smul_mem hK f

theorem scalarOperator_mem (ℋ : HaantjesAlgebra I M) (f : C^∞⟮I, M; ℝ⟯) :
    scalarOperator f ∈ ℋ := by
  rw [scalarOperator_def]
  exact ℋ.smul_contMDiffMap_mem f ℋ.one_mem

theorem sum_mem {ℋ : HaantjesAlgebra I M} {ι : Type*} {s : Finset ι}
    {K : ι → OperatorField I M} (hK : ∀ i ∈ s, K i ∈ ℋ) : (∑ i ∈ s, K i) ∈ ℋ :=
  ℋ.toSubalgebra.sum_mem hK

/-- A Haantjes algebra is Abelian if all of its elements commute pairwise. -/
def IsAbelian (ℋ : HaantjesAlgebra I M) : Prop :=
  ∀ K₁ ∈ ℋ, ∀ K₂ ∈ ℋ, Commute K₁ K₂

@[simp]
theorem isAbelian_iff (ℋ : HaantjesAlgebra I M) :
    ℋ.IsAbelian ↔ ∀ K₁ ∈ ℋ, ∀ K₂ ∈ ℋ, Commute K₁ K₂ := Iff.rfl

/-- A family `K` generates a Haantjes algebra `ℋ` as a free `C^∞(M)`-module basis if `K` is
`C^∞(M)`-linearly independent and spans `ℋ` over `C^∞(M)`. -/
def IsGeneratedByBasis (ℋ : HaantjesAlgebra I M) {ι : Type*}
    (K : ι → OperatorField I M) : Prop :=
  LinearIndependent C^∞⟮I, M; ℝ⟯ K ∧
    Submodule.span C^∞⟮I, M; ℝ⟯ (Set.range K) = ℋ.toSubmodule

/-- Unfolding characterization of `IsGeneratedByBasis`. -/
theorem isGeneratedByBasis_iff (ℋ : HaantjesAlgebra I M) {ι : Type*}
    (K : ι → OperatorField I M) :
    ℋ.IsGeneratedByBasis K ↔
      LinearIndependent C^∞⟮I, M; ℝ⟯ K ∧
        Submodule.span C^∞⟮I, M; ℝ⟯ (Set.range K) = ℋ.toSubmodule :=
  Iff.rfl

theorem IsGeneratedByBasis.mem {ℋ : HaantjesAlgebra I M} {ι : Type*}
    {K : ι → OperatorField I M} (hK : ℋ.IsGeneratedByBasis K) (i : ι) : K i ∈ ℋ := by
  rw [← mem_toSubmodule, ← hK.2]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem IsGeneratedByBasis.nonempty_basis {ℋ : HaantjesAlgebra I M} {ι : Type*}
    {K : ι → OperatorField I M} (hK : ℋ.IsGeneratedByBasis K) :
    Nonempty (Module.Basis ι C^∞⟮I, M; ℝ⟯ ℋ.toSubmodule) :=
  ⟨(Module.Basis.span hK.1).map (LinearEquiv.ofEq _ _ hK.2)⟩

theorem IsGeneratedByBasis.exists_unique_sum {ℋ : HaantjesAlgebra I M} {ι : Type*} [Fintype ι]
    {K : ι → OperatorField I M} (hK : ℋ.IsGeneratedByBasis K)
    {L : OperatorField I M} (hL : L ∈ ℋ) :
    ∃! c : ι → C^∞⟮I, M; ℝ⟯, L = ∑ i, c i • K i := by
  classical
  let b : Module.Basis ι C^∞⟮I, M; ℝ⟯ ℋ.toSubmodule :=
    (Module.Basis.span hK.1).map (LinearEquiv.ofEq _ _ hK.2)
  have hb (i : ι) : (b i : OperatorField I M) = K i := by simp [b, Module.Basis.span_apply]
  refine ⟨fun i ↦ b.repr ⟨L, hL⟩ i, ?_, fun c hc ↦ ?_⟩
  · dsimp only
    have hsum := congrArg Subtype.val (b.sum_repr ⟨L, hL⟩).symm
    rw [submodule_coe_sum] at hsum
    simpa only [Submodule.coe_smul, hb] using hsum
  · funext i
    have hcoeff : (⟨L, hL⟩ : ℋ.toSubmodule) = ∑ j, c j • b j := Subtype.ext <| by
      rw [submodule_coe_sum]; simpa only [Submodule.coe_smul, hb] using hc
    have heval : ∀ s : Finset ι, (∑ j ∈ s, c j • b.repr (b j)) i =
        ∑ j ∈ s, if i = j then c j else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_apply, smul_apply, Module.Basis.repr_self,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ih, Finset.sum_insert ha]
    have hr := congrArg (fun f : ι →₀ C^∞⟮I, M; ℝ⟯ ↦ f i) (congrArg b.repr hcoeff.symm)
    rw [map_sum] at hr
    simp_rw [map_smul] at hr
    rw [heval Finset.univ] at hr
    simpa [Module.Basis.repr_self] using hr

end HaantjesAlgebra

end HaantjesAlgebraSection

section DiagonalAlgebraWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private abbrev ts (x v : E) :
    TangentSpace 𝓘(ℝ, E) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v

omit [FiniteDimensional ℝ E] in
private theorem operatorField_ext_basis {ι : Type*} (b : Module.Basis ι ℝ E)
    {K₁ K₂ : OperatorField 𝓘(ℝ, E) E}
    (h : ∀ (x : E) (i : ι), K₁ x (ts x (b i)) = K₂ x (ts x (b i))) : K₁ = K₂ := by
  ext x v
  have h' : ∀ i, K₁ x (b i : TangentSpace 𝓘(ℝ, E) x) = K₂ x (b i : TangentSpace 𝓘(ℝ, E) x) :=
    fun i ↦ by simpa [ts, NormedSpace.fromTangentSpace_symm_apply] using h x i
  exact congrArg (fun f : E →ₗ[ℝ] E ↦ f v) (b.ext h')

private theorem diagonalOperator_apply_ts {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) (i : ι) :
    diagonalOperator b lam x (ts x (b i)) = lam i x • ts x (b i) := by
  exact diagonalOperator_apply_basis b lam x i

private theorem diagonalOperator_one {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    diagonalOperator b (fun _ ↦ (1 : C^∞⟮𝓘(ℝ, E), E; ℝ⟯)) = 1 := by
  refine operatorField_ext_basis b fun x i ↦ ?_
  rw [diagonalOperator_apply_ts, OperatorField.one_apply, ContinuousLinearMap.id_apply]
  simp

private theorem diagonalOperator_add {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    diagonalOperator b lam₁ + diagonalOperator b lam₂ = diagonalOperator b (lam₁ + lam₂) := by
  refine operatorField_ext_basis b fun x i ↦ ?_
  rw [OperatorField.add_apply, add_apply, diagonalOperator_apply_ts, diagonalOperator_apply_ts,
    diagonalOperator_apply_ts, Pi.add_apply, ContMDiffMap.coe_add, Pi.add_apply, add_smul]

private theorem diagonalOperator_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    diagonalOperator b lam₁ * diagonalOperator b lam₂ = diagonalOperator b (lam₁ * lam₂) := by
  refine operatorField_ext_basis b fun x i ↦ ?_
  rw [OperatorField.mul_apply, ContinuousLinearMap.comp_apply, diagonalOperator_apply_ts,
    map_smul, diagonalOperator_apply_ts, diagonalOperator_apply_ts, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, smul_smul, mul_comm]

private theorem diagonalOperator_commute {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam₁ lam₂ : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    Commute (diagonalOperator b lam₁) (diagonalOperator b lam₂) := by
  rw [Commute, SemiconjBy, diagonalOperator_mul, diagonalOperator_mul, mul_comm]

/-- The `i`-th rank-one diagonal basis operator field associated with a finite basis `b`. -/
def diagonalBasisOperator {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (i : ι) : OperatorField 𝓘(ℝ, E) E :=
  diagonalOperator b (fun j ↦ if j = i then 1 else 0)

@[simp]
theorem diagonalBasisOperator_apply_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (i j : ι) (x : E) :
    diagonalBasisOperator b i x (b j : TangentSpace 𝓘(ℝ, E) x) =
      if j = i then (b j : TangentSpace 𝓘(ℝ, E) x) else 0 := by
  rw [diagonalBasisOperator, diagonalOperator_apply_basis]
  split_ifs with h
  · change (1 : ℝ) • b j = b j; rw [one_smul]
  · change (0 : ℝ) • b j = 0; rw [zero_smul]

private theorem diagonalBasisOperator_apply_ts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (i j : ι) (x : E) :
    diagonalBasisOperator b i x (ts x (b j)) = if j = i then ts x (b j) else 0 := by
  rw [diagonalBasisOperator, diagonalOperator_apply_ts]
  split_ifs with h <;> simp [h]

private theorem diagonalOperator_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    diagonalOperator b lam = ∑ i, lam i • diagonalBasisOperator b i := by
  refine operatorField_ext_basis b fun x j ↦ ?_
  rw [diagonalOperator_apply_ts, operatorField_sum_apply, sum_apply]
  simp only [OperatorField.smul_contMDiffMap_apply, smul_apply, diagonalBasisOperator_apply_ts]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The abelian Haantjes algebra of all operator fields on `E` that are globally diagonal in
a finite basis `b`. -/
def diagonalHaantjesAlgebra {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    HaantjesAlgebra 𝓘(ℝ, E) E where
  toSubalgebra :=
    { carrier := { K | ∃ lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯, K = diagonalOperator b lam }
      mul_mem' := by rintro _ _ ⟨lam₁, rfl⟩ ⟨lam₂, rfl⟩; exact ⟨_, diagonalOperator_mul b lam₁ lam₂⟩
      one_mem' := ⟨fun _ ↦ 1, (diagonalOperator_one b).symm⟩
      add_mem' := by rintro _ _ ⟨lam₁, rfl⟩ ⟨lam₂, rfl⟩; exact ⟨_, diagonalOperator_add b lam₁ lam₂⟩
      zero_mem' := ⟨0, operatorField_ext_basis b fun x i ↦ by
        rw [OperatorField.zero_apply, zero_apply, diagonalOperator_apply_ts]; simp⟩
      algebraMap_mem' := fun f ↦ ⟨fun _ ↦ f, operatorField_ext_basis b fun x i ↦ by
        rw [Algebra.algebraMap_eq_smul_one, OperatorField.smul_contMDiffMap_apply, smul_apply,
          OperatorField.one_apply, ContinuousLinearMap.id_apply, diagonalOperator_apply_ts]⟩ }
  isHaantjesOperator_mem' := by rintro K ⟨lam, rfl⟩; exact isHaantjesOperator_diagonalOperator b lam

@[simp]
theorem mem_diagonalHaantjesAlgebra {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (K : OperatorField 𝓘(ℝ, E) E) :
    K ∈ diagonalHaantjesAlgebra b ↔
      ∃ lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯, K = diagonalOperator b lam := by rfl

theorem diagonalHaantjesAlgebra_isAbelian {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E) :
    (diagonalHaantjesAlgebra b).IsAbelian := by
  rintro K₁ ⟨lam₁, rfl⟩ K₂ ⟨lam₂, rfl⟩
  exact diagonalOperator_commute b lam₁ lam₂

theorem diagonalHaantjesAlgebra_isGeneratedByBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    (diagonalHaantjesAlgebra b).IsGeneratedByBasis (diagonalBasisOperator b) := by
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc i hi
    ext x
    have h0 := congrArg (fun K : OperatorField 𝓘(ℝ, E) E ↦ K x (ts x (b i))) hc
    rw [operatorField_sum_apply, sum_apply, OperatorField.zero_apply, zero_apply] at h0
    simp only [OperatorField.smul_contMDiffMap_apply, smul_apply,
      diagonalBasisOperator_apply_ts] at h0
    rw [Finset.sum_eq_single i] at h0
    · simp only [↓reduceIte] at h0
      dsimp only [ts] at h0
      have h0' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) h0
      rw [map_smul, map_zero,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply] at h0'
      exact (smul_eq_zero.mp h0').resolve_right (b.ne_zero i)
    · intro j _ hji; simp [hji.symm]
    · intro hni; exact absurd hi hni
  · rintro _ ⟨i, rfl⟩; exact ⟨fun j ↦ if j = i then 1 else 0, rfl⟩
  · rintro K ⟨lam, rfl⟩
    rw [diagonalOperator_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (lam i) (Submodule.subset_span (Set.mem_range_self i))

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`): the global diagonal
operators in the standard basis form a rank-`n` Abelian Haantjes algebra containing non-scalar
elements. -/
theorem exists_haantjesAlgebra_euclideanSpace (n : ℕ) (hn : 2 ≤ n) :
    ∃ (ℋ : HaantjesAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
      (K : Fin n → OperatorField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))),
      ℋ.IsAbelian ∧ ℋ.IsGeneratedByBasis K ∧
        ∃ L ∈ ℋ, ∀ f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), EuclideanSpace ℝ (Fin n); ℝ⟯,
          L ≠ scalarOperator f := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let z0 : EuclideanSpace ℝ (Fin n) := 0
  refine ⟨diagonalHaantjesAlgebra b, diagonalBasisOperator b,
    diagonalHaantjesAlgebra_isAbelian b, diagonalHaantjesAlgebra_isGeneratedByBasis b,
    diagonalBasisOperator b ⟨0, by omega⟩, ⟨fun j ↦ if j = ⟨0, by omega⟩ then 1 else 0, rfl⟩,
    fun f hEq ↦ ?_⟩
  have h0 := congrArg (fun K : OperatorField 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ↦ K z0 (ts z0 (b ⟨0, by omega⟩))) hEq
  have h1 := congrArg (fun K : OperatorField 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) ↦ K z0 (ts z0 (b ⟨1, by omega⟩))) hEq
  rw [diagonalBasisOperator_apply_ts, scalarOperator_apply,
    smul_apply, ContinuousLinearMap.id_apply] at h0 h1
  simp only [↓reduceIte] at h0
  simp only [Fin.mk.injEq, one_ne_zero, ↓reduceIte] at h1
  dsimp only [ts] at h0 h1
  have h0' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z0) h0
  have h1' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z0) h1
  rw [map_smul, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z0).apply_symm_apply] at h0' h1'
  have hf1 : f z0 = 1 := by
    have hsub : (1 - f z0) • b ⟨0, by omega⟩ = 0 := by rw [sub_smul, one_smul, ← h0', sub_self]
    linarith [(smul_eq_zero.mp hsub).resolve_right (b.ne_zero ⟨0, by omega⟩)]
  have hf0 : f z0 = 0 :=
    (smul_eq_zero.mp h1'.symm).resolve_right (b.ne_zero ⟨1, by omega⟩)
  linarith

end DiagonalAlgebraWitness

section SymplecticHaantjesSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An operator field `K` is symplectically compatible with a smooth two-form `σ` if every
fiber `K x` is self-adjoint with respect to `σ_x`. -/
def IsSymplecticCompatible (σ : TauCeti.SmoothTwoForm I M) (K : OperatorField I M) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    TauCeti.SmoothBundleForm.eval₂ σ x u (K x v) =
      TauCeti.SmoothBundleForm.eval₂ σ x (K x u) v

@[simp]
theorem isSymplecticCompatible_iff (σ : TauCeti.SmoothTwoForm I M) (K : OperatorField I M) :
    IsSymplecticCompatible σ K ↔
      ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.SmoothBundleForm.eval₂ σ x u (K x v) =
          TauCeti.SmoothBundleForm.eval₂ σ x (K x u) v := Iff.rfl

theorem isSymplecticCompatible_zero (σ : TauCeti.SmoothTwoForm I M) :
    IsSymplecticCompatible σ 0 := fun x u v ↦ by
  simp only [OperatorField.zero_apply, zero_apply,
    TauCeti.SmoothBundleForm.eval₂_zero_right, TauCeti.SmoothBundleForm.eval₂_zero_left]

theorem isSymplecticCompatible_one (σ : TauCeti.SmoothTwoForm I M) :
    IsSymplecticCompatible σ 1 := fun _ _ _ ↦ rfl

theorem IsSymplecticCompatible.add {σ : TauCeti.SmoothTwoForm I M} {K₁ K₂ : OperatorField I M}
    (h₁ : IsSymplecticCompatible σ K₁) (h₂ : IsSymplecticCompatible σ K₂) :
    IsSymplecticCompatible σ (K₁ + K₂) := fun x u v ↦ by
  simp only [OperatorField.add_apply, add_apply,
    TauCeti.SmoothBundleForm.eval₂_add_right, TauCeti.SmoothBundleForm.eval₂_add_left,
    h₁ x u v, h₂ x u v]

theorem IsSymplecticCompatible.neg {σ : TauCeti.SmoothTwoForm I M} {K : OperatorField I M}
    (hK : IsSymplecticCompatible σ K) : IsSymplecticCompatible σ (-K) := fun x u v ↦ by
  simp only [OperatorField.neg_apply, neg_apply,
    TauCeti.SmoothBundleForm.eval₂_neg_right, TauCeti.SmoothBundleForm.eval₂_neg_left,
    hK x u v]

theorem IsSymplecticCompatible.sub {σ : TauCeti.SmoothTwoForm I M} {K₁ K₂ : OperatorField I M}
    (h₁ : IsSymplecticCompatible σ K₁) (h₂ : IsSymplecticCompatible σ K₂) :
    IsSymplecticCompatible σ (K₁ - K₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem IsSymplecticCompatible.smul {σ : TauCeti.SmoothTwoForm I M} (c : ℝ)
    {K : OperatorField I M} (hK : IsSymplecticCompatible σ K) :
    IsSymplecticCompatible σ (c • K) := fun x u v ↦ by
  simp only [OperatorField.smul_apply, smul_apply,
    TauCeti.SmoothBundleForm.eval₂_smul_right, TauCeti.SmoothBundleForm.eval₂_smul_left,
    hK x u v]

theorem IsSymplecticCompatible.smul_contMDiffMap {σ : TauCeti.SmoothTwoForm I M}
    (f : C^∞⟮I, M; ℝ⟯) {K : OperatorField I M} (hK : IsSymplecticCompatible σ K) :
    IsSymplecticCompatible σ (f • K) := fun x u v ↦ by
  simp only [OperatorField.smul_contMDiffMap_apply, smul_apply,
    TauCeti.SmoothBundleForm.eval₂_smul_right, TauCeti.SmoothBundleForm.eval₂_smul_left,
    hK x u v]

theorem isSymplecticCompatible_scalarOperator (σ : TauCeti.SmoothTwoForm I M)
    (f : C^∞⟮I, M; ℝ⟯) : IsSymplecticCompatible σ (scalarOperator f) := by
  rw [scalarOperator_def]; exact (isSymplecticCompatible_one σ).smul_contMDiffMap f

theorem IsSymplecticCompatible.mul_of_commute {σ : TauCeti.SmoothTwoForm I M}
    {K₁ K₂ : OperatorField I M} (h₁ : IsSymplecticCompatible σ K₁)
    (h₂ : IsSymplecticCompatible σ K₂) (hc : Commute K₁ K₂) :
    IsSymplecticCompatible σ (K₁ * K₂) := fun x u v ↦ by
  calc TauCeti.SmoothBundleForm.eval₂ σ x u ((K₁ * K₂) x v)
      = TauCeti.SmoothBundleForm.eval₂ σ x u (K₁ x (K₂ x v)) := by
        rw [OperatorField.mul_apply, ContinuousLinearMap.comp_apply]
    _ = TauCeti.SmoothBundleForm.eval₂ σ x (K₁ x u) (K₂ x v) := h₁ x u (K₂ x v)
    _ = TauCeti.SmoothBundleForm.eval₂ σ x (K₂ x (K₁ x u)) v := h₂ x (K₁ x u) v
    _ = TauCeti.SmoothBundleForm.eval₂ σ x ((K₂ * K₁) x u) v := by
        rw [OperatorField.mul_apply, ContinuousLinearMap.comp_apply]
    _ = TauCeti.SmoothBundleForm.eval₂ σ x ((K₁ * K₂) x u) v := by rw [hc.eq]

theorem IsSymplecticCompatible.pow {σ : TauCeti.SmoothTwoForm I M} {K : OperatorField I M}
    (hK : IsSymplecticCompatible σ K) (n : ℕ) : IsSymplecticCompatible σ (K ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isSymplecticCompatible_one σ
  | succ n ih => rw [pow_succ']; exact hK.mul_of_commute ih (Commute.pow_right (Commute.refl K) n)

/-- A symplectic-Haantjes (`ωℋ`) manifold structure consists of a symplectic two-form `σ` and an
Abelian Haantjes algebra `ℋ` whose members are all symplectically compatible with `σ`. -/
structure IsSymplecticHaantjes [CompleteSpace E] (σ : TauCeti.SmoothTwoForm I M)
    (ℋ : HaantjesAlgebra I M) : Prop where
  /-- The two-form `σ` is symplectic (closed and fiberwise nondegenerate). -/
  isSymplectic : σ.IsSymplectic
  /-- The Haantjes algebra `ℋ` is Abelian. -/
  isAbelian : ℋ.IsAbelian
  /-- Every operator in `ℋ` is self-adjoint with respect to `σ`. -/
  compatible : ∀ K ∈ ℋ, IsSymplecticCompatible σ K

section EvenRank

private theorem selfAdjoint_pow_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : TauCeti.SymplecticForm V) {T : V →ₗ[ℝ] V} (hT : ∀ u v, Ω u (T v) = Ω (T u) v)
    (lam : ℝ) (ρ : ℕ) :
    ∀ u v, Ω u (((T - lam • LinearMap.id : Module.End ℝ V) ^ ρ) v) =
      Ω (((T - lam • LinearMap.id : Module.End ℝ V) ^ ρ) u) v := by
  set N : Module.End ℝ V := T - lam • LinearMap.id
  have hN : ∀ u v, Ω u (N v) = Ω (N u) v := fun u v ↦ by
    change Ω u (T v - lam • v) = Ω (T u - lam • u) v
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hT u v]
  induction ρ with
  | zero => intro _ _; rfl
  | succ ρ ih =>
    intro u v
    calc Ω u ((N ^ (ρ + 1)) v)
        = Ω u ((N ^ ρ) (N v)) := by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
      _ = Ω ((N ^ ρ) u) (N v) := ih u (N v)
      _ = Ω (N ((N ^ ρ) u)) v := hN ((N ^ ρ) u) v
      _ = Ω ((N ^ (ρ + 1)) u) v := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']

/-- Linear-algebraic generalized eigenspace evenness: for a finite-dimensional real symplectic
vector space `(V, Ω)` and an `Ω`-self-adjoint endomorphism `T`, every generalized eigenspace
`ker ((T - λ • id) ^ ρ)` has even real dimension. -/
theorem even_finrank_ker_pow_sub_of_symplectic_selfAdjoint {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] (Ω : TauCeti.SymplecticForm V)
    {T : V →ₗ[ℝ] V} (hT : ∀ u v, Ω u (T v) = Ω (T u) v) (lam : ℝ) (ρ : ℕ) :
    Even (Module.finrank ℝ
      (LinearMap.ker ((T - lam • LinearMap.id : Module.End ℝ V) ^ ρ))) := by
  set N : Module.End ℝ V := T - lam • LinearMap.id
  set K := LinearMap.ker (N ^ ρ)
  have hpow : ∀ u v, Ω u ((N ^ ρ) v) = Ω ((N ^ ρ) u) v := selfAdjoint_pow_sub Ω hT lam ρ
  let B : LinearMap.BilinForm ℝ V := Ω.toBilinForm.compLeft (N ^ ρ)
  have hBalt : B.IsAlt := fun u ↦ by
    have h1 : B u u = Ω ((N ^ ρ) u) u := rfl
    have h2 : Ω ((N ^ ρ) u) u = Ω u ((N ^ ρ) u) := (hpow u u).symm
    have h3 : Ω u ((N ^ ρ) u) = -Ω ((N ^ ρ) u) u := (Ω.neg_eq ((N ^ ρ) u) u).symm
    linarith
  have hBkerR : ∀ u, K ≤ LinearMap.ker (B u) := fun u v hv ↦ by
    change Ω ((N ^ ρ) u) v = 0
    rw [← hpow u v, LinearMap.mem_ker.mp hv]
    exact map_zero _
  have hBkerL : ∀ u ∈ K, ∀ v, B u v = 0 := fun u hu v ↦ by
    change Ω.toBilinForm ((N ^ ρ) u) v = 0
    rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
  let BqRight : V →ₗ[ℝ] (V ⧸ K) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ K.liftQ (B u) (hBkerR u)
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
        rw [LinearMap.add_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, map_add, LinearMap.add_apply]
      map_smul' := fun c u ↦ LinearMap.ext fun q ↦ by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
        rw [LinearMap.smul_apply, Submodule.liftQ_apply, Submodule.liftQ_apply, map_smul,
          LinearMap.smul_apply, RingHom.id_apply] }
  let Bq : LinearMap.BilinForm ℝ (V ⧸ K) := K.liftQ BqRight fun u hu ↦ LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K q
    exact hBkerL u hu v
  have hBqAlt : Bq.IsAlt := fun q ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K q
    exact hBalt u
  have hBqNondeg : Bq.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hBqAlt.isRefl).mpr fun q hq ↦ ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K q
    change K.mkQ u = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Ω.separatingLeft ((N ^ ρ) u) fun v ↦ hq (K.mkQ v)
  let Ωq : TauCeti.SymplecticForm (V ⧸ K) := ⟨Bq, hBqAlt, hBqNondeg⟩
  have hEvenV : Even (Module.finrank ℝ V) := Ω.even_finrank
  have hEvenQ : Even (Module.finrank ℝ (V ⧸ K)) := Ωq.even_finrank
  have hsum : Module.finrank ℝ (V ⧸ K) + Module.finrank ℝ K = Module.finrank ℝ V :=
    Submodule.finrank_quotient_add_finrank K
  rw [← hsum, Nat.even_add] at hEvenV
  exact hEvenV.mp hEvenQ

/-- At every point of a manifold equipped with a symplectic form `σ`, every generalized eigenspace
of a `σ`-compatible operator field has even dimension. -/
theorem IsSymplecticCompatible.even_finrank_ker_pow_sub [FiniteDimensional ℝ E]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) {K : OperatorField I M}
    (hK : IsSymplecticCompatible σ K) (x : M) (lam : ℝ) (ρ : ℕ) :
    Even (Module.finrank ℝ
      (LinearMap.ker (((K x).toLinearMap - lam • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^
        ρ))) := by
  refine even_finrank_ker_pow_sub_of_symplectic_selfAdjoint (hσ.isNondegenerate.symplecticFormAt x)
    (fun u v ↦ ?_) lam ρ
  simp only [TauCeti.SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    ContinuousLinearMap.coe_coe]
  exact hK x u v

/-- Every generalized eigenspace of any operator in a symplectic-Haantjes algebra has even rank. -/
theorem IsSymplecticHaantjes.even_finrank_ker_pow_sub [FiniteDimensional ℝ E] [CompleteSpace E]
    {σ : TauCeti.SmoothTwoForm I M} {ℋ : HaantjesAlgebra I M}
    (hωℋ : IsSymplecticHaantjes σ ℋ) {K : OperatorField I M} (hK : K ∈ ℋ)
    (x : M) (lam : ℝ) (ρ : ℕ) :
    Even (Module.finrank ℝ
      (LinearMap.ker (((K x).toLinearMap - lam • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^
        ρ))) :=
  (hωℋ.compatible K hK).even_finrank_ker_pow_sub hωℋ.isSymplectic x lam ρ

private theorem commute_sub_scalar_end {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (a b : ℝ) :
    Commute (T - a • LinearMap.id) (T - b • LinearMap.id) := by
  rw [Commute, SemiconjBy]
  ext w
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, smul_sub, smul_comm a b w]
  abel

private theorem injective_pow_sub_on_ker_pow_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) {μ ν : ℝ} (hμν : μ ≠ ν) (p : ℕ) :
    ∀ {r : ℕ} {v : V}, ((T - μ • LinearMap.id : Module.End ℝ V) ^ p) v = 0 →
      ((T - ν • LinearMap.id : Module.End ℝ V) ^ r) v = 0 → v = 0 := by
  have hstep : ∀ {k : ℕ} {v : V}, ((T - μ • LinearMap.id : Module.End ℝ V) ^ k) v = 0 →
      (T - ν • LinearMap.id : Module.End ℝ V) v = 0 → v = 0 := by
    intro k
    induction k with
    | zero => intro v hv _; simpa using hv
    | succ k ih =>
      intro v hkv hnv
      have hTv : T v = ν • v := sub_eq_zero.mp hnv
      have hμv : (T - μ • LinearMap.id : Module.End ℝ V) v = (ν - μ) • v := by
        change T v - μ • v = (ν - μ) • v; rw [hTv, sub_smul]
      have hk1 : ((T - μ • LinearMap.id : Module.End ℝ V) ^ k)
          ((T - μ • LinearMap.id : Module.End ℝ V) v) = 0 := by
        simpa [pow_succ, Module.End.mul_eq_comp] using hkv
      rw [hμv, map_smul, smul_eq_zero] at hk1
      rcases hk1 with hce | hk0
      · exact absurd (sub_eq_zero.mp hce).symm hμν
      · exact ih hk0 hnv
  intro r
  induction r with
  | zero => intro v _ hv; simpa using hv
  | succ r ih =>
    intro v hp hr
    have hcomm := commute_sub_scalar_end T ν μ
    have hr1 : ((T - ν • LinearMap.id : Module.End ℝ V) ^ r)
        ((T - ν • LinearMap.id : Module.End ℝ V) v) = 0 := by
      simpa [pow_succ, Module.End.mul_eq_comp] using hr
    have hp1 : ((T - μ • LinearMap.id : Module.End ℝ V) ^ p)
        ((T - ν • LinearMap.id : Module.End ℝ V) v) = 0 := by
      have hpeq := congrArg (fun f : Module.End ℝ V ↦ f v) (hcomm.symm.pow_left p).eq
      change ((T - μ • LinearMap.id : Module.End ℝ V) ^ p)
          ((T - ν • LinearMap.id : Module.End ℝ V) v) =
        (T - ν • LinearMap.id : Module.End ℝ V)
          (((T - μ • LinearMap.id : Module.End ℝ V) ^ p) v) at hpeq
      rw [hpeq, hp, map_zero]
    exact hstep hp (ih hp1 hr1)

private theorem iSupIndep_ker_pow_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V) {ι : Type*} {lam : ι → ℝ} (hlam : Function.Injective lam)
    (ρ : ι → ℕ) :
    iSupIndep (fun i ↦
      LinearMap.ker ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i)) := by
  classical
  let D := fun i ↦ LinearMap.ker ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i)
  rw [iSupIndep_iff_supIndep]
  intro t
  rw [Finset.supIndep_iff_disjoint_erase]
  intro i _
  rw [Submodule.disjoint_def]
  intro x hxi hxs
  have hkill : ∀ s : Finset ι, (∀ j ∈ s, j ≠ i) → ∀ y ∈ s.sup D,
      ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) y = 0 → y = 0 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro y hy _; simpa using hy
    | insert a s ha ih =>
      intro y hy hyi
      have hai : a ≠ i := hs a (Finset.mem_insert_self a s)
      rw [Finset.sup_insert, Submodule.mem_sup] at hy
      rcases hy with ⟨u, hu, w, hw, rfl⟩
      let A : Module.End ℝ V := (T - lam a • LinearMap.id : Module.End ℝ V) ^ ρ a
      have hAu : A u = 0 := LinearMap.mem_ker.mp hu
      have hcomm : Commute A ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) :=
        ((commute_sub_scalar_end T (lam a) (lam i)).pow_left _).pow_right _
      have hAw : ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) (A w) = 0 := by
        have hc := congrArg (fun f : Module.End ℝ V ↦ f w) hcomm.symm.eq
        have hcu := congrArg (fun f : Module.End ℝ V ↦ f u) hcomm.eq
        rw [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp,
          LinearMap.comp_apply] at hc hcu
        rw [hc, show ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) w =
            ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) (u + w) -
              ((T - lam i • LinearMap.id : Module.End ℝ V) ^ ρ i) u by
          rw [map_add, add_sub_cancel_left], hyi, zero_sub, map_neg, hcu, hAu, map_zero,
          neg_zero]
      have hAw_mem : A w ∈ s.sup D := by
        have hle : s.sup D ≤ (s.sup D).comap A := Finset.sup_le fun j hj z hz ↦ by
          have hsub : D j ≤ s.sup D := Finset.le_sup hj
          refine Submodule.mem_comap.mpr (hsub ?_)
          change A z ∈ D j
          rw [LinearMap.mem_ker]
          have hc := congrArg (fun f : Module.End ℝ V ↦ f z)
            (((commute_sub_scalar_end T (lam j) (lam a)).pow_left (ρ j)).pow_right (ρ a)).eq
          rw [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp,
            LinearMap.comp_apply] at hc
          rw [hc, LinearMap.mem_ker.mp hz, map_zero]
        exact Submodule.mem_comap.mp (hle hw)
      have hAw0 : A w = 0 :=
        ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)) (A w) hAw_mem hAw
      exact injective_pow_sub_on_ker_pow_sub T (fun h ↦ hai (hlam h.symm)) (ρ i) hyi
        (by rw [map_add, hAu, hAw0, add_zero])
  exact hkill (t.erase i) (fun j hj ↦ (Finset.mem_erase.mp hj).1) x hxs (LinearMap.mem_ker.mp hxi)

/-- On a `2n`-dimensional symplectic manifold, a `σ`-compatible operator field has at most `n`
distinct eigenvalues at any point whose generalized eigenspaces are nontrivial. -/
theorem IsSymplecticCompatible.card_eigenvalues_le [FiniteDimensional ℝ E]
    {σ : TauCeti.SmoothTwoForm I M} (hσ : σ.IsSymplectic) {K : OperatorField I M}
    (hK : IsSymplecticCompatible σ K) (x : M) {s : ℕ} {lam : Fin s → ℝ}
    (hlam : Function.Injective lam) {ρ : Fin s → ℕ}
    (hne : ∀ i, LinearMap.ker
      (((K x).toLinearMap - lam i • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ i) ≠ ⊥) :
    2 * s ≤ Module.finrank ℝ E := by
  let D : Fin s → Submodule ℝ (TangentSpace I x) := fun i ↦
    LinearMap.ker
      (((K x).toLinearMap - lam i • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ i)
  have hind : iSupIndep D := iSupIndep_ker_pow_sub (K x).toLinearMap hlam ρ
  have hge2 : ∀ i, 2 ≤ Module.finrank ℝ (D i) := fun i ↦ by
    have heven := hK.even_finrank_ker_pow_sub hσ x (lam i) (ρ i)
    have hpos : 0 < Module.finrank ℝ (D i) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne i (Submodule.finrank_eq_zero.mp h0)
    rcases heven with ⟨k, hk⟩
    change Module.finrank ℝ (D i) = k + k at hk
    omega
  have hfin : Module.finrank ℝ ↥(⨆ i, D i) = ∑ i, Module.finrank ℝ (D i) :=
    TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind
  have hle : ∑ i : Fin s, Module.finrank ℝ (D i) ≤ Module.finrank ℝ E := by
    rw [← hfin]; exact Submodule.finrank_le (⨆ i, D i)
  have h2s : 2 * s ≤ ∑ i : Fin s, Module.finrank ℝ (D i) := by
    calc 2 * s = ∑ _i : Fin s, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin s, Module.finrank ℝ (D i) := Finset.sum_le_sum fun i _ ↦ hge2 i
  exact h2s.trans hle

theorem IsSymplecticHaantjes.card_eigenvalues_le [FiniteDimensional ℝ E] [CompleteSpace E]
    {σ : TauCeti.SmoothTwoForm I M} {ℋ : HaantjesAlgebra I M}
    (hωℋ : IsSymplecticHaantjes σ ℋ) {K : OperatorField I M} (hK : K ∈ ℋ)
    (x : M) {s : ℕ} {lam : Fin s → ℝ} (hlam : Function.Injective lam) {ρ : Fin s → ℕ}
    (hne : ∀ i, LinearMap.ker
      (((K x).toLinearMap - lam i • LinearMap.id : Module.End ℝ (TangentSpace I x)) ^ ρ i) ≠ ⊥) :
    2 * s ≤ Module.finrank ℝ E :=
  (hωℋ.compatible K hK).card_eigenvalues_le hωℋ.isSymplectic x hlam hne

end EvenRank

end SymplecticHaantjesSection

section HaantjesChainSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The transpose action `K^T` of an operator field `K` on a smooth one-form `α`, given pointwise by
`(K^T α)_x(v) = α_x(K_x v)`. -/
def OperatorField.transposeOneForm (K : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) : TauCeti.SmoothForm I M ℝ 1 :=
  ⟨fun x ↦ (α.val x).compContinuousLinearMap (K x), by
    rw [TauCeti.mem_smoothBundleForms, TauCeti.isSmoothBundleForm_def]
    intro x
    rw [contMDiffAt_continuousAlternatingMap_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hα := ((contMDiffAt_continuousAlternatingMap_bundle _).mp (α.contMDiff x)).2
    have hK := ((contMDiffAt_hom_bundle _).mp (K.toSection.contMDiff x)).2
    have hpre := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := ℝ) (E := E) (F := E) (G := ℝ) (ι := Fin 1) ∞
    have hp := (hpre.comp_contMDiffAt hK).clm_apply hα
    refine hp.congr_of_eventuallyEq ?_
    have hmem : (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x :=
      (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
    filter_upwards [hmem] with y hy
    have h := ContinuousAlternatingMap.inCoordinates_compContinuousLinearMap
      (F₁ := E) (F₂ := E) (F₃ := ℝ) (x₀ := x) (z₀ := x) (α.val y) (K y) hy
    ext v
    simpa only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.inCoordinates, OperatorField.toSection_apply,
      Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) x),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousLinearMap.compContinuousAlternatingMap_coe,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.id_apply] using congrArg (fun a ↦ a v) h⟩

@[simp]
theorem OperatorField.transposeOneForm_apply (K : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) (x : M) (v : Fin 1 → TangentSpace I x) :
    (K.transposeOneForm α).val x v = α.val x (fun i ↦ K x (v i)) := by rfl

@[simp]
theorem OperatorField.transposeOneForm_zero_op (α : TauCeti.SmoothForm I M ℝ 1) :
    (0 : OperatorField I M).transposeOneForm α = 0 := by
  ext x v
  rw [transposeOneForm_apply, (α.val x).map_coord_zero 0 (by simp [OperatorField.zero_apply])]
  rfl

@[simp]
theorem OperatorField.transposeOneForm_one_op (α : TauCeti.SmoothForm I M ℝ 1) :
    (1 : OperatorField I M).transposeOneForm α = α := by ext x v; simp

private theorem oneForm_eq_of_fin1 {V : Type*} (v : Fin 1 → V) : v = fun _ ↦ v 0 :=
  funext fun i ↦ congrArg v (Fin.eq_zero i)

theorem OperatorField.transposeOneForm_add_op (K₁ K₂ : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    (K₁ + K₂).transposeOneForm α = K₁.transposeOneForm α + K₂.transposeOneForm α := by
  ext x v
  rw [oneForm_eq_of_fin1 v]
  simp only [transposeOneForm_apply, add_apply, _root_.add_apply]
  rw [fin1_update_eq (K₁ x (v 0)) (K₁ x (v 0) + K₂ x (v 0)), (α.val x).map_update_add,
    ← fin1_update_eq, ← fin1_update_eq]
  rfl

theorem OperatorField.transposeOneForm_smul_op (c : ℝ) (K : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    (c • K).transposeOneForm α = c • K.transposeOneForm α := by
  ext x v
  rw [oneForm_eq_of_fin1 v]
  simp only [transposeOneForm_apply, smul_apply, _root_.smul_apply]
  rw [fin1_update_eq (K x (v 0)) (c • K x (v 0)), (α.val x).map_update_smul, ← fin1_update_eq]
  rfl

theorem OperatorField.transposeOneForm_smul_contMDiffMap_op (f : C^∞⟮I, M; ℝ⟯)
    (K : OperatorField I M) (α : TauCeti.SmoothForm I M ℝ 1) :
    (f • K).transposeOneForm α = TauCeti.SmoothForm.funSMulₗ f (K.transposeOneForm α) := by
  ext x v
  rw [oneForm_eq_of_fin1 v]
  simp only [transposeOneForm_apply, smul_contMDiffMap_apply, _root_.smul_apply,
    TauCeti.SmoothForm.coe_funSMulₗ]
  rw [fin1_update_eq (K x (v 0)) (f x • K x (v 0)), (α.val x).map_update_smul, ← fin1_update_eq]

theorem OperatorField.transposeOneForm_mul_op (K₁ K₂ : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    (K₁ * K₂).transposeOneForm α = K₂.transposeOneForm (K₁.transposeOneForm α) := by
  ext x v; simp [OperatorField.mul_apply]

theorem OperatorField.transposeOneForm_zero (K : OperatorField I M) :
    K.transposeOneForm 0 = 0 := by ext x v; rfl

theorem OperatorField.transposeOneForm_add (K : OperatorField I M)
    (α β : TauCeti.SmoothForm I M ℝ 1) :
    K.transposeOneForm (α + β) = K.transposeOneForm α + K.transposeOneForm β := by ext x v; simp

theorem OperatorField.transposeOneForm_smul (K : OperatorField I M) (c : ℝ)
    (α : TauCeti.SmoothForm I M ℝ 1) :
    K.transposeOneForm (c • α) = c • K.transposeOneForm α := by ext x v; simp

@[simp]
theorem OperatorField.degreeOneEquiv_transposeOneForm (K : OperatorField I M)
    (α : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    TauCeti.SmoothForm.degreeOneEquiv (K.transposeOneForm α) x =
      ContinuousLinearMap.precomp ℝ (K x) (TauCeti.SmoothForm.degreeOneEquiv α x) := by
  ext v
  rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply, OperatorField.transposeOneForm_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply]

private theorem transposeOneForm_sum_smul {ι : Type*} (s : Finset ι)
    (c : ι → C^∞⟮I, M; ℝ⟯) (K : ι → OperatorField I M) (α : TauCeti.SmoothForm I M ℝ 1) :
    (∑ i ∈ s, c i • K i).transposeOneForm α =
      ∑ i ∈ s, TauCeti.SmoothForm.funSMulₗ (c i) ((K i).transposeOneForm α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [OperatorField.transposeOneForm_zero_op]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, OperatorField.transposeOneForm_add_op,
      OperatorField.transposeOneForm_smul_contMDiffMap_op, ih, Finset.sum_insert ha]

private theorem degreeOneEquiv_sum_apply {ι : Type*} (s : Finset ι)
    (α : ι → TauCeti.SmoothForm I M ℝ 1) (x : M) :
    TauCeti.SmoothForm.degreeOneEquiv (∑ i ∈ s, α i) x =
      ∑ i ∈ s, TauCeti.SmoothForm.degreeOneEquiv (α i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ContMDiffSection.coe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, ContMDiffSection.coe_add, Pi.add_apply, ih,
      Finset.sum_insert ha]

/-- A smooth function `H` generates a Haantjes chain of length `m` for a Haantjes algebra `ℋ` if
there exists a `C^∞(M)`-basis `{K₀, ..., K_{m-1}}` of `ℋ` such that each one-form `K_α^T dH` is
closed and the resulting covectors `(K_α^T dH)_x` are pointwise `ℝ`-linearly independent. -/
def GeneratesHaantjesChain [CompleteSpace E] (ℋ : HaantjesAlgebra I M) (m : ℕ)
    (H : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∃ K : Fin m → OperatorField I M,
    ℋ.IsGeneratedByBasis K ∧
    (∀ α : Fin m,
      TauCeti.mextDerivₗ I 1
        ((K α).transposeOneForm (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))) = 0) ∧
    (∀ x : M, LinearIndependent ℝ (fun α : Fin m ↦
      TauCeti.SmoothForm.degreeOneEquiv
        ((K α).transposeOneForm (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))) x))

/-- Unfolding characterization of `GeneratesHaantjesChain`. -/
theorem generatesHaantjesChain_iff [CompleteSpace E] (ℋ : HaantjesAlgebra I M) (m : ℕ)
    (H : C^∞⟮I, M; ℝ⟯) :
    GeneratesHaantjesChain ℋ m H ↔
      ∃ K : Fin m → OperatorField I M,
        ℋ.IsGeneratedByBasis K ∧
        (∀ α : Fin m,
          TauCeti.mextDerivₗ I 1
            ((K α).transposeOneForm
              (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))) = 0) ∧
        (∀ x : M, LinearIndependent ℝ (fun α : Fin m ↦
          TauCeti.SmoothForm.degreeOneEquiv
            ((K α).transposeOneForm
              (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))) x)) :=
  Iff.rfl

/-- The Haantjes codistribution `D_H°(x) = span_ℝ {(K^T dH)_x | K ∈ ℋ}` generated by `H` via
the Haantjes algebra `ℋ`. -/
def haantjesCodistribution [CompleteSpace E] (ℋ : HaantjesAlgebra I M) (H : C^∞⟮I, M; ℝ⟯)
    (x : M) : Submodule ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  Submodule.span ℝ
    { φ | ∃ K ∈ ℋ, φ = TauCeti.SmoothForm.degreeOneEquiv
      (K.transposeOneForm (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H))) x }

/-- Independence of basis: for any generating family `K` of `ℋ` over `C^∞(M)`, the Haantjes
codistribution at `x` equals the real span of `{(K_α^T dH)_x}`. -/
theorem haantjesCodistribution_eq_span_basis [CompleteSpace E] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) {ι : Type*} [Finite ι] {K : ι → OperatorField I M}
    (hK : ℋ.IsGeneratedByBasis K) (x : M) :
    haantjesCodistribution ℋ H x =
      Submodule.span ℝ (Set.range fun α : ι ↦
        TauCeti.SmoothForm.degreeOneEquiv
          ((K α).transposeOneForm (TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H)))
          x) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨L, hL, rfl⟩
    obtain ⟨c, hc, -⟩ := hK.exists_unique_sum hL
    let dH := TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H)
    rw [hc, show TauCeti.mextDerivₗ I 0 (TauCeti.SmoothForm.ofFunction H) = dH from rfl,
      transposeOneForm_sum_smul, degreeOneEquiv_sum_apply]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [TauCeti.SmoothForm.degreeOneEquiv_eq_smul
      (congrFun (TauCeti.SmoothForm.coe_funSMulₗ (c α) ((K α).transposeOneForm dH)) x)]
    exact Submodule.smul_mem _ (c α x) (Submodule.subset_span (Set.mem_range_self α))
  · rintro _ ⟨α, rfl⟩; exact Submodule.subset_span ⟨K α, hK.mem α, rfl⟩

/-- The Haantjes distribution `D_H(x)` annihilated by `haantjesCodistribution`. -/
def haantjesAnnihilatorDistribution [CompleteSpace E] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) : Submodule ℝ (TangentSpace I x) where
  carrier := { v | ∀ φ ∈ haantjesCodistribution ℋ H x, φ v = 0 }
  add_mem' {u v} hu hv φ hφ := by rw [map_add, hu φ hφ, hv φ hφ, add_zero]
  zero_mem' φ _ := map_zero φ
  smul_mem' c v hv φ hφ := by rw [map_smul, hv φ hφ, smul_zero]

@[simp]
theorem mem_haantjesAnnihilatorDistribution [CompleteSpace E] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    v ∈ haantjesAnnihilatorDistribution ℋ H x ↔
      ∀ φ ∈ haantjesCodistribution ℋ H x, φ v = 0 := Iff.rfl

/-- **Corollary 1 (Codistribution invariance)**: for every `K ∈ ℋ`, the Haantjes codistribution
`D_H°` is invariant under the transpose `K^T`. -/
theorem haantjesCodistribution_map_precomp_le [CompleteSpace E] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) {K : OperatorField I M} (hK : K ∈ ℋ) (x : M) :
    (haantjesCodistribution ℋ H x).map
        (ContinuousLinearMap.precomp ℝ (K x)).toLinearMap ≤
      haantjesCodistribution ℋ H x := by
  rw [Submodule.map_le_iff_le_comap, haantjesCodistribution, Submodule.span_le]
  rintro _ ⟨L, hL, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    ← OperatorField.degreeOneEquiv_transposeOneForm, ← OperatorField.transposeOneForm_mul_op]
  exact Submodule.subset_span ⟨L * K, ℋ.mul_mem hL hK, rfl⟩

/-- A function generating a Haantjes chain satisfies the codistribution invariance condition. -/
theorem GeneratesHaantjesChain.codistribution_invariant [CompleteSpace E]
    {ℋ : HaantjesAlgebra I M} {m : ℕ} {H : C^∞⟮I, M; ℝ⟯}
    (_ : GeneratesHaantjesChain ℋ m H) {K : OperatorField I M} (hK : K ∈ ℋ) (x : M) :
    (haantjesCodistribution ℋ H x).map
        (ContinuousLinearMap.precomp ℝ (K x)).toLinearMap ≤
      haantjesCodistribution ℋ H x :=
  haantjesCodistribution_map_precomp_le ℋ H hK x

/-- Dual invariance on the annihilator distribution: for every `K ∈ ℋ`, `K_x` preserves
`haantjesAnnihilatorDistribution ℋ H x`. -/
theorem haantjesAnnihilatorDistribution_invariant [CompleteSpace E] (ℋ : HaantjesAlgebra I M)
    (H : C^∞⟮I, M; ℝ⟯) {K : OperatorField I M} (hK : K ∈ ℋ) (x : M) :
    (haantjesAnnihilatorDistribution ℋ H x).map (K x).toLinearMap ≤
      haantjesAnnihilatorDistribution ℋ H x := by
  rintro _ ⟨v, hv, rfl⟩ φ hφ
  exact hv _ (haantjesCodistribution_map_precomp_le ℋ H hK x ⟨φ, hφ, rfl⟩)

end HaantjesChainSection

section PhaseSpaceWitness

private def phaseSpaceBasis (n : ℕ) :
    Module.Basis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private def phaseSpacePairBasis (n : ℕ) (α : Fin n) :
    OperatorField 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  diagonalOperator (phaseSpaceBasis n)
    (Sum.elim (fun j ↦ if j = α then 1 else 0) (fun j ↦ if j = α then 1 else 0))

private theorem phaseSpacePairBasis_apply_ts_inl (n : ℕ) (α j : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseSpacePairBasis n α x (ts x (phaseSpaceBasis n (Sum.inl j))) =
      if j = α then ts x (phaseSpaceBasis n (Sum.inl j)) else 0 := by
  rw [phaseSpacePairBasis, diagonalOperator_apply_ts, Sum.elim_inl]
  split_ifs with h <;> simp [h]

private theorem phaseSpacePairBasis_apply_ts_inr (n : ℕ) (α j : Fin n)
    (x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseSpacePairBasis n α x (ts x (phaseSpaceBasis n (Sum.inr j))) =
      if j = α then ts x (phaseSpaceBasis n (Sum.inr j)) else 0 := by
  rw [phaseSpacePairBasis, diagonalOperator_apply_ts, Sum.elim_inr]
  split_ifs with h <;> simp [h]

private theorem phaseSpacePairBasis_apply_fst_snd (n : ℕ) (α : Fin n)
    (x u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (phaseSpacePairBasis n α x (ts x u)) =
      (EuclideanSpace.single α (u.1 α), EuclideanSpace.single α (u.2 α)) := by
  let V := EuclideanSpace ℝ (Fin n)
  have h1 : u.1 = ∑ j : Fin n, u.1 j • EuclideanSpace.basisFun (Fin n) ℝ j := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr u.1).symm
  have h2 : u.2 = ∑ j : Fin n, u.2 j • EuclideanSpace.basisFun (Fin n) ℝ j := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr u.2).symm
  have hu : u = ∑ j : Fin n, u.1 j • phaseSpaceBasis n (Sum.inl j) +
      ∑ j : Fin n, u.2 j • phaseSpaceBasis n (Sum.inr j) := by
    apply Prod.ext
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp only [Prod.smul_fst, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, smul_zero, Finset.sum_const_zero, add_zero]
      exact h1
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp only [Prod.smul_snd, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inl,
        Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, smul_zero, Finset.sum_const_zero, zero_add]
      exact h2
  have hts : ts x u =
      ∑ j : Fin n, u.1 j • ts x (phaseSpaceBasis n (Sum.inl j)) +
      ∑ j : Fin n, u.2 j • ts x (phaseSpaceBasis n (Sum.inr j)) := by
    conv_lhs => rw [hu]
    dsimp only [ts]
    rw [map_add, map_sum, map_sum]
    simp_rw [map_smul]
  rw [hts, map_add, map_sum, map_sum]
  simp only [map_smul, phaseSpacePairBasis_apply_ts_inl, phaseSpacePairBasis_apply_ts_inr]
  have s1 : (∑ j : Fin n, u.1 j •
      if j = α then phaseSpaceBasis n (Sum.inl j) else 0) =
      (EuclideanSpace.single α (u.1 α), (0 : V)) := by
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply]
      apply Prod.ext
      · ext k
        change u.1 α * (EuclideanSpace.basisFun (Fin n) ℝ α) k =
          EuclideanSpace.single α (u.1 α) k
        rw [EuclideanSpace.basisFun_apply]
        simp [PiLp.single_apply]
      · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ α) h
  have s2 : (∑ j : Fin n, u.2 j •
      if j = α then phaseSpaceBasis n (Sum.inr j) else 0) =
      ((0 : V), EuclideanSpace.single α (u.2 α)) := by
    rw [Finset.sum_eq_single α]
    · simp only [↓reduceIte, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inr,
        Function.comp_apply, LinearMap.inr_apply]
      apply Prod.ext
      · simp
      · ext k
        change u.2 α * (EuclideanSpace.basisFun (Fin n) ℝ α) k =
          EuclideanSpace.single α (u.2 α) k
        rw [EuclideanSpace.basisFun_apply]
        simp [PiLp.single_apply]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ α) h
  have hite : ∀ (p : Prop) [Decidable p] (w : V × V),
      NormedSpace.fromTangentSpace (𝕜 := ℝ) x (if p then ts x w else 0) =
        if p then w else 0 := fun p _ w ↦ by
    split_ifs
    · exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply w
    · exact map_zero _
  rw [map_add, map_sum, map_sum]
  simp_rw [map_smul, hite]
  rw [s1, s2, Prod.mk_add_mk, add_zero, zero_add]

/-- The rank-`n` Abelian Haantjes algebra on the standard symplectic phase space
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` generated by coordinate projections onto the
`n` canonical conjugate pairs `(q_α, p_α)`. -/
@[expose] def phaseSpaceHaantjesAlgebra (n : ℕ) :
    HaantjesAlgebra 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  toSubalgebra :=
    { carrier := { K | ∃ lam : Fin n →
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); ℝ⟯,
        K = diagonalOperator
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.prod
            (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
          (Sum.elim lam lam) }
      mul_mem' := by
        rintro _ _ ⟨lam₁, rfl⟩ ⟨lam₂, rfl⟩
        refine ⟨lam₁ * lam₂, ?_⟩
        rw [diagonalOperator_mul]; congr 1; ext j; rcases j with j | j <;> rfl
      one_mem' := ⟨fun _ ↦ 1, by
        rw [← diagonalOperator_one (phaseSpaceBasis n)]
        congr 1; ext j; rcases j with j | j <;> rfl⟩
      add_mem' := by
        rintro _ _ ⟨lam₁, rfl⟩ ⟨lam₂, rfl⟩
        refine ⟨lam₁ + lam₂, ?_⟩
        rw [diagonalOperator_add]; congr 1; ext j; rcases j with j | j <;> rfl
      zero_mem' := by
        refine ⟨0, operatorField_ext_basis (phaseSpaceBasis n) fun x j ↦ ?_⟩
        dsimp only [phaseSpaceBasis]
        rw [OperatorField.zero_apply, zero_apply, diagonalOperator_apply_ts]
        rcases j with j | j <;> simp
      algebraMap_mem' := by
        intro f
        refine ⟨fun _ ↦ f, operatorField_ext_basis (phaseSpaceBasis n) fun x j ↦ ?_⟩
        dsimp only [phaseSpaceBasis]
        rw [Algebra.algebraMap_eq_smul_one, OperatorField.smul_contMDiffMap_apply, smul_apply,
          OperatorField.one_apply, ContinuousLinearMap.id_apply, diagonalOperator_apply_ts]
        rcases j with j | j <;> rfl }
  isHaantjesOperator_mem' := by
    rintro K ⟨lam, rfl⟩
    exact isHaantjesOperator_diagonalOperator (phaseSpaceBasis n) (Sum.elim lam lam)

/-- The canonical phase-space Haantjes algebra together with the constant standard symplectic
form defines a symplectic-Haantjes (`ωℋ`) manifold structure on `ℝ²ⁿ`. -/
theorem isSymplecticHaantjes_phaseSpaceHaantjesAlgebra (n : ℕ) :
    IsSymplecticHaantjes
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
      (phaseSpaceHaantjesAlgebra n) where
  isSymplectic := TauCeti.SymplecticForm.isSymplectic_constSmooth _
  isAbelian := by
    rintro _ ⟨lam₁, rfl⟩ _ ⟨lam₂, rfl⟩
    exact diagonalOperator_commute (phaseSpaceBasis n) (Sum.elim lam₁ lam₁) (Sum.elim lam₂ lam₂)
  compatible := by
    rintro _ ⟨lam, rfl⟩ x u v
    let K := diagonalOperator (phaseSpaceBasis n) (Sum.elim lam lam)
    let ω₀ := TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
    change ω₀.constSmooth.eval₂ x u (K x v) = ω₀.constSmooth.eval₂ x (K x u) v
    rw [TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply,
      TauCeti.SymplecticForm.fromTangentSpace_constSmooth_apply]
    have hbasis (a b : Fin n ⊕ Fin n) :
        ω₀ (phaseSpaceBasis n a)
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x (phaseSpaceBasis n b)))) =
          ω₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x (phaseSpaceBasis n a))))
            (phaseSpaceBasis n b) := by
      rw [diagonalOperator_apply_ts, diagonalOperator_apply_ts]
      dsimp only [ts]
      simp_rw [map_smul, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply]
      simp only [smul_eq_mul]
      have h_inl_inl (i j : Fin n) :
          ω₀.toBilinForm (phaseSpaceBasis n (Sum.inl i)) (phaseSpaceBasis n (Sum.inl j)) = 0 := by
        simp [ω₀, phaseSpaceBasis, Module.Basis.prod_apply]
      have h_inr_inr (i j : Fin n) :
          ω₀.toBilinForm (phaseSpaceBasis n (Sum.inr i)) (phaseSpaceBasis n (Sum.inr j)) = 0 := by
        simp [ω₀, phaseSpaceBasis, Module.Basis.prod_apply]
      have h_inner (i j : Fin n) :
          ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
            if i = j then 1 else 0 := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial, PiLp.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have h_inl_inr (i j : Fin n) :
          ω₀.toBilinForm (phaseSpaceBasis n (Sum.inl i)) (phaseSpaceBasis n (Sum.inr j)) =
            if i = j then 1 else 0 := by
        simp only [ω₀, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
          Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
          TauCeti.stdSymplecticForm_apply, inner_zero_right, sub_zero,
          OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        exact h_inner i j
      have h_inr_inl (i j : Fin n) :
          ω₀.toBilinForm (phaseSpaceBasis n (Sum.inr i)) (phaseSpaceBasis n (Sum.inl j)) =
            if i = j then -1 else 0 := by
        simp only [ω₀, phaseSpaceBasis, Module.Basis.prod_apply, Sum.elim_inr, Sum.elim_inl,
          Function.comp_apply, LinearMap.inr_apply, LinearMap.inl_apply,
          TauCeti.stdSymplecticForm_apply, inner_zero_right, zero_sub,
          OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        rw [h_inner i j]
        split_ifs <;> simp
      change (Sum.elim lam lam b) x *
          ω₀.toBilinForm (phaseSpaceBasis n a) (phaseSpaceBasis n b) =
        (Sum.elim lam lam a) x *
          ω₀.toBilinForm (phaseSpaceBasis n a) (phaseSpaceBasis n b)
      rcases a with i | i <;> rcases b with j | j
      · simp [h_inl_inl i j]
      · simp only [Sum.elim_inl, Sum.elim_inr, h_inl_inr i j]
        split_ifs with hij <;> simp [hij]
      · simp only [Sum.elim_inr, Sum.elim_inl, h_inr_inl i j]
        split_ifs with hij <;> simp [hij]
      · simp [h_inr_inr i j]
    let u' := NormedSpace.fromTangentSpace (𝕜 := ℝ) x u
    let v' := NormedSpace.fromTangentSpace (𝕜 := ℝ) x v
    have hu' : u' = ∑ a, (phaseSpaceBasis n).coord a u' • phaseSpaceBasis n a :=
      ((phaseSpaceBasis n).sum_repr u').symm
    have hv' : v' = ∑ b, (phaseSpaceBasis n).coord b v' • phaseSpaceBasis n b :=
      ((phaseSpaceBasis n).sum_repr v').symm
    have hK_ts (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) x) :
        K x w = K x (ts x (NormedSpace.fromTangentSpace (𝕜 := ℝ) x w)) :=
      congrArg (K x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm_apply_apply w).symm
    rw [hK_ts u, hK_ts v]
    change ω₀ u' (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x v'))) =
      ω₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x u'))) v'
    have hexpL :
        ω₀ u' (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x v'))) =
          ∑ a, (phaseSpaceBasis n).coord a u' *
            ∑ b, (phaseSpaceBasis n).coord b v' *
              ω₀ (phaseSpaceBasis n a)
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
                  (K x (ts x (phaseSpaceBasis n b)))) := by
      conv_lhs => rw [hu']
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
      conv_lhs => rw [hv']
      dsimp only [ts]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hexpR :
        ω₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x (K x (ts x u'))) v' =
          ∑ a, (phaseSpaceBasis n).coord a u' *
            ∑ b, (phaseSpaceBasis n).coord b v' *
              ω₀ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x
                  (K x (ts x (phaseSpaceBasis n a))))
                (phaseSpaceBasis n b) := by
      conv_lhs => rw [hu']
      dsimp only [ts]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
      conv_lhs => rw [hv']
      simp only [map_sum, map_smul, smul_eq_mul]
    rw [hexpL, hexpR]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
    exact congrArg _ (hbasis a b)

private theorem phaseSpaceHaantjesAlgebra_isGeneratedByBasis (n : ℕ) :
    (phaseSpaceHaantjesAlgebra n).IsGeneratedByBasis (phaseSpacePairBasis n) := by
  refine ⟨?_, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc α hα
    ext x
    have h0 := congrArg (fun K : OperatorField _ _ ↦ K x (ts x (phaseSpaceBasis n (Sum.inl α)))) hc
    rw [operatorField_sum_apply, sum_apply, OperatorField.zero_apply, zero_apply] at h0
    simp only [OperatorField.smul_contMDiffMap_apply, smul_apply,
      phaseSpacePairBasis_apply_ts_inl] at h0
    rw [Finset.sum_eq_single α] at h0
    · simp only [↓reduceIte] at h0
      dsimp only [ts] at h0
      have h0' := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) h0
      rw [map_smul, map_zero,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).apply_symm_apply] at h0'
      exact (smul_eq_zero.mp h0').resolve_right ((phaseSpaceBasis n).ne_zero (Sum.inl α))
    · intro β _ hβα; simp [hβα.symm]
    · intro hnα; exact absurd hα hnα
  · rintro _ ⟨α, rfl⟩
    exact ⟨fun j ↦ if j = α then 1 else 0, rfl⟩
  · rintro _ ⟨lam, rfl⟩
    have hsum : diagonalOperator (phaseSpaceBasis n) (Sum.elim lam lam) =
        ∑ α : Fin n, lam α • phaseSpacePairBasis n α := by
      refine operatorField_ext_basis (phaseSpaceBasis n) fun x j ↦ ?_
      rw [diagonalOperator_apply_ts, operatorField_sum_apply, sum_apply]
      simp only [OperatorField.smul_contMDiffMap_apply, smul_apply]
      rcases j with j | j
      · simp only [Sum.elim_inl, phaseSpacePairBasis_apply_ts_inl]
        rw [Finset.sum_eq_single j]
        · simp
        · intro α _ hαj; simp [hαj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · simp only [Sum.elim_inr, phaseSpacePairBasis_apply_ts_inr]
        rw [Finset.sum_eq_single j]
        · simp
        · intro α _ hαj; simp [hαj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    change diagonalOperator (phaseSpaceBasis n) (Sum.elim lam lam) ∈ _
    rw [hsum]
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ (lam α) (Submodule.subset_span (Set.mem_range_self α))

/-- Concrete witness on standard symplectic phase space: the separable Hamiltonian
`H(q, p) = ∑ α, (p_α + q_α²)` generates a Haantjes chain of length `n` for
`phaseSpaceHaantjesAlgebra n`, satisfying both the symplectic-Haantjes compatibility and the
Haantjes chain conditions. -/
theorem exists_generatesHaantjesChain_phaseSpace (n : ℕ) :
    ∃ H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n); ℝ⟯,
      IsSymplecticHaantjes
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth
        (phaseSpaceHaantjesAlgebra n) ∧
      GeneratesHaantjesChain (phaseSpaceHaantjesAlgebra n) n H := by
  let V := EuclideanSpace ℝ (Fin n)
  let I₀ := 𝓘(ℝ, V × V)
  let Lq (α : Fin n) : (V × V) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).comp (ContinuousLinearMap.fst ℝ V V)
  let Lp (α : Fin n) : (V × V) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).comp (ContinuousLinearMap.snd ℝ V V)
  let hpart (α : Fin n) : C^∞⟮I₀, V × V; ℝ⟯ :=
    ⟨fun z ↦ z.2 α + (z.1 α) ^ 2,
      ((Lp α).contDiff.contMDiff).add (((Lq α).contDiff.pow 2).contMDiff)⟩
  let H : C^∞⟮I₀, V × V; ℝ⟯ := ∑ α : Fin n, hpart α
  have hpart_deriv (α : Fin n) (z : V × V) :
      HasFDerivAt (hpart α) (Lp α + (2 * z.1 α) • Lq α) z := by
    have hp : HasFDerivAt (fun y : V × V ↦ y.2 α) (Lp α) z := (Lp α).hasFDerivAt
    have hq : HasFDerivAt (fun y : V × V ↦ (y.1 α) ^ 2) ((2 * z.1 α) • Lq α) z := by
      have hm := ((Lq α).hasFDerivAt (x := z)).mul ((Lq α).hasFDerivAt (x := z))
      change HasFDerivAt (⇑(Lq α) * ⇑(Lq α)) (z.1 α • Lq α + z.1 α • Lq α) z at hm
      have hderiv : z.1 α • Lq α + z.1 α • Lq α = (2 * z.1 α) • Lq α := by
        rw [← add_smul, ← two_mul]
      rw [hderiv] at hm
      exact hm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ sq (y.1 α))
    exact (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hH_deriv (z : V × V) :
      HasFDerivAt H (∑ β : Fin n, (Lp β + (2 * z.1 β) • Lq β)) z := by
    have hcoe : (H : V × V → ℝ) = fun y ↦ ∑ β : Fin n, hpart β y := by
      funext y
      have hs : ∀ s : Finset (Fin n), (∑ β ∈ s, hpart β : C^∞⟮I₀, V × V; ℝ⟯) y =
          ∑ β ∈ s, hpart β y := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ContMDiffMap.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
      exact hs Finset.univ
    rw [hcoe]
    exact HasFDerivAt.fun_sum fun β _ ↦ hpart_deriv β z
  have hchain_eq (α : Fin n) :
      (phaseSpacePairBasis n α).transposeOneForm
        (TauCeti.mextDerivₗ I₀ 0 (TauCeti.SmoothForm.ofFunction H)) =
      TauCeti.mextDerivₗ I₀ 0 (TauCeti.SmoothForm.ofFunction (hpart α)) := by
    ext z v
    rw [oneForm_eq_of_fin1 v, OperatorField.transposeOneForm_apply]
    have heq : (fun _ : Fin 1 ↦ phaseSpacePairBasis n α z (v 0)) =
        ![phaseSpacePairBasis n α z (v 0)] := by ext i; fin_cases i; rfl
    have heqv : (fun _ : Fin 1 ↦ v 0) = ![v 0] := by ext i; fin_cases i; rfl
    rw [heq, heqv, TauCeti.mextDerivₗ_zero_apply, TauCeti.mextDerivₗ_zero_apply]
    dsimp only [I₀]
    simp only [TauCeti.SmoothForm.ofFunction_apply_zero, TauCeti.mvfderiv_eq_fderiv_apply]
    rw [(hH_deriv z).fderiv, (hpart_deriv α z).fderiv]
    have hkv' :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) z (phaseSpacePairBasis n α z (v 0)) =
          (EuclideanSpace.single α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z (v 0)).1 α),
           EuclideanSpace.single α ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z (v 0)).2 α)) := by
      have hkv := phaseSpacePairBasis_apply_fst_snd n α z
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (v 0))
      have hkv0 : ts z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (v 0)) = v 0 :=
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm_apply_apply (v 0)
      rwa [hkv0] at hkv
    change (∑ β : Fin n, (Lp β + (2 * z.1 β) • Lq β))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (phaseSpacePairBasis n α z (v 0))) =
      (Lp α + (2 * z.1 α) • Lq α) (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (v 0))
    rw [hkv', sum_apply]
    simp only [add_apply, smul_apply, smul_eq_mul, Lq, Lp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj]
    rw [Finset.sum_eq_single α]
    · simp only [PiLp.single_apply, ↓reduceIte]
    · intro β _ hβα; simp [hβα.symm]
    · intro hna; exact absurd (Finset.mem_univ α) hna
  refine ⟨H, isSymplecticHaantjes_phaseSpaceHaantjesAlgebra n,
    phaseSpacePairBasis n, phaseSpaceHaantjesAlgebra_isGeneratedByBasis n, ?_, ?_⟩
  · intro α
    rw [hchain_eq α]
    have hsq := LinearMap.congr_fun
      (TauCeti.mextDerivₗ_comp_mextDerivₗ (M := V × V) (F := ℝ) I₀ 0)
      (TauCeti.SmoothForm.ofFunction (hpart α))
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using hsq
  · intro z
    rw [Fintype.linearIndependent_iff]
    intro c hc α
    let vα : TangentSpace I₀ z :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (0, EuclideanSpace.single α (1 : ℝ))
    have h0 : ∑ β : Fin n, c β * TauCeti.SmoothForm.degreeOneEquiv
          ((phaseSpacePairBasis n β).transposeOneForm
            (TauCeti.mextDerivₗ I₀ 0 (TauCeti.SmoothForm.ofFunction H))) z vα = 0 := by
      have hcongr := congrArg (fun f : TangentSpace I₀ z →L[ℝ] ℝ ↦ f vα) hc
      simpa only [sum_apply, smul_apply, smul_eq_mul, zero_apply] using hcongr
    have hval (β : Fin n) :
        TauCeti.SmoothForm.degreeOneEquiv ((phaseSpacePairBasis n β).transposeOneForm
          (TauCeti.mextDerivₗ I₀ 0 (TauCeti.SmoothForm.ofFunction H))) z vα =
          if α = β then 1 else 0 := by
      rw [hchain_eq β, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
        TauCeti.mextDerivₗ_zero_apply]
      dsimp only [I₀]
      simp only [TauCeti.SmoothForm.ofFunction_apply_zero, TauCeti.mvfderiv_eq_fderiv_apply]
      rw [(hpart_deriv β z).fderiv]
      change (Lp β + (2 * z.1 β) • Lq β)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z vα) = if α = β then 1 else 0
      dsimp only [vα]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      simp only [add_apply, smul_apply, smul_eq_mul, Lq, Lp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj,
        PiLp.zero_apply, mul_zero, add_zero, PiLp.single_apply, eq_comm]
    simp_rw [hval] at h0
    rw [Finset.sum_eq_single α] at h0
    · simpa using h0
    · intro β _ hβα; simp [Ne.symm hβα]
    · intro hna; exact absurd (Finset.mem_univ α) hna

end PhaseSpaceWitness

end Haantjes
