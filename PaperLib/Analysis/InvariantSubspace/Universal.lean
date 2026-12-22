module

public import PaperLib.Analysis.Fredholm.SemiFredholm

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Restrict

/-!
# Universal Operators, the Invariant Subspace Problem, and Caradus–Pozzi Criteria

This module develops closed and minimal invariant subspaces, the open Hilbert-space invariant
subspace problem (`HilbertSpaceISP`), Rota universal operators, Rota's infinite-multiplicity
backward shift, and the Caradus and Pozzi universality criteria on separable infinite-dimensional
complex Hilbert spaces:

1. **Separable Hilbert space classification** (`exists_linearIsometryEquiv_lp_nat`, building on
   `TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension`).
2. **Closed invariant subspaces, restrictions, cyclic subspaces, and minimality**
   (`IsClosedInvariantSubspace`, `IsProperNonzeroClosedInvariant`, `IsMinimalInvariantSubspace`,
   `closedCyclicSubspace`, over `ContinuousLinearMap.restrict`).
3. **The Hilbert-space invariant subspace problem** (`HilbertSpaceISP`,
   `hilbertSpaceISP_iff_forall_separable`, (under standard Lean axioms) `Prop` with conditional
   equivalences).
4. **Rota universal operators, inheritance, and obstructions** (`IsUniversal`,
   `hilbertSpaceISP_iff_minimal_finrank_one`, `not_hilbertSpaceISP_iff_exists_infinite_minimal`,
   `IsUniversal.of_restrict`, `IsUniversal.not_finiteDimensional_ker`,
   `IsUniversal.not_isCompactOperator`, `IsUniversal.not_isUpperSemiFredholm`).
5. **Rota's backward shift and Caradus–Pozzi criteria** (`rotaBackwardShift`, `rotaForwardShift`,
   `InCaradusClass`, `InCaradusPozziClass`, `InCaradusClass.isUniversal`,
   `InCaradusPozziClass.isUniversal`, `isUniversal_rotaBackwardShift`).

## Main declarations

- `ContinuousLinearMap.exists_linearIsometryEquiv_lp_nat`
- `ContinuousLinearMap.IsClosedInvariantSubspace`,
  `ContinuousLinearMap.IsProperNonzeroClosedInvariant`,
  `ContinuousLinearMap.IsMinimalInvariantSubspace`, `ContinuousLinearMap.closedCyclicSubspace`
- `ContinuousLinearMap.HilbertSpaceISP`, `ContinuousLinearMap.hilbertSpaceISP_iff_forall_separable`
- `ContinuousLinearMap.IsUniversal`, `ContinuousLinearMap.hilbertSpaceISP_iff_minimal_finrank_one`,
  `ContinuousLinearMap.not_hilbertSpaceISP_iff_exists_infinite_minimal`,
  `ContinuousLinearMap.IsUniversal.of_restrict`
- `ContinuousLinearMap.rotaBackwardShift`, `ContinuousLinearMap.rotaForwardShift`,
  `ContinuousLinearMap.InCaradusClass`, `ContinuousLinearMap.InCaradusPozziClass`,
  `ContinuousLinearMap.InCaradusClass.isUniversal`,
  `ContinuousLinearMap.InCaradusPozziClass.isUniversal`

## References

* João Carmo, Ben-Hur Eidt, Waleed Noor, *Universal operators: topology and consequences of ISP
  failure*, arXiv:2610.22694 (2026) (source licensed under CC BY 4.0).
-/

open Module Submodule Topology TopologicalSpace Filter
open scoped ENNReal NNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap
@[expose] public noncomputable section

/-! ### 1. Separable Infinite-Dimensional Complex Hilbert Spaces -/

section SeparableHilbert

private lemma separableSpace_subtype {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    (s : Set E) : SeparableSpace s := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E; infer_instance

/-- Every separable infinite-dimensional complex Hilbert space is linearly isometrically
equivalent to $\ell^2(\mathbb{N}; \mathbb{C})$. -/
theorem exists_linearIsometryEquiv_l2 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff.mpr ⟨inferInstance, hinf⟩

/-- $\ell^2(\mathbb{N}; \mathbb{C})$ is separable. -/
theorem separableSpace_lp_nat : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
  lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)

/-- $\ell^2(\mathbb{N}; \mathbb{C})$ is infinite-dimensional over $\mathbb{C}$. -/
theorem not_finiteDimensional_lp_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  lp.not_finite

/-- For any separable infinite-dimensional complex Hilbert space $H$, $\ell^2(\mathbb{N}; H)$ is
separable and infinite-dimensional, and is linearly isometrically equivalent to $H$. -/
theorem exists_linearIsometryEquiv_lp_nat (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) :
    Nonempty (H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ H) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf' : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ H) 2) := fun hfin ↦ by
    have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ H) 2) := hfin
    exact hinf (Module.Finite.of_injective
      (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 0).toLinearMap
      (lp.isometry_single (E := fun _ : ℕ ↦ H) 0).injective)
  exact TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional hinf hinf'

end SeparableHilbert

/-! ### 2. Closed Invariant Subspaces, Restriction, Cyclic Subspaces, and Minimality -/

section InvariantSubspaces
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A submodule $M$ of a complex normed space $E$ is a *closed invariant subspace* for
$T \in \mathcal{B}(E)$ if $M$ is closed in $E$ and $T(M) \subseteq M$. -/
def IsClosedInvariantSubspace (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  IsClosed (M : Set E) ∧ M ∈ Module.End.invtSubmodule T.toLinearMap

/-- Definitional unfolding of `IsClosedInvariantSubspace`. -/
theorem isClosedInvariantSubspace_def (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsClosedInvariantSubspace T M =
      (IsClosed (M : Set E) ∧ M ∈ Module.End.invtSubmodule T.toLinearMap) := rfl

@[simp, grind =] theorem isClosedInvariantSubspace_iff (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsClosedInvariantSubspace T M ↔
      IsClosed (M : Set E) ∧ M ∈ Module.End.invtSubmodule T.toLinearMap := Iff.rfl

/-- The whole space $\top$ is a closed invariant subspace for every bounded operator. -/
theorem isClosedInvariantSubspace_top (T : E →L[ℂ] E) :
    IsClosedInvariantSubspace T ⊤ := ⟨isClosed_univ, Module.End.invtSubmodule.top_mem _⟩

/-- The zero subspace $\bot$ is a closed invariant subspace for every bounded operator. -/
theorem isClosedInvariantSubspace_bot (T : E →L[ℂ] E) :
    IsClosedInvariantSubspace T ⊥ := ⟨isClosed_singleton, Module.End.invtSubmodule.bot_mem _⟩

/-- The intersection of two closed invariant subspaces is a closed invariant subspace. -/
theorem IsClosedInvariantSubspace.inf {T : E →L[ℂ] E} {M N : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) (hN : IsClosedInvariantSubspace T N) :
    IsClosedInvariantSubspace T (M ⊓ N) :=
  ⟨hM.1.inter hN.1, Module.End.invtSubmodule.inf_mem hM.2 hN.2⟩

/-- An arbitrary intersection of closed invariant subspaces is a closed invariant subspace. -/
theorem IsClosedInvariantSubspace.iInf {ι : Sort*} {T : E →L[ℂ] E} {M : ι → Submodule ℂ E}
    (hM : ∀ i, IsClosedInvariantSubspace T (M i)) :
    IsClosedInvariantSubspace T (⨅ i, M i) :=
  ⟨by rw [Submodule.coe_iInf]; exact isClosed_iInter fun i ↦ (hM i).1, fun _ hx ↦ by
    rw [Submodule.mem_comap, Submodule.mem_iInf]
    exact fun i ↦ (hM i).2 ((Submodule.mem_iInf M).mp hx i)⟩

/-- The topological closure of any $T$-invariant submodule is a closed $T$-invariant subspace. -/
theorem IsClosedInvariantSubspace.topologicalClosure {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : M ∈ Module.End.invtSubmodule T.toLinearMap) :
    IsClosedInvariantSubspace T M.topologicalClosure :=
  ⟨M.isClosed_topologicalClosure, fun x hx ↦
    ((image_closure_subset_closure_image T.continuous).trans (closure_minimal
      (fun _ ⟨_, hy, hy'⟩ ↦ hy' ▸ subset_closure (hM hy)) isClosed_closure)) ⟨x, hx, rfl⟩⟩

/-- A closed $T$-invariant subspace is also closed $(c \cdot T)$-invariant for any scalar $c$. -/
theorem IsClosedInvariantSubspace.smul {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) (c : ℂ) : IsClosedInvariantSubspace (c • T) M :=
  ⟨hM.1, fun _ hx ↦ M.smul_mem c (hM.2 hx)⟩

/-- Scaling by a nonzero scalar preserves closed invariant subspaces. -/
theorem isClosedInvariantSubspace_smul_iff {T : E →L[ℂ] E} {M : Submodule ℂ E}
    {c : ℂ} (hc : c ≠ 0) :
    IsClosedInvariantSubspace (c • T) M ↔ IsClosedInvariantSubspace T M :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Shifting by a scalar multiple of the identity preserves closed invariant subspaces. -/
theorem isClosedInvariantSubspace_add_smul_id_iff {T : E →L[ℂ] E} {M : Submodule ℂ E} (c : ℂ) :
    IsClosedInvariantSubspace (c • ContinuousLinearMap.id ℂ E + T) M ↔
      IsClosedInvariantSubspace T M := by
  refine and_congr Iff.rfl ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : c • x + T x ∈ M := by simpa using h hx
    simpa [Submodule.mem_comap] using M.sub_mem hmem (M.smul_mem c hx)
  · simpa [Submodule.mem_comap] using M.add_mem (M.smul_mem c hx) (h hx)

/-- Subtracting a scalar multiple of the identity preserves closed invariant subspaces. -/
theorem isClosedInvariantSubspace_sub_smul_id_iff {T : E →L[ℂ] E} {M : Submodule ℂ E} (c : ℂ) :
    IsClosedInvariantSubspace (T - c • ContinuousLinearMap.id ℂ E) M ↔
      IsClosedInvariantSubspace T M := by
  have h : T - c • ContinuousLinearMap.id ℂ E = (-c) • ContinuousLinearMap.id ℂ E + T := by
    ext x; simp [sub_eq_add_neg, add_comm]
  rw [h, isClosedInvariantSubspace_add_smul_id_iff]

/-- If `e : E ≃L[ℂ] F` intertwines `T ∘ e = e ∘ S`, then `T^n = e ∘ S^n ∘ e⁻¹` for all `n`. -/
theorem pow_conj_of_intertwine {S : E →L[ℂ] E} {T : F →L[ℂ] F} (e : E ≃L[ℂ] F)
    (hinter : T.comp e.toContinuousLinearMap = e.toContinuousLinearMap.comp S) (n : ℕ) :
    T ^ n = e.toContinuousLinearMap.comp ((S ^ n).comp e.symm.toContinuousLinearMap) := by
  have hpow : (T ^ n).comp e.toContinuousLinearMap = e.toContinuousLinearMap.comp (S ^ n) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      calc (T ^ (n + 1)).comp e.toContinuousLinearMap
          = T.comp ((T ^ n).comp e.toContinuousLinearMap) := by
            ext x; simp [pow_succ', mul_apply_eq_comp]
        _ = (T.comp e.toContinuousLinearMap).comp (S ^ n) := by rw [ih]; rfl
        _ = e.toContinuousLinearMap.comp (S ^ (n + 1)) := by
            rw [hinter]; ext x; simp [pow_succ', mul_apply_eq_comp]
  ext y; simpa using congrArg (fun f : E →L[ℂ] F ↦ f (e.symm y)) hpow

/-- Bounded invertibility transfers across continuous linear similarity `T ∘ e = e ∘ S`. -/
theorem isUnit_of_conj {S : E →L[ℂ] E} {T : F →L[ℂ] F} (e : E ≃L[ℂ] F) (hS : IsUnit S)
    (hconj : T.comp e.toContinuousLinearMap = e.toContinuousLinearMap.comp S) : IsUnit T := by
  rcases hS with ⟨u, rfl⟩
  let uinv : E →L[ℂ] E := (↑u⁻¹ : E →L[ℂ] E)
  let Tinv : F →L[ℂ] F := e.toContinuousLinearMap.comp (uinv.comp e.symm.toContinuousLinearMap)
  have hT_eq : T =
      e.toContinuousLinearMap.comp ((u : E →L[ℂ] E).comp e.symm.toContinuousLinearMap) := by
    ext y; simpa using congrArg (fun f : E →L[ℂ] F ↦ f (e.symm y)) hconj
  refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
  · ext y
    have hmul : (u : E →L[ℂ] E) (uinv (e.symm y)) = e.symm y := by
      simpa using (congrArg (fun f : E →L[ℂ] E ↦ f (e.symm y)) u.mul_inv :
        ((u : E →L[ℂ] E).comp uinv) (e.symm y) = (ContinuousLinearMap.id ℂ E) (e.symm y))
    simp [hT_eq, Tinv, hmul]
  · ext y
    have hmul : uinv ((u : E →L[ℂ] E) (e.symm y)) = e.symm y := by
      simpa using (congrArg (fun f : E →L[ℂ] E ↦ f (e.symm y)) u.inv_mul :
        (uinv.comp (u : E →L[ℂ] E)) (e.symm y) = (ContinuousLinearMap.id ℂ E) (e.symm y))
    simp [hT_eq, Tinv, hmul]

/-- A closed $T$-invariant subspace is closed $(T^n)$-invariant for every $n \in \mathbb{N}$. -/
theorem IsClosedInvariantSubspace.pow {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) (n : ℕ) : IsClosedInvariantSubspace (T ^ n) M :=
  ⟨hM.1, fun _ hx ↦ T.pow_apply_mem_of_forall_mem n hM.2 hx⟩

/-- A closed $T$-invariant subspace $M$ is *proper and nonzero* if $M \ne \bot$ and $M \ne \top$. -/
def IsProperNonzeroClosedInvariant (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤

/-- Definitional unfolding of `IsProperNonzeroClosedInvariant`. -/
theorem isProperNonzeroClosedInvariant_def (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsProperNonzeroClosedInvariant T M = (IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤) := rfl

@[simp, grind =] theorem isProperNonzeroClosedInvariant_iff (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsProperNonzeroClosedInvariant T M ↔ IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := Iff.rfl

/-- A nonzero closed $T$-invariant subspace $M$ is *minimal* if it contains no proper nonzero
closed $T$-invariant subspace. -/
def IsMinimalInvariantSubspace (T : E →L[ℂ] E) (M : Submodule ℂ E) : Prop :=
  IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧
    ∀ N : Submodule ℂ E, IsClosedInvariantSubspace T N → N ≤ M → N = ⊥ ∨ N = M

/-- Definitional unfolding of `IsMinimalInvariantSubspace`. -/
theorem isMinimalInvariantSubspace_def (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsMinimalInvariantSubspace T M =
      (IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧
        ∀ N : Submodule ℂ E, IsClosedInvariantSubspace T N → N ≤ M → N = ⊥ ∨ N = M) := rfl

@[simp, grind =] theorem isMinimalInvariantSubspace_iff (T : E →L[ℂ] E) (M : Submodule ℂ E) :
    IsMinimalInvariantSubspace T M ↔
      IsClosedInvariantSubspace T M ∧ M ≠ ⊥ ∧
        ∀ N : Submodule ℂ E, IsClosedInvariantSubspace T N → N ≤ M → N = ⊥ ∨ N = M := Iff.rfl

/-- Invariance expressed directly as `∀ x ∈ M, T x ∈ M`, matching `ContinuousLinearMap.restrict`. -/
theorem IsClosedInvariantSubspace.mapsTo {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) : ∀ x ∈ M, T x ∈ M :=
  fun _ hx ↦ hM.2 hx

/-- Restriction of a linear combination $S + c T$ to a jointly invariant submodule. -/
theorem restrict_add_smul {S T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hS : ∀ x ∈ M, S x ∈ M) (hT : ∀ x ∈ M, T x ∈ M) (c : ℂ) :
    (S + c • T).restrict (fun x hx ↦ M.add_mem (hS x hx) (M.smul_mem c (hT x hx))) =
      S.restrict hS + c • T.restrict hT := by
  ext x; simp

@[simp] theorem restrict_id (M : Submodule ℂ E) :
    (ContinuousLinearMap.id ℂ E).restrict (fun _ hx ↦ hx) =
      ContinuousLinearMap.id ℂ M := by ext x; rfl

@[simp] theorem restrict_zero (M : Submodule ℂ E) :
    (0 : E →L[ℂ] E).restrict (p := M) (q := M) (fun _ _ ↦ M.zero_mem) = 0 := by ext x; rfl

/-- Submodules of a closed $T$-invariant subspace $M$ correspond to closed $T$-invariant
subspaces contained in $M$. -/
theorem isClosedInvariantSubspace_map_subtype_iff {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) (N : Submodule ℂ M) :
    IsClosedInvariantSubspace T (N.map M.subtype) ↔
      IsClosedInvariantSubspace (T.restrict hM.mapsTo) N := by
  refine and_congr hM.1.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.symm ⟨?_, ?_⟩
  · intro h ⟨x, hxM⟩ hxN
    rcases h ⟨⟨x, hxM⟩, hxN, rfl⟩ with ⟨y, hyN, hyx⟩
    have hyeq : y = T.restrict hM.mapsTo ⟨x, hxM⟩ := Subtype.ext hyx
    rw [Submodule.mem_comap, coe_coe, ← hyeq]; exact hyN
  · intro h y hy; rcases hy with ⟨x, hxN, hxy⟩
    rw [Submodule.mem_comap, coe_coe, ← hxy]; exact ⟨T.restrict hM.mapsTo x, h hxN, rfl⟩

/-- Transfer of closed invariant subspaces along a continuous linear equivalence $e : E \simeq_L F$.
-/
theorem isClosedInvariantSubspace_map_cle_iff (e : E ≃L[ℂ] F) (T : E →L[ℂ] E)
    (M : Submodule ℂ E) :
    IsClosedInvariantSubspace (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))
      (M.map e.toLinearMap) ↔ IsClosedInvariantSubspace T M := by
  refine and_congr e.toHomeomorph.isClosed_image ⟨?_, ?_⟩
  · intro h x hx
    rcases (by simpa using h ⟨x, hx, rfl⟩ : e (T x) ∈ M.map e.toLinearMap) with ⟨y, hy, hye⟩
    have hye' : y = T x := e.injective hye
    rw [Submodule.mem_comap, coe_coe, ← hye']; exact hy
  · intro h z hz; rcases hz with ⟨x, hx, hzx⟩
    rw [Submodule.mem_comap, coe_coe, ← hzx]; exact ⟨T x, h hx, by simp⟩

private lemma isProperNonzeroClosedInvariant_map_cle_iff (e : E ≃L[ℂ] F) (T : E →L[ℂ] E)
    (M : Submodule ℂ E) :
    IsProperNonzeroClosedInvariant
      (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))
      (M.map e.toLinearMap) ↔ IsProperNonzeroClosedInvariant T M := by
  refine and_congr (isClosedInvariantSubspace_map_cle_iff e T M) (and_congr ?_ ?_)
  · exact ⟨fun h hbot ↦ h (by rw [hbot, Submodule.map_bot]),
      fun h hbot ↦ h (by simpa using congrArg (Submodule.map e.symm.toLinearMap) hbot)⟩
  · exact ⟨fun h htop ↦
        h (by rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]),
      fun h htop ↦ h (by
        simpa [Submodule.map_top, LinearMap.range_eq_top.mpr e.symm.surjective] using
          congrArg (Submodule.map e.symm.toLinearMap) htop)⟩

/-- The closed cyclic subspace $M_T(x) = \overline{\mathrm{span}}\{T^n x : n \in \mathbb{N}\}$
generated by $x \in E$ under $T \in \mathcal{B}(E)$. -/
def closedCyclicSubspace (T : E →L[ℂ] E) (x : E) : Submodule ℂ E :=
  (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x)).topologicalClosure

/-- Definitional unfolding of `closedCyclicSubspace`. -/
theorem closedCyclicSubspace_def (T : E →L[ℂ] E) (x : E) :
    closedCyclicSubspace T x =
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x)).topologicalClosure := rfl

/-- The closed cyclic subspace $M_T(x)$ is closed and $T$-invariant. -/
theorem isClosedInvariantSubspace_closedCyclicSubspace (T : E →L[ℂ] E) (x : E) :
    IsClosedInvariantSubspace T (closedCyclicSubspace T x) := by
  refine IsClosedInvariantSubspace.topologicalClosure ?_
  rw [Module.End.mem_invtSubmodule, Submodule.span_le]; rintro _ ⟨n, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, coe_coe]
  exact Submodule.subset_span ⟨n + 1, by dsimp only; rw [pow_succ', mul_apply_eq_comp]⟩

/-- The closure of the linear span of the $T$-orbit of $x$ is closed and $T$-invariant. -/
theorem isClosedInvariantSubspace_topologicalClosure_span_orbit (T : E →L[ℂ] E) (x : E) :
    IsClosedInvariantSubspace T
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (T ^ n) x)).topologicalClosure :=
  isClosedInvariantSubspace_closedCyclicSubspace T x

/-- Every vector $x$ belongs to its closed cyclic subspace $M_T(x)$. -/
theorem self_mem_closedCyclicSubspace (T : E →L[ℂ] E) (x : E) : x ∈ closedCyclicSubspace T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩)

/-- Every forward iterate $T^n x$ belongs to $M_T(x)$. -/
theorem pow_mem_closedCyclicSubspace (T : E →L[ℂ] E) (x : E) (n : ℕ) :
    (T ^ n) x ∈ closedCyclicSubspace T x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- $M_T(x)$ is the smallest closed $T$-invariant subspace containing $x$. -/
theorem closedCyclicSubspace_le_iff {T : E →L[ℂ] E} {x : E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) : closedCyclicSubspace T x ≤ M ↔ x ∈ M := by
  refine ⟨fun h ↦ h (self_mem_closedCyclicSubspace T x), fun hx ↦ ?_⟩
  rw [closedCyclicSubspace_def, ← hM.1.submodule_topologicalClosure_eq]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ hn ▸ (hM.pow n).2 hx)

/-- Every nonzero vector in a minimal invariant subspace $M$ is cyclic for $M$. -/
theorem IsMinimalInvariantSubspace.closedCyclicSubspace_eq {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsMinimalInvariantSubspace T M) {x : E} (hx : x ∈ M) (hx0 : x ≠ 0) :
    closedCyclicSubspace T x = M :=
  (hM.2.2 _ (isClosedInvariantSubspace_closedCyclicSubspace T x)
    ((closedCyclicSubspace_le_iff hM.1).mpr hx)).resolve_left fun hbot ↦
      hx0 (show x ∈ (⊥ : Submodule ℂ E) from hbot ▸ self_mem_closedCyclicSubspace T x)

/-- Subtracting a scalar multiple of the identity preserves minimal invariant subspaces. -/
theorem isMinimalInvariantSubspace_sub_smul_id_iff {T : E →L[ℂ] E} {M : Submodule ℂ E} (c : ℂ) :
    IsMinimalInvariantSubspace (T - c • ContinuousLinearMap.id ℂ E) M ↔
      IsMinimalInvariantSubspace T M := by
  simp only [isMinimalInvariantSubspace_iff, isClosedInvariantSubspace_sub_smul_id_iff]

/-- If `T|_{M}` is continuously similar to an operator `A` on an infinite-dimensional space `E`
with no proper nonzero closed invariant subspace, then `M` is an infinite-dimensional minimal
invariant subspace for `T`. -/
theorem isMinimalInvariantSubspace_of_no_proper_conj
    {T : F →L[ℂ] F} {M : Submodule ℂ F} (hM : IsClosedInvariantSubspace T M)
    {A : E →L[ℂ] E} (hA_no : ∀ P : Submodule ℂ E, ¬ IsProperNonzeroClosedInvariant A P)
    (hEinf : ¬ FiniteDimensional ℂ E) (e : E ≃L[ℂ] M)
    (hconj : (T.restrict hM.mapsTo).comp e.toContinuousLinearMap =
      e.toContinuousLinearMap.comp A) :
    IsMinimalInvariantSubspace T M ∧ ¬ FiniteDimensional ℂ M := by
  have hMinf : ¬ FiniteDimensional ℂ M := fun hfin ↦ by
    have : FiniteDimensional ℂ M := hfin
    exact hEinf (LinearEquiv.finiteDimensional e.symm.toLinearEquiv)
  refine ⟨⟨hM, fun hbot ↦ hMinf (by rw [hbot]; infer_instance), fun N hN hNM ↦ ?_⟩, hMinf⟩
  let N₀ : Submodule ℂ M := N.comap M.subtype
  have hN₀_map : N₀.map M.subtype = N := Submodule.map_comap_eq_self (by simpa using hNM)
  have hN₀_inv : IsClosedInvariantSubspace (T.restrict hM.mapsTo) N₀ :=
    (isClosedInvariantSubspace_map_subtype_iff hM N₀).mp (hN₀_map ▸ hN)
  let P : Submodule ℂ E := N₀.map e.symm.toLinearMap
  have hA_eq : A = e.symm.toContinuousLinearMap.comp
      ((T.restrict hM.mapsTo).comp e.toContinuousLinearMap) := by
    ext x; simpa using (congrArg (fun f : E →L[ℂ] M ↦ e.symm (f x)) hconj).symm
  have hP_inv : IsClosedInvariantSubspace A P :=
    hA_eq ▸ (isClosedInvariantSubspace_map_cle_iff e.symm (T.restrict hM.mapsTo) N₀).mpr hN₀_inv
  by_cases hPbot : P = ⊥
  · left
    rw [← hN₀_map, show N₀ = ⊥ by simpa [P] using congrArg (Submodule.map e.toLinearMap) hPbot,
      Submodule.map_bot]
  · right
    have hPtop : P = ⊤ := by by_contra hne; exact hA_no P ⟨hP_inv, hPbot, hne⟩
    have hN₀_top : N₀ = ⊤ := by
      simpa [P, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective] using
        congrArg (Submodule.map e.toLinearMap) hPtop
    rw [← hN₀_map, hN₀_top, Submodule.map_top, Submodule.range_subtype]

/-- Every $1$-dimensional closed invariant subspace is minimal. -/
theorem isMinimalInvariantSubspace_of_finrank_eq_one {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsClosedInvariantSubspace T M) (h1 : Module.finrank ℂ M = 1) :
    IsMinimalInvariantSubspace T M := by
  have hne : M ≠ ⊥ := fun h ↦ by have : Module.finrank ℂ M = 0 := h ▸ finrank_bot ℂ E; omega
  have : FiniteDimensional ℂ M := Module.finite_of_finrank_pos (by omega)
  refine ⟨hM, hne, fun N _ hNM ↦ ?_⟩
  by_cases hNbot : N = ⊥
  · exact Or.inl hNbot
  · right
    have : Nontrivial N := by
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hNbot with ⟨x, hx, hx0⟩
      exact ⟨⟨⟨x, hx⟩, 0, by simpa using hx0⟩⟩
    have : FiniteDimensional ℂ N :=
      FiniteDimensional.of_injective (Submodule.inclusion hNM) (Submodule.inclusion_injective hNM)
    have hpos : 0 < Module.finrank ℂ N := Module.finrank_pos
    have hle : Module.finrank ℂ N ≤ Module.finrank ℂ M := Submodule.finrank_mono hNM
    exact Submodule.eq_of_le_of_finrank_eq hNM (by omega)

/-- An infinite-dimensional minimal invariant subspace contains no eigenvector of $T$. -/
theorem IsMinimalInvariantSubspace.forall_apply_ne_smul {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsMinimalInvariantSubspace T M) (hinf : ¬ FiniteDimensional ℂ M)
    {x : E} (hx : x ∈ M) (hx0 : x ≠ 0) (μ : ℂ) : T x ≠ μ • x := by
  intro heig
  let L : Submodule ℂ E := ℂ ∙ x
  have hL_inv : L ∈ Module.End.invtSubmodule T.toLinearMap := by
    intro y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [Submodule.mem_comap, coe_coe, map_smul, heig, smul_comm]
    exact Submodule.smul_mem L μ (Submodule.smul_mem L c (Submodule.mem_span_singleton_self x))
  rcases hM.2.2 L ⟨Submodule.isClosed_of_finiteDimensional L, hL_inv⟩
      ((Submodule.span_singleton_le_iff_mem x M).mpr hx) with hbot | rfl
  · exact hx0 (show x ∈ (⊥ : Submodule ℂ E) from hbot ▸ Submodule.mem_span_singleton_self x)
  · exact hinf inferInstance

/-- Every scalar operator $c I_E$ on an infinite-dimensional complex normed space admits a proper
nonzero closed invariant subspace. -/
theorem exists_isProperNonzeroClosedInvariant_smul_id (hinf : ¬ FiniteDimensional ℂ E) (c : ℂ) :
    ∃ M : Submodule ℂ E, IsProperNonzeroClosedInvariant (c • ContinuousLinearMap.id ℂ E) M := by
  have : Nontrivial E := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hinf inferInstance
  obtain ⟨x, hx0⟩ := exists_ne (0 : E)
  let M : Submodule ℂ E := ℂ ∙ x
  refine ⟨M, ⟨Submodule.isClosed_of_finiteDimensional M, fun _ hy ↦ by
    simpa [M] using M.smul_mem c hy⟩, fun hbot ↦
    hx0 (show x ∈ (⊥ : Submodule ℂ E) from hbot ▸ Submodule.mem_span_singleton_self x),
    fun htop ↦ ?_⟩
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := htop ▸ (inferInstance : FiniteDimensional ℂ M)
  exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := E)))

private lemma finrank_eq_one_of_isMinimal_of_finiteDimensional {T : E →L[ℂ] E} {M : Submodule ℂ E}
    (hM : IsMinimalInvariantSubspace T M) (hfin : FiniteDimensional ℂ M) :
    Module.finrank ℂ M = 1 := by
  have : FiniteDimensional ℂ M := hfin
  have : Nontrivial M := by
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hM.2.1 with ⟨x, hx, hx0⟩
    exact ⟨⟨⟨x, hx⟩, 0, by simpa using hx0⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (T.restrict hM.1.mapsTo).toLinearMap
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let L : Submodule ℂ E := ℂ ∙ (v : E)
  have hv0 : (v : E) ≠ 0 := by simpa using hv.2
  have hL_inv : L ∈ Module.End.invtSubmodule T.toLinearMap := by
    intro y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    have hTv : T (v : E) = μ • (v : E) := by
      simpa using congrArg Subtype.val hv.apply_eq_smul
    rw [Submodule.mem_comap, coe_coe, map_smul, hTv, smul_comm]
    exact Submodule.smul_mem L μ (Submodule.smul_mem L c (Submodule.mem_span_singleton_self _))
  rcases hM.2.2 L ⟨Submodule.isClosed_of_finiteDimensional L, hL_inv⟩
      ((Submodule.span_singleton_le_iff_mem (v : E) M).mpr v.property) with hbot | hLM
  · exact absurd (show (v : E) ∈ (⊥ : Submodule ℂ E) from
      hbot ▸ Submodule.mem_span_singleton_self _) hv0
  · rw [← hLM]; exact finrank_span_singleton hv0

end InvariantSubspaces

/-! ### 3. The Hilbert-Space Invariant Subspace Problem (Open Conjecture) -/

section ISPConjecture

/-- **The Hilbert-space Invariant Subspace Problem** (open conjecture, (under standard Lean axioms)
`Prop`):
every bounded linear operator on $\ell^2(\mathbb{N}; \mathbb{C})$ has a proper nonzero closed
invariant subspace. -/
def HilbertSpaceISP : Prop :=
  ∀ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
    ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), IsProperNonzeroClosedInvariant T M

/-- Definitional unfolding of `HilbertSpaceISP`. -/
theorem hilbertSpaceISP_def :
    HilbertSpaceISP =
      ∀ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        ∃ M : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2), IsProperNonzeroClosedInvariant T M := rfl

universe u

/-- `HilbertSpaceISP` holds if and only if every bounded linear operator on every separable
infinite-dimensional complex Hilbert space (in an arbitrary universe) admits a proper nonzero
closed invariant subspace. -/
theorem hilbertSpaceISP_iff_forall_separable :
    HilbertSpaceISP ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H], ¬ FiniteDimensional ℂ H →
        ∀ T : H →L[ℂ] H, ∃ M : Submodule ℂ H, IsProperNonzeroClosedInvariant T M := by
  constructor
  · intro hISP H _ _ _ _ hinf T
    obtain ⟨e⟩ := (TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff (𝕜 := ℂ) (E := H)).mpr
      ⟨inferInstance, hinf⟩
    let eC := e.toContinuousLinearEquiv
    let T' := eC.toContinuousLinearMap.comp (T.comp eC.symm.toContinuousLinearMap)
    obtain ⟨M', hM'⟩ := hISP T'
    have heq : T = eC.symm.toContinuousLinearMap.comp (T'.comp eC.toContinuousLinearMap) := by
      ext x; simp [T']
    exact ⟨M'.map eC.symm.toLinearMap,
      heq ▸ (isProperNonzeroClosedInvariant_map_cle_iff eC.symm T' M').mpr hM'⟩
  · intro hAll T
    let H₀ := lp (fun _ : ULift.{u} ℕ ↦ ℂ) 2
    have : SeparableSpace H₀ := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    have hinf₀ : ¬ FiniteDimensional ℂ H₀ := lp.not_finite
    obtain ⟨e⟩ := (TauCeti.nonempty_linearIsometryEquiv_lp_nat_iff (𝕜 := ℂ) (E := H₀)).mpr
      ⟨inferInstance, hinf₀⟩
    let eC := e.toContinuousLinearEquiv
    let T₀ := eC.symm.toContinuousLinearMap.comp (T.comp eC.toContinuousLinearMap)
    obtain ⟨M₀, hM₀⟩ := hAll H₀ hinf₀ T₀
    have heq : T = eC.toContinuousLinearMap.comp (T₀.comp eC.symm.toContinuousLinearMap) := by
      ext x; simp [T₀]
    exact ⟨M₀.map eC.toLinearMap,
      heq ▸ (isProperNonzeroClosedInvariant_map_cle_iff eC T₀ M₀).mpr hM₀⟩

end ISPConjecture

/-! ### 4. Rota Universal Operators, Minimality Equivalence, and Inheritance -/

section UniversalOperators
variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- An operator $U \in \mathcal{B}(H)$ is *universal* (in Rota's sense) if for every
$A \in \mathcal{B}(H)$ there exist a nonzero scalar $c \in \mathbb{C}$, a closed $U$-invariant
subspace $M \subseteq H$, and a bounded linear isomorphism $J : H \simeq_L M$ such that
$U(J x) = c \cdot J(A x)$ for all $x \in H$. -/
def IsUniversal (U : H →L[ℂ] H) : Prop :=
  ∀ A : H →L[ℂ] H, ∃ (c : ℂ) (_ : c ≠ 0) (M : Submodule ℂ H) (_ : IsClosedInvariantSubspace U M)
    (J : H ≃L[ℂ] M), ∀ x : H, U (J x : H) = c • (J (A x) : H)

/-- Definitional unfolding of `IsUniversal`. -/
theorem isUniversal_def (U : H →L[ℂ] H) :
    U.IsUniversal =
      ∀ A : H →L[ℂ] H, ∃ (c : ℂ) (_ : c ≠ 0) (M : Submodule ℂ H)
        (_ : IsClosedInvariantSubspace U M) (J : H ≃L[ℂ] M),
        ∀ x : H, U (J x : H) = c • (J (A x) : H) := rfl

@[simp, grind =] theorem isUniversal_iff (U : H →L[ℂ] H) :
    U.IsUniversal ↔
      ∀ A : H →L[ℂ] H, ∃ (c : ℂ) (_ : c ≠ 0) (M : Submodule ℂ H)
        (_ : IsClosedInvariantSubspace U M) (J : H ≃L[ℂ] M),
        ∀ x : H, U (J x : H) = c • (J (A x) : H) := Iff.rfl

/-- Universality expressed directly as similarity between $U|_M$ and $c A$. -/
theorem isUniversal_iff_exists_restrict (U : H →L[ℂ] H) :
    U.IsUniversal ↔
      ∀ A : H →L[ℂ] H, ∃ (c : ℂ) (_ : c ≠ 0) (M : Submodule ℂ H)
        (hM : IsClosedInvariantSubspace U M) (J : H ≃L[ℂ] M),
        (U.restrict hM.mapsTo).comp J.toContinuousLinearMap =
          J.toContinuousLinearMap.comp (c • A) :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    exists_congr fun M ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      ⟨fun h ↦ by ext x; simpa using h x,
        fun h x ↦ by
          simpa using congrArg (fun f : H →L[ℂ] M ↦ (f x : H)) h⟩

/-- Nonzero scalar multiples of a universal operator are universal. -/
theorem IsUniversal.smul {U : H →L[ℂ] H} (hU : U.IsUniversal) {a : ℂ} (ha : a ≠ 0) :
    (a • U).IsUniversal := fun A ↦ by
  obtain ⟨c, hc, M, hM, J, hinter⟩ := hU A
  exact ⟨a * c, mul_ne_zero ha hc, M, hM.smul a, J, fun x ↦ by simp [hinter x, mul_smul]⟩

/-- Universality is preserved by similarity (conjugation by a bounded linear isomorphism). -/
theorem IsUniversal.of_conj {U : H →L[ℂ] H} (hU : U.IsUniversal) (e : H ≃L[ℂ] K) :
    (e.toContinuousLinearMap.comp (U.comp e.symm.toContinuousLinearMap)).IsUniversal := by
  intro B
  let A : H →L[ℂ] H := e.symm.toContinuousLinearMap.comp (B.comp e.toContinuousLinearMap)
  obtain ⟨c, hc, M, hM, J, hinter⟩ := hU A
  let M' : Submodule ℂ K := M.map e.toLinearMap
  have hM' : IsClosedInvariantSubspace
      (e.toContinuousLinearMap.comp (U.comp e.symm.toContinuousLinearMap)) M' :=
    (isClosedInvariantSubspace_map_cle_iff e U M).mpr hM
  have hinv_mem (y : M') : e.symm y.val ∈ M := by
    rcases y.property with ⟨x, hx, hxy⟩; simpa [← hxy] using hx
  let eM : M ≃L[ℂ] M' :=
    { toFun := fun x ↦ ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, hinv_mem y⟩
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.val y.val)
      map_smul' := fun s x ↦ Subtype.ext (e.map_smul s x.val)
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk hinv_mem }
  let J' : K ≃L[ℂ] M' := e.symm.trans (J.trans eM)
  refine ⟨c, hc, M', hM', J', fun y ↦ ?_⟩
  have h1 : (J' y : K) = e (J (e.symm y) : H) := rfl
  have h2 : (J' (B y) : K) = e (J (A (e.symm y)) : H) := by simp [J', eM, A]
  rw [h1, h2, comp_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, hinter (e.symm y), map_smul]

/-- Similarity preserves universality bidirectionally. -/
theorem isUniversal_conj_iff {U : H →L[ℂ] H} (e : H ≃L[ℂ] K) :
    (e.toContinuousLinearMap.comp (U.comp e.symm.toContinuousLinearMap)).IsUniversal ↔
      U.IsUniversal :=
  ⟨fun h ↦ by
    have heq : e.symm.toContinuousLinearMap.comp
        ((e.toContinuousLinearMap.comp (U.comp e.symm.toContinuousLinearMap)).comp
          e.toContinuousLinearMap) = U := by ext x; simp
    simpa [heq] using h.of_conj e.symm, fun h ↦ h.of_conj e⟩

/-- Every universal operator on an infinite-dimensional complex normed space has
infinite-dimensional kernel. -/
theorem IsUniversal.not_finiteDimensional_ker {U : H →L[ℂ] H} (hU : U.IsUniversal)
    (hinf : ¬ FiniteDimensional ℂ H) : ¬ FiniteDimensional ℂ U.ker := fun hker ↦ by
  have : FiniteDimensional ℂ U.ker := hker
  obtain ⟨_, -, M, -, J, hinter⟩ := hU 0
  have hle : M ≤ U.ker := fun y hy ↦ by simpa using hinter (J.symm ⟨y, hy⟩)
  have : FiniteDimensional ℂ M :=
    FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact hinf (LinearEquiv.finiteDimensional J.symm.toLinearEquiv)

/-- No compact operator on an infinite-dimensional complex normed space is universal. -/
theorem IsUniversal.not_isCompactOperator {U : H →L[ℂ] H} (hU : U.IsUniversal)
    (hinf : ¬ FiniteDimensional ℂ H) : ¬ IsCompactOperator U := fun hcomp ↦ by
  obtain ⟨c, hc, M, hM, J, hinter⟩ := hU (ContinuousLinearMap.id ℂ H)
  have hUres : IsCompactOperator (U.restrict hM.mapsTo) :=
    (hcomp.comp_clm M.subtypeL).codRestrict (fun x : M ↦ by simpa using hM.2 x.property) hM.1
  have hId_eq : (c⁻¹ • (J.symm.toContinuousLinearMap.comp
      ((U.restrict hM.mapsTo).comp J.toContinuousLinearMap))) =
      ContinuousLinearMap.id ℂ H := by
    ext x
    have hx : U.restrict hM.mapsTo (J x) = c • J x :=
      Subtype.ext (by simpa using hinter x)
    simp [hx, smul_smul, inv_mul_cancel₀ hc]
  have hcomp_id : IsCompactOperator (ContinuousLinearMap.id ℂ H) := by
    rw [← hId_eq]
    exact ((hUres.comp_clm J.toContinuousLinearMap).clm_comp J.symm.toContinuousLinearMap).smul c⁻¹
  exact hinf (FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) (by simpa using hcomp_id))

/-- Contrapositive of `IsUniversal.not_isCompactOperator`: a compact operator on an
infinite-dimensional complex normed space is not universal. -/
theorem not_isUniversal_of_isCompactOperator {U : H →L[ℂ] H} (hinf : ¬ FiniteDimensional ℂ H)
    (hcomp : IsCompactOperator U) : ¬ U.IsUniversal := fun hU ↦ hU.not_isCompactOperator hinf hcomp

/-- Every universal operator on an infinite-dimensional complex normed space lies outside $\Phi_+$.
-/
theorem IsUniversal.not_isUpperSemiFredholm {U : H →L[ℂ] H} (hU : U.IsUniversal)
    (hinf : ¬ FiniteDimensional ℂ H) : ¬ U.IsUpperSemiFredholm :=
  fun hsf ↦ hU.not_finiteDimensional_ker hinf hsf.finite_ker

/-- No invertible operator on an infinite-dimensional complex normed space is universal. -/
theorem IsUniversal.not_isUnit {U : H →L[ℂ] H} (hU : U.IsUniversal)
    (hinf : ¬ FiniteDimensional ℂ H) : ¬ IsUnit U := by
  rintro ⟨u, rfl⟩
  have hker : (u : H →L[ℂ] H).ker = ⊥ := LinearMap.ker_eq_bot.mpr fun _ _ hxy ↦ by
    have hlu : (↑u⁻¹ : H →L[ℂ] H).comp (u : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H := u.inv_mul
    simpa [← comp_apply, hlu] using congrArg (fun z ↦ (↑u⁻¹ : H →L[ℂ] H) z) hxy
  exact hU.not_finiteDimensional_ker hinf (by rw [hker]; infer_instance)

/-- The zero operator on a nontrivial complex normed space is not universal. -/
theorem not_isUniversal_zero [Nontrivial H] : ¬ (0 : H →L[ℂ] H).IsUniversal := fun hU ↦ by
  obtain ⟨c, hc, _, -, J, hinter⟩ := hU (ContinuousLinearMap.id ℂ H)
  obtain ⟨x, hx0⟩ := exists_ne (0 : H)
  have h0 : (0 : H) = c • (J x : H) := by simpa using hinter x
  exact hx0 (J.injective (Subtype.ext (by simpa using (smul_eq_zero.mp h0.symm).resolve_left hc)))

/-- The identity operator on an infinite-dimensional complex normed space is not universal. -/
theorem not_isUniversal_id (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ (ContinuousLinearMap.id ℂ H).IsUniversal := fun hU ↦ hU.not_isUnit hinf isUnit_one

end UniversalOperators

section UniversalHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H]

/-- **Inheritance principle** (Pozzi): if $M \subseteq H$ is an infinite-dimensional closed
$U$-invariant subspace such that $U|_M$ is universal on $M$, then $U$ is universal on $H$. -/
theorem IsUniversal.of_restrict (hinf : ¬ FiniteDimensional ℂ H) {U : H →L[ℂ] H}
    {M : Submodule ℂ H} (hM : IsClosedInvariantSubspace U M) (hMinf : ¬ FiniteDimensional ℂ M)
    (hUres : (U.restrict hM.mapsTo).IsUniversal) : U.IsUniversal := by
  have : CompleteSpace M := hM.1.completeSpace_coe
  have : SeparableSpace M := separableSpace_subtype (M : Set H)
  obtain ⟨e⟩ :=
    TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional hinf hMinf
  let eC : H ≃L[ℂ] M := e.toContinuousLinearEquiv
  intro A
  let A' : M →L[ℂ] M := eC.toContinuousLinearMap.comp (A.comp eC.symm.toContinuousLinearMap)
  obtain ⟨c, hc, N, hN, J₀, hinter⟩ := hUres A'
  let M₁ : Submodule ℂ H := N.map M.subtype
  have hM₁ : IsClosedInvariantSubspace U M₁ :=
    (isClosedInvariantSubspace_map_subtype_iff hM N).mpr hN
  have hmemM (y : M₁) : y.val ∈ M := by rcases y.property with ⟨z, -, hz⟩; exact hz ▸ z.property
  have hmemN (y : M₁) : (⟨y.val, hmemM y⟩ : M) ∈ N := by
    rcases y.property with ⟨z, hz, hyz⟩
    have hEq : z = ⟨y.val, hmemM y⟩ := Subtype.ext hyz; exact hEq ▸ hz
  let subCLE : N ≃L[ℂ] M₁ :=
    { toFun := fun x ↦ ⟨(x.val : H), ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.val, hmemM y⟩, hmemN y⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk hmemM).subtype_mk hmemN }
  let J : H ≃L[ℂ] M₁ := eC.trans (J₀.trans subCLE)
  refine ⟨c, hc, M₁, hM₁, J, fun x ↦ ?_⟩
  have h1 : (J x : H) = ((J₀ (eC x) : M) : H) := rfl
  have h2 : (J (A x) : H) = ((J₀ (A' (eC x)) : M) : H) := by simp [J, subCLE, A']
  simpa [h1, h2] using congrArg Subtype.val (hinter (eC x))

/-- For any universal operator $U$ on a separable infinite-dimensional complex Hilbert space $H$,
the Hilbert-space invariant subspace problem holds if and only if every minimal $U$-invariant
subspace is $1$-dimensional. -/
theorem hilbertSpaceISP_iff_minimal_finrank_one (hinf : ¬ FiniteDimensional ℂ H)
    {U : H →L[ℂ] H} (hU : U.IsUniversal) :
    HilbertSpaceISP ↔
      ∀ M : Submodule ℂ H, IsMinimalInvariantSubspace U M → Module.finrank ℂ M = 1 := by
  constructor
  · intro hISP M hM
    by_cases hfin : FiniteDimensional ℂ M
    · exact finrank_eq_one_of_isMinimal_of_finiteDimensional hM hfin
    · exfalso
      have : CompleteSpace M := hM.1.1.completeSpace_coe
      have : SeparableSpace M := separableSpace_subtype (M : Set H)
      obtain ⟨N, hN_inv, hN_bot, hN_top⟩ :=
        hilbertSpaceISP_iff_forall_separable.mp hISP M hfin (U.restrict hM.1.mapsTo)
      rcases hM.2.2 _ ((isClosedInvariantSubspace_map_subtype_iff hM.1 N).mpr hN_inv)
          (by rintro _ ⟨x, -, rfl⟩; exact x.property) with hbot | heq
      · exact hN_bot (eq_bot_iff.mpr fun x hx ↦
          Subtype.ext (show (x : H) ∈ (⊥ : Submodule ℂ H) from hbot ▸ ⟨x, hx, rfl⟩))
      · exact hN_top (eq_top_iff.mpr fun x _ ↦ by
          rcases (heq.symm ▸ x.property : (x : H) ∈ N.map M.subtype) with ⟨y, hy, hyx⟩
          exact (Subtype.ext hyx) ▸ hy)
  · intro hmin
    rw [hilbertSpaceISP_iff_forall_separable.{0}]
    by_contra hnot; push Not at hnot
    obtain ⟨K, _, _, _, _, hKinf, B, hB⟩ := hnot
    obtain ⟨e⟩ :=
      TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional hKinf hinf
    let eC := e.toContinuousLinearEquiv
    let A : H →L[ℂ] H := eC.toContinuousLinearMap.comp (B.comp eC.symm.toContinuousLinearMap)
    have hA_no : ∀ N : Submodule ℂ H, ¬ IsProperNonzeroClosedInvariant A N := fun N hN ↦ by
      have heq : B = eC.symm.toContinuousLinearMap.comp (A.comp eC.toContinuousLinearMap) := by
        ext x; simp [A]
      exact hB (N.map eC.symm.toLinearMap)
        (heq ▸ (isProperNonzeroClosedInvariant_map_cle_iff eC.symm A N).mpr hN)
    obtain ⟨c, hc, M, hM, J, hinter⟩ := hU A
    have hMinf : ¬ FiniteDimensional ℂ M := fun hfin ↦ by
      have : FiniteDimensional ℂ M := hfin
      exact hinf (LinearEquiv.finiteDimensional J.symm.toLinearEquiv)
    have hMmin : IsMinimalInvariantSubspace U M := by
      refine ⟨hM, fun hbot ↦ hMinf (by rw [hbot]; infer_instance), fun N hN hNM ↦ ?_⟩
      let N₀ : Submodule ℂ M := N.comap M.subtype
      have hN₀_map : N₀.map M.subtype = N := Submodule.map_comap_eq_self (by simpa using hNM)
      have hN₀_inv : IsClosedInvariantSubspace (U.restrict hM.mapsTo) N₀ :=
        (isClosedInvariantSubspace_map_subtype_iff hM N₀).mp (hN₀_map ▸ hN)
      let P : Submodule ℂ H := N₀.map J.symm.toLinearMap
      have hconj : c • A = J.symm.toContinuousLinearMap.comp
          ((U.restrict hM.mapsTo).comp J.toContinuousLinearMap) := by
        ext x
        have hx : U.restrict hM.mapsTo (J x) = J (c • A x) :=
          Subtype.ext (by simpa [map_smul] using hinter x)
        simpa using congrArg J.symm hx.symm
      have hP_A : IsClosedInvariantSubspace A P := (isClosedInvariantSubspace_smul_iff hc).mp
        (hconj ▸ (isClosedInvariantSubspace_map_cle_iff J.symm (U.restrict hM.mapsTo) N₀).mpr
          hN₀_inv)
      by_cases hPbot : P = ⊥
      · left
        have hN₀_bot : N₀ = ⊥ := by simpa [P] using congrArg (Submodule.map J.toLinearMap) hPbot
        rw [← hN₀_map, hN₀_bot, Submodule.map_bot]
      · right
        have hPtop : P = ⊤ := by by_contra hne; exact hA_no P ⟨hP_A, hPbot, hne⟩
        have hN₀_top : N₀ = ⊤ := by
          simpa [P, Submodule.map_top, LinearMap.range_eq_top.mpr J.surjective] using
            congrArg (Submodule.map J.toLinearMap) hPtop
        rw [← hN₀_map, hN₀_top, Submodule.map_top, Submodule.range_subtype]
    have h1 := hmin M hMmin
    exact hMinf (Module.finite_of_finrank_pos (by omega))

/-- Equivalence between failure of the Hilbert-space invariant subspace problem and the existence
of an infinite-dimensional minimal invariant subspace for any universal operator $U$. -/
theorem not_hilbertSpaceISP_iff_exists_infinite_minimal (hinf : ¬ FiniteDimensional ℂ H)
    {U : H →L[ℂ] H} (hU : U.IsUniversal) :
    ¬ HilbertSpaceISP ↔
      ∃ M : Submodule ℂ H, IsMinimalInvariantSubspace U M ∧ ¬ FiniteDimensional ℂ M := by
  rw [hilbertSpaceISP_iff_minimal_finrank_one hinf hU]; push Not
  exact ⟨fun ⟨M, hM, hne1⟩ ↦
      ⟨M, hM, fun hfin ↦ hne1 (finrank_eq_one_of_isMinimal_of_finiteDimensional hM hfin)⟩,
    fun ⟨M, hM, hMinf⟩ ↦ ⟨M, hM, fun h1 ↦ hMinf (Module.finite_of_finrank_pos (by omega))⟩⟩

end UniversalHilbert
end

/-! ### 5. Rota's Backward and Forward Shifts on $\ell^2(\mathbb{N}; H)$ -/

public noncomputable section
section RotaShift
variable (H : Type*) [NormedAddCommGroup H]

private lemma memℓp_shift_succ (x : lp (fun _ : ℕ ↦ H) 2) : Memℓp (fun n : ℕ ↦ x (n + 1)) 2 :=
  memℓp_gen <| (summable_nat_add_iff 1).mpr
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x).summable

variable [NormedSpace ℂ H]

private def rotaBackwardShiftLM : lp (fun _ : ℕ ↦ H) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ H) 2 where
  toFun x := ⟨fun n ↦ x (n + 1), memℓp_shift_succ H x⟩
  map_add' _ _ := lp.ext <| funext fun _ ↦ rfl
  map_smul' _ _ := lp.ext <| funext fun _ ↦ rfl

private lemma norm_rotaBackwardShiftLM_le (x : lp (fun _ : ℕ ↦ H) 2) :
    ‖rotaBackwardShiftLM H x‖ ≤ ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hle : ‖rotaBackwardShiftLM H x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp,
      (lp.hasSum_norm hp x).summable.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hle

/-- Rota's infinite-multiplicity backward shift $B_\infty(x_0, x_1, \dots) = (x_1, x_2, \dots)$
on $\ell^2(\mathbb{N}; H)$. -/
def rotaBackwardShift : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
  (rotaBackwardShiftLM H).mkContinuous 1 fun x ↦ by simpa using norm_rotaBackwardShiftLM_le H x

/-- Coordinate formula defining `rotaBackwardShift`. -/
theorem rotaBackwardShift_def (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    rotaBackwardShift H x n = x (n + 1) := by exact rfl

@[simp, grind =] theorem rotaBackwardShift_apply (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    rotaBackwardShift H x n = x (n + 1) := by exact rfl

private def rotaForwardShiftRaw (x : ℕ → H) : ℕ → H
  | 0 => 0
  | n + 1 => x n

omit [NormedSpace ℂ H] in
private lemma hasSum_rotaForwardShiftRaw (x : lp (fun _ : ℕ ↦ H) 2) :
    HasSum (fun n : ℕ ↦ ‖rotaForwardShiftRaw H x n‖ ^ (2 : ℝ≥0∞).toReal)
      (‖x‖ ^ (2 : ℝ≥0∞).toReal) := by
  have hx := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  refine (Nat.succ_injective.hasSum_iff ?_).1 ?_
  · rintro (_ | n) h
    · simp [rotaForwardShiftRaw]
    · exact absurd ⟨n, rfl⟩ h
  · convert hx using 1; ext n; rfl

private def rotaForwardShiftVec (x : lp (fun _ : ℕ ↦ H) 2) : lp (fun _ : ℕ ↦ H) 2 :=
  ⟨rotaForwardShiftRaw H x, memℓp_gen ⟨_, hasSum_rotaForwardShiftRaw H x⟩⟩

omit [NormedSpace ℂ H] in
private lemma rotaForwardShiftVec_apply (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    rotaForwardShiftVec H x n = rotaForwardShiftRaw H x n := rfl

private def rotaForwardShiftIsometry : lp (fun _ : ℕ ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2 where
  toFun := rotaForwardShiftVec H
  map_add' x y := lp.ext <| funext fun n ↦ by
    rw [FunLike.coe_add, Pi.add_apply, rotaForwardShiftVec_apply, rotaForwardShiftVec_apply,
      rotaForwardShiftVec_apply]
    cases n <;> simp [rotaForwardShiftRaw]
  map_smul' c x := lp.ext <| funext fun n ↦ by
    rw [FunLike.coe_smul, Pi.smul_apply, rotaForwardShiftVec_apply, rotaForwardShiftVec_apply,
      RingHom.id_apply]
    cases n <;> simp [rotaForwardShiftRaw]
  norm_map' x := (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
    (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp
      ((lp.hasSum_norm (by norm_num) (rotaForwardShiftVec H x)).unique
        (hasSum_rotaForwardShiftRaw H x))

/-- Rota's infinite-multiplicity forward shift $S_\infty(x_0, x_1, \dots) = (0, x_0, x_1, \dots)$
on $\ell^2(\mathbb{N}; H)$, the Hilbert-space adjoint of `rotaBackwardShift`. -/
def rotaForwardShift : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
  (rotaForwardShiftIsometry H).toContinuousLinearMap

/-- Coordinate formula defining `rotaForwardShift`. -/
theorem rotaForwardShift_def (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    rotaForwardShift H x n = match n with | 0 => 0 | k + 1 => x k := by exact rfl

@[simp, grind =] theorem rotaForwardShift_apply_zero (x : lp (fun _ : ℕ ↦ H) 2) :
    rotaForwardShift H x 0 = 0 := by exact rfl

@[simp, grind =] theorem rotaForwardShift_apply_succ (x : lp (fun _ : ℕ ↦ H) 2) (n : ℕ) :
    rotaForwardShift H x (n + 1) = x n := by exact rfl

@[simp, grind =] theorem norm_rotaForwardShift_apply (x : lp (fun _ : ℕ ↦ H) 2) :
    ‖rotaForwardShift H x‖ = ‖x‖ := (rotaForwardShiftIsometry H).norm_map x

@[simp] theorem rotaBackwardShift_comp_rotaForwardShift :
    (rotaBackwardShift H).comp (rotaForwardShift H) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ℕ ↦ H) 2) :=
  ContinuousLinearMap.ext fun _ ↦ lp.ext <| funext fun _ ↦ by
    simp only [comp_apply, id_apply, rotaBackwardShift_apply, rotaForwardShift_apply_succ]

@[simp, grind =] theorem rotaBackwardShift_rotaForwardShift_apply (x : lp (fun _ : ℕ ↦ H) 2) :
    rotaBackwardShift H (rotaForwardShift H x) = x :=
  lp.ext <| funext fun _ ↦ by simp only [rotaBackwardShift_apply, rotaForwardShift_apply_succ]

/-- Rota's backward shift is a contraction: $\|B_\infty\| \le 1$. -/
theorem norm_rotaBackwardShift_le_one : ‖rotaBackwardShift H‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- For nontrivial $H$, Rota's backward shift has operator norm $\|B_\infty\| = 1$. -/
theorem norm_rotaBackwardShift_eq_one [Nontrivial H] : ‖rotaBackwardShift H‖ = 1 := by
  refine le_antisymm (norm_rotaBackwardShift_le_one H) ?_
  obtain ⟨v, hv0⟩ := exists_ne (0 : H)
  let x : lp (fun _ : ℕ ↦ H) 2 := lp.single 2 0 v
  have hle := (rotaBackwardShift H).le_opNorm (rotaForwardShift H x)
  rw [rotaBackwardShift_rotaForwardShift_apply, norm_rotaForwardShift_apply] at hle
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ hv0 <| by
    have := congrArg (fun f : lp (fun _ : ℕ ↦ H) 2 ↦ f 0) h0
    simpa [x, lp.single_apply] using this
  exact le_of_mul_le_mul_right ((one_mul ‖x‖).symm ▸ hle) hxpos

end RotaShift

section RotaShiftAdjoint
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space adjoint of `rotaBackwardShift H` is `rotaForwardShift H`. -/
@[simp] theorem adjoint_rotaBackwardShift : (rotaBackwardShift H)† = rotaForwardShift H := by
  symm; refine (eq_adjoint_iff _ _).mpr fun x y ↦ ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have hsum := lp.summable_inner (𝕜 := ℂ) (rotaForwardShift H x) y
  rw [hsum.tsum_eq_zero_add, rotaForwardShift_apply_zero, inner_zero_left, zero_add]
  simp only [rotaForwardShift_apply_succ, rotaBackwardShift_apply]

/-- The Hilbert-space adjoint of `rotaForwardShift H` is `rotaBackwardShift H`. -/
@[simp] theorem adjoint_rotaForwardShift : (rotaForwardShift H)† = rotaBackwardShift H := by
  rw [← adjoint_rotaBackwardShift H, adjoint_adjoint]

end RotaShiftAdjoint
end

/-! ### 6. Caradus Class $\mathcal{C}$, Caradus–Pozzi Class $\mathcal{C}_+$, and Criteria -/

@[expose] public noncomputable section
section CaradusDefs
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The *Caradus class* $\mathcal{C}(H)$ of surjective operators on $H$ with infinite-dimensional
kernel. -/
def InCaradusClass (A : H →L[ℂ] H) : Prop :=
  Function.Surjective A ∧ ¬ FiniteDimensional ℂ A.ker

/-- Definitional unfolding of `InCaradusClass`. -/
theorem inCaradusClass_def (A : H →L[ℂ] H) :
    InCaradusClass A = (Function.Surjective A ∧ ¬ FiniteDimensional ℂ A.ker) := rfl

@[simp, grind =] theorem inCaradusClass_iff (A : H →L[ℂ] H) :
    InCaradusClass A ↔ Function.Surjective A ∧ ¬ FiniteDimensional ℂ A.ker := Iff.rfl

end CaradusDefs

section CaradusPozzi
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The *Caradus–Pozzi class* $\mathcal{C}_+(H)$ of closed-range operators on $H$ with
infinite-dimensional kernel and finite-dimensional adjoint kernel. -/
def InCaradusPozziClass (A : H →L[ℂ] H) : Prop :=
  IsClosed (A.range : Set H) ∧ ¬ FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ (A†).ker

/-- Definitional unfolding of `InCaradusPozziClass`. -/
theorem inCaradusPozziClass_def (A : H →L[ℂ] H) :
    InCaradusPozziClass A =
      (IsClosed (A.range : Set H) ∧ ¬ FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ (A†).ker) :=
  rfl

@[simp, grind =] theorem inCaradusPozziClass_iff (A : H →L[ℂ] H) :
    InCaradusPozziClass A ↔
      IsClosed (A.range : Set H) ∧ ¬ FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ (A†).ker :=
  Iff.rfl

/-- Semi-Fredholm characterization of the Caradus–Pozzi class:
$\mathcal{C}_+(H) = \Phi_-(H) \setminus \Phi_+(H)$. -/
theorem inCaradusPozziClass_iff_isLowerSemiFredholm_and_not_isUpperSemiFredholm (A : H →L[ℂ] H) :
    InCaradusPozziClass A ↔ A.IsLowerSemiFredholm ∧ ¬ A.IsUpperSemiFredholm := by
  rw [inCaradusPozziClass_iff, ← isUpperSemiFredholm_adjoint_iff,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker, A.isClosed_range_adjoint_iff,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker]; tauto

/-- Every operator in the Caradus class $\mathcal{C}(H)$ belongs to $\mathcal{C}_+(H)$. -/
theorem InCaradusClass.inCaradusPozziClass {A : H →L[ℂ] H} (hA : InCaradusClass A) :
    InCaradusPozziClass A := by
  have hrange : A.range = ⊤ := LinearMap.range_eq_top.mpr hA.1
  have hcoker : A.range.CoFG := by rw [hrange]; exact inferInstance
  exact (inCaradusPozziClass_iff_isLowerSemiFredholm_and_not_isUpperSemiFredholm A).mpr
    ⟨(isLowerSemiFredholm_iff_cofg_range A).mpr hcoker, fun hup ↦ hA.2 hup.finite_ker⟩

private lemma exists_rightInverse_orthogonal {A : H →L[ℂ] H} (hsurj : Function.Surjective A) :
    ∃ R : H →L[ℂ] H, (∀ x, A (R x) = x) ∧ (∀ x, R x ∈ (A.ker)ᗮ) := by
  have : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  have : CompleteSpace (A.ker)ᗮ := (Submodule.isClosed_orthogonal A.ker).completeSpace_coe
  let A_orth : (A.ker)ᗮ →L[ℂ] H := A.comp (A.ker)ᗮ.subtypeL
  have hA_orth_ker : A_orth.ker = ⊥ := eq_bot_iff.mpr fun ⟨x, hx_orth⟩ hx_ker ↦
    Subtype.ext (inner_self_eq_zero.mp (hx_orth x hx_ker))
  have hA_orth_range : A_orth.range = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨⟨x - A.ker.starProjection x, Submodule.sub_starProjection_mem_orthogonal x⟩, ?_⟩
    have hker0 : A (A.ker.starProjection x) = 0 := Submodule.starProjection_apply_mem A.ker x
    simp [A_orth, map_sub, hker0]
  let e_orth := ContinuousLinearEquiv.ofBijective A_orth hA_orth_ker hA_orth_range
  exact ⟨(A.ker)ᗮ.subtypeL.comp e_orth.symm.toContinuousLinearMap,
    fun x ↦ e_orth.apply_symm_apply x, fun x ↦ (e_orth.symm x).property⟩

private lemma exists_caradus_intertwiner {A R : H →L[ℂ] H} (hAR : ∀ x, A (R x) = x)
    (hR_orth : ∀ x, R x ∈ (A.ker)ᗮ) (W : H ≃ₗᵢ[ℂ] A.ker) (B : H →L[ℂ] H) :
    ∃ (c : ℂ) (_ : c ≠ 0) (J₀ : H →L[ℂ] H),
      (∀ x, A (J₀ x) = c • J₀ (B x)) ∧ (∀ x, ‖x‖ ≤ ‖J₀ x‖) := by
  have : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  let W_clm : H →L[ℂ] H := A.ker.subtypeL.comp W.toContinuousLinearEquiv.toContinuousLinearMap
  have hW_norm : ‖W_clm‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact (W.norm_map x).le
  let M_norm : ℝ := 2 * (‖R‖ + 1) * (‖B‖ + 1)
  have hM_pos : 0 < M_norm := by positivity
  let c : ℂ := ((M_norm : ℝ) : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hM_pos.ne')
  let B₀ : H →L[ℂ] H := c • B
  have hRB₀ : ‖R‖ * ‖B₀‖ ≤ 1 / 2 := by
    rw [show ‖B₀‖ = M_norm⁻¹ * ‖B‖ by simp [B₀, c, norm_smul, abs_of_pos hM_pos]]
    have h1 : ‖R‖ * ‖B‖ ≤ (‖R‖ + 1) * (‖B‖ + 1) := by nlinarith [norm_nonneg R, norm_nonneg B]
    have h2 : ‖R‖ * (M_norm⁻¹ * ‖B‖) = (‖R‖ * ‖B‖) / (2 * ((‖R‖ + 1) * (‖B‖ + 1))) := by
      dsimp [M_norm]; ring
    rw [h2, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let f : ℕ → H →L[ℂ] H := fun n ↦ (R ^ n).comp (W_clm.comp (B₀ ^ n))
  have hf_norm (n : ℕ) : ‖f n‖ ≤ (1 / 2 : ℝ) ^ n := by
    cases n with
    | zero =>
      have hf0 : f 0 = W_clm := by ext x; simp [f]
      rw [hf0, pow_zero]; exact hW_norm
    | succ n =>
      calc ‖f (n + 1)‖ ≤ ‖R ^ (n + 1)‖ * ‖W_clm.comp (B₀ ^ (n + 1))‖ := opNorm_comp_le _ _
        _ ≤ ‖R‖ ^ (n + 1) * (‖W_clm‖ * ‖B₀ ^ (n + 1)‖) := by
            gcongr
            · exact norm_pow_le' R (Nat.succ_pos n)
            · exact opNorm_comp_le _ _
        _ ≤ ‖R‖ ^ (n + 1) * (1 * ‖B₀‖ ^ (n + 1)) := by
            gcongr; exact norm_pow_le' B₀ (Nat.succ_pos n)
        _ = (‖R‖ * ‖B₀‖) ^ (n + 1) := by rw [one_mul, mul_pow]
        _ ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hRB₀ (n + 1)
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hfx_norm (x : H) (n : ℕ) : ‖f n x‖ ≤ (1 / 2 : ℝ) ^ n * ‖x‖ :=
    ((f n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg x))
  have hfx_sum (x : H) : Summable fun n : ℕ ↦ f n x :=
    Summable.of_norm_bounded (hgeom.mul_right ‖x‖) (hfx_norm x)
  let J₀LM : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑' n : ℕ, f n x
      map_add' := fun x y ↦ by
        simp only [map_add]; exact (hfx_sum x).tsum_add (hfx_sum y)
      map_smul' := fun s x ↦ by
        simp only [map_smul, RingHom.id_apply]; exact ((hfx_sum x).hasSum.const_smul s).tsum_eq }
  let J₀ : H →L[ℂ] H := J₀LM.mkContinuous 2 fun x ↦ by
    have hsum_norm : Summable fun n : ℕ ↦ ‖f n x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hfx_norm x) (hgeom.mul_right ‖x‖)
    calc ‖J₀LM x‖ ≤ ∑' n : ℕ, ‖f n x‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖x‖ :=
          hsum_norm.tsum_le_tsum (hfx_norm x) (hgeom.mul_right ‖x‖)
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * ‖x‖ := tsum_mul_right
      _ = 2 * ‖x‖ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine ⟨c, hc, J₀, fun x ↦ ?_, fun x ↦ ?_⟩
  · change A (∑' n : ℕ, f n x) = c • (∑' n : ℕ, f n (B x))
    rw [A.map_tsum (hfx_sum x), (A.summable (hfx_sum x)).tsum_eq_zero_add]
    have h0 : A (f 0 x) = 0 := by
      have hf0x : f 0 x = (W x : H) := by simp [f, W_clm]
      rw [hf0x]; exact (W x).property
    have hsucc (n : ℕ) : A (f (n + 1) x) = f n (B₀ x) := by
      simp only [f, comp_apply, pow_succ', mul_apply_eq_comp, hAR]
      congr 2; rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp]
    simp_rw [h0, zero_add, hsucc]
    change J₀ (c • B x) = c • J₀ (B x); rw [map_smul]
  · let P := A.ker.starProjection
    have hPJ : P (J₀ x) = (W x : H) := by
      change P (∑' n : ℕ, f n x) = (W x : H)
      rw [P.map_tsum (hfx_sum x), (P.summable (hfx_sum x)).tsum_eq_zero_add]
      have h0 : P (f 0 x) = (W x : H) := by
        have hf0x : f 0 x = (W x : H) := by simp [f, W_clm]
        rw [hf0x]; exact Submodule.starProjection_eq_self_iff.mpr (W x).property
      have hsucc (n : ℕ) : P (f (n + 1) x) = 0 := by
        have hmem : f (n + 1) x ∈ (A.ker)ᗮ := by
          simp only [f, comp_apply, pow_succ', mul_apply_eq_comp]; exact hR_orth _
        simp [P, Submodule.starProjection_apply,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hmem]
      simp [h0, hsucc]
    calc ‖x‖ = ‖(W x : H)‖ := (W.norm_map x).symm
      _ = ‖P (J₀ x)‖ := by rw [hPJ]
      _ ≤ ‖J₀ x‖ := Submodule.norm_starProjection_apply_le _ _

/-- **Caradus's criterion** (1969): every surjective operator with infinite-dimensional kernel on
a separable infinite-dimensional complex Hilbert space is universal. -/
theorem InCaradusClass.isUniversal [SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : InCaradusClass A) : A.IsUniversal := by
  have : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  have : SeparableSpace A.ker := separableSpace_subtype (A.ker : Set H)
  obtain ⟨R, hAR, hR_orth⟩ := exists_rightInverse_orthogonal hA.1
  obtain ⟨W⟩ :=
    TauCeti.nonempty_linearIsometryEquiv_of_separableSpace_of_not_finiteDimensional hinf hA.2
  intro B
  obtain ⟨c, hc, J₀, hJ₀_inter, hJ₀_lower⟩ := exists_caradus_intertwiner hAR hR_orth W B
  have hanti : AntilipschitzWith 1 J₀ := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    simpa [dist_eq_norm, ← map_sub] using hJ₀_lower (x - y)
  have hM_closed : IsClosed (J₀.range : Set H) := by
    rw [LinearMap.coe_range]; exact hanti.isClosed_range J₀.uniformContinuous
  have hM_inv : J₀.range ∈ Module.End.invtSubmodule A.toLinearMap := by
    rintro _ ⟨x, rfl⟩; exact ⟨c • B x, by rw [coe_coe, map_smul, ← hJ₀_inter x]; rfl⟩
  have : CompleteSpace J₀.range := hM_closed.completeSpace_coe
  have hJ₀_ker : J₀.rangeRestrict.ker = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have h0 := hJ₀_lower x
    rw [show J₀ x = 0 from congrArg Subtype.val hx, norm_zero] at h0
    exact norm_le_zero_iff.mp h0
  let J : H ≃L[ℂ] J₀.range := ContinuousLinearEquiv.ofBijective J₀.rangeRestrict hJ₀_ker
    (LinearMap.range_eq_top.mpr Set.rangeFactorization_surjective)
  exact ⟨c, hc, J₀.range, ⟨hM_closed, hM_inv⟩, J, fun x ↦ hJ₀_inter x⟩

/-- **Pozzi's criterion** (2012): every operator in $\mathcal{C}_+(H) = \Phi_-(H) \setminus
\Phi_+(H)$ on a separable infinite-dimensional complex Hilbert space is universal. -/
theorem InCaradusPozziClass.isUniversal [SeparableSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {A : H →L[ℂ] H} (hA : InCaradusPozziClass A) : A.IsUniversal := by
  obtain ⟨hL, -⟩ :=
    (inCaradusPozziClass_iff_isLowerSemiFredholm_and_not_isUpperSemiFredholm A).mp hA
  have hker : ¬ FiniteDimensional ℂ A.ker := hA.2.1
  have hLn (n : ℕ) : (A ^ n).IsLowerSemiFredholm := by
    induction n with
    | zero =>
      rw [pow_zero]; exact (isLowerSemiFredholm_iff_cofg_range _).mpr <| by
        have : (1 : H →L[ℂ] H).range = ⊤ := LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
        rw [this]; exact inferInstance
    | succ n ih => rw [pow_succ']; exact hL.comp ih
  let R : ℕ → Submodule ℂ H := fun n ↦ (A ^ n).range
  have hR_anti : Antitone R := antitone_nat_of_succ_le fun n _ ⟨x, hx⟩ ↦
    ⟨A x, by rw [← hx]; exact (pow_succ A n ▸ rfl : (A ^ n) (A x) = (A ^ (n + 1)) x)⟩
  have hR_inv (n : ℕ) : IsClosedInvariantSubspace A (R n) :=
    ⟨(hLn n).isClosed_range, fun _ ⟨x, hx⟩ ↦ hR_anti (Nat.le_succ n) ⟨x, by
      change (A ^ (n + 1)) x = A _; rw [← hx, pow_succ', mul_apply_eq_comp]; rfl⟩⟩
  let M : Submodule ℂ H := ⨅ n : ℕ, R n
  have hM : IsClosedInvariantSubspace A M := IsClosedInvariantSubspace.iInf hR_inv
  let K : (n : ℕ) → Submodule ℂ (R n) := fun n ↦ (R (n + 1)).comap (R n).subtype
  let Q : ℕ → Type _ := fun n ↦ (R n) ⧸ K n
  have hQ_fin (n : ℕ) : FiniteDimensional ℂ (Q n) := by
    have : FiniteDimensional ℂ (H ⧸ R (n + 1)) := (hLn (n + 1)).finite_coker
    let emb : Q n →ₗ[ℂ] H ⧸ R (n + 1) := (K n).mapQ (R (n + 1)) (R n).subtype le_rfl
    exact FiniteDimensional.of_injective emb (by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]; exact Submodule.mkQ_map_self _)
  let f : (n : ℕ) → R n →ₗ[ℂ] R (n + 1) := fun n ↦
    A.toLinearMap.restrict fun _ ⟨z, hz⟩ ↦ ⟨z, by
      change (A ^ (n + 1)) z = A _; rw [← hz, pow_succ', mul_apply_eq_comp]; rfl⟩
  have hf_surj (n : ℕ) : Function.Surjective (f n) := by
    rintro ⟨_, z, rfl⟩
    refine ⟨⟨(A ^ n) z, ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
    change A ((A ^ n) z) = (A ^ (n + 1)) z; rw [pow_succ', mul_apply_eq_comp]
  let φ : (n : ℕ) → Q n →ₗ[ℂ] Q (n + 1) := fun n ↦
    (K n).mapQ (K (n + 1)) (f n) fun x ⟨z, hz⟩ ↦ ⟨z, by
      change (A ^ (n + 2)) z = A (x : H)
      rw [pow_succ', mul_apply_eq_comp]; exact congrArg A hz⟩
  have hφ_surj (n : ℕ) : Function.Surjective (φ n) := fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := hf_surj n y; exact ⟨Submodule.Quotient.mk x, rfl⟩
  let d : ℕ → ℕ := fun n ↦ Module.finrank ℂ (Q n)
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    have : FiniteDimensional ℂ (Q n) := hQ_fin n
    have : FiniteDimensional ℂ (Q (n + 1)) := hQ_fin (n + 1)
    exact LinearMap.finrank_le_finrank_of_surjective (hφ_surj n)
  obtain ⟨N, hN_eq⟩ := Nat.sInf_mem (⟨d 0, 0, rfl⟩ : (Set.range d).Nonempty)
  have hstab (n : ℕ) (hn : N ≤ n) (u : H) (hu : u ∈ R n) (hAu : A u ∈ R (n + 2)) :
      u ∈ R (n + 1) := by
    have : FiniteDimensional ℂ (Q n) := hQ_fin n
    have : FiniteDimensional ℂ (Q (n + 1)) := hQ_fin (n + 1)
    have hdn : d n = d (n + 1) := by
      have h1 : d (n + 1) ≤ d n := hd_anti (Nat.le_succ n)
      have h2 : d N ≤ d (n + 1) := hN_eq ▸ Nat.sInf_le ⟨n + 1, rfl⟩
      have h3 : d n ≤ d N := hd_anti hn
      omega
    have hφ_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdn).mpr (hφ_surj n)
    have hzero : φ n (Submodule.Quotient.mk ⟨u, hu⟩) = 0 := by
      change Submodule.Quotient.mk (f n ⟨u, hu⟩) = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact hAu
    exact (Submodule.Quotient.mk_eq_zero (K n)).mp (hφ_inj (hzero.trans (map_zero _).symm))
  have hmem_M (u : H) (huN : u ∈ R N) (hAuM : A u ∈ M) : u ∈ M := by
    have hge (m : ℕ) : u ∈ R (N + m) := by
      induction m with
      | zero => simpa using huN
      | succ m ih =>
        exact hstab (N + m) (Nat.le_add_right N m) u ih ((Submodule.mem_iInf R).mp hAuM (N + m + 2))
    rw [Submodule.mem_iInf]; intro k
    by_cases hk : k ≤ N
    · exact hR_anti hk huN
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hk); exact hge m
  let A_M : M →L[ℂ] M := A.restrict hM.mapsTo
  have hsurj : Function.Surjective A_M := fun ⟨y, hy⟩ ↦ by
    rcases (Submodule.mem_iInf R).mp hy (N + 1) with ⟨z, rfl⟩
    have hAu : A ((A ^ N) z) = (A ^ (N + 1)) z := by rw [pow_succ', mul_apply_eq_comp]
    exact ⟨⟨(A ^ N) z, hmem_M ((A ^ N) z) ⟨z, rfl⟩ (hAu.symm ▸ hy)⟩, Subtype.ext hAu⟩
  have hker_res : ¬ FiniteDimensional ℂ A_M.ker := fun hfin_ker ↦ by
    have : FiniteDimensional ℂ A_M.ker := hfin_ker
    let q : A.ker →ₗ[ℂ] H ⧸ R N := (R N).mkQ.comp A.ker.subtype
    have : FiniteDimensional ℂ (H ⧸ R N) := (hLn N).finite_coker
    have : FiniteDimensional ℂ (A.ker ⧸ LinearMap.ker q) :=
      (LinearMap.quotKerEquivRange q).symm.finiteDimensional
    let emb : LinearMap.ker q →ₗ[ℂ] A_M.ker :=
      { toFun := fun x ↦ ⟨⟨(x.val : H), hmem_M (x.val : H)
            ((Submodule.Quotient.mk_eq_zero (R N)).mp x.property)
            (by rw [show A (x.val : H) =
                0 from x.val.property]; exact M.zero_mem)⟩, Subtype.ext x.val.property⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have : FiniteDimensional ℂ (LinearMap.ker q) := FiniteDimensional.of_injective emb
      fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ (z.val : H)) hxy))
    exact hker (Module.Finite.of_submodule_quotient (LinearMap.ker q))
  have hMinf : ¬ FiniteDimensional ℂ M := fun hfin ↦ by
    have : FiniteDimensional ℂ M := hfin; exact hker_res inferInstance
  have : CompleteSpace M := hM.1.completeSpace_coe
  have : SeparableSpace M := separableSpace_subtype (M : Set H)
  exact IsUniversal.of_restrict hinf hM hMinf
    (InCaradusClass.isUniversal hMinf ⟨hsurj, hker_res⟩)

end CaradusPozzi

/-! ### 7. Positive and Negative Witnesses -/

section Witnesses

/-- Rota's backward shift $B_\infty$ belongs to the Caradus class $\mathcal{C}$ whenever $H$ is
infinite-dimensional. -/
theorem inCaradusClass_rotaBackwardShift (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hinf : ¬ FiniteDimensional ℂ H) : InCaradusClass (rotaBackwardShift H) := by
  refine ⟨fun y ↦ ⟨rotaForwardShift H y, rotaBackwardShift_rotaForwardShift_apply H y⟩,
    fun hfin ↦ ?_⟩
  have : FiniteDimensional ℂ (rotaBackwardShift H).ker := hfin
  let ι : H →ₗ[ℂ] (rotaBackwardShift H).ker :=
    { toFun := fun v ↦ ⟨lp.single 2 0 v, by ext n; simp [lp.single_apply]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext n; simp [lp.single_apply])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext n; simp [lp.single_apply]) }
  exact hinf (Module.Finite.of_injective ι fun _ _ huv ↦ by
    simpa [ι] using congrArg (fun z : (rotaBackwardShift H).ker ↦ (z.val : lp (fun _ : ℕ ↦ H) 2) 0)
      huv)

/-- Rota's backward shift $B_\infty$ belongs to the Caradus–Pozzi class $\mathcal{C}_+$ whenever
$H$ is infinite-dimensional. -/
theorem inCaradusPozziClass_rotaBackwardShift (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    InCaradusPozziClass (rotaBackwardShift H) :=
  (inCaradusClass_rotaBackwardShift H hinf).inCaradusPozziClass

/-- **Rota's theorem** (1960): on $\ell^2(\mathbb{N}; H)$ for a separable infinite-dimensional
complex Hilbert space $H$, the infinite-multiplicity backward shift $B_\infty$ is universal. -/
theorem isUniversal_rotaBackwardShift (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) : (rotaBackwardShift H).IsUniversal := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ H) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  have hinf' : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ H) 2) := fun hfin ↦ by
    have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ H) 2) := hfin
    exact (inCaradusClass_rotaBackwardShift H hinf).2 inferInstance
  exact (inCaradusClass_rotaBackwardShift H hinf).isUniversal hinf'

/-- The adjoint $V^*$ of the infinite-multiplicity unilateral shift `lpDoubleShift` belongs to the
Caradus–Pozzi class $\mathcal{C}_+$. -/
theorem inCaradusPozziClass_adjoint_lpDoubleShift : InCaradusPozziClass (lpDoubleShift†) := by
  rw [inCaradusPozziClass_iff_isLowerSemiFredholm_and_not_isUpperSemiFredholm]
  exact ⟨isLowerSemiFredholm_adjoint_lpDoubleShift, fun hup ↦
    not_isFredholm_adjoint_lpDoubleShift
      ((isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
        ⟨hup, isLowerSemiFredholm_adjoint_lpDoubleShift⟩)⟩

/-- The adjoint $V^*$ of `lpDoubleShift` is universal on $\ell^2(\mathbb{N} \times \mathbb{N};
\mathbb{C})$. -/
theorem isUniversal_adjoint_lpDoubleShift : (lpDoubleShift†).IsUniversal := by
  have : SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  exact inCaradusPozziClass_adjoint_lpDoubleShift.isUniversal lp.not_finite

/-- The zero operator on a nontrivial complex normed space is not in $\mathcal{C}(H)$. -/
theorem not_inCaradusClass_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [Nontrivial H] : ¬ InCaradusClass (0 : H →L[ℂ] H) := fun h ↦ by
  obtain ⟨x, hx0⟩ := exists_ne (0 : H); obtain ⟨_, hy⟩ := h.1 x
  exact hx0 (by simpa using hy.symm)

/-- The identity operator on any complex normed space is not in $\mathcal{C}(H)$. -/
theorem not_inCaradusClass_id {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    ¬ InCaradusClass (ContinuousLinearMap.id ℂ H) := fun h ↦
  h.2 (by rw [show (ContinuousLinearMap.id ℂ H).ker = ⊥ by ext x; simp]; infer_instance)

/-- The zero operator on an infinite-dimensional complex Hilbert space is not in $\mathcal{C}_+(H)$.
-/
theorem not_inCaradusPozziClass_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ¬ InCaradusPozziClass (0 : H →L[ℂ] H) := fun h ↦ by
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) :=
    (show ((0 : H →L[ℂ] H)†).ker = ⊤ by ext x; simp) ▸ h.2.2
  exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H)))

/-- The identity operator on any complex Hilbert space is not in $\mathcal{C}_+(H)$. -/
theorem not_inCaradusPozziClass_id {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ¬ InCaradusPozziClass (ContinuousLinearMap.id ℂ H) := fun h ↦
  h.2.1 (by rw [show (ContinuousLinearMap.id ℂ H).ker = ⊥ by ext x; simp]; infer_instance)

/-- The zero subspace $\bot$ is never a proper nonzero closed invariant subspace. -/
theorem not_isProperNonzeroClosedInvariant_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) : ¬ IsProperNonzeroClosedInvariant T ⊥ :=
  fun h ↦ h.2.1 rfl

/-- The whole space $\top$ is never a proper nonzero closed invariant subspace. -/
theorem not_isProperNonzeroClosedInvariant_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) : ¬ IsProperNonzeroClosedInvariant T ⊤ :=
  fun h ↦ h.2.2 rfl

/-- The zero subspace $\bot$ is never a minimal invariant subspace. -/
theorem not_isMinimalInvariantSubspace_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) : ¬ IsMinimalInvariantSubspace T ⊥ :=
  fun h ↦ h.2.1 rfl

/-- Negative witness for `IsClosedInvariantSubspace`: the first coordinate axis
$\mathbb{C} \cdot (1, 0) \subseteq \mathbb{C} \times \mathbb{C}$ is not invariant under the
coordinate swap operator $(z, w) \mapsto (w, z)$. -/
theorem not_isClosedInvariantSubspace_fst_swap :
    ¬ IsClosedInvariantSubspace
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ))
      (Submodule.span ℂ {((1, 0) : ℂ × ℂ)}) := by
  intro h
  have hmem : ((0, 1) : ℂ × ℂ) ∈ Submodule.span ℂ {((1, 0) : ℂ × ℂ)} :=
    h.2 (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 : (0 : ℂ) = 1 := by simpa using congrArg Prod.snd hc
  exact zero_ne_one h0

/-- Negative witness for `IsMinimalInvariantSubspace`: the whole space $\top$ on
$\mathbb{C} \times \mathbb{C}$ is not minimal for the identity operator, because the first
coordinate axis is a proper nonzero closed invariant subspace. -/
theorem not_isMinimalInvariantSubspace_top_id_prod :
    ¬ IsMinimalInvariantSubspace (ContinuousLinearMap.id ℂ (ℂ × ℂ)) ⊤ := by
  intro h
  let L : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {((1, 0) : ℂ × ℂ)}
  have hL : IsClosedInvariantSubspace (ContinuousLinearMap.id ℂ (ℂ × ℂ)) L :=
    ⟨Submodule.isClosed_of_finiteDimensional L, fun _ hx ↦ hx⟩
  rcases h.2.2 L hL le_top with hbot | htop
  · have h10 : ((1, 0) : ℂ × ℂ) = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
    exact one_ne_zero (congrArg Prod.fst h10)
  · have h01 : ((0, 1) : ℂ × ℂ) ∈ L := htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h01
    have h0 : (0 : ℂ) = 1 := by simpa using congrArg Prod.snd hc
    exact zero_ne_one h0

end Witnesses

end
end ContinuousLinearMap
