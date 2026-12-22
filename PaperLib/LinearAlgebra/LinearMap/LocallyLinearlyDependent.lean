module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Projection

/-!
# Locally Linearly Dependent Linear Maps and the Brešar–Meshulam–Šemrl Theorem

This module formalizes locally linearly dependent finite tuples of linear maps
`T : Fin d → (U →ₗ[K] V)` between vector spaces over an arbitrary field `K` and proves the
Brešar–Meshulam–Šemrl theorem in full generality (for both finite and infinite fields `K` and
arbitrary, possibly infinite-dimensional vector spaces `U` and `V`):

1. **Definition, characterizations, and invariance**: `LinearMap.IsLocallyLinearlyDependent`,
   unfolding and linear-combination/kernel characterizations, degenerate `d = 0` and `d = 1`
   regimes, global-to-local implication, subfamily embedding, and invariance under index
   permutations, domain surjections and equivalences, codomain injections and equivalences, and
   `GL (Fin d) K` basis changes.
2. **Finite-field double counting (`LinearMap.exists_finrank_range_le_of_finite`)**: if every
   nonzero combination `S α := ∑ i, α i • T i` has infinite-dimensional range or rank at least
   `d`, extracting `d` linearly independent image vectors per `α ≠ 0` produces a
   finite-dimensional subspace `U₀ ≤ U` of dimension `m ≥ d` on which double counting
   `{(u, α) ∈ U₀ × ((Fin d → K) \ {0}) | S α u = 0}` yields
   `q ^ m * (q - 1) ≤ (q ^ d - 1) * q ^ (m - d) < q ^ m`, a contradiction.
3. **Infinite-field polynomial argument (`LinearMap.exists_finrank_range_le_of_infinite`)**:
   maximizing `r = finrank K (span K (range (fun i ↦ T i u))) ≤ d - 1` at `u₀ : U`, choosing a
   basis `I` of `E` of size `r` and `i₀ ∉ I`, forming `S = T i₀ - ∑ i ∈ I, a i • T i` with
   `S u₀ = 0`, and applying a determinantal-adjugate polynomial identity over `K[X]` along
   complements of `E` shows `range S ≤ E`, hence `Module.Finite K (range S)` and
   `finrank K (range S) ≤ r ≤ d - 1`.
4. **Main theorem and corollaries**:
   `LinearMap.exists_finrank_range_le_of_isLocallyLinearlyDependent`, cardinal `Module.rank` and
   strict `< d` variants, finite-ambient variant, and the `d = 2` rank-at-most-one
   specialization.
5. **Separation and sharpness witnesses**: two-operator rank-one family on `ℚ³`, the
   three-operator cross-product family on `K³` (instantiated over `ℚ` and `ZMod 2`) showing
   `⨆ i, range (T i) = ⊤` and no combination of rank `≤ 1`, the general-`d` Hankel-shift family
   proving sharpness of `d - 1` vs `d - 2` for every `d ≥ 2` and every field `K`, and a
   non-converse pair on `ℚ³`.

## Main declarations

* `LinearMap.IsLocallyLinearlyDependent`, `LinearMap.isLocallyLinearlyDependent_def`,
  `LinearMap.isLocallyLinearlyDependent_iff`, `LinearMap.isLocallyLinearlyDependent_iff_sum_smul`,
  `LinearMap.isLocallyLinearlyDependent_iff_ker_ne_bot`,
  `LinearMap.not_isLocallyLinearlyDependent_fin_zero`,
  `LinearMap.isLocallyLinearlyDependent_fin_one_iff`,
  `LinearMap.IsLocallyLinearlyDependent.of_not_linearIndependent`,
  `LinearMap.IsLocallyLinearlyDependent.of_exists_eq_zero`,
  `LinearMap.IsLocallyLinearlyDependent.comp_of_injective`.
* `LinearMap.isLocallyLinearlyDependent_comp_equiv_iff`,
  `LinearMap.isLocallyLinearlyDependent_comp_surjective_iff`,
  `LinearMap.isLocallyLinearlyDependent_comp_linearEquiv_iff`,
  `LinearMap.isLocallyLinearlyDependent_injective_comp_iff`,
  `LinearMap.isLocallyLinearlyDependent_linearEquiv_comp_iff`,
  `LinearMap.isLocallyLinearlyDependent_congr_equiv`,
  `LinearMap.isLocallyLinearlyDependent_matrix_action_iff`,
  `LinearMap.IsLocallyLinearlyDependent.finrank_span_le`,
  `LinearMap.isLocallyLinearlyDependent_of_finrank_lt`.
* `LinearMap.exists_finrank_range_le_of_finite`,
  `LinearMap.exists_finrank_range_le_of_infinite`,
  `LinearMap.exists_finrank_range_le_of_isLocallyLinearlyDependent`,
  `LinearMap.exists_rank_range_le_of_isLocallyLinearlyDependent`,
  `LinearMap.exists_finrank_range_lt_of_isLocallyLinearlyDependent`,
  `LinearMap.exists_finrank_range_le`,
  `LinearMap.exists_finrank_range_le_one_of_pair`.
* `LinearMap.lldPairWitness`, `LinearMap.linearIndependent_lldPairWitness`,
  `LinearMap.isLocallyLinearlyDependent_lldPairWitness`,
  `LinearMap.finrank_range_lldPairWitness`,
  `LinearMap.crossProductFamily`, `LinearMap.linearIndependent_crossProductFamily`,
  `LinearMap.isLocallyLinearlyDependent_crossProductFamily`,
  `LinearMap.finrank_range_crossProductFamily`,
  `LinearMap.iSup_range_crossProductFamily`,
  `LinearMap.hankelShiftFamily`, `LinearMap.linearIndependent_hankelShiftFamily`,
  `LinearMap.isLocallyLinearlyDependent_hankelShiftFamily`,
  `LinearMap.range_sum_hankelShiftFamily`, `LinearMap.finrank_range_hankelShiftFamily`,
  `LinearMap.not_exists_finrank_range_le_hankelShiftFamily`,
  `LinearMap.nonLldPairWitness`, `LinearMap.not_isLocallyLinearlyDependent_nonLldPairWitness`,
  `LinearMap.finrank_range_nonLldPairWitness_zero`.

## References

* Benjamin Bachner, *Linear sofic representations of amenable algebras*, arXiv:2602.05039 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

open Matrix Module Submodule

/-! ### Section 1: Definition, Characterizations, and Equivalence Invariance -/

section BasicAndInvariance

variable {K U V U' V' : Type*} [Field K]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V']

/-- A finite tuple of `K`-linear maps `T : Fin d → (U →ₗ[K] V)` is *locally linearly dependent*
if for every `u : U`, the evaluated family `fun i ↦ T i u` fails to be `K`-linearly
independent. -/
def IsLocallyLinearlyDependent {d : ℕ} (T : Fin d → (U →ₗ[K] V)) : Prop :=
  ∀ u : U, ¬ LinearIndependent K (fun i ↦ T i u)

/-- Definitional characterization of `LinearMap.IsLocallyLinearlyDependent`. -/
theorem isLocallyLinearlyDependent_def {d : ℕ} (T : Fin d → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T ↔ ∀ u : U, ¬ LinearIndependent K (fun i ↦ T i u) :=
  Iff.rfl

/-- A tuple `T : Fin d → (U →ₗ[K] V)` is locally linearly dependent if and only if at every
vector `u : U`, there exists a nonzero scalar tuple `α : Fin d → K` with
`∑ i, α i • T i u = 0`. -/
theorem isLocallyLinearlyDependent_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T ↔
      ∀ u : U, ∃ α : Fin d → K, α ≠ 0 ∧ ∑ i, α i • T i u = 0 := by
  classical
  refine forall_congr' fun u ↦ ?_
  rw [Fintype.linearIndependent_iff]
  push Not
  simp only [Function.ne_iff]
  exact exists_congr fun α ↦ and_comm

/-- Operator-combination form of `LinearMap.isLocallyLinearlyDependent_iff`: at every `u : U`,
some nonzero scalar tuple `α : Fin d → K` satisfies `(∑ i, α i • T i) u = 0`. -/
theorem isLocallyLinearlyDependent_iff_sum_smul {d : ℕ} (T : Fin d → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T ↔
      ∀ u : U, ∃ α : Fin d → K, α ≠ 0 ∧ (∑ i, α i • T i) u = 0 := by
  simp only [isLocallyLinearlyDependent_iff, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Kernel characterization of `LinearMap.IsLocallyLinearlyDependent`: `T` is locally linearly
dependent iff `ker (Fintype.linearCombination K (fun i ↦ T i u)) ≠ ⊥` at every `u : U`. -/
theorem isLocallyLinearlyDependent_iff_ker_ne_bot {d : ℕ} (T : Fin d → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T ↔
      ∀ u : U, LinearMap.ker (Fintype.linearCombination K (fun i ↦ T i u)) ≠ ⊥ := by
  refine forall_congr' fun u ↦ not_congr ?_
  rw [linearIndependent_iff_injective_fintypeLinearCombination, LinearMap.ker_eq_bot]

/-- The empty operator family (`d = 0`) is never locally linearly dependent. -/
@[simp]
theorem not_isLocallyLinearlyDependent_fin_zero (T : Fin 0 → (U →ₗ[K] V)) :
    ¬ IsLocallyLinearlyDependent T := by
  intro hT
  exact hT 0 linearIndependent_empty_type

/-- A singleton family (`d = 1`) is locally linearly dependent iff its unique operator is `0`. -/
@[simp]
theorem isLocallyLinearlyDependent_fin_one_iff (T : Fin 1 → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T ↔ T 0 = 0 := by
  constructor
  · intro hT
    refine LinearMap.ext fun u ↦ ?_
    have hnot := hT u
    rw [linearIndependent_unique_iff] at hnot
    push Not at hnot
    simpa using hnot
  · intro h0 u hli
    have hz : T 0 u = 0 := by simp [h0]
    exact hli.ne_zero 0 hz

/-- Global linear dependence implies local linear dependence. -/
theorem IsLocallyLinearlyDependent.of_not_linearIndependent {d : ℕ} {T : Fin d → (U →ₗ[K] V)}
    (hT : ¬ LinearIndependent K T) : IsLocallyLinearlyDependent T := by
  classical
  rw [Fintype.linearIndependent_iff] at hT
  push Not at hT
  obtain ⟨α, hsum, i₀, hi₀⟩ := hT
  rw [isLocallyLinearlyDependent_iff_sum_smul]
  intro u
  exact ⟨α, Function.ne_iff.mpr ⟨i₀, hi₀⟩, by simp [hsum]⟩

/-- Any tuple containing the zero linear map is locally linearly dependent. -/
theorem IsLocallyLinearlyDependent.of_exists_eq_zero {d : ℕ} {T : Fin d → (U →ₗ[K] V)}
    (h0 : ∃ i, T i = 0) : IsLocallyLinearlyDependent T := by
  obtain ⟨i, hi⟩ := h0
  intro u hli
  exact hli.ne_zero i (by simp [hi])

/-- If a subfamily obtained via an injective reindexing `f : Fin d → Fin d'` is locally linearly
dependent, then the ambient family `T : Fin d' → (U →ₗ[K] V)` is locally linearly dependent. -/
theorem IsLocallyLinearlyDependent.comp_of_injective {d d' : ℕ} {T : Fin d' → (U →ₗ[K] V)}
    {f : Fin d → Fin d'} (hf : Function.Injective f)
    (hTf : IsLocallyLinearlyDependent (T ∘ f)) : IsLocallyLinearlyDependent T := by
  intro u hli
  exact hTf u (hli.comp f hf)

/-- Local linear dependence is invariant under index reindexing along an equivalence
`σ : Fin d' ≃ Fin d`. -/
theorem isLocallyLinearlyDependent_comp_equiv_iff {d d' : ℕ} (T : Fin d → (U →ₗ[K] V))
    (σ : Fin d' ≃ Fin d) :
    IsLocallyLinearlyDependent (T ∘ σ) ↔ IsLocallyLinearlyDependent T := by
  refine ⟨fun h u hli ↦ h u (hli.comp σ σ.injective), fun h u hli ↦ h u ?_⟩
  have heq : (fun i ↦ T i u) = (fun i ↦ (T ∘ σ) (σ.symm i) u) := by
    funext i
    simp
  rw [heq]
  exact hli.comp σ.symm σ.symm.injective

/-- Precomposing with a surjective linear map preserves and reflects local linear dependence. -/
theorem isLocallyLinearlyDependent_comp_surjective_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    {f : U' →ₗ[K] U} (hf : Function.Surjective f) :
    IsLocallyLinearlyDependent (fun i ↦ T i ∘ₗ f) ↔ IsLocallyLinearlyDependent T := by
  constructor
  · intro h u
    obtain ⟨u', rfl⟩ := hf u
    simpa using h u'
  · intro h u'
    simpa using h (f u')

/-- Precomposing with a domain linear equivalence preserves and reflects local linear
dependence. -/
theorem isLocallyLinearlyDependent_comp_linearEquiv_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    (eU : U' ≃ₗ[K] U) :
    IsLocallyLinearlyDependent (fun i ↦ T i ∘ₗ (eU : U' →ₗ[K] U)) ↔
      IsLocallyLinearlyDependent T :=
  isLocallyLinearlyDependent_comp_surjective_iff T eU.surjective

/-- Postcomposing with an injective linear map preserves and reflects local linear dependence. -/
theorem isLocallyLinearlyDependent_injective_comp_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    {g : V →ₗ[K] V'} (hg : Function.Injective g) :
    IsLocallyLinearlyDependent (fun i ↦ g ∘ₗ T i) ↔ IsLocallyLinearlyDependent T := by
  refine forall_congr' fun u ↦ not_congr ?_
  exact LinearMap.linearIndependent_iff g (LinearMap.ker_eq_bot.mpr hg) (v := fun i ↦ T i u)

/-- Postcomposing with a codomain linear equivalence preserves and reflects local linear
dependence. -/
theorem isLocallyLinearlyDependent_linearEquiv_comp_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    (eV : V ≃ₗ[K] V') :
    IsLocallyLinearlyDependent (fun i ↦ (eV : V →ₗ[K] V') ∘ₗ T i) ↔
      IsLocallyLinearlyDependent T :=
  isLocallyLinearlyDependent_injective_comp_iff T eV.injective

/-- Simultaneous invariance of local linear dependence under index, domain, and codomain
equivalences. -/
theorem isLocallyLinearlyDependent_congr_equiv {d d' : ℕ} (T : Fin d → (U →ₗ[K] V))
    (σ : Fin d' ≃ Fin d) (eU : U' ≃ₗ[K] U) (eV : V ≃ₗ[K] V') :
    IsLocallyLinearlyDependent (fun i ↦ (eV : V →ₗ[K] V') ∘ₗ T (σ i) ∘ₗ (eU : U' →ₗ[K] U)) ↔
      IsLocallyLinearlyDependent T := by
  rw [isLocallyLinearlyDependent_linearEquiv_comp_iff (fun i ↦ T (σ i) ∘ₗ (eU : U' →ₗ[K] U)) eV]
  rw [isLocallyLinearlyDependent_comp_linearEquiv_iff (fun i ↦ T (σ i)) eU]
  exact isLocallyLinearlyDependent_comp_equiv_iff T σ

private theorem isLocallyLinearlyDependent_matrix_mul {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    (A : Matrix.GeneralLinearGroup (Fin d) K) (hT : IsLocallyLinearlyDependent T) :
    IsLocallyLinearlyDependent (fun i ↦ ∑ j, (A : Matrix (Fin d) (Fin d) K) i j • T j) := by
  classical
  rw [isLocallyLinearlyDependent_iff_sum_smul] at hT ⊢
  intro u
  obtain ⟨α, hα, hsum⟩ := hT u
  let A₀ : Matrix (Fin d) (Fin d) K := A.val
  let B₀ : Matrix (Fin d) (Fin d) K := (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) K).val
  have hBA : B₀ * A₀ = 1 := by
    change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = 1
    simp
  let β : Fin d → K := fun j ↦ ∑ i, α i * B₀ i j
  refine ⟨β, ?_, ?_⟩
  · intro hβ
    apply hα
    ext k
    have h0 : ∑ j, β j * A₀ j k = 0 := by simp [hβ]
    calc
      α k = ∑ i, α i * (1 : Matrix (Fin d) (Fin d) K) i k := by
          simp [Matrix.one_apply]
      _ = ∑ i, α i * (B₀ * A₀) i k := by rw [hBA]
      _ = ∑ i, α i * ∑ j, B₀ i j * A₀ j k := by simp [Matrix.mul_apply]
      _ = ∑ j, β j * A₀ j k := by
          simp_rw [β, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := h0
  · calc
      (∑ j, β j • ∑ k, A₀ j k • T k) u
          = ∑ j, β j • ∑ k, A₀ j k • T k u := by simp
      _ = ∑ i, α i • ∑ k, (B₀ * A₀) i k • T k u := by
          simp_rw [β, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ i, α i • ∑ k, (1 : Matrix (Fin d) (Fin d) K) i k • T k u := by rw [hBA]
      _ = ∑ i, α i • T i u := by simp [Matrix.one_apply]
      _ = 0 := by simpa using hsum

/-- Local linear dependence is invariant under invertible linear changes of the operator
tuple via `Matrix.GeneralLinearGroup (Fin d) K`. -/
theorem isLocallyLinearlyDependent_matrix_action_iff {d : ℕ} (T : Fin d → (U →ₗ[K] V))
    (A : Matrix.GeneralLinearGroup (Fin d) K) :
    IsLocallyLinearlyDependent (fun i ↦ ∑ j, (A : Matrix (Fin d) (Fin d) K) i j • T j) ↔
      IsLocallyLinearlyDependent T := by
  refine ⟨fun h ↦ ?_, isLocallyLinearlyDependent_matrix_mul T A⟩
  have hinv := isLocallyLinearlyDependent_matrix_mul _ A⁻¹ h
  let A₀ : Matrix (Fin d) (Fin d) K := A.val
  let B₀ : Matrix (Fin d) (Fin d) K := (A⁻¹ : Matrix.GeneralLinearGroup (Fin d) K).val
  have hBA : B₀ * A₀ = 1 := by
    change ((A⁻¹ * A : Matrix.GeneralLinearGroup (Fin d) K) : Matrix (Fin d) (Fin d) K) = 1
    simp
  have heq : (fun i ↦ ∑ j, ((↑A⁻¹ : Matrix (Fin d) (Fin d) K) i j) •
      ∑ k, ((↑A : Matrix (Fin d) (Fin d) K) j k) • T k) = T := by
    ext i u
    change (∑ j, B₀ i j • ∑ k, A₀ j k • T k) u = T i u
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    calc
      ∑ j, B₀ i j • ∑ k, A₀ j k • T k u
          = ∑ k, (∑ j, B₀ i j * A₀ j k) • T k u := by
            simp_rw [Finset.smul_sum, smul_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [Finset.sum_smul]
      _ = ∑ k, ((B₀ * A₀) i k) • T k u := by simp [Matrix.mul_apply]
      _ = ∑ k, ((1 : Matrix (Fin d) (Fin d) K) i k) • T k u := by rw [hBA]
      _ = T i u := by simp [Matrix.one_apply]
  rwa [heq] at hinv

/-- At every point `u : U`, the span of the evaluations `{T i u | i : Fin d}` of a locally
linearly dependent family has dimension at most `d - 1`. -/
theorem IsLocallyLinearlyDependent.finrank_span_le {d : ℕ} {T : Fin d → (U →ₗ[K] V)}
    (hT : IsLocallyLinearlyDependent T) (u : U) :
    Module.finrank K (Submodule.span K (Set.range fun i ↦ T i u)) ≤ d - 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd hT (not_isLocallyLinearlyDependent_fin_zero T)
  have hle : Module.finrank K (Submodule.span K (Set.range fun i ↦ T i u)) ≤ d := by
    change (Set.range fun i ↦ T i u).finrank K ≤ d
    simpa [Fintype.card_fin] using finrank_range_le_card (R := K) (b := fun i ↦ T i u)
  have hne : Module.finrank K (Submodule.span K (Set.range fun i ↦ T i u)) ≠ d := by
    intro heq
    apply hT u
    refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
    rw [Fintype.card_fin]
    exact heq.symm
  omega

/-- Any `d`-tuple of linear maps into a space of dimension strictly less than `d` is
automatically locally linearly dependent. -/
theorem isLocallyLinearlyDependent_of_finrank_lt {d : ℕ} [Module.Finite K V]
    (hdim : Module.finrank K V < d) (T : Fin d → (U →ₗ[K] V)) :
    IsLocallyLinearlyDependent T := by
  intro u hli
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end BasicAndInvariance

/-! ### Section 2: Finite-Field Double-Counting Proof -/

section FiniteFieldCase

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private theorem exists_linearIndependent_of_not_finite_or_le {d : ℕ} (hd : 0 < d)
    (W : Submodule K V) (hW : ¬ (Module.Finite K W ∧ Module.finrank K W ≤ d - 1)) :
    ∃ f : Fin d → W, LinearIndependent K f := by
  by_cases hfin : Module.Finite K W
  · have hge : d ≤ Module.finrank K W := by
      have hnot : ¬ Module.finrank K W ≤ d - 1 := fun h ↦ hW ⟨hfin, h⟩
      omega
    exact exists_linearIndependent_of_le_finrank hge
  · have hrank : (d : Cardinal) ≤ Module.rank K W := by
      have hinf : Cardinal.aleph0 ≤ Module.rank K W := by
        rw [← not_lt, Module.rank_lt_aleph0_iff]
        exact hfin
      exact (Cardinal.natCast_lt_aleph0.le).trans hinf
    exact exists_linearIndependent_of_le_rank hrank

/-- **Finite-field case of the Brešar–Meshulam–Šemrl theorem**: over any finite field `K`,
a locally linearly dependent tuple `T : Fin d → (U →ₗ[K] V)` admits a nonzero scalar combination
`∑ i, α i • T i` whose range is finite-dimensional of dimension at most `d - 1`. -/
theorem exists_finrank_range_le_of_finite [Finite K] {d : ℕ}
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.Finite K (LinearMap.range (∑ i, α i • T i)) ∧
      Module.finrank K (LinearMap.range (∑ i, α i • T i)) ≤ d - 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd hT (not_isLocallyLinearlyDependent_fin_zero T)
  have : Fintype K := Fintype.ofFinite K
  set q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  by_contra! hcontra
  let A : Finset (Fin d → K) := (Finset.univ : Finset (Fin d → K)).erase 0
  have hA_card : A.card = q ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hex_u : ∀ α : A, ∃ u : Fin d → U,
      LinearIndependent K (fun j ↦ (∑ i, α.val i • T i) (u j)) := by
    intro ⟨α, hα⟩
    have hαne : α ≠ 0 := Finset.ne_of_mem_erase hα
    have hnot : ¬ (Module.Finite K (LinearMap.range (∑ i, α i • T i)) ∧
        Module.finrank K (LinearMap.range (∑ i, α i • T i)) ≤ d - 1) :=
      fun ⟨hf, hl⟩ ↦ absurd hl (not_le_of_gt (hcontra α hαne hf))
    obtain ⟨f, hf⟩ :=
      exists_linearIndependent_of_not_finite_or_le hd (LinearMap.range (∑ i, α i • T i)) hnot
    have hmem : ∀ j, ∃ x : U, (∑ i, α i • T i) x = (f j : V) := fun j ↦ (f j).property
    choose u hu using hmem
    refine ⟨u, ?_⟩
    have hsub : (fun j ↦ (∑ i, α i • T i) (u j)) = (↑) ∘ f := funext hu
    rw [hsub]
    exact hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  choose u hu using hex_u
  let U₀ : Submodule K U := Submodule.span K (Set.range fun p : A × Fin d ↦ u p.1 p.2)
  have hU₀_fin : Module.Finite K U₀ := Module.Finite.span_of_finite K (Set.finite_range _)
  have hU₀_finite : Finite U₀ := by
    have hcardK : 0 < Nat.card K := Nat.card_pos
    refine (Nat.card_pos_iff.mp ?_).2
    rw [Module.natCard_eq_pow_finrank (K := K) (V := U₀)]
    exact pow_pos hcardK _
  have : Fintype U₀ := Fintype.ofFinite U₀
  set m := Module.finrank K U₀
  have hU₀_card : Fintype.card U₀ = q ^ m := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := K) (V := U₀),
      Nat.card_eq_fintype_card]
  have hdm : d ≤ m := by
    let α₀ : Fin d → K := fun _ ↦ 1
    have hα₀ : α₀ ∈ A := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h0
      have h00 := congrFun h0 ⟨0, hd⟩
      simp [α₀] at h00
    let a₀ : A := ⟨α₀, hα₀⟩
    let w : Fin d → U₀ := fun j ↦ ⟨u a₀ j, Submodule.subset_span ⟨(a₀, j), rfl⟩⟩
    have hw : LinearIndependent K w := by
      refine LinearIndependent.of_comp ((∑ i, α₀ i • T i) ∘ₗ U₀.subtype) ?_
      simpa [w, a₀, Function.comp_def] using hu a₀
    simpa [Fintype.card_fin, m] using hw.fintype_card_le_finrank
  let P : Finset (U₀ × (Fin d → K)) :=
    (Finset.univ ×ˢ A).filter fun p ↦ (∑ i, p.2 i • T i) (p.1 : U) = 0
  have hP_lower : q ^ m * (q - 1) ≤ P.card := by
    have hsum : P.card = ∑ x : U₀, (A.filter fun α ↦ (∑ i, α i • T i) (x : U) = 0).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    have hconst : q ^ m * (q - 1) = ∑ _x : U₀, (q - 1) := by
      simp [hU₀_card]
    rw [hsum, hconst]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    let ev : (Fin d → K) →ₗ[K] V := Fintype.linearCombination K (fun i ↦ T i (x : U))
    have hker_ne : LinearMap.ker ev ≠ ⊥ := by
      intro hbot
      apply hT (x : U)
      rwa [linearIndependent_iff_injective_fintypeLinearCombination, ← LinearMap.ker_eq_bot]
    have hker_dim : 1 ≤ Module.finrank K (LinearMap.ker ev) :=
      Submodule.one_le_finrank_iff.mpr hker_ne
    have hker_card : Nat.card (LinearMap.ker ev) = q ^ Module.finrank K (LinearMap.ker ev) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker ev),
        Nat.card_eq_fintype_card]
    have hker_finset :
        (Finset.univ.filter fun α : Fin d → K ↦ α ∈ LinearMap.ker ev).card =
          q ^ Module.finrank K (LinearMap.ker ev) := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, hker_card]
    have hfilt_eq :
        (A.filter fun α ↦ (∑ i, α i • T i) (x : U) = 0) =
          (Finset.univ.filter fun α : Fin d → K ↦ α ∈ LinearMap.ker ev).erase 0 := by
      ext α
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, LinearMap.mem_ker,
        Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply, ev, A]
      tauto
    rw [hfilt_eq, Finset.card_erase_of_mem (by simp), hker_finset]
    simpa using Nat.sub_le_sub_right (Nat.pow_le_pow_right hq.le hker_dim) 1
  have hP_upper : P.card ≤ (q ^ d - 1) * q ^ (m - d) := by
    have hsum : P.card = ∑ α ∈ A, (Finset.univ.filter fun x : U₀ ↦
        (∑ i, α i • T i) (x : U) = 0).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.card_filter]
    have hconst : (q ^ d - 1) * q ^ (m - d) = ∑ _α ∈ A, q ^ (m - d) := by
      simp [hA_card]
    rw [hsum, hconst]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    let Sα : U₀ →ₗ[K] V := (∑ i, α i • T i) ∘ₗ U₀.subtype
    have hrk : Module.finrank K (LinearMap.range Sα) + Module.finrank K (LinearMap.ker Sα) = m :=
      LinearMap.finrank_range_add_finrank_ker Sα
    have hrange_ge : d ≤ Module.finrank K (LinearMap.range Sα) := by
      let f : Fin d → LinearMap.range Sα := fun j ↦
        ⟨Sα ⟨u ⟨α, hα⟩ j, Submodule.subset_span ⟨(⟨α, hα⟩, j), rfl⟩⟩,
          LinearMap.mem_range_self _ _⟩
      have hf : LinearIndependent K f := by
        refine LinearIndependent.of_comp (Submodule.subtype (LinearMap.range Sα)) ?_
        simpa [f, Sα, Function.comp_def] using hu ⟨α, hα⟩
      simpa [Fintype.card_fin] using hf.fintype_card_le_finrank
    have hker_le : Module.finrank K (LinearMap.ker Sα) ≤ m - d := by omega
    have hker_card :
        (Finset.univ.filter fun x : U₀ ↦ (∑ i, α i • T i) (x : U) = 0).card =
          q ^ Module.finrank K (LinearMap.ker Sα) := by
      have h1 : (Finset.univ.filter fun x : U₀ ↦ (∑ i, α i • T i) (x : U) = 0) =
          Finset.univ.filter fun x : U₀ ↦ x ∈ LinearMap.ker Sα := by
        ext x; simp [Sα, LinearMap.mem_ker]
      rw [h1, ← Fintype.card_subtype, Fintype.card_eq_nat_card,
        Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker Sα), Nat.card_eq_fintype_card]
    rw [hker_card]
    exact Nat.pow_le_pow_right hq.le hker_le
  have hlt : (q ^ d - 1) * q ^ (m - d) < q ^ m := by
    have hpos_d : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
    have hpos_md : 1 ≤ q ^ (m - d) := Nat.one_le_pow (m - d) q (by omega)
    have hmul : (q ^ d - 1) * q ^ (m - d) + q ^ (m - d) = q ^ m := by
      calc
        (q ^ d - 1) * q ^ (m - d) + q ^ (m - d)
            = (q ^ d - 1 + 1) * q ^ (m - d) := by ring
        _ = q ^ d * q ^ (m - d) := by rw [Nat.sub_add_cancel hpos_d]
        _ = q ^ (d + (m - d)) := by rw [← pow_add]
        _ = q ^ m := by rw [Nat.add_sub_cancel' hdm]
    omega
  have hle_qm : q ^ m ≤ q ^ m * (q - 1) :=
    Nat.le_mul_of_pos_right (q ^ m) (Nat.sub_pos_of_lt hq)
  omega

end FiniteFieldCase

/-! ### Section 3: Infinite-Field Polynomial Proof -/

section InfiniteFieldCase

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private theorem exists_mem_span_of_infinite_aux {d : ℕ} {T : Fin d → (U →ₗ[K] V)}
    [Infinite K] {u₀ : U}
    (hmax : ∀ u : U,
      Module.finrank K (Submodule.span K (Set.range fun i ↦ T i u)) ≤
        Module.finrank K (Submodule.span K (Set.range fun i ↦ T i u₀)))
    {I : Finset (Fin d)} (hI_ind : LinearIndependent K (fun i : I ↦ T i.val u₀))
    (hI_span : Submodule.span K (Set.range fun i : I ↦ T i.val u₀) =
      Submodule.span K (Set.range fun i ↦ T i u₀))
    (S : U →ₗ[K] V) (hS_range : ∀ u : U, S u ∈ Submodule.span K (Set.range fun i ↦ T i u))
    (hSu₀ : S u₀ = 0) (v : U) :
    S v ∈ Submodule.span K (Set.range fun i ↦ T i u₀) := by
  classical
  let E : Submodule K V := Submodule.span K (Set.range fun i ↦ T i u₀)
  let b0 : Basis I K (Submodule.span K (Set.range fun i : I ↦ T i.val u₀)) := Basis.span hI_ind
  let b : Basis I K E := b0.map (LinearEquiv.ofEq _ _ hI_span)
  have hb_apply : ∀ i : I, (b i : V) = T i.val u₀ := fun i ↦ by
    simp [b, b0]
  have hE_fin : Module.Finite K E := Module.Finite.of_basis b
  have hI_card : Fintype.card I = Module.finrank K E := (Module.finrank_eq_card_basis b).symm
  obtain ⟨F, hEF⟩ := E.exists_isCompl
  let πE : V →ₗ[K] E := E.projectionOnto F hEF
  let πF : V →ₗ[K] F := F.projectionOnto E hEF.symm
  rw [← Submodule.projectionOnto_apply_eq_zero_iff (p := F) (q := E) hEF.symm]
  rw [← Module.forall_dual_apply_eq_zero_iff K (πF (S v))]
  intro φ
  let B : Matrix I I K := Matrix.of fun j i ↦ b.repr (πE (T i.val v)) j
  let P : Matrix I I (Polynomial K) :=
    (1 : Matrix I I (Polynomial K)) + (Polynomial.X : Polynomial K) • B.map Polynomial.C
  let p : Polynomial K := P.det
  have hp_eval : ∀ lam : K,
      p.eval lam = ((1 : Matrix I I K) + lam • B).det := by
    intro lam
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext j i
    simp [P, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [mul_comm]
  have hp_zero : p.eval 0 = 1 := by simp [hp_eval 0]
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp_zero
  let yE : I → K := fun j ↦ b.repr (πE (S v)) j
  let qLhs : Polynomial K := p * Polynomial.C (φ (πF (S v)))
  let qRhs : Polynomial K :=
    Polynomial.X * ∑ i : I,
      (P.adjugate *ᵥ (fun j ↦ Polynomial.C (yE j))) i * Polynomial.C (φ (πF (T i.val v)))
  have hgood : Set.Infinite {lam : K | lam ≠ 0 ∧ p.eval lam ≠ 0} := by
    have hsub :
        ({lam : K | lam ≠ 0 ∧ p.eval lam ≠ 0})ᶜ ⊆ ({0} ∪ (p.roots.toFinset : Set K)) := by
      intro lam hlam
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not] at hlam
      by_cases hl0 : lam = 0
      · left; exact hl0
      · right; exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hp_ne).mpr (hlam hl0)))
    have hfin_compl : ({lam : K | lam ≠ 0 ∧ p.eval lam ≠ 0})ᶜ.Finite :=
      ((Set.finite_singleton 0).union (Finset.finite_toSet _)).subset hsub
    exact Set.infinite_of_finite_compl hfin_compl
  have heq_eval : Set.Infinite {lam : K | qLhs.eval lam = qRhs.eval lam} := by
    refine hgood.mono fun lam hlam ↦ ?_
    obtain ⟨hlam_ne, hp_lam⟩ := hlam
    let M : Matrix I I K := (1 : Matrix I I K) + lam • B
    have hM_det : M.det = p.eval lam := (hp_eval lam).symm
    have hM_ne : M.det ≠ 0 := hM_det ▸ hp_lam
    have hπE_Tu : ∀ i : I,
        b.repr (πE (T i.val (u₀ + lam • v))) = fun j ↦ M j i := by
      intro i
      ext j
      have hTi_mem : T i.val u₀ ∈ E := Submodule.subset_span ⟨i.val, rfl⟩
      have hπE_u₀ : πE (T i.val u₀) = b i := by
        rw [Submodule.projectionOnto_apply_of_mem_left hEF hTi_mem]
        ext
        exact (hb_apply i).symm
      simp only [map_add, map_smul, hπE_u₀, Basis.repr_self, add_apply,
        smul_apply, Finsupp.single_apply, smul_eq_mul, M, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, B, Matrix.of_apply]
    have hInd_lam : LinearIndependent K (fun i : I ↦ T i.val (u₀ + lam • v)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hπE_sum : ∑ i : I, c i • πE (T i.val (u₀ + lam • v)) = 0 := by
        calc
          ∑ i : I, c i • πE (T i.val (u₀ + lam • v))
              = πE (∑ i : I, c i • T i.val (u₀ + lam • v)) := by
                  rw [map_sum]
                  refine Finset.sum_congr rfl fun i _ ↦ (map_smul πE (c i) _).symm
          _ = 0 := by rw [hc, map_zero]
      have hM_c : M *ᵥ c = 0 := by
        ext j
        have h0 := congr_arg (fun z ↦ b.repr z j) hπE_sum
        rw [map_sum, map_zero, FunLike.coe_zero, Pi.zero_apply, sum_apply] at h0
        simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hπE_Tu] at h0
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h0
      have hadj : M.det • c = 0 := by
        calc
          M.det • c = (M.adjugate * M) *ᵥ c := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = M.adjugate *ᵥ (M *ᵥ c) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hM_c, Matrix.mulVec_zero]
      intro i
      have hi := congrFun hadj i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hM_ne, false_or] at hi
      exact hi
    let E_lam : Submodule K V := Submodule.span K (Set.range fun i ↦ T i (u₀ + lam • v))
    let E_I : Submodule K V := Submodule.span K (Set.range fun i : I ↦ T i.val (u₀ + lam • v))
    have hEI_le : E_I ≤ E_lam :=
      Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩)
    have hE_lam_fin : Module.Finite K E_lam := Module.Finite.span_of_finite K (Set.finite_range _)
    have hEI_dim : Module.finrank K E_I = Fintype.card I := by
      simpa [E_I] using finrank_span_eq_card hInd_lam
    have hE_lam_dim : Module.finrank K E_lam ≤ Fintype.card I := by
      simpa [E_lam, E, hI_card] using hmax (u₀ + lam • v)
    have hEI_eq : E_I = E_lam :=
      Submodule.eq_of_le_of_finrank_le hEI_le (hEI_dim.symm ▸ hE_lam_dim)
    have hS_mem : S (u₀ + lam • v) ∈ E_I := hEI_eq ▸ hS_range (u₀ + lam • v)
    have hS_eval : S (u₀ + lam • v) = lam • S v := by
      simp [map_add, map_smul, hSu₀]
    rw [hS_eval] at hS_mem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hS_mem
    have hMc : M *ᵥ c = lam • yE := by
      ext j
      have h0 := congr_arg (fun z ↦ b.repr (πE z) j) hc
      rw [map_sum, map_sum, sum_apply, map_smul, map_smul,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h0
      simp_rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hπE_Tu] at h0
      simpa [Matrix.mulVec, dotProduct, yE, mul_comm] using h0
    have hdet_c : p.eval lam • c = lam • (M.adjugate *ᵥ yE) := by
      calc
        p.eval lam • c = M.det • c := by rw [hM_det]
        _ = (M.adjugate * M) *ᵥ c := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = M.adjugate *ᵥ (M *ᵥ c) := by rw [Matrix.mulVec_mulVec]
        _ = M.adjugate *ᵥ (lam • yE) := by rw [hMc]
        _ = lam • (M.adjugate *ᵥ yE) := by rw [Matrix.mulVec_smul]
    have hπF_eq : πF (S v) = ∑ i : I, c i • πF (T i.val v) := by
      have h0 := congr_arg πF hc
      have hπF_Tu : ∀ i : I, πF (T i.val (u₀ + lam • v)) = lam • πF (T i.val v) := by
        intro i
        have hmem : T i.val u₀ ∈ E := Submodule.subset_span ⟨i.val, rfl⟩
        have hzero : πF (T i.val u₀) = 0 :=
          Submodule.projectionOnto_apply_of_mem_right hEF.symm hmem
        simp [map_add, map_smul, hzero]
      rw [map_sum, map_smul] at h0
      have h1 : (∑ i : I, πF (c i • T i.val (u₀ + lam • v))) =
          lam • ∑ i : I, c i • πF (T i.val v) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hπF_Tu i, smul_comm]
      exact smul_right_injective F hlam_ne (h1.symm.trans h0).symm
    have hp_πF : p.eval lam • πF (S v) =
        lam • ∑ i : I, (M.adjugate *ᵥ yE) i • πF (T i.val v) := by
      calc
        p.eval lam • πF (S v) = ∑ i : I, (p.eval lam * c i) • πF (T i.val v) := by
          rw [hπF_eq, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
        _ = ∑ i : I, (lam * (M.adjugate *ᵥ yE) i) • πF (T i.val v) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := congrFun hdet_c i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          rw [hi]
        _ = lam • ∑ i : I, (M.adjugate *ᵥ yE) i • πF (T i.val v) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    have hφ := congr_arg φ hp_πF
    simp only [map_smul, map_sum, smul_eq_mul] at hφ
    have hadj_map : P.adjugate.map (Polynomial.evalRingHom lam) = M.adjugate := by
      have hPM : P.map (Polynomial.evalRingHom lam) = M := by
        ext j i
        simp [P, M, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply]
        split_ifs <;> simp [mul_comm]
      rw [← hPM, ← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
    have heval_rhs : qRhs.eval lam =
        lam * ∑ i : I, (M.adjugate *ᵥ yE) i * φ (πF (T i.val v)) := by
      rw [← Polynomial.coe_evalRingHom]
      simp only [qRhs, map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_X,
        Polynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Matrix.mulVec, dotProduct, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      congr 1
      exact congrFun (congrFun hadj_map i) j
    change qLhs.eval lam = qRhs.eval lam
    rw [heval_rhs]
    simp only [qLhs, Polynomial.eval_mul, Polynomial.eval_C, hφ]
  have hpoly : qLhs = qRhs := Polynomial.eq_of_infinite_eval_eq qLhs qRhs heq_eval
  have heval0 := congr_arg (Polynomial.eval 0) hpoly
  simpa [qLhs, qRhs, hp_zero] using heval0

/-- **Infinite-field case of the Brešar–Meshulam–Šemrl theorem**: over any infinite field `K`,
a locally linearly dependent tuple `T : Fin d → (U →ₗ[K] V)` admits a nonzero scalar combination
`∑ i, α i • T i` whose range is finite-dimensional of dimension at most `d - 1`. -/
theorem exists_finrank_range_le_of_infinite [Infinite K] {d : ℕ}
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.Finite K (LinearMap.range (∑ i, α i • T i)) ∧
      Module.finrank K (LinearMap.range (∑ i, α i • T i)) ≤ d - 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact absurd hT (not_isLocallyLinearlyDependent_fin_zero T)
  let E_at : U → Submodule K V := fun u ↦ Submodule.span K (Set.range fun i ↦ T i u)
  have hlt : ∀ u : U, Module.finrank K (E_at u) < d := fun u ↦ by
    have hle := hT.finrank_span_le u
    change Module.finrank K (E_at u) ≤ d - 1 at hle
    omega
  let Kset : Finset (Fin d) :=
    Finset.univ.filter fun k ↦ ∃ u : U, Module.finrank K (E_at u) = k.val
  have hKset : Kset.Nonempty :=
    ⟨⟨Module.finrank K (E_at 0), hlt 0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩⟩
  let kmax := Kset.max' hKset
  have hkmax_mem := Finset.max'_mem Kset hKset
  obtain ⟨u₀, hu₀⟩ := (Finset.mem_filter.mp hkmax_mem).2
  have hmax : ∀ u : U, Module.finrank K (E_at u) ≤ Module.finrank K (E_at u₀) := by
    intro u
    have hu_mem : (⟨Module.finrank K (E_at u), hlt u⟩ : Fin d) ∈ Kset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩
    have hle := Finset.le_max' Kset _ hu_mem
    change Module.finrank K (E_at u) ≤ kmax.val at hle
    omega
  let E : Submodule K V := E_at u₀
  have hE_fin : Module.Finite K E := Module.Finite.span_of_finite K (Set.finite_range _)
  have hE_le : Module.finrank K E ≤ d - 1 := hT.finrank_span_le u₀
  obtain ⟨s, -, -, hs_span, hs_ind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := fun i ↦ T i u₀) (s := ∅) (t := Set.univ)
      (linearIndepOn_empty K _) (Set.empty_subset _)
  let I : Finset (Fin d) := s.toFinset
  have hI_ind : LinearIndependent K (fun i : I ↦ T i.val u₀) := by
    have hsub : LinearIndepOn K (fun i ↦ T i u₀) (I : Set (Fin d)) := by
      simpa [I] using hs_ind
    exact hsub.linearIndependent
  have hI_span : Submodule.span K (Set.range fun i : I ↦ T i.val u₀) = E := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.val, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi : T i u₀ ∈ Submodule.span K ((fun j ↦ T j u₀) '' s) :=
        hs_span ⟨i, Set.mem_univ i, rfl⟩
      have himg : (fun j ↦ T j u₀) '' s = Set.range fun j : I ↦ T j.val u₀ := by
        ext x
        simp [I]
      rwa [himg] at hi
  have hI_card : I.card = Module.finrank K E := by
    have hdim := finrank_span_eq_card hI_ind
    rw [hI_span, Fintype.card_coe] at hdim
    exact hdim.symm
  have hI_lt : I.card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hI_card]
    exact hlt u₀
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hI_lt
  have hi₀_mem : T i₀ u₀ ∈ Submodule.span K (Set.range fun i : I ↦ T i.val u₀) := by
    rw [hI_span]
    exact Submodule.subset_span ⟨i₀, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi₀_mem
  let α : Fin d → K := fun i ↦ (if i = i₀ then 1 else 0) - if hi : i ∈ I then a ⟨i, hi⟩ else 0
  have hα_ne : α ≠ 0 := by
    intro h0
    have := congrFun h0 i₀
    simp [α, hi₀] at this
  let S : U →ₗ[K] V := ∑ i, α i • T i
  have hS_eq : S = T i₀ - ∑ i : I, a i • T i.val := by
    ext u
    simp only [S, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, α, sub_smul,
      Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    congr 1
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi
        exact absurd (Finset.mem_univ i₀) hi
    · have hsub_sum :
          ∑ i ∈ I, (if hi : i ∈ I then a ⟨i, hi⟩ else 0) • T i u =
            ∑ i : Fin d, (if hi : i ∈ I then a ⟨i, hi⟩ else 0) • T i u :=
        Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hi]
      rw [← hsub_sum, ← Finset.sum_attach I fun i ↦ (if hi : i ∈ I then a ⟨i, hi⟩ else 0) • T i u]
      change (∑ i : I, (if hi : i.val ∈ I then a ⟨i.val, hi⟩ else 0) • T i.val u) =
        ∑ i : I, a i • T i.val u
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.property]
  have hSu₀ : S u₀ = 0 := by
    rw [hS_eq, LinearMap.sub_apply, LinearMap.sum_apply]
    simp_rw [LinearMap.smul_apply]
    change T i₀ u₀ - ∑ i : I, a i • T i.val u₀ = 0
    rw [ha, sub_self]
  have hS_range : ∀ u : U, S u ∈ E_at u := fun u ↦ by
    simp only [S, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hrange_le : LinearMap.range S ≤ E := by
    rintro _ ⟨v, rfl⟩
    exact exists_mem_span_of_infinite_aux hmax hI_ind hI_span S hS_range hSu₀ v
  have hfin_range : Module.Finite K (LinearMap.range S) :=
    Module.Finite.of_injective (Submodule.inclusion hrange_le)
      (Submodule.inclusion_injective hrange_le)
  have hdim_range : Module.finrank K (LinearMap.range S) ≤ d - 1 :=
    (Submodule.finrank_mono hrange_le).trans hE_le
  exact ⟨α, hα_ne, hfin_range, hdim_range⟩

end InfiniteFieldCase

/-! ### Section 4: The Brešar–Meshulam–Šemrl Theorem and Corollaries -/

section MainTheorem

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- **Brešar–Meshulam–Šemrl Theorem**: for any field `K` and arbitrary `K`-vector spaces `U`
and `V`, if `T : Fin d → (U →ₗ[K] V)` is locally linearly dependent, then there exists a
nonzero scalar tuple `α : Fin d → K` such that the linear combination `∑ i, α i • T i` has
finite-dimensional range of dimension at most `d - 1`. -/
theorem exists_finrank_range_le_of_isLocallyLinearlyDependent {d : ℕ}
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.Finite K (LinearMap.range (∑ i, α i • T i)) ∧
      Module.finrank K (LinearMap.range (∑ i, α i • T i)) ≤ d - 1 := by
  rcases finite_or_infinite K with hfin | hinf
  · exact exists_finrank_range_le_of_finite hT
  · exact exists_finrank_range_le_of_infinite hT

/-- Cardinal-rank formulation of the Brešar–Meshulam–Šemrl theorem (un-totalized, requiring no
separate `Module.Finite` conjunct). -/
theorem exists_rank_range_le_of_isLocallyLinearlyDependent {d : ℕ}
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.rank K (LinearMap.range (∑ i, α i • T i)) ≤ ((d - 1 : ℕ) : Cardinal) := by
  obtain ⟨α, hα, hfin, hdim⟩ := exists_finrank_range_le_of_isLocallyLinearlyDependent hT
  refine ⟨α, hα, ?_⟩
  rw [← Module.finrank_eq_rank]
  exact Nat.cast_le.mpr hdim

/-- Strict inequality form of the Brešar–Meshulam–Šemrl theorem for `0 < d`. -/
theorem exists_finrank_range_lt_of_isLocallyLinearlyDependent {d : ℕ} (hd : 0 < d)
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.Finite K (LinearMap.range (∑ i, α i • T i)) ∧
      Module.finrank K (LinearMap.range (∑ i, α i • T i)) < d := by
  obtain ⟨α, hα, hfin, hdim⟩ := exists_finrank_range_le_of_isLocallyLinearlyDependent hT
  exact ⟨α, hα, hfin, by omega⟩

/-- Scalar-rank bound formulation of the Brešar–Meshulam–Šemrl theorem (dropping the
finite-range conjunct from the conclusion). -/
theorem exists_finrank_range_le {d : ℕ}
    {T : Fin d → (U →ₗ[K] V)} (hT : IsLocallyLinearlyDependent T) :
    ∃ α : Fin d → K, α ≠ 0 ∧
      Module.finrank K (LinearMap.range (∑ i, α i • T i)) ≤ d - 1 := by
  obtain ⟨α, hα, _, hdim⟩ := exists_finrank_range_le_of_isLocallyLinearlyDependent hT
  exact ⟨α, hα, hdim⟩

/-- Specialization of the Brešar–Meshulam–Šemrl theorem to two operators `T₀, T₁ : U →ₗ[K] V`:
if `T₀ u` and `T₁ u` are linearly dependent at every `u : U`, then some nontrivial combination
`c₀ • T₀ + c₁ • T₁` has range of dimension at most `1`. -/
theorem exists_finrank_range_le_one_of_pair {T₀ T₁ : U →ₗ[K] V}
    (hT : ∀ u : U, ¬ LinearIndependent K ![T₀ u, T₁ u]) :
    ∃ c₀ c₁ : K, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      Module.Finite K (LinearMap.range (c₀ • T₀ + c₁ • T₁)) ∧
      Module.finrank K (LinearMap.range (c₀ • T₀ + c₁ • T₁)) ≤ 1 := by
  let T : Fin 2 → (U →ₗ[K] V) := ![T₀, T₁]
  have heval : ∀ u : U, (fun i ↦ T i u) = ![T₀ u, T₁ u] := fun u ↦ by
    ext i
    fin_cases i <;> rfl
  have hT_lld : IsLocallyLinearlyDependent T := fun u ↦ by
    rw [heval u]
    exact hT u
  obtain ⟨α, hα, hfin, hdim⟩ := exists_finrank_range_le_of_isLocallyLinearlyDependent hT_lld
  have hc : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
    by_contra! hboth
    apply hα
    ext i
    fin_cases i <;> tauto
  have hsum : (∑ i, α i • T i) = α 0 • T₀ + α 1 • T₁ := by
    simp [T, Fin.sum_univ_two]
  rw [hsum] at hfin hdim
  exact ⟨α 0, α 1, hc, hfin, hdim⟩

end MainTheorem

/-! ### Section 5: Separation and Sharpness Witnesses -/

section Witnesses

/-- Concrete two-operator locally linearly dependent family on `ℚ³` whose operators are
globally linearly independent and whose nonzero combinations all have rank `1 = 2 - 1`. -/
noncomputable def lldPairWitness : Fin 2 → ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) :=
  ![ { toFun := fun u ↦ ![u 0, 0, 0]
       map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
       map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp },
     { toFun := fun u ↦ ![u 1, 0, 0]
       map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
       map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp } ]

/-- The operators in `LinearMap.lldPairWitness` are globally linearly independent over `ℚ`. -/
theorem linearIndependent_lldPairWitness : LinearIndependent ℚ lldPairWitness := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · have h0 := congrFun (DFunLike.congr_fun hc ![1, 0, 0]) 0
    simpa [lldPairWitness, Fin.sum_univ_two] using h0
  · have h0 := congrFun (DFunLike.congr_fun hc ![0, 1, 0]) 0
    simpa [lldPairWitness, Fin.sum_univ_two] using h0

/-- `LinearMap.lldPairWitness` is locally linearly dependent on `ℚ³`. -/
theorem isLocallyLinearlyDependent_lldPairWitness :
    IsLocallyLinearlyDependent lldPairWitness := by
  rw [isLocallyLinearlyDependent_iff]
  intro u
  by_cases hu : u 0 = 0 ∧ u 1 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp at h
    · ext k
      fin_cases k <;> simp [lldPairWitness, Fin.sum_univ_two, hu.1]
  · refine ⟨![u 1, -u 0], ?_, ?_⟩
    · intro h0
      apply hu
      have h00 := congrFun h0 0
      have h01 := congrFun h0 1
      simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h00 h01
      exact ⟨h01, h00⟩
    · ext k
      fin_cases k <;> simp [lldPairWitness, Fin.sum_univ_two, mul_comm]

/-- Every nonzero linear combination of `LinearMap.lldPairWitness` has range of dimension `1`. -/
theorem finrank_range_lldPairWitness {α : Fin 2 → ℚ} (hα : α ≠ 0) :
    Module.finrank ℚ (LinearMap.range (∑ i, α i • lldPairWitness i)) = 1 := by
  let S := ∑ i, α i • lldPairWitness i
  let e0 : Fin 3 → ℚ := ![1, 0, 0]
  have hrange : LinearMap.range S = Submodule.span ℚ {e0} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : S u = (α 0 * u 0 + α 1 * u 1) • e0 := by
        ext k
        fin_cases k <;> simp [S, lldPairWitness, Fin.sum_univ_two, e0]
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 := by
        by_contra! hboth
        apply hα
        ext i
        fin_cases i <;> tauto
      rcases hne with h0 | h1
      · refine ⟨![(α 0)⁻¹, 0, 0], ?_⟩
        ext k
        fin_cases k <;> simp [S, lldPairWitness, Fin.sum_univ_two, e0, mul_inv_cancel₀ h0]
      · refine ⟨![0, (α 1)⁻¹, 0], ?_⟩
        ext k
        fin_cases k <;> simp [S, lldPairWitness, Fin.sum_univ_two, e0, mul_inv_cancel₀ h1]
  rw [hrange]
  exact finrank_span_singleton (by intro h0; have := congrFun h0 0; simp [e0] at this)

/-- The three-operator cross-product family `u ↦ e_i × u` on `K³` for an arbitrary field `K`. -/
noncomputable def crossProductFamily (K : Type*) [Field K] :
    Fin 3 → ((Fin 3 → K) →ₗ[K] (Fin 3 → K)) :=
  ![ ( { toFun := fun u ↦ ![0, -u 2, u 1]
         map_add' := fun u v ↦ by
           ext k
           fin_cases k
           · simp
           · simp; ring
           · simp
         map_smul' := fun c u ↦ by
           ext k
           fin_cases k <;> simp } : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ),
     ( { toFun := fun u ↦ ![u 2, 0, -u 0]
         map_add' := fun u v ↦ by
           ext k
           fin_cases k
           · simp
           · simp
           · simp; ring
         map_smul' := fun c u ↦ by
           ext k
           fin_cases k <;> simp } : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ),
     ( { toFun := fun u ↦ ![-u 1, u 0, 0]
         map_add' := fun u v ↦ by
           ext k
           fin_cases k
           · simp; ring
           · simp
           · simp
         map_smul' := fun c u ↦ by
           ext k
           fin_cases k <;> simp } : (Fin 3 → K) →ₗ[K] (Fin 3 → K) ) ]

/-- Over any field `K`, the three operators of `LinearMap.crossProductFamily K` are globally
linearly independent. -/
theorem linearIndependent_crossProductFamily (K : Type*) [Field K] :
    LinearIndependent K (crossProductFamily K) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · have h := congrFun (DFunLike.congr_fun hc ![0, 1, 0]) 2
    simpa [crossProductFamily, Fin.sum_univ_three] using h
  · have h := congrFun (DFunLike.congr_fun hc ![0, 0, 1]) 0
    simpa [crossProductFamily, Fin.sum_univ_three] using h
  · have h := congrFun (DFunLike.congr_fun hc ![1, 0, 0]) 1
    simpa [crossProductFamily, Fin.sum_univ_three] using h

/-- Over any field `K` (finite or infinite, including characteristic `2`),
`LinearMap.crossProductFamily K` is locally linearly dependent. -/
theorem isLocallyLinearlyDependent_crossProductFamily (K : Type*) [Field K] :
    IsLocallyLinearlyDependent (crossProductFamily K) := by
  rw [isLocallyLinearlyDependent_iff]
  intro u
  by_cases hu : u = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp at h
    · ext k
      fin_cases k <;> simp [crossProductFamily, hu]
  · refine ⟨u, hu, ?_⟩
    ext k
    fin_cases k <;> (simp [crossProductFamily, Fin.sum_univ_three]; ring)

/-- Over any field `K`, every nonzero linear combination of `LinearMap.crossProductFamily K` has
range of dimension `2 = 3 - 1` (hence no nonzero combination has rank `≤ 1`). -/
theorem finrank_range_crossProductFamily (K : Type*) [Field K] {α : Fin 3 → K} (hα : α ≠ 0) :
    Module.finrank K (LinearMap.range (∑ i, α i • crossProductFamily K i)) = 2 := by
  let S : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := ∑ i, α i • crossProductFamily K i
  have hker : LinearMap.ker S = Submodule.span K {α} := by
    refine le_antisymm ?_ ?_
    · intro u hu
      rw [LinearMap.mem_ker] at hu
      have h0 : α 1 * u 2 - α 2 * u 1 = 0 := by
        have hc : α 1 * u 2 - α 2 * u 1 = S u 0 := by
          simp [S, crossProductFamily, Fin.sum_univ_three]; ring
        rw [hc, congrFun hu 0]; rfl
      have h1 : α 2 * u 0 - α 0 * u 2 = 0 := by
        have hc : α 2 * u 0 - α 0 * u 2 = S u 1 := by
          simp [S, crossProductFamily, Fin.sum_univ_three]; ring
        rw [hc, congrFun hu 1]; rfl
      have h2 : α 0 * u 1 - α 1 * u 0 = 0 := by
        have hc : α 0 * u 1 - α 1 * u 0 = S u 2 := by
          simp [S, crossProductFamily, Fin.sum_univ_three]; ring
        rw [hc, congrFun hu 2]; rfl
      have hne : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
        by_contra! h3
        apply hα
        ext i
        fin_cases i <;> tauto
      have hcoord : ∀ {a b x y : K}, a ≠ 0 → a * y - b * x = 0 → y = (x / a) * b := by
        intro a b x y ha heq
        have hmul : a * y = b * x := sub_eq_zero.mp heq
        calc
          y = a⁻¹ * (a * y) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = a⁻¹ * (b * x) := by rw [hmul]
          _ = (x / a) * b := by rw [div_eq_mul_inv]; ring
      have hneg_sub_zero : ∀ {x y : K}, x - y = 0 → y - x = 0 := fun h ↦ by
        rw [← neg_sub, h, neg_zero]
      rcases hne with ha0 | ha1 | ha2
      · have hu_eq : u = (u 0 / α 0) • α := by
          ext k
          fin_cases k
          · simp [div_mul_cancel₀ _ ha0]
          · simpa using hcoord ha0 h2
          · simpa using hcoord ha0 (hneg_sub_zero h1)
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have hu_eq : u = (u 1 / α 1) • α := by
          ext k
          fin_cases k
          · simpa using hcoord ha1 (hneg_sub_zero h2)
          · simp [div_mul_cancel₀ _ ha1]
          · simpa using hcoord ha1 h0
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have hu_eq : u = (u 2 / α 2) • α := by
          ext k
          fin_cases k
          · simpa using hcoord ha2 h1
          · simpa using hcoord ha2 (hneg_sub_zero h0)
          · simp [div_mul_cancel₀ _ ha2]
        rw [hu_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      ext k
      fin_cases k <;> (simp [S, crossProductFamily, Fin.sum_univ_three]; ring)
  have hrk := LinearMap.finrank_range_add_finrank_ker S
  have hdim_dom : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
  have hdim_ker : Module.finrank K (LinearMap.ker S) = 1 := by
    rw [hker]
    exact finrank_span_singleton hα
  change Module.finrank K (LinearMap.range S) = 2
  omega

/-- The combined ranges of `LinearMap.crossProductFamily K` span all of `K³` (dimension `3 > 2`),
demonstrating that local linear dependence does not confine all operators into a common
`(d - 1)`-dimensional subspace. -/
theorem iSup_range_crossProductFamily (K : Type*) [Field K] :
    (⨆ i, LinearMap.range (crossProductFamily K i)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v =
      (crossProductFamily K 1 ![0, 0, v 0]) +
      (crossProductFamily K 2 ![v 1, 0, 0]) +
      (crossProductFamily K 0 ![0, v 2, 0]) := by
    ext k
    fin_cases k <;> simp [crossProductFamily]
  rw [hv]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.mem_iSup_of_mem 1 ⟨![0, 0, v 0], rfl⟩
  · exact Submodule.mem_iSup_of_mem 2 ⟨![v 1, 0, 0], rfl⟩
  · exact Submodule.mem_iSup_of_mem 0 ⟨![0, v 2, 0], rfl⟩

/-- Concrete instantiations of `LinearMap.crossProductFamily` over `ℚ` (infinite) and prime
finite fields `ZMod p` (such as `ZMod 2`), showing `d - 1 = 2` is tight in both regimes. -/
theorem crossProductFamily_rat_and_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    (IsLocallyLinearlyDependent (crossProductFamily ℚ) ∧
      ∀ α : Fin 3 → ℚ, α ≠ 0 →
        Module.finrank ℚ (LinearMap.range (∑ i, α i • crossProductFamily ℚ i)) = 2) ∧
    (IsLocallyLinearlyDependent (crossProductFamily (ZMod p)) ∧
      ∀ α : Fin 3 → ZMod p, α ≠ 0 →
        Module.finrank (ZMod p)
          (LinearMap.range (∑ i, α i • crossProductFamily (ZMod p) i)) = 2) :=
  ⟨⟨isLocallyLinearlyDependent_crossProductFamily ℚ, fun _ hα ↦
      finrank_range_crossProductFamily ℚ hα⟩,
   ⟨isLocallyLinearlyDependent_crossProductFamily (ZMod p), fun _ hα ↦
      finrank_range_crossProductFamily (ZMod p) hα⟩⟩

/-- General-`d` Hankel-shift family `T : Fin d → ((Fin (2 * d - 2) → K) →ₗ[K] (Fin (d - 1) → K))`
defined by `(T i u) j = u (i + j)`. -/
noncomputable def hankelShiftFamily (K : Type*) [Field K] (d : ℕ) :
    Fin d → ((Fin (2 * d - 2) → K) →ₗ[K] (Fin (d - 1) → K)) :=
  fun i ↦
    { toFun := fun u j ↦ u ⟨i.val + j.val, by omega⟩
      map_add' := fun u v ↦ rfl
      map_smul' := fun c u ↦ rfl }

/-- For `2 ≤ d` and every field `K`, the Hankel-shift operators are globally linearly
independent. -/
theorem linearIndependent_hankelShiftFamily (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    LinearIndependent K (hankelShiftFamily K d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  let u : Fin (2 * d - 2) → K := Pi.single (⟨i.val, by omega⟩ : Fin (2 * d - 2)) (1 : K)
  have h := congrFun (DFunLike.congr_fun hc u) j0
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hankelShiftFamily, LinearMap.coe_mk,
    AddHom.coe_mk, j0, Nat.add_zero] at h
  have h' : ∑ k : Fin d, c k * u ⟨k.val, by omega⟩ = c i := by
    rw [Finset.sum_eq_single i]
    · simp [u]
    · intro k _ hk
      have hne : (⟨k.val, by omega⟩ : Fin (2 * d - 2)) ≠ ⟨i.val, by omega⟩ := by
        intro heq
        apply hk
        have hval : k.val = i.val := by simpa using congrArg Fin.val heq
        exact Fin.ext hval
      simp [u, hne]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rwa [h'] at h

/-- For every field `K` and every `1 ≤ d`, `LinearMap.hankelShiftFamily K d` is locally
linearly dependent. -/
theorem isLocallyLinearlyDependent_hankelShiftFamily (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    IsLocallyLinearlyDependent (hankelShiftFamily K d) := by
  refine isLocallyLinearlyDependent_of_finrank_lt ?_ (hankelShiftFamily K d)
  rw [Module.finrank_fin_fun]
  omega

/-- For `1 ≤ d` and every nonzero `α : Fin d → K`, the linear combination
`∑ i, α i • hankelShiftFamily K d i` is surjective onto `Fin (d - 1) → K`. -/
theorem range_sum_hankelShiftFamily (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → K} (hα : α ≠ 0) :
    LinearMap.range (∑ i, α i • hankelShiftFamily K d i) = ⊤ := by
  classical
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [eq_top_iff]
    rintro w -
    refine ⟨0, ?_⟩
    ext j
    exact j.elim0
  · let S : (Fin (2 * d - 2) → K) →ₗ[K] (Fin (d - 1) → K) :=
      ∑ i, α i • hankelShiftFamily K d i
    change LinearMap.range S = ⊤
    by_contra hne
    let Q := (Fin (d - 1) → K) ⧸ LinearMap.range S
    have hnt : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hq₀
    let φ : (Fin (d - 1) → K) →ₗ[K] K := ψ ∘ₗ (LinearMap.range S).mkQ
    let c : Fin (d - 1) → K := fun j ↦ φ (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hψ
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      have hw : w = ∑ j : Fin (d - 1), w j • Pi.single j (1 : K) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hφw : φ w = 0 := by
        conv_lhs => rw [hw]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hcj : φ (Pi.single j 1) = 0 := congrFun hc0 j
        simp [hcj]
      change ψ ((LinearMap.range S).mkQ w) = 0 at hφw
      exact hφw
    have hφ_S : ∀ u, ∑ j : Fin (d - 1), c j * S u j = 0 := by
      intro u
      have hmem : S u ∈ LinearMap.range S := LinearMap.mem_range_self S u
      have h0 : φ (S u) = 0 := by
        change ψ ((LinearMap.range S).mkQ (S u)) = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
      have hSu : S u = ∑ j : Fin (d - 1), S u j • Pi.single j (1 : K) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        ∑ j : Fin (d - 1), c j * S u j = ∑ j : Fin (d - 1), S u j * φ (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = φ (∑ j : Fin (d - 1), S u j • Pi.single j (1 : K)) := by
          simp [map_sum, map_smul, smul_eq_mul]
        _ = φ (S u) := by rw [← hSu]
        _ = 0 := h0
    let p : Polynomial K := ∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ i.val
    let q : Polynomial K := ∑ j : Fin (d - 1), Polynomial.C (c j) * Polynomial.X ^ j.val
    have hp_ne : p ≠ 0 := by
      have hex : ∃ i : Fin d, α i ≠ 0 := Function.ne_iff.mp hα
      obtain ⟨i₀, hi₀⟩ := hex
      intro hp0
      have hcoeff := congr_arg (fun f : Polynomial K ↦ f.coeff i₀.val) hp0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        at hcoeff
      have hsum_eq : (∑ i : Fin d, if i₀.val = i.val then α i else 0) = α i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi
          have hne' : i₀.val ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
          simp [hne']
        · intro hi
          exact absurd (Finset.mem_univ i₀) hi
      rw [hsum_eq] at hcoeff
      exact hi₀ hcoeff
    have hq_ne : q ≠ 0 := by
      have hex : ∃ j : Fin (d - 1), c j ≠ 0 := Function.ne_iff.mp hc_ne
      obtain ⟨j₀, hj₀⟩ := hex
      intro hq0
      have hcoeff := congr_arg (fun f : Polynomial K ↦ f.coeff j₀.val) hq0
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
        at hcoeff
      have hsum_eq : (∑ j : Fin (d - 1), if j₀.val = j.val then c j else 0) = c j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          have hne' : j₀.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hne']
        · intro hi
          exact absurd (Finset.mem_univ j₀) hi
      rw [hsum_eq] at hcoeff
      exact hj₀ hcoeff
    have hpq : p * q = 0 := by
      ext m
      rw [Polynomial.coeff_zero]
      have hprod : p * q =
          ∑ i : Fin d, ∑ j : Fin (d - 1),
            Polynomial.C (α i * c j) * Polynomial.X ^ (i.val + j.val) := by
        change (∑ i : Fin d, Polynomial.C (α i) * Polynomial.X ^ i.val) *
            (∑ j : Fin (d - 1), Polynomial.C (c j) * Polynomial.X ^ j.val) = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, pow_add]
        ring
      rw [hprod, Polynomial.finsetSum_coeff]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hm : m < 2 * d - 2
      · let em : Fin (2 * d - 2) → K := Pi.single (⟨m, hm⟩ : Fin (2 * d - 2)) (1 : K)
        have hm0 := hφ_S em
        have hm_eq :
            (∑ i : Fin d, ∑ j : Fin (d - 1), if m = i.val + j.val then α i * c j else 0) =
              ∑ j : Fin (d - 1), c j * S em j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [S, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, hankelShiftFamily, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsin : em ⟨i.val + j.val, by omega⟩ = if m = i.val + j.val then 1 else 0 := by
            simp only [em, Pi.single_apply]
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (congrArg Fin.val h1).symm h2
            · exact absurd (Fin.ext h2.symm) h1
            · rfl
          rw [hsin]
          split_ifs with h1
          · ring
          · simp
        rw [hm_eq, hm0]
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hlt : i.val + j.val < 2 * d - 2 := by omega
        have hne_m : m ≠ i.val + j.val := by omega
        simp [hne_m]
    exact mul_ne_zero hp_ne hq_ne hpq

/-- Every nonzero linear combination of `LinearMap.hankelShiftFamily K d` (`1 ≤ d`) has range
of exact dimension `d - 1`, and for `2 ≤ d` no nonzero combination has rank `≤ d - 2`. -/
theorem finrank_range_hankelShiftFamily (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d)
    {α : Fin d → K} (hα : α ≠ 0) :
    Module.finrank K (LinearMap.range (∑ i, α i • hankelShiftFamily K d i)) = d - 1 := by
  rw [range_sum_hankelShiftFamily K hd hα, finrank_top, Module.finrank_fin_fun]

/-- Sharpness of the Brešar–Meshulam–Šemrl bound `d - 1`: for every `2 ≤ d` and every field
`K`, `LinearMap.hankelShiftFamily K d` is locally linearly dependent, yet no nonzero scalar
combination has range dimension at most `d - 2`. -/
theorem not_exists_finrank_range_le_hankelShiftFamily (K : Type*) [Field K] {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ α : Fin d → K, α ≠ 0 ∧
      Module.finrank K (LinearMap.range (∑ i, α i • hankelShiftFamily K d i)) ≤ d - 2 := by
  rintro ⟨α, hα, hle⟩
  rw [finrank_range_hankelShiftFamily K (by omega) hα] at hle
  omega

/-- Non-converse witness on `ℚ³`: `T₀` has rank `1 ≤ 2 - 1` and `T₁` has rank `2`, yet
`(T₀, T₁)` is not locally linearly dependent. -/
noncomputable def nonLldPairWitness : Fin 2 → ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) :=
  ![ { toFun := fun u ↦ ![u 0, 0, 0]
       map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
       map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp },
     { toFun := fun u ↦ ![0, u 1, u 2]
       map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
       map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp } ]

/-- `LinearMap.nonLldPairWitness` fails to be locally linearly dependent at `![1, 1, 0]`. -/
theorem not_isLocallyLinearlyDependent_nonLldPairWitness :
    ¬ IsLocallyLinearlyDependent nonLldPairWitness := by
  rw [isLocallyLinearlyDependent_iff]
  push Not
  refine ⟨![1, 1, 0], fun α hne hsum ↦ hne ?_⟩
  ext i
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  fin_cases i
  · simpa [nonLldPairWitness, Fin.sum_univ_two] using h0
  · simpa [nonLldPairWitness, Fin.sum_univ_two] using h1

/-- The first operator of `LinearMap.nonLldPairWitness` (corresponding to `α = ![1, 0] ≠ 0`) has
range of dimension `1 ≤ 2 - 1`. -/
theorem finrank_range_nonLldPairWitness_zero :
    Module.finrank ℚ (LinearMap.range (∑ i, ![1, 0] i • nonLldPairWitness i)) = 1 := by
  let S := ∑ i, ![1, 0] i • nonLldPairWitness i
  let e0 : Fin 3 → ℚ := ![1, 0, 0]
  have hrange : LinearMap.range S = Submodule.span ℚ {e0} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : S u = u 0 • e0 := by
        ext k
        fin_cases k <;> simp [S, nonLldPairWitness, Fin.sum_univ_two, e0]
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨![1, 0, 0], ?_⟩
      ext k
      fin_cases k <;> simp [S, nonLldPairWitness, Fin.sum_univ_two, e0]
  rw [hrange]
  exact finrank_span_singleton (by intro h0; have := congrFun h0 0; simp [e0] at this)

end Witnesses

end LinearMap
