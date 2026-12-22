/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import PaperLib.Analysis.Real.DiniDeriv
import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Constant-Rank Constraint Qualification (CRCQ) and Parametric Projection Stability

Reusable Constant-Rank Constraint Qualification (CRCQ), Relaxed Constant-Rank Constraint
Qualification (RCRCQ), basis extraction over division rings, mixed conic Carathéodory reduction,
quadratic-to-linear QP optimality equivalence (Yen 1995), and Janin–Liu local Lipschitz
stability of parametric Euclidean projections onto moving polyhedral/affine constraint sets,
all proved under standard Lean axioms:

1. **`HasConstantRank` & `HasRelaxedConstantRank`**: CRCQ (Janin 1984) and RCRCQ
   (Minchenko–Stakhovski 2011) definitions, unfolding/characterization lemmas, and
   `HasConstantRank.hasRelaxedConstantRank` for `NonlinearProgram`.
2. **Basis extraction, mixed conic Carathéodory reduction, and QP linearization**:
   `exists_linearIndependent_subfamily_span_eq`, `exists_linearIndependent_conic_combination`,
   and `isQPPrimalOpt_iff_linear_min`.
3. **Janin–Liu parametric projection Lipschitz stability**:
   `exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank`.
4. **Concrete `EuclideanSpace ℝ (Fin 2)` separation witnesses**: `HasConstantRank` without
   `HasLICQ`, and `HasRelaxedConstantRank` without `HasConstantRank`.

## Main definitions

- `PaperLib.Optimization.NonlinearProgram.HasConstantRank`
- `PaperLib.Optimization.NonlinearProgram.HasRelaxedConstantRank`

## Main results

- `PaperLib.Optimization.NonlinearProgram.hasConstantRank_def`,
  `PaperLib.Optimization.NonlinearProgram.hasConstantRank_iff`
- `PaperLib.Optimization.NonlinearProgram.hasRelaxedConstantRank_def`,
  `PaperLib.Optimization.NonlinearProgram.hasRelaxedConstantRank_iff`
- `PaperLib.Optimization.NonlinearProgram.HasConstantRank.hasRelaxedConstantRank`
- `PaperLib.Optimization.exists_linearIndependent_subfamily_span_eq`
- `PaperLib.Optimization.exists_linearIndependent_conic_combination`
- `PaperLib.Optimization.isQPPrimalOpt_iff_linear_min`
- `PaperLib.Optimization.exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank`
- `PaperLib.Optimization.exists_hasConstantRank_not_hasLICQ_fin2`
- `PaperLib.Optimization.exists_hasRelaxedConstantRank_not_hasConstantRank_fin2`

## References

- R. Janin, "Directional derivative of the marginal function in nonlinear programming",
  *Mathematical Programming Studies*, Springer, 1984, DOI `10.1007/BFb0121214`.
- J. Liu, "Sensitivity Analysis in Nonlinear Programs and Variational Inequalities via Continuous
  Selections", *SIAM J. Control Optim.*, 1995, DOI `10.1137/S0363012993248876`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*, Springer, 2000,
  DOI `10.1007/978-1-4612-1394-9`.
- L. I. Minchenko and S. I. Stakhovski, "Relaxed constant rank regularity condition in mathematical
  programming", *Optimization* 60(4), 2011.
-/

public section

open Filter Set Matrix _root_.Optimization
open scoped Topology BigOperators InnerProductSpace

namespace PaperLib.Optimization

private lemma continuousAt_matrix_inv_crcq {X κ : Type*} [TopologicalSpace X] [Fintype κ]
    [DecidableEq κ] {M : X → Matrix κ κ ℝ} {x : X} (hM : ContinuousAt M x)
    (hdet : (M x).det ≠ 0) : ContinuousAt (fun y ↦ (M y)⁻¹) x := by
  have heq : (fun y ↦ (M y)⁻¹) = fun y ↦ ((M y).det)⁻¹ • (M y).adjugate :=
    funext fun y ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact (((continuous_id.matrix_det).continuousAt.comp hM).inv₀ hdet).smul
    ((continuous_id.matrix_adjugate).continuousAt.comp hM)

private lemma exists_frequently_eq_of_finite_crcq {α : Type*} [Finite α] (idx : ℕ → α) :
    ∃ a : α, ∃ᶠ n : ℕ in atTop, idx n = a := by
  obtain ⟨a, hainf⟩ := Finite.exists_infinite_fiber idx
  refine ⟨a, Filter.frequently_atTop.2 fun N ↦ ?_⟩
  by_contra! hno
  exact ((Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra! hge
    exact hno n hge (Set.mem_singleton_iff.1 hn)).not_infinite (Set.infinite_coe_iff.1 hainf)

/-! ### 1. Constant-Rank Constraint Qualification (CRCQ) and RCRCQ -/

namespace NonlinearProgram

section ConstantRankDefs

/-- **Constant-Rank Constraint Qualification (CRCQ)** (Janin 1984) at `x`: on some `U ∈ 𝓝 x`,
for every subset `K : Set ιEq` of equality constraints and every subset `I ⊆ P.activeSet x` of
active inequality constraints, the span of
`{ fderiv (eqCon i) y | i ∈ K } ∪ { fderiv (ineqCon j) y | j ∈ I }` has constant
`Module.finrank ℝ` for all `y ∈ U`. -/
@[expose, nolint unusedArguments]
def HasConstantRank {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, ∀ K : Set ιEq, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
      (fun i : K ↦ fderiv ℝ (P.eqCon i.val) y)
      (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
      (fun i : K ↦ fderiv ℝ (P.eqCon i.val) x)
      (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x))))

/-- Definitional unfolding of `PaperLib.Optimization.NonlinearProgram.HasConstantRank`. -/
theorem hasConstantRank_def {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasConstantRank P x =
      (∃ U ∈ 𝓝 x, ∀ K : Set ιEq, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : K ↦ fderiv ℝ (P.eqCon i.val) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : K ↦ fderiv ℝ (P.eqCon i.val) x)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x))))) := rfl

/-- Characterization of `PaperLib.Optimization.NonlinearProgram.HasConstantRank`. -/
theorem hasConstantRank_iff {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasConstantRank P x ↔
      ∃ U ∈ 𝓝 x, ∀ K : Set ιEq, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : K ↦ fderiv ℝ (P.eqCon i.val) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : K ↦ fderiv ℝ (P.eqCon i.val) x)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x)))) := Iff.rfl

/-- **Relaxed Constant-Rank Constraint Qualification (RCRCQ)** (Minchenko–Stakhovski 2011) at `x`:
on some `U ∈ 𝓝 x`, for every subset `I ⊆ P.activeSet x` of active inequality constraints (with all
equality constraints included), the span of
`{ fderiv (eqCon i) y } ∪ { fderiv (ineqCon j) y | j ∈ I }` has constant `Module.finrank ℝ` for all
`y ∈ U`. -/
@[expose, nolint unusedArguments]
def HasRelaxedConstantRank {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    Prop :=
  ∃ U ∈ 𝓝 x, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
      (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y)
      (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
    Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
      (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x))))

/-- Definitional unfolding of `PaperLib.Optimization.NonlinearProgram.HasRelaxedConstantRank`. -/
theorem hasRelaxedConstantRank_def {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasRelaxedConstantRank P x =
      (∃ U ∈ 𝓝 x, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x))))) := rfl

/-- Characterization of `PaperLib.Optimization.NonlinearProgram.HasRelaxedConstantRank`. -/
theorem hasRelaxedConstantRank_iff {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ιEq] [Finite ιIneq] (P : NonlinearProgram E ιEq ιIneq) (x : E) :
    HasRelaxedConstantRank P x ↔
      ∃ U ∈ 𝓝 x, ∀ I : Set ιIneq, I ⊆ P.activeSet x → ∀ y ∈ U,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim
          (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) x)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) x)))) := Iff.rfl

/-- **CRCQ implies RCRCQ**: taking `K = Set.univ` in `HasConstantRank` yields
`HasRelaxedConstantRank`. -/
theorem HasConstantRank.hasRelaxedConstantRank {E ιEq ιIneq : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Finite ιEq] [Finite ιIneq] {P : NonlinearProgram E ιEq ιIneq} {x : E}
    (hcrcq : HasConstantRank P x) : HasRelaxedConstantRank P x := by
  obtain ⟨U, hU, hrank⟩ := hcrcq
  refine ⟨U, hU, fun I hI y hy ↦ ?_⟩
  have hrange : ∀ z : E,
      Set.range (Sum.elim (fun i : ιEq ↦ fderiv ℝ (P.eqCon i) z)
        (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) z)) =
      Set.range (Sum.elim (fun i : (Set.univ : Set ιEq) ↦ fderiv ℝ (P.eqCon i.val) z)
        (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) z)) := fun z ↦ by
    ext w
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact ⟨Sum.inl ⟨i, Set.mem_univ i⟩, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
    · rintro ⟨i | j, rfl⟩
      · exact ⟨Sum.inl i.val, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [hrange y, hrange x]
  exact hrank Set.univ I hI y hy

end ConstantRankDefs

end NonlinearProgram

/-! ### 2. Basis Extraction, Mixed Conic Carathéodory Reduction, and QP Linearization -/

section BasisAndCaratheodory

/-- **Constant-Rank Basis Extraction Lemma**: any finite family `v : ι → V` in a left vector
space over a division ring `K` has a linearly independent subfamily `fun i : B ↦ v i.1` with the
same `K`-linear span. -/
theorem exists_linearIndependent_subfamily_span_eq (K : Type*) {V ι : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Finite ι] (v : ι → V) :
    ∃ B : Finset ι, LinearIndependent K (fun i : B ↦ v i.val) ∧
      Submodule.span K (Set.range fun i : B ↦ v i.val) = Submodule.span K (Set.range v) := by
  classical
  obtain ⟨t, hts, hspan, hindep⟩ := exists_linearIndependent K (Set.range v)
  have hts_fin : t.Finite := (Set.finite_range v).subset hts
  choose f hf using fun x : t ↦ hts x.property
  have : Fintype t := hts_fin.fintype
  let B : Finset ι := Finset.univ.image f
  have hrange : Set.range (fun i : B ↦ v i.val) = t := by
    ext z; constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hi; dsimp only; rw [hf x]; exact x.property
    · intro hz
      exact ⟨⟨f ⟨z, hz⟩, Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩⟩, hf ⟨z, hz⟩⟩
  have hinj : Function.Injective (fun i : B ↦ v i.val) := by
    rintro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.1 hi₁
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.1 hi₂
    have hx : x₁ = x₂ := Subtype.ext (by rw [← hf x₁, ← hf x₂]; exact heq)
    subst hx; rfl
  refine ⟨B, ?_, by rw [hrange, hspan]⟩
  have hli_range : LinearIndependent K ((↑) : Set.range (fun i : B ↦ v i.val) → V) := by
    rw [hrange]; exact hindep
  exact hli_range.comp (fun i : B ↦ ⟨v i.val, ⟨i, rfl⟩⟩) fun _ _ hab ↦ hinj (Subtype.mk.inj hab)

/-- **Mixed Conic Carathéodory Reduction**: if `w = ∑ i : κ, μ i • c i + ∑ j : ι, lam j • a j`
with `0 ≤ lam` and `c` linearly independent, then there exist `I : Finset ι` and `(μ', lam')` with
`0 ≤ lam'`, `∀ j ∉ I, lam' j = 0`, `Sum.elim c (fun j : I ↦ a j.1)` linearly independent, and
`w = ∑ i, μ' i • c i + ∑ j, lam' j • a j`. -/
theorem exists_linearIndependent_conic_combination {V κ ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype κ] [Fintype ι] (c : κ → V) (a : ι → V) (w : V) (hc : LinearIndependent ℝ c)
    (hrep : ∃ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) ∧
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j)) :
    ∃ (I : Finset ι) (μ : κ → ℝ) (lam : ι → ℝ),
      (∀ j, 0 ≤ lam j) ∧ (∀ j, j ∉ I → lam j = 0) ∧
      LinearIndependent ℝ (Sum.elim c (fun j : I ↦ a j.val)) ∧
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (I : Finset ι), I.card ≤ n →
      ∀ (μ : κ → ℝ) (lam : ι → ℝ), (∀ j, 0 ≤ lam j) → (∀ j, j ∉ I → lam j = 0) →
      w = (∑ i, μ i • c i) + (∑ j, lam j • a j) →
      ∃ (J : Finset ι) (μ' : κ → ℝ) (lam' : ι → ℝ),
        J ⊆ I ∧ (∀ j, 0 ≤ lam' j) ∧ (∀ j, j ∉ J → lam' j = 0) ∧
        LinearIndependent ℝ (Sum.elim c (fun j : J ↦ a j.val)) ∧
        w = (∑ i, μ' i • c i) + (∑ j, lam' j • a j) := by
    intro n; induction n with
    | zero =>
      intro I hI μ lam hlam hsupp hw
      have hI0 : I = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hI); subst hI0
      refine ⟨∅, μ, lam, Subset.rfl, hlam, hsupp, ?_, hw⟩
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : ∑ i : κ, g (Sum.inl i) • c i = 0 := by
        rw [Fintype.sum_sum_type] at hg; simpa using hg
      rintro (i | ⟨j, hj⟩)
      · exact (Fintype.linearIndependent_iff.1 hc) (fun i ↦ g (Sum.inl i)) hg' i
      · exact (Finset.notMem_empty j hj).elim
    | succ n ih =>
      intro I hI μ lam hlam hsupp hw
      by_cases hli : LinearIndependent ℝ (Sum.elim c (fun j : I ↦ a j.val))
      · exact ⟨I, μ, lam, Subset.rfl, hlam, hsupp, hli, hw⟩
      · by_cases hzero : ∃ j ∈ I, lam j = 0
        · obtain ⟨j₀, hj₀I, hj₀0⟩ := hzero
          have hcard : (I.erase j₀).card ≤ n := by have := Finset.card_erase_of_mem hj₀I; omega
          obtain ⟨J, μ', lam', hJsub, h1, h2, h3, h4⟩ := ih (I.erase j₀) hcard μ lam hlam
            (fun j hj ↦ if hjj : j = j₀ then hjj ▸ hj₀0 else
              hsupp j fun hm ↦ hj (Finset.mem_erase.2 ⟨hjj, hm⟩)) hw
          exact ⟨J, μ', lam', hJsub.trans (Finset.erase_subset _ _), h1, h2, h3, h4⟩
        · push Not at hzero
          have hpos : ∀ j ∈ I, 0 < lam j := fun j hj ↦
            lt_of_le_of_ne (hlam j) (Ne.symm (hzero j hj))
          rw [Fintype.linearIndependent_iff] at hli; push Not at hli
          obtain ⟨g, hgs, k₀, hk₀⟩ := hli
          have hsum_g : (∑ i : κ, g (Sum.inl i) • c i) +
              (∑ j : I, g (Sum.inr j) • a j.val) = 0 := by simpa [Fintype.sum_sum_type] using hgs
          have hex_inr : ∃ j : I, g (Sum.inr j) ≠ 0 := by
            by_contra hall; push Not at hall
            have h0 : ∑ i : κ, g (Sum.inl i) • c i = 0 := by
              have h2 : ∑ j : I, g (Sum.inr j) • a j.val = 0 :=
                Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_smul]
              rwa [h2, add_zero] at hsum_g
            have hgl := (Fintype.linearIndependent_iff.1 hc) (fun i ↦ g (Sum.inl i)) h0
            cases k₀ with | inl i => exact hk₀ (hgl i) | inr j => exact hk₀ (hall j)
          obtain ⟨j₁, hj₁⟩ := hex_inr
          let sgn : ℝ := if 0 < g (Sum.inr j₁) then 1 else -1
          let α : κ → ℝ := fun i ↦ sgn * g (Sum.inl i)
          let β : I → ℝ := fun j ↦ sgn * g (Sum.inr j)
          have hsum_αβ : (∑ i : κ, α i • c i) + (∑ j : I, β j • a j.val) = 0 := by
            have h1 : sgn • ((∑ i : κ, g (Sum.inl i) • c i) +
                (∑ j : I, g (Sum.inr j) • a j.val)) = 0 := by rw [hsum_g, smul_zero]
            simpa [smul_add, Finset.smul_sum, smul_smul, α, β] using h1
          have hβ_pos : ∃ j : I, 0 < β j := ⟨j₁, by
            dsimp only [β, sgn]; split_ifs with h
            · simpa using h
            · linarith [lt_of_le_of_ne (le_of_not_gt h) hj₁]⟩
          let Pset : Finset I := Finset.univ.filter fun j : I ↦ 0 < β j
          have hPset_ne : Pset.Nonempty :=
            let ⟨j, hj⟩ := hβ_pos; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
          obtain ⟨jstar, hjstar_mem, hjstar_min⟩ :=
            Finset.exists_min_image Pset (fun j : I ↦ lam j.val / β j) hPset_ne
          have hβstar : 0 < β jstar := (Finset.mem_filter.1 hjstar_mem).2
          let t : ℝ := lam jstar.val / β jstar
          have ht_pos : 0 < t := div_pos (hpos jstar.val jstar.property) hβstar
          let μ₁ : κ → ℝ := fun i ↦ μ i - t * α i
          let lam₁ : ι → ℝ := fun j ↦ if h : j ∈ I then lam j - t * β ⟨j, h⟩ else 0
          have hlam₁_nn : ∀ j, 0 ≤ lam₁ j := fun j ↦ by
            dsimp only [lam₁]; split_ifs with hj
            · by_cases hbp : 0 < β ⟨j, hj⟩
              · have hmin := hjstar_min ⟨j, hj⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbp⟩)
                have hmul := mul_le_mul_of_nonneg_right hmin hbp.le
                rw [div_mul_cancel₀ _ hbp.ne'] at hmul; dsimp only [t]; linarith
              · linarith [hlam j, mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hbp)]
            · exact le_rfl
          have hlam₁_supp : ∀ j, j ∉ I.erase jstar.val → lam₁ j = 0 := fun j hj ↦ by
            by_cases hjeq : j = jstar.val
            · rw [hjeq]; simp [lam₁, jstar.property, t, div_mul_cancel₀ _ hβstar.ne']
            · simp [lam₁, show j ∉ I from fun hm ↦ hj (Finset.mem_erase.2 ⟨hjeq, hm⟩)]
          have hw₁ : w = (∑ i, μ₁ i • c i) + (∑ j, lam₁ j • a j) := by
            have hsum_I : ∑ j : ι, lam j • a j = ∑ j : I, lam j.val • a j.val := by
              rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by
                rw [hsupp j hj, zero_smul]]
              exact (Finset.sum_coe_sort I fun j ↦ lam j • a j).symm
            have hsum₁_I : ∑ j : ι, lam₁ j • a j = ∑ j : I, (lam j.val - t * β j) • a j.val := by
              rw [← Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by simp [lam₁, hj],
                ← Finset.sum_coe_sort I fun j ↦ lam₁ j • a j]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [lam₁, j.property]
            have hdiff : ((∑ i : κ, μ₁ i • c i) + (∑ j : ι, lam₁ j • a j)) =
                ((∑ i : κ, μ i • c i) + (∑ j : I, lam j.val • a j.val)) -
                t • ((∑ i : κ, α i • c i) + (∑ j : I, β j • a j.val)) := by
              rw [hsum₁_I]
              simp only [μ₁, sub_smul, Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_smul]
              abel
            rw [hdiff, hsum_αβ, smul_zero, sub_zero, ← hsum_I, hw]
          have hcard : (I.erase jstar.val).card ≤ n := by
            have := Finset.card_erase_of_mem jstar.property; omega
          obtain ⟨J, μ', lam', hJsub, h1, h2, h3, h4⟩ :=
            ih (I.erase jstar.val) hcard μ₁ lam₁ hlam₁_nn hlam₁_supp hw₁
          exact ⟨J, μ', lam', hJsub.trans (Finset.erase_subset _ _), h1, h2, h3, h4⟩
  obtain ⟨μ, lam, hlam, hw⟩ := hrep
  obtain ⟨J, μ', lam', -, h1, h2, h3, h4⟩ := hmain (Fintype.card ι) Finset.univ le_rfl μ lam hlam
    (fun j hj ↦ (hj (Finset.mem_univ j)).elim) hw
  exact ⟨J, μ', lam', h1, h2, h3, h4⟩

/-- **Quadratic-to-Linear QP Optimality Equivalence (Yen 1995 Lemma 2.1)**: when `H` is positive
semidefinite, `p` solves the QP `min_{A q ≤ b} (g ⬝ᵥ q + 1/2 q ⬝ᵥ H *ᵥ q)` iff `p` is feasible and
minimizes `(g + H *ᵥ p) ⬝ᵥ q` over `A q ≤ b`. -/
theorem isQPPrimalOpt_iff_linear_min {ι κ : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosSemidef) (g : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ) (p : ι → ℝ) :
    IsQPPrimalOpt H g A b p ↔
      IsQPFeasible A b p ∧ ∀ q, IsQPFeasible A b q → (g + H *ᵥ p) ⬝ᵥ p ≤ (g + H *ᵥ p) ⬝ᵥ q := by
  have hsym : H.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hH.isHermitian.eq i) j
  constructor
  · rintro ⟨hp, hmin⟩; refine ⟨hp, fun q hq ↦ ?_⟩; by_contra! hlt
    let quad : ℝ := (q - p) ⬝ᵥ (H *ᵥ (q - p))
    have hquad_nn : 0 ≤ quad := by simpa [quad] using hH.dotProduct_mulVec_nonneg (q - p)
    let δ : ℝ := -((g + H *ᵥ p) ⬝ᵥ (q - p))
    have hδ_pos : 0 < δ := by dsimp only [δ]; rw [dotProduct_sub]; linarith
    let t : ℝ := min 1 (δ / (quad + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
    have hpt_feas : IsQPFeasible A b ((1 - t) • p + t • q) :=
      convex_qpFeasibleSet A b hp hq (by linarith [min_le_left 1 (δ / (quad + 1))]) ht_pos.le
        (by ring)
    have hpt_eq : (1 - t) • p + t • q = p + t • (q - p) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hle := hmin _ hpt_feas; rw [hpt_eq, qpObj_add hsym] at hle
    have hdot_t : (g + H *ᵥ p) ⬝ᵥ (t • (q - p)) = -(t * δ) := by
      rw [dotProduct_smul, smul_eq_mul]; dsimp only [δ]; ring
    have hquad_t : (t • (q - p)) ⬝ᵥ (H *ᵥ (t • (q - p))) = t ^ 2 * quad := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul, quad]; ring
    rw [hdot_t, hquad_t] at hle
    have h1 : t * (quad + 1) ≤ δ := by
      have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ / (quad + 1)))
        (by linarith : 0 ≤ quad + 1)
      rwa [div_mul_cancel₀ _ (by linarith : quad + 1 ≠ 0)] at this
    nlinarith [mul_pos ht_pos hδ_pos]
  · rintro ⟨hp, hlin⟩; refine ⟨hp, fun q hq ↦ ?_⟩
    have hdiff := qpObj_sub_eq hsym g p q
    have h1 : 0 ≤ (g + H *ᵥ p) ⬝ᵥ (q - p) := by rw [dotProduct_sub]; linarith [hlin q hq]
    have h2 : 0 ≤ (q - p) ⬝ᵥ (H *ᵥ (q - p)) := by
      simpa using hH.dotProduct_mulVec_nonneg (q - p)
    linarith

end BasisAndCaratheodory

/-! ### 3. Parametric Projection Lipschitz Stability under MFCQ + Constant Rank (Janin–Liu) -/

section ParametricProjection

private lemma matrix_inv_locally_bounded_and_lipschitz {X κ : Type*} [PseudoMetricSpace X]
    [Fintype κ] [DecidableEq κ] {M : X → Matrix κ κ ℝ} {x₀ : X}
    (hdet₀ : (M x₀).det ≠ 0) (hcont : ContinuousAt M x₀)
    {r₀ L_M : ℝ} (hr₀ : 0 < r₀) (hL_M : 0 ≤ L_M)
    (hLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      ∀ i j, |M x i j - M y i j| ≤ L_M * dist x y) :
    ∃ r > 0, r ≤ r₀ ∧ ∃ C_inv : ℝ, 0 ≤ C_inv ∧
      (∀ x ∈ Metric.ball x₀ r, (M x).det ≠ 0 ∧ ∀ i j, |(M x)⁻¹ i j| ≤ C_inv) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        ∀ i j, |(M x)⁻¹ i j - (M y)⁻¹ i j| ≤
          ((Fintype.card κ : ℝ) ^ 2 * C_inv ^ 2 * L_M) * dist x y) := by
  have hinv_cont := continuousAt_matrix_inv_crcq hcont hdet₀
  let C₀ : ℝ := (∑ i : κ, ∑ j : κ, |(M x₀)⁻¹ i j|) + 1
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ ∑ i : κ, ∑ j : κ, |(M x₀)⁻¹ i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hev_bnd : ∀ᶠ x in 𝓝 x₀, ∀ i j, |(M x)⁻¹ i j| ≤ C₀ :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦ by
      have h1 : |(M x₀)⁻¹ i j| ≤ ∑ a : κ, ∑ b : κ, |(M x₀)⁻¹ a b| :=
        (Finset.single_le_sum (f := fun k ↦ |(M x₀)⁻¹ i k|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a ↦ ∑ b : κ, |(M x₀)⁻¹ a b|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
      have hij : ContinuousAt (fun x ↦ |(M x)⁻¹ i j|) x₀ := continuous_abs.continuousAt.comp
        ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hinv_cont))
      exact (hij.eventually (Iio_mem_nhds (by dsimp only [C₀]; linarith))).mono fun _ h ↦ h.le
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1
    ((((continuous_id.matrix_det).continuousAt.comp hcont).eventually
      (isOpen_ne.mem_nhds hdet₀)).and hev_bnd)
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, min_le_left _ _, C₀, hC₀_pos.le,
    fun x hx ↦ hball (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _)),
    fun x hx y hy i j ↦ ?_⟩
  have ⟨hdx, hbx⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _))
  have ⟨hdy, hby⟩ := hball (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _))
  have hx₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hx
  have hy₀ := Metric.ball_subset_ball (min_le_left r₀ r₁) hy
  have hres : (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * (M y - M x) * (M y)⁻¹ := calc
    (M x)⁻¹ - (M y)⁻¹ = (M x)⁻¹ * 1 - 1 * (M y)⁻¹ := by simp
    _ = (M x)⁻¹ * (M y * (M y)⁻¹) - ((M x)⁻¹ * M x) * (M y)⁻¹ := by
        rw [Matrix.mul_nonsing_inv (M y) (isUnit_iff_ne_zero.2 hdy),
          Matrix.nonsing_inv_mul (M x) (isUnit_iff_ne_zero.2 hdx)]
    _ = (M x)⁻¹ * (M y - M x) * (M y)⁻¹ := by noncomm_ring
  have hentry : ((M x)⁻¹ - (M y)⁻¹) i j =
      ∑ a : κ, ∑ b : κ, (M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j := by
    rw [hres]; simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  change |((M x)⁻¹ - (M y)⁻¹) i j| ≤ _; rw [hentry]
  calc |∑ a : κ, ∑ b : κ, (M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j|
      ≤ ∑ a : κ, ∑ b : κ, |(M x)⁻¹ i a * (M y a b - M x a b) * (M y)⁻¹ b j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : κ, ∑ _b : κ, (C₀ ^ 2 * L_M * dist x y) := Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_mul, abs_sub_comm]
          have h12 := mul_le_mul (hbx i a) (hLip x hx₀ y hy₀ a b) (abs_nonneg _) hC₀_pos.le
          have hnn : 0 ≤ C₀ * (L_M * dist x y) :=
            mul_nonneg hC₀_pos.le (mul_nonneg hL_M dist_nonneg)
          calc |(M x)⁻¹ i a| * |M x a b - M y a b| * |(M y)⁻¹ b j|
              ≤ (C₀ * (L_M * dist x y)) * C₀ := mul_le_mul h12 (hby b j) (abs_nonneg _) hnn
            _ = C₀ ^ 2 * L_M * dist x y := by ring
    _ = ((Fintype.card κ : ℝ) ^ 2 * C₀ ^ 2 * L_M) * dist x y := by
        simp [Finset.sum_const, Finset.card_univ]; ring

private lemma norm_sub_le_of_finite_lipschitz_cover {E ι : Type*} [NormedAddCommGroup E]
    [Finite ι] {f : ℝ → E} {L : ℝ} (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (S : ι → Set ℝ) (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ k : ι, S k)
    (hLip : ∀ k, ∀ s ∈ S k, ∀ t ∈ S k, ‖f t - f s‖ ≤ L * |t - s|) :
    ‖f 1 - f 0‖ ≤ L := by
  let g : ℝ → ℝ := fun t ↦ ‖f t - f 0‖ - L * t
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ((hcont.sub continuousOn_const).norm).sub (continuousOn_const.mul continuousOn_id)
  have hg_dini : ∀ t ∈ Set.Icc (0 : ℝ) 1 \ {(1 : ℝ)}, Real.lowerRightDini g t ≤ 0 := by
    intro t ⟨htIcc, ht1⟩; have ht_lt : t < 1 := lt_of_le_of_ne htIcc.2 ht1
    have hseq_mem : ∀ n : ℕ, t + (1 - t) / ((n : ℝ) + 2) ∈ ⋃ k : ι, S k := fun n ↦ hcov
      ⟨by linarith [htIcc.1, div_nonneg (sub_nonneg.2 htIcc.2) (by positivity : (0 : ℝ) ≤ n + 2)],
       by linarith [div_le_self (sub_nonneg.2 htIcc.2) (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)]⟩
    choose idx hidx using fun n : ℕ ↦ Set.mem_iUnion.1 (hseq_mem n)
    obtain ⟨k, hfreq⟩ := exists_frequently_eq_of_finite_crcq idx
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    let u : ℕ → ℝ := fun n ↦ t + (1 - t) / ((φ n : ℝ) + 2)
    have hu_gt : ∀ n, t < u n := fun n ↦ by
      dsimp only [u]; linarith [div_pos (sub_pos.2 ht_lt) (by positivity : (0 : ℝ) < (φ n : ℝ) + 2)]
    have hu_mem : ∀ n, u n ∈ S k := fun n ↦ by have := hidx (φ n); rwa [hφ_eq n] at this
    have hu_Icc : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨by linarith [htIcc.1, hu_gt n],
       by dsimp only [u]
          linarith [div_le_self (sub_nonneg.2 htIcc.2) (by linarith : (1 : ℝ) ≤ (φ n : ℝ) + 2)]⟩
    have hu_tend : Tendsto u atTop (𝓝[>] t) := tendsto_nhdsWithin_iff.2
      ⟨by simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
              (tendsto_const_nhds (x := (2 : ℝ))))), Eventually.of_forall hu_gt⟩
    have hft_le : ∀ m, ‖f (u m) - f t‖ ≤ L * (u m - t) := fun m ↦ by
      have hu_nhds : Tendsto u atTop (𝓝[Set.Icc (0 : ℝ) 1] t) := tendsto_nhdsWithin_iff.2
        ⟨hu_tend.mono_right nhdsWithin_le_nhds, Eventually.of_forall hu_Icc⟩
      have hle := le_of_tendsto_of_tendsto
        ((continuous_norm.tendsto _).comp
          (tendsto_const_nhds.sub ((hcont t htIcc).tendsto.comp hu_nhds)))
        (tendsto_const_nhds.mul ((continuous_abs.tendsto _).comp
          (tendsto_const_nhds.sub (hu_tend.mono_right nhdsWithin_le_nhds))))
        (Eventually.of_forall fun n ↦ hLip k (u n) (hu_mem n) (u m) (hu_mem m))
      rwa [abs_of_pos (sub_pos.2 (hu_gt m))] at hle
    have hslope_le : ∀ m, slope g t (u m) ≤ 0 := fun m ↦ by
      rw [slope_def_field]; refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.2 (hu_gt m)).le
      have htri : ‖f (u m) - f 0‖ - ‖f t - f 0‖ ≤ ‖f (u m) - f t‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_norm_le (f (u m) - f 0) (f t - f 0)
      dsimp only [g]; linarith [hft_le m]
    rw [Real.lowerRightDini_def]
    refine Filter.liminf_le_of_frequently_le' (Filter.frequently_iff.2 fun {U} hU ↦ ?_)
    obtain ⟨m, hm⟩ := (hu_tend.eventually hU).exists
    exact ⟨u m, hm, EReal.coe_nonpos.2 (hslope_le m)⟩
  have h10 := (Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc (0 : ℝ) 1)
    hg_cont (Set.countable_singleton 1) hg_dini)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  dsimp only [g] at h10; simp only [sub_self, norm_zero, mul_zero, mul_one] at h10; linarith

private lemma gram_matrix_posDef_of_linearIndependent {ι κ : Type*} [Fintype ι] [Finite κ]
    (v : κ → EuclideanSpace ℝ ι) (hv : LinearIndependent ℝ v) :
    (Matrix.of fun a b : κ ↦ ⟪v a, v b⟫_ℝ).PosDef := by
  classical
  cases nonempty_fintype κ
  let G : Matrix κ κ ℝ := Matrix.of fun a b ↦ ⟪v a, v b⟫_ℝ
  refine Matrix.posDef_iff_dotProduct_mulVec.2
    ⟨by ext a b; simp [real_inner_comm], fun c hc ↦ ?_⟩
  have hsum_eq : star c ⬝ᵥ (G *ᵥ c) = ‖∑ a : κ, c a • v a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
      G, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [real_inner_comm (v b) (v a)]; ring
  rw [hsum_eq]
  exact sq_pos_of_pos (norm_pos_iff.2 fun h0 ↦
    hc (funext ((Fintype.linearIndependent_iff.1 hv) c h0)))

private lemma eq_affine_saddle_formula {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : κ → EuclideanSpace ℝ ι) (hw : LinearIndependent ℝ w)
    (v ξ : EuclideanSpace ℝ ι) (r : κ → ℝ) (α : κ → ℝ)
    (hstat : ξ - v + ∑ k : κ, α k • w k = 0) (hact : ∀ k, ⟪w k, ξ⟫_ℝ = r k) :
    let G : Matrix κ κ ℝ := Matrix.of fun a b ↦ ⟪w a, w b⟫_ℝ
    α = G⁻¹ *ᵥ (fun a ↦ ⟪w a, v⟫_ℝ - r a) ∧
      ξ = v - ∑ k : κ, (G⁻¹ *ᵥ (fun a ↦ ⟪w a, v⟫_ℝ - r a)) k • w k := by
  intro G
  have hGdet : IsUnit G.det := G.isUnit_iff_isUnit_det.1
    (gram_matrix_posDef_of_linearIndependent w hw).isUnit
  have hGα : G *ᵥ α = fun a ↦ ⟪w a, v⟫_ℝ - r a := by
    ext a
    have h0 := congr_arg (fun z : EuclideanSpace ℝ ι ↦ ⟪w a, z⟫_ℝ) hstat
    simp only [inner_add_right, inner_sub_right, inner_sum, real_inner_smul_right, inner_zero_right,
      hact a] at h0
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply]
    have hsum : ∑ b : κ, ⟪w a, w b⟫_ℝ * α b = ∑ b : κ, α b * ⟪w a, w b⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hα : α = G⁻¹ *ᵥ (fun a ↦ ⟪w a, v⟫_ℝ - r a) := by
    have h1 := congr_arg (G⁻¹ *ᵥ ·) hGα
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet, Matrix.one_mulVec] at h1
  refine ⟨hα, ?_⟩; rw [← hα]
  exact eq_of_sub_eq_zero (by rw [sub_sub_eq_add_sub]; abel_nf at hstat ⊢; exact hstat)

private lemma saddle_solution_locally_lipschitz {X ι κ : Type*} [NormedAddCommGroup X]
    [Fintype ι] [Fintype κ]
    (v : X → EuclideanSpace ℝ ι) (W : X → κ → EuclideanSpace ℝ ι) (rhs : X → κ → ℝ)
    {x₀ : X} {r₀ L₀ : ℝ} (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hvLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖v x - v y‖ ≤ L₀ * ‖x - y‖)
    (hWLip : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖W x k - W y k‖ ≤ L₀ * ‖x - y‖)
    (hrhsLip : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      |rhs x k - rhs y k| ≤ L₀ * ‖x - y‖)
    (hW_cont : ∀ k, ContinuousAt (fun x ↦ W x k) x₀)
    (hli₀ : LinearIndependent ℝ (W x₀)) :
    ∃ rI > 0, ∃ LI ≥ 0, ∀ x ∈ Metric.ball x₀ rI, ∀ y ∈ Metric.ball x₀ rI,
      LinearIndependent ℝ (W x) ∧
      ∀ ξx ξy : EuclideanSpace ℝ ι,
        (∃ αx : κ → ℝ, ξx - v x + ∑ k, αx k • W x k = 0 ∧ ∀ k, ⟪W x k, ξx⟫_ℝ = rhs x k) →
        (∃ αy : κ → ℝ, ξy - v y + ∑ k, αy k • W y k = 0 ∧ ∀ k, ⟪W y k, ξy⟫_ℝ = rhs y k) →
        ‖ξx - ξy‖ ≤ LI * ‖x - y‖ := by
  classical
  let G : X → Matrix κ κ ℝ := fun x ↦ Matrix.of fun p q ↦ ⟪W x p, W x q⟫_ℝ
  have hG_cont : ContinuousAt G x₀ :=
    continuousAt_pi.2 fun p ↦ continuousAt_pi.2 fun q ↦ (hW_cont p).inner (hW_cont q)
  let BW : ℝ := (∑ k : κ, ‖W x₀ k‖) + L₀ * r₀ + 1
  let Bv : ℝ := ‖v x₀‖ + L₀ * r₀ + 1
  let Br : ℝ := (∑ k : κ, |rhs x₀ k|) + L₀ * r₀ + 1
  have hBW_pos : 0 < BW := by
    have : 0 ≤ ∑ k : κ, ‖W x₀ k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; nlinarith
  have hBv_pos : 0 < Bv := by nlinarith [norm_nonneg (v x₀)]
  have hBr_pos : 0 < Br := by
    have : 0 ≤ ∑ k : κ, |rhs x₀ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; nlinarith
  have hW_bnd : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, ‖W x k‖ ≤ BW := fun k x hx ↦ by
    have h1 := hWLip k x hx x₀ (Metric.mem_ball_self hr₀)
    have h2 : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h3 : ‖W x₀ k‖ ≤ ∑ q : κ, ‖W x₀ q‖ :=
      Finset.single_le_sum (f := fun q ↦ ‖W x₀ q‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    have h4 : ‖W x k‖ ≤ ‖W x₀ k‖ + ‖W x k - W x₀ k‖ := by
      simpa [sub_add_cancel] using norm_add_le (W x₀ k) (W x k - W x₀ k)
    dsimp only [BW]; nlinarith
  have hv_bnd : ∀ x ∈ Metric.ball x₀ r₀, ‖v x‖ ≤ Bv := fun x hx ↦ by
    have h1 := hvLip x hx x₀ (Metric.mem_ball_self hr₀)
    have h2 : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h4 : ‖v x‖ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (v x₀) (v x - v x₀)
    dsimp only [Bv]; nlinarith
  have hrhs_bnd : ∀ k, ∀ x ∈ Metric.ball x₀ r₀, |rhs x k| ≤ Br := fun k x hx ↦ by
    have h1 := hrhsLip k x hx x₀ (Metric.mem_ball_self hr₀)
    have h2 : ‖x - x₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have h3 : |rhs x₀ k| ≤ ∑ q : κ, |rhs x₀ q| :=
      Finset.single_le_sum (f := fun q ↦ |rhs x₀ q|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have h4 := abs_sub_abs_le_abs_sub (rhs x k) (rhs x₀ k); dsimp only [Br]; nlinarith
  have hG_lip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀,
      ∀ p q, |G x p q - G y p q| ≤ (2 * BW * L₀) * dist x y := fun x hx y hy p q ↦ by
    have hsplit : ⟪W x p, W x q⟫_ℝ - ⟪W y p, W y q⟫_ℝ =
        ⟪W x p - W y p, W x q⟫_ℝ + ⟪W y p, W x q - W y q⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    change |⟪W x p, W x q⟫_ℝ - ⟪W y p, W y q⟫_ℝ| ≤ _; rw [hsplit, dist_eq_norm]
    have hC := mul_le_mul (hWLip p x hx y hy) (hW_bnd q x hx) (norm_nonneg _) (by positivity)
    have hD := mul_le_mul (hW_bnd p y hy) (hWLip q x hx y hy) (norm_nonneg _) hBW_pos.le
    linarith [abs_add_le ⟪W x p - W y p, W x q⟫_ℝ ⟪W y p, W x q - W y q⟫_ℝ,
      abs_real_inner_le_norm (W x p - W y p) (W x q),
      abs_real_inner_le_norm (W y p) (W x q - W y q)]
  have hGdet₀ : (G x₀).det ≠ 0 := isUnit_iff_ne_zero.1 ((G x₀).isUnit_iff_isUnit_det.1
    (gram_matrix_posDef_of_linearIndependent (W x₀) hli₀).isUnit)
  obtain ⟨r₁, hr₁_pos, hr₁_le, Cinv, hCinv_nn, hGinv_bnd, hGinv_lip⟩ :=
    matrix_inv_locally_bounded_and_lipschitz hGdet₀ hG_cont hr₀ (by positivity) hG_lip
  obtain ⟨r₂, hr₂_pos, hball_li⟩ :=
    Metric.eventually_nhds_iff.1 ((continuousAt_pi.2 hW_cont).eventually hli₀.eventually)
  let N : ℝ := (Fintype.card κ : ℝ); let Bq : ℝ := BW * Bv + Br
  let Lq : ℝ := (BW + Bv + 1) * L₀; let LGinv : ℝ := N ^ 2 * Cinv ^ 2 * (2 * BW * L₀)
  let Lα : ℝ := N * (LGinv * Bq + Cinv * Lq); let Bα : ℝ := N * Cinv * Bq
  let LI : ℝ := L₀ + N * (Lα * BW + Bα * L₀)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, LI, by positivity, fun x hx y hy ↦ ?_⟩
  have hx₁ := Metric.ball_subset_ball (min_le_left r₁ r₂) hx
  have hy₁ := Metric.ball_subset_ball (min_le_left r₁ r₂) hy
  have hx₀ := Metric.ball_subset_ball hr₁_le hx₁; have hy₀ := Metric.ball_subset_ball hr₁_le hy₁
  have hli_x := hball_li (lt_of_lt_of_le (Metric.mem_ball.1 hx) (min_le_right _ _))
  have hli_y := hball_li (lt_of_lt_of_le (Metric.mem_ball.1 hy) (min_le_right _ _))
  refine ⟨hli_x, fun ξx ξy ⟨αx, hstat_x, hact_x⟩ ⟨αy, hstat_y, hact_y⟩ ↦ ?_⟩
  let qx : κ → ℝ := fun a ↦ ⟪W x a, v x⟫_ℝ - rhs x a
  let qy : κ → ℝ := fun a ↦ ⟪W y a, v y⟫_ℝ - rhs y a
  have ⟨hαx, hξx⟩ := eq_affine_saddle_formula (W x) hli_x (v x) ξx (rhs x) αx hstat_x hact_x
  have ⟨hαy, hξy⟩ := eq_affine_saddle_formula (W y) hli_y (v y) ξy (rhs y) αy hstat_y hact_y
  have hq_bnd : ∀ a, |qx a| ≤ Bq ∧ |qy a| ≤ Bq := fun a ↦
    ⟨by linarith [abs_sub ⟪W x a, v x⟫_ℝ (rhs x a), abs_real_inner_le_norm (W x a) (v x),
          mul_le_mul (hW_bnd a x hx₀) (hv_bnd x hx₀) (norm_nonneg _) hBW_pos.le, hrhs_bnd a x hx₀],
     by linarith [abs_sub ⟪W y a, v y⟫_ℝ (rhs y a), abs_real_inner_le_norm (W y a) (v y),
          mul_le_mul (hW_bnd a y hy₀) (hv_bnd y hy₀) (norm_nonneg _) hBW_pos.le, hrhs_bnd a y hy₀]⟩
  have hq_lip : ∀ a, |qx a - qy a| ≤ Lq * ‖x - y‖ := fun a ↦ by
    have hsp : qx a - qy a =
        ⟪W x a - W y a, v x⟫_ℝ + ⟪W y a, v x - v y⟫_ℝ - (rhs x a - rhs y a) := by
      dsimp only [qx, qy]; rw [inner_sub_left, inner_sub_right]; ring
    rw [hsp]
    have h5 := mul_le_mul (hWLip a x hx₀ y hy₀) (hv_bnd x hx₀) (norm_nonneg _) (by positivity)
    have h6 := mul_le_mul (hW_bnd a y hy₀) (hvLip x hx₀ y hy₀) (norm_nonneg _) hBW_pos.le
    dsimp only [Lq]
    linarith [abs_sub (⟪W x a - W y a, v x⟫_ℝ + ⟪W y a, v x - v y⟫_ℝ) (rhs x a - rhs y a),
      abs_add_le ⟪W x a - W y a, v x⟫_ℝ ⟪W y a, v x - v y⟫_ℝ,
      abs_real_inner_le_norm (W x a - W y a) (v x), abs_real_inner_le_norm (W y a) (v x - v y),
      hrhsLip a x hx₀ y hy₀]
  have hα_bnd : ∀ k, |αy k| ≤ Bα := fun k ↦ by
    rw [hαy]; simp only [Matrix.mulVec, dotProduct]
    calc |∑ a, (G y)⁻¹ k a * qy a| ≤ ∑ a, |(G y)⁻¹ k a| * |qy a| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul]; rfl)
      _ ≤ ∑ _a : κ, Cinv * Bq := Finset.sum_le_sum fun a _ ↦
          mul_le_mul ((hGinv_bnd y hy₁).2 k a) (hq_bnd a).2 (abs_nonneg _) hCinv_nn
      _ = Bα := by simp [Bα, N, Finset.sum_const, Finset.card_univ, mul_assoc]
  have hα_lip : ∀ k, |αx k - αy k| ≤ Lα * ‖x - y‖ := fun k ↦ by
    rw [hαx, hαy]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    calc |∑ a, ((G x)⁻¹ k a * qx a - (G y)⁻¹ k a * qy a)|
        ≤ ∑ a, |((G x)⁻¹ k a - (G y)⁻¹ k a) * qx a + (G y)⁻¹ k a * (qx a - qy a)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ le_of_eq (congr_arg abs (by ring)))
      _ ≤ ∑ _a : κ, (LGinv * Bq + Cinv * Lq) * ‖x - y‖ := Finset.sum_le_sum fun a _ ↦ by
          have h1 := hGinv_lip x hx₁ y hy₁ k a; simp only [dist_eq_norm] at h1
          have h2 := abs_add_le (((G x)⁻¹ k a - (G y)⁻¹ k a) * qx a) ((G y)⁻¹ k a * (qx a - qy a))
          rw [abs_mul, abs_mul] at h2
          linarith [mul_le_mul h1 (hq_bnd a).1 (abs_nonneg _) (by positivity),
            mul_le_mul ((hGinv_bnd y hy₁).2 k a) (hq_lip a) (abs_nonneg _) hCinv_nn]
      _ = Lα * ‖x - y‖ := by simp [Lα, N, Finset.sum_const, Finset.card_univ]; ring
  rw [hξx, hξy, ← hαx, ← hαy]
  have hsp : (v x - ∑ k, αx k • W x k) - (v y - ∑ k, αy k • W y k) =
      (v x - v y) - ∑ k, ((αx k - αy k) • W x k + αy k • (W x k - W y k)) := by
    rw [Finset.sum_add_distrib]; simp only [sub_smul, smul_sub, Finset.sum_sub_distrib]; abel
  rw [hsp]
  have hsum_le : ‖∑ k, ((αx k - αy k) • W x k + αy k • (W x k - W y k))‖ ≤
      N * (Lα * BW + Bα * L₀) * ‖x - y‖ := by
    have hfin : (∑ _k : κ, (Lα * BW + Bα * L₀) * ‖x - y‖) =
        N * (Lα * BW + Bα * L₀) * ‖x - y‖ := by simp [N, Finset.sum_const, Finset.card_univ]; ring
    rw [← hfin]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      have h0 := norm_add_le ((αx k - αy k) • W x k) (αy k • (W x k - W y k))
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h0
      linarith [mul_le_mul (hα_lip k) (hW_bnd k x hx₀) (norm_nonneg _) (by positivity),
        mul_le_mul (hα_bnd k) (hWLip k x hx₀ y hy₀) (norm_nonneg _) (by positivity)])
  have hsub := norm_sub_le (v x - v y) (∑ k, ((αx k - αy k) • W x k + αy k • (W x k - W y k)))
  have hv := hvLip x hx₀ y hy₀; dsimp only [LI]; linarith

private lemma continuousAt_of_ball_lip {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    {x₀ : X} {r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) {f : X → Y}
    (hf : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖f x - f y‖ ≤ L₀ * ‖x - y‖)
    {x : X} (hx : x ∈ Metric.ball x₀ r₀) : ContinuousAt f x := by
  obtain ⟨δ₀, hδ₀, hballδ⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min δ₀ (ε / (L₀ + 1)), lt_min hδ₀ (div_pos hε (by linarith)), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy₀ : y ∈ Metric.ball x₀ r₀ := hballδ (Metric.mem_ball.2
    (lt_of_lt_of_le (by rwa [dist_eq_norm]) (min_le_left _ _)))
  have h1 := hf y hy₀ x hx
  have h2 := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hy (min_le_right _ _))) hL₀
  have h3 : L₀ * (ε / (L₀ + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Janin–Liu Local Lipschitz Stability of Parametric Euclidean Projections under MFCQ and
Constant Rank**: for a real normed parameter space `X`, `E = EuclideanSpace ℝ ι` (`[Fintype ι]`),
and moving polyhedral/affine set
`K x = {ξ : E | (∀ i, ⟪A x i, ξ⟫ = b x i) ∧ (∀ j, ⟪C x j, ξ⟫ ≤ d x j)}`
with target `v : X → E`, if `v, A, b, C, d` are locally Lipschitz on `Metric.ball x₀ r₀`, MFCQ
holds at `(x₀, ξ₀)` (linearly independent `A x₀` and Slater direction `dir`), and constant rank
holds near `x₀` for all active subsets at `(x₀, ξ₀)`, then the unique projection `P(x)` of `v x`
onto `K x` exists and is locally Lipschitz on a ball around `x₀`. -/
theorem exists_locallyLipschitz_parametricProjection_of_mfcq_constantRank
    {X ι κEq κIneq : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [Finite κEq] [Finite κIneq]
    (v : X → EuclideanSpace ℝ ι)
    (A : X → κEq → EuclideanSpace ℝ ι) (b : X → κEq → ℝ)
    (C : X → κIneq → EuclideanSpace ℝ ι) (d : X → κIneq → ℝ)
    {x₀ : X} {r₀ L₀ : ℝ} (hr₀ : 0 < r₀) (hL₀ : 0 ≤ L₀)
    (hvLip : ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖v x - v y‖ ≤ L₀ * ‖x - y‖)
    (hALip : ∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖A x i - A y i‖ ≤ L₀ * ‖x - y‖)
    (hbLip : ∀ i, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |b x i - b y i| ≤ L₀ * ‖x - y‖)
    (hCLip : ∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, ‖C x j - C y j‖ ≤ L₀ * ‖x - y‖)
    (hdLip : ∀ j, ∀ x ∈ Metric.ball x₀ r₀, ∀ y ∈ Metric.ball x₀ r₀, |d x j - d y j| ≤ L₀ * ‖x - y‖)
    (hA_indep : LinearIndependent ℝ (A x₀))
    {ξ₀ : EuclideanSpace ℝ ι}
    (hξ₀_feas : (∀ i, ⟪A x₀ i, ξ₀⟫_ℝ = b x₀ i) ∧ (∀ j, ⟪C x₀ j, ξ₀⟫_ℝ ≤ d x₀ j))
    (hξ₀_proj : ∀ ξ : EuclideanSpace ℝ ι,
      (∀ i, ⟪A x₀ i, ξ⟫_ℝ = b x₀ i) → (∀ j, ⟪C x₀ j, ξ⟫_ℝ ≤ d x₀ j) →
      ⟪v x₀ - ξ₀, ξ - ξ₀⟫_ℝ ≤ 0)
    (hSlater : ∃ dir : EuclideanSpace ℝ ι, (∀ i, ⟪A x₀ i, dir⟫_ℝ = 0) ∧
      (∀ j, ⟪C x₀ j, ξ₀⟫_ℝ = d x₀ j → ⟪C x₀ j, dir⟫_ℝ < 0))
    (hCRCQ : ∀ I : Finset κIneq, (∀ j ∈ I, ⟪C x₀ j, ξ₀⟫_ℝ = d x₀ j) →
      ∀ᶠ x in 𝓝 x₀,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x) (fun j : I ↦ C x j.val)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x₀)
            (fun j : I ↦ C x₀ j.val))))) :
    ∃ r > 0, ∃ L ≥ 0, ∃ P : X → EuclideanSpace ℝ ι,
      P x₀ = ξ₀ ∧
      (∀ x ∈ Metric.ball x₀ r,
        ((∀ i, ⟪A x i, P x⟫_ℝ = b x i) ∧ (∀ j, ⟪C x j, P x⟫_ℝ ≤ d x j)) ∧
        (∀ ξ, (∀ i, ⟪A x i, ξ⟫_ℝ = b x i) → (∀ j, ⟪C x j, ξ⟫_ℝ ≤ d x j) →
          ⟪v x - P x, ξ - P x⟫_ℝ ≤ 0)) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, ‖P x - P y‖ ≤ L * ‖x - y‖) := by
  classical
  cases nonempty_fintype κEq; cases nonempty_fintype κIneq
  let K : X → Set (EuclideanSpace ℝ ι) :=
    fun x ↦ {ξ | (∀ i, ⟪A x i, ξ⟫_ℝ = b x i) ∧ (∀ j, ⟪C x j, ξ⟫_ℝ ≤ d x j)}
  have hK_closed : ∀ x, IsClosed (K x) := fun x ↦ by
    have heq : K x = (⋂ i : κEq, {ξ : EuclideanSpace ℝ ι | ⟪A x i, ξ⟫_ℝ = b x i}) ∩
        (⋂ j : κIneq, {ξ : EuclideanSpace ℝ ι | ⟪C x j, ξ⟫_ℝ ≤ d x j}) := by ext ξ; simp [K]
    rw [heq]; exact (isClosed_iInter fun i ↦ isClosed_eq (continuous_const.inner continuous_id)
      continuous_const).inter (isClosed_iInter fun j ↦
        isClosed_le (continuous_const.inner continuous_id) continuous_const)
  have hK_conv : ∀ x, Convex ℝ (K x) := fun x ξ₁ h₁ ξ₂ h₂ a₁ a₂ ha₁ ha₂ hab ↦
    ⟨fun i ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h₁.1 i, h₂.1 i, ← add_mul,
        hab, one_mul],
     fun j ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      calc a₁ * ⟪C x j, ξ₁⟫_ℝ + a₂ * ⟪C x j, ξ₂⟫_ℝ ≤ a₁ * d x j + a₂ * d x j :=
            add_le_add (mul_le_mul_of_nonneg_left (h₁.2 j) ha₁)
              (mul_le_mul_of_nonneg_left (h₂.2 j) ha₂)
        _ = d x j := by rw [← add_mul, hab, one_mul]⟩
  have hdata_cont : ∀ x ∈ Metric.ball x₀ r₀, ContinuousAt v x ∧
      (∀ i, ContinuousAt (fun z ↦ A z i) x) ∧ (∀ i, ContinuousAt (fun z ↦ b z i) x) ∧
      (∀ j, ContinuousAt (fun z ↦ C z j) x) ∧ (∀ j, ContinuousAt (fun z ↦ d z j) x) := fun x hx ↦
    ⟨continuousAt_of_ball_lip hL₀ hvLip hx,
     fun i ↦ continuousAt_of_ball_lip hL₀ (hALip i) hx,
     fun i ↦ continuousAt_of_ball_lip hL₀ (fun u hu w hw ↦ by
       simpa [Real.norm_eq_abs] using hbLip i u hu w hw) hx,
     fun j ↦ continuousAt_of_ball_lip hL₀ (hCLip j) hx,
     fun j ↦ continuousAt_of_ball_lip hL₀ (fun u hu w hw ↦ by
       simpa [Real.norm_eq_abs] using hdLip j u hu w hw) hx⟩
  obtain ⟨hv_cont, hA_cont, hb_cont, hC_cont, hd_cont⟩ := hdata_cont x₀ (Metric.mem_ball_self hr₀)
  obtain ⟨dir, hdirA, hdirC⟩ := hSlater
  let GA : X → Matrix κEq κEq ℝ := fun x ↦ Matrix.of fun i₁ i₂ ↦ ⟪A x i₁, A x i₂⟫_ℝ
  have hGA_det : (GA x₀).det ≠ 0 := isUnit_iff_ne_zero.1 ((GA x₀).isUnit_iff_isUnit_det.1
    (gram_matrix_posDef_of_linearIndependent (A x₀) hA_indep).isUnit)
  have hGA_cont : ContinuousAt GA x₀ :=
    continuousAt_pi.2 fun i₁ ↦ continuousAt_pi.2 fun i₂ ↦ (hA_cont i₁).inner (hA_cont i₂)
  have hGA_inv_cont := continuousAt_matrix_inv_crcq hGA_cont hGA_det
  let zAt : ℝ → X → EuclideanSpace ℝ ι := fun t x ↦ (ξ₀ + t • dir) -
    ∑ i : κEq, ((GA x)⁻¹ *ᵥ (fun a ↦ ⟪A x a, ξ₀ + t • dir⟫_ℝ - b x a)) i • A x i
  have hzAt_cont : ∀ t, ContinuousAt (zAt t) x₀ := fun t ↦ continuousAt_const.sub <|
    tendsto_finsetSum _ fun i _ ↦ (tendsto_finsetSum _ fun a _ ↦
      ((continuous_apply a).continuousAt.comp
        ((continuous_apply i).continuousAt.comp hGA_inv_cont)).mul
        (((hA_cont a).inner continuousAt_const).sub (hb_cont a))).smul (hA_cont i)
  have hzAt_x₀ : ∀ t, zAt t x₀ = ξ₀ + t • dir := fun t ↦ by
    have hzero : (fun a ↦ ⟪A x₀ a, ξ₀ + t • dir⟫_ℝ - b x₀ a) = 0 := funext fun a ↦ by
      rw [inner_add_right, real_inner_smul_right, hξ₀_feas.1 a, hdirA a, mul_zero, add_zero,
        sub_self]; rfl
    simp [zAt, hzero]
  have hzAt_eq : ∀ t, ∀ᶠ x in 𝓝 x₀, ∀ i, ⟪A x i, zAt t x⟫_ℝ = b x i := fun t ↦ by
    filter_upwards [((continuous_id.matrix_det).continuousAt.comp hGA_cont).eventually
      (isOpen_ne.mem_nhds hGA_det)] with x hdet i
    let rhs : κEq → ℝ := fun a ↦ ⟪A x a, ξ₀ + t • dir⟫_ℝ - b x a
    rw [inner_sub_right, inner_sum]
    have hsum : ∑ k : κEq, ⟪A x i, ((GA x)⁻¹ *ᵥ rhs) k • A x k⟫_ℝ =
        (GA x *ᵥ ((GA x)⁻¹ *ᵥ rhs)) i := by
      simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, GA, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsum, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (GA x) (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]; dsimp only [rhs]; ring
  have hex_t_slater : ∀ ε > 0, ∃ t : ℝ, 0 < t ∧ ‖t • dir‖ < ε ∧
      ∀ j, ⟪C x₀ j, ξ₀ + t • dir⟫_ℝ < d x₀ j := fun ε hε ↦ by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖t • dir‖ < ε := nhdsWithin_le_nhds <|
      ((continuous_norm.comp (continuous_id.smul continuous_const)).tendsto 0).eventually
        (Iio_mem_nhds (by simpa using hε))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ j : κIneq, ⟪C x₀ j, ξ₀ + t • dir⟫_ℝ < d x₀ j :=
      Filter.eventually_all.2 fun j ↦ by
        by_cases hj : ⟪C x₀ j, ξ₀⟫_ℝ = d x₀ j
        · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
          rw [inner_add_right, real_inner_smul_right, hj]
          linarith [mul_neg_of_pos_of_neg ht (hdirC j hj)]
        · have hc : Continuous (fun t : ℝ ↦ ⟪C x₀ j, ξ₀ + t • dir⟫_ℝ) :=
            continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
          exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually
            (Iio_mem_nhds (by simpa using lt_of_le_of_ne (hξ₀_feas.2 j) hj)))
    exact (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) (h1.and h2)).exists
  have hev_z_mem : ∀ t : ℝ, (∀ j, ⟪C x₀ j, ξ₀ + t • dir⟫_ℝ < d x₀ j) →
      ∀ᶠ x in 𝓝 x₀, zAt t x ∈ K x := fun t hstrict ↦ by
    have hineq : ∀ᶠ x in 𝓝 x₀, ∀ j, ⟪C x j, zAt t x⟫_ℝ ≤ d x j :=
      Filter.eventually_all.2 fun j ↦ by
        have hc : ContinuousAt (fun x ↦ ⟪C x j, zAt t x⟫_ℝ - d x j) x₀ :=
          ((hC_cont j).inner (hzAt_cont t)).sub (hd_cont j)
        have hlt0 : ⟪C x₀ j, zAt t x₀⟫_ℝ - d x₀ j < 0 := by rw [hzAt_x₀]; linarith [hstrict j]
        exact (hc.eventually (Iio_mem_nhds hlt0)).mono fun _ h ↦ by linarith
    filter_upwards [hzAt_eq t, hineq] with x h1 h2 using ⟨h1, h2⟩
  obtain ⟨t₁, _, _, ht₁_strict⟩ := hex_t_slater 1 zero_lt_one
  have hev_z₁_mem := hev_z_mem t₁ ht₁_strict
  let P : X → EuclideanSpace ℝ ι := fun x ↦
    if hne : (K x).Nonempty then
      GameTheory.hilbertProjection (K x) hne (hK_closed x).isComplete (hK_conv x) (v x)
    else ξ₀
  have hP_x₀ : P x₀ = ξ₀ := by
    have hne : (K x₀).Nonempty := ⟨ξ₀, hξ₀_feas⟩
    dsimp only [P]; rw [dite_eq_left hne]
    exact ((GameTheory.eq_hilbertProjection_iff hne (hK_closed x₀).isComplete (hK_conv x₀)).2
      ⟨hξ₀_feas, fun ξ hξ ↦ hξ₀_proj ξ hξ.1 hξ.2⟩).symm
  have hP_spec : ∀ x, (K x).Nonempty → P x ∈ K x ∧ ∀ ξ ∈ K x, ⟪v x - P x, ξ - P x⟫_ℝ ≤ 0 := by
    intro x hne; dsimp only [P]; rw [dite_eq_left hne]
    exact ⟨GameTheory.hilbertProjection_mem (K x) hne _ _ (v x),
      fun ξ hξ ↦ GameTheory.inner_hilbertProjection_le_zero hne _ _ (v x) hξ⟩
  have hP_dist_le : ∀ x z, z ∈ K x → ‖v x - P x‖ ≤ ‖v x - z‖ := fun x z hz ↦ by
    have hproj := (hP_spec x ⟨z, hz⟩).2 z hz
    have hsq : ‖v x - z‖ ^ 2 = ‖v x - P x‖ ^ 2 + ‖P x - z‖ ^ 2 - 2 * ⟪v x - P x, z - P x⟫_ℝ := by
      have hsp : v x - z = (v x - P x) - (z - P x) := by abel
      rw [hsp, norm_sub_sq_real, norm_sub_rev z]; ring
    nlinarith [sq_nonneg ‖P x - z‖, norm_nonneg (v x - P x), norm_nonneg (v x - z)]
  have hP_cont : ContinuousAt P x₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε; by_contra! hnot
    choose xs hxs_dist hxs_far using fun n : ℕ ↦ hnot ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hxs_tend : Tendsto xs atTop (𝓝 x₀) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn ↦ (hxs_dist n).trans_le (le_trans (by gcongr) hN.le)⟩
    let R : ℝ := 2 * (‖v x₀‖ + 1) + (‖zAt t₁ x₀‖ + 1)
    have hP_ev : ∀ᶠ n in atTop, ‖P (xs n)‖ ≤ R ∧ (K (xs n)).Nonempty := by
      filter_upwards [hxs_tend.eventually hev_z₁_mem,
        ((continuous_norm.tendsto _).comp (hv_cont.tendsto.comp hxs_tend)).eventually
          (Iio_mem_nhds (lt_add_one ‖v x₀‖)),
        ((continuous_norm.tendsto _).comp ((hzAt_cont t₁).tendsto.comp hxs_tend)).eventually
          (Iio_mem_nhds (lt_add_one ‖zAt t₁ x₀‖))] with n hzn hvn hz1n
      refine ⟨?_, ⟨zAt t₁ (xs n), hzn⟩⟩
      have hle := hP_dist_le (xs n) (zAt t₁ (xs n)) hzn
      have h1 : ‖P (xs n)‖ ≤ ‖v (xs n)‖ + ‖v (xs n) - P (xs n)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (v (xs n)) (v (xs n) - P (xs n))
      change ‖v (xs n)‖ < ‖v x₀‖ + 1 at hvn; change ‖zAt t₁ (xs n)‖ < ‖zAt t₁ x₀‖ + 1 at hz1n
      dsimp only [R]; linarith [norm_sub_le (v (xs n)) (zAt t₁ (xs n))]
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hP_ev
    obtain ⟨ξ_lim, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).tendsto_subseq
        (x := fun n ↦ P (xs (n + N₀))) fun n ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]; exact (hN₀ (n + N₀) (Nat.le_add_left _ _)).1
    let ψ : ℕ → ℕ := fun n ↦ φ n + N₀
    have hxsψ : Tendsto (xs ∘ ψ) atTop (𝓝 x₀) :=
      hxs_tend.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    have hξlim_K : ξ_lim ∈ K x₀ := ⟨fun i ↦
      tendsto_nhds_unique (((hA_cont i).tendsto.comp hxsψ).inner hφ_lim)
        (((hb_cont i).tendsto.comp hxsψ).congr fun n ↦
          ((hP_spec _ (hN₀ (ψ n) (Nat.le_add_left _ _)).2).1.1 i).symm),
      fun j ↦ le_of_tendsto_of_tendsto (((hC_cont j).tendsto.comp hxsψ).inner hφ_lim)
        ((hd_cont j).tendsto.comp hxsψ) (Eventually.of_forall fun n ↦
          (hP_spec _ (hN₀ (ψ n) (Nat.le_add_left _ _)).2).1.2 j)⟩
    have hnorm_le : ‖v x₀ - ξ_lim‖ ≤ ‖v x₀ - ξ₀‖ := le_of_forall_pos_le_add fun δ hδ ↦ by
      obtain ⟨t, _, ht_norm, ht_strict⟩ := hex_t_slater δ hδ
      have hr : Tendsto (fun n ↦ ‖v (xs (ψ n)) - zAt t (xs (ψ n))‖) atTop
          (𝓝 ‖v x₀ - (ξ₀ + t • dir)‖) := by
        rw [← hzAt_x₀ t]
        exact (continuous_norm.tendsto _).comp
          ((hv_cont.tendsto.comp hxsψ).sub ((hzAt_cont t).tendsto.comp hxsψ))
      have hle := le_of_tendsto_of_tendsto
        ((continuous_norm.tendsto _).comp ((hv_cont.tendsto.comp hxsψ).sub hφ_lim)) hr
        ((hxsψ.eventually (hev_z_mem t ht_strict)).mono fun n hzt ↦
          hP_dist_le (xs (ψ n)) (zAt t (xs (ψ n))) hzt)
      calc ‖v x₀ - ξ_lim‖ ≤ ‖v x₀ - (ξ₀ + t • dir)‖ := hle
        _ = ‖(v x₀ - ξ₀) - t • dir‖ := by abel_nf
        _ ≤ ‖v x₀ - ξ₀‖ + δ := by linarith [norm_sub_le (v x₀ - ξ₀) (t • dir)]
    have hξlim_eq : ξ_lim = ξ₀ := by
      have hproj0 := hξ₀_proj ξ_lim hξlim_K.1 hξlim_K.2
      have hsq : ‖v x₀ - ξ_lim‖ ^ 2 = ‖v x₀ - ξ₀‖ ^ 2 + ‖ξ_lim - ξ₀‖ ^ 2 -
          2 * ⟪v x₀ - ξ₀, ξ_lim - ξ₀⟫_ℝ := by
        have hsp : v x₀ - ξ_lim = (v x₀ - ξ₀) - (ξ_lim - ξ₀) := by abel
        rw [hsp, norm_sub_sq_real]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (by
        nlinarith [sq_nonneg ‖v x₀ - ξ_lim‖, sq_nonneg ‖v x₀ - ξ₀‖,
          norm_nonneg (v x₀ - ξ_lim), norm_nonneg (v x₀ - ξ₀), norm_nonneg (ξ_lim - ξ₀)]))
    have hfar_lim : ε ≤ dist ξ_lim (P x₀) :=
      ge_of_tendsto ((continuous_id.dist continuous_const).tendsto _ |>.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hxs_far (ψ n))
    rw [hξlim_eq, hP_x₀, dist_self] at hfar_lim; linarith
  let A₀ : Finset κIneq := Finset.univ.filter fun j ↦ ⟪C x₀ j, ξ₀⟫_ℝ = d x₀ j
  have hev_inact : ∀ᶠ x in 𝓝 x₀, ∀ j : κIneq, j ∉ A₀ → ⟪C x j, P x⟫_ℝ < d x j :=
    Filter.eventually_all.2 fun j ↦ by
      by_cases hj : j ∈ A₀
      · exact Eventually.of_forall fun _ h ↦ absurd hj h
      · have hlt := lt_of_le_of_ne (hξ₀_feas.2 j) (by simpa [A₀] using hj)
        have hc : ContinuousAt (fun x ↦ ⟪C x j, P x⟫_ℝ - d x j) x₀ :=
          ((hC_cont j).inner hP_cont).sub (hd_cont j)
        have hlt0 : ⟪C x₀ j, P x₀⟫_ℝ - d x₀ j < 0 := by rw [hP_x₀]; linarith
        exact (hc.eventually (Iio_mem_nhds hlt0)).mono fun _ hx _ ↦ by linarith
  let IndepSubsets : Finset (Finset κIneq) :=
    A₀.powerset.filter fun I ↦ LinearIndependent ℝ (Sum.elim (A x₀) (fun j : I ↦ C x₀ j.val))
  have hev_crcq_all : ∀ᶠ x in 𝓝 x₀, ∀ I ∈ A₀.powerset,
      Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x) (fun j : I ↦ C x j.val)))) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x₀) (fun j : I ↦ C x₀ j.val)))) :=
    (Finset.eventually_all A₀.powerset).2 fun I hI ↦
      hCRCQ I fun j hj ↦ (Finset.mem_filter.1 (Finset.mem_powerset.1 hI hj)).2
  choose rI hrI_pos LI hLI_nn hSI using fun I : IndepSubsets ↦
    saddle_solution_locally_lipschitz v (fun x ↦ Sum.elim (A x) (fun j : I.val ↦ C x j.val))
      (fun x ↦ Sum.elim (b x) (fun j : I.val ↦ d x j.val)) hr₀ hL₀ hvLip
      (fun k ↦ by cases k with | inl i => exact hALip i | inr j => exact hCLip j.val)
      (fun k ↦ by cases k with | inl i => exact hbLip i | inr j => exact hdLip j.val)
      (fun k ↦ by cases k with | inl i => exact hA_cont i | inr j => exact hC_cont j.val)
      (Finset.mem_filter.1 I.property).2
  have hev_all : ∀ᶠ x in 𝓝 x₀,
      x ∈ Metric.ball x₀ r₀ ∧ zAt t₁ x ∈ K x ∧ LinearIndependent ℝ (A x) ∧
      (∀ j, j ∉ A₀ → ⟪C x j, P x⟫_ℝ < d x j) ∧
      (∀ I ∈ A₀.powerset,
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x) (fun j : I ↦ C x j.val)))) =
        Module.finrank ℝ (Submodule.span ℝ (Set.range (Sum.elim (A x₀)
            (fun j : I ↦ C x₀ j.val))))) ∧
      (∀ I : IndepSubsets, x ∈ Metric.ball x₀ (rI I)) :=
    Filter.Eventually.and (Metric.ball_mem_nhds x₀ hr₀) (hev_z₁_mem.and
      (((continuousAt_pi.2 hA_cont).eventually hA_indep.eventually).and (hev_inact.and
        (hev_crcq_all.and (Filter.eventually_all.2 fun I ↦ Metric.ball_mem_nhds x₀ (hrI_pos I))))))
  obtain ⟨r, hr_pos, hball_all⟩ := Metric.eventually_nhds_iff.1 hev_all
  have hEmpty_mem : (∅ : Finset κIneq) ∈ IndepSubsets :=
    Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hg' : ∑ i : κEq, g (Sum.inl i) • A x₀ i = 0 := by
        rw [Fintype.sum_sum_type] at hg; simpa using hg
      rintro (i | ⟨j, hj⟩)
      · exact (Fintype.linearIndependent_iff.1 hA_indep) (fun i ↦ g (Sum.inl i)) hg' i
      · exact (Finset.notMem_empty j hj).elim⟩
  let L : ℝ := Finset.univ.sup' ⟨⟨∅, hEmpty_mem⟩, Finset.mem_univ _⟩ LI
  have hL_nn : 0 ≤ L :=
    le_trans (hLI_nn ⟨∅, hEmpty_mem⟩) (Finset.le_sup' LI (Finset.mem_univ ⟨∅, hEmpty_mem⟩))
  let Cell : IndepSubsets → Set X := fun I ↦
    {x ∈ Metric.ball x₀ r | ∃ α : κEq ⊕ I.val → ℝ, (∀ j : I.val, 0 ≤ α (Sum.inr j)) ∧
      P x - v x + ∑ k, α k • Sum.elim (A x) (fun j : I.val ↦ C x j.val) k = 0 ∧
      ∀ k, ⟪Sum.elim (A x) (fun j : I.val ↦ C x j.val) k, P x⟫_ℝ =
        Sum.elim (b x) (fun j : I.val ↦ d x j.val) k}
  have hcover : ∀ x ∈ Metric.ball x₀ r, ∃ I : IndepSubsets, x ∈ Cell I := by
    intro x hx
    have hall := hball_all (Metric.mem_ball.1 hx)
    have ⟨hPxK, hPxProj⟩ := hP_spec x ⟨zAt t₁ x, hall.2.1⟩
    let Act : Finset κIneq := Finset.univ.filter fun j ↦ ⟪C x j, P x⟫_ℝ = d x j
    have hAct_sub : Act ⊆ A₀ := fun j hj ↦ by
      by_contra hnot; linarith [hall.2.2.2.1 j hnot, (Finset.mem_filter.1 hj).2]
    obtain ⟨lam, hlam_nn, μ, hcsum⟩ :=
      (TauCeti.forall_apply_nonpos_iff_exists_sum_smul_add_sum_smul_eq
        (fun j : Act ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (C x j.val)).toLinearMap)
        (fun i : κEq ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (A x i)).toLinearMap)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (v x - P x)).toLinearMap).1
        fun u huC huA ↦ by
          have hev_f : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P x + t • u ∈ K x :=
            Eventually.and (Eventually.of_forall fun t i ↦ by
                rw [inner_add_right, real_inner_smul_right, hPxK.1 i,
                  show ⟪A x i, u⟫_ℝ = 0 from huA i, mul_zero, add_zero])
              (Filter.eventually_all.2 fun j ↦ by
                by_cases hj : j ∈ Act
                · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
                  rw [inner_add_right, real_inner_smul_right, (Finset.mem_filter.1 hj).2]
                  linarith [mul_nonpos_of_nonneg_of_nonpos ht.le
                    (show ⟪C x j, u⟫_ℝ ≤ 0 from huC ⟨j, hj⟩)]
                · have hlt := lt_of_le_of_ne (hPxK.2 j) (by simpa [Act] using hj)
                  have hc : Continuous (fun t : ℝ ↦ ⟪C x j, P x + t • u⟫_ℝ) :=
                    continuous_const.inner
                      (continuous_const.add (continuous_id.smul continuous_const))
                  exact nhdsWithin_le_nhds <|
                    ((hc.tendsto 0).eventually (Iio_mem_nhds (by simpa using hlt))).mono
                      fun _ h ↦ h.le)
          obtain ⟨t, ht_pos, htu⟩ :=
            (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) hev_f).exists
          have hle := hPxProj (P x + t • u) htu
          rw [add_sub_cancel_left, real_inner_smul_right] at hle
          exact nonpos_of_mul_nonpos_right hle ht_pos
    have hrep : v x - P x = (∑ i : κEq, μ i • A x i) + (∑ j : Act, lam j • C x j.val) := by
      apply (InnerProductSpace.toDual ℝ _).injective
      ext u
      have hu := congr_arg (fun L : Module.Dual ℝ (EuclideanSpace ℝ ι) ↦ L u) hcsum
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul] at hu
      simp only [InnerProductSpace.toDual_apply_apply, inner_add_left, sum_inner,
        real_inner_smul_left]
      linarith
    obtain ⟨J, μ', lam', hlam'_nn, hlam'_supp, hJli, hJw⟩ :=
      exists_linearIndependent_conic_combination (A x) (fun j : Act ↦ C x j.val) (v x - P x)
        hall.2.2.1 ⟨μ, lam, hlam_nn, hrep⟩
    let I : Finset κIneq := J.map ⟨Subtype.val, Subtype.val_injective⟩
    have hI_Act : I ⊆ Act := fun j hj ↦ by
      obtain ⟨⟨_, hj'⟩, -, h⟩ := Finset.mem_map.1 hj; exact h ▸ hj'
    have hI_A₀ : I ⊆ A₀ := hI_Act.trans hAct_sub
    have hI_li_x : LinearIndependent ℝ (Sum.elim (A x) (fun j : I ↦ C x j.val)) := by
      let e : κEq ⊕ I ≃ κEq ⊕ J := Equiv.sumCongr (Equiv.refl _)
        { toFun := fun ⟨j, hj⟩ ↦ ⟨⟨j, hI_Act hj⟩, by
            obtain ⟨⟨j', hj'⟩, hJm, hEq⟩ := Finset.mem_map.1 hj; subst hEq; exact hJm⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨j.val, Finset.mem_map.2 ⟨j, hj, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfun : (Sum.elim (A x) (fun j : J ↦ C x j.val.val)) ∘ e =
          Sum.elim (A x) (fun j : I ↦ C x j.val) := funext fun k ↦ by cases k <;> rfl
      rw [← hfun]; exact hJli.comp e e.injective
    have hI_mem : I ∈ IndepSubsets := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hI_A₀, by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank] at hI_li_x ⊢
      rw [← hall.2.2.2.2.1 I (Finset.mem_powerset.2 hI_A₀), ← hI_li_x]⟩
    let α : κEq ⊕ I → ℝ := Sum.elim μ' fun j : I ↦ lam' ⟨j.val, hI_Act j.property⟩
    refine ⟨⟨I, hI_mem⟩, hx, α, fun j ↦ hlam'_nn ⟨j.val, hI_Act j.property⟩, ?_, fun k ↦ ?_⟩
    · have hsum_I : ∑ j : I, lam' ⟨j.val, hI_Act j.property⟩ • C x j.val =
        ∑ j : Act, lam' j • C x j.val := by
        rw [(Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by
          rw [hlam'_supp j hj, zero_smul]).symm]
        exact Finset.sum_bij (fun (j : I) _ ↦ (⟨j.val, hI_Act j.property⟩ : Act))
          (fun j _ ↦ by
            obtain ⟨⟨j', hj'⟩, hJm, hEq⟩ := Finset.mem_map.1 j.property
            have : (⟨j.val, hI_Act j.property⟩ : Act) = ⟨j', hj'⟩ :=
                Subtype.ext hEq.symm; rwa [this])
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j hj ↦ ⟨⟨j.val, Finset.mem_map.2 ⟨j, hj, rfl⟩⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hsum_all : ∑ k : κEq ⊕ I, α k • Sum.elim (A x) (fun j : I ↦ C x j.val) k =
          v x - P x := by
        rw [Fintype.sum_sum_type]; simp only [α, Sum.elim_inl, Sum.elim_inr]; rw [hsum_I, ← hJw]
      rw [hsum_all]; abel
    · cases k with | inl i => exact hPxK.1 i | inr j => exact (Finset.mem_filter.1
        (hI_Act j.property)).2
  have hCell_lip : ∀ I : IndepSubsets, ∀ x ∈ Cell I, ∀ y ∈ Cell I, ‖P x - P y‖ ≤ L * ‖x - y‖ := by
    intro I x hx y hy; obtain ⟨αx, -, hst_x, hact_x⟩ := hx.2; obtain ⟨αy, -, hst_y, hact_y⟩ := hy.2
    exact ((hSI I x ((hball_all (Metric.mem_ball.1 hx.1)).2.2.2.2.2 I)
      y ((hball_all (Metric.mem_ball.1 hy.1)).2.2.2.2.2 I)).2 (P x) (P y)
      ⟨αx, hst_x, hact_x⟩ ⟨αy, hst_y, hact_y⟩).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' LI (Finset.mem_univ I)) (norm_nonneg _))
  have hP_cont_ball : ContinuousOn P (Metric.ball x₀ r) := by
    intro x hx; refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]; by_contra! hnot; obtain ⟨ε, hε, hbad⟩ := hnot
    choose ys hys_dist hys_far using fun n : ℕ ↦ hbad ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    have hys_tend : Tendsto ys atTop (𝓝 x) := Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      exact ⟨N, fun n hn ↦ (hys_dist n).trans_le (le_trans (by gcongr) hN.le)⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
      (hys_tend.eventually (Metric.isOpen_ball.mem_nhds hx))
    let zs : ℕ → X := fun n ↦ ys (n + N₀)
    have hzs_tend : Tendsto zs atTop (𝓝 x) := hys_tend.comp (tendsto_add_atTop_nat N₀)
    choose idx hidx using fun n : ℕ ↦ hcover (zs n) (hN₀ (n + N₀) (Nat.le_add_left _ _))
    obtain ⟨I, hfreq⟩ := exists_frequently_eq_of_finite_crcq idx
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := Filter.extraction_of_frequently_atTop hfreq
    let ws : ℕ → X := fun n ↦ zs (φ n)
    have hws_tend : Tendsto ws atTop (𝓝 x) := hzs_tend.comp hφ_mono.tendsto_atTop
    have hws_cell : ∀ n, ws n ∈ Cell I := fun n ↦ by have := hidx (φ n); rwa [hφ_eq n] at this
    have hP_cauchy : CauchySeq (fun n ↦ P (ws n)) := Metric.cauchySeq_iff.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hws_tend.cauchySeq (δ / (L + 1))
        (div_pos hδ (by linarith))
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have h1 := hCell_lip I (ws m) (hws_cell m) (ws n) (hws_cell n)
      have h2 : ‖ws m - ws n‖ < δ / (L + 1) := by simpa [dist_eq_norm] using hN m hm n hn
      have h3 : L * (δ / (L + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      nlinarith
    obtain ⟨ξs, hξs_lim⟩ := cauchySeq_tendsto_of_complete hP_cauchy
    obtain ⟨hv_x, hA_x, hb_x, hC_x, hd_x⟩ := hdata_cont x (hball_all (Metric.mem_ball.1 hx)).1
    have hws_ne : ∀ n, (K (ws n)).Nonempty := fun n ↦
      ⟨zAt t₁ (ws n), (hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.1⟩
    have hξs_K : ξs ∈ K x := ⟨fun i ↦
      tendsto_nhds_unique (((hA_x i).tendsto.comp hws_tend).inner hξs_lim)
        (((hb_x i).tendsto.comp hws_tend).congr fun n ↦ ((hP_spec _ (hws_ne n)).1.1 i).symm),
      fun j ↦ le_of_tendsto_of_tendsto (((hC_x j).tendsto.comp hws_tend).inner hξs_lim)
        ((hd_x j).tendsto.comp hws_tend)
        (Eventually.of_forall fun n ↦ (hP_spec _ (hws_ne n)).1.2 j)⟩
    let W : X → κEq ⊕ I.val → EuclideanSpace ℝ ι :=
        fun z ↦ Sum.elim (A z) (fun j : I.val ↦ C z j.val)
    let rhs : X → κEq ⊕ I.val → ℝ := fun z ↦ Sum.elim (b z) (fun j : I.val ↦ d z j.val)
    let G : X → Matrix (κEq ⊕ I.val) (κEq ⊕ I.val) ℝ := fun z ↦ Matrix.of fun p q ↦ ⟪W z p, W z q⟫_ℝ
    have hW_x : ∀ k, ContinuousAt (fun z ↦ W z k) x := fun k ↦ by
      cases k with | inl i => exact hA_x i | inr j => exact hC_x j.val
    have hrhs_x : ∀ k, ContinuousAt (fun z ↦ rhs z k) x := fun k ↦ by
      cases k with | inl i => exact hb_x i | inr j => exact hd_x j.val
    have hG_x : ContinuousAt G x :=
      continuousAt_pi.2 fun p ↦ continuousAt_pi.2 fun q ↦ (hW_x p).inner (hW_x q)
    have hli_x : LinearIndependent ℝ (W x) :=
      (hSI I x ((hball_all (Metric.mem_ball.1 hx)).2.2.2.2.2 I)
        x ((hball_all (Metric.mem_ball.1 hx)).2.2.2.2.2 I)).1
    have hGinv_x := continuousAt_matrix_inv_crcq hG_x (isUnit_iff_ne_zero.1
      ((G x).isUnit_iff_isUnit_det.1 (gram_matrix_posDef_of_linearIndependent (W x) hli_x).isUnit))
    let αFun : X → κEq ⊕ I.val → ℝ := fun z ↦ (G z)⁻¹ *ᵥ (fun a ↦ ⟪W z a, v z⟫_ℝ - rhs z a)
    have hα_x : ∀ k, ContinuousAt (fun z ↦ αFun z k) x := fun k ↦ tendsto_finsetSum _ fun a _ ↦
      ((continuous_apply a).continuousAt.comp
        ((continuous_apply k).continuousAt.comp hGinv_x)).mul (((hW_x a).inner hv_x).sub (hrhs_x a))
    have hα_spec : ∀ n, (∀ j : I.val, 0 ≤ αFun (ws n) (Sum.inr j)) ∧
        P (ws n) - v (ws n) + ∑ k, αFun (ws n) k • W (ws n) k = 0 ∧
        ∀ k, ⟪W (ws n) k, P (ws n)⟫_ℝ = rhs (ws n) k := fun n ↦ by
      obtain ⟨αn, hnn, hst, hact⟩ := (hws_cell n).2
      have hli_n := (hSI I (ws n) ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.2 I)
        (ws n) ((hball_all (Metric.mem_ball.1 (hws_cell n).1)).2.2.2.2.2 I)).1
      have hα_eq : αn = αFun (ws n) := (eq_affine_saddle_formula (W (ws n)) hli_n (v (ws n))
        (P (ws n)) (rhs (ws n)) αn hst hact).1
      rw [← hα_eq]; exact ⟨hnn, hst, hact⟩
    have hα_nn : ∀ j : I.val, 0 ≤ αFun x (Sum.inr j) := fun j ↦
      ge_of_tendsto ((hα_x (Sum.inr j)).tendsto.comp hws_tend)
        (Eventually.of_forall fun n ↦ (hα_spec n).1 j)
    have hstat_lim : ξs - v x + ∑ k, αFun x k • W x k = 0 :=
      tendsto_nhds_unique ((hξs_lim.sub (hv_x.tendsto.comp hws_tend)).add
        (tendsto_finsetSum _ fun k _ ↦ ((hα_x k).tendsto.comp hws_tend).smul
          ((hW_x k).tendsto.comp hws_tend)))
        (tendsto_const_nhds.congr fun n ↦ ((hα_spec n).2.1).symm)
    have hact_lim : ∀ k, ⟪W x k, ξs⟫_ℝ = rhs x k := fun k ↦
      tendsto_nhds_unique (((hW_x k).tendsto.comp hws_tend).inner hξs_lim)
        (((hrhs_x k).tendsto.comp hws_tend).congr fun n ↦ ((hα_spec n).2.2 k).symm)
    have hξs_proj : ∀ ξ ∈ K x, ⟪v x - ξs, ξ - ξs⟫_ℝ ≤ 0 := fun ξ hξ ↦ by
      have hv_sub : v x - ξs = ∑ k : κEq ⊕ I.val, αFun x k • W x k :=
        eq_of_sub_eq_zero (by have h0 := congr_arg Neg.neg hstat_lim; abel_nf at h0 ⊢; exact h0)
      rw [hv_sub, sum_inner, Fintype.sum_sum_type]
      have h1 : ∑ i : κEq, ⟪αFun x (Sum.inl i) • W x (Sum.inl i), ξ - ξs⟫_ℝ = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [real_inner_smul_left, inner_sub_right]
          have ha : ⟪A x i, ξs⟫_ℝ = b x i := hact_lim (Sum.inl i)
          change αFun x (Sum.inl i) * (⟪A x i, ξ⟫_ℝ - ⟪A x i, ξs⟫_ℝ) = 0
          rw [hξ.1 i, ha, sub_self, mul_zero]
      have h2 : ∑ j : I.val, ⟪αFun x (Sum.inr j) • W x (Sum.inr j), ξ - ξs⟫_ℝ ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ by
          rw [real_inner_smul_left, inner_sub_right]
          have hc : ⟪C x j.val, ξs⟫_ℝ = d x j.val := hact_lim (Sum.inr j)
          change αFun x (Sum.inr j) * (⟪C x j.val, ξ⟫_ℝ - ⟪C x j.val, ξs⟫_ℝ) ≤ 0
          exact mul_nonpos_of_nonneg_of_nonpos (hα_nn j) (by linarith [hξ.2 j.val])
      linarith
    have hne_x : (K x).Nonempty := ⟨zAt t₁ x, (hball_all (Metric.mem_ball.1 hx)).2.1⟩
    have hξs_eq : ξs = P x := by
      dsimp only [P]; rw [dite_eq_left hne_x]
      exact (GameTheory.eq_hilbertProjection_iff hne_x (hK_closed x).isComplete (hK_conv x)).2
        ⟨hξs_K, hξs_proj⟩
    have hfar_lim : ε ≤ dist ξs (P x) :=
      ge_of_tendsto ((continuous_id.dist continuous_const).tendsto _ |>.comp hξs_lim)
        (Eventually.of_forall fun n ↦ hys_far (φ n + N₀))
    rw [hξs_eq, dist_self] at hfar_lim; linarith
  refine ⟨r, hr_pos, L, hL_nn, P, hP_x₀, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hne : (K x).Nonempty := ⟨zAt t₁ x, (hball_all (Metric.mem_ball.1 hx)).2.1⟩
    exact ⟨(hP_spec x hne).1, fun ξ h1 h2 ↦ (hP_spec x hne).2 ξ ⟨h1, h2⟩⟩
  · let γ : ℝ → X := fun t ↦ x + t • (y - x)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball x₀ r := fun t ht ↦ by
      have hconv : γ t = (1 - t) • x + t • y := by
        dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [hconv]; exact convex_ball x₀ r hx hy (sub_nonneg.2 ht.2) ht.1 (by ring)
    have hf_cont : ContinuousOn (P ∘ γ) (Set.Icc (0 : ℝ) 1) :=
      hP_cont_ball.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hγ_mem
    let S : IndepSubsets → Set ℝ := fun I ↦ Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Cell I
    have hS_cov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ I : IndepSubsets, S I := fun t ht ↦ by
      obtain ⟨I, hI⟩ := hcover (γ t) (hγ_mem t ht); exact Set.mem_iUnion.2 ⟨I, ht, hI⟩
    have hS_lip : ∀ I : IndepSubsets, ∀ s ∈ S I, ∀ t ∈ S I,
        ‖(P ∘ γ) t - (P ∘ γ) s‖ ≤ (L * ‖y - x‖) * |t - s| := fun I s hs t ht ↦ by
      have h1 := hCell_lip I (γ t) ht.2 (γ s) hs.2
      have hdiff : γ t - γ s = (t - s) • (y - x) := by dsimp only [γ]; rw [sub_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs] at h1
      calc ‖P (γ t) - P (γ s)‖ ≤ L * (|t - s| * ‖y - x‖) := h1
        _ = (L * ‖y - x‖) * |t - s| := by ring
    have hres := norm_sub_le_of_finite_lipschitz_cover hf_cont S hS_cov hS_lip
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ]
    change ‖P (γ 1) - P (γ 0)‖ ≤ L * ‖y - x‖ at hres
    rw [hγ1, hγ0, norm_sub_rev (P y) (P x), norm_sub_rev y x] at hres; exact hres

end ParametricProjection

/-! ### 4. Concrete CRCQ and RCRCQ Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section CRCQWitnesses

/-- Positive witness separating CRCQ from LICQ on `EuclideanSpace ℝ (Fin 2)`: two linear
constraints `y 0 ≥ 0` and `2 * y 0 ≥ 0` have constant derivatives everywhere (so CRCQ holds
globally at `0`) while failing LICQ. -/
theorem exists_hasConstantRank_not_hasLICQ_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧ NonlinearProgram.HasConstantRank P x ∧ ¬ P.HasLICQ x := by
  let proj0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 0) (Fin 2) :=
    ⟨fun y ↦ y 0, fun i ↦ Fin.elim0 i, fun j y ↦ if j = 0 then y 0 else 2 * y 0⟩
  have hfeas : P.IsFeasible 0 := ⟨fun i ↦ Fin.elim0 i, fun j ↦ by fin_cases j <;> simp [P]⟩
  have hderiv : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      fderiv ℝ (P.ineqCon j) y = if j = 0 then proj0 else (2 : ℝ) • proj0 := fun j y ↦ by
    fin_cases j
    · exact proj0.hasFDerivAt.fderiv
    · exact (proj0.hasFDerivAt.const_mul (2 : ℝ)).fderiv
  have hcrcq : NonlinearProgram.HasConstantRank P 0 := by
    refine ⟨Set.univ, Filter.univ_mem, fun K I _ y _ ↦ ?_⟩
    have hfun : Sum.elim (fun i : K ↦ fderiv ℝ (P.eqCon i.val) y)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) y) =
        Sum.elim (fun i : K ↦ fderiv ℝ (P.eqCon i.val) 0)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) 0) := by
      funext k
      cases k with
      | inl i => exact Fin.elim0 i.val
      | inr j => simp only [Sum.elim_inr, hderiv]
    rw [hfun]
  have hnotlicq : ¬ P.HasLICQ 0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero 0]; intro hall
    have hsum : (∑ i : Fin 0, (Fin.elim0 i : ℝ) • fderiv ℝ (P.eqCon i) 0) +
        (∑ j : Fin 2, (if j = 0 then (2 : ℝ) else -1) • fderiv ℝ (P.ineqCon j) 0) = 0 := by
      ext v; simp [Fin.sum_univ_two, hderiv]
    have ⟨_, hlam⟩ := hall Fin.elim0 (fun j ↦ if j = 0 then (2 : ℝ) else -1)
      (fun j hj ↦ by fin_cases j <;> simp [P] at hj) hsum
    have h0 := congr_fun hlam 0; norm_num at h0
  exact ⟨P, 0, hfeas, hcrcq, hnotlicq⟩

/-- Separation witness showing that RCRCQ is strictly weaker than CRCQ on
`EuclideanSpace ℝ (Fin 2)`: the equality constraints `y 0 = 0` and `(y 0) ^ 2 = 0` satisfy
`HasRelaxedConstantRank` globally at `0` (as their full derivative span equals `span {proj 0}`
everywhere), while `HasConstantRank` fails for the subset `K = {1}` because the derivative of
`(y 0) ^ 2` vanishes at `0` yet is nonzero arbitrarily close to `0`. -/
theorem exists_hasRelaxedConstantRank_not_hasConstantRank_fin2 :
    ∃ (P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 2) (Fin 0))
      (x : EuclideanSpace ℝ (Fin 2)),
      P.IsFeasible x ∧
      NonlinearProgram.HasRelaxedConstantRank P x ∧
      ¬ NonlinearProgram.HasConstantRank P x := by
  let proj0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) (Fin 2) (Fin 0) :=
    ⟨fun y ↦ y 0, fun i y ↦ if i = 0 then y 0 else y 0 ^ 2, fun j ↦ Fin.elim0 j⟩
  have hfeas : P.IsFeasible 0 :=
    ⟨fun i ↦ by fin_cases i <;> simp [P], fun j ↦ Fin.elim0 j⟩
  have hderiv0 : ∀ y : EuclideanSpace ℝ (Fin 2), fderiv ℝ (P.eqCon 0) y = proj0 := fun _ ↦
    proj0.hasFDerivAt.fderiv
  have hderiv1 : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (P.eqCon 1) y = (2 * y 0) • proj0 := fun y ↦ by
    have hfun : P.eqCon 1 = fun z : EuclideanSpace ℝ (Fin 2) ↦ proj0 z * proj0 z := by
      ext z; simp [P, proj0, sq]
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ proj0 z * proj0 z)
        (proj0 y • proj0 + proj0 y • proj0) y :=
      (proj0.hasFDerivAt (x := y)).mul (proj0.hasFDerivAt (x := y))
    rw [hfun, hsq.fderiv]
    simp [proj0, two_mul, add_smul]
  have hrcrcq : NonlinearProgram.HasRelaxedConstantRank P 0 := by
    refine ⟨Set.univ, Filter.univ_mem, fun I _ y _ ↦ ?_⟩
    have hspan : ∀ z : EuclideanSpace ℝ (Fin 2),
        Submodule.span ℝ (Set.range (Sum.elim
          (fun i : Fin 2 ↦ fderiv ℝ (P.eqCon i) z)
          (fun j : I ↦ fderiv ℝ (P.ineqCon j.val) z))) = Submodule.span ℝ {proj0} := fun z ↦ by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro w ⟨i | j, rfl⟩
        · fin_cases i
          · change fderiv ℝ (P.eqCon 0) z ∈ Submodule.span ℝ {proj0}
            rw [hderiv0]
            exact Submodule.subset_span (Set.mem_singleton proj0)
          · change fderiv ℝ (P.eqCon 1) z ∈ Submodule.span ℝ {proj0}
            rw [hderiv1]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton proj0))
        · exact Fin.elim0 j.val
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        refine Submodule.subset_span ⟨Sum.inl 0, ?_⟩
        simp [hderiv0]
    rw [hspan y, hspan 0]
  have hnotcrcq : ¬ NonlinearProgram.HasConstantRank P 0 := by
    rintro ⟨U, hU, hrank⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := (r / 2) • e0
    have hy_ball : y ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right]
      have he0 : ‖e0‖ = 1 := by simp [e0]
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
      linarith
    have hrank_eq := hrank ({1} : Set (Fin 2)) (∅ : Set (Fin 0)) (Set.empty_subset _) y
      (hr_sub hy_ball)
    have hrange0 : Set.range (Sum.elim
        (fun i : ({1} : Set (Fin 2)) ↦ fderiv ℝ (P.eqCon i.val) 0)
        (fun j : (∅ : Set (Fin 0)) ↦ fderiv ℝ (P.ineqCon j.val) 0)) = {0} := by
      ext w; constructor
      · rintro ⟨⟨i, hi⟩ | j, rfl⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi
          simp [hderiv1]
        · exact Fin.elim0 j.val
      · intro hw; rw [Set.mem_singleton_iff] at hw; subst hw
        refine ⟨Sum.inl ⟨1, rfl⟩, ?_⟩
        simp [hderiv1]
    have hrange_y : Set.range (Sum.elim
        (fun i : ({1} : Set (Fin 2)) ↦ fderiv ℝ (P.eqCon i.val) y)
        (fun j : (∅ : Set (Fin 0)) ↦ fderiv ℝ (P.ineqCon j.val) y)) =
        {fderiv ℝ (P.eqCon 1) y} := by
      ext w; constructor
      · rintro ⟨⟨i, hi⟩ | j, rfl⟩
        · rw [Set.mem_singleton_iff] at hi; subst hi; rfl
        · exact Fin.elim0 j.val
      · intro hw; rw [Set.mem_singleton_iff] at hw; subst hw
        exact ⟨Sum.inl ⟨1, rfl⟩, rfl⟩
    have hy0 : y 0 = r / 2 := by simp [y, e0]
    have hw_ne : fderiv ℝ (P.eqCon 1) y ≠ 0 := by
      intro h0
      have heval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L e0) h0
      rw [hderiv1] at heval
      change (2 * y 0) * proj0 e0 = 0 at heval
      have hpe0 : proj0 e0 = 1 := by simp [proj0, e0]
      rw [hy0, hpe0, mul_one] at heval
      linarith
    rw [hrange_y, hrange0, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot,
      finrank_span_singleton hw_ne] at hrank_eq
    omega
  exact ⟨P, 0, hfeas, hrcrcq, hnotcrcq⟩

end CRCQWitnesses

end PaperLib.Optimization
