/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Powerset
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Canonical Orthogonal Eigenbases and Eigenspace Classifications

Explicit orthogonal/orthonormal eigenbases, eigenvector equations, exact eigenspace
characterizations, `finrank` formulas, and `charpoly` roots for three finite simple graph families:
1. **Cycle graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`)**;
2. **Hypercube graphs `SimpleGraph.hypercubeGraph d` (`Fin d → Bool`)**;
3. **Cocktail party graphs `SimpleGraph.cocktailPartyGraph d` (`Fin d × Bool`)**.

## Main declarations

- **Cycle graphs**: `isRegularOfDegree_cycleGraph`, `adjMatrix_mulVec_cycleGraph_apply`,
  `cycleCosVec`, `cycleSinVec`, `cycleAltVec`, `cycleFourierFreq`, `cycleFourierVec`,
  `cycleFourierBasis`, `adjMatrix_mulVec_cycleCosVec`, `adjMatrix_mulVec_cycleSinVec`,
  `adjMatrix_mulVec_cycleAltVec`, `dotProduct_cycleFourierVec`, `linearIndependent_cycleFourierVec`,
  `span_cycleFourierVec_eq_top`, `adjEuclideanEigenspace_cycleGraph_eq_span`,
  `mem_adjEuclideanEigenspace_cycleGraph_iff`, `finrank_adjEuclideanEigenspace_cycleGraph`,
  `finrank_adjEuclideanEigenspace_cycleGraph_two`,
  `finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even`,
  `adjEuclideanEigenspace_cycleGraph_neg_two_of_odd`,
  `finrank_adjEuclideanEigenspace_cycleGraph_cos`, `adjEuclideanEigenspace_cycleGraph_eq_bot`,
  `mem_roots_charpoly_cycleGraph_iff`.
- **Hypercube graphs**: `boolDot`, `hammingWeightBool`, `walshVec`, `walshBasis`,
  `adjMatrix_mulVec_walshVec`, `dotProduct_walshVec`, `linearIndependent_walshVec`,
  `span_walshVec_eq_top`, `adjEuclideanEigenspace_hypercubeGraph_eq_span`,
  `mem_adjEuclideanEigenspace_hypercubeGraph_iff`,
  `finrank_adjEuclideanEigenspace_hypercubeGraph_slice`,
  `adjEuclideanEigenspace_hypercubeGraph_eq_bot`, `mem_roots_charpoly_hypercubeGraph_iff`.
- **Cocktail party graphs**: `cocktailPartyGraph`, `isRegularOfDegree_cocktailPartyGraph`,
  `connected_cocktailPartyGraph`, `cocktailTopVec`, `cocktailNegTwoVec`, `cocktailZeroVec`,
  `cocktailPartyEigenvalue`, `cocktailPartyEigenbasis`,
  `adjEuclideanEigenspace_cocktailPartyGraph_top`,
  `mem_adjEuclideanEigenspace_cocktailPartyGraph_neg_two_iff`,
  `mem_adjEuclideanEigenspace_cocktailPartyGraph_zero_iff`,
  `adjEuclideanEigenspace_cocktailPartyGraph_neg_two_eq_span`,
  `adjEuclideanEigenspace_cocktailPartyGraph_zero_eq_span`,
  `adjEuclideanEigenspace_cocktailPartyGraph_eq_bot`,
  `finrank_adjEuclideanEigenspace_cocktailPartyGraph_*`,
  `mem_roots_charpoly_cocktailPartyGraph_iff`, plus `[Nontrivial]` witnesses on `C₃`, `Q₂`,
  `CP(2)`, and `CP(3)`.

## References

* Takashi Komatsu, Norio Konno, Iwao Sato, *A Characteristic Polynomial for The Transition
  Probability Matrix of A Correlated Random Walk on A Graph*, arXiv:2012.09619 (2020) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Finset Function
open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### Shared Orthonormal-Eigenbasis Helpers -/

private lemma adjMatrix_mulVec_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V → ℝ) (v : V) :
    (G.adjMatrix ℝ *ᵥ u) v = ∑ w ∈ G.neighborFinset v, u w := by
  classical
  rw [Matrix.mulVec, dotProduct]
  simp_rw [adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext w; simp [mem_neighborFinset]) fun _ _ ↦ rfl

private lemma adjMatrix_mulVec_smul_euclidean {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c θ : ℝ) (x : EuclideanSpace ℝ V)
    (h : G.adjMatrix ℝ *ᵥ ⇑x = θ • ⇑x) :
    G.adjMatrix ℝ *ᵥ ⇑(c • x) = θ • ⇑(c • x) := by
  change G.adjMatrix ℝ *ᵥ (c • ⇑x) = θ • (c • ⇑x)
  rw [Matrix.mulVec_smul, h, smul_comm]

private lemma eigenspace_eq_span_of_orthonormalBasis {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (θ : ℝ) :
    G.adjEuclideanEigenspace θ =
      Submodule.span ℝ {x : EuclideanSpace ℝ V | ∃ i : ι, μ i = θ ∧ b i = x} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hAx : Matrix.toEuclideanLin (G.adjMatrix ℝ) x = θ • x := by
      ext v; simpa [Matrix.toLpLin_apply] using
        congrFun ((G.mem_adjEuclideanEigenspace_iff θ x).mp hx) v
    have hcoeff : ∀ i : ι, μ i ≠ θ → b.repr x i = 0 := fun i hne ↦ by
      have h1 : inner ℝ (b i) (Matrix.toEuclideanLin (G.adjMatrix ℝ) x) =
          μ i * b.repr x i := by
        rw [b.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
        rw [dotProduct_comm, ← (G.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, heig i,
          dotProduct_smul, smul_eq_mul, mul_comm (μ i), dotProduct_comm]
      have h2 : inner ℝ (b i) (θ • x) = θ * b.repr x i := by
        rw [inner_smul_right, b.repr_apply_apply]
      rw [hAx, h2] at h1; by_contra h0; exact hne (mul_right_cancel₀ h0 h1.symm)
    rw [← b.sum_repr' x]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : μ i = θ
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [← b.repr_apply_apply, hcoeff i hi, zero_smul]; exact Submodule.zero_mem _
  · rintro x ⟨i, hi, rfl⟩
    exact (G.mem_adjEuclideanEigenspace_iff θ (b i)).mpr (hi ▸ heig i)

private lemma finrank_eigenspace_eq_card_of_orthonormalBasis {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (θ : ℝ) :
    Module.finrank ℝ (G.adjEuclideanEigenspace θ) =
      #(Finset.univ.filter fun i : ι ↦ μ i = θ) := by
  classical
  rw [eigenspace_eq_span_of_orthonormalBasis G b μ heig θ]
  let v : {i : ι // μ i = θ} → EuclideanSpace ℝ V := fun s ↦ b s.val
  have hrange : Set.range v = {x : EuclideanSpace ℝ V | ∃ i : ι, μ i = θ ∧ b i = x} := by
    ext x; simp [v]
  have hv_ortho : Orthonormal ℝ v := b.orthonormal.comp (f := Subtype.val) Subtype.coe_injective
  rw [← hrange, finrank_span_eq_card hv_ortho.linearIndependent, Fintype.card_subtype]

private lemma finrank_eigenspace_eq_card_of_inj {V ι κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Fintype κ] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (θ : ℝ)
    (f : κ → ι) (hf : Function.Injective f) (hiff : ∀ i, μ i = θ ↔ ∃ k, i = f k) :
    Module.finrank ℝ (G.adjEuclideanEigenspace θ) = Fintype.card κ := by
  classical
  rw [finrank_eigenspace_eq_card_of_orthonormalBasis G b μ heig θ]
  have hfilter : (Finset.univ.filter fun i : ι ↦ μ i = θ) = Finset.image f Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hiff, eq_comm]
  rw [hfilter, Finset.card_image_of_injective _ hf, Finset.card_univ]

private lemma span_scaled_subset_eq_span {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ι → E) (c : ι → ℝ) (hc : ∀ i, c i ≠ 0)
    (P : ι → Prop) : Submodule.span ℝ {x : E | ∃ i : ι, P i ∧ c i • v i = x} =
      Submodule.span ℝ {x : E | ∃ i : ι, P i ∧ v i = x} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x ⟨i, hi, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro x ⟨i, hi, rfl⟩
    rw [show v i = (c i)⁻¹ • (c i • v i) by
      rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

private lemma eigenspace_eq_span_range_of_orthonormalBasis {V ι κ : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (heig : ∀ i : ι, G.adjMatrix ℝ *ᵥ ⇑(b i) = μ i • ⇑(b i)) (θ : ℝ)
    (f : κ → ι) (v : κ → EuclideanSpace ℝ V) (c : κ → ℝ) (hc : ∀ k, c k ≠ 0)
    (hb : ∀ k, b (f k) = c k • v k) (hiff : ∀ i, μ i = θ ↔ ∃ k, i = f k) :
    G.adjEuclideanEigenspace θ = Submodule.span ℝ (Set.range v) := by
  rw [eigenspace_eq_span_of_orthonormalBasis G b μ heig θ,
    show {x : EuclideanSpace ℝ V | ∃ i : ι, μ i = θ ∧ b i = x} =
      {x : EuclideanSpace ℝ V | ∃ k : κ, True ∧ c k • v k = x} by
      ext x; simp only [Set.mem_ofPred_eq, true_and, hiff]
      exact ⟨fun ⟨_, ⟨k, rfl⟩, hx⟩ ↦ ⟨k, (hb k).symm.trans hx⟩,
        fun ⟨k, hx⟩ ↦ ⟨f k, ⟨k, rfl⟩, (hb k).trans hx⟩⟩,
    span_scaled_subset_eq_span v c hc (fun _ ↦ True)]
  congr 1; ext x; simp

private lemma linearIndependent_of_scaled_orthonormalBasis {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (v : ι → E) (c : ι → ℝ)
    (hc : ∀ i, c i ≠ 0) (hb : ∀ i, b i = c i • v i) : LinearIndependent ℝ v := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have hsum' : ∑ j ∈ s, (g j * (c j)⁻¹) • b j = 0 := by
    rw [← hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb j, smul_smul, mul_assoc, inv_mul_cancel₀ (hc j), mul_one]
  exact mul_right_cancel₀ (inv_ne_zero (hc i))
    (by simpa using (linearIndependent_iff'.mp b.orthonormal.linearIndependent s _ hsum') i hi)

private lemma span_of_scaled_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (b : OrthonormalBasis ι ℝ E) (v : ι → E)
    (c : ι → ℝ) (hb : ∀ i, b i = c i • v i) : Submodule.span ℝ (Set.range v) = ⊤ := by
  rw [eq_top_iff, ← b.toBasis.span_eq]; refine Submodule.span_le.mpr ?_; rintro x ⟨i, rfl⟩
  rw [OrthonormalBasis.coe_toBasis, hb i]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma span_fun_eq_top_of_toLp {V ι : Type*}
    (v : ι → EuclideanSpace ℝ V) (hspan : Submodule.span ℝ (Set.range v) = ⊤) :
    Submodule.span ℝ (Set.range fun i : ι ↦ ⇑(v i)) = ⊤ := by
  rw [eq_top_iff]; intro f _
  have hmem : WithLp.toLp 2 f ∈ Submodule.span ℝ (Set.range v) := by rw [hspan]; trivial
  have hmap := Submodule.mem_map_of_mem
    (f := (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap) hmem
  rw [Submodule.map_span, ← Set.range_comp] at hmap; simpa [Function.comp_def] using hmap

private lemma mem_roots_charpoly_of_pos_finrank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {θ : ℝ}
    (hpos : 0 < Module.finrank ℝ (G.adjEuclideanEigenspace θ)) :
    θ ∈ (G.adjMatrix ℝ).charpoly.roots.toFinset := by
  by_contra hnot
  have hbot := (G.adjEuclideanEigenspace_eq_bot_iff θ).mpr hnot
  rw [hbot, finrank_bot] at hpos; exact hpos.ne' rfl

/-! ### 1. Cycle Graphs `SimpleGraph.cycleGraph n` (`3 ≤ n`) -/

section CycleGraphSpectra

/-- Action of `(cycleGraph n).adjMatrix ℝ` on `u : Fin n → ℝ` for `3 ≤ n`. -/
theorem adjMatrix_mulVec_cycleGraph_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n → ℝ)
    (v : Fin n) : ((cycleGraph n).adjMatrix ℝ *ᵥ u) v = u (v - 1) + u (v + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [adjMatrix_mulVec_eq_sum_neighborFinset, cycleGraph_neighborFinset, Finset.sum_pair (by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc v, left_eq_add]; exact ne_of_beq_false rfl)]

/-- The real cosine Fourier vector `v ↦ cos (2π j v / n)` on `Fin n`. -/
noncomputable def cycleCosVec (n j : ℕ) (v : Fin n) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ))

/-- Definitional expansion of `SimpleGraph.cycleCosVec`. -/
theorem cycleCosVec_def (n j : ℕ) : cycleCosVec n j =
    fun v : Fin n ↦ Real.cos (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) := rfl

/-- Evaluation of `SimpleGraph.cycleCosVec` at a vertex `v : Fin n`. -/
@[simp, grind =] theorem cycleCosVec_apply (n j : ℕ) (v : Fin n) :
    cycleCosVec n j v = Real.cos (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) := rfl

/-- At frequency `j = 0`, `SimpleGraph.cycleCosVec n 0` is the constant all-ones vector. -/
theorem cycleCosVec_zero (n : ℕ) (v : Fin n) : cycleCosVec n 0 v = 1 := by simp

/-- The real sine Fourier vector `v ↦ sin (2π j v / n)` on `Fin n`. -/
noncomputable def cycleSinVec (n j : ℕ) (v : Fin n) : ℝ :=
  Real.sin (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ))

/-- Definitional expansion of `SimpleGraph.cycleSinVec`. -/
theorem cycleSinVec_def (n j : ℕ) : cycleSinVec n j =
    fun v : Fin n ↦ Real.sin (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) := rfl

/-- Evaluation of `SimpleGraph.cycleSinVec` at a vertex `v : Fin n`. -/
@[simp, grind =] theorem cycleSinVec_apply (n j : ℕ) (v : Fin n) :
    cycleSinVec n j v = Real.sin (2 * Real.pi * (j : ℝ) * (v.val : ℝ) / (n : ℝ)) := rfl

/-- At frequency `j = 0`, `SimpleGraph.cycleSinVec n 0` vanishes identically. -/
theorem cycleSinVec_zero (n : ℕ) (v : Fin n) : cycleSinVec n 0 v = 0 := by simp

/-- The alternating vector `v ↦ (-1) ^ v.val` on `Fin n`. -/
def cycleAltVec (n : ℕ) (v : Fin n) : ℝ := (-1 : ℝ) ^ (v : ℕ)

/-- Definitional expansion of `SimpleGraph.cycleAltVec`. -/
theorem cycleAltVec_def (n : ℕ) : cycleAltVec n = fun v : Fin n ↦ (-1 : ℝ) ^ (v : ℕ) := rfl

/-- Evaluation of `SimpleGraph.cycleAltVec` at a vertex `v : Fin n`. -/
@[simp, grind =] theorem cycleAltVec_apply (n : ℕ) (v : Fin n) :
    cycleAltVec n v = (-1 : ℝ) ^ (v : ℕ) := rfl

/-- For even `n > 0`, `SimpleGraph.cycleCosVec n (n / 2)` equals `SimpleGraph.cycleAltVec n`. -/
theorem cycleCosVec_half_eq_cycleAltVec {n : ℕ} (hn : 0 < n) (heven : Even n) :
    cycleCosVec n (n / 2) = cycleAltVec n := by
  ext v; obtain ⟨k, hk⟩ := heven; have h2k : n = 2 * k := by omega
  subst h2k; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * ((2 * k / 2 : ℕ) : ℝ) * (v.val : ℝ) / ((2 * k : ℕ) : ℝ) =
      (v.val : ℝ) * Real.pi := by rw [show 2 * k / 2 = k by omega]; push_cast; field_simp [hk_ne]
  rw [cycleCosVec_apply, harg, Real.cos_nat_mul_pi, cycleAltVec_apply]

private lemma cos_sin_fin_shift {m₀ : ℕ} (j : ℕ) (x : Fin (m₀ + 3)) :
    let m : ℝ := ((m₀ + 3 : ℕ) : ℝ); let α : ℝ := 2 * Real.pi * (j : ℝ) / m
    Real.cos (α * ((x - 1 : Fin (m₀ + 3)).val : ℝ)) = Real.cos (α * (x.val : ℝ) - α) ∧
    Real.cos (α * ((x + 1 : Fin (m₀ + 3)).val : ℝ)) = Real.cos (α * (x.val : ℝ) + α) ∧
    Real.sin (α * ((x - 1 : Fin (m₀ + 3)).val : ℝ)) = Real.sin (α * (x.val : ℝ) - α) ∧
    Real.sin (α * ((x + 1 : Fin (m₀ + 3)).val : ℝ)) = Real.sin (α * (x.val : ℝ) + α) := by
  intro m α; have hm_ne : m ≠ 0 := by dsimp [m]; positivity
  have h1 : (1 : Fin (m₀ + 3)).val = 1 := by simp
  have hxlt := x.isLt
  have hαm : α * m = (j : ℝ) * (2 * Real.pi) := by dsimp [α]; field_simp [hm_ne]
  have hsub_arg : α * ((x - 1 : Fin (m₀ + 3)).val : ℝ) = (α * (x.val : ℝ) - α) +
      ((if x.val = 0 then (j : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Fin.val_sub, h1]; by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte, add_zero, show m₀ + 3 - 1 = m₀ + 2 by omega,
        Nat.mod_eq_of_lt (by omega : m₀ + 2 < m₀ + 3)]
      dsimp [m] at hαm ⊢; push_cast at hαm ⊢; rw [← hαm]; ring
    · rw [show m₀ + 3 - 1 + x.val = (x.val - 1) + (m₀ + 3) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      simp [hx0, mul_sub]
  have hadd_arg : α * ((x + 1 : Fin (m₀ + 3)).val : ℝ) = (α * (x.val : ℝ) + α) +
      ((if x.val = m₀ + 2 then -(j : ℤ) else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Fin.val_add, h1]; by_cases hxl : x.val = m₀ + 2
    · simp only [hxl, ↓reduceIte, show (m₀ + 2 + 1) % (m₀ + 3) = 0 by simp, Nat.cast_zero,
        mul_zero, Int.cast_neg, Int.cast_natCast, neg_mul]
      dsimp [m] at hαm ⊢; push_cast at hαm ⊢; rw [← hαm]; ring
    · rw [Nat.mod_eq_of_lt (by omega)]; simp [hxl, mul_add]
  simp only [hsub_arg, hadd_arg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, and_self]

/-- Eigenvector equation for `SimpleGraph.cycleCosVec` on `cycleGraph n` (`3 ≤ n`). -/
theorem adjMatrix_mulVec_cycleCosVec {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (cycleGraph n).adjMatrix ℝ *ᵥ cycleCosVec n j =
      (2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) • cycleCosVec n j := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 3 := ⟨n - 3, by omega⟩
  ext v; rw [adjMatrix_mulVec_cycleGraph_apply hn, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hc_sub, hc_add, -, -⟩ := cos_sin_fin_shift j v
  simp only [cycleCosVec_apply, ← div_mul_eq_mul_div (2 * Real.pi * (j : ℝ))]
  rw [hc_sub, hc_add, Real.cos_sub, Real.cos_add]; ring

/-- Eigenvector equation for `SimpleGraph.cycleSinVec` on `cycleGraph n` (`3 ≤ n`). -/
theorem adjMatrix_mulVec_cycleSinVec {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    (cycleGraph n).adjMatrix ℝ *ᵥ cycleSinVec n j =
      (2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) • cycleSinVec n j := by
  obtain ⟨m₀, rfl⟩ : ∃ m₀, n = m₀ + 3 := ⟨n - 3, by omega⟩
  ext v; rw [adjMatrix_mulVec_cycleGraph_apply hn, Pi.smul_apply, smul_eq_mul]
  obtain ⟨-, -, hs_sub, hs_add⟩ := cos_sin_fin_shift j v
  simp only [cycleSinVec_apply, ← div_mul_eq_mul_div (2 * Real.pi * (j : ℝ))]
  rw [hs_sub, hs_add, Real.sin_sub, Real.sin_add]; ring

/-- Eigenvector equation for `SimpleGraph.cycleAltVec` (`Even n`, `3 ≤ n`). -/
theorem adjMatrix_mulVec_cycleAltVec {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    (cycleGraph n).adjMatrix ℝ *ᵥ cycleAltVec n = (-2 : ℝ) • cycleAltVec n := by
  have hcos := adjMatrix_mulVec_cycleCosVec hn (n / 2)
  rw [cycleCosVec_half_eq_cycleAltVec (by omega) heven] at hcos
  obtain ⟨k, hk⟩ := heven; have h2k : n = 2 * k := by omega
  subst h2k; have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * Real.pi * ((2 * k / 2 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = Real.pi by
    rw [show 2 * k / 2 = k by omega]; push_cast; field_simp [hk_ne], Real.cos_pi] at hcos
  simpa [mul_neg_one] using hcos

private lemma sum_cos_sin_root_of_unity {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (∑ x ∈ Finset.range m, Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) =
      if (m : ℤ) ∣ r then (m : ℝ) else 0) ∧
    (∑ x ∈ Finset.range m, Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) = 0) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  by_cases hdvd : (m : ℤ) ∣ r
  · obtain ⟨q, rfl⟩ := hdvd
    have harg : ∀ x : ℕ, 2 * Real.pi * (((m : ℤ) * q : ℤ) : ℝ) * (x : ℝ) / (m : ℝ) =
        ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := fun x ↦ by push_cast; field_simp [hm_ne]
    simp only [dvd_mul_right, ↓reduceIte]; refine ⟨?_, Finset.sum_eq_zero fun x _ ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun x _ ↦ by rw [harg x, Real.cos_int_mul_two_pi]]; simp
    · rw [harg x, show ((q * (x : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
        ((2 * (q * (x : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
  · simp only [hdvd, ↓reduceIte]; set θ : ℝ := 2 * Real.pi * (r : ℝ) / (m : ℝ)
    let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      rw [Complex.exp_eq_one_iff] at h1; obtain ⟨q, hq⟩ := h1
      have hre : θ = (q : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hq; simp at him; linarith
      have hθ' : 2 * Real.pi * (r : ℝ) = 2 * Real.pi * ((m : ℝ) * (q : ℝ)) := by
        have := congrArg (· * (m : ℝ)) hre; dsimp [θ] at this
        rw [div_mul_cancel₀ _ hm_ne] at this; linarith
      exact hdvd ⟨q, by exact_mod_cast
        mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hθ'⟩
    have hsum0 : ∑ x ∈ Finset.range m, ζ ^ x = 0 := by
      have hpowm : ζ ^ m = 1 := by
        rw [← Complex.exp_natCast_mul, show (m : ℂ) * ((θ : ℂ) * Complex.I) =
            (r : ℂ) * (2 * Real.pi * Complex.I) by
          have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          dsimp [θ]; push_cast; field_simp [hmC], Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne, hpowm, sub_self, zero_div]
    have hpow : ∀ x : ℕ,
        (ζ ^ x).re = Real.cos (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) ∧
        (ζ ^ x).im = Real.sin (2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ)) := fun x ↦ by
      rw [← Complex.exp_natCast_mul, show (x : ℂ) * ((θ : ℂ) * Complex.I) =
          ((2 * Real.pi * (r : ℝ) * (x : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im]; exact ⟨by ring, by ring⟩
    exact ⟨(by simpa [Complex.re_sum] using congrArg Complex.re hsum0) ▸
        Finset.sum_congr rfl fun x _ ↦ (hpow x).1.symm,
      (by simpa [Complex.im_sum] using congrArg Complex.im hsum0) ▸
        Finset.sum_congr rfl fun x _ ↦ (hpow x).2.symm⟩

private lemma sum_fin_trig_prod {m : ℕ} (hm : 0 < m) (j k : ℕ) :
    (cycleCosVec m j ⬝ᵥ cycleCosVec m k = (1 / 2 : ℝ) *
      ((if (m : ℤ) ∣ ((j : ℤ) - (k : ℤ)) then (m : ℝ) else 0) +
       (if (m : ℤ) ∣ ((j : ℤ) + (k : ℤ)) then (m : ℝ) else 0))) ∧
    (cycleSinVec m j ⬝ᵥ cycleSinVec m k = (1 / 2 : ℝ) *
      ((if (m : ℤ) ∣ ((j : ℤ) - (k : ℤ)) then (m : ℝ) else 0) -
       (if (m : ℤ) ∣ ((j : ℤ) + (k : ℤ)) then (m : ℝ) else 0))) ∧
    (cycleCosVec m j ⬝ᵥ cycleSinVec m k = 0) := by
  let f : ℤ → ℕ → ℝ := fun a x ↦ 2 * Real.pi * (a : ℝ) * (x : ℝ) / (m : ℝ)
  have hf : ∀ (a x : ℕ), 2 * Real.pi * (a : ℝ) * (x : ℝ) / (m : ℝ) = f a x :=
    fun _ _ ↦ by dsimp [f]; push_cast; rfl
  have hadd : ∀ x, f ((j : ℤ) + k) x = f j x + f k x := fun _ ↦ by dsimp [f]; push_cast; ring
  have hsub : ∀ x, f ((j : ℤ) - k) x = f j x - f k x := fun _ ↦ by dsimp [f]; push_cast; ring
  have hsub' : ∀ x, f ((k : ℤ) - j) x = f k x - f j x := fun _ ↦ by dsimp [f]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [dotProduct, cycleCosVec_apply, hf]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.cos (f j x) * Real.cos (f k x)]
    simp_rw [show ∀ x, Real.cos (f j x) * Real.cos (f k x) =
        (1 / 2 : ℝ) * (Real.cos (f ((j : ℤ) - k) x) + Real.cos (f ((j : ℤ) + k) x)) from
      fun x ↦ by rw [hsub x, hadd x, Real.cos_sub, Real.cos_add]; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp [f]; exact congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· + ·)
      (sum_cos_sin_root_of_unity hm _).1 (sum_cos_sin_root_of_unity hm _).1)
  · simp only [dotProduct, cycleSinVec_apply, hf]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.sin (f j x) * Real.sin (f k x)]
    simp_rw [show ∀ x, Real.sin (f j x) * Real.sin (f k x) =
        (1 / 2 : ℝ) * (Real.cos (f ((j : ℤ) - k) x) - Real.cos (f ((j : ℤ) + k) x)) from
      fun x ↦ by rw [hsub x, hadd x, Real.cos_sub, Real.cos_add]; ring,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    dsimp [f]; exact congrArg ((1 / 2 : ℝ) * ·) (congrArg₂ (· - ·)
      (sum_cos_sin_root_of_unity hm _).1 (sum_cos_sin_root_of_unity hm _).1)
  · simp only [dotProduct, cycleCosVec_apply, cycleSinVec_apply, hf]
    rw [Fin.sum_univ_eq_sum_range fun x ↦ Real.cos (f j x) * Real.sin (f k x)]
    simp_rw [show ∀ x, Real.cos (f j x) * Real.sin (f k x) =
        (1 / 2 : ℝ) * (Real.sin (f ((j : ℤ) + k) x) + Real.sin (f ((k : ℤ) - j) x)) from
      fun x ↦ by rw [hadd x, hsub' x, Real.sin_add, Real.sin_sub]; ring,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    dsimp [f]; simp_rw [(sum_cos_sin_root_of_unity hm _).2]; ring

private lemma int_dvd_sub_iff_nat {n j k : ℕ} (hn : 0 < n) (hj : 2 * j ≤ n) (hk : 2 * k ≤ n) :
    ((n : ℤ) ∣ ((j : ℤ) - (k : ℤ))) ↔ j = k := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  subst hq0; omega

/-- Dot product between cosine Fourier modes `cycleCosVec n j` and `cycleCosVec n k`. -/
theorem dotProduct_cycleCosVec {n : ℕ} (hn : 0 < n) {j k : ℕ}
    (hj : 2 * j ≤ n) (hk : 2 * k ≤ n) :
    cycleCosVec n j ⬝ᵥ cycleCosVec n k =
      if j = k then (if j = 0 ∨ 2 * j = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  rw [(sum_fin_trig_prod hn j k).1]
  have hdvd_add : ((n : ℤ) ∣ ((j : ℤ) + (k : ℤ))) ↔
      (j = 0 ∧ k = 0) ∨ (2 * j = n ∧ 2 * k = n) := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
      have : 0 ≤ q ∧ q ≤ 1 := ⟨by by_contra h; push Not at h; nlinarith,
        by by_contra h; push Not at h; nlinarith⟩
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> [left; right] <;> omega
    · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2⟩ <;>
        [exact ⟨0, by simp⟩; exact ⟨1, by omega⟩]
  simp only [int_dvd_sub_iff_nat hn hj hk, hdvd_add]; by_cases hjk : j = k
  · subst hjk
    have hs : ((j = 0 ∧ j = 0) ∨ (2 * j = n ∧ 2 * j = n)) ↔ j = 0 ∨ 2 * j = n := by omega
    simp only [↓reduceIte, hs]; split_ifs <;> ring
  · have hs' : ¬ ((j = 0 ∧ k = 0) ∨ (2 * j = n ∧ 2 * k = n)) := by
      rintro (⟨_, _⟩ | ⟨_, _⟩) <;> exact hjk (by omega)
    simp [hjk, hs']

/-- Dot product between sine Fourier modes `cycleSinVec n j` and `cycleSinVec n k`. -/
theorem dotProduct_cycleSinVec {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < n)
    (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    cycleSinVec n j ⬝ᵥ cycleSinVec n k = if j = k then (n : ℝ) / 2 else 0 := by
  rw [(sum_fin_trig_prod hn j k).2.1]
  have hndvd : ¬ ((n : ℤ) ∣ ((j : ℤ) + (k : ℤ))) := fun ⟨q, hq⟩ ↦ by
    have hn0 : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    have : 1 ≤ q ∧ q < 1 := ⟨by by_contra h; push Not at h; nlinarith,
      by by_contra h; push Not at h; nlinarith⟩
    omega
  simp only [int_dvd_sub_iff_nat hn hj2.le hk2.le, hndvd, ↓reduceIte, sub_zero]
  by_cases hjk : j = k <;> [subst hjk; simp [hjk]]; simp only [↓reduceIte]; ring

/-- Cosine and sine Fourier modes are orthogonal: `cycleCosVec n j ⬝ᵥ cycleSinVec n k = 0`. -/
@[simp] theorem dotProduct_cycleCosVec_cycleSinVec {n : ℕ} (hn : 0 < n) (j k : ℕ) :
    cycleCosVec n j ⬝ᵥ cycleSinVec n k = 0 := (sum_fin_trig_prod hn j k).2.2

/-- Canonical frequency `j ≤ n / 2` associated to the `k`-th Fourier index `k : Fin n`. -/
def cycleFourierFreq (n : ℕ) (k : Fin n) : ℕ := if 2 * k.val ≤ n then k.val else n - k.val

/-- Definitional expansion of `SimpleGraph.cycleFourierFreq`. -/
theorem cycleFourierFreq_def (n : ℕ) (k : Fin n) :
    cycleFourierFreq n k = if 2 * k.val ≤ n then k.val else n - k.val := rfl

/-- Evaluation of `SimpleGraph.cycleFourierFreq` at `k : Fin n`. -/
@[simp, grind =] theorem cycleFourierFreq_apply (n : ℕ) (k : Fin n) :
    cycleFourierFreq n k = if 2 * k.val ≤ n then k.val else n - k.val := rfl

/-- For every `k : Fin n`, `2 * cycleFourierFreq n k ≤ n`. -/
theorem two_mul_cycleFourierFreq_le {n : ℕ} (k : Fin n) : 2 * cycleFourierFreq n k ≤ n := by
  rw [cycleFourierFreq_apply]; split_ifs with h <;> [exact h; (have := k.isLt; omega)]

/-- Canonical `n`-vector real Fourier orthogonal system on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cycleFourierVec (n : ℕ) (k : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun v : Fin n ↦
    if 2 * k.val ≤ n then cycleCosVec n k.val v else cycleSinVec n (n - k.val) v

/-- Definitional expansion of `SimpleGraph.cycleFourierVec`. -/
theorem cycleFourierVec_def (n : ℕ) (k : Fin n) : cycleFourierVec n k = WithLp.toLp 2 fun v ↦
    if 2 * k.val ≤ n then cycleCosVec n k.val v else cycleSinVec n (n - k.val) v := rfl

/-- Coordinate evaluation of `SimpleGraph.cycleFourierVec`. -/
@[simp, grind =] theorem cycleFourierVec_apply (n : ℕ) (k v : Fin n) : cycleFourierVec n k v =
    if 2 * k.val ≤ n then cycleCosVec n k.val v else cycleSinVec n (n - k.val) v := rfl

/-- At `k = 0`, `cycleFourierVec n 0` is the constant all-ones vector. -/
theorem cycleFourierVec_zero {n : ℕ} (hn : 0 < n) :
    cycleFourierVec n ⟨0, hn⟩ = WithLp.toLp 2 (fun _ ↦ 1) := by ext v; simp

/-- When `Even n` and `0 < n`, `cycleFourierVec n ⟨n / 2, _⟩` equals
`WithLp.toLp 2 (cycleAltVec n)`. -/
theorem cycleFourierVec_half {n : ℕ} (hn : 0 < n) (heven : Even n) :
    cycleFourierVec n ⟨n / 2, Nat.div_lt_self hn (by omega)⟩ =
      WithLp.toLp 2 (cycleAltVec n) := by
  ext v; have hle : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  simpa [cycleFourierVec_apply, hle] using congrFun (cycleCosVec_half_eq_cycleAltVec hn heven) v

/-- Eigenvector equation for `SimpleGraph.cycleFourierVec` on `cycleGraph n` (`3 ≤ n`). -/
theorem adjMatrix_mulVec_cycleFourierVec {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (cycleGraph n).adjMatrix ℝ *ᵥ ⇑(cycleFourierVec n k) =
      (2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ))) •
        ⇑(cycleFourierVec n k) := by
  by_cases hk : 2 * k.val ≤ n
  · rw [show ⇑(cycleFourierVec n k) = cycleCosVec n k.val from funext fun _ ↦ by simp [hk],
      adjMatrix_mulVec_cycleCosVec hn, cycleFourierFreq_apply]; simp [hk]
  · rw [show ⇑(cycleFourierVec n k) = cycleSinVec n (n - k.val) from funext fun _ ↦ by
      simp [hk], adjMatrix_mulVec_cycleSinVec hn, cycleFourierFreq_apply]; simp [hk]

/-- Pairwise orthogonality and exact squared norms of `SimpleGraph.cycleFourierVec`. -/
theorem dotProduct_cycleFourierVec {n : ℕ} (j k : Fin n) :
    ⇑(cycleFourierVec n j) ⬝ᵥ ⇑(cycleFourierVec n k) =
      if j = k then (if j.val = 0 ∨ 2 * j.val = n then (n : ℝ) else (n : ℝ) / 2) else 0 := by
  have hn : 0 < n := j.pos
  have hcos : ∀ i : Fin n, 2 * i.val ≤ n → ⇑(cycleFourierVec n i) = cycleCosVec n i.val :=
    fun i hi ↦ funext fun _ ↦ by simp [hi]
  have hsin : ∀ i : Fin n, ¬ 2 * i.val ≤ n → ⇑(cycleFourierVec n i) =
      cycleSinVec n (n - i.val) := fun i hi ↦ funext fun _ ↦ by simp [hi]
  by_cases hj : 2 * j.val ≤ n <;> by_cases hk : 2 * k.val ≤ n
  · rw [hcos j hj, hcos k hk, dotProduct_cycleCosVec hn hj hk]; simp [Fin.ext_iff]
  · rw [hcos j hj, hsin k hk, dotProduct_cycleCosVec_cycleSinVec hn]
    simp [show j ≠ k from fun h ↦ hk (h ▸ hj)]
  · rw [hsin j hj, hcos k hk, dotProduct_comm, dotProduct_cycleCosVec_cycleSinVec hn]
    simp [show j ≠ k from fun h ↦ hj (h.symm ▸ hk)]
  · have hjlt := j.isLt; have hklt := k.isLt
    rw [hsin j hj, hsin k hk,
      dotProduct_cycleSinVec hn (by omega) (by omega) (by omega) (by omega)]
    simp [Fin.ext_iff, show n - j.val = n - k.val ↔ j.val = k.val by omega,
      show ¬ (j.val = 0 ∨ 2 * j.val = n) by omega]

/-- Every vector `cycleFourierVec n k` is nonzero. -/
theorem cycleFourierVec_ne_zero {n : ℕ} (k : Fin n) : cycleFourierVec n k ≠ 0 := by
  intro h0; have hdot := dotProduct_cycleFourierVec k k; rw [h0] at hdot
  simp only [WithLp.ofLp_zero, dotProduct_zero, ↓reduceIte] at hdot
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr k.pos; split_ifs at hdot <;> linarith

private noncomputable def cycleFourierScale (n : ℕ) (k : Fin n) : ℝ :=
  if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))

private lemma cycleFourierScale_ne_zero {n : ℕ} (k : Fin n) : cycleFourierScale n k ≠ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr k.pos
  dsimp [cycleFourierScale]; split_ifs <;> positivity

/-- Normalized `n`-vector real Fourier orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def cycleFourierBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  let sc : Fin n → ℝ := fun k ↦
    if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ sc k • cycleFourierVec n k
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro j k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
    dsimp [v]; rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    change sc j * (sc k * (⇑(cycleFourierVec n j) ⬝ᵥ ⇑(cycleFourierVec n k))) =
      if j = k then 1 else 0
    rw [dotProduct_cycleFourierVec j k]; by_cases hjk : j = k <;> [subst hjk; simp [hjk]]
    simp only [↓reduceIte, sc]; split_ifs
    · rw [← mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
      field_simp [hn_pos.ne']
    · rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]; field_simp [hn_pos.ne']
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- Evaluation of `SimpleGraph.cycleFourierBasis` at index `k : Fin n`. -/
@[simp, grind =] theorem cycleFourierBasis_apply (n : ℕ) (k : Fin n) : cycleFourierBasis n k =
    (if k.val = 0 ∨ 2 * k.val = n then 1 / Real.sqrt (n : ℝ) else Real.sqrt (2 / (n : ℝ))) •
      cycleFourierVec n k := by dsimp [cycleFourierBasis]; rw [OrthonormalBasis.coe_mk]

private lemma cycleFourierBasis_apply_scale (n : ℕ) (k : Fin n) :
    cycleFourierBasis n k = cycleFourierScale n k • cycleFourierVec n k := by
  rw [cycleFourierBasis_apply]; rfl

/-- Linear independence of the unnormalized Fourier vectors `cycleFourierVec n`. -/
theorem linearIndependent_cycleFourierVec (n : ℕ) : LinearIndependent ℝ (cycleFourierVec n) :=
  linearIndependent_of_scaled_orthonormalBasis (cycleFourierBasis n) (cycleFourierVec n)
    (cycleFourierScale n) cycleFourierScale_ne_zero (cycleFourierBasis_apply_scale n)

/-- The unnormalized Fourier vectors `cycleFourierVec n` span `EuclideanSpace ℝ (Fin n)`. -/
theorem span_cycleFourierVec_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range (cycleFourierVec n)) = ⊤ :=
  span_of_scaled_orthonormalBasis (cycleFourierBasis n) (cycleFourierVec n)
    (cycleFourierScale n) (cycleFourierBasis_apply_scale n)

/-- The unnormalized Fourier vectors `fun k ↦ ⇑(cycleFourierVec n k)` span `Fin n → ℝ`. -/
theorem span_cycleFourierVec_fun_eq_top (n : ℕ) :
    Submodule.span ℝ (Set.range fun k : Fin n ↦ ⇑(cycleFourierVec n k)) = ⊤ :=
  span_fun_eq_top_of_toLp (cycleFourierVec n) (span_cycleFourierVec_eq_top n)

private lemma adjMatrix_mulVec_cycleFourierBasis {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    (cycleGraph n).adjMatrix ℝ *ᵥ ⇑(cycleFourierBasis n k) =
      (2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ))) •
        ⇑(cycleFourierBasis n k) := by
  rw [cycleFourierBasis_apply_scale]
  exact adjMatrix_mulVec_smul_euclidean _ _ _ _ (adjMatrix_mulVec_cycleFourierVec hn k)

/-- Exact characterization of the `θ`-eigenspace of `cycleGraph n` (`3 ≤ n`) as the span of the
canonical Fourier vectors whose frequency `j = cycleFourierFreq n k` satisfies
`2 * Real.cos (2 * Real.pi * j / n) = θ`. -/
theorem adjEuclideanEigenspace_cycleGraph_eq_span {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    (cycleGraph n).adjEuclideanEigenspace θ =
      Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | ∃ k : Fin n,
        2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = θ ∧
          cycleFourierVec n k = x} := by
  let μ : Fin n → ℝ :=
    fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ))
  rw [eigenspace_eq_span_of_orthonormalBasis (cycleGraph n) (cycleFourierBasis n) μ
    (adjMatrix_mulVec_cycleFourierBasis hn) θ]
  simp_rw [cycleFourierBasis_apply_scale]
  exact span_scaled_subset_eq_span (cycleFourierVec n) (cycleFourierScale n)
    cycleFourierScale_ne_zero (fun k ↦ μ k = θ)

/-- Membership characterization of `(cycleGraph n).adjEuclideanEigenspace θ` (`3 ≤ n`). -/
theorem mem_adjEuclideanEigenspace_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ (cycleGraph n).adjEuclideanEigenspace θ ↔
      v ∈ Submodule.span ℝ {x : EuclideanSpace ℝ (Fin n) | ∃ k : Fin n,
        2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = θ ∧
          cycleFourierVec n k = x} := by rw [adjEuclideanEigenspace_cycleGraph_eq_span hn θ]

/-- Exact `finrank` of `(cycleGraph n).adjEuclideanEigenspace θ` (`3 ≤ n`). -/
theorem finrank_adjEuclideanEigenspace_cycleGraph {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    Module.finrank ℝ ((cycleGraph n).adjEuclideanEigenspace θ) =
      #(Finset.univ.filter fun k : Fin n ↦
        2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = θ) :=
  finrank_eigenspace_eq_card_of_orthonormalBasis (cycleGraph n) (cycleFourierBasis n)
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis hn) θ

private lemma two_mul_cos_cycleFreq_eq_iff {n : ℕ} (hn : 3 ≤ n) {j₁ j₂ : ℕ}
    (hj₁ : 2 * j₁ ≤ n) (hj₂ : 2 * j₂ ≤ n) :
    2 * Real.cos (2 * Real.pi * (j₁ : ℝ) / (n : ℝ)) =
      2 * Real.cos (2 * Real.pi * (j₂ : ℝ) / (n : ℝ)) ↔ j₁ = j₂ := by
  refine ⟨fun h ↦ ?_, (· ▸ rfl)⟩; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmem : ∀ j : ℕ, 2 * j ≤ n →
      2 * Real.pi * (j : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun j hj ↦
    ⟨by positivity, (div_le_iff₀ hn_pos).mpr (by
      have : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
      nlinarith [Real.pi_pos])⟩
  have hinj := Real.strictAntiOn_cos.injOn (hmem j₁ hj₁) (hmem j₂ hj₂) (by linarith)
  have hcast := congrArg (· * (n : ℝ)) hinj
  rw [div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hcast
  exact Nat.cast_injective (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hcast)

/-- At `θ = 2`, the eigenspace of `cycleGraph n` (`3 ≤ n`) is `1`-dimensional. -/
theorem finrank_adjEuclideanEigenspace_cycleGraph_two {n : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ ((cycleGraph n).adjEuclideanEigenspace 2) = 1 := by
  have h2 : (2 : ℝ) = 2 * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (n : ℝ)) := by simp
  simpa using finrank_eigenspace_eq_card_of_inj (cycleGraph n) (cycleFourierBasis n)
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis hn) 2 (fun _ : Unit ↦ ⟨0, by omega⟩)
    (fun _ _ _ ↦ rfl) fun k ↦ by
      rw [show (2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = 2) ↔
          cycleFourierFreq n k = 0 from by
        conv_lhs => rhs; rw [h2]
        exact two_mul_cos_cycleFreq_eq_iff hn (two_mul_cycleFourierFreq_le k) (by omega),
        cycleFourierFreq_apply]
      have hklt := k.isLt
      by_cases hk : 2 * k.val ≤ n <;> [simp [hk, Fin.ext_iff]; (simp [hk, Fin.ext_iff]; omega)]

/-- At `θ = -2`, the eigenspace of an even cycle (`3 ≤ n`, `Even n`) is `1`-dimensional. -/
theorem finrank_adjEuclideanEigenspace_cycleGraph_neg_two_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) : Module.finrank ℝ ((cycleGraph n).adjEuclideanEigenspace (-2)) = 1 := by
  obtain ⟨m, hm⟩ := heven; have h2m : n = 2 * m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hneg2 : (-2 : ℝ) = 2 * Real.cos (2 * Real.pi * ((n / 2 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [h2m, show 2 * m / 2 = m by omega, show 2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) =
      Real.pi by push_cast; field_simp [hm_ne], Real.cos_pi]; ring
  simpa using finrank_eigenspace_eq_card_of_inj (cycleGraph n) (cycleFourierBasis n)
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis hn) (-2) (fun _ : Unit ↦ ⟨n / 2,
      Nat.div_lt_self (by omega) (by omega)⟩) (fun _ _ _ ↦ rfl) fun k ↦ by
      rw [hneg2, two_mul_cos_cycleFreq_eq_iff hn (two_mul_cycleFourierFreq_le k)
        (by rw [h2m]; omega), cycleFourierFreq_apply]
      by_cases hk : 2 * k.val ≤ n <;> [simp [hk, Fin.ext_iff]; (simp [hk, Fin.ext_iff]; omega)]

/-- At `θ = -2`, the eigenspace of an odd cycle `cycleGraph n` (`3 ≤ n`, `Odd n`) is trivial. -/
theorem adjEuclideanEigenspace_cycleGraph_neg_two_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (cycleGraph n).adjEuclideanEigenspace (-2) = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_adjEuclideanEigenspace_cycleGraph hn,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ heq; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hle : (2 : ℝ) * (cycleFourierFreq n k : ℝ) ≤ n := by
    exact_mod_cast two_mul_cycleFourierFreq_le k
  have hpi := Real.strictAntiOn_cos.injOn ⟨by positivity,
    (div_le_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩ ⟨Real.pi_pos.le, le_rfl⟩
    ((by linarith : Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)) = -1).trans
      Real.cos_pi.symm)
  have hcast : (2 : ℝ) * (cycleFourierFreq n k : ℝ) = n := by
    have := congrArg (· * (n : ℝ)) hpi; rw [div_mul_cancel₀ _ hn_pos.ne'] at this
    nlinarith [Real.pi_pos]
  have : 2 * cycleFourierFreq n k = n := by exact_mod_cast hcast
  obtain ⟨m, hm⟩ := hodd; omega

/-- For each interior frequency `1 ≤ j` with `2 * j < n`, the eigenspace of `cycleGraph n`
(`3 ≤ n`) at `θ = 2 * Real.cos (2 * Real.pi * j / n)` has `finrank = 2`. -/
theorem finrank_adjEuclideanEigenspace_cycleGraph_cos {n j : ℕ} (hn : 3 ≤ n) (hj1 : 1 ≤ j)
    (hj2 : 2 * j < n) : Module.finrank ℝ ((cycleGraph n).adjEuclideanEigenspace
      (2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)))) = 2 := by
  let f : Bool → Fin n := fun b ↦ if b then ⟨j, by omega⟩ else ⟨n - j, by omega⟩
  have hf : Function.Injective f := fun a b hab ↦ by
    cases a <;> cases b <;> simp_all [f, Fin.ext_iff] <;> omega
  simpa using finrank_eigenspace_eq_card_of_inj (cycleGraph n) (cycleFourierBasis n)
    (fun k ↦ 2 * Real.cos (2 * Real.pi * (cycleFourierFreq n k : ℝ) / (n : ℝ)))
    (adjMatrix_mulVec_cycleFourierBasis hn) (2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)))
    f hf fun k ↦ by
      rw [two_mul_cos_cycleFreq_eq_iff hn (two_mul_cycleFourierFreq_le k) (by omega),
        cycleFourierFreq_apply]
      have hklt := k.isLt; by_cases hk : 2 * k.val ≤ n <;> simp only [hk, ↓reduceIte]
      · exact ⟨fun h ↦ ⟨true, Fin.ext h⟩,
          fun ⟨a, ha⟩ ↦ by cases a <;> simp_all [f, Fin.ext_iff]; omega⟩
      · exact ⟨fun h ↦ ⟨false, Fin.ext (by dsimp [f]; omega)⟩,
          fun ⟨a, ha⟩ ↦ by cases a <;> simp_all [f, Fin.ext_iff] <;> omega⟩

/-- Outside `{2 * Real.cos (2 * Real.pi * j / n) | 2 * j ≤ n}`, the eigenspace of
`cycleGraph n` (`3 ≤ n`) is trivial. -/
theorem adjEuclideanEigenspace_cycleGraph_eq_bot {n : ℕ} (hn : 3 ≤ n) {θ : ℝ}
    (hθ : ∀ j : ℕ, 2 * j ≤ n → θ ≠ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ))) :
    (cycleGraph n).adjEuclideanEigenspace θ = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_adjEuclideanEigenspace_cycleGraph hn,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk; exact hθ (cycleFourierFreq n k) (two_mul_cycleFourierFreq_le k) hk.symm

/-- Characterization of the real spectrum of `cycleGraph n` (`3 ≤ n`). -/
theorem mem_roots_charpoly_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) (θ : ℝ) :
    θ ∈ ((cycleGraph n).adjMatrix ℝ).charpoly.roots ↔
      ∃ j : ℕ, 2 * j ≤ n ∧ 2 * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) = θ := by
  rw [← Multiset.mem_toFinset]; refine ⟨fun hmem ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno
    exact ((cycleGraph n).adjEuclideanEigenspace_eq_bot_iff θ).mp
      (adjEuclideanEigenspace_cycleGraph_eq_bot hn fun j hj heq ↦ hno j hj heq.symm) hmem
  · rintro ⟨j, hj, rfl⟩; refine mem_roots_charpoly_of_pos_finrank (cycleGraph n) ?_
    rw [finrank_adjEuclideanEigenspace_cycleGraph hn]
    exact Finset.card_pos.mpr ⟨⟨j, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [cycleFourierFreq_apply, hj]⟩⟩

end CycleGraphSpectra

/-! ### 2. Hypercube Graphs `SimpleGraph.hypercubeGraph d` (`Fin d → Bool`) -/

section HypercubeSpectra

/-- Number of coordinates where both Boolean bitstrings `x` and `y` equal `true`. -/
def boolDot {d : ℕ} (x y : Fin d → Bool) : ℕ :=
  #(Finset.univ.filter fun i : Fin d ↦ x i = true ∧ y i = true)

/-- Definitional expansion of `SimpleGraph.boolDot`. -/
theorem boolDot_def {d : ℕ} (x y : Fin d → Bool) :
    boolDot x y = #(Finset.univ.filter fun i : Fin d ↦ x i = true ∧ y i = true) := rfl

/-- Symmetry of `SimpleGraph.boolDot`. -/
theorem boolDot_comm {d : ℕ} (x y : Fin d → Bool) : boolDot x y = boolDot y x := by
  simp only [boolDot_def, and_comm]

/-- Hamming weight of a Boolean bitstring `x : Fin d → Bool`. -/
def hammingWeightBool {d : ℕ} (x : Fin d → Bool) : ℕ :=
  #(Finset.univ.filter fun i : Fin d ↦ x i = true)

/-- Definitional expansion of `SimpleGraph.hammingWeightBool`. -/
theorem hammingWeightBool_def {d : ℕ} (x : Fin d → Bool) :
    hammingWeightBool x = #(Finset.univ.filter fun i : Fin d ↦ x i = true) := rfl

/-- Self-dot product equals Hamming weight: `boolDot x x = hammingWeightBool x`. -/
@[simp] theorem boolDot_self {d : ℕ} (x : Fin d → Bool) :
    boolDot x x = hammingWeightBool x := by simp [boolDot_def, hammingWeightBool_def]

/-- Walsh–Hadamard character vector `y ↦ (-1) ^ boolDot x y` on `Fin d → Bool`. -/
def walshVec {d : ℕ} (x y : Fin d → Bool) : ℝ := (-1 : ℝ) ^ boolDot x y

/-- Definitional expansion of `SimpleGraph.walshVec`. -/
theorem walshVec_def {d : ℕ} (x : Fin d → Bool) :
    walshVec x = fun y : Fin d → Bool ↦ (-1 : ℝ) ^ boolDot x y := rfl

/-- Evaluation of `SimpleGraph.walshVec` at `y : Fin d → Bool`. -/
@[simp, grind =] theorem walshVec_apply {d : ℕ} (x y : Fin d → Bool) :
    walshVec x y = (-1 : ℝ) ^ boolDot x y := rfl

/-- Symmetry of `SimpleGraph.walshVec`: `walshVec x y = walshVec y x`. -/
theorem walshVec_comm {d : ℕ} (x y : Fin d → Bool) : walshVec x y = walshVec y x := by
  simp [boolDot_comm]

/-- Coordinatewise product formula for `SimpleGraph.walshVec`. -/
theorem walshVec_eq_prod {d : ℕ} (x y : Fin d → Bool) :
    walshVec x y = ∏ i : Fin d, if x i && y i then (-1 : ℝ) else 1 := by
  let S := Finset.univ.filter fun i : Fin d ↦ x i = true ∧ y i = true
  have hprod : ∏ i : Fin d, (if x i && y i then (-1 : ℝ) else 1) =
      (∏ _i ∈ S, (-1 : ℝ)) * ∏ _i ∈ Finset.univ \ S, (1 : ℝ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]; congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Finset.mem_filter] at hi; simp [hi.2.1, hi.2.2]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
        cases hx : x i <;> cases hy : y i <;> simp_all
  rw [hprod, Finset.prod_const, Finset.prod_const_one, mul_one, walshVec_apply, boolDot_def]

/-- Multiplicative character law for `SimpleGraph.walshVec` under bitwise `xor`. -/
theorem walshVec_mul {d : ℕ} (x₁ x₂ y : Fin d → Bool) :
    walshVec x₁ y * walshVec x₂ y = walshVec (fun i ↦ xor (x₁ i) (x₂ i)) y := by
  simp only [walshVec_eq_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    cases x₁ i <;> cases x₂ i <;> cases y i <;> norm_num

/-- Total sum of `SimpleGraph.walshVec x` over `Fin d → Bool`. -/
theorem sum_walshVec {d : ℕ} (x : Fin d → Bool) :
    ∑ y : Fin d → Bool, walshVec x y = if x = (fun _ ↦ false) then (2 : ℝ) ^ d else 0 := by
  simp_rw [walshVec_eq_prod]
  rw [(Fintype.prod_sum fun i b ↦ if x i && b then (-1 : ℝ) else 1).symm]
  by_cases hx : x = (fun _ ↦ false)
  · subst hx; simp [Finset.prod_const]
  · simp only [hx, ↓reduceIte]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Bool.eq_true_of_not_eq_false hi₀])

/-- Orthogonality and squared norm `(2 : ℝ) ^ d` of `SimpleGraph.walshVec`. -/
theorem dotProduct_walshVec {d : ℕ} (x x' : Fin d → Bool) :
    walshVec x ⬝ᵥ walshVec x' = if x = x' then (2 : ℝ) ^ d else 0 := by
  rw [dotProduct]; simp_rw [walshVec_mul, sum_walshVec]
  have hx : ((fun i ↦ xor (x i) (x' i)) = fun _ ↦ false) ↔ x = x' := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; simp⟩
    have hi := congrFun h i; cases hx1 : x i <;> cases hx2 : x' i <;> simp_all
  simp only [hx]

/-- Adjacency matrix action of `SimpleGraph.hypercubeGraph d` on `f : (Fin d → Bool) → ℝ`. -/
theorem adjMatrix_mulVec_hypercubeGraph_apply {d : ℕ} (f : (Fin d → Bool) → ℝ)
    (y : Fin d → Bool) : ((hypercubeGraph d).adjMatrix ℝ *ᵥ f) y =
      ∑ i : Fin d, f (Function.update y i (!y i)) := by
  rw [adjMatrix_mulVec_eq_sum_neighborFinset]
  refine (Finset.sum_bij (fun i _ ↦ Function.update y i (!y i))
    (fun i _ ↦ (mem_neighborFinset _ _ _).mpr
      (hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩))
    (fun i₁ _ i₂ _ heq ↦ by
      by_contra hne; have h1 := congrFun heq i₁
      rw [Function.update_self, Function.update_of_ne hne] at h1; exact Bool.not_ne_self _ h1)
    (fun z hz ↦ by
      obtain ⟨i, rfl⟩ :=
        hypercubeGraph_adj_iff_exists_update_not.mp ((mem_neighborFinset _ _ _).mp hz)
      exact ⟨i, Finset.mem_univ i, rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma walshVec_update_not {d : ℕ} (x y : Fin d → Bool) (i : Fin d) :
    walshVec x (Function.update y i (!y i)) =
      (if x i = true then (-1 : ℝ) else 1) * walshVec x y := by
  rw [walshVec_eq_prod, walshVec_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)],
    Function.update_self, ← mul_assoc]
  congr 1; cases x i <;> cases y i <;> norm_num

/-- Eigenvector equation for `SimpleGraph.walshVec`: on `hypercubeGraph d`, `walshVec x` has
eigenvalue `(d : ℝ) - 2 * (hammingWeightBool x : ℝ)`. -/
theorem adjMatrix_mulVec_walshVec {d : ℕ} (x : Fin d → Bool) :
    (hypercubeGraph d).adjMatrix ℝ *ᵥ walshVec x =
      ((d : ℝ) - 2 * (hammingWeightBool x : ℝ)) • walshVec x := by
  ext y; rw [adjMatrix_mulVec_hypercubeGraph_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [walshVec_update_not]; rw [← Finset.sum_mul]; congr 1
  simp_rw [show ∀ i : Fin d, (if x i = true then (-1 : ℝ) else 1) =
      1 - 2 * (if x i = true then (1 : ℝ) else 0) from fun i ↦ by cases x i <;> norm_num,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole, hammingWeightBool_def]

/-- Normalized Walsh–Hadamard orthonormal basis of `EuclideanSpace ℝ (Fin d → Bool)`. -/
noncomputable def walshBasis (d : ℕ) :
    OrthonormalBasis (Fin d → Bool) ℝ (EuclideanSpace ℝ (Fin d → Bool)) :=
  let v : (Fin d → Bool) → EuclideanSpace ℝ (Fin d → Bool) :=
    fun x ↦ (1 / Real.sqrt ((2 : ℝ) ^ d)) • WithLp.toLp 2 (walshVec x)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro x x'; have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    dsimp [v]; rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    change (1 / Real.sqrt ((2 : ℝ) ^ d)) * ((1 / Real.sqrt ((2 : ℝ) ^ d)) *
        (walshVec x ⬝ᵥ walshVec x')) = if x = x' then 1 else 0
    rw [dotProduct_walshVec x x']; by_cases hxx : x = x' <;> [subst hxx; simp [hxx]]
    simp only [↓reduceIte]; rw [← mul_assoc, one_div_mul_one_div,
      Real.mul_self_sqrt hpow_pos.le]; field_simp [hpow_pos.ne']
  OrthonormalBasis.mk hv_ortho
    (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge

/-- Evaluation of `SimpleGraph.walshBasis` at `x : Fin d → Bool`. -/
@[simp, grind =] theorem walshBasis_apply (d : ℕ) (x : Fin d → Bool) :
    walshBasis d x = (1 / Real.sqrt ((2 : ℝ) ^ d)) • WithLp.toLp 2 (walshVec x) := by
  dsimp [walshBasis]; rw [OrthonormalBasis.coe_mk]

/-- Linear independence of the unnormalized Walsh–Hadamard vectors `walshVec`. -/
theorem linearIndependent_walshVec (d : ℕ) :
    LinearIndependent ℝ (fun x : Fin d → Bool ↦ WithLp.toLp 2 (walshVec x)) :=
  linearIndependent_of_scaled_orthonormalBasis (walshBasis d)
    (fun x ↦ WithLp.toLp 2 (walshVec x)) (fun _ ↦ 1 / Real.sqrt ((2 : ℝ) ^ d))
    (fun _ ↦ by positivity) (walshBasis_apply d)

/-- Unnormalized Walsh–Hadamard vectors `walshVec` span `EuclideanSpace ℝ (Fin d → Bool)`. -/
theorem span_walshVec_eq_top (d : ℕ) :
    Submodule.span ℝ (Set.range fun x : Fin d → Bool ↦ WithLp.toLp 2 (walshVec x)) = ⊤ :=
  span_of_scaled_orthonormalBasis (walshBasis d)
    (fun x ↦ WithLp.toLp 2 (walshVec x)) (fun _ ↦ 1 / Real.sqrt ((2 : ℝ) ^ d))
    (walshBasis_apply d)

/-- The unnormalized Walsh–Hadamard vectors `walshVec` span `(Fin d → Bool) → ℝ`. -/
theorem span_walshVec_fun_eq_top (d : ℕ) :
    Submodule.span ℝ (Set.range fun x : Fin d → Bool ↦ walshVec x) = ⊤ :=
  span_fun_eq_top_of_toLp (fun x ↦ WithLp.toLp 2 (walshVec x)) (span_walshVec_eq_top d)

private lemma adjMatrix_mulVec_walshBasis (d : ℕ) (x : Fin d → Bool) :
    (hypercubeGraph d).adjMatrix ℝ *ᵥ ⇑(walshBasis d x) =
      ((d : ℝ) - 2 * (hammingWeightBool x : ℝ)) • ⇑(walshBasis d x) := by
  rw [walshBasis_apply]
  exact adjMatrix_mulVec_smul_euclidean _ _ _ (WithLp.toLp 2 (walshVec x))
    (adjMatrix_mulVec_walshVec x)

/-- Exact characterization of the `θ`-eigenspace of `hypercubeGraph d` as the span of the Walsh
vectors `walshVec x` with `(d : ℝ) - 2 * hammingWeightBool x = θ`. -/
theorem adjEuclideanEigenspace_hypercubeGraph_eq_span (d : ℕ) (θ : ℝ) :
    (hypercubeGraph d).adjEuclideanEigenspace θ =
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin d → Bool) |
        ∃ x : Fin d → Bool, (d : ℝ) - 2 * (hammingWeightBool x : ℝ) = θ ∧
          WithLp.toLp 2 (walshVec x) = v} := by
  let μ : (Fin d → Bool) → ℝ := fun x ↦ (d : ℝ) - 2 * (hammingWeightBool x : ℝ)
  rw [eigenspace_eq_span_of_orthonormalBasis (hypercubeGraph d) (walshBasis d) μ
    (adjMatrix_mulVec_walshBasis d) θ]
  simp_rw [walshBasis_apply]
  exact span_scaled_subset_eq_span (fun x ↦ WithLp.toLp 2 (walshVec x))
    (fun _ ↦ 1 / Real.sqrt ((2 : ℝ) ^ d)) (fun _ ↦ by positivity) (fun x ↦ μ x = θ)

/-- Membership characterization of `(hypercubeGraph d).adjEuclideanEigenspace θ`. -/
theorem mem_adjEuclideanEigenspace_hypercubeGraph_iff (d : ℕ) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin d → Bool)) :
    v ∈ (hypercubeGraph d).adjEuclideanEigenspace θ ↔
      v ∈ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin d → Bool) |
        ∃ x : Fin d → Bool, (d : ℝ) - 2 * (hammingWeightBool x : ℝ) = θ ∧
          WithLp.toLp 2 (walshVec x) = w} := by
  rw [adjEuclideanEigenspace_hypercubeGraph_eq_span d θ]

/-- Exact `finrank` of the `(d - 2 * i)`-eigenspace of `hypercubeGraph d`: `d.choose i`. -/
theorem finrank_adjEuclideanEigenspace_hypercubeGraph_slice (d i : ℕ) :
    Module.finrank ℝ ((hypercubeGraph d).adjEuclideanEigenspace ((d : ℝ) - 2 * (i : ℝ))) =
      Nat.choose d i := by
  rw [finrank_eigenspace_eq_card_of_orthonormalBasis (hypercubeGraph d) (walshBasis d)
    (fun x ↦ (d : ℝ) - 2 * (hammingWeightBool x : ℝ)) (adjMatrix_mulVec_walshBasis d),
    show (Finset.univ.filter fun x : Fin d → Bool ↦
        (d : ℝ) - 2 * (hammingWeightBool x : ℝ) = (d : ℝ) - 2 * (i : ℝ)) =
      Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeightBool x = i from by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ Nat.cast_injective (R := ℝ) (by linarith), fun h ↦ by rw [h]⟩]
  have hbij : #(Finset.univ.filter fun x : Fin d → Bool ↦ hammingWeightBool x = i) =
      #((Finset.univ : Finset (Fin d)).powersetCard i) :=
    Finset.card_bij (fun x _ ↦ Finset.univ.filter fun j : Fin d ↦ x j = true)
      (fun _ hx ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun x₁ _ x₂ _ heq ↦ funext fun j ↦ by
        have hj := congrArg (j ∈ ·) heq; simp only [Finset.mem_filter, Finset.mem_univ,
          true_and] at hj; cases hx1 : x₁ j <;> cases hx2 : x₂ j <;> simp_all)
      (fun S hS ↦ ⟨fun j ↦ decide (j ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hammingWeightBool_def]; simpa using (Finset.mem_powersetCard.mp hS).2⟩,
        by ext j; simp⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Outside `{d - 2 * i | i ≤ d}`, the eigenspace of `hypercubeGraph d` is trivial. -/
theorem adjEuclideanEigenspace_hypercubeGraph_eq_bot {d : ℕ} {θ : ℝ}
    (hθ : ∀ i : ℕ, i ≤ d → θ ≠ (d : ℝ) - 2 * (i : ℝ)) :
    (hypercubeGraph d).adjEuclideanEigenspace θ = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_eigenspace_eq_card_of_orthonormalBasis
    (hypercubeGraph d) (walshBasis d) (fun x ↦ (d : ℝ) - 2 * (hammingWeightBool x : ℝ))
    (adjMatrix_mulVec_walshBasis d), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ heq; exact hθ _ ((Finset.card_filter_le _ _).trans (by simp)) heq.symm

/-- Characterization of the real spectrum of `hypercubeGraph d`. -/
theorem mem_roots_charpoly_hypercubeGraph_iff (d : ℕ) (θ : ℝ) :
    θ ∈ ((hypercubeGraph d).adjMatrix ℝ).charpoly.roots ↔
      ∃ i : ℕ, i ≤ d ∧ (d : ℝ) - 2 * (i : ℝ) = θ := by
  rw [← Multiset.mem_toFinset]; refine ⟨fun hmem ↦ ?_, fun ⟨i, hi, h⟩ ↦ h ▸ ?_⟩
  · by_contra hno; push Not at hno
    exact ((hypercubeGraph d).adjEuclideanEigenspace_eq_bot_iff θ).mp
      (adjEuclideanEigenspace_hypercubeGraph_eq_bot fun i hi heq ↦ hno i hi heq.symm) hmem
  · refine mem_roots_charpoly_of_pos_finrank (hypercubeGraph d) ?_
    rw [finrank_adjEuclideanEigenspace_hypercubeGraph_slice d i]; exact Nat.choose_pos hi

end HypercubeSpectra

/-! ### 3. Cocktail Party Graphs `SimpleGraph.cocktailPartyGraph d` (`Fin d × Bool`) -/

section CocktailPartySpectra

/-- The cocktail party graph `CP(d)` on `Fin d × Bool` (`K_{2, \dots, 2}` with `d` parts of size
`2`), where two vertices are adjacent if and only if they belong to distinct parts. -/
def cocktailPartyGraph (d : ℕ) : SimpleGraph (Fin d × Bool) :=
  { Adj := fun u v ↦ u.1 ≠ v.1, symm := ⟨fun _ _ h ↦ h.symm⟩,
    loopless := ⟨fun _ h ↦ h rfl⟩ }

/-- Definitional expansion of `SimpleGraph.cocktailPartyGraph`. -/
theorem cocktailPartyGraph_def (d : ℕ) : cocktailPartyGraph d =
    { Adj := fun u v ↦ u.1 ≠ v.1, symm := ⟨fun _ _ h ↦ h.symm⟩,
      loopless := ⟨fun _ h ↦ h rfl⟩ } := rfl

/-- Adjacency characterization of `SimpleGraph.cocktailPartyGraph`. -/
@[simp, grind =] theorem cocktailPartyGraph_adj {d : ℕ} {u v : Fin d × Bool} :
    (cocktailPartyGraph d).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

instance (d : ℕ) : DecidableRel (cocktailPartyGraph d).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1))

/-- Neighbor finset of a vertex `u : Fin d × Bool` in `SimpleGraph.cocktailPartyGraph d`. -/
theorem neighborFinset_cocktailPartyGraph (d : ℕ) (u : Fin d × Bool) :
    (cocktailPartyGraph d).neighborFinset u = (Finset.univ.erase u.1) ×ˢ Finset.univ := by
  ext v; simp [mem_neighborFinset, Finset.mem_product, ne_comm]

/-- Every vertex in `cocktailPartyGraph d` has degree `2 * (d - 1)`. -/
@[simp] theorem degree_cocktailPartyGraph {d : ℕ} (u : Fin d × Bool) :
    (cocktailPartyGraph d).degree u = 2 * (d - 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cocktailPartyGraph, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool]; ring

/-- `SimpleGraph.cocktailPartyGraph d` is regular of degree `2 * (d - 1)` for `1 ≤ d`. -/
theorem isRegularOfDegree_cocktailPartyGraph {d : ℕ} (hd : 1 ≤ d) :
    (cocktailPartyGraph d).IsRegularOfDegree (2 * (d - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  exact fun u ↦ degree_cocktailPartyGraph u

/-- For `2 ≤ d`, `SimpleGraph.cocktailPartyGraph d` is connected. -/
theorem connected_cocktailPartyGraph {d : ℕ} (hd : 2 ≤ d) :
    (cocktailPartyGraph d).Connected := by
  have hne : Nonempty (Fin d × Bool) := ⟨(⟨0, by omega⟩, true)⟩
  refine ⟨fun u v ↦ ?_⟩; by_cases huv : u.1 = v.1
  · let k : Fin d := if u.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have huk : u.1 ≠ (k, true).1 := by dsimp [k]; split_ifs with h0 <;> simp [Fin.ext_iff, h0]
    exact (Walk.cons (cocktailPartyGraph_adj.mpr huk)
      (Walk.cons (cocktailPartyGraph_adj.mpr (huv ▸ huk.symm)) Walk.nil)).reachable
  · exact (Walk.cons (cocktailPartyGraph_adj.mpr huv) Walk.nil).reachable

/-- Action of `(cocktailPartyGraph d).adjMatrix ℝ` on `v : Fin d × Bool → ℝ`. -/
theorem adjMatrix_mulVec_cocktailPartyGraph_apply (d : ℕ) (v : Fin d × Bool → ℝ)
    (i : Fin d) (b : Bool) : ((cocktailPartyGraph d).adjMatrix ℝ *ᵥ v) (i, b) =
      (∑ j : Fin d, (v (j, true) + v (j, false))) - (v (i, true) + v (i, false)) := by
  rw [adjMatrix_mulVec_eq_sum_neighborFinset, neighborFinset_cocktailPartyGraph,
    Finset.sum_product, ← Finset.add_sum_erase Finset.univ (fun j ↦ v (j, true) + v (j, false))
      (Finset.mem_univ i), add_sub_cancel_left]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Constant all-ones eigenvector of `cocktailPartyGraph d` for eigenvalue `2 * (d - 1)`. -/
def cocktailTopVec (d : ℕ) (_u : Fin d × Bool) : ℝ := 1

/-- Definitional expansion of `SimpleGraph.cocktailTopVec`. -/
theorem cocktailTopVec_def (d : ℕ) : cocktailTopVec d = fun _ : Fin d × Bool ↦ (1 : ℝ) := rfl

/-- Evaluation of `SimpleGraph.cocktailTopVec`. -/
@[simp, grind =] theorem cocktailTopVec_apply (d : ℕ) (u : Fin d × Bool) :
    cocktailTopVec d u = 1 := rfl

/-- Helmert-type `(-2)`-eigenvectors of `cocktailPartyGraph d`, indexed by `k : Fin (d - 1)`. -/
def cocktailNegTwoVec (d : ℕ) (k : Fin (d - 1)) (u : Fin d × Bool) : ℝ :=
  if u.1.val ≤ k.val then 1 else if u.1.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0

/-- Definitional expansion of `SimpleGraph.cocktailNegTwoVec`. -/
theorem cocktailNegTwoVec_def (d : ℕ) (k : Fin (d - 1)) : cocktailNegTwoVec d k = fun u ↦
    if u.1.val ≤ k.val then 1 else
      if u.1.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0 := rfl

/-- Evaluation of `SimpleGraph.cocktailNegTwoVec`. -/
@[simp, grind =] theorem cocktailNegTwoVec_apply (d : ℕ) (k : Fin (d - 1)) (u : Fin d × Bool) :
    cocktailNegTwoVec d k u = if u.1.val ≤ k.val then 1 else
      if u.1.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0 := rfl

/-- Pair-difference `0`-eigenvectors of `cocktailPartyGraph d`, indexed by `i : Fin d`. -/
def cocktailZeroVec (d : ℕ) (i : Fin d) (u : Fin d × Bool) : ℝ :=
  if u.1 = i then (if u.2 then 1 else -1) else 0

/-- Definitional expansion of `SimpleGraph.cocktailZeroVec`. -/
theorem cocktailZeroVec_def (d : ℕ) (i : Fin d) :
    cocktailZeroVec d i = fun u ↦ if u.1 = i then (if u.2 then 1 else -1) else 0 := rfl

/-- Evaluation of `SimpleGraph.cocktailZeroVec`. -/
@[simp, grind =] theorem cocktailZeroVec_apply (d : ℕ) (i : Fin d) (u : Fin d × Bool) :
    cocktailZeroVec d i u = if u.1 = i then (if u.2 then 1 else -1) else 0 := rfl

private lemma card_filter_le_fin {d : ℕ} (m : ℕ) (hm : m < d) :
    #(Finset.univ.filter fun j : Fin d ↦ j.val ≤ m) = m + 1 := by
  rw [Finset.card_eq_of_bijective (fun r hr ↦ ⟨r, Nat.lt_of_lt_of_le hr hm⟩)
    (fun j hj ↦ ⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hr⟩)
    (fun _ _ _ _ h ↦ congrArg Fin.val h)]

private lemma card_filter_eq_fin {d : ℕ} (m : ℕ) (hm : m < d) :
    #(Finset.univ.filter fun j : Fin d ↦ j.val = m) = 1 := by
  rw [show (Finset.univ.filter fun j : Fin d ↦ j.val = m) = {⟨m, hm⟩} from by
    ext j; simp [Fin.ext_iff], Finset.card_singleton]

private lemma sum_cocktailNegTwoVec_parts (d : ℕ) (k : Fin (d - 1)) :
    ∑ j : Fin d, cocktailNegTwoVec d k (j, true) = 0 := by
  have hk_lt : k.val + 1 < d := by have := k.isLt; omega
  simp_rw [show ∀ j : Fin d, cocktailNegTwoVec d k (j, true) =
      (if j.val ≤ k.val then (1 : ℝ) else 0) +
      (if j.val = k.val + 1 then -((k.val + 1 : ℕ) : ℝ) else 0) from fun j ↦ by
    rw [cocktailNegTwoVec_apply]; dsimp only; split_ifs with h1 h2 <;> [omega; simp; ring; simp],
    Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one, card_filter_le_fin (d := d) k.val (by omega),
    card_filter_eq_fin (d := d) (k.val + 1) hk_lt]; push_cast; ring

/-- `cocktailTopVec d` is a `2 * (d - 1)`-eigenvector of `cocktailPartyGraph d`. -/
theorem adjMatrix_mulVec_cocktailTopVec (d : ℕ) :
    (cocktailPartyGraph d).adjMatrix ℝ *ᵥ cocktailTopVec d =
      (2 * ((d : ℝ) - 1)) • cocktailTopVec d := by
  ext ⟨i, b⟩; rw [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul]
  simp only [cocktailTopVec_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; ring

/-- `cocktailNegTwoVec d k` is a `(-2)`-eigenvector of `cocktailPartyGraph d`. -/
theorem adjMatrix_mulVec_cocktailNegTwoVec (d : ℕ) (k : Fin (d - 1)) :
    (cocktailPartyGraph d).adjMatrix ℝ *ᵥ cocktailNegTwoVec d k =
      (-2 : ℝ) • cocktailNegTwoVec d k := by
  ext ⟨i, b⟩; rw [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ j, cocktailNegTwoVec d k (j, false) = cocktailNegTwoVec d k (j, true) from
    fun _ ↦ rfl, ← two_mul, ← Finset.mul_sum, sum_cocktailNegTwoVec_parts, mul_zero, zero_sub]
  rw [show cocktailNegTwoVec d k (i, b) = cocktailNegTwoVec d k (i, true) by cases b <;> rfl]
  ring

/-- `cocktailZeroVec d i` is a `0`-eigenvector of `cocktailPartyGraph d`. -/
theorem adjMatrix_mulVec_cocktailZeroVec (d : ℕ) (i : Fin d) :
    (cocktailPartyGraph d).adjMatrix ℝ *ᵥ cocktailZeroVec d i =
      (0 : ℝ) • cocktailZeroVec d i := by
  ext ⟨j, b⟩
  rw [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul, zero_mul]
  simp_rw [show ∀ r : Fin d, cocktailZeroVec d i (r, true) + cocktailZeroVec d i (r, false) = 0
    from fun r ↦ by by_cases hri : r = i <;> simp [cocktailZeroVec_apply, hri],
    Finset.sum_const_zero, zero_sub, neg_zero]

/-- Squared norm of `cocktailTopVec d`: `2 * d`. -/
theorem dotProduct_cocktailTopVec (d : ℕ) :
    cocktailTopVec d ⬝ᵥ cocktailTopVec d = 2 * (d : ℝ) := by
  simp only [dotProduct, cocktailTopVec_apply, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring

/-- Pairwise orthogonality and squared norms of the Helmert block `cocktailNegTwoVec d`. -/
theorem dotProduct_cocktailNegTwoVec (d : ℕ) (k₁ k₂ : Fin (d - 1)) :
    cocktailNegTwoVec d k₁ ⬝ᵥ cocktailNegTwoVec d k₂ =
      if k₁ = k₂ then 2 * ((k₁.val : ℝ) + 1) * ((k₁.val : ℝ) + 2) else 0 := by
  wlog hle : k₁.val ≤ k₂.val generalizing k₁ k₂
  · have hne : k₁ ≠ k₂ := fun h ↦ hle (by rw [h])
    simpa [hne.symm, hne, dotProduct_comm] using this k₂ k₁ (by omega)
  have hsym : ∀ k i, cocktailNegTwoVec d k (i, false) = cocktailNegTwoVec d k (i, true) :=
    fun _ _ ↦ rfl
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool, hsym, ← two_mul, ← Finset.mul_sum]; split_ifs with heq
  · subst heq; have hk_lt : k₁.val + 1 < d := by have := k₁.isLt; omega
    simp_rw [show ∀ i : Fin d,
        cocktailNegTwoVec d k₁ (i, true) * cocktailNegTwoVec d k₁ (i, true) =
          (if i.val ≤ k₁.val then (1 : ℝ) else 0) +
          (if i.val = k₁.val + 1 then ((k₁.val + 1 : ℕ) : ℝ) ^ 2 else 0) from fun i ↦ by
      rw [cocktailNegTwoVec_apply]; dsimp only; split_ifs with h1 h2 <;> [omega; ring; ring; ring],
      Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_filter_le_fin (d := d) k₁.val (by omega),
      card_filter_eq_fin (d := d) (k₁.val + 1) hk_lt]; push_cast; ring
  · have hklt : k₁.val < k₂.val := lt_of_le_of_ne hle (fun h ↦ heq (Fin.ext h))
    simp_rw [show ∀ i : Fin d,
        cocktailNegTwoVec d k₁ (i, true) * cocktailNegTwoVec d k₂ (i, true) =
          cocktailNegTwoVec d k₁ (i, true) from fun i ↦ by
      rw [cocktailNegTwoVec_apply, cocktailNegTwoVec_apply]; dsimp only
      split_ifs <;> first | omega | ring,
      sum_cocktailNegTwoVec_parts, mul_zero]

/-- Pairwise orthogonality and squared norm `2` of `cocktailZeroVec d`. -/
theorem dotProduct_cocktailZeroVec (d : ℕ) (i j : Fin d) :
    cocktailZeroVec d i ⬝ᵥ cocktailZeroVec d j = if i = j then 2 else 0 := by
  rw [dotProduct, Fintype.sum_prod_type]; by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, cocktailZeroVec_apply, Fintype.sum_bool]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; norm_num
  · simp only [hij, ↓reduceIte]; exact Finset.sum_eq_zero fun r _ ↦ by
      by_cases hri : r = i <;> simp [cocktailZeroVec_apply, hri, hij]

/-- Cross orthogonality: `cocktailTopVec d ⬝ᵥ cocktailNegTwoVec d k = 0`. -/
@[simp] theorem dotProduct_cocktailTopVec_cocktailNegTwoVec (d : ℕ) (k : Fin (d - 1)) :
    cocktailTopVec d ⬝ᵥ cocktailNegTwoVec d k = 0 := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp only [cocktailTopVec_apply, one_mul, Fintype.sum_bool]
  simp_rw [show ∀ j, cocktailNegTwoVec d k (j, false) = cocktailNegTwoVec d k (j, true) from
    fun _ ↦ rfl, ← two_mul, ← Finset.mul_sum, sum_cocktailNegTwoVec_parts, mul_zero]

/-- Cross orthogonality: `cocktailTopVec d ⬝ᵥ cocktailZeroVec d i = 0`. -/
@[simp] theorem dotProduct_cocktailTopVec_cocktailZeroVec (d : ℕ) (i : Fin d) :
    cocktailTopVec d ⬝ᵥ cocktailZeroVec d i = 0 := by
  rw [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun r _ ↦ by
    by_cases hri : r = i <;> simp [cocktailTopVec_apply, cocktailZeroVec_apply, hri]

/-- Cross orthogonality: `cocktailNegTwoVec d k ⬝ᵥ cocktailZeroVec d i = 0`. -/
@[simp] theorem dotProduct_cocktailNegTwoVec_cocktailZeroVec (d : ℕ) (k : Fin (d - 1))
    (i : Fin d) : cocktailNegTwoVec d k ⬝ᵥ cocktailZeroVec d i = 0 := by
  rw [dotProduct, Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [Fintype.sum_bool, show cocktailNegTwoVec d k (r, false) =
    cocktailNegTwoVec d k (r, true) from rfl]
  by_cases hri : r = i <;> simp [cocktailZeroVec_apply, hri]

/-- Eigenvalue label for the orthonormal eigenbasis of `cocktailPartyGraph d`. -/
def cocktailPartyEigenvalue (d : ℕ) : Unit ⊕ Fin (d - 1) ⊕ Fin d → ℝ :=
  Sum.elim (fun _ ↦ 2 * ((d : ℝ) - 1)) (Sum.elim (fun _ ↦ (-2 : ℝ)) (fun _ ↦ (0 : ℝ)))

/-- Evaluation of `SimpleGraph.cocktailPartyEigenvalue` on the top block. -/
@[simp, grind =] theorem cocktailPartyEigenvalue_inl (d : ℕ) (u : Unit) :
    cocktailPartyEigenvalue d (Sum.inl u) = 2 * ((d : ℝ) - 1) := rfl

/-- Evaluation of `SimpleGraph.cocktailPartyEigenvalue` on the `(-2)` block. -/
@[simp, grind =] theorem cocktailPartyEigenvalue_inr_inl (d : ℕ) (k : Fin (d - 1)) :
    cocktailPartyEigenvalue d (Sum.inr (Sum.inl k)) = -2 := rfl

/-- Evaluation of `SimpleGraph.cocktailPartyEigenvalue` on the `0` block. -/
@[simp, grind =] theorem cocktailPartyEigenvalue_inr_inr (d : ℕ) (i : Fin d) :
    cocktailPartyEigenvalue d (Sum.inr (Sum.inr i)) = 0 := rfl

/-- Explicit orthonormal eigenbasis of `cocktailPartyGraph d` (`1 ≤ d`) indexed by the three
spectral blocks `Unit ⊕ Fin (d - 1) ⊕ Fin d`. -/
noncomputable def cocktailPartyEigenbasis (d : ℕ) (hd : 1 ≤ d) :
    OrthonormalBasis (Unit ⊕ Fin (d - 1) ⊕ Fin d) ℝ (EuclideanSpace ℝ (Fin d × Bool)) :=
  let v : Unit ⊕ Fin (d - 1) ⊕ Fin d → EuclideanSpace ℝ (Fin d × Bool) := Sum.elim
    (fun _ ↦ (1 / Real.sqrt (2 * (d : ℝ))) • WithLp.toLp 2 (cocktailTopVec d))
    (Sum.elim (fun k ↦ (1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) •
      WithLp.toLp 2 (cocktailNegTwoVec d k))
      (fun i ↦ (1 / Real.sqrt 2) • WithLp.toLp 2 (cocktailZeroVec d i)))
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro s t; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hinner : ∀ (a b : ℝ) (u w : Fin d × Bool → ℝ),
        inner ℝ (a • WithLp.toLp 2 u) (b • WithLp.toLp 2 w) = a * b * (u ⬝ᵥ w) :=
      fun _ _ _ _ ↦ by
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
          EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; ring
    have hcross : ∀ (a b : ℝ) (u w : Fin d × Bool → ℝ), u ⬝ᵥ w = 0 →
        inner ℝ (a • WithLp.toLp 2 u) (b • WithLp.toLp 2 w) = 0 :=
      fun _ _ _ _ h ↦ by simp [hinner, h]
    rcases s with ⟨⟩ | (k₁ | i₁) <;> rcases t with ⟨⟩ | (k₂ | i₂) <;>
      try exact hcross _ _ _ _ (by first | simp | (rw [dotProduct_comm]; simp))
    · simp only [v, Sum.elim_inl, hinner, dotProduct_cocktailTopVec, ↓reduceIte]
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]; field_simp [hd_pos.ne']
    · simp only [v, Sum.elim_inr, Sum.elim_inl, hinner, dotProduct_cocktailNegTwoVec,
        Sum.inr.injEq, Sum.inl.injEq]
      by_cases hk : k₁ = k₂ <;> [subst hk; simp [hk]]
      have hpos : (0 : ℝ) < 2 * ((k₁.val : ℝ) + 1) * ((k₁.val : ℝ) + 2) := by positivity
      simp only [↓reduceIte, one_div_mul_one_div, Real.mul_self_sqrt hpos.le]
      field_simp [hpos.ne']
    · simp only [v, Sum.elim_inr, hinner, dotProduct_cocktailZeroVec, Sum.inr.injEq]
      by_cases hi : i₁ = i₂ <;> [subst hi; simp [hi]]
      simp only [↓reduceIte, one_div_mul_one_div]; norm_num
  OrthonormalBasis.mk hv_ortho (hv_ortho.linearIndependent.span_eq_top_of_card_eq_finrank' (by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      finrank_euclideanSpace, Fintype.card_prod, Fintype.card_bool]; omega)).ge

/-- Evaluation of `SimpleGraph.cocktailPartyEigenbasis` on the top block `Sum.inl u`. -/
@[simp] theorem cocktailPartyEigenbasis_inl (d : ℕ) (hd : 1 ≤ d) (u : Unit) :
    cocktailPartyEigenbasis d hd (Sum.inl u) =
      (1 / Real.sqrt (2 * (d : ℝ))) • WithLp.toLp 2 (cocktailTopVec d) := by
  dsimp [cocktailPartyEigenbasis]; rw [OrthonormalBasis.coe_mk]; rfl

/-- Evaluation of `SimpleGraph.cocktailPartyEigenbasis` on the `(-2)` Helmert block. -/
@[simp] theorem cocktailPartyEigenbasis_inr_inl (d : ℕ) (hd : 1 ≤ d) (k : Fin (d - 1)) :
    cocktailPartyEigenbasis d hd (Sum.inr (Sum.inl k)) =
      (1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * ((k.val : ℝ) + 2))) •
        WithLp.toLp 2 (cocktailNegTwoVec d k) := by
  dsimp [cocktailPartyEigenbasis]; rw [OrthonormalBasis.coe_mk]; rfl

/-- Evaluation of `SimpleGraph.cocktailPartyEigenbasis` on the `0` pair-difference block. -/
@[simp] theorem cocktailPartyEigenbasis_inr_inr (d : ℕ) (hd : 1 ≤ d) (i : Fin d) :
    cocktailPartyEigenbasis d hd (Sum.inr (Sum.inr i)) =
      (1 / Real.sqrt 2) • WithLp.toLp 2 (cocktailZeroVec d i) := by
  dsimp [cocktailPartyEigenbasis]; rw [OrthonormalBasis.coe_mk]; rfl

/-- Eigenvector equation for every basis vector of `SimpleGraph.cocktailPartyEigenbasis`. -/
theorem adjMatrix_mulVec_cocktailPartyEigenbasis (d : ℕ) (hd : 1 ≤ d)
    (s : Unit ⊕ Fin (d - 1) ⊕ Fin d) :
    (cocktailPartyGraph d).adjMatrix ℝ *ᵥ ⇑(cocktailPartyEigenbasis d hd s) =
      cocktailPartyEigenvalue d s • ⇑(cocktailPartyEigenbasis d hd s) := by
  rcases s with ⟨⟩ | (k | i)
  · rw [cocktailPartyEigenbasis_inl, cocktailPartyEigenvalue_inl]
    exact adjMatrix_mulVec_smul_euclidean _ _ _ _ (adjMatrix_mulVec_cocktailTopVec d)
  · rw [cocktailPartyEigenbasis_inr_inl, cocktailPartyEigenvalue_inr_inl]
    exact adjMatrix_mulVec_smul_euclidean _ _ _ _ (adjMatrix_mulVec_cocktailNegTwoVec d k)
  · rw [cocktailPartyEigenbasis_inr_inr, cocktailPartyEigenvalue_inr_inr]
    exact adjMatrix_mulVec_smul_euclidean _ _ _ _ (adjMatrix_mulVec_cocktailZeroVec d i)

private lemma cocktail_eigenvalue_top_iff {d : ℕ} (hd : 2 ≤ d)
    (s : Unit ⊕ Fin (d - 1) ⊕ Fin d) :
    cocktailPartyEigenvalue d s = 2 * ((d : ℝ) - 1) ↔ s = Sum.inl () := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases s with ⟨⟩ | (k | i) <;> simp <;> linarith

private lemma cocktail_eigenvalue_neg_two_iff {d : ℕ} (hd : 2 ≤ d)
    (s : Unit ⊕ Fin (d - 1) ⊕ Fin d) :
    cocktailPartyEigenvalue d s = -2 ↔ ∃ k : Fin (d - 1), s = Sum.inr (Sum.inl k) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases s with ⟨⟩ | (k | i) <;>
    [(simp; linarith); exact ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ rfl⟩; simp]

private lemma cocktail_eigenvalue_zero_iff {d : ℕ} (hd : 2 ≤ d)
    (s : Unit ⊕ Fin (d - 1) ⊕ Fin d) :
    cocktailPartyEigenvalue d s = 0 ↔ ∃ i : Fin d, s = Sum.inr (Sum.inr i) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rcases s with ⟨⟩ | (k | i) <;>
    [(simp; linarith); simp; exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ rfl⟩]

/-- For `2 ≤ d`, the top eigenspace of `cocktailPartyGraph d` is `Submodule.span ℝ {1}`. -/
theorem adjEuclideanEigenspace_cocktailPartyGraph_top {d : ℕ} (hd : 2 ≤ d) :
    (cocktailPartyGraph d).adjEuclideanEigenspace (2 * ((d : ℝ) - 1)) =
      Submodule.span ℝ {WithLp.toLp 2 (cocktailTopVec d)} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  simpa [Set.range_const] using eigenspace_eq_span_range_of_orthonormalBasis (cocktailPartyGraph d)
    (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)) (2 * ((d : ℝ) - 1))
    (fun _ : Unit ↦ Sum.inl ()) (fun _ ↦ WithLp.toLp 2 (cocktailTopVec d))
    (fun _ ↦ 1 / Real.sqrt (2 * (d : ℝ))) (fun _ ↦ by positivity)
    (fun u ↦ cocktailPartyEigenbasis_inl d (by omega) u)
    (fun s ↦ by simp [cocktail_eigenvalue_top_iff hd])

/-- Membership characterization of the top eigenspace of `cocktailPartyGraph d` (`2 ≤ d`). -/
theorem mem_adjEuclideanEigenspace_cocktailPartyGraph_top {d : ℕ} (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d × Bool)) :
    v ∈ (cocktailPartyGraph d).adjEuclideanEigenspace (2 * ((d : ℝ) - 1)) ↔
      ∃ c : ℝ, ∀ u : Fin d × Bool, v u = c := by
  rw [adjEuclideanEigenspace_cocktailPartyGraph_top hd, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun u ↦ by simpa using congrArg (· u) hc.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by ext u; simp [hc u]⟩⟩

/-- Membership characterization of the `(-2)`-eigenspace of `cocktailPartyGraph d` (`2 ≤ d`). -/
theorem mem_adjEuclideanEigenspace_cocktailPartyGraph_neg_two_iff {d : ℕ} (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d × Bool)) :
    v ∈ (cocktailPartyGraph d).adjEuclideanEigenspace (-2) ↔
      (∀ i : Fin d, v (i, true) = v (i, false)) ∧ ∑ i : Fin d, v (i, true) = 0 := by
  rw [mem_adjEuclideanEigenspace_iff]; refine ⟨fun hv ↦ ?_, fun ⟨hsym, hsum⟩ ↦ ?_⟩
  · have hsym : ∀ i : Fin d, v (i, true) = v (i, false) := fun i ↦ by
      have ht := congrFun hv (i, true); have hf := congrFun hv (i, false)
      simp only [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul] at ht hf
      linarith
    refine ⟨hsym, ?_⟩; have hi0 := congrFun hv (⟨0, by omega⟩, true)
    simp only [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul] at hi0
    have hsum2 : ∑ j : Fin d, (v (j, true) + v (j, false)) = 2 * ∑ j : Fin d, v (j, true) := by
      simp_rw [← hsym, ← two_mul, ← Finset.mul_sum]
    rw [hsum2, ← hsym] at hi0; linarith
  · ext ⟨i, b⟩; rw [adjMatrix_mulVec_cocktailPartyGraph_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [← hsym, ← two_mul, ← Finset.mul_sum, hsum, mul_zero]
    cases b <;> simp [hsym i]

/-- Membership characterization of the `0`-eigenspace of `cocktailPartyGraph d` (`2 ≤ d`). -/
theorem mem_adjEuclideanEigenspace_cocktailPartyGraph_zero_iff {d : ℕ} (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d × Bool)) :
    v ∈ (cocktailPartyGraph d).adjEuclideanEigenspace 0 ↔
      ∀ i : Fin d, v (i, true) + v (i, false) = 0 := by
  rw [mem_adjEuclideanEigenspace_iff]; refine ⟨fun hv ↦ ?_, fun hpair ↦ ?_⟩
  · set S := ∑ j : Fin d, (v (j, true) + v (j, false))
    have hrow : ∀ i : Fin d, S = v (i, true) + v (i, false) := fun i ↦ by
      have hi := congrFun hv (i, true)
      rw [adjMatrix_mulVec_cocktailPartyGraph_apply, zero_smul, Pi.zero_apply] at hi; linarith
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrow i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hS0 : S = 0 := mul_left_cancel₀ (by linarith : (d : ℝ) - 1 ≠ 0) (by linarith)
    intro i; rw [← hrow i, hS0]
  · ext ⟨i, b⟩; rw [adjMatrix_mulVec_cocktailPartyGraph_apply, zero_smul, Pi.zero_apply]
    simp [hpair]

/-- For `2 ≤ d`, the `(-2)`-eigenspace of `cocktailPartyGraph d` is spanned by the Helmert vectors
`cocktailNegTwoVec d k`. -/
theorem adjEuclideanEigenspace_cocktailPartyGraph_neg_two_eq_span {d : ℕ} (hd : 2 ≤ d) :
    (cocktailPartyGraph d).adjEuclideanEigenspace (-2) = Submodule.span ℝ
      (Set.range fun k : Fin (d - 1) ↦ WithLp.toLp 2 (cocktailNegTwoVec d k)) :=
  eigenspace_eq_span_range_of_orthonormalBasis (cocktailPartyGraph d)
    (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)) (-2)
    (fun k ↦ Sum.inr (Sum.inl k)) (fun k ↦ WithLp.toLp 2 (cocktailNegTwoVec d k))
    (fun k ↦ 1 / Real.sqrt (2 * ((k.val : ℝ) + 1) * ((k.val : ℝ) + 2)))
    (fun _ ↦ by positivity) (cocktailPartyEigenbasis_inr_inl d (by omega))
    (cocktail_eigenvalue_neg_two_iff hd)

/-- For `2 ≤ d`, the `0`-eigenspace of `cocktailPartyGraph d` is spanned by the pair-difference
vectors `cocktailZeroVec d i`. -/
theorem adjEuclideanEigenspace_cocktailPartyGraph_zero_eq_span {d : ℕ} (hd : 2 ≤ d) :
    (cocktailPartyGraph d).adjEuclideanEigenspace 0 =
      Submodule.span ℝ (Set.range fun i : Fin d ↦ WithLp.toLp 2 (cocktailZeroVec d i)) :=
  eigenspace_eq_span_range_of_orthonormalBasis (cocktailPartyGraph d)
    (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)) 0 (fun i ↦ Sum.inr (Sum.inr i))
    (fun i ↦ WithLp.toLp 2 (cocktailZeroVec d i)) (fun _ ↦ 1 / Real.sqrt 2)
    (fun _ ↦ by positivity) (cocktailPartyEigenbasis_inr_inr d (by omega))
    (cocktail_eigenvalue_zero_iff hd)

/-- For `2 ≤ d`, any scalar `θ ∉ {2 * (d - 1), -2, 0}` has trivial eigenspace in
`cocktailPartyGraph d`. -/
theorem adjEuclideanEigenspace_cocktailPartyGraph_eq_bot {d : ℕ} (hd : 2 ≤ d) {θ : ℝ}
    (h1 : θ ≠ 2 * ((d : ℝ) - 1)) (h2 : θ ≠ -2) (h3 : θ ≠ 0) :
    (cocktailPartyGraph d).adjEuclideanEigenspace θ = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_eigenspace_eq_card_of_orthonormalBasis
    (cocktailPartyGraph d) (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)), Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro (⟨⟩ | k | i) _ hs <;> [exact h1 hs.symm; exact h2 hs.symm; exact h3 hs.symm]

/-- Exact `finrank` of the top eigenspace `2 * (d - 1)` of `cocktailPartyGraph d` (`2 ≤ d`). -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_top {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ
      ((cocktailPartyGraph d).adjEuclideanEigenspace (2 * ((d : ℝ) - 1))) = 1 := by
  rw [adjEuclideanEigenspace_cocktailPartyGraph_top hd]; refine finrank_span_singleton fun h ↦ ?_
  simpa using congrArg
    (fun x : EuclideanSpace ℝ (Fin d × Bool) ↦ x (⟨0, by omega⟩, true)) h

/-- Exact `finrank` of the `(-2)`-eigenspace of `cocktailPartyGraph d` (`2 ≤ d`): `d - 1`. -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_neg_two {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ ((cocktailPartyGraph d).adjEuclideanEigenspace (-2)) = d - 1 := by
  simpa using finrank_eigenspace_eq_card_of_inj (cocktailPartyGraph d)
    (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)) (-2)
    (fun k : Fin (d - 1) ↦ Sum.inr (Sum.inl k)) (fun _ _ h ↦ by simpa using h)
    (cocktail_eigenvalue_neg_two_iff hd)

/-- Exact `finrank` of the `0`-eigenspace of `cocktailPartyGraph d` (`2 ≤ d`): `d`. -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_zero {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ ((cocktailPartyGraph d).adjEuclideanEigenspace 0) = d := by
  simpa using finrank_eigenspace_eq_card_of_inj (cocktailPartyGraph d)
    (cocktailPartyEigenbasis d (by omega)) (cocktailPartyEigenvalue d)
    (adjMatrix_mulVec_cocktailPartyEigenbasis d (by omega)) 0
    (fun i : Fin d ↦ Sum.inr (Sum.inr i)) (fun _ _ h ↦ by simpa using h)
    (cocktail_eigenvalue_zero_iff hd)

/-- Characterization of the real spectrum of `cocktailPartyGraph d` (`2 ≤ d`). -/
theorem mem_roots_charpoly_cocktailPartyGraph_iff {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) :
    θ ∈ ((cocktailPartyGraph d).adjMatrix ℝ).charpoly.roots ↔
      θ = 2 * ((d : ℝ) - 1) ∨ θ = -2 ∨ θ = 0 := by
  rw [← Multiset.mem_toFinset]; refine ⟨fun hmem ↦ ?_, fun h ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact ((cocktailPartyGraph d).adjEuclideanEigenspace_eq_bot_iff θ).mp
      (adjEuclideanEigenspace_cocktailPartyGraph_eq_bot hd hno.1 hno.2.1 hno.2.2) hmem
  · rcases h with rfl | rfl | rfl <;>
      refine mem_roots_charpoly_of_pos_finrank (cocktailPartyGraph d)
        (by simp only [finrank_adjEuclideanEigenspace_cocktailPartyGraph_top hd,
              finrank_adjEuclideanEigenspace_cocktailPartyGraph_neg_two hd,
              finrank_adjEuclideanEigenspace_cocktailPartyGraph_zero hd]; omega)

end CocktailPartySpectra

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private lemma two_mul_cos_two_pi_div_three : 2 * Real.cos (2 * Real.pi / 3) = -1 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

/-- Concrete `[Nontrivial]` witness on `cycleGraph 3` (`K₃`): `2` has multiplicity `1`. -/
theorem finrank_adjEuclideanEigenspace_cycleGraph_three_two :
    Module.finrank ℝ ((cycleGraph 3).adjEuclideanEigenspace 2) = 1 :=
  finrank_adjEuclideanEigenspace_cycleGraph_two (by omega)

/-- Concrete `[Nontrivial]` witness on `cycleGraph 3` (`K₃`): `-1` has multiplicity `2`. -/
theorem finrank_adjEuclideanEigenspace_cycleGraph_three_neg_one :
    Module.finrank ℝ ((cycleGraph 3).adjEuclideanEigenspace (-1)) = 2 := by
  rw [show (-1 : ℝ) = 2 * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) by
    simpa [one_div] using by linarith [two_mul_cos_two_pi_div_three]]
  exact finrank_adjEuclideanEigenspace_cycleGraph_cos (by omega) le_rfl (by omega)

/-- Concrete `[Nontrivial]` negative witness on `cycleGraph 3`: `0` is not an eigenvalue. -/
theorem adjEuclideanEigenspace_cycleGraph_three_zero :
    (cycleGraph 3).adjEuclideanEigenspace 0 = ⊥ := by
  rw [← Submodule.finrank_eq_zero, finrank_adjEuclideanEigenspace_cycleGraph (by omega),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ heq; fin_cases k <;> (simp only [cycleFourierFreq_apply] at heq; norm_num at heq) <;>
    linarith [two_mul_cos_two_pi_div_three]

/-- Concrete `[Nontrivial]` witness on `hypercubeGraph 2` (`Q₂`): `0` has multiplicity `2`. -/
theorem finrank_adjEuclideanEigenspace_hypercubeGraph_two_zero :
    Module.finrank ℝ ((hypercubeGraph 2).adjEuclideanEigenspace 0) = 2 := by
  rw [show (0 : ℝ) = ((2 : ℕ) : ℝ) - 2 * ((1 : ℕ) : ℝ) by norm_num,
    finrank_adjEuclideanEigenspace_hypercubeGraph_slice 2 1]; norm_num

/-- Concrete `[Nontrivial]` negative witness on `hypercubeGraph 2`: `1` is not an eigenvalue. -/
theorem adjEuclideanEigenspace_hypercubeGraph_two_one :
    (hypercubeGraph 2).adjEuclideanEigenspace 1 = ⊥ :=
  adjEuclideanEigenspace_hypercubeGraph_eq_bot fun i hi ↦ by interval_cases i <;> norm_num

/-- Concrete `[Nontrivial]` witness on `cocktailPartyGraph 2`: `-2` has multiplicity `1`. -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_two_neg_two :
    Module.finrank ℝ ((cocktailPartyGraph 2).adjEuclideanEigenspace (-2)) = 1 :=
  finrank_adjEuclideanEigenspace_cocktailPartyGraph_neg_two (by omega)

/-- Concrete `[Nontrivial]` witness on `cocktailPartyGraph 3`: `-2` has multiplicity `2`. -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_three_neg_two :
    Module.finrank ℝ ((cocktailPartyGraph 3).adjEuclideanEigenspace (-2)) = 2 :=
  finrank_adjEuclideanEigenspace_cocktailPartyGraph_neg_two (by omega)

/-- Concrete `[Nontrivial]` witness on `cocktailPartyGraph 3`: `0` has multiplicity `3`. -/
theorem finrank_adjEuclideanEigenspace_cocktailPartyGraph_three_zero :
    Module.finrank ℝ ((cocktailPartyGraph 3).adjEuclideanEigenspace 0) = 3 :=
  finrank_adjEuclideanEigenspace_cocktailPartyGraph_zero (by omega)

/-- Concrete `[Nontrivial]` negative witness on `cocktailPartyGraph 3`: `2` is not an eigenvalue. -/
theorem adjEuclideanEigenspace_cocktailPartyGraph_three_two :
    (cocktailPartyGraph 3).adjEuclideanEigenspace 2 = ⊥ :=
  adjEuclideanEigenspace_cocktailPartyGraph_eq_bot (by omega)
    (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end SimpleGraph
