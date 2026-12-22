module

public import PaperLib.Combinatorics.ChipFiring.LeastAction
public import PaperLib.Probability.MarkovChain.AbsorbingMarkovChain.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Engel's Stochastic Abacus and Pass-the-Buck Absorbing Markov Chains

This module develops Engel's stochastic abacus (chip-firing with sink absorption) and the
Pass-the-Buck absorbing Markov chain on finite simple graphs `G : SimpleGraph V`, following
Engel (1976), Propp (2018), Snell (2009), Torrence (2019), Kemeny–Snell (1976), and
Björner–Lovász–Shor (1991):

1. **Augmented Laplacian `I + L_G` and discrete maximum principle**: `SimpleGraph.augLaplacian`,
   matrix-vector action, symmetry, column sums, discrete maximum principle on arbitrary finite
   simple graphs (even disconnected) over `ℝ` and `ℤ`, invertibility over `ℝ` and `ℚ`, entrywise
   non-negativity and strict diagonal positivity of `(G.augLaplacian ℝ)⁻¹`, and isomorphism
   equivariance.
2. **Pass-the-Buck absorbing Markov chain**: block pair `(G.passTheBuckQ, G.passTheBuckR)`,
   one-step contraction (`isAbsorbingBlock_passTheBuck`), absorption probability matrix
   `G.passTheBuckWinMatrix = (G.augLaplacian ℝ)⁻¹`, symmetry `passTheBuckWinProb_symm`,
   path-measure bridge `markovChainLaw_passTheBuck_hittingAfter_eq`, and linear-system
   characterization `passTheBuckWinProb_eq_div_sum_of_augLaplacian_mulVec`.
3. **Engel's stochastic abacus dynamics**: `G.criticalLoading`, single-step and sequential
   abacus firing (`G.abacusFire`, `G.abacusFireSeq`, `G.IsLegalAbacusFire`, `G.IsLegalAbacusSeq`,
   `G.IsAbacusStable`), sink-drain conservation, least action principle `abacus_least_action`,
   confluence (`G.abacusStabilize`, `G.abacusOdometer`), abelian additivity, and step-by-step
   chip addition (`G.abacusStepConfig`, `G.abacusStepSinks`).
4. **Minimal restoration vector and Engel's fundamental theorem**: `G.IsRestorationVector`,
   existence and uniqueness of the minimal restoration vector `G.abacusRestoration` and period
   `G.restorationTotal`, scaling classification, exact periodicity of return to critical loading,
   Engel's theorem `passTheBuckWinProb_eq_abacusRestoration` and
   `markovChainLaw_passTheBuck_eq_abacusRestoration`, isomorphism equivariance, and concrete
   witnesses on `pathGraph 2` and `completeGraph (Fin 3)`.

## References

* Kenneth Levasseur, *"Pass the Buck" on a Rooted Tree*, arXiv:2101.02572 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset Matrix ProbabilityTheory
open scoped ENNReal

/-! ### 1. Augmented Laplacian and Discrete Maximum Principle -/

section AugLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The augmented graph Laplacian `I + L_G` of `G` over a commutative ring `R`. -/
def augLaplacian (R : Type*) [CommRing R] : Matrix V V R := 1 + G.lapMatrix R

/-- Definitional equation for `SimpleGraph.augLaplacian`. -/
theorem augLaplacian_def (R : Type*) [CommRing R] :
    G.augLaplacian R = 1 + G.lapMatrix R := by rfl

/-- Entrywise evaluation of `SimpleGraph.augLaplacian`. -/
@[simp, grind =]
theorem augLaplacian_apply (R : Type*) [CommRing R] (u v : V) :
    G.augLaplacian R u v =
      if u = v then (G.degree u : R) + 1 else if G.Adj u v then -1 else 0 := by
  rw [augLaplacian_def, Matrix.add_apply, Matrix.one_apply, lapMatrix, Matrix.sub_apply,
    degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp [add_comm]
  · simp only [huv, ↓reduceIte, zero_add, zero_sub]; split_ifs <;> simp

/-- Diagonal entry of `SimpleGraph.augLaplacian`. -/
theorem augLaplacian_apply_self (R : Type*) [CommRing R] (v : V) :
    G.augLaplacian R v v = (G.degree v : R) + 1 := by simp

variable {G} in
/-- Off-diagonal adjacent entry of `SimpleGraph.augLaplacian`. -/
theorem augLaplacian_apply_of_adj (R : Type*) [CommRing R] {u v : V} (hadj : G.Adj u v) :
    G.augLaplacian R u v = -1 := by simp [hadj.ne, hadj]

variable {G} in
/-- Off-diagonal non-adjacent entry of `SimpleGraph.augLaplacian`. -/
theorem augLaplacian_apply_of_ne_not_adj (R : Type*) [CommRing R] {u v : V} (hne : u ≠ v)
    (hnadj : ¬ G.Adj u v) : G.augLaplacian R u v = 0 := by simp [hne, hnadj]

/-- Coordinatewise action of `G.augLaplacian R` on a vector `vec`. -/
theorem augLaplacian_mulVec_apply (R : Type*) [CommRing R] (v : V) (vec : V → R) :
    (G.augLaplacian R *ᵥ vec) v =
      ((G.degree v : R) + 1) * vec v - ∑ u ∈ G.neighborFinset v, vec u := by
  rw [augLaplacian_def, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    G.lapMatrix_mulVec_apply]; ring

/-- Difference-sum formula for the coordinatewise action of `G.augLaplacian R`. -/
theorem augLaplacian_mulVec_apply_diff (R : Type*) [CommRing R] (v : V) (vec : V → R) :
    (G.augLaplacian R *ᵥ vec) v = vec v + ∑ u ∈ G.neighborFinset v, (vec v - vec u) := by
  rw [augLaplacian_def, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply,
    G.lapMatrix_mulVec_apply']

/-- The augmented Laplacian `G.augLaplacian R` is symmetric. -/
theorem augLaplacian_isSymm (R : Type*) [CommRing R] : (G.augLaplacian R).IsSymm := by
  rw [augLaplacian_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one,
    (G.isSymm_lapMatrix R).eq]

/-- Summing `G.augLaplacian R *ᵥ vec` over all vertices recovers `∑ v, vec v`. -/
theorem sum_augLaplacian_mulVec (R : Type*) [CommRing R] (vec : V → R) :
    ∑ v : V, (G.augLaplacian R *ᵥ vec) v = ∑ v : V, vec v := by
  have hsumL : ∑ v : V, (G.lapMatrix R *ᵥ vec) v = 0 := by
    have hdot : (1 : V → R) ⬝ᵥ (G.lapMatrix R *ᵥ vec) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix R).eq,
        G.lapMatrix_mulVec_one_eq_zero R, zero_dotProduct]
    simpa [dotProduct] using hdot
  simp [augLaplacian_def, Matrix.add_mulVec, Matrix.one_mulVec, Finset.sum_add_distrib, hsumL]

/-- The all-ones vector is fixed by `G.augLaplacian R`. -/
theorem augLaplacian_mulVec_one (R : Type*) [CommRing R] : G.augLaplacian R *ᵥ 1 = 1 := by
  rw [augLaplacian_def, Matrix.add_mulVec, Matrix.one_mulVec, G.lapMatrix_mulVec_one_eq_zero R,
    add_zero]

private lemma nonpos_of_augLaplacian_mulVec_nonpos_ord {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {g : V → R} (hg : ∀ v : V, (G.augLaplacian R *ᵥ g) v ≤ 0) :
    ∀ v : V, g v ≤ 0 := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀, _, hv₀⟩ := Finset.univ.exists_max_image g Finset.univ_nonempty
    have hdiff : 0 ≤ ∑ u ∈ G.neighborFinset v₀, (g v₀ - g u) :=
      Finset.sum_nonneg fun u _ ↦ sub_nonneg.mpr (hv₀ u (Finset.mem_univ u))
    have hle0 := hg v₀; rw [G.augLaplacian_mulVec_apply_diff] at hle0
    exact fun v ↦ (hv₀ v (Finset.mem_univ v)).trans (le_trans (le_add_of_nonneg_right hdiff) hle0)
  · exact fun v ↦ False.elim (hV ⟨v⟩)

private lemma nonneg_of_augLaplacian_mulVec_nonneg_ord {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {g : V → R} (hg : ∀ v : V, 0 ≤ (G.augLaplacian R *ᵥ g) v) :
    ∀ v : V, 0 ≤ g v := fun v ↦ by
  have h := nonpos_of_augLaplacian_mulVec_nonpos_ord G (g := -g) fun w ↦ by
    rw [Matrix.mulVec_neg, Pi.neg_apply]; exact neg_nonpos.mpr (hg w)
  simpa using h v

private lemma eq_zero_of_augLaplacian_mulVec_eq_zero_ord {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {g : V → R} (hg : G.augLaplacian R *ᵥ g = 0) : g = 0 := by
  ext v; rw [Pi.zero_apply]
  exact le_antisymm
    (nonpos_of_augLaplacian_mulVec_nonpos_ord G (fun u ↦ by rw [hg, Pi.zero_apply]) v)
    (nonneg_of_augLaplacian_mulVec_nonneg_ord G (fun u ↦ by rw [hg, Pi.zero_apply]) v)

variable {G} in
/-- **Discrete maximum principle (non-positive form, `ℝ`).** -/
theorem nonpos_of_augLaplacian_mulVec_nonpos {g : V → ℝ}
    (hg : ∀ v : V, (G.augLaplacian ℝ *ᵥ g) v ≤ 0) : ∀ v : V, g v ≤ 0 :=
  nonpos_of_augLaplacian_mulVec_nonpos_ord G hg

variable {G} in
/-- **Discrete maximum principle (non-negative form, `ℝ`).** -/
theorem nonneg_of_augLaplacian_mulVec_nonneg {g : V → ℝ}
    (hg : ∀ v : V, 0 ≤ (G.augLaplacian ℝ *ᵥ g) v) : ∀ v : V, 0 ≤ g v :=
  nonneg_of_augLaplacian_mulVec_nonneg_ord G hg

variable {G} in
/-- Injectivity of `G.augLaplacian ℝ`: `G.augLaplacian ℝ *ᵥ g = 0 → g = 0`. -/
theorem eq_zero_of_augLaplacian_mulVec_eq_zero {g : V → ℝ}
    (hg : G.augLaplacian ℝ *ᵥ g = 0) : g = 0 :=
  eq_zero_of_augLaplacian_mulVec_eq_zero_ord G hg

variable {G} in
/-- **Discrete maximum principle (non-positive form, `ℤ`).** -/
theorem nonpos_of_augLaplacian_int_mulVec_nonpos {g : V → ℤ}
    (hg : ∀ v : V, (G.augLaplacian ℤ *ᵥ g) v ≤ 0) : ∀ v : V, g v ≤ 0 :=
  nonpos_of_augLaplacian_mulVec_nonpos_ord G hg

variable {G} in
/-- **Discrete maximum principle (non-negative form, `ℤ`).** -/
theorem nonneg_of_augLaplacian_int_mulVec_nonneg {g : V → ℤ}
    (hg : ∀ v : V, 0 ≤ (G.augLaplacian ℤ *ᵥ g) v) : ∀ v : V, 0 ≤ g v :=
  nonneg_of_augLaplacian_mulVec_nonneg_ord G hg

variable {G} in
/-- Injectivity of `G.augLaplacian ℤ`: `G.augLaplacian ℤ *ᵥ g = 0 → g = 0`. -/
theorem eq_zero_of_augLaplacian_int_mulVec_eq_zero {g : V → ℤ}
    (hg : G.augLaplacian ℤ *ᵥ g = 0) : g = 0 :=
  eq_zero_of_augLaplacian_mulVec_eq_zero_ord G hg

private lemma isUnit_augLaplacian_field {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : IsUnit (G.augLaplacian K) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨g, hgne, hg0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  exact hgne (eq_zero_of_augLaplacian_mulVec_eq_zero_ord G hg0)

/-- Over `ℝ`, `G.augLaplacian ℝ` is invertible. -/
theorem isUnit_augLaplacian_real : IsUnit (G.augLaplacian ℝ) := isUnit_augLaplacian_field G

/-- Over `ℚ`, `G.augLaplacian ℚ` is invertible. -/
theorem isUnit_augLaplacian_rat : IsUnit (G.augLaplacian ℚ) := isUnit_augLaplacian_field G

/-- Every entry of `(G.augLaplacian ℝ)⁻¹` is non-negative. -/
theorem augLaplacian_inv_nonneg (u v : V) : 0 ≤ (G.augLaplacian ℝ)⁻¹ u v := by
  have hmul := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit_augLaplacian_real)
  refine nonneg_of_augLaplacian_mulVec_nonneg (G := G) (g := fun x ↦ (G.augLaplacian ℝ)⁻¹ x v)
    (fun w ↦ ?_) u
  have he : (G.augLaplacian ℝ *ᵥ fun x ↦ (G.augLaplacian ℝ)⁻¹ x v) w =
      (G.augLaplacian ℝ * (G.augLaplacian ℝ)⁻¹) w v := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [he, hmul, Matrix.one_apply]; split_ifs <;> norm_num

/-- Every diagonal entry of `(G.augLaplacian ℝ)⁻¹` is strictly positive. -/
theorem augLaplacian_inv_diag_pos (v : V) : 0 < (G.augLaplacian ℝ)⁻¹ v v := by
  refine lt_of_le_of_ne (G.augLaplacian_inv_nonneg v v) fun h0 ↦ ?_
  have hmul := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit_augLaplacian_real)
  have hsum : 0 ≤ ∑ u ∈ G.neighborFinset v, (G.augLaplacian ℝ)⁻¹ u v :=
    Finset.sum_nonneg fun u _ ↦ G.augLaplacian_inv_nonneg u v
  have hmv := G.augLaplacian_mulVec_apply ℝ v (fun w ↦ (G.augLaplacian ℝ)⁻¹ w v)
  have hdiag : (G.augLaplacian ℝ * (G.augLaplacian ℝ)⁻¹) v v =
      (G.augLaplacian ℝ *ᵥ fun w ↦ (G.augLaplacian ℝ)⁻¹ w v) v := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [← hdiag, hmul, Matrix.one_apply_eq, ← h0, mul_zero, zero_sub] at hmv; linarith

end AugLaplacian

section IsoAugLaplacian

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Graph isomorphisms intertwine `augLaplacian` matrix-vector multiplication. -/
theorem Iso.augLaplacian_mulVec (e : G ≃g G') (R : Type*) [CommRing R] (f : W → R) :
    G.augLaplacian R *ᵥ (f ∘ e) = (G'.augLaplacian R *ᵥ f) ∘ e := by
  ext v
  simp only [Function.comp_apply, G.augLaplacian_mulVec_apply, G'.augLaplacian_mulVec_apply,
    e.degree_eq v]
  congr 1
  refine Finset.sum_bij (fun u _ ↦ e u)
    (fun u hu ↦ by rw [mem_neighborFinset] at hu ⊢; exact (e.map_adj_iff).mpr hu)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, by
      rw [mem_neighborFinset] at hw ⊢; exact (e.map_adj_iff).mp (by simpa using hw),
      e.apply_symm_apply w⟩)
    (fun _ _ ↦ rfl)

end IsoAugLaplacian

/-! ### 2. Pass-the-Buck Absorbing Markov Chain -/

section PassTheBuckQ

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Transient-to-transient transition block `Q` of the Pass-the-Buck chain on `G`: from `u`,
the buck moves to each neighbor `v` with probability `1 / (deg_G(u) + 1)`. -/
noncomputable def passTheBuckQ : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then 1 / ((G.degree u : ℝ) + 1) else 0

/-- Definitional equation for `SimpleGraph.passTheBuckQ`. -/
theorem passTheBuckQ_def :
    G.passTheBuckQ =
      Matrix.of fun u v ↦ if G.Adj u v then 1 / ((G.degree u : ℝ) + 1) else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.passTheBuckQ`. -/
@[simp, grind =]
theorem passTheBuckQ_apply (u v : V) :
    G.passTheBuckQ u v = if G.Adj u v then 1 / ((G.degree u : ℝ) + 1) else 0 := by rfl

private lemma passTheBuckQ_rowSum (u : V) :
    ∑ v : V, G.passTheBuckQ u v = (G.degree u : ℝ) / ((G.degree u : ℝ) + 1) := by
  simp only [passTheBuckQ_apply, ← Finset.sum_filter]
  have hcard : (Finset.univ.filter (fun v : V ↦ G.Adj u v)).card = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]

end PassTheBuckQ

section PassTheBuck

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Transient-to-absorbing exit block `R` of the Pass-the-Buck chain on `G`: vertex `u` wins
from `u` with probability `1 / (deg_G(u) + 1)`. -/
noncomputable def passTheBuckR : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u = v then 1 / ((G.degree u : ℝ) + 1) else 0

/-- Definitional equation for `SimpleGraph.passTheBuckR`. -/
theorem passTheBuckR_def :
    G.passTheBuckR =
      Matrix.of fun u v ↦ if u = v then 1 / ((G.degree u : ℝ) + 1) else 0 := by rfl

/-- Entrywise evaluation of `SimpleGraph.passTheBuckR`. -/
@[simp, grind =]
theorem passTheBuckR_apply (u v : V) :
    G.passTheBuckR u v = if u = v then 1 / ((G.degree u : ℝ) + 1) else 0 := by rfl

/-- `(G.passTheBuckQ, G.passTheBuckR)` is an absorbing block pair with one-step contraction. -/
theorem isAbsorbingBlock_passTheBuck :
    PaperLib.Matrix.IsAbsorbingBlock G.passTheBuckQ G.passTheBuckR := by
  refine (PaperLib.Matrix.isAbsorbingBlock_iff _ _).mpr ⟨?_, fun u ↦ ⟨1, ?_⟩⟩
  · refine (PaperLib.Matrix.isStochasticMatrix_fromBlocks_iff _ _).mpr ⟨?_, ?_, ?_⟩
    · intro u v; rw [passTheBuckQ_apply]; split_ifs <;> positivity
    · intro u v; rw [passTheBuckR_apply]; split_ifs <;> positivity
    · intro u
      have hpos : (0 : ℝ) < (G.degree u : ℝ) + 1 := by positivity
      have hR : ∑ v : V, G.passTheBuckR u v = 1 / ((G.degree u : ℝ) + 1) := by
        simp [passTheBuckR_apply]
      rw [G.passTheBuckQ_rowSum u, hR, ← add_div, div_self hpos.ne']
  · have hpos : (0 : ℝ) < (G.degree u : ℝ) + 1 := by positivity
    rw [pow_one, G.passTheBuckQ_rowSum u, div_lt_one hpos]; linarith

/-- The Pass-the-Buck absorption probability matrix `(1 - G.passTheBuckQ)⁻¹ * G.passTheBuckR`. -/
noncomputable def passTheBuckWinMatrix : Matrix V V ℝ := (1 - G.passTheBuckQ)⁻¹ * G.passTheBuckR

/-- Definitional equation for `SimpleGraph.passTheBuckWinMatrix`. -/
theorem passTheBuckWinMatrix_def :
    G.passTheBuckWinMatrix = (1 - G.passTheBuckQ)⁻¹ * G.passTheBuckR := by rfl

/-- Entrywise evaluation of `SimpleGraph.passTheBuckWinMatrix`. -/
theorem passTheBuckWinMatrix_apply (r v : V) :
    G.passTheBuckWinMatrix r v = ((1 - G.passTheBuckQ)⁻¹ * G.passTheBuckR) r v := by rfl

/-- The Pass-the-Buck winning probability starting at `r` and ending at `v`. -/
noncomputable def passTheBuckWinProb (r v : V) : ℝ := G.passTheBuckWinMatrix r v

/-- Definitional equation for `SimpleGraph.passTheBuckWinProb`. -/
theorem passTheBuckWinProb_def (r v : V) :
    G.passTheBuckWinProb r v = G.passTheBuckWinMatrix r v := by rfl

/-- Entrywise evaluation of `SimpleGraph.passTheBuckWinProb`. -/
@[simp, grind =]
theorem passTheBuckWinProb_apply (r v : V) :
    G.passTheBuckWinProb r v = G.passTheBuckWinMatrix r v := by rfl

/-- The Markov transition kernel on `V ⊕ V` associated to the Pass-the-Buck block pair. -/
noncomputable def passTheBuckKernel [MeasurableSpace (V ⊕ V)]
    [MeasurableSingletonClass (V ⊕ V)] : Kernel (V ⊕ V) (V ⊕ V) :=
  Matrix.rowStochastic.toKernel
    (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
      G.isAbsorbingBlock_passTheBuck.isStochasticMatrix)

/-- Definitional equation for `SimpleGraph.passTheBuckKernel`. -/
theorem passTheBuckKernel_def [MeasurableSpace (V ⊕ V)] [MeasurableSingletonClass (V ⊕ V)] :
    G.passTheBuckKernel =
      Matrix.rowStochastic.toKernel
        (ProbabilityTheory.IsStochasticMatrix.toRowStochastic
          G.isAbsorbingBlock_passTheBuck.isStochasticMatrix) := by rfl

/-- `G.passTheBuckKernel` is a Markov kernel. -/
instance instIsMarkovKernelPassTheBuckKernel [MeasurableSpace (V ⊕ V)]
    [MeasurableSingletonClass (V ⊕ V)] : IsMarkovKernel G.passTheBuckKernel := by
  rw [passTheBuckKernel_def]; infer_instance

private lemma passTheBuckR_mul_augLaplacian :
    G.passTheBuckR * G.augLaplacian ℝ = 1 - G.passTheBuckQ := by
  ext u v; rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hsingle : ∑ w : V, G.passTheBuckR u w * G.augLaplacian ℝ w v =
      (1 / ((G.degree u : ℝ) + 1)) * G.augLaplacian ℝ u v := by
    rw [Finset.sum_eq_single u]
    · simp [passTheBuckR_apply]
    · intro w _ hwu; simp [passTheBuckR_apply, hwu.symm]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [hsingle]; have hpos : (0 : ℝ) < (G.degree u : ℝ) + 1 := by positivity
  by_cases huv : u = v
  · subst huv; simp [inv_mul_cancel₀ hpos.ne']
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

private lemma passTheBuckWinMatrix_mul_augLaplacian :
    G.passTheBuckWinMatrix * G.augLaplacian ℝ = 1 := by
  rw [passTheBuckWinMatrix_def, Matrix.mul_assoc, G.passTheBuckR_mul_augLaplacian]
  exact G.isAbsorbingBlock_passTheBuck.inv_mul_one_sub

/-- The Pass-the-Buck winning matrix equals `(G.augLaplacian ℝ)⁻¹`. -/
theorem passTheBuckWinMatrix_eq_augLaplacian_inv :
    G.passTheBuckWinMatrix = (G.augLaplacian ℝ)⁻¹ :=
  (Matrix.inv_eq_left_inv G.passTheBuckWinMatrix_mul_augLaplacian).symm

/-- Right-inverse identity `G.augLaplacian ℝ * G.passTheBuckWinMatrix = 1`. -/
theorem augLaplacian_mul_passTheBuckWinMatrix :
    G.augLaplacian ℝ * G.passTheBuckWinMatrix = 1 := by
  rw [G.passTheBuckWinMatrix_eq_augLaplacian_inv]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit_augLaplacian_real)

/-- The Pass-the-Buck winning matrix is symmetric. -/
theorem passTheBuckWinMatrix_isSymm : G.passTheBuckWinMatrix.IsSymm := by
  rw [G.passTheBuckWinMatrix_eq_augLaplacian_inv, Matrix.IsSymm, Matrix.transpose_nonsing_inv,
    (G.augLaplacian_isSymm ℝ).eq]

/-- Pass-the-Buck winning probabilities are symmetric: `P_r(win v) = P_v(win r)`. -/
theorem passTheBuckWinProb_symm (r v : V) :
    G.passTheBuckWinProb r v = G.passTheBuckWinProb v r := by
  rw [passTheBuckWinProb_apply, passTheBuckWinProb_apply]
  exact congrFun (congrFun G.passTheBuckWinMatrix_isSymm.eq v) r

/-- Every Pass-the-Buck winning probability is non-negative. -/
theorem passTheBuckWinProb_nonneg (r v : V) : 0 ≤ G.passTheBuckWinProb r v := by
  rw [passTheBuckWinProb_apply, passTheBuckWinMatrix_def]
  exact G.isAbsorbingBlock_passTheBuck.inv_one_sub_mul_nonneg r v

/-- Starting at `r`, vertex `r` wins Pass-the-Buck with strictly positive probability. -/
theorem passTheBuckWinProb_self_pos (r : V) : 0 < G.passTheBuckWinProb r r := by
  rw [passTheBuckWinProb_apply, G.passTheBuckWinMatrix_eq_augLaplacian_inv]
  exact G.augLaplacian_inv_diag_pos r

/-- Starting from any vertex `r`, the Pass-the-Buck winning probabilities sum to `1`. -/
theorem sum_passTheBuckWinProb (r : V) : ∑ v : V, G.passTheBuckWinProb r v = 1 := by
  have h := congrFun G.isAbsorbingBlock_passTheBuck.inv_one_sub_mul_mulVec_one r
  simpa [passTheBuckWinProb_apply, passTheBuckWinMatrix_def, Matrix.mulVec, dotProduct] using h

/-- **Path-measure Pass-the-Buck hitting probability.** Under `markovChainLaw` starting at
`Sum.inl r`, the event of eventually hitting `Sum.inr v` has measure
`ENNReal.ofReal (G.passTheBuckWinProb r v)`. -/
theorem markovChainLaw_passTheBuck_hittingAfter_eq [MeasurableSpace (V ⊕ V)]
    [MeasurableSingletonClass (V ⊕ V)] (r v : V) :
    TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (Sum.inl r)) G.passTheBuckKernel
        {ω : ℕ → V ⊕ V | Function.hittingAfter ω {Sum.inr v} 0 ≠ ⊤} =
      ENNReal.ofReal (G.passTheBuckWinProb r v) := by
  rw [passTheBuckWinProb_apply, passTheBuckWinMatrix_def]
  simpa only [passTheBuckKernel_def] using
    G.isAbsorbingBlock_passTheBuck.markovChainLaw_hittingAfter_inr_eq r v

variable {G} in
/-- Solving `(I + L_G) f = N e_r` with `N ≠ 0` gives `N = ∑ w, f w` and
`G.passTheBuckWinProb r v = f v / ∑ w, f w`. -/
theorem passTheBuckWinProb_eq_div_sum_of_augLaplacian_mulVec {r : V} {f : V → ℝ} {N : ℝ}
    (hf : G.augLaplacian ℝ *ᵥ f = N • Pi.single r 1) (hN : N ≠ 0) :
    N = ∑ w : V, f w ∧ ∀ v : V, G.passTheBuckWinProb r v = f v / ∑ w : V, f w := by
  have hsum : ∑ w : V, f w = N := by
    calc ∑ w : V, f w = ∑ w : V, (G.augLaplacian ℝ *ᵥ f) w := (G.sum_augLaplacian_mulVec ℝ f).symm
      _ = ∑ w : V, (N • (Pi.single r 1 : V → ℝ)) w := by rw [hf]
      _ = N := by simp [← Finset.mul_sum]
  refine ⟨hsum.symm, fun v ↦ ?_⟩
  have hvec : f = G.passTheBuckWinMatrix *ᵥ (N • Pi.single r 1) := by
    calc f = (G.passTheBuckWinMatrix * G.augLaplacian ℝ) *ᵥ f := by
          rw [G.passTheBuckWinMatrix_mul_augLaplacian, Matrix.one_mulVec]
      _ = G.passTheBuckWinMatrix *ᵥ (G.augLaplacian ℝ *ᵥ f) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = G.passTheBuckWinMatrix *ᵥ (N • Pi.single r 1) := by rw [hf]
  have hfv : f v = N * G.passTheBuckWinProb r v := by
    calc f v = (G.passTheBuckWinMatrix *ᵥ (N • Pi.single r 1)) v := congrFun hvec v
      _ = N * (G.passTheBuckWinMatrix *ᵥ Pi.single r 1) v := by
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ = N * G.passTheBuckWinMatrix v r := by
          congr 1; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ = N * G.passTheBuckWinProb r v := by
          rw [G.passTheBuckWinProb_symm r v, passTheBuckWinProb_apply]
  rw [hsum, hfv, mul_div_cancel_left₀ _ hN]

variable {G} in
/-- Explicit degree-sum form of `passTheBuckWinProb_eq_div_sum_of_augLaplacian_mulVec`. -/
theorem passTheBuckWinProb_eq_of_degree_eq {r : V} {f : V → ℝ} {N : ℝ}
    (hf : ∀ v : V, ((G.degree v : ℝ) + 1) * f v - ∑ w ∈ G.neighborFinset v, f w =
      if v = r then N else 0) (hN : N ≠ 0) :
    N = ∑ w : V, f w ∧ ∀ v : V, G.passTheBuckWinProb r v = f v / ∑ w : V, f w := by
  refine passTheBuckWinProb_eq_div_sum_of_augLaplacian_mulVec ?_ hN
  ext v; rw [G.augLaplacian_mulVec_apply, hf v, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

end PassTheBuck

/-! ### 3. Engel's Stochastic Abacus Dynamics -/

section AbacusBasic

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The critical loading of `G`, assigning `G.degree v` chips to every vertex `v`. -/
def criticalLoading (v : V) : ℕ := G.degree v

/-- Definitional equation for `SimpleGraph.criticalLoading`. -/
theorem criticalLoading_def (v : V) : G.criticalLoading v = G.degree v := by rfl

/-- Pointwise evaluation of `SimpleGraph.criticalLoading`. -/
@[simp, grind =]
theorem criticalLoading_apply (v : V) : G.criticalLoading v = G.degree v := by rfl

/-- Firing `v` in Engel's stochastic abacus is legal from `c` if `G.degree v + 1 ≤ c v`. -/
def IsLegalAbacusFire (c : V → ℕ) (v : V) : Prop := G.degree v + 1 ≤ c v

/-- Definitional equation for `SimpleGraph.IsLegalAbacusFire`. -/
theorem isLegalAbacusFire_def (c : V → ℕ) (v : V) :
    G.IsLegalAbacusFire c v = (G.degree v + 1 ≤ c v) := by rfl

/-- Characterization of `SimpleGraph.IsLegalAbacusFire`. -/
@[simp, grind =]
theorem isLegalAbacusFire_iff (c : V → ℕ) (v : V) :
    G.IsLegalAbacusFire c v ↔ G.degree v + 1 ≤ c v := by rfl

/-- A configuration `c : V → ℕ` is abacus-stable if `∀ v, c v ≤ G.degree v`. -/
def IsAbacusStable (c : V → ℕ) : Prop := ∀ v : V, c v ≤ G.degree v

/-- Definitional equation for `SimpleGraph.IsAbacusStable`. -/
theorem isAbacusStable_def (c : V → ℕ) :
    G.IsAbacusStable c = ∀ v : V, c v ≤ G.degree v := by rfl

/-- Characterization of `SimpleGraph.IsAbacusStable`. -/
@[simp, grind =]
theorem isAbacusStable_iff (c : V → ℕ) :
    G.IsAbacusStable c ↔ ∀ v : V, c v ≤ G.degree v := by rfl

/-- The critical loading `G.criticalLoading` is abacus-stable. -/
theorem isAbacusStable_criticalLoading : G.IsAbacusStable G.criticalLoading := fun _ ↦ by simp

/-- A configuration is abacus-stable iff no vertex can legally abacus-fire. -/
theorem isAbacusStable_iff_not_isLegalAbacusFire (c : V → ℕ) :
    G.IsAbacusStable c ↔ ∀ v : V, ¬ G.IsLegalAbacusFire c v := by
  simp [isAbacusStable_iff, isLegalAbacusFire_iff]

variable {G} in
/-- Pointwise dominance preserves legality of an abacus firing. -/
theorem IsLegalAbacusFire.mono {c d : V → ℕ} {v : V} (hv : G.IsLegalAbacusFire c v)
    (hcd : ∀ w : V, c w ≤ d w) : G.IsLegalAbacusFire d v := le_trans hv (hcd v)

end AbacusBasic

section AbacusFire

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Single-step firing of `v` in Engel's stochastic abacus (`v` loses `G.degree v + 1` chips,
sending `1` to each neighbor and `1` to the sink). -/
def abacusFire (c : V → ℕ) (v : V) : V → ℕ :=
  fun w ↦ if w = v then c v - (G.degree v + 1) else if G.Adj v w then c w + 1 else c w

/-- Definitional equation for `SimpleGraph.abacusFire`. -/
theorem abacusFire_def (c : V → ℕ) (v : V) :
    G.abacusFire c v =
      fun w ↦ if w = v then c v - (G.degree v + 1) else if G.Adj v w then c w + 1 else c w :=
  by rfl

/-- Pointwise evaluation of `SimpleGraph.abacusFire`. -/
@[simp, grind =]
theorem abacusFire_apply (c : V → ℕ) (v w : V) :
    G.abacusFire c v w =
      if w = v then c v - (G.degree v + 1) else if G.Adj v w then c w + 1 else c w := by rfl

/-- Firing `v` subtracts `G.degree v + 1` chips at `v`. -/
theorem abacusFire_apply_self (c : V → ℕ) (v : V) :
    G.abacusFire c v v = c v - (G.degree v + 1) := by simp

variable {G} in
/-- Firing `v` adds `1` chip at each neighbor `w` of `v`. -/
theorem abacusFire_apply_of_adj (c : V → ℕ) {v w : V} (hadj : G.Adj v w) :
    G.abacusFire c v w = c w + 1 := by simp [hadj.ne.symm, hadj]

variable {G} in
/-- Firing `v` leaves non-adjacent vertices `w ≠ v` unchanged. -/
theorem abacusFire_apply_of_ne_not_adj (c : V → ℕ) {v w : V} (hne : w ≠ v)
    (hnadj : ¬ G.Adj v w) : G.abacusFire c v w = c w := by simp [hne, hnadj]

/-- Sequential abacus firing along a vertex list `seq : List V`. -/
def abacusFireSeq (seq : List V) (c : V → ℕ) : V → ℕ := seq.foldl G.abacusFire c

/-- Definitional equation for `SimpleGraph.abacusFireSeq`. -/
theorem abacusFireSeq_def (seq : List V) (c : V → ℕ) :
    G.abacusFireSeq seq c = seq.foldl G.abacusFire c := by rfl

/-- Firing the empty list leaves the configuration unchanged. -/
@[simp, grind =]
theorem abacusFireSeq_nil (c : V → ℕ) : G.abacusFireSeq [] c = c := by rfl

/-- Prepending `v` to `seq` executes `G.abacusFire c v` first, then `seq`. -/
@[simp, grind =]
theorem abacusFireSeq_cons (v : V) (seq : List V) (c : V → ℕ) :
    G.abacusFireSeq (v :: seq) c = G.abacusFireSeq seq (G.abacusFire c v) := by rfl

/-- Concatenating two abacus firing lists composes their transitions in order. -/
@[simp, grind =]
theorem abacusFireSeq_append (seq₁ seq₂ : List V) (c : V → ℕ) :
    G.abacusFireSeq (seq₁ ++ seq₂) c = G.abacusFireSeq seq₂ (G.abacusFireSeq seq₁ c) := by
  simp [abacusFireSeq_def, List.foldl_append]

/-- Sequential legality predicate for Engel's stochastic abacus. -/
inductive IsLegalAbacusSeq : (V → ℕ) → List V → Prop
  | nil (c : V → ℕ) : IsLegalAbacusSeq c []
  | cons {c : V → ℕ} {v : V} {seq : List V} (hv : G.IsLegalAbacusFire c v)
      (hseq : IsLegalAbacusSeq (G.abacusFire c v) seq) : IsLegalAbacusSeq c (v :: seq)

/-- The empty list is always a legal abacus firing sequence. -/
@[simp]
theorem isLegalAbacusSeq_nil (c : V → ℕ) : G.IsLegalAbacusSeq c [] := IsLegalAbacusSeq.nil c

/-- Characterization of `SimpleGraph.IsLegalAbacusSeq` on a cons list. -/
@[simp, grind =]
theorem isLegalAbacusSeq_cons (c : V → ℕ) (v : V) (seq : List V) :
    G.IsLegalAbacusSeq c (v :: seq) ↔
      G.IsLegalAbacusFire c v ∧ G.IsLegalAbacusSeq (G.abacusFire c v) seq :=
  ⟨fun h ↦ by cases h with | cons hv hseq => exact ⟨hv, hseq⟩,
    fun ⟨hv, hseq⟩ ↦ IsLegalAbacusSeq.cons hv hseq⟩

/-- Concatenation law for legal abacus firing sequences. -/
@[simp, grind =]
theorem isLegalAbacusSeq_append (c : V → ℕ) (seq₁ seq₂ : List V) :
    G.IsLegalAbacusSeq c (seq₁ ++ seq₂) ↔
      G.IsLegalAbacusSeq c seq₁ ∧ G.IsLegalAbacusSeq (G.abacusFireSeq seq₁ c) seq₂ := by
  induction seq₁ generalizing c with
  | nil => simp
  | cons v seq₁ ih =>
    simp only [List.cons_append, isLegalAbacusSeq_cons, abacusFireSeq_cons]
    rw [ih (G.abacusFire c v)]; tauto

private lemma isLegalAbacusSeq_add_right {c₁ : V → ℕ} (c₂ : V → ℕ) {seq : List V}
    (hseq : G.IsLegalAbacusSeq c₁ seq) :
    G.IsLegalAbacusSeq (c₁ + c₂) seq ∧
      G.abacusFireSeq seq (c₁ + c₂) = G.abacusFireSeq seq c₁ + c₂ := by
  induction seq generalizing c₁ with
  | nil => simp
  | cons v seq ih =>
    rw [isLegalAbacusSeq_cons] at hseq
    have hfire : G.abacusFire (c₁ + c₂) v = G.abacusFire c₁ v + c₂ := by
      ext w; simp only [abacusFire_apply, Pi.add_apply]
      by_cases hw : w = v
      · subst hw; have : G.degree w + 1 ≤ c₁ w := hseq.1; simp only [↓reduceIte]; omega
      · by_cases hadj : G.Adj v w <;> simp [hw, hadj]; omega
    obtain ⟨hrest, heq⟩ := ih hseq.2
    rw [isLegalAbacusSeq_cons, abacusFireSeq_cons, abacusFireSeq_cons, hfire]
    exact ⟨⟨hseq.1.mono fun w ↦ Nat.le_add_right _ _, hrest⟩, heq⟩

variable {G} in
/-- Under `G.IsLegalAbacusFire c v`, coercing `G.abacusFire c v` to `V → ℤ` subtracts the `v`-th
column of `G.augLaplacian ℤ`. -/
theorem natCast_abacusFire_of_isLegalAbacusFire {c : V → ℕ} {v : V}
    (hv : G.IsLegalAbacusFire c v) :
    (fun w ↦ (G.abacusFire c v w : ℤ)) =
      (fun w ↦ (c w : ℤ)) - G.augLaplacian ℤ *ᵥ Pi.single v 1 := by
  ext w
  have hmv : (G.augLaplacian ℤ *ᵥ Pi.single v (1 : ℤ)) w = G.augLaplacian ℤ w v := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [Pi.sub_apply, hmv, G.augLaplacian_apply]
  by_cases hw : w = v
  · subst hw; have : G.degree w + 1 ≤ c w := hv; simp only [abacusFire_apply_self, ↓reduceIte]
    omega
  · by_cases hadj : G.Adj v w
    · simp [abacusFire_apply, hw, hadj, hadj.symm]
    · simp [abacusFire_apply, hw, hadj, show ¬ G.Adj w v from fun h ↦ hadj h.symm]

variable {G} in
/-- Along any legal abacus sequence `seq`, coercing `G.abacusFireSeq seq c` to `V → ℤ` equals
`c - G.augLaplacian ℤ *ᵥ firingVector seq`. -/
theorem natCast_abacusFireSeq_of_isLegalAbacusSeq {c : V → ℕ} {seq : List V}
    (hseq : G.IsLegalAbacusSeq c seq) :
    (fun w ↦ (G.abacusFireSeq seq c w : ℤ)) =
      (fun w ↦ (c w : ℤ)) - G.augLaplacian ℤ *ᵥ firingVector seq := by
  induction seq generalizing c with
  | nil => simp
  | cons v seq ih =>
    rw [isLegalAbacusSeq_cons] at hseq
    rw [abacusFireSeq_cons, ih hseq.2, natCast_abacusFire_of_isLegalAbacusFire hseq.1,
      firingVector_cons, Matrix.mulVec_add]; abel

variable {G} in
/-- Every legal abacus firing sequence drains `seq.length` chips into the sink. -/
theorem sum_abacusFireSeq_add_length {c : V → ℕ} {seq : List V}
    (hseq : G.IsLegalAbacusSeq c seq) :
    ∑ w : V, G.abacusFireSeq seq c w + seq.length = ∑ w : V, c w := by
  have hfun := congrArg (fun g : V → ℤ ↦ ∑ w : V, g w)
    (natCast_abacusFireSeq_of_isLegalAbacusSeq hseq)
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, G.sum_augLaplacian_mulVec] at hfun
  have hnorm : ∑ w : V, firingVector seq w = (seq.length : ℤ) := by
    rw [← firingNorm_eq_sum_of_nonneg (firingVector_nonneg seq), firingNorm_firingVector]
  exact_mod_cast (show (∑ w : V, (G.abacusFireSeq seq c w : ℤ)) + (seq.length : ℤ) =
    ∑ w : V, (c w : ℤ) by omega)

variable {G} in
/-- The length of any legal abacus sequence from `c` is at most `∑ w, c w`. -/
theorem length_le_sum_of_isLegalAbacusSeq {c : V → ℕ} {seq : List V}
    (hseq : G.IsLegalAbacusSeq c seq) : seq.length ≤ ∑ w : V, c w := by
  have h := sum_abacusFireSeq_add_length hseq; omega

/-- Every configuration `c : V → ℕ` admits a legal stabilizing abacus sequence. -/
theorem exists_stabilizing_abacusSeq (c : V → ℕ) :
    ∃ seq : List V, G.IsLegalAbacusSeq c seq ∧ G.IsAbacusStable (G.abacusFireSeq seq c) := by
  classical
  suffices hstrong : ∀ (k : ℕ) (c : V → ℕ), ∑ w : V, c w = k →
      ∃ seq : List V, G.IsLegalAbacusSeq c seq ∧ G.IsAbacusStable (G.abacusFireSeq seq c) from
    hstrong (∑ w : V, c w) c rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc; by_cases hst : G.IsAbacusStable c
    · exact ⟨[], G.isLegalAbacusSeq_nil c, by simpa using hst⟩
    · rw [G.isAbacusStable_iff_not_isLegalAbacusFire] at hst; push Not at hst
      obtain ⟨v, hv⟩ := hst
      have h1 := sum_abacusFireSeq_add_length
        ((G.isLegalAbacusSeq_cons c v []).mpr ⟨hv, G.isLegalAbacusSeq_nil _⟩)
      simp only [abacusFireSeq_cons, abacusFireSeq_nil, List.length_singleton, hc] at h1
      obtain ⟨seq, hleg, hstab⟩ := ih _ (by omega) (G.abacusFire c v) rfl
      exact ⟨v :: seq, (G.isLegalAbacusSeq_cons c v seq).mpr ⟨hv, hleg⟩, hstab⟩

variable {G} in
/-- **Least action principle for Engel's stochastic abacus (integer-vector form).** -/
theorem abacus_least_action_int {c : V → ℕ} {seq : List V} (hseq : G.IsLegalAbacusSeq c seq)
    {x : V → ℤ} (hx0 : ∀ w : V, 0 ≤ x w)
    (hx : ∀ w : V, (c w : ℤ) - (G.augLaplacian ℤ *ᵥ x) w ≤ G.degree w) :
    ∀ v : V, firingVector seq v ≤ x v := by
  induction hseq generalizing x with
  | nil c => intro v; simp [hx0 v]
  | @cons c u seq hu hseq ih =>
    have hux : 1 ≤ x u := by
      by_contra! hlt
      have hxu : x u = 0 := by have := hx0 u; omega
      have hxw := hx u
      rw [G.augLaplacian_mulVec_apply, hxu, mul_zero, zero_sub, sub_neg_eq_add] at hxw
      have hsum : 0 ≤ ∑ w ∈ G.neighborFinset u, x w := Finset.sum_nonneg fun w _ ↦ hx0 w
      have : G.degree u + 1 ≤ c u := hu; omega
    let x' : V → ℤ := x - Pi.single u 1
    have hx0' : ∀ w : V, 0 ≤ x' w := fun w ↦ by
      by_cases hw : w = u
      · subst hw; simp [x', hux]
      · simp [x', Pi.single_eq_of_ne hw, hx0 w]
    have hx' : ∀ w : V,
        (G.abacusFire c u w : ℤ) - (G.augLaplacian ℤ *ᵥ x') w ≤ G.degree w := fun w ↦ by
      have hcast := congrFun (natCast_abacusFire_of_isLegalAbacusFire hu) w
      have hadd := congrFun (Matrix.mulVec_add (G.augLaplacian ℤ) (Pi.single u (1 : ℤ)) x') w
      rw [show Pi.single u (1 : ℤ) + x' = x by simp [x'], Pi.add_apply] at hadd
      rw [hcast, Pi.sub_apply]; linarith [hx w]
    intro v; have hv := ih hx0' hx' v
    simp only [firingVector_cons, Pi.add_apply]; simp only [x', Pi.sub_apply] at hv; omega

variable {G} in
/-- **Least action principle for Engel's stochastic abacus (`ℕ` form).** -/
theorem abacus_least_action {c : V → ℕ} {seq : List V} (hseq : G.IsLegalAbacusSeq c seq)
    {x : V → ℕ}
    (hx : ∀ w : V, (c w : ℤ) - (G.augLaplacian ℤ *ᵥ fun u ↦ (x u : ℤ)) w ≤ G.degree w) :
    ∀ v : V, seq.count v ≤ x v := fun v ↦ by
  have h := abacus_least_action_int hseq (fun w ↦ Int.natCast_nonneg (x w)) hx v
  rw [firingVector_apply] at h; exact_mod_cast h

variable {G} in
/-- Any two stabilizing legal abacus firing sequences from `c` have identical vertex counts. -/
theorem abacusFireSeq_count_eq_of_isAbacusStable {c : V → ℕ} {seq₁ seq₂ : List V}
    (h₁ : G.IsLegalAbacusSeq c seq₁) (hs₁ : G.IsAbacusStable (G.abacusFireSeq seq₁ c))
    (h₂ : G.IsLegalAbacusSeq c seq₂) (hs₂ : G.IsAbacusStable (G.abacusFireSeq seq₂ c)) :
    ∀ v : V, seq₁.count v = seq₂.count v := by
  have hle : ∀ {s₁ s₂ : List V}, G.IsLegalAbacusSeq c s₁ →
      G.IsLegalAbacusSeq c s₂ → G.IsAbacusStable (G.abacusFireSeq s₂ c) →
      ∀ v : V, s₁.count v ≤ s₂.count v := fun {s₁ s₂} hs1 hs2 hst ↦
    abacus_least_action hs1 fun w ↦ by
      have hcast := congrFun (natCast_abacusFireSeq_of_isLegalAbacusSeq hs2) w
      simp only [Pi.sub_apply] at hcast
      change (c w : ℤ) - (G.augLaplacian ℤ *ᵥ firingVector s₂) w ≤ G.degree w
      rw [← hcast]; exact_mod_cast hst w
  intro v; exact le_antisymm (hle h₁ h₂ hs₂ v) (hle h₂ h₁ hs₁ v)

variable {G} in
/-- **Confluence of Engel's stochastic abacus.** Any two legal stabilizing sequences from `c`
produce the exact same terminal configuration. -/
theorem abacusFireSeq_eq_of_isAbacusStable {c : V → ℕ} {seq₁ seq₂ : List V}
    (h₁ : G.IsLegalAbacusSeq c seq₁) (hs₁ : G.IsAbacusStable (G.abacusFireSeq seq₁ c))
    (h₂ : G.IsLegalAbacusSeq c seq₂) (hs₂ : G.IsAbacusStable (G.abacusFireSeq seq₂ c)) :
    G.abacusFireSeq seq₁ c = G.abacusFireSeq seq₂ c := by
  have hcnt := abacusFireSeq_count_eq_of_isAbacusStable h₁ hs₁ h₂ hs₂
  have hf : firingVector seq₁ = firingVector seq₂ := by ext v; simp [hcnt v]
  ext w; have hc₁ := congrFun (natCast_abacusFireSeq_of_isLegalAbacusSeq h₁) w
  have hc₂ := congrFun (natCast_abacusFireSeq_of_isLegalAbacusSeq h₂) w
  rw [hf] at hc₁; exact_mod_cast hc₁.trans hc₂.symm

/-- The unique abacus-stable configuration reached by stabilizing `c : V → ℕ`. -/
noncomputable def abacusStabilize (c : V → ℕ) : V → ℕ :=
  G.abacusFireSeq (G.exists_stabilizing_abacusSeq c).choose c

/-- Definitional equation for `SimpleGraph.abacusStabilize`. -/
theorem abacusStabilize_def (c : V → ℕ) :
    G.abacusStabilize c = G.abacusFireSeq (G.exists_stabilizing_abacusSeq c).choose c := by rfl

/-- The abacus odometer of `c : V → ℕ`, recording vertex firing multiplicities. -/
noncomputable def abacusOdometer (c : V → ℕ) (v : V) : ℕ :=
  (G.exists_stabilizing_abacusSeq c).choose.count v

/-- Definitional equation for `SimpleGraph.abacusOdometer`. -/
theorem abacusOdometer_def (c : V → ℕ) :
    G.abacusOdometer c = fun v ↦ (G.exists_stabilizing_abacusSeq c).choose.count v := by rfl

/-- Pointwise evaluation of `SimpleGraph.abacusOdometer`. -/
theorem abacusOdometer_apply (c : V → ℕ) (v : V) :
    G.abacusOdometer c v = (G.exists_stabilizing_abacusSeq c).choose.count v := by rfl

/-- `G.abacusStabilize c` is always abacus-stable. -/
theorem isAbacusStable_abacusStabilize (c : V → ℕ) : G.IsAbacusStable (G.abacusStabilize c) :=
  (G.exists_stabilizing_abacusSeq c).choose_spec.2

variable {G} in
/-- Any legal stabilizing sequence from `c` computes `G.abacusStabilize c`. -/
theorem abacusStabilize_eq_of_isLegalAbacusSeq {c : V → ℕ} {seq : List V}
    (hseq : G.IsLegalAbacusSeq c seq) (hst : G.IsAbacusStable (G.abacusFireSeq seq c)) :
    G.abacusStabilize c = G.abacusFireSeq seq c := by
  rw [abacusStabilize_def]
  have hspec := (G.exists_stabilizing_abacusSeq c).choose_spec
  exact abacusFireSeq_eq_of_isAbacusStable hspec.1 hspec.2 hseq hst

variable {G} in
/-- Any legal stabilizing sequence from `c` computes `G.abacusOdometer c`. -/
theorem abacusOdometer_eq_of_isLegalAbacusSeq {c : V → ℕ} {seq : List V}
    (hseq : G.IsLegalAbacusSeq c seq) (hst : G.IsAbacusStable (G.abacusFireSeq seq c)) :
    ∀ v : V, G.abacusOdometer c v = seq.count v := fun v ↦ by
  rw [abacusOdometer_apply]
  have hspec := (G.exists_stabilizing_abacusSeq c).choose_spec
  exact abacusFireSeq_count_eq_of_isAbacusStable hspec.1 hspec.2 hseq hst v

/-- Integer balance equation relating `G.abacusStabilize c` and `G.abacusOdometer c`. -/
theorem natCast_abacusStabilize (c : V → ℕ) :
    (fun w ↦ (G.abacusStabilize c w : ℤ)) =
      (fun w ↦ (c w : ℤ)) - G.augLaplacian ℤ *ᵥ fun u ↦ (G.abacusOdometer c u : ℤ) := by
  rw [abacusStabilize_def, abacusOdometer_def]
  exact natCast_abacusFireSeq_of_isLegalAbacusSeq (G.exists_stabilizing_abacusSeq c).choose_spec.1

/-- An abacus-stable configuration stabilizes to itself. -/
theorem abacusStabilize_eq_self_of_isAbacusStable {c : V → ℕ} (hc : G.IsAbacusStable c) :
    G.abacusStabilize c = c :=
  abacusStabilize_eq_of_isLegalAbacusSeq (G.isLegalAbacusSeq_nil c) (by simpa using hc)

/-- An abacus-stable configuration has zero odometer. -/
theorem abacusOdometer_eq_zero_of_isAbacusStable {c : V → ℕ} (hc : G.IsAbacusStable c) :
    G.abacusOdometer c = 0 := by
  ext v
  exact abacusOdometer_eq_of_isLegalAbacusSeq (G.isLegalAbacusSeq_nil c) (by simpa using hc) v

private lemma abacusSeq_add_left (c₁ c₂ : V → ℕ) :
    let seq₁ := (G.exists_stabilizing_abacusSeq c₁).choose
    let seq₂ := (G.exists_stabilizing_abacusSeq (G.abacusStabilize c₁ + c₂)).choose
    G.IsLegalAbacusSeq (c₁ + c₂) (seq₁ ++ seq₂) ∧
      G.abacusFireSeq (seq₁ ++ seq₂) (c₁ + c₂) = G.abacusStabilize (G.abacusStabilize c₁ + c₂) ∧
      G.IsAbacusStable (G.abacusFireSeq (seq₁ ++ seq₂) (c₁ + c₂)) := by
  let seq₁ := (G.exists_stabilizing_abacusSeq c₁).choose
  let seq₂ := (G.exists_stabilizing_abacusSeq (G.abacusStabilize c₁ + c₂)).choose
  have hseq₁ := (G.exists_stabilizing_abacusSeq c₁).choose_spec
  have hseq₂ := (G.exists_stabilizing_abacusSeq (G.abacusStabilize c₁ + c₂)).choose_spec
  obtain ⟨hleg₁, hfire₁⟩ := isLegalAbacusSeq_add_right G c₂ hseq₁.1
  have hstab₁ : G.abacusFireSeq seq₁ c₁ = G.abacusStabilize c₁ := rfl
  rw [hstab₁] at hfire₁
  have hfire_cat : G.abacusFireSeq (seq₁ ++ seq₂) (c₁ + c₂) =
      G.abacusStabilize (G.abacusStabilize c₁ + c₂) := by rw [abacusFireSeq_append, hfire₁]; rfl
  exact ⟨(isLegalAbacusSeq_append G (c₁ + c₂) seq₁ seq₂).mpr ⟨hleg₁, hfire₁ ▸ hseq₂.1⟩,
    hfire_cat, hfire_cat ▸ hseq₂.2⟩

/-- **Abelian stabilization property.** -/
theorem abacusStabilize_add_left (c₁ c₂ : V → ℕ) :
    G.abacusStabilize (G.abacusStabilize c₁ + c₂) = G.abacusStabilize (c₁ + c₂) := by
  obtain ⟨hleg, hfire, hstab⟩ := G.abacusSeq_add_left c₁ c₂
  rw [← hfire]; exact (abacusStabilize_eq_of_isLegalAbacusSeq hleg hstab).symm

/-- **Abelian odometer additivity.** -/
theorem abacusOdometer_add (c₁ c₂ : V → ℕ) :
    G.abacusOdometer (c₁ + c₂) =
      G.abacusOdometer c₁ + G.abacusOdometer (G.abacusStabilize c₁ + c₂) := by
  obtain ⟨hleg, _, hstab⟩ := G.abacusSeq_add_left c₁ c₂
  ext v
  rw [abacusOdometer_eq_of_isLegalAbacusSeq hleg hstab v, List.count_append, Pi.add_apply]; rfl

/-- Step-by-step configuration of Engel's stochastic abacus after dropping `k` chips at `r`,
starting from critical loading. -/
noncomputable def abacusStepConfig (r : V) : ℕ → (V → ℕ)
  | 0 => G.criticalLoading
  | k + 1 => G.abacusStabilize (abacusStepConfig r k + Pi.single r 1)

/-- Base case `k = 0` of `SimpleGraph.abacusStepConfig`. -/
@[simp, grind =]
theorem abacusStepConfig_zero (r : V) : G.abacusStepConfig r 0 = G.criticalLoading := by rfl

/-- Recursive step of `SimpleGraph.abacusStepConfig`. -/
@[simp, grind =]
theorem abacusStepConfig_succ (r : V) (k : ℕ) :
    G.abacusStepConfig r (k + 1) =
      G.abacusStabilize (G.abacusStepConfig r k + Pi.single r 1) := by rfl

/-- Cumulative vertex firing counts after dropping `k` chips at `r` one by one from critical
loading. -/
noncomputable def abacusStepSinks (r : V) : ℕ → (V → ℕ)
  | 0 => 0
  | k + 1 => abacusStepSinks r k + G.abacusOdometer (G.abacusStepConfig r k + Pi.single r 1)

/-- Base case `k = 0` of `SimpleGraph.abacusStepSinks`. -/
@[simp, grind =]
theorem abacusStepSinks_zero (r : V) : G.abacusStepSinks r 0 = 0 := by rfl

/-- Recursive step of `SimpleGraph.abacusStepSinks`. -/
@[simp, grind =]
theorem abacusStepSinks_succ (r : V) (k : ℕ) :
    G.abacusStepSinks r (k + 1) =
      G.abacusStepSinks r k + G.abacusOdometer (G.abacusStepConfig r k + Pi.single r 1) := by rfl

/-- `G.abacusStepConfig r k` equals batch stabilization of `G.criticalLoading + Pi.single r k`. -/
theorem abacusStepConfig_eq_abacusStabilize (r : V) (k : ℕ) :
    G.abacusStepConfig r k = G.abacusStabilize (G.criticalLoading + Pi.single r k) := by
  induction k with
  | zero => simp [G.abacusStabilize_eq_self_of_isAbacusStable G.isAbacusStable_criticalLoading]
  | succ k ih =>
    rw [abacusStepConfig_succ, ih, G.abacusStabilize_add_left, add_assoc]
    congr 2; ext w; by_cases hw : w = r <;> simp [hw]

/-- `G.abacusStepSinks r k` equals the odometer of `G.criticalLoading + Pi.single r k`. -/
theorem abacusStepSinks_eq_abacusOdometer (r : V) (k : ℕ) :
    G.abacusStepSinks r k = G.abacusOdometer (G.criticalLoading + Pi.single r k) := by
  induction k with
  | zero => simp [G.abacusOdometer_eq_zero_of_isAbacusStable G.isAbacusStable_criticalLoading]
  | succ k ih =>
    rw [abacusStepSinks_succ, ih, G.abacusStepConfig_eq_abacusStabilize, ← G.abacusOdometer_add,
      add_assoc]
    congr 2; ext w; by_cases hw : w = r <;> simp [hw]

/-- Every configuration `G.abacusStepConfig r k` is abacus-stable. -/
theorem isAbacusStable_abacusStepConfig (r : V) (k : ℕ) :
    G.IsAbacusStable (G.abacusStepConfig r k) := by
  rw [G.abacusStepConfig_eq_abacusStabilize]; exact G.isAbacusStable_abacusStabilize _

/-- `G.abacusStepSinks r` is coordinatewise monotone in the step index `k`. -/
theorem abacusStepSinks_mono (r : V) {a b : ℕ} (hab : a ≤ b) :
    ∀ v : V, G.abacusStepSinks r a v ≤ G.abacusStepSinks r b v := by
  induction hab with
  | refl => intro v; exact le_rfl
  | step _ ih =>
    intro v; rw [abacusStepSinks_succ, Pi.add_apply]; exact (ih v).trans (Nat.le_add_right _ _)

/-- Integer balance equation relating `G.abacusStepConfig r k` and `G.abacusStepSinks r k`. -/
theorem natCast_abacusStepConfig (r : V) (k : ℕ) :
    (fun w ↦ (G.abacusStepConfig r k w : ℤ)) =
      (fun w ↦ (G.criticalLoading w : ℤ)) + Pi.single r (k : ℤ) -
        G.augLaplacian ℤ *ᵥ fun u ↦ (G.abacusStepSinks r k u : ℤ) := by
  rw [G.abacusStepConfig_eq_abacusStabilize, G.abacusStepSinks_eq_abacusOdometer,
    G.natCast_abacusStabilize]
  ext w; by_cases hw : w = r <;> simp [hw]

end AbacusFire

/-! ### 4. Minimal Restoration Vector and Engel's Fundamental Theorem -/

section Restoration

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A vector `f : V → ℕ` is a **restoration vector** rooted at `r` if `0 < f r` and
`(I + L_G) f = N e_r` for some `N : ℕ`. -/
def IsRestorationVector (r : V) (f : V → ℕ) : Prop :=
  0 < f r ∧ ∃ N : ℕ, G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (N : ℤ) • Pi.single r 1

/-- Definitional equation for `SimpleGraph.IsRestorationVector`. -/
theorem isRestorationVector_def (r : V) (f : V → ℕ) :
    G.IsRestorationVector r f =
      (0 < f r ∧ ∃ N : ℕ, G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (N : ℤ) • Pi.single r 1) :=
  by rfl

/-- Characterization of `SimpleGraph.IsRestorationVector`. -/
@[simp, grind =]
theorem isRestorationVector_iff (r : V) (f : V → ℕ) :
    G.IsRestorationVector r f ↔
      0 < f r ∧ ∃ N : ℕ, G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (N : ℤ) • Pi.single r 1 :=
  by rfl

private lemma isRestorationVector_of_augLaplacian_mulVec {r : V} {f : V → ℕ} {N : ℕ}
    (hN : 0 < N) (hmul : G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (N : ℤ) • Pi.single r 1) :
    G.IsRestorationVector r f := by
  have hr := congrFun hmul r
  rw [G.augLaplacian_mulVec_apply] at hr
  simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hr
  have hsum_nn : 0 ≤ ∑ u ∈ G.neighborFinset r, (f u : ℤ) :=
    Finset.sum_nonneg fun u _ ↦ Int.natCast_nonneg _
  rcases Nat.eq_zero_or_pos (f r) with h0 | hpos
  · simp [h0] at hr; omega
  · exact ⟨hpos, N, hmul⟩

variable {G} in
/-- For any restoration vector `f`, `(I + L_G) f = (∑ w, f w) e_r`. -/
theorem IsRestorationVector.sum_eq {r : V} {f : V → ℕ} (hf : G.IsRestorationVector r f) :
    G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = ((∑ w : V, f w : ℕ) : ℤ) • Pi.single r 1 := by
  obtain ⟨_, N, hN⟩ := hf
  have hsum : (N : ℤ) = ∑ w : V, (f w : ℤ) := by
    calc (N : ℤ) = ∑ w : V, ((N : ℤ) • (Pi.single r 1 : V → ℤ)) w := by simp [Pi.single_apply]
      _ = ∑ w : V, (G.augLaplacian ℤ *ᵥ fun v ↦ (f v : ℤ)) w := by rw [hN]
      _ = ∑ w : V, (f w : ℤ) := G.sum_augLaplacian_mulVec ℤ _
  have hN_eq : (N : ℤ) = ((∑ w : V, f w : ℕ) : ℤ) := by push_cast; exact hsum
  rwa [hN_eq] at hN

variable {G} in
/-- Dropping `∑ w, f w` chips at `r` onto critical loading produces abacus odometer `f`. -/
theorem IsRestorationVector.abacusOdometer_eq {r : V} {f : V → ℕ}
    (hf : G.IsRestorationVector r f) :
    G.abacusOdometer (G.criticalLoading + Pi.single r (∑ w : V, f w)) = f := by
  let N := ∑ w : V, f w; let c := G.criticalLoading + Pi.single r N
  let g := G.abacusOdometer c; let s := G.abacusStabilize c; have hmul := hf.sum_eq
  have hle : ∀ v : V, g v ≤ f v :=
    abacus_least_action (G.exists_stabilizing_abacusSeq c).choose_spec.1 fun w ↦ by
      have hw := congrFun hmul w
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hw
      simp only [c, Pi.add_apply, criticalLoading_apply, Pi.single_apply]
      push_cast; split_ifs at hw ⊢ <;> omega
  have hge : ∀ v : V, f v ≤ g v := by
    have hbal := G.natCast_abacusStabilize c
    have hnonpos := nonpos_of_augLaplacian_int_mulVec_nonpos (G := G) fun w ↦ by
      have hb := congrFun hbal w
      change (s w : ℤ) = (c w : ℤ) - (G.augLaplacian ℤ *ᵥ fun u ↦ (g u : ℤ)) w at hb
      have hsub : (fun u ↦ (f u : ℤ) - (g u : ℤ)) =
          (fun u ↦ (f u : ℤ)) - (fun u ↦ (g u : ℤ)) := rfl
      change (G.augLaplacian ℤ *ᵥ fun u ↦ (f u : ℤ) - (g u : ℤ)) w ≤ 0
      rw [hsub, Matrix.mulVec_sub, Pi.sub_apply, congrFun hmul w]
      simp only [Pi.add_apply, criticalLoading_apply, Pi.single_apply, Pi.smul_apply,
        smul_eq_mul, c] at hb ⊢
      push_cast at hb; have hsw : s w ≤ G.degree w := G.isAbacusStable_abacusStabilize c w
      split_ifs at hb ⊢ <;> omega
    intro v; have hv := hnonpos v; omega
  ext v; exact le_antisymm (hle v) (hge v)

variable {G} in
/-- Dropping `∑ w, f w` chips at `r` onto critical loading restores critical loading. -/
theorem IsRestorationVector.abacusStabilize_eq_criticalLoading {r : V} {f : V → ℕ}
    (hf : G.IsRestorationVector r f) :
    G.abacusStabilize (G.criticalLoading + Pi.single r (∑ w : V, f w)) = G.criticalLoading := by
  have hbal := G.natCast_abacusStabilize (G.criticalLoading + Pi.single r (∑ w : V, f w))
  rw [hf.abacusOdometer_eq, hf.sum_eq] at hbal
  ext w; have hw := congrFun hbal w
  simp only [Pi.sub_apply, Pi.add_apply, criticalLoading_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at hw ⊢
  push_cast at hw; split_ifs at hw <;> omega

/-- If dropping `N > 0` chips at `r` restores critical loading, the odometer is a restoration
vector. -/
theorem isRestorationVector_abacusOdometer_of_abacusStabilize_eq {r : V} {N : ℕ} (hN : 0 < N)
    (hst : G.abacusStabilize (G.criticalLoading + Pi.single r N) = G.criticalLoading) :
    G.IsRestorationVector r (G.abacusOdometer (G.criticalLoading + Pi.single r N)) := by
  have hbal := G.natCast_abacusStabilize (G.criticalLoading + Pi.single r N)
  rw [hst] at hbal; refine isRestorationVector_of_augLaplacian_mulVec G hN ?_
  ext w; have hw := congrFun hbal w
  simp only [Pi.sub_apply, Pi.add_apply, criticalLoading_apply, Pi.single_apply, Pi.smul_apply,
    smul_eq_mul] at hw ⊢
  push_cast at hw; split_ifs at hw ⊢ <;> omega

/-- Every vertex `r` of a finite simple graph `G` admits a restoration vector. -/
theorem exists_isRestorationVector (r : V) : ∃ f : V → ℕ, G.IsRestorationVector r f := by
  let φ : ℕ → (v : V) → Fin (G.degree v + 1) := fun k v ↦
    ⟨G.abacusStepConfig r k v, Nat.lt_succ_of_le (G.isAbacusStable_abacusStepConfig r k v)⟩
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite φ
  suffices hpair : ∀ {m n : ℕ}, m < n → G.abacusStepConfig r m = G.abacusStepConfig r n →
      ∃ f : V → ℕ, G.IsRestorationVector r f by
    rcases Nat.lt_or_gt.mp hne with h | h
    · exact hpair h (funext fun v ↦ congrArg Fin.val (congrFun hab v))
    · exact hpair h (funext fun v ↦ congrArg Fin.val (congrFun hab.symm v))
  intro m n hmn hcfg
  let f : V → ℕ := fun v ↦ G.abacusStepSinks r n v - G.abacusStepSinks r m v
  refine ⟨f, isRestorationVector_of_augLaplacian_mulVec G (Nat.sub_pos_of_lt hmn) ?_⟩
  have hf_sub : (fun v ↦ (f v : ℤ)) =
      (fun v ↦ (G.abacusStepSinks r n v : ℤ)) - (fun v ↦ (G.abacusStepSinks r m v : ℤ)) := by
    ext v; simp [f, Int.ofNat_sub (G.abacusStepSinks_mono r hmn.le v)]
  ext w; have hwa := congrFun (G.natCast_abacusStepConfig r m) w
  have hwb := congrFun (G.natCast_abacusStepConfig r n) w; have hcw := congrFun hcfg w
  rw [hf_sub, Matrix.mulVec_sub, Pi.sub_apply]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul] at hwa hwb ⊢
  split_ifs at hwa hwb ⊢ <;> omega

/-- Every vertex `r` admits a restoration vector minimizing `f r`. -/
theorem exists_min_isRestorationVector (r : V) :
    ∃ f : V → ℕ, G.IsRestorationVector r f ∧
      ∀ g : V → ℕ, G.IsRestorationVector r g → f r ≤ g r := by
  classical
  have hex : ∃ n : ℕ, ∃ f : V → ℕ, G.IsRestorationVector r f ∧ f r = n :=
    let ⟨f, hf⟩ := G.exists_isRestorationVector r; ⟨f r, f, hf, rfl⟩
  obtain ⟨f, hf, hfr⟩ := Nat.find_spec hex
  exact ⟨f, hf, fun g hg ↦ hfr ▸ Nat.find_min' hex ⟨g, hg, rfl⟩⟩

/-- The minimal restoration vector of `G` rooted at `r`. -/
noncomputable def abacusRestoration (r : V) : V → ℕ := (G.exists_min_isRestorationVector r).choose

/-- Definitional equation for `SimpleGraph.abacusRestoration`. -/
theorem abacusRestoration_def (r : V) :
    G.abacusRestoration r = (G.exists_min_isRestorationVector r).choose := by rfl

/-- The total chip count (period of return) of `G.abacusRestoration r`. -/
noncomputable def restorationTotal (r : V) : ℕ := ∑ w : V, G.abacusRestoration r w

/-- Definitional equation for `SimpleGraph.restorationTotal`. -/
theorem restorationTotal_def (r : V) :
    G.restorationTotal r = ∑ w : V, G.abacusRestoration r w := by rfl

/-- `G.abacusRestoration r` is a restoration vector rooted at `r`. -/
theorem isRestorationVector_abacusRestoration (r : V) :
    G.IsRestorationVector r (G.abacusRestoration r) :=
  (G.exists_min_isRestorationVector r).choose_spec.1

/-- `G.abacusRestoration r` minimizes `f r` among all restoration vectors rooted at `r`. -/
theorem abacusRestoration_root_le (r : V) {f : V → ℕ} (hf : G.IsRestorationVector r f) :
    G.abacusRestoration r r ≤ f r :=
  (G.exists_min_isRestorationVector r).choose_spec.2 f hf

/-- The root entry `G.abacusRestoration r r` is strictly positive. -/
theorem abacusRestoration_root_pos (r : V) : 0 < G.abacusRestoration r r :=
  (G.isRestorationVector_abacusRestoration r).1

/-- The restoration total `G.restorationTotal r` is strictly positive. -/
theorem restorationTotal_pos (r : V) : 0 < G.restorationTotal r :=
  lt_of_lt_of_le (G.abacusRestoration_root_pos r)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))

/-- Augmented Laplacian equation for `G.abacusRestoration r`. -/
theorem augLaplacian_mulVec_abacusRestoration (r : V) :
    G.augLaplacian ℤ *ᵥ (fun v ↦ (G.abacusRestoration r v : ℤ)) =
      (G.restorationTotal r : ℤ) • Pi.single r 1 := by
  rw [restorationTotal_def]; exact (G.isRestorationVector_abacusRestoration r).sum_eq

private lemma isRestorationVector_natCast_eq_sum_mul_winProb {r : V} {f : V → ℕ}
    (hf : G.IsRestorationVector r f) (v : V) :
    (f v : ℝ) = ((∑ w : V, f w : ℕ) : ℝ) * G.passTheBuckWinProb r v := by
  have hmulR : G.augLaplacian ℝ *ᵥ (fun u ↦ (f u : ℝ)) =
      ((∑ w : V, f w : ℕ) : ℝ) • Pi.single r 1 := by
    ext u
    have hcast : ((G.augLaplacian ℤ *ᵥ fun x ↦ (f x : ℤ)) u : ℝ) =
        (G.augLaplacian ℝ *ᵥ fun x ↦ (f x : ℝ)) u := by
      simp only [G.augLaplacian_mulVec_apply]; push_cast; rfl
    rw [← hcast, congrFun hf.sum_eq u]; simp [Pi.smul_apply, Pi.single_apply]
  have hpos : 0 < ∑ w : V, f w :=
    lt_of_lt_of_le hf.1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  have hN : ((∑ w : V, f w : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hv := (passTheBuckWinProb_eq_div_sum_of_augLaplacian_mulVec hmulR hN).2 v
  have hsumR : ∑ w : V, (f w : ℝ) = ((∑ w : V, f w : ℕ) : ℝ) := by push_cast; rfl
  rw [hsumR] at hv; rw [hv, mul_div_cancel₀ _ hN]

/-- **Engel's Fundamental Theorem (Stochastic Abacus / Pass-the-Buck).** -/
theorem passTheBuckWinProb_eq_abacusRestoration (r v : V) :
    G.passTheBuckWinProb r v = (G.abacusRestoration r v : ℝ) / (G.restorationTotal r : ℝ) := by
  have h := isRestorationVector_natCast_eq_sum_mul_winProb G
    (G.isRestorationVector_abacusRestoration r) v
  have hN : (G.restorationTotal r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (G.restorationTotal_pos r).ne'
  rw [← restorationTotal_def] at h; rw [h, mul_div_cancel_left₀ _ hN]

/-- **Path-measure Engel theorem.** -/
theorem markovChainLaw_passTheBuck_eq_abacusRestoration [MeasurableSpace (V ⊕ V)]
    [MeasurableSingletonClass (V ⊕ V)] (r v : V) :
    TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (Sum.inl r)) G.passTheBuckKernel
        {ω : ℕ → V ⊕ V | Function.hittingAfter ω {Sum.inr v} 0 ≠ ⊤} =
      ENNReal.ofReal ((G.abacusRestoration r v : ℝ) / (G.restorationTotal r : ℝ)) := by
  rw [G.markovChainLaw_passTheBuck_hittingAfter_eq, G.passTheBuckWinProb_eq_abacusRestoration]

variable {G} in
/-- Uniqueness of the minimal restoration vector: `f r ≤ G.abacusRestoration r r` implies
`f = G.abacusRestoration r`. -/
theorem abacusRestoration_eq_of_isRestorationVector_le {r : V} {f : V → ℕ}
    (hf : G.IsRestorationVector r f) (hle : f r ≤ G.abacusRestoration r r) :
    f = G.abacusRestoration r := by
  have hfr : (f r : ℝ) = (G.abacusRestoration r r : ℝ) := by
    exact_mod_cast le_antisymm hle (G.abacusRestoration_root_le r hf)
  have hsum_eq : ((∑ w : V, f w : ℕ) : ℝ) = ∑ w : V, (G.abacusRestoration r w : ℕ) :=
    mul_right_cancel₀ (G.passTheBuckWinProb_self_pos r).ne'
      ((isRestorationVector_natCast_eq_sum_mul_winProb G hf r).symm.trans
        (hfr.trans (isRestorationVector_natCast_eq_sum_mul_winProb G
          (G.isRestorationVector_abacusRestoration r) r)))
  ext v
  exact_mod_cast (isRestorationVector_natCast_eq_sum_mul_winProb G hf v).trans
    (hsum_eq ▸ (isRestorationVector_natCast_eq_sum_mul_winProb G
      (G.isRestorationVector_abacusRestoration r) v).symm)

variable {G} in
/-- Every restoration vector rooted at `r` is `q • G.abacusRestoration r` for some `0 < q`. -/
theorem exists_smul_abacusRestoration_of_isRestorationVector {r : V} {f : V → ℕ}
    (hf : G.IsRestorationVector r f) :
    ∃ q : ℕ, 0 < q ∧ f = q • G.abacusRestoration r := by
  let N := ∑ w : V, f w; let N₀ := G.restorationTotal r
  have hN₀ : 0 < N₀ := G.restorationTotal_pos r
  have hN : 0 < N :=
    lt_of_lt_of_le hf.1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  let q := N / N₀; let rem := N % N₀; have hdiv : N₀ * q + rem = N := Nat.div_add_mod N N₀
  have hle_mul : ∀ v : V, q * G.abacusRestoration r v ≤ f v := fun v ↦ by
    have hfv := isRestorationVector_natCast_eq_sum_mul_winProb G hf v
    have hf0v := isRestorationVector_natCast_eq_sum_mul_winProb G
      (G.isRestorationVector_abacusRestoration r) v
    rw [← restorationTotal_def] at hf0v
    have hdivR : (N₀ : ℝ) * (q : ℝ) + (rem : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
    have hnn := mul_nonneg (Nat.cast_nonneg rem) (G.passTheBuckWinProb_nonneg r v)
    have hdiff : (f v : ℝ) - ((q * G.abacusRestoration r v : ℕ) : ℝ) =
        (rem : ℝ) * G.passTheBuckWinProb r v := by push_cast; rw [hfv, hf0v, ← hdivR]; ring
    exact_mod_cast (show ((q * G.abacusRestoration r v : ℕ) : ℝ) ≤ (f v : ℝ) by linarith)
  let g : V → ℕ := fun v ↦ f v - q * G.abacusRestoration r v
  have hmul_g : G.augLaplacian ℤ *ᵥ (fun v ↦ (g v : ℤ)) = (rem : ℤ) • Pi.single r 1 := by
    have hsub : (fun v ↦ (g v : ℤ)) =
        (fun v ↦ (f v : ℤ)) - (q : ℤ) • (fun v ↦ (G.abacusRestoration r v : ℤ)) := by
      ext v; simp [g, Int.ofNat_sub (hle_mul v)]
    rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, hf.sum_eq,
      G.augLaplacian_mulVec_abacusRestoration, smul_smul]
    have hdivZ : (N₀ : ℤ) * (q : ℤ) + (rem : ℤ) = (N : ℤ) := by exact_mod_cast hdiv
    ext v; simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> linarith
  by_cases hrem0 : rem = 0
  · rw [hrem0, Nat.cast_zero, zero_smul] at hmul_g
    have hg0 := eq_zero_of_augLaplacian_int_mulVec_eq_zero hmul_g
    have hfq : f = q • G.abacusRestoration r := by
      ext v; have hgv0 : (g v : ℤ) = 0 := congrFun hg0 v
      have hgv : g v = 0 := by exact_mod_cast hgv0
      have := hle_mul v; simp only [g] at hgv; simp only [Pi.smul_apply, smul_eq_mul]; omega
    exact ⟨q, Nat.pos_of_mul_pos_left (show 0 < N₀ * q by linarith [hN, hdiv, hrem0]), hfq⟩
  · have hg_res := isRestorationVector_of_augLaplacian_mulVec G (Nat.pos_of_ne_zero hrem0) hmul_g
    have hsum_g : ∑ w : V, g w = rem := by
      have h1 := congrArg (fun vec : V → ℤ ↦ ∑ w : V, vec w) (hg_res.sum_eq.symm.trans hmul_g)
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
      have hsum1 : ∑ x : V, (Pi.single r (1 : ℤ)) x = 1 := by simp
      rw [hsum1, mul_one, mul_one] at h1; exact_mod_cast h1
    have hltR : (g r : ℝ) < (G.abacusRestoration r r : ℝ) := by
      have h1 := isRestorationVector_natCast_eq_sum_mul_winProb G hg_res r
      have h2 := isRestorationVector_natCast_eq_sum_mul_winProb G
        (G.isRestorationVector_abacusRestoration r) r
      rw [hsum_g] at h1; rw [← restorationTotal_def] at h2; rw [h1, h2]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.mod_lt N hN₀))
        (G.passTheBuckWinProb_self_pos r)
    exact absurd (G.abacusRestoration_root_le r hg_res) (not_le_of_gt (by exact_mod_cast hltR))

/-- **Exact periodicity of Engel's abacus.** -/
theorem abacusStepConfig_eq_criticalLoading_iff (r : V) (k : ℕ) :
    G.abacusStepConfig r k = G.criticalLoading ↔ G.restorationTotal r ∣ k := by
  constructor
  · intro hk; by_cases hk0 : k = 0
    · subst hk0; exact dvd_zero _
    · rw [G.abacusStepConfig_eq_abacusStabilize] at hk
      obtain ⟨q, _, hfq⟩ := exists_smul_abacusRestoration_of_isRestorationVector
        (G.isRestorationVector_abacusOdometer_of_abacusStabilize_eq (Nat.pos_of_ne_zero hk0) hk)
      have hbal := congrArg (fun vec : V → ℤ ↦ ∑ w : V, vec w)
        (G.natCast_abacusStabilize (G.criticalLoading + Pi.single r k))
      rw [hk] at hbal; simp only [Pi.sub_apply, Pi.add_apply, criticalLoading_apply,
        Finset.sum_sub_distrib, G.sum_augLaplacian_mulVec] at hbal
      push_cast at hbal; rw [Finset.sum_add_distrib] at hbal
      have hs : ∑ w : V, ((Pi.single r k : V → ℕ) w : ℤ) = k := by simp [Pi.single_apply]
      rw [hs] at hbal
      have hsum1 : ∑ w : V, G.abacusOdometer (G.criticalLoading + Pi.single r k) w = k := by
        exact_mod_cast (show ∑ w : V,
          (G.abacusOdometer (G.criticalLoading + Pi.single r k) w : ℤ) = k by omega)
      have hsum2 : ∑ w : V, G.abacusOdometer (G.criticalLoading + Pi.single r k) w =
          q * G.restorationTotal r := by rw [hfq, restorationTotal_def, Finset.mul_sum]; rfl
      exact ⟨q, by linarith⟩
  · rintro ⟨q, rfl⟩; by_cases hq0 : q = 0
    · subst hq0; simp
    · let f : V → ℕ := q • G.abacusRestoration r
      have hmul : G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) =
          ((G.restorationTotal r * q : ℕ) : ℤ) • Pi.single r 1 := by
        have h1 : (fun v ↦ (f v : ℤ)) =
            (q : ℤ) • (fun v ↦ (G.abacusRestoration r v : ℤ)) := by ext v; simp [f]
        rw [h1, Matrix.mulVec_smul, G.augLaplacian_mulVec_abacusRestoration, smul_smul]
        congr 1; push_cast; ring
      have hf_res : G.IsRestorationVector r f :=
        ⟨by simp [f, mul_pos (Nat.pos_of_ne_zero hq0) (G.abacusRestoration_root_pos r)], _, hmul⟩
      have hsum : ∑ w : V, f w = G.restorationTotal r * q := by
        simp [f, restorationTotal_def, Finset.mul_sum, mul_comm]
      rw [G.abacusStepConfig_eq_abacusStabilize, ← hsum]
      exact hf_res.abacusStabilize_eq_criticalLoading

/-- Dropping `G.restorationTotal r` chips at `r` restores critical loading. -/
theorem abacusStepConfig_restorationTotal (r : V) :
    G.abacusStepConfig r (G.restorationTotal r) = G.criticalLoading :=
  (G.abacusStepConfig_eq_criticalLoading_iff r (G.restorationTotal r)).mpr dvd_rfl

/-- `G.restorationTotal r` is the **first positive return** to critical loading. -/
theorem abacusStepConfig_ne_criticalLoading_of_pos_of_lt (r : V) {k : ℕ} (hk0 : 0 < k)
    (hk : k < G.restorationTotal r) : G.abacusStepConfig r k ≠ G.criticalLoading := by
  rw [ne_eq, G.abacusStepConfig_eq_criticalLoading_iff]; exact Nat.not_dvd_of_pos_of_lt hk0 hk

/-- At `k = G.restorationTotal r`, cumulative firing counts equal `G.abacusRestoration r`. -/
theorem abacusStepSinks_restorationTotal (r : V) :
    G.abacusStepSinks r (G.restorationTotal r) = G.abacusRestoration r := by
  rw [G.abacusStepSinks_eq_abacusOdometer, restorationTotal_def]
  exact (G.isRestorationVector_abacusRestoration r).abacusOdometer_eq

end Restoration

section IsoRestoration

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]

/-- Graph isomorphisms preserve restoration vectors via pullback. -/
theorem Iso.isRestorationVector_comp (e : G ≃g G') (r : V) (f : W → ℕ) :
    G.IsRestorationVector r (f ∘ e) ↔ G'.IsRestorationVector (e r) f := by
  simp only [isRestorationVector_iff, Function.comp_apply]
  refine and_congr Iff.rfl (exists_congr fun N ↦ ?_)
  let fZ : W → ℤ := fun w ↦ (f w : ℤ); have hiso := e.augLaplacian_mulVec ℤ fZ
  have hsingle :
      (fun v ↦ ((N : ℤ) • (Pi.single (e r) 1 : W → ℤ)) (e v)) = (N : ℤ) • Pi.single r 1 := by
    ext v; simp [Pi.single_apply, e.apply_eq_iff_eq]
  change G.augLaplacian ℤ *ᵥ (fZ ∘ e) = (N : ℤ) • Pi.single r 1 ↔
    G'.augLaplacian ℤ *ᵥ fZ = (N : ℤ) • Pi.single (e r) 1
  constructor
  · intro h; ext w
    have h1 := congrFun hiso (e.symm w); have h2 := congrFun h (e.symm w)
    have hs := congrFun hsingle (e.symm w)
    simp only [Function.comp_apply, e.apply_symm_apply] at h1 hs
    exact h1.symm.trans (h2.trans hs.symm)
  · intro h; rw [hiso, h]; exact hsingle

/-- Graph isomorphisms intertwine minimal restoration vectors. -/
theorem Iso.abacusRestoration_comp (e : G ≃g G') (r : V) :
    G'.abacusRestoration (e r) ∘ e = G.abacusRestoration r := by
  have hres1 :=
    (e.isRestorationVector_comp r _).mpr (G'.isRestorationVector_abacusRestoration (e r))
  have hres2 : G'.IsRestorationVector (e r) (G.abacusRestoration r ∘ e.symm) := by
    rw [← e.isRestorationVector_comp r]
    have hcomp : (G.abacusRestoration r ∘ e.symm) ∘ e = G.abacusRestoration r := by ext v; simp
    rw [hcomp]; exact G.isRestorationVector_abacusRestoration r
  exact abacusRestoration_eq_of_isRestorationVector_le hres1
    (by simpa using G'.abacusRestoration_root_le (e r) hres2)

/-- Graph isomorphisms preserve `restorationTotal`. -/
theorem Iso.restorationTotal_comp (e : G ≃g G') (r : V) :
    G'.restorationTotal (e r) = G.restorationTotal r := by
  rw [restorationTotal_def, restorationTotal_def, ← e.abacusRestoration_comp r]
  exact (e.toEquiv.sum_comp (G'.abacusRestoration (e r))).symm

/-- Graph isomorphisms preserve Pass-the-Buck winning probabilities. -/
theorem Iso.passTheBuckWinProb_comp (e : G ≃g G') (r v : V) :
    G'.passTheBuckWinProb (e r) (e v) = G.passTheBuckWinProb r v := by
  rw [G'.passTheBuckWinProb_eq_abacusRestoration, G.passTheBuckWinProb_eq_abacusRestoration,
    e.restorationTotal_comp r]
  have hv := congrFun (e.abacusRestoration_comp r) v
  simp only [Function.comp_apply] at hv; rw [hv]

end IsoRestoration

section Witnesses

/-- Concrete restoration vector on `pathGraph 2`: `(pathGraph 2).abacusRestoration 0 = ![2, 1]`
and `(pathGraph 2).restorationTotal 0 = 3`. -/
theorem abacusRestoration_pathGraph_two :
    (pathGraph 2).abacusRestoration 0 = ![2, 1] ∧ (pathGraph 2).restorationTotal 0 = 3 := by
  let G := pathGraph 2; let f : Fin 2 → ℕ := ![2, 1]
  have hdeg : ∀ v : Fin 2, G.degree v = 1 := fun v ↦ by fin_cases v <;> decide
  have hn0 : G.neighborFinset 0 = {1} := by ext w; fin_cases w <;> decide
  have hn1 : G.neighborFinset 1 = {0} := by ext w; fin_cases w <;> decide
  have hmul : G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (3 : ℤ) • Pi.single 0 1 := by
    ext v; rw [G.augLaplacian_mulVec_apply]; fin_cases v <;> simp [f, hdeg, hn0, hn1]
  have hge2 : 2 ≤ G.abacusRestoration 0 0 := by
    by_contra! hlt
    have h01 : G.abacusRestoration 0 0 = 1 := by have := G.abacusRestoration_root_pos 0; omega
    have h1 := congrFun (G.augLaplacian_mulVec_abacusRestoration 0) 1
    rw [G.augLaplacian_mulVec_apply, hn1, hdeg 1] at h1; simp [h01] at h1; omega
  have hrest : G.abacusRestoration 0 = f :=
    (abacusRestoration_eq_of_isRestorationVector_le ⟨by norm_num [f], 3, hmul⟩
      (by simpa [f] using hge2)).symm
  exact ⟨hrest, by rw [restorationTotal_def, hrest]; simp [f, Fin.sum_univ_two]⟩

/-- Exact Pass-the-Buck winning probabilities on `pathGraph 2`: `2 / 3` and `1 / 3`. -/
theorem passTheBuckWinProb_pathGraph_two :
    (pathGraph 2).passTheBuckWinProb 0 0 = 2 / 3 ∧
      (pathGraph 2).passTheBuckWinProb 0 1 = 1 / 3 := by
  obtain ⟨h, t⟩ := abacusRestoration_pathGraph_two
  rw [(pathGraph 2).passTheBuckWinProb_eq_abacusRestoration 0 0,
    (pathGraph 2).passTheBuckWinProb_eq_abacusRestoration 0 1, h, t]; norm_num

/-- Concrete restoration vector on `K₃`:
`(completeGraph (Fin 3)).abacusRestoration 0 = ![2, 1, 1]` and
`(completeGraph (Fin 3)).restorationTotal 0 = 4`. -/
theorem abacusRestoration_completeGraph_three :
    (completeGraph (Fin 3)).abacusRestoration 0 = ![2, 1, 1] ∧
      (completeGraph (Fin 3)).restorationTotal 0 = 4 := by
  let G := completeGraph (Fin 3); let f : Fin 3 → ℕ := ![2, 1, 1]
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have hn0 : G.neighborFinset 0 = {1, 2} := by ext w; fin_cases w <;> decide
  have hn1 : G.neighborFinset 1 = {0, 2} := by ext w; fin_cases w <;> decide
  have hn2 : G.neighborFinset 2 = {0, 1} := by ext w; fin_cases w <;> decide
  have hmul : G.augLaplacian ℤ *ᵥ (fun v ↦ (f v : ℤ)) = (4 : ℤ) • Pi.single 0 1 := by
    ext v; rw [G.augLaplacian_mulVec_apply]; fin_cases v <;> simp [f, hdeg, hn0, hn1, hn2]
  have hge2 : 2 ≤ G.abacusRestoration 0 0 := by
    by_contra! hlt
    have h01 : G.abacusRestoration 0 0 = 1 := by have := G.abacusRestoration_root_pos 0; omega
    have h1 := congrFun (G.augLaplacian_mulVec_abacusRestoration 0) 1
    have h2 := congrFun (G.augLaplacian_mulVec_abacusRestoration 0) 2
    rw [G.augLaplacian_mulVec_apply, hn1, hdeg 1] at h1
    rw [G.augLaplacian_mulVec_apply, hn2, hdeg 2] at h2
    simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), h01] at h1 h2; omega
  have hrest : G.abacusRestoration 0 = f :=
    (abacusRestoration_eq_of_isRestorationVector_le ⟨by norm_num [f], 4, hmul⟩
      (by simpa [f] using hge2)).symm
  exact ⟨hrest, by rw [restorationTotal_def, hrest]; simp [f, Fin.sum_univ_three]⟩

/-- Exact Pass-the-Buck winning probabilities on `K₃`: `1 / 2`, `1 / 4`, `1 / 4`. -/
theorem passTheBuckWinProb_completeGraph_three :
    (completeGraph (Fin 3)).passTheBuckWinProb 0 0 = 1 / 2 ∧
      (completeGraph (Fin 3)).passTheBuckWinProb 0 1 = 1 / 4 ∧
      (completeGraph (Fin 3)).passTheBuckWinProb 0 2 = 1 / 4 := by
  obtain ⟨h, t⟩ := abacusRestoration_completeGraph_three
  rw [(completeGraph (Fin 3)).passTheBuckWinProb_eq_abacusRestoration 0 0,
    (completeGraph (Fin 3)).passTheBuckWinProb_eq_abacusRestoration 0 1,
    (completeGraph (Fin 3)).passTheBuckWinProb_eq_abacusRestoration 0 2, h, t]; norm_num

/-- Sharpness witness: on `pathGraph 2`, `fun _ ↦ 1` is not a restoration vector at `0`. -/
theorem not_isRestorationVector_const_one_pathGraph_two :
    ¬ (pathGraph 2).IsRestorationVector 0 (fun _ ↦ 1) := by
  rintro ⟨_, N, hN⟩; have h1 := congrFun hN 1
  have hdeg1 : (pathGraph 2).degree 1 = 1 := by decide
  have hn1 : (pathGraph 2).neighborFinset 1 = {0} := by ext w; fin_cases w <;> decide
  rw [(pathGraph 2).augLaplacian_mulVec_apply, hdeg1, hn1] at h1; simp at h1

/-- Sharpness witness: starting strictly below critical loading at `c = ![1, 0]` on `pathGraph 2`
and dropping `restorationTotal 0 = 3` chips at `0` stabilizes back to `c ≠ criticalLoading`. -/
theorem abacusStabilize_below_criticalLoading_ne_pathGraph_two :
    let c : Fin 2 → ℕ := ![1, 0]
    (∀ v : Fin 2, c v ≤ (pathGraph 2).criticalLoading v) ∧
      (pathGraph 2).abacusStabilize (c + Pi.single 0 ((pathGraph 2).restorationTotal 0)) = c ∧
      (pathGraph 2).abacusStabilize (c + Pi.single 0 ((pathGraph 2).restorationTotal 0)) ≠
        (pathGraph 2).criticalLoading := by
  intro c; have htot : (pathGraph 2).restorationTotal 0 = 3 := abacusRestoration_pathGraph_two.2
  have hdeg : ∀ v : Fin 2, (pathGraph 2).degree v = 1 := fun v ↦ by fin_cases v <;> decide
  have hadj01 : (pathGraph 2).Adj 0 1 := by decide
  have hadj10 : (pathGraph 2).Adj 1 0 := by decide
  have hsing : (Pi.single 0 3 : Fin 2 → ℕ) = ![3, 0] := by ext i; fin_cases i <;> simp
  have hle : ∀ v : Fin 2, c v ≤ (pathGraph 2).criticalLoading v := fun v ↦ by
    fin_cases v <;> simp [c, hdeg]
  have hleg : (pathGraph 2).IsLegalAbacusSeq (c + Pi.single 0 3) [0, 0, 1] := by
    rw [hsing, isLegalAbacusSeq_cons]; refine ⟨by simp [c, hdeg], ?_⟩
    rw [isLegalAbacusSeq_cons]; refine ⟨by simp [isLegalAbacusFire_iff, c, hdeg], ?_⟩
    rw [isLegalAbacusSeq_cons]
    exact ⟨by simp [isLegalAbacusFire_iff, c, hadj01, hdeg], (pathGraph 2).isLegalAbacusSeq_nil _⟩
  have hfire : (pathGraph 2).abacusFireSeq [0, 0, 1] (c + Pi.single 0 3) = c := by
    rw [hsing]; ext v; fin_cases v <;> simp [c, hdeg, hadj01, hadj10]
  have heq : (pathGraph 2).abacusStabilize (c + Pi.single 0 ((pathGraph 2).restorationTotal 0)) =
      c := by
    rw [htot]; exact (abacusStabilize_eq_of_isLegalAbacusSeq hleg
      (hfire.symm ▸ fun v ↦ le_trans (hle v) (by simp [hdeg]))).trans hfire
  refine ⟨hle, heq, ?_⟩; rw [heq]; intro hcrit; have h1 := congrFun hcrit 1; simp [c, hdeg] at h1

end Witnesses

end SimpleGraph
