module

public import PaperLib.Algebra.ContinuedFractions.JacobiPerron.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence, Dual-Cone Collapse, and Effros–Shen Divergence of Jacobi–Perron Fractions

Analytic convergence theory of multidimensional Jacobi–Perron continued fractions in dimension
`m + 2`: projective column convergence, nested dual-cone collapse (`Order.unimodularDualConeInter`),
unique dimension states, Perron's bounded-ratio convergence theorem, floor-orbit convergence,
periodic Perron eigenvectors, and the Effros–Shen `3 × 3` divergence/sharpness dichotomy.

## Main declarations

- `JacobiPerron.convergentRatio`, `JacobiPerron.IsJacobiPerronConvergentTo`,
  `JacobiPerron.IsJacobiPerronConvergent`, `JacobiPerron.not_isJacobiPerronConvergent_zero`
- `JacobiPerron.dualConeInter_eq_image_cumulMatrix_shift`,
  `JacobiPerron.isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray`,
  `JacobiPerron.pos_of_mem_dualConeInter_ne_zero`,
  `JacobiPerron.isJacobiPerronConvergent_iff_existsUnique_dimensionState`,
  `JacobiPerron.isJacobiPerronConvergent_iff_stateSpace_subsingleton`
- `JacobiPerron.IsPerronBoundedRatio`,
  `JacobiPerron.isJacobiPerronConvergent_of_isPerronBoundedRatio`,
  `JacobiPerron.isJacobiPerronConvergent_dim_two`,
  `JacobiPerron.isJacobiPerronConvergentTo_jpDigits_of_isNonTerminating`,
  `JacobiPerron.isJacobiPerronConvergent_jpDigits_iff_isNonTerminating`
- `JacobiPerron.isJacobiPerronConvergent_of_periodic`,
  `JacobiPerron.periodic_exists_perronEigenvector`,
  `JacobiPerron.isJacobiPerronConvergentTo_const_of_eigenvector`,
  `JacobiPerron.isJacobiPerronConvergentTo_const_one_goldenRatio`,
  `JacobiPerron.exists_supergolden_convergent_dim_three`
- `JacobiPerron.effrosShenDigits`, `JacobiPerron.not_exists_jpDigits_eq_effrosShenDigits`,
  `JacobiPerron.exists_linearIndependent_mem_dualConeInter_effrosShen_of_monotone`,
  `JacobiPerron.not_isJacobiPerronConvergent_effrosShen_of_monotone`,
  `JacobiPerron.exists_distinct_dimensionStates_effrosShen_of_monotone`,
  `JacobiPerron.effrosShenDivergentBeta`, `JacobiPerron.effrosShenCounterexampleBeta`,
  `JacobiPerron.isJacobiPerronConvergent_effrosShenCounterexample`,
  `JacobiPerron.existsUnique_dimensionState_effrosShenCounterexample`
-/

public section

namespace JacobiPerron

/-! ### Internal Helpers -/

private lemma map_mul_real {n : ℕ} (A C : Matrix (Fin n) (Fin n) ℤ) :
    (A * C).map (Int.cast : ℤ → ℝ) = A.map Int.cast * C.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private lemma map_one_real {n : ℕ} : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma partialMatrix_map_real {m : ℕ} (b : Fin (m + 1) → ℤ) :
    (partialMatrix b).map (Int.cast : ℤ → ℝ) = partialMatrix (fun i ↦ (b i : ℝ)) :=
  partialMatrix_map (Int.castRingHom ℝ) b

private lemma cumulMatrix_map_mul_inv {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) :
    ((cumulMatrix B k).map (Int.cast : ℤ → ℝ)) *
      (((cumulMatrixGL B k)⁻¹).val.map (Int.cast : ℤ → ℝ)) = 1 := by
  rw [← map_mul_real, ← cumulMatrixGL_val, Units.mul_inv, map_one_real]

private lemma inv_map_mul_cumulMatrix_map {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) :
    (((cumulMatrixGL B k)⁻¹).val.map (Int.cast : ℤ → ℝ)) *
      ((cumulMatrix B k).map (Int.cast : ℤ → ℝ)) = 1 := by
  rw [← map_mul_real, ← cumulMatrixGL_val, Units.inv_mul, map_one_real]

private lemma dualConeInter_inv_step {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (w : Fin (m + 2) → ℝ)
    (k : ℕ) : (((cumulMatrixGL B k)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec w =
      ((partialMatrix (B k)).map (Int.cast : ℤ → ℝ)).mulVec
        ((((cumulMatrixGL B (k + 1))⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec w) := by
  rw [Matrix.mulVec_mulVec, ← map_mul_real]; congr 2; rw [← partialMatrixGL_val]
  exact (by rw [← Units.val_mul, cumulMatrixGL_succ, mul_inv_rev, mul_inv_cancel_left] :
    (partialMatrixGL (B k)).val * ((cumulMatrixGL B (k + 1))⁻¹).val =
        ((cumulMatrixGL B k)⁻¹).val).symm

private lemma continuous_mulVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Continuous (fun w : Fin n → ℝ ↦ M.mulVec w i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

private lemma one_le_cumulMatrix_zero_row {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∀ k, 1 ≤ B k (Fin.last m)) {k : ℕ} (hk : m + 2 ≤ k)
    (j : Fin (m + 2)) : 1 ≤ cumulMatrix B k 0 j := by
  rw [show cumulMatrix B k 0 j = cumulMatrix B (k + j.val - (m + 1)) 0 (Fin.last (m + 1)) by
    rw [cumulMatrix_col_eq_add_zero B k 0 j,
      cumulMatrix_col_eq_add_zero B (k + j.val - (m + 1)) 0 (Fin.last (m + 1)), Fin.val_last]
    congr 1; omega]
  exact one_le_cumulMatrix_zero_last hB (fun t _ ↦ hlast t) (by omega)

private noncomputable def winMax (w : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (w + 1))).sup' Finset.univ_nonempty fun j ↦ r (k + j.val)

private noncomputable def winMin (w : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  (Finset.univ : Finset (Fin (w + 1))).inf' Finset.univ_nonempty fun j ↦ r (k + j.val)

private lemma winMax_ge (w : ℕ) (r : ℕ → ℝ) (k : ℕ) (j : Fin (w + 1)) :
    r (k + j.val) ≤ winMax w r k := Finset.le_sup' (fun j : Fin (w + 1) ↦ r (k + j.val)) (by simp)

private lemma winMin_le (w : ℕ) (r : ℕ → ℝ) (k : ℕ) (j : Fin (w + 1)) :
    winMin w r k ≤ r (k + j.val) := Finset.inf'_le (fun j : Fin (w + 1) ↦ r (k + j.val)) (by simp)

private lemma winMax_antitone {w : ℕ} {r : ℕ → ℝ} (h : ∀ k, r (k + (w + 1)) ≤ winMax w r k) :
    Antitone (winMax w r) := antitone_nat_of_succ_le fun k ↦ Finset.sup'_le _ _ fun j _ ↦
  Fin.lastCases (by simpa [Nat.add_assoc, Nat.add_comm 1 w] using h k)
    (fun j' ↦ by simpa [Nat.add_assoc, Nat.add_comm 1] using winMax_ge w r k j'.succ) j

private lemma winMin_monotone {w : ℕ} {r : ℕ → ℝ} (h : ∀ k, winMin w r k ≤ r (k + (w + 1))) :
    Monotone (winMin w r) := monotone_nat_of_le_succ fun k ↦ Finset.le_inf' _ _ fun j _ ↦
  Fin.lastCases (by simpa [Nat.add_assoc, Nat.add_comm 1 w] using h k)
    (fun j' ↦ by simpa [Nat.add_assoc, Nat.add_comm 1] using winMin_le w r k j'.succ) j

private lemma exists_tendsto_of_winOsc {w step : ℕ} {r : ℕ → ℝ} {ρ : ℝ} (hstep : 0 < step)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : Monotone (winMin w r)) (hM : Antitone (winMax w r))
    (hc : ∀ n, winMax w r ((n + 1) * step) - winMin w r ((n + 1) * step) ≤
      ρ * (winMax w r (n * step) - winMin w r (n * step))) :
    ∃ θ : ℝ, Filter.Tendsto r Filter.atTop (nhds θ) ∧ ∀ k, winMin w r k ≤ θ := by
  let L := winMin w r; let M := winMax w r; let ω : ℕ → ℝ := fun k ↦ M k - L k
  have hLr : ∀ k, L k ≤ r k := fun k ↦ by simpa using winMin_le w r k 0
  have hrM : ∀ k, r k ≤ M k := fun k ↦ by simpa using winMax_ge w r k 0
  have hpow : ∀ n, ω (n * step) ≤ ρ ^ n * ω 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => exact (hc n).trans ((mul_le_mul_of_nonneg_left ih hρ0).trans_eq
        (by rw [pow_succ']; ring))
  have hω : Filter.Tendsto ω Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun k ↦ ρ ^ (k / step) * ω 0)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b * step, fun _ hn ↦ (Nat.le_div_iff_mul_le hstep).mpr hn⟩)).mul_const (ω 0))
      (fun k ↦ sub_nonneg.mpr ((hLr k).trans (hrM k))) fun k ↦
        (sub_le_sub (hM (Nat.div_mul_le_self k step)) (hL (Nat.div_mul_le_self k step))).trans
          (hpow _)
  have hL_lim : Filter.Tendsto L Filter.atTop (nhds (⨆ k, L k)) := tendsto_atTop_ciSup hL
    ⟨M 0, by rintro _ ⟨k, rfl⟩; exact ((hLr k).trans (hrM k)).trans (hM k.zero_le)⟩
  exact ⟨⨆ k, L k,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hL_lim (by simpa [ω] using hL_lim.add hω) hLr hrM,
    fun k ↦ ge_of_tendsto hL_lim (Filter.eventually_atTop.mpr ⟨k, fun _ hn ↦ hL hn⟩)⟩

private lemma not_ray_of_linearIndependent {n : ℕ} {S : Set (Fin n → ℝ)} {U V : Fin n → ℝ}
    (hU : U ∈ S) (hV : V ∈ S) (hlin : LinearIndependent ℝ ![U, V]) :
    ¬ ∃ v : Fin n → ℝ, S = {w : Fin n → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • v} := by
  rintro ⟨v, hray⟩; rw [hray] at hU hV; obtain ⟨c₁, _, rfl⟩ := hU; obtain ⟨c₂, _, rfl⟩ := hV
  have hdep := Fintype.linearIndependent_iff.mp hlin
  by_cases hc₁ : c₁ = 0
  · subst hc₁; have := hdep ![1, 0] (by simp [Fin.sum_univ_two]) 0; norm_num at this
  · exact hc₁ (neg_eq_zero.mp (by simpa using hdep ![c₂, -c₁] (by
      rw [Fin.sum_univ_two]; ext i; simp; ring) 1))

/-! ### Convergent Ratios and Projective Convergence -/

section ConvergenceDefs

/-- The `i`-th projective convergent ratio `P_k(B)_{i+1, m+1} / P_k(B)_{0, m+1}`. -/
noncomputable def convergentRatio {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ)
    (i : Fin (m + 1)) : ℝ :=
  ((cumulMatrix B k i.succ (Fin.last (m + 1)) : ℤ) : ℝ) /
    ((cumulMatrix B k 0 (Fin.last (m + 1)) : ℤ) : ℝ)

theorem convergentRatio_def {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) (i : Fin (m + 1)) :
    convergentRatio B k i = ((cumulMatrix B k i.succ (Fin.last (m + 1)) : ℤ) : ℝ) /
      ((cumulMatrix B k 0 (Fin.last (m + 1)) : ℤ) : ℝ) := by rfl

theorem convergentRatio_eq_col_zero {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (k : ℕ) (i : Fin (m + 1)) :
    convergentRatio B k i = ((cumulMatrix B (k + (m + 1)) i.succ 0 : ℤ) : ℝ) /
      ((cumulMatrix B (k + (m + 1)) 0 0 : ℤ) : ℝ) := by
  rw [convergentRatio_def, cumulMatrix_col_eq_add_zero B k i.succ (Fin.last (m + 1)),
    cumulMatrix_col_eq_add_zero B k 0 (Fin.last (m + 1)), Fin.val_last]

theorem convergentRatio_nonneg {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k j, 0 ≤ B k j) (k : ℕ)
    (i : Fin (m + 1)) : 0 ≤ convergentRatio B k i :=
  div_nonneg (Int.cast_nonneg (cumulMatrix_nonneg hB k i.succ (Fin.last (m + 1))))
    (Int.cast_nonneg (cumulMatrix_nonneg hB k 0 (Fin.last (m + 1))))

/-- `B` converges to `θ` when `cumulMatrix B k 0 (Fin.last (m + 1)) > 0` eventually and every
`convergentRatio B k i → θ i`. -/
def IsJacobiPerronConvergentTo {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) (θ : Fin (m + 1) → ℝ) : Prop :=
  (∀ᶠ k in Filter.atTop, 0 < cumulMatrix B k 0 (Fin.last (m + 1))) ∧
    ∀ i : Fin (m + 1), Filter.Tendsto (fun k ↦ convergentRatio B k i) Filter.atTop (nhds (θ i))

theorem isJacobiPerronConvergentTo_iff {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    {θ : Fin (m + 1) → ℝ} : IsJacobiPerronConvergentTo B θ ↔
      (∀ᶠ k in Filter.atTop, 0 < cumulMatrix B k 0 (Fin.last (m + 1))) ∧
        ∀ i : Fin (m + 1),
          Filter.Tendsto (fun k ↦ convergentRatio B k i) Filter.atTop (nhds (θ i)) := Iff.rfl

theorem IsJacobiPerronConvergentTo.unique {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    {θ₁ θ₂ : Fin (m + 1) → ℝ} (h₁ : IsJacobiPerronConvergentTo B θ₁)
    (h₂ : IsJacobiPerronConvergentTo B θ₂) : θ₁ = θ₂ :=
  funext fun i ↦ tendsto_nhds_unique (h₁.2 i) (h₂.2 i)

theorem IsJacobiPerronConvergentTo.eventually_col_pos {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    {θ : Fin (m + 1) → ℝ} (h : IsJacobiPerronConvergentTo B θ) (j : Fin (m + 2)) :
    ∀ᶠ k in Filter.atTop, 0 < cumulMatrix B k 0 j := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h.1
  refine Filter.eventually_atTop.mpr ⟨N + (m + 1), fun k hk ↦ ?_⟩
  rw [show cumulMatrix B k 0 j = cumulMatrix B (k + j.val - (m + 1)) 0 (Fin.last (m + 1)) by
    rw [cumulMatrix_col_eq_add_zero B k 0 j,
      cumulMatrix_col_eq_add_zero B (k + j.val - (m + 1)) 0 (Fin.last (m + 1)), Fin.val_last]
    congr 1; omega]
  exact hN _ (by omega)

theorem IsJacobiPerronConvergentTo.tendsto_col {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    {θ : Fin (m + 1) → ℝ} (h : IsJacobiPerronConvergentTo B θ) (i : Fin (m + 1))
    (j : Fin (m + 2)) : Filter.Tendsto
      (fun k ↦ ((cumulMatrix B k i.succ j : ℤ) : ℝ) / ((cumulMatrix B k 0 j : ℤ) : ℝ))
      Filter.atTop (nhds (θ i)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat (m + 1)]
  refine ((h.2 i).comp (Filter.tendsto_add_atTop_nat j.val)).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [convergentRatio_eq_col_zero, cumulMatrix_col_eq_add_zero B (k + (m + 1)) i.succ j,
    cumulMatrix_col_eq_add_zero B (k + (m + 1)) 0 j,
    show k + (m + 1) + j.val = k + j.val + (m + 1) by omega]

/-- A Jacobi–Perron digit sequence `B` is convergent if it converges to some `θ`. -/
def IsJacobiPerronConvergent {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) : Prop :=
  ∃ θ : Fin (m + 1) → ℝ, IsJacobiPerronConvergentTo B θ

theorem isJacobiPerronConvergent_iff {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ} :
    IsJacobiPerronConvergent B ↔ ∃ θ : Fin (m + 1) → ℝ, IsJacobiPerronConvergentTo B θ := Iff.rfl

private lemma partialMatrix_zero_pow_dim {R : Type*} [Semiring R] (m : ℕ) :
    (partialMatrix (0 : Fin (m + 1) → R)) ^ (m + 2) = 1 := by
  ext i j; rw [← cumulMatrix_const, cumulMatrix_col_eq_add_zero,
    show m + 2 + j.val = j.val + (m + 2) by omega, cumulMatrix_bernstein_recurrence]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [← Nat.zero_add j.val, ← cumulMatrix_col_eq_add_zero (fun _ ↦ (0 : Fin (m + 1) → R)) 0 i j,
    cumulMatrix_zero]

/-- The zero digit sequence diverges in every dimension `m + 2`. -/
theorem not_isJacobiPerronConvergent_zero (m : ℕ) :
    ¬ IsJacobiPerronConvergent (0 : ℕ → Fin (m + 1) → ℤ) := by
  rintro ⟨_, hpos, _⟩; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hpos
  have hper : cumulMatrix (0 : ℕ → Fin (m + 1) → ℤ) (N * (m + 2)) = 1 := by
    change cumulMatrix (fun _ ↦ (0 : Fin (m + 1) → ℤ)) (N * (m + 2)) = 1
    rw [cumulMatrix_const, mul_comm, pow_mul, partialMatrix_zero_pow_dim m, one_pow]
  have hlt := hN (N * (m + 2)) (Nat.le_mul_of_pos_right N (by omega))
  rw [hper, Matrix.one_apply_ne (Fin.last_pos (n := m)).ne] at hlt; exact lt_irrefl 0 hlt

end ConvergenceDefs

/-! ### Dual-Cone Ray Collapse and Unique Dimension States -/

section DualConeRayBridge

/-- Stage-`N` shift identity `K*(B) = P_N(B) '' K*(k ↦ B (N + k))`. -/
theorem dualConeInter_eq_image_cumulMatrix_shift {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (N : ℕ) :
    Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) =
      ((cumulMatrix B N).map (Int.cast : ℤ → ℝ)).mulVec ''
        Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B (N + k))) := by
  ext w; constructor
  · intro hw; refine ⟨(((cumulMatrixGL B N)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec w, ?_,
      by rw [Matrix.mulVec_mulVec, cumulMatrix_map_mul_inv, Matrix.one_mulVec]⟩
    rw [mem_unimodularDualConeInter_jacobiPerron_iff] at hw ⊢; intro k
    obtain ⟨q, hq, heq⟩ := hw (N + k)
    exact ⟨q, hq, by rw [← heq, cumulMatrix_add, map_mul_real, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, inv_map_mul_cumulMatrix_map, Matrix.one_mul]⟩
  · rintro ⟨u, hu, rfl⟩; rw [mem_unimodularDualConeInter_jacobiPerron_iff] at hu ⊢; intro k
    obtain ⟨q, hq, heq⟩ := hu k; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_add_left k N)
    refine ⟨((cumulMatrix (fun j ↦ B (k + j)) d).map (Int.cast : ℤ → ℝ)).mulVec q, fun i ↦ ?_, ?_⟩
    · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (Int.cast_nonneg (cumulMatrix_nonneg (fun s r ↦ hB (k + s) r) d i j)) (hq j)
    · rw [Matrix.mulVec_mulVec, ← map_mul_real, ← cumulMatrix_add, ← hd, cumulMatrix_add,
        map_mul_real, ← Matrix.mulVec_mulVec, heq]

private lemma cumulMatrix_col_mem_stage_image {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) {n k : ℕ} (hnk : n ≤ k) (j i : Fin (m + 2)) :
    0 ≤ ((((cumulMatrixGL B n)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec
      (fun r ↦ ((cumulMatrix B k r j : ℤ) : ℝ))) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
  rw [show (fun r ↦ ((cumulMatrix B (n + d) r j : ℤ) : ℝ)) =
      ((cumulMatrix B (n + d)).map (Int.cast : ℤ → ℝ)).mulVec (Pi.single j 1) by
    ext r; simp [Matrix.mulVec_single], cumulMatrix_add, map_mul_real, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, inv_map_mul_cumulMatrix_map, Matrix.one_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg
    (Int.cast_nonneg (cumulMatrix_nonneg (fun s t ↦ hB (n + s) t) d i r))
    (by by_cases h : r = j <;> simp [h])

private lemma tendsto_scaled_col_mem_dualConeInter {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) {φ : ℕ → ℕ} (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop)
    {c : ℕ → ℝ} (hc : ∀ᶠ n in Filter.atTop, 0 < c n) (j : Fin (m + 2)) {L : Fin (m + 2) → ℝ}
    (hL : Filter.Tendsto (fun n r ↦ ((cumulMatrix B (φ n) r j : ℤ) : ℝ) / c n)
      Filter.atTop (nhds L)) :
    L ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) := by
  rw [mem_unimodularDualConeInter_jacobiPerron_inv_iff]; intro r i
  refine ge_of_tendsto (((continuous_mulVec_apply _ i).tendsto _).comp hL) ?_
  filter_upwards [hc, hφ.eventually (Filter.eventually_ge_atTop r)] with n hcn hnr
  dsimp only [Function.comp_apply]
  rw [show (fun t ↦ ((cumulMatrix B (φ n) t j : ℤ) : ℝ) / c n) =
      (c n)⁻¹ • (fun t ↦ ((cumulMatrix B (φ n) t j : ℤ) : ℝ)) from
        funext fun _ ↦ div_eq_inv_mul _ _, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hcn.le) (cumulMatrix_col_mem_stage_image hB hnr j i)

private lemma col_sum_pos_of_nonneg {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i)
    (k : ℕ) (j : Fin (m + 2)) : 0 < ∑ i : Fin (m + 2), ((cumulMatrix B k i j : ℤ) : ℝ) := by
  have ⟨i₀, hi₀⟩ : ∃ i, 1 ≤ cumulMatrix B k i j := by
    by_contra hall; push Not at hall
    have hz : ∀ i, cumulMatrix B k i j = 0 := fun i ↦ by
      have := cumulMatrix_nonneg hB k i j; have := hall i; omega
    have hid := congrFun (congrFun (cumulMatrixGL B k).inv_val j) j
    simp [Matrix.mul_apply, hz] at hid
  exact (zero_lt_one.trans_le (by exact_mod_cast hi₀ : (1 : ℝ) ≤ _)).trans_le (Finset.single_le_sum
    (f := fun i : Fin (m + 2) ↦ ((cumulMatrix B k i j : ℤ) : ℝ))
    (fun i _ ↦ Int.cast_nonneg (cumulMatrix_nonneg hB k i j)) (Finset.mem_univ i₀))

/-- **Core Equivalence**: for every nonnegative `B` and `θ`, `IsJacobiPerronConvergentTo B θ` holds
iff the nested dual-cone intersection collapses to the ray `ℝ_{≥ 0} • (1, θ)`. -/
theorem isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i) (θ : Fin (m + 1) → ℝ) :
    IsJacobiPerronConvergentTo B θ ↔
      Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) =
        {w : Fin (m + 2) → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • Fin.cons 1 θ} := by
  constructor
  · intro hconv
    have hθ_mem : Fin.cons 1 θ ∈
        Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) :=
      tendsto_scaled_col_mem_dualConeInter hB Filter.tendsto_id
        (hconv.1.mono fun _ hk ↦ Int.cast_pos.mpr hk) (Fin.last (m + 1))
        (tendsto_pi_nhds.mpr fun r ↦ Fin.cases (tendsto_const_nhds.congr'
          (hconv.1.mono fun _ hk ↦ (div_self (Int.cast_pos.mpr hk).ne').symm))
          (fun i' ↦ by simpa [convergentRatio] using hconv.2 i') r)
    ext w; constructor
    · intro hw
      have hw0 : 0 ≤ w 0 := by
        simpa [map_one_real] using (mem_unimodularDualConeInter_jacobiPerron_inv_iff B).mp hw 0 0
      refine ⟨w 0, hw0, funext fun r ↦ Fin.cases (by simp) (fun i ↦ ?_) r⟩
      simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
      suffices hzero : |w i.succ - w 0 * θ i| = 0 by linarith [abs_eq_zero.mp hzero]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
      rw [zero_add]; have hden : 0 < w 0 + 1 := by linarith
      obtain ⟨k, hk⟩ := (Filter.eventually_all.mpr fun j ↦ (hconv.eventually_col_pos j).and <|
        (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hconv.tendsto_col i j)
          (ε / (w 0 + 1)) (div_pos hε hden))).mono fun _ hk ↦
            by simpa [Real.dist_eq] using hk).exists
      obtain ⟨q, hq_nn, hq_eq⟩ := (mem_unimodularDualConeInter_jacobiPerron_iff B).mp hw k
      have hws : ∀ r, w r = ∑ j : Fin (m + 2), ((cumulMatrix B k r j : ℤ) : ℝ) * q j := fun r ↦ by
        simpa [Matrix.mulVec, dotProduct] using (congrFun hq_eq r).symm
      rw [show w i.succ - w 0 * θ i = ∑ j : Fin (m + 2),
          (((cumulMatrix B k i.succ j : ℤ) : ℝ) / ((cumulMatrix B k 0 j : ℤ) : ℝ) - θ i) *
            (((cumulMatrix B k 0 j : ℤ) : ℝ) * q j) by
        rw [hws i.succ, hws 0, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          field_simp [(Int.cast_pos (R := ℝ).mpr (hk j).1).ne']]
      have hsum : ∑ j : Fin (m + 2),
          |(((cumulMatrix B k i.succ j : ℤ) : ℝ) / ((cumulMatrix B k 0 j : ℤ) : ℝ) - θ i) *
            (((cumulMatrix B k 0 j : ℤ) : ℝ) * q j)| ≤
          ∑ j : Fin (m + 2), (ε / (w 0 + 1)) * (((cumulMatrix B k 0 j : ℤ) : ℝ) * q j) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hnn := mul_nonneg (Int.cast_nonneg (cumulMatrix_nonneg hB k 0 j)) (hq_nn j)
          rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_right (hk j).2.le hnn
      refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
      rw [← Finset.mul_sum, ← hws 0]
      exact (mul_le_mul_of_nonneg_left (by linarith) (div_pos hε hden).le).trans_eq
        (div_mul_cancel₀ ε hden.ne')
    · rintro ⟨c, hc, rfl⟩; rw [mem_unimodularDualConeInter_jacobiPerron_inv_iff] at hθ_mem ⊢
      intro k i; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hc (hθ_mem k i)
  · intro hray
    have hθ_mem : Fin.cons 1 θ ∈
        Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) :=
      hray ▸ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
    have hθ_nn : ∀ i : Fin (m + 1), 0 ≤ θ i := fun i ↦ by
      simpa [map_one_real] using
        (mem_unimodularDualConeInter_jacobiPerron_inv_iff B).mp hθ_mem 0 i.succ
    let S : ℕ → ℝ := fun k ↦ ∑ r : Fin (m + 2), ((cumulMatrix B k r (Fin.last (m + 1)) : ℤ) : ℝ)
    have hS_pos : ∀ k, 0 < S k := fun k ↦ col_sum_pos_of_nonneg hB k (Fin.last (m + 1))
    let u : ℕ → Fin (m + 2) → ℝ := fun k r ↦
      ((cumulMatrix B k r (Fin.last (m + 1)) : ℤ) : ℝ) / S k
    let denom : ℝ := 1 + ∑ i : Fin (m + 1), θ i
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ ∑ i : Fin (m + 1), θ i := Finset.sum_nonneg fun i _ ↦ hθ_nn i
      dsimp only [denom]; linarith
    let u₀ : Fin (m + 2) → ℝ := denom⁻¹ • Fin.cons 1 θ
    let Δ : Set (Fin (m + 2) → ℝ) := {w | (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1}
    have hΔ_cp : IsCompact Δ := IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ((show Δ = (⋂ r, {w : Fin (m + 2) → ℝ | 0 ≤ w r}) ∩ {w | ∑ r, w r = 1} by ext; simp [Δ]) ▸
        (isClosed_iInter fun r ↦ isClosed_le continuous_const (continuous_apply r)).inter
          (isClosed_eq (continuous_finsetSum _ fun r _ ↦ continuous_apply r) continuous_const))
      fun w hw r _ ↦ ⟨hw.1 r, (Finset.single_le_sum (fun j _ ↦ hw.1 j) (by simp)).trans_eq hw.2⟩
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds u₀) := by
      refine hΔ_cp.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall fun k ↦
        ⟨fun r ↦ div_nonneg (Int.cast_nonneg (cumulMatrix_nonneg hB k r (Fin.last (m + 1))))
          (hS_pos k).le, by
            simp only [u, div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ (hS_pos k).ne'⟩)
        fun w hw_Δ hw_cl ↦ ?_
      have hw_cone : w ∈
          Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) := by
        rw [mem_unimodularDualConeInter_jacobiPerron_inv_iff]; intro n i
        refine (isClosed_le continuous_const (continuous_mulVec_apply
          (((cumulMatrixGL B n)⁻¹).val.map (Int.cast : ℤ → ℝ)) i)).mem_of_mapClusterPt hw_cl
          ((Filter.eventually_ge_atTop n).mono fun k hnk ↦ ?_)
        change 0 ≤ _; rw [show u k = (S k)⁻¹ •
            (fun r ↦ ((cumulMatrix B k r (Fin.last (m + 1)) : ℤ) : ℝ)) from
              funext fun _ ↦ div_eq_inv_mul _ _,
          Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (hS_pos k).le)
          (cumulMatrix_col_mem_stage_image hB hnk (Fin.last (m + 1)) i)
      obtain ⟨c, _, rfl⟩ := hray ▸ hw_cone
      have hc_eq : c * denom = 1 := by
        have hsum := hw_Δ.2; rw [Fin.sum_univ_succ] at hsum
        simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_one, Fin.cons_succ,
          ← Finset.mul_sum] at hsum; dsimp only [denom]; linarith
      dsimp only [u₀]; rw [eq_inv_of_mul_eq_one_left hc_eq]
    have hu0_pos : 0 < u₀ 0 := by simp [u₀, inv_pos.mpr hdenom_pos]
    refine ⟨(((continuous_apply (0 : Fin (m + 2))).tendsto u₀ |>.comp hu_lim).eventually
        (Ioi_mem_nhds hu0_pos)).mono fun k hk ↦ (Int.cast_pos (R := ℝ)).mp ?_, fun i ↦ ?_⟩
    · have hmul := mul_pos hk (hS_pos k); dsimp only [Function.comp_apply, u] at hmul
      rwa [div_mul_cancel₀ _ (hS_pos k).ne'] at hmul
    · have hdiv := ((continuous_apply i.succ).tendsto u₀ |>.comp hu_lim).div
        ((continuous_apply (0 : Fin (m + 2))).tendsto u₀ |>.comp hu_lim) hu0_pos.ne'
      rw [show u₀ i.succ / u₀ 0 = θ i by
        simp [u₀, mul_div_cancel_left₀ _ (inv_ne_zero hdenom_pos.ne')]] at hdiv
      exact hdiv.congr fun k ↦ by
        simp [u, convergentRatio, div_div_div_cancel_right₀ (hS_pos k).ne']

/-- When `1 ≤ B k (Fin.last m)` for all `k`, every nonzero vector in the dual-cone intersection has
strictly positive coordinates. -/
theorem pos_of_mem_dualConeInter_ne_zero {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∀ k, 1 ≤ B k (Fin.last m)) {w : Fin (m + 2) → ℝ}
    (hw : w ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)))
    (hw_ne : w ≠ 0) : ∀ i : Fin (m + 2), 0 < w i := by
  let u : ℕ → Fin (m + 2) → ℝ := fun k ↦
    (((cumulMatrixGL B k)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec w
  have hu_nn := (mem_unimodularDualConeInter_jacobiPerron_inv_iff B).mp hw
  have hu0 : ∀ k, 0 < u k 0 := fun k ↦ by
    obtain ⟨v, hv_mem, hv_eq⟩ := dualConeInter_eq_image_cumulMatrix_shift hB k ▸ hw
    have huv : u k = v := by
      dsimp only [u]; rw [← hv_eq, Matrix.mulVec_mulVec, inv_map_mul_cumulMatrix_map,
        Matrix.one_mulVec]
    rw [huv]
    obtain ⟨q, hq_nn, hq_eq⟩ := (mem_unimodularDualConeInter_jacobiPerron_iff _).mp hv_mem (m + 2)
    have ⟨j₀, hj₀⟩ : ∃ j, 0 < q j := by
      by_contra hall; push Not at hall
      exact hw_ne (by rw [← hv_eq, ← hq_eq,
        show q = 0 from funext fun j ↦ le_antisymm (hall j) (hq_nn j), Matrix.mulVec_zero,
        Matrix.mulVec_zero])
    rw [← hq_eq]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have h1 : (1 : ℝ) ≤ ((cumulMatrix (fun t ↦ B (k + t)) (m + 2) 0 j₀ : ℤ) : ℝ) := by
      exact_mod_cast one_le_cumulMatrix_zero_row (fun t i ↦ hB (k + t) i)
        (fun t ↦ hlast (k + t)) le_rfl j₀
    exact (mul_pos (zero_lt_one.trans_le h1) hj₀).trans_le (Finset.single_le_sum (fun j _ ↦
      mul_nonneg (Int.cast_nonneg (cumulMatrix_nonneg (fun t i ↦ hB (k + t) i) (m + 2) 0 j))
        (hq_nn j)) (by simp))
  have hall : ∀ (n : ℕ) (h : n < m + 2) (k : ℕ), 0 < u k ⟨n, h⟩ := fun n ↦ by
    induction n with
    | zero => intro _ k; exact hu0 k
    | succ n ih =>
      intro h k; let i' : Fin (m + 1) := ⟨n, Nat.lt_of_succ_lt_succ h⟩
      change 0 < u k i'.succ
      have hst : u k i'.succ =
          u (k + 1) i'.castSucc + (B k i' : ℝ) * u (k + 1) (Fin.last (m + 1)) := by
        dsimp only [u]; rw [dualConeInter_inv_step B w k, partialMatrix_map_real,
          partialMatrix_mulVec_succ]
      have hprev : 0 < u (k + 1) i'.castSucc := ih (Nat.lt_of_succ_lt h) (k + 1)
      linarith [mul_nonneg (Int.cast_nonneg (hB k i')) (hu_nn (k + 1) (Fin.last (m + 1)))]
  intro i; rw [show w = u 0 by
    dsimp only [u]; rw [cumulMatrixGL_zero, inv_one, Units.val_one, map_one_real,
      Matrix.one_mulVec]]
  exact hall i.val i.isLt 0

theorem pos_zero_of_mem_dualConeInter_ne_zero {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 ≤ B k (Fin.last m))
    {w : Fin (m + 2) → ℝ}
    (hw : w ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)))
    (hw_ne : w ≠ 0) : 0 < w 0 := by
  obtain ⟨k₀, hk₀⟩ := hlast
  obtain ⟨u, hu_mem, rfl⟩ := dualConeInter_eq_image_cumulMatrix_shift hB k₀ ▸ hw
  have hu_pos := pos_of_mem_dualConeInter_ne_zero (fun k i ↦ hB (k₀ + k) i)
    (fun k ↦ hk₀ (k₀ + k) (Nat.le_add_right k₀ k)) hu_mem
    fun h ↦ hw_ne (by rw [h, Matrix.mulVec_zero])
  have ⟨j₀, hj₀⟩ : ∃ j, 1 ≤ cumulMatrix B k₀ 0 j := by
    by_contra hall; push Not at hall
    have hz : ∀ j, cumulMatrix B k₀ 0 j = 0 := fun j ↦ by
      have := cumulMatrix_nonneg hB k₀ 0 j; have := hall j; omega
    have hid := congrFun (congrFun (cumulMatrixGL B k₀).val_inv 0) 0
    simp [Matrix.mul_apply, hz] at hid
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact (mul_pos (zero_lt_one.trans_le (by exact_mod_cast hj₀ : (1 : ℝ) ≤ _)) (hu_pos j₀)).trans_le
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (Int.cast_nonneg (cumulMatrix_nonneg hB k₀ 0 j))
      (hu_pos j).le) (by simp))

theorem existsUnique_dimensionState_of_isJacobiPerronConvergentTo {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i) {θ : Fin (m + 1) → ℝ}
    (hconv : IsJacobiPerronConvergentTo B θ) {u₀ : Fin (m + 2) → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i) :
    ∃! s : Order.DimensionState (Order.WithCone.toCone (Order.unimodularUnionCone
      (fun k ↦ partialMatrixTransposeGL (B k)) (partialMatrixTransposeGL_nonneg hB)) u₀),
      s = s := by
  rw [Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray _ _ hu₀]
  exact ⟨Fin.cons 1 θ, fun h0 ↦ by simpa using congrFun h0 0,
    (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray hB θ).mp hconv⟩

private lemma isJacobiPerronConvergent_of_dualConeInter_eq_ray {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i)
    (hlast : ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 ≤ B k (Fin.last m)) {v : Fin (m + 2) → ℝ} (hv_ne : v ≠ 0)
    (hray : Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) =
      {w : Fin (m + 2) → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • v}) : IsJacobiPerronConvergent B := by
  have hv0 := pos_zero_of_mem_dualConeInter_ne_zero hB hlast
    (hray ▸ ⟨1, zero_le_one, (one_smul ℝ v).symm⟩) hv_ne
  let θ : Fin (m + 1) → ℝ := fun i ↦ v i.succ / v 0
  have hv_eq : v = v 0 • Fin.cons 1 θ := funext fun r ↦
    Fin.cases (by simp) (fun i ↦ by simp [θ, mul_div_cancel₀ _ hv0.ne']) r
  refine ⟨θ, (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray hB θ).mpr ?_⟩
  rw [hray]; ext w; constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c * v 0, mul_nonneg hc hv0.le, by rw [← smul_smul, ← hv_eq]⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c / v 0, div_nonneg hc hv0.le, by
      conv_lhs => rw [← div_mul_cancel₀ c hv0.ne', mul_smul, ← hv_eq]⟩

/-- **Unique-State Equivalence**: for any nonnegative eventually admissible `B`, convergence holds
iff the unimodular dimension group has a unique normalized dimension state. -/
theorem isJacobiPerronConvergent_iff_existsUnique_dimensionState {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i)
    (hlast : ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 ≤ B k (Fin.last m))
    {u₀ : Fin (m + 2) → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i) :
    IsJacobiPerronConvergent B ↔ ∃! s : Order.DimensionState (Order.WithCone.toCone
      (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (B k))
        (partialMatrixTransposeGL_nonneg hB)) u₀), s = s := by
  rw [Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray _ _ hu₀]
  exact ⟨fun ⟨θ, hconv⟩ ↦ ⟨Fin.cons 1 θ, fun h0 ↦ by simpa using congrFun h0 0,
      (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray hB θ).mp hconv⟩,
    fun ⟨_, hv_ne, hray⟩ ↦ isJacobiPerronConvergent_of_dualConeInter_eq_ray hB hlast hv_ne hray⟩

theorem isJacobiPerronConvergent_iff_stateSpace_subsingleton {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k i, 0 ≤ B k i)
    (hlast : ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 ≤ B k (Fin.last m))
    {u₀ : Fin (m + 2) → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i) :
    IsJacobiPerronConvergent B ↔ (Order.stateSpace (Order.WithCone.toCone
      (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (B k))
        (partialMatrixTransposeGL_nonneg hB)) u₀)).Subsingleton := by
  rw [Order.stateSpace_unimodular_subsingleton_iff_dualConeInter_eq_ray (by omega) _ _ hu₀,
    ← Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray _ _ hu₀]
  exact isJacobiPerronConvergent_iff_existsUnique_dimensionState hB hlast hu₀

end DualConeRayBridge

/-! ### Perron's Bounded-Ratio Convergence Theorem and Floor-Orbit Convergence -/

section PerronBoundedRatio

/-- Perron's bounded-ratio condition: `0 ≤ B k i`, `1 ≤ B k last`, and `B k i ≤ C * B k last`. -/
def IsPerronBoundedRatio {m : ℕ} (B : ℕ → Fin (m + 1) → ℤ) : Prop :=
  (∀ k i, 0 ≤ B k i) ∧ (∀ k, 1 ≤ B k (Fin.last m)) ∧
    ∃ C : ℝ, ∀ k i, (B k i : ℝ) ≤ C * (B k (Fin.last m) : ℝ)

theorem isPerronBoundedRatio_iff {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ} :
    IsPerronBoundedRatio B ↔ (∀ k i, 0 ≤ B k i) ∧ (∀ k, 1 ≤ B k (Fin.last m)) ∧
      ∃ C : ℝ, ∀ k i, (B k i : ℝ) ≤ C * (B k (Fin.last m) : ℝ) := Iff.rfl

theorem exists_isPerronBoundedRatio (m : ℕ) : ∃ B : ℕ → Fin (m + 1) → ℤ, IsPerronBoundedRatio B :=
  ⟨fun _ _ ↦ 1, fun _ _ ↦ zero_le_one, fun _ ↦ le_rfl, 1, fun _ _ ↦ by norm_num⟩

theorem exists_not_isPerronBoundedRatio (m : ℕ) :
    ∃ B : ℕ → Fin (m + 1) → ℤ, ¬ IsPerronBoundedRatio B := ⟨0, fun h ↦ by simpa using h.2.1 0⟩

private lemma perron_upper_step {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ} (hB : ∀ k j, 0 ≤ B k j)
    {d a : ℕ → ℝ} (hd_pos : ∀ n, 0 < d n)
    (hd_rec : ∀ n, d (n + (m + 2)) =
      d n + ∑ j : Fin (m + 1), d (n + (j.val + 1)) * (B (n + (m + 2)) j : ℝ))
    (ha_rec : ∀ n, a (n + (m + 2)) =
      a n + ∑ j : Fin (m + 1), a (n + (j.val + 1)) * (B (n + (m + 2)) j : ℝ))
    {α : ℝ} (hwt : ∀ n, α ≤ d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ) / d (n + (m + 2)))
    (n : ℕ) (U : ℝ) (hU : ∀ j : Fin (m + 2), a (n + j.val) / d (n + j.val) ≤ U) :
    α * (U - a (n + (m + 1)) / d (n + (m + 1))) ≤ U - a (n + (m + 2)) / d (n + (m + 2)) := by
  have hle : ∀ j : Fin (m + 2), 0 ≤ U * d (n + j.val) - a (n + j.val) := fun j ↦
    sub_nonneg.mpr ((div_le_iff₀ (hd_pos _)).mp (hU j))
  have hdiff : (U * d (n + (m + 1)) - a (n + (m + 1))) * (B (n + (m + 2)) (Fin.last m) : ℝ) ≤
      U * d (n + (m + 2)) - a (n + (m + 2)) := by
    rw [show U * d (n + (m + 2)) - a (n + (m + 2)) = (U * d n - a n) + ∑ j : Fin (m + 1),
        (U * d (n + (j.val + 1)) - a (n + (j.val + 1))) * (B (n + (m + 2)) j : ℝ) by
      rw [hd_rec n, ha_rec n, mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hterm := Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin (m + 1) ↦
        (U * d (n + (j.val + 1)) - a (n + (j.val + 1))) * (B (n + (m + 2)) j : ℝ))
      (fun j _ ↦ mul_nonneg (hle j.succ) (Int.cast_nonneg (hB _ j))) (Finset.mem_univ (Fin.last m))
    simp only [Fin.val_last] at hterm; linarith [show 0 ≤ U * d n - a n by simpa using hle 0]
  have h1 := mul_le_mul_of_nonneg_right (hwt n)
    (sub_nonneg.mpr (by simpa using hU (Fin.last (m + 1))))
  have h2 := div_le_div_of_nonneg_right hdiff (hd_pos (n + (m + 2))).le
  have h3 : (d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ) / d (n + (m + 2))) *
      (U - a (n + (m + 1)) / d (n + (m + 1))) =
      ((U * d (n + (m + 1)) - a (n + (m + 1))) * (B (n + (m + 2)) (Fin.last m) : ℝ)) /
        d (n + (m + 2)) := by field_simp [(hd_pos _).ne']
  have h4 : (U * d (n + (m + 2)) - a (n + (m + 2))) / d (n + (m + 2)) =
      U - a (n + (m + 2)) / d (n + (m + 2)) := by field_simp [(hd_pos _).ne']
  linarith

private lemma perron_decay_step {m : ℕ} {r : ℕ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (k : ℕ) (U : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hstep : ∀ n ≥ k, α * (U - r (n + (m + 1))) ≤ U - r (n + (m + 2)))
    (hinit : δ ≤ U - r (k + (m + 1))) (j : Fin (m + 2)) :
    α ^ (m + 1) * δ ≤ U - r (k + (m + 1) + j.val) := by
  have hind : ∀ t : ℕ, α ^ t * δ ≤ U - r (k + (m + 1) + t) := fun t ↦ by
    induction t with
    | zero => simpa using hinit
    | succ t ih =>
      have hs := hstep (k + t) (Nat.le_add_right k t)
      rw [show k + t + (m + 1) = k + (m + 1) + t by omega,
        show k + t + (m + 2) = k + (m + 1) + (t + 1) by omega] at hs
      exact (by rw [pow_succ']; ring : α ^ (t + 1) * δ = α * (α ^ t * δ)).trans_le <|
        (mul_le_mul_of_nonneg_left ih hα0.le).trans hs
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hα0.le hα1 (by omega : j.val ≤ m + 1))
    hδ0).trans (hind j.val)

/-- **Perron's Bounded-Ratio Convergence Theorem** (Perron 1907, Satz II): every digit sequence
satisfying `IsPerronBoundedRatio B` is Jacobi–Perron convergent. -/
theorem isJacobiPerronConvergent_of_isPerronBoundedRatio {m : ℕ}
    {B : ℕ → Fin (m + 1) → ℤ} (hP : IsPerronBoundedRatio B) : IsJacobiPerronConvergent B := by
  rcases hP with ⟨hB, hlast, C, hC⟩; let C₀ : ℝ := max C 1
  have hC₀ : ∀ k j, (B k j : ℝ) ≤ C₀ * (B k (Fin.last m) : ℝ) := fun k j ↦
    (hC k j).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Int.cast_nonneg (hB k _)))
  let d : ℕ → ℝ := fun n ↦ ((cumulMatrix B (n + (m + 2)) 0 0 : ℤ) : ℝ)
  have hd_eq : ∀ n, d n = ((cumulMatrix B (n + 1) 0 (Fin.last (m + 1)) : ℤ) : ℝ) := fun n ↦ by
    dsimp only [d]; rw [cumulMatrix_col_eq_add_zero B (n + 1) 0 (Fin.last (m + 1)), Fin.val_last]
    congr 2; omega
  have hd_pos : ∀ n, 0 < d n := fun n ↦ zero_lt_one.trans_le <| by
    rw [hd_eq]; exact_mod_cast one_le_cumulMatrix_zero_last hB (fun j _ ↦ hlast j) (Nat.succ_pos n)
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun n ↦ by
    rw [hd_eq, hd_eq]; exact_mod_cast cumulMatrix_zero_last_le_succ hB (hlast (n + 1))
  have hrow_rec : ∀ (row : Fin (m + 2)) (n : ℕ),
      ((cumulMatrix B (n + (m + 2) + (m + 2)) row 0 : ℤ) : ℝ) =
        ((cumulMatrix B (n + (m + 2)) row 0 : ℤ) : ℝ) + ∑ j : Fin (m + 1),
          ((cumulMatrix B (n + (j.val + 1) + (m + 2)) row 0 : ℤ) : ℝ) *
            (B (n + (m + 2)) j : ℝ) := fun row n ↦ by
    have hcast : ((cumulMatrix B (n + (m + 2) + (m + 2)) row 0 : ℤ) : ℝ) =
        ((cumulMatrix B (n + (m + 2)) row 0 : ℤ) : ℝ) + ∑ j : Fin (m + 1),
          ((cumulMatrix B (n + (m + 2) + (j.val + 1)) row 0 : ℤ) : ℝ) *
            (B (n + (m + 2)) j : ℝ) := by
      exact_mod_cast cumulMatrix_bernstein_recurrence B (n + (m + 2)) row
    rw [hcast]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show n + (j.val + 1) + (m + 2) = n + (m + 2) + (j.val + 1) by omega]
  let K : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * C₀; let α : ℝ := K⁻¹
  have hK_ge1 : 1 ≤ K := by
    have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * C₀ :=
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_right C 1))
    dsimp only [K]; linarith
  have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans_le hK_ge1)
  have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hK_ge1
  have hwt : ∀ n, α ≤ d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ) / d (n + (m + 2)) := by
    intro n; rw [le_div_iff₀ (hd_pos _)]
    have hbm1 : (1 : ℝ) ≤ (B (n + (m + 2)) (Fin.last m) : ℝ) := by exact_mod_cast hlast _
    have hd_ub : d (n + (m + 2)) ≤ K * (d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ)) := by
      change ((cumulMatrix B (n + (m + 2) + (m + 2)) 0 0 : ℤ) : ℝ) ≤ _; rw [hrow_rec 0 n]
      have h0 := (hd_mono (Nat.le_add_right n (m + 1))).trans
        (le_mul_of_one_le_right (hd_pos _).le hbm1)
      have hsum : ∑ j : Fin (m + 1), d (n + (j.val + 1)) * (B (n + (m + 2)) j : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * C₀ * (d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ)) := by
        refine (Finset.sum_le_sum (g := fun _ ↦
            C₀ * (d (n + (m + 1)) * (B (n + (m + 2)) (Fin.last m) : ℝ))) fun j _ ↦ ?_).trans_eq ?_
        · have := mul_le_mul (hd_mono (by omega : n + (j.val + 1) ≤ n + (m + 1)))
            (hC₀ (n + (m + 2)) j) (Int.cast_nonneg (hB (n + (m + 2)) j)) (hd_pos _).le
          linarith
        · simp [mul_assoc]
      dsimp only [K, d] at h0 hsum ⊢; linarith
    exact (mul_le_mul_of_nonneg_left hd_ub hα_pos.le).trans_eq <| by
      dsimp only [α]; rw [← mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans_le hK_ge1).ne', one_mul]
  have hcoord : ∀ i : Fin (m + 1), ∃ θi : ℝ,
      Filter.Tendsto (fun k ↦ convergentRatio B k i) Filter.atTop (nhds θi) := fun i ↦ by
    let a : ℕ → ℝ := fun n ↦ ((cumulMatrix B (n + (m + 2)) i.succ 0 : ℤ) : ℝ)
    let r : ℕ → ℝ := fun n ↦ a n / d n
    have hupper := perron_upper_step (a := a) hB hd_pos (hrow_rec 0) (hrow_rec i.succ) hwt
    have hlower : ∀ (n : ℕ) (L : ℝ), (∀ j : Fin (m + 2), L ≤ r (n + j.val)) →
        α * (r (n + (m + 1)) - L) ≤ r (n + (m + 2)) - L := fun n L hL ↦ by
      have h := perron_upper_step (a := fun t ↦ -a t) hB hd_pos (hrow_rec 0)
        (fun s ↦ by simp only [neg_mul, Finset.sum_neg_distrib]; linarith [hrow_rec i.succ s])
        hwt n (-L) fun j ↦ by rw [neg_div]; linarith [hL j]
      simp only [neg_div] at h; linarith
    have hM_anti : Antitone (winMax (m + 1) r) := winMax_antitone fun k ↦ by
      linarith [hupper k (winMax (m + 1) r k) (winMax_ge (m + 1) r k), mul_nonneg hα_pos.le
        (sub_nonneg.mpr (by simpa using winMax_ge (m + 1) r k (Fin.last (m + 1))))]
    have hL_mono : Monotone (winMin (m + 1) r) := winMin_monotone fun k ↦ by
      linarith [hlower k (winMin (m + 1) r k) (winMin_le (m + 1) r k), mul_nonneg hα_pos.le
        (sub_nonneg.mpr (by simpa using winMin_le (m + 1) r k (Fin.last (m + 1))))]
    obtain ⟨θi, hr_lim, _⟩ := exists_tendsto_of_winOsc (w := m + 1) (ρ := 1 - α ^ (m + 1) / 2)
      (Nat.succ_pos m) (by linarith [pow_le_one₀ hα_pos.le hα_le1 (n := m + 1)])
      (by have : 0 < α ^ (m + 1) / 2 := (by positivity); linarith) hL_mono hM_anti fun n ↦ by
        set k := n * (m + 1); rw [Nat.succ_mul]
        have hω0 : 0 ≤ (winMax (m + 1) r k - winMin (m + 1) r k) / 2 := by
          linarith [(winMin_le (m + 1) r k 0).trans (winMax_ge (m + 1) r k 0)]
        by_cases hmid : r (k + (m + 1)) ≤ (winMin (m + 1) r k + winMax (m + 1) r k) / 2
        · have hM' : winMax (m + 1) r (k + (m + 1)) ≤
              winMax (m + 1) r k - α ^ (m + 1) * ((winMax (m + 1) r k - winMin (m + 1) r k) / 2) :=
            Finset.sup'_le _ _ fun j _ ↦ by
              linarith [perron_decay_step (r := r) hα_pos hα_le1 k (winMax (m + 1) r k) hω0
                (fun s hs ↦ hupper s _ fun t ↦ le_trans
                  (by simpa using winMax_ge (m + 1) r (s + t.val) 0) (hM_anti (by omega)))
                (by linarith) j]
          linarith [hL_mono (Nat.le_add_right k (m + 1))]
        · push Not at hmid
          have hL' : winMin (m + 1) r k + α ^ (m + 1) *
              ((winMax (m + 1) r k - winMin (m + 1) r k) / 2) ≤ winMin (m + 1) r (k + (m + 1)) :=
            Finset.le_inf' _ _ fun j _ ↦ by
              linarith [perron_decay_step (r := fun s ↦ -r s) hα_pos hα_le1 k
                (-winMin (m + 1) r k) hω0 (fun s hs ↦ by
                  have h := hlower s (winMin (m + 1) r k) fun t ↦
                    (hL_mono (by omega : k ≤ s + t.val)).trans
                      (by simpa using winMin_le (m + 1) r _ 0)
                  linarith) (by linarith) j]
          linarith [hM_anti (Nat.le_add_right k (m + 1))]
    refine ⟨θi, (Filter.tendsto_add_atTop_iff_nat 1).mp (hr_lim.congr fun k ↦ ?_)⟩
    rw [convergentRatio_eq_col_zero, show k + 1 + (m + 1) = k + (m + 2) by omega]
  choose θ hθ using hcoord
  exact ⟨θ, Filter.eventually_atTop.mpr
    ⟨1, fun _ hk ↦ cumulMatrix_zero_last_pos hB (fun j _ ↦ hlast j) hk⟩, hθ⟩

private lemma dualConeInter_shift_one_ray {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hP' : IsPerronBoundedRatio (fun k ↦ B (1 + k))) :
    ∃ v : Fin (m + 2) → ℝ, v ≠ 0 ∧
      Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) =
        {w : Fin (m + 2) → ℝ | ∃ c : ℝ, 0 ≤ c ∧ w = c • v} := by
  obtain ⟨θ', hconv'⟩ := isJacobiPerronConvergent_of_isPerronBoundedRatio hP'
  refine ⟨((cumulMatrix B 1).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 θ'), fun h0 ↦ by
      have hmul := congrArg (((cumulMatrixGL B 1)⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec h0
      rw [Matrix.mulVec_mulVec, inv_map_mul_cumulMatrix_map, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul; simpa using congrFun hmul 0, ?_⟩
  rw [dualConeInter_eq_image_cumulMatrix_shift hB 1,
    (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray
      (isPerronBoundedRatio_iff.mp hP').1 θ').mp hconv']
  ext w; constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, Matrix.mulVec_smul _ _ _⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c • Fin.cons 1 θ', ⟨c, hc, rfl⟩, Matrix.mulVec_smul _ _ _⟩

/-- In dimension `2` (`m = 0`), every nonnegative sequence with `1 ≤ B (k + 1) 0` converges. -/
theorem isJacobiPerronConvergent_dim_two {B : ℕ → Fin 1 → ℤ} (hB : ∀ k i, 0 ≤ B k i)
    (hpos : ∀ k, 1 ≤ B (k + 1) 0) : IsJacobiPerronConvergent B := by
  obtain ⟨_, hv_ne, hray⟩ := dualConeInter_shift_one_ray hB
    ⟨fun k i ↦ hB (1 + k) i, fun k ↦ by simpa [Nat.add_comm] using hpos k,
      1, fun _ i ↦ by fin_cases i; simp⟩
  exact isJacobiPerronConvergent_of_dualConeInter_eq_ray hB
    ⟨1, fun k hk ↦ by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact hpos n⟩ hv_ne hray

/-- **Unconditional Floor-Orbit Convergence**: for every nonnegative `v` with a non-terminating
Jacobi–Perron floor orbit, `jpDigits v` converges back to `v`. -/
theorem isJacobiPerronConvergentTo_jpDigits_of_isNonTerminating {m : ℕ}
    {v : Fin (m + 1) → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv : IsNonTerminating v) :
    IsJacobiPerronConvergentTo (jpDigits v) v := by
  have hv' := isNonTerminating_iff.mp hv; have hB := jpDigits_nonneg hv_nn
  obtain ⟨u, _, hray⟩ := dualConeInter_shift_one_ray hB
    ⟨fun k i ↦ by simpa [Nat.add_comm] using jpDigits_succ_nonneg v k i,
      fun k ↦ by simpa [Nat.add_comm] using one_le_jpDigits_succ_last (hv' k),
      1, fun k i ↦ by
        simp only [one_mul, Nat.add_comm 1 k]; exact_mod_cast jpDigits_succ_le_last (hv' k) i⟩
  obtain ⟨c₀, hc₀, hvc₀⟩ := hray ▸ cons_one_mem_unimodularDualConeInter hv_nn hv
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne hc₀ fun h ↦ by
    subst h; simp only [zero_smul] at hvc₀; simpa using congrFun hvc₀ 0
  refine (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray hB v).mpr ?_
  rw [hray]; ext w; constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c / c₀, div_nonneg hc hc₀_pos.le, by
      rw [hvc₀, smul_smul, div_mul_cancel₀ _ hc₀_pos.ne']⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c * c₀, mul_nonneg hc hc₀_pos.le, by rw [hvc₀, smul_smul]⟩

theorem not_isJacobiPerronConvergent_jpDigits_of_isTerminating {m : ℕ}
    {v : Fin (m + 1) → ℝ} (hterm : IsTerminating v) : ¬ IsJacobiPerronConvergent (jpDigits v) := by
  obtain ⟨k₀, hk₀⟩ := isTerminating_iff.mp hterm; rintro ⟨θ, hconv⟩
  have hper : ∀ t : ℕ, cumulMatrix (jpDigits v) (k₀ + 1 + t * (m + 2)) =
      cumulMatrix (jpDigits v) (k₀ + 1) := fun t ↦ by
    rw [cumulMatrix_add, show (fun j ↦ jpDigits v (k₀ + 1 + j)) = fun _ ↦ 0 by
      ext j i; rw [jpDigits_apply, jpRem_eq_zero_of_not_active hk₀ (n := k₀ + 1 + j) (by omega)]
      simp, cumulMatrix_const, mul_comm, pow_mul, partialMatrix_zero_pow_dim m, one_pow,
      Matrix.mul_one]
  let P := (cumulMatrix (jpDigits v) (k₀ + 1)).map (Int.cast : ℤ → ℝ)
  have hcol_eq : ∀ j : Fin (m + 2), P.mulVec (Pi.single j 1) = P 0 j • Fin.cons 1 θ := fun j ↦ by
    have hphi : Filter.Tendsto (fun t ↦ k₀ + 1 + t * (m + 2)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun t ht ↦ by nlinarith⟩
    have hpos : 0 < cumulMatrix (jpDigits v) (k₀ + 1) 0 j := by
      obtain ⟨t, ht⟩ := (hphi.eventually (hconv.eventually_col_pos j)).exists; rwa [hper t] at ht
    ext r; simp only [Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_smul, one_smul]
    refine Fin.cases (by simp) (fun i ↦ ?_) r
    have heq : P i.succ j / P 0 j = θ i := tendsto_nhds_unique tendsto_const_nhds
      (((hconv.tendsto_col i j).comp hphi).congr fun t ↦ by simp [P, hper t])
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_succ]
    rw [mul_comm]; exact (div_eq_iff (Int.cast_pos.mpr hpos).ne').mp heq
  have hker : ∀ u, P.mulVec u = 0 → u = 0 := fun u hu ↦ by
    have hmul := congrArg (((cumulMatrixGL (jpDigits v) (k₀ + 1))⁻¹).val.map
      (Int.cast : ℤ → ℝ)).mulVec hu
    rwa [Matrix.mulVec_mulVec, inv_map_mul_cumulMatrix_map, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  have h0 : P 0 1 • (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ) - P 0 0 • Pi.single 1 1 = 0 :=
    hker _ (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eq 0, hcol_eq 1,
      smul_smul, smul_smul, mul_comm, sub_self])
  have he1 : (Pi.single 1 (1 : ℝ) : Fin (m + 2) → ℝ) = 0 :=
    hker _ (by rw [hcol_eq 1, show P 0 1 = 0 by simpa using congrFun h0 0, zero_smul])
  simpa using congrFun he1 1

theorem isJacobiPerronConvergent_jpDigits_iff_isNonTerminating {m : ℕ}
    {v : Fin (m + 1) → ℝ} (hv_nn : ∀ i, 0 ≤ v i) :
    IsJacobiPerronConvergent (jpDigits v) ↔ IsNonTerminating v :=
  ⟨fun hconv ↦ isNonTerminating_iff_not_isTerminating.mpr fun hterm ↦
      not_isJacobiPerronConvergent_jpDigits_of_isTerminating hterm hconv,
    fun hv ↦ ⟨v, isJacobiPerronConvergentTo_jpDigits_of_isNonTerminating hv_nn hv⟩⟩

end PerronBoundedRatio

/-! ### Periodic Expansions, Perron Eigenvectors, and Explicit Witnesses -/

section PeriodicExpansions

theorem isPerronBoundedRatio_of_periodic {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∀ k, 1 ≤ B k (Fin.last m))
    {p : ℕ} (hp : 0 < p) (hper : ∀ k, B (k + p) = B k) : IsPerronBoundedRatio B := by
  have hdiv : ∀ q r, B (r + q * p) = B r := fun q ↦ by
    induction q with
    | zero => intro _; simp
    | succ _ ih => intro _; rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  let C : ℝ := ∑ r : Fin p, ∑ i : Fin (m + 1), (B r.val i : ℝ)
  refine ⟨hB, hlast, C, fun k i ↦ ?_⟩
  have hbm1 : (1 : ℝ) ≤ (B k (Fin.last m) : ℝ) := by exact_mod_cast hlast k
  have hleC : (B k i : ℝ) ≤ C := by
    rw [show B k = B (k % p) by conv_lhs => rw [← Nat.mod_add_div k p, mul_comm p]; exact hdiv _ _]
    let r : Fin p := ⟨k % p, Nat.mod_lt k hp⟩
    exact (Finset.single_le_sum (fun j _ ↦ Int.cast_nonneg (hB r.val j)) (by simp)).trans
      (Finset.single_le_sum (f := fun s : Fin p ↦ ∑ j : Fin (m + 1), (B s.val j : ℝ))
        (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ Int.cast_nonneg (hB s.val j)) (Finset.mem_univ r))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun s _ ↦
    Finset.sum_nonneg fun j _ ↦ Int.cast_nonneg (hB s.val j)
  nlinarith

theorem isJacobiPerronConvergent_of_periodic {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∀ k, 1 ≤ B k (Fin.last m))
    {p : ℕ} (hp : 0 < p) (hper : ∀ k, B (k + p) = B k) : IsJacobiPerronConvergent B :=
  isJacobiPerronConvergent_of_isPerronBoundedRatio
    (isPerronBoundedRatio_of_periodic hB hlast hp hper)

/-- **Periodic Perron Eigenvector Theorem**: every nonnegative `p`-periodic (`p > 0`) admissible
digit sequence converges to a positive `θ` with `Fin.cons 1 θ` a Perron eigenvector of
`cumulMatrix B p` for an eigenvalue `lam > 1`. -/
theorem periodic_exists_perronEigenvector {m : ℕ} {B : ℕ → Fin (m + 1) → ℤ}
    (hB : ∀ k i, 0 ≤ B k i) (hlast : ∀ k, 1 ≤ B k (Fin.last m))
    {p : ℕ} (hp : 0 < p) (hper : ∀ k, B (k + p) = B k) :
    ∃ (θ : Fin (m + 1) → ℝ) (lam : ℝ),
      IsJacobiPerronConvergentTo B θ ∧ (∀ i, 0 < θ i) ∧ 1 < lam ∧
      ((cumulMatrix B p).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 θ) = lam • Fin.cons 1 θ := by
  obtain ⟨θ, hconv⟩ := isJacobiPerronConvergent_of_periodic hB hlast hp hper
  have hray := (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray hB θ).mp hconv
  have hθ_mem : Fin.cons 1 θ ∈
      Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (B k)) :=
    hray ▸ ⟨1, zero_le_one, (one_smul ℝ _).symm⟩
  have hθ_pos : ∀ i : Fin (m + 1), 0 < θ i := fun i ↦ by
    simpa using pos_of_mem_dualConeInter_ne_zero hB hlast hθ_mem
      (fun h0 ↦ by simpa using congrFun h0 0) i.succ
  have hsh : ∀ k, B (p + k) = B k := fun k ↦ by rw [Nat.add_comm p k]; exact hper k
  obtain ⟨lam, hlam_nn, heig⟩ : ((cumulMatrix B p).map (Int.cast : ℤ → ℝ)).mulVec
      (Fin.cons 1 θ) ∈ {w | ∃ c : ℝ, 0 ≤ c ∧ w = c • Fin.cons 1 θ} := by
    rw [← hray, dualConeInter_eq_image_cumulMatrix_shift hB p]
    simp_rw [hsh]; exact ⟨_, hθ_mem, rfl⟩
  have hpow : ∀ t : ℕ, ((cumulMatrix B (t * p)).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 θ) =
      (lam ^ t) • Fin.cons 1 θ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show (t + 1) * p = p + t * p by ring, cumulMatrix_add,
        show (fun j ↦ B (p + j)) = B from funext hsh, map_mul_real, ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have hgt1 : 1 < lam ^ (m + 2) := by
    have h0 := congrFun (hpow (m + 2)) 0
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, mul_one] at h0
    rw [← h0, Matrix.mulVec, dotProduct]
    let v : Fin (m + 2) → ℝ := Fin.cons 1 θ
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : Fin (m + 2) ↦ ((cumulMatrix B ((m + 2) * p) 0 j : ℤ) : ℝ) * v j)
      (Finset.subset_univ ({0, Fin.last (m + 1)} : Finset (Fin (m + 2)))) fun j _ _ ↦
      mul_nonneg (Int.cast_nonneg (cumulMatrix_nonneg hB ((m + 2) * p) 0 j))
        (by cases j using Fin.cases with
          | zero => exact zero_le_one
          | succ i' => exact (hθ_pos i').le)
    rw [Finset.sum_pair (Fin.last_pos (n := m)).ne] at hpair
    have h1 : (1 : ℝ) ≤ ((cumulMatrix B ((m + 2) * p) 0 0 : ℤ) : ℝ) := by
      exact_mod_cast one_le_cumulMatrix_zero_row hB hlast (Nat.le_mul_of_pos_right _ hp) 0
    have h2 : (1 : ℝ) ≤ ((cumulMatrix B ((m + 2) * p) 0 (Fin.last (m + 1)) : ℤ) : ℝ) := by
      exact_mod_cast one_le_cumulMatrix_zero_row hB hlast (Nat.le_mul_of_pos_right _ hp) _
    have hlp : 0 < v (Fin.last (m + 1)) := by
      dsimp only [v]; rw [← Fin.succ_last, Fin.cons_succ]; exact hθ_pos (Fin.last m)
    rw [show v 0 = 1 from rfl, mul_one] at hpair
    have hlt : (1 : ℝ) < ((cumulMatrix B ((m + 2) * p) 0 0 : ℤ) : ℝ) +
        ((cumulMatrix B ((m + 2) * p) 0 (Fin.last (m + 1)) : ℤ) : ℝ) * v (Fin.last (m + 1)) := by
      nlinarith
    simpa [v] using hlt.trans_le hpair
  exact ⟨θ, lam, hconv, hθ_pos, lt_of_not_ge fun hle ↦
    not_lt_of_ge (pow_le_one₀ hlam_nn hle (n := m + 2)) hgt1, heig⟩

/-- **Eigenvector-to-Convergence Theorem** for constant Jacobi–Perron expansions. -/
theorem isJacobiPerronConvergentTo_const_of_eigenvector {m : ℕ} {b : Fin (m + 1) → ℤ}
    (hb : ∀ i, 0 ≤ b i) (hlast : 1 ≤ b (Fin.last m)) {θ : Fin (m + 1) → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) {lam : ℝ} (hlam : 0 < lam)
    (heig : ((partialMatrix b).map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons 1 θ) =
      lam • Fin.cons 1 θ) : IsJacobiPerronConvergentTo (fun _ ↦ b) θ := by
  obtain ⟨θ₀, hconv₀⟩ :=
    isJacobiPerronConvergent_of_periodic (fun _ ↦ hb) (fun _ ↦ hlast) one_pos (fun _ ↦ rfl)
  have hray := (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray (fun _ ↦ hb) θ₀).mp hconv₀
  let v : Fin (m + 2) → ℝ := Fin.cons 1 θ
  have hpow : ∀ k : ℕ, ((cumulMatrix (fun _ ↦ b) k).map (Int.cast : ℤ → ℝ)).mulVec v =
      (lam ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [cumulMatrix_succ, map_mul_real, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
        ih, smul_smul, pow_succ']
  have hmem : v ∈ Order.unimodularDualConeInter (fun _ ↦ partialMatrixTransposeGL b) := by
    rw [mem_unimodularDualConeInter_jacobiPerron_iff]; intro k
    refine ⟨(lam⁻¹ ^ k) • v, fun i ↦ mul_nonneg (pow_nonneg (inv_nonneg.mpr hlam.le) k)
      (by cases i using Fin.cases with | zero => exact zero_le_one | succ j => exact hθ j), by
        rw [Matrix.mulVec_smul, hpow k, smul_smul, inv_pow,
          inv_mul_cancel₀ (pow_ne_zero k hlam.ne'), one_smul]⟩
  obtain ⟨c, _, hc⟩ := hray ▸ hmem
  have hc1 : c = 1 := by simpa [v] using (congrFun hc 0).symm
  rwa [show θ = θ₀ from funext fun i ↦ by simpa [v, hc1] using congrFun hc i.succ]

/-- Concrete `m = 0` (`2 × 2`) witness: the all-ones expansion converges to `(1 + √5) / 2`. -/
theorem isJacobiPerronConvergentTo_const_one_goldenRatio :
    IsJacobiPerronConvergentTo (fun _ ↦ ![(1 : ℤ)]) ![(1 + Real.sqrt 5) / 2] := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2; have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  refine isJacobiPerronConvergentTo_const_of_eigenvector (fun i ↦ by fin_cases i; norm_num)
    (by decide) (fun i ↦ by fin_cases i; exact hφ_pos.le) hφ_pos ?_
  rw [partialMatrix_map_real]; ext i; fin_cases i
  · change (partialMatrix (fun j ↦ ((![(1 : ℤ)] j : ℤ) : ℝ))).mulVec (Fin.cons 1 ![φ]) 0 = _
    rw [partialMatrix_mulVec_zero]; simp
  · change (partialMatrix (fun j ↦ ((![(1 : ℤ)] j : ℤ) : ℝ))).mulVec (Fin.cons 1 ![φ])
        (0 : Fin 1).succ = (φ • Fin.cons 1 ![φ]) (0 : Fin 1).succ
    rw [partialMatrix_mulVec_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Matrix.cons_val_zero, Int.cast_one, one_mul,
      Fin.last_zero, ← Fin.succ_last, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    dsimp only [φ]; linear_combination -(1 / 4 : ℝ) * hsq

/-- Concrete `m = 1` (`3 × 3`) cubic witness: `![0, 1]` converges to `![lam⁻¹, lam]` where
`lam > 1` is the supergolden root `lam ^ 3 = lam ^ 2 + 1`. -/
theorem exists_supergolden_convergent_dim_three :
    ∃ lam : ℝ, 1 < lam ∧ lam ^ 3 = lam ^ 2 + 1 ∧
      IsJacobiPerronConvergentTo (fun _ ↦ ![(0 : ℤ), 1]) ![lam⁻¹, lam] := by
  obtain ⟨θ, lam, hconv, _, hlam_gt1, heig⟩ :=
    periodic_exists_perronEigenvector (B := fun _ ↦ ![(0 : ℤ), 1])
      (fun _ i ↦ by fin_cases i <;> norm_num) (fun _ ↦ by decide) one_pos (fun _ ↦ rfl)
  rw [show cumulMatrix (fun _ ↦ ![(0 : ℤ), 1]) 1 = partialMatrix ![(0 : ℤ), 1] by
    rw [cumulMatrix_succ, cumulMatrix_zero, Matrix.one_mul], partialMatrix_map_real] at heig
  have hc2 : Fin.cons (α := fun _ ↦ ℝ) 1 θ (2 : Fin 3) = θ 1 := by
    change Fin.cons (α := fun _ ↦ ℝ) 1 θ (1 : Fin 2).succ = θ 1; rw [Fin.cons_succ]
  have h0 : θ 1 = lam := by
    have := congrFun heig 0; rw [partialMatrix_mulVec_zero] at this; simpa [hc2] using this
  have h1 : 1 = lam * θ 0 := by
    have := congrFun heig (0 : Fin 2).succ; rw [partialMatrix_mulVec_succ] at this
    simpa [Fin.castSucc_zero] using this
  have h2 : θ 0 + θ 1 = lam * θ 1 := by
    have := congrFun heig (1 : Fin 2).succ; rw [partialMatrix_mulVec_succ] at this
    simpa [hc2] using this
  have hθ0 : θ 0 = lam⁻¹ := eq_inv_of_mul_eq_one_right h1.symm
  have hcub : lam ^ 3 = lam ^ 2 + 1 := by
    rw [h0, hθ0] at h2; have hm := congrArg (· * lam) h2
    field_simp [(zero_lt_one.trans hlam_gt1).ne'] at hm; linarith
  rw [show θ = ![lam⁻¹, lam] by ext i; fin_cases i <;> assumption] at hconv
  exact ⟨lam, hlam_gt1, hcub, hconv⟩

end PeriodicExpansions

/-! ### Effros–Shen `n = 3` Divergence, Monotone Multiple States, and Sharpness Counterexample -/

section EffrosShen

/-- The `3 × 3` Effros–Shen digit sequence `B_k = (β_k, 0)`. -/
def effrosShenDigits (β : ℕ → ℤ) (k : ℕ) : Fin 2 → ℤ := ![β k, 0]

theorem effrosShenDigits_def (β : ℕ → ℤ) (k : ℕ) : effrosShenDigits β k = ![β k, 0] := by rfl

@[simp, grind =] theorem effrosShenDigits_zero (β : ℕ → ℤ) (k : ℕ) :
    effrosShenDigits β k 0 = β k := by rfl

@[simp, grind =] theorem effrosShenDigits_one (β : ℕ → ℤ) (k : ℕ) :
    effrosShenDigits β k 1 = 0 := by rfl

theorem effrosShenDigits_nonneg {β : ℕ → ℤ} (hβ : ∀ k, 0 ≤ β k) (k : ℕ) (i : Fin 2) :
    0 ≤ effrosShenDigits β k i := by fin_cases i <;> simp [hβ k]

/-- **Floor-Digit Inadmissibility**: for any `β` with `1 ≤ β 1`, `effrosShenDigits β`
cannot arise as `jpDigits v` of any real vector `v : Fin 2 → ℝ`. -/
theorem not_exists_jpDigits_eq_effrosShenDigits {β : ℕ → ℤ} (hβ1 : 1 ≤ β 1) :
    ¬ ∃ v : Fin 2 → ℝ, jpDigits v = effrosShenDigits β := by
  rintro ⟨v, hdig⟩; by_cases hact : IsStepActive v
  · have hge1 : 1 ≤ jpDigits v 1 (Fin.last 1) := by
      simpa using one_le_jpDigits_succ_last (by rwa [jpRem_zero] : IsStepActive (jpRem v 0))
    have h0 : jpDigits v 1 (Fin.last 1) = 0 := by rw [hdig]; rfl
    omega
  · have h0 : jpDigits v 1 0 = 0 := by
      rw [jpDigits_apply, jpRem_succ, jpRem_zero, jpStep_of_not_active hact]; simp
    have hβ : jpDigits v 1 0 = β 1 := by rw [hdig]; rfl
    omega

private noncomputable def esCol (β : ℕ → ℤ) (n : ℕ) (i : Fin 3) : ℝ :=
  ((cumulMatrix (effrosShenDigits β) n i 0 : ℤ) : ℝ)

private noncomputable def esSum (β : ℕ → ℤ) (n : ℕ) : ℝ := ∑ i : Fin 3, esCol β n i

private noncomputable def esNorm (β : ℕ → ℤ) (n : ℕ) (i : Fin 3) : ℝ := esCol β n i / esSum β n

private lemma esCol_rec (β : ℕ → ℤ) (k : ℕ) (i : Fin 3) :
    esCol β (k + 3) i = esCol β k i + (β k : ℝ) * esCol β (k + 1) i := by
  have h := cumulMatrix_bernstein_recurrence (effrosShenDigits β) k i; rw [Fin.sum_univ_two] at h
  dsimp only [esCol]; rw [show cumulMatrix (effrosShenDigits β) (k + 3) i 0 =
    cumulMatrix (effrosShenDigits β) k i 0 + cumulMatrix (effrosShenDigits β) (k + 1) i 0 * β k by
    simpa [effrosShenDigits_zero, effrosShenDigits_one] using h]; push_cast; ring

private lemma esCol_init (β : ℕ → ℤ) (i j : Fin 3) :
    esCol β j.val i = (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ℝ) := by
  dsimp only [esCol]; rw [← cumulMatrix_zero (effrosShenDigits β),
    cumulMatrix_col_eq_add_zero (effrosShenDigits β) 0 i j, zero_add]

private lemma esSum_init (β : ℕ → ℤ) : esSum β 0 = 1 ∧ esSum β 1 = 1 ∧ esSum β 2 = 1 :=
  let h (j : Fin 3) : esSum β j.val = 1 := by
    simp_rw [esSum, esCol_init]; fin_cases j <;> simp [Matrix.one_apply]
  ⟨h 0, h 1, h 2⟩

private lemma esSum_rec (β : ℕ → ℤ) (k : ℕ) :
    esSum β (k + 3) = esSum β k + (β k : ℝ) * esSum β (k + 1) := by
  simp only [esSum, esCol_rec, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma esSum_ge_one {β : ℕ → ℤ} (hβ : ∀ k, 1 ≤ β k) (k : ℕ) : 1 ≤ esSum β k := by
  induction k using Nat.strong_induction_on with | ind k ih => match k with
    | 0 => rw [(esSum_init β).1] | 1 => rw [(esSum_init β).2.1] | 2 => rw [(esSum_init β).2.2]
    | k + 3 => rw [esSum_rec]; have : (1 : ℝ) ≤ (β k : ℝ) := by exact_mod_cast hβ k
               nlinarith [ih k (by omega), ih (k + 1) (by omega)]

private lemma esNorm_sum {β : ℕ → ℤ} (hβ : ∀ k, 1 ≤ β k) (n : ℕ) :
    ∑ i : Fin 3, esNorm β n i = 1 := by
  simp only [esNorm, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (zero_lt_one.trans_le (esSum_ge_one hβ n)).ne'

private lemma esNorm_step {β : ℕ → ℤ} (hβ : ∀ k, 1 ≤ β k) (k : ℕ) (i : Fin 3) :
    esNorm β (k + 3) i - esNorm β (k + 1) i =
        (esSum β k / esSum β (k + 3)) * (esNorm β k i - esNorm β (k + 1) i) ∧
      esNorm β (k + 3) i - esNorm β k i =
        ((β k : ℝ) * esSum β (k + 1) / esSum β (k + 3)) * (esNorm β (k + 1) i - esNorm β k i) := by
  have hs : ∀ n, esSum β n ≠ 0 := fun n ↦ (zero_lt_one.trans_le (esSum_ge_one hβ n)).ne'
  constructor <;> · dsimp only [esNorm]; rw [esCol_rec]
                    field_simp [hs (k + 3), hs (k + 1), hs k]; rw [esSum_rec]; ring

private lemma exists_linearIndependent_effrosShen_small_tail {β : ℕ → ℤ}
    (hβ : ∀ k, 1 ≤ β k) (hmono : Monotone β) (hsum : Summable (fun k ↦ (1 : ℝ) / (β k : ℝ)))
    (hlt : (∑' k, (1 : ℝ) / (β k : ℝ)) < 1 / 2) :
    ∃ U V : Fin 3 → ℝ,
      U ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) ∧
      V ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) ∧
      LinearIndependent ℝ ![U, V] := by
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ zero_le_one.trans (hβ k)
  have hs_pos : ∀ n, 0 < esSum β n := fun n ↦ zero_lt_one.trans_le (esSum_ge_one hβ n)
  have hs_mono : Monotone (esSum β) := monotone_nat_of_le_succ fun k ↦ by
    induction k using Nat.strong_induction_on with | ind k ih => match k with
      | 0 => rw [(esSum_init β).1, (esSum_init β).2.1]
      | 1 => rw [(esSum_init β).2.1, (esSum_init β).2.2]
      | 2 => rw [(esSum_init β).2.2, esSum_rec, (esSum_init β).1, (esSum_init β).2.1]
             linarith [show (1 : ℝ) ≤ (β 0 : ℝ) by exact_mod_cast hβ 0]
      | k + 3 => rw [esSum_rec, esSum_rec]
                 have hb : (β k : ℝ) ≤ (β (k + 1) : ℝ) := by exact_mod_cast hmono (Nat.le_succ k)
                 nlinarith [ih k (by omega), ih (k + 1) (by omega),
                   Int.cast_nonneg (R := ℝ) (hβ_nn k), hs_pos (k + 1)]
  have hw_nn : ∀ n i, 0 ≤ esNorm β n i := fun n i ↦
    div_nonneg (Int.cast_nonneg (cumulMatrix_nonneg (effrosShenDigits_nonneg hβ_nn) n i 0))
      (hs_pos n).le
  have hw_le1 : ∀ n i, esNorm β n i ≤ 1 := fun n i ↦
    (Finset.single_le_sum (fun j _ ↦ hw_nn n j) (by simp)).trans_eq (esNorm_sum hβ n)
  have hstep : ∀ k i, |esNorm β (k + 3) i - esNorm β (k + 1) i| ≤ 1 / (β k : ℝ) := fun k i ↦ by
    rw [(esNorm_step hβ k i).1, abs_mul, abs_of_nonneg (div_nonneg (hs_pos k).le (hs_pos _).le)]
    have hdiff : |esNorm β k i - esNorm β (k + 1) i| ≤ 1 := abs_le.mpr
      ⟨by linarith [hw_nn k i, hw_le1 (k + 1) i], by linarith [hw_le1 k i, hw_nn (k + 1) i]⟩
    have hβ_pos : 0 < (β k : ℝ) := by exact_mod_cast zero_lt_one.trans_le (hβ k)
    refine (mul_le_of_le_one_right (div_nonneg (hs_pos k).le (hs_pos _).le) hdiff).trans ?_
    rw [div_le_div_iff₀ (hs_pos _) hβ_pos, one_mul, esSum_rec]
    nlinarith [hs_mono (Nat.le_succ k), hs_pos k]
  let f : ℕ → ℝ := fun k ↦ 1 / (β k : ℝ)
  have hparity : ∀ off : ℕ, ∃ L : Fin 3 → ℝ,
      L ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) ∧
      (∑ i : Fin 3, L i = 1) ∧ |L 1 - esNorm β (off + 1) 1| ≤ ∑' k, f k := fun off ↦ by
    choose L hL using fun i : Fin 3 ↦ cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
      (f := fun n ↦ esNorm β (2 * n + off + 1) i) <|
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun n ↦ by
        rw [Real.dist_eq, abs_sub_comm, show 2 * (n + 1) + off + 1 = (2 * n + off) + 3 by omega]
        exact hstep (2 * n + off) i) (hsum.comp_injective fun a b h ↦ by omega))
    refine ⟨L, tendsto_scaled_col_mem_dualConeInter (effrosShenDigits_nonneg hβ_nn)
        (φ := fun n ↦ 2 * n + off + 1)
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
        (Filter.Eventually.of_forall fun _ ↦ hs_pos _) 0 (tendsto_pi_nhds.mpr hL),
      tendsto_nhds_unique (((continuous_finsetSum _ fun i _ ↦ continuous_apply i).tendsto L).comp
        (tendsto_pi_nhds.mpr hL)) (by
          change Filter.Tendsto (fun n ↦ ∑ i : Fin 3, esNorm β (2 * n + off + 1) i) _ _
          simp_rw [esNorm_sum hβ]; exact tendsto_const_nhds),
      le_of_tendsto ((hL 1).sub_const _ |>.abs) (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    have htel : |esNorm β (2 * n + off + 1) 1 - esNorm β (off + 1) 1| ≤
        ∑ j ∈ Finset.range n, f (2 * j + off) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, show 2 * (n + 1) + off + 1 = (2 * n + off) + 3 by omega]
        linarith [abs_sub_le (esNorm β ((2 * n + off) + 3) 1) (esNorm β (2 * n + off + 1) 1)
          (esNorm β (off + 1) 1), hstep (2 * n + off) 1]
    refine htel.trans ?_
    rw [← Finset.sum_image (f := f) (g := fun j ↦ 2 * j + off)
      fun a _ b _ h ↦ by dsimp at h; omega]
    exact hsum.sum_le_tsum _ fun k _ ↦ div_nonneg zero_le_one (Int.cast_nonneg (hβ_nn k))
  obtain ⟨V, hV_cone, hV_sum, hV_bd⟩ := hparity 0; obtain ⟨U, hU_cone, hU_sum, hU_bd⟩ := hparity 1
  have hw1 : esNorm β 1 1 = 1 := by
    dsimp only [esNorm]; rw [(esSum_init β).2.1, div_one]
    change esCol β (1 : Fin 3).val 1 = 1; rw [esCol_init]; simp
  have hw2 : esNorm β 2 1 = 0 := by
    dsimp only [esNorm]; rw [(esSum_init β).2.2, div_one]
    change esCol β (2 : Fin 3).val 1 = 0; rw [esCol_init]; simp
  rw [zero_add, hw1] at hV_bd; rw [hw2] at hU_bd
  have hV1 : 1 / 2 < V 1 := by linarith [(abs_le.mp hV_bd).1]
  have hU1 : U 1 < 1 / 2 := by linarith [(abs_le.mp hU_bd).2]
  refine ⟨U, V, hU_cone, hV_cone, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  have hsum_eq : g 0 + g 1 = 0 := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, hU_sum, hV_sum] using
      congrArg (fun z : Fin 3 → ℝ ↦ ∑ i : Fin 3, z i) hg
  have h1_eq : g 0 * U 1 + g 1 * V 1 = 0 := by simpa using congrFun hg 1
  have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
    rw [show g 1 = -g 0 by linarith] at h1_eq; linarith : g 0 * (U 1 - V 1) = 0)).resolve_right
    (by linarith)
  intro j; fin_cases j <;> simp [hg0, show g 1 = 0 by linarith]

/-- **Effros–Shen Monotone Divergence (Proposition 4.1)**: for every monotone integer sequence `β`
with `1 ≤ β k` and `Summable (1 / β_k)`, the dual-cone intersection has two linearly independent
vectors. -/
theorem exists_linearIndependent_mem_dualConeInter_effrosShen_of_monotone {β : ℕ → ℤ}
    (hβ : ∀ k, 1 ≤ β k) (hmono : Monotone β)
    (hsum : Summable (fun k ↦ (1 : ℝ) / (β k : ℝ))) :
    ∃ U V : Fin 3 → ℝ,
      U ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) ∧
      V ∈ Order.unimodularDualConeInter (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) ∧
      LinearIndependent ℝ ![U, V] := by
  have htail : Filter.Tendsto (fun N ↦ ∑' k, (1 : ℝ) / (β (N + k) : ℝ)) Filter.atTop (nhds 0) := by
    have hsub :=
      (tendsto_const_nhds (x := ∑' k, (1 : ℝ) / (β k : ℝ))).sub hsum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    refine hsub.congr fun N ↦ ?_
    have heq := hsum.sum_add_tsum_nat_add N
    rw [tsum_congr fun k ↦ by rw [Nat.add_comm k N]] at heq; linarith
  obtain ⟨N, hN⟩ := (htail.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨U', V', hU', hV', hlin'⟩ := exists_linearIndependent_effrosShen_small_tail
    (fun k ↦ hβ (N + k)) (fun _ _ hab ↦ hmono (Nat.add_le_add_left hab N))
    (hsum.comp_injective fun a b h ↦ by omega) hN
  let P := (cumulMatrix (effrosShenDigits β) N).map (Int.cast : ℤ → ℝ)
  have hshift := dualConeInter_eq_image_cumulMatrix_shift
    (effrosShenDigits_nonneg fun k ↦ zero_le_one.trans (hβ k)) N
  refine ⟨P.mulVec U', P.mulVec V', hshift ▸ ⟨U', hU', rfl⟩, hshift ▸ ⟨V', hV', rfl⟩,
    Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  rw [Fin.sum_univ_two] at hg
  have hmul := congrArg (((cumulMatrixGL (effrosShenDigits β) N)⁻¹).val.map
    (Int.cast : ℤ → ℝ)).mulVec hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_zero, Matrix.mulVec_mulVec] at hmul
  dsimp only [P] at hmul
  rw [inv_map_mul_cumulMatrix_map, Matrix.one_mulVec, Matrix.one_mulVec] at hmul
  exact Fintype.linearIndependent_iff.mp hlin' g (by rw [Fin.sum_univ_two]; exact hmul)

theorem not_isJacobiPerronConvergent_effrosShen_of_monotone {β : ℕ → ℤ}
    (hβ : ∀ k, 1 ≤ β k) (hmono : Monotone β) (hsum : Summable (fun k ↦ (1 : ℝ) / (β k : ℝ))) :
    ¬ IsJacobiPerronConvergent (effrosShenDigits β) := by
  rintro ⟨θ, hconv⟩
  obtain ⟨U, V, hU, hV, hlin⟩ :=
    exists_linearIndependent_mem_dualConeInter_effrosShen_of_monotone hβ hmono hsum
  exact not_ray_of_linearIndependent hU hV hlin ⟨Fin.cons 1 θ,
    (isJacobiPerronConvergentTo_iff_dualConeInter_eq_ray
      (effrosShenDigits_nonneg fun k ↦ zero_le_one.trans (hβ k)) θ).mp hconv⟩

theorem exists_distinct_dimensionStates_effrosShen_of_monotone {β : ℕ → ℤ}
    (hβ : ∀ k, 1 ≤ β k) (hmono : Monotone β) (hsum : Summable (fun k ↦ (1 : ℝ) / (β k : ℝ)))
    {u₀ : Fin 3 → ℤ} (hu₀ : ∀ i, 1 ≤ u₀ i) :
    ∃ s₁ s₂ : Order.DimensionState (Order.WithCone.toCone (Order.unimodularUnionCone
      (fun k ↦ partialMatrixTransposeGL (effrosShenDigits β k)) (partialMatrixTransposeGL_nonneg
        (effrosShenDigits_nonneg fun k ↦ zero_le_one.trans (hβ k)))) u₀), s₁ ≠ s₂ := by
  have hB := effrosShenDigits_nonneg fun k ↦ zero_le_one.trans (hβ k)
  obtain ⟨U, V, hU, hV, hlin⟩ :=
    exists_linearIndependent_mem_dualConeInter_effrosShen_of_monotone hβ hmono hsum
  rw [← nontrivial_iff, ← not_subsingleton_iff_nontrivial]; intro _
  obtain ⟨s₀⟩ := Order.nonempty_dimensionState_unimodular (by omega)
    (partialMatrixTransposeGL_nonneg hB) hu₀
  have huniq : ∃! s : Order.DimensionState _, s = s := ⟨s₀, rfl, fun s _ ↦ Subsingleton.elim s s₀⟩
  rw [Order.existsUnique_dimensionState_unimodular_iff_dualConeInter_eq_ray _ _ hu₀] at huniq
  obtain ⟨v, _, hray⟩ := huniq; exact not_ray_of_linearIndependent hU hV hlin ⟨v, hray⟩

/-- Concrete monotone Effros–Shen divergent sequence `β_k = 4 ^ (k + 1)` with `∑ 1 / β_k < 1`. -/
def effrosShenDivergentBeta (k : ℕ) : ℤ := (4 : ℤ) ^ (k + 1)

theorem one_le_effrosShenDivergentBeta (k : ℕ) : 1 ≤ effrosShenDivergentBeta k :=
  one_le_pow₀ (by norm_num)

private lemma effrosShenDivergentBeta_props : Monotone effrosShenDivergentBeta ∧
    Summable (fun k ↦ (1 : ℝ) / (effrosShenDivergentBeta k : ℝ)) ∧
    (∑' k, (1 : ℝ) / (effrosShenDivergentBeta k : ℝ)) < 1 := by
  have heq : ∀ k, (1 : ℝ) / (effrosShenDivergentBeta k : ℝ) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
    fun k ↦ by
      dsimp only [effrosShenDivergentBeta]; push_cast
      rw [pow_add, pow_one, one_div (4 : ℝ), inv_pow, one_div, mul_inv, mul_comm]
  refine ⟨fun _ _ hab ↦ pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hab 1),
    by simp_rw [heq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _,
    by simp_rw [heq]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
       norm_num⟩

theorem tsum_inv_effrosShenDivergentBeta_lt_one :
    (∑' k, (1 : ℝ) / (effrosShenDivergentBeta k : ℝ)) < 1 := effrosShenDivergentBeta_props.2.2

theorem not_isJacobiPerronConvergent_effrosShenDivergentBeta :
    ¬ IsJacobiPerronConvergent (effrosShenDigits effrosShenDivergentBeta) :=
  not_isJacobiPerronConvergent_effrosShen_of_monotone one_le_effrosShenDivergentBeta
    effrosShenDivergentBeta_props.1 effrosShenDivergentBeta_props.2.1

theorem exists_distinct_dimensionStates_effrosShenDivergentBeta {u₀ : Fin 3 → ℤ}
    (hu₀ : ∀ i, 1 ≤ u₀ i) : ∃ s₁ s₂ : Order.DimensionState (Order.WithCone.toCone
      (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (effrosShenDigits
        effrosShenDivergentBeta k)) (partialMatrixTransposeGL_nonneg (effrosShenDigits_nonneg
          fun k ↦ zero_le_one.trans (one_le_effrosShenDivergentBeta k)))) u₀), s₁ ≠ s₂ :=
  exists_distinct_dimensionStates_effrosShen_of_monotone one_le_effrosShenDivergentBeta
    effrosShenDivergentBeta_props.1 effrosShenDivergentBeta_props.2.1 hu₀

/-! #### Monotonicity-Sharpness Counterexample: Non-Monotone Convergent Sequence -/

/-- Super-exponential peak sequence at block starts `k = 5n` for the non-monotone counterexample. -/
def effrosShenCounterexamplePeak : ℕ → ℕ
  | 0 => 4 ^ 10
  | n + 1 => 4 ^ (10 * (n + 1) + 10) * (effrosShenCounterexamplePeak n + 1) ^ (5 * (n + 1) + 2)

/-- Non-monotone sequence `β` with `1 ≤ β k` and `∑' k, 1 / (β k : ℝ) < 1` whose `3 × 3`
Effros–Shen JPCF converges and admits a unique normalized dimension state. -/
def effrosShenCounterexampleBeta (k : ℕ) : ℤ :=
  if k % 5 = 0 then (effrosShenCounterexamplePeak (k / 5) : ℤ) else (4 : ℤ) ^ (k + 2)

private lemma pow_ten_le_peak (n : ℕ) : 4 ^ (10 * n + 10) ≤ effrosShenCounterexamplePeak n := by
  cases n with
  | zero => simp [effrosShenCounterexamplePeak]
  | succ n =>
    simp only [effrosShenCounterexamplePeak]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

private lemma base_le_peak (n : ℕ) : 4 ^ (5 * n + 2) ≤ effrosShenCounterexamplePeak n :=
  (Nat.pow_le_pow_right (by omega) (by omega : 5 * n + 2 ≤ 10 * n + 10)).trans (pow_ten_le_peak n)

private lemma monotone_peak : Monotone effrosShenCounterexamplePeak :=
  monotone_nat_of_le_succ fun n ↦ (one_mul _).symm.trans_le (Nat.mul_le_mul
    (Nat.pow_pos (by omega)) ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)))

private lemma base_le_counterexampleBeta (k : ℕ) :
    (4 : ℤ) ^ (k + 2) ≤ effrosShenCounterexampleBeta k := by
  dsimp only [effrosShenCounterexampleBeta]; split_ifs with h
  · exact_mod_cast (show 5 * (k / 5) + 2 = k + 2 by omega) ▸ base_le_peak (k / 5)
  · exact le_rfl

theorem one_le_effrosShenCounterexampleBeta (k : ℕ) : 1 ≤ effrosShenCounterexampleBeta k :=
  (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 4)).trans (base_le_counterexampleBeta k)

theorem not_monotone_effrosShenCounterexampleBeta : ¬ Monotone effrosShenCounterexampleBeta := by
  intro hm; have h01 := hm (Nat.zero_le 1)
  norm_num [effrosShenCounterexampleBeta, effrosShenCounterexamplePeak] at h01

private lemma inv_counterexampleBeta_le_geom (k : ℕ) :
    (1 : ℝ) / (effrosShenCounterexampleBeta k : ℝ) ≤ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
  have hle : (4 : ℝ) ^ (k + 2) ≤ (effrosShenCounterexampleBeta k : ℝ) := by
    exact_mod_cast base_le_counterexampleBeta k
  exact (one_div_le_one_div_of_le (by positivity) hle).trans_eq (by
    rw [pow_add, one_div_pow]; ring)

theorem summable_inv_effrosShenCounterexampleBeta :
    Summable (fun k ↦ (1 : ℝ) / (effrosShenCounterexampleBeta k : ℝ)) :=
  Summable.of_nonneg_of_le (fun k ↦ div_nonneg zero_le_one
      (Int.cast_nonneg (zero_le_one.trans (one_le_effrosShenCounterexampleBeta k))))
    inv_counterexampleBeta_le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16))

theorem tsum_inv_effrosShenCounterexampleBeta_lt_one :
    (∑' k, (1 : ℝ) / (effrosShenCounterexampleBeta k : ℝ)) < 1 :=
  (summable_inv_effrosShenCounterexampleBeta.tsum_le_tsum inv_counterexampleBeta_le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left
      (1 / 16))).trans_lt (by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

/-- **Monotonicity-Sharpness Convergence Counterexample**: the non-monotone sequence
`effrosShenCounterexampleBeta` satisfies `1 ≤ β k` and `∑' k, 1 / (β k : ℝ) < 1`, yet its
`3 × 3` Effros–Shen Jacobi–Perron continued fraction converges. -/
theorem isJacobiPerronConvergent_effrosShenCounterexample :
    IsJacobiPerronConvergent (effrosShenDigits effrosShenCounterexampleBeta) := by
  let β := effrosShenCounterexampleBeta; have hβ := one_le_effrosShenCounterexampleBeta
  have hs_ge1 := esSum_ge_one hβ
  have hs_pos : ∀ n, 0 < esSum β n := fun n ↦ zero_lt_one.trans_le (hs_ge1 n)
  have hs_ub : ∀ (B : ℝ) (N : ℕ), 1 ≤ B → (∀ j < N, (β j : ℝ) ≤ B) →
      ∀ j ≤ N + 2, esSum β j ≤ (B + 1) ^ j := fun B N hB1 hB j ↦ by
    induction j using Nat.strong_induction_on with | ind j ih => intro hj; match j with
      | 0 => rw [(esSum_init β).1]; simp | 1 => rw [(esSum_init β).2.1]; simp; linarith
      | 2 => rw [(esSum_init β).2.2]; nlinarith
      | j + 3 =>
        rw [esSum_rec]
        have h1 := (ih j (by omega) (by omega)).trans
          (pow_le_pow_right₀ (by linarith) (by omega : j ≤ j + 1))
        have h2 := mul_le_mul (hB j (by omega)) (ih (j + 1) (by omega) (by omega))
          (hs_pos _).le (by linarith)
        have h3 := pow_le_pow_right₀ (a := B + 1) (by linarith) (by omega : j + 2 ≤ j + 3)
        nlinarith [show (B + 1) ^ (j + 2) = (B + 1) ^ (j + 1) + B * (B + 1) ^ (j + 1) by
          rw [pow_succ]; ring]
  have hblock_dom : ∀ n : ℕ, 8 * esSum β (5 * n + 2) ≤ esSum β (5 * n + 3) ∧
      8 * (β (5 * n + 3) : ℝ) * esSum β (5 * n + 4) ≤ esSum β (5 * n + 3) := fun n ↦ by
    have hβ0 : β (5 * n) = (effrosShenCounterexamplePeak n : ℤ) := by
      simp [β, effrosShenCounterexampleBeta, Nat.mul_mod_right,
        Nat.mul_div_right _ (by omega : 0 < 5)]
    have hβ1 : β (5 * n + 1) = (4 : ℤ) ^ (5 * n + 3) := by
      simp [β, effrosShenCounterexampleBeta, show (5 * n + 1) % 5 = 1 by omega]
    have hβ3 : β (5 * n + 3) = (4 : ℤ) ^ (5 * n + 5) := by
      simp [β, effrosShenCounterexampleBeta, show (5 * n + 3) % 5 = 3 by omega]
    have hs5n3 : (effrosShenCounterexamplePeak n : ℝ) ≤ esSum β (5 * n + 3) := by
      rw [esSum_rec, hβ0]; push_cast; nlinarith [hs_ge1 (5 * n), hs_ge1 (5 * n + 1)]
    let Mprev : ℝ :=
      if n = 0 then 1 else ((effrosShenCounterexamplePeak (n - 1) : ℝ) + 1) ^ (5 * n + 2)
    have hbound_prev : ∀ j ≤ 5 * n + 2, esSum β j ≤ Mprev := by
      cases n with
      | zero =>
        intro j hj; dsimp only [Mprev]; simp only [↓reduceIte]
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [(esSum_init β).1]
        · rw [(esSum_init β).2.1]
        · rw [(esSum_init β).2.2]
      | succ m =>
        intro j hj; dsimp only [Mprev]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hB1 : (1 : ℝ) ≤ (effrosShenCounterexamplePeak m : ℝ) := by
          exact_mod_cast (Nat.one_le_pow _ _ (by omega : 0 < 4)).trans (base_le_peak m)
        refine (hs_ub _ _ hB1 (fun t ht ↦ ?_) j hj).trans (pow_le_pow_right₀ (by linarith) hj)
        have hq : t / 5 ≤ m := by omega
        dsimp only [β, effrosShenCounterexampleBeta]; split_ifs
        · exact_mod_cast monotone_peak hq
        · exact_mod_cast (Nat.pow_le_pow_right (by omega)
            (by omega : t + 2 ≤ 10 * m + 10)).trans (pow_ten_le_peak m)
    have hMp : 0 ≤ Mprev := (hs_pos 0).le.trans (hbound_prev 0 (by omega))
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (5 * n + 3) := one_le_pow₀ (by norm_num)
    have hs4_le : esSum β (5 * n + 4) ≤ 2 * (4 : ℝ) ^ (5 * n + 3) * Mprev := by
      rw [show 5 * n + 4 = (5 * n + 1) + 3 by omega, esSum_rec, hβ1]; push_cast
      nlinarith [hbound_prev (5 * n + 1) (by omega), hbound_prev (5 * n + 2) (by omega)]
    have hpeak_eq : (effrosShenCounterexamplePeak n : ℝ) =
        (4 : ℝ) ^ (10 * n + 10) * Mprev := by
      cases n with
      | zero =>
        rw [effrosShenCounterexamplePeak]; dsimp only [Mprev]
        simp only [↓reduceIte, mul_zero, zero_add, mul_one]; norm_num
      | succ m =>
        rw [effrosShenCounterexamplePeak]; dsimp only [Mprev]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; rfl
    have h2 : 8 * (β (5 * n + 3) : ℝ) * esSum β (5 * n + 4) ≤ esSum β (5 * n + 3) := by
      rw [hβ3]; push_cast
      have hmul : 8 * (4 : ℝ) ^ (5 * n + 5) * (2 * (4 : ℝ) ^ (5 * n + 3) * Mprev) =
          (4 : ℝ) ^ (10 * n + 10) * Mprev := by
        rw [show (10 * n + 10 : ℕ) = 2 + (5 * n + 5) + (5 * n + 3) by omega, pow_add, pow_add]
        ring
      exact (by gcongr : 8 * (4 : ℝ) ^ (5 * n + 5) * esSum β (5 * n + 4) ≤
        8 * (4 : ℝ) ^ (5 * n + 5) * (2 * (4 : ℝ) ^ (5 * n + 3) * Mprev)).trans
        ((hmul.trans hpeak_eq.symm).trans_le hs5n3)
    have hs24 : esSum β (5 * n + 2) ≤ esSum β (5 * n + 4) := by
      rw [show 5 * n + 4 = (5 * n + 1) + 3 by omega, esSum_rec, hβ1]
      push_cast; nlinarith [hs_pos (5 * n + 1), hs_pos (5 * n + 2)]
    have : (1 : ℝ) ≤ (β (5 * n + 3) : ℝ) := by exact_mod_cast hβ _
    exact ⟨by nlinarith [hs_pos (5 * n + 2)], h2⟩
  have hw_conv : ∀ i : Fin 3, ∃ ui : ℝ,
      Filter.Tendsto (fun k ↦ esNorm β k i) Filter.atTop (nhds ui) ∧
        winMin 2 (fun k ↦ esNorm β k i) 5 ≤ ui := fun i ↦ by
    let r : ℕ → ℝ := fun k ↦ esNorm β k i
    have hcc : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r (k + 3) = (1 - t) * r (k + 1) + t * r k := fun k ↦
      ⟨esSum β k / esSum β (k + 3), div_nonneg (hs_pos k).le (hs_pos _).le,
        (div_le_one (hs_pos _)).mpr (by
          rw [esSum_rec]; have : (1 : ℝ) ≤ (β k : ℝ) := by exact_mod_cast hβ k
          nlinarith [hs_pos (k + 1)]), by linarith [(esNorm_step hβ k i).1]⟩
    have hM_anti : Antitone (winMax 2 r) := winMax_antitone fun k ↦ by
      obtain ⟨t, ht0, ht1, heq⟩ := hcc k; rw [heq]
      nlinarith [show r k ≤ winMax 2 r k by simpa using winMax_ge 2 r k 0,
        show r (k + 1) ≤ winMax 2 r k by simpa using winMax_ge 2 r k 1]
    have hL_mono : Monotone (winMin 2 r) := winMin_monotone fun k ↦ by
      obtain ⟨t, ht0, ht1, heq⟩ := hcc k; rw [heq]
      nlinarith [show winMin 2 r k ≤ r k by simpa using winMin_le 2 r k 0,
        show winMin 2 r k ≤ r (k + 1) by simpa using winMin_le 2 r k 1]
    have hdiff_le : ∀ {k a b : ℕ}, k ≤ a → k ≤ b → |r a - r b| ≤ winMax 2 r k - winMin 2 r k := by
      intro k a b ha hb
      have hLa : winMin 2 r k ≤ r a := (hL_mono ha).trans (by simpa using winMin_le 2 r a 0)
      have hMa : r a ≤ winMax 2 r k := le_trans (by simpa using winMax_ge 2 r a 0) (hM_anti ha)
      have hLb : winMin 2 r k ≤ r b := (hL_mono hb).trans (by simpa using winMin_le 2 r b 0)
      have hMb : r b ≤ winMax 2 r k := le_trans (by simpa using winMax_ge 2 r b 0) (hM_anti hb)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨ui, hui, hge⟩ := exists_tendsto_of_winOsc (w := 2) (step := 5) (ρ := 1 / 2)
      (by omega) (by norm_num) (by norm_num) hL_mono hM_anti fun n ↦ by
        set k := 5 * n; obtain ⟨hd1, hd2⟩ := hblock_dom n
        have hω_nn : 0 ≤ winMax 2 r k - winMin 2 r k :=
          sub_nonneg.mpr ((winMin_le 2 r k 0).trans (winMax_ge 2 r k 0))
        have hs_ge : ∀ s, esSum β (s + 1) ≤ esSum β (s + 3) := fun s ↦ by
          rw [esSum_rec]; have : (1 : ℝ) ≤ (β s : ℝ) := by exact_mod_cast hβ s
          nlinarith [hs_pos s, hs_pos (s + 1)]
        have hs6_ge : esSum β (k + 3) ≤ esSum β (k + 6) := by
          conv_rhs => rw [show k + 6 = (k + 3) + 3 by omega, esSum_rec]
          have : (1 : ℝ) ≤ (β (k + 3) : ℝ) := by exact_mod_cast hβ _
          nlinarith [hs_pos (k + 3), hs_pos (k + 4)]
        have hstep1 : ∀ {a b : ℕ}, k ≤ a → k ≤ b → 8 * esSum β a ≤ esSum β (a + 3) → b = a + 1 →
            |r (a + 3) - r b| ≤ (1 / 8 : ℝ) * (winMax 2 r k - winMin 2 r k) := by
          rintro a b ha hb hdom rfl
          rw [show r (a + 3) - r (a + 1) = (esSum β a / esSum β (a + 3)) * (r a - r (a + 1)) from
            (esNorm_step hβ a i).1, abs_mul, abs_of_nonneg (div_nonneg (hs_pos _).le (hs_pos _).le)]
          exact mul_le_mul ((div_le_iff₀ (hs_pos _)).mpr (by linarith)) (hdiff_le ha hb)
            (abs_nonneg _) (by norm_num)
        have h5 := hstep1 (a := k + 2) (by omega) (by omega) (by linarith [hs_ge (k + 2)]) rfl
        have h75 := hstep1 (a := k + 4) (by omega) (by omega) (by
          have : (1 : ℝ) ≤ (β (k + 3) : ℝ) := by exact_mod_cast hβ _
          nlinarith [hs_ge (k + 2), hs_ge (k + 4), hs_pos (k + 4)]) rfl
        have h6 : |r (k + 6) - r (k + 3)| ≤ (1 / 8 : ℝ) * (winMax 2 r k - winMin 2 r k) := by
          have hst := (esNorm_step hβ (k + 3) i).2
          rw [show k + 3 + 3 = k + 6 by omega, show k + 3 + 1 = k + 4 by omega] at hst
          rw [show r (k + 6) - r (k + 3) = _ from hst, abs_mul, abs_of_nonneg (div_nonneg
            (mul_nonneg (Int.cast_nonneg (zero_le_one.trans (hβ _))) (hs_pos _).le) (hs_pos _).le)]
          exact mul_le_mul ((div_le_iff₀ (hs_pos _)).mpr (by linarith))
            (hdiff_le (by omega) (by omega)) (abs_nonneg _) (by norm_num)
        have hbd : ∀ j : Fin 3, |r (k + 5 + j.val) - r (k + 3)| ≤
            (1 / 4 : ℝ) * (winMax 2 r k - winMin 2 r k) := fun j ↦ by
          fin_cases j
          · simp only [add_zero]; linarith
          · simp only [show k + 5 + 1 = k + 6 by omega]; linarith
          · simp only [show k + 5 + 2 = k + 7 by omega]
            linarith [abs_sub_le (r (k + 7)) (r (k + 5)) (r (k + 3))]
        have hM5 : winMax 2 r (k + 5) ≤ r (k + 3) + (1 / 4 : ℝ) * (winMax 2 r k - winMin 2 r k) :=
          Finset.sup'_le _ _ fun j _ ↦ by linarith [(abs_le.mp (hbd j)).2]
        have hL5 : r (k + 3) - (1 / 4 : ℝ) * (winMax 2 r k - winMin 2 r k) ≤ winMin 2 r (k + 5) :=
          Finset.le_inf' _ _ fun j _ ↦ by linarith [(abs_le.mp (hbd j)).1]
        rw [show (n + 1) * 5 = k + 5 by omega, show n * 5 = k by omega]; linarith
    exact ⟨ui, hui, hge 5⟩
  choose u hu using hw_conv
  have hcol_pos : ∀ j : Fin 3, 0 < esCol β (5 + j.val) 0 := by
    have hc0 : esCol β 0 0 = 1 := by change esCol β (0 : Fin 3).val 0 = 1; rw [esCol_init]; simp
    have hc1 : esCol β 1 0 = 0 := by change esCol β (1 : Fin 3).val 0 = 0; rw [esCol_init]; simp
    have hc2 : esCol β 2 0 = 0 := by change esCol β (2 : Fin 3).val 0 = 0; rw [esCol_init]; simp
    have hβ_r : ∀ k, (1 : ℝ) ≤ (β k : ℝ) := fun k ↦ by exact_mod_cast hβ k
    have hc3 : 1 ≤ esCol β 3 0 := by rw [esCol_rec, hc0, hc1]; linarith
    have hc4 : 0 ≤ esCol β 4 0 := by rw [esCol_rec, hc1, hc2]; linarith
    have hc5 : 1 ≤ esCol β 5 0 := by rw [esCol_rec, hc2]; nlinarith [hβ_r 2]
    have hc6 : 1 ≤ esCol β 6 0 := by rw [esCol_rec]; nlinarith [hβ_r 3]
    have hc7 : 1 ≤ esCol β 7 0 := by rw [esCol_rec]; nlinarith [hβ_r 4]
    intro j; fin_cases j <;> dsimp <;> linarith
  have hu0_pos : 0 < u 0 := lt_of_lt_of_le
    ((Finset.lt_inf'_iff _).mpr fun j _ ↦ div_pos (hcol_pos j) (hs_pos _)) (hu 0).2
  refine ⟨fun i ↦ u i.succ / u 0, ?_, fun i ↦ ?_⟩
  · filter_upwards [(((hu 0).1).comp (Filter.tendsto_add_atTop_nat 2)).eventually
      (Ioi_mem_nhds hu0_pos)] with k hk
    have hnum : 0 < esCol β (k + 2) 0 := by
      have hmul := mul_pos hk (hs_pos (k + 2)); dsimp only [Function.comp_apply, esNorm] at hmul
      rwa [div_mul_cancel₀ _ (hs_pos (k + 2)).ne'] at hmul
    rw [cumulMatrix_col_eq_add_zero (effrosShenDigits β) k 0 (Fin.last 2), Fin.val_last]
    exact Int.cast_pos.mp hnum
  · refine ((((hu i.succ).1).comp (Filter.tendsto_add_atTop_nat 2)).div
      (((hu 0).1).comp (Filter.tendsto_add_atTop_nat 2)) hu0_pos.ne').congr fun k ↦ ?_
    dsimp only [Pi.div_apply, Function.comp_apply, esNorm, esCol]
    rw [convergentRatio_eq_col_zero]; exact div_div_div_cancel_right₀ (hs_pos (k + 2)).ne' _ _

/-- **Monotonicity-Sharpness Unique-State Counterexample**: although
`effrosShenCounterexampleBeta` satisfies `1 ≤ β k` and `∑' k, 1 / (β k : ℝ) < 1`, its
`3`-dimensional Bratteli dimension group admits a unique normalized dimension state. -/
theorem existsUnique_dimensionState_effrosShenCounterexample {u₀ : Fin 3 → ℤ}
    (hu₀ : ∀ i, 1 ≤ u₀ i) : ∃! s : Order.DimensionState (Order.WithCone.toCone
      (Order.unimodularUnionCone (fun k ↦ partialMatrixTransposeGL (effrosShenDigits
        effrosShenCounterexampleBeta k)) (partialMatrixTransposeGL_nonneg (effrosShenDigits_nonneg
          fun k ↦ zero_le_one.trans (one_le_effrosShenCounterexampleBeta k)))) u₀), s = s :=
  let ⟨_, hconv⟩ := isJacobiPerronConvergent_effrosShenCounterexample
  existsUnique_dimensionState_of_isJacobiPerronConvergentTo
    (effrosShenDigits_nonneg fun k ↦ zero_le_one.trans (one_le_effrosShenCounterexampleBeta k))
    hconv hu₀

end EffrosShen

end JacobiPerron
