module

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic
public import Mathlib.Analysis.Subadditive

import PaperLib.Analysis.Approximation.WeightedChebyshev.UnitCircle
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Fekete Diameters, Transfinite Diameter, and the Fekete–Chebyshev Theorem

This module develops the real-variable theory of Fekete `n`-th diameters (`Real.nthDiameter`),
the transfinite diameter (`Real.transfiniteDiameter`), submultiplicativity of unweighted
Chebyshev constants (`Polynomial.weightedChebyshevNorm_one_submultiplicative`), and the
Fekete–Chebyshev theorem (`Real.tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter`)
identifying the Chebyshev constant asymptotic `lim_{n → ∞} τ_n(K)^{1/n}` with the transfinite
diameter `τ(K)` on any compact set `K : Set ℝ`.

## Main declarations

* `Real.nthDiameter`, `Real.bddAbove_nthDiameter`, `Real.nthDiameter_antitone`: the `n`-th Fekete
  diameter `d_n(K)` and monotonicity `d_{n+1}(K) ≤ d_n(K)` for `2 ≤ n` on compact sets.
* `Real.transfiniteDiameter`, `Real.tendsto_nthDiameter_transfiniteDiameter`,
  `Real.transfiniteDiameter_nonneg`, `Real.transfiniteDiameter_mono`,
  `Real.transfiniteDiameter_insert_le`: existence of the transfinite diameter limit and its
  basic structural and stability properties.
* `Polynomial.weightedChebyshevNorm_one_submultiplicative`,
  `Polynomial.tendsto_weightedChebyshevNorm_one_rpow_inv`: submultiplicativity of unweighted
  Chebyshev constants and Fekete's submultiplicative convergence theorem.
* `Real.tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter`: Fekete–Chebyshev
  equality `τ_n(K)^{1/n} → transfiniteDiameter K` for compact `K : Set ℝ`.
* Concrete witnesses: `Real.transfiniteDiameter_empty`, `Real.transfiniteDiameter_singleton`,
  `Real.transfiniteDiameter_Icc_neg_one_one`, `Real.transfiniteDiameter_Icc`.

## References

* John M. Campbell, *Pinch's conjecture on $a$-convexity*, arXiv:2609.30771 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Real

/-! ### 1. Pairwise Vandermonde Products and `n`-th Fekete Diameters -/

section NthDiameter

private noncomputable def pairProd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|

private lemma pairProd_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ pairProd x :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pairProd_continuous (n : ℕ) : Continuous (fun x : Fin n → ℝ ↦ pairProd x) := by
  refine continuous_prod_finset Finset.univ _ fun i _ ↦ ?_
  refine continuous_prod_finset (Finset.Ioi i) _ fun j _ ↦ ?_
  exact ((continuous_apply i).sub (continuous_apply j)).abs

private lemma pairProd_pos_of_injective {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) :
    0 < pairProd x :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ hj ↦
    abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ (Finset.mem_Ioi.mp hj).ne (hx heq)))

private lemma pairProd_eq_ite {n : ℕ} (x : Fin n → ℝ) :
    pairProd x = ∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| else 1 := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

private lemma pairProd_cons {n : ℕ} (y : ℝ) (x : Fin n → ℝ) :
    pairProd (Fin.cons y x) = (∏ j : Fin n, |y - x j|) * pairProd x := by
  unfold pairProd
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_Ioi_succ]
    exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma prod_pairProd_succAbove {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ∏ k : Fin (n + 1), pairProd (x ∘ k.succAbove) = (pairProd x) ^ (n - 1) := by
  have hk_eq : ∀ k : Fin (n + 1),
      pairProd (x ∘ k.succAbove) =
        ∏ i : Fin (n + 1), ∏ j : Fin (n + 1),
          if i ≠ k ∧ j ≠ k ∧ i < j then |x i - x j| else 1 := by
    intro k
    rw [pairProd_eq_ite]
    have hinner : ∀ i : Fin n,
        (∏ j : Fin n, if i < j then |x (k.succAbove i) - x (k.succAbove j)| else 1) =
          ∏ j : Fin (n + 1),
            if k.succAbove i ≠ k ∧ j ≠ k ∧ k.succAbove i < j then
              |x (k.succAbove i) - x j|
            else 1 := by
      intro i
      rw [Fin.prod_univ_succAbove _ k]
      have hk0 : (if k.succAbove i ≠ k ∧ k ≠ k ∧ k.succAbove i < k then
          |x (k.succAbove i) - x k| else 1) = 1 := by simp
      rw [hk0, one_mul]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Fin.succAbove_ne, Fin.succAbove_lt_succAbove_iff]
    simp only [Function.comp_apply]
    simp_rw [hinner]
    symm
    rw [Fin.prod_univ_succAbove _ k]
    have hrow : (∏ j : Fin (n + 1),
        if k ≠ k ∧ j ≠ k ∧ k < j then |x k - x j| else 1) = 1 := by
      refine Finset.prod_eq_one fun j _ ↦ ?_
      simp
    rw [hrow, one_mul]
  simp_rw [hk_eq]
  rw [Finset.prod_comm]
  have hswap : ∀ i : Fin (n + 1),
      (∏ k : Fin (n + 1), ∏ j : Fin (n + 1),
        if i ≠ k ∧ j ≠ k ∧ i < j then |x i - x j| else 1) =
        ∏ j : Fin (n + 1), (if i < j then |x i - x j| else 1) ^ (n - 1) := by
    intro i
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · have hne : i ≠ j := hij.ne
      have hfilt : (∏ k : Fin (n + 1),
          if i ≠ k ∧ j ≠ k ∧ i < j then |x i - x j| else 1) =
            ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≠ i ∧ k ≠ j),
              |x i - x j| := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun k _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, and_true]
        tauto
      rw [hfilt, Finset.prod_const, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      congr 1
      have hsdiff : Finset.univ.filter (fun k : Fin (n + 1) ↦ k ≠ i ∧ k ≠ j) =
          Finset.univ \ ({i, j} : Finset (Fin (n + 1))) := by
        ext k
        simp
      rw [hsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair hne]
      omega
    · simp [hij]
  simp_rw [hswap]
  rw [pairProd_eq_ite, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_pow]

private lemma two_mul_sum_card_Ioi (n : ℕ) :
    2 * ((∑ i : Fin n, (Finset.Ioi i).card : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ, Fin.Ioi_zero_eq_map, Finset.card_map, Finset.card_fin]
      have hcard : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
        intro i
        have heq : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
          ext j
          refine Fin.cases (by simp) (fun k ↦ ?_) j
          simp [Fin.succ_lt_succ_iff]
        rw [heq, Finset.card_map]
      simp_rw [hcard]
      push_cast at ih ⊢
      linarith

private lemma pairProd_const_mul_add (c b : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    pairProd (fun i ↦ c * x i + b) =
      |c| ^ (∑ i : Fin n, (Finset.Ioi i).card) * pairProd x := by
  unfold pairProd
  have hfac : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      |(c * x i + b) - (c * x j + b)| = |c| * |x i - x j| := by
    intro i j _
    rw [show (c * x i + b) - (c * x j + b) = c * (x i - x j) by ring, abs_mul]
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, |(c * x i + b) - (c * x j + b)|) =
        |c| ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, |x i - x j| := fun i ↦ by
    rw [Finset.prod_congr rfl (hfac i), Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma nthDiameter_exp_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  positivity

private lemma nthDiameter_exp_mul_inv {n : ℕ} (hn : 2 ≤ n) :
    (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp

/-- The `n`-th Fekete diameter (maximum geometric mean of pairwise distances of `n` points) of
`K : Set ℝ`, defined as `0` when `n < 2`. -/
noncomputable def nthDiameter (K : Set ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    sSup ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K })
  else 0

/-- Definitional unfolding of `Real.nthDiameter`. -/
theorem nthDiameter_def (K : Set ℝ) (n : ℕ) :
    nthDiameter K n =
      if 2 ≤ n then
        sSup ((fun x : Fin n → ℝ ↦
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
            (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K })
      else 0 := rfl

@[simp, grind =]
theorem nthDiameter_zero (K : Set ℝ) : nthDiameter K 0 = 0 := rfl

@[simp, grind =]
theorem nthDiameter_one (K : Set ℝ) : nthDiameter K 1 = 0 := rfl

theorem nthDiameter_of_lt {n : ℕ} (hn : n < 2) (K : Set ℝ) : nthDiameter K n = 0 := by
  rw [nthDiameter_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]

theorem nthDiameter_of_le {n : ℕ} (hn : 2 ≤ n) (K : Set ℝ) :
    nthDiameter K n =
      sSup ((fun x : Fin n → ℝ ↦
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
          (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K }) := by
  rw [nthDiameter_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

theorem nthDiameter_nonneg (K : Set ℝ) (n : ℕ) : 0 ≤ nthDiameter K n := by
  rw [nthDiameter_def]
  split_ifs
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨x, _, rfl⟩
    exact Real.rpow_nonneg (pairProd_nonneg x) _
  · exact le_rfl

@[simp, grind =]
theorem nthDiameter_empty (n : ℕ) : nthDiameter ∅ n = 0 := by
  rw [nthDiameter_def]
  split_ifs with hn
  · have hn0 : 0 < n := by omega
    have hemp : { x : Fin n → ℝ | ∀ i, x i ∈ (∅ : Set ℝ) } = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
      exact ⟨⟨0, hn0⟩, id⟩
    rw [hemp, image_empty, Real.sSup_empty]
  · rfl

/-- Boundedness above of the `n`-point Vandermonde geometric means for bounded sets `K : Set ℝ`. -/
theorem bddAbove_nthDiameter_of_isBounded {K : Set ℝ} (hK : Bornology.IsBounded K) (n : ℕ) :
    BddAbove ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K }) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ)
    have hbd_pair : ∀ x : Fin n → ℝ, (∀ i, x i ∈ K) →
        pairProd x ≤ (2 * max R 0) ^ (∑ i : Fin n, (Finset.Ioi i).card) := by
      intro x hx
      have hdist : ∀ i j : Fin n, |x i - x j| ≤ 2 * max R 0 := fun i j ↦ by
        have hi : |x i| ≤ max R 0 := by
          have := mem_closedBall_zero_iff.mp (hR (hx i))
          exact (le_trans (by simpa [Real.norm_eq_abs] using this) (le_max_left R 0))
        have hj : |x j| ≤ max R 0 := by
          have := mem_closedBall_zero_iff.mp (hR (hx j))
          exact (le_trans (by simpa [Real.norm_eq_abs] using this) (le_max_left R 0))
        calc |x i - x j| ≤ |x i| + |x j| := abs_sub _ _
          _ ≤ max R 0 + max R 0 := add_le_add hi hj
          _ = 2 * max R 0 := by ring
      calc pairProd x
          = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| := rfl
        _ ≤ ∏ i : Fin n, ∏ _ ∈ Finset.Ioi i, (2 * max R 0) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
              fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hdist i j
        _ = (2 * max R 0) ^ (∑ i : Fin n, (Finset.Ioi i).card) := by
            simp [Finset.prod_pow_eq_pow_sum]
    refine ⟨((2 * max R 0) ^ (∑ i : Fin n, (Finset.Ioi i).card)) ^
      (2 / ((n : ℝ) * ((n : ℝ) - 1))), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.rpow_le_rpow (pairProd_nonneg x) (hbd_pair x hx) (nthDiameter_exp_pos hn).le
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    have hn_lt : n = 0 ∨ n = 1 := by omega
    rcases hn_lt with rfl | rfl <;> simp

/-- Boundedness above of the `n`-point Vandermonde geometric means for compact sets `K : Set ℝ`. -/
theorem bddAbove_nthDiameter {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    BddAbove ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K }) :=
  bddAbove_nthDiameter_of_isBounded hK.isBounded n

theorem le_nthDiameter {K : Set ℝ} {n : ℕ}
    (hbdd : BddAbove ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K }))
    (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ K) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiameter K n := by
  rw [nthDiameter_of_le hn]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

theorem le_nthDiameter_of_isCompact {K : Set ℝ} (hK : IsCompact K) {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ K) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiameter K n :=
  le_nthDiameter (bddAbove_nthDiameter hK n) hn hx

theorem nthDiameter_le {K : Set ℝ} {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ∈ K) →
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ M) :
    nthDiameter K n ≤ M := by
  rw [nthDiameter_of_le hn]
  refine Real.sSup_le ?_ hM
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- Existence of a Fekete `n`-tuple maximizing the pairwise product on a nonempty compact set. -/
theorem exists_mem_nthDiameter_eq {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, (∀ i, x i ∈ K) ∧
      nthDiameter K n =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ K
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ hK
  have hS_ne : S.Nonempty := ⟨fun _ ↦ hne.some, fun _ _ ↦ hne.some_mem⟩
  let f : (Fin n → ℝ) → ℝ := fun x ↦
    (pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))
  have hf_cont : Continuous f :=
    (pairProd_continuous n).rpow_const fun _ ↦ Or.inr (nthDiameter_exp_pos hn).le
  obtain ⟨x, hxS, hx_max⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
  have hxK : ∀ i, x i ∈ K := fun i ↦ hxS i (mem_univ i)
  refine ⟨x, hxK, le_antisymm ?_ (le_nthDiameter_of_isCompact hK hn hxK)⟩
  exact nthDiameter_le hn (Real.rpow_nonneg (pairProd_nonneg x) _) fun y hy ↦
    hx_max (fun i _ ↦ hy i)

theorem nthDiameter_mono_set {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (n : ℕ)
    (hbdd : BddAbove ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K₂ })) :
    nthDiameter K₁ n ≤ nthDiameter K₂ n := by
  by_cases hn : 2 ≤ n
  · refine nthDiameter_le hn (nthDiameter_nonneg K₂ n) fun x hx ↦ ?_
    exact le_nthDiameter hbdd hn fun i ↦ hK (hx i)
  · simp [nthDiameter_of_lt (not_le.mp hn)]

theorem nthDiameter_mono_set_of_isCompact {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂)
    (n : ℕ) : nthDiameter K₁ n ≤ nthDiameter K₂ n :=
  nthDiameter_mono_set hK n (bddAbove_nthDiameter hK₂ n)

@[simp, grind =]
theorem nthDiameter_singleton (a : ℝ) (n : ℕ) : nthDiameter {a} n = 0 := by
  by_cases hn : 2 ≤ n
  · refine le_antisymm ?_ (nthDiameter_nonneg _ _)
    refine nthDiameter_le hn le_rfl fun x hx ↦ ?_
    have h0 : x ⟨0, by omega⟩ = a := mem_singleton_iff.mp (hx _)
    have h1 : x ⟨1, by omega⟩ = a := mem_singleton_iff.mp (hx _)
    have hlt : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by simp
    have hprod0 : pairProd x = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) ?_
      refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
      simp [h0, h1]
    change (pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 0
    rw [hprod0, Real.zero_rpow (nthDiameter_exp_pos hn).ne']
  · exact nthDiameter_of_lt (not_le.mp hn) {a}

theorem nthDiameter_two_pair (a b : ℝ) : nthDiameter {a, b} 2 = |a - b| := by
  have hcomp : IsCompact ({a, b} : Set ℝ) := isCompact_singleton.insert a
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hexp : (2 : ℝ) / (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  refine le_antisymm ?_ ?_
  · refine nthDiameter_le (le_refl 2) (abs_nonneg _) fun x hx ↦ ?_
    have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |x i - x j|) = |x 0 - x 1| := by
      rw [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.prod_univ_one]
      simp [hIoi1]
    rw [hprod, hexp, Real.rpow_one]
    rcases mem_insert_iff.mp (hx 0) with h0 | h0 <;>
      rcases mem_insert_iff.mp (hx 1) with h1 | h1
    · rw [h0, mem_singleton_iff.mp h1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [h0, mem_singleton_iff.mp h1]
    · rw [mem_singleton_iff.mp h0, h1, abs_sub_comm]
    · rw [mem_singleton_iff.mp h0, mem_singleton_iff.mp h1, sub_self, abs_zero]; exact abs_nonneg _
  · let x : Fin 2 → ℝ := ![a, b]
    have hx : ∀ i : Fin 2, x i ∈ ({a, b} : Set ℝ) := by
      intro i
      fin_cases i <;> simp [x]
    have hle := le_nthDiameter_of_isCompact hcomp (le_refl 2) hx
    have hprod : (∏ i : Fin 2, ∏ j ∈ Finset.Ioi i, |x i - x j|) = |a - b| := by
      rw [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, Finset.prod_map, Fin.prod_univ_one]
      simp [hIoi1, x]
    rwa [hprod, hexp, Real.rpow_one] at hle

/-- Affine transformation law for Fekete `n`-th diameters. -/
theorem nthDiameter_image_affine (c b : ℝ) (K : Set ℝ) (n : ℕ) :
    nthDiameter ((fun x ↦ c * x + b) '' K) n = |c| * nthDiameter K n := by
  by_cases hn : 2 ≤ n
  · rcases eq_or_ne c 0 with rfl | hc
    · simp only [zero_mul, zero_add, abs_zero]
      rcases K.eq_empty_or_nonempty with rfl | hne
      · simp
      · have himg : (fun _ : ℝ ↦ b) '' K = {b} := by
          ext y
          simp only [mem_image, mem_singleton_iff]
          exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hne.some, hne.some_mem, hy.symm⟩⟩
        rw [himg, nthDiameter_singleton]
    · have himg :
          ((fun y : Fin n → ℝ ↦ (pairProd y) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) ''
            { y : Fin n → ℝ | ∀ i, y i ∈ (fun x ↦ c * x + b) '' K }) =
            (fun t : ℝ ↦ |c| * t) ''
              ((fun x : Fin n → ℝ ↦ (pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) ''
                { x : Fin n → ℝ | ∀ i, x i ∈ K }) := by
        have hpow_eq : ∀ x : Fin n → ℝ,
            (pairProd (fun i ↦ c * x i + b)) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) =
              |c| * (pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) := fun x ↦ by
          rw [pairProd_const_mul_add c b x,
            Real.mul_rpow (pow_nonneg (abs_nonneg c) _) (pairProd_nonneg x),
            ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]
          have hexp :
              ((∑ i : Fin n, (Finset.Ioi i).card : ℕ) : ℝ) *
                (2 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
            have h2 := two_mul_sum_card_Ioi n
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hn1 : (n : ℝ) - 1 ≠ 0 := by
              have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
              linarith
            field_simp
            linarith
          rw [hexp, Real.rpow_one]
        ext z
        simp only [mem_image, mem_ofPred_eq]
        constructor
        · rintro ⟨y, hy, rfl⟩
          choose x hxK hxy using hy
          have hy_eq : y = fun i ↦ c * x i + b := funext fun i ↦ (hxy i).symm
          rw [hy_eq, hpow_eq x]
          exact ⟨(pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))), ⟨x, hxK, rfl⟩, rfl⟩
        · rintro ⟨t, ⟨x, hxK, rfl⟩, rfl⟩
          exact ⟨fun i ↦ c * x i + b, fun i ↦ ⟨x i, hxK i, rfl⟩, hpow_eq x⟩
      rw [nthDiameter_of_le hn, nthDiameter_of_le hn]
      change sSup ((fun y : Fin n → ℝ ↦ (pairProd y) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) ''
        { y : Fin n → ℝ | ∀ i, y i ∈ (fun x ↦ c * x + b) '' K }) =
        |c| * sSup ((fun x : Fin n → ℝ ↦ (pairProd x) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) ''
          { x : Fin n → ℝ | ∀ i, x i ∈ K })
      rw [himg, ← smul_eq_mul |c|, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
      congr 1
  · simp [nthDiameter_of_lt (not_le.mp hn)]

private lemma nthDiameter_succ_le_of_bddAbove {K : Set ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hbdd : BddAbove ((fun x : Fin n → ℝ ↦
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1)))) '' { x : Fin n → ℝ | ∀ i, x i ∈ K })) :
    nthDiameter K (n + 1) ≤ nthDiameter K n := by
  refine nthDiameter_le (by omega) (nthDiameter_nonneg K n) fun x hx ↦ ?_
  have hexp_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)) zero_le_two
  have hk_le : ∀ k : Fin (n + 1),
      pairProd (x ∘ k.succAbove) ≤ (nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
    intro k
    have h1 := le_nthDiameter hbdd hn fun i ↦ hx (k.succAbove i)
    change (pairProd (x ∘ k.succAbove)) ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) ≤ nthDiameter K n at h1
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (pairProd_nonneg _) _) h1 hexp_nn
    rwa [← Real.rpow_mul (pairProd_nonneg _), nthDiameter_exp_mul_inv hn, Real.rpow_one] at h2
  have hprod_le : (pairProd x) ^ (n - 1) ≤
      ((nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2)) ^ (n + 1) := by
    rw [← prod_pairProd_succAbove x]
    calc ∏ k : Fin (n + 1), pairProd (x ∘ k.succAbove)
        ≤ ∏ _ : Fin (n + 1), (nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pairProd_nonneg _) fun k _ ↦ hk_le k
      _ = ((nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2)) ^ (n + 1) := by simp
  have hexp_pos : 0 < 2 / (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1)) := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  have hpow_le := Real.rpow_le_rpow (pow_nonneg (pairProd_nonneg x) (n - 1)) hprod_le hexp_pos.le
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn1_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hlhs : ((pairProd x) ^ (n - 1)) ^ (2 / (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) =
      (pairProd x) ^ (2 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pairProd_nonneg x)]
    congr 1
    have hsub : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    field_simp
  have hrhs : (((nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2)) ^ (n + 1)) ^
      (2 / (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))) = nthDiameter K n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg (nthDiameter_nonneg K n) _),
      ← Real.rpow_mul (nthDiameter_nonneg K n)]
    have hexp_eq :
        ((n : ℝ) * ((n : ℝ) - 1) / 2) *
          (((n + 1 : ℕ) : ℝ) * (2 / (((n : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1)))) = 1 := by
      push_cast
      field_simp
    rw [hexp_eq, Real.rpow_one]
  rwa [hlhs, hrhs] at hpow_le

/-- Monotonicity step `d_{n+1}(K) ≤ d_n(K)` for `2 ≤ n` on compact `K : Set ℝ`. -/
theorem nthDiameter_succ_le {K : Set ℝ} (hK : IsCompact K) {n : ℕ} (hn : 2 ≤ n) :
    nthDiameter K (n + 1) ≤ nthDiameter K n :=
  nthDiameter_succ_le_of_bddAbove hn (bddAbove_nthDiameter hK n)

/-- Antitonicity of `n ↦ nthDiameter K n` on `Set.Ici 2` for compact `K : Set ℝ`. -/
theorem nthDiameter_antitone {K : Set ℝ} (hK : IsCompact K) :
    AntitoneOn (nthDiameter K) (Set.Ici 2) := by
  intro m hm n hn hmn
  have hm2 : 2 ≤ m := hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      refine (nthDiameter_succ_le hK (by omega : 2 ≤ m + k)).trans (ih ?_ (by omega))
      simp only [mem_Ici]
      omega

theorem nthDiameter_le_of_le {K : Set ℝ} (hK : IsCompact K) {m n : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) : nthDiameter K n ≤ nthDiameter K m :=
  nthDiameter_antitone hK hm (le_trans hm hmn) hmn

private lemma nthDiameter_antitone_of_isBounded {K : Set ℝ} (hK : Bornology.IsBounded K) :
    AntitoneOn (nthDiameter K) (Set.Ici 2) := by
  intro m hm n _ hmn
  have hm2 : 2 ≤ m := hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simp
  | succ k ih =>
      refine (nthDiameter_succ_le_of_bddAbove (by omega : 2 ≤ m + k)
        (bddAbove_nthDiameter_of_isBounded hK _)).trans (ih (by simp; omega) (by omega))

private lemma exists_inj_of_infinite {α : Type*} {S : Set α} (hS : S.Infinite) (m : ℕ) :
    ∃ z : Fin m → α, Function.Injective z ∧ ∀ j, z j ∈ S := by
  obtain ⟨Z, hZ_sub, hZ_card⟩ := hS.exists_subset_card_eq m
  refine ⟨fun j ↦ (Z.equivFin.symm ⟨j.val, hZ_card ▸ j.isLt⟩ : α),
    fun _ _ eq ↦ ?_, fun j ↦ hZ_sub (Z.equivFin.symm _).property⟩
  exact Fin.ext (by simpa using congrArg Fin.val (Z.equivFin.symm.injective (Subtype.ext eq)))

private lemma nthDiameter_eq_zero_of_not_isBounded {K : Set ℝ} (hK : ¬ Bornology.IsBounded K)
    (n : ℕ) : nthDiameter K n = 0 := by
  by_cases hn : 2 ≤ n
  · rw [nthDiameter_of_le hn]
    refine Real.sSup_of_not_bddAbove ?_
    rintro ⟨M, hM⟩
    have hK_inf : K.Infinite := fun hfin ↦ hK hfin.isBounded
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : 1 ≤ m := by omega
    obtain ⟨y, hy_inj, hyK⟩ := exists_inj_of_infinite hK_inf m
    have hc_pos : 0 < pairProd y := pairProd_pos_of_injective hy_inj
    let B : ℝ := Finset.univ.sup' ⟨⟨0, hm1⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ |y i|)
    let M₁ : ℝ := max M 1
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let R₀ : ℝ := max 1 (M₁ ^ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) / pairProd y + 1)
    have hR₀_ge1 : 1 ≤ R₀ := le_max_left _ _
    have hz_ex : ∃ z ∈ K, B + R₀ < |z| := by
      by_contra hbd
      push Not at hbd
      apply hK
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
      exact ⟨B + R₀, fun z hz ↦ by simpa [Real.norm_eq_abs] using hbd z hz⟩
    obtain ⟨z, hzK, hz_big⟩ := hz_ex
    have hprod_ge : R₀ ≤ ∏ j : Fin m, |z - y j| := by
      have hterm : ∀ j : Fin m, R₀ ≤ |z - y j| := fun j ↦ by
        have hyB : |y j| ≤ B := Finset.le_sup' (fun i : Fin m ↦ |y i|) (Finset.mem_univ j)
        have htri := abs_sub_abs_le_abs_sub z (y j)
        linarith
      calc R₀ = R₀ ^ 1 := (pow_one R₀).symm
        _ ≤ R₀ ^ m := pow_le_pow_right₀ hR₀_ge1 hm1
        _ = ∏ _ : Fin m, R₀ := by simp
        _ ≤ ∏ j : Fin m, |z - y j| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun j _ ↦ hterm j
    let u : Fin (m + 1) → ℝ := Fin.cons z y
    have hpair_big : M₁ ^ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) <
        pairProd u := by
      dsimp [u]
      rw [pairProd_cons]
      have hR₀_gt : M₁ ^ (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) / pairProd y < R₀ :=
        lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
      have hmul := (div_lt_iff₀ hc_pos).mp hR₀_gt
      exact lt_of_lt_of_le hmul (mul_le_mul_of_nonneg_right hprod_ge hc_pos.le)
    have hrpow_big : M₁ < (pairProd u) ^
        (2 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) := by
      have hpos : 0 < (2 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) :=
        nthDiameter_exp_pos hn
      have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hM₁_pos.le _) hpair_big hpos
      have hmul_inv :
          (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) *
            (2 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) = 1 := by
        rw [mul_comm]; exact nthDiameter_exp_mul_inv hn
      rwa [← Real.rpow_mul hM₁_pos.le, hmul_inv, Real.rpow_one] at hlt
    have hmem : ∀ i : Fin (m + 1), u i ∈ K := fun i ↦ by
      refine Fin.cases ?_ ?_ i
      · exact hzK
      · exact hyK
    have hle_M := hM ⟨u, hmem, rfl⟩
    change (pairProd u) ^ (2 / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1))) ≤ M at hle_M
    have hM_le : M ≤ M₁ := le_max_left M 1
    linarith
  · exact nthDiameter_of_lt (not_le.mp hn) K

end NthDiameter

/-! ### 2. Transfinite Diameter and Basic Properties -/

section TransfiniteDiameter

/-- The transfinite diameter (Fekete capacity) `lim_{n → ∞} d_n(K)` of `K : Set ℝ`. -/
noncomputable def transfiniteDiameter (K : Set ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (nthDiameter K)

/-- Definitional unfolding of `Real.transfiniteDiameter`. -/
theorem transfiniteDiameter_def (K : Set ℝ) :
    transfiniteDiameter K = Filter.limUnder Filter.atTop (nthDiameter K) := rfl

private lemma tendsto_nthDiameter_iInf_of_isBounded {K : Set ℝ} (hK : Bornology.IsBounded K) :
    Tendsto (nthDiameter K) atTop (𝓝 (⨅ k : ℕ, nthDiameter K (k + 2))) := by
  let u : ℕ → ℝ := fun k ↦ nthDiameter K (k + 2)
  have hu_anti : Antitone u := fun a b hab ↦
    nthDiameter_antitone_of_isBounded hK (by simp : 2 ≤ a + 2) (by simp : 2 ≤ b + 2) (by omega)
  have hu_bdd : BddBelow (range u) := ⟨0, by rintro _ ⟨k, rfl⟩; exact nthDiameter_nonneg K (k + 2)⟩
  have hlim := tendsto_atTop_ciInf hu_anti hu_bdd
  exact (tendsto_add_atTop_iff_nat 2).mp hlim

private lemma tendsto_nthDiameter_transfiniteDiameter_of_isBounded {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    Tendsto (nthDiameter K) atTop (𝓝 (transfiniteDiameter K)) := by
  have h := tendsto_nthDiameter_iInf_of_isBounded hK
  rwa [transfiniteDiameter_def, h.limUnder_eq]

/-- Convergence of the `n`-th Fekete diameters `d_n(K)` to `Real.transfiniteDiameter K` on
compact `K : Set ℝ`. -/
theorem tendsto_nthDiameter_transfiniteDiameter {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (nthDiameter K) atTop (𝓝 (transfiniteDiameter K)) :=
  tendsto_nthDiameter_transfiniteDiameter_of_isBounded hK.isBounded

theorem transfiniteDiameter_eq_iInf {K : Set ℝ} (hK : IsCompact K) :
    transfiniteDiameter K = ⨅ k : ℕ, nthDiameter K (k + 2) :=
  tendsto_nhds_unique (tendsto_nthDiameter_transfiniteDiameter hK)
    (tendsto_nthDiameter_iInf_of_isBounded hK.isBounded)

theorem transfiniteDiameter_le_nthDiameter {K : Set ℝ} (hK : IsCompact K) {n : ℕ}
    (hn : 2 ≤ n) : transfiniteDiameter K ≤ nthDiameter K n := by
  rw [transfiniteDiameter_eq_iInf hK]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  exact ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact nthDiameter_nonneg K (j + 2)⟩ k

theorem transfiniteDiameter_nonneg (K : Set ℝ) : 0 ≤ transfiniteDiameter K := by
  by_cases hK : Bornology.IsBounded K
  · exact ge_of_tendsto (tendsto_nthDiameter_transfiniteDiameter_of_isBounded hK)
      (Eventually.of_forall (nthDiameter_nonneg K))
  · have hzero : nthDiameter K = fun _ ↦ 0 := funext (nthDiameter_eq_zero_of_not_isBounded hK)
    have htend : Tendsto (nthDiameter K) atTop (𝓝 0) := by
      rw [hzero]; exact tendsto_const_nhds
    rw [transfiniteDiameter_def, htend.limUnder_eq]

theorem transfiniteDiameter_mono {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (hK₂ : IsCompact K₂) :
    transfiniteDiameter K₁ ≤ transfiniteDiameter K₂ := by
  have hK₁_bd : Bornology.IsBounded K₁ := hK₂.isBounded.subset hK
  exact le_of_tendsto_of_tendsto (tendsto_nthDiameter_transfiniteDiameter_of_isBounded hK₁_bd)
    (tendsto_nthDiameter_transfiniteDiameter hK₂)
    (Eventually.of_forall fun n ↦ nthDiameter_mono_set_of_isCompact hK hK₂ n)

@[simp, grind =]
theorem transfiniteDiameter_empty : transfiniteDiameter ∅ = 0 := by
  have h := tendsto_nthDiameter_transfiniteDiameter (isCompact_empty : IsCompact (∅ : Set ℝ))
  have h0 : nthDiameter ∅ = fun _ ↦ 0 := funext nthDiameter_empty
  rw [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

@[simp, grind =]
theorem transfiniteDiameter_singleton (a : ℝ) : transfiniteDiameter {a} = 0 := by
  have h := tendsto_nthDiameter_transfiniteDiameter (isCompact_singleton : IsCompact ({a} : Set ℝ))
  have h0 : nthDiameter {a} = fun _ ↦ 0 := funext (nthDiameter_singleton a)
  rw [h0] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- Affine scaling and translation invariance of `Real.transfiniteDiameter`. -/
theorem transfiniteDiameter_image_affine (c b : ℝ) (K : Set ℝ) :
    transfiniteDiameter ((fun x ↦ c * x + b) '' K) = |c| * transfiniteDiameter K := by
  have hlim_all : ∀ S : Set ℝ, Tendsto (nthDiameter S) atTop (𝓝 (transfiniteDiameter S)) := by
    intro S
    by_cases hS : Bornology.IsBounded S
    · exact tendsto_nthDiameter_transfiniteDiameter_of_isBounded hS
    · have h0 : nthDiameter S = fun _ ↦ 0 := funext (nthDiameter_eq_zero_of_not_isBounded hS)
      have ht : Tendsto (nthDiameter S) atTop (𝓝 0) := by
        rw [h0]
        exact tendsto_const_nhds
      rwa [transfiniteDiameter_def, ht.limUnder_eq]
  have h1 := hlim_all ((fun x ↦ c * x + b) '' K)
  have h2 := (hlim_all K).const_mul |c|
  have haff : nthDiameter ((fun x ↦ c * x + b) '' K) = fun n ↦ |c| * nthDiameter K n :=
    funext (nthDiameter_image_affine c b K)
  rw [haff] at h1
  exact tendsto_nhds_unique h1 h2

end TransfiniteDiameter

end Real

namespace Polynomial

/-! ### 3. Submultiplicativity and Fekete Convergence of Chebyshev Constants -/

section ChebyshevAsymptotic

/-- **Submultiplicativity** of unweighted Chebyshev constants on compact `K : Set ℝ`:
`τ_{m + n}(K) ≤ τ_m(K) * τ_n(K)`. -/
theorem weightedChebyshevNorm_one_submultiplicative {K : Set ℝ} (hK : IsCompact K) (m n : ℕ) :
    weightedChebyshevNorm (fun _ ↦ 1) K (m + n) ≤
      weightedChebyshevNorm (fun _ ↦ 1) K m * weightedChebyshevNorm (fun _ ↦ 1) K n := by
  let pm := weightedChebyshev (fun _ ↦ 1) K m
  let pn := weightedChebyshev (fun _ ↦ 1) K n
  have hpm_mon : pm.Monic := weightedChebyshev_monic _ _ _
  have hpn_mon : pn.Monic := weightedChebyshev_monic _ _ _
  have hpm_deg : pm.natDegree = m := weightedChebyshev_natDegree _ _ _
  have hpn_deg : pn.natDegree = n := weightedChebyshev_natDegree _ _ _
  have hmul_mon : (pm * pn).Monic := hpm_mon.mul hpn_mon
  have hmul_deg : (pm * pn).natDegree = m + n := by
    rw [natDegree_mul' (by simp [hpm_mon.leadingCoeff, hpn_mon.leadingCoeff]), hpm_deg, hpn_deg]
  have hle_sup := weightedChebyshevNorm_le (w := fun _ ↦ 1) (K := K) hmul_mon hmul_deg
  have hsup_le : weightedSupNorm (fun _ ↦ 1) K (pm * pn) ≤
      weightedChebyshevNorm (fun _ ↦ 1) K m * weightedChebyshevNorm (fun _ ↦ 1) K n := by
    refine weightedSupNorm_le
      (mul_nonneg (weightedChebyshevNorm_nonneg _ _ _) (weightedChebyshevNorm_nonneg _ _ _))
      fun x hx ↦ ?_
    have hpm_x := (le_weightedSupNorm_of_continuousOn hK continuousOn_const pm hx).trans_eq
      (weightedSupNorm_weightedChebyshev hK continuousOn_const m)
    have hpn_x := (le_weightedSupNorm_of_continuousOn hK continuousOn_const pn hx).trans_eq
      (weightedSupNorm_weightedChebyshev hK continuousOn_const n)
    calc |(1 : ℝ) * (pm * pn).eval x|
        = |(1 : ℝ) * pm.eval x| * |(1 : ℝ) * pn.eval x| := by
          simp only [one_mul, eval_mul, abs_mul]
      _ ≤ weightedChebyshevNorm (fun _ ↦ 1) K m * weightedChebyshevNorm (fun _ ↦ 1) K n :=
          mul_le_mul hpm_x hpn_x (abs_nonneg _) (weightedChebyshevNorm_nonneg _ _ _)
  exact hle_sup.trans hsup_le

/-- `Submultiplicative` bundle for `n ↦ weightedChebyshevNorm (fun _ ↦ 1) K n` on compact `K`. -/
theorem submultiplicative_weightedChebyshevNorm_one {K : Set ℝ} (hK : IsCompact K) :
    Submultiplicative (fun n ↦ weightedChebyshevNorm (fun _ ↦ 1) K n) :=
  fun m n ↦ weightedChebyshevNorm_one_submultiplicative hK m n

/-- Convergence of the `n`-th roots of unweighted Chebyshev constants on compact `K : Set ℝ`
via Fekete's submultiplicative lemma. -/
theorem tendsto_weightedChebyshevNorm_one_rpow_inv {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ (weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Filter.limUnder atTop
        (fun n : ℕ ↦ (weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))))) := by
  have hsub := submultiplicative_weightedChebyshevNorm_one hK
  have hlim := hsub.tendsto_lim (fun n ↦ weightedChebyshevNorm_nonneg _ _ n)
  simp_rw [← one_div] at hlim
  rwa [hlim.limUnder_eq]

/-- Point insertion inequality `τ_{n + 1}(insert a K) ≤ sup_{x ∈ K} |x - a| * τ_n(K)`. -/
theorem weightedChebyshevNorm_one_insert_le {K : Set ℝ} (hK : IsCompact K) (a : ℝ) (n : ℕ) :
    weightedChebyshevNorm (fun _ ↦ 1) (insert a K) (n + 1) ≤
      weightedSupNorm (fun _ ↦ 1) K (X - C a) * weightedChebyshevNorm (fun _ ↦ 1) K n := by
  let pn := weightedChebyshev (fun _ ↦ 1) K n
  have hpn_mon : pn.Monic := weightedChebyshev_monic _ _ _
  have hpn_deg : pn.natDegree = n := weightedChebyshev_natDegree _ _ _
  have hq_mon : ((X - C a) * pn).Monic := (monic_X_sub_C a).mul hpn_mon
  have hq_deg : ((X - C a) * pn).natDegree = n + 1 := by
    rw [natDegree_mul' (by simp [hpn_mon.leadingCoeff]), natDegree_X_sub_C, hpn_deg, add_comm]
  refine (weightedChebyshevNorm_le (w := fun _ ↦ 1) (K := insert a K) hq_mon hq_deg).trans ?_
  refine weightedSupNorm_le
    (mul_nonneg (weightedSupNorm_nonneg _ _ _) (weightedChebyshevNorm_nonneg _ _ _))
    fun x hx ↦ ?_
  rcases mem_insert_iff.mp hx with rfl | hxK
  · simp [mul_nonneg (weightedSupNorm_nonneg (fun _ ↦ 1) K (X - C x))
      (weightedChebyshevNorm_nonneg (fun _ ↦ 1) K n)]
  · have h1 := le_weightedSupNorm_of_continuousOn hK
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K) (X - C a) hxK
    have h2 := (le_weightedSupNorm_of_continuousOn hK
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K) pn hxK).trans_eq
      (weightedSupNorm_weightedChebyshev hK
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K) n)
    calc |(1 : ℝ) * ((X - C a) * pn).eval x|
        = |(1 : ℝ) * (X - C a).eval x| * |(1 : ℝ) * pn.eval x| := by
          simp only [one_mul, eval_mul, abs_mul]
      _ ≤ weightedSupNorm (fun _ ↦ 1) K (X - C a) * weightedChebyshevNorm (fun _ ↦ 1) K n :=
          mul_le_mul h1 h2 (abs_nonneg _) (weightedSupNorm_nonneg _ _ _)

private lemma exists_inj_of_not_finite_lt_local {α : Type*} {S : Set α} (m : ℕ)
    (h : ¬ ∃ hfin : S.Finite, hfin.toFinset.card < m) :
    ∃ z : Fin m → α, Function.Injective z ∧ ∀ j, z j ∈ S := by
  by_cases hfin : S.Finite
  · have hm : m ≤ hfin.toFinset.card := by
      by_contra hlt; exact h ⟨hfin, Nat.lt_of_not_le hlt⟩
    refine ⟨fun j ↦ (hfin.toFinset.equivFin.symm ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : α),
      fun _ _ eq ↦ ?_, fun j ↦ hfin.mem_toFinset.mp (hfin.toFinset.equivFin.symm _).property⟩
    have hval := congrArg Fin.val (hfin.toFinset.equivFin.symm.injective (Subtype.ext eq))
    exact Fin.ext (by simpa using hval)
  · obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq m
    refine ⟨fun j ↦ (Z.equivFin.symm ⟨j.val, hZ_card ▸ j.isLt⟩ : α),
      fun _ _ eq ↦ ?_, fun j ↦ hZ_sub (Z.equivFin.symm _).property⟩
    have hval := congrArg Fin.val (Z.equivFin.symm.injective (Subtype.ext eq))
    exact Fin.ext (by simpa using hval)

/-- Upper bound `τ_n(K) ≤ d_n(K)^n` for `2 ≤ n` on compact `K : Set ℝ`. -/
theorem weightedChebyshevNorm_one_le_nthDiameter_pow {K : Set ℝ} (hK : IsCompact K) {n : ℕ}
    (hn : 2 ≤ n) :
    weightedChebyshevNorm (fun _ ↦ 1) K n ≤ (Real.nthDiameter K n) ^ n := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hd_nn : 0 ≤ Real.nthDiameter K n := Real.nthDiameter_nonneg K n
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hno_inj : ¬ ∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i, x i ∈ K := by
      rintro ⟨x, hx_inj, hxK⟩
      have hpos : 0 < (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) ^
          (2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
        refine Real.rpow_pos_of_pos ?_ _
        exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦
          abs_pos.mpr (sub_ne_zero.mpr (fun heq ↦ (Finset.mem_Ioi.mp hj).ne (hx_inj heq)))
      have hle := Real.le_nthDiameter_of_isCompact hK hn hxK
      linarith
    obtain ⟨hfin, hF_lt⟩ : ∃ hfin : K.Finite, hfin.toFinset.card < n := by
      by_contra h
      exact hno_inj (exists_inj_of_not_finite_lt_local n h)
    let F : Finset ℝ := hfin.toFinset
    have hF_card : F.card < n := hF_lt
    let p : ℝ[X] := X ^ (n - F.card) * ∏ b ∈ F, (X - C b)
    have hQF_mon : (∏ b ∈ F, (X - C b)).Monic :=
      monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b
    have hp_mon : p.Monic := (monic_X_pow (n - F.card)).mul hQF_mon
    have hp_deg : p.natDegree = n := by
      rw [natDegree_mul' (by simp [hQF_mon.leadingCoeff]), natDegree_X_pow,
        natDegree_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b]
      simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    have hp_zero : weightedSupNorm (fun _ ↦ 1) K p ≤ 0 := by
      refine weightedSupNorm_le le_rfl fun y hy ↦ ?_
      have hyF : y ∈ F := hfin.mem_toFinset.mpr hy
      have hev : (∏ b ∈ F, (X - C b)).eval y = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero hyF (by simp)
      simp [p, eval_mul, hev]
    rw [← hd0, zero_pow (by omega)]
    exact (weightedChebyshevNorm_le (w := fun _ ↦ 1) (K := K) hp_mon hp_deg).trans hp_zero
  · obtain ⟨x, hxK, hx_eq⟩ := Real.exists_mem_nthDiameter_eq hK hne hn
    let p : ℝ[X] := ∏ i : Fin n, (X - C (x i))
    have hp_mon : p.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)
    have hp_deg : p.natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)]
      simp
    have hV_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) =
        (Real.nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      have hprod_nn : 0 ≤ ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| :=
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      have hexp : (2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          linarith
        field_simp
      rw [hx_eq, ← Real.rpow_mul hprod_nn, hexp, Real.rpow_one]
    have hV_pos : 0 < ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| := by
      rw [hV_eq]
      exact Real.rpow_pos_of_pos hd_pos _
    have hp_sup : weightedSupNorm (fun _ ↦ 1) K p ≤ (Real.nthDiameter K n) ^ n := by
      refine weightedSupNorm_le (pow_nonneg hd_nn n) fun y hy ↦ ?_
      let u : Fin (n + 1) → ℝ := Fin.cons y x
      have hcons_mem : ∀ i : Fin (n + 1), u i ∈ K := fun i ↦ by
        refine Fin.cases ?_ ?_ i
        · exact hy
        · exact hxK
      have hle_next := Real.le_nthDiameter_of_isCompact hK (by omega : 2 ≤ n + 1) hcons_mem
      have hprod_cons :
          (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |u i - u j|) =
            |p.eval y| * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) := by
        have hp_eval : |p.eval y| = ∏ j : Fin n, |y - x j| := by
          simp only [p, eval_prod, Finset.abs_prod, eval_sub, eval_X, eval_C]
        rw [hp_eval, Fin.prod_univ_succ]
        congr 1
        · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [u]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Fin.prod_Ioi_succ]
          exact Finset.prod_congr rfl fun j _ ↦ by simp [u]
      have hcons_nn :
          0 ≤ ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, |u i - u j| :=
        Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      have hexp_next_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) := by
        have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h1)) zero_le_two
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hcons_nn _) hle_next hexp_next_nn
      have hexp_next_eq :
          (2 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) *
            (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) = 1 := by
        have hn10 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn11 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
          linarith
        field_simp
      rw [← Real.rpow_mul hcons_nn, hexp_next_eq, Real.rpow_one, hprod_cons] at h1
      have h2 : (Real.nthDiameter K (n + 1)) ^
          (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) ≤
          (Real.nthDiameter K n) ^ (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) :=
        Real.rpow_le_rpow (Real.nthDiameter_nonneg K (n + 1))
          (Real.nthDiameter_succ_le hK hn) hexp_next_nn
      have hpow_split :
          (Real.nthDiameter K n) ^ (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2) =
            (Real.nthDiameter K n) ^ n *
              (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j|) := by
        rw [hV_eq, ← Real.rpow_natCast, ← Real.rpow_add hd_pos]
        congr 1
        push_cast
        ring
      have h3 := (h1.trans h2).trans_eq hpow_split
      rw [one_mul]
      exact le_of_mul_le_mul_right h3 hV_pos
    exact (weightedChebyshevNorm_le (w := fun _ ↦ 1) (K := K) hp_mon hp_deg).trans hp_sup

end ChebyshevAsymptotic

end Polynomial

namespace Real

/-! ### 4. Fekete–Chebyshev Equality and Point-Insertion Stability -/

section FeketeChebyshev

/-- Lower bound on `d_n(K)` via Vandermonde determinants and Chebyshev polynomials:
`d_n(K)^{n(n - 1)/2} ≤ n! * ∏_{k < n} τ_k(K)`. -/
theorem nthDiameter_pow_le_factorial_mul_prod_weightedChebyshevNorm {K : Set ℝ}
    (hK : IsCompact K) {n : ℕ} (hn : 2 ≤ n) :
    (nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
      (Nat.factorial n : ℝ) *
        ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k := by
  let q : Fin n → ℝ[X] := fun j ↦ Polynomial.weightedChebyshev (fun _ ↦ 1) K j.val
  have hq_deg : ∀ j : Fin n, (q j).natDegree = (j : ℕ) := fun j ↦
    Polynomial.weightedChebyshev_natDegree _ _ _
  have hq_mon : ∀ j : Fin n, (q j).Monic := fun j ↦
    Polynomial.weightedChebyshev_monic _ _ _
  have hpt : ∀ x : Fin n → ℝ, (∀ i, x i ∈ K) →
      pairProd x ≤ (Nat.factorial n : ℝ) *
        ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k := by
    intro x hx
    have hV_det : pairProd x = |(Matrix.vandermonde x).det| := by
      rw [Matrix.det_vandermonde, Finset.abs_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.abs_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact abs_sub_comm (x i) (x j)
    have hdet_eq := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x q hq_deg hq_mon
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (q j).eval (x i)
    have hM_det : |M.det| ≤ ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |M (σ i) i| := by
      rw [Matrix.det_apply']
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      rw [abs_mul, Finset.abs_prod]
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
    have hperm_le : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, |M (σ i) i|) ≤
          ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k := by
      intro σ
      have hterm : ∀ i : Fin n,
          |M (σ i) i| ≤ Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K i.val := fun i ↦ by
        have hev := Polynomial.le_weightedSupNorm_of_continuousOn hK
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K) (q i) (hx (σ i))
        rw [Polynomial.weightedSupNorm_weightedChebyshev hK
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) K) i.val] at hev
        simpa [M, q] using hev
      calc ∏ i : Fin n, |M (σ i) i|
          ≤ ∏ i : Fin n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K i.val :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hterm i
        _ = ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k :=
            Fin.prod_univ_eq_prod_range
              (fun k ↦ Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k) n
    calc pairProd x = |M.det| := by rw [hV_det, hdet_eq]
      _ ≤ ∑ _ : Equiv.Perm (Fin n),
            ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k :=
          hM_det.trans (Finset.sum_le_sum fun σ _ ↦ hperm_le σ)
      _ = (Nat.factorial n : ℝ) *
            ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k := by
          simp [Finset.sum_const, Fintype.card_perm]
  have hrhs_nn : 0 ≤ (Nat.factorial n : ℝ) *
      ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun k _ ↦ Polynomial.weightedChebyshevNorm_nonneg _ _ k)
  have hd_le : nthDiameter K n ≤
      ((Nat.factorial n : ℝ) *
        ∏ k ∈ Finset.range n, Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K k) ^
          (2 / ((n : ℝ) * ((n : ℝ) - 1))) := by
    refine nthDiameter_le hn (Real.rpow_nonneg hrhs_nn _) fun x hx ↦ ?_
    exact Real.rpow_le_rpow (pairProd_nonneg x) (hpt x hx) (nthDiameter_exp_pos hn).le
  have hexp_nn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn1)) zero_le_two
  have hpow := Real.rpow_le_rpow (nthDiameter_nonneg K n) hd_le hexp_nn
  rwa [← Real.rpow_mul hrhs_nn, nthDiameter_exp_mul_inv hn, Real.rpow_one] at hpow

private lemma two_mul_sum_range (n : ℕ) :
    2 * ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      linarith

private lemma transfiniteDiameter_le_add_of_chebyshev {K : Set ℝ} (hK : IsCompact K)
    {c : ℝ}
    (hc_lim : Tendsto
      (fun n : ℕ ↦ (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ)))
      atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) : transfiniteDiameter K ≤ c + ε := by
  let τ : ℕ → ℝ := fun n ↦ Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n
  let L : ℝ := c + ε
  have hc_nn : 0 ≤ c := ge_of_tendsto hc_lim
    (Eventually.of_forall fun n ↦
      Real.rpow_nonneg (Polynomial.weightedChebyshevNorm_nonneg _ _ n) _)
  have hL_pos : 0 < L := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc_lim.eventually (ge_mem_nhds (by linarith : c < L)))
  let S_N : ℕ := ∑ k ∈ Finset.range N, k
  let A : ℝ := (∏ k ∈ Finset.range N, τ k) * (L ^ S_N)⁻¹
  have hA_nn : 0 ≤ A :=
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ Polynomial.weightedChebyshevNorm_nonneg _ _ k)
      (inv_nonneg.mpr (pow_nonneg hL_pos.le S_N))
  let B : ℝ := max 1 A
  have hB_ge1 : 1 ≤ B := le_max_left 1 A
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hτ_le_pow : ∀ k ≥ max N 1, τ k ≤ L ^ k := fun k hk ↦ by
    have hkN : N ≤ k := le_trans (le_max_left N 1) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (Polynomial.weightedChebyshevNorm_nonneg _ _ k) _) (hN k hkN)
      (Nat.cast_nonneg k)
    rwa [← Real.rpow_mul (Polynomial.weightedChebyshevNorm_nonneg _ _ k),
      one_div_mul_cancel hk_ne, Real.rpow_one, Real.rpow_natCast] at h1
  let N₀ : ℕ := max (max N 1) 2
  have hprod_le : ∀ n ≥ N₀,
      (∏ k ∈ Finset.range n, τ k) ≤ A * L ^ (∑ k ∈ Finset.range n, k) := by
    intro n hn
    have hN_le_n : max N 1 ≤ n := le_trans (le_max_left _ _) hn
    have hNn : N ≤ n := le_trans (le_max_left N 1) hN_le_n
    rw [← Finset.prod_range_mul_prod_Ico τ hNn]
    have hIco_le : (∏ k ∈ Finset.Ico N n, τ k) ≤ ∏ k ∈ Finset.Ico N n, L ^ k := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ Polynomial.weightedChebyshevNorm_nonneg _ _ k)
        fun k hk ↦ ?_
      have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K 0 ≤ 1 := by
          rw [Polynomial.weightedChebyshevNorm_zero_degree]
          refine Polynomial.weightedSupNorm_le zero_le_one fun _ _ ↦ by simp
        simpa [τ] using h0
      · exact hτ_le_pow k (max_le hkN (Nat.one_le_iff_ne_zero.mpr hk0))
    have hsum_eq : (∏ k ∈ Finset.Ico N n, L ^ k) = L ^ (∑ k ∈ Finset.Ico N n, k) := by
      rw [Finset.prod_pow_eq_pow_sum]
    have hL_split : L ^ (∑ k ∈ Finset.Ico N n, k) =
        (L ^ S_N)⁻¹ * L ^ (∑ k ∈ Finset.range n, k) := by
      have hsum_add : S_N + ∑ k ∈ Finset.Ico N n, k = ∑ k ∈ Finset.range n, k :=
        Finset.sum_range_add_sum_Ico (fun k ↦ k) hNn
      rw [← hsum_add, pow_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero S_N hL_pos.ne'),
        one_mul]
    calc (∏ k ∈ Finset.range N, τ k) * (∏ k ∈ Finset.Ico N n, τ k)
        ≤ (∏ k ∈ Finset.range N, τ k) * ((L ^ S_N)⁻¹ * L ^ (∑ k ∈ Finset.range n, k)) :=
          mul_le_mul_of_nonneg_left (hIco_le.trans_eq (hsum_eq.trans hL_split))
            (Finset.prod_nonneg fun k _ ↦ Polynomial.weightedChebyshevNorm_nonneg _ _ k)
      _ = A * L ^ (∑ k ∈ Finset.range n, k) := by rw [← mul_assoc]
  have hd_ev : ∀ᶠ n : ℕ in atTop,
      nthDiameter K n ≤
        ((n : ℝ) ^ (2 / ((n : ℝ) - 1)) * B ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) * L := by
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ 2) hn
    have hexp_pos : 0 < 2 / ((n : ℝ) * ((n : ℝ) - 1)) := nthDiameter_exp_pos hn2
    have h1 := nthDiameter_pow_le_factorial_mul_prod_weightedChebyshevNorm hK hn2
    have h2 : (nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤
        ((Nat.factorial n : ℝ) * A) * L ^ (∑ k ∈ Finset.range n, k) := by
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hprod_le n hn) (Nat.cast_nonneg _)
    have h3 : ((Nat.factorial n : ℝ) * A) * L ^ (∑ k ∈ Finset.range n, k) ≤
        ((n : ℝ) ^ n * B) * L ^ (∑ k ∈ Finset.range n, k) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL_pos.le _)
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le_pow n) (le_max_right 1 A)
        hA_nn (pow_nonneg (Nat.cast_nonneg n) n)
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (nthDiameter_nonneg K n) _) (h2.trans h3)
      hexp_pos.le
    have hlhs : ((nthDiameter K n) ^ ((n : ℝ) * ((n : ℝ) - 1) / 2)) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) = nthDiameter K n := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        linarith
      rw [← Real.rpow_mul (nthDiameter_nonneg K n),
        show ((n : ℝ) * ((n : ℝ) - 1) / 2) * (2 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 by
          field_simp,
        Real.rpow_one]
    have hrhs : (((n : ℝ) ^ n * B) * L ^ (∑ k ∈ Finset.range n, k)) ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) =
        ((n : ℝ) ^ (2 / ((n : ℝ) - 1)) * B ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) * L := by
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) n) hB_pos.le)
        (pow_nonneg hL_pos.le _), Real.mul_rpow (pow_nonneg (Nat.cast_nonneg n) n) hB_pos.le]
      congr 1
      · congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          linarith
        field_simp
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
        have hsum := two_mul_sum_range n
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hn1 : (n : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          linarith
        have hexp : ((∑ k ∈ Finset.range n, k : ℕ) : ℝ) *
            (2 / ((n : ℝ) * ((n : ℝ) - 1))) = 1 := by
          field_simp
          linarith
        rw [hexp, Real.rpow_one]
    rwa [hlhs, hrhs] at h4
  have ht_n : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 / ((n : ℝ) - 1))) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add (2 : ℝ) (1 : ℝ) (-1 : ℝ) zero_ne_one).comp
      tendsto_natCast_atTop_atTop
    refine h.congr fun n ↦ ?_
    simp [sub_eq_add_neg]
  have ht_exp : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) * ((n : ℝ) - 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ) - 1)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hsub
    simpa using tendsto_const_nhds.div_atTop hmul
  have ht_B : Tendsto (fun n : ℕ ↦ B ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hB_pos.ne').tendsto.comp ht_exp
    simpa [Function.comp_def, Real.rpow_zero] using h
  have ht_rhs : Tendsto
      (fun n : ℕ ↦
        ((n : ℝ) ^ (2 / ((n : ℝ) - 1)) * B ^ (2 / ((n : ℝ) * ((n : ℝ) - 1)))) * L)
      atTop (𝓝 L) := by
    simpa using ((ht_n.mul ht_B).mul_const L)
  exact le_of_tendsto_of_tendsto (tendsto_nthDiameter_transfiniteDiameter hK) ht_rhs hd_ev

/-- **Fekete–Chebyshev theorem**: for any compact `K : Set ℝ`, the `n`-th roots of the unweighted
Chebyshev constants `(τ_n(K))^{1/n}` converge to `Real.transfiniteDiameter K`. -/
theorem tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter {K : Set ℝ}
    (hK : IsCompact K) :
    Tendsto (fun n : ℕ ↦ (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ)))
      atTop (𝓝 (transfiniteDiameter K)) := by
  let τ : ℕ → ℝ := fun n ↦ Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n
  let c : ℝ := Filter.limUnder atTop (fun n : ℕ ↦ τ n ^ (1 / (n : ℝ)))
  have hc_lim : Tendsto (fun n : ℕ ↦ τ n ^ (1 / (n : ℝ))) atTop (𝓝 c) :=
    Polynomial.tendsto_weightedChebyshevNorm_one_rpow_inv hK
  have hτ_le_d : ∀ᶠ n : ℕ in atTop, τ n ^ (1 / (n : ℝ)) ≤ nthDiameter K n := by
    refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
    have h1 := Polynomial.weightedChebyshevNorm_one_le_nthDiameter_pow hK hn
    have h2 := Real.rpow_le_rpow (Polynomial.weightedChebyshevNorm_nonneg _ _ n) h1
      (by positivity : 0 ≤ 1 / (n : ℝ))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (nthDiameter_nonneg K n),
      mul_one_div_cancel hn_ne, Real.rpow_one] at h2
  have hc_le_td : c ≤ transfiniteDiameter K :=
    le_of_tendsto_of_tendsto hc_lim (tendsto_nthDiameter_transfiniteDiameter hK) hτ_le_d
  have htd_le_c : transfiniteDiameter K ≤ c :=
    le_of_forall_pos_le_add fun _ hε ↦ transfiniteDiameter_le_add_of_chebyshev hK hc_lim hε
  have heq : c = transfiniteDiameter K := le_antisymm hc_le_td htd_le_c
  simpa only [τ, ← heq] using hc_lim

/-- Characterization of `Real.transfiniteDiameter K` as the limit of `n`-th roots of unweighted
Chebyshev constants on compact `K : Set ℝ`. -/
theorem transfiniteDiameter_eq_limUnder_weightedChebyshevNorm_one {K : Set ℝ}
    (hK : IsCompact K) :
    transfiniteDiameter K =
      Filter.limUnder atTop
        (fun n : ℕ ↦ (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))) :=
  (tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter hK).limUnder_eq.symm

/-- Adding a single point to a compact set `K : Set ℝ` does not increase its transfinite
diameter. -/
theorem transfiniteDiameter_insert_le {K : Set ℝ} (hK : IsCompact K) (a : ℝ) :
    transfiniteDiameter (insert a K) ≤ transfiniteDiameter K := by
  have hK' : IsCompact (insert a K) := hK.insert a
  let M : ℝ := Polynomial.weightedSupNorm (fun _ ↦ 1) K (Polynomial.X - Polynomial.C a)
  have hM_nn : 0 ≤ M := Polynomial.weightedSupNorm_nonneg _ _ _
  have h_ins_le : ∀ n : ℕ,
      Polynomial.weightedChebyshevNorm (fun _ ↦ 1) (insert a K) (n + 1) ≤
        M * Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n :=
    Polynomial.weightedChebyshevNorm_one_insert_le hK a
  have hlhs : Tendsto
      (fun n : ℕ ↦
        (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) (insert a K) (n + 1)) ^
          (1 / ((n : ℝ) + 1)))
      atTop (𝓝 (transfiniteDiameter (insert a K))) := by
    have h := (tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter hK').comp
      (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hzero : ∀ n : ℕ,
        (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) (insert a K) (n + 1)) ^
          (1 / ((n : ℝ) + 1)) = 0 := fun n ↦ by
      have h1 := h_ins_le n
      rw [← hM0, zero_mul] at h1
      have h2 := le_antisymm h1 (Polynomial.weightedChebyshevNorm_nonneg _ _ _)
      rw [h2, Real.zero_rpow (by positivity)]
    have htd0 : transfiniteDiameter (insert a K) = 0 := by
      refine tendsto_nhds_unique hlhs ?_
      simp_rw [hzero]
      exact tendsto_const_nhds
    rw [htd0]
    exact transfiniteDiameter_nonneg K
  · have hrhs_ev : ∀ᶠ n : ℕ in atTop,
        (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) (insert a K) (n + 1)) ^
          (1 / ((n : ℝ) + 1)) ≤
          M ^ (1 / ((n : ℝ) + 1)) *
            ((Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))) ^
              ((n : ℝ) / ((n : ℝ) + 1)) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hτ_nn : 0 ≤ Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n :=
        Polynomial.weightedChebyshevNorm_nonneg _ _ _
      have h1 := Real.rpow_le_rpow (Polynomial.weightedChebyshevNorm_nonneg _ _ _) (h_ins_le n)
        (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
      rw [Real.mul_rpow hM_nn hτ_nn] at h1
      refine h1.trans_eq ?_
      congr 1
      rw [← Real.rpow_mul hτ_nn]
      congr 1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have ht_M : Tendsto (fun n : ℕ ↦ M ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
      have hexp : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp hexp
    have ht_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have ht_τ : Tendsto
        (fun n : ℕ ↦
          ((Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))) ^
            ((n : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (transfiniteDiameter K)) := by
      have h := (tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter hK).rpow
        ht_ratio (Or.inr zero_lt_one)
      simpa [Real.rpow_one] using h
    have ht_rhs : Tendsto
        (fun n : ℕ ↦
          M ^ (1 / ((n : ℝ) + 1)) *
            ((Polynomial.weightedChebyshevNorm (fun _ ↦ 1) K n) ^ (1 / (n : ℝ))) ^
              ((n : ℝ) / ((n : ℝ) + 1)))
        atTop (𝓝 (transfiniteDiameter K)) := by
      simpa using ht_M.mul ht_τ
    exact le_of_tendsto_of_tendsto hlhs ht_rhs hrhs_ev

/-- Adding a single point to a compact set `K : Set ℝ` preserves its transfinite diameter. -/
theorem transfiniteDiameter_insert_eq {K : Set ℝ} (hK : IsCompact K) (a : ℝ) :
    transfiniteDiameter (insert a K) = transfiniteDiameter K :=
  le_antisymm (transfiniteDiameter_insert_le hK a)
    (transfiniteDiameter_mono (subset_insert a K) (hK.insert a))

end FeketeChebyshev

/-! ### 5. Concrete Witnesses -/

section ConcreteWitnesses

/-- Any finite subset of `ℝ` has transfinite diameter `0`. -/
theorem transfiniteDiameter_finset (F : Finset ℝ) : transfiniteDiameter (F : Set ℝ) = 0 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
      rw [Finset.coe_insert, transfiniteDiameter_insert_eq s.finite_toSet.isCompact a, ih]

/-- The transfinite diameter of the closed unit interval `[-1, 1]` equals `1 / 2`. -/
theorem transfiniteDiameter_Icc_neg_one_one :
    transfiniteDiameter (Set.Icc (-1 : ℝ) 1) = 1 / 2 := by
  have h1 := tendsto_weightedChebyshevNorm_one_rpow_inv_eq_transfiniteDiameter
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
  have h2 : ∀ᶠ n : ℕ in atTop,
      (Polynomial.weightedChebyshevNorm (fun _ ↦ 1) (Set.Icc (-1 : ℝ) 1) n) ^ (1 / (n : ℝ)) =
        (2 : ℝ) ^ (1 / (n : ℝ) - 1) := by
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    rw [Polynomial.weightedChebyshevNorm_one_Icc_pos hn, ← Real.rpow_intCast (2 : ℝ),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
  have h3 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / (n : ℝ) - 1)) atTop (𝓝 (1 / 2)) := by
    have hexp : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) - 1) atTop (𝓝 (-1)) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sub tendsto_const_nhds
    have hpow := (Real.continuousAt_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hexp
    have hval : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    simpa [Function.comp_def, hval] using hpow
  exact tendsto_nhds_unique (h1.congr' h2) h3

/-- The transfinite diameter (logarithmic capacity) of `[a, b]` equals `(b - a) / 4`. -/
theorem transfiniteDiameter_Icc {a b : ℝ} (hab : a ≤ b) :
    transfiniteDiameter (Set.Icc a b) = (b - a) / 4 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  have himg : (fun x : ℝ ↦ ((b - a) / 2) * x + (a + b) / 2) '' Set.Icc (-1 : ℝ) 1 =
      Set.Icc a b := by
    ext y
    simp only [mem_image, mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      constructor <;> nlinarith [sub_pos.mpr hab_lt]
    · rintro ⟨hy1, hy2⟩
      refine ⟨(2 * y - (a + b)) / (b - a), ?_, ?_⟩
      · have hba : 0 < b - a := sub_pos.mpr hab_lt
        rw [le_div_iff₀ hba, div_le_iff₀ hba]
        constructor <;> linarith
      · have hba : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
        field_simp
        ring
  rw [← himg, transfiniteDiameter_image_affine, transfiniteDiameter_Icc_neg_one_one,
    abs_of_pos (by linarith : 0 < (b - a) / 2)]
  ring

end ConcreteWitnesses

end Real
