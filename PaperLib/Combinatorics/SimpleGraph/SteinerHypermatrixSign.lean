module

public import PaperLib.Combinatorics.SimpleGraph.SteinerHypermatrix
public import PaperLib.LinearAlgebra.Multilinear.Hyperdeterminant
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Hyperdeterminant Sign of Steiner Distance Hypermatrices

This module formalizes the real Steiner hyperdeterminant `SimpleGraph.steinerHyperdet`, the
Cooper–Du hyperdeterminant sign predicate `SimpleGraph.SteinerHypermatrixSignAt` and open conjecture
`SimpleGraph.SteinerHypermatrixSignConjecture.{u}` (Cooper & Du 2024, *Note on the spectra of
Steiner distance hypermatrices*, Electron. J. Combin. 31(3), Paper 3.47), and proves the
unconditional base cases `|V| = 1` and `G = completeGraph (Fin 2)` (`K_2`) under standard Lean
axioms:

1. **Steiner hyperdeterminant and sign conjecture (`SimpleGraph.steinerHyperdet`,
   `SimpleGraph.SteinerHypermatrixSignAt`, `SimpleGraph.SteinerHypermatrixSignConjecture`)**:
   Transporting `(G.steinerHypermatrix k : Hypermatrix k V ℝ)` along `Fintype.equivFin V` defines
   `G.steinerHyperdet k : ℝ`. The predicate `G.SteinerHypermatrixSignAt k` asserts that whenever
   `G.steinerHyperdet k ≠ 0`, `Real.sign (G.steinerHyperdet k) = (-1 : ℝ) ^ (Fintype.card V - 1)`.
   `SteinerHypermatrixSignConjecture.{u}` asserts `T.SteinerHypermatrixSignAt k` for every finite
   tree `T` on `V : Type u` and every `2 ≤ k`.
2. **Unconditional single-vertex base case (`SimpleGraph.steinerHyperdet_of_card_eq_one`,
   `SimpleGraph.steinerHypermatrixSignAt_of_card_eq_one`)**:
   When `Fintype.card V = 1` and `2 ≤ k`, `G.steinerHyperdet k = 0`, so
   `G.SteinerHypermatrixSignAt k` holds vacuously.
3. **Unconditional `K_2` product formula and sign theorem
   (`SimpleGraph.hyperdet_steinerHypermatrix_completeGraph_fin_two_eq_prod`,
   `SimpleGraph.steinerHypermatrixSignAt_completeGraph_fin_two`)**:
   For `K_2 = completeGraph (Fin 2)` and any `2 ≤ k`, setting `r := k - 1` and
   `ζ := Complex.exp (2 * Real.pi * Complex.I / r)`, we prove via univariate Sylvester resultants
   at `r`-th roots of unity that
   `(((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ).hyperdet : ℂ) =`
   `(-1 : ℂ) ^ (r * r) * ∏ j : Fin r, (1 - (ζ ^ (j : ℕ) - 1) ^ r)`.
   Grouping conjugate roots `ζ^j` and `ζ^{r-j}` shows that the real hyperdeterminant is always
   nonpositive, so whenever nonzero its sign is `-1 = (-1 : ℝ) ^ (Fintype.card (Fin 2) - 1)`.

## Main declarations

* `SimpleGraph.steinerHyperdet`, `SimpleGraph.steinerHyperdet_def`: real hyperdeterminant of
  `G.steinerHypermatrix k`.
* `SimpleGraph.SteinerHypermatrixSignAt`, `SimpleGraph.steinerHypermatrixSignAt_iff`:
  per-graph/per-order sign property `G.steinerHyperdet k ≠ 0 → Real.sign ... = (-1)^(|V| - 1)`.
* `SimpleGraph.SteinerHypermatrixSignConjecture`,
  `SimpleGraph.steinerHypermatrixSignConjecture_iff`: universe-polymorphic open conjecture for all
  finite trees `T` and orders `2 ≤ k`.
* `SimpleGraph.steinerHyperdet_of_card_eq_one`,
  `SimpleGraph.steinerHypermatrixSignAt_of_card_eq_one`: unconditional `|V| = 1` verification.
* `SimpleGraph.hyperdet_steinerHypermatrix_completeGraph_fin_two_eq_prod`,
  `SimpleGraph.steinerHypermatrixSignAt_completeGraph_fin_two`: exact root-of-unity product formula
  and unconditional sign verification for `K_2 = completeGraph (Fin 2)`.

## References

* Joshua Cooper, Zhibin Du, *Determinants of Steiner Distance Hypermatrices*, arXiv:2505.10501
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Section 1: Steiner Hyperdeterminant and Cooper–Du Sign Conjecture -/

section Definition

/-- Real hyperdeterminant of the order-`k` Steiner distance hypermatrix of a finite simple graph
`G : SimpleGraph V`, computed in the canonical `Fintype.equivFin V` vertex numbering. -/
noncomputable def steinerHyperdet {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℝ :=
  Hypermatrix.hyperdet fun m : Fin k → Fin (Fintype.card V) ↦
    (G.steinerHypermatrix k : Hypermatrix k V ℝ) ((Fintype.equivFin V).symm ∘ m)

theorem steinerHyperdet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.steinerHyperdet k =
      Hypermatrix.hyperdet fun m : Fin k → Fin (Fintype.card V) ↦
        (G.steinerHypermatrix k : Hypermatrix k V ℝ) ((Fintype.equivFin V).symm ∘ m) := by
  rfl

/-- Sign property at order `k` for a finite simple graph `G`: whenever `G.steinerHyperdet k ≠ 0`,
its real sign equals `(-1 : ℝ) ^ (Fintype.card V - 1)`. -/
def SteinerHypermatrixSignAt {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.steinerHyperdet k ≠ 0 → Real.sign (G.steinerHyperdet k) = (-1 : ℝ) ^ (Fintype.card V - 1)

@[simp]
theorem steinerHypermatrixSignAt_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.SteinerHypermatrixSignAt k ↔
      (G.steinerHyperdet k ≠ 0 →
        Real.sign (G.steinerHyperdet k) = (-1 : ℝ) ^ (Fintype.card V - 1)) := by
  rfl

/-- **Cooper–Du Steiner hyperdeterminant sign conjecture** (Cooper & Du 2024, *Note on the
spectra of Steiner distance hypermatrices*, Electron. J. Combin. 31(3), Paper 3.47): for every
finite tree `T` and every order `k ≥ 2`, whenever the hyperdeterminant of `T.steinerHypermatrix k`
is nonzero, its sign is `(-1) ^ (|V(T)| - 1)`. -/
def SteinerHypermatrixSignConjecture.{u} : Prop :=
  ∀ (V : Type u) [Fintype V] (T : SimpleGraph V), T.IsTree →
    ∀ k : ℕ, 2 ≤ k → T.SteinerHypermatrixSignAt k

@[simp]
theorem steinerHypermatrixSignConjecture_iff.{u} :
    SteinerHypermatrixSignConjecture.{u} ↔
      ∀ (V : Type u) [Fintype V] (T : SimpleGraph V), T.IsTree →
        ∀ k : ℕ, 2 ≤ k → T.SteinerHypermatrixSignAt k := by
  rfl

end Definition

/-! ### Section 2: Unconditional Base Cases `|V| = 1` and `K_2` -/

section BaseCases

/-- For any single-vertex graph (`Fintype.card V = 1`) and `2 ≤ k`, `G.steinerHyperdet k = 0`. -/
theorem steinerHyperdet_of_card_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) {k : ℕ} (hk : 2 ≤ k) :
    G.steinerHyperdet k = 0 := by
  rw [steinerHyperdet_def]
  have hgen : ∀ (n : ℕ) (hn : n = 1) (e : V ≃ Fin n),
      (Hypermatrix.hyperdet fun m : Fin k → Fin n ↦
        (G.steinerHypermatrix k : Hypermatrix k V ℝ) (e.symm ∘ m)) = 0 := by
    rintro _ rfl e
    rw [Hypermatrix.hyperdet_one_dim hk]
    exact steinerHypermatrix_diag_eq_zero G (by omega : 1 ≤ k) (e.symm 0)
  exact hgen (Fintype.card V) hcard (Fintype.equivFin V)

/-- `SteinerHypermatrixSignAt` holds unconditionally whenever `Fintype.card V = 1` and `2 ≤ k`. -/
theorem steinerHypermatrixSignAt_of_card_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 1) {k : ℕ} (hk : 2 ≤ k) :
    G.SteinerHypermatrixSignAt k := fun hne ↦
  absurd (G.steinerHyperdet_of_card_eq_one hcard hk) hne

private lemma prod_roots_of_unity_real_nonneg {r : ℕ} (hr : 1 ≤ r) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ r) :
    0 ≤ (∏ j ∈ Finset.Ico 1 r,
      if 2 * j = r then (1 : ℂ) else (1 - (ζ ^ j - 1) ^ r)).re := by
  let g : ℂ → ℂ := fun z ↦ 1 - (z - 1) ^ r
  have hstar_pow : ∀ j : ℕ, j < r → star (ζ ^ j) = ζ ^ (r - j) := by
    intro j hj
    have hnorm : ‖ζ ^ j‖ = 1 := by
      rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
    have hmul : ζ ^ j * star (ζ ^ j) = 1 := by
      change ζ ^ j * (starRingEnd ℂ) (ζ ^ j) = 1
      rw [Complex.mul_conj', hnorm]
      norm_num
    have hmul2 : ζ ^ j * ζ ^ (r - j) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj), hζ.pow_eq_one]
    exact mul_left_cancel₀ (pow_ne_zero j (hζ.ne_zero (by omega))) (hmul.trans hmul2.symm)
  have hg_star : ∀ z : ℂ, g (star z) = star (g z) := fun z ↦ by
    simp [g]
  let S_low := (Finset.Ico 1 r).filter fun j ↦ 2 * j < r
  let S_high := (Finset.Ico 1 r).filter fun j ↦ r < 2 * j
  let S_mid := (Finset.Ico 1 r).filter fun j ↦ 2 * j = r
  have hpart1 :
      (∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 : ℂ) else g (ζ ^ j)) =
        (∏ j ∈ S_mid, if 2 * j = r then (1 : ℂ) else g (ζ ^ j)) *
          ∏ j ∈ (Finset.Ico 1 r).filter (fun j ↦ ¬ 2 * j = r),
            if 2 * j = r then (1 : ℂ) else g (ζ ^ j) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 r) (fun j ↦ 2 * j = r) _).symm
  have hmid : (∏ j ∈ S_mid, if 2 * j = r then (1 : ℂ) else g (ζ ^ j)) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    exact ite_eq_left (Finset.mem_filter.mp hj).2
  have hrest_eq :
      (∏ j ∈ (Finset.Ico 1 r).filter (fun j ↦ ¬ 2 * j = r),
          if 2 * j = r then (1 : ℂ) else g (ζ ^ j)) =
        (∏ j ∈ S_low, g (ζ ^ j)) * ∏ j ∈ S_high, g (ζ ^ j) := by
    have hsub :
        (Finset.Ico 1 r).filter (fun j ↦ ¬ 2 * j = r) = S_low ∪ S_high := by
      ext j
      simp only [S_low, S_high, Finset.mem_filter, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint S_low S_high := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2
      omega
    rw [hsub, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : ¬ 2 * j = r := by have := (Finset.mem_filter.mp hj).2; omega
      exact ite_eq_right hne
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : ¬ 2 * j = r := by have := (Finset.mem_filter.mp hj).2; omega
      exact ite_eq_right hne
  have hhigh_eq : (∏ j ∈ S_high, g (ζ ^ j)) = ∏ j ∈ S_low, star (g (ζ ^ j)) := by
    refine Finset.prod_bij (fun j _ ↦ r - j) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      rcases Finset.mem_Ico.mp hjI with ⟨hj1, hjr⟩
      simp only [S_low, Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).2
      have h2 : j₂ < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).2
      omega
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjlt⟩
      rcases Finset.mem_Ico.mp hjI with ⟨hj1, hjr⟩
      refine ⟨r - j, ?_, by omega⟩
      simp only [S_high, Finset.mem_filter, Finset.mem_Ico]
      omega
    · intro j hj
      have hjr : j < r := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
      have hrj : r - j < r := by
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
        omega
      rw [← hg_star, hstar_pow (r - j) hrj, Nat.sub_sub_self (le_of_lt hjr)]
  rw [hpart1, hmid, one_mul, hrest_eq, hhigh_eq, ← Finset.prod_mul_distrib]
  have hpair :
      (∏ j ∈ S_low, g (ζ ^ j) * star (g (ζ ^ j))) =
        ((∏ j ∈ S_low, Complex.normSq (g (ζ ^ j)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change g (ζ ^ j) * (starRingEnd ℂ) (g (ζ ^ j)) = _
    rw [Complex.mul_conj]
  rw [hpair, Complex.ofReal_re]
  exact Finset.prod_nonneg fun j _ ↦ Complex.normSq_nonneg _

/-- Exact root-of-unity product formula for the hyperdeterminant of `K_2 = completeGraph (Fin 2)`
at any order `2 ≤ k`, with `r := k - 1` and `ζ := Complex.exp (2 * Real.pi * Complex.I / r)`. -/
theorem hyperdet_steinerHypermatrix_completeGraph_fin_two_eq_prod {k : ℕ} (hk : 2 ≤ k) :
    ((Hypermatrix.hyperdet
      ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) : ℝ) : ℂ) =
      (-1 : ℂ) ^ ((k - 1) * (k - 1)) *
        ∏ j : Fin (k - 1),
          (1 - (Complex.exp (2 * Real.pi * Complex.I / ((k - 1 : ℕ) : ℂ)) ^ (j : ℕ) - 1) ^
            (k - 1)) := by
  let r := k - 1
  have hr : 1 ≤ r := by omega
  have hr0 : r ≠ 0 := by omega
  let A : Hypermatrix k (Fin 2) ℂ :=
    ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℂ)
  have hcast :
      ((Hypermatrix.hyperdet
        ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) : ℝ) : ℂ) =
        A.hyperdet := by
    change Complex.ofRealHom
      (Hypermatrix.hyperdet
        ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ)) = _
    rw [Hypermatrix.map_hyperdet]
    exact congrArg Hypermatrix.hyperdet
      (funext fun m ↦ steinerHypermatrix_map Complex.ofRealHom (completeGraph (Fin 2)) k m)
  rw [hcast, Hypermatrix.hyperdet_fin_two hk]
  let P₀ : Polynomial ℂ := (Polynomial.X + 1) ^ r - Polynomial.X ^ r
  let P₁ : Polynomial ℂ := (Polynomial.X + 1) ^ r - 1
  have heval₂_eq : ∀ (t : ℂ) (p : MvPolynomial (Fin 2) ℂ),
      Polynomial.eval t
          (MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X) p) =
        MvPolynomial.eval ![1, t] p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp =>
      rcases j with ⟨_ | _ | m, hm⟩
      · simp [hp]
      · simp [hp]
      · omega
  have hdehom : ∀ (i : Fin 2) (t : ℂ),
      Polynomial.eval t
          (MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X)
            (A.contractionPoly i)) =
        A.contract ![1, t] i := by
    intro i t
    rw [heval₂_eq, Hypermatrix.eval_contractionPoly]
  have hP₀ :
      MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X)
        (A.contractionPoly 1) = P₀ := by
    refine Polynomial.funext fun t ↦ ?_
    rw [hdehom 1 t, contract_steinerHypermatrix_completeGraph_fin_two (by omega : 1 ≤ k)]
    simp [P₀, r, add_comm]
  have hP₁ :
      MvPolynomial.eval₂ Polynomial.C (fun j : Fin 2 ↦ if j = 0 then 1 else Polynomial.X)
        (A.contractionPoly 0) = P₁ := by
    refine Polynomial.funext fun t ↦ ?_
    rw [hdehom 0 t, contract_steinerHypermatrix_completeGraph_fin_two (by omega : 1 ≤ k)]
    simp [P₁, r, add_comm]
  rw [hP₀, hP₁, Polynomial.resultant_comm P₀ P₁ r r]
  congr 1
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
  have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0
  have hX1_monic : (Polynomial.X + 1 : Polynomial ℂ).Monic := by
    change (Polynomial.X + Polynomial.C (1 : ℂ)).Monic
    exact Polynomial.monic_X_add_C 1
  have hX1_deg : ((Polynomial.X + 1 : Polynomial ℂ) ^ r).natDegree = r := by
    rw [hX1_monic.natDegree_pow]
    have hdegX1 : (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 := by
      change (Polynomial.X + Polynomial.C (1 : ℂ)).natDegree = 1
      exact Polynomial.natDegree_X_add_C 1
    rw [hdegX1, mul_one]
  have hP₁_monic : P₁.Monic := by
    have h1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ r).Monic := hX1_monic.pow r
    have hdeg1 :
        (1 : Polynomial ℂ).degree < ((Polynomial.X + 1 : Polynomial ℂ) ^ r).degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree h1.ne_zero, hX1_deg]
      exact WithBot.coe_lt_coe.mpr hr
    exact h1.sub_of_left hdeg1
  have hP₁_deg : P₁.natDegree = r := by
    have hdeg1 :
        (1 : Polynomial ℂ).natDegree < ((Polynomial.X + 1 : Polynomial ℂ) ^ r).natDegree := by
      rw [hX1_deg, Polynomial.natDegree_one]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, hX1_deg]
  have hP₀_deg : P₀.natDegree ≤ r := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [hX1_deg]
    · exact Polynomial.natDegree_X_pow_le r
  let Q : Polynomial ℂ := ∏ j : Fin r, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ) - 1))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = r := by
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    have hsum :
        (∑ j : Fin r, (Polynomial.X - Polynomial.C (ζ ^ (j : ℕ) - 1)).natDegree) =
          ∑ _j : Fin r, 1 :=
      Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C (ζ ^ (j : ℕ) - 1)
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hQ_dvd : Q ∣ P₁ := by
    refine Finset.prod_dvd_of_coprime (fun j₁ _ j₂ _ hne ↦ ?_) (fun j _ ↦ ?_)
    · refine Polynomial.pairwise_coprime_X_sub_C (fun a b hab ↦ ?_) hne
      have heq : ζ ^ (a : ℕ) = ζ ^ (b : ℕ) := sub_left_inj.mp hab
      have hval := hζ.injOn_pow (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) heq
      exact Fin.ext hval
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [P₁, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, sub_add_cancel]
      rw [← pow_mul, mul_comm (j : ℕ) r, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hP₁Q : P₁ = Q :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hQ_monic hP₁_monic hQ_dvd (by omega)
  have hr_eq : r = Q.natDegree := hQ_deg.symm
  conv_lhs =>
    rw [hP₁Q]
    arg 3
    rw [hr_eq]
  dsimp only [Q]
  rw [Polynomial.resultant_prod_left Finset.univ
    (fun j : Fin r ↦ Polynomial.X - Polynomial.C (ζ ^ (j : ℕ) - 1)) P₀ r
    (by
      rw [Finset.prod_eq_one fun j _ ↦ (Polynomial.monic_X_sub_C _).leadingCoeff]
      exact one_ne_zero)
    hP₀_deg]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hP₀_deg]
  simp only [P₀, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, sub_add_cancel]
  have hpow1 : (ζ ^ (j : ℕ)) ^ r = 1 := by
    rw [← pow_mul, mul_comm (j : ℕ) r, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hpow1]

/-- `SteinerHypermatrixSignAt` holds unconditionally for `K_2 = completeGraph (Fin 2)` and every
order `2 ≤ k`. -/
theorem steinerHypermatrixSignAt_completeGraph_fin_two {k : ℕ} (hk : 2 ≤ k) :
    (completeGraph (Fin 2)).SteinerHypermatrixSignAt k := by
  let d := (completeGraph (Fin 2)).steinerHyperdet k
  change d ≠ 0 → Real.sign d = (-1 : ℝ) ^ (Fintype.card (Fin 2) - 1)
  have hd_eq :
      d = Hypermatrix.hyperdet
        ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) := by
    dsimp [d]
    rw [steinerHyperdet_def]
    have hgen : ∀ (n : ℕ) (hn : n = 2) (e : Fin n ≃ Fin 2),
        (Hypermatrix.hyperdet fun m : Fin k → Fin n ↦
          ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) (e ∘ m)) =
          Hypermatrix.hyperdet
            ((completeGraph (Fin 2)).steinerHypermatrix k : Hypermatrix k (Fin 2) ℝ) := by
      rintro _ rfl e
      congr 1
      ext m
      by_cases hconst : ∃ v : Fin 2, ∀ j : Fin k, m j = v
      · obtain ⟨v, hv⟩ := hconst
        have hmv : m = fun _ ↦ v := funext hv
        have hev : e ∘ m = fun _ ↦ e v := funext fun j ↦ congrArg e (hv j)
        rw [hev, steinerHypermatrix_diag_eq_zero _ (by omega : 1 ≤ k)]
        rw [hmv, steinerHypermatrix_diag_eq_zero _ (by omega : 1 ≤ k)]
      · have hsurj1 : Set.range m = Set.univ := by
          ext x
          simp only [Set.mem_range, Set.mem_univ, iff_true]
          by_contra hx
          apply hconst
          by_cases hx0 : x = 0
          · refine ⟨1, fun j ↦ ?_⟩
            by_cases hmj : m j = 0
            · exfalso
              exact hx ⟨j, hmj.trans hx0.symm⟩
            · exact Fin.ext (by have := (m j).isLt; have := Fin.val_ne_of_ne hmj; omega)
          · have hx1 : x = 1 := Fin.ext (by have := x.isLt; have := Fin.val_ne_of_ne hx0; omega)
            refine ⟨0, fun j ↦ ?_⟩
            by_cases hmj : m j = 0
            · exact hmj
            · exfalso
              have hmj1 : m j = 1 :=
                Fin.ext (by have := (m j).isLt; have := Fin.val_ne_of_ne hmj; omega)
              exact hx ⟨j, hmj1.trans hx1.symm⟩
        have hsurj2 : Set.range (e ∘ m) = Set.univ := by
          rw [Set.range_comp, hsurj1, Set.image_univ, Equiv.range_eq_univ]
        simp [steinerHypermatrix_apply, hsurj1, hsurj2]
    exact hgen (Fintype.card (Fin 2)) (Fintype.card_fin 2) (Fintype.equivFin (Fin 2)).symm
  have hnonpos : d ≤ 0 := by
    have hc := hyperdet_steinerHypermatrix_completeGraph_fin_two_eq_prod hk
    rw [← hd_eq] at hc
    let r := k - 1
    have hr : 1 ≤ r := by omega
    have hr0 : r ≠ 0 := by omega
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr0
    let g : ℂ → ℂ := fun z ↦ 1 - (z - 1) ^ r
    have hprod_split :
        (∏ j : Fin r, g (ζ ^ (j : ℕ))) =
          ∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 - (2 : ℂ) ^ r) else g (ζ ^ j) := by
      have hrange : (∏ j : Fin r, g (ζ ^ (j : ℕ))) = ∏ j ∈ Finset.Ico 1 r, g (ζ ^ j) := by
        rw [← Finset.prod_range (fun j ↦ g (ζ ^ j))]
        obtain ⟨m, hm_r⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hm_add : r = m + 1 := hm_r
        conv_lhs => rw [hm_add, Finset.prod_range_succ']
        have h0 : g (ζ ^ 0) = 1 := by
          simp [g, zero_pow hr0]
        rw [h0, mul_one]
        conv_rhs => rw [hm_add]
        refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_Ico]
          have := Finset.mem_range.mp hj
          omega
        · intro j₁ _ j₂ _ h
          omega
        · intro j hj
          rcases Finset.mem_Ico.mp hj with ⟨hj1, hjm⟩
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _
          rfl
      rw [hrange]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      by_cases h2j : 2 * j = r
      · rw [ite_eq_left h2j]
        have hj_pos : 0 < j := (Finset.mem_Ico.mp hj).1
        have hj_lt : j < r := (Finset.mem_Ico.mp hj).2
        have hsq : (ζ ^ j) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm j 2, h2j, hζ.pow_eq_one]
        have hne1 : ζ ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hj_lt
        have hneg1 : ζ ^ j = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
        have heven : Even r := ⟨j, by omega⟩
        dsimp only [g]
        rw [hneg1, show (-1 - 1 : ℂ) = -(2 : ℂ) by norm_num, heven.neg_pow]
      · rw [ite_eq_right h2j]
    have hprod_factor :
        (∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 - (2 : ℂ) ^ r) else g (ζ ^ j)) =
          (∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 - (2 : ℂ) ^ r) else 1) *
            ∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 : ℂ) else g (ζ ^ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    let mid : ℝ := ∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 - (2 : ℝ) ^ r) else 1
    let tail : ℂ := ∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 : ℂ) else g (ζ ^ j)
    have hmid_real :
        (∏ j ∈ Finset.Ico 1 r, if 2 * j = r then (1 - (2 : ℂ) ^ r) else 1) = (mid : ℂ) := by
      simp only [mid]
      push_cast
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    have h_re : d = (-1 : ℝ) ^ (r * r) * (mid * tail.re) := by
      have hc' : (d : ℂ) = (((-1 : ℝ) ^ (r * r) * mid : ℝ) : ℂ) * tail := by
        rw [hc]
        dsimp only [r, ζ, g]
        rw [hprod_split, hprod_factor, hmid_real, ← mul_assoc]
        push_cast
        rfl
      have hre := congrArg Complex.re hc'
      rw [Complex.ofReal_re, Complex.re_ofReal_mul, mul_assoc] at hre
      exact hre
    have htail : 0 ≤ tail.re := prod_roots_of_unity_real_nonneg hr ζ hζ
    rw [h_re]
    rcases Nat.even_or_odd r with heven | hodd
    · rw [(heven.mul_left r).neg_one_pow, one_mul]
      refine mul_nonpos_of_nonpos_of_nonneg ?_ htail
      dsimp only [mid]
      obtain ⟨m, hm_eq⟩ := heven
      have hm_mem : m ∈ Finset.Ico 1 r := by
        rw [Finset.mem_Ico]
        omega
      rw [← Finset.mul_prod_erase (Finset.Ico 1 r) _ hm_mem]
      have hm_val : (if 2 * m = r then (1 - (2 : ℝ) ^ r) else 1) = 1 - (2 : ℝ) ^ r :=
        ite_eq_left_iff.mpr fun hn ↦ (hn (by omega)).elim
      have herase_val :
          (∏ j ∈ (Finset.Ico 1 r).erase m, if 2 * j = r then (1 - (2 : ℝ) ^ r) else 1) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hne : j ≠ m := (Finset.mem_erase.mp hj).1
        exact ite_eq_right fun h2 ↦ hne (by omega)
      rw [hm_val, herase_val, mul_one]
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      linarith
    · rw [(hodd.mul hodd).neg_one_pow]
      have hmid1 : mid = 1 := by
        refine Finset.prod_eq_one fun j _ ↦ ?_
        exact ite_eq_right fun h2 ↦ absurd ⟨j, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)
      rw [hmid1, one_mul]
      linarith
  intro hd0
  have hneg : d < 0 := lt_of_le_of_ne hnonpos hd0
  rw [Real.sign_of_neg hneg]
  norm_num

end BaseCases

end SimpleGraph
