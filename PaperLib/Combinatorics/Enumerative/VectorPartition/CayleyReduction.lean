module

public import PaperLib.Combinatorics.Enumerative.VectorPartition.VectorPartition

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Cayley Variable-Elimination Reduction for Double Partitions

This module formalizes Cayley's variable-elimination theorem (1860) reducing any coprime,
noncollinear double integer partition count $W(\mathbf{s}, \mathbf{D})$ to an alternating sum of
signed scalar partition counts:
$$W\bigl((W, V),\, \mathbf{D}\bigr) = \sum_{j \in \iota} W(l_j, \mathbf{d}_j),$$
where $l_j = W v_j - V w_j$ and $d_{j,i} = w_i v_j - v_i w_j$ ($i \neq j$), proved unconditionally
via partial fractions in the field of formal Laurent series `HahnSeries ℤ ℂ`.

## Main declarations

- `PaperLib.Combinatorics.doublePartitionCount`: number of nonnegative integer solutions
  `x : ι →₀ ℕ` to $\sum_i x_i w_i = W$ and $\sum_i x_i v_i = V$ for positive integer weights
  $w_i > 0$ and integer second-row coefficients $v_i \in \mathbb{Z}$ (guarded by
  `0 ≤ W ∧ ∀ i, 0 < w i`).
- `PaperLib.Combinatorics.doublePartitionCount_eq_vectorPartitionCount`: identification with
  `PaperLib.Combinatorics.vectorPartitionCount` whenever $v_i \ge 0$.
- `PaperLib.Combinatorics.cayleyTarget`, `PaperLib.Combinatorics.cayleyElimWeights`,
  `PaperLib.Combinatorics.cayleyTerm`: eliminated target $l_j = W v_j - V w_j$, eliminated weight
  family $d_{j,i} = w_i v_j - v_i w_j$, and signed scalar partition term $W(l_j, \mathbf{d}_j)$.
- `PaperLib.Combinatorics.doublePartitionCount_eq_sum_cayleyTerm`: Cayley's reduction identity for
  all `W ≥ 0` and `V : ℤ` under positivity, column coprimality, and pairwise non-collinearity.
- `PaperLib.Combinatorics.vectorPartitionCount_eq_sum_cayleyTerm`: specialization to nonnegative
  2-row generator matrices `c : ι → Fin 2 → ℕ`.
- `PaperLib.Combinatorics.cayleyReduction_fails_neg_W`,
  `PaperLib.Combinatorics.cayleyReduction_fails_not_coprime`,
  `PaperLib.Combinatorics.cayleyReduction_fails_collinear`: hypothesis-sharpness counterexamples
  showing that `0 ≤ W`, column coprimality, and pairwise non-collinearity are each indispensable.

## References

* Boris Y. Rubinstein, *Unbounded knapsack problem and double partitions*, arXiv:2506.23499
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped HahnSeries Polynomial

namespace PaperLib.Combinatorics

section DoublePartitionDefs

variable {ι : Type*} [Fintype ι]

/-- Number of nonnegative integer solutions `x : ι →₀ ℕ` to the double Diophantine system
$\sum_i x_i w_i = W$ and $\sum_i x_i v_i = V$, guarded to `0` when $W < 0$ or any $w_i = 0$. -/
noncomputable def doublePartitionCount (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) : ℕ := by
  classical
  exact if 0 ≤ W ∧ ∀ i, 0 < w i then
    Nat.card {x : ι →₀ ℕ // ∑ i : ι, x i * w i = W.toNat ∧ ∑ i : ι, (x i : ℤ) * v i = V}
  else 0

/-- Definitional unfolding of `PaperLib.Combinatorics.doublePartitionCount`. -/
theorem doublePartitionCount_def (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) :
    doublePartitionCount w v W V = by
      classical
      exact if 0 ≤ W ∧ ∀ i, 0 < w i then
        Nat.card {x : ι →₀ ℕ // ∑ i : ι, x i * w i = W.toNat ∧ ∑ i : ι, (x i : ℤ) * v i = V}
      else 0 := by rfl

/-- Negative first-coordinate target `W < 0` forces `PaperLib.Combinatorics.doublePartitionCount`
to `0`. -/
@[simp, grind =] theorem doublePartitionCount_of_neg (w : ι → ℕ) (v : ι → ℤ) {W : ℤ}
    (hW : W < 0) (V : ℤ) :
    doublePartitionCount w v W V = 0 := by
  classical
  rw [doublePartitionCount_def, ite_eq_right fun h ↦ (not_le_of_gt hW h.1).elim]

/-- Any non-positive weight $w_i = 0$ forces `PaperLib.Combinatorics.doublePartitionCount` to its
default `0`. -/
theorem doublePartitionCount_of_not_pos {w : ι → ℕ} (hw : ¬ ∀ i, 0 < w i) (v : ι → ℤ) (W V : ℤ) :
    doublePartitionCount w v W V = 0 := by
  classical
  rw [doublePartitionCount_def, ite_eq_right fun h ↦ (hw h.2).elim]

/-- Evaluation of `PaperLib.Combinatorics.doublePartitionCount` for `0 ≤ W` and strictly positive
`w`. -/
theorem doublePartitionCount_of_nonneg {w : ι → ℕ} (hw : ∀ i, 0 < w i) (v : ι → ℤ) {W : ℤ}
    (hW : 0 ≤ W) (V : ℤ) :
    doublePartitionCount w v W V =
      Nat.card {x : ι →₀ ℕ // ∑ i : ι, x i * w i = W.toNat ∧ ∑ i : ι, (x i : ℤ) * v i = V} := by
  classical
  rw [doublePartitionCount_def, ite_eq_left ⟨hW, hw⟩]

/-- Evaluation of `PaperLib.Combinatorics.doublePartitionCount` at a natural number target
`(W : ℤ)`. -/
theorem doublePartitionCount_natCast {w : ι → ℕ} (hw : ∀ i, 0 < w i) (v : ι → ℤ) (W : ℕ)
    (V : ℤ) :
    doublePartitionCount w v (W : ℤ) V =
      Nat.card {x : ι →₀ ℕ // ∑ i : ι, x i * w i = W ∧ ∑ i : ι, (x i : ℤ) * v i = V} := by
  simpa using doublePartitionCount_of_nonneg hw v (Int.natCast_nonneg W) V

/-- When the second-row entries `v : ι → ℕ` are nonnegative and `∀ i, 0 < c i 0`,
`PaperLib.Combinatorics.doublePartitionCount` coincides with
`PaperLib.Combinatorics.vectorPartitionCount` for all `(W, V) : ℤ × ℤ`. -/
theorem doublePartitionCount_eq_vectorPartitionCount {c : ι → Fin 2 → ℕ}
    (hw : ∀ i, 0 < c i 0) (W V : ℤ) :
    doublePartitionCount (fun i ↦ c i 0) (fun i ↦ (c i 1 : ℤ)) W V =
      vectorPartitionCount c (![W, V] : Fin 2 → ℤ) := by
  have hc : ∀ i, c i ≠ 0 := fun i hi ↦ (hw i).ne' (congrFun hi 0)
  by_cases hW : 0 ≤ W
  · by_cases hV : 0 ≤ V
    · have hs : ∀ k : Fin 2, 0 ≤ (![W, V] : Fin 2 → ℤ) k := by
        intro k; fin_cases k <;> simp [hW, hV]
      rw [doublePartitionCount_of_nonneg hw _ hW V, vectorPartitionCount_of_nonneg hc hs]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      simp only [Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcast :
          ∑ i : ι, (x i : ℤ) * (c i 1 : ℤ) = ((∑ i : ι, x i * c i 1 : ℕ) : ℤ) := by
        push_cast; rfl
      constructor
      · rintro ⟨h0, h1⟩
        rw [hcast] at h1
        refine ⟨h0, ?_⟩
        omega
      · rintro ⟨h0, h1⟩
        refine ⟨h0, ?_⟩
        rw [hcast]
        omega
    · rw [not_le] at hV
      have hk1 : (![W, V] : Fin 2 → ℤ) 1 < 0 := by simpa using hV
      rw [vectorPartitionCount_of_neg c hk1, doublePartitionCount_of_nonneg hw _ hW V]
      have hempty :
          IsEmpty {x : ι →₀ ℕ //
            ∑ i : ι, x i * c i 0 = W.toNat ∧ ∑ i : ι, (x i : ℤ) * (c i 1 : ℤ) = V} :=
        ⟨fun ⟨x, _, hsum⟩ ↦ by
          have hnonneg : 0 ≤ ∑ i : ι, (x i : ℤ) * (c i 1 : ℤ) :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          omega⟩
      exact Nat.card_of_isEmpty
  · rw [not_le] at hW
    have hk0 : (![W, V] : Fin 2 → ℤ) 0 < 0 := by simpa using hW
    rw [doublePartitionCount_of_neg _ _ hW V, vectorPartitionCount_of_neg c hk0]

/-- Reindexing generators along an equivalence preserves
`PaperLib.Combinatorics.doublePartitionCount`. -/
theorem doublePartitionCount_congr_equiv {ι' : Type*} [Fintype ι'] (e : ι ≃ ι')
    {w : ι → ℕ} {w' : ι' → ℕ} (hw' : ∀ i, w' (e i) = w i)
    {v : ι → ℤ} {v' : ι' → ℤ} (hv' : ∀ i, v' (e i) = v i) (W V : ℤ) :
    doublePartitionCount w v W V = doublePartitionCount w' v' W V := by
  have hw_iff : (∀ i, 0 < w i) ↔ (∀ i', 0 < w' i') :=
    ⟨fun h i' ↦ by
        have hi := hw' (e.symm i')
        rw [e.apply_symm_apply] at hi
        rw [hi]; exact h (e.symm i'),
      fun h i ↦ by rw [← hw' i]; exact h (e i)⟩
  by_cases hW : 0 ≤ W
  · by_cases hw : ∀ i, 0 < w i
    · rw [doublePartitionCount_of_nonneg hw _ hW V,
        doublePartitionCount_of_nonneg (hw_iff.mp hw) _ hW V]
      refine Nat.card_congr
        { toFun := fun ⟨x, hx0, hx1⟩ ↦ ⟨Finsupp.equivMapDomain e x, ?_, ?_⟩
          invFun := fun ⟨y, hy0, hy1⟩ ↦ ⟨Finsupp.equivMapDomain e.symm y, ?_, ?_⟩
          left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
          right_inv := fun ⟨y, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i' ↦ by simp }
      · rw [← hx0]
        refine (Fintype.sum_equiv e (fun i ↦ x i * w i)
          (fun i' ↦ (Finsupp.equivMapDomain e x) i' * w' i') fun i ↦ ?_).symm
        simp [hw' i]
      · rw [← hx1]
        refine (Fintype.sum_equiv e (fun i ↦ (x i : ℤ) * v i)
          (fun i' ↦ ((Finsupp.equivMapDomain e x) i' : ℤ) * v' i') fun i ↦ ?_).symm
        simp [hv' i]
      · rw [← hy0]
        refine Fintype.sum_equiv e (fun i ↦ (Finsupp.equivMapDomain e.symm y) i * w i)
          (fun i' ↦ y i' * w' i') fun i ↦ ?_
        simp [hw' i]
      · rw [← hy1]
        refine Fintype.sum_equiv e (fun i ↦ ((Finsupp.equivMapDomain e.symm y) i : ℤ) * v i)
          (fun i' ↦ (y i' : ℤ) * v' i') fun i ↦ ?_
        simp [hv' i]
    · have hw'n : ¬ ∀ i', 0 < w' i' := mt hw_iff.mpr hw
      rw [doublePartitionCount_of_not_pos hw, doublePartitionCount_of_not_pos hw'n]
  · rw [not_le] at hW
    rw [doublePartitionCount_of_neg _ _ hW, doublePartitionCount_of_neg _ _ hW]

end DoublePartitionDefs

section CayleyDefs

variable {ι : Type*}

/-- Eliminated target $l_j = W v_j - V w_j$ obtained by taking the inner product of
$(W, V)$ with the normal $(v_j, -w_j)$. -/
def cayleyTarget (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) (j : ι) : ℤ :=
  W * v j - V * (w j : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.cayleyTarget`. -/
theorem cayleyTarget_def (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) (j : ι) :
    cayleyTarget w v W V j = W * v j - V * (w j : ℤ) := by rfl

/-- Eliminated scalar partition generator weights $d_{j,i} = w_i v_j - v_i w_j$ ($i \neq j$). -/
def cayleyElimWeights (w : ι → ℕ) (v : ι → ℤ) (j : ι) (i : {i : ι // i ≠ j}) : ℤ :=
  (w i.val : ℤ) * v j - v i.val * (w j : ℤ)

/-- Definitional unfolding of `PaperLib.Combinatorics.cayleyElimWeights`. -/
theorem cayleyElimWeights_def (w : ι → ℕ) (v : ι → ℤ) (j : ι) (i : {i : ι // i ≠ j}) :
    cayleyElimWeights w v j i = (w i.val : ℤ) * v j - v i.val * (w j : ℤ) := by rfl

/-- Non-collinearity of generator columns makes every eliminated weight
`PaperLib.Combinatorics.cayleyElimWeights w v j i` nonzero. -/
theorem cayleyElimWeights_ne_zero_of_noncollinear {w : ι → ℕ} {v : ι → ℤ}
    (hnc : ∀ i j, i ≠ j → (w i : ℤ) * v j ≠ v i * (w j : ℤ)) (j : ι) (i : {i : ι // i ≠ j}) :
    cayleyElimWeights w v j i ≠ 0 := by
  rw [cayleyElimWeights_def]
  exact sub_ne_zero.mpr (hnc i.val j i.property)

/-- The $j$-th Cayley variable-elimination summand $W_j(\mathbf{s}) = W(l_j, \mathbf{d}_j)$. -/
noncomputable def cayleyTerm [Fintype ι] (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) (j : ι) : ℤ := by
  classical
  exact signedScalarPartitionCount (cayleyElimWeights w v j) (cayleyTarget w v W V j)

/-- Definitional unfolding of `PaperLib.Combinatorics.cayleyTerm`. -/
theorem cayleyTerm_def [Fintype ι] (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) (j : ι) :
    cayleyTerm w v W V j = by
      classical
      exact signedScalarPartitionCount (cayleyElimWeights w v j) (cayleyTarget w v W V j) := by rfl

/-- Evaluates `PaperLib.Combinatorics.cayleyTerm` using an explicit `[DecidableEq ι]` instance. -/
theorem cayleyTerm_eq [Fintype ι] [DecidableEq ι] (w : ι → ℕ) (v : ι → ℤ) (W V : ℤ) (j : ι) :
    cayleyTerm w v W V j =
      signedScalarPartitionCount (cayleyElimWeights w v j) (cayleyTarget w v W V j) := by
  rw [cayleyTerm_def]
  congr
  exact Subsingleton.elim _ _

end CayleyDefs

section CayleyProofHelpers

private noncomputable def scaleLaurent (ω : ℂˣ) : ℂ⟦ℤ⟧ →+* ℂ⟦ℤ⟧ where
  toFun f :=
    { coeff := fun k ↦ (ω ^ k : ℂˣ).val * f.coeff k
      isPWO_support' := by
        refine f.isPWO_support.mono fun k hk ↦ ?_
        rw [Function.mem_support] at hk
        rw [HahnSeries.mem_support]
        exact right_ne_zero_of_mul hk }
  map_one' := by
    ext k
    simp only [HahnSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  map_mul' f g := by
    ext k
    change (ω ^ k : ℂˣ).val * (f * g).coeff k = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
    let g_fn : ℂ⟦ℤ⟧ :=
      { coeff := fun n ↦ (ω ^ n : ℂˣ).val * g.coeff n
        isPWO_support' := g.isPWO_support.mono fun n hn ↦ by
          rw [Function.mem_support] at hn
          rw [HahnSeries.mem_support]
          exact right_ne_zero_of_mul hn }
    let f_fn : ℂ⟦ℤ⟧ :=
      { coeff := fun n ↦ (ω ^ n : ℂˣ).val * f.coeff n
        isPWO_support' := f.isPWO_support.mono fun n hn ↦ by
          rw [Function.mem_support] at hn
          rw [HahnSeries.mem_support]
          exact right_ne_zero_of_mul hn }
    have hsf : f_fn.support = f.support := by
      ext n
      simp only [HahnSeries.mem_support, ne_eq, f_fn]
      exact mul_ne_zero_iff_left (Units.ne_zero (ω ^ n))
    have hsg : g_fn.support = g.support := by
      ext n
      simp only [HahnSeries.mem_support, ne_eq, g_fn]
      exact mul_ne_zero_iff_left (Units.ne_zero (ω ^ n))
    have hanti :
        Finset.antidiagonal f.isPWO_support g.isPWO_support k =
          Finset.antidiagonal f_fn.isPWO_support g_fn.isPWO_support k := by
      ext x
      simp [Finset.mem_antidiagonal, hsf, hsg]
    rw [← hanti]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = k := (Finset.mem_antidiagonal.mp hx).2.2
    have hpow : (ω ^ k : ℂˣ).val = (ω ^ x.1 : ℂˣ).val * (ω ^ x.2 : ℂˣ).val := by
      rw [← hadd, zpow_add, Units.val_mul]
    rw [hpow]
    change (ω ^ x.1 : ℂˣ).val * (ω ^ x.2 : ℂˣ).val * (f.coeff x.1 * g.coeff x.2) =
      ((ω ^ x.1 : ℂˣ).val * f.coeff x.1) * ((ω ^ x.2 : ℂˣ).val * g.coeff x.2)
    ring
  map_zero' := by
    ext k
    simp
  map_add' f g := by
    ext k
    simp [mul_add]

private lemma scaleLaurent_coeff (ω : ℂˣ) (f : ℂ⟦ℤ⟧) (k : ℤ) :
    (scaleLaurent ω f).coeff k = (ω ^ k : ℂˣ).val * f.coeff k := rfl

private lemma scaleLaurent_single (ω : ℂˣ) (a : ℤ) (r : ℂ) :
    scaleLaurent ω (HahnSeries.single a r) = HahnSeries.single a ((ω ^ a : ℂˣ).val * r) := by
  ext k
  rw [scaleLaurent_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · subst h; rfl
  · simp

private lemma one_sub_C_mul_X_pow_eq_prod {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (β : ℂ⟦ℤ⟧) (hβ : β ≠ 0) :
    (1 - Polynomial.C (β ^ n) * Polynomial.X ^ n : (ℂ⟦ℤ⟧)[X]) =
      ∏ r : Fin n, (1 - Polynomial.C ((ζ ^ (r : ℕ) : ℂ) • β) * Polynomial.X) := by
  classical
  let LHS : (ℂ⟦ℤ⟧)[X] := 1 - Polynomial.C (β ^ n) * Polynomial.X ^ n
  let RHS : (ℂ⟦ℤ⟧)[X] := ∏ r : Fin n, (1 - Polynomial.C ((ζ ^ (r : ℕ) : ℂ) • β) * Polynomial.X)
  let D : (ℂ⟦ℤ⟧)[X] := LHS - RHS
  by_contra hne
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
  have hdegL : LHS.natDegree ≤ n := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl
  have hdegR : RHS.natDegree ≤ n := by
    have hdeg_lin : ∀ r : Fin n,
        (1 - Polynomial.C ((ζ ^ (r : ℕ) : ℂ) • β) * Polynomial.X).natDegree ≤ 1 := by
      intro r
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [← pow_one Polynomial.X]
      exact Polynomial.natDegree_C_mul_X_pow_le _ 1
    refine (Polynomial.natDegree_prod_le univ _).trans ?_
    exact (Finset.sum_le_sum fun r _ ↦ hdeg_lin r).trans (by simp)
  have hdegD : D.natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans (max_le hdegL hdegR)
  let rt : Option (Fin n) → ℂ⟦ℤ⟧ := fun o ↦
    match o with
    | none => 0
    | some r => ((ζ ^ (r : ℕ) : ℂ) • β)⁻¹
  have hrt_inj : Function.Injective rt := by
    rintro (rfl | r) (rfl | r') h
    · rfl
    · exfalso
      have h0 : (((ζ ^ (r' : ℕ) : ℂ) • β)⁻¹ : ℂ⟦ℤ⟧) ≠ 0 := inv_ne_zero <| by
        rw [← HahnSeries.C_mul_eq_smul]
        exact mul_ne_zero (by simp [hζ.ne_zero hn.ne']) hβ
      exact h0 h.symm
    · exfalso
      have h0 : (((ζ ^ (r : ℕ) : ℂ) • β)⁻¹ : ℂ⟦ℤ⟧) ≠ 0 := inv_ne_zero <| by
        rw [← HahnSeries.C_mul_eq_smul]
        exact mul_ne_zero (by simp [hζ.ne_zero hn.ne']) hβ
      exact h0 h
    · congr 1
      have heq := inv_inj.mp h
      rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul] at heq
      have hc := mul_right_cancel₀ hβ heq
      have hC := congrArg (fun x : ℂ⟦ℤ⟧ ↦ x.coeff 0) hc
      simp only [HahnSeries.C_apply, HahnSeries.coeff_single_same] at hC
      exact Fin.ext (hζ.pow_inj r.isLt r'.isLt hC)
  have hrt_root : ∀ o : Option (Fin n), D.IsRoot (rt o) := by
    rintro (rfl | r)
    · rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow hn.ne', mul_zero, sub_zero]
      dsimp only [RHS, rt]
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero,
        Finset.prod_const_one, sub_self]
    · have hα_ne : ((ζ ^ (r : ℕ) : ℂ) • β) ≠ 0 := by
        rw [← HahnSeries.C_mul_eq_smul]
        exact mul_ne_zero (by simp [hζ.ne_zero hn.ne']) hβ
      have hL : LHS.eval (rt (some r)) = 0 := by
        simp only [LHS, rt, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [inv_pow, ← HahnSeries.C_mul_eq_smul, mul_pow, ← map_pow, ← pow_mul, mul_comm (r : ℕ) n,
          pow_mul, hζ.pow_eq_one, one_pow, map_one, one_mul, mul_inv_cancel₀ (pow_ne_zero n hβ),
          sub_self]
      have hR : RHS.eval (rt (some r)) = 0 := by
        simp only [RHS, rt, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (mem_univ r) ?_
        simp [mul_inv_cancel₀ hα_ne]
      rw [Polynomial.IsRoot, Polynomial.eval_sub, hL, hR, sub_self]
  let S : Finset ℂ⟦ℤ⟧ := univ.image rt
  have hS_sub : S ⊆ D.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨o, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hrt_root o))
  have hcard1 : n + 1 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hrt_inj, Finset.card_univ, Fintype.card_option,
      Fintype.card_fin]
  have hcard2 : S.card ≤ D.natDegree :=
    (Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D))
  omega

private lemma partial_fraction_poly_eq_one {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (α : P → ℂ⟦ℤ⟧) (hα_ne : ∀ p, α p ≠ 0) (hα_inj : Function.Injective α) :
    ∑ p : P,
        Polynomial.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
          ∏ q ∈ univ.erase p, (1 - Polynomial.C (α q) * Polynomial.X) = 1 := by
  classical
  let F : (ℂ⟦ℤ⟧)[X] := ∑ p : P,
    Polynomial.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
      ∏ q ∈ univ.erase p, (1 - Polynomial.C (α q) * Polynomial.X)
  by_contra hne
  have hD_ne : F - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hdegF : F.natDegree ≤ Fintype.card P - 1 := by
    have hdeg_lin : ∀ q : P, (1 - Polynomial.C (α q) * Polynomial.X).natDegree ≤ 1 := by
      intro q
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [← pow_one Polynomial.X]
      exact Polynomial.natDegree_C_mul_X_pow_le _ 1
    refine Polynomial.natDegree_sum_le_of_forall_le univ _ fun p _ ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hsum : ∑ q ∈ univ.erase p, (1 - Polynomial.C (α q) * Polynomial.X).natDegree ≤
        #(univ.erase p) :=
      (Finset.sum_le_sum fun q _ ↦ hdeg_lin q).trans (by simp)
    simpa [Finset.card_erase_of_mem (mem_univ p), Finset.card_univ] using hsum
  have hdegD : (F - 1).natDegree ≤ Fintype.card P - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hdegF (by simp))
  have hrt_inj : Function.Injective (fun p : P ↦ (α p)⁻¹) := fun a b h ↦
    hα_inj (inv_inj.mp h)
  have hrt_root : ∀ p₀ : P, (F - 1).IsRoot ((α p₀)⁻¹) := by
    intro p₀
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero]
    dsimp only [F]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
    rw [Finset.sum_eq_single p₀]
    · have hprod_ne : ∏ q ∈ univ.erase p₀, (1 - α q * (α p₀)⁻¹) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
        have hqp : q ≠ p₀ := (Finset.mem_erase.mp hq).1
        intro h0
        have heq : α q * (α p₀)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        exact hqp (hα_inj (eq_of_mul_inv_eq_one heq))
      exact inv_mul_cancel₀ hprod_ne
    · intro p _ hpp₀
      have hp₀_mem : p₀ ∈ univ.erase p := Finset.mem_erase.mpr ⟨hpp₀.symm, mem_univ _⟩
      have hzero : ∏ q ∈ univ.erase p, (1 - α q * (α p₀)⁻¹) = 0 :=
        Finset.prod_eq_zero hp₀_mem (by rw [mul_inv_cancel₀ (hα_ne p₀), sub_self])
      rw [hzero, mul_zero]
    · intro hmem; exact absurd (mem_univ p₀) hmem
  let S : Finset ℂ⟦ℤ⟧ := univ.image (fun p : P ↦ (α p)⁻¹)
  have hS_sub : S ⊆ (F - 1).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p₀, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hD_ne).mpr (hrt_root p₀))
  have hcard1 : Fintype.card P ≤ S.card := by
    rw [Finset.card_image_of_injective _ hrt_inj, Finset.card_univ]
  have hcard2 : S.card ≤ (F - 1).natDegree :=
    (Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (F - 1)))
  have hpos : 0 < Fintype.card P := Fintype.card_pos
  omega

private lemma one_sub_C_mul_X_mul_rescale_mk_one (a : ℂ⟦ℤ⟧) :
    (1 - PowerSeries.C a * PowerSeries.X) *
      PowerSeries.rescale a (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_mul]
  | succ k =>
    have hmul : (PowerSeries.C a * PowerSeries.X *
        PowerSeries.rescale a (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)).coeff (k + 1) =
        a ^ (k + 1) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, ← pow_one PowerSeries.X,
        PowerSeries.coeff_X_pow_mul' _ 1 (k + 1), ite_eq_left (by omega : 1 ≤ k + 1),
        Nat.add_sub_cancel, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
      simp [pow_succ']
    have hrhs : (PowerSeries.rescale a (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)).coeff (k + 1) =
        a ^ (k + 1) := by
      simp [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
    rw [hmul, hrhs, sub_self, ite_eq_right (Nat.succ_ne_zero k)]

private lemma expand_rescale_mk_one_eq_prod {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (β : ℂ⟦ℤ⟧) (hβ : β ≠ 0) :
    PowerSeries.expand n hn.ne'
        (PowerSeries.rescale (β ^ n) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)) =
      ∏ r : Fin n, PowerSeries.rescale ((ζ ^ (r : ℕ) : ℂ) • β)
        (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
  let U : PowerSeries ℂ⟦ℤ⟧ := 1 - PowerSeries.C (β ^ n) * PowerSeries.X ^ n
  have hU_unit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [U, hn.ne']
  refine hU_unit.mul_left_cancel ?_
  have hLHS : U * PowerSeries.expand n hn.ne'
      (PowerSeries.rescale (β ^ n) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)) = 1 := by
    have h1 : U = PowerSeries.expand n hn.ne' (1 - PowerSeries.C (β ^ n) * PowerSeries.X) := by
      simp only [U, map_sub, map_one, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]
    rw [h1, ← map_mul, one_sub_C_mul_X_mul_rescale_mk_one, map_one]
  have hU_poly : U = ∏ r : Fin n,
      (1 - PowerSeries.C ((ζ ^ (r : ℕ) : ℂ) • β) * PowerSeries.X) := by
    have hp := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ⟦ℤ⟧))
      (one_sub_C_mul_X_pow_eq_prod hn hζ β hβ)
    simp only [map_sub, map_one, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, map_prod] at hp
    simpa [U] using hp
  have hRHS : U * ∏ r : Fin n, PowerSeries.rescale ((ζ ^ (r : ℕ) : ℂ) • β)
      (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) = 1 := by
    rw [hU_poly, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ ↦ one_sub_C_mul_X_mul_rescale_mk_one _
  exact hLHS.trans hRHS.symm

private lemma prod_erase_one_sub_primitive_root {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (r : Fin n) :
    ∏ r' ∈ univ.erase r, (1 - ζ ^ (r' : ℕ) * (ζ ^ (r : ℕ))⁻¹) = (n : ℂ) := by
  set n' := n - 1
  have hn_eq : n = n' + 1 := (Nat.sub_add_cancel hn).symm
  have hprim' : IsPrimitiveRoot ζ (n' + 1) := hn_eq ▸ hζ
  have hprod_order := IsPrimitiveRoot.prod_one_sub_pow_eq_order hprim'
  have mod_ne_zero : ∀ a b : ℕ, a < n' + 1 → b < n' + 1 → a ≠ b →
      (a + (n' + 1) - b) % (n' + 1) ≠ 0 := by
    intro a b ha hb hab h0
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
    have hpos : 0 < a + (n' + 1) - b := by omega
    have hlt : a + (n' + 1) - b < 2 * (n' + 1) := by omega
    rcases Nat.lt_trichotomy q 1 with hq0 | rfl | hq2
    · have : q = 0 := by omega
      subst this; omega
    · omega
    · have h2 : 2 * (n' + 1) ≤ (n' + 1) * q := by nlinarith
      omega
  have hshift :
      ∏ r' ∈ univ.erase r, (1 - ζ ^ (r' : ℕ) * (ζ ^ (r : ℕ))⁻¹) =
        ∏ k ∈ range n', (1 - ζ ^ (k + 1)) := by
    refine Finset.prod_bij (fun r' _ ↦ ((r' : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1) - 1)
      (fun r' hr' ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun k hk ↦ ?_) (fun r' hr' ↦ ?_)
    · have hne : (r' : ℕ) ≠ (r : ℕ) := fun h ↦ (Finset.mem_erase.mp hr').1 (Fin.ext h)
      have hmod_ne := mod_ne_zero r' r (hn_eq ▸ r'.isLt) (hn_eq ▸ r.isLt) hne
      have hlt : ((r' : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1) < n' + 1 :=
        Nat.mod_lt _ (Nat.zero_lt_succ n')
      rw [Finset.mem_range]; omega
    · have ha_ne : (a : ℕ) ≠ (r : ℕ) := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      have hb_ne : (b : ℕ) ≠ (r : ℕ) := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
      have hrlt : (r : ℕ) < n' + 1 := hn_eq ▸ r.isLt
      have halt : (a : ℕ) < n' + 1 := hn_eq ▸ a.isLt
      have hblt : (b : ℕ) < n' + 1 := hn_eq ▸ b.isLt
      have ha_pos := Nat.pos_of_ne_zero (mod_ne_zero a r halt hrlt ha_ne)
      have hb_pos := Nat.pos_of_ne_zero (mod_ne_zero b r hblt hrlt hb_ne)
      have hmod_eq : ((a : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1) =
          ((b : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1) := by omega
      have h1 : ((a : ℕ) + (n' + 1) - (r : ℕ)) + (r : ℕ) ≡
          ((b : ℕ) + (n' + 1) - (r : ℕ)) + (r : ℕ) [MOD (n' + 1)] :=
        Nat.ModEq.add_right _ hmod_eq
      have ha_eq : (a : ℕ) + (n' + 1) - (r : ℕ) + (r : ℕ) = a + (n' + 1) := by omega
      have hb_eq : (b : ℕ) + (n' + 1) - (r : ℕ) + (r : ℕ) = b + (n' + 1) := by omega
      rw [ha_eq, hb_eq] at h1
      have h2 : (a : ℕ) % (n' + 1) = (b : ℕ) % (n' + 1) := by
        simpa [Nat.ModEq, Nat.add_mod_right] using h1
      rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at h2
      exact Fin.ext h2
    · rw [Finset.mem_range] at hk
      refine ⟨⟨((r : ℕ) + k + 1) % n, Nat.mod_lt _ hn⟩,
        mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, ?_⟩
      · have hval : ((r : ℕ) + k + 1) % n = (r : ℕ) := congrArg Fin.val h
        have hrlt : (r : ℕ) < n := r.isLt
        rcases lt_or_ge ((r : ℕ) + k + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · have hsub : ((r : ℕ) + k + 1) % n = (r : ℕ) + k + 1 - n := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hrlt : (r : ℕ) < n' + 1 := hn_eq ▸ r.isLt
        have h1 : ((((r : ℕ) + k + 1) % n : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1) = k + 1 := by
          rcases lt_or_ge ((r : ℕ) + k + 1) n with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt,
              show (r : ℕ) + k + 1 + (n' + 1) - (r : ℕ) = k + 1 + (n' + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsub : ((r : ℕ) + k + 1) % n = (r : ℕ) + k + 1 - (n' + 1) := by
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hsub, show (r : ℕ) + k + 1 - (n' + 1) + (n' + 1) - (r : ℕ) = k + 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
        rw [h1, Nat.add_sub_cancel]
    · have hrlt : (r : ℕ) < n' + 1 := hn_eq ▸ r.isLt
      have hne : (r' : ℕ) ≠ (r : ℕ) := fun h ↦ (Finset.mem_erase.mp hr').1 (Fin.ext h)
      have hr'lt : (r' : ℕ) < n' + 1 := hn_eq ▸ r'.isLt
      have hmod_ne := mod_ne_zero r' r hr'lt hrlt hne
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hmod_ne)]
      congr 1
      set q := ((r' : ℕ) + (n' + 1) - (r : ℕ)) / (n' + 1)
      set rem := ((r' : ℕ) + (n' + 1) - (r : ℕ)) % (n' + 1)
      have hdiv := Nat.div_add_mod ((r' : ℕ) + (n' + 1) - (r : ℕ)) (n' + 1)
      have hpow_rem : ζ ^ (rem + (r : ℕ)) = ζ ^ (r' : ℕ) := by
        have hsum : rem + (r : ℕ) + (n' + 1) * q = (r' : ℕ) + (n' + 1) := by
          have h1 : (n' + 1) * q + rem = (r' : ℕ) + (n' + 1) - (r : ℕ) := hdiv
          omega
        calc ζ ^ (rem + (r : ℕ))
            = ζ ^ (rem + (r : ℕ)) * (ζ ^ (n' + 1)) ^ q := by
              rw [hprim'.pow_eq_one, one_pow, mul_one]
          _ = ζ ^ (rem + (r : ℕ) + (n' + 1) * q) := by rw [← pow_mul, ← pow_add]
          _ = ζ ^ ((r' : ℕ) + (n' + 1)) := by rw [hsum]
          _ = ζ ^ (r' : ℕ) := by rw [pow_add, hprim'.pow_eq_one, mul_one]
      rw [← hpow_rem, pow_add, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (hprim'.ne_zero (Nat.succ_ne_zero n'))), mul_one]
  rw [hshift, hprod_order, hn_eq]
  push_cast; rfl

private lemma prod_expand_rescale_coeff_coeff {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℤ) (M : ℕ) (hM : 0 < M) (W : ℕ) (V : ℤ) :
    ((∏ i : ι, PowerSeries.expand (w i) (hw i).ne'
        (PowerSeries.rescale (HahnSeries.single (-v i * M : ℤ) (1 : ℂ))
          (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))).coeff W).coeff (-V * M) =
      (doublePartitionCount w v W V : ℂ) := by
  classical
  let f : ι → PowerSeries ℂ⟦ℤ⟧ := fun i ↦ PowerSeries.expand (w i) (hw i).ne'
    (PowerSeries.rescale (HahnSeries.single (-v i * M : ℤ) (1 : ℂ))
      (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))
  have hf_coeff : ∀ (i : ι) (m : ℕ), (f i).coeff m =
      if w i ∣ m then HahnSeries.single (-(m / w i : ℕ) * (v i * M) : ℤ) (1 : ℂ) else 0 := by
    intro i m
    dsimp only [f]
    rw [PowerSeries.coeff_expand (w i) (hw i).ne']
    split_ifs with hdvd
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one,
        HahnSeries.single_pow, one_pow, nsmul_eq_mul]
      congr 2
      ring
    · rfl
  rw [PowerSeries.coeff_prod, HahnSeries.coeff_sum]
  have hterm : ∀ l : ι →₀ ℕ,
      (∏ i : ι, (f i).coeff (l i)).coeff (-V * M) =
        if (∀ i, w i ∣ l i) ∧ ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V then (1 : ℂ) else 0 := by
    intro l
    by_cases hdvd : ∀ i, w i ∣ l i
    · have hprod : ∏ i : ι, (f i).coeff (l i) =
          HahnSeries.single (-M * ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i) (1 : ℂ) := by
        have hfac : ∀ i : ι, (f i).coeff (l i) =
            HahnSeries.single (-((l i / w i : ℕ) : ℤ) * (v i * M)) (1 : ℂ) := fun i ↦ by
          rw [hf_coeff i (l i), ite_eq_left (hdvd i)]
        simp_rw [hfac]
        have hsingle_prod : ∀ S : Finset ι,
            ∏ i ∈ S, HahnSeries.single (-((l i / w i : ℕ) : ℤ) * (v i * M)) (1 : ℂ) =
              HahnSeries.single (-M * ∑ i ∈ S, ((l i / w i : ℕ) : ℤ) * v i) (1 : ℂ) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.prod_insert ha, ih, HahnSeries.single_mul_single, Finset.sum_insert ha,
              mul_one]
            congr 2
            ring
        exact hsingle_prod univ
      rw [hprod, HahnSeries.coeff_single]
      have hexp : (-M * ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = -V * M) ↔
          ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V := by
        constructor <;> intro h
        · have h1 : (M : ℤ) * ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = (M : ℤ) * V := by linarith
          exact Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hM.ne') h1
        · rw [h]; ring
      have hcomm : (-V * M = -M * ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i) ↔
          ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V := eq_comm.trans hexp
      by_cases hV : ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V
      · rw [ite_eq_left (hcomm.mpr hV), ite_eq_left ⟨hdvd, hV⟩]
      · rw [ite_eq_right (mt hcomm.mp hV), ite_eq_right (fun h ↦ hV h.2)]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hdvd
      have h0 : ∏ i : ι, (f i).coeff (l i) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by rw [hf_coeff i₀ (l i₀), ite_eq_right hi₀])
      rw [h0, HahnSeries.coeff_zero, ite_eq_right (fun h ↦ hi₀ (h.1 i₀))]
  have hsum_congr :
      ∑ l ∈ univ.finsuppAntidiag W, (∏ i : ι, (f i).coeff (l i)).coeff (-V * M) =
        ∑ l ∈ univ.finsuppAntidiag W,
          if (∀ i, w i ∣ l i) ∧ ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun l _ ↦ hterm l
  rw [hsum_congr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Nat.card_eq_finsetCard, doublePartitionCount_natCast hw v W V]
  congr 1
  let S_sol := {x : ι →₀ ℕ // ∑ i : ι, x i * w i = W ∧ ∑ i : ι, (x i : ℤ) * v i = V}
  let S_anti := {l : ι →₀ ℕ //
    l ∈ univ.finsuppAntidiag W ∧ (∀ i, w i ∣ l i) ∧ ∑ i : ι, ((l i / w i : ℕ) : ℤ) * v i = V}
  have hbij : S_anti ≃ S_sol :=
    { toFun := fun ⟨l, hl1, hl2, hl3⟩ ↦
        ⟨Finsupp.onFinset univ (fun i ↦ l i / w i) (fun _ _ ↦ mem_univ _), by
          simp only [Finsupp.onFinset_apply]
          have hsum := (Finset.mem_finsuppAntidiag.mp hl1).1
          rw [← hsum]
          exact Finset.sum_congr rfl fun i _ ↦ Nat.div_mul_cancel (hl2 i), by
          simpa using hl3⟩
      invFun := fun ⟨x, hx1, hx2⟩ ↦
        ⟨Finsupp.onFinset univ (fun i ↦ x i * w i) (fun _ _ ↦ mem_univ _), by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨hx1, fun _ _ ↦ mem_univ _⟩, fun i ↦ by simp, by
          simp only [Finsupp.onFinset_apply]
          refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hx2
          rw [Nat.mul_div_cancel _ (hw i)]⟩
      left_inv := fun ⟨l, hl1, hl2, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply]
        exact Nat.div_mul_cancel (hl2 i)
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
        simp only [Finsupp.onFinset_apply]
        exact Nat.mul_div_cancel _ (hw i) }
  exact Nat.card_congr
    { toFun := fun ⟨l, hl⟩ ↦
        ⟨l, (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
      invFun := fun ⟨l, h1, h2⟩ ↦ ⟨l, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl } |>.trans (Nat.card_congr hbij)

private lemma prod_erase_sigma {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℕ}
    {M : Type*} [CommMonoid M] (g : (Σ j : ι, Fin (w j)) → M) (j : ι) (r : Fin (w j)) :
    ∏ q ∈ univ.erase ⟨j, r⟩, g q =
      (∏ r' ∈ univ.erase r, g ⟨j, r'⟩) * ∏ i : {i : ι // i ≠ j}, ∏ s : Fin
          (w i.val), g ⟨i.val, s⟩ := by
  let e1 : Fin (w j) ↪ Σ k : ι, Fin (w k) :=
    { toFun := fun r' ↦ ⟨j, r'⟩
      inj' := fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2 }
  let S_other : Finset (Σ k : ι, Fin (w k)) :=
    (univ.erase j).sigma fun i : ι ↦ (univ : Finset (Fin (w i)))
  have hdisj : Disjoint ((univ.erase r).map e1) S_other := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_map.mp hq1 with ⟨_, _, rfl⟩
    simp only [S_other, mem_sigma, mem_erase, mem_univ, and_true] at hq2
    exact hq2 rfl
  have huniv_eq :
      univ.erase (⟨j, r⟩ : Σ k : ι, Fin (w k)) = ((univ.erase r).map e1) ∪ S_other := by
    ext ⟨k, s⟩
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_map, S_other, mem_sigma, e1]
    by_cases hk : k = j
    · subst hk
      constructor
      · intro hne
        left
        refine ⟨s, fun hs ↦ hne (by subst hs; rfl), rfl⟩
      · rintro (⟨r', hr', heq⟩ | hneq)
        · have hs : r' = s := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          subst hs
          intro heq'; exact hr' (eq_of_heq (Sigma.mk.inj_iff.mp heq').2)
        · exact absurd rfl hneq
    · constructor
      · intro _; exact Or.inr hk
      · intro _ heq; exact hk (congrArg Sigma.fst heq)
  rw [huniv_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_sigma]
  congr 1
  exact Finset.prod_subtype (univ.erase j) (p := fun i ↦ i ≠ j)
    (fun i ↦ by simp) (fun i ↦ ∏ s : Fin (w i), g ⟨i, s⟩)

end CayleyProofHelpers

section CayleyTheorem

variable {ι : Type*} [Fintype ι]

/-- **Cayley's double-partition reduction theorem**: for any nonempty finite index set `ι`,
positive weights `w : ι → ℕ`, integer second-row entries `v : ι → ℤ` satisfying column
coprimality `Nat.Coprime (w i) (v i).natAbs` and pairwise non-collinearity
`w_i v_j ≠ v_i w_j` ($i \neq j$), and any `W ≥ 0` and `V : ℤ`,
$$W\bigl((W, V),\, \mathbf{D}\bigr) = \sum_{j \in \iota} W(W v_j - V w_j,\, \mathbf{d}_j)$$
where $d_{j,i} = w_i v_j - v_i w_j$ ($i \neq j$). -/
theorem doublePartitionCount_eq_sum_cayleyTerm [Nonempty ι] {w : ι → ℕ} (hw : ∀ i, 0 < w i)
    {v : ι → ℤ} (hcop : ∀ i, Nat.Coprime (w i) (v i).natAbs)
    (hnc : ∀ i j, i ≠ j → (w i : ℤ) * v j ≠ v i * (w j : ℤ))
    {W : ℤ} (hW : 0 ≤ W) (V : ℤ) :
    (doublePartitionCount w v W V : ℤ) = ∑ j : ι, cayleyTerm w v W V j := by
  classical
  set Wn : ℕ := W.toNat
  have hWn : (Wn : ℤ) = W := Int.toNat_of_nonneg hW
  suffices hC : (doublePartitionCount w v (Wn : ℤ) V : ℂ) =
      ∑ j : ι, (cayleyTerm w v (Wn : ℤ) V j : ℂ) by
    have hZ : (doublePartitionCount w v (Wn : ℤ) V : ℤ) = ∑ j : ι, cayleyTerm w v (Wn : ℤ) V j := by
      exact_mod_cast hC
    simpa [hWn] using hZ
  let M : ℕ := ∏ i : ι, w i
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hw i
  let M_minor : ι → ℕ := fun j ↦ ∏ i ∈ univ.erase j, w i
  have hM_eq : ∀ j : ι, w j * M_minor j = M := fun j ↦
    Finset.mul_prod_erase univ w (mem_univ j)
  let ζ : ι → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I / (w j : ℂ))
  have hζ_prim : ∀ j : ι, IsPrimitiveRoot (ζ j) (w j) := fun j ↦
    Complex.isPrimitiveRoot_exp (w j) (hw j).ne'
  let P := Σ j : ι, Fin (w j)
  let α : P → ℂ⟦ℤ⟧ := fun p ↦
    (ζ p.1 ^ (p.2 : ℕ) : ℂ) • HahnSeries.single (-v p.1 * M_minor p.1 : ℤ) (1 : ℂ)
  have hα_ne : ∀ p : P, α p ≠ 0 := fun ⟨j, r⟩ ↦ by
    dsimp only [α]
    rw [← HahnSeries.C_mul_eq_smul]
    exact mul_ne_zero (by simp [(hζ_prim j).ne_zero (hw j).ne'])
      (HahnSeries.single_ne_zero one_ne_zero)
  have hα_inj : Function.Injective α := by
    rintro ⟨j, r⟩ ⟨j', r'⟩ heq
    have hc1 := congrArg (fun x : ℂ⟦ℤ⟧ ↦ x.coeff (-v j * M_minor j)) heq
    have hcoeff_l : (α ⟨j, r⟩).coeff (-v j * M_minor j) = ζ j ^ (r : ℕ) := by
      simp [α]
    have hneq_0 : (α ⟨j', r'⟩).coeff (-v j * M_minor j) ≠ 0 := by
      rw [← hc1, hcoeff_l]
      exact pow_ne_zero _ ((hζ_prim j).ne_zero (hw j).ne')
    have hexp_eq : -v j * M_minor j = -v j' * M_minor j' := by
      by_contra hne
      apply hneq_0
      simp only [α, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul]
      rw [ite_eq_right hne, mul_zero]
    have hj_eq : j = j' := by
      by_contra hne
      have hmul : (-v j * M_minor j) * (w j * w j') = (-v j' * M_minor j') * (w j * w j') := by
        rw [hexp_eq]
      have hcancel : (-v j * w j' : ℤ) * (M : ℤ) = (-v j' * w j : ℤ) * (M : ℤ) := by
        calc (-v j * w j' : ℤ) * (M : ℤ)
            = (-v j * (M_minor j : ℤ)) * ((w j : ℤ) * (w j' : ℤ)) := by
              rw [← hM_eq j]; push_cast; ring
          _ = (-v j' * (M_minor j' : ℤ)) * ((w j : ℤ) * (w j' : ℤ)) := by
              exact_mod_cast hmul
          _ = (-v j' * w j : ℤ) * (M : ℤ) := by
              rw [← hM_eq j']; push_cast; ring
      have heq_nc := Int.eq_of_mul_eq_mul_right (Int.natCast_ne_zero.mpr hM_pos.ne') hcancel
      exact hnc j' j (Ne.symm hne) (by linarith)
    subst hj_eq
    have hpow : ζ j ^ (r : ℕ) = ζ j ^ (r' : ℕ) := by
      have hc' := congrArg (fun x : ℂ⟦ℤ⟧ ↦ x.coeff (-v j * M_minor j)) heq
      simpa [α] using hc'
    congr 1
    exact Fin.ext ((hζ_prim j).pow_inj r.isLt r'.isLt hpow)
  have hpf_ps :
      ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) =
        ∑ p : P,
          PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
            PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
    have : Nonempty P := ⟨Classical.arbitrary ι, ⟨0, hw _⟩⟩
    have hpf := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ⟦ℤ⟧))
      (partial_fraction_poly_eq_one α hα_ne hα_inj)
    have h1 : (1 : PowerSeries ℂ⟦ℤ⟧) *
        ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) =
        ∑ p : P,
          PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
            PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
      have hpf' : (1 : PowerSeries ℂ⟦ℤ⟧) = ∑ p : P,
          PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
            ∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X) := by
        simpa [map_sum, map_mul, map_prod, map_sub, map_one,
          Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using
          hpf.symm
      calc (1 : PowerSeries ℂ⟦ℤ⟧) *
            ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)
          = (∑ p : P, PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
              ∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X)) *
              ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
            rw [← hpf']
        _ = ∑ p : P, PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
              ((∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X)) *
                ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p : P, PowerSeries.C ((∏ q ∈ univ.erase p, (1 - α q * (α p)⁻¹))⁻¹) *
              PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            congr 1
            rw [← Finset.mul_prod_erase univ
              (fun q ↦ PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))
              (mem_univ p)]
            have hcancel :
                (∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X)) *
                  ∏ q ∈ univ.erase p,
                    PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) = 1 := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_eq_one fun q _ ↦ one_sub_C_mul_X_mul_rescale_mk_one _
            calc (∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X)) *
                  (PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) *
                    ∏ q ∈ univ.erase p,
                      PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))
                = PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) *
                    ((∏ q ∈ univ.erase p, (1 - PowerSeries.C (α q) * PowerSeries.X)) *
                      ∏ q ∈ univ.erase p,
                        PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)) := by
                  ring
              _ = PowerSeries.rescale (α p) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
                  rw [hcancel, mul_one]
    simpa [one_mul] using h1
  have hLHS_ps :
      ∏ i : ι, PowerSeries.expand (w i) (hw i).ne'
          (PowerSeries.rescale (HahnSeries.single (-v i * M : ℤ) (1 : ℂ))
            (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧)) =
        ∏ q : P, PowerSeries.rescale (α q) (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧) := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    let βj : ℂ⟦ℤ⟧ := HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ)
    have hβj_ne : βj ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hβj_pow : βj ^ w j = HahnSeries.single (-v j * M : ℤ) (1 : ℂ) := by
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← hM_eq j]
      congr 2
      push_cast; ring
    rw [← hβj_pow]
    exact expand_rescale_mk_one_eq_prod (hw j) (hζ_prim j) βj hβj_ne
  have hcoeff_W :
      ((∏ i : ι, PowerSeries.expand (w i) (hw i).ne'
          (PowerSeries.rescale (HahnSeries.single (-v i * M : ℤ) (1 : ℂ))
            (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))).coeff Wn) =
        ∑ j : ι, ∑ r : Fin (w j),
          ((∏ q ∈ univ.erase (⟨j, r⟩ : P), (1 - α q * (α ⟨j, r⟩)⁻¹))⁻¹) *
            (α ⟨j, r⟩) ^ Wn := by
    rw [hLHS_ps, hpf_ps, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply,
      mul_one]
  have hRHS_j : ∀ j : ι,
      (∑ r : Fin (w j),
          ((∏ q ∈ univ.erase (⟨j, r⟩ : P), (1 - α q * (α ⟨j, r⟩)⁻¹))⁻¹) *
            (α ⟨j, r⟩) ^ Wn).coeff (-V * M) =
        (cayleyTerm w v (Wn : ℤ) V j : ℂ) := by
    intro j
    have hMj_pos : 0 < M_minor j := Finset.prod_pos fun i _ ↦ hw i
    have hgcd : Int.gcd (w j : ℤ) (v j) = 1 := by
      simpa [Int.gcd] using hcop j
    have hbez := Int.gcd_eq_gcd_ab (w j : ℤ) (v j)
    rw [hgcd, Nat.cast_one] at hbez
    let k_j : ℤ := Int.gcdB (w j : ℤ) (v j)
    let a_j : ℤ := Int.gcdA (w j : ℤ) (v j)
    have hk_bez : v j * k_j = 1 - (w j : ℤ) * a_j := by linarith
    let ζu : ℂˣ := Units.mk0 (ζ j) ((hζ_prim j).ne_zero (hw j).ne')
    have hζu_pow : ζu ^ (w j : ℤ) = 1 := by
      ext
      simpa [ζu, zpow_natCast] using (hζ_prim j).pow_eq_one
    have hterm_r : ∀ r : Fin (w j),
        (((∏ q ∈ univ.erase (⟨j, r⟩ : P), (1 - α q * (α ⟨j, r⟩)⁻¹))⁻¹) *
            (α ⟨j, r⟩) ^ Wn).coeff (-V * M) =
          (w j : ℂ)⁻¹ * (cayleyTerm w v (Wn : ℤ) V j : ℂ) := by
      intro r
      let p₀ : P := ⟨j, r⟩
      have hprod_split :
          ∏ q ∈ univ.erase p₀, (1 - α q * (α p₀)⁻¹) =
            (∏ r' ∈ univ.erase r, (1 - α ⟨j, r'⟩ * (α p₀)⁻¹)) *
              ∏ i : {i : ι // i ≠ j},
                ∏ s : Fin (w i.val), (1 - α ⟨i.val, s⟩ * (α p₀)⁻¹) :=
        prod_erase_sigma (fun q ↦ 1 - α q * (α p₀)⁻¹) j r
      have hfactor_j :
          ∏ r' ∈ univ.erase r, (1 - α ⟨j, r'⟩ * (α p₀)⁻¹) = HahnSeries.C (w j : ℂ) := by
        have hstep : ∀ r' : Fin (w j),
            1 - α ⟨j, r'⟩ * (α p₀)⁻¹ =
              HahnSeries.C (1 - ζ j ^ (r' : ℕ) * (ζ j ^ (r : ℕ))⁻¹) := fun r' ↦ by
          dsimp only [α, p₀]
          rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_inv]
          have hrearr :
              HahnSeries.C (ζ j ^ (r' : ℕ)) * HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ) *
                ((HahnSeries.C (ζ j ^ (r : ℕ)))⁻¹ *
                  (HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ))⁻¹) =
                HahnSeries.C (ζ j ^ (r' : ℕ)) * (HahnSeries.C (ζ j ^ (r : ℕ)))⁻¹ *
                  (HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ) *
                    (HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ))⁻¹) := by ring
          rw [hrearr, mul_inv_cancel₀ (HahnSeries.single_ne_zero one_ne_zero), mul_one,
            ← map_inv₀, ← map_mul, ← map_one HahnSeries.C, ← map_sub]
        simp_rw [hstep, ← map_prod]
        congr 1
        exact prod_erase_one_sub_primitive_root (hw j) (hζ_prim j) r
      let ω_r : ℂˣ := ζu ^ (-(r : ℤ) * k_j)
      have hω_wj : ω_r ^ (w j : ℤ) = 1 := by
        dsimp only [ω_r]
        rw [← zpow_mul, mul_comm (-(r : ℤ) * k_j), zpow_mul, hζu_pow, one_zpow]
      have hω_vj : ω_r ^ (v j) = ζu ^ (-(r : ℤ)) := by
        dsimp only [ω_r]
        have heq : -(r : ℤ) * k_j * v j = -(r : ℤ) + (w j : ℤ) * ((r : ℤ) * a_j) := by
          linear_combination -(r : ℤ) * hk_bez
        rw [← zpow_mul, heq, zpow_add, zpow_mul, hζu_pow, one_zpow, mul_one]
      have hfactor_other : ∀ i : {i : ι // i ≠ j},
          (∏ s : Fin (w i.val), (1 - α ⟨i.val, s⟩ * (α p₀)⁻¹)) =
            1 - HahnSeries.single (cayleyElimWeights w v j i * M_minor j)
              ((ω_r ^ cayleyElimWeights w v j i : ℂˣ).val) := by
        intro i
        let βi : ℂ⟦ℤ⟧ := HahnSeries.single (-v i.val * M_minor i.val : ℤ) (1 : ℂ)
        have hβi_ne : βi ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
        have hpoly := congrArg (Polynomial.eval (α p₀)⁻¹)
          (one_sub_C_mul_X_pow_eq_prod (hw i.val) (hζ_prim i.val) βi hβi_ne)
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod] at hpoly
        have hlhs_eq :
            1 - βi ^ w i.val * (α p₀)⁻¹ ^ w i.val =
              1 - HahnSeries.single (cayleyElimWeights w v j i * M_minor j)
                ((ω_r ^ cayleyElimWeights w v j i : ℂˣ).val) := by
          congr 1
          have hβi_pow : βi ^ w i.val = HahnSeries.single (-v i.val * M : ℤ) (1 : ℂ) := by
            rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, ← hM_eq i.val]
            congr 2; push_cast; ring
          have hαp0_inv : (α p₀)⁻¹ ^ w i.val =
              HahnSeries.C (((ζu ^ (-(r : ℤ))) ^ (w i.val : ℤ) : ℂˣ).val) *
                HahnSeries.single (w i.val * v j * M_minor j : ℤ) (1 : ℂ) := by
            dsimp only [α, p₀]
            rw [← HahnSeries.C_mul_eq_smul, mul_inv, mul_pow, inv_pow, ← map_pow, ← map_inv₀]
            have hz1 : ((ζ j ^ (r : ℕ)) ^ w i.val)⁻¹ =
                ((ζu ^ (-(r : ℤ))) ^ (w i.val : ℤ) : ℂˣ).val := by
              simp [ζu, zpow_neg, zpow_natCast, inv_pow]
            have hs1 : (HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ))⁻¹ ^ w i.val =
                HahnSeries.single (w i.val * v j * M_minor j : ℤ) (1 : ℂ) := by
              have hinv : (HahnSeries.single (-v j * M_minor j : ℤ) (1 : ℂ))⁻¹ =
                  HahnSeries.single (v j * M_minor j : ℤ) (1 : ℂ) := by
                refine inv_eq_of_mul_eq_one_right ?_
                rw [HahnSeries.single_mul_single, neg_mul, neg_add_cancel, mul_one]; rfl
              rw [hinv, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
              congr 2; ring
            rw [hz1, hs1]
          rw [hβi_pow, hαp0_inv, mul_comm (HahnSeries.C _), ← mul_assoc,
            HahnSeries.single_mul_single, mul_one, HahnSeries.C_apply,
            HahnSeries.single_mul_single, add_zero, one_mul]
          have h_exp : -v i.val * (M : ℤ) + (w i.val : ℤ) * v j * (M_minor j : ℤ) =
              cayleyElimWeights w v j i * (M_minor j : ℤ) := by
            rw [cayleyElimWeights_def, ← hM_eq j]
            push_cast; ring
          have h_val : ((ζu ^ (-(r : ℤ))) ^ (w i.val : ℤ) : ℂˣ).val =
              (ω_r ^ cayleyElimWeights w v j i : ℂˣ).val := by
            congr 1
            rw [cayleyElimWeights_def, zpow_sub, mul_comm (w i.val : ℤ) (v j), zpow_mul, hω_vj,
              mul_comm (v i.val) (w j : ℤ), zpow_mul, hω_wj, one_zpow, inv_one, mul_one]
          rw [h_exp, h_val]
        rw [← hlhs_eq, hpoly]
      let φ_exp : ℂ⟦ℤ⟧ →+* ℂ⟦ℤ⟧ :=
        HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (M_minor j : ℤ))
          (fun a b h ↦ Int.eq_of_mul_eq_mul_left (Int.natCast_ne_zero.mpr hMj_pos.ne') h)
          (fun a b ↦ mul_le_mul_iff_right₀ (Int.natCast_pos.mpr hMj_pos))
      let φ : ℂ⟦ℤ⟧ →+* ℂ⟦ℤ⟧ := φ_exp.comp (scaleLaurent ω_r)
      let d_j : {i : ι // i ≠ j} → ℤ := cayleyElimWeights w v j
      have hd_j_ne : ∀ i : {i : ι // i ≠ j}, d_j i ≠ 0 :=
        cayleyElimWeights_ne_zero_of_noncollinear hnc j
      let G_j : ℂ⟦ℤ⟧ := ∏ i : {i : ι // i ≠ j},
        HahnSeries.ofPowerSeries ℤ ℂ
          (PaperLib.PowerSeries.signedGeomSeries ℂ (d_j i) (hd_j_ne i))
      have hG_inv : G_j * ∏ i : {i : ι // i ≠ j}, (1 - HahnSeries.single (d_j i) (1 : ℂ)) = 1 :=
        PaperLib.HahnSeries.prod_ofPowerSeries_signedGeomSeries_mul_prod_one_sub_single hd_j_ne
      have hφ_factor : ∀ i : {i : ι // i ≠ j},
          φ (1 - HahnSeries.single (d_j i) (1 : ℂ)) =
            1 - HahnSeries.single (d_j i * M_minor j) ((ω_r ^ d_j i : ℂˣ).val) := fun i ↦ by
        simp only [φ, RingHom.comp_apply, map_sub, map_one, scaleLaurent_single, mul_one]
        congr 1
        change HahnSeries.embDomain _ (HahnSeries.single (d_j i) (ω_r ^ d_j i : ℂˣ).val) = _
        rw [HahnSeries.embDomain_single]
        congr 1
        simp [mul_comm]
      have hφ_inv : φ G_j * ∏ i : {i : ι // i ≠ j},
          ∏ s : Fin (w i.val), (1 - α ⟨i.val, s⟩ * (α p₀)⁻¹) = 1 := by
        simp_rw [hfactor_other]
        have h1 : ∏ i : {i : ι // i ≠ j},
            (1 - HahnSeries.single (d_j i * M_minor j) ((ω_r ^ d_j i : ℂˣ).val)) =
            φ (∏ i : {i : ι // i ≠ j}, (1 - HahnSeries.single (d_j i) (1 : ℂ))) := by
          rw [map_prod]
          exact Finset.prod_congr rfl fun i _ ↦ (hφ_factor i).symm
        rw [h1, ← map_mul, hG_inv, map_one]
      have hprod_eq_inv :
          (∏ q ∈ univ.erase p₀, (1 - α q * (α p₀)⁻¹))⁻¹ =
            HahnSeries.C (w j : ℂ)⁻¹ * φ G_j := by
        rw [hprod_split, hfactor_j]
        have h2 : (∏ i : {i : ι // i ≠ j}, ∏ s : Fin (w i.val), (1 - α ⟨i.val, s⟩ * (α p₀)⁻¹))⁻¹ =
            φ G_j := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [mul_comm]; exact hφ_inv
        rw [mul_inv, h2, map_inv₀]
      have hα_pow : (α p₀) ^ Wn =
          HahnSeries.C ((ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) *
            HahnSeries.single (-Wn * v j * M_minor j : ℤ) (1 : ℂ) := by
        dsimp only [α, p₀]
        rw [← HahnSeries.C_mul_eq_smul, mul_pow, ← map_pow, HahnSeries.single_pow, one_pow,
          nsmul_eq_mul]
        congr 1
        · simp [ζu, zpow_mul, zpow_natCast, mul_comm (Wn : ℤ)]
        · congr 2; ring
      rw [hprod_eq_inv, hα_pow]
      have hrearr : (HahnSeries.C (w j : ℂ)⁻¹ * φ G_j) *
          (HahnSeries.C ((ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) *
            HahnSeries.single (-Wn * v j * M_minor j : ℤ) (1 : ℂ)) =
          HahnSeries.single (-Wn * v j * M_minor j : ℤ)
            ((w j : ℂ)⁻¹ * (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) * φ G_j := by
        calc (HahnSeries.C (w j : ℂ)⁻¹ * φ G_j) *
              (HahnSeries.C ((ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) *
                HahnSeries.single (-Wn * v j * M_minor j : ℤ) (1 : ℂ))
            = (HahnSeries.C (w j : ℂ)⁻¹ * HahnSeries.C ((ζu ^ (Wn * (r : ℤ)) : ℂˣ).val)) *
                HahnSeries.single (-Wn * v j * M_minor j : ℤ) (1 : ℂ) * φ G_j := by ring
          _ = HahnSeries.single (-Wn * v j * M_minor j : ℤ)
                ((w j : ℂ)⁻¹ * (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) * φ G_j := by
              rw [← map_mul, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      rw [hrearr]
      have hexp_shift : (-V * M : ℤ) - (-Wn * v j * M_minor j : ℤ) =
          cayleyTarget w v (Wn : ℤ) V j * M_minor j := by
        rw [cayleyTarget_def, ← hM_eq j]
        push_cast; ring
      have hcoeff_shift :
          (HahnSeries.single (-Wn * v j * M_minor j : ℤ)
              ((w j : ℂ)⁻¹ * (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) * φ G_j).coeff (-V * M) =
            ((w j : ℂ)⁻¹ * (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) *
              (φ G_j).coeff (cayleyTarget w v (Wn : ℤ) V j * M_minor j) := by
        have hadd : -V * M =
            cayleyTarget w v (Wn : ℤ) V j * M_minor j + (-Wn * v j * M_minor j : ℤ) := by
          linarith
        rw [hadd, HahnSeries.coeff_single_mul_add]
      rw [hcoeff_shift]
      have hφ_coeff :
          (φ G_j).coeff (cayleyTarget w v (Wn : ℤ) V j * M_minor j) =
            (ω_r ^ cayleyTarget w v (Wn : ℤ) V j : ℂˣ).val *
              G_j.coeff (cayleyTarget w v (Wn : ℤ) V j) := by
        dsimp only [φ, RingHom.comp_apply]
        have hmul_comm : cayleyTarget w v (Wn : ℤ) V j * (M_minor j : ℤ) =
            (AddMonoidHom.mulLeft (M_minor j : ℤ)) (cayleyTarget w v (Wn : ℤ) V j) := by
          simp [mul_comm]
        rw [hmul_comm]
        exact (HahnSeries.embDomain_coeff (x := (scaleLaurent ω_r) G_j)).trans
          (scaleLaurent_coeff _ _ _)
      rw [hφ_coeff, PaperLib.HahnSeries.prod_ofPowerSeries_signedGeomSeries_coeff hd_j_ne]
      have hphase : (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val *
          (ω_r ^ cayleyTarget w v (Wn : ℤ) V j : ℂˣ).val = 1 := by
        rw [← Units.val_mul, ← Units.val_one]
        congr 1
        rw [cayleyTarget_def, zpow_sub, mul_comm (Wn : ℤ) (v j), zpow_mul, zpow_mul, hω_vj,
          mul_comm V (w j : ℤ), zpow_mul, hω_wj, one_zpow, inv_one, mul_one,
          ← zpow_mul, ← zpow_mul, ← zpow_add]
        have hexp0 : (Wn : ℤ) * (r : ℤ) + -(r : ℤ) * (Wn : ℤ) = 0 := by ring
        rw [hexp0, zpow_zero]
      calc ((w j : ℂ)⁻¹ * (ζu ^ (Wn * (r : ℤ)) : ℂˣ).val) *
            ((ω_r ^ cayleyTarget w v (Wn : ℤ) V j : ℂˣ).val *
              (signedScalarPartitionCount d_j (cayleyTarget w v (Wn : ℤ) V j) : ℂ))
          = (w j : ℂ)⁻¹ * ((ζu ^ (Wn * (r : ℤ)) : ℂˣ).val *
              (ω_r ^ cayleyTarget w v (Wn : ℤ) V j : ℂˣ).val) *
              (signedScalarPartitionCount d_j (cayleyTarget w v (Wn : ℤ) V j) : ℂ) := by ring
        _ = (w j : ℂ)⁻¹ * (cayleyTerm w v (Wn : ℤ) V j : ℂ) := by
            rw [hphase, mul_one]; rfl
    rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun r _ ↦ hterm_r r, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hw j).ne'), one_mul]
  calc (doublePartitionCount w v (Wn : ℤ) V : ℂ)
      = ((∏ i : ι, PowerSeries.expand (w i) (hw i).ne'
          (PowerSeries.rescale (HahnSeries.single (-v i * M : ℤ) (1 : ℂ))
            (PowerSeries.mk 1 : PowerSeries ℂ⟦ℤ⟧))).coeff Wn).coeff (-V * M) :=
        (prod_expand_rescale_coeff_coeff w hw v M hM_pos Wn V).symm
    _ = ∑ j : ι, (cayleyTerm w v (Wn : ℤ) V j : ℂ) := by
        rw [hcoeff_W, HahnSeries.coeff_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hRHS_j j

/-- Specialization of Cayley's variable-elimination reduction to nonnegative 2-row generator
matrices `c : ι → Fin 2 → ℕ`. -/
theorem vectorPartitionCount_eq_sum_cayleyTerm [Nonempty ι] {c : ι → Fin 2 → ℕ}
    (hw : ∀ i, 0 < c i 0) (hcop : ∀ i, Nat.Coprime (c i 0) (c i 1))
    (hnc : ∀ i j, i ≠ j → (c i 0 : ℤ) * (c j 1 : ℤ) ≠ (c i 1 : ℤ) * (c j 0 : ℤ))
    {W : ℤ} (hW : 0 ≤ W) (V : ℤ) :
    (vectorPartitionCount c (![W, V] : Fin 2 → ℤ) : ℤ) =
      ∑ j : ι, cayleyTerm (fun i ↦ c i 0) (fun i ↦ (c i 1 : ℤ)) W V j := by
  rw [← doublePartitionCount_eq_vectorPartitionCount hw W V]
  exact doublePartitionCount_eq_sum_cayleyTerm hw (fun i ↦ by simpa using hcop i) hnc hW V

/- Concrete 3-column verification witness for Cayley's reduction:
for $c = [(1, 0), (2, 1), (3, 2)]$ and $(W, V) = (4, 2)$,
$W((4, 2), \mathbf{D}) = 2 = 0 + 0 + 2 = \sum_{j=0}^2 W_j$. -/
example :
    let w : Fin 3 → ℕ := ![1, 2, 3]
    let v : Fin 3 → ℤ := ![0, 1, 2]
    (doublePartitionCount w v 4 2 : ℤ) = 2 ∧
      cayleyTerm w v 4 2 0 = 0 ∧
      cayleyTerm w v 4 2 1 = 0 ∧
      cayleyTerm w v 4 2 2 = 2 := by
  let w : Fin 3 → ℕ := ![1, 2, 3]
  let v : Fin 3 → ℤ := ![0, 1, 2]
  have hc : (doublePartitionCount w v 4 2 : ℤ) = 2 := by
    have hw : ∀ i : Fin 3, 0 < w i := by intro i; fin_cases i <;> decide
    change (doublePartitionCount w v ((4 : ℕ) : ℤ) 2 : ℤ) = 2
    rw [doublePartitionCount_natCast hw v 4 2]
    have heq :
        {x : Fin 3 →₀ ℕ // ∑ i : Fin 3, x i * w i = 4 ∧ ∑ i : Fin 3, (x i : ℤ) * v i = 2} ≃
          Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x 2 = 0)
        invFun := fun b ↦ if b then
          ⟨Finsupp.equivFunOnFinite.symm ![0, 2, 0],
            by simp [w, Fin.sum_univ_three], by simp [v, Fin.sum_univ_three]⟩
        else
          ⟨Finsupp.equivFunOnFinite.symm ![1, 0, 1],
            by simp [w, Fin.sum_univ_three], by simp [v, Fin.sum_univ_three]⟩
        left_inv := fun ⟨x, hx0, hx1⟩ ↦ by
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, w, v] at hx0 hx1
          have hcases : (x 0 = 0 ∧ x 1 = 2 ∧ x 2 = 0) ∨
              (x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 1) := by omega
          rcases hcases with ⟨h0', h1', h2'⟩ | ⟨h0', h1', h2'⟩
          · have hdec : decide (x 2 = 0) = true := by simp [h2']
            simp only [hdec, ite_true]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1', h2']
          · have hdec : decide (x 2 = 0) = false := by simp [h2']
            simp only [hdec, Bool.false_eq_true, ite_false]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1', h2']
        right_inv := fun b ↦ by cases b <;> simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    rfl
  have h0 : cayleyTerm w v 4 2 0 = 0 := by
    rw [cayleyTerm_eq]
    refine signedScalarPartitionCount_of_lt_neg_sum _ ?_
    have hd : ∀ i : {i : Fin 3 // i ≠ 0}, cayleyElimWeights w v 0 i < 0 := by
      rintro ⟨i, hi⟩
      fin_cases i
      · exact absurd rfl hi
      · simp [w, v, cayleyElimWeights]
      · simp [w, v, cayleyElimWeights]
    have hlt : cayleyTarget w v 4 2 0 < 0 := by simp [w, v, cayleyTarget]
    have hsum : ∑ i ∈ univ.filter (fun i : {i : Fin 3 // i ≠ 0} ↦ cayleyElimWeights w v 0 i < 0),
        cayleyElimWeights w v 0 i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_of_lt (hd i)
    omega
  have h1 : cayleyTerm w v 4 2 1 = 0 := by
    rw [cayleyTerm_eq]
    refine signedScalarPartitionCount_of_lt_neg_sum _ ?_
    let negs := univ.filter fun i : {i : Fin 3 // i ≠ 1} ↦ cayleyElimWeights w v 1 i < 0
    have hnegs : negs = {⟨2, by decide⟩} := by
      ext ⟨i, hi⟩
      fin_cases i
      · simp [negs, w, v, cayleyElimWeights]
      · exact absurd rfl hi
      · simp [negs, w, v, cayleyElimWeights]
    change cayleyTarget w v 4 2 1 + ∑ i ∈ negs, cayleyElimWeights w v 1 i < 0
    rw [hnegs, Finset.sum_singleton]
    simp [w, v, cayleyTarget, cayleyElimWeights]
  have h2 : cayleyTerm w v 4 2 2 = 2 := by
    rw [cayleyTerm_eq, signedScalarPartitionCount_of_pos]
    · have ht : cayleyTarget w v 4 2 2 = 2 := rfl
      rw [ht]
      have hcard :
          scalarPartitionCount (fun i : {i : Fin 3 // i ≠ 2} ↦ (cayleyElimWeights w v 2 i).natAbs)
            ((2 : ℕ) : ℤ) = 2 := by
        let e : {i : Fin 3 // i ≠ 2} ≃ Fin 2 :=
          { toFun := fun ⟨i, hi⟩ ↦ match i with
              | 0 => 0
              | 1 => 1
              | 2 => absurd rfl hi
            invFun := fun k ↦ match k with
              | 0 => ⟨0, by decide⟩
              | 1 => ⟨1, by decide⟩
            left_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> first | rfl | exact absurd rfl hi
            right_inv := fun k ↦ by fin_cases k <;> rfl }
        have heq := scalarPartitionCount_congr_equiv e
          (d := fun i ↦ (cayleyElimWeights w v 2 i).natAbs)
          (d' := ![2, 1]) (fun ⟨i, hi⟩ ↦ by
            fin_cases i
            · rfl
            · rfl
            · exact absurd rfl hi) ((2 : ℕ) : ℤ)
        rw [heq]
        have hd2 : ∀ i : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) i := by
          intro i; fin_cases i <;> decide
        rw [scalarPartitionCount_eq_card_weightedFinsuppAntidiag hd2 2]
        have h1 : ∀ f : Fin 2 →₀ ℕ,
            f ∈ univ.weightedFinsuppAntidiag (fun i : Fin 2 ↦ (⟨![2, 1] i, hd2 i⟩ : ℕ+)) 2 ↔
              (f 0, f 1) ∈ ({(1, 0), (0, 2)} : Finset (ℕ × ℕ)) := by
          intro f
          have hmem := Finset.mem_weightedFinsuppAntidiag (s := (univ : Finset (Fin 2)))
            (m := fun i : Fin 2 ↦ (⟨![2, 1] i, hd2 i⟩ : ℕ+)) (n := 2) (l := f)
          rw [hmem]
          simp only [subset_univ, true_and, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, PNat.mk_coe, mem_insert, mem_singleton, Prod.mk.injEq]
          constructor
          · intro hf; omega
          · rintro (⟨hf0, hf1⟩ | ⟨hf0, hf1⟩) <;> simp [hf0, hf1]
        have hinj : Function.Injective (fun f : Fin 2 →₀ ℕ ↦ (f 0, f 1)) := fun a b hab ↦ by
          ext i; fin_cases i
          · exact congrArg Prod.fst hab
          · exact congrArg Prod.snd hab
        have hc2 : #(univ.weightedFinsuppAntidiag (fun i : Fin 2 ↦ (⟨![2, 1] i, hd2 i⟩ : ℕ+)) 2) =
            #({(1, 0), (0, 2)} : Finset (ℕ × ℕ)) := by
          refine Finset.card_bij (fun f _ ↦ (f 0, f 1)) (fun f hf ↦ (h1 f).mp hf)
            (fun a _ b _ hab ↦ hinj hab) ?_
          rintro ⟨a, b⟩ hab
          refine ⟨Finsupp.equivFunOnFinite.symm ![a, b], (h1 _).mpr ?_, by simp⟩
          simpa using hab
        rw [hc2]; decide
      exact congrArg (Nat.cast : ℕ → ℤ) hcard
    · rintro ⟨i, hi⟩
      fin_cases i
      · simp [w, v, cayleyElimWeights]
      · simp [w, v, cayleyElimWeights]
      · exact absurd rfl hi
  exact ⟨hc, h0, h1, h2⟩

/-- Sharpness counterexample for `0 ≤ W`: for `w = ![1, 2], v = ![0, 1]` at `(W, V) = (-3, -1)`,
`doublePartitionCount w v (-3) (-1) = 0`, whereas the Cayley sum evaluates to `-1 ≠ 0`. -/
theorem cayleyReduction_fails_neg_W :
    let w : Fin 2 → ℕ := ![1, 2]
    let v : Fin 2 → ℤ := ![0, 1]
    (doublePartitionCount w v (-3) (-1) : ℤ) = 0 ∧
      ∑ j : Fin 2, cayleyTerm w v (-3) (-1) j = -1 := by
  let w : Fin 2 → ℕ := ![1, 2]
  let v : Fin 2 → ℤ := ![0, 1]
  refine ⟨by rw [doublePartitionCount_of_neg _ _ (by decide)]; rfl, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : cayleyTerm w v (-3) (-1) 0 = -1 := by
    rw [cayleyTerm_eq]
    have hd : ∀ i : {i : Fin 2 // i ≠ 0}, cayleyElimWeights w v 0 i ≠ 0 := by
      rintro ⟨i, hi⟩; fin_cases i
      · exact absurd rfl hi
      · simp [w, v, cayleyElimWeights]
    rw [signedScalarPartitionCount_eq_signed_shift hd]
    let negs := univ.filter fun i : {i : Fin 2 // i ≠ 0} ↦ cayleyElimWeights w v 0 i < 0
    have hnegs : negs = {⟨1, by decide⟩} := by
      ext ⟨i, hi⟩; fin_cases i
      · exact absurd rfl hi
      · simp [negs, w, v, cayleyElimWeights]
    have ht : cayleyTarget w v (-3) (-1) 0 + ∑ i ∈ negs, cayleyElimWeights w v 0 i = 0 := by
      rw [hnegs, Finset.sum_singleton]
      simp [w, v, cayleyTarget, cayleyElimWeights]
    have hpos : ∀ i : {i : Fin 2 // i ≠ 0}, 0 < (cayleyElimWeights w v 0 i).natAbs := fun i ↦
      Int.natAbs_pos.mpr (hd i)
    change (-1 : ℤ) ^ (#negs) *
      (scalarPartitionCount (fun i ↦ (cayleyElimWeights w v 0 i).natAbs)
        (cayleyTarget w v (-3) (-1) 0 + ∑ i ∈ negs, cayleyElimWeights w v 0 i) : ℤ) = -1
    rw [ht, hnegs, Finset.card_singleton, scalarPartitionCount_zero hpos]
    norm_num
  have h1 : cayleyTerm w v (-3) (-1) 1 = 0 := by
    rw [cayleyTerm_eq]
    exact signedScalarPartitionCount_of_neg _ (by simp [w, v, cayleyTarget])
  rw [h0, h1, add_zero]

/-- Sharpness counterexample for column coprimality: for `w = ![2, 1], v = ![2, 0]` (where
`gcd(w 0, v 0) = 2 ≠ 1`) at `(W, V) = (1, 1)`, `doublePartitionCount = 0` while the Cayley sum
evaluates to `1 ≠ 0`. -/
theorem cayleyReduction_fails_not_coprime :
    let w : Fin 2 → ℕ := ![2, 1]
    let v : Fin 2 → ℤ := ![2, 0]
    (doublePartitionCount w v 1 1 : ℤ) = 0 ∧
      ∑ j : Fin 2, cayleyTerm w v 1 1 j = 1 := by
  let w : Fin 2 → ℕ := ![2, 1]
  let v : Fin 2 → ℤ := ![2, 0]
  have hw : ∀ i : Fin 2, 0 < w i := by intro i; fin_cases i <;> decide
  refine ⟨?_, ?_⟩
  · change (doublePartitionCount w v ((1 : ℕ) : ℤ) 1 : ℤ) = 0
    rw [doublePartitionCount_natCast hw v 1 1]
    have hempty :
        IsEmpty {x : Fin 2 →₀ ℕ // ∑ i : Fin 2, x i * w i = 1 ∧ ∑ i : Fin 2, (x i : ℤ) * v i = 1} :=
      ⟨fun ⟨x, hx0, hx1⟩ ↦ by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          w, v] at hx0 hx1
        omega⟩
    exact congrArg (Nat.cast : ℕ → ℤ) Nat.card_of_isEmpty
  · rw [Fin.sum_univ_two]
    have h0 : cayleyTerm w v 1 1 0 = 1 := by
      rw [cayleyTerm_eq, signedScalarPartitionCount_of_pos]
      · have ht : cayleyTarget w v 1 1 0 = 0 := rfl
        have hpos : ∀ i : {i : Fin 2 // i ≠ 0}, 0 < (cayleyElimWeights w v 0 i).natAbs := by
          rintro ⟨i, hi⟩; fin_cases i
          · exact absurd rfl hi
          · simp [w, v, cayleyElimWeights]
        rw [ht, scalarPartitionCount_zero hpos]
        rfl
      · rintro ⟨i, hi⟩; fin_cases i
        · exact absurd rfl hi
        · simp [w, v, cayleyElimWeights]
    have h1 : cayleyTerm w v 1 1 1 = 0 := by
      rw [cayleyTerm_eq]
      exact signedScalarPartitionCount_of_neg _ (by simp [w, v, cayleyTarget])
    rw [h0, h1, add_zero]

/-- Sharpness counterexample for pairwise non-collinearity: for identical columns `w = ![1, 1],
v = ![1, 1]` at `(W, V) = (1, 1)`, `doublePartitionCount = 2` while the Cayley sum evaluates to
`0 ≠ 2`. -/
theorem cayleyReduction_fails_collinear :
    let w : Fin 2 → ℕ := ![1, 1]
    let v : Fin 2 → ℤ := ![1, 1]
    (doublePartitionCount w v 1 1 : ℤ) = 2 ∧
      ∑ j : Fin 2, cayleyTerm w v 1 1 j = 0 := by
  let w : Fin 2 → ℕ := ![1, 1]
  let v : Fin 2 → ℤ := ![1, 1]
  have hw : ∀ i : Fin 2, 0 < w i := by intro i; fin_cases i <;> decide
  refine ⟨?_, ?_⟩
  · change (doublePartitionCount w v ((1 : ℕ) : ℤ) 1 : ℤ) = 2
    rw [doublePartitionCount_natCast hw v 1 1]
    have heq :
        {x : Fin 2 →₀ ℕ // ∑ i : Fin 2, x i * w i = 1 ∧ ∑ i : Fin 2, (x i : ℤ) * v i = 1} ≃
          Bool :=
      { toFun := fun ⟨x, _⟩ ↦ decide (x 0 = 1)
        invFun := fun b ↦ if b then
          ⟨Finsupp.equivFunOnFinite.symm ![1, 0], by simp [w], by simp [v]⟩
        else
          ⟨Finsupp.equivFunOnFinite.symm ![0, 1], by simp [w], by simp [v]⟩
        left_inv := fun ⟨x, hx0, _⟩ ↦ by
          simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_one, w] at hx0
          have hcases : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1) := by omega
          rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
          · have hdec : decide (x 0 = 1) = true := by simp [h0']
            simp only [hdec, ite_true]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1']
          · have hdec : decide (x 0 = 1) = false := by simp [h0']
            simp only [hdec, Bool.false_eq_true, ite_false]
            refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
            fin_cases i <;> simp [h0', h1']
        right_inv := fun b ↦ by cases b <;> simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]
    rfl
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [cayleyTerm_eq, signedScalarPartitionCount_def]
    have hnot : ¬ ∀ i : {i : Fin 2 // i ≠ j}, cayleyElimWeights w v j i ≠ 0 := by
      intro h
      fin_cases j
      · exact absurd (by simp [w, v, cayleyElimWeights]) (h ⟨1, by decide⟩)
      · exact absurd (by simp [w, v, cayleyElimWeights]) (h ⟨0, by decide⟩)
    rw [ite_eq_right hnot]

end CayleyTheorem

end PaperLib.Combinatorics
