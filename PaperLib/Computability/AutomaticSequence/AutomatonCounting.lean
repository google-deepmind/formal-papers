/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AutomaticSequence.BuchiArithmetic
public import PaperLib.Computability.AutomaticSequence.RegularSequence
public import PaperLib.Computability.RegularSequence.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Data.Nat.Digits

/-!
# Automaton Fiber Counting and Equivalence of Regular-Sequence Characterizations

This module bridges Allouche–Shallit `(ℤ, k)`-regular sequences
(`PaperLib.Computability.IsKRegular`), MSD-first and LSD-first matrix linear representations
(`TauCeti.LinearRep` / `TauCeti.IsRegularSeq`), and `k`-automatic relations
(`PaperLib.Computability.AutomaticSequence.IsAutomaticRel`):

1. **Reading-direction duality and equivalence of `k`-regular definitions over `ℤ`**:
   `linearRepTranspose` reverses the reading direction of a `TauCeti.LinearRep`, yielding the
   equivalence `isKRegular_int_iff_isRegularSeq` between Allouche–Shallit kernel finiteness
   `PaperLib.Computability.IsKRegular ℤ k f` and MSD-first matrix representations
   `TauCeti.IsRegularSeq k f` (as well as LSD-first representations
   `isKRegular_int_iff_exists_lsd_linearRep` and
   `isKRegular_int_iff_exists_all_words_lsd_linearRep`) for every `k ≥ 2`.
2. **Charlier–Rampersad–Shallit fiber-counting theorem**: for `2 ≤ k`, if a finite-state `DFA` or
   `IsAutomaticRel k R` over `Fin (m + 1) → ℕ` has finite `n`-fibers
   `{u : Fin m → ℕ | R (Fin.snoc u n)}`, then the fiber-cardinality sequence
   `n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ)` satisfies both
   `PaperLib.Computability.IsKRegular ℤ k` (`isKRegular_ncard_of_dfa_snoc`,
   `IsAutomaticRel.isKRegular_ncard`, `isKRegular_ncard_of_dfa`) and `TauCeti.IsRegularSeq k`
   (`isRegularSeq_ncard_of_dfa_snoc`, `IsAutomaticRel.isRegularSeq_ncard`,
   `isRegularSeq_ncard_of_dfa`).
3. **Witness**: `isKRegular_ncard_le_two` derives `(ℤ, 2)`-regularity of
   `n ↦ ({i : ℕ | i ≤ n}.ncard : ℤ)` from automaticity of `≤`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Computability.AutomaticSequence.linearRepTranspose`: dual linear representation
  swapping `init` and `out` and transposing each digit transition matrix.

## Main results

- `PaperLib.Computability.AutomaticSequence.linearRepTranspose_def`,
  `PaperLib.Computability.AutomaticSequence.linearRepTranspose_linearRepTranspose`,
  `PaperLib.Computability.AutomaticSequence.eval_linearRepTranspose`: involution and word-reversal
  evaluation for transposed linear representations.
- `PaperLib.Computability.AutomaticSequence.isKRegular_int_iff_exists_all_words_lsd_linearRep`,
  `PaperLib.Computability.AutomaticSequence.isKRegular_int_iff_exists_lsd_linearRep`,
  `PaperLib.Computability.AutomaticSequence.isKRegular_int_iff_isRegularSeq`: equivalence over `ℤ`
  between Allouche–Shallit kernel finiteness and LSD/MSD matrix linear representations
  for `2 ≤ k`.
- `PaperLib.Computability.AutomaticSequence.isKRegular_ncard_of_dfa_snoc`,
  `PaperLib.Computability.AutomaticSequence.isRegularSeq_ncard_of_dfa_snoc`,
  `PaperLib.Computability.AutomaticSequence.IsAutomaticRel.isKRegular_ncard`,
  `PaperLib.Computability.AutomaticSequence.IsAutomaticRel.isRegularSeq_ncard`,
  `PaperLib.Computability.AutomaticSequence.isKRegular_ncard_of_dfa`,
  `PaperLib.Computability.AutomaticSequence.isRegularSeq_ncard_of_dfa`: Charlier–Rampersad–Shallit
  fiber-counting theorems for multi-track DFAs and `k`-automatic relations.
- `PaperLib.Computability.AutomaticSequence.isKRegular_ncard_le_two`: `(ℤ, 2)`-regularity witness
  for `n ↦ ({i : ℕ | i ≤ n}.ncard : ℤ)`.

## References

- J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoret. Comput. Sci. **98**
  (1992), 163–197, `doi:10.1016/0304-3975(92)90001-v`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, `isbn:978-0-521-82332-6`, `doi:10.1017/cbo9780511546563`.
- É. Charlier, N. Rampersad, and J. Shallit, *Enumeration and decidable properties of automatic
  sequences*, Internat. J. Found. Comput. Sci. **23** (2012), 1035–1066,
  `doi:10.1142/s0129054112400448`.
- J. Shallit, *The Logical Approach to Automatic Sequences*, Cambridge University Press, 2022,
  `isbn:978-1-108-74524-6`, `doi:10.1017/9781108775267`.
* Shuo Li, *A note on the Lie complexity and beyond*, arXiv:2207.05859 (2022) (source licensed
  under CC BY 4.0).

## Tags

k-regular sequence, automatic sequence, linear representation, finite automaton, fiber counting,
Büchi arithmetic
-/

public section

open scoped Matrix

namespace PaperLib.Computability.AutomaticSequence

open PaperLib.Computability

/-! ### 1. Transposed Linear Representations and Equivalence over `ℤ` -/

section LinearRepBridge

/-- Dual (transposed) linear representation swapping `init` and `out` and transposing each digit
transition matrix, reversing the reading direction between MSD-first and LSD-first. -/
@[expose] def linearRepTranspose {b m : ℕ} {R : Type*} (L : TauCeti.LinearRep b m R) :
    TauCeti.LinearRep b m R where
  init := L.out
  step d := (L.step d)ᵀ
  out := L.init

/-- Definitional unfolding of `linearRepTranspose`. -/
theorem linearRepTranspose_def {b m : ℕ} {R : Type*} (L : TauCeti.LinearRep b m R) :
    linearRepTranspose L = ⟨L.out, fun d ↦ (L.step d)ᵀ, L.init⟩ :=
  rfl

@[simp]
theorem linearRepTranspose_linearRepTranspose {b m : ℕ} {R : Type*}
    (L : TauCeti.LinearRep b m R) :
    linearRepTranspose (linearRepTranspose L) = L := by
  ext <;> simp [linearRepTranspose]

private lemma prod_map_transpose {b m : ℕ} {R : Type*} [CommSemiring R]
    (step : Fin b → Matrix (Fin m) (Fin m) R) (z : List (Fin b)) :
    (z.map fun d ↦ (step d)ᵀ).prod = ((z.reverse.map step).prod)ᵀ := by
  induction z with
  | nil => simp
  | cons d z ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih,
      Matrix.transpose_mul]

/-- Over a commutative semiring, evaluating `linearRepTranspose L` on `z` equals evaluating `L` on
`z.reverse`. -/
theorem eval_linearRepTranspose {b m : ℕ} {R : Type*} [CommSemiring R]
    (L : TauCeti.LinearRep b m R) (z : List (Fin b)) :
    (linearRepTranspose L).eval z = L.eval z.reverse := by
  rw [TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct,
    TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct]
  dsimp only [linearRepTranspose]
  rw [prod_map_transpose, Matrix.vecMul_transpose, dotProduct_comm, Matrix.dotProduct_mulVec]

private lemma fin_eq_sum_smul_single {d : ℕ} (v : Fin d → ℤ) :
    v = ∑ i : Fin d, v i • Pi.single i (1 : ℤ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma linearRep_eval_cons {b m : ℕ} (v : Fin m → ℤ)
    (μ : Fin b → Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (a : Fin b) (x : List (Fin b)) :
    (TauCeti.LinearRep.mk v μ w).eval (a :: x) =
      (TauCeti.LinearRep.mk (Matrix.vecMul v (μ a)) μ w).eval x := by
  simp only [TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct, List.map_cons, List.prod_cons,
    Matrix.vecMul_vecMul]

private lemma linearRep_eval_add_init {b m : ℕ} (v₁ v₂ : Fin m → ℤ)
    (μ : Fin b → Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (x : List (Fin b)) :
    (TauCeti.LinearRep.mk (v₁ + v₂) μ w).eval x =
      (TauCeti.LinearRep.mk v₁ μ w).eval x + (TauCeti.LinearRep.mk v₂ μ w).eval x := by
  simp [TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct, Matrix.add_vecMul, add_dotProduct]

private lemma linearRep_eval_smul_init {b m : ℕ} (c : ℤ) (v : Fin m → ℤ)
    (μ : Fin b → Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (x : List (Fin b)) :
    (TauCeti.LinearRep.mk (c • v) μ w).eval x = c * (TauCeti.LinearRep.mk v μ w).eval x := by
  rw [TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct,
    TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct, Matrix.smul_vecMul, smul_dotProduct,
    smul_eq_mul]

private lemma linearRep_eval_sum_init {ι : Type*} {b m : ℕ} (s : Finset ι) (u : ι → Fin m → ℤ)
    (μ : Fin b → Matrix (Fin m) (Fin m) ℤ) (w : Fin m → ℤ) (x : List (Fin b)) :
    (TauCeti.LinearRep.mk (∑ i ∈ s, u i) μ w).eval x =
      ∑ i ∈ s, (TauCeti.LinearRep.mk (u i) μ w).eval x := by
  classical
  induction s using Finset.induction with
  | empty => simp [TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct]
  | @insert i s hi ih => simp [Finset.sum_insert hi, linearRep_eval_add_init, ih]

private lemma lsd_linearRep_imp_exists_fg_submodule {k : ℕ} [NeZero k] (hk : 2 ≤ k) {f : ℕ → ℤ}
    (hf : ∃ (d : ℕ) (L : TauCeti.LinearRep k d ℤ),
      ∀ n, f n = L.eval ((Nat.digits k n).map (Fin.ofNat k))) :
    ∃ M : Submodule ℤ (ℕ → ℤ),
      M.FG ∧ f ∈ M ∧ ∀ g ∈ M, ∀ r < k, (fun n ↦ g (k * n + r)) ∈ M := by
  -- Step 1: Span `M` by the coordinate sequences `h i` and the indicator `δ₀` at `0`.
  obtain ⟨d, ⟨v, μ, w⟩, hrep⟩ := hf
  let h : Fin d → ℕ → ℤ := fun i n ↦
    (TauCeti.LinearRep.mk (Pi.single i 1) μ w).eval ((Nat.digits k n).map (Fin.ofNat k))
  let δ₀ : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 0
  let M : Submodule ℤ (ℕ → ℤ) := Submodule.span ℤ (Set.range h ∪ {δ₀})
  have hMFG : M.FG := Submodule.fg_span ((Set.finite_range h).union (Set.finite_singleton δ₀))
  have hh_mem : ∀ i : Fin d, h i ∈ M := fun i ↦ Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hδ_mem : δ₀ ∈ M := Submodule.subset_span (Or.inr (Set.mem_singleton δ₀))
  have hf_eq : f = ∑ i : Fin d, v i • h i := by
    funext n
    rw [hrep n, Finset.sum_apply]
    conv_lhs => rw [fin_eq_sum_smul_single v]
    rw [linearRep_eval_sum_init]
    simp only [h, linearRep_eval_smul_init, Pi.smul_apply, smul_eq_mul]
  have hfM : f ∈ M := hf_eq ▸ Submodule.sum_mem M fun i _ ↦ Submodule.smul_mem M (v i) (hh_mem i)
  -- Step 2: Derive the `k`-step matrix recurrence away from `(n, r) = (0, 0)`.
  have h_step_eq : ∀ (i : Fin d) (r : ℕ) (hr : r < k) (n : ℕ), n ≠ 0 ∨ r ≠ 0 →
      h i (k * n + r) = ∑ j : Fin d, μ ⟨r, hr⟩ i j * h j n := by
    intro i r hr n hne
    have hdig : Nat.digits k (k * n + r) = r :: Nat.digits k n := by
      rw [add_comm]
      exact Nat.digits_add k (by omega) r n hr hne.symm
    have ha : Fin.ofNat k r = ⟨r, hr⟩ := Fin.ext (by simp [Nat.mod_eq_of_lt hr])
    have hrow : Matrix.vecMul (Pi.single i (1 : ℤ)) (μ ⟨r, hr⟩) =
        ∑ j : Fin d, μ ⟨r, hr⟩ i j • Pi.single j (1 : ℤ) := by
      rw [Matrix.single_one_vecMul]
      exact fin_eq_sum_smul_single ((μ ⟨r, hr⟩).row i)
    simp only [h, hdig, List.map_cons, ha, linearRep_eval_cons, hrow, linearRep_eval_sum_init,
      linearRep_eval_smul_init]
  -- Step 3: Verify closure of `M` under `g ↦ (n ↦ g (k * n + r))` on generators.
  refine ⟨M, hMFG, hfM, fun g hg r hr ↦ ?_⟩
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨i, rfl⟩ | rfl
    · rcases eq_or_ne r 0 with rfl | hr0
      · let c : ℤ := h i 0 - ∑ j : Fin d, μ ⟨0, hr⟩ i j * h j 0
        have heq : (fun n ↦ h i (k * n + 0)) =
            (∑ j : Fin d, μ ⟨0, hr⟩ i j • h j) + c • δ₀ := by
          funext n
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [c, δ₀]
          · have hst := h_step_eq i 0 hr n (Or.inl hn0)
            have hδ : (c • δ₀) n = 0 := by simp [δ₀, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
            simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, add_zero]
            exact hst
        rw [heq]
        exact M.add_mem (M.sum_mem fun j _ ↦ M.smul_mem _ (hh_mem j)) (M.smul_mem c hδ_mem)
      · have heq : (fun n ↦ h i (k * n + r)) = ∑ j : Fin d, μ ⟨r, hr⟩ i j • h j := by
          funext n
          simpa using h_step_eq i r hr n (Or.inr hr0)
        rw [heq]
        exact M.sum_mem fun j _ ↦ M.smul_mem _ (hh_mem j)
    · rcases eq_or_ne r 0 with rfl | hr0
      · have heq : (fun n ↦ δ₀ (k * n + 0)) = δ₀ := by
          funext n
          have hk0 : k ≠ 0 := by omega
          simp [δ₀, hk0]
        rwa [heq]
      · have heq : (fun n ↦ δ₀ (k * n + r)) = 0 := by
          funext n
          have hne : k * n + r ≠ 0 := by omega
          simp [δ₀, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        rw [heq]
        exact M.zero_mem
  | zero => exact M.zero_mem
  | add g₁ g₂ _ _ ih₁ ih₂ => exact M.add_mem ih₁ ih₂
  | smul c g _ ih => exact M.smul_mem c ih

private lemma exists_fg_submodule_imp_all_words_lsd {k : ℕ} {f : ℕ → ℤ}
    (hM : ∃ M : Submodule ℤ (ℕ → ℤ),
      M.FG ∧ f ∈ M ∧ ∀ g ∈ M, ∀ r < k, (fun n ↦ g (k * n + r)) ∈ M) :
    ∃ (d : ℕ) (L : TauCeti.LinearRep k d ℤ),
      ∀ x : List (Fin k), L.eval x = f (Nat.ofDigits k (x.map Fin.val)) := by
  classical
  -- Step 1: Extract finite generators `b` of `M`, `f`-coordinates `v`, and transition rows `row`.
  obtain ⟨M, ⟨S, hS⟩, hfM, hclosed⟩ := hM
  let d : ℕ := S.card
  let b : Fin d → ℕ → ℤ := fun i ↦ (S.equivFin.symm i).val
  have hrange_b : Set.range b = (S : Set (ℕ → ℤ)) := by
    ext g
    simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸
        (S.equivFin.symm i).property, fun hg ↦ ⟨S.equivFin ⟨g, hg⟩, by simp [b]⟩⟩
  have hspan_b : Submodule.span ℤ (Set.range b) = M := by rw [hrange_b, hS]
  have hb_mem : ∀ i : Fin d, b i ∈ M := fun i ↦ hspan_b ▸ Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan_b ▸ hfM)
  have hstep : ∀ (a : Fin k) (i : Fin d),
      ∃ row : Fin d → ℤ, ∑ j : Fin d, row j • b j = fun n ↦ b i (k * n + a.val) := fun a i ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hspan_b ▸ hclosed (b i) (hb_mem i) a.val a.isLt)
  choose row hrow using hstep
  let μ : Fin k → Matrix (Fin d) (Fin d) ℤ := fun a ↦ Matrix.of fun i j ↦ row a i j
  let w : Fin d → ℤ := fun i ↦ b i 0
  -- Step 2: Prove by word induction that `(u, μ, w)` evaluates `x` to `(∑ i, u i • b i) (val x)`.
  have heval : ∀ (x : List (Fin k)) (u : Fin d → ℤ),
      (TauCeti.LinearRep.mk u μ w).eval x =
        (∑ i : Fin d, u i • b i) (Nat.ofDigits k (x.map Fin.val)) := by
    intro x
    induction x with
    | nil =>
      intro u
      simp [TauCeti.LinearRep.eval_nil, dotProduct, w]
    | cons a x ih =>
      intro u
      rw [linearRep_eval_cons, ih (Matrix.vecMul u (μ a))]
      have hvec : (∑ j : Fin d, Matrix.vecMul u (μ a) j • b j) =
          fun n ↦ (∑ i : Fin d, u i • b i) (k * n + a.val) := by
        funext n
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_apply_eq_sum,
          μ, Matrix.of_apply]
        calc
          ∑ j : Fin d, (∑ i : Fin d, u i * row a i j) * b j n
            = ∑ j : Fin d, ∑ i : Fin d, u i * (row a i j * b j n) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin d, u i * ∑ j : Fin d, row a i j * b j n := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin d, u i * b i (k * n + a.val) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  have hri : (∑ j : Fin d, row a i j * b j n) = b i (k * n + a.val) := by
                    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
                      congrFun (hrow a i) n
                  rw [hri]
      rw [hvec, List.map_cons, Nat.ofDigits_cons, add_comm a.val (k * _)]
  exact ⟨d, ⟨v, μ, w⟩, fun x ↦ by rw [heval x v, hv]⟩

private lemma isKRegular_int_iff_exists_fg_submodule {k : ℕ} {f : ℕ → ℤ} :
    IsKRegular ℤ k f ↔
      ∃ M : Submodule ℤ (ℕ → ℤ),
        M.FG ∧ f ∈ M ∧ ∀ g ∈ M, ∀ r < k, (fun n ↦ g (k * n + r)) ∈ M := by
  rw [isKRegular_iff]
  constructor
  · intro hfg
    refine ⟨Submodule.span ℤ (TauCeti.kernel k f), hfg,
      Submodule.subset_span (TauCeti.self_mem_kernel k f), ?_⟩
    intro g hg r hr
    induction hg using Submodule.span_induction with
    | mem g hg =>
      exact Submodule.subset_span (TauCeti.kernel_subset hg (TauCeti.apply_mul_add_mem_kernel hr))
    | zero => exact (Submodule.span ℤ (TauCeti.kernel k f)).zero_mem
    | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
    | smul c g _ ih => exact Submodule.smul_mem _ c ih
  · rintro ⟨M, hMFG, hfM, hclosed⟩
    have hle : Submodule.span ℤ (TauCeti.kernel k f) ≤ M :=
      Submodule.span_le.mpr (TauCeti.kernel_subset_of_mem_of_forall hfM hclosed)
    have hnoeth : IsNoetherian ℤ M := isNoetherian_of_fg_of_noetherian M hMFG
    exact isNoetherian_submodule.mp hnoeth _ hle

/-- **All-word LSD linear representation characterization**: for `2 ≤ k`, `f : ℕ → ℤ` is
`(ℤ, k)`-regular iff some `L : TauCeti.LinearRep k d ℤ` evaluates every base-`k` word `x`
(LSD-first, including trailing zeros) to `f (Nat.ofDigits k (x.map Fin.val))`. -/
theorem isKRegular_int_iff_exists_all_words_lsd_linearRep {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℤ} :
    IsKRegular ℤ k f ↔
      ∃ (d : ℕ) (L : TauCeti.LinearRep k d ℤ),
        ∀ x : List (Fin k), L.eval x = f (Nat.ofDigits k (x.map Fin.val)) := by
  have : NeZero k := ⟨by omega⟩
  rw [isKRegular_int_iff_exists_fg_submodule]
  refine ⟨exists_fg_submodule_imp_all_words_lsd, fun ⟨d, L, hword⟩ ↦ ?_⟩
  refine lsd_linearRep_imp_exists_fg_submodule hk ⟨d, L, fun n ↦ ?_⟩
  rw [hword, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]

/-- **Canonical-digits LSD linear representation characterization**: for `2 ≤ k`, `f : ℕ → ℤ` is
`(ℤ, k)`-regular iff some `L : TauCeti.LinearRep k d ℤ` evaluates canonical base-`k` digits
`(Nat.digits k n).map (Fin.ofNat k)` (LSD-first) to `f n` for all `n : ℕ`. -/
theorem isKRegular_int_iff_exists_lsd_linearRep {k : ℕ} [NeZero k] (hk : 2 ≤ k) {f : ℕ → ℤ} :
    IsKRegular ℤ k f ↔
      ∃ (d : ℕ) (L : TauCeti.LinearRep k d ℤ),
        ∀ n : ℕ, f n = L.eval ((Nat.digits k n).map (Fin.ofNat k)) := by
  rw [isKRegular_int_iff_exists_fg_submodule]
  refine ⟨fun hM ↦ ?_, lsd_linearRep_imp_exists_fg_submodule hk⟩
  obtain ⟨d, L, hword⟩ := exists_fg_submodule_imp_all_words_lsd hM
  exact ⟨d, L, fun n ↦ by rw [hword, Nat.map_val_map_ofNat_digits hk, Nat.ofDigits_digits]⟩

/-- **Equivalence of `(ℤ, k)`-regularity and MSD-first `k`-regularity**: for `2 ≤ k` and any
`f : ℕ → ℤ`, Allouche–Shallit kernel finiteness `IsKRegular ℤ k f` holds if and only if
`TauCeti.IsRegularSeq k f` holds. -/
theorem isKRegular_int_iff_isRegularSeq {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℤ} :
    IsKRegular ℤ k f ↔ TauCeti.IsRegularSeq k f := by
  rw [isKRegular_int_iff_exists_all_words_lsd_linearRep hk, TauCeti.isRegularSeq_iff]
  constructor
  · rintro ⟨d, L, hL⟩
    refine ⟨d, linearRepTranspose L, fun z ↦ ?_⟩
    rw [eval_linearRepTranspose, hL, List.map_reverse]
  · rintro ⟨d, L, hL⟩
    refine ⟨d, linearRepTranspose L, fun x ↦ ?_⟩
    rw [eval_linearRepTranspose, hL, List.map_reverse, List.reverse_reverse]

end LinearRepBridge

/-! ### 2. Charlier–Rampersad–Shallit Multi-Track Fiber-Counting Theorem -/

section CountingDFA

private def zipSnoc {k m : ℕ} (x : List (Fin m → Fin k)) (y : List (Fin k)) :
    List (Fin (m + 1) → Fin k) :=
  List.zipWith (fun (a : Fin m → Fin k) (b : Fin k) ↦
    (Fin.snoc a b : Fin (m + 1) → Fin k)) x y

private lemma zipSnoc_nil_nil {k m : ℕ} :
    zipSnoc (k := k) (m := m) [] [] = [] :=
  rfl

private lemma zipSnoc_cons_cons {k m : ℕ} (a : Fin m → Fin k) (x : List (Fin m → Fin k))
    (b : Fin k) (y : List (Fin k)) :
    zipSnoc (a :: x) (b :: y) = (Fin.snoc a b : Fin (m + 1) → Fin k) :: zipSnoc x y :=
  rfl

private def zeroExtendSnoc (k m : ℕ) (hk : 2 ≤ k) (u : Fin m → ℕ) :
    List (Fin (m + 1) → Fin k) :=
  have : NeZero k := ⟨by omega⟩
  (parallelDigits k hk u).map fun (a : Fin m → Fin k) ↦
    (Fin.snoc a (0 : Fin k) : Fin (m + 1) → Fin k)

private lemma map_coord_zipSnoc {k m : ℕ} (x : List (Fin m → Fin k)) (y : List (Fin k))
    (hxy : x.length = y.length) :
    (∀ j : Fin m,
      (zipSnoc x y).map (fun c : Fin (m + 1) → Fin k ↦ (c j.castSucc).val) =
        x.map fun a ↦ (a j).val) ∧
      (zipSnoc x y).map (fun c : Fin (m + 1) → Fin k ↦ (c (Fin.last m)).val) =
        y.map Fin.val := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [zipSnoc]
    | cons _ _ => simp at hxy
  | cons a x ih =>
    cases y with
    | nil => simp at hxy
    | cons b y =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy
      obtain ⟨ihj, ihl⟩ := ih y hxy
      exact ⟨fun j ↦ by simp [zipSnoc_cons_cons, ihj j], by simp [zipSnoc_cons_cons, ihl]⟩

private lemma tupleOfDigits_append_zeroExtendSnoc {k m : ℕ} (hk : 2 ≤ k)
    (w₀ : List (Fin (m + 1) → Fin k)) (u : Fin m → ℕ) :
    tupleOfDigits k (w₀ ++ zeroExtendSnoc k m hk u) =
      Fin.snoc
        (fun j : Fin m ↦
          Nat.ofDigits k (w₀.map fun a ↦ (a j.castSucc).val) + k ^ w₀.length * u j)
        (Nat.ofDigits k (w₀.map fun a ↦ (a (Fin.last m)).val)) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hlast_zero :
        ((zeroExtendSnoc k m hk u).map fun c : Fin (m + 1) → Fin k ↦ (c (Fin.last m)).val) =
          List.replicate (parallelDigits k hk u).length 0 := by
      simp only [zeroExtendSnoc, List.map_map, Function.comp_def, Fin.snoc_last,
        Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.map_const']
    simp only [tupleOfDigits_def, List.map_append, hlast_zero,
      Nat.ofDigits_append_replicate_zero, Fin.snoc_last]
  · intro j
    have hj_high : tupleOfDigits k (parallelDigits k hk u) j = u j :=
      congrFun (tupleOfDigits_parallelDigits hk u) j
    have hmap_high :
        ((zeroExtendSnoc k m hk u).map fun c : Fin (m + 1) → Fin k ↦ (c j.castSucc).val) =
          (parallelDigits k hk u).map fun a ↦ (a j).val := by
      simp [zeroExtendSnoc, List.map_map, Function.comp_def]
    simp only [tupleOfDigits_def, List.map_append, hmap_high, Fin.snoc_castSucc]
    rw [Nat.ofDigits_append, List.length_map]
    simpa [tupleOfDigits_def] using
      congrArg (Nat.ofDigits k (w₀.map fun a ↦ (a j.castSucc).val) + k ^ w₀.length * ·) hj_high

private lemma tupleOfDigits_zipSnoc_append {k m : ℕ} (hk : 2 ≤ k)
    (x : List (Fin m → Fin k)) (y : List (Fin k)) (hx : x.length = y.length) (u : Fin m → ℕ) :
    tupleOfDigits k (zipSnoc x y ++ zeroExtendSnoc k m hk u) =
      Fin.snoc (fun j : Fin m ↦
        Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ x.length * u j)
        (Nat.ofDigits k (y.map Fin.val)) := by
  obtain ⟨hmap_j, hmap_last⟩ := map_coord_zipSnoc x y hx
  have hlen : (zipSnoc x y).length = x.length := by simp [zipSnoc, hx]
  rw [tupleOfDigits_append_zeroExtendSnoc hk, hlen, hmap_last]
  congr 1
  funext j
  rw [hmap_j j]

private def tailTupleSet (k m : ℕ) (hk : 2 ≤ k) {σ : Type*}
    (M : DFA (Fin (m + 1) → Fin k) σ) (q : σ) : Set (Fin m → ℕ) :=
  {u : Fin m → ℕ | M.evalFrom q (zeroExtendSnoc k m hk u) ∈ M.accept}

private lemma mem_tailTupleSet_iff_eval_snoc {k m : ℕ} (hk : 2 ≤ k) {σ : Type*}
    (M : DFA (Fin (m + 1) → Fin k) σ) {R : (Fin (m + 1) → ℕ) → Prop}
    (hM : ∀ w : List (Fin (m + 1) → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w))
    (n : ℕ) {x : List (Fin m → Fin k)}
    (hx : x.length = ((Nat.digits k n).map (@Fin.ofNat k ⟨by omega⟩)).length) (u : Fin m → ℕ) :
    u ∈ tailTupleSet k m hk M
        (M.eval (zipSnoc x ((Nat.digits k n).map (@Fin.ofNat k ⟨by omega⟩)))) ↔
      R (Fin.snoc (fun j : Fin m ↦
        Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ x.length * u j) n) := by
  have : NeZero k := ⟨by omega⟩
  let y := (Nat.digits k n).map (Fin.ofNat k)
  let wLow := zipSnoc x y
  let wHigh := zeroExtendSnoc k m hk u
  have hacc : wLow ++ wHigh ∈ M.accepts ↔ M.evalFrom (M.eval wLow) wHigh ∈ M.accept := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  have hy_val : Nat.ofDigits k (y.map Fin.val) = n := by
    rw [show y.map Fin.val = Nat.digits k n from Nat.map_val_map_ofNat_digits hk n,
      Nat.ofDigits_digits]
  rw [tailTupleSet, Set.mem_ofPred_eq, ← hacc, hM,
    tupleOfDigits_zipSnoc_append hk x y hx u, hy_val]

private lemma finite_tailTupleSet_of_mem_range_eval {k m : ℕ} (hk : 2 ≤ k)
    {σ : Type*} (M : DFA (Fin (m + 1) → Fin k) σ) {R : (Fin (m + 1) → ℕ) → Prop}
    (hM : ∀ w : List (Fin (m + 1) → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w))
    (hfin : ∀ n, {u : Fin m → ℕ | R (Fin.snoc u n)}.Finite) {q : σ}
    (hq : q ∈ Set.range M.eval) :
    (tailTupleSet k m hk M q).Finite := by
  obtain ⟨w₀, rfl⟩ := hq
  let r₀ : Fin m → ℕ := fun j ↦ Nat.ofDigits k (w₀.map fun a ↦ (a j.castSucc).val)
  let n₀ : ℕ := Nat.ofDigits k (w₀.map fun a ↦ (a (Fin.last m)).val)
  let φ : (Fin m → ℕ) → (Fin m → ℕ) := fun u j ↦ r₀ j + k ^ w₀.length * u j
  have hφ_inj : Function.Injective φ := by
    intro u₁ u₂ hu
    funext j
    have hpow : 0 < k ^ w₀.length := pow_pos (by omega) _
    exact Nat.eq_of_mul_eq_mul_left hpow (Nat.add_left_cancel (congrFun hu j))
  refine Set.Finite.of_finite_image (f := φ) (s := tailTupleSet k m hk M (M.eval w₀)) ?_
    hφ_inj.injOn
  refine (hfin n₀).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  have hacc : w₀ ++ zeroExtendSnoc k m hk u ∈ M.accepts := by
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    exact hu
  have hR := (hM (w₀ ++ zeroExtendSnoc k m hk u)).mp hacc
  rwa [tupleOfDigits_append_zeroExtendSnoc hk w₀ u] at hR

private lemma prod_map_dfaCount_snoc {k m : ℕ} {σ : Type*} [Fintype σ]
    (M : DFA (Fin (m + 1) → Fin k) σ) (e : σ ≃ Fin (Fintype.card σ))
    (μ : Fin k → Matrix (Fin (Fintype.card σ)) (Fin (Fintype.card σ)) ℤ)
    (hμ : ∀ (c : Fin k) (s s' : σ),
      μ c (e s) (e s') = by
        classical
        exact ((Finset.univ.filter fun a : Fin m → Fin k ↦
          M.step s (Fin.snoc a c) = s').card : ℤ))
    (y : List (Fin k)) (s s' : σ) :
    (y.map μ).prod (e s) (e s') = by
      classical
      exact ((Finset.univ.filter fun f : Fin y.length → (Fin m → Fin k) ↦
        M.evalFrom s (zipSnoc (List.ofFn f) y) = s').card : ℤ) := by
  classical
  induction y generalizing s with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    by_cases hs : s = s'
    · subst hs; simp [zipSnoc_nil_nil]
    · have hes : e s ≠ e s' := fun h ↦ hs (e.injective h)
      simp [hes, hs, zipSnoc_nil_nil]
  | cons c y ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    rw [Fintype.sum_equiv e.symm _ (fun q : σ ↦ μ c (e s) (e q) * (y.map μ).prod (e q) (e s'))
      fun _ ↦ by simp]
    simp_rw [hμ c s, ih _]
    have hsplit : (Finset.univ.filter fun f : Fin (c :: y).length → (Fin m → Fin k) ↦
          M.evalFrom s (zipSnoc (List.ofFn f) (c :: y)) = s').card =
        ∑ q : σ,
          (Finset.univ.filter fun a : Fin m → Fin k ↦ M.step s (Fin.snoc a c) = q).card *
            (Finset.univ.filter fun g : Fin y.length → (Fin m → Fin k) ↦
              M.evalFrom q (zipSnoc (List.ofFn g) y) = s').card := by
      -- Step 1: Decompose `Fin (c :: y).length → _` into head digit tuple and tail.
      let eqv : (Fin (c :: y).length → (Fin m → Fin k)) ≃
          (Fin m → Fin k) × (Fin y.length → (Fin m → Fin k)) :=
        { toFun := fun f ↦ (f 0, Fin.tail f)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ by ext i; cases i using Fin.cases <;> rfl
          right_inv := fun ⟨a, g⟩ ↦ by ext <;> rfl }
      have hcard_eq : (Finset.univ.filter fun f : Fin (c :: y).length → (Fin m → Fin k) ↦
            M.evalFrom s (zipSnoc (List.ofFn f) (c :: y)) = s').card =
          (Finset.univ.filter fun p : (Fin m → Fin k) × (Fin y.length → (Fin m → Fin k)) ↦
            M.evalFrom (M.step s (Fin.snoc p.1 c))
              (zipSnoc (List.ofFn p.2) y) = s').card := by
        refine Finset.card_bij (fun f _ ↦ eqv f) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_succ,
            zipSnoc_cons_cons, DFA.evalFrom_cons] at hf ⊢
          exact hf
        · intro f₁ _ f₂ _ h
          exact eqv.injective h
        · intro ⟨a, g⟩ hp
          refine ⟨eqv.symm (a, g), ?_, eqv.apply_symm_apply _⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.ofFn_succ,
            zipSnoc_cons_cons, DFA.evalFrom_cons] at hp ⊢
          simpa [eqv] using hp
      -- Step 2: Sum fiberwise over the intermediate state `q` reached after the first digit.
      rw [hcard_eq, Finset.card_eq_sum_card_fiberwise
          (f := fun p : (Fin m → Fin k) × (Fin y.length → (Fin m → Fin k)) ↦
            M.step s (Fin.snoc p.1 c))
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hprod : Finset.filter
            (fun p : (Fin m → Fin k) × (Fin y.length → (Fin m → Fin k)) ↦
              M.step s (Fin.snoc p.1 c) = q)
            (Finset.univ.filter fun p : (Fin m → Fin k) × (Fin y.length → (Fin m → Fin k)) ↦
              M.evalFrom (M.step s (Fin.snoc p.1 c))
                (zipSnoc (List.ofFn p.2) y) = s') =
          (Finset.univ.filter fun a : Fin m → Fin k ↦ M.step s (Fin.snoc a c) = q) ×ˢ
            (Finset.univ.filter fun g : Fin y.length → (Fin m → Fin k) ↦
              M.evalFrom q (zipSnoc (List.ofFn g) y) = s') := by
        ext ⟨a, g⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        exact ⟨fun ⟨heval, hq⟩ ↦ ⟨hq, hq ▸ heval⟩, fun ⟨hq, heval⟩ ↦ ⟨hq.symm ▸ heval, hq⟩⟩
      rw [hprod, Finset.card_product]
    push_cast [hsplit]
    rfl

private lemma ofDigits_map_coord_lt_pow {k m L : ℕ} (hk : 2 ≤ k)
    (x : List (Fin m → Fin k)) (hxlen : x.length = L) (j : Fin m) :
    Nat.ofDigits k (x.map fun a ↦ (a j).val) < k ^ L := by
  have hlm : (x.map fun a : Fin m → Fin k ↦ (a j).val).length = L := by
    rw [List.length_map, hxlen]
  rw [← hlm]
  exact Nat.ofDigits_lt_base_pow_length (by omega) fun a ha ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact (b j).isLt

private lemma parallelDigitsPadded_ofDigits {k m L : ℕ} (hk : 2 ≤ k)
    (x : List (Fin m → Fin k)) (hxlen : x.length = L) :
    parallelDigitsPadded k hk L (fun j : Fin m ↦ Nat.ofDigits k (x.map fun a ↦ (a j).val)) =
      x := by
  let y := parallelDigitsPadded k hk L (fun j : Fin m ↦ Nat.ofDigits k (x.map fun a ↦ (a j).val))
  have hylen : y.length = x.length := by simp [y, hxlen]
  have hlt := ofDigits_map_coord_lt_pow hk x hxlen
  have htu : tupleOfDigits k y = fun j : Fin m ↦ Nat.ofDigits k (x.map fun a ↦ (a j).val) :=
    tupleOfDigits_parallelDigitsPadded hk ((parallelDigitsLen_le_iff_lt_pow hk).mpr hlt)
  have hmap_eq : ∀ j : Fin m,
      (y.map fun a ↦ (a j).val) = x.map fun a ↦ (a j).val := fun j ↦ by
    refine Nat.injOn_ofDigits (by omega : 1 < k) L ?_ ?_ ?_
    · exact ⟨by simp [y], fun a ha ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact (b j).isLt⟩
    · exact ⟨by rw [List.length_map, hxlen], fun a ha ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact (b j).isLt⟩
    · exact congrFun htu j
  refine List.ext_getElem hylen fun i hi1 hi2 ↦ ?_
  funext j
  have hc := congrArg (fun l : List ℕ ↦ l[i]?) (hmap_eq j)
  have hi_y : i < (y.map fun a : Fin m → Fin k ↦ (a j).val).length := by
    rw [List.length_map]; exact hi1
  have hi_x : i < (x.map fun a : Fin m → Fin k ↦ (a j).val).length := by
    rw [List.length_map]; exact hi2
  rw [List.getElem?_eq_getElem hi_y, List.getElem?_eq_getElem hi_x] at hc
  exact Fin.ext (by simpa [List.getElem_map] using Option.some.inj hc)

private def dfaSnocPrefixEquiv {k m : ℕ} {σ : Type*} (M : DFA (Fin (m + 1) → Fin k) σ)
    (y : List (Fin k)) (q : σ) :
    {f : Fin y.length → (Fin m → Fin k) //
        M.evalFrom M.start (zipSnoc (List.ofFn f) y) = q} ≃
      {x : List (Fin m → Fin k) // x.length = y.length ∧ M.eval (zipSnoc x y) = q} where
  toFun := fun ⟨f, hf⟩ ↦ ⟨List.ofFn f, List.length_ofFn, hf⟩
  invFun := fun ⟨x, hxlen, hx⟩ ↦
    ⟨fun j ↦ x[j.val]'(by rw [hxlen]; exact j.isLt), by
      have hof : List.ofFn (fun j : Fin y.length ↦ x[j.val]'(by rw [hxlen]; exact j.isLt)) = x := by
        apply List.ext_getElem (by simp [hxlen]); intro j _ _; simp
      rw [hof]; exact hx⟩
  left_inv := fun ⟨_, _⟩ ↦ by ext i; simp
  right_inv := fun ⟨x, hxlen, _⟩ ↦ by
    apply Subtype.ext; apply List.ext_getElem (by simp [hxlen]); intro j _ _; simp

/-- **Charlier–Rampersad–Shallit counting theorem (multi-track `(ℤ, k)`-regular form)**: if `2 ≤ k`
and a finite-state `DFA` over `Fin (m + 1) → Fin k` recognizes `R : (Fin (m + 1) → ℕ) → Prop` on
least-significant-digit-first parallel base-`k` expansions such that
`{u : Fin m → ℕ | R (Fin.snoc u n)}` is finite for every `n : ℕ`, then
`n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ)` satisfies `IsKRegular ℤ k`. -/
theorem isKRegular_ncard_of_dfa_snoc {k m : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin (m + 1) → Fin k) σ) {R : (Fin (m + 1) → ℕ) → Prop}
    (hM : ∀ w : List (Fin (m + 1) → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w))
    (hfin : ∀ n, {u : Fin m → ℕ | R (Fin.snoc u n)}.Finite) :
    IsKRegular ℤ k fun n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) := by
  classical
  have : NeZero k := ⟨by omega⟩
  -- Step 1: Build the linear representation `(v, μ, w)` on `Fin (Fintype.card σ)` from `M`.
  have := Fintype.ofFinite σ
  let d : ℕ := Fintype.card σ
  let e : σ ≃ Fin d := Fintype.equivFin σ
  let v : Fin d → ℤ := Pi.single (e M.start) 1
  let μ : Fin k → Matrix (Fin d) (Fin d) ℤ := fun c ↦
    Matrix.of fun i j ↦
      ((Finset.univ.filter fun a : Fin m → Fin k ↦
        M.step (e.symm i) (Fin.snoc a c) = e.symm j).card : ℤ)
  let w : Fin d → ℤ := fun i ↦
    if e.symm i ∈ Set.range M.eval then ((tailTupleSet k m hk M (e.symm i)).ncard : ℤ) else 0
  have hμ : ∀ (c : Fin k) (s s' : σ),
      μ c (e s) (e s') =
        ((Finset.univ.filter fun a : Fin m → Fin k ↦ M.step s (Fin.snoc a c) = s').card : ℤ) :=
    fun c s s' ↦ by simp [μ]
  rw [isKRegular_int_iff_exists_lsd_linearRep hk]
  refine ⟨d, ⟨v, μ, w⟩, fun n ↦ ?_⟩
  -- Step 2: Partition the `n`-fiber of `R` across states `q : σ` via mod-`k ^ L` splitting.
  let y : List (Fin k) := (Nat.digits k n).map (Fin.ofNat k)
  let L : ℕ := y.length
  let A : σ → Type _ := fun q ↦
    {x : List (Fin m → Fin k) // x.length = L ∧ M.eval (zipSnoc x y) = q}
  let B : σ → Type _ := fun q ↦ {u : Fin m → ℕ // u ∈ tailTupleSet k m hk M q}
  have hA_fin : ∀ q : σ, Finite (A q) := fun q ↦
    Finite.of_injective (fun a : A q ↦
        (fun j : Fin L ↦ a.val[j.val]'(by rw [a.property.1]; exact j.isLt)))
      fun a₁ a₂ h ↦ Subtype.ext <| List.ext_getElem
          (a₁.property.1.trans a₂.property.1.symm) fun j hj₁ _ ↦
        congrFun h ⟨j, a₁.property.1 ▸ hj₁⟩
  have hAB_fin : ∀ q : σ, Finite (A q × B q) := fun q ↦ by
    by_cases hq : q ∈ Set.range M.eval
    · have hB_fin : Finite (B q) :=
        (finite_tailTupleSet_of_mem_range_eval hk M hM hfin hq).to_subtype
      exact inferInstance
    · have hA_empty : IsEmpty (A q) := ⟨fun ⟨x, _, hf⟩ ↦ hq ⟨_, hf⟩⟩
      exact inferInstance
  let fibEquiv : {u : Fin m → ℕ // R (Fin.snoc u n)} ≃ Σ q : σ, A q × B q :=
    { toFun := fun ⟨u, _⟩ ↦
        let r : Fin m → ℕ := fun j ↦ u j % k ^ L
        let t : Fin m → ℕ := fun j ↦ u j / k ^ L
        let x : List (Fin m → Fin k) := parallelDigitsPadded k hk L r
        have hxlen : x.length = L := length_parallelDigitsPadded k hk L r
        let q := M.eval (zipSnoc x y)
        have hm : t ∈ tailTupleSet k m hk M q := by
          rw [mem_tailTupleSet_iff_eval_snoc hk M hM n hxlen]
          have hr_lt : parallelDigitsLen k r ≤ L :=
            (parallelDigitsLen_le_iff_lt_pow hk).mpr fun j ↦ Nat.mod_lt (u j) (pow_pos (by omega) L)
          have hr_dec : tupleOfDigits k x = r := tupleOfDigits_parallelDigitsPadded hk hr_lt
          have hval : (fun j : Fin m ↦
              Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ x.length * t j) = u := by
            funext j
            have hxj := congrFun hr_dec j
            change Nat.ofDigits k (x.map fun a ↦ (a j).val) = r j at hxj
            rw [hxlen, hxj, mul_comm (k ^ L) (t j)]
            exact Nat.mod_add_div' (u j) (k ^ L)
          rwa [hval]
        ⟨q, ⟨x, hxlen, rfl⟩, ⟨t, hm⟩⟩
      invFun := fun ⟨_, ⟨x, hxlen, hxq⟩, ⟨t, hm⟩⟩ ↦
        have hR : R (Fin.snoc (fun j : Fin m ↦
            Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j) n) := by
          rw [← hxq] at hm
          simpa [hxlen] using (mem_tailTupleSet_iff_eval_snoc hk M hM n hxlen t).mp hm
        ⟨fun j : Fin m ↦ Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j, hR⟩
      left_inv := fun ⟨u, _⟩ ↦ by
        ext j; dsimp only
        have hr_lt : parallelDigitsLen k (fun j ↦ u j % k ^ L) ≤ L :=
          (parallelDigitsLen_le_iff_lt_pow hk).mpr fun j ↦ Nat.mod_lt (u j) (pow_pos (by omega) L)
        have hxj := congrFun (tupleOfDigits_parallelDigitsPadded hk hr_lt) j
        change Nat.ofDigits k ((parallelDigitsPadded k hk L fun j ↦ u j % k ^ L).map fun a ↦
          (a j).val) = u j % k ^ L at hxj
        rw [hxj, mul_comm (k ^ L)]
        exact Nat.mod_add_div' (u j) (k ^ L)
      right_inv := fun ⟨q, ⟨x, hxlen, hxq⟩, ⟨t, hm⟩⟩ ↦ by
        have hlt := ofDigits_map_coord_lt_pow hk x hxlen
        have hmod : (fun j : Fin m ↦
            (Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j) % k ^ L) =
            fun j ↦ Nat.ofDigits k (x.map fun a ↦ (a j).val) := funext fun j ↦ by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt j)]
        have hdiv : (fun j : Fin m ↦
            (Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j) / k ^ L) = t := by
          funext j
          rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) L), Nat.div_eq_of_lt (hlt j), zero_add]
        have hx' : parallelDigitsPadded k hk L
            (fun j ↦ (Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j) % k ^ L) = x := by
          rw [hmod]; exact parallelDigitsPadded_ofDigits hk x hxlen
        have hq' : M.eval (zipSnoc (parallelDigitsPadded k hk L
            (fun j ↦ (Nat.ofDigits k (x.map fun a ↦ (a j).val) + k ^ L * t j) % k ^ L)) y) =
            q := by rw [hx', hxq]
        refine Sigma.ext hq' ?_
        have hpair : ∀ (q₁ q₂ : σ), q₁ = q₂ →
            ∀ (a₁ : A q₁) (b₁ : B q₁) (a₂ : A q₂) (b₂ : B q₂),
              a₁.val = a₂.val → b₁.val = b₂.val →
              (⟨a₁, b₁⟩ : A q₁ × B q₁) ≍ (⟨a₂, b₂⟩ : A q₂ × B q₂) := by
          rintro _ _ rfl ⟨_, _, _⟩ ⟨_, _⟩ ⟨_, _, _⟩ ⟨_, _⟩ rfl rfl; rfl
        exact hpair _ q hq' _ _ ⟨x, hxlen, hxq⟩ ⟨t, hm⟩ hx' hdiv }
  -- Step 3: Express the fiber cardinality as `∑ q, Nat.card (A q) * w (e q)`.
  have hncard : ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) =
      ∑ q : σ, (Nat.card (A q) : ℤ) * w (e q) := by
    rw [Set.ncard_ofPred, Nat.card_congr fibEquiv, Nat.card_sigma]; push_cast
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Nat.card_prod, Nat.cast_mul]
    by_cases hA : Nonempty (A q)
    · obtain ⟨_, _, hx₀⟩ := hA
      have hq_reach : q ∈ Set.range M.eval := ⟨_, hx₀⟩
      have hw_eq : w (e q) = ((tailTupleSet k m hk M q).ncard : ℤ) := by
        dsimp only [w]; rw [Equiv.symm_apply_apply, ite_eq_left_iff.mpr fun h ↦ absurd hq_reach h]
      rw [hw_eq, Nat.card_coe_set_eq]
    · have hA_empty : IsEmpty (A q) := not_nonempty_iff.mp hA
      have hcard0 : Nat.card (A q) = 0 := @Nat.card_of_isEmpty _ hA_empty
      rw [hcard0]; simp
  -- Step 4: Match `Nat.card (A q)` with the matrix product `(y.map μ).prod (e M.start) (e q)`.
  change ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) = (TauCeti.LinearRep.mk v μ w).eval y
  rw [hncard, TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct]
  dsimp only [v]
  rw [Matrix.single_one_vecMul, dotProduct]
  symm
  rw [Fintype.sum_equiv e.symm _ (fun q : σ ↦ (y.map μ).prod (e M.start) (e q) * w (e q))
    (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hwm := prod_map_dfaCount_snoc M e μ hμ y M.start q
  have hcardA : (Nat.card (A q) : ℤ) =
      ((Finset.univ.filter fun f : Fin L → (Fin m → Fin k) ↦
        M.evalFrom M.start (zipSnoc (List.ofFn f) y) = q).card : ℤ) := by
    rw [← Nat.card_congr (dfaSnocPrefixEquiv M y q), ← Set.ncard_ofPred,
      Set.ncard_eq_toFinset_card']
    congr 2; ext f; simp
  rw [hwm, ← hcardA]

/-- **Charlier–Rampersad–Shallit counting theorem (MSD-first `TauCeti.IsRegularSeq` form)**. -/
theorem isRegularSeq_ncard_of_dfa_snoc {k m : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin (m + 1) → Fin k) σ) {R : (Fin (m + 1) → ℕ) → Prop}
    (hM : ∀ w : List (Fin (m + 1) → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w))
    (hfin : ∀ n, {u : Fin m → ℕ | R (Fin.snoc u n)}.Finite) :
    TauCeti.IsRegularSeq k fun n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) :=
  (isKRegular_int_iff_isRegularSeq hk).mp (isKRegular_ncard_of_dfa_snoc hk M hM hfin)

/-- **Charlier–Rampersad–Shallit counting theorem for `k`-automatic relations (`IsKRegular`)**. -/
theorem IsAutomaticRel.isKRegular_ncard {k m : ℕ} (hk : 2 ≤ k)
    {R : (Fin (m + 1) → ℕ) → Prop} (hR : IsAutomaticRel k R)
    (hfin : ∀ n, {u : Fin m → ℕ | R (Fin.snoc u n)}.Finite) :
    IsKRegular ℤ k fun n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) := by
  obtain ⟨_, σ, _, M, hM⟩ := hR
  exact isKRegular_ncard_of_dfa_snoc hk M hM hfin

/-- **Charlier–Rampersad–Shallit counting theorem for `k`-automatic relations (`IsRegularSeq`)**. -/
theorem IsAutomaticRel.isRegularSeq_ncard {k m : ℕ} (hk : 2 ≤ k)
    {R : (Fin (m + 1) → ℕ) → Prop} (hR : IsAutomaticRel k R)
    (hfin : ∀ n, {u : Fin m → ℕ | R (Fin.snoc u n)}.Finite) :
    TauCeti.IsRegularSeq k fun n ↦ ({u : Fin m → ℕ | R (Fin.snoc u n)}.ncard : ℤ) :=
  (isKRegular_int_iff_isRegularSeq hk).mp (IsAutomaticRel.isKRegular_ncard hk hR hfin)

private lemma isKRegular_ncard_of_fin_two {k : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin 2 → Fin k) σ) {R : (Fin 2 → ℕ) → Prop}
    (hM : ∀ w : List (Fin 2 → Fin k), w ∈ M.accepts ↔ R (tupleOfDigits k w))
    {P : ℕ → ℕ → Prop} (hsnoc : ∀ (u : Fin 1 → ℕ) (n : ℕ), R (Fin.snoc u n) ↔ P (u 0) n)
    (hfin : ∀ n, {i : ℕ | P i n}.Finite) :
    IsKRegular ℤ k fun n ↦ ({i : ℕ | P i n}.ncard : ℤ) := by
  let e : (Fin 1 → ℕ) ≃ ℕ :=
    { toFun := fun u ↦ u 0
      invFun := fun i _ ↦ i
      left_inv := fun u ↦ funext fun j ↦ by fin_cases j; rfl
      right_inv := fun _ ↦ rfl }
  have hfin' : ∀ n, {u : Fin 1 → ℕ | R (Fin.snoc u n)}.Finite := fun n ↦ by
    refine Set.Finite.of_finite_image (f := e) (s := {u : Fin 1 → ℕ | R (Fin.snoc u n)}) ?_
      e.injective.injOn
    refine (hfin n).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hsnoc u n).mp hu
  have hreg := isKRegular_ncard_of_dfa_snoc (m := 1) hk M hM hfin'
  have heq : (fun n ↦ ({u : Fin 1 → ℕ | R (Fin.snoc u n)}.ncard : ℤ)) =
      fun n ↦ ({i : ℕ | P i n}.ncard : ℤ) := by
    funext n
    congr 1
    let eqv : {u : Fin 1 → ℕ // R (Fin.snoc u n)} ≃ {i : ℕ // P i n} :=
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u 0, (hsnoc u n).mp hu⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, (hsnoc (fun _ ↦ i) n).mpr hi⟩
        left_inv := fun ⟨u, _⟩ ↦ by ext j; fin_cases j; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Set.ncard_ofPred, Set.ncard_ofPred, Nat.card_congr eqv]
  exact heq ▸ hreg

/-- **Charlier–Rampersad–Shallit counting theorem (binary DFA `IsKRegular` form)**. -/
theorem isKRegular_ncard_of_dfa {k : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin 2 → Fin k) σ) {R : ℕ → ℕ → Prop}
    (hM : ∀ w : List (Fin 2 → Fin k),
      w ∈ M.accepts ↔
        R (Nat.ofDigits k (w.map fun a ↦ (a 0).val))
          (Nat.ofDigits k (w.map fun a ↦ (a 1).val)))
    (hfin : ∀ n, {i : ℕ | R i n}.Finite) :
    IsKRegular ℤ k fun n ↦ ({i : ℕ | R i n}.ncard : ℤ) := by
  let R' : (Fin 2 → ℕ) → Prop := fun x ↦ R (x 0) (x 1)
  have hM' : ∀ w : List (Fin 2 → Fin k), w ∈ M.accepts ↔ R' (tupleOfDigits k w) := fun w ↦ by
    simpa [R', tupleOfDigits_def] using hM w
  have hsnoc : ∀ (u : Fin 1 → ℕ) (n : ℕ), R' (Fin.snoc u n) ↔ R (u 0) n := fun u n ↦ by
    dsimp only [R']
    rw [Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  exact isKRegular_ncard_of_fin_two hk M hM' hsnoc hfin

/-- **Charlier–Rampersad–Shallit counting theorem (binary DFA `IsRegularSeq` form)**. -/
theorem isRegularSeq_ncard_of_dfa {k : ℕ} (hk : 2 ≤ k) {σ : Type*} [Finite σ]
    (M : DFA (Fin 2 → Fin k) σ) {R : ℕ → ℕ → Prop}
    (hM : ∀ w : List (Fin 2 → Fin k),
      w ∈ M.accepts ↔
        R (Nat.ofDigits k (w.map fun a ↦ (a 0).val))
          (Nat.ofDigits k (w.map fun a ↦ (a 1).val)))
    (hfin : ∀ n, {i : ℕ | R i n}.Finite) :
    TauCeti.IsRegularSeq k fun n ↦ ({i : ℕ | R i n}.ncard : ℤ) :=
  (isKRegular_int_iff_isRegularSeq hk).mp (isKRegular_ncard_of_dfa hk M hM hfin)

end CountingDFA

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for `IsAutomaticRel.isKRegular_ncard`: recognizing `i ≤ n` via `FO(ℕ, +)`
yields `(ℤ, 2)`-regularity of `n ↦ ({i : ℕ | i ≤ n}.ncard : ℤ) = n + 1`. -/
theorem isKRegular_ncard_le_two :
    IsKRegular ℤ 2 fun n ↦ ({i : ℕ | i ≤ n}.ncard : ℤ) := by
  obtain ⟨_, σ, _, M, hM⟩ := isAutomaticRel_le (k := 2) le_rfl
  have hsnoc : ∀ (u : Fin 1 → ℕ) (n : ℕ),
      (Fin.snoc u n : Fin 2 → ℕ) 0 ≤ (Fin.snoc u n : Fin 2 → ℕ) 1 ↔ u 0 ≤ n := fun u n ↦ by
    rw [Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  exact isKRegular_ncard_of_fin_two (k := 2) (R := fun x : Fin 2 → ℕ ↦ x 0 ≤ x 1)
    le_rfl M hM hsnoc Set.finite_le_nat

end Witnesses

end PaperLib.Computability.AutomaticSequence
