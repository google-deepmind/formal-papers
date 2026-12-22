module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Multi-Index Partial Derivatives on `ℂᵈ`

This module defines the mixed complex partial derivative operator $\partial^\alpha$
(`Complex.multiPartialDeriv`) on `(Fin d → ℂ) → ℂ` and establishes its algebraic, Leibniz,
product, dimension-reduction, and Cauchy–Taylor coefficient identities.

## Main declarations

* `Complex.multiPartialDeriv`, `Complex.multiPartialDeriv_def`, `Complex.multiPartialDeriv_zero`,
  `Complex.multiPartialDeriv_zero_fun`, `Complex.multiPartialDeriv_single`,
  `Complex.differentiable_multiPartialDeriv`, `Complex.multiPartialDeriv_add_index`,
  `Complex.multiPartialDeriv_add`, `Complex.multiPartialDeriv_const_smul`,
  `Complex.multiPartialDeriv_neg`, `Complex.multiPartialDeriv_sub`,
  `Complex.multiPartialDeriv_finsetSum`: mixed partial derivatives and linearity/composition.
* `Complex.multiIndexIic`, `Complex.multiPartialDeriv_mul`, `Complex.multiPartialDeriv_prod`,
  `Complex.multiPartialDeriv_fin_one`, `Complex.multiPartialDeriv_fin_two`,
  `Complex.multiPartialDeriv_monomial_zero`: multivariate Leibniz rule, separated products,
  1D/2D coordinate identities, and monomial evaluation.
* `Complex.multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff`,
  `Complex.hasSum_multiPartialDeriv_zero`: identification with `Complex.holomorphicTaylorCoeff`
  and global multivariate Taylor series on `ℂᵈ`.

## References

* Arindam Chakraborty, *Understanding Partial PT symmetry as weighted composition conjugation in
  Reproducing Kernel Hilbert Space :An application to non-hermitian Bose-Hubbard type
  Hamiltonian in Fock space*, arXiv:2012.14101 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Multi-Index Partial Derivatives on `ℂᵈ` -/

section MultiPartialDeriv

/-- The mixed complex partial derivative operator $\partial^\alpha$ on `(Fin d → ℂ) → ℂ`,
defined by folding `(TauCeti.partialDeriv j)^[α j]` over `j ∈ List.finRange d`. -/
noncomputable def multiPartialDeriv {d : ℕ} (α : Fin d → ℕ)
    (U : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ :=
  (List.finRange d).foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) U

/-- Definitional unfolding of `Complex.multiPartialDeriv`. -/
theorem multiPartialDeriv_def {d : ℕ} (α : Fin d → ℕ) (U : (Fin d → ℂ) → ℂ) :
    multiPartialDeriv α U =
      (List.finRange d).foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) U := by
  rw [multiPartialDeriv]

private noncomputable def foldPD {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    (U : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ :=
  l.foldr (fun j F ↦ (TauCeti.partialDeriv j)^[α j] F) U

private lemma iter_pd_zero {d : ℕ} (j : Fin d) (k : ℕ) :
    (TauCeti.partialDeriv j)^[k] (0 : (Fin d → ℂ) → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, TauCeti.partialDeriv_zero_fun]

private lemma iter_pd_comm {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U)
    (i j : Fin d) (k m : ℕ) :
    (TauCeti.partialDeriv i)^[k] ((TauCeti.partialDeriv j)^[m] U) =
      (TauCeti.partialDeriv j)^[m] ((TauCeti.partialDeriv i)^[k] U) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      TauCeti.iterate_partialDeriv_comm (TauCeti.differentiable_iterate_partialDeriv hU j m) i j k,
      ih]

private lemma diff_foldPD {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ) {U : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) : Differentiable ℂ (foldPD l α U) := by
  induction l with
  | nil => exact hU
  | cons j l ih => exact TauCeti.differentiable_iterate_partialDeriv ih j (α j)

private lemma foldPD_comm_iter {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ) {U : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) (i : Fin d) (k : ℕ) :
    foldPD l α ((TauCeti.partialDeriv i)^[k] U) = (TauCeti.partialDeriv i)^[k] (foldPD l α U) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change (TauCeti.partialDeriv j)^[α j] (foldPD l α _) = _
    rw [ih, iter_pd_comm (diff_foldPD l α hU) j i (α j) k]; rfl

/-- The zero multi-index partial derivative is the identity. -/
@[simp, grind =]
theorem multiPartialDeriv_zero {d : ℕ} (U : (Fin d → ℂ) → ℂ) :
    multiPartialDeriv (0 : Fin d → ℕ) U = U := by
  suffices ∀ l : List (Fin d), foldPD l 0 U = U from this (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons j l ih => change (TauCeti.partialDeriv j)^[0] (foldPD l 0 U) = U; simp [ih]

/-- Any multi-index partial derivative of the zero function is zero. -/
@[simp, grind =]
theorem multiPartialDeriv_zero_fun {d : ℕ} (α : Fin d → ℕ) :
    multiPartialDeriv α (0 : (Fin d → ℂ) → ℂ) = 0 := by
  suffices ∀ l : List (Fin d), foldPD l α 0 = 0 from this (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons j l ih => change (TauCeti.partialDeriv j)^[α j] (foldPD l α 0) = 0; rw [ih, iter_pd_zero]

/-- A single-coordinate `multiPartialDeriv` agrees with iterating `TauCeti.partialDeriv`. -/
@[simp]
theorem multiPartialDeriv_single {d : ℕ} (j : Fin d) (k : ℕ) (U : (Fin d → ℂ) → ℂ) :
    multiPartialDeriv (Pi.single j k) U = (TauCeti.partialDeriv j)^[k] U := by
  change foldPD (List.finRange d) (Pi.single j k) U = _
  suffices ∀ (l : List (Fin d)), l.Nodup → foldPD l (Pi.single j k) U =
      if j ∈ l then (TauCeti.partialDeriv j)^[k] U else U by
    simpa [List.mem_finRange] using this (List.finRange d) (List.nodup_finRange d)
  intro l hl
  induction l with
  | nil => simp [foldPD]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    change (TauCeti.partialDeriv i)^[(Pi.single j k : Fin d → ℕ) i]
      (foldPD l (Pi.single j k) U) = _
    rw [ih hl.2]
    by_cases hji : j = i
    · subst hji; simp [hl.1]
    · simp [hji]

/-- Every mixed partial derivative of an entire function on `ℂᵈ` is entire. -/
theorem differentiable_multiPartialDeriv {d : ℕ} (α : Fin d → ℕ) {U : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) : Differentiable ℂ (multiPartialDeriv α U) :=
  diff_foldPD (List.finRange d) α hU

/-- Mixed partial derivatives of an entire function compose additively in the multi-index. -/
theorem multiPartialDeriv_add_index {d : ℕ} (α β : Fin d → ℕ) {U : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) :
    multiPartialDeriv (α + β) U = multiPartialDeriv α (multiPartialDeriv β U) := by
  suffices ∀ l : List (Fin d), foldPD l (α + β) U = foldPD l α (foldPD l β U) from
    this (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons j l ih =>
    change (TauCeti.partialDeriv j)^[α j + β j] (foldPD l (α + β) U) =
      (TauCeti.partialDeriv j)^[α j] (foldPD l α ((TauCeti.partialDeriv j)^[β j] (foldPD l β U)))
    rw [ih, Function.iterate_add_apply, ← foldPD_comm_iter l α (diff_foldPD l β hU) j (β j)]

/-- `multiPartialDeriv α` is additive on entire functions. -/
theorem multiPartialDeriv_add {d : ℕ} (α : Fin d → ℕ) {U V : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) (hV : Differentiable ℂ V) :
    multiPartialDeriv α (U + V) = multiPartialDeriv α U + multiPartialDeriv α V := by
  suffices ∀ l : List (Fin d), foldPD l α (U + V) = foldPD l α U + foldPD l α V from
    this (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons j l ih =>
    change (TauCeti.partialDeriv j)^[α j] (foldPD l α (U + V)) =
      (TauCeti.partialDeriv j)^[α j] (foldPD l α U) + (TauCeti.partialDeriv j)^[α j] (foldPD l α V)
    rw [ih, TauCeti.iterate_partialDeriv_add (diff_foldPD l α hU) (diff_foldPD l α hV)]

/-- `multiPartialDeriv α` commutes with complex scalar multiplication. -/
@[simp]
theorem multiPartialDeriv_const_smul {d : ℕ} (α : Fin d → ℕ) (c : ℂ) (U : (Fin d → ℂ) → ℂ) :
    multiPartialDeriv α (c • U) = c • multiPartialDeriv α U := by
  suffices ∀ l : List (Fin d), foldPD l α (c • U) = c • foldPD l α U from this (List.finRange d)
  intro l; induction l with
  | nil => rfl
  | cons j l ih =>
    change (TauCeti.partialDeriv j)^[α j] (foldPD l α (c • U)) =
      c • (TauCeti.partialDeriv j)^[α j] (foldPD l α U)
    rw [ih, TauCeti.iterate_partialDeriv_const_smul]

/-- `multiPartialDeriv α` commutes with negation. -/
@[simp]
theorem multiPartialDeriv_neg {d : ℕ} (α : Fin d → ℕ) (U : (Fin d → ℂ) → ℂ) :
    multiPartialDeriv α (-U) = -multiPartialDeriv α U := by
  have h1 : -U = (-1 : ℂ) • U := by ext z; simp
  have h2 : -multiPartialDeriv α U = (-1 : ℂ) • multiPartialDeriv α U := by ext z; simp
  rw [h1, h2, multiPartialDeriv_const_smul]

/-- `multiPartialDeriv α` preserves subtraction of entire functions. -/
theorem multiPartialDeriv_sub {d : ℕ} (α : Fin d → ℕ) {U V : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) (hV : Differentiable ℂ V) :
    multiPartialDeriv α (U - V) = multiPartialDeriv α U - multiPartialDeriv α V := by
  rw [sub_eq_add_neg, multiPartialDeriv_add α hU hV.neg, multiPartialDeriv_neg, ← sub_eq_add_neg]

/-- `multiPartialDeriv α` distributes over finite sums of entire functions. -/
theorem multiPartialDeriv_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι) (α : Fin d → ℕ)
    {F : ι → (Fin d → ℂ) → ℂ} (hF : ∀ i ∈ s, Differentiable ℂ (F i)) :
    multiPartialDeriv α (∑ i ∈ s, F i) = ∑ i ∈ s, multiPartialDeriv α (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      multiPartialDeriv_add α (hF a (Finset.mem_insert_self a s))
        (Differentiable.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma iter_pd_mul {d : ℕ} (j : Fin d) (k : ℕ) {U V : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) (hV : Differentiable ℂ V) :
    (TauCeti.partialDeriv j)^[k] (U * V) =
      ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℕ) : ℂ) •
        ((TauCeti.partialDeriv j)^[i] U * (TauCeti.partialDeriv j)^[k - i] V) := by
  ext z
  have hiter : ∀ (m : ℕ) (W : (Fin d → ℂ) → ℂ), Differentiable ℂ W →
      (TauCeti.partialDeriv j)^[m] W z =
        iteratedDeriv m (fun s ↦ W (Function.update z j s)) (z j) := by
    intro m; induction m with
    | zero => intro W _; simp
    | succ m ih =>
      intro W hW
      rw [Function.iterate_succ_apply, ih _ (TauCeti.differentiable_partialDeriv hW j),
        iteratedDeriv_succ']
      congr 1; funext s
      rw [TauCeti.partialDeriv_eq_deriv_update (hW (Function.update z j s))]
      simp only [Function.update_idem, Function.update_self]
  have hslice : ∀ W : (Fin d → ℂ) → ℂ, Differentiable ℂ W →
      Differentiable ℂ (fun s ↦ W (Function.update z j s)) := fun W hW s ↦ by
    simpa only [Function.update_idem, Function.update_self] using
      (hW (Function.update z j s)).comp_update j
  rw [hiter k (U * V) (hU.mul hV)]
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (fun s ↦ U (Function.update z j s) * V (Function.update z j s)) =
      (fun s ↦ U (Function.update z j s)) * (fun s ↦ V (Function.update z j s)) from rfl,
    iteratedDeriv_mul ((hslice U hU).contDiff (n := k)).contDiffAt
      ((hslice V hV).contDiff (n := k)).contDiffAt]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hiter i U hU, hiter (k - i) V hV, mul_assoc]

/-- The finset of multi-indices `β : Fin d → ℕ` satisfying `β ≤ α` coordinatewise. -/
def multiIndexIic {d : ℕ} (α : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j ↦ Finset.range (α j + 1)

/-- Definitional unfolding of `Complex.multiIndexIic`. -/
theorem multiIndexIic_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexIic α = Fintype.piFinset fun j ↦ Finset.range (α j + 1) := by rw [multiIndexIic]

/-- Membership characterization of `Complex.multiIndexIic`. -/
@[simp, grind =]
theorem mem_multiIndexIic {d : ℕ} {α β : Fin d → ℕ} : β ∈ multiIndexIic α ↔ β ≤ α := by
  simp [multiIndexIic, Pi.le_def]

/-- **Multivariate Leibniz rule** for mixed partial derivatives of entire functions on `ℂᵈ`:
$$\partial^\alpha (U V) = \sum_{\beta \le \alpha} \Bigl(\prod_j \binom{\alpha_j}{\beta_j}\Bigr)
  (\partial^\beta U)(\partial^{\alpha - \beta} V).$$ -/
theorem multiPartialDeriv_mul {d : ℕ} (α : Fin d → ℕ) {U V : (Fin d → ℂ) → ℂ}
    (hU : Differentiable ℂ U) (hV : Differentiable ℂ V) :
    multiPartialDeriv α (U * V) =
      ∑ β ∈ multiIndexIic α, ((∏ j, (α j).choose (β j) : ℕ) : ℂ) •
        (multiPartialDeriv β U * multiPartialDeriv (α - β) V) := by
  classical
  have hfold_congr : ∀ (l' : List (Fin d)) (γ₁ γ₂ : Fin d → ℕ) (W : (Fin d → ℂ) → ℂ),
      (∀ i ∈ l', γ₁ i = γ₂ i) → foldPD l' γ₁ W = foldPD l' γ₂ W := by
    intro l' γ₁ γ₂ W hEq; induction l' with
    | nil => rfl
    | cons a t iht =>
      change (TauCeti.partialDeriv a)^[γ₁ a] (foldPD t γ₁ W) =
        (TauCeti.partialDeriv a)^[γ₂ a] (foldPD t γ₂ W)
      rw [hEq a List.mem_cons_self, iht fun i hi ↦ hEq i (List.mem_cons_of_mem a hi)]
  have hgen : ∀ (l : List (Fin d)), l.Nodup →
      foldPD l α (U * V) =
        ∑ β ∈ Fintype.piFinset (fun j : Fin d ↦ if j ∈ l then Finset.range (α j + 1) else {0}),
          ((∏ j ∈ l.toFinset, (α j).choose (β j) : ℕ) : ℂ) •
            (foldPD l β U * foldPD l (α - β) V) := by
    intro l hl; induction l with
    | nil =>
      have h0 : Fintype.piFinset (fun j : Fin d ↦ if j ∈ ([] : List (Fin d))
          then Finset.range (α j + 1) else {0}) = {0} := by ext β; simp [funext_iff]
      rw [h0]; simp [foldPD]
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      change (TauCeti.partialDeriv j)^[α j] (foldPD l α (U * V)) = _
      rw [ih hl.2]
      have hsum : ∀ (s : Finset (Fin d → ℕ)) (F : (Fin d → ℕ) → (Fin d → ℂ) → ℂ),
          (∀ β ∈ s, Differentiable ℂ (F β)) →
          (TauCeti.partialDeriv j)^[α j] (∑ β ∈ s, F β) =
            ∑ β ∈ s, (TauCeti.partialDeriv j)^[α j] (F β) := by
        intro s F hF; induction s using Finset.induction_on with
        | empty => simp [iter_pd_zero]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            TauCeti.iterate_partialDeriv_add (hF a (Finset.mem_insert_self a s))
              (Differentiable.sum fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)),
            ihs fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]
      rw [hsum _ _ (fun β _ ↦ ((diff_foldPD l β hU).mul (diff_foldPD l (α - β) hV)).const_smul _)]
      simp_rw [TauCeti.iterate_partialDeriv_const_smul,
        iter_pd_mul j (α j) (diff_foldPD l _ hU) (diff_foldPD l _ hV),
        Finset.smul_sum, smul_smul, Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ Function.update p.1 j p.2) ?_ ?_ ?_ ?_
      · rintro ⟨β, k⟩ hp
        simp only [Finset.mem_sigma, Fintype.mem_piFinset, List.mem_cons] at hp ⊢
        intro i; by_cases hij : i = j
        · subst hij; simp [hp.2]
        · simpa [hij] using hp.1 i
      · rintro ⟨β₁, k₁⟩ hp₁ ⟨β₂, k₂⟩ hp₂ hupd
        simp only [Finset.mem_sigma, Fintype.mem_piFinset] at hp₁ hp₂
        have hk : k₁ = k₂ := by simpa using congr_fun hupd j
        have hβ : β₁ = β₂ := by
          ext i; by_cases hij : i = j
          · subst hij; have h1 := hp₁.1 i; have h2 := hp₂.1 i
            simp only [hl.1, ↓reduceIte, Finset.mem_singleton] at h1 h2; rw [h1, h2]
          · simpa [hij] using congr_fun hupd i
        cases hk; cases hβ; rfl
      · intro γ hγ
        simp only [Fintype.mem_piFinset, List.mem_cons] at hγ
        refine ⟨⟨Function.update γ j 0, γ j⟩, ?_, by ext i; by_cases hij : i = j <;> simp [hij]⟩
        simp only [Finset.mem_sigma, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, by simpa using hγ j⟩
        by_cases hij : i = j
        · subst hij; simp [hl.1]
        · simpa [hij] using hγ i
      · rintro ⟨β, k⟩ _
        dsimp only
        have hj : j ∉ l.toFinset := by simpa using hl.1
        have hpeq : ∏ i ∈ l.toFinset, (α i).choose (Function.update β j k i) =
            ∏ i ∈ l.toFinset, (α i).choose (β i) := Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (fun h : i = j ↦ hj (h ▸ hi))]
        rw [List.toFinset_cons, Finset.prod_insert hj, Function.update_self, Nat.cast_mul,
          mul_comm, hpeq]
        congr 1
        change _ = (TauCeti.partialDeriv j)^[Function.update β j k j] (foldPD l _ U) *
          (TauCeti.partialDeriv j)^[(α - Function.update β j k) j] (foldPD l _ V)
        rw [Function.update_self, Pi.sub_apply, Function.update_self,
          hfold_congr l (Function.update β j k) β U fun i hi ↦
            Function.update_of_ne (fun h : i = j ↦ hl.1 (h ▸ hi)) k β,
          hfold_congr l (α - Function.update β j k) (α - β) V fun i hi ↦ by
            simp only [Pi.sub_apply, Function.update_of_ne (fun h : i = j ↦ hl.1 (h ▸ hi))]]
  have h := hgen (List.finRange d) (List.nodup_finRange d)
  have hS : Fintype.piFinset (fun j : Fin d ↦ if j ∈ List.finRange d then Finset.range (α j + 1)
      else {0}) = multiIndexIic α := by ext β; simp [multiIndexIic]
  have hF : (List.finRange d).toFinset = Finset.univ := by ext j; simp
  rw [hS, hF] at h; exact h

/-- `multiPartialDeriv` of a separated product `z ↦ ∏ j, g j (z j)` of entire 1D functions
differentiates each factor `g j` by `α j` times. -/
theorem multiPartialDeriv_prod {d : ℕ} (α : Fin d → ℕ) {g : Fin d → ℂ → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j)) :
    multiPartialDeriv α (fun z ↦ ∏ j, g j (z j)) =
      fun z ↦ ∏ j, iteratedDeriv (α j) (g j) (z j) := by
  have hgen : ∀ (l : List (Fin d)), l.Nodup →
      foldPD l α (fun z ↦ ∏ j, g j (z j)) =
        fun z ↦ ∏ j, if j ∈ l then iteratedDeriv (α j) (g j) (z j) else g j (z j) := by
    intro l hl; induction l with
    | nil => simp [foldPD]
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      change (TauCeti.partialDeriv i)^[α i] (foldPD l α _) = _
      rw [ih hl.2]
      let g' : Fin d → ℂ → ℂ := fun j ↦ if j ∈ l then iteratedDeriv (α j) (g j) else g j
      have hg' : ∀ j, Differentiable ℂ (g' j) := fun j ↦ by
        dsimp [g']; split_ifs; exacts [(hg j).iteratedDeriv (α j), hg j]
      have hfun : (fun z : Fin d → ℂ ↦ ∏ j, if j ∈ l then iteratedDeriv (α j) (g j) (z j)
          else g j (z j)) = fun z ↦ ∏ j, g' j (z j) := by
        ext z; exact Finset.prod_congr rfl fun j _ ↦ by dsimp [g']; split_ifs <;> rfl
      rw [hfun, TauCeti.iterate_partialDeriv_prod hg' i (α i)]
      ext z; refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [g', hl.1]
      · simp only [Function.update_of_ne hji, g', List.mem_cons, hji, false_or]; split_ifs <;> rfl
  change foldPD (List.finRange d) α _ = _
  rw [hgen (List.finRange d) (List.nodup_finRange d)]
  ext z; exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- In dimension `d = 1`, `multiPartialDeriv α U` agrees with the 1D `iteratedDeriv (α 0)`. -/
theorem multiPartialDeriv_fin_one (α : Fin 1 → ℕ) (U : (Fin 1 → ℂ) → ℂ)
    (hU : Differentiable ℂ U) (z : Fin 1 → ℂ) :
    multiPartialDeriv α U z = iteratedDeriv (α 0) (fun w : ℂ ↦ U (fun _ ↦ w)) (z 0) := by
  rw [multiPartialDeriv_def, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.foldr_cons, List.foldr_nil]
  suffices ∀ (k : ℕ) (W : (Fin 1 → ℂ) → ℂ), Differentiable ℂ W →
      (TauCeti.partialDeriv (0 : Fin 1))^[k] W z =
        iteratedDeriv k (fun w : ℂ ↦ W (fun _ ↦ w)) (z 0) from this (α 0) U hU
  intro k; induction k with
  | zero =>
    intro W _; have hz : (fun _ : Fin 1 ↦ z 0) = z := funext fun i ↦ by fin_cases i; rfl
    simp [hz]
  | succ k ih =>
    intro W hW
    rw [Function.iterate_succ_apply, ih _ (TauCeti.differentiable_partialDeriv hW 0),
      iteratedDeriv_succ']
    congr 1; funext w
    rw [TauCeti.partialDeriv_eq_deriv_update (hW (fun _ ↦ w))]
    congr 1; funext s; congr 1; ext i; fin_cases i; simp

/-- In dimension `d = 2`, `multiPartialDeriv α U` equals
`(partialDeriv 0)^[α 0] ((partialDeriv 1)^[α 1] U)`. -/
theorem multiPartialDeriv_fin_two (α : Fin 2 → ℕ) (U : (Fin 2 → ℂ) → ℂ) :
    multiPartialDeriv α U =
      (TauCeti.partialDeriv (0 : Fin 2))^[α 0] ((TauCeti.partialDeriv (1 : Fin 2))^[α 1] U) := by
  rw [multiPartialDeriv_def]; rfl

/-- `multiPartialDeriv α` evaluated on a monomial `z ↦ ∏ j, z j ^ β j` at the origin equals
`∏ j, (α j)!` when `α = β` and `0` otherwise. -/
theorem multiPartialDeriv_monomial_zero {d : ℕ} (α β : Fin d → ℕ) :
    multiPartialDeriv α (fun z : Fin d → ℂ ↦ ∏ j, z j ^ β j) 0 =
      if α = β then (∏ j, (α j).factorial : ℂ) else 0 := by
  have hev := congr_fun
    (multiPartialDeriv_prod α (g := fun j (w : ℂ) ↦ w ^ β j) (fun _ ↦ by fun_prop)) 0
  simp only [Pi.zero_apply, iteratedDeriv_fun_pow_zero] at hev
  rw [hev]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private def coordDirList {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ) : List (Fin d → ℂ) :=
  l.flatMap fun j ↦ List.replicate (α j) (Pi.single j (1 : ℂ))

private lemma foldPD_eq_iteratedFDerivAlong {d : ℕ} (l : List (Fin d)) (α : Fin d → ℕ)
    (U : (Fin d → ℂ) → ℂ) :
    foldPD l α U = TauCeti.iteratedFDerivAlong ℂ (coordDirList l α) U := by
  induction l with
  | nil => simp [foldPD, coordDirList]
  | cons j l ih =>
    change (TauCeti.partialDeriv j)^[α j] (foldPD l α U) = _
    rw [ih]; simp only [coordDirList, List.flatMap_cons, TauCeti.iteratedFDerivAlong_append]
    induction (α j) with
    | zero => simp
    | succ k ihk =>
      rw [Function.iterate_succ_apply', List.replicate_succ, TauCeti.iteratedFDerivAlong_cons, ihk]
      ext z; rw [TauCeti.partialDeriv_apply]

private lemma piSingle_one_eq_iff {d : ℕ} (j i : Fin d) :
    (Pi.single j (1 : ℂ) : Fin d → ℂ) = Pi.single i (1 : ℂ) ↔ j = i :=
  ⟨fun h ↦ by by_contra hji; have := congr_fun h j; simp [Pi.single_eq_of_ne hji] at this,
   fun h ↦ by subst h; rfl⟩

/-- **Identification of `multiPartialDeriv` with `holomorphicTaylorCoeff` at the origin.**
For every entire function `U : (Fin d → ℂ) → ℂ` and multi-index `α : Fin d → ℕ`,
`multiPartialDeriv α U 0 = (∏ j, (α j)!) * holomorphicTaylorCoeff U 0 α`. -/
theorem multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff {d : ℕ}
    {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U) (α : Fin d → ℕ) :
    multiPartialDeriv α U 0 = (∏ j, (α j).factorial : ℂ) * holomorphicTaylorCoeff U 0 α := by
  classical
  have hCD : ContDiff ℂ (∑ j, α j : ℕ) U := hU.contDiff_of_finiteDimensional
  have hcount : ∀ (l : List (Fin d)), l.Nodup → ∀ i : Fin d,
      (coordDirList l α).count (Pi.single i (1 : ℂ)) = if i ∈ l then α i else 0 := by
    intro l hl i; induction l with
    | nil => simp [coordDirList]
    | cons j l ih =>
      rw [List.nodup_cons] at hl
      change ((List.replicate (α j) (Pi.single j (1 : ℂ))) ++ coordDirList l α).count
        (Pi.single i (1 : ℂ)) = _
      rw [List.count_append, ih hl.2, List.count_replicate]
      by_cases hij : i = j
      · subst hij; simp [hl.1]
      · have hne : (Pi.single j (1 : ℂ) : Fin d → ℂ) ≠ Pi.single i (1 : ℂ) :=
          fun h ↦ hij ((piSingle_one_eq_iff j i).mp h).symm
        simp [hij, beq_false_of_ne hne]
  have hterm (a : Fin (∑ j, α j) → Fin d) (ha : ∀ j, Fintype.card {k // a k = j} = α j) :
      iteratedFDeriv ℂ (∑ j, α j) U 0 (fun k ↦ Pi.single (a k) (1 : ℂ)) =
        multiPartialDeriv α U 0 := by
    rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hCD]
    change _ = foldPD (List.finRange d) α U 0
    rw [foldPD_eq_iteratedFDerivAlong]
    have hperm : (List.ofFn fun k ↦ Pi.single (a k) (1 : ℂ)).Perm
        (coordDirList (List.finRange d) α) := by
      rw [List.perm_iff_count]; intro v
      by_cases hv : ∃ i : Fin d, v = Pi.single i (1 : ℂ)
      · obtain ⟨i, rfl⟩ := hv
        rw [hcount (List.finRange d) (List.nodup_finRange d) i,
          ite_eq_left (List.mem_finRange i), ← ha i, List.count_eq_countP,
          List.countP_eq_length_filter, Fintype.card_subtype, List.ofFn_eq_map,
          List.filter_map, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext k; simp [Function.comp_def, piSingle_one_eq_iff]
      · push Not at hv
        rw [List.count_eq_zero.mpr fun hm ↦ by
              rw [List.mem_ofFn] at hm; obtain ⟨k, hk⟩ := hm; exact hv (a k) hk.symm,
            List.count_eq_zero.mpr fun hm ↦ by
              simp only [coordDirList, List.mem_flatMap, List.mem_replicate] at hm
              obtain ⟨j, _, _, rfl⟩ := hm; exact hv j rfl]
    have hlen : ((List.ofFn fun k ↦ (Pi.single (a k) (1 : ℂ) : Fin d → ℂ)).length : WithTop ℕ∞) ≤
        ((∑ j, α j : ℕ) : WithTop ℕ∞) := by simp
    exact congr_fun (hperm.iteratedFDerivAlong_eq hCD hlen) 0
  set m := ∑ j, α j
  set S := Finset.univ.filter (fun a : Fin m → Fin d ↦ ∀ j, Fintype.card {k // a k = j} = α j)
  have hcard_nat : (∏ j, (α j).factorial) * S.card = m.factorial := by
    obtain ⟨f₀, hf₀⟩ := TauCeti.exists_forall_card_filter_eq (α := Fin m) (d := α) (by simp [m])
    have hq : S.card = Nat.card (Equiv.Perm (Fin m) ⧸ TauCeti.fiberSubgroup f₀) := by
      rw [Nat.card_congr (TauCeti.quotientFiberSubgroupEquiv f₀), ← Fintype.card_subtype,
        Nat.card_eq_fintype_card]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun a ↦ forall_congr' fun j ↦ ?_)
      rw [Fintype.card_subtype, ← hf₀ j]
      simp only [Finset.card_filter]
      exact ⟨fun h ↦ by convert h, fun h ↦ by convert h⟩
    have hsub : Nat.card (TauCeti.fiberSubgroup f₀) = ∏ j, (α j).factorial := by
      rw [TauCeti.natCard_fiberSubgroup]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [hf₀ j]
    rw [hq, ← hsub, mul_comm, ← Subgroup.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [holomorphicTaylorCoeff_def]
  have hsum : ∑ a ∈ S, iteratedFDeriv ℂ m U 0 (fun k ↦ Pi.single (a k) 1) =
      (S.card : ℂ) * multiPartialDeriv α U 0 := by
    rw [Finset.sum_congr rfl fun a ha ↦ hterm a (Finset.mem_filter.mp ha).2,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum, smul_eq_mul]
  have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcard : (∏ j, (α j).factorial : ℂ) * (S.card : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast hcard_nat
  calc multiPartialDeriv α U 0
      = ((m.factorial : ℂ) * (m.factorial : ℂ)⁻¹) * multiPartialDeriv α U 0 := by
          rw [mul_inv_cancel₀ hfac_ne, one_mul]
    _ = ((∏ j, (α j).factorial : ℂ) * (S.card : ℂ)) * (m.factorial : ℂ)⁻¹ *
          multiPartialDeriv α U 0 := by rw [hcard]
    _ = (∏ j, (α j).factorial : ℂ) * ((m.factorial : ℂ)⁻¹ * ((S.card : ℂ) *
          multiPartialDeriv α U 0)) := by ring

/-- Global multivariate Taylor expansion of an entire function `U : (Fin d → ℂ) → ℂ` in terms of
`multiPartialDeriv`. -/
theorem hasSum_multiPartialDeriv_zero {d : ℕ} {U : (Fin d → ℂ) → ℂ} (hU : Differentiable ℂ U)
    (z : Fin d → ℂ) :
    HasSum (fun α : Fin d → ℕ ↦
      (multiPartialDeriv α U 0 / (∏ j, (α j).factorial : ℂ)) * ∏ j, z j ^ α j) (U z) := by
  have hreinh : IsCompleteReinhardt (univ : Set (Fin d → ℂ)) := by
    rw [isCompleteReinhardt_iff]; intro _ _ _ _; trivial
  refine (hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt isOpen_univ hreinh
    hU.differentiableOn (mem_univ z)).congr_fun fun α ↦ ?_
  rw [multiPartialDeriv_zero_eq_factorial_mul_holomorphicTaylorCoeff hU α]
  have hfac : (∏ j, (α j).factorial : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero (α j))
  rw [smul_eq_mul, mul_div_cancel_left₀ _ hfac, mul_comm]

end MultiPartialDeriv

end Complex
