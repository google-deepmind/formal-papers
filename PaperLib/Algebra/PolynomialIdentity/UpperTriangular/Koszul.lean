module

public import Mathlib.Algebra.BigOperators.Finsupp.Fin
public import Mathlib.Data.Finsupp.Order

/-!
# Degree-2 Koszul Exactness for Polynomials over Additive Abelian Groups

This module proves degree-`2` Koszul exactness for finitely supported polynomials
`(Fin n →₀ ℕ) →₀ W` over an arbitrary additive abelian group `W`:
if an alternating matrix `A : Fin n → Fin n → ((Fin n →₀ ℕ) →₀ W)` satisfies
`∑ i : Fin n, Finsupp.shiftAdd i (A i q) = 0` for all `q : Fin n`, then there exists an
alternating `3`-tensor `B : Fin n → Fin n → Fin n → ((Fin n →₀ ℕ) →₀ W)` with
`A i j = ∑ k : Fin n, Finsupp.shiftAdd k (B i j k)`.

## Main declarations

- `Finsupp.shiftAdd`: shift-by-indeterminate additive endomorphism on `(Fin n →₀ ℕ) →₀ W`.
- `Finsupp.koszul_exact_deg_two`: characteristic-free degree-`2` Koszul exactness over `Fin n`
  for any `AddCommGroup W`.

## References

* Saikat Panja, Sachchidanand Prasad, *The image of polynomials and Waring type problems on
  upper triangular matrix algebras*, arXiv:2206.08827 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finsupp

section Koszul

/-- Multiplication by the `i`-th indeterminate on finitely supported polynomials
`(Fin n →₀ ℕ) →₀ W` over an additive abelian group `W`, shifting each exponent vector by
`Finsupp.single i 1`. -/
noncomputable def shiftAdd {W : Type*} [AddCommGroup W] {n : ℕ} (i : Fin n) :
    ((Fin n →₀ ℕ) →₀ W) →+ ((Fin n →₀ ℕ) →₀ W) where
  toFun f := f.mapDomain (· + Finsupp.single i 1)
  map_zero' := Finsupp.mapDomain_zero
  map_add' _ _ := Finsupp.mapDomain_add

/-- Definitional formula for `Finsupp.shiftAdd`. -/
theorem shiftAdd_def {W : Type*} [AddCommGroup W] {n : ℕ} (i : Fin n)
    (f : (Fin n →₀ ℕ) →₀ W) :
    shiftAdd i f = f.mapDomain (· + Finsupp.single i 1) := rfl

/-- Action of `Finsupp.shiftAdd` on a single monomial `Finsupp.single d w`. -/
@[simp, grind =]
theorem shiftAdd_single {W : Type*} [AddCommGroup W] {n : ℕ} (i : Fin n)
    (d : Fin n →₀ ℕ) (w : W) :
    shiftAdd i (Finsupp.single d w) = Finsupp.single (d + Finsupp.single i 1) w :=
  Finsupp.mapDomain_single

/-- Commutativity of indeterminate shifts `Finsupp.shiftAdd`. -/
theorem shiftAdd_comm {W : Type*} [AddCommGroup W] {n : ℕ} (i j : Fin n)
    (f : (Fin n →₀ ℕ) →₀ W) :
    shiftAdd i (shiftAdd j f) = shiftAdd j (shiftAdd i f) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, h, add_assoc, add_comm (Finsupp.single j 1)]

private noncomputable def liftCastSucc {W : Type*} [AddCommGroup W] {n : ℕ} :
    ((Fin n →₀ ℕ) →₀ W) →+ ((Fin (n + 1) →₀ ℕ) →₀ W) where
  toFun f := f.mapDomain (Finsupp.mapDomain Fin.castSucc)
  map_zero' := Finsupp.mapDomain_zero
  map_add' _ _ := Finsupp.mapDomain_add

private lemma liftCastSucc_single {W : Type*} [AddCommGroup W] {n : ℕ}
    (d : Fin n →₀ ℕ) (w : W) :
    liftCastSucc (Finsupp.single d w) = Finsupp.single (d.mapDomain Fin.castSucc) w :=
  Finsupp.mapDomain_single

private noncomputable def evalLastZero {W : Type*} [AddCommGroup W] {n : ℕ} :
    ((Fin (n + 1) →₀ ℕ) →₀ W) →+ ((Fin n →₀ ℕ) →₀ W) where
  toFun f := f.sum fun d w ↦ if d (Fin.last n) = 0 then
    Finsupp.single (d.comapDomain Fin.castSucc (Fin.castSucc_injective (n := n)).injOn) w else 0
  map_zero' := Finsupp.sum_zero_index
  map_add' f g := Finsupp.sum_add_index' (by intro d; split_ifs <;> simp)
    (by intro d w₁ w₂; split_ifs <;> simp [Finsupp.single_add])

private lemma evalLastZero_single {W : Type*} [AddCommGroup W] {n : ℕ}
    (d : Fin (n + 1) →₀ ℕ) (w : W) :
    evalLastZero (Finsupp.single d w) = if d (Fin.last n) = 0 then
      Finsupp.single (d.comapDomain Fin.castSucc (Fin.castSucc_injective (n := n)).injOn) w
    else 0 := by
  change (Finsupp.single d w).sum (fun d' w' ↦ if d' (Fin.last n) = 0 then
    Finsupp.single (d'.comapDomain Fin.castSucc (Fin.castSucc_injective (n := n)).injOn) w'
    else 0) = _
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]

private noncomputable def divLast {W : Type*} [AddCommGroup W] {n : ℕ} :
    ((Fin (n + 1) →₀ ℕ) →₀ W) →+ ((Fin (n + 1) →₀ ℕ) →₀ W) where
  toFun f := f.sum fun d w ↦ if d (Fin.last n) = 0 then 0 else
    Finsupp.single (d - Finsupp.single (Fin.last n) 1) w
  map_zero' := Finsupp.sum_zero_index
  map_add' f g := Finsupp.sum_add_index' (by intro d; split_ifs <;> simp)
    (by intro d w₁ w₂; split_ifs <;> simp [Finsupp.single_add])

private lemma divLast_single {W : Type*} [AddCommGroup W] {n : ℕ}
    (d : Fin (n + 1) →₀ ℕ) (w : W) :
    divLast (Finsupp.single d w) = if d (Fin.last n) = 0 then 0 else
      Finsupp.single (d - Finsupp.single (Fin.last n) 1) w := by
  change (Finsupp.single d w).sum (fun d' w' ↦ if d' (Fin.last n) = 0 then 0 else
    Finsupp.single (d' - Finsupp.single (Fin.last n) 1) w') = _
  rw [Finsupp.sum_single_index (by split_ifs <;> simp)]

private lemma liftCastSucc_evalLastZero_add_shiftAdd_divLast {W : Type*} [AddCommGroup W]
    {n : ℕ} (f : (Fin (n + 1) →₀ ℕ) →₀ W) :
    liftCastSucc (evalLastZero f) + shiftAdd (Fin.last n) (divLast f) = f := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add d w g _ _ hg =>
    simp only [map_add]
    rw [add_add_add_comm, hg, evalLastZero_single, divLast_single]
    by_cases h0 : d (Fin.last n) = 0
    · simp only [h0, ↓reduceIte, map_zero, add_zero, liftCastSucc_single]
      refine congrArg (fun m ↦ Finsupp.single m w + g) (Finsupp.ext fun k ↦ ?_)
      induction k using Fin.lastCases with
      | last =>
        rw [Finsupp.mapDomain_of_notMem_range]
        · exact h0.symm
        · rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi
      | cast j =>
        rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective n),
          Finsupp.comapDomain_apply]
    · simp only [h0, ↓reduceIte, map_zero, zero_add, shiftAdd_single]
      refine congrArg (fun m ↦ Finsupp.single m w + g) (Finsupp.ext fun k ↦ ?_)
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hk : k = Fin.last n
      · subst hk; simp only [↓reduceIte]; omega
      · simp [hk]

private lemma evalLastZero_shiftAdd_last {W : Type*} [AddCommGroup W] {n : ℕ}
    (g : (Fin (n + 1) →₀ ℕ) →₀ W) : evalLastZero (shiftAdd (Fin.last n) g) = 0 := by
  induction g using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, evalLastZero_single, FunLike.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h, add_zero]

private lemma evalLastZero_shiftAdd_castSucc {W : Type*} [AddCommGroup W] {n : ℕ}
    (i : Fin n) (f : (Fin (n + 1) →₀ ℕ) →₀ W) :
    evalLastZero (shiftAdd i.castSucc f) = shiftAdd i (evalLastZero f) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, evalLastZero_single, h]
    have hlast : (d + (Finsupp.single i.castSucc 1 : Fin (n + 1) →₀ ℕ)) (Fin.last n) =
        d (Fin.last n) := by
      simp [Fin.castSucc_ne_last i]
    rw [hlast]
    by_cases h0 : d (Fin.last n) = 0
    · simp only [h0, ↓reduceIte, shiftAdd_single]; congr 2; ext j
      simp [Finsupp.comapDomain_apply, Finsupp.single_apply]
    · simp [h0]

private lemma divLast_shiftAdd_last {W : Type*} [AddCommGroup W] {n : ℕ}
    (g : (Fin (n + 1) →₀ ℕ) →₀ W) : divLast (shiftAdd (Fin.last n) g) = g := by
  induction g using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, divLast_single, FunLike.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      add_tsub_cancel_right, h]

private lemma divLast_shiftAdd_castSucc {W : Type*} [AddCommGroup W] {n : ℕ}
    (i : Fin n) (f : (Fin (n + 1) →₀ ℕ) →₀ W) :
    divLast (shiftAdd i.castSucc f) = shiftAdd i.castSucc (divLast f) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, divLast_single, h]
    have hlast : (d + (Finsupp.single i.castSucc 1 : Fin (n + 1) →₀ ℕ)) (Fin.last n) =
        d (Fin.last n) := by
      simp [Fin.castSucc_ne_last i]
    rw [hlast]
    by_cases h0 : d (Fin.last n) = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, shiftAdd_single]; congr 2; ext k
      simp only [Finsupp.coe_tsub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply]
      by_cases hk : k = Fin.last n
      · subst hk; simp [(Fin.castSucc_ne_last i).symm]
      · simp [hk]

private lemma liftCastSucc_shiftAdd {W : Type*} [AddCommGroup W] {n : ℕ}
    (i : Fin n) (g : (Fin n →₀ ℕ) →₀ W) :
    liftCastSucc (shiftAdd i g) = shiftAdd i.castSucc (liftCastSucc g) := by
  induction g using Finsupp.induction with
  | zero => simp
  | single_add d w _ _ _ h =>
    simp only [map_add, shiftAdd_single, liftCastSucc_single, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single]

/-- **Degree-2 Koszul Exactness**: for polynomials `(Fin n →₀ ℕ) →₀ W` over any additive abelian
group `W`, every alternating matrix `A` satisfying `∑ i, shiftAdd i (A i q) = 0` for all `q` is
the Koszul boundary `A i j = ∑ k, shiftAdd k (B i j k)` of an alternating `3`-tensor `B`. -/
theorem koszul_exact_deg_two :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] (A : Fin n → Fin n → ((Fin n →₀ ℕ) →₀ W)),
      (∀ i, A i i = 0) →
      (∀ i j, A i j = -A j i) →
      (∀ q, ∑ i : Fin n, shiftAdd i (A i q) = 0) →
      ∃ B : Fin n → Fin n → Fin n → ((Fin n →₀ ℕ) →₀ W),
        (∀ i j k, (i = j ∨ j = k ∨ i = k) → B i j k = 0) ∧
        (∀ i j k, B j i k = -B i j k) ∧
        (∀ i j k, B i k j = -B i j k) ∧
        (∀ i j, A i j = ∑ k : Fin n, shiftAdd k (B i j k))
  | 0, _, _, _, _, _, _ =>
    ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, _, _, A, hdiag, hskew, hker => by
    let C : Fin n → Fin n → ((Fin (n + 1) →₀ ℕ) →₀ _) := fun i j ↦ divLast (A i.castSucc j.castSucc)
    let A₀ : Fin n → Fin n → ((Fin n →₀ ℕ) →₀ _) := fun i j ↦ evalLastZero (A i.castSucc j.castSucc)
    have hdiag₀ : ∀ i, A₀ i i = 0 := fun i ↦ by simp [A₀, hdiag i.castSucc]
    have hskew₀ : ∀ i j, A₀ i j = -A₀ j i := fun i j ↦ by simp [A₀, hskew i.castSucc j.castSucc]
    have hker₀ : ∀ q, ∑ i : Fin n, shiftAdd i (A₀ i q) = 0 := fun q ↦ by
      have hq := congrArg evalLastZero (hker q.castSucc)
      rw [Fin.sum_univ_castSucc, map_add, map_sum, evalLastZero_shiftAdd_last, add_zero,
        map_zero] at hq
      simpa [A₀, evalLastZero_shiftAdd_castSucc] using hq
    obtain ⟨B₀, hB₀_diag, hB₀_12, hB₀_23, hB₀_rec⟩ := koszul_exact_deg_two n A₀ hdiag₀ hskew₀ hker₀
    have hC_diag : ∀ i, C i i = 0 := fun i ↦ by simp [C, hdiag i.castSucc]
    have hC_skew : ∀ i j, C i j = -C j i := fun i j ↦ by simp [C, hskew i.castSucc j.castSucc]
    have hC_rec : ∀ q : Fin n,
        A q.castSucc (Fin.last n) = ∑ i : Fin n, shiftAdd i.castSucc (C i q) := fun q ↦ by
      have hq := congrArg divLast (hker q.castSucc)
      rw [Fin.sum_univ_castSucc, map_add, map_sum, hskew (Fin.last n) q.castSucc] at hq
      simp only [map_neg, divLast_shiftAdd_last, add_neg_eq_zero, map_zero] at hq
      simpa [C, divLast_shiftAdd_castSucc] using hq.symm
    let B : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ((Fin (n + 1) →₀ ℕ) →₀ _) :=
      Fin.lastCases (Fin.lastCases (fun _ ↦ 0) (fun j ↦ Fin.lastCases 0 (fun k ↦ C j k)))
        (fun i ↦ Fin.lastCases (Fin.lastCases 0 (fun k ↦ -C i k))
          (fun j ↦ Fin.lastCases (C i j) (fun k ↦ liftCastSucc (B₀ i j k))))
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro i j k hijk
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        induction k using Fin.lastCases
      all_goals
        simp only [B, Fin.lastCases_last, Fin.lastCases_castSucc]
      · rcases hijk with h | h | h
        · exact absurd h (Fin.castSucc_ne_last _).symm
        · rw [Fin.castSucc_inj.mp h, hC_diag]
        · exact absurd h (Fin.castSucc_ne_last _).symm
      · rcases hijk with h | h | h
        · exact absurd h (Fin.castSucc_ne_last _)
        · exact absurd h (Fin.castSucc_ne_last _).symm
        · rw [Fin.castSucc_inj.mp h, hC_diag, neg_zero]
      · rcases hijk with h | h | h
        · rw [Fin.castSucc_inj.mp h, hC_diag]
        · exact absurd h (Fin.castSucc_ne_last _)
        · exact absurd h (Fin.castSucc_ne_last _)
      · rw [hB₀_diag _ _ _ (by simpa [Fin.castSucc_inj] using hijk), map_zero]
    · intro i j k
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        induction k using Fin.lastCases <;>
        simp only [B, Fin.lastCases_last, Fin.lastCases_castSucc, neg_zero]
      · rw [neg_neg]
      · rw [hC_skew]
      · rw [hB₀_12, map_neg]
    · intro i j k
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        induction k using Fin.lastCases <;>
        simp only [B, Fin.lastCases_last, Fin.lastCases_castSucc, neg_zero]
      · rw [hC_skew]
      · rw [neg_neg]
      · rw [hB₀_23, map_neg]
    · intro i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · simp [B, hdiag]
      · rw [Fin.sum_univ_castSucc]
        simp only [B, Fin.lastCases_last, Fin.lastCases_castSucc, map_zero, add_zero]
        rw [hskew (Fin.last n) _, hC_rec, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hC_skew, map_neg, neg_neg]
      · rw [Fin.sum_univ_castSucc]
        simp only [B, Fin.lastCases_castSucc, Fin.lastCases_last, map_zero, add_zero]
        rw [hC_rec]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hC_skew]
      · rw [Fin.sum_univ_castSucc]
        simp only [B, Fin.lastCases_castSucc, Fin.lastCases_last]
        simp_rw [← liftCastSucc_shiftAdd, ← map_sum, ← hB₀_rec]
        exact (liftCastSucc_evalLastZero_add_shiftAdd_divLast (A _ _)).symm

end Koszul

end Finsupp
