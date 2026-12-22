module

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Semi-Symmetric Hypermatrices, Semi-Symmetrization, and Vector Contraction Calculus

Reusable theory for semi-symmetric order-`r` hypermatrices (`Hypermatrix r V R := (Fin r → V) → R`),
tail-mode semi-symmetrization `Hypermatrix.semiSymmetrize`, the `(r - 2)`-fold matrix contraction
`Hypermatrix.contractMatrix`, and the exact Fréchet derivative `Hypermatrix.hasFDerivAt_contract`
of `Hypermatrix.contract` over `ℝ` without requiring full symmetry (Ni–Qi 2015; Liu–Guo–Lin 2017):

1. **Semi-symmetry (`Hypermatrix.IsSemiSymmetric`)**: invariance under all mode permutations
   fixing mode `0`, algebraic closure, equivalence with tail-mode permutation invariance on
   orders `k + 1`, and automatic satisfaction on orders `r ≤ 2`.
2. **Semi-symmetrization (`Hypermatrix.semiSymmetrize`)**: averaging over the `(r - 1)!`
   tail-mode permutations, idempotence, linearity, nonnegativity/positivity preservation, exact
   invariance of `Hypermatrix.contract`, and invariance of `Hypermatrix.majorizationMatrix`.
3. **Matrix contraction and Fréchet derivative (`Hypermatrix.contractMatrix`,
   `Hypermatrix.contractFDeriv`, `Hypermatrix.hasFDerivAt_contract`)**: exact identity
   `contractMatrix A x *ᵥ x = contract A x`, comparison with `Hypermatrix.bensonMatrix`,
   positivity support equivalence, and exact Fréchet derivative
   `(contract A)'(x) = (m - 1) • contractMatrix (semiSymmetrize A) x`.
4. **Concrete witness on `Fin 2`**: non-symmetric order-3 hypermatrix whose semi-symmetrization is
   strictly semi-symmetric yet not symmetric, preserving contraction and majorization matrix, and
   matching the exact Fréchet derivative evaluation at `![1, 2]` along `![1, 1]`.

## Main declarations

* `Hypermatrix.IsSemiSymmetric`, `Hypermatrix.isSemiSymmetric_def`,
  `Hypermatrix.isSemiSymmetric_iff`, `Hypermatrix.IsSymmetric.isSemiSymmetric`,
  `Hypermatrix.isSemiSymmetric_of_le_two`, `Hypermatrix.isSemiSymmetric_succ_iff`.
* `Hypermatrix.semiSymmetrize`, `Hypermatrix.semiSymmetrize_def`,
  `Hypermatrix.semiSymmetrize_apply_succ`, `Hypermatrix.isSemiSymmetric_semiSymmetrize`,
  `Hypermatrix.semiSymmetrize_of_isSemiSymmetric`, `Hypermatrix.contract_semiSymmetrize`,
  `Hypermatrix.majorizationMatrix_semiSymmetrize`.
* `Hypermatrix.contractMatrix`, `Hypermatrix.contractMatrix_apply_add_two`,
  `Hypermatrix.contractMatrix_two`, `Hypermatrix.contractMatrix_mulVec`,
  `Hypermatrix.contractMatrix_nonneg`, `Hypermatrix.contractMatrix_pos_iff_bensonMatrix_pos`.
* `Hypermatrix.contractFDeriv`, `Hypermatrix.contractFDeriv_apply`,
  `Hypermatrix.hasFDerivAt_contract`.
* `Hypermatrix.asymmOrderThreeFinTwo`, `Hypermatrix.exists_semiSymmetric_not_isSymmetric`.

## References

* Chun-Hua Guo, *Computing the extremal nonnegative solutions of the M-tensor equation with a
  nonnegative right side vector*, arXiv:2210.15171 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace Hypermatrix

private lemma swap_mem_erase_ss {r : ℕ} {s : Finset (Fin r)} {a b l : Fin r}
    (hb : b ∈ s) (hl : l ∈ s.erase b) : Equiv.swap a b l ∈ s.erase a := by
  rcases Finset.mem_erase.mp hl with ⟨hlb, hls⟩
  refine Finset.mem_erase.mpr ⟨fun e ↦ hlb ((Equiv.swap a b).injective
    (e.trans (Equiv.swap_apply_right a b).symm)), ?_⟩
  by_cases hla : l = a
  · subst hla; simpa using hb
  · rw [Equiv.swap_apply_of_ne_of_ne hla hlb]; exact hls

private lemma prod_erase_swap_ss {r : ℕ} {R : Type*} [CommMonoid R]
    (s : Finset (Fin r)) (a b : Fin r) (ha : a ∈ s) (hb : b ∈ s) (f : Fin r → R) :
    ∏ l ∈ s.erase b, f (Equiv.swap a b l) = ∏ l ∈ s.erase a, f l :=
  Finset.prod_bij (fun l _ ↦ Equiv.swap a b l) (fun _ hl ↦ swap_mem_erase_ss hb hl)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
    (fun l hl ↦ ⟨Equiv.swap a b l, by
      simpa [Equiv.swap_comm] using swap_mem_erase_ss (a := b) (b := a) ha hl,
      Equiv.swap_apply_self a b l⟩) (fun _ _ ↦ rfl)

private lemma prod_le_prod_ss {ι R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {s : Finset ι} {f g : ι → R}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private def tailPermLift {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
  invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
  left_inv j := by cases j using Fin.cases with | zero => rfl | succ l => simp
  right_inv j := by cases j using Fin.cases with | zero => rfl | succ l => simp

private lemma tailPermLift_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    tailPermLift σ 0 = 0 := rfl

private lemma tailPermLift_succ {k : ℕ} (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    tailPermLift σ j.succ = (σ j).succ := rfl

private def tailPermProj {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) (h0 : τ 0 = 0) :
    Equiv.Perm (Fin k) where
  toFun j := (τ j.succ).pred (fun h ↦ Fin.succ_ne_zero j (τ.injective (h.trans h0.symm)))
  invFun j :=
    have h0s : τ.symm 0 = 0 := τ.symm_apply_eq.mpr h0.symm
    (τ.symm j.succ).pred (fun h ↦ Fin.succ_ne_zero j (τ.symm.injective (h.trans h0s.symm)))
  left_inv j := Fin.succ_injective k (calc
    ((τ.symm ((τ j.succ).pred _).succ).pred _).succ
      = τ.symm ((τ j.succ).pred _).succ := Fin.succ_pred _ _
    _ = τ.symm (τ j.succ) := congrArg τ.symm (Fin.succ_pred _ _)
    _ = j.succ := τ.symm_apply_apply j.succ)
  right_inv j := Fin.succ_injective k (calc
    ((τ ((τ.symm j.succ).pred _).succ).pred _).succ
      = τ ((τ.symm j.succ).pred _).succ := Fin.succ_pred _ _
    _ = τ (τ.symm j.succ) := congrArg τ (Fin.succ_pred _ _)
    _ = j.succ := τ.apply_symm_apply j.succ)

private lemma tailPermLift_tailPermProj {k : ℕ} (τ : Equiv.Perm (Fin (k + 1))) (h0 : τ 0 = 0) :
    tailPermLift (tailPermProj τ h0) = τ := by
  apply Equiv.ext
  intro j
  cases j using Fin.cases with
  | zero => exact h0.symm
  | succ l => simp [tailPermLift_succ, tailPermProj]

private lemma comp_tailPermLift {k : ℕ} {V : Type*} (σ : Equiv.Perm (Fin k))
    (i : V) (t : Fin k → V) :
    Fin.cons i t ∘ tailPermLift σ = Fin.cons i (t ∘ σ) := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ l => simp [tailPermLift_succ]

private lemma prod_tail_perm {k : ℕ} {V R : Type*} [CommMonoid R]
    (σ : Equiv.Perm (Fin k)) (x : V → R) (t : Fin k → V) :
    ∏ j : Fin k, x (t (σ j)) = ∏ j : Fin k, x (t j) :=
  Equiv.prod_comp σ (x ∘ t)

/-! ### Section 1: Semi-symmetric hypermatrices -/

section SemiSymmetry

variable {r : ℕ} {V R : Type*}

/-- An order-`r` hypermatrix `A` is *semi-symmetric* if its entries are invariant under every
permutation of `Fin r` fixing mode `0` (when `0 < r`). -/
def IsSemiSymmetric (A : Hypermatrix r V R) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)), (∀ hr : 0 < r, σ ⟨0, hr⟩ = ⟨0, hr⟩) →
    ∀ m : Fin r → V, A (m ∘ σ) = A m

theorem isSemiSymmetric_def (A : Hypermatrix r V R) :
    A.IsSemiSymmetric =
      ∀ (σ : Equiv.Perm (Fin r)), (∀ hr : 0 < r, σ ⟨0, hr⟩ = ⟨0, hr⟩) →
        ∀ m : Fin r → V, A (m ∘ σ) = A m := by rfl

@[simp, grind =]
theorem isSemiSymmetric_iff (A : Hypermatrix r V R) :
    A.IsSemiSymmetric ↔
      ∀ (σ : Equiv.Perm (Fin r)), (∀ hr : 0 < r, σ ⟨0, hr⟩ = ⟨0, hr⟩) →
        ∀ m : Fin r → V, A (m ∘ σ) = A m := by rfl

theorem isSemiSymmetric_zero [Zero R] : IsSemiSymmetric (0 : Hypermatrix r V R) :=
  fun _ _ _ ↦ rfl

theorem IsSemiSymmetric.add [Add R] {A B : Hypermatrix r V R} (hA : A.IsSemiSymmetric)
    (hB : B.IsSemiSymmetric) : (A + B).IsSemiSymmetric :=
  fun σ h0 m ↦ congrArg₂ (· + ·) (hA σ h0 m) (hB σ h0 m)

theorem IsSemiSymmetric.neg [Neg R] {A : Hypermatrix r V R} (hA : A.IsSemiSymmetric) :
    (-A).IsSemiSymmetric := fun σ h0 m ↦ congrArg (-·) (hA σ h0 m)

theorem IsSemiSymmetric.sub [Sub R] {A B : Hypermatrix r V R} (hA : A.IsSemiSymmetric)
    (hB : B.IsSemiSymmetric) : (A - B).IsSemiSymmetric :=
  fun σ h0 m ↦ congrArg₂ (· - ·) (hA σ h0 m) (hB σ h0 m)

theorem IsSemiSymmetric.smul {S : Type*} [SMul S R] (c : S) {A : Hypermatrix r V R}
    (hA : A.IsSemiSymmetric) : (c • A).IsSemiSymmetric :=
  fun σ h0 m ↦ congrArg (c • ·) (hA σ h0 m)

/-- Every symmetric hypermatrix is semi-symmetric. -/
theorem IsSymmetric.isSemiSymmetric {A : Hypermatrix r V R} (hA : A.IsSymmetric) :
    A.IsSemiSymmetric := fun σ _ m ↦ hA σ m

/-- Every hypermatrix of order `r ≤ 2` is vacuously semi-symmetric. -/
theorem isSemiSymmetric_of_le_two (hr : r ≤ 2) (A : Hypermatrix r V R) :
    A.IsSemiSymmetric := by
  intro σ h0 m
  have hσ : σ = 1 := by
    ext j
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact j.elim0
    · fin_cases j; exact congrArg Fin.val (h0 (by decide))
    · have h0' : σ 0 = 0 := h0 (by decide)
      fin_cases j
      · exact congrArg Fin.val h0'
      · have hne : σ 1 ≠ 0 :=
          fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h0'.symm))
        have hlt : (σ 1 : ℕ) < 2 := (σ 1).isLt
        have hpos : 0 < (σ 1 : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
        change (σ 1 : ℕ) = 1
        omega
  rw [hσ, Equiv.Perm.coe_one, Function.comp_id]

/-- Every order-`2` hypermatrix is semi-symmetric. -/
theorem isSemiSymmetric_two (A : Hypermatrix 2 V R) : A.IsSemiSymmetric :=
  isSemiSymmetric_of_le_two le_rfl A

/-- On successor order `k + 1`, semi-symmetry is equivalent to invariance under all permutations of
the `k` tail modes. -/
theorem isSemiSymmetric_succ_iff {k : ℕ} (A : Hypermatrix (k + 1) V R) :
    A.IsSemiSymmetric ↔
      ∀ (σ : Equiv.Perm (Fin k)) (i : V) (t : Fin k → V),
        A (Fin.cons i (t ∘ σ)) = A (Fin.cons i t) := by
  constructor
  · intro hA σ i t
    rw [← comp_tailPermLift σ i t]
    exact hA (tailPermLift σ) (fun _ ↦ tailPermLift_zero σ) (Fin.cons i t)
  · intro h τ h0 m
    have h0' : τ 0 = 0 := h0 (Nat.succ_pos k)
    have hEq := h (tailPermProj τ h0') (m 0) (Fin.tail m)
    rw [← comp_tailPermLift, tailPermLift_tailPermProj τ h0', Fin.cons_self_tail] at hEq
    exact hEq

end SemiSymmetry

/-! ### Section 2: Semi-symmetrization -/

section SemiSymmetrize

variable {r : ℕ} {V R : Type*} [AddCommMonoid R] [Module ℚ R]

/-- Tail-mode semi-symmetrization `𝒜̄` of an order-`r` hypermatrix `𝒜`, averaging entries over all
`(r - 1)!` permutations of modes `1, ..., r - 1` (and identity on order `0`). -/
noncomputable def semiSymmetrize : {r : ℕ} → Hypermatrix r V R → Hypermatrix r V R
  | 0, A => A
  | k + 1, A => fun idx ↦
      ((Nat.factorial k : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin k), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ))

theorem semiSymmetrize_def {k : ℕ} (A : Hypermatrix (k + 1) V R) :
    semiSymmetrize A = fun idx ↦
      ((Nat.factorial k : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin k), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) := by rfl

@[simp, grind =]
theorem semiSymmetrize_zero_order (A : Hypermatrix 0 V R) :
    semiSymmetrize A = A := by rfl

@[simp, grind =]
theorem semiSymmetrize_apply_succ {k : ℕ} (A : Hypermatrix (k + 1) V R)
    (idx : Fin (k + 1) → V) :
    semiSymmetrize A idx =
      ((Nat.factorial k : ℚ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin k), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) := by rfl

theorem semiSymmetrize_cons {k : ℕ} (A : Hypermatrix (k + 1) V R) (i : V) (t : Fin k → V) :
    semiSymmetrize A (Fin.cons i t) =
      ((Nat.factorial k : ℚ)⁻¹) • ∑ σ : Equiv.Perm (Fin k), A (Fin.cons i (t ∘ σ)) := by rfl

/-- The semi-symmetrization of any hypermatrix is semi-symmetric. -/
theorem isSemiSymmetric_semiSymmetrize (A : Hypermatrix r V R) :
    (semiSymmetrize A).IsSemiSymmetric := by
  cases r with
  | zero => exact isSemiSymmetric_of_le_two (by decide) _
  | succ k =>
    rw [isSemiSymmetric_succ_iff]
    intro τ i t
    simp only [semiSymmetrize_cons]
    congr 1
    have hcomp : ∀ σ : Equiv.Perm (Fin k),
        (t ∘ τ) ∘ σ = t ∘ ⇑(Equiv.mulLeft τ) σ := fun _ ↦ rfl
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin k) ↦ A (Fin.cons i (t ∘ σ)))

/-- Semi-symmetrization fixes any hypermatrix that is already semi-symmetric. -/
theorem semiSymmetrize_of_isSemiSymmetric {A : Hypermatrix r V R} (hA : A.IsSemiSymmetric) :
    semiSymmetrize A = A := by
  cases r with
  | zero => rw [semiSymmetrize_zero_order]
  | succ k =>
    rw [isSemiSymmetric_succ_iff] at hA
    ext idx
    rw [semiSymmetrize_apply_succ]
    have hsum : (∑ σ : Equiv.Perm (Fin k), A (Fin.cons (idx 0) (Fin.tail idx ∘ σ))) =
        (Nat.factorial k : ℚ) • A idx := by
      have hterm : ∀ σ : Equiv.Perm (Fin k),
          A (Fin.cons (idx 0) (Fin.tail idx ∘ σ)) = A idx := fun σ ↦ by
        rw [hA σ (idx 0) (Fin.tail idx), Fin.cons_self_tail]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ]
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
      one_smul]

/-- Semi-symmetrization is idempotent. -/
@[simp]
theorem semiSymmetrize_idem (A : Hypermatrix r V R) :
    semiSymmetrize (semiSymmetrize A) = semiSymmetrize A :=
  semiSymmetrize_of_isSemiSymmetric (isSemiSymmetric_semiSymmetrize A)

theorem semiSymmetrize_zero : semiSymmetrize (0 : Hypermatrix r V R) = 0 := by
  cases r with
  | zero => rw [semiSymmetrize_zero_order]
  | succ k => ext idx; simp [semiSymmetrize_apply_succ]

theorem semiSymmetrize_add (A B : Hypermatrix r V R) :
    semiSymmetrize (A + B) = semiSymmetrize A + semiSymmetrize B := by
  cases r with
  | zero => simp [semiSymmetrize_zero_order]
  | succ k =>
    ext idx
    simp only [semiSymmetrize_apply_succ, Pi.add_apply, Finset.sum_add_distrib, smul_add]

theorem semiSymmetrize_smul {S : Type*} [DistribSMul S R] [SMulCommClass ℚ S R] (c : S)
    (A : Hypermatrix r V R) : semiSymmetrize (c • A) = c • semiSymmetrize A := by
  cases r with
  | zero => simp [semiSymmetrize_zero_order]
  | succ k =>
    ext idx
    simp only [semiSymmetrize_apply_succ, Pi.smul_apply]
    rw [← Finset.smul_sum, smul_comm]

/-- Semi-symmetrization preserves entrywise nonnegativity. -/
theorem semiSymmetrize_nonneg [PartialOrder R] [IsOrderedAddMonoid R] [PosSMulMono ℚ R]
    {A : Hypermatrix r V R} (hA : A.IsNonneg) : (semiSymmetrize A).IsNonneg := by
  cases r with
  | zero => simpa [semiSymmetrize_zero_order] using hA
  | succ k =>
    intro idx
    rw [semiSymmetrize_apply_succ]
    refine smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun σ _ ↦ hA _

/-- Semi-symmetrization preserves majorization matrices (`M(𝒜̄) = M(𝒜)`). -/
@[simp]
theorem majorizationMatrix_semiSymmetrize (A : Hypermatrix r V R) :
    majorizationMatrix (semiSymmetrize A) = majorizationMatrix A := by
  cases r with
  | zero => rw [semiSymmetrize_zero_order]
  | succ k =>
    ext i j
    rw [majorizationMatrix_succ_apply, semiSymmetrize_apply_succ, majorizationMatrix_succ_apply,
      Fin.cons_zero, Fin.tail_cons]
    have hterm : ∀ σ : Equiv.Perm (Fin k),
        A (Fin.cons i ((fun _ : Fin k ↦ j) ∘ σ)) = A (Fin.cons i (fun _ ↦ j)) := fun _ ↦ rfl
    rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_smul]

end SemiSymmetrize

section ContractSemiSymmetrize

/-- Semi-symmetrization preserves `(r - 1)`-fold vector contraction (`𝒜̄ x^{r-1} = 𝒜 x^{r-1}`). -/
@[simp]
theorem contract_semiSymmetrize {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R] [Algebra ℚ R]
    (A : Hypermatrix r V R) (x : V → R) :
    contract (semiSymmetrize A) x = contract A x := by
  cases r with
  | zero => rw [semiSymmetrize_zero_order]
  | succ k =>
    ext i
    simp only [contract_apply_succ, semiSymmetrize_cons, Algebra.smul_def]
    calc (∑ t : Fin k → V,
            (algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin k), A (Fin.cons i (t ∘ σ))) * ∏ j : Fin k, x (t j))
        = ∑ t : Fin k → V, algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), A (Fin.cons i (t ∘ σ)) * ∏ j : Fin k, x (t j) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul]
      _ = algebraMap ℚ R (Nat.factorial k : ℚ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin k), ∑ t : Fin k → V,
              A (Fin.cons i (t ∘ σ)) * ∏ j : Fin k, x (t j) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ = ∑ t : Fin k → V, A (Fin.cons i t) * ∏ j : Fin k, x (t j) := by
            have hterm (σ : Equiv.Perm (Fin k)) :
                (∑ t : Fin k → V, A (Fin.cons i (t ∘ σ)) * ∏ j : Fin k, x (t j)) =
                  ∑ t : Fin k → V, A (Fin.cons i t) * ∏ j : Fin k, x (t j) := by
              let E : (Fin k → V) ≃ (Fin k → V) := ⟨(· ∘ σ), (· ∘ σ.symm),
                fun t ↦ funext fun j ↦ by simp, fun t ↦ funext fun j ↦ by simp⟩
              calc ∑ t : Fin k → V, A (Fin.cons i (t ∘ σ)) * ∏ j : Fin k, x (t j)
                  = ∑ t : Fin k → V, A (Fin.cons i (E t)) * ∏ j : Fin k, x ((E t) j) :=
                      Finset.sum_congr rfl fun t _ ↦ by
                        rw [← prod_tail_perm σ x t]; rfl
                _ = ∑ t : Fin k → V, A (Fin.cons i t) * ∏ j : Fin k, x (t j) :=
                      Equiv.sum_comp E (fun t ↦ A (Fin.cons i t) * ∏ j : Fin k, x (t j))
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℚ, Algebra.smul_def, ← mul_assoc, ← map_mul,
              inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero k)),
              map_one, one_mul]

end ContractSemiSymmetrize

/-! ### Section 3: Matrix contraction `contractMatrix` and Fréchet calculus -/

section ContractMatrix

variable {V R : Type*} [Fintype V] [CommSemiring R]

/-- The `(r - 2)`-fold matrix contraction `𝒜 x^{r-2} : Matrix V V R` with `(i, j)` entry
`∑ t : Fin (r - 2) → V, A (i, j, t) * ∏ l, x (t l)` (and `0` when `r < 2`). -/
def contractMatrix : {r : ℕ} → Hypermatrix r V R → (V → R) → Matrix V V R
  | 0, _, _ => 0
  | 1, _, _ => 0
  | k + 2, A, x => Matrix.of fun i j ↦
      ∑ t : Fin k → V, A (consTwoIdx i j t) * ∏ l : Fin k, x (t l)

theorem contractMatrix_def_add_two {k : ℕ} (A : Hypermatrix (k + 2) V R) (x : V → R) :
    contractMatrix A x = Matrix.of fun i j ↦
      ∑ t : Fin k → V, A (consTwoIdx i j t) * ∏ l : Fin k, x (t l) := by rfl

@[simp, grind =]
theorem contractMatrix_zero_order (A : Hypermatrix 0 V R) (x : V → R) :
    contractMatrix A x = 0 := by rfl

@[simp, grind =]
theorem contractMatrix_one_order (A : Hypermatrix 1 V R) (x : V → R) :
    contractMatrix A x = 0 := by rfl

@[simp, grind =]
theorem contractMatrix_apply_add_two {k : ℕ} (A : Hypermatrix (k + 2) V R) (x : V → R)
    (i j : V) :
    contractMatrix A x i j =
      ∑ t : Fin k → V, A (consTwoIdx i j t) * ∏ l : Fin k, x (t l) := by rfl

theorem contractMatrix_two (A : Hypermatrix 2 V R) (x : V → R) (i j : V) :
    contractMatrix A x i j = A ![i, j] := by
  rw [contractMatrix_apply_add_two, Fintype.sum_unique]
  have hcons : consTwoIdx i j (default : Fin 0 → V) = ![i, j] := by
    ext s; fin_cases s <;> rfl
  simp [hcons]

theorem contractMatrix_add {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    contractMatrix (A + B) x = contractMatrix A x + contractMatrix B x := by
  cases r with
  | zero => simp
  | succ r' => cases r' with
    | zero => simp
    | succ k =>
      ext i j
      simp [contractMatrix_apply_add_two, add_mul, Finset.sum_add_distrib]

theorem contractMatrix_smul_left {r : ℕ} (c : R) (A : Hypermatrix r V R) (x : V → R) :
    contractMatrix (c • A) x = c • contractMatrix A x := by
  cases r with
  | zero => simp
  | succ r' => cases r' with
    | zero => simp
    | succ k =>
      ext i j
      simp [contractMatrix_apply_add_two, Finset.mul_sum, mul_assoc]

/-- Degree-`(r - 2)` homogeneity of `contractMatrix A` in the vector argument (`2 ≤ r`). -/
theorem contractMatrix_smul_right {r : ℕ} (hr : 2 ≤ r) (A : Hypermatrix r V R) (c : R)
    (x : V → R) : contractMatrix A (c • x) = (c ^ (r - 2)) • contractMatrix A x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  ext i j
  simp only [Nat.add_sub_cancel, contractMatrix_apply_add_two, Matrix.smul_apply, smul_eq_mul,
    Pi.smul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracting `contractMatrix A x` against `x` equals `contract A x` (`2 ≤ r`). -/
theorem contractMatrix_mulVec {r : ℕ} (hr : 2 ≤ r) (A : Hypermatrix r V R) (x : V → R) :
    contractMatrix A x *ᵥ x = contract A x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  ext i
  rw [Matrix.mulVec, dotProduct, contract_apply_succ, ← Equiv.sum_comp equivCons,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [contractMatrix_apply_add_two, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [consTwoIdx_def, equivCons_apply, consIdx_def, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]
  ring

theorem contractMatrix_one_eq_bensonMatrix {r : ℕ} (A : Hypermatrix r V R) :
    contractMatrix A (1 : V → R) = A.bensonMatrix := by
  cases r with
  | zero => simp [bensonMatrix_zero_order]
  | succ r' => cases r' with
    | zero => simp [bensonMatrix_one_order]
    | succ k =>
      ext i j
      simp [contractMatrix_apply_add_two, bensonMatrix_apply_succ_succ, consTwoIdx_def]

end ContractMatrix

section ContractMatrixRing

variable {V R : Type*} [Fintype V] [CommRing R]

theorem contractMatrix_sub {r : ℕ} (A B : Hypermatrix r V R) (x : V → R) :
    contractMatrix (A - B) x = contractMatrix A x - contractMatrix B x := by
  cases r with
  | zero => simp
  | succ r' => cases r' with
    | zero => simp
    | succ k =>
      ext i j
      simp [contractMatrix_apply_add_two, sub_mul, Finset.sum_sub_distrib]

end ContractMatrixRing

section ContractMatrixOrdered

variable {V R : Type*} [Fintype V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

theorem contractMatrix_nonneg {r : ℕ} {A : Hypermatrix r V R} (hA : A.IsNonneg) {x : V → R}
    (hx : ∀ i, 0 ≤ x i) (i j : V) : 0 ≤ contractMatrix A x i j := by
  cases r with
  | zero => simp
  | succ r' => cases r' with
    | zero => simp
    | succ k =>
      rw [contractMatrix_apply_add_two]
      exact Finset.sum_nonneg fun t _ ↦
        mul_nonneg (hA _) (Finset.prod_nonneg fun l _ ↦ hx (t l))

theorem contractMatrix_mono_vec {r : ℕ} {A : Hypermatrix r V R} (hA : A.IsNonneg) {x y : V → R}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) (i j : V) :
    contractMatrix A x i j ≤ contractMatrix A y i j := by
  cases r with
  | zero => simp
  | succ r' => cases r' with
    | zero => simp
    | succ k =>
      rw [contractMatrix_apply_add_two, contractMatrix_apply_add_two]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (prod_le_prod_ss (fun l _ ↦ hx (t l)) (fun l _ ↦ hxy (t l))) (hA _)

end ContractMatrixOrdered

section ContractMatrixReal

variable {V : Type*} [Fintype V]

/-- For nonnegative `A` of order `2 ≤ r` and `x ∈ posOrthant V`, `0 < contractMatrix A x i j`
holds iff `0 < A.bensonMatrix i j`. -/
theorem contractMatrix_pos_iff_bensonMatrix_pos {r : ℕ} (hr : 2 ≤ r)
    {A : Hypermatrix r V ℝ} (hA : A.IsNonneg) {x : V → ℝ} (hx : x ∈ posOrthant V) (i j : V) :
    0 < contractMatrix A x i j ↔ 0 < A.bensonMatrix i j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [contractMatrix_apply_add_two, bensonMatrix_pos_iff hA,
    Finset.sum_pos_iff_of_nonneg fun t _ ↦ mul_nonneg (hA _)
      (Finset.prod_nonneg fun l _ ↦ (hx (t l)).le)]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, pos_of_mul_pos_left ht (Finset.prod_nonneg fun l _ ↦ (hx (t l)).le)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, mul_pos ht (Finset.prod_pos fun l _ ↦ hx (t l))⟩

end ContractMatrixReal

section FrechetDerivative

variable {m : ℕ} {V : Type*} [Fintype V]

/-- Bundled continuous linear map `(V → ℝ) →L[ℝ] (V → ℝ)` representing
`v ↦ (m - 1) • (contractMatrix (semiSymmetrize A) x *ᵥ v)`, the Fréchet derivative of
`contract A` at `x` for `2 ≤ m`. -/
noncomputable def contractFDeriv (A : Hypermatrix m V ℝ) (x : V → ℝ) :
    (V → ℝ) →L[ℝ] (V → ℝ) :=
  ((m - 1 : ℕ) : ℝ) •
    ContinuousLinearMap.pi fun i ↦
      ∑ j : V, (contractMatrix (semiSymmetrize A) x i j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j

theorem contractFDeriv_def (A : Hypermatrix m V ℝ) (x : V → ℝ) :
    contractFDeriv A x =
      ((m - 1 : ℕ) : ℝ) •
        ContinuousLinearMap.pi fun i ↦
          ∑ j : V, (contractMatrix (semiSymmetrize A) x i j) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j := by rfl

@[simp, grind =]
theorem contractFDeriv_apply (A : Hypermatrix m V ℝ) (x v : V → ℝ) :
    contractFDeriv A x v = ((m - 1 : ℕ) : ℝ) • (contractMatrix (semiSymmetrize A) x *ᵥ v) := by
  ext i
  rw [contractFDeriv_def]
  simp only [smul_apply, ContinuousLinearMap.pi_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

omit [Fintype V] in
private lemma hasFDerivAt_coord_ss (i : V) (x : V → ℝ) :
    HasFDerivAt (fun y : V → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).hasFDerivAt

/-- **Exact Fréchet derivative of vector contraction**: for any real hypermatrix `A` of order
`2 ≤ m`, `contract A` is Fréchet differentiable at `x` with derivative
`contractFDeriv A x`, i.e., `v ↦ (m - 1) • (contractMatrix (semiSymmetrize A) x *ᵥ v)`. -/
theorem hasFDerivAt_contract (hm : 2 ≤ m) (A : Hypermatrix m V ℝ) (x : V → ℝ) :
    HasFDerivAt (contract A) (contractFDeriv A x) x := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let S : Hypermatrix (k + 2) V ℝ := semiSymmetrize A
  have hS : S.IsSemiSymmetric := isSemiSymmetric_semiSymmetrize A
  have hcon : contract A = contract S := funext fun y ↦ (contract_semiSymmetrize A y).symm
  rw [hcon]
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have heq_coord : (fun y : V → ℝ ↦ contract S y i) =
      fun y ↦ ∑ t : Fin (k + 1) → V, S (Fin.cons i t) * ∏ j : Fin (k + 1), y (t j) :=
    funext fun y ↦ contract_apply_succ S y i
  rw [heq_coord]
  have hterm (t : Fin (k + 1) → V) :
      HasFDerivAt (fun y : V → ℝ ↦ S (Fin.cons i t) * ∏ j : Fin (k + 1), y (t j))
        (S (Fin.cons i t) • ∑ s : Fin (k + 1), (∏ l ∈ Finset.univ.erase s, x (t l)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (t s)) x :=
    (HasFDerivAt.finsetProd fun s _ ↦ hasFDerivAt_coord_ss (t s) x).const_smul (S (Fin.cons i t))
  refine (HasFDerivAt.fun_sum fun t _ ↦ hterm t).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    contractFDeriv_apply, Pi.smul_apply, smul_eq_mul, _root_.sum_apply, _root_.smul_apply]
  rw [show k + 2 - 1 = k + 1 from rfl]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hcm : (contractMatrix S x *ᵥ v) i =
      ∑ t : Fin (k + 1) → V, S (Fin.cons i t) *
        ((∏ l ∈ Finset.univ.erase (0 : Fin (k + 1)), x (t l)) * v (t 0)) := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp equivCons, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [contractMatrix_apply_add_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod :
        ∏ l ∈ Finset.univ.erase (0 : Fin (k + 1)), x ((Fin.cons j u : Fin (k + 1) → V) l) =
          ∏ l : Fin k, x (u l) :=
      Finset.prod_bij (fun l _ ↦ l.pred (Finset.mem_erase.mp ‹_›).1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun l₁ hl₁ l₂ hl₂ heq ↦ by
          rw [← Fin.succ_pred l₁ (Finset.mem_erase.mp hl₁).1,
            ← Fin.succ_pred l₂ (Finset.mem_erase.mp hl₂).1, heq])
        (fun l _ ↦ ⟨l.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, Finset.mem_univ _⟩,
          Fin.pred_succ l⟩)
        (fun l hl ↦ (congrArg (fun a ↦ x ((Fin.cons j u : Fin (k + 1) → V) a))
          (Fin.succ_pred l (Finset.mem_erase.mp hl).1)).symm)
    rw [consTwoIdx_def, equivCons_apply, consIdx_def, hprod, Fin.cons_zero, mul_assoc]
  have hmode (s : Fin (k + 1)) :
      (∑ t : Fin (k + 1) → V, S (Fin.cons i t) * ((∏ l ∈ Finset.univ.erase s, x (t l)) * v (t s))) =
        (contractMatrix S x *ᵥ v) i := by
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 s
    let E : (Fin (k + 1) → V) ≃ (Fin (k + 1) → V) := ⟨(· ∘ σ), (· ∘ σ.symm),
      fun t ↦ funext fun j ↦ by simp, fun t ↦ funext fun j ↦ by simp⟩
    rw [hcm]
    conv_rhs => rw [← Equiv.sum_comp E]
    have hS_tail : ∀ t : Fin (k + 1) → V, S (Fin.cons i (t ∘ σ)) = S (Fin.cons i t) :=
      (isSemiSymmetric_succ_iff S).mp hS σ i
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h0s : σ 0 = s := Equiv.swap_apply_left 0 s
    simp only [E, Equiv.coe_fn_mk, Function.comp_apply, hS_tail t, h0s]
    congr 2
    have hswap :
        ∏ l ∈ Finset.univ.erase (0 : Fin (k + 1)), x (t (σ l)) =
          ∏ l ∈ Finset.univ.erase s, x (t l) := by
      simpa [σ, Equiv.swap_comm] using
        prod_erase_swap_ss Finset.univ s 0 (Finset.mem_univ _) (Finset.mem_univ _) (x ∘ t)
    exact hswap.symm
  change (∑ s : Fin (k + 1), ∑ t : Fin (k + 1) → V,
      S (Fin.cons i t) * ((∏ l ∈ Finset.univ.erase s, x (t l)) * v (t s))) =
    ((k + 1 : ℕ) : ℝ) * (contractMatrix S x *ᵥ v) i
  rw [Finset.sum_congr rfl fun s _ ↦ hmode s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end FrechetDerivative

/-! ### Section 4: Concrete witness on `Fin 2` -/

section Witnesses

private lemma sum_perm_finTwo {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 2) → R) :
    ∑ σ : Equiv.Perm (Fin 2), f σ = f 1 + f (Equiv.swap 0 1) := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hperm, Finset.sum_pair (by decide)]

private lemma eq_one_or_swap_of_perm_finTwo (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hmem : σ ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) :=
    hperm ▸ Finset.mem_univ σ
  simpa using hmem

private lemma sum_funFinOne_finTwo {R : Type*} [AddCommMonoid R] (f : (Fin 1 → Fin 2) → R) :
    ∑ t : Fin 1 → Fin 2, f t = f ![0] + f ![1] := by
  let E : Fin 2 ≃ (Fin 1 → Fin 2) := (Equiv.funUnique (Fin 1) (Fin 2)).symm
  rw [← Equiv.sum_comp E, Fin.sum_univ_two]
  have h0 : E 0 = ![0] := funext fun j ↦ by fin_cases j; rfl
  have h1 : E 1 = ![1] := funext fun j ↦ by fin_cases j; rfl
  rw [h0, h1]

/-- Asymmetric order-`3` hypermatrix on `Fin 2` taking value `1` at `![0, 0, 1]` and `0` elsewhere.
-/
def asymmOrderThreeFinTwo : Hypermatrix 3 (Fin 2) ℝ :=
  fun m ↦ if m = ![0, 0, 1] then 1 else 0

theorem asymmOrderThreeFinTwo_def :
    asymmOrderThreeFinTwo = fun m : Fin 3 → Fin 2 ↦ if m = ![0, 0, 1] then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem asymmOrderThreeFinTwo_apply (m : Fin 3 → Fin 2) :
    asymmOrderThreeFinTwo m = if m = ![0, 0, 1] then 1 else 0 := by rfl

/-- Witness properties: `asymmOrderThreeFinTwo` is not semi-symmetric, while
`semiSymmetrize asymmOrderThreeFinTwo` is semi-symmetric, not symmetric, nonnegative, preserves
contraction and majorization matrix, and its `contractFDeriv` agrees with the exact Fréchet
derivative of `contract` at `![1, 2]` along `![1, 1]`, evaluating to `![3, 0]`. -/
theorem exists_semiSymmetric_not_isSymmetric :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      ¬ A.IsSemiSymmetric ∧
      (semiSymmetrize A).IsSemiSymmetric ∧
      ¬ (semiSymmetrize A).IsSymmetric ∧
      (semiSymmetrize A).IsNonneg ∧
      contract (semiSymmetrize A) = contract A ∧
      majorizationMatrix (semiSymmetrize A) = majorizationMatrix A ∧
      contractFDeriv A ![1, 2] ![1, 1] = ![3, 0] := by
  have hs1 : semiSymmetrize asymmOrderThreeFinTwo ![0, 0, 1] = 1 / 2 := by
    rw [semiSymmetrize_apply_succ, sum_perm_finTwo]
    have h1 : Fin.cons ((![0, 0, 1] : Fin 3 → Fin 2) 0)
        (Fin.tail ![0, 0, 1] ∘ (1 : Equiv.Perm (Fin 2))) = ![0, 0, 1] := by
      ext k; fin_cases k <;> rfl
    have h2 : Fin.cons ((![0, 0, 1] : Fin 3 → Fin 2) 0)
        (Fin.tail ![0, 0, 1] ∘ Equiv.swap 0 1) = ![0, 1, 0] := by
      ext k; fin_cases k <;> rfl
    have hne : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := by decide
    rw [h1, h2, asymmOrderThreeFinTwo_apply, asymmOrderThreeFinTwo_apply]
    simp [hne]
  refine ⟨asymmOrderThreeFinTwo, ?_, isSemiSymmetric_semiSymmetrize _, ?_,
    semiSymmetrize_nonneg fun m ↦ by rw [asymmOrderThreeFinTwo_apply]; split_ifs <;> norm_num,
    funext (contract_semiSymmetrize _), majorizationMatrix_semiSymmetrize _, ?_⟩
  · intro h
    have heq := (isSemiSymmetric_succ_iff asymmOrderThreeFinTwo).mp h (Equiv.swap 0 1) 0 ![0, 1]
    have hL : (Fin.cons 0 (![0, 1] ∘ Equiv.swap 0 1) : Fin 3 → Fin 2) = ![0, 1, 0] := by
      ext k; fin_cases k <;> rfl
    have hR : (Fin.cons 0 ![0, 1] : Fin 3 → Fin 2) = ![0, 0, 1] := by
      ext k; fin_cases k <;> rfl
    rw [hL, hR] at heq
    have hne : (![0, 1, 0] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := by decide
    simp [asymmOrderThreeFinTwo_apply, hne] at heq
  · intro h
    have heq := (isSymmetric_iff _).mp h (Equiv.swap 0 2) ![0, 0, 1]
    have hL : (semiSymmetrize asymmOrderThreeFinTwo) (![0, 0, 1] ∘ Equiv.swap 0 2) = 0 := by
      rw [semiSymmetrize_apply_succ, sum_perm_finTwo]
      have h0 : (![0, 0, 1] ∘ Equiv.swap 0 2 : Fin 3 → Fin 2) 0 = 1 := rfl
      have hzero : ∀ σ : Equiv.Perm (Fin 2),
          asymmOrderThreeFinTwo
            (Fin.cons ((![0, 0, 1] ∘ Equiv.swap 0 2) 0)
              (Fin.tail (![0, 0, 1] ∘ Equiv.swap 0 2) ∘ σ)) = 0 := fun σ ↦ by
        rw [asymmOrderThreeFinTwo_apply, h0]
        split_ifs with he
        · have := congrFun he 0; simp at this
        · rfl
      rw [hzero 1, hzero (Equiv.swap 0 1), add_zero, smul_zero]
    rw [hL, hs1] at heq
    norm_num at heq
  · ext i
    rw [contractFDeriv_apply, show (3 - 1 : ℕ) = 2 from rfl, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hs2 : semiSymmetrize asymmOrderThreeFinTwo ![0, 1, 0] = 1 / 2 := by
      have := (isSemiSymmetric_succ_iff (semiSymmetrize asymmOrderThreeFinTwo)).mp
        (isSemiSymmetric_semiSymmetrize asymmOrderThreeFinTwo) (Equiv.swap 0 1) 0 ![0, 1]
      have h1 : (Fin.cons 0 (![0, 1] ∘ Equiv.swap 0 1) : Fin 3 → Fin 2) = ![0, 1, 0] := by
        ext k; fin_cases k <;> rfl
      have h2 : (Fin.cons 0 ![0, 1] : Fin 3 → Fin 2) = ![0, 0, 1] := by
        ext k; fin_cases k <;> rfl
      rw [h1, h2] at this
      exact this.trans hs1
    have hzero_other : ∀ m : Fin 3 → Fin 2, m ≠ ![0, 0, 1] → m ≠ ![0, 1, 0] →
        semiSymmetrize asymmOrderThreeFinTwo m = 0 := fun m hm1 hm2 ↦ by
      rw [semiSymmetrize_apply_succ, sum_perm_finTwo]
      have hterm : ∀ σ : Equiv.Perm (Fin 2),
          asymmOrderThreeFinTwo (Fin.cons (m 0) (Fin.tail m ∘ σ)) = 0 := fun σ ↦ by
        rw [asymmOrderThreeFinTwo_apply]
        split_ifs with he
        · have hm0 : m 0 = 0 := congrFun he 0
          have hmt : Fin.tail m ∘ σ = ![0, 1] := funext fun j ↦ by
            simpa using congrFun he j.succ
          rcases eq_one_or_swap_of_perm_finTwo σ with rfl | rfl
          · have hm1' : m 1 = 0 := congrFun hmt 0
            have hm2' : m 2 = 1 := congrFun hmt 1
            exact absurd (funext fun k ↦ by
              fin_cases k
              · exact hm0
              · exact hm1'
              · exact hm2') hm1
          · have hm1' : m 1 = 1 := congrFun hmt 1
            have hm2' : m 2 = 0 := congrFun hmt 0
            exact absurd (funext fun k ↦ by
              fin_cases k
              · exact hm0
              · exact hm1'
              · exact hm2') hm2
        · rfl
      rw [hterm 1, hterm (Equiv.swap 0 1), add_zero, smul_zero]
    fin_cases i
    · change (2 : ℝ) *
          (contractMatrix (semiSymmetrize asymmOrderThreeFinTwo) ![1, 2] 0 0 * ![1, 1] 0 +
            contractMatrix (semiSymmetrize asymmOrderThreeFinTwo) ![1, 2] 0 1 * ![1, 1] 1) =
        ![3, 0] 0
      simp only [contractMatrix_apply_add_two, sum_funFinOne_finTwo, Fin.prod_univ_one]
      have hc00 : consTwoIdx (0 : Fin 2) 0 ![0] = ![0, 0, 0] := by ext k; fin_cases k <;> rfl
      have hc01 : consTwoIdx (0 : Fin 2) 0 ![1] = ![0, 0, 1] := by ext k; fin_cases k <;> rfl
      have hc10 : consTwoIdx (0 : Fin 2) 1 ![0] = ![0, 1, 0] := by ext k; fin_cases k <;> rfl
      have hc11 : consTwoIdx (0 : Fin 2) 1 ![1] = ![0, 1, 1] := by ext k; fin_cases k <;> rfl
      rw [hc00, hc01, hc10, hc11, hzero_other ![0, 0, 0] (by decide) (by decide),
        hzero_other ![0, 1, 1] (by decide) (by decide), hs1, hs2]
      norm_num
    · change (2 : ℝ) *
          (contractMatrix (semiSymmetrize asymmOrderThreeFinTwo) ![1, 2] 1 0 * ![1, 1] 0 +
            contractMatrix (semiSymmetrize asymmOrderThreeFinTwo) ![1, 2] 1 1 * ![1, 1] 1) =
        ![3, 0] 1
      simp only [contractMatrix_apply_add_two, sum_funFinOne_finTwo, Fin.prod_univ_one]
      have hc00 : consTwoIdx (1 : Fin 2) 0 ![0] = ![1, 0, 0] := by ext k; fin_cases k <;> rfl
      have hc01 : consTwoIdx (1 : Fin 2) 0 ![1] = ![1, 0, 1] := by ext k; fin_cases k <;> rfl
      have hc10 : consTwoIdx (1 : Fin 2) 1 ![0] = ![1, 1, 0] := by ext k; fin_cases k <;> rfl
      have hc11 : consTwoIdx (1 : Fin 2) 1 ![1] = ![1, 1, 1] := by ext k; fin_cases k <;> rfl
      rw [hc00, hc01, hc10, hc11,
        hzero_other ![1, 0, 0] (by decide) (by decide),
        hzero_other ![1, 0, 1] (by decide) (by decide),
        hzero_other ![1, 1, 0] (by decide) (by decide),
        hzero_other ![1, 1, 1] (by decide) (by decide)]
      norm_num

end Witnesses

end Hypermatrix
