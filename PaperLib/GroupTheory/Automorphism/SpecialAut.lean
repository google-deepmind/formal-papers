module

public import PaperLib.Dynamics.Surface.RankTwoAut
public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import PaperLib.GroupTheory.Automorphism.NielsenGeneration

/-!
# Special Automorphism Groups of Free Groups, Finite Subgroup Embeddings, and Perfection

General-rank theory of $\mathrm{SAut}(F_n)$ for $F_n = \mathrm{FreeGroup}(\mathrm{Fin}\,n)$,
built over `TauCeti`'s `FreeGroup.expSum` and elementary Nielsen automorphisms
`TauCeti.FreeGroup.permAut`, `TauCeti.FreeGroup.invertAut`, and `TauCeti.FreeGroup.nielsenMul`:

- **Abelianization and $\mathrm{SAut}(F_n)$**: `FreeGroup.abMatrix`, `FreeGroup.abGLHom`,
  `FreeGroup.specialAut`, `FreeGroup.specialAutToSL`, rank-$0/1$ triviality, rank-$2$
  compatibility with `FreeGroup.abMatrixTwo` and `FreeGroup.specialAutTwo`, and surjectivity onto
  $\mathrm{SL}_n(\mathbb{Z})$ (`FreeGroup.specialAutToSL_surjective`).
- **Finite subgroup embeddings**: `FreeGroup.signedPermSubgroup` ($B_n$),
  `FreeGroup.signedSpecialSubgroup` ($K_n$), `FreeGroup.evenSignSubgroup`,
  `FreeGroup.altSubgroup` ($A_n$), `FreeGroup.evenSignedPermSubgroup` ($D_n'$),
  `FreeGroup.symmNextHom` ($S_{n+1}$), and `FreeGroup.altNextHom` ($A_{n+1}$), with exact
  cardinalities and properness $D_n' < K_n$.
- **Gersten transvections and relations**: `FreeGroup.rhoTransvection`,
  `FreeGroup.lambdaTransvection`, `FreeGroup.gerstenW`, signed-permutation conjugation, and
  Gersten's relations $(r_1)$--$(r_4)$ including mixed commutators.
- **Generation, perfection, stabilization, and mod-$2$ reduction**:
  `FreeGroup.closure_transvections_eq_top` ($n \ge 2$),
  `FreeGroup.isPerfect_specialAut` ($n \ge 3$), `FreeGroup.not_isPerfect_specialAut_two` ($n = 2$),
  `FreeGroup.embSpecialAutSucc`, and surjective `FreeGroup.toSLModTwo`.

## References

* Reemon Spector, *On the Smallest Non-trivial Action of SAut(Fn) for Small n*, arXiv:2108.13152
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace FreeGroup

/-! ### Abelianization, Determinant-One Subgroup, and Rank-One / Rank-Two Bridges -/

section AbelianizationGeneral

/-- Abelianization matrix $\mathrm{ab}(\varphi) \in \mathrm{Mat}_n(\mathbb{Z})$ of
$\varphi \in \mathrm{Aut}(F_n)$, with $(i, j)$-entry `(expSum (φ (of j))).toAdd i`. -/
def abMatrix {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ (expSum (φ (of j))).toAdd i
lemma abMatrix_def {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    abMatrix φ = fun i j ↦ (expSum (φ (of j))).toAdd i := rfl
@[simp, grind =] lemma abMatrix_apply {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (i j : Fin n) :
    abMatrix φ i j = (expSum (φ (of j))).toAdd i := rfl
theorem expSum_aut_apply {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (i : Fin n)
    (w : FreeGroup (Fin n)) :
    (expSum (φ w)).toAdd i = ∑ j : Fin n, abMatrix φ i j * (expSum w).toAdd j :=
  expSum_map_end φ.toMonoidHom i w
@[simp, grind =] theorem abMatrix_one (n : ℕ) :
    abMatrix (1 : MulAut (FreeGroup (Fin n))) = 1 := by
  ext i j
  rw [abMatrix_apply, MulAut.one_apply, expSum_of, toAdd_ofAdd, Pi.single_apply, Matrix.one_apply]
@[simp, grind =] theorem abMatrix_mul {n : ℕ} (φ ψ : MulAut (FreeGroup (Fin n))) :
    abMatrix (φ * ψ) = abMatrix φ * abMatrix ψ := by
  ext i j; rw [abMatrix_apply, MulAut.mul_apply, expSum_aut_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl
@[simp, grind =] theorem abMatrix_conj {n : ℕ} (u : FreeGroup (Fin n)) :
    abMatrix (MulAut.conj u) = 1 := by
  ext i j
  rw [abMatrix_apply, MulAut.conj_apply, expSum_conj, expSum_of, toAdd_ofAdd, Pi.single_apply,
    Matrix.one_apply]

/-- Abelianization homomorphism $\mathrm{ab} : \mathrm{Aut}(F_n) \to \mathrm{GL}_n(\mathbb{Z})$. -/
def abGLHom (n : ℕ) :
    MulAut (FreeGroup (Fin n)) →* Matrix.GeneralLinearGroup (Fin n) ℤ where
  toFun φ := ⟨abMatrix φ, abMatrix φ⁻¹,
    by rw [← abMatrix_mul, mul_inv_cancel, abMatrix_one],
    by rw [← abMatrix_mul, inv_mul_cancel, abMatrix_one]⟩
  map_one' := Units.ext (abMatrix_one n)
  map_mul' φ ψ := Units.ext (abMatrix_mul φ ψ)
@[simp, grind =] theorem coe_abGLHom {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    (abGLHom n φ : Matrix (Fin n) (Fin n) ℤ) = abMatrix φ := rfl

/-- Special automorphism group $\mathrm{SAut}(F_n) = \ker(\det \circ \mathrm{ab})$. -/
noncomputable def specialAut (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) :=
  (Matrix.GeneralLinearGroup.det.comp (abGLHom n)).ker
lemma specialAut_def (n : ℕ) :
    (specialAut n : Set (MulAut (FreeGroup (Fin n)))) =
      ((Matrix.GeneralLinearGroup.det.comp (abGLHom n)).ker :
        Set (MulAut (FreeGroup (Fin n)))) := rfl
instance specialAut_normal (n : ℕ) : (specialAut n).Normal := MonoidHom.normal_ker _
@[simp, grind =] theorem mem_specialAut_iff {n : ℕ} {φ : MulAut (FreeGroup (Fin n))} :
    φ ∈ specialAut n ↔ (abMatrix φ).det = 1 := by
  rw [specialAut, MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff]; rfl
theorem conj_mem_specialAut {n : ℕ} (u : FreeGroup (Fin n)) :
    MulAut.conj u ∈ specialAut n := by simp

/-- Restricted abelianization $\mathrm{ab}_+ : \mathrm{SAut}(F_n) \to \mathrm{SL}_n(\mathbb{Z})$. -/
noncomputable def specialAutToSL (n : ℕ) :
    specialAut n →* Matrix.SpecialLinearGroup (Fin n) ℤ where
  toFun φ := ⟨abMatrix φ.val, mem_specialAut_iff.mp φ.property⟩
  map_one' := Subtype.ext (abMatrix_one n)
  map_mul' φ ψ := Subtype.ext (abMatrix_mul φ.val ψ.val)
lemma specialAutToSL_def (n : ℕ) (φ : specialAut n) :
    specialAutToSL n φ = ⟨abMatrix φ.val, mem_specialAut_iff.mp φ.property⟩ := rfl
@[simp, grind =] theorem coe_specialAutToSL {n : ℕ} (φ : specialAut n) :
    (specialAutToSL n φ : Matrix (Fin n) (Fin n) ℤ) = abMatrix φ.val := rfl
theorem specialAut_zero_eq_bot : specialAut 0 = ⊥ :=
  eq_bot_iff.mpr fun _ _ ↦ mulAut_ext_of fun i ↦ i.elim0
theorem specialAut_one_eq_bot : specialAut 1 = ⊥ := by
  rw [eq_bot_iff]; intro φ hφ
  rcases TauCeti.FreeGroup.eq_one_or_eq_invertAut_of_unique φ with rfl | rfl
  · rfl
  · exfalso; rw [mem_specialAut_iff, Matrix.det_fin_one] at hφ
    have h00 : abMatrix (TauCeti.FreeGroup.invertAut (default : Fin 1)) 0 0 = -1 := by
      simp [abMatrix_apply]
    rw [h00] at hφ; omega
theorem subsingleton_specialAut_one : Subsingleton (specialAut 1) :=
  ⟨fun a b ↦ Subtype.ext ((Subgroup.mem_bot.mp (specialAut_one_eq_bot ▸ a.property)).trans
    (Subgroup.mem_bot.mp (specialAut_one_eq_bot ▸ b.property)).symm)⟩
theorem expSum_fin_two_eq_expVecTwo (w : FreeGroup (Fin 2)) (i : Fin 2) :
    (expSum w).toAdd i = expVecTwo w i := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of j =>
    rw [expSum_of, toAdd_ofAdd, Pi.single_apply, expVecTwo_of_apply]
    by_cases h : j = i <;> simp [h, Ne.symm]
  | inv_of j _ => simp [Pi.single_apply, eq_comm]
  | mul u v ihu ihv => simp [ihu, ihv]
theorem abMatrix_fin_two_eq_abMatrixTwo (φ : MulAut (FreeGroup (Fin 2))) :
    abMatrix φ = abMatrixTwo φ := by
  ext i j; exact expSum_fin_two_eq_expVecTwo (φ (of j)) i
theorem abGLHom_fin_two_eq_abGLTwoHom : abGLHom 2 = abGLTwoHom := by
  ext φ i j; exact congrFun (congrFun (abMatrix_fin_two_eq_abMatrixTwo φ) i) j
theorem specialAut_two_eq_specialAutTwo : specialAut 2 = specialAutTwo := by
  ext φ; rw [mem_specialAut_iff, mem_specialAutTwo_iff, abMatrix_fin_two_eq_abMatrixTwo]

end AbelianizationGeneral

/-! ### Finite Subgroup Embeddings: $S_n$, $B_n$, $K_n$, $A_n$, $D_n'$, $S_{n+1}$, $A_{n+1}$ -/

section FiniteSubgroupEmbeddings

lemma signedPermAut_true_eq_permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    signedPermAut σ (fun _ ↦ true) = TauCeti.FreeGroup.permAut σ :=
  mulAut_ext_of fun k ↦ by simp [mk_singleton_eq]
lemma signedPermAut_refl_decide_ne_eq_invertAut {n : ℕ} (i : Fin n) :
    signedPermAut (Equiv.refl (Fin n)) (fun k ↦ decide (k ≠ i)) =
      TauCeti.FreeGroup.invertAut i :=
  mulAut_ext_of fun k ↦ by
    by_cases h : k = i <;> simp [mk_singleton_eq, h]
lemma invertAut_comm {α : Type*} [DecidableEq α] (i j : α) :
    Commute (TauCeti.FreeGroup.invertAut i) (TauCeti.FreeGroup.invertAut j) := by
  rw [commute_iff_eq]; refine mulAut_ext_of fun k ↦ ?_; rw [MulAut.mul_apply, MulAut.mul_apply]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj; simp
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]
theorem det_abMatrix_signedPermAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (abMatrix (signedPermAut σ ε)).det =
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, if ε i then (1 : ℤ) else -1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single σ]
  · simp only [abMatrix_apply, signedPermAut_of, mk_singleton_eq,
      Units.smul_def, zsmul_eq_mul]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; cases ε j <;> simp
  · intro τ _ hτ; simp only [Units.smul_def, zsmul_eq_mul, mul_eq_zero]; right
    obtain ⟨j, hj⟩ : ∃ j : Fin n, τ j ≠ σ j := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [abMatrix_apply, signedPermAut_of, mk_singleton_eq]
    cases ε j <;> simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ σ)).elim
@[simp, grind =] theorem det_abMatrix_permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (abMatrix (TauCeti.FreeGroup.permAut σ)).det = (Equiv.Perm.sign σ : ℤ) := by
  rw [← signedPermAut_true_eq_permAut, det_abMatrix_signedPermAut]; simp
@[simp, grind =] theorem det_abMatrix_invertAut {n : ℕ} (i : Fin n) :
    (abMatrix (TauCeti.FreeGroup.invertAut i)).det = -1 := by
  rw [← signedPermAut_refl_decide_ne_eq_invertAut, det_abMatrix_signedPermAut,
    Equiv.Perm.sign_refl, Units.val_one, one_mul, Finset.prod_eq_single i]
  · simp
  · intro k _ hki; simp [hki]
  · intro h; exact (h (Finset.mem_univ i)).elim
private lemma prod_bool_sign_eq_neg_one_pow {n : ℕ} (ε : Fin n → Bool) :
    (∏ i : Fin n, if ε i then (1 : ℤ) else -1) =
      (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin n ↦ ε i = false).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ ε i = false)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ ε i = false), (if ε i then (1 : ℤ) else -1) =
      (-1 : ℤ) ^ (Finset.univ.filter fun i ↦ ε i = false).card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]
    rfl
  have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ ε i = false), (if ε i then (1 : ℤ) else -1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      cases h : ε i; · exact ((Finset.mem_filter.mp hi).2 h).elim
      · simp
  rw [h1, h2, mul_one]
private lemma prod_bool_sign_eq_one_iff {n : ℕ} (ε : Fin n → Bool) :
    (∏ i : Fin n, if ε i then (1 : ℤ) else -1) = 1 ↔
      Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card := by
  rw [prod_bool_sign_eq_neg_one_pow, neg_one_pow_eq_one_iff_even (by decide)]
private lemma prod_bool_sign_beq {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε₁ ε₂ : Fin n → Bool) :
    (∏ i : Fin n, if (ε₂ i == ε₁ (σ i)) then (1 : ℤ) else -1) =
      (∏ i : Fin n, if ε₁ i then (1 : ℤ) else -1) *
        (∏ i : Fin n, if ε₂ i then (1 : ℤ) else -1) := by
  calc _ = (∏ i : Fin n, if ε₁ (σ i) then (1 : ℤ) else -1) *
          (∏ i : Fin n, if ε₂ i then (1 : ℤ) else -1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by cases ε₁ (σ i) <;> cases ε₂ i <;> rfl
    _ = _ := by rw [Fintype.prod_equiv σ _ (fun i ↦ if ε₁ i then (1 : ℤ) else -1) fun _ ↦ rfl]
theorem signedPermAut_mem_specialAut_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    signedPermAut σ ε ∈ specialAut n ↔
      (Equiv.Perm.sign σ : ℤ) * (∏ i : Fin n, if ε i then (1 : ℤ) else -1) = 1 := by
  rw [mem_specialAut_iff, det_abMatrix_signedPermAut]
theorem signedPermAut_mem_specialAut_iff_even {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) :
    signedPermAut σ ε ∈ specialAut n ↔
      (σ ∈ alternatingGroup (Fin n) ↔
        Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card) := by
  rw [signedPermAut_mem_specialAut_iff, Equiv.Perm.mem_alternatingGroup,
    ← prod_bool_sign_eq_one_iff]
  have hε : (∏ i : Fin n, if ε i then (1 : ℤ) else -1) = 1 ∨
      (∏ i : Fin n, if ε i then (1 : ℤ) else -1) = -1 := by
    rw [prod_bool_sign_eq_neg_one_pow]
    rcases Nat.even_or_odd (Finset.univ.filter fun i : Fin n ↦ ε i = false).card with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> rcases hε with hε | hε <;>
    simp [hσ, hε, ← Units.val_inj]
lemma signedPermAut_mul_signedPermAut {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (ε₁ ε₂ : Fin n → Bool) :
    signedPermAut σ₁ ε₁ * signedPermAut σ₂ ε₂ =
      signedPermAut (σ₁ * σ₂) (fun i ↦ ε₂ i == ε₁ (σ₂ i)) :=
  mulAut_ext_of fun i ↦ by
    rw [MulAut.mul_apply, signedPermAut_of, signedPermAut_of]
    cases h₂ : ε₂ i <;> cases h₁ : ε₁ (σ₂ i) <;>
      simp [mk_singleton_eq, signedPermAut_of, h₁, Equiv.Perm.mul_apply]
lemma signedPermAut_inv_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (signedPermAut σ ε)⁻¹ = signedPermAut σ⁻¹ (fun j ↦ ε (σ⁻¹ j)) :=
  inv_eq_of_mul_eq_one_left (mulAut_ext_of fun j ↦ by
    rw [MulAut.mul_apply, MulAut.one_apply, signedPermAut_of, mk_singleton_eq]
    cases h : ε j <;> simp [signedPermAut_of, Equiv.Perm.inv_def, h, mk_singleton_eq])
theorem signedPermAut_injective {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} {ε₁ ε₂ : Fin n → Bool}
    (h : signedPermAut σ₁ ε₁ = signedPermAut σ₂ ε₂) : σ₁ = σ₂ ∧ ε₁ = ε₂ := by
  have hgen : ∀ i : Fin n, σ₁ i = σ₂ i ∧ ε₁ i = ε₂ i := fun i ↦ by
    have hexp := congrArg (fun w ↦ (expSum w).toAdd (σ₁ i)) (DFunLike.congr_fun h (of i))
    rw [signedPermAut_of, signedPermAut_of, mk_singleton_eq, mk_singleton_eq] at hexp
    have hfst : σ₂ i = σ₁ i := by
      by_contra hne
      cases h1 : ε₁ i <;> cases h2 : ε₂ i <;>
        simp [h1, h2, Pi.single_eq_of_ne (Ne.symm hne)] at hexp
    refine ⟨hfst.symm, ?_⟩; rw [hfst] at hexp
    cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hexp ⊢
  exact ⟨Equiv.ext fun i ↦ (hgen i).1, funext fun i ↦ (hgen i).2⟩

/-- Hyperoctahedral subgroup $B_n \le \mathrm{Aut}(F_n)$ of signed-permutation automorphisms. -/
def signedPermSubgroup (n : ℕ) : Subgroup (MulAut (FreeGroup (Fin n))) where
  carrier := { φ | ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), φ = signedPermAut σ ε }
  mul_mem' := by
    rintro _ _ ⟨σ₁, ε₁, rfl⟩ ⟨σ₂, ε₂, rfl⟩
    exact ⟨_, _, signedPermAut_mul_signedPermAut σ₁ σ₂ ε₁ ε₂⟩
  one_mem' := ⟨Equiv.refl (Fin n), fun _ ↦ true, (signedPermAut_refl n).symm⟩
  inv_mem' := by rintro _ ⟨σ, ε, rfl⟩; exact ⟨_, _, signedPermAut_inv_eq σ ε⟩
@[simp, grind =] lemma mem_signedPermSubgroup_iff {n : ℕ} {φ : MulAut (FreeGroup (Fin n))} :
    φ ∈ signedPermSubgroup n ↔ ∃ σ ε, φ = signedPermAut σ ε := Iff.rfl
theorem natCard_signedPermSubgroup (n : ℕ) :
    Nat.card (signedPermSubgroup n) = 2 ^ n * n.factorial := by
  let e : Equiv.Perm (Fin n) × (Fin n → Bool) ≃ signedPermSubgroup n :=
    Equiv.ofBijective (fun p ↦ ⟨signedPermAut p.1 p.2, ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun _ _ h ↦ let ⟨hσ, hε⟩ := signedPermAut_injective (Subtype.ext_iff.mp h)
        Prod.ext hσ hε, fun ⟨_, σ, ε, rfl⟩ ↦ ⟨(σ, ε), rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_perm, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin, mul_comm]

/-- Subgroup $K_n = B_n \cap \mathrm{SAut}(F_n) \le \mathrm{SAut}(F_n)$. -/
noncomputable def signedSpecialSubgroup (n : ℕ) : Subgroup (specialAut n) :=
  (signedPermSubgroup n).subgroupOf (specialAut n)
lemma signedSpecialSubgroup_def (n : ℕ) :
    signedSpecialSubgroup n = (signedPermSubgroup n).subgroupOf (specialAut n) := rfl
@[simp, grind =] lemma mem_signedSpecialSubgroup_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ signedSpecialSubgroup n ↔ ∃ σ ε, φ.val = signedPermAut σ ε := Iff.rfl
theorem mem_signedSpecialSubgroup_iff_even {n : ℕ} {φ : specialAut n} :
    φ ∈ signedSpecialSubgroup n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
        (σ ∈ alternatingGroup (Fin n) ↔
          Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card) ∧
        φ.val = signedPermAut σ ε :=
  ⟨fun ⟨σ, ε, hφ⟩ ↦ ⟨σ, ε, (signedPermAut_mem_specialAut_iff_even σ ε).mp (hφ ▸ φ.property), hφ⟩,
   fun ⟨σ, ε, _, hφ⟩ ↦ ⟨σ, ε, hφ⟩⟩
theorem natCard_signedSpecialSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (signedSpecialSubgroup n) = 2 ^ (n - 1) * n.factorial := by
  let detB : signedPermSubgroup n →* ℤˣ :=
    (Matrix.GeneralLinearGroup.det.comp (abGLHom n)).comp (signedPermSubgroup n).subtype
  have hsurj : Function.Surjective detB := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl; · exact ⟨1, _root_.map_one detB⟩
    · refine ⟨⟨TauCeti.FreeGroup.invertAut ⟨0, by omega⟩,
        ⟨Equiv.refl _, _, (signedPermAut_refl_decide_ne_eq_invertAut _).symm⟩⟩, ?_⟩
      exact Units.ext (det_abMatrix_invertAut ⟨0, by omega⟩)
  have hidx : detB.ker.index = 2 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective detB hsurj).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have hmul : Nat.card detB.ker * 2 = 2 ^ n * n.factorial :=
    calc Nat.card detB.ker * 2 = Nat.card detB.ker * detB.ker.index := by rw [hidx]
      _ = Nat.card (signedPermSubgroup n) := Subgroup.card_mul_index detB.ker
      _ = 2 ^ n * n.factorial := natCard_signedPermSubgroup n
  have hequiv : signedSpecialSubgroup n ≃* detB.ker :=
    { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x ↦ ⟨⟨x.val.val,
        mem_specialAut_iff.mpr (Units.ext_iff.mp (detB.mem_ker.mp x.property))⟩, x.val.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [Nat.card_congr hequiv.toEquiv]; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]; rw [pow_succ', mul_assoc] at hmul; omega

/-- Even-sign subgroup $(\mathbb{Z}/2\mathbb{Z})^{n-1} \le \mathrm{SAut}(F_n)$. -/
noncomputable def evenSignSubgroup (n : ℕ) : Subgroup (specialAut n) where
  carrier := { φ | ∃ ε : Fin n → Bool,
    Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card ∧
      φ.val = signedPermAut (Equiv.refl (Fin n)) ε }
  mul_mem' := by
    rintro _ _ ⟨ε₁, h₁, ha_eq⟩ ⟨ε₂, h₂, hb_eq⟩; refine ⟨fun i ↦ ε₂ i == ε₁ i, ?_, ?_⟩
    · rw [← prod_bool_sign_eq_one_iff]
      simpa [(prod_bool_sign_eq_one_iff ε₁).mpr h₁, (prod_bool_sign_eq_one_iff ε₂).mpr h₂] using
        prod_bool_sign_beq (Equiv.refl (Fin n)) ε₁ ε₂
    · rw [Subgroup.coe_mul, ha_eq, hb_eq, signedPermAut_mul_signedPermAut]; rfl
  one_mem' := ⟨fun _ ↦ true, by simp, (signedPermAut_refl n).symm⟩
  inv_mem' := fun ⟨ε, h, ha_eq⟩ ↦ ⟨ε, h, by rw [Subgroup.coe_inv, ha_eq, signedPermAut_inv_eq]; rfl⟩
@[simp, grind =] lemma mem_evenSignSubgroup_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ evenSignSubgroup n ↔
      ∃ ε : Fin n → Bool, Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card ∧
        φ.val = signedPermAut (Equiv.refl (Fin n)) ε := Iff.rfl
instance isMulCommutative_evenSignSubgroup (n : ℕ) : IsMulCommutative (evenSignSubgroup n) where
  is_comm := ⟨fun x y ↦ by
    obtain ⟨ε₁, _, hx⟩ := mem_evenSignSubgroup_iff.mp x.property
    obtain ⟨ε₂, _, hy⟩ := mem_evenSignSubgroup_iff.mp y.property
    ext1; ext1; rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, hx, hy,
      signedPermAut_mul_signedPermAut, signedPermAut_mul_signedPermAut]
    congr 1; ext i; cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2]⟩
theorem evenSignSubgroup_sq_eq_one {n : ℕ} (x : evenSignSubgroup n) : x * x = 1 := by
  obtain ⟨ε, _, hx⟩ := mem_evenSignSubgroup_iff.mp x.property
  ext1; ext1; change x.val.val * x.val.val = 1; rw [hx, signedPermAut_mul_signedPermAut]
  have heq : (fun i ↦ ε i == ε (Equiv.refl (Fin n) i)) = fun _ ↦ true := funext fun i ↦ by
    cases h : ε i <;> simp [h]
  rw [show Equiv.refl (Fin n) * Equiv.refl (Fin n) = Equiv.refl (Fin n) from rfl, heq,
    signedPermAut_refl]; rfl
theorem natCard_evenSignSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (evenSignSubgroup n) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [Nat.add_sub_cancel]
  let extSign (f : Fin m → Bool) : Fin (m + 1) → Bool :=
    Fin.lastCases (decide (Even (Finset.univ.filter fun i : Fin m ↦ f i = false).card)) f
  have hext_even : ∀ f : Fin m → Bool,
      Even (Finset.univ.filter fun i : Fin (m + 1) ↦ extSign f i = false).card := fun f ↦ by
    rw [← prod_bool_sign_eq_one_iff, Fin.prod_univ_castSucc]
    simp only [extSign, Fin.lastCases_castSucc, Fin.lastCases_last, prod_bool_sign_eq_neg_one_pow]
    rcases Nat.even_or_odd (Finset.univ.filter fun i : Fin m ↦ f i = false).card with he | ho
    · simp [he, he.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]
  let e : (Fin m → Bool) ≃ evenSignSubgroup (m + 1) := Equiv.ofBijective
    (fun f ↦ ⟨⟨signedPermAut (Equiv.refl _) (extSign f), by
      rw [signedPermAut_mem_specialAut_iff_even]; exact iff_of_true (Subgroup.one_mem _)
        (hext_even f)⟩, mem_evenSignSubgroup_iff.mpr ⟨extSign f, hext_even f, rfl⟩⟩)
    ⟨fun f g h ↦ funext fun i ↦ by
      have hε := (signedPermAut_injective (Subtype.ext_iff.mp (Subtype.ext_iff.mp h))).2
      simpa [extSign] using congrFun hε i.castSucc,
    fun ⟨φ, hφ⟩ ↦ by
      obtain ⟨ε, hε, hφ_eq⟩ := mem_evenSignSubgroup_iff.mp hφ
      refine ⟨fun i ↦ ε i.castSucc, Subtype.ext (Subtype.ext ?_)⟩
      rw [hφ_eq]; refine congrArg (signedPermAut (Equiv.refl _)) (funext fun k ↦ ?_)
      induction k using Fin.lastCases with
      | cast i => simp [extSign]
      | last =>
        have hp := (prod_bool_sign_eq_one_iff ε).mpr hε
        rw [Fin.prod_univ_castSucc, prod_bool_sign_eq_neg_one_pow] at hp
        simp only [extSign, Fin.lastCases_last]
        rcases Nat.even_or_odd
            (Finset.univ.filter fun i : Fin m ↦ ε i.castSucc = false).card with he | ho
        · rw [he.neg_one_pow, one_mul] at hp
          cases hlast : ε (Fin.last m) <;> simp [hlast, he] at hp ⊢
        · rw [ho.neg_one_pow, neg_one_mul] at hp
          cases hlast : ε (Fin.last m) <;> simp [hlast, Nat.not_even_iff_odd.mpr ho] at hp ⊢⟩
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin]

theorem permAut_injective {α : Type*} :
    Function.Injective (TauCeti.FreeGroup.permAut (α := α)) := fun _ _ h ↦
  Equiv.ext fun i ↦ FreeGroup.of_injective (by
    simpa [TauCeti.FreeGroup.permAut_of] using DFunLike.congr_fun h (of i))

/-- Canonical embedding $A_n \hookrightarrow \mathrm{SAut}(F_n)$. -/
noncomputable def altSubgroupHom (n : ℕ) : alternatingGroup (Fin n) →* specialAut n where
  toFun σ := ⟨TauCeti.FreeGroup.permAut σ.val, by
    rw [mem_specialAut_iff, det_abMatrix_permAut, Equiv.Perm.mem_alternatingGroup.mp σ.property]
    rfl⟩
  map_one' := Subtype.ext (_root_.map_one (TauCeti.FreeGroup.permAut (α := Fin n)))
  map_mul' σ₁ σ₂ := Subtype.ext
    (_root_.map_mul (TauCeti.FreeGroup.permAut (α := Fin n)) σ₁.val σ₂.val)
@[simp, grind =] lemma coe_altSubgroupHom (n : ℕ) (σ : alternatingGroup (Fin n)) :
    (altSubgroupHom n σ : MulAut (FreeGroup (Fin n))) = TauCeti.FreeGroup.permAut σ.val := rfl
theorem altSubgroupHom_injective (n : ℕ) : Function.Injective (altSubgroupHom n) :=
  fun _ _ h ↦ Subtype.ext (permAut_injective (Subtype.ext_iff.mp h))
/-- Canonical alternating subgroup $A_n \le \mathrm{SAut}(F_n)$. -/
noncomputable def altSubgroup (n : ℕ) : Subgroup (specialAut n) := (altSubgroupHom n).range
@[simp, grind =] lemma mem_altSubgroup_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ altSubgroup n ↔
      ∃ σ ∈ alternatingGroup (Fin n), φ.val = TauCeti.FreeGroup.permAut σ :=
  ⟨fun ⟨⟨σ, hσ⟩, h⟩ ↦ ⟨σ, hσ, by rw [← h]; rfl⟩,
   fun ⟨σ, hσ, hφ⟩ ↦ ⟨⟨σ, hσ⟩, Subtype.ext hφ.symm⟩⟩
theorem natCard_altSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (altSubgroup n) = n.factorial / 2 := by
  have hnt : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have h1 : Nat.card (altSubgroup n) = Nat.card (alternatingGroup (Fin n)) :=
    (Nat.card_congr (Equiv.ofInjective (altSubgroupHom n) (altSubgroupHom_injective n))).symm
  rw [h1, nat_card_alternatingGroup, Nat.card_fin]

/-- Even signed-permutation subgroup $D_n' = (\mathbb{Z}/2\mathbb{Z})^{n-1} \rtimes A_n \le
\mathrm{SAut}(F_n)$. -/
noncomputable def evenSignedPermSubgroup (n : ℕ) : Subgroup (specialAut n) where
  carrier := { φ | ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    σ ∈ alternatingGroup (Fin n) ∧
      Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card ∧ φ.val = signedPermAut σ ε }
  mul_mem' := by
    rintro _ _ ⟨σ₁, ε₁, hσ₁, hε₁, ha_eq⟩ ⟨σ₂, ε₂, hσ₂, hε₂, hb_eq⟩
    refine ⟨σ₁ * σ₂, fun i ↦ ε₂ i == ε₁ (σ₂ i), Subgroup.mul_mem _ hσ₁ hσ₂, ?_, ?_⟩
    · rw [← prod_bool_sign_eq_one_iff, prod_bool_sign_beq,
        (prod_bool_sign_eq_one_iff ε₁).mpr hε₁, (prod_bool_sign_eq_one_iff ε₂).mpr hε₂, one_mul]
    · rw [Subgroup.coe_mul, ha_eq, hb_eq, signedPermAut_mul_signedPermAut]
  one_mem' := ⟨1, fun _ ↦ true, Subgroup.one_mem _, by simp, (signedPermAut_refl n).symm⟩
  inv_mem' := by
    rintro _ ⟨σ, ε, hσ, hε, ha_eq⟩
    refine ⟨σ⁻¹, fun j ↦ ε (σ⁻¹ j), Subgroup.inv_mem _ hσ, ?_, ?_⟩
    · have hperm : (∏ j : Fin n, if ε (σ⁻¹ j) then (1 : ℤ) else -1) =
          ∏ j : Fin n, if ε j then (1 : ℤ) else -1 := Fintype.prod_equiv σ⁻¹ _ _ fun _ ↦ rfl
      rw [← prod_bool_sign_eq_one_iff, hperm]; exact (prod_bool_sign_eq_one_iff ε).mpr hε
    · rw [Subgroup.coe_inv, ha_eq, signedPermAut_inv_eq]
@[simp, grind =] lemma mem_evenSignedPermSubgroup_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ evenSignedPermSubgroup n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), σ ∈ alternatingGroup (Fin n) ∧
        Even (Finset.univ.filter fun i : Fin n ↦ ε i = false).card ∧
        φ.val = signedPermAut σ ε := Iff.rfl
theorem evenSignedPermSubgroup_le_signedSpecialSubgroup (n : ℕ) :
    evenSignedPermSubgroup n ≤ signedSpecialSubgroup n := fun _ ⟨σ, ε, _, _, h⟩ ↦ ⟨σ, ε, h⟩
theorem evenSignedPermSubgroup_eq_sup (n : ℕ) :
    evenSignedPermSubgroup n = evenSignSubgroup n ⊔ altSubgroup n := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro ⟨φ, hφ⟩ ⟨σ, ε, hσ, hε, hφ_eq⟩
    have hε_mem : signedPermAut (Equiv.refl (Fin n)) ε ∈ specialAut n := by
      rw [signedPermAut_mem_specialAut_iff_even]; exact iff_of_true (Subgroup.one_mem _) hε
    have hσ_mem : signedPermAut σ (fun _ ↦ true) ∈ specialAut n := by
      rw [signedPermAut_mem_specialAut_iff_even]; exact iff_of_true hσ (by simp)
    have hfac : (⟨φ, hφ⟩ : specialAut n) =
        ⟨signedPermAut σ (fun _ ↦ true), hσ_mem⟩ *
          ⟨signedPermAut (Equiv.refl (Fin n)) ε, hε_mem⟩ := by
      ext1; rw [Subgroup.coe_mul, hφ_eq, signedPermAut_mul_signedPermAut]; congr 1
    rw [hfac]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (mem_altSubgroup_iff.mpr
      ⟨σ, hσ, signedPermAut_true_eq_permAut σ⟩))
      (Subgroup.mem_sup_left (mem_evenSignSubgroup_iff.mpr ⟨ε, hε, rfl⟩))
  · rintro φ hφ; obtain ⟨ε, hε, hφ_eq⟩ := mem_evenSignSubgroup_iff.mp hφ
    exact ⟨1, ε, Subgroup.one_mem _, hε, hφ_eq⟩
  · rintro φ hφ; obtain ⟨σ, hσ, hφ_eq⟩ := mem_altSubgroup_iff.mp hφ
    exact ⟨σ, fun _ ↦ true, hσ, by simp, hφ_eq.trans (signedPermAut_true_eq_permAut σ).symm⟩
theorem evenSignSubgroup_inf_altSubgroup_eq_bot (n : ℕ) :
    evenSignSubgroup n ⊓ altSubgroup n = ⊥ := by
  rw [eq_bot_iff]; rintro φ ⟨h₁, h₂⟩
  obtain ⟨ε, _, h₁⟩ := mem_evenSignSubgroup_iff.mp h₁
  obtain ⟨σ, _, h₂⟩ := mem_altSubgroup_iff.mp h₂
  obtain ⟨rfl, rfl⟩ :=
    signedPermAut_injective (h₁.symm.trans (h₂.trans (signedPermAut_true_eq_permAut σ).symm))
  ext1; rw [h₁, signedPermAut_refl]; rfl
theorem natCard_evenSignedPermSubgroup {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (evenSignedPermSubgroup n) = 2 ^ (n - 1) * (n.factorial / 2) := by
  let toD : altSubgroup n × evenSignSubgroup n → evenSignedPermSubgroup n := fun p ↦
    ⟨p.1.val * p.2.val, by
      rw [evenSignedPermSubgroup_eq_sup]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right p.1.property)
        (Subgroup.mem_sup_left p.2.property)⟩
  have hbij : Function.Bijective toD := by
    refine ⟨fun ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ h ↦ ?_, fun ⟨φ, hφ⟩ ↦ ?_⟩
    · obtain ⟨σ₁, _, ha₁_eq⟩ := mem_altSubgroup_iff.mp ha₁
      obtain ⟨ε₁, _, hb₁_eq⟩ := mem_evenSignSubgroup_iff.mp hb₁
      obtain ⟨σ₂, _, ha₂_eq⟩ := mem_altSubgroup_iff.mp ha₂
      obtain ⟨ε₂, _, hb₂_eq⟩ := mem_evenSignSubgroup_iff.mp hb₂
      have heq : a₁.val * b₁.val = a₂.val * b₂.val := congrArg (fun x ↦ x.val.val) h
      rw [ha₁_eq, hb₁_eq, ha₂_eq, hb₂_eq, ← signedPermAut_true_eq_permAut σ₁,
        ← signedPermAut_true_eq_permAut σ₂, signedPermAut_mul_signedPermAut,
        signedPermAut_mul_signedPermAut] at heq
      obtain ⟨hσ, hε⟩ := signedPermAut_injective heq
      have hσ' : σ₁ = σ₂ := by simpa using hσ
      have hε' : ε₁ = ε₂ := funext fun i ↦ by
        have hi := congrFun hε i; cases h1 : ε₁ i <;> cases h2 : ε₂ i <;> simp [h1, h2] at hi ⊢
      exact Prod.ext (Subtype.ext (Subtype.ext (by rw [ha₁_eq, ha₂_eq, hσ'])))
        (Subtype.ext (Subtype.ext (by rw [hb₁_eq, hb₂_eq, hε'])))
    · obtain ⟨σ, ε, hσ, hε, hφ_eq⟩ := mem_evenSignedPermSubgroup_iff.mp hφ
      have hσ_mem : signedPermAut σ (fun _ ↦ true) ∈ specialAut n := by
        rw [signedPermAut_mem_specialAut_iff_even]; exact iff_of_true hσ (by simp)
      have hε_mem : signedPermAut (Equiv.refl (Fin n)) ε ∈ specialAut n := by
        rw [signedPermAut_mem_specialAut_iff_even]; exact iff_of_true (Subgroup.one_mem _) hε
      refine ⟨(⟨⟨_, hσ_mem⟩, mem_altSubgroup_iff.mpr ⟨σ, hσ, signedPermAut_true_eq_permAut σ⟩⟩,
        ⟨⟨_, hε_mem⟩, mem_evenSignSubgroup_iff.mpr ⟨ε, hε, rfl⟩⟩), ?_⟩
      ext1; ext1; dsimp only [toD]; rw [Subgroup.coe_mul, hφ_eq, signedPermAut_mul_signedPermAut]
      congr 1
  rw [← Nat.card_congr (Equiv.ofBijective toD hbij), Nat.card_prod, natCard_altSubgroup hn,
    natCard_evenSignSubgroup (by omega : 1 ≤ n), mul_comm]
theorem evenSignedPermSubgroup_lt_signedSpecialSubgroup {n : ℕ} (hn : 2 ≤ n) :
    evenSignedPermSubgroup n < signedSpecialSubgroup n := by
  refine lt_of_le_of_ne (evenSignedPermSubgroup_le_signedSpecialSubgroup n) fun heq ↦ ?_
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hmem :
      TauCeti.FreeGroup.invertAut i₀ * TauCeti.FreeGroup.permAut (Equiv.swap i₀ i₁) ∈
        specialAut n := by
    rw [mem_specialAut_iff, abMatrix_mul, Matrix.det_mul, det_abMatrix_invertAut,
      det_abMatrix_permAut, Equiv.Perm.sign_swap hne]
    rfl
  have h1 :
      TauCeti.FreeGroup.invertAut i₀ * TauCeti.FreeGroup.permAut (Equiv.swap i₀ i₁) =
        signedPermAut (Equiv.swap i₀ i₁) (fun k ↦ decide (Equiv.swap i₀ i₁ k ≠ i₀)) := by
    rw [← signedPermAut_refl_decide_ne_eq_invertAut, ← signedPermAut_true_eq_permAut,
      signedPermAut_mul_signedPermAut]; congr 1
    ext k; cases decide (Equiv.swap i₀ i₁ k ≠ i₀) <;> rfl
  have hK :
      (⟨TauCeti.FreeGroup.invertAut i₀ * TauCeti.FreeGroup.permAut (Equiv.swap i₀ i₁), hmem⟩ :
          specialAut n) ∈ signedSpecialSubgroup n :=
    ⟨Equiv.swap i₀ i₁, fun k ↦ decide (Equiv.swap i₀ i₁ k ≠ i₀), h1⟩
  rw [← heq, mem_evenSignedPermSubgroup_iff] at hK
  obtain ⟨σ, _, hσ, _, hσ_eq⟩ := hK
  obtain ⟨hswap, _⟩ := signedPermAut_injective (h1.symm.trans hσ_eq)
  rw [← hswap, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hne] at hσ
  exact absurd hσ (by decide)
lemma expSum_lastCases_of {n : ℕ} (i : Fin n) (k : Fin (n + 1)) :
    (expSum (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of k)).toAdd i =
      if k = i.castSucc then 1 else 0 := by
  induction k using Fin.lastCases with
  | last => simp [Fin.lastCases_last, (Fin.castSucc_ne_last i).symm]
  | cast j =>
    rw [Fin.lastCases_castSucc, expSum_of, toAdd_ofAdd, Pi.single_apply]
    by_cases h : j = i <;> simp [h, Ne.symm, Fin.castSucc_inj]

/-- Generator image homomorphism $F_n \to F_n$ underlying `FreeGroup.symmNextHom`. -/
def symmNextEnd {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i ↦
    Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ i.castSucc) *
      (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ (Fin.last n)))⁻¹
@[simp, grind =] lemma symmNextEnd_of {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    symmNextEnd σ (of i) =
      Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ i.castSucc) *
        (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ (Fin.last n)))⁻¹ :=
  FreeGroup.lift_apply_of
@[simp, grind =] lemma symmNextEnd_lastCases {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    symmNextEnd σ (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of k) =
      Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ k) *
        (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ (Fin.last n)))⁻¹ := by
  induction k using Fin.lastCases <;> simp [Fin.lastCases_last, Fin.lastCases_castSucc]
lemma symmNextEnd_comp {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (n + 1))) :
    (symmNextEnd σ₁).comp (symmNextEnd σ₂) = symmNextEnd (σ₁ * σ₂) := by
  apply FreeGroup.ext_hom; intro i
  rw [MonoidHom.comp_apply, symmNextEnd_of, symmNextEnd_of, _root_.map_mul, _root_.map_inv,
    symmNextEnd_lastCases, symmNextEnd_lastCases, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  group
lemma symmNextEnd_one (n : ℕ) :
    symmNextEnd (1 : Equiv.Perm (Fin (n + 1))) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom; intro i; simp [Fin.lastCases_castSucc, Fin.lastCases_last]

/-- Canonical embedding $S_{n+1} \hookrightarrow \mathrm{Aut}(F_n)$ acting by
$a_i \mapsto w_{\sigma(i)} w_{\sigma(n)}^{-1}$ where $w_k = a_k$ ($k < n$) and $w_n = 1$. -/
def symmNextHom (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* MulAut (FreeGroup (Fin n)) where
  toFun σ :=
    { toFun := symmNextEnd σ, invFun := symmNextEnd σ⁻¹
      left_inv := fun x ↦ by
        have h := DFunLike.congr_fun (symmNextEnd_comp σ⁻¹ σ) x
        rw [inv_mul_cancel, symmNextEnd_one, MonoidHom.id_apply] at h; exact h
      right_inv := fun x ↦ by
        have h := DFunLike.congr_fun (symmNextEnd_comp σ σ⁻¹) x
        rw [mul_inv_cancel, symmNextEnd_one, MonoidHom.id_apply] at h; exact h
      map_mul' := fun x y ↦ _root_.map_mul (symmNextEnd σ) x y }
  map_one' := mulAut_ext_of fun i ↦ DFunLike.congr_fun (symmNextEnd_one n) (of i)
  map_mul' σ₁ σ₂ := mulAut_ext_of fun i ↦ DFunLike.congr_fun (symmNextEnd_comp σ₁ σ₂).symm (of i)
@[simp, grind =] lemma symmNextHom_of (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    symmNextHom n σ (of i) =
      Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ i.castSucc) *
        (Fin.lastCases (motive := fun _ ↦ FreeGroup (Fin n)) 1 of (σ (Fin.last n)))⁻¹ :=
  symmNextEnd_of σ i
theorem symmNextHom_injective (n : ℕ) : Function.Injective (symmNextHom n) := by
  rw [injective_iff_map_eq_one]; intro σ hσ
  have hlast : σ (Fin.last n) = Fin.last n := by
    by_contra hne; obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne
    have hexp := congrArg (fun w ↦ (expSum w).toAdd j) (DFunLike.congr_fun hσ (of j))
    rw [symmNextHom_of, MulAut.one_apply, ← hj, Fin.lastCases_castSucc, _root_.map_mul,
      _root_.map_inv, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, expSum_of, toAdd_ofAdd,
      Pi.single_eq_same, expSum_lastCases_of] at hexp
    split_ifs at hexp <;> omega
  refine Equiv.ext fun k ↦ ?_; induction k using Fin.lastCases with
  | last => exact hlast
  | cast i =>
    have hexp := congrArg (fun w ↦ (expSum w).toAdd i) (DFunLike.congr_fun hσ (of i))
    rw [symmNextHom_of, MulAut.one_apply, hlast, Fin.lastCases_last, inv_one, mul_one,
      expSum_of, toAdd_ofAdd, Pi.single_eq_same, expSum_lastCases_of] at hexp
    split_ifs at hexp with heq; · exact heq
    · omega
private def symmNextGen {n : ℕ} (i : Fin (n + 1)) : MulAut (FreeGroup (Fin n)) :=
  symmNextHom n (Equiv.swap i (Fin.last n))
@[simp, grind =] theorem symmNextHom_swap_castSucc {n : ℕ} (i j : Fin n) :
    symmNextHom n (Equiv.swap i.castSucc j.castSucc) = TauCeti.FreeGroup.permAut (Equiv.swap i j) :=
  mulAut_ext_of fun k ↦ by
    have hlast : Equiv.swap i.castSucc j.castSucc (Fin.last n) = Fin.last n :=
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm
    have hsw : Equiv.swap i.castSucc j.castSucc k.castSucc = (Equiv.swap i j k).castSucc := by
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki hkj; simp
      · subst hki; simp
      · subst hkj; simp
      · simp [Equiv.swap_apply_of_ne_of_ne, hki, hkj, Fin.castSucc_inj.ne.mpr hki,
          Fin.castSucc_inj.ne.mpr hkj]
    rw [symmNextHom_of, hlast, hsw, Fin.lastCases_last, Fin.lastCases_castSucc, inv_one,
      mul_one, TauCeti.FreeGroup.permAut_of]
lemma abMatrix_nielsenMul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    abMatrix (TauCeti.FreeGroup.nielsenMul i j hij m) = Matrix.transvection j i m := by
  ext a b; rw [abMatrix_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases hbi : b = i
  · subst hbi
    rw [TauCeti.FreeGroup.nielsenMul_of_left, _root_.map_mul, _root_.map_zpow, toAdd_mul,
      toAdd_zpow, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, expSum_of, expSum_of, toAdd_ofAdd,
      toAdd_ofAdd, Pi.single_apply, Pi.single_apply]
    by_cases ha : a = b; · subst ha; simp [hij, hij.symm]
    · by_cases hj : a = j; · subst hj; simp [ha]
      · simp [ha, hj, Ne.symm hj]
  · rw [TauCeti.FreeGroup.nielsenMul_of_ne i j b hij m hbi, expSum_of, toAdd_ofAdd, Pi.single_apply]
    by_cases ha : a = b <;> simp [ha, Ne.symm, hbi]
theorem nielsenMul_mem_specialAut {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    TauCeti.FreeGroup.nielsenMul i j hij m ∈ specialAut n := by
  rw [mem_specialAut_iff, abMatrix_nielsenMul, Matrix.det_transvection_of_ne j i hij.symm m]
private lemma prod_nielsenStep_apply {n : ℕ} (i : Fin n) :
    let step : Fin n → MulAut (FreeGroup (Fin n)) := fun k ↦
      if h : k = i then 1 else TauCeti.FreeGroup.nielsenMul k i h (-1)
    ∀ (L : List (Fin n)) (_ : L.Nodup) (k : Fin n),
      (L.map step).prod (of k) = if k ∈ L ∧ k ≠ i then of k * (of i)⁻¹ else of k := by
  intro step L hL k; induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha_not, hl_nodup⟩ := List.nodup_cons.mp hL
    simp only [List.map_cons, List.prod_cons, MulAut.mul_apply, ih hl_nodup, List.mem_cons]
    by_cases hak : a = k; · subst hak; by_cases hki : a = i <;> simp [hki, ha_not, step]
    · have hka : k ≠ a := Ne.symm hak; simp only [hka, false_or]
      have h1 : step a (of k) = of k := by
        dsimp only [step]; split_ifs with hai; · rfl
        · exact TauCeti.FreeGroup.nielsenMul_of_ne a i k hai (-1) hka
      have h2 : step a (of i) = of i := by
        dsimp only [step]; split_ifs with hai; · rfl
        · exact TauCeti.FreeGroup.nielsenMul_of_ne a i i hai (-1) (Ne.symm hai)
      split_ifs with hkl; · rw [_root_.map_mul, _root_.map_inv, h1, h2]
      · exact h1
private lemma symmNextGen_castSucc_eq_prod_mul_invertAut {n : ℕ} (i : Fin n) :
    ∃ Q ∈ specialAut n, symmNextGen i.castSucc = Q * TauCeti.FreeGroup.invertAut i := by
  let step : Fin n → MulAut (FreeGroup (Fin n)) := fun k ↦
    if h : k = i then 1 else TauCeti.FreeGroup.nielsenMul k i h (-1)
  refine ⟨((Finset.univ.erase i).toList.map step).prod, Subgroup.list_prod_mem _ fun x hx ↦ ?_,
    mulAut_ext_of fun k ↦ ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; dsimp only [step]; split_ifs with h
    · exact Subgroup.one_mem _
    · exact nielsenMul_mem_specialAut h (-1)
  · rw [MulAut.mul_apply]
    have hst := prod_nielsenStep_apply i (Finset.univ.erase i).toList (Finset.nodup_toList _) k
    by_cases hki : k = i
    · subst hki; rw [symmNextGen, symmNextHom_of, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Fin.lastCases_last, Fin.lastCases_castSucc, one_mul, TauCeti.FreeGroup.invertAut_of_self,
        _root_.map_inv, hst]
      simp
    · rw [symmNextGen, symmNextHom_of, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hki)
        (Fin.castSucc_ne_last k), Equiv.swap_apply_right, Fin.lastCases_castSucc,
        Fin.lastCases_castSucc, TauCeti.FreeGroup.invertAut_of_ne hki, hst]; simp [hki]
theorem det_abMatrix_symmNextHom (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (abMatrix (symmNextHom n σ)).det = (Equiv.Perm.sign σ : ℤ) := by
  let φ : Equiv.Perm (Fin (n + 1)) →* ℤˣ :=
    Matrix.GeneralLinearGroup.det.comp ((abGLHom n).comp (symmNextHom n))
  suffices h : φ σ = Equiv.Perm.sign σ by simpa [φ, Units.ext_iff] using h
  refine Equiv.Perm.swap_induction_on σ (by simp) fun π a b hab ih ↦ ?_
  rw [_root_.map_mul, _root_.map_mul, ih, Equiv.Perm.sign_swap hab]; congr 1
  apply Units.ext
  change (abMatrix (symmNextHom n (Equiv.swap a b))).det = -1
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => exact (hab rfl).elim
    | cast j =>
      rw [Equiv.swap_comm]
      obtain ⟨Q, hQ, hfac⟩ := symmNextGen_castSucc_eq_prod_mul_invertAut j
      rw [← symmNextGen.eq_1, hfac, abMatrix_mul, Matrix.det_mul,
        mem_specialAut_iff.mp hQ, det_abMatrix_invertAut, one_mul]
  | cast i => induction b using Fin.lastCases with
    | last =>
      obtain ⟨Q, hQ, hfac⟩ := symmNextGen_castSucc_eq_prod_mul_invertAut i
      rw [← symmNextGen.eq_1, hfac, abMatrix_mul, Matrix.det_mul,
        mem_specialAut_iff.mp hQ, det_abMatrix_invertAut, one_mul]
    | cast j =>
      have hij : i ≠ j := fun h ↦ hab (congrArg Fin.castSucc h)
      rw [symmNextHom_swap_castSucc, det_abMatrix_permAut, Equiv.Perm.sign_swap hij]; rfl
@[grind =] theorem symmNextHom_mem_specialAut_iff (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    symmNextHom n σ ∈ specialAut n ↔ σ ∈ alternatingGroup (Fin (n + 1)) := by
  rw [mem_specialAut_iff, det_abMatrix_symmNextHom, Equiv.Perm.mem_alternatingGroup,
    Units.ext_iff]; rfl

/-- Canonical embedding $A_{n+1} \hookrightarrow \mathrm{SAut}(F_n)$. -/
noncomputable def altNextHom (n : ℕ) : alternatingGroup (Fin (n + 1)) →* specialAut n where
  toFun σ := ⟨symmNextHom n σ.val, (symmNextHom_mem_specialAut_iff n σ.val).mpr σ.property⟩
  map_one' := Subtype.ext (_root_.map_one (symmNextHom n))
  map_mul' σ₁ σ₂ := Subtype.ext (_root_.map_mul (symmNextHom n) σ₁.val σ₂.val)
@[simp, grind =] lemma coe_altNextHom (n : ℕ) (σ : alternatingGroup (Fin (n + 1))) :
    (altNextHom n σ : MulAut (FreeGroup (Fin n))) = symmNextHom n σ.val := rfl
theorem altNextHom_injective (n : ℕ) : Function.Injective (altNextHom n) :=
  fun _ _ h ↦ Subtype.ext (symmNextHom_injective n (Subtype.ext_iff.mp h))
/-- Canonical stabilized alternating subgroup $A_{n+1} \le \mathrm{SAut}(F_n)$. -/
noncomputable def altNextSubgroup (n : ℕ) : Subgroup (specialAut n) := (altNextHom n).range
@[simp, grind =] lemma mem_altNextSubgroup_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ altNextSubgroup n ↔ ∃ σ ∈ alternatingGroup (Fin (n + 1)), φ.val = symmNextHom n σ :=
  ⟨fun ⟨⟨σ, hσ⟩, h⟩ ↦ ⟨σ, hσ, by rw [← h]; rfl⟩,
   fun ⟨σ, hσ, hφ⟩ ↦ ⟨⟨σ, hσ⟩, Subtype.ext hφ.symm⟩⟩
theorem natCard_altNextSubgroup {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (altNextSubgroup n) = (n + 1).factorial / 2 := by
  have hnt : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h1 : Nat.card (altNextSubgroup n) = Nat.card (alternatingGroup (Fin (n + 1))) :=
    (Nat.card_congr (Equiv.ofInjective (altNextHom n) (altNextHom_injective n))).symm
  rw [h1, nat_card_alternatingGroup, Nat.card_fin]

/-- Extending $\tau \in S_n$ to $S_{n+1}$ by fixing `Fin.last n`. -/
def permCastSuccHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun τ :=
    { toFun := Fin.lastCases (Fin.last n) fun i ↦ (τ i).castSucc
      invFun := Fin.lastCases (Fin.last n) fun i ↦ (τ⁻¹ i).castSucc
      left_inv := fun k ↦ by induction k using Fin.lastCases <;> simp
      right_inv := fun k ↦ by induction k using Fin.lastCases <;> simp }
  map_one' := by ext k; induction k using Fin.lastCases <;> simp
  map_mul' τ₁ τ₂ := by ext k; induction k using Fin.lastCases <;> simp [Equiv.Perm.mul_apply]
@[simp, grind =] lemma permCastSuccHom_last (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    permCastSuccHom n τ (Fin.last n) = Fin.last n := by simp [permCastSuccHom]
@[simp, grind =] lemma permCastSuccHom_castSucc (n : ℕ) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    permCastSuccHom n τ i.castSucc = (τ i).castSucc := by simp [permCastSuccHom]
@[simp, grind =] theorem sign_permCastSuccHom (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (permCastSuccHom n τ) = Equiv.Perm.sign τ := by
  refine Equiv.Perm.swap_induction_on τ (by simp) fun π i j hij ih ↦ ?_
  have hsw : permCastSuccHom n (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
    ext k; induction k using Fin.lastCases with
    | last => simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm
        (Fin.castSucc_ne_last j).symm]
    | cast r =>
      by_cases hri : r = i <;> by_cases hrj : r = j
      · subst hri hrj; contradiction
      · subst hri; simp
      · subst hrj; simp
      · simp [Equiv.swap_apply_of_ne_of_ne, hri, hrj, Fin.castSucc_inj.ne.mpr hri,
          Fin.castSucc_inj.ne.mpr hrj]
  simp only [_root_.map_mul, ih, hsw, Equiv.Perm.sign_swap hij,
    Equiv.Perm.sign_swap (Fin.castSucc_inj.ne.mpr hij)]
theorem symmNextHom_permCastSuccHom (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    symmNextHom n (permCastSuccHom n τ) = TauCeti.FreeGroup.permAut τ :=
  mulAut_ext_of fun i ↦ by
    rw [symmNextHom_of, permCastSuccHom_castSucc, permCastSuccHom_last, Fin.lastCases_last,
      Fin.lastCases_castSucc, inv_one, mul_one, TauCeti.FreeGroup.permAut_of]
theorem altNextHom_mem_altSubgroup_of_fix_last {n : ℕ} (σ : alternatingGroup (Fin (n + 1)))
    (hlast : σ.val (Fin.last n) = Fin.last n) : altNextHom n σ ∈ altSubgroup n := by
  have himg : ∀ i : Fin n, ∃ j : Fin n, σ.val i.castSucc = j.castSucc := fun i ↦ by
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr
      (fun h ↦ (Fin.castSucc_ne_last i) (σ.val.injective (h.trans hlast.symm)))
    exact ⟨j, hj.symm⟩
  let f : Fin n → Fin n := fun i ↦ (himg i).choose
  have hf : ∀ i : Fin n, σ.val i.castSucc = (f i).castSucc := fun i ↦ (himg i).choose_spec
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i₁ i₂ h ↦ Fin.castSucc_inj.mp (σ.val.injective (by rw [hf, hf, h])), rfl⟩)
  have hσ_eq : σ.val = permCastSuccHom n τ := by
    refine Equiv.ext fun k ↦ ?_; induction k using Fin.lastCases with
    | last => rw [permCastSuccHom_last]; exact hlast
    | cast i => rw [permCastSuccHom_castSucc, hf]; rfl
  have hτ_alt : τ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, ← sign_permCastSuccHom, ← hσ_eq]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.property
  exact mem_altSubgroup_iff.mpr ⟨τ, hτ_alt,
    by rw [coe_altNextHom, hσ_eq, symmNextHom_permCastSuccHom]⟩

end FiniteSubgroupEmbeddings

/-! ### Gersten Transvections, Conjugation, and Relations $(r_1)$--$(r_4)$ -/

section GerstenTransvections

/-- Right elementary transvection $\rho_{ij} \in \mathrm{SAut}(F_n)$ ($a_i \mapsto a_i a_j$). -/
noncomputable def rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) : specialAut n :=
  ⟨TauCeti.FreeGroup.nielsenMul i j hij 1, nielsenMul_mem_specialAut hij 1⟩
lemma coe_rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (rhoTransvection hij : MulAut (FreeGroup (Fin n))) = TauCeti.FreeGroup.nielsenMul i j hij 1 :=
  rfl
@[simp, grind =] lemma rhoTransvection_of_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (rhoTransvection hij).val (of i) = of i * of j := by simp [coe_rhoTransvection]
@[simp, grind =] lemma rhoTransvection_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) : (rhoTransvection hij).val (of k) = of k := by simp [coe_rhoTransvection, hki]
@[simp, grind =] lemma rhoTransvection_symm_of_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (rhoTransvection hij).val.symm (of i) = of i * (of j)⁻¹ := by
  change ((rhoTransvection hij)⁻¹).val (of i) = _; rw [Subgroup.coe_inv, coe_rhoTransvection]; simp
@[simp, grind =] lemma rhoTransvection_symm_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) : (rhoTransvection hij).val.symm (of k) = of k := by
  change ((rhoTransvection hij)⁻¹).val (of k) = _
  rw [Subgroup.coe_inv, coe_rhoTransvection]; simp [hki]
@[simp, grind =] theorem specialAutToSL_rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    specialAutToSL n (rhoTransvection hij) = Matrix.SpecialLinearGroup.transvection hij.symm 1 :=
  Subtype.ext <| by
    rw [coe_specialAutToSL, coe_rhoTransvection, abMatrix_nielsenMul,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection]

/-- Left elementary transvection $\lambda_{ij} \in \mathrm{SAut}(F_n)$ ($a_i \mapsto a_j a_i$). -/
noncomputable def lambdaTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) : specialAut n :=
  ⟨TauCeti.FreeGroup.invertAut i *
      (TauCeti.FreeGroup.nielsenMul i j hij (-1) : MulAut (FreeGroup (Fin n))) *
      TauCeti.FreeGroup.invertAut i,
    by rw [mem_specialAut_iff, abMatrix_mul, abMatrix_mul, Matrix.det_mul, Matrix.det_mul,
         det_abMatrix_invertAut, abMatrix_nielsenMul,
         Matrix.det_transvection_of_ne j i hij.symm (-1)]
       norm_num⟩
lemma coe_lambdaTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (lambdaTransvection hij : MulAut (FreeGroup (Fin n))) =
      TauCeti.FreeGroup.invertAut i *
        (TauCeti.FreeGroup.nielsenMul i j hij (-1) : MulAut (FreeGroup (Fin n))) *
        TauCeti.FreeGroup.invertAut i := rfl
@[simp, grind =] lemma lambdaTransvection_of_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (lambdaTransvection hij).val (of i) = of j * of i := by
  rw [coe_lambdaTransvection, MulAut.mul_apply, MulAut.mul_apply,
    TauCeti.FreeGroup.invertAut_of_self, _root_.map_inv, TauCeti.FreeGroup.nielsenMul_of_left,
    zpow_neg_one, mul_inv_rev, inv_inv, _root_.map_mul, _root_.map_inv,
    TauCeti.FreeGroup.invertAut_of_ne hij.symm, TauCeti.FreeGroup.invertAut_of_self, inv_inv]
@[simp, grind =] lemma lambdaTransvection_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) : (lambdaTransvection hij).val (of k) = of k := by
  rw [coe_lambdaTransvection, MulAut.mul_apply, MulAut.mul_apply,
    TauCeti.FreeGroup.invertAut_of_ne hki, TauCeti.FreeGroup.nielsenMul_of_ne i j k hij (-1) hki,
    TauCeti.FreeGroup.invertAut_of_ne hki]
@[simp, grind =] lemma lambdaTransvection_symm_of_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (lambdaTransvection hij).val.symm (of i) = (of j)⁻¹ * of i := by
  change ((lambdaTransvection hij)⁻¹).val (of i) = _
  rw [Subgroup.coe_inv, coe_lambdaTransvection, mul_inv_rev, mul_inv_rev,
    MulAut.inv_def, TauCeti.FreeGroup.invertAut_symm,
    MulAut.mul_apply, MulAut.mul_apply, TauCeti.FreeGroup.invertAut_of_self, _root_.map_inv,
    show ((TauCeti.FreeGroup.nielsenMul i j hij (-1) : MulAut (FreeGroup (Fin n)))⁻¹) =
      TauCeti.FreeGroup.nielsenMul i j hij 1 from MulEquiv.ext fun x ↦ by simp,
    TauCeti.FreeGroup.nielsenMul_of_left, zpow_one, mul_inv_rev, _root_.map_mul, _root_.map_inv,
    _root_.map_inv, TauCeti.FreeGroup.invertAut_of_ne hij.symm, TauCeti.FreeGroup.invertAut_of_self,
    inv_inv]
@[simp, grind =] lemma lambdaTransvection_symm_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) : (lambdaTransvection hij).val.symm (of k) = of k := by
  change ((lambdaTransvection hij)⁻¹).val (of k) = _
  rw [Subgroup.coe_inv, coe_lambdaTransvection, mul_inv_rev, mul_inv_rev,
    MulAut.inv_def, TauCeti.FreeGroup.invertAut_symm,
    MulAut.mul_apply, MulAut.mul_apply, TauCeti.FreeGroup.invertAut_of_ne hki,
    show ((TauCeti.FreeGroup.nielsenMul i j hij (-1) : MulAut (FreeGroup (Fin n)))⁻¹) =
      TauCeti.FreeGroup.nielsenMul i j hij 1 from MulEquiv.ext fun x ↦ by simp,
    TauCeti.FreeGroup.nielsenMul_of_ne i j k hij 1 hki, TauCeti.FreeGroup.invertAut_of_ne hki]
@[simp, grind =] theorem specialAutToSL_lambdaTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    specialAutToSL n (lambdaTransvection hij) =
      Matrix.SpecialLinearGroup.transvection hij.symm 1 := by
  ext a b
  rw [coe_specialAutToSL, abMatrix_apply, ← specialAutToSL_rhoTransvection hij,
    coe_specialAutToSL, abMatrix_apply]
  by_cases hbi : b = i
  · subst hbi
    rw [lambdaTransvection_of_left, rhoTransvection_of_left, expSum.map_mul, expSum.map_mul,
      toAdd_mul, toAdd_mul, Pi.add_apply, Pi.add_apply, add_comm]
  · rw [lambdaTransvection_of_ne hij hbi, rhoTransvection_of_ne hij hbi]
theorem permAut_conj_rhoTransvection {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) :
    TauCeti.FreeGroup.permAut σ * (rhoTransvection hij).val *
        (TauCeti.FreeGroup.permAut σ)⁻¹ =
      (rhoTransvection (σ.injective.ne hij)).val :=
  TauCeti.FreeGroup.permAut_mul_nielsenMul_mul_inv σ hij 1
theorem permAut_conj_lambdaTransvection {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i ≠ j) :
    TauCeti.FreeGroup.permAut σ * (lambdaTransvection hij).val *
        (TauCeti.FreeGroup.permAut σ)⁻¹ =
      (lambdaTransvection (σ.injective.ne hij)).val :=
  mulAut_ext_of fun k ↦ by
    rw [MulAut.mul_apply, MulAut.mul_apply, ← _root_.map_inv]
    by_cases hk : k = σ i
    · subst hk; simp [Equiv.Perm.inv_def]
    · have hne : σ⁻¹ k ≠ i := fun h ↦ hk (by rw [← h, Equiv.Perm.inv_def, σ.apply_symm_apply])
      rw [TauCeti.FreeGroup.permAut_of, lambdaTransvection_of_ne hij hne,
        TauCeti.FreeGroup.permAut_of, lambdaTransvection_of_ne (σ.injective.ne hij) hk,
        Equiv.Perm.inv_def, σ.apply_symm_apply]
theorem invertAut_conj_rhoTransvection_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    TauCeti.FreeGroup.invertAut i * (rhoTransvection hij).val * TauCeti.FreeGroup.invertAut i =
      ((lambdaTransvection hij)⁻¹).val :=
  mulAut_ext_of fun k ↦ by
    rw [MulAut.mul_apply, MulAut.mul_apply, Subgroup.coe_inv]
    by_cases hki : k = i
    · subst hki; simp [hij.symm]
    · simp [hki]
theorem invertAut_conj_rhoTransvection_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    TauCeti.FreeGroup.invertAut j * (rhoTransvection hij).val * TauCeti.FreeGroup.invertAut j =
      ((rhoTransvection hij)⁻¹).val :=
  mulAut_ext_of fun k ↦ by
    rw [MulAut.mul_apply, MulAut.mul_apply, Subgroup.coe_inv]
    by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hki, hkj]
theorem invertAut_conj_rhoTransvection_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    Commute (TauCeti.FreeGroup.invertAut k) (rhoTransvection hij).val :=
  mulAut_ext_of fun r ↦ by
    rw [MulAut.mul_apply, MulAut.mul_apply]; by_cases hrk : r = k
    · subst hrk; simp [hki]
    · by_cases hri : r = i
      · subst hri; simp [hki.symm, hkj.symm]
      · simp [hri, hrk]
theorem transvection_r1_rho {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) :
    Commute (rhoTransvection hij) (rhoTransvection hkl) := by
  ext1; refine mulAut_ext_of fun a ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hai : a = i
  · subst hai; simp [hik, hjk]
  · by_cases hak : a = k
    · subst hak; simp [hai, hil.symm]
    · simp [hai, hak]
theorem transvection_r1_lambda {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) :
    Commute (lambdaTransvection hij) (lambdaTransvection hkl) := by
  ext1; refine mulAut_ext_of fun a ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hai : a = i
  · subst hai; simp [hik, hjk]
  · by_cases hak : a = k
    · subst hak; simp [hai, hil.symm]
    · simp [hai, hak]
theorem transvection_r1_rho_lambda {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) :
    Commute (rhoTransvection hij) (lambdaTransvection hkl) := by
  ext1; refine mulAut_ext_of fun a ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hai : a = i
  · subst hai; by_cases hak : a = k
    · subst hak; simp [hij.symm, hil.symm, mul_assoc]
    · simp [hak, hjk]
  · by_cases hak : a = k
    · subst hak; simp [hai, hil.symm]
    · simp [hai, hak]
theorem transvection_r2_rho {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅(rhoTransvection hij)⁻¹, rhoTransvection hjk⁆ = rhoTransvection hik := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]
theorem transvection_r2_lambda {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⁅(lambdaTransvection hij)⁻¹, lambdaTransvection hjk⁆ = lambdaTransvection hik := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]
theorem commutator_rho_lambda_inv_eq_rho {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⁅rhoTransvection hij, (lambdaTransvection hjk)⁻¹⁆ = rhoTransvection hik := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]
theorem commutator_rho_lambda_eq_rho_inv {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⁅rhoTransvection hij, lambdaTransvection hjk⁆ = (rhoTransvection hik)⁻¹ := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]
theorem commutator_lambda_rho_inv_eq_lambda {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⁅lambdaTransvection hij, (rhoTransvection hjk)⁻¹⁆ = lambdaTransvection hik := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]
theorem commutator_lambda_rho_eq_lambda_inv {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ⁅lambdaTransvection hij, rhoTransvection hjk⁆ = (lambdaTransvection hik)⁻¹ := by
  ext1; refine mulAut_ext_of fun a ↦ ?_; rw [commutatorElement_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply]
  by_cases hai : a = i; · subst hai; simp [hij, hij.symm, hik.symm]
  · by_cases haj : a = j; · subst haj; simp [hai, hjk.symm, hik.symm]
    · simp [hai, haj]

/-- Gersten Weyl element $w_{ij} = \lambda_{ji}^{-1} \rho_{ij} \rho_{ji}^{-1} \in
\mathrm{SAut}(F_n)$ ($a_i \mapsto a_j$, $a_j \mapsto a_i^{-1}$). -/
noncomputable def gerstenW {n : ℕ} {i j : Fin n} (hij : i ≠ j) : specialAut n :=
  (lambdaTransvection hij.symm)⁻¹ * rhoTransvection hij * (rhoTransvection hij.symm)⁻¹
lemma gerstenW_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij =
      (lambdaTransvection hij.symm)⁻¹ * rhoTransvection hij * (rhoTransvection hij.symm)⁻¹ := rfl
@[simp, grind =] lemma gerstenW_of_left {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (gerstenW hij).val (of i) = of j := by
  simp [gerstenW_def, Subgroup.coe_mul, MulAut.mul_apply, hij]
@[simp, grind =] lemma gerstenW_of_right {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (gerstenW hij).val (of j) = (of i)⁻¹ := by
  simp [gerstenW_def, Subgroup.coe_mul, MulAut.mul_apply, hij, hij.symm]
@[simp, grind =] lemma gerstenW_of_ne {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) : (gerstenW hij).val (of k) = of k := by
  simp [gerstenW_def, Subgroup.coe_mul, MulAut.mul_apply, hki, hkj]
theorem gerstenW_eq_permAut_swap_mul_invertAut {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (gerstenW hij).val =
      TauCeti.FreeGroup.permAut (Equiv.swap i j) * TauCeti.FreeGroup.invertAut j :=
  mulAut_ext_of fun k ↦ by
    rw [MulAut.mul_apply]; by_cases hki : k = i; · subst hki; simp [hij]
    · by_cases hkj : k = j; · subst hkj; simp
      · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne]
@[grind =] theorem gerstenW_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (gerstenW hij ^ 2).val = TauCeti.FreeGroup.invertAut i * TauCeti.FreeGroup.invertAut j :=
  mulAut_ext_of fun k ↦ by
    rw [sq, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
    by_cases hki : k = i; · subst hki; simp [hij]
    · by_cases hkj : k = j; · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
@[simp, grind =] theorem gerstenW_pow_four {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij ^ 4 = 1 := by
  ext1; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Subgroup.coe_pow, gerstenW_sq, sq]
  calc TauCeti.FreeGroup.invertAut i * TauCeti.FreeGroup.invertAut j *
        (TauCeti.FreeGroup.invertAut i * TauCeti.FreeGroup.invertAut j)
      = TauCeti.FreeGroup.invertAut i *
          (TauCeti.FreeGroup.invertAut j * TauCeti.FreeGroup.invertAut i) *
          TauCeti.FreeGroup.invertAut j := by group
    _ = TauCeti.FreeGroup.invertAut i *
          (TauCeti.FreeGroup.invertAut i * TauCeti.FreeGroup.invertAut j) *
          TauCeti.FreeGroup.invertAut j := by rw [(invertAut_comm j i).eq]
    _ = 1 := by
        rw [← mul_assoc (TauCeti.FreeGroup.invertAut i),
          TauCeti.FreeGroup.invertAut_mul_self, one_mul, TauCeti.FreeGroup.invertAut_mul_self]
theorem gerstenW_mul_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij * gerstenW hij.symm = 1 := by
  ext1; refine mulAut_ext_of fun k ↦ ?_
  rw [Subgroup.coe_mul, Subgroup.coe_one, MulAut.mul_apply, MulAut.one_apply]
  by_cases hki : k = i; · subst hki; simp
  · by_cases hkj : k = j <;> simp [hki, hkj]
theorem gerstenW_conj_rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij * rhoTransvection hij * (gerstenW hij)⁻¹ = (rhoTransvection hij.symm)⁻¹ := by
  ext1; refine mulAut_ext_of fun k ↦ ?_
  rw [inv_eq_of_mul_eq_one_right (gerstenW_mul_symm hij), Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hki : k = i; · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j <;> simp [hki, hkj]
theorem gerstenW_conj_lambdaTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij * lambdaTransvection hij * (gerstenW hij)⁻¹ = (lambdaTransvection hij.symm)⁻¹ := by
  ext1; refine mulAut_ext_of fun k ↦ ?_
  rw [inv_eq_of_mul_eq_one_right (gerstenW_mul_symm hij), Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hki : k = i; · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j <;> simp [hki, hkj]
theorem gerstenW_sq_conj_rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij ^ 2 * rhoTransvection hij * (gerstenW hij ^ 2)⁻¹ = lambdaTransvection hij := by
  ext1; refine mulAut_ext_of fun k ↦ ?_
  have hinv : (gerstenW hij ^ 2)⁻¹ = gerstenW hij ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, show 2 + 2 = 4 by rfl, gerstenW_pow_four]
  rw [hinv, Subgroup.coe_mul, Subgroup.coe_mul, gerstenW_sq, MulAut.mul_apply, MulAut.mul_apply]
  by_cases hki : k = i; · subst hki; simp [hij, hij.symm]
  · by_cases hkj : k = j; · subst hkj; simp [hki]
    · simp [hki, hkj]
theorem gerstenW_mul_gerstenW_eq_three_cycle {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    (gerstenW hij * gerstenW hjk).val =
      signedPermAut (Equiv.swap i j * Equiv.swap j k) (fun _ ↦ true) :=
  mulAut_ext_of fun r ↦ by
    rw [Subgroup.coe_mul, MulAut.mul_apply, signedPermAut_of, mk_singleton_eq, Equiv.Perm.mul_apply]
    by_cases hri : r = i; · subst hri; simp [hij, hik, Equiv.swap_apply_of_ne_of_ne hij hik]
    · by_cases hrj : r = j
      · subst hrj; simp [hik.symm, hjk.symm, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      · by_cases hrk : r = k; · subst hrk; simp
        · simp [hri, hrj, hrk, Equiv.swap_apply_of_ne_of_ne]

end GerstenTransvections

/-! ### Transvection Generation, Perfection, Stabilization, and Mod-2 Reduction -/

section GenerationAndPerfection

/-- Elementary right and left transvections generating $\mathrm{SAut}(F_n)$ ($n \ge 2$). -/
def transvectionGens (n : ℕ) : Set (specialAut n) :=
  { φ | ∃ (i j : Fin n) (hij : i ≠ j), φ = rhoTransvection hij ∨ φ = lambdaTransvection hij }
lemma transvectionGens_def (n : ℕ) :
    transvectionGens n =
      { φ | ∃ (i j : Fin n) (hij : i ≠ j),
          φ = rhoTransvection hij ∨ φ = lambdaTransvection hij } := rfl
@[simp, grind =] lemma mem_transvectionGens_iff {n : ℕ} {φ : specialAut n} :
    φ ∈ transvectionGens n ↔
      ∃ (i j : Fin n) (hij : i ≠ j), φ = rhoTransvection hij ∨ φ = lambdaTransvection hij :=
  Iff.rfl
lemma rhoTransvection_mem_transvectionGens {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    rhoTransvection hij ∈ transvectionGens n := ⟨i, j, hij, Or.inl rfl⟩
lemma lambdaTransvection_mem_transvectionGens {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    lambdaTransvection hij ∈ transvectionGens n := ⟨i, j, hij, Or.inr rfl⟩
lemma gerstenW_mem_closure_transvectionGens {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gerstenW hij ∈ Subgroup.closure (transvectionGens n) := by
  rw [gerstenW_def]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.inv_mem _
      (Subgroup.subset_closure (lambdaTransvection_mem_transvectionGens hij.symm)))
    (Subgroup.subset_closure (rhoTransvection_mem_transvectionGens hij)))
    (Subgroup.inv_mem _ (Subgroup.subset_closure (rhoTransvection_mem_transvectionGens hij.symm)))
private lemma whiteheadAut_mem_closure_transvections {n : ℕ} (A : Finset (Fin n × Bool))
    (a : Fin n × Bool) :
    ∃ w ∈ Subgroup.closure (transvectionGens n), w.val = whiteheadAut A a := by
  let H := Subgroup.closure (transvectionGens n)
  let step : Fin n → specialAut n := fun i ↦ if h : i = a.1 then 1 else
    (if (i, false) ∈ A then (if a.2 then (rhoTransvection h)⁻¹ else rhoTransvection h) else 1) *
    (if (i, true) ∈ A then (if a.2 then lambdaTransvection h else (lambdaTransvection h)⁻¹) else 1)
  have hstep_mem : ∀ i, step i ∈ H := fun i ↦ by
    dsimp only [step]; split_ifs with h
    · exact H.one_mem
    all_goals refine H.mul_mem ?_ ?_
    all_goals first
      | exact H.inv_mem (Subgroup.subset_closure (rhoTransvection_mem_transvectionGens h))
      | exact Subgroup.subset_closure (rhoTransvection_mem_transvectionGens h)
      | exact Subgroup.subset_closure (lambdaTransvection_mem_transvectionGens h)
      | exact H.inv_mem (Subgroup.subset_closure (lambdaTransvection_mem_transvectionGens h))
      | exact H.one_mem
  have hstep_ne : ∀ b k : Fin n, k ≠ b → (step b).val (of k) = of k := fun b k hkb ↦ by
    dsimp only [step]; split_ifs with hba <;> simp [Subgroup.coe_mul, MulAut.mul_apply, hkb]
  have hstep_self : ∀ k : Fin n, (step k).val (of k) = whiteheadAut A a (of k) := fun k ↦ by
    rw [whiteheadAut_of, whiteheadGenImg_def]
    by_cases hka : k = a.1; · subst hka; dsimp only [step]; simp
    · cases ha2 : a.2 <;> by_cases ht : (k, true) ∈ A <;> by_cases hf : (k, false) ∈ A <;>
        simp [step, hka, ht, hf, ha2, Subgroup.coe_mul, MulAut.mul_apply, mk_singleton_eq,
          Ne.symm hka, mul_assoc]
  have hprod : ∀ (L : List (Fin n)) (_ : L.Nodup) (k : Fin n),
      ((L.map step).prod).val (of k) = if k ∈ L then whiteheadAut A a (of k) else of k := by
    intro L hL k; induction L with
    | nil => simp
    | cons b tl ih =>
      obtain ⟨hb_not, htl⟩ := List.nodup_cons.mp hL
      simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, MulAut.mul_apply, ih htl,
        List.mem_cons]
      by_cases hkb : k = b; · subst hkb; simp only [hb_not, ↓reduceIte, true_or]; exact hstep_self k
      · simp only [hkb, false_or]
        have hfa : (step b).val (of a.1) = of a.1 := by
          by_cases hba : b = a.1; · subst hba; dsimp only [step]; simp
          · exact hstep_ne b a.1 (Ne.symm hba)
        split_ifs with hmem
        · rw [whiteheadAut_of, whiteheadGenImg_def]
          by_cases hka : k = a.1; · subst hka; simp [hfa]
          · cases ha2 : a.2 <;> by_cases ht : (k, true) ∈ A <;> by_cases hf : (k, false) ∈ A <;>
              simp [hka, ht, hf, mk_singleton_eq, hfa, hstep_ne b k hkb]
        · exact hstep_ne b k hkb
  refine ⟨(Finset.univ.toList.map step).prod, Subgroup.list_prod_mem _ fun x hx ↦ ?_,
    mulAut_ext_of fun k ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hstep_mem i
  · simpa using hprod Finset.univ.toList (Finset.nodup_toList _) k
private lemma evenSignSubgroup_le_closure_transvections {n : ℕ} :
    evenSignSubgroup n ≤ Subgroup.closure (transvectionGens n) := by
  intro φ hφ; obtain ⟨ε, hε, hφ_eq⟩ := mem_evenSignSubgroup_iff.mp hφ
  suffices key : ∀ (m : ℕ) (ψ : specialAut n) (δ : Fin n → Bool),
      (Finset.univ.filter fun i : Fin n ↦ δ i = false).card = m →
      Even m → ψ.val = signedPermAut (Equiv.refl (Fin n)) δ →
      ψ ∈ Subgroup.closure (transvectionGens n) from key _ φ ε rfl hε hφ_eq
  intro m; induction m using Nat.strongRecOn with | ind m ihm =>
  intro ψ δ hm heven hψ; by_cases hm0 : m = 0
  · subst hm0; have hδ : ∀ i : Fin n, δ i = true := fun i ↦ by
      by_contra h
      have hi : i ∈ Finset.univ.filter fun k : Fin n ↦ δ k = false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Bool.eq_false_iff.mpr h⟩
      rw [Finset.card_eq_zero.mp hm] at hi; exact Finset.notMem_empty i hi
    have h1 : ψ = 1 := Subtype.ext (by
      have heq : δ = fun _ ↦ true := funext hδ; rw [hψ, heq, signedPermAut_refl]; rfl)
    rw [h1]; exact Subgroup.one_mem _
  · have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := heven; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by rw [hm]; omega)
    let δ' : Fin n → Bool := fun k ↦ if k = i ∨ k = j then true else δ k
    have hcard' : (Finset.univ.filter fun k : Fin n ↦ δ' k = false).card = m - 2 := by
      have hset : (Finset.univ.filter fun k : Fin n ↦ δ' k = false) =
          ((Finset.univ.filter fun k : Fin n ↦ δ k = false).erase i).erase j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, δ']
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
        Finset.card_erase_of_mem hi, hm]; omega
    have hmul : (ψ * gerstenW hij ^ 2).val = signedPermAut (Equiv.refl (Fin n)) δ' :=
      mulAut_ext_of fun k ↦ by
        rw [Subgroup.coe_mul, MulAut.mul_apply, gerstenW_sq, hψ, MulAut.mul_apply]
        by_cases hki : k = i
        · subst hki; simp [δ', (Finset.mem_filter.mp hi).2, hij, mk_singleton_eq]
        · by_cases hkj : k = j
          · subst hkj; simp [δ', (Finset.mem_filter.mp hj).2, hki, mk_singleton_eq]
          · simp [δ', hki, hkj, mk_singleton_eq]
    have heven' : Even (m - 2) := by obtain ⟨t, rfl⟩ := heven; refine ⟨t - 1, by omega⟩
    have hmem := ihm (m - 2) (by omega) (ψ * gerstenW hij ^ 2) δ' hcard' heven' hmul
    rw [show ψ = (ψ * gerstenW hij ^ 2) * (gerstenW hij ^ 2)⁻¹ by group]
    exact Subgroup.mul_mem _ hmem
      (Subgroup.inv_mem _ (Subgroup.pow_mem _ (gerstenW_mem_closure_transvectionGens hij) 2))
private lemma signedSpecialSubgroup_le_closure_transvections {n : ℕ} :
    signedSpecialSubgroup n ≤ Subgroup.closure (transvectionGens n) := by
  intro φ ⟨σ, ε, hφ⟩
  suffices key : ∀ (π : Equiv.Perm (Fin n)) (ψ : specialAut n) (δ : Fin n → Bool),
      ψ.val = signedPermAut π δ → ψ ∈ Subgroup.closure (transvectionGens n) from key σ φ ε hφ
  intro π; refine Equiv.Perm.swap_induction_on π ?_ ?_
  · intro ψ δ hψ
    have hev : Even (Finset.univ.filter fun i : Fin n ↦ δ i = false).card :=
      ((signedPermAut_mem_specialAut_iff_even 1 δ).mp (hψ ▸ ψ.property)).mp (Subgroup.one_mem _)
    exact evenSignSubgroup_le_closure_transvections (mem_evenSignSubgroup_iff.mpr ⟨δ, hev, hψ⟩)
  · intro τ i j hij ih ψ δ hψ
    let ψ' := (gerstenW hij)⁻¹ * ψ
    let δ' : Fin n → Bool := fun k ↦ if k = τ⁻¹ j then !δ k else δ k
    have hψ' : ψ'.val = signedPermAut τ δ' := mulAut_ext_of fun k ↦ by
      have hinv : ((gerstenW hij)⁻¹).val =
          TauCeti.FreeGroup.invertAut j * TauCeti.FreeGroup.permAut (Equiv.swap i j) := by
        rw [Subgroup.coe_inv]; exact inv_eq_of_mul_eq_one_right (by
          rw [gerstenW_eq_permAut_swap_mul_invertAut hij]
          calc (TauCeti.FreeGroup.permAut (Equiv.swap i j) * TauCeti.FreeGroup.invertAut j) *
                (TauCeti.FreeGroup.invertAut j * TauCeti.FreeGroup.permAut (Equiv.swap i j))
              = TauCeti.FreeGroup.permAut (Equiv.swap i j) *
                  (TauCeti.FreeGroup.invertAut j * TauCeti.FreeGroup.invertAut j) *
                  TauCeti.FreeGroup.permAut (Equiv.swap i j) := by group
            _ = 1 := by
                rw [TauCeti.FreeGroup.invertAut_mul_self, mul_one, ← _root_.map_mul,
                  Equiv.swap_mul_self, _root_.map_one])
      rw [show ψ'.val = ((gerstenW hij)⁻¹).val * ψ.val from rfl, hinv, hψ, MulAut.mul_apply,
        MulAut.mul_apply, signedPermAut_of]
      by_cases hk : k = τ⁻¹ j
      · have htk : (Equiv.swap i j * τ) (τ⁻¹ j) = i := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, τ.apply_symm_apply, Equiv.swap_apply_right]
        rw [hk, htk]; simp only [δ', Equiv.Perm.inv_def]
        cases hδ : δ (τ.symm j) <;> simp [hδ, mk_singleton_eq]
      · have hne : τ k ≠ j := fun h ↦ hk (by rw [← h, Equiv.Perm.inv_def, τ.symm_apply_apply])
        simp only [δ', hk, ↓reduceIte, signedPermAut_of, mk_singleton_eq]
        cases hδ : δ k <;> simp [Equiv.Perm.mul_apply, hne]
    rw [show ψ = gerstenW hij * ψ' by dsimp only [ψ']; group]
    exact Subgroup.mul_mem _ (gerstenW_mem_closure_transvectionGens hij) (ih ψ' δ' hψ')

/-- **Gersten--Nielsen transvection generation**: for every $n \ge 2$, $\mathrm{SAut}(F_n)$ is
generated by the elementary transvections $\rho_{ij}, \lambda_{ij}$ ($i \ne j$). -/
theorem closure_transvections_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (transvectionGens n) = ⊤ := by
  rw [eq_top_iff]; intro φ _
  obtain ⟨σ, ε, L, _, hfac⟩ := exists_signedPermAut_mul_prod_whiteheadAut hn φ.val
  have hL_lift : ∀ M : List (Finset (Fin n × Bool) × (Fin n × Bool)),
      ∃ W ∈ Subgroup.closure (transvectionGens n),
        W.val = (M.map fun p ↦ whiteheadAut p.1 p.2).prod := by
    intro M; induction M with
    | nil => exact ⟨1, Subgroup.one_mem _, rfl⟩
    | cons p tl ih =>
      obtain ⟨w, hw, hw_eq⟩ := whiteheadAut_mem_closure_transvections p.1 p.2
      obtain ⟨W, hW, hW_eq⟩ := ih; exact ⟨w * W, Subgroup.mul_mem _ hw hW, by simp [hw_eq, hW_eq]⟩
  obtain ⟨W, hW, hW_eq⟩ := hL_lift L
  have hP : φ * W⁻¹ ∈ signedSpecialSubgroup n := by
    refine ⟨σ, ε, ?_⟩; change (φ * W⁻¹).val = signedPermAut σ ε
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hfac, hW_eq]; group
  rw [show φ = (φ * W⁻¹) * W by group]
  exact Subgroup.mul_mem _ (signedSpecialSubgroup_le_closure_transvections hP) hW

/-- Abelianization $\mathrm{ab}_+ : \mathrm{SAut}(F_n) \twoheadrightarrow \mathrm{SL}_n(\mathbb{Z})$
is surjective for every $n \in \mathbb{N}$. -/
theorem specialAutToSL_surjective (n : ℕ) : Function.Surjective (specialAutToSL n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩; refine ⟨rhoTransvection t.hij.symm ^ t.c, ?_⟩
  rw [_root_.map_zpow, specialAutToSL_rhoTransvection, Matrix.SpecialLinearGroup.transvection_zpow,
    smul_eq_mul, mul_one, Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
private lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {i, j}
  have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hinter : (Finset.univ : Finset (Fin n)) ∩ {i, j} = {i, j} := by simp
  rw [hinter, Finset.card_fin] at hcard
  obtain ⟨k, hk⟩ := Finset.card_pos.mp
    (by omega : 0 < (Finset.univ \ {i, j} : Finset (Fin n)).card)
  exact ⟨k, fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h]),
    fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])⟩

/-- **Perfection of $\mathrm{SAut}(F_n)$**: for every $n \ge 3$, $\mathrm{SAut}(F_n)$ is perfect. -/
theorem isPerfect_specialAut {n : ℕ} (hn : 3 ≤ n) : Group.IsPerfect (specialAut n) := by
  refine ⟨?_⟩
  rw [eq_top_iff, ← closure_transvections_eq_top (by omega : 2 ≤ n), Subgroup.closure_le]
  rintro g ⟨i, j, hij, rfl | rfl⟩ <;> obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
  · rw [← transvection_r2_rho hki.symm hkj hij]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  · rw [← transvection_r2_lambda hki.symm hkj hij]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Reduction mod $2$: $\mathrm{SAut}(F_n) \to \mathrm{SL}_n(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def toSLModTwo (n : ℕ) :
    specialAut n →* Matrix.SpecialLinearGroup (Fin n) (ZMod 2) :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2))).comp (specialAutToSL n)
lemma toSLModTwo_def (n : ℕ) (φ : specialAut n) :
    toSLModTwo n φ =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (specialAutToSL n φ) := rfl
@[simp, grind =] theorem coe_toSLModTwo (n : ℕ) (φ : specialAut n) :
    (toSLModTwo n φ : Matrix (Fin n) (Fin n) (ZMod 2)) =
      (abMatrix φ.val).map (Int.castRingHom (ZMod 2)) := rfl
theorem toSLModTwo_surjective (n : ℕ) : Function.Surjective (toSLModTwo n) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field,
    Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩; refine ⟨rhoTransvection t.hij.symm ^ (t.c.val : ℤ), ?_⟩
  rw [_root_.map_zpow, toSLModTwo_def, specialAutToSL_rhoTransvection,
    Matrix.SpecialLinearGroup.map_transvection, Matrix.SpecialLinearGroup.transvection_zpow,
    zsmul_eq_mul, (_root_.map_one (Int.castRingHom (ZMod 2))), mul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val, Matrix.TransvectionStruct.toSpecialLinearGroup_mk]
private lemma sl2Mod2_mulVec_inv (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2))
    (v : Fin 2 → ZMod 2) : M⁻¹.val.mulVec (M.val.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨k, hk⟩; interval_cases k; · exact Or.inl rfl
  · exact Or.inr rfl

/-- At rank $n = 2$, $\mathrm{SAut}(F_2)$ is **not** perfect. -/
theorem not_isPerfect_specialAut_two : ¬ Group.IsPerfect (specialAut 2) := by
  let V := { v : Fin 2 → ZMod 2 // v ≠ 0 }
  let invZero : ∀ (M : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)) (v : Fin 2 → ZMod 2),
      v ≠ 0 → M.val.mulVec v ≠ 0 := fun M v hv h0 ↦
    hv (by rw [← sl2Mod2_mulVec_inv M v, h0, Matrix.mulVec_zero])
  let act : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) →* Equiv.Perm V :=
    { toFun := fun M ↦
        { toFun := fun v ↦ ⟨M.val.mulVec v.val, invZero M v.val v.property⟩
          invFun := fun v ↦ ⟨M⁻¹.val.mulVec v.val, invZero M⁻¹ v.val v.property⟩
          left_inv := fun v ↦ Subtype.ext (sl2Mod2_mulVec_inv M v.val)
          right_inv := fun v ↦ Subtype.ext (by simpa using sl2Mod2_mulVec_inv M⁻¹ v.val) }
      map_one' := Equiv.ext fun v ↦ Subtype.ext (by simp)
      map_mul' := fun M N ↦ Equiv.ext fun v ↦ Subtype.ext (by
        simp [Equiv.Perm.mul_apply, Matrix.mulVec_mulVec]) }
  let χ : specialAut 2 →* ℤˣ := Equiv.Perm.sign.comp (act.comp (toSLModTwo 2))
  have hker : commutator (specialAut 2) ≤ χ.ker := by
    rw [commutator_eq_closure, Subgroup.closure_le]; rintro _ ⟨a, b, rfl⟩
    change χ ⁅a, b⁆ = 1; rw [commutatorElement_def]
    simp only [_root_.map_mul, _root_.map_inv]; rw [mul_comm (χ a) (χ b)]; group
  let ρ := rhoTransvection (by decide : (0 : Fin 2) ≠ 1)
  let T : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.transvection 1 0 1
  have hM : (toSLModTwo 2 ρ : Matrix (Fin 2) (Fin 2) (ZMod 2)) = T := by
    rw [toSLModTwo_def, specialAutToSL_rhoTransvection,
      Matrix.SpecialLinearGroup.map_transvection, Matrix.SpecialLinearGroup.transvection_coe,
      _root_.map_one]
    rfl
  have hmv01 : T.mulVec ![0, 1] = ![0, 1] := by ext i; fin_cases i <;> decide
  have hmv10 : T.mulVec ![1, 0] = ![1, 1] := by ext i; fin_cases i <;> decide
  have hmv11 : T.mulVec ![1, 1] = ![1, 0] := by ext i; fin_cases i <;> decide
  let p1 : V := ⟨![1, 0], by decide⟩; let p2 : V := ⟨![1, 1], by decide⟩
  have hact_swap : act (toSLModTwo 2 ρ) = Equiv.swap p1 p2 := by
    refine Equiv.ext fun ⟨v, hv⟩ ↦ Subtype.ext ?_
    have hv_cases : v = ![0, 1] ∨ v = ![1, 0] ∨ v = ![1, 1] := by
      rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (v 1) with h1 | h1
      · exfalso; apply hv; ext k; fin_cases k <;> assumption
      · left; ext k; fin_cases k <;> assumption
      · right; left; ext k; fin_cases k <;> assumption
      · right; right; ext k; fin_cases k <;> assumption
    change (toSLModTwo 2 ρ : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v = _; rw [hM]
    rcases hv_cases with rfl | rfl | rfl
    · rw [hmv01]; exact (congrArg Subtype.val
        (Equiv.swap_apply_of_ne_of_ne (a := p1) (b := p2) (x := (⟨![0, 1], hv⟩ : V))
          (fun h ↦ absurd (show (![0, 1] : Fin 2 → ZMod 2) = ![1, 0] from congrArg Subtype.val h)
            (by decide))
          (fun h ↦ absurd (show (![0, 1] : Fin 2 → ZMod 2) = ![1, 1] from congrArg Subtype.val h)
            (by decide)))).symm
    · rw [hmv10]; exact (congrArg Subtype.val (Equiv.swap_apply_left p1 p2)).symm
    · rw [hmv11]; exact (congrArg Subtype.val (Equiv.swap_apply_right p1 p2)).symm
  have hsign : χ ρ = -1 := by
    change Equiv.Perm.sign (act (toSLModTwo 2 ρ)) = -1
    rw [hact_swap, Equiv.Perm.sign_swap (by decide)]
  intro hperf; have hmem : ρ ∈ χ.ker := hker (hperf.commutator_eq_top ▸ Subgroup.mem_top ρ)
  rw [MonoidHom.mem_ker, hsign] at hmem; exact absurd hmem (by decide)

/-- Generator image endomorphism underlying `FreeGroup.embMulAutSucc`. -/
def embSuccEnd {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.lift (Fin.lastCases (of (Fin.last n)) fun i ↦ FreeGroup.map Fin.castSucc (φ (of i)))
@[simp, grind =] lemma embSuccEnd_last {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) :
    embSuccEnd φ (of (Fin.last n)) = of (Fin.last n) := by simp [embSuccEnd, Fin.lastCases_last]
@[simp, grind =] lemma embSuccEnd_castSucc {n : ℕ} (φ : MulAut (FreeGroup (Fin n))) (i : Fin n) :
    embSuccEnd φ (of i.castSucc) = FreeGroup.map Fin.castSucc (φ (of i)) := by
  simp [embSuccEnd, Fin.lastCases_castSucc]
lemma embSuccEnd_comp {n : ℕ} (φ ψ : MulAut (FreeGroup (Fin n))) :
    (embSuccEnd φ).comp (embSuccEnd ψ) = embSuccEnd (φ * ψ) := by
  apply FreeGroup.ext_hom; intro k; induction k using Fin.lastCases with
  | last => simp
  | cast i =>
    have hlift : (embSuccEnd φ).comp (FreeGroup.map Fin.castSucc) =
        (FreeGroup.map Fin.castSucc).comp φ.toMonoidHom := by apply FreeGroup.ext_hom; intro j; simp
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hlift (ψ (of i))
lemma embSuccEnd_one (n : ℕ) :
    embSuccEnd (1 : MulAut (FreeGroup (Fin n))) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom; intro k; induction k using Fin.lastCases <;> simp

/-- Stabilization embedding $\mathrm{Aut}(F_n) \hookrightarrow \mathrm{Aut}(F_{n+1})$. -/
def embMulAutSucc (n : ℕ) : MulAut (FreeGroup (Fin n)) →* MulAut (FreeGroup (Fin (n + 1))) where
  toFun φ :=
    { toFun := embSuccEnd φ, invFun := embSuccEnd φ⁻¹
      left_inv := fun x ↦ by
        have h := DFunLike.congr_fun (embSuccEnd_comp φ⁻¹ φ) x
        rw [inv_mul_cancel, embSuccEnd_one, MonoidHom.id_apply] at h; exact h
      right_inv := fun x ↦ by
        have h := DFunLike.congr_fun (embSuccEnd_comp φ φ⁻¹) x
        rw [mul_inv_cancel, embSuccEnd_one, MonoidHom.id_apply] at h; exact h
      map_mul' := fun x y ↦ _root_.map_mul (embSuccEnd φ) x y }
  map_one' := mulAut_ext_of fun k ↦ DFunLike.congr_fun (embSuccEnd_one n) (of k)
  map_mul' φ ψ := mulAut_ext_of fun k ↦ DFunLike.congr_fun (embSuccEnd_comp φ ψ).symm (of k)
@[simp, grind =] lemma embMulAutSucc_last (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    embMulAutSucc n φ (of (Fin.last n)) = of (Fin.last n) := embSuccEnd_last φ
@[simp, grind =] lemma embMulAutSucc_castSucc (n : ℕ) (φ : MulAut (FreeGroup (Fin n)))
    (i : Fin n) : embMulAutSucc n φ (of i.castSucc) = FreeGroup.map Fin.castSucc (φ (of i)) :=
  embSuccEnd_castSucc φ i
theorem embMulAutSucc_injective (n : ℕ) : Function.Injective (embMulAutSucc n) := by
  rw [injective_iff_map_eq_one]; intro φ hφ; refine mulAut_ext_of fun i ↦ ?_
  have hi := DFunLike.congr_fun hφ (of i.castSucc)
  rw [embMulAutSucc_castSucc, MulAut.one_apply] at hi
  exact FreeGroup.map_injective (Fin.castSucc_injective n) (by simpa using hi)
private lemma expSum_map_castSucc {n : ℕ} (w : FreeGroup (Fin n)) (k : Fin (n + 1)) :
    (expSum (FreeGroup.map Fin.castSucc w)).toAdd k =
      Fin.lastCases (0 : ℤ) (fun i ↦ (expSum w).toAdd i) k := by
  induction k using Fin.lastCases with
  | last => induction w using FreeGroup.induction_on with
    | one => simp
    | of i => simp
    | inv_of i _ => simp
    | mul u v ihu ihv => simp [ihu, ihv]
  | cast j => induction w using FreeGroup.induction_on with
    | one => simp
    | of i => by_cases h : j = i <;> simp [h, Pi.single_apply, Fin.castSucc_inj]
    | inv_of i _ => by_cases h : j = i <;> simp [h, Pi.single_apply, Fin.castSucc_inj]
    | mul u v ihu ihv => simp [ihu, ihv]
theorem det_abMatrix_embMulAutSucc (n : ℕ) (φ : MulAut (FreeGroup (Fin n))) :
    (abMatrix (embMulAutSucc n φ)).det = (abMatrix φ).det := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ (Fin.last n) = Fin.last n)]
  have hzero : ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (n + 1)) ↦ ¬ σ (Fin.last n) = Fin.last n),
      Equiv.Perm.sign σ • ∏ k : Fin (n + 1), abMatrix (embMulAutSucc n φ) (σ k) k = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hne : σ (Fin.last n) ≠ Fin.last n := (Finset.mem_filter.mp hσ).2
    have hf : abMatrix (embMulAutSucc n φ) (σ (Fin.last n)) (Fin.last n) = 0 := by
      rw [abMatrix_apply, embMulAutSucc_last, expSum_of, toAdd_ofAdd, Pi.single_eq_of_ne hne]
    rw [Finset.prod_eq_zero (f := fun k ↦ abMatrix (embMulAutSucc n φ) (σ k) k)
      (Finset.mem_univ (Fin.last n)) hf, smul_zero]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun τ _ ↦ permCastSuccHom n τ)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, permCastSuccHom_last n τ⟩)
    (fun τ₁ _ τ₂ _ h ↦ Equiv.ext fun i ↦ Fin.castSucc_inj.mp
      (by simpa using DFunLike.congr_fun h i.castSucc))
    (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
  · have hlast : σ (Fin.last n) = Fin.last n := (Finset.mem_filter.mp hσ).2
    have himg : ∀ i : Fin n, ∃ j : Fin n, σ i.castSucc = j.castSucc := fun i ↦ by
      obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr
        (fun h ↦ Fin.castSucc_ne_last i (σ.injective (h.trans hlast.symm)))
      exact ⟨j, hj.symm⟩
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ (himg i).choose)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
        dsimp only at h; exact Fin.castSucc_inj.mp (σ.injective (by
          rw [(himg i₁).choose_spec, (himg i₂).choose_spec, h])), rfl⟩)
    refine ⟨τ, Finset.mem_univ _, Equiv.ext fun k ↦ ?_⟩
    induction k using Fin.lastCases with
    | last => rw [permCastSuccHom_last, hlast]
    | cast i => rw [permCastSuccHom_castSucc]; exact ((himg i).choose_spec).symm
  · rw [sign_permCastSuccHom, Fin.prod_univ_castSucc]
    have hprod : ∏ i : Fin n,
        abMatrix (embMulAutSucc n φ) (permCastSuccHom n τ i.castSucc) i.castSucc =
          ∏ i : Fin n, abMatrix φ (τ i) i :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [abMatrix_apply, permCastSuccHom_castSucc, embMulAutSucc_castSucc,
          expSum_map_castSucc, Fin.lastCases_castSucc, abMatrix_apply]
    have hlast_val :
        abMatrix (embMulAutSucc n φ) (permCastSuccHom n τ (Fin.last n)) (Fin.last n) = 1 := by
      rw [permCastSuccHom_last, abMatrix_apply, embMulAutSucc_last, expSum_of, toAdd_ofAdd,
        Pi.single_eq_same]
    rw [hprod, hlast_val, mul_one]

/-- Stabilization embedding $\mathrm{SAut}(F_n) \hookrightarrow \mathrm{SAut}(F_{n+1})$. -/
noncomputable def embSpecialAutSucc (n : ℕ) : specialAut n →* specialAut (n + 1) where
  toFun φ := ⟨embMulAutSucc n φ.val, by
    rw [mem_specialAut_iff, det_abMatrix_embMulAutSucc, mem_specialAut_iff.mp φ.property]⟩
  map_one' := Subtype.ext (_root_.map_one (embMulAutSucc n))
  map_mul' φ ψ := Subtype.ext (_root_.map_mul (embMulAutSucc n) φ.val ψ.val)
@[simp, grind =] lemma coe_embSpecialAutSucc (n : ℕ) (φ : specialAut n) :
    (embSpecialAutSucc n φ : MulAut (FreeGroup (Fin (n + 1)))) = embMulAutSucc n φ.val := rfl
theorem embSpecialAutSucc_injective (n : ℕ) : Function.Injective (embSpecialAutSucc n) :=
  fun _ _ h ↦ Subtype.ext (embMulAutSucc_injective n (Subtype.ext_iff.mp h))

end GenerationAndPerfection

end FreeGroup
