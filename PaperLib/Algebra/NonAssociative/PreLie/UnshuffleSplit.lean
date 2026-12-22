module

public import Mathlib.GroupTheory.Perm.Fin
public import PaperLib.Algebra.NonAssociative.PreLie.BlockUnshuffle

import Mathlib.Algebra.BigOperators.Module

/-!
# First-Element Splitting of Signed 2- and 3-Block Unshuffles

This module establishes recursive first-element decomposition formulas for signed sums over
2-block and 3-block unshuffles on `Fin (1 + b)`:

1. **Prefix-fixing unshuffle lifts**: `liftUnshuffleLeft`, `sign_liftUnshuffleLeft`,
   `liftUnshuffleLeft_zero`, `liftUnshuffleLeft_castAdd_succ`, `liftUnshuffleLeft_natAdd`,
   `liftUnshuffleRight`, `sign_liftUnshuffleRight`, `liftUnshuffleRight_castAdd`,
   `liftUnshuffleRight_natAdd_zero`, and `liftUnshuffleRight_natAdd_succ`.
2. **First-element decomposition of signed unshuffle sums**: `sum_unshuffle2_cons_split`
   and `sum_unshuffle3_cons_split`.

## Main declarations

- `PreLie.liftUnshuffleLeft`, `PreLie.sign_liftUnshuffleLeft`, `PreLie.liftUnshuffleLeft_zero`,
  `PreLie.liftUnshuffleLeft_castAdd_succ`, `PreLie.liftUnshuffleLeft_natAdd`.
- `PreLie.liftUnshuffleRight`, `PreLie.sign_liftUnshuffleRight`,
  `PreLie.liftUnshuffleRight_castAdd`, `PreLie.liftUnshuffleRight_natAdd_zero`,
  `PreLie.liftUnshuffleRight_natAdd_succ`.
- `PreLie.sum_unshuffle2_cons_split`, `PreLie.sum_unshuffle3_cons_split`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section UnshuffleSplit

private lemma zsmul_sum_eq {ι M : Type*} [AddCommGroup M] (k : ℤ) (s : Finset ι) (g : ι → M) :
    k • ∑ i ∈ s, g i = ∑ i ∈ s, k • g i :=
  map_sum (AddMonoidHom.mk' (fun m : M ↦ k • m) (fun a b ↦ zsmul_add a b k)) g s

/-- Lift a permutation `σ' : Equiv.Perm (Fin (u' + v))` to `Equiv.Perm (Fin ((u' + 1) + v))`
by fixing index `0` and shifting all remaining indices by `+1`. -/
noncomputable def liftUnshuffleLeft {u' v : ℕ} (σ' : Equiv.Perm (Fin (u' + v))) :
    Equiv.Perm (Fin ((u' + 1) + v)) :=
  Equiv.permCongr (finCongr (by omega : 1 + (u' + v) = (u' + 1) + v))
    (embedPerm (Fin.natAddEmb 1) σ')

/-- `liftUnshuffleLeft` preserves permutation sign. -/
theorem sign_liftUnshuffleLeft {u' v : ℕ} (σ' : Equiv.Perm (Fin (u' + v))) :
    Equiv.Perm.sign (liftUnshuffleLeft σ') = Equiv.Perm.sign σ' := by
  rw [liftUnshuffleLeft, Equiv.Perm.sign_permCongr, sign_embedPerm]

/-- `liftUnshuffleLeft σ'` fixes `0`. -/
theorem liftUnshuffleLeft_zero {u' v : ℕ} (σ' : Equiv.Perm (Fin (u' + v))) :
    liftUnshuffleLeft σ' 0 = 0 := by
  have hnot : (0 : Fin (1 + (u' + v))) ∉ Set.range (Fin.natAddEmb 1) := by
    rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp at this
  exact Fin.ext (by
    simp [liftUnshuffleLeft, Equiv.permCongr_apply,
      embedPerm_apply_not_mem (Fin.natAddEmb 1) _ hnot])

/-- Action of `liftUnshuffleLeft σ'` on `Fin.castAdd v i.succ`. -/
theorem liftUnshuffleLeft_castAdd_succ {u' v : ℕ} (σ' : Equiv.Perm (Fin (u' + v)))
    (i : Fin u') :
    finCongr (by omega : (u' + 1) + v = 1 + (u' + v))
      (liftUnshuffleLeft σ' (Fin.castAdd v i.succ)) = Fin.natAdd 1 (σ' (Fin.castAdd v i)) := by
  have h1 : (finCongr (by omega : 1 + (u' + v) = (u' + 1) + v)).symm (Fin.castAdd v i.succ) =
      Fin.natAddEmb 1 (Fin.castAdd v i) := Fin.ext (by simp; omega)
  simp only [liftUnshuffleLeft, Equiv.permCongr_apply, h1, embedPerm_apply_image]
  exact Fin.ext (by simp)

/-- Action of `liftUnshuffleLeft σ'` on `Fin.natAdd (u' + 1) j`. -/
theorem liftUnshuffleLeft_natAdd {u' v : ℕ} (σ' : Equiv.Perm (Fin (u' + v))) (j : Fin v) :
    finCongr (by omega : (u' + 1) + v = 1 + (u' + v))
      (liftUnshuffleLeft σ' (Fin.natAdd (u' + 1) j)) = Fin.natAdd 1 (σ' (Fin.natAdd u' j)) := by
  have h1 : (finCongr (by omega : 1 + (u' + v) = (u' + 1) + v)).symm (Fin.natAdd (u' + 1) j) =
      Fin.natAddEmb 1 (Fin.natAdd u' j) := Fin.ext (by simp; omega)
  simp only [liftUnshuffleLeft, Equiv.permCongr_apply, h1, embedPerm_apply_image]
  exact Fin.ext (by simp)

/-- Lift a permutation `σ' : Equiv.Perm (Fin (u + v'))` to `Equiv.Perm (Fin (u + (v' + 1)))`
so that the first element of the second block maps to `0`. -/
noncomputable def liftUnshuffleRight {u v' : ℕ} (σ' : Equiv.Perm (Fin (u + v'))) :
    Equiv.Perm (Fin (u + (v' + 1))) :=
  (Equiv.permCongr (finCongr (by omega : 1 + (u + v') = u + (v' + 1)))
      (embedPerm (Fin.natAddEmb 1) σ')) *
    Fin.cycleRange (Fin.natAdd u (0 : Fin (v' + 1)))

/-- The sign of `liftUnshuffleRight σ'` picks up `(-1)^u`. -/
theorem sign_liftUnshuffleRight {u v' : ℕ} (σ' : Equiv.Perm (Fin (u + v'))) :
    (Equiv.Perm.sign (liftUnshuffleRight σ') : ℤ) =
      (-1 : ℤ) ^ u * (Equiv.Perm.sign σ' : ℤ) := by
  simp only [liftUnshuffleRight, Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_permCongr,
    sign_embedPerm, sign_cycleRange_fin, Fin.val_natAdd, Fin.val_zero, add_zero, mul_comm]

/-- Action of `liftUnshuffleRight σ'` on `Fin.castAdd (v' + 1) i`. -/
theorem liftUnshuffleRight_castAdd {u v' : ℕ} (σ' : Equiv.Perm (Fin (u + v'))) (i : Fin u) :
    finCongr (by omega : u + (v' + 1) = 1 + (u + v'))
      (liftUnshuffleRight σ' (Fin.castAdd (v' + 1) i)) =
      Fin.natAdd 1 (σ' (Fin.castAdd v' i)) := by
  have hlt : Fin.castAdd (v' + 1) i < Fin.natAdd u (0 : Fin (v' + 1)) := by
    rw [Fin.lt_def]; simp
  have h1 : (finCongr (by omega : 1 + (u + v') = u + (v' + 1))).symm
      (Fin.castAdd (v' + 1) i + 1) = Fin.natAddEmb 1 (Fin.castAdd v' i) := by
    apply Fin.ext
    simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.natAddEmb_apply,
      Fin.val_natAdd, Fin.val_castAdd, Fin.val_add]
    have h1val : ((1 : Fin (u + (v' + 1))) : ℕ) = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [h1val, Nat.mod_eq_of_lt (by omega)]; omega
  simp only [liftUnshuffleRight, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.cycleRange_of_lt hlt, Equiv.permCongr_apply, h1, embedPerm_apply_image]
  exact Fin.ext (by simp; omega)

/-- `liftUnshuffleRight σ'` sends the start of the second block to `0`. -/
theorem liftUnshuffleRight_natAdd_zero {u v' : ℕ} (σ' : Equiv.Perm (Fin (u + v'))) :
    liftUnshuffleRight σ' (Fin.natAdd u (0 : Fin (v' + 1))) = 0 := by
  have hnot : (0 : Fin (1 + (u + v'))) ∉ Set.range (Fin.natAddEmb 1) := by
    rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp at this
  exact Fin.ext (by
    simp [liftUnshuffleRight, Fin.cycleRange_self, Equiv.permCongr_apply,
      embedPerm_apply_not_mem (Fin.natAddEmb 1) _ hnot])

/-- Action of `liftUnshuffleRight σ'` on `Fin.natAdd u j.succ`. -/
theorem liftUnshuffleRight_natAdd_succ {u v' : ℕ} (σ' : Equiv.Perm (Fin (u + v')))
    (j : Fin v') :
    finCongr (by omega : u + (v' + 1) = 1 + (u + v'))
      (liftUnshuffleRight σ' (Fin.natAdd u j.succ)) = Fin.natAdd 1 (σ' (Fin.natAdd u j)) := by
  have hgt : Fin.natAdd u (0 : Fin (v' + 1)) < Fin.natAdd u j.succ := by
    rw [Fin.lt_def]; simp
  have h1 : (finCongr (by omega : 1 + (u + v') = u + (v' + 1))).symm (Fin.natAdd u j.succ) =
      Fin.natAddEmb 1 (Fin.natAdd u j) := Fin.ext (by simp; omega)
  simp only [liftUnshuffleRight, Equiv.Perm.coe_mul, Function.comp_apply,
    Fin.cycleRange_of_gt hgt, Equiv.permCongr_apply, h1, embedPerm_apply_image]
  exact Fin.ext (by simp; omega)

/-- First-element decomposition of a signed sum over `unshuffle2Finset u v` when
`u + v = 1 + b`, splitting according to whether `0` lands in the first or second block. -/
theorem sum_unshuffle2_cons_split {M : Type*} [AddCommGroup M] :
    ∀ (u v b : ℕ) (huv : u + v = 1 + b)
      (F : (Fin u → Fin (1 + b)) → (Fin v → Fin (1 + b)) → M),
      (∑ σ ∈ unshuffle2Finset u v,
        (Equiv.Perm.sign σ : ℤ) •
          F (fun i ↦ finCongr huv (σ (Fin.castAdd v i)))
            (fun j ↦ finCongr huv (σ (Fin.natAdd u j)))) =
      (match u, huv with
       | 0, _ => 0
       | u' + 1, huv' =>
         ∑ σ' ∈ unshuffle2Finset u' v,
           (Equiv.Perm.sign σ' : ℤ) •
             F (Fin.cons 0 (fun i ↦ finCongr (by omega : 1 + (u' + v) = 1 + b)
                  (Fin.natAdd 1 (σ' (Fin.castAdd v i)))))
               (fun j ↦ finCongr (by omega : 1 + (u' + v) = 1 + b)
                  (Fin.natAdd 1 (σ' (Fin.natAdd u' j))))) +
      (match v, huv with
       | 0, _ => 0
       | v' + 1, huv' =>
         (-1 : ℤ) ^ u •
           ∑ σ' ∈ unshuffle2Finset u v',
             (Equiv.Perm.sign σ' : ℤ) •
               F (fun i ↦ finCongr (by omega : 1 + (u + v') = 1 + b)
                    (Fin.natAdd 1 (σ' (Fin.castAdd v' i))))
                 (Fin.cons 0 (fun j ↦ finCongr (by omega : 1 + (u + v') = 1 + b)
                    (Fin.natAdd 1 (σ' (Fin.natAdd u j))))))
  | 0, 0, b, huv, _ => by omega
  | 0, v' + 1, b, huv, F => by
    simp only [unshuffle2Finset_zero_left, Finset.sum_singleton, Equiv.Perm.sign_one,
      Units.val_one, one_zsmul, zero_add, pow_zero]
    congr 1
    · refine funext fun i ↦ Fin.elim0 i
    · refine funext fun j ↦ ?_
      refine Fin.cases (Fin.ext (by simp)) (fun k ↦ Fin.ext (by simp; omega)) j
  | u' + 1, 0, b, huv, F => by
    simp only [unshuffle2Finset_zero_right, Finset.sum_singleton, Equiv.Perm.sign_one,
      Units.val_one, one_zsmul, add_zero]
    congr 1
    · refine funext fun i ↦ ?_
      refine Fin.cases (Fin.ext (by simp)) (fun k ↦ Fin.ext (by simp; omega)) i
    · refine funext fun j ↦ Fin.elim0 j
  | u' + 1, v' + 1, b, huv, F => by
    classical
    have hsplit :
        (∑ σ ∈ unshuffle2Finset (u' + 1) (v' + 1),
          (Equiv.Perm.sign σ : ℤ) •
            F (fun i ↦ finCongr huv (σ (Fin.castAdd (v' + 1) i)))
              (fun j ↦ finCongr huv (σ (Fin.natAdd (u' + 1) j)))) =
        (∑ σ ∈ (unshuffle2Finset (u' + 1) (v' + 1)).filter (fun σ ↦ σ 0 = 0),
          (Equiv.Perm.sign σ : ℤ) •
            F (fun i ↦ finCongr huv (σ (Fin.castAdd (v' + 1) i)))
              (fun j ↦ finCongr huv (σ (Fin.natAdd (u' + 1) j)))) +
        (∑ σ ∈ (unshuffle2Finset (u' + 1) (v' + 1)).filter (fun σ ↦ ¬(σ 0 = 0)),
          (Equiv.Perm.sign σ : ℤ) •
            F (fun i ↦ finCongr huv (σ (Fin.castAdd (v' + 1) i)))
              (fun j ↦ finCongr huv (σ (Fin.natAdd (u' + 1) j)))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    congr 1
    · symm
      refine Finset.sum_nbij (fun σ' ↦ liftUnshuffleLeft σ')
        (fun σ' hσ' ↦ ?_)
        (fun σ₁ _ σ₂ _ h ↦ by
          refine Equiv.ext fun x ↦ ?_
          have hx := congrArg (fun τ : Equiv.Perm (Fin ((u' + 1) + (v' + 1))) ↦
            finCongr (by omega : (u' + 1) + (v' + 1) = 1 + (u' + (v' + 1)))
              (τ (finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))
                (Fin.natAdd 1 x)))) h
          simp only [liftUnshuffleLeft, Equiv.permCongr_apply] at hx
          have hx' : embedPerm (Fin.natAddEmb 1) σ₁ (Fin.natAddEmb 1 x) =
              embedPerm (Fin.natAddEmb 1) σ₂ (Fin.natAddEmb 1 x) :=
            Fin.ext (by simpa using congrArg Fin.val hx)
          rw [embedPerm_apply_image, embedPerm_apply_image] at hx'
          exact Fin.ext (by simpa using congrArg Fin.val hx'))
        (fun σ hσ ↦ ?_)
        (fun σ' _ ↦ ?_)
      · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ'
        rw [Finset.mem_filter, mem_unshuffle2Finset_iff, isUnshuffle2_def]
        refine ⟨⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, liftUnshuffleLeft_zero σ'⟩
        · revert hij
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
          · exact absurd hij (lt_irrefl _)
          · dsimp only
            change (liftUnshuffleLeft σ') 0 < _
            rw [liftUnshuffleLeft_zero, Fin.pos_iff_ne_zero]
            intro h0
            rw [← liftUnshuffleLeft_zero σ'] at h0
            have := congrArg Fin.val ((liftUnshuffleLeft σ').injective h0)
            simp at this
          · exact absurd hij (Fin.not_lt_zero _)
          · dsimp only
            have h1 := congrArg Fin.val (liftUnshuffleLeft_castAdd_succ σ' i')
            have h2 := congrArg Fin.val (liftUnshuffleLeft_castAdd_succ σ' j')
            simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h1 h2
            rw [Fin.lt_def, h1, h2]
            have := Fin.lt_def.mp (hσ'.1 (Fin.succ_lt_succ_iff.mp hij))
            dsimp only at this
            omega
        · dsimp only
          have h1 := congrArg Fin.val (liftUnshuffleLeft_natAdd σ' i)
          have h2 := congrArg Fin.val (liftUnshuffleLeft_natAdd σ' j)
          simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h1 h2
          rw [Fin.lt_def, h1, h2]
          have := Fin.lt_def.mp (hσ'.2 hij)
          dsimp only at this
          omega
      · rw [Finset.mem_coe, Finset.mem_filter, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ
        let g' : Fin (u' + (v' + 1)) → Fin (u' + (v' + 1)) := fun x ↦
          ⟨(σ (finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))
            (Fin.natAdd 1 x))).val - 1, by omega⟩
        have hg' : Function.Injective g' := by
          intro x y hxy
          have hne0 : ∀ w : Fin (u' + (v' + 1)),
              (σ (finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))
                (Fin.natAdd 1 w))).val ≠ 0 := by
            intro w hw
            have heq : σ (finCongr (by omega) (Fin.natAdd 1 w)) = σ 0 := by
              rw [hσ.2]; exact Fin.ext hw
            have := congrArg Fin.val (σ.injective heq); simp at this
          have h1 := congrArg Fin.val hxy
          dsimp only [g'] at h1
          have hx0 := hne0 x; have hy0 := hne0 y
          have heq : σ (finCongr (by omega) (Fin.natAdd 1 x)) =
              σ (finCongr (by omega) (Fin.natAdd 1 y)) :=
            Fin.ext (by omega)
          have heq' := (finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))).injective
            (σ.injective heq)
          exact Fin.ext (by simpa using congrArg Fin.val heq')
        let σ' : Equiv.Perm (Fin (u' + (v' + 1))) :=
          Equiv.ofBijective g' ((Fintype.bijective_iff_injective_and_card g').mpr ⟨hg', rfl⟩)
        have hlift : liftUnshuffleLeft σ' = σ := by
          refine Equiv.ext fun z ↦ ?_
          obtain ⟨k, hk⟩ := z
          cases k with
          | zero =>
            have hz0 : (⟨0, hk⟩ : Fin ((u' + 1) + (v' + 1))) = 0 := Fin.ext rfl
            rw [hz0, liftUnshuffleLeft_zero, hσ.2]
          | succ k =>
            let w : Fin (u' + (v' + 1)) := ⟨k, by omega⟩
            have hw : (⟨k + 1, hk⟩ : Fin ((u' + 1) + (v' + 1))) =
                finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))
                  (Fin.natAdd 1 w) := Fin.ext (by simp [w]; omega)
            have hne0 : (σ (finCongr (by omega : 1 + (u' + (v' + 1)) = (u' + 1) + (v' + 1))
                (Fin.natAdd 1 w))).val ≠ 0 := by
              intro h0; have heq : σ (finCongr (by omega) (Fin.natAdd 1 w)) = σ 0 := by
                rw [hσ.2]; exact Fin.ext h0
              have := congrArg Fin.val (σ.injective heq); simp at this
            rw [hw]
            simp only [liftUnshuffleLeft, Equiv.permCongr_apply]
            change finCongr (by omega)
              (embedPerm (Fin.natAddEmb 1) σ' (Fin.natAddEmb 1 w)) = _
            rw [embedPerm_apply_image]
            dsimp only [σ']
            rw [Equiv.ofBijective_apply]
            dsimp only [g']
            refine Fin.ext ?_
            simp only [Fin.natAddEmb_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hne0 ⊢
            omega
        refine ⟨σ', ?_, hlift⟩
        rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def]
        refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · have hi := liftUnshuffleLeft_castAdd_succ σ' i
          have hj := liftUnshuffleLeft_castAdd_succ σ' j
          rw [hlift] at hi hj
          have hlt : σ (Fin.castAdd (v' + 1) i.succ) < σ (Fin.castAdd (v' + 1) j.succ) :=
            hσ.1.1 (Fin.succ_lt_succ_iff.mpr hij)
          have hlt' : Fin.natAdd 1 (σ' (Fin.castAdd (v' + 1) i)) <
              Fin.natAdd 1 (σ' (Fin.castAdd (v' + 1) j)) := by
            rw [← hi, ← hj, Fin.lt_def, finCongr_apply, finCongr_apply, ← Fin.lt_def]; exact hlt
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt'
          exact Nat.lt_of_add_lt_add_left hlt'
        · have hi := liftUnshuffleLeft_natAdd σ' i
          have hj := liftUnshuffleLeft_natAdd σ' j
          rw [hlift] at hi hj
          have hlt : σ (Fin.natAdd (u' + 1) i) < σ (Fin.natAdd (u' + 1) j) := hσ.1.2 hij
          have hlt' : Fin.natAdd 1 (σ' (Fin.natAdd u' i)) <
              Fin.natAdd 1 (σ' (Fin.natAdd u' j)) := by
            rw [← hi, ← hj, Fin.lt_def, finCongr_apply, finCongr_apply, ← Fin.lt_def]; exact hlt
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt'
          exact Nat.lt_of_add_lt_add_left hlt'
      · rw [sign_liftUnshuffleLeft]
        congr 2
        · refine funext fun i ↦ ?_
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · have h0 : Fin.castAdd (v' + 1) (0 : Fin (u' + 1)) = 0 := Fin.ext rfl
            rw [h0, liftUnshuffleLeft_zero]; exact Fin.ext (by simp)
          · have h1 := liftUnshuffleLeft_castAdd_succ σ' i'
            exact Fin.ext (congrArg Fin.val h1).symm
        · refine funext fun j ↦ ?_
          have h1 := liftUnshuffleLeft_natAdd σ' j
          exact Fin.ext (congrArg Fin.val h1).symm
    · symm
      dsimp only
      rw [zsmul_sum_eq]
      refine Finset.sum_nbij (fun σ' ↦ liftUnshuffleRight σ')
        (fun σ' hσ' ↦ ?_)
        (fun σ₁ _ σ₂ _ h ↦ by
          refine Equiv.ext fun x ↦ ?_
          have hx := congrArg (fun τ : Equiv.Perm (Fin ((u' + 1) + (v' + 1))) ↦
            finCongr (by omega : (u' + 1) + (v' + 1) = 1 + ((u' + 1) + v'))
              (τ ((Fin.cycleRange (Fin.natAdd (u' + 1) (0 : Fin (v' + 1))))⁻¹
                (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))
                  (Fin.natAdd 1 x))))) h
          simp only [liftUnshuffleRight, Equiv.Perm.coe_mul, Function.comp_apply] at hx
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hx
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hx
          have hx' : embedPerm (Fin.natAddEmb 1) σ₁ (Fin.natAddEmb 1 x) =
              embedPerm (Fin.natAddEmb 1) σ₂ (Fin.natAddEmb 1 x) :=
            (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))).injective
              ((finCongr (by omega : (u' + 1) + (v' + 1) = 1 + ((u' + 1) + v'))).injective hx)
          rw [embedPerm_apply_image, embedPerm_apply_image] at hx'
          exact Fin.ext (by simpa using congrArg Fin.val hx'))
        (fun σ hσ ↦ ?_)
        (fun σ' _ ↦ ?_)
      · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ'
        rw [Finset.mem_filter, mem_unshuffle2Finset_iff, isUnshuffle2_def]
        refine ⟨⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩
        · dsimp only
          have h1 := congrArg Fin.val (liftUnshuffleRight_castAdd σ' i)
          have h2 := congrArg Fin.val (liftUnshuffleRight_castAdd σ' j)
          simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h1 h2
          rw [Fin.lt_def, h1, h2]
          have := Fin.lt_def.mp (hσ'.1 hij)
          dsimp only at this
          omega
        · revert hij
          refine Fin.cases ?_ (fun j' ↦ ?_) i <;> refine Fin.cases ?_ (fun k' ↦ ?_) j <;> intro hij
          · exact absurd hij (lt_irrefl _)
          · dsimp only
            rw [liftUnshuffleRight_natAdd_zero, Fin.pos_iff_ne_zero]
            intro h0
            rw [← liftUnshuffleRight_natAdd_zero σ'] at h0
            have := congrArg Fin.val ((liftUnshuffleRight σ').injective h0)
            simp at this
          · exact absurd hij (Fin.not_lt_zero _)
          · dsimp only
            have h1 := congrArg Fin.val (liftUnshuffleRight_natAdd_succ σ' j')
            have h2 := congrArg Fin.val (liftUnshuffleRight_natAdd_succ σ' k')
            simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h1 h2
            rw [Fin.lt_def, h1, h2]
            have := Fin.lt_def.mp (hσ'.2 (Fin.succ_lt_succ_iff.mp hij))
            dsimp only at this
            omega
        · intro h0
          have hz0 : Fin.castAdd (v' + 1) (0 : Fin (u' + 1)) = 0 := Fin.ext rfl
          have heq : liftUnshuffleRight σ' (Fin.castAdd (v' + 1) 0) =
              liftUnshuffleRight σ' (Fin.natAdd (u' + 1) 0) := by
            rw [hz0, h0, liftUnshuffleRight_natAdd_zero]
          have := congrArg Fin.val ((liftUnshuffleRight σ').injective heq); simp at this
      · rw [Finset.mem_coe, Finset.mem_filter, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hσ
        have hnat0 : σ (Fin.natAdd (u' + 1) (0 : Fin (v' + 1))) = 0 := by
          obtain ⟨z, hz⟩ := σ.surjective 0
          by_cases hz_lt : z.val < u' + 1
          · exfalso
            let i : Fin (u' + 1) := ⟨z.val, hz_lt⟩
            have hz_eq : z = Fin.castAdd (v' + 1) i := Fin.ext rfl
            rw [hz_eq] at hz
            have hi0 : i = 0 := by
              by_contra hne
              have hlt : σ (Fin.castAdd (v' + 1) 0) < σ (Fin.castAdd (v' + 1) i) :=
                hσ.1.1 (Fin.pos_iff_ne_zero.mpr hne)
              rw [hz] at hlt; exact not_lt_zero hlt
            rw [hi0] at hz; exact hσ.2 hz
          · let j : Fin (v' + 1) := ⟨z.val - (u' + 1), by omega⟩
            have hz_eq : z = Fin.natAdd (u' + 1) j := Fin.ext (by simp [j]; omega)
            rw [hz_eq] at hz
            have hj0 : j = 0 := by
              by_contra hne
              have hlt : σ (Fin.natAdd (u' + 1) 0) < σ (Fin.natAdd (u' + 1) j) :=
                hσ.1.2 (Fin.pos_iff_ne_zero.mpr hne)
              rw [hz] at hlt; exact not_lt_zero hlt
            rw [hj0] at hz; exact hz
        let idx := Fin.natAdd (u' + 1) (0 : Fin (v' + 1))
        let τ := σ * (Fin.cycleRange idx)⁻¹
        have hcyc0 : (Fin.cycleRange idx)⁻¹ 0 = idx := by
          rw [Equiv.Perm.inv_eq_iff_eq]; exact (Fin.cycleRange_self idx).symm
        have hτ0 : τ 0 = 0 := by
          simp only [τ, idx, Equiv.Perm.coe_mul, Function.comp_apply, hcyc0, hnat0]
        let g' : Fin ((u' + 1) + v') → Fin ((u' + 1) + v') := fun x ↦
          ⟨(τ (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))
            (Fin.natAdd 1 x))).val - 1, by omega⟩
        have hg' : Function.Injective g' := by
          intro x y hxy
          have hne0 : ∀ w : Fin ((u' + 1) + v'),
              (τ (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))
                (Fin.natAdd 1 w))).val ≠ 0 := by
            intro w hw
            have heq : τ (finCongr (by omega) (Fin.natAdd 1 w)) = τ 0 := by
              rw [hτ0]; exact Fin.ext hw
            have := congrArg Fin.val (τ.injective heq); simp at this
          have h1 := congrArg Fin.val hxy
          dsimp only [g'] at h1
          have hx0 := hne0 x; have hy0 := hne0 y
          have heq : τ (finCongr (by omega) (Fin.natAdd 1 x)) =
              τ (finCongr (by omega) (Fin.natAdd 1 y)) :=
            Fin.ext (by omega)
          have heq' := (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))).injective
            (τ.injective heq)
          exact Fin.ext (by simpa using congrArg Fin.val heq')
        let σ' : Equiv.Perm (Fin ((u' + 1) + v')) :=
          Equiv.ofBijective g' ((Fintype.bijective_iff_injective_and_card g').mpr ⟨hg', rfl⟩)
        have hlift : liftUnshuffleRight σ' = σ := by
          have hτeq : Equiv.permCongr
              (finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1)))
              (embedPerm (Fin.natAddEmb 1) σ') = τ := by
            refine Equiv.ext fun z ↦ ?_
            refine Fin.cases ?_ (fun w ↦ ?_) z
            · have hnot : (0 : Fin (1 + ((u' + 1) + v'))) ∉ Set.range (Fin.natAddEmb 1) := by
                rintro ⟨y, hy⟩; have := congrArg Fin.val hy; simp at this
              exact Fin.ext (by
                simp [Equiv.permCongr_apply,
                  embedPerm_apply_not_mem (Fin.natAddEmb 1) _ hnot, hτ0])
            · have hw : w.succ =
                  finCongr (by omega : 1 + ((u' + 1) + v') = (u' + 1) + (v' + 1))
                    (Fin.natAdd 1 w) := Fin.ext (by simp)
              have hne0 : (τ (finCongr
                  ((Nat.add_left_comm 1 (u' + 1) v').trans (congrArg _ (Nat.add_comm 1 v')))
                  (Fin.natAdd 1 w))).val ≠ 0 := by
                intro h0
                have heq : τ (finCongr
                    ((Nat.add_left_comm 1 (u' + 1) v').trans (congrArg _ (Nat.add_comm 1 v')))
                    (Fin.natAdd 1 w)) = τ 0 := by
                  rw [hτ0]; exact Fin.ext h0
                have := congrArg Fin.val (τ.injective heq); simp at this
              rw [hw]
              simp only [Equiv.permCongr_apply]
              change finCongr (by omega)
                (embedPerm (Fin.natAddEmb 1) σ' (Fin.natAddEmb 1 w)) = _
              rw [embedPerm_apply_image]
              dsimp only [σ']
              rw [Equiv.ofBijective_apply]
              dsimp only [g']
              refine Fin.ext ?_
              simp only [Fin.natAddEmb_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
              exact Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr hne0)
          simp only [liftUnshuffleRight, hτeq, τ, idx, mul_assoc, inv_mul_cancel, mul_one]
        refine ⟨σ', ?_, hlift⟩
        rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def]
        refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
        · have hi := liftUnshuffleRight_castAdd σ' i
          have hj := liftUnshuffleRight_castAdd σ' j
          rw [hlift] at hi hj
          have hlt : σ (Fin.castAdd (v' + 1) i) < σ (Fin.castAdd (v' + 1) j) := hσ.1.1 hij
          have hlt' : Fin.natAdd 1 (σ' (Fin.castAdd v' i)) <
              Fin.natAdd 1 (σ' (Fin.castAdd v' j)) := by
            rw [← hi, ← hj, Fin.lt_def, finCongr_apply, finCongr_apply, ← Fin.lt_def]; exact hlt
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt'
          exact Nat.lt_of_add_lt_add_left hlt'
        · have hi := liftUnshuffleRight_natAdd_succ σ' i
          have hj := liftUnshuffleRight_natAdd_succ σ' j
          rw [hlift] at hi hj
          have hlt : σ (Fin.natAdd (u' + 1) i.succ) < σ (Fin.natAdd (u' + 1) j.succ) :=
            hσ.1.2 (Fin.succ_lt_succ_iff.mpr hij)
          have hlt' : Fin.natAdd 1 (σ' (Fin.natAdd (u' + 1) i)) <
              Fin.natAdd 1 (σ' (Fin.natAdd (u' + 1) j)) := by
            rw [← hi, ← hj, Fin.lt_def, finCongr_apply, finCongr_apply, ← Fin.lt_def]; exact hlt
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt'
          exact Nat.lt_of_add_lt_add_left hlt'
      · rw [sign_liftUnshuffleRight, smul_smul]
        congr 2
        · refine funext fun i ↦ ?_
          have h1 := liftUnshuffleRight_castAdd σ' i
          exact Fin.ext (congrArg Fin.val h1).symm
        · refine funext fun j ↦ ?_
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · exact Fin.ext (by simp [liftUnshuffleRight_natAdd_zero])
          · have h1 := liftUnshuffleRight_natAdd_succ σ' j'
            exact Fin.ext (congrArg Fin.val h1).symm

/-- First-element decomposition of a signed sum over `unshuffle3Finset q 1 p'` when
`q + 1 + p' = 1 + b`, splitting according to whether `0` lands in the first block, the
singleton middle block, or the third block. -/
theorem sum_unshuffle3_cons_split {M : Type*} [AddCommGroup M]
    (q p' b : ℕ) (hqbp : q + 1 + p' = 1 + b)
    (F : (Fin q → Fin (1 + b)) → Fin (1 + b) → (Fin p' → Fin (1 + b)) → M) :
    (∑ σ ∈ unshuffle3Finset q 1 p',
      (Equiv.Perm.sign σ : ℤ) •
        F (fun i ↦ finCongr hqbp (σ (Fin.castAdd p' (Fin.castAdd 1 i))))
          (finCongr hqbp (σ (Fin.castAdd p' (Fin.natAdd q 0))))
          (fun k ↦ finCongr hqbp (σ (Fin.natAdd (q + 1) k)))) =
    (match q with
     | 0 => 0
     | q' + 1 =>
       ∑ ρ ∈ unshuffle3Finset q' 1 p',
         (Equiv.Perm.sign ρ : ℤ) •
           F (Fin.cons 0 (fun i ↦ finCongr (by omega : 1 + (q' + 1 + p') = 1 + b)
                (Fin.natAdd 1 (ρ (Fin.castAdd p' (Fin.castAdd 1 i))))))
             (finCongr (by omega : 1 + (q' + 1 + p') = 1 + b)
               (Fin.natAdd 1 (ρ (Fin.castAdd p' (Fin.natAdd q' 0)))))
             (fun k ↦ finCongr (by omega : 1 + (q' + 1 + p') = 1 + b)
               (Fin.natAdd 1 (ρ (Fin.natAdd (q' + 1) k))))) +
    ((-1 : ℤ) ^ q •
      ∑ τ ∈ unshuffle2Finset q p',
        (Equiv.Perm.sign τ : ℤ) •
          F (fun i ↦ finCongr (by omega : 1 + (q + p') = 1 + b)
               (Fin.natAdd 1 (τ (Fin.castAdd p' i))))
            0
            (fun k ↦ finCongr (by omega : 1 + (q + p') = 1 + b)
              (Fin.natAdd 1 (τ (Fin.natAdd q k))))) +
    (match p' with
     | 0 => 0
     | p'' + 1 =>
       (-1 : ℤ) ^ (q + 1) •
         ∑ ρ ∈ unshuffle3Finset q 1 p'',
           (Equiv.Perm.sign ρ : ℤ) •
             F (fun i ↦ finCongr (by omega : 1 + (q + 1 + p'') = 1 + b)
                  (Fin.natAdd 1 (ρ (Fin.castAdd p'' (Fin.castAdd 1 i)))))
               (finCongr (by omega : 1 + (q + 1 + p'') = 1 + b)
                 (Fin.natAdd 1 (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))
               (Fin.cons 0 (fun k ↦ finCongr (by omega : 1 + (q + 1 + p'') = 1 + b)
                  (Fin.natAdd 1 (ρ (Fin.natAdd (q + 1) k)))))) := by
  rw [sum_unshuffle3_eq_left q 1 p' (fun fA fB fC ↦
    F (fun i ↦ finCongr hqbp (fA i)) (finCongr hqbp (fB 0)) (fun k ↦ finCongr hqbp (fC k)))]
  have h1 := sum_unshuffle2_cons_split (q + 1) p' b hqbp
    (fun fA fC ↦ ∑ τ₂ ∈ unshuffle2Finset q 1,
      (Equiv.Perm.sign τ₂ : ℤ) •
        F (fun i ↦ fA (τ₂ (Fin.castAdd 1 i))) (fA (τ₂ (Fin.natAdd q 0))) fC)
  have heq1 :
      (∑ τ₁ ∈ unshuffle2Finset (q + 1) p', ∑ τ₂ ∈ unshuffle2Finset q 1,
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
          F (fun i ↦ finCongr hqbp (τ₁ (Fin.castAdd p' (τ₂ (Fin.castAdd 1 i)))))
            (finCongr hqbp (τ₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0)))))
            (fun k ↦ finCongr hqbp (τ₁ (Fin.natAdd (q + 1) k)))) =
      ∑ τ₁ ∈ unshuffle2Finset (q + 1) p',
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ τ₂ ∈ unshuffle2Finset q 1,
            (Equiv.Perm.sign τ₂ : ℤ) •
              F (fun i ↦ finCongr hqbp (τ₁ (Fin.castAdd p' (τ₂ (Fin.castAdd 1 i)))))
                (finCongr hqbp (τ₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0)))))
                (fun k ↦ finCongr hqbp (τ₁ (Fin.natAdd (q + 1) k))) := by
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [zsmul_sum_eq]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [smul_smul]
  rw [heq1, h1]
  congr 1
  · dsimp only
    cases q with
    | zero =>
      dsimp only
      simp only [unshuffle2Finset_zero_left, Finset.sum_singleton, Equiv.Perm.sign_one,
        Units.val_one, one_zsmul, Equiv.Perm.one_apply, Fin.natAdd_zero, zero_add, pow_zero]
      congr 1
      ext i; exact Fin.elim0 i
    | succ q' =>
      have hinner (τ₁' : Equiv.Perm (Fin ((q' + 1) + p'))) :=
        sum_unshuffle2_cons_split (q' + 1) 1 (q' + 1) (by omega)
          (fun g1 g2 ↦
            F (fun i ↦ (Fin.cons 0 (fun m ↦ finCongr (by omega : 1 + ((q' + 1) + p') = 1 + b)
                (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                (finCongr (by omega : 1 + (q' + 1) = (q' + 1) + 1) (g1 i)))
              ((Fin.cons 0 (fun m ↦ finCongr (by omega : 1 + ((q' + 1) + p') = 1 + b)
                (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                (finCongr (by omega : 1 + (q' + 1) = (q' + 1) + 1) (g2 0)))
              (fun k ↦ finCongr (by omega : 1 + ((q' + 1) + p') = 1 + b)
                (Fin.natAdd 1 (τ₁' (Fin.natAdd (q' + 1) k)))))
      dsimp only at hinner
      simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] at hinner ⊢
      have hsplit2 :
          (∑ τ₁' ∈ unshuffle2Finset (q' + 1) p',
            (Equiv.Perm.sign τ₁' : ℤ) •
              ∑ τ₂ ∈ unshuffle2Finset (q' + 1) 1,
                (Equiv.Perm.sign τ₂ : ℤ) •
                  F (fun i ↦ (Fin.cons 0 (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                      (τ₂ (Fin.castAdd 1 i)))
                    ((Fin.cons 0 (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                      (τ₂ (Fin.natAdd (q' + 1) 0)))
                    (fun k ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.natAdd (q' + 1) k))))) =
          (∑ τ₁' ∈ unshuffle2Finset (q' + 1) p',
            (Equiv.Perm.sign τ₁' : ℤ) •
              ∑ x ∈ unshuffle2Finset q' 1,
                (Equiv.Perm.sign x : ℤ) •
                  F (fun i ↦ (Fin.cons 0 (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                      (Fin.cast (by omega : 1 + (q' + 1) = (q' + 1) + 1)
                        ((Fin.cons 0 (fun i ↦ Fin.natAdd 1 (x (Fin.castAdd 1 i))) :
                          Fin (q' + 1) → Fin (1 + (q' + 1))) i)))
                    ((Fin.cons 0 (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                      (Fin.cast (by omega : 1 + (q' + 1) = (q' + 1) + 1)
                        (Fin.natAdd 1 (x (Fin.natAdd q' 0)))))
                    (fun k ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                      (Fin.natAdd 1 (τ₁' (Fin.natAdd (q' + 1) k))))) +
          (∑ τ₁' ∈ unshuffle2Finset (q' + 1) p',
            (Equiv.Perm.sign τ₁' : ℤ) •
              (-1 : ℤ) ^ (q' + 1) •
                ∑ x ∈ unshuffle2Finset (q' + 1) 0,
                  (Equiv.Perm.sign x : ℤ) •
                    F (fun i ↦ (Fin.cons 0
                        (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                          (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) :
                        Fin ((q' + 1) + 1) → Fin (1 + b))
                        (Fin.cast (by omega : 1 + (q' + 1) = (q' + 1) + 1)
                          (Fin.natAdd 1 (x (Fin.castAdd 0 i)))))
                      ((Fin.cons 0 (fun m ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                        (Fin.natAdd 1 (τ₁' (Fin.castAdd p' m)))) : Fin ((q' + 1) + 1) → Fin (1 + b))
                        (Fin.cast (by omega : 1 + (q' + 1) = (q' + 1) + 1)
                          ((Fin.cons 0 (fun j ↦ Fin.natAdd 1 (x (Fin.natAdd (q' + 1) j))) :
                            Fin (0 + 1) → Fin (1 + (q' + 1))) 0)))
                      (fun k ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
                        (Fin.natAdd 1 (τ₁' (Fin.natAdd (q' + 1) k))))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ₁' _ ↦ ?_
        rw [hinner τ₁']
        exact zsmul_add _ _ _
      rw [hsplit2]
      congr 1
      · symm
        rw [sum_unshuffle3_eq_left q' 1 p' (fun fA fB fC ↦
          F (Fin.cons 0 fun i ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
              (Fin.natAdd 1 (fA i)))
            (Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b) (Fin.natAdd 1 (fB 0)))
            (fun k ↦ Fin.cast (by omega : 1 + ((q' + 1) + p') = 1 + b)
              (Fin.natAdd 1 (fC k))))]
        refine Finset.sum_congr rfl fun τ₁' _ ↦ ?_
        rw [zsmul_sum_eq]
        refine Finset.sum_congr rfl fun τ₂' _ ↦ ?_
        rw [smul_smul]
        congr 2
        · ext i
          refine Fin.cases ?_ (fun i' ↦ ?_) i
          · simp
          · simp [Fin.cons_succ]
        · simp [Fin.cons_succ]
      · simp only [unshuffle2Finset_zero_right, Finset.sum_singleton, Equiv.Perm.sign_one,
          Units.val_one, one_zsmul, Fin.cons_zero]
        simp_rw [zsmul_sum_eq]
        refine Finset.sum_congr rfl fun τ₁' _ ↦ ?_
        rw [smul_smul, smul_smul, mul_comm]
        congr 2
        ext i
        have hidx : Fin.cast (by omega : 1 + (q' + 1) = (q' + 1) + 1)
            (Fin.natAdd 1 ((1 : Equiv.Perm (Fin ((q' + 1) + 0))) (Fin.castAdd 0 i))) =
            i.succ := by ext; simp
        rw [hidx]; simp [Fin.cons_succ]
  · cases p' with
    | zero => simp
    | succ p'' =>
      dsimp only
      congr 1
      symm
      rw [sum_unshuffle3_eq_left q 1 p'' (fun fA fB fC ↦
        F (fun i ↦ finCongr (by omega : 1 + (q + 1 + p'') = 1 + b) (Fin.natAdd 1 (fA i)))
          (finCongr (by omega : 1 + (q + 1 + p'') = 1 + b) (Fin.natAdd 1 (fB 0)))
          (Fin.cons 0 fun k ↦ finCongr (by omega : 1 + (q + 1 + p'') = 1 + b)
            (Fin.natAdd 1 (fC k))))]
      simp_rw [mul_smul, zsmul_sum_eq]

end UnshuffleSplit

end PreLie
