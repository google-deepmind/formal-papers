module

public import PaperLib.Algebra.NonAssociative.PreLie.CircleFirstSlot

/-!
# Nested First-Slot Composition of Matsushima--Nijenhuis Cochains

This module proves the nested first-slot composition identity
`PreLie.mnCircle1_mnCircle1_succ_apply` for the Matsushima--Nijenhuis partial composition
`P ∘₁ Q` over an arbitrary commutative ring `R`, decomposing `(P ∘₁ Q) ∘₁ S` into
`P ∘₁ (Q ∘₁ S)`, `(-1)^(q * r) • (P ∘₁ (Q ∘₂ S))`, and the two-slot insertion sum
`PreLie.alt2TermEval P Q S` (from `PaperLib.Algebra.NonAssociative.PreLie.CircleFirstSlot`).

## Main declarations

- `PreLie.mnCircle1_mnCircle1_succ_apply`: expansion of `(P ∘₁ Q) ∘₁ S` for `p = p' + 1`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section CircleInsertion

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

private lemma apply_cons_sum {ι : Type*} {p' : ℕ} (P : PreLieCochain R g g (p' + 1))
    (s : Finset ι) (v : ι → g) (tail : Fin p' → g) (z : g) :
    P.apply (Fin.cons (∑ σ ∈ s, v σ) tail) z =
      ∑ σ ∈ s, P.apply (Fin.cons (v σ) tail) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.map_coord_zero (0 : Fin (p' + 1)) (Fin.cons_zero _ _) z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, P.apply_cons_add, ih, Finset.sum_insert ha]

private lemma apply_cons_zsmul {p' : ℕ} (P : PreLieCochain R g g (p' + 1))
    (k : ℤ) (x : g) (tail : Fin p' → g) (z : g) :
    P.apply (Fin.cons (k • x) tail) z = k • P.apply (Fin.cons x tail) z := by
  rw [← Int.cast_smul_eq_zsmul R, P.apply_cons_smul, Int.cast_smul_eq_zsmul]

private lemma sum_unshuffle2_congr_dims {M : Type*} [AddCommMonoid M]
    {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (F₁ : Equiv.Perm (Fin (a₁ + b₁)) → M) (F₂ : Equiv.Perm (Fin (a₂ + b₂)) → M)
    (hF : ∀ τ, F₁ τ = F₂ (Equiv.permCongr (finCongr (by omega : a₁ + b₁ = a₂ + b₂)) τ)) :
    (∑ τ ∈ unshuffle2Finset a₁ b₁, F₁ τ) = ∑ γ ∈ unshuffle2Finset a₂ b₂, F₂ γ := by
  subst ha; subst hb
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hF τ]
  congr 1

/-- Nested first-slot composition expansion of `(P ∘₁ Q) ∘₁ S` for `P` of degree `p' + 1`. -/
theorem mnCircle1_mnCircle1_succ_apply {p' q r : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p' + 1 + q) + r) → g) (z : g) :
    (mnCircle1 (mnCircle1 P Q) S).apply xs z =
      ((mnCircle1 P (mnCircle1 Q S)).domCongr (Nat.add_assoc (p' + 1) q r).symm).apply xs z +
      ((-1 : ℤ) ^ (q * r) •
        (mnCircle1 P (mnCircle2 Q S)).domCongr (Nat.add_assoc (p' + 1) q r).symm).apply xs z +
      (match p' with
       | 0 => (0 : g)
       | _ + 1 => alt2TermEval P Q S xs z) := by
  have hdom :
      mnCircle1 ((mnCircle1 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)) S =
        (mnCircle1 (mnCircle1 P Q) S).domCongr
          (by omega : (p' + 1 + q) + r = ((p' + q) + 1) + r) := by
    have hgen : ∀ (d : ℕ) (hd : d = (p' + q) + 1) (M : PreLieCochain R g g d),
        mnCircle1 (M.domCongr hd) S =
          (mnCircle1 M S).domCongr (by omega : d + r = ((p' + q) + 1) + r) := by
      intro d hd M
      subst hd
      ext ys w
      simp only [PreLieCochain.domCongr_rfl]
    exact hgen (p' + 1 + q) (by omega) (mnCircle1 P Q)
  have h1 : (mnCircle1 (mnCircle1 P Q) S).apply xs z =
      (mnCircle1 ((mnCircle1 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)) S).apply
        (xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) z := by
    rw [hdom, PreLieCochain.domCongr_apply]; congr 1
  rw [h1, mnCircle1_succ_apply]
  let xs' := xs ∘ finCongr (by omega : (r + 1) + (q + p') = (p' + 1 + q) + r)
  let xs'' := (xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
    finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)
  let sFun (τ₁ : Equiv.Perm (Fin ((r + 1) + (q + p')))) (τ₂ : Equiv.Perm (Fin (r + 1))) :
      Fin ((q + p') + 1) → g :=
    Fin.cons
      (S.apply
        (fun u ↦ xs' (τ₁ (Fin.castAdd (q + p') (τ₂ (Fin.castAdd 1 u)))))
        (xs' (τ₁ (Fin.castAdd (q + p') (τ₂ (Fin.natAdd r 0))))))
      (fun m ↦ xs' (τ₁ (Fin.natAdd (r + 1) m)))
  have hrew :
      (∑ σ₁ ∈ unshuffle3Finset r 1 (p' + q),
        (Equiv.Perm.sign σ₁ : ℤ) •
          ((mnCircle1 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)).apply
            (Fin.cons
              (S.apply
                (fun u ↦ xs'' (σ₁ (Fin.castAdd (p' + q) (Fin.castAdd 1 u))))
                (xs'' (σ₁ (Fin.castAdd (p' + q) (Fin.natAdd r 0)))))
              (fun m ↦ xs'' (σ₁ (Fin.natAdd (r + 1) m)))) z) =
      ∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ τ₂ ∈ unshuffle2Finset r 1,
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (fun i ↦ sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                      (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i)))))
                    (sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                      (σ₂ (Fin.castAdd p' (Fin.natAdd q 0))))))
                  (fun k ↦ sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                    (σ₂ (Fin.natAdd (q + 1) k)))))
                z := by
    dsimp only [xs', xs'', sFun]
    rw [sum_unshuffle3_eq_left r 1 (p' + q) (fun fA fB fC ↦
      ((mnCircle1 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)).apply
        (Fin.cons
          (S.apply
            (fun u ↦
              ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
                finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fA u))
            (((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
              finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fB 0)))
          (fun m ↦
            ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
              finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fC m)))
        z)]
    let eQ : Fin (r + 1 + (p' + q)) ≃ Fin ((r + 1) + (q + p')) := finCongr (by omega)
    refine sum_unshuffle2_congr_dims rfl (Nat.add_comm p' q) _ _ fun τ₁ ↦ ?_
    rw [Equiv.Perm.sign_permCongr]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    simp only [PreLieCochain.domCongr_apply, mnCircle1_succ_apply, Finset.smul_sum, smul_smul,
      Units.smul_def]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    congr 1
    have hxs : ∀ idx : Fin (q + 1 + p'),
        ((((Fin.cons
            (S.apply
              (fun u ↦
                ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
                  finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r))
                  (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 u)))))
              (((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
                finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r))
                (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
            (fun m ↦
              ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
                finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r))
                (τ₁ (Fin.natAdd (r + 1) m))) : Fin ((p' + q) + 1) → g) ∘
            finCongr (by omega : p' + 1 + q = (p' + q) + 1)) ∘
          finCongr (by omega : q + 1 + p' = p' + 1 + q)) idx) =
        (Fin.cons
          (S.apply
            (fun u ↦ xs' ((Equiv.permCongr eQ τ₁)
              (Fin.castAdd (q + p') (τ₂ (Fin.castAdd 1 u)))))
            (xs' ((Equiv.permCongr eQ τ₁) (Fin.castAdd (q + p') (τ₂ (Fin.natAdd r 0))))))
          (fun m ↦ xs' ((Equiv.permCongr eQ τ₁) (Fin.natAdd (r + 1) m))) :
            Fin ((q + p') + 1) → g)
          (finCongr (by omega : q + 1 + p' = (q + p') + 1) idx) := by
      intro idx
      dsimp only [Function.comp_apply]
      have hidx : (finCongr (by omega : p' + 1 + q = (p' + q) + 1)
          (finCongr (by omega : q + 1 + p' = p' + 1 + q) idx)) =
          finCongr (by omega : (q + p') + 1 = (p' + q) + 1)
            (finCongr (by omega : q + 1 + p' = (q + p') + 1) idx) := Fin.ext rfl
      rw [hidx]
      refine Fin.cases ?_ (fun m ↦ ?_) (finCongr (by omega : q + 1 + p' = (q + p') + 1) idx)
      · have h0 : finCongr (by omega : (q + p') + 1 = (p' + q) + 1) 0 = 0 := Fin.ext rfl
        rw [h0, Fin.cons_zero, Fin.cons_zero]
        refine congrArg₂ S.apply
          (funext fun u ↦ congrArg xs (Fin.ext (by
            dsimp only [xs', eQ, Equiv.permCongr_apply, Function.comp_apply, finCongr_apply,
              Fin.val_cast]
            exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp)))))
          (congrArg xs (Fin.ext (by
            dsimp only [xs', eQ, Equiv.permCongr_apply, Function.comp_apply, finCongr_apply,
              Fin.val_cast]
            exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp)))))
      · have hs : finCongr (by omega : (q + p') + 1 = (p' + q) + 1) m.succ =
            (finCongr (Nat.add_comm q p') m).succ := Fin.ext rfl
        rw [hs, Fin.cons_succ, Fin.cons_succ]
        exact congrArg xs (Fin.ext (by
          dsimp only [xs', eQ, Equiv.permCongr_apply, Function.comp_apply, finCongr_apply,
            Fin.val_cast]
          exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
    refine congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons
      (congrArg₂ Q.apply
        (funext fun i ↦ (hxs _).trans (congrArg (Fin.cons _ _) (Fin.ext rfl)))
        ((hxs _).trans (congrArg (Fin.cons _ _) (Fin.ext rfl))))
      (funext fun k ↦ (hxs _).trans (congrArg (Fin.cons _ _) (Fin.ext rfl))))
  dsimp only [xs''] at hrew
  dsimp only at hrew ⊢
  simp only [Units.smul_def]
  rw [hrew]
  have hrew_align :
      (∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ τ₂ ∈ unshuffle2Finset r 1,
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (fun i ↦ sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                      (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i)))))
                    (sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                      (σ₂ (Fin.castAdd p' (Fin.natAdd q 0))))))
                  (fun k ↦ sFun τ₁ τ₂ (finCongr (by omega : q + 1 + p' = (q + p') + 1)
                    (σ₂ (Fin.natAdd (q + 1) k))))) z) =
      ∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ τ₂ ∈ unshuffle2Finset r 1,
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (fun i ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                      (finCongr (by omega : q + 1 + p' = 1 + (q + p'))
                        (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i))))))
                    (sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                      (finCongr (by omega : q + 1 + p' = 1 + (q + p'))
                        (σ₂ (Fin.castAdd p' (Fin.natAdd q 0)))))))
                  (fun k ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                    (finCongr (by omega : q + 1 + p' = 1 + (q + p'))
                      (σ₂ (Fin.natAdd (q + 1) k)))))) z := by
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    congr 1
  rw [hrew_align]
  have hinner (τ₁ : Equiv.Perm (Fin ((r + 1) + (q + p')))) (τ₂ : Equiv.Perm (Fin (r + 1))) :=
    sum_unshuffle3_cons_split q p' (q + p') (by omega)
      (fun fQ wQ fP ↦
        P.apply
          (Fin.cons
            (Q.apply
              (fun i ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p')) (fQ i)))
              (sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p')) wQ)))
            (fun k ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p')) (fP k))))
          z)
  conv_lhs =>
    arg 2; ext τ₁; arg 2; ext τ₂; arg 2
    rw [hinner τ₁ τ₂]
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  · congr 1
    · cases q with
      | zero =>
        simp only [mnCircle1_zero_left, mnCircle1_zero_right, PreLieCochain.domCongr_apply,
          PreLieCochain.zero_apply, smul_zero, Finset.sum_const_zero]
      | succ q' =>
        dsimp only [sFun]
        rw [← mnCircle1_firstSlot_branch_eq P Q S xs z]
        dsimp only
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦
          Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [smul_smul]
        refine congrArg₂ ((· • ·) : ℤ → g → g) rfl
          (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_))
        · refine congrArg₂ Q.apply ?_ ?_
          · ext m
            refine Fin.cases ?_ (fun i ↦ ?_) m
            · have h0 : finCongr (Nat.add_comm 1 (q' + 1 + p'))
                  ((0 : Fin (1 + (q' + 1 + p')))) = 0 := Fin.ext rfl
              simp only [Fin.cons_zero] at h0 ⊢
              rw [h0, Fin.cons_zero]
            · simp only [Fin.cons_succ]
              have hs : finCongr (Nat.add_comm 1 (q' + 1 + p'))
                  (finCongr (by omega : 1 + (q' + 1 + p') = 1 + (q' + 1 + p'))
                    (Fin.natAdd 1 (ρ (Fin.castAdd p' (Fin.castAdd 1 i))))) =
                  (ρ (Fin.castAdd p' (Fin.castAdd 1 i))).succ := Fin.ext (by simp)
              rw [hs, Fin.cons_succ]
          · have hw : finCongr (Nat.add_comm 1 (q' + 1 + p'))
                (finCongr (by omega : 1 + (q' + 1 + p') = 1 + (q' + 1 + p'))
                  (Fin.natAdd 1 (ρ (Fin.castAdd p' (Fin.natAdd q' 0))))) =
                (ρ (Fin.castAdd p' (Fin.natAdd q' 0))).succ := Fin.ext (by simp)
            rw [hw, Fin.cons_succ]
        · ext k
          have hk : finCongr (Nat.add_comm 1 (q' + 1 + p'))
              (finCongr (by omega : 1 + (q' + 1 + p') = 1 + (q' + 1 + p'))
                (Fin.natAdd 1 (ρ (Fin.natAdd (q' + 1) k)))) =
              (ρ (Fin.natAdd (q' + 1) k)).succ := Fin.ext (by simp)
          rw [hk, Fin.cons_succ]
    · simp only [PreLieCochain.zsmul_apply, PreLieCochain.domCongr_apply, mnCircle1_succ_apply,
        mnCircle2_apply, Finset.smul_sum, Units.smul_def]
      have hL :
          (∑ τ₁ ∈ unshuffle2Finset ((r + 1) + q) p', ∑ σ₂ ∈ unshuffle2Finset (r + 1) q,
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
              ∑ τ₂ ∈ unshuffle2Finset r 1,
                ((-1 : ℤ) ^ q * (Equiv.Perm.sign τ₂ : ℤ)) •
                  P.apply (Fin.cons
                    (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd (r + 1) i))))))
                      (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.castAdd 1 u))))))))
                        (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.natAdd r 0))))))))))
                    (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                      (τ₁ (Fin.natAdd ((r + 1) + q) k))))) z) =
          (-1 : ℤ) ^ (q * r) •
            ∑ τ₁ ∈ unshuffle2Finset (q + (r + 1)) p', ∑ σ₂ ∈ unshuffle2Finset q (r + 1),
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  (Equiv.Perm.sign τ₂ : ℤ) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                            (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd (r + 1) i)))))))
                        (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd q (τ₂ (Fin.castAdd 1 u)))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd q (τ₂ (Fin.natAdd r 0)))))))))))
                      (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                          (τ₁ (Fin.natAdd (q + (r + 1)) k)))))) z := by
        rw [Finset.smul_sum]
        refine sum_unshuffle2_congr_dims (by omega : (r + 1) + q = q + (r + 1)) rfl _ _
          fun τ₁ ↦ ?_
        rw [Equiv.Perm.sign_permCongr]
        have hsw2 := sum_unshuffle2_swap_blocks (r + 1) q
          (fun fAW fB ↦ ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
            P.apply (Fin.cons
              (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                  (τ₁ (Fin.castAdd p' (fB i)))))
                (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                    (τ₁ (Fin.castAdd p' (fAW (τ₂ (Fin.castAdd 1 u)))))))
                  (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                    (τ₁ (Fin.castAdd p' (fAW (τ₂ (Fin.natAdd r 0)))))))))
              (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                (τ₁ (Fin.natAdd ((r + 1) + q) k))))) z)
        have hL2 :
            (∑ σ₂ ∈ unshuffle2Finset (r + 1) q,
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  ((-1 : ℤ) ^ q * (Equiv.Perm.sign τ₂ : ℤ)) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd (r + 1) i))))))
                        (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.castAdd 1 u))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.natAdd r 0))))))))))
                      (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (τ₁ (Fin.natAdd ((r + 1) + q) k))))) z) =
            ((Equiv.Perm.sign τ₁ : ℤ) * (-1 : ℤ) ^ q) •
              ∑ σ₂ ∈ unshuffle2Finset (r + 1) q, (Equiv.Perm.sign σ₂ : ℤ) •
                ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                  P.apply (Fin.cons
                    (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd (r + 1) i))))))
                      (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.castAdd 1 u))))))))
                        (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.natAdd r 0))))))))))
                    (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                      (τ₁ (Fin.natAdd ((r + 1) + q) k))))) z := by
          simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
          simp only [smul_smul]; congr 1; ring
        rw [hL2, hsw2, smul_smul]
        have hp : ((Equiv.Perm.sign τ₁ : ℤ) * (-1 : ℤ) ^ q) * (-1 : ℤ) ^ ((r + 1) * q) =
            (-1 : ℤ) ^ (q * r) * (Equiv.Perm.sign τ₁ : ℤ) := by
          have hq : (-1 : ℤ) ^ q * (-1 : ℤ) ^ ((r + 1) * q) = (-1 : ℤ) ^ (q * r) := by
            rw [← pow_add]
            exact negOnePow_mod_two_eq (by
              have : q + (r + 1) * q = q * r + 2 * q := by ring
              omega)
          calc
            ((Equiv.Perm.sign τ₁ : ℤ) * (-1 : ℤ) ^ q) * (-1 : ℤ) ^ ((r + 1) * q) =
                ((-1 : ℤ) ^ q * (-1 : ℤ) ^ ((r + 1) * q)) * (Equiv.Perm.sign τ₁ : ℤ) := by ring
            _ = _ := by rw [hq]
        rw [hp, ← smul_smul]
        refine congrArg₂ ((· • ·) : ℤ → g → g) rfl ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
        rw [smul_smul]
        refine congrArg₂ ((· • ·) : ℤ → g → g) rfl (Finset.sum_congr rfl fun τ₂ _ ↦ ?_)
        refine congrArg₂ ((· • ·) : ℤ → g → g) rfl
          (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_))
        · refine congrArg₂ Q.apply ?_ ?_
          · ext i; exact congrArg xs' (Fin.ext (by
              simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
              exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
          · refine congrArg₂ S.apply ?_ ?_
            · ext u; exact congrArg xs' (Fin.ext (by
                simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
                exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
            · exact congrArg xs' (Fin.ext (by
                simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
                exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
        · ext k; exact congrArg xs' (Fin.ext (by
            simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
            exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
      have hL_rew :
          (∑ x ∈ unshuffle2Finset (r + 1) (q + p'), ∑ x_1 ∈ unshuffle2Finset r 1,
            ∑ x_2 ∈ unshuffle2Finset q p',
              ((Equiv.Perm.sign x : ℤ) * (Equiv.Perm.sign x_1 : ℤ)) •
                (-1 : ℤ) ^ q • (Equiv.Perm.sign x_2 : ℤ) •
                  P.apply (Fin.cons
                    (Q.apply (fun i ↦ sFun x x_1 (finCongr (Nat.add_comm 1 (q + p'))
                        (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                          (Fin.natAdd 1 (x_2 (Fin.castAdd p' i))))))
                      (sFun x x_1 (finCongr (Nat.add_comm 1 (q + p')) 0)))
                    (fun k ↦ sFun x x_1 (finCongr (Nat.add_comm 1 (q + p'))
                      (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                        (Fin.natAdd 1 (x_2 (Fin.natAdd q k))))))) z) =
          (-1 : ℤ) ^ (q * r) •
            ∑ τ₁ ∈ unshuffle2Finset (q + (r + 1)) p', ∑ σ₂ ∈ unshuffle2Finset q (r + 1),
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  (Equiv.Perm.sign τ₂ : ℤ) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                            (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd (r + 1) i)))))))
                        (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd q (τ₂ (Fin.castAdd 1 u)))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd q (τ₂ (Fin.natAdd r 0)))))))))))
                      (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                          (τ₁ (Fin.natAdd (q + (r + 1)) k)))))) z := by
        rw [← hL]
        calc
          _ = ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                ∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ σ₂ ∈ unshuffle2Finset q p',
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                    (-1 : ℤ) ^ q •
                      P.apply (Fin.cons
                        (Q.apply (fun i ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                            (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                              (Fin.natAdd 1 (σ₂ (Fin.castAdd p' i))))))
                          (sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p')) 0)))
                        (fun k ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                          (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                            (Fin.natAdd 1 (σ₂ (Fin.natAdd q k))))))) z := by
            rw [Finset.sum_comm]
            simp_rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦
              Finset.sum_congr rfl fun σ₂ _ ↦ ?_
            simp only [smul_smul]
            congr 1; ring
          _ = ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                ∑ τ₁ ∈ unshuffle2Finset ((r + 1) + q) p', ∑ σ₂ ∈ unshuffle2Finset (r + 1) q,
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                    (-1 : ℤ) ^ q •
                      P.apply (Fin.cons
                        (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                            (τ₁ (Fin.castAdd p' (σ₂ (Fin.natAdd (r + 1) i))))))
                          (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.castAdd 1 u))))))))
                            (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                              (τ₁ (Fin.castAdd p' (σ₂ (Fin.castAdd q (τ₂ (Fin.natAdd r 0))))))))))
                        (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                          (τ₁ (Fin.natAdd ((r + 1) + q) k))))) z := by
            refine Finset.sum_congr rfl fun τ₂ _ ↦ congrArg ((Equiv.Perm.sign τ₂ : ℤ) • ·) ?_
            let G_mid := fun (fAW : Fin (r + 1) → Fin ((r + 1) + q + p'))
                (fQ : Fin q → Fin ((r + 1) + q + p')) (fP : Fin p' → Fin ((r + 1) + q + p')) ↦
              (-1 : ℤ) ^ q •
                P.apply (Fin.cons
                  (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p') (fQ i)))
                    (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                        (fAW (τ₂ (Fin.castAdd 1 u)))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) q p') (fAW (τ₂ (Fin.natAdd r 0)))))))
                  (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p') (fP k)))) z
            have hL0 :
                (∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ σ₂ ∈ unshuffle2Finset q p',
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                    (-1 : ℤ) ^ q •
                      P.apply (Fin.cons
                        (Q.apply (fun i ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                            (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                              (Fin.natAdd 1 (σ₂ (Fin.castAdd p' i))))))
                          (sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p')) 0)))
                        (fun k ↦ sFun τ₁ τ₂ (finCongr (Nat.add_comm 1 (q + p'))
                          (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                            (Fin.natAdd 1 (σ₂ (Fin.natAdd q k))))))) z) =
                ∑ τ₁ ∈ unshuffle2Finset (r + 1) (q + p'), ∑ σ₂ ∈ unshuffle2Finset q p',
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                    G_mid
                      (fun i ↦ finCongr (Nat.add_assoc (r + 1) q p').symm
                        (τ₁ (Fin.castAdd (q + p') i)))
                      (fun j ↦ finCongr (Nat.add_assoc (r + 1) q p').symm
                        (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p' j)))))
                      (fun k ↦ finCongr (Nat.add_assoc (r + 1) q p').symm
                        (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd q k))))) := by
              dsimp only [sFun]
              refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
              refine congrArg₂ ((· • ·) : ℤ → g → g) rfl (congrArg₂ ((· • ·) : ℤ → g → g) rfl
                (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_)))
              · refine congrArg₂ Q.apply ?_ ?_
                · ext i
                  have hidx : finCongr (Nat.add_comm 1 (q + p'))
                      (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                        (Fin.natAdd 1 (σ₂ (Fin.castAdd p' i)))) =
                      (σ₂ (Fin.castAdd p' i)).succ := Fin.ext (by simp)
                  rw [hidx, Fin.cons_succ]
                  exact congrArg xs' (Fin.ext (by simp))
                · have h0 : finCongr (Nat.add_comm 1 (q + p')) (0 : Fin (1 + (q + p'))) = 0 :=
                    Fin.ext rfl
                  rw [h0, Fin.cons_zero]
                  refine congrArg₂ S.apply ?_ ?_
                  · ext u; exact congrArg xs' (Fin.ext (by simp))
                  · exact congrArg xs' (Fin.ext (by simp))
              · ext k
                have hidx : finCongr (Nat.add_comm 1 (q + p'))
                    (finCongr (by omega : 1 + (q + p') = 1 + (q + p'))
                      (Fin.natAdd 1 (σ₂ (Fin.natAdd q k)))) =
                    (σ₂ (Fin.natAdd q k)).succ := Fin.ext (by simp)
                rw [hidx, Fin.cons_succ]
                exact congrArg xs' (Fin.ext (by simp))
            exact hL0.trans
              ((sum_unshuffle3_eq_right (r + 1) q p' G_mid).symm.trans
                (sum_unshuffle3_eq_left (r + 1) q p' G_mid))
          _ = _ := by
            simp_rw [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
            simp only [smul_smul]
            congr 1; ring
      rw [hL_rew, ← sum_unshuffle3_eq_left q (r + 1) p' (fun fQ fAW fP ↦
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          P.apply (Fin.cons
            (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p') (fQ i))))
              (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                    (fAW (τ₂ (Fin.castAdd 1 u))))))
                (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                    (fAW (τ₂ (Fin.natAdd r 0))))))))
            (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
              (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p') (fP k))))) z),
        sum_unshuffle3_eq_right q (r + 1) p' (fun fQ fAW fP ↦
          ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
            P.apply (Fin.cons
              (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p') (fQ i))))
                (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                    (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                      (fAW (τ₂ (Fin.castAdd 1 u))))))
                  (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                    (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                      (fAW (τ₂ (Fin.natAdd r 0))))))))
              (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p') (fP k))))) z)]
      let ys := (xs ∘ finCongr (Nat.add_assoc (p' + 1) q r).symm) ∘
        finCongr (by omega : q + r + 1 + p' = p' + 1 + (q + r))
      have hRHS_re :
          (∑ x ∈ unshuffle3Finset (q + r) 1 p',
            (-1 : ℤ) ^ (q * r) •
              (Equiv.Perm.sign x : ℤ) •
                P.apply
                  (Fin.cons
                    (∑ σ ∈ unshuffle2Finset q r,
                      (Equiv.Perm.sign σ : ℤ) •
                        Q.apply
                          (fun i ↦ ys (x (Fin.castAdd p' (Fin.castAdd 1 (σ (Fin.castAdd r i))))))
                          (S.apply
                            (fun j ↦ ys (x (Fin.castAdd p' (Fin.castAdd 1 (σ (Fin.natAdd q j))))))
                            (ys (x (Fin.castAdd p' (Fin.natAdd (q + r) 0))))))
                    (fun k ↦ ys (x (Fin.natAdd (q + r + 1) k))))
                  z) =
          (-1 : ℤ) ^ (q * r) •
            ∑ ρ₁ ∈ unshuffle2Finset q (r + 1 + p'),
              ∑ ρ₂ ∈ unshuffle2Finset (r + 1) p',
                ((Equiv.Perm.sign ρ₁ : ℤ) * (Equiv.Perm.sign ρ₂ : ℤ)) •
                  ∑ τ₂ ∈ unshuffle2Finset r 1,
                    (Equiv.Perm.sign τ₂ : ℤ) •
                      P.apply
                        (Fin.cons
                          (Q.apply
                            (fun i ↦
                              xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                  (finCongr (Nat.add_assoc q (r + 1) p').symm
                                    (ρ₁ (Fin.castAdd ((r + 1) + p') i))))))
                            (S.apply
                              (fun u ↦
                                xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                    (finCongr (Nat.add_assoc q (r + 1) p').symm
                                      (ρ₁ (Fin.natAdd q (ρ₂ (Fin.castAdd p'
                                        (τ₂ (Fin.castAdd 1 u))))))))))
                              (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                  (finCongr (Nat.add_assoc q (r + 1) p').symm
                                    (ρ₁ (Fin.natAdd q (ρ₂ (Fin.castAdd p'
                                      (τ₂ (Fin.natAdd r 0))))))))))))
                          (fun k ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) q p')
                              (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                (finCongr (Nat.add_assoc q (r + 1) p').symm
                                  (ρ₁ (Fin.natAdd q (ρ₂ (Fin.natAdd (r + 1) k)))))))))
                        z := by
        rw [← Finset.smul_sum]
        refine congrArg (fun v : g ↦ (-1 : ℤ) ^ (q * r) • v) ?_
        calc
          _ = ∑ x ∈ unshuffle3Finset (q + r) 1 p', (Equiv.Perm.sign x : ℤ) •
                ∑ σ ∈ unshuffle2Finset q r, (Equiv.Perm.sign σ : ℤ) •
                  P.apply
                    (Fin.cons
                      (Q.apply
                        (fun i ↦ ys (x (Fin.castAdd p' (Fin.castAdd 1 (σ (Fin.castAdd r i))))))
                        (S.apply
                          (fun j ↦ ys (x (Fin.castAdd p' (Fin.castAdd 1 (σ (Fin.natAdd q j))))))
                          (ys (x (Fin.castAdd p' (Fin.natAdd (q + r) 0))))))
                      (fun k ↦ ys (x (Fin.natAdd (q + r + 1) k))))
                    z := by
            refine Finset.sum_congr rfl fun x _ ↦ congrArg ((Equiv.Perm.sign x : ℤ) • ·) ?_
            rw [apply_cons_sum]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [apply_cons_zsmul]
          _ = ∑ τ₁ ∈ unshuffle2Finset ((q + r) + 1) p',
                ∑ α ∈ unshuffle2Finset q (r + 1),
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α : ℤ)) •
                    ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                      P.apply
                        (Fin.cons
                          (Q.apply
                            (fun i ↦ ys (τ₁ (Fin.castAdd p' (α (Fin.castAdd (r + 1) i)))))
                            (S.apply
                              (fun u ↦ ys (τ₁ (Fin.castAdd p'
                                (α (Fin.natAdd q (τ₂ (Fin.castAdd 1 u)))))))
                              (ys (τ₁ (Fin.castAdd p'
                                (α (Fin.natAdd q (τ₂ (Fin.natAdd r 0)))))))))
                          (fun k ↦ ys (τ₁ (Fin.natAdd ((q + r) + 1) k))))
                        z := by
            rw [sum_unshuffle3_eq_left (q + r) 1 p' (fun fQR fW fP ↦
              ∑ σ ∈ unshuffle2Finset q r, (Equiv.Perm.sign σ : ℤ) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (fun i ↦ ys (fQR (σ (Fin.castAdd r i))))
                      (S.apply
                        (fun j ↦ ys (fQR (σ (Fin.natAdd q j))))
                        (ys (fW 0))))
                    (fun k ↦ ys (fP k)))
                  z)]
            refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
            let G_qr1 := fun (fQ : Fin q → Fin (q + r + 1)) (fS : Fin r → Fin (q + r + 1))
                (fW : Fin 1 → Fin (q + r + 1)) ↦
              P.apply
                (Fin.cons
                  (Q.apply
                    (fun i ↦ ys (τ₁ (Fin.castAdd p' (fQ i))))
                    (S.apply
                      (fun j ↦ ys (τ₁ (Fin.castAdd p' (fS j))))
                      (ys (τ₁ (Fin.castAdd p' (fW 0))))))
                  (fun k ↦ ys (τ₁ (Fin.natAdd ((q + r) + 1) k))))
                z
            have hinner1 :
                (∑ τ₂ ∈ unshuffle2Finset (q + r) 1,
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                    ∑ σ ∈ unshuffle2Finset q r, (Equiv.Perm.sign σ : ℤ) •
                      P.apply
                        (Fin.cons
                          (Q.apply
                            (fun i ↦ ys (τ₁ (Fin.castAdd p' (τ₂ (Fin.castAdd 1
                              (σ (Fin.castAdd r i)))))))
                            (S.apply
                              (fun j ↦ ys (τ₁ (Fin.castAdd p' (τ₂ (Fin.castAdd 1
                                (σ (Fin.natAdd q j)))))))
                              (ys (τ₁ (Fin.castAdd p' (τ₂ (Fin.natAdd (q + r) 0)))))))
                          (fun k ↦ ys (τ₁ (Fin.natAdd ((q + r) + 1) k))))
                        z) =
                (Equiv.Perm.sign τ₁ : ℤ) •
                  ∑ τ₂ ∈ unshuffle2Finset (q + r) 1, ∑ σ ∈ unshuffle2Finset q r,
                    ((Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign σ : ℤ)) •
                      G_qr1
                        (fun i ↦ τ₂ (Fin.castAdd 1 (σ (Fin.castAdd r i))))
                        (fun j ↦ τ₂ (Fin.castAdd 1 (σ (Fin.natAdd q j))))
                        (fun w ↦ τ₂ (Fin.natAdd (q + r) w)) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [smul_smul, smul_smul, mul_assoc]
            have hinner2 :
                ((Equiv.Perm.sign τ₁ : ℤ) •
                  ∑ α ∈ unshuffle2Finset q (r + 1), ∑ τ₂ ∈ unshuffle2Finset r 1,
                    ((Equiv.Perm.sign α : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                      G_qr1
                        (fun i ↦ finCongr (Nat.add_assoc q r 1).symm
                          (α (Fin.castAdd (r + 1) i)))
                        (fun j ↦ finCongr (Nat.add_assoc q r 1).symm
                          (α (Fin.natAdd q (τ₂ (Fin.castAdd 1 j)))))
                        (fun w ↦ finCongr (Nat.add_assoc q r 1).symm
                          (α (Fin.natAdd q (τ₂ (Fin.natAdd r w)))))) =
                ∑ α ∈ unshuffle2Finset q (r + 1),
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α : ℤ)) •
                    ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                      P.apply
                        (Fin.cons
                          (Q.apply
                            (fun i ↦ ys (τ₁ (Fin.castAdd p' (α (Fin.castAdd (r + 1) i)))))
                            (S.apply
                              (fun u ↦ ys (τ₁ (Fin.castAdd p'
                                (α (Fin.natAdd q (τ₂ (Fin.castAdd 1 u)))))))
                              (ys (τ₁ (Fin.castAdd p'
                                (α (Fin.natAdd q (τ₂ (Fin.natAdd r 0)))))))))
                          (fun k ↦ ys (τ₁ (Fin.natAdd ((q + r) + 1) k))))
                        z := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
              rw [smul_smul, smul_smul]
              refine congrArg₂ ((· • ·) : ℤ → g → g) (mul_assoc _ _ _).symm
                (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ rfl))
              refine congrArg₂ Q.apply ?_ ?_
              · ext i; exact congrArg ys (Fin.ext (congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by
                  simp))))
              · refine congrArg₂ S.apply ?_ ?_
                · ext u; exact congrArg ys (Fin.ext (congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by
                    simp))))
                · exact congrArg ys (Fin.ext (congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))))
            exact hinner1.trans ((congrArg ((Equiv.Perm.sign τ₁ : ℤ) • ·)
              ((sum_unshuffle3_eq_left q r 1 G_qr1).symm.trans
                (sum_unshuffle3_eq_right q r 1 G_qr1))).trans hinner2)
          _ = _ := by
            let G_qr1p := fun (fQ : Fin q → Fin (q + (r + 1) + p'))
                (fSW : Fin (r + 1) → Fin (q + (r + 1) + p'))
                (fP : Fin p' → Fin (q + (r + 1) + p')) ↦
              ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (fun i ↦ ys (finCongr (by omega : q + (r + 1) + p' = (q + r) + 1 + p')
                        (fQ i)))
                      (S.apply
                        (fun u ↦ ys (finCongr (by omega : q + (r + 1) + p' = (q + r) + 1 + p')
                          (fSW (τ₂ (Fin.castAdd 1 u)))))
                        (ys (finCongr (by omega : q + (r + 1) + p' = (q + r) + 1 + p')
                          (fSW (τ₂ (Fin.natAdd r 0)))))))
                    (fun k ↦ ys (finCongr (by omega : q + (r + 1) + p' = (q + r) + 1 + p')
                      (fP k))))
                  z
            have hstepA :
                (∑ τ₁ ∈ unshuffle2Finset ((q + r) + 1) p',
                  ∑ α ∈ unshuffle2Finset q (r + 1),
                    ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α : ℤ)) •
                      ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                        P.apply
                          (Fin.cons
                            (Q.apply
                              (fun i ↦ ys (τ₁ (Fin.castAdd p' (α (Fin.castAdd (r + 1) i)))))
                              (S.apply
                                (fun u ↦ ys (τ₁ (Fin.castAdd p'
                                  (α (Fin.natAdd q (τ₂ (Fin.castAdd 1 u)))))))
                                (ys (τ₁ (Fin.castAdd p'
                                  (α (Fin.natAdd q (τ₂ (Fin.natAdd r 0)))))))))
                            (fun k ↦ ys (τ₁ (Fin.natAdd ((q + r) + 1) k))))
                          z) =
                ∑ τ₁ ∈ unshuffle2Finset (q + (r + 1)) p',
                  ∑ α ∈ unshuffle2Finset q (r + 1),
                    ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α : ℤ)) •
                      G_qr1p
                        (fun i ↦ τ₁ (Fin.castAdd p' (α (Fin.castAdd (r + 1) i))))
                        (fun j ↦ τ₁ (Fin.castAdd p' (α (Fin.natAdd q j))))
                        (fun k ↦ τ₁ (Fin.natAdd (q + (r + 1)) k)) := by
              refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
              refine congrArg₂ ((· • ·) : ℤ → g → g) rfl (Finset.sum_congr rfl fun τ₂ _ ↦ ?_)
              rfl
            have hstepB :
                (∑ ρ₁ ∈ unshuffle2Finset q (r + 1 + p'),
                  ∑ ρ₂ ∈ unshuffle2Finset (r + 1) p',
                    ((Equiv.Perm.sign ρ₁ : ℤ) * (Equiv.Perm.sign ρ₂ : ℤ)) •
                      G_qr1p
                        (fun i ↦ finCongr (Nat.add_assoc q (r + 1) p').symm
                          (ρ₁ (Fin.castAdd ((r + 1) + p') i)))
                        (fun j ↦ finCongr (Nat.add_assoc q (r + 1) p').symm
                          (ρ₁ (Fin.natAdd q (ρ₂ (Fin.castAdd p' j)))))
                        (fun k ↦ finCongr (Nat.add_assoc q (r + 1) p').symm
                          (ρ₁ (Fin.natAdd q (ρ₂ (Fin.natAdd (r + 1) k)))))) =
                ∑ ρ₁ ∈ unshuffle2Finset q (r + 1 + p'),
                  ∑ ρ₂ ∈ unshuffle2Finset (r + 1) p',
                    ((Equiv.Perm.sign ρ₁ : ℤ) * (Equiv.Perm.sign ρ₂ : ℤ)) •
                      ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                        P.apply
                          (Fin.cons
                            (Q.apply
                              (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                  (finCongr (Nat.add_assoc q (r + 1) p').symm
                                    (ρ₁ (Fin.castAdd ((r + 1) + p') i))))))
                              (S.apply
                                (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                    (finCongr (Nat.add_assoc q (r + 1) p').symm
                                      (ρ₁ (Fin.natAdd q (ρ₂ (Fin.castAdd p'
                                        (τ₂ (Fin.castAdd 1 u))))))))))
                                (xs' (finCongr (Nat.add_assoc (r + 1) q p')
                                  (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                    (finCongr (Nat.add_assoc q (r + 1) p').symm
                                      (ρ₁ (Fin.natAdd q (ρ₂ (Fin.castAdd p'
                                        (τ₂ (Fin.natAdd r 0))))))))))))
                            (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) q p')
                              (finCongr (by omega : (q + (r + 1)) + p' = ((r + 1) + q) + p')
                                (finCongr (Nat.add_assoc q (r + 1) p').symm
                                  (ρ₁ (Fin.natAdd q (ρ₂ (Fin.natAdd (r + 1) k)))))))))
                          z := by
              refine Finset.sum_congr rfl fun ρ₁ _ ↦ Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
              refine congrArg₂ ((· • ·) : ℤ → g → g) rfl (Finset.sum_congr rfl fun τ₂ _ ↦ ?_)
              refine congrArg₂ ((· • ·) : ℤ → g → g) rfl
                (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_))
              · refine congrArg₂ Q.apply ?_ ?_
                · ext i; exact congrArg xs (Fin.ext (by simp only [finCongr_apply, Fin.val_cast]))
                · refine congrArg₂ S.apply ?_ ?_
                  · ext u; exact congrArg xs (Fin.ext (by
                      simp only [finCongr_apply, Fin.val_cast]))
                  · exact congrArg xs (Fin.ext (by simp only [finCongr_apply, Fin.val_cast]))
              · ext k; exact congrArg xs (Fin.ext (by simp only [finCongr_apply, Fin.val_cast]))
            exact hstepA.trans
              (((sum_unshuffle3_eq_left q (r + 1) p' G_qr1p).symm.trans
                (sum_unshuffle3_eq_right q (r + 1) p' G_qr1p)).trans hstepB)
      rw [hRHS_re]
  · cases p' with
    | zero => simp
    | succ p'' =>
      dsimp only
      rw [alt2TermEval_apply]
      dsimp only [sFun, xs']
      simp_rw [Finset.smul_sum]
      refine sum_unshuffle2_congr_dims rfl (by omega : q + (p'' + 1) = (q + 1) + p'') _ _
        fun τ₁ ↦ ?_
      rw [Equiv.Perm.sign_permCongr]
      refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [smul_smul]
      refine congrArg₂ ((· • ·) : ℤ → g → g) (by ring)
        (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_))
      · refine congrArg₂ Q.apply ?_ ?_
        · ext i
          have hidx : finCongr (Nat.add_comm 1 (q + (p'' + 1)))
              (finCongr (by omega : 1 + (q + 1 + p'') = 1 + (q + (p'' + 1)))
                (Fin.natAdd 1 (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))) =
              (finCongr (by omega : q + 1 + p'' = q + (p'' + 1))
                (ρ (Fin.castAdd p'' (Fin.castAdd 1 i)))).succ := Fin.ext (by simp; omega)
          rw [hidx, Fin.cons_succ]
          refine congrArg xs (Fin.ext ?_)
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp [finCongr_apply]))
        · have hidx : finCongr (Nat.add_comm 1 (q + (p'' + 1)))
              (finCongr (by omega : 1 + (q + 1 + p'') = 1 + (q + (p'' + 1)))
                (Fin.natAdd 1 (ρ (Fin.castAdd p'' (Fin.natAdd q 0))))) =
              (finCongr (by omega : q + 1 + p'' = q + (p'' + 1))
                (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))).succ := Fin.ext (by simp; omega)
          rw [hidx, Fin.cons_succ]
          refine congrArg xs (Fin.ext ?_)
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp [finCongr_apply]))
      · ext m
        refine Fin.cases ?_ (fun k ↦ ?_) m
        · have h0 : finCongr (Nat.add_comm 1 (q + (p'' + 1))) (0 : Fin (1 + (q + (p'' + 1)))) = 0 :=
            Fin.ext rfl
          simp only [Fin.cons_zero] at h0 ⊢
          rw [h0, Fin.cons_zero]
          refine congrArg₂ S.apply ?_ ?_
          · ext u
            refine congrArg xs (Fin.ext ?_)
            simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
            exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))
          · refine congrArg xs (Fin.ext ?_)
            simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
            exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp))
        · simp only [Fin.cons_succ]
          have hidx : finCongr (Nat.add_comm 1 (q + (p'' + 1)))
              (finCongr (by omega : 1 + (q + 1 + p'') = 1 + (q + (p'' + 1)))
                (Fin.natAdd 1 (ρ (Fin.natAdd (q + 1) k)))) =
              (finCongr (by omega : q + 1 + p'' = q + (p'' + 1))
                (ρ (Fin.natAdd (q + 1) k))).succ := Fin.ext (by simp; omega)
          rw [hidx, Fin.cons_succ]
          refine congrArg xs (Fin.ext ?_)
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          exact congrArg (fun a ↦ (τ₁ a).val) (Fin.ext (by simp [finCongr_apply]))

end CircleInsertion

end PreLie
