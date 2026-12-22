module

public import PaperLib.Algebra.NonAssociative.PreLie.CircleNested
public import PaperLib.Algebra.NonAssociative.PreLie.UnshuffleSplit

/-!
# First-Slot Inner-Argument Expansion for Matsushima--Nijenhuis Composition

This module defines the signed two-slot alternating insertion sum `PreLie.alt2TermEval` and
extracts the first-slot inner-argument branch identity `PreLie.mnCircle1_firstSlot_branch_eq`
for the nested Matsushima--Nijenhuis partial composition `(P ∘₁ Q) ∘₁ S` over an arbitrary
commutative ring `R`.

## Main declarations

- `PreLie.alt2TermEval`: signed two-slot insertion sum for `(p'' + 2)`-cochains.
- `PreLie.alt2TermEval_apply`: pointwise evaluation formula for `PreLie.alt2TermEval`.
- `PreLie.mnCircle1_firstSlot_branch_eq`: identification of the inner-argument branch of
  `(P ∘₁ Q) ∘₁ S` with `P ∘₁ (Q ∘₁ S)`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section CircleFirstSlot

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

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

/-- Signed two-slot alternating insertion sum arising when `Q` and `S` are inserted into
distinct alternating inputs of a `(p'' + 2)`-cochain `P`. -/
noncomputable def alt2TermEval {p'' q r : ℕ} (P : PreLieCochain R g g (p'' + 2))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p'' + 2 + q) + r) → g) (z : g) : g :=
  let xs' := xs ∘ finCongr (by omega : (r + 1) + ((q + 1) + p'') = (p'' + 2 + q) + r)
  (-1 : ℤ) ^ (q + 1) •
    ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset r 1,
      ∑ ρ ∈ unshuffle3Finset q 1 p'',
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
          P.apply
            (Fin.cons
              (Q.apply
                (fun i ↦
                  xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))))
                (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
              (Fin.cons
                (S.apply
                  (fun i ↦
                    xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1 i)))))
                  (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k)))))))
            z

/-- Pointwise evaluation formula for `PreLie.alt2TermEval`. -/
theorem alt2TermEval_apply {p'' q r : ℕ} (P : PreLieCochain R g g (p'' + 2))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p'' + 2 + q) + r) → g) (z : g) :
    alt2TermEval P Q S xs z =
      let xs' := xs ∘ finCongr (by omega : (r + 1) + ((q + 1) + p'') = (p'' + 2 + q) + r)
      (-1 : ℤ) ^ (q + 1) •
        ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset r 1,
          ∑ ρ ∈ unshuffle3Finset q 1 p'',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (fun i ↦
                      xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))))
                    (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
                  (Fin.cons
                    (S.apply
                      (fun i ↦
                        xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1 i)))))
                      (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                    (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k)))))))
                z := by
  unfold alt2TermEval
  rfl

/-- Identification of the inner-argument branch of `(P ∘₁ Q) ∘₁ S` with `P ∘₁ (Q ∘₁ S)`. -/
theorem mnCircle1_firstSlot_branch_eq {p' q r : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p' + 1 + q) + r) → g) (z : g) :
    (match q, Q with
     | 0, _ => (0 : g)
     | q' + 1, Q =>
       let xs' :=
         xs ∘ finCongr (by omega : (r + 1) + ((q' + 1) + p') = (p' + 1 + (q' + 1)) + r)
       ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'), ∑ τ₂ ∈ unshuffle2Finset r 1,
         ∑ ρ ∈ unshuffle3Finset q' 1 p',
           (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (Equiv.Perm.sign ρ : ℤ)) •
             P.apply
               (Fin.cons
                 (Q.apply
                   (Fin.cons
                     (S.apply
                       (fun u ↦
                         xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                       (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                     (fun i ↦
                       xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.castAdd 1 i)))))))
                   (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.natAdd q' 0)))))))
                 (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q' + 1) k))))))
               z) =
      ((mnCircle1 P (mnCircle1 Q S)).domCongr (Nat.add_assoc (p' + 1) q r).symm).apply xs z := by
  cases q with
  | zero =>
    simp only [mnCircle1_zero_left, mnCircle1_zero_right, PreLieCochain.domCongr_apply,
      PreLieCochain.zero_apply]
  | succ q' =>
    dsimp only
    let xs' := xs ∘ finCongr (by omega : (r + 1) + ((q' + 1) + p') = (p' + 1 + (q' + 1)) + r)
    have hL :
        (∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'), ∑ τ₂ ∈ unshuffle2Finset r 1,
          ∑ ρ ∈ unshuffle3Finset q' 1 p',
            (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (Fin.cons
                      (S.apply
                        (fun u ↦
                          xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                        (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                      (fun i ↦
                        xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.castAdd 1 i)))))))
                    (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.natAdd q' 0)))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q' + 1) k))))))
                z) =
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'),
            ∑ σ₂ ∈ unshuffle2Finset (q' + 1) p',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
                  P.apply
                    (Fin.cons
                      (Q.apply
                        (Fin.cons
                          (S.apply
                            (fun u ↦
                              xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                            (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                          (fun i ↦
                            xs' (τ₁ (Fin.natAdd (r + 1)
                              (σ₂ (Fin.castAdd p' (τ₃ (Fin.castAdd 1 i))))))))
                        (xs' (τ₁ (Fin.natAdd (r + 1)
                          (σ₂ (Fin.castAdd p' (τ₃ (Fin.natAdd q' 0))))))))
                      (fun k ↦
                        xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q' + 1) k))))))
                    z := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      have h3 := sum_unshuffle3_eq_left q' 1 p' (fun fQ wQ fP ↦
        P.apply
          (Fin.cons
            (Q.apply
              (Fin.cons
                (S.apply
                  (fun u ↦ xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                  (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (fQ i)))))
              (xs' (τ₁ (Fin.natAdd (r + 1) (wQ 0)))))
            (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (fP k)))))
          z)
      have hL0 :
          (∑ ρ ∈ unshuffle3Finset q' 1 p',
            (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (Fin.cons
                      (S.apply
                        (fun u ↦
                          xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                        (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                      (fun i ↦
                        xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.castAdd 1 i)))))))
                    (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.natAdd q' 0)))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q' + 1) k))))))
                z) =
          ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
            ∑ ρ ∈ unshuffle3Finset q' 1 p', (Equiv.Perm.sign ρ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (Fin.cons
                      (S.apply
                        (fun u ↦
                          xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                        (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                      (fun i ↦
                        xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.castAdd 1 i)))))))
                    (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p' (Fin.natAdd q' 0)))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q' + 1) k))))))
                z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [smul_smul]
      rw [hL0, h3, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ₃ _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have hR :
        (∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'),
            ∑ σ₂ ∈ unshuffle2Finset (q' + 1) p',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
                  P.apply
                    (Fin.cons
                      (Q.apply
                        (Fin.cons
                          (S.apply
                            (fun u ↦
                              xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                            (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                          (fun i ↦
                            xs' (τ₁ (Fin.natAdd (r + 1)
                              (σ₂ (Fin.castAdd p' (τ₃ (Fin.castAdd 1 i))))))))
                        (xs' (τ₁ (Fin.natAdd (r + 1)
                          (σ₂ (Fin.castAdd p' (τ₃ (Fin.natAdd q' 0))))))))
                      (fun k ↦
                        xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q' + 1) k))))))
                    z) =
        ∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q' + 1)) p',
          ∑ α₂ ∈ unshuffle2Finset (r + 1) (q' + 1),
            ∑ τ₃ ∈ unshuffle2Finset q' 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) *
                ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                              (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                                (τ₂ (Fin.castAdd 1 u))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                              (τ₂ (Fin.natAdd r 0)))))))))
                        (fun i ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                              (τ₃ (Fin.castAdd 1 i)))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                          (τ₃ (Fin.natAdd q' 0)))))))))
                    (fun k ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                  z := by
      have htmp :
          (∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
            ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'),
              ∑ σ₂ ∈ unshuffle2Finset (q' + 1) p',
                ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                  ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply
                      (Fin.cons
                        (Q.apply
                          (Fin.cons
                            (S.apply
                              (fun u ↦
                                xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                              (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                            (fun i ↦
                              xs' (τ₁ (Fin.natAdd (r + 1)
                                (σ₂ (Fin.castAdd p' (τ₃ (Fin.castAdd 1 i))))))))
                          (xs' (τ₁ (Fin.natAdd (r + 1)
                            (σ₂ (Fin.castAdd p' (τ₃ (Fin.natAdd q' 0))))))))
                        (fun k ↦
                          xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q' + 1) k))))))
                      z) =
          ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
            ∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q' + 1)) p',
              ∑ α₂ ∈ unshuffle2Finset (r + 1) (q' + 1),
                ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) •
                  ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply
                      (Fin.cons
                        (Q.apply
                          (Fin.cons
                            (S.apply
                              (fun u ↦
                                xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                                  (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                                    (τ₂ (Fin.castAdd 1 u))))))))
                              (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                                (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                                  (τ₂ (Fin.natAdd r 0)))))))))
                            (fun i ↦
                              xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                                (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                                  (τ₃ (Fin.castAdd 1 i)))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                              (τ₃ (Fin.natAdd q' 0)))))))))
                        (fun k ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                      z := by
        refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
        congr 1
        let G₁ := fun (fS : Fin (r + 1) → Fin ((r + 1) + (q' + 1) + p'))
            (fQ1 : Fin (q' + 1) → Fin ((r + 1) + (q' + 1) + p'))
            (fP : Fin p' → Fin ((r + 1) + (q' + 1) + p')) ↦
          ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
            P.apply
              (Fin.cons
                (Q.apply
                  (Fin.cons
                    (S.apply
                      (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (fS (τ₂ (Fin.castAdd 1 u)))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (fS (τ₂ (Fin.natAdd r 0))))))
                    (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                      (fQ1 (τ₃ (Fin.castAdd 1 i))))))
                  (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                    (fQ1 (τ₃ (Fin.natAdd q' 0))))))
                (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p') (fP k))))
              z
        have hL0 :
            (∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'),
              ∑ σ₂ ∈ unshuffle2Finset (q' + 1) p',
                ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                  ∑ τ₃ ∈ unshuffle2Finset q' 1, (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply
                      (Fin.cons
                        (Q.apply
                          (Fin.cons
                            (S.apply
                              (fun u ↦
                                xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.castAdd 1 u)))))
                              (xs' (τ₁ (Fin.castAdd ((q' + 1) + p') (τ₂ (Fin.natAdd r 0))))))
                            (fun i ↦
                              xs' (τ₁ (Fin.natAdd (r + 1)
                                (σ₂ (Fin.castAdd p' (τ₃ (Fin.castAdd 1 i))))))))
                          (xs' (τ₁ (Fin.natAdd (r + 1)
                            (σ₂ (Fin.castAdd p' (τ₃ (Fin.natAdd q' 0))))))))
                        (fun k ↦
                          xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q' + 1) k))))))
                      z) =
            ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q' + 1) + p'),
              ∑ τ₂' ∈ unshuffle2Finset (q' + 1) p',
                ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂' : ℤ)) •
                  G₁
                    (fun i ↦ finCongr (Nat.add_assoc (r + 1) (q' + 1) p').symm
                      (τ₁ (Fin.castAdd ((q' + 1) + p') i)))
                    (fun j ↦ finCongr (Nat.add_assoc (r + 1) (q' + 1) p').symm
                      (τ₁ (Fin.natAdd (r + 1) (τ₂' (Fin.castAdd p' j)))))
                    (fun k ↦ finCongr (Nat.add_assoc (r + 1) (q' + 1) p').symm
                      (τ₁ (Fin.natAdd (r + 1) (τ₂' (Fin.natAdd (q' + 1) k))))) := by
          refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
          congr 1
        exact hL0.trans
          ((sum_unshuffle3_eq_right (r + 1) (q' + 1) p' G₁).symm.trans
            (sum_unshuffle3_eq_left (r + 1) (q' + 1) p' G₁))
      rw [htmp]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₃ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
    have hrecomb :
        (∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q' + 1)) p',
          ∑ α₂ ∈ unshuffle2Finset (r + 1) (q' + 1),
            ∑ τ₃ ∈ unshuffle2Finset q' 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) *
                ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                              (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                                (τ₂ (Fin.castAdd 1 u))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                              (τ₂ (Fin.natAdd r 0)))))))))
                        (fun i ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                              (τ₃ (Fin.castAdd 1 i)))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                          (τ₃ (Fin.natAdd q' 0)))))))))
                    (fun k ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                  z) =
        ∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q' + 1)) p',
          ∑ γ₁ ∈ unshuffle2Finset ((r + 1) + q') 1,
            ∑ γ₂ ∈ unshuffle2Finset (r + 1) q', ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign γ₁ : ℤ)) *
                ((Equiv.Perm.sign γ₂ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                              (α₁ (Fin.castAdd p'
                                (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                  (γ₁ (Fin.castAdd 1 (γ₂ (Fin.castAdd q'
                                    (τ₂ (Fin.castAdd 1 u)))))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p'
                              (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                (γ₁ (Fin.castAdd 1 (γ₂ (Fin.castAdd q'
                                  (τ₂ (Fin.natAdd r 0))))))))))))
                        (fun i ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p'
                              (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                (γ₁ (Fin.castAdd 1 (γ₂ (Fin.natAdd (r + 1) i))))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p'
                          (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                            (γ₁ (Fin.natAdd ((r + 1) + q') 0))))))))
                    (fun k ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                  z := by
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      let G₂ := fun (fS : Fin (r + 1) → Fin ((r + 1) + q' + 1))
          (fQ : Fin q' → Fin ((r + 1) + q' + 1))
          (fW : Fin 1 → Fin ((r + 1) + q' + 1)) ↦
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          P.apply
            (Fin.cons
              (Q.apply
                (Fin.cons
                  (S.apply
                    (fun u ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p'
                          (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                            (fS (τ₂ (Fin.castAdd 1 u))))))))
                    (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                      (α₁ (Fin.castAdd p'
                        (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                          (fS (τ₂ (Fin.natAdd r 0)))))))))
                  (fun i ↦
                    xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                      (α₁ (Fin.castAdd p'
                        (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                          (fQ i)))))))
                (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                  (α₁ (Fin.castAdd p'
                    (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                      (fW 0)))))))
              (fun k ↦
                xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                  (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
            z
      have hG₂_lhs :
          (∑ α₂ ∈ unshuffle2Finset (r + 1) (q' + 1),
            ∑ τ₃ ∈ unshuffle2Finset q' 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) *
                ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                              (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                                (τ₂ (Fin.castAdd 1 u))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.castAdd (q' + 1)
                              (τ₂ (Fin.natAdd r 0)))))))))
                        (fun i ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                              (τ₃ (Fin.castAdd 1 i)))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p' (α₂ (Fin.natAdd (r + 1)
                          (τ₃ (Fin.natAdd q' 0)))))))))
                    (fun k ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                  z) =
          (Equiv.Perm.sign α₁ : ℤ) •
            ∑ α₂ ∈ unshuffle2Finset (r + 1) (q' + 1), ∑ τ₃ ∈ unshuffle2Finset q' 1,
              ((Equiv.Perm.sign α₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
                G₂
                  (fun i ↦ finCongr (Nat.add_assoc (r + 1) q' 1).symm
                    (α₂ (Fin.castAdd (q' + 1) i)))
                  (fun j ↦ finCongr (Nat.add_assoc (r + 1) q' 1).symm
                    (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.castAdd 1 j)))))
                  (fun k ↦ finCongr (Nat.add_assoc (r + 1) q' 1).symm
                    (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.natAdd q' k))))) := by
        dsimp only [G₂]
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun τ₃ _ ↦
          Finset.sum_congr rfl fun τ₂ _ ↦ ?_
        rw [smul_smul, smul_smul]
        have hsign : ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) *
            ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) =
            (Equiv.Perm.sign α₁ : ℤ) *
              (((Equiv.Perm.sign α₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) *
                (Equiv.Perm.sign τ₂ : ℤ)) := by ring
        rw [hsign]
        refine congrArg₂ ((· • ·) : ℤ → g → g) (by ring)
          (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ rfl))
        refine congrArg₂ Q.apply (congrArg₂ Fin.cons ?_ ?_) ?_
        · refine congrArg₂ S.apply ?_ ?_
          · ext u
            refine congrArg xs' (Fin.ext ?_)
            simp only [finCongr_apply, Fin.val_cast]
            exact congrArg (fun a ↦ (α₁ a).val) (Fin.ext (by simp))
          · refine congrArg xs' (Fin.ext ?_)
            simp only [finCongr_apply, Fin.val_cast]
            exact congrArg (fun a ↦ (α₁ a).val) (Fin.ext (by simp))
        · ext i
          refine congrArg xs' (Fin.ext ?_)
          simp only [finCongr_apply, Fin.val_cast]
          exact congrArg (fun a ↦ (α₁ a).val) (Fin.ext (by simp))
        · refine congrArg xs' (Fin.ext ?_)
          simp only [finCongr_apply, Fin.val_cast]
          exact congrArg (fun a ↦ (α₁ a).val) (Fin.ext (by simp))
      have hG₂_rhs :
          ((Equiv.Perm.sign α₁ : ℤ) •
            ∑ γ₁ ∈ unshuffle2Finset ((r + 1) + q') 1, ∑ γ₂ ∈ unshuffle2Finset (r + 1) q',
              ((Equiv.Perm.sign γ₁ : ℤ) * (Equiv.Perm.sign γ₂ : ℤ)) •
                G₂
                  (fun i ↦ γ₁ (Fin.castAdd 1 (γ₂ (Fin.castAdd q' i))))
                  (fun j ↦ γ₁ (Fin.castAdd 1 (γ₂ (Fin.natAdd (r + 1) j))))
                  (fun k ↦ γ₁ (Fin.natAdd ((r + 1) + q') k))) =
          ∑ γ₁ ∈ unshuffle2Finset ((r + 1) + q') 1,
            ∑ γ₂ ∈ unshuffle2Finset (r + 1) q', ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign γ₁ : ℤ)) *
                ((Equiv.Perm.sign γ₂ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                              (α₁ (Fin.castAdd p'
                                (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                  (γ₁ (Fin.castAdd 1 (γ₂ (Fin.castAdd q'
                                    (τ₂ (Fin.castAdd 1 u)))))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p'
                              (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                (γ₁ (Fin.castAdd 1 (γ₂ (Fin.castAdd q'
                                  (τ₂ (Fin.natAdd r 0))))))))))))
                        (fun i ↦
                          xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                            (α₁ (Fin.castAdd p'
                              (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                                (γ₁ (Fin.castAdd 1 (γ₂ (Fin.natAdd (r + 1) i))))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.castAdd p'
                          (finCongr (by omega : (r + 1) + q' + 1 = (r + 1) + (q' + 1))
                            (γ₁ (Fin.natAdd ((r + 1) + q') 0))))))))
                    (fun k ↦
                      xs' (finCongr (Nat.add_assoc (r + 1) (q' + 1) p')
                        (α₁ (Fin.natAdd ((r + 1) + (q' + 1)) k)))))
                  z := by
        dsimp only [G₂]
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun γ₁ _ ↦ Finset.sum_congr rfl fun γ₂ _ ↦
          Finset.sum_congr rfl fun τ₂ _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring
      exact hG₂_lhs.trans
        (congrArg ((Equiv.Perm.sign α₁ : ℤ) • ·)
          ((sum_unshuffle3_eq_right (r + 1) q' 1 G₂).symm.trans
            (sum_unshuffle3_eq_left (r + 1) q' 1 G₂)) |>.trans hG₂_rhs)
    let zs :=
      (xs ∘ finCongr (Nat.add_assoc (p' + 1) (q' + 1) r).symm) ∘
        finCongr (by omega : (q' + 1 + r) + 1 + p' = (p' + 1) + ((q' + 1) + r))
    have hRHS :
        ((mnCircle1 P (mnCircle1 Q S)).domCongr
          (Nat.add_assoc (p' + 1) (q' + 1) r).symm).apply xs z =
        ∑ ρ₁ ∈ unshuffle2Finset ((q' + 1 + r) + 1) p',
          ∑ ρ₂ ∈ unshuffle2Finset (q' + 1 + r) 1,
            ∑ γ₂ ∈ unshuffle2Finset (r + 1) q', ∑ τ₂ ∈ unshuffle2Finset r 1,
              (((Equiv.Perm.sign ρ₁ : ℤ) * (Equiv.Perm.sign ρ₂ : ℤ)) *
                ((Equiv.Perm.sign γ₂ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦
                            zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                              (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                                (γ₂ (Fin.castAdd q' (τ₂ (Fin.castAdd 1 u))))))))))
                          (zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                            (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                              (γ₂ (Fin.castAdd q' (τ₂ (Fin.natAdd r 0)))))))))))
                        (fun i ↦
                          zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                            (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                              (γ₂ (Fin.natAdd (r + 1) i)))))))))
                      (zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.natAdd (q' + 1 + r) 0))))))
                    (fun k ↦ zs (ρ₁ (Fin.natAdd ((q' + 1 + r) + 1) k))))
                  z := by
      simp only [PreLieCochain.domCongr_apply, mnCircle1_succ_apply, Units.smul_def]
      dsimp only [zs]
      calc
        _ = ∑ ρ ∈ unshuffle3Finset (q' + 1 + r) 1 p', (Equiv.Perm.sign ρ : ℤ) •
              ∑ σ ∈ unshuffle3Finset r 1 q', (Equiv.Perm.sign σ : ℤ) •
                P.apply
                  (Fin.cons
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun i ↦
                            zs (ρ (Fin.castAdd p' (Fin.castAdd 1
                              (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                                (σ (Fin.castAdd q' (Fin.castAdd 1 i))))))))
                          (zs (ρ (Fin.castAdd p' (Fin.castAdd 1
                            (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                              (σ (Fin.castAdd q' (Fin.natAdd r 0)))))))))
                        (fun i ↦
                          zs (ρ (Fin.castAdd p' (Fin.castAdd 1
                            (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                              (σ (Fin.natAdd (r + 1) i))))))))
                      (zs (ρ (Fin.castAdd p' (Fin.natAdd (q' + 1 + r) 0)))))
                    (fun k ↦ zs (ρ (Fin.natAdd (q' + 1 + r + 1) k))))
                  z := by
          refine Finset.sum_congr rfl fun ρ _ ↦ congrArg ((Equiv.Perm.sign ρ : ℤ) • ·) ?_
          rw [apply_cons_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [apply_cons_zsmul]
          rfl
        _ = _ := by
          rw [sum_unshuffle3_eq_left (q' + 1 + r) 1 p' (fun fQW fW fP ↦
            ∑ σ ∈ unshuffle3Finset r 1 q', (Equiv.Perm.sign σ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply
                    (Fin.cons
                      (S.apply
                        (fun i ↦
                          zs (fQW (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                            (σ (Fin.castAdd q' (Fin.castAdd 1 i))))))
                        (zs (fQW (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                          (σ (Fin.castAdd q' (Fin.natAdd r 0)))))))
                      (fun i ↦
                        zs (fQW (finCongr (by omega : r + 1 + q' = q' + 1 + r)
                          (σ (Fin.natAdd (r + 1) i))))))
                    (zs (fW 0)))
                  (fun k ↦ zs (fP k)))
                z)]
          refine Finset.sum_congr rfl fun ρ₁ _ ↦ Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
          rw [sum_unshuffle3_eq_left r 1 q' (fun fS fW fQ ↦
            P.apply
              (Fin.cons
                (Q.apply
                  (Fin.cons
                    (S.apply
                      (fun u ↦
                        zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                          (finCongr (by omega : r + 1 + q' = q' + 1 + r) (fS u)))))))
                      (zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                        (finCongr (by omega : r + 1 + q' = q' + 1 + r) (fW 0))))))))
                    (fun i ↦
                      zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.castAdd 1
                        (finCongr (by omega : r + 1 + q' = q' + 1 + r) (fQ i))))))))
                  (zs (ρ₁ (Fin.castAdd p' (ρ₂ (Fin.natAdd (q' + 1 + r) 0))))))
                (fun k ↦ zs (ρ₁ (Fin.natAdd ((q' + 1 + r) + 1) k))))
              z)]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
          rw [smul_smul]
    rw [hL, hR, hrecomb, hRHS]
    refine sum_unshuffle2_congr_dims
      (by omega : (r + 1) + (q' + 1) = (q' + 1 + r) + 1) rfl _ _ fun α₁ ↦ ?_
    refine sum_unshuffle2_congr_dims
      (by omega : (r + 1) + q' = q' + 1 + r) rfl _ _ fun γ₁ ↦ ?_
    refine Finset.sum_congr rfl fun γ₂ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_permCongr]
    refine congrArg (_ • ·) (congrArg (fun f ↦ P.apply f z) (congrArg₂ Fin.cons ?_ ?_))
    · refine congrArg₂ Q.apply (congrArg₂ Fin.cons ?_ ?_) ?_
      · refine congrArg₂ S.apply ?_ ?_
        · ext u
          refine congrArg xs (Fin.ext ?_)
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          refine congrArg (fun a ↦ (α₁ a).val) (Fin.ext ?_)
          simp only [Fin.val_castAdd, Fin.val_cast]
          exact congrArg (fun b ↦ (γ₁ b).val) (Fin.ext (by simp [finCongr_apply]))
        · refine congrArg xs (Fin.ext ?_)
          simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
          refine congrArg (fun a ↦ (α₁ a).val) (Fin.ext ?_)
          simp only [Fin.val_castAdd, Fin.val_cast]
          exact congrArg (fun b ↦ (γ₁ b).val) (Fin.ext (by simp [finCongr_apply]))
      · ext i
        refine congrArg xs (Fin.ext ?_)
        simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
        refine congrArg (fun a ↦ (α₁ a).val) (Fin.ext ?_)
        simp only [Fin.val_castAdd, Fin.val_cast]
        exact congrArg (fun b ↦ (γ₁ b).val) (Fin.ext (by simp [finCongr_apply]))
      · refine congrArg xs (Fin.ext ?_)
        simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
        refine congrArg (fun a ↦ (α₁ a).val) (Fin.ext ?_)
        simp only [Fin.val_castAdd, Fin.val_cast]
        exact congrArg (fun b ↦ (γ₁ b).val) (Fin.ext (by simp [finCongr_apply]))
    · ext k
      refine congrArg xs (Fin.ext ?_)
      simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
      exact congrArg (fun a ↦ (α₁ a).val) (Fin.ext (by simp [finCongr_apply]))

end CircleFirstSlot

end PreLie
