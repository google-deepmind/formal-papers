module

public import PaperLib.Algebra.NonAssociative.PreLie.CircleInsertion

/-!
# Koszul Graded Right-Symmetry of the Matsushima--Nijenhuis Circle Product

This module proves that the Matsushima--Nijenhuis graded circle product `P ∘ Q` satisfies the
Koszul graded right-symmetry identity
`(P ∘ Q) ∘ S - P ∘ (Q ∘ S) = (-1)^(q * r) • ((P ∘ S) ∘ Q - P ∘ (S ∘ Q))` over an arbitrary
commutative ring `R`.

## Main declarations

- `PreLie.alt2TermEval_swap`: Koszul sign transformation of `alt2TermEval P Q S` under swapping `Q`
  and `S`.
- `PreLie.mnCircle_gradedRightSymm`: Koszul graded right-symmetry of `PreLie.mnCircle`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section CircleRightSymm

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

/-- Koszul sign transformation of `alt2TermEval P Q S` under exchanging `(Q, q)` and `(S, r)`. -/
theorem alt2TermEval_swap {p'' q r : ℕ} (P : PreLieCochain R g g (p'' + 2))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p'' + 2 + q) + r) → g) (z : g) :
    alt2TermEval P Q S xs z =
      (-1 : ℤ) ^ (q * r) •
        alt2TermEval P S Q (xs ∘ finCongr (by omega : (p'' + 2 + r) + q = (p'' + 2 + q) + r)) z :=
          by
  simp only [alt2TermEval_apply]
  let xs' := xs ∘ finCongr (by omega : (r + 1) + ((q + 1) + p'') = (p'' + 2 + q) + r)
  have h1 :
      (∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset r 1,
        ∑ ρ ∈ unshuffle3Finset q 1 p'',
          ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
            P.apply
              (Fin.cons
                (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1
                  i))))))
                  (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
                (Fin.cons
                  (S.apply (fun i ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1 i)))))
                    (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k)))))))
              z) =
      ∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q + 1)) p'',
        ∑ α₂ ∈ unshuffle2Finset (r + 1) (q + 1),
          ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) •
            ∑ τ₂ ∈ unshuffle2Finset r 1, ∑ τ₃ ∈ unshuffle2Finset q 1,
              ((Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
                P.apply (Fin.cons
                  (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                    (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                  (Fin.cons
                    (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.castAdd 1 u))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.natAdd r 0)))))))))
                    (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z := by
    have hstep1 :
        (∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset r 1,
          ∑ ρ ∈ unshuffle3Finset q 1 p'',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                      (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))))
                    (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
                  (Fin.cons
                    (S.apply (fun i ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'')
                        (τ₂ (Fin.castAdd 1 i)))))
                      (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                    (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k)))))))
                z) =
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (q + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q 1,
                  (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p'' (τ₃
                        (Fin.castAdd 1 i)))))))
                        (xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p'' (τ₃ (Fin.natAdd q
                          0))))))))
                      (Fin.cons
                        (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1
                          u)))))
                          (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                        (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q + 1) k)))))))
                      z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      have h3 := sum_unshuffle3_eq_left q 1 p'' (fun fQ wQ fP ↦
        P.apply (Fin.cons
          (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (fQ i))))
            (xs' (τ₁ (Fin.natAdd (r + 1) (wQ 0)))))
          (Fin.cons
            (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1 u)))))
              (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
            (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (fP k)))))) z)
      have hL0 :
          (∑ ρ ∈ unshuffle3Finset q 1 p'',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply (Fin.cons
                (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                    (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))))
                  (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
                (Fin.cons
                  (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'')
                      (τ₂ (Fin.castAdd 1 u)))))
                    (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k))))))) z) =
          ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
            ∑ ρ ∈ unshuffle3Finset q 1 p'', (Equiv.Perm.sign ρ : ℤ) •
              P.apply (Fin.cons
                (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                    (ρ (Fin.castAdd p'' (Fin.castAdd 1 i))))))
                  (xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.castAdd p'' (Fin.natAdd q 0)))))))
                (Fin.cons
                  (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'')
                      (τ₂ (Fin.castAdd 1 u)))))
                    (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                  (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (ρ (Fin.natAdd (q + 1) k))))))) z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [smul_smul]
      rw [hL0, h3]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun τ₃ _ ↦ ?_
      simp only [smul_smul]
      congr 1; ring
    have hinner1 :
        (∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (q + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q 1,
                  (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p'' (τ₃
                        (Fin.castAdd 1 i)))))))
                        (xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p'' (τ₃ (Fin.natAdd q
                          0))))))))
                      (Fin.cons
                        (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.castAdd 1
                          u)))))
                          (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                        (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q + 1) k))))))) z) =
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          ∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q + 1)) p'',
            ∑ α₂ ∈ unshuffle2Finset (r + 1) (q + 1),
              ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q 1,
                  (Equiv.Perm.sign τ₃ : ℤ) •
                    P.apply (Fin.cons
                      (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                          (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                        (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                          (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                      (Fin.cons
                        (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                            (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.castAdd 1
                              u))))))))
                          (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                            (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.natAdd r
                              0)))))))))
                        (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                          (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z := by
      refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      congr 1
      let G₁ := fun (fS : Fin (r + 1) → Fin ((r + 1) + (q + 1) + p''))
          (fQ : Fin (q + 1) → Fin ((r + 1) + (q + 1) + p''))
          (fP : Fin p'' → Fin ((r + 1) + (q + 1) + p'')) ↦
        ∑ τ₃ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₃ : ℤ) •
          P.apply (Fin.cons
            (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                (fQ (τ₃ (Fin.castAdd 1 i)))))
              (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'') (fQ (τ₃ (Fin.natAdd q 0))))))
            (Fin.cons
              (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                  (fS (τ₂ (Fin.castAdd 1 u)))))
                (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'') (fS (τ₂ (Fin.natAdd r 0))))))
              (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'') (fP k))))) z
      have hL0 :
          (∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (q + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₃ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₃ : ℤ) •
                  P.apply (Fin.cons
                    (Q.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                        (σ₂ (Fin.castAdd p'' (τ₃ (Fin.castAdd 1 i)))))))
                      (xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd p'' (τ₃ (Fin.natAdd q 0))))))))
                    (Fin.cons
                      (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd ((q + 1) + p'')
                          (τ₂ (Fin.castAdd 1 u)))))
                        (xs' (τ₁ (Fin.castAdd ((q + 1) + p'') (τ₂ (Fin.natAdd r 0))))))
                      (fun k ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd (q + 1) k))))))) z) =
          ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((q + 1) + p''),
            ∑ τ₂' ∈ unshuffle2Finset (q + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂' : ℤ)) •
                G₁
                  (fun i ↦ finCongr (Nat.add_assoc (r + 1) (q + 1) p'').symm
                    (τ₁ (Fin.castAdd ((q + 1) + p'') i)))
                  (fun j ↦ finCongr (Nat.add_assoc (r + 1) (q + 1) p'').symm
                    (τ₁ (Fin.natAdd (r + 1) (τ₂' (Fin.castAdd p'' j)))))
                  (fun k ↦ finCongr (Nat.add_assoc (r + 1) (q + 1) p'').symm
                    (τ₁ (Fin.natAdd (r + 1) (τ₂' (Fin.natAdd (q + 1) k))))) := by
        refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
        congr 1
      exact hL0.trans
        ((sum_unshuffle3_eq_right (r + 1) (q + 1) p'' G₁).symm.trans
          (sum_unshuffle3_eq_left (r + 1) (q + 1) p'' G₁))
    rw [hstep1, hinner1]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₃ _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [h1]
  have hswap_inner (α₁ : Equiv.Perm (Fin (((r + 1) + (q + 1)) + p''))) :
      (∑ α₂ ∈ unshuffle2Finset (r + 1) (q + 1),
        (Equiv.Perm.sign α₂ : ℤ) •
          ∑ τ₂ ∈ unshuffle2Finset r 1, ∑ τ₃ ∈ unshuffle2Finset q 1,
            ((Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
              P.apply (Fin.cons
                (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                    (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                  (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                    (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                (Fin.cons
                  (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.castAdd 1 u))))))))
                    (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.natAdd r 0)))))))))
                  (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                    (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z) =
      ((-1 : ℤ) ^ ((r + 1) * (q + 1)) * (-1 : ℤ)) •
        ∑ β₂ ∈ unshuffle2Finset (q + 1) (r + 1),
          (Equiv.Perm.sign β₂ : ℤ) •
            ∑ τ₃ ∈ unshuffle2Finset q 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
              ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply (Fin.cons
                  (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                        (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u)))))))))
                    (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                        (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0))))))))))
                  (Fin.cons
                    (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                          (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i)))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                          (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0))))))))))
                    (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z := by
    have hsw_blocks := sum_unshuffle2_swap_blocks (r + 1) (q + 1)
      (fun fS fQ ↦
        ∑ τ₂ ∈ unshuffle2Finset r 1, ∑ τ₃ ∈ unshuffle2Finset q 1,
          ((Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
            P.apply (Fin.cons
              (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                  (α₁ (Fin.castAdd p'' (fQ (τ₃ (Fin.castAdd 1 i)))))))
                (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                  (α₁ (Fin.castAdd p'' (fQ (τ₃ (Fin.natAdd q 0))))))))
              (Fin.cons
                (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                    (α₁ (Fin.castAdd p'' (fS (τ₂ (Fin.castAdd 1 u)))))))
                  (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                    (α₁ (Fin.castAdd p'' (fS (τ₂ (Fin.natAdd r 0))))))))
                (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                  (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z)
    rw [hsw_blocks]
    conv_rhs => rw [← smul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    rw [smul_comm (-1 : ℤ) (Equiv.Perm.sign β₂ : ℤ)]
    congr 1
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ₃ _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    have hsw := P.map_swap
      (Fin.cons
        (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
            (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
              (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u)))))))))
          (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
            (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
              (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0))))))))))
        (Fin.cons
          (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i)))))))))
            (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0))))))))))
          (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
            (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k))))))
      (Fin.zero_ne_one : (0 : Fin (p'' + 2)) ≠ 1) z
    have hcomp :
        ((Fin.cons
          (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u)))))))))
            (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0))))))))))
          (Fin.cons
            (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                  (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i)))))))))
              (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                  (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0))))))))))
            (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) ∘ Equiv.swap 0 1) =
        Fin.cons
          (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i)))))))))
            (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0))))))))))
          (Fin.cons
            (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                  (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u)))))))))
              (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                (α₁ (Fin.castAdd p'' (finCongr (Nat.add_comm (q + 1) (r + 1))
                  (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0))))))))))
            (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
              (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k))))) := by
      ext m
      refine Fin.cases ?_ (fun j ↦ ?_) m
      · simp
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp
        · have hk0 : k.succ.succ ≠ (0 : Fin (p'' + 2)) := Fin.succ_ne_zero _
          have hk1 : k.succ.succ ≠ (1 : Fin (p'' + 2)) := by simp [Fin.ext_iff]
          simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
    rw [hcomp] at hsw
    rw [hsw, smul_neg, smul_smul, neg_one_mul, neg_zsmul,
      mul_comm (Equiv.Perm.sign τ₂ : ℤ) (Equiv.Perm.sign τ₃ : ℤ)]
  have h2 :
      (∑ α₁ ∈ unshuffle2Finset ((r + 1) + (q + 1)) p'',
        ∑ α₂ ∈ unshuffle2Finset (r + 1) (q + 1),
          ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) •
            ∑ τ₂ ∈ unshuffle2Finset r 1, ∑ τ₃ ∈ unshuffle2Finset q 1,
              ((Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
                P.apply (Fin.cons
                  (Q.apply (fun i ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                    (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.castAdd p'' (α₂ (Fin.natAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                  (Fin.cons
                    (S.apply (fun u ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.castAdd 1 u))))))))
                      (xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                        (α₁ (Fin.castAdd p'' (α₂ (Fin.castAdd (q + 1) (τ₂ (Fin.natAdd r 0)))))))))
                    (fun k ↦ xs' (finCongr (Nat.add_assoc (r + 1) (q + 1) p'')
                      (α₁ (Fin.natAdd ((r + 1) + (q + 1)) k)))))) z) =
      ((-1 : ℤ) ^ ((r + 1) * (q + 1)) * (-1 : ℤ)) •
        ∑ β₁ ∈ unshuffle2Finset ((q + 1) + (r + 1)) p'',
          ∑ β₂ ∈ unshuffle2Finset (q + 1) (r + 1),
            ((Equiv.Perm.sign β₁ : ℤ) * (Equiv.Perm.sign β₂ : ℤ)) •
              ∑ τ₃ ∈ unshuffle2Finset q 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
                ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                  P.apply (Fin.cons
                    (S.apply (fun u ↦ xs' (finCongr (by omega : ((q + 1) + (r + 1)) + p'' =
                        (r + 1) + ((q + 1) + p''))
                        (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u))))))))
                      (xs' (finCongr (by omega : ((q + 1) + (r + 1)) + p'' = (r + 1) + ((q + 1) +
                        p''))
                        (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0)))))))))
                    (Fin.cons
                      (Q.apply (fun i ↦ xs' (finCongr (by omega : ((q + 1) + (r + 1)) + p'' =
                          (r + 1) + ((q + 1) + p''))
                          (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                        (xs' (finCongr (by omega : ((q + 1) + (r + 1)) + p'' = (r + 1) + ((q + 1) +
                          p''))
                          (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                      (fun k ↦ xs' (finCongr (by omega : ((q + 1) + (r + 1)) + p'' = (r + 1) + ((q
                        + 1) + p''))
                        (β₁ (Fin.natAdd ((q + 1) + (r + 1)) k)))))) z := by
    rw [Finset.smul_sum]
    let fc : Fin (((r + 1) + (q + 1)) + p'') ≃ Fin (((q + 1) + (r + 1)) + p'') :=
      finCongr (by omega)
    let fc0 : Fin ((r + 1) + (q + 1)) ≃ Fin ((q + 1) + (r + 1)) := finCongr (by omega)
    refine Finset.sum_nbij (fun α₁ ↦ Equiv.permCongr fc α₁)
      (fun α₁ hα₁ ↦ ?_)
      (fun α₁ _ α₁' _ h ↦ (Equiv.permCongr fc).injective h)
      (fun β₁ hβ₁ ↦ ⟨Equiv.permCongr fc.symm β₁, ?_, by ext x; simp⟩)
      (fun α₁ _ ↦ ?_)
    · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hα₁ ⊢
      have hcast : ∀ i : Fin ((q + 1) + (r + 1)),
          fc.symm (Fin.castAdd p'' i) = Fin.castAdd p'' (fc0.symm i) := fun _ ↦ Fin.ext rfl
      have hnat : ∀ j : Fin p'',
          fc.symm (Fin.natAdd ((q + 1) + (r + 1)) j) = Fin.natAdd ((r + 1) + (q + 1)) j :=
        fun _ ↦ Fin.ext (by simp [fc])
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · simp only [Equiv.permCongr_apply, hcast]
        exact hα₁.1 hij
      · simp only [Equiv.permCongr_apply, hnat]
        exact hα₁.2 hij
    · rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hβ₁ ⊢
      have hcast : ∀ i : Fin ((r + 1) + (q + 1)),
          fc (Fin.castAdd p'' i) = Fin.castAdd p'' (fc0 i) := fun _ ↦ Fin.ext rfl
      have hnat : ∀ j : Fin p'',
          fc (Fin.natAdd ((r + 1) + (q + 1)) j) = Fin.natAdd ((q + 1) + (r + 1)) j :=
        fun _ ↦ Fin.ext (by simp [fc])
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · simp only [Equiv.permCongr_apply, Equiv.symm_symm, hcast]
        exact hβ₁.1 hij
      · simp only [Equiv.permCongr_apply, Equiv.symm_symm, hnat]
        exact hβ₁.2 hij
    · rw [Equiv.Perm.sign_permCongr]
      conv_lhs => arg 2; ext α₂; rw [← smul_smul]
      rw [← Finset.smul_sum, hswap_inner, smul_smul, mul_comm (Equiv.Perm.sign α₁ : ℤ),
        ← smul_smul]
      congr 1
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
      rw [smul_smul]
      congr 1; refine Finset.sum_congr rfl fun τ₃ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      congr 2; ext m
      refine Fin.cases ?_ (fun j ↦ ?_) m
      · simp only [Fin.cons_zero]
        congr 1
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp only [Fin.cons_succ, Fin.cons_zero]
          congr 1
        · simp only [Fin.cons_succ]; congr 1; exact Fin.ext (by simp [fc])
  rw [h2, smul_smul, smul_smul]
  have hp : (-1 : ℤ) ^ (q + 1) * ((-1 : ℤ) ^ ((r + 1) * (q + 1)) * (-1 : ℤ)) =
      (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ (r + 1) := by
    rw [← pow_succ (-1 : ℤ) ((r + 1) * (q + 1)), ← pow_add, ← pow_add]
    exact negOnePow_mod_two_eq (by
      have : q + 1 + ((r + 1) * (q + 1) + 1) = q * r + (r + 1) + 2 * (q + 1) := by ring
      omega)
  rw [hp]
  congr 1
  let ys := xs ∘ finCongr (by omega : (p'' + 2 + r) + q = (p'' + 2 + q) + r)
  let ys' := ys ∘ finCongr (by omega : (q + 1) + ((r + 1) + p'') = (p'' + 2 + r) + q)
  have hR :
      (∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset q 1,
        ∑ ρ ∈ unshuffle3Finset r 1 p'',
          ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
            P.apply (Fin.cons
              (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1
                i))))))
                (ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.natAdd r 0)))))))
              (Fin.cons
                (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₂ (Fin.castAdd 1 i)))))
                  (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₂ (Fin.natAdd q 0))))))
                (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.natAdd (r + 1) k))))))) z) =
      ∑ β₁ ∈ unshuffle2Finset ((q + 1) + (r + 1)) p'',
        ∑ β₂ ∈ unshuffle2Finset (q + 1) (r + 1),
          ((Equiv.Perm.sign β₁ : ℤ) * (Equiv.Perm.sign β₂ : ℤ)) •
            ∑ τ₃ ∈ unshuffle2Finset q 1, ∑ τ₂ ∈ unshuffle2Finset r 1,
              ((Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply (Fin.cons
                  (S.apply (fun u ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                      (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1 u))))))))
                    (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                      (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r 0)))))))))
                  (Fin.cons
                    (Q.apply (fun i ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                        (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1 i))))))))
                      (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                        (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q 0)))))))))
                    (fun k ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                      (β₁ (Fin.natAdd ((q + 1) + (r + 1)) k)))))) z := by
    have hR_step1 :
        (∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''), ∑ τ₂ ∈ unshuffle2Finset q 1,
          ∑ ρ ∈ unshuffle3Finset r 1 p'',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply (Fin.cons
                (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1
                  i))))))
                  (ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.natAdd r 0)))))))
                (Fin.cons
                  (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₂ (Fin.castAdd 1 i)))))
                    (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₂ (Fin.natAdd q 0))))))
                  (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.natAdd (r + 1) k))))))) z) =
        ∑ τ₃ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₃ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (r + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  (Equiv.Perm.sign τ₂ : ℤ) •
                    P.apply (Fin.cons
                      (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂
                        (Fin.castAdd 1 i)))))))
                        (ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂ (Fin.natAdd r
                          0))))))))
                      (Fin.cons
                        (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1
                          i)))))
                          (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
                        (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.natAdd (r + 1) k)))))))
                      z := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ₃ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
      have h3 := sum_unshuffle3_eq_left r 1 p'' (fun fS wS fP ↦
        P.apply (Fin.cons
          (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (fS i))))
            (ys' (τ₁ (Fin.natAdd (q + 1) (wS 0)))))
          (Fin.cons
            (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1 i)))))
              (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
            (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (fP k)))))) z)
      have hL0 :
          (∑ ρ ∈ unshuffle3Finset r 1 p'',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ) * (Equiv.Perm.sign ρ : ℤ)) •
              P.apply (Fin.cons
                (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1
                  i))))))
                  (ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.natAdd r 0)))))))
                (Fin.cons
                  (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1 i)))))
                    (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
                  (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.natAdd (r + 1) k))))))) z) =
          ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₃ : ℤ)) •
            ∑ ρ ∈ unshuffle3Finset r 1 p'', (Equiv.Perm.sign ρ : ℤ) •
              P.apply (Fin.cons
                (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.castAdd 1
                  i))))))
                  (ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.castAdd p'' (Fin.natAdd r 0)))))))
                (Fin.cons
                  (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1 i)))))
                    (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
                  (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (ρ (Fin.natAdd (r + 1) k))))))) z := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [smul_smul]
      rw [hL0, h3]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ₂ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
      simp only [smul_smul]
      congr 1; ring
    have htmp3 :
        (∑ τ₃ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₃ : ℤ) •
          ∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (r + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  (Equiv.Perm.sign τ₂ : ℤ) •
                    P.apply (Fin.cons
                      (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂
                        (Fin.castAdd 1 i)))))))
                        (ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂ (Fin.natAdd r
                          0))))))))
                      (Fin.cons
                        (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1
                          i)))))
                          (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
                        (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.natAdd (r + 1) k))))))) z) =
        ∑ τ₃ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₃ : ℤ) •
          ∑ β₁ ∈ unshuffle2Finset ((q + 1) + (r + 1)) p'',
            ∑ β₂ ∈ unshuffle2Finset (q + 1) (r + 1),
              ((Equiv.Perm.sign β₁ : ℤ) * (Equiv.Perm.sign β₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1,
                  (Equiv.Perm.sign τ₂ : ℤ) •
                    P.apply (Fin.cons
                      (S.apply (fun u ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                          (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.castAdd 1
                            u))))))))
                        (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                          (β₁ (Fin.castAdd p'' (β₂ (Fin.natAdd (q + 1) (τ₂ (Fin.natAdd r
                            0)))))))))
                      (Fin.cons
                        (Q.apply (fun i ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                            (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.castAdd 1
                              i))))))))
                          (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                            (β₁ (Fin.castAdd p'' (β₂ (Fin.castAdd (r + 1) (τ₃ (Fin.natAdd q
                              0)))))))))
                        (fun k ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                          (β₁ (Fin.natAdd ((q + 1) + (r + 1)) k)))))) z := by
      refine Finset.sum_congr rfl fun τ₃ _ ↦ ?_
      congr 1
      let G₂ := fun (fQ : Fin (q + 1) → Fin ((q + 1) + (r + 1) + p''))
          (fS : Fin (r + 1) → Fin ((q + 1) + (r + 1) + p''))
          (fP : Fin p'' → Fin ((q + 1) + (r + 1) + p'')) ↦
        ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
          P.apply (Fin.cons
            (S.apply (fun u ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                (fS (τ₂ (Fin.castAdd 1 u)))))
              (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'') (fS (τ₂ (Fin.natAdd r 0))))))
            (Fin.cons
              (Q.apply (fun i ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'')
                  (fQ (τ₃ (Fin.castAdd 1 i)))))
                (ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'') (fQ (τ₃ (Fin.natAdd q 0))))))
              (fun k ↦ ys' (finCongr (Nat.add_assoc (q + 1) (r + 1) p'') (fP k))))) z
      have hL0 :
          (∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''),
            ∑ σ₂ ∈ unshuffle2Finset (r + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
                ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                  P.apply (Fin.cons
                    (S.apply (fun i ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂
                      (Fin.castAdd 1 i)))))))
                      (ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd p'' (τ₂ (Fin.natAdd r 0))))))))
                    (Fin.cons
                      (Q.apply (fun i ↦ ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.castAdd 1
                        i)))))
                        (ys' (τ₁ (Fin.castAdd ((r + 1) + p'') (τ₃ (Fin.natAdd q 0))))))
                      (fun k ↦ ys' (τ₁ (Fin.natAdd (q + 1) (σ₂ (Fin.natAdd (r + 1) k))))))) z) =
          ∑ τ₁ ∈ unshuffle2Finset (q + 1) ((r + 1) + p''),
            ∑ τ₂' ∈ unshuffle2Finset (r + 1) p'',
              ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂' : ℤ)) •
                G₂
                  (fun i ↦ finCongr (Nat.add_assoc (q + 1) (r + 1) p'').symm
                    (τ₁ (Fin.castAdd ((r + 1) + p'') i)))
                  (fun j ↦ finCongr (Nat.add_assoc (q + 1) (r + 1) p'').symm
                    (τ₁ (Fin.natAdd (q + 1) (τ₂' (Fin.castAdd p'' j)))))
                  (fun k ↦ finCongr (Nat.add_assoc (q + 1) (r + 1) p'').symm
                    (τ₁ (Fin.natAdd (q + 1) (τ₂' (Fin.natAdd (r + 1) k))))) := by
        refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
        congr 1
      exact hL0.trans
        ((sum_unshuffle3_eq_right (q + 1) (r + 1) p'' G₂).symm.trans
          (sum_unshuffle3_eq_left (q + 1) (r + 1) p'' G₂))
    rw [hR_step1, htmp3]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun τ₃ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [hR]
  refine Finset.sum_congr rfl fun β₁ _ ↦ Finset.sum_congr rfl fun β₂ _ ↦ ?_
  congr 1

private lemma mnCircle1_zero_cochain {p q : ℕ} (Q : PreLieCochain R g g q) :
    mnCircle1 (0 : PreLieCochain R g g p) Q = 0 := by
  cases p with
  | zero => exact mnCircle1_zero_left 0 Q
  | succ p' =>
    ext xs z
    simp [mnCircle1_succ_apply]

private lemma mnCircle_zero_left_assoc {q r : ℕ} (P : PreLieCochain R g g 0)
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r) :
    mnCircle (mnCircle P Q) S =
      (mnCircle P (mnCircle Q S)).domCongr (Nat.add_assoc 0 q r).symm := by
  have h := mnCircle_assoc_expand P Q S
  rw [mnCircle1_zero_left, mnCircle1_zero_cochain, mnCircle1_zero_left, mnCircle1_zero_left,
    mnCircle2_zero_left, mnCircle1_mnCircle2_zero_left] at h
  have h0 : (0 : PreLieCochain R g g (0 + (q + r))).domCongr (Nat.add_assoc 0 q r).symm = 0 := by
    ext; simp
  rw [h0] at h
  simp only [zero_mul, pow_zero, one_zsmul, smul_zero, sub_self, add_zero, zero_add] at h
  exact sub_eq_zero.mp h

/-- **Koszul graded right-symmetry** of the Matsushima--Nijenhuis circle product:
`(P ∘ Q) ∘ S - P ∘ (Q ∘ S) = (-1)^(q * r) • ((P ∘ S) ∘ Q - P ∘ (S ∘ Q))`. -/
theorem mnCircle_gradedRightSymm {p q r : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r) :
    mnCircle (mnCircle P Q) S - (mnCircle P (mnCircle Q S)).domCongr (Nat.add_assoc p q r).symm =
      (-1 : ℤ) ^ (q * r) •
        ((mnCircle (mnCircle P S) Q).domCongr (by omega) -
          (mnCircle P (mnCircle S Q)).domCongr (by omega)) := by
  ext xs z
  cases p with
  | zero =>
    have hL := mnCircle_zero_left_assoc P Q S
    have hR := mnCircle_zero_left_assoc P S Q
    have hR' :
        (mnCircle (mnCircle P S) Q).domCongr (by omega : (0 + r) + q = (0 + q) + r) =
          (mnCircle P (mnCircle S Q)).domCongr (by omega : 0 + (r + q) = (0 + q) + r) := by
      rw [hR, PreLieCochain.domCongr_trans]
    rw [hL, hR', sub_self, sub_self, smul_zero]
  | succ p' =>
    cases p' with
    | zero =>
      have hL :
          (mnCircle (mnCircle P Q) S -
            (mnCircle P (mnCircle Q S)).domCongr (Nat.add_assoc (0 + 1) q r).symm).apply xs z =
          (-1 : ℤ) ^ ((0 + 1) * q) • crossTermEval P Q S xs z +
          (-1 : ℤ) ^ (((0 + 1) + q) * r) •
            crossTermEval P S Q
              (xs ∘ finCongr (by omega : (0 + 1 + r) + q = (0 + 1 + q) + r)) z := by
        rw [mnCircle_assoc_expand]
        simp only [PreLieCochain.add_apply, PreLieCochain.sub_apply,
          mnCircle1_mnCircle1_succ_apply, mnCircle1_mnCircle2_succ_apply,
          mnCircle2_mnCircle1_crossTerm_apply]
        abel
      let ys := xs ∘ finCongr (by omega : (0 + 1 + r) + q = (0 + 1 + q) + r)
      have hR :
          ((-1 : ℤ) ^ (q * r) •
            ((mnCircle (mnCircle P S) Q).domCongr (by omega) -
              (mnCircle P (mnCircle S Q)).domCongr (by omega))).apply xs z =
          (-1 : ℤ) ^ (q * r) •
            (mnCircle (mnCircle P S) Q -
              (mnCircle P (mnCircle S Q)).domCongr
                (Nat.add_assoc (0 + 1) r q).symm).apply ys z := by
        simp only [PreLieCochain.zsmul_apply, PreLieCochain.domCongr_apply,
          PreLieCochain.sub_apply, ys]
        rfl
      have hR2 :
          (mnCircle (mnCircle P S) Q -
            (mnCircle P (mnCircle S Q)).domCongr
              (Nat.add_assoc (0 + 1) r q).symm).apply ys z =
          (-1 : ℤ) ^ ((0 + 1) * r) • crossTermEval P S Q ys z +
          (-1 : ℤ) ^ (((0 + 1) + r) * q) •
            crossTermEval P Q S
              (ys ∘ finCongr (by omega : (0 + 1 + q) + r = (0 + 1 + r) + q)) z := by
        rw [mnCircle_assoc_expand]
        simp only [PreLieCochain.add_apply, PreLieCochain.sub_apply,
          mnCircle1_mnCircle1_succ_apply, mnCircle1_mnCircle2_succ_apply,
          mnCircle2_mnCircle1_crossTerm_apply]
        abel
      have hys : ys ∘ finCongr (by omega : (0 + 1 + q) + r = (0 + 1 + r) + q) = xs := by
        ext k; simp [ys]
      rw [hL, hR, hR2, hys, smul_add, smul_smul, smul_smul]
      have hp1 : (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ ((0 + 1) * r) =
          (-1 : ℤ) ^ (((0 + 1) + q) * r) := by
        rw [← pow_add]; congr 1; ring
      have hp2 : (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ (((0 + 1) + r) * q) =
          (-1 : ℤ) ^ ((0 + 1) * q) := by
        rw [← pow_add]
        exact negOnePow_mod_two_eq (by
          have : q * r + ((0 + 1) + r) * q = (0 + 1) * q + 2 * (q * r) := by ring
          omega)
      rw [hp1, hp2]; abel
    | succ p'' =>
      have hL :
          (mnCircle (mnCircle P Q) S -
            (mnCircle P (mnCircle Q S)).domCongr
              (Nat.add_assoc (p'' + 2) q r).symm).apply xs z =
          (-1 : ℤ) ^ ((p'' + 2) * q) • crossTermEval P Q S xs z +
          (-1 : ℤ) ^ (((p'' + 2) + q) * r) •
            crossTermEval P S Q
              (xs ∘ finCongr (by omega : (p'' + 2 + r) + q = (p'' + 2 + q) + r)) z +
          alt2TermEval P Q S xs z := by
        rw [mnCircle_assoc_expand]
        simp only [PreLieCochain.add_apply, PreLieCochain.sub_apply,
          mnCircle1_mnCircle1_succ_apply, mnCircle1_mnCircle2_succ_apply,
          mnCircle2_mnCircle1_crossTerm_apply]
        abel
      let ys := xs ∘ finCongr (by omega : (p'' + 2 + r) + q = (p'' + 2 + q) + r)
      have hR :
          ((-1 : ℤ) ^ (q * r) •
            ((mnCircle (mnCircle P S) Q).domCongr (by omega) -
              (mnCircle P (mnCircle S Q)).domCongr (by omega))).apply xs z =
          (-1 : ℤ) ^ (q * r) •
            (mnCircle (mnCircle P S) Q -
              (mnCircle P (mnCircle S Q)).domCongr
                (Nat.add_assoc (p'' + 2) r q).symm).apply ys z := by
        simp only [PreLieCochain.zsmul_apply, PreLieCochain.domCongr_apply,
          PreLieCochain.sub_apply, ys]
        rfl
      have hR2 :
          (mnCircle (mnCircle P S) Q -
            (mnCircle P (mnCircle S Q)).domCongr
              (Nat.add_assoc (p'' + 2) r q).symm).apply ys z =
          (-1 : ℤ) ^ ((p'' + 2) * r) • crossTermEval P S Q ys z +
          (-1 : ℤ) ^ (((p'' + 2) + r) * q) •
            crossTermEval P Q S
              (ys ∘ finCongr (by omega : (p'' + 2 + q) + r = (p'' + 2 + r) + q)) z +
          alt2TermEval P S Q ys z := by
        rw [mnCircle_assoc_expand]
        simp only [PreLieCochain.add_apply, PreLieCochain.sub_apply,
          mnCircle1_mnCircle1_succ_apply, mnCircle1_mnCircle2_succ_apply,
          mnCircle2_mnCircle1_crossTerm_apply]
        abel
      have hys : ys ∘ finCongr (by omega : (p'' + 2 + q) + r = (p'' + 2 + r) + q) = xs := by
        ext k; simp [ys]
      rw [hL, hR, hR2, hys, smul_add, smul_add, smul_smul, smul_smul]
      have hp1 : (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ ((p'' + 2) * r) =
          (-1 : ℤ) ^ (((p'' + 2) + q) * r) := by
        rw [← pow_add]; congr 1; ring
      have hp2 : (-1 : ℤ) ^ (q * r) * (-1 : ℤ) ^ (((p'' + 2) + r) * q) =
          (-1 : ℤ) ^ ((p'' + 2) * q) := by
        rw [← pow_add]
        exact negOnePow_mod_two_eq (by
          have : q * r + ((p'' + 2) + r) * q = (p'' + 2) * q + 2 * (q * r) := by ring
          omega)
      rw [hp1, hp2, ← alt2TermEval_swap P Q S xs z]
      abel

end CircleRightSymm

end PreLie
