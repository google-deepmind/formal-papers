module

public import PaperLib.Algebra.NonAssociative.PreLie.UnshuffleSplit
import Mathlib.Algebra.BigOperators.Module

/-!
# Nested Matsushima--Nijenhuis Partial Compositions

This module establishes associativity of the second partial composition `mnCircle2`, biadditivity
and `ℤ`-bilinearity of `mnCircle1` and `mnCircle2`, the three-part associator expansion of
`mnCircle`, and the mixed nested composition expansions `mnCircle1 (mnCircle2 P Q) S` and
`mnCircle2 (mnCircle1 P Q) S`.

## Main declarations

- `PreLie.mnCircle2_assoc`: associativity of `mnCircle2`.
- `PreLie.mnCircle1_add_left`, `PreLie.mnCircle1_add_right`, `PreLie.mnCircle1_zsmul_left`,
  `PreLie.mnCircle1_zsmul_right`: biadditivity and `ℤ`-bilinearity of `mnCircle1`.
- `PreLie.mnCircle2_add_left`, `PreLie.mnCircle2_add_right`, `PreLie.mnCircle2_zsmul_left`,
  `PreLie.mnCircle2_zsmul_right`: biadditivity and `ℤ`-bilinearity of `mnCircle2`.
- `PreLie.mnCircle_assoc_expand`: decomposition of the `mnCircle` associator into three
  `mnCircle1`/`mnCircle2` components.
- `PreLie.mnCircle1_mnCircle2_zero_left`, `PreLie.mnCircle1_mnCircle2_succ_apply`,
  `PreLie.mnCircle2_mnCircle1_crossTerm_apply`: mixed nested composition expansions.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PreLie

section CircleNested

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

private lemma domCongr_zsmul {p q : ℕ} (h : p = q) (k : ℤ) (P : PreLieCochain R g g p) :
    (k • P).domCongr h = k • P.domCongr h := by
  subst h; rfl

private lemma domCongr_add {p q : ℕ} (h : p = q) (P Q : PreLieCochain R g g p) :
    (P + Q).domCongr h = P.domCongr h + Q.domCongr h := by
  subst h; rfl

private lemma mem_unshuffle2Finset_permCongr (a₁ b₁ a₂ b₂ : ℕ) (ha : a₁ = a₂) (hb : b₁ = b₂)
    {τ : Equiv.Perm (Fin (a₁ + b₁))} (hτ : τ ∈ unshuffle2Finset a₁ b₁) :
    Equiv.permCongr (finCongr (by omega : a₁ + b₁ = a₂ + b₂)) τ ∈ unshuffle2Finset a₂ b₂ := by
  subst ha; subst hb
  convert hτ using 1
  ext; simp

/-- Associativity of the second partial Matsushima--Nijenhuis composition `mnCircle2`. -/
theorem mnCircle2_assoc {p q r : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r) :
    mnCircle2 (mnCircle2 P Q) S =
      (mnCircle2 P (mnCircle2 Q S)).domCongr (Nat.add_assoc p q r).symm := by
  ext xs z
  simp only [mnCircle2_apply, PreLieCochain.domCongr_apply]
  simp only [Finset.smul_sum, smul_smul, Units.smul_def]
  rw [← sum_unshuffle3_eq_left p q r (fun fP fQ fS ↦
      P.apply (fun i ↦ xs (fP i)) (Q.apply (fun j ↦ xs (fQ j)) (S.apply (fun k ↦ xs (fS k)) z))),
    sum_unshuffle3_eq_right p q r (fun fP fQ fS ↦
      P.apply (fun i ↦ xs (fP i)) (Q.apply (fun j ↦ xs (fQ j)) (S.apply (fun k ↦ xs (fS k)) z)))]
  dsimp only
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  let L : g →ₗ[R] g :=
    { toFun := P.apply (fun i ↦ xs (finCongr (Nat.add_assoc p q r).symm
        (τ₁ (Fin.castAdd (q + r) i))))
      map_add' := fun a b ↦ PreLieCochain.apply_add_right P _ a b
      map_smul' := fun c a ↦ PreLieCochain.apply_smul_right P _ c a }
  change _ = (Equiv.Perm.sign τ₁ : ℤ) • L _
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R (Equiv.Perm.sign τ₂ : ℤ), map_smul,
    Int.cast_smul_eq_zsmul R (Equiv.Perm.sign τ₂ : ℤ), smul_smul]
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
  congr 2

/-- Left additivity of `mnCircle1`. -/
theorem mnCircle1_add_left {p q : ℕ} (P₁ P₂ : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle1 (P₁ + P₂) Q = mnCircle1 P₁ Q + mnCircle1 P₂ Q := by
  cases p with
  | zero => simp
  | succ p' =>
    ext xs z
    simp only [mnCircle1_succ_apply, PreLieCochain.add_apply, smul_add, Finset.sum_add_distrib]

/-- Right additivity of `mnCircle1`. -/
theorem mnCircle1_add_right {p q : ℕ} (P : PreLieCochain R g g p) (Q₁ Q₂ : PreLieCochain R g g q) :
    mnCircle1 P (Q₁ + Q₂) = mnCircle1 P Q₁ + mnCircle1 P Q₂ := by
  cases p with
  | zero => simp
  | succ p' =>
    ext xs z
    simp only [mnCircle1_succ_apply, PreLieCochain.add_apply, P.apply_cons_add, smul_add,
      Finset.sum_add_distrib]

/-- Left `ℤ`-linearity of `mnCircle1`. -/
theorem mnCircle1_zsmul_left {p q : ℕ} (k : ℤ) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle1 (k • P) Q = k • mnCircle1 P Q := by
  cases p with
  | zero => simp
  | succ p' =>
    ext xs z
    simp only [mnCircle1_succ_apply, PreLieCochain.zsmul_apply, smul_comm _ k, Finset.smul_sum]

/-- Right `ℤ`-linearity of `mnCircle1`. -/
theorem mnCircle1_zsmul_right {p q : ℕ} (k : ℤ) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle1 P (k • Q) = k • mnCircle1 P Q := by
  cases p with
  | zero => simp
  | succ p' =>
    ext xs z
    simp only [mnCircle1_succ_apply, PreLieCochain.zsmul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul R k, P.apply_cons_smul, Int.cast_smul_eq_zsmul R k,
      smul_comm _ k]

/-- Left additivity of `mnCircle2`. -/
theorem mnCircle2_add_left {p q : ℕ} (P₁ P₂ : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle2 (P₁ + P₂) Q = mnCircle2 P₁ Q + mnCircle2 P₂ Q := by
  ext xs z; simp [mnCircle2_apply, smul_add, Finset.sum_add_distrib]

/-- Right additivity of `mnCircle2`. -/
theorem mnCircle2_add_right {p q : ℕ} (P : PreLieCochain R g g p) (Q₁ Q₂ : PreLieCochain R g g q) :
    mnCircle2 P (Q₁ + Q₂) = mnCircle2 P Q₁ + mnCircle2 P Q₂ := by
  ext xs z; simp [mnCircle2_apply, smul_add, Finset.sum_add_distrib]

/-- Left `ℤ`-linearity of `mnCircle2`. -/
theorem mnCircle2_zsmul_left {p q : ℕ} (k : ℤ) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle2 (k • P) Q = k • mnCircle2 P Q := by
  ext xs z; simp [mnCircle2_apply, smul_comm _ k, Finset.smul_sum]

/-- Right `ℤ`-linearity of `mnCircle2`. -/
theorem mnCircle2_zsmul_right {p q : ℕ} (k : ℤ) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle2 P (k • Q) = k • mnCircle2 P Q := by
  ext xs z
  simp only [mnCircle2_apply, PreLieCochain.zsmul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R k, PreLieCochain.apply_smul_right, Int.cast_smul_eq_zsmul R k,
    smul_comm _ k]

/-- Three-component associator expansion of `mnCircle` in terms of `mnCircle1` and
`mnCircle2`. -/
theorem mnCircle_assoc_expand {p q r : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r) :
    mnCircle (mnCircle P Q) S - (mnCircle P (mnCircle Q S)).domCongr (Nat.add_assoc p q r).symm =
      (mnCircle1 (mnCircle1 P Q) S -
        (mnCircle1 P (mnCircle1 Q S)).domCongr (Nat.add_assoc p q r).symm) +
      ((-1 : ℤ) ^ (p * q) • mnCircle1 (mnCircle2 P Q) S -
        (-1 : ℤ) ^ (p * (q + r)) •
          (mnCircle2 P (mnCircle1 Q S)).domCongr (Nat.add_assoc p q r).symm) +
      ((-1 : ℤ) ^ ((p + q) * r) • mnCircle2 (mnCircle1 P Q) S -
        (-1 : ℤ) ^ (q * r) •
          (mnCircle1 P (mnCircle2 Q S)).domCongr (Nat.add_assoc p q r).symm) := by
  ext xs z
  simp only [mnCircle_def, mnCircle1_add_left, mnCircle1_zsmul_left, mnCircle2_add_left,
    mnCircle2_zsmul_left, mnCircle1_add_right, mnCircle1_zsmul_right, mnCircle2_add_right,
    mnCircle2_zsmul_right, domCongr_add, domCongr_zsmul, mnCircle2_assoc P Q S,
    PreLieCochain.add_apply, PreLieCochain.sub_apply, PreLieCochain.zsmul_apply, smul_add]
  simp_rw [← mul_smul, ← pow_add]
  have hs : (-1 : ℤ) ^ ((p + q) * r + p * q) = (-1 : ℤ) ^ (p * (q + r) + q * r) := by
    congr 1; ring
  rw [hs]; abel

/-- Mixed nested composition identity when `P` has degree `0`. -/
theorem mnCircle1_mnCircle2_zero_left {q r : ℕ} (P : PreLieCochain R g g 0)
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r) :
    mnCircle1 (mnCircle2 P Q) S =
      (mnCircle2 P (mnCircle1 Q S)).domCongr (Nat.add_assoc 0 q r).symm := by
  cases q with
  | zero =>
    simp [mnCircle1_zero_left, mnCircle2_zero_right]
  | succ q' =>
    ext xs z
    simp only [PreLieCochain.domCongr_apply, mnCircle2_apply, unshuffle2Finset_zero_left,
      Finset.sum_singleton, Equiv.Perm.sign_one, one_smul]
    rw [mnCircle1_succ_apply (p' := 0 + q'), mnCircle1_succ_apply (p' := q')]
    dsimp only [Function.comp_apply]
    let L : g →ₗ[R] g :=
      { toFun := P.apply (fun i ↦ xs (finCongr (Nat.add_assoc 0 (q' + 1) r).symm
          ((1 : Equiv.Perm (Fin (0 + (q' + 1 + r)))) (Fin.castAdd (q' + 1 + r) i))))
        map_add' := fun a b ↦ PreLieCochain.apply_add_right P _ a b
        map_smul' := fun c a ↦ PreLieCochain.apply_smul_right P _ c a }
    change _ = L _
    rw [map_sum]
    let e0 : Fin ((r + 1) + (0 + q')) ≃ Fin ((r + 1) + q') := finCongr (by omega)
    refine Finset.sum_nbij (fun σ ↦ Equiv.permCongr e0 σ)
      (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ (Equiv.permCongr e0).injective h)
      (fun σ' hσ' ↦ ⟨(Equiv.permCongr e0).symm σ', ?_, Equiv.apply_symm_apply _ _⟩)
      (fun σ _ ↦ ?_)
    · rw [mem_unshuffle3Finset_iff, isUnshuffle3_def] at hσ ⊢
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · have h := hσ.1 hij
        simp only [Fin.lt_def, e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast] at h ⊢
        exact h
      · have h := hσ.2.1 hij
        simp only [Fin.lt_def, e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast] at h ⊢
        exact h
      · have h := hσ.2.2 (show (finCongr (Nat.zero_add q').symm i) <
          finCongr (Nat.zero_add q').symm j from hij)
        simp only [Fin.lt_def, e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast] at h ⊢
        exact h
    · rw [Finset.mem_coe, mem_unshuffle3Finset_iff, isUnshuffle3_def] at hσ' ⊢
      refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · have h := hσ'.1 hij
        simp only [Fin.lt_def] at h ⊢
        exact h
      · have h := hσ'.2.1 hij
        simp only [Fin.lt_def] at h ⊢
        exact h
      · have h := hσ'.2.2 (show (finCongr (Nat.zero_add q') i) <
          finCongr (Nat.zero_add q') j from hij)
        simp only [Fin.lt_def] at h ⊢
        exact h
    · rw [Equiv.Perm.sign_permCongr, Units.smul_def, Units.smul_def, map_zsmul]
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      simp only [mnCircle2_apply, unshuffle2Finset_zero_left, Finset.sum_singleton,
        Equiv.Perm.sign_one, one_smul]
      congr 2
      · refine funext fun i ↦ Fin.elim0 i
      · refine funext fun m ↦ ?_
        simp only [Equiv.Perm.one_apply]
        refine Fin.cases ?_ (fun k ↦ ?_) m
        · have h0 : Fin.natAdd 0 (0 : Fin (q' + 1)) =
              (0 : Fin ((0 + q') + 1)) := Fin.ext rfl
          simp only [h0, Fin.cons_zero]
          congr 1
          · refine funext fun i ↦ congrArg xs (Fin.ext ?_)
            simp only [e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Nat.zero_add]
            exact congrArg (fun idx ↦ (σ idx).val) (Fin.ext (by simp))
          · exact congrArg xs (Fin.ext (by
              simp only [e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
                Nat.zero_add]
              exact congrArg (fun idx ↦ (σ idx).val) (Fin.ext (by simp))))
        · have hs : Fin.natAdd 0 k.succ =
              (Fin.natAdd 0 k).succ := Fin.ext (by simp)
          simp only [hs, Fin.cons_succ]
          exact congrArg xs (Fin.ext (by
            simp only [e0, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
              Nat.zero_add]
            exact congrArg (fun idx ↦ (σ idx).val) (Fin.ext (by simp))))

/-- Cross-term evaluation in mixed `mnCircle1`/`mnCircle2` nested compositions. -/
noncomputable def crossTermEval {p' q r : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p' + 1 + q) + r) → g) (z : g) : g :=
  let xs' := xs ∘ finCongr (by omega : (r + 1) + (p' + q) = (p' + 1 + q) + r)
  ∑ τ₁ ∈ unshuffle2Finset (r + 1) (p' + q), ∑ τ₂ ∈ unshuffle2Finset r 1,
    ∑ σ₂ ∈ unshuffle2Finset p' q,
      ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
        P.apply
          (Fin.cons
            (S.apply (fun i ↦ xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 i)))))
              (xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
            (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.castAdd q i))))))
          (Q.apply (fun j ↦ xs' (τ₁ (Fin.natAdd (r + 1) (σ₂ (Fin.natAdd p' j))))) z)

/-- Expansion of `mnCircle1 (mnCircle2 P Q) S` into `mnCircle2 P (mnCircle1 Q S)` plus
the cross term `crossTermEval P Q S`. -/
theorem mnCircle1_mnCircle2_succ_apply {p' q r : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p' + 1 + q) + r) → g) (z : g) :
    ((-1 : ℤ) ^ ((p' + 1) * q) • mnCircle1 (mnCircle2 P Q) S).apply xs z =
      ((-1 : ℤ) ^ ((p' + 1) * (q + r)) •
        (mnCircle2 P (mnCircle1 Q S)).domCongr (Nat.add_assoc (p' + 1) q r).symm).apply xs z +
      (-1 : ℤ) ^ ((p' + 1) * q) • crossTermEval P Q S xs z := by
  have hdom :
      mnCircle1 ((mnCircle2 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)) S =
      (mnCircle1 (mnCircle2 P Q) S).domCongr
        (by omega : (p' + 1 + q) + r = ((p' + q) + 1) + r) := by
    have hgen : ∀ (d : ℕ) (hd : d = (p' + q) + 1) (M : PreLieCochain R g g d),
        mnCircle1 (M.domCongr hd) S =
          (mnCircle1 M S).domCongr (by omega : d + r = ((p' + q) + 1) + r) := by
      intro d hd M
      subst hd
      ext ys w
      simp only [PreLieCochain.domCongr_rfl]
    exact hgen (p' + 1 + q) (by omega) (mnCircle2 P Q)
  have h1 : (mnCircle1 (mnCircle2 P Q) S).apply xs z =
      (mnCircle1 ((mnCircle2 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)) S).apply
        (xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) z := by
    rw [hdom, PreLieCochain.domCongr_apply]; congr 1
  rw [PreLieCochain.zsmul_apply, h1, mnCircle1_succ_apply]
  let xs' := xs ∘ finCongr (by omega : (r + 1) + (p' + q) = (p' + 1 + q) + r)
  let xs'' := (xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
    finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)
  have hrew :
      (∑ σ₁ ∈ unshuffle3Finset r 1 (p' + q),
        (Equiv.Perm.sign σ₁ : ℤ) •
          ((mnCircle2 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)).apply
            (Fin.cons
              (S.apply (fun u ↦ xs'' (σ₁ (Fin.castAdd (p' + q) (Fin.castAdd 1 u))))
                (xs'' (σ₁ (Fin.castAdd (p' + q) (Fin.natAdd r 0)))))
              (fun m ↦ xs'' (σ₁ (Fin.natAdd (r + 1) m)))) z) =
      ∑ τ₁ ∈ unshuffle2Finset (r + 1) (p' + q), ∑ τ₂ ∈ unshuffle2Finset r 1,
        ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
          ∑ σ₂ ∈ unshuffle2Finset (p' + 1) q,
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (fun i ↦ (Fin.cons
                  (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 u)))))
                    (xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
                  (fun m ↦ xs' (τ₁ (Fin.natAdd (r + 1) m))) : Fin ((p' + q) + 1) → g)
                  (finCongr (Nat.add_comm 1 (p' + q))
                    (finCongr (by omega : p' + 1 + q = 1 + (p' + q))
                      (σ₂ (Fin.castAdd q i)))))
                (Q.apply
                  (fun j ↦ (Fin.cons
                    (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 u)))))
                      (xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
                    (fun m ↦ xs' (τ₁ (Fin.natAdd (r + 1) m))) : Fin ((p' + q) + 1) → g)
                    (finCongr (Nat.add_comm 1 (p' + q))
                      (finCongr (by omega : p' + 1 + q = 1 + (p' + q))
                        (σ₂ (Fin.natAdd (p' + 1) j)))))
                  z) := by
    dsimp only [xs', xs'']
    rw [sum_unshuffle3_eq_left r 1 (p' + q) (fun fA fB fC ↦
      ((mnCircle2 P Q).domCongr (by omega : p' + 1 + q = (p' + q) + 1)).apply
        (Fin.cons
          (S.apply (fun u ↦ ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
              finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fA u))
            (((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
              finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fB 0)))
          (fun m ↦ ((xs ∘ finCongr (by omega : ((p' + q) + 1) + r = (p' + 1 + q) + r)) ∘
              finCongr (by omega : (r + 1) + (p' + q) = ((p' + q) + 1) + r)) (fC m)))
        z)]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    simp only [PreLieCochain.domCongr_apply, mnCircle2_apply, Finset.smul_sum, smul_smul,
      Units.smul_def]
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    congr 2
  dsimp only [xs''] at hrew
  dsimp only at hrew ⊢
  simp only [Units.smul_def]
  rw [hrew]
  have hinner (τ₁ : Equiv.Perm (Fin ((r + 1) + (p' + q)))) (τ₂ : Equiv.Perm (Fin (r + 1))) :=
    sum_unshuffle2_cons_split (p' + 1) q (p' + q) (by omega)
      (fun fP fQ ↦
        P.apply
          (fun i ↦ (Fin.cons
            (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 u)))))
              (xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
            (fun m ↦ xs' (τ₁ (Fin.natAdd (r + 1) m))) : Fin ((p' + q) + 1) → g)
            (finCongr (Nat.add_comm 1 (p' + q)) (fP i)))
          (Q.apply
            (fun j ↦ (Fin.cons
              (S.apply (fun u ↦ xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.castAdd 1 u)))))
                (xs' (τ₁ (Fin.castAdd (p' + q) (τ₂ (Fin.natAdd r 0))))))
              (fun m ↦ xs' (τ₁ (Fin.natAdd (r + 1) m))) : Fin ((p' + q) + 1) → g)
              (finCongr (Nat.add_comm 1 (p' + q)) (fQ j)))
            z))
  conv_lhs =>
    arg 2; arg 2; ext τ₁; arg 2; ext τ₂; arg 2
    rw [hinner τ₁ τ₂]
  conv_lhs =>
    simp only [smul_add, Finset.sum_add_distrib]
    rw [add_comm]
  congr 1
  · cases q with
    | zero =>
      simp only [mnCircle1_zero_left, mnCircle2_zero_right, PreLieCochain.domCongr_apply,
        PreLieCochain.zero_apply, PreLieCochain.zsmul_apply, smul_zero, Finset.sum_const_zero]
    | succ q' =>
      dsimp only [crossTermEval]
      simp only [PreLieCochain.zsmul_apply, PreLieCochain.domCongr_apply, mnCircle2_apply,
        mnCircle1_succ_apply, Finset.smul_sum, smul_smul, Units.smul_def]
      let xsQ : Fin (((r + 1) + (p' + 1)) + q') → g := xs' ∘ finCongr (by omega)
      have hswap (τ₂ : Equiv.Perm (Fin (r + 1))) := sum_unshuffle3_eq_left (r + 1) (p' + 1) q'
        (fun fAW fC fB ↦
          P.apply (fun i ↦ xsQ (fC i))
            (Q.apply (Fin.cons
              (S.apply (fun u ↦ xsQ (fAW (τ₂ (Fin.castAdd 1 u))))
                (xsQ (fAW (τ₂ (Fin.natAdd r 0)))))
              (fun j ↦ xsQ (fB j))) z))
      have hswap2 (τ₂ : Equiv.Perm (Fin (r + 1))) := sum_unshuffle3_eq_right (r + 1) (p' + 1) q'
        (fun fAW fC fB ↦
          P.apply (fun i ↦ xsQ (fC i))
            (Q.apply (Fin.cons
              (S.apply (fun u ↦ xsQ (fAW (τ₂ (Fin.castAdd 1 u))))
                (xsQ (fAW (τ₂ (Fin.natAdd r 0)))))
              (fun j ↦ xsQ (fB j))) z))
      have hmid :
          (∑ τ₁ ∈ unshuffle2Finset (r + 1) (p' + (q' + 1)), ∑ τ₂ ∈ unshuffle2Finset r 1,
            ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
              (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (-1 : ℤ) ^ (p' + 1))) •
              ∑ σ₂' ∈ unshuffle2Finset (p' + 1) q',
                (Equiv.Perm.sign σ₂' : ℤ) •
                  P.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                      (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                        (σ₂' (Fin.castAdd q' i))))))
                    (Q.apply (Fin.cons
                      (S.apply (fun u ↦
                          xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.castAdd 1 u)))))
                        (xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.natAdd r 0))))))
                      (fun j ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                        (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                          (σ₂' (Fin.natAdd (p' + 1) j)))))))
                      z)) =
          ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * (-1 : ℤ) ^ (p' + 1)) •
            ∑ τ₁ ∈ unshuffle2Finset ((r + 1) + (p' + 1)) q',
              ∑ σ₂' ∈ unshuffle2Finset (r + 1) (p' + 1),
                ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂' : ℤ)) •
                  ∑ τ₂ ∈ unshuffle2Finset r 1,
                    (Equiv.Perm.sign τ₂ : ℤ) •
                      P.apply (fun i ↦ xsQ (τ₁ (Fin.castAdd q' (σ₂' (Fin.natAdd (r + 1) i)))))
                        (Q.apply (Fin.cons
                          (S.apply (fun u ↦ xsQ (τ₁ (Fin.castAdd q'
                              (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.castAdd 1 u)))))))
                            (xsQ (τ₁ (Fin.castAdd q'
                              (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.natAdd r 0))))))))
                          (fun j ↦ xsQ (τ₁ (Fin.natAdd ((r + 1) + (p' + 1)) j)))) z) := by
        have hL :
            (∑ τ₁ ∈ unshuffle2Finset (r + 1) (p' + (q' + 1)), ∑ τ₂ ∈ unshuffle2Finset r 1,
              ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
                (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (-1 : ℤ) ^ (p' + 1))) •
                ∑ σ₂' ∈ unshuffle2Finset (p' + 1) q',
                  (Equiv.Perm.sign σ₂' : ℤ) •
                    P.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                        (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                          (σ₂' (Fin.castAdd q' i))))))
                      (Q.apply (Fin.cons
                        (S.apply (fun u ↦
                            xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.castAdd 1 u)))))
                          (xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.natAdd r 0))))))
                        (fun j ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                          (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                            (σ₂' (Fin.natAdd (p' + 1) j)))))))
                        z)) =
            ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * (-1 : ℤ) ^ (p' + 1)) •
              ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((p' + 1) + q'),
                  ∑ σ₂' ∈ unshuffle2Finset (p' + 1) q',
                    ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂' : ℤ)) •
                      P.apply (fun i ↦ xsQ (finCongr (by omega)
                          (τ₁ (Fin.natAdd (r + 1) (σ₂' (Fin.castAdd q' i))))))
                        (Q.apply (Fin.cons
                          (S.apply (fun u ↦
                              xsQ (finCongr (by omega)
                                (τ₁ (Fin.castAdd ((p' + 1) + q') (τ₂ (Fin.castAdd 1 u))))))
                            (xsQ (finCongr (by omega)
                              (τ₁ (Fin.castAdd ((p' + 1) + q') (τ₂ (Fin.natAdd r 0)))))))
                          (fun j ↦ xsQ (finCongr (by omega)
                            (τ₁ (Fin.natAdd (r + 1) (σ₂' (Fin.natAdd (p' + 1) j)))))))
                          z) := by
          have hreidx_L :
              (∑ τ₁ ∈ unshuffle2Finset (r + 1) (p' + (q' + 1)), ∑ τ₂ ∈ unshuffle2Finset r 1,
                ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
                  (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (-1 : ℤ) ^ (p' + 1))) •
                  ∑ σ₂' ∈ unshuffle2Finset (p' + 1) q',
                    (Equiv.Perm.sign σ₂' : ℤ) •
                      P.apply (fun i ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                          (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                            (σ₂' (Fin.castAdd q' i))))))
                        (Q.apply (Fin.cons
                          (S.apply (fun u ↦
                              xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.castAdd 1 u)))))
                            (xs' (τ₁ (Fin.castAdd (p' + (q' + 1)) (τ₂ (Fin.natAdd r 0))))))
                          (fun j ↦ xs' (τ₁ (Fin.natAdd (r + 1)
                            (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                              (σ₂' (Fin.natAdd (p' + 1) j)))))))
                          z)) =
              ∑ τ₁ ∈ unshuffle2Finset (r + 1) ((p' + 1) + q'), ∑ τ₂ ∈ unshuffle2Finset r 1,
                ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
                  (((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) * (-1 : ℤ) ^ (p' + 1))) •
                  ∑ σ₂' ∈ unshuffle2Finset (p' + 1) q',
                    (Equiv.Perm.sign σ₂' : ℤ) •
                      P.apply (fun i ↦ xsQ (finCongr (by omega)
                          (τ₁ (Fin.natAdd (r + 1) (σ₂' (Fin.castAdd q' i))))))
                        (Q.apply (Fin.cons
                          (S.apply (fun u ↦
                              xsQ (finCongr (by omega)
                                (τ₁ (Fin.castAdd ((p' + 1) + q') (τ₂ (Fin.castAdd 1 u))))))
                            (xsQ (finCongr (by omega)
                              (τ₁ (Fin.castAdd ((p' + 1) + q') (τ₂ (Fin.natAdd r 0)))))))
                          (fun j ↦ xsQ (finCongr (by omega)
                            (τ₁ (Fin.natAdd (r + 1) (σ₂' (Fin.natAdd (p' + 1) j)))))))
                          z) := by
            let eR : Fin ((r + 1) + (p' + (q' + 1))) ≃ Fin ((r + 1) + ((p' + 1) + q')) :=
              finCongr (by omega)
            refine Finset.sum_nbij (fun τ₁ ↦ Equiv.permCongr eR τ₁)
              (fun τ₁ hτ₁ ↦ mem_unshuffle2Finset_permCongr (r + 1) (p' + (q' + 1))
                (r + 1) ((p' + 1) + q') rfl (by omega) hτ₁)
              (fun _ _ _ _ h ↦ (Equiv.permCongr eR).injective h)
              (fun τ₁' hτ₁' ↦ ⟨(Equiv.permCongr eR).symm τ₁',
                mem_unshuffle2Finset_permCongr (r + 1) ((p' + 1) + q')
                  (r + 1) (p' + (q' + 1)) rfl (by omega) hτ₁',
                Equiv.apply_symm_apply _ _⟩)
              (fun τ₁ _ ↦ ?_)
            rw [Equiv.Perm.sign_permCongr]
            refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
            congr 1
          rw [hreidx_L, Finset.sum_comm]
          simp_rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ ?_
          refine Finset.sum_congr rfl fun σ₂' _ ↦ ?_
          rw [smul_smul, smul_smul, smul_smul]
          congr 1; ring
        rw [hL]
        congr 1
        have hcomm :
            (∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
              ∑ τ₁ ∈ unshuffle2Finset ((r + 1) + (p' + 1)) q',
                ∑ σ₂' ∈ unshuffle2Finset (r + 1) (p' + 1),
                  ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂' : ℤ)) •
                    P.apply (fun i ↦ xsQ (τ₁ (Fin.castAdd q' (σ₂' (Fin.natAdd (r + 1) i)))))
                      (Q.apply (Fin.cons
                        (S.apply (fun u ↦ xsQ (τ₁ (Fin.castAdd q'
                            (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.castAdd 1 u)))))))
                          (xsQ (τ₁ (Fin.castAdd q'
                            (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.natAdd r 0))))))))
                        (fun j ↦ xsQ (τ₁ (Fin.natAdd ((r + 1) + (p' + 1)) j)))) z)) =
            ∑ τ₁ ∈ unshuffle2Finset ((r + 1) + (p' + 1)) q',
              ∑ σ₂' ∈ unshuffle2Finset (r + 1) (p' + 1),
                ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign σ₂' : ℤ)) •
                  ∑ τ₂ ∈ unshuffle2Finset r 1,
                    (Equiv.Perm.sign τ₂ : ℤ) •
                      P.apply (fun i ↦ xsQ (τ₁ (Fin.castAdd q' (σ₂' (Fin.natAdd (r + 1) i)))))
                        (Q.apply (Fin.cons
                          (S.apply (fun u ↦ xsQ (τ₁ (Fin.castAdd q'
                              (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.castAdd 1 u)))))))
                            (xsQ (τ₁ (Fin.castAdd q'
                              (σ₂' (Fin.castAdd (p' + 1) (τ₂ (Fin.natAdd r 0))))))))
                          (fun j ↦ xsQ (τ₁ (Fin.natAdd ((r + 1) + (p' + 1)) j)))) z) := by
          simp_rw [Finset.smul_sum]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ₂' _ ↦ ?_
          refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
          rw [smul_smul, smul_smul, mul_comm (Equiv.Perm.sign τ₂ : ℤ)]
        rw [← hcomm]
        refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
        congr 1
        exact (hswap2 τ₂).symm.trans (hswap τ₂)
      simp only [Finset.smul_sum, smul_smul, mul_assoc] at hmid
      have hmid_align :
          (∑ x ∈ unshuffle2Finset (r + 1) (p' + (q' + 1)),
            ∑ x_1 ∈ unshuffle2Finset r 1,
              ∑ x_2 ∈ unshuffle2Finset (p' + 1) q',
                ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
                    ((Equiv.Perm.sign x : ℤ) * ((Equiv.Perm.sign x_1 : ℤ) *
                      ((-1 : ℤ) ^ (p' + 1) * (Equiv.Perm.sign x_2 : ℤ))))) •
                  P.apply
                    (fun i ↦
                      Fin.cons (α := fun _ ↦ g)
                        (S.apply
                          (fun u ↦ xs' (x (Fin.castAdd (p' + (q' + 1))
                            (x_1 (Fin.castAdd 1 u)))))
                          (xs' (x (Fin.castAdd (p' + (q' + 1)) (x_1 (Fin.natAdd r 0))))))
                        (fun m ↦ xs' (x (Fin.natAdd (r + 1) m)))
                        (finCongr (Nat.add_comm 1 (p' + (q' + 1)))
                          (finCongr (by omega : 1 + ((p' + 1) + q') = 1 + (p' + (q' + 1)))
                            (Fin.natAdd 1 (x_2 (Fin.castAdd q' i))))))
                    (Q.apply
                      (fun m ↦
                        Fin.cons (α := fun _ ↦ g)
                          (S.apply
                            (fun u ↦ xs' (x (Fin.castAdd (p' + (q' + 1))
                              (x_1 (Fin.castAdd 1 u)))))
                            (xs' (x (Fin.castAdd (p' + (q' + 1)) (x_1 (Fin.natAdd r 0))))))
                          (fun m' ↦ xs' (x (Fin.natAdd (r + 1) m')))
                          (finCongr (Nat.add_comm 1 (p' + (q' + 1)))
                            (Fin.cons (α := fun _ ↦ Fin (1 + (p' + (q' + 1))))
                              (0 : Fin (1 + (p' + (q' + 1))))
                              (fun j ↦
                                finCongr (by omega : 1 + ((p' + 1) + q') = 1 + (p' + (q' + 1)))
                                  (Fin.natAdd 1 (x_2 (Fin.natAdd (p' + 1) j))))
                              m)))
                      z)) =
          ∑ x ∈ unshuffle2Finset (r + 1) (p' + (q' + 1)),
            ∑ x_1 ∈ unshuffle2Finset r 1,
              ∑ x_2 ∈ unshuffle2Finset (p' + 1) q',
                ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
                    ((Equiv.Perm.sign x : ℤ) * ((Equiv.Perm.sign x_1 : ℤ) *
                      ((-1 : ℤ) ^ (p' + 1) * (Equiv.Perm.sign x_2 : ℤ))))) •
                  P.apply (fun i ↦ xs' (x (Fin.natAdd (r + 1)
                      (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                        (x_2 (Fin.castAdd q' i))))))
                    (Q.apply
                      (Fin.cons
                        (S.apply
                          (fun u ↦ xs' (x (Fin.castAdd (p' + (q' + 1))
                            (x_1 (Fin.castAdd 1 u)))))
                          (xs' (x (Fin.castAdd (p' + (q' + 1)) (x_1 (Fin.natAdd r 0))))))
                        fun j ↦ xs' (x (Fin.natAdd (r + 1)
                          (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                            (x_2 (Fin.natAdd (p' + 1) j))))))
                      z) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x_1 _ ↦
          Finset.sum_congr rfl fun x_2 _ ↦ ?_
        congr 1; congr 2
        · ext i
          exact (congrArg (Fin.cons _ _)
            (Fin.ext (by simp; omega) :
              finCongr (Nat.add_comm 1 (p' + (q' + 1)))
                (finCongr (by omega : 1 + ((p' + 1) + q') = 1 + (p' + (q' + 1)))
                  (Fin.natAdd 1 (x_2 (Fin.castAdd q' i)))) =
              Fin.succ (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                (x_2 (Fin.castAdd q' i))))).trans (Fin.cons_succ _ _ _)
        · refine funext fun m ↦ ?_
          refine Fin.cases ?_ (fun j ↦ ?_) m
          · simp only [Fin.cons_zero]
            exact (congrArg (Fin.cons _ _)
              (Fin.ext (by simp) :
                finCongr (Nat.add_comm 1 (p' + (q' + 1)))
                  (0 : Fin (1 + (p' + (q' + 1)))) =
                (0 : Fin ((p' + (q' + 1)) + 1)))).trans (Fin.cons_zero _ _)
          · simp only [Fin.cons_succ]
            exact (congrArg (Fin.cons _ _)
              (Fin.ext (by simp; omega) :
                finCongr (Nat.add_comm 1 (p' + (q' + 1)))
                  (finCongr (by omega : 1 + ((p' + 1) + q') = 1 + (p' + (q' + 1)))
                    (Fin.natAdd 1 (x_2 (Fin.natAdd (p' + 1) j)))) =
                Fin.succ (finCongr (by omega : (p' + 1) + q' = p' + (q' + 1))
                  (x_2 (Fin.natAdd (p' + 1) j))))).trans (Fin.cons_succ _ _ _)
      conv_lhs => simp only [mul_assoc]
      refine (hmid_align.trans hmid).trans ?_
      simp only [← smul_smul, ← Finset.smul_sum]
      conv_lhs =>
        arg 2; arg 2; arg 2; ext x; arg 2
        rw [sum_unshuffle2_swap_blocks (r + 1) (p' + 1) (fun fR fP ↦
          ∑ x_2 ∈ unshuffle2Finset r 1,
            (Equiv.Perm.sign x_2 : ℤ) •
              P.apply (fun i ↦ xsQ (x (Fin.castAdd q' (fP i))))
                (Q.apply (Fin.cons
                  (S.apply (fun u ↦ xsQ (x (Fin.castAdd q' (fR (x_2 (Fin.castAdd 1 u))))))
                    (xsQ (x (Fin.castAdd q' (fR (x_2 (Fin.natAdd r 0)))))))
                  fun j ↦ xsQ (x (Fin.natAdd ((r + 1) + (p' + 1)) j))) z))]
      simp_rw [smul_comm (Equiv.Perm.sign _ : ℤ) ((-1 : ℤ) ^ ((r + 1) * (p' + 1))),
        ← Finset.smul_sum, smul_smul]
      have hreidx_R :
          (∑ x ∈ unshuffle2Finset ((r + 1) + (p' + 1)) q',
            ∑ x_1 ∈ unshuffle2Finset (p' + 1) (r + 1),
              ∑ x_2 ∈ unshuffle2Finset r 1,
                ((Equiv.Perm.sign x : ℤ) *
                    ((Equiv.Perm.sign x_1 : ℤ) * (Equiv.Perm.sign x_2 : ℤ))) •
                  P.apply (fun i ↦ xsQ (x (Fin.castAdd q'
                      (finCongr (Nat.add_comm (p' + 1) (r + 1)) (x_1 (Fin.castAdd (r + 1) i))))))
                    (Q.apply (Fin.cons
                      (S.apply (fun u ↦ xsQ (x (Fin.castAdd q'
                          (finCongr (Nat.add_comm (p' + 1) (r + 1))
                            (x_1 (Fin.natAdd (p' + 1) (x_2 (Fin.castAdd 1 u))))))))
                        (xsQ (x (Fin.castAdd q'
                          (finCongr (Nat.add_comm (p' + 1) (r + 1))
                            (x_1 (Fin.natAdd (p' + 1) (x_2 (Fin.natAdd r 0)))))))))
                      fun j ↦ xsQ (x (Fin.natAdd ((r + 1) + (p' + 1)) j))) z)) =
          ∑ x ∈ unshuffle2Finset ((p' + 1) + (r + 1)) q',
            ∑ x_1 ∈ unshuffle2Finset (p' + 1) (r + 1),
              ∑ x_2 ∈ unshuffle2Finset r 1,
                ((Equiv.Perm.sign x : ℤ) *
                    ((Equiv.Perm.sign x_1 : ℤ) * (Equiv.Perm.sign x_2 : ℤ))) •
                  P.apply (fun i ↦ xsQ (finCongr (by omega)
                      (x (Fin.castAdd q' (x_1 (Fin.castAdd (r + 1) i))))))
                    (Q.apply (Fin.cons
                      (S.apply (fun u ↦ xsQ (finCongr (by omega)
                          (x (Fin.castAdd q' (x_1 (Fin.natAdd (p' + 1) (x_2 (Fin.castAdd 1 u))))))))
                        (xsQ (finCongr (by omega)
                          (x (Fin.castAdd q' (x_1 (Fin.natAdd (p' + 1) (x_2 (Fin.natAdd r 0)))))))))
                      fun j ↦ xsQ (finCongr (by omega)
                        (x (Fin.natAdd ((p' + 1) + (r + 1)) j)))) z) := by
        let eS : Fin (((r + 1) + (p' + 1)) + q') ≃ Fin (((p' + 1) + (r + 1)) + q') :=
          finCongr (by omega)
        refine Finset.sum_nbij (fun x ↦ Equiv.permCongr eS x)
          (fun x hx ↦ mem_unshuffle2Finset_permCongr ((r + 1) + (p' + 1)) q'
            ((p' + 1) + (r + 1)) q' (by omega) rfl hx)
          (fun _ _ _ _ h ↦ (Equiv.permCongr eS).injective h)
          (fun x' hx' ↦ ⟨(Equiv.permCongr eS).symm x',
            mem_unshuffle2Finset_permCongr ((p' + 1) + (r + 1)) q'
              ((r + 1) + (p' + 1)) q' (by omega) rfl hx',
            Equiv.apply_symm_apply _ _⟩)
          (fun x _ ↦ ?_)
        rw [Equiv.Perm.sign_permCongr]
        refine Finset.sum_congr rfl fun x_1 _ ↦ Finset.sum_congr rfl fun x_2 _ ↦ ?_
        congr 1
        refine congrArg₂ P.apply (funext fun i ↦ congrArg xsQ (Fin.ext rfl))
          (congrArg (fun f ↦ Q.apply f z) (congrArg₂ Fin.cons
            (congrArg₂ S.apply (funext fun u ↦ congrArg xsQ (Fin.ext rfl))
              (congrArg xsQ (Fin.ext rfl)))
            (funext fun j ↦ congrArg xsQ (Fin.ext ?_))))
        dsimp only [eS, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
        exact congrArg (fun a ↦ (x a).val) (Fin.ext (by
          simp only [finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd]; omega))
      simp only [← mul_assoc] at hreidx_R
      conv_lhs =>
        arg 2
        simp only [Finset.smul_sum, smul_smul, ← mul_assoc]
        rw [hreidx_R]
        simp only [← smul_smul]
        arg 2; ext x; arg 2; ext x_1
        simp only [← Finset.smul_sum]
        rw [← mul_smul]
      conv_lhs =>
        arg 2
        rw [← sum_unshuffle3_eq_left (p' + 1) (r + 1) q' (fun fP fR fQ ↦
          ∑ x_2 ∈ unshuffle2Finset r 1,
            (Equiv.Perm.sign x_2 : ℤ) •
              P.apply (fun i ↦ xsQ (finCongr (by omega) (fP i)))
                (Q.apply (Fin.cons
                  (S.apply (fun u ↦ xsQ (finCongr (by omega) (fR (x_2 (Fin.castAdd 1 u)))))
                    (xsQ (finCongr (by omega) (fR (x_2 (Fin.natAdd r 0))))))
                  fun j ↦ xsQ (finCongr (by omega) (fQ j))) z))]
        dsimp only
        rw [sum_unshuffle3_eq_right (p' + 1) (r + 1) q' (fun fP fR fQ ↦
          ∑ x_2 ∈ unshuffle2Finset r 1,
            (Equiv.Perm.sign x_2 : ℤ) •
              P.apply (fun i ↦ xsQ (finCongr (by omega) (fP i)))
                (Q.apply (Fin.cons
                  (S.apply (fun u ↦ xsQ (finCongr (by omega) (fR (x_2 (Fin.castAdd 1 u)))))
                    (xsQ (finCongr (by omega) (fR (x_2 (Fin.natAdd r 0))))))
                  fun j ↦ xsQ (finCongr (by omega) (fQ j))) z))]
      simp_rw [Finset.smul_sum]
      have hPR : ∀ (x : Equiv.Perm (Fin ((p' + 1) + (q' + 1 + r)))),
          P.apply
            (fun i ↦ (xs ∘ finCongr (by omega : p' + 1 + (q' + 1 + r) = (p' + 1 + (q' + 1)) + r))
              (x (Fin.castAdd (q' + 1 + r) i)))
            (∑ x_1 ∈ unshuffle3Finset r 1 q', (Equiv.Perm.sign x_1 : ℤ) •
              Q.apply (Fin.cons
                (S.apply
                  (fun i ↦
                    ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                      finCongr (by omega : r + 1 + q' = q' + 1 + r))
                      (x_1 (Fin.castAdd q' (Fin.castAdd 1 i))))
                  (((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                      finCongr (by omega : r + 1 + q' = q' + 1 + r))
                    (x_1 (Fin.castAdd q' (Fin.natAdd r 0)))))
                fun k ↦
                  ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                    finCongr (by omega : r + 1 + q' = q' + 1 + r))
                    (x_1 (Fin.natAdd (r + 1) k))) z) =
          ∑ x_1 ∈ unshuffle3Finset r 1 q', (Equiv.Perm.sign x_1 : ℤ) •
            P.apply
              (fun i ↦
                (xs ∘ finCongr (by omega : p' + 1 + (q' + 1 + r) = (p' + 1 + (q' + 1)) + r))
                  (x (Fin.castAdd (q' + 1 + r) i)))
              (Q.apply (Fin.cons
                (S.apply
                  (fun i ↦
                    ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                      finCongr (by omega : r + 1 + q' = q' + 1 + r))
                      (x_1 (Fin.castAdd q' (Fin.castAdd 1 i))))
                  (((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                      finCongr (by omega : r + 1 + q' = q' + 1 + r))
                    (x_1 (Fin.castAdd q' (Fin.natAdd r 0)))))
                fun k ↦
                  ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                    finCongr (by omega : r + 1 + q' = q' + 1 + r))
                    (x_1 (Fin.natAdd (r + 1) k))) z) := by
        intro x
        let LP : g →ₗ[R] g :=
          { toFun := P.apply (fun i ↦
              (xs ∘ finCongr (by omega : p' + 1 + (q' + 1 + r) = (p' + 1 + (q' + 1)) + r))
                (x (Fin.castAdd (q' + 1 + r) i)))
            map_add' := fun a b ↦ PreLieCochain.apply_add_right P _ a b
            map_smul' := fun c a ↦ PreLieCochain.apply_smul_right P _ c a }
        change LP _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [map_zsmul]
        rfl
      conv_rhs =>
        arg 2; ext x; arg 2
        rw [hPR x]
      have hreidx_RHS :
          (∑ x ∈ unshuffle2Finset (p' + 1) (q' + 1 + r),
            (-1 : ℤ) ^ ((p' + 1) * (q' + 1 + r)) • (Equiv.Perm.sign x : ℤ) •
              ∑ x_1 ∈ unshuffle3Finset r 1 q', (Equiv.Perm.sign x_1 : ℤ) •
                P.apply
                  (fun i ↦
                    (xs ∘ finCongr (by omega : p' + 1 + (q' + 1 + r) = (p' + 1 + (q' + 1)) + r))
                      (x (Fin.castAdd (q' + 1 + r) i)))
                  (Q.apply (Fin.cons
                    (S.apply
                      (fun i ↦
                        ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                          finCongr (by omega : r + 1 + q' = q' + 1 + r))
                          (x_1 (Fin.castAdd q' (Fin.castAdd 1 i))))
                      (((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                          finCongr (by omega : r + 1 + q' = q' + 1 + r))
                        (x_1 (Fin.castAdd q' (Fin.natAdd r 0)))))
                    fun k ↦
                      ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                        finCongr (by omega : r + 1 + q' = q' + 1 + r))
                        (x_1 (Fin.natAdd (r + 1) k))) z)) =
          ∑ α₁ ∈ unshuffle2Finset (p' + 1) ((r + 1) + q'),
            (-1 : ℤ) ^ ((p' + 1) * (q' + 1 + r)) • (Equiv.Perm.sign α₁ : ℤ) •
              ∑ α₂ ∈ unshuffle2Finset (r + 1) q', (Equiv.Perm.sign α₂ : ℤ) •
                ∑ τ₂ ∈ unshuffle2Finset r 1, (Equiv.Perm.sign τ₂ : ℤ) •
                  P.apply (fun i ↦ xsQ (finCongr (by omega)
                      (finCongr (Nat.add_assoc (p' + 1) (r + 1) q').symm
                        (α₁ (Fin.castAdd ((r + 1) + q') i)))))
                    (Q.apply (Fin.cons
                      (S.apply (fun u ↦ xsQ (finCongr (by omega)
                          (finCongr (Nat.add_assoc (p' + 1) (r + 1) q').symm
                            (α₁ (Fin.natAdd (p' + 1)
                              (α₂ (Fin.castAdd q' (τ₂ (Fin.castAdd 1 u)))))))))
                        (xsQ (finCongr (by omega)
                          (finCongr (Nat.add_assoc (p' + 1) (r + 1) q').symm
                            (α₁ (Fin.natAdd (p' + 1)
                              (α₂ (Fin.castAdd q' (τ₂ (Fin.natAdd r 0))))))))))
                      fun j ↦ xsQ (finCongr (by omega)
                        (finCongr (Nat.add_assoc (p' + 1) (r + 1) q').symm
                          (α₁ (Fin.natAdd (p' + 1) (α₂ (Fin.natAdd (r + 1) j))))))) z) := by
        let eT : Fin ((p' + 1) + (q' + 1 + r)) ≃ Fin ((p' + 1) + ((r + 1) + q')) :=
          finCongr (by omega)
        refine Finset.sum_nbij (fun x ↦ Equiv.permCongr eT x)
          (fun x hx ↦ mem_unshuffle2Finset_permCongr (p' + 1) (q' + 1 + r)
            (p' + 1) ((r + 1) + q') rfl (by omega) hx)
          (fun _ _ _ _ h ↦ (Equiv.permCongr eT).injective h)
          (fun x' hx' ↦ ⟨(Equiv.permCongr eT).symm x',
            mem_unshuffle2Finset_permCongr (p' + 1) ((r + 1) + q')
              (p' + 1) (q' + 1 + r) rfl (by omega) hx',
            Equiv.apply_symm_apply _ _⟩)
          (fun x _ ↦ ?_)
        rw [Equiv.Perm.sign_permCongr]
        congr 2
        rw [sum_unshuffle3_eq_left r 1 q' (fun fA fB fC ↦
          P.apply
            (fun i ↦
              (xs ∘ finCongr (by omega : p' + 1 + (q' + 1 + r) = (p' + 1 + (q' + 1)) + r))
                (x (Fin.castAdd (q' + 1 + r) i)))
            (Q.apply (Fin.cons
              (S.apply
                (fun i ↦
                  ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                    finCongr (by omega : r + 1 + q' = q' + 1 + r)) (fA i))
                (((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                    finCongr (by omega : r + 1 + q' = q' + 1 + r)) (fB 0)))
              fun k ↦
                ((fun j ↦ (xs ∘ finCongr (by omega)) (x (Fin.natAdd (p' + 1) j))) ∘
                  finCongr (by omega : r + 1 + q' = q' + 1 + r)) (fC k)) z))]
        simp_rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
        rw [← smul_smul]
        rfl
      rw [hreidx_RHS]
      simp_rw [Finset.smul_sum]
      refine Finset.sum_congr (M := g) rfl fun α₁ _ ↦ ?_
      refine Finset.sum_congr (M := g) rfl fun α₂ _ ↦ ?_
      refine Finset.sum_congr (M := g) rfl fun τ₂ _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hp : (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * (-1 : ℤ) ^ (p' + 1) *
          (-1 : ℤ) ^ ((r + 1) * (p' + 1)) = (-1 : ℤ) ^ ((p' + 1) * (q' + 1 + r)) := by
        rw [← pow_add, ← pow_add]
        exact negOnePow_mod_two_eq (by
          have : (p' + 1) * (q' + 1) + (p' + 1) + (r + 1) * (p' + 1) =
              (p' + 1) * (q' + 1 + r) + 2 * (p' + 1) := by ring
          omega)
      calc
        (-1 : ℤ) ^ ((p' + 1) * (q' + 1)) *
            ((-1 : ℤ) ^ (p' + 1) * (-1 : ℤ) ^ ((r + 1) * (p' + 1))) *
            ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ)) *
            (Equiv.Perm.sign τ₂ : ℤ) =
          ((-1 : ℤ) ^ ((p' + 1) * (q' + 1)) * (-1 : ℤ) ^ (p' + 1) *
            (-1 : ℤ) ^ ((r + 1) * (p' + 1))) *
            ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign α₂ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) := by
          ring
        _ = (-1 : ℤ) ^ ((p' + 1) * (q' + 1 + r)) * (Equiv.Perm.sign α₁ : ℤ) *
            (Equiv.Perm.sign α₂ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ) := by
          rw [hp]; ring
  · dsimp only [crossTermEval]
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    congr 1
    congr 2
    · refine funext fun m ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) m
      · simp only [Fin.cons_zero]
        exact (congrArg (Fin.cons _ _)
          (Fin.ext (by simp) :
            finCongr (by omega : p' + 1 + q = (p' + q) + 1) (0 : Fin (p' + 1 + q)) =
            (0 : Fin ((p' + q) + 1)))).trans (Fin.cons_zero _ _)
      · simp only [Fin.cons_succ]
        dsimp only [xs']
        exact (congrArg (Fin.cons _ _)
          (Fin.ext (by simp) :
            finCongr (by omega : p' + 1 + q = (p' + q) + 1)
              (finCongr (by omega : 1 + (p' + q) = p' + 1 + q)
                (Fin.natAdd 1 (σ₂ (Fin.castAdd q i)))) =
            Fin.succ (σ₂ (Fin.castAdd q i)))).trans (Fin.cons_succ _ _ _)
    · refine funext fun j ↦ ?_
      dsimp only [xs']
      exact (congrArg (Fin.cons _ _)
        (Fin.ext (by simp) :
          finCongr (by omega : p' + 1 + q = (p' + q) + 1)
            (finCongr (by omega : 1 + (p' + q) = p' + 1 + q)
              (Fin.natAdd 1 (σ₂ (Fin.natAdd p' j)))) =
          Fin.succ (σ₂ (Fin.natAdd p' j)))).trans (Fin.cons_succ _ _ _)

/-- Evaluation of `mnCircle2 (mnCircle1 P Q) S` in terms of `crossTermEval P S Q`. -/
theorem mnCircle2_mnCircle1_crossTerm_apply {p' q r : ℕ} (P : PreLieCochain R g g (p' + 1))
    (Q : PreLieCochain R g g q) (S : PreLieCochain R g g r)
    (xs : Fin ((p' + 1 + q) + r) → g) (z : g) :
    ((-1 : ℤ) ^ (((p' + 1) + q) * r) • mnCircle2 (mnCircle1 P Q) S).apply xs z =
      (-1 : ℤ) ^ (((p' + 1) + q) * r) •
        crossTermEval P S Q
          (xs ∘ finCongr (by omega : (p' + 1 + r) + q = (p' + 1 + q) + r)) z := by
  simp only [PreLieCochain.zsmul_apply, mnCircle2_apply, mnCircle1_succ_apply, crossTermEval,
    Finset.smul_sum, smul_smul, Units.smul_def]
  simp_rw [mul_smul, ← Finset.smul_sum]
  refine congrArg (fun x : g ↦ (-1 : ℤ) ^ (((p' + 1) + q) * r) • x) ?_
  let e1 : Fin ((p' + 1 + q) + r) ≃ Fin (((q + 1) + p') + r) :=
    finCongr (by omega)
  let ys : Fin (((q + 1) + p') + r) → g := xs ∘ e1.symm
  have hreidx :
      (∑ τ₁ ∈ unshuffle2Finset (p' + 1 + q) r,
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ xs (τ₁ (Fin.castAdd r
                      (finCongr (by omega : (q + 1) + p' = p' + 1 + q)
                        (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i)))))))
                    (xs (τ₁ (Fin.castAdd r
                      (finCongr (by omega : (q + 1) + p' = p' + 1 + q)
                        (σ₂ (Fin.castAdd p' (Fin.natAdd q (0 : Fin 1)))))))))
                  (fun i ↦ xs (τ₁ (Fin.castAdd r
                    (finCongr (by omega : (q + 1) + p' = p' + 1 + q)
                      (σ₂ (Fin.natAdd (q + 1) i)))))))
                (S.apply (fun j ↦ xs (τ₁ (Fin.natAdd (p' + 1 + q) j))) z)) =
      ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r
                      (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i))))))
                    (ys (τ₁ (Fin.castAdd r
                      (σ₂ (Fin.castAdd p' (Fin.natAdd q (0 : Fin 1))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (σ₂ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) := by
    refine Finset.sum_nbij
      (fun τ₁ ↦ e1.symm.trans (τ₁.trans e1))
      (fun τ₁ hτ₁ ↦ ?_)
      (fun τ₁ _ τ₂ _ h ↦ by
        ext x
        have := congrArg (fun τ : Equiv.Perm _ ↦ τ (e1 x)) h
        exact congrArg Fin.val (by simpa [e1] using this))
      (fun τ₁' hτ₁' ↦ ⟨e1.trans (τ₁'.trans e1.symm), ?_, by ext x; simp⟩)
      (fun τ₁ _ ↦ ?_)
    · rw [mem_unshuffle2Finset_iff, isUnshuffle2_def] at hτ₁ ⊢
      exact ⟨fun i j hij ↦ by
          have h1 := hτ₁.1 (show (finCongr (by omega : (q + 1) + p' = p' + 1 + q) i) <
            finCongr (by omega : (q + 1) + p' = p' + 1 + q) j from hij)
          have harg (k : Fin ((q + 1) + p')) :
              (e1.symm (Fin.castAdd r k) : Fin ((p' + 1 + q) + r)) =
              Fin.castAdd r (finCongr (by omega : (q + 1) + p' = p' + 1 + q) k) :=
            Fin.ext (by simp [e1])
          simp only [Equiv.trans_apply, harg, e1, finCongr_apply, Fin.lt_def, Fin.val_cast] at h1 ⊢
          exact h1,
        fun i j hij ↦ by
          have h2 := hτ₁.2 hij
          have harg (k : Fin r) :
              (e1.symm (Fin.natAdd ((q + 1) + p') k) : Fin ((p' + 1 + q) + r)) =
              Fin.natAdd (p' + 1 + q) k :=
            Fin.ext (by simp [e1])
          simp only [Equiv.trans_apply, harg, e1, finCongr_apply, Fin.lt_def, Fin.val_cast] at h2 ⊢
          exact h2⟩
    · rw [Finset.mem_coe, mem_unshuffle2Finset_iff, isUnshuffle2_def] at hτ₁' ⊢
      exact ⟨fun i j hij ↦ by
          have h1 := hτ₁'.1 (show (finCongr (by omega : p' + 1 + q = (q + 1) + p') i) <
            finCongr (by omega : p' + 1 + q = (q + 1) + p') j from hij)
          have harg (k : Fin (p' + 1 + q)) :
              (e1 (Fin.castAdd r k) : Fin (((q + 1) + p') + r)) =
              Fin.castAdd r (finCongr (by omega : p' + 1 + q = (q + 1) + p') k) :=
            Fin.ext (by simp [e1])
          simp only [Equiv.trans_apply, finCongr_symm, harg, e1, finCongr_apply, Fin.lt_def,
            Fin.val_cast] at h1 ⊢
          exact h1,
        fun i j hij ↦ by
          have h2 := hτ₁'.2 hij
          have harg (k : Fin r) :
              (e1 (Fin.natAdd (p' + 1 + q) k) : Fin (((q + 1) + p') + r)) =
              Fin.natAdd ((q + 1) + p') k :=
            Fin.ext (by simp [e1])
          simp only [Equiv.trans_apply, finCongr_symm, harg, e1, finCongr_apply, Fin.lt_def,
            Fin.val_cast] at h2 ⊢
          exact h2⟩
    · have hsign : Equiv.Perm.sign (e1.symm.trans (τ₁.trans e1)) = Equiv.Perm.sign τ₁ := by
        have h1 : e1.symm.trans (τ₁.trans e1) = Equiv.permCongr e1 τ₁ := by ext x; simp
        rw [h1, Equiv.Perm.sign_permCongr]
      rw [hsign]
      congr 1
      refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
      congr 1
      congr 2
      ext j; dsimp [ys]; congr 1; ext; simp [e1]
  dsimp only [Function.comp_apply]
  rw [hreidx]
  have hsplit_tau1 :
      (∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ σ₂ ∈ unshuffle3Finset q 1 p',
            (Equiv.Perm.sign σ₂ : ℤ) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r
                      (σ₂ (Fin.castAdd p' (Fin.castAdd 1 i))))))
                    (ys (τ₁ (Fin.castAdd r
                      (σ₂ (Fin.castAdd p' (Fin.natAdd q (0 : Fin 1))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (σ₂ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
      ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p', ∑ τ₂ ∈ unshuffle2Finset q 1,
            ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                      (τ₂ (Fin.castAdd 1 i)))))))
                    (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) := by
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    congr 1
    exact sum_unshuffle3_eq_left q 1 p' (fun fA fB fC ↦
      P.apply
        (Fin.cons (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (fA i))))
          (ys (τ₁ (Fin.castAdd r (fB 0)))))
          (fun i ↦ ys (τ₁ (Fin.castAdd r (fC i)))))
        (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z))
  rw [hsplit_tau1]
  have hcomm1 :
      (∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
        (Equiv.Perm.sign τ₁ : ℤ) •
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p', ∑ τ₂ ∈ unshuffle2Finset q 1,
            ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                      (τ₂ (Fin.castAdd 1 i)))))))
                    (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
      ∑ τ₂ ∈ unshuffle2Finset q 1, (Equiv.Perm.sign τ₂ : ℤ) •
        ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α₁ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                      (τ₂ (Fin.castAdd 1 i)))))))
                    (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) := by
    simp_rw [Finset.smul_sum]
    have hcomm1a :
        (∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
            ∑ τ₂ ∈ unshuffle2Finset q 1,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
        ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
          ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
            ∑ τ₂ ∈ unshuffle2Finset q 1,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) :=
      Finset.sum_comm
    rw [hcomm1a]
    have hcomm1b :
        (∑ α₁ ∈ unshuffle2Finset (q + 1) p',
          ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
            ∑ τ₂ ∈ unshuffle2Finset q 1,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
        ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
          ∑ τ₂ ∈ unshuffle2Finset q 1,
            ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hcomm1c :
        (∑ α₁ ∈ unshuffle2Finset (q + 1) p',
          ∑ τ₂ ∈ unshuffle2Finset q 1,
            ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
        ∑ τ₂ ∈ unshuffle2Finset q 1,
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
            ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) :=
      Finset.sum_comm
    have hcomm1d :
        (∑ τ₂ ∈ unshuffle2Finset q 1,
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
            ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
        ∑ τ₂ ∈ unshuffle2Finset q 1,
          ∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
            ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
              (Equiv.Perm.sign τ₁ : ℤ) • ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ)) •
                P.apply
                  (Fin.cons
                    (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                        (τ₂ (Fin.castAdd 1 i)))))))
                      (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                    (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                  (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hcomm1b, hcomm1c, hcomm1d]
    apply Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦
      Finset.sum_congr rfl fun α₁ _ ↦ ?_
    have hsc :
        ((Equiv.Perm.sign τ₁ : ℤ) * ((Equiv.Perm.sign α₁ : ℤ) * (Equiv.Perm.sign τ₂ : ℤ))) =
        ((Equiv.Perm.sign τ₂ : ℤ) * ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α₁ : ℤ))) := by
      ac_rfl
    rw [smul_smul, smul_smul, hsc]
  rw [hcomm1]
  have hinner_assoc :
      ∀ τ₂ ∈ unshuffle2Finset q 1,
        (∑ τ₁ ∈ unshuffle2Finset ((q + 1) + p') r,
          ∑ α₁ ∈ unshuffle2Finset (q + 1) p',
            ((Equiv.Perm.sign τ₁ : ℤ) * (Equiv.Perm.sign α₁ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p'
                      (τ₂ (Fin.castAdd 1 i)))))))
                    (ys (τ₁ (Fin.castAdd r (α₁ (Fin.castAdd p' (τ₂ (Fin.natAdd q 0))))))))
                  (fun i ↦ ys (τ₁ (Fin.castAdd r (α₁ (Fin.natAdd (q + 1) i))))))
                (S.apply (fun j ↦ ys (τ₁ (Fin.natAdd ((q + 1) + p') j))) z)) =
        ∑ τ₁' ∈ unshuffle2Finset (q + 1) (p' + r),
          ∑ σ₂ ∈ unshuffle2Finset p' r,
            ((Equiv.Perm.sign τ₁' : ℤ) * (Equiv.Perm.sign σ₂ : ℤ)) •
              P.apply
                (Fin.cons
                  (Q.apply (fun i ↦ ys (finCongr (Nat.add_assoc (q + 1) p' r).symm
                      (τ₁' (Fin.castAdd (p' + r) (τ₂ (Fin.castAdd 1 i))))))
                    (ys (finCongr (Nat.add_assoc (q + 1) p' r).symm
                      (τ₁' (Fin.castAdd (p' + r) (τ₂ (Fin.natAdd q 0)))))))
                  (fun i ↦ ys (finCongr (Nat.add_assoc (q + 1) p' r).symm
                    (τ₁' (Fin.natAdd (q + 1) (σ₂ (Fin.castAdd r i)))))))
                (S.apply (fun j ↦ ys (finCongr (Nat.add_assoc (q + 1) p' r).symm
                  (τ₁' (Fin.natAdd (q + 1) (σ₂ (Fin.natAdd p' j)))))) z) := by
    intro τ₂ _
    rw [← sum_unshuffle3_eq_left (q + 1) p' r (fun fQ fP fS ↦
      P.apply
        (Fin.cons
          (Q.apply (fun i ↦ ys (fQ (τ₂ (Fin.castAdd 1 i))))
            (ys (fQ (τ₂ (Fin.natAdd q 0)))))
          (fun i ↦ ys (fP i)))
        (S.apply (fun j ↦ ys (fS j)) z))]
    exact sum_unshuffle3_eq_right (q + 1) p' r (fun fQ fP fS ↦
      P.apply
        (Fin.cons
          (Q.apply (fun i ↦ ys (fQ (τ₂ (Fin.castAdd 1 i))))
            (ys (fQ (τ₂ (Fin.natAdd q 0)))))
          (fun i ↦ ys (fP i)))
        (S.apply (fun j ↦ ys (fS j)) z))
  refine (Finset.sum_congr rfl fun τ₂ hτ₂ ↦
    congrArg (fun x : g ↦ (Equiv.Perm.sign τ₂ : ℤ) • x) (hinner_assoc τ₂ hτ₂)).trans ?_
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ₁' _ ↦ ?_
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  refine Finset.sum_congr rfl fun σ₂ _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

end CircleNested

end PreLie
