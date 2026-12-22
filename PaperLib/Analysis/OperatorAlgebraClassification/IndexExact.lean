module

public import PaperLib.Analysis.OperatorAlgebraClassification.IndexHom

/-!
# Exactness of the Connecting Index Homomorphism $\delta : NK_1(B) \to NK_0(I)$

Proves exactness of the long exact $K$-theory sequence at $NK_1(B)$ (`indexHom_exact_at_nk1`)
and at $NK_0(I)$ (`indexHom_exact_at_nk0`) for any short exact sequence
$0 \to I \xrightarrow{j} A \xrightarrow{\pi} B \to 0$ of complex $C^*$-algebras.

## Main declarations

- `CStarAlgebra.indexHom_exact_at_nk1`: exactness at $NK_1(B)$, showing
  $\ker(\delta : NK_1(B) \to NK_0(I)) = \mathrm{im}(NK_1(\pi))$.
- `CStarAlgebra.indexHom_exact_at_nk0`: exactness at $NK_0(I)$, showing
  $\ker(NK_0(j)) = \mathrm{im}(\delta : NK_1(B) \to NK_0(I))$.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

section IndexExactHelpers

private def collectProj1 (R : Type*) [Semiring R] (n k : ℕ) :
    Matrix (Fin ((n + n + k) + (n + n + k))) (Fin ((n + n + k) + (n + n + k))) R :=
  Matrix.finBlockDiag
    (Matrix.finBlockDiag (stdScalarProj R (n + n) n) (1 : Matrix (Fin k) (Fin k) R))
    (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) R)

private def collectTo1 (n k x : ℕ) : ℕ :=
  if x < n then x
  else if x < n + n then (n + k) + (x - n)
  else if x < n + n + k then n + (x - (n + n))
  else (n + k) + n + (x - (n + n + k))

private def collectInv1 (n k x : ℕ) : ℕ :=
  if x < n then x
  else if x < n + k then (n + n) + (x - n)
  else if x < (n + k) + n then n + (x - (n + k))
  else (n + n + k) + (x - ((n + k) + n))

private def collectEquiv1 (n k : ℕ) :
    Fin ((n + n + k) + (n + n + k)) ≃ Fin ((n + k) + (n + (n + n + k))) where
  toFun i := ⟨collectTo1 n k i.val, by dsimp only [collectTo1]; split_ifs <;> omega⟩
  invFun i := ⟨collectInv1 n k i.val, by dsimp only [collectInv1]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [collectTo1, collectInv1]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [collectTo1, collectInv1]; split_ifs <;> omega

private lemma collectEquiv1_symm_cc (n k : ℕ) (i : Fin n) :
    (collectEquiv1 n k).symm (Fin.castAdd (n + (n + n + k)) (Fin.castAdd k i)) =
      Fin.castAdd (n + n + k) (Fin.castAdd k (Fin.castAdd n i)) := by
  apply Fin.ext
  change collectInv1 n k (Fin.castAdd (n + (n + n + k)) (Fin.castAdd k i)).val = _
  dsimp only [collectInv1]; simp only [Fin.val_castAdd]; split_ifs <;> omega

private lemma collectEquiv1_symm_cn (n k : ℕ) (i : Fin k) :
    (collectEquiv1 n k).symm (Fin.castAdd (n + (n + n + k)) (Fin.natAdd n i)) =
      Fin.castAdd (n + n + k) (Fin.natAdd (n + n) i) := by
  apply Fin.ext
  change collectInv1 n k (Fin.castAdd (n + (n + n + k)) (Fin.natAdd n i)).val = _
  dsimp only [collectInv1]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma collectEquiv1_symm_nc (n k : ℕ) (i : Fin n) :
    (collectEquiv1 n k).symm (Fin.natAdd (n + k) (Fin.castAdd (n + n + k) i)) =
      Fin.castAdd (n + n + k) (Fin.castAdd k (Fin.natAdd n i)) := by
  apply Fin.ext
  change collectInv1 n k (Fin.natAdd (n + k) (Fin.castAdd (n + n + k) i)).val = _
  dsimp only [collectInv1]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma collectEquiv1_symm_nn (n k : ℕ) (i : Fin (n + n + k)) :
    (collectEquiv1 n k).symm (Fin.natAdd (n + k) (Fin.natAdd n i)) =
      Fin.natAdd (n + n + k) i := by
  apply Fin.ext
  change collectInv1 n k (Fin.natAdd (n + k) (Fin.natAdd n i)).val = _
  dsimp only [collectInv1]; simp only [Fin.val_natAdd]; split_ifs <;> omega

private lemma collectProj1_submatrix (R : Type*) [Semiring R] (n k : ℕ) :
    (collectProj1 R n k).submatrix (collectEquiv1 n k).symm (collectEquiv1 n k).symm =
      stdScalarProj R ((n + k) + (n + (n + n + k))) (n + k) := by
  have hval : ∀ r s : Fin ((n + n + k) + (n + n + k)),
      collectProj1 R n k r s =
        if r = s then
          if r.val < n ∨ (n + n ≤ r.val ∧ r.val < n + n + k) then 1 else 0
        else 0 := fun r s ↦ by
    refine Fin.addCases (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s)
      (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s) r
    · refine Fin.addCases (fun r'' ↦ Fin.addCases (fun s'' ↦ ?_) (fun s'' ↦ ?_) s')
        (fun r'' ↦ Fin.addCases (fun s'' ↦ ?_) (fun s'' ↦ ?_) s') r'
      · simp only [collectProj1, Matrix.finBlockDiag_castAdd_castAdd, stdScalarProj_apply,
          Fin.val_castAdd, Fin.castAdd_inj]
        by_cases hrs : r'' = s''
        · subst hrs; simp only [↓reduceIte]
          have hiff : (r''.val < n) ↔ (r''.val < n ∨ (n + n ≤ r''.val ∧ r''.val < n + n + k)) :=
            ⟨Or.inl, fun h ↦ h.elim id fun ⟨hge, _⟩ ↦ by omega⟩
          exact if_congr hiff rfl rfl
        · simp only [hrs, ↓reduceIte]
      · have hne : Fin.castAdd (n + n + k) (Fin.castAdd k r'') ≠
            Fin.castAdd (n + n + k) (Fin.natAdd (n + n) s'') := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [collectProj1, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
      · have hne : Fin.castAdd (n + n + k) (Fin.natAdd (n + n) r'') ≠
            Fin.castAdd (n + n + k) (Fin.castAdd k s'') := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [collectProj1, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
      · simp only [collectProj1, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.castAdd_inj,
          Fin.natAdd_inj, Fin.val_castAdd, Fin.val_natAdd]
        by_cases hrs : r'' = s''
        · subst hrs
          have hpos : n + n + r''.val < n ∨
              (n + n ≤ n + n + r''.val ∧ n + n + r''.val < n + n + k) :=
            Or.inr ⟨Nat.le_add_right _ _, by omega⟩
          simp only [hpos, ↓reduceIte]
        · simp only [hrs, ↓reduceIte]
    · have hne : Fin.castAdd (n + n + k) r' ≠ Fin.natAdd (n + n + k) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [collectProj1, Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
    · have hne : Fin.natAdd (n + n + k) r' ≠ Fin.castAdd (n + n + k) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [collectProj1, Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
    · have hno : ¬ ((Fin.natAdd (n + n + k) r').val < n ∨
          (n + n ≤ (Fin.natAdd (n + n + k) r').val ∧
            (Fin.natAdd (n + n + k) r').val < n + n + k)) := by
        simp only [Fin.val_natAdd]; omega
      simp only [collectProj1, Matrix.finBlockDiag_natAdd_natAdd, Matrix.zero_apply,
        hno, ↓reduceIte, ite_self]
  have hcond : ∀ a : Fin ((n + k) + (n + (n + n + k))),
      (a.val < n + k) ↔
        (((collectEquiv1 n k).symm a).val < n ∨
          (n + n ≤ ((collectEquiv1 n k).symm a).val ∧
            ((collectEquiv1 n k).symm a).val < n + n + k)) := fun a ↦ by
    change a.val < n + k ↔
      (collectInv1 n k a.val < n ∨
        (n + n ≤ collectInv1 n k a.val ∧ collectInv1 n k a.val < n + n + k))
    dsimp only [collectInv1]; split_ifs <;> omega
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, hval]
  simp only [stdScalarProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hcond a]
  · have hsym : (collectEquiv1 n k).symm a ≠ (collectEquiv1 n k).symm b := fun h ↦
      hab ((collectEquiv1 n k).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

private def padProj (R : Type*) [Semiring R] (n k : ℕ) :
    Matrix (Fin (((n + n + k) + (n + n + k)) + (n + n)))
      (Fin (((n + n + k) + (n + n + k)) + (n + n))) R :=
  Matrix.finBlockDiag
    (Matrix.finBlockDiag
      (Matrix.finBlockDiag (stdScalarProj R (n + n) n) (1 : Matrix (Fin k) (Fin k) R))
      (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) R))
    (1 : Matrix (Fin (n + n)) (Fin (n + n)) R)

private def padTo (n k x : ℕ) : ℕ :=
  if x < n then x
  else if x < n + n then ((n + k) + (n + n)) + (x - n)
  else if x < n + n + k then n + (x - (n + n))
  else if x < (n + n + k) + (n + n + k) then ((n + k) + (n + n)) + n + (x - (n + n + k))
  else n + k + (x - ((n + n + k) + (n + n + k)))

private def padInv (n k x : ℕ) : ℕ :=
  if x < n then x
  else if x < n + k then n + n + (x - n)
  else if x < (n + k) + (n + n) then ((n + n + k) + (n + n + k)) + (x - (n + k))
  else if x < ((n + k) + (n + n)) + n then n + (x - ((n + k) + (n + n)))
  else n + n + k + (x - (((n + k) + (n + n)) + n))

private def padEquiv (n k : ℕ) :
    Fin (((n + n + k) + (n + n + k)) + (n + n)) ≃
      Fin (((n + k) + (n + n)) + ((n + k) + (n + n))) where
  toFun i := ⟨padTo n k i.val, by dsimp only [padTo]; split_ifs <;> omega⟩
  invFun i := ⟨padInv n k i.val, by dsimp only [padInv]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [padTo, padInv]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [padTo, padInv]; split_ifs <;> omega

private lemma padProj_submatrix (R : Type*) [Semiring R] (n k : ℕ) :
    (padProj R n k).submatrix (padEquiv n k).symm (padEquiv n k).symm =
      stdScalarProj R (((n + k) + (n + n)) + ((n + k) + (n + n))) ((n + k) + (n + n)) := by
  have hcond : ∀ a : Fin (((n + k) + (n + n)) + ((n + k) + (n + n))),
      a.val < (n + k) + (n + n) ↔
        (((padEquiv n k).symm a).val < n ∨
          (n + n ≤ ((padEquiv n k).symm a).val ∧ ((padEquiv n k).symm a).val < n + n + k) ∨
          (n + n + k) + (n + n + k) ≤ ((padEquiv n k).symm a).val) := fun a ↦ by
    change a.val < (n + k) + (n + n) ↔
      (padInv n k a.val < n ∨
        (n + n ≤ padInv n k a.val ∧ padInv n k a.val < n + n + k) ∨
        (n + n + k) + (n + n + k) ≤ padInv n k a.val)
    dsimp only [padInv]; split_ifs <;> omega
  have hval : ∀ r s : Fin (((n + n + k) + (n + n + k)) + (n + n)),
      padProj R n k r s =
        if r = s then
          if r.val < n ∨ (n + n ≤ r.val ∧ r.val < n + n + k) ∨
              (n + n + k) + (n + n + k) ≤ r.val then 1 else 0
        else 0 := fun r s ↦ by
    refine Fin.addCases (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s)
      (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s) r
    · refine Fin.addCases (fun r'' ↦ Fin.addCases (fun s'' ↦ ?_) (fun s'' ↦ ?_) s')
        (fun r'' ↦ Fin.addCases (fun s'' ↦ ?_) (fun s'' ↦ ?_) s') r'
      · refine Fin.addCases (fun r''' ↦ Fin.addCases (fun s''' ↦ ?_) (fun s''' ↦ ?_) s'')
          (fun r''' ↦ Fin.addCases (fun s''' ↦ ?_) (fun s''' ↦ ?_) s'') r''
        · simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd, stdScalarProj_apply,
            Fin.val_castAdd, Fin.castAdd_inj]
          by_cases hrs : r''' = s'''
          · subst hrs; simp only [↓reduceIte]
            have hiff : (r'''.val < n) ↔
                (r'''.val < n ∨ (n + n ≤ r'''.val ∧ r'''.val < n + n + k) ∨
                  (n + n + k) + (n + n + k) ≤ r'''.val) :=
              ⟨Or.inl, fun h ↦ h.elim id fun h' ↦
                h'.elim (fun _ ↦ by omega) (fun _ ↦ by omega)⟩
            exact if_congr hiff rfl rfl
          · simp only [hrs, ↓reduceIte]
        · have hne : Fin.castAdd (n + n) (Fin.castAdd (n + n + k) (Fin.castAdd k r''')) ≠
              Fin.castAdd (n + n) (Fin.castAdd (n + n + k) (Fin.natAdd (n + n) s''')) :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd,
            Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
        · have hne : Fin.castAdd (n + n) (Fin.castAdd (n + n + k) (Fin.natAdd (n + n) r''')) ≠
              Fin.castAdd (n + n) (Fin.castAdd (n + n + k) (Fin.castAdd k s''')) :=
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega
          simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd,
            Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
        · simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd,
            Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.castAdd_inj,
            Fin.natAdd_inj, Fin.val_castAdd, Fin.val_natAdd]
          by_cases hrs : r''' = s'''
          · subst hrs
            have hpos : n + n + r'''.val < n ∨
                (n + n ≤ n + n + r'''.val ∧ n + n + r'''.val < n + n + k) ∨
                (n + n + k) + (n + n + k) ≤ n + n + r'''.val :=
              Or.inr (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)
            simp only [hpos, ↓reduceIte]
          · simp only [hrs, ↓reduceIte]
      · have hne : Fin.castAdd (n + n) (Fin.castAdd (n + n + k) r'') ≠
            Fin.castAdd (n + n) (Fin.natAdd (n + n + k) s'') := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
      · have hne : Fin.castAdd (n + n) (Fin.natAdd (n + n + k) r'') ≠
            Fin.castAdd (n + n) (Fin.castAdd (n + n + k) s'') := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd,
          Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
      · have hno : ¬ ((Fin.castAdd (n + n) (Fin.natAdd (n + n + k) r'')).val < n ∨
            (n + n ≤ (Fin.castAdd (n + n) (Fin.natAdd (n + n + k) r'')).val ∧
              (Fin.castAdd (n + n) (Fin.natAdd (n + n + k) r'')).val < n + n + k) ∨
            (n + n + k) + (n + n + k) ≤
              (Fin.castAdd (n + n) (Fin.natAdd (n + n + k) r'')).val) := by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
        simp only [padProj, Matrix.finBlockDiag_castAdd_castAdd, Matrix.finBlockDiag_natAdd_natAdd,
          Matrix.zero_apply, hno, ↓reduceIte, ite_self]
    · have hne : Fin.castAdd (n + n) r' ≠ Fin.natAdd ((n + n + k) + (n + n + k)) s' :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      simp only [padProj, Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
    · have hne : Fin.natAdd ((n + n + k) + (n + n + k)) r' ≠ Fin.castAdd (n + n) s' :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      simp only [padProj, Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
    · simp only [padProj, Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj,
        Fin.val_natAdd]
      by_cases hrs : r' = s'
      · subst hrs
        have hpos : (n + n + k) + (n + n + k) + r'.val < n ∨
            (n + n ≤ (n + n + k) + (n + n + k) + r'.val ∧
              (n + n + k) + (n + n + k) + r'.val < n + n + k) ∨
            (n + n + k) + (n + n + k) ≤ (n + n + k) + (n + n + k) + r'.val :=
          Or.inr (Or.inr (Nat.le_add_right _ _))
        simp only [hpos, ↓reduceIte]
      · simp only [hrs, ↓reduceIte]
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, hval]
  simp only [stdScalarProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hcond a]
  · have hsym : (padEquiv n k).symm a ≠ (padEquiv n k).symm b := fun h ↦
      hab ((padEquiv n k).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

private def swapBlocksNat (N x : ℕ) : ℕ :=
  if x < N then x + N else x - N

private def swapBlocksEquiv (N : ℕ) : Equiv.Perm (Fin (N + N)) where
  toFun i := ⟨swapBlocksNat N i.val, by dsimp only [swapBlocksNat]; split_ifs <;> omega⟩
  invFun i := ⟨swapBlocksNat N i.val, by dsimp only [swapBlocksNat]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [swapBlocksNat]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [swapBlocksNat]; split_ifs <;> omega

private lemma swapBlocksEquiv_symm_cast (N : ℕ) (i : Fin N) :
    (swapBlocksEquiv N).symm (Fin.castAdd N i) = Fin.natAdd N i := by
  apply Fin.ext
  change swapBlocksNat N (Fin.castAdd N i).val = _
  dsimp only [swapBlocksNat]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma swapBlocksEquiv_symm_nat (N : ℕ) (i : Fin N) :
    (swapBlocksEquiv N).symm (Fin.natAdd N i) = Fin.castAdd N i := by
  apply Fin.ext
  change swapBlocksNat N (Fin.natAdd N i).val = _
  dsimp only [swapBlocksNat]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private def cycleBlocksTo (N x : ℕ) : ℕ :=
  if x < N then N + x
  else if x < N + N then N + N + (x - N)
  else if x < N + N + N then x - (N + N)
  else x

private def cycleBlocksInv (N x : ℕ) : ℕ :=
  if x < N then N + N + x
  else if x < N + N then x - N
  else if x < N + N + N then N + (x - (N + N))
  else x

private def cycleBlocksEquiv (N : ℕ) : Equiv.Perm (Fin ((N + N) + (N + N))) where
  toFun i := ⟨cycleBlocksTo N i.val, by dsimp only [cycleBlocksTo]; split_ifs <;> omega⟩
  invFun i := ⟨cycleBlocksInv N i.val, by dsimp only [cycleBlocksInv]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [cycleBlocksTo, cycleBlocksInv]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [cycleBlocksTo, cycleBlocksInv]; split_ifs <;> omega

private lemma cycleBlocksEquiv_symm_cc (N : ℕ) (i : Fin N) :
    (cycleBlocksEquiv N).symm (Fin.castAdd (N + N) (Fin.castAdd N i)) =
      Fin.natAdd (N + N) (Fin.castAdd N i) := by
  apply Fin.ext
  change cycleBlocksInv N (Fin.castAdd (N + N) (Fin.castAdd N i)).val = _
  dsimp only [cycleBlocksInv]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma cycleBlocksEquiv_symm_cn (N : ℕ) (i : Fin N) :
    (cycleBlocksEquiv N).symm (Fin.castAdd (N + N) (Fin.natAdd N i)) =
      Fin.castAdd (N + N) (Fin.castAdd N i) := by
  apply Fin.ext
  change cycleBlocksInv N (Fin.castAdd (N + N) (Fin.natAdd N i)).val = _
  dsimp only [cycleBlocksInv]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma cycleBlocksEquiv_symm_nc (N : ℕ) (i : Fin N) :
    (cycleBlocksEquiv N).symm (Fin.natAdd (N + N) (Fin.castAdd N i)) =
      Fin.castAdd (N + N) (Fin.natAdd N i) := by
  apply Fin.ext
  change cycleBlocksInv N (Fin.natAdd (N + N) (Fin.castAdd N i)).val = _
  dsimp only [cycleBlocksInv]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma cycleBlocksEquiv_symm_nn (N : ℕ) (i : Fin N) :
    (cycleBlocksEquiv N).symm (Fin.natAdd (N + N) (Fin.natAdd N i)) =
      Fin.natAdd (N + N) (Fin.natAdd N i) := by
  apply Fin.ext
  change cycleBlocksInv N (Fin.natAdd (N + N) (Fin.natAdd N i)).val = _
  dsimp only [cycleBlocksInv]; simp only [Fin.val_natAdd]; split_ifs <;> omega

private def swap24Nat (N x : ℕ) : ℕ :=
  if x < N then x
  else if x < N + N then x + (N + N)
  else if x < N + N + N then x
  else x - (N + N)

private def swap24Equiv (N : ℕ) : Equiv.Perm (Fin ((N + N) + (N + N))) where
  toFun i := ⟨swap24Nat N i.val, by dsimp only [swap24Nat]; split_ifs <;> omega⟩
  invFun i := ⟨swap24Nat N i.val, by dsimp only [swap24Nat]; split_ifs <;> omega⟩
  left_inv i := by ext; dsimp only [swap24Nat]; split_ifs <;> omega
  right_inv i := by ext; dsimp only [swap24Nat]; split_ifs <;> omega

private lemma swap24Equiv_symm_cc (N : ℕ) (i : Fin N) :
    (swap24Equiv N).symm (Fin.castAdd (N + N) (Fin.castAdd N i)) =
      Fin.castAdd (N + N) (Fin.castAdd N i) := by
  apply Fin.ext
  change swap24Nat N (Fin.castAdd (N + N) (Fin.castAdd N i)).val = _
  dsimp only [swap24Nat]; simp only [Fin.val_castAdd]; split_ifs <;> omega

private lemma swap24Equiv_symm_cn (N : ℕ) (i : Fin N) :
    (swap24Equiv N).symm (Fin.castAdd (N + N) (Fin.natAdd N i)) =
      Fin.natAdd (N + N) (Fin.natAdd N i) := by
  apply Fin.ext
  change swap24Nat N (Fin.castAdd (N + N) (Fin.natAdd N i)).val = _
  dsimp only [swap24Nat]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma swap24Equiv_symm_nc (N : ℕ) (i : Fin N) :
    (swap24Equiv N).symm (Fin.natAdd (N + N) (Fin.castAdd N i)) =
      Fin.natAdd (N + N) (Fin.castAdd N i) := by
  apply Fin.ext
  change swap24Nat N (Fin.natAdd (N + N) (Fin.castAdd N i)).val = _
  dsimp only [swap24Nat]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private lemma swap24Equiv_symm_nn (N : ℕ) (i : Fin N) :
    (swap24Equiv N).symm (Fin.natAdd (N + N) (Fin.natAdd N i)) =
      Fin.castAdd (N + N) (Fin.natAdd N i) := by
  apply Fin.ext
  change swap24Nat N (Fin.natAdd (N + N) (Fin.natAdd N i)).val = _
  dsimp only [swap24Nat]; simp only [Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> omega

private def rawProj (R : Type*) [Semiring R] (N : ℕ) :
    Matrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) R :=
  Matrix.finBlockDiag (stdScalarProj R (N + N) N)
    (Matrix.finBlockDiag (0 : Matrix (Fin N) (Fin N) R) (1 : Matrix (Fin N) (Fin N) R))

private lemma rawProj_apply (R : Type*) [Semiring R] (N : ℕ)
    (r s : Fin ((N + N) + (N + N))) :
    rawProj R N r s =
      if r = s then if r.val < N ∨ N + N + N ≤ r.val then 1 else 0 else 0 := by
  refine Fin.addCases (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s)
    (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s) r
  · simp only [rawProj, Matrix.finBlockDiag_castAdd_castAdd, stdScalarProj_apply,
      Fin.val_castAdd, Fin.castAdd_inj]
    by_cases hrs : r' = s'
    · subst hrs; simp only [↓reduceIte]
      have hiff : (r'.val < N) ↔ (r'.val < N ∨ N + N + N ≤ r'.val) :=
        ⟨Or.inl, fun h ↦ h.elim id fun _ ↦ by omega⟩
      exact if_congr hiff rfl rfl
    · simp only [hrs, ↓reduceIte]
  · have hne : Fin.castAdd (N + N) r' ≠ Fin.natAdd (N + N) s' := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [rawProj, Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
  · have hne : Fin.natAdd (N + N) r' ≠ Fin.castAdd (N + N) s' := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp only [rawProj, Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
  · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) s')
      (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) s') r'
    · have hno : ¬ ((Fin.natAdd (N + N) (Fin.castAdd N i)).val < N ∨
          N + N + N ≤ (Fin.natAdd (N + N) (Fin.castAdd N i)).val) := by
        simp only [Fin.val_natAdd, Fin.val_castAdd]; omega
      simp only [rawProj, Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_castAdd_castAdd,
        Matrix.zero_apply, hno, ↓reduceIte, ite_self]
    · have hne : Fin.natAdd (N + N) (Fin.castAdd N i) ≠
          Fin.natAdd (N + N) (Fin.natAdd N l) := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [rawProj, Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_castAdd_natAdd,
        hne, ↓reduceIte]
    · have hne : Fin.natAdd (N + N) (Fin.natAdd N i) ≠
          Fin.natAdd (N + N) (Fin.castAdd N l) := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [rawProj, Matrix.finBlockDiag_natAdd_natAdd, Matrix.finBlockDiag_natAdd_castAdd,
        hne, ↓reduceIte]
    · simp only [rawProj, Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj,
        Fin.val_natAdd]
      by_cases hil : i = l
      · subst hil
        have hpos : N + N + (N + i.val) < N ∨ N + N + N ≤ N + N + (N + i.val) :=
          Or.inr (by omega)
        simp only [hpos, ↓reduceIte]
      · simp only [hil, ↓reduceIte]

private lemma rawProj_submatrix_swap24 (R : Type*) [Semiring R] (N : ℕ) :
    (rawProj R N).submatrix (swap24Equiv N).symm (swap24Equiv N).symm =
      stdScalarProj R ((N + N) + (N + N)) (N + N) := by
  have hcond : ∀ a : Fin ((N + N) + (N + N)),
      a.val < N + N ↔
        (((swap24Equiv N).symm a).val < N ∨
          N + N + N ≤ ((swap24Equiv N).symm a).val) := fun a ↦ by
    change a.val < N + N ↔ (swap24Nat N a.val < N ∨ N + N + N ≤ swap24Nat N a.val)
    dsimp only [swap24Nat]; split_ifs <;> omega
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, rawProj_apply]
  simp only [stdScalarProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hcond a]
  · have hsym : (swap24Equiv N).symm a ≠ (swap24Equiv N).symm b := fun h ↦
      hab ((swap24Equiv N).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

private lemma finBlockDiag_zero_one_submatrix_cycle (R : Type*) [Semiring R] (N : ℕ) :
    (Matrix.finBlockDiag (0 : Matrix (Fin (N + N)) (Fin (N + N)) R)
      (1 : Matrix (Fin (N + N)) (Fin (N + N)) R)).submatrix
        (cycleBlocksEquiv N).symm (cycleBlocksEquiv N).symm = rawProj R N := by
  have h01 : ∀ r s : Fin ((N + N) + (N + N)),
      Matrix.finBlockDiag (0 : Matrix (Fin (N + N)) (Fin (N + N)) R)
        (1 : Matrix (Fin (N + N)) (Fin (N + N)) R) r s =
      if r = s then if N + N ≤ r.val then 1 else 0 else 0 := fun r s ↦ by
    refine Fin.addCases (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s)
      (fun r' ↦ Fin.addCases (fun s' ↦ ?_) (fun s' ↦ ?_) s) r
    · have hno : ¬ (N + N ≤ (Fin.castAdd (N + N) r').val) := by
        simp only [Fin.val_castAdd]; omega
      simp only [Matrix.finBlockDiag_castAdd_castAdd, Matrix.zero_apply,
        hno, ↓reduceIte, ite_self]
    · have hne : Fin.castAdd (N + N) r' ≠ Fin.natAdd (N + N) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.finBlockDiag_castAdd_natAdd, hne, ↓reduceIte]
    · have hne : Fin.natAdd (N + N) r' ≠ Fin.castAdd (N + N) s' := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [Matrix.finBlockDiag_natAdd_castAdd, hne, ↓reduceIte]
    · simp only [Matrix.finBlockDiag_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj,
        Fin.val_natAdd, Nat.le_add_right, ↓reduceIte]
  have hcond : ∀ a : Fin ((N + N) + (N + N)),
      N + N ≤ ((cycleBlocksEquiv N).symm a).val ↔ (a.val < N ∨ N + N + N ≤ a.val) := fun a ↦ by
    change N + N ≤ cycleBlocksInv N a.val ↔ (a.val < N ∨ N + N + N ≤ a.val)
    dsimp only [cycleBlocksInv]; split_ifs <;> omega
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.submatrix_apply, h01, rawProj_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, hcond a]
  · have hsym : (cycleBlocksEquiv N).symm a ≠ (cycleBlocksEquiv N).symm b := fun h ↦
      hab ((cycleBlocksEquiv N).symm.injective h)
    simp only [hab, hsym, ↓reduceIte]

end IndexExactHelpers

section IndexExactness

variable {I A B : Type*}
  [NonUnitalCStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Exactness at $NK_1(B)$**: $\ker(\delta : NK_1(B) \to NK_0(I)) = \mathrm{im}(NK_1(\pi))$. -/
theorem indexHom_exact_at_nk1 {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (x : NK1 B) :
    indexHom hj hπ hexact x = 0 ↔ ∃ y : NK1 A, NK1.map π y = x := by
  constructor
  · intro hx; revert hx
    refine K1Group.ind (fun {n} u hu ↦ ?_) x
    obtain ⟨w, hw⟩ := exists_unitary_lift_blockDiag_inv hπ u
    obtain ⟨p, hpj, hp, hpfst⟩ := exists_index_proj_lift hj hexact u w hw
    have hk0 : StarProjection.k0OfProj p hp =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) := by
      have hsub : (indexOfLift hj hexact w hw).val = 0 := by
        rw [← indexOfUnitary_eq_of_lift hj hπ hexact w hw]
        exact congrArg Subtype.val hu
      rw [indexOfLift_eq_of_proj hj hexact w hw p hp hpj] at hsub
      exact sub_eq_zero.mp hsub
    obtain ⟨k, v, hv⟩ := exists_unitary_stabilized_of_k0OfProj_eq hp
      (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n) hk0
    let M := (n + n + k) + (n + n + k)
    let Wbig : unitary (CStarMatrix (Fin M) (Fin M) (Unitization ℂ A)) :=
      blockDiagUnitary (blockDiagUnitary w (1 : unitary (CStarMatrix (Fin k) (Fin k) _)))
        (1 : unitary (CStarMatrix (Fin (n + n + k)) (Fin (n + n + k)) _))
    let Z : unitary (CStarMatrix (Fin M) (Fin M) (Unitization ℂ A)) :=
      mapMatrixUnitary M (Unitization.starMap j) v * Wbig
    have hZ_comm : CStarMatrix.ofMatrix.symm Z.val * collectProj1 (Unitization ℂ A) n k *
        (CStarMatrix.ofMatrix.symm Z.val)ᴴ = collectProj1 (Unitization ℂ A) n k := by
      have hW_conj : CStarMatrix.ofMatrix.symm Wbig.val * collectProj1 (Unitization ℂ A) n k *
          (CStarMatrix.ofMatrix.symm Wbig.val)ᴴ =
          (Matrix.finBlockDiag (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) _))
            (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) _)).map (Unitization.starMap j) := by
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, hpj,
          Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _),
          Matrix.map_zero (Unitization.starMap j) (map_zero _)]
        change Matrix.finBlockDiag (Matrix.finBlockDiag _ 1) 1 *
            Matrix.finBlockDiag (Matrix.finBlockDiag _ 1) 0 *
            (Matrix.finBlockDiag (Matrix.finBlockDiag _ 1) 1)ᴴ = _
        rw [Matrix.conjTranspose_finBlockDiag, Matrix.conjTranspose_finBlockDiag,
          Matrix.conjTranspose_one, Matrix.conjTranspose_one,
          Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul,
          Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul]
        simp
      have hv_map : (CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j) *
          (Matrix.finBlockDiag (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) _))
            (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) _)).map (Unitization.starMap j) *
          ((CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j))ᴴ =
          collectProj1 (Unitization ℂ A) n k := by
        have h := congrArg (fun X ↦ X.map (Unitization.starMap j)) hv
        rw [Matrix.map_mul, Matrix.map_mul,
          Matrix.conjTranspose_map (Unitization.starMap j) (map_star _)] at h
        refine h.trans ?_
        dsimp only [collectProj1]
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
          map_stdScalarProj (Unitization.starMap j) (n + n) n,
          Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _),
          Matrix.map_zero (Unitization.starMap j) (map_zero _)]
      have hZ_fac : CStarMatrix.ofMatrix.symm Z.val =
          (CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j) *
            CStarMatrix.ofMatrix.symm Wbig.val := CStarMatrix.ofMatrix_symm_mul _ _
      rw [hZ_fac, Matrix.conjTranspose_mul]
      calc
        (CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j) *
            CStarMatrix.ofMatrix.symm Wbig.val * collectProj1 (Unitization ℂ A) n k *
            ((CStarMatrix.ofMatrix.symm Wbig.val)ᴴ *
              ((CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j))ᴴ)
            = (CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j) *
                (CStarMatrix.ofMatrix.symm Wbig.val * collectProj1 (Unitization ℂ A) n k *
                  (CStarMatrix.ofMatrix.symm Wbig.val)ᴴ) *
                ((CStarMatrix.ofMatrix.symm v.val).map (Unitization.starMap j))ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = collectProj1 (Unitization ℂ A) n k := by rw [hW_conj, hv_map]
    let e := collectEquiv1 n k
    let Z' := reindexUnitary e Z
    have hZ'_comm : CStarMatrix.ofMatrix.symm Z'.val *
          stdScalarProj (Unitization ℂ A) ((n + k) + (n + (n + n + k))) (n + k) *
          (CStarMatrix.ofMatrix.symm Z'.val)ᴴ =
        stdScalarProj (Unitization ℂ A) ((n + k) + (n + (n + n + k))) (n + k) := by
      rw [← collectProj1_submatrix (Unitization ℂ A) n k,
        reindexUnitary_conj_submatrix, hZ_comm]
    obtain ⟨z₁, z₂, hz_eq⟩ := exists_blockDiagUnitary_of_commute_stdScalarProj Z' hZ'_comm
    let c := reindexUnitary e (mapMatrixUnitary M (unitizationFstHom I) v)
    have hc_comm : CStarMatrix.ofMatrix.symm c.val *
          stdScalarProj ℂ ((n + k) + (n + (n + n + k))) (n + k) *
          (CStarMatrix.ofMatrix.symm c.val)ᴴ =
        stdScalarProj ℂ ((n + k) + (n + (n + n + k))) (n + k) := by
      have hv_fst : (CStarMatrix.ofMatrix.symm v.val).map (unitizationFstHom I) *
            collectProj1 ℂ n k *
            ((CStarMatrix.ofMatrix.symm v.val).map (unitizationFstHom I))ᴴ =
          collectProj1 ℂ n k := by
        have h := congrArg (fun X ↦ X.map (unitizationFstHom I)) hv
        rw [Matrix.map_mul, Matrix.map_mul,
          Matrix.conjTranspose_map (unitizationFstHom I) (map_star _)] at h
        have hP_fst : (Matrix.finBlockDiag (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) _))
            (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) _)).map (unitizationFstHom I) =
            collectProj1 ℂ n k := by
          dsimp only [collectProj1]
          rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, hpfst,
            Matrix.map_one (unitizationFstHom I) (map_zero _) (map_one _),
            Matrix.map_zero (unitizationFstHom I) (map_zero _)]
        have hQ_fst : (Matrix.finBlockDiag (Matrix.finBlockDiag
              (stdScalarProj (Unitization ℂ I) (n + n) n) (1 : Matrix (Fin k) (Fin k) _))
            (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) _)).map (unitizationFstHom I) =
            collectProj1 ℂ n k := by
          dsimp only [collectProj1]
          rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
            map_stdScalarProj (unitizationFstHom I) (n + n) n,
            Matrix.map_one (unitizationFstHom I) (map_zero _) (map_one _),
            Matrix.map_zero (unitizationFstHom I) (map_zero _)]
        rw [hP_fst, hQ_fst] at h
        exact h
      rw [← collectProj1_submatrix ℂ n k, reindexUnitary_conj_submatrix]
      exact congrArg (fun X ↦ X.submatrix e.symm e.symm) hv_fst
    obtain ⟨c₁, c₂, hc_eq⟩ := exists_blockDiagUnitary_of_commute_stdScalarProj c hc_comm
    have hz₁_map : mapMatrixUnitary (n + k) (Unitization.starMap π) z₁ =
        mapMatrixUnitary (n + k) (unitizationInlHom B) c₁ *
          blockDiagUnitary u (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ B))) := by
      have hπ_j : (Unitization.starMap π).comp (Unitization.starMap j) =
          (unitizationInlHom B).comp (unitizationFstHom I) := by
        rw [← Unitization.starMap_comp]
        refine StarAlgHom.ext fun y ↦ ?_
        have h0 : π (j y.toProd.2) = 0 := (hexact (j y.toProd.2)).mpr ⟨y.toProd.2, rfl⟩
        ext
        · simp [Unitization.algebraMap_eq_inl]
        · simp [Unitization.algebraMap_eq_inl, h0]
      have hZ'_π : mapMatrixUnitary ((n + k) + (n + (n + n + k))) (Unitization.starMap π) Z' =
          mapMatrixUnitary ((n + k) + (n + (n + n + k))) (unitizationInlHom B) c *
            blockDiagUnitary
              (blockDiagUnitary u (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ B))))
              (blockDiagUnitary u⁻¹
                (1 : unitary (CStarMatrix (Fin (n + n + k)) (Fin (n + n + k))
                  (Unitization ℂ B)))) := by
        have hWbig_π : mapMatrixUnitary M (Unitization.starMap π) Wbig =
            blockDiagUnitary
              (blockDiagUnitary (blockDiagUnitary u u⁻¹)
                (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ B))))
              (1 : unitary (CStarMatrix (Fin (n + n + k)) (Fin (n + n + k))
                (Unitization ℂ B))) := by
          dsimp only [Wbig]
          rw [mapMatrixUnitary_blockDiag, mapMatrixUnitary_blockDiag, map_one, map_one, hw]
        have hWbig'_π : reindexUnitary e (mapMatrixUnitary M (Unitization.starMap π) Wbig) =
            blockDiagUnitary
              (blockDiagUnitary u (1 : unitary (CStarMatrix (Fin k) (Fin k) (Unitization ℂ B))))
              (blockDiagUnitary u⁻¹
                (1 : unitary (CStarMatrix (Fin (n + n + k)) (Fin (n + n + k))
                  (Unitization ℂ B)))) := by
          rw [hWbig_π]
          refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
          refine Fin.addCases (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b)
            (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b) a
          · refine Fin.addCases (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b')
              (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b') a' <;>
              simp only [e, coe_reindexUnitary_apply, collectEquiv1_symm_cc,
                collectEquiv1_symm_cn, blockDiagUnitary_castAdd_castAdd,
                blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
                blockDiagUnitary_natAdd_natAdd]
          · refine Fin.addCases (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b')
              (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b') a' <;>
              simp only [e, coe_reindexUnitary_apply, collectEquiv1_symm_cc,
                collectEquiv1_symm_cn, collectEquiv1_symm_nc, collectEquiv1_symm_nn,
                blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
                blockDiagUnitary_natAdd_castAdd]
          · refine Fin.addCases (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b')
              (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b') a' <;>
              simp only [e, coe_reindexUnitary_apply, collectEquiv1_symm_cc,
                collectEquiv1_symm_cn, collectEquiv1_symm_nc, collectEquiv1_symm_nn,
                blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
                blockDiagUnitary_natAdd_castAdd]
          · refine Fin.addCases (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b')
              (fun i ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) b') a' <;>
              simp only [e, coe_reindexUnitary_apply, collectEquiv1_symm_nc,
                collectEquiv1_symm_nn, blockDiagUnitary_castAdd_castAdd,
                blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
                blockDiagUnitary_natAdd_natAdd]
        have hmap_re : ∀ (φ : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B)
            (X : unitary (CStarMatrix (Fin M) (Fin M) (Unitization ℂ A))),
            mapMatrixUnitary ((n + k) + (n + (n + n + k))) φ (reindexUnitary e X) =
              reindexUnitary e (mapMatrixUnitary M φ X) := fun _ _ ↦
          Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl)
        rw [show Z' = reindexUnitary e Z from rfl, hmap_re, show Z = _ from rfl, map_mul, map_mul,
          hWbig'_π]
        congr 1
        refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
        exact DFunLike.congr_fun hπ_j (v.val (e.symm a) (e.symm b))
      rw [hz_eq, hc_eq, mapMatrixUnitary_blockDiag, mapMatrixUnitary_blockDiag,
        ← blockDiagUnitary_mul] at hZ'_π
      refine Subtype.ext (CStarMatrix.ext fun i l ↦ ?_)
      have h := congrFun (congrFun (congrArg Subtype.val hZ'_π)
        (Fin.castAdd (n + (n + n + k)) i)) (Fin.castAdd (n + (n + n + k)) l)
      simpa only [blockDiagUnitary_castAdd_castAdd] using h
    refine ⟨k1OfUnitary z₁, ?_⟩
    change k1OfUnitary (mapMatrixUnitary (n + k) (Unitization.starMap π) z₁) = k1OfUnitary u
    rw [hz₁_map, k1OfUnitary_mul, k1OfUnitary_blockDiag, k1OfUnitary_one, add_zero]
    have hc₁_zero : k1OfUnitary (mapMatrixUnitary (n + k) (unitizationInlHom B) c₁) = 0 :=
      k1OfUnitary_eq_zero_of_mem_pathComponentOne
        (Unitary.mapStarAlgHom_mem_pathComponentOne
          (matrixMapStarAlgHom (n + k) (unitizationInlHom B))
          (unitary_mem_pathComponentOne_cstarMatrix_complex (n + k) c₁))
    rw [hc₁_zero, zero_add]
  · rintro ⟨y, rfl⟩
    refine K1Group.ind (fun {n} v ↦ ?_) y
    change indexOfUnitary hj hπ hexact (mapMatrixUnitary n (Unitization.starMap π) v) = 0
    have hw : mapMatrixUnitary (n + n) (Unitization.starMap π) (blockDiagUnitary v v⁻¹) =
        blockDiagUnitary (mapMatrixUnitary n (Unitization.starMap π) v)
          (mapMatrixUnitary n (Unitization.starMap π) v)⁻¹ := by
      rw [mapMatrixUnitary_blockDiag, map_inv]
    rw [indexOfUnitary_eq_of_lift hj hπ hexact (blockDiagUnitary v v⁻¹) hw]
    refine Subtype.ext ?_
    have hpj : (stdScalarProj (Unitization ℂ I) (n + n) n).map (Unitization.starMap j) =
        CStarMatrix.ofMatrix.symm (blockDiagUnitary v v⁻¹).val *
          stdScalarProj (Unitization ℂ A) (n + n) n *
          (CStarMatrix.ofMatrix.symm (blockDiagUnitary v v⁻¹).val)ᴴ := by
      rw [map_stdScalarProj (Unitization.starMap j) (n + n) n, ← stdScalarProj_add_finBlockDiag]
      change Matrix.finBlockDiag 1 0 =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm v.val) (CStarMatrix.ofMatrix.symm
            (v⁻¹).val) *
          Matrix.finBlockDiag 1 0 *
          (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm v.val)
            (CStarMatrix.ofMatrix.symm (v⁻¹).val))ᴴ
      rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul,
        Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul]
      have hvr : CStarMatrix.ofMatrix.symm v.val * (CStarMatrix.ofMatrix.symm v.val)ᴴ = 1 := by
        change CStarMatrix.ofMatrix.symm (v.val * star v.val) = CStarMatrix.ofMatrix.symm 1
        exact congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_mul_star_self v)
      rw [hvr]
    rw [indexOfLift_eq_of_proj hj hexact (blockDiagUnitary v v⁻¹) hw
      (stdScalarProj (Unitization ℂ I) (n + n) n) (isStarProjection_stdScalarProj _ _ _) hpj]
    exact sub_self _

/-- **Exactness at $NK_0(I)$**: $\ker(NK_0(j)) = \mathrm{im}(\delta : NK_1(B) \to NK_0(I))$. -/
theorem indexHom_exact_at_nk0 {j : I →⋆ₙₐ[ℂ] A} {π : A →⋆ₙₐ[ℂ] B}
    (hj : Function.Injective j) (hπ : Function.Surjective π)
    (hexact : ∀ a : A, π a = 0 ↔ ∃ x : I, j x = a) (x : NK0 I) :
    NK0.map j x = 0 ↔ ∃ y : NK1 B, indexHom hj hπ hexact y = x := by
  constructor
  · intro hx
    obtain ⟨n, p, hp, hpfst, hx_eq⟩ := exists_normalized_nk0 x
    have hk0A : StarProjection.k0OfProj (stdScalarProj (Unitization ℂ A) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) =
        StarProjection.k0OfProj (p.map (Unitization.starMap j))
          (StarProjection.MatrixProjection.isStarProjection_map_matrix _ hp) := by
      have h0 : StarProjection.OrderedK0.map (Unitization.starMap j) x.val = 0 :=
        congrArg Subtype.val hx
      rw [hx_eq, map_sub, StarProjection.OrderedK0.map_k0OfProj,
        StarProjection.OrderedK0.map_k0OfProj] at h0
      have h2 := k0OfProj_eq_of_eq
        (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap j)
          (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n))
        (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n)
        (map_stdScalarProj (Unitization.starMap j) (n + n) n)
      rw [h2] at h0
      exact (sub_eq_zero.mp h0).symm
    obtain ⟨k, v₀, hv₀⟩ := exists_unitary_stabilized_of_k0OfProj_eq
      (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n)
      (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap j) hp)
      hk0A
    let M₀ := (n + n + k) + (n + n + k)
    let N := (n + k) + (n + n)
    let vPad : unitary (CStarMatrix (Fin (M₀ + (n + n))) (Fin (M₀ + (n + n)))
        (Unitization ℂ A)) :=
      blockDiagUnitary v₀
        (1 : unitary (CStarMatrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ A)))
    let pPad : Matrix (Fin (M₀ + (n + n))) (Fin (M₀ + (n + n))) (Unitization ℂ I) :=
      Matrix.finBlockDiag
        (Matrix.finBlockDiag (Matrix.finBlockDiag p (1 : Matrix (Fin k) (Fin k) _))
          (0 : Matrix (Fin (n + n + k)) (Fin (n + n + k)) _))
        (1 : Matrix (Fin (n + n)) (Fin (n + n)) _)
    let eN := padEquiv n k
    let vN := reindexUnitary eN vPad
    let pN := pPad.submatrix eN.symm eN.symm
    have hpPad_proj : IsStarProjection pPad :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag hp (.one _)) (.zero _))
        (.one _)
    have hpN : IsStarProjection pN := isStarProjection_submatrix_equiv eN.symm hpPad_proj
    have hvN_conj : CStarMatrix.ofMatrix.symm vN.val * stdScalarProj (Unitization ℂ A) (N + N) N *
        (CStarMatrix.ofMatrix.symm vN.val)ᴴ = pN.map (Unitization.starMap j) := by
      have hvPad_conj : CStarMatrix.ofMatrix.symm vPad.val * padProj (Unitization ℂ A) n k *
          (CStarMatrix.ofMatrix.symm vPad.val)ᴴ = pPad.map (Unitization.starMap j) := by
        dsimp only [vPad, padProj, pPad]
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
          Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _),
          Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _),
          Matrix.map_zero (Unitization.starMap j) (map_zero _)]
        change Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm v₀.val) 1 *
            Matrix.finBlockDiag _ 1 *
            (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm v₀.val) 1)ᴴ = _
        rw [Matrix.conjTranspose_finBlockDiag, Matrix.conjTranspose_one,
          Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul, Matrix.mul_one, Matrix.mul_one]
        congr 1
      have hmap : pN.map (Unitization.starMap j) =
          (pPad.map (Unitization.starMap j)).submatrix eN.symm eN.symm := rfl
      rw [hmap, ← hvPad_conj, ← padProj_submatrix (Unitization ℂ A) n k,
        reindexUnitary_conj_submatrix]
    have hpN_fst : pN.map (unitizationFstHom I) = stdScalarProj ℂ (N + N) N := by
      have h1 : pPad.map (unitizationFstHom I) = padProj ℂ n k := by
        dsimp only [pPad, padProj]
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, Matrix.map_finBlockDiag, hpfst,
          Matrix.map_one (unitizationFstHom I) (map_zero _) (map_one _),
          Matrix.map_one (unitizationFstHom I) (map_zero _) (map_one _),
          Matrix.map_zero (unitizationFstHom I) (map_zero _)]
      have h2 : pN.map (unitizationFstHom I) =
          (pPad.map (unitizationFstHom I)).submatrix eN.symm eN.symm := rfl
      rw [h2, h1, padProj_submatrix ℂ n k]
    have hvN_π_comm : CStarMatrix.ofMatrix.symm
          (mapMatrixUnitary (N + N) (Unitization.starMap π) vN).val *
          stdScalarProj (Unitization ℂ B) (N + N) N *
          (CStarMatrix.ofMatrix.symm
            (mapMatrixUnitary (N + N) (Unitization.starMap π) vN).val)ᴴ =
        stdScalarProj (Unitization ℂ B) (N + N) N := by
      have h := congrArg (fun X ↦ X.map (Unitization.starMap π)) hvN_conj
      rw [Matrix.map_mul, Matrix.map_mul,
        Matrix.conjTranspose_map (Unitization.starMap π) (map_star _),
        map_stdScalarProj (Unitization.starMap π) (N + N) N] at h
      refine h.trans ?_
      have hπ_j : (Unitization.starMap π).comp (Unitization.starMap j) =
          (unitizationInlHom B).comp (unitizationFstHom I) := by
        rw [← Unitization.starMap_comp]
        refine StarAlgHom.ext fun y ↦ ?_
        have h0 : π (j y.toProd.2) = 0 := (hexact (j y.toProd.2)).mpr ⟨y.toProd.2, rfl⟩
        ext
        · simp [Unitization.algebraMap_eq_inl]
        · simp [Unitization.algebraMap_eq_inl, h0]
      have hcomp : (pN.map (Unitization.starMap j)).map (Unitization.starMap π) =
          (pN.map (unitizationFstHom I)).map (unitizationInlHom B) := by
        rw [Matrix.map_map, Matrix.map_map]
        exact Matrix.ext fun a b ↦ DFunLike.congr_fun hπ_j (pN a b)
      rw [hcomp, hpN_fst, map_stdScalarProj (unitizationInlHom B) (N + N) N]
    obtain ⟨u₁, u₂, hu_eq⟩ :=
      exists_blockDiagUnitary_of_commute_stdScalarProj _ hvN_π_comm
    let sw := swapBlocksEquiv N
    let vSw : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ A)) :=
      reindexUnitary sw vN⁻¹
    let τ := cycleBlocksEquiv N
    let σ := swap24Equiv N
    let A₁ : unitary (CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N)))
          (Unitization ℂ A)) :=
      blockDiagUnitary vN (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) _))
    let A₂ : unitary (CStarMatrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N)))
          (Unitization ℂ A)) :=
      reindexUnitary τ (blockDiagUnitary vSw
        (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) _)))
    let W := reindexUnitary σ (A₁ * A₂)
    let uBig : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ B)) :=
      blockDiagUnitary u₁ (1 : unitary (CStarMatrix (Fin N) (Fin N) (Unitization ℂ B)))
    have hW_π : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) W =
        blockDiagUnitary uBig uBig⁻¹ := by
      have hvSw_π : mapMatrixUnitary (N + N) (Unitization.starMap π) vSw =
          blockDiagUnitary u₂⁻¹ u₁⁻¹ := by
        refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
        have hinv : mapMatrixUnitary (N + N) (Unitization.starMap π) vN⁻¹ =
            blockDiagUnitary u₁⁻¹ u₂⁻¹ := by
          rw [map_inv, hu_eq, ← blockDiagUnitary_inv]
        have h := congrFun (congrFun (congrArg Subtype.val hinv) (sw.symm a)) (sw.symm b)
        change (mapMatrixUnitary (N + N) (Unitization.starMap π) vN⁻¹).val
            (sw.symm a) (sw.symm b) = _
        rw [h]
        refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b)
          (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b) a <;>
          simp only [sw, swapBlocksEquiv_symm_cast, swapBlocksEquiv_symm_nat,
            blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
            blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]
      have hA₁_π : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) A₁ =
          blockDiagUnitary (blockDiagUnitary u₁ u₂)
            (blockDiagUnitary (1 : unitary (CStarMatrix (Fin N) (Fin N) _))
              (1 : unitary (CStarMatrix (Fin N) (Fin N) _))) := by
        dsimp only [A₁]
        rw [mapMatrixUnitary_blockDiag, hu_eq, map_one, blockDiagUnitary_one_one]
      have hA₂_π : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) A₂ =
          blockDiagUnitary
            (blockDiagUnitary (1 : unitary (CStarMatrix (Fin N) (Fin N) _)) u₂⁻¹)
            (blockDiagUnitary u₁⁻¹ (1 : unitary (CStarMatrix (Fin N) (Fin N) _))) := by
        have hA₂_re : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) A₂ =
            reindexUnitary τ (blockDiagUnitary (blockDiagUnitary u₂⁻¹ u₁⁻¹)
              (blockDiagUnitary (1 : unitary (CStarMatrix (Fin N) (Fin N) _))
                (1 : unitary (CStarMatrix (Fin N) (Fin N) _)))) := by
          dsimp only [A₂]
          have h1 : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π)
              (reindexUnitary τ (blockDiagUnitary vSw
                (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) _)))) =
              reindexUnitary τ (mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π)
                (blockDiagUnitary vSw
                  (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) _)))) :=
            Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl)
          rw [h1, mapMatrixUnitary_blockDiag, hvSw_π, map_one, blockDiagUnitary_one_one]
        rw [hA₂_re]
        refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
        refine Fin.addCases (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b)
          (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b) a
        · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
            (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
            simp only [τ, coe_reindexUnitary_apply, cycleBlocksEquiv_symm_cc,
              cycleBlocksEquiv_symm_cn, blockDiagUnitary_castAdd_castAdd,
              blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
              blockDiagUnitary_natAdd_natAdd]
        · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
            (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
            simp only [τ, coe_reindexUnitary_apply, cycleBlocksEquiv_symm_cc,
              cycleBlocksEquiv_symm_cn, cycleBlocksEquiv_symm_nc, cycleBlocksEquiv_symm_nn,
              blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
              blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]
        · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
            (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
            simp only [τ, coe_reindexUnitary_apply, cycleBlocksEquiv_symm_cc,
              cycleBlocksEquiv_symm_cn, cycleBlocksEquiv_symm_nc, cycleBlocksEquiv_symm_nn,
              blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
              blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]
        · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
            (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
            simp only [τ, coe_reindexUnitary_apply, cycleBlocksEquiv_symm_nc,
              cycleBlocksEquiv_symm_nn, blockDiagUnitary_castAdd_castAdd,
              blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
              blockDiagUnitary_natAdd_natAdd]
      have hprod : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) (A₁ * A₂) =
          blockDiagUnitary (blockDiagUnitary u₁ (1 : unitary (CStarMatrix (Fin N) (Fin N) _)))
            (blockDiagUnitary u₁⁻¹ (1 : unitary (CStarMatrix (Fin N) (Fin N) _))) := by
        rw [map_mul, hA₁_π, hA₂_π, ← blockDiagUnitary_mul, ← blockDiagUnitary_mul,
          ← blockDiagUnitary_mul, mul_one, mul_inv_cancel, one_mul, mul_one]
      have hW_re : mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) W =
          reindexUnitary σ
            (mapMatrixUnitary ((N + N) + (N + N)) (Unitization.starMap π) (A₁ * A₂)) :=
        Subtype.ext (CStarMatrix.ext fun _ _ ↦ rfl)
      rw [hW_re, hprod]
      refine Subtype.ext (CStarMatrix.ext fun a b ↦ ?_)
      dsimp only [uBig]
      rw [← blockDiagUnitary_inv, inv_one]
      refine Fin.addCases (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b)
        (fun a' ↦ Fin.addCases (fun b' ↦ ?_) (fun b' ↦ ?_) b) a
      · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
          (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
          simp only [σ, coe_reindexUnitary_apply, swap24Equiv_symm_cc, swap24Equiv_symm_cn,
            blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
            blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]
      · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
          (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
          simp only [σ, coe_reindexUnitary_apply, swap24Equiv_symm_cc, swap24Equiv_symm_cn,
            swap24Equiv_symm_nc, swap24Equiv_symm_nn, blockDiagUnitary_castAdd_castAdd,
            blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
            blockDiagUnitary_natAdd_natAdd]
      · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
          (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
          simp only [σ, coe_reindexUnitary_apply, swap24Equiv_symm_cc, swap24Equiv_symm_cn,
            swap24Equiv_symm_nc, swap24Equiv_symm_nn, blockDiagUnitary_castAdd_castAdd,
            blockDiagUnitary_castAdd_natAdd, blockDiagUnitary_natAdd_castAdd,
            blockDiagUnitary_natAdd_natAdd]
      · refine Fin.addCases (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b')
          (fun i ↦ Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b') a' <;>
          simp only [σ, coe_reindexUnitary_apply, swap24Equiv_symm_nc, swap24Equiv_symm_nn,
            blockDiagUnitary_castAdd_castAdd, blockDiagUnitary_castAdd_natAdd,
            blockDiagUnitary_natAdd_castAdd, blockDiagUnitary_natAdd_natAdd]
    have hA₂_comm : CStarMatrix.ofMatrix.symm A₂.val * rawProj (Unitization ℂ A) N *
        (CStarMatrix.ofMatrix.symm A₂.val)ᴴ = rawProj (Unitization ℂ A) N := by
      have hbase : CStarMatrix.ofMatrix.symm (blockDiagUnitary vSw
              (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ A)))).val *
            Matrix.finBlockDiag (0 : Matrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ A))
              (1 : Matrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ A)) *
            (CStarMatrix.ofMatrix.symm (blockDiagUnitary vSw
              (1 : unitary (CStarMatrix (Fin (N + N)) (Fin (N + N)) (Unitization ℂ A)))).val)ᴴ =
          Matrix.finBlockDiag 0 1 := by
        change Matrix.finBlockDiag _ 1 * Matrix.finBlockDiag 0 1 *
          (Matrix.finBlockDiag _ 1)ᴴ = _
        rw [Matrix.conjTranspose_finBlockDiag, Matrix.conjTranspose_one,
          Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.mul_one, Matrix.mul_one]
      rw [← finBlockDiag_zero_one_submatrix_cycle (Unitization ℂ A) N,
        reindexUnitary_conj_submatrix, hbase]
    let pRaw : Matrix (Fin ((N + N) + (N + N))) (Fin ((N + N) + (N + N))) (Unitization ℂ I) :=
      Matrix.finBlockDiag pN
        (Matrix.finBlockDiag (0 : Matrix (Fin N) (Fin N) _) (1 : Matrix (Fin N) (Fin N) _))
    let pBig := pRaw.submatrix σ.symm σ.symm
    have hpRaw_proj : IsStarProjection pRaw :=
      StarProjection.MatrixProjection.isStarProjection_finBlockDiag hpN
        (StarProjection.MatrixProjection.isStarProjection_finBlockDiag (.zero _) (.one _))
    have hpBig_proj : IsStarProjection pBig := isStarProjection_submatrix_equiv σ.symm hpRaw_proj
    have hpBig_j : pBig.map (Unitization.starMap j) =
        CStarMatrix.ofMatrix.symm W.val *
          stdScalarProj (Unitization ℂ A) ((N + N) + (N + N)) (N + N) *
          (CStarMatrix.ofMatrix.symm W.val)ᴴ := by
      have hraw : pRaw.map (Unitization.starMap j) =
          CStarMatrix.ofMatrix.symm (A₁ * A₂).val * rawProj (Unitization ℂ A) N *
            (CStarMatrix.ofMatrix.symm (A₁ * A₂).val)ᴴ := by
        have hfac : CStarMatrix.ofMatrix.symm (A₁ * A₂).val =
            CStarMatrix.ofMatrix.symm A₁.val * CStarMatrix.ofMatrix.symm A₂.val :=
          CStarMatrix.ofMatrix_symm_mul _ _
        rw [hfac, Matrix.conjTranspose_mul]
        have hstep : CStarMatrix.ofMatrix.symm A₁.val * CStarMatrix.ofMatrix.symm A₂.val *
              rawProj (Unitization ℂ A) N *
              ((CStarMatrix.ofMatrix.symm A₂.val)ᴴ * (CStarMatrix.ofMatrix.symm A₁.val)ᴴ) =
            CStarMatrix.ofMatrix.symm A₁.val * rawProj (Unitization ℂ A) N *
              (CStarMatrix.ofMatrix.symm A₁.val)ᴴ := by
          calc
            _ = CStarMatrix.ofMatrix.symm A₁.val *
                  (CStarMatrix.ofMatrix.symm A₂.val * rawProj (Unitization ℂ A) N *
                    (CStarMatrix.ofMatrix.symm A₂.val)ᴴ) *
                  (CStarMatrix.ofMatrix.symm A₁.val)ᴴ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hA₂_comm]
        rw [hstep]
        dsimp only [pRaw, rawProj, A₁]
        rw [Matrix.map_finBlockDiag, Matrix.map_finBlockDiag,
          Matrix.map_zero (Unitization.starMap j) (map_zero _),
          Matrix.map_one (Unitization.starMap j) (map_zero _) (map_one _)]
        change Matrix.finBlockDiag (pN.map (Unitization.starMap j)) _ =
          Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm vN.val) 1 *
            Matrix.finBlockDiag _ _ *
            (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm vN.val) 1)ᴴ
        rw [Matrix.conjTranspose_finBlockDiag, Matrix.conjTranspose_one,
          Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul, Matrix.one_mul, Matrix.mul_one,
          hvN_conj]
      have hmap : pBig.map (Unitization.starMap j) =
          (pRaw.map (Unitization.starMap j)).submatrix σ.symm σ.symm := rfl
      rw [hmap, hraw, ← rawProj_submatrix_swap24 (Unitization ℂ A) N,
        reindexUnitary_conj_submatrix]
    refine ⟨k1OfUnitary uBig, ?_⟩
    rw [indexHom_k1OfUnitary, indexOfUnitary_eq_of_lift hj hπ hexact W hW_π]
    refine Subtype.ext ?_
    rw [indexOfLift_eq_of_proj hj hexact W hW_π pBig hpBig_proj hpBig_j, hx_eq,
      k0OfProj_submatrix_equiv σ.symm hpRaw_proj]
    have hP_big : StarProjection.k0OfProj
          (stdScalarProj (Unitization ℂ I) ((N + N) + (N + N)) (N + N))
          (isStarProjection_stdScalarProj _ _ _) =
        StarProjection.k0OfProj (rawProj (Unitization ℂ I) N)
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (isStarProjection_stdScalarProj _ _ _)
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
              (.zero _) (.one _))) := by
      exact (k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _)
        (rawProj_submatrix_swap24 (Unitization ℂ I) N)).symm.trans
        (k0OfProj_submatrix_equiv σ.symm _)
    rw [hP_big]
    have hadd_p : StarProjection.k0OfProj pRaw hpRaw_proj =
        StarProjection.k0OfProj pN hpN +
          StarProjection.k0OfProj (1 : Matrix (Fin N) (Fin N) (Unitization ℂ I)) (.one _) := by
      change StarProjection.toOrderedK0
        (StarProjection.ProjectionMonoid.ofProj pN hpN +
          (StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin N) (Fin N) _) (.zero _) +
            StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin N) (Fin N) _) (.one _))) = _
      simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]
    have hadd_P : StarProjection.k0OfProj (rawProj (Unitization ℂ I) N)
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (isStarProjection_stdScalarProj _ _ _)
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag (.zero _) (.one _))) =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (N + N) N)
          (isStarProjection_stdScalarProj _ _ _) +
          StarProjection.k0OfProj (1 : Matrix (Fin N) (Fin N) (Unitization ℂ I)) (.one _) := by
      change StarProjection.toOrderedK0
        (StarProjection.ProjectionMonoid.ofProj (stdScalarProj (Unitization ℂ I) (N + N) N)
            (isStarProjection_stdScalarProj (Unitization ℂ I) (N + N) N) +
          (StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin N) (Fin N) _) (.zero _) +
            StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin N) (Fin N) _) (.one _))) = _
      simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]
    rw [hadd_p, hadd_P, add_sub_add_right_eq_sub, k0OfProj_submatrix_equiv eN.symm hpPad_proj]
    have hPN : StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (N + N) N)
          (isStarProjection_stdScalarProj _ _ _) =
        StarProjection.k0OfProj (padProj (Unitization ℂ I) n k)
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
              (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
                (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)) (.one _)) := by
      exact (k0OfProj_eq_of_eq _ (isStarProjection_stdScalarProj _ _ _)
        (padProj_submatrix (Unitization ℂ I) n k)).symm.trans
        (k0OfProj_submatrix_equiv eN.symm _)
    rw [hPN]
    have hpPad_k0 : StarProjection.k0OfProj pPad hpPad_proj =
        StarProjection.k0OfProj p hp +
          StarProjection.k0OfProj (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)) (.one _) +
          StarProjection.k0OfProj (1 : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I))
            (.one _) := by
      change StarProjection.toOrderedK0
        (((StarProjection.ProjectionMonoid.ofProj p hp +
            StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) _) (.one _)) +
            StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin (n + n + k))
              (Fin (n + n + k)) _) (.zero _)) +
          StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin (n + n)) (Fin (n + n)) _)
            (.one _)) = _
      simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]
    have hqPad_k0 : StarProjection.k0OfProj (padProj (Unitization ℂ I) n k)
          (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
            (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
              (StarProjection.MatrixProjection.isStarProjection_finBlockDiag
                (isStarProjection_stdScalarProj _ _ _) (.one _)) (.zero _)) (.one _)) =
        StarProjection.k0OfProj (stdScalarProj (Unitization ℂ I) (n + n) n)
          (isStarProjection_stdScalarProj _ _ _) +
          StarProjection.k0OfProj (1 : Matrix (Fin k) (Fin k) (Unitization ℂ I)) (.one _) +
          StarProjection.k0OfProj (1 : Matrix (Fin (n + n)) (Fin (n + n)) (Unitization ℂ I))
            (.one _) := by
      change StarProjection.toOrderedK0
        (((StarProjection.ProjectionMonoid.ofProj (stdScalarProj (Unitization ℂ I) (n + n) n)
              (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n) +
            StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin k) (Fin k) _) (.one _)) +
            StarProjection.ProjectionMonoid.ofProj (0 : Matrix (Fin (n + n + k))
              (Fin (n + n + k)) _) (.zero _)) +
          StarProjection.ProjectionMonoid.ofProj (1 : Matrix (Fin (n + n)) (Fin (n + n)) _)
            (.one _)) = _
      simp [StarProjection.ProjectionMonoid.ofProj_zero, StarProjection.k0OfProj_def]
    rw [hpPad_k0, hqPad_k0]
    abel
  · rintro ⟨y, rfl⟩
    refine K1Group.ind (fun {n} u ↦ ?_) y
    rw [indexHom_k1OfUnitary]
    obtain ⟨w, hw⟩ := exists_unitary_lift_blockDiag_inv hπ u
    obtain ⟨p, hpj, hp, _⟩ := exists_index_proj_lift hj hexact u w hw
    rw [indexOfUnitary_eq_of_lift hj hπ hexact w hw]
    refine Subtype.ext ?_
    change StarProjection.OrderedK0.map (Unitization.starMap j) (indexOfLift hj hexact w hw).val = 0
    rw [indexOfLift_eq_of_proj hj hexact w hw p hp hpj, map_sub,
      StarProjection.OrderedK0.map_k0OfProj, StarProjection.OrderedK0.map_k0OfProj]
    have h1 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap j) hp)
      (isStarProj_unitary_conj w (isStarProjection_stdScalarProj _ _ _)) hpj
    have h2 := k0OfProj_eq_of_eq
      (StarProjection.MatrixProjection.isStarProjection_map_matrix (Unitization.starMap j)
        (isStarProjection_stdScalarProj (Unitization ℂ I) (n + n) n))
      (isStarProjection_stdScalarProj (Unitization ℂ A) (n + n) n)
      (map_stdScalarProj (Unitization.starMap j) (n + n) n)
    rw [h1, h2, k0OfProj_unitary_conj w (isStarProjection_stdScalarProj _ _ _), sub_self]

end IndexExactness

end CStarAlgebra
