module

public import PaperLib.Combinatorics.CentralSet.OrderedProduct

/-!
# Combinatorial Words, Combinatorial J Sets, and C Sets in Arbitrary Semigroups

This module develops combinatorial words $x(m, a, t, f)$, combinatorial $J$ sets, and
combinatorial $C$ sets in arbitrary semigroups (without requiring identities or commutativity),
building on `PaperLib.Combinatorics.CentralSet.OrderedProduct`:

1. **Combinatorial words (`Semigroup.combinatorialWord`)**: $x(m, a, t, f) =
   \bigl(\prod_{i=1}^m a(i) f(t_i)\bigr) a(m+1)$ for $m \in \mathbb{N}^+$,
   $a \in S^{m+1}$, $t \in \mathcal{J}_m$, and $f : \mathbb{N}^+ \to S$, with coefficient
   splicing `Semigroup.spliceCoeffs`, word concatenation
   (`Semigroup.combinatorialWord_mul_combinatorialWord`), left/right multiplication
   (`Semigroup.mul_combinatorialWord`, `Semigroup.combinatorialWord_mul`), homomorphism
   preservation (`MulHom.map_combinatorialWord`), additive evaluation
   (`Semigroup.toAdd_combinatorialWord`), and index-shift equivalences
   (`Semigroup.pnatSeqEquivNatSeq`, `Semigroup.increasingTupleEquivNat`).
2. **Combinatorial $J$ sets (`Semigroup.IsJSet`)**: upward closure, nonemptiness, `Set.univ`,
   `∅`, invariance under left/right translation images and preimages, preservation under surjective
   semigroup homomorphisms, and zero-based equivalence `Semigroup.isJSet_iff_nat`.
3. **Combinatorial $C$ sets (`Semigroup.IsCSet`)**: chained combinatorial word configurations,
   upward closure, $C \implies J$ (`Semigroup.IsCSet.isJSet`), nonemptiness, `Set.univ`, `∅`,
   surjective homomorphism preservation, and zero-based equivalence `Semigroup.isCSet_iff_nat`.

## Main declarations

- `Semigroup.combinatorialWord`, `Semigroup.combinatorialWord_def`,
  `Semigroup.combinatorialWord_one`, `Semigroup.spliceCoeffs`, `Semigroup.spliceCoeffs_lt`,
  `Semigroup.spliceCoeffs_eq`, `Semigroup.spliceCoeffs_gt`, `Semigroup.spliceCoeffs_last`,
  `Semigroup.combinatorialWord_mul_combinatorialWord`, `Semigroup.mul_combinatorialWord`,
  `Semigroup.combinatorialWord_mul`, `MulHom.map_combinatorialWord`,
  `Semigroup.toAdd_combinatorialWord`, `Semigroup.pnatSeqEquivNatSeq`,
  `Semigroup.increasingTupleEquivNat`: combinatorial words and index-shift equivalences.
- `Semigroup.IsJSet`, `Semigroup.isJSet_def`, `Semigroup.isJSet_iff`, `Semigroup.IsJSet.mono`,
  `Semigroup.IsJSet.nonempty`, `Semigroup.isJSet_univ`, `Semigroup.not_isJSet_empty`,
  `Semigroup.IsJSet.mul_left_image`, `Semigroup.IsJSet.mul_right_image`,
  `Semigroup.IsJSet.of_mul_left_preimage`, `Semigroup.IsJSet.of_mul_right_preimage`,
  `Semigroup.IsJSet.map_surjective`, `Semigroup.isJSet_iff_nat`: combinatorial $J$ sets.
- `Semigroup.IsCSet`, `Semigroup.isCSet_def`, `Semigroup.isCSet_iff`, `Semigroup.IsCSet.mono`,
  `Semigroup.IsCSet.isJSet`, `Semigroup.IsCSet.nonempty`, `Semigroup.isCSet_univ`,
  `Semigroup.not_isCSet_empty`, `Semigroup.IsCSet.map_surjective`,
  `Semigroup.isCSet_iff_nat`: combinatorial $C$ sets.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

namespace Semigroup

/-! ### 1. Combinatorial Words $x(m, a, t, f)$ and Basic Identities -/

section CombWord
variable {S : Type*}

/-- The combinatorial word $x(m, a, t, f) = \bigl(\prod_{i=1}^m a(i) f(t_i)\bigr) a(m+1)$ in a
semigroup $S$, where $m \in \mathbb{N}^+$, $a \in S^{m+1}$, $t \in \mathcal{J}_m$, and
$f : \mathbb{N}^+ \to S$. -/
@[expose] def combinatorialWord [Semigroup S] (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S)
    (t : IncreasingTuple m) (f : ℕ+ → S) : S :=
  (finProd m fun i ↦ a i.castSucc * f (t i)) * a (Fin.last (m : ℕ))

theorem combinatorialWord_def [Semigroup S] (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S)
    (t : IncreasingTuple m) (f : ℕ+ → S) :
    combinatorialWord m a t f =
      (finProd m fun i ↦ a i.castSucc * f (t i)) * a (Fin.last (m : ℕ)) := rfl

@[simp, grind =] theorem combinatorialWord_one [Semigroup S] (a : Fin (((1 : ℕ+) : ℕ) + 1) → S)
    (t : IncreasingTuple 1) (f : ℕ+ → S) :
    combinatorialWord 1 a t f = a ⟨0, Nat.succ_pos _⟩ * f (t ⟨0, (1 : ℕ+).pos⟩) *
      a (Fin.last ((1 : ℕ+) : ℕ)) := by rw [combinatorialWord_def, finProd_one]; rfl

/-- Coefficient splicing of `a₁ : Fin (m₁ + 1) → S` and `a₂ : Fin (m₂ + 1) → S`, replacing the
boundary pair `a₁ (Fin.last m₁)` and `a₂ 0` by their product `a₁ (Fin.last m₁) * a₂ 0`. -/
@[expose] def spliceCoeffs [Mul S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S)
    (k : Fin (((m₁ + m₂ : ℕ+) : ℕ) + 1)) : S :=
  if hlt : (k : ℕ) < (m₁ : ℕ) then a₁ ⟨k, Nat.lt_succ_of_lt hlt⟩
  else if (k : ℕ) = (m₁ : ℕ) then a₁ (Fin.last (m₁ : ℕ)) * a₂ 0
  else a₂ ⟨(k : ℕ) - (m₁ : ℕ), by have hk : (k : ℕ) < (m₁ : ℕ) + (m₂ : ℕ) + 1 := k.isLt; omega⟩

theorem spliceCoeffs_lt [Mul S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S)
    {k : Fin (((m₁ + m₂ : ℕ+) : ℕ) + 1)} (hk : (k : ℕ) < (m₁ : ℕ)) :
    spliceCoeffs a₁ a₂ k = a₁ ⟨k, Nat.lt_succ_of_lt hk⟩ := dite_eq_left hk

theorem spliceCoeffs_eq [Mul S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S)
    {k : Fin (((m₁ + m₂ : ℕ+) : ℕ) + 1)} (hk : (k : ℕ) = (m₁ : ℕ)) :
    spliceCoeffs a₁ a₂ k = a₁ (Fin.last (m₁ : ℕ)) * a₂ 0 := by simp [spliceCoeffs, hk]

theorem spliceCoeffs_gt [Mul S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S)
    {k : Fin (((m₁ + m₂ : ℕ+) : ℕ) + 1)} (hk : (m₁ : ℕ) < (k : ℕ)) :
    spliceCoeffs a₁ a₂ k = a₂ ⟨(k : ℕ) - (m₁ : ℕ), by
      have hkl : (k : ℕ) < (m₁ : ℕ) + (m₂ : ℕ) + 1 := k.isLt; omega⟩ := by
  have h1 : ¬ (k : ℕ) < (m₁ : ℕ) := by omega
  have h2 : ¬ (k : ℕ) = (m₁ : ℕ) := by omega
  rw [spliceCoeffs, dite_eq_right h1, ite_eq_right h2]

theorem spliceCoeffs_last [Mul S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S) :
    spliceCoeffs a₁ a₂ (Fin.last ((m₁ + m₂ : ℕ+) : ℕ)) = a₂ (Fin.last (m₂ : ℕ)) := by
  have hm₂ : 0 < (m₂ : ℕ) := m₂.pos
  have hk : (m₁ : ℕ) < ((Fin.last ((m₁ + m₂ : ℕ+) : ℕ) : Fin (((m₁ + m₂ : ℕ+) : ℕ) + 1)) : ℕ) := by
    simp only [Fin.val_last, PNat.add_coe]; omega
  rw [spliceCoeffs_gt a₁ a₂ hk]; congr 1; exact Fin.ext (by simp [PNat.add_coe])

/-- Concatenation of two combinatorial words with strictly separated tuples `t₁.last < t₂.first`
is again a combinatorial word with spliced coefficients and appended tuple. -/
theorem combinatorialWord_mul_combinatorialWord [Semigroup S] {m₁ m₂ : ℕ+}
    (a₁ : Fin ((m₁ : ℕ) + 1) → S) (a₂ : Fin ((m₂ : ℕ) + 1) → S)
    (t₁ : IncreasingTuple m₁) (t₂ : IncreasingTuple m₂)
    (h : t₁.last < t₂.first) (f : ℕ+ → S) :
    combinatorialWord m₁ a₁ t₁ f * combinatorialWord m₂ a₂ t₂ f =
      combinatorialWord (m₁ + m₂) (spliceCoeffs a₁ a₂) (t₁.append t₂ h) f := by
  rw [combinatorialWord_def, combinatorialWord_def, combinatorialWord_def, finProd_append,
    spliceCoeffs_last]
  have hL : (fun i : Fin (m₁ : ℕ) ↦
      spliceCoeffs a₁ a₂ ((Fin.castAdd (m₂ : ℕ) i).cast (PNat.add_coe m₁ m₂).symm).castSucc *
        f ((t₁.append t₂ h) ((Fin.castAdd (m₂ : ℕ) i).cast (PNat.add_coe m₁ m₂).symm))) =
      (fun i : Fin (m₁ : ℕ) ↦ a₁ i.castSucc * f (t₁ i)) := funext fun i ↦ by
    rw [IncreasingTuple.append_castAdd, spliceCoeffs_lt _ _ (by simp [i.isLt])]; rfl
  rw [hL]
  cases m₂ using PNat.recOn with
  | one =>
    rw [finProd_one, finProd_one]
    have h0 : spliceCoeffs a₁ a₂
        ((Fin.natAdd (m₁ : ℕ) ⟨0, (1 : ℕ+).pos⟩).cast (PNat.add_coe m₁ 1).symm).castSucc =
        a₁ (Fin.last (m₁ : ℕ)) * a₂ 0 := spliceCoeffs_eq a₁ a₂ (by simp)
    have hc : (⟨0, (1 : ℕ+).pos⟩ : Fin ((1 : ℕ+) : ℕ)).castSucc = 0 := Fin.ext rfl
    rw [IncreasingTuple.append_natAdd, h0, hc]; simp only [mul_assoc]
  | succ n₂ =>
    rw [finProd_succ, finProd_succ]
    have hlen : ((n₂ + 1 : ℕ+) : ℕ) = (n₂ : ℕ) + 1 := by simp [PNat.add_coe]
    have h0 : spliceCoeffs a₁ a₂
        ((Fin.natAdd (m₁ : ℕ) (Fin.cast hlen.symm 0)).cast
          (PNat.add_coe m₁ (n₂ + 1)).symm).castSucc = a₁ (Fin.last (m₁ : ℕ)) * a₂ 0 :=
      spliceCoeffs_eq a₁ a₂ (by simp)
    have hR : (fun j : Fin (n₂ : ℕ) ↦
        spliceCoeffs a₁ a₂
          ((Fin.natAdd (m₁ : ℕ) (Fin.cast hlen.symm j.succ)).cast
            (PNat.add_coe m₁ (n₂ + 1)).symm).castSucc *
          f ((t₁.append t₂ h) ((Fin.natAdd (m₁ : ℕ) (Fin.cast hlen.symm j.succ)).cast
              (PNat.add_coe m₁ (n₂ + 1)).symm))) =
        (fun j : Fin (n₂ : ℕ) ↦
          a₂ (Fin.cast hlen.symm j.succ).castSucc * f (t₂ (Fin.cast hlen.symm j.succ))) :=
      funext fun j ↦ by
        rw [IncreasingTuple.append_natAdd]
        have hgt : (m₁ : ℕ) < ((Fin.natAdd (m₁ : ℕ) (Fin.cast hlen.symm j.succ)).cast
            (PNat.add_coe m₁ (n₂ + 1)).symm).castSucc.val := by simp
        rw [spliceCoeffs_gt a₁ a₂ hgt]; congr 2; exact Fin.ext (by simp)
    have h0' : (Fin.cast hlen.symm (0 : Fin ((n₂ : ℕ) + 1))).castSucc = 0 := Fin.ext rfl
    rw [IncreasingTuple.append_natAdd, h0, hR, h0']; simp only [mul_assoc]

/-- Left multiplication of a combinatorial word modifies only its initial coefficient `a 0`. -/
theorem mul_combinatorialWord [Semigroup S] (s : S) (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S)
    (t : IncreasingTuple m) (f : ℕ+ → S) :
    s * combinatorialWord m a t f = combinatorialWord m (Function.update a 0 (s * a 0)) t f := by
  cases m using PNat.recOn with
  | one =>
    have h01 : Fin.last ((1 : ℕ+) : ℕ) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
    have h0' : (⟨0, Nat.succ_pos ((1 : ℕ+) : ℕ)⟩ : Fin (((1 : ℕ+) : ℕ) + 1)) = 0 := rfl
    rw [combinatorialWord_one, combinatorialWord_one, h0', Function.update_self,
      Function.update_of_ne h01]
    simp only [mul_assoc]
  | succ n =>
    have hlast : Fin.last ((n + 1 : ℕ+) : ℕ) ≠ 0 := Fin.ext_iff.not.mpr (by simp)
    rw [combinatorialWord_def, combinatorialWord_def, finProd_succ, finProd_succ,
      Function.update_of_ne hlast]
    have htail : (fun i : Fin (n : ℕ) ↦ Function.update a 0 (s * a 0) (Fin.cast
          (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm i.succ).castSucc *
          f (t (Fin.cast
            (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm i.succ))) =
        (fun i : Fin (n : ℕ) ↦ a (Fin.cast
          (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm i.succ).castSucc *
          f (t (Fin.cast
            (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm i.succ))) :=
      funext fun i ↦ by rw [Function.update_of_ne (Fin.ext_iff.not.mpr (by simp))]
    have h0 : (Fin.cast (by simp [PNat.add_coe] : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1).symm
        (0 : Fin ((n : ℕ) + 1))).castSucc = 0 := Fin.ext rfl
    rw [htail, h0, Function.update_self]; simp only [mul_assoc]

/-- Right multiplication of a combinatorial word modifies only `a (Fin.last m)`. -/
theorem combinatorialWord_mul [Semigroup S] (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S)
    (t : IncreasingTuple m) (f : ℕ+ → S) (s : S) :
    combinatorialWord m a t f * s =
      combinatorialWord m (Function.update a (Fin.last (m : ℕ)) (a (Fin.last (m : ℕ)) * s)) t
        f := by
  rw [combinatorialWord_def, combinatorialWord_def, Function.update_self, ← mul_assoc]
  have hL : (fun i : Fin (m : ℕ) ↦ a i.castSucc * f (t i)) =
      (fun i : Fin (m : ℕ) ↦
        Function.update a (Fin.last (m : ℕ)) (a (Fin.last (m : ℕ)) * s) i.castSucc * f (t i)) :=
    funext fun i ↦ by rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
  rw [hL]

end CombWord
end Semigroup

namespace MulHom

/-- Every semigroup homomorphism preserves combinatorial words. -/
theorem map_combinatorialWord {S T : Type*} [Semigroup S] [Semigroup T] (φ : S →ₙ* T)
    (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : Semigroup.IncreasingTuple m) (f : ℕ+ → S) :
    φ (Semigroup.combinatorialWord m a t f) = Semigroup.combinatorialWord m (φ ∘ a) t (φ ∘ f) := by
  simp [Semigroup.combinatorialWord_def, map_mul, φ.map_finProd]

end MulHom

namespace Semigroup

section CombWordTransport

/-- Commutative evaluation of a combinatorial word in `Multiplicative S` decomposes into the
sum of coefficients plus the sum of `f` values over the range of `t`. -/
theorem toAdd_combinatorialWord {S : Type*} [AddCommSemigroup S] (m : ℕ+)
    (a : Fin ((m : ℕ) + 1) → Multiplicative S) (t : IncreasingTuple m)
    (f : ℕ+ → Multiplicative S) :
    (combinatorialWord m a t f).toAdd =
      AddSemigroup.finSum (m + 1)
        (fun i ↦ (a (i.cast (by simp [PNat.add_coe] : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1))).toAdd) +
        t.toNonemptyFinset.sum (fun x ↦ (f x).toAdd) := by
  rw [combinatorialWord_def, toAdd_mul, toAdd_finProd]
  have h1 : (fun i : Fin (m : ℕ) ↦ (a i.castSucc * f (t i)).toAdd) =
      (fun i : Fin (m : ℕ) ↦ (a i.castSucc).toAdd + (f (t i)).toAdd) := funext fun i ↦ toAdd_mul _ _
  rw [h1, AddSemigroup.finSum_add_distrib,
    AddSemigroup.finSum_increasingTuple t (fun x ↦ (f x).toAdd)]
  apply WithZero.coe_injective
  simp only [WithZero.coe_add, AddSemigroup.coe_finSum_comm]
  have hsum : (∑ i : Fin ((m + 1 : ℕ+) : ℕ),
      ((a (i.cast (by simp [PNat.add_coe] : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1))).toAdd :
        WithZero S)) = ∑ i : Fin ((m : ℕ) + 1), ((a i).toAdd : WithZero S) :=
    Fintype.sum_equiv
      (Fin.castOrderIso (by simp [PNat.add_coe] : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1)).toEquiv
      _ _ fun _ ↦ rfl
  rw [hsum, Fin.sum_univ_castSucc]; ac_rfl

/-- Equivalence between `ℕ+ → α` and `ℕ → α` via `Nat.succPNat` and `PNat.natPred`. -/
@[expose] def pnatSeqEquivNatSeq (α : Type*) : (ℕ+ → α) ≃ (ℕ → α) where
  toFun f n := f n.succPNat; invFun g n := g n.natPred
  left_inv f := funext fun n ↦ by simp
  right_inv g := funext fun n ↦ by simp

@[simp] theorem pnatSeqEquivNatSeq_apply {α : Type*} (f : ℕ+ → α) (n : ℕ) :
    pnatSeqEquivNatSeq α f n = f n.succPNat := rfl

@[simp] theorem pnatSeqEquivNatSeq_symm_apply {α : Type*} (g : ℕ → α) (n : ℕ+) :
    (pnatSeqEquivNatSeq α).symm g n = g n.natPred := rfl

/-- Order-preserving equivalence between `IncreasingTuple m` and strictly increasing `m`-tuples
in `ℕ`. -/
@[expose] def increasingTupleEquivNat (m : ℕ+) :
    IncreasingTuple m ≃ { u : Fin (m : ℕ) → ℕ // StrictMono u } where
  toFun t := ⟨fun i ↦ (t i).natPred, fun _ _ hij ↦ PNat.natPred_strictMono (t.strictMono hij)⟩
  invFun u := ⟨fun i ↦ (u.val i).succPNat, fun _ _ hij ↦ Nat.succPNat_strictMono (u.property hij)⟩
  left_inv t := by ext i; exact PNat.succPNat_natPred (t i)
  right_inv u := by ext i; exact Nat.natPred_succPNat (u.val i)

@[simp] theorem increasingTupleEquivNat_apply (m : ℕ+) (t : IncreasingTuple m) (i : Fin (m : ℕ)) :
    (increasingTupleEquivNat m t).val i = (t i).natPred := rfl

@[simp] theorem increasingTupleEquivNat_symm_apply (m : ℕ+)
    (u : { u : Fin (m : ℕ) → ℕ // StrictMono u }) (i : Fin (m : ℕ)) :
    (increasingTupleEquivNat m).symm u i = (u.val i).succPNat := rfl

end CombWordTransport

/-! ### 2. Combinatorial J Sets and C Sets -/

section JSetAndCSet
variable {S : Type*} [Semigroup S]

/-- A subset $A \subseteq S$ of a semigroup $S$ is a *combinatorial $J$ set* if for every
$F \in \mathcal{P}_f(\mathbb{N}^+ \to S)$, there exist $m \in \mathbb{N}^+$, $a \in S^{m+1}$,
and $t \in \mathcal{J}_m$ such that $x(m, a, t, f) \in A$ for all $f \in F$. -/
def IsJSet (A : Set S) : Prop :=
  ∀ F : NonemptyFinset (ℕ+ → S), ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : IncreasingTuple m),
    ∀ f ∈ (F : Finset (ℕ+ → S)), combinatorialWord m a t f ∈ A

theorem isJSet_def (A : Set S) : IsJSet A =
    (∀ F : NonemptyFinset (ℕ+ → S), ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : IncreasingTuple m),
      ∀ f ∈ (F : Finset (ℕ+ → S)), combinatorialWord m a t f ∈ A) := by rfl

theorem isJSet_iff {A : Set S} : IsJSet A ↔
    ∀ F : NonemptyFinset (ℕ+ → S), ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : IncreasingTuple m),
      ∀ f ∈ (F : Finset (ℕ+ → S)), combinatorialWord m a t f ∈ A := by rfl

/-- Upward closure of `IsJSet`. -/
theorem IsJSet.mono {A B : Set S} (hA : IsJSet A) (hAB : A ⊆ B) : IsJSet B := by
  rw [isJSet_iff] at hA ⊢
  intro F
  let ⟨m, a, t, hF⟩ := hA F
  exact ⟨m, a, t, fun f hf ↦ hAB (hF f hf)⟩

/-- Every $J$ set in a nonempty semigroup is nonempty. -/
theorem IsJSet.nonempty [Nonempty S] {A : Set S} (hA : IsJSet A) : A.Nonempty := by
  obtain ⟨m, a, t, h⟩ :=
    (isJSet_iff.mp hA) (NonemptyFinset.singleton (fun _ ↦ Classical.arbitrary S))
  exact ⟨combinatorialWord m a t (fun _ ↦ Classical.arbitrary S), h _ (Finset.mem_singleton_self _)⟩

/-- The ambient semigroup `Set.univ` is always a $J$ set. -/
theorem isJSet_univ : IsJSet (Set.univ : Set S) := isJSet_iff.mpr fun F ↦
  let ⟨f, _⟩ := F.nonempty; ⟨1, fun _ ↦ f 1, IncreasingTuple.singleton 1, fun _ _ ↦ trivial⟩

/-- The empty set is never a $J$ set in a nonempty semigroup. -/
theorem not_isJSet_empty [Nonempty S] : ¬ IsJSet (∅ : Set S) := fun h ↦ by simpa using h.nonempty

/-- Left translation images `(s * ·) '' A` of a $J$ set are $J$ sets. -/
theorem IsJSet.mul_left_image {A : Set S} (hA : IsJSet A) (s : S) : IsJSet ((s * ·) '' A) := by
  rw [isJSet_iff] at hA ⊢
  intro F; obtain ⟨m, a, t, hF⟩ := hA F
  refine ⟨m, Function.update a 0 (s * a 0), t, fun f hf ↦ ⟨combinatorialWord m a t f, hF f hf, ?_⟩⟩
  dsimp only; rw [mul_combinatorialWord]

/-- Right translation images `(· * s) '' A` of a $J$ set are $J$ sets. -/
theorem IsJSet.mul_right_image {A : Set S} (hA : IsJSet A) (s : S) : IsJSet ((· * s) '' A) := by
  rw [isJSet_iff] at hA ⊢
  intro F; obtain ⟨m, a, t, hF⟩ := hA F
  refine ⟨m, Function.update a (Fin.last (m : ℕ)) (a (Fin.last (m : ℕ)) * s), t, fun f hf ↦
    ⟨combinatorialWord m a t f, hF f hf, ?_⟩⟩
  dsimp only; rw [combinatorialWord_mul]

/-- If `(s * ·) ⁻¹' A` is a $J$ set, then `A` is a $J$ set. -/
theorem IsJSet.of_mul_left_preimage {A : Set S} {s : S} (h : IsJSet ((s * ·) ⁻¹' A)) :
    IsJSet A :=
  (h.mul_left_image s).mono (Set.image_preimage_subset (s * ·) A)

/-- If `(· * s) ⁻¹' A` is a $J$ set, then `A` is a $J$ set. -/
theorem IsJSet.of_mul_right_preimage {A : Set S} {s : S} (h : IsJSet ((· * s) ⁻¹' A)) :
    IsJSet A :=
  (h.mul_right_image s).mono (Set.image_preimage_subset (· * s) A)

/-- Surjective semigroup homomorphisms preserve $J$ sets. -/
theorem IsJSet.map_surjective {T : Type*} [Semigroup T] (φ : S →ₙ* T)
    (hφ : Function.Surjective φ) {A : Set S} (hA : IsJSet A) : IsJSet (φ '' A) := by
  classical
  rw [isJSet_iff] at hA ⊢
  intro G
  let sec : T → S := fun y ↦ Classical.choose (hφ y)
  have hsec : ∀ y, φ (sec y) = y := fun y ↦ Classical.choose_spec (hφ y)
  obtain ⟨m, a, t, hF⟩ := hA (G.image (fun g n ↦ sec (g n)))
  refine ⟨m, φ ∘ a, t, fun g hg ↦ ⟨combinatorialWord m a t (fun n ↦ sec (g n)),
    hF _ (by simp only [NonemptyFinset.coe_image, Finset.mem_image]; exact ⟨g, hg, rfl⟩), ?_⟩⟩
  rw [φ.map_combinatorialWord]; congr 1; funext n; exact hsec (g n)

/-- Equivalence characterization of `IsJSet` using zero-based sequences `ℕ → S`. -/
theorem isJSet_iff_nat {A : Set S} :
    IsJSet A ↔ ∀ G : NonemptyFinset (ℕ → S),
      ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (u : Fin (m : ℕ) → ℕ), StrictMono u ∧
        ∀ g ∈ (G : Finset (ℕ → S)),
          (finProd m fun i ↦ a i.castSucc * g (u i)) * a (Fin.last (m : ℕ)) ∈ A := by
  classical
  rw [isJSet_iff]
  constructor
  · intro hA G; obtain ⟨m, a, t, hF⟩ := hA (G.image (pnatSeqEquivNatSeq S).symm)
    refine ⟨m, a, (increasingTupleEquivNat m t).val,
        (increasingTupleEquivNat m t).property, fun g hg ↦ ?_⟩
    simpa [combinatorialWord_def] using hF _ (Finset.mem_image_of_mem _ hg)
  · intro hA F; obtain ⟨m, a, u, hu, hG⟩ := hA (F.image (pnatSeqEquivNatSeq S))
    refine ⟨m, a, (increasingTupleEquivNat m).symm ⟨u, hu⟩, fun f hf ↦ ?_⟩
    simpa [combinatorialWord_def] using hG _ (Finset.mem_image_of_mem _ hf)

/-- A subset $A \subseteq S$ of a semigroup $S$ is a *combinatorial $C$ set* if there exist
$m$, $\alpha$, and $\tau$ assigning to each $F \in \mathcal{P}_f(\mathbb{N}^+ \to S)$
a length $m(F) \in \mathbb{N}^+$, $\alpha(F) \in S^{m(F)+1}$, and $\tau(F) \in \mathcal{J}_{m(F)}$
with $F \subsetneq G \implies \tau(F)(m(F)) < \tau(G)(1)$ and all ordered chain products
$\prod_{i=1}^k x(m(G_i), \alpha(G_i), \tau(G_i), f_i)$ in $A$. -/
def IsCSet (A : Set S) : Prop :=
  ∃ (m : NonemptyFinset (ℕ+ → S) → ℕ+)
    (α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S)
    (τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)),
    (∀ F G : NonemptyFinset (ℕ+ → S),
      (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (τ F).last < (τ G).first) ∧
    ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S)),
      StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
      ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
        finProd k (fun i ↦ combinatorialWord (m (G i)) (α (G i)) (τ (G i)) (f i)) ∈ A

theorem isCSet_def (A : Set S) : IsCSet A =
    (∃ (m : NonemptyFinset (ℕ+ → S) → ℕ+)
      (α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S)
      (τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)),
      (∀ F G : NonemptyFinset (ℕ+ → S),
        (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (τ F).last < (τ G).first) ∧
      ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S)),
        StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
        ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
          finProd k (fun i ↦ combinatorialWord (m (G i)) (α (G i)) (τ (G i)) (f i)) ∈ A) := by rfl

theorem isCSet_iff {A : Set S} : IsCSet A ↔
    ∃ (m : NonemptyFinset (ℕ+ → S) → ℕ+)
      (α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S)
      (τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F)),
      (∀ F G : NonemptyFinset (ℕ+ → S),
        (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (τ F).last < (τ G).first) ∧
      ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S)),
        StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
        ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
          finProd k (fun i ↦ combinatorialWord (m (G i)) (α (G i)) (τ (G i)) (f i)) ∈ A := by rfl

/-- Upward closure of `IsCSet`. -/
theorem IsCSet.mono {A B : Set S} (hA : IsCSet A) (hAB : A ⊆ B) : IsCSet B := by
  rw [isCSet_iff] at hA ⊢
  obtain ⟨m, α, τ, hord, hprod⟩ := hA
  exact ⟨m, α, τ, hord, fun k G hG f hf ↦ hAB (hprod k G hG f hf)⟩

/-- Every combinatorial $C$ set is a combinatorial $J$ set. -/
theorem IsCSet.isJSet {A : Set S} (hA : IsCSet A) : IsJSet A := by
  rw [isCSet_iff] at hA
  rw [isJSet_iff]
  obtain ⟨m, α, τ, _, hprod⟩ := hA; intro F; refine ⟨m F, α F, τ F, fun f hf ↦ ?_⟩
  have hstrict : StrictMono (fun _ : Fin ((1 : ℕ+) : ℕ) ↦ (F : Finset (ℕ+ → S))) := by
    intro i j hij; exfalso; have hi : (i : ℕ) < 1 := i.isLt.trans_eq PNat.one_coe
    have hj : (j : ℕ) < 1 := j.isLt.trans_eq PNat.one_coe
    have hlt : (i : ℕ) < (j : ℕ) := hij; omega
  have hmem := hprod 1 (fun _ ↦ F) hstrict (fun _ ↦ f) (fun _ ↦ hf)
  rwa [finProd_one] at hmem

/-- Every $C$ set in a nonempty semigroup is nonempty. -/
theorem IsCSet.nonempty [Nonempty S] {A : Set S} (hA : IsCSet A) : A.Nonempty := hA.isJSet.nonempty

/-- The ambient semigroup `Set.univ` is always a $C$ set. -/
theorem isCSet_univ : IsCSet (Set.univ : Set S) := by
  classical
  refine isCSet_iff.mpr ⟨fun _ ↦ 1, fun F _ ↦ (Classical.choose F.nonempty) 1,
    fun F ↦ IncreasingTuple.singleton F.card, fun _ _ hFG ↦ Finset.card_lt_card hFG,
    fun _ _ _ _ _ ↦ trivial⟩

/-- The empty set is never a $C$ set in a nonempty semigroup. -/
theorem not_isCSet_empty [Nonempty S] : ¬ IsCSet (∅ : Set S) := fun h ↦ not_isJSet_empty h.isJSet

/-- Surjective semigroup homomorphisms preserve $C$ sets. -/
theorem IsCSet.map_surjective {T : Type*} [Semigroup T] (φ : S →ₙ* T)
    (hφ : Function.Surjective φ) {A : Set S} (hA : IsCSet A) : IsCSet (φ '' A) := by
  classical
  rw [isCSet_iff] at hA ⊢
  obtain ⟨m, α, τ, hord, hprod⟩ := hA
  let sec : T → S := fun y ↦ Classical.choose (hφ y)
  have hsec : ∀ y, φ (sec y) = y := fun y ↦ Classical.choose_spec (hφ y)
  let liftSet := fun G : NonemptyFinset (ℕ+ → T) ↦ G.image (fun g n ↦ sec (g n))
  have hlift_inj : Function.Injective (fun g : ℕ+ → T ↦ fun n ↦ sec (g n)) :=
    fun _ _ hg ↦ funext fun n ↦ by simpa [hsec] using congrArg φ (congrFun hg n)
  have hlift_ssub : ∀ G₁ G₂ : NonemptyFinset (ℕ+ → T),
      (G₁ : Finset (ℕ+ → T)) ⊂ (G₂ : Finset (ℕ+ → T)) →
        (liftSet G₁ : Finset (ℕ+ → S)) ⊂ (liftSet G₂ : Finset (ℕ+ → S)) :=
    fun _ _ hG ↦ NonemptyFinset.ssubset_image_of_injective hlift_inj hG
  refine ⟨fun G ↦ m (liftSet G), fun G ↦ φ ∘ α (liftSet G), fun G ↦ τ (liftSet G),
    fun _ _ hG ↦ hord _ _ (hlift_ssub _ _ hG), fun k G hG g hg ↦ ⟨finProd k (fun i ↦
      combinatorialWord (m (liftSet (G i))) (α (liftSet (G i))) (τ (liftSet (G i)))
        (fun n ↦ sec (g i n))),
      hprod k _ (fun _ _ hij ↦ hlift_ssub _ _ (hG hij)) _
        (fun i ↦ Finset.mem_image_of_mem _ (hg i)), ?_⟩⟩
  rw [φ.map_finProd]
  exact finProd_congr rfl fun i ↦ by
    rw [φ.map_combinatorialWord]; congr 1; funext n; exact hsec (g i n)

/-- Equivalence characterization of `IsCSet` using zero-based sequences `ℕ → S`. -/
theorem isCSet_iff_nat {A : Set S} :
    IsCSet A ↔
      ∃ (m : NonemptyFinset (ℕ → S) → ℕ+)
        (α : ∀ F : NonemptyFinset (ℕ → S), Fin ((m F : ℕ) + 1) → S)
        (τ : ∀ F : NonemptyFinset (ℕ → S), { u : Fin (m F : ℕ) → ℕ // StrictMono u }),
        (∀ F G : NonemptyFinset (ℕ → S),
          (F : Finset (ℕ → S)) ⊂ (G : Finset (ℕ → S)) →
            (τ F).val ⟨(m F : ℕ) -
                1, Nat.sub_lt (m F).pos Nat.one_pos⟩ < (τ G).val ⟨0, (m G).pos⟩) ∧
        ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ → S)),
          StrictMono (fun i ↦ (G i : Finset (ℕ → S))) →
          ∀ g : Fin (k : ℕ) → (ℕ → S), (∀ i, g i ∈ (G i : Finset (ℕ → S))) →
            finProd k (fun i ↦
              (finProd (m (G i)) fun j ↦ α (G i) j.castSucc * g i ((τ (G i)).val j)) *
                α (G i) (Fin.last (m (G i) : ℕ))) ∈ A := by
  classical
  rw [isCSet_iff]
  constructor
  · rintro ⟨m, α, τ, hord, hprod⟩
    let toP := fun G : NonemptyFinset (ℕ → S) ↦ G.image (pnatSeqEquivNatSeq S).symm
    have htoP : ∀ F G : NonemptyFinset (ℕ → S), (F : Finset (ℕ → S)) ⊂ (G : Finset (ℕ → S)) →
        (toP F : Finset (ℕ+ → S)) ⊂ (toP G : Finset (ℕ+ → S)) :=
      fun _ _ h ↦ NonemptyFinset.ssubset_image_of_injective (pnatSeqEquivNatSeq S).symm.injective h
    refine ⟨fun G ↦ m (toP G), fun G ↦ α (toP G),
      fun G ↦ increasingTupleEquivNat (m (toP G)) (τ (toP G)),
      fun F G hFG ↦ PNat.natPred_strictMono (hord _ _ (htoP F G hFG)), fun k G hG g hg ↦ ?_⟩
    simpa [combinatorialWord_def] using hprod k (fun i ↦ toP (G i))
      (fun _ _ hij ↦ htoP _ _ (hG hij)) (fun i ↦ (pnatSeqEquivNatSeq S).symm (g i))
      (fun i ↦ Finset.mem_image_of_mem _ (hg i))
  · rintro ⟨m, α, τ, hord, hprod⟩
    let toN := fun F : NonemptyFinset (ℕ+ → S) ↦ F.image (pnatSeqEquivNatSeq S)
    have htoN : ∀ F G : NonemptyFinset (ℕ+ → S), (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) →
        (toN F : Finset (ℕ → S)) ⊂ (toN G : Finset (ℕ → S)) :=
      fun _ _ h ↦ NonemptyFinset.ssubset_image_of_injective (pnatSeqEquivNatSeq S).injective h
    refine ⟨fun F ↦ m (toN F), fun F ↦ α (toN F),
      fun F ↦ (increasingTupleEquivNat (m (toN F))).symm (τ (toN F)),
      fun F G hFG ↦ Nat.succPNat_strictMono (hord _ _ (htoN F G hFG)), fun k G hG f hf ↦ ?_⟩
    simpa [combinatorialWord_def] using hprod k (fun i ↦ toN (G i))
      (fun _ _ hij ↦ htoN _ _ (hG hij)) (fun i ↦ pnatSeqEquivNatSeq S (f i))
      (fun i ↦ Finset.mem_image_of_mem _ (hf i))

end JSetAndCSet

end Semigroup

end
