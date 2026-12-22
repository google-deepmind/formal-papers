module

public import PaperLib.Combinatorics.SignedPermutation.Coxeter
public import PaperLib.Combinatorics.SignedPermutation.TypeD
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Coxeter.Length
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Type-$B_n$ Parabolic Subgroups, Normal Reduced Words, and Prefix Sign-Flips

This module extends the reversed-index type-$B_n$ Coxeter system `SignedPerm.coxeterSystemRev`
(from `PaperLib.Combinatorics.SignedPermutation.Coxeter`) and the unsigned permutation
embedding `SignedPerm.permEmbedHom` (from `PaperLib.Combinatorics.SignedPermutation.TypeD`)
with left-descent characterizations, length-preserving standard parabolic embeddings of $S_n$ and
$B_k$ ($k \le n$), the `CoxeterSystem.IsLongest` property for `SignedPerm.longestElement`,
Björner–Brenti reduced normal words, and prefix sign-flip involutions.

## Main declarations

- `SignedPerm.signedVal_coxeterSimpleRev_zero`, `SignedPerm.signedVal_coxeterSimpleRev_succ`,
  `SignedPerm.isLeftDescent_coxeterSystemRev_zero_iff`,
  `SignedPerm.isLeftDescent_coxeterSystemRev_succ_iff`: explicit signed-value formulas and left
  descent characterizations for `SignedPerm.coxeterSystemRev`.
- `SignedPerm.parabolic_pos_eq_range_permEmbedHom`, `SignedPerm.mem_parabolic_pos_iff`,
  `SignedPerm.coxeterSystemRev_length_permEmbedHom`: positive-index parabolic subgroup
  $\dot{S}_n \cong S_n$ and exact length preservation.
- `SignedPerm.castLEEmb`, `SignedPerm.parabolic_lt_eq_range_castLEEmb`,
  `SignedPerm.mem_parabolic_lt_iff`, `SignedPerm.coxeterSystemRev_length_castLEEmb`: lower-rank
  embedding $B_k \hookrightarrow B_n$ ($k \le n$) and parabolic length preservation.
- `SignedPerm.isLongest_longestElement`, `SignedPerm.length_longestElement`: longest-element
  characterization for `SignedPerm.longestElement n` in `SignedPerm.coxeterSystemRev n`.
- `SignedPerm.normalBlock`, `SignedPerm.normalWord`, `SignedPerm.isReduced_normalWord`,
  `SignedPerm.coxeterSystemRev_length_wordProd_normalWord`, `SignedPerm.normalWordEquiv`,
  `SignedPerm.wordProd_normalWord_longestElement`: Björner–Brenti reduced normal form bijection
  on $B_n$.
- `SignedPerm.prefixNeg`, `SignedPerm.prefixNeg_eq_castLEEmb_longestElement`,
  `SignedPerm.length_prefixNeg`, `SignedPerm.commute_prefixNeg_of_mem_parabolic_lt`,
  `SignedPerm.length_mul_prefixNeg_add_length`, `SignedPerm.length_prefixNeg_mul_add_length`:
  prefix sign-reversal involutions and parabolic length complementation.

## References

* Sawsan Khaskeia, Robert Shwartz, *Generalization of the basis theorem for the B-type Coxeter
  groups*, arXiv:2205.00596 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SignedPerm

variable {n : ℕ}

private theorem ext_perm_sign {a b : SignedPerm n}
    (hp : ∀ k : Fin n, a.perm k = b.perm k) (hs : ∀ k : Fin n, a.sign k = b.sign k) : a = b :=
  SignedPerm.ext (Equiv.Perm.ext hp) (funext hs)

private theorem coxeterMatrixB_reindex_apply (n : ℕ) (i j : Fin n) :
    ((CoxeterMatrix.B n).reindex Fin.revPerm) i j =
      if i = j then 1
      else if ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((j : ℕ) = 0 ∧ (i : ℕ) = 1) then 4
      else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2 := by
  simp only [CoxeterMatrix.reindex_apply, CoxeterMatrix.B, Matrix.of_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.rev_inj, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    split_ifs <;> omega

section LeftDescents

/-- Explicit signed-value formula for the sign-flip simple reflection `coxeterSimpleRev 0`. -/
theorem signedVal_coxeterSimpleRev_zero (h0 : 0 < n) (k : Fin n) :
    (coxeterSimpleRev (⟨0, h0⟩ : Fin n)).signedVal k =
      if (k : ℕ) = 0 then (-1 : ℤ) else ((k : ℕ) : ℤ) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    change (coxeterSimpleRev (0 : Fin (m + 1))).signedVal k = _
    rw [coxeterSimpleRev_zero, signedVal_flipGen]
    by_cases hk : (k : ℕ) = 0
    · have hk0 : k = 0 := Fin.ext hk; simp [hk0]
    · have hk0 : k ≠ 0 := fun h ↦ hk (congrArg Fin.val h); simp [hk0, hk]

/-- Explicit signed-value formula for an adjacent-swap reflection `coxeterSimpleRev (j + 1)`. -/
theorem signedVal_coxeterSimpleRev_succ {j : ℕ} (hj : j + 1 < n) (k : Fin n) :
    (coxeterSimpleRev (⟨j + 1, hj⟩ : Fin n)).signedVal k =
      if (k : ℕ) = j then (j : ℤ) + 2
      else if (k : ℕ) = j + 1 then (j : ℤ) + 1 else ((k : ℕ) : ℤ) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    let j' : Fin m := ⟨j, by omega⟩
    have hidx : (⟨j + 1, hj⟩ : Fin (m + 1)) = j'.succ := rfl
    rw [hidx, coxeterSimpleRev_succ, signedVal_def, swapGen_sign, swapGen_perm_castSucc]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.swap_apply_def]
    by_cases h1 : k = j'.castSucc
    · subst h1; simp [j']; omega
    · by_cases h2 : k = j'.succ
      · subst h2; simp [j']
      · have hne1 : (k : ℕ) ≠ j := fun h ↦ h1 (Fin.ext h)
        have hne2 : (k : ℕ) ≠ j + 1 := fun h ↦ h2 (Fin.ext h)
        simp [h1, h2, hne1, hne2]

private def valAct {n : ℕ} (i : Fin n) (x : ℤ) : ℤ :=
  if (i : ℕ) = 0 then if x = 1 then -1 else if x = -1 then 1 else x
  else let c : ℤ := (i : ℕ)
    if x = c then c + 1 else if x = c + 1 then c
    else if x = -c then -(c + 1) else if x = -(c + 1) then -c else x

private theorem signedVal_coxeterSimpleRev_mul (i : Fin n) (a : SignedPerm n) (k : Fin n) :
    (coxeterSimpleRev i * a).signedVal k = valAct i (a.signedVal k) := by
  rw [signedVal_mul]; rcases i with ⟨_ | c, hi⟩
  · rw [signedVal_coxeterSimpleRev_zero hi]; simp only [valAct, ↓reduceIte, signedVal_def]
    by_cases hs : a.sign k = true <;> by_cases hp : (a.perm k : ℕ) = 0 <;> simp [hs, hp] <;> omega
  · rw [signedVal_coxeterSimpleRev_succ hi]
    simp only [valAct, Nat.succ_ne_zero, ↓reduceIte, signedVal_def]
    by_cases hs : a.sign k = true <;> simp [hs] <;> split_ifs <;> omega

/-- Index `0` is a left descent of `a` in `coxeterSystemRev n` iff `a⁻¹.signedVal 0 < 0`. -/
theorem isLeftDescent_coxeterSystemRev_zero_iff {a : SignedPerm n} (h0 : 0 < n) :
    (coxeterSystemRev n).IsLeftDescent a ⟨0, h0⟩ ↔ a⁻¹.signedVal ⟨0, h0⟩ < 0 := by
  cases n with
  | zero => omega
  | succ m =>
    change (coxeterSystemRev (m + 1)).IsLeftDescent a 0 ↔ a⁻¹.signedVal 0 < 0
    rw [← (coxeterSystemRev (m + 1)).isRightDescent_inv_iff,
      isRightDescent_coxeterSystemRev_zero_iff, isNegative_iff_signedVal_lt_zero]

/-- Index `j + 1` is a left descent of `a` in `coxeterSystemRev n` iff
`a⁻¹.signedVal (j + 1) < a⁻¹.signedVal j`. -/
theorem isLeftDescent_coxeterSystemRev_succ_iff {a : SignedPerm n} {j : ℕ} (hj : j + 1 < n) :
    (coxeterSystemRev n).IsLeftDescent a ⟨j + 1, hj⟩ ↔
      a⁻¹.signedVal ⟨j + 1, hj⟩ < a⁻¹.signedVal ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    let j' : Fin m := ⟨j, by omega⟩
    change (coxeterSystemRev (m + 1)).IsLeftDescent a j'.succ ↔
      a⁻¹.signedVal j'.succ < a⁻¹.signedVal j'.castSucc
    rw [← (coxeterSystemRev (m + 1)).isRightDescent_inv_iff,
      isRightDescent_coxeterSystemRev_succ_iff]

end LeftDescents

section ParabolicSubgroups

private def posIdx (i : Fin (n - 1)) : Fin n := ⟨(i : ℕ) + 1, by omega⟩

private theorem coxeterMatrixA_eq_reindex_B_posIdx (i j : Fin (n - 1)) :
    CoxeterMatrix.A (n - 1) i j =
      ((CoxeterMatrix.B n).reindex Fin.revPerm) (posIdx i) (posIdx j) := by
  rw [coxeterMatrixB_reindex_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
    have hpi : ((posIdx i : Fin n) : ℕ) = (i : ℕ) + 1 := rfl
    have hpj : ((posIdx j : Fin n) : ℕ) = (j : ℕ) + 1 := rfl
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · rw [TauCeti.coxeterMatrixA_eq_three hadj]
      split_ifs with h1 h2 h3
      · exact absurd (Fin.ext (by have := congrArg Fin.val h1; omega)) hij
      · omega
      · rfl
      · omega
    · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
      rw [TauCeti.coxeterMatrixA_eq_two h2]
      split_ifs with h1 h3 h4
      · exact absurd (Fin.ext (by have := congrArg Fin.val h1; omega)) hij
      · omega
      · omega
      · rfl

/-- Embedding an adjacent transposition of `S_n` via `permEmbedHom` yields the corresponding
positive-index simple reflection `coxeterSimpleRev (i + 1)` of `B_n`. -/
theorem permEmbedHom_transposition_eq_coxeterSimpleRev (i : Fin (n - 1)) :
    permEmbedHom n (TauCeti.BraidGroup.transposition i) =
      coxeterSimpleRev ⟨(i : ℕ) + 1, by omega⟩ := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hidx : (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) = i.succ := rfl
    rw [hidx, coxeterSimpleRev_succ, permEmbedHom_def, swapGen_def,
      TauCeti.BraidGroup.transposition_eq_swap,
      show (⟨(i : ℕ), by omega⟩ : Fin (m + 1)) = _ from
        Fin.ext (TauCeti.BraidGroup.val_strand i).symm,
      show (⟨(i : ℕ) + 1, by omega⟩ : Fin (m + 1)) = _ from
        Fin.ext (TauCeti.BraidGroup.val_strandSucc i).symm]
    rfl

private theorem permEmbedHom_eq_parabolicHom (n : ℕ) : permEmbedHom n =
    (TauCeti.permCoxeterSystem n).parabolicHom (coxeterSystemRev n)
      coxeterMatrixA_eq_reindex_B_posIdx :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [CoxeterSystem.parabolicHom_simple, TauCeti.permCoxeterSystem_simple,
      coxeterSystemRev_simple, posIdx, permEmbedHom_transposition_eq_coxeterSimpleRev]

/-- The positive-index standard parabolic subgroup of `coxeterSystemRev n` equals the range of
`permEmbedHom n`. -/
theorem parabolic_pos_eq_range_permEmbedHom (n : ℕ) :
    (coxeterSystemRev n).parabolic {i : Fin n | 0 < (i : ℕ)} = (permEmbedHom n).range := by
  rw [permEmbedHom_eq_parabolicHom, CoxeterSystem.range_parabolicHom]; congr 1; ext ⟨k, hk⟩
  refine ⟨fun h0 ↦ ⟨⟨k - 1, by change 0 < k at h0; omega⟩,
      Fin.ext (by change 0 < k at h0; dsimp [posIdx]; omega)⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  have := congrArg Fin.val hj; dsimp [posIdx] at this; change 0 < k; omega

/-- An element of `SignedPerm n` lies in the positive-index parabolic subgroup iff all its
coordinate signs are positive (`false`). -/
theorem mem_parabolic_pos_iff {w : SignedPerm n} :
    w ∈ (coxeterSystemRev n).parabolic {i : Fin n | 0 < (i : ℕ)} ↔
      ∀ k : Fin n, w.sign k = false := by
  rw [parabolic_pos_eq_range_permEmbedHom, MonoidHom.mem_range]
  exact ⟨fun ⟨σ, hσ⟩ k ↦ by rw [← hσ, permEmbedHom_sign],
    fun h ↦ ⟨w.perm, ext_perm_sign (fun _ ↦ rfl) fun k ↦ (h k).symm⟩⟩

/-- Embedding `Equiv.Perm (Fin n)` into `SignedPerm n` via `permEmbedHom n` preserves Coxeter
length identically. -/
@[simp] theorem coxeterSystemRev_length_permEmbedHom (σ : Equiv.Perm (Fin n)) :
    (coxeterSystemRev n).length (permEmbedHom n σ) = (TauCeti.permCoxeterSystem n).length σ := by
  rw [permEmbedHom_eq_parabolicHom, CoxeterSystem.length_parabolicHom]

private def extendPerm {k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) where
  toFun j := if hj : (j : ℕ) < k then Fin.castLE hk (σ ⟨j, hj⟩) else j
  invFun j := if hj : (j : ℕ) < k then Fin.castLE hk (σ.symm ⟨j, hj⟩) else j
  left_inv j := by dsimp; split_ifs with hj <;> simp_all
  right_inv j := by dsimp; split_ifs with hj <;> simp_all

@[simp] private theorem extendPerm_apply {k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k))
    (j : Fin n) :
    extendPerm hk σ j = if hj : (j : ℕ) < k then Fin.castLE hk (σ ⟨j, hj⟩) else j := rfl

/-- Canonical injective homomorphism embedding `SignedPerm k` into `SignedPerm n` (`k ≤ n`) by
acting on coordinates `< k` and fixing coordinates `≥ k` positively. -/
def castLEEmb {k n : ℕ} (hk : k ≤ n) : SignedPerm k →* SignedPerm n where
  toFun w := ⟨extendPerm hk w.perm, fun j ↦ if hj : (j : ℕ) < k then w.sign ⟨j, hj⟩ else false⟩
  map_one' := ext_perm_sign (fun _ ↦ by simp) fun _ ↦ by simp
  map_mul' a b := by
    have hlt {j : Fin n} (hj : (j : ℕ) < k) : (Fin.castLE hk (b.perm ⟨j, hj⟩) : ℕ) < k :=
      (b.perm ⟨j, hj⟩).isLt
    exact ext_perm_sign
      (fun j ↦ by
        simp only [mul_perm, Equiv.Perm.mul_apply, extendPerm_apply]
        split_ifs <;> first | rfl | exact absurd (hlt ‹_›) ‹_›)
      fun j ↦ by
        simp only [mul_sign, extendPerm_apply]
        split_ifs <;> first | rfl | exact absurd (hlt ‹_›) ‹_›

/-- On coordinates `j < k`, `castLEEmb hk w` agrees with `w.signedVal`. -/
theorem signedVal_castLEEmb_lt {k : ℕ} (hk : k ≤ n) (w : SignedPerm k) {j : Fin n}
    (hj : (j : ℕ) < k) : (castLEEmb hk w).signedVal j = w.signedVal ⟨j, hj⟩ := by
  simp [castLEEmb, signedVal_def, hj]

/-- On coordinates `j ≥ k`, `castLEEmb hk w` fixes `j` with positive sign (`j + 1`). -/
theorem signedVal_castLEEmb_ge {k : ℕ} (hk : k ≤ n) (w : SignedPerm k) {j : Fin n}
    (hj : k ≤ (j : ℕ)) : (castLEEmb hk w).signedVal j = ((j : ℕ) : ℤ) + 1 := by
  simp [castLEEmb, signedVal_def, not_lt.mpr hj]

/-- The lower-rank embedding `castLEEmb hk : SignedPerm k →* SignedPerm n` is injective. -/
theorem castLEEmb_injective {k : ℕ} (hk : k ≤ n) : Function.Injective (castLEEmb hk) :=
  fun _ _ h ↦ eq_of_forall_signedVal fun i ↦ by
    have hval := congrArg (fun w : SignedPerm n ↦ w.signedVal (Fin.castLE hk i)) h
    rwa [signedVal_castLEEmb_lt hk _ i.isLt, signedVal_castLEEmb_lt hk _ i.isLt] at hval

/-- `castLEEmb hk` sends each simple reflection of `SignedPerm k` to the corresponding simple
reflection of `SignedPerm n`. -/
@[simp] theorem castLEEmb_coxeterSimpleRev {k : ℕ} (hk : k ≤ n) (i : Fin k) :
    castLEEmb hk (coxeterSimpleRev i) = coxeterSimpleRev (Fin.castLE hk i) :=
  eq_of_forall_signedVal fun j ↦ by
    rcases i with ⟨_ | m, hi⟩ <;> by_cases hj : (j : ℕ) < k
    · rw [signedVal_castLEEmb_lt hk _ hj, signedVal_coxeterSimpleRev_zero hi, Fin.castLE,
        signedVal_coxeterSimpleRev_zero (Nat.lt_of_lt_of_le hi hk)]
    · rw [signedVal_castLEEmb_ge hk _ (not_lt.mp hj), Fin.castLE,
        signedVal_coxeterSimpleRev_zero (Nat.lt_of_lt_of_le hi hk)]
      simp [show (j : ℕ) ≠ 0 by omega]
    · rw [signedVal_castLEEmb_lt hk _ hj, signedVal_coxeterSimpleRev_succ hi, Fin.castLE,
        signedVal_coxeterSimpleRev_succ (Nat.lt_of_lt_of_le hi hk)]
    · rw [signedVal_castLEEmb_ge hk _ (not_lt.mp hj), Fin.castLE,
        signedVal_coxeterSimpleRev_succ (Nat.lt_of_lt_of_le hi hk)]
      simp [show (j : ℕ) ≠ m by omega, show (j : ℕ) ≠ m + 1 by omega]

private theorem reindex_B_eq_castLE {k : ℕ} (hk : k ≤ n) (i j : Fin k) :
    ((CoxeterMatrix.B k).reindex Fin.revPerm) i j =
      ((CoxeterMatrix.B n).reindex Fin.revPerm) (Fin.castLE hk i) (Fin.castLE hk j) := by
  rw [coxeterMatrixB_reindex_apply, coxeterMatrixB_reindex_apply]; simp [Fin.ext_iff]

private theorem castLEEmb_eq_parabolicHom {k : ℕ} (hk : k ≤ n) : castLEEmb hk =
    (coxeterSystemRev k).parabolicHom (coxeterSystemRev n) (reindex_B_eq_castLE hk) :=
  (coxeterSystemRev k).ext_simple fun i ↦ by
    rw [CoxeterSystem.parabolicHom_simple, coxeterSystemRev_simple, coxeterSystemRev_simple,
      castLEEmb_coxeterSimpleRev]

/-- The lower-rank standard parabolic subgroup `{i | i < k}` of `coxeterSystemRev n` equals the
range of `castLEEmb hk`. -/
theorem parabolic_lt_eq_range_castLEEmb {k : ℕ} (hk : k ≤ n) :
    (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k} = (castLEEmb hk).range := by
  rw [castLEEmb_eq_parabolicHom, CoxeterSystem.range_parabolicHom]; congr 1
  exact Set.ext fun j ↦ ⟨fun hlt ↦ ⟨⟨j, hlt⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩

/-- An element of `SignedPerm n` lies in the lower-rank parabolic subgroup `{i | i < k}` iff it
fixes all coordinates `j ≥ k` with positive sign. -/
theorem mem_parabolic_lt_iff {k : ℕ} (hk : k ≤ n) {w : SignedPerm n} :
    w ∈ (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k} ↔
      ∀ j : Fin n, k ≤ (j : ℕ) → w.signedVal j = ((j : ℕ) : ℤ) + 1 := by
  rw [parabolic_lt_eq_range_castLEEmb hk, MonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ j hj ↦ hu ▸ signedVal_castLEEmb_ge hk u hj, fun hw ↦ ?_⟩
  have hfix (j : Fin n) (hj : k ≤ (j : ℕ)) : w.perm j = j := Fin.ext (by
    have := congrArg Int.natAbs (hw j hj); rw [natAbs_signedVal] at this; omega)
  have hlt_perm (i : Fin k) : (w.perm (Fin.castLE hk i) : ℕ) < k := by
    by_contra hge; have := i.isLt
    have hval := congrArg Fin.val (w.perm.injective (hfix _ (not_lt.mp hge)))
    simp only [Fin.val_castLE] at hval; omega
  let f : Fin k → Fin k := fun i ↦ ⟨w.perm (Fin.castLE hk i), hlt_perm i⟩
  have hinj : Function.Injective f := fun _ _ h ↦
    Fin.castLE_injective hk (w.perm.injective (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)))
  refine ⟨⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩),
      fun i ↦ w.sign (Fin.castLE hk i)⟩, eq_of_forall_signedVal fun j ↦ ?_⟩
  by_cases hj : (j : ℕ) < k
  · rw [signedVal_castLEEmb_lt hk _ hj]; rfl
  · rw [signedVal_castLEEmb_ge hk _ (not_lt.mp hj), hw j (not_lt.mp hj)]

/-- Embedding `SignedPerm k` into `SignedPerm n` via `castLEEmb hk` preserves Coxeter length. -/
@[simp] theorem coxeterSystemRev_length_castLEEmb {k : ℕ} (hk : k ≤ n) (w : SignedPerm k) :
    (coxeterSystemRev n).length (castLEEmb hk w) = (coxeterSystemRev k).length w := by
  rw [castLEEmb_eq_parabolicHom, CoxeterSystem.length_parabolicHom]

end ParabolicSubgroups

section LongestAndNormalForm

/-- `longestElement n` is the longest element of `coxeterSystemRev n`
(`ℓ(u * w₀) + ℓ(u) = ℓ(w₀)`). -/
private theorem isLongest_longestElement (n : ℕ) :
    (coxeterSystemRev n).IsLongest (longestElement n) := by
  rw [(coxeterSystemRev n).isLongest_iff]
  intro u
  rw [← longestElement_mul_comm u, coxeterSystemRev_length_eq_invCount,
    coxeterSystemRev_length_eq_invCount, coxeterSystemRev_length_eq_invCount,
    invCount_longestElement_mul, invCount_longestElement]
  exact Nat.sub_add_cancel u.invCount_le_sq

/-- The Coxeter length of `longestElement n` in `coxeterSystemRev n` is `n ^ 2`. -/
@[simp] theorem length_longestElement (n : ℕ) :
    (coxeterSystemRev n).length (longestElement n) = n ^ 2 := by
  rw [coxeterSystemRev_length_eq_invCount, invCount_longestElement]

/-- The `i`-th normal-form block of length `y` in `Fin n` (Björner and Brenti, Section 3.4). -/
def normalBlock (n i y : ℕ) : List (Fin n) := (List.range y).filterMap fun j ↦
  if h : Int.natAbs ((i : ℤ) - (j : ℤ)) < n then some ⟨Int.natAbs ((i : ℤ) - (j : ℤ)), h⟩
  else none

theorem normalBlock_def (n i y : ℕ) : normalBlock n i y = (List.range y).filterMap fun j ↦
    if h : Int.natAbs ((i : ℤ) - (j : ℤ)) < n then some ⟨Int.natAbs ((i : ℤ) - (j : ℤ)), h⟩
    else none := (rfl)

private theorem normalBlock_succ {i y : ℕ} (hi : i < n) (hy : y + 1 ≤ 2 * i + 1) :
    normalBlock n i (y + 1) =
      normalBlock n i y ++ [⟨Int.natAbs ((i : ℤ) - (y : ℤ)), by omega⟩] := by
  simp [normalBlock_def, List.range_succ, show Int.natAbs ((i : ℤ) - (y : ℤ)) < n by omega]

/-- For `i < n` and `y ≤ 2 * i + 1`, the block `normalBlock n i y` has length `y`. -/
@[simp] theorem length_normalBlock {i y : ℕ} (hi : i < n) (hy : y ≤ 2 * i + 1) :
    (normalBlock n i y).length = y := by
  induction y with
  | zero => rfl
  | succ y ih => simp [normalBlock_succ hi hy, ih (Nat.le_of_succ_le hy)]

private theorem normalBlock_castLE {k i y : ℕ} (hk : k ≤ n) (hi : i < k) (hy : y ≤ 2 * i + 1) :
    normalBlock n i y = (normalBlock k i y).map (Fin.castLE hk) := by
  induction y with
  | zero => rfl
  | succ y ih =>
    simp [normalBlock_succ (Nat.lt_of_lt_of_le hi hk) hy, normalBlock_succ hi hy,
      ih (Nat.le_of_succ_le hy)]

/-- The Type-$B_n$ normal-form word associated to `y : Fin n → ℕ` (Björner and Brenti, §3.4). -/
def normalWord (n : ℕ) (y : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i : Fin n ↦ normalBlock n i.val (y i)

theorem normalWord_def (n : ℕ) (y : Fin n → ℕ) :
    normalWord n y = (List.finRange n).flatMap fun i : Fin n ↦ normalBlock n i.val (y i) := (rfl)

private theorem normalWord_succ (m : ℕ) (y : Fin (m + 1) → ℕ)
    (hy : ∀ i : Fin (m + 1), y i ≤ 2 * (i : ℕ) + 1) :
    normalWord (m + 1) y =
      (normalWord m (y ∘ Fin.castSucc)).map (Fin.castLE (Nat.le_succ m)) ++
        normalBlock (m + 1) m (y (Fin.last m)) := by
  rw [normalWord_def, List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
  simp only [List.flatMap_singleton, Fin.val_castSucc, Fin.val_last]; congr 1
  rw [normalWord_def, List.map_flatMap]
  exact List.flatMap_congr fun i _ ↦ normalBlock_castLE (Nat.le_succ m) i.isLt (hy i.castSucc)

/-- The length of a bounded normal word `normalWord n y` equals `∑ i, y i`. -/
theorem length_normalWord {y : Fin n → ℕ} (hy : ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1) :
    (normalWord n y).length = ∑ i : Fin n, y i := by
  induction n with
  | zero => simp [normalWord_def]
  | succ m ih =>
    simp [normalWord_succ m y hy, ih (y := y ∘ Fin.castSucc) (fun i ↦ hy i.castSucc),
      length_normalBlock (Nat.lt_succ_self m) (hy (Fin.last m)), Fin.sum_univ_castSucc]

private theorem signedVal_inv_wordProd_normalBlock_last (m y : ℕ) (hy : y ≤ 2 * m + 1)
    (k : Fin (m + 1)) :
    (((coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m y))⁻¹).signedVal k =
      if (k : ℕ) = m then if y ≤ m then (m : ℤ) + 1 - (y : ℤ) else -((y : ℤ) - (m : ℤ))
      else if (k : ℕ) < (if y ≤ m then m - y else y - m - 1) then ((k : ℕ) : ℤ) + 1
        else ((k : ℕ) : ℤ) + 2 := by
  induction y generalizing k with
  | zero =>
    change (((coxeterSystemRev (m + 1)).wordProd [])⁻¹).signedVal k = _
    rw [CoxeterSystem.wordProd_nil, inv_one, signedVal_one]; have := k.isLt; split_ifs <;> omega
  | succ y ih =>
    rw [normalBlock_succ (Nat.lt_succ_self m) hy, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, coxeterSystemRev_simple, mul_inv_rev, coxeterSimpleRev_inv,
      signedVal_coxeterSimpleRev_mul, ih (Nat.le_of_succ_le hy) k]
    have := k.isLt; simp only [valAct]; split_ifs <;> omega

private theorem wordProd_normalBlock_max (m : ℕ) :
    (coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m (2 * m + 1)) =
      ⟨1, fun j ↦ decide ((j : ℕ) = m)⟩ := by
  refine inv_injective (eq_of_forall_signedVal fun k ↦ ?_)
  rw [signedVal_inv_wordProd_normalBlock_last m (2 * m + 1) le_rfl k]
  have := k.isLt; simp only [inv_def, inv_one, Equiv.Perm.one_apply, signedVal_def]
  by_cases hkm : (k : ℕ) = m
  · simp only [hkm, decide_true, ↓reduceIte]; split_ifs <;> omega
  · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

private def lastPot (m : ℕ) (x : ℤ) : ℤ := if 0 < x then (m : ℤ) + 1 - x else (m : ℤ) - x

private theorem lastPot_wordProd_le (m : ℕ) (ω : List (Fin (m + 1))) :
    lastPot m (((coxeterSystemRev (m + 1)).wordProd ω).signedVal (Fin.last m)) ≤ ω.length := by
  rw [coxeterSystemRev_wordProd]; induction ω with
  | nil => simp [lastPot, Fin.val_last]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, signedVal_coxeterSimpleRev_mul, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hstep (x : ℤ) : lastPot m (valAct i x) ≤ lastPot m x + 1 := by
      simp only [lastPot, valAct]; split_ifs <;> omega
    exact (hstep _).trans (by omega)

private theorem length_wordProd_normalBlock_last (m y : ℕ) (hy : y ≤ 2 * m + 1) :
    (coxeterSystemRev (m + 1)).length
      ((coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m y)) = y := by
  have hmax : (coxeterSystemRev (m + 1)).IsReduced (normalBlock (m + 1) m (2 * m + 1)) := by
    rw [CoxeterSystem.IsReduced, length_normalBlock (Nat.lt_succ_self m) le_rfl]
    refine le_antisymm (((coxeterSystemRev (m + 1)).length_wordProd_le _).trans_eq
      (length_normalBlock (Nat.lt_succ_self m) le_rfl)) ?_
    obtain ⟨ω, hω, heq⟩ := (coxeterSystemRev (m + 1)).exists_isReduced
      ((coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m (2 * m + 1)))
    have hpot := lastPot_wordProd_le m ω
    rw [← heq, wordProd_normalBlock_max, signedVal_def] at hpot
    simp only [Fin.val_last, decide_true, ↓reduceIte, Equiv.Perm.one_apply, neg_one_mul,
      lastPot] at hpot; rw [heq, hω.eq]; split_ifs at hpot <;> omega
  have hsplit : ∀ d, y + d ≤ 2 * m + 1 →
      ∃ s, normalBlock (m + 1) m (y + d) = normalBlock (m + 1) m y ++ s := by
    intro d; induction d with
    | zero => exact fun _ ↦ ⟨[], by simp⟩
    | succ d ih =>
      intro hd; obtain ⟨s, hs⟩ := ih (by omega)
      exact ⟨s ++ [_], by
        rw [show y + (d + 1) = (y + d) + 1 by omega,
          normalBlock_succ (Nat.lt_succ_self m) (by omega), hs, List.append_assoc]⟩
  obtain ⟨s, hs⟩ := hsplit (2 * m + 1 - y) (by omega); rw [Nat.add_sub_of_le hy] at hs
  rw [hs] at hmax; have hred := hmax.take (normalBlock (m + 1) m y).length
  rw [List.take_left] at hred; exact hred.eq.trans (length_normalBlock (Nat.lt_succ_self m) hy)

private theorem not_isLeftDescent_wordProd_normalBlock_last (m y : ℕ) (hy : y ≤ 2 * m + 1)
    {i : Fin (m + 1)} (hi : (i : ℕ) < m) : ¬ (coxeterSystemRev (m + 1)).IsLeftDescent
      ((coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m y)) i := by
  rcases i with ⟨_ | j, hj⟩
  · rw [isLeftDescent_coxeterSystemRev_zero_iff hj,
      signedVal_inv_wordProd_normalBlock_last m y hy ⟨0, hj⟩]
    have hv0 : ((⟨0, hj⟩ : Fin (m + 1)) : ℕ) = 0 := rfl; rw [hv0]
    simp only [show 0 ≠ m by omega, ↓reduceIte]; split_ifs <;> omega
  · rw [isLeftDescent_coxeterSystemRev_succ_iff hj,
      signedVal_inv_wordProd_normalBlock_last m y hy ⟨j + 1, hj⟩,
      signedVal_inv_wordProd_normalBlock_last m y hy ⟨j, Nat.lt_of_succ_lt hj⟩]
    have hv1 : ((⟨j + 1, hj⟩ : Fin (m + 1)) : ℕ) = j + 1 := rfl
    have hv2 : ((⟨j, Nat.lt_of_succ_lt hj⟩ : Fin (m + 1)) : ℕ) = j := rfl
    rw [hv1, hv2]; simp only [show j + 1 ≠ m by omega, show j ≠ m by omega, ↓reduceIte]
    split_ifs <;> omega

private theorem wordProd_normalWord_succ (m : ℕ) (y : Fin (m + 1) → ℕ)
    (hy : ∀ i : Fin (m + 1), y i ≤ 2 * (i : ℕ) + 1) :
    (coxeterSystemRev (m + 1)).wordProd (normalWord (m + 1) y) =
      castLEEmb (Nat.le_succ m)
          ((coxeterSystemRev m).wordProd (normalWord m (y ∘ Fin.castSucc))) *
        (coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m (y (Fin.last m))) := by
  rw [normalWord_succ m y hy, CoxeterSystem.wordProd_append, castLEEmb_eq_parabolicHom,
    CoxeterSystem.parabolicHom_wordProd]

/-- Every bounded Type-$B_n$ normal word (`y i ≤ 2 * i + 1`) is reduced in `coxeterSystemRev n`. -/
theorem isReduced_normalWord {y : Fin n → ℕ} (hy : ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1) :
    (coxeterSystemRev n).IsReduced (normalWord n y) := by
  rw [CoxeterSystem.IsReduced, length_normalWord hy]; induction n with
  | zero => simp [normalWord_def]
  | succ m ih =>
    have hx : castLEEmb (Nat.le_succ m)
        ((coxeterSystemRev m).wordProd (normalWord m (y ∘ Fin.castSucc))) ∈
        (coxeterSystemRev (m + 1)).parabolic {i : Fin (m + 1) | (i : ℕ) < m} := by
      rw [parabolic_lt_eq_range_castLEEmb (Nat.le_succ m)]; exact ⟨_, rfl⟩
    rw [wordProd_normalWord_succ m y hy,
      (coxeterSystemRev (m + 1)).length_mul_of_forall_not_isLeftDescent hx
        (fun _ hi ↦ not_isLeftDescent_wordProd_normalBlock_last m _ (hy (Fin.last m)) hi),
      coxeterSystemRev_length_castLEEmb, ih (y := y ∘ Fin.castSucc) (fun i ↦ hy i.castSucc),
      length_wordProd_normalBlock_last m _ (hy (Fin.last m)), Fin.sum_univ_castSucc]; rfl

/-- The Coxeter length of the product of a bounded normal word `normalWord n y` is `∑ i, y i`. -/
theorem coxeterSystemRev_length_wordProd_normalWord {y : Fin n → ℕ}
    (hy : ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1) :
    (coxeterSystemRev n).length ((coxeterSystemRev n).wordProd (normalWord n y)) =
      ∑ i : Fin n, y i := by
  rw [(isReduced_normalWord hy).eq, length_normalWord hy]

private theorem normalWord_injective (n : ℕ) :
    Function.Injective (fun y : {y : Fin n → ℕ // ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1} ↦
      (coxeterSystemRev n).wordProd (normalWord n y.val)) := by
  induction n with
  | zero => intro ⟨_, _⟩ ⟨_, _⟩ _; exact Subtype.ext (funext fun i ↦ i.elim0)
  | succ m ih =>
    intro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq; dsimp only at heq
    rw [wordProd_normalWord_succ m y₁ hy₁, wordProd_normalWord_succ m y₂ hy₂] at heq
    have hlast (u : SignedPerm m) (c : ℕ) (hc : c ≤ 2 * m + 1) :
        ((castLEEmb (Nat.le_succ m) u *
          (coxeterSystemRev (m + 1)).wordProd (normalBlock (m + 1) m c))⁻¹).signedVal
            (Fin.last m) =
          if c ≤ m then (m : ℤ) + 1 - (c : ℤ) else -((c : ℤ) - (m : ℤ)) := by
      rw [mul_inv_rev, ← map_inv, signedVal_mul]
      have hb : (castLEEmb (Nat.le_succ m) u⁻¹).perm (Fin.last m) = Fin.last m ∧
          (castLEEmb (Nat.le_succ m) u⁻¹).sign (Fin.last m) = false := by simp [castLEEmb]
      rw [hb.1, hb.2, signedVal_inv_wordProd_normalBlock_last m c hc (Fin.last m)]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Fin.val_last]
    have hval := congrArg (fun w : SignedPerm (m + 1) ↦ w⁻¹.signedVal (Fin.last m)) heq
    rw [hlast _ (y₁ (Fin.last m)) (hy₁ (Fin.last m)),
      hlast _ (y₂ (Fin.last m)) (hy₂ (Fin.last m))] at hval
    have hylast : y₁ (Fin.last m) = y₂ (Fin.last m) := by
      have := hy₁ (Fin.last m); have := hy₂ (Fin.last m); split_ifs at hval <;> omega
    rw [hylast] at heq
    have hpre := @ih ⟨y₁ ∘ Fin.castSucc, fun i ↦ hy₁ i.castSucc⟩
      ⟨y₂ ∘ Fin.castSucc, fun i ↦ hy₂ i.castSucc⟩
      (castLEEmb_injective (Nat.le_succ m) (mul_right_cancel heq))
    exact Subtype.ext (funext fun i ↦
      Fin.lastCases hylast (fun j ↦ congrFun (congrArg Subtype.val hpre) j) i)

/-- Bijection `{y : Fin n → ℕ // ∀ i, y i ≤ 2 * i + 1} ≃ SignedPerm n` via `normalWord`. -/
noncomputable def normalWordEquiv (n : ℕ) :
    {y : Fin n → ℕ // ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1} ≃ SignedPerm n :=
  let e : {y : Fin n → ℕ // ∀ i, y i ≤ 2 * (i : ℕ) + 1} ≃ ∀ i : Fin n, Fin (2 * (i : ℕ) + 2) :=
    ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, Nat.lt_succ_of_le (hy i)⟩,
     fun f ↦ ⟨fun i ↦ f i, fun i ↦ Nat.le_of_lt_succ (f i).isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  e.trans (Equiv.ofBijective (fun f ↦ (coxeterSystemRev n).wordProd (normalWord n (e.symm f).val))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(normalWord_injective n).comp e.symm.injective, by
        rw [Fintype.card_pi, card_eq]; simp only [Fintype.card_fin]; induction n with
        | zero => decide
        | succ m ih =>
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ, Nat.factorial_succ]; ring⟩))

@[simp] theorem normalWordEquiv_apply
    (y : {y : Fin n → ℕ // ∀ i : Fin n, y i ≤ 2 * (i : ℕ) + 1}) :
    normalWordEquiv n y = (coxeterSystemRev n).wordProd (normalWord n y.val) := by
  simp [normalWordEquiv]

/-- The maximal normal word `y i = 2 * i + 1` spells `longestElement n`. -/
theorem wordProd_normalWord_longestElement (n : ℕ) :
    (coxeterSystemRev n).wordProd (normalWord n (fun i ↦ 2 * (i : ℕ) + 1)) =
      longestElement n := by
  induction n with
  | zero => exact ext_perm_sign (fun i ↦ i.elim0) fun i ↦ i.elim0
  | succ m ih =>
    rw [wordProd_normalWord_succ m _ (fun _ ↦ le_rfl),
      show ((fun i : Fin (m + 1) ↦ 2 * (i : ℕ) + 1) ∘ Fin.castSucc) =
        fun i : Fin m ↦ 2 * (i : ℕ) + 1 from rfl, ih, Fin.val_last, wordProd_normalBlock_max]
    refine eq_of_forall_signedVal fun k ↦ ?_; rw [signedVal_longestElement, signedVal_mul]
    change (if decide ((k : ℕ) = m) = true then (-1 : ℤ) else 1) *
      (castLEEmb (Nat.le_succ m) (longestElement m)).signedVal k = _
    by_cases hkm : (k : ℕ) = m
    · rw [signedVal_castLEEmb_ge (Nat.le_succ m) (longestElement m) (by omega)]; simp [hkm]
    · rw [signedVal_castLEEmb_lt (Nat.le_succ m) (longestElement m) (by have := k.isLt; omega)]
      simp [hkm]

end LongestAndNormalForm

section PrefixNeg

/-- The signed permutation negating coordinates `< k` and fixing `≥ k` positively. -/
def prefixNeg {n : ℕ} (k : ℕ) : SignedPerm n := ⟨1, fun j ↦ decide ((j : ℕ) < k)⟩

theorem prefixNeg_def (k : ℕ) :
    prefixNeg (n := n) k = ⟨1, fun j ↦ decide ((j : ℕ) < k)⟩ := (rfl)

/-- For `k ≤ n`, `prefixNeg k` equals `castLEEmb hk (longestElement k)`. -/
theorem prefixNeg_eq_castLEEmb_longestElement {k : ℕ} (hk : k ≤ n) :
    prefixNeg (n := n) k = castLEEmb hk (longestElement k) :=
  ext_perm_sign
    (fun j ↦ by
      change (1 : Equiv.Perm (Fin n)) j = extendPerm hk 1 j
      rw [extendPerm_apply]; split_ifs <;> rfl)
    fun _ ↦ by simp [prefixNeg_def, castLEEmb, longestElement_def]

/-- `prefixNeg k` is an involution. -/
@[simp] theorem prefixNeg_mul_self (k : ℕ) : prefixNeg (n := n) k * prefixNeg k = 1 :=
  ext_perm_sign (fun _ ↦ rfl) fun j ↦ by
    rw [prefixNeg_def, mul_sign, Equiv.Perm.one_apply, Bool.xor_self]; rfl

@[simp] theorem prefixNeg_inv (k : ℕ) : (prefixNeg (n := n) k)⁻¹ = prefixNeg k :=
  (eq_inv_of_mul_eq_one_right (prefixNeg_mul_self k)).symm

@[simp] theorem signedVal_prefixNeg (k : ℕ) (j : Fin n) : (prefixNeg k).signedVal j =
    if (j : ℕ) < k then -(((j : ℕ) : ℤ) + 1) else ((j : ℕ) : ℤ) + 1 := by
  rw [prefixNeg_def, signedVal_def]; by_cases hj : (j : ℕ) < k <;> simp [hj]

/-- For `k ≤ n`, `prefixNeg k` belongs to the lower-rank parabolic subgroup `{i | i < k}`. -/
theorem prefixNeg_mem_parabolic_lt {k : ℕ} (hk : k ≤ n) :
    prefixNeg k ∈ (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k} := by
  rw [prefixNeg_eq_castLEEmb_longestElement hk, parabolic_lt_eq_range_castLEEmb hk]; exact ⟨_, rfl⟩

/-- For `k ≤ n`, the Coxeter length of `prefixNeg k` in `coxeterSystemRev n` is `k ^ 2`. -/
theorem length_prefixNeg {k : ℕ} (hk : k ≤ n) :
    (coxeterSystemRev n).length (prefixNeg (n := n) k) = k ^ 2 := by
  rw [prefixNeg_eq_castLEEmb_longestElement hk, coxeterSystemRev_length_castLEEmb,
    length_longestElement]

/-- `prefixNeg k` commutes with every element of the lower-rank parabolic subgroup `{i | i < k}`. -/
theorem commute_prefixNeg_of_mem_parabolic_lt {k : ℕ} (hk : k ≤ n) {u : SignedPerm n}
    (hu : u ∈ (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k}) :
    u * prefixNeg k = prefixNeg k * u := by
  rw [parabolic_lt_eq_range_castLEEmb hk] at hu; obtain ⟨u₀, rfl⟩ := hu
  rw [prefixNeg_eq_castLEEmb_longestElement hk, ← map_mul, ← map_mul, longestElement_mul_comm]

/-- Right multiplication by `prefixNeg k` complements Coxeter length in `k ^ 2` on the parabolic
subgroup `{i | i < k}`. -/
theorem length_mul_prefixNeg_add_length {k : ℕ} (hk : k ≤ n) {u : SignedPerm n}
    (hu : u ∈ (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k}) :
    (coxeterSystemRev n).length (u * prefixNeg k) + (coxeterSystemRev n).length u = k ^ 2 := by
  rw [parabolic_lt_eq_range_castLEEmb hk] at hu; obtain ⟨u₀, rfl⟩ := hu
  rw [prefixNeg_eq_castLEEmb_longestElement hk, ← map_mul, coxeterSystemRev_length_castLEEmb,
    coxeterSystemRev_length_castLEEmb, (isLongest_longestElement k).length_mul_add_length u₀,
    length_longestElement]

/-- Left multiplication by `prefixNeg k` complements Coxeter length in `k ^ 2` on the parabolic
subgroup `{i | i < k}`. -/
theorem length_prefixNeg_mul_add_length {k : ℕ} (hk : k ≤ n) {u : SignedPerm n}
    (hu : u ∈ (coxeterSystemRev n).parabolic {i : Fin n | (i : ℕ) < k}) :
    (coxeterSystemRev n).length (prefixNeg k * u) + (coxeterSystemRev n).length u = k ^ 2 := by
  rw [← commute_prefixNeg_of_mem_parabolic_lt hk hu, length_mul_prefixNeg_add_length hk hu]

end PrefixNeg

section Witnesses

/-- Rank-3 witness: `longestElement 3` has Coxeter length `9` in `coxeterSystemRev 3`. -/
theorem length_longestElement_three :
    (coxeterSystemRev 3).length (longestElement 3) = 9 := by
  rw [length_longestElement]; decide

/-- Rank-3 witness: `prefixNeg 2` has Coxeter length `4` in `coxeterSystemRev 3`. -/
theorem length_prefixNeg_two_three :
    (coxeterSystemRev 3).length (prefixNeg (n := 3) 2) = 4 :=
  length_prefixNeg (by decide)

/-- Rank-3 witness: the bounded normal word for `![1, 2, 4]` is reduced of length `7`. -/
theorem isReduced_normalWord_three_witness :
    (coxeterSystemRev 3).IsReduced (normalWord 3 ![1, 2, 4]) ∧
      (coxeterSystemRev 3).length
        ((coxeterSystemRev 3).wordProd (normalWord 3 ![1, 2, 4])) = 7 := by
  have hy : ∀ i : Fin 3, (![1, 2, 4] : Fin 3 → ℕ) i ≤ 2 * (i : ℕ) + 1 := fun i ↦ by
    fin_cases i <;> decide
  exact ⟨isReduced_normalWord hy, by rw [coxeterSystemRev_length_wordProd_normalWord hy]; decide⟩

end Witnesses

end SignedPerm
