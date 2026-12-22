module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.GeneralElementary
public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence

/-!
# The Dieudonné Determinant over Division Rings

This module constructs the Dieudonné determinant over an arbitrary division ring $D$ following
Artin's inductive presentation:

1. **Matrix-level Dieudonné determinant (`Matrix.dieudonneDet`)**:
   for $M \in M_n(D)$, `Matrix.dieudonneDet M : WithZero (Abelianization Dˣ)` is defined
   inductively on $n$ via the column-$0$ Schur minor `Matrix.minorColZero M p`. It is
   independent of the chosen nonzero pivot in column $0$, satisfies $\det_{\mathrm{D}}(I) = 1$,
   is invariant under left multiplication by elementary transvections
   `TauCeti.transvectionUnit`, scales by `Abelianization.of u` under left multiplication by
   `Matrix.GeneralLinearGroup.diagUpdate`, vanishes when a row or column vanishes, detects
   invertibility (`dieudonneDet_ne_zero_iff_isUnit`), and is multiplicative (`dieudonneDet_mul`).
2. **Group-level Dieudonné determinant (`Matrix.GeneralLinearGroup.dieudonneDet`)**:
   for any finite decidable index type $\iota$, `Matrix.GeneralLinearGroup.dieudonneDet` is a
   group homomorphism `GL ι D →* Abelianization Dˣ` invariant under coordinate reindexing
   (`dieudonneDet_reindexGL`).
3. **Kernel, normality, commutator theorem, and field compatibility**:
   for $2 \le |\iota|$, $\ker(\det_{\mathrm{D}}) = \mathrm{E}_\iota(D)$ (`ker_dieudonneDet`);
   $\mathrm{E}_\iota(D)$ is normal in $\mathrm{GL}_\iota(D)$ for all finite $\iota$
   (`normal_elementarySubgroup`); $[\mathrm{GL}_\iota(D), \mathrm{GL}_\iota(D)] =
   \mathrm{E}_\iota(D)$ when $2 \le |\iota|$ and either $3 \le |\iota|$ or $|D| > 2$
   (`commutator_eq_elementarySubgroup`); and over a field $K$, `dieudonneDet` agrees with
   `Abelianization.of ∘ det` (`dieudonneDet_field_eq`).
4. **Non-vacuity and sharpness witnesses**:
   explicit witnesses over $\mathrm{GL}_2(\mathbb{H})$, $\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$,
   and $\mathrm{GL}_1(\mathbb{H})$.

## References

* Pavel Gvozdevsky, *Commutator lengths in general linear group over a skew-field*,
  arXiv:2008.11773 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace Matrix

section InductiveDet

variable {D : Type*} [DivisionRing D]

/-- The $n \times n$ Schur-complement minor obtained by deleting row $p$ and column $0$ from an
$(n + 1) \times (n + 1)$ matrix $M$ after subtracting the pivot multiple of row $p$. -/
def minorColZero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D)
    (p : Fin (n + 1)) : Matrix (Fin n) (Fin n) D :=
  Matrix.of fun i j ↦
    M (p.succAbove i) j.succ - M (p.succAbove i) 0 * (M p 0)⁻¹ * M p j.succ

/-- Unfolding definition of `Matrix.minorColZero`. -/
theorem minorColZero_def {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D)
    (p : Fin (n + 1)) :
    minorColZero M p = Matrix.of fun i j ↦
      M (p.succAbove i) j.succ - M (p.succAbove i) 0 * (M p 0)⁻¹ * M p j.succ := by
  rfl

/-- Entrywise formula for `Matrix.minorColZero`. -/
@[simp]
theorem minorColZero_apply {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D)
    (p : Fin (n + 1)) (i j : Fin n) :
    minorColZero M p i j =
      M (p.succAbove i) j.succ - M (p.succAbove i) 0 * (M p 0)⁻¹ * M p j.succ := by
  rfl

/-- Inductive Artin definition of the Dieudonné determinant on $M_n(D)$ valued in
`WithZero (Abelianization Dˣ)`. -/
noncomputable def dieudonneDet :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) D → WithZero (Group.Abelianization Dˣ)
  | 0, _ => 1
  | _ + 1, M => by
    classical
    exact if h : ∃ p, M p 0 ≠ 0 then
      let p := Fin.find (fun i ↦ M i 0 ≠ 0) h
      let hp : M p 0 ≠ 0 := Fin.find_spec h
      (Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
          WithZero (Group.Abelianization Dˣ)) *
        dieudonneDet (minorColZero M p)
    else 0

/-- For $0 \times 0$ matrices, `Matrix.dieudonneDet` equals `1`. -/
@[simp]
theorem dieudonneDet_zero (M : Matrix (Fin 0) (Fin 0) D) : dieudonneDet M = 1 := by
  rfl

/-- If column $0$ of a nonempty square matrix vanishes identically, its Dieudonné determinant
is `0`. -/
theorem dieudonneDet_eq_zero_of_col_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D) (h : ∀ i, M i 0 = 0) :
    dieudonneDet M = 0 := by
  classical
  have hno : ¬ ∃ p, M p 0 ≠ 0 := fun ⟨p, hp⟩ ↦ hp (h p)
  rw [dieudonneDet]; split_ifs with hc
  · exact absurd hc hno
  · rfl

private lemma mul_transvectionUnit_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : D)
    (A : Matrix (Fin n) (Fin n) D) (r l : Fin n) :
    ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) r l =
      if r = i then A i l + c * A j l else A r l := by
  change ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) *ᵥ fun k ↦ A k l) r = _
  rw [TauCeti.transvectionUnit_mulVec, Function.update_apply]

private lemma mul_diagUpdate_apply {n : ℕ} (i : Fin n) (u : Dˣ)
    (A : Matrix (Fin n) (Fin n) D) (r l : Fin n) :
    ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * A) r l =
      if r = i then (u : D) * A i l else A r l := by
  change ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) *ᵥ
    fun k ↦ A k l) r = _
  rw [Matrix.GeneralLinearGroup.mulVec_diagUpdate, Function.update_apply]

private lemma mul_permutationGL_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) D) (r l : Fin n) :
    ((TauCeti.permutationGL (k := D) σ : Matrix (Fin n) (Fin n) D) * A) r l = A (σ⁻¹ r) l :=
  Matrix.GeneralLinearGroup.mulVec_permutationGL_apply σ (fun k ↦ A k l) r

private def slidePermAux (n p₀ : ℕ) : ∀ d : ℕ, p₀ + d < n → Equiv.Perm (Fin n)
  | 0, _ => 1
  | d + 1, h =>
    Equiv.swap ⟨p₀ + d, Nat.lt_of_succ_lt h⟩ ⟨p₀ + d + 1, h⟩ *
      slidePermAux n p₀ d (Nat.lt_of_succ_lt h)

private lemma slidePermAux_apply (n p₀ : ℕ) :
    ∀ (d : ℕ) (h : p₀ + d < n) (k : Fin n),
      (slidePermAux n p₀ d h k : ℕ) =
        if (k : ℕ) < p₀ then (k : ℕ)
        else if (k : ℕ) = p₀ then p₀ + d
        else if (k : ℕ) ≤ p₀ + d then (k : ℕ) - 1
        else (k : ℕ)
  | 0, h, k => by
    simp only [slidePermAux, Equiv.Perm.coe_one, id_eq, add_zero]; split_ifs <;> omega
  | d + 1, h, k => by
    have hprev : p₀ + d < n := Nat.lt_of_succ_lt h
    let a : Fin n := ⟨p₀ + d, hprev⟩
    let b : Fin n := ⟨p₀ + d + 1, h⟩
    have hτ := slidePermAux_apply n p₀ d hprev k
    change (Equiv.swap a b (slidePermAux n p₀ d hprev k) : ℕ) = _
    by_cases hk2 : (k : ℕ) = p₀
    · have hτa : slidePermAux n p₀ d hprev k = a :=
        Fin.ext (by dsimp [a]; rw [hτ]; split_ifs <;> omega)
      rw [hτa, Equiv.swap_apply_left]; split_ifs <;> simp [b] <;> omega
    · by_cases hk4 : (k : ℕ) = p₀ + d + 1
      · have hτb : slidePermAux n p₀ d hprev k = b :=
          Fin.ext (by dsimp [b]; rw [hτ]; split_ifs <;> omega)
        rw [hτb, Equiv.swap_apply_right]; split_ifs <;> simp [a] <;> omega
      · have hna : slidePermAux n p₀ d hprev k ≠ a := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [a] at hv; split_ifs at hτ <;> omega
        have hnb : slidePermAux n p₀ d hprev k ≠ b := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp [b] at hv; split_ifs at hτ <;> omega
        rw [Equiv.swap_apply_of_ne_of_ne hna hnb, hτ]; split_ifs <;> omega

private lemma batchRowAdd_det {n : ℕ}
    (htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : D) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) =
        dieudonneDet A)
    (q₀ : Fin n) (c : Fin n → D) (A : Matrix (Fin n) (Fin n) D) :
    ∀ s : Finset (Fin n), q₀ ∉ s →
      dieudonneDet (Matrix.of fun r l ↦ if r ∈ s then A r l + c r * A q₀ l else A r l) =
        dieudonneDet A := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun r l ↦
        if r ∈ (∅ : Finset (Fin n)) then A r l + c r * A q₀ l else A r l) = A := by ext r l; simp
    rw [h0]
  | @insert i s his ih =>
    have hiq : i ≠ q₀ := fun h ↦ hs (h ▸ Finset.mem_insert_self i s)
    have hqs : q₀ ∉ s := fun h ↦ hs (Finset.mem_insert_of_mem h)
    let X : Matrix (Fin n) (Fin n) D :=
      Matrix.of fun r l ↦ if r ∈ s then A r l + c r * A q₀ l else A r l
    have hstep :
        (Matrix.of fun r l ↦ if r ∈ insert i s then A r l + c r * A q₀ l else A r l) =
          (TauCeti.transvectionUnit hiq (c i) : Matrix (Fin n) (Fin n) D) * X := by
      ext r l; rw [mul_transvectionUnit_apply]
      by_cases hri : r = i
      · subst hri; dsimp [X]
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_insert_self r s) hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn),
          ite_eq_right_iff.mpr (fun h ↦ absurd h his),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hqs)]
      · dsimp [X]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri)]; simp [Finset.mem_insert, hri]
    rw [hstep, htrans hiq (c i) X]; exact ih hqs

private lemma swap_det_mul {n : ℕ}
    (htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : D) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) =
        dieudonneDet A)
    (hdiag : ∀ (i : Fin n) (u : Dˣ) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * A) =
        (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A)
    {a b : Fin n} (hab : a ≠ b) (B : Matrix (Fin n) (Fin n) D) :
    dieudonneDet
        ((TauCeti.permutationGL (k := D) (Equiv.swap a b) : Matrix (Fin n) (Fin n) D) * B) =
      (Group.Abelianization.of (-1 : Dˣ)
        : WithZero (Group.Abelianization Dˣ)) * dieudonneDet B := by
  rw [← Matrix.GeneralLinearGroup.offDiagSwap_one_eq_permutationGL hab,
    Matrix.GeneralLinearGroup.offDiagSwap_one_eq_diagUpdate_mul_weyl,
    TauCeti.transvectionWeylElement_def]
  simp only [Units.val_mul, mul_assoc]; rw [hdiag, htrans, htrans, htrans]

private lemma slidePermAux_det_mul {n p₀ : ℕ}
    (htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : D) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) =
        dieudonneDet A)
    (hdiag : ∀ (i : Fin n) (u : Dˣ) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * A) =
        (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A) :
    ∀ (d : ℕ) (h : p₀ + d < n) (B : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.permutationGL (k := D) (slidePermAux n p₀ d h) :
          Matrix (Fin n) (Fin n) D) * B) =
        ((Group.Abelianization.of (-1 : Dˣ) ^ d : Group.Abelianization Dˣ) :
          WithZero (Group.Abelianization Dˣ)) * dieudonneDet B
  | 0, _, B => by simp [slidePermAux]
  | d + 1, h, B => by
    have hprev : p₀ + d < n := Nat.lt_of_succ_lt h
    let a : Fin n := ⟨p₀ + d, hprev⟩; let b : Fin n := ⟨p₀ + d + 1, h⟩
    have hab : a ≠ b := fun heq ↦ by have := congrArg Fin.val heq; dsimp [a, b] at this; omega
    change dieudonneDet ((TauCeti.permutationGL (k := D)
        (Equiv.swap a b * slidePermAux n p₀ d hprev) : Matrix (Fin n) (Fin n) D) * B) = _
    rw [map_mul, Units.val_mul, mul_assoc, swap_det_mul htrans hdiag hab,
      slidePermAux_det_mul htrans hdiag d hprev B, ← mul_assoc, ← WithZero.coe_mul, pow_succ']

private lemma pivot_pair_eq {n : ℕ}
    (htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : D) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) =
        dieudonneDet A)
    (hdiag : ∀ (i : Fin n) (u : Dˣ) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * A) =
        (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D) {p q : Fin (n + 1)} (hpq : p < q)
    (hp : M p 0 ≠ 0) (hq : M q 0 ≠ 0) :
    (Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
        WithZero (Group.Abelianization Dˣ)) * dieudonneDet (minorColZero M p) =
      (Group.Abelianization.of ((-1 : Dˣ) ^ (q : ℕ) * Units.mk0 (M q 0) hq) :
        WithZero (Group.Abelianization Dˣ)) * dieudonneDet (minorColZero M q) := by
  classical
  have hq0 : q ≠ 0 := Fin.ne_zero_of_lt hpq
  let q₀ : Fin n := q.pred hq0
  have hqp : p.succAbove q₀ = q := Fin.succAbove_pred_of_lt p q hpq
  have hqval : (q : ℕ) = (q₀ : ℕ) + 1 := by simp [q₀]; omega
  have hpq_le : (p : ℕ) ≤ (q₀ : ℕ) := by have : (p : ℕ) < (q : ℕ) := hpq; omega
  let d : ℕ := (q₀ : ℕ) - (p : ℕ)
  have hd_lt : (p : ℕ) + d < n := by have := q₀.isLt; dsimp [d]; omega
  have hsub : (p : ℕ) + d = (q₀ : ℕ) := by dsimp [d]; omega
  let σ : Equiv.Perm (Fin n) := slidePermAux n (p : ℕ) d hd_lt
  let A : Matrix (Fin n) (Fin n) D := minorColZero M p
  let c : Fin n → D := fun i ↦ -M (p.succAbove i) 0 * (M q 0)⁻¹
  let A' : Matrix (Fin n) (Fin n) D := Matrix.of fun i l ↦
    if i ∈ Finset.univ.erase q₀ then A i l + c i * A q₀ l else A i l
  let u : Dˣ := -Units.mk0 (M p 0) hp * (Units.mk0 (M q 0) hq)⁻¹
  let A'' : Matrix (Fin n) (Fin n) D :=
    (Matrix.GeneralLinearGroup.diagUpdate q₀ u : Matrix (Fin n) (Fin n) D) * A'
  have hA'' : dieudonneDet A'' =
      (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A := by
    rw [hdiag, batchRowAdd_det htrans q₀ c A (Finset.univ.erase q₀) (Finset.notMem_erase _ _)]
  have hAq0 : ∀ l : Fin n, A q₀ l = M q l.succ - M q 0 * (M p 0)⁻¹ * M p l.succ := fun l ↦ by
    simp [A, minorColZero_apply, hqp]
  have hA'_apply : ∀ i l : Fin n, A' i l =
      if i = q₀ then M q l.succ - M q 0 * (M p 0)⁻¹ * M p l.succ
      else M (p.succAbove i) l.succ - M (p.succAbove i) 0 * (M q 0)⁻¹ * M q l.succ := by
    intro i l
    by_cases hi : i = q₀
    · subst hi; simp [A', hAq0 l]
    · have him : i ∈ Finset.univ.erase q₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      dsimp [A']
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd him hn),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi), hAq0 l]
      simp only [A, minorColZero_apply, c]
      rw [mul_sub]; simp only [neg_mul, sub_neg_eq_add, mul_assoc]
      rw [← mul_assoc (M q 0)⁻¹, inv_mul_cancel₀ hq, one_mul]
      simp only [sub_eq_add_neg]; abel
  have hA''_apply : ∀ i l : Fin n, A'' i l =
      if i = q₀ then M p l.succ - M p 0 * (M q 0)⁻¹ * M q l.succ
      else M (p.succAbove i) l.succ - M (p.succAbove i) 0 * (M q 0)⁻¹ * M q l.succ := by
    intro i l
    have hA''_val : A'' i l = if i = q₀ then (u : D) * A' q₀ l else A' i l :=
      mul_diagUpdate_apply q₀ u A' i l
    rw [hA''_val, hA'_apply q₀ l, hA'_apply i l]
    by_cases hi : i = q₀
    · subst hi
      simp only [↓reduceIte, u, Units.val_mul, Units.val_neg, Units.val_mk0,
        Units.val_inv_eq_inv_val]
      rw [mul_sub]; simp only [neg_mul, sub_neg_eq_add, mul_assoc]
      rw [← mul_assoc (M q 0)⁻¹, inv_mul_cancel₀ hq, one_mul, mul_inv_cancel_left₀ hp]
      simp only [sub_eq_add_neg]; abel
    · simp [hi]
  have hA''_perm :
      A'' = (TauCeti.permutationGL (k := D) σ : Matrix (Fin n) (Fin n) D) * minorColZero M q := by
    have hrow : ∀ k l : Fin n, minorColZero M q k l = A'' (σ k) l := by
      intro k l
      have hσv := slidePermAux_apply n (p : ℕ) d hd_lt k
      have hrow_idx : (if σ k = q₀ then p else p.succAbove (σ k)) = q.succAbove k := by
        apply Fin.ext
        by_cases h1 : (k : ℕ) < (p : ℕ)
        · have hsk : (σ k : ℕ) = k := by rw [hσv]; split_ifs; omega
          have hne : σ k ≠ q₀ := fun h ↦ by have := congrArg Fin.val h; omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
            Fin.succAbove_of_castSucc_lt p _ (Fin.lt_def.mpr (by simp [hsk, h1])),
            Fin.succAbove_of_castSucc_lt q _ (Fin.lt_def.mpr (by simp; omega))]
          simp [hsk]
        · by_cases h2 : (k : ℕ) = (p : ℕ)
          · have hsk : σ k = q₀ := Fin.ext (by rw [hσv]; split_ifs; omega)
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hsk hn),
              Fin.succAbove_of_castSucc_lt q _ (Fin.lt_def.mpr (by simp; omega))]
            simp [h2]
          · by_cases h3 : (k : ℕ) ≤ (q₀ : ℕ)
            · have hsk : (σ k : ℕ) = (k : ℕ) - 1 := by rw [hσv]; split_ifs <;> omega
              have hne : σ k ≠ q₀ := fun h ↦ by have := congrArg Fin.val h; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
                Fin.succAbove_of_le_castSucc p _ (Fin.le_def.mpr (by simp; omega)),
                Fin.succAbove_of_castSucc_lt q _ (Fin.lt_def.mpr (by simp; omega))]
              simp [hsk]; omega
            · have hsk : (σ k : ℕ) = k := by rw [hσv]; split_ifs <;> omega
              have hne : σ k ≠ q₀ := fun h ↦ by have := congrArg Fin.val h; omega
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
                Fin.succAbove_of_le_castSucc p _ (Fin.le_def.mpr (by simp; omega)),
                Fin.succAbove_of_le_castSucc q _ (Fin.le_def.mpr (by simp; omega))]
              simp [hsk]
      rw [hA''_apply (σ k) l, minorColZero_apply]
      by_cases hkq : σ k = q₀
      · have hidx : p = q.succAbove k := by simpa [hkq] using hrow_idx
        simp [hkq, hidx]
      · have hidx : p.succAbove (σ k) = q.succAbove k := by simpa [hkq] using hrow_idx
        simp [hkq, hidx]
    ext i l
    rw [mul_permutationGL_apply, hrow (σ⁻¹ i) l, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hA''_perm, slidePermAux_det_mul htrans hdiag d hd_lt (minorColZero M q)] at hA''
  have hinv_u :
      Group.Abelianization.of u⁻¹ *
          Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) =
        Group.Abelianization.of ((-1 : Dˣ) ^ ((p : ℕ) + 1) * Units.mk0 (M q 0) hq) := by
    have hu_inv : u⁻¹ = Units.mk0 (M q 0) hq * (-1 : Dˣ) * (Units.mk0 (M p 0) hp)⁻¹ := by simp [u]
    rw [hu_inv]; simp only [map_mul, map_inv, map_pow]
    calc
      Group.Abelianization.of (Units.mk0 (M q 0) hq) * Group.Abelianization.of (-1 : Dˣ) *
          (Group.Abelianization.of (Units.mk0 (M p 0) hp))⁻¹ *
          (Group.Abelianization.of (-1 : Dˣ) ^ (p : ℕ) *
            Group.Abelianization.of (Units.mk0 (M p 0) hp))
        = (Group.Abelianization.of (-1 : Dˣ) ^ (p : ℕ) * Group.Abelianization.of (-1 : Dˣ)) *
            Group.Abelianization.of (Units.mk0 (M q 0) hq) *
            ((Group.Abelianization.of (Units.mk0 (M p 0) hp))⁻¹ *
              Group.Abelianization.of (Units.mk0 (M p 0) hp)) := by ac_rfl
      _ = Group.Abelianization.of (-1 : Dˣ) ^ ((p : ℕ) + 1) *
            Group.Abelianization.of (Units.mk0 (M q 0) hq) := by
          rw [inv_mul_cancel, mul_one, pow_succ]
  have hmul :
      (Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
          WithZero (Group.Abelianization Dˣ)) * dieudonneDet A =
        ((Group.Abelianization.of u⁻¹ *
            Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
            Group.Abelianization Dˣ) : WithZero (Group.Abelianization Dˣ)) *
          ((Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A) := by
    rw [← mul_assoc, ← WithZero.coe_mul, mul_comm (Group.Abelianization.of u⁻¹), mul_assoc, map_inv,
      inv_mul_cancel, mul_one]
  rw [show minorColZero M p = A from rfl, hmul, hinv_u, ← hA'', ← mul_assoc, ← WithZero.coe_mul]
  congr 2
  have hexp : (p : ℕ) + 1 + d = (q : ℕ) := by dsimp [d]; omega
  simp only [map_mul, map_pow]; rw [mul_right_comm, ← pow_add, hexp]

private lemma exists_succAbove_eq_of_ne {n : ℕ} {p i : Fin (n + 1)} (hpi : p ≠ i) :
    ∃ i' : Fin n, p.succAbove i' = i := by
  by_cases hi : i < p
  · exact ⟨i.castPred (Fin.ne_last_of_lt hi), Fin.succAbove_castPred_of_lt p i hi⟩
  · have hlt : p < i := lt_of_le_of_ne (Fin.not_lt.mp hi) hpi
    exact ⟨i.pred (Fin.ne_zero_of_lt hlt), Fin.succAbove_pred_of_lt p i hlt⟩

private lemma pivot_eq_of_inductive {n : ℕ}
    (htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : D) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * A) =
        dieudonneDet A)
    (hdiag : ∀ (i : Fin n) (u : Dˣ) (A : Matrix (Fin n) (Fin n) D),
      dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * A) =
        (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet A)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D) {p : Fin (n + 1)} (hp : M p 0 ≠ 0) :
    dieudonneDet M =
      (Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
          WithZero (Group.Abelianization Dˣ)) * dieudonneDet (minorColZero M p) := by
  classical
  have hex : ∃ q, M q 0 ≠ 0 := ⟨p, hp⟩
  rw [dieudonneDet]; split_ifs with hc
  · let p₀ := Fin.find (fun i ↦ M i 0 ≠ 0) hc
    have hp₀ : M p₀ 0 ≠ 0 := Fin.find_spec hc
    have hle : p₀ ≤ p := Fin.find_le hp
    rcases hle.eq_or_lt with hpeq | hplt
    · subst hpeq; rfl
    · exact pivot_pair_eq htrans hdiag M hplt hp₀ hp
  · exact absurd hex hc

private lemma dieudonneDet_inductive :
    ∀ n : ℕ,
      (dieudonneDet (1 : Matrix (Fin n) (Fin n) D) = 1) ∧
      (∀ {i j : Fin n} (hij : i ≠ j) (c : D) (M : Matrix (Fin n) (Fin n) D),
        dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * M) =
          dieudonneDet M) ∧
      (∀ (i : Fin n) (u : Dˣ) (M : Matrix (Fin n) (Fin n) D),
        dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * M) =
          (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet M)
  | 0 => ⟨rfl, fun hij _ _ ↦ absurd (Subsingleton.elim _ _) hij, fun i _ _ ↦ Fin.elim0 i⟩
  | n + 1 => by
    obtain ⟨hone_prev, htrans_prev, hdiag_prev⟩ := dieudonneDet_inductive n
    have hpivot (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D) {p : Fin (n + 1)} (hp : M p 0 ≠ 0) :=
      pivot_eq_of_inductive htrans_prev hdiag_prev M hp
    have hone : dieudonneDet (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) D) = 1 := by
      have h00 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) D) 0 0 ≠ 0 := by simp
      rw [hpivot 1 h00]
      have hmin : minorColZero (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) D) 0 = 1 := by
        ext i j; simp [minorColZero_apply, Matrix.one_apply, Fin.succ_inj]
      have h1u : ((-1 : Dˣ) ^ ((0 : Fin (n + 1)) : ℕ) *
          Units.mk0 ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) D) 0 0) h00) = 1 := by ext; simp
      rw [hmin, hone_prev, h1u, map_one, WithZero.coe_one, one_mul]
    have htrans :
        ∀ {i j : Fin (n + 1)} (hij : i ≠ j) (c : D) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D),
          dieudonneDet
              ((TauCeti.transvectionUnit hij c : Matrix (Fin (n + 1)) (Fin (n + 1)) D) * M) =
            dieudonneDet M := by
      intro i j hij c M
      let N := (TauCeti.transvectionUnit hij c : Matrix (Fin (n + 1)) (Fin (n + 1)) D) * M
      have hN (r l) : N r l = if r = i then M i l + c * M j l else M r l :=
        mul_transvectionUnit_apply hij c M r l
      by_cases hcol : ∀ k, M k 0 = 0
      · have hcolN : ∀ k, N k 0 = 0 := fun k ↦ by rw [hN]; split_ifs <;> simp [hcol]
        rw [dieudonneDet_eq_zero_of_col_zero N hcolN, dieudonneDet_eq_zero_of_col_zero M hcol]
      · push Not at hcol
        by_cases hother : ∃ p, p ≠ i ∧ M p 0 ≠ 0
        · obtain ⟨p, hpi, hp⟩ := hother
          have hNp : N p 0 = M p 0 := by simp [hN, hpi]
          have hpN : N p 0 ≠ 0 := hNp ▸ hp
          have hu : Units.mk0 (N p 0) hpN = Units.mk0 (M p 0) hp := Units.ext hNp
          rw [hpivot N hpN, hpivot M hp, hu]; congr 1
          obtain ⟨i', hi'⟩ := exists_succAbove_eq_of_ne hpi
          by_cases hjp : j = p
          · subst hjp
            have hmin : minorColZero N j = minorColZero M j := by
              ext r l; rw [minorColZero_apply, minorColZero_apply, hNp]
              by_cases hri : r = i'
              · subst hri
                simp only [hN, hi', ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hpi)]
                rw [add_mul, mul_assoc c, mul_inv_cancel₀ hp, mul_one, add_mul]; abel
              · have hrne : j.succAbove r ≠ i :=
                  fun h ↦ hri (Fin.succAbove_right_injective (h.trans hi'.symm))
                simp [hN, hrne, hpi]
            rw [hmin]
          · obtain ⟨j', hj'⟩ := exists_succAbove_eq_of_ne (Ne.symm hjp)
            have hij' : i' ≠ j' := fun h ↦ hij (hi'.symm.trans (h ▸ hj'))
            have hmin : minorColZero N p =
                (TauCeti.transvectionUnit hij' c : Matrix (Fin n) (Fin n) D) *
                  minorColZero M p := by
              ext r l; rw [minorColZero_apply, mul_transvectionUnit_apply, hNp]
              by_cases hri : r = i'
              · subst hri
                rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), minorColZero_apply,
                  minorColZero_apply, hi', hj']
                simp only [hN, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hpi)]
                rw [mul_sub]; simp only [add_mul, sub_eq_add_neg, neg_add, mul_assoc]; abel
              · have hrne : p.succAbove r ≠ i :=
                  fun h ↦ hri (Fin.succAbove_right_injective (h.trans hi'.symm))
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri), minorColZero_apply]
                simp [hN, hrne, hpi]
            rw [hmin, htrans_prev hij' c]
        · push Not at hother
          obtain ⟨p₀, hp₀⟩ := hcol
          obtain rfl : p₀ = i := by by_contra hne; exact hp₀ (hother p₀ hne)
          have hj0 : M j 0 = 0 := hother j hij.symm
          have hNi : N p₀ 0 = M p₀ 0 := by simp [hN, hj0]
          have hiN : N p₀ 0 ≠ 0 := hNi ▸ hp₀
          have hu : Units.mk0 (N p₀ 0) hiN = Units.mk0 (M p₀ 0) hp₀ := Units.ext hNi
          rw [hpivot N hiN, hpivot M hp₀, hu]; congr 1
          have hmin : minorColZero N p₀ = minorColZero M p₀ := by
            ext r l
            have hne : p₀.succAbove r ≠ p₀ := Fin.succAbove_ne p₀ r
            have h0 : M (p₀.succAbove r) 0 = 0 := hother _ hne
            simp [minorColZero_apply, hN, hne, h0]
          rw [hmin]
    have hdiag :
        ∀ (i : Fin (n + 1)) (u : Dˣ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D),
          dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u :
              Matrix (Fin (n + 1)) (Fin (n + 1)) D) * M) =
            (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet M := by
      intro i u M
      let N : Matrix (Fin (n + 1)) (Fin (n + 1)) D :=
        (Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin (n + 1)) (Fin (n + 1)) D) * M
      have hN (r l) : N r l = if r = i then (u : D) * M i l else M r l :=
        mul_diagUpdate_apply i u M r l
      by_cases hcol : ∀ k, M k 0 = 0
      · have hcolN : ∀ k, N k 0 = 0 := fun k ↦ by rw [hN]; split_ifs <;> simp [hcol]
        rw [dieudonneDet_eq_zero_of_col_zero N hcolN, dieudonneDet_eq_zero_of_col_zero M hcol,
          mul_zero]
      · push Not at hcol
        by_cases hi0 : M i 0 ≠ 0
        · have hNi : N i 0 = (u : D) * M i 0 := by simp [hN]
          have hiN : N i 0 ≠ 0 := by rw [hNi]; exact mul_ne_zero u.ne_zero hi0
          rw [hpivot N hiN, hpivot M hi0]
          have hmin : minorColZero N i = minorColZero M i := by
            ext r l
            have hne : i.succAbove r ≠ i := Fin.succAbove_ne i r
            have hN1 : N (i.succAbove r) l.succ = M (i.succAbove r) l.succ := by simp [hN, hne]
            have hN0 : N (i.succAbove r) 0 = M (i.succAbove r) 0 := by simp [hN, hne]
            have hNl : N i l.succ = (u : D) * M i l.succ := by simp [hN]
            rw [minorColZero_apply, minorColZero_apply, hN1, hN0, hNi, hNl, _root_.mul_inv_rev,
              mul_assoc (M (i.succAbove r) 0), mul_assoc (M i 0)⁻¹,
              inv_mul_cancel_left₀ u.ne_zero, ← mul_assoc]
          have hmk : Units.mk0 (N i 0) hiN = u * Units.mk0 (M i 0) hi0 := Units.ext hNi
          have hu : Group.Abelianization.of ((-1 : Dˣ) ^ (i : ℕ) * Units.mk0 (N i 0) hiN) =
              Group.Abelianization.of u *
                Group.Abelianization.of ((-1 : Dˣ) ^ (i : ℕ) * Units.mk0 (M i 0) hi0) := by
            rw [hmk, map_mul, map_mul, map_mul]; ac_rfl
          rw [hmin, hu, WithZero.coe_mul, mul_assoc]
        · obtain ⟨p, hp⟩ := hcol
          have hpi : p ≠ i := fun h ↦ hi0 (h ▸ hp)
          have hNp : N p 0 = M p 0 := by simp [hN, hpi]
          have hpN : N p 0 ≠ 0 := hNp ▸ hp
          have hu : Units.mk0 (N p 0) hpN = Units.mk0 (M p 0) hp := Units.ext hNp
          rw [hpivot N hpN, hpivot M hp, hu]
          obtain ⟨i', hi'⟩ := exists_succAbove_eq_of_ne hpi
          have hmin : minorColZero N p =
              (Matrix.GeneralLinearGroup.diagUpdate i' u : Matrix (Fin n) (Fin n) D) *
                minorColZero M p := by
            ext r l; rw [minorColZero_apply, mul_diagUpdate_apply, hNp]
            by_cases hri : r = i'
            · subst hri
              rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), minorColZero_apply, hi']
              have hMi0 : M i 0 = 0 := not_not.mp hi0; simp [hN, hMi0]
            · have hrne : p.succAbove r ≠ i :=
                fun h ↦ hri (Fin.succAbove_right_injective (h.trans hi'.symm))
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hri), minorColZero_apply]
              simp [hN, hrne, hpi]
          rw [hmin, hdiag_prev i' u, mul_left_comm]
    exact ⟨hone, htrans, hdiag⟩

/-- **Artin's pivot-independence theorem**: for any $(n + 1) \times (n + 1)$ matrix $M$ over $D$
and any row $p$ with $M_{p,0} \ne 0$, `Matrix.dieudonneDet M` equals the signed pivot class
times `Matrix.dieudonneDet (minorColZero M p)`. -/
theorem dieudonneDet_eq_of_col_zero_ne_zero {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) D) {p : Fin (n + 1)} (hp : M p 0 ≠ 0) :
    dieudonneDet M =
      (Group.Abelianization.of ((-1 : Dˣ) ^ (p : ℕ) * Units.mk0 (M p 0) hp) :
          WithZero (Group.Abelianization Dˣ)) *
        dieudonneDet (minorColZero M p) := by
  obtain ⟨_, htrans, hdiag⟩ := dieudonneDet_inductive (D := D) n
  exact pivot_eq_of_inductive htrans hdiag M hp

/-- The Dieudonné determinant of the identity matrix is `1`. -/
@[simp]
theorem dieudonneDet_one {n : ℕ} : dieudonneDet (1 : Matrix (Fin n) (Fin n) D) = 1 :=
  (dieudonneDet_inductive n).1

/-- Left multiplication by an elementary transvection `TauCeti.transvectionUnit hij c`
preserves `Matrix.dieudonneDet`. -/
theorem dieudonneDet_transvectionUnit_mul {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : D)
    (M : Matrix (Fin n) (Fin n) D) :
    dieudonneDet ((TauCeti.transvectionUnit hij c : Matrix (Fin n) (Fin n) D) * M) =
      dieudonneDet M :=
  (dieudonneDet_inductive n).2.1 hij c M

/-- Left multiplication by a single-entry diagonal update
`Matrix.GeneralLinearGroup.diagUpdate i u` scales `Matrix.dieudonneDet` by
`Abelianization.of u`. -/
theorem dieudonneDet_diagUpdate_mul {n : ℕ} (i : Fin n) (u : Dˣ)
    (M : Matrix (Fin n) (Fin n) D) :
    dieudonneDet ((Matrix.GeneralLinearGroup.diagUpdate i u : Matrix (Fin n) (Fin n) D) * M) =
      (Group.Abelianization.of u : WithZero (Group.Abelianization Dˣ)) * dieudonneDet M :=
  (dieudonneDet_inductive n).2.2 i u M

/-- If a row of $M \in M_n(D)$ vanishes identically, then `Matrix.dieudonneDet M = 0`. -/
theorem dieudonneDet_eq_zero_of_row_zero :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) D) (i : Fin n),
      (∀ j, M i j = 0) → dieudonneDet M = 0
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, M, i, hi => by
    by_cases hcol : ∀ k, M k 0 = 0
    · exact dieudonneDet_eq_zero_of_col_zero M hcol
    · push Not at hcol
      obtain ⟨p, hp⟩ := hcol
      have hpi : p ≠ i := fun h ↦ hp (h ▸ hi 0)
      obtain ⟨i', hi'⟩ := exists_succAbove_eq_of_ne hpi
      rw [dieudonneDet_eq_of_col_zero_ne_zero M hp]
      have hrow : ∀ j : Fin n, minorColZero M p i' j = 0 := fun j ↦ by
        rw [minorColZero_apply, hi', hi, hi, zero_mul, zero_mul, sub_zero]
      rw [dieudonneDet_eq_zero_of_row_zero (minorColZero M p) i' hrow, mul_zero]

private lemma dieudonneDet_gl_exists_mul (n : ℕ) (g : GL (Fin n) D) :
    ∃ q : Group.Abelianization Dˣ, ∀ M : Matrix (Fin n) (Fin n) D,
      dieudonneDet ((g : Matrix (Fin n) (Fin n) D) * M) =
        (q : WithZero (Group.Abelianization Dˣ)) * dieudonneDet M := by
  let H : Subgroup (GL (Fin n) D) :=
    { carrier := {x | ∃ q : Group.Abelianization Dˣ, ∀ M : Matrix (Fin n) (Fin n) D,
        dieudonneDet ((x : Matrix (Fin n) (Fin n) D) * M) =
          (q : WithZero (Group.Abelianization Dˣ)) * dieudonneDet M}
      one_mem' := ⟨1, fun M ↦ by simp⟩
      mul_mem' := by
        rintro x y ⟨qx, hx⟩ ⟨qy, hy⟩
        refine ⟨qx * qy, fun M ↦ ?_⟩
        rw [Units.val_mul, Matrix.mul_assoc, hx, hy, WithZero.coe_mul, mul_assoc]
      inv_mem' := by
        rintro x ⟨qx, hx⟩
        refine ⟨qx⁻¹, fun M ↦ ?_⟩
        have hM : dieudonneDet M = (qx : WithZero (Group.Abelianization Dˣ)) *
            dieudonneDet (((x⁻¹ : GL (Fin n) D) : Matrix (Fin n) (Fin n) D) * M) := by
          rw [← hx, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.one_mul]
        rw [hM, ← mul_assoc, ← WithZero.coe_mul, inv_mul_cancel, WithZero.coe_one, one_mul] }
  have hD : TauCeti.diagonalSubgroup (Fin n) D ≤ H := by
    rw [TauCeti.diagonalSubgroup_eq_closure_diagUpdate, Subgroup.closure_le]
    rintro _ ⟨i, u, rfl⟩
    exact ⟨Group.Abelianization.of u, fun M ↦ dieudonneDet_diagUpdate_mul i u M⟩
  have hGE : TauCeti.generalElementarySubgroup (Fin n) D ≤ H := by
    rw [TauCeti.generalElementarySubgroup_def]
    refine sup_le ?_ hD
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    exact ⟨1, fun M ↦ by
      rw [dieudonneDet_transvectionUnit_mul hij c M, WithZero.coe_one, one_mul]⟩
  rw [TauCeti.generalElementarySubgroup_eq_top_of_divisionRing] at hGE
  exact hGE (Subgroup.mem_top g)

private def succAboveEquiv {n : ℕ} (p : Fin (n + 1)) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ ↦ p) p.succAbove
  invFun k :=
    if hk : k = p then Sum.inl 0
    else if hlt : k < p then Sum.inr (k.castPred (Fin.ne_last_of_lt hlt))
    else Sum.inr (k.pred (Fin.ne_zero_of_lt (lt_of_le_of_ne (Fin.not_lt.mp hlt) (Ne.symm hk))))
  left_inv := by
    rintro (x | x)
    · simp [Fin.eq_zero x]
    · have hne : p.succAbove x ≠ p := Fin.succAbove_ne p x
      by_cases hlt : p.succAbove x < p
      · have hinj : (p.succAbove x).castPred (Fin.ne_last_of_lt hlt) = x :=
          p.succAbove_right_injective (Fin.succAbove_castPred_of_lt p _ hlt)
        simp [hne, hlt, hinj]
      · have hgt : p < p.succAbove x := lt_of_le_of_ne (Fin.not_lt.mp hlt) hne.symm
        have hinj : (p.succAbove x).pred (Fin.ne_zero_of_lt hgt) = x :=
          p.succAbove_right_injective (Fin.succAbove_pred_of_lt p _ hgt)
        simp [hne, hlt, hinj]
  right_inv k := by
    by_cases hk : k = p
    · simp [hk]
    · by_cases hlt : k < p
      · simp [hk, hlt, Fin.succAbove_castPred_of_lt]
      · simp [hk, hlt,
          Fin.succAbove_pred_of_lt p k (lt_of_le_of_ne (Fin.not_lt.mp hlt) (Ne.symm hk))]

private lemma isUnit_of_dieudonneDet_ne_zero :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) D), dieudonneDet M ≠ 0 → IsUnit M
  | 0, M, _ => by rw [Subsingleton.elim M 1]; exact isUnit_one
  | n + 1, M, hdet => by
    have hcol : ∃ p, M p 0 ≠ 0 := by
      by_contra h; push Not at h; exact hdet (dieudonneDet_eq_zero_of_col_zero M h)
    obtain ⟨p, hp⟩ := hcol
    rw [dieudonneDet_eq_of_col_zero_ne_zero M hp] at hdet
    obtain ⟨S, hS⟩ :=
      isUnit_of_dieudonneDet_ne_zero (minorColZero M p) (right_ne_zero_of_mul hdet)
    let eSymm := succAboveEquiv p
    let e₀Symm := succAboveEquiv (0 : Fin (n + 1))
    let M' : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D := M.submatrix eSymm e₀Symm
    let W : Matrix (Fin 1) (Fin 1) D := Matrix.of fun _ _ ↦ M p 0
    let WInv : Matrix (Fin 1) (Fin 1) D := Matrix.of fun _ _ ↦ (M p 0)⁻¹
    let P : Matrix (Fin 1) (Fin n) D := Matrix.of fun _ j ↦ M p j.succ
    let Q : Matrix (Fin n) (Fin 1) D := Matrix.of fun i _ ↦ M (p.succAbove i) 0
    let R : Matrix (Fin n) (Fin n) D := Matrix.of fun i j ↦ M (p.succAbove i) j.succ
    have hWW : W * WInv = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [W, WInv, Matrix.mul_apply, mul_inv_cancel₀ hp]
    have hWInvW : WInv * W = 1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp [W, WInv, Matrix.mul_apply, inv_mul_cancel₀ hp]
    have hSchur : R - Q * WInv * P = (S : Matrix (Fin n) (Fin n) D) := by
      rw [hS]; ext i j
      simp [R, Q, WInv, P, Matrix.mul_apply, minorColZero_apply, mul_assoc]
    have hM' : M' = fromBlocks W P Q R := by
      ext (i | i) (j | j) <;>
        simp [M', eSymm, e₀Symm, succAboveEquiv, W, P, Q, R, Fin.eq_zero, Fin.succAbove_zero]
    let L : (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D)ˣ :=
      { val := fromBlocks 1 0 (Q * WInv) 1
        inv := fromBlocks 1 0 (-(Q * WInv)) 1
        val_inv := by simp [fromBlocks_multiply]
        inv_val := by simp [fromBlocks_multiply] }
    let Dblk : (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D)ˣ :=
      { val := fromBlocks W 0 0 (S : Matrix (Fin n) (Fin n) D)
        inv := fromBlocks WInv 0 0 (↑S⁻¹ : Matrix (Fin n) (Fin n) D)
        val_inv := by simp [fromBlocks_multiply, hWW]
        inv_val := by simp [fromBlocks_multiply, hWInvW] }
    let Ublk : (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D)ˣ :=
      { val := fromBlocks 1 (WInv * P) 0 1
        inv := fromBlocks 1 (-(WInv * P)) 0 1
        val_inv := by simp [fromBlocks_multiply]
        inv_val := by simp [fromBlocks_multiply] }
    have hfact : M' = ((L * Dblk * Ublk : (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D)ˣ) :
        Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D) := by
      rw [hM']
      simp only [Units.val_mul, L, Dblk, Ublk, fromBlocks_multiply, mul_one, one_mul,
        Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      congr 1
      · rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
      · rw [Matrix.mul_assoc Q WInv W, hWInvW, Matrix.mul_one, Matrix.mul_one]
      · rw [Matrix.mul_assoc Q WInv W, hWInvW, Matrix.mul_one, ← Matrix.mul_assoc Q WInv P,
          ← hSchur, add_sub_cancel]
    let N' : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D :=
      ((L * Dblk * Ublk)⁻¹ : (Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) D)ˣ)
    have hM'N' : M' * N' = 1 := by rw [hfact]; exact Units.mul_inv _
    have hN'M' : N' * M' = 1 := by rw [hfact]; exact Units.inv_mul _
    have hM : M = M'.submatrix eSymm.symm e₀Symm.symm := by ext i j; simp [M']
    have hMN : M * N'.submatrix e₀Symm.symm eSymm.symm = 1 := by
      rw [hM, Matrix.submatrix_mul_equiv _ _ _ e₀Symm.symm, hM'N']
      ext i j; simp [Matrix.one_apply]
    have hNM : N'.submatrix e₀Symm.symm eSymm.symm * M = 1 := by
      rw [hM, Matrix.submatrix_mul_equiv _ _ _ eSymm.symm, hN'M']
      ext i j; simp [Matrix.one_apply]
    exact ⟨⟨M, N'.submatrix e₀Symm.symm eSymm.symm, hMN, hNM⟩, rfl⟩

/-- A square matrix over a division ring has nonzero Dieudonné determinant if and only if it is
invertible (`IsUnit`). -/
theorem dieudonneDet_ne_zero_iff_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) D) :
    dieudonneDet M ≠ 0 ↔ IsUnit M := by
  constructor
  · exact isUnit_of_dieudonneDet_ne_zero M
  · rintro ⟨g, rfl⟩
    obtain ⟨q, hq⟩ := dieudonneDet_gl_exists_mul n g
    have h1 := hq 1
    rw [Matrix.mul_one, dieudonneDet_one, mul_one] at h1
    rw [h1]; exact WithZero.coe_ne_zero

/-- A square matrix over a division ring has Dieudonné determinant `0` if and only if it is not
invertible. -/
theorem dieudonneDet_eq_zero_iff_not_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) D) :
    dieudonneDet M = 0 ↔ ¬ IsUnit M :=
  not_ne_iff.symm.trans (dieudonneDet_ne_zero_iff_isUnit M).not

/-- Multiplicativity of `Matrix.dieudonneDet` on all $n \times n$ matrices over $D$. -/
theorem dieudonneDet_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) D) :
    dieudonneDet (A * B) = dieudonneDet A * dieudonneDet B := by
  by_cases hA : IsUnit A
  · obtain ⟨g, rfl⟩ := hA
    obtain ⟨q, hq⟩ := dieudonneDet_gl_exists_mul n g
    have h1 := hq 1
    rw [Matrix.mul_one, dieudonneDet_one, mul_one] at h1
    rw [hq B, h1]
  · have hAB : ¬ IsUnit (A * B) := by
      rintro ⟨u, hu⟩
      have hmul : A * (B * (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ)) = 1 := by
        rw [← Matrix.mul_assoc, ← hu, Units.mul_inv]
      have hmul' : (B * (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ)) * A = 1 :=
        (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hmul
      exact hA ⟨⟨A, B * (u⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ), hmul, hmul'⟩, rfl⟩
    rw [(dieudonneDet_eq_zero_iff_not_isUnit (A * B)).mpr hAB,
      (dieudonneDet_eq_zero_iff_not_isUnit A).mpr hA, zero_mul]

end InductiveDet

namespace GeneralLinearGroup

section DieudonneDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Type*} [DivisionRing D]

private noncomputable def finDieudonneDet (n : ℕ) : GL (Fin n) D →* Group.Abelianization Dˣ where
  toFun g :=
    WithZero.unzero
      ((Matrix.dieudonneDet_ne_zero_iff_isUnit (g : Matrix (Fin n) (Fin n) D)).mpr g.isUnit)
  map_one' := by
    rw [← WithZero.coe_inj, WithZero.coe_unzero, WithZero.coe_one]
    exact Matrix.dieudonneDet_one
  map_mul' g h := by
    rw [← WithZero.coe_inj, WithZero.coe_mul, WithZero.coe_unzero, WithZero.coe_unzero,
      WithZero.coe_unzero]
    exact Matrix.dieudonneDet_mul (g : Matrix (Fin n) (Fin n) D) (h : Matrix (Fin n) (Fin n) D)

private lemma coe_finDieudonneDet {n : ℕ} (g : GL (Fin n) D) :
    (finDieudonneDet (D := D) n g : WithZero (Group.Abelianization Dˣ)) =
      Matrix.dieudonneDet (g : Matrix (Fin n) (Fin n) D) :=
  WithZero.coe_unzero _

private lemma finDieudonneDet_reindexGL {n m : ℕ} (e : Fin n ≃ Fin m) (g : GL (Fin n) D) :
    finDieudonneDet (D := D) m (e.reindexGL D g) = finDieudonneDet (D := D) n g := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  rw [← TauCeti.permutationGL_mul_mul_inv (k := D) e g]
  simp only [map_mul, map_inv, mul_inv_cancel_comm]

/-- The **Dieudonné determinant** `GL ι D →* Abelianization Dˣ` on the general linear group
over an arbitrary division ring $D$ and finite index type $\iota$. -/
noncomputable def dieudonneDet : GL ι D →* Group.Abelianization Dˣ :=
  (finDieudonneDet (D := D) (Fintype.card ι)).comp
    ((Fintype.equivFin ι).reindexGL D).toMonoidHom

/-- On `Fin n`, `Matrix.GeneralLinearGroup.dieudonneDet` agrees with `Matrix.dieudonneDet`. -/
theorem coe_dieudonneDet_fin {n : ℕ} (g : GL (Fin n) D) :
    (dieudonneDet g : WithZero (Group.Abelianization Dˣ)) =
      Matrix.dieudonneDet (g : Matrix (Fin n) (Fin n) D) := by
  change (finDieudonneDet (D := D) (Fintype.card (Fin n))
      ((Fintype.equivFin (Fin n)).reindexGL D g) : WithZero (Group.Abelianization Dˣ)) = _
  rw [finDieudonneDet_reindexGL, coe_finDieudonneDet]

/-- `Matrix.GeneralLinearGroup.dieudonneDet` is invariant under coordinate reindexing along any
bijection `e : ι ≃ κ`. -/
@[simp]
theorem dieudonneDet_reindexGL {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (g : GL ι D) :
    dieudonneDet (e.reindexGL D g) = dieudonneDet g := by
  change finDieudonneDet (D := D) (Fintype.card κ)
      ((Fintype.equivFin κ).reindexGL D (e.reindexGL D g)) =
    finDieudonneDet (D := D) (Fintype.card ι) ((Fintype.equivFin ι).reindexGL D g)
  let σ : Fin (Fintype.card ι) ≃ Fin (Fintype.card κ) :=
    (Fintype.equivFin ι).symm.trans (e.trans (Fintype.equivFin κ))
  have hre : (Fintype.equivFin κ).reindexGL D (e.reindexGL D g) =
      σ.reindexGL D ((Fintype.equivFin ι).reindexGL D g) := by
    apply Units.ext; ext i j; simp [Equiv.coe_reindexGL, σ]
  rw [hre, finDieudonneDet_reindexGL]

/-- Every elementary transvection `TauCeti.transvectionUnit hij c` has Dieudonné determinant
`1`. -/
@[simp]
theorem dieudonneDet_transvectionUnit {i j : ι} (hij : i ≠ j) (c : D) :
    dieudonneDet (TauCeti.transvectionUnit hij c) = 1 := by
  let e := Fintype.equivFin ι
  rw [← dieudonneDet_reindexGL e, e.reindexGL_transvectionUnit hij c,
    ← WithZero.coe_inj, coe_dieudonneDet_fin, WithZero.coe_one]
  simpa using Matrix.dieudonneDet_transvectionUnit_mul (e.injective.ne hij) c 1

/-- Every single-entry diagonal update `diagUpdate i u` has Dieudonné determinant
`Abelianization.of u`. -/
theorem dieudonneDet_diagUpdate (i : ι) (u : Dˣ) :
    dieudonneDet (diagUpdate i u) = Group.Abelianization.of u := by
  let e := Fintype.equivFin ι
  rw [← dieudonneDet_reindexGL e, diagUpdate_eq_diagGL, e.reindexGL_diagGL]
  have hpi : (Pi.mulSingle i u ∘ e.symm) = Pi.mulSingle (e i) u := by
    ext k; by_cases hk : k = e i
    · subst hk; simp
    · have hne : e.symm k ≠ i := fun h ↦ hk (by simp [← h])
      simp [hne, hk]
  rw [hpi, ← diagUpdate_eq_diagGL, ← WithZero.coe_inj, coe_dieudonneDet_fin]
  simpa using Matrix.dieudonneDet_diagUpdate_mul (e i) u 1

/-- The Dieudonné determinant of a diagonal matrix `Matrix.GeneralLinearGroup.diagonal d` is the
product of the abelianized diagonal entries. -/
@[simp]
theorem dieudonneDet_diagGL (d : ι → Dˣ) :
    dieudonneDet (Matrix.GeneralLinearGroup.diagonal d) =
      ∏ i : ι, Group.Abelianization.of (d i) := by
  classical
  have hfin : ∀ s : Finset ι,
      dieudonneDet (Matrix.GeneralLinearGroup.diagonal fun i ↦ if i ∈ s then d i else 1) =
        ∏ i ∈ s, Group.Abelianization.of (d i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have hsplit : (fun k ↦ if k ∈ insert i s then d k else 1) =
          Pi.mulSingle i (d i) * (fun k ↦ if k ∈ s then d k else 1) := by
        ext k; by_cases hki : k = i <;> simp [hki, his]
      rw [hsplit, map_mul, map_mul, ← diagUpdate_eq_diagGL, dieudonneDet_diagUpdate, ih,
        Finset.prod_insert his]
  simpa using hfin Finset.univ

/-- On `Fin n`, the Dieudonné determinant of `Matrix.GeneralLinearGroup.diagonal d` equals
`Abelianization.of (List.ofFn d).prod`. -/
theorem dieudonneDet_diagGL_fin {n : ℕ} (d : Fin n → Dˣ) :
    dieudonneDet (Matrix.GeneralLinearGroup.diagonal d) =
      Group.Abelianization.of (List.ofFn d).prod := by
  rw [dieudonneDet_diagGL]
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, map_mul, ih]

/-- Conjugation leaves `Matrix.GeneralLinearGroup.dieudonneDet` invariant. -/
theorem dieudonneDet_conj (x g : GL ι D) :
    dieudonneDet (x * g * x⁻¹) = dieudonneDet g := by
  simp only [map_mul, map_inv, mul_inv_cancel_comm]

end DieudonneDet

section KernelAndCommutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Type*} [DivisionRing D]

/-- For distinct indices `i ≠ j` and any unit `u : Dˣ`, the diagonal matrix
`diagUpdate i u * diagUpdate j u⁻¹` lies in `TauCeti.elementarySubgroup ι D`, explicitly realized
as `w(u) * w(-1)` where `w(a) = t_{i,j}(a) t_{j,i}(-a⁻¹) t_{i,j}(a)`. -/
theorem diagUpdate_mul_inv_mem_elementarySubgroup {i j : ι} (hij : i ≠ j) (u : Dˣ) :
    diagUpdate i u * diagUpdate j u⁻¹ ∈ TauCeti.elementarySubgroup ι D := by
  let w : Dˣ → GL ι D := fun a ↦
    TauCeti.transvectionUnit hij (a : D) *
      TauCeti.transvectionUnit hij.symm (-(↑a⁻¹ : D)) * TauCeti.transvectionUnit hij (a : D)
  have hw_mem : ∀ a : Dˣ, w a ∈ TauCeti.elementarySubgroup ι D := fun a ↦
    mul_mem (mul_mem (TauCeti.transvectionUnit_mem_elementarySubgroup hij _)
      (TauCeti.transvectionUnit_mem_elementarySubgroup hij.symm _))
      (TauCeti.transvectionUnit_mem_elementarySubgroup hij _)
  let P : Matrix ι ι D := 1 + Matrix.single i i (-1 : D) + Matrix.single j j (-1 : D)
  have hP_ij (c : D) : P * Matrix.single i j c = 0 := by
    dsimp [P]; rw [add_mul, add_mul, one_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, neg_one_mul,
      ← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
  have hP_ji (c : D) : P * Matrix.single j i c = 0 := by
    dsimp [P]; rw [add_mul, add_mul, one_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_same, add_zero, neg_one_mul, ← Matrix.single_add,
      add_neg_cancel, Matrix.single_zero]
  have h_ijP (c : D) : Matrix.single i j c * P = 0 := by
    dsimp [P]; rw [mul_add, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_same, add_zero, mul_neg_one, ← Matrix.single_add,
      add_neg_cancel, Matrix.single_zero]
  have h_jiP (c : D) : Matrix.single j i c * P = 0 := by
    dsimp [P]; rw [mul_add, mul_add, mul_one, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij, add_zero, mul_neg_one, ← Matrix.single_add,
      add_neg_cancel, Matrix.single_zero]
  have hPP : P * P = P := by
    dsimp [P]
    simp only [mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, mul_neg_one, neg_neg, add_zero]
    have hci : Matrix.single i i (-1 + 1 : D) = 0 := by simp [Matrix.single_zero]
    have hcj : Matrix.single j j (-1 + 1 : D) = 0 := by simp [Matrix.single_zero]
    calc
      _ = 1 + Matrix.single i i (-1 : D) + Matrix.single j j (-1 : D) +
          (Matrix.single i i (-1 + 1 : D) + Matrix.single j j (-1 + 1 : D)) := by
          simp only [Matrix.single_add]; abel
      _ = _ := by rw [hci, hcj, add_zero, add_zero]
  have hw_val (a : Dˣ) :
      (w a : Matrix ι ι D) = P + Matrix.single i j (a : D) + Matrix.single j i (-(↑a⁻¹ : D)) := by
    dsimp [w]; simp only [TauCeti.coe_transvectionUnit_eq_one_add_single]
    have h12 : (1 + Matrix.single i j (a : D)) * (1 + Matrix.single j i (-(↑a⁻¹ : D))) =
        1 + Matrix.single i i (-1 : D) + Matrix.single i j (a : D) +
          Matrix.single j i (-(↑a⁻¹ : D)) := by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, Matrix.single_mul_single_same,
        mul_neg, Units.mul_inv]; abel
    rw [h12]
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, neg_mul, Units.inv_mul, add_zero]
    have hcancel : Matrix.single i j (a : D) + Matrix.single i j (-(a : D)) = 0 := by
      rw [← Matrix.single_add, add_neg_cancel, Matrix.single_zero]
    dsimp [P]
    calc
      _ = 1 + Matrix.single i i (-1 : D) + Matrix.single j j (-1 : D) +
            Matrix.single i j (a : D) + Matrix.single j i (-(↑a⁻¹ : D)) +
            (Matrix.single i j (a : D) + Matrix.single i j (-(a : D))) := by abel
      _ = _ := by rw [hcancel, add_zero]
  have hmulP (P₀ X Y Z W : Matrix ι ι D) :
      (P₀ + X + Y) * (P₀ + Z + W) =
        P₀ * P₀ + P₀ * Z + P₀ * W + (X * P₀ + Y * P₀ + (X * Z + X * W + (Y * Z + Y * W))) := by
    simp only [mul_add, add_mul]; abel
  have hid : diagUpdate i u * diagUpdate j u⁻¹ = w u * w (-1) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, diagUpdate_val, diagUpdate_val, hw_val u, hw_val (-1)]
    have hLHS :
        (1 + Matrix.single i i ((u : D) - 1)) * (1 + Matrix.single j j ((↑u⁻¹ : D) - 1)) =
          1 + Matrix.single i i ((u : D) - 1) + Matrix.single j j ((↑u⁻¹ : D) - 1) := by
      rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
        Matrix.single_mul_single_of_ne _ _ _ _ hij, add_zero, add_assoc]
    have hm1 : ((-1 : Dˣ) : D) = -1 := by simp
    have hm1' : (-(↑(-1 : Dˣ)⁻¹ : D)) = 1 := by simp
    rw [hLHS, hm1, hm1', hmulP, hPP, hP_ij, hP_ji, h_ijP, h_jiP,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hij]
    simp only [mul_one, mul_neg_one, neg_neg, add_zero, zero_add]
    have hi_sub : Matrix.single i i (-1 : D) + Matrix.single i i (u : D) =
        Matrix.single i i ((u : D) - 1) := by
      rw [← Matrix.single_add, add_comm (-1 : D), ← sub_eq_add_neg]
    have hj_sub : Matrix.single j j (-1 : D) + Matrix.single j j (↑u⁻¹ : D) =
        Matrix.single j j ((↑u⁻¹ : D) - 1) := by
      rw [← Matrix.single_add, add_comm (-1 : D), ← sub_eq_add_neg]
    dsimp [P]; rw [← hi_sub, ← hj_sub]; abel
  rw [hid]; exact mul_mem (hw_mem u) (hw_mem (-1))

private lemma diagUpdate_commute_of_ne {i j : ι} (hij : i ≠ j) (u v : Dˣ) :
    diagUpdate i u * diagUpdate j v = diagUpdate j v * diagUpdate i u := by
  apply Units.ext
  simp only [Units.val_mul, diagUpdate_val, add_mul, mul_add, one_mul, mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero]; abel

private lemma diagUpdate_pair_mul {i j : ι} (hij : i ≠ j) (x y z w : Dˣ) :
    (diagUpdate i x * diagUpdate j y) * (diagUpdate i z * diagUpdate j w) =
      diagUpdate i (x * z) * diagUpdate j (y * w) := by
  rw [mul_assoc (diagUpdate i x), ← mul_assoc (diagUpdate j y),
    diagUpdate_commute_of_ne hij.symm, mul_assoc (diagUpdate i z), ← mul_assoc (diagUpdate i x),
    diagUpdate_mul, diagUpdate_mul]

/-- When `2 ≤ Fintype.card ι`, every single-entry diagonal commutator matrix `diagUpdate i ⁅a, b⁆`
belongs to `TauCeti.elementarySubgroup ι D`. -/
theorem diagUpdate_commutator_mem_elementarySubgroup (hι : 2 ≤ Fintype.card ι)
    (i : ι) (a b : Dˣ) :
    diagUpdate i ⁅a, b⁆ ∈ TauCeti.elementarySubgroup ι D := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  have hij : i ≠ j := hj.symm
  have hfact : diagUpdate i ⁅a, b⁆ =
      (diagUpdate i a * diagUpdate j a⁻¹) * (diagUpdate i b * diagUpdate j b⁻¹) *
        (diagUpdate i (b * a)⁻¹ * diagUpdate j (b * a)) := by
    rw [diagUpdate_pair_mul hij, diagUpdate_pair_mul hij, commutatorElement_def]
    have hL : a * b * (b * a)⁻¹ = a * b * a⁻¹ * b⁻¹ := by group
    have hR : a⁻¹ * b⁻¹ * (b * a) = 1 := by group
    rw [hL, hR, diagUpdate_one, mul_one]
  rw [hfact]
  refine mul_mem (mul_mem (diagUpdate_mul_inv_mem_elementarySubgroup hij a)
    (diagUpdate_mul_inv_mem_elementarySubgroup hij b)) ?_
  simpa only [inv_inv] using diagUpdate_mul_inv_mem_elementarySubgroup hij (b * a)⁻¹

/-- When `2 ≤ Fintype.card ι` and `u ∈ commutator Dˣ`, `diagUpdate i u` belongs to
`TauCeti.elementarySubgroup ι D`. -/
theorem diagUpdate_mem_elementarySubgroup_of_mem_commutator (hι : 2 ≤ Fintype.card ι)
    (i : ι) {u : Dˣ} (hu : u ∈ commutator Dˣ) :
    diagUpdate i u ∈ TauCeti.elementarySubgroup ι D := by
  let f : Dˣ →* GL ι D :=
    { toFun := diagUpdate i, map_one' := diagUpdate_one i
      map_mul' := fun x y ↦ (diagUpdate_mul i x y).symm }
  have hle : commutator Dˣ ≤ (TauCeti.elementarySubgroup ι D).comap f := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩; exact diagUpdate_commutator_mem_elementarySubgroup hι i a b
  exact hle hu

/-- When `2 ≤ Fintype.card ι`, a diagonal matrix `Matrix.GeneralLinearGroup.diagonal d` belongs to
`TauCeti.elementarySubgroup ι D` if and only if `∏ i, Abelianization.of (d i) = 1`. -/
theorem diagGL_mem_elementarySubgroup_iff (hι : 2 ≤ Fintype.card ι) (d : ι → Dˣ) :
    Matrix.GeneralLinearGroup.diagonal d ∈ TauCeti.elementarySubgroup ι D ↔
      ∏ i : ι, Group.Abelianization.of (d i) = 1 := by
  constructor
  · intro hd
    have hle : TauCeti.elementarySubgroup ι D ≤ (dieudonneDet (ι := ι) (D := D)).ker := by
      rw [TauCeti.elementarySubgroup_le_iff]
      exact fun i j hij c ↦ dieudonneDet_transvectionUnit hij c
    simpa [dieudonneDet_diagGL] using hle hd
  · intro hprod
    classical
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hstep : ∀ s : Finset ι, i₀ ∉ s →
        ∃ u : Dˣ,
          Matrix.GeneralLinearGroup.diagonal (fun i ↦ if i ∈ s then d i else 1) *
              diagUpdate i₀ u⁻¹ ∈
              TauCeti.elementarySubgroup ι D ∧
            Group.Abelianization.of u = ∏ i ∈ s, Group.Abelianization.of (d i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨1, by simp, by simp⟩
      | @insert i s his ih =>
        intro hnot
        have hi0 : i ≠ i₀ := fun h ↦ hnot (h ▸ Finset.mem_insert_self i s)
        obtain ⟨u, huE, huprod⟩ := ih (fun h ↦ hnot (Finset.mem_insert_of_mem h))
        refine ⟨d i * u, ?_, by rw [map_mul, huprod, Finset.prod_insert his]⟩
        have hsplit : (fun k ↦ if k ∈ insert i s then d k else 1) =
            Pi.mulSingle i (d i) * (fun k ↦ if k ∈ s then d k else 1) := by
          ext k; by_cases hki : k = i <;> simp [hki, his]
        rw [hsplit, map_mul, ← diagUpdate_eq_diagGL, _root_.mul_inv_rev (d i) u,
          ← diagUpdate_mul, mul_assoc]
        have hconj : diagUpdate i (d i) *
            (Matrix.GeneralLinearGroup.diagonal (fun k ↦ if k ∈ s then d k else 1) *
              diagUpdate i₀ u⁻¹) *
            (diagUpdate i (d i))⁻¹ ∈ TauCeti.elementarySubgroup ι D := by
          rw [diagUpdate_eq_diagGL]; exact TauCeti.diagGL_conj_elementarySubgroup_mem _ huE
        have hpair : diagUpdate i (d i) * diagUpdate i₀ (d i)⁻¹ ∈
            TauCeti.elementarySubgroup ι D := diagUpdate_mul_inv_mem_elementarySubgroup hi0 (d i)
        have heq : diagUpdate i (d i) *
            (Matrix.GeneralLinearGroup.diagonal (fun k ↦ if k ∈ s then d k else 1) *
              (diagUpdate i₀ u⁻¹ * diagUpdate i₀ (d i)⁻¹)) =
            (diagUpdate i (d i) *
              (Matrix.GeneralLinearGroup.diagonal (fun k ↦ if k ∈ s then d k else 1) *
                diagUpdate i₀ u⁻¹) *
              (diagUpdate i (d i))⁻¹) * (diagUpdate i (d i) * diagUpdate i₀ (d i)⁻¹) := by group
        rw [heq]; exact mul_mem hconj hpair
    obtain ⟨u, huE, huprod⟩ := hstep (Finset.univ.erase i₀) (Finset.notMem_erase _ _)
    have hsplit : d =
        (fun i ↦ if i ∈ Finset.univ.erase i₀ then d i else 1) * Pi.mulSingle i₀ (d i₀) := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    have hprod' : Group.Abelianization.of (u * d i₀) = 1 := by
      rw [map_mul, huprod, mul_comm,
        Finset.mul_prod_erase Finset.univ (fun i ↦ Group.Abelianization.of (d i))
          (Finset.mem_univ i₀)]
      exact hprod
    have hdi0 : diagUpdate i₀ (u * d i₀) ∈ TauCeti.elementarySubgroup ι D :=
      diagUpdate_mem_elementarySubgroup_of_mem_commutator hι i₀
        (Group.Abelianization.of_eq_one_iff.mp hprod')
    have hfull : Matrix.GeneralLinearGroup.diagonal d =
        (Matrix.GeneralLinearGroup.diagonal
            (fun i ↦ if i ∈ Finset.univ.erase i₀ then d i else 1) *
            diagUpdate i₀ u⁻¹) * diagUpdate i₀ (u * d i₀) := by
      conv_lhs => rw [hsplit, map_mul, ← diagUpdate_eq_diagGL]
      rw [mul_assoc, diagUpdate_mul, inv_mul_cancel_left]
    rw [hfull]; exact mul_mem huE hdi0

/-- On `Fin n` with `2 ≤ n`, `Matrix.GeneralLinearGroup.diagonal d ∈
TauCeti.elementarySubgroup (Fin n) D` if and only if `(List.ofFn d).prod ∈ commutator Dˣ`. -/
theorem diagGL_fin_mem_elementarySubgroup_iff {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Dˣ) :
    Matrix.GeneralLinearGroup.diagonal d ∈ TauCeti.elementarySubgroup (Fin n) D ↔
      (List.ofFn d).prod ∈ commutator Dˣ := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [diagGL_mem_elementarySubgroup_iff hcard, ← dieudonneDet_diagGL, dieudonneDet_diagGL_fin,
    Group.Abelianization.of_eq_one_iff]

/-- **Dieudonné's kernel theorem**: for `2 ≤ Fintype.card ι`, the kernel of
`Matrix.GeneralLinearGroup.dieudonneDet` equals `TauCeti.elementarySubgroup ι D`. -/
theorem ker_dieudonneDet (hι : 2 ≤ Fintype.card ι) :
    (dieudonneDet (ι := ι) (D := D)).ker = TauCeti.elementarySubgroup ι D := by
  refine le_antisymm ?_ ?_
  · intro g hg
    have hge : g ∈ TauCeti.generalElementarySubgroup ι D := by
      rw [TauCeti.generalElementarySubgroup_eq_top_of_divisionRing]; exact Subgroup.mem_top g
    obtain ⟨d, e, he, rfl⟩ :=
      TauCeti.mem_generalElementarySubgroup_iff_exists_diagGL_mul_elementary.mp hge
    have hE : TauCeti.elementarySubgroup ι D ≤ (dieudonneDet (ι := ι) (D := D)).ker := by
      rw [TauCeti.elementarySubgroup_le_iff]
      exact fun i j hij c ↦ dieudonneDet_transvectionUnit hij c
    have hdet_e : dieudonneDet e = 1 := hE he
    rw [MonoidHom.mem_ker, map_mul, hdet_e, mul_one, dieudonneDet_diagGL] at hg
    exact mul_mem ((diagGL_mem_elementarySubgroup_iff hι d).mpr hg) he
  · rw [TauCeti.elementarySubgroup_le_iff]
    exact fun i j hij c ↦ dieudonneDet_transvectionUnit hij c

/-- For `2 ≤ Fintype.card ι`, an invertible matrix belongs to `TauCeti.elementarySubgroup ι D`
if and only if its Dieudonné determinant equals `1`. -/
theorem mem_elementarySubgroup_iff_dieudonneDet_eq_one (hι : 2 ≤ Fintype.card ι) (g : GL ι D) :
    g ∈ TauCeti.elementarySubgroup ι D ↔ dieudonneDet g = 1 := by
  rw [← ker_dieudonneDet hι, MonoidHom.mem_ker]

/-- Whenever `ι` is a subsingleton (`Fintype.card ι ≤ 1`), `TauCeti.elementarySubgroup ι D`
is the trivial subgroup `⊥`. -/
theorem elementarySubgroup_eq_bot_of_subsingleton [Subsingleton ι] :
    TauCeti.elementarySubgroup ι D = ⊥ := by
  rw [eq_bot_iff, TauCeti.elementarySubgroup_le_iff]
  intro i j hij _; exact absurd (Subsingleton.elim i j) hij

/-- When `ι` is empty, the kernel of `dieudonneDet` is `⊥`. -/
theorem ker_dieudonneDet_of_isEmpty [IsEmpty ι] :
    (dieudonneDet (ι := ι) (D := D)).ker = ⊥ :=
  Subsingleton.elim _ _

/-- For `2 ≤ Fintype.card ι`, the commutator subgroup of `GL ι D` is contained in
`TauCeti.elementarySubgroup ι D`. -/
theorem commutator_le_elementarySubgroup (hι : 2 ≤ Fintype.card ι) :
    commutator (GL ι D) ≤ TauCeti.elementarySubgroup ι D := by
  rw [← ker_dieudonneDet hι]; exact Group.Abelianization.commutator_le_ker _

/-- **Dieudonné–Artin commutator theorem**: when `2 ≤ Fintype.card ι` and either
`3 ≤ Fintype.card ι` or `D` has an element distinct from `0` and `1`, the commutator subgroup of
`GL ι D` equals `TauCeti.elementarySubgroup ι D`. -/
theorem commutator_eq_elementarySubgroup (hι : 2 ≤ Fintype.card ι)
    (hcase : 3 ≤ Fintype.card ι ∨ ∃ a : D, a ≠ 0 ∧ a ≠ 1) :
    commutator (GL ι D) = TauCeti.elementarySubgroup ι D := by
  refine le_antisymm (commutator_le_elementarySubgroup hι) ?_
  rcases hcase with h3 | ⟨a, ha0, ha1⟩
  · exact TauCeti.elementarySubgroup_le_commutator h3
  · rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    let t : ι → Dˣ := Function.update (fun _ ↦ 1) i (Units.mk0 a ha0)
    have hti : (t i : D) = a := by simp [t]
    have htj : t j = 1 := by simp [t, hij.symm]
    let x : D := (a - 1)⁻¹ * c
    have hcomm : ⁅Matrix.GeneralLinearGroup.diagonal t, TauCeti.transvectionUnit hij x⁆ =
        TauCeti.transvectionUnit hij c := by
      rw [commutatorElement_def, TauCeti.diagGL_mul_transvectionUnit_mul_inv,
        TauCeti.transvectionUnit_inv, ← TauCeti.transvectionUnit_add, hti, htj]
      simp only [inv_one, Units.val_one, mul_one]; congr 1
      calc
        a * x + -x = (a - 1) * x := by rw [sub_mul, one_mul, sub_eq_add_neg]
        _ = c := by dsimp [x]; rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ha1), one_mul]
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Over any division ring $D$ and finite index type $\iota$, `TauCeti.elementarySubgroup ι D`
is a normal subgroup of `GL ι D`. -/
theorem normal_elementarySubgroup : (TauCeti.elementarySubgroup ι D).Normal := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · rw [← ker_dieudonneDet (ι := ι) (D := D) hcard]; exact MonoidHom.normal_ker _
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [elementarySubgroup_eq_bot_of_subsingleton]; infer_instance

end KernelAndCommutator

section FieldCompatibility

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Over a field $K$, `Matrix.GeneralLinearGroup.dieudonneDet` equals the composition of the
usual determinant `Matrix.GeneralLinearGroup.det` with `Abelianization.of`. -/
theorem dieudonneDet_field_eq (g : GL ι K) :
    dieudonneDet g = Group.Abelianization.of (det g) := by
  have hg : g ∈ TauCeti.generalElementarySubgroup ι K := by
    rw [TauCeti.generalElementarySubgroup_eq_top_of_divisionRing]
    exact Subgroup.mem_top g
  obtain ⟨d, e, he, rfl⟩ :=
    TauCeti.mem_generalElementarySubgroup_iff_exists_diagGL_mul_elementary.mp hg
  have hE_det : TauCeti.elementarySubgroup ι K ≤ (det : GL ι K →* Kˣ).ker := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    exact TauCeti.det_transvectionUnit hij c
  have hE_dd : TauCeti.elementarySubgroup ι K ≤ (dieudonneDet (ι := ι) (D := K)).ker := by
    rw [TauCeti.elementarySubgroup_le_iff]
    intro i j hij c
    exact dieudonneDet_transvectionUnit hij c
  rw [map_mul, map_mul, hE_dd he, hE_det he, mul_one, mul_one,
    dieudonneDet_diagGL, TauCeti.det_diagGL, map_prod]

/-- Over a field $K$, the kernel of `dieudonneDet` coincides with the kernel of `det`
(i.e. `SL_ι(K)`). -/
theorem ker_dieudonneDet_field_eq_ker_det :
    (dieudonneDet (ι := ι) (D := K)).ker = (det : GL ι K →* Kˣ).ker := by
  ext g
  simp only [MonoidHom.mem_ker, dieudonneDet_field_eq]
  exact Group.Abelianization.of_injective.eq_iff

/-- Over a field $K$ and for `2 ≤ Fintype.card ι`, `TauCeti.elementarySubgroup ι K` coincides
with `det.ker`. -/
theorem elementarySubgroup_eq_ker_det_of_field (hι : 2 ≤ Fintype.card ι) :
    TauCeti.elementarySubgroup ι K = (det : GL ι K →* Kˣ).ker := by
  rw [← ker_dieudonneDet hι, ker_dieudonneDet_field_eq_ker_det]

end FieldCompatibility

section Witnesses

open scoped Quaternion

private lemma quatI_ne_zero : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.imI h; simp at this

private lemma quatJ_ne_zero : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) ≠ 0 := by
  intro h; have := congrArg QuaternionAlgebra.imJ h; simp at this

private lemma quat_commutator_neg_one :
    ⁅Units.mk0 (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) quatI_ne_zero,
      Units.mk0 (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) quatJ_ne_zero⁆ = (-1 : (ℍ[ℝ])ˣ) := by
  have hi_inv : ((Units.mk0 (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) quatI_ne_zero)⁻¹ : (ℍ[ℝ])ˣ).val =
      -(⟨0, 1, 0, 0⟩ : ℍ[ℝ]) := by apply inv_eq_of_mul_eq_one_right; ext <;> simp
  have hj_inv : ((Units.mk0 (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) quatJ_ne_zero)⁻¹ : (ℍ[ℝ])ˣ).val =
      -(⟨0, 0, 1, 0⟩ : ℍ[ℝ]) := by apply inv_eq_of_mul_eq_one_right; ext <;> simp
  apply Units.ext
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mk0,
    Units.val_mk0, hi_inv, hj_inv]
  ext <;> simp

/-- Positive non-vacuity witness: in $\mathrm{GL}_2(\mathbb{H})$, $\mathrm{diag}(1, -1)$
belongs to $\mathrm{E}_2(\mathbb{H})$ because
$-1 = [i, j] \in [\mathbb{H}^\times, \mathbb{H}^\times]$. -/
theorem diagGL_finTwo_quatReal_mem_elementarySubgroup :
    Matrix.GeneralLinearGroup.diagonal ![1, (-1 : (ℍ[ℝ])ˣ)] ∈
      TauCeti.elementarySubgroup (Fin 2) ℍ[ℝ] := by
  rw [diagGL_fin_mem_elementarySubgroup_iff (by decide : 2 ≤ 2)]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.prod_cons, List.prod_nil, one_mul, mul_one]
  rw [← quat_commutator_neg_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Negative non-vacuity witness: in $\mathrm{GL}_2(\mathbb{H})$, $\mathrm{diag}(1, 2)$ does
not belong to $\mathrm{E}_2(\mathbb{H})$ since `Quaternion.normSq (2 : ℍ[ℝ]) = 4 ≠ 1`. -/
theorem diagGL_finTwo_quatReal_notMem_elementarySubgroup :
    Matrix.GeneralLinearGroup.diagonal ![1, Units.mk0 (2 : ℍ[ℝ])
      (fun h ↦ by have h1 : (2 : ℝ) = 0 := congrArg QuaternionAlgebra.re h; norm_num at h1)] ∉
      TauCeti.elementarySubgroup (Fin 2) ℍ[ℝ] := by
  rw [diagGL_fin_mem_elementarySubgroup_iff (by decide : 2 ≤ 2)]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, List.prod_cons, List.prod_nil, one_mul, mul_one]
  intro hmem
  let nHom : (ℍ[ℝ])ˣ →* ℝˣ := Units.map (Quaternion.normSq : ℍ[ℝ] →*₀ ℝ).toMonoidHom
  have hker := Group.Abelianization.commutator_le_ker nHom hmem
  rw [MonoidHom.mem_ker] at hker
  have hval := congrArg Units.val hker
  change Quaternion.normSq ((2 : ℕ) : ℍ[ℝ]) = (1 : ℝ) at hval
  rw [Quaternion.normSq_natCast] at hval; norm_num at hval

/-- The Dieudonné determinant of $\mathrm{diag}(1, 2) \in \mathrm{GL}_2(\mathbb{H})$ is
nontrivial. -/
theorem dieudonneDet_finTwo_quatReal_two_ne_one :
    dieudonneDet (Matrix.GeneralLinearGroup.diagonal ![1, Units.mk0 (2 : ℍ[ℝ]) (fun h ↦ by
      have h1 : (2 : ℝ) = 0 := congrArg QuaternionAlgebra.re h; norm_num at h1)]) ≠ 1 := by
  intro h1; apply diagGL_finTwo_quatReal_notMem_elementarySubgroup
  exact (mem_elementarySubgroup_iff_dieudonneDet_eq_one
    (by decide : 2 ≤ Fintype.card (Fin 2)) _).mpr h1

private def zmodTwoNonzeroPermHom :
    GL (Fin 2) (ZMod 2) →* Equiv.Perm {v : Fin 2 → ZMod 2 // v ≠ 0} where
  toFun g :=
    { toFun := fun v ↦ ⟨(g : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.val, fun hz ↦ v.property (by
        simpa [Matrix.mulVec_mulVec] using
          congrArg (((↑g⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ ·) hz)⟩
      invFun := fun v ↦ ⟨(↑g⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ v.val, fun hz ↦ v.property (by
        simpa [Matrix.mulVec_mulVec] using
          congrArg (((g : Matrix (Fin 2) (Fin 2) (ZMod 2))) *ᵥ ·) hz)⟩
      left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec]) }
  map_one' := by ext v i; simp
  map_mul' g h := by ext v i; simp [Matrix.mulVec_mulVec]

/-- Sharpness witness for `D = 𝔽₂`, `n = 2`: the elementary transvection $I + E_{01}$ in
$\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})$ induces an odd permutation on the $3$ nonzero vectors of
$(\mathbb{Z}/2\mathbb{Z})^2$ and hence lies outside $[\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z}),
\mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z})]$. -/
theorem transvectionUnit_finTwo_zmodTwo_notMem_commutator :
    TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) ∉
      commutator (GL (Fin 2) (ZMod 2)) := by
  let sgnHom : GL (Fin 2) (ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp zmodTwoNonzeroPermHom
  intro hmem
  have h1 := Group.Abelianization.commutator_le_ker sgnHom hmem
  rw [MonoidHom.mem_ker] at h1
  let v₁ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![0, 1], by decide⟩
  let v₂ : {v : Fin 2 → ZMod 2 // v ≠ 0} := ⟨![1, 1], by decide⟩
  have hv : ∀ w : {v : Fin 2 → ZMod 2 // v ≠ 0},
      w = ⟨![1, 0], by decide⟩ ∨ w = v₁ ∨ w = v₂ := by decide
  have hmulv (x y : ZMod 2) :
      (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) :
        Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![x, y] = ![x + y, y] := by
    rw [TauCeti.transvectionUnit_mulVec]
    ext k; fin_cases k <;> simp [Function.update]
  have hperm : zmodTwoNonzeroPermHom
      (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)) =
      Equiv.swap v₁ v₂ := by
    apply Equiv.ext; intro v; apply Subtype.ext
    rcases hv v with rfl | rfl | rfl
    · have hne1 : (⟨![1, 0], by decide⟩ : {v : Fin 2 → ZMod 2 // v ≠ 0}) ≠ v₁ := by decide
      have hne2 : (⟨![1, 0], by decide⟩ : {v : Fin 2 → ZMod 2 // v ≠ 0}) ≠ v₂ := by decide
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      change (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) :
        Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![1, 0] = ![1, 0]
      rw [hmulv]; decide
    · rw [Equiv.swap_apply_left]
      change (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) :
        Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![0, 1] = ![1, 1]
      rw [hmulv]; decide
    · rw [Equiv.swap_apply_right]
      change (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2) :
        Matrix (Fin 2) (Fin 2) (ZMod 2)) *ᵥ ![1, 1] = ![0, 1]
      rw [hmulv]; decide
  have hsgn :
      sgnHom (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ZMod 2)) = -1 := by
    dsimp [sgnHom]; rw [hperm, Equiv.Perm.sign_swap (by decide : v₁ ≠ v₂)]
  rw [hsgn] at h1; exact absurd h1 (by decide)

/-- Sharpness witness for `(n = 2, 𝔽₂)`:
`commutator (GL (Fin 2) (ZMod 2)) ≠ TauCeti.elementarySubgroup (Fin 2) (ZMod 2)`. -/
theorem commutator_finTwo_zmodTwo_ne_elementarySubgroup :
    commutator (GL (Fin 2) (ZMod 2)) ≠ TauCeti.elementarySubgroup (Fin 2) (ZMod 2) := by
  intro heq; apply transvectionUnit_finTwo_zmodTwo_notMem_commutator
  rw [heq]; exact TauCeti.transvectionUnit_mem_elementarySubgroup _ _

/-- Sharpness witness for `2 ≤ Fintype.card ι`: in $\mathrm{GL}_1(\mathbb{H})$,
`[GL (Fin 1) ℍ[ℝ], GL (Fin 1) ℍ[ℝ]] ≠ ⊥ = TauCeti.elementarySubgroup (Fin 1) ℍ[ℝ]`. -/
theorem commutator_finOne_quatReal_ne_elementarySubgroup :
    commutator (GL (Fin 1) ℍ[ℝ]) ≠ TauCeti.elementarySubgroup (Fin 1) ℍ[ℝ] := by
  intro heq
  rw [elementarySubgroup_eq_bot_of_subsingleton] at heq
  have hmem : diagUpdate (0 : Fin 1) (-1 : (ℍ[ℝ])ˣ) ∈ commutator (GL (Fin 1) ℍ[ℝ]) := by
    have hdiag :
        diagUpdate (0 : Fin 1) (-1 : (ℍ[ℝ])ˣ) =
          ⁅diagUpdate (0 : Fin 1) (Units.mk0 (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) quatI_ne_zero),
            diagUpdate (0 : Fin 1) (Units.mk0 (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) quatJ_ne_zero)⁆ := by
      rw [← quat_commutator_neg_one, commutatorElement_def, commutatorElement_def,
        diagUpdate_inv, diagUpdate_inv, diagUpdate_mul, diagUpdate_mul, diagUpdate_mul]
    rw [hdiag]; exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [heq, Subgroup.mem_bot] at hmem
  have h00 := congrArg (fun x : GL (Fin 1) ℍ[ℝ] ↦ (x : Matrix (Fin 1) (Fin 1) ℍ[ℝ]) 0 0) hmem
  simp only [diagUpdate_val, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply_same,
    Units.val_neg, Units.val_one, add_sub_cancel] at h00
  have hre := congrArg QuaternionAlgebra.re h00; norm_num at hre

/-- Sharpness witness for `ker_dieudonneDet`: in rank $1$ over $\mathbb{H}$,
`dieudonneDet.ker ≠ TauCeti.elementarySubgroup (Fin 1) ℍ[ℝ]`. -/
theorem ker_dieudonneDet_finOne_quatReal_ne_elementarySubgroup :
    (dieudonneDet (ι := Fin 1) (D := ℍ[ℝ])).ker ≠ TauCeti.elementarySubgroup (Fin 1) ℍ[ℝ] := by
  intro heq; apply commutator_finOne_quatReal_ne_elementarySubgroup
  have hle : commutator (GL (Fin 1) ℍ[ℝ]) ≤ (dieudonneDet (ι := Fin 1) (D := ℍ[ℝ])).ker :=
    Group.Abelianization.commutator_le_ker _
  rw [heq, elementarySubgroup_eq_bot_of_subsingleton, le_bot_iff] at hle
  rw [hle, elementarySubgroup_eq_bot_of_subsingleton]

/-- Witness on `Matrix.dieudonneDet`: a singular $2 \times 2$ matrix over $\mathbb{H}$ has
Dieudonné determinant `0`. -/
theorem dieudonneDet_finTwo_quatReal_singular :
    Matrix.dieudonneDet (Matrix.of ![![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩],
      ![⟨0, 0, 1, 0⟩, (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩]]) = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of ![![(1 : ℍ[ℝ]), ⟨0, 1, 0, 0⟩],
      ![⟨0, 0, 1, 0⟩, (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩]]
  have h00 : M 0 0 ≠ 0 := by simp [M]
  have hmin : Matrix.minorColZero M 0 = 0 := by
    apply Matrix.ext; intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [M, Matrix.minorColZero_apply]
  rw [Matrix.dieudonneDet_eq_of_col_zero_ne_zero M h00, hmin,
    Matrix.dieudonneDet_eq_zero_of_col_zero _ (fun _ ↦ rfl), mul_zero]

end Witnesses

end GeneralLinearGroup

end Matrix
