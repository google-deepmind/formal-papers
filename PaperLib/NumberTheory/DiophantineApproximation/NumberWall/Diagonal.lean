module

public import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import PaperLib.NumberTheory.DiophantineApproximation.NumberWall.Window
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Diagonally-Aligned Number Walls, Hankel Determinants, and Lunnon's Criterion

Develops diagonally-aligned number walls and half-walls over commutative rings `R` and fields `K`,
bridging `PaperLib.NumberWall.entry` with Hankel determinants and proving Lunnon's characterization:
`PaperLib.NumberWall.diagWall` / `PaperLib.NumberWall.diagHalfWall`,
`PaperLib.NumberWall.hankelMatrix` / `PaperLib.NumberWall.hankelDet`, and
`PaperLib.NumberWall.IsDiagNumberWall` (`isDiagNumberWall_diagHalfWall` and
`eq_diagHalfWall_of_isDiagNumberWall`).

## Main declarations

* `PaperLib.NumberWall.diagWall`, `PaperLib.NumberWall.diagWall_of_parity`,
  `PaperLib.NumberWall.diagWall_of_odd`, `PaperLib.NumberWall.diagWall_comp_ringHom`,
  `PaperLib.NumberWall.diagWall_shift`
* `PaperLib.NumberWall.unilateralExtend`, `PaperLib.NumberWall.diagHalfWall`,
  `PaperLib.NumberWall.diagHalfWall_of_parity`, `PaperLib.NumberWall.diagHalfWall_superdiag`,
  `PaperLib.NumberWall.diagHalfWall_above`, `PaperLib.NumberWall.diagHalfWall_firstBelow`,
  `PaperLib.NumberWall.diagHalfWall_shift`
* `PaperLib.NumberWall.hankelMatrix`, `PaperLib.NumberWall.hankelDet`,
  `PaperLib.NumberWall.toeplitzSquare_det_eq_hankelDet`,
  `PaperLib.NumberWall.diagHalfWall_eq_hankelDet`
* `PaperLib.NumberWall.IsDiagParity`, `PaperLib.NumberWall.IsDiagEx`,
  `PaperLib.NumberWall.IsDiagInnerFrame`, `PaperLib.NumberWall.IsDiagOuterFrame`,
  `PaperLib.NumberWall.IsDiagNumberWall`
* `PaperLib.NumberWall.isDiagNumberWall_diagHalfWall`,
  `PaperLib.NumberWall.eq_diagHalfWall_of_isDiagNumberWall`

## References

* J. H. Conway and R. K. Guy, *The Book of Numbers*, Springer, 1996,
  DOI: `10.1007/978-1-4612-4072-3`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI: `10.1017/cbo9780511546563`.
* C. Krattenthaler, *Advanced Determinant Calculus*, The Andrews Festschrift, 2001,
  DOI: `10.1007/978-3-642-56513-7_17`; and *Advanced determinant calculus: A complement*,
  Linear Algebra and its Applications (2005), DOI: `10.1016/j.laa.2005.06.042`.
* W. B. Gragg, *The Padé Table and Its Relation to Certain Algorithms of Numerical Analysis*,
  SIAM Review (1972), DOI: `10.1137/1014001`.
* Erez Nesharim, Uri Shapira, Noy Soffer Aranov, *Escape of mass of the Thue-Morse sequence*,
  arXiv:2503.18749 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberWall

/-! ### 1. Diagonally-aligned number walls and half-walls -/

section DiagWall

variable {R : Type*} [CommRing R]

/-- The `(m, n)`-entry of the diagonally-aligned number wall of `S : ℤ → R`. -/
@[expose]
def diagWall (S : ℤ → R) (m n : ℤ) : R :=
  if (m - n) % 2 = 0 then 0
  else (-1 : R) ^ ((((m - n - 1) / 2) * ((m - n + 1) / 2)) / 2).toNat *
    entry S ((m - n - 1) / 2) ((m + n - 1) / 2)

/-- Definitional equation for `PaperLib.NumberWall.diagWall`. -/
theorem diagWall_def (S : ℤ → R) (m n : ℤ) :
    diagWall S m n = if (m - n) % 2 = 0 then 0
      else (-1 : R) ^ ((((m - n - 1) / 2) * ((m - n + 1) / 2)) / 2).toNat *
        entry S ((m - n - 1) / 2) ((m + n - 1) / 2) := rfl

/-- Parity vanishing for `PaperLib.NumberWall.diagWall`. -/
@[simp, grind =]
theorem diagWall_of_parity (S : ℤ → R) {m n : ℤ} (h : (m - n) % 2 = 0) :
    diagWall S m n = 0 := by rw [diagWall_def, ite_eq_left h]

/-- Evaluation of `PaperLib.NumberWall.diagWall` at odd-difference coordinates `Odd (m - n)`. -/
theorem diagWall_of_odd (S : ℤ → R) {m n : ℤ} (h : Odd (m - n)) :
    diagWall S m n = (-1 : R) ^ ((((m - n - 1) / 2) * ((m - n + 1) / 2)) / 2).toNat *
      entry S ((m - n - 1) / 2) ((m + n - 1) / 2) := by
  rw [diagWall_def, ite_eq_right]; rw [Int.odd_iff] at h; omega

/-- Ring-homomorphism naturality for `PaperLib.NumberWall.diagWall`. -/
theorem diagWall_comp_ringHom {R' : Type*} [CommRing R'] (f : R →+* R') (S : ℤ → R) (m n : ℤ) :
    diagWall (f ∘ S) m n = f (diagWall S m n) := by
  rw [diagWall_def, diagWall_def]; split_ifs
  · exact (map_zero f).symm
  · rw [map_mul, map_pow, map_neg, map_one, entry_comp_ringHom]

/-- Diagonal shift invariance for `PaperLib.NumberWall.diagWall`. -/
theorem diagWall_shift (S : ℤ → R) (j m n : ℤ) :
    diagWall (fun k ↦ S (k + j)) m n = diagWall S (m + j) (n + j) := by
  rw [diagWall_def, diagWall_def, show m + j - (n + j) = m - n by omega]; split_ifs
  · rfl
  · rw [entry_shift, show (m + j + (n + j) - 1) / 2 = (m + n - 1) / 2 + j by omega]

/-- Unilateral extension of `b : ℕ → R` to `ℤ → R`: `b k.toNat` for `0 < k` and `0` for `k ≤ 0`. -/
@[expose]
def unilateralExtend (b : ℕ → R) : ℤ → R := fun k ↦ if 0 < k then b k.toNat else 0

/-- Definitional equation for `PaperLib.NumberWall.unilateralExtend`. -/
theorem unilateralExtend_def (b : ℕ → R) (k : ℤ) :
    unilateralExtend b k = if 0 < k then b k.toNat else 0 := rfl

/-- Evaluation of `PaperLib.NumberWall.unilateralExtend` at positive indices. -/
@[simp, grind =]
theorem unilateralExtend_of_pos (b : ℕ → R) {k : ℕ} (hk : 1 ≤ k) :
    unilateralExtend b (k : ℤ) = b k := by
  rw [unilateralExtend_def, ite_eq_left (by omega), Int.toNat_natCast]

/-- Evaluation of `PaperLib.NumberWall.unilateralExtend` at nonpositive indices. -/
@[simp, grind =]
theorem unilateralExtend_of_nonpos (b : ℕ → R) {k : ℤ} (hk : k ≤ 0) :
    unilateralExtend b k = 0 := by rw [unilateralExtend_def, ite_eq_right (by omega)]

/-- The `(m, n)`-entry (`m, n : ℕ`) of the diagonally-aligned half-wall of `b : ℕ → R`. -/
@[expose]
def diagHalfWall (b : ℕ → R) (m n : ℕ) : R := diagWall (unilateralExtend b) m n

/-- Definitional equation for `PaperLib.NumberWall.diagHalfWall`. -/
theorem diagHalfWall_def (b : ℕ → R) (m n : ℕ) :
    diagHalfWall b m n = diagWall (unilateralExtend b) m n := rfl

/-- Parity vanishing for `PaperLib.NumberWall.diagHalfWall`. -/
@[simp, grind =]
theorem diagHalfWall_of_parity (b : ℕ → R) {m n : ℕ} (h : ((m : ℤ) - n) % 2 = 0) :
    diagHalfWall b m n = 0 := diagWall_of_parity (unilateralExtend b) h

/-- Every superdiagonal entry `diagHalfWall b (n - 1) n` (`1 ≤ n`) equals `1`. -/
theorem diagHalfWall_superdiag (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    diagHalfWall b (n - 1) n = 1 := by
  rw [diagHalfWall_def, diagWall_of_odd _ ⟨-1, by omega⟩,
    show (((n - 1 : ℕ) : ℤ) - n - 1) / 2 = -1 by omega,
    show (((n - 1 : ℕ) : ℤ) - n + 1) / 2 = 0 by omega]; simp

/-- All entries strictly above the superdiagonal (`m + 1 < n`) vanish identically. -/
theorem diagHalfWall_above (b : ℕ → R) {m n : ℕ} (h : n > m + 1) :
    diagHalfWall b m n = 0 := by
  rw [diagHalfWall_def, diagWall_def]; split_ifs
  · rfl
  · rw [entry_of_lt_neg_one _ (by omega : ((m : ℤ) - n - 1) / 2 < -1), mul_zero]

/-- The first subdiagonal `diagHalfWall b (n + 1) n` (`1 ≤ n`) recovers the sequence `b n`. -/
theorem diagHalfWall_firstBelow (b : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    diagHalfWall b (n + 1) n = b n := by
  rw [diagHalfWall_def, diagWall_of_odd _ ⟨0, by omega⟩,
    show (((n + 1 : ℕ) : ℤ) - n - 1) / 2 = 0 by omega,
    show (((n + 1 : ℕ) : ℤ) - n + 1) / 2 = 1 by omega,
    show (((n + 1 : ℕ) : ℤ) + n - 1) / 2 = n by omega]; simp [hn]

/-- Shift identity for `PaperLib.NumberWall.diagHalfWall` on the region `1 ≤ n`. -/
theorem diagHalfWall_shift (b : ℕ → R) (j m n : ℕ) (hn : 1 ≤ n) :
    diagHalfWall b (m + j) (n + j) = diagHalfWall (fun k ↦ b (k + j)) m n := by
  rw [diagHalfWall_def, diagHalfWall_def, Nat.cast_add, Nat.cast_add, ← diagWall_shift,
    diagWall_def, diagWall_def]; split_ifs
  · rfl
  · rcases (by omega : ((m : ℤ) - n - 1) / 2 < -1 ∨ ((m : ℤ) - n - 1) / 2 = -1 ∨
        0 ≤ ((m : ℤ) - n - 1) / 2) with hlt | heq | hnn
    · rw [entry_of_lt_neg_one _ hlt, entry_of_lt_neg_one _ hlt]
    · rw [heq, entry_neg_one, entry_neg_one]
    · obtain ⟨rℕ, hrℕ⟩ := Int.eq_ofNat_of_zero_le hnn
      congr 1; rw [hrℕ, entry_ofNat, entry_ofNat]; congr 1; ext p q
      simp only [toeplitzSquare_apply, unilateralExtend_def]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega

end DiagWall

/-! ### 2. Hankel determinant bridge -/

section HankelMatrix

variable {R : Type*}

/-- The `i × i` Hankel matrix `(b (s + p + q))_{0 ≤ p, q < i}` of a sequence `b : ℕ → R`. -/
@[expose]
def hankelMatrix (b : ℕ → R) (i s : ℕ) : Matrix (Fin i) (Fin i) R :=
  Matrix.of fun (p q : Fin i) ↦ b (s + p + q)

/-- Definitional equation for `PaperLib.NumberWall.hankelMatrix`. -/
theorem hankelMatrix_def (b : ℕ → R) (i s : ℕ) :
    hankelMatrix b i s = Matrix.of fun (p q : Fin i) ↦ b (s + p + q) := rfl

/-- Entrywise evaluation of `PaperLib.NumberWall.hankelMatrix`. -/
@[simp, grind =]
theorem hankelMatrix_apply (b : ℕ → R) (i s : ℕ) (p q : Fin i) :
    hankelMatrix b i s p q = b (s + p + q) := rfl

end HankelMatrix

section Hankel

variable {R : Type*} [CommRing R]

/-- The `i × i` Hankel determinant `(hankelMatrix b i s).det` of `b : ℕ → R` at offset `s`. -/
@[expose]
def hankelDet (b : ℕ → R) (i s : ℕ) : R := (hankelMatrix b i s).det

/-- Definitional equation for `PaperLib.NumberWall.hankelDet`. -/
theorem hankelDet_def (b : ℕ → R) (i s : ℕ) : hankelDet b i s = (hankelMatrix b i s).det := rfl

/-- Order-`0` Hankel determinant is `1`. -/
@[simp, grind =]
theorem hankelDet_zero (b : ℕ → R) (s : ℕ) : hankelDet b 0 s = 1 := Matrix.det_isEmpty

/-- Relating `(toeplitzSquare S c r).det` to `hankelDet` via row reversal `Fin.revPerm`. -/
theorem toeplitzSquare_det_eq_hankelDet (S : ℤ → R) (c : ℤ) (r : ℕ) (h : 0 ≤ c - r) :
    (toeplitzSquare S c r).det =
      (-1 : R) ^ (r * (r + 1) / 2) * hankelDet (fun k ↦ S (k : ℤ)) (r + 1) (c - r).toNat := by
  have hdet := congrArg Matrix.det (show (toeplitzSquare S c r).submatrix Fin.revPerm id =
      hankelMatrix (fun k ↦ S (k : ℤ)) (r + 1) (c - r).toNat by
    ext p q; simp only [Matrix.submatrix_apply, id_eq, toeplitzSquare_apply, Fin.revPerm_apply,
      Fin.val_rev, hankelMatrix_apply]; congr 1; omega)
  rw [Matrix.det_permute, Fin.sign_revPerm, Nat.choose_two_right, Nat.add_sub_cancel,
    Nat.mul_comm (r + 1) r, ← hankelDet_def] at hdet
  calc (toeplitzSquare S c r).det
      = (-1 : R) ^ (r * (r + 1) / 2) * ((-1 : R) ^ (r * (r + 1) / 2) *
          (toeplitzSquare S c r).det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R) ^ (r * (r + 1) / 2) *
          hankelDet (fun k ↦ S (k : ℤ)) (r + 1) (c - r).toNat := by
        congr 1; simpa [Units.val_pow_eq_pow_val] using hdet

/-- On `1 ≤ n ≤ m` with `Odd (m - n)`, `diagHalfWall b m n` equals `hankelDet b ((m - n + 1) / 2) n`
with no sign factor over any commutative ring `R`. -/
theorem diagHalfWall_eq_hankelDet (b : ℕ → R) {m n : ℕ} (hn : 1 ≤ n) (hmn : n ≤ m)
    (hodd : Odd (m - n)) :
    diagHalfWall b m n = hankelDet b ((m - n + 1) / 2) n := by
  obtain ⟨k, hk⟩ := hodd; rw [diagHalfWall_def, diagWall_of_odd _ ⟨k, by omega⟩]
  set r : ℕ := (m - n - 1) / 2; have hr1 : ((m : ℤ) - n - 1) / 2 = r := by omega
  have htoNat : ((((m : ℤ) - n - 1) / 2) * (((m : ℤ) - n + 1) / 2) / 2).toNat =
      r * (r + 1) / 2 := by
    rw [hr1, show ((m : ℤ) - n + 1) / 2 = r + 1 by omega,
      show ((r : ℤ) * (r + 1) / 2) = ((r * (r + 1) / 2 : ℕ) : ℤ) by norm_cast, Int.toNat_natCast]
  rw [htoNat, hr1, entry_ofNat,
    toeplitzSquare_det_eq_hankelDet (unilateralExtend b) (((m : ℤ) + n - 1) / 2) r (by omega),
    show (m - n + 1) / 2 = r + 1 by omega, show (((m : ℤ) + n - 1) / 2 - r).toNat = n by omega,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    hankelDet_def, hankelDet_def]
  congr 1; ext p q; exact unilateralExtend_of_pos b (by omega)

end Hankel

/-! ### 3. Lunnon's diagonal number wall axioms -/

section Axioms

variable {K : Type*} [Field K]

/-- Parity condition for a diagonal number wall: entries with `(m : ℤ) % 2 = (n : ℤ) % 2` vanish
for `1 ≤ n`. -/
@[expose]
def IsDiagParity (G : ℕ → ℕ → K) : Prop :=
  ∀ m n : ℕ, 1 ≤ n → (m : ℤ) % 2 = (n : ℤ) % 2 → G m n = 0

/-- Local diagonal diamond identity (`Ex`) for a diagonal Hankel-aligned number wall over `K`:
`G m n ^ 2 = G (m - 1) (n - 1) * G (m + 1) (n + 1) - G (m - 1) (n + 1) * G (m + 1) (n - 1)`. -/
@[expose]
def IsDiagEx (G : ℕ → ℕ → K) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
    G m n ^ 2 =
      G (m - 1) (n - 1) * G (m + 1) (n + 1) - G (m - 1) (n + 1) * G (m + 1) (n - 1)

/-- Inner-frame cross-product relation around an interior zero rectangle `[m₁, m₂] × [n₁, n₂]`
for a diagonal Hankel-aligned number wall over `K`. -/
@[expose]
def IsDiagInnerFrame (G : ℕ → ℕ → K) : Prop :=
  ∀ m₁ m₂ n₁ n₂ : ℕ, 1 ≤ n₁ → m₁ + 2 ≤ m₂ → n₁ + 2 ≤ n₂ →
    (∀ m ∈ Finset.Icc m₁ m₂, ∀ n ∈ Finset.Icc n₁ n₂,
      (m, n) ≠ (m₁, n₂) → (m, n) ≠ (m₁, n₁) →
      (m, n) ≠ (m₂, n₁) → (m, n) ≠ (m₂, n₂) → G m n = 0) →
    G m₁ n₂ * G m₂ n₁ = G m₁ n₁ * G m₂ n₂

/-- Outer-frame relation around a nonzero-cornered interior zero rectangle
`[m₁ + 1, m₂ - 1] × [n₁ + 1, n₂ - 1]` for a diagonal Hankel-aligned number wall over `K`. -/
@[expose]
def IsDiagOuterFrame (G : ℕ → ℕ → K) : Prop :=
  ∀ m₁ m₂ n₁ n₂ : ℕ, 1 ≤ n₁ → m₁ + 4 ≤ m₂ → n₁ + 4 ≤ n₂ →
    let im₁ := m₁ + 1; let im₂ := m₂ - 1; let in₁ := n₁ + 1; let in₂ := n₂ - 1
    G im₁ in₂ ≠ 0 → G im₁ in₁ ≠ 0 → G im₂ in₁ ≠ 0 → G im₂ in₂ ≠ 0 →
      (∀ m ∈ Finset.Icc im₁ im₂, ∀ n ∈ Finset.Icc in₁ in₂,
        (m, n) ≠ (im₁, in₂) → (m, n) ≠ (im₁, in₁) →
        (m, n) ≠ (im₂, in₁) → (m, n) ≠ (im₂, in₂) → G m n = 0) →
    (G m₁ n₂ * G (im₁ + 1) n₁ - G m₁ n₁ * G (im₁ + 1) n₂) * G im₂ in₂ * G im₂ in₁ =
      (G m₂ n₁ * G (im₂ - 1) n₂ - G m₂ n₂ * G (im₂ - 1) n₁) * G im₁ in₂ * G im₁ in₁

/-- Lunnon's four diagonal number wall axioms for `G : ℕ → ℕ → K`. -/
@[expose]
def IsDiagNumberWall (G : ℕ → ℕ → K) : Prop :=
  IsDiagParity G ∧ IsDiagEx G ∧ IsDiagInnerFrame G ∧ IsDiagOuterFrame G

/-- Definitional unfolding of `IsDiagParity`. -/
theorem IsDiagParity_def (G : ℕ → ℕ → K) :
    IsDiagParity G ↔
      ∀ m n : ℕ, 1 ≤ n → (m : ℤ) % 2 = (n : ℤ) % 2 → G m n = 0 := Iff.rfl

/-- Definitional unfolding of `IsDiagEx`. -/
theorem IsDiagEx_def (G : ℕ → ℕ → K) :
    IsDiagEx G ↔
      ∀ m n : ℕ, 1 ≤ m → 2 ≤ n →
        G m n ^ 2 =
          G (m - 1) (n - 1) * G (m + 1) (n + 1) - G (m - 1) (n + 1) * G (m + 1) (n - 1) :=
  Iff.rfl

/-- Definitional unfolding of `IsDiagInnerFrame`. -/
theorem IsDiagInnerFrame_def (G : ℕ → ℕ → K) :
    IsDiagInnerFrame G ↔
      ∀ m₁ m₂ n₁ n₂ : ℕ, 1 ≤ n₁ → m₁ + 2 ≤ m₂ → n₁ + 2 ≤ n₂ →
        (∀ m ∈ Finset.Icc m₁ m₂, ∀ n ∈ Finset.Icc n₁ n₂,
          (m, n) ≠ (m₁, n₂) → (m, n) ≠ (m₁, n₁) →
          (m, n) ≠ (m₂, n₁) → (m, n) ≠ (m₂, n₂) → G m n = 0) →
        G m₁ n₂ * G m₂ n₁ = G m₁ n₁ * G m₂ n₂ := Iff.rfl

/-- Definitional unfolding of `IsDiagOuterFrame`. -/
theorem IsDiagOuterFrame_def (G : ℕ → ℕ → K) :
    IsDiagOuterFrame G ↔
      ∀ m₁ m₂ n₁ n₂ : ℕ, 1 ≤ n₁ → m₁ + 4 ≤ m₂ → n₁ + 4 ≤ n₂ →
        let im₁ := m₁ + 1; let im₂ := m₂ - 1; let in₁ := n₁ + 1; let in₂ := n₂ - 1
        G im₁ in₂ ≠ 0 → G im₁ in₁ ≠ 0 → G im₂ in₁ ≠ 0 → G im₂ in₂ ≠ 0 →
          (∀ m ∈ Finset.Icc im₁ im₂, ∀ n ∈ Finset.Icc in₁ in₂,
            (m, n) ≠ (im₁, in₂) → (m, n) ≠ (im₁, in₁) →
            (m, n) ≠ (im₂, in₁) → (m, n) ≠ (im₂, in₂) → G m n = 0) →
        (G m₁ n₂ * G (im₁ + 1) n₁ - G m₁ n₁ * G (im₁ + 1) n₂) * G im₂ in₂ * G im₂ in₁ =
          (G m₂ n₁ * G (im₂ - 1) n₂ - G m₂ n₂ * G (im₂ - 1) n₁) * G im₁ in₂ * G im₁ in₁ :=
  Iff.rfl

/-- Definitional unfolding of `IsDiagNumberWall`. -/
theorem IsDiagNumberWall_def (G : ℕ → ℕ → K) :
    IsDiagNumberWall G ↔
      IsDiagParity G ∧ IsDiagEx G ∧ IsDiagInnerFrame G ∧ IsDiagOuterFrame G := Iff.rfl

end Axioms

/-! ### 4. Coordinate, sign, and window-dichotomy helpers -/

section Helpers

private def triExp (r : ℤ) : ℕ := (r * (r + 1) / 2).toNat

private theorem two_mul_triExp (r : ℤ) : 2 * (triExp r : ℤ) = r * (r + 1) := by
  have hnn : 0 ≤ r * (r + 1) := by nlinarith [sq_nonneg (2 * r + 1)]
  have hdvd : 2 ∣ r * (r + 1) := by
    rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (r + 1), by rw [hk]; ring⟩
    · exact ⟨r * (k + 1), by rw [hk]; ring⟩
  rw [triExp, Int.toNat_of_nonneg (Int.ediv_nonneg hnn (by norm_num)), Int.mul_ediv_cancel' hdvd]

private theorem neg_one_pow_eq_of_even_diff {R : Type*} [CommRing R] {a b : ℕ}
    (h : Even ((a : ℤ) - b)) : (-1 : R) ^ a = (-1 : R) ^ b := by
  obtain ⟨t, ht⟩ := h; obtain ⟨k, hk⟩ : Even (a + b) := ⟨(t + b).toNat, by omega⟩
  calc (-1 : R) ^ a = (-1 : R) ^ (a + b) * (-1 : R) ^ b := by
        rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ b := by rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem neg_one_pow_triExp_succ_pred {R : Type*} [CommRing R] (r : ℤ) :
    (-1 : R) ^ (triExp (r + 1) + triExp (r - 1)) = -1 := by
  have := two_mul_triExp (r + 1); have := two_mul_triExp (r - 1); have := two_mul_triExp r
  exact (neg_one_pow_eq_of_even_diff (R := R) (a := triExp (r + 1) + triExp (r - 1)) (b := 1)
    ⟨triExp r, by push_cast; linarith⟩).trans (pow_one (-1 : R))

private theorem neg_one_pow_triExp_inner {R : Type*} [CommRing R] (r₁ : ℤ) (k ℓ : ℕ) :
    (-1 : R) ^ (triExp (r₁ - ℓ) + triExp (r₁ + k)) =
      (-1 : R) ^ (triExp r₁ + triExp (r₁ + k - ℓ) + (k + ℓ - 1) * ℓ) := by
  have := two_mul_triExp (r₁ - ℓ); have := two_mul_triExp (r₁ + k)
  have := two_mul_triExp r₁; have := two_mul_triExp (r₁ + k - ℓ)
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · refine neg_one_pow_eq_of_even_diff ⟨-(((ℓ : ℤ) * (ℓ - 1)) / 2), ?_⟩
    have hdvd : 2 ∣ (ℓ : ℤ) * (ℓ - 1) := by
      rcases Nat.even_or_odd ℓ with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
        [exact ⟨t * (ℓ - 1), by push_cast [ht]; ring⟩; exact ⟨ℓ * t, by push_cast [ht]; ring⟩]
    have := Int.mul_ediv_cancel' hdvd; have hsub : ((k + ℓ - 1 : ℕ) : ℤ) = k + ℓ - 1 := by omega
    push_cast; rw [hsub]; linarith

private theorem diagHalfWall_rc {R : Type*} [CommRing R] (b : ℕ → R)
    {m n : ℕ} {r c : ℤ} (hm : (m : ℤ) = c + r + 1) (hn : (n : ℤ) = c - r) :
    diagHalfWall b m n = (-1 : R) ^ triExp r * entry (unilateralExtend b) r c := by
  rw [diagHalfWall_def, diagWall_of_odd _ ⟨r, by omega⟩,
    show ((m : ℤ) - n - 1) / 2 = r by omega, show ((m : ℤ) - n + 1) / 2 = r + 1 by omega,
    show ((m : ℤ) + n - 1) / 2 = c by omega]; rfl

private theorem entry_eq_zero_of_unilateralExtend_vanish {K : Type*} [Field K] (b : ℕ → K)
    {M : ℤ} (hb : ∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ M → b k = 0) (r : ℕ) {c : ℤ} (hc : c ≤ M) :
    entry (unilateralExtend b) r c = 0 := by
  rw [entry_ofNat]; refine Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun j ↦ ?_
  simp only [toeplitzSquare_apply, Fin.val_last]
  rcases le_or_gt (c + (j : ℤ) - r) 0 with h0 | hpos
  · exact unilateralExtend_of_nonpos b h0
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos.le
    rw [hk, unilateralExtend_of_pos b (by omega)]; exact hb k (by omega) (by have := j.isLt; omega)

private theorem topmost_zero_of_entry_eq_zero {K : Type*} [Field K] (S : ℤ → K)
    {r : ℕ} {c : ℤ} (h0 : entry S r c = 0) :
    ∃ r₀ : ℕ, r₀ ≤ r ∧ (∀ r' : ℕ, r₀ ≤ r' → r' ≤ r → entry S r' c = 0) ∧
      entry S ((r₀ : ℤ) - 1) c ≠ 0 := by
  classical
  have hex : ∃ r₀ ≤ r, ∀ r' : ℕ, r₀ ≤ r' → r' ≤ r → entry S r' c = 0 :=
    ⟨r, le_rfl, fun r' _ _ ↦ by rw [show r' = r by omega]; exact h0⟩
  let r₀ := Nat.find hex; obtain ⟨hr₀_le, hr₀_run⟩ := Nat.find_spec hex
  refine ⟨r₀, hr₀_le, hr₀_run, ?_⟩
  rcases eq_or_ne r₀ 0 with h00 | h0ne
  · simp [h00]
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero h0ne; intro hpred
    rw [show (r₀ : ℤ) - 1 = (r' : ℤ) by omega] at hpred
    exact Nat.find_min hex (by omega : r' < r₀) ⟨by omega, fun t _ ht2 ↦
      if ht : t = r' then ht ▸ hpred else hr₀_run t (by omega) ht2⟩

private theorem window_extend_of_tail_zero {K : Type*} [Field K] (S : ℤ → K)
    {r₀ : ℕ} {c n_L : ℤ} (hne : entry S ((r₀ : ℤ) - 1) c ≠ 0)
    {coeff : Fin (r₀ + 1) → K} (hc0 : coeff 0 = 1) (hnL : n_L ≤ c)
    (hd : ∀ t : ℤ, n_L ≤ t → discrepancy S coeff t = 0)
    (hdL : discrepancy S coeff (n_L - 1) ≠ 0) (M : ℤ) (hM : c + r₀ ≤ M) :
    ∃ S' : ℤ → K, (∀ t ≤ M, S' t = S t) ∧ IsWindow S' r₀ n_L (M - n_L - r₀ + 1).toNat := by
  let S' : ℤ → K := fun t ↦ if t = M + 1 then S (M + 1) + 1 else S t
  have hagree : ∀ t ≤ M, S' t = S t := fun t ht ↦ ite_eq_right (by omega)
  have hdisc_le : ∀ t ≤ M, discrepancy S' coeff t = discrepancy S coeff t := fun t ht ↦ by
    rw [discrepancy_apply, discrepancy_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hagree _ (by omega)]
  have hdisc_top : discrepancy S' coeff (M + 1) = 1 := by
    have hdM := hd (M + 1) (by omega)
    rw [discrepancy_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero, hc0,
      one_mul] at hdM ⊢
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [hagree _ (by have := Fin.val_succ j; omega)],
      show S' (M + 1) = S (M + 1) + 1 by simp [S']]; linear_combination hdM
  have hne' : entry S' ((r₀ : ℤ) - 1) c ≠ 0 := by
    cases r₀ with
    | zero => simp
    | succ r' =>
      rw [show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega, entry_ofNat] at hne ⊢
      convert hne using 2; ext p q; exact hagree _ (by have := q.isLt; omega)
  exact ⟨S', hagree, (square_window_theorem S' hne' hc0 hnL hM
    (fun t ht1 ht2 ↦ (hdisc_le t ht2).trans (hd t ht1))
    (by rw [hdisc_le _ (by omega)]; exact hdL) (by rw [hdisc_top]; exact one_ne_zero)).2.2.2⟩

private theorem topmost_zero_dichotomy {K : Type*} [Field K] (b : ℕ → K)
    {r₀ : ℕ} {c : ℤ} (h0 : entry (unilateralExtend b) r₀ c = 0)
    (hne : entry (unilateralExtend b) ((r₀ : ℤ) - 1) c ≠ 0) :
    (∀ k : ℕ, 1 ≤ k → (k : ℤ) ≤ c + r₀ → b k = 0) ∨
      (∃ n_L ≤ c, (∀ r' ≥ r₀, ∀ c' ≥ n_L, entry (unilateralExtend b) r' c' = 0) ∧
        (∀ c' ≥ n_L - 1, entry (unilateralExtend b) ((r₀ : ℤ) - 1) c' ≠ 0) ∧
        (∀ r' : ℕ, r₀ ≤ r' + 1 → entry (unilateralExtend b) r' (n_L - 1) ≠ 0)) ∨
      (∃ n_L : ℤ, ∃ L : ℕ, 1 ≤ L ∧ n_L ≤ c ∧ c < n_L + L ∧
        IsWindow (unilateralExtend b) r₀ n_L L) := by
  classical
  let S := unilateralExtend b
  obtain ⟨coeff, ⟨hc0, hcd⟩, _⟩ := existsUnique_monic_recurrence S r₀ c h0 hne
  by_cases hleft : ∃ t₁ < c, discrepancy S coeff t₁ ≠ 0
  · obtain ⟨t₁, _, ht₁_ne⟩ := hleft
    have hexL : ∃ k : ℕ, discrepancy S coeff (c - 1 - k) ≠ 0 :=
      ⟨(c - 1 - t₁).toNat, by convert ht₁_ne using 2; omega⟩
    let kL := Nat.find hexL; let n_L := c - kL; have hnL_le : n_L ≤ c := by dsimp [n_L]; omega
    have hdL : discrepancy S coeff (n_L - 1) ≠ 0 := by
      convert Nat.find_spec hexL using 2; dsimp [n_L, kL]; omega
    have hd_left : ∀ t, n_L ≤ t → t ≤ c + r₀ → discrepancy S coeff t = 0 := fun t ht1 ht2 ↦ by
      by_cases hlt : t < c
      · have hm := not_not.mp (Nat.find_min hexL (by dsimp [n_L] at ht1; omega :
          (c - 1 - t).toNat < kL))
        rwa [show c - 1 - (((c - 1 - t).toNat : ℕ) : ℤ) = t by omega] at hm
      · exact hcd t (by omega) ht2
    by_cases hright : ∃ t₂ > c + r₀, discrepancy S coeff t₂ ≠ 0
    · obtain ⟨t₂, _, ht₂_ne⟩ := hright
      have hexR : ∃ k : ℕ, discrepancy S coeff (c + r₀ + 1 + k) ≠ 0 :=
        ⟨(t₂ - (c + r₀ + 1)).toNat, by convert ht₂_ne using 2; omega⟩
      let kR := Nat.find hexR; let n_R := c + r₀ + kR
      have hd_all : ∀ t, n_L ≤ t → t ≤ n_R → discrepancy S coeff t = 0 := fun t ht1 ht2 ↦ by
        by_cases hle : t ≤ c + r₀
        · exact hd_left t ht1 hle
        · have hm := not_not.mp (Nat.find_min hexR (by dsimp [n_R] at ht2; omega :
            (t - (c + r₀ + 1)).toNat < kR))
          rwa [show c + r₀ + 1 + (((t - (c + r₀ + 1)).toNat : ℕ) : ℤ) = t by omega] at hm
      have hsw := square_window_theorem S hne hc0 hnL_le (by dsimp [n_R]; omega) hd_all hdL
        (by convert Nat.find_spec hexR using 2; dsimp [n_R, kR]; omega)
      exact Or.inr (Or.inr ⟨n_L, (n_R - n_L - r₀ + 1).toNat, hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2⟩)
    · push Not at hright
      have hd_tail : ∀ t, n_L ≤ t → discrepancy S coeff t = 0 := fun t ht ↦
        if hle : t ≤ c + r₀ then hd_left t ht hle else hright t (by omega)
      have hex_win := fun M hM ↦ window_extend_of_tail_zero S hne hc0 hnL_le hd_tail hdL M hM
      have h_eq : ∀ {M : ℤ} {S' : ℤ → K}, (∀ t ≤ M, S' t = S t) → ∀ (r' : ℕ) (c' : ℤ),
          c' + r' ≤ M → entry S' r' c' = entry S r' c' := fun hagree r' c' hle ↦ by
        rw [entry_ofNat, entry_ofNat]; congr 1; ext p q; exact hagree _ (by have := q.isLt; omega)
      refine Or.inr (Or.inl ⟨n_L, hnL_le, fun r' hr' c' hc' ↦ ?_, fun c' hc' ↦ ?_, fun r' hr' ↦ ?_⟩)
      · obtain ⟨S', hagree, hwin⟩ := hex_win (max (c + r₀) (c' + r') + 1) (by omega)
        have h0' := hwin.1.2.2 (r' - r₀) (c' - n_L).toNat (by omega) (by omega)
        rwa [show (r₀ : ℤ) + (r' - r₀ : ℕ) = r' by omega,
          show n_L + (c' - n_L).toNat = c' by omega, h_eq hagree r' c' (by omega)] at h0'
      · obtain ⟨S', hagree, hwin⟩ := hex_win (max (c + r₀) (c' + r₀) + 1) (by omega)
        have htop' := (hwin.2 (c' - (n_L - 1)).toNat (by omega)).1
        rw [innerTop_apply, show n_L - 1 + (c' - (n_L - 1)).toNat = c' by omega] at htop'
        cases r₀ with
        | zero => simp
        | succ r' =>
          rw [show ((r' + 1 : ℕ) : ℤ) - 1 = r' by omega] at htop' ⊢
          rwa [h_eq hagree r' c' (by omega)] at htop'
      · obtain ⟨S', hagree, hwin⟩ := hex_win (max (c + r₀) (n_L - 1 + r') + 1) (by omega)
        have hleft' := (hwin.2 (r' + 1 - r₀) (by omega)).2.1
        rwa [innerLeft_apply, show (r₀ : ℤ) - 1 + (r' + 1 - r₀ : ℕ) = r' by omega,
          h_eq hagree r' (n_L - 1) (by omega)] at hleft'
  · push Not at hleft; refine Or.inl fun k hk1 hk2 ↦ ?_
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hdk := if hlt : (k : ℤ) < c then hleft k hlt else hcd k (by omega) hk2
      rw [discrepancy_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero, hc0,
        one_mul] at hdk; dsimp only [S] at hdk; rw [unilateralExtend_of_pos b hk1] at hdk
      have hsum0 : ∑ j : Fin r₀, coeff j.succ * S ((k : ℤ) - (j.succ : ℤ)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [S]; have hjs : (j.succ : ℕ) = (j : ℕ) + 1 := Fin.val_succ j
          rcases le_or_gt ((k : ℤ) - (j.succ : ℤ)) 0 with hle | hpos
          · rw [unilateralExtend_of_nonpos b hle, mul_zero]
          · obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le hpos.le
            rw [hk', unilateralExtend_of_pos b (by omega),
              ih k' (by omega) (by omega) (by omega), mul_zero]
      rwa [hsum0, add_zero] at hdk

private theorem upperTri_toeplitz_det_vanish {K : Type*} [Field K] (b : ℕ → K)
    {c₀ : ℤ} (hc₀ : 1 ≤ c₀) (j : ℕ) (hj : 1 ≤ j)
    (hvan : ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ c₀ + (j - 1 : ℕ) → b t = 0) :
    entry (unilateralExtend b) ((j : ℤ) - 1) (c₀ + j) = b (c₀ + j).toNat ^ j := by
  rw [show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega, entry_ofNat]
  rw [Matrix.det_of_isUpperTriangular (by
    intro p q hpq; have hlt : (q : ℕ) < (p : ℕ) := hpq; simp only [toeplitzSquare_apply]
    rcases le_or_gt (c₀ + j + (q : ℤ) - (p : ℤ)) 0 with h0 | hpos
    · exact unilateralExtend_of_nonpos b h0
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hpos.le
      rw [ht, unilateralExtend_of_pos b (by omega)]; exact hvan t (by omega) (by omega))]
  simp_rw [show ∀ p : Fin (j - 1 + 1),
      toeplitzSquare (unilateralExtend b) (c₀ + j) (j - 1) p p = b (c₀ + j).toNat from fun p ↦ by
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ c₀ + j)
    simp only [toeplitzSquare_apply, add_sub_cancel_right]
    rw [ht, unilateralExtend_of_pos b (by omega), Int.toNat_natCast],
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.sub_add_cancel hj]

private theorem b_vanish_along_top {K : Type*} [Field K] (b : ℕ → K)
    {c₀ : ℤ} (hc₀ : 1 ≤ c₀) (hinit : ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ c₀ → b t = 0)
    (Kmax : ℕ) (hstep : ∀ j < Kmax, entry (unilateralExtend b) (j : ℤ) (c₀ + (j + 1 : ℕ)) = 0) :
    ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ c₀ + Kmax → b t = 0 := by
  have haux : ∀ j ≤ Kmax, ∀ t : ℕ, 1 ≤ t → (t : ℤ) ≤ c₀ + j → b t = 0 := fun j hj ↦ by
    induction j with
    | zero => exact fun t ht1 ht2 ↦ hinit t ht1 (by omega)
    | succ j ih =>
      have h0j := hstep j (by omega)
      rw [show (j : ℤ) = (((j + 1 : ℕ) : ℕ) : ℤ) - 1 by omega,
        upperTri_toeplitz_det_vanish b hc₀ (j + 1) (by omega)
          (fun t ht1 ht2 ↦ ih (by omega) t ht1 (by omega)), pow_eq_zero_iff (by omega)] at h0j
      intro t ht1 ht2; rcases eq_or_lt_of_le ht2 with hteq | htlt
      · rw [show t = (c₀ + (j + 1 : ℕ)).toNat by omega]; exact h0j
      · exact ih (by omega) t ht1 (by omega)
  exact haux Kmax le_rfl

private theorem rect_noncorner_entry_zero {K : Type*} [Field K] {b : ℕ → K} {m₁ m₂ n₁ n₂ : ℕ}
    (hzero : ∀ m ∈ Finset.Icc m₁ m₂, ∀ n ∈ Finset.Icc n₁ n₂, (m, n) ≠ (m₁, n₂) →
      (m, n) ≠ (m₁, n₁) → (m, n) ≠ (m₂, n₁) → (m, n) ≠ (m₂, n₂) → diagHalfWall b m n = 0)
    {r' c' : ℤ} (hbd : (m₁ : ℤ) ≤ c' + r' + 1 ∧ c' + r' + 1 ≤ m₂ ∧
      (n₁ : ℤ) ≤ c' - r' ∧ c' - r' ≤ n₂)
    (hnc : (c' + r' + 1 = m₁ ∧ (c' - r' = n₂ ∨ c' - r' = n₁)) ∨
      (c' + r' + 1 = m₂ ∧ (c' - r' = n₁ ∨ c' - r' = n₂)) → False) :
    entry (unilateralExtend b) r' c' = 0 := by
  have hz := hzero (c' + r' + 1).toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (c' - r').toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [diagHalfWall_rc b (r := r') (c := c') (by omega) (by omega), mul_eq_zero,
    or_iff_right (pow_ne_zero _ (by norm_num))] at hz
  refine hz ?_ ?_ ?_ ?_ <;>
    (intro h; have := congrArg Prod.fst h; have := congrArg Prod.snd h; exact hnc (by omega))

private theorem diagHalfWall_eq_zero_of_isWindow {K : Type*} [Field K] {b : ℕ → K}
    {r₀ : ℕ} {n_L : ℤ} {L : ℕ} (hw : IsWindow (unilateralExtend b) r₀ n_L L)
    {m n : ℕ} (hr1 : 2 * (r₀ : ℤ) ≤ (m : ℤ) - n - 1)
    (hr2 : (m : ℤ) - n - 1 < 2 * ((r₀ : ℤ) + L))
    (hc1 : 2 * n_L ≤ (m : ℤ) + n - 1) (hc2 : (m : ℤ) + n - 1 < 2 * (n_L + L)) :
    diagHalfWall b m n = 0 := by
  by_cases hpar : ((m : ℤ) - n) % 2 = 0
  · exact diagHalfWall_of_parity b hpar
  · set r : ℤ := ((m : ℤ) - n - 1) / 2; set c : ℤ := ((m : ℤ) + n - 1) / 2
    rw [diagHalfWall_rc b (r := r) (c := c) (by omega) (by omega)]
    have hwin0 := hw.1.2.2 (r - r₀).toNat (c - n_L).toNat (by omega) (by omega)
    rw [show (r₀ : ℤ) + ((r - r₀).toNat : ℤ) = r by omega,
      show n_L + ((c - n_L).toNat : ℤ) = c by omega] at hwin0; rw [hwin0, mul_zero]

private theorem diagHalfWall_eq_zero_on_Icc_of_isWindow {K : Type*} [Field K] {b : ℕ → K}
    {r₀ : ℕ} {n_L : ℤ} {L : ℕ} (hw : IsWindow (unilateralExtend b) r₀ n_L L) {m₁ m₂ n₁ n₂ : ℕ}
    (hm_odd : ((m₁ : ℤ) - n₁) % 2 ≠ 0) (hm_ev : ((m₂ : ℤ) - m₁) % 2 = 0)
    (hn_ev : ((n₂ : ℤ) - n₁) % 2 = 0)
    (h1 : 2 * (r₀ : ℤ) - 1 ≤ (m₁ : ℤ) - n₂) (h2 : (m₂ : ℤ) - n₁ ≤ 2 * ((r₀ : ℤ) + L) + 1)
    (h3 : 2 * n_L - 1 ≤ (m₁ : ℤ) + n₁) (h4 : (m₂ : ℤ) + n₂ ≤ 2 * (n_L + L) + 1) :
    ∀ m' ∈ Finset.Icc m₁ m₂, ∀ n' ∈ Finset.Icc n₁ n₂, (m', n') ≠ (m₁, n₂) →
      (m', n') ≠ (m₁, n₁) → (m', n') ≠ (m₂, n₁) → (m', n') ≠ (m₂, n₂) →
      diagHalfWall b m' n' = 0 := by
  intro m' hm' n' hn' hc12 hc11 hc21 hc22; rw [Finset.mem_Icc] at hm' hn'
  by_cases hpar : ((m' : ℤ) - n') % 2 = 0
  · exact diagHalfWall_of_parity b hpar
  · have : ((m₁ : ℤ) - n₂ < m' - n') ∧ ((m' : ℤ) - n' < m₂ - n₁) ∧
        ((m₁ : ℤ) + n₁ < m' + n') ∧ ((m' : ℤ) + n' < m₂ + n₂) :=
      ⟨lt_of_le_of_ne (by omega) fun h ↦ hc12 (Prod.ext (by omega) (by omega)),
       lt_of_le_of_ne (by omega) fun h ↦ hc21 (Prod.ext (by omega) (by omega)),
       lt_of_le_of_ne (by omega) fun h ↦ hc11 (Prod.ext (by omega) (by omega)),
       lt_of_le_of_ne (by omega) fun h ↦ hc22 (Prod.ext (by omega) (by omega))⟩
    have : ((m₁ : ℤ) - n₂) % 2 ≠ 0 ∧ ((m₂ : ℤ) - n₁) % 2 ≠ 0 ∧ ((m₁ : ℤ) + n₁) % 2 ≠ 0 ∧
        ((m₂ : ℤ) + n₂) % 2 ≠ 0 ∧ ((m' : ℤ) + n') % 2 ≠ 0 := by omega
    exact diagHalfWall_eq_zero_of_isWindow hw (by omega) (by omega) (by omega) (by omega)

end Helpers

/-! ### 5. Soundness: `diagHalfWall b` satisfies `IsDiagNumberWall` -/

section Soundness

variable {K : Type*} [Field K]

private theorem isDiagParity_diagHalfWall (b : ℕ → K) : IsDiagParity (diagHalfWall b) :=
  fun _ _ _ h ↦ diagHalfWall_of_parity b (by omega)

private theorem isDiagEx_diagHalfWall (b : ℕ → K) : IsDiagEx (diagHalfWall b) := by
  intro m n hm hn
  by_cases hpar : ((m : ℤ) - n) % 2 = 0
  · rw [diagHalfWall_of_parity b hpar, diagHalfWall_of_parity b (by omega),
      diagHalfWall_of_parity b (by omega), diagHalfWall_of_parity b (by omega),
      diagHalfWall_of_parity b (by omega)]; ring
  · set r : ℤ := ((m : ℤ) - n - 1) / 2; set c : ℤ := ((m : ℤ) + n - 1) / 2
    rw [diagHalfWall_rc b (by omega : (m : ℤ) = c + r + 1) (by omega : (n : ℤ) = c - r),
      diagHalfWall_rc b (m := m - 1) (n := n - 1) (r := r) (c := c - 1) (by omega) (by omega),
      diagHalfWall_rc b (m := m + 1) (n := n + 1) (r := r) (c := c + 1) (by omega) (by omega),
      diagHalfWall_rc b (m := m - 1) (n := n + 1) (r := r - 1) (c := c) (by omega) (by omega),
      diagHalfWall_rc b (m := m + 1) (n := n - 1) (r := r + 1) (c := c) (by omega) (by omega)]
    rcases lt_or_ge r (-1) with hrlt | hrge
    · simp only [entry_of_lt_neg_one _ hrlt, entry_of_lt_neg_one _ (by omega : r - 1 < -1)]; ring
    · have hfc := firstFrameConstraint (unilateralExtend b) (by omega : 0 ≤ r + 1) c
      rw [show r + 1 - 2 = r - 1 by omega, show r + 1 - 1 = r by omega] at hfc
      have hs1 : ((-1 : K) ^ triExp r) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hs2 : (-1 : K) ^ triExp (r - 1) * (-1 : K) ^ triExp (r + 1) = -1 :=
        (by rw [mul_comm, ← pow_add] : _ = (-1 : K) ^ (triExp (r + 1) + triExp (r - 1))).trans
          (neg_one_pow_triExp_succ_pred r)
      rw [mul_pow, hs1, one_mul]
      linear_combination -hfc -
        entry (unilateralExtend b) r (c - 1) * entry (unilateralExtend b) r (c + 1) * hs1 +
        entry (unilateralExtend b) (r - 1) c * entry (unilateralExtend b) (r + 1) c * hs2

private theorem diag_AD_window_aux {b : ℕ → K} {m₁ m₂ n₁ n₂ k ℓ δ : ℕ} {r_t c_t : ℤ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hδ : δ = 0 ∨ δ = 1)
    (hm₂ : m₂ = m₁ + 2 * k + δ) (hn₂ : n₂ = n₁ + 2 * ℓ + δ)
    (hm₁_rc : (m₁ : ℤ) = c_t + r_t + 1) (hn₂_rc : (n₂ : ℤ) = c_t - r_t)
    (hzero : ∀ m ∈ Finset.Icc m₁ m₂, ∀ n ∈ Finset.Icc n₁ n₂, (m, n) ≠ (m₁, n₂) →
      (m, n) ≠ (m₁, n₁) → (m, n) ≠ (m₂, n₁) → (m, n) ≠ (m₂, n₂) → diagHalfWall b m n = 0)
    (hA : diagHalfWall b m₁ n₂ ≠ 0) (hD : diagHalfWall b m₂ n₁ ≠ 0) :
    (δ = 0 → IsWindow (unilateralExtend b) (r_t + 1) (c_t - ℓ + 1) (k + ℓ - 1)) ∧
      (δ = 1 → False) := by
  have hr_ge : 0 ≤ r_t + 1 := by
    by_contra hlt
    exact hA (by rw [diagHalfWall_rc b hm₁_rc hn₂_rc, entry_of_lt_neg_one _ (by omega), mul_zero])
  obtain ⟨r₀_nat, hr₀_nat⟩ := Int.eq_ofNat_of_zero_le hr_ge
  have hA_ne : entry (unilateralExtend b) ((r₀_nat : ℤ) - 1) c_t ≠ 0 := fun h0 ↦ hA <| by
    rw [diagHalfWall_rc b hm₁_rc hn₂_rc, show r_t = (r₀_nat : ℤ) - 1 by omega, h0, mul_zero]
  have hD_ne : entry (unilateralExtend b) ((r₀_nat + k + ℓ + δ - 1 : ℕ) : ℤ) (c_t + k - ℓ) ≠ 0 :=
    fun h0 ↦ hD <| by
      rw [diagHalfWall_rc b (r := r_t + k + ℓ + δ) (c := c_t + k - ℓ) (by omega) (by omega),
        show r_t + k + ℓ + δ = ((r₀_nat + k + ℓ + δ - 1 : ℕ) : ℤ) by omega, h0, mul_zero]
  have hseed0 := rect_noncorner_entry_zero hzero (r' := r₀_nat) (c' := c_t) (by omega) (by omega)
  rcases topmost_zero_dichotomy b hseed0 hA_ne with hvan | htail | ⟨n_L, L, hL1, hnL_le, hc_lt, hw⟩
  · exfalso; rcases eq_or_ne r₀_nat 0 with hr0 | hr0
    · exact hD_ne (entry_eq_zero_of_unilateralExtend_vanish b (b_vanish_along_top b (c₀ := c_t)
        (by omega) (fun t ht1 ht2 ↦ hvan t ht1 (by omega)) (k - 1) fun j hj ↦
          rect_noncorner_entry_zero hzero (r' := j) (c' := c_t + (j + 1 : ℕ)) (by omega) (by omega))
        _ (by omega))
    · refine hA_ne ?_; rw [show (r₀_nat : ℤ) - 1 = ((r₀_nat - 1 : ℕ) : ℤ) by omega]
      exact entry_eq_zero_of_unilateralExtend_vanish b hvan _ (by omega)
  · exfalso; obtain ⟨n_L, hnL_le, hzero_tail, _, hleft_ne⟩ := htail
    have hnL_bd : n_L ≤ c_t - ℓ + (1 - (δ : ℤ)) := by
      by_contra hgt; let r'n := r₀_nat + (c_t - (n_L - 1)).toNat - 1
      exact hleft_ne r'n (by dsimp [r'n]; omega) (rect_noncorner_entry_zero hzero
        (r' := (r'n : ℤ)) (c' := n_L - 1) (by dsimp [r'n]; omega) (by dsimp [r'n]; omega))
    exact hD_ne (hzero_tail (r₀_nat + k + ℓ + δ - 1) (by omega) (c_t + k - ℓ) (by omega))
  · have hnL_bd : n_L ≤ c_t - ℓ + (1 - (δ : ℤ)) := by
      by_contra hgt; let j : ℕ := (c_t - (n_L - 1)).toNat; have hleft := (hw.2 j (by omega)).2.1
      rw [innerLeft_apply, show (r₀_nat : ℤ) - 1 + j = ((r₀_nat + j - 1 : ℕ) : ℤ) by omega] at hleft
      exact hleft (rect_noncorner_entry_zero hzero (r' := ((r₀_nat + j - 1 : ℕ) : ℤ))
        (c' := n_L - 1) (by omega) (by omega))
    have hR_bd : c_t + k + δ ≤ n_L + L := by
      by_contra hlt; let j : ℕ := (n_L + L - c_t).toNat
      have hright := (hw.2 (L + 1 - j) (by omega)).2.2.1
      rw [innerRight_apply, show (r₀_nat : ℤ) + L - ((L + 1 - j : ℕ) : ℤ) =
        ((r₀_nat + j - 1 : ℕ) : ℤ) by omega] at hright
      exact hright (rect_noncorner_entry_zero hzero (r' := ((r₀_nat + j - 1 : ℕ) : ℤ))
        (c' := n_L + L) (by omega) (by omega))
    rcases hδ with rfl | rfl
    · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      have hL_le : L ≤ k + ℓ - 1 := by
        by_contra hlt
        have h0 := hw.1.2.2 (k + ℓ - 1) (c_t + k - ℓ - n_L).toNat (by omega) (by omega)
        rw [show (r₀_nat : ℤ) + (k + ℓ - 1 : ℕ) = ((r₀_nat + k + ℓ - 1 : ℕ) : ℤ) by omega,
          show n_L + ((c_t + k - ℓ - n_L).toNat : ℤ) = c_t + k - ℓ by omega] at h0; exact hD_ne h0
      rwa [hr₀_nat, show c_t - ℓ + 1 = n_L by omega, show k + ℓ - 1 = L by omega]
    · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      have h0 := hw.1.2.2 (k + ℓ) (c_t + k - ℓ - n_L).toNat (by omega) (by omega)
      rw [show (r₀_nat : ℤ) + (k + ℓ : ℕ) = ((r₀_nat + k + ℓ : ℕ) : ℤ) by omega,
        show n_L + ((c_t + k - ℓ - n_L).toNat : ℤ) = c_t + k - ℓ by omega] at h0; exact hD_ne h0

private theorem diag_BC_window_aux {b : ℕ → K} {m₁ m₂ n₁ n₂ k ℓ δ : ℕ} {r₁ c₁ : ℤ}
    (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hδ : δ = 0 ∨ δ = 1)
    (hm₂ : m₂ = m₁ + 2 * k + δ) (hn₂ : n₂ = n₁ + 2 * ℓ + δ)
    (hm₁_rc : (m₁ : ℤ) = c₁ + r₁ + 1) (hn₁_rc : (n₁ : ℤ) = c₁ - r₁)
    (hzero : ∀ m ∈ Finset.Icc m₁ m₂, ∀ n ∈ Finset.Icc n₁ n₂, (m, n) ≠ (m₁, n₂) →
      (m, n) ≠ (m₁, n₁) → (m, n) ≠ (m₂, n₁) → (m, n) ≠ (m₂, n₂) → diagHalfWall b m n = 0)
    (hB : diagHalfWall b m₁ n₁ ≠ 0) (hC : diagHalfWall b m₂ n₂ ≠ 0) :
    (δ = 0 → IsWindow (unilateralExtend b) (r₁ - ℓ + 1) (c₁ + 1) (k + ℓ - 1)) ∧
      (δ = 1 → False) := by
  have hr₁_nn : 0 ≤ r₁ := by
    by_contra hlt; rcases lt_or_ge r₁ (-1) with hrlt | hrge
    · exact hB (by rw [diagHalfWall_rc b hm₁_rc hn₁_rc, entry_of_lt_neg_one _ hrlt, mul_zero])
    · have h0 := rect_noncorner_entry_zero hzero (r' := -1) (c' := c₁ + 1) (by omega) (by omega)
      simp at h0
  have hseed0 : entry (unilateralExtend b) r₁.toNat (c₁ + 1) = 0 := by
    simpa [Int.toNat_of_nonneg hr₁_nn] using
      rect_noncorner_entry_zero hzero (r' := r₁) (c' := c₁ + 1) (by omega) (by omega)
  have hB_ne : entry (unilateralExtend b) r₁.toNat c₁ ≠ 0 := fun h0 ↦ hB <| by
    rw [diagHalfWall_rc b hm₁_rc hn₁_rc, show r₁ = (r₁.toNat : ℤ) by omega, h0, mul_zero]
  have hC_ne : entry (unilateralExtend b) (r₁ + k - ℓ) (c₁ + k + ℓ + δ) ≠ 0 := fun h0 ↦ hC <| by
    rw [diagHalfWall_rc b (r := r₁ + k - ℓ) (c := c₁ + k + ℓ + δ) (by omega) (by omega),
      h0, mul_zero]
  obtain ⟨r₀, hr₀_le, hr₀_run, hr₀_pred⟩ := topmost_zero_of_entry_eq_zero _ hseed0
  rcases topmost_zero_dichotomy b (hr₀_run r₀ le_rfl hr₀_le) hr₀_pred with
    hvan | htail | ⟨n_L, L, hL1, hnL_le, hc_lt, hw⟩
  · exact absurd (entry_eq_zero_of_unilateralExtend_vanish b hvan _ (by omega)) hB_ne
  · exfalso; obtain ⟨_, _, hzero_tail, htop_ne, _⟩ := htail
    have hr₀_bd : (r₀ : ℤ) ≤ r₁ - ℓ + (1 - (δ : ℤ)) := by
      by_contra hgt; let j : ℕ := (r₁ - ((r₀ : ℤ) - 1)).toNat
      exact htop_ne (c₁ + j) (by omega) (rect_noncorner_entry_zero hzero (r' := (r₀ : ℤ) - 1)
        (c' := c₁ + j) (by omega) (by omega))
    have hC_z := hzero_tail (r₁ + k - ℓ).toNat (by omega) (c₁ + k + ℓ + δ) (by omega)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ r₁ + k - ℓ)] at hC_z; exact hC_ne hC_z
  · have hr_in : r₁.toNat < r₀ + L := by
      by_contra hge; have hbot := (hw.2 (n_L + L - (c₁ + 1)).toNat (by omega)).2.2.2
      rw [innerBottom_apply, show n_L + L - ((n_L + L - (c₁ + 1)).toNat : ℤ) = c₁ + 1 by omega]
        at hbot
      exact hbot (hr₀_run (r₀ + L) (by omega) (by omega))
    have hnL_eq : n_L = c₁ + 1 := by
      refine le_antisymm hnL_le ?_; by_contra hlt
      have hin := hw.1.2.2 (r₁.toNat - r₀) (c₁ - n_L).toNat (by omega) (by omega)
      rw [show (r₀ : ℤ) + (r₁.toNat - r₀ : ℕ) = (r₁.toNat : ℤ) by omega,
        show n_L + ((c₁ - n_L).toNat : ℤ) = c₁ by omega] at hin; exact hB_ne hin
    have htop_bd : (r₀ : ℤ) ≤ r₁ - ℓ + (1 - (δ : ℤ)) := by
      by_contra hgt; let j : ℕ := (r₁ - ((r₀ : ℤ) - 1)).toNat; have htop := (hw.2 j (by omega)).1
      rw [innerTop_apply, hnL_eq, show c₁ + 1 - 1 + j = c₁ + j by omega] at htop
      exact htop (rect_noncorner_entry_zero hzero (r' := (r₀ : ℤ) - 1)
        (c' := c₁ + j) (by omega) (by omega))
    have hbot_bd : r₁ + k + δ ≤ r₀ + L := by
      by_contra hlt; let j : ℕ := r₀ + L - r₁.toNat
      have hbot := (hw.2 (L + 1 - j) (by omega)).2.2.2
      rw [innerBottom_apply, hnL_eq,
        show c₁ + 1 + L - ((L + 1 - j : ℕ) : ℤ) = c₁ + j by omega] at hbot
      exact hbot (rect_noncorner_entry_zero hzero (r' := (r₀ : ℤ) + L)
        (c' := c₁ + j) (by omega) (by omega))
    rcases hδ with rfl | rfl
    · refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      have hC_bd : c₁ + k + ℓ ≥ c₁ + 1 + L := by
        by_contra hlt; have h0 := hw.1.2.2 (r₁.toNat + k - ℓ - r₀) (k + ℓ - 1) (by omega) (by omega)
        rw [show (r₀ : ℤ) + (r₁.toNat + k - ℓ - r₀ : ℕ) = r₁ + k - ℓ by omega,
          hnL_eq, show c₁ + 1 + (k + ℓ - 1 : ℕ) = c₁ + k + ℓ by omega] at h0
        exact hC_ne (by simpa using h0)
      rwa [show r₁ - ℓ + 1 = r₀ by omega, ← hnL_eq, show k + ℓ - 1 = L by omega]
    · refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      have h0 := hw.1.2.2 (r₁.toNat + k - ℓ - r₀) (k + ℓ) (by omega) (by omega)
      rw [show (r₀ : ℤ) + (r₁.toNat + k - ℓ - r₀ : ℕ) = r₁ + k - ℓ by omega,
        hnL_eq, show c₁ + 1 + (k + ℓ : ℕ) = c₁ + k + ℓ + 1 by omega] at h0
      exact hC_ne (by simpa using h0)

private theorem isDiagInnerFrame_diagHalfWall (b : ℕ → K) : IsDiagInnerFrame (diagHalfWall b) := by
  intro m₁ m₂ n₁ n₂ hn₁ hm₁₂ hn₁₂ hzero
  by_cases hpar_diff : ((m₂ : ℤ) - m₁) % 2 ≠ ((n₂ : ℤ) - n₁) % 2
  · rcases (by omega : (((m₁ : ℤ) - n₂) % 2 = 0 ∨ ((m₂ : ℤ) - n₁) % 2 = 0) ∧
        (((m₁ : ℤ) - n₁) % 2 = 0 ∨ ((m₂ : ℤ) - n₂) % 2 = 0)) with ⟨h1 | h1, h2 | h2⟩ <;>
      simp [diagHalfWall_of_parity b h1, diagHalfWall_of_parity b h2]
  · push Not at hpar_diff; by_cases hpar_m : ((m₂ : ℤ) - m₁) % 2 = 0
    · by_cases hpar11 : ((m₁ : ℤ) - n₁) % 2 = 0
      · rw [diagHalfWall_of_parity b (by omega), diagHalfWall_of_parity b hpar11,
          zero_mul, zero_mul]
      · obtain ⟨k, hk, hm₂⟩ : ∃ k ≥ 1, m₂ = m₁ + 2 * k := ⟨(m₂ - m₁) / 2, by omega, by omega⟩
        obtain ⟨ℓ, hℓ, hn₂⟩ : ∃ ℓ ≥ 1, n₂ = n₁ + 2 * ℓ := ⟨(n₂ - n₁) / 2, by omega, by omega⟩
        set r₁ : ℤ := ((m₁ : ℤ) - n₁ - 1) / 2; set c₁ : ℤ := ((m₁ : ℤ) + n₁ - 1) / 2
        have hm₁_rc : (m₁ : ℤ) = c₁ + r₁ + 1 := by omega
        have hn₁_rc : (n₁ : ℤ) = c₁ - r₁ := by omega
        by_cases hboth0 : (diagHalfWall b m₁ n₂ = 0 ∨ diagHalfWall b m₂ n₁ = 0) ∧
            (diagHalfWall b m₁ n₁ = 0 ∨ diagHalfWall b m₂ n₂ = 0)
        · rcases hboth0 with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1, h2]
        · have hw : IsWindow (unilateralExtend b) (r₁ - ℓ + 1) (c₁ + 1) (k + ℓ - 1) := by
            by_cases hAD : diagHalfWall b m₁ n₂ ≠ 0 ∧ diagHalfWall b m₂ n₁ ≠ 0
            · convert (diag_AD_window_aux hk hℓ (Or.inl rfl) (by omega) (by omega)
                (r_t := r₁ - ℓ) (c_t := c₁ + ℓ) (by omega) (by omega) hzero hAD.1 hAD.2).1 rfl
                using 2; ring
            · have hBC : diagHalfWall b m₁ n₁ ≠ 0 ∧ diagHalfWall b m₂ n₂ ≠ 0 := by tauto
              exact (diag_BC_window_aux hk hℓ (Or.inl rfl) (by omega) (by omega)
                hm₁_rc hn₁_rc hzero hBC.1 hBC.2).1 rfl
          have h2fc := secondFrameConstraint (unilateralExtend b) hw (k := ℓ) (by omega)
          rw [eq_div_iff (hw.2 ℓ (by omega)).1, innerBottom_apply, innerTop_apply, innerLeft_apply,
            innerRight_apply, show r₁ - ℓ + 1 + (k + ℓ - 1 : ℕ) = r₁ + k by omega,
            show c₁ + 1 + (k + ℓ - 1 : ℕ) - ℓ = c₁ + k by omega,
            show r₁ - ℓ + 1 - 1 = r₁ - ℓ by omega, show c₁ + 1 - 1 + ℓ = c₁ + ℓ by omega,
            show r₁ - ℓ + (ℓ : ℤ) = r₁ by omega, show c₁ + 1 - 1 = c₁ by omega,
            show c₁ + 1 + (k + ℓ - 1 : ℕ) = c₁ + k + ℓ by omega] at h2fc
          rw [diagHalfWall_rc b (r := r₁ - ℓ) (c := c₁ + ℓ) (by omega) (by omega),
            diagHalfWall_rc b (r := r₁ + k) (c := c₁ + k) (by omega) (by omega),
            diagHalfWall_rc b hm₁_rc hn₁_rc,
            diagHalfWall_rc b (r := r₁ + k - ℓ) (c := c₁ + k + ℓ) (by omega) (by omega)]
          have hsq : (-1 : K) ^ ((k + ℓ - 1) * ℓ) * (-1 : K) ^ ((k + ℓ - 1) * ℓ) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          set E := entry (unilateralExtend b)
          rw [show (-1 : K) ^ triExp (r₁ - ℓ) * E (r₁ - ℓ) (c₁ + ℓ) *
                ((-1 : K) ^ triExp (r₁ + k) * E (r₁ + k) (c₁ + k)) =
              (-1 : K) ^ (triExp (r₁ - ℓ) + triExp (r₁ + k)) *
                (E (r₁ + k) (c₁ + k) * E (r₁ - ℓ) (c₁ + ℓ)) by rw [pow_add]; ring,
            neg_one_pow_triExp_inner (R := K) r₁ k ℓ, h2fc, pow_add, pow_add]
          linear_combination ((-1 : K) ^ triExp r₁ * (-1 : K) ^ triExp (r₁ + k - ℓ) * E r₁ c₁ *
            E (r₁ + k - ℓ) (c₁ + k + ℓ)) * hsq
    · obtain ⟨k, hk, hm₂⟩ : ∃ k ≥ 1, m₂ = m₁ + 2 * k + 1 := ⟨(m₂ - m₁ - 1) / 2, by omega, by omega⟩
      obtain ⟨ℓ, hℓ, hn₂⟩ : ∃ ℓ ≥ 1, n₂ = n₁ + 2 * ℓ + 1 := ⟨(n₂ - n₁ - 1) / 2, by omega, by omega⟩
      by_cases hpar11 : ((m₁ : ℤ) - n₁) % 2 = 0
      · rw [diagHalfWall_of_parity b hpar11, zero_mul]
        by_contra hne
        exact (diag_AD_window_aux hk hℓ (Or.inr rfl) hm₂ hn₂
          (r_t := ((m₁ : ℤ) - n₂ - 1) / 2) (c_t := ((m₁ : ℤ) + n₂ - 1) / 2)
          (by omega) (by omega) hzero (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).2 rfl
      · rw [diagHalfWall_of_parity b (by omega), diagHalfWall_of_parity b (by omega), zero_mul]
        symm; by_contra hne
        exact (diag_BC_window_aux hk hℓ (Or.inr rfl) hm₂ hn₂
          (r₁ := ((m₁ : ℤ) - n₁ - 1) / 2) (c₁ := ((m₁ : ℤ) + n₁ - 1) / 2)
          (by omega) (by omega) hzero (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).2 rfl

private theorem isDiagOuterFrame_diagHalfWall (b : ℕ → K) : IsDiagOuterFrame (diagHalfWall b) := by
  intro m₁ m₂ n₁ n₂ hn₁ hm₁₂ hn₁₂ im₁ im₂ in₁ in₂ him₁₂ him₁₁ him₂₁ him₂₂ hzero
  have hp11 : ((im₁ : ℤ) - in₁) % 2 ≠ 0 := fun h ↦ him₁₁ (diagHalfWall_of_parity b h)
  have hp12 : ((im₁ : ℤ) - in₂) % 2 ≠ 0 := fun h ↦ him₁₂ (diagHalfWall_of_parity b h)
  have hp21 : ((im₂ : ℤ) - in₁) % 2 ≠ 0 := fun h ↦ him₂₁ (diagHalfWall_of_parity b h)
  obtain ⟨k, hk, hm₂_eq⟩ : ∃ k ≥ 1, im₂ = im₁ + 2 * k := ⟨(im₂ - im₁) / 2, by omega, by omega⟩
  obtain ⟨ℓ, hℓ, hn₂_eq⟩ : ∃ ℓ ≥ 1, in₂ = in₁ + 2 * ℓ := ⟨(in₂ - in₁) / 2, by omega, by omega⟩
  set r₁ : ℤ := ((im₁ : ℤ) - in₁ - 1) / 2; set c₁ : ℤ := ((im₁ : ℤ) + in₁ - 1) / 2
  have hm₁_rc : (im₁ : ℤ) = c₁ + r₁ + 1 := by omega
  have hn₁_rc : (in₁ : ℤ) = c₁ - r₁ := by omega
  have hw : IsWindow (unilateralExtend b) (r₁ - ℓ + 1) (c₁ + 1) (k + ℓ - 1) := by
    convert (diag_AD_window_aux hk hℓ (Or.inl rfl) (by omega) (by omega)
      (r_t := r₁ - ℓ) (c_t := c₁ + ℓ) (by omega) (by omega) hzero him₁₂ him₂₁).1 rfl using 2
    ring
  set L := k + ℓ - 1; set r₀ := r₁ - ℓ + 1; set c₀ := c₁ + 1; set E := entry (unilateralExtend b)
  let A := innerTop (unilateralExtend b) r₀ c₀; let B := innerLeft (unilateralExtend b) r₀ c₀
  let C := innerRight (unilateralExtend b) r₀ c₀ L
  let D := innerBottom (unilateralExtend b) r₀ c₀ L
  have h3clear := thirdFrameConstraint (unilateralExtend b) hw (k := ℓ) hℓ (by omega)
  have hlaw := innerFrame_geometric_and_ratio_law (unilateralExtend b) hw
  dsimp only at h3clear hlaw; obtain ⟨hA_ne, hB_ne, hC_ne, hD_ne⟩ := hw.2 ℓ (by omega)
  have hP : A 1 / A 0 = A (ℓ + 1) / A ℓ := (eq_div_iff hA_ne).mpr (hlaw.2.2.2.2.1 ℓ (by omega)).symm
  have hQ : B 1 / B 0 = B (ℓ + 1) / B ℓ :=
    (eq_div_iff hB_ne).mpr (hlaw.2.2.2.2.2.1 ℓ (by omega)).symm
  have hR : C 1 / C 0 = C (ℓ + 1) / C ℓ :=
    (eq_div_iff hC_ne).mpr (hlaw.2.2.2.2.2.2.1 ℓ (by omega)).symm
  have hS : D 1 / D 0 = D (ℓ + 1) / D ℓ :=
    (eq_div_iff hD_ne).mpr (hlaw.2.2.2.2.2.2.2.1 ℓ (by omega)).symm
  change C 1 / C 0 * outerBottom (unilateralExtend b) r₀ c₀ L ℓ / D ℓ =
    B 1 / B 0 * outerTop (unilateralExtend b) r₀ c₀ ℓ / A ℓ +
      (-1 : K) ^ ℓ * (A 1 / A 0 * outerLeft (unilateralExtend b) r₀ c₀ ℓ / B ℓ) -
      (-1 : K) ^ ℓ * (D 1 / D 0 * outerRight (unilateralExtend b) r₀ c₀ L ℓ / C ℓ) at h3clear
  change A ℓ ≠ 0 at hA_ne; change B ℓ ≠ 0 at hB_ne
  change C ℓ ≠ 0 at hC_ne; change D ℓ ≠ 0 at hD_ne
  rw [hP, hQ, hR, hS] at h3clear; field_simp at h3clear
  simp only [A, B, C, D, innerTop_apply, innerLeft_apply, innerRight_apply, innerBottom_apply,
    outerTop_apply, outerLeft_apply, outerRight_apply, outerBottom_apply] at h3clear
  rw [show r₀ - 2 = r₁ - ℓ - 1 by omega, show c₀ - 1 + ℓ = c₁ + ℓ by omega,
    show r₀ - 1 + (ℓ + 1 : ℕ) = r₁ + 1 by omega, show c₀ - 1 = c₁ by omega,
    show r₀ - 1 + ℓ = r₁ by omega, show c₀ - 2 = c₁ - 1 by omega, show r₀ - 1 = r₁ - ℓ by omega,
    show c₁ + (ℓ + 1 : ℕ) = c₁ + ℓ + 1 by omega, show r₀ + L - ℓ = r₁ + k - ℓ by omega,
    show c₀ + L = c₁ + k + ℓ by omega, show r₀ + L = r₁ + k by omega,
    show c₁ + k + ℓ - ℓ = c₁ + k by omega, show r₁ + k - (ℓ + 1 : ℕ) = r₁ + k - ℓ - 1 by omega,
    show c₁ + k + ℓ - (ℓ + 1 : ℕ) = c₁ + k - 1 by omega] at h3clear
  rw [diagHalfWall_rc b (m := m₁) (n := n₂) (r := r₁ - ℓ - 1) (c := c₁ + ℓ) (by omega) (by omega),
    diagHalfWall_rc b (m := im₁ + 1) (n := n₁) (r := r₁ + 1) (c := c₁) (by omega) (by omega),
    diagHalfWall_rc b (m := m₁) (n := n₁) (r := r₁) (c := c₁ - 1) (by omega) (by omega),
    diagHalfWall_rc b (m := im₁ + 1) (n := n₂) (r := r₁ - ℓ) (c := c₁ + ℓ + 1)
      (by omega) (by omega),
    diagHalfWall_rc b (m := im₂) (n := in₂) (r := r₁ + k - ℓ) (c := c₁ + k + ℓ)
      (by omega) (by omega),
    diagHalfWall_rc b (m := im₂) (n := in₁) (r := r₁ + k) (c := c₁ + k) (by omega) (by omega),
    diagHalfWall_rc b (m := m₂) (n := n₁) (r := r₁ + k + 1) (c := c₁ + k) (by omega) (by omega),
    diagHalfWall_rc b (m := im₂ - 1) (n := n₂) (r := r₁ + k - ℓ - 1) (c := c₁ + k + ℓ)
      (by omega) (by omega),
    diagHalfWall_rc b (m := m₂) (n := n₂) (r := r₁ + k - ℓ) (c := c₁ + k + ℓ + 1)
      (by omega) (by omega),
    diagHalfWall_rc b (m := im₂ - 1) (n := n₁) (r := r₁ + k) (c := c₁ + k - 1)
      (by omega) (by omega),
    diagHalfWall_rc b (m := im₁) (n := in₂) (r := r₁ - ℓ) (c := c₁ + ℓ) (by omega) (by omega),
    diagHalfWall_rc b hm₁_rc hn₁_rc]
  have := two_mul_triExp (r₁ - ℓ - 1); have := two_mul_triExp (r₁ + 1)
  have := two_mul_triExp (r₁ + k - ℓ); have := two_mul_triExp (r₁ + k)
  have := two_mul_triExp (r₁ + k + 1); have := two_mul_triExp (r₁ + k - ℓ - 1)
  have := two_mul_triExp (r₁ - ℓ); have := two_mul_triExp r₁
  set σ : K := (-1 : K) ^ (triExp (r₁ - ℓ - 1) + triExp (r₁ + 1) + triExp (r₁ + k - ℓ) +
    triExp (r₁ + k))
  have hs1 : (-1 : K) ^ (triExp (r₁ + k + 1) + triExp (r₁ + k - ℓ - 1) + triExp (r₁ - ℓ) +
      triExp r₁) = σ := neg_one_pow_eq_of_even_diff ⟨0, by push_cast; linarith⟩
  have hs2 : (-1 : K) ^ (triExp r₁ + triExp (r₁ - ℓ) + triExp (r₁ + k - ℓ) + triExp (r₁ + k)) =
      -((-1 : K) ^ ℓ * σ) := by
    have hp := neg_one_pow_eq_of_even_diff (R := K)
      (a := triExp r₁ + triExp (r₁ - ℓ) + triExp (r₁ + k - ℓ) + triExp (r₁ + k))
      (b := triExp (r₁ - ℓ - 1) + triExp (r₁ + 1) + triExp (r₁ + k - ℓ) + triExp (r₁ + k) +
        ℓ + 1) ⟨-(ℓ : ℤ) - 1, by push_cast; linarith⟩
    rw [hp, pow_succ, pow_add]; ring
  have hadd : ∀ a b c d : ℕ, (-1 : K) ^ a * (-1 : K) ^ b * (-1 : K) ^ c * (-1 : K) ^ d =
      (-1 : K) ^ (a + b + c + d) := fun _ _ _ _ ↦ by simp only [pow_add]
  linear_combination -σ * h3clear +
    (E (r₁ - ℓ - 1) (c₁ + ℓ) * E (r₁ + 1) c₁ * E (r₁ + k - ℓ) (c₁ + k + ℓ) * E (r₁ + k) (c₁ + k)) *
      hadd (triExp (r₁ - ℓ - 1)) (triExp (r₁ + 1)) (triExp (r₁ + k - ℓ)) (triExp (r₁ + k)) -
    (E r₁ (c₁ - 1) * E (r₁ - ℓ) (c₁ + ℓ + 1) * E (r₁ + k - ℓ) (c₁ + k + ℓ) * E (r₁ + k) (c₁ + k)) *
      (hadd (triExp r₁) (triExp (r₁ - ℓ)) (triExp (r₁ + k - ℓ)) (triExp (r₁ + k))).trans hs2 -
    (E (r₁ + k + 1) (c₁ + k) * E (r₁ + k - ℓ - 1) (c₁ + k + ℓ) * E (r₁ - ℓ) (c₁ + ℓ) * E r₁ c₁) *
      (hadd (triExp (r₁ + k + 1)) (triExp (r₁ + k - ℓ - 1)) (triExp (r₁ - ℓ))
        (triExp r₁)).trans hs1 +
    (E (r₁ + k - ℓ) (c₁ + k + ℓ + 1) * E (r₁ + k) (c₁ + k - 1) * E (r₁ - ℓ) (c₁ + ℓ) * E r₁ c₁) *
      ((hadd (triExp (r₁ + k - ℓ)) (triExp (r₁ + k)) (triExp (r₁ - ℓ)) (triExp r₁)).trans
        (by rw [show triExp (r₁ + k - ℓ) + triExp (r₁ + k) + triExp (r₁ - ℓ) + triExp r₁ =
          triExp r₁ + triExp (r₁ - ℓ) + triExp (r₁ + k - ℓ) + triExp (r₁ + k) by omega, hs2]))

/-- **Soundness of Lunnon's diagonal axioms**: for every sequence `b : ℕ → K` over a field `K`,
`diagHalfWall b` satisfies `IsDiagNumberWall`. -/
theorem isDiagNumberWall_diagHalfWall (b : ℕ → K) : IsDiagNumberWall (diagHalfWall b) :=
  ⟨isDiagParity_diagHalfWall b, isDiagEx_diagHalfWall b,
    isDiagInnerFrame_diagHalfWall b, isDiagOuterFrame_diagHalfWall b⟩

end Soundness

/-! ### 6. Uniqueness (Lunnon's characterization) and concrete `ZMod 2` witness -/

section Uniqueness

variable {K : Type*} [Field K]

private theorem eq_of_diagHalfWall_tr_zero {G : ℕ → ℕ → K} {b : ℕ → K}
    (hG : IsDiagNumberWall G) (hH : IsDiagNumberWall (diagHalfWall b))
    {m n : ℕ} (hn : 1 ≤ n) (hm_ge : n + 2 ≤ m) (hpar : ((m : ℤ) - n) % 2 ≠ 0)
    (hGH : ∀ m' n', 1 ≤ n' → m' < m ∨ (m' = m ∧ n < n') → G m' n' = diagHalfWall b m' n')
    (hne_tr : diagHalfWall b (m - 2) (n + 2) = 0) :
    G m n = diagHalfWall b m n := by
  have hlt : ∀ m' n', 1 ≤ n' → m' < m → G m' n' = diagHalfWall b m' n' :=
    fun m' n' hn' hm' ↦ hGH m' n' hn' (Or.inl hm')
  have hG_if_eq : ∀ m₁ n₂ : ℕ, m₁ + 2 ≤ m → n + 2 ≤ n₂ →
      (∀ m' ∈ Finset.Icc m₁ m, ∀ n' ∈ Finset.Icc n n₂, (m', n') ≠ (m₁, n₂) →
        (m', n') ≠ (m₁, n) → (m', n') ≠ (m, n) → (m', n') ≠ (m, n₂) →
        diagHalfWall b m' n' = 0) →
      diagHalfWall b m₁ n₂ * G m n = diagHalfWall b m₁ n * diagHalfWall b m n₂ := by
    intro m₁ n₂ hm₁₂ hn₂ hrect
    have hif := hG.2.2.1 m₁ m n n₂ hn hm₁₂ hn₂ fun m' hm' n' hn' c1 c2 c3 c4 ↦ by
      rw [Finset.mem_Icc] at hm' hn'
      rw [hGH m' n' (by omega) (hm'.2.eq_or_lt.elim
        (fun h ↦ Or.inr ⟨h, lt_of_le_of_ne hn'.1 fun e ↦ c3 (Prod.ext h e.symm)⟩) Or.inl)]
      exact hrect m' (Finset.mem_Icc.mpr hm') n' (Finset.mem_Icc.mpr hn') c1 c2 c3 c4
    rwa [hlt m₁ n₂ (by omega) (by omega), hlt m₁ n hn (by omega),
      hGH m n₂ (by omega) (Or.inr ⟨rfl, by omega⟩)] at hif
  set r : ℤ := ((m : ℤ) - n - 1) / 2; set c : ℤ := ((m : ℤ) + n - 1) / 2
  have hm_rc : (m : ℤ) = c + r + 1 := by omega
  have hn_rc : (n : ℤ) = c - r := by omega
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt'; have hr1 : r = 1 := by omega
    have h1 : diagHalfWall b (m - 2) (n + 2) = 1 := by
      rw [diagHalfWall_rc b (r := -1) (c := c) (by omega) (by omega), entry_neg_one]; simp [triExp]
    rw [h1] at hne_tr; exact one_ne_zero hne_tr
  obtain ⟨r_nat, hr_nat⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r - 2)
  have hseed_tr : entry (unilateralExtend b) r_nat c = 0 := by
    have h0' := hne_tr
    rwa [diagHalfWall_rc b (r := r - 2) (c := c) (by omega) (by omega),
      hr_nat, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))] at h0'
  obtain ⟨r₀, hr₀_le, hr₀_run, hr₀_pred⟩ := topmost_zero_of_entry_eq_zero _ hseed_tr
  rcases topmost_zero_dichotomy b (hr₀_run r₀ le_rfl hr₀_le) hr₀_pred with
    hvan | htail | ⟨n_L, L, hL1, hnL_le, hc_lt, hw⟩
  · have hH0 : diagHalfWall b m n = 0 := by
      rw [diagHalfWall_rc b hm_rc hn_rc, show r = ((r_nat + 2 : ℕ) : ℤ) by omega,
        entry_eq_zero_of_unilateralExtend_vanish b hvan _ (by omega), mul_zero]
    have hG_if := hG_if_eq (n + 1) (n + 2) (by omega) (by omega)
      fun m' hm' n' hn' hc12 _ _ hc22 ↦ by
      rw [Finset.mem_Icc] at hm' hn'
      by_cases hpar' : ((m' : ℤ) - n') % 2 = 0
      · exact diagHalfWall_of_parity b hpar'
      · by_cases hab' : n' > m' + 1
        · exact diagHalfWall_above b hab'
        · by_cases hm'eq : n' = m' + 1
          · exact False.elim (hc12 (Prod.ext (by omega) (by omega)))
          · have hc22' : ¬ (m' = m ∧ n' = n + 2) := fun h ↦ hc22 (Prod.ext h.1 h.2)
            set r' : ℤ := ((m' : ℤ) - n' - 1) / 2
            obtain ⟨r'n, hr'n⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r')
            rw [diagHalfWall_rc b (r := r') (c := ((m' : ℤ) + n' - 1) / 2) (by omega) (by omega),
              hr'n, entry_eq_zero_of_unilateralExtend_vanish b hvan _ (by omega), mul_zero]
    have hG_11 : diagHalfWall b (n + 1) n = 0 := by
      rw [diagHalfWall_firstBelow b hn]; exact hvan n (by omega) (by omega)
    rw [show n + 1 = (n + 2) - 1 by omega, diagHalfWall_superdiag b (by omega),
      show (n + 2) - 1 = n + 1 by omega, hG_11, one_mul, zero_mul] at hG_if
    exact hG_if.trans hH0.symm
  · obtain ⟨n_L, hnL_le, hzero_tail, htop_ne, _⟩ := htail; let d_diff : ℕ := (r - r₀).toNat
    have hH0 : diagHalfWall b m n = 0 := by
      rw [diagHalfWall_rc b hm_rc hn_rc, show r = ((r₀ + d_diff : ℕ) : ℤ) by omega,
        hzero_tail (r₀ + d_diff) (by omega) c hnL_le, mul_zero]
    have hG_if := hG_if_eq (m - 2) (n + 2 * d_diff) (by omega) (by omega)
      fun m' hm' n' hn' hc12 hc11 _ _ ↦ by
        rw [Finset.mem_Icc] at hm' hn'
        by_cases hpar' : ((m' : ℤ) - n') % 2 = 0
        · exact diagHalfWall_of_parity b hpar'
        · have : ¬ (m' = m - 2 ∧ n' = n + 2 * d_diff) ∧ ¬ (m' = m - 2 ∧ n' = n) :=
            ⟨fun h ↦ hc12 (Prod.ext h.1 h.2), fun h ↦ hc11 (Prod.ext h.1 h.2)⟩
          set r' : ℤ := ((m' : ℤ) - n' - 1) / 2
          obtain ⟨r'n, hr'n⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ r')
          rw [diagHalfWall_rc b (r := r') (c := ((m' : ℤ) + n' - 1) / 2) (by omega) (by omega),
            hr'n, hzero_tail r'n (by omega) (((m' : ℤ) + n' - 1) / 2) (by omega), mul_zero]
    have htr_ne : diagHalfWall b (m - 2) (n + 2 * d_diff) ≠ 0 := fun h0 ↦
      htop_ne (c + d_diff - 1) (by omega) <| by
        rwa [diagHalfWall_rc b (r := (r₀ : ℤ) - 1) (c := c + d_diff - 1) (by omega) (by omega),
          mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))] at h0
    have hbr_0 : diagHalfWall b m (n + 2 * d_diff) = 0 := by
      rw [diagHalfWall_rc b (r := r₀) (c := c + d_diff) (by omega) (by omega),
        hzero_tail r₀ le_rfl (c + d_diff) (by omega), mul_zero]
    rw [hbr_0, mul_zero] at hG_if
    exact (mul_eq_zero.mp hG_if).resolve_left htr_ne |>.trans hH0.symm
  · have hr_ub : r ≤ r₀ + L + 1 := by
      by_contra hgt; have hbot := (hw.2 (n_L + L - c).toNat (by omega)).2.2.2
      rw [innerBottom_apply, show n_L + L - ((n_L + L - c).toNat : ℤ) = c by omega] at hbot
      exact hbot (hr₀_run (r₀ + L) (by omega) (by omega))
    let i : ℕ := (c - n_L).toNat; have hiL : i < L := by omega
    rcases lt_trichotomy r (r₀ + L) with hr_in | hr_bot | hr_out
    · let d_diff : ℕ := (r - r₀).toNat; let k : ℕ := min (i + 1) d_diff; let ℓ : ℕ := d_diff + 1 - k
      have hkℓ : k + ℓ = d_diff + 1 ∧ 2 ≤ d_diff ∧ d_diff < L ∧ 1 ≤ k ∧ 1 ≤ ℓ ∧
          2 * k ≤ m ∧ k ≤ i + 1 := by dsimp [i, k, ℓ]; omega
      have hH0 : diagHalfWall b m n = 0 := by
        rw [diagHalfWall_rc b hm_rc hn_rc]; have hw0 := hw.1.2.2 d_diff i hkℓ.2.2.1 hiL
        rw [show (r₀ : ℤ) + d_diff = r by omega, show n_L + i = c by omega] at hw0
        rw [hw0, mul_zero]
      have hrect0 := diagHalfWall_eq_zero_on_Icc_of_isWindow hw (m₁ := m - 2 * k) (m₂ := m)
        (n₁ := n) (n₂ := n + 2 * ℓ) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have hG_if := hG_if_eq (m - 2 * k) (n + 2 * ℓ) (by omega) (by omega) hrect0
      have htr_ne : diagHalfWall b (m - 2 * k) (n + 2 * ℓ) ≠ 0 := fun h0 ↦ by
        rw [diagHalfWall_rc b (r := (r₀ : ℤ) - 1) (c := c + ℓ - k) (by omega) (by omega),
          mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))] at h0
        have htop := (hw.2 (i + 1 + ℓ - k) (by omega)).1
        rw [innerTop_apply, show n_L - 1 + ((i + 1 + ℓ - k : ℕ) : ℤ) = c + ℓ - k by omega] at htop
        exact htop h0
      rcases (if hki : k ≤ i then Or.inl (diagHalfWall_eq_zero_of_isWindow hw
          (by omega) (by omega) (by omega) (by omega))
        else Or.inr (diagHalfWall_eq_zero_of_isWindow hw
          (by omega) (by omega) (by omega) (by omega)) :
          diagHalfWall b (m - 2 * k) n = 0 ∨ diagHalfWall b m (n + 2 * ℓ) = 0) with h0 | h0 <;>
        · rw [h0] at hG_if; simp only [zero_mul, mul_zero] at hG_if
          exact (mul_eq_zero.mp hG_if).resolve_left htr_ne |>.trans hH0.symm
    · let k : ℕ := i + 1; let ℓ : ℕ := L - i
      have hkℓ : k = i + 1 ∧ ℓ = L - i ∧ 2 * k ≤ m := ⟨rfl, rfl, by dsimp [i, k]; omega⟩
      have hrect0 := diagHalfWall_eq_zero_on_Icc_of_isWindow hw (m₁ := m - 2 * k) (m₂ := m)
        (n₁ := n) (n₂ := n + 2 * ℓ) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have htr_ne : diagHalfWall b (m - 2 * k) (n + 2 * ℓ) ≠ 0 := fun h0 ↦ by
        rw [diagHalfWall_rc b (r := (r₀ : ℤ) - 1) (c := n_L - 1 + ℓ) (by omega) (by omega),
          mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))] at h0
        exact (hw.2 ℓ (by omega)).1 (by simpa [innerTop_apply] using h0)
      exact mul_left_cancel₀ htr_ne
        ((hG_if_eq (m - 2 * k) (n + 2 * ℓ) (by omega) (by omega) hrect0).trans
          (hH.2.2.1 (m - 2 * k) m n (n + 2 * ℓ) hn (by omega) (by omega) hrect0).symm)
    · let k : ℕ := i + 1; let ℓ : ℕ := L - i
      have hkℓ : k = i + 1 ∧ ℓ = L - i ∧ 2 * k + 2 ≤ m := ⟨rfl, rfl, by dsimp [i, k]; omega⟩
      have hrect0 := diagHalfWall_eq_zero_on_Icc_of_isWindow hw (m₁ := m - 2 * k - 1)
        (m₂ := m - 1) (n₁ := n + 1) (n₂ := n + 2 * ℓ + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have hdiag_ne : ∀ {m' n' : ℕ} {r' c' : ℤ}, (m' : ℤ) = c' + r' + 1 →
          (n' : ℤ) = c' - r' → entry (unilateralExtend b) r' c' ≠ 0 →
          diagHalfWall b m' n' ≠ 0 := fun hm' hn' he h0 ↦
        he (by rwa [diagHalfWall_rc b hm' hn', mul_eq_zero,
          or_iff_right (pow_ne_zero _ (by norm_num))] at h0)
      obtain ⟨hC12, hC11, hC22, hC21⟩ := hw.2 ℓ (by omega)
      have hne_c12 := hdiag_ne (m' := m - 2 * k - 1) (n' := n + 2 * ℓ + 1) (r' := (r₀ : ℤ) - 1)
        (c' := n_L - 1 + ℓ) (by omega) (by omega) (by simpa [innerTop_apply] using hC12)
      have hne_c11 := hdiag_ne (m' := m - 2 * k - 1) (n' := n + 1) (r' := (r₀ : ℤ) - 1 + ℓ)
        (c' := n_L - 1) (by omega) (by omega) (by simpa [innerLeft_apply] using hC11)
      have hne_c21 := hdiag_ne (m' := m - 1) (n' := n + 1) (r' := (r₀ : ℤ) + L)
        (c' := n_L + L - ℓ) (by omega) (by omega) (by simpa [innerBottom_apply] using hC21)
      have hne_c22 := hdiag_ne (m' := m - 1) (n' := n + 2 * ℓ + 1) (r' := (r₀ : ℤ) + L - ℓ)
        (c' := n_L + L) (by omega) (by omega) (by simpa [innerRight_apply] using hC22)
      have hne_cr := hdiag_ne (m' := m - 2) (n' := n + 2 * ℓ + 2)
        (r' := (r₀ : ℤ) + L - (ℓ + 1 : ℕ)) (c' := n_L + L) (by omega) (by omega)
        (by simpa [innerRight_apply] using (hw.2 (ℓ + 1) (by omega)).2.2.1)
      have hG_of := hG.2.2.2 (m - 2 * k - 2) m n (n + 2 * ℓ + 2) hn (by omega) (by omega)
      have hH_of := hH.2.2.2 (m - 2 * k - 2) m n (n + 2 * ℓ + 2) hn (by omega) (by omega)
      dsimp only at hG_of hH_of
      rw [show m - 2 * k - 2 + 1 = m - 2 * k - 1 by omega,
        show n + 2 * ℓ + 2 - 1 = n + 2 * ℓ + 1 by omega] at hG_of hH_of
      have hG_of' := hG_of
        (by rwa [hlt _ _ (by omega) (by omega)]) (by rwa [hlt _ _ (by omega) (by omega)])
        (by rwa [hlt _ _ (by omega) (by omega)]) (by rwa [hlt _ _ (by omega) (by omega)])
        fun m' hm' n' hn' c1 c2 c3 c4 ↦ by
          rw [Finset.mem_Icc] at hm' hn'; rw [hlt m' n' (by omega) (by omega)]
          exact hrect0 m' (Finset.mem_Icc.mpr hm') n' (Finset.mem_Icc.mpr hn') c1 c2 c3 c4
      have hH_of' := hH_of hne_c12 hne_c11 hne_c21 hne_c22 hrect0
      rw [hlt (m - 2 * k - 2) (n + 2 * ℓ + 2) (by omega) (by omega),
        hlt (m - 2 * k - 1 + 1) n hn (by omega), hlt (m - 2 * k - 2) n hn (by omega),
        hlt (m - 2 * k - 1 + 1) (n + 2 * ℓ + 2) (by omega) (by omega),
        hlt (m - 1) (n + 2 * ℓ + 1) (by omega) (by omega),
        hlt (m - 1) (n + 1) (by omega) (by omega),
        hGH m (n + 2 * ℓ + 2) (by omega) (Or.inr ⟨rfl, by omega⟩),
        hlt (m - 1 - 1) (n + 2 * ℓ + 2) (by omega) (by omega), hlt (m - 1 - 1) n hn (by omega),
        hlt (m - 2 * k - 1) (n + 2 * ℓ + 1) (by omega) (by omega),
        hlt (m - 2 * k - 1) (n + 1) (by omega) (by omega)] at hG_of'
      have hcoeff_ne : diagHalfWall b (m - 1 - 1) (n + 2 * ℓ + 2) *
          (diagHalfWall b (m - 2 * k - 1) (n + 2 * ℓ + 1) *
            diagHalfWall b (m - 2 * k - 1) (n + 1)) ≠ 0 :=
        mul_ne_zero (by simpa [show m - 1 - 1 = m - 2 by omega] using hne_cr)
          (mul_ne_zero hne_c12 hne_c11)
      exact mul_right_cancel₀ hcoeff_ne (by linear_combination hH_of' - hG_of')

/-- **Uniqueness of diagonal number walls (Lunnon's theorem, converse direction)**: over any field
`K`, any array `G : ℕ → ℕ → K` satisfying `IsDiagNumberWall G`, superdiagonal `1`s, and vanishing
above `m + 1 < n` coincides on `1 ≤ n` with `diagHalfWall (fun k ↦ G (k + 1) k)`. -/
theorem eq_diagHalfWall_of_isDiagNumberWall {G : ℕ → ℕ → K}
    (hG : IsDiagNumberWall G) (hsuper : ∀ n ≥ 1, G (n - 1) n = 1)
    (habove : ∀ m n : ℕ, n > m + 1 → G m n = 0) :
    ∀ m n : ℕ, 1 ≤ n → G m n = diagHalfWall (fun k ↦ G (k + 1) k) m n := by
  let b : ℕ → K := fun k ↦ G (k + 1) k
  have hH : IsDiagNumberWall (diagHalfWall b) := isDiagNumberWall_diagHalfWall b
  intro m; induction m using Nat.strong_induction_on with
  | ind m ihm =>
    have hstep : ∀ d n : ℕ, 1 ≤ n → m + 1 - n = d → G m n = diagHalfWall b m n := fun d ↦ by
      induction d using Nat.strong_induction_on with
      | ind d ihd =>
        intro n hn hd
        by_cases hab : n > m + 1
        · rw [habove m n hab, diagHalfWall_above b hab]
        · by_cases hsup : n = m + 1
          · have hG' : G m (m + 1) = 1 := by simpa using hsuper (m + 1) (by omega)
            rw [hsup]; exact hG'.trans (diagHalfWall_superdiag b (by omega : 1 ≤ m + 1)).symm
          · by_cases hpar : ((m : ℤ) - n) % 2 = 0
            · rw [hG.1 m n hn (by omega), diagHalfWall_of_parity b hpar]
            · by_cases hfirst : m = n + 1
              · subst hfirst; rw [diagHalfWall_firstBelow b hn]
              · have hm_ge : n + 2 ≤ m := by omega
                have ihn : ∀ n' > n, G m n' = diagHalfWall b m n' := fun n' hn' ↦
                  if hab' : n' > m + 1 then by rw [habove m n' hab', diagHalfWall_above b hab']
                  else ihd (m + 1 - n') (by omega) n' (by omega) rfl
                have hGH : ∀ m' n', 1 ≤ n' → m' < m ∨ (m' = m ∧ n < n') →
                    G m' n' = diagHalfWall b m' n' := fun m' n' hn' h ↦
                  h.elim (fun hm' ↦ ihm m' hm' n' hn') (fun ⟨heq, hlt⟩ ↦ heq ▸ ihn n' hlt)
                by_cases hne_tr : diagHalfWall b (m - 2) (n + 2) ≠ 0
                · have hG_ex := hG.2.1 (m - 1) (n + 1) (by omega) (by omega)
                  have hH_ex := hH.2.1 (m - 1) (n + 1) (by omega) (by omega)
                  rw [show m - 1 - 1 = m - 2 by omega, show n + 1 - 1 = n by omega,
                    show m - 1 + 1 = m by omega, show n + 1 + 1 = n + 2 by omega] at hG_ex hH_ex
                  rw [hGH (m - 1) (n + 1) (by omega) (Or.inl (by omega)),
                    hGH (m - 2) n hn (Or.inl (by omega)),
                    hGH (m - 2) (n + 2) (by omega) (Or.inl (by omega)),
                    hGH m (n + 2) (by omega) (Or.inr ⟨rfl, by omega⟩)] at hG_ex
                  exact mul_left_cancel₀ hne_tr (by linear_combination hG_ex - hH_ex)
                · exact eq_of_diagHalfWall_tr_zero hG hH hn hm_ge hpar hGH (not_ne_iff.mp hne_tr)
    exact fun n hn ↦ hstep (m + 1 - n) n hn rfl

/-- Concrete non-vacuity witness over `ZMod 2` for `diagHalfWall` and `IsDiagNumberWall`:
the alternating sequence `b k = (k : ZMod 2)` satisfies `IsDiagNumberWall`, attains both `0` and
`1` entries, has `diagHalfWall b 4 1 = 1` (`2 × 2` Hankel determinant `1`) and
`diagHalfWall b 6 1 = 0` (`3 × 3` Hankel determinant `0`). -/
private theorem diagHalfWall_alternating_witness :
    let b : ℕ → ZMod 2 := fun k ↦ (k : ZMod 2)
    IsDiagNumberWall (diagHalfWall b) ∧
      diagHalfWall b 2 1 = 1 ∧ diagHalfWall b 3 2 = 0 ∧
      diagHalfWall b 4 1 = 1 ∧ diagHalfWall b 6 1 = 0 := by
  intro b; refine ⟨isDiagNumberWall_diagHalfWall b, ?_, ?_, ?_, ?_⟩
  · rw [diagHalfWall_firstBelow b le_rfl]; decide
  · rw [diagHalfWall_firstBelow b (by omega)]; decide
  · rw [diagHalfWall_eq_hankelDet b le_rfl (by omega) ⟨1, by omega⟩, hankelDet_def,
      show (4 - 1 + 1) / 2 = 2 by omega, Matrix.det_fin_two]; decide
  · rw [diagHalfWall_eq_hankelDet b le_rfl (by omega) ⟨2, by omega⟩, hankelDet_def,
      show (6 - 1 + 1) / 2 = 3 by omega]
    refine Matrix.det_zero_of_row_eq (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide) ?_
    ext q; fin_cases q <;> decide

end Uniqueness

end PaperLib.NumberWall
