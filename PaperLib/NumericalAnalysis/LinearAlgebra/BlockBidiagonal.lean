module

public import Mathlib.Data.Matrix.Mul

/-!
# One-Level and Two-Level Block Lower-Bidiagonal Inversion

This module formalizes one-level and two-level hierarchical block lower-bidiagonal matrices over an
arbitrary unital ring `A` together with their explicit lower-triangular and factored inverses
expressed via descending matrix products `Matrix.descProd`.

## Main declarations

- `Matrix.descProd`: descending product $F_{q+d} F_{q+d-1} \cdots F_{q+1}$ of subdiagonal blocks.
- `Matrix.blockBidiag`, `Matrix.blockBidiagInv`: unit-diagonal lower-bidiagonal matrix and its
  explicit lower-triangular inverse, satisfying `Matrix.blockBidiag_mul_blockBidiagInv` and
  `Matrix.blockBidiagInv_mul_blockBidiag`.
- `Matrix.blockBidiagNeg`, `Matrix.blockBidiagPosInv`: sign-absorbed lower-bidiagonal matrix and
  its positive lower-triangular inverse, satisfying `Matrix.blockBidiagNeg_mul_blockBidiagPosInv`
  and `Matrix.blockBidiagPosInv_mul_blockBidiagNeg`.
- `Matrix.twoLevelSubdiagQ`, `Matrix.twoLevelLambdaBlock`, `Matrix.twoLevelLambda`,
  `Matrix.twoLevelPhi`, `Matrix.twoLevelBlockBidiag`, `Matrix.twoLevelBlockBidiagInv`: two-level
  block lower-bidiagonal operator and its factored inverse, satisfying
  `Matrix.twoLevelBlockBidiag_mul_inv` and `Matrix.twoLevelBlockBidiagInv_mul_self`.

## References

* Gobinda Garai, Bankim C. Mandal, *Linear and Nonlinear Parareal Methods for the Cahn-Hilliard
  Equation*, arXiv:2304.14074 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DescendingMatrixProduct

namespace Matrix

variable {A : Type*} [Ring A]

/-- For a sequence $F : \mathbb{N} \to A$ in a ring $A$, the descending product
$\Pi(F; q, d) = F_{q+d} F_{q+d-1} \cdots F_{q+1}$ of length $d \in \mathbb{N}$ starting above
index $q \in \mathbb{N}$ (equal to $1$ when $d = 0$). -/
def descProd (F : ℕ → A) : ℕ → ℕ → A
  | _, 0 => 1
  | q, d + 1 => F (q + d + 1) * descProd F q d

/-- Definitional unfolding of `Matrix.descProd` by case analysis on the product length $d$. -/
lemma descProd_def (F : ℕ → A) (q d : ℕ) :
    descProd F q d = match d with | 0 => 1 | d' + 1 => F (q + d' + 1) * descProd F q d' := by
  cases d <;> rfl

/-- The empty descending product of length $0$ above $q$ equals $1$: $\Pi(F; q, 0) = 1$. -/
@[simp, grind =]
lemma descProd_zero (F : ℕ → A) (q : ℕ) : descProd F q 0 = 1 := rfl

/-- Left-step recurrence for descending products:
$\Pi(F; q, d + 1) = F_{q+d+1}\,\Pi(F; q, d)$. -/
@[simp, grind =]
lemma descProd_succ (F : ℕ → A) (q d : ℕ) :
    descProd F q (d + 1) = F (q + d + 1) * descProd F q d := rfl

/-- Right-factor recurrence for descending products:
$\Pi(F; q, d + 1) = \Pi(F; q + 1, d)\,F_{q+1}$. -/
lemma descProd_succ_right (F : ℕ → A) (q d : ℕ) :
    descProd F q (d + 1) = descProd F (q + 1) d * F (q + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [descProd_succ F (q + 1) d, mul_assoc, ← ih, descProd_succ]
    ac_rfl

/-- Multiplicative cocycle identity splitting a descending product of length $a + b$ into a product
of length $b$ above $q + a$ times a product of length $a$ above $q$:
$\Pi(F; q, a + b) = \Pi(F; q + a, b)\,\Pi(F; q, a)$. -/
lemma descProd_add (F : ℕ → A) (q a b : ℕ) :
    descProd F q (a + b) = descProd F (q + a) b * descProd F q a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, descProd_succ, ih, descProd_succ, ← mul_assoc]
    have heq : q + (a + b) + 1 = q + a + b + 1 := by omega
    rw [heq]

/-- Sign-factorization identity for the descending product of a negated sequence:
$\Pi(-F; q, d) = (-1)^d\,\Pi(F; q, d)$. -/
lemma descProd_neg (F : ℕ → A) (q d : ℕ) :
    descProd (fun p ↦ -F p) q d = (-1 : A) ^ d * descProd F q d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [descProd_succ, ih, descProd_succ, pow_succ]
    have hcomm : ((-1 : A) ^ d) * F (q + d + 1) = F (q + d + 1) * ((-1 : A) ^ d) :=
      (Commute.neg_one_left (F (q + d + 1))).pow_left d
    calc
      -F (q + d + 1) * ((-1 : A) ^ d * descProd F q d) =
          -(F (q + d + 1) * (-1 : A) ^ d) * descProd F q d := by
        rw [neg_mul, ← mul_assoc, ← neg_mul]
      _ = -((-1 : A) ^ d * F (q + d + 1)) * descProd F q d := by rw [hcomm]
      _ = (-1 : A) ^ d * -1 * (F (q + d + 1) * descProd F q d) := by
        simp only [mul_neg, mul_one, neg_mul, mul_assoc]

/-- For the identically zero sequence in a ring $A$, every nonempty descending product vanishes:
$\Pi(0; q, d + 1) = 0$. -/
@[grind =]
lemma descProd_zero_seq (q d : ℕ) :
    descProd (0 : ℕ → A) q (d + 1) = 0 := by
  simp

/-- For the constant unit sequence in a ring $A$, every descending product equals $1$:
$\Pi(1; q, d) = 1$. -/
@[simp, grind =]
lemma descProd_one_seq (q d : ℕ) :
    descProd (fun _ : ℕ ↦ (1 : A)) q d = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [descProd, ih]

end Matrix

end DescendingMatrixProduct

section BlockBidiagonalInversion

namespace Matrix

variable {A : Type*} [Ring A]

/-- Let $A$ be a ring, $N \in \mathbb{N}$ be a finite horizon, and $F : \mathbb{N} \to A$ be a
sequence of subdiagonal elements. The unit-diagonal lower-bidiagonal $N \times N$ matrix $B(N, F)$
over $A$ has $1$ on the main diagonal ($p = q$), $F_p$ on the first subdiagonal ($p = q + 1$), and
$0$ elsewhere. -/
def blockBidiag (N : ℕ) (F : ℕ → A) : Matrix (Fin N) (Fin N) A :=
  of fun p q ↦
    if p.val = q.val then 1
    else if p.val = q.val + 1 then F p.val
    else 0

/-- Definitional unfolding of `Matrix.blockBidiag`. -/
lemma blockBidiag_def (N : ℕ) (F : ℕ → A) :
    blockBidiag N F = of fun p q ↦
      if p.val = q.val then 1 else if p.val = q.val + 1 then F p.val else 0 := rfl

/-- Let $A$ be a ring, $N \in \mathbb{N}$, and $F : \mathbb{N} \to A$. The explicit
lower-triangular inverse $B^{-1}(N, F)$ of $B(N, F)$ has $(p, q)$-entry
$(-1)^{p-q}\,\Pi(F; q, p - q)$ for $q \le p$ and $0$ for $p < q$. -/
def blockBidiagInv (N : ℕ) (F : ℕ → A) : Matrix (Fin N) (Fin N) A :=
  of fun p q ↦
    if q.val ≤ p.val then (-1 : A) ^ (p.val - q.val) * descProd F q.val (p.val - q.val)
    else 0

/-- Definitional unfolding of `Matrix.blockBidiagInv`. -/
lemma blockBidiagInv_def (N : ℕ) (F : ℕ → A) :
    blockBidiagInv N F = of fun p q ↦
      if q.val ≤ p.val then (-1 : A) ^ (p.val - q.val) * descProd F q.val (p.val - q.val)
      else 0 := rfl

/-- Let $A$ be a ring, $N \in \mathbb{N}$, and $\Lambda : \mathbb{N} \to A$. The sign-absorbed
lower-bidiagonal $N \times N$ matrix $B_-(N, \Lambda)$ over $A$ has $1$ on the main diagonal
($p = q$), $-\Lambda_p$ on the first subdiagonal ($p = q + 1$), and $0$ elsewhere. -/
def blockBidiagNeg (N : ℕ) (Λ : ℕ → A) : Matrix (Fin N) (Fin N) A :=
  of fun p q ↦
    if p.val = q.val then 1
    else if p.val = q.val + 1 then -Λ p.val
    else 0

/-- Definitional unfolding of `Matrix.blockBidiagNeg`. -/
lemma blockBidiagNeg_def (N : ℕ) (Λ : ℕ → A) :
    blockBidiagNeg N Λ = of fun p q ↦
      if p.val = q.val then 1 else if p.val = q.val + 1 then -Λ p.val else 0 := rfl

/-- Let $A$ be a ring, $N \in \mathbb{N}$, and $\Lambda : \mathbb{N} \to A$. The positive
lower-triangular inverse $B_+^{-1}(N, \Lambda)$ of $B_-(N, \Lambda)$ has $(p, q)$-entry
$\Pi(\Lambda; q, p - q)$ for $q \le p$ and $0$ for $p < q$. -/
def blockBidiagPosInv (N : ℕ) (Λ : ℕ → A) : Matrix (Fin N) (Fin N) A :=
  of fun p q ↦
    if q.val ≤ p.val then descProd Λ q.val (p.val - q.val)
    else 0

/-- Definitional unfolding of `Matrix.blockBidiagPosInv`. -/
lemma blockBidiagPosInv_def (N : ℕ) (Λ : ℕ → A) :
    blockBidiagPosInv N Λ = of fun p q ↦
      if q.val ≤ p.val then descProd Λ q.val (p.val - q.val) else 0 := rfl

/-- Every main-diagonal entry of the unit-diagonal lower-bidiagonal matrix equals $1$:
$B(N, F)_{p,p} = 1$. -/
@[simp, grind =]
lemma blockBidiag_apply_diag (N : ℕ) (F : ℕ → A) (p : Fin N) :
    blockBidiag N F p p = 1 := by
  simp [blockBidiag]

/-- Every first-subdiagonal entry ($p = q + 1$) of $B(N, F)$ equals $F_p$. -/
lemma blockBidiag_apply_subdiag (N : ℕ) (F : ℕ → A) {p q : Fin N} (h : p.val = q.val + 1) :
    blockBidiag N F p q = F p.val := by
  simp [blockBidiag, h]

/-- All other entries of $B(N, F)$ vanish. -/
@[simp, grind =]
lemma blockBidiag_apply_of_ne (N : ℕ) (F : ℕ → A) {p q : Fin N}
    (h1 : p.val ≠ q.val) (h2 : p.val ≠ q.val + 1) :
    blockBidiag N F p q = 0 := by
  simp [blockBidiag, h1, h2]

/-- Every main-diagonal entry of the sign-absorbed lower-bidiagonal matrix equals $1$:
$B_-(N, \Lambda)_{p,p} = 1$. -/
@[simp, grind =]
lemma blockBidiagNeg_apply_diag (N : ℕ) (Λ : ℕ → A) (p : Fin N) :
    blockBidiagNeg N Λ p p = 1 := by
  simp [blockBidiagNeg]

/-- Every first-subdiagonal entry ($p = q + 1$) of $B_-(N, \Lambda)$ equals $-\Lambda_p$. -/
lemma blockBidiagNeg_apply_subdiag (N : ℕ) (Λ : ℕ → A) {p q : Fin N} (h : p.val = q.val + 1) :
    blockBidiagNeg N Λ p q = -Λ p.val := by
  simp [blockBidiagNeg, h]

/-- All other entries of $B_-(N, \Lambda)$ vanish. -/
@[simp, grind =]
lemma blockBidiagNeg_apply_of_ne (N : ℕ) (Λ : ℕ → A) {p q : Fin N}
    (h1 : p.val ≠ q.val) (h2 : p.val ≠ q.val + 1) :
    blockBidiagNeg N Λ p q = 0 := by
  simp [blockBidiagNeg, h1, h2]

/-- Every main-diagonal entry of the lower-triangular inverse $B^{-1}(N, F)$ equals $1$. -/
@[simp, grind =]
lemma blockBidiagInv_apply_diag (N : ℕ) (F : ℕ → A) (p : Fin N) :
    blockBidiagInv N F p p = 1 := by
  simp [blockBidiagInv]

/-- For $q \le p$, the $(p, q)$-entry of $B^{-1}(N, F)$ equals $(-1)^{p-q}\,\Pi(F; q, p - q)$. -/
lemma blockBidiagInv_apply_of_le (N : ℕ) (F : ℕ → A) {p q : Fin N} (h : q ≤ p) :
    blockBidiagInv N F p q = (-1 : A) ^ (p.val - q.val) * descProd F q.val (p.val - q.val) := by
  simp [blockBidiagInv, h]

/-- For $p < q$, the strict upper-triangular $(p, q)$-entry of $B^{-1}(N, F)$ vanishes. -/
@[simp, grind =]
lemma blockBidiagInv_apply_of_lt (N : ℕ) (F : ℕ → A) {p q : Fin N} (h : p < q) :
    blockBidiagInv N F p q = 0 := by
  simp [blockBidiagInv, not_le.mpr h]

/-- Every main-diagonal entry of the positive lower-triangular inverse $B_+^{-1}(N, \Lambda)$
equals $1$. -/
@[simp, grind =]
lemma blockBidiagPosInv_apply_diag (N : ℕ) (Λ : ℕ → A) (p : Fin N) :
    blockBidiagPosInv N Λ p p = 1 := by
  simp [blockBidiagPosInv]

/-- For $q \le p$, the $(p, q)$-entry of $B_+^{-1}(N, \Lambda)$ equals $\Pi(\Lambda; q, p - q)$. -/
lemma blockBidiagPosInv_apply_of_le (N : ℕ) (Λ : ℕ → A) {p q : Fin N} (h : q ≤ p) :
    blockBidiagPosInv N Λ p q = descProd Λ q.val (p.val - q.val) := by
  simp [blockBidiagPosInv, h]

/-- For $p < q$, the strict upper-triangular $(p, q)$-entry of $B_+^{-1}(N, \Lambda)$ vanishes. -/
@[simp, grind =]
lemma blockBidiagPosInv_apply_of_lt (N : ℕ) (Λ : ℕ → A) {p q : Fin N} (h : p < q) :
    blockBidiagPosInv N Λ p q = 0 := by
  simp [blockBidiagPosInv, not_le.mpr h]

/-- Sign-absorption identity $B(N, F) = B_-(N, -F)$ relating the two lower-bidiagonal sign
conventions. -/
lemma blockBidiag_eq_blockBidiagNeg (N : ℕ) (F : ℕ → A) :
    blockBidiag N F = blockBidiagNeg N (fun p ↦ -F p) := by
  ext p q
  simp [blockBidiag, blockBidiagNeg]

/-- Sign-absorption identity $B^{-1}(N, F) = B_+^{-1}(N, -F)$ relating the two lower-triangular
inverse sign conventions. -/
lemma blockBidiagInv_eq_blockBidiagPosInv (N : ℕ) (F : ℕ → A) :
    blockBidiagInv N F = blockBidiagPosInv N (fun p ↦ -F p) := by
  ext p q
  simp [blockBidiagInv, blockBidiagPosInv, descProd_neg]

/-- Right inverse identity for sign-absorbed lower-bidiagonal matrices over any ring $A$:
$B_-(N, \Lambda)\,B_+^{-1}(N, \Lambda) = I_N$. -/
theorem blockBidiagNeg_mul_blockBidiagPosInv (N : ℕ) (Λ : ℕ → A) :
    blockBidiagNeg N Λ * blockBidiagPosInv N Λ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.eq_zero_or_pos p.val with hp0 | hp_pos
  · rw [Finset.sum_eq_single p]
    · simp only [blockBidiagNeg_apply_diag, one_mul]
      rcases Nat.eq_zero_or_pos q.val with hq0 | hq_pos
      · obtain rfl : p = q := Fin.ext (hp0.trans hq0.symm); simp
      · have hlt : p < q := Fin.val_fin_lt.mp (by omega)
        simp [hlt, ne_of_lt hlt]
    · intro r _ hrp
      have hne1 : p.val ≠ r.val := fun h ↦ hrp (Fin.ext h.symm)
      simp [blockBidiagNeg, hne1, show p.val ≠ r.val + 1 by omega]
    · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))
  · let p_pred : Fin N := ⟨p.val - 1, by omega⟩
    have hp_ne : p_pred ≠ p := fun h ↦ by have := congr_arg Fin.val h; dsimp [p_pred] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p_pred⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase p).erase p_pred,
        blockBidiagNeg N Λ p r * blockBidiagPosInv N Λ r q = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      have h1 : p.val ≠ r.val := fun h ↦ hr.2.1 (Fin.ext h.symm)
      have h2 : p.val ≠ r.val + 1 := fun h ↦ hr.1 (Fin.ext (by dsimp [p_pred]; omega))
      simp [blockBidiagNeg, h1, h2]
    rw [hrest, add_zero, blockBidiagNeg_apply_diag, one_mul,
      blockBidiagNeg_apply_subdiag N Λ (by dsimp [p_pred]; omega)]
    rcases lt_trichotomy p.val q.val with hlt | heq | hgt
    · have h1 : p < q := Fin.val_fin_lt.mp hlt
      simp [h1, Fin.val_fin_lt.mp (show p_pred.val < q.val by dsimp [p_pred]; omega), ne_of_lt h1]
    · obtain rfl : p = q := Fin.ext heq
      simp [Fin.val_fin_lt.mp (show p_pred.val < p.val by dsimp [p_pred]; omega)]
    · have h1 : q ≤ p := Fin.val_fin_le.mp (by omega)
      have h2 : q ≤ p_pred := Fin.val_fin_le.mp (by dsimp [p_pred]; omega)
      have hne : p ≠ q := fun h ↦ by subst h; omega
      rw [blockBidiagPosInv_apply_of_le N Λ h1, blockBidiagPosInv_apply_of_le N Λ h2]
      simp only [hne, ↓reduceIte]
      set d := p_pred.val - q.val
      have hd1 : p.val - q.val = d + 1 := by dsimp [d, p_pred]; omega
      have hd2 : q.val + d + 1 = p.val := by dsimp [d, p_pred]; omega
      rw [hd1, descProd_succ, hd2, neg_mul, add_neg_cancel]

/-- Left inverse identity for sign-absorbed lower-bidiagonal matrices over any ring $A$:
$B_+^{-1}(N, \Lambda)\,B_-(N, \Lambda) = I_N$. -/
theorem blockBidiagPosInv_mul_blockBidiagNeg (N : ℕ) (Λ : ℕ → A) :
    blockBidiagPosInv N Λ * blockBidiagNeg N Λ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hq_last : q.val + 1 < N
  · let q_succ : Fin N := ⟨q.val + 1, hq_last⟩
    have hq_ne : q_succ ≠ q := fun h ↦ by have := congr_arg Fin.val h; dsimp [q_succ] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ q_succ⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase q).erase q_succ,
        blockBidiagPosInv N Λ p r * blockBidiagNeg N Λ r q = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hr
      have h1 : r.val ≠ q.val := fun h ↦ hr.2.1 (Fin.ext h)
      have h2 : r.val ≠ q.val + 1 := fun h ↦ hr.1 (Fin.ext (by dsimp [q_succ]; omega))
      simp [blockBidiagNeg, h1, h2]
    rw [hrest, add_zero, blockBidiagNeg_apply_diag, mul_one,
      blockBidiagNeg_apply_subdiag N Λ (p := q_succ) (q := q) rfl]
    rcases lt_trichotomy p.val q.val with hlt | heq | hgt
    · have h1 : p < q := Fin.val_fin_lt.mp hlt
      simp [h1, Fin.val_fin_lt.mp (show p.val < q_succ.val by dsimp [q_succ]; omega), ne_of_lt h1]
    · obtain rfl : p = q := Fin.ext heq
      simp [Fin.val_fin_lt.mp (show p.val < q_succ.val by dsimp [q_succ]; omega)]
    · have h1 : q ≤ p := Fin.val_fin_le.mp (by omega)
      have h2 : q_succ ≤ p := Fin.val_fin_le.mp (by dsimp [q_succ]; omega)
      have hne : p ≠ q := fun h ↦ by subst h; omega
      rw [blockBidiagPosInv_apply_of_le N Λ h1, blockBidiagPosInv_apply_of_le N Λ h2]
      simp only [hne, ↓reduceIte]
      set d := p.val - q_succ.val
      have hd1 : p.val - q.val = d + 1 := by dsimp [d, q_succ]; omega
      rw [hd1, show q_succ.val = q.val + 1 from rfl, descProd_succ_right, mul_neg, add_neg_cancel]
  · rw [Finset.sum_eq_single q]
    · simp only [blockBidiagNeg_apply_diag, mul_one]
      rcases eq_or_lt_of_le (show p.val ≤ q.val by omega) with heq | hlt
      · obtain rfl : p = q := Fin.ext heq; simp
      · have hlt' : p < q := Fin.val_fin_lt.mp hlt
        simp [hlt', ne_of_lt hlt']
    · intro r _ hrq
      simp [blockBidiagNeg, show r.val ≠ q.val from fun h ↦ hrq (Fin.ext h),
        show r.val ≠ q.val + 1 by omega]
    · exact fun hq ↦ False.elim (hq (Finset.mem_univ q))

/-- Right inverse identity for unit-diagonal lower-bidiagonal matrices over any ring $A$:
$B(N, F)\,B^{-1}(N, F) = I_N$. -/
theorem blockBidiag_mul_blockBidiagInv (N : ℕ) (F : ℕ → A) :
    blockBidiag N F * blockBidiagInv N F = 1 := by
  rw [blockBidiag_eq_blockBidiagNeg, blockBidiagInv_eq_blockBidiagPosInv]
  exact blockBidiagNeg_mul_blockBidiagPosInv N (fun p ↦ -F p)

/-- Left inverse identity for unit-diagonal lower-bidiagonal matrices over any ring $A$:
$B^{-1}(N, F)\,B(N, F) = I_N$. -/
theorem blockBidiagInv_mul_blockBidiag (N : ℕ) (F : ℕ → A) :
    blockBidiagInv N F * blockBidiag N F = 1 := by
  rw [blockBidiag_eq_blockBidiagNeg, blockBidiagInv_eq_blockBidiagPosInv]
  exact blockBidiagPosInv_mul_blockBidiagNeg N (fun p ↦ -F p)

/-- At zero subdiagonal sequence $F = 0$, $B(N, 0) = I_N$. -/
@[simp, grind =]
lemma blockBidiag_zero (N : ℕ) : blockBidiag N (0 : ℕ → A) = 1 := by
  ext p q
  simp only [blockBidiag, of_apply, Pi.zero_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> rfl

/-- At zero subdiagonal sequence $\Lambda = 0$, $B_-(N, 0) = I_N$. -/
@[simp, grind =]
lemma blockBidiagNeg_zero (N : ℕ) : blockBidiagNeg N (0 : ℕ → A) = 1 := by
  ext p q
  simp only [blockBidiagNeg, of_apply, Pi.zero_apply, neg_zero, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> rfl

/-- At zero subdiagonal sequence $F = 0$, $B^{-1}(N, 0) = I_N$. -/
@[simp, grind =]
lemma blockBidiagInv_zero (N : ℕ) : blockBidiagInv N (0 : ℕ → A) = 1 := by
  ext p q
  rw [Matrix.one_apply]
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt]
  · simp
  · rw [blockBidiagInv_apply_of_le N 0 hgt.le]
    simp only [ne_of_gt hgt, ↓reduceIte]
    rw [show p.val - q.val = (p.val - q.val - 1) + 1 by omega, descProd_zero_seq, mul_zero]

/-- At zero subdiagonal sequence $\Lambda = 0$, $B_+^{-1}(N, 0) = I_N$. -/
@[simp, grind =]
lemma blockBidiagPosInv_zero (N : ℕ) : blockBidiagPosInv N (0 : ℕ → A) = 1 := by
  ext p q
  rw [Matrix.one_apply]
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · simp [hlt, ne_of_lt hlt]
  · simp
  · rw [blockBidiagPosInv_apply_of_le N 0 hgt.le]
    simp only [ne_of_gt hgt, ↓reduceIte]
    rw [show p.val - q.val = (p.val - q.val - 1) + 1 by omega, descProd_zero_seq]

end Matrix

end BlockBidiagonalInversion

section TwoLevelBlockBidiagonal

namespace Matrix

variable {A : Type*} [Ring A]

/-- For a family $K : \mathbb{N} \to \{0, \dots, n_2 - 1\} \to A$ in a ring $A$ and outer index
$i \in \mathbb{N}$, the inner diagonal block
$Q_{i,1} = \mathrm{diag}(-K_{i,0}, \dots, -K_{i,n_2-1}) \in A^{n_2 \times n_2}$. -/
def twoLevelSubdiagQ (n₂ : ℕ) (K : ℕ → Fin n₂ → A) (i : ℕ) : Matrix (Fin n₂) (Fin n₂) A :=
  diagonal (fun j : Fin n₂ ↦ -K i j)

/-- Definitional unfolding of `Matrix.twoLevelSubdiagQ`. -/
lemma twoLevelSubdiagQ_def (n₂ : ℕ) (K : ℕ → Fin n₂ → A) (i : ℕ) :
    twoLevelSubdiagQ n₂ K i = diagonal (fun j : Fin n₂ ↦ -K i j) := rfl

/-- For every inner index $j \in \{0, \dots, n_2 - 1\}$, the $j$-th diagonal entry of $Q_{i,1}$
equals $-K_{i,j}$. -/
@[simp, grind =]
lemma twoLevelSubdiagQ_apply_diag (n₂ : ℕ) (K : ℕ → Fin n₂ → A) (i : ℕ) (j : Fin n₂) :
    twoLevelSubdiagQ n₂ K i j j = -K i j := by simp [twoLevelSubdiagQ]

/-- For distinct inner indices $j \neq k$, the $(j, k)$-entry of $Q_{i,1}$ vanishes. -/
@[simp, grind =]
lemma twoLevelSubdiagQ_apply_of_ne (n₂ : ℕ) (K : ℕ → Fin n₂ → A) (i : ℕ) {j k : Fin n₂}
    (h : j ≠ k) :
    twoLevelSubdiagQ n₂ K i j k = 0 := by
  simp [twoLevelSubdiagQ, diagonal_apply_ne _ h]

/-- When $K = 0$, the inner diagonal block $Q_{i,1}$ vanishes for every $i \in \mathbb{N}$. -/
@[simp, grind =]
lemma twoLevelSubdiagQ_zero (n₂ : ℕ) (i : ℕ) :
    twoLevelSubdiagQ n₂ (0 : ℕ → Fin n₂ → A) i = 0 := by
  ext p q; simp [twoLevelSubdiagQ, diagonal_apply]

/-- For inner subdiagonal sequences $F : \mathbb{N} \to \mathbb{N} \to A$ and coupling coefficients
$K : \mathbb{N} \to \{0, \dots, n_2 - 1\} \to A$, the transformed outer subdiagonal block
$\Lambda_i = B^{-1}(n_2, F_i)\,Q_{i,1} \in A^{n_2 \times n_2}$ at outer index $i \in \mathbb{N}$. -/
def twoLevelLambdaBlock (n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) (i : ℕ) :
    Matrix (Fin n₂) (Fin n₂) A :=
  blockBidiagInv n₂ (F i) * twoLevelSubdiagQ n₂ K i

/-- Definitional unfolding of `Matrix.twoLevelLambdaBlock`. -/
lemma twoLevelLambdaBlock_def (n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) (i : ℕ) :
    twoLevelLambdaBlock n₂ F K i = blockBidiagInv n₂ (F i) * twoLevelSubdiagQ n₂ K i := rfl

/-- When the coupling family $K = 0$ vanishes, the transformed outer subdiagonal block
$\Lambda_i$ vanishes for every $i \in \mathbb{N}$. -/
@[simp, grind =]
lemma twoLevelLambdaBlock_zero_right (n₂ : ℕ) (F : ℕ → ℕ → A) (i : ℕ) :
    twoLevelLambdaBlock n₂ F (0 : ℕ → Fin n₂ → A) i = 0 := by simp [twoLevelLambdaBlock]

/-- The outer lower-triangular inverse factor $\Lambda = B_+^{-1}(n_1, (\Lambda_i)_{i \ge 0})$ in
$(A^{n_2 \times n_2})^{n_1 \times n_1}$ for a two-level block lower-bidiagonal operator. -/
def twoLevelLambda (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    Matrix (Fin n₁) (Fin n₁) (Matrix (Fin n₂) (Fin n₂) A) :=
  blockBidiagPosInv n₁ (twoLevelLambdaBlock n₂ F K)

/-- Definitional unfolding of `Matrix.twoLevelLambda`. -/
lemma twoLevelLambda_def (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelLambda n₁ n₂ F K = blockBidiagPosInv n₁ (twoLevelLambdaBlock n₂ F K) := rfl

/-- Every main-diagonal block of the lower-triangular outer factor $\Lambda$ equals the
identity matrix $I_{n_2}$. -/
@[simp, grind =]
lemma twoLevelLambda_apply_diag (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) (i : Fin n₁) :
    twoLevelLambda n₁ n₂ F K i i = 1 := by
  simp [twoLevelLambda]

/-- For $j \le i$, the $(i, j)$-block of $\Lambda$ equals the descending product of transformed
subdiagonal blocks $\Pi(\Lambda_\bullet; j, i - j)$. -/
lemma twoLevelLambda_apply_of_le (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A)
    {i j : Fin n₁} (h : j ≤ i) :
    twoLevelLambda n₁ n₂ F K i j = descProd (twoLevelLambdaBlock n₂ F K) j.val (i.val - j.val) := by
  simp [twoLevelLambda, blockBidiagPosInv_apply_of_le _ _ h]

/-- For $i < j$, the strict upper-triangular $(i, j)$-block of $\Lambda$ vanishes. -/
@[simp, grind =]
lemma twoLevelLambda_apply_of_lt (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A)
    {i j : Fin n₁} (h : i < j) :
    twoLevelLambda n₁ n₂ F K i j = 0 := by
  simp [twoLevelLambda, blockBidiagPosInv_apply_of_lt _ _ h]

/-- The outer block-diagonal inverse factor
$\Phi = \mathrm{diag}(B^{-1}(n_2, F_0), \dots, B^{-1}(n_2, F_{n_1-1}))$ in
$(A^{n_2 \times n_2})^{n_1 \times n_1}$ for a two-level block lower-bidiagonal operator. -/
def twoLevelPhi (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) :
    Matrix (Fin n₁) (Fin n₁) (Matrix (Fin n₂) (Fin n₂) A) :=
  diagonal (fun i : Fin n₁ ↦ blockBidiagInv n₂ (F i.val))

/-- Definitional unfolding of `Matrix.twoLevelPhi`. -/
lemma twoLevelPhi_def (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) :
    twoLevelPhi n₁ n₂ F = diagonal (fun i : Fin n₁ ↦ blockBidiagInv n₂ (F i.val)) := rfl

/-- For every outer index $i \in \{0, \dots, n_1 - 1\}$, the $i$-th diagonal block of $\Phi$
equals the inner lower-triangular inverse $B^{-1}(n_2, F_i)$. -/
@[simp, grind =]
lemma twoLevelPhi_apply_diag (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (i : Fin n₁) :
    twoLevelPhi n₁ n₂ F i i = blockBidiagInv n₂ (F i.val) := by simp [twoLevelPhi]

/-- For distinct outer indices $i \ne j$, the $(i, j)$-block of $\Phi$ vanishes. -/
@[simp, grind =]
lemma twoLevelPhi_apply_of_ne (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) {i j : Fin n₁} (h : i ≠ j) :
    twoLevelPhi n₁ n₂ F i j = 0 := by simp [twoLevelPhi, diagonal_apply_ne _ h]

/-- The two-level block lower-bidiagonal matrix
$L \in (A^{n_2 \times n_2})^{n_1 \times n_1}$ with diagonal blocks $L_{i,i} = B(n_2, F_i)$,
first subdiagonal blocks $L_{j+1,j} = -Q_{j+1,1} = \mathrm{diag}(K_{j+1,0}, \dots, K_{j+1,n_2-1})$,
and zero elsewhere. -/
def twoLevelBlockBidiag (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    Matrix (Fin n₁) (Fin n₁) (Matrix (Fin n₂) (Fin n₂) A) :=
  of fun i j ↦
    if i.val = j.val then blockBidiag n₂ (F i.val)
    else if i.val = j.val + 1 then -twoLevelSubdiagQ n₂ K i.val
    else 0

/-- Definitional unfolding of `Matrix.twoLevelBlockBidiag`. -/
lemma twoLevelBlockBidiag_def (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelBlockBidiag n₁ n₂ F K = of fun i j ↦
      if i.val = j.val then blockBidiag n₂ (F i.val)
      else if i.val = j.val + 1 then -twoLevelSubdiagQ n₂ K i.val
      else 0 := rfl

/-- For every outer index $i \in \{0, \dots, n_1 - 1\}$, the $i$-th diagonal block of the
two-level block lower-bidiagonal matrix $L$ equals $B(n_2, F_i)$. -/
@[simp, grind =]
lemma twoLevelBlockBidiag_apply_diag (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A)
    (i : Fin n₁) :
    twoLevelBlockBidiag n₁ n₂ F K i i = blockBidiag n₂ (F i.val) := by simp [twoLevelBlockBidiag]

/-- Every first-subdiagonal block ($i = j + 1$) of $L$ equals $-Q_{i,1}$. -/
lemma twoLevelBlockBidiag_apply_subdiag (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A)
    {i j : Fin n₁} (h : i.val = j.val + 1) :
    twoLevelBlockBidiag n₁ n₂ F K i j = -twoLevelSubdiagQ n₂ K i.val := by
  simp [twoLevelBlockBidiag, h]

/-- All other blocks of $L$ vanish. -/
@[simp, grind =]
lemma twoLevelBlockBidiag_apply_of_ne (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A)
    {i j : Fin n₁} (h1 : i.val ≠ j.val) (h2 : i.val ≠ j.val + 1) :
    twoLevelBlockBidiag n₁ n₂ F K i j = 0 := by
  simp [twoLevelBlockBidiag, h1, h2]

/-- The factored inverse $L^{-1} = \Lambda\,\Phi \in (A^{n_2 \times n_2})^{n_1 \times n_1}$ of the
two-level block lower-bidiagonal matrix $L$. -/
def twoLevelBlockBidiagInv (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    Matrix (Fin n₁) (Fin n₁) (Matrix (Fin n₂) (Fin n₂) A) :=
  twoLevelLambda n₁ n₂ F K * twoLevelPhi n₁ n₂ F

/-- Definitional unfolding of `Matrix.twoLevelBlockBidiagInv`. -/
lemma twoLevelBlockBidiagInv_def (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelBlockBidiagInv n₁ n₂ F K = twoLevelLambda n₁ n₂ F K * twoLevelPhi n₁ n₂ F := rfl

/-- Factorization of the two-level block lower-bidiagonal matrix $L$ as the block-diagonal product
$\mathrm{diag}(B(n_2, F_0), \dots, B(n_2, F_{n_1-1}))\,B_-(n_1, (\Lambda_i)_{i \ge 0})$. -/
lemma twoLevelBlockBidiag_eq_diagonal_mul (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelBlockBidiag n₁ n₂ F K =
      diagonal (fun i : Fin n₁ ↦ blockBidiag n₂ (F i.val)) *
        blockBidiagNeg n₁ (twoLevelLambdaBlock n₂ F K) := by
  ext i j p q
  rw [diagonal_mul]
  by_cases hij : i.val = j.val
  · simp [twoLevelBlockBidiag, blockBidiagNeg, hij]
  · by_cases hij1 : i.val = j.val + 1
    · have hmul : blockBidiag n₂ (F i.val) * (-twoLevelLambdaBlock n₂ F K i.val) =
          -twoLevelSubdiagQ n₂ K i.val := by
        rw [mul_neg, twoLevelLambdaBlock, ← mul_assoc, blockBidiag_mul_blockBidiagInv, one_mul]
      simp only [twoLevelBlockBidiag, blockBidiagNeg, of_apply, hij, ↓reduceIte]
      simp only [hij1, ↓reduceIte]
      rw [← hij1, hmul]
    · simp [twoLevelBlockBidiag, blockBidiagNeg, hij, hij1]

/-- Right inverse identity for two-level block lower-bidiagonal matrices over any ring $A$:
$L\,(\Lambda\,\Phi) = I_{n_1}$. -/
theorem twoLevelBlockBidiag_mul_inv (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelBlockBidiag n₁ n₂ F K * twoLevelBlockBidiagInv n₁ n₂ F K = 1 := by
  rw [twoLevelBlockBidiag_eq_diagonal_mul, twoLevelBlockBidiagInv, twoLevelLambda,
    mul_assoc (diagonal _), ← mul_assoc (blockBidiagNeg _ _),
    blockBidiagNeg_mul_blockBidiagPosInv, one_mul, twoLevelPhi, diagonal_mul_diagonal]
  ext i j p q
  by_cases hij : i = j
  · subst hij; simp [blockBidiag_mul_blockBidiagInv]
  · simp [hij]

/-- Left inverse identity for two-level block lower-bidiagonal matrices over any ring $A$:
$(\Lambda\,\Phi)\,L = I_{n_1}$. -/
theorem twoLevelBlockBidiagInv_mul_self (n₁ n₂ : ℕ) (F : ℕ → ℕ → A) (K : ℕ → Fin n₂ → A) :
    twoLevelBlockBidiagInv n₁ n₂ F K * twoLevelBlockBidiag n₁ n₂ F K = 1 := by
  have hdiag : twoLevelPhi n₁ n₂ F * diagonal (fun i : Fin n₁ ↦ blockBidiag n₂ (F i.val)) = 1 := by
    rw [twoLevelPhi, diagonal_mul_diagonal]
    ext i j p q
    by_cases hij : i = j
    · subst hij; simp [blockBidiagInv_mul_blockBidiag]
    · simp [hij]
  rw [twoLevelBlockBidiag_eq_diagonal_mul, twoLevelBlockBidiagInv, twoLevelLambda,
    mul_assoc (blockBidiagPosInv _ _), ← mul_assoc (twoLevelPhi _ _ _), hdiag, one_mul,
    blockBidiagPosInv_mul_blockBidiagNeg]

/-- When both $F = 0$ and $K = 0$, the factored two-level inverse $\Lambda\,\Phi$ equals the outer
block identity matrix $I_{n_1}$. -/
@[simp, grind =]
lemma twoLevelBlockBidiagInv_zero (n₁ n₂ : ℕ) :
    twoLevelBlockBidiagInv n₁ n₂ (0 : ℕ → ℕ → A) (0 : ℕ → Fin n₂ → A) = 1 := by
  have hfun : twoLevelLambdaBlock n₂ (0 : ℕ → ℕ → A) (0 : ℕ → Fin n₂ → A) = 0 := by ext; simp
  have hP : twoLevelPhi n₁ n₂ (0 : ℕ → ℕ → A) = 1 := by
    ext i j p q
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp [twoLevelBlockBidiagInv, twoLevelLambda, hfun, hP]

end Matrix

end TwoLevelBlockBidiagonal
