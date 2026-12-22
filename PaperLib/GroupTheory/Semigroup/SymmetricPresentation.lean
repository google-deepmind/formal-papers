module

public import PaperLib.GroupTheory.Semigroup.MonoidPresentation
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Moore's Two-Generator Presentation and Generating Rank of the Symmetric Group

This module formalizes **Moore's 1897 two-generator presentation** of the symmetric group
`(Equiv.Perm (Fin n))ᵐᵒᵖ` for `3 ≤ n` (in left-to-right composition order) and determines the
exact monoid and semigroup generating ranks of `Equiv.Perm (Fin n)` and `(Equiv.Perm (Fin n))ᵐᵒᵖ`:

1. **Moore's generators and defining relations (`Equiv.Perm.mooreEval`, `Equiv.Perm.MooreRel`)**:
   the transposition `a₀ = op (0 1)` and `n`-cycle `b₀ = op (finRotate n)` subject to
   `a^2 = 1`, `b^n = 1`, `(ba)^{n-1} = 1`, `(a b^{n-1} a b)^3 = 1`, and
   `(a b^{n-j} a b^j)^2 = 1` for `2 ≤ j ≤ n - 2`.
2. **Presentation theorem (`Equiv.Perm.isPresentation_mooreEval`, `Equiv.Perm.mooreMulEquiv`)**:
   using `TauCeti.permCoxeterSystem n`, we prove `Monoid.IsPresentation` and construct the
   canonical monoid isomorphism `PresentedMonoid (MooreRel n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ` for
   all `3 ≤ n`.
3. **Generating rank (`Equiv.Perm.monoidRank_perm_op`, `Equiv.Perm.semigroupRank_perm_op`)**:
   combining the 2-generator Moore presentation with non-commutativity for `3 ≤ n`, we prove
   `Monoid.rank (Equiv.Perm (Fin n))ᵐᵒᵖ = 2` and `Semigroup.rank (Equiv.Perm (Fin n))ᵐᵒᵖ = 2`
   (and likewise for `Equiv.Perm (Fin n)`), contrasted with the degree-2 sharpness witness
   `Equiv.Perm.monoidRank_perm_fin2`.

## Main declarations

- `Equiv.Perm.mooreEval`, `Equiv.Perm.mooreEval_def`, `Equiv.Perm.mooreEval_zero`,
  `Equiv.Perm.mooreEval_one`, `Equiv.Perm.MooreRel`.
- `Equiv.Perm.isPresentation_mooreEval`, `Equiv.Perm.mooreMulEquiv`,
  `Equiv.Perm.mooreMulEquiv_of`, `Equiv.Perm.mooreMulEquiv_mk`,
  `Equiv.Perm.mooreMulEquiv_symm_apply_of`, `Equiv.Perm.surjective_lift_mooreEval`,
  `Equiv.Perm.lift_mooreEval_eq_iff`.
- `Equiv.Perm.exists_not_commute_perm_op`, `Equiv.Perm.monoidRank_perm_op`,
  `Equiv.Perm.semigroupRank_perm_op`, `Equiv.Perm.monoidRank_perm`,
  `Equiv.Perm.semigroupRank_perm`, `Equiv.Perm.nontrivial_presentedMonoid_mooreRel`,
  `Equiv.Perm.monoidRank_perm_fin2`.

## References

* Vitor H. Fernandes, Jörg Koppitz, Tiwadee Musunthia, *Presentations for monoids of
  endomorphisms of a star graph*, arXiv:2501.00222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti TauCeti.BraidGroup

namespace Equiv.Perm

/-! ### 1. Moore's Two-Generator Evaluation and Defining Relations -/

/-- Moore's two-generator evaluation `Fin 2 → (Equiv.Perm (Fin n))ᵐᵒᵖ` for `2 ≤ n`, sending `0`
to the adjacent transposition `(0 1)` and `1` to the `n`-cycle `finRotate n` in left-to-right
multiplication order. -/
def mooreEval (n : ℕ) (hn : 2 ≤ n) : Fin 2 → (Equiv.Perm (Fin n))ᵐᵒᵖ
  | 0 => MulOpposite.op (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
  | 1 => MulOpposite.op (finRotate n)

/-- Definitional expansion of `Equiv.Perm.mooreEval`. -/
lemma mooreEval_def (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    mooreEval n hn i = match i with
      | 0 => MulOpposite.op (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
      | 1 => MulOpposite.op (finRotate n) := by
  fin_cases i <;> rfl

@[simp, grind =]
lemma mooreEval_zero (n : ℕ) (hn : 2 ≤ n) :
    mooreEval n hn 0 = MulOpposite.op (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) := rfl

@[simp, grind =]
lemma mooreEval_one (n : ℕ) (hn : 2 ≤ n) :
    mooreEval n hn 1 = MulOpposite.op (finRotate n) := rfl

/-- Moore's defining relations on `FreeMonoid (Fin 2)` (with `a = of 0`, `b = of 1`) for the
symmetric group of degree `n ≥ 3`. -/
inductive MooreRel (n : ℕ) : FreeMonoid (Fin 2) → FreeMonoid (Fin 2) → Prop
  | a_sq : MooreRel n (FreeMonoid.of 0 ^ 2) 1
  | b_pow : MooreRel n (FreeMonoid.of 1 ^ n) 1
  | ba_pow : MooreRel n ((FreeMonoid.of 1 * FreeMonoid.of 0) ^ (n - 1)) 1
  | braid_one :
      MooreRel n
        ((FreeMonoid.of 0 * FreeMonoid.of 1 ^ (n - 1) * FreeMonoid.of 0 * FreeMonoid.of 1) ^ 3) 1
  | comm_pow {j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2) :
      MooreRel n
        ((FreeMonoid.of 0 * FreeMonoid.of 1 ^ (n - j) * FreeMonoid.of 0 * FreeMonoid.of 1 ^ j) ^ 2)
        1

/-! ### 2. Soundness in `(Equiv.Perm (Fin n))ᵐᵒᵖ` -/

section Soundness

private lemma val_finRotate_pow_succ {m : ℕ} (k : ℕ) (x : Fin (m + 1)) :
    ((finRotate (m + 1) ^ k) x : ℕ) = (x.val + k) % (m + 1) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    split_ifs with h
    · have h0 : ((finRotate (m + 1) ^ k) x : ℕ) = m := congrArg Fin.val h
      rw [ih] at h0
      have hmod : (x.val + (k + 1)) % (m + 1) = 0 := by
        rw [← add_assoc, Nat.add_mod, h0, Nat.add_mod_mod, Nat.mod_self]
      exact hmod.symm
    · have hlt : ((finRotate (m + 1) ^ k) x : ℕ) < m := by
        have hle : ((finRotate (m + 1) ^ k) x : ℕ) ≤ m :=
          Nat.lt_succ_iff.mp ((finRotate (m + 1) ^ k) x).isLt
        have hne : ((finRotate (m + 1) ^ k) x : ℕ) ≠ m := fun heq ↦ h (Fin.ext heq)
        omega
      rw [ih]
      have hle : (x.val + k) % (m + 1) + 1 < m + 1 := by rw [← ih]; omega
      rw [← Nat.mod_eq_of_lt hle, Nat.mod_add_mod, add_assoc]

private lemma finRotate_pow_eq_self (n : ℕ) : finRotate n ^ n = 1 := by
  rcases n with _ | m
  · simp
  · ext x
    rw [val_finRotate_pow_succ, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    rfl

private lemma swap01_mul_finRotate_pow (n : ℕ) (hn : 2 ≤ n) :
    (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * finRotate n) ^ (n - 1) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let s₀ : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hpow : ∀ (k : ℕ) (x : Fin (m + 2)),
      (((s₀ * finRotate (m + 2)) ^ k) x : ℕ) =
        if x.val = 0 then 0 else 1 + (x.val - 1 + k) % (m + 1) := by
    intro k x
    induction k with
    | zero =>
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq, add_zero]
      split_ifs with hx
      · exact hx
      · have hlt : x.val - 1 < m + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      set y : Fin (m + 2) := ((s₀ * finRotate (m + 2)) ^ k) x
      split_ifs with hx
      · have hy0 : (y : ℕ) = 0 := by simpa only [hx, ↓reduceIte] using ih
        have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
        have hrot : finRotate (m + 2) y = ⟨1, by omega⟩ := by
          apply Fin.ext
          have hne : y ≠ Fin.last (m + 1) := by simp [Fin.ext_iff, hy0]
          simpa only [hne, ↓reduceIte, hy0] using coe_finRotate (n := m + 1) y
        rw [hrot]
        change (s₀ ⟨1, by omega⟩ : ℕ) = 0
        simp [s₀]
      · have hy : (y : ℕ) = 1 + (x.val - 1 + k) % (m + 1) := by
          simpa only [hx, ↓reduceIte] using ih
        by_cases hlast : y = Fin.last (m + 1)
        · have hrot : finRotate (m + 2) y = ⟨0, by omega⟩ := by
            apply Fin.ext
            simpa only [hlast, ↓reduceIte] using coe_finRotate (n := m + 1) y
          rw [hrot]
          have hval : 1 + (x.val - 1 + k) % (m + 1) = m + 1 := by
            rw [← hy]
            exact congrArg Fin.val hlast
          have hmod0 : (x.val - 1 + (k + 1)) % (m + 1) = 0 := by
            have heq : (x.val - 1 + k) % (m + 1) = m := by omega
            rw [← add_assoc, Nat.add_mod, heq]
            simp
          rw [hmod0, add_zero]
          change (s₀ ⟨0, by omega⟩ : ℕ) = 1
          simp [s₀]
        · have hlt : 1 + (x.val - 1 + k) % (m + 1) < m + 1 := by
            have hle : (y : ℕ) ≤ m + 1 := Nat.lt_succ_iff.mp y.isLt
            have hne : (y : ℕ) ≠ m + 1 := fun h ↦ hlast (Fin.ext h)
            omega
          have hrot : finRotate (m + 2) y = ⟨(y : ℕ) + 1, by omega⟩ := by
            apply Fin.ext
            simpa only [hlast, ↓reduceIte] using coe_finRotate (n := m + 1) y
          have hge2 : (⟨(y : ℕ) + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨0, by omega⟩ ∧
              (⟨(y : ℕ) + 1, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by
            constructor <;> simp [Fin.ext_iff, hy]
          rw [hrot, Equiv.swap_apply_of_ne_of_ne hge2.1 hge2.2]
          dsimp only
          rw [hy]
          have hmod : (x.val - 1 + (k + 1)) % (m + 1) = (x.val - 1 + k) % (m + 1) + 1 := by
            have hlt1 : (x.val - 1 + k) % (m + 1) + 1 < m + 1 := by omega
            rw [← add_assoc, ← Nat.mod_eq_of_lt hlt1, Nat.mod_add_mod]
          omega
  ext x
  rw [hpow (m + 2 - 1) x, Equiv.Perm.coe_one, id_eq]
  split_ifs with hx
  · exact hx.symm
  · have hmod : (x.val - 1 + (m + 2 - 1)) % (m + 1) = x.val - 1 := by
      rw [show m + 2 - 1 = m + 1 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : x.val - 1 < m + 1)]
    omega

private lemma conj_finRotate_swap01 {n : ℕ} (hn : 2 ≤ n) (j : Fin (n - 1)) :
    finRotate n ^ j.val * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * finRotate n ^ (n - j.val) =
      transposition j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let s₀ : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let c : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2)
  have hc0 : (c ^ (m + 2 - j.val)) (strand j) = ⟨0, by omega⟩ := by
    apply Fin.ext
    rw [val_finRotate_pow_succ, val_strand, Nat.add_sub_cancel' (by omega : j.val ≤ m + 2),
      Nat.mod_self]
  have hc1 : (c ^ (m + 2 - j.val)) (strandSucc j) = ⟨1, by omega⟩ := by
    apply Fin.ext
    rw [val_finRotate_pow_succ, val_strandSucc,
      show j.val + 1 + (m + 2 - j.val) = m + 2 + 1 by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  refine Equiv.ext fun x ↦ ?_
  change (c ^ j.val) (s₀ ((c ^ (m + 2 - j.val)) x)) = transposition j x
  by_cases hx0 : x = strand j
  · subst hx0
    rw [hc0, transposition_apply_strand]
    have hs0 : s₀ ⟨0, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
    rw [hs0]
    apply Fin.ext
    rw [val_finRotate_pow_succ, val_strandSucc]
    have hj_lt : j.val < m + 1 := j.isLt
    change (1 + j.val) % (m + 2) = j.val + 1
    rw [add_comm, Nat.mod_eq_of_lt (by omega)]
  · by_cases hx1 : x = strandSucc j
    · subst hx1
      rw [hc1, transposition_apply_strandSucc]
      have hs1 : s₀ ⟨1, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
      rw [hs1]
      apply Fin.ext
      rw [val_finRotate_pow_succ, val_strand, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    · have hne0 : (c ^ (m + 2 - j.val)) x ≠ ⟨0, by omega⟩ := fun h ↦
        hx0 ((c ^ (m + 2 - j.val)).injective (h.trans hc0.symm))
      have hne1 : (c ^ (m + 2 - j.val)) x ≠ ⟨1, by omega⟩ := fun h ↦
        hx1 ((c ^ (m + 2 - j.val)).injective (h.trans hc1.symm))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, ← Equiv.Perm.mul_apply, ← pow_add,
        Nat.add_sub_cancel' (by omega : j.val ≤ m + 2), finRotate_pow_eq_self, Equiv.Perm.one_apply,
        transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx0 hx1]

private lemma mooreRel_sound {n : ℕ} (hn : 3 ≤ n) {u v : FreeMonoid (Fin 2)}
    (h : MooreRel n u v) :
    FreeMonoid.lift (mooreEval n (by omega)) u = FreeMonoid.lift (mooreEval n (by omega)) v := by
  let a₀ : (Equiv.Perm (Fin n))ᵐᵒᵖ := mooreEval n (by omega) 0
  let b₀ : (Equiv.Perm (Fin n))ᵐᵒᵖ := mooreEval n (by omega) 1
  have hconj (j : Fin (n - 1)) :
      b₀ ^ (n - j.val) * a₀ * b₀ ^ j.val = MulOpposite.op (transposition j) := by
    simp only [a₀, b₀, mooreEval_zero, mooreEval_one, ← MulOpposite.op_pow, ← MulOpposite.op_mul]
    rw [← mul_assoc, conj_finRotate_swap01 (by omega) j]
  have h0 : a₀ = MulOpposite.op (transposition (⟨0, by omega⟩ : Fin (n - 1))) := by
    have ht := hconj ⟨0, by omega⟩
    simpa [b₀, ← MulOpposite.op_pow, finRotate_pow_eq_self] using ht
  cases h with
  | a_sq =>
    rw [map_pow, FreeMonoid.lift_eval_of, mooreEval_zero, map_one, ← MulOpposite.op_pow,
      pow_two, Equiv.swap_mul_self, MulOpposite.op_one]
  | b_pow =>
    rw [map_pow, FreeMonoid.lift_eval_of, mooreEval_one, map_one, ← MulOpposite.op_pow,
      finRotate_pow_eq_self, MulOpposite.op_one]
  | ba_pow =>
    rw [map_pow, map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of, mooreEval_one,
      mooreEval_zero, map_one, ← MulOpposite.op_mul, ← MulOpposite.op_pow,
      swap01_mul_finRotate_pow n (by omega), MulOpposite.op_one]
  | braid_one =>
    have h1 : b₀ ^ (n - 1) * a₀ * b₀ = MulOpposite.op (transposition ⟨1, by omega⟩) := by
      simpa only [pow_one] using hconj ⟨1, by omega⟩
    rw [map_pow, map_mul, map_mul, map_mul, map_pow, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of, map_one]
    change (a₀ * b₀ ^ (n - 1) * a₀ * b₀) ^ 3 = 1
    rw [mul_assoc a₀ (b₀ ^ (n - 1)), mul_assoc a₀ (b₀ ^ (n - 1) * a₀), h1, h0,
      ← MulOpposite.op_mul, ← MulOpposite.op_pow]
    refine congrArg MulOpposite.op ?_
    calc (transposition ⟨1, by omega⟩ * transposition ⟨0, by omega⟩) ^ 3
        = (transposition (n := n) ⟨1, by omega⟩ * transposition ⟨0, by omega⟩ *
            transposition ⟨1, by omega⟩) *
            (transposition ⟨0, by omega⟩ * transposition ⟨1, by omega⟩ *
            transposition ⟨0, by omega⟩) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by
          let t₀ := transposition (n := n) ⟨0, by omega⟩
          let t₁ := transposition (n := n) ⟨1, by omega⟩
          change (t₁ * t₀ * t₁) * (t₀ * t₁ * t₀) = 1
          rw [show t₁ * t₀ * t₁ = t₀ * t₁ * t₀ from transposition_braid (.inr rfl)]
          calc (t₀ * t₁ * t₀) * (t₀ * t₁ * t₀)
              = t₀ * t₁ * (t₀ * t₀) * t₁ * t₀ := by simp only [mul_assoc]
            _ = t₀ * (t₁ * t₁) * t₀ := by
                rw [transposition_mul_self, mul_one]; simp only [mul_assoc]
            _ = 1 := by rw [transposition_mul_self, mul_one, transposition_mul_self]
  | @comm_pow j hj2 hjn =>
    have hj := hconj ⟨j, by omega⟩
    rw [map_pow, map_mul, map_mul, map_mul, map_pow, map_pow, FreeMonoid.lift_eval_of,
      FreeMonoid.lift_eval_of, map_one]
    change (a₀ * b₀ ^ (n - j) * a₀ * b₀ ^ j) ^ 2 = 1
    rw [mul_assoc a₀ (b₀ ^ (n - j)), mul_assoc a₀ (b₀ ^ (n - j) * a₀), hj, h0,
      ← MulOpposite.op_mul, ← MulOpposite.op_pow]
    refine congrArg MulOpposite.op ?_
    have hcomm : transposition (n := n) ⟨j, by omega⟩ * transposition ⟨0, by omega⟩ =
        transposition ⟨0, by omega⟩ * transposition ⟨j, by omega⟩ :=
      transposition_mul_transposition_comm (.inr (by simp; omega))
    rw [pow_two, mul_assoc (transposition ⟨j, by omega⟩),
      ← mul_assoc (transposition ⟨0, by omega⟩) (transposition ⟨j, by omega⟩), ← hcomm,
      mul_assoc (transposition ⟨j, by omega⟩), transposition_mul_self, mul_one,
      transposition_mul_self]

end Soundness

/-! ### 3. Coxeter Lift and Moore's Presentation Theorem -/

section Presentation

private def aBar (n : ℕ) : PresentedMonoid (MooreRel n) := PresentedMonoid.of (MooreRel n) 0

private def bBar (n : ℕ) : PresentedMonoid (MooreRel n) := PresentedMonoid.of (MooreRel n) 1

private lemma aBar_sq (n : ℕ) : aBar n ^ 2 = 1 := PresentedMonoid.mk_eq_mk_of_rel .a_sq

private lemma aBar_mul_aBar (n : ℕ) : aBar n * aBar n = 1 := by rw [← pow_two, aBar_sq]

private lemma bBar_pow (n : ℕ) : bBar n ^ n = 1 := PresentedMonoid.mk_eq_mk_of_rel .b_pow

private lemma ba_pow_eq_one (n : ℕ) : (bBar n * aBar n) ^ (n - 1) = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel .ba_pow

private lemma braid_one_eq_one (n : ℕ) :
    (aBar n * bBar n ^ (n - 1) * aBar n * bBar n) ^ 3 = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel .braid_one

private lemma comm_pow_eq_one {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n - 2) :
    (aBar n * bBar n ^ (n - j) * aBar n * bBar n ^ j) ^ 2 = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.comm_pow hj2 hjn)

private def bUnit (n : ℕ) (hn : 1 ≤ n) : (PresentedMonoid (MooreRel n))ˣ where
  val := bBar n
  inv := bBar n ^ (n - 1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel hn, bBar_pow]
  inv_val := by rw [← pow_succ, Nat.sub_add_cancel hn, bBar_pow]

private def bZPow (n : ℕ) (hn : 1 ≤ n) (z : ℤ) : PresentedMonoid (MooreRel n) :=
  ((bUnit n hn ^ z : (PresentedMonoid (MooreRel n))ˣ) : PresentedMonoid (MooreRel n))

private lemma bZPow_add (n : ℕ) (hn : 1 ≤ n) (z₁ z₂ : ℤ) :
    bZPow n hn (z₁ + z₂) = bZPow n hn z₁ * bZPow n hn z₂ := by
  rw [bZPow, bZPow, bZPow, zpow_add, Units.val_mul]

private lemma bZPow_zero (n : ℕ) (hn : 1 ≤ n) : bZPow n hn 0 = 1 := by
  rw [bZPow, zpow_zero, Units.val_one]

private lemma bZPow_one (n : ℕ) (hn : 1 ≤ n) : bZPow n hn 1 = bBar n := by
  rw [bZPow, zpow_one]; rfl

private lemma bZPow_nat (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : bZPow n hn (k : ℤ) = bBar n ^ k := by
  rw [bZPow, zpow_natCast, Units.val_pow_eq_pow_val]; rfl

private lemma bZPow_neg_nat (n : ℕ) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    bZPow n hn (-(k : ℤ)) = bBar n ^ (n - k) := by
  have h1 : bZPow n hn (k : ℤ) * bZPow n hn (-(k : ℤ)) = 1 := by
    rw [← bZPow_add, add_neg_cancel, bZPow_zero]
  have h2 : bZPow n hn (k : ℤ) * bBar n ^ (n - k) = 1 := by
    rw [bZPow_nat, ← pow_add, Nat.add_sub_cancel' hk, bBar_pow]
  exact (bUnit n hn ^ (k : ℤ)).isUnit.mul_left_cancel (h1.trans h2.symm)

private def sNat (n k : ℕ) : PresentedMonoid (MooreRel n) :=
  bBar n ^ (n - k) * aBar n * bBar n ^ k

private def sGenP (n : ℕ) (j : Fin (n - 1)) : PresentedMonoid (MooreRel n) :=
  sNat n j.val

private lemma sNat_eq_bZPow (n : ℕ) (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) :
    sNat n k = bZPow n hn (-(k : ℤ)) * aBar n * bZPow n hn (k : ℤ) := by
  rw [sNat, bZPow_neg_nat n hn hk, bZPow_nat n hn k]

private lemma sGenP_zero (n : ℕ) (hn : 2 ≤ n) : sGenP n ⟨0, by omega⟩ = aBar n := by
  simp [sGenP, sNat, bBar_pow]

private lemma conj_pow_units {M : Type*} [Monoid M] (u : Mˣ) (x : M) (m : ℕ) :
    ((u⁻¹ : Mˣ) : M) * x ^ m * (u : M) = (((u⁻¹ : Mˣ) : M) * x * (u : M)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    calc ((u⁻¹ : Mˣ) : M) * (x ^ m * x) * (u : M)
        = (((u⁻¹ : Mˣ) : M) * x ^ m * ((u : M) * ((u⁻¹ : Mˣ) : M))) * x * (u : M) := by
          simp only [Units.mul_inv, mul_one, mul_assoc]
      _ = (((u⁻¹ : Mˣ) : M) * x ^ m * (u : M)) * (((u⁻¹ : Mˣ) : M) * x * (u : M)) := by
          simp only [mul_assoc]

private lemma swap_pow_eq_one_of_sq {M : Type*} [Monoid M] {x y : M} (hx : x * x = 1)
    {m : ℕ} (hxy : (x * y) ^ m = 1) : (y * x) ^ m = 1 := by
  let ux : Mˣ := ⟨x, x, hx, hx⟩
  have hconj : ((ux⁻¹ : Mˣ) : M) * (x * y) * (ux : M) = y * x := by
    change x * (x * y) * x = y * x
    rw [← mul_assoc x x y, hx, one_mul]
  rw [← hconj, ← conj_pow_units, hxy, mul_one]
  exact hx

private lemma sGenP_mul_sGenP (n : ℕ) (hn : 3 ≤ n) (i : Fin (n - 1)) :
    sGenP n i * sGenP n i = 1 := by
  rw [sGenP, sNat_eq_bZPow n (by omega) (by omega)]
  have hcancel : bZPow n (by omega) (i.val : ℤ) * bZPow n (by omega) (-(i.val : ℤ)) = 1 := by
    rw [← bZPow_add, add_neg_cancel, bZPow_zero]
  have houter : bZPow n (by omega) (-(i.val : ℤ)) * bZPow n (by omega) (i.val : ℤ) = 1 := by
    rw [← bZPow_add, neg_add_cancel, bZPow_zero]
  calc bZPow n (by omega) (-(i.val : ℤ)) * aBar n * bZPow n (by omega) (i.val : ℤ) *
        (bZPow n (by omega) (-(i.val : ℤ)) * aBar n * bZPow n (by omega) (i.val : ℤ))
      = bZPow n (by omega) (-(i.val : ℤ)) * aBar n *
          (bZPow n (by omega) (i.val : ℤ) * bZPow n (by omega) (-(i.val : ℤ))) *
          aBar n * bZPow n (by omega) (i.val : ℤ) := by simp only [mul_assoc]
    _ = bZPow n (by omega) (-(i.val : ℤ)) * (aBar n * aBar n) *
          bZPow n (by omega) (i.val : ℤ) := by rw [hcancel, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [aBar_mul_aBar, mul_one, houter]

private lemma sGenP_mul_pow_eq_one_of_lt {n : ℕ} (hn : 3 ≤ n) {i j : Fin (n - 1)} (hij : i < j) :
    (sGenP n i * sGenP n j) ^ CoxeterMatrix.A (n - 1) i j = 1 := by
  let d : ℕ := j.val - i.val
  have hd1 : 1 ≤ d := by simp [d]; omega
  have hd_le : d ≤ n - 2 := by simp [d]; omega
  let u : (PresentedMonoid (MooreRel n))ˣ := bUnit n (by omega) ^ (i.val : ℤ)
  have hmid : bZPow n (by omega) (i.val : ℤ) * bZPow n (by omega) (-(j.val : ℤ)) =
      bBar n ^ (n - d) := by
    rw [← bZPow_add, show (i.val : ℤ) + -(j.val : ℤ) = -(d : ℤ) by simp [d]; omega,
      bZPow_neg_nat n (by omega) (by omega)]
  have hj_split : bZPow n (by omega) (j.val : ℤ) =
      bBar n ^ d * (u : PresentedMonoid (MooreRel n)) := by
    rw [bZPow_nat, show (u : PresentedMonoid (MooreRel n)) =
        bZPow n (by omega) (i.val : ℤ) from rfl,
      bZPow_nat, ← pow_add, show d + i.val = j.val by simp [d]; omega]
  have hprod : sGenP n i * sGenP n j =
      ((u⁻¹ : _ˣ) : _) * (aBar n * bBar n ^ (n - d) * aBar n * bBar n ^ d) * (u : _) := by
    rw [sGenP, sGenP, sNat_eq_bZPow n (by omega) (by omega), sNat_eq_bZPow n (by omega) (by omega)]
    have hu_inv : ((u⁻¹ : _ˣ) : PresentedMonoid (MooreRel n)) =
        bZPow n (by omega) (-(i.val : ℤ)) := by
      rw [bZPow, ← zpow_neg]
    calc bZPow n (by omega) (-(i.val : ℤ)) * aBar n * bZPow n (by omega) (i.val : ℤ) *
          (bZPow n (by omega) (-(j.val : ℤ)) * aBar n * bZPow n (by omega) (j.val : ℤ))
        = bZPow n (by omega) (-(i.val : ℤ)) * aBar n *
            (bZPow n (by omega) (i.val : ℤ) * bZPow n (by omega) (-(j.val : ℤ))) *
            aBar n * bZPow n (by omega) (j.val : ℤ) := by simp only [mul_assoc]
      _ = ((u⁻¹ : _ˣ) : _) * (aBar n * bBar n ^ (n - d) * aBar n * bBar n ^ d) * (u : _) := by
          rw [hmid, hj_split, hu_inv]; simp only [mul_assoc]
  rw [hprod]
  by_cases hadj : (i : ℕ) + 1 = j
  · have hd_eq : d = 1 := by simp [d]; omega
    rw [coxeterMatrixA_eq_three (.inl hadj), ← conj_pow_units, hd_eq, pow_one, braid_one_eq_one,
      mul_one, Units.inv_mul]
  · have hfar : (i : ℕ) + 2 ≤ j := by omega
    have hd2 : 2 ≤ d := by simp [d]; omega
    rw [coxeterMatrixA_eq_two (.inl hfar), ← conj_pow_units, comm_pow_eq_one hd2 hd_le, mul_one,
      Units.inv_mul]

private lemma sGenP_liftable (n : ℕ) (hn : 3 ≤ n) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n - 1)) (fun i ↦ MulOpposite.op (sGenP n i)) := by
  intro i j
  rw [← MulOpposite.op_mul, ← MulOpposite.op_pow]
  refine congrArg MulOpposite.op ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact swap_pow_eq_one_of_sq (sGenP_mul_sGenP n hn i) (sGenP_mul_pow_eq_one_of_lt hn hij)
  · rw [CoxeterMatrix.diagonal, pow_one, sGenP_mul_sGenP n hn i]
  · rw [CoxeterMatrix.symmetric]
    exact sGenP_mul_pow_eq_one_of_lt hn hji

private lemma unop_list_prod_map_op {M : Type*} [Monoid M] (f : ℕ → M) (l : List ℕ) :
    MulOpposite.unop (l.map (fun k ↦ MulOpposite.op (f k))).prod =
      (l.reverse.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, MulOpposite.unop_mul, MulOpposite.unop_op, ih,
      List.reverse_cons, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

private lemma prod_reverse_range_sNat (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ((List.range k).reverse.map (sNat n)).prod =
        bZPow n (by omega) (-((k - 1 : ℕ) : ℤ)) * (aBar n * bBar n) ^ (k - 1) * aBar n
  | 0, h1, _ => absurd h1 (by omega)
  | 1, _, _ => by
    simp only [List.range_one, List.reverse_singleton, List.map_singleton, List.prod_singleton,
      Nat.sub_self, Nat.cast_zero, neg_zero, bZPow_zero, one_mul, pow_zero]
    exact sGenP_zero n (by omega)
  | k + 2, _, hk => by
    have ih := prod_reverse_range_sNat n hn (k + 1) (by omega) (by omega)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, sNat_eq_bZPow n (by omega) (by omega)]
    have hmid : bZPow n (by omega) ((k + 1 : ℕ) : ℤ) * bZPow n (by omega) (-(k : ℤ)) =
        bBar n := by
      rw [← bZPow_add, show ((k + 1 : ℕ) : ℤ) + -(k : ℤ) = (1 : ℤ) by omega, bZPow_one]
    have hstep : (aBar n * bBar n) * (aBar n * bBar n) ^ k = (aBar n * bBar n) ^ (k + 1) := by
      rw [← pow_succ']
    calc bZPow n (by omega) (-((k + 1 : ℕ) : ℤ)) * aBar n *
          bZPow n (by omega) ((k + 1 : ℕ) : ℤ) *
          (bZPow n (by omega) (-(k : ℤ)) * (aBar n * bBar n) ^ k * aBar n)
        = bZPow n (by omega) (-((k + 1 : ℕ) : ℤ)) * aBar n *
            (bZPow n (by omega) ((k + 1 : ℕ) : ℤ) * bZPow n (by omega) (-(k : ℤ))) *
            (aBar n * bBar n) ^ k * aBar n := by simp only [mul_assoc]
      _ = bZPow n (by omega) (-((k + 1 : ℕ) : ℤ)) *
            ((aBar n * bBar n) * (aBar n * bBar n) ^ k) * aBar n := by
          rw [hmid]; simp only [mul_assoc]
      _ = bZPow n (by omega) (-((k + 2 - 1 : ℕ) : ℤ)) *
            (aBar n * bBar n) ^ (k + 2 - 1) * aBar n := by
          rw [hstep, show k + 2 - 1 = k + 1 by omega]

private lemma mul_pow_eq_mul_swap_mul {M : Type*} [Monoid M] (a b : M) :
    ∀ k : ℕ, (b * a) ^ (k + 1) = b * (a * b) ^ k * a
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mul_pow_eq_mul_swap_mul a b k, pow_succ]
    simp only [mul_assoc]

private lemma map_finRange_eq_map_range {α : Type*} (m : ℕ) (f : ℕ → α) (g : Fin m → α)
    (h : ∀ i : Fin m, g i = f i.val) : (List.finRange m).map g = (List.range m).map f := by
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
  exact h ⟨i, by simp only [List.length_map, List.length_finRange] at hi1; exact hi1⟩

private lemma prod_reverse_finRange_sGenP (n : ℕ) (hn : 3 ≤ n) :
    (((List.finRange (n - 1)).reverse).map (sGenP n)).prod = bBar n := by
  have hmap : (((List.finRange (n - 1)).reverse).map (sGenP n)) =
      (List.range (n - 1)).reverse.map (sNat n) := by
    rw [List.map_reverse, List.map_reverse]
    exact congrArg List.reverse (map_finRange_eq_map_range (n - 1) (sNat n) (sGenP n) fun _ ↦ rfl)
  rw [hmap, prod_reverse_range_sNat n hn (n - 1) (by omega) le_rfl]
  have hba : bBar n * ((aBar n * bBar n) ^ (n - 2) * aBar n) = 1 := by
    rw [← mul_assoc, ← mul_pow_eq_mul_swap_mul, show n - 2 + 1 = n - 1 by omega, ba_pow_eq_one]
  have hinv : (aBar n * bBar n) ^ (n - 2) * aBar n = bZPow n (by omega) (-1) := by
    have h1 : (bUnit n (by omega) : PresentedMonoid (MooreRel n)) *
        bZPow n (by omega) (-1) = 1 := by
      rw [bZPow, zpow_neg_one, Units.mul_inv]
    exact (bUnit n (by omega)).isUnit.mul_left_cancel (hba.trans h1.symm)
  rw [show n - 1 - 1 = n - 2 by omega, mul_assoc, hinv, ← bZPow_add,
    show -((n - 2 : ℕ) : ℤ) + -1 = -((n - 1 : ℕ) : ℤ) by omega,
    bZPow_neg_nat n (by omega) (by omega), show n - (n - 1) = 1 by omega, pow_one]

/-- Moore's presentation theorem: for `3 ≤ n`, `(mooreEval n _, MooreRel n)` is a monoid
presentation of `(Equiv.Perm (Fin n))ᵐᵒᵖ`. -/
theorem isPresentation_mooreEval {n : ℕ} (hn : 3 ≤ n) :
    Monoid.IsPresentation (mooreEval n (by omega)) (MooreRel n) := by
  let φ : PresentedMonoid (MooreRel n) →* (Equiv.Perm (Fin n))ᵐᵒᵖ :=
    PresentedMonoid.lift (mooreEval n (by omega)) (fun _ _ h ↦ mooreRel_sound hn h)
  let coxLift : Equiv.Perm (Fin n) →* (PresentedMonoid (MooreRel n))ᵐᵒᵖ :=
    (permCoxeterSystem n).lift ⟨fun i ↦ MulOpposite.op (sGenP n i), sGenP_liftable n hn⟩
  let ψ : (Equiv.Perm (Fin n))ᵐᵒᵖ →* PresentedMonoid (MooreRel n) :=
    { toFun := fun x ↦ MulOpposite.unop (coxLift x.unop)
      map_one' := by simp only [MulOpposite.unop_one, map_one]
      map_mul' := fun x y ↦ by
        simp only [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul] }
  have hψ_trans (j : Fin (n - 1)) : ψ (MulOpposite.op (transposition j)) = sGenP n j := by
    change MulOpposite.unop (coxLift (transposition j)) = sGenP n j
    rw [← permCoxeterSystem_simple, CoxeterSystem.lift_apply_simple, MulOpposite.unop_op]
  have hφ_sGenP (j : Fin (n - 1)) : φ (sGenP n j) = MulOpposite.op (transposition j) := by
    change φ (bBar n ^ (n - j.val) * aBar n * bBar n ^ j.val) = _
    simp only [map_mul, map_pow, φ, aBar, bBar, PresentedMonoid.lift_of, mooreEval_zero,
      mooreEval_one, ← MulOpposite.op_pow, ← MulOpposite.op_mul]
    rw [← mul_assoc]
    exact congrArg MulOpposite.op (conj_finRotate_swap01 (by omega) j)
  have hφψ_word : ∀ ω : List (Fin (n - 1)),
      φ (ψ (MulOpposite.op ((ω.map transposition).prod))) =
        MulOpposite.op ((ω.map transposition).prod) := fun ω ↦ by
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [List.map_cons, List.prod_cons, MulOpposite.op_mul, map_mul, map_mul, ih,
        hψ_trans, hφ_sGenP]
  have hφψ : φ.comp ψ = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    induction x using MulOpposite.rec' with | h σ =>
    obtain ⟨ω, rfl⟩ := (permCoxeterSystem n).wordProd_surjective σ
    rw [permCoxeterSystem_wordProd, MonoidHom.comp_apply, MonoidHom.id_apply]
    exact hφψ_word ω
  have hψφ : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedMonoid.ext
    intro i
    fin_cases i
    · have h0 : mooreEval n (by omega) 0 =
          MulOpposite.op (transposition (⟨0, by omega⟩ : Fin (n - 1))) := by
        apply MulOpposite.unop_injective
        rw [mooreEval_zero, MulOpposite.unop_op, MulOpposite.unop_op, transposition_eq_swap]
        have hs0 : strand (⟨0, by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
        have hs1 : strandSucc (⟨0, by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ := Fin.ext (by simp)
        rw [hs0, hs1]
      rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      change ψ (mooreEval n (by omega) 0) = aBar n
      rw [h0, hψ_trans, sGenP_zero n (by omega)]
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      change ψ (MulOpposite.op (finRotate n)) = bBar n
      rw [← permCoxeterSystem_wordProd_finRange, permCoxeterSystem_wordProd]
      change MulOpposite.unop (coxLift ((List.finRange (n - 1)).map transposition).prod) = bBar n
      rw [map_list_prod, List.map_map]
      have hlist : (List.map (coxLift ∘ transposition) (List.finRange (n - 1))).prod =
          ((List.range (n - 1)).map (fun k ↦ MulOpposite.op
            (if hk : k < n - 1 then sGenP n ⟨k, hk⟩ else 1))).prod := by
        congr 1
        refine map_finRange_eq_map_range (n - 1) _ _ fun j ↦ ?_
        simp only [Function.comp_apply, j.isLt, ↓reduceDIte, Fin.eta]
        rw [← permCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
      rw [hlist, unop_list_prod_map_op (fun k ↦ if hk : k < n - 1 then sGenP n ⟨k, hk⟩ else 1)]
      have hfin : ((List.range (n - 1)).reverse.map
            (fun k ↦ if hk : k < n - 1 then sGenP n ⟨k, hk⟩ else 1)) =
          (List.finRange (n - 1)).reverse.map (sGenP n) := by
        rw [List.map_reverse, List.map_reverse]
        exact congrArg List.reverse (map_finRange_eq_map_range (n - 1) _ (sGenP n) fun j ↦ by
          simp only [j.isLt, ↓reduceDIte, Fin.eta]).symm
      rw [hfin, prod_reverse_finRange_sGenP n hn]
  exact Monoid.isPresentation_of_mulEquiv_of (MonoidHom.toMulEquiv φ ψ hψφ hφψ) fun i ↦ rfl

/-- Canonical monoid isomorphism `PresentedMonoid (MooreRel n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ` for
`3 ≤ n`. -/
noncomputable def mooreMulEquiv (n : ℕ) (hn : 3 ≤ n) :
    PresentedMonoid (MooreRel n) ≃* (Equiv.Perm (Fin n))ᵐᵒᵖ :=
  (isPresentation_mooreEval hn).mulEquiv

@[simp, grind =]
lemma mooreMulEquiv_of (n : ℕ) (hn : 3 ≤ n) (i : Fin 2) :
    mooreMulEquiv n hn (PresentedMonoid.of (MooreRel n) i) = mooreEval n (by omega) i := rfl

@[simp, grind =]
lemma mooreMulEquiv_mk (n : ℕ) (hn : 3 ≤ n) (w : FreeMonoid (Fin 2)) :
    mooreMulEquiv n hn (PresentedMonoid.mk (MooreRel n) w) =
      FreeMonoid.lift (mooreEval n (by omega)) w := rfl

@[simp]
lemma mooreMulEquiv_symm_apply_of (n : ℕ) (hn : 3 ≤ n) (i : Fin 2) :
    (mooreMulEquiv n hn).symm (mooreEval n (by omega) i) = PresentedMonoid.of (MooreRel n) i :=
  (isPresentation_mooreEval hn).mulEquiv_symm_apply_of i

/-- Surjectivity of word evaluation for Moore's generators of `(Equiv.Perm (Fin n))ᵐᵒᵖ` (`3 ≤ n`).
-/
theorem surjective_lift_mooreEval {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (FreeMonoid.lift (mooreEval n (by omega))) :=
  (isPresentation_mooreEval hn).surjective_lift

/-- Congruence-kernel characterization of Moore's presentation for `3 ≤ n`. -/
theorem lift_mooreEval_eq_iff {n : ℕ} (hn : 3 ≤ n) (u v : FreeMonoid (Fin 2)) :
    FreeMonoid.lift (mooreEval n (by omega)) u = FreeMonoid.lift (mooreEval n (by omega)) v ↔
      conGen (MooreRel n) u v :=
  (isPresentation_mooreEval hn).lift_eq_iff

end Presentation

/-! ### 4. Generating Rank of the Symmetric Group and Witnesses -/

section RankAndWitnesses

local instance instFiniteMulOpposite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  Finite.of_equiv α MulOpposite.opEquiv

/-- For `3 ≤ n`, `(Equiv.Perm (Fin n))ᵐᵒᵖ` is non-commutative. -/
theorem exists_not_commute_perm_op {n : ℕ} (hn : 3 ≤ n) :
    ∃ x y : (Equiv.Perm (Fin n))ᵐᵒᵖ, x * y ≠ y * x := by
  let x : (Equiv.Perm (Fin n))ᵐᵒᵖ := MulOpposite.op (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
  let y : (Equiv.Perm (Fin n))ᵐᵒᵖ := MulOpposite.op (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)
  refine ⟨x, y, fun h ↦ ?_⟩
  have h0 := congrArg (fun z : (Equiv.Perm (Fin n))ᵐᵒᵖ ↦ z.unop ⟨0, by omega⟩) h
  change Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩
      (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨0, by omega⟩) =
    Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      (Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ ⟨0, by omega⟩) at h0
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at h0
  have h02 : Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  rw [h02, Equiv.swap_apply_left] at h0
  have h21 : (2 : ℕ) = 1 := congrArg Fin.val h0
  omega

/-- For `3 ≤ n`, the monoid generating rank of `(Equiv.Perm (Fin n))ᵐᵒᵖ` is `2`. -/
theorem monoidRank_perm_op {n : ℕ} (hn : 3 ≤ n) :
    Monoid.rank (Equiv.Perm (Fin n))ᵐᵒᵖ = 2 := by
  have hle : Monoid.rank (Equiv.Perm (Fin n))ᵐᵒᵖ ≤ 2 := by
    have hcl := (isPresentation_mooreEval hn).closure_range_eq_top
    simpa only [Fintype.card_fin] using Monoid.rank_le_card_of_closure_range hcl
  obtain ⟨x, y, hxy⟩ := exists_not_commute_perm_op hn
  exact le_antisymm hle (Monoid.two_le_rank_of_not_commute hxy)

/-- For `3 ≤ n`, the semigroup generating rank of `(Equiv.Perm (Fin n))ᵐᵒᵖ` is `2`. -/
theorem semigroupRank_perm_op {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Semigroup.rank (Equiv.Perm (Fin n))ᵐᵒᵖ = 2 := by
  have h1 : (1 : (Equiv.Perm (Fin n))ᵐᵒᵖ) ∈
      Subsemigroup.closure (Set.range (mooreEval n (by omega))) := by
    have ha : mooreEval n (by omega) 0 ∈
        Subsemigroup.closure (Set.range (mooreEval n (by omega))) :=
      Subsemigroup.subset_closure ⟨0, rfl⟩
    have ha2 : mooreEval n (by omega) 0 * mooreEval n (by omega) 0 = 1 := by
      simp [← MulOpposite.op_mul]
    exact ha2 ▸ Subsemigroup.mul_mem _ ha ha
  have hcl : Subsemigroup.closure (Set.range (mooreEval n (by omega))) = ⊤ :=
    Semigroup.subsemigroupClosure_eq_top_of_one_mem
      (isPresentation_mooreEval hn).closure_range_eq_top h1
  have hle : PaperLib.Semigroup.rank (Equiv.Perm (Fin n))ᵐᵒᵖ ≤ 2 := by
    simpa only [Fintype.card_fin] using Semigroup.rank_le_card_of_closure_range hcl
  have hge : 2 ≤ PaperLib.Semigroup.rank (Equiv.Perm (Fin n))ᵐᵒᵖ :=
    (monoidRank_perm_op hn).symm.le.trans (Monoid.rank_le_semigroupRank _)
  exact le_antisymm hle hge

private def permOpMulEquivPerm (n : ℕ) : (Equiv.Perm (Fin n))ᵐᵒᵖ ≃* Equiv.Perm (Fin n) where
  toFun x := x.unop⁻¹
  invFun σ := MulOpposite.op σ⁻¹
  left_inv x := by simp
  right_inv σ := by simp
  map_mul' x y := by simp [mul_inv_rev]

/-- For `3 ≤ n`, the monoid generating rank of `Equiv.Perm (Fin n)` is `2`. -/
theorem monoidRank_perm {n : ℕ} (hn : 3 ≤ n) : Monoid.rank (Equiv.Perm (Fin n)) = 2 :=
  (Monoid.rank_congr (permOpMulEquivPerm n)).symm.trans (monoidRank_perm_op hn)

/-- For `3 ≤ n`, the semigroup generating rank of `Equiv.Perm (Fin n)` is `2`. -/
theorem semigroupRank_perm {n : ℕ} (hn : 3 ≤ n) :
    PaperLib.Semigroup.rank (Equiv.Perm (Fin n)) = 2 :=
  (PaperLib.Semigroup.rank_congr (permOpMulEquivPerm n)).symm.trans (semigroupRank_perm_op hn)

/-- For `3 ≤ n`, `PresentedMonoid (MooreRel n)` is nontrivial (and non-commutative). -/
theorem nontrivial_presentedMonoid_mooreRel {n : ℕ} (hn : 3 ≤ n) :
    Nontrivial (PresentedMonoid (MooreRel n)) := by
  obtain ⟨x, y, hxy⟩ := exists_not_commute_perm_op hn
  exact ⟨⟨(mooreMulEquiv n hn).symm x, (mooreMulEquiv n hn).symm y,
    fun h ↦ hxy (by rw [← (mooreMulEquiv n hn).apply_symm_apply x,
      ← (mooreMulEquiv n hn).apply_symm_apply y, h])⟩⟩

/-- Sharpness witness for `n = 2 < 3`: `Monoid.rank (Equiv.Perm (Fin 2))ᵐᵒᵖ = 1` (cyclic of order
2), strictly smaller than the rank `2` of `Equiv.Perm (Fin n)` for `3 ≤ n`. -/
theorem monoidRank_perm_fin2 : Monoid.rank (Equiv.Perm (Fin 2))ᵐᵒᵖ = 1 := by
  let a : (Equiv.Perm (Fin 2))ᵐᵒᵖ := MulOpposite.op (Equiv.swap 0 1)
  have hcl : Submonoid.closure ({a} : Set (Equiv.Perm (Fin 2))ᵐᵒᵖ) = ⊤ := by
    rw [Submonoid.eq_top_iff']
    intro x
    by_cases hx : x.unop 0 = 0
    · have h1 : x = 1 := MulOpposite.unop_injective (Equiv.ext fun i ↦ by
        fin_cases i
        · exact hx
        · have h01 : x.unop 1 ≠ x.unop 0 := x.unop.injective.ne (by decide)
          have hlt : (x.unop 1 : ℕ) < 2 := (x.unop 1).isLt
          rw [hx] at h01
          have h01' : (x.unop 1 : ℕ) ≠ 0 := fun h ↦ h01 (Fin.ext h)
          change x.unop 1 = 1
          apply Fin.ext
          change (x.unop 1 : ℕ) = 1
          omega)
      rw [h1]
      exact Submonoid.one_mem _
    · have hx1 : x.unop 0 = 1 := by
        have hlt : (x.unop 0 : ℕ) < 2 := (x.unop 0).isLt
        ext
        have h0 : (x.unop 0 : ℕ) ≠ 0 := fun h ↦ hx (Fin.ext h)
        omega
      have ha : x = a := MulOpposite.unop_injective (Equiv.ext fun i ↦ by
        fin_cases i
        · simpa [a] using hx1
        · have h01 : x.unop 1 ≠ x.unop 0 := x.unop.injective.ne (by decide)
          have hlt : (x.unop 1 : ℕ) < 2 := (x.unop 1).isLt
          rw [hx1] at h01
          have h01' : (x.unop 1 : ℕ) ≠ 1 := fun h ↦ h01 (Fin.ext h)
          change x.unop 1 = Equiv.swap (0 : Fin 2) 1 1
          rw [Equiv.swap_apply_right]
          ext; omega)
      rw [ha]
      exact Submonoid.subset_closure rfl
  have hle : Monoid.rank (Equiv.Perm (Fin 2))ᵐᵒᵖ ≤ 1 := by
    simpa only [Finset.card_singleton] using
      Monoid.rank_le (S := {a}) (by simpa only [Finset.coe_singleton] using hcl)
  have hge : 1 ≤ Monoid.rank (Equiv.Perm (Fin 2))ᵐᵒᵖ := by
    rw [Monoid.le_rank_iff]
    intro S hS
    by_contra hlt
    push Not at hlt
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
    rw [hS0, Finset.coe_empty, Submonoid.closure_empty] at hS
    have ha_eq : a = 1 := Submonoid.mem_bot.mp (hS ▸ Submonoid.mem_top a)
    have h01 : (1 : Fin 2) = 0 := by
      simpa [a] using congrArg (fun z : (Equiv.Perm (Fin 2))ᵐᵒᵖ ↦ z.unop 0) ha_eq
    exact absurd h01 (by decide)
  exact le_antisymm hle hge

end RankAndWitnesses

end Equiv.Perm
