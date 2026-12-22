module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.IwahoriParahoric
public import PaperLib.RingTheory.LaurentSeries.Units
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Extended Affine Symmetric Group, Cartan Involution, and Opposite Iwahori Bruhat Uniqueness

This module develops the extended affine symmetric group $\widetilde{S}_n^+$, the Cartan
$*$-involution, its monomial embedding into the algebraic loop group $\mathrm{GL}_n(R((t)))$,
the opposite Iwahori subgroup $\mathcal{I}_m^-(R)$, and Bruhat uniqueness for
$(\mathcal{I}_n^-(R), \mathcal{I}_n(R))$-double cosets:

1. **Extended affine symmetric group** (`affinePermSubgroup`, `AffinePerm`): the subgroup of
   $n$-periodic bijections $w \in \mathrm{Perm}(\mathbb{Z})$ satisfying $w(i + n) = w(i) + n$,
   together with its semidirect decomposition `AffinePerm.finitePart`, `AffinePerm.shiftVec`,
   `AffinePerm.permHom`, `AffinePerm.translation`, `AffinePerm.semidirectEquiv`, the affine
   symmetric subgroup `affineSymmSubgroup`, and adjacent affine reflections
   `AffinePerm.simpleRefl`.
2. **Cartan $*$-involution and loop-group embedding** (`AffinePerm.starAut`, `AffinePerm.toLoopGL`):
   the involutive group automorphism reversing translation vectors, the injective monomial
   homomorphism into `PaperLib.AlgebraicGeometry.Shtuka.LoopGL (Fin n) R` (for `[Nontrivial R]`),
   its determinant formula `AffinePerm.det_toLoopGL`, and the symmetry criterion
   `AffinePerm.isSymm_toLoopGL_iff`.
3. **Opposite Iwahori subgroup and Bruhat uniqueness** (`iwahoriOppSubgroup`): the lower-triangular
   Iwahori subgroup $\mathcal{I}_m^-(R) \le \mathrm{L}^+\mathrm{GL}_m(R)$, its transpose
   identification with $\mathcal{I}_m(R)$, and elementary Bruhat uniqueness
   `eq_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq` and `eq_of_transpose_mul_toLoopGL_mul_eq` over any
   nontrivial commutative ring $R$, together with explicit `Fin 2` and `ZMod 1` witnesses.

## Main declarations

* `AlgebraicGeometry.Parahoric.affinePermSubgroup`, `AlgebraicGeometry.Parahoric.AffinePerm`,
  `AlgebraicGeometry.Parahoric.AffinePerm.finitePart`,
  `AlgebraicGeometry.Parahoric.AffinePerm.shiftVec`,
  `AlgebraicGeometry.Parahoric.AffinePerm.permHom`,
  `AlgebraicGeometry.Parahoric.AffinePerm.translation`,
  `AlgebraicGeometry.Parahoric.AffinePerm.semidirectEquiv`,
  `AlgebraicGeometry.Parahoric.affineSymmSubgroup`,
  `AlgebraicGeometry.Parahoric.AffinePerm.simpleRefl`: extended affine symmetric group and
  semidirect factorization.
* `AlgebraicGeometry.Parahoric.AffinePerm.starAut`,
  `AlgebraicGeometry.Parahoric.AffinePerm.toLoopGL`,
  `AlgebraicGeometry.Parahoric.AffinePerm.det_toLoopGL`,
  `AlgebraicGeometry.Parahoric.AffinePerm.isSymm_toLoopGL_iff`: Cartan involution and monomial
  loop-group embedding.
* `AlgebraicGeometry.Parahoric.iwahoriOppSubgroup`,
  `AlgebraicGeometry.Parahoric.transpose_mem_iwahoriOppSubgroup_iff`,
  `AlgebraicGeometry.Parahoric.eq_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq`,
  `AlgebraicGeometry.Parahoric.eq_of_transpose_mul_toLoopGL_mul_eq`: opposite Iwahori subgroup and
  Bruhat uniqueness.

## References

* Kam Hung Tong, *Orthogonal and symplectic orbits in the affine flag variety of type A*,
  arXiv:2410.19442 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.AlgebraicGeometry.Shtuka HahnSeries Matrix
open scoped LaurentSeries PowerSeries

namespace AlgebraicGeometry.Parahoric

section AffinePermGroup

/-- The extended affine symmetric group $\widetilde{S}_n^+$, realized as the subgroup of
permutations $w : \mathrm{Perm}(\mathbb{Z})$ satisfying $w(i + n) = w(i) + n$ for all
$i \in \mathbb{Z}$. -/
def affinePermSubgroup (n : ℕ) : Subgroup (Equiv.Perm ℤ) where
  carrier := {w : Equiv.Perm ℤ | ∀ i : ℤ, w (i + (n : ℤ)) = w i + (n : ℤ)}
  one_mem' _ := rfl
  mul_mem' {u v} hu hv i := by
    simp only [Set.mem_ofPred_eq, Equiv.Perm.coe_mul, Function.comp_apply] at hu hv ⊢
    rw [hv i, hu (v i)]
  inv_mem' {w} hw i := by
    apply w.injective
    have hw1 : w (w⁻¹ (i + (n : ℤ))) = i + (n : ℤ) := w.apply_symm_apply _
    have hw2 : w (w⁻¹ i + (n : ℤ)) = i + (n : ℤ) := by
      rw [hw (w⁻¹ i)]
      exact congrArg (· + (n : ℤ)) (w.apply_symm_apply i)
    exact hw1.trans hw2.symm

/-- Definitional unfolding of `affinePermSubgroup`. -/
theorem affinePermSubgroup_def (n : ℕ) :
    (affinePermSubgroup n : Set (Equiv.Perm ℤ)) =
      {w : Equiv.Perm ℤ | ∀ i : ℤ, w (i + (n : ℤ)) = w i + (n : ℤ)} :=
  rfl

/-- Membership characterization for `affinePermSubgroup`. -/
@[simp, grind =]
theorem mem_affinePermSubgroup_iff {n : ℕ} {w : Equiv.Perm ℤ} :
    w ∈ affinePermSubgroup n ↔ ∀ i : ℤ, w (i + (n : ℤ)) = w i + (n : ℤ) :=
  Iff.rfl

/-- Type of extended affine permutations of period $n$, namely the subgroup
`affinePermSubgroup n`. -/
abbrev AffinePerm (n : ℕ) : Type := affinePermSubgroup n

namespace AffinePerm

section Basic

variable {n : ℕ}

/-- Function coercion evaluating an extended affine permutation `w : AffinePerm n` at `i : ℤ`. -/
instance instCoeFun : CoeFun (AffinePerm n) (fun _ ↦ ℤ → ℤ) :=
  ⟨fun w ↦ (w : Equiv.Perm ℤ)⟩

/-- Identity element of `AffinePerm n` acts as the identity on `ℤ`. -/
theorem one_apply (i : ℤ) : (1 : AffinePerm n) i = i :=
  rfl

/-- Product in `AffinePerm n` acts by composition on `ℤ`. -/
theorem mul_apply (u v : AffinePerm n) (i : ℤ) : (u * v) i = u (v i) :=
  rfl

/-- Cancellation of `w` with `w⁻¹` on the left. -/
theorem apply_inv_apply (w : AffinePerm n) (i : ℤ) : w (w⁻¹ i) = i :=
  (w : Equiv.Perm ℤ).apply_symm_apply i

/-- Cancellation of `w⁻¹` with `w` on the left. -/
theorem inv_apply_apply (w : AffinePerm n) (i : ℤ) : w⁻¹ (w i) = i :=
  (w : Equiv.Perm ℤ).symm_apply_apply i

/-- Pointwise extensionality for `AffinePerm n`. -/
@[ext]
theorem ext {u v : AffinePerm n} (h : ∀ i : ℤ, u i = v i) : u = v :=
  Subtype.ext (Equiv.Perm.ext h)

/-- Shift-equivariance of `w : AffinePerm n` by one period `n`. -/
@[simp, grind =]
theorem apply_add_nat (w : AffinePerm n) (i : ℤ) : w (i + (n : ℤ)) = w i + (n : ℤ) :=
  w.property i

/-- Shift-equivariance of `w : AffinePerm n` by `-n`. -/
@[simp, grind =]
theorem apply_sub_nat (w : AffinePerm n) (i : ℤ) : w (i - (n : ℤ)) = w i - (n : ℤ) := by
  have h := w.apply_add_nat (i - (n : ℤ))
  rw [sub_add_cancel] at h
  linarith

private theorem apply_add_nsmul (w : AffinePerm n) (i : ℤ) (k : ℕ) :
    w (i + (k : ℤ) * (n : ℤ)) = w i + (k : ℤ) * (n : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : i + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = (i + (k : ℤ) * (n : ℤ)) + (n : ℤ) := by
      push_cast; ring
    rw [hstep, w.apply_add_nat, ih]; push_cast; ring

/-- Shift-equivariance of `w : AffinePerm n` under arbitrary integer multiples `k * n`. -/
theorem apply_add_zsmul (w : AffinePerm n) (i k : ℤ) :
    w (i + k * (n : ℤ)) = w i + k * (n : ℤ) := by
  cases k with
  | ofNat k => simpa using w.apply_add_nsmul i k
  | negSucc k =>
    let j : ℤ := i + Int.negSucc k * (n : ℤ)
    have hj : j + ((k + 1 : ℕ) : ℤ) * (n : ℤ) = i := by
      dsimp [j]; rw [Int.negSucc_eq]; ring
    have hpos := w.apply_add_nsmul j (k + 1)
    rw [hj] at hpos; dsimp [j] at hpos; rw [Int.negSucc_eq] at hpos ⊢; linarith

end Basic

section Decomposition

variable {n : ℕ}

private theorem coe_fin_ofNat_emod_toNat [NeZero n] (i : ℤ) :
    ((Fin.ofNat n (i % (n : ℤ)).toNat : Fin n) : ℤ) = i % (n : ℤ) := by
  have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlt : (i % (n : ℤ)).toNat < n := by
    have h0 := Int.emod_nonneg i hn.ne'
    have h1 := Int.emod_lt_of_pos i hn
    omega
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne')]

/-- Finite symmetric-group projection `AffinePerm n →* Equiv.Perm (Fin n)` reducing `w` modulo
the period `n`. -/
def finitePart [NeZero n] : AffinePerm n →* Equiv.Perm (Fin n) where
  toFun w :=
    { toFun := fun j ↦ Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat
      invFun := fun j ↦ Fin.ofNat n (w⁻¹ (j : ℤ) % (n : ℤ)).toNat
      left_inv := fun j ↦ by
        dsimp only; apply Fin.ext; rw [← Int.ofNat_inj]
        have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
        have hlt1 : (w⁻¹ ((Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) % (n : ℤ)).toNat <
            n := by
          set y := w⁻¹ ((Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ)
          have := Int.emod_nonneg y hn.ne'; have := Int.emod_lt_of_pos y hn; omega
        have hlt2 : (w (j : ℤ) % (n : ℤ)).toNat < n := by
          have := Int.emod_nonneg (w (j : ℤ)) hn.ne'
          have := Int.emod_lt_of_pos (w (j : ℤ)) hn; omega
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt1, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
        have hw : w (j : ℤ) =
            ((Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) +
              (w (j : ℤ) / (n : ℤ)) * (n : ℤ) := by
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt2,
            Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), mul_comm _ (n : ℤ),
            Int.emod_add_mul_ediv]
        have hwinv : w⁻¹ ((Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) =
            (j : ℤ) - (w (j : ℤ) / (n : ℤ)) * (n : ℤ) := by
          have h0 := congrArg (fun x ↦ w⁻¹ x) hw
          rw [← mul_apply, inv_mul_cancel, one_apply, w⁻¹.apply_add_zsmul] at h0
          linarith
        rw [hwinv, Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)]
      right_inv := fun j ↦ by
        dsimp only; apply Fin.ext; rw [← Int.ofNat_inj]
        have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
        have hlt1 : (w ((Fin.ofNat n (w⁻¹ (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) % (n : ℤ)).toNat <
            n := by
          set y := w ((Fin.ofNat n (w⁻¹ (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ)
          have := Int.emod_nonneg y hn.ne'; have := Int.emod_lt_of_pos y hn; omega
        have hlt2 : (w⁻¹ (j : ℤ) % (n : ℤ)).toNat < n := by
          have := Int.emod_nonneg (w⁻¹ (j : ℤ)) hn.ne'
          have := Int.emod_lt_of_pos (w⁻¹ (j : ℤ)) hn; omega
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt1, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
        have hw : w⁻¹ (j : ℤ) =
            ((Fin.ofNat n (w⁻¹ (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) +
              (w⁻¹ (j : ℤ) / (n : ℤ)) * (n : ℤ) := by
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt2,
            Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), mul_comm _ (n : ℤ),
            Int.emod_add_mul_ediv]
        have hwinv : w ((Fin.ofNat n (w⁻¹ (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) =
            (j : ℤ) - (w⁻¹ (j : ℤ) / (n : ℤ)) * (n : ℤ) := by
          have h0 := congrArg (fun x ↦ w x) hw
          rw [← mul_apply, mul_inv_cancel, one_apply, w.apply_add_zsmul] at h0
          linarith
        rw [hwinv, Int.sub_emod, Int.mul_emod_left, sub_zero, Int.emod_emod,
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)] }
  map_one' := by
    ext j
    have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change (Fin.ofNat n ((1 : AffinePerm n) (j : ℤ) % (n : ℤ)).toNat : ℕ) = j.val
    have hlt : ((1 : AffinePerm n) (j : ℤ) % (n : ℤ)).toNat < n := by
      have := Int.emod_nonneg ((1 : AffinePerm n) (j : ℤ)) hn.ne'
      have := Int.emod_lt_of_pos ((1 : AffinePerm n) (j : ℤ)) hn; omega
    rw [← Int.ofNat_inj, Fin.val_ofNat, Nat.mod_eq_of_lt hlt,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), one_apply]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)
  map_mul' u v := by
    ext j
    have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change (Fin.ofNat n ((u * v) (j : ℤ) % (n : ℤ)).toNat : ℕ) =
      (Fin.ofNat n (u ((Fin.ofNat n (v (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) % (n : ℤ)).toNat :
        ℕ)
    have hlt1 : ((u * v) (j : ℤ) % (n : ℤ)).toNat < n := by
      have := Int.emod_nonneg ((u * v) (j : ℤ)) hn.ne'
      have := Int.emod_lt_of_pos ((u * v) (j : ℤ)) hn; omega
    have hlt2 : (u ((Fin.ofNat n (v (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) % (n : ℤ)).toNat <
        n := by
      set y := u ((Fin.ofNat n (v (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ)
      have := Int.emod_nonneg y hn.ne'; have := Int.emod_lt_of_pos y hn; omega
    have hlt3 : (v (j : ℤ) % (n : ℤ)).toNat < n := by
      have := Int.emod_nonneg (v (j : ℤ)) hn.ne'; have := Int.emod_lt_of_pos (v (j : ℤ)) hn; omega
    rw [← Int.ofNat_inj, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt hlt2, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    have hv : v (j : ℤ) =
        ((Fin.ofNat n (v (j : ℤ) % (n : ℤ)).toNat : Fin n) : ℤ) +
          (v (j : ℤ) / (n : ℤ)) * (n : ℤ) := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt3, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'),
        mul_comm _ (n : ℤ), Int.emod_add_mul_ediv]
    conv_lhs => rw [mul_apply, hv, u.apply_add_zsmul, Int.add_mul_emod_self_right]

/-- Definitional evaluation of `AffinePerm.finitePart`. -/
theorem finitePart_def [NeZero n] (w : AffinePerm n) (j : Fin n) :
    w.finitePart j = Fin.ofNat n (w (j : ℤ) % (n : ℤ)).toNat :=
  rfl

/-- Modulo-$n$ evaluation of `AffinePerm.finitePart`:
`((w.finitePart j : Fin n) : ℤ) = w j.1 % n`. -/
@[simp, grind =]
theorem finitePart_apply_val [NeZero n] (w : AffinePerm n) (j : Fin n) :
    ((w.finitePart j : Fin n) : ℤ) = w (j : ℤ) % (n : ℤ) :=
  coe_fin_ofNat_emod_toNat (w (j : ℤ))

/-- Integer quotient shift vector `j ↦ w j.1 / n` attached to `w : AffinePerm n`. -/
def shiftVec (w : AffinePerm n) (j : Fin n) : ℤ :=
  w (j : ℤ) / (n : ℤ)

/-- Definitional unfolding of `AffinePerm.shiftVec`. -/
theorem shiftVec_def (w : AffinePerm n) (j : Fin n) : w.shiftVec j = w (j : ℤ) / (n : ℤ) :=
  rfl

/-- The shift vector of the identity affine permutation vanishes everywhere. -/
@[simp, grind =]
theorem shiftVec_one (j : Fin n) : (1 : AffinePerm n).shiftVec j = 0 := by
  rw [shiftVec_def, one_apply]
  exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)

section WithNeZero

variable [NeZero n]

/-- Fundamental Euclidean decomposition of `w : AffinePerm n` on the fundamental window `Fin n`:
`w j.1 = (w.finitePart j : ℤ) + n * w.shiftVec j`. -/
theorem apply_fin_eq (w : AffinePerm n) (j : Fin n) :
    w (j : ℤ) = ((w.finitePart j : Fin n) : ℤ) + (n : ℤ) * w.shiftVec j := by
  rw [finitePart_apply_val, shiftVec_def, Int.emod_add_mul_ediv]

/-- Two affine permutations that agree on the fundamental window `Fin n` are equal. -/
theorem ext_fin {u v : AffinePerm n} (h : ∀ j : Fin n, u (j : ℤ) = v (j : ℤ)) : u = v := by
  ext i
  let r : Fin n := Fin.ofNat n (i % (n : ℤ)).toNat
  have hi : i = (r : ℤ) + (i / (n : ℤ)) * (n : ℤ) := by
    rw [show (r : ℤ) = i % (n : ℤ) from coe_fin_ofNat_emod_toNat i,
      mul_comm _ (n : ℤ), Int.emod_add_mul_ediv]
  rw [hi, u.apply_add_zsmul, v.apply_add_zsmul, h r]

/-- Two affine permutations with equal finite parts and shift vectors are equal. -/
theorem ext_finitePart_shiftVec {u v : AffinePerm n} (hf : u.finitePart = v.finitePart)
    (hs : u.shiftVec = v.shiftVec) : u = v := by
  refine ext_fin fun j ↦ ?_
  rw [u.apply_fin_eq, v.apply_fin_eq, hf, hs]

/-- Cocycle multiplication formula for shift vectors in `AffinePerm n`. -/
@[simp, grind =]
theorem shiftVec_mul (u v : AffinePerm n) (j : Fin n) :
    (u * v).shiftVec j = u.shiftVec (v.finitePart j) + v.shiftVec j := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlhs := (u * v).apply_fin_eq j
  have hrhs : (u * v) (j : ℤ) = (((u * v).finitePart j : Fin n) : ℤ) +
      (n : ℤ) * (u.shiftVec (v.finitePart j) + v.shiftVec j) := by
    rw [mul_apply, v.apply_fin_eq, mul_comm (n : ℤ) (v.shiftVec j), u.apply_add_zsmul,
      u.apply_fin_eq, map_mul, Equiv.Perm.mul_apply]; ring
  have hmul : (n : ℤ) * (u * v).shiftVec j =
      (n : ℤ) * (u.shiftVec (v.finitePart j) + v.shiftVec j) := by linarith
  exact mul_left_cancel₀ hn hmul

/-- Finite part of the inverse affine permutation. -/
theorem finitePart_inv (w : AffinePerm n) : w⁻¹.finitePart = w.finitePart⁻¹ :=
  map_inv finitePart w

/-- Shift vector of the inverse affine permutation. -/
@[simp, grind =]
theorem shiftVec_inv (w : AffinePerm n) (j : Fin n) :
    w⁻¹.shiftVec j = -w.shiftVec (w.finitePart⁻¹ j) := by
  have h := shiftVec_mul w w⁻¹ j
  rw [mul_inv_cancel, shiftVec_one, finitePart_inv] at h; linarith

/-- Evaluating `w⁻¹.shiftVec` at `w.finitePart j` negates `w.shiftVec j`. -/
theorem shiftVec_inv_finitePart (w : AffinePerm n) (j : Fin n) :
    w⁻¹.shiftVec (w.finitePart j) = -w.shiftVec j := by
  rw [shiftVec_inv]; simp

/-- Group embedding of finite permutations `Equiv.Perm (Fin n)` into `AffinePerm n`. -/
def permHom : Equiv.Perm (Fin n) →* AffinePerm n where
  toFun σ :=
    ⟨{ toFun := fun i ↦ (σ (Fin.ofNat n (i % (n : ℤ)).toNat) : ℤ) + (i / (n : ℤ)) * (n : ℤ)
       invFun := fun i ↦ (σ⁻¹ (Fin.ofNat n (i % (n : ℤ)).toNat) : ℤ) + (i / (n : ℤ)) * (n : ℤ)
       left_inv := fun i ↦ by
         dsimp only
         have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
         have hnz : (n : ℤ) ≠ 0 := hn.ne'
         set r : Fin n := Fin.ofNat n (i % (n : ℤ)).toNat
         have hr : ((σ r : Fin n) : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (σ r).isLt
         have hr0 : 0 ≤ ((σ r : Fin n) : ℤ) := Nat.cast_nonneg _
         have hmod : Fin.ofNat n (((σ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat =
             σ r := by
           apply Fin.ext
           have hlt : (((σ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat < n := by
             have := Int.emod_nonneg ((σ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hnz
             have := Int.emod_lt_of_pos ((σ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hn; omega
           rw [← Int.ofNat_inj, Fin.val_ofNat, Nat.mod_eq_of_lt hlt,
             Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.add_mul_emod_self_right,
             Int.emod_eq_of_lt hr0 hr]
         have hdiv : ((σ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) / (n : ℤ) = i / (n : ℤ) := by
           rw [Int.add_mul_ediv_right _ _ hnz, Int.ediv_eq_zero_of_lt hr0 hr, zero_add]
         rw [hmod, hdiv]
         have hsr : σ⁻¹ (σ r) = r := by simp
         rw [hsr]
         have hltr : (i % (n : ℤ)).toNat < n := by
           have := Int.emod_nonneg i hnz; have := Int.emod_lt_of_pos i hn; omega
         have hcr : (r : ℤ) = i % (n : ℤ) := by
           rw [Fin.val_ofNat, Nat.mod_eq_of_lt hltr, Int.toNat_of_nonneg (Int.emod_nonneg i hnz)]
         rw [hcr, mul_comm (i / (n : ℤ)), Int.emod_add_mul_ediv]
       right_inv := fun i ↦ by
         dsimp only
         have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
         have hnz : (n : ℤ) ≠ 0 := hn.ne'
         set r : Fin n := Fin.ofNat n (i % (n : ℤ)).toNat
         have hr : ((σ⁻¹ r : Fin n) : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (σ⁻¹ r).isLt
         have hr0 : 0 ≤ ((σ⁻¹ r : Fin n) : ℤ) := Nat.cast_nonneg _
         have hmod : Fin.ofNat n (((σ⁻¹ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat =
             σ⁻¹ r := by
           apply Fin.ext
           have hlt : (((σ⁻¹ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat < n := by
             have := Int.emod_nonneg ((σ⁻¹ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hnz
             have := Int.emod_lt_of_pos ((σ⁻¹ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hn; omega
           rw [← Int.ofNat_inj, Fin.val_ofNat, Nat.mod_eq_of_lt hlt,
             Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.add_mul_emod_self_right,
             Int.emod_eq_of_lt hr0 hr]
         have hdiv : ((σ⁻¹ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) / (n : ℤ) = i / (n : ℤ) := by
           rw [Int.add_mul_ediv_right _ _ hnz, Int.ediv_eq_zero_of_lt hr0 hr, zero_add]
         rw [hmod, hdiv]
         have hsr : σ (σ⁻¹ r) = r := by simp
         rw [hsr]
         have hltr : (i % (n : ℤ)).toNat < n := by
           have := Int.emod_nonneg i hnz; have := Int.emod_lt_of_pos i hn; omega
         have hcr : (r : ℤ) = i % (n : ℤ) := by
           rw [Fin.val_ofNat, Nat.mod_eq_of_lt hltr, Int.toNat_of_nonneg (Int.emod_nonneg i hnz)]
         rw [hcr, mul_comm (i / (n : ℤ)), Int.emod_add_mul_ediv] },
     fun i ↦ by
       have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
       have hnz : (n : ℤ) ≠ 0 := hn.ne'
       change (σ (Fin.ofNat n ((i + (n : ℤ)) % (n : ℤ)).toNat) : ℤ) +
           ((i + (n : ℤ)) / (n : ℤ)) * (n : ℤ) =
         ((σ (Fin.ofNat n (i % (n : ℤ)).toNat) : ℤ) + (i / (n : ℤ)) * (n : ℤ)) + (n : ℤ)
       rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl (n : ℤ)), Int.ediv_self hnz]
       ring⟩
  map_one' := by
    ext i
    have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change ((1 : Equiv.Perm (Fin n)) (Fin.ofNat n (i % (n : ℤ)).toNat) : ℤ) +
      (i / (n : ℤ)) * (n : ℤ) = i
    have hltr : (i % (n : ℤ)).toNat < n := by
      have := Int.emod_nonneg i hn.ne'; have := Int.emod_lt_of_pos i hn; omega
    rw [Equiv.Perm.one_apply, Fin.val_ofNat, Nat.mod_eq_of_lt hltr,
      Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne'), mul_comm (i / (n : ℤ)),
      Int.emod_add_mul_ediv]
  map_mul' σ τ := by
    ext i
    have hn : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hnz : (n : ℤ) ≠ 0 := hn.ne'
    set r : Fin n := Fin.ofNat n (i % (n : ℤ)).toNat
    have hr : ((τ r : Fin n) : ℤ) < (n : ℤ) := Nat.cast_lt.mpr (τ r).isLt
    have hr0 : 0 ≤ ((τ r : Fin n) : ℤ) := Nat.cast_nonneg _
    change ((σ * τ) r : ℤ) + (i / (n : ℤ)) * (n : ℤ) =
      (σ (Fin.ofNat n (((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat) : ℤ) +
        (((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) / (n : ℤ)) * (n : ℤ)
    have hmod : Fin.ofNat n (((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat = τ r := by
      apply Fin.ext
      have hlt : (((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) % (n : ℤ)).toNat < n := by
        have := Int.emod_nonneg ((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hnz
        have := Int.emod_lt_of_pos ((τ r : ℤ) + (i / (n : ℤ)) * (n : ℤ)) hn; omega
      rw [← Int.ofNat_inj, Fin.val_ofNat, Nat.mod_eq_of_lt hlt,
        Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt hr0 hr]
    rw [hmod, Int.add_mul_ediv_right _ _ hnz, Int.ediv_eq_zero_of_lt hr0 hr, zero_add,
      Equiv.Perm.mul_apply]

/-- Evaluation of `AffinePerm.permHom σ` on `j : Fin n` recovers `(σ j : ℤ)`. -/
@[simp, grind =]
theorem permHom_apply_fin (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permHom σ (j : ℤ) = (σ j : ℤ) := by
  change (σ (Fin.ofNat n ((j : ℤ) % (n : ℤ)).toNat) : ℤ) + ((j : ℤ) / (n : ℤ)) * (n : ℤ) =
    (σ j : ℤ)
  have hfin : Fin.ofNat n ((j : ℤ) % (n : ℤ)).toNat = j := by
    apply Fin.ext
    rw [← Int.ofNat_inj, coe_fin_ofNat_emod_toNat]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)
  rw [hfin, Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt), zero_mul,
    add_zero]

/-- The finite part of `AffinePerm.permHom σ` is `σ`. -/
@[simp, grind =]
theorem finitePart_permHom (σ : Equiv.Perm (Fin n)) : (permHom σ).finitePart = σ := by
  ext j
  rw [← Int.ofNat_inj, finitePart_apply_val, permHom_apply_fin]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (σ j).isLt)

/-- The shift vector of `AffinePerm.permHom σ` vanishes. -/
@[simp, grind =]
theorem shiftVec_permHom (σ : Equiv.Perm (Fin n)) : (permHom σ).shiftVec = 0 := by
  funext j
  rw [shiftVec_def, permHom_apply_fin, Pi.zero_apply]
  exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (σ j).isLt)

/-- `AffinePerm.permHom` is injective. -/
theorem permHom_injective : Function.Injective (permHom (n := n)) := by
  intro σ τ h; simpa using congrArg finitePart h

/-- Pure lattice-translation affine permutation attached to `c : Fin n → ℤ`. -/
def translation (c : Fin n → ℤ) : AffinePerm n :=
  ⟨{ toFun := fun i ↦ i + (n : ℤ) * c (Fin.ofNat n (i % (n : ℤ)).toNat)
     invFun := fun i ↦ i - (n : ℤ) * c (Fin.ofNat n (i % (n : ℤ)).toNat)
     left_inv := fun i ↦ by
       dsimp only
       have hmod : (i + (n : ℤ) * c (Fin.ofNat n (i % (n : ℤ)).toNat)) % (n : ℤ) =
           i % (n : ℤ) := by
         rw [mul_comm (n : ℤ), Int.add_mul_emod_self_right]
       rw [hmod, add_sub_cancel_right]
     right_inv := fun i ↦ by
       dsimp only
       have hmod : (i - (n : ℤ) * c (Fin.ofNat n (i % (n : ℤ)).toNat)) % (n : ℤ) =
           i % (n : ℤ) := by
         rw [sub_eq_add_neg, ← mul_neg, mul_comm (n : ℤ), Int.add_mul_emod_self_right]
       rw [hmod, sub_add_cancel] },
   fun i ↦ by
     change (i + (n : ℤ)) + (n : ℤ) * c (Fin.ofNat n ((i + (n : ℤ)) % (n : ℤ)).toNat) =
       (i + (n : ℤ) * c (Fin.ofNat n (i % (n : ℤ)).toNat)) + (n : ℤ)
     rw [Int.add_emod_right]; ring⟩

/-- Evaluation of `AffinePerm.translation c` on `j : Fin n` gives `j + n * c j`. -/
@[simp, grind =]
theorem translation_apply_fin (c : Fin n → ℤ) (j : Fin n) :
    translation c (j : ℤ) = (j : ℤ) + (n : ℤ) * c j := by
  change (j : ℤ) + (n : ℤ) * c (Fin.ofNat n ((j : ℤ) % (n : ℤ)).toNat) = (j : ℤ) + (n : ℤ) * c j
  have hfin : Fin.ofNat n ((j : ℤ) % (n : ℤ)).toNat = j := by
    apply Fin.ext
    rw [← Int.ofNat_inj, coe_fin_ofNat_emod_toNat]
    exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)
  rw [hfin]

/-- The finite part of `AffinePerm.translation c` is `1`. -/
@[simp, grind =]
theorem finitePart_translation (c : Fin n → ℤ) : (translation c).finitePart = 1 := by
  ext j
  rw [← Int.ofNat_inj, finitePart_apply_val, translation_apply_fin, mul_comm (n : ℤ),
    Int.add_mul_emod_self_right, Equiv.Perm.one_apply]
  exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt)

/-- The shift vector of `AffinePerm.translation c` is `c`. -/
@[simp, grind =]
theorem shiftVec_translation (c : Fin n → ℤ) : (translation c).shiftVec = c := by
  funext j
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [shiftVec_def, translation_apply_fin, mul_comm (n : ℤ), Int.add_mul_ediv_right _ _ hn,
    Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr j.isLt), zero_add]

/-- Translation at the zero vector is the identity affine permutation. -/
@[simp, grind =]
theorem translation_zero : translation (0 : Fin n → ℤ) = 1 := by
  apply ext_finitePart_shiftVec <;> [simp; (funext j; simp)]

/-- Addition of translation vectors corresponds to multiplication in `AffinePerm n`. -/
theorem translation_add (c₁ c₂ : Fin n → ℤ) :
    translation (c₁ + c₂) = translation c₁ * translation c₂ := by
  apply ext_finitePart_shiftVec <;> [simp; (funext j; simp [shiftVec_mul])]

/-- Negation of a translation vector corresponds to inversion in `AffinePerm n`. -/
@[simp, grind =]
theorem translation_neg (c : Fin n → ℤ) : translation (-c) = (translation c)⁻¹ := by
  apply ext_finitePart_shiftVec <;> [simp; (funext j; simp [shiftVec_inv])]

/-- `AffinePerm.translation` is injective. -/
theorem translation_injective : Function.Injective (translation (n := n)) := by
  intro c₁ c₂ h; simpa using congrArg shiftVec h

/-- Group embedding `Multiplicative (Fin n → ℤ) →* AffinePerm n` via `translation`. -/
def translationHom : Multiplicative (Fin n → ℤ) →* AffinePerm n where
  toFun c := translation (Multiplicative.toAdd c)
  map_one' := translation_zero
  map_mul' c₁ c₂ := translation_add (Multiplicative.toAdd c₁) (Multiplicative.toAdd c₂)

/-- Evaluation of `AffinePerm.translationHom`. -/
@[simp, grind =]
theorem translationHom_apply (c : Multiplicative (Fin n → ℤ)) :
    translationHom c = translation (Multiplicative.toAdd c) :=
  rfl

/-- Canonical semidirect factorization `w = permHom w.finitePart * translation w.shiftVec`. -/
theorem eq_permHom_mul_translation (w : AffinePerm n) :
    w = permHom w.finitePart * translation w.shiftVec := by
  apply ext_finitePart_shiftVec <;> [simp; (funext j; simp [shiftVec_mul])]

/-- Conjugation of `translation c` by `permHom σ` permutes the shift coordinates by `σ⁻¹`. -/
theorem permHom_mul_translation_mul_permHom_inv (σ : Equiv.Perm (Fin n)) (c : Fin n → ℤ) :
    permHom σ * translation c * (permHom σ)⁻¹ = translation (fun j ↦ c (σ⁻¹ j)) := by
  apply ext_finitePart_shiftVec
  · simp [map_mul, map_inv]
  · funext j; simp [shiftVec_mul, shiftVec_inv]

/-- Semidirect product bijection `AffinePerm n ≃ Equiv.Perm (Fin n) × (Fin n → ℤ)`. -/
def semidirectEquiv : AffinePerm n ≃ Equiv.Perm (Fin n) × (Fin n → ℤ) where
  toFun w := (w.finitePart, w.shiftVec)
  invFun p := permHom p.1 * translation p.2
  left_inv w := w.eq_permHom_mul_translation.symm
  right_inv p := by ext j <;> simp [shiftVec_mul]

/-- Definitional unfolding of `AffinePerm.semidirectEquiv`. -/
theorem semidirectEquiv_def (w : AffinePerm n) :
    w.semidirectEquiv = (w.finitePart, w.shiftVec) :=
  rfl

/-- Forward evaluation of `AffinePerm.semidirectEquiv`. -/
@[simp, grind =]
theorem semidirectEquiv_apply (w : AffinePerm n) :
    w.semidirectEquiv = (w.finitePart, w.shiftVec) :=
  rfl

/-- Inverse evaluation of `AffinePerm.semidirectEquiv`. -/
@[simp, grind =]
theorem semidirectEquiv_symm_apply (p : Equiv.Perm (Fin n) × (Fin n → ℤ)) :
    semidirectEquiv.symm p = permHom p.1 * translation p.2 :=
  rfl

/-- For `[NeZero n]`, `AffinePerm n` is nontrivial, witnessed by `1 ≠ translation (fun _ ↦ 1)`. -/
instance instNontrivial : Nontrivial (AffinePerm n) :=
  ⟨⟨1, translation (fun _ ↦ 1), fun h ↦ by
    have h0 := congrArg (fun w : AffinePerm n ↦ w.shiftVec ⟨0, NeZero.pos n⟩) h
    simp at h0⟩⟩

/-- Sum of displacements `∑ i : Fin n, (w i.1 - i.1)` equals `n * ∑ i : Fin n, w.shiftVec i`. -/
theorem sum_sub_eq_nsmul_shiftVec (w : AffinePerm n) :
    ∑ i : Fin n, (w (i : ℤ) - (i : ℤ)) = (n : ℤ) * ∑ i : Fin n, w.shiftVec i := by
  have hterm (i : Fin n) :
      w (i : ℤ) - (i : ℤ) =
        (((w.finitePart i : Fin n) : ℤ) - (i : ℤ)) + (n : ℤ) * w.shiftVec i := by
    rw [w.apply_fin_eq i]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hperm : ∑ i : Fin n, ((w.finitePart i : Fin n) : ℤ) = ∑ i : Fin n, (i : ℤ) :=
    Equiv.sum_comp w.finitePart (fun i : Fin n ↦ (i : ℤ))
  rw [hperm, sub_self, zero_add]

end WithNeZero

end Decomposition

end AffinePerm

/-- The affine symmetric subgroup $\widetilde{S}_n \le \widetilde{S}_n^+$ of balanced affine
permutations satisfying $\sum_{j \in \mathrm{Fin}\,n} \mathrm{shiftVec}(w)_j = 0$. -/
def affineSymmSubgroup (n : ℕ) [NeZero n] : Subgroup (AffinePerm n) where
  carrier := {w : AffinePerm n | ∑ j : Fin n, w.shiftVec j = 0}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, AffinePerm.shiftVec_mul, Finset.sum_add_distrib] at hu hv ⊢
    rw [Equiv.sum_comp v.finitePart u.shiftVec, hu, hv, add_zero]
  inv_mem' {w} hw := by
    simp only [Set.mem_ofPred_eq, AffinePerm.shiftVec_inv, Finset.sum_neg_distrib] at hw ⊢
    rw [Equiv.sum_comp w.finitePart⁻¹ w.shiftVec, hw, neg_zero]

/-- Definitional unfolding of `affineSymmSubgroup`. -/
theorem affineSymmSubgroup_def (n : ℕ) [NeZero n] :
    (affineSymmSubgroup n : Set (AffinePerm n)) =
      {w : AffinePerm n | ∑ j : Fin n, w.shiftVec j = 0} :=
  rfl

/-- Membership characterization for `affineSymmSubgroup` via the shift-vector sum. -/
@[simp, grind =]
theorem mem_affineSymmSubgroup_iff {n : ℕ} [NeZero n] {w : AffinePerm n} :
    w ∈ affineSymmSubgroup n ↔ ∑ j : Fin n, w.shiftVec j = 0 :=
  Iff.rfl

/-- Displacement-sum characterization of `affineSymmSubgroup`:
`w ∈ affineSymmSubgroup n ↔ ∑ i : Fin n, (w i.1 - i.1) = 0`. -/
theorem mem_affineSymmSubgroup_iff_sum_sub {n : ℕ} [NeZero n] {w : AffinePerm n} :
    w ∈ affineSymmSubgroup n ↔ ∑ i : Fin n, (w (i : ℤ) - (i : ℤ)) = 0 := by
  have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mem_affineSymmSubgroup_iff, AffinePerm.sum_sub_eq_nsmul_shiftVec, mul_eq_zero,
    or_iff_right hn]

namespace AffinePerm

section SimpleRefl

private theorem emod_add_one_ne_emod {n : ℕ} (hn : 1 < n) (k : ℤ) :
    (k + 1) % (n : ℤ) ≠ k % (n : ℤ) := by
  have hn1 : (1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr hn
  intro h
  have h1 : (k + 1 - k) % (n : ℤ) = 0 := by
    rw [Int.sub_emod, h, sub_self, Int.zero_emod]
  have hsub : k + 1 - k = 1 := by ring
  have h2 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one hn1
  rw [hsub, h2] at h1
  exact one_ne_zero h1

/-- Affine simple reflection $s_k \in \widetilde{S}_n^+$ (for `1 < n`), swapping
$k + m n \leftrightarrow k + 1 + m n$ for all $m \in \mathbb{Z}$ and fixing all other residue
classes modulo $n$. -/
def simpleRefl (n : ℕ) (k : ℤ) (hn : 1 < n) : AffinePerm n :=
  ⟨Function.Involutive.toPerm
      (fun i : ℤ ↦
        if i % (n : ℤ) = k % (n : ℤ) then i + 1
        else if i % (n : ℤ) = (k + 1) % (n : ℤ) then i - 1
        else i)
      (fun i ↦ by
        have hn1 : (1 : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr hn
        have hne : (k + 1) % (n : ℤ) ≠ k % (n : ℤ) := by
          intro h
          have h1 : (k + 1 - k) % (n : ℤ) = 0 := by
            rw [Int.sub_emod, h, sub_self, Int.zero_emod]
          have hsub : k + 1 - k = 1 := by ring
          have h2 : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt zero_le_one hn1
          rw [hsub, h2] at h1; exact one_ne_zero h1
        dsimp only
        by_cases h1 : i % (n : ℤ) = k % (n : ℤ)
        · simp only [h1, ↓reduceIte]
          have hm : (i + 1) % (n : ℤ) = (k + 1) % (n : ℤ) := by
            rw [Int.add_emod, h1, ← Int.add_emod]
          simp only [hm, hne, ↓reduceIte]; ring
        · by_cases h2 : i % (n : ℤ) = (k + 1) % (n : ℤ)
          · simp only [h2, hne, ↓reduceIte]
            have hm : (i - 1) % (n : ℤ) = k % (n : ℤ) := by
              rw [Int.sub_emod, h2, ← Int.sub_emod, add_sub_cancel_right]
            simp only [hm, ↓reduceIte]; ring
          · simp only [h1, h2, ↓reduceIte]),
    fun i ↦ by
      change (if (i + (n : ℤ)) % (n : ℤ) = k % (n : ℤ) then (i + (n : ℤ)) + 1
          else if (i + (n : ℤ)) % (n : ℤ) = (k + 1) % (n : ℤ) then (i + (n : ℤ)) - 1
          else i + (n : ℤ)) =
        (if i % (n : ℤ) = k % (n : ℤ) then i + 1
          else if i % (n : ℤ) = (k + 1) % (n : ℤ) then i - 1
          else i) + (n : ℤ)
      rw [Int.add_emod_right]; split_ifs <;> ring⟩

/-- Definitional evaluation of `AffinePerm.simpleRefl`. -/
theorem simpleRefl_def (n : ℕ) (k : ℤ) (hn : 1 < n) (i : ℤ) :
    simpleRefl n k hn i =
      if i % (n : ℤ) = k % (n : ℤ) then i + 1
      else if i % (n : ℤ) = (k + 1) % (n : ℤ) then i - 1
      else i :=
  rfl

/-- Evaluation of `AffinePerm.simpleRefl n k hn` on `k + m * n`. -/
@[simp, grind =]
theorem simpleRefl_apply_add_mul (n : ℕ) (k : ℤ) (hn : 1 < n) (m : ℤ) :
    simpleRefl n k hn (k + m * (n : ℤ)) = k + 1 + m * (n : ℤ) := by
  rw [simpleRefl_def, Int.add_mul_emod_self_right]; simp only [↓reduceIte]; ring

/-- Evaluation of `AffinePerm.simpleRefl n k hn` on `k + 1 + m * n`. -/
@[simp, grind =]
theorem simpleRefl_apply_add_one_add_mul (n : ℕ) (k : ℤ) (hn : 1 < n) (m : ℤ) :
    simpleRefl n k hn (k + 1 + m * (n : ℤ)) = k + m * (n : ℤ) := by
  rw [simpleRefl_def, Int.add_mul_emod_self_right]
  simp only [emod_add_one_ne_emod hn k, ↓reduceIte]; ring

/-- Evaluation of `AffinePerm.simpleRefl n k hn` on `k`. -/
@[simp]
theorem simpleRefl_apply_self (n : ℕ) (k : ℤ) (hn : 1 < n) :
    simpleRefl n k hn k = k + 1 := by
  simpa using simpleRefl_apply_add_mul n k hn 0

/-- Evaluation of `AffinePerm.simpleRefl n k hn` on `k + 1`. -/
@[simp]
theorem simpleRefl_apply_add_one (n : ℕ) (k : ℤ) (hn : 1 < n) :
    simpleRefl n k hn (k + 1) = k := by
  simpa using simpleRefl_apply_add_one_add_mul n k hn 0

/-- Every affine simple reflection has order dividing $2$: `simpleRefl n k hn ^ 2 = 1`. -/
@[simp, grind =]
theorem simpleRefl_sq (n : ℕ) (k : ℤ) (hn : 1 < n) : simpleRefl n k hn ^ 2 = 1 := by
  rw [sq]; ext i
  exact ((simpleRefl n k hn : Equiv.Perm ℤ).left_inv i :
    simpleRefl n k hn (simpleRefl n k hn i) = i)

/-- Every affine simple reflection is its own inverse. -/
@[simp, grind =]
theorem simpleRefl_inv (n : ℕ) (k : ℤ) (hn : 1 < n) :
    (simpleRefl n k hn)⁻¹ = simpleRefl n k hn := by
  rw [inv_eq_iff_mul_eq_one, ← sq, simpleRefl_sq]

/-- Periodicity of `AffinePerm.simpleRefl` in the index `k`: shifting `k` by `n` leaves `s_k`
unchanged. -/
@[simp, grind =]
theorem simpleRefl_add_nat (n : ℕ) (k : ℤ) (hn : 1 < n) :
    simpleRefl n (k + (n : ℤ)) hn = simpleRefl n k hn := by
  ext i; simp only [simpleRefl_def]
  have h1 : (k + (n : ℤ)) % (n : ℤ) = k % (n : ℤ) := Int.add_emod_right k (n : ℤ)
  have h2 : (k + (n : ℤ) + 1) % (n : ℤ) = (k + 1) % (n : ℤ) := by
    rw [show k + (n : ℤ) + 1 = k + 1 + (n : ℤ) by ring, Int.add_emod_right]
  rw [h1, h2]

/-- Every affine simple reflection belongs to the affine symmetric subgroup
`affineSymmSubgroup n`. -/
theorem simpleRefl_mem_affineSymmSubgroup {n : ℕ} [NeZero n] (k : ℤ) (hn : 1 < n) :
    simpleRefl n k hn ∈ affineSymmSubgroup n := by
  rw [mem_affineSymmSubgroup_iff_sum_sub]
  let i₀ : Fin n := Fin.ofNat n (k % (n : ℤ)).toNat
  let i₁ : Fin n := Fin.ofNat n ((k + 1) % (n : ℤ)).toNat
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by
    have hcoe := congrArg (fun j : Fin n ↦ (j : ℤ)) h
    rw [show (i₀ : ℤ) = k % (n : ℤ) from coe_fin_ofNat_emod_toNat k,
      show (i₁ : ℤ) = (k + 1) % (n : ℤ) from coe_fin_ofNat_emod_toNat (k + 1)] at hcoe
    exact (emod_add_one_ne_emod hn k) hcoe.symm
  have hterm (i : Fin n) :
      simpleRefl n k hn (i : ℤ) - (i : ℤ) =
        if i = i₀ then 1 else if i = i₁ then -1 else 0 := by
    have hmod_eq (r : ℤ) :
        (i : ℤ) % (n : ℤ) = r % (n : ℤ) ↔ i = Fin.ofNat n (r % (n : ℤ)).toNat := by
      have hi : (i : ℤ) % (n : ℤ) = (i : ℤ) :=
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
      refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ?_⟩
      · rw [← Int.ofNat_inj, coe_fin_ofNat_emod_toNat, ← h, hi]
      · rw [h, coe_fin_ofNat_emod_toNat, Int.emod_emod]
    rw [simpleRefl_def]
    simp only [hmod_eq k, hmod_eq (k + 1)]
    change (if i = i₀ then (i : ℤ) + 1 else if i = i₁ then (i : ℤ) - 1 else (i : ℤ)) -
        (i : ℤ) =
      if i = i₀ then 1 else if i = i₁ then -1 else 0
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
  have hs0 : (Finset.univ.filter fun x : Fin n ↦ x = i₀) = {i₀} := by ext x; simp
  have hs1 :
      ((Finset.univ.filter fun x : Fin n ↦ ¬x = i₀).filter fun x : Fin n ↦ x = i₁) = {i₁} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hi_ne.symm, h⟩⟩
  rw [hs0, hs1, Finset.card_singleton, Finset.card_singleton]; simp

end SimpleRefl

section StarAut

variable {n : ℕ} [NeZero n]

/-- The Cartan $*$-involution on `AffinePerm n`, sending
`permHom w.finitePart * translation w.shiftVec` to
`permHom w.finitePart * translation (-w.shiftVec)`. -/
def starAut : MulAut (AffinePerm n) where
  toFun w := permHom w.finitePart * translation (-w.shiftVec)
  invFun w := permHom w.finitePart * translation (-w.shiftVec)
  left_inv w := by
    dsimp only; apply ext_finitePart_shiftVec <;> [simp; (funext j; simp [shiftVec_mul])]
  right_inv w := by
    dsimp only; apply ext_finitePart_shiftVec <;> [simp; (funext j; simp [shiftVec_mul])]
  map_mul' u v := by
    apply ext_finitePart_shiftVec
    · simp
    · funext j; simp [shiftVec_mul]; ring

/-- Definitional unfolding of `AffinePerm.starAut`. -/
theorem starAut_def (w : AffinePerm n) :
    w.starAut = permHom w.finitePart * translation (-w.shiftVec) :=
  rfl

/-- `AffinePerm.starAut` is an involution. -/
@[simp, grind =]
theorem starAut_starAut (w : AffinePerm n) : w.starAut.starAut = w :=
  (starAut (n := n)).left_inv w

/-- `AffinePerm.starAut` is its own inverse automorphism. -/
@[simp, grind =]
theorem starAut_symm : (starAut (n := n)).symm = starAut :=
  rfl

/-- `AffinePerm.starAut` preserves the finite permutation part. -/
@[simp, grind =]
theorem starAut_finitePart (w : AffinePerm n) : w.starAut.finitePart = w.finitePart := by
  simp [starAut_def]

/-- `AffinePerm.starAut` negates the shift vector. -/
@[simp, grind =]
theorem starAut_shiftVec (w : AffinePerm n) : w.starAut.shiftVec = -w.shiftVec := by
  funext j; simp [starAut_def, shiftVec_mul]

/-- `AffinePerm.starAut` fixes `permHom σ`. -/
@[simp]
theorem starAut_permHom (σ : Equiv.Perm (Fin n)) : (permHom σ).starAut = permHom σ := by
  rw [starAut_def, finitePart_permHom, shiftVec_permHom, neg_zero, translation_zero, mul_one]

/-- `AffinePerm.starAut` inverts `translation c`. -/
@[simp]
theorem starAut_translation (c : Fin n → ℤ) :
    (translation c).starAut = (translation c)⁻¹ := by
  rw [starAut_def, finitePart_translation, map_one, one_mul, shiftVec_translation, translation_neg]

end StarAut

section LoopEmbedding

variable {n : ℕ} [NeZero n]

/-- Monomial embedding of `AffinePerm n` into the algebraic loop group `LoopGL (Fin n) R`,
sending `w` to `permutationGL w.finitePart * GeneralLinearGroup.diagonal` composed with
`singleUnit R ∘ w.shiftVec`. -/
noncomputable def toLoopGL (R : Type*) [CommRing R] : AffinePerm n →* LoopGL (Fin n) R where
  toFun w :=
    TauCeti.permutationGL w.finitePart *
      Matrix.GeneralLinearGroup.diagonal (fun j ↦ LaurentSeries.singleUnit R (w.shiftVec j))
  map_one' := by simp [LaurentSeries.singleUnit_zero]
  map_mul' u v := by
    simp only [map_mul, shiftVec_mul, LaurentSeries.singleUnit_add]
    have hdiag :
        Matrix.GeneralLinearGroup.diagonal (fun j ↦
          LaurentSeries.singleUnit R (u.shiftVec (v.finitePart j)) *
            LaurentSeries.singleUnit R (v.shiftVec j)) =
          Matrix.GeneralLinearGroup.diagonal
              (fun j ↦ LaurentSeries.singleUnit R (u.shiftVec (v.finitePart j))) *
            Matrix.GeneralLinearGroup.diagonal
              (fun j ↦ LaurentSeries.singleUnit R (v.shiftVec j)) :=
      map_mul Matrix.GeneralLinearGroup.diagonal
        (fun j ↦ LaurentSeries.singleUnit R (u.shiftVec (v.finitePart j)))
        (fun j ↦ LaurentSeries.singleUnit R (v.shiftVec j))
    rw [hdiag, mul_assoc (TauCeti.permutationGL u.finitePart),
      ← mul_assoc (TauCeti.permutationGL v.finitePart),
      ← TauCeti.diagGL_mul_permutationGL
        (t := fun j ↦ LaurentSeries.singleUnit R (u.shiftVec j)) v.finitePart]
    group

/-- Definitional formula for `AffinePerm.toLoopGL`. -/
theorem toLoopGL_def (R : Type*) [CommRing R] (w : AffinePerm n) :
    w.toLoopGL R =
      TauCeti.permutationGL w.finitePart *
        Matrix.GeneralLinearGroup.diagonal (fun j ↦ LaurentSeries.singleUnit R (w.shiftVec j)) :=
  rfl

/-- Matrix-entry evaluation of `w.toLoopGL R`. -/
@[simp, grind =]
theorem coe_toLoopGL_apply (R : Type*) [CommRing R] (w : AffinePerm n) (i j : Fin n) :
    ((w.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R)) i j) =
      if w.finitePart j = i then single (w.shiftVec j) (1 : R) else 0 := by
  rw [toLoopGL_def, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.mul_diagonal,
    TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply]
  simp only [Pi.single_apply, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm,
    LaurentSeries.val_singleUnit]
  split_ifs <;> simp

/-- Image of `permHom σ` under `toLoopGL R` is `TauCeti.permutationGL σ`. -/
@[simp]
theorem toLoopGL_permHom (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) :
    (permHom σ).toLoopGL R = TauCeti.permutationGL σ := by
  rw [toLoopGL_def, finitePart_permHom, shiftVec_permHom]
  simp [LaurentSeries.singleUnit_zero]

/-- Image of `translation c` under `toLoopGL R` is `Matrix.GeneralLinearGroup.diagonal` of
monomial units. -/
@[simp]
theorem toLoopGL_translation (R : Type*) [CommRing R] (c : Fin n → ℤ) :
    (translation c).toLoopGL R =
      Matrix.GeneralLinearGroup.diagonal (fun j ↦ LaurentSeries.singleUnit R (c j)) := by
  rw [toLoopGL_def, finitePart_translation, shiftVec_translation]; simp

/-- Over a nontrivial commutative ring $R$, `AffinePerm.toLoopGL R` is injective. -/
theorem toLoopGL_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (toLoopGL (n := n) R) := by
  intro u v huv
  have hcol (j : Fin n) : u.finitePart j = v.finitePart j ∧ u.shiftVec j = v.shiftVec j := by
    have hentry := congrArg (fun g : LoopGL (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) (LaurentSeries R)) (u.finitePart j) j) huv
    rw [coe_toLoopGL_apply, coe_toLoopGL_apply] at hentry
    simp only [↓reduceIte] at hentry
    split_ifs at hentry with hfin
    · refine ⟨hfin.symm, ?_⟩
      have hc := congrArg (fun f : LaurentSeries R ↦ f.coeff (u.shiftVec j)) hentry
      rw [coeff_single_same] at hc
      by_contra hne
      rw [coeff_single_of_ne hne] at hc; exact one_ne_zero hc
    · have hc := congrArg (fun f : LaurentSeries R ↦ f.coeff (u.shiftVec j)) hentry
      rw [coeff_single_same, coeff_zero] at hc; exact (one_ne_zero hc).elim
  refine ext_finitePart_shiftVec (Equiv.ext fun j ↦ (hcol j).1) (funext fun j ↦ (hcol j).2)

/-- Determinant of the affine permutation matrix `w.toLoopGL R` in `LaurentSeries R`. -/
theorem det_toLoopGL (R : Type*) [CommRing R] (w : AffinePerm n) :
    (w.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R)).det =
      (Equiv.Perm.sign w.finitePart : LaurentSeries R) *
        single (∑ j : Fin n, w.shiftVec j) (1 : R) := by
  rw [toLoopGL_def, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, TauCeti.permutationGL_coe,
    Matrix.det_permutation, Equiv.Perm.sign_inv, Matrix.GeneralLinearGroup.coe_diagonal_apply,
    Matrix.det_diagonal]
  congr 1
  simp_rw [LaurentSeries.val_singleUnit]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [single_zero_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, single_mul_single, one_mul]

/-- `Matrix.GeneralLinearGroup.inverseTranspose` on `w.toLoopGL R` computes `w.starAut.toLoopGL R`.
-/
@[simp, grind =]
theorem inverseTranspose_toLoopGL (R : Type*) [CommRing R] (w : AffinePerm n) :
    Matrix.GeneralLinearGroup.inverseTranspose (w.toLoopGL R) = w.starAut.toLoopGL R := by
  rw [toLoopGL_def, toLoopGL_def, map_mul, TauCeti.inverseTranspose_permutationGL,
    TauCeti.inverseTranspose_diagGL, starAut_finitePart, starAut_shiftVec]
  congr 2; funext j; simp [LaurentSeries.inv_singleUnit]

/-- Over a nontrivial commutative ring $R$, the affine permutation matrix `w.toLoopGL R` is
symmetric if and only if `w.starAut = w⁻¹`. -/
theorem isSymm_toLoopGL_iff {R : Type*} [CommRing R] [Nontrivial R] (w : AffinePerm n) :
    (w.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R)).IsSymm ↔ w.starAut = w⁻¹ := by
  rw [Matrix.IsSymm]
  have hcoe : (w.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R))ᵀ =
      ((w⁻¹.starAut.toLoopGL R : LoopGL (Fin n) R) :
        Matrix (Fin n) (Fin n) (LaurentSeries R)) := by
    rw [← inverseTranspose_toLoopGL, Matrix.GeneralLinearGroup.coe_inverseTranspose, map_inv,
      inv_inv]
  rw [hcoe, ← Units.ext_iff, (toLoopGL_injective R).eq_iff, map_inv, inv_eq_iff_eq_inv]

end LoopEmbedding

end AffinePerm

end AffinePermGroup

section OppositeIwahoriAndBruhat

variable {m : Type*} [Fintype m] [LinearOrder m] {R : Type*} [CommRing R]

private theorem map_inverseTranspose_eq {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (g : Matrix.GeneralLinearGroup m A) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.inverseTranspose g) =
      Matrix.GeneralLinearGroup.inverseTranspose (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← map_inv, Matrix.transpose_map]

private theorem inverseTranspose_mem_arcGL_iff {g : LoopGL m R} :
    Matrix.GeneralLinearGroup.inverseTranspose g ∈ arcGL m R ↔ g ∈ arcGL m R := by
  constructor
  · intro hg; obtain ⟨g₀, hg₀⟩ := mem_arcGL_iff.mp hg
    refine mem_arcGL_iff.mpr ⟨Matrix.GeneralLinearGroup.inverseTranspose g₀, ?_⟩
    rw [map_inverseTranspose_eq, hg₀, Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
  · intro hg; obtain ⟨g₀, hg₀⟩ := mem_arcGL_iff.mp hg
    refine mem_arcGL_iff.mpr ⟨Matrix.GeneralLinearGroup.inverseTranspose g₀, ?_⟩
    rw [map_inverseTranspose_eq, hg₀]

private theorem arcEvalHom_inverseTranspose {g : LoopGL m R} (hg : g ∈ arcGL m R)
    (hg' : Matrix.GeneralLinearGroup.inverseTranspose g ∈ arcGL m R :=
      inverseTranspose_mem_arcGL_iff.mpr hg) :
    arcEvalHom ⟨Matrix.GeneralLinearGroup.inverseTranspose g, hg'⟩ =
      Matrix.GeneralLinearGroup.inverseTranspose (arcEvalHom ⟨g, hg⟩) := by
  obtain ⟨g₀, hg₀⟩ := mem_arcGL_iff.mp hg
  have h1 : (⟨Matrix.GeneralLinearGroup.inverseTranspose g, hg'⟩ : arcGL m R) =
      arcMulEquiv (Matrix.GeneralLinearGroup.inverseTranspose g₀) := by
    apply Subtype.ext
    change Matrix.GeneralLinearGroup.inverseTranspose g =
      Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries R) (LaurentSeries R))
        (Matrix.GeneralLinearGroup.inverseTranspose g₀)
    rw [map_inverseTranspose_eq, hg₀]
  have h2 : (⟨g, hg⟩ : arcGL m R) = arcMulEquiv g₀ := Subtype.ext hg₀.symm
  rw [h1, h2, arcEvalHom_arcMulEquiv, arcEvalHom_arcMulEquiv, map_inverseTranspose_eq]

variable (m R) in
/-- Opposite (lower-triangular) Iwahori subgroup $\mathcal{I}_m^-(R) \le
\mathrm{L}^+\mathrm{GL}_m(R)$, consisting of arc matrices whose constant term at $t = 0$ is lower
triangular. -/
noncomputable def iwahoriOppSubgroup : Subgroup (LoopGL m R) :=
  parahoricSubgroup
    ((TauCeti.upperTriangularGroup m R).comap
      Matrix.GeneralLinearGroup.inverseTranspose.toMonoidHom)

variable (m R) in
/-- Definitional unfolding of `iwahoriOppSubgroup`. -/
theorem iwahoriOppSubgroup_def :
    iwahoriOppSubgroup m R =
      parahoricSubgroup
        ((TauCeti.upperTriangularGroup m R).comap
          Matrix.GeneralLinearGroup.inverseTranspose.toMonoidHom) :=
  rfl

/-- Membership characterization for `iwahoriOppSubgroup`: $g \in \mathcal{I}_m^-(R)$ iff
$g \in \mathrm{L}^+\mathrm{GL}_m(R)$ and $(\mathrm{ev}_{m, R}(g))^\top$ is upper triangular. -/
@[grind =]
theorem mem_iwahoriOppSubgroup_iff {g : LoopGL m R} :
    g ∈ iwahoriOppSubgroup m R ↔
      ∃ hg : g ∈ arcGL m R, (arcEvalHom ⟨g, hg⟩ : Matrix m m R)ᵀ.IsUpperTriangular := by
  rw [iwahoriOppSubgroup_def, mem_parahoricSubgroup_iff]
  refine exists_congr fun hg ↦ ?_
  rw [Subgroup.mem_comap, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    ← Subgroup.inv_mem_iff, TauCeti.UpperTriangularGroup.mem_iff, ← map_inv,
    Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]

variable (m R) in
/-- Every element of `iwahoriOppSubgroup m R` lies in `arcGL m R`. -/
theorem iwahoriOppSubgroup_le_arcGL : iwahoriOppSubgroup m R ≤ arcGL m R :=
  parahoricSubgroup_le_arcGL _

/-- `Matrix.GeneralLinearGroup.inverseTranspose g` lies in `iwahoriOppSubgroup m R` iff `g` lies in
`iwahoriSubgroup m R`. -/
theorem inverseTranspose_mem_iwahoriOppSubgroup_iff (g : LoopGL m R) :
    Matrix.GeneralLinearGroup.inverseTranspose g ∈ iwahoriOppSubgroup m R ↔
      g ∈ iwahoriSubgroup m R := by
  rw [mem_iwahoriOppSubgroup_iff, mem_iwahoriSubgroup_iff]
  constructor
  · rintro ⟨hg', htri⟩
    have hg : g ∈ arcGL m R := inverseTranspose_mem_arcGL_iff.mp hg'
    refine ⟨hg, ?_⟩
    rw [arcEvalHom_inverseTranspose hg hg', Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_transpose] at htri
    exact TauCeti.UpperTriangularGroup.mem_iff.mp
      ((Subgroup.inv_mem_iff (TauCeti.upperTriangularGroup m R)).1
        (TauCeti.UpperTriangularGroup.mem_iff.mpr htri))
  · rintro ⟨hg, htri⟩
    have hg' : Matrix.GeneralLinearGroup.inverseTranspose g ∈ arcGL m R :=
      inverseTranspose_mem_arcGL_iff.mpr hg
    refine ⟨hg', ?_⟩
    rw [arcEvalHom_inverseTranspose hg hg', Matrix.GeneralLinearGroup.coe_inverseTranspose,
      Matrix.transpose_transpose]
    exact TauCeti.UpperTriangularGroup.mem_iff.mp
      ((TauCeti.upperTriangularGroup m R).inv_mem (TauCeti.UpperTriangularGroup.mem_iff.mpr htri))

/-- The transpose `(Matrix.GeneralLinearGroup.transposeMulEquiv m g).unop` lies in
`iwahoriOppSubgroup m R` iff `g ∈ iwahoriSubgroup m R`. -/
theorem transpose_mem_iwahoriOppSubgroup_iff (g : LoopGL m R) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv m g).unop ∈ iwahoriOppSubgroup m R ↔
      g ∈ iwahoriSubgroup m R := by
  have heq : (Matrix.GeneralLinearGroup.transposeMulEquiv m g).unop =
      Matrix.GeneralLinearGroup.inverseTranspose g⁻¹ := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv,
      Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv]
  rw [heq, inverseTranspose_mem_iwahoriOppSubgroup_iff, Subgroup.inv_mem_iff]

private theorem coeff_eq_zero_of_mem_arcGL_of_lt {g : LoopGL m R} (hg : g ∈ arcGL m R)
    (i j : m) {k : ℤ} (hk : k < 0) :
    ((g : Matrix m m (LaurentSeries R)) i j).coeff k = 0 := by
  obtain ⟨g₀, hg₀⟩ := mem_arcGL_iff.mp hg
  have hentry : (g : Matrix m m (LaurentSeries R)) i j =
      algebraMap (PowerSeries R) (LaurentSeries R) (g₀ i j) := by
    rw [← hg₀, Matrix.GeneralLinearGroup.map_apply]
  rw [hentry]; change (HahnSeries.ofPowerSeries ℤ R (g₀ i j)).coeff k = 0
  simp [PowerSeries.coeff_coe, hk]

private theorem coeff_zero_eq_zero_of_mem_iwahoriSubgroup {g : LoopGL m R}
    (hg : g ∈ iwahoriSubgroup m R) {i j : m} (hji : j < i) :
    ((g : Matrix m m (LaurentSeries R)) i j).coeff 0 = 0 := by
  obtain ⟨harc, htri⟩ := (mem_iwahoriSubgroup_iff).mp hg
  rw [← coe_arcEvalHom_apply ⟨g, harc⟩ i j]; exact htri hji

private theorem isUnit_coeff_zero_diag_of_mem_iwahoriOpp {g : LoopGL m R}
    (hg : g ∈ iwahoriOppSubgroup m R) (i : m) :
    IsUnit (((g : Matrix m m (LaurentSeries R)) i i).coeff 0) := by
  have hinv_it : Matrix.GeneralLinearGroup.inverseTranspose g⁻¹ ∈ iwahoriSubgroup m R := by
    rw [← inverseTranspose_mem_iwahoriOppSubgroup_iff,
      Matrix.GeneralLinearGroup.inverseTranspose_inverseTranspose]
    exact (iwahoriOppSubgroup m R).inv_mem hg
  have hdiag := iwahoriDiagHom_apply_val ⟨_, hinv_it⟩ i
  have hentry :
      ((Matrix.GeneralLinearGroup.inverseTranspose g⁻¹ : LoopGL m R) :
          Matrix m m (LaurentSeries R)) i i =
        (g : Matrix m m (LaurentSeries R)) i i := by
    rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, inv_inv, Matrix.transpose_apply]
  rw [hentry] at hdiag; rw [← hdiag]; exact Units.isUnit _

private theorem entry_mul_inv_toLoopGL {n : ℕ} [NeZero n] (g : LoopGL (Fin n) R)
    (w w' : AffinePerm n) (s : Fin n) :
    ((w'.toLoopGL R * g * (w.toLoopGL R)⁻¹ : LoopGL (Fin n) R) :
        Matrix (Fin n) (Fin n) (LaurentSeries R)) (w.finitePart s) (w.finitePart s) =
      single (w'.shiftVec ((w'.finitePart⁻¹ * w.finitePart) s) - w.shiftVec s) (1 : R) *
        (g : Matrix (Fin n) (Fin n) (LaurentSeries R))
          ((w'.finitePart⁻¹ * w.finitePart) s) s := by
  let σ : Equiv.Perm (Fin n) := w.finitePart
  let τ : Equiv.Perm (Fin n) := w'.finitePart
  let π : Equiv.Perm (Fin n) := τ⁻¹ * σ
  have hwinv (l : Fin n) :
      (((w.toLoopGL R)⁻¹ : LoopGL (Fin n) R) :
          Matrix (Fin n) (Fin n) (LaurentSeries R)) l (σ s) =
        if s = l then single (-w.shiftVec s) (1 : R) else 0 := by
    rw [← map_inv (AffinePerm.toLoopGL R) w, AffinePerm.coe_toLoopGL_apply,
      AffinePerm.finitePart_inv, show w.finitePart⁻¹ (σ s) = s by simp [σ],
      AffinePerm.shiftVec_inv_finitePart]
  have hgw (k : Fin n) :
      ((g * (w.toLoopGL R)⁻¹ : LoopGL (Fin n) R) :
          Matrix (Fin n) (Fin n) (LaurentSeries R)) k (σ s) =
        (g : Matrix (Fin n) (Fin n) (LaurentSeries R)) k s * single (-w.shiftVec s) (1 : R) := by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
    refine (Finset.sum_eq_single s ?_ ?_).trans ?_
    · intro l _ hls; rw [hwinv l]; simp [hls.symm]
    · intro hs; exact (hs (Finset.mem_univ s)).elim
    · rw [hwinv s]; simp
  rw [mul_assoc, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  refine (Finset.sum_eq_single (π s) ?_ ?_).trans ?_
  · intro k _ hk
    have hτ : w'.finitePart k ≠ σ s := fun h ↦
      hk (by simpa [π, σ, τ] using congrArg (fun x ↦ τ⁻¹ x) h)
    rw [AffinePerm.coe_toLoopGL_apply]; simp [hτ, σ]
  · intro h; exact (h (Finset.mem_univ (π s))).elim
  · have hτ : w'.finitePart (π s) = w.finitePart s := by simp [π, σ, τ]
    rw [AffinePerm.coe_toLoopGL_apply, hgw (π s)]
    simp only [hτ, ↓reduceIte]
    rw [mul_comm ((g : Matrix (Fin n) (Fin n) (LaurentSeries R)) (π s) s), ← mul_assoc,
      single_mul_single, one_mul, ← sub_eq_add_neg, mul_comm]

private theorem shiftVec_le_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq [Nontrivial R]
    {n : ℕ} [NeZero n] {bOpp b : LoopGL (Fin n) R}
    (hbOpp : bOpp ∈ iwahoriOppSubgroup (Fin n) R) (hb : b ∈ iwahoriSubgroup (Fin n) R)
    {w w' : AffinePerm n} (heq : bOpp * w.toLoopGL R * b = w'.toLoopGL R) (s : Fin n) :
    w'.shiftVec ((w'.finitePart⁻¹ * w.finitePart) s) ≤ w.shiftVec s := by
  have hb_inv_arc : b⁻¹ ∈ arcGL (Fin n) R :=
    iwahoriSubgroup_le_arcGL (Fin n) R ((iwahoriSubgroup (Fin n) R).inv_mem hb)
  have hrel : bOpp = w'.toLoopGL R * b⁻¹ * (w.toLoopGL R)⁻¹ := by rw [← heq]; group
  have hentry := congrArg (fun g : LoopGL (Fin n) R ↦
    (g : Matrix (Fin n) (Fin n) (LaurentSeries R)) (w.finitePart s) (w.finitePart s)) hrel
  rw [entry_mul_inv_toLoopGL b⁻¹ w w' s] at hentry
  have hcoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff 0) hentry
  rw [coeff_single_mul, one_mul, zero_sub, neg_sub] at hcoeff
  have hne : ((bOpp : Matrix (Fin n) (Fin n) (LaurentSeries R))
      (w.finitePart s) (w.finitePart s)).coeff 0 ≠ 0 :=
    (isUnit_coeff_zero_diag_of_mem_iwahoriOpp hbOpp (w.finitePart s)).ne_zero
  by_contra hlt; push Not at hlt
  have hzero := coeff_eq_zero_of_mem_arcGL_of_lt hb_inv_arc
    ((w'.finitePart⁻¹ * w.finitePart) s) s
    (by omega : w.shiftVec s - w'.shiftVec ((w'.finitePart⁻¹ * w.finitePart) s) < 0)
  exact hne (hcoeff.trans hzero)

private theorem perm_eq_one_of_le {n : ℕ} (π : Equiv.Perm (Fin n)) (h : ∀ s : Fin n, π s ≤ s) :
    π = 1 := by
  by_contra hne
  have hstrict : ∃ s ∈ (Finset.univ : Finset (Fin n)), (π s).val < s.val := by
    have hnot : ¬ ∀ s, π s = s := fun heq ↦ hne (Equiv.ext heq)
    obtain ⟨s, hs⟩ := not_forall.mp hnot
    exact ⟨s, Finset.mem_univ _, lt_of_le_of_ne (h s) fun hval ↦ hs (Fin.ext hval)⟩
  have hsum : ∑ s : Fin n, (π s).val = ∑ s : Fin n, s.val :=
    Equiv.sum_comp π (fun s : Fin n ↦ s.val)
  have hlt : ∑ s : Fin n, (π s).val < ∑ s : Fin n, s.val :=
    Finset.sum_lt_sum (fun s _ ↦ h s) hstrict
  exact hlt.ne hsum

/-- **Opposite-Iwahori Bruhat uniqueness**: over any nontrivial commutative ring $R$ and positive
rank $n$, if $b_- \in \mathcal{I}_n^-(R)$ and $b \in \mathcal{I}_n(R)$ satisfy
$b_- \cdot w_{\mathrm{mat}} \cdot b = w'_{\mathrm{mat}}$, then $w = w'$. -/
theorem eq_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq [Nontrivial R] {n : ℕ} [NeZero n]
    {bOpp b : LoopGL (Fin n) R} (hbOpp : bOpp ∈ iwahoriOppSubgroup (Fin n) R)
    (hb : b ∈ iwahoriSubgroup (Fin n) R) {w w' : AffinePerm n}
    (heq : bOpp * w.toLoopGL R * b = w'.toLoopGL R) : w = w' := by
  let π : Equiv.Perm (Fin n) := w'.finitePart⁻¹ * w.finitePart
  have heq' : bOpp⁻¹ * w'.toLoopGL R * b⁻¹ = w.toLoopGL R := by rw [← heq]; group
  have hle1 (s : Fin n) : w'.shiftVec (π s) ≤ w.shiftVec s :=
    shiftVec_le_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq hbOpp hb heq s
  have hle2 (r : Fin n) : w.shiftVec (π⁻¹ r) ≤ w'.shiftVec r := by
    simpa [π, _root_.mul_inv_rev] using
      shiftVec_le_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq
        ((iwahoriOppSubgroup (Fin n) R).inv_mem hbOpp)
        ((iwahoriSubgroup (Fin n) R).inv_mem hb) heq' r
  have hshift_eq (s : Fin n) : w'.shiftVec (π s) = w.shiftVec s :=
    le_antisymm (hle1 s) (by simpa using hle2 (π s))
  have hb_inv_iw : b⁻¹ ∈ iwahoriSubgroup (Fin n) R := (iwahoriSubgroup (Fin n) R).inv_mem hb
  have hrel : bOpp = w'.toLoopGL R * b⁻¹ * (w.toLoopGL R)⁻¹ := by rw [← heq]; group
  have hle_perm (s : Fin n) : π s ≤ s := by
    have hentry := congrArg (fun g : LoopGL (Fin n) R ↦
      (g : Matrix (Fin n) (Fin n) (LaurentSeries R)) (w.finitePart s) (w.finitePart s)) hrel
    rw [entry_mul_inv_toLoopGL b⁻¹ w w' s, show w'.shiftVec (π s) - w.shiftVec s = 0 from
      sub_eq_zero.mpr (hshift_eq s), single_zero_one, one_mul] at hentry
    have hcoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff 0) hentry
    have hne : ((bOpp : Matrix (Fin n) (Fin n) (LaurentSeries R))
        (w.finitePart s) (w.finitePart s)).coeff 0 ≠ 0 :=
      (isUnit_coeff_zero_diag_of_mem_iwahoriOpp hbOpp (w.finitePart s)).ne_zero
    by_contra hlt
    have hzero := coeff_zero_eq_zero_of_mem_iwahoriSubgroup hb_inv_iw (lt_of_not_ge hlt)
    exact hne (hcoeff.trans hzero)
  have hπ : π = 1 := perm_eq_one_of_le π hle_perm
  have hfin : w.finitePart = w'.finitePart := (inv_mul_eq_one.mp hπ).symm
  have hshift : w.shiftVec = w'.shiftVec := by
    funext s; have hs := hshift_eq s
    rw [show π s = s from congrArg (fun e : Equiv.Perm (Fin n) ↦ e s) hπ] at hs; exact hs.symm
  exact AffinePerm.ext_finitePart_shiftVec hfin hshift

/-- **Transpose-conjugate Bruhat uniqueness**: over any nontrivial commutative ring $R$ and
positive rank $n$, if $b \in \mathcal{I}_n(R)$ satisfies
$b^\top \cdot w_{\mathrm{mat}} \cdot b = w'_{\mathrm{mat}}$, then $w = w'$. -/
theorem eq_of_transpose_mul_toLoopGL_mul_eq [Nontrivial R] {n : ℕ} [NeZero n]
    {b : LoopGL (Fin n) R} (hb : b ∈ iwahoriSubgroup (Fin n) R) {w w' : AffinePerm n}
    (heq : (b : Matrix (Fin n) (Fin n) (LaurentSeries R))ᵀ *
        (w.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R)) *
        (b : Matrix (Fin n) (Fin n) (LaurentSeries R)) =
      (w'.toLoopGL R : Matrix (Fin n) (Fin n) (LaurentSeries R))) : w = w' := by
  let bOpp : LoopGL (Fin n) R := (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) b).unop
  have hbOpp : bOpp ∈ iwahoriOppSubgroup (Fin n) R :=
    (transpose_mem_iwahoriOppSubgroup_iff b).mpr hb
  have hmul : bOpp * w.toLoopGL R * b = w'.toLoopGL R := by
    apply Units.ext; simpa [bOpp] using heq
  exact eq_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq hbOpp hb hmul

end OppositeIwahoriAndBruhat

section Witnesses

/-- Non-vacuity and separation witnesses for `AffinePerm 2`, `affineSymmSubgroup 2`, and
`AffinePerm.simpleRefl`: $s_0, s_1 \in \widetilde{S}_2$ are distinct involutions while
$\mathrm{translation}(1, 1) \notin \widetilde{S}_2$ and $\mathrm{swap}(0, 1) \notin
\widetilde{S}_2^+$. -/
theorem exists_affinePerm_fin_two_witnesses :
    let s₀ := AffinePerm.simpleRefl 2 0 (by decide : 1 < 2)
    let s₁ := AffinePerm.simpleRefl 2 1 (by decide : 1 < 2)
    s₀ ∈ affineSymmSubgroup 2 ∧ s₁ ∈ affineSymmSubgroup 2 ∧
      s₀ ≠ 1 ∧ s₁ ≠ 1 ∧ s₀ ≠ s₁ ∧
      AffinePerm.translation (n := 2) (fun _ ↦ 1) ∉ affineSymmSubgroup 2 ∧
      Equiv.swap (0 : ℤ) 1 ∉ affinePermSubgroup 2 := by
  refine ⟨AffinePerm.simpleRefl_mem_affineSymmSubgroup 0 (by decide),
    AffinePerm.simpleRefl_mem_affineSymmSubgroup 1 (by decide),
    fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrArg (fun w : AffinePerm 2 ↦ w 0) h; simp at h0
  · have h1 := congrArg (fun w : AffinePerm 2 ↦ w 1) h; simp at h1
  · have h0 := congrArg (fun w : AffinePerm 2 ↦ w 0) h
    have hs1 : AffinePerm.simpleRefl 2 1 (by decide : 1 < 2) 0 = -1 := by
      simpa using AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by decide : 1 < 2) (-1)
    rw [AffinePerm.simpleRefl_apply_self, hs1] at h0; omega
  · rw [mem_affineSymmSubgroup_iff] at h; simp at h
  · have h2 := h 0; simp [Equiv.swap_apply_def] at h2

/-- Positive and negative symmetry witnesses for `AffinePerm.isSymm_toLoopGL_iff` over `ℤ`:
`s₀ = simpleRefl 2 0` yields a symmetric Laurent matrix (`s₀.starAut = s₀⁻¹`), whereas
`s₁ = simpleRefl 2 1` is non-symmetric (`s₁.starAut ≠ s₁⁻¹`). -/
theorem exists_isSymm_toLoopGL_fin_two_int_witnesses :
    let s₀ := AffinePerm.simpleRefl 2 0 (by decide : 1 < 2)
    let s₁ := AffinePerm.simpleRefl 2 1 (by decide : 1 < 2)
    (s₀.toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)).IsSymm ∧
      s₀.starAut = s₀⁻¹ ∧
      ¬ (s₁.toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)).IsSymm ∧
      s₁.starAut ≠ s₁⁻¹ := by
  let s₀ := AffinePerm.simpleRefl 2 0 (by decide : 1 < 2)
  let s₁ := AffinePerm.simpleRefl 2 1 (by decide : 1 < 2)
  have hs₀_0 : s₀ (0 : ℤ) = 1 := AffinePerm.simpleRefl_apply_self 2 0 (by decide)
  have hs₀_1 : s₀ (1 : ℤ) = 0 := AffinePerm.simpleRefl_apply_add_one 2 0 (by decide)
  have hs₀_shift : s₀.shiftVec = 0 := by
    funext j; fin_cases j <;> simp [AffinePerm.shiftVec_def, hs₀_0, hs₀_1]
  have hs₀_star : s₀.starAut = s₀⁻¹ := by
    rw [AffinePerm.simpleRefl_inv]
    apply AffinePerm.ext_finitePart_shiftVec <;> simp [s₀, hs₀_shift]
  have hs₁_0 : s₁ (0 : ℤ) = -1 := by
    simpa using AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by decide : 1 < 2) (-1)
  have hs₁_shift0 : s₁.shiftVec 0 = -1 := by simp [AffinePerm.shiftVec_def, hs₁_0]
  have hs₁_ne : s₁.starAut ≠ s₁⁻¹ := by
    intro h
    have h0 := congrArg (fun w : AffinePerm 2 ↦ w.shiftVec 0) h
    rw [AffinePerm.starAut_shiftVec, Pi.neg_apply, AffinePerm.simpleRefl_inv, hs₁_shift0] at h0
    omega
  refine ⟨(AffinePerm.isSymm_toLoopGL_iff s₀).mpr hs₀_star, hs₀_star, ?_, hs₁_ne⟩
  rw [AffinePerm.isSymm_toLoopGL_iff]; exact hs₁_ne

/-- Separation witnesses for `iwahoriOppSubgroup (Fin 2) ℤ` against `iwahoriSubgroup (Fin 2) ℤ`
and `arcGL (Fin 2) ℤ`, together with a non-identity active witness for
`eq_of_transpose_mul_toLoopGL_mul_eq`. -/
theorem exists_iwahoriOppSubgroup_fin_two_int_witnesses :
    let bLower : LoopGL (Fin 2) ℤ :=
      (arcSectionHom (TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ)) :
        LoopGL (Fin 2) ℤ)
    let bUpper : LoopGL (Fin 2) ℤ :=
      (arcSectionHom (TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)) :
        LoopGL (Fin 2) ℤ)
    let dSign : LoopGL (Fin 2) ℤ :=
      (arcSectionHom (Matrix.GeneralLinearGroup.diagonal fun i : Fin 2 ↦
        if i = 0 then (1 : ℤˣ) else -1) : LoopGL (Fin 2) ℤ)
    bLower ∈ iwahoriOppSubgroup (Fin 2) ℤ ∧
      bLower ∉ iwahoriSubgroup (Fin 2) ℤ ∧
      bUpper ∈ iwahoriSubgroup (Fin 2) ℤ ∧
      bUpper ∉ iwahoriOppSubgroup (Fin 2) ℤ ∧
      iwahoriOppSubgroup (Fin 2) ℤ ≠ iwahoriSubgroup (Fin 2) ℤ ∧
      iwahoriOppSubgroup (Fin 2) ℤ ≠ arcGL (Fin 2) ℤ ∧
      dSign ≠ 1 ∧
      dSign ∈ iwahoriSubgroup (Fin 2) ℤ ∧
      (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ))ᵀ *
        ((1 : AffinePerm 2).toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) *
        (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) =
          ((1 : AffinePerm 2).toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) := by
  let tLow := TauCeti.transvectionUnit (by decide : (1 : Fin 2) ≠ 0) (1 : ℤ)
  let tUp := TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ)
  let d0 := Matrix.GeneralLinearGroup.diagonal fun i : Fin 2 ↦ if i = 0 then (1 : ℤˣ) else -1
  let bLower : LoopGL (Fin 2) ℤ := (arcSectionHom tLow : LoopGL (Fin 2) ℤ)
  let bUpper : LoopGL (Fin 2) ℤ := (arcSectionHom tUp : LoopGL (Fin 2) ℤ)
  let dSign : LoopGL (Fin 2) ℤ := (arcSectionHom d0 : LoopGL (Fin 2) ℤ)
  have hbLow_opp : bLower ∈ iwahoriOppSubgroup (Fin 2) ℤ := by
    rw [mem_iwahoriOppSubgroup_iff]
    refine ⟨(arcSectionHom tLow).property, ?_⟩
    have heval : arcEvalHom ⟨bLower, (arcSectionHom tLow).property⟩ = tLow :=
      arcEvalHom_arcSectionHom tLow
    rw [heval]
    intro i j hji; fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hji).elim
    · exact (by decide : ¬((1 : Fin 2) < 0)).elim hji
    · simp [tLow, Matrix.transvection]
    · exact (lt_irrefl _ hji).elim
  have hbLow_not_iw : bLower ∉ iwahoriSubgroup (Fin 2) ℤ := by
    rw [mem_iwahoriSubgroup_iff]; rintro ⟨harc, htri⟩
    have heval : arcEvalHom ⟨bLower, harc⟩ = tLow := arcEvalHom_arcSectionHom tLow
    rw [heval] at htri
    have hzero := htri (by decide : (0 : Fin 2) < 1)
    simp [tLow] at hzero
  have hbUp_iw : bUpper ∈ iwahoriSubgroup (Fin 2) ℤ := by
    rw [mem_iwahoriSubgroup_iff]
    refine ⟨(arcSectionHom tUp).property, ?_⟩
    have heval : arcEvalHom ⟨bUpper, (arcSectionHom tUp).property⟩ = tUp :=
      arcEvalHom_arcSectionHom tUp
    rw [heval]
    intro i j hji; fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hji).elim
    · exact (by decide : ¬((1 : Fin 2) < 0)).elim hji
    · simp [tUp, Matrix.transvection]
    · exact (lt_irrefl _ hji).elim
  have hbUp_not_opp : bUpper ∉ iwahoriOppSubgroup (Fin 2) ℤ := by
    rw [mem_iwahoriOppSubgroup_iff]; rintro ⟨harc, htri⟩
    have heval : arcEvalHom ⟨bUpper, harc⟩ = tUp := arcEvalHom_arcSectionHom tUp
    rw [heval] at htri
    have hzero := htri (by decide : (0 : Fin 2) < 1)
    simp [tUp, Matrix.transvection] at hzero
  have hd_ne : dSign ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun g : LoopGL (Fin 2) ℤ ↦
      ((g : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) 1 1).coeff 0) h
    have heval : arcEvalHom ⟨dSign, (arcSectionHom d0).property⟩ = d0 := arcEvalHom_arcSectionHom d0
    have hd0 : ((dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) 1 1).coeff 0 = -1 := by
      rw [← coe_arcEvalHom_apply ⟨dSign, (arcSectionHom d0).property⟩ 1 1, heval]; simp [d0]
    rw [hd0] at h1; simp at h1
  have hd_iw : dSign ∈ iwahoriSubgroup (Fin 2) ℤ := by
    rw [mem_iwahoriSubgroup_iff]
    refine ⟨(arcSectionHom d0).property, ?_⟩
    have heval : arcEvalHom ⟨dSign, (arcSectionHom d0).property⟩ = d0 := arcEvalHom_arcSectionHom d0
    rw [heval]; intro i j hji
    have hij : i ≠ j := ne_of_gt hji
    simp [d0, hij]
  have hd_eq :
      (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ))ᵀ *
        ((1 : AffinePerm 2).toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) *
        (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) =
          ((1 : AffinePerm 2).toLoopGL ℤ : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) := by
    rw [map_one]
    simp only [Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]
    have hsym : dSign * dSign = 1 := by
      change (arcSectionHom d0 : LoopGL (Fin 2) ℤ) * (arcSectionHom d0 : LoopGL (Fin 2) ℤ) = 1
      rw [← Subgroup.coe_mul, ← map_mul]
      have hd0sq : d0 * d0 = 1 := by
        apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [d0]
      rw [hd0sq, map_one, OneMemClass.coe_one]
    have htr : (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ))ᵀ =
        (dSign : Matrix (Fin 2) (Fin 2) (LaurentSeries ℤ)) := by
      ext i j; rw [Matrix.transpose_apply]
      have he : dSign =
          Matrix.GeneralLinearGroup.map (algebraMap (PowerSeries ℤ) (LaurentSeries ℤ))
            (Matrix.GeneralLinearGroup.map PowerSeries.C d0) := rfl
      rw [he, Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.coe_diagonal_apply]
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Ne.symm]
    rw [htr]; exact congrArg Units.val hsym
  refine ⟨hbLow_opp, hbLow_not_iw, hbUp_iw, hbUp_not_opp, ?_, ?_, hd_ne, hd_iw, hd_eq⟩
  · intro heq; exact hbLow_not_iw (heq ▸ hbLow_opp)
  · intro heq; exact hbUp_not_opp (heq.symm ▸ (arcSectionHom tUp).property)

/-- Sharpness witness showing `[Nontrivial R]` is essential in `AffinePerm.toLoopGL_injective`,
`AffinePerm.isSymm_toLoopGL_iff`, `eq_of_iwahoriOpp_mul_toLoopGL_mul_iwahori_eq`, and
`eq_of_transpose_mul_toLoopGL_mul_eq`: over `ZMod 1`, distinct affine permutations collapse to the
same loop matrix and every loop matrix is trivially symmetric. -/
theorem exists_zmod_one_sharpness_witness :
    let s₀ := AffinePerm.simpleRefl 2 0 (by decide : 1 < 2)
    let s₁ := AffinePerm.simpleRefl 2 1 (by decide : 1 < 2)
    (1 : AffinePerm 2) ≠ s₀ ∧
      (1 : LoopGL (Fin 2) (ZMod 1)) * (1 : AffinePerm 2).toLoopGL (ZMod 1) * 1 =
        s₀.toLoopGL (ZMod 1) ∧
      ¬ Function.Injective (AffinePerm.toLoopGL (n := 2) (ZMod 1)) ∧
      (s₁.toLoopGL (ZMod 1) : Matrix (Fin 2) (Fin 2) (LaurentSeries (ZMod 1))).IsSymm ∧
      s₁.starAut ≠ s₁⁻¹ := by
  let s₀ := AffinePerm.simpleRefl 2 0 (by decide : 1 < 2)
  let s₁ := AffinePerm.simpleRefl 2 1 (by decide : 1 < 2)
  have h1s₀ : (1 : AffinePerm 2) ≠ s₀ := fun h ↦ by
    have h0 := congrArg (fun w : AffinePerm 2 ↦ w 0) h; simp [s₀] at h0
  have hs₁_ne : s₁.starAut ≠ s₁⁻¹ := by
    intro h
    have h0 := congrArg (fun w : AffinePerm 2 ↦ w.shiftVec 0) h
    have hval : s₁ (0 : ℤ) = -1 := by
      simpa using AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (by decide : 1 < 2) (-1)
    have hsv : s₁.shiftVec 0 = -1 := by simp [s₁, AffinePerm.shiftVec_def, hval]
    rw [AffinePerm.starAut_shiftVec, Pi.neg_apply, AffinePerm.simpleRefl_inv, hsv] at h0; omega
  refine ⟨h1s₀, Subsingleton.elim _ _, fun hinj ↦ h1s₀ (hinj (Subsingleton.elim _ _)), ?_, hs₁_ne⟩
  ext i j; exact Subsingleton.elim _ _

end Witnesses

end AlgebraicGeometry.Parahoric
