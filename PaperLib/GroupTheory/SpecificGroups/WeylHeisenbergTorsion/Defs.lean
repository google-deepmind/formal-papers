module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher Odd-Prime Torsion Weyl--Heisenberg Groups: Definitions and Torsion Factorization

Concrete matrix realization of the higher odd-prime torsion Weyl--Heisenberg groups
$E_n(p^m) \le \mathrm{SU}((\mathbb{Z}/p\mathbb{Z})^n, \mathbb{C})$ and their affine extraspecial
subgroup $E_n^+ \le E_n(p^m)$, together with the central $p$-torsion element $J = \omega_p I$,
the exact characterization of $p$-torsion $E_n(p^m)_{(p)}$, and the commuting-pair factorization
lemma.

## Main declarations

- `WeylHeisenberg.rootOfUnity`, `WeylHeisenberg.embedPhase`, `WeylHeisenberg.diagPhase`,
  `WeylHeisenberg.shiftMatrix`, `WeylHeisenberg.factorMatrix`, `WeylHeisenberg.toSU`.
- `WeylHeisenberg.WeylHeisenbergMod`, `WeylHeisenberg.WeylHeisenbergPlus`,
  `WeylHeisenberg.mkMod`, `WeylHeisenberg.mkPlus`, `WeylHeisenberg.weylHeisenbergPlus_le_mod`,
  `WeylHeisenberg.centralJ`, `WeylHeisenberg.centralJPlus`, `WeylHeisenberg.orderOf_centralJ`.
- `WeylHeisenberg.pow_prime_eq_one_iff`, `WeylHeisenberg.pow_prime_eq_one_of_shift_zero_iff`,
  `WeylHeisenberg.factor_pow_prime_eq_one_of_shift_ne_zero`,
  `WeylHeisenberg.commute_factor_pow_prime_eq_one`.

## References

* Ho Yiu Chung, Cihan Okay, Igor Sikora, *Simplicial techniques for operator solutions of linear
  constraint systems*, arXiv:2305.07974 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace WeylHeisenberg

open Complex Matrix

/-! ### Section 1: Roots of unity and phase embeddings -/

/-- Canonical `N`-th root of unity `exp (2 * π * I * a.val / N)` for `a : ZMod N`. -/
noncomputable def rootOfUnity {N : ℕ} (a : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ))

theorem rootOfUnity_def {N : ℕ} (a : ZMod N) :
    rootOfUnity a = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ)) := by rfl

@[simp, grind =]
theorem rootOfUnity_zero (N : ℕ) : rootOfUnity (0 : ZMod N) = 1 := by simp [rootOfUnity_def]

theorem rootOfUnity_add {N : ℕ} [NeZero N] (a b : ZMod N) :
    rootOfUnity (a + b) = rootOfUnity a * rootOfUnity b := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [rootOfUnity_def, rootOfUnity_def, rootOfUnity_def, ← Complex.exp_add,
    Complex.exp_eq_exp_iff_exists_int]
  let q : ℕ := (a.val + b.val) / N
  refine ⟨-(q : ℤ), ?_⟩
  have hmodC : ((a + b).val : ℂ) + (N : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
    exact_mod_cast (show (a + b).val + N * q = a.val + b.val by rw [ZMod.val_add, Nat.mod_add_div])
  rw [show ((a + b).val : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (N : ℂ) * (q : ℂ) by
    linear_combination hmodC]
  push_cast; field_simp [hN]; ring

@[simp]
theorem rootOfUnity_neg {N : ℕ} [NeZero N] (a : ZMod N) :
    rootOfUnity (-a) = (rootOfUnity a)⁻¹ := by
  have h := rootOfUnity_add a (-a); rw [add_neg_cancel, rootOfUnity_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem rootOfUnity_star {N : ℕ} [NeZero N] (a : ZMod N) :
    star (rootOfUnity a) = rootOfUnity (-a) := by
  rw [rootOfUnity_neg, rootOfUnity_def, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring

theorem rootOfUnity_prod {ι : Type*} {N : ℕ} [NeZero N] (s : Finset ι) (f : ι → ZMod N) :
    ∏ i ∈ s, rootOfUnity (f i) = rootOfUnity (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, rootOfUnity_add]

theorem rootOfUnity_eq_one_iff {N : ℕ} [NeZero N] (a : ZMod N) :
    rootOfUnity a = 1 ↔ a = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (a.val : ℂ) = (k : ℂ) * (N : ℂ) := mul_left_cancel₀ hpi <| by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (a.val : ℂ)
          = (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (N : ℂ)) * (N : ℂ) := by
            field_simp [hN]
        _ = ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (N : ℂ) := by rw [hk]
        _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (N : ℂ)) := by ring
    have hZ : (a.val : ℤ) = k * (N : ℤ) := by exact_mod_cast h1
    have hlt : a.val < N := ZMod.val_lt a
    have hk0 : k = 0 := by nlinarith
    rw [hk0, zero_mul] at hZ; exact (ZMod.val_eq_zero a).mp (by exact_mod_cast hZ)
  · rintro rfl; exact rootOfUnity_zero N

theorem rootOfUnity_injective {N : ℕ} [NeZero N] : Function.Injective (rootOfUnity (N := N)) :=
  fun a b hab ↦ sub_eq_zero.mp <| (rootOfUnity_eq_one_iff (a - b)).mp <| by
    rw [sub_eq_add_neg, rootOfUnity_add, rootOfUnity_neg, hab,
      mul_inv_cancel₀ (by rw [rootOfUnity_def]; exact Complex.exp_ne_zero _)]

/-- Canonical additive embedding `ZMod p → ZMod (p ^ m)` multiplying by `p ^ (m - 1)`. -/
def embedPhase {p m : ℕ} (c : ZMod p) : ZMod (p ^ m) :=
  ((c.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m))

theorem embedPhase_def {p m : ℕ} (c : ZMod p) :
    embedPhase (p := p) (m := m) c = ((c.val * p ^ (m - 1) : ℕ) : ZMod (p ^ m)) := by rfl

@[simp, grind =]
theorem embedPhase_zero (p m : ℕ) : embedPhase (p := p) (m := m) 0 = 0 := by simp [embedPhase]

theorem rootOfUnity_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (c : ZMod p) :
    rootOfUnity (N := p ^ m) (embedPhase (m := m) c) = rootOfUnity (N := p) c := by
  have hp : p ≠ 0 := NeZero.ne p
  have hpm : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hlt : c.val * p ^ (m - 1) < p ^ m := hpm ▸
    Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) (Nat.pow_pos (Nat.pos_of_ne_zero hp))
  rw [embedPhase, rootOfUnity_def, rootOfUnity_def]; congr 1
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hpmC : ((p ^ m : ℕ) : ℂ) = (p : ℂ) * ((p ^ (m - 1) : ℕ) : ℂ) := by exact_mod_cast hpm
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hpowC : ((p ^ (m - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp)
  rw [hpmC]; push_cast; field_simp [hpC, hpowC]

theorem embedPhase_add {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (a b : ZMod p) :
    embedPhase (m := m) (a + b) = embedPhase (m := m) a + embedPhase (m := m) b := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  apply rootOfUnity_injective (N := p ^ m)
  rw [rootOfUnity_add, rootOfUnity_embedPhase hm, rootOfUnity_embedPhase hm,
    rootOfUnity_embedPhase hm, rootOfUnity_add]

theorem embedPhase_neg {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (x : ZMod p) :
    embedPhase (m := m) (-x) = -embedPhase (m := m) x :=
  eq_neg_of_add_eq_zero_left <| by rw [← embedPhase_add hm, neg_add_cancel, embedPhase_zero]

theorem embedPhase_sum {ι : Type*} {p m : ℕ} [NeZero p] (hm : 1 ≤ m)
    (s : Finset ι) (f : ι → ZMod p) :
    embedPhase (m := m) (∑ i ∈ s, f i) = ∑ i ∈ s, embedPhase (m := m) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedPhase_add hm, ih]

/-- Scalar multiplication on `embedPhase` reduces to multiplication in `ZMod p`. -/
theorem nsmul_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (k : ℕ) (c : ZMod p) :
    k • embedPhase (m := m) c = embedPhase (m := m) ((k : ZMod p) * c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, ← embedPhase_add hm]; congr 1; push_cast; ring

theorem embedPhase_injective {p m : ℕ} [NeZero p] (hm : 1 ≤ m) :
    Function.Injective (embedPhase (p := p) (m := m)) := fun a b hab ↦
  rootOfUnity_injective (N := p) <| by
    rw [← rootOfUnity_embedPhase hm a, ← rootOfUnity_embedPhase hm b, hab]

theorem p_nsmul_embedPhase {p m : ℕ} [NeZero p] (hm : 1 ≤ m) (c : ZMod p) :
    p • embedPhase (m := m) c = 0 := by
  rw [nsmul_embedPhase hm, CharP.cast_eq_zero, zero_mul, embedPhase_zero]

theorem sum_embedPhase_affine_eq_zero {p m : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m)
    (c d : ZMod p) : ∑ q : ZMod p, embedPhase (m := m) (c + d * q) = 0 := by
  rw [← embedPhase_sum hm]
  have hq : ∑ q : ZMod p, q = 0 := by
    have hneg : ∑ q : ZMod p, (-q) = ∑ q : ZMod p, q :=
      Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ (fun _ ↦ rfl)
    rw [Finset.sum_neg_distrib] at hneg
    have h2 : (∑ q : ZMod p, q) * (2 : ZMod p) = 0 := by rw [mul_two]; linear_combination -hneg
    exact ((ZMod.isUnit_iff_coprime 2 p).mpr hp.coprime_two_left).mul_left_eq_zero.mp h2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p,
    nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, zero_add, ← Finset.mul_sum, hq, mul_zero,
    embedPhase_zero]

/-! ### Section 2: Diagonal phase matrices, shift matrices, and `toSU` -/

/-- Diagonal phase matrix on `Fin n → ZMod p` with `(q, q)` entry `rootOfUnity (A q)`. -/
noncomputable def diagPhase {p m n : ℕ} (A : (Fin n → ZMod p) → ZMod (p ^ m)) :
    Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ :=
  Matrix.diagonal fun q ↦ rootOfUnity (A q)

@[simp, grind =]
theorem diagPhase_apply {p m n : ℕ} (A : (Fin n → ZMod p) → ZMod (p ^ m))
    (q r : Fin n → ZMod p) : diagPhase A q r = if q = r then rootOfUnity (A q) else 0 := by
  simp [diagPhase, Matrix.diagonal]

/-- Shift permutation matrix on `Fin n → ZMod p` sending `e_q ↦ e_{q + b}`. -/
def shiftMatrix {p n : ℕ} (b : Fin n → ZMod p) :
    Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ :=
  (Equiv.addRight (-b)).permMatrix ℂ

@[simp, grind =]
theorem shiftMatrix_apply {p n : ℕ} (b : Fin n → ZMod p) (r q : Fin n → ZMod p) :
    shiftMatrix b r q = if r - b = q then 1 else 0 := by
  simp [shiftMatrix, Equiv.Perm.permMatrix, Equiv.toPEquiv, PEquiv.toMatrix, sub_eq_add_neg]

/-- Factorized shift-phase matrix `D(q ↦ ∑ i, A i (q i)) * X^b` on `Fin n → ZMod p`. -/
noncomputable def factorMatrix {p m n : ℕ} [NeZero p] (A : Fin n → ZMod p → ZMod (p ^ m))
    (b : Fin n → ZMod p) : Matrix (Fin n → ZMod p) (Fin n → ZMod p) ℂ :=
  diagPhase (fun q ↦ ∑ i : Fin n, A i (q i)) * shiftMatrix b

@[simp, grind =]
theorem factorMatrix_apply {p m n : ℕ} [NeZero p] (A : Fin n → ZMod p → ZMod (p ^ m))
    (b q r : Fin n → ZMod p) :
    factorMatrix A b q r = if q - b = r then rootOfUnity (∑ i : Fin n, A i (q i)) else 0 := by
  rw [factorMatrix, Matrix.mul_apply, Finset.sum_eq_single q]
  · simp [diagPhase_apply, shiftMatrix_apply]
  · intro x _ hx; simp [diagPhase_apply, Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem factorMatrix_one {p m n : ℕ} [NeZero p] :
    factorMatrix (p := p) (m := m) (n := n) 0 0 = 1 := by
  ext q r; simp [factorMatrix_apply, Matrix.one_apply]

theorem factorMatrix_mul {p m n : ℕ} [NeZero p]
    (A B : Fin n → ZMod p → ZMod (p ^ m)) (b c : Fin n → ZMod p) :
    factorMatrix A b * factorMatrix B c =
      factorMatrix (fun i q ↦ A i q + B i (q - b i)) (b + c) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  ext q r; rw [Matrix.mul_apply, Finset.sum_eq_single (q - b)]
  · simp only [factorMatrix_apply, ↓reduceIte, sub_sub, Finset.sum_add_distrib, rootOfUnity_add]
    split_ifs <;> simp
  · intro x _ hx; simp [factorMatrix_apply, Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem factorMatrix_star {p m n : ℕ} [NeZero p] (A : Fin n → ZMod p → ZMod (p ^ m))
    (b : Fin n → ZMod p) :
    star (factorMatrix A b) = factorMatrix (fun i q ↦ -A i (q + b i)) (-b) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  ext r q; rw [Matrix.star_apply, factorMatrix_apply, factorMatrix_apply]
  have hiff : q - b = r ↔ r - (-b) = q := by
    rw [sub_neg_eq_add]
    exact ⟨fun h ↦ by rw [← h, sub_add_cancel], fun h ↦ by rw [← h, add_sub_cancel_right]⟩
  by_cases h1 : q - b = r
  · simp only [h1, hiff.mp h1, ↓reduceIte]
    have hq : q = r + b := by rw [← h1, sub_add_cancel]
    subst hq; rw [rootOfUnity_star, ← Finset.sum_neg_distrib]; rfl
  · have h2 : r - (-b) ≠ q := fun h ↦ h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, star_zero]

theorem factorMatrix_pow {p m n : ℕ} [NeZero p]
    (A : Fin n → ZMod p → ZMod (p ^ m)) (b : Fin n → ZMod p) (k : ℕ) :
    (factorMatrix A b) ^ k =
      factorMatrix (fun i q ↦ ∑ t ∈ Finset.range k, A i (q - (t : ZMod p) * b i))
        ((k : ZMod p) • b) := by
  induction k with
  | zero =>
    have h0 : (fun (_ : Fin n) (_ : ZMod p) ↦ (0 : ZMod (p ^ m))) = 0 := rfl
    simp [h0, factorMatrix_one]
  | succ k ih =>
    rw [pow_succ, ih, factorMatrix_mul]; congr 1
    · funext i q; rw [Finset.sum_range_succ, Pi.smul_apply, smul_eq_mul]
    · funext i; simp [add_mul]

private theorem sign_addRight_eq_one_of_odd {p n : ℕ} [NeZero p] (hp : Odd p)
    (b : Fin n → ZMod p) : Equiv.Perm.sign (Equiv.addRight (-b)) = 1 := by
  have hord : (Equiv.addRight (-b)) ^ p = 1 := by
    ext q; simp only [Equiv.Perm.coe_one, id_eq]
    have hiter : ∀ k : ℕ, ((Equiv.addRight (-b)) ^ k) q = q + k • (-b) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, Equiv.coe_addRight, succ_nsmul]
        dsimp only; rw [add_assoc]
    rw [hiter p, show p • (-b) = 0 by funext i; simp [Pi.smul_apply, CharP.cast_eq_zero], add_zero]
  have hs : (Equiv.Perm.sign (Equiv.addRight (-b))) ^ p = 1 := by rw [← map_pow, hord, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (-b))) with h | h
  · exact h
  · rw [h, hp.neg_one_pow] at hs; exact ((by decide : (-1 : ℤˣ) ≠ 1) hs).elim

theorem factorMatrix_mem_specialUnitaryGroup {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i : Fin n, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) :
    factorMatrix A b ∈ Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  rw [Matrix.mem_specialUnitaryGroup_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, factorMatrix_star, factorMatrix_mul,
      show (fun i q ↦ A i q + -A i (q - b i + b i)) = 0 by funext i q; simp [sub_add_cancel],
      add_neg_cancel, factorMatrix_one]
  · rw [factorMatrix, Matrix.det_mul, shiftMatrix, Matrix.det_permutation,
      sign_addRight_eq_one_of_odd hp b, Units.val_one, Int.cast_one, mul_one,
      diagPhase, Matrix.det_diagonal, rootOfUnity_prod]
    suffices hsum : ∑ q : Fin n → ZMod p, ∑ i : Fin n, A i (q i) = 0 by rw [hsum, rootOfUnity_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : Fin n → ZMod p ↦ q i)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hcard : ∀ r : ZMod p,
        (Finset.univ.filter (fun q : Fin n → ZMod p ↦ q i = r)).card = p ^ (n - 1) := fun r ↦ by
      let e : {q : Fin n → ZMod p // q i = r} ≃ ({j : Fin n // j ≠ i} → ZMod p) :=
        { toFun := fun q j ↦ q.val j.val
          invFun := fun f ↦ ⟨fun j ↦ if h : j = i then r else f ⟨j, h⟩, by simp⟩
          left_inv := fun q ↦ by ext j; by_cases h : j = i <;> simp [h, q.property]
          right_inv := fun f ↦ by ext j; simp [j.property] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card p,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hrew : ∀ r : ZMod p, ∑ q ∈ Finset.univ.filter (fun q : Fin n → ZMod p ↦ q i = r),
        A i (q i) = (p ^ (n - 1)) • A i r := fun r ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
        Finset.sum_const, hcard]
    simp_rw [hrew, ← Finset.smul_sum, hA i, smul_zero]

/-- Concrete element `D(A) X^b ∈ SU((Fin n → ZMod p) → ℂ)` for odd `p`. -/
noncomputable def toSU {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i : Fin n, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) : Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ :=
  ⟨factorMatrix A b, factorMatrix_mem_specialUnitaryGroup hp A hA b⟩

theorem factorMatrix_eq_iff {p m n : ℕ} [NeZero p]
    (A B : Fin n → ZMod p → ZMod (p ^ m)) (b c : Fin n → ZMod p) :
    factorMatrix A b = factorMatrix B c ↔
      b = c ∧ ∀ q : Fin n → ZMod p, ∑ i : Fin n, A i (q i) = ∑ i : Fin n, B i (q i) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  constructor
  · intro h
    have h0 := congr_fun (congr_fun h 0) (-b)
    simp only [factorMatrix_apply, zero_sub, ↓reduceIte] at h0
    have hbc : b = c := by
      by_contra hne
      simp only [show -c ≠ -b from fun hc ↦ hne (neg_inj.mp hc).symm, ↓reduceIte] at h0
      exact Complex.exp_ne_zero _ h0
    refine ⟨hbc, fun q ↦ rootOfUnity_injective ?_⟩
    have hq := congr_fun (congr_fun h q) (q - b)
    simpa only [factorMatrix_apply, hbc, ↓reduceIte] using hq
  · rintro ⟨rfl, hsum⟩; ext q r; simp only [factorMatrix_apply, hsum q]

private theorem sum_update_sub_zero {n : ℕ} {α M : Type*} [Zero α] [AddCommGroup M]
    (F : Fin n → α → M) (i : Fin n) (r : α) :
    ∑ j : Fin n, F j (Function.update (0 : Fin n → α) i r j) - ∑ j : Fin n, F j 0 =
      F i r - F i 0 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem factorMatrix_eq_iff_gauge {p m n : ℕ} [NeZero p]
    (A B : Fin n → ZMod p → ZMod (p ^ m)) (b c : Fin n → ZMod p) :
    factorMatrix A b = factorMatrix B c ↔
      b = c ∧ ∃ δ : Fin n → ZMod (p ^ m), ∑ i : Fin n, δ i = 0 ∧
        ∀ i q, B i q = A i q + δ i := by
  rw [factorMatrix_eq_iff]; constructor
  · rintro ⟨rfl, hsum⟩
    have h0 : ∑ i : Fin n, A i 0 = ∑ i : Fin n, B i 0 := hsum 0
    refine ⟨rfl, fun i ↦ B i 0 - A i 0, by rw [Finset.sum_sub_distrib, h0, sub_self],
      fun i q ↦ ?_⟩
    linear_combination (sum_update_sub_zero B i q).symm + sum_update_sub_zero A i q -
      hsum (Function.update 0 i q) + h0
  · rintro ⟨rfl, δ, hδ, hB⟩
    exact ⟨rfl, fun q ↦ by simp_rw [hB, Finset.sum_add_distrib, hδ, add_zero]⟩

/-! ### Section 3: The subgroups `E_n(p^m)`, `E_n^+`, and `centralJ` -/

private theorem sum_subRight_eq {p m : ℕ} [NeZero p] (f : ZMod p → ZMod (p ^ m)) (s : ZMod p) :
    ∑ q : ZMod p, f (q - s) = ∑ q : ZMod p, f q :=
  Fintype.sum_equiv (Equiv.subRight s) _ f (fun _ ↦ rfl)

/-- The higher odd-prime torsion Weyl--Heisenberg subgroup `E_n(p^m) ≤ SU((Fin n → ZMod p) → ℂ)`. -/
def WeylHeisenbergMod (p m n : ℕ) [NeZero p] (hp : Odd p) :
    Subgroup (Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ) where
  carrier := {M | ∃ (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p), M = toSU hp A hA b}
  one_mem' := ⟨0, fun _ ↦ by simp, 0, (Subtype.ext factorMatrix_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨A, hA, b, rfl⟩ ⟨B, hB, c, rfl⟩
    refine ⟨fun i q ↦ A i q + B i (q - b i), fun i ↦ by
      rw [Finset.sum_add_distrib, hA i, zero_add, sum_subRight_eq, hB i],
      b + c, Subtype.ext (factorMatrix_mul ..)⟩
  inv_mem' := by
    rintro _ ⟨A, hA, b, rfl⟩
    refine ⟨fun i q ↦ -A i (q + b i), fun i ↦ by
      rw [Finset.sum_neg_distrib,
        Fintype.sum_equiv (Equiv.addRight (b i)) (fun q ↦ A i (q + b i)) (A i) (fun _ ↦ rfl),
        hA i, neg_zero],
      -b, Subtype.ext (factorMatrix_star ..)⟩

/-- Coordinate constructor for `WeylHeisenbergMod p m n hp`. -/
noncomputable def mkMod {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) : WeylHeisenbergMod p m n hp :=
  ⟨toSU hp A hA b, A, hA, b, rfl⟩

/-- Every element of `WeylHeisenbergMod p m n hp` admits a coordinate representation `mkMod`. -/
theorem exists_mkMod {p m n : ℕ} [NeZero p] {hp : Odd p} (M : WeylHeisenbergMod p m n hp) :
    ∃ (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
      (b : Fin n → ZMod p), M = mkMod hp A hA b := by
  obtain ⟨A, hA, b, hM⟩ := M.property
  exact ⟨A, hA, b, Subtype.ext hM⟩

theorem mkMod_eq_iff {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b c : Fin n → ZMod p) :
    mkMod hp A hA b = mkMod hp B hB c ↔
      b = c ∧ ∀ q : Fin n → ZMod p, ∑ i : Fin n, A i (q i) = ∑ i : Fin n, B i (q i) := by
  rw [Subtype.ext_iff, Subtype.ext_iff]; exact factorMatrix_eq_iff A B b c

theorem mkMod_eq_iff_gauge {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b c : Fin n → ZMod p) :
    mkMod hp A hA b = mkMod hp B hB c ↔
      b = c ∧ ∃ δ : Fin n → ZMod (p ^ m), ∑ i : Fin n, δ i = 0 ∧
        ∀ i q, B i q = A i q + δ i := by
  rw [Subtype.ext_iff, Subtype.ext_iff]; exact factorMatrix_eq_iff_gauge A B b c

theorem mkMod_mul {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b c : Fin n → ZMod p) :
    mkMod hp A hA b * mkMod hp B hB c =
      mkMod hp (fun i q ↦ A i q + B i (q - b i)) (fun i ↦ by
        rw [Finset.sum_add_distrib, hA i, zero_add, sum_subRight_eq, hB i]) (b + c) :=
  Subtype.ext (Subtype.ext (factorMatrix_mul A B b c))

theorem mkMod_one {p m n : ℕ} [NeZero p] (hp : Odd p) :
    mkMod (p := p) (m := m) (n := n) hp 0 (fun _ ↦ by simp) 0 = 1 :=
  Subtype.ext (Subtype.ext factorMatrix_one)

theorem mkMod_pow {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) (k : ℕ) :
    (mkMod hp A hA b) ^ k =
      mkMod hp (fun i q ↦ ∑ t ∈ Finset.range k, A i (q - (t : ZMod p) * b i)) (fun i ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ ↦ by rw [sum_subRight_eq, hA i])
        ((k : ZMod p) • b) :=
  Subtype.ext (Subtype.ext (factorMatrix_pow A b k))

/-- Affine factor-phase function for `E_n^+` embedded at level `m`. -/
def affineFactorPhase {p m n : ℕ} (hn : 1 ≤ n) (c : ZMod p) (d : Fin n → ZMod p) :
    Fin n → ZMod p → ZMod (p ^ m) :=
  fun i q ↦ embedPhase (m := m) ((if i = ⟨0, by omega⟩ then c else 0) + d i * q)

theorem affineFactorPhase_apply {p m n : ℕ} (hn : 1 ≤ n) (c : ZMod p) (d : Fin n → ZMod p)
    (i : Fin n) (q : ZMod p) :
    affineFactorPhase (m := m) hn c d i q =
      embedPhase (m := m) ((if i = ⟨0, by omega⟩ then c else 0) + d i * q) := by rfl

/-- Each factor of `affineFactorPhase` has zero sum over `ZMod p`. -/
theorem sum_affineFactorPhase {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : ZMod p) (d : Fin n → ZMod p) (i : Fin n) :
    ∑ q : ZMod p, affineFactorPhase (m := m) hn c d i q = 0 :=
  sum_embedPhase_affine_eq_zero hp hm _ _

/-- Sum of affine factor phases evaluates to the embedded affine linear form. -/
theorem sum_affineFactorPhase_eval {p m n : ℕ} [NeZero p] (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : ZMod p) (d q : Fin n → ZMod p) :
    ∑ i : Fin n, affineFactorPhase (m := m) hn c d i (q i) =
      embedPhase (m := m) (c + ∑ i : Fin n, d i * q i) := by
  simp only [affineFactorPhase]; rw [← embedPhase_sum hm]; congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem factorMatrix_affine_mul {p m n : ℕ} [NeZero p] (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c₁ c₂ : ZMod p) (d₁ d₂ b₁ b₂ : Fin n → ZMod p) :
    factorMatrix (affineFactorPhase (m := m) hn c₁ d₁) b₁ *
      factorMatrix (affineFactorPhase (m := m) hn c₂ d₂) b₂ =
      factorMatrix (affineFactorPhase (m := m) hn (c₁ + c₂ - ∑ i, d₂ i * b₁ i) (d₁ + d₂))
        (b₁ + b₂) := by
  rw [factorMatrix_mul, factorMatrix_eq_iff]; refine ⟨rfl, fun q ↦ ?_⟩
  rw [Finset.sum_add_distrib, sum_affineFactorPhase_eval hm hn,
    sum_affineFactorPhase_eval hm hn (q := fun i ↦ q i - b₁ i),
    sum_affineFactorPhase_eval hm hn, ← embedPhase_add hm]; congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

private theorem factorMatrix_affine_level {p m n : ℕ} [NeZero p] (hm : 1 ≤ m) (hn : 1 ≤ n)
    (c : ZMod p) (d b : Fin n → ZMod p) :
    factorMatrix (affineFactorPhase (m := m) hn c d) b =
      factorMatrix (affineFactorPhase (m := 1) hn c d) b := by
  ext q r; simp only [factorMatrix_apply]; split_ifs
  · rw [sum_affineFactorPhase_eval hm hn, sum_affineFactorPhase_eval (by omega : 1 ≤ 1) hn,
      rootOfUnity_embedPhase hm, rootOfUnity_embedPhase (by omega : 1 ≤ 1)]
  · rfl

/-- The affine extraspecial Weyl--Heisenberg subgroup `E_n^+ ≤ SU((Fin n → ZMod p) → ℂ)`. -/
def WeylHeisenbergPlus (p n : ℕ) [NeZero p] (hp : Odd p) (hn : 1 ≤ n) :
    Subgroup (Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ) where
  carrier := {M | ∃ (c : ZMod p) (d b : Fin n → ZMod p),
    M = toSU (m := 1) hp (affineFactorPhase hn c d)
      (sum_affineFactorPhase hp (by omega) hn c d) b}
  one_mem' := ⟨0, 0, 0, Subtype.ext <| by
    change 1 = factorMatrix (affineFactorPhase (m := 1) hn 0 0) 0
    rw [show affineFactorPhase (p := p) (m := 1) hn 0 0 = 0 by funext i q; simp [affineFactorPhase]]
    exact factorMatrix_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨c₁, d₁, b₁, rfl⟩ ⟨c₂, d₂, b₂, rfl⟩
    exact ⟨c₁ + c₂ - ∑ i, d₂ i * b₁ i, d₁ + d₂, b₁ + b₂,
      Subtype.ext (factorMatrix_affine_mul (by omega : 1 ≤ 1) hn ..)⟩
  inv_mem' := by
    rintro _ ⟨c, d, b, rfl⟩
    refine ⟨-(c + ∑ i, d i * b i), -d, -b, Subtype.ext ?_⟩
    change star (factorMatrix _ b) = factorMatrix _ (-b)
    rw [factorMatrix_star, factorMatrix_eq_iff]; refine ⟨rfl, fun q ↦ ?_⟩
    rw [Finset.sum_neg_distrib,
      sum_affineFactorPhase_eval (by omega : 1 ≤ 1) hn (q := fun i ↦ q i + b i),
      sum_affineFactorPhase_eval (by omega : 1 ≤ 1) hn, ← embedPhase_neg (by omega : 1 ≤ 1)]
    congr 1; simp_rw [mul_add, Finset.sum_add_distrib, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib]; ring

/-- Coordinate constructor for `WeylHeisenbergPlus p n hp hn`. -/
noncomputable def mkPlus {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c : ZMod p) (d b : Fin n → ZMod p) : WeylHeisenbergPlus p n hp hn :=
  ⟨toSU (m := 1) hp (affineFactorPhase hn c d) (sum_affineFactorPhase hp (by omega) hn c d) b,
    c, d, b, rfl⟩

/-- Every element of `WeylHeisenbergPlus p n hp hn` admits a coordinate representation `mkPlus`. -/
theorem exists_mkPlus {p n : ℕ} [NeZero p] {hp : Odd p} {hn : 1 ≤ n}
    (M : WeylHeisenbergPlus p n hp hn) :
    ∃ (c : ZMod p) (d b : Fin n → ZMod p), M = mkPlus hp hn c d b := by
  obtain ⟨c, d, b, hM⟩ := M.property
  exact ⟨c, d, b, Subtype.ext hM⟩

theorem mkPlus_eq_iff {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c₁ c₂ : ZMod p) (d₁ d₂ b₁ b₂ : Fin n → ZMod p) :
    mkPlus hp hn c₁ d₁ b₁ = mkPlus hp hn c₂ d₂ b₂ ↔ c₁ = c₂ ∧ d₁ = d₂ ∧ b₁ = b₂ := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change factorMatrix (affineFactorPhase (m := 1) hn c₁ d₁) b₁ =
    factorMatrix (affineFactorPhase (m := 1) hn c₂ d₂) b₂ ↔ _
  rw [factorMatrix_eq_iff]; constructor
  · rintro ⟨rfl, hsum⟩
    have hev : ∀ q : Fin n → ZMod p,
        c₁ + ∑ i : Fin n, d₁ i * q i = c₂ + ∑ i : Fin n, d₂ i * q i := fun q ↦
      embedPhase_injective (p := p) (m := 1) (by omega) <| by
        simpa [sum_affineFactorPhase_eval (by omega : 1 ≤ 1) hn] using hsum q
    have hc : c₁ = c₂ := by simpa using hev 0
    refine ⟨hc, funext fun i ↦ ?_, rfl⟩
    simpa [hc, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using hev (Pi.single i 1)
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, fun _ ↦ rfl⟩

theorem mkPlus_one {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n) : mkPlus hp hn 0 0 0 = 1 :=
  Subtype.ext <| Subtype.ext <| by
    change factorMatrix (affineFactorPhase (m := 1) hn 0 0) 0 = 1
    rw [show affineFactorPhase (p := p) (m := 1) hn 0 0 = 0 by funext i q; simp [affineFactorPhase]]
    exact factorMatrix_one

theorem mkPlus_mul {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c₁ c₂ : ZMod p) (d₁ d₂ b₁ b₂ : Fin n → ZMod p) :
    mkPlus hp hn c₁ d₁ b₁ * mkPlus hp hn c₂ d₂ b₂ =
      mkPlus hp hn (c₁ + c₂ - ∑ i, d₂ i * b₁ i) (d₁ + d₂) (b₁ + b₂) :=
  Subtype.ext (Subtype.ext (factorMatrix_affine_mul (by omega : 1 ≤ 1) hn ..))

theorem mkPlus_pow {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c : ZMod p) (d b : Fin n → ZMod p) (k : ℕ) :
    (mkPlus hp hn c d b) ^ k =
      mkPlus hp hn ((k : ZMod p) * c - ((k * (k - 1) / 2 : ℕ) : ZMod p) * ∑ i, d i * b i)
        ((k : ZMod p) • d) ((k : ZMod p) • b) := by
  induction k with
  | zero => simp [mkPlus_one]
  | succ k ih =>
    rw [pow_succ, ih, mkPlus_mul]; congr 1
    · have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ k =>
          rw [show (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) by ring,
            Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; simp [Nat.add_comm]
      have hsum : ∑ i : Fin n, d i * ((k : ZMod p) • b) i = (k : ZMod p) * ∑ i, d i * b i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [Nat.add_sub_cancel, htri, hsum]; push_cast; ring
    · funext i; simp [add_mul]
    · funext i; simp [add_mul]

theorem mkPlus_pow_prime {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n)
    (c : ZMod p) (d b : Fin n → ZMod p) : (mkPlus hp hn c d b) ^ p = 1 := by
  rw [mkPlus_pow]; have ⟨s, hs⟩ := hp
  have hdiv : ((p * (p - 1) / 2 : ℕ) : ZMod p) = 0 := by
    rw [show p * (p - 1) / 2 = p * s by
      rw [show p - 1 = 2 * s by omega, show p * (2 * s) = 2 * (p * s) by ring,
        Nat.mul_div_right _ (by omega : 0 < 2)]]
    push_cast; simp [CharP.cast_eq_zero]
  simp only [CharP.cast_eq_zero, zero_mul, hdiv, sub_self, zero_smul]; exact mkPlus_one hp hn

/-- Canonical inclusion `E_n^+ ≤ E_n(p^m)` for `n ≥ 1`, `m ≥ 1`, and odd `p`. -/
theorem weylHeisenbergPlus_le_mod {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    WeylHeisenbergPlus p n hp hn ≤ WeylHeisenbergMod p m n hp := by
  rintro _ ⟨c, d, b, rfl⟩
  exact ⟨affineFactorPhase (m := m) hn c d, sum_affineFactorPhase hp hm hn c d, b,
    Subtype.ext (factorMatrix_affine_level hm hn c d b).symm⟩

/-- Canonical central `p`-torsion element `J = ω_p • I ∈ E_n(p^m)`. -/
noncomputable def centralJ {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    WeylHeisenbergMod p m n hp :=
  mkMod hp (affineFactorPhase (m := m) hn 1 0) (sum_affineFactorPhase hp hm hn 1 0) 0

theorem centralJ_def {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    centralJ hp hm hn =
      mkMod hp (affineFactorPhase (m := m) hn 1 0) (sum_affineFactorPhase hp hm hn 1 0) 0 := by rfl

/-- Canonical central `p`-torsion element `J = ω_p • I ∈ E_n^+`. -/
noncomputable def centralJPlus {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n) :
    WeylHeisenbergPlus p n hp hn :=
  mkPlus hp hn 1 0 0

theorem centralJPlus_def {p n : ℕ} [NeZero p] (hp : Odd p) (hn : 1 ≤ n) :
    centralJPlus hp hn = mkPlus hp hn 1 0 0 := by rfl

theorem centralJ_val_eq_centralJPlus {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (centralJ (m := m) hp hm hn : Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ) =
      (centralJPlus hp hn : Matrix.specialUnitaryGroup (Fin n → ZMod p) ℂ) :=
  Subtype.ext (factorMatrix_affine_level hm hn 1 0 0)

theorem centralJ_mem_center {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    centralJ (m := m) hp hm hn ∈ Subgroup.center (WeylHeisenbergMod p m n hp) := by
  rw [Subgroup.mem_center_iff]; rintro ⟨_, A, hA, b, rfl⟩
  apply Subtype.ext; apply Subtype.ext
  change factorMatrix A b * factorMatrix _ 0 = factorMatrix _ 0 * factorMatrix A b
  rw [factorMatrix_mul, factorMatrix_mul, zero_add, add_zero, factorMatrix_eq_iff]
  exact ⟨rfl, fun q ↦ by simp only [affineFactorPhase, Pi.zero_apply, zero_mul, sub_zero, add_comm]⟩

theorem centralJ_pow_prime {p m n : ℕ} [NeZero p] (hp : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (centralJ (m := m) hp hm hn) ^ p = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow, centralJ_val_eq_centralJPlus, ← Subgroup.coe_pow, centralJPlus,
    mkPlus_pow_prime]; rfl

theorem orderOf_centralJ {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    orderOf (centralJ (p := p) (m := m) (n := n) hodd hm hn) = p :=
  orderOf_eq_prime (centralJ_pow_prime hodd hm hn) fun heq ↦ by
    have hplus : centralJPlus (p := p) hodd hn = 1 := Subtype.ext <| by
      rw [← centralJ_val_eq_centralJPlus hodd hm hn, heq]; rfl
    rw [centralJPlus, ← mkPlus_one hodd hn, mkPlus_eq_iff] at hplus; exact one_ne_zero hplus.1

/-! ### Section 4: Characterization of `p`-torsion and Commuting Factorization Lemma -/

/-- Exact characterization of `p`-torsion in `E_n(p^m)`. -/
theorem pow_prime_eq_one_iff {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0)
    (b : Fin n → ZMod p) :
    (mkMod hp A hA b) ^ p = 1 ↔
      ∀ q : Fin n → ZMod p,
        ∑ t ∈ Finset.range p, ∑ i : Fin n, A i (q i - (t : ZMod p) * b i) = 0 := by
  rw [mkMod_pow, show (p : ZMod p) • b = 0 by funext i; simp [Pi.smul_apply, CharP.cast_eq_zero],
    show (1 : WeylHeisenbergMod p m n hp) = mkMod hp 0 (fun _ ↦ by simp) 0 from
      Subtype.ext (Subtype.ext factorMatrix_one.symm), mkMod_eq_iff]
  simp only [true_and, Pi.zero_apply, Finset.sum_const_zero]
  exact ⟨fun h q ↦ by rw [Finset.sum_comm]; exact h q, fun h q ↦ by rw [Finset.sum_comm]; exact h q⟩

/-- When `b = 0`, `M = (A, 0)` is `p`-torsion iff `p • (∑ i, A i (q i)) = 0` for all `q`. -/
theorem pow_prime_eq_one_of_shift_zero_iff {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A : Fin n → ZMod p → ZMod (p ^ m)) (hA : ∀ i, ∑ q : ZMod p, A i q = 0) :
    (mkMod hp A hA 0) ^ p = 1 ↔ ∀ q : Fin n → ZMod p, p • (∑ i : Fin n, A i (q i)) = 0 := by
  rw [pow_prime_eq_one_iff]; simp [Finset.sum_const, Finset.card_range]

/-- Any factor with nonzero shift `b ≠ 0` automatically has zero orbit sum. -/
theorem factor_orbit_sum_eq_zero_of_shift_ne_zero {p m : ℕ} [Fact (Nat.Prime p)]
    (A : ZMod p → ZMod (p ^ m)) (hA : ∑ q : ZMod p, A q = 0) {b : ZMod p} (hb : b ≠ 0)
    (r : ZMod p) : ∑ t ∈ Finset.range p, A (r - (t : ZMod p) * b) = 0 := by
  let e : Fin p ≃ ZMod p :=
    { toFun := fun t ↦ r - (t : ZMod p) * b
      invFun := fun q ↦ ⟨((r - q) * b⁻¹).val, ZMod.val_lt _⟩
      left_inv := fun t ↦ Fin.ext <| by
        dsimp only
        rw [sub_sub_cancel, mul_inv_cancel_right₀ hb, ZMod.val_natCast, Nat.mod_eq_of_lt t.isLt]
      right_inv := fun q ↦ by
        dsimp only; rw [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hb, sub_sub_cancel] }
  rw [← Fin.sum_univ_eq_sum_range (fun t ↦ A (r - (t : ZMod p) * b))]
  exact (Fintype.sum_equiv e (fun t ↦ A (r - (t : ZMod p) * b)) A (fun _ ↦ rfl)).trans hA

/-- Any single-factor operator `M = (A, b)` with `b ≠ 0` automatically has `M ^ p = 1`. -/
theorem factor_pow_prime_eq_one_of_shift_ne_zero {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (A : ZMod p → ZMod (p ^ m)) (hA : ∑ q : ZMod p, A q = 0) {b : ZMod p} (hb : b ≠ 0) :
    (mkMod (n := 1) hodd (fun _ ↦ A) (fun _ ↦ hA) (fun _ ↦ b)) ^ p = 1 := by
  rw [pow_prime_eq_one_iff]; intro q
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  exact factor_orbit_sum_eq_zero_of_shift_ne_zero A hA hb (q 0)

theorem commute_mkMod_iff {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b c : Fin n → ZMod p) :
    Commute (mkMod hp A hA b) (mkMod hp B hB c) ↔
      ∀ q : Fin n → ZMod p,
        ∑ i : Fin n, (A i (q i) + B i (q i - b i)) =
          ∑ i : Fin n, (B i (q i) + A i (q i - c i)) := by
  rw [Commute, SemiconjBy, mkMod_mul, mkMod_mul, mkMod_eq_iff, add_comm b c]; simp only [true_and]

/-- Coordinatewise commutator extraction for commuting elements of `E_n(p^m)`. -/
theorem commute_coord_const {p m n : ℕ} [NeZero p] (hp : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ i, ∑ q : ZMod p, A i q = 0) (hB : ∀ i, ∑ q : ZMod p, B i q = 0)
    (b c : Fin n → ZMod p) (hcomm : Commute (mkMod hp A hA b) (mkMod hp B hB c)) :
    let κ : Fin n → ZMod (p ^ m) := fun i ↦ (A i 0 + B i (0 - b i)) - (B i 0 + A i (0 - c i))
    (∀ i r, (A i r + B i (r - b i)) - (B i r + A i (r - c i)) = κ i) ∧
      (∀ i, p • κ i = 0) ∧ ∑ i : Fin n, κ i = 0 := by
  have hcomm_eq := (commute_mkMod_iff hp A B hA hB b c).mp hcomm
  intro κ
  have hconst : ∀ i r, (A i r + B i (r - b i)) - (B i r + A i (r - c i)) = κ i := fun i r ↦ by
    linear_combination (sum_update_sub_zero (fun j s ↦ A j s + B j (s - b j)) i r).symm +
      sum_update_sub_zero (fun j s ↦ B j s + A j (s - c j)) i r +
      hcomm_eq (Function.update 0 i r) - hcomm_eq 0
  refine ⟨hconst, fun i ↦ ?_,
    by simp only [κ, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (hcomm_eq 0)⟩
  have hsum : ∑ r : ZMod p, ((A i r + B i (r - b i)) - (B i r + A i (r - c i))) = 0 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hA i, hB i, sum_subRight_eq (B i), hB i, sum_subRight_eq (A i), hA i]; simp
  simpa [hconst i, Finset.sum_const, ZMod.card p] using hsum

/-- A zero-sum phase function with constant `p`-torsion step along a nonzero shift is
pointwise `p`-torsion. -/
theorem shift_zero_torsion_of_const_step {p m : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (X : ZMod p → ZMod (p ^ m)) (hX : ∑ q : ZMod p, X q = 0) {v : ZMod p} (hv : v ≠ 0)
    (k : ZMod (p ^ m)) (hk : p • k = 0) (hstep : ∀ r : ZMod p, X r - X (r - v) = k) :
    ∀ r : ZMod p, p • X r = 0 := by
  have hiter : ∀ t : ℕ, ∀ r : ZMod p, X (r - (t : ZMod p) * v) = X r - t • k := by
    intro t; induction t with
    | zero => intro r; simp
    | succ t ih =>
      intro r
      rw [show r - ((t + 1 : ℕ) : ZMod p) * v = (r - (t : ZMod p) * v) - v by push_cast; ring,
        succ_nsmul]
      linear_combination -(hstep (r - (t : ZMod p) * v)) + ih r
  intro r; have horb := factor_orbit_sum_eq_zero_of_shift_ne_zero X hX hv r
  simp_rw [hiter] at horb; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at horb
  obtain ⟨s, hs⟩ := hodd
  have htri : ∑ t ∈ Finset.range p, t = s * p := by
    rw [Finset.sum_range_id, show p - 1 = 2 * s by omega, show p * (2 * s) = 2 * (s * p) by ring,
      Nat.mul_div_right _ (by omega : 0 < 2)]
  have hsumk : ∑ t ∈ Finset.range p, t • k = 0 := by
    rw [show ∑ t ∈ Finset.range p, t • k = (∑ t ∈ Finset.range p, t) • k by
        simp only [nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum],
      htri, mul_comm s p, mul_nsmul, hk, smul_zero]
  rw [hsumk, sub_zero] at horb; exact horb

/-- **Crucial Factorization Lemma**: If `M = (A, b)` and `N = (B, c)` commute in `E_n(p^m)`
and for coordinate `i` either `b i ≠ 0` or `c i ≠ 0`, then BOTH single-factor operators
`M_i = (A i, b i)` and `N_i = (B i, c i)` satisfy `M_i ^ p = 1` and `N_i ^ p = 1`. -/
theorem commute_factor_pow_prime_eq_one {p m n : ℕ} [Fact (Nat.Prime p)] (hodd : Odd p)
    (A B : Fin n → ZMod p → ZMod (p ^ m))
    (hA : ∀ j, ∑ q : ZMod p, A j q = 0) (hB : ∀ j, ∑ q : ZMod p, B j q = 0)
    (b c : Fin n → ZMod p)
    (hcomm : Commute (mkMod (p := p) hodd A hA b) (mkMod (p := p) hodd B hB c))
    (i : Fin n) (hshift : b i ≠ 0 ∨ c i ≠ 0) :
    (mkMod (n := 1) hodd (fun _ ↦ A i) (fun _ ↦ hA i) (fun _ ↦ b i)) ^ p = 1 ∧
      (mkMod (n := 1) hodd (fun _ ↦ B i) (fun _ ↦ hB i) (fun _ ↦ c i)) ^ p = 1 := by
  obtain ⟨hconst, hkp, _⟩ := commute_coord_const hodd A B hA hB b c hcomm
  rcases hshift with hbi | hci
  · refine ⟨factor_pow_prime_eq_one_of_shift_ne_zero hodd (A i) (hA i) hbi, ?_⟩
    by_cases hci : c i = 0
    · rw [show (fun _ : Fin 1 ↦ c i) = 0 by funext; exact hci, pow_prime_eq_one_of_shift_zero_iff]
      intro q; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact shift_zero_torsion_of_const_step hodd (B i) (hB i) hbi
        (-((A i 0 + B i (0 - b i)) - (B i 0 + A i (0 - c i))))
        (by rw [smul_neg, hkp i, neg_zero])
        (fun r ↦ by have h := hconst i r; rw [hci, sub_zero] at h; linear_combination -h) (q 0)
    · exact factor_pow_prime_eq_one_of_shift_ne_zero hodd (B i) (hB i) hci
  · refine ⟨?_, factor_pow_prime_eq_one_of_shift_ne_zero hodd (B i) (hB i) hci⟩
    by_cases hbi : b i = 0
    · rw [show (fun _ : Fin 1 ↦ b i) = 0 by funext; exact hbi, pow_prime_eq_one_of_shift_zero_iff]
      intro q; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact shift_zero_torsion_of_const_step hodd (A i) (hA i) hci
        ((A i 0 + B i (0 - b i)) - (B i 0 + A i (0 - c i))) (hkp i)
        (fun r ↦ by have h := hconst i r; rw [hbi, sub_zero] at h; linear_combination h) (q 0)
    · exact factor_pow_prime_eq_one_of_shift_ne_zero hodd (A i) (hA i) hbi


end WeylHeisenberg
