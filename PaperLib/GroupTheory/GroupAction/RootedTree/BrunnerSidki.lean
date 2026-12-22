/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.RootedTree.FiniteState
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# The Brunner–Sidki Finite-State Representation of $\mathrm{GL}_n(\mathbb{Z})$

This module constructs the Brunner–Sidki faithful representation of $\mathrm{GL}_n(\mathbb{Z})$
(and $\mathrm{GL}(\iota, \mathbb{Z})$ for finite $\iota$) by finite-state automorphisms of
$(\{0, 1\}^\iota)^*$ under standard Lean axioms, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.FiniteState` and
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection`:

It covers 2-adic word coding (`decodeBits`, `encodeBits`), affine 2-adic automorphisms and finite
carry-box Mealy automata (`affine2AdicAut`, `brunnerSidkiHom`, `carryBoxMealy`), and generation of
$\mathrm{GL}_n(\mathbb{Z})$ and `(brunnerSidkiHom (ι := Fin n)).range` for $n \ge 2$.

## Main definitions

* `TreeAut.BrunnerSidki.decodeBits`, `TreeAut.BrunnerSidki.modTwoFin`,
  `TreeAut.BrunnerSidki.encodeBits`: little-endian 2-adic finite-word decoding and encoding.
* `TreeAut.BrunnerSidki.affine2AdicFun`, `TreeAut.BrunnerSidki.affine2AdicAut`,
  `TreeAut.BrunnerSidki.carryStep`, `TreeAut.BrunnerSidki.brunnerSidkiHom`: affine 2-adic tree
  automorphisms, carry transitions, and the Brunner–Sidki right-action homomorphism.
* `TreeAut.BrunnerSidki.carryBox`, `TreeAut.BrunnerSidki.carryBoxZero`,
  `TreeAut.BrunnerSidki.carryBoxMealy`, `TreeAut.BrunnerSidki.brunnerSidkiFiniteStateHom`:
  bounded carry-box Mealy automata and the factored finite-state representation.
* `TreeAut.BrunnerSidki.coordPerm`, `TreeAut.BrunnerSidki.transvectionAut`,
  `TreeAut.BrunnerSidki.transvectionCarryAut`: coordinate permutations and elementary transvection
  automorphisms.

## Main results

* `TreeAut.BrunnerSidki.decodeBits_encodeBits`, `TreeAut.BrunnerSidki.encodeBits_decodeBits`,
  `TreeAut.BrunnerSidki.encodeBits_modEq`: 2-adic word coding congruences and round-trip laws.
* `TreeAut.BrunnerSidki.affine2AdicAut_mul`, `TreeAut.BrunnerSidki.affine2AdicAut_eq_iff`,
  `TreeAut.BrunnerSidki.brunnerSidkiHom_injective`: group composition law, joint faithfulness,
  and injectivity of `brunnerSidkiHom`.
* `TreeAut.BrunnerSidki.isFiniteState_brunnerSidkiHom`,
  `TreeAut.BrunnerSidki.isFiniteState_affine2AdicAut`,
  `TreeAut.BrunnerSidki.brunnerSidkiFiniteStateHom_injective`: finite-state realization via
  `carryBoxMealy`.
* `TreeAut.BrunnerSidki.brunnerSidkiHom_permutationGL`,
  `TreeAut.BrunnerSidki.restrictLetter_transvectionAut`,
  `TreeAut.BrunnerSidki.restrictLetter_transvectionCarryAut`: wreath recursions for permutation
  matrices and elementary transvections.
* `TreeAut.BrunnerSidki.closure_transvectionUnit_swap_eq_top`,
  `TreeAut.BrunnerSidki.closure_brunnerSidki_generators_eq_range`: generation of
  $\mathrm{GL}_n(\mathbb{Z})$ and the Brunner–Sidki image for $n \ge 2$.

## References

* A. M. Brunner and S. Sidki, *The generation of $\mathrm{GL}(n,\mathbb{Z})$ by finite state
  automata*, Internat. J. Algebra Comput. 8 (1998), no. 1, 127–139.
* Andriy Oliynyk, Veronika Prokhorchuk, *On a finite state representation of
  $GL(n,\mathbb{Z})$*, arXiv:2309.01241 (2023) (source licensed under CC BY 4.0).

## Tags

rooted tree, Brunner-Sidki representation, finite-state automaton, Mealy automaton,
general linear group
-/

public section

namespace TreeAut.BrunnerSidki

/-! ### 1. 2-Adic Finite-Word Coding -/

section BitCoding

variable {ι : Type*}

/-- Little-endian 2-adic integer decoding of `w : List (ι → Fin 2)` along each coordinate `i`. -/
def decodeBits : List (ι → Fin 2) → ι → ℤ
  | [], _ => 0
  | x :: w, i => (x i).val + 2 * decodeBits w i

/-- Definitional unfolding of `decodeBits`. -/
theorem decodeBits_def (w : List (ι → Fin 2)) :
    decodeBits w = match w with | [] => 0 | x :: u => fun i ↦ (x i).val + 2 * decodeBits u i := by
  cases w <;> rfl

/-- Decoding the empty word yields `0` in every coordinate. -/
@[simp, grind =]
theorem decodeBits_nil (i : ι) : decodeBits ([] : List (ι → Fin 2)) i = 0 := by rfl

/-- Decoding `x :: w` reads bit `x i` plus twice `decodeBits w i`. -/
@[simp, grind =]
theorem decodeBits_cons (x : ι → Fin 2) (w : List (ι → Fin 2)) (i : ι) :
    decodeBits (x :: w) i = (x i).val + 2 * decodeBits w i := by rfl

/-- Decoding `v ++ u` splits as `decodeBits v i + 2 ^ v.length * decodeBits u i`. -/
theorem decodeBits_append (v u : List (ι → Fin 2)) (i : ι) :
    decodeBits (v ++ u) i = decodeBits v i + 2 ^ v.length * decodeBits u i := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.cons_append, decodeBits_cons, ih, decodeBits_cons, List.length_cons, pow_succ']; ring

/-- Decoding an all-zero word `List.replicate L 0` yields `0` in every coordinate. -/
@[simp, grind =]
theorem decodeBits_replicate_zero (L : ℕ) (i : ι) :
    decodeBits (List.replicate L (0 : ι → Fin 2)) i = 0 := by
  induction L with | zero => rfl | succ L ih => simp [List.replicate_succ, ih]

/-- Every decoded value `decodeBits w i` is nonnegative. -/
theorem decodeBits_nonneg (w : List (ι → Fin 2)) (i : ι) : 0 ≤ decodeBits w i := by
  induction w with | nil => simp | cons x w ih => rw [decodeBits_cons]; omega

/-- Every decoded value `decodeBits w i` is strictly less than `2 ^ w.length`. -/
theorem decodeBits_lt_two_pow (w : List (ι → Fin 2)) (i : ι) :
    decodeBits w i < (2 : ℤ) ^ w.length := by
  induction w with | nil => simp | cons x w ih =>
    rw [decodeBits_cons, List.length_cons, pow_succ']; have := (x i).isLt; omega

/-- Parity bit `(z % 2).toNat` of an integer `z` in `Fin 2`. -/
def modTwoFin (z : ℤ) : Fin 2 :=
  ⟨(z % 2).toNat, by omega⟩

/-- Integer value of `modTwoFin z` equals `z % 2`. -/
@[simp]
theorem modTwoFin_val (z : ℤ) : ((modTwoFin z : Fin 2).val : ℤ) = z % 2 := by
  dsimp [modTwoFin]; omega

/-- Adding a multiple of `2` does not change `modTwoFin`. -/
@[simp]
theorem modTwoFin_add_two_mul (a b : ℤ) : modTwoFin (a + 2 * b) = modTwoFin a :=
  Fin.ext (Int.natCast_inj.mp (by rw [modTwoFin_val, modTwoFin_val, Int.add_mul_emod_self_left]))

/-- Little-endian 2-adic encoding of an integer vector `v : ι → ℤ` to length `L`. -/
def encodeBits : ℕ → (ι → ℤ) → List (ι → Fin 2)
  | 0, _ => []
  | L + 1, v => (fun i ↦ modTwoFin (v i)) :: encodeBits L (fun i ↦ v i / 2)

/-- Definitional unfolding of `encodeBits`. -/
theorem encodeBits_def (L : ℕ) (v : ι → ℤ) :
    encodeBits L v = match L with
      | 0 => [] | m + 1 => (fun i ↦ modTwoFin (v i)) :: encodeBits m (fun i ↦ v i / 2) := by
  cases L <;> rfl

/-- Length-`0` encoding produces the empty word. -/
@[simp, grind =]
theorem encodeBits_zero (v : ι → ℤ) : encodeBits 0 v = [] := by rfl

/-- Length-`(L + 1)` encoding emits `modTwoFin (v i)` and recurses on `v i / 2`. -/
@[simp, grind =]
theorem encodeBits_succ (L : ℕ) (v : ι → ℤ) :
    encodeBits (L + 1) v = (fun i ↦ modTwoFin (v i)) :: encodeBits L (fun i ↦ v i / 2) := by rfl

/-- Encoding to length `L` always produces a word of length `L`. -/
@[simp, grind =]
theorem length_encodeBits (L : ℕ) (v : ι → ℤ) : (encodeBits L v).length = L := by
  induction L generalizing v with | zero => simp | succ L ih => simp [ih]

/-- Decoding `encodeBits L v` recovers `v i % (2 : ℤ) ^ L` in every coordinate. -/
theorem decodeBits_encodeBits (L : ℕ) (v : ι → ℤ) (i : ι) :
    decodeBits (encodeBits L v) i = v i % (2 : ℤ) ^ L := by
  induction L generalizing v with
  | zero => simp
  | succ L ih =>
    rw [encodeBits_succ, decodeBits_cons, ih, modTwoFin_val]
    have hr0 := Int.emod_nonneg (v i) (by decide : (2 : ℤ) ≠ 0)
    have hr2 := Int.emod_lt_of_pos (v i) (by decide : (0 : ℤ) < 2)
    have hq0 := Int.emod_nonneg (v i / 2) (by positivity : (2 : ℤ) ^ L ≠ 0)
    have hq2 := Int.emod_lt_of_pos (v i / 2) (by positivity : (0 : ℤ) < (2 : ℤ) ^ L)
    have ha := Int.mul_ediv_add_emod (v i) 2
    have hb := Int.mul_ediv_add_emod (v i / 2) ((2 : ℤ) ^ L)
    have hpow : (2 : ℤ) ^ (L + 1) = 2 * (2 : ℤ) ^ L := pow_succ' 2 L
    have hdecomp : v i = (v i % 2 + 2 * ((v i / 2) % (2 : ℤ) ^ L)) +
        (2 : ℤ) ^ (L + 1) * ((v i / 2) / (2 : ℤ) ^ L) := by rw [hpow]; linarith
    have hlt : v i % 2 + 2 * ((v i / 2) % (2 : ℤ) ^ L) < (2 : ℤ) ^ (L + 1) := by rw [hpow]; linarith
    conv_rhs => rw [hdecomp]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) hlt]

/-- Decoding `encodeBits L v` is congruent to `v` modulo `2 ^ L` in every coordinate. -/
theorem decodeBits_encodeBits_modEq (L : ℕ) (v : ι → ℤ) (i : ι) :
    decodeBits (encodeBits L v) i ≡ v i [ZMOD (2 : ℤ) ^ L] := by
  rw [decodeBits_encodeBits]; exact Int.mod_modEq (v i) ((2 : ℤ) ^ L)

/-- Encoding the decoded value of a word `w` at length `w.length` recovers `w`. -/
@[simp, grind =]
theorem encodeBits_decodeBits (w : List (ι → Fin 2)) :
    encodeBits w.length (decodeBits w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons, encodeBits_succ]; congr 1
    · funext i; apply Fin.ext
      exact Int.natCast_inj.mp (by have := (x i).isLt; rw [modTwoFin_val, decodeBits_cons]; omega)
    · have hhalf : (fun i ↦ decodeBits (x :: w) i / 2) = decodeBits w := by
        funext i; have := (x i).isLt; rw [decodeBits_cons]; omega
      rw [hhalf, ih]

/-- Vectors congruent modulo `2 ^ L` in every coordinate have identical length-`L` encodings. -/
theorem encodeBits_modEq (L : ℕ) {u v : ι → ℤ}
    (h : ∀ i : ι, u i ≡ v i [ZMOD (2 : ℤ) ^ L]) : encodeBits L u = encodeBits L v := by
  induction L generalizing u v with
  | zero => rfl
  | succ L ih =>
    rw [encodeBits_succ, encodeBits_succ]
    have hmod2 : ∀ i : ι, u i % 2 = v i % 2 := fun i ↦ (Int.modEq_iff_dvd.mpr
      (dvd_trans ⟨(2 : ℤ) ^ L, pow_succ' 2 L⟩ (Int.modEq_iff_dvd.mp (h i).symm))).symm
    have hhalf : ∀ i : ι, u i / 2 ≡ v i / 2 [ZMOD (2 : ℤ) ^ L] := fun i ↦ by
      have hd : (2 : ℤ) ^ (L + 1) ∣ u i - v i := Int.modEq_iff_dvd.mp (h i).symm
      have hu := Int.mul_ediv_add_emod (u i) 2; have hv := Int.mul_ediv_add_emod (v i) 2
      have hm := hmod2 i; have hdiff : u i - v i = 2 * (u i / 2 - v i / 2) := by omega
      rw [pow_succ', hdiff] at hd; obtain ⟨k, hk⟩ := hd
      exact Int.modEq_iff_dvd.mpr ⟨-k, by linarith⟩
    congr 1
    · funext i; exact Fin.ext (Int.natCast_inj.mp (by rw [modTwoFin_val, modTwoFin_val, hmod2 i]))
    · exact ih hhalf

/-- Taking the length-`m` prefix of `encodeBits L v` for `m ≤ L` equals `encodeBits m v`. -/
theorem encodeBits_take {m L : ℕ} (hm : m ≤ L) (v : ι → ℤ) :
    (encodeBits L v).take m = encodeBits m v := by
  induction m generalizing L v with
  | zero => simp
  | succ m ih =>
    cases L with | zero => omega | succ L => simp [encodeBits_succ, ih (Nat.le_of_succ_le_succ hm)]

private theorem int_eq_of_forall_pow_two_emod_eq {x y : ℤ}
    (h : ∀ L : ℕ, x % (2 : ℤ) ^ L = y % (2 : ℤ) ^ L) : x = y := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (h (x - y).natAbs).symm; by_contra hne
  have hpos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have h2dvd : 2 ^ (x - y).natAbs ∣ (x - y).natAbs :=
    ⟨k.natAbs, by have := congrArg Int.natAbs hk; simpa [Int.natAbs_mul] using this⟩
  exact absurd (Nat.le_of_dvd hpos h2dvd) (Nat.not_le.mpr Nat.lt_two_pow_self)

end BitCoding

/-! ### 2. Affine 2-Adic Tree Automorphisms and `brunnerSidkiHom` -/

section AffineRepresentation

private theorem vecMul_modEq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℤ} {m : ℤ} {u v : ι → ℤ}
    (h : ∀ j : ι, u j ≡ v j [ZMOD m]) (i : ι) :
    Matrix.vecMul u M i ≡ Matrix.vecMul v M i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, show Matrix.vecMul v M i - Matrix.vecMul u M i =
      ∑ j : ι, (v j - u j) * M j i from by
    simp only [Matrix.vecMul, dotProduct, ← Finset.sum_sub_distrib, sub_mul]]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp (h j)) _

private theorem finite_abs_le_box {ι : Type*} [Finite ι] (R : ι → ℤ) :
    Finite { d : ι → ℤ // ∀ i : ι, |d i| ≤ R i } :=
  Finite.of_injective (fun c i ↦ ⟨c.val i, Finset.mem_Icc.mpr (abs_le.mp (c.property i))⟩)
    fun _ _ h ↦ Subtype.ext <| funext fun i ↦ congrArg Subtype.val (congrFun h i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Word map `w ↦ encodeBits w.length (decodeBits w ᵥ* A + c)` underlying `affine2AdicAut A c`. -/
def affine2AdicFun (A : GL ι ℤ) (c : ι → ℤ) (w : List (ι → Fin 2)) : List (ι → Fin 2) :=
  encodeBits w.length (Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) + c)

private theorem affine2AdicFun_comp (B A : GL ι ℤ) (d c : ι → ℤ) (w : List (ι → Fin 2)) :
    affine2AdicFun B d (affine2AdicFun A c w) =
      affine2AdicFun (A * B) (Matrix.vecMul c (B : Matrix ι ι ℤ) + d) w := by
  rw [affine2AdicFun, affine2AdicFun, length_encodeBits, affine2AdicFun]
  refine encodeBits_modEq w.length fun i ↦ ?_
  have hmod := (vecMul_modEq (M := (B : Matrix ι ι ℤ)) (decodeBits_encodeBits_modEq w.length
    (Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) + c)) i).add_right (d i)
  have halg : Matrix.vecMul (Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) + c)
      (B : Matrix ι ι ℤ) + d = Matrix.vecMul (decodeBits w) ((A * B : GL ι ℤ) : Matrix ι ι ℤ) +
        (Matrix.vecMul c (B : Matrix ι ι ℤ) + d) := by
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Units.val_mul, add_assoc]
  have hi := congrFun halg i; simp only [Pi.add_apply] at hi; rwa [hi] at hmod

private theorem affine2AdicFun_one_zero (w : List (ι → Fin 2)) :
    affine2AdicFun (1 : GL ι ℤ) 0 w = w := by simp [affine2AdicFun]

private theorem isTreeAutPerm_affine2Adic (A : GL ι ℤ) (c : ι → ℤ)
    (p : Equiv.Perm (List (ι → Fin 2))) (hp : ∀ w, p w = affine2AdicFun A c w) :
    IsTreeAutPerm p := by
  refine ⟨fun w ↦ by rw [hp]; exact length_encodeBits _ _, ?_⟩; rintro v w ⟨u, rfl⟩
  have hmod : ∀ i : ι, (Matrix.vecMul (decodeBits (v ++ u)) (A : Matrix ι ι ℤ) + c) i ≡
      (Matrix.vecMul (decodeBits v) (A : Matrix ι ι ℤ) + c) i [ZMOD (2 : ℤ) ^ v.length] := by
    intro i; refine (vecMul_modEq (fun j ↦ ?_) i).add_right (c i)
    rw [decodeBits_append]; exact Int.modEq_iff_dvd.mpr ⟨-decodeBits u j, by ring⟩
  have htake : (p (v ++ u)).take v.length = p v := by
    rw [hp, hp, affine2AdicFun, affine2AdicFun, encodeBits_take (by simp),
      encodeBits_modEq v.length hmod]
  rw [← htake]; exact List.take_prefix v.length _

/-- Affine 2-adic rooted tree automorphism `w ↦ encodeBits w.length (decodeBits w ᵥ* A + c)`
on `TreeAut (ι → Fin 2)`. -/
def affine2AdicAut (A : GL ι ℤ) (c : ι → ℤ) : TreeAut (ι → Fin 2) :=
  ⟨{ toFun := affine2AdicFun A c
     invFun := affine2AdicFun A⁻¹ (-Matrix.vecMul c ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ))
     left_inv := fun w ↦ by
       rw [affine2AdicFun_comp, mul_inv_cancel, add_neg_cancel, affine2AdicFun_one_zero]
     right_inv := fun w ↦ by
       rw [affine2AdicFun_comp, inv_mul_cancel, show Matrix.vecMul (-Matrix.vecMul c
         ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)) (A : Matrix ι ι ℤ) + c = 0 from by
           rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, A.inv_mul, Matrix.vecMul_one,
             neg_add_cancel], affine2AdicFun_one_zero] },
   by exact isTreeAutPerm_affine2Adic A c _ (fun _ ↦ rfl)⟩

/-- Evaluation of `affine2AdicAut A c` on a finite word `w : List (ι → Fin 2)`. -/
@[simp, grind =]
theorem affine2AdicAut_apply (A : GL ι ℤ) (c : ι → ℤ) (w : List (ι → Fin 2)) :
    affine2AdicAut A c w =
      encodeBits w.length (Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) + c) := by rfl

/-- Definitional unfolding of `affine2AdicAut` at finite words. -/
theorem affine2AdicAut_def (A : GL ι ℤ) (c : ι → ℤ) :
    (affine2AdicAut A c : List (ι → Fin 2) → List (ι → Fin 2)) = affine2AdicFun A c := by rfl

/-- The affine 2-adic automorphism with identity matrix and zero carry is `1`. -/
@[simp, grind =]
theorem affine2AdicAut_one : affine2AdicAut (1 : GL ι ℤ) 0 = 1 := by
  ext1 w; exact affine2AdicFun_one_zero w

/-- Composition law for affine 2-adic tree automorphisms:
`affine2AdicAut B d * affine2AdicAut A c = affine2AdicAut (A * B) (c ᵥ* B + d)`. -/
theorem affine2AdicAut_mul (B A : GL ι ℤ) (d c : ι → ℤ) : affine2AdicAut B d * affine2AdicAut A c =
    affine2AdicAut (A * B) (Matrix.vecMul c (B : Matrix ι ι ℤ) + d) := by
  ext1 w; exact affine2AdicFun_comp B A d c w

/-- Inversion law for affine 2-adic tree automorphisms. -/
theorem affine2AdicAut_inv (A : GL ι ℤ) (c : ι → ℤ) : (affine2AdicAut A c)⁻¹ =
    affine2AdicAut A⁻¹ (-Matrix.vecMul c ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)) := by
  apply mul_left_cancel (a := affine2AdicAut A c)
  rw [mul_inv_cancel, affine2AdicAut_mul, inv_mul_cancel, show Matrix.vecMul (-Matrix.vecMul c
    ((A⁻¹ : GL ι ℤ) : Matrix ι ι ℤ)) (A : Matrix ι ι ℤ) + c = 0 from by
      rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, A.inv_mul, Matrix.vecMul_one, neg_add_cancel],
    affine2AdicAut_one]

/-- One-step 2-adic carry transition induced by `(A, c)` on input letter `x : ι → Fin 2`. -/
def carryStep (A : GL ι ℤ) (c : ι → ℤ) (x : ι → Fin 2) : ι → ℤ :=
  fun i ↦ ((Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) (A : Matrix ι ι ℤ) + c) i) / 2

/-- Definitional unfolding of `carryStep`. -/
theorem carryStep_def (A : GL ι ℤ) (c : ι → ℤ) (x : ι → Fin 2) : carryStep A c x =
    fun i ↦ ((Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) (A : Matrix ι ι ℤ) + c) i) / 2 := by rfl

private theorem affine2AdicAut_cons_aux (A : GL ι ℤ) (c : ι → ℤ) (x : ι → Fin 2)
    (w : List (ι → Fin 2)) : affine2AdicAut A c (x :: w) =
      (fun i ↦ modTwoFin ((Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ))
        (A : Matrix ι ι ℤ) + c) i)) :: affine2AdicAut A (carryStep A c x) w := by
  rw [affine2AdicAut_apply, List.length_cons, encodeBits_succ, affine2AdicAut_apply]
  have hdec : decodeBits (x :: w) = (fun k ↦ ((x k : Fin 2) : ℤ)) + fun k ↦ 2 * decodeBits w k := by
    funext k; rw [decodeBits_cons, Pi.add_apply]
  have hlin : Matrix.vecMul (decodeBits (x :: w)) (A : Matrix ι ι ℤ) + c =
      (Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) (A : Matrix ι ι ℤ) + c) +
        (2 : ℤ) • Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) := by
    rw [hdec, Matrix.add_vecMul, show Matrix.vecMul (fun k ↦ (2 : ℤ) * decodeBits w k)
      (A : Matrix ι ι ℤ) = (2 : ℤ) • Matrix.vecMul (decodeBits w) (A : Matrix ι ι ℤ) from by
        rw [← Matrix.smul_vecMul]; rfl]; abel
  congr 1
  · funext i; have hli := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hli
    rw [Pi.add_apply, hli, modTwoFin_add_two_mul]; rfl
  · congr 1; funext i; have hli := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hli
    rw [Pi.add_apply, hli, Int.add_mul_ediv_left _ _ (by decide), carryStep_def, add_comm]; rfl

/-- First-level permutation formula for `affine2AdicAut A c` at letter `x` and coordinate `i`. -/
theorem firstLevelPerm_affine2AdicAut (A : GL ι ℤ) (c : ι → ℤ) (x : ι → Fin 2) (i : ι) :
    (affine2AdicAut A c).firstLevelPerm x i =
      modTwoFin ((Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) (A : Matrix ι ι ℤ) + c) i) := by
  have h := apply_cons (affine2AdicAut A c) x []
  rw [affine2AdicAut_cons_aux, List.cons.injEq] at h; exact congrFun h.1.symm i

/-- Single-letter section of `affine2AdicAut A c` at `x` equals
`affine2AdicAut A (carryStep A c x)`. -/
@[simp, grind =]
theorem restrictLetter_affine2AdicAut (A : GL ι ℤ) (c : ι → ℤ) (x : ι → Fin 2) :
    (affine2AdicAut A c).restrictLetter x = affine2AdicAut A (carryStep A c x) := by
  ext1 w; have h := apply_cons (affine2AdicAut A c) x w
  rw [affine2AdicAut_cons_aux, List.cons.injEq] at h; exact h.2.symm

/-- Joint faithfulness of `affine2AdicAut`: two affine 2-adic automorphisms coincide iff both
their linear matrix parts and their translation vectors agree. -/
theorem affine2AdicAut_eq_iff {A₁ A₂ : GL ι ℤ} {c₁ c₂ : ι → ℤ} :
    affine2AdicAut A₁ c₁ = affine2AdicAut A₂ c₂ ↔ A₁ = A₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hc : c₁ = c₂ := by
    funext i; refine int_eq_of_forall_pow_two_emod_eq fun L ↦ ?_
    have hw := congrArg (fun g : TreeAut (ι → Fin 2) ↦
      decodeBits (g (List.replicate L (0 : ι → Fin 2))) i) h
    have hdec : decodeBits (List.replicate L (0 : ι → Fin 2)) = 0 :=
      funext (decodeBits_replicate_zero L)
    simpa [affine2AdicAut_apply, decodeBits_encodeBits, hdec] using hw
  subst hc; refine ⟨Units.ext (Matrix.ext fun i j ↦ ?_), rfl⟩
  let x₀ : ι → Fin 2 := Pi.single i (1 : Fin 2)
  have hsub : (A₁ : Matrix ι ι ℤ) i j + c₁ j = (A₂ : Matrix ι ι ℤ) i j + c₁ j := by
    refine int_eq_of_forall_pow_two_emod_eq fun M ↦ ?_
    have hwM := congrArg (fun g : TreeAut (ι → Fin 2) ↦
      decodeBits (g (x₀ :: List.replicate M (0 : ι → Fin 2))) j) h
    have hx₀ : decodeBits (x₀ :: List.replicate M (0 : ι → Fin 2)) = Pi.single i (1 : ℤ) := by
      funext k; rw [decodeBits_cons, decodeBits_replicate_zero, mul_zero, add_zero]
      by_cases hk : k = i <;> simp [x₀, hk]
    have hvec (A : GL ι ℤ) : Matrix.vecMul (decodeBits (x₀ :: List.replicate M (0 : ι → Fin 2)))
        (A : Matrix ι ι ℤ) j = (A : Matrix ι ι ℤ) i j := by
      rw [hx₀]; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    simp only [affine2AdicAut_apply, List.length_cons, List.length_replicate,
      decodeBits_encodeBits, Pi.add_apply, hvec] at hwM
    exact Int.ModEq.of_dvd ⟨2, by rw [pow_succ]⟩ hwM
  exact (Int.add_left_inj (c₁ j)).mp hsub

/-- The Brunner–Sidki right-action representation `GL ι ℤ →* (TreeAut (ι → Fin 2))ᵐᵒᵖ` sending
`A` to `MulOpposite.op (affine2AdicAut A 0)`. -/
def brunnerSidkiHom : GL ι ℤ →* (TreeAut (ι → Fin 2))ᵐᵒᵖ where
  toFun A := MulOpposite.op (affine2AdicAut A 0)
  map_one' := by simp
  map_mul' A B := by apply MulOpposite.unop_injective; simp [affine2AdicAut_mul]

/-- Definitional unfolding of `brunnerSidkiHom`. -/
theorem brunnerSidkiHom_def (A : GL ι ℤ) :
    brunnerSidkiHom A = MulOpposite.op (affine2AdicAut A 0) := by rfl

/-- Unwrapping `brunnerSidkiHom A` recovers the linear 2-adic automorphism `affine2AdicAut A 0`. -/
@[simp, grind =]
theorem unop_brunnerSidkiHom (A : GL ι ℤ) : (brunnerSidkiHom A).unop = affine2AdicAut A 0 := by rfl

/-- The Brunner–Sidki representation `brunnerSidkiHom : GL ι ℤ →* (TreeAut (ι → Fin 2))ᵐᵒᵖ` is
injective (faithful). -/
theorem brunnerSidkiHom_injective : Function.Injective (brunnerSidkiHom (ι := ι)) := fun _ _ h ↦
  ((affine2AdicAut_eq_iff).mp (congrArg MulOpposite.unop h)).1

/-- Bounded integer carry box invariant under 2-adic transduction by `A : GL ι ℤ`: vectors `c`
satisfying `|c i| ≤ ∑ k, |A k i|` in every coordinate. -/
abbrev carryBox (A : GL ι ℤ) : Type _ :=
  { c : ι → ℤ // ∀ i : ι, |c i| ≤ ∑ k : ι, |(A : Matrix ι ι ℤ) k i| }

/-- Definitional unfolding of `carryBox A`. -/
theorem carryBox_def (A : GL ι ℤ) :
    carryBox A = { c : ι → ℤ // ∀ i : ι, |c i| ≤ ∑ k : ι, |(A : Matrix ι ι ℤ) k i| } := by rfl

/-- The carry box `carryBox A` is finite for any finite index type `ι`. -/
instance instFiniteCarryBox (A : GL ι ℤ) : Finite (carryBox A) :=
  finite_abs_le_box (fun i ↦ ∑ k : ι, |(A : Matrix ι ι ℤ) k i|)

/-- The zero vector belongs to `carryBox A`. -/
def carryBoxZero (A : GL ι ℤ) : carryBox A := ⟨0, fun i ↦ by
  simp only [Pi.zero_apply, abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩

/-- Zero carry vector witnesses `Inhabited (carryBox A)`. -/
instance instInhabitedCarryBox (A : GL ι ℤ) : Inhabited (carryBox A) := ⟨carryBoxZero A⟩

omit [DecidableEq ι] in
private theorem carryStep_mem_box {M : Matrix ι ι ℤ} {R : ι → ℤ}
    (hMR : ∀ i : ι, ∑ k : ι, |M k i| ≤ R i) {c : ι → ℤ} (hc : ∀ i : ι, |c i| ≤ R i)
    (x : ι → Fin 2) (i : ι) :
    |((Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) M + c) i) / 2| ≤ R i := by
  have hvec : |Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) M i| ≤ ∑ k : ι, |M k i| := by
    rw [Matrix.vecMul, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_); rw [abs_mul]
    have hx0 : (0 : ℤ) ≤ ((x k : Fin 2) : ℤ) := Int.natCast_nonneg _
    have hx1 : ((x k : Fin 2) : ℤ) ≤ 1 := by have := (x k).isLt; omega
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, hx1⟩) (abs_nonneg _)).trans_eq
      (one_mul _)
  set s : ℤ := (Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) M + c) i
  have h1 : |s| ≤ |Matrix.vecMul (fun k ↦ ((x k : Fin 2) : ℤ)) M i| + |c i| := abs_add_le _ _
  have hs : |s| ≤ 2 * R i := by have := hMR i; have := hc i; omega
  have hd := Int.mul_ediv_add_emod s 2; have h0 := Int.emod_nonneg s (by decide : (2 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos s (by decide : (0 : ℤ) < 2); rw [abs_le] at hs ⊢; omega

/-- Membership of `carryStep A c.1 x` in `carryBox A` whenever `c : carryBox A`. -/
theorem carryStep_mem_carryBox (A : GL ι ℤ) (c : carryBox A) (x : ι → Fin 2) :
    ∀ i : ι, |carryStep A c.val x i| ≤ ∑ k : ι, |(A : Matrix ι ι ℤ) k i| :=
  carryStep_mem_box (fun _ ↦ le_rfl) c.property x

/-- Finite-state invertible Mealy automaton on `carryBox A` realizing every affine 2-adic
automorphism `affine2AdicAut A c.1` for `c : carryBox A`. -/
def carryBoxMealy (A : GL ι ℤ) : MealyAutomaton (carryBox A) (ι → Fin 2) where
  output c := (affine2AdicAut A c.val).firstLevelPerm
  step c x := ⟨carryStep A c.val x, carryStep_mem_carryBox A c x⟩

private theorem boxMealy_toTreeAut {R : ι → ℤ}
    (M : MealyAutomaton { d : ι → ℤ // ∀ i : ι, |d i| ≤ R i } (ι → Fin 2)) (A : GL ι ℤ)
    (hout : ∀ d, M.output d = (affine2AdicAut A d.val).firstLevelPerm)
    (hstep : ∀ d x, (M.step d x).val = carryStep A d.val x)
    (c : { d : ι → ℤ // ∀ i : ι, |d i| ≤ R i }) : M.toTreeAut c = affine2AdicAut A c.val :=
  (M.eq_toTreeAut_of_wreathMk (g := fun d ↦ affine2AdicAut A d.val) (fun d ↦ by
    conv_lhs => rw [← wreathMk_firstLevelPerm_restrictLetter (affine2AdicAut A d.val)]
    rw [hout d]; refine congrArg (wreathMk _) (funext fun x ↦ ?_)
    rw [restrictLetter_affine2AdicAut, hstep d x]) c).symm

/-- Every state `c : carryBox A` in `carryBoxMealy A` induces `affine2AdicAut A c.1`. -/
@[simp, grind =]
theorem carryBoxMealy_toTreeAut (A : GL ι ℤ) (c : carryBox A) :
    (carryBoxMealy A).toTreeAut c = affine2AdicAut A c.val :=
  boxMealy_toTreeAut (carryBoxMealy A) A (fun _ ↦ rfl) (fun _ _ ↦ rfl) c

/-- Every automorphism in the image of `brunnerSidkiHom` is finite-state. -/
theorem isFiniteState_brunnerSidkiHom (A : GL ι ℤ) : (brunnerSidkiHom A).unop.IsFiniteState := by
  rw [unop_brunnerSidkiHom]; have h := (carryBoxMealy A).isFiniteState_toTreeAut (carryBoxZero A)
  rwa [carryBoxMealy_toTreeAut] at h

/-- Every affine 2-adic automorphism `affine2AdicAut A c` is finite-state. -/
theorem isFiniteState_affine2AdicAut (A : GL ι ℤ) (c : ι → ℤ) :
    (affine2AdicAut A c).IsFiniteState := by
  let R : ι → ℤ := fun i ↦ max (∑ k : ι, |(A : Matrix ι ι ℤ) k i|) |c i|
  let Q := { d : ι → ℤ // ∀ i : ι, |d i| ≤ R i }; have : Finite Q := finite_abs_le_box R
  let M : MealyAutomaton Q (ι → Fin 2) :=
    { output := fun d ↦ (affine2AdicAut A d.val).firstLevelPerm
      step := fun d x ↦ ⟨carryStep A d.val x, carryStep_mem_box
          (fun i ↦ le_max_left _ _) d.property x⟩ }
  let q₀ : Q := ⟨c, fun i ↦ le_max_right _ _⟩
  rw [← boxMealy_toTreeAut M A (fun _ ↦ rfl) (fun _ _ ↦ rfl) q₀]
  exact M.isFiniteState_toTreeAut q₀

/-- The Brunner–Sidki representation factored through the opposite of the finite-state subgroup
`(finiteStateSubgroup (ι → Fin 2))ᵐᵒᵖ`. -/
def brunnerSidkiFiniteStateHom : GL ι ℤ →* (finiteStateSubgroup (ι → Fin 2))ᵐᵒᵖ where
  toFun A := MulOpposite.op ⟨(brunnerSidkiHom A).unop,
    mem_finiteStateSubgroup_iff.mpr (isFiniteState_brunnerSidkiHom A)⟩
  map_one' := MulOpposite.unop_injective (Subtype.ext (by simp))
  map_mul' A B := MulOpposite.unop_injective (Subtype.ext (by
    change (brunnerSidkiHom (A * B)).unop = (brunnerSidkiHom B).unop * (brunnerSidkiHom A).unop
    simp [map_mul]))

/-- Definitional unfolding of `brunnerSidkiFiniteStateHom`. -/
theorem brunnerSidkiFiniteStateHom_def (A : GL ι ℤ) : brunnerSidkiFiniteStateHom A =
    MulOpposite.op ⟨(brunnerSidkiHom A).unop,
      mem_finiteStateSubgroup_iff.mpr (isFiniteState_brunnerSidkiHom A)⟩ := by rfl

/-- Coercing `(brunnerSidkiFiniteStateHom A).unop` to `TreeAut (ι → Fin 2)` recovers
`(brunnerSidkiHom A).unop`. -/
@[simp, grind =]
theorem coe_unop_brunnerSidkiFiniteStateHom (A : GL ι ℤ) :
    ((brunnerSidkiFiniteStateHom A).unop : TreeAut (ι → Fin 2)) = (brunnerSidkiHom A).unop := by rfl

/-- `brunnerSidkiFiniteStateHom` is injective. -/
theorem brunnerSidkiFiniteStateHom_injective :
    Function.Injective (brunnerSidkiFiniteStateHom (ι := ι)) := fun _ _ h ↦
  brunnerSidkiHom_injective
    (MulOpposite.unop_injective (congrArg Subtype.val (congrArg MulOpposite.unop h)))

end AffineRepresentation

/-! ### 3. Coordinate Permutations, Elementary Transvections, and Generation -/

section Permutations

variable {ι : Type*}

/-- Coordinate permutation `x ↦ x ∘ σ` on `ι → Fin 2` induced by `σ : Equiv.Perm ι`. -/
def coordPerm (σ : Equiv.Perm ι) : Equiv.Perm (ι → Fin 2) where
  toFun x := x ∘ σ; invFun x := x ∘ (σ⁻¹ : Equiv.Perm ι)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Definitional unfolding of `coordPerm σ`. -/
theorem coordPerm_def (σ : Equiv.Perm ι) : coordPerm σ =
    ⟨fun x ↦ x ∘ σ, fun x ↦ x ∘ (σ⁻¹ : Equiv.Perm ι),
      fun x ↦ by funext i; simp, fun x ↦ by funext i; simp⟩ := by rfl

/-- Evaluating `coordPerm σ` on `x` at coordinate `i` returns `x (σ i)`. -/
@[simp, grind =]
theorem coordPerm_apply (σ : Equiv.Perm ι) (x : ι → Fin 2) (i : ι) :
    coordPerm σ x i = x (σ i) := by rfl

private theorem vecMul_permutationGL [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (v : ι → ℤ) (j : ι) :
    Matrix.vecMul v (TauCeti.permutationGL (k := ℤ) σ : Matrix ι ι ℤ) j = v (σ j) := by
  rw [Matrix.vecMul, dotProduct]; simp [show ∀ a : ι,
    (TauCeti.permutationGL (k := ℤ) σ : Matrix ι ι ℤ) a j = if a = σ j then 1 else 0 from fun a ↦ by
      have h := TauCeti.coe_mul_permutationGL_apply (k := ℤ) (1 : GL ι ℤ) σ a j
      rw [one_mul] at h; simpa [Units.val_one, Matrix.one_apply] using h]

/-- The Brunner–Sidki image of a permutation matrix `TauCeti.permutationGL σ` is the $1$-state
constant-permutation automorphism `constPermAut (coordPerm σ)`. -/
theorem brunnerSidkiHom_permutationGL [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (brunnerSidkiHom (TauCeti.permutationGL σ)).unop = constPermAut (coordPerm σ) := by
  ext1 w; rw [unop_brunnerSidkiHom, affine2AdicAut_apply, constPermAut_apply_map]
  have hperm : ∀ u : List (ι → Fin 2),
      Matrix.vecMul (decodeBits u) (TauCeti.permutationGL (k := ℤ) σ : Matrix ι ι ℤ) =
        decodeBits (u.map (coordPerm σ)) := fun u ↦ by
    induction u with
    | nil => funext j; rw [vecMul_permutationGL, decodeBits_nil, List.map_nil, decodeBits_nil]
    | cons x u ih =>
      funext j; rw [vecMul_permutationGL, List.map_cons, decodeBits_cons, decodeBits_cons,
        coordPerm_apply, ← vecMul_permutationGL σ (decodeBits u) j, ih]
  rw [add_zero, hperm w, ← List.length_map (coordPerm σ), encodeBits_decodeBits]

end Permutations

section Transvections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem vecMul_transvectionUnit {i j : ι} (hij : i ≠ j) (c : ℤ) (v : ι → ℤ) (b : ι) :
    Matrix.vecMul v (TauCeti.transvectionUnit hij c : Matrix ι ι ℤ) b =
      v b + if b = j then c * v i else 0 := by
  rw [Matrix.vecMul, dotProduct, TauCeti.coe_transvectionUnit]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    mul_add, Finset.sum_add_distrib]
  congr 1; · simp [mul_ite]
  · by_cases hbj : b = j <;> [(subst hbj; simp [mul_comm]); simp [hbj, Ne.symm hbj]]

/-- Tree automorphism `(brunnerSidkiHom (TauCeti.transvectionUnit hij 1)).unop` realizing the
unit elementary transvection `1 + E_{i, j}`. -/
def transvectionAut {i j : ι} (hij : i ≠ j) : TreeAut (ι → Fin 2) :=
  (brunnerSidkiHom (TauCeti.transvectionUnit hij 1)).unop

/-- Definitional unfolding of `transvectionAut hij`. -/
theorem transvectionAut_def {i j : ι} (hij : i ≠ j) :
    transvectionAut hij = (brunnerSidkiHom (TauCeti.transvectionUnit hij 1)).unop := by rfl

/-- Carried elementary transvection
`affine2AdicAut (TauCeti.transvectionUnit hij 1) (Pi.single j 1)` appearing as the nontrivial
section of `transvectionAut hij`. -/
def transvectionCarryAut {i j : ι} (hij : i ≠ j) : TreeAut (ι → Fin 2) :=
  affine2AdicAut (TauCeti.transvectionUnit hij 1) (Pi.single j 1)

/-- Definitional unfolding of `transvectionCarryAut hij`. -/
theorem transvectionCarryAut_def {i j : ι} (hij : i ≠ j) :
    transvectionCarryAut hij =
      affine2AdicAut (TauCeti.transvectionUnit hij 1) (Pi.single j 1) := by rfl

/-- First-level permutation of `transvectionAut hij` adds bit `x i` to bit `x j`. -/
theorem firstLevelPerm_transvectionAut {i j : ι} (hij : i ≠ j) (x : ι → Fin 2) (b : ι) :
    (transvectionAut hij).firstLevelPerm x b = if b = j then x j + x i else x b := by
  rw [transvectionAut, unop_brunnerSidkiHom, firstLevelPerm_affine2AdicAut]; apply Fin.ext
  refine Int.natCast_inj.mp ?_
  rw [modTwoFin_val, Pi.add_apply, Pi.zero_apply, add_zero, vecMul_transvectionUnit, one_mul]
  by_cases hbj : b = j
  · subst hbj; simp only [↓reduceIte, Fin.val_add]; omega
  · simp only [hbj, ↓reduceIte, add_zero]; have := (x b).isLt; omega

/-- First-level permutation of `transvectionCarryAut hij` adds `x i + 1` to `x j`. -/
theorem firstLevelPerm_transvectionCarryAut {i j : ι} (hij : i ≠ j) (x : ι → Fin 2) (b : ι) :
    (transvectionCarryAut hij).firstLevelPerm x b = if b = j then x j + x i + 1 else x b := by
  rw [transvectionCarryAut, firstLevelPerm_affine2AdicAut]; apply Fin.ext
  refine Int.natCast_inj.mp ?_; rw [modTwoFin_val, Pi.add_apply, vecMul_transvectionUnit, one_mul]
  by_cases hbj : b = j
  · subst hbj; simp only [↓reduceIte, Pi.single_eq_same, Fin.val_add, Fin.val_one]; omega
  · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).isLt; omega

/-- Single-letter section of `transvectionAut hij` at `x` is `transvectionCarryAut hij` iff
`x i = 1 ∧ x j = 1`, and `transvectionAut hij` otherwise. -/
@[simp, grind =]
theorem restrictLetter_transvectionAut {i j : ι} (hij : i ≠ j) (x : ι → Fin 2) :
    (transvectionAut hij).restrictLetter x =
      if x i = 1 ∧ x j = 1 then transvectionCarryAut hij else transvectionAut hij := by
  rw [transvectionAut, unop_brunnerSidkiHom, restrictLetter_affine2AdicAut, transvectionCarryAut]
  have hbit : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  split_ifs with h <;> refine congrArg (affine2AdicAut _) (funext fun b ↦ ?_) <;>
    simp only [carryStep, Pi.add_apply, Pi.zero_apply, add_zero, vecMul_transvectionUnit, one_mul]
  · by_cases hbj : b = j
    · subst hbj; simp [h.1, h.2]
    · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).isLt; omega
  · by_cases hbj : b = j
    · subst hbj; rcases hbit (x i) with hxi | hxi <;> rcases hbit (x b) with hxb | hxb <;> simp_all
    · simp only [hbj, ↓reduceIte, add_zero]; have := (x b).isLt; omega

/-- Single-letter section of `transvectionCarryAut hij` at `x` is `transvectionAut hij` iff
`x i = 0 ∧ x j = 0`, and `transvectionCarryAut hij` otherwise. -/
@[simp, grind =]
theorem restrictLetter_transvectionCarryAut {i j : ι} (hij : i ≠ j) (x : ι → Fin 2) :
    (transvectionCarryAut hij).restrictLetter x =
      if x i = 0 ∧ x j = 0 then transvectionAut hij else transvectionCarryAut hij := by
  rw [transvectionCarryAut, restrictLetter_affine2AdicAut, transvectionAut, unop_brunnerSidkiHom]
  have hbit : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z ↦ by fin_cases z <;> simp
  split_ifs with h <;> refine congrArg (affine2AdicAut _) (funext fun b ↦ ?_) <;>
    simp only [carryStep, Pi.add_apply, Pi.zero_apply, vecMul_transvectionUnit, one_mul]
  · by_cases hbj : b = j
    · subst hbj; simp [h.1, h.2]
    · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).isLt; omega
  · by_cases hbj : b = j
    · subst hbj; rcases hbit (x i) with hxi | hxi <;> rcases hbit (x b) with hxb | hxb <;> simp_all
    · simp only [hbj, ↓reduceIte, add_zero, Pi.single_eq_of_ne hbj]; have := (x b).isLt; omega

end Transvections

/-! ### 4. Generation of $\mathrm{GL}_n(\mathbb{Z})$ and the Brunner–Sidki Image for $n \ge 2$ -/

section Generation

private def diagFlipGL {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : GL ι ℤ :=
  Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i (-1 : ℤˣ))

private theorem diagFlipGL_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i0 i1 : ι} (h10 : i1 ≠ i0) :
    let P : GL ι ℤ := TauCeti.permutationGL (Equiv.swap i0 i1)
    diagFlipGL i0 = TauCeti.transvectionUnit h10 1 * P * TauCeti.transvectionUnit h10 (-1) * P *
      TauCeti.transvectionUnit h10 1 * P := by
  intro P
  have hP (r s : ι) : (P : Matrix ι ι ℤ) r s = if r = Equiv.swap i0 i1 s then 1 else 0 := by
    have h := TauCeti.coe_mul_permutationGL_apply (k := ℤ) (1 : GL ι ℤ) (Equiv.swap i0 i1) r s
    rw [one_mul] at h; simpa [P, Units.val_one, Matrix.one_apply] using h
  have hPmul (M : Matrix ι ι ℤ) (r s : ι) :
      (M * (P : Matrix ι ι ℤ)) r s = M r (Equiv.swap i0 i1 s) := by
    rw [Matrix.mul_apply]; simp [show ∀ k, M r k * (P : Matrix ι ι ℤ) k s =
      if k = Equiv.swap i0 i1 s then M r k else 0 from fun k ↦ by rw [hP]; split_ifs <;> simp]
  have hMulT (c : ℤ) (M : Matrix ι ι ℤ) (r s : ι) :
      (M * (TauCeti.transvectionUnit h10 c : Matrix ι ι ℤ)) r s =
        if s = i0 then M r i0 + c * M r i1 else M r s := by
    rw [TauCeti.coe_transvectionUnit]
    by_cases hs : s = i0 <;> [(subst hs; simp [Matrix.mul_transvection_apply_same]); simp [hs]]
  have hT1 (r s : ι) : (TauCeti.transvectionUnit h10 (1 : ℤ) : Matrix ι ι ℤ) r s =
      (if r = s then 1 else 0) + (if r = i1 ∧ s = i0 then 1 else 0) := by
    simp [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.one_apply,
      Matrix.single_apply, eq_comm]
  apply Units.ext; ext a b
  change (Matrix.GeneralLinearGroup.diagonal (Pi.mulSingle i0 (-1 : ℤˣ)) : Matrix ι ι ℤ) a b = _
  rw [Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
  simp only [Units.val_mul, hPmul, hMulT, hT1]
  by_cases ha0 : a = i0
  · by_cases hb0 : b = i0
    · simp [ha0, hb0, h10, h10.symm]
    · by_cases hb1 : b = i1 <;> [simp [ha0, hb1, h10, h10.symm];
        simp [ha0, hb0, Ne.symm hb0, h10.symm, Equiv.swap_apply_of_ne_of_ne hb0 hb1]]
  · by_cases ha1 : a = i1
    · by_cases hb0 : b = i0
      · simp [ha1, hb0, h10]
      · by_cases hb1 : b = i1 <;> [simp [ha1, hb1, h10];
          simp [ha1, hb0, Ne.symm hb1, Equiv.swap_apply_of_ne_of_ne hb0 hb1]]
    · by_cases hb0 : b = i0
      · simp [hb0, ha0, ha1]
      · by_cases hb1 : b = i1 <;> [simp [hb1, ha0, ha1];
          simp [ha0, ha1, hb0, Equiv.swap_apply_of_ne_of_ne hb0 hb1]]

/-- For `2 ≤ n`, `GL (Fin n) ℤ` is generated by the single elementary transvection
`transvectionUnit h10 1` together with the coordinate swap permutation matrices. -/
theorem closure_transvectionUnit_swap_eq_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure ({TauCeti.transvectionUnit (mt (congrArg Fin.val) Nat.one_ne_zero :
      (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩) (1 : ℤ)} ∪
      {TauCeti.permutationGL (Equiv.swap i j) | (i : Fin n) (j : Fin n) (_ : i < j)}) = ⊤ := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have h10 : i1 ≠ i0 := mt (congrArg Fin.val) Nat.one_ne_zero
  let H := Subgroup.closure ({TauCeti.transvectionUnit h10 (1 : ℤ)} ∪
    {TauCeti.permutationGL (Equiv.swap i j) | (i : Fin n) (j : Fin n) (_ : i < j)})
  -- Step 1: every permutation matrix lies in `H`.
  have hT10 : TauCeti.transvectionUnit h10 (1 : ℤ) ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hswap : ∀ i j : Fin n, TauCeti.permutationGL (k := ℤ) (Equiv.swap i j) ∈ H := by
    intro i j; rcases lt_trichotomy i j with hij | rfl | hij
    · exact Subgroup.subset_closure (Or.inr ⟨i, j, hij, rfl⟩)
    · rw [Equiv.swap_self]; change TauCeti.permutationGL (1 : Equiv.Perm (Fin n)) ∈ H; simp [H]
    · rw [Equiv.swap_comm]; exact Subgroup.subset_closure (Or.inr ⟨j, i, hij, rfl⟩)
  have hperm : ∀ σ : Equiv.Perm (Fin n), TauCeti.permutationGL (k := ℤ) σ ∈ H := fun σ ↦ by
    have hmem : σ ∈ Subgroup.closure { τ : Equiv.Perm (Fin n) | τ.IsSwap } :=
      (Equiv.Perm.closure_isSwap (α := Fin n)).symm ▸ Subgroup.mem_top σ
    induction hmem using Subgroup.closure_induction with
    | mem τ hτ => obtain ⟨i, j, _, rfl⟩ := hτ; exact hswap i j
    | one => simp [H]
    | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact H.mul_mem ih₁ ih₂
    | inv _ _ ih => rw [map_inv]; exact H.inv_mem ih
  -- Step 2: every elementary transvection `T_{i, j}(c)` lies in `H` via permutation conjugation.
  have htrans1 : ∀ {i j : Fin n} (hij : i ≠ j), TauCeti.transvectionUnit hij (1 : ℤ) ∈ H := by
    intro i j hij; let τ₁ : Equiv.Perm (Fin n) := Equiv.swap i1 i
    let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ i0) j; let σ : Equiv.Perm (Fin n) := (τ₂ * τ₁)⁻¹
    have hτ₁_ne : τ₁ i0 ≠ i := by
      have : τ₁ i1 = i := Equiv.swap_apply_left i1 i; rw [← this]; exact τ₁.injective.ne h10.symm
    have hσi1 : σ⁻¹ i1 = i := by
      simp only [σ, inv_inv, Equiv.Perm.mul_apply, τ₁, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁_ne.symm hij
    have hσi0 : σ⁻¹ i0 = j := by simp [σ, τ₂]
    have hconj := TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := ℤ) σ h10 1
    rw [TauCeti.transvectionUnit_congr (σ.symm.injective.ne h10) hij hσi1 hσi0 1] at hconj
    rw [← hconj]; exact H.mul_mem (H.mul_mem (H.inv_mem (hperm σ)) hT10) (hperm σ)
  have htrans : ∀ {i j : Fin n} (hij : i ≠ j) (c : ℤ), TauCeti.transvectionUnit hij c ∈ H :=
    fun hij c ↦ by
      rw [show TauCeti.transvectionUnit hij c = (TauCeti.transvectionUnit hij 1) ^ c from by
        simpa using map_zpow (TauCeti.transvectionHom (n := Fin n) (A := ℤ) hij)
          (Multiplicative.ofAdd (1 : ℤ)) c]
      exact H.zpow_mem (htrans1 hij) c
  -- Step 3: all determinant-`1` matrices lie in `H` since transvections generate `SL_n(ℤ)`.
  have hSL_mem : ∀ s ∈ Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
      Matrix.TransvectionStruct (Fin n) ℤ → Matrix.SpecialLinearGroup (Fin n) ℤ)),
      Matrix.SpecialLinearGroup.toGL s ∈ H := fun s hs ↦ by
    induction hs using Subgroup.closure_induction with
    | mem _ ht => obtain ⟨t, rfl⟩ := ht; rw [Matrix.TransvectionStruct.toSpecialLinearGroup_def,
        TauCeti.toGL_transvection_eq_transvectionUnit]; exact htrans t.hij t.c
    | one => simp [H]
    | mul _ _ _ _ ihx ihy => rw [map_mul]; exact H.mul_mem ihx ihy
    | inv _ _ ihx => rw [map_inv]; exact H.inv_mem ihx
  have hSL : ∀ A : GL (Fin n) ℤ, Matrix.GeneralLinearGroup.det A = 1 → A ∈ H := fun A hdet ↦ by
    let s : Matrix.SpecialLinearGroup (Fin n) ℤ :=
      ⟨A.val, by rw [← Matrix.GeneralLinearGroup.val_det_apply, hdet, Units.val_one]⟩
    have hs : s ∈ Subgroup.closure (Set.range (Matrix.TransvectionStruct.toSpecialLinearGroup :
        Matrix.TransvectionStruct (Fin n) ℤ → Matrix.SpecialLinearGroup (Fin n) ℤ)) := by
      rw [Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top]
      exact Subgroup.mem_top s
    exact (show Matrix.SpecialLinearGroup.toGL s = A from Units.ext rfl) ▸ hSL_mem s hs
  -- Step 4: the sign-flip matrix `diagFlipGL i0` lies in `H`, covering `det A = -1`.
  have hdiag0 : diagFlipGL i0 ∈ H := by
    rw [diagFlipGL_eq_prod h10]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (htrans h10 1) (hswap i0 i1))
      (htrans h10 (-1))) (hswap i0 i1)) (htrans h10 1)) (hswap i0 i1)
  rw [eq_top_iff]; intro A _; change A ∈ H
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with hdet | hdet
  · exact hSL A hdet
  · have hdet2 : Matrix.GeneralLinearGroup.det (diagFlipGL i0 * A) = 1 := by
      dsimp [diagFlipGL] at *
      rw [map_mul, TauCeti.det_diagGL, Fintype.prod_pi_mulSingle', hdet]; decide
    simpa [mul_assoc] using H.mul_mem (H.inv_mem hdiag0) (hSL (diagFlipGL i0 * A) hdet2)

/-- For `2 ≤ n`, the image `(brunnerSidkiHom (ι := Fin n)).range` in
`(TreeAut (Fin n → Fin 2))ᵐᵒᵖ` is generated by `brunnerSidkiHom (transvectionUnit h10 1)` and
the permutation images `brunnerSidkiHom (permutationGL (Equiv.swap i j))` (`i < j`). -/
theorem closure_brunnerSidki_generators_eq_range {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure ({brunnerSidkiHom (TauCeti.transvectionUnit
      (mt (congrArg Fin.val) Nat.one_ne_zero : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩)
      (1 : ℤ))} ∪ {brunnerSidkiHom (TauCeti.permutationGL (Equiv.swap i j)) |
        (i : Fin n) (j : Fin n) (_ : i < j)}) = (brunnerSidkiHom (ι := Fin n)).range := by
  let h10 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := mt (congrArg Fin.val) Nat.one_ne_zero
  let S : Set (GL (Fin n) ℤ) := {TauCeti.transvectionUnit h10 (1 : ℤ)} ∪
    {TauCeti.permutationGL (Equiv.swap i j) | (i : Fin n) (j : Fin n) (_ : i < j)}
  have him : brunnerSidkiHom '' S =
      ({brunnerSidkiHom (TauCeti.transvectionUnit h10 (1 : ℤ))} ∪
        {brunnerSidkiHom (TauCeti.permutationGL (Equiv.swap i j)) |
          (i : Fin n) (j : Fin n) (_ : i < j)}) := by
    ext g; simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨A, rfl | ⟨i, j, hij, rfl⟩, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨i, j, hij, rfl⟩]
    · rintro (rfl | ⟨i, j, hij, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr ⟨i, j, hij, rfl⟩, rfl⟩
  rw [← him, ← MonoidHom.map_closure, closure_transvectionUnit_swap_eq_top hn,
    ← MonoidHom.range_eq_map]

end Generation

end TreeAut.BrunnerSidki
