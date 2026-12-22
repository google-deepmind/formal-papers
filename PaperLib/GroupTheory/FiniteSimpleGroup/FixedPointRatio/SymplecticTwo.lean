module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FixedPointRatio.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Even-Characteristic Symplectic Affine Action and Fixed-Point-Ratio Exclusion at $1/3$

This module formalizes (under standard Lean axioms) the affine action of $\mathrm{Sp}_{2m}(2)$ on
the zero set of the hyperbolic ($\varepsilon = \mathrm{true}$, Witt sign $+$) and elliptic
($\varepsilon = \mathrm{false}$, Witt sign $-$) quadratic forms `symplecticStandardQuad ε m`, the
exact coset model for $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon_{2m}(2)$, the zero-count
classification for arbitrary quadratic forms on finite-dimensional $\mathbb{F}_2$-vector spaces,
and the exclusion of fixed point ratio $1/3$ for $\mathrm{Sp}_{2m}(2)$ acting on
$\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon_{2m}(2)$ when $m \ge 5$ (equivalently when the
degree exceeds $276$ for $m \ge 3$).

## Main declarations

- `Matrix.SymplecticGroup.natCard_zero_symplecticStandardQuad_true`,
  `Matrix.SymplecticGroup.natCard_zero_symplecticStandardQuad_false`,
  `Matrix.SymplecticGroup.card_zero_symplecticStandardQuad`: exact zero counts
  $2^{2m-1} \pm 2^{m-1} = 2^{m-1}(2^m \pm 1)$ for $m \ge 1$.
- `Matrix.SymplecticGroup.symplecticTransvection`,
  `Matrix.SymplecticGroup.symplecticTransvection_mulVec`,
  `Matrix.SymplecticGroup.symplecticTransvection_sq`,
  `Matrix.SymplecticGroup.symplecticTransvection_inv`,
  `Matrix.SymplecticGroup.symplecticStandardQuad_transvection`,
  `Matrix.SymplecticGroup.symplecticStandardQuad_transvection_of_eq_zero`: symplectic
  transvections over $\mathbb{F}_2$ and their transformation law on `symplecticStandardQuad`.
- `Matrix.SymplecticGroup.symplecticQuadShift`,
  `Matrix.SymplecticGroup.symplecticQuadShift_spec`,
  `Matrix.SymplecticGroup.symplecticQuadShift_unique`,
  `Matrix.SymplecticGroup.symplecticQuadShift_one`,
  `Matrix.SymplecticGroup.symplecticQuadShift_mul`,
  `Matrix.SymplecticGroup.symplecticQuadShift_eq_zero_iff`,
  `Matrix.SymplecticGroup.symplecticQuadShift_quad_eq_zero`,
  `Matrix.SymplecticGroup.symplecticQuadShift_transvection`: the $1$-cocycle shifting
  `symplecticStandardQuad ε m` along $\mathrm{Sp}_{2m}(2)$.
- `Matrix.SymplecticGroup.SymplecticQuadZero`,
  `Matrix.SymplecticGroup.symplecticQuadZeroEquivSubtype`,
  `Matrix.SymplecticGroup.symplecticQuadZero_isPretransitive`,
  `Matrix.SymplecticGroup.symplecticQuadZero_stabilizer_zero`,
  `Matrix.SymplecticGroup.symplectic_quotient_isPermActionEquiv`,
  `Matrix.SymplecticGroup.symplectic_quotient_natCard`: transitive affine action on the zero
  locus, permutation isomorphism with $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon_{2m}(2)$, and
  degree formula $2^{m-1}(2^m \pm 1)$.
- `Matrix.SymplecticGroup.natCard_zero_quadraticForm_zmod_two`,
  `Matrix.SymplecticGroup.natCard_zero_quadraticForm_zmod_two_dichotomy`: Dickson-style zero-count
  classification for any quadratic form on a finite-dimensional $\mathbb{F}_2$-vector space.
- `Matrix.SymplecticGroup.symplectic_quotient_fpr_ne_one_third_of_five_le`,
  `Matrix.SymplecticGroup.symplectic_quotient_fpr_ne_one_third_of_gt_276`: fixed-point-ratio
  exclusion ($\ne 1/3$) for $m \ge 5$ and for degree $> 276$ with $m \ge 3$.

## References

* Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete
  Classification*, arXiv:2608.12526 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

/-! ### Private algebraic helpers for `ZMod 2` and `stdSympForm` -/

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod_two_neg_eq (a : ZMod 2) : -a = a := by
  fin_cases a <;> rfl

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

private lemma zmod_two_eq_add_iff (a b c : ZMod 2) : a = b + c ↔ b = a + c := by
  revert a b c
  decide

private lemma stdSympForm_zmod_two_eq_sum (m : ℕ) (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) u v =
      ∑ i : Fin m, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  rw [stdSympForm_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.J, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, neg_mul, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib, mul_neg]
  have hneg : ∀ x : ZMod 2, -x = x := zmod_two_neg_eq
  rw [hneg, ← Finset.sum_add_distrib]

private lemma stdSympForm_zmod_two_symm (m : ℕ) (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) u v = stdSympForm m (ZMod 2) v u := by
  rw [stdSympForm_antisymm, zmod_two_neg_eq]

private lemma stdSympForm_zmod_two_add_left (m : ℕ) (u₁ u₂ v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) (u₁ + u₂) v =
      stdSympForm m (ZMod 2) u₁ v + stdSympForm m (ZMod 2) u₂ v := by
  simp only [stdSympForm_def, add_dotProduct]

private lemma stdSympForm_zmod_two_add_right (m : ℕ) (u v₁ v₂ : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) u (v₁ + v₂) =
      stdSympForm m (ZMod 2) u v₁ + stdSympForm m (ZMod 2) u v₂ := by
  simp only [stdSympForm_def, Matrix.mulVec_add, dotProduct_add]

private lemma stdSympForm_zmod_two_smul_left (m : ℕ) (c : ZMod 2)
    (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) (c • u) v = c * stdSympForm m (ZMod 2) u v := by
  simp only [stdSympForm_def, smul_dotProduct, smul_eq_mul]

private lemma stdSympForm_zmod_two_smul_right (m : ℕ) (c : ZMod 2)
    (u v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) u (c • v) = c * stdSympForm m (ZMod 2) u v := by
  simp only [stdSympForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma stdSympForm_zmod_two_zero_left (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    stdSympForm m (ZMod 2) 0 v = 0 := by
  simp only [stdSympForm_def, zero_dotProduct]

private lemma stdSympForm_zmod_two_nondegenerate {m : ℕ} {u : (Fin m ⊕ Fin m) → ZMod 2}
    (hu : ∀ x, stdSympForm m (ZMod 2) u x = 0) : u = 0 := by
  funext k
  rcases k with i | i
  · have h := hu (Pi.single (Sum.inr i) 1)
    rw [stdSympForm_zmod_two_eq_sum] at h
    simpa [Pi.single_apply] using h
  · have h := hu (Pi.single (Sum.inl i) 1)
    rw [stdSympForm_zmod_two_eq_sum] at h
    simpa [Pi.single_apply] using h

private lemma vec_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    x = ∑ k : ι, x k • Pi.single k (1 : ZMod 2) := by
  ext j
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

private lemma stdSympForm_zmod_two_linear_repr {m : ℕ}
    (f : ((Fin m ⊕ Fin m) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    let u : (Fin m ⊕ Fin m) → ZMod 2 := fun k ↦ match k with
      | Sum.inl i => f (Pi.single (Sum.inr i) 1)
      | Sum.inr i => f (Pi.single (Sum.inl i) 1)
    ∀ x, f x = stdSympForm m (ZMod 2) u x := by
  intro u x
  conv_lhs => rw [vec_eq_sum_single x]
  rw [map_sum f (fun k ↦ x k • Pi.single k 1) Finset.univ, Fintype.sum_sum_type,
    stdSympForm_zmod_two_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, smul_eq_mul, u]
  ring

/-! ### Section 1: Zero-counts of `symplecticStandardQuad` -/

private def tailVec {m : ℕ} (v : (Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) :
    (Fin m ⊕ Fin m) → ZMod 2 :=
  Sum.elim (fun i ↦ v (Sum.inl i.succ)) (fun i ↦ v (Sum.inr i.succ))

private lemma symplecticStandardQuad_true_succ (m : ℕ)
    (v : (Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) :
    symplecticStandardQuad true (m + 1) v =
      v (Sum.inl 0) * v (Sum.inr 0) + symplecticStandardQuad true m (tailVec v) := by
  rw [symplecticStandardQuad_true_apply, symplecticStandardQuad_true_apply, Fin.sum_univ_succ]
  rfl

private lemma symplecticStandardQuad_false_succ_succ (m : ℕ)
    (v : (Fin (m + 2) ⊕ Fin (m + 2)) → ZMod 2) :
    symplecticStandardQuad false (m + 2) v =
      v (Sum.inl 0) * v (Sum.inr 0) + symplecticStandardQuad false (m + 1) (tailVec v) := by
  rw [symplecticStandardQuad_false_succ_apply, symplecticStandardQuad_false_succ_apply,
    Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, tailVec, Sum.elim_inl,
    Sum.elim_inr]
  ring

private def splitHeadEquiv (m : ℕ) :
    ((Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) ≃
      (ZMod 2 × ZMod 2) × ((Fin m ⊕ Fin m) → ZMod 2) where
  toFun v := ((v (Sum.inl 0), v (Sum.inr 0)), tailVec v)
  invFun p := Sum.elim (Fin.cons p.1.1 (fun i ↦ p.2 (Sum.inl i)))
    (Fin.cons p.1.2 (fun i ↦ p.2 (Sum.inr i)))
  left_inv v := by
    funext k
    rcases k with i | i
    · refine Fin.cases rfl (fun _ ↦ rfl) i
    · refine Fin.cases rfl (fun _ ↦ rfl) i
  right_inv p := by
    ext k
    · rfl
    · rfl
    · rcases k with i | i <;> rfl

private lemma natCard_zero_step {m : ℕ}
    (Q : ((Fin (m + 1) ⊕ Fin (m + 1)) → ZMod 2) → ZMod 2)
    (Q' : ((Fin m ⊕ Fin m) → ZMod 2) → ZMod 2)
    (hQ : ∀ v, Q v = v (Sum.inl 0) * v (Sum.inr 0) + Q' (tailVec v)) :
    Nat.card {v // Q v = 0} = 2 * Nat.card {w // Q' w = 0} + 2 ^ (2 * m) := by
  let V' := (Fin m ⊕ Fin m) → ZMod 2
  let P := ZMod 2 × ZMod 2
  let e₁ : {v // Q v = 0} ≃ {p : P × V' // p.1.1 * p.1.2 + Q' p.2 = 0} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨splitHeadEquiv m v, by
        have hv' := hv
        rw [hQ v] at hv'
        exact hv'⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨(splitHeadEquiv m).symm p, by
        rw [hQ ((splitHeadEquiv m).symm p)]
        have h1 : ((splitHeadEquiv m).symm p) (Sum.inl 0) = p.1.1 := rfl
        have h2 : ((splitHeadEquiv m).symm p) (Sum.inr 0) = p.1.2 := rfl
        have h3 : tailVec ((splitHeadEquiv m).symm p) = p.2 := by
          funext k
          rcases k with i | i <;> rfl
        rw [h1, h2, h3]
        exact hp⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext ((splitHeadEquiv m).symm_apply_apply v)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((splitHeadEquiv m).apply_symm_apply p) }
  let e₂ : {p : P × V' // p.1.1 * p.1.2 + Q' p.2 = 0} ≃
      ({a : P // a.1 * a.2 = 0} × {w : V' // Q' w = 0}) ⊕
        ({a : P // a.1 * a.2 = 1} × {w : V' // Q' w = 1}) :=
    { toFun := fun ⟨⟨a, w⟩, hp⟩ ↦
        if hw : Q' w = 0 then
          Sum.inl (⟨a, by simpa [hw] using hp⟩, ⟨w, hw⟩)
        else
          have hw1 : Q' w = 1 := (zmod_two_eq_zero_or_one (Q' w)).resolve_left hw
          have ha1 : a.1 * a.2 = 1 := by
            have : a.1 * a.2 + 1 = 0 := by simpa [hw1] using hp
            exact (zmod_two_add_eq_zero_iff (a.1 * a.2) 1).mp this
          Sum.inr (⟨a, ha1⟩, ⟨w, hw1⟩)
      invFun := fun s ↦ match s with
        | Sum.inl (⟨a, ha⟩, ⟨w, hw⟩) => ⟨(a, w), by simp [ha, hw]⟩
        | Sum.inr (⟨a, ha⟩, ⟨w, hw⟩) => ⟨(a, w), by
            rw [ha, hw]; exact zmod_two_add_self 1⟩
      left_inv := fun ⟨⟨a, w⟩, hp⟩ ↦ by
        by_cases hw : Q' w = 0 <;> simp [hw]
      right_inv := fun s ↦ by
        rcases s with ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ | ⟨⟨a, ha⟩, ⟨w, hw⟩⟩
        · simp [hw]
        · have hne : Q' w ≠ 0 := by rw [hw]; decide
          simp [hne] }
  let e₃ : V' ≃ {w : V' // Q' w = 0} ⊕ {w : V' // Q' w = 1} :=
    { toFun := fun w ↦
        if hw : Q' w = 0 then Sum.inl ⟨w, hw⟩
        else Sum.inr ⟨w, (zmod_two_eq_zero_or_one (Q' w)).resolve_left hw⟩
      invFun := fun s ↦ match s with | Sum.inl w => w.val | Sum.inr w => w.val
      left_inv := fun w ↦ by by_cases hw : Q' w = 0 <;> simp [hw]
      right_inv := fun s ↦ by
        rcases s with ⟨w, hw⟩ | ⟨w, hw⟩
        · simp [hw]
        · have hne : Q' w ≠ 0 := by rw [hw]; decide
          simp [hne] }
  have hV' : Nat.card V' = 2 ^ (2 * m) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
      ZMod.card 2, two_mul]
  have hsum : Nat.card {w : V' // Q' w = 0} + Nat.card {w : V' // Q' w = 1} = 2 ^ (2 * m) := by
    rw [← hV', Nat.card_congr e₃, Nat.card_sum]
  have ha0 : Nat.card {a : P // a.1 * a.2 = 0} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have ha1 : Nat.card {a : P // a.1 * a.2 = 1} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_sum, Nat.card_prod, Nat.card_prod, ha0, ha1]
  change 3 * Nat.card {w : V' // Q' w = 0} + 1 * Nat.card {w : V' // Q' w = 1} =
    2 * Nat.card {w : V' // Q' w = 0} + 2 ^ (2 * m)
  omega

/-- Exact count of vectors where the hyperbolic quadratic form `symplecticStandardQuad true m`
vanishes ($2^{2m-1} + 2^{m-1}$ for $m \ge 1$). -/
theorem natCard_zero_symplecticStandardQuad_true (m : ℕ) (hm : 1 ≤ m) :
    Nat.card {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad true m v = 0} =
      2 ^ (2 * m - 1) + 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    change Nat.card {v : (Fin 1 ⊕ Fin 1) → ZMod 2 // symplecticStandardQuad true 1 v = 0} = 3
    rw [Nat.card_eq_fintype_card]
    decide
  | succ k hk ih =>
    have hstep := natCard_zero_step (fun v ↦ symplecticStandardQuad true (k + 1) v)
      (fun w ↦ symplecticStandardQuad true k w) (symplecticStandardQuad_true_succ k)
    rw [hstep, ih]
    have h1 : 2 * k - 1 + 1 = 2 * k := by omega
    have h2 : k - 1 + 1 = k := by omega
    have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h3]
    calc
      2 * (2 ^ (2 * k - 1) + 2 ^ (k - 1)) + 2 ^ (2 * k)
          = 2 ^ (2 * k - 1 + 1) + 2 ^ (k - 1 + 1) + 2 ^ (2 * k) := by
            rw [pow_succ', pow_succ']; ring
      _ = 2 ^ (2 * k) + 2 ^ k + 2 ^ (2 * k) := by rw [h1, h2]
      _ = 2 ^ (2 * k + 1) + 2 ^ k := by rw [pow_succ']; ring

/-- Exact count of vectors where the elliptic quadratic form `symplecticStandardQuad false m`
vanishes ($2^{2m-1} - 2^{m-1}$ for $m \ge 1$). -/
theorem natCard_zero_symplecticStandardQuad_false (m : ℕ) (hm : 1 ≤ m) :
    Nat.card {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad false m v = 0} =
      2 ^ (2 * m - 1) - 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    change Nat.card {v : (Fin 1 ⊕ Fin 1) → ZMod 2 // symplecticStandardQuad false 1 v = 0} = 1
    rw [Nat.card_eq_fintype_card]
    decide
  | succ k hk ih =>
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    have hstep := natCard_zero_step (fun v ↦ symplecticStandardQuad false (r + 2) v)
      (fun w ↦ symplecticStandardQuad false (r + 1) w)
      (symplecticStandardQuad_false_succ_succ r)
    rw [hstep, ih]
    have hle : 2 ^ r ≤ 2 ^ (2 * r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
    have h2 : r + 1 - 1 = r := by omega
    have h3 : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
    have h4 : r + 1 + 1 - 1 = r + 1 := by omega
    rw [h1, h2, h3, h4]
    zify [hle, show 2 ^ (r + 1) ≤ 2 ^ (2 * r + 3) from
      Nat.pow_le_pow_right (by omega) (by omega)]
    ring

/-- Factored zero count $2^{m-1}(2^m \pm 1)$ for `symplecticStandardQuad ε m` when $m \ge 1$. -/
theorem card_zero_symplecticStandardQuad (ε : Bool) (m : ℕ) (hm : 1 ≤ m) :
    Nat.card {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad ε m v = 0} =
      2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) := by
  have h2m : 2 * m - 1 = (m - 1) + m := by omega
  cases ε with
  | true =>
    rw [natCard_zero_symplecticStandardQuad_true m hm, h2m, pow_add]
    simp [mul_add]
  | false =>
    rw [natCard_zero_symplecticStandardQuad_false m hm, h2m, pow_add]
    simp [Nat.mul_sub_left_distrib]

/-! ### Section 2: Symplectic transvections over `ZMod 2` -/

private lemma transvectionMatrix_mulVec (m : ℕ) (v x : (Fin m ⊕ Fin m) → ZMod 2) :
    (1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1))).mulVec x =
      x + stdSympForm m (ZMod 2) v x • v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  calc
    ∑ j : Fin m ⊕ Fin m, v i * stdSympForm m (ZMod 2) v (Pi.single j 1) * x j
        = (∑ j : Fin m ⊕ Fin m, x j * stdSympForm m (ZMod 2) v (Pi.single j 1)) * v i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = stdSympForm m (ZMod 2) v (∑ j : Fin m ⊕ Fin m, x j • Pi.single j 1) * v i := by
          congr 1
          rw [stdSympForm_def, Matrix.mulVec_sum, dotProduct_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← stdSympForm_def, stdSympForm_zmod_two_smul_right]
    _ = stdSympForm m (ZMod 2) v x * v i := by
          rw [← vec_eq_sum_single x]

private lemma transvectionMatrix_mem_symplecticGroup (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    (1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1))) ∈
      Matrix.symplecticGroup (Fin m) (ZMod 2) := by
  rw [_root_.SymplecticGroup.mem_iff']
  let M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2) :=
    1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1))
  have hform : ∀ u w, stdSympForm m (ZMod 2) (M.mulVec u) (M.mulVec w) =
      stdSympForm m (ZMod 2) u w := by
    intro u w
    simp only [M, transvectionMatrix_mulVec]
    rw [stdSympForm_zmod_two_add_left, stdSympForm_zmod_two_add_right,
      stdSympForm_zmod_two_add_right, stdSympForm_zmod_two_smul_left,
      stdSympForm_zmod_two_smul_right, stdSympForm_zmod_two_smul_left,
      stdSympForm_zmod_two_smul_right, stdSympForm_self]
    simp only [mul_zero, add_zero]
    rw [stdSympForm_zmod_two_symm m v u]
    have hsum : stdSympForm m (ZMod 2) v w * stdSympForm m (ZMod 2) u v +
        stdSympForm m (ZMod 2) u v * stdSympForm m (ZMod 2) v w = 0 := by
      rw [mul_comm (stdSympForm m (ZMod 2) v w)]
      exact zmod_two_add_self _
    linear_combination hsum
  ext i j
  have h := hform (Pi.single i 1) (Pi.single j 1)
  have hleft : stdSympForm m (ZMod 2) (M.mulVec (Pi.single i 1)) (M.mulVec (Pi.single j 1)) =
      (Mᵀ * Matrix.J (Fin m) (ZMod 2) * M) i j := by
    calc
      stdSympForm m (ZMod 2) (M.mulVec (Pi.single i 1)) (M.mulVec (Pi.single j 1))
          = (Mᵀ).transpose.mulVec (Pi.single i 1) ⬝ᵥ
              (Matrix.J (Fin m) (ZMod 2)).mulVec (M.mulVec (Pi.single j 1)) := by
            rw [stdSympForm_def, Matrix.transpose_transpose]
      _ = Matrix.vecMul (Pi.single i 1) Mᵀ ⬝ᵥ
            (Matrix.J (Fin m) (ZMod 2)).mulVec (M.mulVec (Pi.single j 1)) := by
            rw [Matrix.mulVec_transpose]
      _ = Pi.single i 1 ⬝ᵥ
            (Mᵀ).mulVec ((Matrix.J (Fin m) (ZMod 2)).mulVec (M.mulVec (Pi.single j 1))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = Pi.single i 1 ⬝ᵥ ((Mᵀ * Matrix.J (Fin m) (ZMod 2) * M).mulVec (Pi.single j 1)) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Mᵀ * Matrix.J (Fin m) (ZMod 2) * M) i j := by
            rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
              Matrix.col_apply]
  have hright : stdSympForm m (ZMod 2) (Pi.single i 1) (Pi.single j 1) =
      Matrix.J (Fin m) (ZMod 2) i j := by
    rw [stdSympForm_def, Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct,
      one_mul, Matrix.col_apply]
  rw [← hleft, ← hright, h]

/-- The symplectic transvection $T_v(x) = x + \omega(v, x) v$ in $\mathrm{Sp}_{2m}(2)$ for
$v \in \mathbb{F}_2^{2m}$. -/
def symplecticTransvection (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    Matrix.symplecticGroup (Fin m) (ZMod 2) :=
  ⟨1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1)),
    transvectionMatrix_mem_symplecticGroup m v⟩

private lemma symplecticTransvection_def_aux (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    (symplecticTransvection m v : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)) =
      1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1)) := rfl

/-- Definitional unfolding of `symplecticTransvection`. -/
theorem symplecticTransvection_def (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    (symplecticTransvection m v : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)) =
      1 + Matrix.of (fun i j ↦ v i * stdSympForm m (ZMod 2) v (Pi.single j 1)) :=
  symplecticTransvection_def_aux m v

/-- Action of the symplectic transvection `symplecticTransvection m v` on a vector $x$. -/
@[simp]
theorem symplecticTransvection_mulVec (m : ℕ) (v x : (Fin m ⊕ Fin m) → ZMod 2) :
    (symplecticTransvection m v : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)).mulVec x =
      x + stdSympForm m (ZMod 2) v x • v :=
  transvectionMatrix_mulVec m v x

/-- Every symplectic transvection over $\mathbb{F}_2$ squares to the identity. -/
@[simp]
theorem symplecticTransvection_sq (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticTransvection m v ^ 2 = 1 := by
  rw [sq]
  ext i j
  have hmul :
      ((symplecticTransvection m v * symplecticTransvection m v :
          Matrix.symplecticGroup (Fin m) (ZMod 2)) :
          Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)).mulVec (Pi.single j 1) =
        (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)).mulVec (Pi.single j 1) := by
    rw [MulMemClass.coe_mul, ← Matrix.mulVec_mulVec, symplecticTransvection_mulVec,
      symplecticTransvection_mulVec, stdSympForm_zmod_two_add_right,
      stdSympForm_zmod_two_smul_right, stdSympForm_self, mul_zero, add_zero, add_assoc,
      ← two_smul (ZMod 2) (stdSympForm m (ZMod 2) v (Pi.single j 1) • v),
      show (2 : ZMod 2) = 0 from rfl, zero_smul, add_zero, Matrix.one_mulVec]
  have hi := congrFun hmul i
  simpa [Matrix.mulVec_single] using hi

/-- Every symplectic transvection over $\mathbb{F}_2$ is self-inverse. -/
@[simp]
theorem symplecticTransvection_inv (m : ℕ) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    (symplecticTransvection m v)⁻¹ = symplecticTransvection m v :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using symplecticTransvection_sq m v)

/-- Transformation of `symplecticStandardQuad ε m` under a symplectic transvection $T_v$. -/
theorem symplecticStandardQuad_transvection (ε : Bool) (m : ℕ)
    (v x : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticStandardQuad ε m
        ((symplecticTransvection m v : Matrix _ _ _).mulVec x) =
      symplecticStandardQuad ε m x +
        (symplecticStandardQuad ε m v + 1) * stdSympForm m (ZMod 2) v x := by
  rw [symplecticTransvection_mulVec, QuadraticMap.map_add (symplecticStandardQuad ε m),
    QuadraticMap.map_smul, smul_eq_mul, polar_symplecticStandardQuad,
    stdSympForm_zmod_two_smul_right, stdSympForm_zmod_two_symm m x v, zmod_two_mul_self]
  ring

/-- When $Q_\varepsilon(v) = 0$, the transvection $T_v$ shifts $Q_\varepsilon(x)$ by
$\omega(v, x)$. -/
theorem symplecticStandardQuad_transvection_of_eq_zero (ε : Bool) (m : ℕ)
    {v : (Fin m ⊕ Fin m) → ZMod 2} (hv : symplecticStandardQuad ε m v = 0)
    (x : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticStandardQuad ε m
        ((symplecticTransvection m v : Matrix _ _ _).mulVec x) =
      symplecticStandardQuad ε m x + stdSympForm m (ZMod 2) v x := by
  rw [symplecticStandardQuad_transvection, hv, zero_add, one_mul]

/-! ### Section 3: Affine $1$-cocycle action on `{v | Q_ε(v) = 0}` and coset isomorphism -/

/-- The unique shift vector $u(g) \in \mathbb{F}_2^{2m}$ representing the linear functional
$x \mapsto Q_\varepsilon(g^{-1} x) - Q_\varepsilon(x)$ via $\omega(u(g), x)$. -/
def symplecticQuadShift (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) : (Fin m ⊕ Fin m) → ZMod 2 :=
  fun k ↦ match k with
    | Sum.inl i =>
        symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
          (Pi.single (Sum.inr i) 1)) -
          symplecticStandardQuad ε m (Pi.single (Sum.inr i) 1)
    | Sum.inr i =>
        symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
          (Pi.single (Sum.inl i) 1)) -
          symplecticStandardQuad ε m (Pi.single (Sum.inl i) 1)

private lemma symplecticQuadShift_def_aux (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    symplecticQuadShift ε m g = fun k ↦ match k with
      | Sum.inl i =>
          symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
            (Pi.single (Sum.inr i) 1)) -
            symplecticStandardQuad ε m (Pi.single (Sum.inr i) 1)
      | Sum.inr i =>
          symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
            (Pi.single (Sum.inl i) 1)) -
            symplecticStandardQuad ε m (Pi.single (Sum.inl i) 1) := rfl

/-- Definitional unfolding of `symplecticQuadShift`. -/
theorem symplecticQuadShift_def (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    symplecticQuadShift ε m g = fun k ↦ match k with
      | Sum.inl i =>
          symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
            (Pi.single (Sum.inr i) 1)) -
            symplecticStandardQuad ε m (Pi.single (Sum.inr i) 1)
      | Sum.inr i =>
          symplecticStandardQuad ε m ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
            (Pi.single (Sum.inl i) 1)) -
            symplecticStandardQuad ε m (Pi.single (Sum.inl i) 1) :=
  symplecticQuadShift_def_aux ε m g

/-- Fundamental identity of `symplecticQuadShift`:
$Q_\varepsilon(g^{-1} x) = Q_\varepsilon(x) + \omega(u(g), x)$. -/
theorem symplecticQuadShift_spec (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) (x : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticStandardQuad ε m
        ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x) =
      symplecticStandardQuad ε m x +
        stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) x := by
  let Q := symplecticStandardQuad ε m
  let A := (g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val
  let f : ((Fin m ⊕ Fin m) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ Q (A.mulVec z) - Q z
      map_add' := fun z₁ z₂ ↦ by
        rw [Matrix.mulVec_add, QuadraticMap.map_add (symplecticStandardQuad ε m),
          QuadraticMap.map_add (symplecticStandardQuad ε m), polar_symplecticStandardQuad,
          polar_symplecticStandardQuad, stdSympForm_mulVec g⁻¹ z₁ z₂]
        ring
      map_smul' := fun c z ↦ by
        simp only [Matrix.mulVec_smul, QuadraticMap.map_smul, smul_eq_mul, RingHom.id_apply,
          zmod_two_mul_self]
        ring }
  have hrepr := stdSympForm_zmod_two_linear_repr f x
  have hf : f x = Q (A.mulVec x) - Q x := rfl
  change Q (A.mulVec x) = Q x + stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) x
  have hshift : (fun k ↦ match k with
      | Sum.inl i => f (Pi.single (Sum.inr i) 1)
      | Sum.inr i => f (Pi.single (Sum.inl i) 1)) = symplecticQuadShift ε m g := by
    funext k
    rcases k with i | i <;> rfl
  rw [← hshift, ← hrepr, hf]
  ring

/-- Uniqueness of the shift vector `symplecticQuadShift ε m g`. -/
theorem symplecticQuadShift_unique (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) {u : (Fin m ⊕ Fin m) → ZMod 2}
    (hu : ∀ x, symplecticStandardQuad ε m
        ((g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x) =
      symplecticStandardQuad ε m x + stdSympForm m (ZMod 2) u x) :
    u = symplecticQuadShift ε m g := by
  apply sub_eq_zero.mp
  apply stdSympForm_zmod_two_nondegenerate
  intro x
  have h1 := hu x
  have h2 := symplecticQuadShift_spec ε m g x
  have hneg : (-symplecticQuadShift ε m g) = symplecticQuadShift ε m g :=
    funext fun k ↦ zmod_two_neg_eq _
  rw [sub_eq_add_neg, hneg, stdSympForm_zmod_two_add_left]
  have hEq : stdSympForm m (ZMod 2) u x =
      stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) x := by
    have h12 : symplecticStandardQuad ε m x + stdSympForm m (ZMod 2) u x =
        symplecticStandardQuad ε m x + stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) x :=
      h1.symm.trans h2
    exact add_left_cancel h12
  rw [hEq, zmod_two_add_self]

/-- The shift vector at the identity element is $0$. -/
@[simp]
theorem symplecticQuadShift_one (ε : Bool) (m : ℕ) :
    symplecticQuadShift ε m 1 = 0 := by
  symm
  apply symplecticQuadShift_unique
  intro x
  rw [inv_one, OneMemClass.coe_one, Matrix.one_mulVec, stdSympForm_zmod_two_zero_left, add_zero]

/-- $1$-cocycle law for `symplecticQuadShift`: $u(g_1 g_2) = u(g_1) + g_1 u(g_2)$. -/
theorem symplecticQuadShift_mul (ε : Bool) (m : ℕ)
    (g₁ g₂ : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    symplecticQuadShift ε m (g₁ * g₂) =
      symplecticQuadShift ε m g₁ + g₁.val.mulVec (symplecticQuadShift ε m g₂) := by
  symm
  apply symplecticQuadShift_unique
  intro x
  have hinv : ((g₁ * g₂)⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x =
      (g₂⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec
        ((g₁⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x) := by
    rw [_root_.mul_inv_rev, MulMemClass.coe_mul, Matrix.mulVec_mulVec]
  have hmul_id : (g₁ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)) *
      (g₁⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel g₁)
  have hadj : stdSympForm m (ZMod 2) (symplecticQuadShift ε m g₂)
        ((g₁⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x) =
      stdSympForm m (ZMod 2) (g₁.val.mulVec (symplecticQuadShift ε m g₂)) x := by
    conv_rhs => rw [← Matrix.one_mulVec x, ← hmul_id, ← Matrix.mulVec_mulVec]
    exact (stdSympForm_mulVec g₁ (symplecticQuadShift ε m g₂)
      ((g₁⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x)).symm
  rw [hinv, symplecticQuadShift_spec ε m g₂, symplecticQuadShift_spec ε m g₁,
    stdSympForm_zmod_two_add_left, hadj, add_assoc]

/-- The shift vector vanishes if and only if $g \in \mathrm{O}^\varepsilon(2m, 2)$. -/
theorem symplecticQuadShift_eq_zero_iff (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    symplecticQuadShift ε m g = 0 ↔ g ∈ symplecticOrthogonalSubgroup ε m := by
  rw [mem_symplecticOrthogonalSubgroup_iff]
  constructor
  · intro h0 v
    have hinv : g⁻¹ ∈ symplecticOrthogonalSubgroup ε m := by
      rw [mem_symplecticOrthogonalSubgroup_iff]
      intro x
      rw [symplecticQuadShift_spec ε m g x, h0, stdSympForm_zmod_two_zero_left, add_zero]
    have hg : g ∈ symplecticOrthogonalSubgroup ε m := by
      simpa only [inv_inv] using (symplecticOrthogonalSubgroup ε m).inv_mem hinv
    exact mem_symplecticOrthogonalSubgroup_iff.mp hg v
  · intro hg
    have hinv : g⁻¹ ∈ symplecticOrthogonalSubgroup ε m :=
      (symplecticOrthogonalSubgroup ε m).inv_mem (mem_symplecticOrthogonalSubgroup_iff.mpr hg)
    symm
    apply symplecticQuadShift_unique
    intro x
    rw [mem_symplecticOrthogonalSubgroup_iff.mp hinv x, stdSympForm_zmod_two_zero_left, add_zero]

private lemma symplecticStandardQuad_mulVec_add_shift (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) (v : (Fin m ⊕ Fin m) → ZMod 2) :
    symplecticStandardQuad ε m (g.val.mulVec v + symplecticQuadShift ε m g) =
      symplecticStandardQuad ε m v +
        symplecticStandardQuad ε m (symplecticQuadShift ε m g) := by
  have hgv : symplecticStandardQuad ε m (g.val.mulVec v) =
      symplecticStandardQuad ε m v +
        stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) (g.val.mulVec v) := by
    have hspec := symplecticQuadShift_spec ε m g (g.val.mulVec v)
    have hmul : (g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val * g.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel g)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at hspec
    exact (zmod_two_eq_add_iff _ _ _).mp hspec
  rw [QuadraticMap.map_add (symplecticStandardQuad ε m), polar_symplecticStandardQuad, hgv,
    stdSympForm_zmod_two_symm m (g.val.mulVec v) (symplecticQuadShift ε m g)]
  have hcancel : stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) (g.val.mulVec v) +
      stdSympForm m (ZMod 2) (symplecticQuadShift ε m g) (g.val.mulVec v) = 0 :=
    zmod_two_add_self _
  linear_combination hcancel

/-- For every $g \in \mathrm{Sp}_{2m}(2)$, the shift vector `symplecticQuadShift ε m g` is
$Q_\varepsilon$-isotropic. -/
theorem symplecticQuadShift_quad_eq_zero (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    symplecticStandardQuad ε m (symplecticQuadShift ε m g) = 0 := by
  by_cases hm : m = 0
  · subst hm
    have h0 : symplecticQuadShift ε 0 g = 0 := Subsingleton.elim _ _
    rw [h0, map_zero]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    by_contra hne
    have h1 : symplecticStandardQuad ε m (symplecticQuadShift ε m g) = 1 :=
      (zmod_two_eq_zero_or_one _).resolve_left hne
    let V := (Fin m ⊕ Fin m) → ZMod 2
    let Q := symplecticStandardQuad ε m
    let u := symplecticQuadShift ε m g
    have hmul_id : (g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val * g.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel g)
    have hid_mul : g.val * (g⁻¹ : Matrix.symplecticGroup (Fin m) (ZMod 2)).val = 1 :=
      congrArg Subtype.val (mul_inv_cancel g)
    let e : {v : V // Q v = 0} ≃ {v : V // Q v = 1} :=
      { toFun := fun ⟨v, hv⟩ ↦ ⟨g.val.mulVec v + u, by
          show Q (g.val.mulVec v + u) = 1
          rw [symplecticStandardQuad_mulVec_add_shift, hv, zero_add, h1]⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨(g⁻¹).val.mulVec (w + u), by
          show Q ((g⁻¹).val.mulVec (w + u)) = 0
          have hlin : g.val.mulVec ((g⁻¹).val.mulVec (w + u)) + u = w := by
            rw [Matrix.mulVec_mulVec, hid_mul, Matrix.one_mulVec, add_assoc,
              show u + u = 0 from funext fun i ↦ zmod_two_add_self (u i), add_zero]
          have hsw := symplecticStandardQuad_mulVec_add_shift ε m g ((g⁻¹).val.mulVec (w + u))
          rw [hlin, hw, h1] at hsw
          have hadd := (zmod_two_eq_add_iff 1 (Q ((g⁻¹).val.mulVec (w + u))) 1).mp hsw
          simpa [zmod_two_add_self] using hadd⟩
        left_inv := fun ⟨v, _⟩ ↦ Subtype.ext <| by
          have hu2 : u + u = 0 := funext fun i ↦ zmod_two_add_self (u i)
          dsimp only
          rw [add_assoc, hu2, add_zero, Matrix.mulVec_mulVec, hmul_id, Matrix.one_mulVec]
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| by
          have hu2 : u + u = 0 := funext fun i ↦ zmod_two_add_self (u i)
          dsimp only
          rw [Matrix.mulVec_mulVec, hid_mul, Matrix.one_mulVec, add_assoc, hu2, add_zero] }
    let ePart : V ≃ {v : V // Q v = 0} ⊕ {v : V // Q v = 1} :=
      { toFun := fun v ↦
          if hv : Q v = 0 then Sum.inl ⟨v, hv⟩
          else Sum.inr ⟨v, (zmod_two_eq_zero_or_one (Q v)).resolve_left hv⟩
        invFun := fun s ↦ match s with | Sum.inl v => v.val | Sum.inr v => v.val
        left_inv := fun v ↦ by by_cases hv : Q v = 0 <;> simp [hv]
        right_inv := fun s ↦ by
          rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
          · simp [hv]
          · have hne0 : Q v ≠ 0 := by rw [hv]; decide
            simp [hne0] }
    have hV : Nat.card V = 2 ^ (2 * m) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
        ZMod.card 2, two_mul]
    have hsum : Nat.card {v : V // Q v = 0} + Nat.card {v : V // Q v = 1} = 2 ^ (2 * m) := by
      rw [← hV, Nat.card_congr ePart, Nat.card_sum]
    have heq : Nat.card {v : V // Q v = 0} = Nat.card {v : V // Q v = 1} := Nat.card_congr e
    have h2m : 2 * m = (2 * m - 1) + 1 := by omega
    have hhalf : Nat.card {v : V // Q v = 0} = 2 ^ (2 * m - 1) := by
      rw [← heq, h2m, pow_succ'] at hsum
      omega
    have hpos : 0 < 2 ^ (m - 1) := Nat.one_le_two_pow
    cases ε with
    | true =>
      have hcard := natCard_zero_symplecticStandardQuad_true m hm1
      rw [hhalf] at hcard
      omega
    | false =>
      have hcard := natCard_zero_symplecticStandardQuad_false m hm1
      rw [hhalf] at hcard
      have hle : 2 ^ (m - 1) ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- The shift vector of a symplectic transvection $T_v$ at a $Q_\varepsilon$-isotropic vector
$v$ equals $v$. -/
theorem symplecticQuadShift_transvection (ε : Bool) (m : ℕ)
    {v : (Fin m ⊕ Fin m) → ZMod 2} (hv : symplecticStandardQuad ε m v = 0) :
    symplecticQuadShift ε m (symplecticTransvection m v) = v := by
  symm
  apply symplecticQuadShift_unique
  intro x
  rw [symplecticTransvection_inv]
  exact symplecticStandardQuad_transvection_of_eq_zero ε m hv x

/-- The zero locus $\{v \in \mathbb{F}_2^{2m} \mid Q_\varepsilon(v) = 0\}$ equipped with the
affine action of $\mathrm{Sp}_{2m}(2)$. -/
@[ext]
structure SymplecticQuadZero (ε : Bool) (m : ℕ) where
  /-- The underlying vector in $\mathbb{F}_2^{2m}$. -/
  val : (Fin m ⊕ Fin m) → ZMod 2
  /-- Proof that `symplecticStandardQuad ε m` vanishes on `val`. -/
  quad_eq_zero : symplecticStandardQuad ε m val = 0

instance instDecidableEqSymplecticQuadZero (ε : Bool) (m : ℕ) :
    DecidableEq (SymplecticQuadZero ε m) := fun a b ↦
  decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ SymplecticQuadZero.ext h, fun h ↦ congrArg SymplecticQuadZero.val h⟩

/-- Equivalence between `SymplecticQuadZero ε m` and the corresponding subtype of
$\mathbb{F}_2^{2m}$. -/
def symplecticQuadZeroEquivSubtype (ε : Bool) (m : ℕ) :
    SymplecticQuadZero ε m ≃
      {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad ε m v = 0} where
  toFun x := ⟨x.val, x.quad_eq_zero⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma symplecticQuadZeroEquivSubtype_apply_aux (ε : Bool) (m : ℕ)
    (x : SymplecticQuadZero ε m) :
    (symplecticQuadZeroEquivSubtype ε m x).val = x.val := rfl

/-- Evaluation of `symplecticQuadZeroEquivSubtype`. -/
@[simp]
theorem symplecticQuadZeroEquivSubtype_apply (ε : Bool) (m : ℕ)
    (x : SymplecticQuadZero ε m) :
    (symplecticQuadZeroEquivSubtype ε m x).val = x.val :=
  symplecticQuadZeroEquivSubtype_apply_aux ε m x

private lemma symplecticQuadZeroEquivSubtype_symm_apply_aux (ε : Bool) (m : ℕ)
    (v : {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad ε m v = 0}) :
    ((symplecticQuadZeroEquivSubtype ε m).symm v).val = v.val := rfl

/-- Evaluation of the inverse of `symplecticQuadZeroEquivSubtype`. -/
@[simp]
theorem symplecticQuadZeroEquivSubtype_symm_apply (ε : Bool) (m : ℕ)
    (v : {v : (Fin m ⊕ Fin m) → ZMod 2 // symplecticStandardQuad ε m v = 0}) :
    ((symplecticQuadZeroEquivSubtype ε m).symm v).val = v.val :=
  symplecticQuadZeroEquivSubtype_symm_apply_aux ε m v

instance instFintypeSymplecticQuadZero (ε : Bool) (m : ℕ) :
    Fintype (SymplecticQuadZero ε m) :=
  Fintype.ofEquiv _ (symplecticQuadZeroEquivSubtype ε m).symm

instance instZeroSymplecticQuadZero (ε : Bool) (m : ℕ) : Zero (SymplecticQuadZero ε m) where
  zero := ⟨0, map_zero _⟩

/-- Underlying vector of `0 : SymplecticQuadZero ε m`. -/
@[simp]
theorem symplecticQuadZero_zero_val (ε : Bool) (m : ℕ) :
    (0 : SymplecticQuadZero ε m).val = 0 := rfl

instance instMulActionSymplecticQuadZero (ε : Bool) (m : ℕ) :
    MulAction (Matrix.symplecticGroup (Fin m) (ZMod 2)) (SymplecticQuadZero ε m) where
  smul g x := ⟨g.val.mulVec x.val + symplecticQuadShift ε m g, by
    rw [symplecticStandardQuad_mulVec_add_shift, x.quad_eq_zero,
      symplecticQuadShift_quad_eq_zero, zero_add]⟩
  one_smul x := by
    refine SymplecticQuadZero.ext ?_
    change (1 : Matrix.symplecticGroup (Fin m) (ZMod 2)).val.mulVec x.val +
      symplecticQuadShift ε m 1 = x.val
    rw [symplecticQuadShift_one, OneMemClass.coe_one, Matrix.one_mulVec, add_zero]
  mul_smul g₁ g₂ x := by
    refine SymplecticQuadZero.ext ?_
    change (g₁ * g₂).val.mulVec x.val + symplecticQuadShift ε m (g₁ * g₂) =
      g₁.val.mulVec (g₂.val.mulVec x.val + symplecticQuadShift ε m g₂) +
        symplecticQuadShift ε m g₁
    rw [MulMemClass.coe_mul, ← Matrix.mulVec_mulVec, symplecticQuadShift_mul,
      Matrix.mulVec_add]
    abel

private lemma symplecticQuadZero_smul_val_aux (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) (x : SymplecticQuadZero ε m) :
    (g • x).val = g.val.mulVec x.val + symplecticQuadShift ε m g := rfl

/-- Underlying-vector formula for the affine action of $\mathrm{Sp}_{2m}(2)$ on
`SymplecticQuadZero ε m`. -/
@[simp]
theorem symplecticQuadZero_smul_val (ε : Bool) (m : ℕ)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) (x : SymplecticQuadZero ε m) :
    (g • x).val = g.val.mulVec x.val + symplecticQuadShift ε m g :=
  symplecticQuadZero_smul_val_aux ε m g x

/-- Exact cardinality of `SymplecticQuadZero ε m` for $m \ge 1$. -/
theorem symplecticQuadZero_natCard (ε : Bool) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (SymplecticQuadZero ε m) =
      2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) := by
  rw [Nat.card_congr (symplecticQuadZeroEquivSubtype ε m),
    card_zero_symplecticStandardQuad ε m hm]

/-- The affine action of $\mathrm{Sp}_{2m}(2)$ on `SymplecticQuadZero ε m` is transitive. -/
theorem symplecticQuadZero_isPretransitive (ε : Bool) (m : ℕ) :
    MulAction.IsPretransitive (Matrix.symplecticGroup (Fin m) (ZMod 2))
      (SymplecticQuadZero ε m) := by
  refine ⟨fun x y ↦ ?_⟩
  refine ⟨symplecticTransvection m y.val * symplecticTransvection m x.val, ?_⟩
  have hx : symplecticTransvection m x.val • (0 : SymplecticQuadZero ε m) = x := by
    ext i
    simp [symplecticQuadShift_transvection ε m x.quad_eq_zero]
  have hy : symplecticTransvection m y.val • (0 : SymplecticQuadZero ε m) = y := by
    ext i
    simp [symplecticQuadShift_transvection ε m y.quad_eq_zero]
  rw [mul_smul]
  have hxx : symplecticTransvection m x.val • x = 0 := by
    conv_lhs => arg 2; rw [← hx]
    rw [← mul_smul, ← sq, symplecticTransvection_sq, one_smul]
  rw [hxx, hy]

/-- The stabilizer of $0 \in \mathrm{SymplecticQuadZero}(\varepsilon, m)$ under the affine action
equals $\mathrm{O}^\varepsilon(2m, 2)$. -/
theorem symplecticQuadZero_stabilizer_zero (ε : Bool) (m : ℕ) :
    MulAction.stabilizer (Matrix.symplecticGroup (Fin m) (ZMod 2))
        (0 : SymplecticQuadZero ε m) =
      symplecticOrthogonalSubgroup ε m := by
  ext g
  rw [MulAction.mem_stabilizer_iff, SymplecticQuadZero.ext_iff, symplecticQuadZero_smul_val,
    symplecticQuadZero_zero_val, Matrix.mulVec_zero, zero_add,
    symplecticQuadShift_eq_zero_iff]

/-- Permutation equivalence between $\mathrm{Sp}_{2m}(2)$ acting on the coset space
$\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ and $\mathrm{Sp}_{2m}(2)$ acting affinely
on `SymplecticQuadZero ε m`. -/
theorem symplectic_quotient_isPermActionEquiv (ε : Bool) (m : ℕ) :
    MulAction.IsPermActionEquiv (Matrix.symplecticGroup (Fin m) (ZMod 2))
      (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸ symplecticOrthogonalSubgroup ε m)
      (Matrix.symplecticGroup (Fin m) (ZMod 2)) (SymplecticQuadZero ε m) := by
  let G := Matrix.symplecticGroup (Fin m) (ZMod 2)
  let H := symplecticOrthogonalSubgroup ε m
  have hstab : ∀ g : G, g ∈ H ↔ g • (0 : SymplecticQuadZero ε m) = 0 := fun g ↦ by
    dsimp only [H]
    rw [← symplecticQuadZero_stabilizer_zero ε m, MulAction.mem_stabilizer_iff]
  let f : G ⧸ H → SymplecticQuadZero ε m :=
    Quotient.lift (fun g : G ↦ g • (0 : SymplecticQuadZero ε m)) fun g₁ g₂ hrel ↦ by
      have hinv : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      have h0 := (hstab (g₁⁻¹ * g₂)).mp hinv
      calc
        g₁ • (0 : SymplecticQuadZero ε m)
            = g₁ • ((g₁⁻¹ * g₂) • (0 : SymplecticQuadZero ε m)) := by rw [h0]
        _ = (g₁ * (g₁⁻¹ * g₂)) • (0 : SymplecticQuadZero ε m) := by rw [← mul_smul]
        _ = g₂ • (0 : SymplecticQuadZero ε m) := by simp
  have hf_bij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      induction q₁ using QuotientGroup.induction_on with | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with | H g₂ =>
      change g₁ • (0 : SymplecticQuadZero ε m) = g₂ • (0 : SymplecticQuadZero ε m) at hq
      have h0 : (g₁⁻¹ * g₂) • (0 : SymplecticQuadZero ε m) = 0 := by
        rw [mul_smul, ← hq, inv_smul_smul]
      exact QuotientGroup.eq.mpr ((hstab (g₁⁻¹ * g₂)).mpr h0)
    · intro x
      refine ⟨QuotientGroup.mk (symplecticTransvection m x.val), ?_⟩
      change symplecticTransvection m x.val • (0 : SymplecticQuadZero ε m) = x
      ext i
      simp [symplecticQuadShift_transvection ε m x.quad_eq_zero]
  refine ⟨MulEquiv.refl G, Equiv.ofBijective f hf_bij, fun g q ↦ ?_⟩
  induction q using QuotientGroup.induction_on with | H a =>
  change f (QuotientGroup.mk (g * a)) = g • f (QuotientGroup.mk a)
  exact mul_smul g a (0 : SymplecticQuadZero ε m)

/-- Exact degree of the coset space $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$ for
$m \ge 1$: $|\mathrm{Sp}_{2m}(2) : \mathrm{O}^\varepsilon(2m, 2)| = 2^{m-1}(2^m \pm 1)$. -/
theorem symplectic_quotient_natCard (ε : Bool) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸ symplecticOrthogonalSubgroup ε m) =
      2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) := by
  rw [(symplectic_quotient_isPermActionEquiv ε m).natCard_carrier_eq,
    symplecticQuadZero_natCard ε hm]

/-! ### Section 4: Zero-counts for arbitrary quadratic forms over $\mathbb{F}_2$ -/

private lemma zmod_two_quad_polar_self {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (Q : QuadraticForm (ZMod 2) W) (w : W) : Q.polarBilin w w = 0 := by
  have h2w : w + w = 0 := by
    rw [← two_smul (ZMod 2) w, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have hadd := QuadraticMap.map_add Q w w
  rw [h2w, map_zero] at hadd
  change (0 : ZMod 2) = Q w + Q w + Q.polarBilin w w at hadd
  rw [zmod_two_add_self, zero_add] at hadd
  exact hadd.symm

private lemma natCard_zero_of_polar_eq_zero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] (Q : QuadraticForm (ZMod 2) W)
    (hpol : ∀ u v : W, Q.polarBilin u v = 0) :
    Nat.card {w : W // Q w = 0} = 2 ^ Module.finrank (ZMod 2) W ∨
      (1 ≤ Module.finrank (ZMod 2) W ∧
        Nat.card {w : W // Q w = 0} = 2 ^ (Module.finrank (ZMod 2) W - 1)) := by
  let L : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := Q
      map_add' := fun x y ↦ by
        have h := QuadraticMap.map_add Q x y
        change Q (x + y) = Q x + Q y + Q.polarBilin x y at h
        rw [hpol x y, add_zero] at h
        exact h
      map_smul' := fun c x ↦ by
        rw [QuadraticMap.map_smul, smul_eq_mul, zmod_two_mul_self, RingHom.id_apply,
          smul_eq_mul] }
  let eKer : {w : W // Q w = 0} ≃ LinearMap.ker L :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, hw⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, hw⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hker : Nat.card {w : W // Q w = 0} = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    rw [Nat.card_congr eKer, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hle : Module.finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
    calc
      Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left; rw [hker, show Module.finrank (ZMod 2) (LinearMap.ker L) =
      Module.finrank (ZMod 2) W by omega]
  · right; refine ⟨by omega, ?_⟩
    rw [hker, show Module.finrank (ZMod 2) (LinearMap.ker L) =
      Module.finrank (ZMod 2) W - 1 by omega]

private lemma finTwo_quad_card (qu qv : ZMod 2) :
    Nat.card {p : Fin 2 → ZMod 2 // p 0 * qu + p 1 * qv + p 0 * p 1 = 0} =
      if qu = 1 ∧ qv = 1 then 1 else 3 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases qu <;> fin_cases qv <;> decide

private lemma natCard_zero_quad_prod_plane {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Module.Finite (ZMod 2) W] (Q : QuadraticForm (ZMod 2) W) {u v : W}
    (huv : Q.polarBilin u v ≠ 0) :
    Module.finrank (ZMod 2) W =
        Module.finrank (ZMod 2)
          (LinearMap.BilinForm.orthogonal Q.polarBilin
            (Submodule.span (ZMod 2) ({u, v} : Set W))) + 2 ∧
      ((Q u = 1 ∧ Q v = 1 ∧
          Nat.card {w : W // Q w = 0} =
            3 * 2 ^ Module.finrank (ZMod 2)
                (LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W))) -
              2 * Nat.card {w' : LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W)) //
                Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W))) w' = 0}) ∨
        (¬(Q u = 1 ∧ Q v = 1) ∧
          Nat.card {w : W // Q w = 0} =
            2 * Nat.card {w' : LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W)) //
                Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W))) w' = 0} +
              2 ^ Module.finrank (ZMod 2)
                (LinearMap.BilinForm.orthogonal Q.polarBilin
                  (Submodule.span (ZMod 2) ({u, v} : Set W))))) := by
  let B : LinearMap.BilinForm (ZMod 2) W := Q.polarBilin
  let H : Submodule (ZMod 2) W := Submodule.span (ZMod 2) ({u, v} : Set W)
  let W' := LinearMap.BilinForm.orthogonal B H
  have _ : Finite W := Module.finite_of_finite (ZMod 2)
  have huv1 : B u v = 1 := (zmod_two_eq_zero_or_one (B u v)).resolve_left huv
  have huu : B u u = 0 := zmod_two_quad_polar_self Q u
  have hvv : B v v = 0 := zmod_two_quad_polar_self Q v
  have hvu : B v u = 1 := (QuadraticMap.polar_comm (Q : W → ZMod 2) u v).symm.trans huv1
  have hu_mem : u ∈ H := Submodule.subset_span (by simp)
  have hv_mem : v ∈ H := Submodule.subset_span (by simp)
  have hH_repr : ∀ h ∈ H, h = B h v • u + B u h • v := by
    let S : Submodule (ZMod 2) W :=
      { carrier := {h : W | h = B h v • u + B u h • v}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change a + b = B (a + b) v • u + B u (a + b) • v
          rw [map_add, LinearMap.add_apply, map_add, add_smul, add_smul]
          calc
            a + b = (B a v • u + B u a • v) + (B b v • u + B u b • v) := by
              conv_lhs => rw [ha, hb]
            _ = (B a v • u + B b v • u) + (B u a • v + B u b • v) := by abel
        smul_mem' := fun c {a} ha ↦ by
          change c • a = B (c • a) v • u + B u (c • a) • v
          rw [map_smul, LinearMap.smul_apply, map_smul, smul_assoc, smul_assoc, ← smul_add]
          exact congrArg (c • ·) ha }
    have hle : H ≤ S := Submodule.span_le.mpr fun z hz ↦ by
      rcases hz with hz | hz
      · rw [hz]; change u = B u v • u + B u u • v; simp [huv1, huu]
      · rw [hz]; change v = B v v • u + B u v • v; simp [hvv, huv1]
    exact fun h hh ↦ hle hh
  let heH : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] H :=
    { toFun := fun p ↦ ⟨p 0 • u + p 1 • v,
        H.add_mem (H.smul_mem _ hu_mem) (H.smul_mem _ hv_mem)⟩
      invFun := fun h ↦ ![B h.val v, B u h.val]
      map_add' := fun p q ↦ Subtype.ext <| by
        simp only [Pi.add_apply, add_smul, Submodule.coe_add]; abel
      map_smul' := fun c p ↦ Subtype.ext <| by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_add, smul_assoc]
      left_inv := fun p ↦ by
        ext i; fin_cases i <;> simp [map_add, map_smul, huu, huv1, hvv]
      right_inv := fun h ↦ Subtype.ext <| by simpa using (hH_repr h.val h.property).symm }
  have hfinH : Module.finrank (ZMod 2) H = 2 := by rw [← heH.finrank_eq, Module.finrank_fin_fun]
  have hcompl : IsCompl H W' := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_inf] at hw
      have hbwv : B w v = 0 := by
        change QuadraticMap.polar (⇑Q) w v = 0
        rw [QuadraticMap.polar_comm]
        exact LinearMap.BilinForm.mem_orthogonal_iff.mp hw.2 v hv_mem
      have hbuw : B u w = 0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hw.2 u hu_mem
      rw [Submodule.mem_bot, hH_repr w hw.1, hbwv, hbuw, zero_smul, zero_smul, add_zero]
    · rw [eq_top_iff]
      intro x _
      let h₀ : W := B x v • u + B u x • v
      let w₀ : W := x - h₀
      have hh₀ : h₀ ∈ H := H.add_mem (H.smul_mem _ hu_mem) (H.smul_mem _ hv_mem)
      have hw₀ : w₀ ∈ W' := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        let K : Submodule (ZMod 2) W :=
          { carrier := {h : W | B h w₀ = 0}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb ↦ by
              change B (a + b) w₀ = 0
              rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
            smul_mem' := fun c {a} ha ↦ by
              change B (c • a) w₀ = 0
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero] }
        have hle : H ≤ K := Submodule.span_le.mpr fun z hz ↦ by
          rcases hz with hz | hz
          · rw [hz]
            change B u (x - (B x v • u + B u x • v)) = 0
            simp only [map_sub, map_add, map_smul, smul_eq_mul, huu, huv1, mul_zero, zero_add,
              mul_one, sub_self]
          · rw [hz]
            change B v (x - (B x v • u + B u x • v)) = 0
            simp only [map_sub, map_add, map_smul, smul_eq_mul, hvu, hvv, mul_one, mul_zero,
              add_zero]
            change QuadraticMap.polar (⇑Q) v x - QuadraticMap.polar (⇑Q) x v = 0
            rw [QuadraticMap.polar_comm, sub_self]
        exact fun h hh ↦ hle hh
      rw [show x = h₀ + w₀ by simp [w₀]]
      exact Submodule.add_mem_sup hh₀ hw₀
  have hfin : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) W' + 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl; omega
  refine ⟨hfin, ?_⟩
  let eW := Submodule.prodEquivOfIsCompl H W' hcompl
  have hQ_split : ∀ (h : H) (w' : W'), Q (eW (h, w')) = Q h.val + Q.restrict W' w' := fun h w' ↦ by
    change Q (h.val + w'.val) = Q h.val + Q w'.val
    have hbw : B h.val w'.val = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp w'.property h.val h.property
    have hadd := QuadraticMap.map_add Q h.val w'.val
    change Q (h.val + w'.val) = Q h.val + Q w'.val + B h.val w'.val at hadd
    rw [hbw, add_zero] at hadd; exact hadd
  let Q' := Q.restrict W'
  let eZero : {w : W // Q w = 0} ≃
      ({h : H // Q h.val = 0} × {w' : W' // Q' w' = 0}) ⊕
        ({h : H // Q h.val = 1} × {w' : W' // Q' w' = 1}) :=
    { toFun := fun ⟨w, hw⟩ ↦
        let p := eW.symm w
        if hqw : Q' p.2 = 0 then
          Sum.inl (⟨p.1, by
            have hsw := hQ_split p.1 p.2
            rw [eW.apply_symm_apply, hw] at hsw
            simpa [Q', hqw] using hsw.symm⟩, ⟨p.2, hqw⟩)
        else
          have hqw1 : Q' p.2 = 1 := (zmod_two_eq_zero_or_one (Q' p.2)).resolve_left hqw
          have hqh1 : Q p.1.val = 1 := by
            have hsw := hQ_split p.1 p.2
            rw [eW.apply_symm_apply, hw] at hsw
            change 0 = Q p.1.val + Q' p.2 at hsw
            rw [hqw1] at hsw
            exact (zmod_two_add_eq_zero_iff (Q p.1.val) 1).mp hsw.symm
          Sum.inr (⟨p.1, hqh1⟩, ⟨p.2, hqw1⟩)
      invFun := fun s ↦ match s with
        | Sum.inl (⟨h, hh⟩, ⟨w', hw'⟩) => ⟨eW (h, w'), by
            rw [hQ_split, hh, show Q' w' = 0 from hw', zero_add]⟩
        | Sum.inr (⟨h, hh⟩, ⟨w', hw'⟩) => ⟨eW (h, w'), by
            rw [hQ_split, hh, show Q' w' = 1 from hw']; exact zmod_two_add_self 1⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext <| by
        by_cases hqw : Q' (eW.symm w).2 = 0 <;> simp [eW.apply_symm_apply, hqw]
      right_inv := fun s ↦ by
        rcases s with ⟨⟨h, hh⟩, ⟨w', hw'⟩⟩ | ⟨⟨h, hh⟩, ⟨w', hw'⟩⟩
        · simp [eW.symm_apply_apply, hw']
        · have hne : Q' w' ≠ 0 := by rw [hw']; decide
          simp [eW.symm_apply_apply, hne] }
  have hQ_plane : ∀ p : Fin 2 → ZMod 2,
      Q (heH p).val = p 0 * Q u + p 1 * Q v + p 0 * p 1 := fun p ↦ by
    change Q (p 0 • u + p 1 • v) = _
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul,
      smul_eq_mul, zmod_two_mul_self, zmod_two_mul_self]
    change p 0 * Q u + p 1 * Q v + Q.polarBilin (p 0 • u) (p 1 • v) = _
    rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
    change p 0 * Q u + p 1 * Q v + p 0 * (p 1 * B u v) = _
    rw [huv1, mul_one]
  let eH0 : {h : H // Q h.val = 0} ≃
      {p : Fin 2 → ZMod 2 // p 0 * Q u + p 1 * Q v + p 0 * p 1 = 0} :=
    { toFun := fun ⟨h, hh⟩ ↦ ⟨heH.symm h, by rw [← hQ_plane, heH.apply_symm_apply, hh]⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨heH p, by rw [hQ_plane, hp]⟩
      left_inv := fun ⟨h, _⟩ ↦ Subtype.ext (heH.apply_symm_apply h)
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (heH.symm_apply_apply p) }
  let eHPart : H ≃ {h : H // Q h.val = 0} ⊕ {h : H // Q h.val = 1} :=
    { toFun := fun h ↦
        if hh : Q h.val = 0 then Sum.inl ⟨h, hh⟩
        else Sum.inr ⟨h, (zmod_two_eq_zero_or_one (Q h.val)).resolve_left hh⟩
      invFun := fun s ↦ match s with | Sum.inl h => h.val | Sum.inr h => h.val
      left_inv := fun h ↦ by by_cases hh : Q h.val = 0 <;> simp [hh]
      right_inv := fun s ↦ by
        rcases s with ⟨h, hh⟩ | ⟨h, hh⟩
        · simp [hh]
        · have hne : Q h.val ≠ 0 := by rw [hh]; decide
          simp [hne] }
  let eW'Part : W' ≃ {w' : W' // Q' w' = 0} ⊕ {w' : W' // Q' w' = 1} :=
    { toFun := fun w' ↦
        if hw : Q' w' = 0 then Sum.inl ⟨w', hw⟩
        else Sum.inr ⟨w', (zmod_two_eq_zero_or_one (Q' w')).resolve_left hw⟩
      invFun := fun s ↦ match s with | Sum.inl w' => w'.val | Sum.inr w' => w'.val
      left_inv := fun w' ↦ by by_cases hw : Q' w' = 0 <;> simp [hw]
      right_inv := fun s ↦ by
        rcases s with ⟨w', hw⟩ | ⟨w', hw⟩
        · simp [hw]
        · have hne : Q' w' ≠ 0 := by rw [hw]; decide
          simp [hne] }
  have hH_tot : Nat.card {h : H // Q h.val = 0} + Nat.card {h : H // Q h.val = 1} = 4 := by
    have hHcard : Nat.card H = 4 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfinH]; norm_num
    rw [← hHcard, Nat.card_congr eHPart, Nat.card_sum]
  have hW'_tot : Nat.card {w' : W' // Q' w' = 0} + Nat.card {w' : W' // Q' w' = 1} =
      2 ^ Module.finrank (ZMod 2) W' := by
    have hW'card : Nat.card W' = 2 ^ Module.finrank (ZMod 2) W' := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    rw [← hW'card, Nat.card_congr eW'Part, Nat.card_sum]
  have hH0_card : Nat.card {h : H // Q h.val = 0} = if Q u = 1 ∧ Q v = 1 then 1 else 3 := by
    rw [Nat.card_congr eH0, finTwo_quad_card]
  have hcardZero : Nat.card {w : W // Q w = 0} =
      Nat.card {h : H // Q h.val = 0} * Nat.card {w' : W' // Q' w' = 0} +
        Nat.card {h : H // Q h.val = 1} * Nat.card {w' : W' // Q' w' = 1} := by
    rw [Nat.card_congr eZero, Nat.card_sum, Nat.card_prod, Nat.card_prod]
  by_cases huv_ell : Q u = 1 ∧ Q v = 1
  · left; refine ⟨huv_ell.1, huv_ell.2, ?_⟩
    simp only [huv_ell, and_self, ↓reduceIte] at hH0_card
    have hH1_card : Nat.card {h : H // Q h.val = 1} = 3 := by omega
    rw [hH0_card, hH1_card] at hcardZero
    change Nat.card {w : W // Q w = 0} =
      3 * 2 ^ Module.finrank (ZMod 2) W' - 2 * Nat.card {w' : W' // Q' w' = 0}
    omega
  · right; refine ⟨huv_ell, ?_⟩
    simp only [huv_ell, ↓reduceIte] at hH0_card
    have hH1_card : Nat.card {h : H // Q h.val = 1} = 1 := by omega
    rw [hH0_card, hH1_card] at hcardZero
    change Nat.card {w : W // Q w = 0} =
      2 * Nat.card {w' : W' // Q' w' = 0} + 2 ^ Module.finrank (ZMod 2) W'
    omega

private theorem natCard_zero_quadraticForm_zmod_two_aux :
    ∀ d : ℕ, ∀ {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W],
      Module.finrank (ZMod 2) W = d → ∀ Q : QuadraticForm (ZMod 2) W,
        Nat.card {w : W // Q w = 0} = 2 ^ d ∨
          (1 ≤ d ∧ Nat.card {w : W // Q w = 0} = 2 ^ (d - 1)) ∨
          ∃ s k : ℕ, 1 ≤ k ∧ s + 2 * k = d ∧
            (Nat.card {w : W // Q w = 0} = 2 ^ (s + k - 1) * (2 ^ k + 1) ∨
              Nat.card {w : W // Q w = 0} = 2 ^ (s + k - 1) * (2 ^ k - 1)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W _ _ _ hd Q
    by_cases hpol : ∀ u v : W, Q.polarBilin u v = 0
    · rcases natCard_zero_of_polar_eq_zero Q hpol with h0 | ⟨h1, h2⟩
      · left; exact hd ▸ h0
      · right; left; exact ⟨hd ▸ h1, hd ▸ h2⟩
    · push Not at hpol
      obtain ⟨u, v, huv⟩ := hpol
      obtain ⟨hfin, hsplit⟩ := natCard_zero_quad_prod_plane Q huv
      set W' : Submodule (ZMod 2) W :=
        LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span (ZMod 2) ({u, v} : Set W))
      have hd' : Module.finrank (ZMod 2) W' < d := by omega
      have ih' := ih (Module.finrank (ZMod 2) W') hd' rfl (Q.restrict W')
      rcases ih' with h1 | ⟨hd1, h2⟩ | ⟨s, k, hk, hsk, h3 | h3⟩
      · rcases hsplit with ⟨_, _, hcard⟩ | ⟨_, hcard⟩
        · right; right
          refine ⟨Module.finrank (ZMod 2) W', 1, le_rfl, by omega, Or.inr ?_⟩
          rw [hcard, h1]
          have hpow : 2 ^ (Module.finrank (ZMod 2) W' + 1 - 1) * (2 ^ 1 - 1) =
              2 ^ Module.finrank (ZMod 2) W' := by simp
          rw [hpow]; omega
        · right; right
          refine ⟨Module.finrank (ZMod 2) W', 1, le_rfl, by omega, Or.inl ?_⟩
          rw [hcard, h1]
          have hpow : 2 ^ (Module.finrank (ZMod 2) W' + 1 - 1) * (2 ^ 1 + 1) =
              3 * 2 ^ Module.finrank (ZMod 2) W' := by simp; ring
          rw [hpow]; omega
      · right; left; refine ⟨by omega, ?_⟩
        have hsub : d - 1 = Module.finrank (ZMod 2) W' + 1 := by omega
        have hpow : 2 ^ Module.finrank (ZMod 2) W' =
            2 * 2 ^ (Module.finrank (ZMod 2) W' - 1) := by
          have : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W' - 1 + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hsub, pow_succ']
        rcases hsplit with ⟨_, _, hcard⟩ | ⟨_, hcard⟩ <;> omega
      · right; right; refine ⟨s, k + 1, by omega, by omega, ?_⟩
        have heq1 : s + (k + 1) - 1 = (s + k - 1) + 1 := by omega
        have heq2 : Module.finrank (ZMod 2) W' = (s + k - 1) + (k + 1) := by omega
        have h2d' : 2 ^ Module.finrank (ZMod 2) W' = 2 ^ (s + k - 1) * 2 ^ (k + 1) := by
          rw [heq2, pow_add]
        rcases hsplit with ⟨_, _, hcard⟩ | ⟨_, hcard⟩
        · right
          rw [hcard, h3, h2d', heq1, pow_succ', pow_succ']
          have hle1 : 2 ^ (s + k - 1) * (2 ^ k + 1) ≤ 2 ^ (s + k - 1) * (2 * 2 ^ k) := by
            refine Nat.mul_le_mul_left _ ?_; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          have hle2 : 2 * (2 ^ (s + k - 1) * (2 ^ k + 1)) ≤
              3 * (2 ^ (s + k - 1) * (2 * 2 ^ k)) := Nat.mul_le_mul (by omega) hle1
          have hle3 : 1 ≤ 2 * 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          zify [hle2, hle3]; ring
        · left; rw [hcard, h3, h2d', heq1, pow_succ', pow_succ']; ring
      · right; right; refine ⟨s, k + 1, by omega, by omega, ?_⟩
        have heq1 : s + (k + 1) - 1 = (s + k - 1) + 1 := by omega
        have heq2 : Module.finrank (ZMod 2) W' = (s + k - 1) + (k + 1) := by omega
        have h2d' : 2 ^ Module.finrank (ZMod 2) W' = 2 ^ (s + k - 1) * 2 ^ (k + 1) := by
          rw [heq2, pow_add]
        rcases hsplit with ⟨_, _, hcard⟩ | ⟨_, hcard⟩
        · left
          rw [hcard, h3, h2d', heq1, pow_succ', pow_succ']
          have hle1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hle2 : 2 * (2 ^ (s + k - 1) * (2 ^ k - 1)) ≤
              3 * (2 ^ (s + k - 1) * (2 * 2 ^ k)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
          zify [hle1, hle2]; ring
        · right
          rw [hcard, h3, h2d', heq1, pow_succ', pow_succ']
          have hle1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hle2 : 1 ≤ 2 * 2 ^ k := by omega
          zify [hle1, hle2]; ring

/-- Dickson-style zero-count classification for any quadratic form `Q : QuadraticForm (ZMod 2) W`
on a finite-dimensional $\mathbb{F}_2$-vector space $W$ of dimension $d$: the number of zeros of
$Q$ equals $2^d$, $2^{d-1}$ ($d \ge 1$), or $2^{s+k-1}(2^k \pm 1)$ for integers $k \ge 1$ and $s$
satisfying $s + 2k = d$. -/
theorem natCard_zero_quadraticForm_zmod_two
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    (Q : QuadraticForm (ZMod 2) W) :
    Nat.card {w : W // Q w = 0} = 2 ^ Module.finrank (ZMod 2) W ∨
      (1 ≤ Module.finrank (ZMod 2) W ∧
        Nat.card {w : W // Q w = 0} = 2 ^ (Module.finrank (ZMod 2) W - 1)) ∨
      ∃ s k : ℕ, 1 ≤ k ∧ s + 2 * k = Module.finrank (ZMod 2) W ∧
        (Nat.card {w : W // Q w = 0} = 2 ^ (s + k - 1) * (2 ^ k + 1) ∨
          Nat.card {w : W // Q w = 0} = 2 ^ (s + k - 1) * (2 ^ k - 1)) :=
  natCard_zero_quadraticForm_zmod_two_aux (Module.finrank (ZMod 2) W) rfl Q

/-- Dichotomy form of `natCard_zero_quadraticForm_zmod_two`: the zero count of any quadratic
form over $\mathbb{F}_2$ is either $2^a$ ($a \le \dim W$) or $2^{s+k-1}(2^k \pm 1)$ with
$k \ge 1$ and $s + 2k = \dim W$. -/
theorem natCard_zero_quadraticForm_zmod_two_dichotomy
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]
    (Q : QuadraticForm (ZMod 2) W) :
    (∃ a : ℕ, a ≤ Module.finrank (ZMod 2) W ∧ Nat.card {w : W // Q w = 0} = 2 ^ a) ∨
      (∃ s k : ℕ, 1 ≤ k ∧ s + 2 * k = Module.finrank (ZMod 2) W ∧ ∃ δ : Bool,
        Nat.card {w : W // Q w = 0} =
          2 ^ (s + k - 1) * (if δ then 2 ^ k + 1 else 2 ^ k - 1)) := by
  rcases natCard_zero_quadraticForm_zmod_two Q with h1 | ⟨_, h2⟩ | ⟨s, k, hk, hsk, h3 | h3⟩
  · exact Or.inl ⟨Module.finrank (ZMod 2) W, le_rfl, h1⟩
  · exact Or.inl ⟨Module.finrank (ZMod 2) W - 1, Nat.sub_le _ _, h2⟩
  · exact Or.inr ⟨s, k, hk, hsk, true, by simpa using h3⟩
  · exact Or.inr ⟨s, k, hk, hsk, false, by simpa using h3⟩

/-! ### Section 5: Fixed-point-ratio exclusion (`≠ 1/3`) -/

private lemma two_pow_mul_odd_eq {a x b y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp only [pow_zero, one_mul] at h; exact ⟨rfl, h⟩
    | succ b' => simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h; omega
  | succ a' ih =>
    cases b with
    | zero => simp only [pow_zero, one_mul, pow_succ', mul_assoc] at h; omega
    | succ b' =>
      simp only [pow_succ', mul_assoc] at h
      obtain ⟨rfl, rfl⟩ := ih (by omega : 2 ^ a' * x = 2 ^ b' * y)
      exact ⟨rfl, rfl⟩

/-- For $m \ge 5$ and $\varepsilon \in \{\mathrm{true}, \mathrm{false}\}$, no element of
$\mathrm{Sp}_{2m}(2)$ has fixed point ratio $1/3$ on the coset space
$\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$. -/
theorem symplectic_quotient_fpr_ne_one_third_of_five_le (ε : Bool) {m : ℕ} (hm : 5 ≤ m)
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    PaperLib.MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
        (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸ symplecticOrthogonalSubgroup ε m) g ≠
      1 / 3 := by
  have hiso := symplectic_quotient_isPermActionEquiv ε m
  obtain ⟨φ, hφ⟩ := hiso.fixedPointRatio_eq
  rw [hφ g]
  let g' := φ g
  change PaperLib.MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
    (SymplecticQuadZero ε m) g' ≠ 1 / 3
  intro hfpr
  have hN : Nat.card (SymplecticQuadZero ε m) =
      2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) :=
    symplecticQuadZero_natCard ε (by omega)
  have h2m_ge : 32 ≤ 2 ^ m := by
    have : (2 : ℕ) ^ 5 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    simpa using this
  have hodd_ε_ge : 31 ≤ (if ε then 2 ^ m + 1 else 2 ^ m - 1) := by
    cases ε <;> simp <;> omega
  have hN_pos : 0 < Nat.card (SymplecticQuadZero ε m) := by
    rw [hN]
    exact Nat.mul_pos Nat.one_le_two_pow (by omega)
  have h3F : 3 * Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') =
      Nat.card (SymplecticQuadZero ε m) := by
    rw [PaperLib.MulAction.fixedPointRatio_def] at hfpr
    have hN_real : (Nat.card (SymplecticQuadZero ε m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hN_pos.ne'
    have hreal : (3 : ℝ) * (Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') : ℝ) =
        (Nat.card (SymplecticQuadZero ε m) : ℝ) := by
      field_simp at hfpr
      linarith
    exact_mod_cast hreal
  have hfix_pos : 0 < Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') := by
    omega
  have hfix_ne : (MulAction.fixedBy (SymplecticQuadZero ε m) g').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcard0 : Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') = 0 := by
      simp [hempty]
    omega
  obtain ⟨v₀, hv₀⟩ := hfix_ne
  have hv₀_smul : g' • v₀ = v₀ := hv₀
  let t := symplecticTransvection m v₀.val
  let h := t⁻¹ * g' * t
  have ht0 : t • (0 : SymplecticQuadZero ε m) = v₀ := by
    ext i
    simp [t, symplecticQuadShift_transvection ε m v₀.quad_eq_zero]
  have hh0 : h • (0 : SymplecticQuadZero ε m) = 0 := by
    change (t⁻¹ * g' * t) • (0 : SymplecticQuadZero ε m) = 0
    rw [mul_smul, mul_smul, ht0, hv₀_smul, ← ht0, inv_smul_smul]
  have hh_orth : h ∈ symplecticOrthogonalSubgroup ε m := by
    rw [← symplecticQuadZero_stabilizer_zero ε m, MulAction.mem_stabilizer_iff]
    exact hh0
  have hh_shift : symplecticQuadShift ε m h = 0 :=
    (symplecticQuadShift_eq_zero_iff ε m h).mpr hh_orth
  have hfpr_conj :
      PaperLib.MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (SymplecticQuadZero ε m) h =
        PaperLib.MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
          (SymplecticQuadZero ε m) g' := by
    simpa [h, inv_inv] using
      PaperLib.MulAction.fixedPointRatio_conj (G := Matrix.symplecticGroup (Fin m) (ZMod 2))
        (Ω := SymplecticQuadZero ε m) t⁻¹ g'
  have hcard_conj : Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) h) =
      Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') := by
    rw [PaperLib.MulAction.fixedPointRatio_def,
      PaperLib.MulAction.fixedPointRatio_def] at hfpr_conj
    have hN_real : (Nat.card (SymplecticQuadZero ε m) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hN_pos.ne'
    have hreal : (Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) h) : ℝ) =
        (Nat.card (MulAction.fixedBy (SymplecticQuadZero ε m) g') : ℝ) :=
      mul_right_cancel₀ (inv_ne_zero hN_real) (by simpa [div_eq_mul_inv] using hfpr_conj)
    exact_mod_cast hreal
  let W : Submodule (ZMod 2) ((Fin m ⊕ Fin m) → ZMod 2) :=
    LinearMap.ker (h.val.mulVecLin - LinearMap.id)
  let Q_W := (symplecticStandardQuad ε m).restrict W
  let eFix : MulAction.fixedBy (SymplecticQuadZero ε m) h ≃ {w : W // Q_W w = 0} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x.val, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
          sub_eq_zero]
        have hx' : h • x = x := hx
        have hval := congrArg SymplecticQuadZero.val hx'
        simpa [hh_shift] using hval⟩, x.quad_eq_zero⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨⟨w.val, hw⟩, by
        change h • (⟨w.val, hw⟩ : SymplecticQuadZero ε m) = ⟨w.val, hw⟩
        ext i
        have hw_ker : h.val.mulVec w.val = w.val := by
          have hk := w.property
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply,
            sub_eq_zero] at hk
          exact hk
        simp [hh_shift, hw_ker]⟩
      left_inv := fun ⟨x, _⟩ ↦ rfl
      right_inv := fun ⟨w, _⟩ ↦ rfl }
  have h3W : 2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) =
      3 * Nat.card {w : W // Q_W w = 0} := by
    rw [← hN, ← h3F, ← hcard_conj, Nat.card_congr eFix]
  have hodd_ε_mod : (if ε then 2 ^ m + 1 else 2 ^ m - 1) % 2 = 1 := by
    have h2m_even : 2 ^ m % 2 = 0 := by
      rw [show m = m - 1 + 1 by omega, pow_succ']
      omega
    cases ε <;> simp <;> omega
  rcases natCard_zero_quadraticForm_zmod_two_dichotomy Q_W with
      ⟨a, _, ha⟩ | ⟨s, k, hk, _, δ, hsk⟩
  · rw [ha, mul_comm 3 (2 ^ a)] at h3W
    have heq := (two_pow_mul_odd_eq hodd_ε_mod (by decide : 3 % 2 = 1) h3W).2
    omega
  · rw [hsk] at h3W
    have h2k_ge : 2 ≤ 2 ^ k := by
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    have h2k_even : 2 ^ k % 2 = 0 := by
      rw [show k = k - 1 + 1 by omega, pow_succ']
      omega
    have hodd_δ_mod : (3 * (if δ then 2 ^ k + 1 else 2 ^ k - 1)) % 2 = 1 := by
      cases δ <;> simp <;> omega
    have hmul : 2 ^ (m - 1) * (if ε then 2 ^ m + 1 else 2 ^ m - 1) =
        2 ^ (s + k - 1) * (3 * (if δ then 2 ^ k + 1 else 2 ^ k - 1)) := by
      rw [h3W]; ring
    have heq := (two_pow_mul_odd_eq hodd_ε_mod hodd_δ_mod hmul).2
    by_cases hk3 : k < 3
    · have h2k_le : 2 ^ k ≤ 4 := by
        have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      have hbound : 3 * (if δ then 2 ^ k + 1 else 2 ^ k - 1) ≤ 15 := by
        cases δ <;> simp <;> omega
      omega
    · have hk3' : 3 ≤ k := by omega
      have h2m_8 : 2 ^ m = 8 * 2 ^ (m - 3) := by
        rw [show m = 3 + (m - 3) by omega, pow_add]
        norm_num
      have h2k_8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show k = 3 + (k - 3) by omega, pow_add]
        norm_num
      have hpos_m : 1 ≤ 2 ^ (m - 3) := Nat.one_le_two_pow
      have hpos_k : 1 ≤ 2 ^ (k - 3) := Nat.one_le_two_pow
      rw [h2m_8, h2k_8] at heq
      cases ε <;> cases δ <;> simp at heq <;> omega

/-- For $m \ge 3$ and degree $|\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)| > 276$,
no element of $\mathrm{Sp}_{2m}(2)$ has fixed point ratio $1/3$. -/
theorem symplectic_quotient_fpr_ne_one_third_of_gt_276 (ε : Bool) {m : ℕ} (hm : 3 ≤ m)
    (hcard : 276 < Nat.card (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸
      symplecticOrthogonalSubgroup ε m))
    (g : Matrix.symplecticGroup (Fin m) (ZMod 2)) :
    PaperLib.MulAction.fixedPointRatio (Matrix.symplecticGroup (Fin m) (ZMod 2))
        (Matrix.symplecticGroup (Fin m) (ZMod 2) ⧸ symplecticOrthogonalSubgroup ε m) g ≠
      1 / 3 := by
  have hm5 : 5 ≤ m := by
    rw [symplectic_quotient_natCard ε (by omega : 1 ≤ m)] at hcard
    by_contra hm_lt
    have h34 : m = 3 ∨ m = 4 := by omega
    rcases h34 with rfl | rfl <;> cases ε <;> simp at hcard
  exact symplectic_quotient_fpr_ne_one_third_of_five_le ε hm5 g

end Matrix.SymplecticGroup
