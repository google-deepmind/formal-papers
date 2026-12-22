module

public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import PaperLib.GroupTheory.Braid.HurwitzAction.Basic
import Mathlib.Tactic.Group

/-!
# Bigelow's Five-Strand Commutator and Hurwitz Nontriviality

This module constructs Stephen Bigelow's 1999 five-strand pure commutator braid in `BraidGroup 5`
and proves its group-theoretic nontriviality via the Hurwitz braid action on five-tuples of
permutations in $\mathfrak{S}_3$.

In $B_5$, with $0$-indexed Artin crossing generators $\sigma_0, \sigma_1, \sigma_2, \sigma_3$, we
define Bigelow's conjugating braids `KnotTheory.bigelowPsiOne` and `KnotTheory.bigelowPsiTwo`, the
pure loop `KnotTheory.bigelowLoop`, the relative conjugator `KnotTheory.bigelowGamma`, the
conjugated factors `KnotTheory.bigelowLeftConj` and `KnotTheory.bigelowRightConj`, the core
commutator `KnotTheory.bigelowCore`, and Bigelow's kernel witness `KnotTheory.bigelowBraid`. We
show that `bigelowLoop`, `bigelowCore`, and `bigelowBraid` belong to `BraidGroup.pureSubgroup 5`
and prove `bigelowCore ≠ 1` and `bigelowBraid ≠ 1` by exhibiting an explicit tuple in
$(\mathfrak{S}_3)^5$ on which `bigelowLeftConj` and `bigelowRightConj` fail to commute under
`PaperLib.GroupTheory.Braid.HurwitzAction.hurwitzHom 5 (Equiv.Perm (Fin 3))`.

## Main declarations

- `KnotTheory.bigelowPsiOne`, `KnotTheory.bigelowPsiTwo`, `KnotTheory.bigelowLoop`,
  `KnotTheory.bigelowGamma`, `KnotTheory.bigelowLeftConj`, `KnotTheory.bigelowRightConj`,
  `KnotTheory.bigelowCore`, `KnotTheory.bigelowBraid`: Bigelow's five-strand braids and their
  conjugated commutator decomposition (`KnotTheory.bigelowBraid_eq_conj_bigelowCore`).
- `KnotTheory.permHom_bigelowLoop`, `KnotTheory.permHom_bigelowRightConj`,
  `KnotTheory.permHom_bigelowCore`, `KnotTheory.permHom_bigelowBraid`,
  `KnotTheory.bigelowLoop_mem_pureSubgroup`, `KnotTheory.bigelowCore_mem_pureSubgroup`,
  `KnotTheory.bigelowBraid_mem_pureSubgroup`: triviality of `BraidGroup.permHom 5` and membership in
  the five-strand pure braid subgroup $P_5$.
- `KnotTheory.bigelowLeftConj_mul_bigelowRightConj_ne`, `KnotTheory.bigelowCore_ne_one`,
  `KnotTheory.bigelowBraid_ne_one`: noncommutativity of `bigelowLeftConj` and `bigelowRightConj` and
  nontriviality of `bigelowCore` and `bigelowBraid` in `BraidGroup 5`.

## References

* Yangzhou Liu, *The nontrivial kernel of Manturov-Nikonov map from classical braids to virtual
  braids*, arXiv:2603.26851 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace KnotTheory

open TauCeti
open PaperLib.GroupTheory.Braid
open scoped commutatorElement

/-! ### 1. Bigelow's Five-Strand Braid Elements -/

section BigelowElements

/-- Bigelow's first conjugating braid $\psi_1 \in B_5$:
$\sigma_2^{-1} \sigma_1 \sigma_0^2 \sigma_1 \sigma_3^3 \sigma_2 \sigma_1$. -/
def bigelowPsiOne : BraidGroup 5 :=
  (BraidGroup.sigma 2)⁻¹ * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 * BraidGroup.sigma 1 *
    BraidGroup.sigma 3 ^ 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1

/-- Definitional formula for `bigelowPsiOne`. -/
theorem bigelowPsiOne_def :
    bigelowPsiOne =
      (BraidGroup.sigma 2)⁻¹ * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 * BraidGroup.sigma 1 *
        BraidGroup.sigma 3 ^ 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 :=
  (rfl)

/-- Bigelow's second conjugating braid $\psi_2 \in B_5$:
$\sigma_3^{-1} \sigma_2 \sigma_1 \sigma_0^{-2} \sigma_1 \sigma_0^2 \sigma_1^2 \sigma_0
\sigma_3^5$. -/
def bigelowPsiTwo : BraidGroup 5 :=
  (BraidGroup.sigma 3)⁻¹ * BraidGroup.sigma 2 * BraidGroup.sigma 1 *
    BraidGroup.sigma 0 ^ (-2 : ℤ) * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 *
    BraidGroup.sigma 1 ^ 2 * BraidGroup.sigma 0 * BraidGroup.sigma 3 ^ 5

/-- Definitional formula for `bigelowPsiTwo`. -/
theorem bigelowPsiTwo_def :
    bigelowPsiTwo =
      (BraidGroup.sigma 3)⁻¹ * BraidGroup.sigma 2 * BraidGroup.sigma 1 *
        BraidGroup.sigma 0 ^ (-2 : ℤ) * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 *
        BraidGroup.sigma 1 ^ 2 * BraidGroup.sigma 0 * BraidGroup.sigma 3 ^ 5 :=
  (rfl)

/-- Bigelow's pure loop braid $\ell = \sigma_3 \sigma_2 \sigma_1 \sigma_0^2 \sigma_1 \sigma_2
\sigma_3 \in B_5$. -/
def bigelowLoop : BraidGroup 5 :=
  BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 *
    BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3

/-- Definitional formula for `bigelowLoop`. -/
theorem bigelowLoop_def :
    bigelowLoop =
      BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 * BraidGroup.sigma 0 ^ 2 *
        BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3 :=
  (rfl)

/-- The relative conjugator $\gamma = \psi_2 \psi_1^{-1} \in B_5$. -/
def bigelowGamma : BraidGroup 5 :=
  bigelowPsiTwo * bigelowPsiOne⁻¹

/-- Definitional formula for `bigelowGamma`. -/
theorem bigelowGamma_def : bigelowGamma = bigelowPsiTwo * bigelowPsiOne⁻¹ := (rfl)

/-- The conjugated generator $\alpha_1 = \psi_1^{-1} \sigma_3 \psi_1 \in B_5$. -/
def bigelowLeftConj : BraidGroup 5 :=
  bigelowPsiOne⁻¹ * BraidGroup.sigma 3 * bigelowPsiOne

/-- Definitional formula for `bigelowLeftConj`. -/
theorem bigelowLeftConj_def :
    bigelowLeftConj = bigelowPsiOne⁻¹ * BraidGroup.sigma 3 * bigelowPsiOne :=
  (rfl)

/-- The conjugated pure loop $\alpha_2 = \psi_2^{-1} \ell \psi_2 \in B_5$. -/
def bigelowRightConj : BraidGroup 5 :=
  bigelowPsiTwo⁻¹ * bigelowLoop * bigelowPsiTwo

/-- Definitional formula for `bigelowRightConj`. -/
theorem bigelowRightConj_def :
    bigelowRightConj = bigelowPsiTwo⁻¹ * bigelowLoop * bigelowPsiTwo :=
  (rfl)

/-- The $\psi_2$-unconjugated core commutator
$\kappa_{\mathrm{Big}} = [\psi_1^{-1} \sigma_3 \psi_1,\, \psi_2^{-1} \ell \psi_2] \in B_5$. -/
def bigelowCore : BraidGroup 5 :=
  ⁅bigelowLeftConj, bigelowRightConj⁆

/-- Definitional formula for `bigelowCore`. -/
theorem bigelowCore_def : bigelowCore = ⁅bigelowLeftConj, bigelowRightConj⁆ := (rfl)

/-- Bigelow's five-strand kernel witness
$\beta_{\mathrm{Big}} = [\gamma \sigma_3 \gamma^{-1},\, \ell] \in B_5$. -/
def bigelowBraid : BraidGroup 5 :=
  ⁅bigelowGamma * BraidGroup.sigma 3 * bigelowGamma⁻¹, bigelowLoop⁆

/-- Definitional formula for `bigelowBraid`. -/
theorem bigelowBraid_def :
    bigelowBraid = ⁅bigelowGamma * BraidGroup.sigma 3 * bigelowGamma⁻¹, bigelowLoop⁆ :=
  (rfl)

/-- `bigelowBraid` is conjugate to `bigelowCore` by `bigelowPsiTwo`. -/
theorem bigelowBraid_eq_conj_bigelowCore :
    bigelowBraid = bigelowPsiTwo * bigelowCore * bigelowPsiTwo⁻¹ := by
  rw [bigelowBraid_def, bigelowCore_def, bigelowGamma_def, bigelowLeftConj_def,
    bigelowRightConj_def, commutatorElement_def, commutatorElement_def]
  group

end BigelowElements

/-! ### 2. Pure Braid Subgroup Membership -/

section Purity

/-- The strand permutation of `bigelowLoop` in $\mathfrak{S}_5$ is trivial. -/
@[simp, grind =]
theorem permHom_bigelowLoop : BraidGroup.permHom 5 bigelowLoop = 1 := by
  rw [bigelowLoop_def]
  simp only [sq, map_mul, BraidGroup.permHom_sigma]
  have h0 : BraidGroup.transposition (n := 5) 0 * BraidGroup.transposition (n := 5) 0 = 1 :=
    BraidGroup.transposition_mul_self 0
  have h1 : BraidGroup.transposition (n := 5) 1 * BraidGroup.transposition (n := 5) 1 = 1 :=
    BraidGroup.transposition_mul_self 1
  have h2 : BraidGroup.transposition (n := 5) 2 * BraidGroup.transposition (n := 5) 2 = 1 :=
    BraidGroup.transposition_mul_self 2
  have h3 : BraidGroup.transposition (n := 5) 3 * BraidGroup.transposition (n := 5) 3 = 1 :=
    BraidGroup.transposition_mul_self 3
  calc
    BraidGroup.transposition (n := 5) 3 * BraidGroup.transposition 2 *
        BraidGroup.transposition 1 * (BraidGroup.transposition 0 * BraidGroup.transposition 0) *
        BraidGroup.transposition 1 * BraidGroup.transposition 2 * BraidGroup.transposition 3
      = BraidGroup.transposition 3 * BraidGroup.transposition 2 *
          (BraidGroup.transposition 1 * BraidGroup.transposition 1) *
          BraidGroup.transposition 2 * BraidGroup.transposition 3 := by
        rw [h0, mul_one]; simp only [mul_assoc]
    _ = BraidGroup.transposition 3 *
          (BraidGroup.transposition 2 * BraidGroup.transposition 2) *
          BraidGroup.transposition 3 := by
        rw [h1, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [h2, mul_one, h3]

/-- The strand permutation of `bigelowRightConj` in $\mathfrak{S}_5$ is trivial. -/
@[simp, grind =]
theorem permHom_bigelowRightConj : BraidGroup.permHom 5 bigelowRightConj = 1 := by
  rw [bigelowRightConj_def, map_mul, map_mul, map_inv, permHom_bigelowLoop, mul_one,
    inv_mul_cancel]

/-- The strand permutation of `bigelowCore` in $\mathfrak{S}_5$ is trivial. -/
@[simp, grind =]
theorem permHom_bigelowCore : BraidGroup.permHom 5 bigelowCore = 1 := by
  rw [bigelowCore_def, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
    permHom_bigelowRightConj, inv_one, mul_one, mul_one, mul_inv_cancel]

/-- The strand permutation of `bigelowBraid` in $\mathfrak{S}_5$ is trivial. -/
@[simp, grind =]
theorem permHom_bigelowBraid : BraidGroup.permHom 5 bigelowBraid = 1 := by
  rw [bigelowBraid_eq_conj_bigelowCore, map_mul, map_mul, map_inv, permHom_bigelowCore, mul_one,
    mul_inv_cancel]

/-- `bigelowLoop` belongs to the pure braid subgroup $P_5 \le B_5$. -/
theorem bigelowLoop_mem_pureSubgroup : bigelowLoop ∈ BraidGroup.pureSubgroup 5 := by
  rw [BraidGroup.mem_pureSubgroup, permHom_bigelowLoop]

/-- Bigelow's core commutator `bigelowCore` belongs to the pure braid subgroup $P_5 \le B_5$. -/
theorem bigelowCore_mem_pureSubgroup : bigelowCore ∈ BraidGroup.pureSubgroup 5 := by
  rw [BraidGroup.mem_pureSubgroup, permHom_bigelowCore]

/-- Bigelow's braid `bigelowBraid` belongs to the pure braid subgroup $P_5 \le B_5$. -/
theorem bigelowBraid_mem_pureSubgroup : bigelowBraid ∈ BraidGroup.pureSubgroup 5 := by
  rw [BraidGroup.mem_pureSubgroup, permHom_bigelowBraid]

end Purity

/-! ### 3. Nontriviality via the Hurwitz Action on $\mathfrak{S}_3^5$ -/

section HurwitzNontriviality

private def evalGen5 (i : Fin 4) (s : Bool) : BraidGroup 5 :=
  if s then BraidGroup.sigma i else (BraidGroup.sigma i)⁻¹

private def evalWord5 : List (Fin 4 × Bool) → BraidGroup 5
  | [] => 1
  | (i, s) :: w => evalGen5 i s * evalWord5 w

private def invWord5 : List (Fin 4 × Bool) → List (Fin 4 × Bool)
  | [] => []
  | (i, s) :: w => invWord5 w ++ [(i, !s)]

private lemma evalWord5_append (w₁ w₂ : List (Fin 4 × Bool)) :
    evalWord5 (w₁ ++ w₂) = evalWord5 w₁ * evalWord5 w₂ := by
  induction w₁ with
  | nil => simp [evalWord5]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    simp [evalWord5, ih, mul_assoc]

private lemma evalWord5_invWord5 (w : List (Fin 4 × Bool)) :
    evalWord5 (invWord5 w) = (evalWord5 w)⁻¹ := by
  induction w with
  | nil => simp [invWord5, evalWord5]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    rw [invWord5, evalWord5_append, ih, show evalWord5 ((i, s) :: w) = evalGen5 i s * evalWord5 w
      from rfl, mul_inv_rev]
    congr 1
    cases s <;> simp [evalWord5, evalGen5]

private def psiOneWord : List (Fin 4 × Bool) :=
  [(2, false), (1, true), (0, true), (0, true), (1, true),
   (3, true), (3, true), (3, true), (2, true), (1, true)]

private def psiTwoWord : List (Fin 4 × Bool) :=
  [(3, false), (2, true), (1, true), (0, false), (0, false), (1, true),
   (0, true), (0, true), (1, true), (1, true), (0, true),
   (3, true), (3, true), (3, true), (3, true), (3, true)]

private def loopWord : List (Fin 4 × Bool) :=
  [(3, true), (2, true), (1, true), (0, true), (0, true), (1, true), (2, true), (3, true)]

private def leftWord : List (Fin 4 × Bool) :=
  invWord5 psiOneWord ++ [(3, true)] ++ psiOneWord

private def rightWord : List (Fin 4 × Bool) :=
  invWord5 psiTwoWord ++ loopWord ++ psiTwoWord

private lemma evalWord5_psiOneWord : evalWord5 psiOneWord = bigelowPsiOne := by
  rw [bigelowPsiOne_def]
  simp only [psiOneWord, evalWord5, evalGen5, Bool.false_eq_true, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private lemma evalWord5_psiTwoWord : evalWord5 psiTwoWord = bigelowPsiTwo := by
  rw [bigelowPsiTwo_def]
  have hneg2 : (BraidGroup.sigma (n := 5) 0) ^ (-2 : ℤ) =
      (BraidGroup.sigma (n := 5) 0)⁻¹ * (BraidGroup.sigma (n := 5) 0)⁻¹ := by
    rw [show (-2 : ℤ) = -1 + -1 by decide, zpow_add, zpow_neg_one]
  rw [hneg2]
  simp only [psiTwoWord, evalWord5, evalGen5, Bool.false_eq_true, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private lemma evalWord5_loopWord : evalWord5 loopWord = bigelowLoop := by
  rw [bigelowLoop_def]
  simp only [loopWord, evalWord5, evalGen5, ↓reduceIte,
    pow_succ, pow_zero, one_mul, mul_one, mul_assoc]

private lemma evalWord5_leftWord : evalWord5 leftWord = bigelowLeftConj := by
  rw [leftWord, evalWord5_append, evalWord5_append, evalWord5_invWord5, evalWord5_psiOneWord,
    evalWord5, evalWord5, evalGen5, bigelowLeftConj_def]
  simp [mul_assoc]

private lemma evalWord5_rightWord : evalWord5 rightWord = bigelowRightConj := by
  rw [rightWord, evalWord5_append, evalWord5_append, evalWord5_invWord5, evalWord5_psiTwoWord,
    evalWord5_loopWord, bigelowRightConj_def]

private abbrev S3Code := Bool × Fin 3

private def s3Mul : S3Code → S3Code → S3Code
  | (false, k₁), (b, k₂) => (b, k₁ + k₂)
  | (true, k₁), (b, k₂) => (!b, k₁ - k₂)

private def s3Inv : S3Code → S3Code
  | (false, k) => (false, -k)
  | (true, k) => (true, k)

private def s3ToFun : S3Code → Fin 3 → Fin 3
  | (false, k), x => x + k
  | (true, k), x => k - x

private lemma s3ToFun_s3Inv_left (g : S3Code) (x : Fin 3) :
    s3ToFun (s3Inv g) (s3ToFun g x) = x := by
  rcases g with ⟨b, k⟩
  cases b <;> fin_cases k <;> fin_cases x <;> decide

private lemma s3ToFun_s3Inv_right (g : S3Code) (x : Fin 3) :
    s3ToFun g (s3ToFun (s3Inv g) x) = x := by
  rcases g with ⟨b, k⟩
  cases b <;> fin_cases k <;> fin_cases x <;> decide

private def s3ToPerm (g : S3Code) : Equiv.Perm (Fin 3) where
  toFun := s3ToFun g
  invFun := s3ToFun (s3Inv g)
  left_inv := s3ToFun_s3Inv_left g
  right_inv := s3ToFun_s3Inv_right g

private lemma s3ToPerm_mul (a b : S3Code) : s3ToPerm (s3Mul a b) = s3ToPerm a * s3ToPerm b := by
  ext x
  rcases a with ⟨ba, ka⟩
  rcases b with ⟨bb, kb⟩
  cases ba <;> cases bb <;> fin_cases ka <;> fin_cases kb <;> fin_cases x <;> decide

private lemma s3ToPerm_inv (a : S3Code) : s3ToPerm (s3Inv a) = (s3ToPerm a)⁻¹ := by
  ext x
  rcases a with ⟨ba, ka⟩
  cases ba <;> fin_cases ka <;> fin_cases x <;> decide

private lemma s3ToPerm_injective : Function.Injective s3ToPerm := by
  intro a b hab
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hab
  have h1 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 1) hab
  rcases a with ⟨ba, ka⟩
  rcases b with ⟨bb, kb⟩
  cases ba <;> cases bb <;> fin_cases ka <;> fin_cases kb <;> revert h0 h1 <;> decide

private structure Tup5 (α : Type) where
  (x0 x1 x2 x3 x4 : α)
  deriving DecidableEq

private def Tup5.get {α : Type} (t : Tup5 α) : Fin 5 → α
  | 0 => t.x0 | 1 => t.x1 | 2 => t.x2 | 3 => t.x3 | 4 => t.x4

private lemma Tup5.ext_get {α : Type} {u v : Tup5 α} (h : ∀ k : Fin 5, u.get k = v.get k) :
    u = v := by
  cases u; cases v; congr 1
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

private def stepS3Pair (s : Bool) (a b : S3Code) : S3Code × S3Code :=
  if s then (s3Mul (s3Mul a b) (s3Inv a), a)
  else (b, s3Mul (s3Mul (s3Inv b) a) b)

private def stepHurwitzS3 (i : Fin 4) (s : Bool) (t : Tup5 S3Code) : Tup5 S3Code :=
  match i with
  | ⟨0, _⟩ => let p := stepS3Pair s t.x0 t.x1; ⟨p.1, p.2, t.x2, t.x3, t.x4⟩
  | ⟨1, _⟩ => let p := stepS3Pair s t.x1 t.x2; ⟨t.x0, p.1, p.2, t.x3, t.x4⟩
  | ⟨2, _⟩ => let p := stepS3Pair s t.x2 t.x3; ⟨t.x0, t.x1, p.1, p.2, t.x4⟩
  | ⟨3, _⟩ => let p := stepS3Pair s t.x3 t.x4; ⟨t.x0, t.x1, t.x2, p.1, p.2⟩

private def evalHurwitzS3 : List (Fin 4 × Bool) → Tup5 S3Code → Tup5 S3Code
  | [], t => t
  | (i, s) :: w, t => stepHurwitzS3 i s (evalHurwitzS3 w t)

private lemma strand5_eq (i : Fin 4) : BraidGroup.strand (n := 5) i = ⟨i.val, by omega⟩ :=
  Fin.ext (BraidGroup.val_strand (n := 5) i)

private lemma strandSucc5_eq (i : Fin 4) :
    BraidGroup.strandSucc (n := 5) i = ⟨i.val + 1, by omega⟩ :=
  Fin.ext (BraidGroup.val_strandSucc (n := 5) i)

private lemma hurwitzGenFun_evalGen5_apply (i : Fin 4) (s : Bool) (t : Tup5 S3Code)
    (k : Fin 5) :
    HurwitzAction.hurwitzHom 5 (Equiv.Perm (Fin 3)) (evalGen5 i s)
        (fun j ↦ s3ToPerm (t.get j)) k =
      if s then
        if k = BraidGroup.strand i then
          s3ToPerm (t.get (BraidGroup.strand i)) * s3ToPerm (t.get (BraidGroup.strandSucc i)) *
            (s3ToPerm (t.get (BraidGroup.strand i)))⁻¹
        else if k = BraidGroup.strandSucc i then s3ToPerm (t.get (BraidGroup.strand i))
        else s3ToPerm (t.get k)
      else
        if k = BraidGroup.strand i then s3ToPerm (t.get (BraidGroup.strandSucc i))
        else if k = BraidGroup.strandSucc i then
          (s3ToPerm (t.get (BraidGroup.strandSucc i)))⁻¹ *
            s3ToPerm (t.get (BraidGroup.strand i)) * s3ToPerm (t.get (BraidGroup.strandSucc i))
        else s3ToPerm (t.get k) := by
  cases s
  · simp only [evalGen5, Bool.false_eq_true, ↓reduceIte,
      HurwitzAction.hurwitzHom_inv_sigma_apply]
    rw [HurwitzAction.hurwitzGenInvFun_def]
  · simp only [evalGen5, ↓reduceIte, HurwitzAction.hurwitzHom_sigma_apply]
    rw [HurwitzAction.hurwitzGenFun_def]

private lemma hurwitzHom_evalGen5_s3ToPerm (i : Fin 4) (s : Bool) (t : Tup5 S3Code) :
    HurwitzAction.hurwitzHom 5 (Equiv.Perm (Fin 3)) (evalGen5 i s)
        (fun k ↦ s3ToPerm (t.get k)) =
      fun k ↦ s3ToPerm ((stepHurwitzS3 i s t).get k) := by
  refine funext fun k ↦ ?_
  rw [hurwitzGenFun_evalGen5_apply, strand5_eq, strandSucc5_eq]
  fin_cases i <;> fin_cases k <;> cases s <;>
    simp [stepHurwitzS3, stepS3Pair, Tup5.get, s3ToPerm_mul, s3ToPerm_inv]

private lemma hurwitzHom_evalWord5_s3ToPerm (w : List (Fin 4 × Bool)) (t : Tup5 S3Code) :
    HurwitzAction.hurwitzHom 5 (Equiv.Perm (Fin 3)) (evalWord5 w) (fun k ↦ s3ToPerm (t.get k)) =
      fun k ↦ s3ToPerm ((evalHurwitzS3 w t).get k) := by
  induction w with
  | nil => simp [evalWord5, evalHurwitzS3]
  | cons x w ih =>
    rcases x with ⟨i, s⟩
    rw [evalWord5, map_mul, Equiv.Perm.mul_apply, ih, evalHurwitzS3,
      hurwitzHom_evalGen5_s3ToPerm]

private def s3WitnessTup : Tup5 S3Code :=
  ⟨(false, 0), (true, 1), (true, 1), (true, 1), (true, 0)⟩

private lemma evalHurwitzS3_left_right_ne :
    evalHurwitzS3 (leftWord ++ rightWord) s3WitnessTup ≠
      evalHurwitzS3 (rightWord ++ leftWord) s3WitnessTup := by decide

/-- Bigelow's conjugated factors `bigelowLeftConj` and `bigelowRightConj` do not commute in
`BraidGroup 5`, witnessed by the Hurwitz action of $B_5$ on $(\mathfrak{S}_3)^5$. -/
theorem bigelowLeftConj_mul_bigelowRightConj_ne :
    bigelowLeftConj * bigelowRightConj ≠ bigelowRightConj * bigelowLeftConj := by
  intro hcomm
  have hw : evalWord5 (leftWord ++ rightWord) = evalWord5 (rightWord ++ leftWord) := by
    rw [evalWord5_append, evalWord5_append, evalWord5_leftWord, evalWord5_rightWord, hcomm]
  have hhurw := congrArg
    (fun b ↦ HurwitzAction.hurwitzHom 5 (Equiv.Perm (Fin 3)) b
      (fun k ↦ s3ToPerm (s3WitnessTup.get k))) hw
  rw [hurwitzHom_evalWord5_s3ToPerm, hurwitzHom_evalWord5_s3ToPerm] at hhurw
  exact evalHurwitzS3_left_right_ne
    (Tup5.ext_get fun k ↦ s3ToPerm_injective (congrFun hhurw k))

/-- Bigelow's core commutator `bigelowCore` is nontrivial in `BraidGroup 5`. -/
theorem bigelowCore_ne_one : bigelowCore ≠ 1 := by
  intro hcore
  apply bigelowLeftConj_mul_bigelowRightConj_ne
  rw [bigelowCore_def, commutatorElement_def] at hcore
  calc
    bigelowLeftConj * bigelowRightConj =
        (bigelowLeftConj * bigelowRightConj * bigelowLeftConj⁻¹ * bigelowRightConj⁻¹) *
          (bigelowRightConj * bigelowLeftConj) := by group
    _ = bigelowRightConj * bigelowLeftConj := by rw [hcore, one_mul]

/-- Bigelow's five-strand braid `bigelowBraid` is nontrivial in `BraidGroup 5`, witnessed by the
Hurwitz action of $B_5$ on five-tuples of permutations in $\mathfrak{S}_3$. -/
theorem bigelowBraid_ne_one : bigelowBraid ≠ 1 := by
  intro h
  rw [bigelowBraid_eq_conj_bigelowCore] at h
  exact bigelowCore_ne_one
    (by simpa [mul_assoc] using congrArg (fun b ↦ bigelowPsiTwo⁻¹ * b * bigelowPsiTwo) h)

end HurwitzNontriviality

end KnotTheory
