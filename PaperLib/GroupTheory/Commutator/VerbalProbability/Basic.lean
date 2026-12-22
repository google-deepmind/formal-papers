module

public import PaperLib.GroupTheory.Formation.Defs
public import PaperLib.GroupTheory.MarkedGroup.Word
public import PaperLib.GroupTheory.Nilpotent.Engel
public import Mathlib.GroupTheory.CommutingProbability

import Mathlib.Tactic.FinCases

/-!
# Verbal Satisfaction Probabilities, Engel Words, and Pairwise Subgroup-Generation Probabilities

This module develops finitary word satisfaction probabilities `PaperLib.Group.wordProb G w` for
group words `w : FreeGroup α` over finite alphabets `α`, the canonical two-variable left-normed
Engel words `PaperLib.FreeGroup.engelWord n : FreeGroup (Fin 2)` and their identity
characterization via `Group.IsBoundedEngel n G`, pairwise subgroup-generation probabilities
`PaperLib.Group.subgroupGenProb2 ℭ G` for group classes `ℭ : GroupClass`, reductions of both
invariants to Mathlib's commuting probability `commProb G`, complement pair-counting formulas via
`Set.ncard`, and exact benchmark evaluations on `DihedralGroup 4` and `Equiv.Perm (Fin 3)`, under
standard Lean axioms.

## Main definitions

* `PaperLib.FreeGroup.engelWord`: canonical `2`-variable left-normed Engel word `[x₀, _n x₁]`.
* `PaperLib.Group.wordProb`: finitary word satisfaction probability of `w : FreeGroup α` in `G`.
* `PaperLib.Group.subgroupGenProb2`: pairwise subgroup-generation probability for a group class
  `ℭ : GroupClass`.

## Main results

* `PaperLib.FreeGroup.evalWord_const_one`, `PaperLib.FreeGroup.engelWord_def`,
  `PaperLib.FreeGroup.engelWord_zero`, `PaperLib.FreeGroup.engelWord_succ`,
  `PaperLib.FreeGroup.engelWord_one_eq_commutatorWord`, `PaperLib.FreeGroup.evalWord_engelWord`,
  `PaperLib.Group.satisfiesIdentity_engelWord_iff`,
  `PaperLib.Group.IsBoundedEngel.satisfiesIdentity_engelWord`: canonical `2`-variable Engel words
  and equivalence between `Group.SatisfiesIdentity` and `Group.IsBoundedEngel`.
* `PaperLib.Group.wordProb_def`, `PaperLib.Group.wordProb_eq_zero_of_infinite`,
  `PaperLib.Group.wordProb_one`, `PaperLib.Group.wordProb_nonneg`,
  `PaperLib.Group.inv_card_pow_le_wordProb`, `PaperLib.Group.wordProb_pos`,
  `PaperLib.Group.wordProb_le_one`, `PaperLib.Group.wordProb_eq_one_iff`,
  `PaperLib.Group.SatisfiesIdentity.wordProb_eq_one`, `PaperLib.Group.wordProb_prod`,
  `PaperLib.MulEquiv.wordProb_eq`: positivity, law characterization, product multiplicativity, and
  isomorphism invariance for word satisfaction probabilities.
* `PaperLib.Group.wordProb_fin_two_eq`, `PaperLib.Group.cast_ncard_evalWord_eq_one`,
  `PaperLib.Group.cast_ncard_evalWord_ne_one`, `PaperLib.Group.wordProb_commutatorWord`,
  `PaperLib.Group.wordProb_engelWord_eq`, `PaperLib.Group.wordProb_engelWord_one`,
  `PaperLib.Group.wordProb_engelWord_eq_one_iff`,
  `PaperLib.Group.IsBoundedEngel.wordProb_engelWord_eq_one`,
  `PaperLib.Group.cast_ncard_engelCommutator_ne_one`: two-variable specialization, complement
  counting, commutator-word reduction to `commProb`, and `n`-Engel word probability formulas.
* `PaperLib.Group.subgroupGenProb2_def`, `PaperLib.Group.subgroupGenProb2_eq_zero_of_infinite`,
  `PaperLib.Group.subgroupGenProb2_nonneg`, `PaperLib.Group.subgroupGenProb2_le_one`,
  `PaperLib.IsGroupClass.subgroupGenProb2_pos`, `PaperLib.IsGroupClass.subgroupGenProb2_congr`,
  `PaperLib.Group.cast_ncard_subgroupGen2`, `PaperLib.Group.cast_ncard_not_subgroupGen2`,
  `PaperLib.Subgroup.isMulCommutative_closure_pair_iff`,
  `PaperLib.Group.subgroupGenProb2_isMulCommutative`: pairwise subgroup-generation probabilities
  for group classes and reduction of the commutative class to `commProb`.
* `PaperLib.DihedralGroup.instIsBoundedEngelTwoFour`,
  `PaperLib.DihedralGroup.wordProb_engelWord_two_four`,
  `PaperLib.Equiv.Perm.wordProb_engelWord_two_fin_three`: concrete `2`-Engel probability benchmarks
  on `DihedralGroup 4` (`1`) and `Equiv.Perm (Fin 3)` (`2 / 3`).

## References

* C. Delizia, U. Jezernik, P. Moravec, and C. Nicotera, *Gaps in probabilities of satisfying some
  commutator-like identities*, Israel J. Math. 238 (2020), 677–698,
  `doi:10.1007/s11856-020-1999-7`.
* S. Eberhard, *Commuting probabilities of finite groups*, Bull. Lond. Math. Soc. 47 (2015),
  796–808, `doi:10.1112/blms/bdv050`.
* P. Erdős and P. Turán, *On some problems of a statistical group-theory. IV*, Acta Math. Acad.
  Sci. Hungar. 19 (1968), 413–435, `doi:10.1007/bf01894517`.
* R. M. Guralnick and J. S. Wilson, *Probabilistic generation of finite simple groups*, J. Algebra
  234 (2000), 743–792, `doi:10.1006/jabr.2000.8357`.
* W. H. Gustafson, *What is the probability that two group elements commute?*, Amer. Math.
  Monthly 80 (1973), 1031–1034, `doi:10.1080/00029890.1973.11993437`.
* H. Heineken, *Engelsche Elemente der Länge drei*, Illinois J. Math. 5 (1961), 681–707,
  `doi:10.1215/ijm/1255631589`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92, American Mathematical
  Society, Providence, RI, 2008, `doi:10.1090/gsm/092`.
* P. Lescot, *Isoclinism classes and commutativity degrees of finite groups*, J. Algebra 177
  (1995), 847–869, `doi:10.1006/jabr.1995.1331`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics
  80, Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
* Andrea Lucchini, *A generalization of a question asked by B. H. Neumann*, arXiv:2201.13244
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative

universe u

/-! ### 1. Canonical Two-Variable Engel Words -/

namespace PaperLib.FreeGroup

open _root_.FreeGroup

/-- Evaluating any word `w : FreeGroup α` at the constant trivial assignment `fun _ ↦ 1` yields
`1`. -/
@[simp, grind =]
theorem evalWord_const_one {α G : Type*} [Group G] (w : FreeGroup α) :
    evalWord w (fun _ : α ↦ (1 : G)) = 1 := by
  have hhom : FreeGroup.lift (fun _ : α ↦ (1 : G)) = 1 := by
    ext a
    simp
  exact DFunLike.congr_fun hhom w

/-- The canonical `2`-variable left-normed Engel word `[x₀, _n x₁]` in `FreeGroup (Fin 2)`, defined
recursively by `engelWord 0 = x₀` and `engelWord (n + 1) = ⁅engelWord n, x₁⁆`. -/
def engelWord : ℕ → FreeGroup (Fin 2)
  | 0 => FreeGroup.of 0
  | n + 1 => ⁅engelWord n, FreeGroup.of 1⁆

/-- Explicit recursion equation for `PaperLib.FreeGroup.engelWord`. -/
theorem engelWord_def :
    ∀ n : ℕ, engelWord n = Nat.rec (FreeGroup.of 0) (fun _ acc ↦ ⁅acc, FreeGroup.of 1⁆) n
  | 0 => rfl
  | n + 1 => congrArg (⁅·, FreeGroup.of 1⁆) (engelWord_def n)

/-- Base case `n = 0` of `PaperLib.FreeGroup.engelWord`. -/
@[simp, grind =]
theorem engelWord_zero : engelWord 0 = FreeGroup.of 0 := by rfl

/-- Recursive step `n + 1` of `PaperLib.FreeGroup.engelWord`. -/
@[simp, grind =]
theorem engelWord_succ (n : ℕ) : engelWord (n + 1) = ⁅engelWord n, FreeGroup.of 1⁆ := by rfl

/-- The `1`-Engel word coincides with `FreeGroup.commutatorWord`. -/
theorem engelWord_one_eq_commutatorWord : engelWord 1 = FreeGroup.commutatorWord := by
  rw [engelWord_succ, engelWord_zero, commutatorWord_def]

/-- Evaluating `PaperLib.FreeGroup.engelWord n` at `g : Fin 2 → G` produces the left-normed Engel
commutator `engelCommutator (g 0) (g 1) n`. -/
@[simp, grind =]
theorem evalWord_engelWord {G : Type*} [Group G] :
    ∀ (n : ℕ) (g : Fin 2 → G), evalWord (engelWord n) g = engelCommutator (g 0) (g 1) n
  | 0, g => by rw [engelWord_zero, evalWord_of, engelCommutator_zero]
  | n + 1, g => by
    rw [engelWord_succ, evalWord_commutatorElement, evalWord_engelWord n g, evalWord_of,
      engelCommutator_succ]

end PaperLib.FreeGroup

namespace PaperLib.Group

open _root_.Group

/-- A group `G` satisfies the group identity `PaperLib.FreeGroup.engelWord n` if and only if `G` is
a bounded `n`-Engel group (`Group.IsBoundedEngel n G`). -/
theorem satisfiesIdentity_engelWord_iff {G : Type*} [Group G] (n : ℕ) :
    SatisfiesIdentity G (PaperLib.FreeGroup.engelWord n) ↔ IsBoundedEngel n G := by
  rw [satisfiesIdentity_iff, isBoundedEngel_iff]
  constructor
  · intro h x y
    simpa using h ![x, y]
  · intro h g
    rw [PaperLib.FreeGroup.evalWord_engelWord]
    exact h (g 0) (g 1)

/-- Every bounded `n`-Engel group satisfies the identity `PaperLib.FreeGroup.engelWord n`. -/
theorem IsBoundedEngel.satisfiesIdentity_engelWord {G : Type*} [Group G] {n : ℕ}
    (hG : IsBoundedEngel n G) : SatisfiesIdentity G (PaperLib.FreeGroup.engelWord n) :=
  (satisfiesIdentity_engelWord_iff n).mpr hG

/-! ### 2. Finitary Word Satisfaction Probabilities -/

/-- The word satisfaction probability of `w : FreeGroup α` in a group `G`, defined as the fraction
of assignments `g : α → G` on which `w` evaluates to `1`. On infinite groups with nonempty `α`,
this evaluates to `0` via `Nat.card`. -/
noncomputable def wordProb (G : Type*) [Group G] {α : Type*} [Fintype α]
    (w : FreeGroup α) : ℚ :=
  Nat.card { g : α → G // FreeGroup.evalWord w g = 1 } / (Nat.card G : ℚ) ^ Fintype.card α

/-- Definitional unfolding of `PaperLib.Group.wordProb`. -/
theorem wordProb_def (G : Type*) [Group G] {α : Type*} [Fintype α] (w : FreeGroup α) :
    wordProb G w =
      Nat.card { g : α → G // FreeGroup.evalWord w g = 1 } /
        (Nat.card G : ℚ) ^ Fintype.card α := by rfl

/-- On an infinite group `G`, `wordProb G w = 0` for any word `w` over a nonempty finite alphabet
`α`. -/
@[simp]
theorem wordProb_eq_zero_of_infinite (G : Type*) [Group G] [Infinite G] {α : Type*} [Fintype α]
    [Nonempty α] (w : FreeGroup α) : wordProb G w = 0 := by
  rw [wordProb_def, @Nat.card_eq_zero_of_infinite G _, Nat.cast_zero,
    zero_pow Fintype.card_ne_zero, div_zero]

/-- On a finite group `G`, the trivial word `1 : FreeGroup α` has satisfaction probability `1`. -/
@[simp]
theorem wordProb_one (G : Type*) [Group G] [Finite G] {α : Type*} [Fintype α] :
    wordProb G (1 : FreeGroup α) = 1 := by
  rw [wordProb_def]
  have hcard : Nat.card { g : α → G // FreeGroup.evalWord (1 : FreeGroup α) g = 1 } =
      Nat.card G ^ Fintype.card α := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun g ↦ FreeGroup.evalWord_one g), Nat.card_fun,
      @Nat.card_eq_fintype_card α _]
  rw [hcard, Nat.cast_pow]
  exact div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr Finite.card_pos.ne'))

/-- Word satisfaction probabilities are nonnegative for every group `G`. -/
theorem wordProb_nonneg (G : Type*) [Group G] {α : Type*} [Fintype α] (w : FreeGroup α) :
    0 ≤ wordProb G w :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

/-- On a finite group `G`, the trivial valuation `fun _ ↦ 1` witnesses the universal lower bound
`((Nat.card G : ℚ) ^ Fintype.card α)⁻¹ ≤ wordProb G w`. -/
theorem inv_card_pow_le_wordProb (G : Type*) [Group G] [Finite G] {α : Type*} [Fintype α]
    (w : FreeGroup α) :
    ((Nat.card G : ℚ) ^ Fintype.card α)⁻¹ ≤ wordProb G w := by
  rw [wordProb_def, inv_eq_one_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  have hne : Nonempty { g : α → G // FreeGroup.evalWord w g = 1 } :=
    ⟨⟨fun _ ↦ 1, PaperLib.FreeGroup.evalWord_const_one w⟩⟩
  exact_mod_cast Finite.card_pos

/-- On a finite group `G`, every word `w : FreeGroup α` has strictly positive satisfaction
probability. -/
theorem wordProb_pos (G : Type*) [Group G] [Finite G] {α : Type*} [Fintype α]
    (w : FreeGroup α) : 0 < wordProb G w :=
  lt_of_lt_of_le
    (inv_pos.mpr (pow_pos (Nat.cast_pos.mpr Finite.card_pos) (Fintype.card α)))
    (inv_card_pow_le_wordProb G w)

/-- For every group `G` and word `w : FreeGroup α`, `wordProb G w ≤ 1`. -/
theorem wordProb_le_one (G : Type*) [Group G] {α : Type*} [Fintype α] (w : FreeGroup α) :
    wordProb G w ≤ 1 := by
  rcases finite_or_infinite G with hfin | hinf
  · refine div_le_one_of_le₀ ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    rw [← Nat.cast_pow, Nat.cast_le, ← Nat.card_eq_fintype_card (α := α), ← Nat.card_fun]
    exact Finite.card_subtype_le _
  · rcases isEmpty_or_nonempty α with hemp | hne
    · rw [wordProb_def, Fintype.card_eq_zero, pow_zero, div_one]
      exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr inferInstance
    · rw [wordProb_eq_zero_of_infinite]
      exact zero_le_one

/-- On a finite group `G`, `wordProb G w = 1` if and only if `G` satisfies the identity `w`. -/
theorem wordProb_eq_one_iff {G : Type*} [Group G] [Finite G] {α : Type*} [Fintype α]
    {w : FreeGroup α} :
    wordProb G w = 1 ↔ SatisfiesIdentity G w := by
  classical
  have _ := Fintype.ofFinite G
  rw [wordProb_def, div_eq_one_iff_eq (pow_ne_zero _ (Nat.cast_ne_zero.mpr Finite.card_pos.ne')),
    ← Set.coe_ofPred, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Nat.cast_pow,
    Nat.cast_inj, ← Fintype.card_fun, set_fintype_card_eq_univ_iff, Set.eq_univ_iff_forall,
    satisfiesIdentity_iff]
  rfl

/-- If a finite group `G` satisfies the identity `w`, then `wordProb G w = 1`. -/
theorem SatisfiesIdentity.wordProb_eq_one {G : Type*} [Group G] [Finite G] {α : Type*}
    [Fintype α] {w : FreeGroup α} (h : SatisfiesIdentity G w) :
    wordProb G w = 1 :=
  wordProb_eq_one_iff.mpr h

/-- Word satisfaction probability is multiplicative across binary direct products `G × H`. -/
theorem wordProb_prod (G H : Type*) [Group G] [Group H] {α : Type*} [Fintype α]
    (w : FreeGroup α) :
    wordProb (G × H) w = wordProb G w * wordProb H w := by
  simp_rw [wordProb_def, div_mul_div_comm, Nat.card_prod, Nat.cast_mul, mul_pow, ← Nat.cast_mul,
    ← Nat.card_prod]
  congr 2
  refine Nat.card_congr
    { toFun := fun gh ↦
        ⟨⟨Prod.fst ∘ gh.val,
            (FreeGroup.map_evalWord (MonoidHom.fst G H) w gh.val).symm.trans
              (congrArg Prod.fst gh.property)⟩,
         ⟨Prod.snd ∘ gh.val,
            (FreeGroup.map_evalWord (MonoidHom.snd G H) w gh.val).symm.trans
              (congrArg Prod.snd gh.property)⟩⟩
      invFun := fun p ↦
        ⟨fun a ↦ (p.1.val a, p.2.val a),
          Prod.ext
            ((FreeGroup.map_evalWord (MonoidHom.fst G H) w fun a ↦
                (p.1.val a, p.2.val a)).trans p.1.property)
            ((FreeGroup.map_evalWord (MonoidHom.snd G H) w fun a ↦
                (p.1.val a, p.2.val a)).trans p.2.property)⟩
      left_inv := fun gh ↦ by ext a <;> rfl
      right_inv := fun p ↦ by ext a <;> rfl }

end PaperLib.Group

namespace PaperLib.MulEquiv

/-- Multiplicatively isomorphic groups have equal word satisfaction probabilities. -/
theorem wordProb_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {α : Type*} [Fintype α] (w : FreeGroup α) :
    PaperLib.Group.wordProb G w = PaperLib.Group.wordProb H w := by
  rw [PaperLib.Group.wordProb_def, PaperLib.Group.wordProb_def, Nat.card_congr e.toEquiv]
  congr 2
  refine Nat.card_congr
    { toFun := fun g ↦
        ⟨e ∘ g.val, by
          change FreeGroup.evalWord w (e.toMonoidHom ∘ g.val) = 1
          rw [← FreeGroup.map_evalWord, g.property, map_one]⟩
      invFun := fun h ↦
        ⟨e.symm ∘ h.val, by
          change FreeGroup.evalWord w (e.symm.toMonoidHom ∘ h.val) = 1
          rw [← FreeGroup.map_evalWord, h.property, map_one]⟩
      left_inv := fun g ↦ by ext a; exact e.symm_apply_apply (g.val a)
      right_inv := fun h ↦ by ext a; exact e.apply_symm_apply (h.val a) }

end PaperLib.MulEquiv

namespace PaperLib.Group

open _root_.Group

/-- For a `2`-variable word `w : FreeGroup (Fin 2)`, `wordProb G w` equals the fraction of ordered
pairs `(x, y) : G × G` satisfying `FreeGroup.evalWord w ![x, y] = 1`. -/
theorem wordProb_fin_two_eq (G : Type*) [Group G] (w : FreeGroup (Fin 2)) :
    wordProb G w =
      Nat.card { p : G × G // FreeGroup.evalWord w ![p.1, p.2] = 1 } / (Nat.card G : ℚ) ^ 2 := by
  rw [wordProb_def, Fintype.card_fin]
  congr 2
  refine Nat.card_congr
    { toFun := fun g ↦ ⟨(g.val 0, g.val 1), by
        have hfun : ![g.val 0, g.val 1] = g.val := by ext i; fin_cases i <;> rfl
        rw [hfun]; exact g.property⟩
      invFun := fun p ↦ ⟨![p.val.1, p.val.2], p.property⟩
      left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }

/-- In a finite group `G`, the `Set.ncard` of ordered pairs `(x, y) : G × G` satisfying
`FreeGroup.evalWord w ![x, y] = 1` equals `wordProb G w * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_ncard_evalWord_eq_one (G : Type*) [Group G] [Finite G] (w : FreeGroup (Fin 2)) :
    (({ p : G × G | FreeGroup.evalWord w ![p.1, p.2] = 1 }.ncard : ℕ) : ℚ) =
      wordProb G w * (Nat.card G : ℚ) ^ 2 := by
  have hden : (Nat.card G : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  rw [wordProb_fin_two_eq, div_mul_cancel₀ _ hden, ← Nat.card_coe_set_eq]
  rfl

/-- In a finite group `G`, the `Set.ncard` of ordered pairs `(x, y) : G × G` on which a
`2`-variable word `w : FreeGroup (Fin 2)` evaluates nontrivially equals
`(1 - wordProb G w) * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_ncard_evalWord_ne_one (G : Type*) [Group G] [Finite G] (w : FreeGroup (Fin 2)) :
    (({ p : G × G | FreeGroup.evalWord w ![p.1, p.2] ≠ 1 }.ncard : ℕ) : ℚ) =
      (1 - wordProb G w) * (Nat.card G : ℚ) ^ 2 := by
  let S : Set (G × G) := { p : G × G | FreeGroup.evalWord w ![p.1, p.2] = 1 }
  have hcompl : { p : G × G | FreeGroup.evalWord w ![p.1, p.2] ≠ 1 } = Sᶜ := rfl
  have hsum : (S.ncard : ℚ) + (Sᶜ.ncard : ℚ) = (Nat.card G : ℚ) ^ 2 := by
    exact_mod_cast
      S.ncard_add_ncard_compl.trans ((Nat.card_prod G G).trans (sq (Nat.card G)).symm)
  rw [hcompl, sub_mul, one_mul, ← cast_ncard_evalWord_eq_one G w]
  linarith

/-- The word satisfaction probability of `FreeGroup.commutatorWord` in `G` equals Mathlib's
commuting probability `commProb G`. -/
@[simp]
theorem wordProb_commutatorWord (G : Type*) [Group G] :
    wordProb G FreeGroup.commutatorWord = commProb G := by
  rw [wordProb_fin_two_eq, commProb_def]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p : G × G ↦ ?_)
  rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, commutatorElement_eq_one_iff_commute]

/-- The word satisfaction probability of `PaperLib.FreeGroup.engelWord n` in `G` equals the
fraction of ordered pairs `(x, y) : G × G` satisfying `engelCommutator x y n = 1`. -/
theorem wordProb_engelWord_eq (G : Type*) [Group G] (n : ℕ) :
    wordProb G (PaperLib.FreeGroup.engelWord n) =
      Nat.card { p : G × G // engelCommutator p.1 p.2 n = 1 } / (Nat.card G : ℚ) ^ 2 := by
  rw [wordProb_fin_two_eq]
  congr 2
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p : G × G ↦ ?_)
  rw [PaperLib.FreeGroup.evalWord_engelWord, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero]

/-- The `1`-Engel word satisfaction probability equals `commProb G`. -/
theorem wordProb_engelWord_one (G : Type*) [Group G] :
    wordProb G (PaperLib.FreeGroup.engelWord 1) = commProb G := by
  rw [PaperLib.FreeGroup.engelWord_one_eq_commutatorWord, wordProb_commutatorWord]

/-- On a finite group `G`, `wordProb G (PaperLib.FreeGroup.engelWord n) = 1` if and only if `G` is
`n`-Engel (`Group.IsBoundedEngel n G`). -/
theorem wordProb_engelWord_eq_one_iff {G : Type*} [Group G] [Finite G] {n : ℕ} :
    wordProb G (PaperLib.FreeGroup.engelWord n) = 1 ↔ IsBoundedEngel n G :=
  wordProb_eq_one_iff.trans (satisfiesIdentity_engelWord_iff n)

/-- Every finite `n`-Engel group has `n`-Engel word satisfaction probability equal to `1`. -/
theorem IsBoundedEngel.wordProb_engelWord_eq_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hG : IsBoundedEngel n G) : wordProb G (PaperLib.FreeGroup.engelWord n) = 1 :=
  wordProb_engelWord_eq_one_iff.mpr hG

/-- In a finite group `G`, the `Set.ncard` of ordered pairs `(x, y) : G × G` with
`engelCommutator x y n ≠ 1` equals
`(1 - wordProb G (PaperLib.FreeGroup.engelWord n)) * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_ncard_engelCommutator_ne_one (G : Type*) [Group G] [Finite G] (n : ℕ) :
    (({ p : G × G | engelCommutator p.1 p.2 n ≠ 1 }.ncard : ℕ) : ℚ) =
      (1 - wordProb G (PaperLib.FreeGroup.engelWord n)) * (Nat.card G : ℚ) ^ 2 := by
  rw [← cast_ncard_evalWord_ne_one G (PaperLib.FreeGroup.engelWord n)]
  congr 2
  ext p
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, PaperLib.FreeGroup.evalWord_engelWord,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-! ### 3. Pairwise Subgroup-Generation Probabilities for Group Classes -/

/-- The pairwise subgroup-generation probability of a group class `ℭ : GroupClass.{u}` in a group
`G : Type u`, defined as the fraction of ordered pairs `(x, y) : G × G` whose generated subgroup
`Subgroup.closure ({x, y} : Set G)` belongs to `ℭ`. -/
noncomputable def subgroupGenProb2 (ℭ : GroupClass.{u}) (G : Type u) [Group G] : ℚ :=
  Nat.card { p : G × G // ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) } / (Nat.card G : ℚ) ^ 2

/-- Definitional unfolding of `PaperLib.Group.subgroupGenProb2`. -/
theorem subgroupGenProb2_def (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    subgroupGenProb2 ℭ G =
      Nat.card { p : G × G // ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) } /
        (Nat.card G : ℚ) ^ 2 := by rfl

/-- On an infinite group `G`, `subgroupGenProb2 ℭ G = 0`. -/
@[simp]
theorem subgroupGenProb2_eq_zero_of_infinite (ℭ : GroupClass.{u}) (G : Type u) [Group G]
    [Infinite G] : subgroupGenProb2 ℭ G = 0 := by
  rw [subgroupGenProb2_def, @Nat.card_eq_zero_of_infinite G _, Nat.cast_zero,
    zero_pow (by decide), div_zero]

/-- Pairwise subgroup-generation probabilities are nonnegative for every group `G`. -/
theorem subgroupGenProb2_nonneg (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    0 ≤ subgroupGenProb2 ℭ G :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Pairwise subgroup-generation probabilities are bounded above by `1` for every group `G`. -/
theorem subgroupGenProb2_le_one (ℭ : GroupClass.{u}) (G : Type u) [Group G] :
    subgroupGenProb2 ℭ G ≤ 1 := by
  rcases finite_or_infinite G with hfin | hinf
  · refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [← Nat.cast_pow, Nat.cast_le, sq, ← Nat.card_prod]
    exact Finite.card_subtype_le _
  · rw [subgroupGenProb2_eq_zero_of_infinite]
    exact zero_le_one

end PaperLib.Group

namespace PaperLib.IsGroupClass

/-- For an isomorphism-closed group class `ℭ` (containing subsingleton groups), `subgroupGenProb2 ℭ`
is strictly positive on every finite group `G`. -/
theorem subgroupGenProb2_pos {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    (G : Type u) [Group G] [Finite G] :
    0 < PaperLib.Group.subgroupGenProb2 ℭ G := by
  rw [PaperLib.Group.subgroupGenProb2_def]
  refine div_pos (Nat.cast_pos.mpr ?_) (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)
  have h1 : ({(1 : G), 1} : Set G) = {1} := Set.pair_eq_singleton 1
  have hsub : Subsingleton ↥(Subgroup.closure ({(1 : G), 1} : Set G)) := by
    rw [h1, Subgroup.closure_singleton_one]
    infer_instance
  have hne : Nonempty { p : G × G // ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) } :=
    ⟨⟨(1, 1), hℭ.of_subsingleton _⟩⟩
  exact Finite.card_pos

/-- For an isomorphism-closed group class `ℭ`, `subgroupGenProb2 ℭ` is invariant under group
isomorphisms. -/
theorem subgroupGenProb2_congr {ℭ : GroupClass.{u}} (hℭ : IsGroupClass ℭ)
    {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    PaperLib.Group.subgroupGenProb2 ℭ G = PaperLib.Group.subgroupGenProb2 ℭ H := by
  rw [PaperLib.Group.subgroupGenProb2_def, PaperLib.Group.subgroupGenProb2_def,
    Nat.card_congr e.toEquiv]
  congr 2
  have hpair : ∀ p : G × G,
      ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) ↔
        ℭ ↥(Subgroup.closure ({e p.1, e p.2} : Set H)) := fun p ↦ by
    have himg : (Subgroup.closure ({p.1, p.2} : Set G)).map e.toMonoidHom =
        Subgroup.closure ({e p.1, e p.2} : Set H) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      rfl
    exact hℭ.congr
      (((Subgroup.closure ({p.1, p.2} : Set G)).equivMapOfInjective e.toMonoidHom
        e.injective).trans (MulEquiv.subgroupCongr himg))
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨(e p.val.1, e p.val.2), (hpair p.val).mp p.property⟩
      invFun := fun q ↦ ⟨(e.symm q.val.1, e.symm q.val.2),
        (hpair (e.symm q.val.1, e.symm q.val.2)).mpr <| by
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact q.property⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }

end PaperLib.IsGroupClass

namespace PaperLib.Group

/-- In a finite group `G`, the `Set.ncard` of ordered pairs `(x, y) : G × G` generating a
`ℭ`-subgroup equals `subgroupGenProb2 ℭ G * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_ncard_subgroupGen2 (ℭ : GroupClass.{u}) (G : Type u) [Group G] [Finite G] :
    (({ p : G × G | ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) }.ncard : ℕ) : ℚ) =
      subgroupGenProb2 ℭ G * (Nat.card G : ℚ) ^ 2 := by
  have hden : (Nat.card G : ℚ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  rw [subgroupGenProb2_def, div_mul_cancel₀ _ hden, ← Nat.card_coe_set_eq]
  rfl

/-- In a finite group `G`, the `Set.ncard` of ordered pairs `(x, y) : G × G` whose generated
subgroup does not lie in `ℭ` equals `(1 - subgroupGenProb2 ℭ G) * (Nat.card G : ℚ) ^ 2`. -/
theorem cast_ncard_not_subgroupGen2 (ℭ : GroupClass.{u}) (G : Type u) [Group G] [Finite G] :
    (({ p : G × G | ¬ ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) }.ncard : ℕ) : ℚ) =
      (1 - subgroupGenProb2 ℭ G) * (Nat.card G : ℚ) ^ 2 := by
  let S : Set (G × G) := { p : G × G | ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) }
  have hcompl : { p : G × G | ¬ ℭ ↥(Subgroup.closure ({p.1, p.2} : Set G)) } = Sᶜ := rfl
  have hsum : (S.ncard : ℚ) + (Sᶜ.ncard : ℚ) = (Nat.card G : ℚ) ^ 2 := by
    exact_mod_cast
      S.ncard_add_ncard_compl.trans ((Nat.card_prod G G).trans (sq (Nat.card G)).symm)
  rw [hcompl, sub_mul, one_mul, ← cast_ncard_subgroupGen2 ℭ G]
  linarith

end PaperLib.Group

namespace PaperLib.Subgroup

/-- The subgroup generated by `{x, y}` in a group `G` is commutative if and only if `x` and `y`
commute. -/
theorem isMulCommutative_closure_pair_iff {G : Type*} [Group G] (x y : G) :
    IsMulCommutative ↥(Subgroup.closure ({x, y} : Set G)) ↔ Commute x y := by
  constructor
  · intro hcomm
    have hx : x ∈ Subgroup.closure ({x, y} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert x {y})
    have hy : y ∈ Subgroup.closure ({x, y} : Set G) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem x (Set.mem_singleton y))
    exact congrArg Subtype.val
      (mul_comm' (⟨x, hx⟩ : ↥(Subgroup.closure ({x, y} : Set G))) ⟨y, hy⟩)
  · intro hxy
    exact Subgroup.isMulCommutative_closure (Set.pairwise_pair.mpr fun _ ↦ ⟨hxy, hxy.symm⟩)

end PaperLib.Subgroup

namespace PaperLib.Group

/-- For the class of commutative groups `fun H _ ↦ IsMulCommutative H`, the pairwise
subgroup-generation probability coincides with `commProb G`. -/
@[simp]
theorem subgroupGenProb2_isMulCommutative (G : Type u) [Group G] :
    subgroupGenProb2 (fun H _ ↦ IsMulCommutative H) G = commProb G := by
  rw [subgroupGenProb2_def, commProb_def]
  congr 2
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun p : G × G ↦
      PaperLib.Subgroup.isMulCommutative_closure_pair_iff p.1 p.2)

end PaperLib.Group

/-! ### 4. Concrete Finite-Group Benchmarks (`D₄` and `S₃`) -/

namespace PaperLib.DihedralGroup

/-- The dihedral group `DihedralGroup 4` of order `8` (nilpotency class `2`) is `2`-Engel. -/
instance instIsBoundedEngelTwoFour : _root_.Group.IsBoundedEngel 2 (DihedralGroup 4) where
  engelCommutator_eq_one := by decide

/-- Because `DihedralGroup 4` is `2`-Engel, its `2`-Engel word satisfaction probability is `1`. -/
theorem wordProb_engelWord_two_four :
    PaperLib.Group.wordProb (DihedralGroup 4) (PaperLib.FreeGroup.engelWord 2) = 1 :=
  PaperLib.Group.IsBoundedEngel.wordProb_engelWord_eq_one
    (inferInstance : _root_.Group.IsBoundedEngel 2 (DihedralGroup 4))

end PaperLib.DihedralGroup

namespace PaperLib.Equiv.Perm

private def dihedralThreeToPermFinThree : DihedralGroup 3 → Equiv.Perm (Fin 3)
  | DihedralGroup.r i => (finRotate 3) ^ i.val
  | DihedralGroup.sr i => Equiv.swap 1 2 * (finRotate 3) ^ i.val

private lemma dihedralThreeToPermFinThree_mul (x y : DihedralGroup 3) :
    dihedralThreeToPermFinThree (x * y) =
      dihedralThreeToPermFinThree x * dihedralThreeToPermFinThree y := by
  ext k
  revert x y k
  decide

private lemma dihedralThreeToPermFinThree_injective :
    Function.Injective dihedralThreeToPermFinThree := by
  intro x y hxy
  have hk : ∀ k : Fin 3, dihedralThreeToPermFinThree x k = dihedralThreeToPermFinThree y k :=
    fun k ↦ congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ k) hxy
  revert x y hk
  decide

private noncomputable def dihedralThreeMulEquivPermFinThree :
    DihedralGroup 3 ≃* Equiv.Perm (Fin 3) :=
  MulEquiv.ofBijective
    ({ toFun := dihedralThreeToPermFinThree
       map_one' := by ext k; revert k; decide
       map_mul' := dihedralThreeToPermFinThree_mul } : DihedralGroup 3 →* Equiv.Perm (Fin 3))
    ((Fintype.bijective_iff_injective_and_card dihedralThreeToPermFinThree).mpr
      ⟨dihedralThreeToPermFinThree_injective, by
        rw [← Nat.card_eq_fintype_card, DihedralGroup.nat_card, Fintype.card_perm, Fintype.card_fin]
        rfl⟩)

/-- The symmetric group `Equiv.Perm (Fin 3)` of order `6` has `2`-Engel word satisfaction
probability `2 / 3` (`24` satisfying ordered pairs out of `36`). -/
theorem wordProb_engelWord_two_fin_three :
    PaperLib.Group.wordProb (Equiv.Perm (Fin 3)) (PaperLib.FreeGroup.engelWord 2) = 2 / 3 := by
  rw [← PaperLib.MulEquiv.wordProb_eq dihedralThreeMulEquivPermFinThree,
    PaperLib.Group.wordProb_engelWord_eq, DihedralGroup.nat_card]
  have hnum :
      Nat.card { p : DihedralGroup 3 × DihedralGroup 3 //
        engelCommutator p.1 p.2 2 = 1 } = 24 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hnum]
  norm_num

end PaperLib.Equiv.Perm

end
