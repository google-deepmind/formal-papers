/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.DyerLashof.BullettMacdonald
public import PaperLib.AlgebraicTopology.DyerLashof.KroneckerSteenrod

/-!
# Serre–Cartan Basis, Degree Grading, Sub-Hopf Algebras, and Excess Filtrations of $\mathcal{A}$

Constructs the Cartan–Serre admissible basis (`PaperLib.AlgebraicTopology.serreCartanBasis`) of
the mod-$2$ Steenrod algebra `AlgebraicTopology.ModTwoSteenrodAlgebra` over
$\mathbb{Z}/2\mathbb{Z}$, establishes its internal $\mathbb{N}$-grading by
`PaperLib.AlgebraicTopology.steenrodDegSubmodule`, defines the finite sub-Hopf algebras
$\mathcal{A}_n$ (`PaperLib.AlgebraicTopology.steenrodSubalgAn`), the exterior subalgebra
$E_1 = \langle Q_0, Q_1 \rangle$ (`PaperLib.AlgebraicTopology.steenrodSubalgE1`), Hopf quotients
$\mathcal{A}//B$ (`PaperLib.AlgebraicTopology.SteenrodHopfQuotient`), and the head-bounded and
excess-bounded Cartan–Serre filtrations $T_b$
(`PaperLib.AlgebraicTopology.steenrodHeadLeSubmodule`) and $E_r$
(`PaperLib.AlgebraicTopology.steenrodExcessLeSubmodule`). All results are proved unconditionally
under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicTopology.AdmissibleSqIndex`, `PaperLib.AlgebraicTopology.steenrodWord`:
  $2$-admissible multi-indices and iterated Steenrod words $\mathrm{Sq}^I$ in
  `ModTwoSteenrodAlgebra`.
* `PaperLib.AlgebraicTopology.mvSteenrodActionHom`: canonical $\mathbb{Z}/2\mathbb{Z}$-algebra
  representation of `ModTwoSteenrodAlgebra` on multivariate polynomials over
  $\mathbb{Z}/2\mathbb{Z}$.
* `PaperLib.AlgebraicTopology.steenrodDegSubmodule`,
  `PaperLib.AlgebraicTopology.serreCartanBasis`: homogeneous degree-$d$ submodules and the
  Cartan–Serre admissible basis of `ModTwoSteenrodAlgebra`.
* `PaperLib.AlgebraicTopology.steenrodSubalgAn`, `PaperLib.AlgebraicTopology.steenrodQ0`,
  `PaperLib.AlgebraicTopology.steenrodQ1`, `PaperLib.AlgebraicTopology.steenrodSubalgE1`: finite
  sub-Hopf algebras $\mathcal{A}_n$, Milnor primitives $Q_0, Q_1$, and the exterior subalgebra
  $E_1$.
* `PaperLib.AlgebraicTopology.steenrodLeftAugIdeal`,
  `PaperLib.AlgebraicTopology.SteenrodHopfQuotient`,
  `PaperLib.AlgebraicTopology.steenrodHopfQuotMap`,
  `PaperLib.AlgebraicTopology.steenrodHopfQuotAug`,
  `PaperLib.AlgebraicTopology.steenrodHopfQuotDescend`: left augmentation ideals
  $\mathcal{A} \cdot \overline{B}$, Hopf quotients $\mathcal{A}//B$, augmentation descent, and
  universal property.
* `PaperLib.AlgebraicTopology.steenrodHeadLeSubmodule`,
  `PaperLib.AlgebraicTopology.steenrodExcessLeSubmodule`, `PaperLib.AlgebraicTopology.sqWord`:
  head-bounded filtration $T_b$, excess-bounded filtration $E_r$, and iterated Steenrod word
  evaluation on graded Steenrod algebras.

## Main results

* `PaperLib.AlgebraicTopology.satisfiesAdemRelations_mvSteenrodSq`: multivariate Steenrod squares
  satisfy the mod-$2$ Adem relations.
* `PaperLib.AlgebraicTopology.span_admissibleSqIndex_steenrodWord_eq_top`,
  `PaperLib.AlgebraicTopology.linearIndependent_steenrodWord_admissibleSqIndex`: spanning and linear
  independence of admissible Steenrod words in `ModTwoSteenrodAlgebra`.
* `PaperLib.AlgebraicTopology.isInternal_steenrodDegSubmodule`: internal direct-sum decomposition
  $\mathcal{A} = \bigoplus_{d \in \mathbb{N}} \mathcal{A}_d$.
* `PaperLib.AlgebraicTopology.steenrodQ0_mul_self`,
  `PaperLib.AlgebraicTopology.steenrodQ1_mul_self`,
  `PaperLib.AlgebraicTopology.steenrodQ0_mul_Q1`,
  `PaperLib.AlgebraicTopology.steenrodSubalgE1_le_an_one`: exterior algebra relations in $E_1$ and
  the inclusion $E_1 \le \mathcal{A}_1$.
* `PaperLib.AlgebraicTopology.steenrodLeftAugIdeal_adjoin_eq_span`,
  `PaperLib.AlgebraicTopology.ker_steenrodHopfQuotMap`: generator descriptions of
  $\mathcal{A}\cdot\overline{B}$ and kernel of the Hopf quotient projection.
* `PaperLib.AlgebraicTopology.mem_steenrodDegSubmodule_iff`,
  `PaperLib.AlgebraicTopology.mem_steenrodHeadLeSubmodule_iff`,
  `PaperLib.AlgebraicTopology.mem_steenrodExcessLeSubmodule_iff`,
  `PaperLib.AlgebraicTopology.sqWord_eq_zero_of_excess_gt`: Serre–Cartan coordinate
  characterizations of the degree, head, and excess filtrations and unstability vanishing above
  excess.

## References

* J.-P. Serre, *Cohomologie modulo 2 des complexes d'Eilenberg–MacLane*, Comment. Math. Helv.
  **27** (1953), 198–232, `doi:10.1007/bf02564562`.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Annals of Mathematics Studies
  **50**, Princeton University Press, 1962, `doi:10.1515/9781400881673`.
* H. R. Margolis, *Spectra and the Steenrod Algebra: Modules over the Steenrod Algebra and the
  Stable Homotopy Category*, North-Holland Mathematical Library **29**, North-Holland, 1983,
  ISBN 978-0-444-86516-8, `doi:10.1016/s0924-6509(08)x7026-6`.
* Donald M. Davis, W. Stephen Wilson, *The cohomology of the connective spectra for {K}-theory
  revisited*, arXiv:2401.06615 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open _root_.AlgebraicTopology

namespace PaperLib.AlgebraicTopology

/-! ### Part 1: Admissible Multi-Indices and Steenrod Words -/

/-- Type of $2$-admissible multi-indices $I = (i_1, \dots, i_k)$ ($i_r \ge 2 i_{r+1}$, $i_r > 0$).
-/
abbrev AdmissibleSqIndex : Type :=
  { I : List ℕ // IsAdmissibleMultiIndex 2 I }

/-- `AdmissibleSqIndex` is nontrivial (`[] ≠ [1]`). -/
instance instNontrivialAdmissibleSqIndex : Nontrivial AdmissibleSqIndex :=
  ⟨⟨[], isAdmissibleMultiIndex_nil 2⟩, ⟨[1], isAdmissibleMultiIndex_singleton_one 2⟩, by simp⟩

/-- Iterated Steenrod word $\mathrm{Sq}^I = \mathrm{Sq}^{i_1} \cdots \mathrm{Sq}^{i_k}$ in
`ModTwoSteenrodAlgebra`. -/
@[expose] def steenrodWord : List ℕ → ModTwoSteenrodAlgebra
  | [] => 1
  | a :: I' => steenrodSqGen a * steenrodWord I'

/-- Definitional unfolding of `steenrodWord`. -/
lemma steenrodWord_def (I : List ℕ) :
    steenrodWord I = match I with
      | [] => 1
      | a :: I' => steenrodSqGen a * steenrodWord I' := by
  cases I <;> rfl

/-- The empty word evaluates to `1` in `ModTwoSteenrodAlgebra`. -/
@[simp, grind =] lemma steenrodWord_nil : steenrodWord [] = 1 := rfl

/-- Cons recursion for `steenrodWord`. -/
@[simp, grind =] lemma steenrodWord_cons (a : ℕ) (I' : List ℕ) :
    steenrodWord (a :: I') = steenrodSqGen a * steenrodWord I' := rfl

/-- Singleton word `steenrodWord [a]` equals `steenrodSqGen a`. -/
@[grind =] theorem steenrodWord_singleton (a : ℕ) :
    steenrodWord [a] = steenrodSqGen a := by
  simp

/-- Concatenation of multi-indices corresponds to multiplication of Steenrod words. -/
@[simp, grind =] theorem steenrodWord_append (I J : List ℕ) :
    steenrodWord (I ++ J) = steenrodWord I * steenrodWord J := by
  induction I with
  | nil => simp
  | cons a I' ih => simp [ih, mul_assoc]

/-- Universal lift evaluation of `steenrodWord I`. -/
theorem modTwoSteenrodLift_steenrodWord {B : Type*} [Ring B] [Algebra (ZMod 2) B]
    (sq : ℕ → B) (hAdem : SatisfiesAdemRelations sq) (I : List ℕ) :
    modTwoSteenrodLift sq hAdem (steenrodWord I) = (I.map sq).prod := by
  induction I with
  | nil => simp
  | cons a I' ih => simp [map_mul, ih]

/-- Augmentation of `steenrodWord I` equals `1` iff all entries vanish, and `0` otherwise. -/
theorem steenrodAugmentation_steenrodWord (I : List ℕ) :
    steenrodAugmentation (steenrodWord I) = if ∀ i ∈ I, i = 0 then 1 else 0 := by
  induction I with
  | nil => simp
  | cons a I' ih =>
    rw [steenrodWord_cons, map_mul, steenrodAugmentation_steenrodSqGen, ih]
    by_cases ha : a = 0 <;> by_cases hI' : ∀ i ∈ I', i = 0 <;> simp [ha, hI']

/-- Any Steenrod word with at least one positive entry lies in `steenrodAugmentationIdeal`. -/
theorem steenrodWord_mem_steenrodAugmentationIdeal_of_pos {I : List ℕ} (hI : ∃ i ∈ I, 0 < i) :
    steenrodWord I ∈ steenrodAugmentationIdeal := by
  rw [mem_steenrodAugmentationIdeal_iff, steenrodAugmentation_steenrodWord]
  obtain ⟨i, hi, hpos⟩ := hI
  rw [ite_eq_right fun h ↦ Nat.ne_of_gt hpos (h i hi)]

/-- Every nonempty admissible word lies in `steenrodAugmentationIdeal`. -/
theorem steenrodWord_mem_steenrodAugmentationIdeal_of_admissible {I : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 I) (hne : I ≠ []) :
    steenrodWord I ∈ steenrodAugmentationIdeal := by
  rcases I with _ | ⟨a, I'⟩
  · exact (hne rfl).elim
  · exact steenrodWord_mem_steenrodAugmentationIdeal_of_pos
      ⟨a, List.mem_cons_self, ((isAdmissibleMultiIndex_iff 2 (a :: I')).mp hI).1 a
        List.mem_cons_self⟩

/-! ### Part 2: Multivariate Polynomial Representation of `ModTwoSteenrodAlgebra` -/

private lemma zmod2_val_cast_eq_algebraMap {B : Type*} [Semiring B] [Algebra (ZMod 2) B]
    (z : ZMod 2) : (z.val : B) = algebraMap (ZMod 2) B z := by
  rw [← map_natCast (algebraMap (ZMod 2) B), ZMod.natCast_zmod_val]

/-- Multivariate Steenrod squares `mvSteenrodSq` satisfy `SatisfiesAdemRelations` on
`Module.End (ZMod 2) (MvPolynomial σ (ZMod 2))`. -/
theorem satisfiesAdemRelations_mvSteenrodSq {σ : Type*} :
    SatisfiesAdemRelations (mvSteenrodSq (σ := σ)) := by
  refine ⟨mvSteenrodSq_zero_eq_one, fun a b ha hab ↦ ?_⟩
  have had := mvSteenrodSq_comp_adem (σ := σ) ha hab
  refine had.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [← Module.End.mul_eq_comp, Algebra.smul_def, zmod2_val_cast_eq_algebraMap]

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-algebra representation of `ModTwoSteenrodAlgebra` on
`MvPolynomial σ (ZMod 2)`. -/
@[expose] def mvSteenrodActionHom {σ : Type*} :
    ModTwoSteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (MvPolynomial σ (ZMod 2)) :=
  modTwoSteenrodLift (mvSteenrodSq (σ := σ)) satisfiesAdemRelations_mvSteenrodSq

/-- Evaluation of `mvSteenrodActionHom` on `steenrodSqGen r`. -/
@[simp, grind =] theorem mvSteenrodActionHom_steenrodSqGen {σ : Type*} (r : ℕ) :
    mvSteenrodActionHom (σ := σ) (steenrodSqGen r) = mvSteenrodSq r :=
  modTwoSteenrodLift_steenrodSqGen _ _ r

/-- Evaluation of `mvSteenrodActionHom` on `steenrodWord I`. -/
@[simp, grind =] theorem mvSteenrodActionHom_steenrodWord {σ : Type*} (I : List ℕ) :
    mvSteenrodActionHom (σ := σ) (steenrodWord I) = mvSteenrodWord I := by
  induction I with
  | nil => simp [mvSteenrodActionHom]
  | cons a I' ih =>
    rw [steenrodWord_cons, map_mul, mvSteenrodActionHom_steenrodSqGen, ih,
      mvSteenrodWord_cons, Module.End.mul_eq_comp]

/-! ### Part 3: Degree Submodules and Adem Rewriting to Admissible Words -/

/-- Homogeneous degree-$d$ $\mathbb{Z}/2\mathbb{Z}$-submodule of `ModTwoSteenrodAlgebra`, spanned
by admissible words `steenrodWord I.1` of total degree `d`. -/
def steenrodDegSubmodule (d : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  Submodule.span (ZMod 2)
    { x | ∃ I : AdmissibleSqIndex, multiIndexDegree I.val = d ∧ steenrodWord I.val = x }

/-- Every admissible word `steenrodWord I` lies in `steenrodDegSubmodule (multiIndexDegree I)`. -/
theorem steenrodWord_mem_steenrodDegSubmodule_of_admissible {I : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 I) :
    steenrodWord I ∈ steenrodDegSubmodule (multiIndexDegree I) :=
  Submodule.subset_span ⟨⟨I, hI⟩, rfl, rfl⟩

private def coWordMoment : List ℕ → ℕ
  | [] => 0
  | _ :: L => coWordMoment L + L.sum

private lemma coWordMoment_append_zero_le (A B : List ℕ) :
    coWordMoment (A ++ B) ≤ coWordMoment (A ++ 0 :: B) := by
  induction A with
  | nil => simp [coWordMoment]
  | cons x A' ih =>
    simp only [List.cons_append, coWordMoment, List.sum_append, List.sum_cons, zero_add] at ih ⊢
    omega

private lemma coWordMoment_cons_lt_of_sum_eq {x : ℕ} {L₁ L₂ : List ℕ}
    (hsum : L₁.sum = L₂.sum) (hlt : coWordMoment L₁ < coWordMoment L₂) :
    coWordMoment (x :: L₁) < coWordMoment (x :: L₂) := by
  simp only [coWordMoment]
  omega

private lemma coWordMoment_append_rewritten_lt (A B : List ℕ) {a b c : ℕ}
    (hcb : c < b) (hsum : (a + b - c) + c = a + b) :
    coWordMoment (A ++ [a + b - c, c] ++ B) < coWordMoment (A ++ [a, b] ++ B) := by
  induction A with
  | nil =>
    simp only [List.nil_append, List.cons_append, coWordMoment, List.sum_cons]
    omega
  | cons x A' ih =>
    simp only [List.cons_append, List.append_assoc] at ih ⊢
    refine coWordMoment_cons_lt_of_sum_eq ?_ ih
    simp only [List.sum_append, List.sum_cons, List.sum_nil]
    omega

private lemma exists_zero_split (I : List ℕ) (h0 : 0 ∈ I) :
    ∃ A B : List ℕ, I = A ++ 0 :: B := by
  induction I with
  | nil => simp at h0
  | cons x I' ih =>
    rcases List.mem_cons.mp h0 with rfl | hmem
    · exact ⟨[], I', rfl⟩
    · obtain ⟨A, B, rfl⟩ := ih hmem
      exact ⟨x :: A, B, rfl⟩

private lemma exists_inadmissible_pair_split (I : List ℕ)
    (hnot : ¬ I.IsChain (IsAdmissibleStep 2)) :
    ∃ (A B : List ℕ) (a b : ℕ), I = A ++ [a, b] ++ B ∧ a < 2 * b := by
  induction I with
  | nil => exact (hnot List.IsChain.nil).elim
  | cons x I' ih =>
    rcases I' with _ | ⟨y, B⟩
    · exact (hnot (.singleton x)).elim
    · rw [List.isChain_cons_cons, not_and] at hnot
      by_cases hxy : IsAdmissibleStep 2 x y
      · obtain ⟨A, B', a, b, hEq, hab⟩ := ih (hnot hxy)
        exact ⟨x :: A, B', a, b, by simp [hEq], hab⟩
      · rw [isAdmissibleStep_iff] at hxy
        exact ⟨[], B, x, y, rfl, Nat.lt_of_not_ge hxy⟩

private lemma steenrodWord_mem_deg_aux :
    ∀ m : ℕ, ∀ I : List ℕ, I.length + coWordMoment I = m →
      steenrodWord I ∈ steenrodDegSubmodule (multiIndexDegree I) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro I hm
    by_cases h0 : 0 ∈ I
    · -- Step 1: Delete any `0` entry via `Sq^0 = 1`, strictly decreasing `length + coWordMoment`.
      obtain ⟨A, B, rfl⟩ := exists_zero_split I h0
      have hword : steenrodWord (A ++ 0 :: B) = steenrodWord (A ++ B) := by
        rw [steenrodWord_append, steenrodWord_cons, steenrodSqGen_zero, one_mul,
          steenrodWord_append]
      have hdeg : multiIndexDegree (A ++ 0 :: B) = multiIndexDegree (A ++ B) := by
        simp [multiIndexDegree_append, multiIndexDegree_cons]
      have hle_mom := coWordMoment_append_zero_le A B
      have hlt : (A ++ B).length + coWordMoment (A ++ B) < m := by
        rw [← hm]
        simp only [List.length_append, List.length_cons]
        omega
      rw [hword, hdeg]
      exact ih _ hlt (A ++ B) rfl
    · by_cases hchain : I.IsChain (IsAdmissibleStep 2)
      · -- Step 2: Already admissible with all entries positive.
        have hpos : ∀ i ∈ I, 0 < i := fun i hi ↦
          Nat.pos_of_ne_zero fun hiz ↦ h0 (hiz ▸ hi)
        have hAdm : IsAdmissibleMultiIndex 2 I :=
          (isAdmissibleMultiIndex_iff 2 I).mpr ⟨hpos, hchain, fun i _ ↦ isAdmissibleMod_two i⟩
        exact steenrodWord_mem_steenrodDegSubmodule_of_admissible hAdm
      · -- Step 3: Rewrite an inadmissible adjacent pair `(a, b)` via the Adem relation.
        obtain ⟨A, B, a, b, rfl, hab⟩ := exists_inadmissible_pair_split I hchain
        have ha : 0 < a := Nat.pos_of_ne_zero fun haz ↦
          h0 (by simp [haz])
        have had := satisfiesAdemRelations_steenrodSqGen.adem ha hab
        have hword : steenrodWord (A ++ [a, b] ++ B) =
            ∑ c ∈ Finset.range (a / 2 + 1),
              ademCoeff a b c • steenrodWord (A ++ [a + b - c, c] ++ B) := by
          rw [steenrodWord_append, steenrodWord_append, steenrodWord_cons, steenrodWord_cons,
            steenrodWord_nil, mul_one, had, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [steenrodWord_append, steenrodWord_append, steenrodWord_cons, steenrodWord_cons,
            steenrodWord_nil, mul_one, zmod2_val_cast_eq_algebraMap, ← Algebra.smul_def,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        rw [hword]
        refine Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ ?_
        have hca : c ≤ a / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        have hcb : c < b := by omega
        have hsum : (a + b - c) + c = a + b := by omega
        have hdeg : multiIndexDegree (A ++ [a + b - c, c] ++ B) =
            multiIndexDegree (A ++ [a, b] ++ B) := by
          simp only [multiIndexDegree_append, multiIndexDegree_cons, multiIndexDegree_nil,
            add_zero]
          omega
        have hlen_eq : (A ++ [a + b - c, c] ++ B).length = (A ++ [a, b] ++ B).length := by simp
        have hmom_lt : coWordMoment (A ++ [a + b - c, c] ++ B) <
            coWordMoment (A ++ [a, b] ++ B) :=
          coWordMoment_append_rewritten_lt A B hcb hsum
        have hlt : (A ++ [a + b - c, c] ++ B).length +
            coWordMoment (A ++ [a + b - c, c] ++ B) < m := by
          rw [← hm, hlen_eq]
          omega
        rw [← hdeg]
        exact ih _ hlt (A ++ [a + b - c, c] ++ B) rfl

/-- Every Steenrod word `steenrodWord I` lies in `steenrodDegSubmodule (multiIndexDegree I)`. -/
theorem steenrodWord_mem_steenrodDegSubmodule (I : List ℕ) :
    steenrodWord I ∈ steenrodDegSubmodule (multiIndexDegree I) :=
  steenrodWord_mem_deg_aux (I.length + coWordMoment I) I rfl

private lemma mul_mem_of_span {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {s t : Set A} {M : Submodule R A} {x y : A}
    (hx : x ∈ Submodule.span R s) (hy : y ∈ Submodule.span R t)
    (h : ∀ a ∈ s, ∀ b ∈ t, a * b ∈ M) :
    x * y ∈ M := by
  induction hx using Submodule.span_induction generalizing y with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv => exact h u hu v hv
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c _ _ h1 => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c h1
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_mul]; exact add_mem (h1 hy) (h2 hy)
  | smul c _ _ h1 => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ c (h1 hy)

/-- Multiplication sends `steenrodDegSubmodule d₁ × steenrodDegSubmodule d₂` into
`steenrodDegSubmodule (d₁ + d₂)`. -/
theorem mul_mem_steenrodDegSubmodule {d₁ d₂ : ℕ} {x y : ModTwoSteenrodAlgebra}
    (hx : x ∈ steenrodDegSubmodule d₁) (hy : y ∈ steenrodDegSubmodule d₂) :
    x * y ∈ steenrodDegSubmodule (d₁ + d₂) := by
  rw [steenrodDegSubmodule] at hx hy
  refine mul_mem_of_span hx hy fun _ ⟨I, hI, hIx⟩ _ ⟨J, hJ, hJy⟩ ↦ ?_
  rw [← hIx, ← hJy, ← hI, ← hJ, ← steenrodWord_append, ← multiIndexDegree_append]
  exact steenrodWord_mem_steenrodDegSubmodule (I.val ++ J.val)

/-- Admissible words span `ModTwoSteenrodAlgebra` over `ZMod 2`. -/
theorem span_admissibleSqIndex_steenrodWord_eq_top :
    Submodule.span (ZMod 2) (Set.range fun I : AdmissibleSqIndex ↦ steenrodWord I.val) = ⊤ := by
  rw [eq_top_iff]
  rintro θ -
  have hmem : θ ∈ (Algebra.adjoin (ZMod 2) (Set.range steenrodSqGen) :
      Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) := by
    rw [adjoin_range_steenrodSqGen_eq_top]; trivial
  have hle : ∀ d, steenrodDegSubmodule d ≤
      Submodule.span (ZMod 2) (Set.range fun I : AdmissibleSqIndex ↦ steenrodWord I.val) :=
    fun d ↦ Submodule.span_le.mpr fun x ⟨I, _, hEq⟩ ↦ hEq ▸ Submodule.subset_span ⟨I, rfl⟩
  let S : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
    { carrier := Submodule.span (ZMod 2) (Set.range fun I : AdmissibleSqIndex ↦ steenrodWord I.val)
      mul_mem' {a b} ha hb :=
        mul_mem_of_span ha hb fun _ ⟨I, hI⟩ _ ⟨J, hJ⟩ ↦ by
          rw [← hI, ← hJ, ← steenrodWord_append]
          exact hle _ (steenrodWord_mem_steenrodDegSubmodule (I.val ++ J.val))
      one_mem' := Submodule.subset_span ⟨⟨[], isAdmissibleMultiIndex_nil 2⟩, rfl⟩
      add_mem' := add_mem
      zero_mem' := zero_mem _
      algebraMap_mem' c := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c
          (Submodule.subset_span ⟨⟨[], isAdmissibleMultiIndex_nil 2⟩, rfl⟩) }
  have hS : Algebra.adjoin (ZMod 2) (Set.range steenrodSqGen) ≤ S :=
    Algebra.adjoin_le fun _ ⟨r, hr⟩ ↦ by
      rw [← hr, ← steenrodWord_singleton]
      exact hle _ (steenrodWord_mem_steenrodDegSubmodule [r])
  exact hS hmem

/-! ### Part 4: Cross-Length Serre–Cartan Linear Independence and Basis -/

private noncomputable def dyadicExp {n : ℕ} (d : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ 2 ^ d i

private lemma mvFundamentalProd_eq_dyadicExp (n : ℕ) :
    mvFundamentalProd n = MvPolynomial.monomial (dyadicExp (0 : Fin n → ℕ)) 1 := by
  have hsup : (dyadicExp (0 : Fin n → ℕ)).support = Finset.univ := by
    ext i; simp [dyadicExp]
  rw [mvFundamentalProd_def, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, hsup]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [dyadicExp]

private lemma mvSteenrodSq_monomial_dyadicExp {n : ℕ} (b : ℕ) (d : Fin n → ℕ) :
    mvSteenrodSq b (MvPolynomial.monomial (dyadicExp d) 1) =
      ∑ S : Finset (Fin n), if ∑ i ∈ S, 2 ^ d i = b then
        MvPolynomial.monomial (dyadicExp fun i ↦ d i + if i ∈ S then 1 else 0) 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsupd : (dyadicExp d).support = Finset.univ := by
    ext i; simp [dyadicExp]
  have hprod : MvPolynomial.monomial (dyadicExp d) (1 : ZMod 2) =
      ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ (2 ^ d i) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, hsupd]
    rfl
  have hfac : ∀ i : Fin n,
      mvTotalSteenrodSq (MvPolynomial.X i ^ (2 ^ d i) : MvPolynomial (Fin n) (ZMod 2)) =
        Polynomial.C (MvPolynomial.X i ^ (2 ^ (d i + 1))) * Polynomial.X ^ (2 ^ d i) +
          Polynomial.C (MvPolynomial.X i ^ (2 ^ d i)) := fun i ↦ by
    rw [map_pow, mvTotalSteenrodSq_X, add_pow_char_pow _ _ 2 (d i), mul_pow,
      ← map_pow Polynomial.C, ← map_pow Polynomial.C, ← pow_mul,
      (by ring : 2 * 2 ^ d i = 2 ^ (d i + 1)), add_comm]
  rw [hprod, mvSteenrodSq_apply, map_prod]
  simp_rw [hfac]
  rw [Finset.prod_add, Finset.powerset_univ, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum,
    ← map_prod Polynomial.C, mul_right_comm, ← map_mul Polynomial.C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  have hcomb : (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) ^ (2 ^ (d i + 1))) *
      (∏ i ∈ Finset.univ \ S, MvPolynomial.X i ^ (2 ^ d i)) =
      MvPolynomial.monomial (dyadicExp fun i ↦ d i + if i ∈ S then 1 else 0) 1 := by
    rw [dyadicExp, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    have hsub : (Finsupp.equivFunOnFinite.symm
        (fun i : Fin n ↦ 2 ^ (d i + if i ∈ S then 1 else 0))).support = Finset.univ := by
      ext i; simp
    rw [hsub, mul_comm, ← Finset.prod_sdiff (Finset.subset_univ S)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi ↦ ?_)
      (Finset.prod_congr rfl fun i hi ↦ by simp [ite_eq_left hi])
    rw [Finset.mem_sdiff] at hi
    simp [ite_eq_right hi.2]
  rw [hcomb]
  by_cases heq : ∑ i ∈ S, 2 ^ d i = b
  · subst heq; simp
  · rw [ite_eq_right (Ne.symm heq), ite_eq_right heq, mul_zero]

private noncomputable def revWord {n : ℕ} :
    List ℕ → Module.End (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))
  | [] => 1
  | b :: R => revWord R ∘ₗ mvSteenrodSq b

private lemma mvSteenrodWord_eq_revWord_reverse {n : ℕ} (B : List ℕ) :
    mvSteenrodWord (σ := Fin n) B = revWord B.reverse := by
  have happ : ∀ R₁ R₂ : List ℕ, revWord (n := n) (R₁ ++ R₂) = revWord R₂ ∘ₗ revWord R₁ := by
    intro R₁ R₂
    induction R₁ with
    | nil => exact LinearMap.ext fun _ ↦ rfl
    | cons x R₁ ihR => rw [List.cons_append, revWord, revWord, ihR]; rfl
  induction B with
  | nil => rfl
  | cons a B' ih => rw [List.reverse_cons, happ, mvSteenrodWord_cons, ih]; rfl

private lemma coeff_revWord_eq_zero_of_lt {n : ℕ} :
    ∀ (R : List ℕ) (d lvl : Fin n → ℕ), (∃ i, d i + R.length < lvl i) →
      (revWord R (MvPolynomial.monomial (dyadicExp d) 1)).coeff (dyadicExp lvl) = 0
  | [], d, lvl, ⟨i, hi⟩ => by
    rw [revWord, one_apply_eq_self, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hpow : 2 ^ d i = 2 ^ lvl i := DFunLike.congr_fun heq.symm i
    have := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    rw [List.length_nil] at hi
    omega
  | b :: R, d, lvl, ⟨i, hi⟩ => by
    rw [revWord, LinearMap.comp_apply, mvSteenrodSq_monomial_dyadicExp, map_sum,
      MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs
    · refine coeff_revWord_eq_zero_of_lt R _ lvl ⟨i, ?_⟩
      rw [List.length_cons] at hi
      split_ifs <;> omega
    · simp

private lemma coeff_serreExponent_eq_zero_of_length_lt {n : ℕ} {A B : List ℕ}
    (hA : IsAdmissibleMultiIndex 2 A) (hn : multiIndexDegree A ≤ n)
    (hlen : B.length < A.length) :
    (mvSteenrodWord B (mvFundamentalProd n)).coeff (serreExponent n A) = 0 := by
  let lvl : Fin n → ℕ := fun i ↦
    (Finset.range A.length).sup fun r ↦
      if i.val < serreBlockOffset A (r + 1) ∧ serreBlockOffset A r ≤ i.val then r + 1 else 0
  have hserre : serreExponent n A = dyadicExp lvl := by
    ext i; rfl
  let r₀ := A.length - 1
  have hr₀ : r₀ < A.length := Nat.sub_lt (by omega) Nat.one_pos
  have hApos : 0 < A[r₀] :=
    ((isAdmissibleMultiIndex_iff 2 A).mp hA).1 A[r₀] (List.getElem_mem hr₀)
  have halpha : 0 < serreAlpha A r₀ := by
    rw [serreAlpha_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr₀,
      Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      Option.getD_none, mul_zero, Nat.sub_zero]
    exact hApos
  have hcard : 0 < (serreBlock n A r₀).card := by
    rw [card_serreBlock hn hr₀]
    exact halpha
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard
  have hexp : 2 ^ lvl i₀ = 2 ^ A.length := by
    have h1 := serreExponent_apply_of_mem_serreBlock hr₀ hi₀
    have h2 : serreExponent n A i₀ = 2 ^ lvl i₀ := serreExponent_apply n A i₀
    rw [← h2, h1, show r₀ + 1 = A.length by omega]
  have hlvl : lvl i₀ = A.length :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hexp
  rw [hserre, mvSteenrodWord_eq_revWord_reverse, mvFundamentalProd_eq_dyadicExp]
  refine coeff_revWord_eq_zero_of_lt B.reverse 0 lvl ⟨i₀, ?_⟩
  rw [Pi.zero_apply, zero_add, List.length_reverse, hlvl]
  exact hlen

/-- **Serre–Cartan Linear Independence**: the admissible Steenrod words `{ steenrodWord I.1 }`
are linearly independent over `ZMod 2` in `ModTwoSteenrodAlgebra`. -/
theorem linearIndependent_steenrodWord_admissibleSqIndex :
    LinearIndependent (ZMod 2) (fun I : AdmissibleSqIndex ↦ steenrodWord I.val) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum I₀ hI₀
  by_contra hg₀
  -- Step 1: Select a maximal-length, reverse-lex-maximal term `A` in the nonzero support `s'`.
  let s' := s.filter fun I ↦ g I ≠ 0
  have hI₀s' : I₀ ∈ s' := Finset.mem_filter.mpr ⟨hI₀, hg₀⟩
  have hs'_ne : s'.Nonempty := ⟨I₀, hI₀s'⟩
  let kMax : ℕ := s'.sup fun I ↦ I.val.length
  let sMax := s'.filter fun I ↦ I.val.length = kMax
  obtain ⟨K, hKs', hKeq⟩ :=
    Finset.exists_mem_eq_sup s' hs'_ne (fun I : AdmissibleSqIndex ↦ I.val.length)
  have hKmax : K ∈ sMax := Finset.mem_filter.mpr ⟨hKs', hKeq.symm⟩
  let img := sMax.image fun I ↦ I.val.reverse
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.mem_image.mp
    (Finset.max'_mem img ⟨K.val.reverse, Finset.mem_image_of_mem _ hKmax⟩)
  have hAsMax : A ∈ sMax := hA_mem
  have hAs' : A ∈ s' := (Finset.mem_filter.mp hAsMax).1
  have hAlen : A.val.length = kMax := (Finset.mem_filter.mp hAsMax).2
  have hsum' : ∑ I ∈ s', g I • steenrodWord I.val = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ s), hsum]
    intro I hI hnot
    rw [Finset.mem_filter, not_and, not_not] at hnot
    rw [hnot hI, zero_smul]
  -- Step 2: Evaluate the multivariate action on `mvFundamentalProd |A|` at `serreExponent`.
  let n : ℕ := multiIndexDegree A.val
  have heval := congrArg
    (fun θ : ModTwoSteenrodAlgebra ↦
      ((mvSteenrodActionHom (σ := Fin n) θ) (mvFundamentalProd n)).coeff (serreExponent n A.val))
    hsum'
  have h0 : ((mvSteenrodActionHom (σ := Fin n) 0) (mvFundamentalProd n)).coeff
      (serreExponent n A.val) = 0 := by
    simp
  rw [h0, map_sum] at heval
  simp only [map_smul, mvSteenrodActionHom_steenrodWord, LinearMap.sum_apply,
    LinearMap.smul_apply, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul] at heval
  -- Step 3: Isolate the diagonal term `A` (`coeff = 1`) via length and reverse-lex triangularity.
  have hAdmA : A.val.IsChain (IsAdmissibleStep 2) :=
    ((isAdmissibleMultiIndex_iff 2 A.val).mp A.property).2.1
  rw [Finset.sum_eq_single A (fun B hBs' hBA ↦ ?_) (fun h ↦ (h hAs').elim),
    coeff_serreExponent_mvSteenrodWord_self hAdmA le_rfl, mul_one] at heval
  · exact (Finset.mem_filter.mp hAs').2 heval
  · have hBlen_le : B.val.length ≤ A.val.length := by
      rw [hAlen]
      exact Finset.le_sup (f := fun I : AdmissibleSqIndex ↦ I.val.length) hBs'
    rcases lt_or_eq_of_le hBlen_le with hlt | heq
    · rw [coeff_serreExponent_eq_zero_of_length_lt A.property le_rfl hlt, mul_zero]
    · by_cases hc :
          (mvSteenrodWord B.val (mvFundamentalProd n)).coeff (serreExponent n A.val) = 0
      · rw [hc, mul_zero]
      · rcases reverse_lex_of_coeff_serreExponent_ne_zero hAdmA le_rfl heq hc with
            heqAB | hlex
        · exact (hBA (Subtype.ext heqAB)).elim
        · have hBsMax : B ∈ sMax := Finset.mem_filter.mpr ⟨hBs', heq.trans hAlen⟩
          have hle := hA_eq ▸ Finset.le_max' img B.val.reverse
            (Finset.mem_image_of_mem _ hBsMax)
          exact (not_lt_of_ge hle hlex).elim

/-- The **Serre–Cartan admissible basis** of `ModTwoSteenrodAlgebra` over `ZMod 2`. -/
def serreCartanBasis : Module.Basis AdmissibleSqIndex (ZMod 2) ModTwoSteenrodAlgebra :=
  Module.Basis.mk linearIndependent_steenrodWord_admissibleSqIndex
    (le_of_eq span_admissibleSqIndex_steenrodWord_eq_top.symm)

/-- Basis vector evaluation `serreCartanBasis I = steenrodWord I.1`. -/
@[simp, grind =] theorem serreCartanBasis_apply (I : AdmissibleSqIndex) :
    serreCartanBasis I = steenrodWord I.val := by
  simp [serreCartanBasis]

private lemma serreCartan_sum_repr (θ : ModTwoSteenrodAlgebra) :
    (serreCartanBasis.repr θ).sum (fun I c ↦ c • steenrodWord I.val) = θ := by
  have h := serreCartanBasis.linearCombination_repr θ
  rw [Finsupp.linearCombination_apply] at h
  simpa only [serreCartanBasis_apply] using h

private lemma mem_span_admissible_iff (P : AdmissibleSqIndex → Prop) (θ : ModTwoSteenrodAlgebra) :
    θ ∈ Submodule.span (ZMod 2) { x | ∃ I : AdmissibleSqIndex, P I ∧ steenrodWord I.val = x } ↔
      ∀ I : AdmissibleSqIndex, serreCartanBasis.repr θ I ≠ 0 → P I := by
  refine ⟨fun hθ ↦ ?_, fun hθ ↦ ?_⟩
  · induction hθ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨J, hJ, rfl⟩ := hx
      intro I hI
      rw [← serreCartanBasis_apply, serreCartanBasis.repr_self, Finsupp.single_apply] at hI
      split_ifs at hI with hJI
      · exact hJI ▸ hJ
      · exact (hI rfl).elim
    | zero => simp
    | add x y _ _ hx hy =>
      intro I hI
      rw [map_add, add_apply] at hI
      by_cases hxI : serreCartanBasis.repr x I = 0
      · exact hy I (by simpa [hxI] using hI)
      · exact hx I hxI
    | smul c x _ hx =>
      intro I hI
      rw [map_smul, smul_apply] at hI
      exact hx I fun hx0 ↦ hI (by simp [hx0])
  · rw [← serreCartan_sum_repr θ]
    refine Submodule.sum_mem _ fun I hI ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨I, hθ I (Finsupp.mem_support_iff.mp hI), rfl⟩

/-- Characterization of `steenrodDegSubmodule d` via the Serre–Cartan basis coordinates. -/
theorem mem_steenrodDegSubmodule_iff {d : ℕ} {θ : ModTwoSteenrodAlgebra} :
    θ ∈ steenrodDegSubmodule d ↔
      ∀ I : AdmissibleSqIndex, serreCartanBasis.repr θ I ≠ 0 → multiIndexDegree I.val = d :=
  mem_span_admissible_iff (fun I ↦ multiIndexDegree I.val = d) θ

/-- Multiplication `SetLike.GradedMonoid` instance on `steenrodDegSubmodule`. -/
instance instSetLikeGradedMonoidSteenrodDegSubmodule :
    SetLike.GradedMonoid steenrodDegSubmodule where
  one_mem := steenrodWord_mem_steenrodDegSubmodule []
  mul_mem _ _ _ _ hx hy := mul_mem_steenrodDegSubmodule hx hy

private noncomputable def steenrodDecomposeLinear :
    ModTwoSteenrodAlgebra →ₗ[ZMod 2] DirectSum ℕ (fun d : ℕ ↦ steenrodDegSubmodule d) :=
  serreCartanBasis.constr (ZMod 2) fun I ↦
    DirectSum.of (fun d : ℕ ↦ steenrodDegSubmodule d) (multiIndexDegree I.val)
      ⟨steenrodWord I.val, steenrodWord_mem_steenrodDegSubmodule_of_admissible I.property⟩

/-- `ModTwoSteenrodAlgebra` is the internal direct sum of `steenrodDegSubmodule d`. -/
theorem isInternal_steenrodDegSubmodule : DirectSum.IsInternal steenrodDegSubmodule := by
  have hleft : Function.LeftInverse steenrodDecomposeLinear
      (DirectSum.coeLinearMap steenrodDegSubmodule) := by
    have hcomp : steenrodDecomposeLinear.comp (DirectSum.coeLinearMap steenrodDegSubmodule) =
        LinearMap.id := by
      refine DirectSum.linearMap_ext (ZMod 2) fun d ↦ LinearMap.ext fun ⟨y, hy⟩ ↦ ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨I, rfl, rfl⟩ := hz
        rw [steenrodDecomposeLinear]
        conv_lhs => arg 2; rw [← serreCartanBasis_apply I]
        rw [Module.Basis.constr_basis]
      | zero =>
        rw [map_zero]
        exact ((DirectSum.of (fun m ↦ steenrodDegSubmodule m) d).map_zero).symm
      | add _ _ _ _ h1 h2 =>
        simp only [map_add] at h1 h2 ⊢
        rw [h1, h2]
        exact ((DirectSum.of (fun m ↦ steenrodDegSubmodule m) d).map_add _ _).symm
      | smul c _ _ h1 =>
        simp only [map_smul] at h1 ⊢
        rw [h1]
        exact (DirectSum.of_smul _ _ _ _).symm
    exact fun x ↦ LinearMap.congr_fun hcomp x
  have hright : Function.RightInverse steenrodDecomposeLinear
      (DirectSum.coeLinearMap steenrodDegSubmodule) := by
    have hcomp : (DirectSum.coeLinearMap steenrodDegSubmodule).comp steenrodDecomposeLinear =
        LinearMap.id := by
      refine serreCartanBasis.ext fun I ↦ ?_
      rw [LinearMap.comp_apply, steenrodDecomposeLinear, Module.Basis.constr_basis,
        DirectSum.coeLinearMap_of, LinearMap.id_apply, serreCartanBasis_apply]
    exact fun θ ↦ LinearMap.congr_fun hcomp θ
  exact ⟨hleft.injective, hright.surjective⟩

/-! ### Part 5: Sub-Hopf Algebras $\mathcal{A}_n$, $E_1$, Quotients $\mathcal{A}//B$,
and Filtrations -/

/-- The finite sub-Hopf algebra $\mathcal{A}_n \subseteq \mathcal{A}$ generated over
$\mathbb{Z}/2\mathbb{Z}$ by $\mathrm{Sq}^1, \mathrm{Sq}^2, \dots, \mathrm{Sq}^{2^n}$. -/
def steenrodSubalgAn (n : ℕ) : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
  Algebra.adjoin (ZMod 2) (Set.range fun k : Fin (n + 1) ↦ steenrodSqGen (2 ^ k.val))

/-- Definitional unfolding of `steenrodSubalgAn`. -/
lemma steenrodSubalgAn_def (n : ℕ) :
    steenrodSubalgAn n =
      Algebra.adjoin (ZMod 2) (Set.range fun k : Fin (n + 1) ↦ steenrodSqGen (2 ^ k.val)) := by
  rw [steenrodSubalgAn]

/-- For every $k \le n$, $\mathrm{Sq}^{2^k} \in \mathcal{A}_n$. -/
theorem steenrodSqGen_two_pow_mem_an {k n : ℕ} (hk : k ≤ n) :
    steenrodSqGen (2 ^ k) ∈ steenrodSubalgAn n :=
  Algebra.subset_adjoin ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- Monotonicity $\mathcal{A}_m \le \mathcal{A}_n$ for $m \le n$. -/
@[gcongr] theorem steenrodSubalgAn_mono {m n : ℕ} (hmn : m ≤ n) :
    steenrodSubalgAn m ≤ steenrodSubalgAn n := by
  rw [steenrodSubalgAn, steenrodSubalgAn]
  exact Algebra.adjoin_le fun _ ⟨k, hk⟩ ↦
    hk ▸ steenrodSqGen_two_pow_mem_an (le_trans (by omega) hmn)

/-- Every generator $\mathrm{Sq}^{2^k}$ ($k \le n$) lies in `steenrodAugmentationIdeal`. -/
theorem steenrodSqGen_two_pow_mem_augmentationIdeal (k : ℕ) :
    steenrodSqGen (2 ^ k) ∈ steenrodAugmentationIdeal :=
  steenrodSqGen_mem_steenrodAugmentationIdeal (Nat.two_pow_pos k)

/-- The Milnor primitive $Q_0 = \mathrm{Sq}^1 \in \mathcal{A}$. -/
@[expose] def steenrodQ0 : ModTwoSteenrodAlgebra := steenrodSqGen 1

/-- The Milnor primitive $Q_1 = \mathrm{Sq}^1 \mathrm{Sq}^2 + \mathrm{Sq}^2 \mathrm{Sq}^1 \in
\mathcal{A}$. -/
@[expose] def steenrodQ1 : ModTwoSteenrodAlgebra :=
  steenrodSqGen 1 * steenrodSqGen 2 + steenrodSqGen 2 * steenrodSqGen 1

/-- Definitional unfolding of `steenrodQ0`. -/
lemma steenrodQ0_def : steenrodQ0 = steenrodSqGen 1 := rfl

/-- Definitional unfolding of `steenrodQ1`. -/
lemma steenrodQ1_def :
    steenrodQ1 = steenrodSqGen 1 * steenrodSqGen 2 + steenrodSqGen 2 * steenrodSqGen 1 := rfl

/-- $Q_0$ lies in `steenrodAugmentationIdeal`. -/
theorem steenrodQ0_mem_augmentationIdeal : steenrodQ0 ∈ steenrodAugmentationIdeal :=
  steenrodSqGen_mem_steenrodAugmentationIdeal Nat.one_pos

/-- $Q_1$ lies in `steenrodAugmentationIdeal`. -/
theorem steenrodQ1_mem_augmentationIdeal : steenrodQ1 ∈ steenrodAugmentationIdeal :=
  Ideal.add_mem _ (Ideal.mul_mem_left _ _ (steenrodSqGen_mem_steenrodAugmentationIdeal (by omega)))
    (Ideal.mul_mem_left _ _ (steenrodSqGen_mem_steenrodAugmentationIdeal Nat.one_pos))

/-- The exterior subalgebra $E_1 = \langle Q_0, Q_1 \rangle \subseteq \mathcal{A}$. -/
def steenrodSubalgE1 : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
  Algebra.adjoin (ZMod 2) {steenrodQ0, steenrodQ1}

/-- Definitional unfolding of `steenrodSubalgE1`. -/
lemma steenrodSubalgE1_def :
    steenrodSubalgE1 = Algebra.adjoin (ZMod 2) {steenrodQ0, steenrodQ1} := by
  rw [steenrodSubalgE1]

/-- $Q_0 \in E_1$. -/
theorem steenrodQ0_mem_e1 : steenrodQ0 ∈ steenrodSubalgE1 :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- $Q_1 \in E_1$. -/
theorem steenrodQ1_mem_e1 : steenrodQ1 ∈ steenrodSubalgE1 :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Inclusion $E_1 \le \mathcal{A}_1$. -/
theorem steenrodSubalgE1_le_an_one : steenrodSubalgE1 ≤ steenrodSubalgAn 1 := by
  rw [steenrodSubalgE1]
  refine Algebra.adjoin_le ?_
  intro x hx
  have h1 : steenrodSqGen 1 ∈ steenrodSubalgAn 1 := by
    simpa using steenrodSqGen_two_pow_mem_an (k := 0) (n := 1) (by omega)
  have h2 : steenrodSqGen 2 ∈ steenrodSubalgAn 1 := by
    simpa using steenrodSqGen_two_pow_mem_an (k := 1) (n := 1) (by omega)
  rcases hx with rfl | rfl
  · exact h1
  · exact add_mem (mul_mem h1 h2) (mul_mem h2 h1)

/-- Nilpotence $Q_0^2 = 0$ in `ModTwoSteenrodAlgebra`. -/
theorem steenrodQ0_mul_self : steenrodQ0 * steenrodQ0 = 0 :=
  sq_one_mul_sq_one_eq_zero_of_adem satisfiesAdemRelations_steenrodSqGen

private lemma sq2_mul_sq3_eq_sq5_add_sq4_sq1 :
    steenrodSqGen 2 * steenrodSqGen 3 =
      steenrodSqGen 5 + steenrodSqGen 4 * steenrodSqGen 1 := by
  have h := satisfiesAdemRelations_steenrodSqGen.adem (a := 2) (b := 3) (by omega) (by omega)
  rw [(rfl : 2 / 2 + 1 = 2), Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [ademCoeff_two_three_zero, ademCoeff_two_three_one, ZMod.val_one] using h

private lemma sq3_mul_sq3_eq_sq5_sq1 :
    steenrodSqGen 3 * steenrodSqGen 3 = steenrodSqGen 5 * steenrodSqGen 1 := by
  have h := satisfiesAdemRelations_steenrodSqGen.adem (a := 3) (b := 3) (by omega) (by omega)
  rw [(rfl : 3 / 2 + 1 = 2), Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [ademCoeff_three_three_zero, ademCoeff_three_three_one, ZMod.val_one] using h

private lemma two_smul_zmod2 (x : ModTwoSteenrodAlgebra) : x + x = 0 := by
  have h2 : ((2 : ℕ) : ZMod 2) • x = 0 := by
    rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
  rw [Nat.cast_smul_eq_nsmul (ZMod 2), two_nsmul] at h2
  exact h2

/-- Nilpotence $Q_1^2 = 0$ in `ModTwoSteenrodAlgebra`. -/
theorem steenrodQ1_mul_self : steenrodQ1 * steenrodQ1 = 0 := by
  have h11 : steenrodSqGen 1 * steenrodSqGen 1 = 0 := steenrodQ0_mul_self
  have h12 : steenrodSqGen 1 * steenrodSqGen 2 = steenrodSqGen 3 :=
    sq1_mul_sq2_eq_sq3_of_adem satisfiesAdemRelations_steenrodSqGen
  have h22 : steenrodSqGen 2 * steenrodSqGen 2 = steenrodSqGen 3 * steenrodSqGen 1 :=
    sq2_mul_sq2_eq_sq3_mul_sq1_of_adem satisfiesAdemRelations_steenrodSqGen
  have ht1 : (steenrodSqGen 1 * steenrodSqGen 2) * (steenrodSqGen 1 * steenrodSqGen 2) =
      steenrodSqGen 5 * steenrodSqGen 1 := by
    rw [h12, sq3_mul_sq3_eq_sq5_sq1]
  have ht2 : (steenrodSqGen 1 * steenrodSqGen 2) * (steenrodSqGen 2 * steenrodSqGen 1) = 0 := by
    calc
      (steenrodSqGen 1 * steenrodSqGen 2) * (steenrodSqGen 2 * steenrodSqGen 1)
        = (steenrodSqGen 1 * (steenrodSqGen 2 * steenrodSqGen 2)) * steenrodSqGen 1 := by
          simp only [mul_assoc]
      _ = (steenrodSqGen 1 * steenrodSqGen 3) * (steenrodSqGen 1 * steenrodSqGen 1) := by
          rw [h22]; simp only [mul_assoc]
      _ = 0 := by rw [h11, mul_zero]
  have ht3 : (steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 1 * steenrodSqGen 2) = 0 := by
    calc
      (steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 1 * steenrodSqGen 2)
        = steenrodSqGen 2 * (steenrodSqGen 1 * steenrodSqGen 1) * steenrodSqGen 2 := by
          simp only [mul_assoc]
      _ = 0 := by rw [h11, mul_zero, zero_mul]
  have ht4 : (steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 2 * steenrodSqGen 1) =
      steenrodSqGen 5 * steenrodSqGen 1 := by
    calc
      (steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 2 * steenrodSqGen 1)
        = (steenrodSqGen 2 * (steenrodSqGen 1 * steenrodSqGen 2)) * steenrodSqGen 1 := by
          simp only [mul_assoc]
      _ = (steenrodSqGen 2 * steenrodSqGen 3) * steenrodSqGen 1 := by rw [h12]
      _ = (steenrodSqGen 5 + steenrodSqGen 4 * steenrodSqGen 1) * steenrodSqGen 1 := by
          rw [sq2_mul_sq3_eq_sq5_add_sq4_sq1]
      _ = steenrodSqGen 5 * steenrodSqGen 1 +
            steenrodSqGen 4 * (steenrodSqGen 1 * steenrodSqGen 1) := by
          rw [add_mul, mul_assoc]
      _ = steenrodSqGen 5 * steenrodSqGen 1 := by rw [h11, mul_zero, add_zero]
  calc
    steenrodQ1 * steenrodQ1
      = (steenrodSqGen 1 * steenrodSqGen 2) * (steenrodSqGen 1 * steenrodSqGen 2) +
          (steenrodSqGen 1 * steenrodSqGen 2) * (steenrodSqGen 2 * steenrodSqGen 1) +
          ((steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 1 * steenrodSqGen 2) +
          (steenrodSqGen 2 * steenrodSqGen 1) * (steenrodSqGen 2 * steenrodSqGen 1)) := by
        rw [steenrodQ1_def, add_mul, mul_add, mul_add, add_assoc]
    _ = steenrodSqGen 5 * steenrodSqGen 1 + steenrodSqGen 5 * steenrodSqGen 1 := by
        rw [ht1, ht2, ht3, ht4, add_zero, zero_add]
    _ = 0 := two_smul_zmod2 _

/-- Commutation $Q_0 Q_1 = Q_1 Q_0$ in `ModTwoSteenrodAlgebra`. -/
theorem steenrodQ0_mul_Q1 : steenrodQ0 * steenrodQ1 = steenrodQ1 * steenrodQ0 := by
  have h11 : steenrodSqGen 1 * steenrodSqGen 1 = 0 := steenrodQ0_mul_self
  have h12 : steenrodSqGen 1 * steenrodSqGen 2 = steenrodSqGen 3 :=
    sq1_mul_sq2_eq_sq3_of_adem satisfiesAdemRelations_steenrodSqGen
  calc
    steenrodQ0 * steenrodQ1
      = steenrodSqGen 1 * (steenrodSqGen 1 * steenrodSqGen 2) +
          steenrodSqGen 1 * (steenrodSqGen 2 * steenrodSqGen 1) := by
        rw [steenrodQ0_def, steenrodQ1_def, mul_add]
    _ = steenrodSqGen 3 * steenrodSqGen 1 := by
        rw [← mul_assoc, h11, zero_mul, zero_add, ← mul_assoc, h12]
    _ = (steenrodSqGen 1 * steenrodSqGen 2) * steenrodSqGen 1 +
          steenrodSqGen 2 * (steenrodSqGen 1 * steenrodSqGen 1) := by
        rw [h12, h11, mul_zero, add_zero]
    _ = steenrodQ1 * steenrodQ0 := by
        rw [steenrodQ1_def, steenrodQ0_def, add_mul, mul_assoc, mul_assoc]

/-- The left $\mathcal{A}$-ideal $\mathcal{A} \cdot \overline{B}$ generated by positive-degree
elements of a subalgebra $B \subseteq \mathcal{A}$. -/
def steenrodLeftAugIdeal (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    Submodule ModTwoSteenrodAlgebra ModTwoSteenrodAlgebra :=
  Submodule.span ModTwoSteenrodAlgebra
    ((B : Set ModTwoSteenrodAlgebra) ∩ (steenrodAugmentationIdeal : Set ModTwoSteenrodAlgebra))

/-- Definitional unfolding of `steenrodLeftAugIdeal`. -/
lemma steenrodLeftAugIdeal_def (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    steenrodLeftAugIdeal B = Submodule.span ModTwoSteenrodAlgebra
      ((B : Set ModTwoSteenrodAlgebra) ∩
        (steenrodAugmentationIdeal : Set ModTwoSteenrodAlgebra)) := by
  rw [steenrodLeftAugIdeal]

/-- Every element of `B ∩ steenrodAugmentationIdeal` lies in `steenrodLeftAugIdeal B`. -/
theorem mem_steenrodLeftAugIdeal_of_mem {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra}
    {b : ModTwoSteenrodAlgebra} (hbB : b ∈ B) (hbAug : b ∈ steenrodAugmentationIdeal) :
    b ∈ steenrodLeftAugIdeal B :=
  Submodule.subset_span ⟨hbB, hbAug⟩

/-- If $B_1 \le B_2$, then `steenrodLeftAugIdeal B₁ ≤ steenrodLeftAugIdeal B₂`. -/
@[gcongr] theorem steenrodLeftAugIdeal_mono {B₁ B₂ : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra}
    (hB : B₁ ≤ B₂) : steenrodLeftAugIdeal B₁ ≤ steenrodLeftAugIdeal B₂ :=
  Submodule.span_mono fun _ ⟨hb1, hbAug⟩ ↦ ⟨hB hb1, hbAug⟩

/-- For any set `S ⊆ steenrodAugmentationIdeal`, the left ideal
`steenrodLeftAugIdeal (Algebra.adjoin (ZMod 2) S)` equals the left submodule generated by `S`. -/
theorem steenrodLeftAugIdeal_adjoin_eq_span {S : Set ModTwoSteenrodAlgebra}
    (hS : ∀ s ∈ S, s ∈ steenrodAugmentationIdeal) :
    steenrodLeftAugIdeal (Algebra.adjoin (ZMod 2) S) =
      Submodule.span ModTwoSteenrodAlgebra S := by
  refine le_antisymm ?_ (Submodule.span_mono fun s hs ↦ ⟨Algebra.subset_adjoin hs, hS s hs⟩)
  rw [steenrodLeftAugIdeal_def, Submodule.span_le]
  rintro b ⟨hbAdj, hbAug⟩
  let I : Submodule ModTwoSteenrodAlgebra ModTwoSteenrodAlgebra :=
    Submodule.span ModTwoSteenrodAlgebra S
  let T : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
    { carrier := { x | x - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation x) ∈ I }
      mul_mem' {x y} hx hy := by
        change x * y - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation (x * y)) ∈ I
        rw [map_mul steenrodAugmentation,
          map_mul (algebraMap (ZMod 2) ModTwoSteenrodAlgebra)]
        have hid : x * y -
            algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation x) *
              algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation y) =
            x • (y - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation y)) +
              algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation y) •
                (x - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation x)) := by
          simp only [smul_eq_mul, mul_sub]
          rw [← Algebra.commutes (steenrodAugmentation y) x, sub_add_sub_cancel,
            ← map_mul (algebraMap (ZMod 2) ModTwoSteenrodAlgebra),
            mul_comm (steenrodAugmentation x), map_mul]
        rw [hid]
        exact I.add_mem (I.smul_mem x hy) (I.smul_mem _ hx)
      one_mem' := by
        change (1 : ModTwoSteenrodAlgebra) -
            algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation 1) ∈ I
        simp [I.zero_mem]
      add_mem' {x y} hx hy := by
        change x + y -
            algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation (x + y)) ∈ I
        rw [map_add steenrodAugmentation, map_add (algebraMap (ZMod 2) ModTwoSteenrodAlgebra),
          add_sub_add_comm]
        exact I.add_mem hx hy
      zero_mem' := by
        change (0 : ModTwoSteenrodAlgebra) -
            algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation 0) ∈ I
        simp [I.zero_mem]
      algebraMap_mem' c := by
        change algebraMap (ZMod 2) ModTwoSteenrodAlgebra c -
            algebraMap (ZMod 2) ModTwoSteenrodAlgebra
              (steenrodAugmentation (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c)) ∈ I
        simp [AlgHom.commutes, I.zero_mem] }
  have hle : Algebra.adjoin (ZMod 2) S ≤ T := Algebra.adjoin_le fun s hs ↦ by
    change s - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation s) ∈ I
    have hs0 : steenrodAugmentation s = 0 := (mem_steenrodAugmentationIdeal_iff s).mp (hS s hs)
    rw [hs0, map_zero, sub_zero]
    exact Submodule.subset_span hs
  have hbT : b - algebraMap (ZMod 2) ModTwoSteenrodAlgebra (steenrodAugmentation b) ∈ I :=
    hle hbAdj
  have hb0 : steenrodAugmentation b = 0 := (mem_steenrodAugmentationIdeal_iff b).mp hbAug
  rw [hb0, map_zero, sub_zero] at hbT
  exact hbT

/-- The left ideal $\mathcal{A} \cdot \overline{\mathcal{A}_n}$ is generated over $\mathcal{A}$
by $\mathrm{Sq}^1, \mathrm{Sq}^2, \dots, \mathrm{Sq}^{2^n}$. -/
theorem steenrodLeftAugIdeal_an_eq_span (n : ℕ) :
    steenrodLeftAugIdeal (steenrodSubalgAn n) =
      Submodule.span ModTwoSteenrodAlgebra
        (Set.range fun k : Fin (n + 1) ↦ steenrodSqGen (2 ^ k.val)) := by
  rw [steenrodSubalgAn_def]
  exact steenrodLeftAugIdeal_adjoin_eq_span fun _ ⟨k, hk⟩ ↦
    hk ▸ steenrodSqGen_two_pow_mem_augmentationIdeal k.val

/-- The left ideal $\mathcal{A} \cdot \overline{E_1}$ is generated over $\mathcal{A}$ by
$Q_0$ and $Q_1$. -/
theorem steenrodLeftAugIdeal_e1_eq_span :
    steenrodLeftAugIdeal steenrodSubalgE1 =
      Submodule.span ModTwoSteenrodAlgebra {steenrodQ0, steenrodQ1} := by
  rw [steenrodSubalgE1_def]
  refine steenrodLeftAugIdeal_adjoin_eq_span fun s hs ↦ ?_
  rcases hs with rfl | rfl
  · exact steenrodQ0_mem_augmentationIdeal
  · exact steenrodQ1_mem_augmentationIdeal

/-- Left Hopf quotient $\mathcal{A}//B = \mathcal{A} / (\mathcal{A} \cdot \overline{B})$ as a
left $\mathcal{A}$-module. -/
abbrev SteenrodHopfQuotient (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) : Type :=
  ModTwoSteenrodAlgebra ⧸ steenrodLeftAugIdeal B

/-- Canonical $\mathcal{A}$-linear quotient map $\mathcal{A} \twoheadrightarrow \mathcal{A}//B$.
-/
def steenrodHopfQuotMap (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    ModTwoSteenrodAlgebra →ₗ[ModTwoSteenrodAlgebra] SteenrodHopfQuotient B :=
  (steenrodLeftAugIdeal B).mkQ

/-- Surjectivity of `steenrodHopfQuotMap B`. -/
theorem steenrodHopfQuotMap_surjective (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    Function.Surjective (steenrodHopfQuotMap B) :=
  Submodule.mkQ_surjective _

/-- Kernel of `steenrodHopfQuotMap B` is `steenrodLeftAugIdeal B`. -/
theorem ker_steenrodHopfQuotMap (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    LinearMap.ker (steenrodHopfQuotMap B) = steenrodLeftAugIdeal B := by
  rw [steenrodHopfQuotMap, Submodule.ker_mkQ]

/-- Vanishing criterion in $\mathcal{A}//B$: `steenrodHopfQuotMap B x = 0` iff
`x ∈ steenrodLeftAugIdeal B`. -/
@[simp, grind =] theorem steenrodHopfQuotMap_eq_zero_iff
    {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {x : ModTwoSteenrodAlgebra} :
    steenrodHopfQuotMap B x = 0 ↔ x ∈ steenrodLeftAugIdeal B := by
  rw [steenrodHopfQuotMap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Equality criterion in $\mathcal{A}//B$. -/
theorem steenrodHopfQuotMap_eq_iff
    {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {x y : ModTwoSteenrodAlgebra} :
    steenrodHopfQuotMap B x = steenrodHopfQuotMap B y ↔ x - y ∈ steenrodLeftAugIdeal B := by
  rw [← sub_eq_zero, ← map_sub, steenrodHopfQuotMap_eq_zero_iff]

/-- Any element $b \in \overline{B}$ vanishes in $\mathcal{A}//B$, and left multiplication
$\theta \cdot b$ vanishes in $\mathcal{A}//B$. -/
theorem steenrodHopfQuotMap_mul_eq_zero {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra}
    (θ : ModTwoSteenrodAlgebra) {b : ModTwoSteenrodAlgebra}
    (hbB : b ∈ B) (hbAug : b ∈ steenrodAugmentationIdeal) :
    steenrodHopfQuotMap B (θ * b) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.smul_mem _ θ (mem_steenrodLeftAugIdeal_of_mem hbB hbAug))

/-- Augmentation map $\mathcal{A}//B \to_{\mathbb{Z}/2} \mathbb{Z}/2$ descending from
`steenrodAugmentation`. -/
def steenrodHopfQuotAug (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    SteenrodHopfQuotient B →ₗ[ZMod 2] ZMod 2 :=
  (steenrodLeftAugIdeal B).restrictScalars (ZMod 2) |>.liftQ steenrodAugmentation.toLinearMap <| by
    intro x hx
    change steenrodAugmentation x = 0
    induction hx using Submodule.span_induction with
    | mem _ h => exact mem_steenrodAugmentationIdeal_iff _ |>.mp h.2
    | zero => exact map_zero _
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
    | smul a y _ hy =>
      change steenrodAugmentation (a * y) = 0
      rw [map_mul, hy, mul_zero]

/-- Evaluation of `steenrodHopfQuotAug B` on quotient elements. -/
@[simp, grind =] theorem steenrodHopfQuotAug_mk
    (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) (θ : ModTwoSteenrodAlgebra) :
    steenrodHopfQuotAug B (steenrodHopfQuotMap B θ) = steenrodAugmentation θ := by
  rw [steenrodHopfQuotAug, steenrodHopfQuotMap]
  rfl

/-- `steenrodHopfQuotAug B` sends `steenrodHopfQuotMap B 1` to `1`. -/
theorem steenrodHopfQuotAug_one
    (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    steenrodHopfQuotAug B (steenrodHopfQuotMap B 1) = 1 :=
  map_one steenrodAugmentation

/-- Every Hopf quotient `SteenrodHopfQuotient B` is nontrivial (`[1] ≠ 0`). -/
instance instNontrivialSteenrodHopfQuotient (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) :
    Nontrivial (SteenrodHopfQuotient B) :=
  ⟨⟨steenrodHopfQuotMap B 1, 0, fun h ↦
    one_ne_zero ((steenrodHopfQuotAug_one B).symm.trans
      (by rw [h, map_zero]))⟩⟩

/-- If `S ⊆ steenrodAugmentationIdeal` annihilates `u : M`, then every positive-degree element of
`Algebra.adjoin (ZMod 2) S` annihilates `u`. -/
theorem smul_eq_zero_of_mem_adjoin_aug {M : Type*} [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) ModTwoSteenrodAlgebra M]
    {S : Set ModTwoSteenrodAlgebra} (hS_aug : ∀ s ∈ S, s ∈ steenrodAugmentationIdeal)
    {u : M} (hS_ann : ∀ s ∈ S, s • u = 0) {b : ModTwoSteenrodAlgebra}
    (hb : b ∈ Algebra.adjoin (ZMod 2) S) (hbAug : b ∈ steenrodAugmentationIdeal) :
    b • u = 0 := by
  let T : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra :=
    { carrier := { x | x • u = steenrodAugmentation x • u }
      mul_mem' {x y} hx hy := by
        change (x * y) • u = steenrodAugmentation (x * y) • u
        rw [mul_smul, hy, smul_comm, hx, smul_smul, map_mul, mul_comm]
      one_mem' := by simp
      add_mem' {x y} hx hy := by
        change (x + y) • u = steenrodAugmentation (x + y) • u
        rw [add_smul, hx, hy, map_add, add_smul]
      zero_mem' := by simp
      algebraMap_mem' c := by
        change (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c) • u =
          steenrodAugmentation (algebraMap (ZMod 2) ModTwoSteenrodAlgebra c) • u
        rw [AlgHom.commutes, algebraMap_smul]; rfl }
  have hle : Algebra.adjoin (ZMod 2) S ≤ T := Algebra.adjoin_le fun s hs ↦ by
    change s • u = steenrodAugmentation s • u
    have h0 : steenrodAugmentation s = 0 := (mem_steenrodAugmentationIdeal_iff s).mp (hS_aug s hs)
    rw [hS_ann s hs, h0, zero_smul]
  have hbT : b • u = steenrodAugmentation b • u := hle hb
  have hb0 : steenrodAugmentation b = 0 := (mem_steenrodAugmentationIdeal_iff b).mp hbAug
  rw [hbT, hb0, zero_smul]

/-- If $\mathrm{Sq}^{2^k} \cdot u = 0$ for all $k \le n$, then $\overline{\mathcal{A}_n}$
annihilates `u`. -/
theorem smul_eq_zero_of_mem_steenrodSubalgAn {M : Type*} [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) ModTwoSteenrodAlgebra M]
    {n : ℕ} {u : M} (hu : ∀ k ≤ n, steenrodSqGen (2 ^ k) • u = 0)
    {b : ModTwoSteenrodAlgebra} (hb : b ∈ steenrodSubalgAn n)
    (hbAug : b ∈ steenrodAugmentationIdeal) : b • u = 0 := by
  rw [steenrodSubalgAn_def] at hb
  refine smul_eq_zero_of_mem_adjoin_aug ?_ ?_ hb hbAug
  · rintro _ ⟨k, rfl⟩
    exact steenrodSqGen_two_pow_mem_augmentationIdeal k.val
  · rintro _ ⟨k, rfl⟩
    exact hu k.val (Nat.lt_succ_iff.mp k.isLt)

/-- If $Q_0 \cdot u = 0$ and $Q_1 \cdot u = 0$, then $\overline{E_1}$ annihilates `u`. -/
theorem smul_eq_zero_of_mem_steenrodSubalgE1 {M : Type*} [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] [Module (ZMod 2) M]
    [IsScalarTower (ZMod 2) ModTwoSteenrodAlgebra M]
    {u : M} (hQ0 : steenrodQ0 • u = 0) (hQ1 : steenrodQ1 • u = 0)
    {b : ModTwoSteenrodAlgebra} (hb : b ∈ steenrodSubalgE1)
    (hbAug : b ∈ steenrodAugmentationIdeal) : b • u = 0 := by
  rw [steenrodSubalgE1_def] at hb
  refine smul_eq_zero_of_mem_adjoin_aug ?_ ?_ hb hbAug
  · intro s hs
    rcases hs with rfl | rfl
    · exact steenrodQ0_mem_augmentationIdeal
    · exact steenrodQ1_mem_augmentationIdeal
  · intro s hs
    rcases hs with rfl | rfl
    · exact hQ0
    · exact hQ1

/-- Universal property of $\mathcal{A}//B$: any $\overline{B}$-annihilated element `u : M` in a
left $\mathcal{A}$-module induces a left $\mathcal{A}$-linear map `SteenrodHopfQuotient B →ₗ[A] M`
sending `[1] ↦ u`. -/
def steenrodHopfQuotDescend {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra}
    {M : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] (u : M)
    (hu : ∀ b ∈ B, b ∈ steenrodAugmentationIdeal → b • u = 0) :
    SteenrodHopfQuotient B →ₗ[ModTwoSteenrodAlgebra] M :=
  (steenrodLeftAugIdeal B).liftQ (LinearMap.toSpanSingleton ModTwoSteenrodAlgebra M u) <| by
    intro x hx
    change x • u = 0
    induction hx using Submodule.span_induction with
    | mem y hy => exact hu y hy.1 hy.2
    | zero => exact zero_smul _ _
    | add _ _ _ _ h1 h2 => rw [add_smul, h1, h2, add_zero]
    | smul a y _ hy => rw [smul_eq_mul, mul_smul, hy, smul_zero]

/-- `steenrodHopfQuotDescend` sends `steenrodHopfQuotMap B θ` to `θ • u`. -/
@[simp, grind =] theorem steenrodHopfQuotDescend_mk
    {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {M : Type*} [AddCommGroup M]
    [Module ModTwoSteenrodAlgebra M] (u : M)
    (hu : ∀ b ∈ B, b ∈ steenrodAugmentationIdeal → b • u = 0) (θ : ModTwoSteenrodAlgebra) :
    steenrodHopfQuotDescend u hu (steenrodHopfQuotMap B θ) = θ • u := by
  rw [steenrodHopfQuotDescend, steenrodHopfQuotMap]
  simp

/-- The Cartan–Serre head-bounded submodule $T_b \subseteq \mathcal{A}$, spanned by all admissible
$\mathrm{Sq}^I$ with initial entry $i_1 \le b$ (including $1 = \mathrm{Sq}^{()}$). -/
def steenrodHeadLeSubmodule (b : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  Submodule.span (ZMod 2)
    { x | ∃ I : AdmissibleSqIndex, (∀ i ∈ I.val.head?, i ≤ b) ∧ steenrodWord I.val = x }

/-- Every admissible word with head $\le b$ lies in `steenrodHeadLeSubmodule b`. -/
theorem steenrodWord_mem_steenrodHeadLeSubmodule {b : ℕ} {I : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 I) (hhead : ∀ i ∈ I.head?, i ≤ b) :
    steenrodWord I ∈ steenrodHeadLeSubmodule b :=
  Submodule.subset_span ⟨⟨I, hI⟩, hhead, rfl⟩

/-- Characterization of `steenrodHeadLeSubmodule b` via Serre–Cartan coordinates. -/
theorem mem_steenrodHeadLeSubmodule_iff {b : ℕ} {θ : ModTwoSteenrodAlgebra} :
    θ ∈ steenrodHeadLeSubmodule b ↔
      ∀ I : AdmissibleSqIndex, serreCartanBasis.repr θ I ≠ 0 → ∀ i ∈ I.val.head?, i ≤ b :=
  mem_span_admissible_iff (fun I ↦ ∀ i ∈ I.val.head?, i ≤ b) θ

/-- Monotonicity $T_{b_1} \le T_{b_2}$ for $b_1 \le b_2$. -/
@[gcongr] theorem steenrodHeadLeSubmodule_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    steenrodHeadLeSubmodule b₁ ≤ steenrodHeadLeSubmodule b₂ :=
  Submodule.span_mono fun _ ⟨I, hI, hx⟩ ↦ ⟨I, fun i hi ↦ le_trans (hI i hi) hb, hx⟩

/-- Non-membership base case: $\mathrm{Sq}^3 \notin T_2$. -/
theorem steenrodWord_three_notMem_headLe_two :
    steenrodWord [3] ∉ steenrodHeadLeSubmodule 2 := by
  rw [mem_steenrodHeadLeSubmodule_iff]
  intro h
  have hAdm : IsAdmissibleMultiIndex 2 [3] :=
    (isAdmissibleMultiIndex_singleton_iff 2 3).mpr ⟨by omega, isAdmissibleMod_two 3⟩
  let I : AdmissibleSqIndex := ⟨[3], hAdm⟩
  have hcoeff : serreCartanBasis.repr (steenrodWord [3]) I ≠ 0 := by
    rw [← serreCartanBasis_apply I, serreCartanBasis.repr_self]
    simp
  have hle := h I hcoeff 3 rfl
  omega

/-- The excess-bounded submodule $E_r \subseteq \mathcal{A}$, spanned by all admissible
$\mathrm{Sq}^I$ with excess $e(I) \le r$. -/
def steenrodExcessLeSubmodule (r : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  Submodule.span (ZMod 2)
    { x | ∃ I : AdmissibleSqIndex, natExcess 2 I.val ≤ r ∧ steenrodWord I.val = x }

/-- Every admissible word with excess $\le r$ lies in `steenrodExcessLeSubmodule r`. -/
theorem steenrodWord_mem_steenrodExcessLeSubmodule {r : ℕ} {I : List ℕ}
    (hI : IsAdmissibleMultiIndex 2 I) (hex : natExcess 2 I ≤ r) :
    steenrodWord I ∈ steenrodExcessLeSubmodule r :=
  Submodule.subset_span ⟨⟨I, hI⟩, hex, rfl⟩

/-- Characterization of `steenrodExcessLeSubmodule r` via Serre–Cartan coordinates. -/
theorem mem_steenrodExcessLeSubmodule_iff {r : ℕ} {θ : ModTwoSteenrodAlgebra} :
    θ ∈ steenrodExcessLeSubmodule r ↔
      ∀ I : AdmissibleSqIndex, serreCartanBasis.repr θ I ≠ 0 → natExcess 2 I.val ≤ r :=
  mem_span_admissible_iff (fun I ↦ natExcess 2 I.val ≤ r) θ

/-- Monotonicity $E_{r_1} \le E_{r_2}$ for $r_1 \le r_2$. -/
@[gcongr] theorem steenrodExcessLeSubmodule_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    steenrodExcessLeSubmodule r₁ ≤ steenrodExcessLeSubmodule r₂ :=
  Submodule.span_mono fun _ ⟨I, hI, hx⟩ ↦ ⟨I, le_trans hI hr, hx⟩

private def addHomCast {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)] {m n : ℕ}
    (h : m = n) : A m →+ A n := by
  subst h; exact AddMonoidHom.id _

/-- Iterated Steenrod word evaluation in any graded Steenrod algebra `(A, SteenrodSquares A)`. -/
def sqWord {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)] [SteenrodSquares A] :
    (I : List ℕ) → ∀ n, A n →+ A (n + multiIndexDegree I)
  | [], _ => AddMonoidHom.id _
  | a :: I', n =>
      (addHomCast (show (n + multiIndexDegree I') + a = n + multiIndexDegree (a :: I')
        by rw [multiIndexDegree_cons]; omega)).comp
        ((SteenrodSquares.sq a (n + multiIndexDegree I')).comp (sqWord I' n))

private lemma of_addHomCast {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)] {m n : ℕ}
    (h : m = n) (x : A m) : DirectSum.of A n (addHomCast h x) = DirectSum.of A m x := by
  cases h; rfl

/-- Empty-word evaluation for `sqWord`. -/
theorem sqWord_nil {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)]
    [SteenrodSquares A] (n : ℕ) (x : A n) : sqWord [] n x = x := by
  rw [sqWord]; rfl

/-- Graded `DirectSum.of` cons recursion for `sqWord`. -/
theorem of_sqWord_cons {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)] [SteenrodSquares A]
    (a : ℕ) (I' : List ℕ) (n : ℕ) (x : A n) :
    DirectSum.of A (n + multiIndexDegree (a :: I')) (sqWord (a :: I') n x) =
      DirectSum.of A ((n + multiIndexDegree I') + a)
        (SteenrodSquares.sq a (n + multiIndexDegree I') (sqWord I' n x)) := by
  rw [sqWord, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  exact of_addHomCast _ _

/-- Unstability vanishing: in any `IsSteenrodAlgebra A`, a Steenrod word `I` with excess
`multiIndexExcess 2 I > r` annihilates every degree-`r` class `x : A r`. -/
theorem sqWord_eq_zero_of_excess_gt {A : ℕ → Type*} [∀ n, AddCommMonoid (A n)]
    [GradedMonoid.GMul A] [SteenrodSquares A] [IsSteenrodAlgebra A]
    {I : List ℕ} {r : ℕ} (hex : (r : ℤ) < multiIndexExcess 2 I) (x : A r) :
    sqWord I r x = 0 := by
  cases I with
  | nil => simp [multiIndexExcess_nil] at hex; omega
  | cons i₁ I' =>
    rw [multiIndexExcess_cons_of_one_le (by decide : 1 ≤ 2)] at hex
    have hgt : r + multiIndexDegree I' < i₁ := by omega
    rw [sqWord]
    simp only [AddMonoidHom.comp_apply]
    rw [IsSteenrodAlgebra.sq_of_gt (sqWord I' r x) hgt, map_zero]

end PaperLib.AlgebraicTopology
