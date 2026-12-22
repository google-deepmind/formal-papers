/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.InformationTheory.Hamming

/-!
# Unequal Error Protection Codes, Separation Vectors, and the UEP Griesmer Bound

This module develops unequal error protection (UEP) block and linear codes unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): coordinate subcodes
`PaperLib.CodingTheory.coordSubcode`, separation vectors `PaperLib.CodingTheory.sepVec`,
symbolwise bounded-distance decoding, direct-sum encoder concatenation
`PaperLib.CodingTheory.concatEncoder`, generator-matrix separation vectors
`PaperLib.CodingTheory.matrixSepVec`, greedy optimal generator matrices defining
`PaperLib.CodingTheory.codeSepVec`, residual-code induction for
`PaperLib.CodingTheory.uepGriesmerBound`, and sharpness on
`PaperLib.CodingTheory.binaryUEPFourTwoMatrix`.

## Main definitions

* `PaperLib.CodingTheory.coordSubcode`: subcode of codewords whose messages fix coordinate `j` to
  symbol `b`.
* `PaperLib.CodingTheory.sepVec`: coordinate separation vector of a block encoder.
* `PaperLib.CodingTheory.concatEncoder`: direct-sum concatenation of two block encoders.
* `PaperLib.CodingTheory.matrixSepVec`: separation vector of the linear encoder `a ↦ a ᵥ* G`.
* `PaperLib.CodingTheory.codeSepVec`: canonical antitone separation vector of a linear code.
* `PaperLib.CodingTheory.uepGriesmerBound`: generalized Griesmer length sum
  `∑ j, ⌈s j / q ^ j⌉`.
* `PaperLib.CodingTheory.binaryUEPFourTwoMatrix`: generator matrix of a `[4, 2]` binary UEP code
  attaining the UEP Griesmer bound with equality.

## Main results

* `PaperLib.CodingTheory.sepVec_eq_sInf_coordSubcode`,
  `PaperLib.CodingTheory.eq_at_of_two_mul_hammingDist_lt_sepVec`,
  `PaperLib.CodingTheory.eq_at_of_hammingDist_le_pred_sepVec_div_two`,
  `PaperLib.CodingTheory.hammingMinDist_range_eq_inf_sepVec`: subcode characterization,
  symbolwise bounded-distance decoding, and minimum-distance identity.
* `PaperLib.CodingTheory.sepVec_concatEncoder_inl`,
  `PaperLib.CodingTheory.sepVec_concatEncoder_inr`: separation-vector preservation under
  direct-sum encoder concatenation.
* `PaperLib.CodingTheory.matrixSepVec_eq_sInf_hammingNorm`,
  `PaperLib.CodingTheory.pos_matrixSepVec_of_linearIndependent`: Hamming-weight characterization and
  positivity for linearly independent rows.
* `PaperLib.CodingTheory.exists_optimal_isGeneratorMatrix`,
  `PaperLib.CodingTheory.antitone_codeSepVec`, `PaperLib.CodingTheory.le_codeSepVec_of_antitone`,
  `PaperLib.CodingTheory.exists_perm_matrixSepVec_le_codeSepVec`: Dunning–Robbins greedy optimal
  generator matrices and coordinatewise dominance of `codeSepVec`.
* `PaperLib.CodingTheory.uepGriesmerBound_const`,
  `PaperLib.CodingTheory.uepGriesmerBound_le_card`,
  `PaperLib.CodingTheory.uepGriesmerBound_comp_perm_le_card`,
  `PaperLib.CodingTheory.uepGriesmerBound_codeSepVec_le_card`,
  `PaperLib.CodingTheory.uepGriesmerBound_binaryUEPFourTwoMatrix`: UEP Griesmer bound and `[4, 2]`
  binary equality witness.

## References

* B. Masnick and J. Wolf, *On linear unequal error protection codes*, *IEEE Trans. Inform. Theory*
  13 (1967), 600–607, doi:10.1109/tit.1967.1054054.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* L. A. Dunning and W. E. Robbins, *Optimal encodings of linear block codes for unequal error
  protection*, *Information and Control* 37 (1978), 150–177.
* W. J. van Gils, *Linear Unequal Error Protection Codes from Shorter Codes*, Technische
  Universiteit Eindhoven, 1988.
* S. Lin and D. J. Costello, *Error Control Coding*, 2nd ed., Pearson Prentice Hall, 2004,
  ISBN 978-0-13-042672-7.
* S. Borade, B. Nakiboğlu, and L. Zheng, *Unequal Error Protection: An Information-Theoretic
  Perspective*, *IEEE Trans. Inform. Theory* 55 (2009), doi:10.1109/tit.2009.2032819.
* Henk D. L. Hollmann, Martin Puškin, Ago-Erik Riet, *PIR Codes, Unequal-Data-Demand Codes, and
  the Griesmer Bound*, arXiv:2407.18124 (2024) (source licensed under CC BY 4.0).

## Tags

coding theory, unequal error protection, separation vector, Griesmer bound
-/

public section

open TauCeti
open scoped Matrix

namespace PaperLib.CodingTheory

universe u

/-! ### General encoder separation vectors, subcodes, and concatenation -/

/-- Subcode of codewords produced by messages fixing coordinate `j : κ` to symbol `b : α`. -/
@[expose] def coordSubcode {κ ι α : Type*} (ε : (κ → α) → (ι → α)) (j : κ) (b : α) :
    Set (ι → α) :=
  {c | ∃ a, a j = b ∧ ε a = c}

/-- Unapplied unfolding of `coordSubcode`. -/
theorem coordSubcode_def {κ ι α : Type*} (ε : (κ → α) → (ι → α)) (j : κ) (b : α) :
    coordSubcode ε j b = {c | ∃ a, a j = b ∧ ε a = c} := rfl

/-- Membership in `coordSubcode ε j b` holds iff the message satisfies `a j = b`. -/
@[grind =]
theorem mem_coordSubcode_iff {κ ι α : Type*} {ε : (κ → α) → (ι → α)} {j : κ} {b : α}
    {c : ι → α} : c ∈ coordSubcode ε j b ↔ ∃ a, a j = b ∧ ε a = c := Iff.rfl

section EncoderSepVec

variable {κ ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Coordinate separation vector of a block encoder `ε : (κ → α) → (ι → α)`. -/
@[expose] noncomputable def sepVec (ε : (κ → α) → (ι → α)) (j : κ) : ℕ :=
  sInf {d | ∃ a a' : κ → α, a j ≠ a' j ∧ hammingDist (ε a) (ε a') = d}

/-- Definition of `sepVec` as an infimum of pairwise Hamming distances. -/
theorem sepVec_def (ε : (κ → α) → (ι → α)) (j : κ) :
    sepVec ε j = sInf {d | ∃ a a' : κ → α, a j ≠ a' j ∧ hammingDist (ε a) (ε a') = d} := rfl

/-- Messages differing at coordinate `j` have encoded Hamming distance at least `sepVec ε j`. -/
theorem sepVec_le_hammingDist {ε : (κ → α) → (ι → α)} {j : κ} {a a' : κ → α}
    (hne : a j ≠ a' j) : sepVec ε j ≤ hammingDist (ε a) (ε a') := Nat.sInf_le ⟨a, a', hne, rfl⟩

/-- Over a nontrivial alphabet, `sepVec ε j` is attained by messages differing at `j`. -/
theorem exists_hammingDist_eq_sepVec [Nontrivial α] (ε : (κ → α) → (ι → α)) (j : κ) :
    ∃ a a' : κ → α, a j ≠ a' j ∧ hammingDist (ε a) (ε a') = sepVec ε j := by
  obtain ⟨b, b', hbb'⟩ := exists_pair_ne α
  exact Nat.sInf_mem (s := {d | ∃ a a' : κ → α, a j ≠ a' j ∧ hammingDist (ε a) (ε a') = d})
    ⟨_, fun _ ↦ b, fun _ ↦ b', hbb', rfl⟩

/-- Over a nontrivial alphabet, `d ≤ sepVec ε j` iff `d ≤ hammingDist (ε a) (ε a')` whenever
`a j ≠ a' j`. -/
theorem le_sepVec_iff [Nontrivial α] {ε : (κ → α) → (ι → α)} {j : κ} {d : ℕ} :
    d ≤ sepVec ε j ↔ ∀ a a' : κ → α, a j ≠ a' j → d ≤ hammingDist (ε a) (ε a') := by
  refine ⟨fun hd _ _ hne ↦ hd.trans (sepVec_le_hammingDist hne), fun h ↦ ?_⟩
  obtain ⟨a, a', hne, hd⟩ := exists_hammingDist_eq_sepVec ε j
  exact hd ▸ h a a' hne

/-- Over a nontrivial alphabet, each coordinate separation is bounded by `Fintype.card ι`. -/
theorem sepVec_le_card [Nontrivial α] (ε : (κ → α) → (ι → α)) (j : κ) :
    sepVec ε j ≤ Fintype.card ι := by
  obtain ⟨_, _, -, hd⟩ := exists_hammingDist_eq_sepVec ε j
  exact hd ▸ hammingDist_le_card_fintype

/-- Reformulation of `sepVec ε j` via distinct symbol subcodes `coordSubcode ε j b`. -/
theorem sepVec_eq_sInf_coordSubcode (ε : (κ → α) → (ι → α)) (j : κ) :
    sepVec ε j = sInf {d | ∃ b b' : α, b ≠ b' ∧
      ∃ c ∈ coordSubcode ε j b, ∃ c' ∈ coordSubcode ε j b', hammingDist c c' = d} := by
  rw [sepVec_def]
  congr 1
  ext d
  exact ⟨fun ⟨a, a', hne, hd⟩ ↦ ⟨a j, a' j, hne, ε a, ⟨a, rfl, rfl⟩, ε a', ⟨a', rfl, rfl⟩, hd⟩,
    fun ⟨_, _, hbb', _, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, hd⟩ ↦ ⟨a, a', by rwa [ha, ha'], hd⟩⟩

/-- Symbolwise nearest-codeword decoding when `2 * hammingDist r (ε a) < sepVec ε j`. -/
theorem eq_at_of_two_mul_hammingDist_lt_sepVec {ε : (κ → α) → (ι → α)} {j : κ} {r : ι → α}
    {a a' : κ → α} (hlt : 2 * hammingDist r (ε a) < sepVec ε j)
    (hle : hammingDist r (ε a') ≤ hammingDist r (ε a)) : a' j = a j := by
  by_contra hne
  have := sepVec_le_hammingDist (ε := ε) hne
  have : hammingDist (ε a') (ε a) ≤ hammingDist r (ε a') + hammingDist r (ε a) := by
    rw [hammingDist_comm r (ε a')]
    exact hammingDist_triangle (ε a') r (ε a)
  omega

/-- Symbolwise bounded-distance error correction up to `(sepVec ε j - 1) / 2` channel errors. -/
theorem eq_at_of_hammingDist_le_pred_sepVec_div_two {ε : (κ → α) → (ι → α)} {j : κ} {r : ι → α}
    {a a' : κ → α} (hpos : 1 ≤ sepVec ε j) (ht : hammingDist r (ε a) ≤ (sepVec ε j - 1) / 2)
    (hle : hammingDist r (ε a') ≤ hammingDist r (ε a)) : a' j = a j :=
  eq_at_of_two_mul_hammingDist_lt_sepVec (by omega) hle

/-- For an injective encoder over a nontrivial alphabet, `(Set.range ε).hammingMinDist` never
exceeds `sepVec ε j`. -/
theorem hammingMinDist_range_le_sepVec [Nontrivial α] {ε : (κ → α) → (ι → α)}
    (hε : Function.Injective ε) (j : κ) : (Set.range ε).hammingMinDist ≤ sepVec ε j := by
  obtain ⟨a, a', hne, hd⟩ := exists_hammingDist_eq_sepVec ε j
  exact hd ▸ Set.hammingMinDist_le ⟨a, rfl⟩ ⟨a', rfl⟩ (hε.ne fun h ↦ hne (congrFun h j))

/-- For an injective encoder on a finite nonempty message index set over a nontrivial alphabet,
`(Set.range ε).hammingMinDist` equals the minimum entry of `sepVec ε`. -/
theorem hammingMinDist_range_eq_inf_sepVec [Fintype κ] [Nonempty κ] [Nontrivial α]
    {ε : (κ → α) → (ι → α)} (hε : Function.Injective ε) :
    (Set.range ε).hammingMinDist = Finset.univ.inf' Finset.univ_nonempty (sepVec ε) := by
  refine le_antisymm ((Finset.le_inf'_iff Finset.univ_nonempty (sepVec ε)).mpr fun j _ ↦
    hammingMinDist_range_le_sepVec hε j) ?_
  obtain ⟨b, b', hbb'⟩ := exists_pair_ne α
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hnt : (Set.range ε).Nontrivial :=
    ⟨ε fun _ ↦ b, ⟨_, rfl⟩, ε fun _ ↦ b', ⟨_, rfl⟩, hε.ne fun h ↦ hbb' (congrFun h j₀)⟩
  rw [Set.le_hammingMinDist_iff hnt]
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hne (congrArg ε h))
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (sepVec_le_hammingDist hj)

end EncoderSepVec

section ConcatEncoder

variable {κ₁ κ₂ ι₁ ι₂ α : Type*}

/-- Direct-sum concatenation of two block encoders `ε₁` and `ε₂` on `κ₁ ⊕ κ₂ → α`. -/
@[expose] def concatEncoder (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α)) :
    (κ₁ ⊕ κ₂ → α) → (ι₁ ⊕ ι₂ → α) :=
  fun a ↦ Sum.elim (ε₁ (a ∘ Sum.inl)) (ε₂ (a ∘ Sum.inr))

/-- Unapplied definition of `concatEncoder`. -/
theorem concatEncoder_def (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α)) :
    concatEncoder ε₁ ε₂ = fun a ↦ Sum.elim (ε₁ (a ∘ Sum.inl)) (ε₂ (a ∘ Sum.inr)) := rfl

/-- Evaluation of `concatEncoder` on a message `a`. -/
theorem concatEncoder_apply (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α))
    (a : κ₁ ⊕ κ₂ → α) :
    concatEncoder ε₁ ε₂ a = Sum.elim (ε₁ (a ∘ Sum.inl)) (ε₂ (a ∘ Sum.inr)) := rfl

/-- Evaluation of `concatEncoder` on a left coordinate `Sum.inl i₁`. -/
@[simp, grind =]
theorem concatEncoder_inl (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α))
    (a : κ₁ ⊕ κ₂ → α) (i₁ : ι₁) :
    concatEncoder ε₁ ε₂ a (Sum.inl i₁) = ε₁ (a ∘ Sum.inl) i₁ := rfl

/-- Evaluation of `concatEncoder` on a right coordinate `Sum.inr i₂`. -/
@[simp, grind =]
theorem concatEncoder_inr (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α))
    (a : κ₁ ⊕ κ₂ → α) (i₂ : ι₂) :
    concatEncoder ε₁ ε₂ a (Sum.inr i₂) = ε₂ (a ∘ Sum.inr) i₂ := rfl

/-- Concatenation of two injective encoders is injective. -/
theorem injective_concatEncoder {ε₁ : (κ₁ → α) → (ι₁ → α)} {ε₂ : (κ₂ → α) → (ι₂ → α)}
    (h₁ : Function.Injective ε₁) (h₂ : Function.Injective ε₂) :
    Function.Injective (concatEncoder ε₁ ε₂) := fun a a' h ↦ by
  have hinl := h₁ (funext fun i₁ ↦ by simpa using congrFun h (Sum.inl i₁))
  have hinr := h₂ (funext fun i₂ ↦ by simpa using congrFun h (Sum.inr i₂))
  ext x
  cases x with
  | inl j₁ => exact congrFun hinl j₁
  | inr j₂ => exact congrFun hinr j₂

/-- Concatenating encoders preserves the separation vector on the first message block. -/
@[simp]
theorem sepVec_concatEncoder_inl [Fintype ι₁] [Fintype ι₂] [DecidableEq α]
    (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α)) (j₁ : κ₁) :
    sepVec (concatEncoder ε₁ ε₂) (Sum.inl j₁) = sepVec ε₁ j₁ := by
  rcases subsingleton_or_nontrivial α with hsub | hnt
  · rw [sepVec_def, sepVec_def]
    congr 1
    ext d
    exact ⟨fun ⟨_, _, hne, _⟩ ↦ False.elim (hne (Subsingleton.elim _ _)),
      fun ⟨_, _, hne, _⟩ ↦ False.elim (hne (Subsingleton.elim _ _))⟩
  · refine le_antisymm ?_ ?_
    · obtain ⟨a₁, a₁', hne, hd⟩ := exists_hammingDist_eq_sepVec ε₁ j₁
      obtain ⟨b₀⟩ := (inferInstance : Nonempty α)
      have hdist : hammingDist (concatEncoder ε₁ ε₂ (Sum.elim a₁ fun _ ↦ b₀))
          (concatEncoder ε₁ ε₂ (Sum.elim a₁' fun _ ↦ b₀)) = sepVec ε₁ j₁ := by
        rw [concatEncoder_apply, concatEncoder_apply, Sum.elim_comp_inl, Sum.elim_comp_inl,
          Sum.elim_comp_inr, Sum.elim_comp_inr, hammingDist_sumElim, hammingDist_self,
          add_zero, hd]
      exact hdist ▸ sepVec_le_hammingDist
        (a := Sum.elim a₁ fun _ ↦ b₀) (a' := Sum.elim a₁' fun _ ↦ b₀) hne
    · rw [le_sepVec_iff]
      intro a a' hne
      rw [concatEncoder_apply, concatEncoder_apply, hammingDist_sumElim]
      exact (sepVec_le_hammingDist (ε := ε₁) (a := a ∘ Sum.inl) (a' := a' ∘ Sum.inl) hne).trans
        (Nat.le_add_right _ _)

/-- Concatenating encoders preserves the separation vector on the second message block. -/
@[simp]
theorem sepVec_concatEncoder_inr [Fintype ι₁] [Fintype ι₂] [DecidableEq α]
    (ε₁ : (κ₁ → α) → (ι₁ → α)) (ε₂ : (κ₂ → α) → (ι₂ → α)) (j₂ : κ₂) :
    sepVec (concatEncoder ε₁ ε₂) (Sum.inr j₂) = sepVec ε₂ j₂ := by
  rw [← sepVec_concatEncoder_inl ε₂ ε₁ j₂, sepVec_def, sepVec_def]
  congr 1
  ext d
  have hswap : ∀ a : κ₁ ⊕ κ₂ → α, concatEncoder ε₁ ε₂ a =
      concatEncoder ε₂ ε₁ (a ∘ Equiv.sumComm κ₂ κ₁) ∘ Equiv.sumComm ι₁ ι₂ :=
    fun _ ↦ by ext x; cases x <;> rfl
  exact ⟨fun ⟨a, a', hne, hd⟩ ↦ ⟨a ∘ Equiv.sumComm κ₂ κ₁, a' ∘ Equiv.sumComm κ₂ κ₁, hne,
      by rwa [hswap, hswap, Equiv.hammingDist_comp] at hd⟩,
    fun ⟨b, b', hne, hd⟩ ↦ ⟨b ∘ Equiv.sumComm κ₁ κ₂, b' ∘ Equiv.sumComm κ₁ κ₂, hne,
      by rw [hswap, hswap, Equiv.hammingDist_comp]; simpa [Function.comp_def] using hd⟩⟩

end ConcatEncoder

/-! ### Linear generator-matrix separation vectors -/

/-- Separation vector of the linear block encoder `a ↦ a ᵥ* G` defined by a matrix `G`. -/
@[expose] noncomputable def matrixSepVec {κ ι F : Type*} [Semiring F] [Fintype κ] [Fintype ι]
    [DecidableEq F] (G : Matrix κ ι F) : κ → ℕ := sepVec (fun a : κ → F ↦ a ᵥ* G)

/-- Unapplied unfolding of `matrixSepVec`. -/
theorem matrixSepVec_def {κ ι F : Type*} [Semiring F] [Fintype κ] [Fintype ι] [DecidableEq F]
    (G : Matrix κ ι F) : matrixSepVec G = sepVec (fun a : κ → F ↦ a ᵥ* G) := rfl

/-- Evaluation of `matrixSepVec G` at row index `j` reduces to `sepVec (· ᵥ* G) j`. -/
@[grind =]
theorem matrixSepVec_apply {κ ι F : Type*} [Semiring F] [Fintype κ] [Fintype ι] [DecidableEq F]
    (G : Matrix κ ι F) (j : κ) : matrixSepVec G j = sepVec (fun a : κ → F ↦ a ᵥ* G) j := rfl

/-- Reindexing the rows of `G` by `σ : κ' ≃ κ` composes `matrixSepVec G` with `σ`. -/
theorem matrixSepVec_submatrix_row_equiv {κ κ' ι F : Type*} [Semiring F] [Fintype κ]
    [Fintype κ'] [Fintype ι] [DecidableEq F] (G : Matrix κ ι F) (σ : κ' ≃ κ) (j : κ') :
    matrixSepVec (G.submatrix σ id) j = matrixSepVec G (σ j) := by
  have hvec : ∀ a' : κ' → F, a' ᵥ* G.submatrix σ id = (a' ∘ σ.symm) ᵥ* G := fun a' ↦ by
    ext i
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact (Finset.sum_congr rfl fun _ _ ↦ by simp).trans
      (σ.sum_comp (fun r ↦ a' (σ.symm r) * G r i))
  rw [matrixSepVec_apply, matrixSepVec_apply, sepVec_def, sepVec_def]
  congr 1
  ext d
  exact ⟨fun ⟨a', b', hne, hd⟩ ↦ ⟨a' ∘ σ.symm, b' ∘ σ.symm, by simpa using hne,
      by rwa [← hvec, ← hvec]⟩,
    fun ⟨a, b, hne, hd⟩ ↦
      ⟨a ∘ σ, b ∘ σ, hne, by rw [hvec, hvec]; simpa [Function.comp_def] using hd⟩⟩

/-- Every `k`-row matrix `G` admits a row permutation sorting `matrixSepVec G` antitonically. -/
theorem exists_perm_antitone_matrixSepVec {ι F : Type*} [Semiring F] [Fintype ι] [DecidableEq F]
    {k : ℕ} (G : Matrix (Fin k) ι F) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (matrixSepVec G ∘ σ) :=
  ⟨Tuple.sortDesc (matrixSepVec G), Tuple.antitone_sortDesc (matrixSepVec G)⟩

section RingMatrix

variable {κ ι F : Type*} [Ring F] [Fintype κ] [Fintype ι] [DecidableEq F]

/-- Over a ring, `matrixSepVec G j` is the minimum weight of `h ᵥ* G` with `h j ≠ 0`. -/
theorem matrixSepVec_eq_sInf_hammingNorm (G : Matrix κ ι F) (j : κ) :
    matrixSepVec G j = sInf {w | ∃ h : κ → F, h j ≠ 0 ∧ hammingNorm (h ᵥ* G) = w} := by
  rw [matrixSepVec_apply, sepVec_def]; congr 1; ext w
  exact ⟨fun ⟨a, a', hne, hw⟩ ↦ ⟨a - a', sub_ne_zero.mpr hne,
      by rwa [Matrix.sub_vecMul, ← hammingDist_eq_hammingNorm_sub]⟩,
    fun ⟨h, hne, hw⟩ ↦ ⟨h, 0, by simpa using hne,
      by rwa [Matrix.zero_vecMul, hammingDist_zero_right]⟩⟩

/-- Whenever `h j ≠ 0`, `matrixSepVec G j ≤ hammingNorm (h ᵥ* G)`. -/
theorem matrixSepVec_le_hammingNorm {G : Matrix κ ι F} {j : κ} {h : κ → F} (hh : h j ≠ 0) :
    matrixSepVec G j ≤ hammingNorm (h ᵥ* G) := by
  rw [matrixSepVec_eq_sInf_hammingNorm]; exact Nat.sInf_le ⟨h, hh, rfl⟩

/-- Over a nontrivial ring, `matrixSepVec G j` is attained by `hammingNorm (h ᵥ* G)` with
`h j ≠ 0`. -/
theorem exists_hammingNorm_eq_matrixSepVec [Nontrivial F] (G : Matrix κ ι F) (j : κ) :
    ∃ h : κ → F, h j ≠ 0 ∧ hammingNorm (h ᵥ* G) = matrixSepVec G j := by
  rw [matrixSepVec_eq_sInf_hammingNorm]
  exact Nat.sInf_mem (s := {w | ∃ h : κ → F, h j ≠ 0 ∧ hammingNorm (h ᵥ* G) = w})
    ⟨_, fun _ ↦ 1, one_ne_zero, rfl⟩

/-- Over a nontrivial ring, `d ≤ matrixSepVec G j` iff `d ≤ hammingNorm (h ᵥ* G)` whenever
`h j ≠ 0`. -/
theorem le_matrixSepVec_iff [Nontrivial F] {G : Matrix κ ι F} {j : κ} {d : ℕ} :
    d ≤ matrixSepVec G j ↔ ∀ h : κ → F, h j ≠ 0 → d ≤ hammingNorm (h ᵥ* G) := by
  refine ⟨fun hd _ hh ↦ hd.trans (matrixSepVec_le_hammingNorm hh), fun hall ↦ ?_⟩
  obtain ⟨h, hh, hw⟩ := exists_hammingNorm_eq_matrixSepVec G j; exact hw ▸ hall h hh

/-- Linearly independent rows over a nontrivial ring satisfy `1 ≤ matrixSepVec G j`. -/
theorem pos_matrixSepVec_of_linearIndependent [Nontrivial F] {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) (j : κ) : 1 ≤ matrixSepVec G j := by
  rw [le_matrixSepVec_iff]; intro h hh
  refine Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun h0 ↦ hh <|
    Fintype.linearIndependent_iff.mp hli h
      (by ext i; simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun h0 i) j)

end RingMatrix

/-! ### Dunning–Robbins greedy optimal generator matrices and canonical `codeSepVec` -/

section OptimalGeneratorMatrix

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

private noncomputable def greedyChoice (C : LinearCode F ι) (X : Set (ι → F)) : ι → F := by
  classical
  let S : Set (ι → F) := (C : Set (ι → F)) \ (Submodule.span F X : Set (ι → F))
  exact if hS : S.Nonempty then (Nat.sInf_mem (s := hammingNorm '' S) (hS.image hammingNorm)).choose
    else 0

private noncomputable def greedyPrefixSet (C : LinearCode F ι) : ℕ → Set (ι → F)
  | 0 => ∅
  | m + 1 => insert (greedyChoice C (greedyPrefixSet C m)) (greedyPrefixSet C m)

private noncomputable def greedyMinWeightSeq (C : LinearCode F ι) (m : ℕ) : ι → F :=
  greedyChoice C (greedyPrefixSet C m)

private noncomputable def greedyPrefixSpan (C : LinearCode F ι) (m : ℕ) : Submodule F (ι → F) :=
  Submodule.span F (greedyPrefixSet C m)

private theorem greedyPrefixSet_eq_range (C : LinearCode F ι) :
    ∀ m : ℕ, greedyPrefixSet C m = Set.range (fun i : Fin m ↦ greedyMinWeightSeq C i)
  | 0 => by simp [greedyPrefixSet]
  | m + 1 => by
    rw [show greedyPrefixSet C (m + 1) = insert (greedyMinWeightSeq C m) (greedyPrefixSet C m)
      from rfl, greedyPrefixSet_eq_range C m]
    ext x
    constructor
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last m, by simp⟩
      · exact ⟨j.castSucc, by simp⟩
    · rintro ⟨i, rfl⟩
      exact Fin.lastCases (Or.inl (by simp)) (fun j ↦ Or.inr ⟨j, by simp⟩) i

private theorem greedyMinWeightSeq_step {C : LinearCode F ι} {m : ℕ}
    (hm : m < Module.finrank F C) (hle : greedyPrefixSpan C m ≤ C)
    (hli : LinearIndependent F (fun i : Fin m ↦ greedyMinWeightSeq C i)) :
    greedyMinWeightSeq C m ∈ C ∧ greedyMinWeightSeq C m ∉ greedyPrefixSpan C m ∧
      ∀ x ∈ C, x ∉ greedyPrefixSpan C m →
        hammingNorm (greedyMinWeightSeq C m) ≤ hammingNorm x := by
  have hfr : Module.finrank F (greedyPrefixSpan C m) = m := by
    rw [greedyPrefixSpan, greedyPrefixSet_eq_range, finrank_span_eq_card hli, Fintype.card_fin]
  let S : Set (ι → F) := (C : Set (ι → F)) \ (Submodule.span F (greedyPrefixSet C m) : Set _)
  have hS : S.Nonempty := by
    by_contra hnot
    have heq : greedyPrefixSpan C m = C :=
      le_antisymm hle fun x hx ↦ by_contra fun hxU ↦ hnot ⟨x, hx, hxU⟩
    rw [heq] at hfr
    omega
  have hunf : greedyMinWeightSeq C m =
      (Nat.sInf_mem (s := hammingNorm '' S) (hS.image hammingNorm)).choose := by
    simp [greedyMinWeightSeq, greedyChoice, S, hS]
  rcases hunf ▸ (Nat.sInf_mem (s := hammingNorm '' S) (hS.image hammingNorm)).choose_spec with
    ⟨⟨hmC, hmU⟩, hmin⟩
  exact ⟨hmC, hmU, fun x hxC hxU ↦ hmin ▸ Nat.sInf_le ⟨x, ⟨hxC, hxU⟩, rfl⟩⟩

private theorem greedyPrefix_le_and_linearIndependent (C : LinearCode F ι) :
    ∀ m ≤ Module.finrank F C, greedyPrefixSpan C m ≤ C ∧
      LinearIndependent F (fun i : Fin m ↦ greedyMinWeightSeq C i) := by
  intro m hm
  induction m with
  | zero => exact ⟨by simp [greedyPrefixSpan, greedyPrefixSet], linearIndependent_empty_type⟩
  | succ m ih =>
    obtain ⟨hle, hli⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨hmC, hmU, -⟩ := greedyMinWeightSeq_step hm hle hli
    refine ⟨?_, ?_⟩
    · rw [greedyPrefixSpan, greedyPrefixSet, Submodule.span_insert]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hmC) hle
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hlast : g (Fin.last m) = 0 := by
        by_contra hne
        apply hmU
        rw [greedyPrefixSpan, greedyPrefixSet_eq_range]
        have hmem : ∑ i : Fin m, g i.castSucc • greedyMinWeightSeq C i ∈
            Submodule.span F (Set.range fun i : Fin m ↦ greedyMinWeightSeq C i) :=
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hin := Submodule.smul_mem _ (g (Fin.last m))⁻¹
          (eq_neg_of_add_eq_zero_right hg ▸ Submodule.neg_mem _ hmem)
        rw [inv_smul_smul₀ hne, Fin.val_last] at hin
        exact hin
      simp only [hlast, zero_smul, add_zero] at hg
      exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hli (fun i ↦ g i.castSucc) hg)

private theorem greedyMinWeightSeq_props (C : LinearCode F ι) {m : ℕ}
    (hm : m < Module.finrank F C) :
    greedyMinWeightSeq C m ∈ C ∧ greedyMinWeightSeq C m ∉ greedyPrefixSpan C m ∧
      ∀ x ∈ C, x ∉ greedyPrefixSpan C m →
        hammingNorm (greedyMinWeightSeq C m) ≤ hammingNorm x := by
  obtain ⟨hle, hli⟩ := greedyPrefix_le_and_linearIndependent C m (Nat.le_of_lt hm)
  exact greedyMinWeightSeq_step hm hle hli

private theorem greedyMinWeightSeq_mono (C : LinearCode F ι) {r₁ r₂ : ℕ}
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < Module.finrank F C) :
    hammingNorm (greedyMinWeightSeq C r₁) ≤ hammingNorm (greedyMinWeightSeq C r₂) := by
  have hsub : greedyPrefixSpan C r₁ ≤ greedyPrefixSpan C r₂ := by
    rw [greedyPrefixSpan, greedyPrefixSpan, greedyPrefixSet_eq_range, greedyPrefixSet_eq_range]
    exact Submodule.span_mono fun _ ⟨i, hx⟩ ↦ ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hr₁₂⟩, hx⟩
  obtain ⟨hC₂, hnotU₂, -⟩ := greedyMinWeightSeq_props C hr₂
  exact (greedyMinWeightSeq_props C (Nat.lt_of_le_of_lt hr₁₂ hr₂)).2.2 _ hC₂
    fun hmem ↦ hnotU₂ (hsub hmem)

private theorem greedyMinWeightSeq_span_eq (C : LinearCode F ι) {k : ℕ}
    (hk : Module.finrank F C = k) :
    let v : Fin k → ι → F := fun r ↦ greedyMinWeightSeq C r
    Submodule.span F (Set.range v) = C ∧ LinearIndependent F v := by
  intro v
  obtain ⟨hle, hli_v⟩ := greedyPrefix_le_and_linearIndependent C k (by omega)
  refine ⟨?_, hli_v⟩
  have hle' : Submodule.span F (Set.range v) ≤ C := by
    rwa [greedyPrefixSpan, greedyPrefixSet_eq_range] at hle
  have hfr : Module.finrank F (Submodule.span F (Set.range v)) = Module.finrank F C := by
    rw [hk, finrank_span_eq_card hli_v, Fintype.card_fin]
  have htop : LinearMap.range (Submodule.inclusion hle') = ⊤ := Submodule.eq_top_of_finrank_eq
    ((LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hle')).trans hfr)
  refine le_antisymm hle' fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (htop ▸ Submodule.mem_top (x := (⟨x, hx⟩ : C)))
  have hval : (y : ι → F) = x := congrArg Subtype.val hy
  exact hval ▸ y.property

private theorem matrixSepVec_rev_greedyMinWeightSeq (C : LinearCode F ι) {k : ℕ}
    (hk : Module.finrank F C = k) :
    let v : Fin k → ι → F := fun r ↦ greedyMinWeightSeq C r
    let G₀ : Matrix (Fin k) ι F := Matrix.of fun j : Fin k ↦ v j.rev
    C.IsGeneratorMatrix G₀ ∧ LinearIndependent F G₀.row ∧
      ∀ j : Fin k, matrixSepVec G₀ j = hammingNorm (v j.rev) := by
  intro v G₀
  obtain ⟨hspan, hli_v⟩ := greedyMinWeightSeq_span_eq C hk
  have hli_G₀ : LinearIndependent F G₀.row := hli_v.comp Fin.revPerm Fin.revPerm.injective
  have hgen_G₀ : C.IsGeneratorMatrix G₀ := by
    rw [LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    exact (show Set.range G₀.row = Set.range v by
      ext x; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.rev, hj⟩, fun ⟨r, hr⟩ ↦ ⟨r.rev, by simpa [G₀] using hr⟩⟩) ▸
      hspan
  refine ⟨hgen_G₀, hli_G₀, fun j ↦ le_antisymm ?_ ?_⟩
  · exact (show (Pi.single j (1 : F) : Fin k → F) ᵥ* G₀ = v j.rev by
      ext i; simp [Matrix.vecMul, dotProduct, G₀, Pi.single_apply]) ▸
      matrixSepVec_le_hammingNorm (h := Pi.single j (1 : F)) (by simp)
  · rw [le_matrixSepVec_iff]
    intro h hh
    have hmemC : h ᵥ* G₀ ∈ C := (LinearCode.isGeneratorMatrix_def C G₀).mp hgen_G₀ ▸
      Matrix.mem_generatedBy_iff.mpr ⟨h, rfl⟩
    refine (greedyMinWeightSeq_props C (by omega)).2.2 _ hmemC fun hin ↦ ?_
    classical
    rw [greedyPrefixSpan, greedyPrefixSet_eq_range,
      Submodule.mem_span_range_iff_exists_fun] at hin
    obtain ⟨c, hc⟩ := hin
    let e : Fin (j.rev : ℕ) → Fin k := fun i ↦ ⟨i.val, by omega⟩
    let c' : Fin k → F := fun r ↦ ∑ i : Fin (j.rev : ℕ), if e i = r then c i else 0
    have hc' : ∑ r : Fin k, c' r • v r = ∑ i : Fin (j.rev : ℕ), c i • v (e i) := by
      simp_rw [c', Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ite_smul]
    have hlhs : h ᵥ* G₀ = ∑ r : Fin k, h r.rev • v r := by
      rw [show h ᵥ* G₀ = ∑ i : Fin k, h i • v i.rev by
        ext col; simp [Matrix.vecMul, dotProduct, G₀]]
      exact (Finset.sum_congr rfl fun _ _ ↦ by simp).trans
        (Equiv.sum_comp Fin.revPerm (fun r ↦ h r.rev • v r))
    have heq_sum : ∑ r : Fin k, (h r.rev - c' r) • v r = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hlhs, hc']
      exact sub_eq_zero.mpr hc.symm
    have hcoeff := Fintype.linearIndependent_iff.mp hli_v _ heq_sum j.rev
    have hc'0 : c' j.rev = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦
      absurd (by simpa [e] using congrArg Fin.val heq : (i : ℕ) = (j.rev : ℕ)) (ne_of_lt i.isLt)
    simp only [Fin.rev_rev, hc'0, sub_zero] at hcoeff
    exact hh hcoeff

/-- Every linear code `C` of dimension `k` over a field admits a full-row-rank generator matrix
`G₀` whose separation vector is antitone and dominates `matrixSepVec G` coordinatewise for every
full-row-rank generator matrix `G` of `C` with antitone separation vector. -/
theorem exists_optimal_isGeneratorMatrix (C : LinearCode F ι) {k : ℕ}
    (hk : Module.finrank F C = k) :
    ∃ G₀ : Matrix (Fin k) ι F,
      C.IsGeneratorMatrix G₀ ∧ LinearIndependent F G₀.row ∧ Antitone (matrixSepVec G₀) ∧
      ∀ G : Matrix (Fin k) ι F, C.IsGeneratorMatrix G → LinearIndependent F G.row →
        Antitone (matrixSepVec G) → ∀ j : Fin k, matrixSepVec G j ≤ matrixSepVec G₀ j := by
  let v : Fin k → ι → F := fun r ↦ greedyMinWeightSeq C r
  let G₀ : Matrix (Fin k) ι F := Matrix.of fun j : Fin k ↦ v j.rev
  -- Step 1: Build the reversed-greedy generator matrix `G₀` and verify its separation vector.
  obtain ⟨-, hli_v⟩ := greedyMinWeightSeq_span_eq C hk
  obtain ⟨hgen_G₀, hli_G₀, hsep_G₀⟩ := matrixSepVec_rev_greedyMinWeightSeq C hk
  have hant_G₀ : Antitone (matrixSepVec G₀) := fun j₁ j₂ hj ↦ by
    rw [hsep_G₀ j₁, hsep_G₀ j₂]
    exact greedyMinWeightSeq_mono C (Fin.rev_le_rev.mpr hj) (by omega)
  refine ⟨G₀, hgen_G₀, hli_G₀, hant_G₀, fun G hG hli hant j ↦ ?_⟩
  -- Step 2: Suppose `matrixSepVec G₀ j < matrixSepVec G j` and encode `v 0, …, v (k-1-j)` via `G`.
  rw [hsep_G₀ j]
  by_contra! hlt
  let m : Fin k := j.rev
  change hammingNorm (v m) < matrixSepVec G j at hlt
  have hv_mem : ∀ r : Fin k, v r ∈ C := fun r ↦ (greedyMinWeightSeq_props C (by omega)).1
  let a : Fin k → Fin k → F := fun r ↦ (hG.encodingEquiv hli).symm ⟨v r, hv_mem r⟩
  have ha_mul : ∀ r : Fin k, a r ᵥ* G = v r := fun r ↦
    hG.vecMul_encodingEquiv_symm_apply hli ⟨v r, hv_mem r⟩
  -- Step 3: All messages `a r` (`r ≤ m`) vanish on coordinates `i ≤ j`.
  have ha_zero : ∀ r ≤ m, ∀ i ≤ j, a r i = 0 := fun r hr i hi ↦ by
    by_contra hne
    have := hant hi
    have : matrixSepVec G i ≤ hammingNorm (v r) := ha_mul r ▸ matrixSepVec_le_hammingNorm hne
    have : hammingNorm (v r) ≤ hammingNorm (v m) := greedyMinWeightSeq_mono C hr (by omega)
    omega
  -- Step 4: The remaining `k - 1 - j = m` coordinates cannot hold `m + 1` independent vectors.
  have hli_f : LinearIndependent F (fun (r : {r : Fin k // r ≤ m}) (i : {i : Fin k // j < i}) ↦
      a r.val i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let w : Fin k → F := ∑ r : {r : Fin k // r ≤ m}, c r • a r.val
    have hw0 : w = 0 := by
      ext i
      by_cases hij : i ≤ j
      · simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        exact Finset.sum_eq_zero fun r _ ↦ by rw [ha_zero r.val r.property i hij, mul_zero]
      · simpa [w, Finset.sum_apply] using congrFun hc ⟨i, lt_of_not_ge hij⟩
    have hvw : ∑ r : {r : Fin k // r ≤ m}, c r • v r.val = 0 := by
      have hmul : G.vecMulLinear w = 0 := by rw [hw0, map_zero]
      simpa [w, map_sum, ha_mul] using hmul
    exact Fintype.linearIndependent_iff.mp (hli_v.comp Subtype.val Subtype.val_injective) c hvw
  have : Fintype.card {r : Fin k // r ≤ m} ≤ Fintype.card {i : Fin k // j < i} := by
    simpa [Module.finrank_pi] using hli_f.fintype_card_le_finrank
  have : Fintype.card {r : Fin k // r ≤ m} = (m : ℕ) + 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun r : Fin k ↦ r ≤ m) = Finset.Iic m
      by ext; simp, Fin.card_Iic]
  have : Fintype.card {i : Fin k // j < i} = k - 1 - (j : ℕ) := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun i : Fin k ↦ j < i) = Finset.Ioi j
      by ext; simp, Fin.card_Ioi]
  have : (m : ℕ) = k - ((j : ℕ) + 1) := Fin.val_rev j
  omega

/-- Canonical antitone separation vector of a linear code `C` over a field. -/
@[expose] noncomputable def codeSepVec (C : LinearCode F ι) : Fin (Module.finrank F C) → ℕ :=
  matrixSepVec (exists_optimal_isGeneratorMatrix C rfl).choose

/-- Unapplied definition of `codeSepVec`. -/
theorem codeSepVec_def (C : LinearCode F ι) :
    codeSepVec C = matrixSepVec (exists_optimal_isGeneratorMatrix C rfl).choose := rfl

/-- The canonical separation vector `codeSepVec C` of any linear code is antitone. -/
theorem antitone_codeSepVec (C : LinearCode F ι) : Antitone (codeSepVec C) :=
  (exists_optimal_isGeneratorMatrix C rfl).choose_spec.2.2.1

/-- Every linear code `C` admits a full-row-rank generator matrix realizing `codeSepVec C`. -/
theorem exists_isGeneratorMatrix_matrixSepVec_eq_codeSepVec (C : LinearCode F ι) :
    ∃ G : Matrix (Fin (Module.finrank F C)) ι F,
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ matrixSepVec G = codeSepVec C := by
  have h := (exists_optimal_isGeneratorMatrix C rfl).choose_spec
  exact ⟨_, h.1, h.2.1, rfl⟩

/-- Every coordinate of `codeSepVec C` is at least `1`. -/
theorem pos_codeSepVec (C : LinearCode F ι) (j : Fin (Module.finrank F C)) :
    1 ≤ codeSepVec C j := by
  obtain ⟨G, -, hli, hsep⟩ := exists_isGeneratorMatrix_matrixSepVec_eq_codeSepVec C
  exact hsep ▸ pos_matrixSepVec_of_linearIndependent hli j

/-- Any full-row-rank generator matrix `G` of `C` with antitone `matrixSepVec G` satisfies
`matrixSepVec G j ≤ codeSepVec C j` at every coordinate `j`. -/
theorem le_codeSepVec_of_antitone {C : LinearCode F ι}
    {G : Matrix (Fin (Module.finrank F C)) ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hant : Antitone (matrixSepVec G))
    (j : Fin (Module.finrank F C)) : matrixSepVec G j ≤ codeSepVec C j :=
  (exists_optimal_isGeneratorMatrix C rfl).choose_spec.2.2.2 G hG hli hant j

/-- For every full-row-rank generator matrix `G` of `C`, sorting `matrixSepVec G` into antitone
order via a permutation `σ` is bounded coordinatewise by `codeSepVec C`. -/
theorem exists_perm_matrixSepVec_le_codeSepVec {C : LinearCode F ι} {k : ℕ}
    (hk : Module.finrank F C = k) {G : Matrix (Fin k) ι F} (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) :
    ∃ σ : Equiv.Perm (Fin k), Antitone (matrixSepVec G ∘ σ) ∧
      ∀ j : Fin k, matrixSepVec G (σ j) ≤ codeSepVec C (Fin.cast hk.symm j) := by
  subst hk
  obtain ⟨σ, hant⟩ := exists_perm_antitone_matrixSepVec G
  refine ⟨σ, hant, fun j ↦ ?_⟩
  let G' : Matrix (Fin (Module.finrank F C)) ι F := G.submatrix σ id
  have hgen_eq : G'.generatedBy = G.generatedBy := by
    rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
    congr 1
    ext x
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩,
      fun ⟨r, hr⟩ ↦ ⟨σ.symm r, by ext col; simpa [G'] using congrFun hr col⟩⟩
  have hG' : C.IsGeneratorMatrix G' := (LinearCode.isGeneratorMatrix_def C G').mpr
    (hgen_eq.trans ((LinearCode.isGeneratorMatrix_def C G).mp hG))
  have hant' : Antitone (matrixSepVec G') := fun j₁ j₂ hj ↦ by
    rw [matrixSepVec_submatrix_row_equiv, matrixSepVec_submatrix_row_equiv]
    exact hant hj
  rw [← matrixSepVec_submatrix_row_equiv G σ j]
  exact le_codeSepVec_of_antitone hG' (hli.comp σ σ.injective) hant' j

end OptimalGeneratorMatrix

/-! ### The UEP Griesmer bound via residual-code zero-coordinate induction -/

/-- Generalized Griesmer length sum `∑_{j=0}^{k-1} ⌈s_j / q^j⌉` for a separation vector `s`. -/
@[expose] def uepGriesmerBound (q : ℕ) {k : ℕ} (s : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, (s j + q ^ (j : ℕ) - 1) / q ^ (j : ℕ)

/-- Unapplied definition of `uepGriesmerBound`. -/
theorem uepGriesmerBound_def (q : ℕ) {k : ℕ} (s : Fin k → ℕ) :
    uepGriesmerBound q s = ∑ j : Fin k, (s j + q ^ (j : ℕ) - 1) / q ^ (j : ℕ) := rfl

/-- On an empty separation vector (`k = 0`), `uepGriesmerBound q s = 0`. -/
@[simp, grind =]
theorem uepGriesmerBound_zero (q : ℕ) (s : Fin 0 → ℕ) : uepGriesmerBound q s = 0 := by
  simp [uepGriesmerBound_def]

private theorem ceilDiv_le_iff_le_mul {a b c : ℕ} (hb : 1 ≤ b) :
    (a + b - 1) / b ≤ c ↔ a ≤ c * b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [Nat.div_eq_of_lt (by omega : b - 1 < b)]
  · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
    omega

private theorem ceilDiv_ceilDiv_eq {d q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) :
    ((d + q - 1) / q + r - 1) / r = (d + q * r - 1) / (q * r) := by
  have hqr : 1 ≤ q * r := Nat.mul_pos hq hr
  refine le_antisymm ?_ ?_
  · rw [ceilDiv_le_iff_le_mul hr, ceilDiv_le_iff_le_mul hq, mul_assoc, mul_comm r q]
    exact (ceilDiv_le_iff_le_mul hqr).mp le_rfl
  · rw [ceilDiv_le_iff_le_mul hqr, mul_comm q r, ← mul_assoc, ← ceilDiv_le_iff_le_mul hq,
      ← ceilDiv_le_iff_le_mul hr]

/-- Recursive step for `uepGriesmerBound` peeling off `s 0` and ceiling-dividing by `q`. -/
theorem uepGriesmerBound_succ {q k : ℕ} (hq : 1 ≤ q) (s : Fin (k + 1) → ℕ) :
    uepGriesmerBound q s =
      s 0 + uepGriesmerBound q (fun j : Fin k ↦ (s j.succ + q - 1) / q) := by
  rw [uepGriesmerBound_def, uepGriesmerBound_def, Fin.sum_univ_succ]
  congr 1
  · simp
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.val_succ, pow_succ', ← ceilDiv_ceilDiv_eq hq (Nat.one_le_pow _ _ hq)]

/-- Coordinatewise monotonicity of `uepGriesmerBound` in the separation vector `s`. -/
@[gcongr]
theorem uepGriesmerBound_mono (q : ℕ) {k : ℕ} {t s : Fin k → ℕ} (h : ∀ j, t j ≤ s j) :
    uepGriesmerBound q t ≤ uepGriesmerBound q s :=
  Finset.sum_le_sum fun j _ ↦ Nat.div_le_div_right (by have := h j; omega)

/-- On a constant vector `fun _ ↦ d`, `uepGriesmerBound` equals `griesmerBound q k d`. -/
theorem uepGriesmerBound_const (q k d : ℕ) :
    uepGriesmerBound q (fun _ : Fin k ↦ d) = griesmerBound q k d := by
  rw [uepGriesmerBound_def, griesmerBound_def, ← Fin.sum_univ_eq_sum_range]

private theorem sum_hammingNorm_sub_smul_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (cStar yTil : ι → F) (y : ↥(zeroCoords cStar) → F)
    (hy_eq : ∀ i : ↥(zeroCoords cStar), y i = yTil i.val) :
    ∑ μ : F, hammingNorm (yTil - μ • cStar) =
      Fintype.card F * hammingNorm y + (Fintype.card F - 1) * hammingNorm cStar := by
  classical
  set q := Fintype.card F
  simp_rw [show ∀ w : ι → F, hammingNorm w = ∑ i : ι, if w i ≠ 0 then 1 else 0 from
    fun w ↦ by simp [hammingNorm, Finset.card_filter]]
  rw [Finset.sum_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ cStar i = 0)]
  congr 1
  · trans ∑ i ∈ Finset.univ.filter (fun i : ι ↦ cStar i = 0), q * (if yTil i ≠ 0 then 1 else 0)
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2, q]
    · rw [← Finset.mul_sum]
      congr 1
      rw [show hammingNorm y = ∑ x : ↥(zeroCoords cStar), if y x ≠ 0 then 1 else 0 by
        simp [hammingNorm, Finset.card_filter]]
      exact Finset.sum_bij
        (fun i hi ↦ (⟨i, mem_zeroCoords.mpr (Finset.mem_filter.mp hi).2⟩ : ↥(zeroCoords cStar)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun x _ ↦ ⟨x.val, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, mem_zeroCoords.mp x.property⟩, rfl⟩) fun i _ ↦ by rw [hy_eq]
  · trans ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ ¬cStar i = 0), (q - 1)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hci : cStar i ≠ 0 := (Finset.mem_filter.mp hi).2
      let μ₀ : F := yTil i * (cStar i)⁻¹
      have hiff : ∀ μ : F, (yTil - μ • cStar) i ≠ 0 ↔ μ ≠ μ₀ := fun μ ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ne_eq, sub_eq_zero]
        refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · dsimp only [μ₀]; rw [h, mul_assoc, mul_inv_cancel₀ hci, mul_one]
        · rw [h]; dsimp only [μ₀]; rw [mul_assoc, inv_mul_cancel₀ hci, mul_one]
      simp_rw [hiff]
      rw [← Finset.card_filter, show (Finset.univ.filter fun μ : F ↦ μ ≠ μ₀) =
        Finset.univ.erase μ₀ by ext μ; simp [Finset.mem_erase],
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      rfl
    · rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_filter]

private theorem uepGriesmerBound_le_card_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∀ {k : ℕ} {ι : Type u} [Fintype ι] (G : Matrix (Fin k) ι F) (s : Fin k → ℕ),
      (∀ j : Fin k, s j ≤ matrixSepVec G j) →
      uepGriesmerBound (Fintype.card F) s ≤ Fintype.card ι := by
  intro k
  induction k with
  | zero => intro ι _ _ s _; simp
  | succ k ih =>
    intro ι _ G s hs
    classical
    set q := Fintype.card F
    have hq1 : 1 ≤ q := Nat.le_of_lt Fintype.one_lt_card
    -- Step 1: Choose a minimum-weight codeword `cStar` with row-0 coefficient `1` and zero set `Z`.
    obtain ⟨a₀, ha₀_ne, ha₀_wt⟩ := exists_hammingNorm_eq_matrixSepVec G 0
    set d₀ := matrixSepVec G 0
    change hammingNorm (a₀ ᵥ* G) = d₀ at ha₀_wt
    let aStar : Fin (k + 1) → F := (a₀ 0)⁻¹ • a₀
    let cStar : ι → F := aStar ᵥ* G
    have haStar0 : aStar 0 = 1 := inv_mul_cancel₀ ha₀_ne
    have hcStar_wt : hammingNorm cStar = d₀ := by
      rw [show cStar = (a₀ 0)⁻¹ • (a₀ ᵥ* G) from Matrix.smul_vecMul _ _ _, ← ha₀_wt]
      exact hammingNorm_eq_hammingNorm_of_support_eq (by ext i; simp [inv_ne_zero ha₀_ne])
    have hd₀_le_n : d₀ ≤ Fintype.card ι := hcStar_wt ▸ hammingNorm_le_card_fintype
    let Z : Set ι := zeroCoords cStar
    have hZ_card : Fintype.card ↥Z = Fintype.card ι - d₀ := by rw [card_zeroCoords, hcStar_wt]
    let G' : Matrix (Fin k) ↥Z F := Matrix.of fun (r : Fin k) (i : ↥Z) ↦ G r.succ i.val
    -- Step 2: Lower-bound `matrixSepVec G'` by double counting over `F`.
    have hs' : ∀ j : Fin k, (s j.succ + q - 1) / q ≤ matrixSepVec G' j := fun j ↦ by
      rw [le_matrixSepVec_iff]
      intro b' hb'
      let y : ↥Z → F := b' ᵥ* G'
      change (s j.succ + q - 1) / q ≤ hammingNorm y
      let yTil : ι → F := Fin.cons 0 b' ᵥ* G
      have hy_eq : ∀ i : ↥Z, y i = yTil i.val := fun i ↦ by
        simp [y, yTil, G', Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
      have hlow0 : s j.succ ≤ hammingNorm (yTil - (0 : F) • cStar) := by
        rw [zero_smul, sub_zero]
        exact (hs j.succ).trans (matrixSepVec_le_hammingNorm (h := Fin.cons 0 b')
          (by simpa using hb'))
      have hlow_ne : ∀ μ : F, μ ≠ 0 → d₀ ≤ hammingNorm (yTil - μ • cStar) := fun μ hμ ↦ by
        rw [show yTil - μ • cStar = (Fin.cons 0 b' - μ • aStar) ᵥ* G by
          rw [Matrix.sub_vecMul, Matrix.smul_vecMul]]
        exact matrixSepVec_le_hammingNorm (j := 0) (by simp [haStar0, hμ])
      have hsum_low : s j.succ + (q - 1) * d₀ ≤ ∑ μ : F, hammingNorm (yTil - μ • cStar) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
        refine add_le_add hlow0 ?_
        rw [← show (Finset.univ.erase (0 : F)).card = q - 1 by simp [q], ← smul_eq_mul,
          ← Finset.sum_const]
        exact Finset.sum_le_sum fun μ hμ ↦ hlow_ne μ (Finset.ne_of_mem_erase hμ)
      have hsum_eq : ∑ μ : F, hammingNorm (yTil - μ • cStar) = q * hammingNorm y + (q - 1) * d₀ :=
        hcStar_wt ▸ sum_hammingNorm_sub_smul_eq cStar yTil y hy_eq
      exact (ceilDiv_le_iff_le_mul hq1).mpr (by rw [mul_comm]; omega)
    -- Step 3: Apply the induction hypothesis to the residual matrix `G'`.
    have hih := ih G' (fun j ↦ (s j.succ + q - 1) / q) hs'
    rw [hZ_card] at hih
    rw [uepGriesmerBound_succ hq1]
    have := hs 0
    omega

/-- UEP Griesmer bound for any matrix `G : Matrix (Fin k) ι F` over a finite field `F`. -/
theorem uepGriesmerBound_le_card {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {k : ℕ} (G : Matrix (Fin k) ι F) :
    uepGriesmerBound (Fintype.card F) (matrixSepVec G) ≤ Fintype.card ι :=
  uepGriesmerBound_le_card_aux G (matrixSepVec G) fun _ ↦ le_rfl

/-- UEP Griesmer bound for any row-permuted separation vector `matrixSepVec G ∘ σ`. -/
theorem uepGriesmerBound_comp_perm_le_card {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {k : ℕ} (G : Matrix (Fin k) ι F) (σ : Equiv.Perm (Fin k)) :
    uepGriesmerBound (Fintype.card F) (matrixSepVec G ∘ σ) ≤ Fintype.card ι := by
  have heq : matrixSepVec G ∘ σ = matrixSepVec (G.submatrix σ id) :=
    funext fun j ↦ (matrixSepVec_submatrix_row_equiv G σ j).symm
  exact heq ▸ uepGriesmerBound_le_card (G.submatrix σ id)

/-- UEP Griesmer bound for the canonical antitone separation vector `codeSepVec C`. -/
theorem uepGriesmerBound_codeSepVec_le_card {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) :
    uepGriesmerBound (Fintype.card F) (codeSepVec C) ≤ Fintype.card ι := by
  obtain ⟨G, -, -, hsep⟩ := exists_isGeneratorMatrix_matrixSepVec_eq_codeSepVec C
  exact hsep ▸ uepGriesmerBound_le_card G

/-! ### Concrete `[4, 2]` binary UEP Griesmer-sharpness witness -/

/-- Generator matrix `!![1, 1, 1, 0; 0, 0, 1, 1]` of a binary `[4, 2]` linear UEP code. -/
@[expose] def binaryUEPFourTwoMatrix : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  !![1, 1, 1, 0; 0, 0, 1, 1]

/-- Unapplied definition of `binaryUEPFourTwoMatrix`. -/
theorem binaryUEPFourTwoMatrix_def :
    binaryUEPFourTwoMatrix = !![(1 : ZMod 2), 1, 1, 0; 0, 0, 1, 1] := rfl

/-- `binaryUEPFourTwoMatrix` has separation vector `(3, 2)` and attains the binary UEP Griesmer
bound `3 + ⌈2 / 2⌉ = 4` with equality, strictly exceeding `griesmerBound 2 2 2 = 3`. -/
theorem uepGriesmerBound_binaryUEPFourTwoMatrix :
    matrixSepVec binaryUEPFourTwoMatrix = ![3, 2] ∧
      uepGriesmerBound (Fintype.card (ZMod 2)) (matrixSepVec binaryUEPFourTwoMatrix) =
        Fintype.card (Fin 4) ∧
      griesmerBound (Fintype.card (ZMod 2)) 2 2 <
        uepGriesmerBound (Fintype.card (ZMod 2)) (matrixSepVec binaryUEPFourTwoMatrix) := by
  have hsep0 : matrixSepVec binaryUEPFourTwoMatrix 0 = 3 := by
    refine le_antisymm ((matrixSepVec_le_hammingNorm (G := binaryUEPFourTwoMatrix) (j := 0)
      (h := ![1, 0]) (by decide)).trans (by rw [binaryUEPFourTwoMatrix_def]; decide)) ?_
    rw [le_matrixSepVec_iff]
    intro h hh
    rw [binaryUEPFourTwoMatrix_def]
    fin_cases h <;> first | exact absurd rfl hh | decide
  have hsep1 : matrixSepVec binaryUEPFourTwoMatrix 1 = 2 := by
    refine le_antisymm ((matrixSepVec_le_hammingNorm (G := binaryUEPFourTwoMatrix) (j := 1)
      (h := ![0, 1]) (by decide)).trans (by rw [binaryUEPFourTwoMatrix_def]; decide)) ?_
    rw [le_matrixSepVec_iff]
    intro h hh
    rw [binaryUEPFourTwoMatrix_def]
    fin_cases h <;> first | exact absurd rfl hh | decide
  have hvec : matrixSepVec binaryUEPFourTwoMatrix = ![3, 2] := by
    ext j
    fin_cases j <;> assumption
  refine ⟨hvec, ?_, ?_⟩ <;> [rw [hvec, ZMod.card, uepGriesmerBound_def];
    rw [hvec, ZMod.card, griesmerBound_def, uepGriesmerBound_def]] <;> decide

end PaperLib.CodingTheory
