module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# DNA Alphabets, Combinatorial Constraints, and Code Parameters

This module develops foundational types, operations, combinatorial constraints, and metric/rate
parameters for DNA block codes over the four-letter nucleotide alphabet
$\Sigma_{\mathrm{DNA}} = \{\mathrm{A, C, T, G}\}$, proved under standard Lean axioms:

1. **DNA alphabet (`InformationTheory.Coding.Nucleotide`)**: the four nucleotides `A`, `C`, `T`,
   `G`, the canonical equivalence `equivFin4 : Nucleotide ≃ Fin 4`, the Watson–Crick involution
   `compl` ($\mathrm{A} \leftrightarrow \mathrm{T}$, $\mathrm{C} \leftrightarrow \mathrm{G}$), and
   the GC indicator `isGC`.
2. **Coordinate reversal and word operations (`vecRev`, `DNAWord`, `dnaRev`, `dnaCompl`,
   `dnaRevCompl`)**: universe-polymorphic finite-sequence reversal `vecRev` on `Fin n → α`, DNA
   words `DNAWord n`, word reversal, Watson–Crick complement, reverse-complement, and preservation
   of `hammingDist`.
3. **GC-content and homopolymer runs (`gcContent`, `HasHomopolymerRun`, `HomopolymerFreeAbove`)**:
   GC-weight counting, decidable contiguous run-length predicates, monotonicity, and invariance
   under reversal and complement.
4. **Combinatorial DNA code constraints**: `SatisfiesHomopolymerConstraint`,
   `SatisfiesGCContentConstraint`, `SatisfiesReversibleConstraint`, and
   `SatisfiesRevComplConstraint`, together with closure criteria.
5. **Relative distance, quaternary DNA rate, and non-vacuity witnesses**:
   `relativeMinHammingDist` on arbitrary finite-coordinate word spaces, quaternary `dnaCodeRate`,
   basic bounds, and explicit non-vacuous length-3 and length-5 code witnesses.

## Main declarations

* `InformationTheory.Coding.Nucleotide`, `InformationTheory.Coding.Nucleotide.equivFin4`,
  `InformationTheory.Coding.Nucleotide.compl`, `InformationTheory.Coding.Nucleotide.isGC`.
* `InformationTheory.Coding.vecRev`, `InformationTheory.Coding.DNAWord`,
  `InformationTheory.Coding.dnaRev`, `InformationTheory.Coding.dnaCompl`,
  `InformationTheory.Coding.dnaRevCompl`.
* `InformationTheory.Coding.gcContent`, `InformationTheory.Coding.HasHomopolymerRun`,
  `InformationTheory.Coding.HomopolymerFreeAbove`.
* `InformationTheory.Coding.SatisfiesHomopolymerConstraint`,
  `InformationTheory.Coding.SatisfiesGCContentConstraint`,
  `InformationTheory.Coding.SatisfiesReversibleConstraint`,
  `InformationTheory.Coding.SatisfiesRevComplConstraint`.
* `InformationTheory.Coding.relativeMinHammingDist`, `InformationTheory.Coding.dnaCodeRate`,
  `InformationTheory.Coding.exists_dnaCode_all_constraints`,
  `InformationTheory.Coding.exists_homopolymerRun_witness`.

## References

* Shibsankar Das, Krishna Gopal Benerjee, Adrish Banerjee, *On DNA Codes Over the Non-Chain Ring
  $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$*, arXiv:2211.13925 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace InformationTheory.Coding

open Finset

/-! ### 1. The DNA nucleotide alphabet $\Sigma_{\mathrm{DNA}} = \{\mathrm{A, C, T, G}\}$ -/

/-- The four DNA nucleotides $\Sigma_{\mathrm{DNA}} = \{\mathrm{A, C, T, G}\}$. -/
inductive Nucleotide : Type
  /-- Adenine (`A`). -/
  | A : Nucleotide
  /-- Cytosine (`C`). -/
  | C : Nucleotide
  /-- Thymine (`T`). -/
  | T : Nucleotide
  /-- Guanine (`G`). -/
  | G : Nucleotide
  deriving DecidableEq, Repr

namespace Nucleotide

/-- Canonical equivalence between `Nucleotide` and `Fin 4` (`0 ↔ A, 1 ↔ C, 2 ↔ T, 3 ↔ G`). -/
@[expose] def equivFin4 : Nucleotide ≃ Fin 4 where
  toFun
    | A => 0
    | C => 1
    | T => 2
    | G => 3
  invFun
    | ⟨0, _⟩ => A
    | ⟨1, _⟩ => C
    | ⟨2, _⟩ => T
    | ⟨3, _⟩ => G
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype Nucleotide :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- Universal quantification over `Nucleotide` reduces to the four constructors. -/
theorem forall_iff {P : Nucleotide → Prop} :
    (∀ x : Nucleotide, P x) ↔ P A ∧ P C ∧ P T ∧ P G :=
  ⟨fun h ↦ ⟨h A, h C, h T, h G⟩, fun ⟨hA, hC, hT, hG⟩ x ↦ by cases x <;> assumption⟩

/-- Existential quantification over `Nucleotide` reduces to the four constructors. -/
theorem exists_iff {P : Nucleotide → Prop} :
    (∃ x : Nucleotide, P x) ↔ P A ∨ P C ∨ P T ∨ P G :=
  ⟨fun ⟨x, hx⟩ ↦ by cases x <;> simp [hx], fun h ↦ by
    rcases h with hA | hC | hT | hG
    · exact ⟨A, hA⟩
    · exact ⟨C, hC⟩
    · exact ⟨T, hT⟩
    · exact ⟨G, hG⟩⟩

/-- There are $4$ DNA nucleotides. -/
@[simp]
theorem card_eq : Fintype.card Nucleotide = 4 := by
  decide

@[simp] theorem equivFin4_A : equivFin4 A = 0 := rfl

@[simp] theorem equivFin4_C : equivFin4 C = 1 := rfl

@[simp] theorem equivFin4_T : equivFin4 T = 2 := rfl

@[simp] theorem equivFin4_G : equivFin4 G = 3 := rfl

@[simp] theorem equivFin4_symm_zero : equivFin4.symm 0 = A := rfl

@[simp] theorem equivFin4_symm_one : equivFin4.symm 1 = C := rfl

@[simp] theorem equivFin4_symm_two : equivFin4.symm 2 = T := rfl

@[simp] theorem equivFin4_symm_three : equivFin4.symm 3 = G := rfl

/-- The Watson–Crick complement $x^c$ on `Nucleotide`:
`A ↔ T` and `C ↔ G`. -/
@[expose] def compl : Nucleotide → Nucleotide
  | A => T
  | T => A
  | C => G
  | G => C

@[simp] theorem compl_A : compl A = T := rfl

@[simp] theorem compl_T : compl T = A := rfl

@[simp] theorem compl_C : compl C = G := rfl

@[simp] theorem compl_G : compl G = C := rfl

/-- Watson–Crick complement is an involution: $(x^c)^c = x$. -/
@[simp]
theorem compl_compl (x : Nucleotide) : x.compl.compl = x := by
  cases x <;> rfl

/-- Watson–Crick complement is injective. -/
theorem compl_injective : Function.Injective compl :=
  Function.Involutive.injective compl_compl

/-- Watson–Crick complement is bijective. -/
theorem compl_bijective : Function.Bijective compl :=
  Function.Involutive.bijective compl_compl

/-- Indicator selecting `G` and `C` for GC-content counting. -/
@[expose] def isGC : Nucleotide → Bool
  | G => true
  | C => true
  | A => false
  | T => false

@[simp] theorem isGC_A : isGC A = false := rfl

@[simp] theorem isGC_T : isGC T = false := rfl

@[simp] theorem isGC_C : isGC C = true := rfl

@[simp] theorem isGC_G : isGC G = true := rfl

/-- Watson–Crick complement preserves `isGC`. -/
@[simp]
theorem isGC_compl (x : Nucleotide) : x.compl.isGC = x.isGC := by
  cases x <;> rfl

end Nucleotide

/-! ### 2. Finite sequence reversal and DNA word symmetries -/

/-- Reversal $\mathbf{x}^r = (x_{n-1}, \ldots, x_0)$ of a finite sequence `x : Fin n → α`. -/
@[expose] def vecRev {n : ℕ} {α : Type*} (x : Fin n → α) : Fin n → α :=
  fun i ↦ x i.rev

/-- Definitional expansion of `vecRev`. -/
theorem vecRev_def {n : ℕ} {α : Type*} (x : Fin n → α) :
    vecRev x = fun i ↦ x i.rev := rfl

@[simp]
theorem vecRev_apply {n : ℕ} {α : Type*} (x : Fin n → α) (i : Fin n) :
    vecRev x i = x i.rev := rfl

/-- Reversal of a finite sequence is an involution. -/
@[simp]
theorem vecRev_vecRev {n : ℕ} {α : Type*} (x : Fin n → α) :
    vecRev (vecRev x) = x := by
  ext i
  simp

/-- Finite sequence reversal is injective. -/
theorem vecRev_injective {n : ℕ} {α : Type*} :
    Function.Injective (@vecRev n α) :=
  Function.Involutive.injective vecRev_vecRev

/-- Finite sequence reversal is bijective. -/
theorem vecRev_bijective {n : ℕ} {α : Type*} :
    Function.Bijective (@vecRev n α) :=
  Function.Involutive.bijective vecRev_vecRev

@[simp]
theorem vecRev_add {n : ℕ} {α : Type*} [Add α] (x y : Fin n → α) :
    vecRev (x + y) = vecRev x + vecRev y := by
  ext i
  rfl

@[simp]
theorem vecRev_sub {n : ℕ} {α : Type*} [Sub α] (x y : Fin n → α) :
    vecRev (x - y) = vecRev x - vecRev y := by
  ext i
  rfl

@[simp]
theorem vecRev_neg {n : ℕ} {α : Type*} [Neg α] (x : Fin n → α) :
    vecRev (-x) = -vecRev x := by
  ext i
  rfl

@[simp]
theorem vecRev_smul {n : ℕ} {R α : Type*} [SMul R α] (a : R) (x : Fin n → α) :
    vecRev (a • x) = a • vecRev x := by
  ext i
  rfl

/-- Sequence reversal preserves Hamming distance on `Fin n → α`. -/
@[simp]
theorem hammingDist_vecRev {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) :
    hammingDist (vecRev x) (vecRev y) = hammingDist x y := by
  simp only [hammingDist, vecRev_apply]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, by simp⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hj).2⟩

/-- A DNA sequence of length `n` over `Nucleotide`. -/
abbrev DNAWord (n : ℕ) := Fin n → Nucleotide

/-- The reverse DNA sequence $\mathbf{c}^r = c_{n-1} \ldots c_0$. -/
@[expose] def dnaRev {n : ℕ} (c : DNAWord n) : DNAWord n :=
  vecRev c

/-- The complement DNA sequence $\mathbf{c}^c = c_0^c \ldots c_{n-1}^c$. -/
@[expose] def dnaCompl {n : ℕ} (c : DNAWord n) : DNAWord n :=
  fun i ↦ (c i).compl

/-- The reverse-complement DNA sequence $\mathbf{c}^{rc} = c_{n-1}^c \ldots c_0^c$. -/
@[expose] def dnaRevCompl {n : ℕ} (c : DNAWord n) : DNAWord n :=
  fun i ↦ (c i.rev).compl

/-- Definitional expansion of `dnaRev`. -/
theorem dnaRev_def {n : ℕ} (c : DNAWord n) : dnaRev c = vecRev c := rfl

/-- Definitional expansion of `dnaCompl`. -/
theorem dnaCompl_def {n : ℕ} (c : DNAWord n) : dnaCompl c = fun i ↦ (c i).compl := rfl

/-- Definitional expansion of `dnaRevCompl`. -/
theorem dnaRevCompl_def {n : ℕ} (c : DNAWord n) :
    dnaRevCompl c = fun i ↦ (c i.rev).compl := rfl

@[simp]
theorem dnaRev_apply {n : ℕ} (c : DNAWord n) (i : Fin n) :
    dnaRev c i = c i.rev := rfl

@[simp]
theorem dnaCompl_apply {n : ℕ} (c : DNAWord n) (i : Fin n) :
    dnaCompl c i = (c i).compl := rfl

@[simp]
theorem dnaRevCompl_apply {n : ℕ} (c : DNAWord n) (i : Fin n) :
    dnaRevCompl c i = (c i.rev).compl := rfl

/-- DNA reversal is an involution. -/
@[simp]
theorem dnaRev_dnaRev {n : ℕ} (c : DNAWord n) :
    dnaRev (dnaRev c) = c := by
  ext i
  simp

/-- DNA complement is an involution. -/
@[simp]
theorem dnaCompl_dnaCompl {n : ℕ} (c : DNAWord n) :
    dnaCompl (dnaCompl c) = c := by
  ext i
  simp

/-- Reverse-complement equals complement after reversal. -/
theorem dnaRevCompl_eq_dnaCompl_dnaRev {n : ℕ} (c : DNAWord n) :
    dnaRevCompl c = dnaCompl (dnaRev c) := rfl

/-- Reverse-complement equals reversal after complement. -/
theorem dnaRevCompl_eq_dnaRev_dnaCompl {n : ℕ} (c : DNAWord n) :
    dnaRevCompl c = dnaRev (dnaCompl c) := rfl

/-- DNA reverse-complement is an involution. -/
@[simp]
theorem dnaRevCompl_dnaRevCompl {n : ℕ} (c : DNAWord n) :
    dnaRevCompl (dnaRevCompl c) = c := by
  ext i
  simp

/-- DNA reversal is injective. -/
theorem dnaRev_injective {n : ℕ} : Function.Injective (@dnaRev n) :=
  Function.Involutive.injective dnaRev_dnaRev

/-- DNA complement is injective. -/
theorem dnaCompl_injective {n : ℕ} : Function.Injective (@dnaCompl n) :=
  Function.Involutive.injective dnaCompl_dnaCompl

/-- DNA reverse-complement is injective. -/
theorem dnaRevCompl_injective {n : ℕ} : Function.Injective (@dnaRevCompl n) :=
  Function.Involutive.injective dnaRevCompl_dnaRevCompl

/-- DNA reversal preserves Hamming distance. -/
@[simp]
theorem hammingDist_dnaRev {n : ℕ} (c₁ c₂ : DNAWord n) :
    hammingDist (dnaRev c₁) (dnaRev c₂) = hammingDist c₁ c₂ :=
  hammingDist_vecRev c₁ c₂

/-- DNA complement preserves Hamming distance. -/
@[simp]
theorem hammingDist_dnaCompl {n : ℕ} (c₁ c₂ : DNAWord n) :
    hammingDist (dnaCompl c₁) (dnaCompl c₂) = hammingDist c₁ c₂ := by
  simp only [hammingDist, dnaCompl_apply, Nucleotide.compl_injective.ne_iff]

/-- DNA reverse-complement preserves Hamming distance. -/
@[simp]
theorem hammingDist_dnaRevCompl {n : ℕ} (c₁ c₂ : DNAWord n) :
    hammingDist (dnaRevCompl c₁) (dnaRevCompl c₂) = hammingDist c₁ c₂ := by
  rw [dnaRevCompl_eq_dnaCompl_dnaRev, dnaRevCompl_eq_dnaCompl_dnaRev, hammingDist_dnaCompl,
    hammingDist_dnaRev]

/-! ### 3. GC-content and homopolymer run-length -/

/-- The GC-content $w_{\mathrm{GC}}(\mathbf{c})$ of a DNA sequence $\mathbf{c}$, defined as the
number of coordinates occupied by `G` or `C`. -/
@[expose] def gcContent {n : ℕ} (c : DNAWord n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (c i).isGC = true).card

/-- Definitional expansion of `gcContent`. -/
theorem gcContent_def {n : ℕ} (c : DNAWord n) :
    gcContent c = (Finset.univ.filter fun i : Fin n ↦ (c i).isGC = true).card := rfl

/-- The GC-content of a length-`n` DNA sequence is at most `n`. -/
theorem gcContent_le {n : ℕ} (c : DNAWord n) : gcContent c ≤ n := by
  rw [gcContent_def]
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ (c i).isGC = true)

/-- Watson–Crick complement preserves GC-content. -/
@[simp]
theorem gcContent_dnaCompl {n : ℕ} (c : DNAWord n) :
    gcContent (dnaCompl c) = gcContent c := by
  simp [gcContent_def]

/-- Sequence reversal preserves GC-content. -/
@[simp]
theorem gcContent_dnaRev {n : ℕ} (c : DNAWord n) :
    gcContent (dnaRev c) = gcContent c := by
  simp only [gcContent_def, dnaRev_apply]
  refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
    (fun j hj ↦ ⟨j.rev, ?_, by simp⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.1 hj).2⟩

/-- Reverse-complement preserves GC-content. -/
@[simp]
theorem gcContent_dnaRevCompl {n : ℕ} (c : DNAWord n) :
    gcContent (dnaRevCompl c) = gcContent c := by
  rw [dnaRevCompl_eq_dnaCompl_dnaRev, gcContent_dnaCompl, gcContent_dnaRev]

/-- A DNA sequence `c : DNAWord n` contains a homopolymer run of length `ℓ` if there exist a
nucleotide `x` and a starting position `s` with `s + ℓ ≤ n` such that all `ℓ` consecutive
positions `s, s + 1, ..., s + ℓ - 1` equal `x`. -/
@[expose] def HasHomopolymerRun {n : ℕ} (c : DNAWord n) (ℓ : ℕ) : Prop :=
  ∃ x : Nucleotide, ∃ s : Fin (n + 1), ∃ hs : s.val + ℓ ≤ n,
    ∀ j : Fin ℓ, c ⟨s.val + j.val, by omega⟩ = x

instance instDecidableHasHomopolymerRun {n : ℕ} (c : DNAWord n) (ℓ : ℕ) :
    Decidable (HasHomopolymerRun c ℓ) := by
  unfold HasHomopolymerRun
  infer_instance

/-- Definitional characterization of `HasHomopolymerRun`. -/
theorem hasHomopolymerRun_iff {n : ℕ} (c : DNAWord n) (ℓ : ℕ) :
    HasHomopolymerRun c ℓ ↔
      ∃ x : Nucleotide, ∃ s : Fin (n + 1), ∃ hs : s.val + ℓ ≤ n,
        ∀ j : Fin ℓ, c ⟨s.val + j.val, by omega⟩ = x :=
  Iff.rfl

/-- Contiguous homopolymer runs are downward monotone in run-length. -/
theorem hasHomopolymerRun_mono {n : ℕ} {c : DNAWord n} {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    HasHomopolymerRun c ℓ₂ → HasHomopolymerRun c ℓ₁ := by
  rintro ⟨x, s, hs, hrun⟩
  exact ⟨x, s, by omega, fun j ↦ hrun ⟨j.val, by omega⟩⟩

/-- Watson–Crick complement preserves homopolymer runs. -/
@[simp]
theorem hasHomopolymerRun_dnaCompl_iff {n : ℕ} (c : DNAWord n) (ℓ : ℕ) :
    HasHomopolymerRun (dnaCompl c) ℓ ↔ HasHomopolymerRun c ℓ := by
  constructor
  · rintro ⟨x, s, hs, hrun⟩
    refine ⟨x.compl, s, hs, fun j ↦ ?_⟩
    have hj := congrArg Nucleotide.compl (hrun j)
    simpa using hj
  · rintro ⟨x, s, hs, hrun⟩
    refine ⟨x.compl, s, hs, fun j ↦ ?_⟩
    simp [hrun j]

/-- Sequence reversal preserves homopolymer runs. -/
@[simp]
theorem hasHomopolymerRun_dnaRev_iff {n : ℕ} (c : DNAWord n) (ℓ : ℕ) :
    HasHomopolymerRun (dnaRev c) ℓ ↔ HasHomopolymerRun c ℓ := by
  suffices h : ∀ (w : DNAWord n), HasHomopolymerRun (dnaRev w) ℓ → HasHomopolymerRun w ℓ by
    exact ⟨h c, fun hc ↦ h (dnaRev c) (by simpa using hc)⟩
  intro w ⟨x, s, hs, hrun⟩
  have hle : (⟨n - (s.val + ℓ), by omega⟩ : Fin (n + 1)).val + ℓ ≤ n := by
    dsimp
    omega
  refine ⟨x, ⟨n - (s.val + ℓ), by omega⟩, hle, fun j ↦ ?_⟩
  have hrev := hrun ⟨ℓ - 1 - j.val, by omega⟩
  rw [dnaRev_apply] at hrev
  have hid : (⟨s.val + (ℓ - 1 - j.val), by omega⟩ : Fin n).rev =
      ⟨n - (s.val + ℓ) + j.val, by omega⟩ := by
    ext
    dsimp [Fin.rev]
    omega
  rwa [hid] at hrev

/-- Reverse-complement preserves homopolymer runs. -/
@[simp]
theorem hasHomopolymerRun_dnaRevCompl_iff {n : ℕ} (c : DNAWord n) (ℓ : ℕ) :
    HasHomopolymerRun (dnaRevCompl c) ℓ ↔ HasHomopolymerRun c ℓ := by
  rw [dnaRevCompl_eq_dnaCompl_dnaRev, hasHomopolymerRun_dnaCompl_iff, hasHomopolymerRun_dnaRev_iff]

/-- A DNA sequence `c` is free of homopolymers of run-length strictly greater than `k`. -/
def HomopolymerFreeAbove {n : ℕ} (c : DNAWord n) (k : ℕ) : Prop :=
  ∀ ℓ : ℕ, k < ℓ → ¬ HasHomopolymerRun c ℓ

/-- Definitional expansion of `HomopolymerFreeAbove`. -/
theorem homopolymerFreeAbove_def {n : ℕ} (c : DNAWord n) (k : ℕ) :
    HomopolymerFreeAbove c k ↔ ∀ ℓ : ℕ, k < ℓ → ¬ HasHomopolymerRun c ℓ :=
  Iff.rfl

/-- Being free of homopolymers of run-length greater than `k` is equivalent to having no
homopolymer run of length `k + 1`. -/
theorem homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ {n : ℕ} (c : DNAWord n) (k : ℕ) :
    HomopolymerFreeAbove c k ↔ ¬ HasHomopolymerRun c (k + 1) := by
  constructor
  · intro h
    exact h (k + 1) (Nat.lt_succ_self k)
  · intro h ℓ hℓ hrun
    exact h (hasHomopolymerRun_mono hℓ hrun)

/-- Homopolymer freedom above `k` is upward monotone in `k`. -/
theorem homopolymerFreeAbove_mono {n : ℕ} {c : DNAWord n} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    HomopolymerFreeAbove c k₁ → HomopolymerFreeAbove c k₂ :=
  fun h ℓ hℓ ↦ h ℓ (lt_of_le_of_lt hk hℓ)

/-- Watson–Crick complement preserves homopolymer freedom above `k`. -/
@[simp]
theorem homopolymerFreeAbove_dnaCompl_iff {n : ℕ} (c : DNAWord n) (k : ℕ) :
    HomopolymerFreeAbove (dnaCompl c) k ↔ HomopolymerFreeAbove c k := by
  simp [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]

/-- Sequence reversal preserves homopolymer freedom above `k`. -/
@[simp]
theorem homopolymerFreeAbove_dnaRev_iff {n : ℕ} (c : DNAWord n) (k : ℕ) :
    HomopolymerFreeAbove (dnaRev c) k ↔ HomopolymerFreeAbove c k := by
  simp [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]

/-- Reverse-complement preserves homopolymer freedom above `k`. -/
@[simp]
theorem homopolymerFreeAbove_dnaRevCompl_iff {n : ℕ} (c : DNAWord n) (k : ℕ) :
    HomopolymerFreeAbove (dnaRevCompl c) k ↔ HomopolymerFreeAbove c k := by
  simp [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]

/-! ### 4. Combinatorial DNA code constraints -/

/-- **Homopolymer $k$-run-length constraint**: every codeword in `C` is free of homopolymer runs of
length strictly greater than `k`. -/
def SatisfiesHomopolymerConstraint {n : ℕ} (C : Set (DNAWord n)) (k : ℕ) : Prop :=
  ∀ c ∈ C, HomopolymerFreeAbove c k

/-- Definitional characterization of `SatisfiesHomopolymerConstraint`. -/
theorem satisfiesHomopolymerConstraint_iff {n : ℕ} (C : Set (DNAWord n)) (k : ℕ) :
    SatisfiesHomopolymerConstraint C k ↔ ∀ c ∈ C, HomopolymerFreeAbove c k :=
  Iff.rfl

/-- Subcodes inherit the homopolymer run-length constraint. -/
theorem satisfiesHomopolymerConstraint_mono_set {n : ℕ} {C D : Set (DNAWord n)} {k : ℕ}
    (hCD : C ⊆ D) :
    SatisfiesHomopolymerConstraint D k → SatisfiesHomopolymerConstraint C k :=
  fun h c hc ↦ h c (hCD hc)

/-- Increasing the allowed run-length bound preserves the homopolymer constraint. -/
theorem satisfiesHomopolymerConstraint_mono_bound {n : ℕ} {C : Set (DNAWord n)} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    SatisfiesHomopolymerConstraint C k₁ → SatisfiesHomopolymerConstraint C k₂ :=
  fun h c hc ↦ homopolymerFreeAbove_mono hk (h c hc)

/-- **Constant GC-content constraint**: every codeword in `C` has exact GC-content `w`. -/
def SatisfiesGCContentConstraint {n : ℕ} (C : Set (DNAWord n)) (w : ℕ) : Prop :=
  ∀ c ∈ C, gcContent c = w

/-- Definitional characterization of `SatisfiesGCContentConstraint`. -/
theorem satisfiesGCContentConstraint_iff {n : ℕ} (C : Set (DNAWord n)) (w : ℕ) :
    SatisfiesGCContentConstraint C w ↔ ∀ c ∈ C, gcContent c = w :=
  Iff.rfl

/-- Subcodes inherit the constant GC-content constraint. -/
theorem satisfiesGCContentConstraint_mono_set {n : ℕ} {C D : Set (DNAWord n)} {w : ℕ}
    (hCD : C ⊆ D) :
    SatisfiesGCContentConstraint D w → SatisfiesGCContentConstraint C w :=
  fun h c hc ↦ h c (hCD hc)

/-- **Reversible constraint**: for all `c₁, c₂ ∈ C` with `dnaRev c₁ ≠ c₂`,
`Set.hammingMinDist C ≤ hammingDist (dnaRev c₁) c₂`. -/
def SatisfiesReversibleConstraint {n : ℕ} (C : Set (DNAWord n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, dnaRev c₁ ≠ c₂ → Set.hammingMinDist C ≤ hammingDist (dnaRev c₁) c₂

/-- Definitional characterization of `SatisfiesReversibleConstraint`. -/
theorem satisfiesReversibleConstraint_iff {n : ℕ} (C : Set (DNAWord n)) :
    SatisfiesReversibleConstraint C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, dnaRev c₁ ≠ c₂ → Set.hammingMinDist C ≤ hammingDist (dnaRev c₁) c₂ :=
  Iff.rfl

/-- Any DNA code closed under `dnaRev` satisfies the reversible constraint. -/
theorem satisfiesReversibleConstraint_of_closed {n : ℕ} {C : Set (DNAWord n)}
    (hclosed : ∀ c ∈ C, dnaRev c ∈ C) :
    SatisfiesReversibleConstraint C :=
  fun c₁ hc₁ _ hc₂ hne ↦ Set.hammingMinDist_le (hclosed c₁ hc₁) hc₂ hne

/-- **Reversible-complement constraint**: for all `c₁, c₂ ∈ C` with `dnaRevCompl c₁ ≠ c₂`,
`Set.hammingMinDist C ≤ hammingDist (dnaRevCompl c₁) c₂`. -/
def SatisfiesRevComplConstraint {n : ℕ} (C : Set (DNAWord n)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, dnaRevCompl c₁ ≠ c₂ →
    Set.hammingMinDist C ≤ hammingDist (dnaRevCompl c₁) c₂

/-- Definitional characterization of `SatisfiesRevComplConstraint`. -/
theorem satisfiesRevComplConstraint_iff {n : ℕ} (C : Set (DNAWord n)) :
    SatisfiesRevComplConstraint C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, dnaRevCompl c₁ ≠ c₂ →
        Set.hammingMinDist C ≤ hammingDist (dnaRevCompl c₁) c₂ :=
  Iff.rfl

/-- Any DNA code closed under `dnaRevCompl` satisfies the reversible-complement constraint. -/
theorem satisfiesRevComplConstraint_of_closed {n : ℕ} {C : Set (DNAWord n)}
    (hclosed : ∀ c ∈ C, dnaRevCompl c ∈ C) :
    SatisfiesRevComplConstraint C :=
  fun c₁ hc₁ _ hc₂ hne ↦ Set.hammingMinDist_le (hclosed c₁ hc₁) hc₂ hne

/-- Closure under both `dnaRev` and `dnaCompl` implies closure under `dnaRevCompl`. -/
theorem dnaRevCompl_mem_of_rev_and_compl_closed {n : ℕ} {C : Set (DNAWord n)}
    (hrev : ∀ c ∈ C, dnaRev c ∈ C) (hcompl : ∀ c ∈ C, dnaCompl c ∈ C) :
    ∀ c ∈ C, dnaRevCompl c ∈ C :=
  fun c hc ↦ hcompl (dnaRev c) (hrev c hc)

/-- A DNA code closed under both reversal and complement satisfies the reversible-complement
constraint. -/
theorem satisfiesRevComplConstraint_of_rev_and_compl_closed {n : ℕ} {C : Set (DNAWord n)}
    (hrev : ∀ c ∈ C, dnaRev c ∈ C) (hcompl : ∀ c ∈ C, dnaCompl c ∈ C) :
    SatisfiesRevComplConstraint C :=
  satisfiesRevComplConstraint_of_closed (dnaRevCompl_mem_of_rev_and_compl_closed hrev hcompl)

/-! ### 5. Relative minimum Hamming distance and quaternary DNA code rate -/

/-- The relative minimum Hamming distance `Set.hammingMinDist C / Fintype.card ι` of a code
`C : Set (ι → α)` over a finite coordinate set `ι` (taking value `0` when `ι` is empty or `C` has
at most one word). -/
noncomputable def relativeMinHammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) : ℝ :=
  (Set.hammingMinDist C : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `relativeMinHammingDist`. -/
theorem relativeMinHammingDist_def {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) :
    relativeMinHammingDist C = (Set.hammingMinDist C : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- Relative minimum Hamming distance is nonnegative. -/
theorem relativeMinHammingDist_nonneg {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) :
    0 ≤ relativeMinHammingDist C := by
  rw [relativeMinHammingDist_def]
  positivity

/-- Relative minimum Hamming distance is at most `1`. -/
theorem relativeMinHammingDist_le_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    (C : Set (ι → α)) :
    relativeMinHammingDist C ≤ 1 := by
  rw [relativeMinHammingDist_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr Set.hammingMinDist_le_card) (Nat.cast_nonneg _)

/-- Relative minimum Hamming distance is zero for subsingleton codes. -/
theorem relativeMinHammingDist_eq_zero_of_subsingleton {ι α : Type*} [Fintype ι]
    [DecidableEq α] {C : Set (ι → α)} (hC : C.Subsingleton) :
    relativeMinHammingDist C = 0 := by
  rw [relativeMinHammingDist_def, Set.hammingMinDist_eq_zero_of_subsingleton hC, Nat.cast_zero,
    zero_div]

/-- Over a nonempty finite coordinate set `ι`, relative minimum Hamming distance is positive if and
only if the code contains at least two distinct codewords. -/
theorem relativeMinHammingDist_pos_iff {ι α : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq α] {C : Set (ι → α)} :
    0 < relativeMinHammingDist C ↔ C.Nontrivial := by
  rw [relativeMinHammingDist_def, div_pos_iff_of_pos_right
    (Nat.cast_pos.mpr Fintype.card_pos), Nat.cast_pos, Set.hammingMinDist_pos_iff]

/-- The quaternary code rate $\frac{1}{n} \log_4 |C|$ of a DNA code `C : Set (DNAWord n)`
(taking value `0` when `n = 0` or `C = ∅`). -/
noncomputable def dnaCodeRate {n : ℕ} (C : Set (DNAWord n)) : ℝ :=
  Real.logb 4 (Nat.card C : ℝ) / (n : ℝ)

/-- Definitional expansion of `dnaCodeRate`. -/
theorem dnaCodeRate_def {n : ℕ} (C : Set (DNAWord n)) :
    dnaCodeRate C = Real.logb 4 (Nat.card C : ℝ) / (n : ℝ) := by
  rfl

@[simp]
theorem dnaCodeRate_empty (n : ℕ) :
    dnaCodeRate (∅ : Set (DNAWord n)) = 0 := by
  simp [dnaCodeRate_def]

@[simp]
theorem dnaCodeRate_zero (C : Set (DNAWord 0)) :
    dnaCodeRate C = 0 := by
  simp [dnaCodeRate_def]

/-- The quaternary DNA code rate is nonnegative. -/
theorem dnaCodeRate_nonneg {n : ℕ} (C : Set (DNAWord n)) :
    0 ≤ dnaCodeRate C := by
  rw [dnaCodeRate_def]
  rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
  · simp [h0]
  · exact div_nonneg (Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hpos))
      (Nat.cast_nonneg n)

/-- The quaternary DNA code rate is at most `1`. -/
theorem dnaCodeRate_le_one {n : ℕ} (C : Set (DNAWord n)) :
    dnaCodeRate C ≤ 1 := by
  rw [dnaCodeRate_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_one hn_pos]
    rcases Nat.eq_zero_or_pos (Nat.card C) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact Nat.cast_nonneg n
    · classical
      have hcard_le : Nat.card C ≤ 4 ^ n := by
        calc Nat.card C ≤ Nat.card (DNAWord n) :=
            Nat.card_le_card_of_injective _ Subtype.val_injective
          _ = 4 ^ n := by
            rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Nucleotide.card_eq]
      have hcast_le : (Nat.card C : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hcard_le
      calc Real.logb 4 (Nat.card C : ℝ)
          ≤ Real.logb 4 ((4 : ℝ) ^ n) :=
            Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hpos) hcast_le
        _ = (n : ℝ) := by
          rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Explicit formula for `dnaCodeRate C` when `Nat.card C = M`. -/
theorem dnaCodeRate_eq_of_card_eq {n : ℕ} {C : Set (DNAWord n)} {M : ℕ} (hM : Nat.card C = M) :
    dnaCodeRate C = Real.logb 4 (M : ℝ) / (n : ℝ) := by
  rw [dnaCodeRate_def, hM]

/-! ### 6. Non-vacuity and negative benchmark witnesses -/

private def witnessCodeWords : Finset (DNAWord 3) :=
  {![.C, .G, .A], ![.A, .G, .C], ![.G, .C, .T], ![.T, .C, .G]}

/-- Non-vacuity witness: the 4-word length-3 DNA code `{"CGA", "AGC", "GCT", "TCG"}` has size `4`,
minimum Hamming distance `2`, satisfies the homopolymer 2-run-length, constant GC-content `2`,
reversible, and reversible-complement constraints simultaneously, with rate `1 / 3` and relative
minimum Hamming distance `2 / 3`. -/
theorem exists_dnaCode_all_constraints :
    ∃ C : Set (DNAWord 3),
      Nat.card C = 4 ∧
      Set.hammingMinDist C = 2 ∧
      SatisfiesHomopolymerConstraint C 2 ∧
      SatisfiesGCContentConstraint C 2 ∧
      SatisfiesReversibleConstraint C ∧
      SatisfiesRevComplConstraint C ∧
      dnaCodeRate C = 1 / 3 ∧
      relativeMinHammingDist C = 2 / 3 := by
  let C : Set (DNAWord 3) := (witnessCodeWords : Set (DNAWord 3))
  have hF_card : witnessCodeWords.card = 4 := by decide
  have hC_card : Nat.card C = 4 := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hF_card]
  have hrev_closed : ∀ c ∈ C, dnaRev c ∈ C := by
    intro c hc
    have hcF : c ∈ witnessCodeWords := Finset.mem_coe.1 hc
    rw [Finset.mem_coe]
    revert c hcF
    decide
  have hcompl_closed : ∀ c ∈ C, dnaCompl c ∈ C := by
    intro c hc
    have hcF : c ∈ witnessCodeWords := Finset.mem_coe.1 hc
    rw [Finset.mem_coe]
    revert c hcF
    decide
  have hgc : SatisfiesGCContentConstraint C 2 := by
    intro c hc
    have hcF : c ∈ witnessCodeWords := Finset.mem_coe.1 hc
    revert c hcF
    decide
  have hhomo : SatisfiesHomopolymerConstraint C 2 := by
    intro c hc
    rw [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]
    have hcF : c ∈ witnessCodeWords := Finset.mem_coe.1 hc
    revert c hcF
    decide
  have hmin : Set.hammingMinDist C = 2 := by
    let w₁ : DNAWord 3 := ![.C, .G, .A]
    let w₂ : DNAWord 3 := ![.A, .G, .C]
    have hw1 : w₁ ∈ C := by decide
    have hw2 : w₂ ∈ C := by decide
    have hw12_ne : w₁ ≠ w₂ := by decide
    have hw12_dist : hammingDist w₁ w₂ = 2 := by decide
    apply le_antisymm
    · exact hw12_dist ▸ Set.hammingMinDist_le hw1 hw2 hw12_ne
    · refine (Set.le_hammingMinDist_iff ⟨w₁, hw1, w₂, hw2, hw12_ne⟩).2 ?_
      intro c₁ hc₁ c₂ hc₂ hne
      have hc₁F : c₁ ∈ witnessCodeWords := Finset.mem_coe.1 hc₁
      have hc₂F : c₂ ∈ witnessCodeWords := Finset.mem_coe.1 hc₂
      simp only [witnessCodeWords, Finset.mem_insert, Finset.mem_singleton] at hc₁F hc₂F
      rcases hc₁F with rfl | rfl | rfl | rfl <;>
        rcases hc₂F with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
  refine ⟨C, hC_card, hmin, hhomo, hgc,
    satisfiesReversibleConstraint_of_closed hrev_closed,
    satisfiesRevComplConstraint_of_rev_and_compl_closed hrev_closed hcompl_closed, ?_, ?_⟩
  · rw [dnaCodeRate_eq_of_card_eq hC_card]
    have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4, Real.logb_self_eq_one (by norm_num)]
    norm_num
  · rw [relativeMinHammingDist_def, hmin, Fintype.card_fin]
    norm_num

/-- Negative witness: the length-5 DNA sequence `CAAAA` has a homopolymer run of length `4`, and
therefore fails `HomopolymerFreeAbove · 3`. -/
theorem exists_homopolymerRun_witness :
    ∃ c : DNAWord 5, HasHomopolymerRun c 4 ∧ ¬ HomopolymerFreeAbove c 3 := by
  let c : DNAWord 5 := ![.C, .A, .A, .A, .A]
  refine ⟨c, by decide, ?_⟩
  rw [homopolymerFreeAbove_iff_not_hasHomopolymerRun_succ]
  exact not_not.mpr (by decide)

end InformationTheory.Coding
