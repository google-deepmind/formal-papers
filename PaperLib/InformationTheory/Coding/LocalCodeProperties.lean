/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Local Coordinate-Wise Linear (LCL) Code Properties and Random Code Thresholds

This module develops local coordinate-wise linear (`b`-LCL) properties of error-correcting codes,
proves the Levi–Mosheiff–Shagrithaya `(L + 1)`-LCL characterization of non-list-recoverability and
its combinatorial profile-family cardinality bound, defines the uniform random linear code
(`rlcProb`) and random Reed–Solomon code (`randomRSProb`, sampling evaluation points uniformly with
replacement from `Fin n → F`) probability distributions, and states threshold and reduction
predicates (`LmsRlcThresholdSpec`, `LmsRlcThresholdHypothesis`, `LmsRsReductionHypothesis`)
together with elementary algebraic consequences.

## Main definitions

* `InformationTheory.LocalProfile`, `InformationTheory.MemLocalProfile`,
  `InformationTheory.CodeContainsLocalProfile`, `InformationTheory.lclCodeProperty`:
  `b`-local linear profiles `ι → Submodule F (Fin b → F)` and `b`-local coordinate-wise linear
  (LCL) code properties.
* `InformationTheory.listRecoveryLocalProfile`, `InformationTheory.listRecoveryLocalProfileFamily`:
  the `(L + 1)`-local profile family characterizing the complement of `(ρ, ℓ, L)`-list-recovery.
* `InformationTheory.rlcProb`, `InformationTheory.randomRSProb`: uniform random linear code
  probability distribution and random Reed–Solomon code probability distribution (sampling
  evaluation points uniformly with replacement from `Fin n → F`).
* `InformationTheory.LmsRlcThresholdSpec`, `InformationTheory.LmsRlcThresholdHypothesis`,
  `InformationTheory.LmsRsReductionHypothesis`: threshold and reduction predicates for
  local coordinate-wise linear code properties (Levi, Mosheiff, and Shagrithaya, 2024).

## Main results

* `InformationTheory.CodeContainsLocalProfile.mono`, `InformationTheory.lclCodeProperty_mono_code`:
  monotonicity of `b`-LCL code properties with respect to code inclusion.
* `InformationTheory.ncard_listRecoveryLocalProfileFamily_le`: combinatorial cardinality bound
  `((Fintype.card ι).choose m) ^ (L + 1) * ℓ ^ (Fintype.card ι * (L + 1))`.
* `InformationTheory.mem_lclCodeProperty_listRecoveryLocalProfileFamily_iff`: `(L + 1)`-LCL
  characterization of non-list-recoverability.
* `InformationTheory.rlcProb_nonneg`, `InformationTheory.rlcProb_le_one`,
  `InformationTheory.rlcProb_not`, `InformationTheory.rlcProb_mono`,
  `InformationTheory.rlcProb_or_le`, `InformationTheory.one_sub_le_rlcProb_and`,
  `InformationTheory.randomRSProb_nonneg`, `InformationTheory.randomRSProb_le_one`,
  `InformationTheory.randomRSProb_not`, `InformationTheory.randomRSProb_mono`,
  `InformationTheory.randomRSProb_or_le`: probability laws for `rlcProb` and `randomRSProb`.
* `InformationTheory.lms_rlc_threshold_part3_of_part2`,
  `InformationTheory.rate_lt_add_of_lmsRlcThresholdSpec`: elementary threshold consequences.

## References

* M. Levi, J. Mosheiff, and N. Shagrithaya, *Random Reed–Solomon Codes and Random Linear Codes are
  Locally Equivalent*, 2024, Proposition 2.2, Theorem 3.1, and Theorem 3.10 (part 1).
* J. Mosheiff, N. Resch, N. Ron-Zewi, S. Silas, and M. Wootters, *LDPC codes achieve list
  decoding capacity*, FOCS 2020, IEEE, pp. 458–469, `doi:10.1109/FOCS46700.2020.00050`.
* O. Alrabiah, V. Guruswami, and R. Li, *Randomly punctured Reed–Solomon codes achieve
  list-decoding capacity over linear-sized fields*, STOC 2024, `doi:10.1145/3618260.3649634`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* Ray Li, Nikhil Shagrithaya, *Near-Optimal List-Recovery of Linear Code Families*,
  arXiv:2502.13877 (2025) (source licensed under CC BY 4.0).

## Tags

coding theory, local code properties, list recovery, random linear codes, Reed–Solomon codes
-/

public section

noncomputable section

open scoped Matrix

namespace InformationTheory

/-! ### Local coordinate-wise linear (LCL) code properties and list-recovery profiles -/

section LclProperties

/-- A **`b`-local linear profile** over a semiring `F` and coordinate set `ι` assigns to each
coordinate `i : ι` an `F`-submodule of `Fin b → F`. -/
abbrev LocalProfile (F : Type*) [Semiring F] (ι : Type*) (b : ℕ) : Type _ :=
  ι → Submodule F (Fin b → F)

variable {F ι : Type*} [Semiring F] {b : ℕ}

/-- A matrix `A : Matrix ι (Fin b) F` is **contained in** a `b`-local profile
`V : LocalProfile F ι b` if its `i`-th row `A i` belongs to `V i` for every `i : ι`. -/
def MemLocalProfile (A : Matrix ι (Fin b) F) (V : LocalProfile F ι b) : Prop :=
  ∀ i : ι, A i ∈ V i

/-- Explicit quantifier formula for `MemLocalProfile`. -/
theorem memLocalProfile_def (A : Matrix ι (Fin b) F) (V : LocalProfile F ι b) :
    MemLocalProfile A V = (∀ i : ι, A i ∈ V i) := (rfl)

/-- Unfolding equivalence for `MemLocalProfile`. -/
theorem memLocalProfile_iff {A : Matrix ι (Fin b) F} {V : LocalProfile F ι b} :
    MemLocalProfile A V ↔ ∀ i : ι, A i ∈ V i :=
  Iff.rfl

/-- A code `C : Set (ι → F)` **contains** a `b`-local profile `V : LocalProfile F ι b` if there
exists an `ι × Fin b` matrix `A` with pairwise distinct columns (`Function.Injective Aᵀ`) all
belonging to `C` (`∀ j, Aᵀ j ∈ C`) such that `MemLocalProfile A V`. -/
def CodeContainsLocalProfile (C : Set (ι → F)) (V : LocalProfile F ι b) : Prop :=
  ∃ A : Matrix ι (Fin b) F, Function.Injective Aᵀ ∧ (∀ j : Fin b, Aᵀ j ∈ C) ∧ MemLocalProfile A V

/-- Explicit existential formula for `CodeContainsLocalProfile`. -/
theorem codeContainsLocalProfile_def (C : Set (ι → F)) (V : LocalProfile F ι b) :
    CodeContainsLocalProfile C V =
      (∃ A : Matrix ι (Fin b) F,
        Function.Injective Aᵀ ∧ (∀ j : Fin b, Aᵀ j ∈ C) ∧ MemLocalProfile A V) := (rfl)

/-- Unfolding equivalence for `CodeContainsLocalProfile`. -/
theorem codeContainsLocalProfile_iff {C : Set (ι → F)} {V : LocalProfile F ι b} :
    CodeContainsLocalProfile C V ↔
      ∃ A : Matrix ι (Fin b) F,
        Function.Injective Aᵀ ∧ (∀ j : Fin b, Aᵀ j ∈ C) ∧ MemLocalProfile A V :=
  Iff.rfl

/-- Containment of a local profile is monotone increasing in the code `C`. -/
theorem CodeContainsLocalProfile.mono {C₁ C₂ : Set (ι → F)} {V : LocalProfile F ι b}
    (h : CodeContainsLocalProfile C₁ V) (hC : C₁ ⊆ C₂) :
    CodeContainsLocalProfile C₂ V := by
  rcases h with ⟨A, hinj, hcol, hmem⟩
  exact ⟨A, hinj, fun j ↦ hC (hcol j), hmem⟩

/-- The **`b`-local coordinate-wise linear (`b`-LCL) code property** generated by a family
`ℱ : Set (LocalProfile F ι b)` of `b`-local profiles, consisting of all codes `C : Set (ι → F)`
that contain at least one profile `V ∈ ℱ`. -/
def lclCodeProperty (ℱ : Set (LocalProfile F ι b)) : Set (Set (ι → F)) :=
  {C : Set (ι → F) | ∃ V ∈ ℱ, CodeContainsLocalProfile C V}

/-- Explicit set comprehension formula for `lclCodeProperty`. -/
theorem lclCodeProperty_def (ℱ : Set (LocalProfile F ι b)) :
    lclCodeProperty ℱ = {C : Set (ι → F) | ∃ V ∈ ℱ, CodeContainsLocalProfile C V} := (rfl)

/-- A code `C` belongs to `lclCodeProperty ℱ` if and only if it contains some profile `V ∈ ℱ`. -/
theorem mem_lclCodeProperty {ℱ : Set (LocalProfile F ι b)} {C : Set (ι → F)} :
    C ∈ lclCodeProperty ℱ ↔ ∃ V ∈ ℱ, CodeContainsLocalProfile C V :=
  Iff.rfl

/-- Every `b`-LCL code property is monotone increasing with respect to code inclusion `C₁ ⊆ C₂`. -/
theorem lclCodeProperty_mono_code {ℱ : Set (LocalProfile F ι b)} {C₁ C₂ : Set (ι → F)}
    (h : C₁ ∈ lclCodeProperty ℱ) (hC : C₁ ⊆ C₂) :
    C₂ ∈ lclCodeProperty ℱ := by
  rcases h with ⟨V, hV, hCV⟩
  exact ⟨V, hV, hCV.mono hC⟩

variable (F) in
/-- The **list-recovery complement `(L + 1)`-local profile** `listRecoveryLocalProfile F s M`
associated to an `(L + 1)`-tuple of coordinate subsets `s : Fin (L + 1) → Finset ι` and an
index-assignment matrix `M : Matrix ι (Fin (L + 1)) (Fin ℓ)`, defined at coordinate `i : ι` by the
linear equality constraints `r j = r k` whenever `i ∈ s j`, `i ∈ s k`, and `M i j = M i k`. -/
def listRecoveryLocalProfile {ℓ L : ℕ}
    (s : Fin (L + 1) → Finset ι) (M : Matrix ι (Fin (L + 1)) (Fin ℓ)) :
    LocalProfile F ι (L + 1) :=
  fun i : ι ↦
    { carrier := {r : Fin (L + 1) → F |
        ∀ j k : Fin (L + 1), i ∈ s j → i ∈ s k → M i j = M i k → r j = r k}
      zero_mem' := fun _ _ _ _ _ ↦ rfl
      add_mem' := fun {a b} ha hb j k hj hk hM ↦ by
        simp only [Pi.add_apply, ha j k hj hk hM, hb j k hj hk hM]
      smul_mem' := fun c {a} ha j k hj hk hM ↦ by
        simp only [Pi.smul_apply, ha j k hj hk hM] }

/-- Membership in `listRecoveryLocalProfile F s M i` at coordinate `i : ι`. -/
theorem mem_listRecoveryLocalProfile_apply {ℓ L : ℕ}
    {s : Fin (L + 1) → Finset ι} {M : Matrix ι (Fin (L + 1)) (Fin ℓ)}
    {i : ι} {r : Fin (L + 1) → F} :
    r ∈ listRecoveryLocalProfile F s M i ↔
      ∀ j k : Fin (L + 1), i ∈ s j → i ∈ s k → M i j = M i k → r j = r k :=
  Iff.rfl

variable (F ι) in
/-- The **family of `(L + 1)`-local profiles for the complement of `(ρ, ℓ, L)`-list-recovery** at
agreement threshold `m : ℕ`, consisting of all profiles `listRecoveryLocalProfile F s M` where each
coordinate subset `s j` (`j : Fin (L + 1)`) has exact cardinality `m`. -/
def listRecoveryLocalProfileFamily (m ℓ L : ℕ) :
    Set (LocalProfile F ι (L + 1)) :=
  {V | ∃ (s : Fin (L + 1) → Finset ι) (M : Matrix ι (Fin (L + 1)) (Fin ℓ)),
    (∀ j : Fin (L + 1), (s j).card = m) ∧ V = listRecoveryLocalProfile F s M}

variable (F ι) in
/-- Explicit set comprehension formula for `listRecoveryLocalProfileFamily`. -/
theorem listRecoveryLocalProfileFamily_def (m ℓ L : ℕ) :
    listRecoveryLocalProfileFamily F ι m ℓ L =
      {V | ∃ (s : Fin (L + 1) → Finset ι) (M : Matrix ι (Fin (L + 1)) (Fin ℓ)),
        (∀ j : Fin (L + 1), (s j).card = m) ∧ V = listRecoveryLocalProfile F s M} := (rfl)

/-- Unfolding equivalence for membership in `listRecoveryLocalProfileFamily`. -/
theorem mem_listRecoveryLocalProfileFamily {m ℓ L : ℕ} {V : LocalProfile F ι (L + 1)} :
    V ∈ listRecoveryLocalProfileFamily F ι m ℓ L ↔
      ∃ (s : Fin (L + 1) → Finset ι) (M : Matrix ι (Fin (L + 1)) (Fin ℓ)),
        (∀ j : Fin (L + 1), (s j).card = m) ∧ V = listRecoveryLocalProfile F s M :=
  Iff.rfl

variable (F ι) in
/-- **Combinatorial Cardinality Bound for the List-Recovery Profile Family**: the number of
`(L + 1)`-local profiles in `listRecoveryLocalProfileFamily F ι m ℓ L` is at most
`((Fintype.card ι).choose m) ^ (L + 1) * ℓ ^ (Fintype.card ι * (L + 1))`. -/
theorem ncard_listRecoveryLocalProfileFamily_le [Fintype ι] (m ℓ L : ℕ) :
    (listRecoveryLocalProfileFamily F ι m ℓ L).ncard ≤
      ((Fintype.card ι).choose m) ^ (L + 1) * ℓ ^ (Fintype.card ι * (L + 1)) := by
  classical
  let Sfin : Finset (Fin (L + 1) → Finset ι) :=
    Fintype.piFinset fun _ : Fin (L + 1) ↦ Finset.powersetCard m (Finset.univ : Finset ι)
  let Mfin : Finset (Matrix ι (Fin (L + 1)) (Fin ℓ)) := Finset.univ
  let Pfin : Finset (LocalProfile F ι (L + 1)) :=
    (Sfin ×ˢ Mfin).image fun p ↦ listRecoveryLocalProfile F p.1 p.2
  have hsub :
      listRecoveryLocalProfileFamily F ι m ℓ L ⊆
        (Pfin : Set (LocalProfile F ι (L + 1))) := by
    rintro V ⟨s, M, hs, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨(s, M), Finset.mem_product.mpr ⟨?_, Finset.mem_univ M⟩, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ (s j), hs j⟩
  have hle1 : (listRecoveryLocalProfileFamily F ι m ℓ L).ncard ≤ Pfin.card :=
    (Set.ncard_le_ncard hsub Pfin.finite_toSet).trans_eq (Set.ncard_coe_finset Pfin)
  have hle2 : Pfin.card ≤ Sfin.card * Mfin.card :=
    Finset.card_image_le.trans (Finset.card_product Sfin Mfin).le
  have hS_card : Sfin.card = ((Fintype.card ι).choose m) ^ (L + 1) := by
    simp [Sfin, Fintype.card_piFinset, Finset.card_powersetCard]
  have hM_card : Mfin.card = ℓ ^ (Fintype.card ι * (L + 1)) := by
    change Fintype.card (ι → Fin (L + 1) → Fin ℓ) = ℓ ^ (Fintype.card ι * (L + 1))
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  exact hle1.trans (hle2.trans_eq (by rw [hS_card, hM_card]))

/-- **LCL Characterization of Non-List-Recoverability** (Levi–Mosheiff–Shagrithaya 2024,
Proposition 2.2): for a finite alphabet `F` with `1 ≤ ℓ ≤ Fintype.card F`, a finite coordinate
set `ι`, and `m = ⌈(1 - ρ) * Fintype.card ι⌉₊`, a code `C : Set (ι → F)` belongs to
`lclCodeProperty (listRecoveryLocalProfileFamily F ι m ℓ L)` if and only if `C` is not
`(ρ, ℓ, L)`-list-recoverable. -/
theorem mem_lclCodeProperty_listRecoveryLocalProfileFamily_iff
    [Fintype F] [DecidableEq F] [Fintype ι]
    {C : Set (ι → F)} {ρ : ℝ} {m ℓ L : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓF : ℓ ≤ Fintype.card F) (hm : m = ⌈(1 - ρ) * (Fintype.card ι : ℝ)⌉₊) :
    C ∈ lclCodeProperty (listRecoveryLocalProfileFamily F ι m ℓ L) ↔
      ¬ IsListRecoverable C ρ ℓ L := by
  classical
  have hball_iff : ∀ (S : ι → Finset F) (x : ι → F),
      x ∈ listRecoveryBall ρ S ↔ m ≤ (agreementFinset x S).card := by
    intro S x
    rw [mem_listRecoveryBall, hm, Nat.ceil_le]
  constructor
  · -- Step 1: Forward direction — extract an `ℓ`-list tuple `S` from an `(L + 1)`-LCL witness.
    rintro ⟨V, ⟨s, M, hs, rfl⟩, A, hinj, hcol, hmem⟩ hrec
    have hexS :
        ∀ i : ι, ∃ Si : Finset F, Si.card = ℓ ∧
          ∀ j : Fin (L + 1), i ∈ s j → A i j ∈ Si := by
      intro i
      let g : Fin ℓ → F := fun r ↦
        if h : ∃ j : Fin (L + 1), i ∈ s j ∧ M i j = r then A i h.choose else A i 0
      have hg_card : (Finset.univ.image g).card ≤ ℓ :=
        Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      obtain ⟨Si, hsub, hcard⟩ := Finset.exists_superset_card_eq hg_card hℓF
      refine ⟨Si, hcard, fun j hj ↦ hsub ?_⟩
      rw [Finset.mem_image]
      refine ⟨M i j, Finset.mem_univ _, ?_⟩
      have hex : ∃ k : Fin (L + 1), i ∈ s k ∧ M i k = M i j := ⟨j, hj, rfl⟩
      have hspec := hex.choose_spec
      have hrow :=
        mem_listRecoveryLocalProfile_apply.mp (hmem i) hex.choose j hspec.1 hj hspec.2
      exact (by simp only [g, hex, ↓reduceDIte] : g (M i j) = A i hex.choose).trans hrow
    choose S hScard hSin using hexS
    have hmem_inter : ∀ j : Fin (L + 1), Aᵀ j ∈ C ∩ listRecoveryBall ρ S := by
      intro j
      refine ⟨hcol j, (hball_iff S (Aᵀ j)).mpr ?_⟩
      rw [← hs j]
      refine Finset.card_le_card fun i hi ↦ ?_
      rw [mem_agreementFinset]
      exact hSin i j hi
    have hrange_sub : Set.range Aᵀ ⊆ C ∩ listRecoveryBall ρ S := by
      rintro _ ⟨j, rfl⟩
      exact hmem_inter j
    have hcard_range : (Set.range Aᵀ).ncard = L + 1 := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hle_L : (C ∩ listRecoveryBall ρ S).ncard ≤ L :=
      isListRecoverable_iff_ncard.mp hrec S hScard
    have hge_L1 : L + 1 ≤ (C ∩ listRecoveryBall ρ S).ncard := by
      rw [← hcard_range]
      exact Set.ncard_le_ncard hrange_sub (Set.toFinite _)
    omega
  · -- Step 2: Converse direction — build a local profile `(s, M)` from `L + 1` colliding codewords.
    intro hnot
    rw [isListRecoverable_iff_ncard] at hnot
    push Not at hnot
    obtain ⟨S, hScard, hgt⟩ := hnot
    have hfin : (C ∩ listRecoveryBall ρ S).Finite := Set.toFinite _
    let Bfin : Finset (ι → F) := hfin.toFinset
    have hBcard : L + 1 ≤ Bfin.card := by
      have : (C ∩ listRecoveryBall ρ S).ncard = Bfin.card := Set.ncard_eq_toFinset_card _ hfin
      omega
    obtain ⟨T, hTB, hTcard⟩ := Finset.exists_subset_card_eq hBcard
    let eT : Fin (L + 1) ≃ T := (T.equivFinOfCardEq hTcard).symm
    let A : Matrix ι (Fin (L + 1)) F := fun i j ↦ (eT j : ι → F) i
    have hinj : Function.Injective Aᵀ := by
      intro j k hjk
      apply eT.injective
      ext i
      exact congr_fun hjk i
    have hAT_mem : ∀ j : Fin (L + 1), Aᵀ j ∈ C ∩ listRecoveryBall ρ S := by
      intro j
      have h1 : (eT j : ι → F) ∈ Bfin := hTB (eT j).property
      exact (Set.Finite.mem_toFinset hfin).mp h1
    have hcol : ∀ j : Fin (L + 1), Aᵀ j ∈ C := fun j ↦ (hAT_mem j).1
    have hexs : ∀ j : Fin (L + 1),
        ∃ sj : Finset ι, sj ⊆ agreementFinset (Aᵀ j) S ∧ sj.card = m := by
      intro j
      exact Finset.exists_subset_card_eq ((hball_iff S (Aᵀ j)).mp (hAT_mem j).2)
    choose s hs_sub hs_card using hexs
    let eS : ∀ i : ι, S i ≃ Fin ℓ := fun i ↦ (S i).equivFinOfCardEq (hScard i)
    let r₀ : Fin ℓ := ⟨0, hℓ1⟩
    let M : Matrix ι (Fin (L + 1)) (Fin ℓ) := fun i j ↦
      if h : A i j ∈ S i then eS i ⟨A i j, h⟩ else r₀
    refine ⟨listRecoveryLocalProfile F s M, ⟨s, M, hs_card, rfl⟩, A, hinj, hcol, ?_⟩
    intro i
    rw [mem_listRecoveryLocalProfile_apply]
    intro j k hj hk hM
    have hAj : A i j ∈ S i := mem_agreementFinset.mp (hs_sub j hj)
    have hAk : A i k ∈ S i := mem_agreementFinset.mp (hs_sub k hk)
    have hMj : M i j = eS i ⟨A i j, hAj⟩ := by simp only [M, hAj, ↓reduceDIte]
    have hMk : M i k = eS i ⟨A i k, hAk⟩ := by simp only [M, hAk, ↓reduceDIte]
    have hM' : eS i ⟨A i j, hAj⟩ = eS i ⟨A i k, hAk⟩ :=
      hMj.symm.trans (hM.trans hMk)
    exact congr_arg Subtype.val ((eS i).injective hM')

end LclProperties

/-! ### Uniform random linear / Reed–Solomon code probabilities and LCL threshold hypotheses -/

section RandomCodesAndThresholds

variable (F : Type*) [Field F] [Fintype F]

private def uniformFinProb (Ω : Type*) [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

private lemma uniformFinProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    0 ≤ uniformFinProb Ω P := by
  classical
  unfold uniformFinProb
  positivity

private lemma uniformFinProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformFinProb Ω P ≤ 1 := by
  classical
  unfold uniformFinProb
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

private lemma uniformFinProb_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    uniformFinProb Ω (fun ω ↦ ¬ P ω) = 1 - uniformFinProb Ω P := by
  classical
  unfold uniformFinProb
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpart := Finset.card_filter_add_card_filter_not P (s := (Finset.univ : Finset Ω))
  rw [Finset.card_univ] at hpart
  have hpartR :
      (((Finset.univ : Finset Ω).filter P).card : ℝ) +
        (((Finset.univ : Finset Ω).filter fun ω : Ω ↦ ¬ P ω).card : ℝ) =
        (Fintype.card Ω : ℝ) := by
    exact_mod_cast hpart
  rw [eq_sub_iff_add_eq, ← add_div, add_comm]
  have hdiv :
      ((((Finset.univ : Finset Ω).filter P).card : ℝ) +
        (((Finset.univ : Finset Ω).filter fun ω : Ω ↦ ¬ P ω).card : ℝ)) /
        (Fintype.card Ω : ℝ) = 1 := by
    rw [hpartR, div_self hpos]
  convert hdiv

private lemma uniformFinProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (hPQ : ∀ ω, P ω → Q ω) :
    uniformFinProb Ω P ≤ uniformFinProb Ω Q := by
  classical
  unfold uniformFinProb
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
  refine Finset.card_le_card fun ω hω ↦ ?_
  rw [Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, hPQ ω hω.2⟩

private lemma uniformFinProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop) :
    uniformFinProb Ω (fun ω ↦ P ω ∨ Q ω) ≤ uniformFinProb Ω P + uniformFinProb Ω Q := by
  classical
  unfold uniformFinProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub :
      (Finset.univ : Finset Ω).filter (fun ω : Ω ↦ P ω ∨ Q ω) ⊆
        (Finset.univ : Finset Ω).filter P ∪ (Finset.univ : Finset Ω).filter Q := by
    intro ω hω
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω
  have hle :
      (((Finset.univ : Finset Ω).filter (fun ω : Ω ↦ P ω ∨ Q ω)).card : ℝ) ≤
        (((Finset.univ : Finset Ω).filter P).card : ℝ) +
          (((Finset.univ : Finset Ω).filter Q).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  convert hle

/-- **Random Linear Code (RLC) probability**: the uniform probability over all generator matrices
`G : Matrix (Fin k) (Fin n) F` that the generated code `G.generatedBy` satisfies `P`. -/
def rlcProb (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) : ℝ :=
  uniformFinProb (Matrix (Fin k) (Fin n) F) fun G ↦ P G.generatedBy

/-- Explicit counting-ratio formula for `rlcProb`. -/
theorem rlcProb_def (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) [DecidablePred P] :
    rlcProb F n k P =
      ((Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy).card : ℝ) /
        (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by
  unfold rlcProb uniformFinProb
  congr!

/-- `rlcProb F n k P` is nonnegative. -/
theorem rlcProb_nonneg (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    0 ≤ rlcProb F n k P :=
  uniformFinProb_nonneg (fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy)

/-- `rlcProb F n k P` is at most `1`. -/
theorem rlcProb_le_one (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k P ≤ 1 :=
  uniformFinProb_le_one (fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy)

/-- Complement law for `rlcProb`: `Pr[¬ P(C)] = 1 - Pr[P(C)]`. -/
theorem rlcProb_not (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k (fun C ↦ ¬ P C) = 1 - rlcProb F n k P :=
  uniformFinProb_not (fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy)

/-- Monotonicity of `rlcProb` with respect to implication `∀ C, P C → Q C`. -/
theorem rlcProb_mono {n k : ℕ} {P Q : TauCeti.LinearCode F (Fin n) → Prop}
    (hPQ : ∀ C, P C → Q C) :
    rlcProb F n k P ≤ rlcProb F n k Q :=
  uniformFinProb_mono fun G ↦ hPQ G.generatedBy

/-- Union bound for `rlcProb`: `Pr[P(C) ∨ Q(C)] ≤ Pr[P(C)] + Pr[Q(C)]`. -/
theorem rlcProb_or_le (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    rlcProb F n k (fun C ↦ P C ∨ Q C) ≤ rlcProb F n k P + rlcProb F n k Q :=
  uniformFinProb_or_le
    (fun G : Matrix (Fin k) (Fin n) F ↦ P G.generatedBy)
    (fun G : Matrix (Fin k) (Fin n) F ↦ Q G.generatedBy)

/-- Intersection lower bound for `rlcProb`:
`1 - Pr[¬ P(C)] - Pr[¬ Q(C)] ≤ Pr[P(C) ∧ Q(C)]`. -/
theorem one_sub_le_rlcProb_and (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    1 - rlcProb F n k (fun C ↦ ¬ P C) - rlcProb F n k (fun C ↦ ¬ Q C) ≤
      rlcProb F n k (fun C ↦ P C ∧ Q C) := by
  have hcomp :
      1 - rlcProb F n k (fun C ↦ P C ∧ Q C) = rlcProb F n k (fun C ↦ ¬ (P C ∧ Q C)) :=
    (rlcProb_not F n k (fun C ↦ P C ∧ Q C)).symm
  have hmono :
      rlcProb F n k (fun C ↦ ¬ (P C ∧ Q C)) ≤
        rlcProb F n k (fun C ↦ ¬ P C ∨ ¬ Q C) :=
    rlcProb_mono F fun _ h ↦ not_and_or.mp h
  have hor := rlcProb_or_le F n k (fun C ↦ ¬ P C) (fun C ↦ ¬ Q C)
  linarith

/-- **Random Reed–Solomon (RS) code probability**: the uniform probability over all
evaluation-point tuples `α : Fin n → F` (sampled with replacement, not restricted to
distinct evaluation points) that `TauCeti.reedSolomonCode α k` satisfies `P`. -/
def randomRSProb (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) : ℝ :=
  uniformFinProb (Fin n → F) fun α ↦ P (TauCeti.reedSolomonCode α k)

/-- Explicit counting-ratio formula for `randomRSProb`. -/
theorem randomRSProb_def (n k : ℕ)
    (P : TauCeti.LinearCode F (Fin n) → Prop) [DecidablePred P] :
    randomRSProb F n k P =
      ((Finset.univ.filter fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k)).card : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) := by
  unfold randomRSProb uniformFinProb
  congr!

/-- `randomRSProb F n k P` is nonnegative. -/
theorem randomRSProb_nonneg (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    0 ≤ randomRSProb F n k P :=
  uniformFinProb_nonneg (fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k))

/-- `randomRSProb F n k P` is at most `1`. -/
theorem randomRSProb_le_one (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k P ≤ 1 :=
  uniformFinProb_le_one (fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k))

/-- Complement law for `randomRSProb`: `Pr[¬ P(C)] = 1 - Pr[P(C)]`. -/
theorem randomRSProb_not (n k : ℕ) (P : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k (fun C ↦ ¬ P C) = 1 - randomRSProb F n k P :=
  uniformFinProb_not (fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k))

/-- Monotonicity of `randomRSProb` with respect to implication `∀ C, P C → Q C`. -/
theorem randomRSProb_mono {n k : ℕ} {P Q : TauCeti.LinearCode F (Fin n) → Prop}
    (hPQ : ∀ C, P C → Q C) :
    randomRSProb F n k P ≤ randomRSProb F n k Q :=
  uniformFinProb_mono fun α ↦ hPQ (TauCeti.reedSolomonCode α k)

/-- Union bound for `randomRSProb`: `Pr[P(C) ∨ Q(C)] ≤ Pr[P(C)] + Pr[Q(C)]`. -/
theorem randomRSProb_or_le (n k : ℕ) (P Q : TauCeti.LinearCode F (Fin n) → Prop) :
    randomRSProb F n k (fun C ↦ P C ∨ Q C) ≤ randomRSProb F n k P + randomRSProb F n k Q :=
  uniformFinProb_or_le
    (fun α : Fin n → F ↦ P (TauCeti.reedSolomonCode α k))
    (fun α : Fin n → F ↦ Q (TauCeti.reedSolomonCode α k))

/-- **Random Linear Code LCL Threshold Specification** (Levi, Mosheiff, and Shagrithaya, *Random
Reed–Solomon Codes and Random Linear Codes are Locally Equivalent*, 2024, Theorem 3.1): `R_P` is
an RLC threshold rate for a `b`-local profile family `ℱ ⊆ LocalProfile F (Fin n) b` if for every
dimension `k ≤ n`, rate `R = k / n`, and `ε > 0`:
1. if `R ≥ R_P + ε`, then `Pr[C ∈ 𝒫(ℱ)] ≥ 1 - q ^ (-ε n + b ^ 2)`;
2. if `R ≤ R_P - ε`, then `Pr[C ∈ 𝒫(ℱ)] ≤ |ℱ| * q ^ (-ε n + b ^ 2)`;
3. if `R ≤ R_P - ε` and `q ≥ 2 ^ ((2 * log₂ |ℱ|) / (ε * n))`, then
   `Pr[C ∈ 𝒫(ℱ)] ≤ q ^ (-ε n / 2 + b ^ 2)`. -/
def LmsRlcThresholdSpec (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) (R_P : ℝ) : Prop :=
  (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R_P + ε ≤ R →
    1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2) ≤
      rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ)) ∧
  (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
    rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
      (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) ∧
  (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
    (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ) →
    rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
      (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2))

/-- Explicit conjunction formula for `LmsRlcThresholdSpec`. -/
theorem lmsRlcThresholdSpec_def (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) (R_P : ℝ) :
    LmsRlcThresholdSpec F n b ℱ R_P =
      ((∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R_P + ε ≤ R →
        1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2) ≤
          rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ) →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2))) := (rfl)

/-- Unfolding equivalence for `LmsRlcThresholdSpec`. -/
theorem lmsRlcThresholdSpec_iff {n b : ℕ}
    {ℱ : Set (LocalProfile F (Fin n) b)} {R_P : ℝ} :
    LmsRlcThresholdSpec F n b ℱ R_P ↔
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R_P + ε ≤ R →
        1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2) ≤
          rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) ∧
      (∀ (k : ℕ) (R ε : ℝ), k ≤ n → R = (k : ℝ) / (n : ℝ) → 0 < ε → R ≤ R_P - ε →
        (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ) →
        rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2)) :=
  Iff.rfl

/-- **Random Linear Code LCL Threshold Hypothesis** (Levi, Mosheiff, and Shagrithaya, *Random
Reed–Solomon Codes and Random Linear Codes are Locally Equivalent*, 2024, Theorem 3.1): existence
of a random linear code threshold rate `R_P` satisfying `LmsRlcThresholdSpec F n b ℱ R_P`. -/
def LmsRlcThresholdHypothesis (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) : Prop :=
  ∃ R_P : ℝ, LmsRlcThresholdSpec F n b ℱ R_P

/-- Explicit existential formula for `LmsRlcThresholdHypothesis`. -/
theorem lmsRlcThresholdHypothesis_def (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) :
    LmsRlcThresholdHypothesis F n b ℱ = (∃ R_P : ℝ, LmsRlcThresholdSpec F n b ℱ R_P) := (rfl)

/-- Unfolding equivalence for `LmsRlcThresholdHypothesis`. -/
theorem lmsRlcThresholdHypothesis_iff {n b : ℕ}
    {ℱ : Set (LocalProfile F (Fin n) b)} :
    LmsRlcThresholdHypothesis F n b ℱ ↔ ∃ R_P : ℝ, LmsRlcThresholdSpec F n b ℱ R_P :=
  Iff.rfl

variable {F}

/-- **Deduction of RLC Threshold Part (3) from Part (2)**: whenever `0 < n`,
`0 < ε`, `2 ^ ((2 * log₂ |ℱ|) / (ε * n)) ≤ q`, and `Pr[C ∈ 𝒫(ℱ)] ≤ |ℱ| * q ^ (-ε n + b ^ 2)`,
one has `Pr[C ∈ 𝒫(ℱ)] ≤ q ^ (-ε n / 2 + b ^ 2)`. -/
theorem lms_rlc_threshold_part3_of_part2
    {n k b : ℕ} {ℱ : Set (LocalProfile F (Fin n) b)} {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε)
    (hq : (2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) ≤ (Fintype.card F : ℝ))
    (hpart2 :
      rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
        (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) :
    rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
      (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2) := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rcases Nat.eq_zero_or_pos ℱ.ncard with hcard0 | hcard_pos
  · refine hpart2.trans ?_
    rw [hcard0, Nat.cast_zero, zero_mul]
    exact Real.rpow_nonneg hq_pos.le _
  · have hF_pos : (0 : ℝ) < (ℱ.ncard : ℝ) := Nat.cast_pos.mpr hcard_pos
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε hnR
    have hexp_pos : 0 < (ε * (n : ℝ)) / 2 := half_pos hεn
    have hpow_le :
        ((2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ)))) ^
            ((ε * (n : ℝ)) / 2) ≤
          (Fintype.card F : ℝ) ^ ((ε * (n : ℝ)) / 2) :=
      Real.rpow_le_rpow (by positivity) hq hexp_pos.le
    have hpow_eq :
        ((2 : ℝ) ^ ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ)))) ^
            ((ε * (n : ℝ)) / 2) =
          (ℱ.ncard : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      have hmul :
          ((2 * Real.logb 2 (ℱ.ncard : ℝ)) / (ε * (n : ℝ))) * ((ε * (n : ℝ)) / 2) =
            Real.logb 2 (ℱ.ncard : ℝ) := by
        have hne : ε * (n : ℝ) ≠ 0 := hεn.ne'
        field_simp [hne]
      rw [hmul, Real.rpow_logb (by norm_num) (by norm_num) hF_pos]
    have hF_le : (ℱ.ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ ((ε * (n : ℝ)) / 2) := by
      rwa [hpow_eq] at hpow_le
    refine hpart2.trans ?_
    calc
      (ℱ.ncard : ℝ) * (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)
          ≤ (Fintype.card F : ℝ) ^ ((ε * (n : ℝ)) / 2) *
              (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hF_le (Real.rpow_nonneg hq_pos.le _)
      _ = (Fintype.card F : ℝ) ^ (((ε * (n : ℝ)) / 2) + (-ε * (n : ℝ) + (b : ℝ) ^ 2)) := by
          rw [← Real.rpow_add hq_pos]
      _ = (Fintype.card F : ℝ) ^ (-(ε * (n : ℝ)) / 2 + (b : ℝ) ^ 2) := by
          congr 1
          ring

/-- Contrapositive of RLC Threshold Part (1): if `LmsRlcThresholdSpec F n b ℱ R_P` holds and
`Pr[C ∈ 𝒫(ℱ)] < 1 - q ^ (-ε n + b ^ 2)` for `k ≤ n`, `R = k / n`, and `ε > 0`, then
`R < R_P + ε`. -/
theorem rate_lt_add_of_lmsRlcThresholdSpec
    {n k b : ℕ} {ℱ : Set (LocalProfile F (Fin n) b)} {R_P R ε : ℝ}
    (hspec : LmsRlcThresholdSpec F n b ℱ R_P)
    (hk : k ≤ n) (hR : R = (k : ℝ) / (n : ℝ)) (hε : 0 < ε)
    (hprob :
      rlcProb F n k (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) <
        1 - (Fintype.card F : ℝ) ^ (-ε * (n : ℝ) + (b : ℝ) ^ 2)) :
    R < R_P + ε := by
  by_contra! hge
  exact not_le_of_gt hprob (hspec.1 k R ε hk hR hε hge)

variable (F)

/-- **Random Reed–Solomon LCL Threshold Transfer Hypothesis** (Levi, Mosheiff, and Shagrithaya,
*Random Reed–Solomon Codes and Random Linear Codes are Locally Equivalent*, 2024, Theorem 3.10
part 1): for a `b`-local profile family `ℱ` with random linear code threshold rate `R_P`, if
`0 < R' < 1`, `0 < ε'`, `q > R' n b`, `ε' n ≥ 2 b (b + 1)`, `R' ≤ R_P - ε'`, and
`(k' : ℝ) ≤ R' * n`, then a random Reed–Solomon code of degree bound `k'` over `F` satisfies
`𝒫(ℱ)` with probability at most
`(2 ^ b - 1) * (((4 b) ^ (4 b) * R' * n) / (ε' * q)) ^ ((ε' * n) / (2 * b)) * |ℱ|`. -/
def LmsRsReductionHypothesis (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) (R_P : ℝ) : Prop :=
  ∀ (k' : ℕ) (R' ε' : ℝ),
    0 < R' → R' < 1 → 0 < ε' →
    R' * (n : ℝ) * (b : ℝ) < (Fintype.card F : ℝ) →
    2 * (b : ℝ) * ((b : ℝ) + 1) ≤ ε' * (n : ℝ) →
    R' ≤ R_P - ε' →
    (k' : ℝ) ≤ R' * (n : ℝ) →
    randomRSProb F n k' (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
      ((2 : ℝ) ^ b - 1) *
        (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (Fintype.card F : ℝ))) ^
          ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
        (ℱ.ncard : ℝ)

/-- Explicit quantifier formula for `LmsRsReductionHypothesis`. -/
theorem lmsRsReductionHypothesis_def (n b : ℕ)
    (ℱ : Set (LocalProfile F (Fin n) b)) (R_P : ℝ) :
    LmsRsReductionHypothesis F n b ℱ R_P =
      (∀ (k' : ℕ) (R' ε' : ℝ),
        0 < R' → R' < 1 → 0 < ε' →
        R' * (n : ℝ) * (b : ℝ) < (Fintype.card F : ℝ) →
        2 * (b : ℝ) * ((b : ℝ) + 1) ≤ ε' * (n : ℝ) →
        R' ≤ R_P - ε' →
        (k' : ℝ) ≤ R' * (n : ℝ) →
        randomRSProb F n k'
          (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          ((2 : ℝ) ^ b - 1) *
            (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (Fintype.card F : ℝ))) ^
              ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
            (ℱ.ncard : ℝ)) := (rfl)

/-- Unfolding equivalence for `LmsRsReductionHypothesis`. -/
theorem lmsRsReductionHypothesis_iff {n b : ℕ}
    {ℱ : Set (LocalProfile F (Fin n) b)} {R_P : ℝ} :
    LmsRsReductionHypothesis F n b ℱ R_P ↔
      ∀ (k' : ℕ) (R' ε' : ℝ),
        0 < R' → R' < 1 → 0 < ε' →
        R' * (n : ℝ) * (b : ℝ) < (Fintype.card F : ℝ) →
        2 * (b : ℝ) * ((b : ℝ) + 1) ≤ ε' * (n : ℝ) →
        R' ≤ R_P - ε' →
        (k' : ℝ) ≤ R' * (n : ℝ) →
        randomRSProb F n k'
          (fun C ↦ (C : Set (Fin n → F)) ∈ lclCodeProperty ℱ) ≤
          ((2 : ℝ) ^ b - 1) *
            (((4 * (b : ℝ)) ^ (4 * b) * R' * (n : ℝ)) / (ε' * (Fintype.card F : ℝ))) ^
              ((ε' * (n : ℝ)) / (2 * (b : ℝ))) *
            (ℱ.ncard : ℝ) :=
  Iff.rfl

end RandomCodesAndThresholds

end InformationTheory
