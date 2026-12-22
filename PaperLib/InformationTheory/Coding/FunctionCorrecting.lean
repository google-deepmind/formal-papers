module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.InformationTheory.Coding.Systematic.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.InformationTheory.Hamming

/-!
# Function-Correcting Codes and Redundancy Bounds

Function-correcting codes (FCCs), introduced by Lenz, Bitar, Wachter-Zeh, and Yaakobi and
studied over finite fields by Ly and Soljanin, generalize systematic error-correcting codes from
full message recovery to function evaluation recovery: a systematic encoder
`c : (Fin k → F) → (Fin (k + r) → F)` is an `(f, t)`-function-correcting code for
`f : (Fin k → F) → Y` if any two messages `u₁, u₂` with `f u₁ ≠ f u₂` satisfy
`2 * t + 1 ≤ hammingDist (c u₁) (c u₂)`.

This module formalizes systematic encoders and their Hamming distance decomposition, `(f, t)`-FCCs
and unambiguous function recovery within Hamming radius `t`, optimal FCC redundancy
`optimalFCCRedundancy f t`, systematic and linear systematic ECC redundancies, transport invariance
under field and codomain equivalences, the general `2 * t` lower bound for nonconstant functions,
Reed–Solomon MDS achievability `optimalFCCRedundancy f t = 2 * t` in the large-field regime
`k + 2 * t ≤ Fintype.card F`, the canonical open conjecture predicate
`ModerateFieldFCCConjecture` for moderate finite fields `Fintype.card F < k + 2 * t`, and concrete
non-vacuity and separation witnesses over `ZMod 5` and `ZMod 2`.

## Main declarations

* `TauCeti.IsSystematicEncoder`, `TauCeti.redundancyPart`, `TauCeti.mkSystematicEncoder`,
  `TauCeti.IsSystematicEncoder.hammingDist_eq`: systematic encoders, redundancy extraction/append,
  injectivity, and additive Hamming distance splitting.
* `TauCeti.IsFunctionCorrectingCode`, `TauCeti.IsFunctionCorrectingCode.eq_of_hammingDist_le`,
  `TauCeti.exists_isFunctionCorrectingCode`: function-correcting codes, unambiguous function
  recovery from `≤ t` errors, and existence via `(2 * t + 1)`-fold repetition.
* `TauCeti.optimalFCCRedundancy`, `TauCeti.minSystematicECCRedundancy`,
  `TauCeti.IsLinearSystematicECC`, `TauCeti.minLinearSystematicECCRedundancy`: optimal FCC
  redundancy, systematic ECC redundancy, linear systematic ECC redundancy, comparison inequalities,
  injective/constant specializations, and `RingEquiv` transport invariance
  (`TauCeti.optimalFCCRedundancy_eq_of_ringEquiv`).
* `TauCeti.two_mul_le_optimalFCCRedundancy`,
  `TauCeti.minLinearSystematicECCRedundancy_eq_two_mul_of_le_card`,
  `TauCeti.optimalFCCRedundancy_eq_two_mul_of_le_card`: general `2 * t` redundancy lower bound and
  exact Reed–Solomon MDS achievability when `k + 2 * t ≤ Fintype.card F`.
* `TauCeti.ModerateFieldFCCConjecture`,
  `TauCeti.optimalFCCRedundancy_lt_of_moderateFieldFCCConjecture`: canonical open conjecture
  predicate (Ly–Soljanin 2025, Conjecture 1) and its universe-general transport theorem.
* `TauCeti.optimalFCCRedundancy_zmod_five`, `TauCeti.minLinearSystematicECCRedundancy_zmod_five`,
  `TauCeti.binaryProjFCCEncoder`, `TauCeti.optimalFCCRedundancy_zmod_two_proj`,
  `TauCeti.optimalFCCRedundancy_lt_minSystematicECCRedundancy_zmod_two`: concrete witnesses over
  `ZMod 5` and `ZMod 2` demonstrating large-field equality and binary strict separation.
-/

public section

namespace TauCeti

/-! ### Systematic encoders and Hamming distance additivity -/

section SystematicEncoders

/-- A map `c : (Fin k → F) → (Fin (k + r) → F)` is a **systematic encoder** if it copies each
message symbol `u i` unchanged into coordinate `Fin.castAdd r i`. -/
def IsSystematicEncoder {F : Type*} {k r : ℕ}
    (c : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  ∀ u (i : Fin k), c u (Fin.castAdd r i) = u i

/-- Defining criterion for a systematic encoder. -/
theorem isSystematicEncoder_def {F : Type*} {k r : ℕ}
    (c : (Fin k → F) → (Fin (k + r) → F)) :
    IsSystematicEncoder c ↔ ∀ u (i : Fin k), c u (Fin.castAdd r i) = u i :=
  Iff.rfl

/-- Every systematic encoder is injective. -/
theorem IsSystematicEncoder.injective {F : Type*} {k r : ℕ}
    {c : (Fin k → F) → (Fin (k + r) → F)} (hc : IsSystematicEncoder c) :
    Function.Injective c := by
  intro u₁ u₂ h
  ext i
  rw [← hc u₁ i, ← hc u₂ i, h]

/-- Evaluating a systematic encoder `c` on a message coordinate `Fin.castAdd r i` recovers
`u i`. -/
theorem IsSystematicEncoder.apply_castAdd {F : Type*} {k r : ℕ}
    {c : (Fin k → F) → (Fin (k + r) → F)} (hc : IsSystematicEncoder c)
    (u : Fin k → F) (i : Fin k) :
    c u (Fin.castAdd r i) = u i :=
  hc u i

/-- The **redundancy part** `redundancyPart c u : Fin r → F` of an encoder `c` extracts the `r`
redundancy coordinates `Fin.natAdd k j`. -/
def redundancyPart {F : Type*} {k r : ℕ}
    (c : (Fin k → F) → (Fin (k + r) → F)) (u : Fin k → F) (j : Fin r) : F :=
  c u (Fin.natAdd k j)

/-- Defining equation for `redundancyPart`. -/
theorem redundancyPart_def {F : Type*} {k r : ℕ}
    (c : (Fin k → F) → (Fin (k + r) → F)) (u : Fin k → F) (j : Fin r) :
    redundancyPart c u j = c u (Fin.natAdd k j) :=
  (rfl)

/-- Pointwise evaluation of `redundancyPart c u` at redundancy coordinate `j`. -/
@[simp, grind =]
theorem redundancyPart_apply {F : Type*} {k r : ℕ}
    (c : (Fin k → F) → (Fin (k + r) → F)) (u : Fin k → F) (j : Fin r) :
    redundancyPart c u j = c u (Fin.natAdd k j) :=
  (rfl)

/-- Constructs the systematic encoder `u ↦ Fin.append u (p u)` from a redundancy map
`p : (Fin k → F) → (Fin r → F)`. -/
def mkSystematicEncoder {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) (u : Fin k → F) : Fin (k + r) → F :=
  Fin.append u (p u)

/-- Defining equation for `mkSystematicEncoder`. -/
theorem mkSystematicEncoder_def {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) (u : Fin k → F) :
    mkSystematicEncoder p u = Fin.append u (p u) :=
  (rfl)

/-- Evaluating `mkSystematicEncoder p u` on a message coordinate `Fin.castAdd r i` returns
`u i`. -/
@[simp]
theorem mkSystematicEncoder_castAdd {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) (u : Fin k → F) (i : Fin k) :
    mkSystematicEncoder p u (Fin.castAdd r i) = u i := by
  simp [mkSystematicEncoder_def]

/-- Evaluating `mkSystematicEncoder p u` on a redundancy coordinate `Fin.natAdd k j` returns
`p u j`. -/
@[simp]
theorem mkSystematicEncoder_natAdd {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) (u : Fin k → F) (j : Fin r) :
    mkSystematicEncoder p u (Fin.natAdd k j) = p u j := by
  simp [mkSystematicEncoder_def]

/-- Every encoder built via `mkSystematicEncoder` is systematic. -/
theorem isSystematicEncoder_mkSystematicEncoder {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) :
    IsSystematicEncoder (mkSystematicEncoder p) := by
  intro u i
  simp

/-- Taking `redundancyPart` of `mkSystematicEncoder p` recovers `p`. -/
@[simp]
theorem redundancyPart_mkSystematicEncoder {F : Type*} {k r : ℕ}
    (p : (Fin k → F) → (Fin r → F)) :
    redundancyPart (mkSystematicEncoder p) = p := by
  ext u j
  simp

/-- For any systematic encoder `c`, the Hamming distance between `c u₁` and `c u₂` splits as the
sum of the message distance `hammingDist u₁ u₂` and the redundancy distance
`hammingDist (redundancyPart c u₁) (redundancyPart c u₂)`. -/
theorem IsSystematicEncoder.hammingDist_eq {F : Type*} [DecidableEq F] {k r : ℕ}
    {c : (Fin k → F) → (Fin (k + r) → F)} (hc : IsSystematicEncoder c) (u₁ u₂ : Fin k → F) :
    hammingDist (c u₁) (c u₂) =
      hammingDist u₁ u₂ + hammingDist (redundancyPart c u₁) (redundancyPart c u₂) := by
  have hcomp (u : Fin k → F) :
      c u ∘ finSumFinEquiv = Sum.elim u (redundancyPart c u) := by
    ext (i | j)
    · simp [hc u i]
    · simp [redundancyPart_apply]
  rw [← Equiv.hammingDist_comp finSumFinEquiv (c u₁) (c u₂), hcomp u₁, hcomp u₂,
    hammingDist_sumElim]

end SystematicEncoders

/-! ### Function-correcting codes and error recovery -/

section FunctionCorrectingCodes

/-- An **`(f, t)`-function-correcting code** is a systematic encoder
`c : (Fin k → F) → (Fin (k + r) → F)` such that `2 * t + 1 ≤ hammingDist (c u₁) (c u₂)` whenever
`f u₁ ≠ f u₂`. -/
def IsFunctionCorrectingCode {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoder c ∧
    ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂)

/-- Defining criterion for an `(f, t)`-function-correcting code. -/
theorem isFunctionCorrectingCode_def {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) :
    IsFunctionCorrectingCode f t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  Iff.rfl

/-- Equivalence characterization of `IsFunctionCorrectingCode`. -/
@[simp, grind =]
theorem isFunctionCorrectingCode_iff {F Y : Type*} [DecidableEq F] {k r : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)) :
    IsFunctionCorrectingCode f t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, f u₁ ≠ f u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  Iff.rfl

/-- Underlying systematic-encoder property of an `(f, t)`-function-correcting code. -/
theorem IsFunctionCorrectingCode.isSystematicEncoder {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) : IsSystematicEncoder c :=
  hc.1

/-- Minimum codeword separation for messages with distinct function values. -/
theorem IsFunctionCorrectingCode.dist_ge {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) {u₁ u₂ : Fin k → F} (hfu : f u₁ ≠ f u₂) :
    2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  hc.2 u₁ u₂ hfu

/-- **Unambiguous function recovery**: if `c` is an `(f, t)`-FCC and `y` lies within Hamming
distance `t` of both `c u₁` and `c u₂`, then `f u₁ = f u₂`. -/
theorem IsFunctionCorrectingCode.eq_of_hammingDist_le {F Y : Type*} [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) {y : Fin (k + r) → F} {u₁ u₂ : Fin k → F}
    (h₁ : hammingDist y (c u₁) ≤ t) (h₂ : hammingDist y (c u₂) ≤ t) :
    f u₁ = f u₂ := by
  by_contra hne
  have hdist := hc.dist_ge hne
  have htri : hammingDist (c u₁) (c u₂) ≤ hammingDist y (c u₁) + hammingDist y (c u₂) :=
    hammingDist_triangle_left (c u₁) (c u₂) y
  omega

/-- A **linear systematic `t`-error-correcting code** is an `F`-linear systematic encoder whose
distinct messages map to codewords at Hamming distance at least `2 * t + 1`. -/
def IsLinearSystematicECC {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (t : ℕ)
    (c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)) : Prop :=
  IsSystematicEncoder c ∧
    ∀ u₁ u₂ : Fin k → F, u₁ ≠ u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂)

/-- Defining criterion for a linear systematic `t`-error-correcting code. -/
theorem isLinearSystematicECC_def {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (t : ℕ)
    (c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)) :
    IsLinearSystematicECC t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, u₁ ≠ u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  Iff.rfl

/-- Equivalence characterization of `IsLinearSystematicECC`. -/
@[simp, grind =]
theorem isLinearSystematicECC_iff {F : Type*} [Field F] [DecidableEq F] {k r : ℕ} (t : ℕ)
    (c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)) :
    IsLinearSystematicECC t c ↔
      IsSystematicEncoder c ∧
        ∀ u₁ u₂ : Fin k → F, u₁ ≠ u₂ → 2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  Iff.rfl

/-- Underlying systematic-encoder property of a linear systematic `t`-ECC. -/
theorem IsLinearSystematicECC.isSystematicEncoder {F : Type*} [Field F] [DecidableEq F]
    {k r : ℕ} {t : ℕ} {c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)}
    (hc : IsLinearSystematicECC t c) : IsSystematicEncoder c :=
  hc.1

/-- Minimum codeword separation for distinct messages under a linear systematic `t`-ECC. -/
theorem IsLinearSystematicECC.dist_ge {F : Type*} [Field F] [DecidableEq F]
    {k r : ℕ} {t : ℕ} {c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)}
    (hc : IsLinearSystematicECC t c) {u₁ u₂ : Fin k → F} (hu : u₁ ≠ u₂) :
    2 * t + 1 ≤ hammingDist (c u₁) (c u₂) :=
  hc.2 u₁ u₂ hu

/-- Every linear systematic `t`-ECC is an `(f, t)`-FCC for every target function `f`. -/
theorem IsLinearSystematicECC.isFunctionCorrectingCode {F Y : Type*} [Field F] [DecidableEq F]
    {k r : ℕ} {t : ℕ} {c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)}
    (hc : IsLinearSystematicECC t c) (f : (Fin k → F) → Y) :
    IsFunctionCorrectingCode f t c :=
  ⟨hc.1, fun _ _ hfu ↦ hc.2 _ _ fun h ↦ hfu (congrArg f h)⟩

private def repeatEncoderLinear (F : Type*) [Field F] (k m : ℕ) :
    (Fin k → F) →ₗ[F] (Fin (k + m * k) → F) where
  toFun u := mkSystematicEncoder (fun v j ↦ v (finProdFinEquiv.symm j).2) u
  map_add' u v := by
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp
  map_smul' a u := by
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp

private lemma isLinearSystematicECC_repeatEncoderLinear
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    IsLinearSystematicECC t (repeatEncoderLinear F k (2 * t + 1)) := by
  let c := repeatEncoderLinear F k (2 * t + 1)
  have hsys : IsSystematicEncoder c := fun u i ↦ by
    simp [c, repeatEncoderLinear]
  refine ⟨hsys, fun u₁ u₂ hu ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  have hmsg : 1 ≤ hammingDist u₁ u₂ := hammingDist_pos.mpr hu
  let g : Fin (2 * t + 1) → Fin ((2 * t + 1) * k) := fun q ↦ finProdFinEquiv (q, i₀)
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    exact (Prod.ext_iff.mp (finProdFinEquiv.injective hq)).1
  have hsub : Finset.univ.image g ⊆
      Finset.univ.filter fun j ↦ redundancyPart c u₁ j ≠ redundancyPart c u₂ j := by
    intro j hj
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, redundancyPart_apply, c,
      repeatEncoderLinear, LinearMap.coe_mk, AddHom.coe_mk, mkSystematicEncoder_natAdd, g,
      Equiv.symm_apply_apply]
    exact hi₀
  have hred : 2 * t + 1 ≤ hammingDist (redundancyPart c u₁) (redundancyPart c u₂) := by
    calc 2 * t + 1 = (Finset.univ : Finset (Fin (2 * t + 1))).card := (Fintype.card_fin _).symm
      _ = (Finset.univ.image g).card := (Finset.card_image_of_injective Finset.univ hg_inj).symm
      _ ≤ hammingDist (redundancyPart c u₁) (redundancyPart c u₂) := Finset.card_le_card hsub
  rw [hsys.hammingDist_eq u₁ u₂]
  omega

/-- Every finite-dimensional message space admits a linear systematic `t`-error-correcting code via
`(2 * t + 1)`-fold repetition. -/
theorem exists_isLinearSystematicECC (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    ∃ (r : ℕ) (c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)), IsLinearSystematicECC t c :=
  ⟨(2 * t + 1) * k, repeatEncoderLinear F k (2 * t + 1),
    isLinearSystematicECC_repeatEncoderLinear F k t⟩

/-- Every function `f : (Fin k → F) → Y` admits an `(f, t)`-function-correcting code via
`(2 * t + 1)`-fold repetition. -/
theorem exists_isFunctionCorrectingCode {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) :
    ∃ (r : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)), IsFunctionCorrectingCode f t c :=
  ⟨(2 * t + 1) * k, repeatEncoderLinear F k (2 * t + 1),
    (isLinearSystematicECC_repeatEncoderLinear F k t).isFunctionCorrectingCode f⟩

end FunctionCorrectingCodes

/-! ### Optimal redundancy, systematic ECC redundancies, comparisons, and invariance -/

section OptimalRedundancy

/-- **Optimal function-correcting redundancy** `optimalFCCRedundancy f t`: the minimum redundancy
`r : ℕ` for which there exists an `(f, t)`-function-correcting code. -/
noncomputable def optimalFCCRedundancy {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isFunctionCorrectingCode f t)

/-- Defining `Nat.find` formula for `optimalFCCRedundancy`. -/
theorem optimalFCCRedundancy_def {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ)
    [DecidablePred fun r : ℕ ↦ ∃ c : (Fin k → F) → (Fin (k + r) → F),
      IsFunctionCorrectingCode f t c] :
    optimalFCCRedundancy f t = Nat.find (exists_isFunctionCorrectingCode f t) := by
  dsimp only [optimalFCCRedundancy]
  congr 1

/-- There exists an `(f, t)`-function-correcting code attaining `optimalFCCRedundancy f t`. -/
theorem exists_isFunctionCorrectingCode_optimalFCCRedundancy
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    ∃ c : (Fin k → F) → (Fin (k + optimalFCCRedundancy f t) → F),
      IsFunctionCorrectingCode f t c := by
  classical
  exact Nat.find_spec (exists_isFunctionCorrectingCode f t)

/-- Any `(f, t)`-function-correcting code of redundancy `r` bounds `optimalFCCRedundancy f t ≤ r`.
-/
theorem optimalFCCRedundancy_le {F Y : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    {f : (Fin k → F) → Y} {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode f t c) :
    optimalFCCRedundancy f t ≤ r := by
  classical
  exact Nat.find_le ⟨c, hc⟩

/-- Lower-bound characterization for `optimalFCCRedundancy f t`. -/
theorem le_optimalFCCRedundancy_iff {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t n : ℕ) :
    n ≤ optimalFCCRedundancy f t ↔
      ∀ (r : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)),
        IsFunctionCorrectingCode f t c → n ≤ r := by
  refine ⟨fun h r c hc ↦ h.trans (optimalFCCRedundancy_le hc), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  exact h (optimalFCCRedundancy f t) c hc

/-- Exact characterization of `optimalFCCRedundancy f t = r` by achievability at `r` and
minimality among all `(f, t)`-FCCs. -/
theorem optimalFCCRedundancy_eq_iff {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t r : ℕ) :
    optimalFCCRedundancy f t = r ↔
      (∃ c : (Fin k → F) → (Fin (k + r) → F), IsFunctionCorrectingCode f t c) ∧
        ∀ (r' : ℕ) (c' : (Fin k → F) → (Fin (k + r') → F)),
          IsFunctionCorrectingCode f t c' → r ≤ r' := by
  constructor
  · rintro rfl
    exact ⟨exists_isFunctionCorrectingCode_optimalFCCRedundancy f t,
      fun r' c' hc' ↦ optimalFCCRedundancy_le hc'⟩
  · rintro ⟨⟨c, hc⟩, hmin⟩
    exact le_antisymm (optimalFCCRedundancy_le hc)
      ((le_optimalFCCRedundancy_iff f t r).mpr hmin)

/-- **Minimum systematic ECC redundancy** `minSystematicECCRedundancy F k t`, defined as
`optimalFCCRedundancy id t` for the identity map `id : (Fin k → F) → (Fin k → F)`. -/
noncomputable def minSystematicECCRedundancy (F : Type*) [Field F] [DecidableEq F]
    (k t : ℕ) : ℕ :=
  optimalFCCRedundancy (id : (Fin k → F) → (Fin k → F)) t

/-- Defining equation for `minSystematicECCRedundancy`. -/
theorem minSystematicECCRedundancy_def (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    minSystematicECCRedundancy F k t =
      optimalFCCRedundancy (id : (Fin k → F) → (Fin k → F)) t :=
  (rfl)

/-- There exists a systematic `t`-ECC attaining `minSystematicECCRedundancy F k t`. -/
theorem exists_isFunctionCorrectingCode_minSystematicECCRedundancy
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    ∃ c : (Fin k → F) → (Fin (k + minSystematicECCRedundancy F k t) → F),
      IsFunctionCorrectingCode (id : (Fin k → F) → (Fin k → F)) t c :=
  exists_isFunctionCorrectingCode_optimalFCCRedundancy _ t

/-- Any systematic `t`-ECC of redundancy `r` bounds `minSystematicECCRedundancy F k t ≤ r`. -/
theorem minSystematicECCRedundancy_le {F : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    {t : ℕ} {c : (Fin k → F) → (Fin (k + r) → F)}
    (hc : IsFunctionCorrectingCode (id : (Fin k → F) → (Fin k → F)) t c) :
    minSystematicECCRedundancy F k t ≤ r :=
  optimalFCCRedundancy_le hc

/-- Lower-bound characterization for `minSystematicECCRedundancy F k t`. -/
theorem le_minSystematicECCRedundancy_iff (F : Type*) [Field F] [DecidableEq F] (k t n : ℕ) :
    n ≤ minSystematicECCRedundancy F k t ↔
      ∀ (r : ℕ) (c : (Fin k → F) → (Fin (k + r) → F)),
        IsFunctionCorrectingCode (id : (Fin k → F) → (Fin k → F)) t c → n ≤ r :=
  le_optimalFCCRedundancy_iff _ t n

/-- **Minimum linear systematic ECC redundancy** `minLinearSystematicECCRedundancy F k t`: the
least redundancy `r : ℕ` admitting an `F`-linear systematic `t`-error-correcting code. -/
noncomputable def minLinearSystematicECCRedundancy
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_isLinearSystematicECC F k t)

/-- Defining `Nat.find` formula for `minLinearSystematicECCRedundancy`. -/
theorem minLinearSystematicECCRedundancy_def
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ)
    [DecidablePred fun r : ℕ ↦ ∃ c : (Fin k → F) →ₗ[F] (Fin (k + r) → F),
      IsLinearSystematicECC t c] :
    minLinearSystematicECCRedundancy F k t = Nat.find (exists_isLinearSystematicECC F k t) := by
  dsimp only [minLinearSystematicECCRedundancy]
  congr 1

/-- There exists a linear systematic `t`-ECC attaining `minLinearSystematicECCRedundancy F k t`. -/
theorem exists_isLinearSystematicECC_minLinearSystematicECCRedundancy
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    ∃ c : (Fin k → F) →ₗ[F] (Fin (k + minLinearSystematicECCRedundancy F k t) → F),
      IsLinearSystematicECC t c := by
  classical
  exact Nat.find_spec (exists_isLinearSystematicECC F k t)

/-- Any linear systematic `t`-ECC of redundancy `r` bounds
`minLinearSystematicECCRedundancy F k t ≤ r`. -/
theorem minLinearSystematicECCRedundancy_le {F : Type*} [Field F] [DecidableEq F] {k r : ℕ}
    {t : ℕ} {c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)} (hc : IsLinearSystematicECC t c) :
    minLinearSystematicECCRedundancy F k t ≤ r := by
  classical
  exact Nat.find_le ⟨c, hc⟩

/-- Lower-bound characterization for `minLinearSystematicECCRedundancy F k t`. -/
theorem le_minLinearSystematicECCRedundancy_iff
    (F : Type*) [Field F] [DecidableEq F] (k t n : ℕ) :
    n ≤ minLinearSystematicECCRedundancy F k t ↔
      ∀ (r : ℕ) (c : (Fin k → F) →ₗ[F] (Fin (k + r) → F)),
        IsLinearSystematicECC t c → n ≤ r := by
  refine ⟨fun h r c hc ↦ h.trans (minLinearSystematicECCRedundancy_le hc), fun h ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_isLinearSystematicECC_minLinearSystematicECCRedundancy F k t
  exact h (minLinearSystematicECCRedundancy F k t) c hc

/-- Exact characterization of `minLinearSystematicECCRedundancy F k t = r`. -/
theorem minLinearSystematicECCRedundancy_eq_iff
    (F : Type*) [Field F] [DecidableEq F] (k t r : ℕ) :
    minLinearSystematicECCRedundancy F k t = r ↔
      (∃ c : (Fin k → F) →ₗ[F] (Fin (k + r) → F), IsLinearSystematicECC t c) ∧
        ∀ (r' : ℕ) (c' : (Fin k → F) →ₗ[F] (Fin (k + r') → F)),
          IsLinearSystematicECC t c' → r ≤ r' := by
  constructor
  · rintro rfl
    exact ⟨exists_isLinearSystematicECC_minLinearSystematicECCRedundancy F k t,
      fun r' c' hc' ↦ minLinearSystematicECCRedundancy_le hc'⟩
  · rintro ⟨⟨c, hc⟩, hmin⟩
    exact le_antisymm (minLinearSystematicECCRedundancy_le hc)
      ((le_minLinearSystematicECCRedundancy_iff F k t r).mpr hmin)

/-- Every systematic `t`-ECC is an `(f, t)`-FCC, so
`optimalFCCRedundancy f t ≤ minSystematicECCRedundancy F k t`. -/
theorem optimalFCCRedundancy_le_minSystematicECCRedundancy
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    optimalFCCRedundancy f t ≤ minSystematicECCRedundancy F k t := by
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_minSystematicECCRedundancy F k t
  exact optimalFCCRedundancy_le ⟨hc.1, fun u₁ u₂ hfu ↦ hc.2 u₁ u₂ fun h ↦ hfu (congrArg f h)⟩

/-- Every linear systematic `t`-ECC is a systematic `t`-ECC, so
`minSystematicECCRedundancy F k t ≤ minLinearSystematicECCRedundancy F k t`. -/
theorem minSystematicECCRedundancy_le_minLinearSystematicECCRedundancy
    (F : Type*) [Field F] [DecidableEq F] (k t : ℕ) :
    minSystematicECCRedundancy F k t ≤ minLinearSystematicECCRedundancy F k t := by
  obtain ⟨c, hc⟩ := exists_isLinearSystematicECC_minLinearSystematicECCRedundancy F k t
  exact minSystematicECCRedundancy_le (hc.isFunctionCorrectingCode id)

/-- Every linear systematic `t`-ECC is an `(f, t)`-FCC, so
`optimalFCCRedundancy f t ≤ minLinearSystematicECCRedundancy F k t`. -/
theorem optimalFCCRedundancy_le_minLinearSystematicECCRedundancy
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) :
    optimalFCCRedundancy f t ≤ minLinearSystematicECCRedundancy F k t :=
  (optimalFCCRedundancy_le_minSystematicECCRedundancy f t).trans
    (minSystematicECCRedundancy_le_minLinearSystematicECCRedundancy F k t)

/-- For an injective function `f`, `(f, t)`-FCCs coincide with systematic `t`-ECCs, so
`optimalFCCRedundancy f t = minSystematicECCRedundancy F k t`. -/
theorem optimalFCCRedundancy_eq_minSystematicECCRedundancy_of_injective
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} {f : (Fin k → F) → Y}
    (hf : Function.Injective f) (t : ℕ) :
    optimalFCCRedundancy f t = minSystematicECCRedundancy F k t := by
  refine le_antisymm (optimalFCCRedundancy_le_minSystematicECCRedundancy f t) ?_
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  exact minSystematicECCRedundancy_le ⟨hc.1, fun u₁ u₂ hu ↦ hc.2 u₁ u₂ (hf.ne hu)⟩

/-- For a bijective function `f`, `optimalFCCRedundancy f t = minSystematicECCRedundancy F k t`. -/
theorem optimalFCCRedundancy_eq_minSystematicECCRedundancy_of_bijective
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} {f : (Fin k → F) → Y}
    (hf : Function.Bijective f) (t : ℕ) :
    optimalFCCRedundancy f t = minSystematicECCRedundancy F k t :=
  optimalFCCRedundancy_eq_minSystematicECCRedundancy_of_injective hf.injective t

/-- If the range of `f` is a subsingleton (in particular, if `f` is constant), then zero
redundancy suffices: `optimalFCCRedundancy f t = 0`. -/
theorem optimalFCCRedundancy_eq_zero_of_subsingleton_range
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} {f : (Fin k → F) → Y}
    (hf : (Set.range f).Subsingleton) (t : ℕ) :
    optimalFCCRedundancy f t = 0 := by
  let c : (Fin k → F) → (Fin (k + 0) → F) := mkSystematicEncoder (fun _ ↦ Fin.elim0)
  have hc : IsFunctionCorrectingCode f t c := by
    refine ⟨isSystematicEncoder_mkSystematicEncoder _, fun u₁ u₂ hfu ↦ ?_⟩
    exact absurd (hf ⟨u₁, rfl⟩ ⟨u₂, rfl⟩) hfu
  exact Nat.eq_zero_of_le_zero (optimalFCCRedundancy_le hc)

/-- If `(Set.range f).ncard = 1`, then `optimalFCCRedundancy f t = 0`. -/
theorem optimalFCCRedundancy_eq_zero_of_ncard_range_eq_one
    {F Y : Type*} [Field F] [DecidableEq F] {k : ℕ} {f : (Fin k → F) → Y}
    (hf : (Set.range f).ncard = 1) (t : ℕ) :
    optimalFCCRedundancy f t = 0 := by
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hf
  exact optimalFCCRedundancy_eq_zero_of_subsingleton_range
    (by rw [hy]; exact Set.subsingleton_singleton) t

private lemma optimalFCCRedundancy_le_of_ringEquiv
    {F F' Y Y' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F']
    {k : ℕ} (eF : F ≃+* F') (f : (Fin k → F) → Y) (f' : (Fin k → F') → Y')
    (hff' : ∀ u₁ u₂ : Fin k → F, f u₁ = f u₂ ↔ f' (eF ∘ u₁) = f' (eF ∘ u₂)) (t : ℕ) :
    optimalFCCRedundancy f' t ≤ optimalFCCRedundancy f t := by
  obtain ⟨c, hc⟩ := exists_isFunctionCorrectingCode_optimalFCCRedundancy f t
  let c' : (Fin k → F') → (Fin (k + optimalFCCRedundancy f t) → F') :=
    fun v ↦ eF ∘ c (eF.symm ∘ v)
  refine optimalFCCRedundancy_le (c := c') ⟨fun v i ↦ ?_, fun v₁ v₂ hfv ↦ ?_⟩
  · simp [c', hc.1 (eF.symm ∘ v) i]
  · let u₁ : Fin k → F := eF.symm ∘ v₁
    let u₂ : Fin k → F := eF.symm ∘ v₂
    have hv₁ : eF ∘ u₁ = v₁ := by ext i; simp [u₁]
    have hv₂ : eF ∘ u₂ = v₂ := by ext i; simp [u₂]
    have hfu : f u₁ ≠ f u₂ := by
      rw [ne_eq, hff' u₁ u₂, hv₁, hv₂]
      exact hfv
    have hdist : hammingDist (c' v₁) (c' v₂) = hammingDist (c u₁) (c u₂) :=
      hammingDist_comp (fun _ ↦ eF) (fun _ ↦ eF.injective)
    rw [hdist]
    exact hc.dist_ge hfu

/-- **Transport invariance**: `optimalFCCRedundancy` is invariant under field ring isomorphisms
`eF : F ≃+* F'` paired with equivalence-kernel-preserving target maps `f` and `f'`. -/
theorem optimalFCCRedundancy_eq_of_ringEquiv
    {F F' Y Y' : Type*} [Field F] [DecidableEq F] [Field F'] [DecidableEq F']
    {k : ℕ} (eF : F ≃+* F') (f : (Fin k → F) → Y) (f' : (Fin k → F') → Y')
    (hff' : ∀ u₁ u₂ : Fin k → F, f u₁ = f u₂ ↔ f' (eF ∘ u₁) = f' (eF ∘ u₂)) (t : ℕ) :
    optimalFCCRedundancy f t = optimalFCCRedundancy f' t := by
  refine le_antisymm ?_ (optimalFCCRedundancy_le_of_ringEquiv eF f f' hff' t)
  refine optimalFCCRedundancy_le_of_ringEquiv eF.symm f' f (fun v₁ v₂ ↦ ?_) t
  have hv₁ : eF ∘ (eF.symm ∘ v₁) = v₁ := by ext i; simp
  have hv₂ : eF ∘ (eF.symm ∘ v₂) = v₂ := by ext i; simp
  simpa [hv₁, hv₂] using (hff' (eF.symm ∘ v₁) (eF.symm ∘ v₂)).symm

end OptimalRedundancy

/-! ### General lower bound and large-field Reed–Solomon MDS achievability -/

section RedundancyBounds

private lemma exists_hammingDist_eq_one_ne {F Y : Type*} [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (u v : Fin k → F) (huv : f u ≠ f v) :
    ∃ u₁ u₂ : Fin k → F, hammingDist u₁ u₂ = 1 ∧ f u₁ ≠ f u₂ := by
  induction hd : hammingDist u v using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    have huv_ne : u ≠ v := fun h ↦ huv (h ▸ rfl)
    have hd_pos : 0 < d := hd ▸ hammingDist_pos.mpr huv_ne
    by_cases hd1 : d = 1
    · exact ⟨u, v, hd.trans hd1, huv⟩
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv_ne
      let w : Fin k → F := Function.update u i₀ (v i₀)
      have huw_filter : (Finset.univ.filter fun i ↦ u i ≠ w i) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w]
        by_cases hi : i = i₀
        · subst hi
          simp [hi₀]
        · simp [hi]
      have huw : hammingDist u w = 1 := by
        rw [hammingDist, huw_filter, Finset.card_singleton]
      have hwv_notMem : i₀ ∉ Finset.univ.filter fun i ↦ w i ≠ v i := by
        simp [w]
      have huv_insert :
          (Finset.univ.filter fun i ↦ u i ≠ v i) =
            insert i₀ (Finset.univ.filter fun i ↦ w i ≠ v i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w]
        by_cases hi : i = i₀
        · subst hi
          simp [hi₀]
        · simp [hi]
      have hdv : hammingDist w v + 1 = d := by
        rw [← hd]
        simp only [hammingDist, huv_insert, Finset.card_insert_of_notMem hwv_notMem]
      by_cases hfw : f u = f w
      · exact ih (hammingDist w v) (by omega) w (hfw ▸ huv) rfl
      · exact ⟨u, w, huw, hfw⟩

/-- **General lower bound on FCC redundancy**: for any function `f : (Fin k → F) → Y` taking at
least two distinct values (`2 ≤ (Set.range f).ncard`), every `(f, t)`-FCC has redundancy at least
`2 * t`. -/
theorem two_mul_le_optimalFCCRedundancy {F Y : Type*} [Field F] [DecidableEq F]
    {k : ℕ} (f : (Fin k → F) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard) :
    2 * t ≤ optimalFCCRedundancy f t := by
  rw [le_optimalFCCRedundancy_iff]
  intro r c hc
  have hnt : (Set.range f).Nontrivial :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
  obtain ⟨y₁, ⟨u, rfl⟩, y₂, ⟨v, rfl⟩, huv⟩ := hnt
  obtain ⟨u₁, u₂, hu12, hfu⟩ := exists_hammingDist_eq_one_ne f u v huv
  have hdist := hc.dist_ge hfu
  rw [hc.isSystematicEncoder.hammingDist_eq u₁ u₂, hu12] at hdist
  have hred : hammingDist (redundancyPart c u₁) (redundancyPart c u₂) ≤ r := by
    simpa only [Fintype.card_fin] using
      (hammingDist_le_card_fintype (x := redundancyPart c u₁) (y := redundancyPart c u₂))
  omega

/-- **Large-field Reed–Solomon MDS achievability for linear systematic ECCs**: when `1 ≤ k` and
`k + 2 * t ≤ Fintype.card F`, the minimum linear systematic `t`-ECC redundancy equals `2 * t`. -/
theorem minLinearSystematicECCRedundancy_eq_two_mul_of_le_card
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
    (hk : 1 ≤ k) (hq : k + 2 * t ≤ Fintype.card F) :
    minLinearSystematicECCRedundancy F k t = 2 * t := by
  have hdom : 2 ≤ (Set.range (id : (Fin k → F) → (Fin k → F))).ncard := by
    rw [Set.range_id, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin]
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    calc 2 = 2 ^ 1 := by simp
      _ ≤ (Fintype.card F) ^ 1 := Nat.pow_le_pow_left hq2 1
      _ ≤ (Fintype.card F) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hlb : 2 * t ≤ minLinearSystematicECCRedundancy F k t :=
    (two_mul_le_optimalFCCRedundancy (id : (Fin k → F) → (Fin k → F)) t hdom).trans
      (minSystematicECCRedundancy_le_minLinearSystematicECCRedundancy F k t)
  refine le_antisymm ?_ hlb
  obtain ⟨αEmb⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hq : Fintype.card (Fin (k + 2 * t)) ≤ Fintype.card F)
  let α : Fin (k + 2 * t) → F := αEmb
  have hα : Function.Injective α := αEmb.injective
  let C : LinearCode F (Fin (k + 2 * t)) := reedSolomonCode α k
  have hk_len : k ≤ Fintype.card (Fin (k + 2 * t)) := by simp
  have hC_ne : C ≠ ⊥ := by
    dsimp only [C]
    rw [reedSolomonCode_def]
    exact grsCode_ne_bot hα 1 hk hk_len
  have hMDS : IsMDS C := isMDS_reedSolomonCode hα hk hk_len
  let s : Set (Fin (k + 2 * t)) := {i | i.val < k}
  let e : Fin k ≃ s :=
    { toFun := fun i ↦ ⟨Fin.castAdd (2 * t) i, i.isLt⟩
      invFun := fun j ↦ ⟨j.val.val, j.property⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun j ↦ by ext; simp }
  have hs_ncard : s.ncard = Module.finrank F C := by
    rw [finrank_reedSolomonCode hα hk_len, ← Nat.card_coe_set_eq,
      Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hs : IsInformationSet C s :=
    (isMDS_iff_forall_isInformationSet hC_ne).mp hMDS s hs_ncard
  let c : (Fin k → F) →ₗ[F] (Fin (k + 2 * t) → F) :=
    { toFun := fun u ↦ (hs.equiv.symm (fun j : s ↦ u (e.symm j)) : Fin (k + 2 * t) → F)
      map_add' := fun u v ↦ by
        have hfun : (fun j : s ↦ (u + v) (e.symm j)) =
            (fun j : s ↦ u (e.symm j)) + (fun j : s ↦ v (e.symm j)) := rfl
        rw [hfun, map_add, Submodule.coe_add]
      map_smul' := fun a u ↦ by
        have hfun : (fun j : s ↦ (a • u) (e.symm j)) =
            a • (fun j : s ↦ u (e.symm j)) := rfl
        rw [hfun, map_smul, SetLike.val_smul, RingHom.id_apply] }
  refine minLinearSystematicECCRedundancy_le (c := c) ⟨fun u i ↦ ?_, fun u₁ u₂ hu ↦ ?_⟩
  · have hei : (Fin.castAdd (2 * t) i : Fin (k + 2 * t)) = (e i : Fin (k + 2 * t)) := rfl
    rw [hei]
    simp [c]
  · have hc1 : c u₁ ∈ C := (hs.equiv.symm (fun j : s ↦ u₁ (e.symm j))).property
    have hc2 : c u₂ ∈ C := (hs.equiv.symm (fun j : s ↦ u₂ (e.symm j))).property
    have hsys : IsSystematicEncoder c := fun u i ↦ by
      have hei : (Fin.castAdd (2 * t) i : Fin (k + 2 * t)) = (e i : Fin (k + 2 * t)) := rfl
      rw [hei]
      simp [c]
    have hne : c u₁ ≠ c u₂ := hsys.injective.ne hu
    have hmin : (C : Set (Fin (k + 2 * t) → F)).hammingMinDist ≤ hammingDist (c u₁) (c u₂) :=
      Set.hammingMinDist_le hc1 hc2 hne
    have hd : (C : Set (Fin (k + 2 * t) → F)).hammingMinDist = 2 * t + 1 := by
      rw [hammingMinDist_reedSolomonCode hα hk hk_len, Fintype.card_fin]
      omega
    omega

/-- **Large-field Reed–Solomon MDS achievability for FCCs**: over any finite field `F` with
`k + 2 * t ≤ Fintype.card F`, every nonconstant function `f : (Fin k → F) → Y`
(`2 ≤ (Set.range f).ncard`) has optimal FCC redundancy `optimalFCCRedundancy f t = 2 * t`. -/
theorem optimalFCCRedundancy_eq_two_mul_of_le_card
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    (f : (Fin k → F) → Y) (t : ℕ) (hf : 2 ≤ (Set.range f).ncard)
    (hq : k + 2 * t ≤ Fintype.card F) :
    optimalFCCRedundancy f t = 2 * t := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have hsub : (Set.range f).Subsingleton := by
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact congrArg f (Subsingleton.elim u v)
    have hle1 : (Set.range f).ncard ≤ 1 := (Set.ncard_le_one (Set.finite_range f)).mpr hsub
    omega
  refine le_antisymm ?_ (two_mul_le_optimalFCCRedundancy f t hf)
  calc optimalFCCRedundancy f t
      ≤ minLinearSystematicECCRedundancy F k t :=
        optimalFCCRedundancy_le_minLinearSystematicECCRedundancy f t
    _ = 2 * t := minLinearSystematicECCRedundancy_eq_two_mul_of_le_card F hk hq

end RedundancyBounds

/-! ### Moderate-field redundancy conjecture and universe-general transport -/

section Conjecture

/-- **Ly–Soljanin Moderate-Field Redundancy Conjecture** (Conjecture 1 of Hoang Ly and Emina
Soljanin, *On the Redundancy of Function-Correcting Codes over Finite Fields*, arXiv:2504.14410v1,
2025): for every finite field `F` of cardinality `q = Fintype.card F`, integers `k ≥ 2` and
`t ≥ 1` with `(t / k) * log₂ e < 1` and `q < k + 2 * t`, and any function `f : (Fin k → F) → Y`
with `2 ≤ (Set.range f).ncard`, the optimal FCC redundancy satisfies
`optimalFCCRedundancy f t < t * log₂(2 * k) / (1 - (t / k) * log₂ e)`. -/
def ModerateFieldFCCConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) (Y : Type)
    (f : (Fin k → F) → Y),
    2 ≤ k → 1 ≤ t → (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1 →
    Fintype.card F < k + 2 * t → 2 ≤ (Set.range f).ncard →
    (optimalFCCRedundancy f t : ℝ) <
      t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1))

/-- Defining formula for `ModerateFieldFCCConjecture`. -/
theorem moderateFieldFCCConjecture_def :
    ModerateFieldFCCConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) (Y : Type)
        (f : (Fin k → F) → Y),
        2 ≤ k → 1 ≤ t → (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1 →
        Fintype.card F < k + 2 * t → 2 ≤ (Set.range f).ncard →
        (optimalFCCRedundancy f t : ℝ) <
          t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) :=
  Iff.rfl

/-- Equivalence characterization of `ModerateFieldFCCConjecture`. -/
theorem moderateFieldFCCConjecture_iff :
    ModerateFieldFCCConjecture ↔
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) (Y : Type)
        (f : (Fin k → F) → Y),
        2 ≤ k → 1 ≤ t → (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1 →
        Fintype.card F < k + 2 * t → 2 ≤ (Set.range f).ncard →
        (optimalFCCRedundancy f t : ℝ) <
          t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) :=
  Iff.rfl

/-- **Universe-general consequence of `ModerateFieldFCCConjecture`**: transporting via
`FiniteField.ringEquivOfCardEq` onto `GaloisField p n : Type` and `Finite.equivFin (Set.range f)`
onto `Fin m : Type`, `ModerateFieldFCCConjecture` implies the moderate-field redundancy upper bound
for finite fields `F : Type*` and codomains `Y : Type*` in arbitrary universes. -/
theorem optimalFCCRedundancy_lt_of_moderateFieldFCCConjecture
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
    (f : (Fin k → F) → Y) (hconj : ModerateFieldFCCConjecture)
    (hk : 2 ≤ k) (ht : 1 ≤ t)
    (hlog : (t : ℝ) / k * Real.logb 2 (Real.exp 1) < 1)
    (hq : Fintype.card F < k + 2 * t) (hf : 2 ≤ (Set.range f).ncard) :
    (optimalFCCRedundancy f t : ℝ) <
      t * Real.logb 2 (2 * k) / (1 - (t : ℝ) / k * Real.logb 2 (Real.exp 1)) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨n, -, hn_card⟩ := FiniteField.card F p
  let F₀ : Type := GaloisField p n
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let _ : DecidableEq F₀ := Classical.decEq F₀
  have hF₀_card : Fintype.card F₀ = Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n n.property.ne', hn_card]
  let eF : F ≃+* F₀ := FiniteField.ringEquivOfCardEq hF₀_card.symm
  have hrange_fin : Finite (Set.range f) := Set.finite_range f
  let eY : Set.range f ≃ Fin (Set.range f).ncard := Finite.equivFin (Set.range f)
  let f₀ : (Fin k → F₀) → Fin (Set.range f).ncard :=
    fun u ↦ eY ⟨f (eF.symm ∘ u), Set.mem_range_self _⟩
  have hff₀ : ∀ u₁ u₂ : Fin k → F, f u₁ = f u₂ ↔ f₀ (eF ∘ u₁) = f₀ (eF ∘ u₂) := by
    intro u₁ u₂
    have hu₁ : eF.symm ∘ (eF ∘ u₁) = u₁ := by ext i; simp
    have hu₂ : eF.symm ∘ (eF ∘ u₂) = u₂ := by ext i; simp
    simp only [f₀, hu₁, hu₂, eY.injective.eq_iff, Subtype.ext_iff]
  have heq_red : optimalFCCRedundancy f t = optimalFCCRedundancy f₀ t :=
    optimalFCCRedundancy_eq_of_ringEquiv eF f f₀ hff₀ t
  have hf₀_range : Set.range f₀ = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun m ↦ ?_
    obtain ⟨u, hu⟩ := (eY.symm m).property
    refine ⟨eF ∘ u, ?_⟩
    have hu' : eF.symm ∘ (eF ∘ u) = u := by ext i; simp
    have hsub : (⟨f (eF.symm ∘ (eF ∘ u)), Set.mem_range_self _⟩ : Set.range f) = eY.symm m :=
      Subtype.ext (hu'.symm ▸ hu)
    simp [f₀, hsub]
  have hf₀_card : 2 ≤ (Set.range f₀).ncard := by
    rw [hf₀_range, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hf
  have hq₀ : Fintype.card F₀ < k + 2 * t := hF₀_card ▸ hq
  rw [heq_red]
  exact hconj F₀ k t (Fin (Set.range f).ncard) f₀ hk ht hlog hq₀ hf₀_card

end Conjecture

/-! ### Concrete `[Nontrivial]` witnesses over `ZMod 5` and `ZMod 2` -/

section ConcreteWitnesses

local instance instFactPrimeFiveFCC : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeTwoFCC : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete large-field witness over `ZMod 5` (`k = 2, t = 1`, where `2 + 2 * 1 ≤ 5`):
the coordinate projection `fun u : Fin 2 → ZMod 5 ↦ u 0` has `optimalFCCRedundancy` equal to `2`.
-/
theorem optimalFCCRedundancy_zmod_five :
    optimalFCCRedundancy (fun u : Fin 2 → ZMod 5 ↦ u 0) 1 = 2 := by
  have hrange : Set.range (fun u : Fin 2 → ZMod 5 ↦ u 0) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun a ↦ ⟨fun _ ↦ a, rfl⟩
  have hf : 2 ≤ (Set.range (fun u : Fin 2 → ZMod 5 ↦ u 0)).ncard := by
    rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    omega
  have hq : 2 + 2 * 1 ≤ Fintype.card (ZMod 5) := by
    rw [ZMod.card]
    omega
  exact optimalFCCRedundancy_eq_two_mul_of_le_card _ 1 hf hq

/-- Over `ZMod 5` with `k = 2` and `t = 1`, `minLinearSystematicECCRedundancy (ZMod 5) 2 1 = 2`. -/
theorem minLinearSystematicECCRedundancy_zmod_five :
    minLinearSystematicECCRedundancy (ZMod 5) 2 1 = 2 :=
  minLinearSystematicECCRedundancy_eq_two_mul_of_le_card (ZMod 5) (by omega)
    (by rw [ZMod.card]; omega)

/-- Explicit systematic `(f, 1)`-function-correcting encoder over `ZMod 2` for `k = 2` and the
first-coordinate projection `f u = u 0`, repeating `u 0` twice in the redundancy block. -/
def binaryProjFCCEncoder (u : Fin 2 → ZMod 2) : Fin (2 + 2) → ZMod 2 :=
  mkSystematicEncoder (fun v (_ : Fin 2) ↦ v 0) u

/-- Defining formula for `binaryProjFCCEncoder`. -/
theorem binaryProjFCCEncoder_def (u : Fin 2 → ZMod 2) :
    binaryProjFCCEncoder u = mkSystematicEncoder (fun v (_ : Fin 2) ↦ v 0) u :=
  (rfl)

/-- `binaryProjFCCEncoder` is a `1`-error-correcting FCC for `fun u : Fin 2 → ZMod 2 ↦ u 0`. -/
theorem isFunctionCorrectingCode_binaryProjFCCEncoder :
    IsFunctionCorrectingCode (fun u : Fin 2 → ZMod 2 ↦ u 0) 1 binaryProjFCCEncoder := by
  have hsys : IsSystematicEncoder binaryProjFCCEncoder :=
    isSystematicEncoder_mkSystematicEncoder _
  refine ⟨hsys, fun u₁ u₂ hfu ↦ ?_⟩
  have hmsg : 1 ≤ hammingDist u₁ u₂ := by
    refine hammingDist_pos.mpr fun h ↦ hfu (congrArg (fun u : Fin 2 → ZMod 2 ↦ u 0) h)
  have hred : hammingDist (redundancyPart binaryProjFCCEncoder u₁)
      (redundancyPart binaryProjFCCEncoder u₂) = 2 := by
    have h1 : redundancyPart binaryProjFCCEncoder u₁ = Function.const (Fin 2) (u₁ 0) := by
      ext j
      simp only [redundancyPart_apply, binaryProjFCCEncoder, mkSystematicEncoder_natAdd,
        Function.const_apply]
    have h2 : redundancyPart binaryProjFCCEncoder u₂ = Function.const (Fin 2) (u₂ 0) := by
      ext j
      simp only [redundancyPart_apply, binaryProjFCCEncoder, mkSystematicEncoder_natAdd,
        Function.const_apply]
    rw [h1, h2, hammingDist_eq_hammingNorm_sub]
    have hsub : Function.const (Fin 2) (u₁ 0) - Function.const (Fin 2) (u₂ 0) =
        Function.const (Fin 2) (u₁ 0 - u₂ 0) := rfl
    rw [hsub, hammingNorm_const, ite_eq_right (sub_ne_zero.mpr hfu), Fintype.card_fin]
  rw [hsys.hammingDist_eq u₁ u₂, hred]
  omega

/-- Over `ZMod 2` (`q = 2 < 4 = k + 2 * t`), the coordinate projection
`fun u : Fin 2 → ZMod 2 ↦ u 0` has `optimalFCCRedundancy` equal to `2`. -/
theorem optimalFCCRedundancy_zmod_two_proj :
    optimalFCCRedundancy (fun u : Fin 2 → ZMod 2 ↦ u 0) 1 = 2 := by
  have hrange : Set.range (fun u : Fin 2 → ZMod 2 ↦ u 0) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun a ↦ ⟨fun _ ↦ a, rfl⟩
  have hf : 2 ≤ (Set.range (fun u : Fin 2 → ZMod 2 ↦ u 0)).ncard := by
    rw [hrange, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  exact le_antisymm (optimalFCCRedundancy_le isFunctionCorrectingCode_binaryProjFCCEncoder)
    (two_mul_le_optimalFCCRedundancy _ 1 hf)

private lemma forall_ne_of_hammingDist_eq_card {α ι : Type*} [Fintype ι] [DecidableEq α]
    {x y : ι → α} (h : hammingDist x y = Fintype.card ι) (i : ι) : x i ≠ y i := by
  have hfilt : (Finset.univ.filter fun j : ι ↦ x j ≠ y j) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [hammingDist] using h)
  have hi := Finset.mem_univ i
  rw [← hfilt, Finset.mem_filter] at hi
  exact hi.2

/-- Strict separation on `ZMod 2` (`k = 2, t = 1`): `optimalFCCRedundancy (fun u ↦ u 0) 1 = 2 < 3 ≤
minSystematicECCRedundancy (ZMod 2) 2 1`, showing that optimal FCC redundancy can be strictly
smaller than systematic ECC redundancy in the moderate-field regime. -/
theorem optimalFCCRedundancy_lt_minSystematicECCRedundancy_zmod_two :
    optimalFCCRedundancy (fun u : Fin 2 → ZMod 2 ↦ u 0) 1 <
      minSystematicECCRedundancy (ZMod 2) 2 1 := by
  rw [optimalFCCRedundancy_zmod_two_proj]
  refine Nat.lt_of_succ_le ?_
  rw [le_minSystematicECCRedundancy_iff]
  intro r c hc
  by_contra hr
  have hr_le : r ≤ 2 := by omega
  let u00 : Fin 2 → ZMod 2 := ![0, 0]
  let u01 : Fin 2 → ZMod 2 := ![0, 1]
  let u10 : Fin 2 → ZMod 2 := ![1, 0]
  have h01_ne : (id u00) ≠ (id u01) := by decide
  have h10_ne : (id u00) ≠ (id u10) := by decide
  have h12_ne : (id u01) ≠ (id u10) := by decide
  have hd01 := hc.dist_ge h01_ne
  have hd10 := hc.dist_ge h10_ne
  have hd12 := hc.dist_ge h12_ne
  rw [hc.isSystematicEncoder.hammingDist_eq] at hd01 hd10 hd12
  have hm01 : hammingDist u00 u01 = 1 := by decide
  have hm10 : hammingDist u00 u10 = 1 := by decide
  have hm12 : hammingDist u01 u10 = 2 := by decide
  rw [hm01] at hd01
  rw [hm10] at hd10
  rw [hm12] at hd12
  have hred01_le : hammingDist (redundancyPart c u00) (redundancyPart c u01) ≤ r := by
    simpa only [Fintype.card_fin] using
      (hammingDist_le_card_fintype (x := redundancyPart c u00) (y := redundancyPart c u01))
  have hred10_le : hammingDist (redundancyPart c u00) (redundancyPart c u10) ≤ r := by
    simpa only [Fintype.card_fin] using
      (hammingDist_le_card_fintype (x := redundancyPart c u00) (y := redundancyPart c u10))
  have hr_eq : r = 2 := by omega
  subst hr_eq
  have hred01_eq :
      hammingDist (redundancyPart c u00) (redundancyPart c u01) = Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  have hred10_eq :
      hammingDist (redundancyPart c u00) (redundancyPart c u10) = Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  have hne01 := forall_ne_of_hammingDist_eq_card hred01_eq
  have hne10 := forall_ne_of_hammingDist_eq_card hred10_eq
  have hred_eq : redundancyPart c u01 = redundancyPart c u10 := by
    ext j
    have ha : redundancyPart c u00 j ≠ redundancyPart c u01 j := hne01 j
    have hb : redundancyPart c u00 j ≠ redundancyPart c u10 j := hne10 j
    generalize redundancyPart c u00 j = x0 at ha hb
    generalize redundancyPart c u01 j = x1 at ha ⊢
    generalize redundancyPart c u10 j = x2 at hb ⊢
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> dsimp at ha hb ⊢ <;>
      first | exact absurd rfl ha | exact absurd rfl hb
  rw [hred_eq, hammingDist_self] at hd12
  omega

end ConcreteWitnesses

end TauCeti
