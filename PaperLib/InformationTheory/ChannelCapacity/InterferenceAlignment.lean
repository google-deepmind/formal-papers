module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Order.Filter.AtTopBot.Field

import PaperLib.InformationTheory.ChannelCapacity.InterferenceAlignment.PolynomialRank
import PaperLib.InformationTheory.ChannelCapacity.InterferenceAlignment.SIMOAlgebra
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Asymptotic SIMO Interference Alignment and Zero-Forcing Stream Bounds

Time-varying block-diagonal interference channel matrices, zero-forcing interference alignment
profiles, universal matrix-rank bounds on achievable per-user stream counts, Gou–Jafar SIMO
rational-dimension parameters, unconditional two-user SISO alignment almost everywhere, a
sharpness counterexample when $N_T > N_R$, Gou–Jafar's generic SIMO interference alignment theorem
(proved unconditionally under standard Lean axioms), and the resulting asymptotic
degrees-of-freedom limit.

## Main declarations

- `InformationTheory.iaEta`, `InformationTheory.iaRho`, `InformationTheory.iaExtensionLen`,
  `InformationTheory.iaSIMOStreamLen`, `InformationTheory.iaUserStreamLen`,
  `InformationTheory.sum_iaUserStreamLen_eq`.
- `InformationTheory.timeVaryingBlockMatrix`, `InformationTheory.timeVaryingBlockMatrix_def`,
  `InformationTheory.timeVaryingBlockMatrix_apply_prod`,
  `InformationTheory.timeVaryingBlockMatrix_apply`.
- `InformationTheory.IsZeroForcingAligned`, `InformationTheory.isZeroForcingAligned_iff`,
  `InformationTheory.IsZeroForcingAligned.card_le_height`,
  `InformationTheory.IsZeroForcingAligned.card_le_width`.
- `InformationTheory.iaChannelMeasure`, `InformationTheory.iaChannelMeasure_def`,
  `InformationTheory.sigmaFinite_iaChannelMeasure`,
  `InformationTheory.not_exists_isZeroForcingAligned_threeUserTwoByOne`,
  `InformationTheory.ae_exists_isZeroForcingAligned_twoUserSISO`.
- `InformationTheory.gouJafar_simo_interference_alignment`,
  `InformationTheory.tendsto_iaTotalStreamFraction`,
  `InformationTheory.ae_exists_isZeroForcingAligned_and_dof`.

## References

* Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John D. Matyjas, Zhi Ding, *Linear Precoder Design for
  MIMO Interference Channels with Finite-Alphabet Signaling*, arXiv:1307.4815 (2013) (source
  licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped BigOperators Matrix Topology
open Filter MeasureTheory

namespace InformationTheory

/-! ### Rational-dimension interference alignment parameters -/

section Parameters

/-- Antenna ratio parameter $\eta(N_T, N_R) = \lfloor \max(N_T, N_R) / \min(N_T, N_R) \rfloor$
for `NT` transmit antennas and `NR` receive antennas. -/
def iaEta (NT NR : ℕ) : ℕ :=
  max NT NR / min NT NR

/-- Definitional unfolding of `iaEta`. -/
lemma iaEta_def (NT NR : ℕ) : iaEta NT NR = max NT NR / min NT NR := by rfl

/-- When `0 < N`, equal antenna counts satisfy `iaEta N N = 1`. -/
@[simp, grind =]
theorem iaEta_self {N : ℕ} (hN : 0 < N) : iaEta N N = 1 := by
  rw [iaEta_def, max_self, min_self, Nat.div_self hN]

/-- When both `NT` and `NR` are positive, `0 < iaEta NT NR`. -/
theorem iaEta_pos {NT NR : ℕ} (hNT : 0 < NT) (hNR : 0 < NR) : 0 < iaEta NT NR := by
  rw [iaEta_def]
  exact Nat.div_pos min_le_max (lt_min hNT hNR)

/-- When `NT ≤ NR`, `iaEta NT NR = NR / NT`. -/
theorem iaEta_of_le {NT NR : ℕ} (h : NT ≤ NR) : iaEta NT NR = NR / NT := by
  rw [iaEta_def, max_eq_right h, min_eq_left h]

/-- Symmetry of `iaEta` in the transmit and receive antenna counts. -/
theorem iaEta_comm (NT NR : ℕ) : iaEta NT NR = iaEta NR NT := by
  rw [iaEta_def, iaEta_def, max_comm, min_comm]

/-- Rational-dimension exponent
$\rho(K, N_T, N_R) = K N_T \eta(N_T, N_R) (K N_T - \eta(N_T, N_R) - 1)$
controlling the symbol-extension monomial degree in Gou–Jafar SIMO alignment. -/
def iaRho (K NT NR : ℕ) : ℕ :=
  K * NT * iaEta NT NR * (K * NT - iaEta NT NR - 1)

/-- Definitional unfolding of `iaRho`. -/
lemma iaRho_def (K NT NR : ℕ) :
    iaRho K NT NR = K * NT * iaEta NT NR * (K * NT - iaEta NT NR - 1) := by rfl

/-- Symbol-extension block length $(\eta(N_T, N_R) + 1) (n + 1)^{\rho(K, N_T, N_R)}$ for
interference alignment at parameter `n`. -/
def iaExtensionLen (K NT NR n : ℕ) : ℕ :=
  (iaEta NT NR + 1) * (n + 1) ^ iaRho K NT NR

/-- Definitional unfolding of `iaExtensionLen`. -/
lemma iaExtensionLen_def (K NT NR n : ℕ) :
    iaExtensionLen K NT NR n = (iaEta NT NR + 1) * (n + 1) ^ iaRho K NT NR := by rfl

/-- The symbol-extension block length `iaExtensionLen K NT NR n` is always positive. -/
theorem iaExtensionLen_pos (K NT NR n : ℕ) : 0 < iaExtensionLen K NT NR n := by
  rw [iaExtensionLen_def]
  exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))

/-- Stream count allocated to the `s`-th SIMO sub-transmitter (`s : Fin (K * NT)`): the first
`iaEta NT NR + 1` sub-transmitters receive `iaEta NT NR * (n + 1) ^ iaRho K NT NR` streams, and
the remaining sub-transmitters receive `iaEta NT NR * n ^ iaRho K NT NR` streams. -/
def iaSIMOStreamLen (K NT NR n : ℕ) (s : Fin (K * NT)) : ℕ :=
  if s.val < iaEta NT NR + 1 then
    iaEta NT NR * (n + 1) ^ iaRho K NT NR
  else
    iaEta NT NR * n ^ iaRho K NT NR

/-- Definitional unfolding of `iaSIMOStreamLen`. -/
lemma iaSIMOStreamLen_def (K NT NR n : ℕ) (s : Fin (K * NT)) :
    iaSIMOStreamLen K NT NR n s =
      if s.val < iaEta NT NR + 1 then
        iaEta NT NR * (n + 1) ^ iaRho K NT NR
      else
        iaEta NT NR * n ^ iaRho K NT NR := by rfl

/-- Total stream count allocated to user `j : Fin K`, obtained by summing `iaSIMOStreamLen` over
its `NT` transmit antennas. -/
def iaUserStreamLen (K NT NR n : ℕ) (j : Fin K) : ℕ :=
  ∑ a : Fin NT, iaSIMOStreamLen K NT NR n (finProdFinEquiv (j, a))

/-- Definitional unfolding of `iaUserStreamLen`. -/
lemma iaUserStreamLen_def (K NT NR n : ℕ) (j : Fin K) :
    iaUserStreamLen K NT NR n j =
      ∑ a : Fin NT, iaSIMOStreamLen K NT NR n (finProdFinEquiv (j, a)) := by rfl

/-- Closed-form sum of per-user stream counts across all `K` users whenever
`iaEta NT NR + 1 ≤ K * NT`. -/
theorem sum_iaUserStreamLen_eq {K NT NR : ℕ} (h : iaEta NT NR + 1 ≤ K * NT) (n : ℕ) :
    ∑ j : Fin K, iaUserStreamLen K NT NR n j =
      (iaEta NT NR + 1) * (iaEta NT NR * (n + 1) ^ iaRho K NT NR) +
        (K * NT - (iaEta NT NR + 1)) * (iaEta NT NR * n ^ iaRho K NT NR) := by
  simp_rw [iaUserStreamLen_def]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv finProdFinEquiv _
    (fun s ↦ iaSIMOStreamLen K NT NR n s) (fun _ ↦ rfl)]
  simp_rw [iaSIMOStreamLen_def, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter (fun s : Fin (K * NT) ↦ s.val < iaEta NT NR + 1)).card =
      iaEta NT NR + 1 := by
    have hmap : Finset.univ.filter (fun s : Fin (K * NT) ↦ s.val < iaEta NT NR + 1) =
        (Finset.univ : Finset (Fin (iaEta NT NR + 1))).map
          ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hs ↦ ⟨⟨s.val, hs⟩, Fin.ext rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  have hcard_not : (Finset.univ.filter (fun s : Fin (K * NT) ↦ ¬ s.val < iaEta NT NR + 1)).card =
      K * NT - (iaEta NT NR + 1) := by
    have htot := Finset.card_filter_add_card_filter_not
      (fun s : Fin (K * NT) ↦ s.val < iaEta NT NR + 1) (s := Finset.univ)
    rw [Finset.card_fin, hcard] at htot
    omega
  rw [hcard, hcard_not]

end Parameters

/-! ### Time-varying block-diagonal matrices and zero-forcing alignment -/

section BlockMatrixAndAlignment

/-- Block-diagonal time-extended channel matrix formed from `ν` time slots of `nr × nt` matrices
`H : Fin ν → Matrix (Fin nr) (Fin nt) R`, indexed via `finProdFinEquiv`. -/
def timeVaryingBlockMatrix {ν nr nt : ℕ} {R : Type*} [Zero R]
    (H : Fin ν → Matrix (Fin nr) (Fin nt) R) : Matrix (Fin (ν * nr)) (Fin (ν * nt)) R :=
  Matrix.reindex
    ((Equiv.sigmaEquivProd (Fin ν) (Fin nr)).trans finProdFinEquiv)
    ((Equiv.sigmaEquivProd (Fin ν) (Fin nt)).trans finProdFinEquiv)
    (Matrix.blockDiagonal' H)

/-- Definitional unfolding of `timeVaryingBlockMatrix`. -/
lemma timeVaryingBlockMatrix_def {ν nr nt : ℕ} {R : Type*} [Zero R]
    (H : Fin ν → Matrix (Fin nr) (Fin nt) R) :
    timeVaryingBlockMatrix H =
      Matrix.reindex
        ((Equiv.sigmaEquivProd (Fin ν) (Fin nr)).trans finProdFinEquiv)
        ((Equiv.sigmaEquivProd (Fin ν) (Fin nt)).trans finProdFinEquiv)
        (Matrix.blockDiagonal' H) := by rfl

/-- Product-coordinate evaluation of `timeVaryingBlockMatrix H`. -/
@[simp, grind =]
theorem timeVaryingBlockMatrix_apply_prod {ν nr nt : ℕ} {R : Type*} [Zero R]
    (H : Fin ν → Matrix (Fin nr) (Fin nt) R) (t t' : Fin ν) (r : Fin nr) (c : Fin nt) :
    timeVaryingBlockMatrix H (finProdFinEquiv (t, r)) (finProdFinEquiv (t', c)) =
      if t = t' then H t r c else 0 := by
  rw [timeVaryingBlockMatrix_def, Matrix.reindex_apply]
  change Matrix.blockDiagonal' H
    (((Equiv.sigmaEquivProd (Fin ν) (Fin nr)).trans finProdFinEquiv).symm
      (finProdFinEquiv (t, r)))
    (((Equiv.sigmaEquivProd (Fin ν) (Fin nt)).trans finProdFinEquiv).symm
      (finProdFinEquiv (t', c))) = if t = t' then H t r c else 0
  have h1 : ((Equiv.sigmaEquivProd (Fin ν) (Fin nr)).trans finProdFinEquiv).symm
      (finProdFinEquiv (t, r)) = ⟨t, r⟩ := by
    simp
  have h2 : ((Equiv.sigmaEquivProd (Fin ν) (Fin nt)).trans finProdFinEquiv).symm
      (finProdFinEquiv (t', c)) = ⟨t', c⟩ := by
    simp
  rw [h1, h2]
  by_cases ht : t = t'
  · subst ht; simp
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ ht, ht]

/-- Entrywise evaluation of `timeVaryingBlockMatrix H` at raw indices `i` and `j`. -/
theorem timeVaryingBlockMatrix_apply {ν nr nt : ℕ} {R : Type*} [Zero R]
    (H : Fin ν → Matrix (Fin nr) (Fin nt) R) (i : Fin (ν * nr)) (j : Fin (ν * nt)) :
    timeVaryingBlockMatrix H i j =
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 then
        H (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
      else 0 := by
  have hi : finProdFinEquiv (finProdFinEquiv.symm i) = i := finProdFinEquiv.apply_symm_apply i
  have hj : finProdFinEquiv (finProdFinEquiv.symm j) = j := finProdFinEquiv.apply_symm_apply j
  conv_lhs => rw [← hi, ← hj]
  exact timeVaryingBlockMatrix_apply_prod H _ _ _ _

/-- Zero-forcing interference alignment condition for an `ι`-indexed interference channel
`H j i : Matrix (Mr j) (Mt i) R` with transmit precoding matrices `V i : Matrix (Mt i) (l i) R`
and receive combining matrices `U j : Matrix (Mr j) (l j) R`: all cross-user interference
products `(U j)ᴴ * H j i * V i` vanish (`i ≠ j`), while every direct-link effective channel
`(U j)ᴴ * H j j * V j` equals the identity matrix `1`. -/
structure IsZeroForcingAligned {ι : Type*} {Mt Mr l : ι → Type*} {R : Type*}
    [Semiring R] [Star R]
    [∀ j, Fintype (Mr j)] [∀ i, Fintype (Mt i)] [∀ j, DecidableEq (l j)]
    (H : ∀ j i : ι, Matrix (Mr j) (Mt i) R)
    (V : ∀ i : ι, Matrix (Mt i) (l i) R)
    (U : ∀ j : ι, Matrix (Mr j) (l j) R) : Prop where
  /-- Cross-link interference vanishes after receive combining and transmit precoding. -/
  zero_interf : ∀ j i : ι, i ≠ j → (U j)ᴴ * H j i * V i = 0
  /-- Direct-link effective channel equals the identity matrix on user `j`'s stream space. -/
  unit_signal : ∀ j : ι, (U j)ᴴ * H j j * V j = 1

/-- Equational characterization of `IsZeroForcingAligned`. -/
theorem isZeroForcingAligned_iff {ι : Type*} {Mt Mr l : ι → Type*} {R : Type*}
    [Semiring R] [Star R]
    [∀ j, Fintype (Mr j)] [∀ i, Fintype (Mt i)] [∀ j, DecidableEq (l j)]
    (H : ∀ j i : ι, Matrix (Mr j) (Mt i) R)
    (V : ∀ i : ι, Matrix (Mt i) (l i) R)
    (U : ∀ j : ι, Matrix (Mr j) (l j) R) :
    IsZeroForcingAligned H V U ↔
      (∀ j i : ι, i ≠ j → (U j)ᴴ * H j i * V i = 0) ∧
        (∀ j : ι, (U j)ᴴ * H j j * V j = 1) :=
  ⟨fun h ↦ ⟨h.zero_interf, h.unit_signal⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Receive-antenna rank bound for zero-forcing alignment: user `j`'s stream count cannot exceed
its receive space dimension `Fintype.card (Mr j)`. -/
theorem IsZeroForcingAligned.card_le_height {ι : Type*} {Mt Mr l : ι → Type*} {R : Type*}
    [CommSemiring R] [StrongRankCondition R] [Star R]
    [∀ j, Fintype (Mr j)] [∀ i, Fintype (Mt i)] [∀ j, Fintype (l j)] [∀ j, DecidableEq (l j)]
    {H : ∀ j i : ι, Matrix (Mr j) (Mt i) R}
    {V : ∀ i : ι, Matrix (Mt i) (l i) R}
    {U : ∀ j : ι, Matrix (Mr j) (l j) R}
    (h : IsZeroForcingAligned H V U) (j : ι) :
    Fintype.card (l j) ≤ Fintype.card (Mr j) := by
  calc
    Fintype.card (l j) = (1 : Matrix (l j) (l j) R).rank := Matrix.rank_one.symm
    _ = ((U j)ᴴ * H j j * V j).rank := by rw [h.unit_signal j]
    _ ≤ ((U j)ᴴ * H j j).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (U j)ᴴ.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Mr j) := Matrix.rank_le_card_width _

/-- Transmit-antenna rank bound for zero-forcing alignment: user `j`'s stream count cannot exceed
its transmit space dimension `Fintype.card (Mt j)`. -/
theorem IsZeroForcingAligned.card_le_width {ι : Type*} {Mt Mr l : ι → Type*} {R : Type*}
    [CommSemiring R] [StrongRankCondition R] [Star R]
    [∀ j, Fintype (Mr j)] [∀ i, Fintype (Mt i)] [∀ j, Fintype (l j)] [∀ j, DecidableEq (l j)]
    {H : ∀ j i : ι, Matrix (Mr j) (Mt i) R}
    {V : ∀ i : ι, Matrix (Mt i) (l i) R}
    {U : ∀ j : ι, Matrix (Mr j) (l j) R}
    (h : IsZeroForcingAligned H V U) (j : ι) :
    Fintype.card (l j) ≤ Fintype.card (Mt j) := by
  calc
    Fintype.card (l j) = (1 : Matrix (l j) (l j) R).rank := Matrix.rank_one.symm
    _ = ((U j)ᴴ * H j j * V j).rank := by rw [h.unit_signal j]
    _ ≤ (V j).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Mt j) := Matrix.rank_le_card_height _

end BlockMatrixAndAlignment

/-! ### Canonical product Lebesgue measure on time-varying MIMO channel tensors -/

section ChannelMeasure

/-- Canonical product Lebesgue measure on time-varying `K`-user `NR × NT` complex MIMO channel
sequences over `ν` time slots, `Fin ν → Fin K → Fin K → Fin NR → Fin NT → ℂ`. -/
def iaChannelMeasure (ν K NR NT : ℕ) :
    Measure (Fin ν → Fin K → Fin K → Fin NR → Fin NT → ℂ) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ ↦
    Measure.pi fun _ ↦ Measure.pi fun _ ↦ (volume : Measure ℂ)

/-- Definitional unfolding of `iaChannelMeasure`. -/
lemma iaChannelMeasure_def (ν K NR NT : ℕ) :
    iaChannelMeasure ν K NR NT =
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ ↦
        Measure.pi fun _ ↦ Measure.pi fun _ ↦ (volume : Measure ℂ) := by rfl

/-- The product Lebesgue measure `iaChannelMeasure ν K NR NT` is σ-finite. -/
theorem sigmaFinite_iaChannelMeasure (ν K NR NT : ℕ) :
    SigmaFinite (iaChannelMeasure ν K NR NT) := by
  rw [iaChannelMeasure_def]
  have h1 : ∀ _ : Fin NR, SigmaFinite (Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    fun _ ↦ Measure.pi.sigmaFinite _
  have h2 : ∀ _ : Fin K,
      SigmaFinite (Measure.pi fun _ : Fin NR ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    fun _ ↦ Measure.pi.sigmaFinite _
  have h3 : ∀ _ : Fin K, SigmaFinite (Measure.pi fun _ : Fin K ↦
      Measure.pi fun _ : Fin NR ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    fun _ ↦ Measure.pi.sigmaFinite _
  have h4 : ∀ _ : Fin ν, SigmaFinite (Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin K ↦
      Measure.pi fun _ : Fin NR ↦ Measure.pi fun _ : Fin NT ↦ (volume : Measure ℂ)) :=
    fun _ ↦ Measure.pi.sigmaFinite _
  exact Measure.pi.sigmaFinite _

end ChannelMeasure

/-! ### Sharpness counterexample (`K = 3, NT = 2, NR = 1`) and two-user SISO base case -/

section SharpnessAndBaseCase

private lemma iaEta_two_one : iaEta 2 1 = 2 := by
  rw [iaEta_def]
  decide

private lemma iaUserStreamLen_three_two_one_zero (n : ℕ) :
    iaUserStreamLen 3 2 1 n 0 = 4 * (n + 1) ^ iaRho 3 2 1 := by
  rw [iaUserStreamLen_def, Fin.sum_univ_two]
  simp_rw [iaSIMOStreamLen_def, iaEta_two_one]
  have h0 : (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))).val < 2 + 1 := by decide
  have h1 : (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))).val < 2 + 1 := by decide
  simp only [h0, h1, ↓reduceIte]
  ring

/-- Sharpness counterexample showing that the SIMO condition `NT ≤ NR` cannot be dropped from
Gou–Jafar alignment: when `K = 3`, `NT = 2`, and `NR = 1`, `iaUserStreamLen 3 2 1 n 0` equals
`4 * (n + 1) ^ iaRho 3 2 1`, which strictly exceeds the receive dimension
`3 * (n + 1) ^ iaRho 3 2 1 = iaExtensionLen 3 2 1 n * 1` for every channel realization `hSeq`. -/
theorem not_exists_isZeroForcingAligned_threeUserTwoByOne (n : ℕ)
    (hSeq : Fin (iaExtensionLen 3 2 1 n) → Fin 3 → Fin 3 → Fin 1 → Fin 2 → ℂ) :
    ¬ ∃ (V : ∀ j : Fin 3,
          Matrix (Fin (iaExtensionLen 3 2 1 n * 2)) (Fin (iaUserStreamLen 3 2 1 n j)) ℂ)
        (U : ∀ j : Fin 3,
          Matrix (Fin (iaExtensionLen 3 2 1 n * 1)) (Fin (iaUserStreamLen 3 2 1 n j)) ℂ),
      IsZeroForcingAligned
        (fun j i ↦ timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i))) V U := by
  rintro ⟨V, U, hAligned⟩
  have hle := hAligned.card_le_height 0
  simp only [Fintype.card_fin] at hle
  rw [iaUserStreamLen_three_two_one_zero, iaExtensionLen_def, iaEta_two_one] at hle
  have hpow : 0 < (n + 1) ^ iaRho 3 2 1 := Nat.pow_pos (Nat.succ_pos n)
  nlinarith

private lemma complex_volume_singleton (z : ℂ) : volume ({z} : Set ℂ) = 0 := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' ({z.re} ×ˢ {z.im}) = ({z} : Set ℂ) := by
    ext w
    simp [Complex.ext_iff]
  rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton z.re).prod (measurableSet_singleton z.im)).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, Real.volume_singleton,
    mul_zero]

private lemma ae_pi_mul_sub_ne_zero {ι : Type*} [Fintype ι]
    (i₀ i₁ i₂ i₃ : ι) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃) :
    ∀ᵐ y : ι → ℂ ∂volume, y i₀ * y i₁ - y i₂ * y i₃ ≠ 0 := by
  classical
  have h_eval_null : ∀ i : ι, ∀ᵐ y : ι → ℂ ∂volume, y i ≠ 0 := fun i ↦ by
    rw [ae_iff]
    have hset : {y : ι → ℂ | ¬ y i ≠ 0} = Function.eval i ⁻¹' ({0} : Set ℂ) := by
      ext y; simp
    rw [hset, volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ ↦ volume) (complex_volume_singleton 0)
  have h_imp : ∀ᵐ y : ι → ℂ ∂volume, y i₁ ≠ 0 → y i₀ * y i₁ - y i₂ * y i₃ ≠ 0 := by
    let S : Set (ι → ℂ) := {y | y i₁ ≠ 0 → y i₀ * y i₁ - y i₂ * y i₃ ≠ 0}
    have hS_meas : MeasurableSet S := by
      have hm1 : MeasurableSet {y : ι → ℂ | y i₁ = 0} :=
        (measurable_pi_apply i₁) (measurableSet_singleton 0)
      have hm2 : MeasurableSet {y : ι → ℂ | y i₀ * y i₁ - y i₂ * y i₃ ≠ 0} :=
        ((measurable_pi_apply i₀).mul (measurable_pi_apply i₁) |>.sub
          ((measurable_pi_apply i₂).mul (measurable_pi_apply i₃))) isOpen_ne.measurableSet
      have hEq : S = {y : ι → ℂ | y i₁ = 0} ∪ {y : ι → ℂ | y i₀ * y i₁ - y i₂ * y i₃ ≠ 0} := by
        ext y
        simp only [S, Set.mem_union, Set.mem_ofPred_eq]
        tauto
      rw [hEq]
      exact hm1.union hm2
    let e := Equiv.piSplitAt i₀ (fun _ : ι ↦ ℂ)
    have mp_split : MeasurePreserving e volume
        ((volume : Measure ℂ).prod (volume : Measure ({i // i ≠ i₀} → ℂ))) := by
      have h := TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ (volume : Measure ℂ)) i₀
      dsimp only [e]
      rw [← MeasurableEquiv.piSplitAt_toEquiv i₀ (fun _ : ι ↦ ℂ)]
      simpa only [← volume_pi, MeasurableEquiv.coe_toEquiv] using h
    have hswap : MeasurePreserving (Prod.swap ∘ e) volume
        ((volume : Measure ({i // i ≠ i₀} → ℂ)).prod (volume : Measure ℂ)) :=
      Measure.measurePreserving_swap.comp mp_split
    let T : Set (({i // i ≠ i₀} → ℂ) × ℂ) := {z | e.symm z.swap ∉ S}
    have he_symm_meas : Measurable (fun z : ({i // i ≠ i₀} → ℂ) × ℂ ↦ e.symm z.swap) := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hj : j = i₀
      · subst hj
        have heq : (fun z : ({i // i ≠ j} → ℂ) × ℂ ↦ e.symm z.swap j) = Prod.snd := by
          ext z; simp [e]
        rw [heq]
        exact measurable_snd
      · have heq : (fun z : ({i // i ≠ i₀} → ℂ) × ℂ ↦ e.symm z.swap j) =
            fun z ↦ z.1 ⟨j, hj⟩ := by
          ext z; simp [e, hj]
        rw [heq]
        exact (measurable_pi_apply (⟨j, hj⟩ : {i // i ≠ i₀})).comp measurable_fst
    have hT_meas : MeasurableSet T := he_symm_meas hS_meas.compl
    have hpre : (Prod.swap ∘ e) ⁻¹' T = Sᶜ := by
      ext y
      simp only [T, Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, Set.mem_compl_iff]
      rw [Prod.swap_swap, e.symm_apply_apply]
    rw [ae_iff, show {y : ι → ℂ | ¬ (y i₁ ≠ 0 → y i₀ * y i₁ - y i₂ * y i₃ ≠ 0)} = Sᶜ from rfl,
      ← hpre, hswap.measure_preimage hT_meas.nullMeasurableSet]
    have hae_T : ∀ᵐ z : ({i // i ≠ i₀} → ℂ) × ℂ ∂(volume.prod volume), z ∉ T := by
      rw [Measure.ae_prod_iff_ae_ae hT_meas.compl]
      refine Filter.Eventually.of_forall fun rest ↦ ?_
      by_cases hc1 : rest ⟨i₁, h01.symm⟩ = 0
      · refine Filter.Eventually.of_forall fun x₀ ↦ ?_
        simp only [T, Set.mem_ofPred_eq, not_not, Prod.swap_prod_mk]
        intro hne
        have hval : e.symm (x₀, rest) i₁ = rest ⟨i₁, h01.symm⟩ := by simp [e, h01.symm]
        exact False.elim (hne (hval.trans hc1))
      · have hae : ∀ᵐ x₀ : ℂ ∂volume,
            x₀ ≠ (rest ⟨i₂, h02.symm⟩ * rest ⟨i₃, h03.symm⟩) / rest ⟨i₁, h01.symm⟩ := by
          rw [ae_iff]
          simp only [not_ne_iff, Set.ofPred_eq_eq_singleton]
          exact complex_volume_singleton _
        refine hae.mono fun x₀ hx₀ ↦ ?_
        simp only [T, Set.mem_ofPred_eq, not_not, Prod.swap_prod_mk]
        have hi0 : e.symm (x₀, rest) i₀ = x₀ := by simp [e]
        have hi1 : e.symm (x₀, rest) i₁ = rest ⟨i₁, h01.symm⟩ := by simp [e, h01.symm]
        have hi2 : e.symm (x₀, rest) i₂ = rest ⟨i₂, h02.symm⟩ := by simp [e, h02.symm]
        have hi3 : e.symm (x₀, rest) i₃ = rest ⟨i₃, h03.symm⟩ := by simp [e, h03.symm]
        change e.symm (x₀, rest) ∈ S
        intro _
        simp only [hi0, hi1, hi2, hi3]
        intro hzero
        apply hx₀
        have hmul : x₀ * rest ⟨i₁, h01.symm⟩ = rest ⟨i₂, h02.symm⟩ * rest ⟨i₃, h03.symm⟩ :=
          sub_eq_zero.mp hzero
        exact (eq_div_iff hc1).mpr hmul
    simpa [ae_iff, T] using hae_T
  exact (h_eval_null i₁).mp (h_imp.mono fun y hy1 hy2 ↦ hy1 hy2)

private lemma ae_twoUserSISO_determinants :
    ∀ᵐ hSeq : (Fin 2 → Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℂ) ∂iaChannelMeasure 2 2 1 1,
      (hSeq 0 0 0 0 0 * hSeq 1 0 1 0 0 - hSeq 1 0 0 0 0 * hSeq 0 0 1 0 0 ≠ 0) ∧
      (hSeq 0 1 1 0 0 * hSeq 1 1 0 0 0 - hSeq 1 1 1 0 0 * hSeq 0 1 0 0 0 ≠ 0) := by
  let μ₀ : Measure ℂ := volume
  let m1 : Measure (Fin 1 → ℂ) := Measure.pi fun _ ↦ μ₀
  have _ : SigmaFinite m1 := Measure.pi.sigmaFinite _
  let m2 : Measure (Fin 1 → Fin 1 → ℂ) := Measure.pi fun _ ↦ m1
  have _ : SigmaFinite m2 := Measure.pi.sigmaFinite _
  let m3 : Measure (Fin 2 → Fin 1 → Fin 1 → ℂ) := Measure.pi fun _ ↦ m2
  have _ : SigmaFinite m3 := Measure.pi.sigmaFinite _
  let mp1 := TauCeti.measurePreserving_piCurry
    (X := fun (_ : Fin 2) (_ : Fin 2) ↦ (Fin 2 → Fin 1 → Fin 1 → ℂ)) (fun _ _ ↦ m3)
  let mp2 := TauCeti.measurePreserving_piCurry
    (X := fun (_ : (t : Fin 2) × Fin 2) (_ : Fin 2) ↦ (Fin 1 → Fin 1 → ℂ)) (fun _ _ ↦ m2)
  let mp3 := TauCeti.measurePreserving_piCurry
    (X := fun (_ : (p : (t : Fin 2) × Fin 2) × Fin 2) (_ : Fin 1) ↦ (Fin 1 → ℂ))
    (fun _ _ ↦ m1)
  let mp4 := TauCeti.measurePreserving_piCurry
    (X := fun (_ : (p : (q : (t : Fin 2) × Fin 2) × Fin 2) × Fin 1) (_ : Fin 1) ↦ ℂ)
    (fun _ _ ↦ μ₀)
  let e1 := MeasurableEquiv.piCurry
    (fun (_ : Fin 2) (_ : Fin 2) ↦ (Fin 2 → Fin 1 → Fin 1 → ℂ))
  let e2 := MeasurableEquiv.piCurry
    (fun (_ : (t : Fin 2) × Fin 2) (_ : Fin 2) ↦ (Fin 1 → Fin 1 → ℂ))
  let e3 := MeasurableEquiv.piCurry
    (fun (_ : (p : (t : Fin 2) × Fin 2) × Fin 2) (_ : Fin 1) ↦ (Fin 1 → ℂ))
  let e4 := MeasurableEquiv.piCurry
    (fun (_ : (p : (q : (t : Fin 2) × Fin 2) × Fin 2) × Fin 1) (_ : Fin 1) ↦ ℂ)
  let Idx := (p : (q : (r : (t : Fin 2) × Fin 2) × Fin 2) × Fin 1) × Fin 1
  let e := e4.trans (e3.trans (e2.trans e1))
  have mp_all : MeasurePreserving e (Measure.pi fun _ : Idx ↦ μ₀) (iaChannelMeasure 2 2 1 1) := by
    rw [iaChannelMeasure_def]
    exact mp1.comp (mp2.comp (mp3.comp mp4))
  have mp_symm : MeasurePreserving e.symm (iaChannelMeasure 2 2 1 1) volume := by
    rw [volume_pi]
    exact MeasurePreserving.symm e mp_all
  have hae1 : ∀ᵐ y : Idx → ℂ ∂volume,
      y ⟨⟨⟨⟨0, 0⟩, 0⟩, 0⟩, 0⟩ * y ⟨⟨⟨⟨1, 0⟩, 1⟩, 0⟩, 0⟩ -
        y ⟨⟨⟨⟨1, 0⟩, 0⟩, 0⟩, 0⟩ * y ⟨⟨⟨⟨0, 0⟩, 1⟩, 0⟩, 0⟩ ≠ 0 :=
    ae_pi_mul_sub_ne_zero (ι := Idx)
      ⟨⟨⟨⟨0, 0⟩, 0⟩, 0⟩, 0⟩ ⟨⟨⟨⟨1, 0⟩, 1⟩, 0⟩, 0⟩
      ⟨⟨⟨⟨1, 0⟩, 0⟩, 0⟩, 0⟩ ⟨⟨⟨⟨0, 0⟩, 1⟩, 0⟩, 0⟩
      (by decide) (by decide) (by decide)
  have hae2 : ∀ᵐ y : Idx → ℂ ∂volume,
      y ⟨⟨⟨⟨0, 1⟩, 1⟩, 0⟩, 0⟩ * y ⟨⟨⟨⟨1, 1⟩, 0⟩, 0⟩, 0⟩ -
        y ⟨⟨⟨⟨1, 1⟩, 1⟩, 0⟩, 0⟩ * y ⟨⟨⟨⟨0, 1⟩, 0⟩, 0⟩, 0⟩ ≠ 0 :=
    ae_pi_mul_sub_ne_zero (ι := Idx)
      ⟨⟨⟨⟨0, 1⟩, 1⟩, 0⟩, 0⟩ ⟨⟨⟨⟨1, 1⟩, 0⟩, 0⟩, 0⟩
      ⟨⟨⟨⟨1, 1⟩, 1⟩, 0⟩, 0⟩ ⟨⟨⟨⟨0, 1⟩, 0⟩, 0⟩, 0⟩
      (by decide) (by decide) (by decide)
  exact mp_symm.quasiMeasurePreserving.ae (hae1.and hae2)

private lemma iaRho_two_one_one : iaRho 2 1 1 = 0 := by
  rw [iaRho_def, iaEta_self Nat.one_pos]

private lemma iaExtensionLen_two_one_one (n : ℕ) : iaExtensionLen 2 1 1 n = 2 := by
  rw [iaExtensionLen_def, iaEta_self Nat.one_pos, iaRho_two_one_one, pow_zero, mul_one]

private lemma iaUserStreamLen_two_one_one (n : ℕ) (j : Fin 2) :
    iaUserStreamLen 2 1 1 n j = 1 := by
  rw [iaUserStreamLen_def, Fin.sum_univ_one, iaSIMOStreamLen_def, iaEta_self Nat.one_pos,
    iaRho_two_one_one]
  have hj : (finProdFinEquiv (j, (0 : Fin 1))).val < 1 + 1 := by
    fin_cases j <;> decide
  simp [hj]

private lemma ae_exists_isZeroForcingAligned_twoUserSISO_aux {ν : ℕ} (hν : ν = 2)
    {l : Fin 2 → ℕ} (hl : ∀ j, l j = 1) :
    ∀ᵐ hSeq : (Fin ν → Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℂ) ∂iaChannelMeasure ν 2 1 1,
      ∃ (V : ∀ j : Fin 2, Matrix (Fin (ν * 1)) (Fin (l j)) ℂ)
        (U : ∀ j : Fin 2, Matrix (Fin (ν * 1)) (Fin (l j)) ℂ),
        IsZeroForcingAligned
          (fun j i ↦ timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i))) V U := by
  have hl_eq : l = fun _ ↦ 1 := funext hl
  subst hν
  subst hl_eq
  refine ae_twoUserSISO_determinants.mono fun hSeq ⟨hd0, hd1⟩ ↦ ?_
  let a := hSeq 0 0 0 0 0
  let b := hSeq 1 0 0 0 0
  let c := hSeq 0 0 1 0 0
  let d := hSeq 1 0 1 0 0
  let e := hSeq 0 1 0 0 0
  let f := hSeq 1 1 0 0 0
  let g := hSeq 0 1 1 0 0
  let h := hSeq 1 1 1 0 0
  let d0 := a * d - b * c
  let d1 := g * f - h * e
  have hd0' : d0 ≠ 0 := hd0
  have hd1' : d1 ≠ 0 := hd1
  let V : ∀ _ : Fin 2, Matrix (Fin (2 * 1)) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let U0 : Matrix (Fin (2 * 1)) (Fin 1) ℂ :=
    Matrix.of fun k _ ↦ if k.val = 0 then star (d / d0) else star (-c / d0)
  let U1 : Matrix (Fin (2 * 1)) (Fin 1) ℂ :=
    Matrix.of fun k _ ↦ if k.val = 0 then star (f / d1) else star (-e / d1)
  let U : ∀ j : Fin 2, Matrix (Fin (2 * 1)) (Fin 1) ℂ := fun j ↦ if j = 0 then U0 else U1
  refine ⟨V, U, ?_⟩
  have hp0 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 1)) = 0 := by decide
  have hp1 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 1)) = 1 := by decide
  have hmul_entry : ∀ j i : Fin 2,
      ((U j)ᴴ * timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i)) * V i) 0 0 =
        star (U j 0 0) * hSeq 0 j i 0 0 + star (U j 1 0) * hSeq 1 j i 0 0 := by
    intro j i
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp_rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [timeVaryingBlockMatrix_apply_prod]
    simp [V, hp0, hp1, Matrix.conjTranspose_apply]
  have hU0_0 : U 0 0 0 = star (d / d0) := rfl
  have hU0_1 : U 0 1 0 = star (-c / d0) := rfl
  have hU1_0 : U 1 0 0 = star (f / d1) := rfl
  have hU1_1 : U 1 1 0 = star (-e / d1) := rfl
  constructor
  · intro j i hij
    ext r s
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0, Matrix.zero_apply, hmul_entry j i]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hj with rfl | rfl <;> rcases hi with rfl | rfl
    · exact absurd rfl hij
    · rw [hU0_0, hU0_1, star_star, star_star]
      field_simp [hd0']
      dsimp [c, d]
      ring
    · rw [hU1_0, hU1_1, star_star, star_star]
      field_simp [hd1']
      dsimp [e, f]
      ring
    · exact absurd rfl hij
  · intro j
    ext r s
    rw [Subsingleton.elim r 0, Subsingleton.elim s 0, Matrix.one_apply_eq, hmul_entry j j]
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [hU0_0, hU0_1, star_star, star_star]
      field_simp [hd0']
      dsimp [d0, a, b, c, d]
      ring
    · rw [hU1_0, hU1_1, star_star, star_star]
      field_simp [hd1']
      dsimp [d1, e, f, g, h]
      ring

/-- Unconditional two-user SISO base case: for every `n : ℕ`, almost every time-varying 2-user
SISO channel realization over `iaExtensionLen 2 1 1 n = 2` time slots admits zero-forcing
interference alignment with `iaUserStreamLen 2 1 1 n j = 1` stream per user. -/
theorem ae_exists_isZeroForcingAligned_twoUserSISO (n : ℕ) :
    ∀ᵐ hSeq : (Fin (iaExtensionLen 2 1 1 n) → Fin 2 → Fin 2 → Fin 1 → Fin 1 → ℂ)
      ∂iaChannelMeasure (iaExtensionLen 2 1 1 n) 2 1 1,
      ∃ (V : ∀ j : Fin 2,
          Matrix (Fin (iaExtensionLen 2 1 1 n * 1)) (Fin (iaUserStreamLen 2 1 1 n j)) ℂ)
        (U : ∀ j : Fin 2,
          Matrix (Fin (iaExtensionLen 2 1 1 n * 1)) (Fin (iaUserStreamLen 2 1 1 n j)) ℂ),
        IsZeroForcingAligned
          (fun j i ↦ timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i))) V U :=
  ae_exists_isZeroForcingAligned_twoUserSISO_aux
    (iaExtensionLen_two_one_one n) (iaUserStreamLen_two_one_one n)

end SharpnessAndBaseCase

/-! ### Gou–Jafar generic SIMO interference alignment and asymptotic DoF limit -/

section GouJafarAndDoF

private lemma gouJafar_simo_core {T M R n : ℕ} (hR : 0 < R) (hM : R + 1 ≤ M)
    (hT : T = (R + 1) * (n + 1) ^ (M * R * (M - R - 1))) :
    ∀ᵐ h : SIMOChanIdx T M R → ℂ ∂volume,
      ∃ (V : ∀ s : Fin M, Matrix (Fin T) (Fin (R * (if s.val < R + 1 then n + 1 else n) ^
          (M * R * (M - R - 1)))) ℂ)
        (U : ∀ s : Fin M, Matrix (Fin R × Fin T) (Fin (R * (if s.val < R + 1 then n + 1 else n) ^
          (M * R * (M - R - 1)))) ℂ),
        (∀ j i : Fin M, i ≠ j → (U j)ᴴ * simoBlockChanMat h j i * V i = 0) ∧
        (∀ j : Fin M, (U j)ᴴ * simoBlockChanMat h j j * V j = 1) := by
  classical
  have hRed1 : ∃ (D W : Fin R → Fin (R + 1) → ℂ),
      Function.Injective
        (Matrix.of fun (rp : Fin R × Fin (R + 1)) (col : (Fin R × Fin R) ⊕ Fin R) ↦
          match col with
          | Sum.inl (a, b) => if rp.1 = a then W b rp.2 else 0
          | Sum.inr b => D rp.1 rp.2 * W b rp.2).mulVec := by
    obtain ⟨D, W, hinj⟩ := exists_gouJafarCase1ReducedMatrix_mulVec_injective R
    refine ⟨D, W, ?_⟩
    have hEq : Matrix.of (fun (rp : Fin R × Fin (R + 1)) (col : (Fin R × Fin R) ⊕ Fin R) ↦
        match col with
        | Sum.inl (a, b) => if rp.1 = a then W b rp.2 else 0
        | Sum.inr b => D rp.1 rp.2 * W b rp.2) = gouJafarCase1ReducedMatrix R D W := by
      ext ⟨r, p⟩ (⟨a, b⟩ | b)
      · exact (gouJafarCase1ReducedMatrix_apply_inl R D W r p a b).symm
      · exact (gouJafarCase1ReducedMatrix_apply_inr R D W r p b).symm
    rwa [hEq]
  have hRed2 : ∃ (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ),
      Function.Injective
        (Matrix.of fun (rt : Fin R × Fin ((R + 1) * (n + 1) ^ R))
          (col : (Fin R × Fin R × (Fin R → Fin (n + 1))) ⊕
            ((Fin R × {e : Fin R → Fin (n + 1) // ∃ i : Fin R, e i = Fin.last n}) ⊕
             (Fin R × (Fin R → Fin n)))) ↦
          match col with
          | Sum.inl (a, b, e) =>
              if rt.1 = a then W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val else 0
          | Sum.inr (Sum.inl (b, e)) =>
              B rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e.val i).val
          | Sum.inr (Sum.inr (b, e)) =>
              D rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val).mulVec := by
    obtain ⟨B, D, W, hinj⟩ := exists_gouJafarReducedMatrix_mulVec_injective R hR n
    refine ⟨B, D, W, ?_⟩
    have hEq : Matrix.of (fun (rt : Fin R × Fin ((R + 1) * (n + 1) ^ R))
          (col : (Fin R × Fin R × (Fin R → Fin (n + 1))) ⊕
            ((Fin R × {e : Fin R → Fin (n + 1) // ∃ i : Fin R, e i = Fin.last n}) ⊕
             (Fin R × (Fin R → Fin n)))) ↦
          match col with
          | Sum.inl (a, b, e) =>
              if rt.1 = a then W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val else 0
          | Sum.inr (Sum.inl (b, e)) =>
              B rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e.val i).val
          | Sum.inr (Sum.inr (b, e)) =>
              D rt.1 rt.2 * W b rt.2 * ∏ i : Fin R, B i rt.2 ^ (e i).val) =
        gouJafarReducedMatrix R n B D W := by
      ext ⟨r, t⟩ (⟨a, b, e⟩ | ⟨b, e⟩ | ⟨b, e⟩)
      · exact (gouJafarReducedMatrix_apply_inl R n B D W r t a b e).symm
      · exact (gouJafarReducedMatrix_apply_inr_inl R n B D W r t b e).symm
      · exact (gouJafarReducedMatrix_apply_inr_inr R n B D W r t b e).symm
    convert hinj using 2
  have hGridAll : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      Function.Injective (Matrix.of fun (q k : ι → Fin (n + 1)) ↦
        ∏ e : ι, ((q e).val : ℂ) ^ (k e).val).mulVec := by
    intro ι _ _
    have hEq : Matrix.of (fun (q k : ι → Fin (n + 1)) ↦
        ∏ e : ι, ((q e).val : ℂ) ^ (k e).val) = monomialGridMatrix ι n := by
      ext q k; exact (monomialGridMatrix_apply ι n q k).symm
    rw [hEq]
    exact monomialGridMatrix_mulVec_injective ι n
  have hwit : ∀ j : Fin M,
      ∃ (h : SIMOChanIdx T M R → ℂ) (w : SIMOWIdx R T → ℂ),
        MvPolynomial.eval (Sum.elim h w) (iaAllRefDetPoly T M R hR hM) ≠ 0 ∧
        Function.Injective
          ((iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w))).mulVec := by
    intro j
    by_cases hj : j.val < R + 1
    · exact exists_case1_witness_of_reduced hR hM hT j hj hRed1 (hGridAll (IAVarIdx M R hR hM))
    · exact exists_case2_witness_of_reduced hR hM hT j (by omega) hRed2 hGridAll
  have hminor : ∀ j : Fin M,
      ∃ ι : (IAStreamCol M R hR hM n j ⊕ IAInterfCol M R hR hM n j) → Fin R × Fin T,
        ((iaFullPolyMat T M R hR hM n j).submatrix ι id).det ≠ 0 := by
    intro j
    obtain ⟨h, w, _, hinj⟩ := hwit j
    obtain ⟨ι, hdet⟩ := (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mp hinj
    refine ⟨ι, fun h0 ↦ hdet ?_⟩
    have hmap : (((iaFullPolyMat T M R hR hM n j).map
        (MvPolynomial.eval (Sum.elim h w))).submatrix ι id).det =
        MvPolynomial.eval (Sum.elim h w)
          (((iaFullPolyMat T M R hR hM n j).submatrix ι id).det) := by
      rw [RingHom.map_det]; rfl
    rw [hmap, h0, map_zero]
  choose ι hι using hminor
  have hall_ne : iaAllRefDetPoly T M R hR hM ≠ 0 := by
    obtain ⟨h, w, hne, _⟩ := hwit ⟨0, by omega⟩
    exact fun h0 ↦ hne (by rw [h0, map_zero])
  let P_tot : MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ :=
    iaAllRefDetPoly T M R hR hM *
      ∏ j : Fin M, ((iaFullPolyMat T M R hR hM n j).submatrix (ι j) id).det
  have hP_tot_ne : P_tot ≠ 0 :=
    mul_ne_zero hall_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hι j)
  obtain ⟨w₀, hw₀⟩ := exists_mvPolynomial_eval_snd_ne_zero hP_tot_ne
  have hae_eval : ∀ᵐ h : SIMOChanIdx T M R → ℂ ∂volume,
      MvPolynomial.eval h
        (MvPolynomial.eval₂ MvPolynomial.C
          (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (w₀ t))) P_tot) ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using MvPolynomial.volume_setOfPred_eval_eq_zero _ hw₀
  refine hae_eval.mono fun h hh ↦ ?_
  have heval_eq : ∀ p : MvPolynomial (SIMOChanIdx T M R ⊕ SIMOWIdx R T) ℂ,
      MvPolynomial.eval h
          (MvPolynomial.eval₂ MvPolynomial.C
            (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (w₀ t))) p) =
        MvPolynomial.eval (Sum.elim h w₀) p := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      simp only [MvPolynomial.eval₂_monomial, MvPolynomial.eval_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_monomial]
      congr 1
      rw [Finsupp.prod, Finsupp.prod, map_prod]
      refine Finset.prod_congr rfl fun idx _ ↦ ?_
      cases idx <;> simp
    | add p q hp hq => simp [map_add, hp, hq]
  rw [heval_eq] at hh
  have hall_h : MvPolynomial.eval (Sum.elim h w₀) (iaAllRefDetPoly T M R hR hM) ≠ 0 :=
    fun h0 ↦ hh (by simp only [P_tot, map_mul, h0, zero_mul])
  have hdet_h : ∀ j : Fin M,
      (((iaFullPolyMat T M R hR hM n j).map
        (MvPolynomial.eval (Sum.elim h w₀))).submatrix (ι j) id).det ≠ 0 := by
    intro j h0
    apply hh
    have hmap : MvPolynomial.eval (Sum.elim h w₀)
        (((iaFullPolyMat T M R hR hM n j).submatrix (ι j) id).det) = 0 := by
      rw [RingHom.map_det]; exact h0
    simp only [P_tot, map_mul, map_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hmap, mul_zero]
  have hL : ∀ j : Fin M, ∃ L : Matrix (IAStreamCol M R hR hM n j ⊕ IAInterfCol M R hR hM n j)
      (Fin R × Fin T) ℂ,
      L * (iaFullPolyMat T M R hR hM n j).map (MvPolynomial.eval (Sum.elim h w₀)) = 1 := by
    intro j
    exact exists_leftInverse_of_mulVec_injective
      ((mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨ι j, hdet_h j⟩)
  choose L hL using hL
  let eCol : ∀ s : Fin M,
      IAStreamCol M R hR hM n s ≃
        Fin (R * (if s.val < R + 1 then n + 1 else n) ^ (M * R * (M - R - 1))) :=
    fun s ↦ Fintype.equivOfCardEq (by rw [card_iaStreamCol, Fintype.card_fin])
  let V : ∀ s : Fin M,
      Matrix (Fin T) (Fin (R * (if s.val < R + 1 then n + 1 else n) ^
        (M * R * (M - R - 1)))) ℂ :=
    fun s ↦ (iaSIMOPrecoder T M R hR hM n h w₀ s).submatrix id (eCol s).symm
  let U : ∀ j : Fin M,
      Matrix (Fin R × Fin T) (Fin (R * (if j.val < R + 1 then n + 1 else n) ^
        (M * R * (M - R - 1)))) ℂ :=
    fun j ↦ ((L j).submatrix (Sum.inl ∘ (eCol j).symm) id)ᴴ
  refine ⟨V, U, ?_, ?_⟩
  · intro j i hij
    obtain ⟨C, hC⟩ := iaInterf_in_colSpan T M R hR hM n h w₀ hall_h j i hij
    have hUV : (U j)ᴴ * (simoBlockChanMat h j i * iaSIMOPrecoder T M R hR hM n h w₀ i) = 0 := by
      rw [hC, ← Matrix.mul_assoc]
      have hzero : (U j)ᴴ * ((iaFullPolyMat T M R hR hM n j).map
          (MvPolynomial.eval (Sum.elim h w₀))).submatrix id Sum.inr = 0 := by
        ext r c
        have hmul := congr_fun (congr_fun (hL j) (Sum.inl ((eCol j).symm r))) (Sum.inr c)
        simpa [U, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.submatrix_apply,
          Matrix.one_apply] using hmul
      rw [hzero, Matrix.zero_mul]
    rw [Matrix.mul_assoc]
    ext r c
    have hstep := congr_fun (congr_fun hUV r) ((eCol i).symm c)
    simpa [V, Matrix.mul_apply, Matrix.submatrix_apply] using hstep
  · intro j
    rw [Matrix.mul_assoc]
    ext r c
    have hmul := congr_fun (congr_fun (hL j) (Sum.inl ((eCol j).symm r)))
      (Sum.inl ((eCol j).symm c))
    have hinl := iaFullPolyMat_eval_submatrix_inl T M R hR hM n j h w₀
    have hent : ((U j)ᴴ * (simoBlockChanMat h j j * iaSIMOPrecoder T M R hR hM n h w₀ j))
        r ((eCol j).symm c) = (1 : Matrix _ _ ℂ) r c := by
      rw [← hinl]
      simpa [U, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.one_apply, (eCol j).symm.injective.eq_iff] using hmul
    simpa [V, Matrix.mul_apply, Matrix.submatrix_apply] using hent

/-- **Gou–Jafar SIMO interference alignment theorem** (T. Gou and S. A. Jafar, "Degrees of
Freedom of the $K$ User $M \times N$ MIMO Interference Channel," *IEEE Trans. Inform. Theory*,
vol. 56, no. 12, pp. 6040–6057, Dec. 2010, Theorem 3 & Appendix A): for `0 < NT`, `NT ≤ NR`,
`iaEta NT NR < K`, and any extension parameter `n : ℕ`, almost every complex channel realization
over `iaExtensionLen K NT NR n` time slots admits zero-forcing alignment achieving
`iaUserStreamLen K NT NR n j` streams for each user `j : Fin K`. -/
theorem gouJafar_simo_interference_alignment {K NT NR : ℕ} (hNT : 0 < NT)
    (hNR : NT ≤ NR) (hK : iaEta NT NR < K) (n : ℕ) :
    ∀ᵐ hSeq : (Fin (iaExtensionLen K NT NR n) → Fin K → Fin K → Fin NR → Fin NT → ℂ)
      ∂iaChannelMeasure (iaExtensionLen K NT NR n) K NR NT,
      ∃ (V : ∀ j : Fin K,
          Matrix (Fin (iaExtensionLen K NT NR n * NT)) (Fin (iaUserStreamLen K NT NR n j)) ℂ)
        (U : ∀ j : Fin K,
          Matrix (Fin (iaExtensionLen K NT NR n * NR)) (Fin (iaUserStreamLen K NT NR n j)) ℂ),
        IsZeroForcingAligned
          (fun j i ↦ timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i))) V U := by
  have hη : iaEta NT NR = NR / NT := iaEta_of_le hNR
  have hR : 0 < NR / NT := by rw [← hη]; exact iaEta_pos hNT (lt_of_lt_of_le hNT hNR)
  have hM : NR / NT + 1 ≤ K * NT := by
    have h1 : NR / NT + 1 ≤ K := by omega
    exact h1.trans (Nat.le_mul_of_pos_right K hNT)
  have hT_eq : iaExtensionLen K NT NR n =
      (NR / NT + 1) * (n + 1) ^ (K * NT * (NR / NT) * (K * NT - NR / NT - 1)) := by
    rw [iaExtensionLen_def, iaRho_def, hη]
  have hd_eq : ∀ s : Fin (K * NT), iaSIMOStreamLen K NT NR n s =
      NR / NT * (if s.val < NR / NT + 1 then n + 1 else n) ^
        (K * NT * (NR / NT) * (K * NT - NR / NT - 1)) := fun s ↦ by
    rw [iaSIMOStreamLen_def, iaRho_def, hη]
    split_ifs <;> rfl
  have hcore := gouJafar_simo_core (T := iaExtensionLen K NT NR n) (M := K * NT)
    (R := NR / NT) (n := n) hR hM hT_eq
  have hcore_T : ∀ᵐ h : SIMOChanIdx (iaExtensionLen K NT NR n) (K * NT) (NR / NT) → ℂ ∂volume,
      ∃ (V : ∀ s : Fin (K * NT),
          Matrix (Fin (iaExtensionLen K NT NR n)) (Fin (iaSIMOStreamLen K NT NR n s)) ℂ)
        (U : ∀ s : Fin (K * NT),
          Matrix (Fin (NR / NT) × Fin (iaExtensionLen K NT NR n))
            (Fin (iaSIMOStreamLen K NT NR n s)) ℂ),
        (∀ j i : Fin (K * NT), i ≠ j → (U j)ᴴ * simoBlockChanMat h j i * V i = 0) ∧
        (∀ j : Fin (K * NT), (U j)ᴴ * simoBlockChanMat h j j * V j = 1) := by
    refine hcore.mono fun h ⟨V, U, hz, hu⟩ ↦ ?_
    refine ⟨fun s ↦ (V s).submatrix id (finCongr (hd_eq s)),
      fun s ↦ (U s).submatrix id (finCongr (hd_eq s)), ?_, ?_⟩
    · intro j i hij
      ext r c
      have h0 := congr_fun (congr_fun (hz j i hij) (finCongr (hd_eq j) r)) (finCongr (hd_eq i) c)
      simpa [Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply] using h0
    · intro j
      ext r c
      have h1 := congr_fun (congr_fun (hu j) (finCongr (hd_eq j) r)) (finCongr (hd_eq j) c)
      simpa [Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  rw [iaChannelMeasure_def]
  refine (ae_simoSubChannel_of_ae_volume hNT hNR hcore_T).mono fun hSeq hsimo ↦ ?_
  obtain ⟨V_simo, U_simo, hz, hu⟩ := hsimo
  obtain ⟨V, U, hzero, hunit⟩ := exists_mimo_zf_of_simo_zf hNT hNR hSeq
    (iaSIMOStreamLen K NT NR n) V_simo U_simo hz hu
  refine ⟨fun j ↦ (V j).submatrix id (finCongr (iaUserStreamLen_def K NT NR n j)),
    fun j ↦ (U j).submatrix id (finCongr (iaUserStreamLen_def K NT NR n j)), ?_, ?_⟩
  · intro j i hij
    ext r c
    have h0 := congr_fun (congr_fun (hzero j i hij)
      (finCongr (iaUserStreamLen_def K NT NR n j) r))
      (finCongr (iaUserStreamLen_def K NT NR n i) c)
    simpa [timeVaryingBlockMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply] using h0
  · intro j
    ext r c
    have h1 := congr_fun (congr_fun (hunit j)
      (finCongr (iaUserStreamLen_def K NT NR n j) r))
      (finCongr (iaUserStreamLen_def K NT NR n j) c)
    simpa [timeVaryingBlockMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply] using h1

/-- Asymptotic total normalized stream fraction for Gou–Jafar SIMO alignment: whenever
`0 < NT` and `iaEta NT NR < K`, the ratio of total aligned streams to channel extension length
converges as `n → ∞` to `(η(N_T, N_R) / (η(N_T, N_R) + 1)) * K * N_T`. -/
theorem tendsto_iaTotalStreamFraction {K NT NR : ℕ} (hNT : 0 < NT) (hK : iaEta NT NR < K) :
    Tendsto
      (fun n ↦
        (∑ j : Fin K, (iaUserStreamLen K NT NR n j : ℝ)) / (iaExtensionLen K NT NR n : ℝ))
      atTop (𝓝 (((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * (K * NT : ℝ))) := by
  have hle : iaEta NT NR + 1 ≤ K * NT := by
    have h1 : iaEta NT NR + 1 ≤ K := hK
    have h2 : K ≤ K * NT := Nat.le_mul_of_pos_right K hNT
    exact h1.trans h2
  let η : ℝ := (iaEta NT NR : ℝ)
  let ρ : ℕ := iaRho K NT NR
  have hη1 : (η + 1 : ℝ) ≠ 0 := by positivity
  have hratio : ∀ n : ℕ,
      (∑ j : Fin K, (iaUserStreamLen K NT NR n j : ℝ)) / (iaExtensionLen K NT NR n : ℝ) =
        η + (((K * NT : ℝ) - (η + 1)) * η / (η + 1)) * (((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) := by
    intro n
    have hsum_nat := sum_iaUserStreamLen_eq hle n
    have hsum_real : (∑ j : Fin K, (iaUserStreamLen K NT NR n j : ℝ)) =
        (η + 1) * (η * ((n : ℝ) + 1) ^ ρ) +
          ((K * NT : ℝ) - (η + 1)) * (η * (n : ℝ) ^ ρ) := by
      rw [← Nat.cast_sum, hsum_nat]
      push_cast [η, ρ]
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hext_real : (iaExtensionLen K NT NR n : ℝ) = (η + 1) * ((n : ℝ) + 1) ^ ρ := by
      rw [iaExtensionLen_def]
      push_cast [η, ρ]
      rfl
    have hpow_ne : ((n : ℝ) + 1) ^ ρ ≠ 0 := by positivity
    rw [hsum_real, hext_real, div_pow]
    field_simp
  simp_rw [hratio]
  have htend_base : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have htend_pow : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) ^ ρ) atTop (𝓝 ((1 : ℝ) ^ ρ)) :=
    htend_base.pow ρ
  rw [one_pow] at htend_pow
  have hlim_eq : η + (((K * NT : ℝ) - (η + 1)) * η / (η + 1)) * 1 =
      (η / (η + 1)) * (K * NT : ℝ) := by
    field_simp
    ring
  rw [← hlim_eq]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul htend_pow)

/-- Combined Gou–Jafar SIMO alignment and asymptotic degrees-of-freedom corollary: for `0 < NT`,
`NT ≤ NR`, and `iaEta NT NR < K`, almost every complex channel sequence at every extension index
`n : ℕ` admits zero-forcing alignment and the normalized total stream count converges to
`(η(N_T, N_R) / (η(N_T, N_R) + 1)) * K * N_T`. -/
theorem ae_exists_isZeroForcingAligned_and_dof {K NT NR : ℕ} (hNT : 0 < NT)
    (hNR : NT ≤ NR) (hK : iaEta NT NR < K) :
    (∀ n : ℕ,
      ∀ᵐ hSeq : (Fin (iaExtensionLen K NT NR n) → Fin K → Fin K → Fin NR → Fin NT → ℂ)
        ∂iaChannelMeasure (iaExtensionLen K NT NR n) K NR NT,
        ∃ (V : ∀ j : Fin K,
            Matrix (Fin (iaExtensionLen K NT NR n * NT))
              (Fin (iaUserStreamLen K NT NR n j)) ℂ)
          (U : ∀ j : Fin K,
            Matrix (Fin (iaExtensionLen K NT NR n * NR))
              (Fin (iaUserStreamLen K NT NR n j)) ℂ),
          IsZeroForcingAligned
            (fun j i ↦ timeVaryingBlockMatrix (fun t ↦ Matrix.of (hSeq t j i))) V U) ∧
    Tendsto
      (fun n ↦
        (∑ j : Fin K, (iaUserStreamLen K NT NR n j : ℝ)) / (iaExtensionLen K NT NR n : ℝ))
      atTop (𝓝 (((iaEta NT NR : ℝ) / ((iaEta NT NR : ℝ) + 1)) * (K * NT : ℝ))) :=
  ⟨fun n ↦ gouJafar_simo_interference_alignment hNT hNR hK n,
    tendsto_iaTotalStreamFraction hNT hK⟩

end GouJafarAndDoF

end InformationTheory

end
