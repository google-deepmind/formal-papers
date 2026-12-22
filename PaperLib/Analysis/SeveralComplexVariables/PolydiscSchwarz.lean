module

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.PiBall

/-!
# Polydisc Schur Functions, Schwarz--Pick Bounds, and the Euler Operator

This module develops foundational complex-analytic tools on the unit polydisc
`Metric.ball (0 : Fin n → ℂ) 1` in $\mathbb{C}^n$:

* `Complex.IsPolydiscSchur` and `Complex.IsPolydiscStrictSchur`: holomorphic functions on the unit
  polydisc with supremum bound `≤ 1` and strict bound `< 1`, together with slice, coordinate
  update, and polydisc Möbius automorphism stability lemmas.
* `Complex.eulerDeriv`: the radial (Euler) derivative operator
  $Df(z) = \sum_{k=0}^{n-1} z_k \frac{\partial f}{\partial z_k}(z)$ and its identification
  with `fderiv ℂ f z z`.
* `Complex.IsPolydiscSchur.norm_le_add_div_one_add_mul`: the multidimensional Schwarz--Pick origin
  bound `‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)` on the unit polydisc.
* `Complex.IsPolydiscSchur.norm_le_pow_of_vanish`: the higher-order zero Schwarz lemma
  `‖f z‖ ≤ ‖z‖ ^ k` when all Taylor coefficients of degree `< k` vanish at the origin.
* `Complex.IsPolydiscSchur.norm_holomorphicTaylorCoeff_le`: the multidimensional Wiener
  coefficient inequality `‖c_α(f, 0)‖ ≤ 1 - ‖f 0‖ ^ 2` for every nonzero multi-index `α`.
* `Complex.IsPolydiscSchur.norm_partialDerivVec_le` and
  `Complex.IsPolydiscSchur.norm_eulerDeriv_le`: the Liu--Chen higher-order Schwarz--Pick partial
  derivative estimate and the radial Euler derivative growth bound.

## Main declarations

* `Complex.IsPolydiscSchur`, `Complex.IsPolydiscStrictSchur`
* `Complex.eulerDeriv`, `Complex.eulerDeriv_eq_fderiv_apply`
* `Complex.IsPolydiscSchur.norm_le_add_div_one_add_mul`
* `Complex.IsPolydiscSchur.norm_le_pow_of_vanish`
* `Complex.IsPolydiscSchur.norm_holomorphicTaylorCoeff_le`
* `Complex.IsPolydiscSchur.norm_partialDerivVec_le`,
  `Complex.IsPolydiscStrictSchur.norm_partialDerivVec_le`
* `Complex.IsPolydiscSchur.norm_eulerDeriv_le`,
  `Complex.IsPolydiscStrictSchur.norm_eulerDeriv_le`

## References

* Molla Basir Ahamed, Sujoy Majumder, Nabadwip Sarkar, *Sharp Bohr-Rogosinski radii for Schwarz
  functions and Euler operators in C^n*, arXiv:2601.06630 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset Function Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### Section 1: Polydisc Schur Classes and Slice Stability -/

section PolydiscSchur

/-- Predicate stating that `f : (Fin n → ℂ) → ℂ` is holomorphic on the unit polydisc
`Metric.ball (0 : Fin n → ℂ) 1` and satisfies `‖f z‖ ≤ 1` there. -/
def IsPolydiscSchur (n : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ ≤ 1

/-- Definitional expansion of `Complex.IsPolydiscSchur`. -/
theorem isPolydiscSchur_def (n : ℕ) (f : (Fin n → ℂ) → ℂ) :
    IsPolydiscSchur n f =
      (DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ ≤ 1) := by
  rw [IsPolydiscSchur]

/-- Characterization of `Complex.IsPolydiscSchur`. -/
@[simp, grind =]
theorem isPolydiscSchur_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsPolydiscSchur n f ↔
      DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ ≤ 1 := by
  rw [IsPolydiscSchur]

/-- Predicate stating that `f : (Fin n → ℂ) → ℂ` is holomorphic on the unit polydisc
`Metric.ball (0 : Fin n → ℂ) 1` and satisfies `‖f z‖ < 1` there. -/
def IsPolydiscStrictSchur (n : ℕ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ < 1

/-- Definitional expansion of `Complex.IsPolydiscStrictSchur`. -/
theorem isPolydiscStrictSchur_def (n : ℕ) (f : (Fin n → ℂ) → ℂ) :
    IsPolydiscStrictSchur n f =
      (DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ < 1) := by
  rw [IsPolydiscStrictSchur]

/-- Characterization of `Complex.IsPolydiscStrictSchur`. -/
@[simp, grind =]
theorem isPolydiscStrictSchur_iff {n : ℕ} {f : (Fin n → ℂ) → ℂ} :
    IsPolydiscStrictSchur n f ↔
      DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z ∈ ball (0 : Fin n → ℂ) 1, ‖f z‖ < 1 := by
  rw [IsPolydiscStrictSchur]

private lemma pi_mem_ball_zero_iff {n : ℕ} {z : Fin n → ℂ} {r : ℝ} (hr : 0 < r) :
    z ∈ ball (0 : Fin n → ℂ) r ↔ ∀ i : Fin n, ‖z i‖ < r := by
  rw [mem_ball, dist_pi_lt_iff hr]
  simp [dist_zero_right]

namespace IsPolydiscSchur

/-- Holomorphy on the unit polydisc for `IsPolydiscSchur`. -/
theorem differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f) :
    DifferentiableOn ℂ f (ball 0 1) :=
  (isPolydiscSchur_iff.mp hf).1

/-- Pointwise bound `‖f z‖ ≤ 1` on the unit polydisc. -/
theorem norm_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) : ‖f z‖ ≤ 1 :=
  (isPolydiscSchur_iff.mp hf).2 z hz

/-- Origin bound `‖f 0‖ ≤ 1` for `IsPolydiscSchur`. -/
theorem norm_apply_zero_le_one {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f) :
    ‖f 0‖ ≤ 1 := hf.norm_le_one (mem_ball_self zero_lt_one)

/-- Analyticity at any point of the unit polydisc for `IsPolydiscSchur`. -/
theorem analyticAt {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) : AnalyticAt ℂ f z :=
  hf.differentiableOn.analyticAt_of_finiteDimensional (isOpen_ball.mem_nhds hz)

/-- Congruence of `IsPolydiscSchur` on `Metric.ball 0 1`. -/
theorem congr {n : ℕ} {f g : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    (hfg : EqOn f g (ball 0 1)) : IsPolydiscSchur n g :=
  isPolydiscSchur_iff.mpr
    ⟨hf.differentiableOn.congr hfg.symm, fun z hz ↦ by rw [← hfg hz]; exact hf.norm_le_one hz⟩

/-- Slice restriction `ζ ↦ f (ζ • u)` of a polydisc Schur map is a `Complex.IsDiskSchur` map
whenever `‖u‖ ≤ 1`. -/
theorem isDiskSchur_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {u : Fin n → ℂ} (hu : ‖u‖ ≤ 1) : IsDiskSchur (fun ζ : ℂ ↦ f (ζ • u)) := by
  have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • u) (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg ζ) hu).trans_lt (mem_ball_zero_iff.mp hζ)
  have hdiff : DifferentiableOn ℂ (fun ζ : ℂ ↦ ζ • u) (ball 0 1) :=
    (differentiable_id.smul_const u).differentiableOn
  exact isDiskSchur_iff.mpr
    ⟨hf.differentiableOn.comp hdiff hmaps, fun ζ hζ ↦ hf.norm_le_one (hmaps hζ)⟩

/-- Coordinate slice `ζ ↦ f (Function.update z k ζ)` is `Complex.IsDiskSchur` for any
`z ∈ Metric.ball 0 1` and `k : Fin n`. -/
theorem isDiskSchur_update {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) (k : Fin n) :
    IsDiskSchur (fun ζ : ℂ ↦ f (Function.update z k ζ)) := by
  have hz_coord : ∀ i, ‖z i‖ < 1 := (pi_mem_ball_zero_iff zero_lt_one).mp hz
  have hmaps : MapsTo (Function.update z k) (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rw [pi_mem_ball_zero_iff zero_lt_one]
    intro i
    by_cases hik : i = k
    · subst hik; simpa using mem_ball_zero_iff.mp hζ
    · simp [Function.update_of_ne hik, hz_coord i]
  have hdiff : DifferentiableOn ℂ (Function.update z k) (ball 0 1) := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    by_cases hik : i = k
    · subst hik
      exact (differentiableOn_id (s := ball (0 : ℂ) 1)).congr fun _ _ ↦ by simp
    · simp [Function.update_of_ne hik]
  exact isDiskSchur_iff.mpr
    ⟨hf.differentiableOn.comp hdiff hmaps, fun ζ hζ ↦ hf.norm_le_one (hmaps hζ)⟩

/-- Precomposition of a polydisc Schur map with the polydisc Möbius automorphism centered at `c`
(`c ∈ ball 0 1`) preserves `IsPolydiscSchur`. -/
theorem comp_moebius {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {c : Fin n → ℂ} (hc : c ∈ ball (0 : Fin n → ℂ) 1) :
    IsPolydiscSchur n (fun w ↦ f (fun i ↦ (w i + c i) / (1 + starRingEnd ℂ (c i) * w i))) := by
  have hc_coord : ∀ i, ‖-c i‖ < 1 := fun i ↦ by
    simpa [norm_neg] using (pi_mem_ball_zero_iff zero_lt_one).mp hc i
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun w i ↦ (w i - (-c i)) / (1 - starRingEnd ℂ (-c i) * w i)
  have hΦ_eq : (fun w ↦ f (fun i ↦ (w i + c i) / (1 + starRingEnd ℂ (c i) * w i))) =
      fun w ↦ f (Φ w) := by
    ext w; congr 1; ext i; simp [Φ, sub_neg_eq_add, map_neg, neg_mul]
  rw [hΦ_eq]
  have hmaps : MapsTo Φ (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [pi_mem_ball_zero_iff zero_lt_one]
    intro i
    have hwi : w i ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((pi_mem_ball_zero_iff zero_lt_one).mp hw i)
    exact mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (hc_coord i) hwi)
  have hdiff : DifferentiableOn ℂ Φ (ball 0 1) := by
    refine differentiableOn_pi.mpr fun i ↦ ?_
    have hi : DifferentiableOn ℂ
        (fun x : ℂ ↦ (x - (-c i)) / (1 - starRingEnd ℂ (-c i) * x)) (ball 0 1) :=
      TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one (hc_coord i)
    have hproj : DifferentiableOn ℂ (fun w : Fin n → ℂ ↦ w i) (ball 0 1) :=
      (differentiable_apply i).differentiableOn
    have hproj_maps : MapsTo (fun w : Fin n → ℂ ↦ w i) (ball 0 1) (ball 0 1) := fun w hw ↦
      mem_ball_zero_iff.mpr ((pi_mem_ball_zero_iff zero_lt_one).mp hw i)
    exact hi.comp hproj hproj_maps
  exact isPolydiscSchur_iff.mpr
    ⟨hf.differentiableOn.comp hdiff hmaps, fun w hw ↦ hf.norm_le_one (hmaps hw)⟩

end IsPolydiscSchur

namespace IsPolydiscStrictSchur

/-- Holomorphy on the unit polydisc for `IsPolydiscStrictSchur`. -/
theorem differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscStrictSchur n f) :
    DifferentiableOn ℂ f (ball 0 1) :=
  (isPolydiscStrictSchur_iff.mp hf).1

/-- Strict pointwise bound `‖f z‖ < 1` on the unit polydisc. -/
theorem norm_lt_one {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscStrictSchur n f)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) : ‖f z‖ < 1 :=
  (isPolydiscStrictSchur_iff.mp hf).2 z hz

/-- Every strict polydisc Schur map is a polydisc Schur map. -/
theorem isPolydiscSchur {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscStrictSchur n f) :
    IsPolydiscSchur n f :=
  isPolydiscSchur_iff.mpr ⟨hf.differentiableOn, fun _ hz ↦ (hf.norm_lt_one hz).le⟩

end IsPolydiscStrictSchur

/-- Constant maps `fun _ ↦ c` belong to `IsPolydiscSchur n` iff `‖c‖ ≤ 1`. -/
theorem isPolydiscSchur_const_iff (n : ℕ) (c : ℂ) :
    IsPolydiscSchur n (fun _ ↦ c) ↔ ‖c‖ ≤ 1 :=
  ⟨fun h ↦ h.norm_apply_zero_le_one,
   fun hc ↦ isPolydiscSchur_iff.mpr ⟨differentiableOn_const c, fun _ _ ↦ hc⟩⟩

/-- The zero function belongs to `IsPolydiscStrictSchur n`. -/
theorem isPolydiscStrictSchur_zero (n : ℕ) :
    IsPolydiscStrictSchur n (0 : (Fin n → ℂ) → ℂ) :=
  isPolydiscStrictSchur_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩

/-- Non-vacuity witness: `IsPolydiscSchur n` is inhabited. -/
theorem exists_isPolydiscSchur (n : ℕ) : ∃ f : (Fin n → ℂ) → ℂ, IsPolydiscSchur n f :=
  ⟨0, (isPolydiscStrictSchur_zero n).isPolydiscSchur⟩

/-- Non-triviality witness: `fun _ ↦ 2` does not satisfy `IsPolydiscSchur n`. -/
theorem not_isPolydiscSchur_const_two (n : ℕ) :
    ¬ IsPolydiscSchur n (fun _ ↦ (2 : ℂ)) := by
  rw [isPolydiscSchur_const_iff]; norm_num

end PolydiscSchur

/-! ### Section 2: Radial (Euler) Derivative Operator -/

section EulerDeriv

/-- The radial (Euler) derivative operator
$Df(z) = \sum_{k=0}^{n-1} z_k \frac{\partial f}{\partial z_k}(z)$ for `f : (Fin n → ℂ) → E`. -/
noncomputable def eulerDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) : E :=
  ∑ k : Fin n, z k • partialDerivVec ℂ (Pi.single k 1) f z

/-- Definitional expansion of `Complex.eulerDeriv`. -/
theorem eulerDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    eulerDeriv f z = ∑ k : Fin n, z k • partialDerivVec ℂ (Pi.single k 1) f z := by
  rw [eulerDeriv]

private lemma partialDerivVec_single_one_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ} (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) (k : Fin n) :
    partialDerivVec ℂ (Pi.single k 1) f z = fderiv ℂ f z (Pi.single k 1) := by
  let α : MultiIndex n := Pi.single k 1
  have hdeg : α.degree = 1 := MultiIndex.degree_single k 1
  have hcard : ∀ l : Fin α.degree, α.coordFun l = k := fun l ↦ by
    have hmem : ∀ j ≠ k, Fintype.card {m : Fin α.degree // α.coordFun m = j} = 0 :=
      fun j hj ↦ by rw [MultiIndex.card_coordFun_eq, show α j = 0 by simp [α, hj]]
    by_contra hne
    have hpos : 0 < Fintype.card {m : Fin α.degree // α.coordFun m = α.coordFun l} :=
      Fintype.card_pos_iff.mpr ⟨⟨l, rfl⟩⟩
    rw [hmem _ hne] at hpos
    exact Nat.lt_irrefl 0 hpos
  rw [partialDerivVec_def]
  have h1 : (fun l : Fin α.degree ↦ Pi.single (M := fun _ ↦ ℂ) (α.coordFun l) 1) =
      fun _ ↦ Pi.single k 1 := funext fun l ↦ by rw [hcard l]
  change iteratedFDeriv ℂ α.degree f z
      (fun l ↦ Pi.single (M := fun _ ↦ ℂ) (α.coordFun l) 1) = _
  rw [h1]
  have hcast : ∀ (m : ℕ) (hm : m = 1) (v : Fin n → ℂ),
      iteratedFDeriv ℂ m f z (fun _ ↦ v) = fderiv ℂ f z v := by
    rintro _ rfl v; exact iteratedFDeriv_one_apply _
  exact hcast _ hdeg _

/-- For every `f : (Fin n → ℂ) → E` and `z : Fin n → ℂ`, the radial (Euler) derivative
equals `fderiv ℂ f z z`. -/
theorem eulerDeriv_eq_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : (Fin n → ℂ) → E) (z : Fin n → ℂ) :
    eulerDeriv f z = fderiv ℂ f z z := by
  rw [eulerDeriv_def]
  simp_rw [partialDerivVec_single_one_eq_fderiv, ← map_smul, ← map_sum]
  congr 1
  rw [show (∑ k : Fin n, z k • Pi.single k (1 : ℂ)) =
      ∑ k : Fin n, Pi.single k (z k) from Finset.sum_congr rfl fun k _ ↦ by
        ext i; by_cases hik : i = k <;> simp [hik]]
  exact Finset.univ_sum_single z

/-- `eulerDeriv` at `0` vanishes. -/
@[simp, grind =]
theorem eulerDeriv_apply_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (f : (Fin n → ℂ) → E) : eulerDeriv f 0 = 0 := by
  rw [eulerDeriv_eq_fderiv_apply, map_zero]

/-- `eulerDeriv` of the zero function is `0`. -/
@[simp, grind =]
theorem eulerDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (z : Fin n → ℂ) : eulerDeriv (0 : (Fin n → ℂ) → E) z = 0 := by
  rw [eulerDeriv_eq_fderiv_apply, fderiv_zero]; rfl

end EulerDeriv

/-! ### Section 3: Schwarz--Pick Origin Bound and Higher-Order Zero Schwarz Lemma -/

section OriginAndZeroOrder

/-- Finite set of all `n`-dimensional multi-indices of total degree `m`. -/
def degreeEqFinset (n m : ℕ) : Finset (MultiIndex n) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter (fun α ↦ α.degree = m)

/-- Membership characterization for `Complex.degreeEqFinset`. -/
@[simp, grind =]
theorem mem_degreeEqFinset_iff {n m : ℕ} {α : MultiIndex n} :
    α ∈ degreeEqFinset n m ↔ α.degree = m := by
  rw [degreeEqFinset]
  refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_
  exact Nat.lt_succ_of_le ((MultiIndex.apply_le_degree α i).trans h.le)

/-- Counting bound: the number of `n`-dimensional multi-indices of degree `m` is at most `n ^ m`. -/
theorem card_degreeEqFinset_le (n m : ℕ) : (degreeEqFinset n m).card ≤ n ^ m := by
  let φ : (Fin m → Fin n) → MultiIndex n := fun g i ↦ (Finset.univ.filter fun l ↦ g l = i).card
  have hsub : degreeEqFinset n m ⊆ Finset.univ.image φ := fun α hα ↦ by
    have hdeg : α.degree = m := mem_degreeEqFinset_iff.mp hα
    rw [Finset.mem_image]
    refine ⟨α.coordFun ∘ (finCongr hdeg).symm, Finset.mem_univ _, funext fun i ↦ ?_⟩
    simp only [φ]
    rw [← MultiIndex.card_coordFun_eq α i, Fintype.card_subtype]
    exact Finset.card_bij (fun l _ ↦ (finCongr hdeg).symm l)
      (fun l hl ↦ by simpa using (Finset.mem_filter.mp hl).2)
      (fun l₁ _ l₂ _ h ↦ (finCongr hdeg).symm.injective h)
      (fun l hl ↦ ⟨finCongr hdeg l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hl).2⟩, by simp⟩)
  calc (degreeEqFinset n m).card ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m → Fin n)).card := Finset.card_image_le
    _ = n ^ m := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma isCompleteReinhardt_unitPolydisc (n : ℕ) :
    IsCompleteReinhardt (ball (0 : Fin n → ℂ) 1) := by
  rw [isCompleteReinhardt_iff]
  intro u v hu huv
  rcases eq_or_ne n 0 with rfl | _
  · rw [Subsingleton.elim v u]; exact hu
  · rw [pi_mem_ball_zero_iff zero_lt_one] at hu ⊢
    exact fun i ↦ (huv i).trans_lt (hu i)

private lemma taylorCoeffZero_eq_of_hasSum_nhds {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦ c m * ζ ^ m) (f ζ)) (m : ℕ) :
    taylorCoeffZero f m = c m := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <| h.mono fun ζ hζ ↦ by
    rw [zero_add]
    exact hζ.congr_fun fun k ↦ by simp [p, mul_comm]
  have hser := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hcoeff := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff m) hser
  simpa [p, taylorCoeffZero_def, div_eq_inv_mul, mul_comm] using hcoeff

private lemma hasSum_slice_degree_sum {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsPolydiscSchur n f)
    {w : Fin n → ℂ} (hw : ‖w‖ ≤ 1) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦
      (∑ α ∈ degreeEqFinset n m,
        MultiIndex.monomial w α * holomorphicTaylorCoeff f 0 α) * ζ ^ m) (f (ζ • w)) := by
  have hζw : ζ • w ∈ ball (0 : Fin n → ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg ζ) hw).trans_lt (mem_ball_zero_iff.mp hζ)
  have hsum := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    isOpen_ball (isCompleteReinhardt_unitPolydisc n) hf.differentiableOn hζw
  have heq : (fun α : MultiIndex n ↦
      (∏ j, (ζ • w) j ^ α j) • holomorphicTaylorCoeff f 0 α) =
      fun α : MultiIndex n ↦
        (MultiIndex.monomial w α * holomorphicTaylorCoeff f 0 α) * ζ ^ α.degree := by
    ext α
    have hmon : (∏ j, (ζ • w) j ^ α j) = MultiIndex.monomial (ζ • w) α := rfl
    rw [hmon, MultiIndex.monomial_smul, smul_eq_mul]
    ring
  rw [heq] at hsum
  let e : (Σ m : ℕ, ↥(degreeEqFinset n m)) ≃ MultiIndex n :=
    { toFun p := p.2.val
      invFun α := ⟨α.degree, ⟨α, mem_degreeEqFinset_iff.mpr rfl⟩⟩
      left_inv p := by
        rcases p with ⟨m, ⟨α, hα⟩⟩
        have hm : α.degree = m := mem_degreeEqFinset_iff.mp hα
        subst hm; rfl
      right_inv _ := rfl }
  have hsig : HasSum (fun p : Σ m : ℕ, ↥(degreeEqFinset n m) ↦
      MultiIndex.monomial w p.2.val * holomorphicTaylorCoeff f 0 p.2.val * ζ ^ p.1) (f
          (ζ • w)) := by
    refine (e.symm.hasSum_iff (f := fun p : Σ m : ℕ, ↥(degreeEqFinset n m) ↦
      MultiIndex.monomial w p.2.val * holomorphicTaylorCoeff f 0 p.2.val * ζ ^ p.1)).mp ?_
    refine hsum.congr_fun fun α ↦ ?_
    simp [e]
  refine hsig.sigma fun m ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_attach (degreeEqFinset n m) fun α ↦
    MultiIndex.monomial w α * holomorphicTaylorCoeff f 0 α * ζ ^ m]
  exact hasSum_fintype _

/-- **Multidimensional Schwarz--Pick origin bound** (Chen--Hamada--Ponnusamy--Vijayakumar):
if `f` is holomorphic on `Metric.ball (0 : Fin n → ℂ) 1` with `‖f z‖ ≤ 1`, then for all
`z ∈ Metric.ball (0 : Fin n → ℂ) 1`,
`‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖)`. -/
theorem IsPolydiscSchur.norm_le_add_div_one_add_mul {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖f z‖ ≤ (‖f 0‖ + ‖z‖) / (1 + ‖f 0‖ * ‖z‖) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let u : Fin n → ℂ := ((‖z‖ : ℂ)⁻¹) • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • u)
    have hslice : IsDiskSchur g := hf.isDiskSchur_slice hu_norm.le
    have hmem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hval : (‖z‖ : ℂ) • u = z := by
      ext i; dsimp [u]
      simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hg0 : g 0 = f 0 := by simp [g]
    have hgr : g (‖z‖ : ℂ) = f z := by simp [g, hval]
    have hbound := hslice.norm_le_add_div_one_add_mul hmem
    rw [hg0, hgr, Complex.norm_of_nonneg hr_pos.le] at hbound
    exact hbound

/-- **Polydisc higher-order zero Schwarz lemma** (Graham--Kohr, Lemma 6.1.28):
if `f` is holomorphic on `Metric.ball (0 : Fin n → ℂ) 1` with `‖f z‖ ≤ 1` and all Cauchy--Taylor
coefficients of degree `< k` (`k ≥ 1`) vanish at `0`, then `‖f z‖ ≤ ‖z‖ ^ k` on `ball 0 1`. -/
theorem IsPolydiscSchur.norm_le_pow_of_vanish {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscSchur n f) {k : ℕ} (hk : 1 ≤ k)
    (hvan : ∀ α : MultiIndex n, α.degree < k → holomorphicTaylorCoeff f 0 α = 0)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ ^ k := by
  by_cases hz0 : z = 0
  · subst hz0
    have hf0 : f 0 = 0 := by
      simpa [holomorphicTaylorCoeff_zero] using hvan 0 (by simpa using (by omega : 0 < k))
    simp [hf0, zero_pow (by omega : k ≠ 0)]
  · have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let u : Fin n → ℂ := ((‖z‖ : ℂ)⁻¹) • z
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
    let g : ℂ → ℂ := fun ζ ↦ f (ζ • u)
    have hslice : IsDiskSchur g := hf.isDiskSchur_slice hu_norm.le
    have hzero : ∀ j < k, iteratedDeriv j g 0 = 0 := fun j hj ↦ by
      have hhas : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
          (∑ α ∈ degreeEqFinset n m,
            MultiIndex.monomial u α * holomorphicTaylorCoeff f 0 α) * ζ ^ m) (g ζ) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
        exact hasSum_slice_degree_sum hf hu_norm.le hζ
      have htc := taylorCoeffZero_eq_of_hasSum_nhds hhas j
      have hsum0 : ∑ α ∈ degreeEqFinset n j,
          MultiIndex.monomial u α * holomorphicTaylorCoeff f 0 α = 0 :=
        Finset.sum_eq_zero fun α hα ↦ by
          rw [hvan α ((mem_degreeEqFinset_iff.mp hα).symm ▸ hj), mul_zero]
      rw [hsum0] at htc
      rw [taylorCoeffZero_def, div_eq_zero_iff] at htc
      exact htc.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    have hmem : (‖z‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hr_lt
    have hval : (‖z‖ : ℂ) • u = z := by
      ext i; dsimp [u]
      simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hgr : g (‖z‖ : ℂ) = f z := by simp [g, hval]
    have hbound := hslice.norm_le_pow_of_iteratedDeriv_zero_eq_zero hzero hmem
    rw [hgr, Complex.norm_of_nonneg hr_pos.le] at hbound
    exact hbound

end OriginAndZeroOrder

/-! ### Section 4: Multidimensional Wiener Coefficient Inequality -/

section WienerCoeff

/-- **Multidimensional Wiener coefficient inequality** (Liu--Chen, Lemma 2.1):
if `f` is holomorphic on `Metric.ball (0 : Fin n → ℂ) 1` with `‖f z‖ ≤ 1`, then for every
nonzero multi-index `α : MultiIndex n`, `‖holomorphicTaylorCoeff f 0 α‖ ≤ 1 - ‖f 0‖ ^ 2`. -/
theorem IsPolydiscSchur.norm_holomorphicTaylorCoeff_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscSchur n f) {α : MultiIndex n} (hα : α ≠ 0) :
    ‖holomorphicTaylorCoeff f 0 α‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  let k : ℕ := α.degree
  have hk_pos : 1 ≤ k :=
    Nat.one_le_iff_ne_zero.mpr (fun h ↦ hα (MultiIndex.degree_eq_zero_iff.mp h))
  let P : (Fin n → ℂ) → ℂ := fun w ↦
    ∑ β ∈ degreeEqFinset n k, MultiIndex.monomial w β * holomorphicTaylorCoeff f 0 β
  have hP_bound : ∀ w ∈ ball (0 : Fin n → ℂ) 1, ‖P w‖ ≤ 1 - ‖f 0‖ ^ 2 := fun w hw ↦ by
    have hslice := hf.isDiskSchur_slice (mem_ball_zero_iff.mp hw).le
    have hhas : ∀ᶠ ζ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
        (∑ β ∈ degreeEqFinset n m,
          MultiIndex.monomial w β * holomorphicTaylorCoeff f 0 β) * ζ ^ m) (f (ζ • w)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) zero_lt_one] with ζ hζ
      exact hasSum_slice_degree_sum hf (mem_ball_zero_iff.mp hw).le hζ
    have htc := taylorCoeffZero_eq_of_hasSum_nhds hhas k
    have hwiener := hslice.norm_taylorCoeffZero_le hk_pos
    simpa [htc, P, taylorCoeffZero_zero] using hwiener
  have hP_diff : DifferentiableOn ℂ P (ball 0 1) := by
    refine DifferentiableOn.fun_sum fun β _ ↦ ?_
    refine DifferentiableOn.mul_const ?_ _
    exact (MultiIndex.contDiff_monomial (𝕜 := ℂ) (n := 1) β).differentiable
      (by simp) |>.differentiableOn
  have hP_coeff : holomorphicTaylorCoeff P 0 α = holomorphicTaylorCoeff f 0 α := by
    let c : (Fin n → ℕ) → ℂ := fun β ↦
      if β ∈ degreeEqFinset n k then holomorphicTaylorCoeff f 0 β else 0
    have hP_sum : ∀ w ∈ ball (0 : Fin n → ℂ) 1,
        HasSum (fun β : Fin n → ℕ ↦ (∏ j, w j ^ β j) • c β) (P w) := fun w _ ↦ by
      have hP_eq : P w = ∑ β ∈ degreeEqFinset n k, (∏ j, w j ^ β j) • c β := by
        dsimp [P]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        simp only [c, MultiIndex.monomial_def]
        split_ifs
        · rfl
        · contradiction
      rw [hP_eq]
      exact hasSum_sum_of_ne_finset_zero fun β hβ ↦ by
        simp only [c, ite_eq_right (fun h ↦ absurd h hβ), smul_zero]
    have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_ball.mpr zero_lt_one) isOpen_ball (isCompleteReinhardt_unitPolydisc n) hP_diff
    have heq_c : c = holomorphicTaylorCoeff P 0 := by
      refine huniq.unique (fun w hw ↦ hP_sum w hw) ?_
      intro w hw
      exact hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        isOpen_ball (isCompleteReinhardt_unitPolydisc n) hP_diff hw
    have hmem : α ∈ degreeEqFinset n k := mem_degreeEqFinset_iff.mpr rfl
    have hca : c α = holomorphicTaylorCoeff f 0 α := by
      dsimp only [c]
      split_ifs
      · rfl
      · contradiction
    exact (congrFun heq_c α).symm.trans hca
  have hbound_r : ∀ r : ℝ, 0 < r → r < 1 →
      ‖holomorphicTaylorCoeff f 0 α‖ ≤ (1 - ‖f 0‖ ^ 2) * r⁻¹ ^ k := fun r hr0 hr1 ↦ by
    have hsub : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) ⊆ ball (0 : Fin n → ℂ) 1 := by
      have hpi : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r) =
          closedBall (0 : Fin n → ℂ) r := (closedBall_pi (0 : Fin n → ℂ) hr0.le).symm
      exact hpi ▸ closedBall_subset_ball hr1
    have htorus : ∀ ζ ∈ univ.pi (fun _ : Fin n ↦ sphere (0 : ℂ) r), ‖P ζ‖ ≤ 1 - ‖f 0‖ ^ 2 :=
      fun ζ hζ ↦ hP_bound ζ (hsub (pi_mono (fun _ _ ↦ sphere_subset_closedBall) hζ))
    have hcauchy := norm_cauchyPowerCoeff_le (c := (0 : Fin n → ℂ))
      (R := fun _ ↦ r) (fun _ ↦ hr0) htorus α
    have heq := holomorphicTaylorCoeff_eq_cauchyPowerCoeff (c := (0 : Fin n → ℂ))
      isOpen_ball hP_diff (fun _ ↦ hr0) hsub α
    rw [← heq, hP_coeff] at hcauchy
    simpa [k, MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum] using hcauchy
  have hlim : Tendsto (fun r : ℝ ↦ (1 - ‖f 0‖ ^ 2) * r⁻¹ ^ k) (𝓝[<] 1)
      (𝓝 ((1 - ‖f 0‖ ^ 2) * (1 : ℝ)⁻¹ ^ k)) := by
    have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    exact ((ht.inv₀ one_ne_zero).pow k).const_mul _
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖holomorphicTaylorCoeff f 0 α‖ ≤ (1 - ‖f 0‖ ^ 2) * r⁻¹ ^ k := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact hbound_r r hr.1 hr.2
  simpa using ge_of_tendsto hlim hev

end WienerCoeff

/-! ### Section 5: Liu--Chen Higher-Order Schwarz--Pick and Euler Derivative Bounds -/

section LiuChenAndEuler

private lemma isCompleteReinhardt_ball (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IsCompleteReinhardt (ball (0 : Fin n → ℂ) r) := by
  rw [isCompleteReinhardt_iff]
  intro u v hu huv
  rcases eq_or_ne n 0 with rfl | _
  · rw [Subsingleton.elim v u]; exact hu
  · rw [pi_mem_ball_zero_iff hr] at hu ⊢
    exact fun i ↦ (huv i).trans_lt (hu i)

private lemma hasSum_choose_inv_one_sub_pow_real (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun r : ℕ ↦ ((k + r).choose r : ℝ) * x ^ r) (((1 - x) ^ (k + 1))⁻¹) := by
  induction k with
  | zero =>
    simpa using hasSum_geometric_of_lt_one hx0 hx1
  | succ k ih =>
    have hgeom : HasSum (fun r : ℕ ↦ x ^ r) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
    have hnorm_ih : Summable fun r : ℕ ↦ ‖((k + r).choose r : ℝ) * x ^ r‖ := by
      refine ih.summable.congr fun r ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 r))]
    have hnorm_geom : Summable fun r : ℕ ↦ ‖x ^ r‖ := by
      refine hgeom.summable.congr fun r ↦ ?_
      rw [Real.norm_of_nonneg (pow_nonneg hx0 r)]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_geom
    rw [ih.tsum_eq, hgeom.tsum_eq, ← mul_inv, ← pow_succ] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    have hterm : ∑ r ∈ Finset.range (m + 1), (((k + r).choose r : ℝ) * x ^ r) * x ^ (m - r) =
        (∑ r ∈ Finset.range (m + 1), ((r + k).choose k : ℝ)) * x ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k + r).choose r = (r + k).choose k := by
        rw [add_comm k r, ← Nat.choose_symm (Nat.le_add_left k r), Nat.add_sub_cancel]
      rw [hch, mul_assoc, ← pow_add, Nat.add_sub_cancel' hrm]
    have hsum_ch : (∑ r ∈ Finset.range (m + 1), ((r + k).choose k : ℝ)) =
        (((k + 1 + m).choose m : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sum_range_add_choose m k).trans (by
        rw [show m + k + 1 = k + 1 + m by omega,
          ← Nat.choose_symm (Nat.le_add_right (k + 1) m), Nat.add_sub_cancel_left])
    rw [hterm, hsum_ch]

private lemma hasSum_choose_inv_one_sub_pow (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun r : ℕ ↦ ((k + r).choose r : ℂ) * w ^ r) (((1 - w) ^ (k + 1))⁻¹) := by
  induction k with
  | zero =>
    simpa using hasSum_geometric_of_norm_lt_one hw
  | succ k ih =>
    have hgeom : HasSum (fun r : ℕ ↦ w ^ r) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hw
    have hreal : Summable fun r : ℕ ↦ ((k + r).choose r : ℝ) * ‖w‖ ^ r :=
      (hasSum_choose_inv_one_sub_pow_real k (norm_nonneg w) hw).summable
    have hnorm_ih : Summable fun r : ℕ ↦ ‖((k + r).choose r : ℂ) * w ^ r‖ := by
      refine hreal.congr fun r ↦ ?_
      rw [norm_mul, Complex.norm_natCast, norm_pow]
    have hnorm_geom : Summable fun r : ℕ ↦ ‖w ^ r‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm_ih hnorm_geom
    rw [ih.tsum_eq, hgeom.tsum_eq, ← mul_inv, ← pow_succ] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    have hterm : ∑ r ∈ Finset.range (m + 1), (((k + r).choose r : ℂ) * w ^ r) * w ^ (m - r) =
        (∑ r ∈ Finset.range (m + 1), ((r + k).choose k : ℂ)) * w ^ m := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k + r).choose r = (r + k).choose k := by
        rw [add_comm k r, ← Nat.choose_symm (Nat.le_add_left k r), Nat.add_sub_cancel]
      rw [hch, mul_assoc, ← pow_add, Nat.add_sub_cancel' hrm]
    have hsum_ch : (∑ r ∈ Finset.range (m + 1), ((r + k).choose k : ℂ)) =
        (((k + 1 + m).choose m : ℕ) : ℂ) := by
      exact_mod_cast (Nat.sum_range_add_choose m k).trans (by
        rw [show m + k + 1 = k + 1 + m by omega,
          ← Nat.choose_symm (Nat.le_add_right (k + 1) m), Nat.add_sub_cancel_left])
    rw [hterm, hsum_ch]

private noncomputable def moebiusPowCoeff (a b : ℂ) (k m : ℕ) : ℂ :=
  if k = 0 then (if m = 0 then 1 else 0)
  else if m < k then 0
  else ((m - 1).choose (k - 1) : ℂ) * a ^ k * b ^ (m - k)

private lemma hasSum_moebiusPowCoeff (a b : ℂ) (k : ℕ) {u : ℂ} (hbu : ‖b * u‖ < 1) :
    HasSum (fun m : ℕ ↦ moebiusPowCoeff a b k m * u ^ m) ((a * u / (1 - b * u)) ^ k) ∧
      Summable fun m : ℕ ↦ ‖moebiusPowCoeff a b k m * u ^ m‖ := by
  rcases k with _ | k
  · constructor
    · simp only [pow_zero]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun m ↦ ?_
      by_cases hm : m = 0 <;> simp [moebiusPowCoeff, hm]
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by simpa using hm
      simp [moebiusPowCoeff, hm0]
  · have hser := (hasSum_choose_inv_one_sub_pow k hbu).mul_left ((a * u) ^ (k + 1))
    have heq_val : (a * u) ^ (k + 1) * ((1 - b * u) ^ (k + 1))⁻¹ =
        (a * u / (1 - b * u)) ^ (k + 1) := by
      rw [div_pow, div_eq_mul_inv]
    rw [heq_val] at hser
    have hshift : ∀ r : ℕ, moebiusPowCoeff a b (k + 1) (r + (k + 1)) * u ^ (r + (k + 1)) =
        (a * u) ^ (k + 1) * (((k + r).choose r : ℂ) * (b * u) ^ r) := fun r ↦ by
      have hlt : ¬ r + (k + 1) < k + 1 := by omega
      have hsub1 : r + (k + 1) - 1 = k + r := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      have hsub3 : r + (k + 1) - (k + 1) = r := by omega
      have hch : (k + r).choose k = (k + r).choose r := by
        rw [← Nat.choose_symm (Nat.le_add_right k r), Nat.add_sub_cancel_left]
      simp only [moebiusPowCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        hlt, hsub1, hsub2, hsub3, hch]
      rw [mul_pow, mul_pow, pow_add]
      ring
    have hs_zero : ∑ m ∈ Finset.range (k + 1), moebiusPowCoeff a b (k + 1) m * u ^ m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        have hmk : m < k + 1 := Finset.mem_range.mp hm
        simp [moebiusPowCoeff, hmk]
    have hsum1 : HasSum (fun m : ℕ ↦ moebiusPowCoeff a b (k + 1) m * u ^ m)
        ((a * u / (1 - b * u)) ^ (k + 1)) := by
      refine (hasSum_nat_add_iff' (k + 1)).mp ?_
      rw [hs_zero, sub_zero]
      exact hser.congr_fun fun r ↦ hshift r
    have hreal : Summable fun r : ℕ ↦
        ‖a * u‖ ^ (k + 1) * (((k + r).choose r : ℝ) * ‖b * u‖ ^ r) :=
      (hasSum_choose_inv_one_sub_pow_real k (norm_nonneg (b * u)) hbu).summable.mul_left _
    have hs_norm : Summable fun m : ℕ ↦ ‖moebiusPowCoeff a b (k + 1) m * u ^ m‖ := by
      refine (summable_nat_add_iff (k + 1)).mp ?_
      refine hreal.congr fun r ↦ ?_
      simp only [hshift, norm_mul, norm_pow, Complex.norm_natCast]
    exact ⟨hsum1, hs_norm⟩

private lemma hasSum_prod_of_coord_hasSum : ∀ (m : ℕ) (φ : Fin m → ℂ → ℂ) (c : Fin m → ℕ → ℂ)
    (t : Fin m → ℂ),
    (∀ j : Fin m, HasSum (fun k : ℕ ↦ c j k * t j ^ k) (φ j (t j))) →
    (∀ j : Fin m, Summable fun k : ℕ ↦ ‖c j k * t j ^ k‖) →
    HasSum (fun α : Fin m → ℕ ↦ (∏ j : Fin m, t j ^ α j) * ∏ j : Fin m, c j (α j))
      (∏ j : Fin m, φ j (t j)) ∧
    Summable fun α : Fin m → ℕ ↦ ‖(∏ j : Fin m, t j ^ α j) * ∏ j : Fin m, c j (α j)‖
  | 0, φ, c, t, _, _ => by
    constructor
    · simp
    · exact (hasSum_fintype _).summable
  | m + 1, φ, c, t, hhas, hsum => by
    have ih := hasSum_prod_of_coord_hasSum m (fun j ↦ φ j.succ) (fun j ↦ c j.succ)
      (fun j ↦ t j.succ) (fun j ↦ hhas j.succ) (fun j ↦ hsum j.succ)
    let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
      { toFun α := (α 0, Fin.tail α)
        invFun p := Fin.cons p.1 p.2
        left_inv α := Fin.cons_self_tail α
        right_inv p := by simp }
    have hnorm_prod : Summable fun p : ℕ × (Fin m → ℕ) ↦
        ‖(c 0 p.1 * t 0 ^ p.1) *
          ((∏ j : Fin m, t j.succ ^ p.2 j) * ∏ j : Fin m, c j.succ (p.2 j))‖ := by
      simpa only [norm_mul] using (hsum 0).mul_norm ih.2
    have hmul_sum : Summable fun p : ℕ × (Fin m → ℕ) ↦
        (c 0 p.1 * t 0 ^ p.1) *
          ((∏ j : Fin m, t j.succ ^ p.2 j) * ∏ j : Fin m, c j.succ (p.2 j)) :=
      summable_mul_of_summable_norm (hsum 0) ih.2
    have hhas_prod : HasSum (fun p : ℕ × (Fin m → ℕ) ↦
        (c 0 p.1 * t 0 ^ p.1) *
          ((∏ j : Fin m, t j.succ ^ p.2 j) * ∏ j : Fin m, c j.succ (p.2 j)))
        (φ 0 (t 0) * ∏ j : Fin m, φ j.succ (t j.succ)) :=
      (hhas 0).mul ih.1 hmul_sum
    have hid : ∀ p : ℕ × (Fin m → ℕ),
        (∏ j : Fin (m + 1), t j ^ (e.symm p j)) * ∏ j : Fin (m + 1), c j (e.symm p j) =
        (c 0 p.1 * t 0 ^ p.1) *
          ((∏ j : Fin m, t j.succ ^ p.2 j) * ∏ j : Fin m, c j.succ (p.2 j)) := fun p ↦ by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [e, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
      ring
    have hhas_final : HasSum (fun α : Fin (m + 1) → ℕ ↦
        (∏ j : Fin (m + 1), t j ^ α j) * ∏ j : Fin (m + 1), c j (α j))
        (∏ j : Fin (m + 1), φ j (t j)) := by
      rw [Fin.prod_univ_succ]
      refine (e.symm.hasSum_iff (f := fun α : Fin (m + 1) → ℕ ↦
        (∏ j : Fin (m + 1), t j ^ α j) * ∏ j : Fin (m + 1), c j (α j))).mp ?_
      exact hhas_prod.congr_fun hid
    have hsum_final : Summable fun α : Fin (m + 1) → ℕ ↦
        ‖(∏ j : Fin (m + 1), t j ^ α j) * ∏ j : Fin (m + 1), c j (α j)‖ := by
      refine (e.symm.summable_iff (f := fun α : Fin (m + 1) → ℕ ↦
        ‖(∏ j : Fin (m + 1), t j ^ α j) * ∏ j : Fin (m + 1), c j (α j)‖)).mp ?_
      exact hnorm_prod.congr fun p ↦ congrArg norm (hid p).symm
    exact ⟨hhas_final, hsum_final⟩

private lemma norm_taylorRemainder_le {n : ℕ} (hn : 1 ≤ n) {F : (Fin n → ℂ) → ℂ}
    (hF : IsPolydiscSchur n F) (M : ℕ) {w : Fin n → ℂ} (hw : (n : ℝ) * ‖w‖ ≤ 1 / 2) :
    let S := (Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)).filter
      (fun γ ↦ MultiIndex.degree γ ≤ M)
    ‖F w - ∑ γ ∈ S, MultiIndex.monomial w γ * holomorphicTaylorCoeff F 0 γ‖ ≤
      2 * ((n : ℝ) * ‖w‖) ^ (M + 1) := by
  intro S
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnw_lt : (n : ℝ) * ‖w‖ < 1 := hw.trans_lt (by norm_num)
  have hw_lt : ‖w‖ < 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (le_mul_of_one_le_left (norm_nonneg w) hn1).trans_lt hnw_lt
  have hS_eq : S = (Finset.range (M + 1)).biUnion (degreeEqFinset n) := by
    ext γ
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_biUnion, mem_degreeEqFinset_iff]
    constructor
    · rintro ⟨_, hdeg⟩
      exact ⟨MultiIndex.degree γ, Nat.lt_succ_of_le hdeg, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨fun i ↦ Nat.lt_succ_of_le
        ((MultiIndex.apply_le_degree γ i).trans (Nat.lt_succ_iff.mp hm)),
        Nat.lt_succ_iff.mp hm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) (degreeEqFinset n) := by
    intro m₁ _ m₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro γ h1 h2
    exact hne ((mem_degreeEqFinset_iff.mp h1).symm.trans (mem_degreeEqFinset_iff.mp h2))
  by_cases hw0 : w = 0
  · subst hw0
    have hsum0 : ∑ γ ∈ S, MultiIndex.monomial (0 : Fin n → ℂ) γ * holomorphicTaylorCoeff F 0 γ =
        F 0 := by
      have h0mem : (0 : MultiIndex n) ∈ S := by
        simp [S]
      rw [Finset.sum_eq_single (0 : MultiIndex n)]
      · simp [MultiIndex.monomial_def, holomorphicTaylorCoeff_zero]
      · intro γ _ hγ0
        obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hγ0 (funext hall)
        have hmon : MultiIndex.monomial (0 : Fin n → ℂ) γ = 0 := by
          rw [MultiIndex.monomial_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
        rw [hmon, zero_mul]
      · exact fun h ↦ absurd h0mem h
    rw [hsum0, sub_self, norm_zero]
    positivity
  · have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : Fin n → ℂ := ((‖w‖ : ℂ)⁻¹) • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hr_pos.ne']
    have hmem : (‖w‖ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr_pos.le]; exact hw_lt
    have hval : (‖w‖ : ℂ) • u = w := by
      ext i; dsimp [u]
      simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hhas := hasSum_slice_degree_sum hF hu_norm.le hmem
    rw [hval] at hhas
    have hpart : ∑ γ ∈ S, MultiIndex.monomial w γ * holomorphicTaylorCoeff F 0 γ =
        ∑ m ∈ Finset.range (M + 1),
          (∑ γ ∈ degreeEqFinset n m, MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ) *
            (‖w‖ : ℂ) ^ m := by
      rw [hS_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ hγ ↦ ?_
      have hm : MultiIndex.degree γ = m := mem_degreeEqFinset_iff.mp hγ
      have hmon : MultiIndex.monomial w γ = MultiIndex.monomial u γ * (‖w‖ : ℂ) ^ m := by
        conv_lhs => rw [← hval, MultiIndex.monomial_smul, hm]
        rw [mul_comm]
      rw [hmon]
      ring
    rw [hpart]
    have htail := (hasSum_nat_add_iff' (M + 1)).mpr hhas
    have hcoeff_le : ∀ γ : MultiIndex n, ‖holomorphicTaylorCoeff F 0 γ‖ ≤ 1 := fun γ ↦ by
      by_cases hγ0 : γ = 0
      · subst hγ0; simpa [holomorphicTaylorCoeff_zero] using hF.norm_apply_zero_le_one
      · have hc := hF.norm_holomorphicTaylorCoeff_le hγ0
        linarith [sq_nonneg ‖F 0‖]
    have hterm_le : ∀ k : ℕ,
        ‖(∑ γ ∈ degreeEqFinset n (k + (M + 1)),
            MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ) * (‖w‖ : ℂ) ^ (k + (M + 1))‖ ≤
          ((n : ℝ) * ‖w‖) ^ (k + (M + 1)) := fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr_pos.le]
      have hdeg_sum : ‖∑ γ ∈ degreeEqFinset n (k + (M + 1)),
          MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ‖ ≤
          (n : ℝ) ^ (k + (M + 1)) := by
        refine (norm_sum_le _ _).trans ?_
        have hunit : ∀ γ ∈ degreeEqFinset n (k + (M + 1)),
            ‖MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ‖ ≤ 1 := fun γ _ ↦ by
          rw [norm_mul, MultiIndex.monomial_def, norm_prod]
          have hmon_le : (∏ i : Fin n, ‖u i ^ γ i‖) ≤ 1 := by
            calc ∏ i : Fin n, ‖u i ^ γ i‖
                ≤ ∏ _i : Fin n, (1 : ℝ) := by
                  gcongr with i _
                  rw [norm_pow]
                  exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm u i).trans_eq hu_norm)
              _ = 1 := by simp
          exact (mul_le_mul hmon_le (hcoeff_le γ) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc ∑ γ ∈ degreeEqFinset n (k + (M + 1)),
              ‖MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ‖
            ≤ ∑ _γ ∈ degreeEqFinset n (k + (M + 1)), (1 : ℝ) := Finset.sum_le_sum hunit
          _ = ((degreeEqFinset n (k + (M + 1))).card : ℝ) := by simp
          _ ≤ (n : ℝ) ^ (k + (M + 1)) := by
                exact_mod_cast card_degreeEqFinset_le n (k + (M + 1))
      calc ‖∑ γ ∈ degreeEqFinset n (k + (M + 1)),
              MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ‖ * ‖w‖ ^ (k + (M + 1))
          ≤ (n : ℝ) ^ (k + (M + 1)) * ‖w‖ ^ (k + (M + 1)) :=
            mul_le_mul_of_nonneg_right hdeg_sum (pow_nonneg (norm_nonneg w) _)
        _ = ((n : ℝ) * ‖w‖) ^ (k + (M + 1)) := (mul_pow (n : ℝ) ‖w‖ _).symm
    have hgeom : HasSum (fun k : ℕ ↦ ((n : ℝ) * ‖w‖) ^ (k + (M + 1)))
        (((n : ℝ) * ‖w‖) ^ (M + 1) * (1 - (n : ℝ) * ‖w‖)⁻¹) := by
      have hg := (hasSum_geometric_of_lt_one (mul_nonneg hn_pos.le (norm_nonneg w)) hnw_lt).mul_left
        (((n : ℝ) * ‖w‖) ^ (M + 1))
      refine hg.congr_fun fun k ↦ by rw [pow_add]; ring
    have hnorm_bound : ‖F w - ∑ m ∈ Finset.range (M + 1),
        (∑ γ ∈ degreeEqFinset n m, MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ) *
          (‖w‖ : ℂ) ^ m‖ ≤
        ((n : ℝ) * ‖w‖) ^ (M + 1) * (1 - (n : ℝ) * ‖w‖)⁻¹ := by
      have hs : Summable fun k : ℕ ↦
          ‖(∑ γ ∈ degreeEqFinset n (k + (M + 1)),
              MultiIndex.monomial u γ * holomorphicTaylorCoeff F 0 γ) *
            (‖w‖ : ℂ) ^ (k + (M + 1))‖ :=
        hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      rw [← htail.tsum_eq]
      exact (norm_tsum_le_tsum_norm hs).trans (hasSum_le hterm_le hs.hasSum hgeom)
    have hinv_le : (1 - (n : ℝ) * ‖w‖)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr hnw_lt)]
      linarith
    exact hnorm_bound.trans ((mul_le_mul_of_nonneg_left hinv_le (pow_nonneg
      (mul_nonneg hn_pos.le (norm_nonneg w)) (M + 1))).trans_eq (mul_comm _ 2))

/-- **Liu--Chen higher-order Schwarz--Pick inequality** (Liu--Chen, Corollary 1.3):
for every `f ∈ IsPolydiscSchur n`, every nonzero multi-index `α : MultiIndex n`, and every
`z ∈ Metric.ball (0 : Fin n → ℂ) 1`, with `N = (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card`,
`‖partialDerivVec ℂ α f z‖ ≤`
`α! * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ |α|) * (1 + ‖z‖) ^ (|α| - N)`. -/
theorem IsPolydiscSchur.norm_partialDerivVec_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscSchur n f) {α : MultiIndex n} (hα : α ≠ 0)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖partialDerivVec ℂ α f z‖ ≤
      (α.factorial : ℝ) * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) *
        (1 + ‖z‖) ^ (α.degree - (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card) := by
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hα (Subsingleton.elim α 0)
  have hn1 : 1 ≤ n := hn_pos
  have hf_an : AnalyticAt ℂ f z := hf.analyticAt hz
  rw [partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff hf_an α, norm_smul,
    Complex.norm_natCast]
  suffices hcoeff : ‖holomorphicTaylorCoeff f z α‖ ≤
      ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) *
        (1 + ‖z‖) ^ (α.degree - (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card) by
    calc (α.factorial : ℝ) * ‖holomorphicTaylorCoeff f z α‖
        ≤ (α.factorial : ℝ) * (((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) *
            (1 + ‖z‖) ^ (α.degree - (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card)) :=
          mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)
      _ = (α.factorial : ℝ) * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) *
            (1 + ‖z‖) ^ (α.degree - (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card) := by
          ring
  let M : ℕ := α.degree
  let F : (Fin n → ℂ) → ℂ :=
    fun w ↦ f (fun i ↦ (w i + z i) / (1 + starRingEnd ℂ (z i) * w i))
  have hF : IsPolydiscSchur n F := hf.comp_moebius hz
  have hF0 : F 0 = f z := by simp [F]
  let S : Finset (MultiIndex n) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (M + 1)).filter (fun γ ↦ γ.degree ≤ M)
  let P : (Fin n → ℂ) → ℂ :=
    fun w ↦ ∑ γ ∈ S, MultiIndex.monomial w γ * holomorphicTaylorCoeff F 0 γ
  let a : Fin n → ℂ := fun j ↦ ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ)⁻¹
  let b : Fin n → ℂ := fun j ↦ starRingEnd ℂ (z j) * a j
  let ζ : (Fin n → ℂ) → (Fin n → ℂ) := fun t j ↦ a j * t j / (1 - b j * t j)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_sq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hzj_lt : ∀ j : Fin n, ‖z j‖ < 1 := (pi_mem_ball_zero_iff zero_lt_one).mp hz
  have hzj_sq_pos : ∀ j : Fin n, 0 < 1 - ‖z j‖ ^ 2 := fun j ↦ by
    nlinarith [norm_nonneg (z j), hzj_lt j]
  let B : ℝ := (1 - ‖z‖ ^ 2)⁻¹
  have hB_pos : 0 < B := inv_pos.mpr hz_sq_pos
  have ha_le : ∀ j : Fin n, ‖a j‖ ≤ B := fun j ↦ by
    rw [norm_inv, Complex.norm_of_nonneg (hzj_sq_pos j).le]
    refine inv_anti₀ hz_sq_pos ?_
    have hle : ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
    nlinarith [norm_nonneg (z j), norm_nonneg z]
  have hb_le : ∀ j : Fin n, ‖b j‖ ≤ B := fun j ↦ by
    rw [norm_mul, norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hzj_lt j).le).trans (ha_le j)
  let δ : ℝ := min ((1 - ‖z‖) / 2) (1 / (4 * (n : ℝ) * B + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hz_lt)) (by positivity)
  have hδ_ball : ∀ t ∈ ball (0 : Fin n → ℂ) δ, z + t ∈ ball (0 : Fin n → ℂ) 1 := fun t ht ↦ by
    have htn : ‖t‖ < (1 - ‖z‖) / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
    rw [mem_ball_zero_iff]
    exact (norm_add_le z t).trans_lt (by linarith)
  have hδ_nb : ∀ t ∈ ball (0 : Fin n → ℂ) δ, ∀ j : Fin n, ‖b j * t j‖ < 1 / 2 := fun t ht j ↦ by
    have htn : ‖t‖ < 1 / (4 * (n : ℝ) * B + 1) :=
      (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
    have hlt1 : ‖t j‖ ≤ ‖t‖ := norm_le_pi_norm t j
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hden_pos : 0 < 4 * (n : ℝ) * B + 1 := by positivity
    have hbt : ‖b j * t j‖ ≤ B * ‖t‖ := by
      rw [norm_mul]
      exact mul_le_mul (hb_le j) hlt1 (norm_nonneg _) hB_pos.le
    calc ‖b j * t j‖ ≤ B * ‖t‖ := hbt
      _ < B * (1 / (4 * (n : ℝ) * B + 1)) := mul_lt_mul_of_pos_left htn hB_pos
      _ = B / (4 * (n : ℝ) * B + 1) := by ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ hden_pos two_pos]; nlinarith
  have hδ_ζ : ∀ t ∈ ball (0 : Fin n → ℂ) δ, ‖ζ t‖ ≤ 2 * B * ‖t‖ ∧ (n : ℝ) * ‖ζ t‖ ≤ 1 / 2 := by
    intro t ht
    have hcoord : ∀ j : Fin n, ‖ζ t j‖ ≤ 2 * B * ‖t‖ := fun j ↦ by
      have hbu := hδ_nb t ht j
      have hden : 1 / 2 ≤ ‖1 - b j * t j‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (b j * t j)
        rw [norm_one] at h1
        linarith
      have hden_pos : 0 < ‖1 - b j * t j‖ := by linarith
      have hnum : ‖a j * t j‖ ≤ B * ‖t‖ := by
        rw [norm_mul]
        exact mul_le_mul (ha_le j) (norm_le_pi_norm t j) (norm_nonneg _) hB_pos.le
      rw [show ζ t j = a j * t j / (1 - b j * t j) from rfl, norm_div]
      calc ‖a j * t j‖ / ‖1 - b j * t j‖
          ≤ (B * ‖t‖) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 2 * B * ‖t‖ := by ring
    have hζ_norm : ‖ζ t‖ ≤ 2 * B * ‖t‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      exact hcoord
    have htn : ‖t‖ < 1 / (4 * (n : ℝ) * B + 1) :=
      (mem_ball_zero_iff.mp ht).trans_le (min_le_right _ _)
    have hnw : (n : ℝ) * ‖ζ t‖ ≤ 1 / 2 := by
      calc (n : ℝ) * ‖ζ t‖ ≤ (n : ℝ) * (2 * B * ‖t‖) :=
            mul_le_mul_of_nonneg_left hζ_norm (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) * (2 * B * (1 / (4 * (n : ℝ) * B + 1))) := by
            gcongr
        _ ≤ 1 / 2 := by
            have hden_pos : 0 < 4 * (n : ℝ) * B + 1 := by positivity
            rw [show (n : ℝ) * (2 * B * (1 / (4 * (n : ℝ) * B + 1))) =
                (2 * (n : ℝ) * B) / (4 * (n : ℝ) * B + 1) by ring, div_le_iff₀ hden_pos]
            nlinarith [mul_nonneg (Nat.cast_nonneg n) hB_pos.le]
    exact ⟨hζ_norm, hnw⟩
  have hFζ_eq : ∀ t ∈ ball (0 : Fin n → ℂ) δ, F (ζ t) = f (z + t) := fun t ht ↦ by
    dsimp [F]
    congr 1
    ext j
    have hzj_ball : z j + t j ∈ ball (0 : ℂ) 1 := by
      have hz_sum := hδ_ball t ht
      rw [pi_mem_ball_zero_iff zero_lt_one] at hz_sum
      simpa using hz_sum j
    have hden1 : 1 - starRingEnd ℂ (z j) * (z j + t j) ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hzj_ball (mem_ball_zero_iff.mpr (hzj_lt j))
    have hconj : starRingEnd ℂ (z j) * z j = ((‖z j‖ ^ 2 : ℝ) : ℂ) := by
      rw [conj_mul']; push_cast; rfl
    have haj_ne : ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hzj_sq_pos j).ne'
    have hden_eq : 1 - starRingEnd ℂ (z j) * (z j + t j) =
        ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) * (1 - b j * t j) := by
      simp only [b, a]
      calc 1 - starRingEnd ℂ (z j) * (z j + t j)
          = (1 - starRingEnd ℂ (z j) * z j) - starRingEnd ℂ (z j) * t j := by ring
        _ = ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) - starRingEnd ℂ (z j) * t j := by rw [hconj]; push_cast; ring
        _ = ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) *
              (1 - starRingEnd ℂ (z j) * ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ)⁻¹ * t j) := by
            field_simp [haj_ne]
    have hden2 : 1 - b j * t j ≠ 0 := fun h0 ↦ hden1 (by rw [hden_eq, h0, mul_zero])
    have hζ_id : ζ t j = ((z j + t j) - z j) / (1 - starRingEnd ℂ (z j) * (z j + t j)) := by
      simp only [ζ, a, add_sub_cancel_left, hden_eq]
      field_simp [haj_ne, hden2]
    rw [hζ_id]
    have hlinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (hzj_lt j) hzj_ball
    simpa [sub_neg_eq_add, map_neg, neg_mul] using hlinv
  let g₁ : (Fin n → ℂ) → ℂ := fun t ↦ f (z + t)
  let g₂ : (Fin n → ℂ) → ℂ := fun t ↦ P (ζ t)
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball 0 δ) :=
    hf.differentiableOn.comp (differentiableOn_id.const_add z) hδ_ball
  have hg₂_diff : DifferentiableOn ℂ g₂ (ball 0 δ) := by
    have hζ_diff : DifferentiableOn ℂ ζ (ball 0 δ) := by
      refine differentiableOn_pi.mpr fun j ↦ ?_
      have hproj : DifferentiableOn ℂ (fun t : Fin n → ℂ ↦ t j) (ball 0 δ) :=
        (differentiable_apply j).differentiableOn
      have hmaps : MapsTo (fun t : Fin n → ℂ ↦ t j) (ball 0 δ) (ball 0 δ) := fun t ht ↦
        mem_ball_zero_iff.mpr ((norm_le_pi_norm t j).trans_lt (mem_ball_zero_iff.mp ht))
      have h1d : DifferentiableOn ℂ (fun x : ℂ ↦ a j * x / (1 - b j * x)) (ball 0 δ) := by
        refine ((differentiableOn_const (a j)).mul differentiableOn_id).div
          ((differentiableOn_const 1).sub
            ((differentiableOn_const (b j)).mul differentiableOn_id)) fun x hx ↦ ?_
        have hbu := hδ_nb (fun _ ↦ x)
          ((pi_mem_ball_zero_iff hδ_pos).mpr fun _ ↦ mem_ball_zero_iff.mp hx) j
        intro h0
        rw [sub_eq_zero] at h0
        rw [← h0, norm_one] at hbu
        linarith
      exact h1d.comp hproj hmaps
    have hP_diff : Differentiable ℂ P := by
      refine Differentiable.fun_sum fun γ _ ↦ ?_
      exact ((MultiIndex.contDiff_monomial (𝕜 := ℂ) (n := 1) γ).differentiable
        (by simp)).mul_const _
    exact hP_diff.differentiableOn.comp hζ_diff (mapsTo_univ _ _)
  let cQ : (Fin n → ℕ) → ℂ := fun β ↦
    ∑ γ ∈ S, holomorphicTaylorCoeff F 0 γ * ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (β j)
  have hg₁_hasSum : ∀ t ∈ ball (0 : Fin n → ℂ) δ,
      HasSum (fun β : Fin n → ℕ ↦ (∏ j, t j ^ β j) • holomorphicTaylorCoeff f z β) (g₁ t) := by
    intro t ht
    have hsub : (univ.pi fun j : Fin n ↦ closedBall (z j) (‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2)) ⊆
        ball (0 : Fin n → ℂ) 1 := by
      intro y hy
      rw [pi_mem_ball_zero_iff zero_lt_one]
      intro j
      have hzt : ‖z‖ + ‖t‖ < 1 := by
        have h1 := mem_ball_zero_iff.mp (hδ_ball t ht)
        have htn : ‖t‖ < (1 - ‖z‖) / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
        linarith
      have hyj : dist (y j) (z j) ≤ ‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2 := hy j trivial
      calc ‖y j‖ = ‖(y j - z j) + z j‖ := by rw [sub_add_cancel]
        _ ≤ ‖y j - z j‖ + ‖z j‖ := norm_add_le _ _
        _ ≤ (‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2) + ‖z‖ :=
          add_le_add (by simpa [dist_eq_norm] using hyj) (norm_le_pi_norm z j)
        _ < 1 := by linarith
    have hRpos : ∀ j : Fin n, 0 < ‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2 := fun j ↦ by
      have htn : ‖t‖ < (1 - ‖z‖) / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
      linarith [norm_nonneg t]
    have hzt_mem : z + t ∈ univ.pi fun j : Fin n ↦
        ball (z j) (‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2) := fun j _ ↦ by
      rw [mem_ball, dist_eq_norm, Pi.add_apply, add_sub_cancel_left]
      have htn : ‖t‖ < (1 - ‖z‖) / 2 := (mem_ball_zero_iff.mp ht).trans_le (min_le_left _ _)
      calc ‖t j‖ ≤ ‖t‖ := norm_le_pi_norm t j
        _ < ‖t‖ + (1 - (‖z‖ + ‖t‖)) / 2 := by linarith
    simpa only [g₁, Pi.add_apply, add_sub_cancel_left] using
      hasSum_holomorphicTaylorCoeff isOpen_ball hf.differentiableOn hRpos hsub hzt_mem
  have hg₂_hasSum : ∀ t ∈ ball (0 : Fin n → ℂ) δ,
      HasSum (fun β : Fin n → ℕ ↦ (∏ j, t j ^ β j) • cQ β) (g₂ t) := fun t ht ↦ by
    have hterm : ∀ γ ∈ S, HasSum (fun β : Fin n → ℕ ↦
        (∏ j, t j ^ β j) • (holomorphicTaylorCoeff F 0 γ *
          ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (β j)))
        (MultiIndex.monomial (ζ t) γ * holomorphicTaylorCoeff F 0 γ) := fun γ _ ↦ by
      have h1 : ∀ j : Fin n, HasSum (fun k : ℕ ↦ moebiusPowCoeff (a j) (b j) (γ j) k * t j ^ k)
          ((a j * t j / (1 - b j * t j)) ^ γ j) := fun j ↦
        (hasSum_moebiusPowCoeff (a j) (b j) (γ j) ((hδ_nb t ht j).trans (by norm_num))).1
      have h2 : ∀ j : Fin n, Summable fun k : ℕ ↦
          ‖moebiusPowCoeff (a j) (b j) (γ j) k * t j ^ k‖ := fun j ↦
        (hasSum_moebiusPowCoeff (a j) (b j) (γ j) ((hδ_nb t ht j).trans (by norm_num))).2
      have hp := (hasSum_prod_of_coord_hasSum n (fun j u ↦ (a j * u / (1 - b j * u)) ^ γ j)
        (fun j ↦ moebiusPowCoeff (a j) (b j) (γ j)) t h1 h2).1
      have hpm := hp.mul_left (holomorphicTaylorCoeff F 0 γ)
      rw [show MultiIndex.monomial (ζ t) γ * holomorphicTaylorCoeff F 0 γ =
          holomorphicTaylorCoeff F 0 γ * ∏ j : Fin n, (a j * t j / (1 - b j * t j)) ^ γ j by
        simp only [MultiIndex.monomial_def, ζ]; ring]
      exact hpm.congr_fun fun β ↦ by simp only [smul_eq_mul]; ring
    have hsum_all := hasSum_sum hterm
    refine hsum_all.congr_fun fun β ↦ ?_
    simp only [cQ, smul_eq_mul, Finset.mul_sum]
  have hc₁ : holomorphicTaylorCoeff g₁ 0 α = holomorphicTaylorCoeff f z α := by
    have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_ball.mpr hδ_pos) isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg₁_diff
    have heq := huniq.unique (fun t ht ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg₁_diff ht) hg₁_hasSum
    exact congrFun heq α
  have hc₂ : holomorphicTaylorCoeff g₂ 0 α = cQ α := by
    have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_ball.mpr hδ_pos) isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg₂_diff
    have heq := huniq.unique (fun t ht ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg₂_diff ht) hg₂_hasSum
    exact congrFun heq α
  have hg_sub : DifferentiableOn ℂ (fun t ↦ g₁ t - g₂ t) (ball 0 δ) := hg₁_diff.sub hg₂_diff
  have hc_sub : holomorphicTaylorCoeff (fun t ↦ g₁ t - g₂ t) 0 α =
      holomorphicTaylorCoeff f z α - cQ α := by
    have huniq := existsUnique_hasSum_monomial_of_isCompleteReinhardt
      (nonempty_ball.mpr hδ_pos) isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg_sub
    have hdiff_sum : ∀ t ∈ ball (0 : Fin n → ℂ) δ,
        HasSum (fun β : Fin n → ℕ ↦ (∏ j, t j ^ β j) • (holomorphicTaylorCoeff f z β - cQ β))
          (g₁ t - g₂ t) := fun t ht ↦ by
      simpa only [smul_sub] using (hg₁_hasSum t ht).sub (hg₂_hasSum t ht)
    have heq := huniq.unique (fun t ht ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
      isOpen_ball (isCompleteReinhardt_ball n hδ_pos) hg_sub ht) hdiff_sum
    exact congrFun heq α
  let C₀ : ℝ := 2 * ((n : ℝ) * 2 * B) ^ (M + 1)
  have hbound_rho : ∀ ρ : ℝ, 0 < ρ → ρ < δ → ‖holomorphicTaylorCoeff f z α - cQ α‖ ≤ C₀ * ρ := by
    intro ρ hρ0 hρδ
    have hsub : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) ρ) ⊆ ball (0 : Fin n → ℂ) δ := by
      have hpi : (univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) ρ) =
          closedBall (0 : Fin n → ℂ) ρ := (closedBall_pi (0 : Fin n → ℂ) hρ0.le).symm
      exact hpi ▸ closedBall_subset_ball hρδ
    have htorus : ∀ t ∈ univ.pi (fun _ : Fin n ↦ sphere (0 : ℂ) ρ),
        ‖g₁ t - g₂ t‖ ≤ C₀ * ρ ^ (M + 1) := fun t ht ↦ by
      have ht_ball : t ∈ ball (0 : Fin n → ℂ) δ :=
        hsub (pi_mono (fun _ _ ↦ sphere_subset_closedBall) ht)
      have ht_norm : ‖t‖ ≤ ρ := by
        rw [pi_norm_le_iff_of_nonneg hρ0.le]
        exact fun j ↦ (mem_sphere_zero_iff_norm.mp (ht j trivial)).le
      have hrem := norm_taylorRemainder_le hn1 hF M (hδ_ζ t ht_ball).2
      change ‖F (ζ t) - P (ζ t)‖ ≤ 2 * ((n : ℝ) * ‖ζ t‖) ^ (M + 1) at hrem
      rw [hFζ_eq t ht_ball] at hrem
      have hnw_le : (n : ℝ) * ‖ζ t‖ ≤ ((n : ℝ) * 2 * B) * ρ := by
        calc (n : ℝ) * ‖ζ t‖ ≤ (n : ℝ) * (2 * B * ‖t‖) :=
              mul_le_mul_of_nonneg_left (hδ_ζ t ht_ball).1 (Nat.cast_nonneg _)
          _ ≤ (n : ℝ) * (2 * B * ρ) := by gcongr
          _ = ((n : ℝ) * 2 * B) * ρ := by ring
      calc ‖g₁ t - g₂ t‖ ≤ 2 * ((n : ℝ) * ‖ζ t‖) ^ (M + 1) := hrem
        _ ≤ 2 * (((n : ℝ) * 2 * B) * ρ) ^ (M + 1) := by gcongr
        _ = C₀ * ρ ^ (M + 1) := by dsimp [C₀]; rw [mul_pow]; ring
    have hcauchy := norm_cauchyPowerCoeff_le (c := (0 : Fin n → ℂ)) (R := fun _ ↦ ρ)
      (fun _ ↦ hρ0) htorus α
    have heq := holomorphicTaylorCoeff_eq_cauchyPowerCoeff (c := (0 : Fin n → ℂ)) isOpen_ball
      hg_sub (fun _ ↦ hρ0) hsub α
    rw [← heq, hc_sub] at hcauchy
    have hprod_eq : (∏ j : Fin n, ρ⁻¹ ^ α j) = ρ⁻¹ ^ M := by
      simp [M, MultiIndex.degree_def, Finset.prod_pow_eq_pow_sum]
    rw [hprod_eq] at hcauchy
    calc ‖holomorphicTaylorCoeff f z α - cQ α‖
        ≤ C₀ * ρ ^ (M + 1) * ρ⁻¹ ^ M := hcauchy
      _ = C₀ * ρ := by rw [pow_succ, inv_pow]; field_simp [hρ0.ne']
  have hlim0 : Tendsto (fun ρ : ℝ ↦ C₀ * ρ) (𝓝[>] 0) (𝓝 (C₀ * 0)) :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).const_mul C₀
  have hev0 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ‖holomorphicTaylorCoeff f z α - cQ α‖ ≤ C₀ * ρ := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ρ hρ
    exact hbound_rho ρ hρ.1 hρ.2
  have hzero : ‖holomorphicTaylorCoeff f z α - cQ α‖ ≤ 0 := by
    simpa using ge_of_tendsto hlim0 hev0
  have heq_main : holomorphicTaylorCoeff f z α = cQ α :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  rw [heq_main]
  let Box : Fin n → Finset ℕ := fun j ↦ if α j = 0 then {0} else Finset.Icc 1 (α j)
  let T : Finset (MultiIndex n) := Fintype.piFinset Box
  have hT_sub : T ⊆ S := fun γ hγ ↦ by
    have hle : ∀ j : Fin n, γ j ≤ α j := fun j ↦ by
      have hj := (Fintype.mem_piFinset.mp hγ) j
      dsimp [Box] at hj
      split_ifs at hj with h0
      · rw [Finset.mem_singleton.mp hj, h0]
      · exact (Finset.mem_Icc.mp hj).2
    have hdeg_le : γ.degree ≤ M := Finset.sum_le_sum fun j _ ↦ hle j
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hdeg_le⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hle j).trans (MultiIndex.apply_le_degree α j)))
  have hzero_off : ∀ γ ∈ S, γ ∉ T →
      holomorphicTaylorCoeff F 0 γ * ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (α j) = 0 := by
    intro γ _ hγT
    rw [Fintype.mem_piFinset] at hγT
    push Not at hγT
    obtain ⟨j, hj⟩ := hγT
    have hmoeb : moebiusPowCoeff (a j) (b j) (γ j) (α j) = 0 := by
      dsimp [Box] at hj
      dsimp [moebiusPowCoeff]
      split_ifs at hj with h0
      · have hγj : γ j ≠ 0 := by simpa using hj
        have hlt : α j < γ j := by omega
        simp [hγj, hlt]
      · have hle_or_gt : γ j = 0 ∨ α j < γ j := by
          simp only [Finset.mem_Icc, not_and, not_le] at hj
          by_cases hγ0 : γ j = 0
          · exact Or.inl hγ0
          · exact Or.inr (hj (Nat.one_le_iff_ne_zero.mpr hγ0))
        rcases hle_or_gt with hγ0 | hgt
        · simp [hγ0, h0]
        · have hγ_ne : γ j ≠ 0 := by omega
          simp [hγ_ne, hgt]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hmoeb, mul_zero]
  have hcQ_eq : cQ α = ∑ γ ∈ T,
      holomorphicTaylorCoeff F 0 γ * ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (α j) := by
    dsimp [cQ]
    rw [← Finset.sum_subset hT_sub hzero_off]
  rw [hcQ_eq]
  have hT_ne : ∀ γ ∈ T, γ ≠ 0 := fun γ hγ hγ0 ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, α j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hα (funext h)
    have hmem0 := (Fintype.mem_piFinset.mp hγ) j₀
    dsimp [Box] at hmem0
    rw [ite_eq_right (fun h ↦ absurd h hj₀)] at hmem0
    have h1 : 1 ≤ γ j₀ := (Finset.mem_Icc.mp hmem0).1
    rw [hγ0] at h1
    simp at h1
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ α j ≠ 0
  have hnorm_bound :
      ‖∑ γ ∈ T, holomorphicTaylorCoeff F 0 γ *
          ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (α j)‖ ≤
        (1 - ‖f z‖ ^ 2) * ∑ γ ∈ T, ∏ j ∈ J,
          ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hFγ : ‖holomorphicTaylorCoeff F 0 γ‖ ≤ 1 - ‖f z‖ ^ 2 := by
      simpa [hF0] using hF.norm_holomorphicTaylorCoeff_le (hT_ne γ hγ)
    have hprod_norm :
        ‖∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (α j)‖ =
          ∏ j ∈ J, ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j) := by
      rw [norm_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ α j ≠ 0)]
      have hnotJ : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ α j ≠ 0),
          ‖moebiusPowCoeff (a j) (b j) (γ j) (α j)‖ = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hαj0 : α j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        have hγj0 : γ j = 0 := by
          have := (Fintype.mem_piFinset.mp hγ) j
          dsimp [Box] at this
          rw [ite_eq_left hαj0] at this
          exact Finset.mem_singleton.mp this
        simp [moebiusPowCoeff, hγj0, hαj0]
      rw [hnotJ, mul_one]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hαj : α j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hjbox := (Fintype.mem_piFinset.mp hγ) j
      dsimp [Box] at hjbox
      rw [ite_eq_right hαj, Finset.mem_Icc] at hjbox
      have hγj : γ j ≠ 0 := by omega
      have hnot_lt : ¬ α j < γ j := by omega
      simp only [moebiusPowCoeff, ite_eq_right hγj, ite_eq_right hnot_lt]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    rw [norm_mul, hprod_norm]
    exact mul_le_mul_of_nonneg_right hFγ (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hprod_sum :
      (∑ γ ∈ T, ∏ j ∈ J,
          ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j)) =
        ∏ j ∈ J, ∑ k ∈ Box j,
          ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k) := by
    let g : Fin n → ℕ → ℝ := fun j k ↦
      if j ∈ J then ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k) else 1
    have hL : (∑ γ ∈ T, ∏ j ∈ J,
        ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j)) =
        ∑ γ ∈ T, ∏ j : Fin n, g j (γ j) := by
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j ∈ J)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ J), g j (γ j) =
          ∏ j ∈ J, ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.prod_congr rfl fun j hj ↦ by simp [g, hj]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ J), g j (γ j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [g, (Finset.mem_filter.mp hj).2]
      rw [h1, h2, mul_one]
    have hR : (∏ j ∈ J, ∑ k ∈ Box j,
        ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k)) =
        ∏ j : Fin n, ∑ k ∈ Box j, g j k := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j ∈ J)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ J), ∑ k ∈ Box j, g j k =
          ∏ j ∈ J, ∑ k ∈ Box j,
            ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k) := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        refine Finset.prod_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ by simp [g, hj]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ J), ∑ k ∈ Box j, g j k = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hjnot : j ∉ J := (Finset.mem_filter.mp hj).2
        have hαj0 : α j = 0 := by simpa [J] using hjnot
        have hBox : Box j = {0} := by simp [Box, hαj0]
        rw [hBox, Finset.sum_singleton]; simp [g, hjnot]
      rw [h1, h2, mul_one]
    let e : (∀ j : Fin n, ↥(Box j)) ≃ ↥T :=
      { toFun φ := ⟨fun j ↦ (φ j).val, Fintype.mem_piFinset.mpr fun j ↦ (φ j).property⟩
        invFun γ := fun j ↦ ⟨γ.val j, (Fintype.mem_piFinset.mp γ.property) j⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    have hL2 : (∑ γ ∈ T, ∏ j : Fin n, g j (γ j)) =
        ∑ φ : (∀ j : Fin n, ↥(Box j)), ∏ j : Fin n, g j (φ j).val := by
      rw [← Finset.sum_coe_sort T (fun γ ↦ ∏ j : Fin n, g j (γ j))]
      exact (e.sum_comp (fun γ : ↥T ↦ ∏ j : Fin n, g j (γ.val j))).symm
    have hR2 : (∏ j : Fin n, ∑ k ∈ Box j, g j k) =
        ∏ j : Fin n, ∑ k : ↥(Box j), g j k.val :=
      Finset.prod_congr rfl fun j _ ↦ (Finset.sum_coe_sort (Box j) (g j)).symm
    rw [hL, hR, hL2, hR2]
    exact (Fintype.prod_sum fun j (k : ↥(Box j)) ↦ g j k.val).symm
  have hinner : ∀ j ∈ J,
      (∑ k ∈ Box j, ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k)) ≤
        (1 + ‖z‖) ^ (α j - 1) / (1 - ‖z‖ ^ 2) ^ (α j) := fun j hj ↦ by
    have hαj : α j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hBox : Box j = Finset.Icc 1 (α j) := ite_eq_right hαj
    rw [hBox]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hαj
    rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hIcc : (∑ k ∈ Finset.Icc 1 (m + 1),
        ((m.choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (m + 1 - k))) =
        ‖a j‖ * ∑ r ∈ Finset.range (m + 1),
          ‖a j‖ ^ r * ‖b j‖ ^ (m - r) * (m.choose r : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr
          ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hr)⟩, by omega⟩) (fun k hk ↦ ?_)
      · have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
      · have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
      · have h1 := (Finset.mem_Icc.mp hk).1
        have hsub_eq : m + 1 - k = m - (k - 1) := by omega
        have hpow : ‖a j‖ ^ k = ‖a j‖ * ‖a j‖ ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1]
        rw [hsub_eq, hpow]; ring
    rw [hIcc, ← add_pow ‖a j‖ ‖b j‖ m]
    have haj_norm : ‖a j‖ = (1 - ‖z j‖ ^ 2)⁻¹ := by
      dsimp [a]; rw [norm_inv, Complex.norm_of_nonneg (hzj_sq_pos j).le]
    have hbj_norm : ‖b j‖ = ‖z j‖ * (1 - ‖z j‖ ^ 2)⁻¹ := by
      dsimp [b]; rw [norm_mul, norm_conj, haj_norm]
    have hsum_ab : ‖a j‖ + ‖b j‖ = (1 + ‖z j‖) / (1 - ‖z j‖ ^ 2) := by
      rw [haj_norm, hbj_norm]; ring
    have heq_j : ‖a j‖ * (‖a j‖ + ‖b j‖) ^ m = (1 + ‖z j‖) ^ m / (1 - ‖z j‖ ^ 2) ^ (m + 1) := by
      rw [hsum_ab, haj_norm, div_pow, pow_succ']; field_simp [(hzj_sq_pos j).ne']; ring
    rw [heq_j]
    have hzj_le : ‖z j‖ ≤ ‖z‖ := norm_le_pi_norm z j
    have hden_le : (1 - ‖z‖ ^ 2) ^ (m + 1) ≤ (1 - ‖z j‖ ^ 2) ^ (m + 1) := by gcongr
    exact div_le_div₀ (by positivity) (by gcongr) (pow_pos hz_sq_pos _) hden_le
  have hprod_le :
      (∏ j ∈ J, ∑ k ∈ Box j,
          ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k)) ≤
        ∏ j ∈ J, ((1 + ‖z‖) ^ (α j - 1) / (1 - ‖z‖ ^ 2) ^ (α j)) := by
    gcongr with j hj
    exact hinner j hj
  have hdeg_sum_J : ∑ j ∈ J, α j = α.degree := by
    rw [MultiIndex.degree_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ α j ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ α j ≠ 0), α j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ not_not.mp (Finset.mem_filter.mp hj).2
    rw [h0, add_zero]
  have hsub_sum_J : ∑ j ∈ J, (α j - 1) = α.degree - J.card := by
    have hadd : (∑ j ∈ J, (α j - 1)) + J.card = α.degree := by
      calc (∑ j ∈ J, (α j - 1)) + J.card
          = ∑ j ∈ J, ((α j - 1) + 1) := by simp [Finset.sum_add_distrib]
        _ = ∑ j ∈ J, α j := Finset.sum_congr rfl fun j hj ↦ by
            have := (Finset.mem_filter.mp hj).2
            omega
        _ = α.degree := hdeg_sum_J
    omega
  have hfinal_eq :
      (∏ j ∈ J, ((1 + ‖z‖) ^ (α j - 1) / (1 - ‖z‖ ^ 2) ^ (α j))) =
        (1 / (1 - ‖z‖ ^ 2) ^ α.degree) * (1 + ‖z‖) ^ (α.degree - J.card) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      hdeg_sum_J, hsub_sum_J]
    ring
  have hf_le : 0 ≤ 1 - ‖f z‖ ^ 2 := by
    have hfz := hf.norm_le_one hz
    nlinarith [norm_nonneg (f z)]
  calc ‖∑ γ ∈ T, holomorphicTaylorCoeff F 0 γ *
          ∏ j : Fin n, moebiusPowCoeff (a j) (b j) (γ j) (α j)‖
      ≤ (1 - ‖f z‖ ^ 2) * ∑ γ ∈ T, ∏ j ∈ J,
          ((α j - 1).choose (γ j - 1) : ℝ) * ‖a j‖ ^ (γ j) * ‖b j‖ ^ (α j - γ j) := hnorm_bound
    _ = (1 - ‖f z‖ ^ 2) * ∏ j ∈ J, ∑ k ∈ Box j,
          ((α j - 1).choose (k - 1) : ℝ) * ‖a j‖ ^ k * ‖b j‖ ^ (α j - k) := by rw [hprod_sum]
    _ ≤ (1 - ‖f z‖ ^ 2) * ∏ j ∈ J, ((1 + ‖z‖) ^ (α j - 1) / (1 - ‖z‖ ^ 2) ^ (α j)) :=
          mul_le_mul_of_nonneg_left hprod_le hf_le
    _ = ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) * (1 + ‖z‖) ^ (α.degree - J.card) := by
          rw [hfinal_eq]; ring

/-- **Liu--Chen higher-order Schwarz--Pick inequality** for strict polydisc Schur maps. -/
theorem IsPolydiscStrictSchur.norm_partialDerivVec_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscStrictSchur n f) {α : MultiIndex n} (hα : α ≠ 0)
    {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖partialDerivVec ℂ α f z‖ ≤
      (α.factorial : ℝ) * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) ^ α.degree) *
        (1 + ‖z‖) ^ (α.degree - (Finset.univ.filter fun j : Fin n ↦ α j ≠ 0).card) :=
  hf.isPolydiscSchur.norm_partialDerivVec_le hα hz

/-- **Radial (Euler) derivative Schwarz--Pick bound**: for every `f ∈ IsPolydiscSchur n` and
`z ∈ Metric.ball (0 : Fin n → ℂ) 1`,
`‖eulerDeriv f z‖ ≤ n * ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)`. -/
theorem IsPolydiscSchur.norm_eulerDeriv_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖eulerDeriv f z‖ ≤ (n : ℝ) * ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
  rw [eulerDeriv_def]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k : Fin n,
      ‖z k • partialDerivVec ℂ (Pi.single k 1) f z‖ ≤
        ‖z‖ * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := fun k ↦ by
    have hα : (Pi.single k 1 : MultiIndex n) ≠ 0 := by
      intro h0
      have hk := congrFun h0 k
      simp at hk
    have hpd := hf.norm_partialDerivVec_le hα hz
    have hdeg : MultiIndex.degree (Pi.single k 1 : MultiIndex n) = 1 :=
      MultiIndex.degree_single k 1
    have hfac : MultiIndex.factorial (Pi.single k 1 : MultiIndex n) = 1 := by
      rw [MultiIndex.factorial_def]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      by_cases hjk : j = k <;> simp [hjk]
    have hN : (Finset.univ.filter
        fun j : Fin n ↦ (Pi.single k 1 : MultiIndex n) j ≠ 0).card = 1 := by
      rw [Finset.filter_congr_decidable]
      have hflt : (Finset.univ.filter
          fun j : Fin n ↦ (Pi.single k 1 : MultiIndex n) j ≠ 0) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hjk : j = k <;> simp [hjk]
      rw [hflt, Finset.card_singleton]
    rw [hdeg, hfac, hN, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul, mul_one] at hpd
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm z k) hpd (norm_nonneg _) (norm_nonneg z)
  calc ∑ k : Fin n, ‖z k • partialDerivVec ℂ (Pi.single k 1) f z‖
      ≤ ∑ _k : Fin n, ‖z‖ * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)) := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (n : ℝ) * (‖z‖ * ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2))) := by simp
    _ = (n : ℝ) * ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by ring

/-- **Radial (Euler) derivative Schwarz--Pick bound** for strict polydisc Schur maps. -/
theorem IsPolydiscStrictSchur.norm_eulerDeriv_le {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : IsPolydiscStrictSchur n f) {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) 1) :
    ‖eulerDeriv f z‖ ≤ (n : ℝ) * ‖z‖ * (1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2) :=
  hf.isPolydiscSchur.norm_eulerDeriv_le hz

end LiuChenAndEuler

/-! ### Section 6: Boundary Witnesses and Non-Vacuity -/

section BoundaryWitnesses

/-- Necessity of `α ≠ 0` in `norm_holomorphicTaylorCoeff_le`: for `f ≡ 3/4`,
`‖holomorphicTaylorCoeff f 0 0‖ = 3/4 > 7/16 = 1 - ‖f 0‖ ^ 2`. -/
theorem norm_holomorphicTaylorCoeff_const_three_fourths_zero (n : ℕ) :
    1 - ‖(fun _ : Fin n → ℂ ↦ (3 / 4 : ℂ)) 0‖ ^ 2 <
      ‖holomorphicTaylorCoeff (fun _ : Fin n → ℂ ↦ (3 / 4 : ℂ)) 0 0‖ := by
  rw [holomorphicTaylorCoeff_zero]
  norm_num

/-- Necessity of `α ≠ 0` in `norm_partialDerivVec_le`: for `f ≡ 3/4`, `α = 0` gives
`‖partialDerivVec ℂ 0 f 0‖ = 3/4 > 7/16`. -/
theorem norm_partialDerivVec_const_three_fourths_zero (n : ℕ) :
    (MultiIndex.factorial (0 : MultiIndex n) : ℝ) *
      ((1 - ‖(fun _ : Fin n → ℂ ↦ (3 / 4 : ℂ)) 0‖ ^ 2) /
        (1 - ‖(0 : Fin n → ℂ)‖ ^ 2) ^ MultiIndex.degree (0 : MultiIndex n)) *
      (1 + ‖(0 : Fin n → ℂ)‖) ^
        (MultiIndex.degree (0 : MultiIndex n) -
          (Finset.univ.filter fun j : Fin n ↦ (0 : MultiIndex n) j ≠ 0).card) <
      ‖partialDerivVec ℂ 0 (fun _ : Fin n → ℂ ↦ (3 / 4 : ℂ)) 0‖ := by
  rw [partialDerivVec_zero]
  simp [MultiIndex.degree_zero, MultiIndex.factorial_def]
  norm_num

/-- Non-constant strict polydisc Schur witness: coordinate projection `z ↦ z 0` in
`Fin (n + 1) → ℂ`. -/
theorem isPolydiscStrictSchur_coord_zero (n : ℕ) :
    IsPolydiscStrictSchur (n + 1) (fun z : Fin (n + 1) → ℂ ↦ z 0) :=
  isPolydiscStrictSchur_iff.mpr
    ⟨(differentiable_apply 0).differentiableOn, fun z hz ↦
      (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz)⟩

end BoundaryWitnesses

end Complex
