module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Worst-Case Coherence Lower Bounds in Finite-Dimensional Inner Product Spaces

Worst-case pairwise coherence lower bounds for finite families of unit vectors in a
finite-dimensional inner product space `H` over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`):
`gerzonBound`, `mutualCoherence`, `maxCoherence`, `welch_first_order_bound`, `orthoplex_bound`,
`levenshtein_bound`, `exponential_coherence_bound`, and sharpness witness
`maxCoherence_basisFun_fin_two`.

## References

* K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*,
  arXiv:2201.00980 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Module Set WithLp
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace InnerProductSpace

section GerzonAndCoherence

private lemma rcLike_finrank_real_eq_one_or_two (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 1 ∨ Module.finrank ℝ 𝕜 = 2 := by
  have := Module.finrank_pos (R := ℝ) (M := 𝕜); have := RCLike.finrank_le_two 𝕜; omega

private lemma rcLike_finrank_eq_two_iff_I_ne_zero (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 2 ↔ (RCLike.I : 𝕜) ≠ 0 := by
  refine ⟨fun h2 hI0 ↦ ?_, fun hI ↦ ?_⟩
  · have hspan : Submodule.span ℝ {(1 : 𝕜)} = ⊤ := by
      rw [eq_top_iff]; intro z _
      have hz : z = (RCLike.re z) • (1 : 𝕜) := by
        have := RCLike.re_add_im z
        rw [hI0, mul_zero, add_zero] at this
        simpa [RCLike.real_smul_eq_coe_mul] using this.symm
      rw [hz]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hle : Module.finrank ℝ 𝕜 ≤ 1 := by
      have hcard := finrank_span_le_card (R := ℝ) ({(1 : 𝕜)} : Set 𝕜)
      rw [hspan, finrank_top] at hcard
      exact hcard.trans (by simp)
    omega
  · have hli : LinearIndependent ℝ ![1, (RCLike.I : 𝕜)] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have ha : a = 0 := by
        simpa [RCLike.real_smul_eq_coe_mul, RCLike.I_re_ax] using congrArg RCLike.re hab
      subst ha; simp only [zero_smul, zero_add, smul_eq_zero, or_iff_left hI] at hab
      exact ⟨rfl, hab⟩
    have hge := hli.fintype_card_le_finrank; simp only [Fintype.card_fin] at hge
    have hle := RCLike.finrank_le_two 𝕜
    omega

private lemma rcLike_im_eq_zero_of_finrank_eq_one {𝕜 : Type*} [RCLike 𝕜]
    (h : Module.finrank ℝ 𝕜 = 1) (z : 𝕜) : RCLike.im z = 0 := by
  have hI : (RCLike.I : 𝕜) = 0 := by
    by_contra hne
    have h2 := (rcLike_finrank_eq_two_iff_I_ne_zero 𝕜).mpr hne
    omega
  have hz := RCLike.re_add_im z; rw [hI, mul_zero, add_zero] at hz; rw [← hz, RCLike.ofReal_im]

/-- The **Gerzon bound** `Z(d, 𝕜)`: `d ^ 2` when `Module.finrank ℝ 𝕜 = 2` and `d * (d + 1) / 2`
otherwise. -/
def gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : ℕ :=
  if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2

theorem gerzonBound_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    gerzonBound 𝕜 d = if Module.finrank ℝ 𝕜 = 2 then d ^ 2 else d * (d + 1) / 2 := by rfl

@[simp low, grind =] theorem gerzonBound_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) (d : ℕ) : gerzonBound 𝕜 d = d * (d + 1) / 2 := by
  have hne : Module.finrank ℝ 𝕜 ≠ 2 := fun h2 ↦
    ((rcLike_finrank_eq_two_iff_I_ne_zero 𝕜).mp h2) hI
  simp [gerzonBound, hne]

@[simp low, grind =] theorem gerzonBound_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) (d : ℕ) : gerzonBound 𝕜 d = d ^ 2 := by
  simp [gerzonBound, (rcLike_finrank_eq_two_iff_I_ne_zero 𝕜).mpr hI]

@[simp, grind =] theorem gerzonBound_complex (d : ℕ) : gerzonBound ℂ d = d ^ 2 := by
  simp [gerzonBound, Complex.finrank_real_complex]

@[simp, grind =] theorem gerzonBound_real (d : ℕ) : gerzonBound ℝ d = d * (d + 1) / 2 := by
  simp [gerzonBound]

@[simp, grind =] theorem gerzonBound_zero (𝕜 : Type*) [RCLike 𝕜] : gerzonBound 𝕜 0 = 0 := by
  simp [gerzonBound]

@[simp, grind =] theorem gerzonBound_one (𝕜 : Type*) [RCLike 𝕜] : gerzonBound 𝕜 1 = 1 := by
  simp [gerzonBound]

/-- For every dimension `d`, `d ≤ gerzonBound 𝕜 d`. -/
theorem self_le_gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) : d ≤ gerzonBound 𝕜 d := by
  unfold gerzonBound; split_ifs
  · exact Nat.le_self_pow (by decide) d
  · rcases d with _ | d
    · simp
    · exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul_left (d + 1) (by omega))

/-- When `1 < d`, the Gerzon bound strictly exceeds the ambient dimension `d`. -/
theorem lt_gerzonBound (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 < d) :
    d < gerzonBound 𝕜 d := by
  unfold gerzonBound; split_ifs
  · nlinarith
  · have hle : d + 1 ≤ d * (d + 1) / 2 :=
      (Nat.le_div_iff_mul_le zero_lt_two).mpr (by nlinarith)
    omega

/-- When `1 < d`, `1 < gerzonBound 𝕜 d`. -/
theorem one_lt_gerzonBound (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (hd : 1 < d) :
    1 < gerzonBound 𝕜 d :=
  hd.trans (lt_gerzonBound 𝕜 hd)

/-- Unified real-cast identity `Z(d, 𝕜) = d + (finrank ℝ 𝕜 / 2) * d * (d - 1)`. -/
theorem cast_gerzonBound (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    (gerzonBound 𝕜 d : ℝ) =
      (d : ℝ) + ((Module.finrank ℝ 𝕜 : ℝ) / 2) * (d : ℝ) * ((d : ℝ) - 1) := by
  rcases rcLike_finrank_real_eq_one_or_two 𝕜 with h1 | h2
  · simp only [gerzonBound, h1, OfNat.one_ne_ofNat, ↓reduceIte]
    rw [Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self d)) (by norm_num)]
    push_cast; ring
  · simp only [gerzonBound, h2, ↓reduceIte]; push_cast; ring

end GerzonAndCoherence

section MutualCoherence

private lemma offDiag_image_eq {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (Φ : ι → H) :
    (fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2} =
      {t : ℝ | ∃ i j : ι, i ≠ j ∧ t = ‖⟪Φ i, Φ j⟫_𝕜‖} := by
  ext t; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨a, b, hab, h⟩ ↦ ⟨a, b, hab, h.symm⟩, fun ⟨a, b, hab, h⟩ ↦ ⟨a, b, hab, h.symm⟩⟩

variable {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]
variable (𝕜)

/-- Mutual coherence `max_{i ≠ j} ‖⟪Φ i, Φ j⟫_𝕜‖` of `Φ : ι → H`, or `0` when
`Fintype.card ι ≤ 1`. -/
noncomputable def mutualCoherence (Φ : ι → H) : ℝ :=
  if 1 < Fintype.card ι then
    sSup ((fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}) else 0

/-- Definitional equation for `InnerProductSpace.mutualCoherence`. -/
theorem mutualCoherence_def (Φ : ι → H) :
    mutualCoherence 𝕜 Φ = if 1 < Fintype.card ι then
      sSup ((fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}) else 0 := by rfl

/-- When `Fintype.card ι ≤ 1`, `InnerProductSpace.mutualCoherence 𝕜 Φ = 0`. -/
theorem mutualCoherence_eq_zero_of_card_le_one (hι : Fintype.card ι ≤ 1) (Φ : ι → H) :
    mutualCoherence 𝕜 Φ = 0 := by
  rw [mutualCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hι)]

/-- When `1 < Fintype.card ι`, `mutualCoherence 𝕜 Φ` is the greatest off-diagonal inner norm. -/
theorem isGreatest_norm_inner_mutualCoherence (hι : 1 < Fintype.card ι) (Φ : ι → H) :
    IsGreatest {t : ℝ | ∃ i j : ι, i ≠ j ∧ t = ‖⟪Φ i, Φ j⟫_𝕜‖} (mutualCoherence 𝕜 Φ) := by
  set S : Set ℝ := (fun p : ι × ι ↦ ‖⟪Φ p.1, Φ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}
  obtain ⟨i₀, j₀, hij₀⟩ := Fintype.exists_pair_of_one_lt_card hι
  have hfin : S.Finite := Set.toFinite S
  rw [mutualCoherence_def, ite_eq_left_iff.mpr fun h ↦ absurd hι h, ← offDiag_image_eq (𝕜 := 𝕜) Φ]
  exact ⟨hfin.isCompact.sSup_mem ⟨_, (i₀, j₀), hij₀, rfl⟩, fun _ ht ↦ le_csSup hfin.bddAbove ht⟩

/-- When `1 < Fintype.card ι`, `mutualCoherence 𝕜 Φ` is attained on some `i ≠ j`. -/
theorem exists_ne_norm_inner_eq_mutualCoherence (hι : 1 < Fintype.card ι) (Φ : ι → H) :
    ∃ i j : ι, i ≠ j ∧ ‖⟪Φ i, Φ j⟫_𝕜‖ = mutualCoherence 𝕜 Φ := by
  obtain ⟨i, j, hij, heq⟩ := (isGreatest_norm_inner_mutualCoherence 𝕜 hι Φ).1
  exact ⟨i, j, hij, heq.symm⟩

/-- For any distinct indices `i ≠ j`, `‖⟪Φ i, Φ j⟫_𝕜‖ ≤ mutualCoherence 𝕜 Φ`. -/
theorem norm_inner_le_mutualCoherence (Φ : ι → H) {i j : ι} (hij : i ≠ j) :
    ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ mutualCoherence 𝕜 Φ :=
  (isGreatest_norm_inner_mutualCoherence 𝕜 (Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩) Φ).2
    ⟨i, j, hij, rfl⟩

/-- `InnerProductSpace.mutualCoherence 𝕜 Φ` is always nonnegative. -/
theorem mutualCoherence_nonneg (Φ : ι → H) : 0 ≤ mutualCoherence 𝕜 Φ := by
  by_cases hι : 1 < Fintype.card ι
  · obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hι
    exact (norm_nonneg _).trans (norm_inner_le_mutualCoherence 𝕜 Φ hij)
  · rw [mutualCoherence_eq_zero_of_card_le_one 𝕜 (not_lt.mp hι)]

/-- When `1 < Fintype.card ι`, `mutualCoherence 𝕜 Φ ≤ r` iff `‖⟪Φ i, Φ j⟫_𝕜‖ ≤ r` for `i ≠ j`. -/
theorem mutualCoherence_le_iff (hι : 1 < Fintype.card ι) (Φ : ι → H) {r : ℝ} :
    mutualCoherence 𝕜 Φ ≤ r ↔ ∀ i j : ι, i ≠ j → ‖⟪Φ i, Φ j⟫_𝕜‖ ≤ r := by
  refine ⟨fun hr i j hij ↦ (norm_inner_le_mutualCoherence 𝕜 Φ hij).trans hr, fun hr ↦ ?_⟩
  obtain ⟨i, j, hij, heq⟩ := exists_ne_norm_inner_eq_mutualCoherence 𝕜 hι Φ
  exact heq ▸ hr i j hij

/-- When `1 < Fintype.card ι`, `r ≤ mutualCoherence 𝕜 Φ` iff some distinct pair achieves
`r ≤ ‖⟪Φ i, Φ j⟫_𝕜‖`. -/
theorem le_mutualCoherence_iff (hι : 1 < Fintype.card ι) (Φ : ι → H) {r : ℝ} :
    r ≤ mutualCoherence 𝕜 Φ ↔ ∃ i j : ι, i ≠ j ∧ r ≤ ‖⟪Φ i, Φ j⟫_𝕜‖ := by
  refine ⟨fun hr ↦ ?_, fun ⟨i, j, hij, hle⟩ ↦ hle.trans (norm_inner_le_mutualCoherence 𝕜 Φ hij)⟩
  obtain ⟨i, j, hij, heq⟩ := exists_ne_norm_inner_eq_mutualCoherence 𝕜 hι Φ
  exact ⟨i, j, hij, heq ▸ hr⟩

end MutualCoherence

section MaxCoherence

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Worst-case off-diagonal pairwise coherence `max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖` for `1 < n`. -/
@[expose] noncomputable def maxCoherence {n : ℕ} (_hn : 1 < n) (τ : Fin n → H) : ℝ :=
  mutualCoherence 𝕜 τ

variable (𝕜) in
theorem maxCoherence_eq_mutualCoherence {n : ℕ} (_hn : 1 < n) (τ : Fin n → H) :
    maxCoherence 𝕜 _hn τ = mutualCoherence 𝕜 τ := rfl

variable (𝕜) in
theorem maxCoherence_def {n : ℕ} (hn : 1 < n) (τ : Fin n → H) :
    maxCoherence 𝕜 hn τ = (Finset.univ : Finset (Fin n)).offDiag.sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖ := by
  unfold maxCoherence
  have hcard : 1 < Fintype.card (Fin n) := by simpa using hn
  have hsup := isGreatest_norm_inner_mutualCoherence 𝕜 hcard τ
  have hfin : IsGreatest {t : ℝ | ∃ i j : Fin n, i ≠ j ∧ t = ‖⟪τ i, τ j⟫_𝕜‖}
      ((Finset.univ : Finset (Fin n)).offDiag.sup'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) := by
    refine ⟨?_, fun _ ⟨i, j, hij, ht⟩ ↦
      ht ▸ Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
        (show (i, j) ∈ (Finset.univ : Finset (Fin n)).offDiag from
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)⟩
    obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Fin n)).offDiag)
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖)
    exact ⟨i, j, by simpa using hij, heq⟩
  exact hsup.unique hfin

/-- Every distinct pair `(j, k)` has inner-product magnitude bounded by `maxCoherence 𝕜 hn τ`. -/
theorem norm_inner_le_maxCoherence {n : ℕ} (hn : 1 < n) (τ : Fin n → H) {j k : Fin n}
    (hjk : j ≠ k) : ‖⟪τ j, τ k⟫_𝕜‖ ≤ maxCoherence 𝕜 hn τ :=
  norm_inner_le_mutualCoherence 𝕜 τ hjk

@[simp, grind =] theorem maxCoherence_le_iff {n : ℕ} (hn : 1 < n) (τ : Fin n → H) {c : ℝ} :
    maxCoherence 𝕜 hn τ ≤ c ↔ ∀ j k, j ≠ k → ‖⟪τ j, τ k⟫_𝕜‖ ≤ c :=
  mutualCoherence_le_iff 𝕜 (by simpa using hn) τ

/-- `c ≤ maxCoherence 𝕜 hn τ` holds iff some distinct pair achieves `c ≤ ‖⟪τ j, τ k⟫_𝕜‖`. -/
theorem le_maxCoherence_iff {n : ℕ} (hn : 1 < n) (τ : Fin n → H) {c : ℝ} :
    c ≤ maxCoherence 𝕜 hn τ ↔ ∃ j k, j ≠ k ∧ c ≤ ‖⟪τ j, τ k⟫_𝕜‖ :=
  le_mutualCoherence_iff 𝕜 (by simpa using hn) τ

variable (𝕜) in
/-- Worst-case pairwise coherence is always nonnegative. -/
theorem maxCoherence_nonneg {n : ℕ} (hn : 1 < n) (τ : Fin n → H) : 0 ≤ maxCoherence 𝕜 hn τ :=
  mutualCoherence_nonneg 𝕜 τ

end MaxCoherence

section PolynomialCoherenceBounds

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma withLp_prod_norm_sq {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] (p : WithLp 2 (A × B)) :
    ‖p‖ ^ 2 = ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

private def rcLikeToComplex : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by apply Complex.ext <;> simp
  map_mul' _ _ := by apply Complex.ext <;> simp [RCLike.mul_re, RCLike.mul_im]
  map_zero' := by apply Complex.ext <;> simp
  map_add' _ _ := by apply Complex.ext <;> simp

private lemma rcLikeToComplex_norm (z : 𝕜) : ‖rcLikeToComplex z‖ = ‖z‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt
    (show ‖rcLikeToComplex z‖ ^ 2 = ‖z‖ ^ 2 by rw [Complex.sq_norm, RCLike.norm_sq_eq_def]; rfl)

variable (𝕜) in
private noncomputable def embedComplex [FiniteDimensional 𝕜 H] (x : H) :
    EuclideanSpace ℂ (Fin (Module.finrank 𝕜 H)) :=
  toLp 2 fun a ↦ rcLikeToComplex ((stdOrthonormalBasis 𝕜 H).repr x a)

private lemma norm_inner_embedComplex [FiniteDimensional 𝕜 H] (x y : H) :
    ‖⟪embedComplex 𝕜 x, embedComplex 𝕜 y⟫_ℂ‖ = ‖⟪x, y⟫_𝕜‖ := by
  rw [show ⟪embedComplex 𝕜 x, embedComplex 𝕜 y⟫_ℂ = rcLikeToComplex ⟪x, y⟫_𝕜 by
    rw [← (stdOrthonormalBasis 𝕜 H).repr.inner_map_map x y]
    simp only [embedComplex, PiLp.inner_apply, RCLike.inner_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) ?_
    apply Complex.ext <;> simp [rcLikeToComplex, RCLike.conj_re, RCLike.conj_im],
    rcLikeToComplex_norm]

private lemma norm_embedComplex [FiniteDimensional 𝕜 H] (x : H) : ‖embedComplex 𝕜 x‖ = ‖x‖ := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt (show ‖embedComplex 𝕜 x‖ ^ 2 =
    ‖x‖ ^ 2 by rw [show ‖embedComplex 𝕜 x‖ ^ 2 = ‖⟪embedComplex 𝕜 x, embedComplex 𝕜 x⟫_ℂ‖ by
      rw [inner_self_eq_norm_sq_to_K]; simp, norm_inner_embedComplex,
      show ‖⟪x, x⟫_𝕜‖ = ‖x‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; simp])

private lemma embedComplex_im_eq_zero [FiniteDimensional 𝕜 H] (h1 : Module.finrank ℝ 𝕜 = 1)
    (x : H) (a : Fin (Module.finrank 𝕜 H)) : (embedComplex 𝕜 x a).im = 0 :=
  rcLike_im_eq_zero_of_finrank_eq_one h1 _

private lemma conj_embedComplex_of_finrank_one [FiniteDimensional 𝕜 H]
    (h1 : Module.finrank ℝ 𝕜 = 1) (x : H) (a : Fin (Module.finrank 𝕜 H)) :
    conj (embedComplex 𝕜 x a) = embedComplex 𝕜 x a :=
  Complex.ext rfl (by simp [embedComplex_im_eq_zero h1])

private lemma complex_norm_sq_re (z : ℂ) : ‖z‖ ^ 2 = (conj z * z).re := by
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma complex_conj_conj (z : ℂ) : conj (conj z) = z := Complex.ext rfl (by simp)

private lemma sum_diag_offDiag_unit {n : ℕ} (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1)
    (g : ℝ → ℝ) : ∑ j : Fin n, ∑ k : Fin n, g (‖⟪τ j, τ k⟫_𝕜‖ ^ 2) =
      (n : ℝ) * g 1 + ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, g (‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2) := by
  rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]; congr 1
  simp_rw [show ∀ j, ‖⟪τ j, τ j⟫_𝕜‖ ^ 2 = 1 from fun j ↦ by
    rw [inner_self_eq_norm_sq_to_K, hunit j]; simp]; simp

private lemma sum_gram_matrix_norm_sq [FiniteDimensional 𝕜 H] {n : ℕ} (τ : Fin n → H) :
    let d := Module.finrank 𝕜 H
    let v : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦ embedComplex 𝕜 (τ j)
    ∑ a : Fin d, ∑ b : Fin d, ‖∑ j : Fin n, v j a * conj (v j b)‖ ^ 2 =
      ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := by
  intro d v
  have hw : ∀ j k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 = ‖∑ a : Fin d, conj (v j a) * v k a‖ ^ 2 :=
    fun j k ↦ by
      rw [← norm_inner_embedComplex]; congr 2; simp only [v, PiLp.inner_apply, RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [hw, complex_norm_sq_re]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Complex.re_sum, ← Complex.re_sum]
  refine congrArg Complex.re ?_
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
  let e : (Fin n × Fin n) × (Fin d × Fin d) ≃ (Fin d × Fin d) × (Fin n × Fin n) :=
    ((Equiv.prodComm (Fin n) (Fin n)).prodCongr (Equiv.refl (Fin d × Fin d))).trans
      (Equiv.prodComm (Fin n × Fin n) (Fin d × Fin d))
  rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ↦ by
    simp only [e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodComm_apply,
      Prod.map_apply, Prod.swap_prod_mk, map_mul, complex_conj_conj]; ring

private lemma sum_offDiag_norm_inner_sq_ge [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) * ((n : ℝ) - (Module.finrank 𝕜 H : ℝ)) / (Module.finrank 𝕜 H : ℝ) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 := by
  let d := Module.finrank 𝕜 H
  let v : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦ embedComplex 𝕜 (τ j)
  have hv_unit : ∀ j, ∑ a : Fin d, ‖v j a‖ ^ 2 = 1 := fun j ↦ by
    rw [← EuclideanSpace.norm_sq_eq, norm_embedComplex, hunit j, one_pow]
  have hsum_diag : ∑ a : Fin d, (∑ j : Fin n, ‖v j a‖ ^ 2) = (n : ℝ) := by
    rw [Finset.sum_comm]; simp [hv_unit]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun a ↦ ∑ j : Fin n, ‖v j a‖ ^ 2)
  simp only [one_mul, mul_one, hsum_diag, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hcs
  let M : Fin d → Fin d → ℂ := fun a b ↦ ∑ j : Fin n, v j a * conj (v j b)
  have hM_diag : ∀ a : Fin d, (∑ j : Fin n, ‖v j a‖ ^ 2) ^ 2 = ‖M a a‖ ^ 2 := fun a ↦ by
    rw [show M a a = ((∑ j : Fin n, ‖v j a‖ ^ 2 : ℝ) : ℂ) by
      simp [M, Complex.mul_conj, Complex.normSq_eq_norm_sq],
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := by
    rw [div_le_iff₀ hd_pos, mul_comm]; simp_rw [hM_diag] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖M a b‖) (Finset.mem_univ a)).trans_eq
      (sum_gram_matrix_norm_sq τ)) hd_pos.le)
  rw [sum_diag_offDiag_unit τ hunit (fun t ↦ t), mul_one] at hsum
  linarith [show (n : ℝ) ^ 2 / (d : ℝ) - (n : ℝ) = (n : ℝ) * ((n : ℝ) - (d : ℝ)) / (d : ℝ) by
    field_simp]

/-- **First-Order Welch Bound**: for `n ≥ d > 0` unit vectors in `H` (`1 < n`),
`√((n - d) / (d * (n - 1))) ≤ maxCoherence 𝕜 hn τ`. -/
theorem welch_first_order_bound [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hnd : Module.finrank 𝕜 H ≤ n) (hn : 1 < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    Real.sqrt (((n : ℝ) - (Module.finrank 𝕜 H : ℝ)) /
      ((Module.finrank 𝕜 H : ℝ) * ((n : ℝ) - 1))) ≤ maxCoherence 𝕜 hn τ := by
  rw [← Nat.cast_sub hnd, Real.sqrt_le_iff]; refine ⟨maxCoherence_nonneg 𝕜 hn τ, ?_⟩
  rw [Nat.cast_sub hnd]
  have hd_pos : (0 : ℝ) < Module.finrank 𝕜 H := Nat.cast_pos.mpr hd
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [Nat.one_lt_cast (α := ℝ) |>.mpr hn]
  have hcard : (((Finset.univ : Finset (Fin n)).offDiag.card : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) :=
    by rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
         Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have hcomb := (sum_offDiag_norm_inner_sq_ge hd τ hunit).trans ((Finset.sum_le_sum fun p hp ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_maxCoherence hn τ (by simpa using hp))
      2).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard]))
  have : (0 : ℝ) < n := by positivity
  rw [div_le_iff₀ (mul_pos hd_pos hn1_pos)]; rw [div_le_iff₀ hd_pos] at hcomb; nlinarith

private lemma card_le_succ_of_inner_neg :
    ∀ (N : ℕ) {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W ≤ N → ∀ {n : ℕ} (v : Fin n → W),
        (∀ j k, j ≠ k → ⟪v j, v k⟫_ℝ < 0) → n ≤ N + 1
  | 0, W, _, _, _, hfin, n, v, hneg => by
      have := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hfin)
      by_contra hgt; have hlt := hneg ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      rw [Subsingleton.elim (v _) 0, inner_zero_left] at hlt; exact lt_irrefl 0 hlt
  | N + 1, W, _, _, _, hfin, n, v, hneg => by
      rcases n with _ | m; · omega
      rcases lt_or_ge m 1 with hm | hm; · omega
      let v₀ : W := v 0
      have hv0_ne : v₀ ≠ 0 := fun h0 ↦ lt_irrefl 0 (by
        simpa [show v 0 = 0 from h0] using hneg 0 ⟨1, by omega⟩ (by simp))
      have hnorm_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0_ne)
      let K : Submodule ℝ W := (ℝ ∙ v₀)ᗮ
      have hK_ne : K ≠ ⊤ := fun htop ↦ by
        have hmem : v₀ ∈ K := htop ▸ Submodule.mem_top
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
        linarith
      have hK_fin : Module.finrank ℝ K ≤ N := by have := Submodule.finrank_lt hK_ne; omega
      let u : Fin m → K := fun j ↦ ⟨v j.succ - (⟪v j.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2) • v₀, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm_pos.ne',
          sub_self]⟩
      have hu_neg : ∀ j k : Fin m, j ≠ k → ⟪u j, u k⟫_ℝ < 0 := fun j k hjk ↦ by
        change ⟪(u j : W), (u k : W)⟫_ℝ < 0
        simp only [u, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_comm (v k.succ) v₀]
        have hpos := div_pos (mul_pos_of_neg_of_neg (hneg j.succ 0 (Fin.succ_ne_zero j))
          (hneg k.succ 0 (Fin.succ_ne_zero k))) hnorm_pos
        have := hneg j.succ k.succ (Fin.succ_injective _ |>.ne hjk)
        linarith [show ⟪v j.succ, v k.succ⟫_ℝ - ⟪v j.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2 * ⟪v k.succ, v₀⟫_ℝ -
          (⟪v k.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2 * ⟪v j.succ, v₀⟫_ℝ -
            ⟪v k.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2 * (⟪v j.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2 * ‖v₀‖ ^ 2)) =
          ⟪v j.succ, v k.succ⟫_ℝ - ⟪v j.succ, v₀⟫_ℝ * ⟪v k.succ, v₀⟫_ℝ / ‖v₀‖ ^ 2 by
            field_simp [hnorm_pos.ne']; ring]
      have := card_le_succ_of_inner_neg N hK_fin u hu_neg; omega

private abbrev UpperPair (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }

private lemma sum_sq_split_upperPair {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hsym : ∀ a b, f a b = f b a) : ∑ a : Fin d, ∑ b : Fin d, f a b =
      (∑ a : Fin d, f a a) + 2 * ∑ p : UpperPair d, f p.val.1 p.val.2 := by
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ show f a b =
    (if a = b then f a b else 0) + (if a < b then f a b else 0) + (if b < a then f b a else 0) by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · simp
      · simp [h, h.ne', not_lt.mpr h.le, hsym a b]]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : ∑ a : Fin d, ∑ b : Fin d, (if a = b then f a b else 0) = ∑ a : Fin d, f a a := by
    simp
  have hlow : ∑ a : Fin d, ∑ b : Fin d, (if b < a then f b a else 0) =
      ∑ a : Fin d, ∑ b : Fin d, (if a < b then f a b else 0) := Finset.sum_comm
  have hup : ∑ p : UpperPair d, f p.val.1 p.val.2 =
      ∑ a : Fin d, ∑ b : Fin d, (if a < b then f a b else 0) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2)
      (fun _ ↦ by simp) (fun p ↦ f p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  linarith

private lemma two_mul_card_upperPair_add (d : ℕ) :
    2 * Fintype.card (UpperPair d) + d = d ^ 2 := by
  have h := sum_sq_split_upperPair (d := d) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (show (2 * Fintype.card (UpperPair d) + d : ℝ) = ((d ^ 2 : ℕ) : ℝ) by
    push_cast; linarith)

/-- **Orthoplex (Rankin) Bound**: if `n > gerzonBound 𝕜 (Module.finrank 𝕜 H)` unit vectors lie in
`H` (`0 < d`), `1 / √d ≤ maxCoherence 𝕜 _ τ`. -/
theorem orthoplex_bound [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hn : gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    1 / Real.sqrt (Module.finrank 𝕜 H : ℝ) ≤
      maxCoherence 𝕜 (by have := self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H); omega) τ := by
  set d := Module.finrank 𝕜 H
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hge1 : 1 ≤ gerzonBound 𝕜 d := hd.trans_le (self_le_gerzonBound 𝕜 d)
  have hn1 : 1 < n := by omega
  let ImagIdx := { _p : UpperPair d // Module.finrank ℝ 𝕜 = 2 }
  let W := WithLp 2 (EuclideanSpace ℝ (Fin d) ×
    WithLp 2 (EuclideanSpace ℝ (UpperPair d) × EuclideanSpace ℝ ImagIdx))
  have hW_dim : Module.finrank ℝ W = gerzonBound 𝕜 d := by
    have hcard := two_mul_card_upperPair_add d
    have hdim : Module.finrank ℝ W = d + (Fintype.card (UpperPair d) + Fintype.card ImagIdx) := by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toLinearEquiv.finrank_eq, Module.finrank_prod,
        finrank_euclideanSpace_fin, finrank_euclideanSpace, finrank_euclideanSpace]
    rcases rcLike_finrank_real_eq_one_or_two 𝕜 with hfin1 | hfin2
    · have : IsEmpty ImagIdx := ⟨fun q ↦ absurd q.property (by omega)⟩
      rw [hdim, Fintype.card_eq_zero (α := ImagIdx), add_zero]
      simp only [gerzonBound, hfin1, OfNat.one_ne_ofNat, ↓reduceIte]; symm
      exact Nat.div_eq_of_eq_mul_left zero_lt_two (by nlinarith)
    · rw [hdim, Fintype.card_congr (Equiv.subtypeUnivEquiv (α := UpperPair d) fun _ ↦ hfin2)]
      simp only [gerzonBound, hfin2, ↓reduceIte]; omega
  let v : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦ embedComplex 𝕜 (τ j)
  let F : Fin n → W := fun j ↦ toLp 2 (toLp 2 (fun a ↦ ‖v j a‖ ^ 2),
    toLp 2 (toLp 2 (fun p ↦ Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).re),
            toLp 2 (fun q ↦ Real.sqrt 2 * (v j q.val.val.1 * conj (v j q.val.val.2)).im)))
  let uI : W := toLp 2 (toLp 2 (fun _ ↦ 1 / Real.sqrt (d : ℝ)), 0)
  have huI : ‖uI‖ ^ 2 = 1 := by
    rw [withLp_prod_norm_sq]; simp [uI, EuclideanSpace.norm_sq_eq, Real.sq_sqrt hd_pos.le,
      hd_pos.ne']
  have hFuI : ∀ j, ⟪F j, uI⟫_ℝ = 1 / Real.sqrt (d : ℝ) := fun j ↦ by
    rw [WithLp.prod_inner_apply]; simp only [F, uI, inner_zero_right, add_zero, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, ← Finset.mul_sum]
    rw [← EuclideanSpace.norm_sq_eq, norm_embedComplex, hunit j, one_pow, mul_one]
  have hFinner : ∀ j k, ⟪F j, F k⟫_ℝ = ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 := fun j k ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have him_sum : ∑ q : ImagIdx, Real.sqrt 2 * (v k q.val.val.1 * conj (v k q.val.val.2)).im *
          (Real.sqrt 2 * (v j q.val.val.1 * conj (v j q.val.val.2)).im) =
        ∑ p : UpperPair d, Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).im *
          (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).im) := by
      rcases rcLike_finrank_real_eq_one_or_two 𝕜 with hfin1 | hfin2
      · have : IsEmpty ImagIdx := ⟨fun q ↦ absurd q.property (by omega)⟩
        simp [v, Complex.mul_im, embedComplex_im_eq_zero hfin1]
      · exact (Equiv.subtypeUnivEquiv (α := UpperPair d) (fun _ ↦ hfin2)).sum_comp
          (fun p ↦ Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).im *
            (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).im))
    rw [him_sum, ← Finset.sum_add_distrib]
    let g : Fin d → Fin d → ℝ := fun a b ↦ ((conj (v j a) * v k a) * conj (conj (v j b) * v k b)).re
    have hpair : ∀ p : UpperPair d, Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).re *
          (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).re) +
        Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).im *
          (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).im) = 2 * g p.val.1 p.val.2 :=
            fun p ↦ by
      rw [show Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).re *
            (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).re) +
          Real.sqrt 2 * (v k p.val.1 * conj (v k p.val.2)).im *
            (Real.sqrt 2 * (v j p.val.1 * conj (v j p.val.2)).im) = (Real.sqrt 2 * Real.sqrt 2) *
            ((v k p.val.1 * conj (v k p.val.2)).re * (v j p.val.1 * conj (v j p.val.2)).re +
             (v k p.val.1 * conj (v k p.val.2)).im * (v j p.val.1 * conj (v j p.val.2)).im) by ring,
        Real.mul_self_sqrt (by norm_num)]; dsimp [g]; simp [Complex.mul_re, Complex.mul_im]; ring
    have hgsym : ∀ a b : Fin d, g a b = g b a := fun _ _ ↦ by
      dsimp [g]; simp [Complex.mul_re, Complex.mul_im]; ring
    have hgdiag : ∀ a : Fin d, ‖v k a‖ ^ 2 * ‖v j a‖ ^ 2 = g a a := fun _ ↦ by
      dsimp [g]; simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
    simp_rw [hpair, ← Finset.mul_sum, hgdiag]; rw [← sum_sq_split_upperPair g hgsym]
    have hinner : ⟪v j, v k⟫_ℂ = ∑ a : Fin d, conj (v j a) * v k a := by
      simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    rw [show ∑ a : Fin d, ∑ b : Fin d, g a b = ‖⟪v j, v k⟫_ℂ‖ ^ 2 by
      rw [complex_norm_sq_re, mul_comm, hinner, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]; rfl, norm_inner_embedComplex]
  by_contra hlt; push Not at hlt
  let K : Submodule ℝ W := (ℝ ∙ uI)ᗮ
  have hK_ne : K ≠ ⊤ := fun htop ↦ by
    have hmem : uI ∈ K := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq] at hmem
    linarith
  have hK_fin : Module.finrank ℝ K ≤ gerzonBound 𝕜 d - 1 := by
    have := Submodule.finrank_lt hK_ne; omega
  let E : Fin n → K := fun j ↦ ⟨F j - (1 / Real.sqrt (d : ℝ)) • uI, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      hFuI j, real_inner_self_eq_norm_sq, huI, mul_one, sub_self]⟩
  have hE_neg : ∀ j k : Fin n, j ≠ k → ⟪E j, E k⟫_ℝ < 0 := fun j k hjk ↦ by
    change ⟪(E j : W), (E k : W)⟫_ℝ < 0
    simp only [E, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, huI, mul_one, hFinner, hFuI, real_inner_comm (F k) uI, hFuI]
    have hsq := pow_lt_pow_left₀ ((norm_inner_le_maxCoherence hn1 τ hjk).trans_lt hlt)
      (norm_nonneg _) (by decide : 2 ≠ 0)
    rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le] at hsq
    linarith [show (1 / Real.sqrt (d : ℝ)) * (1 / Real.sqrt (d : ℝ)) = 1 / (d : ℝ) by
      rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hd_pos.le]]
  have := card_le_succ_of_inner_neg (gerzonBound 𝕜 d - 1) hK_fin E hE_neg; omega

private lemma fourth_moment_kernel_nonneg [FiniteDimensional 𝕜 H] {n : ℕ}
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let d : ℝ := Module.finrank 𝕜 H
    0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 * (‖⟪τ j, τ k⟫_𝕜‖ ^ 2 - (m + 1) / (m * d + 1)) := by
  intro m d
  let dNat := Module.finrank 𝕜 H
  let β : ℝ := if Module.finrank ℝ 𝕜 = 1 then 1 else 0
  have hβ_nn : 0 ≤ β := by dsimp [β]; split_ifs <;> norm_num
  have hm_eq : (m + 1) / (m * d + 1) = (2 + β) / (d + 1 + β) := by
    rcases rcLike_finrank_real_eq_one_or_two 𝕜 with h1 | h2
    · simp only [m, β, h1, ↓reduceIte]; push_cast
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    · simp only [m, β, h2, OfNat.ofNat_ne_one, ↓reduceIte]; push_cast; ring
  rw [show ∑ j : Fin n, ∑ k : Fin n,
        ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 * (‖⟪τ j, τ k⟫_𝕜‖ ^ 2 - (m + 1) / (m * d + 1)) =
      (∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 4) -
        ((2 + β) / (d + 1 + β)) * ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 by
    rw [hm_eq]
    simp_rw [mul_sub, ← pow_add, Finset.sum_sub_distrib, mul_comm (‖_‖ ^ 2), ← Finset.mul_sum],
    sub_nonneg]
  let x : Fin n → Fin dNat → ℂ := fun j a ↦ embedComplex 𝕜 (τ j) a
  have hx_unit : ∀ j : Fin n, ∑ a : Fin dNat, conj (x j a) * x j a = 1 := fun j ↦ by
    have h1 : ∑ a : Fin dNat, ‖x j a‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_embedComplex, hunit j, one_pow]
    simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
      h1, Complex.ofReal_one]
  have hw_sq : ∀ j k : Fin n,
      ‖⟪τ j, τ k⟫_𝕜‖ ^ 2 = ‖∑ a : Fin dNat, conj (x j a) * x k a‖ ^ 2 := fun j k ↦ by
    rw [← norm_inner_embedComplex]; congr 2; simp only [x, PiLp.inner_apply, RCLike.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let M : Fin dNat → Fin dNat → ℂ := fun a r ↦ ∑ j : Fin n, x j a * conj (x j r)
  let T : (Fin dNat × Fin dNat × Fin dNat) → Fin dNat → ℂ := fun p r ↦
    ∑ j : Fin n, x j p.1 * x j p.2.1 * conj (x j p.2.2) * conj (x j r)
  have hT_sum : ∑ j : Fin n, ∑ k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 4 =
      ∑ r : Fin dNat, ∑ p : Fin dNat × Fin dNat × Fin dNat, ‖T p r‖ ^ 2 := by
    have hw4 : ∀ j k : Fin n, ‖⟪τ j, τ k⟫_𝕜‖ ^ 4 =
        (∑ p : (Fin dNat × Fin dNat × Fin dNat) × Fin dNat,
          conj (x j p.1.1 * x j p.1.2.1 * conj (x j p.1.2.2) * conj (x j p.2)) *
            (x k p.1.1 * x k p.1.2.1 * conj (x k p.1.2.2) * conj (x k p.2))).re := fun j k ↦ by
      let w := ∑ a : Fin dNat, conj (x j a) * x k a
      have hprod : ∑ p : (Fin dNat × Fin dNat × Fin dNat) × Fin dNat,
          conj (x j p.1.1 * x j p.1.2.1 * conj (x j p.1.2.2) * conj (x j p.2)) *
            (x k p.1.1 * x k p.1.2.1 * conj (x k p.1.2.2) * conj (x k p.2)) =
          (w * conj w) * (w * conj w) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, show ∀ a b c r : Fin dNat,
          conj (x j a * x j b * conj (x j c) * conj (x j r)) *
            (x k a * x k b * conj (x k c) * conj (x k r)) =
            (conj (x j a) * x k a) * ((conj (x j b) * x k b) *
              ((x j c * conj (x k c)) * (x j r * conj (x k r)))) by
          intros; simp only [map_mul, complex_conj_conj]; ring, ← Finset.mul_sum, ← Finset.sum_mul,
          show ∑ a : Fin dNat, x j a * conj (x k a) = conj w by simp [w, map_sum, mul_comm]]
        change w * (w * (conj w * conj w)) = _; ring
      rw [hprod, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
        Complex.ofReal_re, ← sq, ← hw_sq]; ring
    simp_rw [hw4, Complex.re_sum]; rw [← Fintype.sum_prod_type', Finset.sum_comm,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [complex_norm_sq_re, Fintype.sum_prod_type]
    simp_rw [T, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  have hr_bound : ∀ r : Fin dNat, (2 + β) * ∑ a : Fin dNat, ‖M a r‖ ^ 2 ≤
      (d + 1 + β) * ∑ p : Fin dNat × Fin dNat × Fin dNat, ‖T p r‖ ^ 2 := fun r ↦ by
    let S : ℝ := ∑ a : Fin dNat, ‖M a r‖ ^ 2
    let Q : ℝ := ∑ p : Fin dNat × Fin dNat × Fin dNat, ‖T p r‖ ^ 2
    let D : Fin dNat × Fin dNat × Fin dNat → ℂ := fun p ↦
      (if p.2.1 = p.2.2 then M p.1 r else 0) + (if p.1 = p.2.2 then M p.2.1 r else 0) +
        (if Module.finrank ℝ 𝕜 = 1 ∧ p.1 = p.2.1 then M p.2.2 r else 0)
    have htr : ∀ a : Fin dNat, ∑ b : Fin dNat, T (a, b, b) r = M a r := fun a ↦ by
      simp only [T, M]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [show ∀ b, x j a * x j b * conj (x j b) * conj (x j r) =
        (x j a * conj (x j r)) * (conj (x j b) * x j b) by intros; ring,
        ← Finset.mul_sum, hx_unit j, mul_one]
    have hS_c : ∑ a : Fin dNat, conj (M a r) * M a r = (S : ℂ) := by
      simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_sum]; rfl
    have hTD : (2 + β) * S ≤ ∑ p : Fin dNat × Fin dNat × Fin dNat, ‖T p r‖ * ‖D p‖ := by
      have hc : ∑ p : Fin dNat × Fin dNat × Fin dNat, conj (D p) * T p r =
          ((2 + β : ℝ) : ℂ) * (S : ℂ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, D, map_add, add_mul, Finset.sum_add_distrib]
        have t1 : ∑ a : Fin dNat, ∑ b : Fin dNat, ∑ c : Fin dNat,
            conj (if b = c then M a r else 0) * T (a, b, c) r = (S : ℂ) := by
          simp [apply_ite conj, ← Finset.mul_sum, htr, hS_c]
        have t2 : ∑ a : Fin dNat, ∑ b : Fin dNat, ∑ c : Fin dNat,
            conj (if a = c then M b r else 0) * T (a, b, c) r = (S : ℂ) := by
          have hsym : ∀ a b, T (a, b, a) r = T (b, a, a) r := fun a b ↦
            Finset.sum_congr rfl fun _ _ ↦ by dsimp [T]; ring
          simp only [apply_ite conj, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_comm]; simp [hsym, ← Finset.mul_sum, htr, hS_c]
        have t3 : ∑ a : Fin dNat, ∑ b : Fin dNat, ∑ c : Fin dNat,
            conj (if Module.finrank ℝ 𝕜 = 1 ∧ a = b then M c r else 0) * T (a, b, c) r =
              (β : ℂ) * (S : ℂ) := by
          rcases rcLike_finrank_real_eq_one_or_two 𝕜 with h1 | h2
          · have hsym : ∀ a c, T (a, a, c) r = T (c, a, a) r := fun a c ↦
              Finset.sum_congr rfl fun _ _ ↦ by
                dsimp [T]; simp only [x, conj_embedComplex_of_finrank_one h1]; ring
            have hc3 : ∀ a b : Fin dNat, ∑ c : Fin dNat,
                conj (if Module.finrank ℝ 𝕜 = 1 ∧ a = b then M c r else 0) * T (a, b, c) r =
                if a = b then ∑ c : Fin dNat, conj (M c r) * T (c, a, a) r else 0 := fun a b ↦ by
              by_cases hab : a = b
              · subst hab; simp only [h1, true_and, ↓reduceIte]
                exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsym]
              · simp [hab]
            simp_rw [hc3]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [Finset.sum_comm]; simp [← Finset.mul_sum, htr, hS_c, β, h1]
          · simp [β, h2]
        rw [t1, t2, t3]; push_cast; ring
      rw [show (2 + β) * S = ∑ p : Fin dNat × Fin dNat × Fin dNat, (conj (D p) * T p r).re by
        rw [← Complex.re_sum, hc, ← Complex.ofReal_mul, Complex.ofReal_re]]
      exact Finset.sum_le_sum fun p _ ↦ (Complex.re_le_norm _).trans_eq (by simp [mul_comm])
    have hD2 : ∑ p : Fin dNat × Fin dNat × Fin dNat, ‖D p‖ ^ 2 = (2 + β) * (d + 1 + β) * S := by
      have hpt : ∀ a b c : Fin dNat, ‖D (a, b, c)‖ ^ 2 =
          (if b = c then ‖M a r‖ ^ 2 else 0) + (if a = c then ‖M b r‖ ^ 2 else 0) +
            β * (if a = b then ‖M c r‖ ^ 2 else 0) +
            (2 + 4 * β) * (if a = b then if b = c then ‖M a r‖ ^ 2 else 0 else 0) := fun a b c ↦ by
        rcases rcLike_finrank_real_eq_one_or_two 𝕜 with h1 | h2
        · dsimp [D, β]; simp only [h1, true_and, ↓reduceIte, one_mul]
          split_ifs <;> subst_vars <;> try contradiction
          · rw [show M c r + M c r + M c r = (3 : ℂ) * M c r by ring, norm_mul,
              show ‖(3 : ℂ)‖ = 3 by norm_num, mul_pow]; ring
          all_goals simp
        · dsimp [D, β]
          simp only [h2, OfNat.ofNat_ne_one, false_and, ↓reduceIte, zero_mul, mul_zero, add_zero]
          split_ifs <;> subst_vars <;> try contradiction
          · rw [show M c r + M c r = (2 : ℂ) * M c r by ring, norm_mul, Complex.norm_two, mul_pow]
            ring
          all_goals simp
      have hβ2 : β ^ 2 = β := by dsimp [β]; split_ifs <;> norm_num
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero]
      simp_rw [← Finset.mul_sum]; change d * S + d * S + β * (d * S) + (2 + 4 * β) * S = _
      linear_combination -S * hβ2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs := (pow_le_pow_left₀ (by positivity) hTD 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ ‖T p r‖) (fun p ↦ ‖D p‖))
    rw [hD2] at hcs
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · change (2 + β) * S ≤ (d + 1 + β) * Q; rw [← hS0, mul_zero]; positivity
    · exact le_of_mul_le_mul_left
        (by linarith : ((2 + β) * S) * ((2 + β) * S) ≤ ((2 + β) * S) * ((d + 1 + β) * Q))
        (by positivity)
  rw [← sum_gram_matrix_norm_sq τ, Finset.sum_comm, hT_sum, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < d + 1 + β), mul_comm _ (d + 1 + β), Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦ hr_bound r

/-- **Levenshtein Bound**: if `n > gerzonBound 𝕜 (Module.finrank 𝕜 H)` unit vectors lie in `H`
(`0 < d`, `m = Module.finrank ℝ 𝕜 / 2`),
`√((n * (m + 1) - d * (m * d + 1)) / ((n - d) * (m * d + 1))) ≤ maxCoherence 𝕜 _ τ`. -/
theorem levenshtein_bound [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hn : gerzonBound 𝕜 (Module.finrank 𝕜 H) < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let d : ℝ := Module.finrank 𝕜 H
    Real.sqrt (((n : ℝ) * (m + 1) - d * (m * d + 1)) / (((n : ℝ) - d) * (m * d + 1))) ≤
      maxCoherence 𝕜 (by have := self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H); omega) τ := by
  intro m d
  have hle_gerz := self_le_gerzonBound 𝕜 (Module.finrank 𝕜 H)
  have hn1 : 1 < n := by omega
  have hd_lt_n : d < (n : ℝ) := by dsimp [d]; exact_mod_cast (show Module.finrank 𝕜 H < n by omega)
  have hnd_pos : 0 < (n : ℝ) - d := sub_pos.mpr hd_lt_n
  have hm_pos : 0 < m := by have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos; positivity
  have hd_pos : 0 < d := Nat.cast_pos.mpr hd
  have hmd1_pos : 0 < m * d + 1 := by positivity
  have hden_pos : 0 < ((n : ℝ) - d) * (m * d + 1) := mul_pos hnd_pos hmd1_pos
  let μ := maxCoherence 𝕜 hn1 τ
  rw [Real.sqrt_le_iff]; refine ⟨maxCoherence_nonneg 𝕜 hn1 τ, ?_⟩
  by_cases hμ : (m + 1) / (m * d + 1) ≤ μ ^ 2
  · refine le_trans ?_ hμ; rw [div_le_div_iff₀ hden_pos hmd1_pos]
    have hd1 : 0 ≤ d - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hd)
    linarith [mul_nonneg (mul_nonneg (mul_nonneg hm_pos.le hd_pos.le) hd1) hmd1_pos.le,
      show (m + 1) * (((n : ℝ) - d) * (m * d + 1)) -
        ((n : ℝ) * (m + 1) - d * (m * d + 1)) * (m * d + 1) = m * d * (d - 1) * (m * d + 1) by ring]
  · push Not at hμ
    have hker := fourth_moment_kernel_nonneg (𝕜 := 𝕜) τ hunit; dsimp only at hker
    rw [sum_diag_offDiag_unit τ hunit (fun t ↦ t * (t - (m + 1) / (m * d + 1)))] at hker
    simp only [one_mul] at hker
    have hoff_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 * (‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2 - (m + 1) / (m * d + 1)) ≤
        (∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖⟪τ p.1, τ p.2⟫_𝕜‖ ^ 2) *
          (μ ^ 2 - (m + 1) / (m * d + 1)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _)
          (norm_inner_le_maxCoherence hn1 τ (by simpa using hp)) 2) _) (sq_nonneg _)
    have h0 := hker.trans (add_le_add_right (hoff_le.trans
      (mul_le_mul_of_nonpos_right (sum_offDiag_norm_inner_sq_ge hd τ hunit)
        (sub_nonpos.mpr hμ.le))) _)
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_iff₀ hden_pos]
    have hmul := mul_nonneg (show 0 ≤ d * (m * d + 1) / (n : ℝ) by positivity) h0
    linarith [show d * (m * d + 1) / (n : ℝ) * ((n : ℝ) * (1 - (m + 1) / (m * d + 1)) +
        ((n : ℝ) * ((n : ℝ) - d) / d) * (μ ^ 2 - (m + 1) / (m * d + 1))) =
      μ ^ 2 * (((n : ℝ) - d) * (m * d + 1)) - ((n : ℝ) * (m + 1) - d * (m * d + 1)) by
        field_simp [hd_pos.ne', hn_pos.ne', hmd1_pos.ne']; ring]

end PolynomialCoherenceBounds

section ExponentialBound

private lemma volume_complex_sq_lt (b : ℝ) :
    volume { u : ℂ | ‖u‖ ^ 2 < b } = ENNReal.ofReal b * (NNReal.pi : ℝ≥0∞) := by
  by_cases hb : 0 < b
  · rw [show { u : ℂ | ‖u‖ ^ 2 < b } = Metric.ball (0 : ℂ) (Real.sqrt b) by
      ext u; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      exact ⟨fun h ↦ by
          simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_lt_sqrt (sq_nonneg _) h,
        fun h ↦ by
          simpa [Real.sq_sqrt hb.le] using pow_lt_pow_left₀ h (norm_nonneg u) (by decide : 2 ≠ 0)⟩,
      Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg b), Real.sq_sqrt hb.le]
  · have hb0 := not_lt.mp hb
    rw [show { u : ℂ | ‖u‖ ^ 2 < b } = ∅ by ext u; simp [(hb0.trans (sq_nonneg _)).not_gt],
      measure_empty, ENNReal.ofReal_of_nonpos hb0, zero_mul]

private lemma volume_complex_annulus {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    volume { u : ℂ | a < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 < b } = ENNReal.ofReal (b - a) * (NNReal.pi : ℝ≥0∞) := by
  by_cases hab : a < b
  · have hb : 0 ≤ b := ha.trans hab.le
    rw [show { u : ℂ | a < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 < b } =
        Metric.ball (0 : ℂ) (Real.sqrt b) \ Metric.closedBall (0 : ℂ) (Real.sqrt a) by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
        dist_zero_right, not_le]
      exact ⟨fun ⟨h1, h2⟩ ↦
          ⟨by simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_lt_sqrt (sq_nonneg _) h2,
           by simpa [Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_lt_sqrt ha h1⟩,
        fun ⟨h1, h2⟩ ↦
          ⟨by simpa [Real.sq_sqrt ha] using
                pow_lt_pow_left₀ h2 (Real.sqrt_nonneg a) (by decide : 2 ≠ 0),
           by simpa [Real.sq_sqrt hb] using
                pow_lt_pow_left₀ h1 (norm_nonneg u) (by decide : 2 ≠ 0)⟩⟩,
      measure_sdiff (Metric.closedBall_subset_ball ((Real.sqrt_lt_sqrt_iff ha).mpr hab))
        measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      Complex.volume_ball, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg b),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt hb, Real.sq_sqrt ha,
      ← ENNReal.sub_mul (fun _ _ ↦ ENNReal.coe_ne_top), ENNReal.ofReal_sub _ ha]
  · have hba := not_lt.mp hab
    rw [show { u : ℂ | a < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 < b } = ∅ by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h; linarith,
      measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hba), zero_mul]

private lemma complexCone_disjoint {d : ℕ} {μ ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_sq : ρ ^ 2 = (1 - μ) / 2) {v w : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : ‖⟪v, w⟫_ℂ‖ ≤ μ) {z : EuclideanSpace ℂ (Fin d)}
    (hzv : (1 - ρ ^ 2) * ‖z‖ ^ 2 < ‖⟪v, z⟫_ℂ‖ ^ 2)
    (hzw : (1 - ρ ^ 2) * ‖z‖ ^ 2 < ‖⟪w, z⟫_ℂ‖ ^ 2) : False := by
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by have := (norm_nonneg _).trans hvw; linarith
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp at hzv)
  let u : EuclideanSpace ℂ (Fin d) := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  let αv : ℂ := ⟪u, v⟫_ℂ; let αw : ℂ := ⟪u, w⟫_ℂ
  have hα_sq : ∀ {x : EuclideanSpace ℂ (Fin d)}, (1 - ρ ^ 2) * ‖z‖ ^ 2 < ‖⟪x, z⟫_ℂ‖ ^ 2 →
      1 - ρ ^ 2 < ‖⟪u, x⟫_ℂ‖ ^ 2 := fun {x} hx ↦ by
    rwa [norm_inner_symm u x, show ‖⟪x, u⟫_ℂ‖ = ‖⟪x, z⟫_ℂ‖ / ‖z‖ by
      simp only [u, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]; rw [mul_comm, div_eq_mul_inv],
      div_pow, lt_div_iff₀ (sq_pos_of_pos hnorm_pos)]
  let rv := v - αv • u; let rw' := w - αw • u
  have hurv : ⟪u, rv⟫_ℂ = 0 := by
    simp [rv, αv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
  have hurw : ⟪u, rw'⟫_ℂ = 0 := by
    simp [rw', αw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
  have horth_lt : ∀ {x r : EuclideanSpace ℂ (Fin d)} {α : ℂ}, x = α • u + r → ⟪u, r⟫_ℂ = 0 →
      ‖x‖ = 1 → 1 - ρ ^ 2 < ‖α‖ ^ 2 → ‖r‖ < ρ := fun {x r α} hx hur hx1 hα ↦ by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) (α • u) r
      (by rw [inner_smul_left, hur, mul_zero])
    rw [← hx, hx1, norm_smul, hu_norm, mul_one] at h
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hρ_pos.le] using Real.sqrt_lt_sqrt
      (sq_nonneg _) (by nlinarith [sq ‖α‖, sq ‖r‖] : ‖r‖ ^ 2 < ρ ^ 2)
  have hrv_lt := horth_lt (by simp [rv, αv]) hurv hv (hα_sq hzv)
  have hrw_lt := horth_lt (by simp [rw', αw]) hurw hw (hα_sq hzw)
  have hinner_decomp : ⟪v, w⟫_ℂ = conj αv * αw + ⟪rv, rw'⟫_ℂ := by
    have hrvu : ⟪rv, u⟫_ℂ = 0 := by rw [← inner_conj_symm, hurv, map_zero]
    conv_lhs => rw [show v = αv • u + rv by simp [rv], show w = αw • u + rw' by simp [rw']]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hurw, hrvu,
      inner_self_eq_norm_sq_to_K, hu_norm, mul_zero, add_zero, zero_add]; push_cast; ring
  have htri : ‖αv‖ * ‖αw‖ - ‖rv‖ * ‖rw'‖ ≤ ‖⟪v, w⟫_ℂ‖ := by
    have h1 : ‖conj αv * αw‖ - ‖⟪rv, rw'⟫_ℂ‖ ≤ ‖conj αv * αw + ⟪rv, rw'⟫_ℂ‖ := by
      simpa [sub_neg_eq_add] using norm_sub_norm_le (conj αv * αw) (-⟪rv, rw'⟫_ℂ)
    rw [hinner_decomp]
    linarith [norm_inner_le_norm (𝕜 := ℂ) rv rw', show ‖conj αv * αw‖ = ‖αv‖ * ‖αw‖ by simp]
  have hα_prod : 1 - ρ ^ 2 ≤ ‖αv‖ * ‖αw‖ := by
    by_cases h1ρ_pos : 0 < 1 - ρ ^ 2
    · have hmul := mul_lt_mul''
        (by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt h1ρ (hα_sq hzv))
        (by simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt h1ρ (hα_sq hzw))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt h1ρ] at hmul; exact hmul.le
    · exact (not_lt.mp h1ρ_pos).trans (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  linarith [show ‖rv‖ * ‖rw'‖ < ρ ^ 2 by
    simpa [sq] using mul_lt_mul'' hrv_lt hrw_lt (norm_nonneg _) (norm_nonneg _)]

private noncomputable def rotateSplitComplex (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℂ (EuclideanSpace ℂ (Fin (m + 1)))) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin m) × ℂ) where
  toFun z := toLp 2 (toLp 2 (fun i : Fin m ↦ b.repr z i.succ), b.repr z 0)
  invFun p := b.repr.symm (toLp 2 (Fin.cases p.ofLp.2 fun i : Fin m ↦ p.ofLp.1 i))
  left_inv z := by
    dsimp only; rw [show toLp 2 (Fin.cases (b.repr z 0) fun i : Fin m ↦ b.repr z i.succ) = b.repr z
      by apply PiLp.ext; intro k; exact Fin.cases rfl (fun _ ↦ rfl) k,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv p := by
    dsimp only; rw [← (LinearIsometryEquiv.apply_symm_apply b.repr _).symm]
    apply WithLp.ofLp_injective 2; exact Prod.ext (by apply PiLp.ext; intro _; rfl) rfl
  map_add' x y := by
    simp only [map_add]; apply WithLp.ofLp_injective 2
    exact Prod.ext (by apply PiLp.ext; intro _; rfl) rfl
  map_smul' c x := by
    simp only [RingHom.id_apply, show b.repr (c • x) = c • b.repr x by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]]
    apply WithLp.ofLp_injective 2; exact Prod.ext (by apply PiLp.ext; intro _; rfl) rfl
  norm_map' z := by
    dsimp only; simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt
      (show ‖(toLp 2 (toLp 2 (fun i : Fin m ↦ b.repr z i.succ), b.repr z 0) :
          WithLp 2 (EuclideanSpace ℂ (Fin m) × ℂ))‖ ^ 2 = ‖z‖ ^ 2 by
        rw [withLp_prod_norm_sq, ofLp_toLp, EuclideanSpace.norm_sq_eq,
          ← LinearIsometryEquiv.norm_map b.repr z, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
          add_comm])

private def unitBallCone {m : ℕ} (ρ : ℝ) (v : EuclideanSpace ℂ (Fin (m + 1))) :
    Set (EuclideanSpace ℂ (Fin (m + 1))) :=
  { z | ‖z‖ < 1 ∧ (1 - ρ ^ 2) * ‖z‖ ^ 2 < ‖⟪v, z⟫_ℂ‖ ^ 2 }

private lemma prod_measure_cone_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μX : Measure E)
    [Measure.IsAddHaarMeasure μX] (μC : Measure ℂ) [SFinite μC] {ρ : ℝ}
    (hBXY : MeasurableSet { p : E × ℂ | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 })
    (hCXY : MeasurableSet { p : E × ℂ |
      ((1 - ρ ^ 2) / ρ ^ 2) * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 })
    (hsq_lt : ∀ b : ℝ, μC { u : ℂ | ‖u‖ ^ 2 < b } = ENNReal.ofReal b * (NNReal.pi : ℝ≥0∞))
    (hann : ∀ {a : ℝ}, 0 ≤ a → ∀ b : ℝ,
      μC { u : ℂ | a < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 < b } = ENNReal.ofReal (b - a) * (NNReal.pi : ℝ≥0∞))
    (hρ_pos : 0 < ρ) (h1ρ : 0 ≤ 1 - ρ ^ 2) :
    (μX.prod μC) { p : E × ℂ |
        ((1 - ρ ^ 2) / ρ ^ 2) * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } =
      ENNReal.ofReal (ρ ^ Module.finrank ℝ E) *
        (μX.prod μC) { p : E × ℂ | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } := by
  rw [Measure.prod_apply hCXY, Measure.prod_apply hBXY]
  have hsec_B : ∀ x : E, μC (Prod.mk x ⁻¹' { p : E × ℂ | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 }) =
      ENNReal.ofReal (1 - ‖x‖ ^ 2) * (NNReal.pi : ℝ≥0∞) := fun x ↦ hsq_lt (1 - ‖x‖ ^ 2)
  have hsec_C : ∀ x : E, μC (Prod.mk x ⁻¹' { p : E × ℂ |
      ((1 - ρ ^ 2) / ρ ^ 2) * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 }) =
      ENNReal.ofReal (1 - ‖(ρ⁻¹ : ℝ) • x‖ ^ 2) * (NNReal.pi : ℝ≥0∞) := fun x ↦ by
    change μC { u : ℂ | ((1 - ρ ^ 2) / ρ ^ 2) * ‖x‖ ^ 2 < ‖u‖ ^ 2 ∧ ‖u‖ ^ 2 < 1 - ‖x‖ ^ 2 } = _
    rw [hann (by positivity)]; congr 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), mul_pow, inv_pow]
    field_simp [hρ_pos.ne']; ring
  rw [lintegral_congr hsec_C, lintegral_congr hsec_B]
  have hmeas_B : Measurable (fun x : E ↦ ENNReal.ofReal (1 - ‖x‖ ^ 2)) :=
    (continuous_const.sub (continuous_norm.pow 2)).measurable.ennreal_ofReal
  have hmeas_C : Measurable (fun x : E ↦ ENNReal.ofReal (1 - ‖(ρ⁻¹ : ℝ) • x‖ ^ 2)) :=
    (continuous_const.sub
      (((continuous_const.smul continuous_id).norm).pow 2)).measurable.ennreal_ofReal
  rw [lintegral_mul_const _ hmeas_C, lintegral_mul_const _ hmeas_B, ← mul_assoc]; congr 1
  have hmap := (lintegral_map (μ := μX) hmeas_C (continuous_const.smul continuous_id).measurable
    (f := fun x : E ↦ ENNReal.ofReal (1 - ‖(ρ⁻¹ : ℝ) • x‖ ^ 2)) (g := (ρ • ·))).symm
  rw [Measure.map_addHaar_smul μX hρ_pos.ne', abs_of_pos (inv_pos.mpr (pow_pos hρ_pos _)),
    lintegral_smul_measure, smul_eq_mul] at hmap
  have hlhs : (∫⁻ a : E, ENNReal.ofReal (1 - ‖(ρ⁻¹ : ℝ) • ρ • a‖ ^ 2) ∂μX) =
      ∫⁻ a : E, ENNReal.ofReal (1 - ‖a‖ ^ 2) ∂μX :=
    lintegral_congr fun y ↦ by rw [inv_smul_smul₀ hρ_pos.ne']
  rw [hlhs] at hmap
  rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hρ_pos.ne'), ENNReal.ofReal_one, one_mul]

private lemma volume_unitBallCone_eq (m : ℕ) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (h1ρ : 0 ≤ 1 - ρ ^ 2) {v : EuclideanSpace ℂ (Fin (m + 1))} (hv : ‖v‖ = 1) :
    volume (unitBallCone ρ v) = ENNReal.ofReal (ρ ^ (2 * m)) *
      volume (Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) := by
  have hBXY : MeasurableSet { p : EuclideanSpace ℂ (Fin m) × ℂ | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } :=
    (isOpen_lt (continuous_snd.norm.pow 2)
      (continuous_const.sub (continuous_fst.norm.pow 2))).measurableSet
  have hCXY : MeasurableSet { p : EuclideanSpace ℂ (Fin m) × ℂ |
      ((1 - ρ ^ 2) / ρ ^ 2) * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } :=
    (isOpen_lt (continuous_const.mul (continuous_fst.norm.pow 2))
      (continuous_snd.norm.pow 2)).measurableSet.inter hBXY
  have horth : Orthonormal ℂ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict fun _ ↦ v) := by
    rw [orthonormal_iff_ite]; rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; simp [inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨bj, hbj⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin (m + 1))) horth
  have hbj0 : bj 0 = v := hbj 0 (Set.mem_singleton 0)
  have hMj_mp := (WithLp.volume_preserving_ofLp (EuclideanSpace ℂ (Fin m)) ℂ).comp
    (rotateSplitComplex m bj).measurePreserving
  have hz_norm : ∀ z : EuclideanSpace ℂ (Fin (m + 1)),
      ‖(rotateSplitComplex m bj z).ofLp.1‖ ^ 2 + ‖(rotateSplitComplex m bj z).ofLp.2‖ ^ 2 =
        ‖z‖ ^ 2 ∧ (‖z‖ < 1 ↔ ‖z‖ ^ 2 < 1) := fun z ↦
    ⟨by rw [← withLp_prod_norm_sq (rotateSplitComplex m bj z), LinearIsometryEquiv.norm_map],
     ⟨fun h ↦ by simpa using pow_lt_pow_left₀ h (norm_nonneg z) (by decide : 2 ≠ 0),
      fun h ↦ by simpa [Real.sqrt_sq (norm_nonneg z)] using Real.sqrt_lt_sqrt (sq_nonneg _) h⟩⟩
  have hpre_cone : ((@ofLp 2 (EuclideanSpace ℂ (Fin m) × ℂ)) ∘ rotateSplitComplex m bj) ⁻¹'
      { p | ((1 - ρ ^ 2) / ρ ^ 2) * ‖p.1‖ ^ 2 < ‖p.2‖ ^ 2 ∧ ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } =
      unitBallCone ρ v := by
    ext z; obtain ⟨hn_eq, hz_iff⟩ := hz_norm z
    have hsnd_eq : ‖(rotateSplitComplex m bj z).ofLp.2‖ ^ 2 = ‖⟪v, z⟫_ℂ‖ ^ 2 := by
      change ‖bj.repr z 0‖ ^ 2 = _; rw [bj.repr_apply_apply, hbj0]
    simp only [unitBallCone, Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, hz_iff]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hρ_pos), ← hn_eq, ← hsnd_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩⟩
  have hpre_ball : ((@ofLp 2 (EuclideanSpace ℂ (Fin m) × ℂ)) ∘ rotateSplitComplex m bj) ⁻¹'
      { p | ‖p.2‖ ^ 2 < 1 - ‖p.1‖ ^ 2 } = Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 := by
    ext z; obtain ⟨hn_eq, hz_iff⟩ := hz_norm z
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_ofPred_eq, Metric.mem_ball,
      dist_zero_right, hz_iff]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hfinrank_X : Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2 * m := by
    rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℂ)).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype ℝ]; simp [Complex.finrank_real_complex, mul_comm]
  rw [← hpre_cone, hMj_mp.measure_preimage hCXY.nullMeasurableSet, ← hpre_ball,
    hMj_mp.measure_preimage hBXY.nullMeasurableSet, Measure.volume_eq_prod, ← hfinrank_X]
  exact prod_measure_cone_eq volume volume hBXY hCXY volume_complex_sq_lt
    (fun ha b ↦ volume_complex_annulus ha b) hρ_pos h1ρ

private lemma exponential_coherence_bound_complex {m n : ℕ} (hm : 0 < m) (hn : 1 < n)
    (v : Fin n → EuclideanSpace ℂ (Fin (m + 1))) (hv : ∀ j, ‖v j‖ = 1) :
    1 - 2 * (n : ℝ) ^ (-1 / (m : ℝ)) ≤ maxCoherence ℂ hn v := by
  let μ := maxCoherence ℂ hn v
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hμ1 : 1 ≤ μ
  · linarith [Real.rpow_pos_of_pos hn_pos (-1 / (m : ℝ))]
  · push Not at hμ1
    have hμ0 : 0 ≤ μ := maxCoherence_nonneg ℂ hn v
    let ρ : ℝ := Real.sqrt ((1 - μ) / 2)
    have hρ_sq : ρ ^ 2 = (1 - μ) / 2 := Real.sq_sqrt (by linarith)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
    have h1ρ : 0 ≤ 1 - ρ ^ 2 := by linarith
    have hS_open : ∀ j : Fin n, IsOpen (unitBallCone ρ (v j)) := fun j ↦
      IsOpen.inter (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
          (((continuous_const.inner continuous_id).norm).pow 2))
    have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun j ↦ unitBallCone ρ (v j)) := fun j _ k _ hjk ↦
      (@Set.disjoint_left (EuclideanSpace ℂ (Fin (m + 1))) (unitBallCone ρ (v j))
        (unitBallCone ρ (v k))).mpr fun _ hyj hyk ↦
        complexCone_disjoint hρ_pos hρ_sq (hv j) (hv k) (norm_inner_le_maxCoherence hn v hjk)
          hyj.2 hyk.2
    let B := Metric.ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1
    have hsum_le : ((n : ℝ≥0∞) * ENNReal.ofReal (ρ ^ (2 * m))) * volume B ≤ 1 * volume B := by
      rw [one_mul, mul_assoc]
      calc (n : ℝ≥0∞) * (ENNReal.ofReal (ρ ^ (2 * m)) * volume B)
        _ = ∑ j : Fin n, volume (unitBallCone ρ (v j)) := by
            rw [Finset.sum_congr rfl fun j _ ↦ volume_unitBallCone_eq m hρ_pos h1ρ (hv j),
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = volume (⋃ j ∈ (Finset.univ : Finset (Fin n)), unitBallCone ρ (v j)) :=
            (measure_biUnion_finset hS_disj (fun j _ ↦ (hS_open j).measurableSet)).symm
        _ ≤ volume B := measure_mono fun y hy ↦ by
            simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left] at hy
            rcases hy with ⟨j, hj⟩; simpa [B, Metric.mem_ball, dist_zero_right] using hj.1
    have hball_pos : 0 < volume B := Metric.measure_ball_pos volume 0 zero_lt_one
    have hprod_le1 : ENNReal.ofReal ((n : ℝ) * ρ ^ (2 * m)) ≤ 1 := by
      have h1 := (ENNReal.mul_le_mul_iff_left hball_pos.ne' measure_ball_lt_top.ne).mp hsum_le
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    have hreal_le1 : (n : ℝ) * ρ ^ (2 * m) ≤ 1 := by
      rw [← ENNReal.ofReal_one] at hprod_le1
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hprod_le1
    have hle_inv : (ρ ^ 2) ^ (m : ℝ) ≤ (n : ℝ)⁻¹ := by
      rw [Real.rpow_natCast, ← pow_mul, inv_eq_one_div, le_div_iff₀ hn_pos]; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (sq_nonneg ρ) _) hle_inv
      (one_div_nonneg.mpr hm_pos.le)
    rw [← Real.rpow_mul (sq_nonneg ρ), mul_one_div_cancel hm_pos.ne', Real.rpow_one,
      Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le,
      show -(1 / (m : ℝ)) = -1 / (m : ℝ) by ring] at hpow
    linarith

/-- **Exponential Coherence Bound** (Chabauty–Shannon–Wyner–Mukkavilli–Sabharwal–Erkip–Aazhang):
for `n > 1` unit vectors in `H` (`1 < d`), `1 - 2 * n ^ (-1 / (d - 1)) ≤ maxCoherence 𝕜 hn τ`. -/
theorem exponential_coherence_bound {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 1 < Module.finrank 𝕜 H) (hn : 1 < n) (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    1 - 2 * (n : ℝ) ^ (-1 / ((Module.finrank 𝕜 H : ℝ) - 1)) ≤ maxCoherence 𝕜 hn τ := by
  obtain ⟨m, hm_eq⟩ : ∃ m, Module.finrank 𝕜 H = m + 1 := ⟨Module.finrank 𝕜 H - 1, by omega⟩
  let e : Fin (Module.finrank 𝕜 H) ≃ Fin (m + 1) := finCongr hm_eq
  let v : Fin n → EuclideanSpace ℂ (Fin (m + 1)) := fun j ↦
    toLp 2 fun i ↦ embedComplex 𝕜 (τ j) (e.symm i)
  have hv_unit : ∀ j, ‖v j‖ = 1 := fun j ↦ by
    have hsq : ‖v j‖ ^ 2 = ‖embedComplex 𝕜 (τ j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact e.symm.sum_comp (fun a ↦ ‖embedComplex 𝕜 (τ j) a‖ ^ 2)
    rw [norm_embedComplex, hunit j, one_pow] at hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq
  have hinner : ∀ j k : Fin n, ‖⟪v j, v k⟫_ℂ‖ = ‖⟪τ j, τ k⟫_𝕜‖ := fun j k ↦ by
    rw [← norm_inner_embedComplex (𝕜 := 𝕜)]; congr 1
    simp only [v, PiLp.inner_apply, RCLike.inner_apply]
    exact e.symm.sum_comp (fun a ↦ embedComplex 𝕜 (τ k) a * conj (embedComplex 𝕜 (τ j) a))
  have hcoh : maxCoherence ℂ hn v = maxCoherence 𝕜 hn τ := by
    apply le_antisymm <;> rw [maxCoherence_le_iff] <;> intro j k hjk
    · rw [hinner]; exact norm_inner_le_maxCoherence hn τ hjk
    · rw [← hinner]; exact norm_inner_le_maxCoherence hn v hjk
  rw [show ((Module.finrank 𝕜 H : ℝ) - 1) = (m : ℝ) by rw [hm_eq]; push_cast; ring, ← hcoh]
  exact exponential_coherence_bound_complex (by omega) hn v hv_unit

/-- Concrete non-vacuity and sharpness witness on `EuclideanSpace ℂ (Fin 2)`: the standard
orthonormal basis has unit vectors and achieves exact equality `0 = 1 - 2 * 2 ^ (-1 / (2 - 1))`. -/
theorem maxCoherence_basisFun_fin_two :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun j ↦ EuclideanSpace.basisFun (Fin 2) ℂ j
    (∀ j, ‖e j‖ = 1) ∧
      maxCoherence ℂ (by decide : 1 < 2) e = 0 ∧
      1 - 2 * (2 : ℝ) ^ (-1 / ((Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) - 1)) = 0 := by
  refine ⟨fun j ↦ (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 j, ?_, ?_⟩
  · apply le_antisymm _ (maxCoherence_nonneg ℂ (by decide) _)
    rw [maxCoherence_le_iff]; intro j k hjk
    rw [(EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 hjk, norm_zero]
  · rw [finrank_euclideanSpace_fin]; norm_num

end ExponentialBound

end InnerProductSpace
