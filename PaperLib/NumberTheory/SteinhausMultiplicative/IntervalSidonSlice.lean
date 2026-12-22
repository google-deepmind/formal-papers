module

public import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon
public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic
public import PaperLib.NumberTheory.SteinhausMultiplicative.RoughOmegaShell

import Mathlib.Analysis.MeanInequalities

/-!
# Smooth–Rough Exponent Splitting and Homogeneous Polytorus Slice Estimates

This module develops the coordinate-splitting and homogeneous Fourier-slice machinery used in the
DFOOS full-interval Dirichlet Sidon upper bound:
- splitting exponent vectors `Fin R → ℤ` into low-prime (`Fin r₀ → ℤ`) and high-prime
  (`Fin (R - r₀) → ℤ`) coordinates (`lowExpProj`, `highExpProj`, `spliceExpVec`);
- Haar-averaging slice extraction over the smooth primes (`low_prime_slice_bound`) and
  homogeneous degree-$k$ extraction over `Circle` (`homogeneous_proj_bound`);
- injecting the support of a $k$-homogeneous high-prime slice into `roughOmegaShell N₀ N k`
  (`card_slice_sphere_le_roughOmegaShell`);
- hypercontractive Bohnenblust–Hille + Hölder (`sum_norm_sphere_le_card_rpow_mul_bh`) and
  Parseval + Cauchy–Schwarz (`sum_norm_sphere_le_sqrt_card_mul_norm`) coefficient bounds on subsets
  of `torusAnalyticL1Sphere k n`.

## Main declarations

- `SteinhausMultiplicative.lowExpProj`, `SteinhausMultiplicative.lowExpProj_def`,
  `SteinhausMultiplicative.lowExpProj_apply`, `SteinhausMultiplicative.highExpProj`,
  `SteinhausMultiplicative.highExpProj_def`, `SteinhausMultiplicative.highExpProj_apply`,
  `SteinhausMultiplicative.spliceExpVec`, `SteinhausMultiplicative.spliceExpVec_def`,
  `SteinhausMultiplicative.spliceExpVec_apply`,
  `SteinhausMultiplicative.spliceExpVec_low_high`,
  `SteinhausMultiplicative.lowExpProj_splice`, `SteinhausMultiplicative.highExpProj_splice`
- `SteinhausMultiplicative.low_prime_slice_bound`,
  `SteinhausMultiplicative.homogeneous_proj_bound`
- `SteinhausMultiplicative.card_slice_sphere_le_roughOmegaShell`,
  `SteinhausMultiplicative.sum_norm_sphere_le_card_rpow_mul_bh`,
  `SteinhausMultiplicative.sum_norm_sphere_le_sqrt_card_mul_norm`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory PontryaginDual Set
open scoped Real

namespace SteinhausMultiplicative

/-! ### 1. Smooth–Rough Exponent Splitting -/

/-- Projection of an exponent vector `α : Fin R → ℤ` onto the first `r₀ ≤ R` coordinates. -/
def lowExpProj {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) : Fin r₀ → ℤ :=
  fun j ↦ α ⟨j.val, lt_of_lt_of_le j.isLt hr⟩

/-- Definitional expansion of `lowExpProj`. -/
lemma lowExpProj_def {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) :
    lowExpProj hr α = fun j ↦ α ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
  unfold lowExpProj; rfl

/-- Coordinatewise evaluation of `lowExpProj`. -/
@[simp] lemma lowExpProj_apply {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) (j : Fin r₀) :
    lowExpProj hr α j = α ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
  unfold lowExpProj; rfl

/-- Projection of an exponent vector `α : Fin R → ℤ` onto the complementary `R - r₀` coordinates.
-/
def highExpProj {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) : Fin (R - r₀) → ℤ :=
  fun j ↦ α ⟨r₀ + j.val, by omega⟩

/-- Definitional expansion of `highExpProj`. -/
lemma highExpProj_def {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) :
    highExpProj hr α = fun j ↦ α ⟨r₀ + j.val, by omega⟩ := by
  unfold highExpProj; rfl

/-- Coordinatewise evaluation of `highExpProj`. -/
@[simp] lemma highExpProj_apply {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) (j : Fin (R - r₀)) :
    highExpProj hr α j = α ⟨r₀ + j.val, by omega⟩ := by
  unfold highExpProj; rfl

/-- Concatenation of a low-coordinate vector `α₀ : Fin r₀ → ℤ` and a high-coordinate vector
`β : Fin (R - r₀) → ℤ` into `Fin R → ℤ`. -/
def spliceExpVec (r₀ R : ℕ) (α₀ : Fin r₀ → ℤ) (β : Fin (R - r₀) → ℤ) : Fin R → ℤ :=
  fun j ↦ if hj : j.val < r₀ then α₀ ⟨j.val, hj⟩ else β ⟨j.val - r₀, by omega⟩

/-- Definitional expansion of `spliceExpVec`. -/
lemma spliceExpVec_def (r₀ R : ℕ) (α₀ : Fin r₀ → ℤ) (β : Fin (R - r₀) → ℤ) :
    spliceExpVec r₀ R α₀ β =
      fun j ↦ if hj : j.val < r₀ then α₀ ⟨j.val, hj⟩ else β ⟨j.val - r₀, by omega⟩ := by
  unfold spliceExpVec; rfl

/-- Coordinatewise evaluation of `spliceExpVec`. -/
lemma spliceExpVec_apply (r₀ R : ℕ) (α₀ : Fin r₀ → ℤ) (β : Fin (R - r₀) → ℤ) (j : Fin R) :
    spliceExpVec r₀ R α₀ β j =
      if hj : j.val < r₀ then α₀ ⟨j.val, hj⟩ else β ⟨j.val - r₀, by omega⟩ := by
  unfold spliceExpVec; rfl

/-- Recombining `lowExpProj` and `highExpProj` via `spliceExpVec` recovers `α`. -/
lemma spliceExpVec_low_high {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ) :
    spliceExpVec r₀ R (lowExpProj hr α) (highExpProj hr α) = α := by
  ext j
  dsimp [spliceExpVec, lowExpProj, highExpProj]
  split_ifs with hj
  · rfl
  · congr 1; ext; dsimp; omega

/-- Taking the low projection of a spliced vector recovers the low part. -/
lemma lowExpProj_splice {r₀ R : ℕ} (hr : r₀ ≤ R) (α₀ : Fin r₀ → ℤ) (β : Fin (R - r₀) → ℤ) :
    lowExpProj hr (spliceExpVec r₀ R α₀ β) = α₀ := by
  ext j; simp [lowExpProj, spliceExpVec, j.isLt]

/-- Taking the high projection of a spliced vector recovers the high part. -/
lemma highExpProj_splice {r₀ R : ℕ} (hr : r₀ ≤ R) (α₀ : Fin r₀ → ℤ) (β : Fin (R - r₀) → ℤ) :
    highExpProj hr (spliceExpVec r₀ R α₀ β) = β := by
  ext j
  dsimp [highExpProj, spliceExpVec]
  have hnot : ¬ (r₀ + j.val < r₀) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-! ### 2. Haar-Averaged Slice and Homogeneous Degree Extraction -/

private def spliceCircle (r₀ R : ℕ) (u : Fin r₀ → Circle) (v : Fin (R - r₀) → Circle) :
    Fin R → Circle :=
  fun j ↦ if hj : j.val < r₀ then u ⟨j.val, hj⟩ else v ⟨j.val - r₀, by omega⟩

private lemma prod_spliceCircle_zpow {r₀ R : ℕ} (hr : r₀ ≤ R) (α : Fin R → ℤ)
    (u : Fin r₀ → Circle) (v : Fin (R - r₀) → Circle) :
    (∏ j : Fin R, (spliceCircle r₀ R u v j : ℂ) ^ (α j)) =
      (∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i)) *
        (∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) := by
  let S_low : Finset (Fin R) := Finset.univ.filter fun j : Fin R ↦ j.val < r₀
  let S_high : Finset (Fin R) := Finset.univ.filter fun j : Fin R ↦ ¬ j.val < r₀
  have hunion : (Finset.univ : Finset (Fin R)) = S_low ∪ S_high := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, S_low, S_high, Finset.mem_filter, true_and,
      true_iff]
    exact em (j.val < r₀)
  have hdisj : Disjoint S_low S_high :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · symm
    refine Finset.prod_bij (fun (i : Fin r₀) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin R))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    simp [spliceCircle, lowExpProj, i.isLt]
  · symm
    refine Finset.prod_bij (fun (k : Fin (R - r₀)) _ ↦ (⟨r₀ + k.val, by omega⟩ : Fin R))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun j hj ↦ ?_)
      (fun k _ ↦ ?_)
    · have hj_ge : ¬ j.val < r₀ := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val - r₀, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · have hnot : ¬ (r₀ + k.val < r₀) := by omega
      simp only [spliceCircle, highExpProj, hnot, ↓reduceDIte]
      have hidx : (⟨r₀ + k.val - r₀, by omega⟩ : Fin (R - r₀)) = k :=
        Fin.ext (Nat.add_sub_cancel_left r₀ k.val)
      rw [hidx]

private lemma integrable_of_cont_haarProb {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X]
    [NormedAddCommGroup E] {f : X → E} (hf : Continuous f) :
    Integrable f (TauCeti.haarProb X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_coe_zpow_circle (k : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ k := by
  have h : (fun z : Circle ↦ (z : ℂ) ^ k) =
      (fun z : Circle ↦ (z : ℂ)) ∘ fun z : Circle ↦ z ^ k :=
    funext fun z ↦ (Circle.coe_zpow z k).symm
  rw [h]; exact (continuous_subtypeVal.comp continuous_id).comp (continuous_zpow k)

private lemma continuous_pi_zpow {n : ℕ} (α : Fin n → ℤ) :
    Continuous fun z : Fin n → Circle ↦ ∏ j : Fin n, (z j : ℂ) ^ (α j) :=
  continuous_finsetProd _ fun j _ ↦ (continuous_coe_zpow_circle (α j)).comp (continuous_apply j)

/-- Extraction of the `α₀`-slice on high primes via Haar integration over `Fin r₀ → Circle`. -/
theorem low_prime_slice_bound {r₀ R m : ℕ} (hr : r₀ ≤ R)
    {J_vec : Finset (Fin R → ℤ)}
    (hJ_nonneg : ∀ α ∈ J_vec, ∀ j : Fin R, 0 ≤ α j)
    (hJ_high : ∀ α ∈ J_vec, highExpProj hr α ∈ torusAnalyticL1Ball m (R - r₀))
    (c : (Fin R → ℤ) → ℂ) {M : ℝ}
    (htorus : ∀ z : Fin R → Circle, ‖evalTorusPoly J_vec c (fun j ↦ (z j : ℂ))‖ ≤ M)
    (α₀ : Fin r₀ → ℤ) :
    let c_slice : (Fin (R - r₀) → ℤ) → ℂ := fun β ↦
      if spliceExpVec r₀ R α₀ β ∈ J_vec then c (spliceExpVec r₀ R α₀ β) else 0
    ∀ v : Fin (R - r₀) → Circle,
      ‖evalTorusPoly (torusAnalyticL1Ball m (R - r₀)) c_slice (fun k ↦ (v k : ℂ))‖ ≤ M := by
  intro c_slice v
  let F : (Fin r₀ → Circle) → ℂ := fun u ↦
    (∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
      evalTorusPoly J_vec c (fun j ↦ (spliceCircle r₀ R u v j : ℂ))
  have hF_eq : ∀ u : Fin r₀ → Circle,
      F u = ∑ α ∈ J_vec,
        (c α * ∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) *
          ∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i - α₀ i) := fun u ↦ by
    change (∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
      evalTorusPoly J_vec c (fun j ↦ (spliceCircle r₀ R u v j : ℂ)) = _
    rw [evalTorusPoly_circle J_vec hJ_nonneg c (spliceCircle r₀ R u v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [prod_spliceCircle_zpow hr α u v]
    have hlow : (∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
          (∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i)) =
        ∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i - α₀ i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← zpow_add₀ (Circle.coe_ne_zero (u i)), add_comm, sub_eq_add_neg]
    calc (∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
            (c α * ((∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i)) *
              (∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k))))
        = (c α * ∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) *
            ((∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
              (∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i))) := by ring
      _ = _ := by rw [hlow]
  have hint_eq : ∫ u : Fin r₀ → Circle, F u ∂TauCeti.haarProb (Fin r₀ → Circle) =
      evalTorusPoly (torusAnalyticL1Ball m (R - r₀)) c_slice (fun k ↦ (v k : ℂ)) := by
    have hrew : (∫ u : Fin r₀ → Circle, F u ∂TauCeti.haarProb (Fin r₀ → Circle)) =
        ∫ u : Fin r₀ → Circle,
          (∑ α ∈ J_vec, (c α * ∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) *
            ∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i - α₀ i))
          ∂TauCeti.haarProb (Fin r₀ → Circle) :=
      integral_congr_ae (Filter.Eventually.of_forall hF_eq)
    rw [hrew, integral_finsetSum (f := fun α (u : Fin r₀ → Circle) ↦
      (c α * ∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) *
        ∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i - α₀ i)) J_vec fun α _ ↦
      integrable_of_cont_haarProb
        (continuous_const.mul (continuous_pi_zpow (fun i ↦ lowExpProj hr α i - α₀ i)))]
    simp_rw [integral_const_mul, Circle.integral_pi_zpow_haarProb]
    have hcond : ∀ α : Fin R → ℤ, (fun i : Fin r₀ ↦ lowExpProj hr α i - α₀ i) = 0 ↔
        lowExpProj hr α = α₀ := fun α ↦
      ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (congrFun h i),
       fun h ↦ funext fun i ↦ sub_eq_zero.mpr (congrFun h i)⟩
    simp_rw [hcond, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [evalTorusPoly_circle _ (fun _ hβ ↦ (mem_torusAnalyticL1Ball.mp hβ).1)]
    dsimp only [c_slice]
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun α _ ↦ highExpProj hr α)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨hJ_high α (Finset.mem_filter.mp hα).1, ?_⟩)
      (fun α₁ hα₁ α₂ hα₂ hhigh ↦ ?_)
      (fun β hβ ↦ ?_)
      (fun α hα ↦ ?_)
    · rw [← (Finset.mem_filter.mp hα).2, spliceExpVec_low_high]
      exact (Finset.mem_filter.mp hα).1
    · rw [← spliceExpVec_low_high hr α₁, ← spliceExpVec_low_high hr α₂,
        (Finset.mem_filter.mp hα₁).2, (Finset.mem_filter.mp hα₂).2, hhigh]
    · refine ⟨spliceExpVec r₀ R α₀ β,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hβ).2, lowExpProj_splice hr α₀ β⟩,
        highExpProj_splice hr α₀ β⟩
    · rw [← (Finset.mem_filter.mp hα).2, spliceExpVec_low_high]
  have hF_norm : ∀ u : Fin r₀ → Circle, ‖F u‖ ≤ M := fun u ↦ by
    change ‖(∏ i : Fin r₀, (u i : ℂ) ^ (-α₀ i)) *
      evalTorusPoly J_vec c (fun j ↦ (spliceCircle r₀ R u v j : ℂ))‖ ≤ M
    rw [norm_mul, norm_prod]
    have h1 : (∏ i : Fin r₀, ‖(u i : ℂ) ^ (-α₀ i)‖) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [norm_zpow, Circle.norm_coe, one_zpow]
    rw [h1, one_mul]
    exact htorus (spliceCircle r₀ R u v)
  have hF_cont : Continuous F := by
    have h : F = fun u ↦ ∑ α ∈ J_vec,
        (c α * ∏ k : Fin (R - r₀), (v k : ℂ) ^ (highExpProj hr α k)) *
          ∏ i : Fin r₀, (u i : ℂ) ^ (lowExpProj hr α i - α₀ i) := funext hF_eq
    rw [h]
    exact continuous_finsetSum J_vec fun α _ ↦
      continuous_const.mul (continuous_pi_zpow _)
  rw [← hint_eq]
  calc ‖∫ u : Fin r₀ → Circle, F u ∂TauCeti.haarProb (Fin r₀ → Circle)‖
      ≤ ∫ u : Fin r₀ → Circle, ‖F u‖ ∂TauCeti.haarProb (Fin r₀ → Circle) :=
        norm_integral_le_integral_norm F
    _ ≤ ∫ _u : Fin r₀ → Circle, M ∂TauCeti.haarProb (Fin r₀ → Circle) :=
        integral_mono (integrable_of_cont_haarProb hF_cont.norm) (integrable_const M) hF_norm
    _ = M := by simp

/-- Homogeneous degree-`k` extraction on `Fin n → Circle` via univariate `Circle` integration. -/
theorem homogeneous_proj_bound {m n k : ℕ} (hk : k ≤ m) (c : (Fin n → ℤ) → ℂ)
    {M : ℝ}
    (hM : ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ (z j : ℂ))‖ ≤ M) :
    ∀ z : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (z j : ℂ))‖ ≤ M := by
  intro z
  have hball_part : torusAnalyticL1Ball m n =
      (Finset.range (m + 1)).biUnion fun r ↦ torusAnalyticL1Sphere r n := by
    ext α
    simp only [mem_torusAnalyticL1Ball_iff_natAbs, Finset.mem_biUnion, Finset.mem_range,
      mem_torusAnalyticL1Sphere_iff_natAbs]
    exact ⟨fun ⟨hp, hs⟩ ↦ ⟨_, Nat.lt_succ_of_le hs, hp, rfl⟩,
      fun ⟨_, hr, hp, hs⟩ ↦ ⟨hp, hs.trans_le (Nat.lt_succ_iff.mp hr)⟩⟩
  have hdisj : ∀ r₁ ∈ Finset.range (m + 1), ∀ r₂ ∈ Finset.range (m + 1), r₁ ≠ r₂ →
      Disjoint (torusAnalyticL1Sphere r₁ n) (torusAnalyticL1Sphere r₂ n) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((mem_torusAnalyticL1Sphere_iff_natAbs.mp h₁).2.symm.trans
        (mem_torusAnalyticL1Sphere_iff_natAbs.mp h₂).2)
  have hexp : ∀ w : Circle,
      evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ ((w * z j : Circle) : ℂ)) =
        ∑ r ∈ Finset.range (m + 1), (w : ℂ) ^ r *
          evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) := fun w ↦ by
    have hmul_coe : (fun j : Fin n ↦ ((w * z j : Circle) : ℂ)) = fun j ↦ (w : ℂ) * (z j : ℂ) :=
      funext fun j ↦ Circle.coe_mul w (z j)
    rw [hmul_coe, evalTorusPoly_def, hball_part, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [evalTorusPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hsum_tonat : ∑ j : Fin n, (α j).toNat = r := by
      have hαS := mem_torusAnalyticL1Sphere.mp hα
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum, ← hαS.2]
      exact Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hαS.1 j)
    have hprod : ∏ j : Fin n, ((w : ℂ) * (z j : ℂ)) ^ (α j).toNat =
        (w : ℂ) ^ r * ∏ j : Fin n, (z j : ℂ) ^ (α j).toNat := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_tonat]
    rw [hprod]; ring
  let G : Circle → ℂ := fun w ↦ (w : ℂ) ^ (-(k : ℤ)) *
    evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ ((w * z j : Circle) : ℂ))
  have hG_eq : ∀ w : Circle, G w = ∑ r ∈ Finset.range (m + 1),
      evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
        (w : ℂ) ^ ((r : ℤ) - (k : ℤ)) := fun w ↦ by
    change (w : ℂ) ^ (-(k : ℤ)) *
      evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ ((w * z j : Circle) : ℂ)) = _
    rw [hexp w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← zpow_natCast (w : ℂ) r]
    have hmul : (w : ℂ) ^ (-(k : ℤ)) * (w : ℂ) ^ (r : ℤ) = (w : ℂ) ^ ((r : ℤ) - (k : ℤ)) := by
      rw [← zpow_add₀ (Circle.coe_ne_zero w), add_comm, sub_eq_add_neg]
    calc (w : ℂ) ^ (-(k : ℤ)) * ((w : ℂ) ^ (r : ℤ) *
            evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)))
        = evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
            ((w : ℂ) ^ (-(k : ℤ)) * (w : ℂ) ^ (r : ℤ)) := by ring
      _ = _ := by rw [hmul]
  have hint_id : ∫ w : Circle, G w ∂TauCeti.haarProb Circle =
      evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (z j : ℂ)) := by
    have hrew : (∫ w : Circle, G w ∂TauCeti.haarProb Circle) =
        ∫ w : Circle, (∑ r ∈ Finset.range (m + 1),
          evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
            (w : ℂ) ^ ((r : ℤ) - (k : ℤ))) ∂TauCeti.haarProb Circle :=
      integral_congr_ae (Filter.Eventually.of_forall hG_eq)
    rw [hrew, integral_finsetSum (f := fun r (w : Circle) ↦
      evalTorusPoly (torusAnalyticL1Sphere r n) c (fun j ↦ (z j : ℂ)) *
        (w : ℂ) ^ ((r : ℤ) - (k : ℤ))) (Finset.range (m + 1)) fun r _ ↦
      integrable_of_cont_haarProb
        (continuous_const.mul (continuous_coe_zpow_circle ((r : ℤ) - (k : ℤ))))]
    simp_rw [integral_const_mul, Circle.integral_zpow_haarProb,
      show ∀ r : ℕ, ((r : ℤ) - (k : ℤ) = 0 ↔ r = k) from fun r ↦ by omega]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_of_le hk, ↓reduceIte]
  have hG_cont : Continuous G := by
    rw [show G = _ from funext hG_eq]
    exact continuous_finsetSum _ fun r _ ↦
      continuous_const.mul (continuous_coe_zpow_circle _)
  have hG_norm : ∀ w : Circle, ‖G w‖ ≤ M := fun w ↦ by
    change ‖(w : ℂ) ^ (-(k : ℤ)) *
      evalTorusPoly (torusAnalyticL1Ball m n) c (fun j ↦ ((w * z j : Circle) : ℂ))‖ ≤ M
    rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, one_mul]
    exact hM (fun j ↦ w * z j)
  rw [← hint_id]
  calc ‖∫ w : Circle, G w ∂TauCeti.haarProb Circle‖
      ≤ ∫ w : Circle, ‖G w‖ ∂TauCeti.haarProb Circle := norm_integral_le_integral_norm G
    _ ≤ ∫ _w : Circle, M ∂TauCeti.haarProb Circle :=
        integral_mono (integrable_of_cont_haarProb hG_cont.norm) (integrable_const M) hG_norm
    _ = M := by simp

/-! ### 3. Rough-Shell Injection and Sphere `ℓ₁` Bounds -/

private def evalHighPrimeProd (r₀ R : ℕ) (β : Fin (R - r₀) → ℤ) : ℕ :=
  ∏ j : Fin (R - r₀), nthPrime (r₀ + j.val) ^ (β j).natAbs

private lemma evalHighPrimeProd_ne_zero (r₀ R : ℕ) (β : Fin (R - r₀) → ℤ) :
    evalHighPrimeProd r₀ R β ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (prime_nthPrime _).ne_zero

private lemma factorization_evalHighPrimeProd (r₀ R : ℕ) (β : Fin (R - r₀) → ℤ)
    (j : Fin (R - r₀)) :
    (evalHighPrimeProd r₀ R β).factorization (nthPrime (r₀ + j.val)) = (β j).natAbs := by
  dsimp [evalHighPrimeProd]
  rw [Nat.factorization_prod (fun i _ ↦ pow_ne_zero _ (prime_nthPrime _).ne_zero),
    sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [(prime_nthPrime (r₀ + j.val)).factorization]
  · intro i _ hne
    have hp_ne : nthPrime (r₀ + i.val) ≠ nthPrime (r₀ + j.val) :=
      nthPrime_strictMono.injective.ne (by intro h; apply hne; ext; omega)
    simp [(prime_nthPrime (r₀ + i.val)).factorization, hp_ne]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

private lemma evalHighPrimeProd_injOn {r₀ R k : ℕ} :
    Set.InjOn (evalHighPrimeProd r₀ R)
      (torusAnalyticL1Sphere k (R - r₀) : Set (Fin (R - r₀) → ℤ)) := by
  intro β₁ hβ₁ β₂ hβ₂ heq
  have hnn₁ := (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ₁).1
  have hnn₂ := (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ₂).1
  ext j
  have hfac : (β₁ j).natAbs = (β₂ j).natAbs := by
    rw [← factorization_evalHighPrimeProd r₀ R β₁ j, ← factorization_evalHighPrimeProd r₀ R β₂ j,
      heq]
  rw [← Int.natAbs_of_nonneg (hnn₁ j), ← Int.natAbs_of_nonneg (hnn₂ j), hfac]

private lemma cardFactors_evalHighPrimeProd (r₀ R : ℕ) (β : Fin (R - r₀) → ℤ) :
    ArithmeticFunction.cardFactors (evalHighPrimeProd r₀ R β) =
      ∑ j : Fin (R - r₀), (β j).natAbs := by
  dsimp [evalHighPrimeProd]
  induction (Finset.univ : Finset (Fin (R - r₀))) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ArithmeticFunction.cardFactors_mul (pow_ne_zero _ (prime_nthPrime _).ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (prime_nthPrime _).ne_zero),
      ArithmeticFunction.cardFactors_pow,
      ArithmeticFunction.cardFactors_apply_prime (prime_nthPrime _), mul_one, ih]

private lemma primeFactors_evalHighPrimeProd_gt {N₀ r₀ R : ℕ}
    (hr₀ : r₀ = Nat.primeCounting N₀) (β : Fin (R - r₀) → ℤ) :
    ∀ p ∈ (evalHighPrimeProd r₀ R β).primeFactors, N₀ < p := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ j : Fin (R - r₀), nthPrime (r₀ + j.val) ^ (β j).natAbs :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨j, _, hj_dvd⟩ := Prime.exists_mem_finset_dvd hp_prime.prime hp_dvd
  have hp_eq : p = nthPrime (r₀ + j.val) :=
    (Nat.prime_dvd_prime_iff_eq hp_prime (prime_nthPrime _)).mp (hp_prime.dvd_of_dvd_pow hj_dvd)
  rw [hp_eq]
  by_contra hle
  have hlt : r₀ + j.val < Nat.primeCounting N₀ :=
      nthPrime_le_iff_lt_primeCounting.mp (not_lt.mp hle)
  omega

private lemma evalHighPrimeProd_dvd_of_highExpProj {r₀ R n : ℕ} (hr : r₀ ≤ R) (hn0 : n ≠ 0)
    {β : Fin (R - r₀) → ℤ} (hβ_nn : ∀ j, 0 ≤ β j)
    (hβ_eq : highExpProj hr (truncExpVec R n) = β) :
    evalHighPrimeProd r₀ R β ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (evalHighPrimeProd_ne_zero r₀ R β) hn0]
  intro p
  by_cases hp : p ∈ (evalHighPrimeProd r₀ R β).primeFactors
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ ∏ j : Fin (R - r₀), nthPrime (r₀ + j.val) ^ (β j).natAbs :=
      Nat.dvd_of_mem_primeFactors hp
    obtain ⟨j, _, hj_dvd⟩ := Prime.exists_mem_finset_dvd hp_prime.prime hp_dvd
    have hp_eq : p = nthPrime (r₀ + j.val) :=
      (Nat.prime_dvd_prime_iff_eq hp_prime (prime_nthPrime _)).mp (hp_prime.dvd_of_dvd_pow hj_dvd)
    rw [hp_eq, factorization_evalHighPrimeProd]
    have hj : truncExpVec R n ⟨r₀ + j.val, by omega⟩ = β j := congrFun hβ_eq j
    rw [truncExpVec_apply, primeExpFinsupp_apply] at hj
    have heq : (β j).natAbs = n.factorization (nthPrime (r₀ + j.val)) :=
      Int.ofNat.inj ((Int.natAbs_of_nonneg (hβ_nn j)).trans hj.symm)
    omega
  · have hz : (evalHighPrimeProd r₀ R β).factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
    rw [hz]; exact Nat.zero_le _

/-- Injection of the $k$-homogeneous slice support `S_slice_k` into `roughOmegaShell N₀ N k`. -/
theorem card_slice_sphere_le_roughOmegaShell {N₀ N r₀ R k : ℕ}
    (hr₀ : r₀ = Nat.primeCounting N₀) (hr : r₀ ≤ R)
    (α₀ : Fin r₀ → ℤ) :
    let J_vec := (Finset.Icc 1 N).image (truncExpVec R)
    let S_slice_k := (torusAnalyticL1Sphere k (R - r₀)).filter
      fun β ↦ spliceExpVec r₀ R α₀ β ∈ J_vec
    S_slice_k.card ≤ (roughOmegaShell N₀ N k).card := by
  intro J_vec S_slice_k
  have hmaps : ∀ β ∈ S_slice_k, evalHighPrimeProd r₀ R β ∈ roughOmegaShell N₀ N k := by
    intro β hβ
    obtain ⟨hβ_sph, hβ_in⟩ := Finset.mem_filter.mp hβ
    obtain ⟨n, hn, hn_eq⟩ := Finset.mem_image.mp hβ_in
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hhigh : highExpProj hr (truncExpVec R n) = β := by
      rw [hn_eq, highExpProj_splice]
    have hdvd := evalHighPrimeProd_dvd_of_highExpProj hr (by omega)
      (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ_sph).1 hhigh
    have hb1 : 1 ≤ evalHighPrimeProd r₀ R β :=
      Nat.one_le_iff_ne_zero.mpr (evalHighPrimeProd_ne_zero r₀ R β)
    have hbN : evalHighPrimeProd r₀ R β ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hnN
    refine mem_roughOmegaShell.mpr ⟨hb1, hbN, primeFactors_evalHighPrimeProd_gt hr₀ β, ?_⟩
    rw [cardFactors_evalHighPrimeProd, (mem_torusAnalyticL1Sphere_iff_natAbs.mp hβ_sph).2]
  have hinj : Set.InjOn (evalHighPrimeProd r₀ R) (S_slice_k : Set (Fin (R - r₀) → ℤ)) :=
    evalHighPrimeProd_injOn.mono fun _ h ↦ (Finset.mem_filter.mp h).1
  calc S_slice_k.card
      = (S_slice_k.image (evalHighPrimeProd r₀ R)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (roughOmegaShell N₀ N k).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)

private lemma rpow_one_sub_inv_bhExponent {k : ℕ} (hk : 1 ≤ k) :
    (TauCeti.bhExponent k - 1) / TauCeti.bhExponent k = ((k : ℝ) - 1) / (2 * (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [TauCeti.bhExponent_def]
  field_simp [hk0, hk1]
  ring

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
      Nat.cast_one]
    have hdiff : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
      have h1 : ∀ i ∈ s, (f a - f i) ^ 2 = f a ^ 2 - 2 * f a * f i + f i ^ 2 :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    nlinarith [ih, hdiff, hexp]

/-- Hypercontractive Hölder + Bohnenblust–Hille $\ell_1$ bound on a subset `T` of the
`k`-sphere. -/
theorem sum_norm_sphere_le_card_rpow_mul_bh {n k : ℕ} (hk1 : 1 ≤ k)
    {T : Finset (Fin n → ℤ)} (hT : T ⊆ torusAnalyticL1Sphere k n)
    (c : (Fin n → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ v : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (v j : ℂ))‖ ≤ M) :
    ∑ β ∈ T, ‖c β‖ ≤ (T.card : ℝ) ^ (((k : ℝ) - 1) / (2 * (k : ℝ))) * ((16 : ℝ) ^ k * M) := by
  set pk : ℝ := TauCeti.bhExponent k
  have hpk_pos : 0 < pk := TauCeti.bhExponent_pos hk1
  have hholder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := T) (f := fun β ↦ ‖c β‖) (TauCeti.one_le_bhExponent hk1) (fun _ _ ↦ norm_nonneg _)
  have hsum_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    norm_nonneg _) pk) hholder (one_div_nonneg.2 hpk_pos.le)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _), mul_one_div_cancel
    hpk_pos.ne', Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div,
    rpow_one_sub_inv_bhExponent hk1] at hsum_rpow
  have hsum_T_le : ∑ β ∈ T, ‖c β‖ ^ pk ≤ ∑ β ∈ torusAnalyticL1Sphere k n, ‖c β‖ ^ pk :=
    Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hbh := (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    hsum_T_le (one_div_nonneg.2 hpk_pos.le)).trans
    (homogeneous_polytorus_bohnenblust_hille hk1 c hM htorus)
  exact hsum_rpow.trans (mul_le_mul_of_nonneg_left hbh (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Parseval + Cauchy–Schwarz $\ell_1$ bound on a subset `T` of the `k`-sphere. -/
theorem sum_norm_sphere_le_sqrt_card_mul_norm {n k : ℕ}
    {T : Finset (Fin n → ℤ)} (hT : T ⊆ torusAnalyticL1Sphere k n)
    (c : (Fin n → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ v : Fin n → Circle,
      ‖evalTorusPoly (torusAnalyticL1Sphere k n) c (fun j ↦ (v j : ℂ))‖ ≤ M) :
    ∑ β ∈ T, ‖c β‖ ≤ √(T.card : ℝ) * M := by
  have hparseval : ∑ β ∈ torusAnalyticL1Sphere k n, ‖c β‖ ^ 2 ≤ M ^ 2 := by
    rw [← Circle.integral_norm_sq_trigPoly_pi (torusAnalyticL1Sphere k n) c]
    have hint_le : ∀ v : Fin n → Circle,
        ‖∑ β ∈ torusAnalyticL1Sphere k n, c β * ∏ j : Fin n, (v j : ℂ) ^ (β j)‖ ^ 2 ≤ M ^ 2 := by
      intro v
      rw [← evalTorusPoly_circle _ (fun _ hβ ↦ (mem_torusAnalyticL1Sphere.mp hβ).1)]
      exact pow_le_pow_left₀ (norm_nonneg _) (htorus v) 2
    have hcont : Continuous (fun v : Fin n → Circle ↦
        ‖∑ β ∈ torusAnalyticL1Sphere k n, c β * ∏ j : Fin n, (v j : ℂ) ^ (β j)‖ ^ 2) :=
      ((continuous_finsetSum _ fun β _ ↦ continuous_const.mul (continuous_pi_zpow β)).norm).pow 2
    calc ∫ v : Fin n → Circle,
            ‖∑ β ∈ torusAnalyticL1Sphere k n, c β * ∏ j : Fin n, (v j : ℂ) ^ (β j)‖ ^ 2
            ∂TauCeti.haarProb (Fin n → Circle)
        ≤ ∫ _v : Fin n → Circle, M ^ 2 ∂TauCeti.haarProb (Fin n → Circle) :=
          integral_mono (integrable_of_cont_haarProb hcont) (integrable_const _) hint_le
      _ = M ^ 2 := by simp
  have hsum_sq_T : ∑ β ∈ T, ‖c β‖ ^ 2 ≤ M ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ ↦ sq_nonneg _).trans hparseval
  have hcs := finset_sq_sum_le_card_mul_sum_sq T (fun β ↦ ‖c β‖)
  have hsq_le : (∑ β ∈ T, ‖c β‖) ^ 2 ≤ (√(T.card : ℝ) * M) ^ 2 := by
    calc (∑ β ∈ T, ‖c β‖) ^ 2
        ≤ (T.card : ℝ) * ∑ β ∈ T, ‖c β‖ ^ 2 := hcs
      _ ≤ (T.card : ℝ) * M ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_sq_T (Nat.cast_nonneg _)
      _ = (√(T.card : ℝ) * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) hM)

end SteinhausMultiplicative

end

end
