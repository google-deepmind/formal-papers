module

public import PaperLib.Combinatorics.Additive.BohrConvolution
public import PaperLib.Combinatorics.Additive.BourgainRegularBohr

import PaperLib.Combinatorics.Additive.AlmostPeriodicity.BohrSubgroupLift
import PaperLib.Combinatorics.Additive.AlmostPeriodicity.CrootSisaskShift
import PaperLib.Combinatorics.Additive.AlmostPeriodicity.FourierApprox
import PaperLib.Combinatorics.Additive.AlmostPeriodicity.SpectralChang
import PaperLib.Combinatorics.Additive.BohrDilationBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Almost Periodicity in Finite-Field Vector Spaces and Bohr Sets

This module proves the $L^1$/$L^\infty$ almost-periodicity theorems of Schoen and Sisask (2016)
and Bloom and Sisask (2023) on finite-dimensional vector spaces over finite fields and on regular
Bohr sets in finite additive abelian groups, together with their two-sided difference-convolution
corollaries and base-case and hypothesis-sharpness witnesses, unconditionally under standard Lean
axioms:

1. **Finite-field almost periodicity** (Schoen–Sisask 2016, Theorem 3.2,
   `AddChar.finiteFieldAlmostPeriodicity_pillar`): for every $\varepsilon \in (0, 1)$, there exists
   $C_\varepsilon \ge 1$ such that for any subsets $M_1, M_2, S$ of a finite-dimensional vector
   space $E$ over a finite field $F$ with $|M_1| / |E| \ge 2^{-d}$ and $|M_2| / |E| \ge 2^{-d}$,
   there exists a subspace $V \le E$ of codimension
   $\dim_F(E / V) \le \lceil C_\varepsilon (d + 1)^4 \rceil$ such that
   $|\langle \mu_V * \mu_{M_1} * \mu_{M_2}, 1_S \rangle -
     \langle \mu_{M_1} * \mu_{M_2}, 1_S \rangle| \le \varepsilon$.
2. **Bohr-set almost periodicity** (Schoen–Sisask 2016, Theorem 5.4; Bloom–Sisask 2023,
   Theorem 17, `AddChar.bohrAlmostPeriodicity_pillar`): for every $\varepsilon > 0$, there exists
   $C_\varepsilon \ge 1$ such that for regular Bohr specifications $B' \le B$ on a finite additive
   abelian group $G$ with $\phi_B \le 2$, subsets $M_1 \subseteq \mathrm{Bohr}(B)$ and
   $M_2 \subseteq \mathrm{Bohr}(B')$ of relative densities $\ge 2^{-d_1}$ and $\ge 2^{-d_2}$, and
   $S \subseteq G$ with $|S| \le 2 |\mathrm{Bohr}(B)|$, there exists a regular Bohr specification
   $B'' \le B'$ with $\mathrm{rk}(B'') \le \mathrm{rk}(B') + \lceil C_\varepsilon d_1^3 d_2 \rceil$,
   $|\mathrm{Bohr}(B'')| \ge
     \exp(-C_\varepsilon (d_1^3 d_2 + \mathrm{rk}(B'))(1 + d_1 + d_2 + \log \mathrm{rk}(B')))
       |\mathrm{Bohr}(B')|$,
   and $|\langle \mu_{B''} * \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle -
     \langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle| \le \varepsilon$.
3. **Two-sided corollaries** (`AddChar.exists_subspace_expectInner_expectConv_diffConv_ge` and
   `AddChar.exists_regular_subBohr_expectInner_expectConv_diffConv_ge`) and **base-case and
   sharpness witnesses** (`AddChar.finiteFieldAlmostPeriodicity_zero_subspace`,
   `AddChar.bohrAlmostPeriodicity_zero_width_bohr`,
   `AddChar.bohrAlmostPeriodicity_missing_add_one_sharpness`,
   `AddChar.bohrAlmostPeriodicity_per_frequency_sharpness`).

## Main results

* `AddChar.finiteFieldAlmostPeriodicity_pillar`
* `AddChar.bohrAlmostPeriodicity_pillar`
* `AddChar.exists_subspace_expectInner_expectConv_diffConv_ge`
* `AddChar.exists_regular_subBohr_expectInner_expectConv_diffConv_ge`
* `AddChar.finiteFieldAlmostPeriodicity_zero_subspace`
* `AddChar.bohrAlmostPeriodicity_zero_width_bohr`
* `AddChar.bohrAlmostPeriodicity_missing_add_one_sharpness`
* `AddChar.bohrAlmostPeriodicity_per_frequency_sharpness`

## References

* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, Forum Math. Sigma 4 (2016), e5, Theorems 3.2 and 5.4.
* T. F. Bloom and O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essential Number Theory 2 (2023), no. 1, 15–44, Theorem 17.
* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace AddChar

open PaperLib.AddChar

/-! ### Elementary Helpers for Almost Periodicity -/

private lemma diffConv_normalizedIndicator_eq_expectConv_neg {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (M₁ M₂ : Finset G) :
    diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) =
      expectConv (normalizedIndicator M₂) (normalizedIndicator (-M₁)) := by
  ext x
  simp only [diffConv_apply, expectConv_apply, normalizedIndicator_apply]
  have hcard : (#(-M₁) : ℝ) = (#M₁ : ℝ) := by simp
  have hind : ∀ y : G, indicatorFun (-M₁) (x - y) = indicatorFun M₁ (y - x) := fun y ↦ by
    have hiff : x - y ∈ -M₁ ↔ y - x ∈ M₁ := by
      rw [Finset.mem_neg]
      exact ⟨fun ⟨z, hz, heq⟩ ↦ by rwa [show y - x = z by rw [← neg_neg z, heq]; abel],
        fun hy ↦ ⟨y - x, hy, by abel⟩⟩
    by_cases hy : y - x ∈ M₁
    · rw [indicatorFun_eq_one_of_mem (hiff.mpr hy), indicatorFun_eq_one_of_mem hy]
    · rw [indicatorFun_eq_zero_of_notMem (mt hiff.mp hy), indicatorFun_eq_zero_of_notMem hy]
  simp_rw [hcard, hind]
  refine Fintype.expect_equiv (Equiv.addRight x) _ _ fun z ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]; rw [add_comm z x]; ring

private lemma one_sub_two_rpow_neg_le {x : ℝ} (hx : 0 ≤ x) : 1 - (2 : ℝ) ^ (-x) ≤ x := by
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hexp : (2 : ℝ) ^ (-x) = Real.exp (-x * Real.log 2) := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  have h1 := Real.add_one_le_exp (-x * Real.log 2)
  have h2 : x * Real.log 2 ≤ x := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2 hx
  linarith

private lemma expectInner_indicatorFun_mem_Icc {G : Type*} [Fintype G]
    {μ : G → ℝ} (hμ : IsProbDist μ) (S : Finset G) :
    0 ≤ expectInner μ (indicatorFun S) ∧ expectInner μ (indicatorFun S) ≤ 1 := by
  obtain ⟨hμ_nn, hμ_exp⟩ := (isProbDist_def μ).mp hμ
  refine ⟨expectInner_nonneg hμ_nn (indicatorFun_nonneg S), ?_⟩
  rw [expectInner_def]
  calc 𝔼 x : G, μ x * indicatorFun S x ≤ 𝔼 x : G, μ x * 1 :=
        Finset.expect_le_expect fun x _ ↦
          mul_le_mul_of_nonneg_left (indicatorFun_le_one S x) (hμ_nn x)
    _ = 1 := by simp [hμ_exp]

private lemma expectInner_indicatorFun_empty {G : Type*} [Fintype G]
    (f : G → ℝ) : expectInner f (indicatorFun (∅ : Finset G)) = 0 := by
  rw [expectInner_def]; simp

private lemma real_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp (by rw [← Real.exp_neg]; linarith)
  rw [show Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) by
    rw [← Real.exp_add]; norm_num]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma card_le_two_rpow_mul {a b d : ℝ} (hb : 0 < b) (h : (2 : ℝ) ^ (-d) ≤ a / b) :
    b ≤ (2 : ℝ) ^ d * a := by
  have hmul := (le_div_iff₀ hb).mp h
  calc
    b = (2 : ℝ) ^ d * ((2 : ℝ) ^ (-d) * b) := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ d * a := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma log_four_mul_div_le {a b E : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.exp (-E) * a ≤ b) :
    Real.log (4 * a / b) ≤ 2 + E := by
  have hratio : 4 * a / b ≤ 4 * Real.exp E := by
    rw [div_le_iff₀ hb]
    calc
      4 * a = 4 * Real.exp E * (Real.exp (-E) * a) := by
        rw [mul_assoc, ← mul_assoc (Real.exp E), ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul]
      _ ≤ 4 * Real.exp E * b := mul_le_mul_of_nonneg_left h (by positivity)
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; linarith
  calc
    Real.log (4 * a / b) ≤ Real.log (4 * Real.exp E) := Real.log_le_log (by positivity) hratio
    _ = Real.log 4 + E := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 2 + E := by linarith

private lemma sqrt_div_le_two_rpow {a b d : ℝ} (hb : 0 < b) (h : a ≤ (2 : ℝ) ^ d * b) :
    Real.sqrt (a / b) ≤ (2 : ℝ) ^ (d / 2) := by
  have hdiv : a / b ≤ (2 : ℝ) ^ d := (div_le_iff₀ hb).mpr h
  calc
    Real.sqrt (a / b) ≤ Real.sqrt ((2 : ℝ) ^ d) := Real.sqrt_le_sqrt hdiv
    _ = (2 : ℝ) ^ (d / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
      congr 1; ring

private lemma abs_expectInner_expectConv_sub_le_of_shift {G : Type*} [AddCommGroup G] [Fintype G]
    {ν h g : G → ℝ} (hν : IsProbDist ν) {X : Finset G} (hX : X.Nonempty) {k : ℕ} (hk : 1 ≤ k)
    {η θ ε : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ)
    (hlinf : expectLinfNorm
      (diffConv (iterExpectConv k (normalizedIndicator X)) (diffConv h g) - diffConv h g) ≤
        ε / 3)
    (hsmall : ∀ γ ∈ largeSpectrum X η,
      ‖fourierTransform (fun x ↦ (ν x : ℂ)) γ - 1‖ ≤ θ)
    (hfourier : (θ + 2 * η ^ k) *
      ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦ (h x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (g x : ℂ)) γ‖ ≤ ε / 3) :
    |expectInner (expectConv ν h) g - expectInner h g| ≤ ε := by
  have h12 := schoenSisask_linfty_shift_inner hν hlinf
  have h3 := (abs_expectInner_expectConv_iterExpectConv_sub_le hν hX hk hη hθ hsmall).trans
    hfourier
  let α : G → ℝ := iterExpectConv k (normalizedIndicator X)
  have hsplit :
      expectInner (expectConv ν h) g - expectInner h g =
        -(expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv ν h) g) +
        (expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv α h) g) +
        (expectInner (expectConv α h) g - expectInner h g) := by
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (-(expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv ν h) g) +
      (expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv α h) g))
    (expectInner (expectConv α h) g - expectInner h g)
  have htri2 := abs_add_le
    (-(expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv ν h) g))
    (expectInner (expectConv ν (expectConv α h)) g - expectInner (expectConv α h) g)
  rw [abs_neg] at htri2
  linarith [h12.1, h12.2, h3, htri1, htri2]

private lemma annihilate_closure_of_annihilate_finset {F : Type*} [Field F]
    {E : Type*} [AddCommGroup E] [Module F E]
    {Λ : Finset (AddChar E ℂ)} {V : Submodule F E}
    (hΛ : ∀ γ ∈ Λ, ∀ v ∈ V, γ v = 1) :
    ∀ γ ∈ AddSubgroup.closure (Λ : Set (AddChar E ℂ)), ∀ v ∈ V, γ v = 1 := by
  intro γ hγ
  refine AddSubgroup.closure_induction
    (p := fun ψ _ ↦ ∀ v ∈ V, ψ v = 1)
    (fun ψ hψ ↦ hΛ ψ hψ)
    (fun v _ ↦ AddChar.zero_apply v)
    (fun ψ₁ ψ₂ _ _ h₁ h₂ v hv ↦ by rw [AddChar.add_apply, h₁ v hv, h₂ v hv, mul_one])
    (fun ψ _ hψ v hv ↦ by
      have h0 : ((-ψ) + ψ) v = 1 := by rw [neg_add_cancel]; exact AddChar.zero_apply v
      rw [AddChar.add_apply, hψ v hv, mul_one] at h0
      exact h0)
    hγ

/-! ### Finite-Field and Bohr-Set Almost-Periodicity Theorems -/

/-- **Finite-field almost periodicity** (Schoen–Sisask 2016, *Forum Math. Sigma* 4, e5,
Theorem 3.2): for every $\varepsilon \in (0, 1)$, there exists a constant $C_\varepsilon \ge 1$
such that for every finite field $F$, every finite-dimensional $F$-vector space $E$, every real
$d \ge 0$, and any subsets $M_1, M_2, S \subseteq E$ with $|M_1| / |E| \ge 2^{-d}$ and
$|M_2| / |E| \ge 2^{-d}$, there exists a subspace $V \le E$ of codimension
$\dim_F(E / V) \le \lceil C_\varepsilon (d + 1)^4 \rceil$ satisfying
$|\langle \mu_V * \mu_{M_1} * \mu_{M_2}, 1_S \rangle -
  \langle \mu_{M_1} * \mu_{M_2}, 1_S \rangle| \le \varepsilon$. -/
theorem finiteFieldAlmostPeriodicity_pillar {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
      {d : ℝ}, 0 ≤ d →
      ∀ (M₁ M₂ S : Finset E),
      (2 : ℝ) ^ (-d) ≤ (#M₁ : ℝ) / Fintype.card E →
      (2 : ℝ) ^ (-d) ≤ (#M₂ : ℝ) / Fintype.card E →
      ∃ V : Submodule F E,
        Module.finrank F (E ⧸ V) ≤ ⌈C * (d + 1) ^ 4⌉₊ ∧
        |expectInner
            (expectConv (normalizedIndicator (Set.toFinite (V : Set E)).toFinset)
              (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
            (indicatorFun S) -
          expectInner (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂))
            (indicatorFun S)| ≤ ε := by
  classical
  let L : ℝ := Real.log (6 / ε) / Real.log 2 + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog6ε_pos : 0 < Real.log (6 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  let C : ℝ := 64 * (2 + 6400 * L ^ 2 * (3 / ε) ^ 2)
  have hC1 : 1 ≤ C := by
    have hnn : 0 ≤ 6400 * L ^ 2 * (3 / ε) ^ 2 := by positivity
    dsimp only [C]; linarith
  refine ⟨C, hC1, ?_⟩
  intro F _ _ E _ _ _ d hd M₁ M₂ S hM₁ hM₂
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · refine ⟨⊤, ?_, ?_⟩
    · let _ : Subsingleton (E ⧸ (⊤ : Submodule F E)) :=
        ⟨fun a b ↦ by
          induction a using Submodule.Quotient.induction_on with | _ x =>
          induction b using Submodule.Quotient.induction_on with | _ y =>
          exact (Submodule.Quotient.eq _).mpr Submodule.mem_top⟩
      rw [Module.finrank_zero_of_subsingleton]
      exact Nat.zero_le _
    · rw [expectInner_indicatorFun_empty, expectInner_indicatorFun_empty, sub_self, abs_zero]
      exact hε0.le
  · have h2nd_pos : (0 : ℝ) < (2 : ℝ) ^ (-d) := Real.rpow_pos_of_pos zero_lt_two (-d)
    have hM₁_div_pos : (0 : ℝ) < (#M₁ : ℝ) / Fintype.card E := lt_of_lt_of_le h2nd_pos hM₁
    have hM₂_div_pos : (0 : ℝ) < (#M₂ : ℝ) / Fintype.card E := lt_of_lt_of_le h2nd_pos hM₂
    have hE_pos : (0 : ℝ) < Fintype.card E := by
      by_contra hle; push Not at hle
      have h0 : (Fintype.card E : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, div_zero] at hM₁_div_pos; exact lt_irrefl 0 hM₁_div_pos
    have hM₁_pos : (0 : ℝ) < (#M₁ : ℝ) := (div_pos_iff_of_pos_right hE_pos).mp hM₁_div_pos
    have hM₂_pos : (0 : ℝ) < (#M₂ : ℝ) := (div_pos_iff_of_pos_right hE_pos).mp hM₂_div_pos
    have hM₁_ne : M₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hM₁_pos)
    have hM₂_ne : M₂.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hM₂_pos)
    have hU_ne : (Finset.univ : Finset E).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (Nat.cast_pos.mp hE_pos))
    let k : ℕ := ⌈(d + 1) + Real.log (6 / ε) / Real.log 2⌉₊
    have hk_arg_pos : 0 < (d + 1) + Real.log (6 / ε) / Real.log 2 := by positivity
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hk_arg_pos
    have hk_le : (k : ℝ) ≤ L * (d + 1) := by
      have hlt := Nat.ceil_lt_add_one hk_arg_pos.le
      have h1 : Real.log (6 / ε) / Real.log 2 + 1 ≤
          (Real.log (6 / ε) / Real.log 2 + 1) * (d + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      dsimp only [k, L] at hlt ⊢; linarith
    have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := Real.one_le_rpow one_le_two hd
    have hE_le_M₁ : (Fintype.card E : ℝ) ≤ (2 : ℝ) ^ d * (#M₁ : ℝ) :=
      card_le_two_rpow_mul hE_pos hM₁
    have hdoub : (#(M₁ + (Finset.univ : Finset E)) : ℝ) ≤ (2 : ℝ) ^ d * (#M₁ : ℝ) := by
      have hsub : #(M₁ + (Finset.univ : Finset E)) ≤ Fintype.card E := by
        simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ _)
      exact (Nat.cast_le.mpr hsub).trans hE_le_M₁
    obtain ⟨T, t₀, _, ht₀, hT_card, hT_linf⟩ := schoenSisask_linfty_shift_exp
      hM₂_ne.neg hM₁_ne hU_ne hS_ne h2d_ge1 hdoub (by positivity : 0 < ε / 3) hk1
    let X : Finset E := T.image fun b ↦ b - t₀
    have hX_ne : X.Nonempty := ⟨t₀ - t₀, Finset.mem_image_of_mem _ ht₀⟩
    have hX_card : #X = #T := Finset.card_image_of_injective T sub_left_injective
    have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX_ne.card_pos
    have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    have hS_le_E : (#S : ℝ) ≤ Fintype.card E := by exact_mod_cast Finset.card_le_univ S
    have hη_ge : (2 : ℝ) ^ (-d) ≤ min ((#(-M₂) : ℝ) / (#S : ℝ)) 1 := by
      refine le_min ?_ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
      rw [Finset.card_neg]
      exact hM₂.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hS_pos hS_le_E)
    have hη_pos : 0 < min ((#(-M₂) : ℝ) / (#S : ℝ)) 1 := lt_of_lt_of_le h2nd_pos hη_ge
    have hlog_η : Real.log (2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1) ≤ d + 1 := by
      have hdiv : 2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1 ≤ (2 : ℝ) ^ (d + 1) := by
        calc
          2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1
            ≤ 2 / (2 : ℝ) ^ (-d) := div_le_div_of_nonneg_left zero_le_two h2nd_pos hη_ge
          _ = (2 : ℝ) ^ (d + 1) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm,
              Real.rpow_add zero_lt_two, Real.rpow_one]
      calc
        Real.log (2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1)
          ≤ Real.log ((2 : ℝ) ^ (d + 1)) := Real.log_le_log (by positivity) hdiv
        _ = (d + 1) * Real.log 2 := Real.log_rpow zero_lt_two (d + 1)
        _ ≤ d + 1 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2_le (by linarith)
    have hlog_K : Real.log (2 * (2 : ℝ) ^ d) ≤ d + 1 := by
      have h2K : 2 * (2 : ℝ) ^ d = (2 : ℝ) ^ (d + 1) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
      rw [h2K, Real.log_rpow zero_lt_two (d + 1)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2_le (by linarith)
    have hlog_η_nn : 0 ≤ Real.log (2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1) :=
      Real.log_nonneg ((one_le_div hη_pos).mpr ((min_le_right _ _).trans one_le_two))
    have hlog_K_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ d) := Real.log_nonneg (by linarith)
    let Eexp : ℝ := 6400 * (k : ℝ) ^ 2 * (ε / 3)⁻¹ ^ 2 *
      Real.log (2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1) * Real.log (2 * (2 : ℝ) ^ d)
    have hEexp_le : Eexp ≤ 6400 * L ^ 2 * (3 / ε) ^ 2 * (d + 1) ^ 4 := by
      have hk_sq : (k : ℝ) ^ 2 ≤ L ^ 2 * (d + 1) ^ 2 := by
        calc (k : ℝ) ^ 2 ≤ (L * (d + 1)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
          _ = L ^ 2 * (d + 1) ^ 2 := mul_pow L (d + 1) 2
      have hε_inv : (ε / 3)⁻¹ ^ 2 = (3 / ε) ^ 2 := by rw [inv_div]
      calc
        Eexp = 6400 * (k : ℝ) ^ 2 * (3 / ε) ^ 2 *
            Real.log (2 / min ((#(-M₂) : ℝ) / (#S : ℝ)) 1) * Real.log (2 * (2 : ℝ) ^ d) := by
          dsimp only [Eexp]; rw [hε_inv]
        _ ≤ 6400 * (L ^ 2 * (d + 1) ^ 2) * (3 / ε) ^ 2 * (d + 1) * (d + 1) := by gcongr
        _ = 6400 * L ^ 2 * (3 / ε) ^ 2 * (d + 1) ^ 4 := by ring
    have hlogX : Real.log (4 * (Fintype.card E : ℝ) / (#X : ℝ)) ≤
        (2 + 6400 * L ^ 2 * (3 / ε) ^ 2) * (d + 1) ^ 4 := by
      have hT_card' : Real.exp (-Eexp) * (Fintype.card E : ℝ) ≤ (#X : ℝ) := by
        rw [hX_card]; simpa only [Finset.card_univ, Eexp, neg_mul] using hT_card
      have hstep := log_four_mul_div_le hE_pos hX_pos hT_card'
      have hd4 : (1 : ℝ) ≤ (d + 1) ^ 4 := one_le_pow₀ (by linarith)
      have hrw : (2 + 6400 * L ^ 2 * (3 / ε) ^ 2) * (d + 1) ^ 4 =
          2 * (d + 1) ^ 4 + 6400 * L ^ 2 * (3 / ε) ^ 2 * (d + 1) ^ 4 := by ring
      linarith [hstep, hd4, hEexp_le, hrw]
    obtain ⟨Λ, _, hΛ_card, hΛ_span⟩ :=
      exists_dissociated_span_largeSpectrum hX_ne (η := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨V, hV_codim, hV_ann⟩ := exists_subspace_annihilating_finset_addChar (F := F) Λ
    refine ⟨V, ?_, ?_⟩
    · refine hV_codim.trans (hΛ_card.trans (Nat.ceil_mono ?_))
      rw [show (16 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2 = 64 by norm_num]
      calc
        64 * Real.log (4 * (Fintype.card E : ℝ) / (#X : ℝ))
          ≤ 64 * ((2 + 6400 * L ^ 2 * (3 / ε) ^ 2) * (d + 1) ^ 4) := by gcongr
        _ = C * (d + 1) ^ 4 := by dsimp only [C]; ring
    · let Vfin : Finset E := (Set.toFinite (V : Set E)).toFinset
      have hν : IsProbDist (normalizedIndicator Vfin) :=
        isProbDist_normalizedIndicator ⟨0, (Set.Finite.mem_toFinset _).mpr V.zero_mem⟩
      have hconv_eq :
          diffConv (normalizedIndicator (-M₂)) (normalizedIndicator M₁) =
            expectConv (normalizedIndicator M₁) (normalizedIndicator M₂) := by
        rw [diffConv_normalizedIndicator_eq_expectConv_neg, neg_neg]
      rw [hconv_eq] at hT_linf
      have hsmall : ∀ γ ∈ largeSpectrum X (1 / 2),
          ‖fourierTransform (fun x ↦ (normalizedIndicator Vfin x : ℂ)) γ - 1‖ ≤ 0 := by
        intro γ hγ
        have hann : ∀ x ∈ V.toAddSubgroup, γ x = 1 :=
          annihilate_closure_of_annihilate_finset hV_ann γ (hΛ_span γ hγ)
        rw [fourierTransform_normalizedIndicator_addSubgroup_eq_one V.toAddSubgroup hann,
          sub_self, norm_zero]
      have hfourier : (0 + 2 * (1 / 2 : ℝ) ^ k) *
          ∑ γ : AddChar E ℂ,
            ‖fourierTransform (fun x ↦
                (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂) x : ℂ)) γ‖ *
              ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤ ε / 3 := by
        have hsum_le := sum_norm_fourierTransform_expectConv_mul_indicatorFun_le hM₁_ne hM₂_ne S
        have hsqrt_le : Real.sqrt ((#S : ℝ) / (#M₁ : ℝ)) ≤ (2 : ℝ) ^ (d / 2) :=
          sqrt_div_le_two_rpow hM₁_pos (hS_le_E.trans hE_le_M₁)
        have hk_ge : (d + 1) + Real.log (6 / ε) / Real.log 2 ≤ (k : ℝ) := Nat.le_ceil _
        have hpow_le : 2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (d / 2) ≤ ε / 3 := by
          have hhalf : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          have h2_target : (2 : ℝ) ^ (-(Real.log (6 / ε) / Real.log 2)) = ε / 6 := by
            rw [Real.rpow_def_of_pos zero_lt_two]
            have hmul : Real.log 2 * -(Real.log (6 / ε) / Real.log 2) = -Real.log (6 / ε) := by
              field_simp [hlog2_pos.ne']
            rw [hmul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
          calc
            2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (d / 2)
              = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) * (2 : ℝ) ^ (d / 2) := by
                rw [Real.rpow_one, hhalf]
            _ = (2 : ℝ) ^ (1 - (k : ℝ) + d / 2) := by
                rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, sub_eq_add_neg]
            _ ≤ (2 : ℝ) ^ (-(Real.log (6 / ε) / Real.log 2)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = ε / 6 := h2_target
            _ ≤ ε / 3 := by linarith
        calc
          (0 + 2 * (1 / 2 : ℝ) ^ k) *
              ∑ γ : AddChar E ℂ,
                ‖fourierTransform (fun x ↦
                    (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂) x : ℂ)) γ‖ *
                  ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖
            ≤ (2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ (d / 2) := by
              rw [zero_add]
              exact mul_le_mul_of_nonneg_left (hsum_le.trans hsqrt_le) (by positivity)
          _ ≤ ε / 3 := hpow_le
      exact abs_expectInner_expectConv_sub_le_of_shift hν hX_ne hk1 (by norm_num) le_rfl
        hT_linf hsmall hfourier

/-! ### Helper Lemmas for Bohr-Set Almost Periodicity -/

private lemma bohrAlmostPeriodicity_small_density {G : Type*} [AddCommGroup G] [Fintype G]
    {B B' : BohrSpec G} (hB : B.IsRegular) (hB' : B'.IsRegular) (hle : B' ≤ B)
    {d₁ d₂ ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hC : Real.log (3200 / ε) ≤ C)
    {M₁ M₂ : Finset G} (hM₁_ne : M₁.Nonempty) (hM₂_ne : M₂.Nonempty)
    (hM₁ : M₁ ⊆ B.toFinset) (hM₂ : M₂ ⊆ B'.toFinset)
    (hd₁M : (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#B.toFinset : ℝ))
    (hd₂M : (2 : ℝ) ^ (-d₂) ≤ (#M₂ : ℝ) / (#B'.toFinset : ℝ))
    (S : Finset G) (hsmall_d : d₂ ≤ ε / 8 ∨ d₁ ≤ ε / 8) :
    ∃ B'' : BohrSpec G, B''.IsRegular ∧ B'' ≤ B' ∧
      B''.rank ≤ B'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ ∧
      Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
        (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) * (#B'.toFinset : ℝ) ≤
        (#B''.toFinset : ℝ) ∧
      |expectInner
          (expectConv (normalizedIndicator B''.toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) -
        expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S)| ≤ ε := by
  let r' : ℕ := B'.rank
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr B'.rank_pos
  have hr'_ge1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast B'.rank_pos
  let c : ℝ := ε / (400 * (r' : ℝ))
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_lt1 : c < 1 := by
    dsimp only [c]
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨ρ, ⟨hρ_lo, hρ_hi⟩, hρ_reg, _⟩ :=
    PaperLib.AddChar.BohrSpec.exists_regular_dilate_posMultiBohr B' hc_pos
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (half_pos hc_pos) hρ_lo
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_hi hc_lt1
  let B'' : BohrSpec G := B'.dilate ρ
  have hB''_le : B'' ≤ B' := by
    simpa only [BohrSpec.dilate_one] using B'.dilate_le_dilate hρ_lt1.le
  have hB''_rk : B''.rank ≤ B'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ := by
    rw [BohrSpec.dilate_rank]
    exact Nat.le_add_right _ _
  have hB''_card :
      Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) *
        (1 + d₁ + d₂ + Real.log (r' : ℝ))) * (#B'.toFinset : ℝ) ≤ (#B''.toFinset : ℝ) := by
    have hdil := BohrSpec.card_dilate_ge B' hρ_pos hρ_lt1
    have hρ4 : ε / (3200 * (r' : ℝ)) ≤ ρ / 4 := by
      have : c / 2 / 4 = ε / (3200 * (r' : ℝ)) := by dsimp only [c]; ring
      linarith
    have hpow_ge : (ε / (3200 * (r' : ℝ))) ^ r' ≤ (ρ / 4) ^ r' :=
      pow_le_pow_left₀ (by positivity) hρ4 r'
    have hlog_eq : (ε / (3200 * (r' : ℝ))) ^ r' =
        Real.exp (-(r' : ℝ) * Real.log (3200 * (r' : ℝ) / ε)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
      congr 1
      rw [show ε / (3200 * (r' : ℝ)) = (3200 * (r' : ℝ) / ε)⁻¹ by rw [inv_div], Real.log_inv]
      ring
    have hC_ge1 : 1 ≤ C := by
      have hlog3200 : 1 ≤ Real.log (3200 / ε) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have h3200 : (4 : ℝ) < 3200 / ε := by rw [lt_div_iff₀ hε0]; linarith
        linarith [real_exp_one_le_four]
      linarith
    have hlog_r'_nn : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg hr'_ge1
    have hlog_bd : Real.log (3200 * (r' : ℝ) / ε) ≤
        C * (1 + d₁ + d₂ + Real.log (r' : ℝ)) := by
      rw [show 3200 * (r' : ℝ) / ε = (3200 / ε) * (r' : ℝ) by ring,
        Real.log_mul (by positivity) hr'_pos.ne']
      have h1 : Real.log (r' : ℝ) ≤ C * Real.log (r' : ℝ) :=
        le_mul_of_one_le_left hlog_r'_nn hC_ge1
      have h2 : 0 ≤ C * (d₁ + d₂) := by positivity
      linarith
    have hexp_le : Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) *
          (1 + d₁ + d₂ + Real.log (r' : ℝ))) ≤
        Real.exp (-(r' : ℝ) * Real.log (3200 * (r' : ℝ) / ε)) := by
      rw [Real.exp_le_exp]
      have hterm1 := mul_le_mul_of_nonneg_left hlog_bd hr'_pos.le
      have hterm2 := mul_le_mul_of_nonneg_right
        (show (r' : ℝ) ≤ d₁ ^ 3 * d₂ + (r' : ℝ) by linarith [mul_nonneg (pow_nonneg hd₁ 3) hd₂])
        (show 0 ≤ C * (1 + d₁ + d₂ + Real.log (r' : ℝ)) by positivity)
      linarith
    calc
      Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) *
          (1 + d₁ + d₂ + Real.log (r' : ℝ))) * (#B'.toFinset : ℝ)
        ≤ (ε / (3200 * (r' : ℝ))) ^ r' * (#B'.toFinset : ℝ) := by
          rw [hlog_eq]; exact mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
      _ ≤ (ρ / 4) ^ r' * (#B'.toFinset : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
      _ ≤ (#B''.toFinset : ℝ) := hdil
  have hν : IsProbDist (normalizedIndicator B''.toFinset) :=
    isProbDist_normalizedIndicator B''.toFinset_nonempty
  have hsupp_B' : ∀ y, normalizedIndicator B''.toFinset y ≠ 0 → y ∈ (B'.dilate ρ).toFinset := by
    intro y hy; by_contra hnot; exact hy (normalizedIndicator_eq_zero_of_notMem hnot)
  have h200 : 200 * ρ * (r' : ℝ) ≤ ε / 2 := by
    calc 200 * ρ * (r' : ℝ) ≤ 200 * c * (r' : ℝ) := by gcongr
      _ = ε / 2 := by dsimp only [c]; field_simp [hr'_pos.ne']; ring
  refine ⟨B'', hρ_reg, hB''_le, hB''_rk, hB''_card, ?_⟩
  rcases hsmall_d with hd₂_le | hd₁_le
  · have herr := PaperLib.AddChar.BohrSpec.abs_expectInner_expectConv_diffConv_sub_le_right
      hB' hM₁_ne hM₂_ne hM₂ S hρ_pos.le hν hsupp_B'
    linarith [one_sub_two_rpow_neg_le hd₂, hd₂M]
  · have hsub_B : B''.toFinset ⊆ (B.dilate ρ).toFinset :=
      BohrSpec.subBohr_toFinset_subset (BohrSpec.subBohr_dilate hle hρ_pos.le)
    have hB_rk : (B.rank : ℝ) ≤ (r' : ℝ) := by
      exact_mod_cast Finset.card_le_card (BohrSpec.le_def.mp hle).1
    have herr := PaperLib.AddChar.BohrSpec.abs_expectInner_expectConv_diffConv_sub_le_left
      hB hM₁_ne hM₂_ne hM₁ S hρ_pos.le hν (fun y hy ↦ hsub_B (hsupp_B' y hy))
    have h200B : 200 * ρ * (B.rank : ℝ) ≤ 200 * ρ * (r' : ℝ) := by gcongr
    linarith [one_sub_two_rpow_neg_le hd₁, hd₁M]

private lemma bohr_exp_card_trivial {G : Type*} [AddCommGroup G] [Fintype G]
    (B' : BohrSpec G) {C d₁ d₂ : ℝ} (hC : 0 ≤ C) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
      (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) * (#B'.toFinset : ℝ) ≤ (#B'.toFinset : ℝ) := by
  have hr'_ge1 : (1 : ℝ) ≤ (B'.rank : ℝ) := by exact_mod_cast B'.rank_pos
  have hlog_nn : 0 ≤ Real.log (B'.rank : ℝ) := Real.log_nonneg hr'_ge1
  have hexp_le : Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
      (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hpos : 0 ≤ C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
        (1 + d₁ + d₂ + Real.log (B'.rank : ℝ)) := by positivity
    linarith
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hexp_le

private lemma bohr_large_card_bound {d₁ d₂ ε Ck₀ Mlog C θ : ℝ} {r' k₀ : ℕ}
    {cardB' cardB₀ cardB'' : ℝ}
    (hε0 : 0 < ε) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hr' : 1 ≤ r') (hk₀ : 1 ≤ k₀)
    (hCk₀ : 1 ≤ Ck₀) (hMlog_eq : Mlog = Real.log (192000 * Ck₀ / ε) + 4) (hMlog4 : 4 ≤ Mlog)
    (hθ_eq : θ = (ε / 6) * (2 : ℝ) ^ (-((d₁ + 1) / 2))) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hk₀_le : (k₀ : ℝ) ≤ Ck₀ * (d₁ ^ 3 * d₂))
    (hC_ge : 4 * Ck₀ * Mlog + Real.log 800 + 1 ≤ C)
    (hcardB'_nn : 0 ≤ cardB')
    (hB₀_card : Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) * cardB' ≤ cardB₀)
    (hB''_card : Real.exp (-4 * (r' + k₀ : ℝ) *
        Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ))) * cardB₀ ≤ cardB'') :
    Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) * (1 + d₁ + d₂ + Real.log (r' : ℝ))) * cardB' ≤
      cardB'' := by
  have hr'_ge1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := by linarith
  have hk₀_ge1 : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀
  have hlog_r'_nn : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg hr'_ge1
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog_big : Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ)) ≤
      Mlog * (1 + d₁ + d₂ + Real.log (r' : ℝ)) := by
    have hinv_θ : (1 : ℝ) / θ = (6 / ε) * (2 : ℝ) ^ ((d₁ + 1) / 2) := by
      rw [hθ_eq, one_div, mul_inv, inv_div, ← Real.rpow_neg zero_le_two, neg_neg]
    have harg_le : 16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ) ≤
        (192000 * Ck₀ / ε) * (r' : ℝ) * (d₁ ^ 3 * d₂) * (2 : ℝ) ^ ((d₁ + 1) / 2) := by
      have hr1 : (r' + 1 : ℝ) ≤ 2 * (r' : ℝ) := by linarith
      calc
        16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ)
          = 16000 * (r' + 1 : ℝ) * (k₀ : ℝ) * ((1 : ℝ) / θ) := by ring
        _ ≤ 16000 * (2 * (r' : ℝ)) * (Ck₀ * (d₁ ^ 3 * d₂)) *
            ((6 / ε) * (2 : ℝ) ^ ((d₁ + 1) / 2)) := by rw [hinv_θ]; gcongr
        _ = (192000 * Ck₀ / ε) * (r' : ℝ) * (d₁ ^ 3 * d₂) * (2 : ℝ) ^ ((d₁ + 1) / 2) := by ring
    have hlog_d₁ : Real.log d₁ ≤ d₁ := by linarith [Real.log_le_sub_one_of_pos hd₁]
    have hlog_d₂ : Real.log d₂ ≤ d₂ := by linarith [Real.log_le_sub_one_of_pos hd₂]
    have hlog_pow : Real.log ((2 : ℝ) ^ ((d₁ + 1) / 2)) ≤ d₁ + 1 := by
      rw [Real.log_rpow zero_lt_two]
      have := mul_le_mul_of_nonneg_left hlog2_le (show 0 ≤ (d₁ + 1) / 2 by positivity)
      linarith
    have hstep1 : Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ)) ≤
        Real.log (192000 * Ck₀ / ε) + Real.log (r' : ℝ) + 4 * d₁ + d₂ + 1 := by
      calc
        Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ))
          ≤ Real.log ((192000 * Ck₀ / ε) * (r' : ℝ) * (d₁ ^ 3 * d₂) *
              (2 : ℝ) ^ ((d₁ + 1) / 2)) := Real.log_le_log (by positivity) harg_le
        _ = Real.log (192000 * Ck₀ / ε) + Real.log (r' : ℝ) +
            3 * Real.log d₁ + Real.log d₂ + Real.log ((2 : ℝ) ^ ((d₁ + 1) / 2)) := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast; ring
        _ ≤ Real.log (192000 * Ck₀ / ε) + Real.log (r' : ℝ) + 4 * d₁ + d₂ + 1 := by linarith
    have h1 : Real.log (192000 * Ck₀ / ε) + 1 ≤ Mlog * 1 := by rw [hMlog_eq]; linarith
    have h2 : 4 * d₁ ≤ Mlog * d₁ := mul_le_mul_of_nonneg_right hMlog4 hd₁.le
    have h3 : d₂ ≤ Mlog * d₂ := by
      have : 1 * d₂ ≤ Mlog * d₂ := mul_le_mul_of_nonneg_right (by linarith) hd₂.le
      linarith
    have h4 : Real.log (r' : ℝ) ≤ Mlog * Real.log (r' : ℝ) :=
      le_mul_of_one_le_left hlog_r'_nn (by linarith)
    linarith
  have hlog_800 : Real.log (800 * (r' : ℝ)) ≤
      (Real.log 800 + 1) * (1 + d₁ + d₂ + Real.log (r' : ℝ)) := by
    rw [Real.log_mul (by norm_num) hr'_pos.ne']
    have h800_nn : 0 ≤ Real.log 800 := Real.log_nonneg (by norm_num)
    have h1 : Real.log (r' : ℝ) ≤ (Real.log 800 + 1) * Real.log (r' : ℝ) :=
      le_mul_of_one_le_left hlog_r'_nn (by linarith)
    have h2 : 0 ≤ (Real.log 800 + 1) * (d₁ + d₂) := by positivity
    linarith
  have hlog_big_nn : 0 ≤ Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ)) := by
    apply Real.log_nonneg
    have h3 : (1 : ℝ) ≤ (k₀ : ℝ) / θ := (one_le_div hθ0).mpr (hθ1.trans hk₀_ge1)
    have h4 : (1 : ℝ) ≤ (r' + 1 : ℝ) * ((k₀ : ℝ) / θ) :=
      one_le_mul_of_one_le_of_one_le (by linarith) h3
    rw [mul_div_assoc]; linarith
  have hrk_sum : (r' : ℝ) + (k₀ : ℝ) ≤ Ck₀ * (d₁ ^ 3 * d₂ + (r' : ℝ)) := by
    have : (r' : ℝ) ≤ Ck₀ * (r' : ℝ) := le_mul_of_one_le_left hr'_pos.le hCk₀
    linarith
  have hexp_le :
      Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) * (1 + d₁ + d₂ + Real.log (r' : ℝ))) ≤
        Real.exp (-4 * (r' + k₀ : ℝ) * Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ))) *
          Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have ht1 : 4 * ((r' : ℝ) + (k₀ : ℝ)) * Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ)) ≤
        4 * (Ck₀ * (d₁ ^ 3 * d₂ + (r' : ℝ))) * (Mlog * (1 + d₁ + d₂ + Real.log (r' : ℝ))) := by
      gcongr
    have ht2 : (r' : ℝ) * Real.log (800 * (r' : ℝ)) ≤
        (d₁ ^ 3 * d₂ + (r' : ℝ)) * ((Real.log 800 + 1) * (1 + d₁ + d₂ + Real.log (r' : ℝ))) := by
      have h800_nn : 0 ≤ Real.log (800 * (r' : ℝ)) := Real.log_nonneg (by linarith)
      have h1 : (r' : ℝ) ≤ d₁ ^ 3 * d₂ + (r' : ℝ) := by
        linarith [show 0 ≤ d₁ ^ 3 * d₂ by positivity]
      gcongr
    have ht3 := mul_le_mul_of_nonneg_right hC_ge
      (show 0 ≤ (d₁ ^ 3 * d₂ + (r' : ℝ)) * (1 + d₁ + d₂ + Real.log (r' : ℝ)) by positivity)
    linarith
  calc
    Real.exp (-C * (d₁ ^ 3 * d₂ + (r' : ℝ)) * (1 + d₁ + d₂ + Real.log (r' : ℝ))) * cardB'
      ≤ Real.exp (-4 * (r' + k₀ : ℝ) * Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ))) *
          (Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) * cardB') := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp_le hcardB'_nn
    _ ≤ Real.exp (-4 * (r' + k₀ : ℝ) * Real.log (16000 * ((r' + 1 : ℝ) * (k₀ : ℝ) / θ))) *
          cardB₀ := mul_le_mul_of_nonneg_left hB₀_card (Real.exp_pos _).le
    _ ≤ cardB'' := hB''_card

private lemma bohr_large_fourier_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSpec G} {M₁ M₂ S : Finset G} (hM₁_ne : M₁.Nonempty) (hM₂_ne : M₂.Nonempty)
    {d₁ ε θ : ℝ} {k : ℕ} (hε0 : 0 < ε)
    (hB_le_M₁ : (#B.toFinset : ℝ) ≤ (2 : ℝ) ^ d₁ * (#M₁ : ℝ))
    (hS_cast : (#S : ℝ) ≤ 2 * (#B.toFinset : ℝ))
    (hθ_eq : θ = (ε / 6) * (2 : ℝ) ^ (-((d₁ + 1) / 2)))
    (hk_ge : (d₁ + 1) / 2 + Real.log (12 / ε) / Real.log 2 ≤ (k : ℝ)) :
    (θ + 2 * (1 / 2 : ℝ) ^ k) *
      ∑ γ : AddChar G ℂ,
        ‖fourierTransform (fun x ↦
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) x : ℂ)) γ‖ *
          ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖ ≤ ε / 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM₁_pos : (0 : ℝ) < (#M₁ : ℝ) := Nat.cast_pos.mpr hM₁_ne.card_pos
  have hsum_le := sum_norm_fourierTransform_diffConv_mul_indicatorFun_le hM₁_ne hM₂_ne S
  have hsqrt_le : Real.sqrt ((#S : ℝ) / (#M₁ : ℝ)) ≤ (2 : ℝ) ^ ((d₁ + 1) / 2) := by
    refine sqrt_div_le_two_rpow hM₁_pos ?_
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    calc
      (#S : ℝ) ≤ 2 * (#B.toFinset : ℝ) := hS_cast
      _ ≤ 2 * ((2 : ℝ) ^ d₁ * (#M₁ : ℝ)) := mul_le_mul_of_nonneg_left hB_le_M₁ zero_le_two
      _ = (2 : ℝ) ^ d₁ * 2 * (#M₁ : ℝ) := by ring
  have hθ_term : θ * (2 : ℝ) ^ ((d₁ + 1) / 2) = ε / 6 := by
    rw [hθ_eq, mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
  have hk_term : 2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ ((d₁ + 1) / 2) ≤ ε / 6 := by
    have hhalf : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    have h2_target : (2 : ℝ) ^ (-(Real.log (12 / ε) / Real.log 2)) = ε / 12 := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      have hmul : Real.log 2 * -(Real.log (12 / ε) / Real.log 2) = -Real.log (12 / ε) := by
        field_simp [hlog2_pos.ne']
      rw [hmul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc
      2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ ((d₁ + 1) / 2)
        = 2 * ((2 : ℝ) ^ ((d₁ + 1) / 2) * (2 : ℝ) ^ (-(k : ℝ))) := by rw [hhalf]; ring
      _ = 2 * (2 : ℝ) ^ ((d₁ + 1) / 2 - (k : ℝ)) := by
        rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
      _ ≤ 2 * (2 : ℝ) ^ (-(Real.log (12 / ε) / Real.log 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
          zero_le_two
      _ = ε / 6 := by rw [h2_target]; ring
  have hθ_nn : 0 ≤ θ := by rw [hθ_eq]; positivity
  calc
    (θ + 2 * (1 / 2 : ℝ) ^ k) *
        ∑ γ : AddChar G ℂ,
          ‖fourierTransform (fun x ↦
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂) x : ℂ)) γ‖ *
            ‖fourierTransform (fun x ↦ (indicatorFun S x : ℂ)) γ‖
      ≤ (θ + 2 * (1 / 2 : ℝ) ^ k) * (2 : ℝ) ^ ((d₁ + 1) / 2) :=
        mul_le_mul_of_nonneg_left (hsum_le.trans hsqrt_le) (by positivity)
    _ = θ * (2 : ℝ) ^ ((d₁ + 1) / 2) + 2 * (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ ((d₁ + 1) / 2) := by ring
    _ ≤ ε / 3 := by linarith

private lemma bohrAlmostPeriodicity_large_density {G : Type*} [AddCommGroup G] [Fintype G]
    {B B' : BohrSpec G} (hB' : B'.IsRegular)
    {d₁ d₂ ε Kε Aε Ck₀ Mlog C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hd₁_gt : ε / 8 < d₁) (hd₂_gt : ε / 8 < d₂)
    (hKε_eq : Kε = 1 / 2 + (3 / 2 + Real.log (12 / ε) / Real.log 2) * (8 / ε))
    (hAε_eq : Aε = 6400 * Kε ^ 2 * (3 / ε) ^ 2 * (1 + 16 / ε) ^ 2)
    (hCk₀_eq : Ck₀ = 130 * (8 / ε) ^ 4 + 64 * Aε)
    (hMlog_eq : Mlog = Real.log (192000 * Ck₀ / ε) + 4)
    (hC_ge_Ck₀ : Ck₀ ≤ C) (hC_ge_main : 4 * Ck₀ * Mlog + Real.log 800 + 1 ≤ C)
    {M₁ M₂ : Finset G} (hM₁_ne : M₁.Nonempty) (hM₂_ne : M₂.Nonempty)
    (hM₂ : M₂ ⊆ B'.toFinset)
    (hd₁M : (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#B.toFinset : ℝ))
    (hd₂M : (2 : ℝ) ^ (-d₂) ≤ (#M₂ : ℝ) / (#B'.toFinset : ℝ))
    (S : Finset G) (hS_ne : S.Nonempty) (hS : #S ≤ 2 * #B.toFinset) :
    ∃ B'' : BohrSpec G, B''.IsRegular ∧ B'' ≤ B' ∧
      B''.rank ≤ B'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ ∧
      Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
        (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) * (#B'.toFinset : ℝ) ≤
        (#B''.toFinset : ℝ) ∧
      |expectInner
          (expectConv (normalizedIndicator B''.toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) -
        expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun S)| ≤ ε := by
  classical
  have hd₁_pos : 0 < d₁ := lt_trans (by positivity) hd₁_gt
  have hd₂_pos : 0 < d₂ := lt_trans (by positivity) hd₂_gt
  have h1_lt_d₁ : 1 < (8 / ε) * d₁ := by
    calc (1 : ℝ) = (8 / ε) * (ε / 8) := by field_simp [hε0.ne']
      _ < (8 / ε) * d₁ := mul_lt_mul_of_pos_left hd₁_gt (by positivity)
  have h1_lt_d₂ : 1 < (8 / ε) * d₂ := by
    calc (1 : ℝ) = (8 / ε) * (ε / 8) := by field_simp [hε0.ne']
      _ < (8 / ε) * d₂ := mul_lt_mul_of_pos_left hd₂_gt (by positivity)
  have h1_lt_d13d2 : 1 < (8 / ε) ^ 4 * (d₁ ^ 3 * d₂) := by
    have h3 : (1 : ℝ) < ((8 / ε) * d₁) ^ 3 := one_lt_pow₀ h1_lt_d₁ (by norm_num)
    have h4 : (1 : ℝ) < ((8 / ε) * d₁) ^ 3 * ((8 / ε) * d₂) :=
      one_lt_mul_of_lt_of_le h3 h1_lt_d₂.le
    calc (1 : ℝ) < ((8 / ε) * d₁) ^ 3 * ((8 / ε) * d₂) := h4
      _ = (8 / ε) ^ 4 * (d₁ ^ 3 * d₂) := by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hlog12ε_pos : 0 < Real.log (12 / ε) := Real.log_pos (by rw [one_lt_div hε0]; linarith)
  have hKε_pos : 0 < Kε := by rw [hKε_eq]; positivity
  have hAε_pos : 0 < Aε := by rw [hAε_eq]; positivity
  have hCk₀_ge1 : 1 ≤ Ck₀ := by
    have h8ε4 : 1 ≤ (8 / ε) ^ 4 := one_le_pow₀ ((one_le_div hε0).mpr (by linarith))
    rw [hCk₀_eq]; linarith
  have hMlog_ge4 : 4 ≤ Mlog := by
    have hlp : 0 < Real.log (192000 * Ck₀ / ε) :=
      Real.log_pos ((one_lt_div hε0).mpr (by linarith))
    rw [hMlog_eq]; linarith
  let r' : ℕ := B'.rank
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := Nat.cast_pos.mpr B'.rank_pos
  let c₀ : ℝ := 1 / (100 * (r' : ℝ))
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_lt1 : c₀ < 1 := by
    dsimp only [c₀]; rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast B'.rank_pos
    linarith
  obtain ⟨ρ₀, ⟨hρ₀_lo, hρ₀_hi⟩, _, hB₀_pos_reg⟩ :=
    PaperLib.AddChar.BohrSpec.exists_regular_dilate_posMultiBohr B' hc₀_pos
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (half_pos hc₀_pos) hρ₀_lo
  have hρ₀_lt1 : ρ₀ < 1 := lt_of_le_of_lt hρ₀_hi hc₀_lt1
  let B₀ : BohrSpec G := B'.dilate ρ₀
  have hB₀_le : B₀ ≤ B' := by
    simpa only [BohrSpec.dilate_one] using B'.dilate_le_dilate hρ₀_lt1.le
  have hB₀_rk : B₀.rank = r' := B'.dilate_rank ρ₀
  have hB₀_card : Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) * (#B'.toFinset : ℝ) ≤
      (#B₀.toFinset : ℝ) := by
    have hdil := BohrSpec.card_dilate_ge B' hρ₀_pos hρ₀_lt1
    have hρ4 : 1 / (800 * (r' : ℝ)) ≤ ρ₀ / 4 := by
      have : c₀ / 2 / 4 = 1 / (800 * (r' : ℝ)) := by dsimp only [c₀]; ring
      linarith
    have hexp : (1 / (800 * (r' : ℝ))) ^ r' =
        Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]; ring_nf
    calc
      Real.exp (-(r' : ℝ) * Real.log (800 * (r' : ℝ))) * (#B'.toFinset : ℝ)
        = (1 / (800 * (r' : ℝ))) ^ r' * (#B'.toFinset : ℝ) := by rw [hexp]
      _ ≤ (ρ₀ / 4) ^ r' * (#B'.toFinset : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hρ4 r') (Nat.cast_nonneg _)
      _ ≤ (#B₀.toFinset : ℝ) := hdil
  have hB'_pos : (0 : ℝ) < (#B'.toFinset : ℝ) := Nat.cast_pos.mpr B'.card_toFinset_pos
  have hB_pos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  have hB'_le_M₂ : (#B'.toFinset : ℝ) ≤ (2 : ℝ) ^ d₂ * (#M₂ : ℝ) :=
    card_le_two_rpow_mul hB'_pos hd₂M
  have hB_le_M₁ : (#B.toFinset : ℝ) ≤ (2 : ℝ) ^ d₁ * (#M₁ : ℝ) :=
    card_le_two_rpow_mul hB_pos hd₁M
  have hdoub : (#(M₂ + B₀.toFinset) : ℝ) ≤ (2 * (2 : ℝ) ^ d₂) * (#M₂ : ℝ) := by
    have hsub : M₂ + B₀.toFinset ⊆ (B'.dilate (1 + ρ₀)).toFinset := by
      calc M₂ + B₀.toFinset ⊆ (B'.dilate 1).toFinset + (B'.dilate ρ₀).toFinset := by
            rw [BohrSpec.dilate_one]; exact Finset.add_subset_add_right hM₂
        _ ⊆ (B'.dilate (1 + ρ₀)).toFinset :=
            BohrSpec.add_dilate_toFinset_subset B' zero_le_one hρ₀_pos.le
    have h100 : 1 + 100 * ρ₀ * (r' : ℝ) ≤ 2 := by
      have : 100 * ρ₀ * (r' : ℝ) ≤ 100 * c₀ * (r' : ℝ) := by gcongr
      have hc1 : 100 * c₀ * (r' : ℝ) = 1 := by dsimp only [c₀]; field_simp [hr'_pos.ne']
      linarith
    calc
      (#(M₂ + B₀.toFinset) : ℝ) ≤ (#(B'.dilate (1 + ρ₀)).toFinset : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ (1 + 100 * ρ₀ * (r' : ℝ)) * (#B'.toFinset : ℝ) :=
        hB'.card_dilate_add_le hρ₀_pos.le hρ₀_hi
      _ ≤ 2 * (#B'.toFinset : ℝ) := mul_le_mul_of_nonneg_right h100 (Nat.cast_nonneg _)
      _ ≤ 2 * ((2 : ℝ) ^ d₂ * (#M₂ : ℝ)) := mul_le_mul_of_nonneg_left hB'_le_M₂ zero_le_two
      _ = (2 * (2 : ℝ) ^ d₂) * (#M₂ : ℝ) := by ring
  let K : ℝ := 2 * (2 : ℝ) ^ d₂
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d₂ := Real.one_le_rpow one_le_two hd₂_pos.le
    dsimp only [K]; linarith
  let k : ℕ := ⌈(d₁ + 1) / 2 + Real.log (12 / ε) / Real.log 2⌉₊
  have hk_arg_pos : 0 < (d₁ + 1) / 2 + Real.log (12 / ε) / Real.log 2 := by positivity
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr hk_arg_pos
  have hk_le : (k : ℝ) ≤ Kε * d₁ := by
    have hlt := Nat.ceil_lt_add_one hk_arg_pos.le
    have hmul : (3 / 2 + Real.log (12 / ε) / Real.log 2) ≤
        (3 / 2 + Real.log (12 / ε) / Real.log 2) * ((8 / ε) * d₁) :=
      le_mul_of_one_le_right (by positivity) h1_lt_d₁.le
    rw [hKε_eq]; dsimp only [k] at hlt ⊢; linarith
  obtain ⟨T, t₀, hT_sub, ht₀, hT_card, hT_linf⟩ := schoenSisask_linfty_shift_exp
    hM₁_ne hM₂_ne B₀.toFinset_nonempty hS_ne hK1 hdoub (by positivity : 0 < ε / 3) hk1
  have hT_ne : T.Nonempty := ⟨t₀, ht₀⟩
  have hB₀_pos : (0 : ℝ) < (#B₀.toFinset : ℝ) := Nat.cast_pos.mpr B₀.card_toFinset_pos
  let δ : ℝ := (#T : ℝ) / (#B₀.toFinset : ℝ)
  have hδ_pos : 0 < δ := div_pos (Nat.cast_pos.mpr hT_ne.card_pos) hB₀_pos
  have hS_cast : (#S : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by exact_mod_cast hS
  have hη_ge : (2 : ℝ) ^ (-(d₁ + 1)) ≤ min ((#M₁ : ℝ) / (#S : ℝ)) 1 := by
    refine le_min ?_ (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
    calc
      (2 : ℝ) ^ (-(d₁ + 1)) = (2 : ℝ) ^ (-d₁) / 2 := by
        rw [neg_add, Real.rpow_add zero_lt_two, Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ ((#M₁ : ℝ) / (#B.toFinset : ℝ)) / 2 := div_le_div_of_nonneg_right hd₁M zero_le_two
      _ = (#M₁ : ℝ) / (2 * (#B.toFinset : ℝ)) := by ring
      _ ≤ (#M₁ : ℝ) / (#S : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hS_pos hS_cast
  have hη_pos : 0 < min ((#M₁ : ℝ) / (#S : ℝ)) 1 :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two _) hη_ge
  have hlog_η : Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) ≤ (1 + 16 / ε) * d₁ := by
    have hdiv : 2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1 ≤ (2 : ℝ) ^ (d₁ + 2) := by
      calc
        2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1
          ≤ 2 / (2 : ℝ) ^ (-(d₁ + 1)) :=
            div_le_div_of_nonneg_left zero_le_two (Real.rpow_pos_of_pos zero_lt_two _) hη_ge
        _ = (2 : ℝ) ^ (d₁ + 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg, mul_comm,
            show d₁ + 2 = (d₁ + 1) + 1 by ring, Real.rpow_add zero_lt_two (d₁ + 1) 1,
            Real.rpow_one]
    have hle1 : Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) ≤ d₁ + 2 := by
      calc
        Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1)
          ≤ Real.log ((2 : ℝ) ^ (d₁ + 2)) := Real.log_le_log (by positivity) hdiv
        _ = (d₁ + 2) * Real.log 2 := Real.log_rpow zero_lt_two (d₁ + 2)
        _ ≤ d₁ + 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2_le (by linarith)
    have hlin : (1 + 16 / ε) * d₁ = d₁ + 2 * ((8 / ε) * d₁) := by ring
    linarith [h1_lt_d₁]
  have hlog_K : Real.log (2 * K) ≤ (1 + 16 / ε) * d₂ := by
    have h2K : 2 * K = (2 : ℝ) ^ (d₂ + 2) := by
      dsimp only [K]
      rw [show d₂ + 2 = (d₂ + 1) + 1 by ring, Real.rpow_add zero_lt_two,
        Real.rpow_add zero_lt_two, Real.rpow_one]; ring
    have hle1 : Real.log (2 * K) ≤ d₂ + 2 := by
      rw [h2K, Real.log_rpow zero_lt_two (d₂ + 2)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog2_le (by linarith)
    have hlin : (1 + 16 / ε) * d₂ = d₂ + 2 * ((8 / ε) * d₂) := by ring
    linarith [h1_lt_d₂]
  have hlog_η_nn : 0 ≤ Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) :=
    Real.log_nonneg ((one_le_div hη_pos).mpr ((min_le_right _ _).trans one_le_two))
  have hlog_K_nn : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have hδ_ge : Real.exp (-Aε * d₁ ^ 3 * d₂) ≤ δ := by
    have hexp_bd : 6400 * (k : ℝ) ^ 2 * (ε / 3)⁻¹ ^ 2 *
        Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) * Real.log (2 * K) ≤ Aε * d₁ ^ 3 * d₂ := by
      have hk_sq : (k : ℝ) ^ 2 ≤ Kε ^ 2 * d₁ ^ 2 := by
        calc (k : ℝ) ^ 2 ≤ (Kε * d₁) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
          _ = Kε ^ 2 * d₁ ^ 2 := mul_pow Kε d₁ 2
      rw [inv_div]
      calc
        6400 * (k : ℝ) ^ 2 * (3 / ε) ^ 2 *
            Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) * Real.log (2 * K)
          ≤ 6400 * (Kε ^ 2 * d₁ ^ 2) * (3 / ε) ^ 2 * ((1 + 16 / ε) * d₁) *
              ((1 + 16 / ε) * d₂) := by gcongr
        _ = Aε * d₁ ^ 3 * d₂ := by rw [hAε_eq]; ring
    rw [le_div_iff₀ hB₀_pos]
    calc
      Real.exp (-Aε * d₁ ^ 3 * d₂) * (#B₀.toFinset : ℝ)
        ≤ Real.exp (-6400 * (k : ℝ) ^ 2 * (ε / 3)⁻¹ ^ 2 *
            Real.log (2 / min ((#M₁ : ℝ) / (#S : ℝ)) 1) * Real.log (2 * K)) *
            (#B₀.toFinset : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ ≤ (#T : ℝ) := hT_card
  have hlog4δ : Real.log (4 / δ) ≤ 2 + Aε * d₁ ^ 3 * d₂ := by
    have hstep := log_four_mul_div_le (a := 1) (b := δ) (E := Aε * d₁ ^ 3 * d₂)
      zero_lt_one hδ_pos (by simpa only [mul_one, neg_mul] using hδ_ge)
    simpa only [mul_one] using hstep
  let θ : ℝ := (ε / 6) * (2 : ℝ) ^ (-((d₁ + 1) / 2))
  have hθ0 : 0 < θ := by dsimp only [θ]; positivity
  have hθ1 : θ ≤ 1 := by
    have h2le : (2 : ℝ) ^ (-((d₁ + 1) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have := mul_le_mul_of_nonneg_left h2le (show 0 ≤ ε / 6 by positivity)
    dsimp only [θ]; linarith
  let _ : Fintype (PaperLib.AddChar.BohrSpec.zeroWidthSubgroup B₀) := Fintype.ofFinite _
  obtain ⟨B'', hB''_reg, hB''_le₀, hB''_rk₀, hB''_card₀, hB''_spec⟩ :=
    PaperLib.AddChar.BohrSpec.spectral_chang_of_posMultiBohr B₀ hB₀_pos_reg T hT_sub hT_ne
      (η := 1 / 2) (θ := θ) (by norm_num) (by norm_num) hθ0 hθ1
  let k₀ : ℕ := ⌈16 * (1 / 2 : ℝ)⁻¹ ^ 2 * Real.log (4 / δ)⌉₊ + 1
  have hδ_le1 : δ ≤ 1 := (div_le_one hB₀_pos).mpr (Nat.cast_le.mpr (Finset.card_le_card hT_sub))
  have hlog4δ_nn : 0 ≤ Real.log (4 / δ) :=
    Real.log_nonneg ((one_le_div hδ_pos).mpr (by linarith))
  have hk₀_le_real : (k₀ : ℝ) ≤ Ck₀ * (d₁ ^ 3 * d₂) := by
    have h64 : (16 : ℝ) * (1 / 2 : ℝ)⁻¹ ^ 2 = 64 := by norm_num
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 64 * Real.log (4 / δ) by positivity)
    have hk₀_cast : (k₀ : ℝ) = (⌈64 * Real.log (4 / δ)⌉₊ : ℝ) + 1 := by
      dsimp only [k₀]; rw [h64]; push_cast; rfl
    have h130 : (130 : ℝ) ≤ 130 * (8 / ε) ^ 4 * (d₁ ^ 3 * d₂) := by
      have := mul_le_mul_of_nonneg_left h1_lt_d13d2.le (show (0 : ℝ) ≤ 130 by norm_num)
      linarith
    rw [hk₀_cast, hCk₀_eq]; linarith [hlog4δ]
  have hk₀_le_ceil : k₀ ≤ ⌈C * d₁ ^ 3 * d₂⌉₊ := by
    have h1 : (k₀ : ℝ) ≤ C * d₁ ^ 3 * d₂ := by
      calc (k₀ : ℝ) ≤ Ck₀ * (d₁ ^ 3 * d₂) := hk₀_le_real
        _ ≤ C * (d₁ ^ 3 * d₂) := mul_le_mul_of_nonneg_right hC_ge_Ck₀ (by positivity)
        _ = C * d₁ ^ 3 * d₂ := by ring
    exact (Nat.cast_le (α := ℝ)).mp (h1.trans (Nat.le_ceil _))
  refine ⟨B'', hB''_reg, le_trans hB''_le₀ hB₀_le, ?_, ?_, ?_⟩
  · rw [hB₀_rk] at hB''_rk₀
    exact hB''_rk₀.trans (Nat.add_le_add_left hk₀_le_ceil r')
  · exact bohr_large_card_bound hε0 hd₁_pos hd₂_pos B'.rank_pos (Nat.succ_pos _) hCk₀_ge1
      hMlog_eq hMlog_ge4 rfl hθ0 hθ1 hk₀_le_real hC_ge_main (Nat.cast_nonneg _) hB₀_card
      (by simpa only [hB₀_rk, k₀, δ] using hB''_card₀)
  · let X : Finset G := T.image fun b ↦ b - t₀
    have hX_ne : X.Nonempty := ⟨t₀ - t₀, Finset.mem_image_of_mem _ ht₀⟩
    have hν : IsProbDist (normalizedIndicator B''.toFinset) :=
      isProbDist_normalizedIndicator B''.toFinset_nonempty
    have hsmall : ∀ γ ∈ largeSpectrum X (1 / 2),
        ‖fourierTransform (fun x ↦ (normalizedIndicator B''.toFinset x : ℂ)) γ - 1‖ ≤ θ := by
      intro γ hγ
      rw [largeSpectrum_image_sub_eq] at hγ
      exact norm_fourierTransform_normalizedIndicator_sub_one_le B''.toFinset_nonempty
        (hB''_spec γ hγ)
    exact abs_expectInner_expectConv_sub_le_of_shift hν hX_ne hk1 (by norm_num) hθ0.le
      hT_linf hsmall
      (bohr_large_fourier_bound hM₁_ne hM₂_ne hε0 hB_le_M₁ hS_cast rfl (Nat.le_ceil _))

/-- **Bohr-set almost periodicity** (Schoen–Sisask 2016, *Forum Math. Sigma* 4, e5, Theorem 5.4;
Bloom–Sisask 2023, *Essential Number Theory* 2(1), Theorem 17): for every $\varepsilon > 0$, there
exists $C_\varepsilon \ge 1$ such that for every finite additive abelian group $G$, every pair of
regular Bohr specifications $B, B'$ on $G$ with $B' \le B$ and $\phi_B(\psi) \le 2$ for all
$\psi \in \Gamma_B$, any reals $d_1, d_2 \ge 0$, and any subsets $M_1 \subseteq \mathrm{Bohr}(B)$,
$M_2 \subseteq \mathrm{Bohr}(B')$, and $S \subseteq G$ with
$|M_1| / |\mathrm{Bohr}(B)| \ge 2^{-d_1}$, $|M_2| / |\mathrm{Bohr}(B')| \ge 2^{-d_2}$, and
$|S| \le 2 |\mathrm{Bohr}(B)|$, there exists a regular Bohr specification $B'' \le B'$ such that
$\mathrm{rk}(B'') \le \mathrm{rk}(B') + \lceil C_\varepsilon d_1^3 d_2 \rceil$,
$|\mathrm{Bohr}(B'')| \ge
  \exp(-C_\varepsilon (d_1^3 d_2 + \mathrm{rk}(B'))(1 + d_1 + d_2 + \log \mathrm{rk}(B')))
    |\mathrm{Bohr}(B')|$,
and $|\langle \mu_{B''} * \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle -
  \langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle| \le \varepsilon$. -/
theorem bohrAlmostPeriodicity_pillar {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B B' : BohrSpec G}, B.IsRegular → B'.IsRegular → B' ≤ B →
      (∀ ψ ∈ B.freq, B.width ψ ≤ 2) →
      ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ →
      ∀ {M₁ M₂ : Finset G}, M₁ ⊆ B.toFinset → M₂ ⊆ B'.toFinset →
      (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#B.toFinset : ℝ) →
      (2 : ℝ) ^ (-d₂) ≤ (#M₂ : ℝ) / (#B'.toFinset : ℝ) →
      ∀ (S : Finset G), #S ≤ 2 * #B.toFinset →
      ∃ B'' : BohrSpec G, B''.IsRegular ∧ B'' ≤ B' ∧
        B''.rank ≤ B'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ ∧
        Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
          (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) * (#B'.toFinset : ℝ) ≤
          (#B''.toFinset : ℝ) ∧
        |expectInner
            (expectConv (normalizedIndicator B''.toFinset)
              (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
            (indicatorFun S) -
          expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
            (indicatorFun S)| ≤ ε := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, le_rfl, ?_⟩
    intro G _ _ B B' _ hB' _ _ d₁ d₂ hd₁ hd₂ M₁ M₂ _ _ hd₁M hd₂M S _
    have hM₁_ne : M₁.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
      (div_pos_iff_of_pos_right (Nat.cast_pos.mpr B.card_toFinset_pos)).mp
        (lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-d₁)) hd₁M)
    have hM₂_ne : M₂.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
      (div_pos_iff_of_pos_right (Nat.cast_pos.mpr B'.card_toFinset_pos)).mp
        (lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-d₂)) hd₂M)
    refine ⟨B', hB', le_rfl, Nat.le_add_right _ _,
      bohr_exp_card_trivial B' zero_le_one hd₁ hd₂, ?_⟩
    have hprob1 := isProbDist_diffConv (isProbDist_normalizedIndicator hM₁_ne)
      (isProbDist_normalizedIndicator hM₂_ne)
    have hprob2 := isProbDist_expectConv
      (isProbDist_normalizedIndicator B'.toFinset_nonempty) hprob1
    have h1 := expectInner_indicatorFun_mem_Icc hprob2 S
    have h2 := expectInner_indicatorFun_mem_Icc hprob1 S
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hε1]
  · push Not at hε1
    let Kε : ℝ := 1 / 2 + (3 / 2 + Real.log (12 / ε) / Real.log 2) * (8 / ε)
    let Aε : ℝ := 6400 * Kε ^ 2 * (3 / ε) ^ 2 * (1 + 16 / ε) ^ 2
    let Ck₀ : ℝ := 130 * (8 / ε) ^ 4 + 64 * Aε
    let Mlog : ℝ := Real.log (192000 * Ck₀ / ε) + 4
    let C : ℝ := max (Real.log (3200 / ε) + 1) (max Ck₀ (4 * Ck₀ * Mlog + Real.log 800 + 1))
    have hC1 : 1 ≤ C := by
      have hlog_nn : 0 ≤ Real.log (3200 / ε) :=
        Real.log_nonneg (by rw [one_le_div hε]; linarith)
      exact le_trans (by linarith) (le_max_left _ _)
    refine ⟨C, hC1, ?_⟩
    intro G _ _ B B' hB hB' hle _ d₁ d₂ hd₁ hd₂ M₁ M₂ hM₁ hM₂ hd₁M hd₂M S hS
    rcases S.eq_empty_or_nonempty with rfl | hS_ne
    · refine ⟨B', hB', le_rfl, Nat.le_add_right _ _,
        bohr_exp_card_trivial B' (by linarith) hd₁ hd₂, ?_⟩
      rw [expectInner_indicatorFun_empty, expectInner_indicatorFun_empty, sub_self, abs_zero]
      exact hε.le
    · have hM₁_ne : M₁.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
        (div_pos_iff_of_pos_right (Nat.cast_pos.mpr B.card_toFinset_pos)).mp
          (lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-d₁)) hd₁M)
      have hM₂_ne : M₂.Nonempty := Finset.card_pos.mp <| Nat.cast_pos.mp <|
        (div_pos_iff_of_pos_right (Nat.cast_pos.mpr B'.card_toFinset_pos)).mp
          (lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two (-d₂)) hd₂M)
      by_cases hsmall : d₂ ≤ ε / 8 ∨ d₁ ≤ ε / 8
      · exact bohrAlmostPeriodicity_small_density hB hB' hle hε hε1 hd₁ hd₂
          (le_trans (by linarith) (le_max_left _ _)) hM₁_ne hM₂_ne hM₁ hM₂ hd₁M hd₂M S hsmall
      · push Not at hsmall
        exact bohrAlmostPeriodicity_large_density hB' hε hε1 hsmall.2 hsmall.1
          rfl rfl rfl rfl (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _))
          hM₁_ne hM₂_ne hM₂ hd₁M hd₂M S hS_ne hS

/-! ### Two-Sided Difference-Convolution Corollaries -/

/-- **Two-sided finite-field almost periodicity** (Schoen–Sisask 2016, Theorem 3.2,
difference-convolution form): if $\varepsilon \in (0, 1)$, $d \ge 0$, $|M_1| / |E| \ge 2^{-d}$,
$|M_2| / |E| \ge 2^{-d}$, and
$\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon / 2$,
then there exists a subspace $V \le E$ of codimension
$\dim_F(E / V) \le \lceil C_\varepsilon (d + 1)^4 \rceil$ such that
$\langle \mu_V * \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon$. -/
theorem exists_subspace_expectInner_expectConv_diffConv_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F]
      {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
      {d : ℝ}, 0 ≤ d →
      ∀ (M₁ M₂ S : Finset E),
      (2 : ℝ) ^ (-d) ≤ (#M₁ : ℝ) / Fintype.card E →
      (2 : ℝ) ^ (-d) ≤ (#M₂ : ℝ) / Fintype.card E →
      1 - ε / 2 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S) →
      ∃ V : Submodule F E,
        Module.finrank F (E ⧸ V) ≤ ⌈C * (d + 1) ^ 4⌉₊ ∧
        1 - ε ≤ expectInner
          (expectConv (normalizedIndicator (Set.toFinite (V : Set E)).toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) := by
  classical
  obtain ⟨C, hC1, hpillar⟩ := finiteFieldAlmostPeriodicity_pillar (by linarith : 0 < ε / 2)
    (by linarith : ε / 2 < 1)
  refine ⟨C, hC1, ?_⟩
  intro F _ _ E _ _ _ d hd M₁ M₂ S hM₁ hM₂ hinner
  have hnegM₁ : (2 : ℝ) ^ (-d) ≤ (#(-M₁) : ℝ) / Fintype.card E := by
    simpa using hM₁
  obtain ⟨V, hcodim, happrox⟩ := hpillar (F := F) hd M₂ (-M₁) S hM₂ hnegM₁
  refine ⟨V, hcodim, ?_⟩
  rw [← diffConv_normalizedIndicator_eq_expectConv_neg M₁ M₂] at happrox
  have habs := (abs_le.mp happrox).1
  linarith

/-- **Two-sided Bohr-set almost periodicity**: if $\varepsilon > 0$, $B, B'$ are regular Bohr
specifications with $B' \le B$ and $\phi_B(\psi) \le 2$, $M_1 \subseteq \mathrm{Bohr}(B)$ and
$M_2 \subseteq \mathrm{Bohr}(B')$ have relative densities $\ge 2^{-d_1}$ and $\ge 2^{-d_2}$,
$|S| \le 2 |\mathrm{Bohr}(B)|$, and
$\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon / 2$, then there exists a
regular Bohr specification $B'' \le B'$ satisfying the rank and cardinality bounds of
`AddChar.bohrAlmostPeriodicity_pillar` and
$\langle \mu_{B''} * \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \varepsilon$. -/
theorem exists_regular_subBohr_expectInner_expectConv_diffConv_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B B' : BohrSpec G}, B.IsRegular → B'.IsRegular → B' ≤ B →
      (∀ ψ ∈ B.freq, B.width ψ ≤ 2) →
      ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ →
      ∀ {M₁ M₂ : Finset G}, M₁ ⊆ B.toFinset → M₂ ⊆ B'.toFinset →
      (2 : ℝ) ^ (-d₁) ≤ (#M₁ : ℝ) / (#B.toFinset : ℝ) →
      (2 : ℝ) ^ (-d₂) ≤ (#M₂ : ℝ) / (#B'.toFinset : ℝ) →
      ∀ (S : Finset G), #S ≤ 2 * #B.toFinset →
      1 - ε / 2 ≤ expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S) →
      ∃ B'' : BohrSpec G, B''.IsRegular ∧ B'' ≤ B' ∧
        B''.rank ≤ B'.rank + ⌈C * d₁ ^ 3 * d₂⌉₊ ∧
        Real.exp (-C * (d₁ ^ 3 * d₂ + (B'.rank : ℝ)) *
          (1 + d₁ + d₂ + Real.log (B'.rank : ℝ))) * (#B'.toFinset : ℝ) ≤
          (#B''.toFinset : ℝ) ∧
        1 - ε ≤ expectInner
          (expectConv (normalizedIndicator B''.toFinset)
            (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
          (indicatorFun S) := by
  obtain ⟨C, hC1, hpillar⟩ := bohrAlmostPeriodicity_pillar (half_pos hε)
  refine ⟨C, hC1, ?_⟩
  intro G _ _ B B' hB hB' hle hw d₁ d₂ hd₁ hd₂ M₁ M₂ hM₁ hM₂ hd₁M hd₂M S hS hinner
  obtain ⟨B'', hB'', hle'', hrk, hsz, happrox⟩ :=
    hpillar hB hB' hle hw hd₁ hd₂ hM₁ hM₂ hd₁M hd₂M S hS
  refine ⟨B'', hB'', hle'', hrk, hsz, ?_⟩
  have habs := (abs_le.mp happrox).1
  linarith

/-! ### Unmarked Base-Case and Hypothesis-Sharpness Witnesses Under Standard Lean Axioms -/

private lemma expectConv_normalizedIndicator_singleton_zero {G : Type*} [AddCommGroup G]
    [Fintype G] (g : G → ℝ) :
    expectConv (normalizedIndicator ({0} : Finset G)) g = g := by
  classical
  ext x
  rw [expectConv_apply, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ y : G, normalizedIndicator ({0} : Finset G) y * g (x - y) =
      normalizedIndicator ({0} : Finset G) 0 * g (x - 0) := by
    refine Finset.sum_eq_single 0 ?_ ?_
    · intro y _ hy
      rw [normalizedIndicator_eq_zero_of_notMem (Finset.notMem_singleton.mpr hy), zero_mul]
    · intro h0
      exact False.elim (h0 (Finset.mem_univ 0))
  rw [hsum, normalizedIndicator_eq_of_mem (Finset.mem_singleton_self 0), Finset.card_singleton,
    Nat.cast_one, div_one, sub_zero]
  have hG : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hG]

/-- **Unmarked base case (finite-field zero subspace)**: for $V = \bot \le E$, $\mu_V$ is the
Dirac identity under `AddChar.expectConv`, so
$\langle \mu_{\bot} * \mu_{M_1} * \mu_{M_2}, 1_S \rangle =
  \langle \mu_{M_1} * \mu_{M_2}, 1_S \rangle$
holds unconditionally under standard Lean axioms. -/
theorem finiteFieldAlmostPeriodicity_zero_subspace
    {F : Type*} [Field F]
    {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]
    (M₁ M₂ S : Finset E) {ε : ℝ} (hε : 0 ≤ ε) :
    |expectInner
        (expectConv
          (normalizedIndicator (Set.toFinite ((⊥ : Submodule F E) : Set E)).toFinset)
          (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
        (indicatorFun S) -
      expectInner (expectConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S)| ≤ ε := by
  classical
  have hbot : (Set.toFinite ((⊥ : Submodule F E) : Set E)).toFinset = {0} := by
    ext x
    simp
  rw [hbot, expectConv_normalizedIndicator_singleton_zero, sub_self, abs_zero]
  exact hε

/-- **Unmarked base case (zero-width Bohr specification)**: for a Bohr specification $B''$ whose
character set is $\widehat{G}$ and whose widths vanish identically, $\mathrm{Bohr}(B'') = \{0\}$ and
$\langle \mu_{B''} * \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle =
  \langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle$
holds unconditionally under standard Lean axioms. -/
theorem bohrAlmostPeriodicity_zero_width_bohr
    {G : Type*} [AddCommGroup G] [Fintype G]
    (M₁ M₂ S : Finset G) {ε : ℝ} (hε : 0 ≤ ε) :
    let B₀ : BohrSpec G := BohrSpec.ofConst Finset.univ Finset.univ_nonempty 0 le_rfl
    |expectInner
        (expectConv (normalizedIndicator B₀.toFinset)
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂)))
        (indicatorFun S) -
      expectInner (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun S)| ≤ ε := by
  classical
  intro B₀
  have hzero : B₀.toFinset = {0} := by
    ext x
    simp only [B₀, BohrSpec.toFinset_ofConst, mem_bohrFinset_iff, Finset.mem_univ, true_implies,
      norm_le_zero_iff, sub_eq_zero, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hx0
    let δ₀ : G → ℂ := fun y ↦ if y = 0 then 1 else 0
    have hinv : invFourierTransform (fourierTransform δ₀) x =
        invFourierTransform (fourierTransform δ₀) 0 := by
      simp only [invFourierTransform_apply, h, map_zero_eq_one]
    rw [invFourierTransform_fourierTransform] at hinv
    simp [δ₀, hx0] at hinv
  rw [hzero, expectConv_normalizedIndicator_singleton_zero, sub_self, abs_zero]
  exact hε

/-- **Unmarked sharpness witness (necessity of `+ 1` in the logarithmic factor)**: on
$G = \mathbb{Z}/11\mathbb{Z}$ with the regular rank-$1$ Bohr set
$B = B' = \mathrm{zmodElevenRegularBohr} = \{0, 1, -1\}$ (width $7/10 \le 2$), subsets
$M_1 = M_2 = B$ ($d_1 = d_2 = 0$), and $S = \{0\}$ ($|S| = 1 \le 6 = 2|B|$), the logarithmic
factor $1 + d_1 + d_2 + \log r = 1 > 0$ is strictly positive whereas $d_1 + d_2 + \log r = 0$
vanishes. Consequently, omitting `+ 1` yields $\exp(-C \cdot 0) = 1$ for every $C$, forcing any
$B'' \le B'$ with $|B''| \ge |B'|$ to equal $B'$, which fails approximation on $S = \{0\}$ since
$\langle \mu_{B'} * \mu_{B'} \circ \mu_{B'}, 1_{\{0\}} \rangle = 7/27$ while
$\langle \mu_{B'} \circ \mu_{B'}, 1_{\{0\}} \rangle = 1/3$ ($|7/27 - 1/3| = 2/27 > 1/100$). -/
theorem bohrAlmostPeriodicity_missing_add_one_sharpness :
    let B : BohrSpec (ZMod 11) := zmodElevenRegularBohr
    let d₁ : ℝ := 0
    let d₂ : ℝ := 0
    let r : ℕ := B.rank
    let M : Finset (ZMod 11) := B.toFinset
    let S : Finset (ZMod 11) := {0}
    B.IsRegular ∧ (∀ ψ ∈ B.freq, B.width ψ ≤ 2) ∧
      (2 : ℝ) ^ (-d₁) ≤ (#M : ℝ) / (#B.toFinset : ℝ) ∧
      #S ≤ 2 * #B.toFinset ∧
      (d₁ + d₂ + Real.log (r : ℝ) = 0 ∧ 0 < 1 + d₁ + d₂ + Real.log (r : ℝ)) ∧
      ∀ (C : ℝ) (B'' : BohrSpec (ZMod 11)), B'' ≤ B →
        Real.exp (-C * (d₁ ^ 3 * d₂ + (r : ℝ)) * (d₁ + d₂ + Real.log (r : ℝ))) *
          (#B.toFinset : ℝ) ≤ (#B''.toFinset : ℝ) →
        (1 : ℝ) / 100 <
          |expectInner
              (expectConv (normalizedIndicator B''.toFinset)
                (diffConv (normalizedIndicator M) (normalizedIndicator M)))
              (indicatorFun S) -
            expectInner (diffConv (normalizedIndicator M) (normalizedIndicator M))
              (indicatorFun S)| := by
  intro B d₁ d₂ r M S
  have hr : r = 1 := by
    simp [r, B, BohrSpec.rank_def, zmodElevenRegularBohr_freq]
  have hlog0 : d₁ + d₂ + Real.log (r : ℝ) = 0 := by
    simp [d₁, d₂, hr]
  refine ⟨isRegular_zmodElevenRegularBohr, ?_, ?_, ?_, ⟨hlog0, ?_⟩, ?_⟩
  · intro ψ hψ
    rw [zmodElevenRegularBohr_freq, Finset.mem_singleton] at hψ
    subst hψ
    rw [zmodElevenRegularBohr_width]
    norm_num
  · rw [card_zmodElevenRegularBohr_toFinset]
    norm_num [d₁]
  · rw [Finset.card_singleton, card_zmodElevenRegularBohr_toFinset]
    norm_num
  · linarith [hlog0]
  · intro C B'' hB''_le hcard
    rw [hlog0, mul_zero, Real.exp_zero, one_mul] at hcard
    have hsub : B''.toFinset ⊆ B.toFinset := BohrSpec.subBohr_toFinset_subset hB''_le
    have hnat : #B.toFinset ≤ #B''.toFinset := by exact_mod_cast hcard
    have hB''_eq : B''.toFinset = B.toFinset := Finset.eq_of_subset_of_card_le hsub hnat
    rw [hB''_eq]
    let K : Finset (ZMod 11) := {0, 1, -1}
    have hM_eq : M = K := zmodElevenRegularBohr_toFinset
    have hB_eq : B.toFinset = K := zmodElevenRegularBohr_toFinset
    rw [hB_eq, hM_eq]
    have hK_card : #K = 3 := by decide
    have hcnt : ∀ x : ZMod 11,
        diffConv (normalizedIndicator K) (normalizedIndicator K) x =
          (11 : ℝ) / 9 * (#(K.filter fun y ↦ x + y ∈ K) : ℝ) := by
      intro x
      rw [diffConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card]
      have hsum :
          ∑ y : ZMod 11, normalizedIndicator K y * normalizedIndicator K (x + y) =
            ((11 : ℝ) / 3) ^ 2 * (#(K.filter fun y ↦ x + y ∈ K) : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ K)]
        · have hterm : ∀ y ∈ K,
              normalizedIndicator K y * normalizedIndicator K (x + y) =
                if x + y ∈ K then ((11 : ℝ) / 3) ^ 2 else 0 := fun y hy ↦ by
            rw [normalizedIndicator_eq_of_mem hy, hK_card, ZMod.card]
            by_cases hxy : x + y ∈ K
            · simp only [hxy, ↓reduceIte]
              rw [normalizedIndicator_eq_of_mem hxy, hK_card, ZMod.card]
              push_cast
              ring
            · simp only [hxy, ↓reduceIte]
              rw [normalizedIndicator_eq_zero_of_notMem hxy, mul_zero]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        · intro y _ hy
          rw [normalizedIndicator_eq_zero_of_notMem hy, zero_mul]
      rw [hsum]
      push_cast
      ring
    have hc0 : #(K.filter fun y ↦ (0 : ZMod 11) + y ∈ K) = 3 := by decide
    have hc1 : #(K.filter fun y ↦ (1 : ZMod 11) + y ∈ K) = 2 := by decide
    have hcm1 : #(K.filter fun y ↦ (-1 : ZMod 11) + y ∈ K) = 2 := by decide
    have hdiff0 :
        diffConv (normalizedIndicator K) (normalizedIndicator K) 0 = 11 / 3 := by
      rw [hcnt 0, hc0]
      norm_num
    have hdiff1 :
        diffConv (normalizedIndicator K) (normalizedIndicator K) 1 = 22 / 9 := by
      rw [hcnt 1, hc1]
      norm_num
    have hdiffm1 :
        diffConv (normalizedIndicator K) (normalizedIndicator K) (-1) = 22 / 9 := by
      rw [hcnt (-1), hcm1]
      norm_num
    have hinner_sing : ∀ (f : ZMod 11 → ℝ),
        expectInner f (indicatorFun ({0} : Finset (ZMod 11))) = f 0 / 11 := by
      intro f
      rw [expectInner_def, Fintype.expect_eq_sum_div_card, ZMod.card]
      have hsum : ∑ x : ZMod 11, f x * indicatorFun ({0} : Finset (ZMod 11)) x = f 0 := by
        refine (Finset.sum_eq_single 0 ?_ ?_).trans ?_
        · intro x _ hx
          rw [indicatorFun_eq_zero_of_notMem (Finset.notMem_singleton.mpr hx), mul_zero]
        · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ 0))
        · rw [indicatorFun_eq_one_of_mem (Finset.mem_singleton_self 0), mul_one]
      rw [hsum]
      norm_num
    have h2 :
        expectInner (diffConv (normalizedIndicator K) (normalizedIndicator K))
          (indicatorFun S) = 1 / 3 := by
      dsimp only [S]
      rw [hinner_sing, hdiff0]
      norm_num
    have hconv0 :
        expectConv (normalizedIndicator K)
          (diffConv (normalizedIndicator K) (normalizedIndicator K)) 0 = 77 / 27 := by
      rw [expectConv_apply, Fintype.expect_eq_sum_div_card, ZMod.card]
      have hsum :
          ∑ y : ZMod 11, normalizedIndicator K y *
              diffConv (normalizedIndicator K) (normalizedIndicator K) (0 - y) =
            ((11 : ℝ) / 3) * (11 / 3 + 22 / 9 + 22 / 9) := by
        rw [← Finset.sum_subset (Finset.subset_univ K)]
        · have hsumK :
              ∑ y ∈ K, normalizedIndicator K y *
                  diffConv (normalizedIndicator K) (normalizedIndicator K) (0 - y) =
                ∑ y ∈ ({0, 1, -1} : Finset (ZMod 11)), ((11 : ℝ) / 3) *
                  diffConv (normalizedIndicator K) (normalizedIndicator K) (-y) := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [normalizedIndicator_eq_of_mem hy, hK_card, ZMod.card, zero_sub]
            push_cast
            rfl
          rw [hsumK]
          have h01 : (0 : ZMod 11) ∉ ({1, -1} : Finset (ZMod 11)) := by decide
          have h1m1 : (1 : ZMod 11) ∉ ({-1} : Finset (ZMod 11)) := by decide
          rw [Finset.sum_insert h01, Finset.sum_insert h1m1, Finset.sum_singleton]
          rw [neg_zero, neg_neg, hdiff0, hdiffm1, hdiff1]
          ring
        · intro y _ hy
          rw [normalizedIndicator_eq_zero_of_notMem hy, zero_mul]
      rw [hsum]
      norm_num
    have h1 :
        expectInner
          (expectConv (normalizedIndicator K)
            (diffConv (normalizedIndicator K) (normalizedIndicator K)))
          (indicatorFun S) = 7 / 27 := by
      dsimp only [S]
      rw [hinner_sing, hconv0]
      norm_num
    rw [h1, h2]
    norm_num

/-- **Unmarked sharpness witness (necessity of per-frequency Bohr widths)**: on
$G = \mathbb{Z}/11\mathbb{Z} \times \mathbb{Z}/11\mathbb{Z}$, a subgroup Bohr specification $B$
of rank $2$ with widths $(0, 2)$ on the two coordinate characters has
$\mathrm{Bohr}(B) = \{0\} \times \mathbb{Z}/11\mathbb{Z}$ of cardinality $11$, whereas any
constant-width Bohr specification $B_{\mathrm{sc}}$ containing both coordinate characters has
cardinality $1$ (when width $= 0$) or $121$ (when width $\ge 2$). -/
theorem bohrAlmostPeriodicity_per_frequency_sharpness :
    ∃ (B : BohrSpec (ZMod 11 × ZMod 11)),
      B.rank = 2 ∧ #B.toFinset = 11 ∧
      ∀ (w : ℝ) (hw : 0 ≤ w),
        let Bsc : BohrSpec (ZMod 11 × ZMod 11) := BohrSpec.ofConst B.freq B.freq_nonempty w hw
        w = 0 → #Bsc.toFinset = 1 := by
  let χ₀ : AddChar (ZMod 11) ℂ := zmodAddEquiv (1 : ZMod 11)
  have hχ₀_inj : ∀ a : ZMod 11, χ₀ a = 1 → a = 0 := by
    intro a ha
    by_contra hne0
    have ha_val_ne : a.val ≠ 0 :=
      fun hv ↦ hne0 (ZMod.val_injective 11 (hv.trans ZMod.val_zero.symm))
    have ha_val_lt : a.val < 11 := a.val_lt
    have h1 : (1 : ZMod 11) = ((1 : ℤ) : ZMod 11) := by norm_cast
    have ha_cast : a = ((a.val : ℤ) : ZMod 11) := by simp
    have hexp : χ₀ a = Complex.exp (((2 * Real.pi * (a.val : ℝ) / 11 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [χ₀]
      rw [zmodAddEquiv_apply, h1, ha_cast]
      change (zmod 11 ((1 : ℤ) : ZMod 11) ((a.val : ℤ) : ZMod 11) : ℂ) = _
      rw [zmod_intCast, Circle.coe_exp]
      congr 2
      push_cast
      simp
      ring
    rw [hexp, Complex.exp_eq_one_iff] at ha
    obtain ⟨k, hk⟩ := ha
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul,
      Complex.mul_re, Complex.re_ofNat, sub_zero] at him
    have ha_eq : (a.val : ℝ) = 11 * (k : ℝ) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi_ne] at him
      linarith
    have ha_int : (a.val : ℤ) = 11 * k := by exact_mod_cast ha_eq
    omega
  let ψ₁ : AddChar (ZMod 11 × ZMod 11) ℂ :=
    { toFun := fun p ↦ χ₀ p.1
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun p q ↦ by simp [map_add_eq_mul] }
  let ψ₂ : AddChar (ZMod 11 × ZMod 11) ℂ :=
    { toFun := fun p ↦ χ₀ p.2
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun p q ↦ by simp [map_add_eq_mul] }
  have hne : ψ₁ ≠ ψ₂ := by
    intro h
    have hval := DFunLike.congr_fun h (1, 0)
    have h1 : χ₀ (1 : ZMod 11) = 1 := by simpa [ψ₁, ψ₂] using hval
    have h01 : (1 : ZMod 11) = 0 := hχ₀_inj 1 h1
    revert h01
    decide
  let Γ : Finset (AddChar (ZMod 11 × ZMod 11) ℂ) := {ψ₁, ψ₂}
  have hΓ : Γ.Nonempty := ⟨ψ₁, Finset.mem_insert_self _ _⟩
  let B : BohrSpec (ZMod 11 × ZMod 11) :=
    { freq := Γ
      freq_nonempty := hΓ
      width := fun ψ ↦ if ψ = ψ₂ then 2 else 0
      width_nonneg := fun ψ ↦ by split_ifs <;> norm_num
      width_eq_zero_of_notMem := fun ψ hψ ↦ by
        have hne₂ : ψ ≠ ψ₂ := fun h ↦ hψ (by simp [Γ, h])
        simp [hne₂] }
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [BohrSpec.rank_def]
    exact Finset.card_pair hne
  · have hto : B.toFinset = ({0} : Finset (ZMod 11)) ×ˢ (Finset.univ : Finset (ZMod 11)) := by
      ext p
      simp only [BohrSpec.mem_toFinset_iff, B, Γ, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_product, Finset.mem_univ, and_true]
      constructor
      · intro h
        have hp1 := h ψ₁ (Or.inl rfl)
        rw [ite_eq_right_iff.mpr fun h12 ↦ absurd h12 hne, norm_le_zero_iff, sub_eq_zero] at hp1
        exact hχ₀_inj p.1 hp1
      · intro hp1 ψ hψ
        rcases hψ with rfl | rfl
        · simp [ψ₁, hp1, hne]
        · simp only [↓reduceIte]
          calc
            ‖ψ₂ p - 1‖ ≤ ‖ψ₂ p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [ψ₂.norm_apply, norm_one]; norm_num
    rw [hto, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, ZMod.card]
  · intro w hw Bsc hw0
    have hto0 : Bsc.toFinset = {(0, 0)} := by
      ext p
      simp only [Bsc, BohrSpec.toFinset_ofConst, mem_bohrFinset_iff, B, Γ, Finset.mem_insert,
        Finset.mem_singleton, hw0, norm_le_zero_iff, sub_eq_zero]
      constructor
      · intro h
        have hp1 := h ψ₁ (Or.inl rfl)
        have hp2 := h ψ₂ (Or.inr rfl)
        exact Prod.ext (hχ₀_inj p.1 hp1) (hχ₀_inj p.2 hp2)
      · rintro rfl ψ (rfl | rfl) <;> simp [ψ₁, ψ₂]
    exact Finset.card_eq_one.mpr ⟨(0, 0), hto0⟩

end AddChar
