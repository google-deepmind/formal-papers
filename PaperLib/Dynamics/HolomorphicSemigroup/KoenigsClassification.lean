module

public import PaperLib.Dynamics.HolomorphicSemigroup.SpectralValue

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Geometric Classification of Non-Elliptic Semigroups via Koenigs Domains

This module develops Section 5 of the Koenigs domain theory for non-elliptic holomorphic semigroups
on `Metric.ball (0 : ℂ) 1` (Bracci–Contreras–Díaz-Madrigal 2020, Chapters 8–9;
Betsakos–Karamanlis 2025, `sec:prereq`):

1. **Hyperbolic vs Parabolic Trichotomy & Automorphism Groups**:
   - `IsHyperbolicSemigroup φ` (`0 < spectralValue φ`) vs `IsParabolicSemigroup φ`
     (`spectralValue φ = 0`).
   - `IsSemigroupGroup φ` (every `φ t` is a bijection of `ball 0 1`) holds iff
     `koenigsDomain φ` is invariant under backward horizontal translations `w ↦ w - (t : ℂ)` for
     all `t ≥ 0`.
2. **Parabolic Positive vs Zero Hyperbolic Step (`IsParabolicPHS` vs `IsParabolic0HS`)**:
   - `IsParabolicPHS φ`: parabolic and `koenigsImRange (koenigsDomain φ)` is bounded below or
     bounded above (contained in a horizontal half-plane).
   - `IsParabolic0HS φ`: parabolic and `koenigsImRange (koenigsDomain φ) = univ` (contained in a
     horizontal slit plane, `IsParabolic0HS.imRange_eq_univ_and_exists_slit`).
3. **Minimal Horizontal Strip Theorem**:
   - Two-sided spectral bounds via logarithmic half-strip embeddings and exponential-Cayley strip
     projections (`spectralValue_le_pi_div_of_Icc_subset`,
     `pi_div_le_spectralValue_of_subset_strip`).
   - `IsNonEllipticSemigroup.isHyperbolic_iff_bdd_koenigsImRange`: `φ` is hyperbolic if and only if
     `koenigsImRange (koenigsDomain φ)` is bounded below and bounded above.
   - `IsHyperbolicSemigroup.koenigsImRange_width_eq`: for hyperbolic `φ`,
     `koenigsImRange (koenigsDomain φ) = Ioo (sInf ...) (sSup ...)` of width
     `sSup - sInf = Real.pi / spectralValue φ`.

## Main declarations

- `Complex.IsHyperbolicSemigroup`, `Complex.IsParabolicSemigroup`,
  `Complex.IsNonEllipticSemigroup.hyperbolic_or_parabolic`
- `Complex.IsSemigroupGroup`, `Complex.IsNonEllipticSemigroup.isSemigroupGroup_iff_sub_mem`
- `Complex.IsParabolicPHS`, `Complex.IsParabolic0HS`,
  `Complex.IsParabolic0HS.imRange_eq_univ_and_exists_slit`
- `Complex.IsNonEllipticSemigroup.isHyperbolic_iff_bdd_koenigsImRange`,
  `Complex.IsHyperbolicSemigroup.koenigsImRange_width_eq`
- `Complex.exists_hyperbolic_and_parabolic_semigroups`

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Section 1: Hyperbolic, Parabolic, Group, PHS, and 0HS Predicates -/

section Classification

/-- A non-elliptic holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is **hyperbolic** if
`0 < spectralValue φ` (equivalently `φ 1` has angular derivative `< 1` at `denjoyWolffPt φ`). -/
@[expose] def IsHyperbolicSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroup φ ∧ 0 < spectralValue φ

/-- Definitional formula for `Complex.IsHyperbolicSemigroup`. -/
theorem isHyperbolicSemigroup_def (φ : ℝ → ℂ → ℂ) :
    IsHyperbolicSemigroup φ ↔ IsNonEllipticSemigroup φ ∧ 0 < spectralValue φ := Iff.rfl

/-- Characterization of `Complex.IsHyperbolicSemigroup`. -/
@[simp, grind =]
theorem isHyperbolicSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsHyperbolicSemigroup φ ↔ IsNonEllipticSemigroup φ ∧ 0 < spectralValue φ := Iff.rfl

/-- A non-elliptic holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is **parabolic** if
`spectralValue φ = 0` (equivalently `φ 1` has angular derivative `1` at `denjoyWolffPt φ`). -/
@[expose] def IsParabolicSemigroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsNonEllipticSemigroup φ ∧ spectralValue φ = 0

/-- Definitional formula for `Complex.IsParabolicSemigroup`. -/
theorem isParabolicSemigroup_def (φ : ℝ → ℂ → ℂ) :
    IsParabolicSemigroup φ ↔ IsNonEllipticSemigroup φ ∧ spectralValue φ = 0 := Iff.rfl

/-- Characterization of `Complex.IsParabolicSemigroup`. -/
@[simp, grind =]
theorem isParabolicSemigroup_iff {φ : ℝ → ℂ → ℂ} :
    IsParabolicSemigroup φ ↔ IsNonEllipticSemigroup φ ∧ spectralValue φ = 0 := Iff.rfl

/-- Trichotomy for non-elliptic semigroups: every non-elliptic semigroup is either hyperbolic or
parabolic, and never both. -/
theorem IsNonEllipticSemigroup.hyperbolic_or_parabolic {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    (IsHyperbolicSemigroup φ ∨ IsParabolicSemigroup φ) ∧
      ¬ (IsHyperbolicSemigroup φ ∧ IsParabolicSemigroup φ) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ h1.2.ne' h2.2⟩
  rcases eq_or_lt_of_le (spectralValue_nonneg φ) with h0 | hpos
  · exact Or.inr ⟨hφ, h0.symm⟩
  · exact Or.inl ⟨hφ, hpos⟩

/-- A holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1` is a **group** (of disc automorphisms)
if every `φ t` (`t ≥ 0`) maps `Metric.ball (0 : ℂ) 1` bijectively onto itself. -/
@[expose] def IsSemigroupGroup (φ : ℝ → ℂ → ℂ) : Prop :=
  IsHolomorphicSemigroup φ ∧ ∀ t : ℝ, 0 ≤ t → BijOn (φ t) (ball 0 1) (ball 0 1)

/-- Definitional formula for `Complex.IsSemigroupGroup`. -/
theorem isSemigroupGroup_def (φ : ℝ → ℂ → ℂ) :
    IsSemigroupGroup φ ↔
      IsHolomorphicSemigroup φ ∧ ∀ t : ℝ, 0 ≤ t → BijOn (φ t) (ball 0 1) (ball 0 1) := Iff.rfl

/-- Characterization of `Complex.IsSemigroupGroup`. -/
@[simp, grind =]
theorem isSemigroupGroup_iff {φ : ℝ → ℂ → ℂ} :
    IsSemigroupGroup φ ↔
      IsHolomorphicSemigroup φ ∧ ∀ t : ℝ, 0 ≤ t → BijOn (φ t) (ball 0 1) (ball 0 1) := Iff.rfl

/-- **Group Koenigs characterization**: a non-elliptic semigroup `φ` is a group of automorphisms
if and only if its Koenigs domain `koenigsDomain φ` is invariant under backward horizontal
translations `w ↦ w - (t : ℂ)` for all `t ≥ 0` (equivalently
`definingFun (koenigsDomain φ) y = ⊥` for all `y ∈ koenigsImRange (koenigsDomain φ)`). -/
theorem IsNonEllipticSemigroup.isSemigroupGroup_iff_sub_mem {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    IsSemigroupGroup φ ↔
      ∀ w ∈ koenigsDomain φ, ∀ t : ℝ, 0 ≤ t → w - (t : ℂ) ∈ koenigsDomain φ := by
  have hsemi := hφ.isHolomorphicSemigroup
  obtain ⟨_, hinj_h, hconj_h⟩ := isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  constructor
  · rintro ⟨_, hbij⟩ w ⟨z, hz, rfl⟩ t ht
    obtain ⟨z₀, hz₀, heq⟩ := (hbij t ht).surjOn hz
    refine ⟨z₀, hz₀, ?_⟩
    have hk := hconj_h t ht z₀ hz₀
    rw [heq] at hk
    linear_combination -hk
  · intro hback
    refine ⟨hsemi, fun t ht ↦ ⟨hsemi.mapsTo ht, hsemi.injOn ht, fun z hz ↦ ?_⟩⟩
    have hw : koenigsMap φ z ∈ koenigsDomain φ := ⟨z, hz, rfl⟩
    obtain ⟨z₀, hz₀, heq⟩ := hback _ hw t ht
    refine ⟨z₀, hz₀, hinj_h (hsemi.mapsTo ht hz₀) hz ?_⟩
    rw [hconj_h t ht z₀ hz₀, heq, sub_add_cancel]

/-- A parabolic semigroup `φ` is of **positive hyperbolic step** (`IsParabolicPHS φ`) if its
Koenigs domain is contained in a horizontal half-plane (equivalently
`koenigsImRange (koenigsDomain φ)` is bounded below or bounded above, and by parabolicity not
both). -/
@[expose] def IsParabolicPHS (φ : ℝ → ℂ → ℂ) : Prop :=
  IsParabolicSemigroup φ ∧
    (BddBelow (koenigsImRange (koenigsDomain φ)) ∨ BddAbove (koenigsImRange (koenigsDomain φ)))

/-- Definitional formula for `Complex.IsParabolicPHS`. -/
theorem isParabolicPHS_def (φ : ℝ → ℂ → ℂ) :
    IsParabolicPHS φ ↔
      IsParabolicSemigroup φ ∧
        (BddBelow (koenigsImRange (koenigsDomain φ)) ∨
          BddAbove (koenigsImRange (koenigsDomain φ))) := Iff.rfl

/-- Characterization of `Complex.IsParabolicPHS`. -/
@[simp, grind =]
theorem isParabolicPHS_iff {φ : ℝ → ℂ → ℂ} :
    IsParabolicPHS φ ↔
      IsParabolicSemigroup φ ∧
        (BddBelow (koenigsImRange (koenigsDomain φ)) ∨
          BddAbove (koenigsImRange (koenigsDomain φ))) := Iff.rfl

/-- A parabolic semigroup `φ` is of **zero hyperbolic step** (`IsParabolic0HS φ`) if its Koenigs
domain is not contained in any horizontal half-plane (equivalently
`¬ BddBelow (koenigsImRange (koenigsDomain φ)) ∧ ¬ BddAbove (koenigsImRange (koenigsDomain φ))`,
i.e., `koenigsImRange (koenigsDomain φ) = univ`). -/
@[expose] def IsParabolic0HS (φ : ℝ → ℂ → ℂ) : Prop :=
  IsParabolicSemigroup φ ∧
    ¬ BddBelow (koenigsImRange (koenigsDomain φ)) ∧
    ¬ BddAbove (koenigsImRange (koenigsDomain φ))

/-- Definitional formula for `Complex.IsParabolic0HS`. -/
theorem isParabolic0HS_def (φ : ℝ → ℂ → ℂ) :
    IsParabolic0HS φ ↔
      IsParabolicSemigroup φ ∧
        ¬ BddBelow (koenigsImRange (koenigsDomain φ)) ∧
        ¬ BddAbove (koenigsImRange (koenigsDomain φ)) := Iff.rfl

/-- Characterization of `Complex.IsParabolic0HS`. -/
@[simp, grind =]
theorem isParabolic0HS_iff {φ : ℝ → ℂ → ℂ} :
    IsParabolic0HS φ ↔
      IsParabolicSemigroup φ ∧
        ¬ BddBelow (koenigsImRange (koenigsDomain φ)) ∧
        ¬ BddAbove (koenigsImRange (koenigsDomain φ)) := Iff.rfl

/-- Every parabolic semigroup is either of positive hyperbolic step or of zero hyperbolic step,
and never both. -/
theorem IsParabolicSemigroup.phs_or_zhs {φ : ℝ → ℂ → ℂ} (hφ : IsParabolicSemigroup φ) :
    (IsParabolicPHS φ ∨ IsParabolic0HS φ) ∧ ¬ (IsParabolicPHS φ ∧ IsParabolic0HS φ) := by
  by_cases h : BddBelow (koenigsImRange (koenigsDomain φ)) ∨
      BddAbove (koenigsImRange (koenigsDomain φ))
  · exact ⟨Or.inl ⟨hφ, h⟩, fun ⟨_, _, hnb, hna⟩ ↦ h.elim hnb hna⟩
  · push Not at h
    exact ⟨Or.inr ⟨hφ, h.1, h.2⟩, fun ⟨⟨_, h'⟩, _⟩ ↦ h'.elim h.1 h.2⟩

/-- **Slit-plane containment for 0HS parabolic semigroups**: if `φ` is a parabolic semigroup of
zero hyperbolic step, then `koenigsImRange (koenigsDomain φ) = univ` and there exists `q ∈ ℂ`
such that `koenigsDomain φ` is disjoint from the left horizontal ray
`{q - (t : ℂ) | 0 ≤ t}` (i.e., `koenigsDomain φ` lies in a horizontal slit plane). -/
theorem IsParabolic0HS.imRange_eq_univ_and_exists_slit {φ : ℝ → ℂ → ℂ} (hφ : IsParabolic0HS φ) :
    koenigsImRange (koenigsDomain φ) = univ ∧
      ∃ q : ℂ, ∀ t : ℝ, 0 ≤ t → q - (t : ℂ) ∉ koenigsDomain φ := by
  have hk := hφ.1.1.isKoenigsDomain_koenigsDomain.1
  obtain ⟨_, _, hord⟩ := hk.isOpen_and_ordConnected_koenigsImRange
  have huniv : koenigsImRange (koenigsDomain φ) = univ := by
    ext y
    simp only [mem_univ, iff_true]
    obtain ⟨a, ha, hal⟩ := not_bddBelow_iff.mp hφ.2.1 y
    obtain ⟨b, hb, hbg⟩ := not_bddAbove_iff.mp hφ.2.2 y
    exact hord.out ha hb ⟨hal.le, hbg.le⟩
  refine ⟨huniv, ?_⟩
  obtain ⟨_, _, _, hprop, hstar⟩ := isKoenigsDomain_iff.mp hk
  obtain ⟨q, hq⟩ := nonempty_compl.mpr hprop
  exact ⟨q, fun t ht hmem ↦ hq (by simpa using hstar (q - (t : ℂ)) hmem t ht)⟩

/-! ### Section 2: Strip Width Bounds & Minimal Horizontal Strip Theorem -/

private lemma definingFun_bddAbove_on_Icc {Ω : Set ℂ} (hk : IsKoenigsDomain Ω)
    {a b : ℝ} (hsub : Icc a b ⊆ koenigsImRange Ω) :
    ∃ M : ℝ, ∀ y ∈ Icc a b, definingFun Ω y < (M : EReal) := by
  obtain ⟨hIo, _, _⟩ := hk.isOpen_and_ordConnected_koenigsImRange
  have husc := hk.upperSemicontinuousOn_definingFun
  have hcov : Icc a b ⊆ ⋃ n : ℕ,
      koenigsImRange Ω ∩ {y : ℝ | definingFun Ω y < ((n : ℝ) : EReal)} := by
    intro y hy
    have hyI := hsub hy
    have hlt := definingFun_lt_top_iff.mpr hyI
    induction h : definingFun Ω y using EReal.rec with
    | bot => exact mem_iUnion.mpr ⟨0, hyI, by simp [h]⟩
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt r
      exact mem_iUnion.mpr ⟨n, hyI,
        by simp only [Set.mem_ofPred_eq, h]; exact EReal.coe_lt_coe_iff.mpr hn⟩
    | top => exfalso; rw [h] at hlt; exact lt_irrefl ⊤ hlt
  have hopen_n : ∀ n : ℕ,
      IsOpen (koenigsImRange Ω ∩ {y : ℝ | definingFun Ω y < ((n : ℝ) : EReal)}) := fun n ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyI, hyn⟩
    have hu := husc y hyI ((n : ℝ) : EReal) hyn
    exact inter_mem (hIo.mem_nhds hyI) ((eventually_nhdsWithin_iff.mp hu).mp
      (eventually_of_mem (hIo.mem_nhds hyI) fun z hz h ↦ h hz))
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover _ hopen_n hcov
  refine ⟨((F.sup id : ℕ) : ℝ), fun y hy ↦ ?_⟩
  obtain ⟨n, hnF, hyn⟩ := mem_iUnion₂.mp (hF hy)
  exact hyn.2.trans_le
    (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Finset.le_sup (f := id) hnF)))

private lemma two_div_one_sub_re_gt_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 < ((2 : ℂ) / (1 - z)).re := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz_lt; norm_num at hz_lt
  have hns_pos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hden
  have heq : (2 : ℂ) / (1 - z) - 1 = (1 + z) / (1 - z) := by field_simp [hden]; ring
  have hre : 0 < ((1 + z) / (1 - z)).re := by
    have h1 : (1 + z) / (1 - z) * (Complex.normSq (1 - z) : ℂ) =
        (1 + z) * starRingEnd ℂ (1 - z) := by
      rw [← Complex.mul_conj (1 - z), ← mul_assoc]; field_simp [hden]
    have hre1 := congrArg Complex.re h1
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre1
    have hprod : ((1 + z) / (1 - z)).re * Complex.normSq (1 - z) = 1 - ‖z‖ ^ 2 := by
      rw [hre1, Complex.sq_norm]
      simp only [add_re, add_im, one_re, one_im, map_sub, map_one, conj_re, conj_im,
        sub_re, sub_im, normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have hre_sub : ((2 : ℂ) / (1 - z) - 1).re = ((2 : ℂ) / (1 - z)).re - 1 := by simp
  linarith [heq ▸ hre]

/-- **Upper spectral-value bound from any compact subinterval of `koenigsImRange`**: if `a < b`
and `Icc a b ⊆ koenigsImRange (koenigsDomain φ)`, then `spectralValue φ ≤ π / (b - a)`. -/
theorem IsNonEllipticSemigroup.spectralValue_le_pi_div_of_Icc_subset {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ koenigsImRange (koenigsDomain φ)) :
    spectralValue φ ≤ Real.pi / (b - a) := by
  have hsemi := hφ.isHolomorphicSemigroup
  set Ω := koenigsDomain φ
  have hk := hφ.isKoenigsDomain_koenigsDomain.1
  obtain ⟨M, hM⟩ := definingFun_bddAbove_on_Icc hk hsub
  have hH_sub : ∀ w : ℂ, M < w.re → a < w.im → w.im < b → w ∈ Ω := fun w hre ha hb ↦ by
    rw [hk.mem_iff_definingFun_lt]
    exact ⟨hsub ⟨ha.le, hb.le⟩, (hM w.im ⟨ha.le, hb.le⟩).trans (EReal.coe_lt_coe_iff.mpr hre)⟩
  let u : ℂ → ℂ := fun z ↦ (2 : ℂ) / (1 - z)
  have hu_re_gt_one : ∀ z ∈ ball (0 : ℂ) 1, 1 < (u z).re := fun z hz ↦
    two_div_one_sub_re_gt_one hz
  have hu_slit : ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans (hu_re_gt_one z hz)))
  have hu_diff : DifferentiableOn ℂ u (ball 0 1) :=
    (differentiableOn_const 2).div (differentiableOn_id.const_sub 1) fun z hz h0 ↦ by
      have hz_lt := mem_ball_zero_iff.mp hz
      rw [← sub_eq_zero.mp h0] at hz_lt; norm_num at hz_lt
  let F : ℂ → ℂ := fun z ↦
    (M : ℂ) + (((a + b) / 2 : ℝ) : ℂ) * I + (((b - a) / Real.pi : ℝ) : ℂ) * Complex.log (u z)
  have hF_diff : DifferentiableOn ℂ F (ball 0 1) :=
    (differentiableOn_const _).add ((differentiableOn_const _).mul fun z hz ↦
      ((Complex.hasDerivAt_log (hu_slit z hz)).differentiableAt.comp z
        (hu_diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hF_maps : MapsTo F (ball 0 1) Ω := fun z hz ↦ by
    have hure := hu_re_gt_one z hz
    have hunorm : 1 < ‖u z‖ := hure.trans_le (Complex.re_le_norm (u z))
    have hlog_re : 0 < (Complex.log (u z)).re := by
      rw [Complex.log_re]; exact Real.log_pos hunorm
    have harg_lt : |(u z).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (zero_lt_one.trans hure))
    have hF_re : M < (F z).re := by
      have : (F z).re = M + (b - a) / Real.pi * (Complex.log (u z)).re := by simp [F]
      rw [this]
      have : 0 < (b - a) / Real.pi * (Complex.log (u z)).re := by positivity
      linarith
    have hF_im_eq : (F z).im = (a + b) / 2 + (b - a) / Real.pi * (u z).arg := by
      simp [F, Complex.log_im]
    have harg_bounds := abs_lt.mp harg_lt
    have h1 : -(b - a) / 2 < (b - a) / Real.pi * (u z).arg := by
      have hm := mul_lt_mul_of_pos_left harg_bounds.1 (div_pos hba_pos hpi_pos)
      have heq : (b - a) / Real.pi * -(Real.pi / 2) = -(b - a) / 2 := by
        field_simp [hpi_pos.ne']
      linarith
    have h2 : (b - a) / Real.pi * (u z).arg < (b - a) / 2 := by
      have hm := mul_lt_mul_of_pos_left harg_bounds.2 (div_pos hba_pos hpi_pos)
      have heq : (b - a) / Real.pi * (Real.pi / 2) = (b - a) / 2 := by
        field_simp [hpi_pos.ne']
      linarith
    exact hH_sub (F z) hF_re (by rw [hF_im_eq]; linarith) (by rw [hF_im_eq]; linarith)
  obtain ⟨hdiff_h, hinj_h, hconj_h⟩ := isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  let hinv := Function.invFunOn (koenigsMap φ) (ball 0 1)
  have hhinv_diff : DifferentiableOn ℂ hinv Ω := hdiff_h.invFunOn isOpen_ball hinj_h
  have hhinv_maps : MapsTo hinv Ω (ball 0 1) := fun _ hw ↦ Function.invFunOn_mem hw
  let g : ℂ → ℂ := hinv ∘ F
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hhinv_diff.comp hF_diff hF_maps
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := hhinv_maps.comp hF_maps
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set z₀ : ℂ := g 0
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := hg_maps h0_ball
  set α : ℝ := Real.pi / (b - a)
  have hα_pos : 0 < α := div_pos hpi_pos hba_pos
  have hdist_le : ∀ t : ℝ, 0 < t →
      TauCeti.hyperbolicDist z₀ (φ t z₀) / t ≤ Real.log 2 / (2 * t) + α / 2 := by
    intro t ht
    set r : ℝ := 1 - Real.exp (-α * t)
    have hexp_lt1 : Real.exp (-α * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hexp_pos : 0 < Real.exp (-α * t) := Real.exp_pos _
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
    have hFr : F (r : ℂ) = F 0 + (t : ℂ) := by
      have hu0 : u 0 = ((2 : ℝ) : ℂ) := by simp [u]
      have hur : u (r : ℂ) = ((2 * Real.exp (α * t) : ℝ) : ℂ) := by
        dsimp [u, r]
        have h1mr : (1 : ℂ) - (1 - Real.exp (-α * t) : ℝ) = ((Real.exp (-α * t) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1mr, ← ofReal_ofNat 2, ← ofReal_div]
        congr 1
        rw [div_eq_iff hexp_pos.ne', mul_assoc, ← Real.exp_add]
        ring_nf; simp
      have hlog0 : Complex.log (u 0) = ((Real.log 2 : ℝ) : ℂ) := by
        rw [hu0, Complex.ofReal_log (by norm_num)]
      have hlogr : Complex.log (u (r : ℂ)) = ((Real.log 2 + α * t : ℝ) : ℂ) := by
        rw [hur, ← Complex.ofReal_log (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      dsimp only [F]
      rw [hlog0, hlogr, ofReal_add, mul_add]
      have hα_inv : ((b - a) / Real.pi) * α = 1 := by
        dsimp [α]; field_simp [hpi_pos.ne', hba_pos.ne']
      have hmul_eq : (((b - a) / Real.pi : ℝ) : ℂ) * ((α * t : ℝ) : ℂ) = (t : ℂ) := by
        rw [← ofReal_mul, ← mul_assoc, hα_inv, one_mul]
      rw [hmul_eq]; ring
    have hgr_eq : g (r : ℂ) = φ t z₀ := by
      apply hinj_h (hg_maps hr_ball) (hsemi.mapsTo ht.le hz₀_ball)
      dsimp only [g, Function.comp_apply]
      rw [Function.invFunOn_eq (hF_maps hr_ball), hFr, hconj_h t ht.le z₀ hz₀_ball]
      dsimp only [z₀, g, Function.comp_apply, hinv]
      rw [Function.invFunOn_eq (hF_maps h0_ball)]
    have hsp := TauCeti.hyperbolicDist_map_le hg_diff hg_maps h0_ball hr_ball
    rw [show g 0 = z₀ from rfl, hgr_eq, TauCeti.hyperbolicDist_comm 0 (r : ℂ)] at hsp
    have hd_r : TauCeti.hyperbolicDist (r : ℂ) 0 ≤ Real.log 2 / 2 + α * t / 2 := by
      have hnorm_r : ‖(r : ℂ)‖ = r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      rw [TauCeti.hyperbolicDist_zero_right_eq_half_log (by rw [hnorm_r]; exact hr1), hnorm_r]
      have hquot_le : (1 + r) / (1 - r) ≤ 2 * Real.exp (α * t) := by
        have h1mr_eq : 1 - r = Real.exp (-α * t) := by dsimp [r]; ring
        rw [h1mr_eq, div_le_iff₀ hexp_pos]
        have : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        linarith
      have hlog_le := Real.log_le_log (div_pos (by linarith) (by linarith)) hquot_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      linarith
    have htot := hsp.trans hd_r
    rw [div_le_iff₀ ht]
    have : (Real.log 2 / (2 * t) + α / 2) * t = Real.log 2 / 2 + α * t / 2 := by
      field_simp [ht.ne']
    linarith
  have hlim_rhs : Tendsto (fun t : ℝ ↦ Real.log 2 / (2 * t) + α / 2) atTop (𝓝 (α / 2)) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.log 2 / (2 * t)) atTop (𝓝 0) := by
      simpa [div_mul_eq_div_div] using
        (tendsto_const_nhds (x := Real.log 2 / 2)).div_atTop tendsto_id
    simpa using h0.add_const (α / 2)
  have hle_half : spectralValue φ / 2 ≤ α / 2 :=
    le_of_tendsto_of_tendsto (hφ.tendsto_hyperbolicDist_div hz₀_ball) hlim_rhs
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ hdist_le t ht)
  linarith

/-- **Lower spectral-value bound from strip containment**: if
`koenigsDomain φ ⊆ {w : ℂ | a < w.im ∧ w.im < b}` with `a < b`, then
`Real.pi / (b - a) ≤ spectralValue φ` (and in particular `φ` is hyperbolic). -/
theorem IsNonEllipticSemigroup.pi_div_le_spectralValue_of_subset_strip {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {a b : ℝ} (hab : a < b)
    (hsub : koenigsDomain φ ⊆ {w : ℂ | a < w.im ∧ w.im < b}) :
    Real.pi / (b - a) ≤ spectralValue φ := by
  have hsemi := hφ.isHolomorphicSemigroup
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set α : ℝ := Real.pi / (b - a)
  have hα_pos : 0 < α := div_pos hpi_pos hba_pos
  obtain ⟨hdiff_h, _, hconj_h⟩ := isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1
  let E : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * (w - (a : ℂ) * I))
  let K : ℂ → ℂ := fun u ↦ (u - I) / (u + I)
  have hE_im_pos : ∀ w : ℂ, a < w.im → w.im < b → 0 < (E w).im := fun w hwa hwb ↦ by
    have him : ((α : ℂ) * (w - (a : ℂ) * I)).im = α * (w.im - a) := by simp
    have hre : ((α : ℂ) * (w - (a : ℂ) * I)).re = α * w.re := by simp
    dsimp only [E]
    rw [Complex.exp_im, him, hre]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    dsimp [α]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hba_pos]
    nlinarith
  have hK_lt_one : ∀ {u : ℂ}, 0 < u.im → ‖K u‖ < 1 := fun {u} hu ↦ by
    have hupI_pos : 0 < ‖u + I‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have : (u + I).im = 0 := by rw [h0]; simp
      simp at this; linarith
    have hsq : ‖u + I‖ ^ 2 - ‖u - I‖ ^ 2 = 4 * u.im := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]; ring
    have hlt_sq : ‖u - I‖ ^ 2 < ‖u + I‖ ^ 2 := by linarith
    have hlt_n : ‖u - I‖ < ‖u + I‖ := by nlinarith [norm_nonneg (u - I), norm_nonneg (u + I)]
    dsimp [K]
    rwa [norm_div, div_lt_one hupI_pos]
  let g : ℂ → ℂ := fun z ↦ K (E (koenigsMap φ z))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
    have hE_diff : Differentiable ℂ E :=
      ((differentiable_id.sub (differentiable_const _)).const_mul (α : ℂ)).cexp
    refine ((hE_diff.comp_differentiableOn hdiff_h).sub (differentiableOn_const I)).div
      ((hE_diff.comp_differentiableOn hdiff_h).add (differentiableOn_const I)) fun z hz h0 ↦ ?_
    have hw := hsub ⟨z, hz, rfl⟩
    have hu := hE_im_pos (koenigsMap φ z) hw.1 hw.2
    have : (E (koenigsMap φ z) + I).im = 0 := by rw [h0]; simp
    simp at this; linarith
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := fun z hz ↦ by
    have hw := hsub ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.mpr (hK_lt_one (hE_im_pos (koenigsMap φ z) hw.1 hw.2))
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hpt_le : ∀ t : ℝ, 0 < t → α / 2 ≤ TauCeti.hyperbolicDist 0 (φ t 0) / t := by
    intro t ht
    set u₀ : ℂ := E (koenigsMap φ 0)
    set u_t : ℂ := E (koenigsMap φ (φ t 0))
    have hw0 := hsub ⟨0, h0_ball, rfl⟩
    have hu₀_im : 0 < u₀.im := hE_im_pos _ hw0.1 hw0.2
    have hut_eq : u_t = ((Real.exp (α * t) : ℝ) : ℂ) * u₀ := by
      dsimp only [u_t, u₀, E]
      rw [hconj_h t ht.le 0 h0_ball]
      have : (α : ℂ) * (koenigsMap φ 0 + (t : ℂ) - (a : ℂ) * I) =
          ((α * t : ℝ) : ℂ) + (α : ℂ) * (koenigsMap φ 0 - (a : ℂ) * I) := by push_cast; ring
      rw [this, Complex.exp_add, Complex.ofReal_exp]
    have hut_im : 0 < u_t.im := by
      rw [hut_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_pos (Real.exp_pos _) hu₀_im
    have hsp := TauCeti.hyperbolicDist_map_le hg_diff hg_maps h0_ball (hsemi.mapsTo ht.le h0_ball)
    have hsinh := TauCeti.sinh_hyperbolicDist (hK_lt_one hu₀_im) (hK_lt_one hut_im)
    have hdefect : ∀ {u : ℂ}, 0 < u.im → 1 - ‖K u‖ ^ 2 = 4 * u.im / ‖u + I‖ ^ 2 := fun {u} hu ↦ by
      have hupI_ne : u + I ≠ 0 := fun h0 ↦ by
        have : (u + I).im = 0 := by rw [h0]; simp
        simp at this; linarith
      have hupI2 : ‖u + I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hupI_ne)
      dsimp [K]
      rw [norm_div, div_pow, one_sub_div hupI2]
      congr 1
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]; ring
    have hK_diff : ‖K u₀ - K u_t‖ = 2 * ‖u₀ - u_t‖ / (‖u₀ + I‖ * ‖u_t + I‖) := by
      have h1 : u₀ + I ≠ 0 := fun h0 ↦ by
        have : (u₀ + I).im = 0 := by rw [h0]; simp
        simp at this; linarith
      have h2 : u_t + I ≠ 0 := fun h0 ↦ by
        have : (u_t + I).im = 0 := by rw [h0]; simp
        simp at this; linarith
      have halg : K u₀ - K u_t = 2 * I * (u₀ - u_t) / ((u₀ + I) * (u_t + I)) := by
        dsimp [K]; field_simp [h1, h2]; ring
      rw [halg, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_I, mul_one, norm_mul]
    have hsqrt_eq : Real.sqrt ((1 - ‖K u₀‖ ^ 2) * (1 - ‖K u_t‖ ^ 2)) =
        4 * Real.sqrt (u₀.im * u_t.im) / (‖u₀ + I‖ * ‖u_t + I‖) := by
      rw [hdefect hu₀_im, hdefect hut_im]
      have h1 : (4 * u₀.im / ‖u₀ + I‖ ^ 2) * (4 * u_t.im / ‖u_t + I‖ ^ 2) =
          ((4 : ℝ) ^ 2 * (u₀.im * u_t.im)) / (‖u₀ + I‖ * ‖u_t + I‖) ^ 2 := by ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
    have hsinh_eq : Real.sinh (TauCeti.hyperbolicDist (K u₀) (K u_t)) =
        ‖u₀ - u_t‖ / (2 * Real.sqrt (u₀.im * u_t.im)) := by
      have hd1 : ‖u₀ + I‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
        have : (u₀ + I).im = 0 := by rw [h0]; simp
        simp at this; linarith
      have hd2 : ‖u_t + I‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
        have : (u_t + I).im = 0 := by rw [h0]; simp
        simp at this; linarith
      have hsq_ne : Real.sqrt (u₀.im * u_t.im) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      rw [hsinh, hK_diff, hsqrt_eq]
      field_simp [hd1, hd2, hsq_ne]
      ring
    have hsinh_ge : Real.sinh (α * t / 2) ≤ Real.sinh (TauCeti.hyperbolicDist (K u₀) (K u_t)) := by
      rw [hsinh_eq]
      have hnorm_diff : (Real.exp (α * t) - 1) * u₀.im ≤ ‖u₀ - u_t‖ := by
        have hdiff_u : u₀ - u_t = -(((Real.exp (α * t) - 1 : ℝ) : ℂ) * u₀) := by
          rw [hut_eq]; push_cast; ring
        have hexp_gt1 : 1 < Real.exp (α * t) := Real.one_lt_exp_iff.mpr (by positivity)
        rw [hdiff_u, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left ((le_abs_self u₀.im).trans (Complex.abs_im_le_norm u₀))
          (by linarith)
      have hsqrt_im : Real.sqrt (u₀.im * u_t.im) = Real.exp (α * t / 2) * u₀.im := by
        have hut_im_eq : u_t.im = Real.exp (α * t) * u₀.im := by
          rw [hut_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have hexp_sq : Real.exp (α * t) = Real.exp (α * t / 2) ^ 2 := by
          rw [sq, ← Real.exp_add]; ring_nf
        rw [hut_im_eq, hexp_sq, show u₀.im * (Real.exp (α * t / 2) ^ 2 * u₀.im) =
          (Real.exp (α * t / 2) * u₀.im) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [hsqrt_im]
      calc Real.sinh (α * t / 2)
          = (Real.exp (α * t) - 1) / (2 * Real.exp (α * t / 2)) := by
              rw [Real.sinh_eq]
              have hp : Real.exp (α * t / 2) ≠ 0 := (Real.exp_pos _).ne'
              have hm : Real.exp (-(α * t / 2)) = (Real.exp (α * t / 2))⁻¹ := Real.exp_neg _
              have h2 : Real.exp (α * t) = Real.exp (α * t / 2) * Real.exp (α * t / 2) := by
                rw [← Real.exp_add]; ring_nf
              rw [hm, h2]; field_simp [hp]
        _ = ((Real.exp (α * t) - 1) * u₀.im) / (2 * (Real.exp (α * t / 2) * u₀.im)) := by
              field_simp [hu₀_im.ne']
        _ ≤ ‖u₀ - u_t‖ / (2 * (Real.exp (α * t / 2) * u₀.im)) :=
              div_le_div_of_nonneg_right hnorm_diff (by positivity)
    have hd_ge : α * t / 2 ≤ TauCeti.hyperbolicDist (K u₀) (K u_t) :=
      Real.sinh_le_sinh.mp hsinh_ge
    have hd_tot : α * t / 2 ≤ TauCeti.hyperbolicDist 0 (φ t 0) := hd_ge.trans hsp
    rw [le_div_iff₀ ht]
    linarith
  have hle_half : α / 2 ≤ spectralValue φ / 2 :=
    ge_of_tendsto (hφ.tendsto_hyperbolicDist_div h0_ball)
      ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ hpt_le t ht)
  linarith

/-- **Hyperbolic iff bounded horizontal strip**: a non-elliptic semigroup `φ` is hyperbolic if and
only if `koenigsImRange (koenigsDomain φ)` is bounded below and bounded above (equivalently
`koenigsDomain φ` is contained in a horizontal strip). -/
theorem IsNonEllipticSemigroup.isHyperbolic_iff_bdd_koenigsImRange {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    IsHyperbolicSemigroup φ ↔
      BddBelow (koenigsImRange (koenigsDomain φ)) ∧
        BddAbove (koenigsImRange (koenigsDomain φ)) := by
  have hk := hφ.isKoenigsDomain_koenigsDomain.1
  obtain ⟨hIo, hIne, hIord⟩ := hk.isOpen_and_ordConnected_koenigsImRange
  constructor
  · rintro ⟨_, hμ_pos⟩
    obtain ⟨y₀, hy₀⟩ := hIne
    refine ⟨⟨y₀ - Real.pi / spectralValue φ, fun y hy ↦ ?_⟩,
            ⟨y₀ + Real.pi / spectralValue φ, fun y hy ↦ ?_⟩⟩
    · by_contra hlt; push Not at hlt
      have hy_lt_y₀ : y < y₀ := by
        have : 0 < Real.pi / spectralValue φ := div_pos Real.pi_pos hμ_pos
        linarith
      have hsub : Icc y y₀ ⊆ koenigsImRange (koenigsDomain φ) := hIord.out hy hy₀
      have hle := hφ.spectralValue_le_pi_div_of_Icc_subset hy_lt_y₀ hsub
      rw [le_div_iff₀ (sub_pos.mpr hy_lt_y₀)] at hle
      have hgt : Real.pi < spectralValue φ * (y₀ - y) := by
        have h1 : Real.pi / spectralValue φ < y₀ - y := by linarith
        rwa [div_lt_iff₀ hμ_pos, mul_comm] at h1
      linarith
    · by_contra hgt; push Not at hgt
      have hy₀_lt_y : y₀ < y := by
        have : 0 < Real.pi / spectralValue φ := div_pos Real.pi_pos hμ_pos
        linarith
      have hsub : Icc y₀ y ⊆ koenigsImRange (koenigsDomain φ) := hIord.out hy₀ hy
      have hle := hφ.spectralValue_le_pi_div_of_Icc_subset hy₀_lt_y hsub
      rw [le_div_iff₀ (sub_pos.mpr hy₀_lt_y)] at hle
      have hgt' : Real.pi < spectralValue φ * (y - y₀) := by
        have h1 : Real.pi / spectralValue φ < y - y₀ := by linarith
        rwa [div_lt_iff₀ hμ_pos, mul_comm] at h1
      linarith
  · rintro ⟨hbdd_b, hbdd_a⟩
    set a := sInf (koenigsImRange (koenigsDomain φ))
    set b := sSup (koenigsImRange (koenigsDomain φ))
    obtain ⟨y₀, hy₀⟩ := hIne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hIo y₀ hy₀
    have ha_lt_b : a < b := by
      have hy1 : y₀ - δ / 2 ∈ koenigsImRange (koenigsDomain φ) :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, show y₀ - δ / 2 - y₀ = -(δ / 2) by ring,
          abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith)
      have hy2 : y₀ + δ / 2 ∈ koenigsImRange (koenigsDomain φ) :=
        hball (by rw [Metric.mem_ball, Real.dist_eq, show y₀ + δ / 2 - y₀ = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]; linarith)
      linarith [csInf_le hbdd_b hy1, le_csSup hbdd_a hy2]
    have hstrip_sub : koenigsDomain φ ⊆ {w : ℂ | a < w.im ∧ w.im < b} := by
      intro w hw
      have hy : w.im ∈ koenigsImRange (koenigsDomain φ) := ⟨w, hw, rfl⟩
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hIo w.im hy
      have hy_lo : w.im - r / 2 ∈ koenigsImRange (koenigsDomain φ) :=
        hr_ball (by rw [Metric.mem_ball, Real.dist_eq, show w.im - r / 2 - w.im = -(r / 2) by ring,
          abs_neg, abs_of_pos (half_pos hr_pos)]; linarith)
      have hy_hi : w.im + r / 2 ∈ koenigsImRange (koenigsDomain φ) :=
        hr_ball (by rw [Metric.mem_ball, Real.dist_eq, show w.im + r / 2 - w.im = r / 2 by ring,
          abs_of_pos (half_pos hr_pos)]; linarith)
      exact ⟨by linarith [csInf_le hbdd_b hy_lo], by linarith [le_csSup hbdd_a hy_hi]⟩
    have hμ_ge := hφ.pi_div_le_spectralValue_of_subset_strip ha_lt_b hstrip_sub
    exact ⟨hφ, lt_of_lt_of_le (div_pos Real.pi_pos (sub_pos.mpr ha_lt_b)) hμ_ge⟩

/-- **Minimal horizontal strip width theorem**: for every hyperbolic semigroup `φ`,
`koenigsImRange (koenigsDomain φ)` equals the open interval
`Ioo (sInf (koenigsImRange (koenigsDomain φ))) (sSup (koenigsImRange (koenigsDomain φ)))` and its
width `sSup - sInf` equals `Real.pi / spectralValue φ`. -/
theorem IsHyperbolicSemigroup.koenigsImRange_width_eq {φ : ℝ → ℂ → ℂ}
    (hφ : IsHyperbolicSemigroup φ) :
    let Iset := koenigsImRange (koenigsDomain φ)
    Iset = Ioo (sInf Iset) (sSup Iset) ∧
      sSup Iset - sInf Iset = Real.pi / spectralValue φ := by
  intro Iset
  obtain ⟨hbdd_b, hbdd_a⟩ := hφ.1.isHyperbolic_iff_bdd_koenigsImRange.mp hφ
  have hk := hφ.1.isKoenigsDomain_koenigsDomain.1
  obtain ⟨hIo, hIne, hIord⟩ := hk.isOpen_and_ordConnected_koenigsImRange
  set a := sInf Iset
  set b := sSup Iset
  have hI_eq : Iset = Ioo a b := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hIo y hy
      have hy1 : y - r / 2 ∈ Iset :=
        hr_ball (by rw [Metric.mem_ball, Real.dist_eq, show y - r / 2 - y = -(r / 2) by ring,
          abs_neg, abs_of_pos (half_pos hr_pos)]; linarith)
      have hy2 : y + r / 2 ∈ Iset :=
        hr_ball (by rw [Metric.mem_ball, Real.dist_eq, show y + r / 2 - y = r / 2 by ring,
          abs_of_pos (half_pos hr_pos)]; linarith)
      exact ⟨by linarith [csInf_le hbdd_b hy1], by linarith [le_csSup hbdd_a hy2]⟩
    · rintro ⟨hay, hyb⟩
      obtain ⟨y₁, hy₁I, hy₁lt⟩ := (csInf_lt_iff hbdd_b hIne).mp hay
      obtain ⟨y₂, hy₂I, hy₂gt⟩ := (lt_csSup_iff hbdd_a hIne).mp hyb
      exact hIord.out hy₁I hy₂I ⟨hy₁lt.le, hy₂gt.le⟩
  obtain ⟨y₀, hy₀⟩ := hIne
  have hy₀_oo : y₀ ∈ Ioo a b := hI_eq ▸ hy₀
  have hab : a < b := hy₀_oo.1.trans hy₀_oo.2
  refine ⟨hI_eq, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ : ℝ := min ((b - a) / 4) (ε / 3)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hab_δ : a + δ < b - δ := by
      have : δ ≤ (b - a) / 4 := min_le_left _ _
      linarith
    have hsub_δ : Icc (a + δ) (b - δ) ⊆ Iset := by
      rw [hI_eq]
      intro y hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hμ_le := hφ.1.spectralValue_le_pi_div_of_Icc_subset hab_δ hsub_δ
    have hwidth_le : (b - δ) - (a + δ) ≤ Real.pi / spectralValue φ := by
      rw [le_div_iff₀ hφ.2]
      have hpos_δ : 0 < (b - δ) - (a + δ) := sub_pos.mpr hab_δ
      have h1 : spectralValue φ * ((b - δ) - (a + δ)) ≤ Real.pi := (le_div_iff₀ hpos_δ).mp hμ_le
      rwa [mul_comm]
    have : δ ≤ ε / 3 := min_le_right _ _
    linarith
  · have hstrip : koenigsDomain φ ⊆ {w : ℂ | a < w.im ∧ w.im < b} := fun w hw ↦ by
      have hy : w.im ∈ Iset := ⟨w, hw, rfl⟩
      rw [hI_eq] at hy
      exact hy
    have hge := hφ.1.pi_div_le_spectralValue_of_subset_strip hab hstrip
    rw [div_le_iff₀ hφ.2]
    have hpos : 0 < b - a := sub_pos.mpr hab
    have h1 : Real.pi ≤ spectralValue φ * (b - a) := (div_le_iff₀ hpos).mp hge
    rwa [mul_comm]

/-! ### Witnesses for Classification Predicates -/

/-- Negative witness for `Complex.IsHyperbolicSemigroup` and `Complex.IsParabolicSemigroup`:
`expNegSemigroup` (`φ t z = exp(-t) z`, fixing `0`) is neither hyperbolic nor parabolic. -/
theorem not_isHyperbolicSemigroup_and_not_isParabolicSemigroup_expNegSemigroup :
    ¬ IsHyperbolicSemigroup expNegSemigroup ∧ ¬ IsParabolicSemigroup expNegSemigroup :=
  ⟨fun h ↦ not_isNonEllipticSemigroup_expNegSemigroup h.1,
   fun h ↦ not_isNonEllipticSemigroup_expNegSemigroup h.1⟩

/-- Helper: if `IsKoenigsMap φ h` and `h '' ball 0 1 = Ω`, then `koenigsImRange (koenigsDomain φ) =
koenigsImRange Ω` and `(∀ w ∈ koenigsDomain φ, ∀ t ≥ 0, w - t ∈ koenigsDomain φ) ↔
(∀ w ∈ Ω, ∀ t ≥ 0, w - t ∈ Ω)` because `koenigsMap φ = h + const`. -/
private lemma koenigsImRange_and_sub_iff_of_isKoenigsMap {φ : ℝ → ℂ → ℂ} {h : ℂ → ℂ} {Ω : Set ℂ}
    (hφ : IsNonEllipticSemigroup φ) (hh : IsKoenigsMap φ h) (hΩ : h '' ball 0 1 = Ω) :
    ∃ c : ℂ, koenigsDomain φ = (fun w ↦ w + c) '' Ω := by
  obtain ⟨c, hc⟩ := hh.exists_add_const_of_isNonEllipticSemigroup hφ hφ.isKoenigsMap_koenigsMap.1
  refine ⟨c, ?_⟩
  rw [koenigsDomain_def, ← hΩ]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨h z, ⟨z, hz, rfl⟩, (hc z hz).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, hc z hz⟩

/-- Existence of hyperbolic group, parabolic PHS group, and parabolic 0HS semigroups via
`IsKoenigsDomain.exists_semigroup` on canonical standard Koenigs domains:
- the horizontal strip `{w : ℂ | -Real.pi / 2 < w.im ∧ w.im < Real.pi / 2}` yields a hyperbolic
  group with `spectralValue φ = 1`,
- the upper half-plane `{w : ℂ | 0 < w.im}` yields a parabolic PHS group, and
- the right half-plane `{w : ℂ | 0 < w.re}` yields a parabolic 0HS non-group semigroup. -/
theorem exists_hyperbolic_and_parabolic_semigroups :
    (∃ φ, IsHyperbolicSemigroup φ ∧ IsSemigroupGroup φ ∧ spectralValue φ = 1) ∧
    (∃ φ, IsParabolicPHS φ ∧ IsSemigroupGroup φ) ∧
    (∃ φ, IsParabolic0HS φ ∧ ¬ IsSemigroupGroup φ) := by
  have h1 : ∃ φ, IsHyperbolicSemigroup φ ∧ IsSemigroupGroup φ ∧ spectralValue φ = 1 := by
    have hpi2 : -Real.pi / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
    obtain ⟨hk_s, him_s, _⟩ := isKoenigsDomain_domainOfDefiningFun
      (Iset := Ioo (-Real.pi / 2) (Real.pi / 2)) (ψ := fun _ ↦ (⊥ : EReal))
      isOpen_Ioo ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ordConnected_Ioo
      (continuousOn_const.upperSemicontinuousOn) (fun _ _ ↦ bot_lt_top)
      (fun ⟨huniv, _⟩ ↦ by
        have : Real.pi ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := huniv ▸ mem_univ Real.pi
        linarith [this.2, Real.pi_pos])
    obtain ⟨φ, h, hφ_ne, hh, hdom_eq⟩ := hk_s.exists_semigroup
    obtain ⟨c, hc_dom⟩ := koenigsImRange_and_sub_iff_of_isKoenigsMap hφ_ne hh hdom_eq
    have him_φ : koenigsImRange (koenigsDomain φ) =
        Ioo (-Real.pi / 2 + c.im) (Real.pi / 2 + c.im) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hc_dom] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        have huI : u.im ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := hu.1
        simp only [add_im, mem_Ioo]
        exact ⟨by linarith [huI.1], by linarith [huI.2]⟩
      · intro hy
        have hy' : y - c.im ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        obtain ⟨u, hu, huim⟩ := him_s.symm ▸ hy'
        refine ⟨u + c, ?_, by simp [huim]⟩
        rw [hc_dom]; exact ⟨u, hu, rfl⟩
    have hhyp : IsHyperbolicSemigroup φ := by
      rw [hφ_ne.isHyperbolic_iff_bdd_koenigsImRange, him_φ]
      exact ⟨bddBelow_Ioo, bddAbove_Ioo⟩
    have hgrp : IsSemigroupGroup φ := by
      rw [hφ_ne.isSemigroupGroup_iff_sub_mem, hc_dom]
      rintro _ ⟨u, hu, rfl⟩ t _
      refine ⟨u - (t : ℂ), ⟨by simpa using hu.1, EReal.bot_lt_coe _⟩, by ring⟩
    have hμ_eq : spectralValue φ = 1 := by
      have hw := (hhyp.koenigsImRange_width_eq).2
      have hlt_c : -Real.pi / 2 + c.im < Real.pi / 2 + c.im := by linarith
      rw [him_φ, csSup_Ioo hlt_c, csInf_Ioo hlt_c] at hw
      have hsub_pi : (Real.pi / 2 + c.im) - (-Real.pi / 2 + c.im) = Real.pi := by ring
      rw [hsub_pi, eq_div_iff hhyp.2.ne'] at hw
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      exact mul_right_cancel₀ hpi_ne (by linarith)
    exact ⟨φ, hhyp, hgrp, hμ_eq⟩
  have h2 : ∃ φ, IsParabolicPHS φ ∧ IsSemigroupGroup φ := by
    obtain ⟨hk_u, him_u, _⟩ := isKoenigsDomain_domainOfDefiningFun
      (Iset := Ioi (0 : ℝ)) (ψ := fun _ ↦ (⊥ : EReal))
      isOpen_Ioi ⟨1, zero_lt_one⟩ ordConnected_Ioi
      (continuousOn_const.upperSemicontinuousOn) (fun _ _ ↦ bot_lt_top)
      (fun ⟨huniv, _⟩ ↦ by
        have : (0 : ℝ) ∈ Ioi (0 : ℝ) := huniv ▸ mem_univ 0
        exact lt_irrefl 0 this)
    obtain ⟨φ, h, hφ_ne, hh, hdom_eq⟩ := hk_u.exists_semigroup
    obtain ⟨c, hc_dom⟩ := koenigsImRange_and_sub_iff_of_isKoenigsMap hφ_ne hh hdom_eq
    have him_φ : koenigsImRange (koenigsDomain φ) = Ioi c.im := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hc_dom] at hw; obtain ⟨u, hu, rfl⟩ := hw
        have : 0 < u.im := hu.1
        change c.im < (u + c).im; simp; linarith
      · intro hy
        have hy' : y - c.im ∈ Ioi (0 : ℝ) := sub_pos.mpr hy
        obtain ⟨u, hu, huim⟩ := him_u.symm ▸ hy'
        refine ⟨u + c, ?_, by simp [huim]⟩
        rw [hc_dom]; exact ⟨u, hu, rfl⟩
    have hnot_hyp : ¬ IsHyperbolicSemigroup φ := by
      rw [hφ_ne.isHyperbolic_iff_bdd_koenigsImRange, him_φ]
      rintro ⟨_, B, hB⟩
      have : max B c.im + 1 ∈ Ioi c.im := by
        change c.im < max B c.im + 1; linarith [le_max_right B c.im]
      linarith [hB this, le_max_left B c.im]
    have hpar : IsParabolicSemigroup φ :=
      (hφ_ne.hyperbolic_or_parabolic).1.resolve_left hnot_hyp
    have hphs : IsParabolicPHS φ := ⟨hpar, Or.inl (him_φ ▸ bddBelow_Ioi)⟩
    have hgrp : IsSemigroupGroup φ := by
      rw [hφ_ne.isSemigroupGroup_iff_sub_mem, hc_dom]
      rintro _ ⟨u, hu, rfl⟩ t _
      refine ⟨u - (t : ℂ), ⟨by simpa using hu.1, EReal.bot_lt_coe _⟩, by ring⟩
    exact ⟨φ, hphs, hgrp⟩
  have h3 : ∃ φ, IsParabolic0HS φ ∧ ¬ IsSemigroupGroup φ := by
    obtain ⟨hk_r, him_r, _⟩ := isKoenigsDomain_domainOfDefiningFun
      (Iset := univ) (ψ := fun _ ↦ (0 : EReal))
      isOpen_univ univ_nonempty ordConnected_univ
      (continuousOn_const.upperSemicontinuousOn) (fun _ _ ↦ EReal.coe_lt_top 0)
      (fun ⟨_, hbot⟩ ↦ by have := hbot 0; norm_num at this)
    obtain ⟨φ, h, hφ_ne, hh, hdom_eq⟩ := hk_r.exists_semigroup
    obtain ⟨c, hc_dom⟩ := koenigsImRange_and_sub_iff_of_isKoenigsMap hφ_ne hh hdom_eq
    have him_φ : koenigsImRange (koenigsDomain φ) = univ := by
      ext y; simp only [mem_univ, iff_true]
      obtain ⟨u, hu, huim⟩ := him_r.symm ▸ mem_univ (y - c.im)
      refine ⟨u + c, ?_, by simp [huim]⟩
      rw [hc_dom]; exact ⟨u, hu, rfl⟩
    have hnb : ¬ BddBelow (koenigsImRange (koenigsDomain φ)) := by
      rw [him_φ]; rintro ⟨A, hA⟩; linarith [hA (mem_univ (A - 1))]
    have hna : ¬ BddAbove (koenigsImRange (koenigsDomain φ)) := by
      rw [him_φ]; rintro ⟨B, hB⟩; linarith [hB (mem_univ (B + 1))]
    have hnot_hyp : ¬ IsHyperbolicSemigroup φ := fun hh ↦
      hnb (hφ_ne.isHyperbolic_iff_bdd_koenigsImRange.mp hh).1
    have hpar : IsParabolicSemigroup φ :=
      (hφ_ne.hyperbolic_or_parabolic).1.resolve_left hnot_hyp
    have hnot_grp : ¬ IsSemigroupGroup φ := by
      rw [hφ_ne.isSemigroupGroup_iff_sub_mem, hc_dom]
      intro hsub
      have h1_mem : (1 : ℂ) + c ∈ (fun w ↦ w + c) ''
          domainOfDefiningFun univ (fun _ ↦ (0 : EReal)) :=
        ⟨1, ⟨mem_univ _, by simp⟩, rfl⟩
      obtain ⟨u, hu, hueq⟩ := hsub (1 + c) h1_mem 2 (by norm_num)
      have hure : u.re = -1 := by
        have := congrArg Complex.re hueq
        simp at this; linarith
      have hgt : (0 : ℝ) < u.re := EReal.coe_lt_coe_iff.mp hu.2
      linarith
    exact ⟨φ, ⟨hpar, hnb, hna⟩, hnot_grp⟩
  exact ⟨h1, h2, h3⟩

end Classification

end Complex
