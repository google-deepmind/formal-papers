module

public import PaperLib.Analysis.Pseudodifferential.SobolevCalculus.Algebra

import TauCeti.Analysis.Pseudodifferential.Composition.Classical
import TauCeti.Analysis.Pseudodifferential.Symbol.Parametrix
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# Localized Elliptic Parametrices and Quantitative Sobolev Regularity

This module lifts frequency-independent spatial multipliers to classical symbols
(`ClassicalSymbol.ofSpatialSchwartz`, over upstream `TauCeti.ClassicalSymbol.ofSpatial`),
constructs localized Sobolev left parametrices for elliptic classical symbols matching a compactly
spatially supported symbol near `tsupport χ`, and derives quantitative elliptic a priori estimates,
cutoff-invariant norm bounds, Sobolev regularity lifting on the `L²` Bessel-potential scale
`H^{s}(CoordinateSpace n, V)`, and a concrete `ℝ¹` non-vacuity witness.

## Main declarations

* `TauCeti.ClassicalSymbol.frequencyDeriv_principal_ofSpatial`
* `TauCeti.ClassicalSymbol.ofSpatialSchwartz`, `TauCeti.ClassicalSymbol.ofSpatialSchwartz_def`,
  `TauCeti.ClassicalSymbol.toSymbol_ofSpatialSchwartz`,
  `TauCeti.ClassicalSymbol.term_ofSpatialSchwartz_succ`,
  `TauCeti.ClassicalSymbol.coefficient_principal_ofSpatialSchwartz_of_ne_zero`
* `TauCeti.ClassicalSymbol.exists_localized_left_parametrix`,
  `TauCeti.ClassicalSymbol.exists_norm_smulLeftCLM_le_quantizeSobolev`,
  `TauCeti.ClassicalSymbol.exists_norm_le_quantizeSobolev_of_smulLeftCLM_eq`,
  `TauCeti.ClassicalSymbol.exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq`
* `TauCeti.ClassicalSymbol.exists_nontrivial_localized_elliptic_witness`
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution Finset Filter Topology Set
open scoped ENNReal SchwartzMap BesselPotentialSpace ContDiff

namespace TauCeti

private theorem quantizeSobolev_congr_eq {n : ℕ} {m : ℝ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {a b : Symbol n V W m} (hab : a = b)
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    a.quantizeSobolev ha s = b.quantizeSobolev hb s := by
  subst hab
  rfl

private theorem inclusion_comp_quantizeSobolev_eq_of_coefficient_eq {n : ℕ} {m₁ m₂ : ℝ}
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {a : Symbol n V W m₁} {b : Symbol n V W m₂} (hcoeff : a.coefficient = b.coefficient)
    (ha : a.HasCompactSpatialSupport) (hb : b.HasCompactSpatialSupport)
    {s t : ℝ} (h₁ : t ≤ s - m₁) (h₂ : t ≤ s - m₂) :
    BesselPotentialSpace.inclusion h₁ ∘L a.quantizeSobolev ha s =
      BesselPotentialSpace.inclusion h₂ ∘L b.quantizeSobolev hb s := by
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦
    BesselPotentialSpace.ext ?_
  ext φ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    BesselPotentialSpace.toDistr_inclusion, BesselPotentialSpace.toDistr_inclusion,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
    Symbol.toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply, hcoeff]

private theorem term_coefficient_eq_of_toSymbol_coefficient_eq {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {m : ℝ} {a b : ClassicalSymbol n V W m} {y : CoordinateSpace n}
    (hy : ∀ ξ, a.toSymbol.coefficient (y, ξ) = b.toSymbol.coefficient (y, ξ))
    (j : ℕ) (ξ : CoordinateSpace n) :
    (a.term j).coefficient (y, ξ) = (b.term j).coefficient (y, ξ) := by
  induction j using Nat.strong_induction_on generalizing ξ with
  | _ j ih =>
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    set rem : Symbol n V W (m - (j + 1 : ℕ)) :=
      b.remainder default (j + 1) - a.remainder default (j + 1)
    obtain ⟨C, hC0, hC⟩ := rem.exists_bound {y} isCompact_singleton [] []
    have hξ0 : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    set D := C * max 1 (2 ^ ((m - (j + 1 : ℕ)) / 2)) * ‖ξ‖ ^ (m - (j + 1 : ℕ))
    have key : ∀ᶠ t in atTop,
        ‖(a.term j).coefficient (y, ξ) - (b.term j).coefficient (y, ξ)‖ ≤
          D * t ^ (-1 : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 / ‖ξ‖), eventually_gt_atTop 0] with t ht ht0
      have htξ : 2 ≤ ‖t • ξ‖ := by
        rwa [norm_smul, Real.norm_of_nonneg ht0.le, ← div_le_iff₀ hξ0]
      have hrem : rem.coefficient (y, t • ξ) =
          (a.term j - b.term j).coefficient (y, t • ξ) := by
        have hsum : ∑ i ∈ Finset.range j, (a.term i).coefficient (y, t • ξ) =
            ∑ i ∈ Finset.range j, (b.term i).coefficient (y, t • ξ) :=
          Finset.sum_congr rfl fun i hi ↦ ih i (Finset.mem_range.1 hi) (t • ξ)
        simp only [rem, Symbol.coefficient_sub, Pi.sub_apply, ClassicalSymbol.coefficient_remainder,
          Finset.sum_range_succ, hy (t • ξ),
          FrequencyCutoff.apply_eq_one_of_two_le_norm default htξ, one_smul, hsum,
          HomogeneousSymbol.coefficient_sub]
        abel
      have h := hC y rfl (t • ξ)
      rw [mixedDeriv_nil_nil, hrem, HomogeneousSymbol.norm_homogeneous _ y ξ ht0] at h
      have htξ1 : 1 ≤ ‖t • ξ‖ := by linarith
      have hw : (1 + ‖t • ξ‖ ^ 2) ^ ((m - (j + 1 : ℕ)) / 2) ≤
          max 1 (2 ^ ((m - (j + 1 : ℕ)) / 2)) * ‖t • ξ‖ ^ (m - (j + 1 : ℕ)) := by
        simpa [Real.one_rpow] using one_add_norm_sq_rpow_le_max_mul_rpow zero_lt_one
          (by linarith : 0 < ‖t • ξ‖) ⟨by nlinarith, by nlinarith⟩ (m - (j + 1 : ℕ))
      simp only [List.length_nil, Nat.cast_zero, sub_zero, HomogeneousSymbol.coefficient_sub,
        Pi.sub_apply, norm_smul, Real.norm_of_nonneg ht0.le, Real.mul_rpow ht0.le hξ0.le] at h hw
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ht0 (m - j))
      calc t ^ (m - ↑j) * ‖(a.term j).coefficient (y, ξ) - (b.term j).coefficient (y, ξ)‖
          ≤ C * (max 1 (2 ^ ((m - ↑(j + 1)) / 2)) *
              (t ^ (m - ↑(j + 1)) * ‖ξ‖ ^ (m - ↑(j + 1)))) :=
            h.trans (mul_le_mul_of_nonneg_left hw hC0)
        _ = t ^ (m - ↑j) * (D * t ^ (-1 : ℝ)) := by
            have ht_split : t ^ (m - (j + 1 : ℕ)) = t ^ (m - (j : ℝ)) * t ^ (-1 : ℝ) := by
              rw [← Real.rpow_add ht0]
              congr 1
              push_cast
              ring
            rw [ht_split]
            dsimp only [D]
            ring
    have hlim : Tendsto (fun t : ℝ ↦ D * t ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul D
    exact ge_of_tendsto hlim key

private theorem coefficient_sharpTerm_castDegree_left {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {d₁ d₂ d₃ : ℝ} (hd : d₁ = d₂) (k : ℕ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U d₁)
    (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W d₃) :
    (HomogeneousSymbol.sharpTerm k (p.castDegree hd) q).coefficient =
      (HomogeneousSymbol.sharpTerm k p q).coefficient := by
  subst hd
  rw [HomogeneousSymbol.castDegree_rfl]

private theorem sharpTerm_comp_of_frequencyDeriv_zero {n : ℕ} {V W U U' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup U'] [NormedSpace ℂ U'] :
    ∀ (r : ℕ) {d₁ d₂ : ℝ}
      (c : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) U U' 0)
      (_ : ∀ j : Fin n, c.frequencyDeriv (EuclideanSpace.single j 1) = 0)
      (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U d₁)
      (q : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W d₂)
      (z : CoordinateSpace n × CoordinateSpace n),
      (HomogeneousSymbol.sharpTerm r (c.comp p) q).coefficient z =
        c.coefficient z ∘L (HomogeneousSymbol.sharpTerm r p q).coefficient z
  | 0, _, _, c, _, p, q, z => by
    simp [ContinuousLinearMap.comp_assoc]
  | r + 1, _, _, c, hc, p, q, z => by
    rw [HomogeneousSymbol.sharpTerm_succ, HomogeneousSymbol.sharpTerm_succ]
    simp only [HomogeneousSymbol.coefficient_smul, Pi.smul_apply, HomogeneousSymbol.coefficient_sum,
      Finset.sum_apply, HomogeneousSymbol.coefficient_castDegree, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfreq : (c.comp p).frequencyDeriv (EuclideanSpace.single j 1) =
        (c.comp (p.frequencyDeriv (EuclideanSpace.single j 1))).castDegree (by ring) := by
      ext1
      funext w
      rw [HomogeneousSymbol.frequencyDeriv_comp, HomogeneousSymbol.coefficient_add, Pi.add_apply,
        HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_castDegree,
        hc j, HomogeneousSymbol.zero_comp, HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
        zero_add]
    rw [hfreq, congrFun (coefficient_sharpTerm_castDegree_left _ r _ _) z]
    exact sharpTerm_comp_of_frequencyDeriv_zero r c hc _ _ z

private theorem coefficient_sharpTerm_congr_right_nhds {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {d₁ d₂ : ℝ} (r : ℕ)
    (p : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U d₁)
    (q₁ q₂ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W d₂)
    {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hq : ∀ᶠ y in 𝓝 x, q₁.coefficient (y, ξ) = q₂.coefficient (y, ξ)) :
    (HomogeneousSymbol.sharpTerm r p q₁).coefficient (x, ξ) =
      (HomogeneousSymbol.sharpTerm r p q₂).coefficient (x, ξ) := by
  rw [HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ,
    HomogeneousSymbol.coefficient_sharpTerm _ _ _ hξ]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [((Filter.EventuallyEq.coordinateDeriv hq (List.ofFn w)).eq_of_nhds :
    coordinateDeriv (List.ofFn w) (fun y ↦ q₁.coefficient (y, ξ)) x =
      coordinateDeriv (List.ofFn w) (fun y ↦ q₂.coefficient (y, ξ)) x)]

namespace ClassicalSymbol

private theorem coefficient_sharpTerms_congr_right_nhds {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}
    (q : (i : ℕ) → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U (m' - i))
    (p₁ p₂ : ClassicalSymbol n V W m) {x ξ : CoordinateSpace n} (hξ : ξ ≠ 0)
    (hp : ∀ᶠ y in 𝓝 x,
      ∀ η, p₁.toSymbol.coefficient (y, η) = p₂.toSymbol.coefficient (y, η))
    (k : ℕ) :
    (sharpTerms q p₁.term k).coefficient (x, ξ) =
      (sharpTerms q p₂.term k).coefficient (x, ξ) := by
  rw [coefficient_sharpTerms, coefficient_sharpTerms]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · exact coefficient_sharpTerm_congr_right_nhds _ _ _ _ hξ
      (hp.mono fun y hy ↦ term_coefficient_eq_of_toSymbol_coefficient_eq hy j ξ)
  · rfl

section Spatial

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- All frequency derivatives of the principal symbol of a frequency-independent classical symbol
vanish. -/
theorem frequencyDeriv_principal_ofSpatial (f : CoordinateSpace n → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f) (w : CoordinateSpace n) :
    (ofSpatial f hf).principal.frequencyDeriv w = 0 := by
  refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
  rw [HomogeneousSymbol.coefficient_frequencyDeriv _ _ hξ, HomogeneousSymbol.coefficient_zero,
    Pi.zero_apply]
  have hev :
      (fun η : CoordinateSpace n ↦ (ofSpatial f hf).principal.coefficient (x, η)) =ᶠ[nhds ξ]
      Function.const (CoordinateSpace n) (f x) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ] with η hη
    exact coefficient_principal_ofSpatial f hf hη
  rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply, zero_apply]

variable (V) in
/-- Left multiplication by a scalar Schwartz function `χ` as an order-`0` classical symbol. -/
def ofSpatialSchwartz (χ : 𝓢(CoordinateSpace n, ℂ)) : ClassicalSymbol n V V 0 :=
  ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V) ((χ.smooth ⊤).smul contDiff_const)

variable (V) in
/-- Definitional unfolding of `ClassicalSymbol.ofSpatialSchwartz` via
`ClassicalSymbol.ofSpatial`. -/
theorem ofSpatialSchwartz_def (χ : 𝓢(CoordinateSpace n, ℂ)) :
    ofSpatialSchwartz V χ =
      ofSpatial (fun x ↦ χ x • ContinuousLinearMap.id ℂ V)
        ((χ.smooth ⊤).smul contDiff_const) :=
  (rfl)

/-- The underlying full symbol of `ClassicalSymbol.ofSpatialSchwartz V χ` is
`Symbol.ofSpatialSchwartz V χ`. -/
@[simp, grind =]
theorem toSymbol_ofSpatialSchwartz (χ : 𝓢(CoordinateSpace n, ℂ)) :
    (ofSpatialSchwartz V χ).toSymbol = Symbol.ofSpatialSchwartz V χ := by
  rw [ofSpatialSchwartz_def, toSymbol_ofSpatial, Symbol.ofSpatialSchwartz_def]

/-- Every strictly subleading homogeneous term (`j + 1`) of `ClassicalSymbol.ofSpatialSchwartz V χ`
vanishes identically. -/
@[simp, grind =]
theorem term_ofSpatialSchwartz_succ (χ : 𝓢(CoordinateSpace n, ℂ)) (j : ℕ) :
    (ofSpatialSchwartz V χ).term (j + 1) = 0 := by
  rw [ofSpatialSchwartz_def, term_ofSpatial_succ]

/-- Away from the zero frequency `ξ ≠ 0`, the principal symbol of
`ClassicalSymbol.ofSpatialSchwartz V χ` evaluates to `χ x • id_V`. -/
@[simp, grind =]
theorem coefficient_principal_ofSpatialSchwartz_of_ne_zero (χ : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) :
    (ofSpatialSchwartz V χ).principal.coefficient (x, ξ) =
      χ x • ContinuousLinearMap.id ℂ V := by
  rw [ofSpatialSchwartz_def, coefficient_principal_ofSpatial _ _ hξ]

private theorem coefficient_sharpTerms_ofSpatial_comp {m' : ℝ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (f : CoordinateSpace n → W →L[ℂ] U) (hf : ContDiff ℝ ∞ f)
    {m : ℝ} (b : ClassicalSymbol n V W m') (a : ClassicalSymbol n U V m) (k : ℕ)
    (z : CoordinateSpace n × CoordinateSpace n) :
    (sharpTerms ((ofSpatial f hf).comp b).term a.term k).coefficient z =
      ((ofSpatial f hf).principal.coefficient z).comp
        ((sharpTerms b.term a.term k).coefficient z) := by
  rw [coefficient_sharpTerms, coefficient_sharpTerms, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · have hterm : ((ofSpatial f hf).comp b).term i =
        ((ofSpatial f hf).principal.comp (b.term i)).castDegree (by ring) := by
      ext1
      funext w
      rw [term_comp, coefficient_compTerms, Finset.sum_range_succ']
      simp only [term_ofSpatial_succ, HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
        ContinuousLinearMap.zero_comp, Finset.sum_const_zero, zero_add, Nat.sub_zero,
        HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_comp,
        coefficient_principal]
    rw [hterm, congrFun (coefficient_sharpTerm_castDegree_left _ _ _ _) z,
      sharpTerm_comp_of_frequencyDeriv_zero _ _
        (fun _ ↦ frequencyDeriv_principal_ofSpatial f hf _) _ _ z]
  · simp

end Spatial

section EllipticSobolev

variable {n : ℕ} {m : ℝ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Localized Sobolev left parametrix.** Let `a` be an elliptic classical symbol of order `m`,
let `a_loc` be a classical symbol of order `m` with compact spatial support, and let `χ` be a
compactly supported scalar Schwartz function such that `a_loc` agrees with `a` in a neighborhood
of every point of `tsupport χ`. Then there exist a classical symbol `q` of order `-m` with compact
spatial support and a smoothing symbol `r` of order `0` with compact spatial support such that
`I ∘ Op_{s - m}(q) ∘ Op_s(a_loc) = M_{χ, s} + I ∘ Op_s(r)` for all `s : ℝ`. -/
theorem exists_localized_left_parametrix
    {a a_loc : ClassicalSymbol n V W m} (ha_ell : a.IsElliptic)
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ))
    (h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) :
    ∃ (q : ClassicalSymbol n W V (-m)) (hq : q.toSymbol.HasCompactSpatialSupport)
      (r : Symbol n V V 0) (hr_supp : r.HasCompactSpatialSupport),
      r.IsSmoothing ∧ ∀ s : ℝ,
        BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ s - m - -m) ∘L
          q.toSymbol.quantizeSobolev hq (s - m) ∘L a_loc.toSymbol.quantizeSobolev ha_supp s =
          BesselPotentialSpace.smulLeftCLM s χ +
            BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0) ∘L
              r.quantizeSobolev hr_supp s := by
  obtain ⟨b, -, hb0, hbsucc⟩ := a.exists_sharpTerms_eq_left (isElliptic_def.1 ha_ell)
  set Mχ := ofSpatialSchwartz V χ with hMχ_def
  have hMχ_supp : Mχ.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_ofSpatialSchwartz]
    exact Symbol.hasCompactSpatialSupport_ofSpatialSchwartz V hχ
  set q : ClassicalSymbol n W V (-m) := inclusion 0 (by simp) (Mχ.comp b)
  have hq : q.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_inclusion, toSymbol_comp]
    exact (hMχ_supp.comp_right b.toSymbol).inclusion _
  set diff_cl : ClassicalSymbol n V V 0 :=
    inclusion 0 (by push_cast; ring) (q.sharp a_loc ha_supp) - Mχ
  have hdiff_terms : ∀ j : ℕ, diff_cl.term j = 0 := by
    intro j
    refine HomogeneousSymbol.ext_of_ne_zero fun x ξ hξ ↦ ?_
    rw [term_sub, HomogeneousSymbol.coefficient_sub, Pi.sub_apply,
      HomogeneousSymbol.coefficient_zero, Pi.zero_apply, term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree, term_sharp]
    have hq_term : ∀ i, q.term i = ((Mχ.comp b).term i).castDegree (by simp) := fun i ↦
      term_inclusion_zero _ _ i
    have hcast_terms : (sharpTerms q.term a_loc.term j).coefficient (x, ξ) =
        (sharpTerms (Mχ.comp b).term a_loc.term j).coefficient (x, ξ) := by
      rw [coefficient_sharpTerms, coefficient_sharpTerms]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hil
      · rw [hq_term, congrFun (coefficient_sharpTerm_castDegree_left _ _ _ _) (x, ξ)]
      · rfl
    have hMχ_sharp :
        (sharpTerms (Mχ.comp b).term a_loc.term j).coefficient (x, ξ) =
          (Mχ.principal.coefficient (x, ξ)).comp
            ((sharpTerms b.term a_loc.term j).coefficient (x, ξ)) := by
      rw [hMχ_def, ofSpatialSchwartz_def]
      exact coefficient_sharpTerms_ofSpatial_comp _ _ b a_loc j (x, ξ)
    rw [hcast_terms, hMχ_sharp]
    by_cases hx : x ∈ tsupport (χ : CoordinateSpace n → ℂ)
    · rw [coefficient_sharpTerms_congr_right_nhds b.term a_loc a hξ (h_eq x hx) j]
      cases j with
      | zero =>
        rw [hb0, HomogeneousSymbol.coefficient_castDegree, HomogeneousSymbol.coefficient_id hξ,
          ContinuousLinearMap.comp_id, ← coefficient_principal, sub_self]
      | succ k =>
        rw [hbsucc k, HomogeneousSymbol.coefficient_zero, Pi.zero_apply,
          ContinuousLinearMap.comp_zero, hMχ_def, term_ofSpatialSchwartz_succ,
          HomogeneousSymbol.coefficient_zero, Pi.zero_apply, sub_self]
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hp0 : Mχ.principal.coefficient (x, ξ) = 0 := by
        rw [hMχ_def, coefficient_principal_ofSpatialSchwartz_of_ne_zero χ x hξ, hχx, zero_smul]
      rw [hp0, ContinuousLinearMap.zero_comp]
      cases j with
      | zero =>
        rw [← coefficient_principal, hp0, sub_self]
      | succ k =>
        rw [hMχ_def, term_ofSpatialSchwartz_succ, HomogeneousSymbol.coefficient_zero,
          Pi.zero_apply, sub_self]
  set r : Symbol n V V 0 := diff_cl.toSymbol
  have hr_def : r = Symbol.inclusion (le_of_eq (by ring) : -m + m ≤ 0)
      (q.toSymbol.sharp a_loc.toSymbol ha_supp) - Mχ.toSymbol := by
    simp [r, diff_cl]
  have hr_smooth : r.IsSmoothing := (isSmoothing_toSymbol_iff diff_cl).2 hdiff_terms
  have hr_supp : r.HasCompactSpatialSupport := by
    rw [hr_def]
    exact ((hq.sharp ha_supp).inclusion _).sub hMχ_supp
  refine ⟨q, hq, r, hr_supp, hr_smooth, fun s ↦ ?_⟩
  have hcomp := Symbol.quantizeSobolev_sharp_algebra hq ha_supp s
  have hinc := Symbol.quantizeSobolev_inclusion_algebra (le_of_eq (by ring) : -m + m ≤ 0)
    (hq.sharp ha_supp) s
  have hr_eq : Symbol.inclusion (le_of_eq (by ring) : -m + m ≤ 0)
      (q.toSymbol.sharp a_loc.toSymbol ha_supp) = Mχ.toSymbol + r := by
    rw [hr_def]
    abel
  have hadd : (Symbol.inclusion (le_of_eq (by ring) : -m + m ≤ 0)
      (q.toSymbol.sharp a_loc.toSymbol ha_supp)).quantizeSobolev
        ((hq.sharp ha_supp).inclusion _) s =
      Mχ.toSymbol.quantizeSobolev hMχ_supp s + r.quantizeSobolev hr_supp s :=
    (quantizeSobolev_congr_eq hr_eq _ (hMχ_supp.add hr_supp) s).trans
      (Symbol.quantizeSobolev_add hMχ_supp hr_supp (hMχ_supp.add hr_supp) s)
  have hMχ_op : BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0) ∘L
      Mχ.toSymbol.quantizeSobolev hMχ_supp s = BesselPotentialSpace.smulLeftCLM s χ := by
    rw [quantizeSobolev_congr_eq (toSymbol_ofSpatialSchwartz χ) hMχ_supp
      (Symbol.hasCompactSpatialSupport_ofSpatialSchwartz V hχ) s]
    exact Symbol.quantizeSobolev_ofSpatialSchwartz_eq_smulLeftCLM hχ s
  ext u : 1
  have hc1 := DFunLike.congr_fun hcomp u
  have hc2 := DFunLike.congr_fun hinc u
  have hc3 := DFunLike.congr_fun hadd u
  have hc4 := DFunLike.congr_fun hMχ_op u
  simp only [ContinuousLinearMap.comp_apply, add_apply] at hc1 hc2 hc3 hc4 ⊢
  rw [hc1, BesselPotentialSpace.inclusion_inclusion,
    ← BesselPotentialSpace.inclusion_inclusion
      (le_of_eq (by ring) : s - 0 ≤ s - (-m + m)) ((sub_zero s).symm.le : s ≤ s - 0),
    ← hc2, hc3, map_add, hc4]

/-- **Quantitative elliptic a priori estimate.** For all `t ≤ s`,
`‖χ u‖ ≤ C (‖Op_s(a_loc) u‖ + ‖I_{s, t} u‖)` whenever `a` is elliptic
and `a_loc` has compact spatial support and agrees with `a` near `tsupport χ`. -/
theorem exists_norm_smulLeftCLM_le_quantizeSobolev
    {a a_loc : ClassicalSymbol n V W m} (ha_ell : a.IsElliptic)
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ))
    (h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    {t s : ℝ} (hts : t ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(CoordinateSpace n, V),
      ‖BesselPotentialSpace.smulLeftCLM s χ u‖ ≤
        C * (‖a_loc.toSymbol.quantizeSobolev ha_supp s u‖ +
          ‖BesselPotentialSpace.inclusion hts u‖) := by
  obtain ⟨q, hq, r, hr_supp, hr_smooth, hparam⟩ :=
    exists_localized_left_parametrix ha_ell ha_supp hχ h_eq
  obtain ⟨rΔ, hrΔ_coeff⟩ := Symbol.isSmoothing_iff.1 hr_smooth (t - s)
  have hrΔ_supp : rΔ.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hrΔ_coeff
  have hr_op : ∀ u : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.inclusion ((sub_zero s).symm.le : s ≤ s - 0)
        (r.quantizeSobolev hr_supp s u) =
      BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ t - (t - s))
        (rΔ.quantizeSobolev hrΔ_supp t (BesselPotentialSpace.inclusion hts u)) := by
    intro u
    have h1 := DFunLike.congr_fun
      (inclusion_comp_quantizeSobolev_eq_of_coefficient_eq hrΔ_coeff.symm hr_supp hrΔ_supp
        ((sub_zero s).symm.le : s ≤ s - 0) (by linarith : s ≤ s - (t - s))) u
    have h2 := DFunLike.congr_fun (Symbol.inclusion_comp_quantizeSobolev hrΔ_supp hts) u
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, ← BesselPotentialSpace.inclusion_inclusion (by linarith : t - (t - s) ≤ s - (t - s))
      (le_of_eq (by ring) : s ≤ t - (t - s)), h2]
  set Qop := q.toSymbol.quantizeSobolev hq (s - m)
  set Rop := rΔ.quantizeSobolev hrΔ_supp t
  set C := max ‖Qop‖ ‖Rop‖
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), fun u ↦ ?_⟩
  have hu : BesselPotentialSpace.smulLeftCLM s χ u =
      BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ s - m - -m)
        (Qop (a_loc.toSymbol.quantizeSobolev ha_supp s u)) -
      BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ t - (t - s))
        (Rop (BesselPotentialSpace.inclusion hts u)) := by
    have hp := DFunLike.congr_fun (hparam s) u
    simp only [ContinuousLinearMap.comp_apply, add_apply] at hp
    rw [hr_op u] at hp
    exact eq_sub_of_add_eq hp.symm
  rw [hu]
  calc ‖BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ s - m - -m)
          (Qop (a_loc.toSymbol.quantizeSobolev ha_supp s u)) -
        BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ t - (t - s))
          (Rop (BesselPotentialSpace.inclusion hts u))‖
      ≤ ‖BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ s - m - -m)
          (Qop (a_loc.toSymbol.quantizeSobolev ha_supp s u))‖ +
        ‖BesselPotentialSpace.inclusion (le_of_eq (by ring) : s ≤ t - (t - s))
          (Rop (BesselPotentialSpace.inclusion hts u))‖ := norm_sub_le _ _
    _ ≤ ‖Qop (a_loc.toSymbol.quantizeSobolev ha_supp s u)‖ +
        ‖Rop (BesselPotentialSpace.inclusion hts u)‖ :=
      add_le_add (BesselPotentialSpace.norm_inclusion_apply_le _ _)
        (BesselPotentialSpace.norm_inclusion_apply_le _ _)
    _ ≤ ‖Qop‖ * ‖a_loc.toSymbol.quantizeSobolev ha_supp s u‖ +
        ‖Rop‖ * ‖BesselPotentialSpace.inclusion hts u‖ :=
      add_le_add (Qop.le_opNorm _) (Rop.le_opNorm _)
    _ ≤ C * ‖a_loc.toSymbol.quantizeSobolev ha_supp s u‖ +
        C * ‖BesselPotentialSpace.inclusion hts u‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = C * (‖a_loc.toSymbol.quantizeSobolev ha_supp s u‖ +
        ‖BesselPotentialSpace.inclusion hts u‖) := by ring

/-- **Localized elliptic estimate for cutoff-invariant Sobolev states.** If `χ` has compact support
and `a_loc` agrees with the elliptic classical symbol `a` near `tsupport χ`, then there exists
`C ≥ 0` such that every `u ∈ H^s` fixed by `BesselPotentialSpace.smulLeftCLM s χ` satisfies
`‖u‖ ≤ C (‖Op_s(a_loc) u‖ + ‖I_{s, t} u‖)` for `t ≤ s`. -/
theorem exists_norm_le_quantizeSobolev_of_smulLeftCLM_eq
    {a a_loc : ClassicalSymbol n V W m} (ha_ell : a.IsElliptic)
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ))
    (h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    {t s : ℝ} (hts : t ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.smulLeftCLM s χ u = u →
        ‖u‖ ≤ C * (‖a_loc.toSymbol.quantizeSobolev ha_supp s u‖ +
          ‖BesselPotentialSpace.inclusion hts u‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_smulLeftCLM_le_quantizeSobolev ha_ell ha_supp hχ h_eq hts
  refine ⟨C, hC0, fun u hu ↦ ?_⟩
  simpa only [hu] using hC u

/-- **Sobolev regularity lift.** For `s₀ ≤ s₁`, if `a` is elliptic, `a_loc` has compact spatial
support and agrees with `a` near `tsupport χ`, and `Op_{s₀}(a_loc) u = I_{s₁ - m, s₀ - m}(f)` with
`f ∈ H^{s₁ - m}`, then `χ u` lifts to an element `v ∈ H^{s₁}`. -/
theorem exists_inclusion_eq_smulLeftCLM_of_quantizeSobolev_eq
    {a a_loc : ClassicalSymbol n V W m} (ha_ell : a.IsElliptic)
    (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
    {χ : 𝓢(CoordinateSpace n, ℂ)} (hχ : HasCompactSupport (χ : CoordinateSpace n → ℂ))
    (h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace n → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ))
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁) {u : H^{s₀}(CoordinateSpace n, V)}
    {f : H^{s₁ - m}(CoordinateSpace n, W)}
    (hu : a_loc.toSymbol.quantizeSobolev ha_supp s₀ u =
      BesselPotentialSpace.inclusion (by linarith : s₀ - m ≤ s₁ - m) f) :
    ∃ v : H^{s₁}(CoordinateSpace n, V),
      BesselPotentialSpace.inclusion hs v = BesselPotentialSpace.smulLeftCLM s₀ χ u := by
  obtain ⟨q, hq, r, hr_supp, hr_smooth, hparam⟩ :=
    exists_localized_left_parametrix ha_ell ha_supp hχ h_eq
  obtain ⟨rΔ, hrΔ_coeff⟩ := Symbol.isSmoothing_iff.1 hr_smooth (s₀ - s₁)
  have hrΔ_supp : rΔ.HasCompactSpatialSupport := hr_supp.of_coefficient_eq hrΔ_coeff
  set v : H^{s₁}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (le_of_eq (by ring) : s₁ ≤ s₁ - m - -m)
      (q.toSymbol.quantizeSobolev hq (s₁ - m) f) -
    BesselPotentialSpace.inclusion (le_of_eq (by ring) : s₁ ≤ s₀ - (s₀ - s₁))
      (rΔ.quantizeSobolev hrΔ_supp s₀ u)
  refine ⟨v, ?_⟩
  have hq_comm := DFunLike.congr_fun
    (Symbol.inclusion_comp_quantizeSobolev hq (by linarith : s₀ - m ≤ s₁ - m)) f
  have hr_eq := DFunLike.congr_fun
    (inclusion_comp_quantizeSobolev_eq_of_coefficient_eq hrΔ_coeff hrΔ_supp hr_supp
      (by linarith : s₀ ≤ s₀ - (s₀ - s₁)) ((sub_zero s₀).symm.le : s₀ ≤ s₀ - 0)) u
  have hp := DFunLike.congr_fun (hparam s₀) u
  simp only [ContinuousLinearMap.comp_apply, add_apply] at hq_comm hr_eq hp
  rw [map_sub, BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_inclusion,
    ← BesselPotentialSpace.inclusion_inclusion
      (by linarith : s₀ - m - -m ≤ s₁ - m - -m) (le_of_eq (by ring) : s₀ ≤ s₀ - m - -m),
    hq_comm, ← hu, hr_eq, hp]
  abel

end EllipticSobolev

/-- **Non-vacuity witness for localized elliptic classical symbols on `ℝ¹`.** On
`CoordinateSpace 1` with `V = ℂ`, there exist an elliptic classical symbol `a` of order `0`, a
compactly spatially supported classical symbol `a_loc` agreeing with `a` on a neighborhood of
`tsupport χ`, and a nonzero compactly supported Schwartz cutoff `χ` (`χ 0 = 1`) satisfying all
hypotheses of the localized elliptic parametrix and quantitative Sobolev regularity theorems. -/
theorem exists_nontrivial_localized_elliptic_witness :
    ∃ (a a_loc : ClassicalSymbol 1 ℂ ℂ 0) (ha_supp : a_loc.toSymbol.HasCompactSpatialSupport)
      (χ : 𝓢(CoordinateSpace 1, ℂ)),
      a.IsElliptic ∧
      HasCompactSupport (χ : CoordinateSpace 1 → ℂ) ∧
      χ 0 = 1 ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{0}(CoordinateSpace 1, ℂ),
        ‖BesselPotentialSpace.smulLeftCLM 0 χ u‖ ≤
          C * (‖a_loc.toSymbol.quantizeSobolev ha_supp 0 u‖ +
            ‖BesselPotentialSpace.inclusion (by norm_num : (-1 : ℝ) ≤ 0) u‖)) := by
  let a : ClassicalSymbol 1 ℂ ℂ 0 :=
    ofHomogeneous default (HomogeneousSymbol.id (CoordinateSpace 1) (CoordinateSpace 1) ℂ)
  have ha_ell : a.IsElliptic := by
    rw [isElliptic_ofHomogeneous_iff]
    exact HomogeneousSymbol.isElliptic_id _ _ _
  let ψb : ContDiffBump (0 : CoordinateSpace 1) := ⟨3, 4, by positivity, by norm_num⟩
  let χb : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : 𝓢(CoordinateSpace 1, ℂ) :=
    (ψb.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ψb.contDiff)
  let χ : 𝓢(CoordinateSpace 1, ℂ) :=
    (χb.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp χb.contDiff)
  have hψ_coe : ∀ x, ψ x = (ψb x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hχ_coe : ∀ x, χ x = (χb x : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hψ_supp : HasCompactSupport (ψ : CoordinateSpace 1 → ℂ) := by
    rw [funext hψ_coe]
    exact ψb.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ_supp : HasCompactSupport (χ : CoordinateSpace 1 → ℂ) := by
    rw [funext hχ_coe]
    exact χb.hasCompactSupport.comp_left Complex.ofReal_zero
  let a_loc : ClassicalSymbol 1 ℂ ℂ 0 :=
    inclusion 0 (by simp) ((ofSpatialSchwartz ℂ ψ).comp a)
  have ha_supp : a_loc.toSymbol.HasCompactSpatialSupport := by
    rw [toSymbol_inclusion, toSymbol_comp, toSymbol_ofSpatialSchwartz]
    exact
      ((Symbol.hasCompactSpatialSupport_ofSpatialSchwartz ℂ hψ_supp).comp_right _).inclusion _
  have hχ0 : χ 0 = 1 := by
    rw [hχ_coe, χb.one_of_mem_closedBall (Metric.mem_closedBall_self one_pos.le),
      Complex.ofReal_one]
  have h_eq : ∀ x ∈ tsupport (χ : CoordinateSpace 1 → ℂ), ∀ᶠ y in 𝓝 x,
      ∀ ξ, a_loc.toSymbol.coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ) := by
    intro x hx
    have hx_sub : tsupport (χ : CoordinateSpace 1 → ℂ) ⊆ Metric.closedBall 0 2 := by
      refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
      rw [Function.mem_support, hχ_coe, ne_eq, Complex.ofReal_eq_zero] at hz
      have hdist : dist z 0 < 2 := by
        by_contra hge
        exact hz (χb.zero_of_le_dist (not_lt.1 hge))
      exact Metric.ball_subset_closedBall hdist
    have hx_ball : x ∈ Metric.ball (0 : CoordinateSpace 1) 3 :=
      Metric.closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) (hx_sub hx)
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with y hy ξ
    have hy_ψ : ψb y = 1 :=
      ψb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [a_loc, toSymbol_inclusion, Symbol.coefficient_inclusion, toSymbol_comp,
      Symbol.coefficient_comp, toSymbol_ofSpatialSchwartz, Symbol.coefficient_ofSpatialSchwartz,
      hψ_coe, hy_ψ, Complex.ofReal_one, one_smul, ContinuousLinearMap.id_comp]
  exact ⟨a, a_loc, ha_supp, χ, ha_ell, hχ_supp, hχ0,
    exists_norm_smulLeftCLM_le_quantizeSobolev ha_ell ha_supp hχ_supp h_eq
      (by norm_num)⟩

end ClassicalSymbol

end TauCeti
