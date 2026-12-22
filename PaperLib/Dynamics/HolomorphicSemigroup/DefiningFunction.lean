module

public import PaperLib.Dynamics.HolomorphicSemigroup.Koenigs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Real
import TauCeti.Analysis.Complex.Conformal.SimplyConnected

/-!
# Defining Functions of Koenigs Domains

This module develops the defining-function parameterization of Koenigs domains, establishing
three core results:

1. **Imaginary Projection & Defining Function**: for any subset `Ω ⊆ ℂ`, its imaginary projection
   `koenigsImRange Ω = Complex.im '' Ω` and defining function
   `definingFun Ω y = sInf ((fun x : ℝ ↦ (x : ℂ)) '' {x : ℝ | (x : ℂ) + (y : ℂ) * I ∈ Ω})` in
   `EReal` (`[-∞, +∞]`).
2. **Properties on Koenigs Domains**: for any `IsKoenigsDomain Ω`, `koenigsImRange Ω` is a
   nonempty open connected interval `I ⊆ ℝ`, `definingFun Ω y < ⊤` on `I` (`= ⊤` outside `I`),
   `UpperSemicontinuousOn (definingFun Ω) (koenigsImRange Ω)`, `definingFun Ω` is not identically
   `⊥` when `koenigsImRange Ω = univ`, and
   `w ∈ Ω ↔ w.im ∈ koenigsImRange Ω ∧ definingFun Ω w.im < (w.re : EReal)`.
3. **Defining-Function Converse**: for any nonempty open connected interval `I ⊆ ℝ` and upper
   semicontinuous function `ψ : ℝ → EReal` on `I` with `ψ y < ⊤` on `I` and
   `¬ (I = univ ∧ ∀ y, ψ y = ⊥)`, the epigraph
   `domainOfDefiningFun I ψ = {w : ℂ | w.im ∈ I ∧ ψ w.im < (w.re : EReal)}` is a Koenigs domain
   (`IsKoenigsDomain (domainOfDefiningFun I ψ)`) whose imaginary range is `I` and whose defining
   function agrees with `ψ` on `I`.

## Main declarations

- `Complex.koenigsImRange`, `Complex.definingFun`, `Complex.domainOfDefiningFun`
- `Complex.IsKoenigsDomain.isOpen_koenigsImRange`,
  `Complex.IsKoenigsDomain.ordConnected_koenigsImRange`
- `Complex.IsKoenigsDomain.definingFun_lt_top`,
  `Complex.IsKoenigsDomain.mem_iff_definingFun_lt`,
  `Complex.IsKoenigsDomain.upperSemicontinuousOn_definingFun`
- `Complex.isKoenigsDomain_domainOfDefiningFun`,
  `Complex.koenigsImRange_domainOfDefiningFun`,
  `Complex.definingFun_domainOfDefiningFun`

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology

namespace Complex

/-! ### Imaginary projection, defining function, and epigraph construction -/

/-- Imaginary projection `Im(Ω) = Complex.im '' Ω` of a planar set `Ω ⊆ ℂ`. -/
@[expose] def koenigsImRange (Ω : Set ℂ) : Set ℝ :=
  Complex.im '' Ω

/-- Definitional formula for `Complex.koenigsImRange`. -/
theorem koenigsImRange_def (Ω : Set ℂ) : koenigsImRange Ω = Complex.im '' Ω := rfl

/-- Membership characterization for `Complex.koenigsImRange`. -/
@[simp, grind =]
theorem mem_koenigsImRange_iff {Ω : Set ℂ} {y : ℝ} :
    y ∈ koenigsImRange Ω ↔ ∃ w ∈ Ω, w.im = y := Iff.rfl

/-- **Defining function** `definingFun Ω : ℝ → EReal` of a planar set `Ω ⊆ ℂ`, sending each
`y : ℝ` to `sInf { (x : EReal) | (x : ℂ) + (y : ℂ) * I ∈ Ω }`. -/
@[expose] noncomputable def definingFun (Ω : Set ℂ) (y : ℝ) : EReal :=
  sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | (x : ℂ) + (y : ℂ) * I ∈ Ω})

/-- Definitional formula for `Complex.definingFun`. -/
theorem definingFun_def (Ω : Set ℂ) (y : ℝ) :
    definingFun Ω y =
      sInf ((fun x : ℝ ↦ (x : EReal)) '' {x : ℝ | (x : ℂ) + (y : ℂ) * I ∈ Ω}) := rfl

/-- Planar epigraph `domainOfDefiningFun I ψ = {w : ℂ | w.im ∈ I ∧ ψ w.im < (w.re : EReal)}`
associated to a subset `I ⊆ ℝ` and a function `ψ : ℝ → EReal`. -/
@[expose] def domainOfDefiningFun (Iset : Set ℝ) (ψ : ℝ → EReal) : Set ℂ :=
  {w : ℂ | w.im ∈ Iset ∧ ψ w.im < (w.re : EReal)}

/-- Definitional formula for `Complex.domainOfDefiningFun`. -/
theorem domainOfDefiningFun_def (Iset : Set ℝ) (ψ : ℝ → EReal) :
    domainOfDefiningFun Iset ψ = {w : ℂ | w.im ∈ Iset ∧ ψ w.im < (w.re : EReal)} := rfl

/-- Membership characterization for `Complex.domainOfDefiningFun`. -/
@[simp, grind =]
theorem mem_domainOfDefiningFun_iff {Iset : Set ℝ} {ψ : ℝ → EReal} {w : ℂ} :
    w ∈ domainOfDefiningFun Iset ψ ↔ w.im ∈ Iset ∧ ψ w.im < (w.re : EReal) := Iff.rfl

/-! ### Forward properties of `koenigsImRange` and `definingFun` on Koenigs domains -/

/-- For an open set `Ω ⊆ ℂ`, the imaginary projection `koenigsImRange Ω` is open in `ℝ`. -/
theorem isOpen_koenigsImRange_of_isOpen {Ω : Set ℂ} (hΩo : IsOpen Ω) :
    IsOpen (koenigsImRange Ω) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo w hw
  refine mem_of_superset (Metric.ball_mem_nhds w.im hr) fun y' hy' ↦ ?_
  refine ⟨(w.re : ℂ) + (y' : ℂ) * I, hball ?_, by simp⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ((w.re : ℂ) + (y' : ℂ) * I) - w = ((y' - w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hdiff, norm_mul, norm_I, mul_one, Complex.norm_real]
  simpa [Real.dist_eq] using hy'

/-- For any Koenigs domain `Ω`, `koenigsImRange Ω` is open, nonempty, and order-connected (hence
an open interval in `ℝ`). -/
theorem IsKoenigsDomain.isOpen_and_ordConnected_koenigsImRange {Ω : Set ℂ}
    (hΩ : IsKoenigsDomain Ω) :
    IsOpen (koenigsImRange Ω) ∧ (koenigsImRange Ω).Nonempty ∧
      OrdConnected (koenigsImRange Ω) := by
  obtain ⟨hΩo, hΩne, hΩsc, _, _⟩ := isKoenigsDomain_iff.mp hΩ
  refine ⟨isOpen_koenigsImRange_of_isOpen hΩo, hΩne.image Complex.im, ?_⟩
  have hconn : IsConnected (koenigsImRange Ω) :=
    (hΩsc.isPathConnected.isConnected).image Complex.im Complex.continuous_im.continuousOn
  exact hconn.isPreconnected.ordConnected

/-- On `koenigsImRange Ω`, `definingFun Ω y < ⊤`; outside `koenigsImRange Ω`,
`definingFun Ω y = ⊤`. -/
theorem definingFun_lt_top_iff {Ω : Set ℂ} {y : ℝ} :
    definingFun Ω y < ⊤ ↔ y ∈ koenigsImRange Ω := by
  rw [definingFun_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _⟩
    exact ⟨(x : ℂ) + (y : ℂ) * I, hx, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(w.re : EReal), ⟨w.re, ?_, rfl⟩, EReal.coe_lt_top w.re⟩
    simpa [Complex.re_add_im] using hw

/-- Outside `koenigsImRange Ω`, `definingFun Ω y = ⊤`. -/
theorem definingFun_eq_top_iff {Ω : Set ℂ} {y : ℝ} :
    definingFun Ω y = ⊤ ↔ y ∉ koenigsImRange Ω := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top, definingFun_lt_top_iff]

/-- **Epigraph characterization of a Koenigs domain**: for any Koenigs domain `Ω ⊆ ℂ`,
`w ∈ Ω` if and only if `w.im ∈ koenigsImRange Ω` and `definingFun Ω w.im < (w.re : EReal)`
(equivalently `Ω = domainOfDefiningFun (koenigsImRange Ω) (definingFun Ω)`). -/
theorem IsKoenigsDomain.mem_iff_definingFun_lt {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω) {w : ℂ} :
    w ∈ Ω ↔ w.im ∈ koenigsImRange Ω ∧ definingFun Ω w.im < (w.re : EReal) := by
  obtain ⟨hΩo, _, _, _, hstar⟩ := isKoenigsDomain_iff.mp hΩ
  constructor
  · intro hw
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo w hw
    have hmem : ((w.re - r / 2 : ℝ) : ℂ) + (w.im : ℂ) * I ∈ Ω := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (((w.re - r / 2 : ℝ) : ℂ) + (w.im : ℂ) * I) - w = ((- (r / 2) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    rw [definingFun_def, sInf_lt_iff]
    exact ⟨((w.re - r / 2 : ℝ) : EReal), ⟨w.re - r / 2, hmem, rfl⟩,
      EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  · rintro ⟨_, hlt⟩
    rw [definingFun_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt'⟩ := hlt
    have hlt_r : x < w.re := EReal.coe_lt_coe_iff.mp hlt'
    have hst := hstar ((x : ℂ) + (w.im : ℂ) * I) hx (w.re - x) (by linarith)
    have heq : ((x : ℂ) + (w.im : ℂ) * I) + ((w.re - x : ℝ) : ℂ) = w := by
      apply Complex.ext <;> simp
    rwa [heq] at hst

/-- Exact reconstruction `Ω = domainOfDefiningFun (koenigsImRange Ω) (definingFun Ω)` for any
Koenigs domain `Ω`. -/
theorem IsKoenigsDomain.eq_domainOfDefiningFun {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω) :
    Ω = domainOfDefiningFun (koenigsImRange Ω) (definingFun Ω) := by
  ext w; exact hΩ.mem_iff_definingFun_lt

/-- **Upper semicontinuity of `definingFun Ω`** on `koenigsImRange Ω` for any open set `Ω ⊆ ℂ`
(and in particular for any Koenigs domain `Ω`). -/
theorem upperSemicontinuousOn_definingFun_of_isOpen {Ω : Set ℂ} (hΩo : IsOpen Ω) :
    UpperSemicontinuousOn (definingFun Ω) (koenigsImRange Ω) := by
  intro y₀ hy₀ c hc
  rw [gt_iff_lt, definingFun_def, sInf_lt_iff] at hc
  obtain ⟨_, ⟨x, hx, rfl⟩, hxc⟩ := hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩo ((x : ℂ) + (y₀ : ℂ) * I) hx
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y₀ hr)] with y hy
  refine lt_of_le_of_lt ?_ hxc
  rw [definingFun_def]
  refine sInf_le ⟨x, hball ?_, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ((x : ℂ) + (y : ℂ) * I) - ((x : ℂ) + (y₀ : ℂ) * I) =
      ((y - y₀ : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hdiff, norm_mul, norm_I, mul_one, Complex.norm_real]
  simpa [Real.dist_eq] using hy

/-- Upper semicontinuity of `definingFun Ω` on `koenigsImRange Ω` for any Koenigs domain `Ω`. -/
theorem IsKoenigsDomain.upperSemicontinuousOn_definingFun {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω) :
    UpperSemicontinuousOn (definingFun Ω) (koenigsImRange Ω) :=
  upperSemicontinuousOn_definingFun_of_isOpen (isKoenigsDomain_iff.mp hΩ).1

/-- For any Koenigs domain `Ω`, it is not the case that `koenigsImRange Ω = univ` and
`definingFun Ω ≡ ⊥` (since `Ω ≠ univ`). -/
theorem IsKoenigsDomain.not_univ_and_definingFun_eq_bot {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω) :
    ¬ (koenigsImRange Ω = univ ∧ ∀ y : ℝ, definingFun Ω y = ⊥) := by
  rintro ⟨huniv, hbot⟩
  refine (isKoenigsDomain_iff.mp hΩ).2.2.2.1 (eq_univ_of_forall fun w ↦ ?_)
  rw [hΩ.mem_iff_definingFun_lt]
  exact ⟨huniv ▸ mem_univ w.im, by rw [hbot w.im]; exact EReal.bot_lt_coe w.re⟩

/-! ### Converse: Epigraph of an USC defining function is a Koenigs domain -/

private lemma isConnected_domainOfDefiningFun {Iset : Set ℝ} {ψ : ℝ → EReal}
    (hIo : IsOpen Iset) (hIord : OrdConnected Iset)
    (hψ_usc : UpperSemicontinuousOn ψ Iset) (hψ_lt_top : ∀ y ∈ Iset, ψ y < ⊤)
    (hΩ_ne : (domainOfDefiningFun Iset ψ).Nonempty)
    (hstar : ∀ w ∈ domainOfDefiningFun Iset ψ, ∀ t : ℝ, 0 ≤ t →
      w + (t : ℂ) ∈ domainOfDefiningFun Iset ψ) :
    IsConnected (domainOfDefiningFun Iset ψ) := by
  set Ω := domainOfDefiningFun Iset ψ
  refine ⟨hΩ_ne, fun U V hUo hVo hcov ⟨w₁, hw₁Ω, hw₁U⟩ ⟨w₂, hw₂Ω, hw₂V⟩ ↦ ?_⟩
  have hsub_uIcc : uIcc w₁.im w₂.im ⊆ Iset := hIord.uIcc_subset hw₁Ω.1 hw₂Ω.1
  have hbdd_M : ∃ M : ℝ, ∀ y ∈ uIcc w₁.im w₂.im, ψ y < (M : EReal) := by
    have hcov_M : uIcc w₁.im w₂.im ⊆ ⋃ n : ℕ, Iset ∩ {y : ℝ | ψ y < ((n : ℝ) : EReal)} := by
      intro y hy
      have hlt := hψ_lt_top y (hsub_uIcc hy)
      induction h : ψ y using EReal.rec with
      | bot => exact mem_iUnion.mpr ⟨0, hsub_uIcc hy, by simp [h]⟩
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt r
        exact mem_iUnion.mpr ⟨n, hsub_uIcc hy,
          by simp only [Set.mem_ofPred_eq, h]; exact EReal.coe_lt_coe_iff.mpr hn⟩
      | top => exfalso; rw [h] at hlt; exact lt_irrefl ⊤ hlt
    have hopen_n : ∀ n : ℕ, IsOpen (Iset ∩ {y : ℝ | ψ y < ((n : ℝ) : EReal)}) := fun n ↦ by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hyI, hyn⟩
      have husc := hψ_usc y hyI ((n : ℝ) : EReal) hyn
      exact inter_mem (hIo.mem_nhds hyI) ((eventually_nhdsWithin_iff.mp husc).mp
        (eventually_of_mem (hIo.mem_nhds hyI) fun z hz h ↦ h hz))
    obtain ⟨F, hF⟩ := isCompact_uIcc.elim_finite_subcover _ hopen_n hcov_M
    refine ⟨((F.sup id : ℕ) : ℝ), fun y hy ↦ ?_⟩
    obtain ⟨n, hnF, hyn⟩ := mem_iUnion₂.mp (hF hy)
    exact hyn.2.trans_le
      (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Finset.le_sup (f := id) hnF)))
  obtain ⟨M, hM⟩ := hbdd_M
  set X : ℝ := max (max w₁.re w₂.re) M + 1
  set S₁ : Set ℂ := (fun s : ℝ ↦ w₁ + ((s * (X - w₁.re) : ℝ) : ℂ)) '' Icc 0 1
  set S₂ : Set ℂ :=
    (fun s : ℝ ↦ (X : ℂ) + (((1 - s) * w₁.im + s * w₂.im : ℝ) : ℂ) * I) '' Icc 0 1
  set S₃ : Set ℂ := (fun s : ℝ ↦ w₂ + ((s * (X - w₂.re) : ℝ) : ℂ)) '' Icc 0 1
  have hS₁_pre : IsPreconnected S₁ := isPreconnected_Icc.image _ (by fun_prop)
  have hS₂_pre : IsPreconnected S₂ := isPreconnected_Icc.image _ (by fun_prop)
  have hS₃_pre : IsPreconnected S₃ := isPreconnected_Icc.image _ (by fun_prop)
  have hX_w₁ : (X : ℂ) + (w₁.im : ℂ) * I ∈ S₁ ∩ S₂ := by
    refine ⟨⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
    apply Complex.ext <;> simp
  have hX_w₂ : (X : ℂ) + (w₂.im : ℂ) * I ∈ (S₁ ∪ S₂) ∩ S₃ := by
    refine ⟨Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩
    apply Complex.ext <;> simp
  have hS_pre : IsPreconnected ((S₁ ∪ S₂) ∪ S₃) :=
    (hS₁_pre.union' ⟨_, hX_w₁⟩ hS₂_pre).union' ⟨_, hX_w₂⟩ hS₃_pre
  have hS_sub : (S₁ ∪ S₂) ∪ S₃ ⊆ Ω := by
    rintro u ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · refine hstar w₁ hw₁Ω (s * (X - w₁.re)) (mul_nonneg hs.1 ?_)
      have : w₁.re ≤ X := by
        dsimp [X]; linarith [le_max_left w₁.re w₂.re, le_max_left (max w₁.re w₂.re) M]
      linarith
    · have hy_mem : (1 - s) * w₁.im + s * w₂.im ∈ uIcc w₁.im w₂.im := by
        rcases le_total w₁.im w₂.im with hle | hge
        · rw [uIcc_of_le hle]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
        · rw [uIcc_of_ge hge]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      refine ⟨by simpa using hsub_uIcc hy_mem, ?_⟩
      have hltM := hM _ hy_mem
      have hMX : M < X := by dsimp [X]; linarith [le_max_right (max w₁.re w₂.re) M]
      simpa using hltM.trans (EReal.coe_lt_coe_iff.mpr hMX)
    · refine hstar w₂ hw₂Ω (s * (X - w₂.re)) (mul_nonneg hs.1 ?_)
      have : w₂.re ≤ X := by
        dsimp [X]; linarith [le_max_right w₁.re w₂.re, le_max_left (max w₁.re w₂.re) M]
      linarith
  have hw₁S : w₁ ∈ (S₁ ∪ S₂) ∪ S₃ := Or.inl (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  have hw₂S : w₂ ∈ (S₁ ∪ S₂) ∪ S₃ := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  obtain ⟨u, huS, huUV⟩ :=
    hS_pre U V hUo hVo (hS_sub.trans hcov) ⟨w₁, hw₁S, hw₁U⟩ ⟨w₂, hw₂S, hw₂V⟩
  exact ⟨u, hS_sub huS, huUV⟩

/-- **Defining-function converse**: if `Iset ⊆ ℝ` is open, nonempty, and order-connected, and
`ψ : ℝ → EReal` is upper semicontinuous on `Iset` with `ψ y < ⊤` on `Iset` and
`¬ (Iset = univ ∧ ∀ y, ψ y = ⊥)`, then `domainOfDefiningFun Iset ψ` is a Koenigs domain whose
imaginary range is `Iset` and whose defining function agrees with `ψ` on `Iset`. -/
theorem isKoenigsDomain_domainOfDefiningFun {Iset : Set ℝ} {ψ : ℝ → EReal}
    (hIo : IsOpen Iset) (hIne : Iset.Nonempty) (hIord : OrdConnected Iset)
    (hψ_usc : UpperSemicontinuousOn ψ Iset) (hψ_lt_top : ∀ y ∈ Iset, ψ y < ⊤)
    (hψ_not_all_bot : ¬ (Iset = univ ∧ ∀ y : ℝ, ψ y = ⊥)) :
    IsKoenigsDomain (domainOfDefiningFun Iset ψ) ∧
      koenigsImRange (domainOfDefiningFun Iset ψ) = Iset ∧
      EqOn (definingFun (domainOfDefiningFun Iset ψ)) ψ Iset := by
  set Ω := domainOfDefiningFun Iset ψ
  -- 1. Openness of `Ω`: if `w₀ ∈ Ω`, pick `c : ℝ` with `ψ w₀.im < c < w₀.re`!
  have hΩo : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro w₀ hw₀
    obtain ⟨hy₀, hlt₀⟩ := hw₀
    obtain ⟨c, hψc, hcw₀_ereal⟩ := EReal.exists_between_coe_real hlt₀
    have hcw₀ : c < w₀.re := EReal.coe_lt_coe_iff.mp hcw₀_ereal
    have husc := hψ_usc w₀.im hy₀ (c : EReal) hψc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp husc)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hIo w₀.im hy₀
    set r : ℝ := min (min δ₁ δ₂) (w₀.re - c)
    have hr_pos : 0 < r := lt_min (lt_min hδ₁_pos hδ₂_pos) (sub_pos.mpr hcw₀)
    refine mem_of_superset (Metric.ball_mem_nhds w₀ hr_pos) fun w hw ↦ ?_
    have hw_dist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have him_dist : dist w.im w₀.im < r := by
      rw [Real.dist_eq]
      exact (Complex.abs_im_le_norm (w - w₀)).trans_lt (by simpa using hw_dist)
    have hre_dist : |w.re - w₀.re| < r :=
      (Complex.abs_re_le_norm (w - w₀)).trans_lt (by simpa using hw_dist)
    have hyI : w.im ∈ Iset :=
      hδ₂ (him_dist.trans_le (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hψw : ψ w.im < (c : EReal) :=
      hδ₁ (him_dist.trans_le (le_trans (min_le_left _ _) (min_le_left _ _))) hyI
    have hcw : c < w.re := by
      have : r ≤ w₀.re - c := min_le_right _ _
      linarith [(abs_lt.mp hre_dist).1]
    exact ⟨hyI, hψw.trans (EReal.coe_lt_coe_iff.mpr hcw)⟩
  have him_eq : koenigsImRange Ω = Iset := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw.1
    · intro hy
      have hlt := hψ_lt_top y hy
      obtain ⟨x, hx⟩ : ∃ x : ℝ, ψ y < (x : EReal) := by
        induction h : ψ y using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
        | top => exfalso; rw [h] at hlt; exact lt_irrefl ⊤ hlt
      exact ⟨(x : ℂ) + (y : ℂ) * I, ⟨by simpa using hy, by simpa using hx⟩, by simp⟩
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hIne
    obtain ⟨w₀, hw₀, _⟩ := him_eq.symm ▸ hy₀
    exact ⟨w₀, hw₀⟩
  have hstar : ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω := fun w hw t ht ↦ by
    have him_wt : (w + (t : ℂ)).im = w.im := by simp
    refine ⟨him_wt.symm ▸ hw.1, ?_⟩
    rw [him_wt]
    refine hw.2.trans_le ?_
    simp only [add_re, ofReal_re, EReal.coe_le_coe_iff]
    linarith
  have hΩ_prop : Ω ≠ univ := by
    intro huniv
    apply hψ_not_all_bot
    have hI_univ : Iset = univ := by
      rw [← him_eq, huniv]
      exact eq_univ_of_forall fun y ↦ ⟨(y : ℂ) * I, mem_univ _, by simp⟩
    refine ⟨hI_univ, fun y ↦ ?_⟩
    have hall : ∀ x : ℝ, ψ y < (x : EReal) := fun x ↦ by
      have hmem : (x : ℂ) + (y : ℂ) * I ∈ Ω := huniv ▸ mem_univ _
      simpa using hmem.2
    induction h : ψ y using EReal.rec with
    | bot => rfl
    | coe r => exfalso; have := hall r; rw [h] at this; exact lt_irrefl _ this
    | top => exfalso; have := hall 0; rw [h] at this; exact not_top_lt this
  have hΩ_conn : IsConnected Ω :=
    isConnected_domainOfDefiningFun hIo hIord hψ_usc hψ_lt_top hΩ_ne hstar
  -- 6. No holes (`filledHull Ω ⊆ Ω`): every `z ∉ Ω` lies on the unbounded ray `z - [0, ∞) ⊆ Ωᶜ`!
  have hΩ_sc : IsSimplyConnected Ω := by
    refine TauCeti.isSimplyConnected_of_filledHull_subset hΩo hΩ_conn fun z hz ↦ ?_
    by_contra hzΩ
    -- Consider the left horizontal ray `R = (fun t : ℝ ↦ z - (t : ℂ)) '' Ici 0`
    let R : Set ℂ := (fun t : ℝ ↦ z - (t : ℂ)) '' Ici 0
    have hR_pre : IsPreconnected R := isPreconnected_Ici.image _ (by fun_prop)
    have hR_compl : R ⊆ Ωᶜ := by
      rintro _ ⟨t, ht : 0 ≤ t, rfl⟩ hmem
      exact hzΩ (by simpa using hstar (z - (t : ℂ)) hmem t ht)
    have hzR : z ∈ R := ⟨0, le_rfl, by simp⟩
    have hR_sub_comp : R ⊆ connectedComponentIn Ωᶜ z :=
      hR_pre.subset_connectedComponentIn hzR hR_compl
    have hbdd_comp : IsBounded (connectedComponentIn Ωᶜ z) := TauCeti.mem_filledHull_iff.mp hz
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hbdd_comp.subset hR_sub_comp)
    set t₀ : ℝ := max (C + ‖z‖ + 1) 0
    have ht₀_R : z - (t₀ : ℂ) ∈ R := ⟨t₀, le_max_right _ _, rfl⟩
    have hle := hC (z - (t₀ : ℂ)) ht₀_R
    have hge : t₀ - ‖z‖ ≤ ‖z - (t₀ : ℂ)‖ := by
      have := norm_sub_norm_le (t₀ : ℂ) z
      rw [norm_sub_rev] at this
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)] at this
      exact this
    have : C + ‖z‖ + 1 ≤ t₀ := le_max_left _ _
    linarith
  have hdef_eq : EqOn (definingFun Ω) ψ Iset := by
    intro y hy
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      have hlt_top := hψ_lt_top y hy
      obtain ⟨x, hxψ, hxc⟩ : ∃ x : ℝ, ψ y < (x : EReal) ∧ (x : EReal) ≤ c := by
        induction c using EReal.rec with
        | bot => exfalso; exact not_lt_bot hc
        | coe r => exact ⟨r, hc, le_rfl⟩
        | top =>
          induction h : ψ y using EReal.rec with
          | bot => exact ⟨0, EReal.bot_lt_coe 0, le_top⟩
          | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (by linarith), le_top⟩
          | top => exfalso; rw [h] at hlt_top; exact lt_irrefl ⊤ hlt_top
      rw [definingFun_def]
      refine (sInf_le ?_).trans hxc
      refine Set.mem_image_of_mem (fun u : ℝ ↦ (u : EReal)) ?_
      rw [Set.mem_ofPred_eq, mem_domainOfDefiningFun_iff]
      exact ⟨by simpa using hy, by simpa using hxψ⟩
    · rw [definingFun_def]
      refine le_sInf ?_
      rintro _ ⟨x, hxΩ, rfl⟩
      exact (by simpa using hxΩ.2 : ψ y < (x : EReal)).le
  exact ⟨isKoenigsDomain_iff.mpr ⟨hΩo, hΩ_ne, hΩ_sc, hΩ_prop, hstar⟩, him_eq, hdef_eq⟩

/-! ### Witnesses -/

/-- Witness for `Complex.definingFun`: on the right half-plane `{w : ℂ | 0 < w.re}`,
`definingFun {w : ℂ | 0 < w.re} y = 0` for every `y : ℝ`. -/
theorem definingFun_rightHalfPlane (y : ℝ) :
    definingFun {w : ℂ | 0 < w.re} y = 0 := by
  have h1 := isKoenigsDomain_domainOfDefiningFun (Iset := univ) (ψ := fun _ ↦ (0 : EReal))
    isOpen_univ univ_nonempty ordConnected_univ
    (continuousOn_const.upperSemicontinuousOn)
    (fun _ _ ↦ EReal.coe_lt_top 0)
    (fun h ↦ by have := h.2 0; norm_num at this)
  have hdom : domainOfDefiningFun univ (fun _ ↦ (0 : EReal)) = {w : ℂ | 0 < w.re} := by
    ext w; simp [domainOfDefiningFun_def]
  simpa [hdom] using h1.2.2 (mem_univ y)

end Complex
