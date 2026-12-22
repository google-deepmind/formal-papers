module

public import PaperLib.Probability.EmpiricalProcess.PseudoDimension
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Prod

/-!
# $L^p(\nu)$ Covering and Packing Numbers and Haussler's Bound

$L^p(\nu)$ norms and pseudometrics, internal $L^p(\nu)$ covering and packing numbers with
empirical specializations and `MeasureTheory.Lp` metric bridges, the packing–covering sandwich
$M(2\varepsilon) \le N(\varepsilon) \le M(\varepsilon)$, and Haussler's (1992) $L^1(\nu)$
packing and covering bounds via pseudo-dimension.

## Main declarations

- `ProbabilityTheory.lpNorm`, `ProbabilityTheory.lpDist`, `ProbabilityTheory.lpDist_triangle`,
  `ProbabilityTheory.lpDist_le_sup`, `ProbabilityTheory.lpDist_empiricalMeasureOfFintype`.
- `ProbabilityTheory.IsLpSeparated`, `ProbabilityTheory.internalLpCoveringNumber`,
  `ProbabilityTheory.lpPackingNumber`, `ProbabilityTheory.empiricalLpCoveringNumber`,
  `ProbabilityTheory.empiricalLpPackingNumber`,
  `ProbabilityTheory.internalLpCoveringNumber_one_le_uniformLinfCoveringNumber`.
- `ProbabilityTheory.lpPackingNumber_two_mul_le_internalLpCoveringNumber`,
  `ProbabilityTheory.internalLpCoveringNumber_le_lpPackingNumber`,
  `ProbabilityTheory.internalLpCoveringNumber_subset_le`.
- `ProbabilityTheory.HasPseudoDimLe.lpPackingNumber_two_mul_le`,
  `ProbabilityTheory.HasPseudoDimLe.internalLpCoveringNumber_one_le`.

## References

* Shao-Bo Lin, Kaidong Wang, Yao Wang, Ding-Xuan Zhou, *Universal Consistency of Deep
  Convolutional Neural Networks*, arXiv:2106.12498 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. $L^p(\nu)$ Norms and Pseudometrics on Functions -/

section LpNormAndDist
variable {α : Type*} [MeasurableSpace α]

/-- Real-valued $L^p(\nu)$ seminorm $\|f\|_{L^p(\nu)} := (\int |f|^p\,\mathrm{d}\nu)^{1/p}$. -/
@[expose] def lpNorm (p : ℝ) (ν : Measure α) (f : α → ℝ) : ℝ :=
  (∫ a, |f a| ^ p ∂ν) ^ (1 / p)

/-- Definitional expansion of `lpNorm`. -/
lemma lpNorm_def (p : ℝ) (ν : Measure α) (f : α → ℝ) :
    lpNorm p ν f = (∫ a, |f a| ^ p ∂ν) ^ (1 / p) := rfl

/-- Real-valued $L^p(\nu)$ pseudometric $d_{L^p(\nu)}(f, g) := \|f - g\|_{L^p(\nu)}$. -/
@[expose] def lpDist (p : ℝ) (ν : Measure α) (f g : α → ℝ) : ℝ := lpNorm p ν (f - g)

/-- Definitional expansion of `lpDist`. -/
lemma lpDist_def (p : ℝ) (ν : Measure α) (f g : α → ℝ) : lpDist p ν f g = lpNorm p ν (f - g) := rfl

/-- Nonnegativity of `lpNorm`. -/
theorem lpNorm_nonneg (p : ℝ) (ν : Measure α) (f : α → ℝ) : 0 ≤ lpNorm p ν f :=
  Real.rpow_nonneg (integral_nonneg fun a ↦ Real.rpow_nonneg (abs_nonneg (f a)) p) _

/-- Nonnegativity of `lpDist`. -/
theorem lpDist_nonneg (p : ℝ) (ν : Measure α) (f g : α → ℝ) : 0 ≤ lpDist p ν f g :=
  lpNorm_nonneg p ν (f - g)
/-- For $p \ne 0$, `lpNorm p ν 0 = 0`. -/
@[simp] theorem lpNorm_zero {p : ℝ} (hp : p ≠ 0) (ν : Measure α) :
    lpNorm p ν (0 : α → ℝ) = 0 := by
  rw [lpNorm_def]; simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hp, integral_zero, one_div]
  exact Real.zero_rpow (inv_ne_zero hp)
/-- For $p \ne 0$, self-distance vanishes under `lpDist`. -/
@[simp] theorem lpDist_self {p : ℝ} (hp : p ≠ 0) (ν : Measure α) (f : α → ℝ) :
    lpDist p ν f f = 0 := by rw [lpDist_def, sub_self, lpNorm_zero hp]
/-- For $p \ne 0$, `lpNorm` vanishes under the zero measure. -/
theorem lpNorm_measure_zero {p : ℝ} (hp : p ≠ 0) (f : α → ℝ) :
    lpNorm p (0 : Measure α) f = 0 := by
  rw [lpNorm_def, integral_zero_measure, Real.zero_rpow (one_div_ne_zero hp)]
/-- For $p \ne 0$, `lpDist` vanishes under the zero measure. -/
theorem lpDist_measure_zero {p : ℝ} (hp : p ≠ 0) (f g : α → ℝ) :
    lpDist p (0 : Measure α) f g = 0 := lpNorm_measure_zero hp (f - g)
/-- Negation invariance of `lpNorm`. -/
theorem lpNorm_neg (p : ℝ) (ν : Measure α) (f : α → ℝ) : lpNorm p ν (-f) = lpNorm p ν f := by
  simp [lpNorm_def]
/-- Symmetry of `lpDist`. -/
theorem lpDist_comm (p : ℝ) (ν : Measure α) (f g : α → ℝ) :
    lpDist p ν f g = lpDist p ν g f := by
  rw [lpDist_def, lpDist_def, ← lpNorm_neg p ν (f - g), neg_sub]
/-- Exact integral formula `lpNorm 1 ν f = ∫ a, |f a| ∂ν`. -/
theorem lpNorm_one_eq_integral_abs (ν : Measure α) (f : α → ℝ) :
    lpNorm 1 ν f = ∫ a, |f a| ∂ν := by simp [lpNorm_def]
/-- Exact integral formula `lpDist 1 ν f g = ∫ a, |f a - g a| ∂ν`. -/
theorem lpDist_one_eq_integral_abs_sub (ν : Measure α) (f g : α → ℝ) :
    lpDist 1 ν f g = ∫ a, |f a - g a| ∂ν := by simp [lpDist_def, lpNorm_def]
/-- Bridge between `lpNorm p ν f` and `MeasureTheory.eLpNorm` for $p > 0$. -/
theorem lpNorm_eq_toReal_eLpNorm {p : ℝ} (hp : 0 < p) {ν : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    lpNorm p ν f = (MeasureTheory.eLpNorm f (ENNReal.ofReal p) ν).toReal := by
  rw [lpNorm_def, MeasureTheory.toReal_eLpNorm,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, one_div]; rfl
/-- Bridge between `lpDist p ν f g` and metric distance in `MeasureTheory.Lp`. -/
theorem lpDist_eq_dist_toLp {p : ℝ} (hp : 0 < p) {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) ν) (hg : MemLp g (ENNReal.ofReal p) ν) :
    lpDist p ν f g = dist (hf.toLp f) (hg.toLp g) := by
  rw [lpDist_def, lpNorm_eq_toReal_eLpNorm hp (hf.sub hg).aestronglyMeasurable,
    ← MeasureTheory.Lp.edist_toLp_toLp f g hf hg, MeasureTheory.Lp.dist_edist]
/-- Minkowski triangle inequality for `lpNorm` ($p \ge 1$, `MemLp`). -/
theorem lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) ν) (hg : MemLp g (ENNReal.ofReal p) ν) :
    lpNorm p ν (f + g) ≤ lpNorm p ν f + lpNorm p ν g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [lpNorm_eq_toReal_eLpNorm hp0 (hf.add hg).aestronglyMeasurable,
    lpNorm_eq_toReal_eLpNorm hp0 hf.aestronglyMeasurable,
    lpNorm_eq_toReal_eLpNorm hp0 hg.aestronglyMeasurable,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (MeasureTheory.eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp))
/-- Triangle inequality for `lpDist` ($p \ge 1$, `MemLp`). -/
theorem lpDist_triangle {p : ℝ} (hp : 1 ≤ p) {ν : Measure α} {f g h : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) ν) (hg : MemLp g (ENNReal.ofReal p) ν)
    (hh : MemLp h (ENNReal.ofReal p) ν) :
    lpDist p ν f h ≤ lpDist p ν f g + lpDist p ν g h := by
  rw [lpDist_def, lpDist_def, lpDist_def, show f - h = (f - g) + (g - h) by ext a; simp]
  exact lpNorm_add_le hp (hf.sub hg) (hg.sub hh)
/-- Uniform pointwise difference bound implies `lpDist p ν f g ≤ C` on a probability space
($p > 0$). -/
theorem lpDist_le_of_abs_sub_le {p : ℝ} (hp : 0 < p) {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ a, |f a - g a| ≤ C) : lpDist p ν f g ≤ C := by
  have hmeas : Measurable fun a ↦ |f a - g a| ^ p := by fun_prop
  have hint : Integrable (fun a ↦ |f a - g a| ^ p) ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable (C ^ p) (ae_of_all ν fun a ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hfg a) hp.le)
  have hle : ∫ a, |f a - g a| ^ p ∂ν ≤ C ^ p :=
    (integral_mono hint (integrable_const (C ^ p)) fun a ↦
      Real.rpow_le_rpow (abs_nonneg _) (hfg a) hp.le).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [lpDist_def, lpNorm_def]
  exact (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hle
    (one_div_nonneg.mpr hp.le)).trans_eq (by rw [one_div]; exact Real.rpow_rpow_inv hC hp.ne')
/-- Supremum domination `lpDist p ν f g ≤ ⨆ a, |f a - g a|` for bounded measurable functions on a
probability space ($p > 0$). -/
theorem lpDist_le_sup {p : ℝ} (hp : 0 < p) {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hbdd : BddAbove (Set.range fun a ↦ |f a - g a|)) :
    lpDist p ν f g ≤ ⨆ a, |f a - g a| := by
  have hne : Nonempty α := by
    by_contra hemp
    have h1 : ν Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp), measure_empty] at h1
    exact one_ne_zero h1.symm
  obtain ⟨a₀⟩ := hne
  exact lpDist_le_of_abs_sub_le hp hf hg ((abs_nonneg _).trans (le_ciSup hbdd a₀)) (le_ciSup hbdd)
/-- Explicit finite-average formula for `lpDist` against
`TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem lpDist_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ] (p : ℝ)
    (x : κ → α) {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    lpDist p (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) f g =
      (((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |f (x i) - g (x i)| ^ p) ^ (1 / p) := by
  have hsm : StronglyMeasurable fun a ↦ |f a - g a| ^ p := by fun_prop
  simp only [lpDist_def, lpNorm_def, Pi.sub_apply]
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, smul_eq_mul]
/-- Every measurable function belongs to `MemLp f q` under `empiricalMeasureOfFintype`. -/
theorem memLp_empiricalMeasureOfFintype {κ : Type*} [Fintype κ] [Nonempty κ] (x : κ → α)
    (q : ℝ≥0∞) {f : α → ℝ} (hf : Measurable f) :
    MemLp f q (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : κ ↦ |f (x i)|
  refine MemLp.of_bound hf.aestronglyMeasurable B ?_
  have hm : MeasurableSet {a : α | ‖f a‖ ≤ B} := measurableSet_le hf.norm measurable_const
  rw [ae_iff, show {a : α | ¬ ‖f a‖ ≤ B} = {a : α | ‖f a‖ ≤ B}ᶜ from rfl,
    TauCeti.Probability.empiricalMeasureOfFintype_apply hm.compl]
  exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ by
    have hle : |f (x i)| ≤ B := Finset.le_sup' (fun j : κ ↦ |f (x j)|) (Finset.mem_univ i)
    simp [hle])
end LpNormAndDist

/-! ### 2. $L^p(\nu)$ Separation, Covering Numbers, Packing Numbers, and Bridges -/

section CoveringAndPacking
variable {α : Type*} [MeasurableSpace α]

/-- Non-strict $\varepsilon$-separation in $L^p(\nu)$: distinct $f, g \in S$ satisfy
$\varepsilon \le d_{L^p(\nu)}(f, g)$. -/
@[expose] def IsLpSeparated (p : ℝ) (ν : Measure α) (ε : ℝ) (S : Set (α → ℝ)) : Prop :=
  S.Pairwise fun f g ↦ ε ≤ lpDist p ν f g
/-- Definitional expansion of `IsLpSeparated`. -/
lemma isLpSeparated_def (p : ℝ) (ν : Measure α) (ε : ℝ) (S : Set (α → ℝ)) :
    IsLpSeparated p ν ε S = (S.Pairwise fun f g ↦ ε ≤ lpDist p ν f g) := rfl
@[simp, grind =] theorem isLpSeparated_iff {p : ℝ} {ν : Measure α} {ε : ℝ} {S : Set (α → ℝ)} :
    IsLpSeparated p ν ε S ↔ ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ε ≤ lpDist p ν f g := Iff.rfl
theorem isLpSeparated_empty (p : ℝ) (ν : Measure α) (ε : ℝ) :
    IsLpSeparated p ν ε (∅ : Set (α → ℝ)) := pairwise_empty _
theorem isLpSeparated_singleton (p : ℝ) (ν : Measure α) (ε : ℝ) (f : α → ℝ) :
    IsLpSeparated p ν ε ({f} : Set (α → ℝ)) := pairwise_singleton _ _
/-- Passing to a subset preserves `IsLpSeparated`. -/
theorem IsLpSeparated.mono_set {p : ℝ} {ν : Measure α} {ε : ℝ} {S T : Set (α → ℝ)}
    (hsub : S ⊆ T) (hT : IsLpSeparated p ν ε T) : IsLpSeparated p ν ε S := hT.mono hsub
/-- Decreasing the separation radius preserves `IsLpSeparated`. -/
theorem IsLpSeparated.anti_eps {p : ℝ} {ν : Measure α} {ε₁ ε₂ : ℝ} {S : Set (α → ℝ)}
    (hε : ε₁ ≤ ε₂) (hS : IsLpSeparated p ν ε₂ S) : IsLpSeparated p ν ε₁ S :=
  fun _ hf _ hg hne ↦ hε.trans (hS hf hg hne)

/-- Internal $L^p(\nu)$ covering number $N(\varepsilon, \mathcal{F}, L^p(\nu)) \in
\mathbb{N}_\infty$: minimal cardinality of a finite $C \subseteq \mathcal{F}$ with
$\forall f \in \mathcal{F},\,\exists g \in C,\,d_{L^p(\nu)}(f, g) < \varepsilon$. -/
@[expose] def internalLpCoveringNumber (p : ℝ) (ν : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    ℕ∞ :=
  ⨅ (C : Finset (α → ℝ)) (_ : (C : Set (α → ℝ)) ⊆ ℱ)
    (_ : ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε), (C.card : ℕ∞)
/-- Definitional expansion of `internalLpCoveringNumber`. -/
lemma internalLpCoveringNumber_def (p : ℝ) (ν : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    internalLpCoveringNumber p ν ε ℱ =
      ⨅ (C : Finset (α → ℝ)) (_ : (C : Set (α → ℝ)) ⊆ ℱ)
        (_ : ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε), (C.card : ℕ∞) := rfl
/-- Every finite internal $L^p(\nu)$ $\varepsilon$-cover bounds `internalLpCoveringNumber`
from above. -/
theorem internalLpCoveringNumber_le_card {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {C : Finset (α → ℝ)} (hC_sub : (C : Set (α → ℝ)) ⊆ ℱ)
    (hC_cov : ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε) : internalLpCoveringNumber p ν ε ℱ ≤ C.card :=
  (iInf₂_le C hC_sub).trans (iInf_le _ hC_cov)
@[simp, grind =] theorem internalLpCoveringNumber_empty (p : ℝ) (ν : Measure α) (ε : ℝ) :
    internalLpCoveringNumber p ν ε (∅ : Set (α → ℝ)) = 0 := by
  refine nonpos_iff_eq_zero.mp ?_
  simpa using internalLpCoveringNumber_le_card (C := ∅) Subset.rfl (by simp)
theorem internalLpCoveringNumber_singleton {p : ℝ} (hp : p ≠ 0) (ν : Measure α) {ε : ℝ} (hε : 0 < ε)
    (f : α → ℝ) : internalLpCoveringNumber p ν ε ({f} : Set (α → ℝ)) = 1 := by
  refine le_antisymm ?_ ?_
  · have hcov : ∀ g ∈ ({f} : Set (α → ℝ)), ∃ c ∈ ({f} : Finset (α → ℝ)), lpDist p ν g c < ε :=
      fun g hg ↦ ⟨f, Finset.mem_singleton_self f, by
        rw [mem_singleton_iff.mp hg, lpDist_self hp]; exact hε⟩
    exact (internalLpCoveringNumber_le_card (C := {f}) (by simp) hcov).trans_eq (by simp)
  · simp only [internalLpCoveringNumber_def, le_iInf_iff]
    intro C _ hC_cov; obtain ⟨g, hgC, _⟩ := hC_cov f rfl
    exact Nat.cast_le.mpr (Finset.one_le_card.mpr ⟨g, hgC⟩)
@[simp] theorem internalLpCoveringNumber_eq_zero_iff {p : ℝ} {ν : Measure α} {ε : ℝ}
    {ℱ : Set (α → ℝ)} : internalLpCoveringNumber p ν ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ internalLpCoveringNumber_empty p ν ε⟩
  by_contra hne; obtain ⟨f, hf⟩ := ne_empty_iff_nonempty.mp hne
  have hone : (1 : ℕ∞) ≤ internalLpCoveringNumber p ν ε ℱ := by
    simp only [internalLpCoveringNumber_def, le_iInf_iff]
    intro C _ hC_cov; obtain ⟨g, hgC, _⟩ := hC_cov f hf
    exact Nat.cast_le.mpr (Finset.one_le_card.mpr ⟨g, hgC⟩)
  exact absurd (hone.trans_eq h0) (by simp)
@[simp] theorem internalLpCoveringNumber_pos_iff {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    0 < internalLpCoveringNumber p ν ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, internalLpCoveringNumber_eq_zero_iff]
  exact ne_empty_iff_nonempty
/-- Antitonicity of `internalLpCoveringNumber` in the covering radius $\varepsilon$. -/
theorem internalLpCoveringNumber_anti_eps {p : ℝ} (ν : Measure α) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) : internalLpCoveringNumber p ν ε₂ ℱ ≤ internalLpCoveringNumber p ν ε₁ ℱ := by
  simp only [internalLpCoveringNumber_def, le_iInf_iff]
  intro C hC_sub hC_cov
  exact internalLpCoveringNumber_le_card hC_sub fun f hf ↦
    let ⟨g, hgC, hdist⟩ := hC_cov f hf; ⟨g, hgC, hdist.trans_le hε⟩
/-- Attainment of a minimal finite internal $L^p(\nu)$ cover whenever
`internalLpCoveringNumber ≠ ⊤`. -/
theorem exists_finset_lpCover_card_eq {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    (h : internalLpCoveringNumber p ν ε ℱ ≠ ⊤) :
    ∃ C : Finset (α → ℝ), (C : Set (α → ℝ)) ⊆ ℱ ∧
      (∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε) ∧
        (C.card : ℕ∞) = internalLpCoveringNumber p ν ε ℱ := by
  have hne : Nonempty {C : Finset (α → ℝ) //
      (C : Set (α → ℝ)) ⊆ ℱ ∧ ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have htop : internalLpCoveringNumber p ν ε ℱ = ⊤ := by
      rw [internalLpCoveringNumber_def, iInf_eq_top]; intro C
      rw [iInf_eq_top]; intro hs
      rw [iInf_eq_top]; intro hc
      exact (hemp.false ⟨C, hs, hc⟩).elim
    exact h htop
  obtain ⟨C, hC⟩ := ENat.exists_eq_iInf (fun C : {C : Finset (α → ℝ) //
      (C : Set (α → ℝ)) ⊆ ℱ ∧ ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε} ↦ (C.val.card : ℕ∞))
  refine ⟨C.val, C.property.1, C.property.2, ?_⟩
  rw [hC, internalLpCoveringNumber_def]; simp_rw [iInf_subtype, iInf_and]

/-- $L^p(\nu)$ packing number $M(\varepsilon, \mathcal{F}, L^p(\nu)) \in \mathbb{N}_\infty$:
supremum of cardinalities of finite $\varepsilon$-separated subsets of $\mathcal{F}$. -/
@[expose] def lpPackingNumber (p : ℝ) (ν : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) : ℕ∞ :=
  ⨆ (S : Finset (α → ℝ)) (_ : (S : Set (α → ℝ)) ⊆ ℱ)
    (_ : IsLpSeparated p ν ε (S : Set (α → ℝ))), (S.card : ℕ∞)
/-- Definitional expansion of `lpPackingNumber`. -/
lemma lpPackingNumber_def (p : ℝ) (ν : Measure α) (ε : ℝ) (ℱ : Set (α → ℝ)) :
    lpPackingNumber p ν ε ℱ =
      ⨆ (S : Finset (α → ℝ)) (_ : (S : Set (α → ℝ)) ⊆ ℱ)
        (_ : IsLpSeparated p ν ε (S : Set (α → ℝ))), (S.card : ℕ∞) := rfl
/-- Every finite $\varepsilon$-separated subset $S \subseteq \mathcal{F}$ satisfies
`|S| ≤ lpPackingNumber p ν ε ℱ`. -/
theorem card_le_lpPackingNumber {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (hS_sep : IsLpSeparated p ν ε (S : Set (α → ℝ))) :
    (S.card : ℕ∞) ≤ lpPackingNumber p ν ε ℱ :=
  le_iSup₂_of_le S hS_sub (le_iSup_of_le hS_sep le_rfl)
@[simp, grind =] theorem lpPackingNumber_empty (p : ℝ) (ν : Measure α) (ε : ℝ) :
    lpPackingNumber p ν ε (∅ : Set (α → ℝ)) = 0 :=
  le_antisymm (iSup₂_le fun S hS ↦ iSup_le fun _ ↦ by
    simp [Finset.coe_eq_empty.mp (subset_empty_iff.mp hS)]) bot_le
@[simp, grind =] theorem lpPackingNumber_singleton (p : ℝ) (ν : Measure α) (ε : ℝ) (f : α → ℝ) :
    lpPackingNumber p ν ε ({f} : Set (α → ℝ)) = 1 :=
  le_antisymm (iSup₂_le fun _ hS ↦ iSup_le fun _ ↦ Nat.cast_le.mpr <| Finset.card_le_one.mpr
    fun _ ha _ hb ↦ (mem_singleton_iff.mp (hS ha)).trans (mem_singleton_iff.mp (hS hb)).symm)
    (by simpa using card_le_lpPackingNumber (S := {f}) (by simp) (by simp))
@[simp] theorem lpPackingNumber_eq_zero_iff {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    lpPackingNumber p ν ε ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ lpPackingNumber_empty p ν ε⟩
  by_contra hne; obtain ⟨f, hf⟩ := ne_empty_iff_nonempty.mp hne
  have h1 : (1 : ℕ∞) ≤ lpPackingNumber p ν ε ℱ := by
    simpa using card_le_lpPackingNumber (S := {f}) (by simpa) (by simp)
  exact absurd (h1.trans_eq h0) (by simp)
@[simp] theorem lpPackingNumber_pos_iff {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)} :
    0 < lpPackingNumber p ν ε ℱ ↔ ℱ.Nonempty := by
  rw [pos_iff_ne_zero, ne_eq, lpPackingNumber_eq_zero_iff]
  exact ne_empty_iff_nonempty
/-- Monotonicity of `lpPackingNumber` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem lpPackingNumber_mono_set {p : ℝ} (ν : Measure α) (ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)}
    (hsub : ℱ ⊆ 𝒢) : lpPackingNumber p ν ε ℱ ≤ lpPackingNumber p ν ε 𝒢 :=
  iSup₂_le fun _ hS ↦ iSup_le fun hsep ↦ card_le_lpPackingNumber (hS.trans hsub) hsep
/-- Antitonicity of `lpPackingNumber` in the separation radius $\varepsilon$. -/
theorem lpPackingNumber_anti_eps {p : ℝ} (ν : Measure α) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) : lpPackingNumber p ν ε₂ ℱ ≤ lpPackingNumber p ν ε₁ ℱ :=
  iSup₂_le fun _ hS ↦ iSup_le fun hsep ↦ card_le_lpPackingNumber hS (hsep.anti_eps hε)
/-- Attainment of a maximal finite $\varepsilon$-separated subset whenever
`lpPackingNumber ≠ ⊤`. -/
theorem exists_finset_isLpSeparated_card_eq {p : ℝ} {ν : Measure α} {ε : ℝ} {ℱ : Set (α → ℝ)}
    (h : lpPackingNumber p ν ε ℱ ≠ ⊤) :
    ∃ S : Finset (α → ℝ), (S : Set (α → ℝ)) ⊆ ℱ ∧
      IsLpSeparated p ν ε (S : Set (α → ℝ)) ∧ (S.card : ℕ∞) = lpPackingNumber p ν ε ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · exact ⟨∅, by simp, by simp, by simp⟩
  have hne : Nonempty {S : Finset (α → ℝ) //
      (S : Set (α → ℝ)) ⊆ ℱ ∧ IsLpSeparated p ν ε (S : Set (α → ℝ))} :=
    ⟨⟨∅, by simp, by simp⟩⟩
  have hlt : ⨆ S : {S : Finset (α → ℝ) //
      (S : Set (α → ℝ)) ⊆ ℱ ∧ IsLpSeparated p ν ε (S : Set (α → ℝ))}, (S.val.card : ℕ∞) < ⊤ := by
    rw [iSup_subtype, lpPackingNumber_def] at *; simpa [iSup_and] using h.lt_top
  obtain ⟨S, hS⟩ := ENat.exists_eq_iSup_of_lt_top hlt
  refine ⟨S.val, S.property.1, S.property.2, ?_⟩
  rw [hS, lpPackingNumber_def]; simp_rw [iSup_subtype, iSup_and]

/-- Empirical $L^p$ covering number along a sample $x : \mathrm{Fin}\,m \to \alpha$, using
`TauCeti.Probability.empiricalMeasureOfFintype x` when $0 < m$ and `0` when $m = 0$. -/
@[expose] def empiricalLpCoveringNumber {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    ℕ∞ :=
  internalLpCoveringNumber p (if hm : 0 < m then let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) else 0) ε ℱ
lemma empiricalLpCoveringNumber_def {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    empiricalLpCoveringNumber p ε ℱ x = internalLpCoveringNumber p
      (if hm : 0 < m then let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) else 0) ε ℱ := rfl
/-- Reduction of `empiricalLpCoveringNumber` to `internalLpCoveringNumber` when $0 < m$. -/
theorem empiricalLpCoveringNumber_eq_internalLpCoveringNumber {m : ℕ} (hm : 0 < m) (p ε : ℝ)
    (ℱ : Set (α → ℝ)) (x : Fin m → α) : let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    empiricalLpCoveringNumber p ε ℱ x =
      internalLpCoveringNumber p
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) ε ℱ := by
  intro _; simp [empiricalLpCoveringNumber_def, hm]
@[simp, grind =] theorem empiricalLpCoveringNumber_empty {m : ℕ} (p ε : ℝ) (x : Fin m → α) :
    empiricalLpCoveringNumber p ε (∅ : Set (α → ℝ)) x = 0 := internalLpCoveringNumber_empty _ _ _
/-- A singleton class $\{f\}$ has `empiricalLpCoveringNumber` equal to `1` for $p \ne 0$ and
$\varepsilon > 0$. -/
theorem empiricalLpCoveringNumber_singleton {m : ℕ} {p : ℝ} (hp : p ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (f : α → ℝ) (x : Fin m → α) : empiricalLpCoveringNumber p ε ({f} : Set (α → ℝ)) x = 1 :=
  internalLpCoveringNumber_singleton hp _ hε f
@[simp] theorem empiricalLpCoveringNumber_pos_iff {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin m → α) : 0 < empiricalLpCoveringNumber p ε ℱ x ↔ ℱ.Nonempty :=
  internalLpCoveringNumber_pos_iff
/-- Antitonicity of `empiricalLpCoveringNumber` in $\varepsilon$. -/
theorem empiricalLpCoveringNumber_anti_eps {m : ℕ} (p : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    empiricalLpCoveringNumber p ε₂ ℱ x ≤ empiricalLpCoveringNumber p ε₁ ℱ x :=
  internalLpCoveringNumber_anti_eps _ hε ℱ

/-- Empirical $L^p$ packing number along a sample $x : \mathrm{Fin}\,m \to \alpha$, using
`TauCeti.Probability.empiricalMeasureOfFintype x` when $0 < m$ and `0` when $m = 0$. -/
@[expose] def empiricalLpPackingNumber {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    ℕ∞ :=
  lpPackingNumber p (if hm : 0 < m then let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) else 0) ε ℱ
lemma empiricalLpPackingNumber_def {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    empiricalLpPackingNumber p ε ℱ x = lpPackingNumber p
      (if hm : 0 < m then let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) else 0) ε ℱ := rfl
/-- Reduction of `empiricalLpPackingNumber` to `lpPackingNumber` when $0 < m$. -/
theorem empiricalLpPackingNumber_eq_lpPackingNumber {m : ℕ} (hm : 0 < m) (p ε : ℝ)
    (ℱ : Set (α → ℝ)) (x : Fin m → α) : let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    empiricalLpPackingNumber p ε ℱ x =
      lpPackingNumber p (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) ε ℱ := by
  intro _; simp [empiricalLpPackingNumber_def, hm]
@[simp, grind =] theorem empiricalLpPackingNumber_empty {m : ℕ} (p ε : ℝ) (x : Fin m → α) :
    empiricalLpPackingNumber p ε (∅ : Set (α → ℝ)) x = 0 := lpPackingNumber_empty _ _ _
@[simp, grind =] theorem empiricalLpPackingNumber_singleton {m : ℕ} (p ε : ℝ) (f : α → ℝ)
    (x : Fin m → α) : empiricalLpPackingNumber p ε ({f} : Set (α → ℝ)) x = 1 :=
  lpPackingNumber_singleton _ _ _ _
@[simp] theorem empiricalLpPackingNumber_pos_iff {m : ℕ} (p ε : ℝ) (ℱ : Set (α → ℝ))
    (x : Fin m → α) : 0 < empiricalLpPackingNumber p ε ℱ x ↔ ℱ.Nonempty := lpPackingNumber_pos_iff
/-- Monotonicity of `empiricalLpPackingNumber` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem empiricalLpPackingNumber_mono_set {m : ℕ} (p ε : ℝ) {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢)
    (x : Fin m → α) : empiricalLpPackingNumber p ε ℱ x ≤ empiricalLpPackingNumber p ε 𝒢 x :=
  lpPackingNumber_mono_set _ ε hsub
/-- Antitonicity of `empiricalLpPackingNumber` in $\varepsilon$. -/
theorem empiricalLpPackingNumber_anti_eps {m : ℕ} (p : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    empiricalLpPackingNumber p ε₂ ℱ x ≤ empiricalLpPackingNumber p ε₁ ℱ x :=
  lpPackingNumber_anti_eps _ hε ℱ

/-- Empirical $L^1$ covering numbers are bounded by `uniformLinfCoveringNumber` whenever
$(\varepsilon : \mathbb{R}) < \delta$. -/
theorem internalLpCoveringNumber_one_le_uniformLinfCoveringNumber {m : ℕ} {ℱ : Set (α → ℝ)}
    (hmeas : ∀ f ∈ ℱ, Measurable f) {ε : ℝ≥0} {δ : ℝ} (hεδ : (ε : ℝ) < δ) (x : Fin m → α) :
    empiricalLpCoveringNumber 1 δ ℱ x ≤ uniformLinfCoveringNumber ε ℱ m := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · simp
  refine le_trans ?_ (coveringNumber_evalSet_le_uniformLinfCoveringNumber ε ℱ x)
  rcases eq_top_or_lt_top (Metric.coveringNumber ε (evalSet ℱ x)) with htop | hcov
  · simp [htop]
  obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_enc⟩ := Metric.exists_set_encard_eq_coveringNumber hcov.ne
  let S : Finset (Fin m → ℝ) := hC_fin.toFinset
  have hS_coe : (S : Set (Fin m → ℝ)) = C := hC_fin.coe_toFinset
  have hchoose : ∀ c ∈ S, ∃ g ∈ ℱ, (fun i ↦ g (x i)) = c := fun c hc ↦
    mem_evalSet_iff.mp (hC_sub (hS_coe ▸ Finset.mem_coe.mp hc))
  let G : Finset (α → ℝ) := S.attach.image fun c ↦ (hchoose c.val c.property).choose
  have hG_sub : (G : Set (α → ℝ)) ⊆ ℱ := by
    rintro g hg; obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact (hchoose c.val c.property).choose_spec.1
  have hG_cov : ∀ f ∈ ℱ, ∃ g ∈ G, lpDist 1 (if hm : 0 < m then
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) else 0) f g < δ := by
    intro f hf
    obtain ⟨c, hcC, hed⟩ := hC_cov (mem_evalSet_iff.mpr ⟨f, hf, rfl⟩)
    have hcS : c ∈ S := hC_fin.mem_toFinset.mpr hcC
    let g := (hchoose c hcS).choose
    have hg_eval : (fun i ↦ g (x i)) = c := (hchoose c hcS).choose_spec.2
    have hdist_pt : ∀ i : Fin m, |f (x i) - g (x i)| ≤ (ε : ℝ) := fun i ↦ by
      have hdist : dist (fun j ↦ f (x j)) c ≤ (ε : ℝ) := by
        simpa [edist_dist, ENNReal.ofReal_le_iff_le_toReal] using hed
      simpa [Real.dist_eq, ← hg_eval] using ((dist_pi_le_iff ε.coe_nonneg).mp hdist) i
    refine ⟨g, Finset.mem_image.mpr ⟨⟨c, hcS⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    by_cases hm : 0 < m
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; simp only [hm, ↓reduceDIte]
      rw [lpDist_empiricalMeasureOfFintype 1 x (hmeas f hf)
        (hmeas g (hchoose c hcS).choose_spec.1)]
      simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      exact ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdist_pt i)
        (inv_nonneg.mpr hm_pos.le)).trans_eq (by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne'])
        ).trans_lt hεδ
    · simp only [hm, ↓reduceDIte, lpDist_measure_zero one_ne_zero]; exact ε.coe_nonneg.trans_lt hεδ
  rw [empiricalLpCoveringNumber_def, ← hC_enc, ← hS_coe, Set.encard_coe_eq_coe_finsetCard]
  exact (internalLpCoveringNumber_le_card hG_sub hG_cov).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans Finset.card_attach.le))

/-- Positive-sample `internalLpCoveringNumber` comparison with `uniformLinfCoveringNumber`. -/
theorem internalLpCoveringNumber_one_empiricalMeasureOfFintype_le_uniformLinfCoveringNumber
    {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f)
    {ε : ℝ≥0} {δ : ℝ} (hεδ : (ε : ℝ) < δ) (x : Fin m → α) :
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    internalLpCoveringNumber 1 (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) δ ℱ ≤
      uniformLinfCoveringNumber ε ℱ m := by
  intro _; rw [← empiricalLpCoveringNumber_eq_internalLpCoveringNumber hm]
  exact internalLpCoveringNumber_one_le_uniformLinfCoveringNumber hmeas hεδ x

section MetricLpBridge
variable (p : ℝ) {ν : Measure α} {ℱ : Set (α → ℝ)} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Upper comparison: `Metric.coveringNumber` of the `Lp` image is at most
`internalLpCoveringNumber`. -/
theorem metricCoveringNumber_toLp_le_internalLpCoveringNumber
    (hmem : ∀ f ∈ ℱ, MemLp f (ENNReal.ofReal p) ν) (r : ℝ≥0) :
    Metric.coveringNumber r {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν |
      ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f =
        u} ≤ internalLpCoveringNumber p ν (r : ℝ) ℱ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  refine le_iInf₂ fun C hC_sub ↦ le_iInf fun hC_cov ↦ ?_
  let C' : Finset (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν) :=
    C.attach.image fun g ↦ (hmem g.val (hC_sub g.property)).toLp g.val
  have hC'_sub : (C' : Set _) ⊆ {u | ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} := by
    rintro u hu; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact ⟨g.val, hC_sub g.property, rfl⟩
  have hC'_cov : Metric.IsCover r {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν |
      ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} (C' : Set _) := by
    rintro u ⟨f, hf, rfl⟩
    obtain ⟨g, hgC, hdist⟩ := hC_cov f hf
    refine ⟨(hmem g (hC_sub hgC)).toLp g,
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g, hgC⟩, Finset.mem_attach _ _, rfl⟩), ?_⟩
    change edist ((hmem f hf).toLp f) ((hmem g (hC_sub hgC)).toLp g) ≤ r
    rw [MeasureTheory.Lp.edist_dist, ← lpDist_eq_dist_toLp hp0 (hmem f hf) (hmem g (hC_sub hgC)),
      ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hdist.le
  calc Metric.coveringNumber r _ ≤ (C' : Set _).encard :=
        hC'_cov.coveringNumber_le_encard hC'_sub
    _ = (C'.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C'
    _ ≤ (C.card : ℕ∞) := Nat.cast_le.mpr (Finset.card_image_le.trans Finset.card_attach.le)

/-- Lower comparison: `internalLpCoveringNumber` at radius $\varepsilon > r$ is at most
`Metric.coveringNumber r` of the `Lp` image. -/
theorem internalLpCoveringNumber_le_metricCoveringNumber_toLp
    (hmem : ∀ f ∈ ℱ, MemLp f (ENNReal.ofReal p) ν) {r : ℝ≥0} {ε : ℝ} (hrε : (r : ℝ) < ε) :
    internalLpCoveringNumber p ν ε ℱ ≤ Metric.coveringNumber r
      {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν |
        ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  let A : Set (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν) :=
    {u | ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u}
  rcases eq_top_or_lt_top (Metric.coveringNumber r A) with htop | hcov
  · dsimp only [A] at htop; rw [htop]; exact le_top
  obtain ⟨C', hC'_sub, hC'_fin, hC'_cov, hC'_enc⟩ :=
    Metric.exists_set_encard_eq_coveringNumber hcov.ne
  let S' : Finset (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν) := hC'_fin.toFinset
  have hS'_coe : (S' : Set _) = C' := hC'_fin.coe_toFinset
  have hchoose : ∀ u ∈ S', ∃ (g : α → ℝ) (hg : g ∈ ℱ), (hmem g hg).toLp g = u := fun u hu ↦
    hC'_sub (hS'_coe ▸ Finset.mem_coe.mpr hu)
  let C : Finset (α → ℝ) := S'.attach.image fun u ↦ (hchoose u.val u.property).choose
  have hC_sub : (C : Set (α → ℝ)) ⊆ ℱ := by
    rintro g hg; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
    exact (hchoose u.val u.property).choose_spec.1
  have hC_cov : ∀ f ∈ ℱ, ∃ g ∈ C, lpDist p ν f g < ε := fun f hf ↦ by
    obtain ⟨u, huC', hed⟩ := hC'_cov ⟨f, hf, rfl⟩
    have huS' : u ∈ S' := hC'_fin.mem_toFinset.mpr huC'
    let g := (hchoose u huS').choose
    have hg : g ∈ ℱ := (hchoose u huS').choose_spec.1
    refine ⟨g, Finset.mem_image.mpr ⟨⟨u, huS'⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [lpDist_eq_dist_toLp hp0 (hmem f hf) (hmem g hg), (hchoose u huS').choose_spec.2,
      MeasureTheory.Lp.dist_edist]
    exact (ENNReal.toReal_le_of_le_ofReal r.coe_nonneg (by simpa using hed)).trans_lt hrε
  calc internalLpCoveringNumber p ν ε ℱ ≤ (C.card : ℕ∞) :=
    internalLpCoveringNumber_le_card hC_sub hC_cov
    _ ≤ (S'.card : ℕ∞) := Nat.cast_le.mpr (Finset.card_image_le.trans Finset.card_attach.le)
    _ = Metric.coveringNumber r A := by rw [← Set.encard_coe_eq_coe_finsetCard, hS'_coe, hC'_enc]

/-- Lower comparison: `Metric.packingNumber r` of the `Lp` image is at most
`lpPackingNumber p ν (r : ℝ) ℱ`. -/
theorem metricPackingNumber_toLp_le_lpPackingNumber
    (hmem : ∀ f ∈ ℱ, MemLp f (ENNReal.ofReal p) ν) (r : ℝ≥0) :
    Metric.packingNumber r {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν |
      ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} ≤ lpPackingNumber p ν (r : ℝ) ℱ := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  let A : Set (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν) :=
    {u | ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u}
  have hfin : ∀ D : Finset (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν),
      (D : Set _) ⊆ A → Metric.IsSeparated r (D : Set (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν)) →
        (D.card : ℕ∞) ≤ lpPackingNumber p ν (r : ℝ) ℱ := by
    intro D hDA hDsep
    have hchoose : ∀ u ∈ D, ∃ (g : α → ℝ) (hg : g ∈ ℱ), (hmem g hg).toLp g = u := fun u hu ↦ hDA hu
    let S : Finset (α → ℝ) := D.attach.image fun u ↦ (hchoose u.val u.property).choose
    have hS_sub : (S : Set (α → ℝ)) ⊆ ℱ := by
      rintro g hg; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      exact (hchoose u.val u.property).choose_spec.1
    have hinj : Function.Injective (fun u : D ↦ (hchoose u.val u.property).choose) := by
      intro u₁ u₂ heq
      have h1 := (hchoose u₁.val u₁.property).choose_spec.2
      have h2 := (hchoose u₂.val u₂.property).choose_spec.2
      have hlp : (hmem _ (hchoose u₁.val u₁.property).choose_spec.1).toLp
          (hchoose u₁.val u₁.property).choose =
          (hmem _ (hchoose u₂.val u₂.property).choose_spec.1).toLp
              (hchoose u₂.val u₂.property).choose :=
        MeasureTheory.MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq heq)
      exact Subtype.ext (by rw [← h1, ← h2, hlp])
    have hS_sep : IsLpSeparated p ν (r : ℝ) (S : Set (α → ℝ)) := by
      intro g₁ hg₁ g₂ hg₂ hne
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₁)
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₂)
      have hed : (r : ℝ≥0∞) < edist u₁.val u₂.val :=
        hDsep u₁.property u₂.property (fun h ↦ hne (by rw [Subtype.ext h]))
      have hdist : (r : ℝ) < dist u₁.val u₂.val := by
        rw [MeasureTheory.Lp.dist_edist]
        rw [← ENNReal.ofReal_coe_nnreal] at hed
        exact (ENNReal.ofReal_lt_iff_lt_toReal r.coe_nonneg (edist_ne_top _ _)).mp hed
      rw [lpDist_eq_dist_toLp hp0 (hmem _ (hchoose u₁.val u₁.property).choose_spec.1)
        (hmem _ (hchoose u₂.val u₂.property).choose_spec.1),
            (hchoose u₁.val u₁.property).choose_spec.2,
        (hchoose u₂.val u₂.property).choose_spec.2]
      exact hdist.le
    rw [← Finset.card_attach (s := D), ← Finset.card_image_of_injective _ hinj]
    exact card_le_lpPackingNumber hS_sub hS_sep
  refine iSup₂_le fun C hCA ↦ iSup_le fun hCsep ↦ ?_
  rcases C.finite_or_infinite with hCf | hCi
  · rw [← hCf.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact hfin hCf.toFinset (by simpa using hCA) (by simpa using hCsep)
  · rcases eq_top_or_lt_top (lpPackingNumber p ν (r : ℝ) ℱ) with htop | hlt
    · simp [htop]
    exfalso; obtain ⟨n, hn⟩ := ENat.exists_nat_gt hlt.ne
    obtain ⟨D, hDC, rfl⟩ := hCi.exists_subset_card_eq n
    exact (hfin D (hDC.trans hCA) (hCsep.subset hDC)).not_gt hn

/-- Upper comparison: `lpPackingNumber p ν ε ℱ` is at most `Metric.packingNumber r` of the `Lp`
image whenever `(r : ℝ) < ε`. -/
theorem lpPackingNumber_le_metricPackingNumber_toLp
    (hmem : ∀ f ∈ ℱ, MemLp f (ENNReal.ofReal p) ν) {r : ℝ≥0} {ε : ℝ} (hrε : (r : ℝ) < ε) :
    lpPackingNumber p ν ε ℱ ≤ Metric.packingNumber r {u : MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν |
      ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le (ENNReal.one_le_ofReal.mp Fact.out)
  have hε0 : 0 < ε := r.coe_nonneg.trans_lt hrε
  refine iSup₂_le fun S hS_sub ↦ iSup_le fun hS_sep ↦ ?_
  let φ : S → MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν :=
      fun f ↦ (hmem f.val (hS_sub f.property)).toLp f.val
  have hinj : Function.Injective φ := fun f g hfg ↦ by
    by_contra hne
    have hsep : ε ≤ lpDist p ν f.val g.val :=
        hS_sep f.property g.property (fun h ↦ hne (Subtype.ext h))
    rw [lpDist_eq_dist_toLp hp0 (hmem f.val (hS_sub f.property)) (hmem g.val
        (hS_sub g.property))] at hsep
    change ε ≤ dist (φ f) (φ g) at hsep; rw [hfg, dist_self] at hsep; exact hε0.not_ge hsep
  let D : Finset (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν) := S.attach.image φ
  have hD_sub : (D : Set _) ⊆ {u | ∃ (f : α → ℝ) (hf : f ∈ ℱ), (hmem f hf).toLp f = u} := by
    rintro u hu; obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact ⟨f.val, hS_sub f.property, rfl⟩
  have hD_sep : Metric.IsSeparated r (D : Set (MeasureTheory.Lp ℝ (ENNReal.ofReal p) ν)) := by
    intro u hu v hv huv
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hlt : (r : ℝ) < dist (φ f) (φ g) := by
      rw [← lpDist_eq_dist_toLp hp0 (hmem f.val (hS_sub f.property)) (hmem g.val
          (hS_sub g.property))]
      exact hrε.trans_le (hS_sep f.property g.property (fun h ↦ huv (congrArg φ (Subtype.ext h))))
    rw [MeasureTheory.Lp.edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (r.coe_nonneg.trans_lt hlt)).mpr hlt
  calc (S.card : ℕ∞) = (D : Set _).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_attach]
    _ ≤ Metric.packingNumber r _ := hD_sep.encard_le_packingNumber hD_sub

end MetricLpBridge
end CoveringAndPacking

/-! ### 3. Packing–Covering Sandwich Inequalities -/

section PackingCoveringSandwich
variable {α : Type*} [MeasurableSpace α]

/-- Packing–covering inequality $M(2\varepsilon, \mathcal{F}, L^p(\nu)) \le
N(\varepsilon, \mathcal{F}, L^p(\nu))$ for $p \ge 1$ and $\mathcal{F} \subseteq L^p(\nu)$. -/
theorem lpPackingNumber_two_mul_le_internalLpCoveringNumber {p : ℝ} (hp : 1 ≤ p) (ν : Measure α)
    (ε : ℝ) {ℱ : Set (α → ℝ)} (hmem : ∀ f ∈ ℱ, MemLp f (ENNReal.ofReal p) ν) :
    lpPackingNumber p ν (2 * ε) ℱ ≤ internalLpCoveringNumber p ν ε ℱ := by
  classical
  refine le_iInf₂ fun C hC_sub ↦ le_iInf fun hC_cov ↦
    iSup₂_le fun S hS_sub ↦ iSup_le fun hS_sep ↦ ?_
  have hcenter : ∀ f ∈ S, ∃ g ∈ C, lpDist p ν f g < ε := fun f hf ↦ hC_cov f (hS_sub hf)
  let φ : S → C :=
      fun f ↦ ⟨(hcenter f.val f.property).choose, (hcenter f.val f.property).choose_spec.1⟩
  have hinj : Function.Injective φ := fun f₁ f₂ heq ↦ by
    by_contra hne
    let g := (φ f₁).val
    have h1 : lpDist p ν f₁.val g < ε := (hcenter f₁.val f₁.property).choose_spec.2
    have h2 : lpDist p ν g f₂.val < ε := by
      rw [lpDist_comm]
      have h2' := (hcenter f₂.val f₂.property).choose_spec.2
      rwa [show (hcenter f₂.val f₂.property).choose = g from congrArg Subtype.val heq.symm] at h2'
    have htri := lpDist_triangle hp (hmem f₁.val (hS_sub f₁.property)) (hmem g (hC_sub
        (φ f₁).property))
      (hmem f₂.val (hS_sub f₂.property))
    have hsep := hS_sep f₁.property f₂.property (fun h ↦ hne (Subtype.ext h))
    linarith
  exact Nat.cast_le.mpr (by simpa using Fintype.card_le_of_injective φ hinj)

/-- Covering–packing inequality $N(\varepsilon, \mathcal{F}, L^p(\nu)) \le
M(\varepsilon, \mathcal{F}, L^p(\nu))$ for $p \ne 0$ and $\varepsilon > 0$. -/
theorem internalLpCoveringNumber_le_lpPackingNumber {p : ℝ} (hp : p ≠ 0) (ν : Measure α) {ε : ℝ}
    (hε : 0 < ε) (ℱ : Set (α → ℝ)) :
    internalLpCoveringNumber p ν ε ℱ ≤ lpPackingNumber p ν ε ℱ := by
  classical
  rcases eq_top_or_lt_top (lpPackingNumber p ν ε ℱ) with htop | hlt
  · simp [htop]
  obtain ⟨S, hS_sub, hS_sep, hS_card⟩ := exists_finset_isLpSeparated_card_eq hlt.ne
  have hcov : ∀ f ∈ ℱ, ∃ g ∈ S, lpDist p ν f g < ε := by
    intro f hf; by_contra! hfar
    have hfS : f ∉ S := fun hm ↦ hε.not_ge (by simpa [lpDist_self hp] using hfar f hm)
    have hins_sep : IsLpSeparated p ν ε ((insert f S : Finset (α → ℝ)) : Set (α → ℝ)) := by
      rw [Finset.coe_insert, isLpSeparated_iff]
      intro a ha b hb hab
      rcases mem_insert_iff.mp ha with rfl | haS <;> rcases mem_insert_iff.mp hb with rfl | hbS
      · exact (hab rfl).elim
      · exact hfar b hbS
      · rw [lpDist_comm]; exact hfar a haS
      · exact hS_sep haS hbS hab
    have hle := card_le_lpPackingNumber (Finset.coe_insert f S ▸ Set.insert_subset hf hS_sub)
      hins_sep
    rw [Finset.card_insert_of_notMem hfS, Nat.cast_add, hS_card, ← ENat.natCast_toNat hlt.ne] at hle
    have hnat : (lpPackingNumber p ν ε ℱ).toNat + 1 ≤ (lpPackingNumber p ν ε ℱ).toNat := by
      exact_mod_cast hle
    omega
  exact (internalLpCoveringNumber_le_card hS_sub hcov).trans hS_card.le

/-- Half-radius subset monotonicity for internal $L^p(\nu)$ covering numbers. -/
theorem internalLpCoveringNumber_subset_le {p : ℝ} (hp : 1 ≤ p) (ν : Measure α) {ε : ℝ} (hε : 0 < ε)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (hmem : ∀ f ∈ 𝒢, MemLp f (ENNReal.ofReal p) ν) :
    internalLpCoveringNumber p ν ε ℱ ≤ internalLpCoveringNumber p ν (ε / 2) 𝒢 := by
  calc internalLpCoveringNumber p ν ε ℱ
      ≤ lpPackingNumber p ν ε ℱ := internalLpCoveringNumber_le_lpPackingNumber (by linarith) ν hε ℱ
    _ ≤ lpPackingNumber p ν ε 𝒢 := lpPackingNumber_mono_set ν ε hsub
    _ = lpPackingNumber p ν (2 * (ε / 2)) 𝒢 := by ring_nf
    _ ≤ internalLpCoveringNumber p ν (ε / 2) 𝒢 :=
      lpPackingNumber_two_mul_le_internalLpCoveringNumber hp ν _ hmem

/-- Empirical packing–covering bound $M_p(2\varepsilon, \mathcal{F}, x) \le
N_p(\varepsilon, \mathcal{F}, x)$ for measurable classes and $p \ge 1$. -/
theorem empiricalLpPackingNumber_two_mul_le_empiricalLpCoveringNumber {m : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (ε : ℝ) {ℱ : Set (α → ℝ)} (hmeas : ∀ f ∈ ℱ, Measurable f) (x : Fin m → α) :
    empiricalLpPackingNumber p (2 * ε) ℱ x ≤ empiricalLpCoveringNumber p ε ℱ x := by
  rw [empiricalLpPackingNumber_def, empiricalLpCoveringNumber_def]
  refine lpPackingNumber_two_mul_le_internalLpCoveringNumber hp _ ε fun f hf ↦ ?_
  by_cases hm : 0 < m
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa [hm] using memLp_empiricalMeasureOfFintype x (ENNReal.ofReal p) (hmeas f hf)
  · simp [hm]

/-- Empirical covering–packing bound $N_p(\varepsilon, \mathcal{F}, x) \le
M_p(\varepsilon, \mathcal{F}, x)$ for $p \ne 0$ and $\varepsilon > 0$. -/
theorem empiricalLpCoveringNumber_le_empiricalLpPackingNumber {m : ℕ} {p : ℝ} (hp : p ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (ℱ : Set (α → ℝ)) (x : Fin m → α) :
    empiricalLpCoveringNumber p ε ℱ x ≤ empiricalLpPackingNumber p ε ℱ x :=
  internalLpCoveringNumber_le_lpPackingNumber hp _ hε ℱ

/-- Half-radius subset monotonicity for `empiricalLpCoveringNumber` on measurable classes. -/
theorem empiricalLpCoveringNumber_subset_le {m : ℕ} {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {ℱ 𝒢 : Set (α → ℝ)} (hsub : ℱ ⊆ 𝒢) (hmeas : ∀ f ∈ 𝒢, Measurable f) (x : Fin m → α) :
    empiricalLpCoveringNumber p ε ℱ x ≤ empiricalLpCoveringNumber p (ε / 2) 𝒢 x := by
  rw [empiricalLpCoveringNumber_def, empiricalLpCoveringNumber_def]
  refine internalLpCoveringNumber_subset_le hp _ hε hsub fun f hf ↦ ?_
  by_cases hm : 0 < m
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simpa [hm] using memLp_empiricalMeasureOfFintype x (ENNReal.ofReal p) (hmeas f hf)
  · simp [hm]
end PackingCoveringSandwich

/-! ### 4. Haussler's (1992) $L^1(\nu)$ Packing Bound via Pseudo-Dimension -/

section HausslerLpBound

private lemma one_sub_le_exp_neg_sub_half_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    1 - p ≤ Real.exp (-p - p ^ 2 / 2) := by
  rw [← Real.log_le_iff_le_exp (sub_pos.mpr hp1)]
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Icc 0 p, HasDerivAt φ (-t ^ 2 / (1 - t)) t := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := by linarith [ht.2, hp1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2) (1 + t) t := by
      convert (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
    have hsum := (hd1.log h1t).add hd2
    rw [show -t ^ 2 / (1 - t) = -1 / (1 - t) + (1 + t) by field_simp [h1t]; ring]
    convert hsum using 1
    ext u; simp only [φ, Pi.add_apply]; ring
  have hle : φ p ≤ φ 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' := interior_subset ht; rw [(hderiv t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith [ht'.2, hp1]))
    ⟨le_rfl, hp0⟩ ⟨hp0, le_rfl⟩ hp0
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0] at hle; linarith [show φ p = Real.log (1 - p) + p + p ^ 2 / 2 from rfl]

private lemma haussler_prob_decay_le {d m : ℕ} {p x : ℝ} (hd : 1 ≤ d) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hx_eq : x = 2 * Real.exp 1 / p) (hm_gt : 2 * (d : ℝ) / p * Real.log x - 1 < (m : ℝ)) :
    (1 - p) ^ m ≤ 1 / (2 * (x * Real.log x) ^ d) := by
  have hexp_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hx_ge : 2 * Real.exp 1 ≤ x := hx_eq ▸ (le_div_iff₀ hp0).mpr (by nlinarith)
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hlogx_gt : 1 < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hK_pos : 0 < 2 * (x * Real.log x) ^ d := by positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · have hm_pos : 1 ≤ m := by
      by_contra hm0; have : m = 0 := by omega
      subst this; simp only [div_one, Nat.cast_zero] at hm_gt
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [sub_self, zero_pow (by omega : m ≠ 0)]
    positivity
  · have hlog2_half : 1 / 2 < Real.log 2 := by
      have hlog : 1 < 2 * Real.log 2 := by
        simpa [Real.log_exp, Real.log_pow] using
          Real.log_lt_log (Real.exp_pos 1) (by linarith : Real.exp 1 < (2 : ℝ) ^ 2)
      linarith
    have hlogx_ge : Real.log 2 + 1 ≤ Real.log x := by
      have hle := Real.log_le_log (by positivity) hx_ge
      rwa [Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp] at hle
    have hgap : 0 ≤ (d : ℝ) * Real.log x - 1 - p / 2 := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith [le_mul_of_one_le_left (by linarith : 0 ≤ Real.log x) hd1]
    have hmul : 2 * (d : ℝ) * Real.log x ≤ (m : ℝ) * (p + p ^ 2 / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hm_gt.le (by positivity : 0 ≤ p + p ^ 2 / 2)
      have h2 : (2 * (d : ℝ) / p * Real.log x - 1) * (p + p ^ 2 / 2) =
          2 * (d : ℝ) * Real.log x + p * ((d : ℝ) * Real.log x - 1 - p / 2) := by
        field_simp [hp0.ne']; ring
      linarith [mul_nonneg hp0.le hgap]
    have hpow_le : (1 - p) ^ m ≤ (x ^ (2 * d))⁻¹ := by
      calc (1 - p) ^ m ≤ (Real.exp (-p - p ^ 2 / 2)) ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp1) (one_sub_le_exp_neg_sub_half_sq hp0.le hp_lt) m
        _ = Real.exp (-((m : ℝ) * (p + p ^ 2 / 2))) := by
            rw [← exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp (-(((2 * d : ℕ) : ℝ) * Real.log x)) :=
            Real.exp_le_exp.mpr (by push_cast; linarith)
        _ = (x ^ (2 * d))⁻¹ := by
            rw [Real.exp_neg, exp_natCast_mul, Real.exp_log hx_pos]
    have h2K : 2 * (x * Real.log x) ^ d ≤ x ^ (2 * d) := by
      have hlog_div : Real.log x ≤ x / Real.exp 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos hx_pos (Real.exp_pos 1))
        rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith
      have h2log : 2 * Real.log x ≤ x := by
        calc 2 * Real.log x ≤ 2 * (x / Real.exp 1) := by linarith
          _ ≤ Real.exp 1 * (x / Real.exp 1) := mul_le_mul_of_nonneg_right hexp_ge (by positivity)
          _ = x := mul_div_cancel₀ x (Real.exp_pos 1).ne'
      have hlog_x : Real.log x ≤ x := hlog_div.trans (div_le_self hx_pos.le (by linarith))
      have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
      calc 2 * (x * Real.log x) ^ d
          = x ^ d * (2 * Real.log x * (Real.log x) ^ (d - 1)) := by
              rw [mul_pow, show (Real.log x) ^ d = Real.log x * (Real.log x) ^ (d - 1) by
                rw [← pow_succ', hd1]]
              ring
        _ ≤ x ^ d * (x * x ^ (d - 1)) := by gcongr
        _ = x ^ (2 * d) := by rw [← pow_succ' x (d - 1), hd1, ← pow_add, two_mul]
    exact hpow_le.trans (by rw [one_div]; exact inv_anti₀ hK_pos h2K)

private lemma interval_uniform_prob_symmDiff_subgraphs {R : ℝ} (hR : 0 < R) :
    let unifR : Measure ℝ := (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Set.Icc (-R) R)
    IsProbabilityMeasure unifR ∧
      ∀ a b : ℝ, a ∈ Set.Icc (-R) R → b ∈ Set.Icc (-R) R →
        unifR {y : ℝ | ¬ (y < a ↔ y < b)} = ENNReal.ofReal (|a - b| / (2 * R)) := by
  intro unifR
  have h2R : 0 < 2 * R := by linarith
  have hprob : IsProbabilityMeasure unifR := ⟨by
    simp only [unifR, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul,
      show R - -R = 2 * R by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h2R).ne' ENNReal.ofReal_ne_top⟩
  refine ⟨hprob, fun a b ha hb ↦ ?_⟩
  have hset : ∀ u v : ℝ, u ≤ v → {y : ℝ | ¬ (y < u ↔ y < v)} = Set.Ico u v := fun u v huv ↦ by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun h ↦ by
      by_contra hnot; rw [not_and_or, not_le, not_lt] at hnot
      rcases hnot with hy | hy
      · exact h ⟨fun _ ↦ hy.trans_le huv, fun _ ↦ hy⟩
      · exact h ⟨fun hyu ↦ (hyu.not_ge (huv.trans hy)).elim, fun hyv ↦ (hyv.not_ge hy).elim⟩,
      fun ⟨hyu, hyv⟩ h ↦ hyu.not_gt (h.mpr hyv)⟩
  have hcalc : ∀ u v : ℝ, u ≤ v → u ∈ Set.Icc (-R) R → v ∈ Set.Icc (-R) R →
      unifR (Set.Ico u v) = ENNReal.ofReal ((v - u) / (2 * R)) := fun u v huv hu hv ↦ by
    have hsub : Set.Ico u v ⊆ Set.Icc (-R) R := fun _ hy ↦ ⟨hu.1.trans hy.1, hy.2.le.trans hv.2⟩
    simp only [unifR, smul_apply, Measure.restrict_apply' measurableSet_Icc,
      Set.inter_eq_self_of_subset_left hsub, Real.volume_Ico, smul_eq_mul]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h2R.le), ENNReal.ofReal_inv_of_pos h2R]
  rcases le_total a b with hab | hba
  · rw [hset a b hab, hcalc a b hab ha hb, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  · have hsymm : {y : ℝ | ¬ (y < a ↔ y < b)} = {y : ℝ | ¬ (y < b ↔ y < a)} := by
      ext y; simp [iff_comm]
    rw [hsymm, hset b a hba, hcalc b a hba hb ha, abs_of_nonneg (sub_nonneg.mpr hba)]

private lemma haussler_pair_agreement_prob_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {R ε : ℝ} (hR : 0 < R)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ x, |f x| ≤ R) (hgb : ∀ x, |g x| ≤ R) (hsep : 2 * ε ≤ lpDist 1 ν f g) :
    let unifR : Measure ℝ := (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Set.Icc (-R) R)
    let _ : IsProbabilityMeasure unifR := (interval_uniform_prob_symmDiff_subgraphs hR).1
    (ν.prod unifR).real {q : α × ℝ | (q.2 < f q.1) ↔ (q.2 < g q.1)} ≤ 1 - ε / R := by
  intro unifR _
  let E : Set (α × ℝ) := {q : α × ℝ | (q.2 < f q.1) ↔ (q.2 < g q.1)}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_snd (hf.comp measurable_fst)).iff
      (measurableSet_lt measurable_snd (hg.comp measurable_fst))
  have hunifR := interval_uniform_prob_symmDiff_subgraphs hR
  have hprod : (ν.prod unifR) Eᶜ = ∫⁻ a, unifR (Prod.mk a ⁻¹' Eᶜ) ∂ν :=
    Measure.prod_apply hE_meas.compl
  have hslice : ∀ a : α, unifR (Prod.mk a ⁻¹' Eᶜ) = ENNReal.ofReal (|f a - g a| / (2 * R)) :=
    fun a ↦ hunifR.2 (f a) (g a) (abs_le.mp (hfb a)) (abs_le.mp (hgb a))
  simp_rw [hslice] at hprod
  have hint_diff : Integrable (fun a ↦ |f a - g a| / (2 * R)) ν := by
    refine Integrable.of_bound (((hf.sub hg).norm).div_const (2 * R)).aestronglyMeasurable 1
      (ae_of_all ν fun a ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)), div_le_one (by positivity)]
    have hfa := abs_le.mp (hfb a); have hga := abs_le.mp (hgb a)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_diff
    (ae_of_all ν fun a ↦ div_nonneg (abs_nonneg _) (by positivity))] at hprod
  have hcompl_real : (ν.prod unifR).real Eᶜ = (∫ a, |f a - g a| ∂ν) / (2 * R) := by
    rw [measureReal_def, hprod, ENNReal.toReal_ofReal (integral_nonneg fun a ↦
      div_nonneg (abs_nonneg _) (by positivity)), integral_div]
  have hsep_val : ε / R ≤ (ν.prod unifR).real Eᶜ := by
    rw [hcompl_real, ← lpDist_one_eq_integral_abs_sub]
    calc ε / R = (2 * ε) / (2 * R) := by field_simp [hR.ne']
      _ ≤ lpDist 1 ν f g / (2 * R) := div_le_div_of_nonneg_right hsep (by positivity)
  have hsum_prob : (ν.prod unifR).real E + (ν.prod unifR).real Eᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hE_meas.compl, union_compl_self, probReal_univ]
  linarith

private lemma haussler_trace_cs_bound {α : Type*} {ℱ : Set (α → ℝ)} {m : ℕ} {K : ℝ}
    (z : Fin m → α × ℝ) {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (htrace_card : ((tupleTrace (subgraphClass ℱ) z).card : ℝ) ≤ K) :
    let T : (α → ℝ) → Finset (Fin m) :=
      fun f ↦ Finset.univ.filter fun i : Fin m ↦ (z i).2 < f (z i).1
    (S.card : ℝ) ^ 2 ≤ K * ∑ f ∈ S, ∑ g ∈ S, if T f = T g then (1 : ℝ) else 0 := by
  classical
  intro T
  let 𝒯 := tupleTrace (subgraphClass ℱ) z
  let N : Finset (Fin m) → ℝ := fun A ↦ ((S.filter fun f ↦ T f = A).card : ℝ)
  have hT_mem : ∀ f ∈ S, T f ∈ 𝒯 := fun f hf ↦ mem_tupleTrace_iff.mpr
    ⟨subgraphSet f, subgraphSet_mem_subgraphClass (hS_sub hf), fun i ↦ by simp [T]⟩
  have hsumN : ∑ A ∈ 𝒯, N A = (S.card : ℝ) := by
    have hnat : ∑ A ∈ 𝒯, (S.filter fun f ↦ T f = A).card = S.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext f; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hf, _⟩ ↦ hf, fun hf ↦ ⟨T f, hT_mem f hf, hf, rfl⟩⟩
      · intro A _ B _ hAB; exact Finset.disjoint_left.mpr fun f hA hB ↦ hAB
          ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
    simpa [N] using congrArg (Nat.cast (R := ℝ)) hnat
  have hsumSq : ∑ A ∈ 𝒯, N A ^ 2 = ∑ f ∈ S, ∑ g ∈ S, if T f = T g then (1 : ℝ) else 0 := by
    have hA_sq : ∀ A ∈ 𝒯, N A ^ 2 = ∑ f ∈ S, ∑ g ∈ S,
        if T f = A ∧ T g = A then (1 : ℝ) else 0 := fun A _ ↦ by
      have hN : N A = ∑ f ∈ S, if T f = A then (1 : ℝ) else 0 := by simp [N]
      rw [hN, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : T f = A <;> simp [hf]
    rw [Finset.sum_congr rfl hA_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hfg : T f = T g
    · rw [ite_eq_left hfg, Finset.sum_eq_single (T f)]
      · simp [hfg]
      · intro A _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (hT_mem f hf)).elim
    · rw [ite_eq_right hfg]
      exact Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun ⟨h1, h2⟩ ↦ hfg (h1.trans h2.symm)
  have hcs : (S.card : ℝ) ^ 2 ≤ (𝒯.card : ℝ) * ∑ A ∈ 𝒯, N A ^ 2 := by
    rw [← hsumN]; exact sq_sum_le_card_mul_sum_sq
  rw [hsumSq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right htrace_card
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))

private lemma one_le_haussler_base {R ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    1 < Real.log (2 * Real.exp 1 * R / ε) ∧
      1 ≤ 2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε) := by
  have h2e : 2 * Real.exp 1 ≤ 2 * Real.exp 1 * R / ε := by
    rw [show 2 * Real.exp 1 * R / ε = 2 * Real.exp 1 * (R / ε) by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hε).mpr hεR)
  have hlog : 1 < Real.log (2 * Real.exp 1 * R / ε) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  exact ⟨hlog, one_le_mul_of_one_le_of_one_le
    (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h2e) hlog.le⟩

private lemma haussler_packing_card_bound {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ R)
    {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (hS_sep : IsLpSeparated 1 ν (2 * ε) (S : Set (α → ℝ))) :
    (S.card : ℝ) ≤ 2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d := by
  classical
  let x : ℝ := 2 * Real.exp 1 * R / ε
  let K : ℝ := (x * Real.log x) ^ d
  have hK_ge_one : 1 ≤ K := one_le_pow₀ (one_le_haussler_base hε hεR).2
  rcases le_or_gt S.card 1 with hcard1 | hcard2
  · exact (by exact_mod_cast hcard1 : (S.card : ℝ) ≤ 1).trans (by linarith)
  have hd1 : 1 ≤ d := by
    by_contra hd0; have hdeq : d = 0 := by omega
    subst hdeq
    obtain ⟨f, hfS, g, hgS, hfg⟩ := Finset.one_lt_card.mp hcard2
    obtain ⟨a, ha⟩ : ∃ a : α, f a ≠ g a := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    have hshat : ∀ u v : α → ℝ, u ∈ ℱ → v ∈ ℱ → u a < v a →
        PseudoShatters ℱ ![a] ![u a] := fun u v hu hv huv γ ↦ by
      cases hγ : γ 0
      · exact ⟨u, hu, fun i ↦ by fin_cases i; simp [hγ]⟩
      · exact ⟨v, hv, fun i ↦ by fin_cases i; simp [hγ, huv]⟩
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · exact hasPseudoDimLe_iff.mp hpdim ![a] ![f a] (hshat f g (hS_sub hfS) (hS_sub hgS) hlt)
    · exact hasPseudoDimLe_iff.mp hpdim ![a] ![g a] (hshat g f (hS_sub hgS) (hS_sub hfS) hgt)
  let p : ℝ := ε / R
  have hp0 : 0 < p := div_pos hε hR
  have hp1 : p ≤ 1 := (div_le_one hR).mpr hεR
  have hx_eq : x = 2 * Real.exp 1 / p := by simp only [x, p]; field_simp [hR.ne', hε.ne']
  let m : ℕ := ⌊2 * (d : ℝ) / p * Real.log x⌋₊
  have hlog := (one_le_haussler_base hε hεR).1
  have hm_le : (m : ℝ) ≤ 2 * (d : ℝ) / p * Real.log x :=
    Nat.floor_le (by dsimp only [x]; positivity)
  have hm_gt : 2 * (d : ℝ) / p * Real.log x - 1 < (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (2 * (d : ℝ) / p * Real.log x)]
  have hdm : d ≤ m := Nat.le_floor <| by
    have h1 : 1 ≤ p⁻¹ := by rw [← one_div]; exact (one_le_div hp0).mpr hp1
    have h2 : (d : ℝ) ≤ (d : ℝ) * (2 * p⁻¹ * Real.log x) :=
      le_mul_of_one_le_right (Nat.cast_nonneg d) (by nlinarith)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h2
  have hdecay : (1 - p) ^ m ≤ 1 / (2 * K) := haussler_prob_decay_le hd1 hp0 hp1 hx_eq hm_gt
  let unifR : Measure ℝ := (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Set.Icc (-R) R)
  let _ : IsProbabilityMeasure unifR := (interval_uniform_prob_symmDiff_subgraphs hR).1
  let μ₀ : Measure (α × ℝ) := ν.prod unifR
  let μ : Measure (Fin m → α × ℝ) := Measure.pi fun _ : Fin m ↦ μ₀
  let E : (α → ℝ) → (α → ℝ) → Set (α × ℝ) :=
    fun f g ↦ {q : α × ℝ | (q.2 < f q.1) ↔ (q.2 < g q.1)}
  let T : (Fin m → α × ℝ) → (α → ℝ) → Finset (Fin m) :=
    fun z f ↦ Finset.univ.filter fun i : Fin m ↦ (z i).2 < f (z i).1
  have htrace_card : ∀ z : Fin m → α × ℝ, ((tupleTrace (subgraphClass ℱ) z).card : ℝ) ≤ K :=
    fun z ↦ by
      have hpdim' : HasVCDimLe (subgraphClass ℱ) d := by rwa [hasPseudoDimLe_def] at hpdim
      have h1 : ((tupleTrace (subgraphClass ℱ) z).card : ℝ) ≤
          ∑ k ∈ Finset.range (d + 1), (m.choose k : ℝ) := by
        exact_mod_cast hpdim'.card_tupleTrace_fin_le_sum_choose m z
      have h3 : Real.exp 1 * (m : ℝ) / (d : ℝ) ≤ x * Real.log x := by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        calc Real.exp 1 * (m : ℝ) / (d : ℝ)
            ≤ Real.exp 1 * (2 * (d : ℝ) / p * Real.log x) / (d : ℝ) := by gcongr
          _ = x * Real.log x := by rw [hx_eq]; field_simp [hp0.ne', hd_pos.ne']
      exact h1.trans ((sum_choose_le_exp_mul_div_pow hd1 hdm).trans
        (pow_le_pow_left₀ (by positivity) h3 d))
  have hevent_eq : ∀ f g : α → ℝ,
      {z : Fin m → α × ℝ | T z f = T z g} = Set.pi Set.univ (fun _ : Fin m ↦ E f g) :=
    fun f g ↦ by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.ext_iff]
      simp [T, E]
  have hevent_meas : ∀ f ∈ S, ∀ g ∈ S, MeasurableSet {z : Fin m → α × ℝ | T z f = T z g} :=
    fun f hf g hg ↦ hevent_eq f g ▸ MeasurableSet.univ_pi fun _ ↦
      (measurableSet_lt measurable_snd ((hmeas f (hS_sub hf)).comp measurable_fst)).iff
        (measurableSet_lt measurable_snd ((hmeas g (hS_sub hg)).comp measurable_fst))
  have hint_pair : ∀ f ∈ S, ∀ g ∈ S,
      Integrable (fun z : Fin m → α × ℝ ↦ if T z f = T z g then (1 : ℝ) else 0) μ :=
    fun f hf g hg ↦ by
      have heq : (fun z : Fin m → α × ℝ ↦ if T z f = T z g then (1 : ℝ) else 0) =
          Set.indicator {z : Fin m → α × ℝ | T z f = T z g} 1 := by
        ext z; simp [Set.indicator_apply]
      rw [heq]; exact (integrable_const (1 : ℝ)).indicator (hevent_meas f hf g hg)
  have hint_le : (S.card : ℝ) ^ 2 ≤
      K * ∑ f ∈ S, ∑ g ∈ S, μ.real {z : Fin m → α × ℝ | T z f = T z g} := by
    have hint1 := integral_mono (integrable_const ((S.card : ℝ) ^ 2))
      ((integrable_finsetSum S fun f hf ↦ integrable_finsetSum S fun g hg ↦
        hint_pair f hf g hg).const_mul K)
      (fun z ↦ haussler_trace_cs_bound z hS_sub (htrace_card z))
    have hint_double : ∫ z : Fin m → α × ℝ,
        (∑ f ∈ S, ∑ g ∈ S, if T z f = T z g then (1 : ℝ) else 0) ∂μ =
        ∑ f ∈ S, ∑ g ∈ S, μ.real {z : Fin m → α × ℝ | T z f = T z g} := by
      rw [integral_finsetSum S fun f hf ↦ integrable_finsetSum S fun g hg ↦ hint_pair f hf g hg]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [integral_finsetSum S fun g hg ↦ hint_pair f hf g hg]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have heq : (fun z : Fin m → α × ℝ ↦ if T z f = T z g then (1 : ℝ) else 0) =
          Set.indicator {z : Fin m → α × ℝ | T z f = T z g} 1 := by
        ext z; simp [Set.indicator_apply]
      rw [heq, integral_indicator_one (hevent_meas f hf g hg)]
    rwa [integral_const, probReal_univ, one_smul, integral_const_mul, hint_double] at hint1
  have hsum_prob : ∑ f ∈ S, ∑ g ∈ S, μ.real {z : Fin m → α × ℝ | T z f = T z g} ≤
      (S.card : ℝ) + (S.card : ℝ) ^ 2 * (1 - p) ^ m := by
    have hpair_prob : ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        μ.real {z : Fin m → α × ℝ | T z f = T z g} ≤ (1 - p) ^ m := fun f hf g hg hne ↦ by
      rw [hevent_eq f g, measureReal_def, Measure.pi_pi (fun _ ↦ μ₀) (fun _ ↦ E f g),
        Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg (haussler_pair_agreement_prob_le hR
        (hmeas f (hS_sub hf)) (hmeas g (hS_sub hg)) (hbdd f (hS_sub hf)) (hbdd g (hS_sub hg))
        (hS_sep hf hg hne)) m
    have hrow : ∀ f ∈ S, ∑ g ∈ S, μ.real {z : Fin m → α × ℝ | T z f = T z g} ≤
        1 + (S.card : ℝ) * (1 - p) ^ m := fun f hf ↦ by
      rw [← Finset.add_sum_erase _ _ hf]
      have hdiag : μ.real {z : Fin m → α × ℝ | T z f = T z f} = 1 := by simp [probReal_univ]
      have hoff : ∑ g ∈ S.erase f, μ.real {z : Fin m → α × ℝ | T z f = T z g} ≤
          (S.card : ℝ) * (1 - p) ^ m :=
        (Finset.sum_le_sum fun g hg ↦ hpair_prob f hf g (Finset.mem_of_mem_erase hg)
          (Finset.ne_of_mem_erase hg).symm).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_erase_le)
            (pow_nonneg (sub_nonneg.mpr hp1) m))
      linarith
    exact (Finset.sum_le_sum hrow).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hK_half : K * (1 - p) ^ m ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hdecay (by positivity)).trans_eq
      (by field_simp [(by positivity : K ≠ 0)])
  have hquad : (S.card : ℝ) ^ 2 ≤ K * (S.card : ℝ) + (S.card : ℝ) ^ 2 / 2 := by
    calc (S.card : ℝ) ^ 2 ≤ K * ((S.card : ℝ) + (S.card : ℝ) ^ 2 * (1 - p) ^ m) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hsum_prob (by positivity))
      _ = K * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (K * (1 - p) ^ m) := by ring
      _ ≤ K * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (1 / 2) := by gcongr
      _ = K * (S.card : ℝ) + (S.card : ℝ) ^ 2 / 2 := by ring
  exact le_of_mul_le_mul_left (by linarith : (S.card : ℝ) * (S.card : ℝ) ≤ (S.card : ℝ) * (2 * K))
    (Nat.cast_pos.mpr (by omega))

private lemma internalLpCoveringNumber_one_le_of_packing {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {ℱ : Set (α → ℝ)} {d : ℕ} {R ε : ℝ} (hε : 0 < ε)
    (hpack : lpPackingNumber 1 ν (2 * (ε / 2)) ℱ ≠ ⊤ ∧
      ((lpPackingNumber 1 ν (2 * (ε / 2)) ℱ).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / (ε / 2) * Real.log (2 * Real.exp 1 * R / (ε / 2))) ^ d) :
    internalLpCoveringNumber 1 ν ε ℱ ≠ ⊤ ∧
      ((internalLpCoveringNumber 1 ν ε ℱ).toNat : ℝ) ≤
        2 * (4 * Real.exp 1 * R / ε * Real.log (4 * Real.exp 1 * R / ε)) ^ d := by
  have hcov_le : internalLpCoveringNumber 1 ν ε ℱ ≤ lpPackingNumber 1 ν (2 * (ε / 2)) ℱ := by
    rw [show 2 * (ε / 2) =
      ε by ring]; exact internalLpCoveringNumber_le_lpPackingNumber one_ne_zero ν hε ℱ
  refine ⟨ne_top_of_le_ne_top hpack.1 hcov_le, ?_⟩
  have htoNat : ((internalLpCoveringNumber 1 ν ε ℱ).toNat : ℝ) ≤
      ((lpPackingNumber 1 ν (2 * (ε / 2)) ℱ).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast
      (by simpa [ENat.natCast_toNat hpack.1] using hcov_le)
  have hrewrite : 2 * Real.exp 1 * R / (ε / 2) = 4 * Real.exp 1 * R / ε := by ring
  exact htoNat.trans (hrewrite ▸ hpack.2)

/-- **Haussler (1992) Theorem 6 / Mendelson–Vershinin (2003) Theorem 1**: for any measurable
function class $\mathcal{F} \subseteq [-R, R]^\alpha$ of pseudo-dimension at most $d$ and any
probability measure $\nu$,
$M(2\varepsilon, \mathcal{F}, L^1(\nu)) \le
2 \bigl(\frac{2 e R}{\varepsilon} \log \frac{2 e R}{\varepsilon}\bigr)^d$
for all $0 < \varepsilon \le R$. -/
theorem HasPseudoDimLe.lpPackingNumber_two_mul_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ R)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ R) :
    lpPackingNumber 1 ν (2 * ε) ℱ ≠ ⊤ ∧
      ((lpPackingNumber 1 ν (2 * ε) ℱ).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d := by
  let B : ℝ := 2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d
  have hB_nn : 0 ≤ B := mul_nonneg zero_le_two
    (pow_nonneg (zero_le_one.trans (one_le_haussler_base hε hεR).2) d)
  have hle_floor : lpPackingNumber 1 ν (2 * ε) ℱ ≤ (⌊B⌋₊ : ℕ∞) := by
    rw [lpPackingNumber_def]
    exact iSup₂_le fun S hS_sub ↦ iSup_le fun hS_sep ↦
      Nat.cast_le.mpr (Nat.le_floor (haussler_packing_card_bound hpdim hR hε hεR hmeas hbdd
        hS_sub hS_sep))
  have hne : lpPackingNumber 1 ν (2 * ε) ℱ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_floor
  refine ⟨hne, ?_⟩
  have htoNat : (lpPackingNumber 1 ν (2 * ε) ℱ).toNat ≤ ⌊B⌋₊ :=
    Nat.cast_le.mp ((ENat.natCast_toNat hne).symm ▸ hle_floor)
  exact ((Nat.cast_le (α := ℝ)).mpr htoNat).trans (Nat.floor_le hB_nn)

/-- **Haussler (1992) / Mendelson–Vershinin (2003) $L^1(\nu)$ covering bound**:
$N(\varepsilon, \mathcal{F}, L^1(\nu)) \le
2 \bigl(\frac{4 e R}{\varepsilon} \log \frac{4 e R}{\varepsilon}\bigr)^d$
for all $0 < \varepsilon \le 2 R$. -/
theorem HasPseudoDimLe.internalLpCoveringNumber_one_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {ℱ : Set (α → ℝ)} {d : ℕ}
    (hpdim : HasPseudoDimLe ℱ d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : ε ≤ 2 * R)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ R) :
    internalLpCoveringNumber 1 ν ε ℱ ≠ ⊤ ∧
      ((internalLpCoveringNumber 1 ν ε ℱ).toNat : ℝ) ≤
        2 * (4 * Real.exp 1 * R / ε * Real.log (4 * Real.exp 1 * R / ε)) ^ d :=
  internalLpCoveringNumber_one_le_of_packing ν hε
    (hpdim.lpPackingNumber_two_mul_le hR (half_pos hε) (by linarith) hmeas hbdd)

/-- Empirical $L^1$ packing bound under finite pseudo-dimension for all $m \in \mathbb{N}$ and
$0 < \varepsilon \le R$. -/
theorem HasPseudoDimLe.empiricalLpPackingNumber_two_mul_le {α : Type*} [MeasurableSpace α]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R) (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ R)
    {m : ℕ} (x : Fin m → α) :
    empiricalLpPackingNumber 1 (2 * ε) ℱ x ≠ ⊤ ∧
      ((empiricalLpPackingNumber 1 (2 * ε) ℱ x).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d := by
  by_cases hm : 0 < m
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [empiricalLpPackingNumber_eq_lpPackingNumber hm]
    exact hpdim.lpPackingNumber_two_mul_le hR hε hεR hmeas hbdd
  · rw [empiricalLpPackingNumber_def]; simp only [hm, ↓reduceDIte]
    have hle1 : lpPackingNumber 1 (0 : Measure α) (2 * ε) ℱ ≤ 1 := by
      rw [lpPackingNumber_def]
      refine iSup₂_le fun S _ ↦ iSup_le fun hS_sep ↦ Nat.cast_le.mpr (Finset.card_le_one.mpr ?_)
      intro f hf g hg; by_contra hne
      have hsep := hS_sep hf hg hne; dsimp only at hsep
      rw [lpDist_measure_zero one_ne_zero] at hsep; linarith
    refine ⟨ne_top_of_le_ne_top (by simp) hle1, ?_⟩
    have htoNat : ((lpPackingNumber 1 (0 : Measure α) (2 * ε) ℱ).toNat : ℝ) ≤ 1 := by
      exact_mod_cast ENat.toNat_le_of_le_natCast (by simpa using hle1)
    have hpow := one_le_pow₀ (n := d) (one_le_haussler_base hε hεR).2
    linarith

/-- Empirical $L^1$ covering bound under finite pseudo-dimension for all $m \in \mathbb{N}$ and
$0 < \varepsilon \le 2 R$. -/
theorem HasPseudoDimLe.empiricalLpCoveringNumber_one_le {α : Type*} [MeasurableSpace α]
    {ℱ : Set (α → ℝ)} {d : ℕ} (hpdim : HasPseudoDimLe ℱ d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ 2 * R) (hmeas : ∀ f ∈ ℱ, Measurable f) (hbdd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ R)
    {m : ℕ} (x : Fin m → α) :
    empiricalLpCoveringNumber 1 ε ℱ x ≠ ⊤ ∧
      ((empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ) ≤
        2 * (4 * Real.exp 1 * R / ε * Real.log (4 * Real.exp 1 * R / ε)) ^ d := by
  rw [empiricalLpCoveringNumber_def]
  exact internalLpCoveringNumber_one_le_of_packing _ hε
    (hpdim.empiricalLpPackingNumber_two_mul_le hR (half_pos hε) (by linarith) hmeas hbdd x)

end HausslerLpBound

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℝ` -/

section Witnesses

/-- Concrete Haussler witness on $\mathbb{R}$: `clipClass 1 constRealClass` has pseudo-dimension at
most $1$, achieves a $1$-separated packing of cardinality $3$ in $L^1(\delta_0)$, and satisfies
Haussler's finite upper bound. -/
private theorem exists_nontrivial_haussler_lpPacking_witness :
    Nontrivial ℝ ∧ HasPseudoDimLe (clipClass 1 constRealClass) 1 ∧
      (3 : ℕ∞) ≤ lpPackingNumber 1 (Measure.dirac (0 : ℝ)) (2 * (1 / 2 : ℝ))
        (clipClass 1 constRealClass) ∧
      lpPackingNumber 1 (Measure.dirac (0 : ℝ)) (2 * (1 / 2 : ℝ))
        (clipClass 1 constRealClass) ≠ ⊤ ∧
      ((lpPackingNumber 1 (Measure.dirac (0 : ℝ)) (2 * (1 / 2 : ℝ))
        (clipClass 1 constRealClass)).toNat : ℝ) ≤
          2 * (2 * Real.exp 1 * 1 / (1 / 2) * Real.log (2 * Real.exp 1 * 1 / (1 / 2))) ^ 1 := by
  classical
  have hpdim : HasPseudoDimLe (clipClass 1 constRealClass) 1 :=
    hasPseudoDimLe_constRealClass_one.clipClass zero_le_one
  have hmeas : ∀ f ∈ clipClass 1 constRealClass, Measurable f := fun f hf ↦ by
    obtain ⟨g, hg, rfl⟩ := mem_clipClass_iff.mp hf
    obtain ⟨c, rfl⟩ := mem_constRealClass_iff.mp hg
    exact (Real.measurable_clipReal 1).comp measurable_const
  obtain ⟨hne, hhauss⟩ := hpdim.lpPackingNumber_two_mul_le (ν := Measure.dirac (0 : ℝ))
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hmeas
    fun _ hf x ↦ abs_le_of_mem_clipClass zero_le_one hf x
  let f₀ : ℝ → ℝ := fun _ ↦ -1; let f₁ : ℝ → ℝ := fun _ ↦ 0; let f₂ : ℝ → ℝ := fun _ ↦ 1
  have h01 : f₀ ≠ f₁ := fun h ↦ by have h0 := congrFun h 0; dsimp [f₀, f₁] at h0; norm_num at h0
  have h02 : f₀ ≠ f₂ := fun h ↦ by have h0 := congrFun h 0; dsimp [f₀, f₂] at h0; norm_num at h0
  have h12 : f₁ ≠ f₂ := fun h ↦ by have h0 := congrFun h 0; dsimp [f₁, f₂] at h0; norm_num at h0
  let S : Finset (ℝ → ℝ) := {f₀, f₁, f₂}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hS_sub : (S : Set (ℝ → ℝ)) ⊆ clipClass 1 constRealClass := fun f hf ↦ by
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨fun _ ↦ -1, ⟨-1, rfl⟩, funext fun _ ↦ Real.clipReal_eq_self_of_abs_le (by norm_num)⟩
    · exact ⟨fun _ ↦ 0, ⟨0, rfl⟩, funext fun _ ↦ Real.clipReal_zero_right zero_le_one⟩
    · exact ⟨fun _ ↦ 1, ⟨1, rfl⟩, funext fun _ ↦ Real.clipReal_eq_self_of_abs_le (by norm_num)⟩
  have hdist_dirac : ∀ a b : ℝ,
      lpDist 1 (Measure.dirac (0 : ℝ)) (fun _ ↦ a) (fun _ ↦ b) = |a - b| := fun a b ↦ by
    rw [lpDist_one_eq_integral_abs_sub, integral_dirac]
  have hS_sep : IsLpSeparated 1 (Measure.dirac (0 : ℝ)) (2 * (1 / 2 : ℝ)) (S : Set (ℝ → ℝ)) := by
    rw [isLpSeparated_iff]; intro a ha b hb hab
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact (hab rfl).elim | (rw [hdist_dirac]; norm_num)
  exact ⟨inferInstance, hpdim, (by exact_mod_cast hS_card : (S.card : ℕ∞) = 3) ▸
    card_le_lpPackingNumber hS_sub hS_sep, hne, hhauss⟩

private lemma lpDist_zero_const_three_halves {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    lpDist 1 ν (fun _ : α ↦ (0 : ℝ)) (fun _ : α ↦ (3 / 2 : ℝ) * ε) = (3 / 2 : ℝ) * ε := by
  rw [lpDist_one_eq_integral_abs_sub]
  simp only [zero_sub, abs_neg, integral_const, probReal_univ, one_smul]
  exact abs_of_pos (mul_pos (by norm_num) hε)

/-- Exact $L^1(\nu)$ covering number evaluation on a two-point separated constant class:
for $V = \{0, \frac{3}{2}\varepsilon\}$, $N(\varepsilon, V, L^1(\nu)) = 2$. -/
private theorem internalLpCoveringNumber_two_point_witness {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    internalLpCoveringNumber 1 ν ε ({(fun _ : α ↦ (0 : ℝ)), (fun _ : α ↦ (3 / 2 : ℝ) * ε)} :
      Set (α → ℝ)) = 2 := by
  classical
  let f₀ : α → ℝ := fun _ ↦ 0; let f₁ : α → ℝ := fun _ ↦ (3 / 2 : ℝ) * ε
  have hne_pt : Nonempty α := by
    by_contra hemp; have h1 : ν Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp), measure_empty] at h1
    exact one_ne_zero h1.symm
  obtain ⟨a₀⟩ := hne_pt
  have hne_f : f₀ ≠ f₁ := fun h ↦ by have h0 := congrFun h a₀; dsimp [f₀, f₁] at h0; linarith
  have hdist01 : lpDist 1 ν f₀ f₁ = (3 / 2 : ℝ) * ε := lpDist_zero_const_three_halves ν hε
  have hdist10 : lpDist 1 ν f₁ f₀ = (3 / 2 : ℝ) * ε := (lpDist_comm 1 ν f₁ f₀).trans hdist01
  have hcard : ({f₀, f₁} : Finset (α → ℝ)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_f]), Finset.card_singleton]
  refine le_antisymm ?_ ?_
  · have hcov : ∀ f ∈ ({f₀, f₁} : Set (α → ℝ)), ∃ g ∈ ({f₀, f₁} : Finset (α → ℝ)),
        lpDist 1 ν f g < ε := by
      rintro f (rfl | rfl)
      · exact ⟨f₀, by simp, by simpa [lpDist_self one_ne_zero] using hε⟩
      · exact ⟨f₁, by simp, by simpa [lpDist_self one_ne_zero] using hε⟩
    exact (internalLpCoveringNumber_le_card (by simp) hcov).trans_eq (by simp [hcard])
  · simp only [internalLpCoveringNumber_def, le_iInf_iff]
    intro C hC_sub hC_cov
    obtain ⟨g₀, hg₀C, hd₀⟩ := hC_cov f₀ (by simp [f₀])
    obtain ⟨g₁, hg₁C, hd₁⟩ := hC_cov f₁ (by simp [f₁])
    have hg₀ : g₀ = f₀ := (hC_sub hg₀C).elim id fun h ↦ by rw [h, hdist01] at hd₀; linarith
    have hg₁ : g₁ = f₁ := (hC_sub hg₁C).elim (fun h ↦ by rw [h, hdist10] at hd₁; linarith) id
    exact (by exact_mod_cast hcard : ({f₀, f₁} : Finset (α → ℝ)).card = (2 : ℕ∞)) ▸
      Nat.cast_le.mpr (Finset.card_le_card (Finset.insert_subset (hg₀ ▸ hg₀C)
        (Finset.singleton_subset_iff.mpr (hg₁ ▸ hg₁C))))

/-- Exact $L^1(\nu)$ $(2\varepsilon)$-packing number on the two-point class
$V = \{0, \frac{3}{2}\varepsilon\}$: $M(2\varepsilon, V, L^1(\nu)) = 1$. -/
private theorem lpPackingNumber_two_mul_two_point_witness {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    lpPackingNumber 1 ν (2 * ε) ({(fun _ : α ↦ (0 : ℝ)), (fun _ : α ↦ (3 / 2 : ℝ) * ε)} :
      Set (α → ℝ)) = 1 := by
  let f₀ : α → ℝ := fun _ ↦ 0; let f₁ : α → ℝ := fun _ ↦ (3 / 2 : ℝ) * ε
  have hdist01 : lpDist 1 ν f₀ f₁ = (3 / 2 : ℝ) * ε := lpDist_zero_const_three_halves ν hε
  have hdist10 : lpDist 1 ν f₁ f₀ = (3 / 2 : ℝ) * ε := (lpDist_comm 1 ν f₁ f₀).trans hdist01
  refine le_antisymm (iSup₂_le fun S hS_sub ↦ iSup_le fun hS_sep ↦
    Nat.cast_le.mpr (Finset.card_le_one.mpr fun a ha b hb ↦ ?_))
    (Order.one_le_iff_pos.mpr (lpPackingNumber_pos_iff.mpr ⟨f₀, by simp [f₀]⟩))
  by_contra hab; have hsep := hS_sep ha hb hab
  rcases hS_sub ha with rfl | rfl <;> rcases hS_sub hb with rfl | rfl
  · exact (hab rfl).elim
  · rw [hdist01] at hsep; linarith
  · rw [hdist10] at hsep; linarith
  · exact (hab rfl).elim

/-- Concrete separation witness on $\mathbb{R}$ showing that the factor-$2$ gap in
$M(2\varepsilon, V, L^1(\nu)) \le N(\varepsilon, V, L^1(\nu))$ is strict. -/
private theorem exists_internalLpCoveringNumber_gt_lpPackingNumber_two_mul_witness {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (V : Set (ℝ → ℝ)),
      internalLpCoveringNumber 1 ν ε V = 2 ∧ lpPackingNumber 1 ν (2 * ε) V = 1 ∧
      lpPackingNumber 1 ν (2 * ε) V < internalLpCoveringNumber 1 ν ε V := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance,
    {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (3 / 2 : ℝ) * ε)},
    internalLpCoveringNumber_two_point_witness (Measure.dirac (0 : ℝ)) hε,
    lpPackingNumber_two_mul_two_point_witness (Measure.dirac (0 : ℝ)) hε, ?_⟩
  rw [internalLpCoveringNumber_two_point_witness _ hε,
    lpPackingNumber_two_mul_two_point_witness _ hε]
  decide
end Witnesses
end ProbabilityTheory
