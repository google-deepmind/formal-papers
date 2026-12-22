module

public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.HalfspaceVC
public import PaperLib.Probability.EmpiricalProcess.RealizableVC

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error-Set VC Invariance and Explicit Disjoint-Set Realizable VC Tail Bounds

Binary concept-class VC dimension (`ProbabilityTheory.conceptVCDim`), error-set families
(`ProbabilityTheory.errorSetFamily`) with exact shattering, VC-dimension, and countable
pointwise-separability invariance under target label flipping and right-intersection, and the
explicit exponential realizable VC tail inequality for sample-disjoint sets of large measure
(`ProbabilityTheory.HasVCDimLe.measureReal_exists_disjoint_gt_le`).

## Main declarations

- `ProbabilityTheory.conceptSupportClass`, `ProbabilityTheory.conceptSupportClass_def`,
  `ProbabilityTheory.mem_conceptSupportClass_iff`, `ProbabilityTheory.conceptVCDim`,
  `ProbabilityTheory.conceptVCDim_def`, `ProbabilityTheory.errorSetFamily`,
  `ProbabilityTheory.errorSetFamily_def`, `ProbabilityTheory.mem_errorSetFamily_iff`:
  positive-label support sets, binary concept-class VC dimension, and disagreement (error) set
  families relative to a target concept.
- `ProbabilityTheory.shattersSet_errorSetFamily_iff`,
  `ProbabilityTheory.shattersSet_errorSetFamily_iff_conceptSupportClass`,
  `ProbabilityTheory.vcDim_errorSetFamily`, `ProbabilityTheory.HasVCDimLe.errorSetFamily_iff`,
  `ProbabilityTheory.HasVCDimLe.inter_right`,
  `ProbabilityTheory.HasCountablePointwiseDense.inter_right`,
  `ProbabilityTheory.HasCountablePointwiseDense.errorSetFamily`: stability of shattering,
  VC dimension, and countable pointwise density under label flipping and set intersection.
- `ProbabilityTheory.HasVCDimLe.measureReal_exists_disjoint_gt_le`: explicit distribution-free
  realizable VC tail bound $2(13/\varepsilon)^{2d} \exp(-\varepsilon N / 4)$ for possibly
  uncountable measurable VC classes admitting a countable pointwise-dense subclass of indicators.
- `ProbabilityTheory.exists_nontrivial_disjoint_vc_witness`: concrete non-degenerate witness on
  `([0, 1], volume.restrict [0, 1])` with closed left half-rays.

## References

* Divit Rawal, Nikita Zhivotovskiy, *Majority-of-Three is Optimal*, arXiv:2606.13614 (2026)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Binary Concept Classes, Error-Set Families, and VC Invariance -/

section BinaryConceptsAndInvariance

/-- Positive-label support sets $\{x \mid f(x) = 1\}$ of a binary concept class
$\mathcal{F} \subseteq (\alpha \to \mathrm{Fin}\,2)$. -/
def conceptSupportClass {α : Type*} (ℱ : Set (α → Fin 2)) : Set (Set α) :=
  (fun f : α → Fin 2 ↦ {x | f x = 1}) '' ℱ

/-- Definitional expansion of `conceptSupportClass`. -/
theorem conceptSupportClass_def {α : Type*} (ℱ : Set (α → Fin 2)) :
    conceptSupportClass ℱ = (fun f : α → Fin 2 ↦ {x | f x = 1}) '' ℱ := by
  rw [conceptSupportClass]

/-- Membership characterization for `conceptSupportClass`. -/
@[simp, grind =] theorem mem_conceptSupportClass_iff {α : Type*} {ℱ : Set (α → Fin 2)}
    {C : Set α} :
    C ∈ conceptSupportClass ℱ ↔ ∃ f ∈ ℱ, {x | f x = 1} = C := by
  rw [conceptSupportClass_def]; rfl

/-- Vapnik–Chervonenkis dimension of a binary concept class
$\mathcal{F} \subseteq (\alpha \to \mathrm{Fin}\,2)$. -/
def conceptVCDim {α : Type*} (ℱ : Set (α → Fin 2)) : ℕ∞ :=
  vcDim (conceptSupportClass ℱ)

/-- Definitional expansion of `conceptVCDim`. -/
theorem conceptVCDim_def {α : Type*} (ℱ : Set (α → Fin 2)) :
    conceptVCDim ℱ = vcDim (conceptSupportClass ℱ) := by
  rw [conceptVCDim]

/-- Family of disagreement (error) sets $\{\{x \mid f(x) \ne f^\star(x)\} : f \in \mathcal{F}\}$
relative to a target concept $f^\star : \alpha \to \mathrm{Fin}\,2$. -/
def errorSetFamily {α : Type*} (ℱ : Set (α → Fin 2)) (fStar : α → Fin 2) : Set (Set α) :=
  (fun f : α → Fin 2 ↦ {x | f x ≠ fStar x}) '' ℱ

/-- Definitional expansion of `errorSetFamily`. -/
theorem errorSetFamily_def {α : Type*} (ℱ : Set (α → Fin 2)) (fStar : α → Fin 2) :
    errorSetFamily ℱ fStar = (fun f : α → Fin 2 ↦ {x | f x ≠ fStar x}) '' ℱ := by
  rw [errorSetFamily]

/-- Membership characterization for `errorSetFamily`. -/
@[simp, grind =] theorem mem_errorSetFamily_iff {α : Type*} {ℱ : Set (α → Fin 2)}
    {fStar : α → Fin 2} {C : Set α} :
    C ∈ errorSetFamily ℱ fStar ↔ ∃ f ∈ ℱ, {x | f x ≠ fStar x} = C := by
  rw [errorSetFamily_def]; rfl

private lemma fin2_ne_iff_eq_one_sub (a b : Fin 2) : a ≠ b ↔ a = 1 - b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin2_one_sub_ne (b : Fin 2) : (1 - b : Fin 2) ≠ b := by
  fin_cases b <;> decide

/-- `errorSetFamily ℱ fStar` shatters $S$ if and only if every binary labeling
$g : \alpha \to \mathrm{Fin}\,2$ is realized on $S$ by some $f \in \mathcal{F}$, independently
of $f^\star$. -/
theorem shattersSet_errorSetFamily_iff {α : Type*} {ℱ : Set (α → Fin 2)}
    (fStar : α → Fin 2) {S : Set α} :
    ShattersSet (errorSetFamily ℱ fStar) S ↔ ∀ g : α → Fin 2, ∃ f ∈ ℱ, ∀ x ∈ S, f x = g x := by
  classical
  refine ⟨fun hshat g ↦ ?_, fun hreal T hT ↦ ?_⟩
  · obtain ⟨_, hmem, hEq⟩ :=
      hshat (show {x ∈ S | g x ≠ fStar x} ⊆ S from sep_subset _ _)
    obtain ⟨f, hf, rfl⟩ := mem_errorSetFamily_iff.mp hmem
    refine ⟨f, hf, fun x hxS ↦ ?_⟩
    have hmem' : x ∈ S ∩ {x | f x ≠ fStar x} ↔ x ∈ {x ∈ S | g x ≠ fStar x} := by rw [hEq]
    simp only [mem_inter_iff, mem_ofPred_eq, hxS, true_and] at hmem'
    rw [fin2_ne_iff_eq_one_sub (f x), fin2_ne_iff_eq_one_sub (g x)] at hmem'
    by_cases h1 : g x = 1 - fStar x
    · rw [h1, hmem'.mpr h1]
    · have hfx : fStar x = 0 ∨ fStar x = 1 := by omega
      have hgx : g x = 0 ∨ g x = 1 := by omega
      have hffx : f x = 0 ∨ f x = 1 := by omega
      rcases hfx with hfx | hfx <;> rcases hgx with hgx | hgx <;>
        rcases hffx with hffx | hffx <;> simp_all
  · obtain ⟨f, hf, hagree⟩ := hreal (fun x ↦ if x ∈ T then 1 - fStar x else fStar x)
    refine ⟨{x | f x ≠ fStar x}, mem_errorSetFamily_iff.mpr ⟨f, hf, rfl⟩, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxS, hne⟩
      have ha := hagree x hxS
      by_cases hxT : x ∈ T
      · exact hxT
      · exfalso; rw [ite_eq_right hxT] at ha; exact hne ha
    · intro x hxT
      have hxS := hT hxT
      refine ⟨hxS, ?_⟩
      rw [mem_ofPred_eq, hagree x hxS, ite_eq_left hxT]
      exact fin2_one_sub_ne (fStar x)

/-- Shattering of `errorSetFamily ℱ fStar` coincides with shattering of `conceptSupportClass ℱ`. -/
theorem shattersSet_errorSetFamily_iff_conceptSupportClass {α : Type*} {ℱ : Set (α → Fin 2)}
    (fStar : α → Fin 2) {S : Set α} :
    ShattersSet (errorSetFamily ℱ fStar) S ↔ ShattersSet (conceptSupportClass ℱ) S := by
  have h1 : conceptSupportClass ℱ = errorSetFamily ℱ 0 := by
    ext C
    simp only [mem_conceptSupportClass_iff, mem_errorSetFamily_iff]
    constructor <;> rintro ⟨f, hf, rfl⟩ <;> refine ⟨f, hf, ?_⟩ <;> ext x <;>
      rcases (by omega : f x = 0 ∨ f x = 1) with h | h <;> simp [h]
  rw [h1, shattersSet_errorSetFamily_iff fStar, shattersSet_errorSetFamily_iff 0]

/-- Exact invariance `vcDim (errorSetFamily ℱ fStar) = conceptVCDim ℱ` for every $f^\star$. -/
@[simp] theorem vcDim_errorSetFamily {α : Type*} (ℱ : Set (α → Fin 2)) (fStar : α → Fin 2) :
    vcDim (errorSetFamily ℱ fStar) = conceptVCDim ℱ := by
  rw [vcDim_def, conceptVCDim_def, vcDim_def]
  simp_rw [shattersSet_errorSetFamily_iff_conceptSupportClass]

/-- Bounded VC dimension transfers between `errorSetFamily ℱ fStar` and `conceptSupportClass ℱ`. -/
theorem HasVCDimLe.errorSetFamily_iff {α : Type*} {ℱ : Set (α → Fin 2)} (fStar : α → Fin 2)
    {d : ℕ} :
    HasVCDimLe (errorSetFamily ℱ fStar) d ↔ HasVCDimLe (conceptSupportClass ℱ) d := by
  simp_rw [hasVCDimLe_def, shattersSet_errorSetFamily_iff_conceptSupportClass]

/-- Intersecting every set in $\mathcal{C}$ with a fixed set $G$ preserves `HasVCDimLe`. -/
theorem HasVCDimLe.inter_right {α : Type*} {𝒞 : Set (Set α)} {d : ℕ} (hvc : HasVCDimLe 𝒞 d)
    (G : Set α) :
    HasVCDimLe ((fun R : Set α ↦ R ∩ G) '' 𝒞) d := by
  intro S hS hshat
  obtain ⟨_, ⟨R₀, _, rfl⟩, hS_eq⟩ := hshat (Subset.rfl : (S : Set α) ⊆ S)
  have hSG : (S : Set α) ⊆ G := fun x hx ↦ (hS_eq ▸ hx).2.2
  refine hvc S hS fun T hT ↦ ?_
  obtain ⟨_, ⟨R, hR, rfl⟩, hEq⟩ := hshat hT
  refine ⟨R, hR, Subset.antisymm (fun x ⟨hxS, hxR⟩ ↦ ?_) (fun x hxT ↦ ?_)⟩
  · exact hEq ▸ ⟨hxS, ⟨hxR, hSG hxS⟩⟩
  · have hx := hEq.symm ▸ hxT
    exact ⟨hx.1, hx.2.1⟩

/-- Intersecting every set in $\mathcal{C}$ with $G$ preserves `HasCountablePointwiseDense`. -/
theorem HasCountablePointwiseDense.inter_right {α : Type*} {𝒞 : Set (Set α)}
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞)) (G : Set α) :
    HasCountablePointwiseDense (indicatorClass ((fun R : Set α ↦ R ∩ G) '' 𝒞)) := by
  classical
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let mulG : (α → ℝ) → (α → ℝ) := fun f x ↦ f x * G.indicator (1 : α → ℝ) x
  refine ⟨mulG '' ℱ₀, ?_, hcnt.image mulG, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨R, hR, rfl⟩ := mem_indicatorClass_iff.mp (hsub hf)
    refine ⟨R ∩ G, ⟨R, hR, rfl⟩, ?_⟩
    ext x; by_cases hxR : x ∈ R <;> by_cases hxG : x ∈ G <;> simp [mulG, hxR, hxG]
  · rintro _ ⟨_, ⟨R, hR, rfl⟩, rfl⟩
    obtain ⟨u, hu, hlimR⟩ := hlim (R.indicator (1 : α → ℝ)) (indicator_mem_indicatorClass hR)
    refine ⟨fun k ↦ mulG (u k), fun k ↦ mem_image_of_mem mulG (hu k), fun x ↦ ?_⟩
    have hind : (R ∩ G).indicator (1 : α → ℝ) x =
        R.indicator (1 : α → ℝ) x * G.indicator (1 : α → ℝ) x := by
      by_cases hxR : x ∈ R <;> by_cases hxG : x ∈ G <;> simp [hxR, hxG]
    dsimp only
    rw [hind]
    exact (hlimR x).mul_const _

/-- Passing from `conceptSupportClass ℱ` to `errorSetFamily ℱ fStar` preserves
`HasCountablePointwiseDense` of the indicator class for any target $f^\star$. -/
theorem HasCountablePointwiseDense.errorSetFamily {α : Type*} {ℱ : Set (α → Fin 2)}
    (hsep : HasCountablePointwiseDense (indicatorClass (conceptSupportClass ℱ)))
    (fStar : α → Fin 2) :
    HasCountablePointwiseDense (indicatorClass (errorSetFamily ℱ fStar)) := by
  classical
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let flip : (α → ℝ) → (α → ℝ) := fun f x ↦ if fStar x = 1 then 1 - f x else f x
  refine ⟨flip '' ℱ₀, ?_, hcnt.image flip, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨_, hmem, rfl⟩ := mem_indicatorClass_iff.mp (hsub hf)
    obtain ⟨g, hg, rfl⟩ := mem_conceptSupportClass_iff.mp hmem
    refine ⟨{x | g x ≠ fStar x}, mem_errorSetFamily_iff.mpr ⟨g, hg, rfl⟩, ?_⟩
    ext x
    rcases (by omega : g x = 0 ∨ g x = 1) with hgx | hgx <;>
      rcases (by omega : fStar x = 0 ∨ fStar x = 1) with hfx | hfx <;>
      simp [flip, hgx, hfx]
  · rintro _ ⟨_, hmem, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_errorSetFamily_iff.mp hmem
    obtain ⟨u, hu, hlimg⟩ := hlim ({x | g x = 1}.indicator (1 : α → ℝ))
      ⟨{x | g x = 1}, mem_conceptSupportClass_iff.mpr ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨fun k ↦ flip (u k), fun k ↦ mem_image_of_mem flip (hu k), fun x ↦ ?_⟩
    dsimp only
    by_cases hfx : fStar x = 1
    · have hind : ({x | g x ≠ fStar x} : Set α).indicator (1 : α → ℝ) x =
          1 - ({x | g x = 1} : Set α).indicator (1 : α → ℝ) x := by
        rcases (by omega : g x = 0 ∨ g x = 1) with hgx | hgx <;> simp [hfx, hgx]
      simpa [flip, hfx, hind] using tendsto_const_nhds.sub (hlimg x)
    · have hind : ({x | g x ≠ fStar x} : Set α).indicator (1 : α → ℝ) x =
          ({x | g x = 1} : Set α).indicator (1 : α → ℝ) x := by
        rcases (by omega : g x = 0 ∨ g x = 1) with hgx | hgx <;>
          rcases (by omega : fStar x = 0 ∨ fStar x = 1) with hfx2 | hfx2 <;> simp_all
      simpa [flip, hfx, hind] using hlimg x

end BinaryConceptsAndInvariance

/-! ### 2. Explicit Disjoint-Set Realizable VC Tail Inequality -/

section DisjointVCTailBound

private lemma exists_countable_subfamily_of_pointwiseDense {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsFiniteMeasure Q] {𝒞 : Set (Set α)}
    (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞)) :
    ∃ 𝒞₀ : Set (Set α), 𝒞₀ ⊆ 𝒞 ∧ 𝒞₀.Countable ∧
      ∀ (N : ℕ) (ε : ℝ),
        {Y : Fin N → α | ∃ R ∈ 𝒞, (∀ i : Fin N, Y i ∉ R) ∧ ε < Q.real R} =
          {Y : Fin N → α | ∃ R ∈ 𝒞₀, (∀ i : Fin N, Y i ∉ R) ∧ ε < Q.real R} := by
  classical
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  let pick : (α → ℝ) → Set α :=
    fun f ↦ if h : f ∈ indicatorClass 𝒞 then Classical.choose h else ∅
  have hpick_mem : ∀ f ∈ ℱ₀, pick f ∈ 𝒞 := fun f hf ↦ by
    have h := hsub hf
    simp only [pick, dite_eq_left h]
    exact (Classical.choose_spec h).1
  have hpick_ind : ∀ f ∈ ℱ₀, (pick f).indicator (1 : α → ℝ) = f := fun f hf ↦ by
    have h := hsub hf
    simp only [pick, dite_eq_left h]
    exact (Classical.choose_spec h).2
  refine ⟨pick '' ℱ₀, ?_, hcnt.image pick, fun N ε ↦ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hpick_mem f hf
  · rintro Y ⟨R, hR, hdisj, hεR⟩
    obtain ⟨u, hu, hlimR⟩ := hlim (R.indicator (1 : α → ℝ)) (indicator_mem_indicatorClass hR)
    have hev_notMem : ∀ᶠ k in atTop, ∀ i : Fin N, Y i ∉ pick (u k) := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      have htend : Tendsto (fun k ↦ (pick (u k)).indicator (1 : α → ℝ) (Y i)) atTop (𝓝 0) := by
        have hzero : R.indicator (1 : α → ℝ) (Y i) = 0 := indicator_of_notMem (hdisj i) 1
        rw [← hzero]
        exact (hlimR (Y i)).congr fun k ↦ (congrFun (hpick_ind (u k) (hu k)) (Y i)).symm
      refine (htend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun k hk hmem ↦ ?_
      rw [indicator_of_mem hmem] at hk
      norm_num at hk
    have hev_meas : ∀ᶠ k in atTop, ε < Q.real (pick (u k)) := by
      have htend_int : Tendsto (fun k ↦ ∫ x, (pick (u k)).indicator (1 : α → ℝ) x ∂Q)
          atTop (𝓝 (∫ x, R.indicator (1 : α → ℝ) x ∂Q)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun k ↦
            (measurable_one.indicator (hmeas _ (hpick_mem (u k) (hu k)))).aestronglyMeasurable)
          (integrable_const (1 : ℝ)) (fun k ↦ ae_of_all Q fun x ↦ ?_) (ae_of_all Q fun x ↦ ?_)
        · by_cases hx : x ∈ pick (u k) <;> simp [hx]
        · exact (hlimR x).congr fun k ↦ (congrFun (hpick_ind (u k) (hu k)) x).symm
      have htend_real : Tendsto (fun k ↦ Q.real (pick (u k))) atTop (𝓝 (Q.real R)) := by
        refine (htend_int.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq ?_
        · simp [hmeas _ (hpick_mem (u k) (hu k))]
        · simp [hmeas R hR]
      exact htend_real.eventually (eventually_gt_nhds hεR)
    obtain ⟨k, hk1, hk2⟩ := (hev_notMem.and hev_meas).exists
    exact ⟨pick (u k), mem_image_of_mem pick (hu k), hk1, hk2⟩
  · rintro Y ⟨R, ⟨f, hf, rfl⟩, hdisj, hεR⟩
    exact ⟨pick f, hpick_mem f hf, hdisj, hεR⟩

private lemma numeric_realizable_vc_bound {d N : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hN : 0 < N) :
    2 * ((Real.exp 1 * (2 * N) / d) ^ d * Real.exp (-(Real.log 2 / 2) * ε * N)) ≤
      2 * (13 / ε) ^ (2 * d) * Real.exp (-ε * (N : ℝ) / 4) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := Real.log 2 / 2 - 1 / 4
  have hc_pos : (1 : ℝ) / 11 < c := by dsimp [c]; linarith [Real.log_two_gt_d9]
  let x : ℝ := ε * (N : ℝ) / (d : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hcx_le : x * Real.exp (-c * x) ≤ 11 := by
    have hexp : c * x ≤ Real.exp (c * x) := by linarith [Real.add_one_le_exp (c * x)]
    rw [show (-c * x : ℝ) = -(c * x) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    calc x = 1 * x := (one_mul x).symm
      _ ≤ (11 * c) * x := mul_le_mul_of_nonneg_right (by linarith) hx_nn
      _ = 11 * (c * x) := by ring
      _ ≤ 11 * Real.exp (c * x) := mul_le_mul_of_nonneg_left hexp (by norm_num)
  have hbase : Real.exp 1 * (2 * (N : ℝ)) / (d : ℝ) * Real.exp (-c * x) ≤ (13 / ε) ^ 2 := by
    rw [show Real.exp 1 * (2 * (N : ℝ)) / (d : ℝ) * Real.exp (-c * x) =
        (2 * Real.exp 1 / ε) * (x * Real.exp (-c * x)) by dsimp [x]; field_simp]
    have h2e : 2 * Real.exp 1 / ε ≤ 6 / ε :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_one_lt_three]) hε0.le
    have hmul : (2 * Real.exp 1 / ε) * (x * Real.exp (-c * x)) ≤ (6 / ε) * 11 :=
      mul_le_mul h2e hcx_le (by positivity) (by positivity)
    have hsq : (6 / ε) * 11 ≤ (13 / ε) ^ 2 := by
      rw [div_pow, show (6 / ε) * 11 = (66 * ε) / ε ^ 2 by field_simp; ring]
      exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg ε)
    exact hmul.trans hsq
  have hpow : ((Real.exp 1 * (2 * (N : ℝ)) / (d : ℝ)) * Real.exp (-c * x)) ^ d ≤
      ((13 / ε) ^ 2) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  rw [mul_pow, ← exp_natCast_mul, ← pow_mul] at hpow
  have hexp_split : Real.exp (-(Real.log 2 / 2) * ε * (N : ℝ)) =
      Real.exp ((d : ℝ) * (-c * x)) * Real.exp (-ε * (N : ℝ) / 4) := by
    rw [← Real.exp_add]; congr 1; dsimp [c, x]; field_simp; ring
  rw [hexp_split]
  calc 2 * ((Real.exp 1 * (2 * (N : ℝ)) / (d : ℝ)) ^ d *
        (Real.exp ((d : ℝ) * (-c * x)) * Real.exp (-ε * (N : ℝ) / 4)))
      = 2 * (((Real.exp 1 * (2 * (N : ℝ)) / (d : ℝ)) ^ d * Real.exp ((d : ℝ) * (-c * x))) *
          Real.exp (-ε * (N : ℝ) / 4)) := by ring
    _ ≤ 2 * ((13 / ε) ^ (2 * d) * Real.exp (-ε * (N : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) zero_le_two
    _ = 2 * (13 / ε) ^ (2 * d) * Real.exp (-ε * (N : ℝ) / 4) := by ring

/-- **Explicit distribution-free realizable VC tail bound**: for any probability measure $Q$,
any measurable set family $\mathcal{C}$ with `HasVCDimLe 𝒞 d` ($d \ge 1$) admitting a countable
pointwise-dense subclass of indicators, any $N \in \mathbb{N}$, and any $\varepsilon \in (0, 1]$,
\[
  Q^{\otimes N}\bigl(\exists R \in \mathcal{C},\
    R \cap \{Y_1, \dots, Y_N\} = \emptyset \;\wedge\; Q(R) > \varepsilon\bigr)
  \le 2 \left(\frac{13}{\varepsilon}\right)^{2d} \exp(-\varepsilon N / 4).
\] -/
theorem HasVCDimLe.measureReal_exists_disjoint_gt_le {α : Type*} [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] {𝒞 : Set (Set α)} {d : ℕ}
    (hd : 1 ≤ d) (hvc : HasVCDimLe 𝒞 d) (hmeas : ∀ R ∈ 𝒞, MeasurableSet R)
    (hsep : HasCountablePointwiseDense (indicatorClass 𝒞))
    (N : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin N ↦ Q).real
        {Y : Fin N → α | ∃ R ∈ 𝒞, (∀ i : Fin N, Y i ∉ R) ∧ ε < Q.real R} ≤
      2 * (13 / ε) ^ (2 * d) * Real.exp (-ε * (N : ℝ) / 4) := by
  by_cases hrhs : 1 ≤ 2 * (13 / ε) ^ (2 * d) * Real.exp (-ε * (N : ℝ) / 4)
  · exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans hrhs
  · push Not at hrhs
    have h13 : (169 : ℝ) ≤ (13 / ε) ^ (2 * d) := by
      have hbase13 : (13 : ℝ) ≤ 13 / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
      have hpow2 : (13 : ℝ) ^ 2 ≤ (13 / ε) ^ (2 * d) :=
        (pow_le_pow_left₀ (by norm_num) hbase13 2).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      linarith
    have hexp_lt : Real.exp (-ε * (N : ℝ) / 4) < 1 / 338 := by nlinarith
    have hexp_gt : (338 : ℝ) < Real.exp (ε * (N : ℝ) / 4) := by
      rw [show (-ε * (N : ℝ) / 4 : ℝ) = -(ε * (N : ℝ) / 4) by ring, Real.exp_neg] at hexp_lt
      exact (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mp hexp_lt |>.trans_eq' (by norm_num)
    have heN_gt : (20 : ℝ) < ε * (N : ℝ) := by
      have hexp5 : Real.exp 5 < 338 := by
        calc Real.exp 5 = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
          _ = Real.exp 1 ^ 5 := exp_natCast_mul 5 1
          _ < 3 ^ 5 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
          _ < 338 := by norm_num
      linarith [Real.exp_lt_exp.mp (hexp5.trans hexp_gt)]
    have heN_ge4 : 4 ≤ (N : ℝ) * ε := by linarith
    have hN_pos : 0 < N := by
      by_contra! hN0
      rw [Nat.eq_zero_of_le_zero hN0, Nat.cast_zero, mul_zero] at heN_gt
      linarith
    have hd2N : d ≤ 2 * N := by
      have hexpd_lt : Real.exp (d : ℝ) < (13 / ε) ^ (2 * d) := by
        have h1 : Real.exp (d : ℝ) = Real.exp 1 ^ d := by rw [← exp_natCast_mul, mul_one]
        have h2 : Real.exp 1 ^ d < (13 ^ 2) ^ d :=
          pow_lt_pow_left₀ (Real.exp_one_lt_three.trans (by norm_num)) (Real.exp_pos 1).le
            (by omega)
        rw [← pow_mul] at h2
        exact (h1 ▸ h2).trans_le (pow_le_pow_left₀ (by norm_num)
          ((le_div_iff₀ hε0).mpr (by nlinarith)) (2 * d))
      have hexp_N : (13 / ε) ^ (2 * d) < Real.exp ((N : ℝ) / 4) := by
        have hlt_eN : (13 / ε) ^ (2 * d) < Real.exp (ε * (N : ℝ) / 4) := by
          rw [show (-ε * (N : ℝ) / 4 : ℝ) = -(ε * (N : ℝ) / 4) by ring, Real.exp_neg] at hrhs
          have h1 : (13 / ε) ^ (2 * d) < Real.exp (ε * (N : ℝ) / 4) / 2 := by
            rw [lt_div_iff₀ zero_lt_two]
            calc (13 / ε) ^ (2 * d) * 2
                = (2 * (13 / ε) ^ (2 * d) * (Real.exp (ε * (N : ℝ) / 4))⁻¹) *
                    Real.exp (ε * (N : ℝ) / 4) := by
                  rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]; ring
              _ < 1 * Real.exp (ε * (N : ℝ) / 4) :=
                  mul_lt_mul_of_pos_right hrhs (Real.exp_pos _)
              _ = Real.exp (ε * (N : ℝ) / 4) := one_mul _
          linarith [Real.exp_pos (ε * (N : ℝ) / 4)]
        exact hlt_eN.trans_le (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg N) hε1)
            (by norm_num)))
      have hd_lt : (d : ℝ) < (N : ℝ) / 4 := Real.exp_lt_exp.mp (hexpd_lt.trans hexp_N)
      have hd_lt2 : (d : ℝ) < ((2 * N : ℕ) : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp hd_lt2).le
    obtain ⟨𝒞₀, h𝒞₀_sub, h𝒞₀_cnt, h𝒞₀_eq⟩ :=
      exists_countable_subfamily_of_pointwiseDense Q hmeas hsep
    rw [h𝒞₀_eq N ε]
    have hcount_bound :=
      (hvc.mono_left h𝒞₀_sub).measureReal_exists_consistent_error_gt_le_sum_choose
        Q hN_pos h𝒞₀_cnt (fun R hR ↦ hmeas R (h𝒞₀_sub hR)) heN_ge4
    have hchoose : (∑ k ∈ Finset.range (d + 1), ((2 * N).choose k : ℝ)) ≤
        (Real.exp 1 * (2 * N) / d) ^ d := by
      simpa [Nat.cast_mul, mul_assoc, mul_left_comm] using
        sum_choose_le_exp_mul_div_pow (n := 2 * N) hd hd2N
    have hpow2 : (2 : ℝ) ^ (-(N : ℝ) * ε / 2) = Real.exp (-(Real.log 2 / 2) * ε * N) := by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      ring
    have hstep : 2 * (∑ k ∈ Finset.range (d + 1), ((2 * N).choose k : ℝ)) *
          (2 : ℝ) ^ (-(N : ℝ) * ε / 2) ≤
        2 * ((Real.exp 1 * (2 * N) / d) ^ d * Real.exp (-(Real.log 2 / 2) * ε * N)) := by
      rw [hpow2]
      calc 2 * (∑ k ∈ Finset.range (d + 1), ((2 * N).choose k : ℝ)) *
            Real.exp (-(Real.log 2 / 2) * ε * N)
          ≤ 2 * (Real.exp 1 * (2 * N) / d) ^ d * Real.exp (-(Real.log 2 / 2) * ε * N) := by
            gcongr
        _ = 2 * ((Real.exp 1 * (2 * N) / d) ^ d * Real.exp (-(Real.log 2 / 2) * ε * N)) := by ring
    exact hcount_bound.trans (hstep.trans (numeric_realizable_vc_bound hd hε0 hε1 hN_pos))

end DisjointVCTailBound

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Non-degenerate intended-domain witness for `vcDim` and `measureReal_exists_disjoint_gt_le`:
on `ℝ` equipped with the uniform probability measure `volume.restrict (Set.Icc (0 : ℝ) 1)` and the
uncountable family `closedLeftHalfRays` (`vcDim = 1`), the indicator class admits a countable
pointwise-dense subclass and satisfies the explicit disjoint-set realizable VC tail inequality. -/
theorem exists_nontrivial_disjoint_vc_witness (N : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Nontrivial ℝ ∧
      let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      IsProbabilityMeasure P ∧
      vcDim closedLeftHalfRays = 1 ∧
      HasCountablePointwiseDense (indicatorClass closedLeftHalfRays) ∧
      (Measure.pi fun _ : Fin N ↦ P).real
          {Y : Fin N → ℝ | ∃ R ∈ closedLeftHalfRays, (∀ i : Fin N, Y i ∉ R) ∧ ε < P.real R} ≤
        2 * (13 / ε) ^ 2 * Real.exp (-ε * (N : ℝ) / 4) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hsep : HasCountablePointwiseDense (indicatorClass closedLeftHalfRays) := by
    refine ⟨(fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) '' Set.univ, ?_,
      (Set.countable_univ.image _), ?_⟩
    · rintro _ ⟨q, _, rfl⟩
      exact ⟨Set.Iic (q : ℝ), ⟨q, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨u, _, hu_gt, hu_tend⟩ := exists_seq_rat_strictAnti_tendsto t
      refine ⟨fun k ↦ (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ),
        fun k ↦ ⟨u k, mem_univ _, rfl⟩, fun x ↦ ?_⟩
      dsimp only
      by_cases hxt : x ≤ t
      · have hev : ∀ k, (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ) x = 1 := fun k ↦
          indicator_of_mem (hxt.trans (hu_gt k).le) 1
        simp [hev, hxt]
      · have htx : t < x := lt_of_not_ge hxt
        have hev : ∀ᶠ k in atTop, (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ) x = 0 :=
          (hu_tend.eventually (eventually_lt_nhds htx)).mono fun k hk ↦
            indicator_of_notMem (not_le_of_gt hk) 1
        have hzero : (Set.Iic t).indicator (1 : ℝ → ℝ) x = 0 := indicator_of_notMem hxt 1
        rw [hzero]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
  have hmeas : ∀ R ∈ closedLeftHalfRays, MeasurableSet R := by
    rintro _ ⟨t, rfl⟩; exact measurableSet_Iic
  have hbound := hasVCDimLe_closedLeftHalfRays_one.measureReal_exists_disjoint_gt_le
    P le_rfl hmeas hsep N hε0 hε1
  exact ⟨inferInstance, hP, vcDim_closedLeftHalfRays, hsep, hbound⟩

end Witness

end ProbabilityTheory
