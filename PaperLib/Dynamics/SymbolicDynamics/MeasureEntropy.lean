/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import PaperLib.InformationTheory.Entropy.Shannon

import PaperLib.InformationTheory.Entropy.Polymatroid

/-!
# Shift-Invariant Measures, Finite-Window Shannon Entropy, and Measures of Maximal Entropy

This module develops shift-invariant measures, finite-window Shannon entropy, measure-theoretic
entropy, the upper variational bound, entropic Følner convergence, and measures of maximal entropy
for subshifts `SymbolicDynamics.FullShift.MulSubshift A G` over monoids and groups. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because `MulSubshift A G` uses left shifts `(mulShift g x) h = x (g * h)`, the finite-window
Shannon entropy `F ↦ X.finsetEntropy μ F` of any shift-invariant measure `μ` is invariant under
left translation `F ↦ g • F`. Combining this with Shearer's entropic covering inequality from
`PaperLib.InformationTheory.Entropy.Polymatroid` shows that along every right Følner sequence `F`,
the normalized finite-window entropies converge to and have infimum equal to `X.measureEntropy μ`,
bounded above by `X.topEntropy`.

## Main definitions

* `SymbolicDynamics.FullShift.IsMulShiftInvariantMeasure`: shift-invariance predicate requiring
  `MeasurePreserving (X.restrictShift g) μ μ` for every `g : G`.
* `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy`: finite-window Shannon entropy
  $H_\mu(X, F)$ of `μ` pushed forward along coordinate projection `X → (F → A)`.
* `SymbolicDynamics.FullShift.MulSubshift.measureEntropy`: amenable Kolmogorov–Sinai
  measure-theoretic entropy $h_\mu(X)$ as the infimum of `X.finsetEntropy μ F / F.card` over
  nonempty finite windows `F`.
* `SymbolicDynamics.FullShift.MulSubshift.IsMeasureOfMaximalEntropy`: shift-invariant probability
  measures attaining `X.measureEntropy μ = X.topEntropy`.

## Main results

* `SymbolicDynamics.FullShift.isMulShiftInvariantMeasure_dirac_of_fixed`,
  `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_dirac`,
  `SymbolicDynamics.FullShift.MulSubshift.measureEntropy_dirac`: Dirac measure invariance and
  entropy vanishing.
* `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_nonneg`,
  `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_mono`,
  `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_le_log_card`,
  `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_eq_log_card_iff`: monotonicity, admissible
  block bound, and uniform-cylinder characterization of maximal finite-window entropy.
* `SymbolicDynamics.FullShift.MulSubshift.measureEntropy_le_topEntropy`,
  `SymbolicDynamics.FullShift.MulSubshift.isMeasureOfMaximalEntropy_of_topEntropy_eq_zero`:
  upper variational bound $h_\mu(X) \le h_{\mathrm{top}}(X)$ and zero-entropy criterion.
* `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_smul`,
  `SymbolicDynamics.FullShift.MulSubshift.finsetEntropy_div_le`,
  `SymbolicDynamics.FullShift.MulSubshift.measureEntropy_of_finite`,
  `SymbolicDynamics.FullShift.MulSubshift.tendsto_measureEntropy_of_isRightFoelnerSeq`,
  `SymbolicDynamics.FullShift.MulSubshift.measureEntropy_eq_iInf_of_isRightFoelnerSeq`:
  left-translation invariance, entropic Shearer inequality, finite-group formula, and right Følner
  convergence.
* `SymbolicDynamics.FullShift.exists_isMeasureOfMaximalEntropy_pos_bool_zmod_two`,
  `SymbolicDynamics.FullShift.exists_invariant_not_isMeasureOfMaximalEntropy_bool_zmod_two`,
  `SymbolicDynamics.FullShift.exists_not_isMulShiftInvariantMeasure_bool_zmod_two`: explicit
  evaluations and separation examples on `Bool` over `Multiplicative (ZMod 2)`.

## References

* David Kerr and Hanfeng Li, *Ergodic Theory: Independence and Dichotomies*, Springer Monographs
  in Mathematics, Springer, Cham, 2016, `doi:10.1007/978-3-319-49847-8`.
* Tomasz Downarowicz, *Entropy in Dynamical Systems*, New Mathematical Monographs, vol. 18,
  Cambridge University Press, 2011, `doi:10.1017/cbo9780511976155`.
* Donald S. Ornstein and Benjamin Weiss, *Entropy and isomorphism theorems for actions of amenable
  groups*, J. Anal. Math. **48** (1987), no. 1, 1–141, `doi:10.1007/bf02790325`.
* J. C. Kieffer, *A Generalized Shannon–McMillan Theorem for the Action of an Amenable Group on a
  Probability Space*, Ann. Probab. **3** (1975), no. 6, 1031–1037, `doi:10.1214/aop/1176996230`.
* Francois Ledrappier and Peter Walters, *A Relativised Variational Principle for Continuous
  Transformations*, J. London Math. Soc. (2) **16** (1977), no. 3, 568–576,
  `doi:10.1112/jlms/s2-16.3.568`.
* Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics **79**,
  Springer, New York, 1982, `doi:10.1007/978-1-4612-5775-2`.
* Jacob Raymond, *Shifts of Finite Type on Locally Finite Groups*, arXiv:2304.07582 (2023)
  (source licensed under CC BY 4.0).

## Tags

symbolic dynamics, subshift, shift-invariant measure, Shannon entropy, measure-theoretic entropy,
Følner sequence, variational principle
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Measurability and Shearer-Følner convergence helpers -/

section MeasureHelpers

private lemma card_filter_inv_mul_mem {G : Type*} [Group G] [DecidableEq G] (E F : Finset G)
    (x : F) : ((F * E⁻¹).filter fun g : G ↦ g⁻¹ * x.val ∈ E).card = E.card := by
  have heq : (F * E⁻¹).filter (fun g : G ↦ g⁻¹ * x.val ∈ E) = E.image (fun e ↦ x.val * e⁻¹) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨_, hgx⟩ ↦ ⟨g⁻¹ * x.val, hgx, by simp⟩, fun ⟨e, he, hge⟩ ↦
      ⟨hge ▸ Finset.mul_mem_mul x.property (Finset.mem_inv.mpr ⟨e, he, rfl⟩), by simp [← hge, he]⟩⟩
  rw [heq, Finset.card_image_of_injective E fun _ _ h ↦ inv_injective (mul_left_cancel h)]

private lemma tendsto_div_card_sInf_of_isRightFoelnerSeq {G : Type*} [Group G] {φ : Finset G → ℝ}
    (hnn : ∀ F : Finset G, F.Nonempty → 0 ≤ φ F)
    (hsh : ∀ [DecidableEq G] {E F : Finset G}, E.Nonempty → F.Nonempty →
      φ F / (F.card : ℝ) ≤ ((F * E⁻¹).card : ℝ) / (F.card : ℝ) * (φ E / (E.card : ℝ)))
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    Tendsto (fun n ↦ φ (F n) / ((F n).card : ℝ)) atTop
      (𝓝 (sInf {r : ℝ | ∃ E : Finset G, E.Nonempty ∧ r = φ E / (E.card : ℝ)})) := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ E : Finset G, E.Nonempty ∧ r = φ E / (E.card : ℝ)}
  have hS_ne : S.Nonempty := ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨E, hE, rfl⟩; exact div_nonneg (hnn E hE) (Nat.cast_nonneg _)⟩
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦
    hb.trans_le (csInf_le hS_bdd ⟨F n, hF.nonempty n, rfl⟩), fun b hb ↦ ?_⟩
  obtain ⟨r, ⟨E, hE, rfl⟩, hrb⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hb
  have hlim : Tendsto (fun n ↦ ((F n * E⁻¹).card : ℝ) / ((F n).card : ℝ) * (φ E / (E.card : ℝ)))
      atTop (𝓝 (φ E / (E.card : ℝ))) := by
    simpa only [one_mul] using (hF.tendsto_card_mul_inv_div_one hE).mul_const (φ E / (E.card : ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds hrb)] with n hn
  exact (hsh hE (hF.nonempty n)).trans_lt hn

private lemma sInf_eq_iInf_of_tendsto_ge {L : ℝ} {a : ℕ → ℝ} (hge : ∀ n, L ≤ a n)
    (htend : Tendsto a atTop (𝓝 L)) : L = ⨅ n : ℕ, a n := by
  have hbdd : BddBelow (Set.range a) := ⟨L, by rintro _ ⟨n, rfl⟩; exact hge n⟩
  exact le_antisymm (le_ciInf hge) (ge_of_tendsto' htend fun n ↦ ciInf_le hbdd n)

private lemma univ_mul_inv_eq_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {E : Finset G} (hE : E.Nonempty) : (Finset.univ : Finset G) * E⁻¹ = Finset.univ := by
  ext g; simp only [Finset.mem_univ, iff_true]
  obtain ⟨e, he⟩ := hE
  rw [show g = (g * e) * e⁻¹ by simp]
  exact Finset.mul_mem_mul (Finset.mem_univ (g * e)) (Finset.mem_inv.mpr ⟨e, he, rfl⟩)

private lemma measurable_restrictShift {A G : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [Monoid G] (X : MulSubshift A G) (g : G) : Measurable (X.restrictShift g) :=
  (measurable_pi_iff.mpr fun h ↦
    (measurable_pi_apply (g * h)).comp measurable_subtypeVal :
      Measurable fun (x : X) (h : G) ↦ x.val (g * h)).subtype_mk

private lemma measurable_blockProj {A G : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [Monoid G] (X : MulSubshift A G) (F : Finset G) :
    Measurable (fun (x : X) (g : F) ↦ x.val g.val) :=
  measurable_pi_iff.mpr fun g ↦ (measurable_pi_apply g.val).comp measurable_subtypeVal

private lemma shannonEntropyReal_fintype_eq {Y : Type*} (inst₁ inst₂ : Fintype Y)
    [MeasurableSpace Y] (ν : Measure Y) :
    @InformationTheory.shannonEntropyReal Y inst₁ _ ν =
      @InformationTheory.shannonEntropyReal Y inst₂ _ ν := by
  cases Subsingleton.elim inst₁ inst₂; rfl

end MeasureHelpers

/-! ### 2. Shift-invariant measures, finite-window entropy, and uniform-cylinder criterion -/

section InvariantMeasure
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [Monoid G]

/-- A measure `μ` on `X : MulSubshift A G` is **shift-invariant** if every `X.restrictShift g`
preserves `μ`. -/
@[expose] def IsMulShiftInvariantMeasure (X : MulSubshift A G) (μ : Measure X) : Prop :=
  ∀ g : G, MeasurePreserving (X.restrictShift g) μ μ

/-- Definitional unfolding of `IsMulShiftInvariantMeasure`. -/
theorem isMulShiftInvariantMeasure_def (X : MulSubshift A G) (μ : Measure X) :
    IsMulShiftInvariantMeasure X μ = ∀ g : G, MeasurePreserving (X.restrictShift g) μ μ := rfl

/-- Characterization of `IsMulShiftInvariantMeasure`. -/
theorem isMulShiftInvariantMeasure_iff {X : MulSubshift A G} {μ : Measure X} :
    IsMulShiftInvariantMeasure X μ ↔ ∀ g : G, MeasurePreserving (X.restrictShift g) μ μ := Iff.rfl

/-- The Dirac measure at a shift-fixed configuration `x : X` is shift-invariant. -/
theorem isMulShiftInvariantMeasure_dirac_of_fixed {X : MulSubshift A G} {x : X}
    (hx : ∀ g : G, X.restrictShift g x = x) :
    IsMulShiftInvariantMeasure X (Measure.dirac x) := fun g ↦
  ⟨measurable_restrictShift X g, by rw [Measure.map_dirac' (measurable_restrictShift X g) x, hx g]⟩

end InvariantMeasure

section FinsetEntropyMonoid
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [Finite A] [Monoid G]

/-- The **finite-window Shannon entropy** $H_\mu(X, F)$ of a measure `μ` on `X : MulSubshift A G`
over `F : Finset G`, defined via the coordinate projection `X → (F → A)`. -/
@[expose] def MulSubshift.finsetEntropy (X : MulSubshift A G) (μ : Measure X)
    (F : Finset G) : ℝ :=
  @InformationTheory.shannonEntropyReal (F → A) (Fintype.ofFinite (F → A)) _
    (μ.map fun (x : X) (g : F) ↦ x.val g.val)

/-- Definitional unfolding of `MulSubshift.finsetEntropy`. -/
theorem MulSubshift.finsetEntropy_def (X : MulSubshift A G) (μ : Measure X) (F : Finset G) :
    X.finsetEntropy μ F =
      @InformationTheory.shannonEntropyReal (F → A) (Fintype.ofFinite (F → A)) _
        (μ.map fun (x : X) (g : F) ↦ x.val g.val) := rfl

end FinsetEntropyMonoid

section FinsetEntropyFintype

/-- When `[Fintype A]` and `[DecidableEq G]` are in scope, `X.finsetEntropy μ F` equals
`InformationTheory.shannonEntropyReal` of the `F`-coordinate pushforward. -/
theorem MulSubshift.finsetEntropy_eq_shannonEntropyReal {A G : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [Fintype A] [Monoid G] [DecidableEq G] (X : MulSubshift A G)
    (μ : Measure X) (F : Finset G) :
    X.finsetEntropy μ F =
      InformationTheory.shannonEntropyReal (μ.map fun (x : X) (g : F) ↦ x.val g.val) := by
  rw [MulSubshift.finsetEntropy_def]; exact shannonEntropyReal_fintype_eq _ _ _

end FinsetEntropyFintype

section FinsetEntropyProps
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [Finite A] [Monoid G]

/-- For any probability measure `μ` on `X`, `X.finsetEntropy μ F` is nonnegative. -/
theorem MulSubshift.finsetEntropy_nonneg (X : MulSubshift A G) (μ : Measure X)
    [IsProbabilityMeasure μ] (F : Finset G) : 0 ≤ X.finsetEntropy μ F := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal]
  exact InformationTheory.shannonEntropyReal_nonneg _

/-- Finite-window entropy of a Dirac measure vanishes. -/
@[simp]
theorem MulSubshift.finsetEntropy_dirac [MeasurableSingletonClass A] (X : MulSubshift A G)
    (x : X) (F : Finset G) : X.finsetEntropy (Measure.dirac x) F = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal,
    Measure.map_dirac' (measurable_blockProj X F) x, InformationTheory.shannonEntropyReal_dirac]

/-- Finite-window entropy is monotone under inclusion of finite subsets. -/
theorem MulSubshift.finsetEntropy_mono [MeasurableSingletonClass A] (X : MulSubshift A G)
    (μ : Measure X) [IsProbabilityMeasure μ] {E F : Finset G} (hEF : E ⊆ F) :
    X.finsetEntropy μ E ≤ X.finsetEntropy μ F := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal,
    MulSubshift.finsetEntropy_eq_shannonEntropyReal]
  let r : (F → A) → (E → A) := fun w e ↦ w ⟨e.val, hEF e.property⟩
  have hr : Measurable r :=
      measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (⟨e.val, hEF e.property⟩ : ↥F)
  rw [show (fun (x : X) (e : E) ↦ x.val e.val) = r ∘ fun (x : X) (f : F) ↦ x.val f.val from rfl,
    ← Measure.map_map hr (measurable_blockProj X F)]
  exact InformationTheory.shannonEntropyReal_map_le _ hr

private lemma finsetEntropy_eq_admissible_shannon [MeasurableSingletonClass A] (X : MulSubshift A G)
    (μ : Measure X) [IsProbabilityMeasure μ] (F : Finset G)
    [Fintype (admissibleBlocks (X : Set (G → A)) F)] :
    X.finsetEntropy μ F =
      InformationTheory.shannonEntropyReal
        (μ.map fun x : X ↦ (⟨fun g : F ↦ x.val g.val,
          mem_admissibleBlocks_iff.mpr ⟨x.val, x.property, rfl⟩⟩ :
          admissibleBlocks (X : Set (G → A)) F)) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal]
  let πB : X → admissibleBlocks (X : Set (G → A)) F :=
    fun x ↦ ⟨fun g : F ↦ x.val g.val, mem_admissibleBlocks_iff.mpr ⟨x.val, x.property, rfl⟩⟩
  let νB : Measure (admissibleBlocks (X : Set (G → A)) F) := μ.map πB
  have hmap : μ.map (fun (x : X) (g : F) ↦ x.val g.val) = νB.map Subtype.val :=
    (Measure.map_map measurable_subtypeVal ((measurable_blockProj X F).subtype_mk)).symm
  rw [hmap]
  calc
    InformationTheory.shannonEntropyReal (νB.map Subtype.val)
      = InformationTheory.shannonEntropyReal ((νB.toPMF.map Subtype.val).toMeasure) :=
          congrArg InformationTheory.shannonEntropyReal <|
            (congrArg (Measure.map Subtype.val) νB.toPMF_toMeasure.symm).trans
              (PMF.toMeasure_map Subtype.val νB.toPMF measurable_subtypeVal)
    _ = InformationTheory.pmfShannonEntropyReal (νB.toPMF.map Subtype.val) :=
          InformationTheory.shannonEntropyReal_toMeasure _
    _ = InformationTheory.pmfShannonEntropyReal νB.toPMF :=
          InformationTheory.pmfShannonEntropyReal_map_of_injective νB.toPMF Subtype.val_injective
    _ = InformationTheory.shannonEntropyReal νB.toPMF.toMeasure :=
          (InformationTheory.shannonEntropyReal_toMeasure _).symm
    _ = InformationTheory.shannonEntropyReal νB :=
          congrArg InformationTheory.shannonEntropyReal νB.toPMF_toMeasure

/-- Finite-window entropy is bounded above by the logarithm of the number of admissible blocks. -/
theorem MulSubshift.finsetEntropy_le_log_card [MeasurableSingletonClass A] (X : MulSubshift A G)
    (μ : Measure X) [IsProbabilityMeasure μ] (F : Finset G) :
    X.finsetEntropy μ F ≤ Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) := by
  let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
  rw [finsetEntropy_eq_admissible_shannon X μ F, Nat.card_eq_fintype_card]
  exact InformationTheory.shannonEntropyReal_le_log_card _

/-- **Uniform-cylinder characterization of maximal finite-window entropy**: for a probability
measure `μ` on `X`, `X.finsetEntropy μ F = Real.log |L_F(X)|` iff every admissible `F`-block
cylinder has equal measure `|L_F(X)|⁻¹`. -/
theorem MulSubshift.finsetEntropy_eq_log_card_iff [MeasurableSingletonClass A] (X : MulSubshift A G)
    (μ : Measure X) [IsProbabilityMeasure μ] (F : Finset G) :
    X.finsetEntropy μ F = Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) ↔
      ∀ w ∈ admissibleBlocks (X : Set (G → A)) F,
        μ {x : X | (fun g : F ↦ x.val g.val) = w} =
          (Nat.card (admissibleBlocks (X : Set (G → A)) F) : ℝ≥0∞)⁻¹ := by
  let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
  let πB : X → admissibleBlocks (X : Set (G → A)) F :=
    fun x ↦ ⟨fun g : F ↦ x.val g.val, ⟨x.val, x.property, rfl⟩⟩
  have hπB : Measurable πB := (measurable_blockProj X F).subtype_mk
  rw [finsetEntropy_eq_admissible_shannon X μ F, Nat.card_eq_fintype_card,
    InformationTheory.shannonEntropyReal_eq_log_card_iff (μ.map πB)]
  have hpre : ∀ (w : F → A) (hw : w ∈ admissibleBlocks (X : Set (G → A)) F),
      πB ⁻¹' ({⟨w, hw⟩} : Set _) = {x : X | (fun g : F ↦ x.val g.val) = w} := fun w hw ↦ by
    ext x; simp [πB, Subtype.ext_iff]
  exact ⟨fun h w hw ↦ by
      have h1 := h ⟨w, hw⟩
      rwa [Measure.map_apply hπB (measurableSet_singleton _), hpre w hw] at h1,
    fun h ⟨w, hw⟩ ↦ by
      rw [Measure.map_apply hπB (measurableSet_singleton _), hpre w hw]; exact h w hw⟩

end FinsetEntropyProps

section FinsetEntropyGroup
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Finite A] [Group G]

/-- Left-invariance of finite-window entropy under shift-invariant measures on a group `G`. -/
theorem MulSubshift.finsetEntropy_smul [DecidableEq G] (X : MulSubshift A G) {μ : Measure X}
    (hμ : IsMulShiftInvariantMeasure X μ) (g : G) (F : Finset G) :
    X.finsetEntropy μ (g • F) = X.finsetEntropy μ F := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal,
    MulSubshift.finsetEntropy_eq_shannonEntropyReal]
  let e : (↥(g • F) → A) ≃ᵐ (F → A) :=
    { toFun := fun w u ↦ w ⟨g * u.val, Finset.smul_mem_smul_finset u.property⟩
      invFun := fun v y ↦ v ⟨g⁻¹ * y.val, by
        rcases Finset.mem_smul_finset.mp y.property with ⟨u, hu, hgu⟩; simpa [← hgu] using hu⟩
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
  rw [← InformationTheory.shannonEntropyReal_map_equiv e,
    Measure.map_map e.measurable (measurable_blockProj X (g • F))]
  have hcomp : (⇑e ∘ fun (x : X) (y : ↥(g • F)) ↦ x.val y.val) =
      (fun (x : X) (u : F) ↦ x.val u.val) ∘ X.restrictShift g := funext fun _ ↦ funext fun _ ↦ rfl
  rw [hcomp, ← Measure.map_map (measurable_blockProj X F) (measurable_restrictShift X g),
    (hμ g).map_eq]

/-- **Entropic Shearer inequality for shift-invariant measures**: for any shift-invariant
probability measure `μ` on `X` over a group `G` and nonempty `E, F : Finset G`,
`H_μ(X, F) / |F| ≤ (|F * E⁻¹| / |F|) * (H_μ(X, E) / |E|)`. -/
theorem MulSubshift.finsetEntropy_div_le [DecidableEq G] (X : MulSubshift A G) {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : IsMulShiftInvariantMeasure X μ) {E F : Finset G}
    (hE : E.Nonempty) (hF : F.Nonempty) :
    X.finsetEntropy μ F / (F.card : ℝ) ≤
      ((F * E⁻¹).card : ℝ) / (F.card : ℝ) * (X.finsetEntropy μ E / (E.card : ℝ)) := by
  -- Step 1: Set up the covering family `T g = {x ∈ F | g⁻¹ x ∈ E}` indexed by `S = F * E⁻¹`.
  let _ : Fintype A := Fintype.ofFinite A
  let ν : Measure (F → A) := μ.map fun (x : X) (u : F) ↦ x.val u.val
  let S : Finset G := F * E⁻¹
  let T : G → Finset F := fun g ↦ Finset.univ.filter fun x : F ↦ g⁻¹ * x.val ∈ E
  have hcov : ∀ x : F, E.card ≤ (S.filter fun g ↦ x ∈ T g).card := fun x ↦ by
    have hfilt : S.filter (fun g ↦ x ∈ T g) = S.filter (fun g ↦ g⁻¹ * x.val ∈ E) := by
      ext g; simp [T]
    rw [hfilt, card_filter_inv_mul_mem E F x]
  have hsh := InformationTheory.natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal ν S T hcov
  -- Step 2: Bound each marginal entropy `subsetEntropyReal ν (T g)` by `X.finsetEntropy μ E`
  -- using shift-invariance of `μ` and data-processing monotonicity.
  have hterm : ∀ g : G, InformationTheory.subsetEntropyReal ν (T g) ≤ X.finsetEntropy μ E :=
    fun g ↦ by
      rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
        MulSubshift.finsetEntropy_eq_shannonEntropyReal]
      have hres : Measurable ((T g).restrict : (F → A) → (T g → A)) :=
        measurable_pi_iff.mpr fun y ↦ measurable_pi_apply y.val
      let ρ : (E → A) → (T g → A) :=
          fun w y ↦ w ⟨g⁻¹ * y.val.val, (Finset.mem_filter.mp y.property).2⟩
      have hρ : Measurable ρ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hmap : ν.map (T g).restrict = (μ.map fun (x : X) (e : E) ↦ x.val e.val).map ρ := by
        rw [Measure.map_map hres (measurable_blockProj X F)]
        have hcomp : ((T g).restrict ∘ fun (x : X) (u : F) ↦ x.val u.val) =
            ρ ∘ (fun (x : X) (e : E) ↦ x.val e.val) ∘ X.restrictShift g := by
          funext x y; simp [ρ, Finset.restrict]
        have hmE := (measurable_blockProj X E).comp (measurable_restrictShift X g)
        rw [hcomp, ← Measure.map_map hρ hmE,
          ← Measure.map_map (measurable_blockProj X E) (measurable_restrictShift X g),
          (hμ g).map_eq]
      rw [hmap]; exact InformationTheory.shannonEntropyReal_map_le _ hρ
  -- Step 3: Sum over `g ∈ S` and divide by `|E| * |F| > 0`.
  have hsum_le : (E.card : ℝ) * X.finsetEntropy μ F ≤ (S.card : ℝ) * X.finsetEntropy μ E := by
    rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal]
    calc (E.card : ℝ) * InformationTheory.shannonEntropyReal ν
        ≤ ∑ g ∈ S, InformationTheory.subsetEntropyReal ν (T g) := hsh
      _ ≤ ∑ _g ∈ S, X.finsetEntropy μ E := Finset.sum_le_sum fun g _ ↦ hterm g
      _ = (S.card : ℝ) * X.finsetEntropy μ E := by rw [Finset.sum_const, nsmul_eq_mul]
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
  calc X.finsetEntropy μ F / (F.card : ℝ)
      = (E.card : ℝ) * X.finsetEntropy μ F / ((E.card : ℝ) * (F.card : ℝ)) := by
        field_simp [hE_pos.ne', hF_pos.ne']
    _ ≤ (S.card : ℝ) * X.finsetEntropy μ E / ((E.card : ℝ) * (F.card : ℝ)) :=
        div_le_div_of_nonneg_right hsum_le (mul_pos hE_pos hF_pos).le
    _ = (S.card : ℝ) / (F.card : ℝ) * (X.finsetEntropy μ E / (E.card : ℝ)) := by ring

end FinsetEntropyGroup

/-! ### 3. Amenable measure-theoretic entropy and maximal entropy measures -/

section MeasureEntropyMonoid
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [Finite A] [Monoid G]

/-- The **measure-theoretic entropy** $h_\mu(X)$ of `μ` on `X : MulSubshift A G`, defined as the
infimum of `X.finsetEntropy μ F / F.card` over all nonempty `F : Finset G`. -/
@[expose] def MulSubshift.measureEntropy (X : MulSubshift A G) (μ : Measure X) : ℝ :=
  sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = X.finsetEntropy μ F / (F.card : ℝ)}

/-- Definitional unfolding of `MulSubshift.measureEntropy`. -/
theorem MulSubshift.measureEntropy_def (X : MulSubshift A G) (μ : Measure X) :
    X.measureEntropy μ =
      sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = X.finsetEntropy μ F / (F.card : ℝ)} := rfl

private lemma MulSubshift.measureEntropySet_bddBelow (X : MulSubshift A G) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    BddBelow {r : ℝ | ∃ F : Finset G, F.Nonempty ∧ r = X.finsetEntropy μ F / (F.card : ℝ)} :=
  ⟨0, by rintro _ ⟨F, _, rfl⟩; exact div_nonneg (X.finsetEntropy_nonneg μ F) (Nat.cast_nonneg _)⟩

/-- Measure-theoretic entropy of any probability measure on `X` is nonnegative. -/
theorem MulSubshift.measureEntropy_nonneg (X : MulSubshift A G) (μ : Measure X)
    [IsProbabilityMeasure μ] : 0 ≤ X.measureEntropy μ :=
  Real.sInf_nonneg fun _ ⟨F, _, hr⟩ ↦
    hr ▸ div_nonneg (X.finsetEntropy_nonneg μ F) (Nat.cast_nonneg _)

/-- For any nonempty finite set `F`, `X.measureEntropy μ ≤ X.finsetEntropy μ F / F.card`. -/
theorem MulSubshift.measureEntropy_le_div (X : MulSubshift A G) (μ : Measure X)
    [IsProbabilityMeasure μ] {F : Finset G} (hF : F.Nonempty) :
    X.measureEntropy μ ≤ X.finsetEntropy μ F / (F.card : ℝ) :=
  csInf_le (X.measureEntropySet_bddBelow μ) ⟨F, hF, rfl⟩

/-- Lower bound characterization of `MulSubshift.measureEntropy`. -/
theorem MulSubshift.le_measureEntropy_iff (X : MulSubshift A G) (μ : Measure X)
    [IsProbabilityMeasure μ] {c : ℝ} :
    c ≤ X.measureEntropy μ ↔
      ∀ F : Finset G, F.Nonempty → c ≤ X.finsetEntropy μ F / (F.card : ℝ) := by
  rw [MulSubshift.measureEntropy_def,
    le_csInf_iff (X.measureEntropySet_bddBelow μ) ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩]
  exact ⟨fun h F hF ↦ h _ ⟨F, hF, rfl⟩, fun h _ ⟨F, hF, hr⟩ ↦ hr ▸ h F hF⟩

/-- Measure-theoretic entropy of any Dirac measure vanishes. -/
@[simp]
theorem MulSubshift.measureEntropy_dirac [MeasurableSingletonClass A] (X : MulSubshift A G)
    (x : X) : X.measureEntropy (Measure.dirac x) = 0 :=
  le_antisymm
    (by simpa using X.measureEntropy_le_div (Measure.dirac x) (Finset.singleton_nonempty 1))
    (X.measureEntropy_nonneg (Measure.dirac x))

/-- **Upper Variational Bound**: every probability measure `μ` on `X` satisfies
`X.measureEntropy μ ≤ X.topEntropy`. -/
theorem MulSubshift.measureEntropy_le_topEntropy [MeasurableSingletonClass A] (X : MulSubshift A G)
    (μ : Measure X) [IsProbabilityMeasure μ] : X.measureEntropy μ ≤ X.topEntropy :=
  (MulSubshift.le_topEntropy_iff X).mpr fun F hF ↦
    (X.measureEntropy_le_div μ hF).trans
      (div_le_div_of_nonneg_right (X.finsetEntropy_le_log_card μ F) (Nat.cast_nonneg _))

/-- A measure `μ` on `X` is a **measure of maximal entropy** if it is a shift-invariant
probability measure attaining `X.measureEntropy μ = X.topEntropy`. -/
@[expose] def MulSubshift.IsMeasureOfMaximalEntropy (X : MulSubshift A G)
    (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ IsMulShiftInvariantMeasure X μ ∧ X.measureEntropy μ = X.topEntropy

/-- Definitional unfolding of `MulSubshift.IsMeasureOfMaximalEntropy`. -/
theorem MulSubshift.isMeasureOfMaximalEntropy_def (X : MulSubshift A G) (μ : Measure X) :
    X.IsMeasureOfMaximalEntropy μ = (IsProbabilityMeasure μ ∧ IsMulShiftInvariantMeasure X μ ∧
      X.measureEntropy μ = X.topEntropy) := rfl

/-- Characterization of `MulSubshift.IsMeasureOfMaximalEntropy`. -/
theorem MulSubshift.isMeasureOfMaximalEntropy_iff {X : MulSubshift A G} {μ : Measure X} :
    X.IsMeasureOfMaximalEntropy μ ↔ IsProbabilityMeasure μ ∧ IsMulShiftInvariantMeasure X μ ∧
      X.measureEntropy μ = X.topEntropy := Iff.rfl

/-- On a zero-entropy subshift, every shift-invariant probability measure is a measure of maximal
entropy. -/
theorem MulSubshift.isMeasureOfMaximalEntropy_of_topEntropy_eq_zero [MeasurableSingletonClass A]
    {X : MulSubshift A G} {μ : Measure X} [IsProbabilityMeasure μ]
    (hinv : IsMulShiftInvariantMeasure X μ) (hzero : X.topEntropy = 0) :
    X.IsMeasureOfMaximalEntropy μ :=
  ⟨inferInstance, hinv,
    le_antisymm (X.measureEntropy_le_topEntropy μ) (hzero ▸ X.measureEntropy_nonneg μ)⟩

end MeasureEntropyMonoid

section MeasureEntropyGroup
variable {A G : Type*} [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Finite A] [Group G]

/-- On a finite group `G`, the measure-theoretic entropy of a shift-invariant probability measure
equals `X.finsetEntropy μ Finset.univ / Fintype.card G`. -/
theorem MulSubshift.measureEntropy_of_finite [Fintype G] (X : MulSubshift A G) {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : IsMulShiftInvariantMeasure X μ) :
    X.measureEntropy μ = X.finsetEntropy μ Finset.univ / (Fintype.card G : ℝ) := by
  classical
  refine le_antisymm ?_ ((MulSubshift.le_measureEntropy_iff X μ).mpr fun E hE ↦ ?_)
  · simpa only [Finset.card_univ] using
      X.measureEntropy_le_div μ (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
  · have hsh := X.finsetEntropy_div_le hμ hE
      (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
    have hGpos : (0 : ℝ) < (Finset.univ : Finset G).card :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    rwa [univ_mul_inv_eq_univ hE, div_self hGpos.ne', one_mul, Finset.card_univ] at hsh

/-- Along any right Følner sequence `F`, the normalized finite-window entropies converge to
`X.measureEntropy μ`. -/
theorem MulSubshift.tendsto_measureEntropy_of_isRightFoelnerSeq (X : MulSubshift A G)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : IsMulShiftInvariantMeasure X μ)
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    Tendsto (fun n ↦ X.finsetEntropy μ (F n) / ((F n).card : ℝ)) atTop
      (𝓝 (X.measureEntropy μ)) :=
  tendsto_div_card_sInf_of_isRightFoelnerSeq
    (φ := fun E ↦ X.finsetEntropy μ E) (fun E _ ↦ X.finsetEntropy_nonneg μ E)
    (fun {_} _ _ hE hF' ↦ X.finsetEntropy_div_le hμ hE hF') hF

/-- Along any right Følner sequence `F`, `X.measureEntropy μ` equals the infimum
`⨅ n, X.finsetEntropy μ (F n) / (F n).card`. -/
theorem MulSubshift.measureEntropy_eq_iInf_of_isRightFoelnerSeq (X : MulSubshift A G)
    {μ : Measure X} [IsProbabilityMeasure μ] (hμ : IsMulShiftInvariantMeasure X μ)
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    X.measureEntropy μ = ⨅ n : ℕ, X.finsetEntropy μ (F n) / ((F n).card : ℝ) :=
  sInf_eq_iInf_of_tendsto_ge (fun n ↦ X.measureEntropy_le_div μ (hF.nonempty n))
    (X.tendsto_measureEntropy_of_isRightFoelnerSeq hμ hF)

end MeasureEntropyGroup

/-! ### 4. Explicit evaluations and separation examples on `Bool` over `ZMod 2` -/

section Evaluations

/-- Positive evaluation for `IsMeasureOfMaximalEntropy` with strictly positive entropy on the full
binary shift over `Multiplicative (ZMod 2)`. -/
theorem exists_isMeasureOfMaximalEntropy_pos_bool_zmod_two :
    ∃ μ : Measure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))),
      0 < (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).measureEntropy μ ∧
        (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).IsMeasureOfMaximalEntropy μ := by
  -- Step 1: Equip the full shift `X` over `Multiplicative (ZMod 2)` with the uniform measure `μ`.
  let X : MulSubshift Bool (Multiplicative (ZMod 2)) := ⊤
  let _ : Fintype X := Fintype.ofFinite X
  have _ : Nonempty X := ⟨⟨fun _ ↦ false, trivial⟩⟩
  let μ : Measure X := (PMF.uniformFintype X).toMeasure
  have hinv : IsMulShiftInvariantMeasure X μ := fun g ↦ by
    refine ⟨measurable_restrictShift X g, ?_⟩
    have hbij : Function.Bijective (X.restrictShift g) :=
      Function.bijective_iff_has_inverse.mpr ⟨X.restrictShift g⁻¹,
        fun x ↦ by
          rw [← MulSubshift.restrictShift_mul, mul_inv_cancel, MulSubshift.restrictShift_one],
        fun x ↦ by
          rw [← MulSubshift.restrictShift_mul, inv_mul_cancel, MulSubshift.restrictShift_one]⟩
    let e : X ≃ X := Equiv.ofBijective (X.restrictShift g) hbij
    have hpmf : (PMF.uniformFintype X).map e = PMF.uniformFintype X := by
      ext y
      rw [PMF.map_apply, tsum_eq_single (e.symm y) fun x hx ↦ by
        have : y ≠ e x := fun h ↦ hx (e.symm_apply_eq.mpr h).symm; simp [this]]
      rw [ite_eq_left (e.apply_symm_apply y).symm]; simp [PMF.uniformFintype_apply]
    have hcoe : (X.restrictShift g : X → X) = e := rfl
    rw [hcoe, PMF.toMeasure_map e (PMF.uniformFintype X) (measurable_restrictShift X g), hpmf]
  -- Step 2: Identify `X` with `Finset.univ → Bool` and compute `X.finsetEntropy μ Finset.univ`.
  let eU : X ≃ᵐ (↥(Finset.univ : Finset (Multiplicative (ZMod 2))) → Bool) :=
    { toFun := fun x u ↦ x.val u.val, invFun := fun w ↦ ⟨fun g ↦ w ⟨g, Finset.mem_univ g⟩, trivial⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_blockProj X Finset.univ
      measurable_invFun := (measurable_pi_iff.mpr fun g ↦
        measurable_pi_apply (⟨g, Finset.mem_univ g⟩ :
          ↥(Finset.univ : Finset (Multiplicative (ZMod 2))))).subtype_mk }
  have hfin_ent : X.finsetEntropy μ Finset.univ = Real.log (Fintype.card X) := by
    rw [MulSubshift.finsetEntropy_eq_shannonEntropyReal]
    change InformationTheory.shannonEntropyReal (μ.map eU) = Real.log (Fintype.card X)
    rw [InformationTheory.shannonEntropyReal_map_equiv eU μ,
      InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
  -- Step 3: Evaluate `X.measureEntropy μ = Real.log 2 = X.topEntropy > 0`.
  have hXcard : Fintype.card X = 4 := by
    rw [Fintype.card_congr eU.toEquiv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_univ, Fintype.card_multiplicative, ZMod.card 2]; norm_num
  have hment : X.measureEntropy μ = Real.log 2 := by
    rw [X.measureEntropy_of_finite hinv, hfin_ent, hXcard, Fintype.card_multiplicative,
      ZMod.card 2, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨μ, by rw [hment]; exact Real.log_pos one_lt_two, inferInstance, hinv, ?_⟩
  rw [hment, topEntropy_top_bool_multiplicative_zmod_two]

/-- Separation example showing shift-invariance alone does not imply maximal entropy: the
all-`false` Dirac measure on the binary shift over `Multiplicative (ZMod 2)` has entropy `0`. -/
theorem exists_invariant_not_isMeasureOfMaximalEntropy_bool_zmod_two :
    ∃ μ : Measure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))),
      IsProbabilityMeasure μ ∧
        IsMulShiftInvariantMeasure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))) μ ∧
          ¬ (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).IsMeasureOfMaximalEntropy μ := by
  let x₀ : (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))) := ⟨fun _ ↦ false, trivial⟩
  refine ⟨Measure.dirac x₀, inferInstance,
    isMulShiftInvariantMeasure_dirac_of_fixed fun _ ↦ rfl, fun hmax ↦ ?_⟩
  have heq := hmax.2.2
  rw [MulSubshift.measureEntropy_dirac, topEntropy_top_bool_multiplicative_zmod_two] at heq
  linarith [Real.log_pos one_lt_two]

/-- Separation example for `IsMulShiftInvariantMeasure`: the Dirac measure at the indicator of
`1` on the binary shift over `Multiplicative (ZMod 2)` is not shift-invariant. -/
theorem exists_not_isMulShiftInvariantMeasure_bool_zmod_two :
    ∃ μ : Measure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))),
      IsProbabilityMeasure μ ∧
        ¬ IsMulShiftInvariantMeasure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))) μ := by
  let x₀ : (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))) := ⟨fun g ↦ decide (g = 1), trivial⟩
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  refine ⟨Measure.dirac x₀, inferInstance, fun hinv ↦ ?_⟩
  have hmap := (hinv g₁).map_eq
  rw [Measure.map_dirac' (measurable_restrictShift _ g₁) x₀] at hmap
  have heq : (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).restrictShift g₁ x₀ = x₀ := by
    by_contra hne
    have h1 := congrArg (fun ν : Measure _ ↦ ν {x₀}) hmap
    simp only [Measure.dirac_apply' _ (measurableSet_singleton x₀),
      Set.indicator_of_mem (Set.mem_singleton x₀),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at h1
    exact zero_ne_one h1
  have hval := congrFun (congrArg Subtype.val heq) 1
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ by have := congrArg Multiplicative.toAdd h; simp [g₁] at this
  exact hg₁_ne (of_decide_eq_true (by simpa [x₀, MulSubshift.coe_restrictShift] using hval))

end Evaluations

end SymbolicDynamics.FullShift
