module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Eluder Dimension and Confidence-Set Width Bounds

This module develops the theory of the eluder dimension for real-valued function classes
$F \subseteq \mathbb{R}^U$, following Russo and Van Roy (2013). It defines pointwise
function-class width, $\varepsilon$-dependence and $\varepsilon$-independence of action
sequences, and the $\varepsilon$-eluder dimension $\dim_{\mathrm{E}}(F, \varepsilon) \in
\mathbb{N}_\infty$, proving all results under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.classWidth`: pointwise diameter of a function class at an action.
- `ProbabilityTheory.IsEpsDependent`, `ProbabilityTheory.IsEpsIndependent`,
  `ProbabilityTheory.IsEpsIndependentSeq`: $\varepsilon$-dependence and $\varepsilon$-independent
  action sequences.
- `ProbabilityTheory.eluderDim`, `ProbabilityTheory.eluderDim_eq_strict`: $\varepsilon$-eluder
  dimension and equivalence between weak ($\varepsilon' \ge \varepsilon$) and strict
  ($\varepsilon' > \varepsilon$) thresholds.
- `ProbabilityTheory.eluderDim_le_choose_two`,
  `ProbabilityTheory.exists_three_func_eluderDim_eq_three`: finite-class bound
  $\dim_{\mathrm{E}}(F, \varepsilon) \le \binom{|F|}{2}$ and sharpness for three functions.
- `ProbabilityTheory.linearActionClass`,
  `ProbabilityTheory.three_halves_pow_le_of_linear_isEpsIndependentSeq`,
  `ProbabilityTheory.eluderDim_linearClass_le`: determinant inequality and logarithmic eluder
  dimension bound on `EuclideanSpace ℝ (Fin d)`.
- `ProbabilityTheory.sqConfidenceSet`, `ProbabilityTheory.card_classWidth_gt_le`,
  `ProbabilityTheory.sum_classWidth_le_of_bounded`,
  `ProbabilityTheory.sum_classWidth_le_of_half_sq_le`: confidence-set width exceedance bound and
  dyadic sum-of-widths bounds.
- `ProbabilityTheory.exists_nontrivial_linear_eluder_witness`: nontrivial $\mathbb{R}^2$ witness.

## Source correspondence

- Section Definition:
  `ProbabilityTheory.classWidth`, `ProbabilityTheory.classWidth_nonneg`,
  `ProbabilityTheory.classWidth_le_iff`, `ProbabilityTheory.classWidth_mono`,
  `ProbabilityTheory.classWidth_le_two_mul`.
- Definitions Proposition
: `ProbabilityTheory.IsEpsDependent`,
  `ProbabilityTheory.IsEpsIndependent`, `ProbabilityTheory.IsEpsIndependentSeq`,
  `ProbabilityTheory.eluderDim`, `ProbabilityTheory.eluderDim_eq_strict`.
- Theorem Proposition:
  `ProbabilityTheory.eluderDim_le_choose_two`,
  `ProbabilityTheory.exists_three_func_eluderDim_eq_three`.
- Theorem: `ProbabilityTheory.linearActionClass`,
  `ProbabilityTheory.three_halves_pow_le_of_linear_isEpsIndependentSeq`,
  `ProbabilityTheory.eluderDim_linearClass_le`,
  `ProbabilityTheory.exists_nontrivial_linear_eluder_witness`.
- Theorems:
  `ProbabilityTheory.sqConfidenceSet`, `ProbabilityTheory.card_classWidth_gt_le`,
  `ProbabilityTheory.sum_classWidth_le_of_bounded`,
  `ProbabilityTheory.sum_classWidth_le_of_half_sq_le`.

## References

* Karthik Sridharan, Seung Won Wilson Yoo, *Online Learning with Unknown Constraints*,
  arXiv:2403.04033 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Function-Class Width -/

section ClassWidth

/-- The pointwise width (diameter) of a real-valued function class `G` at `u : U`, defined as
`sSup {f u - f' u | f, f' ∈ G}`. -/
noncomputable def classWidth {U : Type*} (G : Set (U → ℝ)) (u : U) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u}

/-- Definitional expansion of `classWidth`. -/
theorem classWidth_def {U : Type*} (G : Set (U → ℝ)) (u : U) :
    classWidth G u = sSup {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u} := by rfl

/-- The width of the empty function class is `0`. -/
@[simp]
theorem classWidth_empty {U : Type*} (u : U) : classWidth (∅ : Set (U → ℝ)) u = 0 := by
  rw [classWidth_def]
  have hset : {r : ℝ | ∃ f ∈ (∅ : Set (U → ℝ)), ∃ f' ∈ (∅ : Set (U → ℝ)), r = f u - f' u} = ∅ := by
    ext r; simp
  rw [hset, Real.sSup_empty]

/-- The width of a singleton function class is `0`. -/
@[simp]
theorem classWidth_singleton {U : Type*} (f : U → ℝ) (u : U) :
    classWidth ({f} : Set (U → ℝ)) u = 0 := by
  rw [classWidth_def]
  have hset : {r : ℝ | ∃ f₁ ∈ ({f} : Set (U → ℝ)), ∃ f' ∈ ({f} : Set (U → ℝ)),
      r = f₁ u - f' u} = {0} := by
    ext r; simp
  rw [hset, csSup_singleton]

/-- Function-class width is always nonnegative. -/
theorem classWidth_nonneg {U : Type*} (G : Set (U → ℝ)) (u : U) : 0 ≤ classWidth G u := by
  rw [classWidth_def]
  set S : Set ℝ := {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u}
  by_cases hbdd : BddAbove S
  · by_cases hne : G.Nonempty
    · obtain ⟨f, hf⟩ := hne
      exact le_csSup hbdd ⟨f, hf, f, hf, (sub_self (f u)).symm⟩
    · have hS : S = ∅ := by ext r; simp [S, Set.not_nonempty_iff_eq_empty.mp hne]
      rw [hS, Real.sSup_empty]
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Uniform pointwise boundedness of `G` at `u` implies boundedness above of pairwise
differences. -/
theorem bddAbove_diff_of_abs_le {U : Type*} {G : Set (U → ℝ)} {u : U} {B : ℝ}
    (hB : ∀ f ∈ G, |f u| ≤ B) :
    BddAbove {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u} := by
  refine ⟨2 * B, ?_⟩
  rintro r ⟨f, hf, f', hf', rfl⟩
  linarith [(abs_le.mp (hB f hf)).2, (abs_le.mp (hB f' hf')).1]

/-- Any pairwise difference `f u - f' u` in a bounded class is at most `classWidth G u`. -/
theorem sub_le_classWidth {U : Type*} {G : Set (U → ℝ)} {u : U}
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u})
    {f f' : U → ℝ} (hf : f ∈ G) (hf' : f' ∈ G) :
    f u - f' u ≤ classWidth G u := by
  rw [classWidth_def]; exact le_csSup hbdd ⟨f, hf, f', hf', rfl⟩

/-- Any absolute pairwise difference `|f u - f' u|` in a bounded class is at most
`classWidth G u`. -/
theorem abs_sub_le_classWidth {U : Type*} {G : Set (U → ℝ)} {u : U}
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u})
    {f f' : U → ℝ} (hf : f ∈ G) (hf' : f' ∈ G) :
    |f u - f' u| ≤ classWidth G u :=
  abs_le.mpr ⟨by linarith [sub_le_classWidth hbdd hf' hf], sub_le_classWidth hbdd hf hf'⟩

/-- If every pairwise difference in `G` at `u` is bounded by `c ≥ 0`, then `classWidth G u ≤ c`. -/
theorem classWidth_le {U : Type*} {G : Set (U → ℝ)} {u : U} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ G, ∀ f' ∈ G, f u - f' u ≤ c) : classWidth G u ≤ c := by
  rw [classWidth_def]
  exact Real.sSup_le (by rintro r ⟨f, hf, f', hf', rfl⟩; exact h f hf f' hf') hc

/-- Characterization of `classWidth G u ≤ c` for a bounded class and `0 ≤ c`. -/
theorem classWidth_le_iff {U : Type*} {G : Set (U → ℝ)} {u : U} {c : ℝ} (hc : 0 ≤ c)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u}) :
    classWidth G u ≤ c ↔ ∀ f ∈ G, ∀ f' ∈ G, f u - f' u ≤ c :=
  ⟨fun hle _ hf _ hf' ↦ (sub_le_classWidth hbdd hf hf').trans hle, classWidth_le hc⟩

/-- If `0 ≤ c < classWidth G u`, then there exist `f, f' ∈ G` with `c < f u - f' u`. -/
theorem exists_gt_of_lt_classWidth {U : Type*} {G : Set (U → ℝ)} {u : U} {c : ℝ}
    (hc : 0 ≤ c) (hlt : c < classWidth G u) : ∃ f ∈ G, ∃ f' ∈ G, c < f u - f' u := by
  rw [classWidth_def] at hlt
  set S : Set ℝ := {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u}
  have hne : S.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at hlt; linarith
  have hbdd : BddAbove S := by
    by_contra h; rw [Real.sSup_of_not_bddAbove h] at hlt; linarith
  obtain ⟨r, ⟨f, hf, f', hf', rfl⟩, hcr⟩ := (lt_csSup_iff hbdd hne).mp hlt
  exact ⟨f, hf, f', hf', hcr⟩

/-- Monotonicity of `classWidth` under set inclusion into a bounded function class. -/
theorem classWidth_mono {U : Type*} {G₁ G₂ : Set (U → ℝ)} {u : U} (hsub : G₁ ⊆ G₂)
    (hbdd : BddAbove {r : ℝ | ∃ f ∈ G₂, ∃ f' ∈ G₂, r = f u - f' u}) :
    classWidth G₁ u ≤ classWidth G₂ u :=
  classWidth_le (classWidth_nonneg G₂ u) fun _ hf _ hf' ↦
    sub_le_classWidth hbdd (hsub hf) (hsub hf')

/-- If `|f u| ≤ B` for every `f ∈ G` with `0 ≤ B`, then `classWidth G u ≤ 2 * B`. -/
theorem classWidth_le_two_mul {U : Type*} {G : Set (U → ℝ)} {u : U} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ f ∈ G, |f u| ≤ B) : classWidth G u ≤ 2 * B :=
  classWidth_le (by linarith) fun f hf f' hf' ↦ by
    linarith [(abs_le.mp (h f hf)).2, (abs_le.mp (h f' hf')).1]

end ClassWidth

/-! ### Epsilon-Dependence and Epsilon-Independence -/

section EpsIndependence

/-- An action `u : U` is `ε`-dependent on a history `hist : List U` with respect to `F` if every
pair `f, f' ∈ F` whose $\ell_2$-distance on `hist` is at most `ε` satisfies `f u - f' u ≤ ε`. -/
def IsEpsDependent {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U) (hist : List U) : Prop :=
  ∀ f ∈ F, ∀ f' ∈ F,
    Real.sqrt (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε → f u - f' u ≤ ε

/-- Definitional expansion of `IsEpsDependent`. -/
theorem isEpsDependent_def {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U) (hist : List U) :
    IsEpsDependent F ε u hist =
      (∀ f ∈ F, ∀ f' ∈ F,
        Real.sqrt (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε → f u - f' u ≤ ε) := by rfl

private lemma list_sq_sum_comm {U : Type*} (f f' : U → ℝ) (hist : List U) :
    (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum =
      (hist.map (fun v ↦ (f' v - f v) ^ 2)).sum := by
  congr 1; exact List.map_congr_left fun _ _ ↦ by ring

/-- Equivalence of `IsEpsDependent` with the two-sided absolute-value inequality
`|f u - f' u| ≤ ε`. -/
theorem isEpsDependent_iff_abs {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U) (hist : List U) :
    IsEpsDependent F ε u hist ↔
      ∀ f ∈ F, ∀ f' ∈ F,
        Real.sqrt (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε → |f u - f' u| ≤ ε := by
  rw [isEpsDependent_def]
  refine ⟨fun h f hf f' hf' hd ↦ abs_le.mpr ⟨?_, h f hf f' hf' hd⟩,
    fun h f hf f' hf' hd ↦ (le_abs_self _).trans (h f hf f' hf' hd)⟩
  have h' := h f' hf' f hf (by rwa [← list_sq_sum_comm])
  linarith

/-- For `0 ≤ ε`, `IsEpsDependent` is equivalent to the squared-sum formulation without square
roots. -/
theorem isEpsDependent_iff_sq {U : Type*} (F : Set (U → ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (u : U) (hist : List U) :
    IsEpsDependent F ε u hist ↔
      ∀ f ∈ F, ∀ f' ∈ F,
        (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε ^ 2 → |f u - f' u| ≤ ε := by
  rw [isEpsDependent_iff_abs]
  exact ⟨fun h f hf f' hf' hd ↦ h f hf f' hf' ((Real.sqrt_le_left hε).mpr hd),
    fun h f hf f' hf' hd ↦ h f hf f' hf' ((Real.sqrt_le_left hε).mp hd)⟩

/-- Characterization of `IsEpsDependent` on a `Fin k`-indexed prefix via a `Finset.sum`. -/
theorem isEpsDependent_ofFn_iff {U : Type*} (F : Set (U → ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (u : U) {k : ℕ} (seq : Fin k → U) :
    IsEpsDependent F ε u (List.ofFn seq) ↔
      ∀ f ∈ F, ∀ f' ∈ F,
        (∑ j : Fin k, (f (seq j) - f' (seq j)) ^ 2) ≤ ε ^ 2 → |f u - f' u| ≤ ε := by
  rw [isEpsDependent_iff_sq F hε]
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- An action `u : U` is `ε`-independent of `hist : List U` with respect to `F` if it is not
`ε`-dependent on `hist`. -/
def IsEpsIndependent {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U) (hist : List U) : Prop :=
  ¬ IsEpsDependent F ε u hist

/-- Definitional expansion of `IsEpsIndependent`. -/
theorem isEpsIndependent_def {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U) (hist : List U) :
    IsEpsIndependent F ε u hist = ¬ IsEpsDependent F ε u hist := by rfl

/-- Existential witness characterization of `IsEpsIndependent`. -/
theorem isEpsIndependent_iff_exists {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U)
    (hist : List U) :
    IsEpsIndependent F ε u hist ↔
      ∃ f ∈ F, ∃ f' ∈ F,
        Real.sqrt (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε ∧ ε < f u - f' u := by
  rw [isEpsIndependent_def, isEpsDependent_def]
  simp only [not_forall, not_le, exists_prop]

/-- Two-sided existential witness characterization of `IsEpsIndependent`. -/
theorem isEpsIndependent_iff_exists_abs {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (u : U)
    (hist : List U) :
    IsEpsIndependent F ε u hist ↔
      ∃ f ∈ F, ∃ f' ∈ F,
        Real.sqrt (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε ∧ ε < |f u - f' u| := by
  rw [isEpsIndependent_def, isEpsDependent_iff_abs]
  simp only [not_forall, not_le, exists_prop]

/-- For `0 ≤ ε`, squared-sum existential witness characterization of `IsEpsIndependent`. -/
theorem isEpsIndependent_iff_exists_sq {U : Type*} (F : Set (U → ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    (u : U) (hist : List U) :
    IsEpsIndependent F ε u hist ↔
      ∃ f ∈ F, ∃ f' ∈ F,
        (hist.map (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε ^ 2 ∧ ε < |f u - f' u| := by
  rw [isEpsIndependent_def, isEpsDependent_iff_sq F hε]
  simp only [not_forall, not_le, exists_prop]

/-- Any `ε`-independence witness forces `0 ≤ ε`. -/
theorem nonneg_of_isEpsIndependent {U : Type*} {F : Set (U → ℝ)} {ε : ℝ} {u : U}
    {hist : List U} (h : IsEpsIndependent F ε u hist) : 0 ≤ ε := by
  obtain ⟨_, _, _, _, hle, _⟩ := (isEpsIndependent_iff_exists F ε u hist).mp h
  exact (Real.sqrt_nonneg _).trans hle

/-- `IsEpsIndependent` is monotone in the function class `F`. -/
theorem IsEpsIndependent.mono {U : Type*} {F₁ F₂ : Set (U → ℝ)} {ε : ℝ} {u : U}
    {hist : List U} (h : IsEpsIndependent F₁ ε u hist) (hsub : F₁ ⊆ F₂) :
    IsEpsIndependent F₂ ε u hist := by
  obtain ⟨f, hf, f', hf', hle, hlt⟩ := (isEpsIndependent_iff_exists F₁ ε u hist).mp h
  exact (isEpsIndependent_iff_exists F₂ ε u hist).mpr ⟨f, hsub hf, f', hsub hf', hle, hlt⟩

/-- A finite sequence `seq : Fin m → U` is `ε`-independent with respect to `F` if each entry
`seq i` is `ε`-independent of its strict prefix `(seq 0, ..., seq (i - 1))`. -/
def IsEpsIndependentSeq {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) {m : ℕ}
    (seq : Fin m → U) : Prop :=
  ∀ i : Fin m, IsEpsIndependent F ε (seq i)
    (List.ofFn (fun j : Fin i.val ↦ seq ⟨j.val, lt_trans j.isLt i.isLt⟩))

/-- Definitional expansion of `IsEpsIndependentSeq`. -/
theorem isEpsIndependentSeq_def {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) {m : ℕ}
    (seq : Fin m → U) :
    IsEpsIndependentSeq F ε seq =
      (∀ i : Fin m, IsEpsIndependent F ε (seq i)
        (List.ofFn (fun j : Fin i.val ↦ seq ⟨j.val, lt_trans j.isLt i.isLt⟩))) := by rfl

/-- Every empty sequence is vacuously `ε`-independent. -/
@[simp]
theorem isEpsIndependentSeq_zero {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) (seq : Fin 0 → U) :
    IsEpsIndependentSeq F ε seq := by
  rw [isEpsIndependentSeq_def]; exact fun i ↦ i.elim0

/-- Squared-sum characterization of `IsEpsIndependentSeq` for `0 ≤ ε`. -/
theorem isEpsIndependentSeq_iff_sq {U : Type*} (F : Set (U → ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    {m : ℕ} (seq : Fin m → U) :
    IsEpsIndependentSeq F ε seq ↔
      ∀ i : Fin m, ∃ f ∈ F, ∃ f' ∈ F,
        (∑ j : Fin i.val,
          (f (seq ⟨j.val, lt_trans j.isLt i.isLt⟩) - f' (seq ⟨j.val,
            lt_trans j.isLt i.isLt⟩)) ^ 2) ≤
            ε ^ 2 ∧
        ε < |f (seq i) - f' (seq i)| := by
  simp only [isEpsIndependentSeq_def, isEpsIndependent_iff_exists_sq F hε,
    List.map_ofFn, Function.comp_def, List.sum_ofFn]

/-- `IsEpsIndependentSeq` is monotone in the function class `F`. -/
theorem IsEpsIndependentSeq.mono {U : Type*} {F₁ F₂ : Set (U → ℝ)} {ε : ℝ} {m : ℕ}
    {seq : Fin m → U} (h : IsEpsIndependentSeq F₁ ε seq) (hsub : F₁ ⊆ F₂) :
    IsEpsIndependentSeq F₂ ε seq := by
  rw [isEpsIndependentSeq_def] at h ⊢; exact fun i ↦ (h i).mono hsub

end EpsIndependence

/-! ### Eluder Dimension -/

section EluderDim

/-- The `ε`-eluder dimension of a real-valued function class `F`, defined in `ℕ∞` as the supremum
of lengths `m` of `ε'`-independent sequences over all thresholds `ε' ≥ ε`. -/
noncomputable def eluderDim {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∃ ε' ≥ ε, ∃ seq : Fin m → U, IsEpsIndependentSeq F ε' seq), (m : ℕ∞)

/-- Definitional expansion of `eluderDim`. -/
theorem eluderDim_def {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) :
    eluderDim F ε =
      ⨆ (m : ℕ) (_ : ∃ ε' ≥ ε, ∃ seq : Fin m → U, IsEpsIndependentSeq F ε' seq), (m : ℕ∞) := by
  rfl

/-- An `ε'`-independent sequence of length `m` with `ε ≤ ε'` certifies `m ≤ eluderDim F ε`. -/
theorem le_eluderDim_of_isEpsIndependentSeq {U : Type*} {F : Set (U → ℝ)} {ε ε' : ℝ}
    (hε : ε ≤ ε') {m : ℕ} {seq : Fin m → U} (hseq : IsEpsIndependentSeq F ε' seq) :
    (m : ℕ∞) ≤ eluderDim F ε := by
  rw [eluderDim_def]
  exact le_iSup₂ (f := fun (k : ℕ) (_ : ∃ δ ≥ ε, ∃ s : Fin k → U, IsEpsIndependentSeq F δ s) ↦
    (k : ℕ∞)) m ⟨ε', hε, seq, hseq⟩

/-- Universal characterization of upper bounds on `eluderDim F ε`. -/
theorem eluderDim_le_iff {U : Type*} {F : Set (U → ℝ)} {ε : ℝ} {n : ℕ∞} :
    eluderDim F ε ≤ n ↔
      ∀ (m : ℕ) (ε' : ℝ), ε ≤ ε' → ∀ seq : Fin m → U,
        IsEpsIndependentSeq F ε' seq → (m : ℕ∞) ≤ n := by
  rw [eluderDim_def]
  refine ⟨fun h m ε' hε seq hseq ↦ (le_eluderDim_of_isEpsIndependentSeq hε hseq).trans h,
    fun h ↦ iSup₂_le fun m ⟨ε', hε', seq, hseq⟩ ↦ h m ε' hε' seq hseq⟩

/-- When `eluderDim F ε` is finite, any `ε'`-independent sequence with `ε ≤ ε'` has length at
most `(eluderDim F ε).toNat`. -/
theorem le_toNat_eluderDim_of_isEpsIndependentSeq {U : Type*} {F : Set (U → ℝ)} {ε ε' : ℝ}
    (hε : ε ≤ ε') (hfin : eluderDim F ε ≠ ⊤) {m : ℕ} {seq : Fin m → U}
    (hseq : IsEpsIndependentSeq F ε' seq) : m ≤ (eluderDim F ε).toNat := by
  have h := le_eluderDim_of_isEpsIndependentSeq hε hseq
  rw [← ENat.natCast_toNat hfin] at h
  exact Nat.cast_le.mp h

/-- The eluder dimension is antitone in the threshold `ε`. -/
theorem eluderDim_antitone {U : Type*} (F : Set (U → ℝ)) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    eluderDim F ε₂ ≤ eluderDim F ε₁ :=
  eluderDim_le_iff.mpr fun _ _ hε _ hseq ↦
    le_eluderDim_of_isEpsIndependentSeq (h.trans hε) hseq

/-- The eluder dimension is monotone in the function class `F`. -/
theorem eluderDim_mono {U : Type*} {F₁ F₂ : Set (U → ℝ)} (hsub : F₁ ⊆ F₂) (ε : ℝ) :
    eluderDim F₁ ε ≤ eluderDim F₂ ε :=
  eluderDim_le_iff.mpr fun _ _ hε _ hseq ↦
    le_eluderDim_of_isEpsIndependentSeq hε (hseq.mono hsub)

/-- The eluder dimension of the empty function class is `0`. -/
@[simp]
theorem eluderDim_empty {U : Type*} (ε : ℝ) : eluderDim (∅ : Set (U → ℝ)) ε = 0 := by
  refine le_antisymm (eluderDim_le_iff.mpr fun m ε' _ seq hseq ↦ ?_) (bot_le)
  cases m with
  | zero => exact le_rfl
  | succ k =>
    rw [isEpsIndependentSeq_def] at hseq
    obtain ⟨_, hf, _⟩ := (isEpsIndependent_iff_exists _ _ _ _).mp (hseq 0)
    exact False.elim hf

/-- The eluder dimension of a singleton function class is `0`. -/
@[simp]
theorem eluderDim_singleton {U : Type*} (f : U → ℝ) (ε : ℝ) :
    eluderDim ({f} : Set (U → ℝ)) ε = 0 := by
  refine le_antisymm (eluderDim_le_iff.mpr fun m ε' _ seq hseq ↦ ?_) (bot_le)
  cases m with
  | zero => exact le_rfl
  | succ k =>
    rw [isEpsIndependentSeq_def] at hseq
    obtain ⟨g, hg, g', hg', hle, hlt⟩ := (isEpsIndependent_iff_exists _ _ _ _).mp (hseq 0)
    rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hg', sub_self] at hlt
    linarith [Real.sqrt_nonneg ((List.ofFn (fun j : Fin (0 : Fin (k + 1)).val ↦
      seq ⟨j.val, lt_trans j.isLt (0 : Fin (k + 1)).isLt⟩)).map (fun v ↦ (g v - g' v) ^ 2)).sum]

/-- Replacing `ε' ≥ ε` by the strict inequality `ε' > ε` in the definition of `eluderDim` yields
the exact same value in `ℕ∞`. -/
theorem eluderDim_eq_strict {U : Type*} (F : Set (U → ℝ)) (ε : ℝ) :
    eluderDim F ε =
      ⨆ (m : ℕ) (_ : ∃ ε' > ε, ∃ seq : Fin m → U, IsEpsIndependentSeq F ε' seq), (m : ℕ∞) := by
  refine le_antisymm (eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_)
    (iSup₂_le fun _ ⟨_, hε', _, hseq⟩ ↦ le_eluderDim_of_isEpsIndependentSeq (le_of_lt hε') hseq)
  cases m with
  | zero => exact bot_le
  | succ k =>
    rw [isEpsIndependentSeq_def] at hseq
    have hex : ∀ i : Fin (k + 1), ∃ f ∈ F, ∃ f' ∈ F,
        Real.sqrt ((List.ofFn (fun j : Fin i.val ↦ seq ⟨j.val, lt_trans j.isLt i.isLt⟩)).map
          (fun v ↦ (f v - f' v) ^ 2)).sum ≤ ε' ∧ ε' < f (seq i) - f' (seq i) :=
      fun i ↦ (isEpsIndependent_iff_exists _ _ _ _).mp (hseq i)
    choose f hf f' hf' hdist hgap using hex
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (k + 1) ↦ f i (seq i) - f' i (seq i))
    have hδ₀ : ε' < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hgap i
    let ε'' : ℝ := (ε' + δ₀) / 2
    have hε''_ge : ε' ≤ ε'' := by dsimp [ε'']; linarith
    have hε''_lt : ε'' < δ₀ := by dsimp [ε'']; linarith
    have hε''_gt : ε < ε'' := lt_of_le_of_lt hε' (by dsimp [ε'']; linarith)
    have hseq'' : IsEpsIndependentSeq F ε'' seq := by
      rw [isEpsIndependentSeq_def]
      intro i
      refine (isEpsIndependent_iff_exists _ _ _ _).mpr
        ⟨f i, hf i, f' i, hf' i, (hdist i).trans hε''_ge, ?_⟩
      exact lt_of_lt_of_le hε''_lt (Finset.inf'_le _ (Finset.mem_univ i))
    exact le_iSup₂ (f := fun (n : ℕ) (_ : ∃ δ > ε, ∃ s : Fin n → U,
      IsEpsIndependentSeq F δ s) ↦ (n : ℕ∞)) (k + 1) ⟨ε'', hε''_gt, seq, hseq''⟩

end EluderDim

/-! ### Finite-Class Bound and Pairwise Sharpness -/

section FiniteClass

/-- Every finite function class `F` satisfies `eluderDim F ε ≤ |F|.choose 2` for `0 ≤ ε`. -/
theorem eluderDim_le_choose_two {U : Type*} {F : Set (U → ℝ)} (hF : F.Finite)
    {ε : ℝ} (hε : 0 ≤ ε) :
    eluderDim F ε ≤ ((hF.toFinset.card.choose 2 : ℕ) : ℕ∞) := by
  classical
  refine eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_
  have hε'_nn : 0 ≤ ε' := hε.trans hε'
  choose f hf f' hf' hsum hgap using (isEpsIndependentSeq_iff_sq F hε'_nn seq).mp hseq
  let pair : Fin m → Finset (U → ℝ) := fun i ↦ {f i, f' i}
  have hne : ∀ i : Fin m, f i ≠ f' i := fun i heq ↦ by
    have hg := hgap i; rw [heq, sub_self, abs_zero] at hg; linarith
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)), pair i ∈ hF.toFinset.powersetCard 2 := by
    intro i _
    refine Finset.mem_powersetCard.mpr ⟨fun g hg ↦ ?_, Finset.card_pair (hne i)⟩
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hF.mem_toFinset.mpr (hf i)
    · exact hF.mem_toFinset.mpr (hf' i)
  have hinj : Set.InjOn pair (Finset.univ : Finset (Fin m)) := by
    intro i _ j _ hij
    by_contra hne_ij
    have haux : ∀ a b : Fin m, a < b → pair a = pair b → False := by
      intro a b hab hpab
      have hsq_lt : ε' ^ 2 < (f a (seq a) - f' a (seq a)) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hε'_nn]; exact hgap a)
      have hfa : f a ∈ pair b := by rw [← hpab]; simp [pair]
      have hfa' : f' a ∈ pair b := by rw [← hpab]; simp [pair]
      have hsq_eq : (f b (seq a) - f' b (seq a)) ^ 2 = (f a (seq a) - f' a (seq a)) ^ 2 := by
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hfa hfa'
        rcases hfa with h1 | h1 <;> rcases hfa' with h2 | h2
        · exact False.elim (hne a (h1.trans h2.symm))
        · rw [h1, h2]
        · rw [h1, h2]; ring
        · exact False.elim (hne a (h1.trans h2.symm))
      have hterm := Finset.single_le_sum (f := fun k : Fin b.val ↦
        (f b (seq ⟨k.val, lt_trans k.isLt b.isLt⟩) -
          f' b (seq ⟨k.val, lt_trans k.isLt b.isLt⟩)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨a.val, hab⟩ : Fin b.val))
      linarith [hsum b]
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact haux i j hlt hij
    · exact haux j i hgt hij.symm
  exact Nat.cast_le.mpr <| calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ (hF.toFinset.powersetCard 2).card := Finset.card_le_card_of_injOn pair hmem hinj
    _ = hF.toFinset.card.choose 2 := Finset.card_powersetCard 2 hF.toFinset

/-- Sharpness of `eluderDim_le_choose_two`: there exists a 3-function class `F` on `Fin 3` taking
values in `[-1, 1]` whose `(1/2)`-eluder dimension equals `3 = Nat.choose 3 2`. -/
theorem exists_three_func_eluderDim_eq_three :
    ∃ F : Set (Fin 3 → ℝ), ∃ hF : F.Finite,
      hF.toFinset.card = 3 ∧
      (∀ f ∈ F, ∀ u, f u ∈ Set.Icc (-1 : ℝ) 1) ∧
      eluderDim F (1 / 2) = 3 := by
  classical
  let f₁ : Fin 3 → ℝ := ![1, 1, 0]
  let f₂ : Fin 3 → ℝ := ![0, 0, 1]
  let f₃ : Fin 3 → ℝ := ![1 / 2, 0, 0]
  let F : Set (Fin 3 → ℝ) := {f₁, f₂, f₃}
  have hF : F.Finite := by simp [F]
  have h12 : f₁ ≠ f₂ := fun h ↦ by have := congr_fun h 0; norm_num [f₁, f₂] at this
  have h13 : f₁ ≠ f₃ := fun h ↦ by have := congr_fun h 0; norm_num [f₁, f₃] at this
  have h23 : f₂ ≠ f₃ := fun h ↦ by have := congr_fun h 0; norm_num [f₂, f₃] at this
  have hcard : hF.toFinset.card = 3 := by
    have hto : hF.toFinset = {f₁, f₂, f₃} := by ext g; simp [F]
    rw [hto, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hbd : ∀ f ∈ F, ∀ u : Fin 3, f u ∈ Set.Icc (-1 : ℝ) 1 := by
    intro f hf u
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl <;> fin_cases u <;> norm_num [f₁, f₂, f₃]
  have hseq : IsEpsIndependentSeq F (1 / 2) (id : Fin 3 → Fin 3) := by
    rw [isEpsIndependentSeq_iff_sq F (by norm_num)]
    intro i; fin_cases i
    · exact ⟨f₁, by simp [F], f₂, by simp [F], by simp, by norm_num [f₁, f₂]⟩
    · exact ⟨f₁, by simp [F], f₃, by simp [F], by simp [f₁, f₃]; norm_num, by norm_num [f₁, f₃]⟩
    · exact ⟨f₂, by simp [F], f₃, by simp [F], by simp [Fin.sum_univ_two, f₂, f₃],
        by norm_num [f₂, f₃]⟩
  have hle : eluderDim F (1 / 2) ≤ 3 := by
    have hchoose := eluderDim_le_choose_two hF (ε := (1 / 2 : ℝ)) (by norm_num)
    have h32 : Nat.choose 3 2 = 3 := rfl
    rw [hcard, h32] at hchoose
    exact hchoose
  exact ⟨F, hF, hcard, hbd,
    le_antisymm hle (le_eluderDim_of_isEpsIndependentSeq le_rfl hseq)⟩

end FiniteClass

/-! ### Linear-Class Eluder Dimension Bound -/

section LinearClass

/-- The class of affine functions `a ↦ ⟪w, a⟫_ℝ - b` with `‖w‖ ≤ S` on the closed Euclidean ball
`{a : EuclideanSpace ℝ (Fin d) // ‖a‖ ≤ L}`. -/
def linearActionClass (d : ℕ) (S L b : ℝ) :
    Set ({a : EuclideanSpace ℝ (Fin d) // ‖a‖ ≤ L} → ℝ) :=
  {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ S ∧ ∀ a, f a = @inner ℝ _ _ w a.val - b}

/-- Definitional expansion of `linearActionClass`. -/
theorem linearActionClass_def (d : ℕ) (S L b : ℝ) :
    linearActionClass d S L b =
      {f | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ S ∧ ∀ a, f a = @inner ℝ _ _ w a.val - b} := by rfl

/-- Membership characterization for `linearActionClass`. -/
@[simp]
theorem mem_linearActionClass_iff {d : ℕ} {S L b : ℝ}
    {f : {a : EuclideanSpace ℝ (Fin d) // ‖a‖ ≤ L} → ℝ} :
    f ∈ linearActionClass d S L b ↔
      ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ S ∧ ∀ a, f a = @inner ℝ _ _ w a.val - b := by
  rw [linearActionClass_def]; rfl

private lemma inner_eq_dotProduct {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ _ _ u v = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma norm_sq_eq_dotProduct {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

private lemma posDef_cauchy_schwarz {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (x δ : Fin d → ℝ) (hδ : δ ≠ 0) :
    (δ ⬝ᵥ x) ^ 2 ≤ (x ⬝ᵥ (V⁻¹.mulVec x)) * (δ ⬝ᵥ (V.mulVec δ)) := by
  have hVsymm : V.transpose = V := by simpa using hV.isHermitian.eq
  have hVmul : V * V⁻¹ = 1 :=
    Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
  have hδVδ : 0 < δ ⬝ᵥ (V.mulVec δ) := by
    simpa only [star_trivial] using hV.dotProduct_mulVec_pos hδ
  set y : Fin d → ℝ := V⁻¹.mulVec x
  have hVy : V.mulVec y = x := by simp [y, Matrix.mulVec_mulVec, hVmul]
  have hyx : y ⬝ᵥ x = x ⬝ᵥ (V⁻¹.mulVec x) := dotProduct_comm y x
  have hyVδ : y ⬝ᵥ (V.mulVec δ) = δ ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hVsymm, hVy, dotProduct_comm]
  set t : ℝ := (δ ⬝ᵥ x) / (δ ⬝ᵥ (V.mulVec δ))
  have hquad : 0 ≤ (y - t • δ) ⬝ᵥ (V.mulVec (y - t • δ)) := by
    simpa only [star_trivial] using hV.posSemidef.dotProduct_mulVec_nonneg (y - t • δ)
  have hexpand : (y - t • δ) ⬝ᵥ (V.mulVec (y - t • δ)) =
      x ⬝ᵥ (V⁻¹.mulVec x) - 2 * t * (δ ⬝ᵥ x) + t ^ 2 * (δ ⬝ᵥ (V.mulVec δ)) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hVy, hyVδ, hyx]
    ring
  rw [hexpand] at hquad
  have hmul := mul_nonneg hquad (le_of_lt hδVδ)
  have hid : (x ⬝ᵥ (V⁻¹.mulVec x) - 2 * t * (δ ⬝ᵥ x) + t ^ 2 * (δ ⬝ᵥ (V.mulVec δ))) *
      (δ ⬝ᵥ (V.mulVec δ)) = (x ⬝ᵥ (V⁻¹.mulVec x)) * (δ ⬝ᵥ (V.mulVec δ)) - (δ ⬝ᵥ x) ^ 2 := by
    simp only [t]; field_simp [ne_of_gt hδVδ]; ring
  linarith

private lemma log_three_halves_bounds :
    (1 / 3 : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ 1 / 2 := by
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]⟩
  have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
  have h2 : Real.log (2 / 3) ≤ -1 / 3 :=
    (Real.log_le_log (by norm_num) h1).trans (Real.log_exp _).le
  have h3 : Real.log (2 / 3) = -Real.log (3 / 2) := by rw [← Real.log_inv]; norm_num
  linarith

/-- Matrix determinant inequality for an `ε'`-independent sequence in `EuclideanSpace ℝ (Fin d)`
of norm at most `L` with respect to a class of affine functions `a ↦ ⟪w, a⟫_ℝ - b` with
`‖w‖ ≤ S`. -/
theorem three_halves_pow_le_of_linear_isEpsIndependentSeq {d m : ℕ}
    (hd : 1 ≤ d) {S L b ε ε' : ℝ} (hS : 0 < S) (hL : 0 < L) (hε : 0 < ε) (hε' : ε ≤ ε')
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hF : ∀ f ∈ F, ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ S ∧ ∀ a, f a = @inner ℝ _ _ w a - b)
    {seq : Fin m → EuclideanSpace ℝ (Fin d)} (hnorm : ∀ i, ‖seq i‖ ≤ L)
    (hseq : IsEpsIndependentSeq F ε' seq) :
    (3 / 2 : ℝ) ^ m ≤ (1 + 4 * (m : ℝ) * S ^ 2 * L ^ 2 / ((d : ℝ) * ε ^ 2)) ^ d := by
  have hε'_pos : 0 < ε' := lt_of_lt_of_le hε hε'
  set lam : ℝ := ε ^ 2 / (4 * S ^ 2)
  have hlam : 0 < lam := by positivity
  let x : Fin m → Fin d → ℝ := fun i ↦ WithLp.ofLp (seq i)
  let V : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), Matrix.vecMulVec (x j) (x j)
  have hV_step : ∀ k (hk : k < m), V (k + 1) = V k + Matrix.vecMulVec (x ⟨k, hk⟩) (x ⟨k, hk⟩) := by
    intro k hk; simp only [V, add_assoc]; congr 1
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < k + 1) =
        insert (⟨k, hk⟩ : Fin m) (Finset.univ.filter (fun j : Fin m ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hV_posDef : ∀ k ≤ m, (V k).PosDef := by
    intro k hk
    induction k with
    | zero => rw [show V 0 = lam • (1 : Matrix (Fin d) (Fin d) ℝ) by simp [V]]
              exact Matrix.PosDef.one.smul hlam
    | succ k ih =>
      rw [hV_step k (Nat.lt_of_succ_le hk)]
      simpa using (ih (Nat.le_of_succ_le hk)).add_vecMulVec_self_star (x ⟨k, Nat.lt_of_succ_le hk⟩)
  have hV_quad : ∀ k (v : Fin d → ℝ),
      v ⬝ᵥ ((V k).mulVec v) = lam * (v ⬝ᵥ v) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), (v ⬝ᵥ x j) ^ 2 := by
    intro k v
    simp only [V, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (Matrix.vecMulVec (x j) (x j)).mulVec v = (x j ⬝ᵥ v) • x j := by
      ext r; simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.mul_sum,
        mul_left_comm, mul_comm]
    rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm (x j) v]; ring
  have hdet_lower : ∀ k ≤ m, (3 / 2 : ℝ) ^ k * lam ^ d ≤ (V k).det := by
    intro k hk
    induction k with
    | zero =>
      rw [show V 0 = lam • (1 : Matrix (Fin d) (Fin d) ℝ) by simp [V],
        Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; simp
    | succ k ih =>
      have hk_lt : k < m := Nat.lt_of_succ_le hk
      let idx : Fin m := ⟨k, hk_lt⟩
      have hVk_pd : (V k).PosDef := hV_posDef k (Nat.le_of_succ_le hk)
      rw [hV_step k hk_lt, Matrix.det_add_vecMulVec_eq_mul hVk_pd.isUnit (x idx) (x idx)]
      obtain ⟨f, hf, f', hf', hsum, hgap⟩ :=
        (isEpsIndependentSeq_iff_sq F (le_of_lt hε'_pos) seq).mp hseq idx
      obtain ⟨w, hw, hfw⟩ := hF f hf
      obtain ⟨w', hw', hfw'⟩ := hF f' hf'
      let δe : EuclideanSpace ℝ (Fin d) := w - w'
      let δ : Fin d → ℝ := WithLp.ofLp δe
      have hdiff : ∀ a, f a - f' a = @inner ℝ _ _ δe a := fun a ↦ by
        rw [hfw a, hfw' a, inner_sub_left]; ring
      have hδ_norm : ‖δe‖ ≤ 2 * S :=
        (norm_sub_le w w').trans (by linarith)
      have hδ_dot : δ ⬝ᵥ x idx = f (seq idx) - f' (seq idx) := by
        rw [hdiff, inner_eq_dotProduct]
      have hδ_ne : δ ≠ 0 := fun hzero ↦ by
        have h0 : f (seq idx) - f' (seq idx) = 0 := by rw [← hδ_dot, hzero, zero_dotProduct]
        rw [h0, abs_zero] at hgap; linarith
      have hcs := posDef_cauchy_schwarz hVk_pd (x idx) δ hδ_ne
      have hnum : ε' ^ 2 < (δ ⬝ᵥ x idx) ^ 2 := by
        rw [hδ_dot]
        exact sq_lt_sq.mpr (by rwa [abs_of_pos hε'_pos])
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), (δ ⬝ᵥ x j) ^ 2 =
          ∑ j : Fin k,
            (f (seq ⟨j.val, lt_trans j.isLt hk_lt⟩) -
              f' (seq ⟨j.val, lt_trans j.isLt hk_lt⟩)) ^ 2 := by
        let emb : Fin k ↪ Fin m :=
          ⟨fun j ↦ ⟨j.val, lt_trans j.isLt hk_lt⟩,
            fun a b h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
        have hmap : Finset.univ.filter (fun j : Fin m ↦ j.val < k) = Finset.univ.map emb := by
          ext j
          refine ⟨fun hj ↦ Finset.mem_map.mpr ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩,
            Finset.mem_univ _, rfl⟩, fun hj ↦ ?_⟩
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
        rw [hmap, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hdiff, inner_eq_dotProduct]
        rfl
      have hden_le : δ ⬝ᵥ ((V k).mulVec δ) ≤ 2 * ε' ^ 2 := by
        rw [hV_quad k δ, hsum_eq]
        have hδ_sq : δ ⬝ᵥ δ ≤ 4 * S ^ 2 := by
          rw [← norm_sq_eq_dotProduct δe]; nlinarith [norm_nonneg δe]
        have hlam_mul : lam * (δ ⬝ᵥ δ) ≤ ε ^ 2 :=
          (mul_le_mul_of_nonneg_left hδ_sq (le_of_lt hlam)).trans_eq
            (by simp only [lam]; field_simp [ne_of_gt hS])
        have hε_sq : ε ^ 2 ≤ ε' ^ 2 := sq_le_sq' (by linarith) hε'
        linarith
      have hlev : (1 / 2 : ℝ) ≤ x idx ⬝ᵥ ((V k)⁻¹.mulVec (x idx)) := by
        have hnn : 0 ≤ x idx ⬝ᵥ ((V k)⁻¹.mulVec (x idx)) := by
          simpa only [star_trivial] using hVk_pd.inv.posSemidef.dotProduct_mulVec_nonneg (x idx)
        have h2 := mul_le_mul_of_nonneg_left hden_le hnn
        nlinarith [sq_pos_of_pos hε'_pos]
      calc
        (3 / 2 : ℝ) ^ (k + 1) * lam ^ d = (3 / 2 : ℝ) ^ k * lam ^ d * (3 / 2) := by ring
        _ ≤ (V k).det * (3 / 2) :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by norm_num)
        _ ≤ (V k).det * (1 + x idx ⬝ᵥ ((V k)⁻¹.mulVec (x idx))) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hVk_pd.det_pos)
  have htr_le : (V m).trace ≤ (d : ℝ) * lam + (m : ℝ) * L ^ 2 := by
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ j.val < m) = Finset.univ := by
      ext j; simp
    have htr : (V m).trace = (d : ℝ) * lam + ∑ j : Fin m, ‖seq j‖ ^ 2 := by
      simp only [V, hfilt, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Matrix.trace_sum, Fintype.card_fin, smul_eq_mul, mul_comm lam]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sq_eq_dotProduct (seq j)]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, x]
    rw [htr]
    have hsum_le : ∑ j : Fin m, ‖seq j‖ ^ 2 ≤ (m : ℝ) * L ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦
        sq_le_sq' (by linarith [norm_nonneg (seq j)]) (hnorm j)).trans_eq (by simp)
    linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hamgm := (hV_posDef m le_rfl).posSemidef.det_le_trace_div_card_pow
  rw [Fintype.card_fin] at hamgm
  have htr_div : (V m).trace / (d : ℝ) ≤
      lam * (1 + 4 * (m : ℝ) * S ^ 2 * L ^ 2 / ((d : ℝ) * ε ^ 2)) := by
    have h1 := div_le_div_of_nonneg_right htr_le (le_of_lt hd_pos)
    have h2 : ((d : ℝ) * lam + (m : ℝ) * L ^ 2) / (d : ℝ) =
        lam * (1 + 4 * (m : ℝ) * S ^ 2 * L ^ 2 / ((d : ℝ) * ε ^ 2)) := by
      simp only [lam]; field_simp [ne_of_gt hd_pos, ne_of_gt hS, ne_of_gt hε]
    linarith
  have htr_nn : 0 ≤ (V m).trace / (d : ℝ) := div_nonneg
    (Finset.sum_nonneg fun i _ ↦ (hV_posDef m le_rfl).posSemidef.diag_nonneg (i := i))
    (le_of_lt hd_pos)
  have hdet_upper : (V m).det ≤
      lam ^ d * (1 + 4 * (m : ℝ) * S ^ 2 * L ^ 2 / ((d : ℝ) * ε ^ 2)) ^ d :=
    hamgm.trans <| (pow_le_pow_left₀ htr_nn htr_div d).trans_eq (mul_pow _ _ _)
  have hcomb := (hdet_lower m le_rfl).trans hdet_upper
  nlinarith [pow_pos hlam d]

/-- Closed-form logarithmic upper bound on the `ε`-eluder dimension of
`linearActionClass d S L b`. -/
theorem eluderDim_linearClass_le (d : ℕ) {S L b ε : ℝ} (hS : 0 < S) (hL : 0 < L) (hε : 0 < ε) :
    eluderDim (linearActionClass d S L b) ε ≤
      (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
        Real.log (5 * (1 + 4 * S ^ 2 * L ^ 2 / ε ^ 2))⌋₊ : ℕ∞) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine eluderDim_le_iff.mpr fun m ε' _ seq hseq ↦ ?_
    cases m with
    | zero => exact bot_le
    | succ k =>
      rw [isEpsIndependentSeq_def] at hseq
      obtain ⟨f, ⟨w, _, hfw⟩, f', ⟨w', _, hfw'⟩, hle, hlt⟩ :=
        (isEpsIndependent_iff_exists _ _ _ _).mp (hseq 0)
      have hfeq : f (seq 0) = f' (seq 0) := by rw [hfw, hfw', Subsingleton.elim w w']
      rw [hfeq, sub_self] at hlt
      linarith [Real.sqrt_nonneg ((List.ofFn (fun j : Fin (0 : Fin (k + 1)).val ↦
        seq ⟨j.val, lt_trans j.isLt (0 : Fin (k + 1)).isLt⟩)).map (fun v ↦ (f v - f' v) ^ 2)).sum]
  · refine eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_
    let Fext : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
      {g | ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ S ∧ ∀ a, g a = @inner ℝ _ _ w a - b}
    have hseq_ext : IsEpsIndependentSeq Fext ε' (fun i ↦ (seq i).val) := by
      rw [isEpsIndependentSeq_def] at hseq ⊢
      intro i
      obtain ⟨f, ⟨w, hw, hfw⟩, f', ⟨w', hw', hfw'⟩, hdist, hgap⟩ :=
        (isEpsIndependent_iff_exists _ _ _ _).mp (hseq i)
      exact (isEpsIndependent_iff_exists _ _ _ _).mpr
        ⟨fun a ↦ @inner ℝ _ _ w a - b, ⟨w, hw, fun _ ↦ rfl⟩,
         fun a ↦ @inner ℝ _ _ w' a - b, ⟨w', hw', fun _ ↦ rfl⟩,
         by simpa [List.map_ofFn, Function.comp_def, hfw, hfw'] using hdist,
         by simpa [hfw, hfw'] using hgap⟩
    have hdet := three_halves_pow_le_of_linear_isEpsIndependentSeq hd hS hL hε hε'
      (fun _ hg ↦ hg) (fun i ↦ (seq i).property) hseq_ext
    set A : ℝ := 4 * S ^ 2 * L ^ 2 / ε ^ 2
    have hA_pos : 0 < A := by positivity
    set c : ℝ := Real.log (3 / 2)
    have ⟨hc_ge, hc_le⟩ := log_three_halves_bounds
    have hc_pos : 0 < c := by linarith
    have hm_le : (m : ℝ) ≤ (2 * (d : ℝ) / c) * Real.log (5 * (1 + A)) := by
      by_cases hmd : m ≤ d
      · have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
          linarith
        have hlog5 : (1 / 2 : ℝ) ≤ Real.log (5 * (1 + A)) :=
          hlog2.trans (Real.log_le_log (by norm_num) (by linarith))
        have hc_inv : (4 : ℝ) ≤ 2 / c := (le_div_iff₀ hc_pos).mpr (by linarith)
        have h1 : (d : ℝ) * 4 * (1 / 2) ≤ (d : ℝ) * (2 / c) * Real.log (5 * (1 + A)) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hc_inv (Nat.cast_nonneg d)) (by norm_num)).trans
            (mul_le_mul_of_nonneg_left hlog5 (by positivity))
        have hmd' : (m : ℝ) ≤ d := Nat.cast_le.mpr hmd
        linarith [show (d : ℝ) * (2 / c) * Real.log (5 * (1 + A)) =
          (2 * (d : ℝ) / c) * Real.log (5 * (1 + A)) by ring]
      · push Not at hmd
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        set x : ℝ := (m : ℝ) / (d : ℝ)
        have hx_gt : 1 < x := (one_lt_div hd_pos).mpr (Nat.cast_lt.mpr hmd)
        have hx_pos : 0 < x := by linarith
        rw [show 1 + 4 * (m : ℝ) * S ^ 2 * L ^ 2 / ((d : ℝ) * ε ^ 2) = 1 + A * x by
          simp only [A, x]; ring] at hdet
        have hlog_ineq : (m : ℝ) * c ≤ (d : ℝ) * Real.log (1 + A * x) := by
          simpa [Real.log_pow] using Real.log_le_log (by positivity) hdet
        have hcx : c * x ≤ Real.log (1 + A * x) := le_of_mul_le_mul_left (by
          have : (d : ℝ) * (c * x) = (m : ℝ) * c := by simp only [x]; field_simp [ne_of_gt hd_pos]
          linarith) hd_pos
        have hlog_prod : Real.log (1 + A * x) ≤ Real.log (1 + A) + Real.log x :=
          (Real.log_le_log (by positivity) (by nlinarith)).trans_eq
            (Real.log_mul (by positivity) (ne_of_gt hx_pos))
        have hlog_x : Real.log x ≤ Real.log (2 / c) + (c / 2) * x - 1 := by
          have hlog_u := Real.log_le_sub_one_of_pos (by positivity : 0 < (c / 2) * x)
          conv_lhs => rw [show x = (2 / c) * ((c / 2) * x) by field_simp [ne_of_gt hc_pos]]
          rw [Real.log_mul (by positivity) (by positivity)]; linarith
        have hlog2_le : Real.log 2 ≤ 1 :=
          (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans
            (Real.log_exp 1).le
        have hlog_const : Real.log (2 / c) - 1 ≤ Real.log 5 := by
          have h1 : Real.log (2 / c) ≤ Real.log 6 :=
            Real.log_le_log (by positivity) ((div_le_iff₀ hc_pos).mpr (by linarith))
          have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
          have h35 : Real.log 3 ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
          linarith
        have hhalf : (c / 2) * x ≤ Real.log (5 * (1 + A)) := by
          rw [Real.log_mul (by norm_num) (by positivity)]; linarith
        have hscale := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * (d : ℝ) / c)
        have hlhs : 2 * (d : ℝ) / c * (c / 2 * x) = (m : ℝ) := by
          simp only [x]; field_simp [ne_of_gt hc_pos, ne_of_gt hd_pos]
        linarith
    exact Nat.cast_le.mpr (Nat.le_floor hm_le)

end LinearClass

/-! ### Confidence-Set Width Exceedance and Dyadic Sum-of-Widths Bounds -/

section ConfidenceSet

/-- The squared-error confidence set at round `t` consisting of all functions `f ∈ F₀` whose
cumulative squared prediction error over rounds `s < t` is at most `β`. -/
def sqConfidenceSet {U : Type*} (F₀ : Set (U → ℝ)) (u : ℕ → U) (z : ℕ → ℝ) (β : ℝ)
    (t : ℕ) : Set (U → ℝ) :=
  {f ∈ F₀ | ∑ s ∈ Finset.range t, (f (u s) - z s) ^ 2 ≤ β}

/-- Definitional expansion of `sqConfidenceSet`. -/
theorem sqConfidenceSet_def {U : Type*} (F₀ : Set (U → ℝ)) (u : ℕ → U) (z : ℕ → ℝ) (β : ℝ)
    (t : ℕ) :
    sqConfidenceSet F₀ u z β t =
      {f ∈ F₀ | ∑ s ∈ Finset.range t, (f (u s) - z s) ^ 2 ≤ β} := by rfl

/-- Membership characterization for `sqConfidenceSet`. -/
@[simp]
theorem mem_sqConfidenceSet_iff {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {z : ℕ → ℝ}
    {β : ℝ} {t : ℕ} {f : U → ℝ} :
    f ∈ sqConfidenceSet F₀ u z β t ↔
      f ∈ F₀ ∧ ∑ s ∈ Finset.range t, (f (u s) - z s) ^ 2 ≤ β := by
  rw [sqConfidenceSet_def]; rfl

/-- Every squared-error confidence set is a subset of the ambient class `F₀`. -/
theorem sqConfidenceSet_subset {U : Type*} (F₀ : Set (U → ℝ)) (u : ℕ → U) (z : ℕ → ℝ)
    (β : ℝ) (t : ℕ) : sqConfidenceSet F₀ u z β t ⊆ F₀ := fun _ hf ↦ hf.1

/-- Squared-error confidence sets shrink monotonically with time `t`. -/
theorem sqConfidenceSet_antitone {U : Type*} (F₀ : Set (U → ℝ)) (u : ℕ → U) (z : ℕ → ℝ)
    (β : ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    sqConfidenceSet F₀ u z β t₂ ⊆ sqConfidenceSet F₀ u z β t₁ := fun _ ⟨hf₀, hsum⟩ ↦
  ⟨hf₀, (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ ↦ sq_nonneg _).trans hsum⟩

private lemma list_isEpsIndependentSeq_congr {U : Type*} {F : Set (U → ℝ)} {ε : ℝ}
    {u : ℕ → U} {L₁ L₂ : List ℕ} (h : L₁ = L₂)
    (hL : IsEpsIndependentSeq F ε (fun p : Fin L₂.length ↦ u (L₂[p]))) :
    IsEpsIndependentSeq F ε (fun p : Fin L₁.length ↦ u (L₁[p])) := by
  subst h; exact hL

private lemma list_isEpsIndependentSeq_append {U : Type*} {F : Set (U → ℝ)} {ε : ℝ}
    {u : ℕ → U} {L : List ℕ} {t : ℕ}
    (hL : IsEpsIndependentSeq F ε (fun p : Fin L.length ↦ u (L[p])))
    (ht : IsEpsIndependent F ε (u t) (L.map u)) :
    IsEpsIndependentSeq F ε (fun p : Fin (L ++ [t]).length ↦ u ((L ++ [t])[p])) := by
  rw [isEpsIndependentSeq_def] at hL ⊢
  intro i
  have hlen : (L ++ [t]).length = L.length + 1 := by simp
  by_cases hi : i.val < L.length
  · have hget : (L ++ [t])[i] = L[i.val]'hi := List.getElem_append_left hi
    have hpref : List.ofFn (fun j : Fin i.val ↦
        u ((L ++ [t])[j.val]'(lt_trans j.isLt i.isLt))) =
        List.ofFn (fun j : Fin i.val ↦ u (L[j.val]'(lt_trans j.isLt hi))) :=
      congrArg List.ofFn (funext fun j : Fin i.val ↦
        congrArg u (List.getElem_append_left (lt_trans j.isLt hi)))
    simpa [hget, hpref] using hL ⟨i.val, hi⟩
  · have hieq : i.val = L.length := by omega
    have hget : (L ++ [t])[i] = t := by simp [hieq]
    have hpref : List.ofFn (fun j : Fin i.val ↦
        u ((L ++ [t])[j.val]'(lt_trans j.isLt i.isLt))) = L.map u := by
      refine List.ext_getElem (by simp [hieq]) fun n hn1 hn2 ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      have hnL : n < L.length := by simpa using hn2
      exact congrArg u (List.getElem_append_left hnL)
    simpa [hget, hpref] using ht

private lemma exists_dependent_buckets {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {ε : ℝ}
    (hfin : eluderDim F₀ ε ≠ ⊤) {k N : ℕ} (t : Fin k ↪o ℕ)
    (hNd : N * (eluderDim F₀ ε).toNat < k) :
    ∃ (i : Fin k) (B : Fin N → List ℕ),
      (∀ r, (B r).Nodup) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → ∀ s, s ∈ B r₁ → s ∉ B r₂) ∧
      (∀ r, ∀ s ∈ B r, s < t i) ∧
      (∀ r, IsEpsDependent F₀ ε (u (t i)) ((B r).map u)) := by
  classical
  have hstep : ∀ j ≤ k,
      (∃ (i : Fin k) (B : Fin N → List ℕ),
        (∀ r, (B r).Nodup) ∧ (∀ r₁ r₂, r₁ ≠ r₂ → ∀ s, s ∈ B r₁ → s ∉ B r₂) ∧
        (∀ r, ∀ s ∈ B r, s < t i) ∧ (∀ r, IsEpsDependent F₀ ε (u (t i)) ((B r).map u))) ∨
      (∃ B : Fin N → List ℕ,
        (∀ r, (B r).Nodup) ∧ (∀ r₁ r₂, r₁ ≠ r₂ → ∀ s, s ∈ B r₁ → s ∉ B r₂) ∧
        (∀ r, ∀ s ∈ B r, ∃ p : Fin k, p.val < j ∧ s = t p) ∧
        (∑ r : Fin N, (B r).length) = j ∧
        (∀ r, IsEpsIndependentSeq F₀ ε (fun p : Fin (B r).length ↦ u ((B r)[p])))) := by
    intro j hj
    induction j with
    | zero =>
      exact Or.inr ⟨fun _ ↦ [], fun _ ↦ List.nodup_nil, fun _ _ _ _ h ↦ False.elim (by simp at h),
        fun _ _ h ↦ False.elim (by simp at h), by simp, fun _ ↦ isEpsIndependentSeq_zero _ _ _⟩
    | succ j ih =>
      rcases ih (Nat.le_of_succ_le hj) with hleft | ⟨B, hnodup, hdisj, hlt, hsum, hindep⟩
      · exact Or.inl hleft
      · let cur : Fin k := ⟨j, hj⟩
        have hnotmem : ∀ r, t cur ∉ B r := fun r hmem ↦ by
          obtain ⟨p, hp, hpeq⟩ := hlt r (t cur) hmem
          have := congrArg Fin.val (t.injective hpeq); dsimp [cur] at this; omega
        by_cases hex : ∃ r : Fin N, IsEpsIndependent F₀ ε (u (t cur)) ((B r).map u)
        · obtain ⟨r₀, hr₀⟩ := hex
          let B' : Fin N → List ℕ := Function.update B r₀ (B r₀ ++ [t cur])
          refine Or.inr ⟨B', ?_, ?_, ?_, ?_, ?_⟩
          · intro r
            by_cases hr : r = r₀
            · subst hr; simp only [B', Function.update_self]
              exact List.nodup_append.mpr ⟨hnodup r, List.nodup_singleton _, fun a ha b hb hab ↦
                hnotmem r ((List.mem_singleton.mp hb ▸ hab) ▸ ha)⟩
            · simp only [B', Function.update_of_ne hr]; exact hnodup r
          · intro r₁ r₂ hne s hs₁ hs₂
            by_cases h1 : r₁ = r₀
            · subst h1
              simp only [B', Function.update_self, List.mem_append, List.mem_singleton] at hs₁
              simp only [B', Function.update_of_ne hne.symm] at hs₂
              rcases hs₁ with hs₁ | rfl
              · exact hdisj r₁ r₂ hne s hs₁ hs₂
              · exact hnotmem r₂ hs₂
            · simp only [B', Function.update_of_ne h1] at hs₁
              by_cases h2 : r₂ = r₀
              · subst h2
                simp only [B', Function.update_self, List.mem_append, List.mem_singleton] at hs₂
                rcases hs₂ with hs₂ | rfl
                · exact hdisj r₁ r₂ hne s hs₁ hs₂
                · exact hnotmem r₁ hs₁
              · simp only [B', Function.update_of_ne h2] at hs₂
                exact hdisj r₁ r₂ hne s hs₁ hs₂
          · intro r s hs
            by_cases hr : r = r₀
            · subst hr
              simp only [B', Function.update_self, List.mem_append, List.mem_singleton] at hs
              rcases hs with hs | rfl
              · obtain ⟨p, hp, hpeq⟩ := hlt r s hs; exact ⟨p, Nat.lt_succ_of_lt hp, hpeq⟩
              · exact ⟨cur, Nat.lt_succ_self j, rfl⟩
            · simp only [B', Function.update_of_ne hr] at hs
              obtain ⟨p, hp, hpeq⟩ := hlt r s hs; exact ⟨p, Nat.lt_succ_of_lt hp, hpeq⟩
          · have hsum' : ∑ r : Fin N, (B' r).length = (∑ r : Fin N, (B r).length) + 1 := by
              rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (B' r).length) (Finset.mem_univ r₀),
                ← Finset.add_sum_erase Finset.univ (fun r ↦ (B r).length) (Finset.mem_univ r₀)]
              have herase : ∑ r ∈ Finset.univ.erase r₀, (B' r).length =
                  ∑ r ∈ Finset.univ.erase r₀, (B r).length :=
                Finset.sum_congr rfl fun r hr ↦ by
                  simp [B', Function.update_of_ne (Finset.ne_of_mem_erase hr)]
              rw [herase]
              simp only [B', Function.update_self, List.length_append, List.length_singleton]
              omega
            omega
          · intro r
            by_cases hr : r = r₀
            · subst hr
              exact list_isEpsIndependentSeq_congr (by simp [B'])
                (list_isEpsIndependentSeq_append (hindep r) hr₀)
            · exact list_isEpsIndependentSeq_congr (Function.update_of_ne hr _ _) (hindep r)
        · refine Or.inl ⟨cur, B, hnodup, hdisj, fun r s hs ↦ ?_, fun r ↦ ?_⟩
          · obtain ⟨p, hp, rfl⟩ := hlt r s hs; exact t.strictMono hp
          · have hnot : ¬ IsEpsIndependent F₀ ε (u (t cur)) ((B r).map u) := fun h ↦ hex ⟨r, h⟩
            rwa [isEpsIndependent_def, not_not] at hnot
  rcases hstep k le_rfl with hleft | ⟨B, _, _, _, hsum, hindep⟩
  · exact hleft
  · exfalso
    have hle : ∑ r : Fin N, (B r).length ≤ N * (eluderDim F₀ ε).toNat :=
      (Finset.sum_le_sum fun r _ ↦
        le_toNat_eluderDim_of_isEpsIndependentSeq le_rfl hfin (hindep r)).trans_eq (by simp)
    omega

/-- **Confidence-set width exceedance bound**: the number of rounds `t < T` at which the
squared-error confidence set has width strictly exceeding `ε > 0` at `u t` is bounded by
`(4 * β / ε ^ 2 + 1) * (eluderDim F₀ ε).toNat`. -/
theorem card_classWidth_gt_le {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {z : ℕ → ℝ}
    {β ε : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (hfin : eluderDim F₀ ε ≠ ⊤) (T : ℕ) :
    (((Finset.range T).filter
      (fun t ↦ ε < classWidth (sqConfidenceSet F₀ u z β t) (u t))).card : ℝ) ≤
      (4 * β / ε ^ 2 + 1) * ((eluderDim F₀ ε).toNat : ℝ) := by
  classical
  set S : Finset ℕ := (Finset.range T).filter
    (fun t ↦ ε < classWidth (sqConfidenceSet F₀ u z β t) (u t))
  set k : ℕ := S.card
  set d : ℕ := (eluderDim F₀ ε).toNat
  by_cases hk : k = 0
  · rw [hk, Nat.cast_zero]; positivity
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hk_pos
      obtain ⟨f, hf, f', hf', hdiff⟩ :=
        exists_gt_of_lt_classWidth (le_of_lt hε) (Finset.mem_filter.mp ht).2
      have hseq1 : IsEpsIndependentSeq F₀ ε (fun _ : Fin 1 ↦ u t) := by
        rw [isEpsIndependentSeq_def]; intro i; fin_cases i
        exact (isEpsIndependent_iff_exists _ _ _ _).mpr
          ⟨f, hf.1, f', hf'.1, by simp [le_of_lt hε], hdiff⟩
      have h1le := le_toNat_eluderDim_of_isEpsIndependentSeq le_rfl hfin hseq1
      omega
    set N : ℕ := (k - 1) / d
    have hNd : N * d < k := by
      have hdiv : N * d ≤ k - 1 := Nat.div_mul_le_self (k - 1) d
      omega
    have hk_le_N : k ≤ (N + 1) * d := by
      have hmod : (k - 1) % d < d := Nat.mod_lt (k - 1) hd_pos
      have hdiv : d * N + (k - 1) % d = k - 1 := Nat.div_add_mod (k - 1) d
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      nlinarith
    have hN_le : (N : ℝ) ≤ 4 * β / ε ^ 2 := by
      by_cases hN0 : N = 0
      · rw [hN0, Nat.cast_zero]; positivity
      · have hN_pos : 1 ≤ N := Nat.pos_of_ne_zero hN0
        let emb : Fin k ↪o ℕ := S.orderEmbOfFin rfl
        obtain ⟨i, B, hnodup, hdisj, hlt, hdep⟩ :=
          exists_dependent_buckets (u := u) hfin emb hNd
        obtain ⟨f, hf, f', hf', hdiff⟩ := exists_gt_of_lt_classWidth (le_of_lt hε)
          (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
        have h4β : ∑ s ∈ Finset.range (emb i), (f (u s) - f' (u s)) ^ 2 ≤ 4 * β := by
          have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.range (emb i)) ↦
            show (f (u s) - f' (u s)) ^ 2 ≤
                2 * (f (u s) - z s) ^ 2 + 2 * (f' (u s) - z s) ^ 2 by
              nlinarith [sq_nonneg ((f (u s) - z s) + (f' (u s) - z s))]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
          linarith [hf.2, hf'.2]
        have hbucket : ∀ r : Fin N,
            ε ^ 2 < ∑ s ∈ (B r).toFinset, (f (u s) - f' (u s)) ^ 2 := by
          intro r
          have hdep_r := (isEpsDependent_iff_sq F₀ (le_of_lt hε) _ _).mp (hdep r)
          have hsum_gt : ε ^ 2 < (((B r).map u).map (fun v ↦ (f v - f' v) ^ 2)).sum := by
            by_contra hle; push Not at hle
            linarith [(le_abs_self _).trans (hdep_r f hf.1 f' hf'.1 hle)]
          have hlist_eq : (((B r).map u).map (fun v ↦ (f v - f' v) ^ 2)).sum =
              ∑ s ∈ (B r).toFinset, (f (u s) - f' (u s)) ^ 2 := by
            rw [List.map_map]
            simpa [Function.comp_def] using
              (List.sum_toFinset (fun s ↦ (f (u s) - f' (u s)) ^ 2) (hnodup r)).symm
          linarith
        have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)) : Set (Fin N))
            (fun r ↦ (B r).toFinset) := fun r₁ _ r₂ _ hne ↦
          Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
            hdisj r₁ r₂ hne s (List.mem_toFinset.mp hs₁) (List.mem_toFinset.mp hs₂)
        have hsub : Finset.univ.biUnion (fun r : Fin N ↦ (B r).toFinset) ⊆
            Finset.range (emb i) := fun s hs ↦ by
          obtain ⟨r, _, hsr⟩ := Finset.mem_biUnion.mp hs
          exact Finset.mem_range.mpr (hlt r s (List.mem_toFinset.mp hsr))
        have hlt_sum : (N : ℝ) * ε ^ 2 <
            ∑ r : Fin N, ∑ s ∈ (B r).toFinset, (f (u s) - f' (u s)) ^ 2 := by
          simpa using Finset.sum_lt_sum_of_nonempty
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN_pos⟩⟩) fun r _ ↦ hbucket r
        rw [← Finset.sum_biUnion hpair] at hlt_sum
        have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun s ↦ (f (u s) - f' (u s)) ^ 2) (fun _ _ _ ↦ sq_nonneg _)
        exact le_of_lt ((lt_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith))
    calc
      (k : ℝ) ≤ (((N + 1) * d : ℕ) : ℝ) := Nat.cast_le.mpr hk_le_N
      _ = ((N : ℝ) + 1) * (d : ℝ) := by push_cast; ring
      _ ≤ (4 * β / ε ^ 2 + 1) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)

private lemma dyadic_staircase_le {a : ℕ → ℝ} {w : ℝ} :
    ∀ (K : ℕ) (α : ℝ), (∀ r < K, a (r + 1) ≤ a r) → α ≤ a K → w ≤ a 0 →
      w ≤ α + (a K - α) * (if α < w then 1 else 0) +
        ∑ r ∈ Finset.range K, (a r - a (r + 1)) * (if a (r + 1) < w then 1 else 0) := by
  intro K
  induction K with
  | zero => intro α _ _ hw; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
            split_ifs <;> linarith
  | succ K ih =>
    intro α hanti hαK hw
    rw [Finset.sum_range_succ]
    by_cases hgt : a (K + 1) < w
    · have hα_lt : α < w := lt_of_le_of_lt hαK hgt
      have hih := ih (a K) (fun r hr ↦ hanti r (Nat.lt_succ_of_lt hr)) le_rfl hw
      simp only [sub_self, zero_mul, add_zero] at hih
      split_ifs; linarith
    · have hsum_nn : 0 ≤ ∑ r ∈ Finset.range K,
          (a r - a (r + 1)) * (if a (r + 1) < w then 1 else 0) :=
        Finset.sum_nonneg fun r hr ↦ by
          have := hanti r (Nat.lt_succ_of_lt (Finset.mem_range.mp hr))
          split_ifs <;> linarith
      split_ifs <;> linarith

private lemma sum_classWidth_le_master {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {z : ℕ → ℝ}
    {B β α : ℝ} (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ x, |f x| ≤ B) (hβ : 0 ≤ β) (hα : 0 < α)
    (hfin : eluderDim F₀ α ≠ ⊤) (T : ℕ) :
    ∑ t ∈ Finset.range T, classWidth (sqConfidenceSet F₀ u z β t) (u t) ≤
      α * (T : ℝ) +
        max 0 (8 * β / α - 4 * β / B + 2 * B - α) * ((eluderDim F₀ α).toNat : ℝ) := by
  classical
  set w : ℕ → ℝ := fun t ↦ classWidth (sqConfidenceSet F₀ u z β t) (u t)
  set E : ℕ := (eluderDim F₀ α).toNat
  have hw_le : ∀ t, w t ≤ 2 * B := fun t ↦
    classWidth_le_two_mul (le_of_lt hB) fun f hf ↦ hbound f hf.1 (u t)
  by_cases h2B : 2 * B ≤ α
  · calc
      ∑ t ∈ Finset.range T, w t ≤ ∑ _ ∈ Finset.range T, α :=
        Finset.sum_le_sum fun t _ ↦ (hw_le t).trans h2B
      _ = α * (T : ℝ) := by simp [mul_comm]
      _ ≤ α * (T : ℝ) + max 0 (8 * β / α - 4 * β / B + 2 * B - α) * (E : ℝ) := by
        linarith [mul_nonneg (le_max_left 0 (8 * β / α - 4 * β / B + 2 * B - α))
          (Nat.cast_nonneg E)]
  · push Not at h2B
    have hex : ∃ n : ℕ, 2 * B < α * (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / α)
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
      have hlt := (div_lt_iff₀ hα).mp (hn.trans (lt_of_lt_of_le h1 h2))
      linarith
    let K : ℕ := Nat.find hex
    have hK_lt : 2 * B < α * (2 : ℝ) ^ (K + 1) := Nat.find_spec hex
    have hK_ge : α * (2 : ℝ) ^ K ≤ 2 * B := by
      cases hK : K with
      | zero => simp only [pow_zero, mul_one]; exact le_of_lt h2B
      | succ m =>
        have hmin := Nat.find_min hex (m := m) (by omega)
        push Not at hmin; simpa [hK] using hmin
    let a : ℕ → ℝ := fun r ↦ 2 * B * (1 / 2 : ℝ) ^ r
    have ha_pos : ∀ r, 0 < a r := fun r ↦ by simp only [a]; positivity
    have ha_step : ∀ r, a r - a (r + 1) = a (r + 1) := fun r ↦ by simp only [a, pow_succ]; ring
    have haK_ge : α ≤ a K := by
      simp only [a, one_div, inv_pow, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity)).mpr hK_ge
    have haK_lt : a K < 2 * α := by
      simp only [a, one_div, inv_pow, ← div_eq_mul_inv]
      refine (div_lt_iff₀ (by positivity)).mpr ?_
      rw [pow_succ] at hK_lt; linarith
    have ha_ge_α : ∀ r ≤ K, α ≤ a r := fun r hr ↦ haK_ge.trans <|
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) (by linarith)
    have hN_bound : ∀ ε' : ℝ, α ≤ ε' →
        (((Finset.range T).filter (fun t ↦ ε' < w t)).card : ℝ) ≤
          (4 * β / ε' ^ 2 + 1) * (E : ℝ) := fun ε' hε' ↦ by
      have hdim_le := eluderDim_antitone F₀ hε'
      exact (card_classWidth_gt_le (lt_of_lt_of_le hα hε') hβ
        (ne_top_of_le_ne_top hfin hdim_le) T).trans <|
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ENat.toNat_le_toNat hdim_le hfin))
          (by positivity)
    have hsum_ind : ∀ ε' : ℝ,
        ∑ t ∈ Finset.range T, (if ε' < w t then (1 : ℝ) else 0) =
          (((Finset.range T).filter (fun t ↦ ε' < w t)).card : ℝ) := fun _ ↦ by
      simp [Finset.sum_boole]
    have hpt_sum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦
      dyadic_staircase_le K α (fun r _ ↦ by linarith [ha_step r, ha_pos (r + 1)]) haK_ge
        (by simpa [a] using hw_le t)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_ind] at hpt_sum
    rw [Finset.sum_comm] at hpt_sum
    simp only [← Finset.mul_sum, hsum_ind] at hpt_sum
    have hterm1 := mul_le_mul_of_nonneg_left (hN_bound α le_rfl) (by linarith : 0 ≤ a K - α)
    have hterm2 : ∑ r ∈ Finset.range K,
          (a r - a (r + 1)) * (((Finset.range T).filter (fun t ↦ a (r + 1) < w t)).card : ℝ) ≤
        (∑ r ∈ Finset.range K, a (r + 1) * (4 * β / a (r + 1) ^ 2 + 1)) * (E : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [ha_step r, mul_assoc (a (r + 1))]
      exact mul_le_mul_of_nonneg_left
        (hN_bound (a (r + 1)) (ha_ge_α (r + 1) (Finset.mem_range.mp hr)))
        (le_of_lt (ha_pos (r + 1)))
    have hsum_one : ∑ r ∈ Finset.range K, a (r + 1) = 2 * B - a K := by
      have heq : ∑ r ∈ Finset.range K, a (r + 1) = ∑ r ∈ Finset.range K, (a r - a (r + 1)) :=
        Finset.sum_congr rfl fun r _ ↦ (ha_step r).symm
      rw [heq, Finset.sum_range_sub']; simp [a]
    have hsum_inv : ∑ r ∈ Finset.range K, 1 / a (r + 1) = 2 / a K - 1 / B := by
      have hterm : ∀ r, 1 / a (r + 1) = (2 : ℝ) ^ (r + 1) / B - (2 : ℝ) ^ r / B := fun r ↦ by
        simp only [a, one_div, inv_pow, pow_succ]; field_simp [ne_of_gt hB]; ring
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun r ↦ (2 : ℝ) ^ r / B) K]
      simp only [pow_zero, a, one_div, inv_pow]; field_simp [ne_of_gt hB]
    have hsum_split : ∑ r ∈ Finset.range K, a (r + 1) * (4 * β / a (r + 1) ^ 2 + 1) =
        4 * β * (2 / a K - 1 / B) + (2 * B - a K) := by
      have hterm : ∀ r, a (r + 1) * (4 * β / a (r + 1) ^ 2 + 1) =
          4 * β * (1 / a (r + 1)) + a (r + 1) := fun r ↦ by
        field_simp [ne_of_gt (ha_pos (r + 1))]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv, hsum_one]
    have halg : 2 / a K + (a K - α) / α ^ 2 ≤ 2 / α := by
      have hdiff : 2 / α - (2 / a K + (a K - α) / α ^ 2) =
          (a K - α) * (2 * α - a K) / (α ^ 2 * a K) := by
        field_simp [ne_of_gt hα, ne_of_gt (ha_pos K)]; ring
      have hnn : 0 ≤ (a K - α) * (2 * α - a K) / (α ^ 2 * a K) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have hbracket : (a K - α) * (4 * β / α ^ 2 + 1) +
        ∑ r ∈ Finset.range K, a (r + 1) * (4 * β / a (r + 1) ^ 2 + 1) ≤
        8 * β / α - 4 * β / B + 2 * B - α := by
      rw [hsum_split]
      have hmul := mul_le_mul_of_nonneg_left halg (by linarith : 0 ≤ 4 * β)
      linarith [show (a K - α) * (4 * β / α ^ 2 + 1) +
          (4 * β * (2 / a K - 1 / B) + (2 * B - a K)) =
          4 * β * (2 / a K + (a K - α) / α ^ 2) - 4 * β / B + 2 * B - α by ring,
        show 4 * β * (2 / α) - 4 * β / B + 2 * B - α =
          8 * β / α - 4 * β / B + 2 * B - α by ring]
    have hfinal := mul_le_mul_of_nonneg_right (hbracket.trans (le_max_right 0 _))
      (Nat.cast_nonneg E)
    linarith [show (a K - α) * ((4 * β / α ^ 2 + 1) * (E : ℝ)) =
      (a K - α) * (4 * β / α ^ 2 + 1) * (E : ℝ) by ring]

/-- **Unconditional dyadic sum-of-widths bound**: for any uniformly `B`-bounded class `F₀`,
`0 ≤ β`, and `0 < α` with finite eluder dimension, the cumulative width over `T` rounds is
bounded by `α * T + (20 * β / α + 4 * B) * (eluderDim F₀ α).toNat`. -/
theorem sum_classWidth_le_of_bounded {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {z : ℕ → ℝ}
    {B β α : ℝ} (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ x, |f x| ≤ B) (hβ : 0 ≤ β) (hα : 0 < α)
    (hfin : eluderDim F₀ α ≠ ⊤) (T : ℕ) :
    ∑ t ∈ Finset.range T, classWidth (sqConfidenceSet F₀ u z β t) (u t) ≤
      α * (T : ℝ) + (20 * β / α + 4 * B) * ((eluderDim F₀ α).toNat : ℝ) := by
  have hm := sum_classWidth_le_master (u := u) (z := z) hB hbound hβ hα hfin T
  have hle : max 0 (8 * β / α - 4 * β / B + 2 * B - α) ≤ 20 * β / α + 4 * B :=
    max_le (by positivity) (by
      have : 8 * β / α ≤ 20 * β / α := div_le_div_of_nonneg_right (by linarith) (le_of_lt hα)
      linarith [show (0 : ℝ) ≤ 4 * β / B by positivity])
  linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (eluderDim F₀ α).toNat)]

/-- **Threshold dyadic sum-of-widths bound**: when `B ^ 2 / 2 ≤ β`, the constant `4 * B` term
cancels against `- 4 * β / B`, yielding the clean bound
`α * T + (20 * β / α) * (eluderDim F₀ α).toNat`. -/
theorem sum_classWidth_le_of_half_sq_le {U : Type*} {F₀ : Set (U → ℝ)} {u : ℕ → U} {z : ℕ → ℝ}
    {B β α : ℝ} (hB : 0 < B) (hbound : ∀ f ∈ F₀, ∀ x, |f x| ≤ B) (hβ : B ^ 2 / 2 ≤ β)
    (hα : 0 < α) (hfin : eluderDim F₀ α ≠ ⊤) (T : ℕ) :
    ∑ t ∈ Finset.range T, classWidth (sqConfidenceSet F₀ u z β t) (u t) ≤
      α * (T : ℝ) + (20 * β / α) * ((eluderDim F₀ α).toNat : ℝ) := by
  have hβ0 : 0 ≤ β := by nlinarith
  have hm := sum_classWidth_le_master (u := u) (z := z) (β := β) hB hbound hβ0 hα hfin T
  have hcancel : 2 * B ≤ 4 * β / B := (le_div_iff₀ hB).mpr (by nlinarith)
  have hle : max 0 (8 * β / α - 4 * β / B + 2 * B - α) ≤ 20 * β / α :=
    max_le (by positivity) (by
      have : 8 * β / α ≤ 20 * β / α := div_le_div_of_nonneg_right (by linarith) (le_of_lt hα)
      linarith)
  linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (eluderDim F₀ α).toNat)]

end ConfidenceSet

/-! ### Nontrivial Linear-Class Witness -/

section Witness

/-- Intended-domain witness on `EuclideanSpace ℝ (Fin 2)`: the unit-ball linear class
`linearActionClass 2 1 1 0` has strictly positive, finite `(1/2)`-eluder dimension. -/
theorem exists_nontrivial_linear_eluder_witness :
    0 < eluderDim (linearActionClass 2 1 1 0) (1 / 2) ∧
      eluderDim (linearActionClass 2 1 1 0) (1 / 2) < ⊤ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ ≤ 1 := by simp [e₀]
  have he₁ : ‖e₁‖ ≤ 1 := by simp [e₁]
  let seq : Fin 2 → {a : EuclideanSpace ℝ (Fin 2) // ‖a‖ ≤ 1} := ![⟨e₀, he₀⟩, ⟨e₁, he₁⟩]
  have hseq : IsEpsIndependentSeq (linearActionClass 2 1 1 0) (1 / 2) seq := by
    rw [isEpsIndependentSeq_iff_sq _ (by norm_num)]
    intro i; fin_cases i
    · exact ⟨fun a ↦ @inner ℝ _ _ e₀ a.val - 0, ⟨e₀, he₀, fun _ ↦ rfl⟩,
        fun a ↦ @inner ℝ _ _ 0 a.val - 0, ⟨0, by simp, fun _ ↦ rfl⟩,
        by simp, by simp [seq, e₀]; norm_num⟩
    · exact ⟨fun a ↦ @inner ℝ _ _ e₁ a.val - 0, ⟨e₁, he₁, fun _ ↦ rfl⟩,
        fun a ↦ @inner ℝ _ _ 0 a.val - 0, ⟨0, by simp, fun _ ↦ rfl⟩,
        by simp [seq, e₀, e₁, EuclideanSpace.inner_single_left],
        by simp [seq, e₁]; norm_num⟩
  have hge : (2 : ℕ∞) ≤ eluderDim (linearActionClass 2 1 1 0) (1 / 2) :=
    le_eluderDim_of_isEpsIndependentSeq le_rfl hseq
  have hle := eluderDim_linearClass_le 2 (S := 1) (L := 1) (b := 0) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) hge,
    lt_of_le_of_lt hle (ENat.natCast_lt_top _)⟩

end Witness

end ProbabilityTheory
