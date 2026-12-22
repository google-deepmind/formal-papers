module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Multivariate Zygmund Spaces, Scale Embeddings, and Ball Affine Approximation

Vector-valued and multivariate Zygmund function classes on real normed spaces and Euclidean spaces:
Symmetric second differences `TauCeti.secondDiff` and seminorms `TauCeti.eZygmundSeminorm`,
`TauCeti.nnZygmundSeminorm`; classes `TauCeti.IsZygmundWith`, `TauCeti.IsHomZygmund`,
`TauCeti.MemZygmundClass`, and `TauCeti.zygmundSubmodule`; scale embeddings
(`LipschitzWith.isHomZygmund`, `TauCeti.MemZygmundClass.memHolder_of_lt_one`,
`TauCeti.MemZygmundClass.toHolderSpace`); sharpness witnesses (`TauCeti.weierstrassCos`,
`TauCeti.weierstrassSinFour`, `TauCeti.euclideanWeierstrassSinFour`, `TauCeti.truncatedHolderCusp`);
chord-deviation estimate `TauCeti.abs_sub_affine_le_of_secondDiff_le`; and Jonsson–Wallin `O(r)`
ball affine approximation on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* `TauCeti.secondDiff`, `TauCeti.eZygmundSeminorm`, `TauCeti.nnZygmundSeminorm`
* `TauCeti.IsZygmundWith`, `TauCeti.IsHomZygmund`, `TauCeti.MemZygmundClass`,
  `TauCeti.zygmundSubmodule`
* `LipschitzWith.isHomZygmund`, `TauCeti.MemZygmundClass.memHolder_of_lt_one`,
  `TauCeti.MemZygmundClass.toHolderSpace`
* `TauCeti.weierstrassCos`, `TauCeti.weierstrassSinFour`, `TauCeti.euclideanWeierstrassSinFour`,
  `TauCeti.truncatedHolderCusp`
* `TauCeti.abs_sub_affine_le_of_secondDiff_le`, `TauCeti.IsZygmundWith.exists_affineMap_ball`,
  `TauCeti.isHomZygmund_iff_exists_affineMap_ball`,
  `TauCeti.memZygmundClass_iff_isBounded_and_exists_affineMap_ball`

## References

* Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures*, arXiv:2306.12852 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Symmetric second differences -/

section SecondDiff
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ F]

/-- The symmetric second difference $\Delta_h^2 f(x) = f(x + h) + f(x - h) - 2 f(x)$. -/
@[expose] def secondDiff (f : E → F) (x h : E) : F := f (x + h) + f (x - h) - (2 : ℝ) • f x

theorem secondDiff_def (f : E → F) :
    secondDiff f = fun x h ↦ f (x + h) + f (x - h) - (2 : ℝ) • f x := rfl

theorem secondDiff_apply (f : E → F) (x h : E) :
    secondDiff f x h = f (x + h) + f (x - h) - (2 : ℝ) • f x := rfl

private lemma two_real_smul_eq_add (v : F) : (2 : ℝ) • v = v + v := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]

theorem secondDiff_eq_sub_add_sub (f : E → F) (x h : E) :
    secondDiff f x h = (f (x + h) - f x) + (f (x - h) - f x) := by
  rw [secondDiff_apply, two_real_smul_eq_add]; abel

@[simp, grind =] theorem secondDiff_zero (f : E → F) (x : E) : secondDiff f x 0 = 0 := by
  rw [secondDiff_eq_sub_add_sub, add_zero, sub_zero, sub_self, add_zero]

@[simp, grind =] theorem secondDiff_neg (f : E → F) (x h : E) :
    secondDiff f x (-h) = secondDiff f x h := by
  rw [secondDiff_apply, secondDiff_apply, sub_neg_eq_add, ← sub_eq_add_neg,
    add_comm (f (x - h)) (f (x + h))]

@[simp] theorem secondDiff_const (c : F) (x h : E) : secondDiff (fun _ : E ↦ c) x h = 0 := by
  rw [secondDiff_eq_sub_add_sub, sub_self, add_zero]

theorem secondDiff_add (f g : E → F) (x h : E) :
    secondDiff (fun y ↦ f y + g y) x h = secondDiff f x h + secondDiff g x h := by
  simp only [secondDiff_eq_sub_add_sub]; abel

theorem secondDiff_sub (f g : E → F) (x h : E) :
    secondDiff (fun y ↦ f y - g y) x h = secondDiff f x h - secondDiff g x h := by
  simp only [secondDiff_eq_sub_add_sub]; abel

theorem secondDiff_smul (c : ℝ) (f : E → F) (x h : E) :
    secondDiff (fun y ↦ c • f y) x h = c • secondDiff f x h := by
  rw [secondDiff_eq_sub_add_sub, secondDiff_eq_sub_add_sub, smul_add, smul_sub, smul_sub]

theorem secondDiff_comp_addMonoidHom {E' : Type*} [AddCommGroup E'] (f : E' → F)
    (L : E →+ E') (x h : E) :
    secondDiff (fun y ↦ f (L y)) x h = secondDiff f (L x) (L h) := by
  simp only [secondDiff_apply, map_add, map_sub]

/-- Every real-affine map has identically vanishing symmetric second differences. -/
@[simp] theorem secondDiff_affineMap [Module ℝ E] (P : E →ᵃ[ℝ] F) (x h : E) :
    secondDiff P x h = 0 := by
  have h1 : P (x + h) = P.linear h + P x := by
    simpa only [vadd_eq_add, add_comm h x] using P.map_vadd x h
  have h2 : P (x - h) = -P.linear h + P x := by
    simpa only [vadd_eq_add, map_neg, sub_eq_neg_add] using P.map_vadd x (-h)
  rw [secondDiff_eq_sub_add_sub, h1, h2]; abel

end SecondDiff

/-! ### 2. Extended and finite-valued Zygmund seminorms -/

section Seminorms
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extended global Zygmund seminorm $\sup_{x \in E,\, h \neq 0} \|\Delta_h^2 f(x)\| / \|h\|$. -/
@[expose] noncomputable def eZygmundSeminorm (f : E → F) : ℝ≥0∞ :=
  ⨆ (x : E) (h : E) (_ : h ≠ 0), ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖)

/-- Finite-valued global Zygmund seminorm `(eZygmundSeminorm f).toNNReal`. -/
@[expose] noncomputable def nnZygmundSeminorm (f : E → F) : ℝ≥0 :=
  (eZygmundSeminorm f).toNNReal

theorem eZygmundSeminorm_def (f : E → F) :
    eZygmundSeminorm f =
      ⨆ (x : E) (h : E) (_ : h ≠ 0), ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖) := rfl

theorem nnZygmundSeminorm_def (f : E → F) :
    nnZygmundSeminorm f = (eZygmundSeminorm f).toNNReal := rfl

private lemma ofReal_le_eZygmundSeminorm {f : E → F} {x h : E} (hh : h ≠ 0) :
    ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖) ≤ eZygmundSeminorm f := by
  rw [eZygmundSeminorm_def]
  exact le_iSup_of_le x <| le_iSup_of_le h <|
    le_iSup (fun _ : h ≠ 0 ↦ ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖)) hh

/-- Upper-bound characterization of `TauCeti.eZygmundSeminorm` in `ℝ≥0∞`. -/
theorem eZygmundSeminorm_le_iff {f : E → F} {c : ℝ≥0∞} :
    eZygmundSeminorm f ≤ c ↔
      ∀ x h : E, h ≠ 0 → ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖) ≤ c := by
  simp only [eZygmundSeminorm_def, iSup_le_iff]

/-- Characterization of `eZygmundSeminorm f ≤ ENNReal.ofReal M` for `0 ≤ M`. -/
theorem eZygmundSeminorm_le_ofReal_iff {f : E → F} {M : ℝ} (hM : 0 ≤ M) :
    eZygmundSeminorm f ≤ ENNReal.ofReal M ↔ ∀ x h : E, ‖secondDiff f x h‖ ≤ M * ‖h‖ := by
  rw [eZygmundSeminorm_le_iff]
  refine ⟨fun H x h ↦ ?_, fun H x h hh ↦
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (norm_pos_iff.mpr hh)).mpr (H x h))⟩
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · exact (div_le_iff₀ (norm_pos_iff.mpr hh)).mp ((ENNReal.ofReal_le_ofReal_iff hM).mp (H x h hh))

theorem eZygmundSeminorm_le_coe_iff {f : E → F} (M : ℝ≥0) :
    eZygmundSeminorm f ≤ (M : ℝ≥0∞) ↔ ∀ x h : E, ‖secondDiff f x h‖ ≤ (M : ℝ) * ‖h‖ := by
  rw [← ENNReal.ofReal_coe_nnreal, eZygmundSeminorm_le_ofReal_iff M.coe_nonneg]

@[simp] theorem eZygmundSeminorm_const (c : F) : eZygmundSeminorm (fun _ : E ↦ c) = 0 :=
  nonpos_iff_eq_zero.mp <| eZygmundSeminorm_le_iff.mpr fun _ _ _ ↦ by simp

@[simp] theorem eZygmundSeminorm_affineMap [Module ℝ E] (P : E →ᵃ[ℝ] F) :
    eZygmundSeminorm P = 0 :=
  nonpos_iff_eq_zero.mp <| eZygmundSeminorm_le_iff.mpr fun _ _ _ ↦ by simp

/-- Subadditivity of `TauCeti.eZygmundSeminorm`. -/
theorem eZygmundSeminorm_add_le (f g : E → F) :
    eZygmundSeminorm (fun x ↦ f x + g x) ≤ eZygmundSeminorm f + eZygmundSeminorm g := by
  refine eZygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have h1 : ENNReal.ofReal (‖secondDiff (fun y ↦ f y + g y) x h‖ / ‖h‖) ≤
      ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖) + ENNReal.ofReal (‖secondDiff g x h‖ / ‖h‖) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [secondDiff_add, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hh_pos.le
  exact h1.trans (add_le_add (ofReal_le_eZygmundSeminorm hh) (ofReal_le_eZygmundSeminorm hh))

/-- Scalar homogeneity of `TauCeti.eZygmundSeminorm`. -/
theorem eZygmundSeminorm_smul (c : ℝ) (f : E → F) :
    eZygmundSeminorm (fun x ↦ c • f x) = ENNReal.ofReal |c| * eZygmundSeminorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hca : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hc)).ne'
    refine le_antisymm (eZygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_) ?_
    · rw [secondDiff_smul, norm_smul, Real.norm_eq_abs, mul_div_assoc,
        ENNReal.ofReal_mul (abs_nonneg c)]
      exact mul_le_mul_right (ofReal_le_eZygmundSeminorm hh) _
    · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top)]
      refine eZygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hca) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
        ← ENNReal.ofReal_mul (abs_nonneg c), ← mul_div_assoc, ← Real.norm_eq_abs, ← norm_smul,
        ← secondDiff_smul]
      exact ofReal_le_eZygmundSeminorm hh

/-- Precomposition bound for `TauCeti.eZygmundSeminorm` along a continuous linear map. -/
theorem eZygmundSeminorm_comp_continuousLinearMap_le [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (f : E' → F) (L : E →L[ℝ] E') :
    eZygmundSeminorm (fun x ↦ f (L x)) ≤ ENNReal.ofReal ‖L‖ * eZygmundSeminorm f := by
  refine eZygmundSeminorm_le_iff.mpr fun x h hh ↦ ?_
  have hsd : secondDiff (fun y ↦ f (L y)) x h = secondDiff f (L x) (L h) :=
    secondDiff_comp_addMonoidHom f L.toLinearMap.toAddMonoidHom x h
  rw [hsd]; rcases eq_or_ne (L h) 0 with hLh0 | hLh
  · simp [hLh0]
  · have hLh_pos : 0 < ‖L h‖ := norm_pos_iff.mpr hLh
    have hle :
        ‖secondDiff f (L x) (L h)‖ / ‖h‖ ≤ ‖L‖ * (‖secondDiff f (L x) (L h)‖ / ‖L h‖) := by
      rw [div_le_iff₀ (norm_pos_iff.mpr hh)]
      calc
        ‖secondDiff f (L x) (L h)‖ = (‖secondDiff f (L x) (L h)‖ / ‖L h‖) * ‖L h‖ :=
          (div_mul_cancel₀ _ hLh_pos.ne').symm
        _ ≤ (‖secondDiff f (L x) (L h)‖ / ‖L h‖) * (‖L‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm h) (by positivity)
        _ = ‖L‖ * (‖secondDiff f (L x) (L h)‖ / ‖L h‖) * ‖h‖ := by ring
    exact (ENNReal.ofReal_le_ofReal hle).trans <| by
      rw [ENNReal.ofReal_mul (norm_nonneg L)]
      exact mul_le_mul_right (ofReal_le_eZygmundSeminorm hLh) _

/-- The unguarded supremum over all `x, h : E` coincides with `TauCeti.eZygmundSeminorm f`. -/
theorem iSup_ofReal_norm_secondDiff_div_eq (f : E → F) :
    (⨆ (x : E) (h : E), ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖)) = eZygmundSeminorm f := by
  refine le_antisymm (iSup₂_le fun x h ↦ ?_) (eZygmundSeminorm_le_iff.mpr fun x h _ ↦
    le_iSup₂ (f := fun x h : E ↦ ENNReal.ofReal (‖secondDiff f x h‖ / ‖h‖)) x h)
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · exact ofReal_le_eZygmundSeminorm hh

end Seminorms

/-! ### 3. Homogeneous and inhomogeneous Zygmund classes -/

private lemma exists_nonneg_norm_le_of_isBounded_range {α F : Type*} [SeminormedAddCommGroup F]
    {f : α → F} (hbd : Bornology.IsBounded (Set.range f)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : α, ‖f x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hbd
  exact ⟨max B₀ 0, le_max_right _ _, fun x ↦ (hB₀ (f x) ⟨x, rfl⟩).trans (le_max_left _ _)⟩

section ZygmundClasses
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Quantitative Zygmund predicate: `f` is continuous with `‖secondDiff f x h‖ ≤ M * ‖h‖`. -/
@[expose] def IsZygmundWith (M : ℝ≥0) (f : E → F) : Prop :=
  Continuous f ∧ ∀ x h : E, ‖secondDiff f x h‖ ≤ (M : ℝ) * ‖h‖

theorem isZygmundWith_def (M : ℝ≥0) (f : E → F) :
    IsZygmundWith M f = (Continuous f ∧ ∀ x h : E, ‖secondDiff f x h‖ ≤ (M : ℝ) * ‖h‖) := rfl

@[simp, grind =] theorem isZygmundWith_iff {M : ℝ≥0} {f : E → F} :
    IsZygmundWith M f ↔ Continuous f ∧ ∀ x h : E, ‖secondDiff f x h‖ ≤ (M : ℝ) * ‖h‖ :=
  Iff.rfl

theorem IsZygmundWith.continuous {M : ℝ≥0} {f : E → F} (hf : IsZygmundWith M f) : Continuous f :=
  hf.1

theorem IsZygmundWith.norm_secondDiff_le {M : ℝ≥0} {f : E → F} (hf : IsZygmundWith M f)
    (x h : E) : ‖secondDiff f x h‖ ≤ (M : ℝ) * ‖h‖ := hf.2 x h

theorem IsZygmundWith.eZygmundSeminorm_le {M : ℝ≥0} {f : E → F} (hf : IsZygmundWith M f) :
    eZygmundSeminorm f ≤ (M : ℝ≥0∞) := (eZygmundSeminorm_le_coe_iff M).mpr hf.2

/-- Homogeneous Zygmund class $\dot{\Lambda}_*(E, F)$: continuous maps with finite seminorm. -/
@[expose] def IsHomZygmund (f : E → F) : Prop := Continuous f ∧ eZygmundSeminorm f < ∞

theorem isHomZygmund_def (f : E → F) :
    IsHomZygmund f = (Continuous f ∧ eZygmundSeminorm f < ∞) := rfl

@[simp, grind =] theorem isHomZygmund_iff {f : E → F} :
    IsHomZygmund f ↔ Continuous f ∧ eZygmundSeminorm f < ∞ := Iff.rfl

theorem IsZygmundWith.isHomZygmund {M : ℝ≥0} {f : E → F} (hf : IsZygmundWith M f) :
    IsHomZygmund f :=
  ⟨hf.1, lt_of_le_of_lt hf.eZygmundSeminorm_le ENNReal.coe_lt_top⟩

/-- For `f` in `IsHomZygmund`, `(nnZygmundSeminorm f : ℝ≥0∞)` recovers `eZygmundSeminorm f`. -/
theorem IsHomZygmund.coe_nnZygmundSeminorm_eq_eZygmundSeminorm {f : E → F}
    (hf : IsHomZygmund f) : (nnZygmundSeminorm f : ℝ≥0∞) = eZygmundSeminorm f :=
  ENNReal.coe_toNNReal hf.2.ne

/-- Every map in `TauCeti.IsHomZygmund` satisfies `IsZygmundWith (nnZygmundSeminorm f) f`. -/
theorem IsHomZygmund.isZygmundWith_nnZygmundSeminorm {f : E → F} (hf : IsHomZygmund f) :
    IsZygmundWith (nnZygmundSeminorm f) f :=
  ⟨hf.1, (eZygmundSeminorm_le_coe_iff (nnZygmundSeminorm f)).mp
    hf.coe_nnZygmundSeminorm_eq_eZygmundSeminorm.ge⟩

theorem isHomZygmund_const (c : F) : IsHomZygmund (fun _ : E ↦ c) := ⟨continuous_const, by simp⟩

theorem IsHomZygmund.add {f g : E → F} (hf : IsHomZygmund f) (hg : IsHomZygmund g) :
    IsHomZygmund (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, lt_of_le_of_lt (eZygmundSeminorm_add_le f g)
    (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩

theorem IsHomZygmund.smul {f : E → F} (c : ℝ) (hf : IsHomZygmund f) :
    IsHomZygmund (fun x ↦ c • f x) :=
  ⟨continuous_const.smul hf.1,
    by rw [eZygmundSeminorm_smul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2⟩

theorem IsHomZygmund.neg {f : E → F} (hf : IsHomZygmund f) : IsHomZygmund (fun x ↦ -f x) := by
  simpa only [neg_one_smul] using hf.smul (-1 : ℝ)

theorem IsHomZygmund.sub {f g : E → F} (hf : IsHomZygmund f) (hg : IsHomZygmund g) :
    IsHomZygmund (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsHomZygmund.comp_continuousLinearMap [NormedSpace ℝ E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → F} (hf : IsHomZygmund f)
    (L : E →L[ℝ] E') : IsHomZygmund (fun x ↦ f (L x)) :=
  ⟨hf.1.comp L.continuous, lt_of_le_of_lt (eZygmundSeminorm_comp_continuousLinearMap_le f L)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

/-- Inhomogeneous (bounded) Zygmund class $\Lambda_*(E, F)$: continuous bounded maps with finite
Zygmund seminorm. -/
@[expose] def MemZygmundClass (f : E → F) : Prop :=
  Continuous f ∧ Bornology.IsBounded (Set.range f) ∧ eZygmundSeminorm f < ∞

theorem memZygmundClass_def (f : E → F) :
    MemZygmundClass f =
      (Continuous f ∧ Bornology.IsBounded (Set.range f) ∧ eZygmundSeminorm f < ∞) := rfl

@[simp, grind =] theorem memZygmundClass_iff {f : E → F} :
    MemZygmundClass f ↔
      Continuous f ∧ Bornology.IsBounded (Set.range f) ∧ eZygmundSeminorm f < ∞ := Iff.rfl

theorem MemZygmundClass.continuous {f : E → F} (hf : MemZygmundClass f) : Continuous f := hf.1

theorem MemZygmundClass.isBounded_range {f : E → F} (hf : MemZygmundClass f) :
    Bornology.IsBounded (Set.range f) := hf.2.1

theorem MemZygmundClass.isHomZygmund {f : E → F} (hf : MemZygmundClass f) : IsHomZygmund f :=
  ⟨hf.1, hf.2.2⟩

theorem memZygmundClass_iff_isBounded_and_isHomZygmund {f : E → F} :
    MemZygmundClass f ↔ Bornology.IsBounded (Set.range f) ∧ IsHomZygmund f :=
  ⟨fun hf ↦ ⟨hf.isBounded_range, hf.isHomZygmund⟩, fun ⟨hbd, hhom⟩ ↦ ⟨hhom.1, hbd, hhom.2⟩⟩

theorem memZygmundClass_const (c : F) : MemZygmundClass (fun _ : E ↦ c) :=
  ⟨continuous_const, Bornology.isBounded_singleton.subset (Set.range_const_subset (c := c)),
    by simp⟩

theorem memZygmundClass_zero : MemZygmundClass (0 : E → F) := memZygmundClass_const 0

theorem MemZygmundClass.add {f g : E → F} (hf : MemZygmundClass f) (hg : MemZygmundClass g) :
    MemZygmundClass (fun x ↦ f x + g x) := by
  have hhom := hf.isHomZygmund.add hg.isHomZygmund
  obtain ⟨Bf, _, hBf⟩ := exists_nonneg_norm_le_of_isBounded_range hf.isBounded_range
  obtain ⟨Bg, _, hBg⟩ := exists_nonneg_norm_le_of_isBounded_range hg.isBounded_range
  refine ⟨hhom.1, isBounded_iff_forall_norm_le.mpr ⟨Bf + Bg, ?_⟩, hhom.2⟩
  rintro _ ⟨x, rfl⟩; exact (norm_add_le _ _).trans (add_le_add (hBf x) (hBg x))

theorem MemZygmundClass.smul {f : E → F} (c : ℝ) (hf : MemZygmundClass f) :
    MemZygmundClass (fun x ↦ c • f x) := by
  have hhom := hf.isHomZygmund.smul c
  obtain ⟨B, _, hB⟩ := exists_nonneg_norm_le_of_isBounded_range hf.isBounded_range
  refine ⟨hhom.1, isBounded_iff_forall_norm_le.mpr ⟨|c| * B, ?_⟩, hhom.2⟩
  rintro _ ⟨x, rfl⟩; rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)

theorem MemZygmundClass.neg {f : E → F} (hf : MemZygmundClass f) :
    MemZygmundClass (fun x ↦ -f x) := by simpa only [neg_one_smul] using hf.smul (-1 : ℝ)

theorem MemZygmundClass.sub {f g : E → F} (hf : MemZygmundClass f) (hg : MemZygmundClass g) :
    MemZygmundClass (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem MemZygmundClass.comp_continuousLinearMap [NormedSpace ℝ E] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E' → F} (hf : MemZygmundClass f)
    (L : E →L[ℝ] E') : MemZygmundClass (fun x ↦ f (L x)) :=
  let hhom := hf.isHomZygmund.comp_continuousLinearMap L;
  ⟨hhom.1, hf.isBounded_range.subset (Set.range_comp_subset_range L f), hhom.2⟩

/-- Canonical promotion of a map in `TauCeti.MemZygmundClass` to `E →ᵇ F`. -/
@[expose] def MemZygmundClass.toBoundedContinuousFunction {f : E → F}
    (hf : MemZygmundClass f) : E →ᵇ F :=
  ⟨⟨f, hf.continuous⟩, Metric.isBounded_range_iff.mp hf.isBounded_range⟩

@[simp] theorem MemZygmundClass.toBoundedContinuousFunction_apply {f : E → F}
    (hf : MemZygmundClass f) (x : E) : hf.toBoundedContinuousFunction x = f x := rfl
end ZygmundClasses

/-- The `ℝ`-submodule of bounded continuous maps `E →ᵇ F` belonging to `TauCeti.MemZygmundClass`. -/
@[expose] def zygmundSubmodule (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Submodule ℝ (E →ᵇ F) where
  carrier := {f | MemZygmundClass (f : E → F)}
  zero_mem' := memZygmundClass_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

section ZygmundSubmodule
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp] theorem mem_zygmundSubmodule_iff (f : E →ᵇ F) :
    f ∈ zygmundSubmodule E F ↔ MemZygmundClass (f : E → F) := Iff.rfl

theorem mem_zygmundSubmodule_iff_eZygmundSeminorm_lt_top (f : E →ᵇ F) :
    f ∈ zygmundSubmodule E F ↔ eZygmundSeminorm (f : E → F) < ∞ :=
  ⟨fun hf ↦ hf.2.2, fun hfin ↦ ⟨f.continuous, f.isBounded_range, hfin⟩⟩
end ZygmundSubmodule

/-! ### 4. Scale embeddings ($\mathrm{Lip}_b \subset \Lambda_* \subset C^{0,\alpha}$) -/

section ScaleEmbeddings
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every `K`-Lipschitz map `f : E → F` satisfies `IsZygmundWith (2 * K) f`. -/
theorem _root_.LipschitzWith.isZygmundWith {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) :
    IsZygmundWith (2 * K) f := by
  refine ⟨hf.continuous, fun x h ↦ ?_⟩
  have h1 : ‖f (x + h) - f x‖ ≤ (K : ℝ) * ‖h‖ := by
    simpa only [dist_eq_norm, add_sub_cancel_left] using hf.dist_le_mul (x + h) x
  have h2 : ‖f (x - h) - f x‖ ≤ (K : ℝ) * ‖h‖ := by
    simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hf.dist_le_mul (x - h) x
  rw [secondDiff_eq_sub_add_sub, NNReal.coe_mul, NNReal.coe_two]
  linarith [norm_add_le (f (x + h) - f x) (f (x - h) - f x)]

theorem _root_.LipschitzWith.eZygmundSeminorm_le {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) : eZygmundSeminorm f ≤ 2 * (K : ℝ≥0∞) := by
  simpa only [ENNReal.coe_mul, ENNReal.coe_two] using hf.isZygmundWith.eZygmundSeminorm_le

/-- Every globally Lipschitz map `f : E → F` belongs to `TauCeti.IsHomZygmund`. -/
theorem _root_.LipschitzWith.isHomZygmund {K : ℝ≥0} {f : E → F} (hf : LipschitzWith K f) :
    IsHomZygmund f := hf.isZygmundWith.isHomZygmund

/-- Every bounded globally Lipschitz map `f : E → F` belongs to `TauCeti.MemZygmundClass`. -/
theorem _root_.LipschitzWith.memZygmundClass_of_isBounded {K : ℝ≥0} {f : E → F}
    (hf : LipschitzWith K f) (hbd : Bornology.IsBounded (Set.range f)) : MemZygmundClass f :=
  ⟨hf.continuous, hbd, hf.isHomZygmund.2⟩

section HolderEmbedding
variable [NormedSpace ℝ E]

/-- Vector-valued dyadic slope telescoping under `‖secondDiff f y s‖ ≤ M * ‖s‖`. -/
theorem norm_dyadic_slope_sub_le {f : E → F} {M : ℝ}
    (hdiff : ∀ y s : E, ‖secondDiff f y s‖ ≤ M * ‖s‖) (x h : E) (m : ℕ) :
    ‖((2 : ℝ) ^ m)⁻¹ • (f (x + (2 : ℝ) ^ m • h) - f x) - (f (x + h) - f x)‖ ≤
      ((m : ℝ) * M / 2) * ‖h‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let s : E := (2 : ℝ) ^ m • h
    have h2s : (2 : ℝ) ^ (m + 1) • h = s + s := by
      dsimp [s]; rw [pow_succ', mul_smul, two_real_smul_eq_add]
    have hstep_eq : ((2 : ℝ) ^ (m + 1))⁻¹ • (f (x + (2 : ℝ) ^ (m + 1) • h) - f x) -
        ((2 : ℝ) ^ m)⁻¹ • (f (x + s) - f x) = ((2 : ℝ) ^ (m + 1))⁻¹ • secondDiff f (x + s) s := by
      have hpow_inv : ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ (m + 1))⁻¹ * 2 := by
        rw [pow_succ']; field_simp [pow_ne_zero m (two_ne_zero' ℝ)]
      rw [h2s, hpow_inv, mul_smul, ← smul_sub, secondDiff_apply]
      congr 1; rw [← add_assoc x s s, add_sub_cancel_right, two_real_smul_eq_add,
        two_real_smul_eq_add]; abel
    have hstep_bd : ‖((2 : ℝ) ^ (m + 1))⁻¹ • secondDiff f (x + s) s‖ ≤ (M / 2) * ‖h‖ := by
      have hs_norm : ‖s‖ = (2 : ℝ) ^ m * ‖h‖ := by
        dsimp [s]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (hdiff (x + s) s) (by positivity)).trans_eq ?_
      rw [hs_norm, pow_succ']; field_simp [pow_ne_zero m (two_ne_zero' ℝ)]
    have htri := norm_add_le
      (((2 : ℝ) ^ (m + 1))⁻¹ • (f (x + (2 : ℝ) ^ (m + 1) • h) - f x) -
        ((2 : ℝ) ^ m)⁻¹ • (f (x + s) - f x))
      (((2 : ℝ) ^ m)⁻¹ • (f (x + s) - f x) - (f (x + h) - f x))
    rw [sub_add_sub_cancel, hstep_eq] at htri; push_cast; linarith

private lemma rpow_mul_log_inv_le {t α : ℝ} (ht0 : 0 < t) (hα : α < 1) :
    t * Real.log (1 / t) ≤ (1 - α)⁻¹ * t ^ α := by
  let β : ℝ := 1 - α; have hβ : 0 < β := sub_pos.mpr hα
  have hlog : β * Real.log (1 / t) ≤ (t ^ β)⁻¹ := by
    rw [← Real.log_rpow (by positivity) β, one_div, ← Real.inv_rpow ht0.le]
    exact Real.log_le_self (by positivity)
  have hmul : t * (β * Real.log (1 / t)) ≤ t ^ α := by
    calc
      t * (β * Real.log (1 / t)) ≤ t * (t ^ β)⁻¹ := mul_le_mul_of_nonneg_left hlog ht0.le
      _ = t ^ α * t ^ β * (t ^ β)⁻¹ := by
        rw [← Real.rpow_add ht0, show α + β = 1 by dsimp [β]; ring, Real.rpow_one]
      _ = t ^ α := mul_inv_cancel_right₀ (Real.rpow_pos_of_pos ht0 β).ne' _
  exact (le_inv_mul_iff₀ hβ).mpr (by linarith)

/-- Every bounded Zygmund map `f : E → F` satisfies `MemHolder α f` for every `α < 1`. -/
theorem MemZygmundClass.memHolder_of_lt_one {f : E → F} (hf : MemZygmundClass f) {α : ℝ≥0}
    (hα : α < 1) : MemHolder α f := by
  have hα' : (α : ℝ) < 1 := NNReal.coe_lt_one.mpr hα
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr hα'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); let M : ℝ≥0 := nnZygmundSeminorm f
  have hdiff := hf.isHomZygmund.isZygmundWith_nnZygmundSeminorm.norm_secondDiff_le
  obtain ⟨B, hB0, hB⟩ := exists_nonneg_norm_le_of_isBounded_range hf.isBounded_range
  let K_real : ℝ := 4 * B + (M : ℝ) / (2 * Real.log 2 * (1 - (α : ℝ)))
  let K : ℝ≥0 := ⟨K_real, by positivity⟩; let D : ℝ≥0 := ⟨2 * B, by positivity⟩
  have hnear : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E), dist x y < ((1 / 2 : ℝ≥0) : ℝ) →
      dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
    intro x _ y _ hxy; let h : E := y - x
    have hdist : dist x y = ‖h‖ := by rw [dist_comm, dist_eq_norm]
    rcases eq_or_lt_of_le (norm_nonneg h) with hh0 | hh_pos
    · rw [(sub_eq_zero.mp (norm_eq_zero.mp hh0.symm)).symm, dist_self]; positivity
    · have hh_lt : ‖h‖ < 1 / 2 := by simpa [hdist] using hxy
      have hinv_gt : 2 < 1 / ‖h‖ := (lt_div_iff₀ hh_pos).mpr (by linarith)
      let m : ℕ := ⌊Real.log (1 / ‖h‖) / Real.log 2⌋₊
      have hm_le : (m : ℝ) ≤ Real.log (1 / ‖h‖) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
      have h2m_inv : ((2 : ℝ) ^ m)⁻¹ < 2 * ‖h‖ := by
        have hexp := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp
          (Nat.lt_floor_add_one (Real.log (1 / ‖h‖) / Real.log 2)))
        rw [Real.exp_log (by positivity), ← Nat.cast_succ, Real.exp_natCast_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_succ'] at hexp
        exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr
          (by linarith [(div_lt_iff₀ hh_pos).mp hexp])
      have hdy := norm_dyadic_slope_sub_le hdiff x h m
      let u := ((2 : ℝ) ^ m)⁻¹ • (f (x + (2 : ℝ) ^ m • h) - f x)
      have hsub_dy : ‖f (x + h) - f x‖ ≤ ‖u‖ + ((m : ℝ) * (M : ℝ) / 2) * ‖h‖ := by
        have htri := norm_add_le (f (x + h) - f x - u) u
        rw [sub_add_cancel] at htri; rw [norm_sub_rev] at hdy; linarith
      have hterm1 : ‖u‖ ≤ 4 * B * ‖h‖ ^ (α : ℝ) := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h2B : ‖f (x + (2 : ℝ) ^ m • h) - f x‖ ≤ 2 * B :=
          (norm_sub_le _ _).trans (by linarith [hB (x + (2 : ℝ) ^ m • h), hB x])
        have hh_le : ‖h‖ ≤ ‖h‖ ^ (α : ℝ) := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hh_pos (by linarith) hα'.le
        calc ((2 : ℝ) ^ m)⁻¹ * ‖f (x + (2 : ℝ) ^ m • h) - f x‖
          _ ≤ (2 * ‖h‖) * (2 * B) := mul_le_mul h2m_inv.le h2B (norm_nonneg _) (by positivity)
          _ ≤ 4 * B * ‖h‖ ^ (α : ℝ) := by nlinarith
      have hterm2 : ((m : ℝ) * (M : ℝ) / 2) * ‖h‖ ≤
          ((M : ℝ) / (2 * Real.log 2 * (1 - (α : ℝ)))) * ‖h‖ ^ (α : ℝ) := by
        have hm_mul : (m : ℝ) * (M : ℝ) / 2 ≤
            ((M : ℝ) / (2 * Real.log 2)) * Real.log (1 / ‖h‖) := by
          have := mul_le_mul_of_nonneg_right hm_le M.coe_nonneg
          linarith [div_le_div_of_nonneg_right this (by norm_num : (0 : ℝ) ≤ 2),
            show Real.log (1 / ‖h‖) / Real.log 2 * (M : ℝ) / 2 =
              (M : ℝ) / (2 * Real.log 2) * Real.log (1 / ‖h‖) by ring]
        calc ((m : ℝ) * (M : ℝ) / 2) * ‖h‖
          _ ≤ ((M : ℝ) / (2 * Real.log 2)) * (‖h‖ * Real.log (1 / ‖h‖)) := by
            have := mul_le_mul_of_nonneg_right hm_mul hh_pos.le; linarith
          _ ≤ ((M : ℝ) / (2 * Real.log 2)) * ((1 - (α : ℝ))⁻¹ * ‖h‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_mul_log_inv_le hh_pos hα') (by positivity)
          _ = ((M : ℝ) / (2 * Real.log 2 * (1 - (α : ℝ)))) * ‖h‖ ^ (α : ℝ) := by
            field_simp [hlog2.ne', h1α_pos.ne']
      rw [hdist, dist_comm (f x), dist_eq_norm, ← add_sub_cancel x y]
      change ‖f (x + h) - f x‖ ≤ K_real * ‖h‖ ^ (α : ℝ); dsimp [K_real]; linarith
  have hdiam : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E), dist (f x) (f y) ≤ (D : ℝ) :=
    fun x _ y _ ↦ dist_eq_norm (f x) (f y) ▸
      (norm_sub_le _ _).trans (by change _ ≤ 2 * B; linarith [hB x, hB y])
  exact ⟨_, holderOnWith_univ.mp
    (HolderOnWith.of_dist_lt_of_dist_le (by norm_num : (0 : ℝ≥0) < 1 / 2) hnear hdiam)⟩

/-- For `α < 1`, `TauCeti.zygmundSubmodule E F` lies in `TauCeti.holderSubmodule ℝ α`. -/
theorem zygmundSubmodule_le_holderSubmodule_of_lt_one {α : ℝ≥0} (hα : α < 1) :
    zygmundSubmodule E F ≤ holderSubmodule ℝ α :=
  fun f hf ↦ (mem_holderSubmodule_iff f).mpr (hf.memHolder_of_lt_one hα)

/-- Canonical promotion of a bounded Zygmund map into `TauCeti.HolderSpace α E F` for `α < 1`. -/
@[expose] def MemZygmundClass.toHolderSpace {f : E → F} (hf : MemZygmundClass f) {α : ℝ≥0}
    (hα : α < 1) : HolderSpace α E F :=
  HolderSpace.ofBoundedContinuousFunction hf.toBoundedContinuousFunction
    (hf.memHolder_of_lt_one hα)

@[simp] theorem MemZygmundClass.toHolderSpace_apply {f : E → F} (hf : MemZygmundClass f) {α : ℝ≥0}
    (hα : α < 1) (x : E) : hf.toHolderSpace hα x = f x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x
end HolderEmbedding
end ScaleEmbeddings

/-! ### 5. Lacunary Weierstrass series and truncated Hölder cusp witnesses -/

section ScaleWitnesses
private lemma summable_lacunary_term {φ : ℝ → ℝ} (hφ_bd : ∀ θ : ℝ, |φ θ| ≤ 1) {b : ℝ}
    (hb : 1 < b) (t : ℝ) : Summable (fun n : ℕ ↦ b⁻¹ ^ n * φ (b ^ n * Real.pi * t)) := by
  have hinv0 : 0 ≤ b⁻¹ := by positivity
  refine (summable_geometric_of_lt_one hinv0 (inv_lt_one_of_one_lt₀ hb)).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hinv0 n)]
  exact mul_le_of_le_one_right (pow_nonneg hinv0 n) (hφ_bd _)

private lemma norm_lacunary_tsum_le {φ : ℝ → ℝ} (hφ_bd : ∀ θ : ℝ, |φ θ| ≤ 1) {b : ℝ}
    (hb : 1 < b) (t : ℝ) : |∑' n : ℕ, b⁻¹ ^ n * φ (b ^ n * Real.pi * t)| ≤ (1 - b⁻¹)⁻¹ := by
  have hinv0 : 0 ≤ b⁻¹ := by positivity
  have hgeom := summable_geometric_of_lt_one hinv0 (inv_lt_one_of_one_lt₀ hb)
  rw [← Real.norm_eq_abs, ← tsum_geometric_of_lt_one hinv0 (inv_lt_one_of_one_lt₀ hb)]
  refine (norm_tsum_le_tsum_norm (summable_lacunary_term hφ_bd hb t).norm).trans
    (Summable.tsum_le_tsum (fun n ↦ ?_) (summable_lacunary_term hφ_bd hb t).norm hgeom)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hinv0 n)]
  exact mul_le_of_le_one_right (pow_nonneg hinv0 n) (hφ_bd _)

private lemma memZygmundClass_lacunary {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_bd : ∀ θ : ℝ, |φ θ| ≤ 1)
    (hφ_sd : ∀ A B : ℝ, φ (A + B) + φ (A - B) - 2 * φ A = 2 * φ A * (Real.cos B - 1)) {b : ℝ}
    (hb : 1 < b) :
    MemZygmundClass (fun t : ℝ ↦ ∑' n : ℕ, b⁻¹ ^ n * φ (b ^ n * Real.pi * t)) := by
  let F : ℝ → ℝ := fun t ↦ ∑' n : ℕ, b⁻¹ ^ n * φ (b ^ n * Real.pi * t)
  have hb0 : 0 < b := zero_lt_one.trans hb; have hden : 0 < b - 1 := sub_pos.mpr hb
  have hinv0 : 0 ≤ b⁻¹ := by positivity
  have hgeom := summable_geometric_of_lt_one hinv0 (inv_lt_one_of_one_lt₀ hb)
  have htsum_geom : (∑' n : ℕ, b⁻¹ ^ n) = b / (b - 1) := by
    rw [tsum_geometric_of_lt_one hinv0 (inv_lt_one_of_one_lt₀ hb)]; field_simp [hb0.ne', hden.ne']
  have hF_cont : Continuous F := continuous_tsum (fun n ↦ by fun_prop) hgeom fun n t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hinv0 n)]
    exact mul_le_of_le_one_right (pow_nonneg hinv0 n) (hφ_bd _)
  have hF_bd : Bornology.IsBounded (Set.range F) :=
    isBounded_iff_forall_norm_le.mpr ⟨(1 - b⁻¹)⁻¹, by
      rintro _ ⟨t, rfl⟩; simpa only [Real.norm_eq_abs] using norm_lacunary_tsum_le hφ_bd hb t⟩
  let M : ℝ := (Real.pi ^ 2 + 4) * b / (b - 1); have hM0 : 0 ≤ M := by positivity
  have hF_sd : ∀ x h : ℝ, 0 < h → |secondDiff F x h| ≤ M * h := by
    intro x h hh
    let term : ℕ → ℝ := fun n ↦ b⁻¹ ^ n *
      (φ (b ^ n * Real.pi * (x + h)) + φ (b ^ n * Real.pi * (x - h)) - 2 * φ (b ^ n * Real.pi * x))
    have hsp := summable_lacunary_term hφ_bd hb (x + h)
    have hsm := summable_lacunary_term hφ_bd hb (x - h)
    have hs0 := summable_lacunary_term hφ_bd hb x
    have hterm_sum : Summable term :=
      ((hsp.add hsm).sub (hs0.mul_left 2)).congr fun n ↦ by dsimp [term]; ring
    have hsd_eq : secondDiff F x h = ∑' n : ℕ, term n := by
      rw [secondDiff_apply, smul_eq_mul, (hsp.tsum_add hsm).symm,
        (tsum_mul_left (a := (2 : ℝ))).symm, ← (hsp.add hsm).tsum_sub (hs0.mul_left 2)]
      exact tsum_congr fun n ↦ by dsimp [term]; ring
    have hterm_id : ∀ n : ℕ, |term n| ≤ 2 * b⁻¹ ^ n * (1 - Real.cos (b ^ n * Real.pi * h)) := by
      intro n
      have harg : φ (b ^ n * Real.pi * (x + h)) + φ (b ^ n * Real.pi * (x - h)) - 2 * φ (b ^ n *
          Real.pi * x) = 2 * φ (b ^ n * Real.pi * x) * (Real.cos (b ^ n * Real.pi * h) - 1) := by
        rw [show b ^ n * Real.pi * (x + h) = b ^ n * Real.pi * x + b ^ n * Real.pi * h by ring,
          show b ^ n * Real.pi * (x - h) = b ^ n * Real.pi * x - b ^ n * Real.pi * h by ring]
        exact hφ_sd _ _
      have hcos_le : 0 ≤ 1 - Real.cos (b ^ n * Real.pi * h) := sub_nonneg.mpr (Real.cos_le_one _)
      dsimp [term]; rw [harg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hinv0 n),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm, abs_of_nonneg hcos_le]
      have hprod := mul_le_mul_of_nonneg_right (hφ_bd (b ^ n * Real.pi * x)) hcos_le
      linarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * b⁻¹ ^ n by positivity)]
    have hhigh : ∀ n : ℕ, |term n| ≤ 4 * b⁻¹ ^ n := fun n ↦ by
      nlinarith [hterm_id n, pow_nonneg hinv0 n, Real.neg_one_le_cos (b ^ n * Real.pi * h)]
    have hlow : ∀ n : ℕ, |term n| ≤ Real.pi ^ 2 * h ^ 2 * b ^ n := fun n ↦ by
      have hc : b⁻¹ ^ n * (b ^ n) ^ 2 = b ^ n := by
        rw [sq, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul]
      calc |term n| ≤ 2 * b⁻¹ ^ n * ((b ^ n * Real.pi * h) ^ 2 / 2) := by
            nlinarith [hterm_id n, pow_nonneg hinv0 n,
              Real.one_sub_sq_div_two_le_cos (x := b ^ n * Real.pi * h)]
        _ = Real.pi ^ 2 * h ^ 2 * b ^ n := by linear_combination Real.pi ^ 2 * h ^ 2 * hc
    have hnorm_sum : Summable (fun n : ℕ ↦ |term n|) := by
      simpa only [Real.norm_eq_abs] using hterm_sum.norm
    have habs_tsum : |secondDiff F x h| ≤ ∑' n : ℕ, |term n| := by
      rw [hsd_eq]; simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hterm_sum.norm
    rcases le_or_gt 1 h with hh1 | hh1
    · calc |secondDiff F x h| ≤ ∑' n : ℕ, 4 * b⁻¹ ^ n :=
            habs_tsum.trans (Summable.tsum_le_tsum hhigh hnorm_sum (hgeom.mul_left 4))
        _ = (4 * b) / (b - 1) := by rw [tsum_mul_left, htsum_geom, mul_div_assoc]
        _ ≤ M * 1 := by
          dsimp [M]; rw [mul_one]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Real.pi]) hden.le
        _ ≤ M * h := mul_le_mul_of_nonneg_left hh1 hM0
    · have hlogb : 0 < Real.log b := Real.log_pos hb; let N : ℕ := ⌊Real.log h⁻¹ / Real.log b⌋₊
      have hN_le : (N : ℝ) ≤ Real.log h⁻¹ / Real.log b :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (one_lt_inv₀ hh |>.mpr hh1).le) hlogb.le)
      have hbN_le : b ^ N * h ≤ 1 := by
        have hexp := Real.exp_le_exp.mpr ((le_div_iff₀ hlogb).mp hN_le)
        rw [Real.exp_natCast_mul, Real.exp_log hb0, Real.exp_log (by positivity)] at hexp
        exact (mul_le_mul_of_nonneg_right hexp hh.le).trans_eq (inv_mul_cancel₀ hh.ne')
      have hbN1_lt : b⁻¹ ^ (N + 1) < h := by
        have hexp := Real.exp_lt_exp.mpr ((div_lt_iff₀ hlogb).mp
          (Nat.lt_floor_add_one (Real.log h⁻¹ / Real.log b)))
        rw [Real.exp_log (by positivity), ← Nat.cast_succ, Real.exp_natCast_mul, Real.exp_log hb0]
          at hexp; rw [inv_pow]; exact inv_lt_of_inv_lt₀ hh hexp
      have hfin_bd : (∑ n ∈ Finset.range (N + 1), |term n|) ≤ (Real.pi ^ 2 * b / (b - 1)) * h := by
        calc (∑ n ∈ Finset.range (N + 1), |term n|)
          _ ≤ ∑ n ∈ Finset.range (N + 1), Real.pi ^ 2 * h ^ 2 * b ^ n :=
            Finset.sum_le_sum fun n _ ↦ hlow n
          _ = Real.pi ^ 2 * h ^ 2 * ((b ^ (N + 1) - 1) / (b - 1)) := by
            rw [← Finset.mul_sum, geom_sum_eq hb.ne']
          _ ≤ Real.pi ^ 2 * h ^ 2 * (b ^ (N + 1) / (b - 1)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hden.le)
              (by positivity)
          _ = (Real.pi ^ 2 * b / (b - 1)) * h * (b ^ N * h) := by rw [pow_succ']; ring
          _ ≤ (Real.pi ^ 2 * b / (b - 1)) * h := mul_le_of_le_one_right (by positivity) hbN_le
      have htail_bd : (∑' k : ℕ, |term (k + (N + 1))|) ≤ (4 * b / (b - 1)) * h := by
        calc (∑' k : ℕ, |term (k + (N + 1))|) ≤ ∑' k : ℕ, 4 * b⁻¹ ^ (N + 1) * b⁻¹ ^ k := by
              refine Summable.tsum_le_tsum (fun k ↦ ?_)
                (hnorm_sum.comp_injective (add_left_injective (N + 1)))
                (hgeom.mul_left (4 * b⁻¹ ^ (N + 1)))
              simpa only [pow_add, mul_comm (b⁻¹ ^ k), ← mul_assoc] using hhigh (k + (N + 1))
          _ = 4 * b⁻¹ ^ (N + 1) * (b / (b - 1)) := by rw [tsum_mul_left, htsum_geom]
          _ ≤ 4 * h * (b / (b - 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (4 * b / (b - 1)) * h := by ring
      rw [← hnorm_sum.sum_add_tsum_nat_add (N + 1)] at habs_tsum
      exact habs_tsum.trans ((add_le_add hfin_bd htail_bd).trans_eq (by dsimp [M]; ring))
  refine ⟨hF_cont, hF_bd, lt_of_le_of_lt ((eZygmundSeminorm_le_ofReal_iff hM0).mpr ?_)
    ENNReal.ofReal_lt_top⟩
  intro x h
  rcases lt_trichotomy h 0 with hlt | rfl | hgt
  · rw [← secondDiff_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg hlt]
    exact hF_sd x (-h) (neg_pos.mpr hlt)
  · simp
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgt]
    exact hF_sd x h hgt

/-- The lacunary Weierstrass cosine series $\sum_{n=0}^\infty b^{-n} \cos(b^n \pi t)$. -/
@[expose] noncomputable def weierstrassCos (b : ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, b⁻¹ ^ n * Real.cos (b ^ n * Real.pi * t)

theorem weierstrassCos_def (b : ℝ) :
    weierstrassCos b = fun t ↦ ∑' n : ℕ, b⁻¹ ^ n * Real.cos (b ^ n * Real.pi * t) := rfl

theorem weierstrassCos_apply (b t : ℝ) :
    weierstrassCos b t = ∑' n : ℕ, b⁻¹ ^ n * Real.cos (b ^ n * Real.pi * t) := rfl

theorem summable_weierstrassCos_term {b : ℝ} (hb : 1 < b) (t : ℝ) :
    Summable (fun n : ℕ ↦ b⁻¹ ^ n * Real.cos (b ^ n * Real.pi * t)) :=
  summable_lacunary_term Real.abs_cos_le_one hb t

/-- Uniform geometric bound `|weierstrassCos b t| ≤ (1 - b⁻¹)⁻¹` for `1 < b`. -/
theorem abs_weierstrassCos_le {b : ℝ} (hb : 1 < b) (t : ℝ) :
    |weierstrassCos b t| ≤ (1 - b⁻¹)⁻¹ :=
  norm_lacunary_tsum_le Real.abs_cos_le_one hb t

/-- For every `1 < b`, `TauCeti.weierstrassCos b` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_weierstrassCos {b : ℝ} (hb : 1 < b) : MemZygmundClass (weierstrassCos b) :=
  memZygmundClass_lacunary Real.continuous_cos Real.abs_cos_le_one
    (fun A B ↦ by rw [Real.cos_add, Real.cos_sub]; ring) hb

/-- The base-`4` lacunary Weierstrass sine series $\sum_{n=0}^\infty 4^{-n} \sin(4^n \pi t)$. -/
@[expose] noncomputable def weierstrassSinFour (t : ℝ) : ℝ :=
  ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * t)

theorem weierstrassSinFour_def :
    weierstrassSinFour = fun t ↦ ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * t) :=
  rfl

theorem weierstrassSinFour_apply (t : ℝ) :
    weierstrassSinFour t = ∑' n : ℕ, (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * t) := rfl

theorem summable_weierstrassSinFour_term (t : ℝ) :
    Summable (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * t)) :=
  summable_lacunary_term Real.abs_sin_le_one (by norm_num : (1 : ℝ) < 4) t

/-- `TauCeti.weierstrassSinFour` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_weierstrassSinFour : MemZygmundClass weierstrassSinFour :=
  memZygmundClass_lacunary Real.continuous_sin Real.abs_sin_le_one
    (fun A B ↦ by rw [Real.sin_add, Real.sin_sub]; ring) (by norm_num : (1 : ℝ) < 4)

/-- `TauCeti.weierstrassSinFour` is not globally `K`-Lipschitz for any `K : ℝ≥0`. -/
theorem not_exists_lipschitzWith_weierstrassSinFour :
    ¬ ∃ K : ℝ≥0, LipschitzWith K weierstrassSinFour := by
  rintro ⟨K, hK⟩; obtain ⟨N, hN⟩ := exists_nat_gt (K : ℝ)
  let h : ℝ := (1 / 2 : ℝ) * (4 : ℝ)⁻¹ ^ N; have hh_pos : 0 < h := by positivity
  have hw0 : weierstrassSinFour 0 = 0 := by simp [weierstrassSinFour_apply]
  have hsplit := ((summable_weierstrassSinFour_term h).sum_add_tsum_nat_add (N + 1)).symm
  have htail_zero : (∑' k : ℕ, (4 : ℝ)⁻¹ ^ (k + (N + 1)) * Real.sin ((4 : ℝ) ^ (k + (N + 1)) *
      Real.pi * h)) = 0 := by
    convert tsum_zero with k
    have hcancel : (4 : ℝ) ^ N * (4 : ℝ)⁻¹ ^ N = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    have harg : (4 : ℝ) ^ (k + (N + 1)) * Real.pi * h = ((2 * 4 ^ k : ℕ) : ℝ) * Real.pi := by
      dsimp [h]; push_cast; rw [pow_add, pow_succ]
      linear_combination 2 * (4 : ℝ) ^ k * Real.pi * hcancel
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  have hfin_ge : 2 * ((N : ℝ) + 1) * h ≤
      ∑ n ∈ Finset.range (N + 1), (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * h) := by
    have hterm_ge : ∀ n ∈ Finset.range (N + 1),
        2 * h ≤ (4 : ℝ)⁻¹ ^ n * Real.sin ((4 : ℝ) ^ n * Real.pi * h) := by
      intro n hn; let θ : ℝ := (4 : ℝ) ^ n * Real.pi * h
      have hθ_le : θ ≤ Real.pi / 2 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        have hpow_le : (4 : ℝ) ^ n * (4 : ℝ)⁻¹ ^ (n + m) ≤ 1 := by
          rw [pow_add (4 : ℝ)⁻¹ n m, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num),
            one_pow, one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
        dsimp [θ, h]; linarith [mul_le_mul_of_nonneg_right hpow_le (half_pos Real.pi_pos).le]
      have hsin_ge := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_le
      have hc : (4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      have heq_2h : 2 * h = (4 : ℝ)⁻¹ ^ n * (2 / Real.pi * θ) := by
        dsimp [θ]; calc 2 * h = ((4 : ℝ)⁻¹ ^ n * (4 : ℝ) ^ n) * (2 * h) := by rw [hc, one_mul]
          _ = (4 : ℝ)⁻¹ ^ n * (2 / Real.pi * ((4 : ℝ) ^ n * Real.pi * h)) := by
            field_simp [Real.pi_pos.ne']
      rw [heq_2h]; exact mul_le_mul_of_nonneg_left hsin_ge (by positivity)
    refine (Finset.sum_le_sum hterm_ge).trans_eq' ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hwh_ge : 2 * ((N : ℝ) + 1) * h ≤ weierstrassSinFour h := by
    rw [weierstrassSinFour_apply, hsplit, htail_zero, add_zero]; exact hfin_ge
  have hlip : |weierstrassSinFour h - weierstrassSinFour 0| ≤ (K : ℝ) * |h - 0| := by
    simpa only [Real.dist_eq] using hK.dist_le_mul h 0
  rw [hw0, sub_zero, sub_zero, abs_of_pos hh_pos,
    abs_of_nonneg (le_trans (by positivity) hwh_ge)] at hlip; nlinarith

/-- Multivariate base-`4` Weierstrass sine witness on `EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] noncomputable def euclideanWeierstrassSinFour (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  weierstrassSinFour (x.ofLp 0)

theorem euclideanWeierstrassSinFour_def (d : ℕ) :
    euclideanWeierstrassSinFour d = fun x ↦ weierstrassSinFour (x.ofLp 0) := rfl

theorem euclideanWeierstrassSinFour_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanWeierstrassSinFour d x = weierstrassSinFour (x.ofLp 0) := rfl

/-- `TauCeti.euclideanWeierstrassSinFour d` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_euclideanWeierstrassSinFour (d : ℕ) :
    MemZygmundClass (euclideanWeierstrassSinFour d) := by
  let proj0 : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by change ‖x.ofLp 0‖ ≤ 1 * ‖x‖; simpa only [one_mul] using PiLp.norm_apply_le x 0)
  exact memZygmundClass_weierstrassSinFour.comp_continuousLinearMap proj0

/-- `TauCeti.euclideanWeierstrassSinFour d` is not globally `K`-Lipschitz for any `K : ℝ≥0`. -/
theorem not_exists_lipschitzWith_euclideanWeierstrassSinFour (d : ℕ) :
    ¬ ∃ K : ℝ≥0, LipschitzWith K (euclideanWeierstrassSinFour d) := by
  rintro ⟨K, hK⟩
  refine not_exists_lipschitzWith_weierstrassSinFour ⟨K, LipschitzWith.of_dist_le_mul fun s t ↦ ?_⟩
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have hval : ∀ u : ℝ, euclideanWeierstrassSinFour d (u • e0) = weierstrassSinFour u :=
    fun u ↦ by simp [euclideanWeierstrassSinFour_apply, e0]
  rw [← hval s, ← hval t]; refine (hK.dist_le_mul (s • e0) (t • e0)).trans_eq ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.dist_eq,
    Real.norm_eq_abs]

section TruncatedCusp
variable {E : Type*} [NormedAddCommGroup E]

/-- The truncated `α`-Hölder radial cusp `x ↦ min (‖x‖ ^ (α : ℝ)) 1` on a normed group `E`. -/
@[expose] noncomputable def truncatedHolderCusp (α : ℝ≥0) (x : E) : ℝ :=
  min (‖x‖ ^ (α : ℝ)) 1

theorem truncatedHolderCusp_def (α : ℝ≥0) :
    (truncatedHolderCusp α : E → ℝ) = fun x ↦ min (‖x‖ ^ (α : ℝ)) 1 := rfl

theorem truncatedHolderCusp_apply (α : ℝ≥0) (x : E) :
    truncatedHolderCusp α x = min (‖x‖ ^ (α : ℝ)) 1 := rfl

theorem isBounded_range_truncatedHolderCusp (α : ℝ≥0) :
    Bornology.IsBounded (Set.range (truncatedHolderCusp α : E → ℝ)) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
  rw [truncatedHolderCusp_apply, Real.norm_eq_abs,
    abs_of_nonneg (le_min (Real.rpow_nonneg (norm_nonneg x) _) zero_le_one)]
  exact min_le_right _ _

/-- For `α ≤ 1`, `TauCeti.truncatedHolderCusp α` is globally `α`-Hölder with constant `1`. -/
theorem holderWith_truncatedHolderCusp {α : ℝ≥0} (hα : α ≤ 1) :
    HolderWith 1 α (truncatedHolderCusp α : E → ℝ) := by
  have htrunc_lip : LipschitzWith 1 (fun t : ℝ ↦ min t 1) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb, abs_le] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def,
    truncatedHolderCusp_def] using
    (holderWith_one.mpr htrunc_lip).comp (holderWith_norm_rpow (E := E) hα)

theorem memHolder_truncatedHolderCusp {α : ℝ≥0} (hα : α ≤ 1) :
    MemHolder α (truncatedHolderCusp α : E → ℝ) := ⟨1, holderWith_truncatedHolderCusp hα⟩

/-- On any nontrivial normed space `E`, for `0 < α < 1`, `truncatedHolderCusp α` fails
`TauCeti.IsHomZygmund`. -/
theorem not_isHomZygmund_truncatedHolderCusp [NormedSpace ℝ E] [Nontrivial E] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) : ¬ IsHomZygmund (truncatedHolderCusp α : E → ℝ) := by
  intro hf; let M : ℝ≥0 := nnZygmundSeminorm (truncatedHolderCusp α : E → ℝ)
  have hM := hf.isZygmundWith_nnZygmundSeminorm.norm_secondDiff_le
  have hα0' : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα0
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hα1)
  obtain ⟨v, hv⟩ := exists_ne (0 : E); let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let t : ℝ := ((M : ℝ) + 1)⁻¹ ^ ((1 - (α : ℝ))⁻¹)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr hM1_pos) _
  have ht_le_one : t ≤ 1 := Real.rpow_le_one (by positivity)
    (inv_le_one_of_one_le₀ (by linarith [M.coe_nonneg])) (by positivity)
  have htu : ‖t • u‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
  have hc : ∀ x : E, ‖x‖ ≤ 1 → truncatedHolderCusp α x = ‖x‖ ^ (α : ℝ) := fun x hx ↦ by
    rw [truncatedHolderCusp_apply, min_eq_left (Real.rpow_le_one (norm_nonneg x) hx α.coe_nonneg)]
  have hbd := hM 0 (t • u)
  rw [secondDiff_apply, zero_add, zero_sub, hc 0 (by simp),
    hc (t • u) (by rw [htu]; exact ht_le_one),
    hc (-(t • u)) (by rw [norm_neg, htu]; exact ht_le_one), norm_zero, Real.zero_rpow hα0'.ne',
    smul_zero, sub_zero, norm_neg, htu, ← two_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    at hbd
  have ht_eq : (M : ℝ) * t = t ^ (α : ℝ) * ((M : ℝ) * ((M : ℝ) + 1)⁻¹) := by
    have hb : t ^ (1 - (α : ℝ)) = ((M : ℝ) + 1)⁻¹ := by
      dsimp [t]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one]
    conv_lhs => rw [show t = t ^ (α : ℝ) * ((M : ℝ) + 1)⁻¹ by
      rw [← hb, ← Real.rpow_add ht_pos, add_sub_cancel, Real.rpow_one]]
    ring
  have h2le := le_of_mul_le_mul_left (by change _ ≤ _ at hbd; linarith : t ^ (α : ℝ) * 2 ≤
    t ^ (α : ℝ) * ((M : ℝ) * ((M : ℝ) + 1)⁻¹)) (Real.rpow_pos_of_pos ht_pos _)
  have hlt1 : (M : ℝ) * ((M : ℝ) + 1)⁻¹ < 1 := (mul_inv_lt_iff₀ hM1_pos).mpr (by linarith)
  linarith

theorem not_memZygmundClass_truncatedHolderCusp [NormedSpace ℝ E] [Nontrivial E] {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) : ¬ MemZygmundClass (truncatedHolderCusp α : E → ℝ) := fun hf ↦
  not_isHomZygmund_truncatedHolderCusp hα0 hα1 hf.isHomZygmund

/-- Endpoint sharpness at `α = 0`: `truncatedHolderCusp 0` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_truncatedHolderCusp_zero :
    MemZygmundClass (truncatedHolderCusp 0 : E → ℝ) := by
  have heq : (truncatedHolderCusp 0 : E → ℝ) = fun _ ↦ 1 := by
    ext x; simp [truncatedHolderCusp_apply]
  rw [heq]; exact memZygmundClass_const 1

/-- Endpoint sharpness at `α = 1`: `truncatedHolderCusp 1` belongs to `TauCeti.MemZygmundClass`. -/
theorem memZygmundClass_truncatedHolderCusp_one :
    MemZygmundClass (truncatedHolderCusp 1 : E → ℝ) :=
  (holderWith_one.mp (holderWith_truncatedHolderCusp (E := E) le_rfl)).memZygmundClass_of_isBounded
    (isBounded_range_truncatedHolderCusp 1)
end TruncatedCusp
end ScaleWitnesses

/-! ### 6. Chord-deviation estimate and Jonsson–Wallin affine approximation -/

section ChordDeviation

private lemma abs_dyadic_le_of_secondDiff_le_unit {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hdiff : ∀ x h : ℝ, 0 < h → h ≤ 1 / 2 → x - h ∈ Icc (0 : ℝ) 1 → x + h ∈ Icc (0 : ℝ) 1 →
      |secondDiff f x h| ≤ M * h) :
    ∀ k j : ℕ, j ≤ 2 ^ k →
      |f ((j : ℝ) / (2 : ℝ) ^ k)| ≤ (1 - (2 : ℝ)⁻¹ ^ k) * (M / 2) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj_cases : j = 0 ∨ j = 1 := by omega
    rcases hj_cases with rfl | rfl <;> simp [hf0, hf1]
  | succ k ih =>
    intro j hj
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : i ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
      have harg : ((i + i : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) = (i : ℝ) / (2 : ℝ) ^ k := by
        push_cast; rw [pow_succ']; field_simp [hpow.ne']; ring
      rw [harg]
      refine (ih i hi).trans ?_
      have hmono : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ k := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) k]
      nlinarith
    · have hi1 : i + 1 ≤ 2 ^ k := by rw [pow_succ'] at hj; omega
      have hi0 : i ≤ 2 ^ k := le_of_lt (Nat.lt_of_succ_le hi1)
      let x : ℝ := ((2 * i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)
      let h : ℝ := (2 : ℝ)⁻¹ ^ (k + 1)
      have hh_le : h ≤ 1 / 2 := by
        dsimp [h]
        have h1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [pow_succ']; linarith
      have hxm : x - h = (i : ℝ) / (2 : ℝ) ^ k := by
        dsimp [x, h]; rw [inv_pow, pow_succ']; push_cast; field_simp [hpow.ne']; ring
      have hxp : x + h = ((i + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
        dsimp [x, h]; rw [inv_pow, pow_succ']; push_cast; field_simp [hpow.ne']; ring
      have hxm_mem : x - h ∈ Icc (0 : ℝ) 1 := by
        rw [hxm]; exact ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hi0)⟩
      have hxp_mem : x + h ∈ Icc (0 : ℝ) 1 := by
        rw [hxp]; exact ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hi1)⟩
      have hsd := hdiff x h (by positivity) hh_le hxm_mem hxp_mem
      have h2f : 2 * f x = f (x + h) + f (x - h) - secondDiff f x h := by
        rw [secondDiff_apply, smul_eq_mul]; ring
      have h2abs : 2 * |f x| = |2 * f x| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have habs : 2 * |f x| ≤ |f (x + h)| + |f (x - h)| + |secondDiff f x h| := by
        linarith [h2abs, h2f ▸ abs_sub (f (x + h) + f (x - h)) (secondDiff f x h),
          abs_add_le (f (x + h)) (f (x - h))]
      have hgeom : (2 : ℝ)⁻¹ ^ k = 2 * h := by dsimp [h]; rw [pow_succ]; ring
      have hih_m : |f (x - h)| ≤ (1 - 2 * h) * (M / 2) := by
        rw [hxm, ← hgeom]; exact ih i hi0
      have hih_p : |f (x + h)| ≤ (1 - 2 * h) * (M / 2) := by
        rw [hxp, ← hgeom]; exact ih (i + 1) hi1
      have hrhs : (1 - 2 * h) * (M / 2) + (1 - 2 * h) * (M / 2) + M * h =
          2 * ((1 - h) * (M / 2)) := by ring
      change |f x| ≤ (1 - h) * (M / 2)
      linarith

private lemma abs_le_of_secondDiff_le_unit {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcont : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hdiff : ∀ x h : ℝ, 0 < h → h ≤ 1 / 2 → x - h ∈ Icc (0 : ℝ) 1 → x + h ∈ Icc (0 : ℝ) 1 →
      |secondDiff f x h| ≤ M * h)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |f t| ≤ M / 2 := by
  let u : ℕ → ℝ := fun k ↦ ((⌊t * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ k
  have hu_mem : ∀ k : ℕ, u k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hle := Nat.floor_le (mul_nonneg ht.1 hpow.le)
    exact ⟨by positivity, (div_le_one hpow).mpr (by nlinarith [ht.2])⟩
  have hu_bound : ∀ k : ℕ, |f (u k)| ≤ M / 2 := fun k ↦ by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hj : ⌊t * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k := Nat.cast_le.mp <|
      (Nat.floor_le (mul_nonneg ht.1 hpow.le)).trans (by push_cast; nlinarith [ht.2])
    have hdy := abs_dyadic_le_of_secondDiff_le_unit hM hf0 hf1 hdiff k _ hj
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) k]
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
    have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl1 := Nat.floor_le (mul_nonneg ht.1 hpow.le)
    have hfl2 := Nat.lt_floor_add_one (t * (2 : ℝ) ^ k)
    rw [Real.norm_eq_abs, abs_le, inv_pow]
    dsimp [u]
    constructor
    · have h1 := div_le_div_of_nonneg_right (show -1 ≤ ((⌊t * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) -
        t * (2 : ℝ) ^ k by linarith) hpow.le
      rwa [sub_div, mul_div_cancel_right₀ t hpow.ne', neg_div, one_div] at h1
    · have h1 := div_le_div_of_nonneg_right (show ((⌊t * (2 : ℝ) ^ k⌋₊ : ℕ) : ℝ) -
        t * (2 : ℝ) ^ k ≤ 0 by linarith) hpow.le
      rw [sub_div, mul_div_cancel_right₀ t hpow.ne', zero_div] at h1
      exact h1.trans (by positivity)
  have hwithin : Tendsto u atTop (𝓝[Icc (0 : ℝ) 1] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Eventually.of_forall hu_mem)
  exact le_of_tendsto (((hcont.continuousWithinAt ht).tendsto.comp hwithin).abs)
    (Eventually.of_forall hu_bound)

/-- Chord-deviation estimate: if `g : ℝ → ℝ` is continuous on `[p, q]` (`p < q`) and its second
differences inside `[p, q]` at scales `h ≤ (q - p) / 2` are bounded by `M * h`, then `g`
deviates from its chord on `[p, q]` by at most `(q - p) / 2 * M`. -/
theorem abs_sub_affine_le_of_secondDiff_le {g : ℝ → ℝ} {p q M : ℝ} (hpq : p < q) (hM : 0 ≤ M)
    (hcont : ContinuousOn g (Icc p q))
    (hdiff : ∀ x h : ℝ, 0 < h → h ≤ (q - p) / 2 → x - h ∈ Icc p q → x + h ∈ Icc p q →
      |secondDiff g x h| ≤ M * h)
    {t : ℝ} (ht : t ∈ Icc p q) :
    |g t - (g p + (g q - g p) / (q - p) * (t - p))| ≤ (q - p) / 2 * M := by
  have hlen : 0 < q - p := sub_pos.mpr hpq
  let L : ℝ → ℝ := fun u ↦ g p + (g q - g p) / (q - p) * (u - p)
  let f : ℝ → ℝ := fun s ↦ g (p + s * (q - p)) - L (p + s * (q - p))
  have hf_cont : ContinuousOn f (Icc 0 1) :=
    (hcont.comp (f := fun s : ℝ ↦ p + s * (q - p)) (by fun_prop)
      fun _ hs ↦ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩).sub (by dsimp [L]; fun_prop)
  have hf0 : f 0 = 0 := by simp [f, L]
  have hf1 : f 1 = 0 := by
    dsimp [f, L]; rw [show p + 1 * (q - p) = q by ring, div_mul_cancel₀ _ hlen.ne']; ring
  have hf_diff : ∀ x h : ℝ, 0 < h → h ≤ 1 / 2 → x - h ∈ Icc (0 : ℝ) 1 → x + h ∈ Icc (0 : ℝ) 1 →
      |secondDiff f x h| ≤ (M * (q - p)) * h := by
    intro x h hh0 hh1 hxm hxp
    have hsd : secondDiff f x h = secondDiff g (p + x * (q - p)) (h * (q - p)) := by
      dsimp [f, L]; simp only [secondDiff_apply, smul_eq_mul]
      rw [show p + (x + h) * (q - p) = p + x * (q - p) + h * (q - p) by ring,
        show p + (x - h) * (q - p) = p + x * (q - p) - h * (q - p) by ring]; ring
    rw [hsd]
    linarith [hdiff (p + x * (q - p)) (h * (q - p)) (mul_pos hh0 hlen) (by nlinarith)
      ⟨by nlinarith [hxm.1], by nlinarith [hxm.2]⟩ ⟨by nlinarith [hxp.1], by nlinarith [hxp.2]⟩]
  have hs_mem : (t - p) / (q - p) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hlen.le, (div_le_one hlen).mpr (sub_le_sub_right ht.2 p)⟩
  have hres :=
    abs_le_of_secondDiff_le_unit (mul_nonneg hM hlen.le) hf_cont hf0 hf1 hf_diff hs_mem
  dsimp [f, L] at hres
  rw [show p + (t - p) / (q - p) * (q - p) = t by rw [div_mul_cancel₀ _ hlen.ne']; ring] at hres
  linarith

end ChordDeviation

section JonssonWallin
section ParallelogramAndRay
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parallelogram second-difference identity recovering `g (u + v) - g u - g v` when `g 0 = 0`. -/
theorem secondDiff_parallelogram_sub {g : E → ℝ} (hg0 : g 0 = 0) (u v : E) :
    secondDiff g ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u + v)) -
      secondDiff g ((1 / 2 : ℝ) • (u + v)) ((1 / 2 : ℝ) • (u - v)) = g (u + v) - g u - g v := by
  have h1 : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u + v) = u + v := by rw [← add_smul]; norm_num
  have h2 : (1 / 2 : ℝ) • (u + v) + (1 / 2 : ℝ) • (u - v) = u := by
    rw [← smul_add, add_add_sub_cancel, ← two_real_smul_eq_add, smul_smul]; norm_num
  have h3 : (1 / 2 : ℝ) • (u + v) - (1 / 2 : ℝ) • (u - v) = v := by
    rw [← smul_sub, add_sub_sub_cancel, ← two_real_smul_eq_add, smul_smul]; norm_num
  rw [secondDiff_apply, secondDiff_apply, h1, sub_self, hg0, h2, h3]; simp only [smul_eq_mul]; ring

/-- Almost-additivity `|g (u + v) - g u - g v| ≤ K * (‖u‖ + ‖v‖)` for centered Zygmund `g`. -/
theorem abs_add_sub_le_of_secondDiff_le {g : E → ℝ} {K : ℝ} (hg0 : g 0 = 0)
    (hdiff : ∀ y h : E, |secondDiff g y h| ≤ K * ‖h‖) (u v : E) :
    |g (u + v) - g u - g v| ≤ K * (‖u‖ + ‖v‖) := by
  by_cases hzero : ∀ x : E, x = 0
  · rw [hzero u, hzero v, add_zero, hg0]; simp
  · push Not at hzero; obtain ⟨w, hw⟩ := hzero
    have hK : 0 ≤ K :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hdiff 0 w)) (norm_pos_iff.mpr hw)
    let m : E := (1 / 2 : ℝ) • (u + v); let δ : E := (1 / 2 : ℝ) • (u - v)
    have hm : ‖m‖ ≤ (1 / 2 : ℝ) * (‖u‖ + ‖v‖) := by
      dsimp [m]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_add_le u v) (by norm_num)
    have hδ : ‖δ‖ ≤ (1 / 2 : ℝ) * (‖u‖ + ‖v‖) := by
      dsimp [δ]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left (norm_sub_le u v) (by norm_num)
    rw [← secondDiff_parallelogram_sub hg0 u v]
    refine ((abs_sub _ _).trans (add_le_add (hdiff m m) (hdiff m δ))).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hm hK, mul_le_mul_of_nonneg_left hδ hK]

theorem abs_finset_sum_sub_le_of_secondDiff_le {ι : Type*} {g : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hg0 : g 0 = 0) (hdiff : ∀ y h : E, |secondDiff g y h| ≤ K * ‖h‖) (s : Finset ι) (v : ι → E)
    (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) : |g (∑ i ∈ s, v i) - ∑ i ∈ s, g (v i)| ≤ (s.card : ℝ) ^ 2 * K := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg0]
  | insert a t hat ih =>
    have hva : ‖v a‖ ≤ 1 := hv a (Finset.mem_insert_self a t)
    have hvt : ∀ i ∈ t, ‖v i‖ ≤ 1 := fun i hi ↦ hv i (Finset.mem_insert_of_mem hi)
    have hS : ‖∑ i ∈ t, v i‖ ≤ (t.card : ℝ) :=
      (norm_sum_le t v).trans ((Finset.sum_le_sum hvt).trans_eq (by simp))
    rw [Finset.sum_insert hat, Finset.sum_insert hat, Finset.card_insert_of_notMem hat,
      show g (v a + ∑ i ∈ t, v i) - (g (v a) + ∑ i ∈ t, g (v i)) =
        (g (v a + ∑ i ∈ t, v i) - g (v a) - g (∑ i ∈ t, v i)) +
          (g (∑ i ∈ t, v i) - ∑ i ∈ t, g (v i)) by ring]; push_cast
    refine ((abs_add_le _ _).trans
      (add_le_add (abs_add_sub_le_of_secondDiff_le hg0 hdiff (v a) _) (ih hvt))).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) t.card,
      mul_le_mul_of_nonneg_left (add_le_add hva hS) hK]

/-- Signed ray homogeneity bound on `[-1, 1]` along any vector `e : E` with `‖e‖ ≤ 1`. -/
theorem abs_smul_sub_mul_le_of_secondDiff_le {g : E → ℝ} {K : ℝ} (hK : 0 ≤ K) (hcont : Continuous g)
    (hg0 : g 0 = 0) (hdiff : ∀ y h : E, |secondDiff g y h| ≤ K * ‖h‖) {e : E} (he : ‖e‖ ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) : |g (t • e) - t * g e| ≤ (3 / 2 : ℝ) * K := by
  let φ : ℝ → ℝ := fun s ↦ g (s • e)
  have hφ_cont : Continuous φ := hcont.comp (continuous_id.smul continuous_const)
  have hφ_diff : ∀ s r : ℝ, 0 < r → |secondDiff φ s r| ≤ K * r := fun s r hr ↦ by
    have h1 : secondDiff φ s r = secondDiff g (s • e) (r • e) := by
      simp only [φ, secondDiff_apply, add_smul, sub_smul, smul_eq_mul]
    rw [h1]; refine (hdiff (s • e) (r • e)).trans ?_; rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) hK]
  have hunit : ∀ s ∈ Icc (0 : ℝ) 1, |g (s • e) - s * g e| ≤ (1 / 2 : ℝ) * K := fun s hs ↦ by
    simpa [φ, zero_smul, one_smul, hg0, mul_comm (g e) s, mul_comm _ K] using
      abs_sub_affine_le_of_secondDiff_le zero_lt_one hK hφ_cont.continuousOn
        (fun y r hr _ _ _ ↦ hφ_diff y r hr) hs
  rcases le_or_gt 0 t with ht0 | ht0
  · exact (hunit t ⟨ht0, (abs_le.mp ht).2⟩).trans (by linarith)
  · have hpos_part := hunit (-t) ⟨by linarith, by linarith [(abs_le.mp ht).1]⟩
    have hsym_bd : |g (t • e) + g ((-t) • e)| ≤ K := by
      rw [show g (t • e) + g ((-t) • e) = secondDiff g 0 (t • e) by
        rw [secondDiff_apply, zero_add, zero_sub, hg0, smul_zero, sub_zero, neg_smul]]
      refine (hdiff 0 (t • e)).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul ht he (norm_nonneg e) zero_le_one) hK]
    rw [show g (t • e) - t * g e =
      (g (t • e) + g ((-t) • e)) - (g ((-t) • e) - (-t) * g e) by ring]
    linarith [abs_sub (g (t • e) + g ((-t) • e)) (g ((-t) • e) - (-t) * g e)]
end ParallelogramAndRay

/-- Quantitative forward Jonsson–Wallin affine approximation on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsZygmundWith.exists_affineMap_ball {d : ℕ} {C : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsZygmundWith C f) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ,
      (∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ (((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (C : ℝ)) * r) ∧
      BddAbove ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ∧
      sSup ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) ≤
        (((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (C : ℝ)) * r := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (f (x₀ + r • y) - f x₀) / r
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : Continuous g := by have := hf.continuous; dsimp [g]; fun_prop
  have hg_diff : ∀ y h : EuclideanSpace ℝ (Fin d), |secondDiff g y h| ≤ (C : ℝ) * ‖h‖ :=
      fun y h ↦ by
    have hsd : secondDiff g y h = secondDiff f (x₀ + r • y) (r • h) / r := by
      simp only [g, secondDiff_apply, smul_eq_mul]
      rw [show x₀ + r • (y + h) = (x₀ + r • y) + r • h by rw [smul_add, add_assoc],
        show x₀ + r • (y - h) = (x₀ + r • y) - r • h by rw [smul_sub, add_sub_assoc]]; ring
    rw [hsd, abs_div, abs_of_pos hr, div_le_iff₀ hr]
    have hbd := hf.norm_secondDiff_le (x₀ + r • y) (r • h)
    rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hr.le] at hbd; linarith
  let L₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    ∑ i : Fin d, g (EuclideanSpace.single i 1) • (EuclideanSpace.proj i).toLinearMap
  have hL₀ : ∀ z, L₀ z = ∑ i : Fin d, z.ofLp i * g (EuclideanSpace.single i 1) :=
    fun z ↦ by simp [L₀, LinearMap.sum_apply, mul_comm]
  let P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ f x₀ + L₀ (x - x₀), linear := L₀,
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, add_sub_assoc, map_add]; ring }
  have hP_bd : ∀ x ∈ Metric.ball x₀ r,
      |f x - P x| ≤ (((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (C : ℝ)) * r := fun x hx ↦ by
    let y : EuclideanSpace ℝ (Fin d) := r⁻¹ • (x - x₀)
    have hy_lt : ‖y‖ < 1 := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hdist : ‖x - x₀‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
      exact (inv_mul_lt_iff₀ hr).mpr (by linarith)
    have hy_coord : ∀ i : Fin d, |y.ofLp i| ≤ 1 := fun i ↦ by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le y i).trans hy_lt.le
    let v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ y.ofLp i • EuclideanSpace.single i 1
    have hv_sum : ∑ i : Fin d, v i = y := by ext j; simp [v, Pi.single_apply]
    have hsum_bd := abs_finset_sum_sub_le_of_secondDiff_le C.coe_nonneg hg0 hg_diff Finset.univ v
      fun i _ ↦ by
        dsimp [v]; rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        exact hy_coord i
    rw [hv_sum, Finset.card_univ, Fintype.card_fin] at hsum_bd
    have hray_bd : |∑ i : Fin d, g (v i) - L₀ y| ≤ (3 / 2 : ℝ) * d * (C : ℝ) := by
      rw [hL₀, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        abs_smul_sub_mul_le_of_secondDiff_le C.coe_nonneg hg_cont hg0 hg_diff
          (by rw [PiLp.norm_single, norm_one]) (hy_coord i)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hgy_bd : |g y - L₀ y| ≤ ((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (C : ℝ) := by
      have htri := abs_add_le (g y - ∑ i : Fin d, g (v i)) (∑ i : Fin d, g (v i) - L₀ y)
      rw [sub_add_sub_cancel] at htri; linarith
    have hrescale : f x - P x = r * (g y - L₀ y) := by
      have hsub : x - x₀ = r • y := by dsimp [y]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      change f x - (f x₀ + L₀ (x - x₀)) = r * (g y - L₀ y)
      dsimp [g]; rw [show x₀ + r • y = x by rw [← hsub, add_sub_cancel], hsub, map_smul,
        smul_eq_mul]; field_simp [hr.ne']; ring
    rw [hrescale, abs_mul, abs_of_pos hr, mul_comm r]; exact mul_le_mul_of_nonneg_right hgy_bd hr.le
  have hbdd : BddAbove ((fun x ↦ |f x - P x|) '' Metric.ball x₀ r) :=
    ⟨(((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (C : ℝ)) * r, by rintro _ ⟨x, hx, rfl⟩; exact hP_bd x hx⟩
  refine ⟨P, hP_bd, hbdd, csSup_le ⟨|f x₀ - P x₀|, x₀, Metric.mem_ball_self hr, rfl⟩ ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hP_bd x hx

/-- Forward Jonsson–Wallin ball affine approximation for `f` in `TauCeti.IsHomZygmund`. -/
theorem IsHomZygmund.exists_affineMap_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsHomZygmund f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r :=
  ⟨((d : ℝ) ^ 2 + (3 / 2 : ℝ) * d) * (nnZygmundSeminorm f : ℝ), by positivity,
    fun x₀ {_} hr ↦ let ⟨P, hP, _, _⟩ :=
      hf.isZygmundWith_nnZygmundSeminorm.exists_affineMap_ball x₀ hr; ⟨P, hP⟩⟩

theorem MemZygmundClass.exists_affineMap_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemZygmundClass f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r :=
  hf.isHomZygmund.exists_affineMap_ball

/-- Uniform `O(r)` affine approximation on every Euclidean ball implies continuity of `f`. -/
theorem continuous_of_forall_exists_affineMap_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hM : 0 ≤ M)
    (happrox : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r) :
    Continuous f := by
  rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff]; intro ε hε
  let r : ℝ := ε / (4 * (M + 1)); have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2Mr : 2 * M * r ≤ ε / 2 := by
    dsimp [r]; rw [show 2 * M * (ε / (4 * (M + 1))) = (2 * M * ε) / (4 * (M + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨P, hP⟩ := happrox x₀ hr_pos
  have hP_cont : Continuous P := by
    rw [show (P : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ P.linear (x - x₀) + P x₀ by
      ext x; simpa only [vadd_eq_add, sub_add_cancel] using P.map_vadd x₀ (x - x₀)]
    exact (P.linear.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)).add continuous_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hP_cont.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun {x} hx ↦ ?_⟩
  have hPx : |P x - P x₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ₁ (hx.trans_le (min_le_right _ _))
  have h1 := hP x (Metric.mem_ball.mpr (hx.trans_le (min_le_left _ _)))
  have h2 := hP x₀ (Metric.mem_ball_self hr_pos)
  rw [Real.dist_eq, show f x - f x₀ = (f x - P x) + (P x - P x₀) - (f x₀ - P x₀) by ring]
  linarith [abs_sub ((f x - P x) + (P x - P x₀)) (f x₀ - P x₀), abs_add_le (f x - P x) (P x - P x₀)]

/-- Quantitative converse Jonsson–Wallin seminorm bound (`≤ 8 * M`). -/
theorem eZygmundSeminorm_le_of_forall_exists_affineMap_ball {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (happrox : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r) :
    eZygmundSeminorm f ≤ ENNReal.ofReal (8 * M) := by
  rw [eZygmundSeminorm_le_ofReal_iff (by positivity)]; intro x h
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    obtain ⟨P, hP⟩ := happrox x (show 0 < 2 * ‖h‖ by positivity)
    have hxp := hP (x + h) (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
    have hxm := hP (x - h) (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
    have hx0 := hP x (Metric.mem_ball_self (by positivity))
    have hsd_eq : secondDiff f x h =
        (f (x + h) - P (x + h)) + (f (x - h) - P (x - h)) - 2 * (f x - P x) := by
      have hsub := secondDiff_sub f P x h
      rw [secondDiff_affineMap P x h, sub_zero] at hsub; rw [← hsub, secondDiff_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, hsd_eq]
    have : |2 * (f x - P x)| = 2 * |f x - P x| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_sub ((f (x + h) - P (x + h)) + (f (x - h) - P (x - h))) (2 * (f x - P x)),
      abs_add_le (f (x + h) - P (x + h)) (f (x - h) - P (x - h))]

/-- Converse Jonsson–Wallin theorem: uniform `O(r)` ball approximation gives `IsHomZygmund`. -/
theorem isHomZygmund_of_exists_affineMap_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r) :
    IsHomZygmund f := by
  obtain ⟨_, hM, happrox⟩ := h
  exact ⟨continuous_of_forall_exists_affineMap_ball hM happrox,
    lt_of_le_of_lt (eZygmundSeminorm_le_of_forall_exists_affineMap_ball hM happrox)
      ENNReal.ofReal_lt_top⟩

/-- Jonsson–Wallin characterization of `TauCeti.IsHomZygmund` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isHomZygmund_iff_exists_affineMap_ball {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsHomZygmund f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r :=
  ⟨IsHomZygmund.exists_affineMap_ball, isHomZygmund_of_exists_affineMap_ball⟩

/-- Jonsson–Wallin characterization of `TauCeti.MemZygmundClass` on `EuclideanSpace ℝ (Fin d)`. -/
theorem memZygmundClass_iff_isBounded_and_exists_affineMap_ball {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    MemZygmundClass f ↔ Bornology.IsBounded (Set.range f) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        ∃ P : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ, ∀ x ∈ Metric.ball x₀ r, |f x - P x| ≤ M * r := by
  rw [memZygmundClass_iff_isBounded_and_isHomZygmund, isHomZygmund_iff_exists_affineMap_ball]

/-- Joint multivariate non-Lipschitz benchmark on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem euclideanWeierstrassSinFour_benchmark (d : ℕ) :
    MemZygmundClass (euclideanWeierstrassSinFour d) ∧
      (∀ {α : ℝ≥0}, α < 1 → MemHolder α (euclideanWeierstrassSinFour d)) ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) {r : ℝ}, 0 < r →
        ∃ P : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ,
          ∀ x ∈ Metric.ball x₀ r, |euclideanWeierstrassSinFour d x - P x| ≤ M * r) ∧
      ¬ ∃ K : ℝ≥0, LipschitzWith K (euclideanWeierstrassSinFour d) :=
  ⟨memZygmundClass_euclideanWeierstrassSinFour d,
    fun hα ↦ (memZygmundClass_euclideanWeierstrassSinFour d).memHolder_of_lt_one hα,
    (memZygmundClass_euclideanWeierstrassSinFour d).exists_affineMap_ball,
    not_exists_lipschitzWith_euclideanWeierstrassSinFour d⟩
end JonssonWallin
end TauCeti
