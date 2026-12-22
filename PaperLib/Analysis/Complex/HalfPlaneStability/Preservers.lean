module

public import PaperLib.Analysis.Complex.HalfPlaneStability.Basic
public import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
public import PaperLib.RingTheory.MvPolynomial.RealWeightInitial
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Hurwitz-Based Stability Preservers for Multivariate Complex Polynomials

Closure properties of upper-half-plane stability (`MvPolynomial.IsHalfPlaneStable`) derived from
the multivariate Hurwitz zero-free theorem (`HurwitzZeroFree`), elementary algebraic preservers
(`HalfPlaneStability.Basic`), and real-weighted initial forms (`RealWeightInitial`).

Every topological Hurwitz limit theorem on `upperHalfPolydomain ι` carries the mathematically
necessary `[Finite ι]` hypothesis (an infinite product of open half-planes is not open in the
product topology). All algebraic and analytic preservers (`coordSpecialize`, `subsetSpecialize`,
`pderiv`, `multiPDeriv`, `hasseDeriv`, `lieb_sokal`, `lieb_sokal_sum`, `realWeightInitialForm`)
lift to arbitrary `ι : Type*` without `[Finite ι]` via finite variable support. Via
`im_eval_pderiv_div_eval_nonpos`, both the classical Lieb--Sokal lemma (`lieb_sokal`) and its
nonnegative directional version (`lieb_sokal_sum`) hold without any `degreeOf i f ≤ 1` hypothesis,
and `IsHalfPlaneStable.realWeightInitialForm` holds for every `w : ι → ℝ` (including `0` and
negative weights).

## Main declarations

* **Polydomain & Hurwitz closure**: `upperHalfPolydomain`, `isOpen_upperHalfPolydomain`,
  `convex_upperHalfPolydomain`, `isPreconnected_upperHalfPolydomain`,
  `isConnected_upperHalfPolydomain`, `isHalfPlaneStable_iff_forall_upperHalfPolydomain`,
  `isHalfPlaneStable_rename_iff_of_injective`,
  `eq_zero_or_isHalfPlaneStable_of_tendstoLocallyUniformlyOn`,
  `eq_zero_or_isHalfPlaneStable_of_tendstoUniformlyOn`,
  `eq_zero_or_isHalfPlaneStable_of_totalDegree_le`,
  `eq_zero_or_isHalfPlaneStable_of_support_subset`.
* **Boundary specialization**: `coordSpecialize_monomial`, `support_coordSpecialize_subset`,
  `totalDegree_coordSpecialize_le`, `continuous_coeff_coordSpecialize`,
  `IsHalfPlaneStable.coordSpecialize_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.coordSpecialize_real_eq_zero_or_isHalfPlaneStable`, `subsetSpecialize`,
  `IsHalfPlaneStable.subsetSpecialize_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.eval_optionEquivLeft_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.eval_option_zero_eq_zero_or_isHalfPlaneStable`.
* **Differentiation**: `IsHalfPlaneStable.pderiv_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.iterate_pderiv_eq_zero_or_isHalfPlaneStable`, `multiPDeriv`,
  `multiPDeriv_zero`, `multiPDeriv_single`, `multiPDeriv_add`, `multiPDeriv_comm`,
  `coeff_multiPDeriv`, `IsHalfPlaneStable.multiPDeriv_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.hasseDeriv_eq_zero_or_isHalfPlaneStable`.
* **Lieb--Sokal lemma**: `isHalfPlaneStable_add_X_none_mul_iff`,
  `IsHalfPlaneStable.coeff_X_none_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.const_of_add_X_none_mul_eq_zero_or_isHalfPlaneStable`,
  `IsHalfPlaneStable.im_eval_sum_pderiv_div_eval_nonpos`, `lieb_sokal_lift_sum`, `lieb_sokal_sum`,
  `lieb_sokal_lift`, `lieb_sokal_C_mul`, `lieb_sokal`.
* **Initial forms**: `coeff_coordAffine_zero`, `realWeightedDeg_rename_of_injective`,
  `realWeightInitialForm_rename_of_injective`, `IsHalfPlaneStable.realWeightInitialForm`.
* **Witnesses**: `isHalfPlaneStable_X_mul_X_sub_one_finTwo`,
  `not_isHalfPlaneStable_coordSpecialize_lower_half_plane`, `coordSpecialize_real_eq_zero_witness`,
  `lieb_sokal_high_degree_witness`, `realWeightInitialForm_witness_finTwo`,
  `multiPDeriv_witness_finTwo`.
-/

public section

open Filter Set
open scoped Topology

namespace MvPolynomial

/-! ### Open Upper-Half-Plane Polydomain and Hurwitz Closure -/

section Polydomain

variable {ι κ : Type*}

/-- The open upper-half-plane polydomain `{z : ι → ℂ | ∀ i, 0 < (z i).im}`. -/
def upperHalfPolydomain (ι : Type*) : Set (ι → ℂ) := {z | ∀ i, 0 < (z i).im}

theorem upperHalfPolydomain_def (ι : Type*) :
    upperHalfPolydomain ι = {z : ι → ℂ | ∀ i, 0 < (z i).im} := by rfl

@[simp, grind =] theorem mem_upperHalfPolydomain_iff {z : ι → ℂ} :
    z ∈ upperHalfPolydomain ι ↔ ∀ i, 0 < (z i).im := by rfl

/-- `upperHalfPolydomain ι` is nonempty, witnessed by `fun _ ↦ Complex.I`. -/
theorem nonempty_upperHalfPolydomain (ι : Type*) : (upperHalfPolydomain ι).Nonempty :=
  ⟨fun _ ↦ Complex.I, fun _ ↦ by simp⟩

/-- For finite `ι`, `upperHalfPolydomain ι` is open in the product topology on `ι → ℂ`. -/
theorem isOpen_upperHalfPolydomain [Finite ι] : IsOpen (upperHalfPolydomain ι) := by
  rw [show upperHalfPolydomain ι = ⋂ i : ι, (fun z : ι → ℂ ↦ (z i).im) ⁻¹' Ioi 0 by ext z; simp]
  exact isOpen_iInter_of_finite fun i ↦
    (Complex.continuous_im.comp (continuous_apply i)).isOpen_preimage _ isOpen_Ioi

/-- `upperHalfPolydomain ι` is convex in the real vector space `ι → ℂ`. -/
theorem convex_upperHalfPolydomain (ι : Type*) : Convex ℝ (upperHalfPolydomain ι) := by
  intro x hx y hy a b ha hb hab i
  rw [show ((a • x + b • y) i).im = a * (x i).im + b * (y i).im by
    simp [Complex.add_im, Complex.real_smul, Complex.mul_im]]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using mul_pos (by linarith : 0 < b) (hy i)
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- `upperHalfPolydomain ι` is preconnected for any index type `ι`. -/
theorem isPreconnected_upperHalfPolydomain (ι : Type*) :
    IsPreconnected (upperHalfPolydomain ι) := (convex_upperHalfPolydomain ι).isPreconnected

/-- `upperHalfPolydomain ι` is connected for any index type `ι`. -/
theorem isConnected_upperHalfPolydomain (ι : Type*) : IsConnected (upperHalfPolydomain ι) :=
  ⟨nonempty_upperHalfPolydomain ι, isPreconnected_upperHalfPolydomain ι⟩

theorem isHalfPlaneStable_iff_forall_upperHalfPolydomain {f : MvPolynomial ι ℂ} :
    f.IsHalfPlaneStable ↔ ∀ z ∈ upperHalfPolydomain ι, eval z f ≠ 0 :=
  isHalfPlaneStable_iff_forall

/-- Injective variable renaming is an exact equivalence on half-plane stability. -/
theorem isHalfPlaneStable_rename_iff_of_injective {φ : ι → κ} (hφ : Function.Injective φ)
    (f : MvPolynomial ι ℂ) : (rename φ f).IsHalfPlaneStable ↔ f.IsHalfPlaneStable := by
  classical
  refine ⟨fun h ↦ isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_, fun hf ↦ hf.rename φ⟩
  let w : κ → ℂ := fun j ↦ if hj : ∃ i, φ i = j then z hj.choose else Complex.I
  have hw_im : ∀ j, 0 < (w j).im := fun j ↦ by
    by_cases hj : ∃ i, φ i = j
    · simp only [w, dite_eq_left hj]; exact hz hj.choose
    · simp [w, dite_eq_right hj]
  have hw_comp : w ∘ φ = z := funext fun i ↦ by
    have hi : ∃ i', φ i' = φ i := ⟨i, rfl⟩
    simp only [Function.comp_apply, w, dite_eq_left hi]; rw [hφ hi.choose_spec]
  have hev := h.eval_ne_zero hw_im; rwa [eval_rename, hw_comp] at hev

@[simp, grind =] theorem isHalfPlaneStable_rename_some_iff (f : MvPolynomial ι ℂ) :
    (rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable ↔ f.IsHalfPlaneStable :=
  isHalfPlaneStable_rename_iff_of_injective (Option.some_injective ι) f

/-- **Hurwitz closure under locally uniform convergence on `upperHalfPolydomain ι`.** -/
theorem eq_zero_or_isHalfPlaneStable_of_tendstoLocallyUniformlyOn [Finite ι] {l : Filter κ}
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ}
    (hconv : TendstoLocallyUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l
      (upperHalfPolydomain ι))
    (hstab : ∃ᶠ k in l, (p k).IsHalfPlaneStable) : q = 0 ∨ q.IsHalfPlaneStable :=
  (hurwitz_eval_of_tendstoLocallyUniformlyOn isOpen_upperHalfPolydomain
    (isPreconnected_upperHalfPolydomain ι) hconv
    (hstab.mono fun _ hk ↦ isHalfPlaneStable_iff_forall_upperHalfPolydomain.mp hk)).imp_right
    isHalfPlaneStable_iff_forall_upperHalfPolydomain.mpr

/-- **Hurwitz closure under uniform convergence on compact subsets of `upperHalfPolydomain ι`.** -/
theorem eq_zero_or_isHalfPlaneStable_of_tendstoUniformlyOn [Finite ι] {l : Filter κ}
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ}
    (hconv : ∀ K ⊆ upperHalfPolydomain ι, IsCompact K →
      TendstoUniformlyOn (fun k z ↦ eval z (p k)) (fun z ↦ eval z q) l K)
    (hstab : ∃ᶠ k in l, (p k).IsHalfPlaneStable) : q = 0 ∨ q.IsHalfPlaneStable :=
  (hurwitz_eval isOpen_upperHalfPolydomain (isPreconnected_upperHalfPolydomain ι) hconv
    (hstab.mono fun _ hk ↦ isHalfPlaneStable_iff_forall_upperHalfPolydomain.mp hk)).imp_right
    isHalfPlaneStable_iff_forall_upperHalfPolydomain.mpr

/-- **Hurwitz closure under bounded total degree and coefficientwise convergence.** -/
theorem eq_zero_or_isHalfPlaneStable_of_totalDegree_le [Finite ι] {l : Filter κ}
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {d : ℕ}
    (hdeg : ∀ᶠ k in l, (p k).totalDegree ≤ d)
    (hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    (hstab : ∃ᶠ k in l, (p k).IsHalfPlaneStable) : q = 0 ∨ q.IsHalfPlaneStable :=
  eq_zero_or_isHalfPlaneStable_of_tendstoUniformlyOn
    (fun _ _ hK ↦ tendstoUniformlyOn_eval_of_totalDegree_le hdeg hcoeff hK) hstab

/-- **Hurwitz closure under fixed finite monomial support and coefficientwise convergence.** -/
theorem eq_zero_or_isHalfPlaneStable_of_support_subset [Finite ι] {l : Filter κ}
    {p : κ → MvPolynomial ι ℂ} {q : MvPolynomial ι ℂ} {S : Finset (ι →₀ ℕ)}
    (hSp : ∀ᶠ k in l, (p k).support ⊆ S) (hSq : q.support ⊆ S)
    (hcoeff : ∀ m ∈ S, Tendsto (fun k ↦ (p k).coeff m) l (𝓝 (q.coeff m)))
    (hstab : ∃ᶠ k in l, (p k).IsHalfPlaneStable) : q = 0 ∨ q.IsHalfPlaneStable :=
  eq_zero_or_isHalfPlaneStable_of_tendstoUniformlyOn
    (fun _ _ hK ↦ tendstoUniformlyOn_eval_of_support_subset hSp hSq hcoeff hK) hstab

end Polydomain

/-! ### Closed Upper-Half-Plane and Real-Boundary Specialization -/

section Specialization

variable {ι κ : Type*}

private lemma tendsto_I_div_nat_add_one :
    Tendsto (fun k : ℕ ↦ Complex.I / ((k : ℂ) + 1)) atTop (𝓝 (0 : ℂ)) := by
  have hcoe : Tendsto (fun k : ℕ ↦ (((1 : ℝ) / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      |>.congr' (Eventually.of_forall fun _ ↦ rfl)
  have hmul := tendsto_const_nhds (x := Complex.I).mul hcoe
  rw [mul_zero] at hmul; exact hmul.congr fun k ↦ by push_cast; ring

private lemma im_add_I_div_pos {w : ℂ} (hw : 0 ≤ w.im) (k : ℕ) :
    0 < (w + Complex.I / ((k : ℂ) + 1)).im := by
  rw [Complex.add_im, show Complex.I / ((k : ℂ) + 1) = ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I by
      rw [div_eq_mul_inv, mul_comm]; push_cast; rfl,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
    mul_zero, add_zero]
  exact add_pos_of_nonneg_of_pos hw (inv_pos.mpr (by positivity))

/-- Explicit action of `coordSpecialize` on a monomial. -/
theorem coordSpecialize_monomial [DecidableEq ι] (i : ι) (w : ℂ) (s : ι →₀ ℕ) (c : ℂ) :
    coordSpecialize i w (monomial s c) = monomial (s.erase i) (c * w ^ (s i)) := by
  rw [coordSpecialize_def, aeval_monomial, algebraMap_eq, monomial_eq, map_mul, mul_assoc]
  congr 1
  by_cases hi : i ∈ s.support
  · rw [Finsupp.prod, ← Finset.mul_prod_erase s.support _ hi, Function.update_self, ← map_pow]
    congr 1; rw [Finsupp.prod, Finsupp.support_erase]
    exact Finset.prod_congr rfl fun _ hj ↦ by simp [Finset.ne_of_mem_erase hj]
  · rw [Finsupp.notMem_support_iff.mp hi, pow_zero, map_one, one_mul, Finsupp.prod, Finsupp.prod,
      Finsupp.support_erase, Finset.erase_eq_of_notMem hi]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj); simp [hji]

/-- The support of `coordSpecialize i w f` lies in `f.support.image (·.erase i)` uniformly in `w`.
-/
theorem support_coordSpecialize_subset [DecidableEq ι] (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ) :
    (coordSpecialize i w f).support ⊆ f.support.image (fun s ↦ s.erase i) := by
  intro m hm; rw [f.as_sum, map_sum] at hm
  obtain ⟨s, hs, hms⟩ := Finset.mem_biUnion.mp (support_sum hm)
  rw [coordSpecialize_monomial] at hms
  exact Finset.mem_image.mpr ⟨s, hs, (Finset.mem_singleton.mp (support_monomial_subset hms)).symm⟩

/-- Specialization in a single variable never increases `totalDegree`. -/
theorem totalDegree_coordSpecialize_le [DecidableEq ι] (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ) :
    (coordSpecialize i w f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (support_coordSpecialize_subset i w f hm)
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum, Finsupp.sum, Finsupp.support_erase]
  exact (Finset.sum_congr rfl fun _ hj ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hj)).trans_le
    (Finset.sum_le_sum_of_subset (Finset.erase_subset i s.support))

/-- Explicit coefficient formula for `coordSpecialize i w f`. -/
theorem coeff_coordSpecialize [DecidableEq ι] (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ)
    (m : ι →₀ ℕ) :
    (coordSpecialize i w f).coeff m =
      ∑ s ∈ f.support, if s.erase i = m then f.coeff s * w ^ (s i) else 0 := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [coordSpecialize_monomial, coeff_monomial]; exact if_congr eq_comm rfl rfl

/-- Each coefficient of `coordSpecialize i w f` depends continuously on `w : ℂ`. -/
theorem continuous_coeff_coordSpecialize [DecidableEq ι] (i : ι) (f : MvPolynomial ι ℂ)
    (m : ι →₀ ℕ) : Continuous (fun w : ℂ ↦ (coordSpecialize i w f).coeff m) := by
  simp_rw [coeff_coordSpecialize]
  refine continuous_finsetSum f.support fun s _ ↦ ?_
  by_cases h : s.erase i = m
  · simp only [h, ↓reduceIte]; exact continuous_const.mul (continuous_pow (s i))
  · simp only [h, ↓reduceIte]; exact continuous_const

/-- `coordSpecialize` commutes with injective variable renamings. -/
theorem coordSpecialize_rename [DecidableEq ι] [DecidableEq κ] {φ : ι → κ}
    (hφ : Function.Injective φ) (i : ι) (w : ℂ) (f : MvPolynomial ι ℂ) :
    coordSpecialize (φ i) w (rename φ f) = rename φ (coordSpecialize i w f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ j hp =>
    by_cases hji : j = i
    · subst hji; simp [hp]
    · simp [hp, coordSpecialize_X_of_ne hji, coordSpecialize_X_of_ne (hφ.ne hji)]

private theorem coordSpecialize_eq_zero_or_isHalfPlaneStable_finite [DecidableEq ι] [Finite ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) {w : ℂ} (hw : 0 ≤ w.im) :
    coordSpecialize i w f = 0 ∨ (coordSpecialize i w f).IsHalfPlaneStable := by
  let seq : ℕ → ℂ := fun k ↦ w + Complex.I / ((k : ℂ) + 1)
  have hseq : Tendsto seq atTop (𝓝 w) := by
    simpa [seq] using tendsto_const_nhds.add tendsto_I_div_nat_add_one
  exact eq_zero_or_isHalfPlaneStable_of_support_subset (S := f.support.image (fun s ↦ s.erase i))
    (p := fun k ↦ coordSpecialize i (seq k) f) (q := coordSpecialize i w f)
    (Eventually.of_forall fun k ↦ support_coordSpecialize_subset i (seq k) f)
    (support_coordSpecialize_subset i w f)
    (fun m _ ↦ ((continuous_coeff_coordSpecialize i f m).tendsto w).comp hseq)
    (Eventually.of_forall fun k ↦ hf.coordSpecialize i (im_add_I_div_pos hw k)).frequently

/-- **Closed upper-half-plane specialization preserves stability (up to vanishing).**
For arbitrary `ι`, if `f` is half-plane stable and `0 ≤ w.im`, then `coordSpecialize i w f` is
either `0` or half-plane stable. -/
theorem IsHalfPlaneStable.coordSpecialize_eq_zero_or_isHalfPlaneStable [DecidableEq ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) {w : ℂ} (hw : 0 ≤ w.im) :
    MvPolynomial.coordSpecialize i w f = 0 ∨
      (MvPolynomial.coordSpecialize i w f).IsHalfPlaneStable := by
  let s : Finset ι := insert i f.vars
  have hs : (f.vars : Set ι) ⊆ Set.range ((↑) : s → ι) := by
    rw [Subtype.range_coe]; exact Finset.coe_subset.mpr (Finset.subset_insert i f.vars)
  obtain ⟨g, hgf⟩ := exists_rename_eq_of_vars_subset_range f ((↑) : s → ι) Subtype.val_injective hs
  rw [← hgf] at hf ⊢
  have hg := (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective g).mp hf
  let i' : s := ⟨i, Finset.mem_insert_self i f.vars⟩
  rw [show i = (i' : ι) from rfl, coordSpecialize_rename Subtype.val_injective]
  exact (coordSpecialize_eq_zero_or_isHalfPlaneStable_finite hg i' hw).imp
    (fun h0 ↦ by simp [h0]) (fun hst ↦ hst.rename Subtype.val)

/-- Real-boundary specialization preserves half-plane stability (up to vanishing). -/
theorem IsHalfPlaneStable.coordSpecialize_real_eq_zero_or_isHalfPlaneStable [DecidableEq ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) (r : ℝ) :
    MvPolynomial.coordSpecialize i (r : ℂ) f = 0 ∨
      (MvPolynomial.coordSpecialize i (r : ℂ) f).IsHalfPlaneStable :=
  hf.coordSpecialize_eq_zero_or_isHalfPlaneStable i (by simp)

/-- Simultaneous specialization fixing every variable `i ∈ S` to `w i : ℂ`, as a `ℂ`-algebra
endomorphism of `MvPolynomial ι ℂ`. -/
noncomputable def subsetSpecialize [DecidableEq ι] (S : Finset ι) (w : ι → ℂ) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  aeval (fun i ↦ if i ∈ S then C (w i) else X i)

theorem subsetSpecialize_def [DecidableEq ι] (S : Finset ι) (w : ι → ℂ) (f : MvPolynomial ι ℂ) :
    subsetSpecialize S w f = aeval (fun i ↦ if i ∈ S then C (w i) else X i) f := by rfl

@[simp, grind =] theorem subsetSpecialize_X [DecidableEq ι] (S : Finset ι) (w : ι → ℂ) (i : ι) :
    subsetSpecialize S w (X i) = if i ∈ S then C (w i) else X i := by simp [subsetSpecialize_def]

@[simp, grind =] theorem subsetSpecialize_empty [DecidableEq ι] (w : ι → ℂ)
    (f : MvPolynomial ι ℂ) : subsetSpecialize ∅ w f = f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp]

/-- Inserting a variable into `subsetSpecialize` composes with `coordSpecialize`. -/
theorem subsetSpecialize_insert [DecidableEq ι] (i : ι) (S : Finset ι) (w : ι → ℂ)
    (f : MvPolynomial ι ℂ) :
    subsetSpecialize (insert i S) w f = coordSpecialize i (w i) (subsetSpecialize S w f) := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ j hp =>
    simp only [map_mul, hp, subsetSpecialize_X, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji; by_cases hjS : j ∈ S <;> simp [hjS]
    · by_cases hjS : j ∈ S <;> simp [hji, hjS, coordSpecialize_X_of_ne hji]

@[simp, grind =] theorem eval_subsetSpecialize [DecidableEq ι] (S : Finset ι) (w : ι → ℂ)
    (f : MvPolynomial ι ℂ) (z : ι → ℂ) :
    eval z (subsetSpecialize S w f) = eval (fun i ↦ if i ∈ S then w i else z i) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    simp only [map_mul, hp, subsetSpecialize_X, eval_X]; by_cases hi : i ∈ S <;> simp [hi]

/-- Iterated closed upper-half-plane specialization over a finite subset `S` preserves stability. -/
theorem IsHalfPlaneStable.subsetSpecialize_eq_zero_or_isHalfPlaneStable [DecidableEq ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (S : Finset ι) {w : ι → ℂ}
    (hw : ∀ i ∈ S, 0 ≤ (w i).im) :
    subsetSpecialize S w f = 0 ∨ (subsetSpecialize S w f).IsHalfPlaneStable := by
  induction S using Finset.induction_on with
  | empty => exact Or.inr (by simpa using hf)
  | insert i S _ ih =>
    rw [subsetSpecialize_insert]
    exact (ih fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)).elim
      (fun h0 ↦ Or.inl (by simp [h0]))
      (fun hst ↦ hst.coordSpecialize_eq_zero_or_isHalfPlaneStable i
        (hw i (Finset.mem_insert_self i S)))

/-- Iterated real-boundary specialization over a finite subset `S` preserves stability. -/
theorem IsHalfPlaneStable.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable [DecidableEq ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (S : Finset ι) (r : ι → ℝ) :
    subsetSpecialize S (fun i ↦ (r i : ℂ)) f = 0 ∨
      (subsetSpecialize S (fun i ↦ (r i : ℂ)) f).IsHalfPlaneStable :=
  hf.subsetSpecialize_eq_zero_or_isHalfPlaneStable S fun _ _ ↦ by simp

/-- Evaluating `optionEquivLeft ℂ ι h` at `C w` equals `aeval (Option.elim' (C w) X) h`. -/
theorem eval_optionEquivLeft_eq_aeval (w : ℂ) (h : MvPolynomial (Option ι) ℂ) :
    (optionEquivLeft ℂ ι h).eval (C w) = aeval (Option.elim' (C w) X) h := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp => cases o <;> simp [hp]

/-- Embedding `aeval (Option.elim' (C w) X) h` into `Option ι` yields `coordSpecialize none w h`. -/
theorem rename_some_aeval_optionElim [DecidableEq ι] (w : ℂ) (h : MvPolynomial (Option ι) ℂ) :
    rename some (aeval (Option.elim' (C w) X) h) = coordSpecialize none w h := by
  induction h using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ o hp =>
    cases o with
    | none => simp [hp] | some i => simp [hp, coordSpecialize_X_of_ne (Option.some_ne_none i)]

/-- Specializing `none : Option ι` to `w : ℂ` (`0 ≤ w.im`) via `aeval (Option.elim' (C w) X)`
preserves half-plane stability (up to vanishing). -/
theorem IsHalfPlaneStable.aeval_optionElim_eq_zero_or_isHalfPlaneStable
    {h : MvPolynomial (Option ι) ℂ} (hh : h.IsHalfPlaneStable) {w : ℂ} (hw : 0 ≤ w.im) :
    aeval (Option.elim' (C w) X) h = 0 ∨ (aeval (Option.elim' (C w) X) h).IsHalfPlaneStable := by
  classical
  rcases hh.coordSpecialize_eq_zero_or_isHalfPlaneStable none hw with h0 | hst
  · rw [← rename_some_aeval_optionElim] at h0
    exact Or.inl (rename_injective some (Option.some_injective ι) (by simpa using h0))
  · rw [← rename_some_aeval_optionElim, isHalfPlaneStable_rename_some_iff] at hst; exact Or.inr hst

/-- Specializing `none : Option ι` via `optionEquivLeft` at `C w` (`0 ≤ w.im`) preserves stability.
-/
theorem IsHalfPlaneStable.eval_optionEquivLeft_eq_zero_or_isHalfPlaneStable
    {h : MvPolynomial (Option ι) ℂ} (hh : h.IsHalfPlaneStable) {w : ℂ} (hw : 0 ≤ w.im) :
    (optionEquivLeft ℂ ι h).eval (C w) = 0 ∨
      ((optionEquivLeft ℂ ι h).eval (C w)).IsHalfPlaneStable := by
  rw [eval_optionEquivLeft_eq_aeval]; exact hh.aeval_optionElim_eq_zero_or_isHalfPlaneStable hw

/-- Setting `none : Option ι` to `0` preserves half-plane stability (up to vanishing). -/
theorem IsHalfPlaneStable.eval_option_zero_eq_zero_or_isHalfPlaneStable
    {h : MvPolynomial (Option ι) ℂ} (hh : h.IsHalfPlaneStable) :
    (optionEquivLeft ℂ ι h).eval 0 = 0 ∨ ((optionEquivLeft ℂ ι h).eval 0).IsHalfPlaneStable := by
  simpa using hh.eval_optionEquivLeft_eq_zero_or_isHalfPlaneStable (w := 0) (by simp)

end Specialization

/-! ### Partial Differentiation and Multi-Index Derivatives -/

section Differentiation

private lemma tendsto_inv_nat_add_one_mul_I :
    Tendsto (fun k : ℕ ↦ (((k : ℂ) + 1) * Complex.I)⁻¹) atTop (𝓝 (0 : ℂ)) := by
  have h := tendsto_I_div_nat_add_one.neg; rw [neg_zero] at h
  refine h.congr fun k ↦ ?_
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk, Complex.I_ne_zero]; simp

private theorem pderiv_eq_zero_or_isHalfPlaneStable_finite {ι : Type*} [Finite ι]
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) :
    pderiv i f = 0 ∨ (pderiv i f).IsHalfPlaneStable := by
  let c : ℕ → ℂ := fun k ↦ ((k : ℂ) + 1) * Complex.I
  let p : ℕ → MvPolynomial ι ℂ := fun k ↦ C (c k)⁻¹ * f + pderiv i f
  have hc_ne : ∀ k : ℕ, c k ≠ 0 := fun k ↦
    mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) Complex.I_ne_zero
  have hc_im : ∀ k : ℕ, 0 ≤ (c k).im := fun k ↦ by
    rw [show c k = (((k : ℝ) + 1 : ℝ) : ℂ) * Complex.I by dsimp [c]; push_cast; rfl,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    positivity
  have hdeg : ∀ k : ℕ, (p k).totalDegree ≤ f.totalDegree := fun k ↦
    (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_pderiv_le i f).trans (Nat.sub_le _ _)))
  have hcoeff : ∀ m, Tendsto (fun k ↦ (p k).coeff m) atTop (𝓝 ((pderiv i f).coeff m)) := fun m ↦ by
    simp_rw [show ∀ k, (p k).coeff m = (c k)⁻¹ * f.coeff m + (pderiv i f).coeff m from
      fun k ↦ by simp [p, coeff_C_mul]]
    have h0 := tendsto_inv_nat_add_one_mul_I.mul_const (f.coeff m); rw [zero_mul] at h0
    simpa only [zero_add] using h0.add tendsto_const_nhds
  have hstab : ∀ k : ℕ, (p k).IsHalfPlaneStable := fun k ↦ by
    rw [show p k = C (c k)⁻¹ * (f + C (c k) * pderiv i f) by
      rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hc_ne k), C_1, one_mul],
      isHalfPlaneStable_mul_iff, isHalfPlaneStable_C_iff]
    exact ⟨inv_ne_zero (hc_ne k), hf.add_C_mul_pderiv i (hc_im k)⟩
  exact eq_zero_or_isHalfPlaneStable_of_totalDegree_le (d := f.totalDegree)
    (Eventually.of_forall hdeg) hcoeff (Eventually.of_forall hstab).frequently

/-- **Partial differentiation preserves half-plane stability (up to vanishing).** -/
theorem IsHalfPlaneStable.pderiv_eq_zero_or_isHalfPlaneStable {ι : Type*}
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) :
    pderiv i f = 0 ∨ (pderiv i f).IsHalfPlaneStable := by
  classical
  by_cases hi : i ∈ f.vars
  · obtain ⟨g, hgf⟩ := exists_rename_eq_of_vars_subset_range f ((↑) : f.vars → ι)
      Subtype.val_injective (by simp)
    rw [← hgf] at hf ⊢
    have hg := (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective g).mp hf
    let i' : f.vars := ⟨i, hi⟩
    rw [show i = (i' : ι) from rfl, pderiv_rename Subtype.val_injective]
    exact (pderiv_eq_zero_or_isHalfPlaneStable_finite hg i').imp
      (fun h0 ↦ by simp [h0]) (fun hst ↦ hst.rename Subtype.val)
  · exact Or.inl (pderiv_eq_zero_of_notMem_vars hi)

/-- Iterated partial differentiation in a single variable preserves half-plane stability. -/
theorem IsHalfPlaneStable.iterate_pderiv_eq_zero_or_isHalfPlaneStable {ι : Type*}
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (i : ι) (k : ℕ) :
    (pderiv i)^[k] f = 0 ∨ ((pderiv i)^[k] f).IsHalfPlaneStable := by
  induction k with
  | zero => exact Or.inr hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.elim (fun h0 ↦ Or.inl (by simp [h0]))
      (fun hst ↦ hst.pderiv_eq_zero_or_isHalfPlaneStable i)

/-- The multi-index partial derivative `∂^α` of a multivariate polynomial over any commutative
semiring, defined as `(∏ i, (α i)!) • hasseDeriv α` (iterating `pderiv i` `α i` times). -/
noncomputable def multiPDeriv {ι R : Type*} [CommSemiring R] (α : ι →₀ ℕ) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (α.prod fun _ k ↦ k.factorial) • hasseDeriv α

section MultiPDerivAPI

variable {ι κ R : Type*} [CommSemiring R]

theorem multiPDeriv_def (α : ι →₀ ℕ) :
    (multiPDeriv α : MvPolynomial ι R →ₗ[R] MvPolynomial ι R) =
      (α.prod fun _ k ↦ k.factorial) • hasseDeriv α := by rfl

theorem multiPDeriv_apply (α : ι →₀ ℕ) (f : MvPolynomial ι R) :
    multiPDeriv α f = (α.prod fun _ k ↦ k.factorial) • hasseDeriv α f := by rfl

@[simp, grind =] theorem multiPDeriv_zero (f : MvPolynomial ι R) :
    multiPDeriv (0 : ι →₀ ℕ) f = f := by simp [multiPDeriv_apply]

@[simp, grind =] theorem multiPDeriv_single (i : ι) (k : ℕ) (f : MvPolynomial ι R) :
    multiPDeriv (Finsupp.single i k) f = (pderiv i)^[k] f := by
  rw [multiPDeriv_apply, Finsupp.prod_single_index (by simp), factorial_smul_hasseDeriv_single]

/-- First-order specialization: `multiPDeriv (Finsupp.single i 1) f = pderiv i f`. -/
theorem multiPDeriv_single_one (i : ι) (f : MvPolynomial ι R) :
    multiPDeriv (Finsupp.single i 1) f = pderiv i f := by simp

/-- Composition of multi-index partial derivatives adds their multi-indices. -/
theorem multiPDeriv_comp (α β : ι →₀ ℕ) :
    (multiPDeriv α : MvPolynomial ι R →ₗ[R] _).comp (multiPDeriv β) = multiPDeriv (α + β) := by
  classical
  simp only [multiPDeriv_def, LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, hasseDeriv_comp]
  congr 1
  have hα : α.support ⊆ α.support ∪ β.support := Finset.subset_union_left
  have hβ : β.support ⊆ α.support ∪ β.support := Finset.subset_union_right
  have hαβ : (α + β).support ⊆ α.support ∪ β.support := Finsupp.support_add
  rw [Finsupp.prod_of_support_subset α hα (fun _ k ↦ k.factorial) (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset β hβ (fun _ k ↦ k.factorial) (fun _ _ ↦ Nat.factorial_zero),
    Finsupp.prod_of_support_subset α hα (fun j k ↦ (k + β j).choose k)
      (fun _ _ ↦ Nat.choose_zero_right _),
    Finsupp.prod_of_support_subset (α + β) hαβ (fun _ k ↦ k.factorial)
      (fun _ _ ↦ Nat.factorial_zero),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [add_apply, Nat.choose_symm_add,
    ← Nat.add_choose_mul_factorial_mul_factorial (α j) (β j)]
  ring

/-- Multi-index partial differentiation splits sums into nested applications. -/
theorem multiPDeriv_add (α β : ι →₀ ℕ) (f : MvPolynomial ι R) :
    multiPDeriv (α + β) f = multiPDeriv α (multiPDeriv β f) :=
  (LinearMap.congr_fun (multiPDeriv_comp α β) f).symm

/-- Multi-index partial derivatives commute pairwise. -/
theorem multiPDeriv_comm (α β : ι →₀ ℕ) (f : MvPolynomial ι R) :
    multiPDeriv α (multiPDeriv β f) = multiPDeriv β (multiPDeriv α f) := by
  rw [← multiPDeriv_add, add_comm, multiPDeriv_add]

/-- Action of `multiPDeriv α` on a single monomial `monomial m a`. -/
theorem multiPDeriv_monomial (α m : ι →₀ ℕ) (a : R) :
    multiPDeriv α (monomial m a) =
      monomial (m - α) ((α.prod fun i k ↦ (m i).descFactorial k) • a) := by
  rw [multiPDeriv_apply, hasseDeriv_monomial, smul_monomial]
  congr 1; rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]; congr 2
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (Nat.descFactorial_eq_factorial_mul_choose (m i) (α i)).symm

/-- Explicit descending-factorial coefficient formula for `multiPDeriv`. -/
theorem coeff_multiPDeriv (α : ι →₀ ℕ) (f : MvPolynomial ι R) (m : ι →₀ ℕ) :
    (multiPDeriv α f).coeff m =
      (∏ i ∈ α.support, (m i + α i).descFactorial (α i)) • f.coeff (m + α) := by
  rw [multiPDeriv_apply, AddMonoidAlgebra.coeff_smul_apply, hasseDeriv_coeff, nsmul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  congr 2; rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦
    (Nat.descFactorial_eq_factorial_mul_choose (m i + α i) (α i)).symm

/-- `multiPDeriv` commutes with injective variable renamings. -/
theorem multiPDeriv_rename {φ : ι → κ} (hφ : Function.Injective φ) (α : ι →₀ ℕ)
    (f : MvPolynomial ι R) :
    multiPDeriv (α.mapDomain φ) (rename φ f) = rename φ (multiPDeriv α f) := by
  have hprod : (α.mapDomain φ).prod (fun _ k ↦ k.factorial) = α.prod (fun _ k ↦ k.factorial) :=
    Finsupp.prod_mapDomain_index_inj hφ
  rw [multiPDeriv_apply, multiPDeriv_apply, map_nsmul, hprod, hasseDeriv_rename hφ]

end MultiPDerivAPI

/-- **Multi-index partial differentiation preserves half-plane stability (up to vanishing).** -/
theorem IsHalfPlaneStable.multiPDeriv_eq_zero_or_isHalfPlaneStable {ι : Type*}
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (α : ι →₀ ℕ) :
    multiPDeriv α f = 0 ∨ (multiPDeriv α f).IsHalfPlaneStable := by
  induction α using Finsupp.induction with
  | zero => exact Or.inr (by simpa using hf)
  | single_add i k β _ _ ih =>
    rw [multiPDeriv_add, multiPDeriv_single]
    exact ih.elim (fun h0 ↦ Or.inl (by rw [h0]; exact Function.iterate_fixed (map_zero _) k))
      (fun hst ↦ hst.iterate_pderiv_eq_zero_or_isHalfPlaneStable i k)

/-- Over `ℂ`, every Hasse derivative preserves half-plane stability (up to vanishing). -/
theorem IsHalfPlaneStable.hasseDeriv_eq_zero_or_isHalfPlaneStable {ι : Type*}
    {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable) (α : ι →₀ ℕ) :
    hasseDeriv α f = 0 ∨ (hasseDeriv α f).IsHalfPlaneStable := by
  have hfac_ne : (α.prod fun _ k ↦ k.factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (α i)
  have hsmul : multiPDeriv α f = C ((α.prod fun _ k ↦ k.factorial : ℕ) : ℂ) * hasseDeriv α f := by
    rw [multiPDeriv_apply, nsmul_eq_mul, map_natCast]
  rcases hf.multiPDeriv_eq_zero_or_isHalfPlaneStable α with h0 | hst
  · rw [hsmul] at h0
    exact Or.inl ((mul_eq_zero.mp h0).resolve_left (mt C_eq_zero.mp (Nat.cast_ne_zero.mpr hfac_ne)))
  · rw [hsmul, isHalfPlaneStable_mul_iff] at hst; exact Or.inr hst.2

end Differentiation

/-! ### Classical and Directional Lieb--Sokal Lemma -/

section LiebSokal

variable {ι : Type*} {f g : MvPolynomial ι ℂ}

private lemma pderiv_none_rename_some (p : MvPolynomial ι ℂ) :
    pderiv (none : Option ι) (rename some p) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename some p hmem)
  exact Option.some_ne_none i hi

private lemma pderiv_none_add_X_none_mul (g f : MvPolynomial ι ℂ) :
    pderiv (none : Option ι) (rename some g + X none * rename some f) = rename some f := by
  rw [map_add, pderiv_none_rename_some, zero_add, pderiv_mul, pderiv_X_self, one_mul,
    pderiv_none_rename_some, mul_zero, add_zero]

/-- If `rename some g + X none * rename some f` is half-plane stable, then `f` is `0` or stable. -/
theorem IsHalfPlaneStable.coeff_X_none_eq_zero_or_isHalfPlaneStable
    (h : (MvPolynomial.rename some g +
      X none * MvPolynomial.rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable) :
    f = 0 ∨ f.IsHalfPlaneStable := by
  have hp := h.pderiv_eq_zero_or_isHalfPlaneStable none
  rw [pderiv_none_add_X_none_mul] at hp
  exact hp.imp
    (fun h0 ↦ MvPolynomial.rename_injective some (Option.some_injective ι) (by simpa using h0))
    (isHalfPlaneStable_rename_some_iff f).mp

/-- If `rename some g + X none * rename some f` is half-plane stable, then `g` is `0` or stable. -/
theorem IsHalfPlaneStable.const_of_add_X_none_mul_eq_zero_or_isHalfPlaneStable
    (h : (MvPolynomial.rename some g +
      X none * MvPolynomial.rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable) :
    g = 0 ∨ g.IsHalfPlaneStable := by
  have hev := h.aeval_optionElim_eq_zero_or_isHalfPlaneStable (w := 0) (by simp)
  have hsimpl : aeval (Option.elim' (C (0 : ℂ)) X)
      (MvPolynomial.rename some g + X none * MvPolynomial.rename some f) = g := by
    rw [map_add, map_mul, aeval_X, Option.elim'_none, aeval_rename,
      show Option.elim' (C (0 : ℂ)) X ∘ some = X from funext fun _ ↦ rfl, aeval_X_left_apply,
      C_0, zero_mul, add_zero]
  rwa [hsimpl] at hev

/-- **Imaginary-part characterization of degree-1 lifts (`g(z) + y f(z)`).** -/
theorem isHalfPlaneStable_add_X_none_mul_iff (hf : f.IsHalfPlaneStable) :
    (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable ↔
      ∀ z : ι → ℂ, (∀ i, 0 < (z i).im) → 0 ≤ (eval z g / eval z f).im := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ isHalfPlaneStable_iff_forall.mpr fun w hw hzero ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    set y : ℂ := -(eval z g / eval z f)
    have hw : ∀ o : Option ι, 0 < (Option.elim' y z o).im := fun o ↦ by
      cases o with | none => rw [Option.elim'_none, Complex.neg_im]; linarith | some i => exact hz i
    have hne := h.eval_ne_zero hw
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename,
      show Option.elim' y z ∘ some = z from funext fun _ ↦ rfl, Option.elim'_none] at hne
    have hfz := hf.eval_ne_zero hz
    exact hne (by dsimp [y]; field_simp [hfz]; ring)
  · rw [map_add, map_mul, eval_X, eval_rename, eval_rename] at hzero
    set z : ι → ℂ := w ∘ some
    have hz : ∀ i, 0 < (z i).im := fun i ↦ hw (some i)
    have hdiv : eval z g / eval z f + w none = 0 := by
      field_simp [hf.eval_ne_zero hz]; linear_combination hzero
    have him := congrArg Complex.im hdiv; rw [Complex.add_im, Complex.zero_im] at him
    linarith [h z hz, hw none]

/-- Nonnegative linear combinations of logarithmic partial derivatives of a half-plane stable
polynomial have nonpositive imaginary part on `upperHalfPolydomain ι`. -/
theorem IsHalfPlaneStable.im_eval_sum_pderiv_div_eval_nonpos (hf : f.IsHalfPlaneStable)
    (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) {z : ι → ℂ} (hz : ∀ i, 0 < (z i).im) :
    (eval z (∑ i ∈ s, C (v i : ℂ) * pderiv i f) / eval z f).im ≤ 0 := by
  have heq : eval z (∑ i ∈ s, C (v i : ℂ) * pderiv i f) / eval z f =
      ∑ i ∈ s, (v i : ℂ) * (eval z (pderiv i f) / eval z f) := by
    rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv, mul_assoc]
  rw [heq, Complex.im_sum]
  refine Finset.sum_nonpos fun i hi ↦ ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (hv i hi) (hf.im_eval_pderiv_div_eval_nonpos i hz)

/-- **Lifted directional Lieb--Sokal lemma.** -/
theorem lieb_sokal_lift_sum
    (h : (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable)
    (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) :
    (rename some (g - ∑ i ∈ s, C (v i : ℂ) * pderiv i f) +
      X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable := by
  rcases h.coeff_X_none_eq_zero_or_isHalfPlaneStable with rfl | hf
  · simpa using h
  · rw [isHalfPlaneStable_add_X_none_mul_iff hf] at h ⊢
    intro z hz; rw [map_sub, sub_div, Complex.sub_im]
    linarith [h z hz, hf.im_eval_sum_pderiv_div_eval_nonpos s hv hz]

/-- **Directional Lieb--Sokal lemma.** If `rename some g + X none * rename some f` is half-plane
stable (with arbitrary partial degrees), then `g - ∑ i ∈ s, C (v i : ℂ) * pderiv i f` is `0` or
half-plane stable whenever `∀ i ∈ s, 0 ≤ v i`. -/
theorem lieb_sokal_sum
    (h : (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable)
    (s : Finset ι) {v : ι → ℝ} (hv : ∀ i ∈ s, 0 ≤ v i) :
    g - ∑ i ∈ s, C (v i : ℂ) * pderiv i f = 0 ∨
      (g - ∑ i ∈ s, C (v i : ℂ) * pderiv i f).IsHalfPlaneStable :=
  (lieb_sokal_lift_sum h s hv).const_of_add_X_none_mul_eq_zero_or_isHalfPlaneStable

/-- **Lifted scaled Lieb--Sokal lemma.** -/
theorem lieb_sokal_lift
    (h : (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable)
    (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    (rename some (g - C (c : ℂ) * pderiv i f) +
      X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable := by
  simpa using lieb_sokal_lift_sum h {i} (v := fun _ ↦ c) fun _ _ ↦ hc

/-- **Scaled Lieb--Sokal lemma.** -/
theorem lieb_sokal_C_mul
    (h : (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable)
    (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    g - C (c : ℂ) * pderiv i f = 0 ∨ (g - C (c : ℂ) * pderiv i f).IsHalfPlaneStable := by
  simpa using lieb_sokal_sum h {i} (v := fun _ ↦ c) fun _ _ ↦ hc

/-- **Classical Lieb--Sokal lemma.**
If `rename some g + X none * rename some f` is half-plane stable (with no degree restriction on
`f`), then `g - pderiv i f` is either `0` or half-plane stable. -/
theorem lieb_sokal
    (h : (rename some g + X none * rename some f : MvPolynomial (Option ι) ℂ).IsHalfPlaneStable)
    (i : ι) : g - pderiv i f = 0 ∨ (g - pderiv i f).IsHalfPlaneStable := by
  simpa using lieb_sokal_C_mul h i (c := 1) zero_le_one

end LiebSokal

/-! ### Initial Form Preservation -/

section InitialForm

variable {ι κ : Type*}

/-- Action of purely multiplicative coordinate scaling `coordAffine a 0` on a monomial. -/
theorem coordAffine_zero_monomial (a : ι → ℝ) (m : ι →₀ ℕ) (c : ℂ) :
    coordAffine a 0 (monomial m c) = monomial m (c * (m.prod fun i e ↦ (a i : ℂ) ^ e)) := by
  rw [coordAffine_def, aeval_monomial, algebraMap_eq, monomial_eq, map_mul, mul_assoc]; congr 1
  simp only [Pi.zero_apply, map_zero, add_zero, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    ← map_pow, ← map_prod]

/-- Coefficient formula for purely multiplicative coordinate scaling `coordAffine a 0`. -/
theorem coeff_coordAffine_zero (a : ι → ℝ) (f : MvPolynomial ι ℂ) (m : ι →₀ ℕ) :
    (coordAffine a 0 f).coeff m = f.coeff m * (m.prod fun i e ↦ (a i : ℂ) ^ e) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [coordAffine_zero_monomial, coeff_monomial, coeff_monomial]
    by_cases hms : m = s
    · subst hms; simp
    · simp [hms]
  | add _ _ hp hq => simp [hp, hq, add_mul]

/-- Purely multiplicative coordinate scaling does not enlarge the monomial support. -/
theorem support_coordAffine_zero_subset (a : ι → ℝ) (f : MvPolynomial ι ℂ) :
    (coordAffine a 0 f).support ⊆ f.support := fun _ hm ↦
  mem_support_iff.mpr (left_ne_zero_of_mul (by rwa [mem_support_iff, coeff_coordAffine_zero] at hm))

private lemma rpow_weight_eq_prod {t : ℝ} (ht : 0 < t) (w : ι → ℝ) (m : ι →₀ ℕ) :
    m.prod (fun i e ↦ ((t ^ w i : ℝ) : ℂ) ^ e) = ((t ^ Finsupp.weight w m : ℝ) : ℂ) := by
  have hreal : m.prod (fun i e ↦ (t ^ w i) ^ e) = t ^ Finsupp.weight w m := by
    rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Real.rpow_sum_of_pos ht]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, nsmul_eq_mul, mul_comm]
  rw [← hreal, Finsupp.prod, Finsupp.prod, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ (Complex.ofReal_pow _ _).symm

private lemma weight_mapDomain (w : κ → ℝ) (φ : ι → κ) (m : ι →₀ ℕ) :
    Finsupp.weight w (m.mapDomain φ) = Finsupp.weight (w ∘ φ) m :=
  Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Injective variable renaming pulls back `realWeightedDeg` along `w ∘ φ`. -/
theorem realWeightedDeg_rename_of_injective {R : Type*} [CommSemiring R] {φ : ι → κ}
    (hφ : Function.Injective φ) (w : κ → ℝ) (g : MvPolynomial ι R) :
    realWeightedDeg w (rename φ g) = realWeightedDeg (w ∘ φ) g := by
  classical
  by_cases hg : g = 0; · simp [hg]
  have hrg : rename φ g ≠ 0 := mt (fun h ↦ rename_injective φ hφ (by simpa using h)) hg
  refine le_antisymm ?_ ?_
  · rw [realWeightedDeg_le_iff w hrg]; intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (by rwa [support_rename_of_injective hφ] at hd)
    rw [weight_mapDomain]; exact le_realWeightedDeg (w ∘ φ) hm
  · rw [realWeightedDeg_le_iff (w ∘ φ) hg]; intro m hm
    have hmem : m.mapDomain φ ∈ (rename φ g).support := by
      rw [support_rename_of_injective hφ]; exact Finset.mem_image_of_mem _ hm
    rw [← weight_mapDomain w φ m]; exact le_realWeightedDeg w hmem

/-- Injective variable renaming commutes with `realWeightInitialForm` up to pulling back `w`. -/
theorem realWeightInitialForm_rename_of_injective {R : Type*} [CommSemiring R] {φ : ι → κ}
    (hφ : Function.Injective φ) (w : κ → ℝ) (g : MvPolynomial ι R) :
    realWeightInitialForm w (rename φ g) = rename φ (realWeightInitialForm (w ∘ φ) g) := by
  classical
  ext d; rw [coeff_realWeightInitialForm, realWeightedDeg_rename_of_injective hφ]
  by_cases hd : ∃ m : ι →₀ ℕ, m.mapDomain φ = d
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_rename_mapDomain _ hφ, coeff_rename_mapDomain _ hφ, coeff_realWeightInitialForm,
      weight_mapDomain]
  · simp [coeff_rename_eq_zero _ _ _ fun m hm ↦ (hd ⟨m, hm⟩).elim]

private theorem realWeightInitialForm_finite [Finite ι] {f : MvPolynomial ι ℂ}
    (hf : f.IsHalfPlaneStable) (w : ι → ℝ) :
    (realWeightInitialForm w f).IsHalfPlaneStable := by
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
  have hr_pos : ∀ n : ℕ, 0 < r n := fun _ ↦ by positivity
  have hr_top : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let p : ℕ → MvPolynomial ι ℂ := fun n ↦
    C ((r n ^ (-realWeightedDeg w f) : ℝ) : ℂ) * coordAffine (fun i ↦ r n ^ w i) 0 f
  have hp_coeff : ∀ n m, (p n).coeff m =
      ((r n ^ (Finsupp.weight w m - realWeightedDeg w f) : ℝ) : ℂ) * f.coeff m := fun n m ↦ by
    rw [show (p n).coeff m = ((r n ^ (-realWeightedDeg w f) : ℝ) : ℂ) *
        (coordAffine (fun i ↦ r n ^ w i) 0 f).coeff m from coeff_C_mul _ _ _,
      coeff_coordAffine_zero, rpow_weight_eq_prod (hr_pos n) w m, mul_left_comm,
      ← Complex.ofReal_mul, ← Real.rpow_add (hr_pos n), neg_add_eq_sub, mul_comm]
  have hp_stab : ∀ n : ℕ, (p n).IsHalfPlaneStable := fun n ↦ by
    rw [isHalfPlaneStable_mul_iff, isHalfPlaneStable_C_iff]
    exact ⟨Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hr_pos n) _).ne',
      hf.coordAffine (fun i ↦ Real.rpow_pos_of_pos (hr_pos n) (w i)) (fun _ ↦ by simp)⟩
  have hp_lim : ∀ m ∈ f.support,
      Tendsto (fun n ↦ (p n).coeff m) atTop (𝓝 ((realWeightInitialForm w f).coeff m)) := by
    intro m hm; rw [coeff_realWeightInitialForm]; simp_rw [hp_coeff]
    rcases eq_or_lt_of_le (le_realWeightedDeg w hm) with heq | hlt
    · simp only [heq, ↓reduceIte, sub_self, Real.rpow_zero, Complex.ofReal_one, one_mul]
      exact tendsto_const_nhds
    · rw [ite_eq_right hlt.ne]
      have hr0 : Tendsto (fun n : ℕ ↦ r n ^ (Finsupp.weight w m - realWeightedDeg w f))
          atTop (𝓝 (0 : ℝ)) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr (sub_lt_zero.mpr hlt))).comp hr_top |>.congr
          fun _ ↦ by rw [Function.comp_apply, neg_neg]
      have hC0 : Tendsto (fun n : ℕ ↦ ((r n ^ (Finsupp.weight w m - realWeightedDeg w f) : ℝ) : ℂ))
          atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hr0 |>.congr' (Eventually.of_forall fun _ ↦ rfl)
      simpa only [zero_mul] using hC0.mul_const (f.coeff m)
  rcases eq_zero_or_isHalfPlaneStable_of_support_subset (S := f.support)
    (Eventually.of_forall fun n _ hm ↦ mem_support_iff.mpr (right_ne_zero_of_mul
      (by rwa [mem_support_iff, hp_coeff] at hm)))
    (support_realWeightInitialForm_subset w f) hp_lim
    (Eventually.of_forall hp_stab).frequently with h0 | hst
  · exact absurd ((realWeightInitialForm_eq_zero_iff w f).mp h0) hf.ne_zero
  · exact hst

/-- **Initial forms preserve half-plane stability.**
For arbitrary `ι` and arbitrary real weight vector `w : ι → ℝ` (including `w = 0` and negative
weights), `realWeightInitialForm w f` is half-plane stable whenever `f` is. -/
theorem IsHalfPlaneStable.realWeightInitialForm {f : MvPolynomial ι ℂ} (hf : f.IsHalfPlaneStable)
    (w : ι → ℝ) : (MvPolynomial.realWeightInitialForm w f).IsHalfPlaneStable := by
  obtain ⟨g, hgf⟩ := exists_rename_eq_of_vars_subset_range f ((↑) : f.vars → ι)
    Subtype.val_injective (by simp)
  rw [← hgf] at hf ⊢
  have hg := (isHalfPlaneStable_rename_iff_of_injective Subtype.val_injective g).mp hf
  rw [realWeightInitialForm_rename_of_injective Subtype.val_injective]
  exact (realWeightInitialForm_finite hg (w ∘ Subtype.val)).rename Subtype.val

end InitialForm

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Witness via `lieb_sokal`: `X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ` is half-plane stable. -/
theorem isHalfPlaneStable_X_mul_X_sub_one_finTwo :
    (X (0 : Fin 2) * X 1 - 1 : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable := by
  let g : MvPolynomial (Fin 2) ℂ := X 0 * X 1; let f : MvPolynomial (Fin 2) ℂ := X 0
  have hlift : (rename some g + X none * rename some f :
      MvPolynomial (Option (Fin 2)) ℂ).IsHalfPlaneStable := by
    rw [show rename some g + X none * rename some f =
        X (some (0 : Fin 2)) * (X (some 1) + X none) by simp [g, f]; ring,
      isHalfPlaneStable_mul_iff]
    refine ⟨isHalfPlaneStable_X _, isHalfPlaneStable_iff_forall.mpr fun z hz h0 ↦ ?_⟩
    rw [map_add, eval_X, eval_X] at h0
    have him : 0 < (z (some 1) + z none).im := by
      rw [Complex.add_im]; exact add_pos (hz (some 1)) (hz none)
    rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
  have hls := lieb_sokal hlift 0
  rw [show g - pderiv 0 f = X 0 * X 1 - 1 by simp [g, f]] at hls
  refine hls.resolve_left fun h0 ↦ ?_
  have hev := congrArg (eval (0 : Fin 2 → ℂ)) h0; simp at hev

/-- Sharpness of `0 ≤ w.im` in `coordSpecialize_eq_zero_or_isHalfPlaneStable`. -/
theorem not_isHalfPlaneStable_coordSpecialize_lower_half_plane :
    let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1
    f.IsHalfPlaneStable ∧ (-Complex.I).im < 0 ∧
      coordSpecialize 0 (-Complex.I) f ≠ 0 ∧
      ¬ (coordSpecialize 0 (-Complex.I) f).IsHalfPlaneStable := by
  refine ⟨isHalfPlaneStable_X_mul_X_sub_one_finTwo, by simp, ?_, ?_⟩
  · intro h0; have hev := congrArg (eval (0 : Fin 2 → ℂ)) h0
    rw [eval_coordSpecialize] at hev; simp at hev
  · intro hst; have hne := hst.eval_ne_zero (z := fun _ ↦ Complex.I) (fun _ ↦ by simp)
    rw [eval_coordSpecialize] at hne; exact hne (by simp)

/-- Sharpness of the `= 0` branch in `coordSpecialize_real_eq_zero_or_isHalfPlaneStable`. -/
theorem coordSpecialize_real_eq_zero_witness :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ).IsHalfPlaneStable ∧
      coordSpecialize (0 : Fin 2) ((0 : ℝ) : ℂ) (X (0 : Fin 2)) = 0 :=
  ⟨isHalfPlaneStable_X 0, by simp⟩

/-- Higher-degree Lieb--Sokal witness (`f.degreeOf 0 = 2 > 1`): for `f = X 0 ^ 2` and
`g = -C 2 * X 0` on `Fin 1`, the lift `g + y f` is half-plane stable and
`g - pderiv 0 f = -C 4 * X 0` is half-plane stable without any `degreeOf ≤ 1` restriction. -/
theorem lieb_sokal_high_degree_witness :
    let f : MvPolynomial (Fin 1) ℂ := X 0 ^ 2
    let g : MvPolynomial (Fin 1) ℂ := -C 2 * X 0
    f.degreeOf 0 = 2 ∧
      (rename some g + X none * rename some f :
        MvPolynomial (Option (Fin 1)) ℂ).IsHalfPlaneStable ∧
      (g - pderiv 0 f).IsHalfPlaneStable := by
  let f : MvPolynomial (Fin 1) ℂ := X 0 ^ 2; let g : MvPolynomial (Fin 1) ℂ := -C 2 * X 0
  have hdeg : f.degreeOf 0 = 2 := by
    dsimp only [f]
    rw [X_pow_eq_monomial, degreeOf_eq_sup, support_monomial, ite_eq_right one_ne_zero]; simp
  have hf_stab : f.IsHalfPlaneStable := (isHalfPlaneStable_X 0).pow 2
  have hlift : (rename some g + X none * rename some f :
      MvPolynomial (Option (Fin 1)) ℂ).IsHalfPlaneStable := by
    rw [isHalfPlaneStable_add_X_none_mul_iff hf_stab]; intro z hz
    have hz0 : z 0 ≠ 0 := by rintro h; have := congrArg Complex.im h; simp at this; linarith [hz 0]
    have hratio : eval z g / eval z f = ((-2 : ℝ) : ℂ) * (z 0)⁻¹ := by
      simp only [g, f, map_mul, map_neg, map_pow, eval_C, eval_X]; push_cast; field_simp [hz0]
    rw [hratio, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.inv_im]
    have hinv_le : -(z 0).im / Complex.normSq (z 0) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hz 0).le) (Complex.normSq_nonneg _)
    linarith
  have hres : (g - pderiv 0 f).IsHalfPlaneStable := by
    refine (lieb_sokal hlift 0).resolve_left fun h0 ↦ ?_
    have hev := congrArg (eval (fun _ : Fin 1 ↦ (1 : ℂ))) h0
    have hpd : pderiv 0 f = C 2 * X 0 := by simp [f, ← map_ofNat C 2]
    rw [hpd] at hev; simp [g] at hev; norm_num at hev
  exact ⟨hdeg, hlift, hres⟩

/-- Initial-form witness on `Fin 2` for both nonnegative and negative real weight vectors. -/
theorem realWeightInitialForm_witness_finTwo :
    let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1
    let w₁ : Fin 2 → ℝ := ![1, 0]
    let w₂ : Fin 2 → ℝ := ![-1, -1]
    realWeightInitialForm w₁ f = X 0 * X 1 ∧ (realWeightInitialForm w₁ f).IsHalfPlaneStable ∧
      realWeightInitialForm w₂ f = -1 ∧ (realWeightInitialForm w₂ f).IsHalfPlaneStable := by
  let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1
  let w₁ : Fin 2 → ℝ := ![1, 0]; let w₂ : Fin 2 → ℝ := ![-1, -1]
  have hf : f.IsHalfPlaneStable := isHalfPlaneStable_X_mul_X_sub_one_finTwo
  have hmon : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  have hdeg1 : realWeightedDeg w₁ (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [hmon, realWeightedDeg_monomial w₁ _ one_ne_zero, map_add, Finsupp.weight_single,
      Finsupp.weight_single, one_smul, one_smul]; norm_num [w₁]
  have hdeg2 : realWeightedDeg w₂ (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) = -2 := by
    rw [hmon, realWeightedDeg_monomial w₂ _ one_ne_zero, map_add, Finsupp.weight_single,
      Finsupp.weight_single, one_smul, one_smul]; norm_num [w₂]
  have hin1 : realWeightInitialForm w₁ f = X 0 * X 1 := by
    rw [show f = (-1 : MvPolynomial (Fin 2) ℂ) + X 0 * X 1 by dsimp [f]; ring,
      realWeightInitialForm_add_of_lt w₁ (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))
        (by rw [realWeightedDeg_neg, realWeightedDeg_one, hdeg1]; norm_num),
      hmon, realWeightInitialForm_monomial]
  have hin2 : realWeightInitialForm w₂ f = -1 := by
    rw [show f = X 0 * X 1 + (-1 : MvPolynomial (Fin 2) ℂ) by dsimp [f]; ring,
      realWeightInitialForm_add_of_lt w₂ (by norm_num)
        (by rw [realWeightedDeg_neg, realWeightedDeg_one, hdeg2]; norm_num),
      realWeightInitialForm_neg, realWeightInitialForm_one]
  exact ⟨hin1, hf.realWeightInitialForm w₁, hin2, hf.realWeightInitialForm w₂⟩

/-- Multi-index derivative witness: `∂^(1, 1) (X 0 * X 1 - 1) = 1` is half-plane stable. -/
theorem multiPDeriv_witness_finTwo :
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1
    multiPDeriv α f = 1 ∧ (multiPDeriv α f).IsHalfPlaneStable := by
  have heq : multiPDeriv (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1)
      (X 0 * X 1 - 1 : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [multiPDeriv_add, multiPDeriv_single_one, multiPDeriv_single_one]; simp
  exact ⟨heq, by rw [heq]; exact isHalfPlaneStable_one⟩

end Witnesses

end MvPolynomial
