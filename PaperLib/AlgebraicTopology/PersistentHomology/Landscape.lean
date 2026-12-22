module

public import PaperLib.AlgebraicTopology.PersistentHomology.RankInvariant
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Multiparameter Persistence Landscapes, Spatial Regularity, and $\infty$-Landscape Stability

This module develops Vipond's multiparameter persistence landscape on `ι → ℝ` valued in `ℝ≥0∞`,
closed-form interval-module evaluations, spatial 1-Lipschitz regularity and continuity on
finite-dimensional parameter spaces, diagonal interleaving perturbation bounds, supremum and $L^p$
landscape distances, Vipond's $\infty$-landscape stability theorem under standard Lean axioms, and
an exact two-parameter sharpness witness on `Fin 2 → ℝ`.

## Main definitions

- `PaperLib.CategoryTheory.multiparameterLandscapeAdmissible`: box-radius admissibility predicate
  at `(k, x)` for the multiparameter persistence landscape of a persistence module.
- `PaperLib.CategoryTheory.multiparameterLandscape`: Vipond's multiparameter persistence landscape
  `λ_M(k, x) ∈ ℝ≥0∞`.
- `PaperLib.CategoryTheory.multiparameterLandscapeSupDist`: extended supremum multiparameter
  landscape distance over `(k, x) : ℕ × (ι → ℝ)`.
- `PaperLib.CategoryTheory.multiparameterLandscapeDist`: extended $L^p$ multiparameter landscape
  distance with respect to `Measure.count.prod volume` on `ℕ × (Fin n → ℝ)`.

## Main results

- `PaperLib.CategoryTheory.multiparameterLandscape_intervalModule_Ici_one_of_le`,
  `PaperLib.CategoryTheory.multiparameterLandscape_intervalModule_Ici_one_of_not_le`,
  `PaperLib.CategoryTheory.multiparameterLandscape_intervalModule_eq_zero_of_two_le`: closed-form
  interval-module landscape evaluations.
- `PaperLib.CategoryTheory.multiparameterLandscape_le_add_of_abs_sub_le`,
  `PaperLib.CategoryTheory.lipschitzWith_toReal_multiparameterLandscape`,
  `PaperLib.CategoryTheory.continuous_multiparameterLandscape`,
  `PaperLib.CategoryTheory.multiparameterLandscape_le_add_of_interleaving`: spatial 1-Lipschitz
  regularity, continuity, and diagonal interleaving perturbation bounds.
- `PaperLib.CategoryTheory.multiparameterLandscapeSupDist_le_diagInterleavingDist`,
  `PaperLib.CategoryTheory.multiparameterLandscapeDist_top_eq_supDist`,
  `PaperLib.CategoryTheory.multiparameterLandscapeDist_top_le_diagInterleavingDist`,
  `PaperLib.CategoryTheory.multiparameterLandscapeSupDist_intervalModule_Ici_diagShiftRay`,
  `PaperLib.CategoryTheory.multiparameterLandscapeDist_top_intervalModule_Ici_diagShiftRay`:
  Vipond's $\infty$-landscape stability theorem and exact two-parameter sharpness on `Fin 2 → ℝ`.

## References

- Oliver Vipond, *Multiparameter Persistence Landscapes*, Journal of Machine Learning Research
  21(61), 1–38, 2020, arXiv:1812.09935.
- Peter Bubenik, *Statistical topological data analysis using persistence landscapes*,
  Journal of Machine Learning Research 16, 77–102, 2015, doi:10.5555/2789272.2789275.
- Magnus Bakke Botnan and Michael Lesnick, *An introduction to multiparameter persistence*,
  EMS Series of Congress Reports, 2023, doi:10.4171/ecr/19/4, arXiv:2203.14289.
* Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin, *Mix-GENEO: A Flexible Filtration for
  Multiparameter Persistent Homology Detects Digital Images*, arXiv:2401.04332 (2024) (source
  licensed under CC BY 4.0).
-/

public section
open scoped NNReal ENNReal
universe u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

private lemma ennreal_le_of_forall_coe_lt {a b : ℝ≥0∞}
    (h : ∀ c : ℝ≥0, (c : ℝ≥0∞) < a → (c : ℝ≥0∞) ≤ b) : a ≤ b := by
  by_contra! hlt; rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hlt with ⟨c, hbc, hca⟩
  exact not_le_of_gt hbc (h c hca)

section MultiparameterLandscape
variable {K : Type u} [Ring K] {ι : Type*}

/-- Box-radius admissibility predicate at `(k, x)` for the multiparameter landscape of `M`. -/
def multiparameterLandscapeAdmissible (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    (k : ℕ) (x : ι → ℝ) (ε : ℝ≥0) : Prop :=
  ∀ (h : ι → ℝ) (hh : ∀ i : ι, 0 ≤ h i ∧ h i ≤ (ε : ℝ)), (k : Cardinal.{u}) ≤
    rankInvariant M ((sub_le_self x fun i ↦ (hh i).1).trans
      (le_add_of_nonneg_right fun i ↦ (hh i).1))

/-- Definitional unfolding of `PaperLib.CategoryTheory.multiparameterLandscapeAdmissible`. -/
lemma multiparameterLandscapeAdmissible_def (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    (k : ℕ) (x : ι → ℝ) (ε : ℝ≥0) :
    multiparameterLandscapeAdmissible M k x ε =
      ∀ (h : ι → ℝ) (hh : ∀ i : ι, 0 ≤ h i ∧ h i ≤ (ε : ℝ)), (k : Cardinal.{u}) ≤
        rankInvariant M ((sub_le_self x fun i ↦ (hh i).1).trans
          (le_add_of_nonneg_right fun i ↦ (hh i).1)) := by rfl

/-- Logical characterization of `PaperLib.CategoryTheory.multiparameterLandscapeAdmissible`. -/
@[grind =] lemma multiparameterLandscapeAdmissible_iff
    {M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {k : ℕ} {x : ι → ℝ} {ε : ℝ≥0} :
    multiparameterLandscapeAdmissible M k x ε ↔
      ∀ (h : ι → ℝ) (hh : ∀ i : ι, 0 ≤ h i ∧ h i ≤ (ε : ℝ)), (k : Cardinal.{u}) ≤
        rankInvariant M ((sub_le_self x fun i ↦ (hh i).1).trans
          (le_add_of_nonneg_right fun i ↦ (hh i).1)) := by rfl

/-- Antitonicity of `multiparameterLandscapeAdmissible` in the box radius `ε`. -/
theorem multiparameterLandscapeAdmissible_anti_radius
    {M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {k : ℕ} {x : ι → ℝ} {ε₁ ε₂ : ℝ≥0}
    (hε : ε₁ ≤ ε₂) (h : multiparameterLandscapeAdmissible M k x ε₂) :
    multiparameterLandscapeAdmissible M k x ε₁ :=
  fun u hu ↦ h u fun i ↦ ⟨(hu i).1, (hu i).2.trans (NNReal.coe_le_coe.mpr hε)⟩

/-- Antitonicity of `multiparameterLandscapeAdmissible` in the rank threshold `k`. -/
theorem multiparameterLandscapeAdmissible_anti_index
    {M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {k₁ k₂ : ℕ} {x : ι → ℝ} {ε : ℝ≥0}
    (hk : k₁ ≤ k₂) (h : multiparameterLandscapeAdmissible M k₂ x ε) :
    multiparameterLandscapeAdmissible M k₁ x ε :=
  fun u hu ↦ (Nat.cast_le.mpr hk).trans (h u hu)

attribute [-instance] _root_.CategoryTheory.pi in
/-- Natural isomorphism invariance of `multiparameterLandscapeAdmissible`. -/
theorem multiparameterLandscapeAdmissible_congr_iso
    {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} (e : M ≅ N) (k : ℕ) (x : ι → ℝ) (ε : ℝ≥0) :
    multiparameterLandscapeAdmissible M k x ε ↔ multiparameterLandscapeAdmissible N k x ε := by
  simp only [multiparameterLandscapeAdmissible_iff, rankInvariant_congr_iso e]

/-- Multiparameter persistence landscape $\lambda_M(k, x) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def multiparameterLandscape (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    (k : ℕ) (x : ι → ℝ) : ℝ≥0∞ :=
  sSup ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) '' {ε : ℝ≥0 | multiparameterLandscapeAdmissible M k x ε})

/-- Definitional unfolding of `PaperLib.CategoryTheory.multiparameterLandscape`. -/
lemma multiparameterLandscape_def (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    (k : ℕ) (x : ι → ℝ) :
    multiparameterLandscape M k x = sSup ((fun ε : ℝ≥0 ↦ (ε : ℝ≥0∞)) ''
      {ε : ℝ≥0 | multiparameterLandscapeAdmissible M k x ε}) := by rfl

private lemma le_multiparameterLandscape_of_admissible
    {M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {k : ℕ} {x : ι → ℝ} {ε : ℝ≥0}
    (hε : multiparameterLandscapeAdmissible M k x ε) :
    (ε : ℝ≥0∞) ≤ multiparameterLandscape M k x := le_sSup ⟨ε, hε, rfl⟩

/-- At index `k = 0`, the multiparameter persistence landscape identically equals `⊤`. -/
@[simp] theorem multiparameterLandscape_zero (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    (x : ι → ℝ) : multiparameterLandscape M 0 x = ⊤ :=
  le_top.antisymm <| ennreal_le_of_forall_coe_lt fun _ _ ↦
    le_multiparameterLandscape_of_admissible fun _ _ ↦ by simp only [Nat.cast_zero, zero_le]

attribute [-instance] _root_.CategoryTheory.pi in
/-- Natural isomorphism invariance of `multiparameterLandscape`. -/
theorem multiparameterLandscape_congr_iso {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)}
    (e : M ≅ N) (k : ℕ) (x : ι → ℝ) :
    multiparameterLandscape M k x = multiparameterLandscape N k x := by
  simp only [multiparameterLandscape_def, multiparameterLandscapeAdmissible_congr_iso e]

/-- Antitonicity of `multiparameterLandscape` in the rank index `k`. -/
theorem multiparameterLandscape_anti_index (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ι → ℝ) :
    multiparameterLandscape M k₂ x ≤ multiparameterLandscape M k₁ x := by
  rw [multiparameterLandscape_def]; refine sSup_le ?_; rintro _ ⟨ε, hε, rfl⟩
  exact le_multiparameterLandscape_of_admissible
    (multiparameterLandscapeAdmissible_anti_index hk hε)

attribute [-instance] _root_.CategoryTheory.pi in
private lemma rankInvariant_of_eq (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K))
    {p q x : ι → ℝ} (hp : p = x) (hq : q = x) (h : p ≤ q) :
    rankInvariant M h = Module.rank K (M.obj x) := by subst hp hq; exact rankInvariant_self M _

attribute [-instance] _root_.CategoryTheory.pi in
/-- Whenever `Module.rank K (M.obj x) < k`, no radius is admissible and the landscape vanishes. -/
theorem multiparameterLandscape_eq_zero_of_rank_lt
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) {k : ℕ} {x : ι → ℝ}
    (hrk : Module.rank K (M.obj x) < (k : Cardinal.{u})) :
    multiparameterLandscape M k x = 0 := by
  refine nonpos_iff_eq_zero.mp ?_; rw [multiparameterLandscape_def]; refine sSup_le ?_
  rintro _ ⟨ε, hε, rfl⟩; have h0 := hε 0 fun _ ↦ ⟨le_rfl, NNReal.coe_nonneg ε⟩
  rw [rankInvariant_of_eq M (sub_zero x) (add_zero x)] at h0; exact (not_le_of_gt hrk h0).elim
end MultiparameterLandscape

section IntervalModuleLandscape
variable (K : Type u) [DivisionRing K] {ι : Type*}

private lemma admissible_intervalModule_Ici_one_iff {a x : ι → ℝ} (hax : a ≤ x) (ε : ℝ≥0) :
    multiparameterLandscapeAdmissible (intervalModule K (Set.Ici a)) 1 x ε ↔
      ∀ i : ι, (ε : ℝ) ≤ x i - a i := by
  rw [multiparameterLandscapeAdmissible_iff]; refine ⟨fun hε i ↦ ?_, fun hε h hh ↦ ?_⟩
  · let u : ι → ℝ := fun _ ↦ (ε : ℝ)
    have hrk := hε u fun _ ↦ ⟨NNReal.coe_nonneg ε, le_rfl⟩
    have hmem : x - u ∈ Set.Ici a := by
      by_contra hnot
      rw [rankInvariant_intervalModule_eq_zero_of_notMem_left K _ hnot, Nat.cast_one] at hrk
      exact not_le_of_gt zero_lt_one hrk
    have hle : a i ≤ x i - (ε : ℝ) := hmem i; linarith
  · have hL : x - h ∈ Set.Ici a := fun i ↦ by change a i ≤ x i - h i; linarith [hε i, (hh i).2]
    have hR : x + h ∈ Set.Ici a := fun i ↦ by change a i ≤ x i + h i; linarith [hax i, (hh i).1]
    rw [rankInvariant_intervalModule_eq_one_of_mem K _ hL hR, Nat.cast_one]

/-- For `a ≤ x`, `multiparameterLandscape (intervalModule K (Set.Ici a)) 1 x` equals
`⨅ i, ENNReal.ofReal (x i - a i)`. -/
theorem multiparameterLandscape_intervalModule_Ici_one_of_le {a x : ι → ℝ} (hax : a ≤ x) :
    multiparameterLandscape (intervalModule K (Set.Ici a)) 1 x =
      ⨅ i : ι, ENNReal.ofReal (x i - a i) := by
  refine le_antisymm ?_ (ennreal_le_of_forall_coe_lt fun c hc ↦ ?_)
  · rw [multiparameterLandscape_def]; refine sSup_le ?_; rintro _ ⟨ε, hε, rfl⟩
    have hε' := (admissible_intervalModule_Ici_one_iff K hax ε).mp hε
    exact le_iInf fun i ↦ by
      dsimp only; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hε' i)
  · refine le_multiparameterLandscape_of_admissible
      ((admissible_intervalModule_Ici_one_iff K hax c).mpr fun i ↦ ?_)
    have hi : ENNReal.ofReal (c : ℝ) ≤ ENNReal.ofReal (x i - a i) := by
      rw [ENNReal.ofReal_coe_nnreal]; exact hc.le.trans (iInf_le _ i)
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (hax i))).mp hi

attribute [-instance] _root_.CategoryTheory.pi in
/-- Outside `Set.Ici a`, `multiparameterLandscape (intervalModule K (Set.Ici a)) 1` vanishes. -/
theorem multiparameterLandscape_intervalModule_Ici_one_of_not_le {a x : ι → ℝ} (hax : ¬ a ≤ x) :
    multiparameterLandscape (intervalModule K (Set.Ici a)) 1 x = 0 := by
  have := subsingleton_intervalModule_obj_of_notMem K (show x ∉ Set.Ici a from hax)
  refine multiparameterLandscape_eq_zero_of_rank_lt _ ?_
  rw [rank_subsingleton', Nat.cast_one]; exact zero_lt_one

attribute [-instance] _root_.CategoryTheory.pi in
/-- For order-convex `I` and `2 ≤ k`, the landscape of `intervalModule K I` vanishes. -/
theorem multiparameterLandscape_intervalModule_eq_zero_of_two_le (I : Set (ι → ℝ))
    [I.OrdConnected] {k : ℕ} (hk : 2 ≤ k) (x : ι → ℝ) :
    multiparameterLandscape (intervalModule K I) k x = 0 := by
  refine multiparameterLandscape_eq_zero_of_rank_lt _ ?_
  have hrk : Module.rank K ((intervalModule K I).obj x) ≤ 1 := by
    by_cases hx : x ∈ I
    · rw [(intervalModuleObjLinearEquiv K hx).rank_eq, Module.rank_self]
    · have := subsingleton_intervalModule_obj_of_notMem K hx
      rw [rank_subsingleton']; exact zero_le
  exact lt_of_le_of_lt hrk
    (lt_of_lt_of_le (by norm_cast : (1 : Cardinal.{u}) < 2) (Nat.cast_le.mpr hk))
end IntervalModuleLandscape

private def ennrealSymmDiff (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) ⊔ (b - a)

private lemma symmDiff_le_of_le_add {a b c : ℝ≥0∞} (h1 : a ≤ b + c) (h2 : b ≤ a + c) :
    (a - b) ⊔ (b - a) ≤ c :=
  sup_le (tsub_le_iff_right.mpr ((add_comm c b).trans_ge h1))
    (tsub_le_iff_right.mpr ((add_comm c a).trans_ge h2))

private lemma ennreal_tsub_triangle (a b c : ℝ≥0∞) : a - c ≤ (a - b) + (b - c) := by
  by_cases hb : b = ⊤
  · subst hb; by_cases hc : c = ⊤ <;> simp [*, ENNReal.top_sub]
  · exact tsub_le_iff_right.mpr
      (le_tsub_add.trans ((add_le_add_right le_tsub_add _).trans (add_assoc _ _ _).symm.le))

private lemma ennrealSymmDiff_triangle (a b c : ℝ≥0∞) :
    ennrealSymmDiff a c ≤ ennrealSymmDiff a b + ennrealSymmDiff b c :=
  sup_le ((ennreal_tsub_triangle a b c).trans (add_le_add le_sup_left le_sup_left))
    (((ennreal_tsub_triangle c b a).trans (add_comm _ _).le).trans
      (add_le_add le_sup_right le_sup_right))

private lemma coe_sub_add_coe {δ ε : ℝ≥0} (h : δ ≤ ε) :
    ((ε - δ : ℝ≥0) : ℝ) + (δ : ℝ) = (ε : ℝ) := by exact_mod_cast tsub_add_cancel_of_le h

private lemma multiparameterLandscape_le_add_of_admissible_sub {K : Type u} [Ring K] {ι : Type*}
    {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {k : ℕ} {x y : ι → ℝ} {δ : ℝ≥0}
    (hadm : ∀ {ε : ℝ≥0}, δ ≤ ε → multiparameterLandscapeAdmissible M k x ε →
      multiparameterLandscapeAdmissible N k y (ε - δ)) :
    multiparameterLandscape M k x ≤ multiparameterLandscape N k y + (δ : ℝ≥0∞) := by
  rw [multiparameterLandscape_def]; refine sSup_le ?_; rintro _ ⟨ε, hε, rfl⟩; dsimp only
  by_cases hδε : δ ≤ ε
  · rw [← tsub_add_cancel_of_le hδε, ENNReal.coe_add]
    exact add_le_add_left (le_multiparameterLandscape_of_admissible (hadm hδε hε)) _
  · exact (ENNReal.coe_le_coe.mpr (le_of_not_ge hδε)).trans le_add_self

section Perturbation
variable {K : Type u} [DivisionRing K] {ι : Type*}

/-- Spatial shift bound when `|x i - y i| ≤ δ` coordinatewise. -/
theorem multiparameterLandscape_le_add_of_abs_sub_le
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) {x y : ι → ℝ} {δ : ℝ≥0}
    (hxy : ∀ i : ι, |x i - y i| ≤ (δ : ℝ)) :
    multiparameterLandscape M k x ≤ multiparameterLandscape M k y + (δ : ℝ≥0∞) :=
  multiparameterLandscape_le_add_of_admissible_sub fun {ε} hδε hε h' hh' ↦ by
    rw [multiparameterLandscapeAdmissible_iff] at hε
    let h : ι → ℝ := fun i ↦ h' i + (δ : ℝ)
    have hh : ∀ i : ι, 0 ≤ h i ∧ h i ≤ (ε : ℝ) := fun i ↦
      ⟨add_nonneg (hh' i).1 (NNReal.coe_nonneg δ), by linarith [(hh' i).2, coe_sub_add_coe hδε]⟩
    have hp : x - h ≤ y - h' := fun i ↦ by
      change x i - (h' i + (δ : ℝ)) ≤ y i - h' i; linarith [le_abs_self (x i - y i), hxy i]
    have hq : y + h' ≤ x + h := fun i ↦ by
      change y i + h' i ≤ x i + (h' i + (δ : ℝ)); linarith [neg_le_abs (x i - y i), hxy i]
    exact (hε h hh).trans (rankInvariant_mono hp _ hq)

/-- Diagonal `δ`-interleaving perturbation bound on `multiparameterLandscape`. -/
theorem multiparameterLandscape_le_add_of_interleaving
    {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {δ : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) δ))
    (k : ℕ) (x : ι → ℝ) :
    multiparameterLandscape M k x ≤ multiparameterLandscape N k x + (δ : ℝ≥0∞) :=
  multiparameterLandscape_le_add_of_admissible_sub fun {ε} hδε hε h' hh' ↦ by
    rw [multiparameterLandscapeAdmissible_iff] at hε
    let v : ι → ℝ := Preorder.diagShiftRay ι δ; let h : ι → ℝ := h' + v
    have hh : ∀ i : ι, 0 ≤ h i ∧ h i ≤ (ε : ℝ) := fun i ↦
      ⟨add_nonneg (hh' i).1 (NNReal.coe_nonneg δ),
        by change h' i + (δ : ℝ) ≤ (ε : ℝ); linarith [(hh' i).2, coe_sub_add_coe hδε]⟩
    have hpr : (x - h) + v ≤ x - h' := fun i ↦ by
      change (x i - (h' i + (δ : ℝ))) + (δ : ℝ) ≤ x i - h' i; linarith
    have hsq : (x + h') + v ≤ x + h := fun i ↦ by
      change (x i + h' i) + (δ : ℝ) ≤ x i + (h' i + (δ : ℝ)); linarith
    exact (hε h hh).trans (rankInvariant_le_of_interleaving I hpr
      ((sub_le_self x fun i ↦ (hh' i).1).trans (le_add_of_nonneg_right fun i ↦ (hh' i).1)) hsq)

/-- Symmetric diagonal interleaving bound `multiparameterLandscape N k x ≤ ... + δ`. -/
theorem multiparameterLandscape_le_add_of_interleaving_symm
    {M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} {δ : ℝ≥0}
    (I : Interleaving M N (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) δ))
    (k : ℕ) (x : ι → ℝ) :
    multiparameterLandscape N k x ≤ multiparameterLandscape M k x + (δ : ℝ≥0∞) :=
  multiparameterLandscape_le_add_of_interleaving I.symm k x
end Perturbation

section Regularity
variable {K : Type u} [DivisionRing K]

/-- Supremum-norm Lipschitz bound in `ℝ≥0∞` for `multiparameterLandscape M k` on `ι → ℝ`. -/
theorem multiparameterLandscape_symmDiff_le_ofReal_norm {ι : Type*} [Fintype ι]
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) (x y : ι → ℝ) :
    (multiparameterLandscape M k x - multiparameterLandscape M k y) ⊔
      (multiparameterLandscape M k y - multiparameterLandscape M k x) ≤
      ENNReal.ofReal ‖x - y‖ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact symmDiff_le_of_le_add
    (multiparameterLandscape_le_add_of_abs_sub_le M k fun i ↦ norm_le_pi_norm (x - y) i)
    (multiparameterLandscape_le_add_of_abs_sub_le M k fun i ↦
      abs_sub_comm (y i) (x i) ▸ norm_le_pi_norm (x - y) i)

/-- Finiteness dichotomy on `ι → ℝ` (`[Finite ι]`): finiteness at one point implies finiteness
everywhere. -/
theorem multiparameterLandscape_ne_top_of_ne_top {ι : Type*} [Finite ι]
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) {k : ℕ} {x₀ : ι → ℝ}
    (hx₀ : multiparameterLandscape M k x₀ ≠ ⊤) (x : ι → ℝ) :
    multiparameterLandscape M k x ≠ ⊤ := by
  cases nonempty_fintype ι
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx₀, ENNReal.coe_ne_top⟩)
    (multiparameterLandscape_le_add_of_abs_sub_le M k fun i ↦ norm_le_pi_norm (x - x₀) i)

/-- Over a division ring `K` and `[Fintype ι]`, `fun x ↦ (multiparameterLandscape M k x).toReal`
is `1`-Lipschitz on `ι → ℝ`. -/
theorem lipschitzWith_toReal_multiparameterLandscape {ι : Type*} [Fintype ι]
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) :
    LipschitzWith 1 fun x : ι → ℝ ↦ (multiparameterLandscape M k x).toReal := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
  by_cases hfin : ∃ x₀ : ι → ℝ, multiparameterLandscape M k x₀ ≠ ⊤
  · rcases hfin with ⟨x₀, hx₀⟩
    have step (u v : ι → ℝ) :
        (multiparameterLandscape M k u).toReal - (multiparameterLandscape M k v).toReal ≤
          ‖u - v‖ := by
      have hv := multiparameterLandscape_ne_top_of_ne_top M hx₀ v
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv, ENNReal.coe_ne_top⟩)
        (multiparameterLandscape_le_add_of_abs_sub_le M k (δ := ‖u - v‖₊)
          fun i ↦ norm_le_pi_norm (u - v) i)
      rw [ENNReal.toReal_add hv ENNReal.coe_ne_top, ENNReal.coe_toReal, coe_nnNorm] at h; linarith
    exact abs_sub_le_iff.mpr ⟨step x y, norm_sub_rev x y ▸ step y x⟩
  · push Not at hfin; simp [hfin x, hfin y]

private lemma multiparameterLandscape_eq_top_or_ofReal {ι : Type*} [Finite ι]
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) :
    (∀ x, multiparameterLandscape M k x = ⊤) ∨ ∀ x, multiparameterLandscape M k x =
      ENNReal.ofReal (multiparameterLandscape M k x).toReal := by
  by_cases hfin : ∃ x₀ : ι → ℝ, multiparameterLandscape M k x₀ ≠ ⊤
  · rcases hfin with ⟨x₀, hx₀⟩
    exact Or.inr fun x ↦
      (ENNReal.ofReal_toReal (multiparameterLandscape_ne_top_of_ne_top M hx₀ x)).symm
  · push Not at hfin; exact Or.inl hfin

/-- Over a division ring `K` and `[Finite ι]`, `multiparameterLandscape M k` is continuous. -/
theorem continuous_multiparameterLandscape {ι : Type*} [Finite ι]
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) :
    Continuous (multiparameterLandscape M k) := by
  cases nonempty_fintype ι
  rcases multiparameterLandscape_eq_top_or_ofReal M k with h | h
  · rw [show multiparameterLandscape M k = fun _ ↦ ⊤ from funext h]; exact continuous_const
  · rw [show multiparameterLandscape M k =
        fun x ↦ ENNReal.ofReal (multiparameterLandscape M k x).toReal from funext h]
    exact ENNReal.continuous_ofReal.comp
      (lipschitzWith_toReal_multiparameterLandscape M k).continuous

private lemma continuous_multiparameterLandscape_symmDiff {ι : Type*} [Finite ι]
    (M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) (k : ℕ) :
    Continuous fun x : ι → ℝ ↦ (multiparameterLandscape M k x - multiparameterLandscape N k x) ⊔
      (multiparameterLandscape N k x - multiparameterLandscape M k x) := by
  cases nonempty_fintype ι
  rcases multiparameterLandscape_eq_top_or_ofReal M k with hM | hM <;>
    rcases multiparameterLandscape_eq_top_or_ofReal N k with hN | hN
  · simp only [hM, hN, tsub_self, sup_idem]; exact continuous_const
  · refine (continuous_const (y := (⊤ : ℝ≥0∞))).congr fun x ↦ ?_
    conv_rhs => rw [hM x, hN x]; simp [ENNReal.top_sub ENNReal.ofReal_ne_top]
  · refine (continuous_const (y := (⊤ : ℝ≥0∞))).congr fun x ↦ ?_
    conv_rhs => rw [hM x, hN x]; simp [ENNReal.top_sub ENNReal.ofReal_ne_top]
  · have hcM := (lipschitzWith_toReal_multiparameterLandscape M k).continuous
    have hcN := (lipschitzWith_toReal_multiparameterLandscape N k).continuous
    refine ((ENNReal.continuous_ofReal.comp (hcM.sub hcN)).sup
      (ENNReal.continuous_ofReal.comp (hcN.sub hcM))).congr fun x ↦ ?_
    conv_rhs => rw [hM x, hN x]
    rw [← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]; rfl
end Regularity

section LandscapeDistances
variable {K : Type u} [Ring K]

/-- Extended supremum landscape distance over all `(k, x) : ℕ × (ι → ℝ)`. -/
noncomputable def multiparameterLandscapeSupDist {ι : Type*}
    (M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (x : ι → ℝ), (multiparameterLandscape M k x - multiparameterLandscape N k x) ⊔
    (multiparameterLandscape N k x - multiparameterLandscape M k x)

/-- Definitional unfolding of `PaperLib.CategoryTheory.multiparameterLandscapeSupDist`. -/
lemma multiparameterLandscapeSupDist_def {ι : Type*}
    (M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeSupDist M N = ⨆ (k : ℕ) (x : ι → ℝ),
      (multiparameterLandscape M k x - multiparameterLandscape N k x) ⊔
        (multiparameterLandscape N k x - multiparameterLandscape M k x) := by rfl

/-- Self-distance under `PaperLib.CategoryTheory.multiparameterLandscapeSupDist` vanishes. -/
@[simp] theorem multiparameterLandscapeSupDist_self {ι : Type*}
    (M : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeSupDist M M = 0 := by simp [multiparameterLandscapeSupDist_def]

/-- Symmetry of `PaperLib.CategoryTheory.multiparameterLandscapeSupDist`. -/
theorem multiparameterLandscapeSupDist_comm {ι : Type*}
    (M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeSupDist M N = multiparameterLandscapeSupDist N M := by
  simp only [multiparameterLandscapeSupDist_def, sup_comm]

/-- Triangle inequality for `PaperLib.CategoryTheory.multiparameterLandscapeSupDist`. -/
theorem multiparameterLandscapeSupDist_triangle {ι : Type*}
    (L M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeSupDist L N ≤
      multiparameterLandscapeSupDist L M + multiparameterLandscapeSupDist M N := by
  rw [multiparameterLandscapeSupDist_def]
  refine iSup₂_le fun k x ↦ (ennrealSymmDiff_triangle (multiparameterLandscape L k x)
    (multiparameterLandscape M k x) (multiparameterLandscape N k x)).trans (add_le_add ?_ ?_)
  · rw [multiparameterLandscapeSupDist_def]; exact le_iSup₂ (f := fun k x ↦
      ennrealSymmDiff (multiparameterLandscape L k x) (multiparameterLandscape M k x)) k x
  · rw [multiparameterLandscapeSupDist_def]; exact le_iSup₂ (f := fun k x ↦
      ennrealSymmDiff (multiparameterLandscape M k x) (multiparameterLandscape N k x)) k x

attribute [-instance] _root_.CategoryTheory.pi in
/-- Natural isomorphism invariance of `PaperLib.CategoryTheory.multiparameterLandscapeSupDist`. -/
theorem multiparameterLandscapeSupDist_congr_iso {ι : Type*}
    {M₁ M₂ N₁ N₂ : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)} (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) :
    multiparameterLandscapeSupDist M₁ N₁ = multiparameterLandscapeSupDist M₂ N₂ := by
  simp only [multiparameterLandscapeSupDist_def, multiparameterLandscape_congr_iso e₁,
    multiparameterLandscape_congr_iso e₂]

/-- Extended $L^p$ multiparameter landscape distance with respect to `count.prod volume`. -/
noncomputable def multiparameterLandscapeDist {n : ℕ} (p : ℝ≥0∞)
    (M N : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm (fun z : ℕ × (Fin n → ℝ) ↦
    (multiparameterLandscape M z.1 z.2 - multiparameterLandscape N z.1 z.2) ⊔
      (multiparameterLandscape N z.1 z.2 - multiparameterLandscape M z.1 z.2))
    p (MeasureTheory.Measure.count.prod MeasureTheory.volume)

/-- Definitional unfolding of `PaperLib.CategoryTheory.multiparameterLandscapeDist`. -/
lemma multiparameterLandscapeDist_def {n : ℕ} (p : ℝ≥0∞)
    (M N : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeDist p M N = MeasureTheory.eLpNorm (fun z : ℕ × (Fin n → ℝ) ↦
      (multiparameterLandscape M z.1 z.2 - multiparameterLandscape N z.1 z.2) ⊔
        (multiparameterLandscape N z.1 z.2 - multiparameterLandscape M z.1 z.2))
      p (MeasureTheory.Measure.count.prod MeasureTheory.volume) := by rfl

/-- Self-distance under `PaperLib.CategoryTheory.multiparameterLandscapeDist` vanishes. -/
@[simp] theorem multiparameterLandscapeDist_self {n : ℕ} (p : ℝ≥0∞)
    (M : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeDist p M M = 0 := by simp [multiparameterLandscapeDist_def]

/-- Symmetry of `PaperLib.CategoryTheory.multiparameterLandscapeDist`. -/
theorem multiparameterLandscapeDist_comm {n : ℕ} (p : ℝ≥0∞)
    (M N : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeDist p M N = multiparameterLandscapeDist p N M := by
  simp only [multiparameterLandscapeDist_def, sup_comm]

attribute [-instance] _root_.CategoryTheory.pi in
/-- Natural isomorphism invariance of `PaperLib.CategoryTheory.multiparameterLandscapeDist`. -/
theorem multiparameterLandscapeDist_congr_iso {n : ℕ} (p : ℝ≥0∞)
    {M₁ M₂ N₁ N₂ : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)} (e₁ : M₁ ≅ M₂) (e₂ : N₁ ≅ N₂) :
    multiparameterLandscapeDist p M₁ N₁ = multiparameterLandscapeDist p M₂ N₂ := by
  simp only [multiparameterLandscapeDist_def, multiparameterLandscape_congr_iso e₁,
    multiparameterLandscape_congr_iso e₂]
end LandscapeDistances

section StabilityAndSharpness
variable {K : Type u} [DivisionRing K]

/-- Vipond's supremum landscape stability bound against `diagInterleavingDist`. -/
theorem multiparameterLandscapeSupDist_le_diagInterleavingDist {ι : Type*}
    (M N : Preorder.Diagram (ι → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeSupDist M N ≤ diagInterleavingDist M N := by
  rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨δ, ⟨I⟩, rfl⟩; rw [multiparameterLandscapeSupDist_def]
  exact iSup₂_le fun k x ↦ symmDiff_le_of_le_add
    (multiparameterLandscape_le_add_of_interleaving I k x)
    (multiparameterLandscape_le_add_of_interleaving_symm I k x)

/-- Equality of `multiparameterLandscapeDist ⊤` and `multiparameterLandscapeSupDist` on
`Fin n → ℝ`. -/
theorem multiparameterLandscapeDist_top_eq_supDist {n : ℕ}
    (M N : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeDist ⊤ M N = multiparameterLandscapeSupDist M N := by
  let d : ℕ × (Fin n → ℝ) → ℝ≥0∞ := fun z ↦
    (multiparameterLandscape M z.1 z.2 - multiparameterLandscape N z.1 z.2) ⊔
      (multiparameterLandscape N z.1 z.2 - multiparameterLandscape M z.1 z.2)
  rw [multiparameterLandscapeDist_def]
  set μ : MeasureTheory.Measure (ℕ × (Fin n → ℝ)) :=
    MeasureTheory.Measure.count.prod MeasureTheory.volume
  have hd : Continuous d :=
    continuous_prod_of_discrete_left.mpr fun k ↦ continuous_multiparameterLandscape_symmDiff M N k
  rw [MeasureTheory.eLpNorm_exponent_top hd.aestronglyMeasurable,
    multiparameterLandscapeSupDist_def]
  refine le_antisymm ?_ (iSup₂_le fun k x ↦ ?_)
  · refine (MeasureTheory.eLpNormEssSup_mono_eNorm_ae
      (g := fun _ ↦ ⨆ (k : ℕ) (x : Fin n → ℝ), d (k, x))
      (Filter.Eventually.of_forall fun z ↦ by
        simpa only [eNorm_eq_self] using le_iSup₂ (f := fun k x ↦ d (k, x)) z.1 z.2)).trans ?_
    by_cases hμ : μ = 0
    · rw [hμ, MeasureTheory.eLpNormEssSup_measure_zero]; exact zero_le
    · rw [MeasureTheory.eLpNormEssSup_const _ hμ, eNorm_eq_self]
  · by_contra! hlt; set r : ℝ≥0∞ := MeasureTheory.eLpNormEssSup d μ
    have hae : μ {z : ℕ × (Fin n → ℝ) | r < d z} = 0 := by
      have hle := MeasureTheory.ae_le_eLpNormEssSup (f := d) (μ := μ)
      rw [MeasureTheory.ae_iff] at hle; simpa only [eNorm_eq_self, not_le] using hle
    have hsub : ({k} : Set ℕ) ×ˢ {y : Fin n → ℝ | r < d (k, y)} ⊆ {z | r < d z} := by
      rintro ⟨k', y⟩ ⟨hk', hy⟩; rw [Set.mem_singleton_iff] at hk'; subst hk'; exact hy
    have hprod : μ (({k} : Set ℕ) ×ˢ {y : Fin n → ℝ | r < d (k, y)}) ≠ 0 := by
      rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.count_singleton, one_mul]
      exact ((isOpen_Ioi (a := r)).preimage
        (continuous_multiparameterLandscape_symmDiff M N k)).measure_ne_zero _ ⟨x, hlt⟩
    exact hprod (MeasureTheory.measure_mono_null hsub hae)

/-- Vipond's $\infty$-landscape stability theorem on `Fin n → ℝ`. -/
theorem multiparameterLandscapeDist_top_le_diagInterleavingDist {n : ℕ}
    (M N : Preorder.Diagram (Fin n → ℝ) (ModuleCat.{u} K)) :
    multiparameterLandscapeDist ⊤ M N ≤ diagInterleavingDist M N :=
  (multiparameterLandscapeDist_top_eq_supDist M N).trans_le
    (multiparameterLandscapeSupDist_le_diagInterleavingDist M N)

variable (K) in
private lemma multiparameterLandscape_intervalModule_Ici_sub {ι : Type*} (a y : ι → ℝ) (k : ℕ) :
    multiparameterLandscape (intervalModule K (Set.Ici a)) k y =
      multiparameterLandscape (intervalModule K (Set.Ici (0 : ι → ℝ))) k (y - a) := by
  match k with
  | 0 => simp
  | m + 2 =>
    rw [multiparameterLandscape_intervalModule_eq_zero_of_two_le K _ (by omega),
      multiparameterLandscape_intervalModule_eq_zero_of_two_le K _ (by omega)]
  | 1 =>
    have hiff : a ≤ y ↔ (0 : ι → ℝ) ≤ y - a :=
      forall_congr' fun i ↦ (sub_nonneg (a := y i) (b := a i)).symm
    by_cases hay : a ≤ y
    · rw [multiparameterLandscape_intervalModule_Ici_one_of_le K hay,
        multiparameterLandscape_intervalModule_Ici_one_of_le K (hiff.mp hay)]
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    · rw [multiparameterLandscape_intervalModule_Ici_one_of_not_le K hay,
        multiparameterLandscape_intervalModule_Ici_one_of_not_le K (mt hiff.mpr hay)]

variable (K) in
/-- Exact sharpness witness on `Fin 2 → ℝ` for `multiparameterLandscapeSupDist`. -/
theorem multiparameterLandscapeSupDist_intervalModule_Ici_diagShiftRay (c : ℝ≥0) :
    multiparameterLandscapeSupDist (intervalModule K (Set.Ici (0 : Fin 2 → ℝ)))
      (intervalModule K (Set.Ici (Preorder.diagShiftRay (Fin 2) c))) = (c : ℝ≥0∞) := by
  set a : Fin 2 → ℝ := Preorder.diagShiftRay (Fin 2) c
  let M₀ := intervalModule K (Set.Ici (0 : Fin 2 → ℝ)); let Mc := intervalModule K (Set.Ici a)
  refine le_antisymm ?_ ?_
  · rw [multiparameterLandscapeSupDist_def]; refine iSup₂_le fun k y ↦ ?_
    rw [multiparameterLandscape_intervalModule_Ici_sub K a y k]
    have h1 : ∀ i : Fin 2, |y i - (y - a) i| ≤ (c : ℝ) := fun i ↦ by
      change |y i - (y i - (c : ℝ))| ≤ (c : ℝ); simp
    exact symmDiff_le_of_le_add (multiparameterLandscape_le_add_of_abs_sub_le M₀ k h1)
      (multiparameterLandscape_le_add_of_abs_sub_le M₀ k fun i ↦
        abs_sub_comm (y i) ((y - a) i) ▸ h1 i)
  · have ha0 : (0 : Fin 2 → ℝ) ≤ a := fun _ ↦ NNReal.coe_nonneg c
    have h1 : multiparameterLandscape M₀ 1 a = (c : ℝ≥0∞) := by
      rw [multiparameterLandscape_intervalModule_Ici_one_of_le K ha0]
      exact le_antisymm ((iInf_le (fun i : Fin 2 ↦ ENNReal.ofReal (a i - 0)) 0).trans_eq
        (by simp [a])) (le_iInf fun _ ↦ by simp [a])
    have h2 : multiparameterLandscape Mc 1 a = 0 := by
      rw [multiparameterLandscape_intervalModule_Ici_one_of_le K (le_refl a)]
      exact nonpos_iff_eq_zero.mp
        ((iInf_le (fun i : Fin 2 ↦ ENNReal.ofReal (a i - a i)) 0).trans_eq (by simp))
    rw [multiparameterLandscapeSupDist_def]
    exact (le_iSup₂ (f := fun k y ↦ (multiparameterLandscape M₀ k y -
      multiparameterLandscape Mc k y) ⊔ (multiparameterLandscape Mc k y -
      multiparameterLandscape M₀ k y)) 1 a).trans' (by simp [h1, h2])

variable (K) in
/-- Exact sharpness witness on `Fin 2 → ℝ` for Vipond's $L^\infty$ landscape stability bound. -/
theorem multiparameterLandscapeDist_top_intervalModule_Ici_diagShiftRay (c : ℝ≥0) :
    multiparameterLandscapeDist ⊤ (intervalModule K (Set.Ici (0 : Fin 2 → ℝ)))
      (intervalModule K (Set.Ici (Preorder.diagShiftRay (Fin 2) c))) = (c : ℝ≥0∞) :=
  (multiparameterLandscapeDist_top_eq_supDist _ _).trans
    (multiparameterLandscapeSupDist_intervalModule_Ici_diagShiftRay K c)
end StabilityAndSharpness

end PaperLib.CategoryTheory
end
