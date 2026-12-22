/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.DomainModular
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Variable Exponent Lebesgue Banach Spaces `VarLp`

Banach space structure, completeness, separability, and almost-everywhere convergent subsequences
for extended variable exponent Lebesgue spaces $L^{p(\cdot)}(E)$ on subsets
$E \subseteq \mathbb{R}^n$ in Lean with standard Lean axioms.

## Main declarations

- `MeasureTheory.VariableLebesgue.varLpSubmodule`, `MeasureTheory.VariableLebesgue.VarLp`,
  `MeasureTheory.VariableLebesgue.ae_summable_of_domLpNorm_lt`,
  `MeasureTheory.VariableLebesgue.completeSpace_varLp`,
  `MeasureTheory.VariableLebesgue.domModular_div_lt_top_of_domEssSup_lt_top`,
  `MeasureTheory.VariableLebesgue.separableSpace_varLp`,
  `MeasureTheory.VariableLebesgue.tendsto_ae_subseq_of_tendsto_varLp`.

## References

* David Cruz-Uribe, Michael Penrod, Scott Rodney, *Poincaré Inequalities and Neumann Problems
  for the Variable Exponent Setting*, arXiv:2108.09514 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Banach space structure of `VarLp` -/

section VarLpBanach

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}

/-- The `ℝ`-submodule of `volume.restrict E`-a.e. equivalence classes of measurable real
functions with finite domain variable Luxemburg norm `domLpNorm p E f < ⊤`. -/
def varLpSubmodule (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) [hp : Fact (IsDomExponent E p)] :
    Submodule ℝ (EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E] ℝ) where
  carrier := { f | domLpNorm p E f < ⊤ }
  zero_mem' := by
    rw [Set.mem_ofPred_eq, domLpNorm_congr_ae AEEqFun.coeFn_zero, domLpNorm_zero hp.out]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, domLpNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (domLpNorm_add_le hp.out f.aestronglyMeasurable g.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hf, hg⟩)
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, domLpNorm_congr_ae (AEEqFun.coeFn_smul c f),
      domLpNorm_smul hp.out c f]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

/-- Membership in `varLpSubmodule p E`. -/
@[simp, grind =]
lemma mem_varLpSubmodule_iff [Fact (IsDomExponent E p)]
    {f : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E] ℝ} :
    f ∈ varLpSubmodule p E ↔ domLpNorm p E f < ⊤ := Iff.rfl

/-- The variable exponent Lebesgue Banach space $L^{p(\cdot)}(E)$ of
`volume.restrict E`-a.e. equivalence classes of measurable real functions with finite
domain variable Luxemburg norm. -/
@[ext]
structure VarLp (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Underlying `volume.restrict E`-a.e. equivalence class. -/
  toAEEqFun : EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E] ℝ
  /-- Finiteness of the domain variable Luxemburg norm on `E`. -/
  domLpNorm_lt_top : domLpNorm p E toAEEqFun < ⊤

instance : CoeOut (VarLp p E) (EuclideanSpace ℝ (Fin n) →ₘ[volume.restrict E] ℝ) :=
  ⟨VarLp.toAEEqFun⟩

noncomputable instance : CoeFun (VarLp p E) (fun _ ↦ EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨fun f ↦ (f.toAEEqFun : EuclideanSpace ℝ (Fin n) → ℝ)⟩

namespace VarLp

/-- Extensionality for `VarLp p E` via `volume.restrict E`-almost-everywhere equality. -/
theorem ext_ae {f g : VarLp p E}
    (h : (f : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] g) : f = g :=
  VarLp.ext (AEEqFun.ext h)

/-- Strong a.e. measurability of the representative of an element of `VarLp p E`. -/
lemma aestronglyMeasurable (f : VarLp p E) :
    AEStronglyMeasurable f (volume.restrict E) :=
  f.toAEEqFun.aestronglyMeasurable

/-- Construct an element of `VarLp p E` from a function satisfying `MemDomVarLp p E f`. -/
noncomputable def ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemDomVarLp p E f) :
    VarLp p E where
  toAEEqFun := AEEqFun.mk f hf.1
  domLpNorm_lt_top := (domLpNorm_congr_ae (AEEqFun.coeFn_mk f hf.1)).trans_lt hf.2

/-- Almost-everywhere equality `(VarLp.ofFun f hf : ℝ^n → ℝ) =ᵐ[volume.restrict E] f`. -/
lemma coeFn_ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemDomVarLp p E f) :
    (ofFun f hf : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] f :=
  AEEqFun.coeFn_mk f hf.1

noncomputable instance instNorm : Norm (VarLp p E) :=
  ⟨fun f ↦ (domLpNorm p E f).toReal⟩

noncomputable instance instNNNorm : NNNorm (VarLp p E) :=
  ⟨fun f ↦ ⟨‖f‖, ENNReal.toReal_nonneg⟩⟩

/-- Definitional unfolding of the norm on `VarLp p E`. -/
lemma norm_def (f : VarLp p E) : ‖f‖ = (domLpNorm p E f).toReal := rfl

/-- Extended norm identity `‖f‖ₑ = domLpNorm p E f` on `VarLp p E`. -/
lemma enorm_eq (f : VarLp p E) : ‖f‖ₑ = domLpNorm p E f :=
  ENNReal.coe_toNNReal f.domLpNorm_lt_top.ne

/-- Extended norm identity `domLpNorm p E f = ENNReal.ofReal ‖f‖` on `VarLp p E`. -/
lemma domLpNorm_eq_ofReal_norm (f : VarLp p E) :
    domLpNorm p E f = ENNReal.ofReal ‖f‖ := by
  rw [norm_def, ENNReal.ofReal_toReal f.domLpNorm_lt_top.ne]

/-- Norm of `VarLp.ofFun f hf`. -/
lemma norm_ofFun (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemDomVarLp p E f) :
    ‖ofFun f hf‖ = (domLpNorm p E f).toReal := by
  rw [norm_def, domLpNorm_congr_ae (coeFn_ofFun f hf)]

section AlgebraicInstances

variable [hp : Fact (IsDomExponent E p)]

noncomputable instance instZero : Zero (VarLp p E) :=
  ⟨⟨0, (varLpSubmodule p E).zero_mem⟩⟩

noncomputable instance instAdd : Add (VarLp p E) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun,
    (varLpSubmodule p E).add_mem f.domLpNorm_lt_top g.domLpNorm_lt_top⟩⟩

noncomputable instance instNeg : Neg (VarLp p E) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun, (varLpSubmodule p E).neg_mem f.domLpNorm_lt_top⟩⟩

noncomputable instance instSub : Sub (VarLp p E) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun,
    (varLpSubmodule p E).sub_mem f.domLpNorm_lt_top g.domLpNorm_lt_top⟩⟩

noncomputable instance instSMul : SMul ℝ (VarLp p E) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun, (varLpSubmodule p E).smul_mem c f.domLpNorm_lt_top⟩⟩

lemma toAEEqFun_zero : (0 : VarLp p E).toAEEqFun = 0 := rfl

lemma toAEEqFun_add (f g : VarLp p E) : (f + g).toAEEqFun = f.toAEEqFun + g.toAEEqFun := rfl

lemma toAEEqFun_neg (f : VarLp p E) : (-f).toAEEqFun = -f.toAEEqFun := rfl

lemma toAEEqFun_sub (f g : VarLp p E) : (f - g).toAEEqFun = f.toAEEqFun - g.toAEEqFun := rfl

lemma toAEEqFun_smul (c : ℝ) (f : VarLp p E) : (c • f).toAEEqFun = c • f.toAEEqFun := rfl

@[simp]
lemma coeFn_zero : ((0 : VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] 0 :=
  AEEqFun.coeFn_zero

@[simp]
lemma coeFn_add (f g : VarLp p E) :
    ((f + g : VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] f + g :=
  AEEqFun.coeFn_add f.toAEEqFun g.toAEEqFun

@[simp]
lemma coeFn_neg (f : VarLp p E) :
    ((-f : VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] -f :=
  AEEqFun.coeFn_neg f.toAEEqFun

@[simp]
lemma coeFn_sub (f g : VarLp p E) :
    ((f - g : VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] f - g :=
  AEEqFun.coeFn_sub f.toAEEqFun g.toAEEqFun

@[simp]
lemma coeFn_smul (c : ℝ) (f : VarLp p E) :
    ((c • f : VarLp p E) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] c • f :=
  AEEqFun.coeFn_smul c f.toAEEqFun

noncomputable instance instAddCommGroup : AddCommGroup (VarLp p E) where
  add_assoc f g h := by ext1; exact add_assoc _ _ _
  zero_add f := by ext1; exact zero_add _
  add_zero f := by ext1; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext1; exact neg_add_cancel _
  add_comm f g := by ext1; exact add_comm _ _
  sub_eq_add_neg f g := by ext1; exact sub_eq_add_neg _ _

noncomputable instance instModule : Module ℝ (VarLp p E) where
  one_smul f := by ext1; exact one_smul ℝ _
  mul_smul c d f := by ext1; exact mul_smul c d _
  smul_zero c := by ext1; exact smul_zero c
  smul_add c f g := by ext1; exact smul_add c _ _
  add_smul c d f := by ext1; exact add_smul c d _
  zero_smul f := by ext1; exact zero_smul ℝ _

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (VarLp p E) :=
  fast_instance%
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, domLpNorm_congr_ae coeFn_zero, domLpNorm_zero hp.out, ENNReal.toReal_zero]
      neg' := fun f ↦ by
        rw [norm_def, norm_def, domLpNorm_congr_ae (coeFn_neg f), domLpNorm_neg]
      add_le' := fun f g ↦ by
        rw [norm_def, norm_def, norm_def,
          ← ENNReal.toReal_add f.domLpNorm_lt_top.ne g.domLpNorm_lt_top.ne]
        refine ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨f.domLpNorm_lt_top, g.domLpNorm_lt_top⟩).ne ?_
        rw [domLpNorm_congr_ae (coeFn_add f g)]
        exact domLpNorm_add_le hp.out f.aestronglyMeasurable g.aestronglyMeasurable
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
        rcases hf with h0 | htop
        · exact ext_ae (((domLpNorm_eq_zero_iff hp.out f.aestronglyMeasurable).mp h0).trans
            coeFn_zero.symm)
        · exact absurd htop f.domLpNorm_lt_top.ne }

/-- Characterization `edist f g = domLpNorm p E (f - g)` on `VarLp p E`. -/
lemma edist_def (f g : VarLp p E) : edist f g = domLpNorm p E (f - g) := by
  rw [edist_dist, dist_eq_norm, ← (f - g).domLpNorm_eq_ofReal_norm,
    domLpNorm_congr_ae (coeFn_sub f g)]

/-- Characterization `dist f g = (domLpNorm p E (f - g)).toReal` on `VarLp p E`. -/
lemma dist_def (f g : VarLp p E) : dist f g = (domLpNorm p E (f - g)).toReal := by
  rw [dist_eq_norm, norm_def]
  exact congr_arg ENNReal.toReal (domLpNorm_congr_ae (coeFn_sub f g))

noncomputable instance instNormedSpace : NormedSpace ℝ (VarLp p E) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, domLpNorm_congr_ae (coeFn_smul c f), domLpNorm_smul hp.out c f,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
    rfl

/-- Linear equivalence between `VarLp p E` and `varLpSubmodule p E`. -/
noncomputable def toSubmoduleEquiv : VarLp p E ≃ₗ[ℝ] varLpSubmodule p E where
  toFun f := ⟨f.toAEEqFun, f.domLpNorm_lt_top⟩
  map_add' _ _ := by ext1; rfl
  map_smul' _ _ := by ext1; rfl
  invFun f := ⟨f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end AlgebraicInstances

end VarLp

/-! ### Completeness, separability, and subsequence convergence of `VarLp` -/

section CompletenessAndSeparability

private lemma ennreal_le_one_add_rpow {y : ℝ≥0∞} {q : ℝ} (hq : 1 ≤ q) :
    y ≤ 1 + y ^ q := by
  rcases le_or_gt y 1 with hy | hy
  · exact hy.trans le_self_add
  · refine le_add_self.trans' ?_
    calc y = y ^ (1 : ℝ) := (ENNReal.rpow_one y).symm
      _ ≤ y ^ q := ENNReal.rpow_le_rpow_of_exponent_le hy.le hq

/-- Fast-Cauchy summability a.e. on `E`: if $\sum_k 2^{-k} < \infty$ controls
$\|h_k\|_{L^{p(\cdot)}(E)}$, then $\sum_k |h_k(x)| < \infty$ for
`volume.restrict E`-a.e. $x$. -/
lemma ae_summable_of_domLpNorm_lt (hp : IsDomExponent E p)
    {h : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ k, AEStronglyMeasurable (h k) (volume.restrict E))
    (hbd : ∀ k, domLpNorm p E (h k) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2))) :
    ∀ᵐ x ∂ (volume.restrict E), Summable (fun k ↦ h k x) := by
  set ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hh_div : ∀ k, AEStronglyMeasurable (fun x ↦ h k x / ε k) (volume.restrict E) := fun k ↦
    ((hh k).const_mul (ε k)⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
  have hmod : ∀ k, domModular p E (fun x ↦ h k x / ε k) ≤ 1 := by
    intro k
    rw [← domLpNorm_le_one_iff_domModular_le_one hp (hh_div k)]
    have hsm : domLpNorm p E (fun x ↦ h k x / ε k) =
        ENNReal.ofReal (ε k)⁻¹ * domLpNorm p E (h k) := by
      have hdiv : (fun x ↦ h k x / ε k) = (ε k)⁻¹ • h k := by
        ext x; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hdiv, domLpNorm_smul hp (ε k)⁻¹, abs_of_pos (inv_pos.mpr (hε_pos k))]
    rw [hsm]
    calc ENNReal.ofReal (ε k)⁻¹ * domLpNorm p E (h k)
        ≤ ENNReal.ofReal (ε k)⁻¹ * ENNReal.ofReal (ε k) := mul_le_mul_right (hbd k).le _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hε_pos k).le),
            inv_mul_cancel₀ (hε_pos k).ne', ENNReal.ofReal_one]
  have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
    hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  set S : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal |h k x / ε k| ^ (p x).toReal
  have hS_meas : ∀ k, AEMeasurable (S k) (volume.restrict (domFinSet p E)) := fun k ↦
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((hh_div k).mono_measure
        (Measure.restrict_mono domFinSet_subset le_rfl)).norm.aemeasurable).pow hpF.ennreal_toReal
  have hS_int : ∀ k, ∫⁻ x in domFinSet p E, S k x ≤ 1 := fun k ↦
    le_self_add.trans (hmod k)
  have hsum_eps_lt : (∑' k : ℕ, ENNReal.ofReal (ε k)) < ⊤ := by
    have hsumm : Summable ε :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
        (fun a b (hab : a + 2 = b + 2) ↦ by omega)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hε_pos k).le) hsumm]
    exact ENNReal.ofReal_lt_top
  have hton_lt : ∫⁻ x in domFinSet p E, (∑' k : ℕ, ENNReal.ofReal (ε k) * S k x) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hS_meas k).const_mul (ENNReal.ofReal (ε k))]
    calc (∑' k : ℕ, ∫⁻ x in domFinSet p E, ENNReal.ofReal (ε k) * S k x)
        = ∑' k : ℕ, ENNReal.ofReal (ε k) * ∫⁻ x in domFinSet p E, S k x := by
          congr 1; ext k; exact lintegral_const_mul'' (ENNReal.ofReal (ε k)) (hS_meas k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (ε k) * 1 := by
          gcongr with k; exact hS_int k
      _ < ⊤ := by simpa using hsum_eps_lt
  have hcoe_norm : ∀ k x, (‖h k x‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (ε k) * ENNReal.ofReal |h k x / ε k| := by
    intro k x
    have h1 : (‖h k x‖₊ : ℝ≥0∞) = ENNReal.ofReal |h k x| := by
      rw [← Real.eNorm_eq_ofReal_abs]
      rfl
    rw [h1, ← ENNReal.ofReal_mul (hε_pos k).le]
    congr 1
    rw [abs_div, abs_of_pos (hε_pos k), mul_div_cancel₀ _ (hε_pos k).ne']
  have hF_ae : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), Summable (fun k ↦ h k x) := by
    have hp1F : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), 1 ≤ p x :=
      hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k ↦
      (hS_meas k).const_mul (ENNReal.ofReal (ε k))) hton_lt.ne, hp1F,
      ae_lt_top_domFinSet hp.1] with x htsum hpx hfin
    have hq : 1 ≤ (p x).toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hpx
    have htsum_norm : (∑' k : ℕ, (‖h k x‖₊ : ℝ≥0∞)) < ⊤ := by
      have hle : (∑' k : ℕ, (‖h k x‖₊ : ℝ≥0∞)) ≤
          (∑' k : ℕ, ENNReal.ofReal (ε k)) + (∑' k : ℕ, ENNReal.ofReal (ε k) * S k x) := by
        rw [← tsum_add]
        refine tsum_le_tsum fun k ↦ ?_
        rw [hcoe_norm k x, ← mul_one_add]
        exact mul_le_mul_right (ennreal_le_one_add_rpow hq) _
      exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hsum_eps_lt, htsum⟩)
    exact summable_norm_iff.mp
      (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_norm.ne))
  have hI_ae : ∀ᵐ x ∂ (volume.restrict (domInfSet p E)), Summable (fun k ↦ h k x) := by
    have hI_k : ∀ k : ℕ, ∀ᵐ x ∂ (volume.restrict (domInfSet p E)),
        ENNReal.ofReal |h k x / ε k| ≤ 1 := fun k ↦
      (ENNReal.ae_le_essSup _).mono fun _ hx ↦ hx.trans (le_add_self.trans (hmod k))
    filter_upwards [ae_all_iff.mpr hI_k] with x hx
    have htsum_norm : (∑' k : ℕ, (‖h k x‖₊ : ℝ≥0∞)) < ⊤ := by
      refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_) hsum_eps_lt
      rw [hcoe_norm k x]
      exact (mul_le_mul_right (hx k) _).trans_eq (mul_one _)
    exact summable_norm_iff.mp
      (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_norm.ne))
  exact (ae_domFinSet_and_domInfSet hp.1).mpr ⟨hF_ae, hI_ae⟩

noncomputable instance instCompleteSpaceVarLp [hp : Fact (IsDomExponent E p)] :
    CompleteSpace (VarLp p E) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun N ↦ (1 / 2 : ℝ) ^ (N + 2)) (fun N ↦ by positivity) fun u hu ↦ ?_
  have hbd : ∀ k : ℕ, domLpNorm p E (fun x ↦ u (k + 1) x - u k x) <
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
    intro k
    have hdist : dist (u (k + 1)) (u k) < (1 / 2 : ℝ) ^ (k + 2) := hu k (k + 1) k (by omega) le_rfl
    have hlt_top : domLpNorm p E (fun x ↦ u (k + 1) x - u k x) < ⊤ :=
      (domLpNorm_congr_ae (VarLp.coeFn_sub (u (k + 1)) (u k))).symm.trans_lt
        (u (k + 1) - u k).domLpNorm_lt_top
    have hnorm : domLpNorm p E (fun x ↦ u (k + 1) x - u k x) =
        ENNReal.ofReal (dist (u (k + 1)) (u k)) := by
      have hdist_eq : dist (u (k + 1)) (u k) =
          (domLpNorm p E (fun x ↦ u (k + 1) x - u k x)).toReal :=
        VarLp.dist_def (u (k + 1)) (u k)
      rw [hdist_eq, ENNReal.ofReal_toReal hlt_top.ne]
    rw [hnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdist
  have hsumm : ∀ᵐ x ∂ (volume.restrict E), Summable (fun k ↦ u (k + 1) x - u k x) :=
    ae_summable_of_domLpNorm_lt hp.out
      (fun k ↦ (u (k + 1)).aestronglyMeasurable.sub (u k).aestronglyMeasurable) hbd
  set f_lim : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ u 0 x + ∑' k : ℕ, (u (k + 1) x - u k x)
  have hae_tendsto : ∀ᵐ x ∂ (volume.restrict E), Tendsto (fun m ↦ u m x) atTop (𝓝 (f_lim x)) := by
    filter_upwards [hsumm] with x hx
    have hsum_eq : (fun m ↦ u m x) =
        fun m ↦ u 0 x + ∑ k ∈ Finset.range m, (u (k + 1) x - u k x) := by
      ext m
      rw [Finset.sum_range_sub (fun k ↦ u k x) m]
      ring
    rw [hsum_eq]
    exact tendsto_const_nhds.add hx.hasSum.tendsto_sum_nat
  have hf_meas : AEStronglyMeasurable f_lim (volume.restrict E) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (u m).aestronglyMeasurable) hae_tendsto
  have htail_bound : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      domModular p E (fun x ↦ (f_lim x - u N x) / ε) ≤
        atTop.liminf (fun m ↦ domModular p E (fun x ↦ (u m x - u N x) / ε)) := by
    intro N ε _
    refine domModular_liminf_le hp.out (fun m ↦ ?_) ?_
    · exact (((u m).aestronglyMeasurable.sub (u N).aestronglyMeasurable).const_mul ε⁻¹).congr
        (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
    · filter_upwards [hae_tendsto] with x hx
      exact (hx.sub tendsto_const_nhds).div_const ε
  have h_lim_norm_le : ∀ N : ℕ, domLpNorm p E (fun x ↦ f_lim x - u N x) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 2)) := by
    intro N
    set r : ℝ := (1 / 2 : ℝ) ^ (N + 2)
    have hr : 0 < r := by positivity
    refine domLpNorm_le_of_domModular_le_one hr ?_
    refine (htail_bound N r hr).trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hb
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hb
    have hmN : N ≤ max m₀ N := le_max_right m₀ N
    refine (hm₀ (max m₀ N) (le_max_left m₀ N)).trans ?_
    set m := max m₀ N
    have hm_meas : AEStronglyMeasurable (fun x ↦ (u m x - u N x) / r) (volume.restrict E) :=
      (((u m).aestronglyMeasurable.sub (u N).aestronglyMeasurable).const_mul r⁻¹).congr
        (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
    rw [← domLpNorm_le_one_iff_domModular_le_one hp.out hm_meas]
    have hdiv : (fun x ↦ (u m x - u N x) / r) = r⁻¹ • (fun x ↦ u m x - u N x) := by
      ext x; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hdiv, domLpNorm_smul hp.out r⁻¹, abs_of_pos (inv_pos.mpr hr)]
    have hdist_le : domLpNorm p E (fun x ↦ u m x - u N x) ≤ ENNReal.ofReal r := by
      have h_ed : domLpNorm p E (fun x ↦ u m x - u N x) = edist (u m) (u N) :=
        (VarLp.edist_def (u m) (u N)).symm
      rw [h_ed, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hu N m N hmN le_rfl).le
    calc ENNReal.ofReal r⁻¹ * domLpNorm p E (fun x ↦ u m x - u N x)
        ≤ ENNReal.ofReal r⁻¹ * ENNReal.ofReal r := mul_le_mul_right hdist_le _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne',
            ENNReal.ofReal_one]
  have hf_lt_top : domLpNorm p E f_lim < ⊤ := by
    have hae_split : f_lim =ᵐ[volume.restrict E] (fun x ↦ f_lim x - u 0 x) + u 0 :=
      ae_of_all _ fun x ↦ by simp
    rw [domLpNorm_congr_ae hae_split]
    exact (domLpNorm_add_le hp.out (hf_meas.sub (u 0).aestronglyMeasurable)
      (u 0).aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.mpr
        ⟨(h_lim_norm_le 0).trans_lt ENNReal.ofReal_lt_top, (u 0).domLpNorm_lt_top⟩)
  set F : VarLp p E := VarLp.ofFun f_lim ⟨hf_meas, hf_lt_top⟩
  refine ⟨F, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hdist_m : dist (u m) F ≤ (1 / 2 : ℝ) ^ (m + 2) := by
    rw [VarLp.dist_def]
    have hae_sub : (fun x ↦ u m x - F x) =ᵐ[volume.restrict E]
        fun x ↦ -(f_lim x - u m x) := by
      filter_upwards [VarLp.coeFn_ofFun f_lim ⟨hf_meas, hf_lt_top⟩] with x hx
      rw [hx]
      ring
    have hle_enn : domLpNorm p E (fun x ↦ u m x - F x) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) := by
      calc domLpNorm p E (fun x ↦ u m x - F x)
          = domLpNorm p E (fun x ↦ -(f_lim x - u m x)) := domLpNorm_congr_ae hae_sub
        _ = domLpNorm p E (fun x ↦ f_lim x - u m x) := domLpNorm_neg _
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) := h_lim_norm_le m
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hpow_le : (1 / 2 : ℝ) ^ (m + 2) < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : N ≤ m + 2)).trans_lt hN
  exact hdist_m.trans_lt hpow_le

/-- Completeness of `VarLp p E` from a `Fact (IsDomExponent E p)` instance. -/
theorem completeSpace_varLp [hp : Fact (IsDomExponent E p)] : CompleteSpace (VarLp p E) :=
  instCompleteSpaceVarLp

/-- Helper: finiteness of `domModular p E (fun x ↦ f x / c)` when `domEssSup p E < ⊤`
and `c > 0`. -/
lemma domModular_div_lt_top_of_domEssSup_lt_top (hp : IsDomExponent E p)
    (hsup : domEssSup p E < ⊤) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict E)) (hfin : domLpNorm p E f < ⊤)
    {c : ℝ} (hc : 0 < c) :
    domModular p E (fun x ↦ f x / c) < ⊤ := by
  have hex : ∃ η : ℝ, 0 < η ∧ domModular p E (fun x ↦ f x / η) ≤ 1 := by
    rcases eq_or_lt_of_le (bot_le : 0 ≤ domLpNorm p E f) with h0 | hpos
    · refine ⟨1, one_pos, ?_⟩
      have hae : (fun x ↦ f x / (1 : ℝ)) =ᵐ[volume.restrict E] 0 := by
        simpa using (domLpNorm_eq_zero_iff hp hf).mp h0.symm
      rw [domModular_congr_ae hae, domModular_zero hp]
      exact zero_le_one
    · exact ⟨(domLpNorm p E f).toReal, ENNReal.toReal_pos hpos.ne' hfin.ne,
        domModular_div_norm_le_one hp hf hpos hfin⟩
  obtain ⟨η, hη0, hmod⟩ := hex
  set M : ℝ := max 1 (domEssSup p E).toReal
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  set K : ℝ := max 1 (η / c)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.1 hsup]
  have hp1F : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), 1 ≤ p x :=
    hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
  have hpsupF : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), (p x).toReal ≤ M :=
    (ae_toReal_le_domEssSup hsup).filter_mono
      (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)) |>.mono
      fun _ hx ↦ hx.trans (le_max_right 1 _)
  have hae_le : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)),
      ENNReal.ofReal |f x / c| ^ (p x).toReal ≤
        ENNReal.ofReal (K ^ M) * ENNReal.ofReal |f x / η| ^ (p x).toReal := by
    filter_upwards [hp1F, hpsupF, ae_lt_top_domFinSet hp.1] with x _ hxM _
    have hq0 : 0 ≤ (p x).toReal := ENNReal.toReal_nonneg
    have hdiv_eq : |f x / c| = (η / c) * |f x / η| := by
      rw [abs_div (f x) c, abs_of_pos hc, abs_div (f x) η, abs_of_pos hη0]
      calc |f x| / c
          = (|f x| / c) * (η / η) := by rw [div_self hη0.ne', mul_one]
        _ = (η / c) * (|f x| / η) := by ring
    have hle_mul : ENNReal.ofReal |f x / c| ≤ ENNReal.ofReal K * ENNReal.ofReal |f x / η| := by
      rw [hdiv_eq, ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right 1 _) (abs_nonneg _))
    calc ENNReal.ofReal |f x / c| ^ (p x).toReal
        ≤ (ENNReal.ofReal K * ENNReal.ofReal |f x / η|) ^ (p x).toReal :=
          ENNReal.rpow_le_rpow hle_mul hq0
      _ = ENNReal.ofReal K ^ (p x).toReal * ENNReal.ofReal |f x / η| ^ (p x).toReal :=
          ENNReal.mul_rpow_of_nonneg _ _ hq0
      _ = ENNReal.ofReal (K ^ (p x).toReal) * ENNReal.ofReal |f x / η| ^ (p x).toReal := by
          rw [ENNReal.ofReal_rpow_of_nonneg hK0 hq0]
      _ ≤ ENNReal.ofReal (K ^ M) * ENNReal.ofReal |f x / η| ^ (p x).toReal := by
          gcongr
  have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
    hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hfF : AEMeasurable (fun x ↦ ENNReal.ofReal |f x / η|) (volume.restrict (domFinSet p E)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf.const_mul η⁻¹).congr (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)).mono_measure
        (Measure.restrict_mono domFinSet_subset le_rfl)).norm.aemeasurable
  calc ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x / c| ^ (p x).toReal
      ≤ ∫⁻ x in domFinSet p E,
          ENNReal.ofReal (K ^ M) * ENNReal.ofReal |f x / η| ^ (p x).toReal :=
        lintegral_mono_ae hae_le
    _ = ENNReal.ofReal (K ^ M) *
          ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x / η| ^ (p x).toReal :=
        lintegral_const_mul'' _ (hfF.pow hpF.ennreal_toReal)
    _ ≤ ENNReal.ofReal (K ^ M) * 1 := by
        gcongr
        exact le_self_add.trans hmod
    _ < ⊤ := by simp

private lemma ennreal_rpow_le_of_le {t M q : ℝ} {y : ℝ≥0∞}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hq1 : 1 ≤ q) (hqM : q ≤ M) :
    y ^ q ≤ ENNReal.ofReal t + ENNReal.ofReal (t ^ (1 - M)) * y ^ M := by
  have hM0 : 0 < M := zero_lt_one.trans_le (hq1.trans hqM)
  have hq0 : 0 ≤ q := zero_le_one.trans hq1
  rcases le_or_gt y (ENNReal.ofReal t) with hy | hy
  · refine le_self_add.trans' ?_
    calc y ^ q ≤ (ENNReal.ofReal t) ^ q := ENNReal.rpow_le_rpow hy hq0
      _ = ENNReal.ofReal (t ^ q) := ENNReal.ofReal_rpow_of_nonneg ht0.le hq0
      _ ≤ ENNReal.ofReal t :=
          ENNReal.ofReal_le_ofReal (by simpa using Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hq1)
  · refine le_add_self.trans' ?_
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [ENNReal.top_rpow_of_pos hM0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht0 _)).ne']
      exact le_top
    have hy0 : 0 < y.toReal := ENNReal.toReal_pos (bot_le.trans_lt hy).ne' hy_top
    have hty : t < y.toReal := by
      rw [← ENNReal.ofReal_toReal hy_top] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff hy0).mp hy
    have h1 : 1 ≤ y.toReal / t := (one_le_div ht0).mpr hty.le
    have h2 : (y.toReal / t) ^ q ≤ (y.toReal / t) ^ M :=
      Real.rpow_le_rpow_of_exponent_le h1 hqM
    rw [Real.div_rpow hy0.le ht0.le, Real.div_rpow hy0.le ht0.le] at h2
    have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht0 q
    have htM_pos : 0 < t ^ M := Real.rpow_pos_of_pos ht0 M
    have h2' : y.toReal ^ q * t ^ M ≤ y.toReal ^ M * t ^ q :=
      (div_le_div_iff₀ htq_pos htM_pos).mp h2
    have h3 : y.toReal ^ q ≤ t ^ (q - M) * y.toReal ^ M := by
      rw [Real.rpow_sub ht0, div_mul_eq_mul_div, le_div_iff₀ htM_pos]
      linarith
    have h4 : t ^ (q - M) ≤ t ^ (1 - M) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (sub_le_sub_right hq1 M)
    have h5 : y.toReal ^ q ≤ t ^ (1 - M) * y.toReal ^ M :=
      h3.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hy0.le M))
    rw [← ENNReal.ofReal_toReal hy_top, ENNReal.ofReal_rpow_of_nonneg hy0.le hq0,
      ENNReal.ofReal_rpow_of_nonneg hy0.le hM0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)]
    exact ENNReal.ofReal_le_ofReal h5

/-- Separability of `VarLp p E` whenever `domEssSup p E < ⊤`. -/
theorem separableSpace_varLp [hp : Fact (IsDomExponent E p)] (hsup : domEssSup p E < ⊤) :
    TopologicalSpace.SeparableSpace (VarLp p E) := by
  set M : ℝ := max 1 (domEssSup p E).toReal
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  set q_M : ℝ≥0∞ := ENNReal.ofReal M
  have hqM1 : 1 ≤ q_M := ENNReal.one_le_ofReal.mpr hM1
  have : Fact (1 ≤ q_M) := ⟨hqM1⟩
  have hqM0 : q_M ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  have hqMtop : q_M ≠ ⊤ := ENNReal.ofReal_ne_top
  let B : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun N ↦ Metric.ball 0 (N + 1)
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun N ↦ (volume.restrict E).restrict (B N)
  have hμ_fin : ∀ N, IsFiniteMeasure (μ N) := fun N ↦
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact (Measure.restrict_apply_le E (B N)).trans_lt measure_ball_lt_top⟩
  let t : ℕ → ℝ := fun N ↦ min 1 (1 / (2 * ((μ N Set.univ).toReal + 1)))
  have ht0 : ∀ N, 0 < t N := fun N ↦ lt_min one_pos (by positivity)
  have ht1 : ∀ N, t N ≤ 1 := fun N ↦ min_le_left _ _
  have htV : ∀ N, t N * (μ N Set.univ).toReal ≤ 1 / 2 := fun N ↦ by
    set s : ℝ := (μ N Set.univ).toReal + 1
    have hs : 0 < s := by positivity
    calc t N * (μ N Set.univ).toReal
        ≤ (1 / (2 * s)) * (μ N Set.univ).toReal :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg
      _ ≤ (1 / (2 * s)) * s := by gcongr; dsimp only [s]; linarith
      _ = 1 / 2 := by
          rw [one_div, mul_inv_rev, mul_right_comm s⁻¹ 2⁻¹ s, inv_mul_cancel₀ hs.ne',
            one_mul, one_div]
  let K : ℕ → ℝ := fun N ↦ (2 * t N ^ (1 - M)) ^ (1 / M)
  have hK0 : ∀ N, 0 < K N := fun N ↦ Real.rpow_pos_of_pos (mul_pos two_pos
    (Real.rpow_pos_of_pos (ht0 N) _)) _
  have hKM : ∀ N, K N ^ M = 2 * t N ^ (1 - M) := fun N ↦ by
    dsimp only [K]
    rw [← Real.rpow_mul (mul_pos two_pos (Real.rpow_pos_of_pos (ht0 N) _)).le,
      one_div_mul_cancel hM0.ne', Real.rpow_one]
  have h_ind_meas : ∀ (N : ℕ) (u : Lp ℝ q_M (μ N)),
      AEStronglyMeasurable ((B N).indicator u) (volume.restrict E) := by
    intro N u
    have hae_u := Lp.aestronglyMeasurable u
    refine (hae_u.stronglyMeasurable_mk.measurable.indicator (s := B N)
      measurableSet_ball).aestronglyMeasurable.congr ?_
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hae_u.ae_eq_mk.symm] with x hx
    by_cases hxB : x ∈ B N
    · simp [hxB, hx hxB]
    · simp [hxB]
  have h_ind_norm : ∀ (N : ℕ) (u : Lp ℝ q_M (μ N)),
      domLpNorm p E ((B N).indicator u) ≤ ENNReal.ofReal (K N * ‖u‖) := by
    intro N u
    rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu_pos
    · have hu_zero : u = 0 := norm_eq_zero.mp hu0.symm
      have hae_u : (u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ N] 0 := by
        rw [hu_zero]
        exact Lp.coeFn_zero ℝ q_M (μ N)
      have hae_ind :
          ((B N).indicator u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E] 0 := by
        filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hae_u] with x hx
        by_cases hxB : x ∈ B N
        · simp [hxB, hx hxB]
        · simp [hxB]
      rw [domLpNorm_congr_ae hae_ind, domLpNorm_zero hp.out]
      exact bot_le
    · set η : ℝ := K N * ‖u‖
      have hη0 : 0 < η := mul_pos (hK0 N) hu_pos
      refine domLpNorm_le_of_domModular_le_one hη0 ?_
      rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup]
      have hp1F : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), 1 ≤ p x :=
        hp.out.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
      have hpsupF : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), (p x).toReal ≤ M :=
        (ae_toReal_le_domEssSup hsup).filter_mono
          (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)) |>.mono
          fun _ hx ↦ hx.trans (le_max_right 1 _)
      have hae_eq_ind : (fun x ↦ ENNReal.ofReal |(B N).indicator u x / η| ^ (p x).toReal) =ᵐ[
          volume.restrict (domFinSet p E)]
          (B N).indicator (fun x ↦ ENNReal.ofReal |u x / η| ^ (p x).toReal) := by
        filter_upwards [hp1F, ae_lt_top_domFinSet hp.out.1] with x hx1 hfin_x
        have hqpos : 0 < (p x).toReal := zero_lt_one.trans_le
          (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin_x.ne).mpr hx1)
        by_cases hxB : x ∈ B N
        · simp [hxB]
        · simp [hxB, ENNReal.zero_rpow_of_pos hqpos]
      have hae_bound : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)),
          (B N).indicator (fun x ↦ ENNReal.ofReal |u x / η| ^ (p x).toReal) x ≤
            (B N).indicator (fun x ↦ ENNReal.ofReal (t N) +
              ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) x := by
        filter_upwards [hp1F, hpsupF, ae_lt_top_domFinSet hp.out.1] with x hx1 hxM hfin_x
        by_cases hxB : x ∈ B N
        · simp only [indicator_of_mem hxB]
          have hq1 : 1 ≤ (p x).toReal := by
            simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin_x.ne).mpr hx1
          exact ennreal_rpow_le_of_le (ht0 N) (ht1 N) hq1 hxM
        · simp [hxB]
      have h_le_μN : (∫⁻ x in domFinSet p E, (B N).indicator (fun x ↦ ENNReal.ofReal (t N) +
          ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) x) ≤
          ∫⁻ x, (ENNReal.ofReal (t N) +
            ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) ∂ (μ N) := by
        rw [lintegral_indicator measurableSet_ball]
        exact lintegral_mono' (Measure.restrict_mono le_rfl
          (Measure.restrict_mono domFinSet_subset le_rfl)) le_rfl
      have hu_meas : AEMeasurable (fun x ↦ ENNReal.ofReal |u x / η| ^ M) (μ N) :=
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (((Lp.aestronglyMeasurable u).const_mul η⁻¹).congr
            (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)).norm.aemeasurable).pow_const M
      have hu_int : (∫⁻ x, ENNReal.ofReal |u x / η| ^ M ∂ (μ N)) =
          ENNReal.ofReal ((‖u‖ / η) ^ M) := by
        have hdiv : ∀ x, ENNReal.ofReal |u x / η| ^ M =
            ENNReal.ofReal (η⁻¹ ^ M) * ‖u x‖ₑ ^ M := fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hη0, div_eq_inv_mul,
            ENNReal.ofReal_mul (inv_nonneg.mpr hη0.le),
            ENNReal.mul_rpow_of_nonneg _ _ hM0.le,
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hη0.le) hM0.le]
        simp_rw [hdiv]
        rw [lintegral_const_mul'' _ ((Lp.aestronglyMeasurable u).eNorm.pow_const M)]
        have hel : (∫⁻ x, ‖u x‖ₑ ^ M ∂ (μ N)) = (eLpNorm u q_M (μ N)) ^ M := by
          have hqM_toReal : q_M.toReal = M := ENNReal.toReal_ofReal hM0.le
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqM0 hqMtop (Lp.aestronglyMeasurable u),
            hqM_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hM0.ne', ENNReal.rpow_one]
        rw [hel, ← Lp.eNorm_def u, ← eNorm_norm u, Real.eNorm_eq_ofReal_abs, abs_of_pos hu_pos,
          ENNReal.ofReal_rpow_of_nonneg hu_pos.le hM0.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hη0.le) M),
          ← Real.mul_rpow (inv_nonneg.mpr hη0.le) hu_pos.le, inv_mul_eq_div]
      have h_add_μN : (∫⁻ x, (ENNReal.ofReal (t N) +
          ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) ∂ (μ N)) =
          ENNReal.ofReal (t N * (μ N Set.univ).toReal) +
            ENNReal.ofReal (t N ^ (1 - M) * (‖u‖ / η) ^ M) := by
        have hμ_eq : μ N Set.univ = ENNReal.ofReal ((μ N Set.univ).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top (μ N) Set.univ)).symm
        rw [lintegral_add_left' aemeasurable_const _, lintegral_const,
          lintegral_const_mul'' _ hu_meas, hu_int]
        nth_rw 1 [hμ_eq]
        rw [← ENNReal.ofReal_mul (ht0 N).le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (ht0 N).le _)]
      calc (∫⁻ x in domFinSet p E, ENNReal.ofReal |(B N).indicator u x / η| ^ (p x).toReal)
          ≤ ∫⁻ x in domFinSet p E, (B N).indicator (fun x ↦ ENNReal.ofReal (t N) +
              ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) x :=
            (lintegral_congr_ae hae_eq_ind).trans_le (lintegral_mono_ae hae_bound)
        _ ≤ ∫⁻ x, (ENNReal.ofReal (t N) +
              ENNReal.ofReal (t N ^ (1 - M)) * ENNReal.ofReal |u x / η| ^ M) ∂ (μ N) := h_le_μN
        _ = ENNReal.ofReal (t N * (μ N Set.univ).toReal) +
              ENNReal.ofReal (t N ^ (1 - M) * (‖u‖ / η) ^ M) := h_add_μN
        _ ≤ ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
            gcongr
            · exact htV N
            · have h_eq : t N ^ (1 - M) * (‖u‖ / η) ^ M = 1 / 2 := by
                have h1 : ‖u‖ / η = (K N)⁻¹ := by
                  dsimp only [η]
                  rw [mul_comm (K N) ‖u‖, div_mul_cancel_left₀ hu_pos.ne']
                have h2 : ((K N)⁻¹) ^ M = (K N ^ M)⁻¹ := Real.inv_rpow (hK0 N).le M
                rw [h1, h2, hKM N, mul_inv_rev, ← mul_assoc,
                  mul_inv_cancel₀ (Real.rpow_pos_of_pos (ht0 N) _).ne', one_mul, one_div]
              exact h_eq.le
        _ = 1 := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  let toVarLpCLM : ∀ N : ℕ, Lp ℝ q_M (μ N) →L[ℝ] VarLp p E := fun N ↦
    LinearMap.mkContinuous
      { toFun := fun u ↦ VarLp.ofFun ((B N).indicator u)
          ⟨h_ind_meas N u, (h_ind_norm N u).trans_lt ENNReal.ofReal_lt_top⟩
        map_add' := fun u v ↦ by
          refine VarLp.ext_ae ?_
          have hae_uv : (B N).indicator (fun x ↦ (u + v : Lp ℝ q_M (μ N)) x) =ᵐ[
              volume.restrict E] fun x ↦ (B N).indicator u x + (B N).indicator v x := by
            filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (Lp.coeFn_add u v)] with x hx
            by_cases hxB : x ∈ B N
            · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, Set.indicator_of_mem hxB]
              exact hx hxB
            · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB,
                Set.indicator_of_notMem hxB, add_zero]
          exact (VarLp.coeFn_ofFun _ _).trans (hae_uv.trans
            ((VarLp.coeFn_ofFun _ _).add (VarLp.coeFn_ofFun _ _)).symm |>.trans
            (VarLp.coeFn_add _ _).symm)
        map_smul' := fun c u ↦ by
          refine VarLp.ext_ae ?_
          have hae_cu : (B N).indicator (fun x ↦ (c • u : Lp ℝ q_M (μ N)) x) =ᵐ[
              volume.restrict E] fun x ↦ c * (B N).indicator u x := by
            filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (Lp.coeFn_smul c u)]
              with x hx
            by_cases hxB : x ∈ B N
            · simp [hxB, hx hxB]
            · simp [hxB]
          exact (VarLp.coeFn_ofFun _ _).trans (hae_cu.trans
            (((VarLp.coeFn_ofFun _ _).const_smul c).symm.trans (VarLp.coeFn_smul c _).symm)) }
      (K N) fun u ↦ by
        erw [VarLp.norm_ofFun]
        · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h_ind_norm N u)).trans_eq
            (ENNReal.toReal_ofReal (mul_nonneg (hK0 N).le (norm_nonneg u)))
        · exact ⟨h_ind_meas N u, (h_ind_norm N u).trans_lt ENNReal.ofReal_lt_top⟩
  have h_dense_range : ∀ (f : VarLp p E) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∃ u : Lp ℝ q_M (μ N), ‖f - toVarLpCLM N u‖ ≤ ε := by
    intro f ε hε
    let f_trunc : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N ↦
      (B N).indicator (fun x ↦ max (-N : ℝ) (min (N : ℝ) (f x)))
    have hf_trunc_meas : ∀ N, AEStronglyMeasurable (f_trunc N) (volume.restrict E) := fun N ↦
      ((continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        f.aestronglyMeasurable).indicator measurableSet_ball
    have hf_memLp : ∀ N, MemLp (f_trunc N) q_M (μ N) := fun N ↦ by
      have := hμ_fin N
      refine MemLp.of_bound ((hf_trunc_meas N).mono_measure Measure.restrict_le_self) N
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      by_cases hxB : x ∈ B N
      · simp only [f_trunc, indicator_of_mem hxB, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · simp [f_trunc, hxB]
    have h_abs_le : ∀ N x, |f x - f_trunc N x| ≤ |f x| := by
      intro N x
      by_cases hxB : x ∈ B N
      · simp only [f_trunc, indicator_of_mem hxB]
        rcases le_total (f x) (-N : ℝ) with h1 | h1
        · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1,
            abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (h1.trans (by linarith))]
          linarith
        · rw [max_eq_right (le_min (by linarith) h1)]
          rcases le_total (f x) N with h2 | h2
          · rw [min_eq_right h2, sub_self, abs_zero]
            exact abs_nonneg _
          · rw [min_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (by linarith)]
            linarith
      · simp [f_trunc, hxB]
    have hp1F : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)), 1 ≤ p x :=
      hp.out.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
    have h_tendsto_ae : ∀ᵐ x ∂ (volume.restrict (domFinSet p E)),
        Tendsto (fun N ↦ ENNReal.ofReal |(f x - f_trunc N x) / ε| ^ (p x).toReal) atTop (𝓝 0) := by
      filter_upwards [hp1F, ae_lt_top_domFinSet hp.out.1] with x hx1 hfin_x
      have hqpos : 0 < (p x).toReal := zero_lt_one.trans_le
        (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin_x.ne).mpr hx1)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ‖x‖ |f x|)
      refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
      have hxB : x ∈ B N := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (le_max_left _ _).trans_lt (hN₀.trans_le (by exact_mod_cast (by omega : N₀ ≤ N + 1)))
      have hfx : |f x| ≤ N := (le_max_right _ _).trans (hN₀.le.trans (by exact_mod_cast hN))
      rw [abs_le] at hfx
      have htrunc : f_trunc N x = f x := by
        simp only [f_trunc, indicator_of_mem hxB, min_eq_right hfx.2, max_eq_right hfx.1]
      rw [htrunc, sub_self, zero_div, abs_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_pos hqpos]
    have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
      hp.out.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
    have hF_meas : ∀ N, AEMeasurable (fun x ↦ ENNReal.ofReal |(f x - f_trunc N x) / ε| ^
        (p x).toReal) (volume.restrict (domFinSet p E)) := fun N ↦
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((((f.aestronglyMeasurable.sub (hf_trunc_meas N)).const_mul ε⁻¹).congr
          (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)).mono_measure
          (Measure.restrict_mono domFinSet_subset le_rfl)).norm.aemeasurable).pow hpF.ennreal_toReal
    have h_bound : ∀ N, (fun x ↦ ENNReal.ofReal |(f x - f_trunc N x) / ε| ^ (p x).toReal) ≤ᵐ[
        volume.restrict (domFinSet p E)]
        fun x ↦ ENNReal.ofReal |f x / ε| ^ (p x).toReal := by
      refine fun N ↦ ae_of_all _ fun x ↦ ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_div, abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right (h_abs_le N x) hε.le
    have h_fin : ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x / ε| ^ (p x).toReal ≠ ⊤ := by
      have hlt := domModular_div_lt_top_of_domEssSup_lt_top hp.out hsup
        f.aestronglyMeasurable f.domLpNorm_lt_top hε
      rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup] at hlt
      exact hlt.ne
    have h_tendsto_mod : Tendsto (fun N ↦ domModular p E (fun x ↦ (f x - f_trunc N x) / ε))
        atTop (𝓝 0) := by
      simp_rw [domModular_eq_lintegral_of_domEssSup_lt_top hp.out.1 hsup]
      simpa using tendsto_lintegral_of_dominated_convergence'
        (fun x ↦ ENNReal.ofReal |f x / ε| ^ (p x).toReal) hF_meas h_bound h_fin h_tendsto_ae
    obtain ⟨N, hN_lt⟩ :=
      (h_tendsto_mod.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
    have hN_le : domModular p E (fun x ↦ (f x - f_trunc N x) / ε) ≤ 1 := hN_lt.le
    set u : Lp ℝ q_M (μ N) := (hf_memLp N).toLp (f_trunc N)
    refine ⟨N, u, ?_⟩
    have hae_u : (toVarLpCLM N u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E]
        f_trunc N := by
      refine (VarLp.coeFn_ofFun ((B N).indicator u)
        ⟨h_ind_meas N u, (h_ind_norm N u).trans_lt ENNReal.ofReal_lt_top⟩).trans ?_
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp (hf_memLp N).coeFn_toLp]
        with x hx
      by_cases hxB : x ∈ B N
      · rw [Set.indicator_of_mem hxB]
        exact hx hxB
      · rw [Set.indicator_of_notMem hxB]
        dsimp only [f_trunc]
        rw [Set.indicator_of_notMem hxB]
    have hle_enn : domLpNorm p E (f - toVarLpCLM N u) ≤ ENNReal.ofReal ε := by
      have hae_sub : (f - toVarLpCLM N u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict E]
          fun x ↦ f x - f_trunc N x :=
        Filter.EventuallyEq.rfl.sub hae_u
      rw [domLpNorm_congr_ae hae_sub]
      exact domLpNorm_le_of_domModular_le_one hε hN_le
    rw [VarLp.norm_def, domLpNorm_congr_ae (VarLp.coeFn_sub f (toVarLpCLM N u))]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq (ENNReal.toReal_ofReal hε.le)
  have : Fact (q_M ≠ ⊤) := ⟨hqMtop⟩
  have h_sep : ∀ N : ℕ, ∃ D : Set (Lp ℝ q_M (μ N)), D.Countable ∧ Dense D := by
    intro N
    have : IsFiniteMeasure (μ N) := hμ_fin N
    exact TopologicalSpace.exists_countable_dense (Lp ℝ q_M (μ N))
  let D : ∀ N : ℕ, Set (Lp ℝ q_M (μ N)) := fun N ↦ Classical.choose (h_sep N)
  have hD_count : ∀ N : ℕ, (D N).Countable := fun N ↦ (Classical.choose_spec (h_sep N)).1
  have hD_dense : ∀ N : ℕ, Dense (D N) := fun N ↦ (Classical.choose_spec (h_sep N)).2
  refine ⟨⟨⋃ N : ℕ, toVarLpCLM N '' D N,
    Set.countable_iUnion fun N ↦ (hD_count N).image _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨N, u, hu⟩ := h_dense_range f (ε / 2) (half_pos hε)
  have hK1 : 0 < K N + 1 := add_pos_of_pos_of_nonneg (hK0 N) zero_le_one
  obtain ⟨v, huv, hvD⟩ := Metric.dense_iff.mp (hD_dense N) u ((ε / 2) / (K N + 1)) (by positivity)
  refine ⟨toVarLpCLM N v, ?_, Set.mem_iUnion.mpr ⟨N, v, hvD, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖toVarLpCLM N v - f‖
      = ‖(f - toVarLpCLM N u) - toVarLpCLM N (v - u)‖ := by
          rw [map_sub, norm_sub_rev]; congr 1; abel
    _ ≤ ‖f - toVarLpCLM N u‖ + ‖toVarLpCLM N (v - u)‖ := norm_sub_le _ _
    _ ≤ ε / 2 + K N * ‖v - u‖ := add_le_add hu
          ((toVarLpCLM N).le_opNorm (v - u) |>.trans
            (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (hK0 N).le _)
              (norm_nonneg _)))
    _ < ε / 2 + (K N + 1) * ((ε / 2) / (K N + 1)) := by
          gcongr
          · linarith
          · exact dist_eq_norm v u ▸ Metric.mem_ball.mp huv
    _ = ε := by
        rw [mul_div_cancel₀ _ hK1.ne']
        ring

noncomputable instance instSeparableSpaceVarLp [hp : Fact (IsDomExponent E p)]
    [hsup : Fact (domEssSup p E < ⊤)] :
    TopologicalSpace.SeparableSpace (VarLp p E) :=
  separableSpace_varLp hsup.out

/-- Every norm-convergent sequence in `VarLp p E` admits a strictly increasing subsequence
converging `volume.restrict E`-almost everywhere to its limit. -/
theorem tendsto_ae_subseq_of_tendsto_varLp [hp : Fact (IsDomExponent E p)]
    {u : ℕ → VarLp p E} {g : VarLp p E} (hu : Tendsto u atTop (𝓝 g)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂ (volume.restrict E), Tendsto (fun k ↦ u (φ k) x) atTop (𝓝 (g x)) := by
  have hex : ∀ (k : ℕ) (m : ℕ), ∃ N > m, dist (u N) g < (1 / 2 : ℝ) ^ (k + 3) := by
    intro k m
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hu ((1 / 2 : ℝ) ^ (k + 3)) (by positivity)
    exact ⟨max (m + 1) N₀, Nat.lt_of_succ_le (le_max_left _ _), hN₀ _ (le_max_right _ _)⟩
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, dist (u (φ k)) g < (1 / 2 : ℝ) ^ (k + 3) := by
    refine ⟨Nat.rec (Classical.choose (hex 0 0))
      (fun k prev ↦ Classical.choose (hex (k + 1) prev)),
      strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hex (k + 1) _)).1, fun k ↦ ?_⟩
    cases k with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ k => exact (Classical.choose_spec (hex (k + 1) _)).2
  obtain ⟨φ, _, hφ_dist⟩ := hsub
  have hbd : ∀ k : ℕ, domLpNorm p E (fun x ↦ u (φ (k + 1)) x - u (φ k) x) <
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
    intro k
    have hlt_top : domLpNorm p E (fun x ↦ u (φ (k + 1)) x - u (φ k) x) < ⊤ :=
      (domLpNorm_congr_ae (VarLp.coeFn_sub (u (φ (k + 1))) (u (φ k)))).symm.trans_lt
        (u (φ (k + 1)) - u (φ k)).domLpNorm_lt_top
    have hnorm : domLpNorm p E (fun x ↦ u (φ (k + 1)) x - u (φ k) x) =
        ENNReal.ofReal (dist (u (φ (k + 1))) (u (φ k))) := by
      have hdist_eq : dist (u (φ (k + 1))) (u (φ k)) =
          (domLpNorm p E (fun x ↦ u (φ (k + 1)) x - u (φ k) x)).toReal :=
        VarLp.dist_def (u (φ (k + 1))) (u (φ k))
      rw [hdist_eq, ENNReal.ofReal_toReal hlt_top.ne]
    have hdist_lt : dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ (k + 2) := by
      have h1 : dist (u (φ (k + 1))) g < (1 / 2 : ℝ) ^ (k + 4) := hφ_dist (k + 1)
      have h2 : dist (u (φ k)) g < (1 / 2 : ℝ) ^ (k + 3) := hφ_dist k
      have htri : dist (u (φ (k + 1))) (u (φ k)) ≤
          dist (u (φ (k + 1))) g + dist (u (φ k)) g := dist_triangle_right _ _ _
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
      have h_eq : (1 / 2 : ℝ) ^ (k + 4) + (1 / 2 : ℝ) ^ (k + 3) =
          (1 / 2 : ℝ) ^ (k + 2) * (1 / 4 + 1 / 2) := by ring
      linarith
    rw [hnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdist_lt
  have hsumm : ∀ᵐ x ∂ (volume.restrict E), Summable (fun k ↦ u (φ (k + 1)) x - u (φ k) x) :=
    ae_summable_of_domLpNorm_lt hp.out
      (fun k ↦ (u (φ (k + 1))).aestronglyMeasurable.sub (u (φ k)).aestronglyMeasurable) hbd
  set g_lim : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ u (φ 0) x + ∑' k : ℕ, (u (φ (k + 1)) x - u (φ k) x)
  have hae_lim : ∀ᵐ x ∂ (volume.restrict E),
      Tendsto (fun m ↦ u (φ m) x) atTop (𝓝 (g_lim x)) := by
    filter_upwards [hsumm] with x hx
    have hsum_eq : (fun m ↦ u (φ m) x) =
        fun m ↦ u (φ 0) x + ∑ k ∈ Finset.range m, (u (φ (k + 1)) x - u (φ k) x) := by
      ext m
      rw [Finset.sum_range_sub (fun k ↦ u (φ k) x) m]
      ring
    rw [hsum_eq]
    exact tendsto_const_nhds.add hx.hasSum.tendsto_sum_nat
  have hg_lim_meas : AEStronglyMeasurable g_lim (volume.restrict E) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (u (φ m)).aestronglyMeasurable) hae_lim
  have hnorm_zero : domLpNorm p E (fun x ↦ g_lim x - g x) = 0 := by
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add, ENNReal.coe_nnreal_eq]
    have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    refine domLpNorm_le_of_domModular_le_one hε_pos ?_
    have hfatou : domModular p E (fun x ↦ (g_lim x - g x) / ε) ≤
        atTop.liminf (fun m ↦ domModular p E (fun x ↦ (u (φ m) x - g x) / ε)) := by
      refine domModular_liminf_le hp.out (fun m ↦ ?_) ?_
      · exact (((u (φ m)).aestronglyMeasurable.sub g.aestronglyMeasurable).const_mul ε⁻¹).congr
          (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
      · filter_upwards [hae_lim] with x hx
        exact (hx.sub tendsto_const_nhds).div_const ε
    refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) ?_)
    intro b hb
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hb
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε_pos (by norm_num : (1 / 2 : ℝ) < 1)
    set m := max m₀ k₀
    refine (hm₀ m (le_max_left m₀ k₀)).trans ?_
    have hm_meas : AEStronglyMeasurable (fun x ↦ (u (φ m) x - g x) / ε) (volume.restrict E) :=
      (((u (φ m)).aestronglyMeasurable.sub g.aestronglyMeasurable).const_mul ε⁻¹).congr
        (ae_of_all _ fun _ ↦ (div_eq_inv_mul _ _).symm)
    rw [← domLpNorm_le_one_iff_domModular_le_one hp.out hm_meas]
    have hdiv : (fun x ↦ (u (φ m) x - g x) / ε) = (ε : ℝ)⁻¹ • (fun x ↦ u (φ m) x - g x) := by
      ext x; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hdiv, domLpNorm_smul hp.out (ε : ℝ)⁻¹, abs_of_pos (inv_pos.mpr hε_pos)]
    have hdist_m : dist (u (φ m)) g ≤ ε := by
      have h1 : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ k₀ :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      exact (hφ_dist m).le.trans (h1.trans hk₀.le)
    have hdist_le : domLpNorm p E (fun x ↦ u (φ m) x - g x) ≤ ENNReal.ofReal ε := by
      have h_ed : domLpNorm p E (fun x ↦ u (φ m) x - g x) = edist (u (φ m)) g :=
        (VarLp.edist_def (u (φ m)) g).symm
      rw [h_ed, edist_dist]
      exact ENNReal.ofReal_le_ofReal hdist_m
    calc ENNReal.ofReal (ε : ℝ)⁻¹ * domLpNorm p E (fun x ↦ u (φ m) x - g x)
        ≤ ENNReal.ofReal (ε : ℝ)⁻¹ * ENNReal.ofReal ε := mul_le_mul_right hdist_le _
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hε_pos.le), inv_mul_cancel₀ hε_pos.ne',
            ENNReal.ofReal_one]
  have hae_eq : (fun x ↦ g_lim x - g x) =ᵐ[volume.restrict E] 0 :=
    (domLpNorm_eq_zero_iff hp.out (hg_lim_meas.sub g.aestronglyMeasurable)).mp hnorm_zero
  refine ⟨φ, ‹StrictMono φ›, ?_⟩
  filter_upwards [hae_lim, hae_eq] with x hx_lim hx_eq
  have hgx : g_lim x = g x := sub_eq_zero.mp hx_eq
  exact hgx ▸ hx_lim

end CompletenessAndSeparability

end VarLpBanach

end MeasureTheory.VariableLebesgue
