module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Planar Anisotropic KP-II Energy Space

2D planar Kadomtsev--Petviashvili (KP-II) anisotropic Hilbert energy space `TauCeti.PlanarKPEnergy`
on `E₂ := EuclideanSpace ℝ (Fin 2)` (cf. Willem, *Minimax Theorems*, Chapter 7).

## Main declarations

* `TauCeti.kpTriple`, `TauCeti.memLp_kpTriple_of_hasCompactSupport`,
  `TauCeti.kpGeneratorSubmodule`, `TauCeti.PlanarKPEnergy`
* `TauCeti.PlanarKPEnergy.val`, `dx`, `antiderivDy`, `valCLM`, `dxCLM`, `antiderivDyCLM`,
  `val_injective`, `ext_val`
* `TauCeti.PlanarKPEnergy.ofCompactSupport`, `denseRange_ofCompactSupport`, `ofSchwartz`,
  `ofSchwartzCLM`, `denseRange_ofSchwartz`
* `TauCeti.PlanarKPEnergy.translate`, `weightedInner`, `weightedNormSq`, `weightedNormSq_equiv`
* `TauCeti.PlanarKPEnergy.integral_fourth_deriv_sub_dyy_of_weak_schwartz`,
  `integral_sub_laplacian_add_fourth_deriv_of_weak_schwartz`,
  `integral_sub_laplacian_add_fourth_deriv_of_weak_compactSupport`
* `TauCeti.PlanarKPEnergy.instNontrivial`, `TauCeti.PlanarKPEnergy.not_val_surjective`
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Laplacian LineDeriv NNReal Real
  SchwartzMap

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "F₃" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

section Generators

/-- The anisotropic KP-II differential triple `(∂_x g, ∂_{xx} g, ∂_y g)` of `g : E₂ → ℝ`. -/
def kpTriple (g : E₂ → ℝ) (z : E₂) : F₃ := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  ![fderiv ℝ g z e₀, fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀, fderiv ℝ g z e₁]

/-- Definitional unfolding lemma for `kpTriple`. -/
theorem kpTriple_def (g : E₂ → ℝ) (z : E₂) : kpTriple g z = (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![fderiv ℝ g z e₀, fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀, fderiv ℝ g z e₁] := by rfl

@[simp] theorem kpTriple_apply_zero (g : E₂ → ℝ) (z : E₂) :
    kpTriple g z 0 = fderiv ℝ g z e₀ := by simp [kpTriple_def]

@[simp] theorem kpTriple_apply_one (g : E₂ → ℝ) (z : E₂) :
    kpTriple g z 1 = fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀ := by simp [kpTriple_def]

@[simp] theorem kpTriple_apply_two (g : E₂ → ℝ) (z : E₂) :
    kpTriple g z 2 = fderiv ℝ g z e₁ := by simp [kpTriple_def]

private theorem hasCompactSupport_kpTriple {g : E₂ → ℝ} (hc : HasCompactSupport g) :
    HasCompactSupport (kpTriple g) := by
  have h0 := hc.fderiv_apply (𝕜 := ℝ) e₀; have h1 := h0.fderiv_apply (𝕜 := ℝ) e₀
  refine HasCompactSupport.of_support_subset_isCompact ((h0.isCompact.union h1.isCompact).union
    (hc.fderiv_apply (𝕜 := ℝ) e₁).isCompact) fun z hz ↦ ?_
  by_contra hn
  have h0z : fderiv ℝ g z e₀ = 0 := by_contra fun h ↦ hn (.inl (.inl (subset_tsupport _ h)))
  have h1z : fderiv ℝ (fun u ↦ fderiv ℝ g u e₀) z e₀ = 0 :=
    by_contra fun h ↦ hn (.inl (.inr (subset_tsupport _ h)))
  have h2z : fderiv ℝ g z e₁ = 0 := by_contra fun h ↦ hn (.inr (subset_tsupport _ h))
  apply Function.mem_support.mp hz; ext i; fin_cases i <;> simp [h0z, h1z, h2z]

private theorem continuous_kpTriple {g : E₂ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (kpTriple g) := by
  have hfd := hg.continuous_fderiv (by norm_num)
  have h0 : Continuous (fun z ↦ fderiv ℝ g z e₀) := hfd.clm_apply continuous_const
  have h1 : Continuous (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀) :=
    (((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiff_const (c := e₀))).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun z ↦ fderiv ℝ g z e₁) := hfd.clm_apply continuous_const
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> simpa using ‹_›

/-- For any `C²` compactly supported potential `g : E₂ → ℝ`, `kpTriple g` lies in `L²(E₂; F₃)`. -/
theorem memLp_kpTriple_of_hasCompactSupport {g : E₂ → ℝ} (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport g) : MemLp (kpTriple g) 2 (volume : Measure E₂) :=
  (continuous_kpTriple hg).memLp_of_hasCompactSupport (hasCompactSupport_kpTriple hc)

private abbrev kpGen (g : {g : E₂ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g}) :
    Lp F₃ 2 (volume : Measure E₂) :=
  (memLp_kpTriple_of_hasCompactSupport (g.property.1.of_le (by simp)) g.property.2).toLp
    (kpTriple g.val)

/-- Closed submodule of `Lp F₃ 2 volume` spanned by `kpTriple g` for `g ∈ C_c^∞(ℝ²)`. -/
def kpGeneratorSubmodule : ClosedSubmodule ℝ (Lp F₃ 2 (volume : Measure E₂)) :=
  ⟨(Submodule.span ℝ (Set.range kpGen)).topologicalClosure, Submodule.isClosed_topologicalClosure _⟩

end Generators

/-- The 2D planar KP-II anisotropic Hilbert energy space on `EuclideanSpace ℝ (Fin 2)`. -/
@[ext] structure PlanarKPEnergy where
  /-- The underlying `L²(ℝ²; ℝ³)` triple `(u, ∂_x u, ∂_x⁻¹ ∂_y u)`. -/
  toLp : Lp F₃ 2 (volume : Measure E₂)
  /-- Membership in the closed subspace spanned by compactly supported smooth potentials. -/
  mem_kpGeneratorSubmodule : toLp ∈ kpGeneratorSubmodule

namespace PlanarKPEnergy

section Algebraic

private abbrev projCLM (i : Fin 3) :
    Lp F₃ 2 (volume : Measure E₂) →L[ℝ] Lp ℝ 2 (volume : Measure E₂) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).compLpL 2 (volume : Measure E₂)

private theorem projCLM_coeFn (i : Fin 3) (f : Lp F₃ 2 (volume : Measure E₂)) :
    (projCLM i f : E₂ → ℝ) =ᵐ[volume] fun z ↦ f z i :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).coeFn_compLp f

/-- First component `u ∈ L²(ℝ²)` of `u : PlanarKPEnergy`. -/
def val (u : PlanarKPEnergy) : Lp ℝ 2 (volume : Measure E₂) := projCLM 0 u.toLp

/-- Second component `∂_x u ∈ L²(ℝ²)` of `u : PlanarKPEnergy`. -/
def dx (u : PlanarKPEnergy) : Lp ℝ 2 (volume : Measure E₂) := projCLM 1 u.toLp

/-- Third component `∂_x⁻¹ ∂_y u ∈ L²(ℝ²)` of `u : PlanarKPEnergy`. -/
def antiderivDy (u : PlanarKPEnergy) : Lp ℝ 2 (volume : Measure E₂) := projCLM 2 u.toLp

/-- Definitional unfolding lemma for `PlanarKPEnergy.val`. -/
theorem val_def (u : PlanarKPEnergy) :
    val u = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).compLp u.toLp := by rfl

/-- Definitional unfolding lemma for `PlanarKPEnergy.dx`. -/
theorem dx_def (u : PlanarKPEnergy) :
    dx u = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).compLp u.toLp := by rfl

/-- Definitional unfolding lemma for `PlanarKPEnergy.antiderivDy`. -/
theorem antiderivDy_def (u : PlanarKPEnergy) :
    antiderivDy u = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).compLp u.toLp := by rfl

instance : CoeFun PlanarKPEnergy (fun _ ↦ E₂ → ℝ) where coe u := u.val

@[simp] theorem coe_apply (u : PlanarKPEnergy) (z : E₂) : u z = u.val z := by rfl

/-- The inclusion `PlanarKPEnergy.toLp` into `Lp F₃ 2 volume` is injective. -/
theorem toLp_injective : Function.Injective PlanarKPEnergy.toLp := fun _ _ h ↦ PlanarKPEnergy.ext h

instance : Zero PlanarKPEnergy := ⟨⟨0, kpGeneratorSubmodule.zero_mem⟩⟩

instance : Add PlanarKPEnergy :=
    ⟨fun u v ↦ ⟨u.toLp +
      v.toLp, kpGeneratorSubmodule.add_mem u.mem_kpGeneratorSubmodule v.mem_kpGeneratorSubmodule⟩⟩

instance : Neg PlanarKPEnergy :=
    ⟨fun u ↦ ⟨-u.toLp, kpGeneratorSubmodule.neg_mem u.mem_kpGeneratorSubmodule⟩⟩

instance : Sub PlanarKPEnergy :=
    ⟨fun u v ↦ ⟨u.toLp -
      v.toLp, kpGeneratorSubmodule.sub_mem u.mem_kpGeneratorSubmodule v.mem_kpGeneratorSubmodule⟩⟩

instance : SMul ℝ PlanarKPEnergy :=
    ⟨fun c u ↦ ⟨c • u.toLp, kpGeneratorSubmodule.smul_mem c u.mem_kpGeneratorSubmodule⟩⟩

instance : SMul ℕ PlanarKPEnergy :=
  ⟨fun n u ↦ ⟨n • u.toLp,
    kpGeneratorSubmodule.toAddSubmonoid.nsmul_mem u.mem_kpGeneratorSubmodule n⟩⟩

instance : SMul ℤ PlanarKPEnergy :=
  ⟨fun n u ↦ ⟨n • u.toLp,
    kpGeneratorSubmodule.toAddSubgroup.zsmul_mem u.mem_kpGeneratorSubmodule n⟩⟩

@[simp] theorem toLp_zero : (0 : PlanarKPEnergy).toLp = 0 := by rfl

@[simp] theorem toLp_add (u v : PlanarKPEnergy) : (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp] theorem toLp_neg (u : PlanarKPEnergy) : (-u).toLp = -u.toLp := by rfl

@[simp] theorem toLp_sub (u v : PlanarKPEnergy) : (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp] theorem toLp_smul (c : ℝ) (u : PlanarKPEnergy) : (c • u).toLp = c • u.toLp := by rfl

@[simp] theorem val_zero : (0 : PlanarKPEnergy).val = 0 := map_zero (projCLM 0)

@[simp] theorem val_add (u v : PlanarKPEnergy) : (u + v).val = u.val + v.val := map_add _ _ _

@[simp] theorem val_neg (u : PlanarKPEnergy) : (-u).val = -u.val := map_neg (projCLM 0) _

@[simp] theorem val_sub (u v : PlanarKPEnergy) : (u - v).val = u.val - v.val := map_sub _ _ _

@[simp] theorem val_smul (c : ℝ) (u : PlanarKPEnergy) : (c • u).val = c • u.val := map_smul _ c _

@[simp] theorem dx_zero : (0 : PlanarKPEnergy).dx = 0 := map_zero (projCLM 1)

@[simp] theorem dx_add (u v : PlanarKPEnergy) : (u + v).dx = u.dx + v.dx := map_add (projCLM 1) _ _

@[simp] theorem dx_neg (u : PlanarKPEnergy) : (-u).dx = -u.dx := map_neg (projCLM 1) _

@[simp] theorem dx_sub (u v : PlanarKPEnergy) : (u - v).dx = u.dx - v.dx := map_sub (projCLM 1) _ _

@[simp] theorem dx_smul (c : ℝ) (u : PlanarKPEnergy) : (c • u).dx = c • u.dx := map_smul _ c _

@[simp] theorem antiderivDy_zero : (0 : PlanarKPEnergy).antiderivDy = 0 := map_zero (projCLM 2)

@[simp] theorem antiderivDy_add (u v : PlanarKPEnergy) :
    (u + v).antiderivDy = u.antiderivDy + v.antiderivDy := map_add (projCLM 2) _ _

@[simp] theorem antiderivDy_neg (u : PlanarKPEnergy) :
    (-u).antiderivDy = -u.antiderivDy := map_neg (projCLM 2) _

@[simp] theorem antiderivDy_sub (u v : PlanarKPEnergy) :
    (u - v).antiderivDy = u.antiderivDy - v.antiderivDy := map_sub (projCLM 2) _ _

@[simp] theorem antiderivDy_smul (c : ℝ) (u : PlanarKPEnergy) :
    (c • u).antiderivDy = c • u.antiderivDy := map_smul (projCLM 2) c _

/-- Additive commutative group structure on `PlanarKPEnergy` inherited from `Lp F₃ 2 volume`. -/
instance instAddCommGroup : AddCommGroup PlanarKPEnergy :=
  fast_instance% toLp_injective.addCommGroup _ toLp_zero toLp_add toLp_neg toLp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `PlanarKPEnergy` inherited from `Lp F₃ 2 volume`. -/
instance instModuleReal : Module ℝ PlanarKPEnergy :=
  fast_instance% toLp_injective.module ℝ
    { toFun := toLp, map_zero' := toLp_zero, map_add' := toLp_add } toLp_smul

end Algebraic

section HilbertSpace

/-- Real inner product space core inherited from `Lp F₃ 2 volume`. -/
abbrev innerCore : InnerProductSpace.Core ℝ PlanarKPEnergy where
  inner u v := ⟪u.toLp, v.toLp⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by simp only [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := toLp_injective ((inner_self_eq_zero.mp hu).trans toLp_zero.symm)
  add_left _ _ _ := by simp only [toLp_add, inner_add_left]
  smul_left _ _ _ := by simp only [toLp_smul, inner_smul_left, conj_trivial]

/-- Normed additive commutative group structure on `PlanarKPEnergy` induced by `innerCore`. -/
instance instNormedAddCommGroup : NormedAddCommGroup PlanarKPEnergy :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

/-- Real Hilbert inner product space structure on `PlanarKPEnergy`. -/
instance instInnerProductSpace : InnerProductSpace ℝ PlanarKPEnergy :=
  fast_instance% InnerProductSpace.ofCore innerCore.toCore

@[simp] theorem inner_toLp (u v : PlanarKPEnergy) : ⟪u.toLp, v.toLp⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

@[simp] theorem norm_toLp (u : PlanarKPEnergy) : ‖u.toLp‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toLp]

/-- `⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ`. -/
theorem inner_def (u v : PlanarKPEnergy) :
    ⟪u, v⟫_ℝ = ⟪u.val, v.val⟫_ℝ + ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ := by
  rw [← inner_toLp, L2.inner_def, L2.inner_def, L2.inner_def, L2.inner_def]
  change _ = ((∫ z, ⟪projCLM 0 u.toLp z, projCLM 0 v.toLp z⟫_ℝ) +
    ∫ z, ⟪projCLM 1 u.toLp z, projCLM 1 v.toLp z⟫_ℝ) +
    ∫ z, ⟪projCLM 2 u.toLp z, projCLM 2 v.toLp z⟫_ℝ
  have hi : ∀ i : Fin 3, Integrable (fun z : E₂ ↦ ⟪projCLM i u.toLp z, projCLM i v.toLp z⟫_ℝ) :=
    fun i ↦ L2.integrable_inner (projCLM i u.toLp) (projCLM i v.toLp)
  have hi01 : Integrable (fun z : E₂ ↦ ⟪projCLM 0 u.toLp z, projCLM 0 v.toLp z⟫_ℝ +
      ⟪projCLM 1 u.toLp z, projCLM 1 v.toLp z⟫_ℝ) := (hi 0).add (hi 1)
  rw [← integral_add (hi 0) (hi 1), ← integral_add hi01 (hi 2)]; refine integral_congr_ae ?_
  filter_upwards [projCLM_coeFn 0 u.toLp, projCLM_coeFn 1 u.toLp, projCLM_coeFn 2 u.toLp,
    projCLM_coeFn 0 v.toLp, projCLM_coeFn 1 v.toLp, projCLM_coeFn 2 v.toLp] with z
      hu0 hu1 hu2 hv0 hv1 hv2
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [hu0, hu1, hu2, hv0, hv1, hv2, RCLike.inner_apply, conj_trivial]

/-- Squared norm decomposition `‖u‖² = ‖u.val‖² + ‖u.dx‖² + ‖u.antiderivDy‖²`. -/
theorem norm_sq_eq (u : PlanarKPEnergy) :
    ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The `L²` norm of the value component is bounded by the `PlanarKPEnergy` norm. -/
theorem norm_val_le (u : PlanarKPEnergy) : ‖u.val‖ ≤ ‖u‖ := le_of_sq_le_sq
  (by linarith [norm_sq_eq u, sq_nonneg ‖u.dx‖, sq_nonneg ‖u.antiderivDy‖]) (norm_nonneg _)

/-- The `L²` norm of the `∂_x` component is bounded by the `PlanarKPEnergy` norm. -/
theorem norm_dx_le (u : PlanarKPEnergy) : ‖u.dx‖ ≤ ‖u‖ := le_of_sq_le_sq
  (by linarith [norm_sq_eq u, sq_nonneg ‖u.val‖, sq_nonneg ‖u.antiderivDy‖]) (norm_nonneg _)

/-- The `L²` norm of the `∂_x⁻¹ ∂_y` component is bounded by the `PlanarKPEnergy` norm. -/
theorem norm_antiderivDy_le (u : PlanarKPEnergy) : ‖u.antiderivDy‖ ≤ ‖u‖ := le_of_sq_le_sq
  (by linarith [norm_sq_eq u, sq_nonneg ‖u.val‖, sq_nonneg ‖u.dx‖]) (norm_nonneg _)

/-- Continuous linear map extracting `u.val`. -/
def valCLM : PlanarKPEnergy →L[ℝ] Lp ℝ 2 (volume : Measure E₂) := LinearMap.mkContinuous
  { toFun := val, map_add' := val_add, map_smul' := val_smul } 1 (by simpa using norm_val_le)

@[simp] theorem valCLM_apply (u : PlanarKPEnergy) : valCLM u = u.val := by rfl

/-- Continuous linear map extracting `u.dx`. -/
def dxCLM : PlanarKPEnergy →L[ℝ] Lp ℝ 2 (volume : Measure E₂) := LinearMap.mkContinuous
  { toFun := dx, map_add' := dx_add, map_smul' := dx_smul } 1 (by simpa using norm_dx_le)

@[simp] theorem dxCLM_apply (u : PlanarKPEnergy) : dxCLM u = u.dx := by rfl

/-- Continuous linear map extracting `u.antiderivDy`. -/
def antiderivDyCLM : PlanarKPEnergy →L[ℝ] Lp ℝ 2 (volume : Measure E₂) := LinearMap.mkContinuous
  { toFun := antiderivDy, map_add' := antiderivDy_add, map_smul' := antiderivDy_smul } 1
  (by simpa using norm_antiderivDy_le)

@[simp] theorem antiderivDyCLM_apply (u : PlanarKPEnergy) :
    antiderivDyCLM u = u.antiderivDy := by rfl

/-- Canonical linear isometry equivalence between `PlanarKPEnergy` and `kpGeneratorSubmodule`. -/
def toClosedSubmoduleEquiv : PlanarKPEnergy ≃ₗᵢ[ℝ] kpGeneratorSubmodule where
  toFun u := ⟨u.toLp, u.mem_kpGeneratorSubmodule⟩; invFun u := ⟨u.val, u.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' u := norm_toLp u

@[simp] theorem toClosedSubmoduleEquiv_apply (u : PlanarKPEnergy) :
    (toClosedSubmoduleEquiv u : Lp F₃ 2 (volume : Measure E₂)) = u.toLp := by rfl

@[simp] theorem toClosedSubmoduleEquiv_symm_apply (u : kpGeneratorSubmodule) :
    (toClosedSubmoduleEquiv.symm u).toLp = u.val := by rfl

/-- Completeness of `PlanarKPEnergy` inherited from the closed subspace `kpGeneratorSubmodule`. -/
instance instCompleteSpace : CompleteSpace PlanarKPEnergy :=
  have : CompleteSpace kpGeneratorSubmodule := kpGeneratorSubmodule.isClosed.completeSpace_coe
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
      (toClosedSubmoduleEquiv.isometry.uniformContinuous.comp_cauchySeq hu)
    exact ⟨toClosedSubmoduleEquiv.symm w, by
      simpa [Function.comp_def] using (toClosedSubmoduleEquiv.symm.continuous.tendsto w).comp hw⟩

end HilbertSpace

section WeakDerivativesAndInjectivity

private theorem lp_inner_schwartz_eq (f : Lp ℝ 2 (volume : Measure E₂)) (φ : 𝓢(E₂, ℝ)) :
    ⟪f, φ.toLp 2 volume⟫_ℝ = ∫ z, f z * φ z := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp (p := 2) two_ne_zero volume] with z hz
  rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]

private theorem integral_fderiv_mul_schwartz_eq_neg {g : E₂ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (v : E₂) (φ : 𝓢(E₂, ℝ)) :
    ∫ z, fderiv ℝ g z v * φ z = -∫ z, g z * ∂_{v} φ z := by
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
      φ.continuous).integrable_of_hasCompactSupport ((hgc.fderiv_apply (𝕜 := ℝ) v).mul_right))
    ((hg.continuous.mul ((φ.smooth 1).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const)).integrable_of_hasCompactSupport hgc.mul_right)
    ((hg.continuous.mul φ.continuous).integrable_of_hasCompactSupport hgc.mul_right)
    (fun _ _ ↦ (hg.differentiable one_ne_zero).differentiableAt) (fun _ _ ↦ φ.differentiableAt)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]; linarith

private theorem vanish_inner_pair (u : PlanarKPEnergy) (i : Fin 3) (s : ℝ) (φ ψ : 𝓢(E₂, ℝ))
    (hgen : ∀ g : {g : E₂ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g},
      (∫ z, kpTriple g.val z i * φ z) + s * (∫ z, kpTriple g.val z 0 * ψ z) = 0) :
    (∫ z, projCLM i u.toLp z * φ z) + s * (∫ z, u.val z * ψ z) = 0 := by
  let L : Lp F₃ 2 (volume : Measure E₂) →L[ℝ] ℝ :=
    ((innerSL ℝ (φ.toLp 2 volume)).comp (projCLM i)) +
      s • ((innerSL ℝ (ψ.toLp 2 volume)).comp (projCLM 0))
  have hker : kpGeneratorSubmodule.toSubmodule ≤
      LinearMap.ker (L : Lp F₃ 2 (volume : Measure E₂) →ₗ[ℝ] ℝ) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_singleton.preimage L.continuous)
    rintro _ ⟨g, rfl⟩
    change ⟪φ.toLp 2 volume, projCLM i (kpGen g)⟫_ℝ +
      s * ⟪ψ.toLp 2 volume, projCLM 0 (kpGen g)⟫_ℝ = 0
    conv_lhs => lhs; rw [real_inner_comm]
    conv_lhs => rhs; arg 2; rw [real_inner_comm]
    have hi : ∀ (k : Fin 3) (T : 𝓢(E₂, ℝ)),
        ⟪projCLM k (kpGen g), T.toLp 2 volume⟫_ℝ = ∫ z, kpTriple g.val z k * T z := fun k T ↦ by
      rw [lp_inner_schwartz_eq]; refine integral_congr_ae ?_
      filter_upwards [projCLM_coeFn k (kpGen g),
        (memLp_kpTriple_of_hasCompactSupport (g.property.1.of_le
          (by simp)) g.property.2).coeFn_toLp]
        with z hz hzt; rw [hz, hzt]
    rw [hi i φ, hi 0 ψ]; exact hgen g
  have hL := hker u.mem_kpGeneratorSubmodule
  change ⟪φ.toLp 2 volume, projCLM i u.toLp⟫_ℝ + s * ⟪ψ.toLp 2 volume, u.val⟫_ℝ = 0 at hL
  conv at hL => lhs; lhs; rw [real_inner_comm]
  conv at hL => lhs; rhs; arg 2; rw [real_inner_comm]
  rwa [lp_inner_schwartz_eq, lp_inner_schwartz_eq] at hL

/-- Weak `∂_x` integration by parts on `PlanarKPEnergy`: `∫ u.dx * φ = - ∫ u.val * ∂_{e₀} φ`. -/
theorem integral_dx_mul_schwartz (u : PlanarKPEnergy) (φ : 𝓢(E₂, ℝ)) :
    ∫ z, u.dx z * φ z = -∫ z, u.val z * ∂_{e₀} φ z := by
  have h := vanish_inner_pair u 1 1 φ (∂_{e₀} φ) fun g ↦ by
    simp only [kpTriple_apply_one, kpTriple_apply_zero, one_mul]
    rw [integral_fderiv_mul_schwartz_eq_neg
      ((g.property.1.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
      (g.property.2.fderiv_apply (𝕜 := ℝ) e₀) e₀ φ, neg_add_cancel]
  change (∫ z, u.dx z * φ z) + 1 * (∫ z, u.val z * ∂_{e₀} φ z) = 0 at h; linarith

/-- Weak `∂_x (∂_x⁻¹ ∂_y u) = ∂_y u` integration by parts on `PlanarKPEnergy`. -/
theorem integral_antiderivDy_mul_lineDeriv_schwartz (u : PlanarKPEnergy) (φ : 𝓢(E₂, ℝ)) :
    ∫ z, u.antiderivDy z * ∂_{e₀} φ z = ∫ z, u.val z * ∂_{e₁} φ z := by
  have h := vanish_inner_pair u 2 (-1) (∂_{e₀} φ) (∂_{e₁} φ) fun g ↦ by
    simp only [kpTriple_apply_two, kpTriple_apply_zero]
    have hg1 : ContDiff ℝ 1 g.val := g.property.1.of_le (by simp)
    rw [integral_fderiv_mul_schwartz_eq_neg hg1 g.property.2 e₁ (∂_{e₀} φ),
      SchwartzMap.lineDerivOp_comm φ e₁ e₀,
      integral_fderiv_mul_schwartz_eq_neg hg1 g.property.2 e₀ (∂_{e₁} φ)]; ring
  change (∫ z, u.antiderivDy z * ∂_{e₀} φ z) + (-1) * (∫ z, u.val z * ∂_{e₁} φ z) = 0 at h; linarith

/-- Injectivity of `PlanarKPEnergy.val`: if `u.val = 0` in `L²(ℝ²)`, then `u = 0`. -/
theorem val_injective : Function.Injective PlanarKPEnergy.val := by
  intro u v huv; rw [← sub_eq_zero]; set w : PlanarKPEnergy := u - v
  have hw0 : w.val = 0 := by simp [w, huv]
  have h0ae : (w.val : E₂ → ℝ) =ᵐ[volume] 0 := hw0 ▸ Lp.coeFn_zero ℝ 2 volume
  have hdx : w.dx = 0 := by
    rw [Lp.ext_iff]
    have hae : (w.dx : E₂ → ℝ) =ᵐ[volume] 0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp w.dx).locallyIntegrable one_le_two) fun φ hφ hφc ↦ by
        have hz : ∫ z, w.val z * ∂_{e₀} (hφc.toSchwartzMap hφ) z = 0 :=
          integral_eq_zero_of_ae (h0ae.mono fun z hz ↦ by simp [hz])
        simpa [smul_eq_mul, mul_comm] using
          (integral_dx_mul_schwartz w (hφc.toSchwartzMap hφ)).trans (by rw [hz, neg_zero])
    filter_upwards [hae, Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz h0; rw [hz, h0]
  have hady : w.antiderivDy = 0 := by
    set U : Lp ℂ 2 (volume : Measure E₂) := Complex.ofRealCLM.compLp w.antiderivDy
    have hdist0 : ∂_{e₀} (U : 𝓢'(E₂, ℂ)) = 0 := by
      ext φ; rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
        Lp.toTemperedDistribution_ofRealCLM_compLp_apply, zero_apply, neg_eq_zero]
      have hz0 : ∀ T : SchwartzMap E₂ ℝ, ∫ z, w.antiderivDy z * ∂_{e₀} T z = 0 := fun T ↦ by
        rw [integral_antiderivDy_mul_lineDeriv_schwartz]
        exact integral_eq_zero_of_ae (h0ae.mono fun z hz ↦ by simp [hz])
      have hsplit : (fun z ↦ (∂_{e₀} φ z) * (w.antiderivDy z : ℂ)) = fun z ↦
          (((w.antiderivDy z * ∂_{e₀} (φ.postcompCLM Complex.reCLM) z : ℝ) : ℂ) +
            Complex.I * ((w.antiderivDy z * ∂_{e₀} (φ.postcompCLM Complex.imCLM) z : ℝ) : ℂ)) :=
        funext fun z ↦ by
          simp only [SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.postcompCLM_apply,
            Complex.reCLM_apply, Complex.imCLM_apply]; apply Complex.ext <;> simp [mul_comm]
      have hint : ∀ C : ℂ →L[ℝ] ℝ, Integrable (fun z ↦
          ((w.antiderivDy z * ∂_{e₀} (φ.postcompCLM C) z : ℝ) : ℂ)) volume := fun C ↦
        ((Lp.memLp w.antiderivDy).integrable_mul
          ((∂_{e₀} (φ.postcompCLM C)).memLp 2 two_ne_zero volume)).ofReal
      rw [hsplit, integral_add (hint _) ((hint _).const_mul Complex.I), integral_complex_ofReal,
        integral_const_mul, integral_complex_ofReal, hz0, hz0]; simp
    have hfour := congrArg 𝓕 hdist0
    rw [FourierTransform.fourier_zero, TemperedDistribution.fourier_lineDerivOp_eq] at hfour
    have hsmul : TemperedDistribution.smulLeftCLM ℂ (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ))
        (𝓕 (U : 𝓢'(E₂, ℂ))) = 0 := (smul_eq_zero.mp (by simp [← hfour] : (2 * π * Complex.I) •
      TemperedDistribution.smulLeftCLM ℂ (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ))
        (𝓕 (U : 𝓢'(E₂, ℂ))) = 0)).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    set F : Lp ℂ 2 (volume : Measure E₂) := 𝓕 U
    have hw_tg : (fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ)).HasTemperateGrowth := by fun_prop
    have hae0 : (0 : Lp ℂ 2 (volume : Measure E₂)) =ᵐ[volume]
        fun ξ : E₂ ↦ (inner ℝ ξ e₀ : ℂ) * F ξ := by
      refine Lp.ae_eq_of_toTemperedDistribution_apply_eq 0 (by simpa only [mul_comm] using
        ((Lp.memLp F).locallyIntegrable one_le_two).continuous_mul hw_tg.1.continuous) fun φ ↦ ?_
      have h0 := congrArg (fun T : 𝓢'(E₂, ℂ) ↦ T φ) hsmul
      rw [Lp.fourier_toTemperedDistribution_eq U,
        Lp.smulLeftCLM_toTemperedDistribution_apply hw_tg F φ] at h0
      simpa [smul_eq_mul] using h0.symm
    have hhyper : (volume : Measure E₂) {ξ : E₂ | ξ 0 = 0} = 0 := Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap)
      fun htop ↦ by have : e₀ ∈ LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ)
        (ι := Fin 2) 0).toLinearMap := htop ▸ Submodule.mem_top; simp at this
    have hF0 : F = 0 := by
      rw [Lp.ext_iff]; filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure E₂),
        ae_iff.mpr (by simpa using hhyper : volume {ξ : E₂ | ¬ξ 0 ≠ 0} = 0)] with ξ hξ h0 hne
      rw [h0, Pi.zero_apply] at hξ
      rw [h0, Pi.zero_apply, (mul_eq_zero.mp hξ.symm).resolve_left
        (by simpa [PiLp.inner_apply] using Complex.ofReal_ne_zero.mpr hne)]
    have hnorm : ‖U‖ = ‖w.antiderivDy‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp w.antiderivDy] with z hz; simp [U, hz]
    exact norm_eq_zero.mp (hnorm ▸ by rw [← Lp.norm_fourier_eq U]; change ‖F‖ = 0; simp [hF0])
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sq_eq w, hw0, hdx, hady]; simp))

/-- Two elements of `PlanarKPEnergy` with the same `L²` value component are equal. -/
theorem ext_val {u v : PlanarKPEnergy} (h : u.val = v.val) : u = v := val_injective h

end WeakDerivativesAndInjectivity

section EmbeddingsAndDensity

/-- Embed `g ∈ C_c^∞(ℝ²)` into `PlanarKPEnergy` as `(∂_x g, ∂_{xx} g, ∂_y g)`. -/
def ofCompactSupport {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    PlanarKPEnergy where
  toLp := kpGen ⟨g, hg, hc⟩
  mem_kpGeneratorSubmodule := Submodule.le_topologicalClosure _
    (Submodule.subset_span (⟨⟨g, hg, hc⟩, rfl⟩ : kpGen ⟨g, hg, hc⟩ ∈ Set.range kpGen))

private theorem ofCompactSupport_comp_ae {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    (projCLM i (ofCompactSupport hg hc).toLp : E₂ → ℝ) =ᵐ[volume] fun z ↦ kpTriple g z i := by
  filter_upwards [projCLM_coeFn i (ofCompactSupport hg hc).toLp,
    (memLp_kpTriple_of_hasCompactSupport (hg.of_le (by simp)) hc).coeFn_toLp] with z hzi hzt
  rw [hzi]; exact congrArg (fun v : F₃ ↦ v i) hzt

/-- The value component of `ofCompactSupport hg hc` agrees a.e. with `∂_x g`. -/
theorem ofCompactSupport_val_ae {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (ofCompactSupport hg hc).val =ᵐ[volume] fun z ↦ fderiv ℝ g z e₀ :=
  (ofCompactSupport_comp_ae hg hc 0).mono fun _ hz ↦ by simpa [val] using hz

/-- The `∂_x` component of `ofCompactSupport hg hc` agrees a.e. with `∂_{xx} g`. -/
theorem ofCompactSupport_dx_ae {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (ofCompactSupport hg hc).dx =ᵐ[volume] fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ g w e₀) z e₀ :=
  (ofCompactSupport_comp_ae hg hc 1).mono fun _ hz ↦ by simpa [dx] using hz

/-- The `∂_x⁻¹ ∂_y` component of `ofCompactSupport hg hc` agrees a.e. with `∂_y g`. -/
theorem ofCompactSupport_antiderivDy_ae {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) :
    (ofCompactSupport hg hc).antiderivDy =ᵐ[volume] fun z ↦ fderiv ℝ g z e₁ :=
  (ofCompactSupport_comp_ae hg hc 2).mono fun _ hz ↦ by simpa [antiderivDy] using hz

@[simp] theorem ofCompactSupport_zero :
    ofCompactSupport (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero = 0 := by
  refine ext_val (Lp.ext ?_)
  filter_upwards [ofCompactSupport_val_ae (contDiff_const (c := (0 : ℝ)))
    HasCompactSupport.zero, Lp.coeFn_zero ℝ 2 (volume : Measure E₂)] with z hz h0
  rw [hz, val_zero, h0]; simp

/-- Additivity of the compactly supported generator embedding `ofCompactSupport`. -/
theorem ofCompactSupport_add {g₁ g₂ : E₂ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hc₁ : HasCompactSupport g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hc₂ : HasCompactSupport g₂) :
    ofCompactSupport (hg₁.add hg₂) (hc₁.add hc₂) =
      ofCompactSupport hg₁ hc₁ + ofCompactSupport hg₂ hc₂ := by
  refine ext_val (Lp.ext ?_); filter_upwards [ofCompactSupport_val_ae (hg₁.add hg₂) (hc₁.add hc₂),
    ofCompactSupport_val_ae hg₁ hc₁, ofCompactSupport_val_ae hg₂ hc₂,
    Lp.coeFn_add (ofCompactSupport hg₁ hc₁).val (ofCompactSupport hg₂ hc₂).val] with z h h1 h2 ha
  rw [val_add, ha, Pi.add_apply, h, h1, h2]
  exact congrArg (· e₀) (fderiv_fun_add (hg₁.differentiable (by simp) z)
    (hg₂.differentiable (by simp) z))

/-- Scalar homogeneity of the compactly supported generator embedding `ofCompactSupport`. -/
theorem ofCompactSupport_smul (c : ℝ) {g : E₂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ofCompactSupport (hg.const_smul c)
      (hc.comp_left (smul_zero c)) = c • ofCompactSupport hg hc := by
  refine ext_val (Lp.ext ?_); filter_upwards [ofCompactSupport_val_ae (hg.const_smul c)
    (hc.comp_left (smul_zero c)), ofCompactSupport_val_ae hg hc,
    Lp.coeFn_smul c (ofCompactSupport hg hc).val] with z h h1 hs
  rw [val_smul, hs, Pi.smul_apply, h, h1]
  exact congrArg (· e₀) (fderiv_const_smul (hg.differentiable (by simp) z) c)

/-- Every element of `PlanarKPEnergy` is approximated in norm by `ofCompactSupport hg hc`. -/
theorem exists_ofCompactSupport_norm_sub_lt (u : PlanarKPEnergy) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E₂ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
      ‖u - ofCompactSupport hg hc‖ < ε := by
  have hmem : u.toLp ∈ closure (Submodule.span ℝ (Set.range kpGen) :
      Set (Lp F₃ 2 (volume : Measure E₂))) := by
    have h := u.mem_kpGeneratorSubmodule
    change u.toLp ∈ (Submodule.span ℝ (Set.range kpGen)).topologicalClosure at h
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨g, rfl⟩ : y ∈ Set.range kpGen := Submodule.span_induction (fun _ hx ↦ hx)
    ⟨⟨0, contDiff_const, HasCompactSupport.zero⟩, (congrArg toLp ofCompactSupport_zero).trans rfl⟩
    (fun _ _ _ _ ⟨g₁, h1⟩ ⟨g₂, h2⟩ ↦ h1 ▸ h2 ▸ ⟨⟨g₁.val + g₂.val, g₁.property.1.add g₂.property.1,
      g₁.property.2.add g₂.property.2⟩,
        (congrArg toLp
          (ofCompactSupport_add g₁.property.1 g₁.property.2 g₂.property.1 g₂.property.2)).trans
        (toLp_add _ _)⟩)
    (fun c _ _ ⟨g, hg⟩ ↦ hg ▸ ⟨⟨c • g.val, g.property.1.const_smul c,
      g.property.2.comp_left (smul_zero c)⟩,
      (congrArg toLp (ofCompactSupport_smul c g.property.1 g.property.2)).trans
        (toLp_smul _ _)⟩) hy_span
  exact ⟨g.val, g.property.1, g.property.2, by
    rw [← norm_toLp, toLp_sub, ← dist_eq_norm]; exact hy_dist⟩

/-- Smooth compactly supported generators are dense in `PlanarKPEnergy`. -/
theorem denseRange_ofCompactSupport :
    Dense (Set.range (fun g : {g : E₂ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g} ↦
      ofCompactSupport g.property.1 g.property.2)) := by
  rw [Metric.dense_iff]; intro u ε hε
  obtain ⟨g, hg, hc, hlt⟩ := exists_ofCompactSupport_norm_sub_lt u hε
  exact ⟨ofCompactSupport hg hc, by simpa [dist_comm, dist_eq_norm] using hlt, ⟨⟨g, hg, hc⟩, rfl⟩⟩

private abbrev kpSingleCLM (i : Fin 3) : ℝ →L[ℝ] F₃ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single i (1 : ℝ))

private def schwartzTripleCLM : 𝓢(E₂, ℝ) →L[ℝ] Lp F₃ 2 (volume : Measure E₂) :=
  let s (i : Fin 3) := (kpSingleCLM i).compLpL 2 (volume : Measure E₂) ∘L
    SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure E₂)
  (s 0 ∘L LineDeriv.lineDerivOpCLM ℝ 𝓢(E₂, ℝ) e₀) +
    (s 1 ∘L LineDeriv.lineDerivOpCLM ℝ 𝓢(E₂, ℝ) e₀ ∘L LineDeriv.lineDerivOpCLM ℝ 𝓢(E₂, ℝ) e₀) +
    (s 2 ∘L LineDeriv.lineDerivOpCLM ℝ 𝓢(E₂, ℝ) e₁)

private theorem schwartzTripleCLM_coeFn (g : 𝓢(E₂, ℝ)) :
    (schwartzTripleCLM g : E₂ → F₃) =ᵐ[volume] fun z ↦
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![∂_{e₀} g z, ∂_{e₀} (∂_{e₀} g) z, ∂_{e₁} g z] := by
  have hcomp : ∀ (i : Fin 3) (f : 𝓢(E₂, ℝ)), ((kpSingleCLM i).compLpL 2 (volume : Measure E₂)
      (f.toLp 2 volume) : E₂ → F₃) =ᵐ[volume] fun z ↦ EuclideanSpace.single i (f z) := fun i f ↦ by
    filter_upwards [(kpSingleCLM i).coeFn_compLp (f.toLp 2 volume),
      f.coeFn_toLp (p := 2) two_ne_zero volume] with z h1 h2
    change ((kpSingleCLM i).compLp (f.toLp 2 volume) : E₂ → F₃) z = _
    rw [h1, h2]; ext j; fin_cases i <;> fin_cases j <;> simp [kpSingleCLM]
  filter_upwards [hcomp 0 (∂_{e₀} g), hcomp 1 (∂_{e₀} (∂_{e₀} g)), hcomp 2 (∂_{e₁} g),
    Lp.coeFn_add ((kpSingleCLM 0).compLpL 2 volume ((∂_{e₀} g).toLp 2 volume))
      ((kpSingleCLM 1).compLpL 2 volume ((∂_{e₀} (∂_{e₀} g)).toLp 2 volume)),
    Lp.coeFn_add (((kpSingleCLM 0).compLpL 2 volume ((∂_{e₀} g).toLp 2 volume)) +
        ((kpSingleCLM 1).compLpL 2 volume ((∂_{e₀} (∂_{e₀} g)).toLp 2 volume)))
      ((kpSingleCLM 2).compLpL 2 volume ((∂_{e₁} g).toLp 2 volume))] with z hz0 hz1 hz2 ha1 ha2
  change (((kpSingleCLM 0).compLpL 2 volume ((∂_{e₀} g).toLp 2 volume) +
      (kpSingleCLM 1).compLpL 2 volume ((∂_{e₀} (∂_{e₀} g)).toLp 2 volume)) +
      (kpSingleCLM 2).compLpL 2 volume ((∂_{e₁} g).toLp 2 volume)) z = _
  rw [ha2, Pi.add_apply, ha1, Pi.add_apply, hz0, hz1, hz2]; ext i; fin_cases i <;> simp

private theorem schwartzTripleCLM_mem (g : 𝓢(E₂, ℝ)) :
    schwartzTripleCLM g ∈ kpGeneratorSubmodule := by
  refine ((kpGeneratorSubmodule.isClosed.preimage
      schwartzTripleCLM.continuous).closure_subset_iff.mpr fun f hf ↦ ?_)
    (by rw [SchwartzMap.dense_hasCompactSupport.closure_eq]; exact Set.mem_univ g)
  have heq : schwartzTripleCLM f = kpGen ⟨f, f.smooth ⊤, hf⟩ := by
    rw [Lp.ext_iff]; filter_upwards [schwartzTripleCLM_coeFn f,
      (memLp_kpTriple_of_hasCompactSupport ((f.smooth ⊤).of_le (by simp)) hf).coeFn_toLp]
      with z hz1 hz2; rw [hz1, hz2]
    ext i; fin_cases i <;> simp [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    congr 2
  rw [Set.mem_preimage, SetLike.mem_coe, heq]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))

/-- Continuous real-linear embedding `ofSchwartzCLM : 𝓢(E₂, ℝ) →L[ℝ] PlanarKPEnergy`. -/
def ofSchwartzCLM : 𝓢(E₂, ℝ) →L[ℝ] PlanarKPEnergy :=
  toClosedSubmoduleEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    schwartzTripleCLM.codRestrict kpGeneratorSubmodule.toSubmodule schwartzTripleCLM_mem

/-- Embed any real Schwartz potential `g : 𝓢(E₂, ℝ)` into `PlanarKPEnergy`. -/
def ofSchwartz (g : 𝓢(E₂, ℝ)) : PlanarKPEnergy := ofSchwartzCLM g

@[simp] theorem ofSchwartzCLM_apply (g : 𝓢(E₂, ℝ)) : ofSchwartzCLM g = ofSchwartz g := by rfl

@[simp] theorem ofSchwartz_zero : ofSchwartz (0 : 𝓢(E₂, ℝ)) = 0 := map_zero ofSchwartzCLM

@[simp] theorem ofSchwartz_add (g₁ g₂ : 𝓢(E₂, ℝ)) :
    ofSchwartz (g₁ + g₂) = ofSchwartz g₁ + ofSchwartz g₂ := map_add ofSchwartzCLM g₁ g₂

@[simp] theorem ofSchwartz_neg (g : 𝓢(E₂, ℝ)) :
    ofSchwartz (-g) = -ofSchwartz g := map_neg ofSchwartzCLM g

@[simp] theorem ofSchwartz_sub (g₁ g₂ : 𝓢(E₂, ℝ)) :
    ofSchwartz (g₁ - g₂) = ofSchwartz g₁ - ofSchwartz g₂ := map_sub ofSchwartzCLM g₁ g₂

@[simp] theorem ofSchwartz_smul (c : ℝ) (g : 𝓢(E₂, ℝ)) :
    ofSchwartz (c • g) = c • ofSchwartz g := map_smul ofSchwartzCLM c g

private theorem ofSchwartz_projCLM (g : 𝓢(E₂, ℝ)) (i : Fin 3) (f : 𝓢(E₂, ℝ))
    (hf : ∀ z : E₂, (![∂_{e₀} g z, ∂_{e₀} (∂_{e₀} g) z, ∂_{e₁} g z] : Fin 3 → ℝ) i = f z) :
    projCLM i (ofSchwartz g).toLp = f.toLp 2 volume := by
  rw [Lp.ext_iff]; filter_upwards [projCLM_coeFn i (ofSchwartz g).toLp,
    schwartzTripleCLM_coeFn g, f.coeFn_toLp (p := 2) two_ne_zero volume] with z hzi hzt hfz
  rw [hzi]; change (schwartzTripleCLM g : E₂ → F₃) z i = _; rw [hzt, hfz, ← hf z]; rfl

@[simp] theorem ofSchwartz_val (g : 𝓢(E₂, ℝ)) : (ofSchwartz g).val = (∂_{e₀} g).toLp 2 volume :=
  ofSchwartz_projCLM g 0 (∂_{e₀} g) (fun _ ↦ rfl)

@[simp] theorem ofSchwartz_dx (g : 𝓢(E₂, ℝ)) :
    (ofSchwartz g).dx = (∂_{e₀} (∂_{e₀} g)).toLp 2 volume :=
  ofSchwartz_projCLM g 1 (∂_{e₀} (∂_{e₀} g)) (fun _ ↦ rfl)

@[simp] theorem ofSchwartz_antiderivDy (g : 𝓢(E₂, ℝ)) :
    (ofSchwartz g).antiderivDy = (∂_{e₁} g).toLp 2 volume :=
  ofSchwartz_projCLM g 2 (∂_{e₁} g) (fun _ ↦ rfl)

/-- The value component of `ofSchwartz g` agrees a.e. with `∂_{e₀} g`. -/
theorem ofSchwartz_val_ae (g : 𝓢(E₂, ℝ)) : (ofSchwartz g).val =ᵐ[volume] fun z ↦ ∂_{e₀} g z :=
  ofSchwartz_val g ▸ (∂_{e₀} g).coeFn_toLp (p := 2) two_ne_zero volume

/-- The `∂_x` component of `ofSchwartz g` agrees a.e. with `∂_{e₀} (∂_{e₀} g)`. -/
theorem ofSchwartz_dx_ae (g : 𝓢(E₂, ℝ)) :
    (ofSchwartz g).dx =ᵐ[volume] fun z ↦ ∂_{e₀} (∂_{e₀} g) z :=
  ofSchwartz_dx g ▸ (∂_{e₀} (∂_{e₀} g)).coeFn_toLp (p := 2) two_ne_zero volume

/-- The `∂_x⁻¹ ∂_y` component of `ofSchwartz g` agrees a.e. with `∂_{e₁} g`. -/
theorem ofSchwartz_antiderivDy_ae (g : 𝓢(E₂, ℝ)) :
    (ofSchwartz g).antiderivDy =ᵐ[volume] fun z ↦ ∂_{e₁} g z :=
  ofSchwartz_antiderivDy g ▸ (∂_{e₁} g).coeFn_toLp (p := 2) two_ne_zero volume

/-- For compactly supported Schwartz functions, `ofSchwartz` agrees with `ofCompactSupport`. -/
theorem ofSchwartz_eq_ofCompactSupport (g : 𝓢(E₂, ℝ)) (hc : HasCompactSupport (g : E₂ → ℝ)) :
    ofSchwartz g = ofCompactSupport (g.smooth ⊤) hc := by
  refine ext_val (Lp.ext ?_)
  filter_upwards [ofSchwartz_val_ae g, ofCompactSupport_val_ae (g.smooth ⊤) hc] with z h1 h2
  rw [h1, h2, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The image of `ofSchwartz : 𝓢(E₂, ℝ) → PlanarKPEnergy` is dense in `PlanarKPEnergy`. -/
theorem denseRange_ofSchwartz : DenseRange ofSchwartz := by
  rw [DenseRange, Metric.dense_iff]; intro u ε hε
  obtain ⟨g, hg, hc, hlt⟩ := exists_ofCompactSupport_norm_sub_lt u hε
  exact ⟨ofCompactSupport hg hc, by simpa [dist_comm, dist_eq_norm] using hlt,
    ⟨hc.toSchwartzMap hg, ofSchwartz_eq_ofCompactSupport (hc.toSchwartzMap hg) hc⟩⟩

end EmbeddingsAndDensity

section Translation

private abbrev subMp (z : E₂) := measurePreserving_sub_right (volume : Measure E₂) z

private abbrev subCmp (z : E₂) : Lp F₃ 2 (volume : Measure E₂) → Lp F₃ 2 (volume : Measure E₂) :=
  Lp.compMeasurePreserving (fun w ↦ w - z) (subMp z)

private def translateLpₗᵢ (z : E₂) :
    Lp F₃ 2 (volume : Measure E₂) →ₗᵢ[ℝ] Lp F₃ 2 (volume : Measure E₂) where
  toFun := subCmp z
  map_add' f₁ f₂ := by
    rw [Lp.ext_iff]; filter_upwards [Lp.coeFn_compMeasurePreserving (f₁ + f₂) (subMp z),
      Lp.coeFn_compMeasurePreserving f₁ (subMp z), Lp.coeFn_compMeasurePreserving f₂ (subMp z),
      Lp.coeFn_add (subCmp z f₁) (subCmp z f₂),
      (subMp z).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add f₁ f₂)] with w h12 h1 h2 ha hc
    rw [ha, Pi.add_apply, h12, h1, h2]; exact hc
  map_smul' c f := by
    rw [Lp.ext_iff]; filter_upwards [Lp.coeFn_compMeasurePreserving (c • f) (subMp z),
      Lp.coeFn_compMeasurePreserving f (subMp z), Lp.coeFn_smul c (subCmp z f),
      (subMp z).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with w hc h1 hs hcomp
    dsimp only [RingHom.id_apply]; rw [hs, Pi.smul_apply, hc, h1]; exact hcomp
  norm_map' f := Lp.norm_compMeasurePreserving f (subMp z)

private theorem translateLpₗᵢ_kpGen (z : E₂)
    (g : {g : E₂ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g}) :
    translateLpₗᵢ z (kpGen g) = kpGen ⟨fun w ↦ g.val (w - z),
      g.property.1.comp (contDiff_id.sub contDiff_const),
        g.property.2.comp_homeomorph (.subRight z)⟩ := by
  have hg' : ContDiff ℝ ∞ (fun w ↦ g.val (w - z)) :=
    g.property.1.comp (contDiff_id.sub contDiff_const)
  have hc' : HasCompactSupport (fun w ↦ g.val (w - z)) := g.property.2.comp_homeomorph (.subRight z)
  rw [Lp.ext_iff]; filter_upwards [Lp.coeFn_compMeasurePreserving (kpGen g) (subMp z),
    (subMp z).quasiMeasurePreserving.ae_eq_comp
      (memLp_kpTriple_of_hasCompactSupport (g.property.1.of_le (by simp)) g.property.2).coeFn_toLp,
    (memLp_kpTriple_of_hasCompactSupport (hg'.of_le (by simp)) hc').coeFn_toLp] with w hw1 hw2 hw3
  dsimp only [translateLpₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply] at hw1 hw2 ⊢; rw [hw1, hw2, hw3]
  have hfderiv1 : ∀ (u : E₂ → ℝ) (_ : Differentiable ℝ u) (v x : E₂),
      fderiv ℝ (fun t ↦ u (t - z)) x v = fderiv ℝ u (x - z) v := fun u hd v x ↦ by
    have hcomp := (hd (x - z)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)
    change HasFDerivAt (fun t ↦ u (t - z))
      ((fderiv ℝ u (x - z)).comp (ContinuousLinearMap.id ℝ E₂)) x at hcomp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_id]
  have hdiff0 := g.property.1.differentiable (by simp)
  have hdiff1 := ((g.property.1.fderiv_right (m := 1) (by simp)).clm_apply
    (contDiff_const (c := e₀))).differentiable (by simp)
  ext i; fin_cases i
  · change kpTriple g.val (w - z) 0 = kpTriple (fun w ↦ g.val (w - z)) w 0
    simp [hfderiv1 _ hdiff0 e₀ w]
  · change kpTriple g.val (w - z) 1 = kpTriple (fun w ↦ g.val (w - z)) w 1
    simp only [kpTriple_apply_one]
    rw [show (fun t ↦ fderiv ℝ (fun y ↦ g.val (y - z)) t e₀) = fun t ↦ fderiv ℝ g.val (t - z) e₀
      from funext fun t ↦ hfderiv1 _ hdiff0 e₀ t, hfderiv1 _ hdiff1 e₀ w]
  · change kpTriple g.val (w - z) 2 = kpTriple (fun w ↦ g.val (w - z)) w 2
    simp [hfderiv1 _ hdiff0 e₁ w]

private theorem translateLpₗᵢ_mem (z : E₂) {f : Lp F₃ 2 (volume : Measure E₂)}
    (hf : f ∈ kpGeneratorSubmodule) : translateLpₗᵢ z f ∈ kpGeneratorSubmodule := by
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (kpGeneratorSubmodule.isClosed.preimage (translateLpₗᵢ z).continuous) :
    kpGeneratorSubmodule.toSubmodule ≤
      Submodule.comap (translateLpₗᵢ z).toLinearMap kpGeneratorSubmodule.toSubmodule) hf
  rintro _ ⟨g, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearIsometry.coe_toLinearMap, translateLpₗᵢ_kpGen z g]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self _))

private theorem translateLpₗᵢ_neg_add (z : E₂) (f : Lp F₃ 2 (volume : Measure E₂)) :
    translateLpₗᵢ (-z) (translateLpₗᵢ z f) = f := by
  rw [Lp.ext_iff]; filter_upwards [Lp.coeFn_compMeasurePreserving (translateLpₗᵢ z f) (subMp (-z)),
    (subMp (-z)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (subMp z))] with w h1 h2
  dsimp only [translateLpₗᵢ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_apply] at h1 h2 ⊢; rw [h1, h2, sub_neg_eq_add, add_sub_cancel_right]

/-- Translation `u ↦ u(· - z)` as a linear isometry equivalence on `PlanarKPEnergy`. -/
def translate (z : E₂) : PlanarKPEnergy ≃ₗᵢ[ℝ] PlanarKPEnergy where
  toFun u := ⟨translateLpₗᵢ z u.toLp, translateLpₗᵢ_mem z u.mem_kpGeneratorSubmodule⟩
  invFun u := ⟨translateLpₗᵢ (-z) u.toLp, translateLpₗᵢ_mem (-z) u.mem_kpGeneratorSubmodule⟩
  left_inv u := toLp_injective (translateLpₗᵢ_neg_add z u.toLp)
  right_inv u := toLp_injective (by simpa [neg_neg] using translateLpₗᵢ_neg_add (-z) u.toLp)
  map_add' _ _ := toLp_injective (map_add (translateLpₗᵢ z) _ _)
  map_smul' c _ := toLp_injective (map_smul (translateLpₗᵢ z) c _)
  norm_map' u := by rw [← norm_toLp, ← norm_toLp u]; exact (translateLpₗᵢ z).norm_map u.toLp

private theorem translate_toLp (z : E₂) (u : PlanarKPEnergy) :
    (translate z u).toLp = translateLpₗᵢ z u.toLp := rfl

/-- Spatial translation preserves the `PlanarKPEnergy` norm. -/
theorem norm_translate (z : E₂) (u : PlanarKPEnergy) :
    ‖translate z u‖ = ‖u‖ := (translate z).norm_map u

/-- Spatial translation preserves the `PlanarKPEnergy` inner product. -/
theorem inner_translate_translate (z : E₂) (u v : PlanarKPEnergy) :
    ⟪translate z u, translate z v⟫_ℝ = ⟪u, v⟫_ℝ := (translate z).inner_map_map u v

@[simp] theorem translate_zero (u : PlanarKPEnergy) : translate 0 u = u := by
  refine toLp_injective ?_; rw [Lp.ext_iff]
  filter_upwards [Lp.coeFn_compMeasurePreserving u.toLp (subMp 0)] with w hw
  rw [translate_toLp]; change subCmp 0 u.toLp w = u.toLp w; simpa using hw

@[simp] theorem translate_symm (z : E₂) : (translate z).symm = translate (-z) :=
  LinearIsometryEquiv.ext fun _ ↦ toLp_injective rfl

private theorem translate_comp_ae (z : E₂) (u : PlanarKPEnergy) (i : Fin 3) :
    (projCLM i (translate z u).toLp : E₂ → ℝ) =ᵐ[volume] fun w ↦ (projCLM i u.toLp) (w - z) := by
  filter_upwards [projCLM_coeFn i (translate z u).toLp, Lp.coeFn_compMeasurePreserving u.toLp
    (subMp z), (subMp z).quasiMeasurePreserving.ae_eq_comp (projCLM_coeFn i u.toLp)]
    with w hw1 hw2 hw3
  dsimp only [Function.comp_apply] at hw3; rw [hw1, translate_toLp]
  change subCmp z u.toLp w i = _; rw [hw2, Function.comp_apply, hw3]

/-- The value component of `translate z u` agrees a.e. with `w ↦ u.val (w - z)`. -/
theorem translate_val_ae (z : E₂) (u : PlanarKPEnergy) :
    (translate z u).val =ᵐ[volume] fun w ↦ u.val (w - z) := translate_comp_ae z u 0

/-- The `∂_x` component of `translate z u` agrees a.e. with `w ↦ u.dx (w - z)`. -/
theorem translate_dx_ae (z : E₂) (u : PlanarKPEnergy) :
    (translate z u).dx =ᵐ[volume] fun w ↦ u.dx (w - z) := translate_comp_ae z u 1

/-- The `∂_x⁻¹ ∂_y` component of `translate z u` agrees a.e. with `w ↦ u.antiderivDy (w - z)`. -/
theorem translate_antiderivDy_ae (z : E₂) (u : PlanarKPEnergy) :
    (translate z u).antiderivDy =ᵐ[volume] fun w ↦ u.antiderivDy (w - z) := translate_comp_ae z u 2

end Translation

section WeightedForm

/-- Weighted bilinear form on `PlanarKPEnergy` associated with a potential `W : E₂ → ℝ`. -/
def weightedInner (W : E₂ → ℝ) (u v : PlanarKPEnergy) : ℝ :=
  ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ + ∫ z, W z * u.val z * v.val z

/-- Definitional unfolding lemma for `weightedInner`. -/
theorem weightedInner_def (W : E₂ → ℝ) (u v : PlanarKPEnergy) : weightedInner W u v =
    ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ + ∫ z, W z * u.val z * v.val z := by rfl

/-- Weighted squared energy norm `weightedNormSq W u = weightedInner W u u`. -/
def weightedNormSq (W : E₂ → ℝ) (u : PlanarKPEnergy) : ℝ := weightedInner W u u

/-- Definitional unfolding lemma for `weightedNormSq`. -/
theorem weightedNormSq_def (W : E₂ → ℝ) (u : PlanarKPEnergy) :
    weightedNormSq W u = weightedInner W u u := by rfl

private theorem integrable_weighted_mul {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {C : ℝ} (hWb : ∀ᵐ z ∂(volume : Measure E₂), |W z| ≤ C) (u v : PlanarKPEnergy) :
    Integrable (fun z ↦ W z * u.val z * v.val z) (volume : Measure E₂) := by
  refine Integrable.mono' (((Lp.memLp u.val).integrable_mul (Lp.memLp v.val)).norm.const_mul
      (max C 0)) ((hWm.mul (Lp.aestronglyMeasurable u.val)).mul (Lp.aestronglyMeasurable v.val))
    (hWb.mono fun z hz ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, mul_assoc, ← norm_mul (u.val z) (v.val z)]
  exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left C 0)) (norm_nonneg _)

/-- Symmetry of the weighted bilinear form `weightedInner W`. -/
theorem weightedInner_symm (W : E₂ → ℝ) (u v : PlanarKPEnergy) :
    weightedInner W u v = weightedInner W v u := by
  rw [weightedInner_def, weightedInner_def, real_inner_comm u.dx v.dx,
    real_inner_comm u.antiderivDy v.antiderivDy]
  congr 1; exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)

@[simp] theorem weightedInner_zero_left (W : E₂ → ℝ) (v : PlanarKPEnergy) :
    weightedInner W 0 v = 0 := by
  rw [weightedInner_def, dx_zero, antiderivDy_zero, inner_zero_left, inner_zero_left, zero_add,
    zero_add]; exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 volume).mono fun z hz ↦ by
    dsimp only; rw [val_zero, hz, Pi.zero_apply, mul_zero, zero_mul])

@[simp] theorem weightedInner_zero_right (W : E₂ → ℝ) (u : PlanarKPEnergy) :
    weightedInner W u 0 = 0 := by rw [weightedInner_symm, weightedInner_zero_left]

@[simp] theorem weightedNormSq_zero (W : E₂ → ℝ) :
    weightedNormSq W 0 = 0 := weightedInner_zero_left W 0

/-- Left additivity of `weightedInner W` for essentially bounded measurable potentials `W`. -/
theorem weightedInner_add_left {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {C : ℝ} (hWb : ∀ᵐ z ∂(volume : Measure E₂), |W z| ≤ C) (u₁ u₂ v : PlanarKPEnergy) :
    weightedInner W (u₁ + u₂) v = weightedInner W u₁ v + weightedInner W u₂ v := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, dx_add, antiderivDy_add,
    inner_add_left, inner_add_left]
  have heq : (fun z ↦ W z * (u₁ + u₂).val z * v.val z) =ᵐ[volume]
      fun z ↦ W z * u₁.val z * v.val z + W z * u₂.val z * v.val z :=
    (Lp.coeFn_add u₁.val u₂.val).mono fun z hz ↦ by dsimp only; rw [val_add, hz, Pi.add_apply]; ring
  rw [integral_congr_ae heq, integral_add (integrable_weighted_mul hWm hWb u₁ v)
    (integrable_weighted_mul hWm hWb u₂ v)]; ring

/-- Right additivity of `weightedInner W` for essentially bounded measurable potentials `W`. -/
theorem weightedInner_add_right {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {C : ℝ} (hWb : ∀ᵐ z ∂(volume : Measure E₂), |W z| ≤ C) (u v₁ v₂ : PlanarKPEnergy) :
    weightedInner W u (v₁ + v₂) = weightedInner W u v₁ + weightedInner W u v₂ := by
  rw [weightedInner_symm, weightedInner_add_left hWm hWb, weightedInner_symm W v₁ u,
    weightedInner_symm W v₂ u]

/-- Left scalar homogeneity of `weightedInner W`. -/
theorem weightedInner_smul_left (W : E₂ → ℝ) (c : ℝ) (u v : PlanarKPEnergy) :
    weightedInner W (c • u) v = c * weightedInner W u v := by
  rw [weightedInner_def, weightedInner_def, dx_smul, antiderivDy_smul, inner_smul_left,
    inner_smul_left]
  have heq : (fun z ↦ W z * (c • u).val z * v.val z) =ᵐ[volume]
      fun z ↦ c * (W z * u.val z * v.val z) := (Lp.coeFn_smul c u.val).mono fun z hz ↦ by
    dsimp only; rw [val_smul, hz, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae heq, integral_const_mul]; simp only [conj_trivial]; ring

/-- Right scalar homogeneity of `weightedInner W`. -/
theorem weightedInner_smul_right (W : E₂ → ℝ) (c : ℝ) (u v : PlanarKPEnergy) :
    weightedInner W u (c • v) = c * weightedInner W u v := by
  rw [weightedInner_symm, weightedInner_smul_left, weightedInner_symm]

/-- Left negation identity for `weightedInner W`. -/
theorem weightedInner_neg_left (W : E₂ → ℝ) (u v : PlanarKPEnergy) :
    weightedInner W (-u) v = -weightedInner W u v := by
  simpa using weightedInner_smul_left W (-1) u v

/-- Right negation identity for `weightedInner W`. -/
theorem weightedInner_neg_right (W : E₂ → ℝ) (u v : PlanarKPEnergy) :
    weightedInner W u (-v) = -weightedInner W u v := by
  simpa using weightedInner_smul_right W (-1) u v

/-- Left subtraction identity for `weightedInner W` with essentially bounded `W`. -/
theorem weightedInner_sub_left {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {C : ℝ} (hWb : ∀ᵐ z ∂(volume : Measure E₂), |W z| ≤ C) (u₁ u₂ v : PlanarKPEnergy) :
    weightedInner W (u₁ - u₂) v = weightedInner W u₁ v - weightedInner W u₂ v := by
  rw [sub_eq_add_neg, weightedInner_add_left hWm hWb, weightedInner_neg_left, ← sub_eq_add_neg]

/-- Right subtraction identity for `weightedInner W` with essentially bounded `W`. -/
theorem weightedInner_sub_right {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {C : ℝ} (hWb : ∀ᵐ z ∂(volume : Measure E₂), |W z| ≤ C) (u v₁ v₂ : PlanarKPEnergy) :
    weightedInner W u (v₁ - v₂) = weightedInner W u v₁ - weightedInner W u v₂ := by
  rw [sub_eq_add_neg, weightedInner_add_right hWm hWb, weightedInner_neg_right, ← sub_eq_add_neg]

@[simp] theorem weightedNormSq_neg (W : E₂ → ℝ) (u : PlanarKPEnergy) :
    weightedNormSq W (-u) = weightedNormSq W u := by
  simp [weightedNormSq_def, weightedInner_neg_left, weightedInner_neg_right]

/-- Quadratic scaling of `weightedNormSq W` under scalar multiplication. -/
theorem weightedNormSq_smul (W : E₂ → ℝ) (c : ℝ) (u : PlanarKPEnergy) :
    weightedNormSq W (c • u) = c ^ 2 * weightedNormSq W u := by
  rw [weightedNormSq_def, weightedInner_smul_left, weightedInner_smul_right, ← mul_assoc, sq,
    weightedNormSq_def]

/-- Nonnegativity of `weightedNormSq W u` whenever `0 ≤ W` almost everywhere. -/
theorem weightedNormSq_nonneg {W : E₂ → ℝ} (hW : ∀ᵐ z ∂(volume : Measure E₂), 0 ≤ W z)
    (u : PlanarKPEnergy) : 0 ≤ weightedNormSq W u :=
  add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
    (integral_nonneg_of_ae (hW.mono fun _ hz ↦ by
      change 0 ≤ _; dsimp only; rw [mul_assoc]; exact mul_nonneg hz (mul_self_nonneg _)))

/-- Two-sided norm equivalence for `weightedNormSq W` when `0 < V₀ ≤ W z ≤ V₁` almost
everywhere. -/
theorem weightedNormSq_equiv {W : E₂ → ℝ} (hWm : AEStronglyMeasurable W volume)
    {V₀ V₁ : ℝ} (hV₀ : 0 < V₀) (hlo : ∀ᵐ z ∂(volume : Measure E₂), V₀ ≤ W z)
    (hhi : ∀ᵐ z ∂(volume : Measure E₂), W z ≤ V₁) (u : PlanarKPEnergy) :
    0 < min 1 V₀ ∧ min 1 V₀ * ‖u‖ ^ 2 ≤ weightedNormSq W u ∧
      weightedNormSq W u ≤ max 1 V₁ * ‖u‖ ^ 2 := by
  have hintW := integrable_weighted_mul hWm ((hlo.and hhi).mono fun z ⟨_, _⟩ ↦ abs_le.mpr
    ⟨by linarith [neg_abs_le V₀, le_max_left |V₀| |V₁|],
     by linarith [le_abs_self V₁, le_max_right |V₀| |V₁|]⟩) u u
  have hint_sq : Integrable (fun z ↦ (u.val z) ^ 2) volume := (Lp.memLp u.val).integrable_sq
  have hval_sq : ‖u.val‖ ^ 2 = ∫ z, (u.val z) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun z ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
  have hlo_int : V₀ * ‖u.val‖ ^ 2 ≤ ∫ z, W z * u.val z * u.val z := by
    rw [hval_sq, ← integral_const_mul]
    exact integral_mono_ae (hint_sq.const_mul V₀) hintW (hlo.mono fun z hz ↦ by
      dsimp only; rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hz (sq_nonneg _))
  have hhi_int : ∫ z, W z * u.val z * u.val z ≤ V₁ * ‖u.val‖ ^ 2 := by
    rw [hval_sq, ← integral_const_mul]
    exact integral_mono_ae hintW (hint_sq.const_mul V₁) (hhi.mono fun z hz ↦ by
      dsimp only; rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hz (sq_nonneg _))
  have hw_eq : weightedNormSq W u =
      ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2 + ∫ z, W z * u.val z * u.val z := by
    rw [weightedNormSq_def, weightedInner_def, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
  have hnorm : ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖u.dx‖ ^ 2 + ‖u.antiderivDy‖ ^ 2 := norm_sq_eq u
  refine ⟨lt_min one_pos hV₀, ?_, ?_⟩
  · calc min 1 V₀ * ‖u‖ ^ 2 = min 1 V₀ * ‖u.val‖ ^ 2 + min 1 V₀ * ‖u.dx‖ ^ 2 +
          min 1 V₀ * ‖u.antiderivDy‖ ^ 2 := by rw [hnorm]; ring
      _ ≤ V₀ * ‖u.val‖ ^ 2 + 1 * ‖u.dx‖ ^ 2 + 1 * ‖u.antiderivDy‖ ^ 2 := by
          gcongr; exacts [min_le_right _ _, min_le_left _ _, min_le_left _ _]
      _ ≤ weightedNormSq W u := by linarith
  · calc weightedNormSq W u ≤ 1 * ‖u.dx‖ ^ 2 + 1 * ‖u.antiderivDy‖ ^ 2 + V₁ * ‖u.val‖ ^ 2 := by
          linarith
      _ ≤ max 1 V₁ * ‖u.dx‖ ^ 2 + max 1 V₁ * ‖u.antiderivDy‖ ^ 2 + max 1 V₁ * ‖u.val‖ ^ 2 := by
          gcongr; exacts [le_max_left _ _, le_max_left _ _, le_max_right _ _]
      _ = max 1 V₁ * ‖u‖ ^ 2 := by rw [hnorm]; ring

end WeightedForm

section PDEBridge

/-- Weak KP-II integration-by-parts bridge (unshifted `∂_x⁴ - ∂_y²` form) on Schwartz space. -/
theorem integral_fourth_deriv_sub_dyy_of_weak_schwartz {u : PlanarKPEnergy} {W H : E₂ → ℝ}
    (hweak : ∀ g : 𝓢(E₂, ℝ),
      ⟪u.dx, (ofSchwartz g).dx⟫_ℝ + ⟪u.antiderivDy, (ofSchwartz g).antiderivDy⟫_ℝ +
          ∫ z, W z * u.val z * (ofSchwartz g).val z =
        ∫ z, H z * (ofSchwartz g).val z) (φ : 𝓢(E₂, ℝ))
    (hW : Integrable (fun z ↦ W z * u.val z * ∂_{e₀} (∂_{e₀} φ) z) volume)
    (hH : Integrable (fun z ↦ H z * ∂_{e₀} (∂_{e₀} φ) z) volume) :
    ∫ z, u.val z * (∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z - ∂_{e₁} (∂_{e₁} φ) z) =
      ∫ z, (W z * u.val z - H z) * ∂_{e₀} (∂_{e₀} φ) z := by
  have heq := hweak (∂_{e₀} φ)
  have hdx : ⟪u.dx, (ofSchwartz (∂_{e₀} φ)).dx⟫_ℝ =
      -∫ z, u.val z * ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z := by
    rw [ofSchwartz_dx, lp_inner_schwartz_eq, integral_dx_mul_schwartz]
  have hdy : ⟪u.antiderivDy, (ofSchwartz (∂_{e₀} φ)).antiderivDy⟫_ℝ =
      ∫ z, u.val z * ∂_{e₁} (∂_{e₁} φ) z := by
    rw [ofSchwartz_antiderivDy, lp_inner_schwartz_eq]
    simp_rw [SchwartzMap.lineDerivOp_comm φ e₁ e₀]
    exact integral_antiderivDy_mul_lineDeriv_schwartz u (∂_{e₁} φ)
  have hW_eq : ∫ z, W z * u.val z * (ofSchwartz (∂_{e₀} φ)).val z =
      ∫ z, W z * u.val z * ∂_{e₀} (∂_{e₀} φ) z :=
    integral_congr_ae ((ofSchwartz_val_ae (∂_{e₀} φ)).mono fun z hz ↦ by dsimp only; rw [hz])
  have hH_eq : ∫ z, H z * (ofSchwartz (∂_{e₀} φ)).val z = ∫ z, H z * ∂_{e₀} (∂_{e₀} φ) z :=
    integral_congr_ae ((ofSchwartz_val_ae (∂_{e₀} φ)).mono fun z hz ↦ by dsimp only; rw [hz])
  rw [hdx, hdy, hW_eq, hH_eq] at heq
  have hL : ∫ z, u.val z * (∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z - ∂_{e₁} (∂_{e₁} φ) z) =
      (∫ z, u.val z * ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z) -
        ∫ z, u.val z * ∂_{e₁} (∂_{e₁} φ) z := by
    simp_rw [mul_sub]; exact integral_sub ((Lp.memLp u.val).integrable_mul
      ((∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ)))).memLp 2 two_ne_zero volume))
      ((Lp.memLp u.val).integrable_mul ((∂_{e₁} (∂_{e₁} φ)).memLp 2 two_ne_zero volume))
  have hR : ∫ z, (W z * u.val z - H z) * ∂_{e₀} (∂_{e₀} φ) z =
      (∫ z, W z * u.val z * ∂_{e₀} (∂_{e₀} φ) z) - ∫ z, H z * ∂_{e₀} (∂_{e₀} φ) z := by
    simp_rw [sub_mul]; exact integral_sub hW hH
  linarith [heq, hL, hR]

/-- Weak KP-II integration-by-parts bridge (shifted `-Δ + ∂_x⁴` form) on Schwartz space. -/
theorem integral_sub_laplacian_add_fourth_deriv_of_weak_schwartz
    {u : PlanarKPEnergy} {W H : E₂ → ℝ}
    (hweak : ∀ g : 𝓢(E₂, ℝ),
      ⟪u.dx, (ofSchwartz g).dx⟫_ℝ + ⟪u.antiderivDy, (ofSchwartz g).antiderivDy⟫_ℝ +
          ∫ z, W z * u.val z * (ofSchwartz g).val z =
        ∫ z, H z * (ofSchwartz g).val z) (φ : 𝓢(E₂, ℝ))
    (hW : Integrable (fun z ↦ W z * u.val z * ∂_{e₀} (∂_{e₀} φ) z) volume)
    (hH : Integrable (fun z ↦ H z * ∂_{e₀} (∂_{e₀} φ) z) volume) :
    ∫ z, u.val z * (-Δ φ z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z) =
      ∫ z, ((W z - 1) * u.val z - H z) * ∂_{e₀} (∂_{e₀} φ) z := by
  have hunshift := integral_fourth_deriv_sub_dyy_of_weak_schwartz hweak φ hW hH
  have hlap : ∀ z : E₂, Δ φ z = ∂_{e₀} (∂_{e₀} φ) z + ∂_{e₁} (∂_{e₁} φ) z := fun z ↦ by
    simp only [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ),
      Fin.sum_univ_two, EuclideanSpace.basisFun_apply, add_apply]
  have hint_x2 : Integrable (fun z ↦ u.val z * ∂_{e₀} (∂_{e₀} φ) z) volume :=
    (Lp.memLp u.val).integrable_mul ((∂_{e₀} (∂_{e₀} φ)).memLp 2 two_ne_zero volume)
  have hL : ∫ z, u.val z * (-Δ φ z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z) =
      (∫ z, u.val z * (∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ))) z - ∂_{e₁} (∂_{e₁} φ) z)) -
        ∫ z, u.val z * ∂_{e₀} (∂_{e₀} φ) z := by
    rw [← integral_sub ((((Lp.memLp u.val).integrable_mul
        ((∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φ)))).memLp 2 two_ne_zero volume)).sub
      ((Lp.memLp u.val).integrable_mul ((∂_{e₁} (∂_{e₁} φ)).memLp 2 two_ne_zero volume))).congr
      (.of_forall fun z ↦ by simp only [Pi.sub_apply, Pi.mul_apply]; ring)) hint_x2]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [hlap z]; ring)
  have hR : ∫ z, ((W z - 1) * u.val z - H z) * ∂_{e₀} (∂_{e₀} φ) z =
      (∫ z, (W z * u.val z - H z) * ∂_{e₀} (∂_{e₀} φ) z) -
        ∫ z, u.val z * ∂_{e₀} (∂_{e₀} φ) z := by
    rw [← integral_sub ((hW.sub hH).congr (.of_forall fun z ↦ by simp only [Pi.sub_apply]; ring))
      hint_x2]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
  linarith [hunshift, hL, hR]

/-- Weak KP-II integration-by-parts bridge for `φ ∈ C_c^∞(ℝ²)` when testing against
`ofCompactSupport`. -/
theorem integral_sub_laplacian_add_fourth_deriv_of_weak_compactSupport
    {u : PlanarKPEnergy} {W H : E₂ → ℝ}
    (hweak : ∀ (g : E₂ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
      ⟪u.dx, (ofCompactSupport hg hc).dx⟫_ℝ +
          ⟪u.antiderivDy, (ofCompactSupport hg hc).antiderivDy⟫_ℝ +
          ∫ z, W z * u.val z * (ofCompactSupport hg hc).val z =
        ∫ z, H z * (ofCompactSupport hg hc).val z)
    (hWm : AEStronglyMeasurable W volume) {C : ℝ} (hWb : ∀ᵐ z ∂volume, |W z| ≤ C)
    (hH_int : ∀ v : PlanarKPEnergy, Integrable (fun z ↦ H z * v.val z) volume)
    (hH_cont : Continuous (fun v : PlanarKPEnergy ↦ ∫ z, H z * v.val z))
    {φ : E₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    let φs : 𝓢(E₂, ℝ) := hφc.toSchwartzMap hφ
    ∫ z, u.val z * (-Δ φs z + ∂_{e₀} (∂_{e₀} (∂_{e₀} (∂_{e₀} φs))) z) =
      ∫ z, ((W z - 1) * u.val z - H z) * ∂_{e₀} (∂_{e₀} φs) z := by
  intro φs
  have hWu_mem : MemLp (fun z ↦ W z * u.val z) 2 (volume : Measure E₂) := by
    refine ((Lp.memLp u.val).const_mul (max C 0)).mono
      (hWm.mul (Lp.aestronglyMeasurable u.val)) (hWb.mono fun z hz ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_max_left C 0)) (abs_nonneg _)
  set Wu : Lp ℝ 2 (volume : Measure E₂) := hWu_mem.toLp _
  have hWu_eq : ∀ w : PlanarKPEnergy, ∫ z, W z * u.val z * w.val z = ⟪Wu, w.val⟫_ℝ := fun w ↦ by
    rw [L2.inner_def]; refine integral_congr_ae (hWu_mem.coeFn_toLp.mono fun z hz ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]
  have hweak_all : ∀ v : PlanarKPEnergy,
      ⟪u.dx, v.dx⟫_ℝ + ⟪u.antiderivDy, v.antiderivDy⟫_ℝ + ∫ z, W z * u.val z * v.val z =
        ∫ z, H z * v.val z := by
    have hcont : Continuous (fun w : PlanarKPEnergy ↦
        ⟪u.dx, w.dx⟫_ℝ + ⟪u.antiderivDy, w.antiderivDy⟫_ℝ + ∫ z, W z * u.val z * w.val z) := by
      simp_rw [hWu_eq, ← dxCLM_apply, ← antiderivDyCLM_apply, ← valCLM_apply]; fun_prop
    have hsub : Set.range (fun g : {g : E₂ → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g} ↦
        ofCompactSupport g.property.1 g.property.2) ⊆
        {w : PlanarKPEnergy |
          ⟪u.dx, w.dx⟫_ℝ + ⟪u.antiderivDy, w.antiderivDy⟫_ℝ + ∫ z, W z * u.val z * w.val z =
            ∫ z, H z * w.val z} := by rintro _ ⟨⟨g, hg, hc⟩, rfl⟩; exact hweak g hg hc
    exact fun v ↦ ((isClosed_eq hcont hH_cont).closure_subset_iff.mpr hsub)
      (by rw [denseRange_ofCompactSupport.closure_eq]; exact Set.mem_univ v)
  exact integral_sub_laplacian_add_fourth_deriv_of_weak_schwartz (fun g ↦ hweak_all (ofSchwartz g))
    φs ((integrable_weighted_mul hWm hWb u (ofSchwartz (∂_{e₀} φs))).congr
      ((ofSchwartz_val_ae (∂_{e₀} φs)).mono fun z hz ↦ by dsimp only; rw [hz]))
    ((hH_int (ofSchwartz (∂_{e₀} φs))).congr
      ((ofSchwartz_val_ae (∂_{e₀} φs)).mono fun z hz ↦ by dsimp only; rw [hz]))

end PDEBridge

section Witnesses

/-- Positive non-vacuity witness via `ContDiffBump (0 : E₂)`. -/
theorem exists_nonzero_ofCompactSupport :
    ∃ u : PlanarKPEnergy, u ≠ 0 ∧ 0 < ‖u.val‖ ∧ 0 < ‖u‖ := by
  let b : ContDiffBump (0 : E₂) := ⟨1, 2, one_pos, one_lt_two⟩
  let u := ofCompactSupport b.contDiff b.hasCompactSupport; let f : ℝ → ℝ := fun t ↦ b (t • e₀)
  have hfd : Differentiable ℝ f :=
    ((b.contDiff (n := 1)).differentiable one_ne_zero).comp (differentiable_id.smul_const e₀)
  have hf0 : f 0 = 1 := by simpa [f] using b.one_of_mem_closedBall (by dsimp only [b]; simp)
  have hf2 : f 2 = 0 := Function.notMem_support.mp (by
    change (2 : ℝ) • e₀ ∉ Function.support b
    rw [b.support_eq, mem_ball_zero_iff, norm_smul]; dsimp only [b]; simp)
  obtain ⟨t, _, ht⟩ := exists_deriv_eq_slope f zero_lt_two hfd.continuous.continuousOn
    hfd.differentiableOn
  have hdt : deriv f t = fderiv ℝ b (t • e₀) e₀ :=
    (by
      simpa [f, Function.comp_def] using
        (((b.contDiff (n := 1)).differentiable one_ne_zero (t • e₀)).hasFDerivAt.comp t
          ((hasFDerivAt_id t).smul_const e₀)).hasDerivAt :
      HasDerivAt f (fderiv ℝ b (t • e₀) e₀) t).deriv
  have hne : fderiv ℝ b (t • e₀) e₀ ≠ 0 := by rw [← hdt, ht, hf2, hf0]; norm_num
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp (((b.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const).continuousAt (|fderiv ℝ b (t • e₀) e₀| / 2)
    (half_pos (abs_pos.mpr hne))
  have hpos : 0 < ‖u.val‖ := by
    by_contra hle
    have huae : (u.val : E₂ → ℝ) =ᵐ[volume] 0 := by
      rw [norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))]
      exact Lp.coeFn_zero ℝ 2 volume
    have hz_ae : ∀ᵐ z ∂(volume : Measure E₂), fderiv ℝ b z e₀ = 0 :=
      ((ofCompactSupport_val_ae b.contDiff b.hasCompactSupport).and huae).mono fun z ⟨h1, h2⟩ ↦
        by dsimp only at h1; rw [← h1, h2, Pi.zero_apply]
    obtain ⟨z, hzb, hz0⟩ : ∃ z ∈ ball (t • e₀) r, fderiv ℝ b z e₀ = 0 := by
      by_contra hn; push Not at hn
      exact (measure_ball_pos volume (t • e₀) hr).ne'
        (measure_mono_null (fun _ hz ↦ hn _ hz) (ae_iff.mp hz_ae))
    have hd := hball (by simpa [dist_eq_norm] using hzb)
    rw [Real.dist_eq, hz0, zero_sub, abs_neg] at hd; linarith [abs_pos.mpr hne]
  exact ⟨u, norm_pos_iff.mp (lt_of_lt_of_le hpos (norm_val_le u)), hpos,
    lt_of_lt_of_le hpos (norm_val_le u)⟩

/-- `PlanarKPEnergy` is nontrivial, witnessed by `exists_nonzero_ofCompactSupport`. -/
instance instNontrivial : Nontrivial PlanarKPEnergy :=
  let ⟨u, hu, _, _⟩ := exists_nonzero_ofCompactSupport; ⟨⟨u, 0, hu⟩⟩

private def planarToProd : E₂ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem volume_preserving_planarToProd :
    MeasurePreserving planarToProd (volume : Measure E₂) (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem planarToProd_symm_apply (x y : ℝ) :
    planarToProd.symm (x, y) = WithLp.toLp 2 ![x, y] := by ext i; fin_cases i <;> rfl

private theorem bump_prod_fderiv_e₀ (χ : ContDiffBump (0 : ℝ)) {R : ℝ} (z : E₂)
    (hsm : ContDiff ℝ ∞ (fun w : E₂ ↦ χ ((w 0 - 1) / R ^ 2) * χ (w 1 / R))) :
    fderiv ℝ (fun w : E₂ ↦ χ ((w 0 - 1) / R ^ 2) * χ (w 1 / R)) z e₀ =
      χ (z 1 / R) * deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (z 0) := by
  let φfun : E₂ → ℝ := fun w ↦ χ ((w 0 - 1) / R ^ 2) * χ (w 1 / R)
  have h1 : HasDerivAt (fun t : ℝ ↦ φfun (z + t • e₀)) (fderiv ℝ φfun z e₀) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add z
    have hfd := (hsm.differentiable (by simp) (z + (0 : ℝ) • e₀)).hasFDerivAt
    simpa [φfun, Function.comp_def] using hfd.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun t : ℝ ↦ φfun (z + t • e₀))
      (χ (z 1 / R) * deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (z 0)) 0 := by
    have h1d : HasDerivAt (fun t : ℝ ↦ χ ((t - 1) / R ^ 2))
        (deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (z 0)) (z 0 + 0) := by
      rw [add_zero]; exact (((χ.contDiff (n := 1)).differentiable one_ne_zero).fun_comp
        ((differentiable_id.sub_const 1).div_const (R ^ 2)) (z 0)).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ ↦ χ ((z 0 + t - 1) / R ^ 2) * χ (z 1 / R))
        (χ (z 1 / R) * deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (z 0)) 0 := by
      have hadd : HasDerivAt (fun t : ℝ ↦ z 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      simpa [mul_comm] using (h1d.comp (0 : ℝ) hadd).mul_const (χ (z 1 / R))
    exact hc.congr_of_eventuallyEq (.of_forall fun t ↦ by
      simp [φfun, PiLp.add_apply, PiLp.smul_apply])
  exact h1.unique h2

private theorem bump_deriv_integral_eq_one (χ : ContDiffBump (0 : ℝ))
    (hrIn : χ.rIn = 1 / 4) (hrOut : χ.rOut = 1 / 2) {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2)
    {y : ℝ} (hy : y ∈ Set.Ioo (-R / 2) (R / 2)) :
    ∫ x : ℝ, (ball (0 : E₂) 1).indicator
      (fun w ↦ deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (w 0)) (planarToProd.symm (x, y)) = 1 := by
  have hy_abs : |y| < R / 2 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hy2 : y ^ 2 ≤ R ^ 2 / 4 := by
    have := sq_le_sq' (by linarith [abs_nonneg y]) hy_abs.le; rw [sq_abs] at this; linarith
  have hRsq : R ^ 2 ≤ 1 / 4 := by nlinarith
  let a : ℝ := Real.sqrt (1 - y ^ 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have ha_le1 : a ≤ 1 := Real.sqrt_le_one.mpr (by linarith [sq_nonneg y])
  have ha_lb : 1 - R ^ 2 / 4 ≤ a := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (R ^ 2)])
  have heq : (fun x : ℝ ↦ (ball (0 : E₂) 1).indicator (fun w ↦
      deriv (fun t ↦ χ ((t - 1) / R ^ 2)) (w 0)) (planarToProd.symm (x, y))) =
      (Set.Ioo (-a) a).indicator (fun t ↦ deriv (fun s ↦ χ ((s - 1) / R ^ 2)) t) := by
    ext x; have hmem : planarToProd.symm (x, y) ∈ ball (0 : E₂) 1 ↔ x ∈ Set.Ioo (-a) a := by
      rw [planarToProd_symm_apply, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      refine ⟨fun hlt ↦ ?_, fun hm ↦ ?_⟩
      · have hx2 : x ^ 2 < a ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; linarith
        exact abs_lt.mp ((sq_lt_sq.mp hx2).trans_eq (abs_of_pos ha_pos))
      · have hx2 : x ^ 2 < a ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos ha_pos]; exact abs_lt.mpr hm)
        rw [Real.sq_sqrt (by nlinarith)] at hx2; linarith
    by_cases hx : x ∈ Set.Ioo (-a) a
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, planarToProd_symm_apply]; rfl
    · rw [indicator_of_notMem (fun h ↦ hx (hmem.mp h)), indicator_of_notMem hx]
  rw [heq, integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
  have hcd : ContDiff ℝ 1 (fun s ↦ χ ((s - 1) / R ^ 2)) :=
    (χ.contDiff (n := 1)).comp ((contDiff_id.sub contDiff_const).div_const _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (((χ.contDiff (n := 1)).differentiable one_ne_zero).fun_comp
        ((differentiable_id.sub_const 1).div_const (R ^ 2)) t).hasDerivAt)
    ((by simpa [fderiv_eq_smul_deriv] using hcd.continuous_deriv le_rfl :
      Continuous (fun t ↦ deriv (fun s ↦ χ ((s - 1) / R ^ 2)) t)).intervalIntegrable _ _)]
  have hleft : χ ((-a - 1) / R ^ 2) = 0 := Function.notMem_support.mp (by
    rw [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hR_pos),
      not_lt, le_div_iff₀ (sq_pos_of_pos hR_pos), hrOut, abs_of_neg (by linarith)]
    nlinarith [sq_nonneg R])
  have hright : χ ((a - 1) / R ^ 2) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hR_pos),
      div_le_iff₀ (sq_pos_of_pos hR_pos), hrIn, abs_of_nonpos (by linarith)]; linarith)
  rw [hright, hleft, sub_zero]

private theorem bump_prod_norm_sq_le (χ : ContDiffBump (0 : ℝ))
    (hrOut : χ.rOut = 1 / 2) {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2) :
    let φfun : E₂ → ℝ := fun z ↦ χ ((z 0 - 1) / R ^ 2) * χ (z 1 / R)
    ∃ (hφ_smooth : ContDiff ℝ ∞ φfun) (hφ_supp : HasCompactSupport φfun),
      ‖(hφ_supp.toSchwartzMap hφ_smooth).toLp 2 volume‖ ^ 2 ≤ R ^ 3 := by
  intro φfun
  have hφ_smooth : ContDiff ℝ ∞ φfun :=
    (χ.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.sub
      contDiff_const).div_const _)).mul
      (χ.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.div_const _))
  have hsupp_box : ∀ z : E₂, φfun z ≠ 0 → |z 0 - 1| < R ^ 2 / 2 ∧ |z 1| < R / 2 := fun z hz ↦ by
    have h0 := left_ne_zero_of_mul hz; have h1 := right_ne_zero_of_mul hz
    change _ ∈ Function.support (χ : ℝ → ℝ) at h0 h1
    rw [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hR_pos), div_lt_iff₀ (sq_pos_of_pos hR_pos), hrOut] at h0
    rw [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos,
      div_lt_iff₀ hR_pos, hrOut] at h1
    exact ⟨by linarith, by linarith⟩
  have hφ_supp : HasCompactSupport φfun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E₂) 4) fun z hz ↦ by
      obtain ⟨hz0, hz1⟩ := hsupp_box z (Function.mem_support.mp hz)
      have hRsq : R ^ 2 ≤ 1 / 4 := by nlinarith
      have h0 : |z 0| ≤ 2 := by
        have := abs_sub_abs_le_abs_sub (z 0) 1; linarith [abs_one (α := ℝ)]
      have h1 : |z 1| ≤ 1 := by linarith
      have h0sq : z 0 ^ 2 ≤ 4 := by
        nlinarith [sq_abs (z 0), mul_le_mul h0 h0 (abs_nonneg _) (by norm_num)]
      have h1sq : z 1 ^ 2 ≤ 1 := by
        nlinarith [sq_abs (z 1), mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)]
      rw [mem_closedBall_zero_iff]; refine le_of_sq_le_sq ?_ (by norm_num)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
  refine ⟨hφ_smooth, hφ_supp, ?_⟩
  let φ : 𝓢(E₂, ℝ) := hφ_supp.toSchwartzMap hφ_smooth
  have hm : MeasurableSet (Set.Icc (1 - R ^ 2 / 2) (1 + R ^ 2 / 2) ×ˢ Set.Icc (-R / 2) (R / 2)) :=
    measurableSet_Icc.prod measurableSet_Icc
  let box : Set E₂ := planarToProd ⁻¹'
    (Set.Icc (1 - R ^ 2 / 2) (1 + R ^ 2 / 2) ×ˢ Set.Icc (-R / 2) (R / 2))
  have hvol : volume.real box = R ^ 3 := by
    rw [Measure.real, volume_preserving_planarToProd.measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by nlinarith),
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hint_box : Integrable (box.indicator (fun _ ↦ (1 : ℝ))) volume := by
    rw [integrable_indicator_iff (hm.preimage planarToProd.measurable)]
    refine integrableOn_const ?_
    rw [volume_preserving_planarToProd.measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hae : (fun z ↦ (φ.toLp 2 volume) z * φ z) =ᵐ[volume] fun z ↦ (φfun z) ^ 2 :=
    (φ.coeFn_toLp (p := 2) two_ne_zero volume).mono fun z hz ↦ by dsimp only; rw [hz, sq]; rfl
  rw [← real_inner_self_eq_norm_sq, lp_inner_schwartz_eq, integral_congr_ae hae]
  calc ∫ z, (φfun z) ^ 2 ≤ ∫ z, box.indicator (fun _ ↦ (1 : ℝ)) z := by
        refine integral_mono ((φ.memLp 2 two_ne_zero volume).integrable_sq) hint_box fun z ↦ ?_
        by_cases hzm : z ∈ box
        · rw [indicator_of_mem hzm]
          have h01 : 0 ≤ φfun z ∧ φfun z ≤ 1 := ⟨mul_nonneg χ.nonneg χ.nonneg,
            by simpa using mul_le_mul χ.le_one χ.le_one χ.nonneg zero_le_one⟩
          nlinarith
        · have h0 : φfun z = 0 := by
            by_contra hne; obtain ⟨hz0, hz1⟩ := hsupp_box z hne; rw [abs_lt] at hz0 hz1
            have hp : planarToProd z = (z 0, z 1) := rfl; rw [Set.mem_preimage, hp] at hzm
            exact hzm ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          rw [h0, zero_pow two_ne_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) z
    _ = R ^ 3 := by
        rw [integral_indicator (hm.preimage planarToProd.measurable), setIntegral_const,
          smul_eq_mul, mul_one, hvol]

/-- Negative witness: `1_{B(0, 1)} ∈ L²(ℝ²)` has no `L²` weak `∂_x` derivative, so it is not in
`Set.range PlanarKPEnergy.val`. -/
theorem indicator_ball_not_mem_range_val :
    let f₀ : E₂ → ℝ := (ball (0 : E₂) 1).indicator (fun _ ↦ 1)
    ∃ (hf₀ : MemLp f₀ 2 (volume : Measure E₂)), hf₀.toLp f₀ ∉ Set.range PlanarKPEnergy.val := by
  intro f₀
  have hf₀ : MemLp f₀ 2 (volume : Measure E₂) := memLp_indicator_const 2
    (measurableSet_ball : MeasurableSet (ball (0 : E₂) 1)).nullMeasurableSet 1
    (Or.inr measure_ball_lt_top.ne)
  refine ⟨hf₀, ?_⟩; rintro ⟨u, hu⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let R : ℝ := min (1 / 2) (1 / (4 * (‖u.dx‖ + 1) ^ 2))
  have hR_pos : 0 < R := lt_min (by norm_num) (by positivity)
  have hR_le : R ≤ 1 / 2 := min_le_left _ _
  have hR_bound : ‖u.dx‖ * Real.sqrt R < 1 / 2 := by
    have hsq : Real.sqrt R ≤ 1 / (2 * (‖u.dx‖ + 1)) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, (min_le_right _ _).trans_eq (by field_simp; ring)⟩
    calc ‖u.dx‖ * Real.sqrt R ≤ ‖u.dx‖ * (1 / (2 * (‖u.dx‖ + 1))) := by gcongr
      _ = ‖u.dx‖ / (2 * (‖u.dx‖ + 1)) := by ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith [norm_nonneg u.dx]
  obtain ⟨hφ_smooth, hφ_supp, hnorm_φ⟩ := bump_prod_norm_sq_le χ rfl hR_pos hR_le
  let φ : 𝓢(E₂, ℝ) := hφ_supp.toSchwartzMap hφ_smooth
  have hCS : |∫ z, u.dx z * φ z| ≤ ‖u.dx‖ * R * Real.sqrt R := by
    rw [← lp_inner_schwartz_eq]
    have hn : ‖φ.toLp 2 volume‖ ≤ R * Real.sqrt R := le_of_sq_le_sq
      (hnorm_φ.trans_eq (by rw [mul_pow, Real.sq_sqrt hR_pos.le]; ring)) (by positivity)
    calc |⟪u.dx, φ.toLp 2 volume⟫_ℝ| ≤ ‖u.dx‖ * ‖φ.toLp 2 volume‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u.dx‖ * (R * Real.sqrt R) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = ‖u.dx‖ * R * Real.sqrt R := by ring
  have hIBP : ∫ z, u.dx z * φ z = -∫ z in ball (0 : E₂) 1, ∂_{e₀} φ z := by
    rw [integral_dx_mul_schwartz u φ]; congr 1
    rw [integral_congr_ae ((hu ▸ hf₀.coeFn_toLp).mono fun z hz ↦ congrArg (· * ∂_{e₀} φ z) hz),
      ← integral_indicator measurableSet_ball]
    exact integral_congr_ae (.of_forall fun z ↦ by
      by_cases hz : z ∈ ball (0 : E₂) 1 <;> simp [f₀, hz])
  let dχ (t : ℝ) : ℝ := deriv (fun s ↦ χ ((s - 1) / R ^ 2)) t
  have hprod : ∫ z in ball (0 : E₂) 1, ∂_{e₀} φ z =
      ∫ y : ℝ, χ (y / R) * ∫ x : ℝ, (ball (0 : E₂) 1).indicator
        (fun w ↦ dχ (w 0)) (planarToProd.symm (x, y)) := by
    have hd : ∀ z : E₂, ∂_{e₀} φ z = χ (z 1 / R) * dχ (z 0) := fun z ↦ by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]; exact bump_prod_fderiv_e₀ χ z hφ_smooth
    have heq_ind : (fun z : E₂ ↦ (ball (0 : E₂) 1).indicator (fun w ↦ ∂_{e₀} φ w) z) =
        fun z ↦ χ (z 1 / R) * (ball (0 : E₂) 1).indicator (fun w ↦ dχ (w 0)) z := by
      ext z; by_cases hz : z ∈ ball (0 : E₂) 1 <;> simp [hz, hd z]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ χ ((planarToProd.symm p) 1 / R) *
        (ball (0 : E₂) 1).indicator (fun w ↦ dχ (w 0)) (planarToProd.symm p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      change Integrable ((fun z : E₂ ↦ χ (z 1 / R) *
        (ball (0 : E₂) 1).indicator (fun w ↦ dχ (w 0)) z) ∘ planarToProd.symm) volume
      rw [volume_preserving_planarToProd.symm.integrable_comp_emb
        planarToProd.symm.measurableEmbedding, ← heq_ind]
      rw [integrable_indicator_iff measurableSet_ball]; exact (∂_{e₀} φ).integrable.integrableOn
    rw [← integral_indicator measurableSet_ball, heq_ind,
      ← volume_preserving_planarToProd.symm.integral_comp', Measure.volume_eq_prod,
      integral_prod_symm _ hint_prod]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hpull : ∀ x : ℝ, (planarToProd.symm (x, y)) 1 = y := fun x ↦ by
      rw [planarToProd_symm_apply]; rfl
    dsimp only; simp_rw [hpull, integral_const_mul]
  have houter_lb : R / 2 ≤ ∫ z in ball (0 : E₂) 1, ∂_{e₀} φ z := by
    rw [hprod]
    have hχs : ∀ y ∉ Set.Ioo (-R / 2) (R / 2), χ (y / R) = 0 := fun y hy ↦
      Function.notMem_support.mp (by
        rw [χ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos,
          not_lt, le_div_iff₀ hR_pos]
        dsimp only [χ]; by_contra hlt
        exact hy (by have := abs_lt.mp (by linarith : |y| < R / 2); exact ⟨by linarith, this.2⟩))
    have heq_y : (fun y : ℝ ↦ χ (y / R) * ∫ x : ℝ, (ball (0 : E₂) 1).indicator
          (fun w ↦ dχ (w 0)) (planarToProd.symm (x, y))) = fun y ↦ χ (y / R) := by
      ext y; by_cases hy : y ∈ Set.Ioo (-R / 2) (R / 2)
      · rw [bump_deriv_integral_eq_one χ rfl rfl hR_pos hR_le hy, mul_one]
      · rw [hχs y hy, zero_mul]
    rw [heq_y]
    have hcs : HasCompactSupport (fun y : ℝ ↦ χ (y / R)) := by
      simpa only [Function.comp_def, div_eq_inv_mul, smul_eq_mul, mul_comm] using
        χ.hasCompactSupport.comp_smul (inv_ne_zero hR_pos.ne')
    have hint_χ : Integrable (fun y ↦ χ (y / R)) volume :=
      (χ.continuous.comp (continuous_id.div_const R)).integrable_of_hasCompactSupport hcs
    have hsub_int : ∫ y in Set.Icc (-R / 4) (R / 4), (1 : ℝ) ≤ ∫ y, χ (y / R) := calc
      ∫ y in Set.Icc (-R / 4) (R / 4), (1 : ℝ)
        = ∫ y in Set.Icc (-R / 4) (R / 4), χ (y / R) := setIntegral_congr_fun measurableSet_Icc
          fun y hy ↦ (χ.one_of_mem_closedBall (by
            rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hR_pos,
              div_le_iff₀ hR_pos]
            dsimp only [χ]; exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).symm
      _ ≤ ∫ y, χ (y / R) := setIntegral_le_integral hint_χ (.of_forall fun _ ↦ χ.nonneg)
    have hlen : ∫ y in Set.Icc (-R / 4) (R / 4), (1 : ℝ) = R / 2 := by
      simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal (by linarith)]; ring
    linarith
  have h1 : R / 2 ≤ |∫ z, u.dx z * φ z| := by
    rw [hIBP, abs_neg]; exact houter_lb.trans (le_abs_self _)
  have h3 : 1 / 2 ≤ ‖u.dx‖ * Real.sqrt R := by nlinarith [h1.trans hCS, hR_pos]
  linarith [h3, hR_bound]

/-- The value inclusion `PlanarKPEnergy.val : PlanarKPEnergy → Lp ℝ 2 volume` is not surjective. -/
theorem not_val_surjective : ¬ Function.Surjective PlanarKPEnergy.val := by
  intro hsurj; obtain ⟨hf₀, hnot⟩ := indicator_ball_not_mem_range_val
  exact hnot (hsurj (hf₀.toLp _))

end Witnesses

end PlanarKPEnergy

end TauCeti
