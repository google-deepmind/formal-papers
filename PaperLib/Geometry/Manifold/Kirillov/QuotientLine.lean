/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.Kirillov.Reduction

/-!
# Quotient Line Bundles of Smooth Equivariant Line-Bundle Representations

Given a smooth principal quotient `q_K : K → Q` of a Lie group `G` and a smooth real line bundle
`V → K` equipped with a smooth fiberwise-linear `G`-representation covering the `G`-action on `K`,
this module constructs the smooth quotient real line bundle `V / G → Q` and establishes the
canonical `ℝ`-linear equivalence between `G`-equivariant smooth sections `Γ(V)^G` and all smooth
sections `Γ(V / G)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Kirillov.SmoothLineBundleAction`: a smooth fiberwise-linear left `G`-action
  `act : G → Bundle.TotalSpace ℝ V → Bundle.TotalSpace ℝ V` covering a smooth principal quotient
  `q_K : K → Q`.
* `PaperLib.Kirillov.SmoothLineBundleAction.actFiber`: the fiberwise `ℝ`-linear map
  `V x →ₗ[ℝ] V (g • x)`.
* `PaperLib.Kirillov.SmoothLineBundleAction.chartOpen`,
  `PaperLib.Kirillov.SmoothLineBundleAction.coordChangeScalar`: trivializing open neighborhoods
  and smooth transition scalars `c_{ij}(y) ∈ ℝ` for the quotient line bundle `V / G → Q`.
* `PaperLib.Kirillov.SmoothLineBundleAction.quotientLineCore`,
  `PaperLib.Kirillov.SmoothLineBundleAction.isContMDiff_quotientLineCore`,
  `PaperLib.Kirillov.SmoothLineBundleAction.QuotientLine`: the smooth quotient real line bundle
  `V / G → Q` constructed as a `ContMDiffVectorBundle` over `Q`.
* `PaperLib.Kirillov.SmoothLineBundleAction.quotientMk`: the canonical `G`-invariant fiberwise
  quotient map `Bundle.TotalSpace ℝ V → act.QuotientLine (q_K.proj z.proj)`.
* `PaperLib.Kirillov.SmoothLineBundleAction.sectionAction`: the induced `G`-representation on
  `Γ(V)` sending `(g, h) ↦ (x ↦ Φ_g(h(g⁻¹ • x)))`.
* `PaperLib.Kirillov.SmoothLineBundleAction.descendEquivariantSection`,
  `PaperLib.Kirillov.SmoothLineBundleAction.liftToEquivariantSection`,
  `PaperLib.Kirillov.SmoothLineBundleAction.toEquivariantLineBundleQuotient`: the canonical
  `Kirillov.EquivariantLineBundleQuotient q_K V act.QuotientLine` structure, yielding the
  `ℝ`-linear bijection `Γ(V)^G ≃ₗ[ℝ] Γ(V / G)` and enabling standard Lie-symmetry reduction of
  compatible Kirillov structures on `V → K`.

## Main results

* `PaperLib.Kirillov.SmoothLineBundleAction.coordChangeScalar_self`,
  `PaperLib.Kirillov.SmoothLineBundleAction.coordChangeScalar_mul`,
  `PaperLib.Kirillov.SmoothLineBundleAction.contMDiffOn_coordChangeScalar`: smoothness and cocycle
  identities for the quotient line-bundle transition functions.
* `PaperLib.Kirillov.SmoothLineBundleAction.contMDiffVectorBundle_quotientLine`,
  `PaperLib.Kirillov.SmoothLineBundleAction.quotientMk_act`: smooth vector-bundle structure on
  `V / G → Q` and `G`-invariance of the fiberwise quotient map.
* `PaperLib.Kirillov.SmoothLineBundleAction.mem_fixedSectionSubmodule_iff`,
  `PaperLib.Kirillov.SmoothLineBundleAction.sectionAction_smul_function`,
  `PaperLib.Kirillov.SmoothLineBundleAction.descendEquivariantSection_apply_proj`: characterization
  of `G`-equivariant sections, semilinearity under function pullback, and compatibility of section
  descent with `quotientMk`.

## References

* Janusz Grabowski, *Graded contact manifolds and contact Courant algebroids*, J. Geom. Phys.
  **68** (2013), 27–58, doi:10.1016/j.geomphys.2013.02.001.
* Janusz Grabowski and Giuseppe Marmo, *Jacobi structures revisited*, J. Phys. A **34** (2001),
  no. 49, 10975–10990, doi:10.1088/0305-4470/34/49/316.
* Ivan Kolář, Peter W. Michor, and Jan Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, doi:10.1007/978-3-662-02950-3.
* Kirill C. H. Mackenzie, *General Theory of Lie Groupoids and Lie Algebroids*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325883.
* A. Bravetti, S. Grillo, J. C. Marrero, E. Padrón, *Kirillov structures and reduction of
  Hamiltonian systems by scaling and standard symmetries*, arXiv:2307.04177 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Set Kirillov
open scoped ContDiff Manifold Topology

namespace PaperLib.Kirillov

/-! ### Private dependent transport and trivialization coordinate helpers -/

section Helpers

variable {K : Type*} {V : K → Type*}

private theorem mk_cast_snd {z : TotalSpace ℝ V} {y : K} (h : z.proj = y) :
    (⟨y, h ▸ z.snd⟩ : TotalSpace ℝ V) = z := by
  cases z with
  | mk x v =>
    dsimp only at h
    subst h
    rfl

private theorem mk_zero_eq_of_eq [∀ x, Zero (V x)] {x y : K} (h : x = y) :
    (⟨x, (0 : V x)⟩ : TotalSpace ℝ V) = ⟨y, (0 : V y)⟩ := by
  cases h
  rfl

private theorem cast_add [∀ x, Add (V x)] {x y : K} (h : x = y) (v₁ v₂ : V x) :
    (h ▸ (v₁ + v₂) : V y) = (h ▸ v₁) + (h ▸ v₂) := by
  cases h
  rfl

private theorem cast_smul [∀ x, SMul ℝ (V x)] {x y : K} (h : x = y) (c : ℝ) (v : V x) :
    (h ▸ (c • v) : V y) = c • (h ▸ v) := by
  cases h
  rfl

private theorem triv_snd_symmₗ [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (a : ℝ) : (e ⟨k, e.symmₗ ℝ k a⟩).2 = a := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (e.symmₗ ℝ k a)
  exact h.symm.trans (e.linearMapAt_symmₗ (R := ℝ) hk a)

private theorem triv_symmₗ_snd [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (v : V k) : e.symmₗ ℝ k (e ⟨k, v⟩).2 = v := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) v
  exact (congrArg (e.symmₗ ℝ k) h.symm).trans (e.symmₗ_linearMapAt (R := ℝ) hk v)

private theorem triv_eq_of_snd_eq [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) {v₁ v₂ : V k} (h : (e ⟨k, v₁⟩).2 = (e ⟨k, v₂⟩).2) :
    v₁ = v₂ := by
  rw [← triv_symmₗ_snd e hk v₁, ← triv_symmₗ_snd e hk v₂, h]

private theorem triv_snd_smul_symmₗ_one [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (a : ℝ) :
    (e ⟨k, a • e.symmₗ ℝ k 1⟩).2 = a := by
  rw [(e.linear ℝ hk).map_smul, triv_snd_symmₗ e hk 1, smul_eq_mul, mul_one]

private theorem triv_snd_smul_symmₗ_one_eq [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) (v : V k) :
    (e ⟨k, v⟩).2 • e.symmₗ ℝ k 1 = v :=
  triv_eq_of_snd_eq e hk (triv_snd_smul_symmₗ_one e hk (e ⟨k, v⟩).2)

private theorem triv_snd_zero [TopologicalSpace K] [TopologicalSpace (TotalSpace ℝ V)]
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℝ (V k)]
    (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ]
    {k : K} (hk : k ∈ e.baseSet) : (e ⟨k, 0⟩).2 = 0 := by
  have h := congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) e hk) (0 : V k)
  exact h.symm.trans (map_zero _)

end Helpers

section SmoothTrivHelpers

variable {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [TopologicalSpace K] [ChartedSpace HK K]
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]

/-- Auxiliary smoothness of `x ↦ ⟨x, e.symmₗ ℝ x 1⟩` on `e.baseSet` for a smooth bundle `V`. -/
private theorem contMDiffOn_mk_symmₗ_one
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn IK (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ (⟨x, e.symmₗ ℝ x 1⟩ : TotalSpace ℝ V)) e.baseSet := by
  intro x₁ hx₁
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  let e₁ := trivializationAt ℝ V x₁
  have hx₁_e₁ : x₁ ∈ e₁.baseSet := mem_baseSet_trivializationAt ℝ V x₁
  have hnbhd : e.baseSet ∩ e₁.baseSet ∈ 𝓝 x₁ :=
    (e.open_baseSet.inter e₁.open_baseSet).mem_nhds ⟨hx₁, hx₁_e₁⟩
  have hcc : ContMDiffAt IK 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun x ↦ (e.coordChangeL ℝ e₁ x : ℝ →L[ℝ] ℝ)) x₁ :=
    (contMDiffOn_coordChangeL (IB := IK) e e₁).contMDiffAt hnbhd
  have heval : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞ (fun x ↦ (e.coordChangeL ℝ e₁ x : ℝ →L[ℝ] ℝ) 1) x₁ :=
    hcc.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  refine heval.congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with x hx
  have h1 := e.coordChangeL_apply (R := ℝ) e₁ hx (1 : ℝ)
  rw [Trivialization.symmₗ_apply e hx.1]
  exact h1.symm

/-- Auxiliary smoothness of `z ↦ (e z).2` on `π ℝ V ⁻¹' e.baseSet` for a smooth bundle `V`. -/
private theorem contMDiffOn_trivialization_snd
    (e : Trivialization ℝ (π ℝ V)) [MemTrivializationAtlas e] :
    ContMDiffOn (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e z).2) (π ℝ V ⁻¹' e.baseSet) := by
  intro z₀ hz₀
  apply ContMDiffAt.contMDiffWithinAt
  let e₀ := trivializationAt ℝ V z₀.proj
  have hz₀_e₀ : z₀.proj ∈ e₀.baseSet := mem_baseSet_trivializationAt ℝ V z₀.proj
  have hnbhd : π ℝ V ⁻¹' (e₀.baseSet ∩ e.baseSet) ∈ 𝓝 z₀ :=
    ((e₀.open_baseSet.inter e.open_baseSet).preimage
      (FiberBundle.continuous_proj ℝ V)).mem_nhds ⟨hz₀_e₀, hz₀⟩
  have hcc : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀.coordChangeL ℝ e z.proj : ℝ →L[ℝ] ℝ)) z₀ :=
    ((contMDiffOn_coordChangeL (IB := IK) e₀ e).contMDiffAt
      ((e₀.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hz₀_e₀, hz₀⟩)).comp z₀
      (Bundle.contMDiffAt_proj V)
  have hfst : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TotalSpace ℝ V ↦ (e₀ z).2) z₀ := by
    have hid : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) (IK.prod 𝓘(ℝ, ℝ)) ∞ id z₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace_iff] at hid
    exact hid.2
  refine (hcc.clm_apply hfst).congr_of_eventuallyEq ?_
  filter_upwards [hnbhd] with z hz
  have h1 := e₀.coordChangeL_apply (R := ℝ) e hz (e₀ z).2
  rw [e₀.symm_apply_apply_mk hz.1 z.snd] at h1
  exact h1.symm

end SmoothTrivHelpers

/-! ### Smooth fiberwise-linear `G`-actions on real line bundles -/

/-- A **smooth line-bundle `G`-representation** over a smooth principal quotient `q_K : K → Q`
is a smooth left action `act : G → TotalSpace ℝ V → TotalSpace ℝ V` covering the `G`-action on `K`
that acts linearly on each fiber `V x → V (g • x)`. -/
@[ext]
structure SmoothLineBundleAction
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    [MulAction G K]
    (q_K : SmoothPrincipalQuotient IG G IK K IQ Q)
    (V : K → Type*) [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] where
  /-- The action `G → TotalSpace ℝ V → TotalSpace ℝ V`. -/
  act : G → TotalSpace ℝ V → TotalSpace ℝ V
  /-- The action covers the `G`-action on `K`. -/
  proj_act : ∀ (g : G) (z : TotalSpace ℝ V), (act g z).proj = g • z.proj
  /-- Identity element acts trivially. -/
  one_act : ∀ z : TotalSpace ℝ V, act 1 z = z
  /-- Compatibility with group multiplication. -/
  mul_act : ∀ (g₁ g₂ : G) (z : TotalSpace ℝ V), act (g₁ * g₂) z = act g₁ (act g₂ z)
  /-- Fiberwise additivity of `act g`. -/
  act_add : ∀ (g : G) (x : K) (v₁ v₂ : V x),
    act g ⟨x, v₁ + v₂⟩ =
      ⟨g • x, (proj_act g ⟨x, v₁⟩ ▸ (act g ⟨x, v₁⟩).snd) +
        (proj_act g ⟨x, v₂⟩ ▸ (act g ⟨x, v₂⟩).snd)⟩
  /-- Fiberwise scalar linearity of `act g`. -/
  act_smul : ∀ (g : G) (x : K) (c : ℝ) (v : V x),
    act g ⟨x, c • v⟩ = ⟨g • x, c • (proj_act g ⟨x, v⟩ ▸ (act g ⟨x, v⟩).snd)⟩
  /-- Joint smoothness of `(g, z) ↦ act g z`. -/
  contMDiff_act : ContMDiff (IG.prod (IK.prod 𝓘(ℝ, ℝ))) (IK.prod 𝓘(ℝ, ℝ)) ∞
    (fun p : G × TotalSpace ℝ V ↦ act p.1 p.2)

namespace SmoothLineBundleAction

section FiberLinearity

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

variable (act : SmoothLineBundleAction q_K V)

/-- The fiberwise `ℝ`-linear map `V x →ₗ[ℝ] V (g • x)` induced by `act.act g`. -/
def actFiber (g : G) (x : K) : V x →ₗ[ℝ] V (g • x) where
  toFun v := act.proj_act g ⟨x, v⟩ ▸ (act.act g ⟨x, v⟩).snd
  map_add' v₁ v₂ := by
    have h1 : (⟨g • x, act.proj_act g ⟨x, v₁ + v₂⟩ ▸ (act.act g ⟨x, v₁ + v₂⟩).snd⟩ :
        TotalSpace ℝ V) = act.act g ⟨x, v₁ + v₂⟩ :=
      mk_cast_snd (act.proj_act g ⟨x, v₁ + v₂⟩)
    have h2 := h1.trans (act.act_add g x v₁ v₂)
    exact eq_of_heq (TotalSpace.mk.inj h2).2
  map_smul' c v := by
    have h1 : (⟨g • x, act.proj_act g ⟨x, c • v⟩ ▸ (act.act g ⟨x, c • v⟩).snd⟩ :
        TotalSpace ℝ V) = act.act g ⟨x, c • v⟩ :=
      mk_cast_snd (act.proj_act g ⟨x, c • v⟩)
    have h2 := h1.trans (act.act_smul g x c v)
    exact eq_of_heq (TotalSpace.mk.inj h2).2

/-- Total-space identity `⟨g • x, act.actFiber g x v⟩ = act.act g ⟨x, v⟩`. -/
@[simp] theorem mk_actFiber (g : G) (x : K) (v : V x) :
    (⟨g • x, act.actFiber g x v⟩ : TotalSpace ℝ V) = act.act g ⟨x, v⟩ :=
  mk_cast_snd (act.proj_act g ⟨x, v⟩)

/-- `act.act g` fixes the zero section. -/
@[simp] theorem act_zero (g : G) (x : K) :
    act.act g ⟨x, 0⟩ = ⟨g • x, 0⟩ := by
  rw [← act.mk_actFiber g x 0, map_zero]

/-- `act.act g⁻¹` is a left inverse to `act.act g`. -/
@[simp] theorem act_inv_act (g : G) (z : TotalSpace ℝ V) :
    act.act g⁻¹ (act.act g z) = z := by
  rw [← act.mul_act, inv_mul_cancel, act.one_act]

/-- `act.act g⁻¹` is a right inverse to `act.act g`. -/
@[simp] theorem act_act_inv (g : G) (z : TotalSpace ℝ V) :
    act.act g (act.act g⁻¹ z) = z := by
  rw [← act.mul_act, mul_inv_cancel, act.one_act]

/-- `act.actFiber g x` is injective on each fiber. -/
theorem actFiber_injective (g : G) (x : K) : Function.Injective (act.actFiber g x) := by
  intro v₁ v₂ h
  have hmk : act.act g ⟨x, v₁⟩ = act.act g ⟨x, v₂⟩ := by
    rw [← act.mk_actFiber, ← act.mk_actFiber, h]
  have hback := congrArg (act.act g⁻¹) hmk
  rw [act.act_inv_act, act.act_inv_act] at hback
  exact eq_of_heq (TotalSpace.mk.inj hback).2

/-- `act.actFiber g x v` vanishes if and only if `v = 0`. -/
@[simp] theorem actFiber_eq_zero_iff (g : G) (x : K) (v : V x) :
    act.actFiber g x v = 0 ↔ v = 0 :=
  ⟨fun h ↦ act.actFiber_injective g x (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

/-- Fiberwise scaling in a linear trivialization: if `g • x ∈ e.baseSet`, then
`(e (act.act g ⟨x, c • v⟩)).2 = c * (e (act.act g ⟨x, v⟩)).2`. -/
theorem trivialization_act_smul (e : Trivialization ℝ (π ℝ V)) [e.IsLinear ℝ] (g : G) {x : K}
    (hgx : g • x ∈ e.baseSet) (c : ℝ) (v : V x) :
    (e (act.act g ⟨x, c • v⟩)).2 = c * (e (act.act g ⟨x, v⟩)).2 := by
  rw [← act.mk_actFiber g x (c • v), map_smul, ← act.mk_actFiber g x v]
  simpa only [smul_eq_mul] using (e.linear ℝ hgx).map_smul c (act.actFiber g x v)

end FiberLinearity

/-! ### Quotient line bundle `V / G → Q` as a smooth vector bundle -/

section QuotientBundle

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

variable (act : SmoothLineBundleAction q_K V)

/-- Shrunk trivializing open neighborhood around `i ∈ Q` on which both `q_K.localSection i` and
the chosen trivialization of `V` around `q_K.localSection i i` are defined. -/
def chartOpen (i : Q) : Set Q :=
  let _ := act
  q_K.trivOpen i ∩ (q_K.localSection i) ⁻¹' (trivializationAt ℝ V (q_K.localSection i i)).baseSet

/-- Each quotient-bundle trivializing domain `act.chartOpen i` is open in `Q`. -/
theorem isOpen_chartOpen (i : Q) : IsOpen (act.chartOpen i) :=
  (q_K.contMDiffOn_localSection i).continuousOn.isOpen_inter_preimage
    (q_K.isOpen_trivOpen i) (trivializationAt ℝ V (q_K.localSection i i)).open_baseSet

/-- Each point `i ∈ Q` lies in its own trivializing neighborhood `act.chartOpen i`. -/
theorem mem_chartOpen_self (i : Q) : i ∈ act.chartOpen i :=
  ⟨q_K.mem_trivOpen_self i, mem_baseSet_trivializationAt ℝ V (q_K.localSection i i)⟩

/-- Local nonvanishing frame vector in `V (q_K.localSection i y)` over `y ∈ act.chartOpen i`. -/
private def localFrame (i y : Q) : TotalSpace ℝ V :=
  let _ := act
  ⟨q_K.localSection i y,
    (trivializationAt ℝ V (q_K.localSection i i)).symmₗ ℝ (q_K.localSection i y) 1⟩

/-- Transition scalar `c_{ij}(y) ∈ ℝ` for the quotient line bundle `V / G → Q`, expressing the
transported local frame `act (g_{ij}(y)) (localFrame i y)` in the `j`-th trivialization of `V`. -/
def coordChangeScalar (i j y : Q) : ℝ :=
  ((trivializationAt ℝ V (q_K.localSection j j))
    (act.act (q_K.transition i j y) (act.localFrame i y))).2

/-- On `chartOpen i ∩ chartOpen j`, `act (transition i j y) (localFrame i y)` equals
`coordChangeScalar i j y` times `localFrame j y`. -/
private theorem act_transition_localFrame {i j y : Q}
    (hi : y ∈ act.chartOpen i) (hj : y ∈ act.chartOpen j) :
    act.act (q_K.transition i j y) (act.localFrame i y) =
      ⟨q_K.localSection j y,
        act.coordChangeScalar i j y •
          (trivializationAt ℝ V (q_K.localSection j j)).symmₗ ℝ (q_K.localSection j y) 1⟩ := by
  let ej := trivializationAt ℝ V (q_K.localSection j j)
  have hproj : (act.act (q_K.transition i j y) (act.localFrame i y)).proj =
      q_K.localSection j y := by
    rw [act.proj_act]
    exact q_K.transition_smul_localSection hi.1 hj.1
  have hsrc₁ : act.act (q_K.transition i j y) (act.localFrame i y) ∈ ej.source :=
    ej.mem_source.mpr (hproj ▸ hj.2)
  have hsrc₂ : (⟨q_K.localSection j y,
      act.coordChangeScalar i j y • ej.symmₗ ℝ (q_K.localSection j y) 1⟩ :
      TotalSpace ℝ V) ∈ ej.source :=
    ej.mem_source.mpr hj.2
  apply ej.injOn hsrc₁ hsrc₂
  apply Prod.ext
  · change (ej _).1 = (ej _).1
    rw [ej.coe_fst hsrc₁, ej.coe_fst hsrc₂, hproj]
  · change act.coordChangeScalar i j y =
      (ej ⟨q_K.localSection j y,
        act.coordChangeScalar i j y • ej.symmₗ ℝ (q_K.localSection j y) 1⟩).2
    exact (triv_snd_smul_symmₗ_one ej hj.2 (act.coordChangeScalar i j y)).symm

/-- Self-transition scalar equals `1` on `chartOpen i`. -/
@[simp] theorem coordChangeScalar_self {i y : Q} (hi : y ∈ act.chartOpen i) :
    act.coordChangeScalar i i y = 1 := by
  unfold coordChangeScalar
  rw [q_K.transition_self hi.1, act.one_act]
  exact triv_snd_symmₗ (trivializationAt ℝ V (q_K.localSection i i)) hi.2 1

/-- Cocycle identity for `coordChangeScalar`:
`coordChangeScalar j l y * coordChangeScalar i j y = coordChangeScalar i l y`. -/
theorem coordChangeScalar_mul {i j l y : Q}
    (hi : y ∈ act.chartOpen i) (hj : y ∈ act.chartOpen j) (hl : y ∈ act.chartOpen l) :
    act.coordChangeScalar j l y * act.coordChangeScalar i j y = act.coordChangeScalar i l y := by
  have hcomp : act.act (q_K.transition i l y) (act.localFrame i y) =
      act.act (q_K.transition j l y) (act.act (q_K.transition i j y) (act.localFrame i y)) := by
    rw [← act.mul_act, q_K.transition_mul_transition hi.1 hj.1 hl.1]
  have hproj : q_K.transition j l y • q_K.localSection j y ∈
      (trivializationAt ℝ V (q_K.localSection l l)).baseSet := by
    rw [q_K.transition_smul_localSection hj.1 hl.1]
    exact hl.2
  calc act.coordChangeScalar j l y * act.coordChangeScalar i j y
      = act.coordChangeScalar i j y * act.coordChangeScalar j l y := mul_comm _ _
    _ = ((trivializationAt ℝ V (q_K.localSection l l))
          (act.act (q_K.transition j l y)
            ⟨q_K.localSection j y,
              act.coordChangeScalar i j y •
                (trivializationAt ℝ V (q_K.localSection j j)).symmₗ ℝ
                  (q_K.localSection j y) 1⟩)).2 := by
        rw [act.trivialization_act_smul (trivializationAt ℝ V (q_K.localSection l l))
          (q_K.transition j l y) hproj]
        rfl
    _ = ((trivializationAt ℝ V (q_K.localSection l l))
          (act.act (q_K.transition j l y)
            (act.act (q_K.transition i j y) (act.localFrame i y)))).2 := by
        rw [act.act_transition_localFrame hi hj]
    _ = act.coordChangeScalar i l y := by
        rw [← hcomp]
        rfl

/-- Smoothness of `localFrame i` on `chartOpen i`. -/
private theorem contMDiffOn_localFrame [ContMDiffVectorBundle ∞ ℝ V IK] (i : Q) :
    ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞ (act.localFrame i) (act.chartOpen i) := by
  let ei := trivializationAt ℝ V (q_K.localSection i i)
  have : MemTrivializationAtlas ei := inferInstance
  exact (contMDiffOn_mk_symmₗ_one (IK := IK) (V := V) ei).comp
    ((q_K.contMDiffOn_localSection i).mono inter_subset_left) (fun _ hy ↦ hy.2)

/-- Smoothness of `coordChangeScalar i j` on `chartOpen i ∩ chartOpen j`. -/
theorem contMDiffOn_coordChangeScalar [ContMDiffVectorBundle ∞ ℝ V IK] (i j : Q) :
    ContMDiffOn IQ 𝓘(ℝ, ℝ) ∞ (act.coordChangeScalar i j) (act.chartOpen i ∩ act.chartOpen j) := by
  let ej := trivializationAt ℝ V (q_K.localSection j j)
  have : MemTrivializationAtlas ej := inferInstance
  have htrans : ContMDiffOn IQ IG ∞ (q_K.transition i j) (act.chartOpen i ∩ act.chartOpen j) :=
    (q_K.contMDiffOn_transition i j).mono fun _ hy ↦ ⟨hy.1.1, hy.2.1⟩
  have hframe : ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞ (act.localFrame i)
      (act.chartOpen i ∩ act.chartOpen j) :=
    (act.contMDiffOn_localFrame i).mono inter_subset_left
  have hact : ContMDiffOn IQ (IK.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ act.act (q_K.transition i j y) (act.localFrame i y))
      (act.chartOpen i ∩ act.chartOpen j) :=
    act.contMDiff_act.comp_contMDiffOn (htrans.prodMk hframe)
  refine (contMDiffOn_trivialization_snd (IK := IK) (V := V) ej).comp hact ?_
  intro y hy
  change (act.act (q_K.transition i j y) (act.localFrame i y)).proj ∈ ej.baseSet
  rw [act.proj_act]
  change q_K.transition i j y • q_K.localSection i y ∈ ej.baseSet
  rw [q_K.transition_smul_localSection hy.1.1 hy.2.1]
  exact hy.2.2

/-- The `VectorBundleCore` of the smooth quotient real line bundle `V / G → Q`. -/
def quotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] : VectorBundleCore ℝ Q ℝ Q where
  baseSet := act.chartOpen
  isOpen_baseSet := act.isOpen_chartOpen
  indexAt := id
  mem_baseSet_at := act.mem_chartOpen_self
  coordChange i j y := act.coordChangeScalar i j y • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i y hy v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      act.coordChangeScalar_self hy, one_mul]
  continuousOn_coordChange i j :=
    (act.contMDiffOn_coordChangeScalar i j).continuousOn.smul continuousOn_const
  coordChange_comp i j l y hy v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, act.coordChangeScalar_mul hy.1.1 hy.1.2 hy.2]

/-- Smoothness (`IsContMDiff IQ ∞`) of the quotient line bundle `V / G → Q`. -/
instance isContMDiff_quotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] :
    act.quotientLineCore.IsContMDiff IQ ∞ where
  contMDiffOn_coordChange i j :=
    (act.contMDiffOn_coordChangeScalar i j).smul contMDiffOn_const

/-- The fibers of the quotient smooth real line bundle `V / G → Q`. -/
abbrev QuotientLine [ContMDiffVectorBundle ∞ ℝ V IK] (y : Q) : Type _ :=
  act.quotientLineCore.Fiber y

/-- The base set of the `i`-th local trivialization of `act.quotientLineCore` is `act.chartOpen i`.
-/
@[simp] theorem baseSet_localTriv_quotientLineCore [ContMDiffVectorBundle ∞ ℝ V IK] (i : Q) :
    (act.quotientLineCore.localTriv i).baseSet = act.chartOpen i := by rfl

/-- The preferred trivialization of `act.QuotientLine` at `y` is
`act.quotientLineCore.localTriv y`. -/
@[simp] theorem trivializationAt_quotientLine [ContMDiffVectorBundle ∞ ℝ V IK] (y : Q) :
    trivializationAt ℝ act.QuotientLine y = act.quotientLineCore.localTriv y := by rfl

/-- The quotient line bundle `act.QuotientLine → Q` is a `ContMDiffVectorBundle`. -/
theorem contMDiffVectorBundle_quotientLine [ContMDiffVectorBundle ∞ ℝ V IK] :
    ContMDiffVectorBundle ∞ ℝ act.QuotientLine IQ :=
  inferInstance

/-- Coordinate transformation of `quotientLineCore` from chart `y` to chart `i`. -/
theorem localTriv_quotientLineCore_eq_mul [ContMDiffVectorBundle ∞ ℝ V IK]
    (i y : Q) (w : act.QuotientLine y) :
    ((act.quotientLineCore.localTriv i) ⟨y, w⟩).2 =
      act.coordChangeScalar y i y * ((act.quotientLineCore.localTriv y) ⟨y, w⟩).2 := by
  have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := w
  change (act.coordChangeScalar y i y • ContinuousLinearMap.id ℝ ℝ) a =
    act.coordChangeScalar y i y * (act.coordChangeScalar y y y • ContinuousLinearMap.id ℝ ℝ) a
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    act.coordChangeScalar_self hy, one_mul]

/-- Canonical `G`-invariant quotient map `wp_V : V_x → (V / G)_{q_K x}` sending `z ∈ V_x` to the
class represented in the chart at `y = q_K.proj x` by translating `z` back to `q_K.localSection y y`
via `(q_K.localCoord y x)⁻¹`. -/
def quotientMk [ContMDiffVectorBundle ∞ ℝ V IK] (z : TotalSpace ℝ V) :
    act.QuotientLine (q_K.proj z.proj) :=
  let y := q_K.proj z.proj
  (act.quotientLineCore.localTriv y).symmₗ ℝ y
    ((trivializationAt ℝ V (q_K.localSection y y)
      (act.act (q_K.localCoord y z.proj)⁻¹ z)).2)

/-- `quotientMk` is `G`-invariant:
`quotientMk (act g z) = (proj_act + proj_smul) ▸ quotientMk z`. -/
theorem quotientMk_act [ContMDiffVectorBundle ∞ ℝ V IK] (g : G) (z : TotalSpace ℝ V) :
    act.quotientMk (act.act g z) =
      ((congrArg q_K.proj (act.proj_act g z)).trans (q_K.proj_smul g z.proj)) ▸
        act.quotientMk z := by
  have hp : q_K.proj (act.act g z).proj = q_K.proj z.proj :=
    (congrArg q_K.proj (act.proj_act g z)).trans (q_K.proj_smul g z.proj)
  have hval : ∀ (y : Q), y = q_K.proj z.proj →
      (trivializationAt ℝ V (q_K.localSection y y)
        (act.act (q_K.localCoord y (act.act g z).proj)⁻¹ (act.act g z))).2 =
      (trivializationAt ℝ V (q_K.localSection y y)
        (act.act (q_K.localCoord y z.proj)⁻¹ z)).2 := by
    rintro _ rfl
    rw [act.proj_act, q_K.localCoord_smul (q_K.proj z.proj) g
      (q_K.mem_trivOpen_self (q_K.proj z.proj)), mul_inv_rev, act.mul_act, act.act_inv_act]
  let f : (y : Q) → ℝ → act.QuotientLine y := fun y r ↦
    (act.quotientLineCore.localTriv y).symmₗ ℝ y r
  exact Eq.ndrec (motive := fun y ↦ (h : y = q_K.proj z.proj) →
      f y (trivializationAt ℝ V (q_K.localSection y y)
        (act.act (q_K.localCoord y (act.act g z).proj)⁻¹ (act.act g z))).2 =
      h ▸ f (q_K.proj z.proj)
        (trivializationAt ℝ V (q_K.localSection (q_K.proj z.proj) (q_K.proj z.proj))
          (act.act (q_K.localCoord (q_K.proj z.proj) z.proj)⁻¹ z)).2)
    (fun h ↦ by
      have hh : h = rfl := Subsingleton.elim _ _
      subst hh
      exact congrArg (f (q_K.proj z.proj)) (hval _ rfl))
    hp.symm hp

end QuotientBundle

/-! ### Action on smooth sections and canonical `EquivariantLineBundleQuotient` -/

section EquivariantSections

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K] [ContMDiffConstSMul IK ∞ G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]

variable (act : SmoothLineBundleAction q_K V)

/-- Pointwise pushforward of a smooth section `h ∈ Γ(V)` by `g ∈ G`:
`(g • h)(x) = Φ_g (h (g⁻¹ • x))`. -/
def sectionActionFun (g : G) (h : Cₛ^∞⟮IK; ℝ, V⟯) : Cₛ^∞⟮IK; ℝ, V⟯ where
  toFun x := (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
  contMDiff_toFun := by
    have hmk : (fun x : K ↦ TotalSpace.mk' ℝ x
        ((smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x)))) =
        fun x : K ↦ act.act g ⟨g⁻¹ • x, h (g⁻¹ • x)⟩ := by
      funext x
      have h1 := act.mk_actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
      have h2 := mk_cast_snd (V := V)
        (z := ⟨g • (g⁻¹ • x), act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))⟩)
        (smul_inv_smul g x)
      exact h2.trans h1
    rw [hmk]
    have hsmul : ContMDiff IK IK ∞ (fun x : K ↦ g⁻¹ • x) := contMDiff_const_smul g⁻¹
    have hcomp : ContMDiff IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ (⟨g⁻¹ • x, h (g⁻¹ • x)⟩ : TotalSpace ℝ V)) :=
      h.contMDiff.comp hsmul
    exact act.contMDiff_act.comp (contMDiff_const.prodMk hcomp)

/-- Total-space formula for `sectionActionFun`:
`⟨x, (sectionActionFun g h) x⟩ = act.act g ⟨g⁻¹ • x, h (g⁻¹ • x)⟩`. -/
@[simp] theorem mk_sectionActionFun (g : G) (h : Cₛ^∞⟮IK; ℝ, V⟯) (x : K) :
    (⟨x, act.sectionActionFun g h x⟩ : TotalSpace ℝ V) =
      act.act g ⟨g⁻¹ • x, h (g⁻¹ • x)⟩ := by
  have h1 := act.mk_actFiber g (g⁻¹ • x) (h (g⁻¹ • x))
  have h2 := mk_cast_snd (V := V) (z := ⟨g • (g⁻¹ • x), act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x))⟩)
    (smul_inv_smul g x)
  exact h2.trans h1

/-- Linear endomorphism `Γ(V) →ₗ[ℝ] Γ(V)` induced by `g ∈ G`. -/
def sectionActionLinear (g : G) : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ where
  toFun := act.sectionActionFun g
  map_add' h₁ h₂ := ContMDiffSection.ext fun x ↦ by
    change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h₁ (g⁻¹ • x) + h₂ (g⁻¹ • x)) = _
    rw [map_add, cast_add]
    rfl
  map_smul' c h := ContMDiffSection.ext fun x ↦ by
    change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (c • h (g⁻¹ • x)) = _
    rw [map_smul, cast_smul]
    rfl

/-- Group homomorphism `sectionAction : G →* (Γ(V) →ₗ[ℝ] Γ(V))ˣ`. -/
def sectionAction : G →* (Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯)ˣ where
  toFun g :=
    { val := act.sectionActionLinear g
      inv := act.sectionActionLinear g⁻¹
      val_inv := LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
        have h1 : (⟨x, act.sectionActionFun g (act.sectionActionFun g⁻¹ h) x⟩ : TotalSpace ℝ V) =
            ⟨x, h x⟩ := by
          rw [act.mk_sectionActionFun, act.mk_sectionActionFun, inv_inv, smul_inv_smul,
            act.act_act_inv]
        exact eq_of_heq (TotalSpace.mk.inj h1).2
      inv_val := LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
        have h1 : (⟨x, act.sectionActionFun g⁻¹ (act.sectionActionFun g h) x⟩ : TotalSpace ℝ V) =
            ⟨x, h x⟩ := by
          rw [act.mk_sectionActionFun, act.mk_sectionActionFun, inv_inv, inv_smul_smul,
            act.act_inv_act]
        exact eq_of_heq (TotalSpace.mk.inj h1).2 }
  map_one' := Units.ext <| LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
    have h1 : (⟨x, act.sectionActionFun 1 h x⟩ : TotalSpace ℝ V) = ⟨x, h x⟩ := by
      rw [act.mk_sectionActionFun, inv_one, one_smul, act.one_act]
    exact eq_of_heq (TotalSpace.mk.inj h1).2
  map_mul' g₁ g₂ := Units.ext <| LinearMap.ext fun h ↦ ContMDiffSection.ext fun x ↦ by
    have h1 : (⟨x, act.sectionActionFun (g₁ * g₂) h x⟩ : TotalSpace ℝ V) =
        ⟨x, act.sectionActionFun g₁ (act.sectionActionFun g₂ h) x⟩ := by
      rw [act.mk_sectionActionFun, act.mk_sectionActionFun, act.mk_sectionActionFun,
        mul_inv_rev, mul_smul, act.mul_act]
    exact eq_of_heq (TotalSpace.mk.inj h1).2

/-- Characterization of `G`-equivariant sections: `h ∈ fixedSectionSubmodule act.sectionAction`
iff `act.act g ⟨x, h x⟩ = ⟨g • x, h (g • x)⟩` for all `g ∈ G` and `x ∈ K`. -/
theorem mem_fixedSectionSubmodule_iff (h : Cₛ^∞⟮IK; ℝ, V⟯) :
    h ∈ fixedSectionSubmodule act.sectionAction ↔
      ∀ (g : G) (x : K), act.act g ⟨x, h x⟩ = ⟨g • x, h (g • x)⟩ := by
  rw [mem_fixedSectionSubmodule]
  constructor
  · intro hh g x
    have hx := congrArg (fun s : Cₛ^∞⟮IK; ℝ, V⟯ ↦ (⟨g • x, s (g • x)⟩ : TotalSpace ℝ V)) (hh g)
    change (⟨g • x, act.sectionActionFun g h (g • x)⟩ : TotalSpace ℝ V) = ⟨g • x, h (g • x)⟩ at hx
    rw [act.mk_sectionActionFun, inv_smul_smul] at hx
    exact hx
  · intro hh g
    ext x
    have h1 := act.mk_sectionActionFun g h x
    rw [hh g (g⁻¹ • x), smul_inv_smul] at h1
    exact eq_of_heq (TotalSpace.mk.inj h1).2

/-- Semilinearity of `act.sectionAction` with respect to smooth function pullback. -/
theorem sectionAction_smul_function (g : G) (F F_g : C^∞⟮IK, K; ℝ⟯) (h : Cₛ^∞⟮IK; ℝ, V⟯)
    (hF : ∀ x : K, F_g (g • x) = F x) :
    (act.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (F • h) =
      F_g • (act.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h := by
  ext x
  rw [ContMDiffSection.smul_apply]
  have hFx : F (g⁻¹ • x) = F_g x := by
    have := hF (g⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm
  change (smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) ((F • h) (g⁻¹ • x)) =
    F_g x • ((smul_inv_smul g x) ▸ act.actFiber g (g⁻¹ • x) (h (g⁻¹ • x)))
  rw [ContMDiffSection.smul_apply, hFx, map_smul, cast_smul]

section Bijection

variable [ContMDiffVectorBundle ∞ ℝ V IK]

/-- Descend a `G`-equivariant smooth section `h ∈ Γ(V)^G` to a smooth section of `V / G → Q`. -/
def descendEquivariantSection (h : fixedSectionSubmodule act.sectionAction) :
    Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯ where
  toFun y :=
    (act.quotientLineCore.localTriv y).symmₗ ℝ y
      ((trivializationAt ℝ V (q_K.localSection y y)
        ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2)
  contMDiff_toFun y₀ := by
    rw [Bundle.contMDiffAt_section_iff]
    let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
    have : MemTrivializationAtlas e₀ := inferInstance
    have hy₀ : y₀ ∈ act.chartOpen y₀ := act.mem_chartOpen_self y₀
    have hnbhd : act.chartOpen y₀ ∈ 𝓝 y₀ := (act.isOpen_chartOpen y₀).mem_nhds hy₀
    have hsmooth : ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (e₀ ⟨q_K.localSection y₀ y, h.val (q_K.localSection y₀ y)⟩).2) y₀ := by
      have hsec_smooth : ContMDiffAt IQ (IK.prod 𝓘(ℝ, ℝ)) ∞
          (fun y ↦ (⟨q_K.localSection y₀ y, h.val (q_K.localSection y₀ y)⟩ : TotalSpace ℝ V)) y₀ :=
        (h.val.contMDiff _).comp y₀
          ((q_K.contMDiffOn_localSection y₀).contMDiffAt
            ((q_K.isOpen_trivOpen y₀).mem_nhds hy₀.1))
      have hbase_nbhd : π ℝ V ⁻¹' e₀.baseSet ∈
          𝓝 (⟨q_K.localSection y₀ y₀, h.val (q_K.localSection y₀ y₀)⟩ : TotalSpace ℝ V) :=
        (e₀.open_baseSet.preimage (FiberBundle.continuous_proj ℝ V)).mem_nhds hy₀.2
      have htriv_smooth : ContMDiffAt (IK.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : TotalSpace ℝ V ↦ (e₀ z).2)
          ⟨q_K.localSection y₀ y₀, h.val (q_K.localSection y₀ y₀)⟩ :=
        (contMDiffOn_trivialization_snd (IK := IK) (V := V) e₀).contMDiffAt hbase_nbhd
      change ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
        ((fun z : TotalSpace ℝ V ↦ (e₀ z).2) ∘
          fun y ↦ ⟨q_K.localSection y₀ y, h.val (q_K.localSection y₀ y)⟩) y₀
      exact htriv_smooth.comp y₀ hsec_smooth
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hnbhd] with y hy
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy_self : y ∈ act.chartOpen y := act.mem_chartOpen_self y
    have hy_base : y ∈ (act.quotientLineCore.localTriv y).baseSet := by
      rw [act.baseSet_localTriv_quotientLineCore]; exact hy_self
    have h1 : ((act.quotientLineCore.localTriv y₀)
        ⟨y, (act.quotientLineCore.localTriv y).symmₗ ℝ y
          ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2)⟩).2 =
        act.coordChangeScalar y y₀ y *
          ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2) := by
      rw [act.localTriv_quotientLineCore_eq_mul y₀ y,
        triv_snd_symmₗ (act.quotientLineCore.localTriv y) hy_base]
    change (trivializationAt ℝ act.QuotientLine y₀
        ⟨y, (act.quotientLineCore.localTriv y).symmₗ ℝ y
          ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2)⟩).2 = _
    rw [act.trivializationAt_quotientLine, h1]
    have heqv := (act.mem_fixedSectionSubmodule_iff h.val).mp h.property (q_K.transition y y₀ y)
      (q_K.localSection y y)
    have htr : q_K.transition y y₀ y • q_K.localSection y y = q_K.localSection y₀ y :=
      q_K.transition_smul_localSection hy_self.1 hy.1
    have hsec_eq : h.val (q_K.localSection y y) =
        ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2) •
          ey.symmₗ ℝ (q_K.localSection y y) 1 :=
      (triv_snd_smul_symmₗ_one_eq ey hy_self.2 (h.val (q_K.localSection y y))).symm
    have hact_eq : act.act (q_K.transition y y₀ y)
        ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩ =
        ⟨q_K.localSection y₀ y, h.val (q_K.localSection y₀ y)⟩ := by
      rw [heqv]
      exact congrArg (fun x ↦ (⟨x, h.val x⟩ : TotalSpace ℝ V)) htr
    have hproj_mem : q_K.transition y y₀ y • q_K.localSection y y ∈ e₀.baseSet := htr ▸ hy.2
    calc act.coordChangeScalar y y₀ y * (ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2
        = (ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2 *
            act.coordChangeScalar y y₀ y := mul_comm _ _
      _ = (e₀ (act.act (q_K.transition y y₀ y)
            ⟨q_K.localSection y y,
              ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2) •
                ey.symmₗ ℝ (q_K.localSection y y) 1⟩)).2 := by
          rw [act.trivialization_act_smul e₀ (q_K.transition y y₀ y) hproj_mem]
          rfl
      _ = (e₀ (act.act (q_K.transition y y₀ y)
            ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩)).2 := by
          rw [← hsec_eq]
      _ = (e₀ ⟨q_K.localSection y₀ y, h.val (q_K.localSection y₀ y)⟩).2 := by
          rw [hact_eq]

/-- Compatibility of `descendEquivariantSection` with the canonical quotient map `quotientMk`:
`(descendEquivariantSection h) (q_K.proj x) = quotientMk ⟨x, h x⟩`. -/
theorem descendEquivariantSection_apply_proj (h : fixedSectionSubmodule act.sectionAction) (x : K) :
    act.descendEquivariantSection h (q_K.proj x) = act.quotientMk ⟨x, h.val x⟩ := by
  let y := q_K.proj x
  let ey := trivializationAt ℝ V (q_K.localSection y y)
  have hy : y ∈ q_K.trivOpen y := q_K.mem_trivOpen_self y
  have hback : (q_K.localCoord y x)⁻¹ • x = q_K.localSection y y := by
    rw [inv_smul_eq_iff, q_K.localCoord_smul_localSection y hy]
  have heqv := (act.mem_fixedSectionSubmodule_iff h.val).mp h.property (q_K.localCoord y x)⁻¹ x
  change (act.quotientLineCore.localTriv y).symmₗ ℝ y
      ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2) =
    (act.quotientLineCore.localTriv y).symmₗ ℝ y
      ((ey (act.act (q_K.localCoord y x)⁻¹ ⟨x, h.val x⟩)).2)
  rw [heqv]
  exact congrArg (fun z ↦ (act.quotientLineCore.localTriv y).symmₗ ℝ y ((ey z).2))
    (congrArg (fun k ↦ (⟨k, h.val k⟩ : TotalSpace ℝ V)) hback.symm)

/-- Auxiliary total-space value of lifting a section `s ∈ Γ(V / G)` at `x ∈ K`. -/
private def liftTotal (s : Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯) (x : K) : TotalSpace ℝ V :=
  act.act (q_K.localCoord (q_K.proj x) x)
    ⟨q_K.localSection (q_K.proj x) (q_K.proj x),
      ((act.quotientLineCore.localTriv (q_K.proj x)) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
        (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
          (q_K.localSection (q_K.proj x) (q_K.proj x)) 1⟩

omit [ContMDiffConstSMul IK ∞ G K] in
private theorem liftTotal_proj (s : Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯) (x : K) :
    (act.liftTotal s x).proj = x := by
  unfold liftTotal
  rw [act.proj_act]
  exact q_K.localCoord_smul_localSection (q_K.proj x) (q_K.mem_trivOpen_self (q_K.proj x))

omit [ContMDiffConstSMul IK ∞ G K] in
/-- Chart-independence of `liftTotal`: for any `y₀` with `q_K.proj x ∈ chartOpen y₀`,
`liftTotal s x` equals `act (localCoord y₀ x) ⟨localSection y₀ y, a₀ • localFrame y₀ y⟩`. -/
private theorem liftTotal_eq_in_chart (s : Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯)
    {y₀ : Q} {x : K} (hx : q_K.proj x ∈ act.chartOpen y₀) :
    act.liftTotal s x =
      act.act (q_K.localCoord y₀ x)
        ⟨q_K.localSection y₀ (q_K.proj x),
          ((act.quotientLineCore.localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            (trivializationAt ℝ V (q_K.localSection y₀ y₀)).symmₗ ℝ
              (q_K.localSection y₀ (q_K.proj x)) 1⟩ := by
  let y := q_K.proj x
  let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
  let ey := trivializationAt ℝ V (q_K.localSection y y)
  have hy_self : y ∈ act.chartOpen y := act.mem_chartOpen_self y
  have hlc : q_K.localCoord y x = q_K.localCoord y₀ x * q_K.transition y y₀ y :=
    q_K.localCoord_eq_mul_transition hy_self.1 hx.1
  unfold liftTotal
  rw [hlc, act.mul_act]
  congr 1
  have ha₀ : ((act.quotientLineCore.localTriv y₀) ⟨y, s y⟩).2 =
      act.coordChangeScalar y y₀ y * ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 :=
    act.localTriv_quotientLineCore_eq_mul y₀ y (s y)
  have hproj : q_K.transition y y₀ y • q_K.localSection y y = q_K.localSection y₀ y :=
    q_K.transition_smul_localSection hy_self.1 hx.1
  have hsrc₁ : act.act (q_K.transition y y₀ y)
      ⟨q_K.localSection y y,
        ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
          ey.symmₗ ℝ (q_K.localSection y y) 1⟩ ∈ e₀.source := by
    rw [e₀.mem_source, act.proj_act]
    exact hproj.symm ▸ hx.2
  have hsrc₂ : (⟨q_K.localSection y₀ y,
      ((act.quotientLineCore.localTriv y₀) ⟨y, s y⟩).2 •
        e₀.symmₗ ℝ (q_K.localSection y₀ y) 1⟩ : TotalSpace ℝ V) ∈ e₀.source :=
    e₀.mem_source.mpr hx.2
  apply e₀.injOn hsrc₁ hsrc₂
  apply Prod.ext
  · change (e₀ _).1 = (e₀ _).1
    rw [e₀.coe_fst hsrc₁, e₀.coe_fst hsrc₂, act.proj_act]
    exact hproj
  · change (e₀ (act.act (q_K.transition y y₀ y)
        ⟨q_K.localSection y y,
          ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1⟩)).2 =
      (e₀ ⟨q_K.localSection y₀ y,
        ((act.quotientLineCore.localTriv y₀) ⟨y, s y⟩).2 •
          e₀.symmₗ ℝ (q_K.localSection y₀ y) 1⟩).2
    rw [act.trivialization_act_smul e₀ (q_K.transition y y₀ y) (hproj ▸ hx.2),
      triv_snd_smul_symmₗ_one e₀ hx.2, ha₀, mul_comm]
    rfl

/-- Lift a smooth section `s ∈ Γ(V / G)` to a `G`-equivariant smooth section of `V → K`. -/
def liftToEquivariantSection (s : Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯) :
    fixedSectionSubmodule act.sectionAction :=
  ⟨⟨fun x ↦ act.liftTotal_proj s x ▸ (act.liftTotal s x).snd, by
    intro x₀
    have hmk : (fun x : K ↦ TotalSpace.mk' ℝ x (act.liftTotal_proj s x ▸ (act.liftTotal s x).snd)) =
        act.liftTotal s := by
      funext x
      exact mk_cast_snd (act.liftTotal_proj s x)
    rw [hmk]
    let y₀ := q_K.proj x₀
    let e₀ := trivializationAt ℝ V (q_K.localSection y₀ y₀)
    have hy₀ : y₀ ∈ act.chartOpen y₀ := act.mem_chartOpen_self y₀
    have hU : q_K.proj ⁻¹' act.chartOpen y₀ ∈ 𝓝 x₀ :=
      ((act.isOpen_chartOpen y₀).preimage q_K.contMDiff_proj.continuous).mem_nhds hy₀
    have hcoord_smooth : ContMDiffAt IK IG ∞ (q_K.localCoord y₀) x₀ :=
      (q_K.contMDiffOn_localCoord y₀).contMDiffAt
        (((q_K.isOpen_trivOpen y₀).preimage q_K.contMDiff_proj.continuous).mem_nhds hy₀.1)
    have hvec_smooth : ContMDiffAt IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ (⟨q_K.localSection y₀ (q_K.proj x),
          ((act.quotientLineCore.localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩ : TotalSpace ℝ V)) x₀ := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      have hsec_smooth : ContMDiffAt IK IK ∞ (fun x ↦ q_K.localSection y₀ (q_K.proj x)) x₀ :=
        ((q_K.contMDiffOn_localSection y₀).contMDiffAt
          ((q_K.isOpen_trivOpen y₀).mem_nhds hy₀.1)).comp x₀ (q_K.contMDiff_proj x₀)
      refine ⟨hsec_smooth, ?_⟩
      have hs_smooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
          (fun x ↦ ((act.quotientLineCore.localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2) x₀ := by
        have hs := s.contMDiff y₀
        rw [Bundle.contMDiffAt_section_iff] at hs
        have hs' : ContMDiffAt IQ 𝓘(ℝ, ℝ) ∞
            (fun y ↦ ((act.quotientLineCore.localTriv y₀) ⟨y, s y⟩).2) y₀ := by
          simpa only [act.trivializationAt_quotientLine] using hs
        exact hs'.comp x₀ (q_K.contMDiff_proj x₀)
      refine hs_smooth.congr_of_eventuallyEq ?_
      filter_upwards [hU] with x hx
      change (e₀ ⟨q_K.localSection y₀ (q_K.proj x),
          ((act.quotientLineCore.localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩).2 = _
      exact triv_snd_smul_symmₗ_one e₀ hx.2 _
    have hact_smooth : ContMDiffAt IK (IK.prod 𝓘(ℝ, ℝ)) ∞
        (fun x : K ↦ act.act (q_K.localCoord y₀ x)
          ⟨q_K.localSection y₀ (q_K.proj x),
            ((act.quotientLineCore.localTriv y₀) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
              e₀.symmₗ ℝ (q_K.localSection y₀ (q_K.proj x)) 1⟩) x₀ :=
      (act.contMDiff_act _).comp x₀ (hcoord_smooth.prodMk hvec_smooth)
    refine hact_smooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    exact act.liftTotal_eq_in_chart s hx⟩, by
    rw [act.mem_fixedSectionSubmodule_iff]
    intro g x
    have hmk₁ : (⟨x, act.liftTotal_proj s x ▸ (act.liftTotal s x).snd⟩ : TotalSpace ℝ V) =
        act.liftTotal s x := mk_cast_snd (act.liftTotal_proj s x)
    have hmk₂ : (⟨g • x, act.liftTotal_proj s (g • x) ▸ (act.liftTotal s (g • x)).snd⟩ :
        TotalSpace ℝ V) = act.liftTotal s (g • x) := mk_cast_snd (act.liftTotal_proj s (g • x))
    change act.act g ⟨x, act.liftTotal_proj s x ▸ (act.liftTotal s x).snd⟩ =
      ⟨g • x, act.liftTotal_proj s (g • x) ▸ (act.liftTotal s (g • x)).snd⟩
    rw [hmk₁, hmk₂]
    have hgx : q_K.proj (g • x) ∈ act.chartOpen (q_K.proj x) := by
      rw [q_K.proj_smul]; exact act.mem_chartOpen_self (q_K.proj x)
    rw [act.liftTotal_eq_in_chart s hgx]
    unfold liftTotal
    rw [← act.mul_act,
      q_K.localCoord_smul (q_K.proj x) g (q_K.mem_trivOpen_self (q_K.proj x))]
    have hpair : (⟨q_K.localSection (q_K.proj x) (q_K.proj (g • x)),
        ((act.quotientLineCore.localTriv (q_K.proj x))
          ⟨q_K.proj (g • x), s (q_K.proj (g • x))⟩).2 •
        (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
          (q_K.localSection (q_K.proj x) (q_K.proj (g • x))) 1⟩ : TotalSpace ℝ V) =
        ⟨q_K.localSection (q_K.proj x) (q_K.proj x),
          ((act.quotientLineCore.localTriv (q_K.proj x)) ⟨q_K.proj x, s (q_K.proj x)⟩).2 •
            (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
              (q_K.localSection (q_K.proj x) (q_K.proj x)) 1⟩ :=
      congrArg (fun y ↦ (⟨q_K.localSection (q_K.proj x) y,
          ((act.quotientLineCore.localTriv (q_K.proj x)) ⟨y, s y⟩).2 •
            (trivializationAt ℝ V (q_K.localSection (q_K.proj x) (q_K.proj x))).symmₗ ℝ
              (q_K.localSection (q_K.proj x) y) 1⟩ : TotalSpace ℝ V)) (q_K.proj_smul g x)
    rw [hpair]⟩

/-- Total-space formula for `liftToEquivariantSection`:
`⟨x, (liftToEquivariantSection s).1 x⟩ = liftTotal s x`. -/
private theorem mk_liftToEquivariantSection (s : Cₛ^∞⟮IQ; ℝ, act.QuotientLine⟯) (x : K) :
    (⟨x, (act.liftToEquivariantSection s).val x⟩ : TotalSpace ℝ V) = act.liftTotal s x :=
  mk_cast_snd (act.liftTotal_proj s x)

/-- **Canonical `EquivariantLineBundleQuotient` of a smooth line-bundle `G`-representation**:
establishes the `ℝ`-linear equivalence `Γ(V)^G ≃ₗ[ℝ] Γ(V / G)` intertwining basic function
multiplication and preserving fiberwise vanishing. -/
def toEquivariantLineBundleQuotient :
    EquivariantLineBundleQuotient q_K V act.QuotientLine where
  sectionAction := act.sectionAction
  sectionAction_smul_function := act.sectionAction_smul_function
  equivariantSectionsEquiv :=
    { toFun := act.descendEquivariantSection
      invFun := act.liftToEquivariantSection
      left_inv := fun h ↦ Subtype.ext <| ContMDiffSection.ext fun x ↦ by
        have hmk := act.mk_liftToEquivariantSection (act.descendEquivariantSection h) x
        let y := q_K.proj x
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
        have hy_base : y ∈ (act.quotientLineCore.localTriv y).baseSet := by
          rw [act.baseSet_localTriv_quotientLineCore]; exact hy
        have hcoord : ((act.quotientLineCore.localTriv y) ⟨y, act.descendEquivariantSection h y⟩).2
            = (ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2 :=
          triv_snd_symmₗ (act.quotientLineCore.localTriv y) hy_base _
        have hsec : ((ey ⟨q_K.localSection y y, h.val (q_K.localSection y y)⟩).2) •
            ey.symmₗ ℝ (q_K.localSection y y) 1 = h.val (q_K.localSection y y) :=
          triv_snd_smul_symmₗ_one_eq ey hy.2 (h.val (q_K.localSection y y))
        have heqv := (act.mem_fixedSectionSubmodule_iff h.val).mp h.property
          (q_K.localCoord y x) (q_K.localSection y y)
        have hback : q_K.localCoord y x • q_K.localSection y y = x :=
          q_K.localCoord_smul_localSection y hy.1
        have htot : act.liftTotal (act.descendEquivariantSection h) x = ⟨x, h.val x⟩ := by
          unfold liftTotal
          change act.act (q_K.localCoord y x)
              ⟨q_K.localSection y y,
                ((act.quotientLineCore.localTriv y) ⟨y, act.descendEquivariantSection h y⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y y) 1⟩ = ⟨x, h.val x⟩
          rw [hcoord, hsec, heqv]
          exact congrArg (fun k ↦ (⟨k, h.val k⟩ : TotalSpace ℝ V)) hback
        exact eq_of_heq (TotalSpace.mk.inj (hmk.trans htot)).2
      right_inv := fun s ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
        have hy_base : y ∈ (act.quotientLineCore.localTriv y).baseSet := by
          rw [act.baseSet_localTriv_quotientLineCore]; exact hy
        have hproj : q_K.proj (q_K.localSection y y) = y := q_K.proj_localSection hy.1
        have hmk := act.mk_liftToEquivariantSection s (q_K.localSection y y)
        have hval : (ey
            ⟨q_K.localSection y y, (act.liftToEquivariantSection s).val (q_K.localSection y y)⟩).2 =
            ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 := by
          have hmem : q_K.proj (q_K.localSection y y) ∈ act.chartOpen y := by
            rw [hproj]; exact hy
          rw [hmk, act.liftTotal_eq_in_chart s hmem,
            q_K.localCoord_localSection y hy.1, act.one_act]
          have hpair : (⟨q_K.localSection y (q_K.proj (q_K.localSection y y)),
              ((act.quotientLineCore.localTriv y)
                ⟨q_K.proj (q_K.localSection y y), s (q_K.proj (q_K.localSection y y))⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y (q_K.proj (q_K.localSection y y))) 1⟩ :
              TotalSpace ℝ V) =
              ⟨q_K.localSection y y,
                ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y y) 1⟩ :=
            congrArg (fun z ↦ (⟨q_K.localSection y z,
                ((act.quotientLineCore.localTriv y) ⟨z, s z⟩).2 •
                  ey.symmₗ ℝ (q_K.localSection y z) 1⟩ : TotalSpace ℝ V)) hproj
          rw [hpair, triv_snd_smul_symmₗ_one ey hy.2]
        change (act.quotientLineCore.localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y,
              (act.liftToEquivariantSection s).val (q_K.localSection y y)⟩).2) = s y
        rw [hval, triv_symmₗ_snd (act.quotientLineCore.localTriv y) hy_base (s y)]
      map_add' := fun h₁ h₂ ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
        change (act.quotientLineCore.localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y,
              h₁.val (q_K.localSection y y) + h₂.val (q_K.localSection y y)⟩).2) = _
        rw [(ey.linear ℝ hy.2).map_add, map_add]
        rfl
      map_smul' := fun c h ↦ ContMDiffSection.ext fun y ↦ by
        let ey := trivializationAt ℝ V (q_K.localSection y y)
        have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
        change (act.quotientLineCore.localTriv y).symmₗ ℝ y
            ((ey ⟨q_K.localSection y y, c • h.val (q_K.localSection y y)⟩).2) = _
        rw [(ey.linear ℝ hy.2).map_smul, map_smul]
        rfl }
  symm_smul_basic := fun f s ↦ ContMDiffSection.ext fun x ↦ by
    have h1 := act.mk_liftToEquivariantSection (f • s) x
    have h2 := act.mk_liftToEquivariantSection s x
    let y := q_K.proj x
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
    have hy_base : y ∈ (act.quotientLineCore.localTriv y).baseSet := by
      rw [act.baseSet_localTriv_quotientLineCore]; exact hy
    have hcoord : ((act.quotientLineCore.localTriv y) ⟨y, (f • s) y⟩).2 =
        f y * ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 := by
      rw [ContMDiffSection.smul_apply]
      simpa only [smul_eq_mul] using
        ((act.quotientLineCore.localTriv y).linear ℝ hy_base).map_smul (f y) (s y)
    have htot : act.liftTotal (f • s) x =
        ⟨x, f y • (act.liftToEquivariantSection s).val x⟩ := by
      unfold liftTotal
      change act.act (q_K.localCoord y x)
          ⟨q_K.localSection y y,
            ((act.quotientLineCore.localTriv y) ⟨y, (f • s) y⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y y) 1⟩ =
        ⟨x, f y • (act.liftToEquivariantSection s).val x⟩
      rw [hcoord, mul_smul, ← act.mk_actFiber, map_smul]
      have hback : q_K.localCoord y x • q_K.localSection y y = x :=
        q_K.localCoord_smul_localSection y hy.1
      have hfiber : act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
          (((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1) =
          hback.symm ▸ (act.liftToEquivariantSection s).val x := by
        have hl := (act.mk_actFiber (q_K.localCoord y x) (q_K.localSection y y) _).trans h2.symm
        have hr := mk_cast_snd (V := V) (z :=
            ⟨x, (act.liftToEquivariantSection s).val x⟩) hback.symm
        exact eq_of_heq (TotalSpace.mk.inj (hl.trans hr.symm)).2
      rw [hfiber, ← cast_smul hback.symm]
      exact mk_cast_snd (V := V) (z := ⟨x, f y • (act.liftToEquivariantSection s).val x⟩) hback.symm
    have hfinal := h1.trans htot
    rw [ContMDiffSection.smul_apply, ContMDiffMap.comp_apply, q_K.projMap_apply]
    change (act.liftToEquivariantSection (f • s)).val x =
      f y • (act.liftToEquivariantSection s).val x
    exact eq_of_heq (TotalSpace.mk.inj hfinal).2
  symm_apply_eq_zero_iff := fun s x ↦ by
    let y := q_K.proj x
    let ey := trivializationAt ℝ V (q_K.localSection y y)
    have hy : y ∈ act.chartOpen y := act.mem_chartOpen_self y
    have hy_base : y ∈ (act.quotientLineCore.localTriv y).baseSet := by
      rw [act.baseSet_localTriv_quotientLineCore]; exact hy
    have hmk := act.mk_liftToEquivariantSection s x
    have hback : q_K.localCoord y x • q_K.localSection y y = x :=
      q_K.localCoord_smul_localSection y hy.1
    have hEq : (⟨x, (act.liftToEquivariantSection s).val x⟩ : TotalSpace ℝ V) =
        ⟨q_K.localCoord y x • q_K.localSection y y,
          act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
            (((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
              ey.symmₗ ℝ (q_K.localSection y y) 1)⟩ :=
      hmk.trans (act.mk_actFiber _ _ _).symm
    have hne_frame : ey.symmₗ ℝ (q_K.localSection y y) 1 ≠ 0 := by
      intro h0
      have h1 := triv_snd_symmₗ ey hy.2 1
      rw [h0, triv_snd_zero ey hy.2] at h1
      exact zero_ne_one h1
    change (act.liftToEquivariantSection s).val x = 0 ↔ s (q_K.proj x) = 0
    constructor
    · intro h0
      have hzero : act.actFiber (q_K.localCoord y x) (q_K.localSection y y)
          (((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 •
            ey.symmₗ ℝ (q_K.localSection y y) 1) = 0 := by
        rw [h0] at hEq
        exact (eq_of_heq (TotalSpace.mk.inj ((mk_zero_eq_of_eq (V := V) hback).trans hEq)).2).symm
      have hsmul0 := (act.actFiber_eq_zero_iff _ _ _).mp hzero
      have ha0 : ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 = 0 :=
        (smul_eq_zero.mp hsmul0).resolve_right hne_frame
      have hsym := triv_symmₗ_snd (act.quotientLineCore.localTriv y) hy_base (s y)
      rw [ha0, map_zero] at hsym
      exact hsym.symm
    · intro h0
      have ha0 : ((act.quotientLineCore.localTriv y) ⟨y, s y⟩).2 = 0 := by
        rw [h0]
        exact triv_snd_zero (act.quotientLineCore.localTriv y) hy_base
      rw [ha0, zero_smul, map_zero] at hEq
      exact eq_of_heq (TotalSpace.mk.inj (hEq.trans (mk_zero_eq_of_eq (V := V) hback))).2

end Bijection

end EquivariantSections

end SmoothLineBundleAction

end PaperLib.Kirillov
