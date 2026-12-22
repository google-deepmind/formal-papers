/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EquivariantModel
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import PaperLib.Geometry.IndexTheory.CompactLinearization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Berline–Vergne Primitive and Boundaryless Stokes Cutoff Identity

Establishes the local chart pullback identity for the Berline–Vergne transgression primitive,
radial-cutoff rescaling, and the global boundaryless Stokes cutoff identity away from the zero
locus.

## Main declarations

- `TauCeti.local_gamma_eq_mpullback_modelGamma`: local identification of the manifold primitive
  with the pulled-back Euclidean model primitive `modelGamma`.
- `TauCeti.extDeriv_radialCutoff_comp_smul`, `TauCeti.radial_cutoff_in_chart_props`: radial
  cutoff differentiation and support properties in a linearization chart.
- `TauCeti.stokes_cutoff_identity`: global boundaryless Stokes identity relating the top-form
  integral to radial cutoff boundary integrals around the zero locus.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private def castF {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) : RoughForm I M ℝ b := h ▸ φ

private lemma castF_apply {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) (x : M)
    (v : Fin b → TangentSpace I x) : castF h φ x v = φ x (v ∘ Fin.cast h) := by subst h; rfl

private lemma castF_prop {P : ∀ {k}, RoughForm I M ℝ k → Prop} {a b : ℕ} (h : a = b)
    {φ : RoughForm I M ℝ a} (hφ : P φ) : P (castF h φ) := by subst h; exact hφ

private lemma mextDeriv_castF {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) (x : M)
    (v : Fin (b + 1) → TangentSpace I x) :
    mextDeriv (castF h φ) x v = mextDeriv φ x (v ∘ Fin.cast (congrArg (· + 1) h)) := by
  subst h; rfl

private lemma wedge_at {k l : ℕ} {φ φ' : RoughForm I M ℝ k} {ψ ψ' : RoughForm I M ℝ l}
    {x : M} (hφ : φ x = φ' x) (hψ : ψ x = ψ' x) : (φ.wedge ψ) x = (φ'.wedge ψ') x := by
  ext u; simp [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hφ, hψ]

private lemma wedge_castL {a a' b : ℕ} (ha : a = a') (φ : RoughForm I M ℝ a)
    (ψ : RoughForm I M ℝ b) (x : M) (u : Fin (a' + b) → TangentSpace I x) :
    ((castF ha φ).wedge ψ) x u = (φ.wedge ψ) x (u ∘ Fin.cast (by omega)) := by subst ha; rfl

private abbrev IsCAt [IsManifold I 1 M] (n : WithTop ℕ∞) (y : M) {k : ℕ}
    (φ : RoughForm I M ℝ k) : Prop :=
  ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) n
    (fun z ↦ Bundle.TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) z (φ z)) y

private lemma isCAt_evZero [IsManifold I 1 M] {k : ℕ} {n : WithTop ℕ∞} {y : M}
    {φ : RoughForm I M ℝ k} (h : ∀ᶠ z in 𝓝 y, φ z = 0) : IsCAt n y φ :=
  ((IsSmoothForm.zero n).contMDiff y).congr_of_eventuallyEq
    (h.mono fun z hz ↦ congrArg (Bundle.TotalSpace.mk' _ z) hz)

private lemma isCAt_mextDeriv_sum [IsManifold I 1 M] {ι : Type*} {k : ℕ} {y : M}
    (t : Finset ι) (φ : ι → RoughForm I M ℝ k) (hφ : ∀ i ∈ t, IsCAt 1 y (φ i)) :
    IsCAt 1 y (∑ i ∈ t, φ i) ∧ mextDeriv (∑ i ∈ t, φ i) y = ∑ i ∈ t, mextDeriv (φ i) y := by
  classical
  let hd := fun {ψ : RoughForm I M ℝ k} (h : IsCAt 1 y ψ) ↦
    (RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt _ h).differentiableWithinAt
      one_ne_zero
  induction t using Finset.induction_on with
  | empty => exact ⟨isCAt_evZero (Eventually.of_forall fun _ ↦ by simp), by simp⟩
  | @insert a t ha ih =>
    obtain ⟨hct, hdt⟩ := ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hca := hφ a (Finset.mem_insert_self a t)
    refine ⟨by simpa only [IsCAt, Finset.sum_insert ha, Pi.add_apply] using hca.add_section hct, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mextDeriv_add (hd hca) (hd hct), hdt]

variable [IsManifold I ∞ M]

/-- In a linearization chart `e`, the primitive `γ r` agrees with `e^* (modelGamma B T r)`. -/
theorem local_gamma_eq_mpullback_modelGamma
    {V : (x : M) → TangentSpace I x} {α : SmoothForm I M ℝ 1}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {T : E →L[ℝ] E} {e : OpenPartialHomeomorph M E}
    (he_smooth : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (he_vel : ∀ y ∈ e.source, mfderiv I 𝓘(ℝ, E) e y (V y) = T (e y))
    (hα_loc : ∀ y ∈ e.source, α.val y =
      mpullback I 𝓘(ℝ, E) e (modelOneForm B T : RoughForm 𝓘(ℝ, E) E ℝ 1) y)
    (r : ℕ) {y : M} (hy : y ∈ e.source) :
    let dα : SmoothForm I M ℝ 2 := ⟨mextDeriv α.val, mextDeriv_mem_smoothBundleForms α.property⟩
    let f : M → ℝ := fun z ↦ α.val z ![V z]
    (-(f y ^ (r + 1))⁻¹) • (SmoothForm.wedge (SmoothForm.wedgePow dα r) α).val y =
      mpullback I 𝓘(ℝ, E) e (modelGamma B T r : RoughForm 𝓘(ℝ, E) E ℝ (2 * r + 1)) y := by
  intro dα f
  let α_m : RoughForm 𝓘(ℝ, E) E ℝ 1 := modelOneForm B T
  let ω_v : E [⋀^Fin 2]→L[ℝ] ℝ := modelTwoForm B T
  let df : TangentSpace I y →L[ℝ] E := mfderiv I 𝓘(ℝ, E) e y
  have he_nhds := e.open_source.mem_nhds hy
  have hα_df : α.val y = (modelOneForm B T (e y)).compContinuousLinearMap df := by
    rw [show α.val y = mpullback I 𝓘(ℝ, E) e α_m y from hα_loc y hy]; ext
    rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl
  have hω_df : dα.val y = ω_v.compContinuousLinearMap df := by
    change mextDeriv α.val y = _
    rw [mextDeriv_congr_of_eventuallyEq (eventually_of_mem he_nhds hα_loc :
        ∀ᶠ z in 𝓝 y, α.val z = mpullback I 𝓘(ℝ, E) e α_m z),
      ← mpullback_mextDeriv_at (((he_smooth y hy).contMDiffAt he_nhds).of_le (by decide))
        (((isSmoothForm_modelSpace_iff (n := (1 : WithTop ℕ∞)) (φ := α_m)).mpr
          ((contDiff_modelOneForm B T).of_le (by decide))).contMDiff (e y))]
    ext v; rw [mpullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      mextDeriv_eq_extDeriv, extDeriv_modelOneForm]; rfl
  have hf_loc : f y = B (T (e y)) (T (e y)) := by
    dsimp only [f]
    rw [hα_df, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      show df ∘ ![V y] = ![T (e y)] from funext fun i ↦ by fin_cases i; exact he_vel y hy]
    exact modelOneForm_apply B T (e y) (T (e y))
  let γ_m : RoughForm 𝓘(ℝ, E) E ℝ (2 * r + 1) := modelGamma B T r
  ext v; change _ = mpullback I 𝓘(ℝ, E) e γ_m y v
  rw [smul_apply, smul_eq_mul, SmoothForm.coe_wedge,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, hω_df, hα_df,
    ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
    ← ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap, hf_loc, mpullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (by rw [smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_def] : (-((B (T (e y)) (T (e y))) ^ (r + 1))⁻¹ •
    ContinuousAlternatingMap.wedge (ω_v.wedgePow r) (modelOneForm B T (e y))) (df ∘ v) = _).symm

/-- Rescaling identity for `extDeriv` of the radial cutoff `ρ(B u u / ε^2)`. -/
theorem extDeriv_radialCutoff_comp_smul
    (B : E →L[ℝ] E →L[ℝ] ℝ) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {ε : ℝ} (hε : ε ≠ 0) (z : E) :
    (extDeriv (fun u : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (ρ (B u u / ε ^ 2))) (ε • z)).compContinuousLinearMap
        (ε • ContinuousLinearMap.id ℝ E) =
      extDeriv (fun u : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (ρ (B u u))) z := by
  let S : E →L[ℝ] E := ε • ContinuousLinearMap.id ℝ E
  let c1 : E [⋀^Fin 0]→L[ℝ] ℝ := ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  have hω : (fun u : E ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (ρ (B u u / ε ^ 2))) =
      fun u ↦ ρ (B u u / ε ^ 2) • c1 := by funext u; ext; simp [c1]
  have hd : DifferentiableAt ℝ (fun u : E ↦ ρ (B u u / ε ^ 2) • c1) (S z) :=
    (((hρ.differentiable (by simp)).comp (by fun_prop)).smul_const c1) (S z)
  have hq : ∀ u : E, B (S u) (S u) / ε ^ 2 = B u u := fun u ↦ by
    have hB : B (S u) (S u) = ε * (ε * B u u) := by simp [S, map_smul]
    rw [hB]; field_simp [hε]
  change (extDeriv _ (S z)).compContinuousLinearMap S = _
  rw [hω, ← S.extDeriv_pullback (x := z) hd]
  congr 1; funext u; ext; simp [c1, hq]

omit [IsManifold I ∞ M] in
/-- Pullback of a chart-local cutoff `ρ_p_ε` has compact support inside `e.source` and is smooth. -/
theorem radial_cutoff_in_chart_props [FiniteDimensional ℝ E] [T2Space M]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hBpos : ∀ u : E, u ≠ 0 → 0 < B u u)
    {e : OpenPartialHomeomorph M E} {r : ℝ}
    (he_tgt : e.target = {v : E | B v v < r ^ 2})
    (he_smooth : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ1 : ∀ t ∈ Icc (-1 : ℝ) (1 / 4), ρ t = 1)
    (hρ0 : ∀ t : ℝ, 3 / 4 ≤ t → ρ t = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < r) :
    let ρ_M : M → ℝ := Set.indicator e.source (fun y ↦ ρ (B (e y) (e y) / ε ^ 2))
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ_M ∧
    tsupport ρ_M ⊆ e.symm '' {v : E | B v v ≤ (3 / 4) * ε ^ 2} ∧
    e.symm '' {v : E | B v v ≤ (3 / 4) * ε ^ 2} ⊆ e.source ∧
    (∀ y ∈ e.source, B (e y) (e y) ≤ (1 / 4) * ε ^ 2 → ρ_M y = 1) := by
  intro ρ_M
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  let K : Set E := {v | B v v ≤ (3 / 4) * ε ^ 2}
  have hsub : K ⊆ e.target := fun v (hv : B v v ≤ _) ↦ by
    rw [he_tgt]; exact hv.trans_lt (by nlinarith)
  have hK : e.symm '' K ⊆ e.source := fun _ ⟨_, hv, h⟩ ↦ h ▸ e.map_target (hsub hv)
  have hsupp : tsupport ρ_M ⊆ e.symm '' K :=
    closure_minimal (fun y hy ↦ by
      by_cases hys : y ∈ e.source
      · exact ⟨e y, ((div_lt_iff₀ hε2).mp (lt_of_not_ge fun hge ↦
          hy (by simp [ρ_M, indicator_of_mem hys, hρ0 _ hge]))).le, e.left_inv hys⟩
      · exact absurd (indicator_of_notMem hys _) hy)
      ((isCompact_closed_sublevel_bilinear hBpos _).image_of_continuousOn
        (e.continuousOn_symm.mono hsub)).isClosed
  refine ⟨contMDiff_of_tsupport fun y hy ↦ ?_, hsupp, hK, fun y hy hle ↦ ?_⟩
  · have hys := hK (hsupp hy)
    have hnh := e.open_source.mem_nhds hys
    exact ((hρ_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun u ↦
      B u u / ε ^ 2)).contMDiff.contMDiffAt.comp y
      ((he_smooth y hys).contMDiffAt hnh)).congr_of_eventuallyEq
      (eventually_of_mem hnh fun z hz ↦ by simp [ρ_M, indicator_of_mem hz])
  · dsimp only [ρ_M]; rw [indicator_of_mem hy]; refine hρ1 _ ⟨?_, (div_le_iff₀ hε2).mpr hle⟩
    have hnn : 0 ≤ B (e y) (e y) :=
      (eq_or_ne (e y) 0).elim (fun h0 ↦ by simp [h0]) (fun h0 ↦ (hBpos _ h0).le)
    linarith [div_nonneg hnn hε2.le]

/-- Boundaryless Stokes cutoff identity `∫_M χ_ε • η_{2m} = ∑_{p ∈ s} ∫_M d(ρ_{p,ε}) ∧ β`. -/
theorem stokes_cutoff_identity [FiniteDimensional ℝ E] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M]
    {m' : ℕ} (o : Manifold.Orientation I M (Fin (2 * (m' + 1))))
    {V : (x : M) → TangentSpace I x}
    (hV : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)))
    {s : Finset M} (α : SmoothForm I M ℝ 1)
    (hα_inv : mlieDerivForm V α.val = 0)
    (hα_pos : ∀ y : M, y ∉ s → 0 < α.val y ![V y])
    (η : (k : Fin (m' + 2)) → SmoothForm I M ℝ (2 * k.val))
    (hη : ∀ k : Fin (m' + 1), mextDeriv (η k.castSucc).val = RoughForm.interior V (η k.succ).val)
    {r : ℝ}
    (B : ∀ p ∈ s, E →L[ℝ] E →L[ℝ] ℝ)
    (hBpos : ∀ p (hp : p ∈ s), ∀ u : E, u ≠ 0 → 0 < B p hp u u)
    (e : ∀ p ∈ s, OpenPartialHomeomorph M E)
    (hp_e : ∀ p (hp : p ∈ s), p ∈ (e p hp).source)
    (he_p : ∀ p (hp : p ∈ s), e p hp p = 0)
    (he_tgt : ∀ p (hp : p ∈ s), (e p hp).target = {v : E | B p hp v v < r ^ 2})
    (he_disj : ∀ p (hp : p ∈ s), ∀ q (hq : q ∈ s), p ≠ q →
      Disjoint (e p hp).source (e q hq).source)
    (he_smooth : ∀ p (hp : p ∈ s), ContMDiffOn I 𝓘(ℝ, E) ∞ (e p hp) (e p hp).source)
    {ρ : ℝ → ℝ} (hρ_smooth : ContDiff ℝ ∞ ρ)
    (hρ1 : ∀ t ∈ Icc (-1 : ℝ) (1 / 4), ρ t = 1)
    (hρ0 : ∀ t : ℝ, 3 / 4 ≤ t → ρ t = 0)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < r) :
    let dα : SmoothForm I M ℝ 2 := ⟨mextDeriv α.val, mextDeriv_mem_smoothBundleForms α.property⟩
    let f : M → ℝ := fun z ↦ α.val z ![V z]
    let γ : (j : ℕ) → RoughForm I M ℝ (2 * j + 1) :=
      fun j y ↦ -(f y ^ (j + 1))⁻¹ • (SmoothForm.wedge (SmoothForm.wedgePow dα j) α).val y
    let β : RoughForm I M ℝ (2 * m' + 1) :=
      ∑ k : Fin (m' + 1),
        (by omega : 2 * (m' - k.val) + 1 + 2 * k.val = 2 * m' + 1) ▸
          ((γ (m' - k.val)).wedge (η k.castSucc).val)
    let ρ_M : ∀ p ∈ s, M → ℝ := fun p hp ↦
      Set.indicator (e p hp).source (fun y ↦ ρ (B p hp (e p hp y) (e p hp y) / ε ^ 2))
    let χ : M → ℝ := fun y ↦ 1 - ∑ p ∈ s.attach, ρ_M p.val p.property y
    integralTopForm o (fun y ↦ χ y • (η (Fin.last (m' + 1))).val y) =
      ∑ p ∈ s.attach, integralTopForm o
        ((by omega : 0 + 1 + (2 * m' + 1) = 2 * (m' + 1)) ▸
          ((mextDeriv (RoughForm.ofFunction I (ρ_M p.val p.property))).wedge β)) := by
  classical
  intro dα f γ β ρ_M χ
  have hdim : Module.finrank ℝ E = 2 * (m' + 1) := by simpa using o.card_eq.symm
  have hint_α : RoughForm.interior V α.val = RoughForm.ofFunction I f := by
    funext z; ext; rw [RoughForm.interior_apply, RoughForm.ofFunction_apply]
    congr 1; funext i; fin_cases i; rfl
  have hf_c1 : ContMDiff I 𝓘(ℝ, ℝ) 1 f :=
    isSmoothForm_ofFunction_iff.mp (hint_α ▸ (α.isSmoothForm.of_le (by decide)).interior hV)
  have hγ_c1 : ∀ y ∉ s, ∀ j, IsCAt 1 y (γ j) := fun y hys j ↦
    (((contDiffAt_inv ℝ (pow_ne_zero _ (hα_pos y hys).ne')).contMDiffAt.comp y
      ((hf_c1 y).pow _)).neg).smul_section
        ((((dα.wedgePow j).wedge α).contMDiff y).of_le (by decide))
  let term : Fin (m' + 1) → RoughForm I M ℝ (2 * m' + 1) := fun k ↦
    castF (by omega : 2 * (m' - k.val) + 1 + 2 * k.val = 2 * m' + 1)
      ((γ (m' - k.val)).wedge (η k.castSucc).val)
  have hterm_c1 : ∀ y ∉ s, ∀ k, IsCAt 1 y (term k) := fun y hys k ↦
    castF_prop (P := IsCAt 1 y) _ <| by
      simpa only [IsCAt, RoughForm.wedge_def, Fin.val_castSucc] using
        (hγ_c1 y hys _).wedgeWith_form _ (((η k.castSucc).contMDiff y).of_le (by decide))
  have hβ_sum : ∀ y ∉ s, IsCAt 1 y β ∧ mextDeriv β y = ∑ k, mextDeriv (term k) y := fun y hys ↦
    isCAt_mextDeriv_sum Finset.univ term fun k _ ↦ hterm_c1 y hys k
  have hdβ : ∀ y ∉ s, mextDeriv β y = (η (Fin.last (m' + 1))).val y := by
    intro y hys
    have hf_ne : f y ≠ 0 := (hα_pos y hys).ne'
    have hf_md := (hf_c1 y).mdifferentiableAt one_ne_zero
    have htop0 : ∀ {d} (φ : TangentSpace I y [⋀^Fin d]→L[ℝ] ℝ), 2 * (m' + 1) < d → φ = 0 :=
      fun φ h ↦ φ.eq_zero_of_finrank_lt
        (by rw [show Module.finrank ℝ (TangentSpace I y) = _ from hdim, Fintype.card_fin]; exact h)
    have h0 : (dα.wedgePow 0).val = RoughForm.ofFunction I (fun _ : M ↦ (1 : ℝ)) := by
      funext z; ext
      rw [SmoothForm.wedgePow_apply, ContinuousAlternatingMap.wedgePow_zero_apply,
        RoughForm.ofFunction_apply]
    have hdpow : ∀ j, mextDeriv (dα.wedgePow j).val = 0 := fun j ↦ by
      induction j with
      | zero =>
        funext z
        rw [Pi.zero_apply, h0, mextDeriv_ofFunction_apply_eq_zero_iff]; exact mfderiv_const
      | succ j ih =>
        funext z; ext v
        rw [SmoothForm.wedgePow_succ, SmoothForm.coe_wedge,
          mextDeriv_wedge ((dα.wedgePow j).mdifferentiable z) (dα.mdifferentiable z) v,
          ih, SmoothForm.mextDeriv_mextDeriv α]; simp
    have hcurry : ContinuousAlternatingMap.curryLeftTopological (n := 1) (dα.val y) (V y) =
        -mextDeriv (RoughForm.ofFunction I f) y := by
      have h0' := congrFun (hα_inv.symm.trans (SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add
        (hV.mdifferentiable one_ne_zero))) y
      rw [Pi.zero_apply, Pi.add_apply, hint_α] at h0'
      rw [← eq_neg_of_add_eq_zero_left h0'.symm]; ext w
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply, RoughForm.interior_apply]
    have hγ_eq : ∀ {a b : ℕ} (h : a = b), (γ a).interior V y =
        castF (by omega : 2 * b = 2 * a) ((γ b).interior V) y := by intro a b h; subst h; rfl
    have hdγ : ∀ j, mextDeriv (γ j) y = (γ (j + 1)).interior V y := by
      intro j; ext v
      have hder : HasDerivAt (fun x : ℝ ↦ -(x ^ (j + 1))⁻¹)
          (((j + 1 : ℕ) : ℝ) * (f y ^ (j + 2))⁻¹) (f y) := by
        convert ((hasDerivAt_pow (j + 1) (f y)).inv (pow_ne_zero _ hf_ne)).neg using 1
        simp only [Nat.add_sub_cancel]; field_simp [hf_ne]; ring
      have hc_md : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z ↦ -(f z ^ (j + 1))⁻¹) y :=
        (hder.differentiableAt.mdifferentiableAt).comp y hf_md
      rw [show γ j = fun z ↦ (-(f z ^ (j + 1))⁻¹) • ((dα.wedgePow j).wedge α).val z from rfl,
        mextDeriv_fun_smul hc_md (((dα.wedgePow j).wedge α).mdifferentiable y) v,
        SmoothForm.coe_wedge, mextDeriv_wedge ((dα.wedgePow j).mdifferentiable y)
          (α.mdifferentiable y) v, hdpow j, Even.neg_one_pow ⟨j, by omega⟩, one_smul,
        RoughForm.wedge_zero_left, Pi.zero_apply, FunLike.coe_zero, Pi.zero_apply,
        show (0 : ℝ) + _ = _ from zero_add _,
        wedge_at (φ' := (((j + 1 : ℕ) : ℝ) * (f y ^ (j + 2))⁻¹) •
          mextDeriv (RoughForm.ofFunction I f)) (mextDeriv_ofFunction_comp_of_hasDerivAt hf_md hder)
          rfl, RoughForm.wedge_smul_left, Pi.smul_apply, smul_apply,
        smul_eq_mul]
      have hleft : RoughForm.interior V (dα.wedgePow (j + 1)).val y = ((-(((j + 1 : ℕ) : ℝ))) •
          castF (by omega : 1 + 2 * j = 2 * j + 1)
            ((mextDeriv (RoughForm.ofFunction I f)).wedge (dα.wedgePow j).val)) y := by
        ext u
        rw [RoughForm.interior_apply, Pi.smul_apply, smul_apply,
          smul_eq_mul, castF_apply, SmoothForm.wedgePow_apply,
          ContinuousAlternatingMap.wedgePow_succ_apply_vecCons, hcurry, ← neg_one_smul ℝ,
          ContinuousAlternatingMap.pairedWedge_smul_left, ← SmoothForm.wedgePow_apply,
          RoughForm.wedge_def, RoughForm.wedgeWith_apply']
        simp only [neg_one_smul, neg_apply, Nat.cast_add, Nat.cast_one]
        ring
      have hγ_int : (γ (j + 1)).interior V y v = -(f y ^ (j + 2))⁻¹ *
          RoughForm.interior V (RoughForm.wedge (dα.wedgePow (j + 1)).val α.val) y v := by
        rw [RoughForm.interior_apply, RoughForm.interior_apply]; simp [γ, SmoothForm.coe_wedge]
      rw [hγ_int,
        RoughForm.interior_wedge_apply (k := 2 * j + 1) (l :=
            0) V (dα.wedgePow (j + 1)).val α.val y v,
        Even.neg_one_pow ⟨j + 1, by omega⟩, one_smul, hint_α, RoughForm.wedge_apply_zero_right,
        RoughForm.ofFunction_apply, wedge_at hleft rfl, RoughForm.wedge_smul_left, Pi.smul_apply,
        smul_apply, smul_eq_mul, wedge_castL, RoughForm.wedge_assoc,
        SmoothForm.wedgePow_succ, SmoothForm.coe_wedge]
      exact (fun ha hb ↦ by rw [ha, hb]; field_simp [hf_ne]; ring : ∀ {a₁ a₂ b₁ b₂ : ℝ},
        a₁ = a₂ → b₁ = b₂ →
        ((j + 1 : ℕ) : ℝ) * (f y ^ (j + 2))⁻¹ * a₁ + -(f y ^ (j + 1))⁻¹ * b₁ =
        -(f y ^ (j + 2))⁻¹ * (-((j + 1 : ℕ) : ℝ) * a₂ + b₂ * f y))
        (congrArg _ (funext fun _ ↦ rfl)) (congrArg _ (funext fun _ ↦ rfl))
    let A : Fin (m' + 2) → TangentSpace I y [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun j ↦
      castF (by omega : 2 * (m' + 1 - j.val) + 2 * j.val = 2 * (m' + 1))
        (((γ (m' + 1 - j.val)).interior V).wedge (η j).val) y
    have htele : ∀ k : Fin (m' + 1), mextDeriv (term k) y = A k.castSucc - A k.succ := by
      intro k; ext v
      have hdeg : 2 * (m' - k.val) + 1 + 2 * k.val = 2 * m' + 1 := by omega
      have hodd : (-1 : ℝ) ^ (2 * (m' - k.val) + 1) = -1 := Odd.neg_one_pow ⟨m' - k.val, by omega⟩
      rw [show term k = castF hdeg ((γ (m' - k.val)).wedge (η k.castSucc).val) from rfl,
        mextDeriv_castF, mextDeriv_wedge ((hγ_c1 y hys _).mdifferentiableAt one_ne_zero)
          ((η k.castSucc).mdifferentiable y),
        hodd, neg_one_smul, ← sub_eq_add_neg, sub_apply]
      refine congrArg₂ (· - ·) ?_ ?_
      · have hkc : k.castSucc.val = k.val := Fin.val_castSucc k
        rw [wedge_at (hdγ (m' - k.val)) rfl]
        change ((γ (m' - k.val +
            1)).interior V).wedge (η k.castSucc).val y (v ∘ Fin.cast (by omega)) =
          A k.castSucc v
        rw [wedge_at (hγ_eq (b := m' + 1 - k.castSucc.val) (by omega)) rfl, wedge_castL (by omega)]
        dsimp only [A]; rw [castF_apply]; rfl
      · have hks : k.succ.val = k.val + 1 := Fin.val_succ k
        rw [hη k]
        let wv : Fin (2 * (m' - k.val) + 1 + (2 * k.val + 1)) → TangentSpace I y :=
          v ∘ Fin.cast (by omega)
        have hinter0 : ((γ (m' - k.val)).wedge (η k.succ).val).interior V y wv = 0 := by
          rw [RoughForm.interior_apply, htop0 (((γ (m' -
              k.val)).wedge (η k.succ).val) y) (by omega)]
          rfl
        rw [RoughForm.interior_wedge_apply V (γ (m' - k.val)) (η k.succ).val y wv,
          hodd, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hinter0
        change (γ (m' - k.val)).wedge (RoughForm.interior V (η k.succ).val) y wv = A k.succ v
        rw [← hinter0, wedge_at (hγ_eq (b := m' + 1 - k.succ.val) (by omega)) rfl,
          wedge_castL (by omega)]
        dsimp only [A]; rw [castF_apply]; rfl
    have hA0 : A 0 = 0 := castF_prop (P := fun φ ↦ φ y = 0) _ <| by
      have hint_top : (γ (m' + 1)).interior V y = (0 : RoughForm I M ℝ _) y := by
        ext; rw [RoughForm.interior_apply, htop0 (γ (m' + 1) y) (by omega)]; rfl
      rw [show m' + 1 - (0 : Fin (m' + 2)).val = m' + 1 from rfl, wedge_at hint_top rfl,
        RoughForm.wedge_zero_left]; rfl
    have hAlast : A (Fin.last (m' + 1)) = -(η (Fin.last (m' + 1))).val y := by
      ext v; dsimp only [A]
      have hlast0 : 0 = 2 * (m' + 1 - (Fin.last (m' + 1)).val) := by
        rw [Fin.val_last, Nat.sub_self, mul_zero]
      have hint0 : (γ (m' + 1 - (Fin.last (m' + 1)).val)).interior V y =
          castF hlast0 (RoughForm.ofFunction I (fun _ : M ↦ (-1 : ℝ))) y := by
        rw [hγ_eq (b := 0) (by rw [Fin.val_last, Nat.sub_self])]; ext u
        rw [castF_apply, castF_apply, RoughForm.ofFunction_apply, RoughForm.interior_apply]
        change -(f y ^ 1)⁻¹ * (((dα.wedgePow 0).wedge α).val y (Matrix.vecCons (V y) _)) = -1
        rw [SmoothForm.coe_wedge, h0, RoughForm.ofFunction_wedge_apply, one_mul, pow_one,
          show (fun i : Fin 1 ↦ Matrix.vecCons (V y) (u ∘ Fin.cast _)
            (Fin.cast (zero_add 1).symm i)) = ![V y] from funext fun i ↦ by fin_cases i; rfl,
          neg_mul, inv_mul_cancel₀ hf_ne]
      rw [castF_apply, wedge_at hint0 rfl, wedge_castL hlast0,
        RoughForm.ofFunction_wedge_apply, neg_apply, neg_one_mul]
      congr 2
    rw [(hβ_sum y hys).2]; simp_rw [htele]
    rw [Finset.sum_sub_distrib, eq_sub_of_add_eq (Fin.sum_univ_castSucc A).symm,
      eq_sub_of_add_eq' (Fin.sum_univ_succ A).symm, hA0, hAlast, sub_neg_eq_add, sub_zero,
      add_sub_cancel_left]
  have hρ_props := fun p (hp : p ∈ s) ↦ radial_cutoff_in_chart_props (hBpos p hp)
    (he_tgt p hp) (he_smooth p hp) hρ_smooth hρ1 hρ0 hε_pos hε_lt
  have hnear : ∀ q ∈ s, (∀ᶠ z in 𝓝 q, χ z = 0) ∧
      ∀ p (hp : p ∈ s), ∀ᶠ z in 𝓝 q, mextDeriv (RoughForm.ofFunction I (ρ_M p hp)) z = 0 := by
    intro q hq
    let U : Set M := {y ∈ (e q hq).source | B q hq (e q hq y) (e q hq y) < (1 / 4) * ε ^ 2}
    have hU : IsOpen U := (e q hq).continuousOn.isOpen_inter_preimage (e q hq).open_source
      (isOpen_lt (by fun_prop : Continuous fun v : E ↦ B q hq v v) continuous_const)
    have hqU : U ∈ 𝓝 q := hU.mem_nhds ⟨hp_e q hq, by rw [he_p q hq, map_zero]; positivity⟩
    have hval : ∀ p (hp : p ∈ s), ∀ y ∈ U, ρ_M p hp y = if p = q then 1 else 0 := fun p hp y hy ↦ by
      split_ifs with hpq
      · subst hpq; exact (hρ_props p hp).2.2.2 y hy.1 hy.2.le
      · simp [ρ_M, indicator_of_notMem (disjoint_right.mp (he_disj p hp q hq hpq) hy.1)]
    refine ⟨eventually_of_mem hqU fun y hy ↦ ?_, fun p hp ↦ eventually_of_mem hqU fun z hz ↦ ?_⟩
    · dsimp only [χ]
      rw [Finset.sum_congr rfl fun (p : {x // x ∈ s}) _ ↦ hval p.val p.property y hy,
        Finset.sum_attach s (fun p ↦ if p = q then (1 : ℝ) else 0)]
      simp [hq]
    · rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const (g := 0) (c := if p = q then 1 else 0)
        (eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ by
          rw [hval p hp w hw, Pi.zero_apply, zero_add]), mextDeriv_ofFunction_zero]; rfl
  have hsum_ρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z ↦ ∑ p ∈ s.attach, ρ_M p.val p.property z) :=
    ContMDiff.sum fun p _ ↦ (hρ_props p.val p.property).1
  have hχ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := contMDiff_const.sub hsum_ρ
  have hχβ_sm : IsSmoothForm I 1 (fun y ↦ χ y • β y) := by
    rw [isSmoothForm_def]; intro y
    by_cases hys : y ∈ s
    · exact isCAt_evZero ((hnear y hys).1.mono fun z hz ↦ by simp [hz])
    · exact ((hχ_sm y).of_le (by decide)).smul_section (hβ_sum y hys).1
  let bdTerm : {p // p ∈ s} → RoughForm I M ℝ (2 * (m' + 1)) := fun p ↦
    castF (by omega : 0 + 1 + (2 * m' + 1) = 2 * (m' + 1))
      ((mextDeriv (RoughForm.ofFunction I (ρ_M p.val p.property))).wedge β)
  have hbd_sm : ∀ p ∈ s.attach, IsSmoothForm I 0 (bdTerm p) := by
    intro p _; refine castF_prop (P := IsSmoothForm I 0) _ ?_; rw [isSmoothForm_def]; intro y
    by_cases hys : y ∈ s
    · exact isCAt_evZero (((hnear y hys).2 p.val p.property).mono fun z hz ↦ by
        simp [wedge_at (φ' := 0) hz rfl])
    · have hdρ := isSmoothForm_mextDeriv
        (isSmoothForm_ofFunction_iff.mpr (hρ_props p.val p.property).1) (n := ∞) (by simp)
      simpa only [RoughForm.wedge_def] using
        ((hdρ.contMDiff y).of_le zero_le).wedgeWith_form _ ((hβ_sum y hys).1.of_le zero_le)
  let topTerm : RoughForm I M ℝ (2 * (m' + 1)) := fun y ↦ χ y • (η (Fin.last (m' + 1))).val y
  have hmd_eq : mextDeriv (fun y ↦ χ y • β y) = -(∑ p ∈ s.attach, bdTerm p) + topTerm := by
    funext y
    by_cases hys : y ∈ s
    · have hlhs : mextDeriv (fun z ↦ χ z • β z) y = 0 := by
        rw [mextDeriv_congr_of_eventuallyEq ((hnear y hys).1.mono fun z hz ↦ by
          simp [hz] : ∀ᶠ z in 𝓝 y, χ z • β z = (0 : RoughForm I M ℝ (2 * m' + 1)) z),
          mextDeriv_zero]; rfl
      have hbd0 : ∀ p ∈ s.attach, bdTerm p y = 0 := fun p _ ↦
        castF_prop (P := fun φ ↦ φ y = 0) _ <| by
          simp [wedge_at (φ' := 0) ((hnear y hys).2 p.val p.property).self_of_nhds rfl]
      simp [topTerm, hlhs, Finset.sum_eq_zero hbd0, (hnear y hys).1.self_of_nhds]
    · have hdχ : mextDeriv (RoughForm.ofFunction I χ) y =
          -∑ p ∈ s.attach, mextDeriv (RoughForm.ofFunction I (ρ_M p.val p.property)) y := by
        rw [mextDeriv_ofFunction_eq_of_eventuallyEq_add_const
          (g := fun z ↦ -∑ p ∈ s.attach, ρ_M p.val p.property z) (c := (1 : ℝ))
          (Eventually.of_forall fun z ↦ by
            simp [χ, sub_eq_neg_add]),
          show RoughForm.ofFunction I (fun z ↦ -∑ p ∈ s.attach, ρ_M p.val p.property z) =
            -(∑ p ∈ s.attach, RoughForm.ofFunction I (ρ_M p.val p.property)) by funext z; ext; simp,
          mextDeriv_neg, mextDeriv_sum _ _ fun p _ ↦
            isSmoothForm_ofFunction_iff.mpr ((hρ_props p.val p.property).1.of_le (by decide))]
        simp
      ext v
      have htopv : ((-∑ p ∈ s.attach, bdTerm p + topTerm) y) v =
          -(∑ p ∈ s.attach, bdTerm p y v) + χ y * (η (Fin.last (m' + 1))).val y v := by
        simp [topTerm]
      rw [mextDeriv_fun_smul ((hχ_sm y).mdifferentiableAt (by decide))
        ((hβ_sum y hys).1.mdifferentiableAt one_ne_zero) v, hdβ y hys, htopv]
      congr 1
      rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', hdχ, ← neg_one_smul ℝ,
        ContinuousAlternatingMap.pairedWedge_smul_left,
        ContinuousAlternatingMap.pairedWedge_sum_left]
      simp [bdTerm, castF_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply']
  have hstokes := integralTopForm_mextDeriv_eq_zero o hχβ_sm (isClosed_tsupport _).isCompact
  rw [hmd_eq, integralTopForm_add_of_compactSpace o (IsSmoothForm.sum _ _ hbd_sm).neg
    (((η (Fin.last (m' + 1))).isSmoothForm.of_le zero_le).fun_smul (hχ_sm.of_le zero_le)),
    ← neg_one_smul ℝ (∑ p ∈ s.attach, bdTerm p), integralTopForm_smul,
    integralTopForm_sum o bdTerm s.attach fun p hp ↦
      (hbd_sm p hp).integrableTopForm (isClosed_tsupport _).isCompact
        (Module.finBasisOfFinrankEq ℝ E hdim)] at hstokes
  dsimp only [bdTerm, castF] at hstokes; linarith

end TauCeti
