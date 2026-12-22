/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Locally Piecewise $C^1$ Functions, Clarke Inclusion, and Semismoothness

Foundational theory of locally piecewise continuously differentiable ($\mathrm{PC}^1$) maps on
real normed spaces (Scholtes; Facchinei–Pang; Chaney):

- **Piecewise $C^1$ predicates**: `Optimization.IsPiecewiseC1On` on open sets and
  `Optimization.IsPiecewiseC1At` pointwise, defined via continuity together with a finite cover of
  selection functions of class $C^1$ (`ContDiffOn ℝ 1`).
- **Closure calculus**: smoothness embedding (`ContDiffOn ℝ 1`, `ContDiffAt ℝ 1`, continuous
  piecewise-affine finite closed covers), addition, negation, subtraction, scalar multiplication,
  right linear/affine composition, binary and finite-set extrema (`min`, `max`, `Finset.inf'`,
  `Finset.sup'`), and finite coordinate products `y ↦ (fun i ↦ G i y)`.
- **Local Lipschitz continuity & Bouligand directional differentiability**: every locally
  $\mathrm{PC}^1$ map is locally Lipschitz (`IsPiecewiseC1At.exists_lipschitzOnWith`,
  `IsPiecewiseC1At.isLocallyLipschitzAt`) and right directionally differentiable at every point
  (`IsPiecewiseC1At.exists_hasRightDirDerivAt`, proved in arbitrary normed spaces via Hahn–Banach
  separation, Rolle's theorem, and connectedness of intervals).
- **Baire-category Clarke inclusion & semismoothness**: in finite dimensions, every Fréchet
  derivative of a $\mathrm{PC}^1$ map agrees with the derivative of an active $C^1$ piece
  (`IsPiecewiseC1On.fderiv_mem_of_differentiableAt`), yielding the Clarke generalized Jacobian
  inclusion (`IsPiecewiseC1On.clarkeJacobian_subset`), semismoothness with respect to
  `VariationalAnalysis.clarkeJacobian` (`IsPiecewiseC1At.isSemismoothWrtAt_clarkeJacobian`),
  and uniform first-order remainder bounds around the base point.
- **Concrete witnesses**: positive witnesses `t ↦ |t|` and `t ↦ max 0 (t ^ 2)` on `ℝ`, together
  with a non-piecewise-$C^1$ sharpness counterexample `t ↦ Real.sqrt |t|` at `0`.

## Main declarations

- `Optimization.IsPiecewiseC1On`, `Optimization.isPiecewiseC1On_def`,
  `Optimization.isPiecewiseC1On_iff`, `Optimization.IsPiecewiseC1On.isOpen`,
  `Optimization.IsPiecewiseC1On.continuousOn`, `Optimization.IsPiecewiseC1On.mono`,
  `Optimization.IsPiecewiseC1At`, `Optimization.isPiecewiseC1At_def`,
  `Optimization.isPiecewiseC1At_iff`, `Optimization.IsPiecewiseC1At.continuousAt`,
  `Optimization.isPiecewiseC1On_of_contDiffOn`, `Optimization.isPiecewiseC1At_of_contDiffAt`,
  `Optimization.isPiecewiseC1At_const`, `Optimization.isPiecewiseC1At_affine`,
  `Optimization.isPiecewiseC1At_of_piecewiseAffine`.
- `Optimization.IsPiecewiseC1At.add`, `Optimization.IsPiecewiseC1At.neg`,
  `Optimization.IsPiecewiseC1At.sub`, `Optimization.IsPiecewiseC1At.smul`,
  `Optimization.IsPiecewiseC1At.comp_affine`, `Optimization.IsPiecewiseC1At.min`,
  `Optimization.IsPiecewiseC1At.max`, `Optimization.IsPiecewiseC1At.finset_inf'`,
  `Optimization.IsPiecewiseC1At.finset_sup'`, `Optimization.IsPiecewiseC1At.pi`.
- `Optimization.IsPiecewiseC1At.exists_lipschitzOnWith`,
  `Optimization.IsPiecewiseC1At.isLocallyLipschitzAt`,
  `Optimization.IsPiecewiseC1At.exists_hasRightDirDerivAt`,
  `Optimization.IsPiecewiseC1On.fderiv_mem_of_differentiableAt`,
  `Optimization.IsPiecewiseC1On.clarkeJacobian_subset`,
  `Optimization.IsPiecewiseC1At.isSemismoothWrtAt_clarkeJacobian`,
  `Optimization.IsPiecewiseC1At.eventually_norm_sub_le_of_clarkeJacobian`.
- `Optimization.isPiecewiseC1At_abs_zero`, `Optimization.isPiecewiseC1At_max_zero_sq`,
  `Optimization.not_isPiecewiseC1At_sqrt_abs_zero`.

## References

* Matilde Gargiani, Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Semismooth Newton
  Methods for Risk-Averse Markov Decision Processes*, arXiv:2501.13612 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace Optimization

/-! ### Definitions and Elementary Properties -/

section Defs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `G : E → F` is piecewise continuously differentiable of order 1 (`PC¹`) on `U : Set E`
if `U` is open, `G` is continuous on `U`, and there exists a finite collection `S` of `C¹`
selection functions on `U` such that `G y ∈ {f y | f ∈ S}` for every `y ∈ U`. -/
def IsPiecewiseC1On (G : E → F) (U : Set E) : Prop :=
  IsOpen U ∧ ContinuousOn G U ∧
    ∃ S : Set (E → F), S.Finite ∧ (∀ f ∈ S, ContDiffOn ℝ 1 f U) ∧ ∀ y ∈ U, ∃ f ∈ S, G y = f y

/-- Definitional unfolding of `Optimization.IsPiecewiseC1On`. -/
theorem isPiecewiseC1On_def (G : E → F) (U : Set E) :
    IsPiecewiseC1On G U =
      (IsOpen U ∧ ContinuousOn G U ∧
        ∃ S : Set (E → F), S.Finite ∧ (∀ f ∈ S, ContDiffOn ℝ 1 f U) ∧
          ∀ y ∈ U, ∃ f ∈ S, G y = f y) := rfl

@[simp, grind =]
theorem isPiecewiseC1On_iff {G : E → F} {U : Set E} :
    IsPiecewiseC1On G U ↔
      IsOpen U ∧ ContinuousOn G U ∧
        ∃ S : Set (E → F), S.Finite ∧ (∀ f ∈ S, ContDiffOn ℝ 1 f U) ∧
          ∀ y ∈ U, ∃ f ∈ S, G y = f y := Iff.rfl

theorem IsPiecewiseC1On.isOpen {G : E → F} {U : Set E} (h : IsPiecewiseC1On G U) : IsOpen U :=
  h.1

theorem IsPiecewiseC1On.continuousOn {G : E → F} {U : Set E} (h : IsPiecewiseC1On G U) :
    ContinuousOn G U := h.2.1

theorem IsPiecewiseC1On.mono {G : E → F} {U V : Set E} (h : IsPiecewiseC1On G U)
    (hV : IsOpen V) (hVU : V ⊆ U) : IsPiecewiseC1On G V := by
  rcases h with ⟨_, hcont, S, hSfin, hSc1, hScov⟩
  exact ⟨hV, hcont.mono hVU, S, hSfin, fun f hf ↦ (hSc1 f hf).mono hVU,
    fun y hy ↦ hScov y (hVU hy)⟩

/-- A map `G : E → F` is locally piecewise continuously differentiable of order 1 (`PC¹`) at
`x : E` if it satisfies `IsPiecewiseC1On G U` on some open neighborhood `U` of `x`. -/
def IsPiecewiseC1At (G : E → F) (x : E) : Prop :=
  ∃ U : Set E, x ∈ U ∧ IsPiecewiseC1On G U

/-- Definitional unfolding of `Optimization.IsPiecewiseC1At`. -/
theorem isPiecewiseC1At_def (G : E → F) (x : E) :
    IsPiecewiseC1At G x = ∃ U : Set E, x ∈ U ∧ IsPiecewiseC1On G U := rfl

@[simp, grind =]
theorem isPiecewiseC1At_iff {G : E → F} {x : E} :
    IsPiecewiseC1At G x ↔ ∃ U : Set E, x ∈ U ∧ IsPiecewiseC1On G U := Iff.rfl

theorem IsPiecewiseC1On.isPiecewiseC1At {G : E → F} {U : Set E} (h : IsPiecewiseC1On G U)
    {x : E} (hx : x ∈ U) : IsPiecewiseC1At G x := ⟨U, hx, h⟩

theorem IsPiecewiseC1At.continuousAt {G : E → F} {x : E} (h : IsPiecewiseC1At G x) :
    ContinuousAt G x := by
  obtain ⟨U, hxU, hU⟩ := h
  exact hU.continuousOn.continuousAt (hU.isOpen.mem_nhds hxU)

/-- Every map of class `C¹` on an open set `U` is `PC¹` on `U`. -/
theorem isPiecewiseC1On_of_contDiffOn {G : E → F} {U : Set E} (hUo : IsOpen U)
    (hG : ContDiffOn ℝ 1 G U) : IsPiecewiseC1On G U :=
  ⟨hUo, hG.continuousOn, {G}, Set.finite_singleton G, fun _ hf ↦ hf ▸ hG,
    fun _ _ ↦ ⟨G, mem_singleton G, rfl⟩⟩

/-- Every map of class `C¹` at `x` is locally `PC¹` at `x`. -/
theorem isPiecewiseC1At_of_contDiffAt {G : E → F} {x : E} (hG : ContDiffAt ℝ 1 G x) :
    IsPiecewiseC1At G x := by
  obtain ⟨U, hU_nhds, hGc1⟩ := hG.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU_nhds
  exact (isPiecewiseC1On_of_contDiffOn hVo (hGc1.mono hVU)).isPiecewiseC1At hxV

/-- Every constant map is locally `PC¹` everywhere. -/
theorem isPiecewiseC1At_const (c : F) (x : E) : IsPiecewiseC1At (fun _ : E ↦ c) x :=
  isPiecewiseC1At_of_contDiffAt contDiffAt_const

/-- Every continuous affine map `y ↦ A y + b` is locally `PC¹` everywhere. -/
theorem isPiecewiseC1At_affine (A : E →L[ℝ] F) (b : F) (x : E) :
    IsPiecewiseC1At (fun y ↦ A y + b) x :=
  isPiecewiseC1At_of_contDiffAt ((A.contDiff.add contDiff_const).contDiffAt)

/-- Every continuous piecewise-affine map covered by finitely many pieces is locally `PC¹`
everywhere. -/
theorem isPiecewiseC1At_of_piecewiseAffine {ι : Type*} [Finite ι] {G : E → F}
    (hcont : Continuous G) {P : ι → Set E} (hP_cov : ⋃ i, P i = Set.univ)
    (A : ι → E →L[ℝ] F) (b : ι → F) (hG_eq : ∀ i, ∀ y ∈ P i, G y = A i y + b i) (x : E) :
    IsPiecewiseC1At G x := by
  refine ⟨Set.univ, mem_univ x, isOpen_univ, hcont.continuousOn,
    Set.range (fun i y ↦ A i y + b i), Set.finite_range _, ?_, fun y _ ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ((A i).contDiff.add contDiff_const).contDiffOn
  · obtain ⟨i, hy⟩ := mem_iUnion.1 (hP_cov ▸ mem_univ y)
    exact ⟨_, ⟨i, rfl⟩, hG_eq i y hy⟩

end Defs

/-! ### Closure Laws Under Algebraic Operations, Affine Composition, Extrema, and Products -/

section Closure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise addition preserves local `PC¹` regularity. -/
theorem IsPiecewiseC1At.add {G₁ G₂ : E → F} {x : E}
    (h₁ : IsPiecewiseC1At G₁ x) (h₂ : IsPiecewiseC1At G₂ x) :
    IsPiecewiseC1At (fun y ↦ G₁ y + G₂ y) x := by
  obtain ⟨U₁, hx₁, hUo₁, hc₁, S₁, hS₁fin, hS₁c1, hS₁cov⟩ := h₁
  obtain ⟨U₂, hx₂, hUo₂, hc₂, S₂, hS₂fin, hS₂c1, hS₂cov⟩ := h₂
  refine ⟨U₁ ∩ U₂, ⟨hx₁, hx₂⟩, hUo₁.inter hUo₂,
    (hc₁.mono inter_subset_left).add (hc₂.mono inter_subset_right),
    Set.image2 (· + ·) S₁ S₂, hS₁fin.image2 _ hS₂fin, ?_, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    exact ((hS₁c1 f hf).mono inter_subset_left).add ((hS₂c1 g hg).mono inter_subset_right)
  · obtain ⟨f, hf, hGf⟩ := hS₁cov y hy₁
    obtain ⟨g, hg, hGg⟩ := hS₂cov y hy₂
    exact ⟨f + g, Set.mem_image2_of_mem hf hg, by simp [hGf, hGg]⟩

/-- Scalar multiplication preserves local `PC¹` regularity. -/
theorem IsPiecewiseC1At.smul {G : E → F} {x : E} (c : ℝ) (h : IsPiecewiseC1At G x) :
    IsPiecewiseC1At (fun y ↦ c • G y) x := by
  obtain ⟨U, hx, hUo, hc, S, hSfin, hSc1, hScov⟩ := h
  refine ⟨U, hx, hUo, hc.const_smul c, (fun f y ↦ c • f y) '' S, hSfin.image _, ?_,
    fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hSc1 f hf).const_smul c
  · obtain ⟨f, hf, hGf⟩ := hScov y hy
    exact ⟨_, mem_image_of_mem _ hf, by simp [hGf]⟩

/-- Negation preserves local `PC¹` regularity. -/
theorem IsPiecewiseC1At.neg {G : E → F} {x : E} (h : IsPiecewiseC1At G x) :
    IsPiecewiseC1At (fun y ↦ -G y) x := by
  simpa [neg_one_smul] using h.smul (-1)

/-- Pointwise subtraction preserves local `PC¹` regularity. -/
theorem IsPiecewiseC1At.sub {G₁ G₂ : E → F} {x : E}
    (h₁ : IsPiecewiseC1At G₁ x) (h₂ : IsPiecewiseC1At G₂ x) :
    IsPiecewiseC1At (fun y ↦ G₁ y - G₂ y) x := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Pre- and post-composition with continuous linear and affine maps preserves local `PC¹`
regularity. -/
theorem IsPiecewiseC1At.comp_affine {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G : E → F} (B : F →L[ℝ] F') (A : E' →L[ℝ] E) (c : E) {x : E'}
    (h : IsPiecewiseC1At G (A x + c)) :
    IsPiecewiseC1At (fun y ↦ B (G (A y + c))) x := by
  obtain ⟨U, hx, hUo, hc, S, hSfin, hSc1, hScov⟩ := h
  have hAff : ContDiff ℝ 1 (fun y : E' ↦ A y + c) := A.contDiff.add contDiff_const
  let V : Set E' := (fun y ↦ A y + c) ⁻¹' U
  refine ⟨V, hx, hUo.preimage hAff.continuous,
    B.continuous.comp_continuousOn (hc.comp hAff.continuous.continuousOn fun _ hy ↦ hy),
    (fun f y ↦ B (f (A y + c))) '' S, hSfin.image _, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact B.contDiff.comp_contDiffOn ((hSc1 f hf).comp hAff.contDiffOn fun _ h ↦ h)
  · obtain ⟨f, hf, hGf⟩ := hScov (A y + c) hy
    exact ⟨_, mem_image_of_mem _ hf, by simp [hGf]⟩

/-- Pointwise binary minimum preserves local `PC¹` regularity for real-valued maps. -/
theorem IsPiecewiseC1At.min {G₁ G₂ : E → ℝ} {x : E}
    (h₁ : IsPiecewiseC1At G₁ x) (h₂ : IsPiecewiseC1At G₂ x) :
    IsPiecewiseC1At (fun y ↦ Min.min (G₁ y) (G₂ y)) x := by
  obtain ⟨U₁, hx₁, hUo₁, hc₁, S₁, hS₁fin, hS₁c1, hS₁cov⟩ := h₁
  obtain ⟨U₂, hx₂, hUo₂, hc₂, S₂, hS₂fin, hS₂c1, hS₂cov⟩ := h₂
  have hcmin : ContinuousOn (fun y ↦ Min.min (G₁ y) (G₂ y)) (U₁ ∩ U₂) := by
    have hinf : ContinuousOn (fun y ↦ G₁ y ⊓ G₂ y) (U₁ ∩ U₂) :=
      (hc₁.mono inter_subset_left).inf (hc₂.mono inter_subset_right)
    exact hinf
  refine ⟨U₁ ∩ U₂, ⟨hx₁, hx₂⟩, hUo₁.inter hUo₂, hcmin,
    S₁ ∪ S₂, hS₁fin.union hS₂fin, ?_, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · rintro f (hf | hf)
    · exact (hS₁c1 f hf).mono inter_subset_left
    · exact (hS₂c1 f hf).mono inter_subset_right
  · rcases min_choice (G₁ y) (G₂ y) with hm | hm
    · obtain ⟨f, hf, hGf⟩ := hS₁cov y hy₁
      exact ⟨f, Or.inl hf, hm.trans hGf⟩
    · obtain ⟨g, hg, hGg⟩ := hS₂cov y hy₂
      exact ⟨g, Or.inr hg, hm.trans hGg⟩

/-- Pointwise binary maximum preserves local `PC¹` regularity for real-valued maps. -/
theorem IsPiecewiseC1At.max {G₁ G₂ : E → ℝ} {x : E}
    (h₁ : IsPiecewiseC1At G₁ x) (h₂ : IsPiecewiseC1At G₂ x) :
    IsPiecewiseC1At (fun y ↦ Max.max (G₁ y) (G₂ y)) x := by
  obtain ⟨U₁, hx₁, hUo₁, hc₁, S₁, hS₁fin, hS₁c1, hS₁cov⟩ := h₁
  obtain ⟨U₂, hx₂, hUo₂, hc₂, S₂, hS₂fin, hS₂c1, hS₂cov⟩ := h₂
  have hcmax : ContinuousOn (fun y ↦ Max.max (G₁ y) (G₂ y)) (U₁ ∩ U₂) := by
    have hsup : ContinuousOn (fun y ↦ G₁ y ⊔ G₂ y) (U₁ ∩ U₂) :=
      (hc₁.mono inter_subset_left).sup (hc₂.mono inter_subset_right)
    exact hsup
  refine ⟨U₁ ∩ U₂, ⟨hx₁, hx₂⟩, hUo₁.inter hUo₂, hcmax,
    S₁ ∪ S₂, hS₁fin.union hS₂fin, ?_, fun y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · rintro f (hf | hf)
    · exact (hS₁c1 f hf).mono inter_subset_left
    · exact (hS₂c1 f hf).mono inter_subset_right
  · rcases max_choice (G₁ y) (G₂ y) with hm | hm
    · obtain ⟨f, hf, hGf⟩ := hS₁cov y hy₁
      exact ⟨f, Or.inl hf, hm.trans hGf⟩
    · obtain ⟨g, hg, hGg⟩ := hS₂cov y hy₂
      exact ⟨g, Or.inr hg, hm.trans hGg⟩

/-- Nonempty finite-set pointwise minimum preserves local `PC¹` regularity for real-valued maps. -/
theorem IsPiecewiseC1At.finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {G : ι → E → ℝ} {x : E} (h : ∀ i ∈ s, IsPiecewiseC1At (G i) x) :
    IsPiecewiseC1At (fun y ↦ s.inf' hs (fun i ↦ G i y)) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.inf'_singleton] using h i (Finset.mem_singleton_self i)
  | cons i t hne_mem ht ih =>
    have hfun : (fun y ↦ (Finset.cons i t hne_mem).inf' (Finset.cons_nonempty hne_mem)
        (fun k ↦ G k y)) = fun y ↦ Min.min (G i y) (t.inf' ht (fun k ↦ G k y)) :=
      funext fun y ↦ Finset.inf'_cons (f := fun k ↦ G k y) ht
    rw [hfun]
    exact (h i (Finset.mem_cons_self i t)).min (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk))

/-- Nonempty finite-set pointwise maximum preserves local `PC¹` regularity for real-valued maps. -/
theorem IsPiecewiseC1At.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {G : ι → E → ℝ} {x : E} (h : ∀ i ∈ s, IsPiecewiseC1At (G i) x) :
    IsPiecewiseC1At (fun y ↦ s.sup' hs (fun i ↦ G i y)) x := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa only [Finset.sup'_singleton] using h i (Finset.mem_singleton_self i)
  | cons i t hne_mem ht ih =>
    have hfun : (fun y ↦ (Finset.cons i t hne_mem).sup' (Finset.cons_nonempty hne_mem)
        (fun k ↦ G k y)) = fun y ↦ Max.max (G i y) (t.sup' ht (fun k ↦ G k y)) :=
      funext fun y ↦ Finset.sup'_cons (f := fun k ↦ G k y) ht
    rw [hfun]
    exact (h i (Finset.mem_cons_self i t)).max (ih fun k hk ↦ h k (Finset.mem_cons_of_mem hk))

/-- Finite products of locally `PC¹` functions into `ι → ℝ` are locally `PC¹`. -/
theorem IsPiecewiseC1At.pi {ι : Type*} [Fintype ι] {G : ι → E → ℝ} {x : E}
    (h : ∀ i, IsPiecewiseC1At (G i) x) :
    IsPiecewiseC1At (fun y i ↦ G i y) x := by
  classical
  choose U hxU hU using fun i ↦ h i
  choose S hSfin hSc1 hScov using fun i ↦ (hU i).2.2
  let V : Set E := ⋂ i, U i
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i ↦ (hU i).isOpen
  have hxV : x ∈ V := mem_iInter.2 hxU
  have hcont : ContinuousOn (fun y i ↦ G i y) V :=
    continuousOn_pi.2 fun i ↦ (hU i).continuousOn.mono (iInter_subset U i)
  let P : Set (ι → E → ℝ) := Set.pi Set.univ S
  have hPfin : P.Finite := Set.Finite.pi fun i ↦ hSfin i
  let pack : (ι → E → ℝ) → (E → ι → ℝ) := fun φ y i ↦ φ i y
  refine ⟨V, hxV, hVo, hcont, pack '' P, hPfin.image pack, ?_, fun y hy ↦ ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact contDiffOn_pi.2 fun i ↦ (hSc1 i (φ i) (hφ i (mem_univ i))).mono (iInter_subset U i)
  · choose φ hφ_mem hφ_eq using fun i ↦ hScov i y (mem_iInter.1 hy i)
    exact ⟨pack φ, mem_image_of_mem pack fun i _ ↦ hφ_mem i, funext fun i ↦ hφ_eq i⟩

end Closure

/-! ### Local Lipschitz Continuity and Right Directional Differentiability -/

section LipschitzAndDirDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every locally `PC¹` map is locally Lipschitz on a neighborhood of `x`. -/
theorem IsPiecewiseC1At.exists_lipschitzOnWith {G : E → F} {x : E} (h : IsPiecewiseC1At G x) :
    ∃ (K : ℝ≥0) (U : Set E), U ∈ 𝓝 x ∧ LipschitzOnWith K G U := by
  classical
  obtain ⟨U, hxU, hUo, hcont, S, hSfin, hSc1, hScov⟩ := h
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hxU)
  have hrad_f : ∀ f : S, ∃ rf > 0, ∃ Kf : ℝ≥0,
      ∀ y ∈ Metric.ball x rf, ‖fderiv ℝ f.val y‖₊ ≤ Kf := fun f ↦ by
    have hf_cont : ContinuousAt (fderiv ℝ f.val) x :=
      ((hSc1 f.val f.property).continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt
        (hUo.mem_nhds hxU)
    obtain ⟨rf, hrf, hbf⟩ := Metric.mem_nhds_iff.1
      (hf_cont.eventually (Metric.ball_mem_nhds (fderiv ℝ f.val x) one_pos))
    refine ⟨rf, hrf, ‖fderiv ℝ f.val x‖₊ + 1, fun y hy ↦ ?_⟩
    have hd : dist (fderiv ℝ f.val y) (fderiv ℝ f.val x) < 1 := hbf hy
    have hnorm : ‖fderiv ℝ f.val y‖ ≤ ‖fderiv ℝ f.val x‖ + 1 := by
      calc ‖fderiv ℝ f.val y‖
          = ‖(fderiv ℝ f.val y - fderiv ℝ f.val x) + fderiv ℝ f.val x‖ := by abel_nf
        _ ≤ ‖fderiv ℝ f.val y - fderiv ℝ f.val x‖ + ‖fderiv ℝ f.val x‖ := norm_add_le _ _
        _ ≤ 1 + ‖fderiv ℝ f.val x‖ := add_le_add (by simpa [dist_eq_norm] using hd.le) le_rfl
        _ = ‖fderiv ℝ f.val x‖ + 1 := add_comm _ _
    exact_mod_cast hnorm
  choose rf hrf_pos Kf hKf using hrad_f
  have : Fintype S := hSfin.fintype
  let Sf : Finset S := Finset.univ
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨f, hf, _⟩ := hScov x hxU
    exact ⟨⟨f, hf⟩, Finset.mem_univ _⟩
  let r : ℝ := Min.min r₀ (Sf.inf' hSf_ne rf)
  have hr_pos : 0 < r := lt_min hr₀ ((Finset.lt_inf'_iff hSf_ne).2 fun p _ ↦ hrf_pos p)
  let K : ℝ≥0 := Sf.sup Kf
  have hball_U : Metric.ball x r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hf_lip : ∀ f ∈ S, LipschitzOnWith K f (Metric.ball x r) := fun f hf ↦ by
    have hdiff : ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ f y := fun y hy ↦
      ((hSc1 f hf).differentiableOn one_ne_zero y (hball_U hy)).differentiableAt
        (hUo.mem_nhds (hball_U hy))
    have hbd : ∀ y ∈ Metric.ball x r, ‖fderiv ℝ f y‖₊ ≤ K := fun y hy ↦ by
      have hr_le : r ≤ rf ⟨f, hf⟩ :=
        (min_le_right _ _).trans (Finset.inf'_le rf (Finset.mem_univ ⟨f, hf⟩))
      exact (hKf ⟨f, hf⟩ y (Metric.ball_subset_ball hr_le hy)).trans
        (Finset.le_sup (f := Kf) (Finset.mem_univ (⟨f, hf⟩ : S)))
    exact (convex_ball x r).lipschitzOnWith_of_nnNorm_fderiv_le hdiff hbd
  refine ⟨K, Metric.ball x r, Metric.ball_mem_nhds x hr_pos, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  let seg (t : ℝ) : E := (1 - t) • y + t • z
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ Metric.ball x r := fun t ht ↦
    (convex_ball x r).segment_subset hy hz
      ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (G (seg t)) (G y) ≤ K * t * dist z y}
  have hG_seg_cont : ContinuousOn (fun t ↦ G (seg t)) (Icc 0 1) :=
    (hcont.mono hball_U).comp hseg_cont.continuousOn fun t ht ↦ hseg_mem t ht
  have hA_closed : IsClosed A :=
    isClosed_Icc.isClosed_le
      ((continuous_id.dist continuous_const).comp_continuousOn hG_seg_cont) (by fun_prop)
  have hsup_mem : sSup A ∈ A :=
    hA_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [seg]⟩
      (bddAbove_Icc.mono fun _ ht ↦ ht.1)
  have h1 : sSup A = 1 := by
    by_contra hlt1
    have ht0_lt : sSup A < 1 := lt_of_le_of_ne hsup_mem.1.2 hlt1
    set t₀ : ℝ := sSup A
    have hbad_nhds : ∃ δ > 0, ∀ t ∈ Ioo t₀ (Min.min 1 (t₀ + δ)),
        ∃ f ∈ S, G (seg t) = f (seg t) ∧ G (seg t₀) = f (seg t₀) := by
      have ht0_mem : seg t₀ ∈ Metric.ball x r := hseg_mem t₀ hsup_mem.1
      have hsub_ne : {f ∈ S | G (seg t₀) ≠ f (seg t₀)}.Finite :=
        hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1
      have hint : (⋂ f ∈ {f ∈ S | G (seg t₀) ≠ f (seg t₀)},
          {t : ℝ | G (seg t) ≠ f (seg t)}) ∈ 𝓝 t₀ :=
        (Filter.biInter_mem hsub_ne).2 fun f hf ↦ by
          obtain ⟨hfS, hfne⟩ := mem_sep_iff.1 hf
          have hdiff_cont : ContinuousAt (fun w ↦ G w - f w) (seg t₀) :=
            ((hcont.sub (hSc1 f hfS).continuousOn).continuousAt
              (hUo.mem_nhds (hball_U ht0_mem)))
          have hne0 : G (seg t₀) - f (seg t₀) ≠ 0 := sub_ne_zero.2 hfne
          have hev := (hdiff_cont.comp hseg_cont.continuousAt).eventually_ne hne0
          exact hev.mono fun t ht ↦ sub_ne_zero.1 ht
      obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.1 hint
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hmem_δ : t ∈ Metric.ball t₀ δ := Metric.mem_ball.2
        (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]
            linarith [ht.2, min_le_right 1 (t₀ + δ)])
      have ht_mem : seg t ∈ Metric.ball x r :=
        hseg_mem t ⟨hsup_mem.1.1.trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
      obtain ⟨f, hfS, hGf⟩ := hScov (seg t) (hball_U ht_mem)
      refine ⟨f, hfS, hGf, by_contra fun h0 ↦ ?_⟩
      exact (mem_iInter₂.1 (hball_δ hmem_δ) f (mem_sep_iff.2 ⟨hfS, h0⟩)) hGf
    obtain ⟨δ, hδ, hpiece⟩ := hbad_nhds
    let t₁ : ℝ := (t₀ + Min.min 1 (t₀ + δ)) / 2
    have ht₁_mem : t₁ ∈ Ioo t₀ (Min.min 1 (t₀ + δ)) := by
      have hlt : t₀ < Min.min 1 (t₀ + δ) := lt_min ht0_lt (by linarith)
      exact ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
    obtain ⟨f, hfS, hft₁, hft₀⟩ := hpiece t₁ ht₁_mem
    have ht₁_ball : seg t₁ ∈ Metric.ball x r :=
      hseg_mem t₁ ⟨hsup_mem.1.1.trans ht₁_mem.1.le, ht₁_mem.2.le.trans (min_le_left _ _)⟩
    have hstep : dist (G (seg t₁)) (G (seg t₀)) ≤ K * (t₁ - t₀) * dist z y := by
      rw [hft₁, hft₀]
      calc dist (f (seg t₁)) (f (seg t₀))
          ≤ K * dist (seg t₁) (seg t₀) :=
            (lipschitzOnWith_iff_dist_le_mul.1 (hf_lip f hfS)) _ ht₁_ball _ (hseg_mem t₀ hsup_mem.1)
        _ = K * ((t₁ - t₀) * dist z y) := by
            congr 1; rw [dist_eq_norm, dist_eq_norm]
            have hdiff : seg t₁ - seg t₀ = (t₁ - t₀) • (z - y) := by simp only [seg]; module
            rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht₁_mem.1.le)]
        _ = K * (t₁ - t₀) * dist z y := by ring
    have ht₁_in : t₁ ∈ A :=
      ⟨⟨hsup_mem.1.1.trans ht₁_mem.1.le, ht₁_mem.2.le.trans (min_le_left _ _)⟩, by
        calc dist (G (seg t₁)) (G y)
            ≤ dist (G (seg t₁)) (G (seg t₀)) + dist (G (seg t₀)) (G y) := dist_triangle _ _ _
          _ ≤ K * (t₁ - t₀) * dist z y + K * t₀ * dist z y := add_le_add hstep hsup_mem.2
          _ = K * t₁ * dist z y := by ring⟩
    exact ht₁_mem.1.not_ge (le_csSup (bddAbove_Icc.mono fun _ ht ↦ ht.1) ht₁_in)
  have hmem1 := (h1 ▸ hsup_mem).2
  simpa [seg, dist_comm, K] using hmem1

/-- A real-valued locally `PC¹` map is locally Lipschitz at `x`. -/
theorem IsPiecewiseC1At.isLocallyLipschitzAt {G : E → ℝ} {x : E} (h : IsPiecewiseC1At G x) :
    VariationalAnalysis.IsLocallyLipschitzAt G x :=
  let ⟨K, U, hU, hlip⟩ := h.exists_lipschitzOnWith
  ⟨(K : ℝ), VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2
    ⟨U, hU, hlip⟩⟩

/-- Every locally `PC¹` map on a real normed space is right directionally differentiable at `x`.
-/
theorem IsPiecewiseC1At.exists_hasRightDirDerivAt {G : E → F} {x : E} (h : IsPiecewiseC1At G x) :
    ∃ D : E → F, HasRightDirDerivAt G D x := by
  classical
  obtain ⟨U, hxU, hUo, hcont, S, hSfin, hSc1, hScov⟩ := h
  have hray : ∀ v : E, ∃ w : F,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (G (x + t • v) - G x)) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    intro v
    let line (t : ℝ) : E := x + t • v
    have hline_cont : Continuous line :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hline0 : line 0 = x := by simp [line]
    have hline_at0 : ContinuousAt line 0 := hline_cont.continuousAt
    have hline_mem : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        line t ∈ U ∧ ∀ f ∈ {f ∈ S | G x ≠ f x}, G (line t) ≠ f (line t) := by
      have hU0 : {t : ℝ | line t ∈ U} ∈ 𝓝 (0 : ℝ) :=
        hline_at0.preimage_mem_nhds (by simpa [hline0] using hUo.mem_nhds hxU)
      have hinact : (⋂ f ∈ {f ∈ S | G x ≠ f x}, {t : ℝ | G (line t) ≠ f (line t)}) ∈ 𝓝 (0 : ℝ) :=
        (Filter.biInter_mem (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1)).2 fun f hf ↦ by
          obtain ⟨hfS, hfne⟩ := mem_sep_iff.1 hf
          have hdiff_cont : ContinuousAt (fun w ↦ G w - f w) x :=
            (hcont.sub (hSc1 f hfS).continuousOn).continuousAt (hUo.mem_nhds hxU)
          have hcomp : ContinuousAt (fun t ↦ G (line t) - f (line t)) (0 : ℝ) := by
            simpa [Function.comp_def] using
              (hline0 ▸ hdiff_cont : ContinuousAt (fun w ↦ G w - f w) (line 0)).comp hline_at0
          exact (hcomp.eventually_ne (by simpa [hline0] using sub_ne_zero.2 hfne)).mono
            fun t ht ↦ sub_ne_zero.1 ht
      exact Filter.mem_of_superset (Filter.inter_mem hU0 hinact) fun t ⟨ht1, ht2⟩ ↦
        ⟨ht1, fun f hf ↦ mem_iInter₂.1 ht2 f hf⟩
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 hline_mem
    let S₀ : Set (E → F) := {f ∈ S | G x = f x}
    have hS₀_fin : S₀.Finite := hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1
    have hS₀_ne : S₀.Nonempty := by
      obtain ⟨f, hf, hGf⟩ := hScov x hxU
      exact ⟨f, hf, hGf⟩
    let Df (f : E → F) : F := fderiv ℝ f x v
    have hpair_sep : ∀ f ∈ S₀, ∀ g ∈ S₀, Df f ≠ Df g →
        ∃ δfg > 0, δfg ≤ δ₁ ∧ ∀ t ∈ Ioo (0 : ℝ) δfg, f (line t) ≠ g (line t) := by
      intro f hf g hg hne
      obtain ⟨hfS, hfx⟩ := mem_sep_iff.1 hf
      obtain ⟨hgS, hgx⟩ := mem_sep_iff.1 hg
      obtain ⟨Λ, _, hΛval⟩ :=
        exists_dual_vector ℝ (Df f - Df g) (norm_ne_zero_iff.2 (sub_ne_zero.2 hne))
      have hΛpos : 0 < Λ (Df f - Df g) := by
        rw [hΛval]; exact norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hf_cont : ContinuousAt (fderiv ℝ f) x :=
        ((hSc1 f hfS).continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt (hUo.mem_nhds hxU)
      have hg_cont : ContinuousAt (fderiv ℝ g) x :=
        ((hSc1 g hgS).continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt (hUo.mem_nhds hxU)
      let derivFun (t : ℝ) : ℝ := Λ ((fderiv ℝ f (line t) - fderiv ℝ g (line t)) v)
      have hderiv_cont : ContinuousAt derivFun (0 : ℝ) := by
        have hfc : ContinuousAt (fun t ↦ fderiv ℝ f (line t)) 0 := by
          simpa [Function.comp_def] using
            (hline0 ▸ hf_cont : ContinuousAt (fderiv ℝ f) (line 0)).comp hline_at0
        have hgc : ContinuousAt (fun t ↦ fderiv ℝ g (line t)) 0 := by
          simpa [Function.comp_def] using
            (hline0 ▸ hg_cont : ContinuousAt (fderiv ℝ g) (line 0)).comp hline_at0
        have hsub : ContinuousAt (fun t ↦ (fderiv ℝ f (line t) - fderiv ℝ g (line t)) v) 0 :=
          (ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.comp (hfc.sub hgc)
        exact Λ.continuous.continuousAt.comp hsub
      have hderiv0 : 0 < derivFun 0 := by
        simpa [derivFun, hline0, Df] using hΛpos
      obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1
        (hderiv_cont.eventually (Ioi_mem_nhds hderiv0))
      refine ⟨Min.min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, fun t ht heq ↦ ?_⟩
      let ψ (s : ℝ) : ℝ := Λ (f (line s) - g (line s))
      have hψ_cont : ContinuousOn ψ (Icc 0 t) := by
        have hIcc : ∀ s ∈ Icc (0 : ℝ) t, line s ∈ U := fun s hs ↦ by
          have hs_mem : s ∈ Metric.ball (0 : ℝ) δ₁ := Metric.mem_ball.2
            (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                exact hs.2.trans_lt (ht.2.trans_le (min_le_left _ _)))
          exact (hball₁ hs_mem).1
        exact Λ.continuous.comp_continuousOn
          (((hSc1 f hfS).continuousOn.comp hline_cont.continuousOn hIcc).sub
            ((hSc1 g hgS).continuousOn.comp hline_cont.continuousOn hIcc))
      have hψ0 : ψ 0 = ψ t := by
        simp [ψ, hline0, ← hfx, ← hgx, heq]
      have hψ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt ψ (derivFun s) s := fun s hs ↦ by
        have hs_mem : line s ∈ U := (hball₁ (Metric.mem_ball.2 (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hs.2.trans (ht.2.trans_le (min_le_left _ _))))).1
        have hline_d : HasDerivAt line v s := by
          simpa [line] using ((hasDerivAt_id s).smul_const v).const_add x
        have hfd : HasFDerivAt f (fderiv ℝ f (line s)) (line s) :=
          ((hSc1 f hfS).differentiableOn one_ne_zero (line s) hs_mem).differentiableAt
            (hUo.mem_nhds hs_mem) |>.hasFDerivAt
        have hgd : HasFDerivAt g (fderiv ℝ g (line s)) (line s) :=
          ((hSc1 g hgS).differentiableOn one_ne_zero (line s) hs_mem).differentiableAt
            (hUo.mem_nhds hs_mem) |>.hasFDerivAt
        have hsub : HasDerivAt (fun r ↦ f (line r) - g (line r))
            ((fderiv ℝ f (line s) - fderiv ℝ g (line s)) v) s :=
          (hfd.comp_hasDerivAt s hline_d).sub (hgd.comp_hasDerivAt s hline_d)
        exact Λ.hasFDerivAt.comp_hasDerivAt s hsub
      obtain ⟨s, hs_mem, hs_zero⟩ := exists_hasDerivAt_eq_zero ht.1 hψ_cont hψ0 hψ_deriv
      have hs_ball₂ : s ∈ Metric.ball (0 : ℝ) δ₂ := Metric.mem_ball.2
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_mem.1]
            exact hs_mem.2.trans (ht.2.trans_le (min_le_right _ _)))
      exact (hball₂ hs_ball₂).ne' hs_zero
    have : Fintype S₀ := hS₀_fin.fintype
    let pairs : Finset (S₀ × S₀) := Finset.univ
    have hpair_fun : ∀ p : S₀ × S₀, ∃ δp > 0, δp ≤ δ₁ ∧
        (Df p.1.val ≠ Df p.2.val →
          ∀ t ∈ Ioo (0 : ℝ) δp, p.1.val (line t) ≠ p.2.val (line t)) := by
      intro p
      by_cases hne : Df p.1.val ≠ Df p.2.val
      · obtain ⟨δp, hδp, hle, hsep⟩ := hpair_sep p.1.val p.1.property p.2.val p.2.property hne
        exact ⟨δp, hδp, hle, fun _ ↦ hsep⟩
      · exact ⟨δ₁, hδ₁, le_rfl, fun h ↦ absurd h hne⟩
    choose δp hδp_pos hδp_le hδp_sep using hpair_fun
    obtain ⟨f₀_el, hf₀_mem⟩ := hS₀_ne
    have hpairs_ne : pairs.Nonempty := ⟨(⟨f₀_el, hf₀_mem⟩, ⟨f₀_el, hf₀_mem⟩), Finset.mem_univ _⟩
    let δ : ℝ := Min.min δ₁ (pairs.inf' hpairs_ne δp)
    have hδ_pos : 0 < δ := lt_min hδ₁ ((Finset.lt_inf'_iff hpairs_ne).2 fun p _ ↦ hδp_pos p)
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have ht_in_U : ∀ t ∈ Ioo (0 : ℝ) δ, line t ∈ U := fun t ht ↦
      (hball₁ (Metric.mem_ball.2 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
        exact ht.2.trans_le hδ_le))).1
    have ht_active : ∀ t ∈ Ioo (0 : ℝ) δ, ∃ f ∈ S₀, G (line t) = f (line t) := fun t ht ↦ by
      have hball_t : t ∈ Metric.ball (0 : ℝ) δ₁ := Metric.mem_ball.2
        (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le hδ_le)
      obtain ⟨f, hfS, hGf⟩ := hScov (line t) (hball₁ hball_t).1
      refine ⟨f, mem_sep_iff.2 ⟨hfS, by_contra fun h0 ↦ ?_⟩, hGf⟩
      exact ((hball₁ hball_t).2 f (mem_sep_iff.2 ⟨hfS, h0⟩)) hGf
    have ht_sep : ∀ t ∈ Ioo (0 : ℝ) δ, ∀ f ∈ S₀, ∀ g ∈ S₀,
        Df f ≠ Df g → f (line t) ≠ g (line t) := fun t ht f hf g hg hne ↦ by
      have ht_p : t < δp (⟨f, hf⟩, ⟨g, hg⟩) :=
        ht.2.trans_le ((min_le_right _ _).trans (Finset.inf'_le δp (Finset.mem_univ _)))
      exact hδp_sep (⟨f, hf⟩, ⟨g, hg⟩) hne t ⟨ht.1, ht_p⟩
    obtain ⟨f_mid, hf_mid_mem, hG_mid⟩ := ht_active (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
    let w₀ : F := Df f_mid
    let U₁ : Set ℝ := Ioo 0 δ ∩ ⋂ g ∈ {g ∈ S₀ | Df g ≠ w₀}, {t : ℝ | G (line t) ≠ g (line t)}
    let U₂ : Set ℝ := Ioo 0 δ ∩ ⋂ f ∈ {f ∈ S₀ | Df f = w₀}, {t : ℝ | G (line t) ≠ f (line t)}
    have hU_open_elem : ∀ f ∈ S₀, IsOpen (Ioo 0 δ ∩ {t : ℝ | G (line t) ≠ f (line t)}) :=
      fun f hf ↦ by
        obtain ⟨hfS, _⟩ := mem_sep_iff.1 hf
        have hcont_sub : ContinuousOn (fun t ↦ G (line t) - f (line t)) (Ioo 0 δ) :=
          ((hcont.sub (hSc1 f hfS).continuousOn).comp hline_cont.continuousOn ht_in_U)
        have hpre := hcont_sub.isOpen_inter_preimage isOpen_Ioo (isOpen_ne (x := (0 : F)))
        simpa only [Set.inter_def, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
          sub_ne_zero] using hpre
    have hU₁_open : IsOpen U₁ := by
      have hfin1 : {g ∈ S₀ | Df g ≠ w₀}.Finite :=
        hS₀_fin.subset fun _ hg ↦ (mem_sep_iff.1 hg).1
      have hU₁_eq : U₁ = Ioo 0 δ ∩ ⋂ g ∈ {g ∈ S₀ | Df g ≠ w₀},
          (Ioo 0 δ ∩ {t : ℝ | G (line t) ≠ g (line t)}) := by
        ext t
        simp only [U₁, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨ht, hg⟩ ↦ ⟨ht, fun g hgd ↦ ⟨ht, hg g hgd⟩⟩,
          fun ⟨ht, hg⟩ ↦ ⟨ht, fun g hgd ↦ (hg g hgd).2⟩⟩
      rw [hU₁_eq]
      exact isOpen_Ioo.inter (hfin1.isOpen_biInter fun g hg ↦
        hU_open_elem g (mem_sep_iff.1 hg).1)
    have hU₂_open : IsOpen U₂ := by
      have hfin2 : {f ∈ S₀ | Df f = w₀}.Finite :=
        hS₀_fin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1
      have hU₂_eq : U₂ = Ioo 0 δ ∩ ⋂ f ∈ {f ∈ S₀ | Df f = w₀},
          (Ioo 0 δ ∩ {t : ℝ | G (line t) ≠ f (line t)}) := by
        ext t
        simp only [U₂, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun ⟨ht, hf⟩ ↦ ⟨ht, fun f hfd ↦ ⟨ht, hf f hfd⟩⟩,
          fun ⟨ht, hf⟩ ↦ ⟨ht, fun f hfd ↦ (hf f hfd).2⟩⟩
      rw [hU₂_eq]
      exact isOpen_Ioo.inter (hfin2.isOpen_biInter fun f hf ↦
        hU_open_elem f (mem_sep_iff.1 hf).1)
    have hdisj : Disjoint U₁ U₂ := Set.disjoint_left.2 fun t ht₁ ht₂ ↦ by
      obtain ⟨f, hf, hGf⟩ := ht_active t ht₁.1
      by_cases heq : Df f = w₀
      · exact (mem_iInter₂.1 ht₂.2 f (mem_sep_iff.2 ⟨hf, heq⟩)) hGf
      · exact (mem_iInter₂.1 ht₁.2 f (mem_sep_iff.2 ⟨hf, heq⟩)) hGf
    have hcov : Ioo 0 δ ⊆ U₁ ∪ U₂ := fun t ht ↦ by
      by_contra hnot
      simp only [mem_union, U₁, U₂, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, ht, true_and,
        not_or, not_forall, not_not] at hnot
      obtain ⟨⟨g, hg, hGg⟩, ⟨f, hf, hGf⟩⟩ := hnot
      obtain ⟨hg₀, hgne⟩ := hg
      obtain ⟨hf₀, hfeq⟩ := hf
      exact ht_sep t ht f hf₀ g hg₀ (hfeq.symm ▸ hgne.symm) (hGf.symm.trans hGg)
    have hne₁ : (Ioo 0 δ ∩ U₁).Nonempty := by
      refine ⟨δ / 2, ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩,
        ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩, mem_iInter₂.2 fun g hg hGg ↦ ?_⟩
      obtain ⟨hg₀, hgne⟩ := hg
      exact ht_sep (δ / 2) ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
        f_mid hf_mid_mem g hg₀ (Ne.symm hgne) (hG_mid.symm.trans hGg)
    have hsub : Ioo 0 δ ⊆ U₁ :=
      isPreconnected_Ioo.subset_left_of_subset_union hU₁_open hU₂_open hdisj hcov hne₁
    refine ⟨w₀, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
    have hfin_w : {f ∈ S₀ | Df f = w₀}.Finite :=
      hS₀_fin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1
    have hslope_all : (⋂ f ∈ {f ∈ S₀ | Df f = w₀},
        {t : ℝ | ‖t⁻¹ • (f (line t) - f x) - w₀‖ < ε}) ∈ 𝓝[>] (0 : ℝ) :=
      (Filter.biInter_mem hfin_w).2 fun f hf ↦ by
        obtain ⟨hf₀, hfeq⟩ := mem_sep_iff.1 hf
        obtain ⟨hfS, _⟩ := mem_sep_iff.1 hf₀
        have hfd : HasFDerivAt f (fderiv ℝ f x) x :=
          ((hSc1 f hfS).differentiableOn one_ne_zero x hxU).differentiableAt
            (hUo.mem_nhds hxU) |>.hasFDerivAt
        have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
          change Df f = w₀ at hfeq
          rw [← hfeq]
          exact hfd.hasRightDirDerivAt v
        exact (htend.eventually (Metric.ball_mem_nhds w₀ hε)).mono fun t ht ↦ by
          simpa [line, Metric.mem_ball, dist_eq_norm] using ht
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hslope_all] with t ht hslopes
    have hnt₂ : t ∉ U₂ := fun hmem ↦ hdisj.notMem_of_mem_left (hsub ht) hmem
    simp only [U₂, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq, ht, true_and,
      not_forall, not_not] at hnt₂
    obtain ⟨f, hf, hGf⟩ := hnt₂
    obtain ⟨hf₀, hfeq⟩ := hf
    obtain ⟨_, hfx⟩ := mem_sep_iff.1 hf₀
    rw [hGf, hfx]
    simpa [dist_eq_norm] using mem_iInter₂.1 hslopes f ⟨hf₀, hfeq⟩
  choose D hD using hray
  exact ⟨D, hD⟩

end LipschitzAndDirDeriv

/-! ### Finite-Dimensional Baire-Category Clarke Inclusion and Semismoothness -/

section ClarkeAndSemismooth

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In finite dimensions, at every Fréchet differentiability point `z ∈ U` of a `PC¹` map `G` with
selection set `S`, `fderiv ℝ G z = fderiv ℝ f z` for some active selection `f ∈ S` (`G z = f z`). -/
theorem IsPiecewiseC1On.fderiv_mem_of_differentiableAt {G : E → F} {U : Set E}
    (hUo : IsOpen U) (hcont : ContinuousOn G U) {S : Set (E → F)} (hSfin : S.Finite)
    (hSc1 : ∀ f ∈ S, ContDiffOn ℝ 1 f U) (hScov : ∀ y ∈ U, ∃ f ∈ S, G y = f y)
    {z : E} (hzU : z ∈ U) (hz : DifferentiableAt ℝ G z) :
    ∃ f ∈ S, G z = f z ∧ fderiv ℝ G z = fderiv ℝ f z := by
  classical
  by_contra hno; push Not at hno
  let L := fderiv ℝ G z
  let K_sub (f : E → F) : Set E := {v | fderiv ℝ f z v = L v}
  have hK_closed (f : E → F) : IsClosed (K_sub f) :=
    isClosed_eq (fderiv ℝ f z).continuous L.continuous
  have hK_nwd (f : E → F) (hfS : f ∈ S) (hfz : G z = f z) : IsNowhereDense (K_sub f) := by
    change interior (closure (K_sub f)) = ∅
    rw [(hK_closed f).closure_eq, eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hv)
    have hAe : fderiv ℝ f z = L := by
      ext w; rcases eq_or_ne w 0 with rfl | hw
      · simp
      · have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
        have hmem : v + (r / (2 * ‖w‖)) • w ∈ Metric.ball v r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
            (div_nonneg hr.le (by positivity))]
          calc r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [hw0]
            _ < r := half_lt_self hr
        have h1 := interior_subset (hball hmem); have h0 := interior_subset hv
        simp only [K_sub, Set.mem_ofPred_eq, map_add, map_smul] at h1 h0
        rw [h0] at h1
        exact smul_right_injective F (div_pos hr (by positivity)).ne' (add_left_cancel h1)
    exact hno f hfS hfz hAe.symm
  have hmeagre : (⋃ f ∈ {f ∈ S | G z = f z}, K_sub f) ≠ Set.univ := by
    have hbaire : interior (⋃ f ∈ {f ∈ S | G z = f z}, K_sub f) = ∅ :=
      interior_biUnion_of_isClosed (fun f _ ↦ hK_closed f)
        (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1).countable (fun f hf ↦ by
          obtain ⟨hfS, hfz⟩ := mem_sep_iff.1 hf
          exact hK_nwd f hfS hfz)
    intro hu; have : (interior (Set.univ : Set E)).Nonempty := ⟨0, by simp⟩
    rw [← hu, hbaire] at this; exact not_nonempty_empty this
  obtain ⟨v, hv⟩ := (ne_univ_iff_exists_notMem _).1 hmeagre
  simp only [mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, K_sub] at hv
  have hint : ({y : E | y ∈ U} ∩ ⋂ f ∈ {f ∈ S | G z ≠ f z}, {y : E | G y ≠ f y}) ∈ 𝓝 z :=
    Filter.inter_mem (hUo.mem_nhds hzU) ((Filter.biInter_mem
      (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1)).2 fun f hf ↦ by
        obtain ⟨hfS, hfne⟩ := mem_sep_iff.1 hf
        exact ((hcont.sub (hSc1 f hfS).continuousOn).continuousAt
          (hUo.mem_nhds hzU)).eventually_ne (sub_ne_zero.2 hfne) |>.mono
            fun _ hy ↦ sub_ne_zero.1 hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hint
  have hv0 : v ≠ 0 := by
    intro hv0; obtain ⟨f, hfS, hfz⟩ := hScov z hzU; exact hv f ⟨hfS, hfz⟩ (by simp [hv0])
  let t (n : ℕ) : ℝ := (δ / (2 * ‖v‖)) / (n + 1)
  have ht_pos (n : ℕ) : 0 < t n := div_pos (div_pos hδ (by positivity)) (by positivity)
  have hmem (n : ℕ) : z + t n • v ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (ht_pos n).le]
    have hle : t n * ‖v‖ ≤ δ / 2 := by
      have hmul : (δ / (2 * ‖v‖)) * ‖v‖ = δ / 2 := by field_simp [norm_ne_zero_iff.2 hv0]
      calc t n * ‖v‖ = (δ / (2 * ‖v‖)) * ‖v‖ / (n + 1) := by simp only [t]; ring
        _ = (δ / 2) / (n + 1) := by rw [hmul]
        _ ≤ δ / 2 := div_le_self (half_pos hδ).le (by linarith)
    linarith
  have hz_mem_S (n : ℕ) : ∃ f : S, G (z + t n • v) = f.val (z + t n • v) := by
    obtain ⟨f, hfS, heq⟩ := hScov (z + t n • v) (hball (hmem n)).1
    exact ⟨⟨f, hfS⟩, heq⟩
  choose idx hidx using hz_mem_S
  have : Finite S := hSfin.to_subtype
  obtain ⟨f_el, hf_inf⟩ := Finite.exists_infinite_fiber idx
  obtain ⟨φ, hφ, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun n ↦ idx n = f_el) fun N ↦ by
    obtain ⟨n, hn1, hn2⟩ := (Set.infinite_coe_iff.1 hf_inf).exists_gt N
    exact ⟨n, hn2, hn1⟩
  have hfz : G z = f_el.val z := by
    by_contra hz0
    have hnot : z + t (φ 0) • v ∈ ⋂ f ∈ {f ∈ S | G z ≠ f z}, {y : E | G y ≠ f y} :=
      (hball (hmem (φ 0))).2
    have hne : G (z + t (φ 0) • v) ≠ f_el.val (z + t (φ 0) • v) :=
      mem_iInter₂.1 hnot f_el.val (mem_sep_iff.2 ⟨f_el.property, hz0⟩)
    exact hne ((hidx (φ 0)).trans (congrArg (fun p : S ↦ p.val (z + t (φ 0) • v)) (hφ_eq 0)))
  have ht_gt : Tendsto (fun k ↦ t (φ k)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ht_pos (φ k)⟩
    have h0 : Tendsto (fun n : ℕ ↦ (δ / (2 * ‖v‖)) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (tendsto_const_nhds (x := δ / (2 * ‖v‖))).mul ht1
    exact (h0.comp hφ.tendsto_atTop).congr fun k ↦ by simp [t, div_eq_mul_inv]
  have hL : Tendsto (fun k ↦ (t (φ k))⁻¹ • (G (z + t (φ k) • v) - G z)) atTop (𝓝 (L v)) :=
    (hz.hasFDerivAt.hasRightDirDerivAt v).comp ht_gt
  have hG_eq : (fun k ↦ (t (φ k))⁻¹ • (G (z + t (φ k) • v) - G z)) =
      fun k ↦ (t (φ k))⁻¹ • (f_el.val (z + t (φ k) • v) - f_el.val z) := by
    ext k
    rw [← hfz]
    congr 2
    exact (hidx (φ k)).trans (congrArg (fun p : S ↦ p.val (z + t (φ k) • v)) (hφ_eq k))
  have hf_diff : DifferentiableAt ℝ f_el.val z :=
    ((hSc1 f_el.val f_el.property).differentiableOn one_ne_zero z hzU).differentiableAt
      (hUo.mem_nhds hzU)
  have hf_lim : Tendsto (fun k ↦ (t (φ k))⁻¹ • (f_el.val (z + t (φ k) • v) - f_el.val z))
      atTop (𝓝 (fderiv ℝ f_el.val z v)) :=
    (hf_diff.hasFDerivAt.hasRightDirDerivAt v).comp ht_gt
  rw [hG_eq] at hL
  exact hv f_el.val ⟨f_el.property, hfz⟩ (tendsto_nhds_unique hf_lim hL)

/-- On an open set `U` where `G : E → F` is `PC¹` with selection set `S`, the Clarke generalized
Jacobian `clarkeJacobian G y` at every `y ∈ U` lies in the convex hull of active piece derivatives
`{fderiv ℝ f y | f ∈ S ∧ G y = f y}`. -/
theorem IsPiecewiseC1On.clarkeJacobian_subset {G : E → F} {U : Set E}
    (hUo : IsOpen U) (hcont : ContinuousOn G U) {S : Set (E → F)} (hSfin : S.Finite)
    (hSc1 : ∀ f ∈ S, ContDiffOn ℝ 1 f U) (hScov : ∀ y ∈ U, ∃ f ∈ S, G y = f y)
    {y : E} (hyU : y ∈ U) :
    VariationalAnalysis.clarkeJacobian G y ⊆
      convexHull ℝ {T : E →L[ℝ] F | ∃ f ∈ S, G y = f y ∧ fderiv ℝ f y = T} := by
  classical
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro M ⟨u, huy, hud, huf⟩
  have hint : ({z : E | z ∈ U} ∩ ⋂ f ∈ {f ∈ S | G y ≠ f y}, {z : E | G z ≠ f z}) ∈ 𝓝 y :=
    Filter.inter_mem (hUo.mem_nhds hyU) ((Filter.biInter_mem
      (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1)).2 fun f hf ↦ by
        obtain ⟨hfS, hfne⟩ := mem_sep_iff.1 hf
        exact ((hcont.sub (hSc1 f hfS).continuousOn).continuousAt
          (hUo.mem_nhds hyU)).eventually_ne (sub_ne_zero.2 hfne) |>.mono
            fun _ hz ↦ sub_ne_zero.1 hz)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (huy.eventually hint)
  have hex (k : ℕ) : ∃ f : S, G (u (k + N)) = f.val (u (k + N)) ∧
      fderiv ℝ G (u (k + N)) = fderiv ℝ f.val (u (k + N)) := by
    obtain ⟨f, hfS, hGf, heq⟩ := IsPiecewiseC1On.fderiv_mem_of_differentiableAt hUo hcont hSfin hSc1
      hScov (hN (k + N) (Nat.le_add_left N k)).1 (hud (k + N))
    exact ⟨⟨f, hfS⟩, hGf, heq⟩
  choose idx hidx_eq hidx_deriv using hex
  have : Finite S := hSfin.to_subtype
  obtain ⟨f_el, hf_inf⟩ := Finite.exists_infinite_fiber idx
  obtain ⟨φ, hφ, hφ_eq⟩ := Nat.exists_strictMono_subsequence (P := fun k ↦ idx k = f_el) fun K ↦ by
    obtain ⟨k, hk1, hk2⟩ := (Set.infinite_coe_iff.1 hf_inf).exists_gt K
    exact ⟨k, hk2, hk1⟩
  have hyf : G y = f_el.val y := by
    by_contra hy0
    have hnot : u (φ 0 + N) ∈ ⋂ f ∈ {f ∈ S | G y ≠ f y}, {z : E | G z ≠ f z} :=
      (hN (φ 0 + N) (Nat.le_add_left N (φ 0))).2
    have hne : G (u (φ 0 + N)) ≠ f_el.val (u (φ 0 + N)) :=
      mem_iInter₂.1 hnot f_el.val (mem_sep_iff.2 ⟨f_el.property, hy0⟩)
    exact hne ((hidx_eq (φ 0)).trans (congrArg (fun p : S ↦ p.val (u (φ 0 + N))) (hφ_eq 0)))
  have hu_sub : Tendsto (fun k ↦ u (φ k + N)) atTop (𝓝 y) :=
    huy.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hf_cont : ContinuousAt (fderiv ℝ f_el.val) y :=
    ((hSc1 f_el.val f_el.property).continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt
      (hUo.mem_nhds hyU)
  have hf_lim : Tendsto (fun k ↦ fderiv ℝ G (u (φ k + N))) atTop (𝓝 (fderiv ℝ f_el.val y)) := by
    have heq : (fun k ↦ fderiv ℝ G (u (φ k + N))) = fun k ↦ fderiv ℝ f_el.val (u (φ k + N)) :=
      funext fun k ↦
        (hidx_deriv (φ k)).trans (congrArg (fun p : S ↦ fderiv ℝ p.val (u (φ k + N))) (hφ_eq k))
    rw [heq]
    exact hf_cont.tendsto.comp hu_sub
  have hMeq : M = fderiv ℝ f_el.val y :=
    tendsto_nhds_unique (huf.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)) hf_lim
  exact subset_convexHull ℝ _ ⟨f_el.val, f_el.property, hyf, hMeq.symm⟩

/-- Every locally `PC¹` map `G : E → F` on finite-dimensional real normed spaces is semismooth
at `x` with respect to `VariationalAnalysis.clarkeJacobian G`. -/
theorem IsPiecewiseC1At.isSemismoothWrtAt_clarkeJacobian [FiniteDimensional ℝ F]
    {G : E → F} {x : E} (h : IsPiecewiseC1At G x) :
    IsSemismoothWrtAt G (VariationalAnalysis.clarkeJacobian G) x := by
  classical
  obtain ⟨K, U_lip, hU_lip, hlip⟩ := h.exists_lipschitzOnWith
  have hUSC : IsCompactUSCAt (VariationalAnalysis.clarkeJacobian G) x :=
    isCompactUSCAt_clarkeJacobian hU_lip hlip
  have hdir : ∃ D, HasRightDirDerivAt G D x := h.exists_hasRightDirDerivAt
  refine ⟨⟨K, U_lip, hU_lip, hlip⟩, hUSC, hdir, fun ε hε ↦ ?_⟩
  obtain ⟨U, hxU, hUo, hcont, S, hSfin, hSc1, hScov⟩ := h
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (hUo.mem_nhds hxU)
  have hinact : (⋂ f ∈ {f ∈ S | G x ≠ f x}, {y : E | G y ≠ f y}) ∈ 𝓝 x :=
    (Filter.biInter_mem (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1)).2 fun f hf ↦ by
      obtain ⟨hfS, hfne⟩ := mem_sep_iff.1 hf
      exact ((hcont.sub (hSc1 f hfS).continuousOn).continuousAt
        (hUo.mem_nhds hxU)).eventually_ne (sub_ne_zero.2 hfne) |>.mono
          fun _ hy ↦ sub_ne_zero.1 hy
  have hosc : (⋂ f ∈ {f ∈ S | G x = f x},
      {y : E | ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ε / 2}) ∈ 𝓝 x :=
    (Filter.biInter_mem (hSfin.subset fun _ hf ↦ (mem_sep_iff.1 hf).1)).2 fun f hf ↦ by
      obtain ⟨hfS, _⟩ := mem_sep_iff.1 hf
      have hf_cont : ContinuousAt (fderiv ℝ f) x :=
        ((hSc1 f hfS).continuousOn_fderiv_of_isOpen hUo le_rfl).continuousAt (hUo.mem_nhds hxU)
      exact (hf_cont.eventually (Metric.closedBall_mem_nhds (fderiv ℝ f x)
        (half_pos hε))).mono fun y hy ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hinact hosc)
  let r : ℝ := Min.min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hshift : Tendsto (fun h : E ↦ x + h) (𝓝 (0 : E)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 (0 : E)))
  filter_upwards [hshift.eventually (Metric.ball_mem_nhds x hr)] with h hh M hM
  have hxh_r₀ : x + h ∈ Metric.ball x r₀ := Metric.ball_subset_ball (min_le_left _ _) hh
  have hxh_r₁ : x + h ∈ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_right _ _) hh
  have hxh_U : x + h ∈ U := hball₀ hxh_r₀
  have hsub_clarke := IsPiecewiseC1On.clarkeJacobian_subset hUo hcont hSfin hSc1 hScov hxh_U
  have hconvex_set : Convex ℝ {T : E →L[ℝ] F | ‖G (x + h) - G x - T h‖ ≤ ε * ‖h‖} := by
    intro T₁ hT₁ T₂ hT₂ a b ha hb hab
    change ‖G (x + h) - G x - (a • T₁ + b • T₂) h‖ ≤ ε * ‖h‖
    have hsplit : G (x + h) - G x - (a • T₁ + b • T₂) h =
        a • (G (x + h) - G x - T₁ h) + b • (G (x + h) - G x - T₂ h) := by
      have happ : (a • T₁ + b • T₂) h = a • T₁ h + b • T₂ h := rfl
      rw [happ]
      calc G (x + h) - G x - (a • T₁ h + b • T₂ h)
          = (a + b) • (G (x + h) - G x) - (a • T₁ h + b • T₂ h) := by rw [hab, one_smul]
        _ = a • (G (x + h) - G x - T₁ h) + b • (G (x + h) - G x - T₂ h) := by
            rw [add_smul, smul_sub, smul_sub]; module
    rw [hsplit]
    calc ‖a • (G (x + h) - G x - T₁ h) + b • (G (x + h) - G x - T₂ h)‖
        ≤ ‖a • (G (x + h) - G x - T₁ h)‖ + ‖b • (G (x + h) - G x - T₂ h)‖ := norm_add_le _ _
      _ = a * ‖G (x + h) - G x - T₁ h‖ + b * ‖G (x + h) - G x - T₂ h‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (ε * ‖h‖) + b * (ε * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hT₁ ha) (mul_le_mul_of_nonneg_left hT₂ hb)
      _ = (a + b) * (ε * ‖h‖) := by ring
      _ = ε * ‖h‖ := by rw [hab, one_mul]
  refine convexHull_min ?_ hconvex_set (hsub_clarke hM)
  rintro T ⟨f, hfS, hGxh, rfl⟩
  have hfx : G x = f x := by_contra fun hne ↦
    (mem_iInter₂.1 (hball₁ hxh_r₁).1 f (mem_sep_iff.2 ⟨hfS, hne⟩)) hGxh
  have hball_sub : Metric.ball x r ⊆ U := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hball_sub₁ : Metric.ball x r ⊆ Metric.ball x r₁ := Metric.ball_subset_ball (min_le_right _ _)
  have hdiff_ball : ∀ z ∈ Metric.ball x r, DifferentiableAt ℝ f z := fun z hz ↦
    ((hSc1 f hfS).differentiableOn one_ne_zero z (hball_sub hz)).differentiableAt
      (hUo.mem_nhds (hball_sub hz))
  have hbound : ∀ z ∈ Metric.ball x r, ‖fderiv ℝ f z - fderiv ℝ f (x + h)‖ ≤ ε := fun z hz ↦ by
    have hz1 : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε / 2 :=
      mem_iInter₂.1 (hball₁ (hball_sub₁ hz)).2 f (mem_sep_iff.2 ⟨hfS, hfx⟩)
    have hx1 : ‖fderiv ℝ f (x + h) - fderiv ℝ f x‖ ≤ ε / 2 :=
      mem_iInter₂.1 (hball₁ hxh_r₁).2 f (mem_sep_iff.2 ⟨hfS, hfx⟩)
    calc ‖fderiv ℝ f z - fderiv ℝ f (x + h)‖
        = ‖(fderiv ℝ f z - fderiv ℝ f x) - (fderiv ℝ f (x + h) - fderiv ℝ f x)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ f z - fderiv ℝ f x‖ + ‖fderiv ℝ f (x + h) - fderiv ℝ f x‖ := norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hz1 hx1
      _ = ε := add_halves ε
  have hmvt := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le' hdiff_ball hbound
    (Metric.mem_ball_self hr) hh
  simpa [hGxh, hfx, add_sub_cancel_left] using hmvt

/-- Direct neighborhood-form semismoothness inequality for locally `PC¹` maps in finite
dimensions: for every `ε > 0`, sufficiently close points `y ∈ 𝓝 x` satisfy
`‖G y - G x - M (y - x)‖ ≤ ε * ‖y - x‖` for all `M ∈ clarkeJacobian G y`. -/
theorem IsPiecewiseC1At.eventually_norm_sub_le_of_clarkeJacobian [FiniteDimensional ℝ F]
    {G : E → F} {x : E} (h : IsPiecewiseC1At G x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ M ∈ VariationalAnalysis.clarkeJacobian G y,
      ‖G y - G x - M (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hss := (h.isSemismoothWrtAt_clarkeJacobian).2.2.2 ε hε
  have hshift : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 (0 : E)) := by
    simpa [sub_self] using
      (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub (tendsto_const_nhds (x := x))
  exact (hshift.eventually hss).mono fun y hy M hM ↦ by
    simpa [add_sub_cancel] using hy M (by simpa [add_sub_cancel] using hM)

end ClarkeAndSemismooth

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `t ↦ |t|` on `ℝ` is locally `PC¹` everywhere (in particular at `0`). -/
theorem isPiecewiseC1At_abs_zero : IsPiecewiseC1At (fun t : ℝ ↦ |t|) 0 := by
  refine ⟨Set.univ, mem_univ 0, isOpen_univ, continuous_abs.continuousOn,
    {id, fun t : ℝ ↦ -t}, (Set.finite_singleton _).insert _, ?_, fun y _ ↦ ?_⟩
  · rintro f (rfl | hf)
    · exact contDiff_id.contDiffOn
    · rw [mem_singleton_iff.1 hf]; exact contDiff_neg.contDiffOn
  · rcases le_total 0 y with hy | hy
    · exact ⟨id, Or.inl rfl, abs_of_nonneg hy⟩
    · exact ⟨fun t : ℝ ↦ -t, Or.inr rfl, abs_of_nonpos hy⟩

/-- Positive witness: `t ↦ max 0 (t ^ 2)` on `ℝ` is locally `PC¹` at `0`. -/
theorem isPiecewiseC1At_max_zero_sq (x : ℝ) :
    IsPiecewiseC1At (fun t : ℝ ↦ max 0 (t ^ 2)) x :=
  (isPiecewiseC1At_const 0 x).max (isPiecewiseC1At_of_contDiffAt ((contDiff_id.pow 2).contDiffAt))

/-- Sharpness witness: `t ↦ Real.sqrt |t|` is continuous at `0` yet not locally `PC¹` at `0`,
because it fails to be locally Lipschitz at `0`. -/
theorem not_isPiecewiseC1At_sqrt_abs_zero :
    ¬ IsPiecewiseC1At (fun t : ℝ ↦ Real.sqrt |t|) 0 := by
  intro hpc
  have hlip := hpc.isLocallyLipschitzAt
  exact VariationalAnalysis.not_isLocallyLipschitzAt_sqrt_norm_zero (E := ℝ) (by
    simpa [Real.norm_eq_abs] using hlip)

end Witnesses

end Optimization
