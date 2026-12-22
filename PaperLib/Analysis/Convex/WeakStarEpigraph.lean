/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

import PaperLib.Optimization.Convex.FenchelRockafellar
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Weak-$*$ Epigraph Calculus, Closed Convex Hulls, and Recession Cones

Weak-$*$ convex duality and epigraphical calculus on real locally convex topological vector spaces
`E` paired with their weak-$*$ dual `WeakDual ℝ E`:

- **Weak-$*$ dual pairing (`WeakDual.pairing`)**: links `E` and `WeakDual ℝ E` compatibly with
  `(topDualPairing ℝ E).flip`, transferring Fenchel–Moreau biconjugation (on both `E` and
  `WeakDual ℝ E`), Moreau–Rockafellar subdifferential and infimal-convolution exactness, and
  support-function duality for `TauCeti.recessionFun`.
- **Closure arithmetic, closed convex hull bipolarity, and recession cones**: topological-group sum
  closure `closure (closure D + S) = closure (D + S)`, the Hahn–Banach half-space representation of
  `closure (convexHull ℝ D)` via `δ_D⋆` on locally convex spaces (including `WeakDual ℝ E` and
  `WeakDual ℝ E × ℝ`), intersection and ray formulas for `Set.recessionCone`, and the sublevel
  recession-cone identity `[h^∞ ≤ 0] = [h ≤ r]^∞`.
- **Epigraph conjugate calculus**: exact three-branch formulas for `δ_{epi g}⋆` and `δ_{epi h⋆}⋆`,
  the weak-$*$ closure rule `epi (g + h)⋆ = closure (epi g⋆ + epi h⋆)` for proper convex lsc
  functionals meeting at a common effective-domain point, exact epigraph addition under
  Rockafellar's local upper-boundedness or finite continuity qualification, and the pointwise
  supremum formula `epi (⨆ i, h i)⋆ = closure (convexHull ℝ (⋃ i, epi (h i)⋆))`.
- **Witnesses**: concrete non-vacuity and sharpness witnesses on `ℝ` and `ℝ × ℝ` demonstrating
  exact epigraph addition, failure of epigraph closure when effective domains are disjoint, and
  failure of closedness without local upper-boundedness
  (`-√x` on `[0, ∞)` + `erealIndicator (Iic 0)`).

## Main declarations

* `TauCeti.fenchelConjugate_weakDual_pairing_flip`,
  `TauCeti.fenchelConjugate_weakDual_pairing_flip_toWeakDual`,
  `TauCeti.mem_subdifferential_weakDual_pairing_flip_iff`,
  `TauCeti.fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq`,
  `TauCeti.fenchelConjugate_flip_fenchelConjugate_weakDual_eq`,
  `TauCeti.subdifferential_add_eq_weakDual_pairing`,
  `TauCeti.exists_isExactInfimalConvAt_fenchelConjugate_add_weakDual_pairing`.
* `TauCeti.closure_closure_add`, `TauCeti.closure_add_closure`,
  `TauCeti.closure_convexHull_eq_setOf_le_fenchelConjugate_erealIndicator`,
  `TauCeti.closure_convexHull_eq_setOf_le_weakDual`,
  `TauCeti.closure_convexHull_weakDual_eq_setOf_le`,
  `TauCeti.closure_convexHull_weakDual_prod_eq_setOf_le`.
* `TauCeti.mem_recessionCone_iff_mem_ray_of_isClosed`, `TauCeti.recessionCone_iInter`,
  `TauCeti.recessionFun_eq_sSup_weakDual`,
  `TauCeti.recessionFun_eq_fenchelConjugate_erealIndicator_dom`,
  `TauCeti.sublevel_zero_recessionFun_eq_negPolar`, `TauCeti.recessionCone_sublevel_eq`.
* `TauCeti.isClosed_epigraph_of_lowerSemicontinuous`,
  `TauCeti.isClosed_epigraph_fenchelConjugate_weakDual`,
  `TauCeti.epigraph_fenchelConjugate_coe_mul_of_pos`,
  `TauCeti.subdifferential_coe_mul_of_pos`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_of_neg`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_of_zero`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_of_pos`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_neg`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_pos`,
  `TauCeti.fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_eq_recessionFun`.
* `TauCeti.epigraph_fenchelConjugate_add_eq_closure`,
  `TauCeti.epigraph_fenchelConjugate_add_eq_add_of_bddAbove_nhds`,
  `TauCeti.epigraph_fenchelConjugate_add_eq_add_of_continuousAt`,
  `TauCeti.isClosed_epigraph_fenchelConjugate_add_of_bddAbove_nhds`,
  `TauCeti.epigraph_fenchelConjugate_iSup_eq_closure_convexHull`.
* `TauCeti.exists_weakDual_epigraph_add_closed_eq`,
  `TauCeti.exists_weakDual_epigraph_add_not_eq_closure_of_disjoint_dom`,
  `TauCeti.exists_weakDual_epigraph_add_not_isClosed_without_qual`.

## References

* Nguyen Dinh, Miguel A. Goberna, M. Volle, *Around a Farkas type Lemma*, arXiv:2305.18749
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace TauCeti

/-! ### Weak-$*$ dual pairing and weak-dual convex duality bridges -/

section WeakDualConvexBridges

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The Fenchel conjugate of `f : E → EReal` with respect to `(WeakDual.pairing ℝ E).flip` agrees
with its conjugate for `(topDualPairing ℝ E).flip` at `φ.toStrongDual`. -/
theorem fenchelConjugate_weakDual_pairing_flip (f : E → EReal) (φ : WeakDual ℝ E) :
    fenchelConjugate (WeakDual.pairing ℝ E).flip f φ =
      fenchelConjugate (topDualPairing ℝ E).flip f (WeakDual.toStrongDual φ) := (rfl)

/-- The Fenchel conjugate of `f : E → EReal` at `StrongDual.toWeakDual ℓ` agrees with the
strong-dual conjugate at `ℓ : StrongDual ℝ E`. -/
theorem fenchelConjugate_weakDual_pairing_flip_toWeakDual (f : E → EReal) (ℓ : StrongDual ℝ E) :
    fenchelConjugate (WeakDual.pairing ℝ E).flip f (StrongDual.toWeakDual ℓ) =
      fenchelConjugate (topDualPairing ℝ E).flip f ℓ := (rfl)

/-- Subdifferential membership for `(WeakDual.pairing ℝ E).flip` coincides with membership for
`(topDualPairing ℝ E).flip` after `WeakDual.toStrongDual`. -/
theorem mem_subdifferential_weakDual_pairing_flip_iff {f : E → EReal} {x : E}
    {φ : WeakDual ℝ E} :
    φ ∈ subdifferential (WeakDual.pairing ℝ E).flip f x ↔
      WeakDual.toStrongDual φ ∈ subdifferential (topDualPairing ℝ E).flip f x := Iff.rfl

private lemma represents_weakDual_pairing_flip (ℓ : E →L[ℝ] ℝ) :
    ∃ φ : WeakDual ℝ E, ∀ x : E, (WeakDual.pairing ℝ E).flip x φ = ℓ x :=
  ⟨StrongDual.toWeakDual ℓ, fun _ ↦ rfl⟩

private lemma represents_weakDual_pairing (l : StrongDual ℝ (WeakDual ℝ E)) :
    ∃ x : E, ∀ φ : WeakDual ℝ E, WeakDual.pairing ℝ E φ x = l φ := by
  obtain ⟨x, hx⟩ := WeakDual.exists_forall_apply_eq_apply l
  exact ⟨x, fun φ ↦ (hx φ).symm⟩

private lemma exists_eval_eq_weakDual_prod (Φ : StrongDual ℝ (WeakDual ℝ E × ℝ)) :
    ∃ (a : E) (p : ℝ), ∀ (φ : WeakDual ℝ E) (s : ℝ), Φ (φ, s) = φ a + p * s := by
  obtain ⟨a, ha⟩ := WeakDual.exists_forall_apply_eq_apply
    (Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ E) ℝ))
  refine ⟨a, Φ (0, 1), fun φ s ↦ ?_⟩
  have hsplit : (φ, s) = (φ, (0 : ℝ)) + s • ((0 : WeakDual ℝ E), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul]
  change (Φ.comp (ContinuousLinearMap.inl ℝ (WeakDual ℝ E) ℝ)) φ + s * Φ (0, 1) = _
  rw [ha φ]; ring

/-- **Fenchel–Moreau theorem on `E` for `WeakDual.pairing`:** if `f : E → EReal` has convex real
epigraph, is lower semicontinuous, and never takes `⊥`, then `f⋆⋆ = f`. -/
theorem fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ x, f x ≠ ⊥) :
    fenchelConjugate (WeakDual.pairing ℝ E)
      (fenchelConjugate (WeakDual.pairing ℝ E).flip f) = f := by
  have h := fenchelConjugate_flip_fenchelConjugate_eq (B := (WeakDual.pairing ℝ E).flip)
    represents_weakDual_pairing_flip hf hlsc hbot
  simpa only [LinearMap.flip_flip] using h

/-- **Fenchel–Moreau theorem on `WeakDual ℝ E`:** if `g : WeakDual ℝ E → EReal` has convex real
epigraph, is weak-$*$ lower semicontinuous, and never takes `⊥`, then `g⋆⋆ = g`. -/
theorem fenchelConjugate_flip_fenchelConjugate_weakDual_eq {g : WeakDual ℝ E → EReal}
    (hg : Convex ℝ {p : WeakDual ℝ E × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    (hbot : ∀ φ, g φ ≠ ⊥) :
    fenchelConjugate (WeakDual.pairing ℝ E).flip
      (fenchelConjugate (WeakDual.pairing ℝ E) g) = g :=
  fenchelConjugate_flip_fenchelConjugate_eq (B := WeakDual.pairing ℝ E)
    represents_weakDual_pairing hg hlsc hbot

/-- **Moreau–Rockafellar subdifferential sum rule** on `E` with respect to
`(WeakDual.pairing ℝ E).flip`. -/
theorem subdifferential_add_eq_weakDual_pairing [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {f g : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M) (x : E) :
    subdifferential (WeakDual.pairing ℝ E).flip (f + g) x =
      subdifferential (WeakDual.pairing ℝ E).flip f x +
        subdifferential (WeakDual.pairing ℝ E).flip g x := by
  obtain ⟨x₀, hfx₀, _, M, hM⟩ := hqual
  obtain ⟨U, hU, hUM⟩ := Filter.eventually_iff_exists_mem.1 hM
  have hq : HasFenchelQualification f g (ContinuousLinearMap.id ℝ E) :=
    hasFenchelQualification_iff.2 ⟨hf_bot, hg_bot, x₀, U, M, hU, hfx₀, hUM⟩
  have h : subdifferential (topDualPairing ℝ E).flip (f + g) x =
      subdifferential (topDualPairing ℝ E).flip f x +
        subdifferential (topDualPairing ℝ E).flip g x := by
    simpa only [strongDualPairing_def, ← Pi.add_def] using hq.subdifferential_add_eq hf hg x
  ext φ; constructor <;> intro hφ
  · have hmem : WeakDual.toStrongDual φ ∈ subdifferential (topDualPairing ℝ E).flip (f + g) x :=
      mem_subdifferential_weakDual_pairing_flip_iff.1 hφ
    rw [h, Set.mem_add] at hmem
    rcases hmem with ⟨u, hu, v, hv, huv⟩
    refine ⟨StrongDual.toWeakDual u, ?_, StrongDual.toWeakDual v, ?_, ?_⟩
    · exact mem_subdifferential_weakDual_pairing_flip_iff.2 (by simpa using hu)
    · exact mem_subdifferential_weakDual_pairing_flip_iff.2 (by simpa using hv)
    · exact WeakDual.toStrongDual.injective (by simpa [map_add] using huv)
  · rcases Set.mem_add.1 hφ with ⟨u, hu, v, hv, rfl⟩
    refine mem_subdifferential_weakDual_pairing_flip_iff.2 ?_
    rw [h, Set.mem_add]
    exact ⟨WeakDual.toStrongDual u, mem_subdifferential_weakDual_pairing_flip_iff.1 hu,
      WeakDual.toStrongDual v, mem_subdifferential_weakDual_pairing_flip_iff.1 hv,
      by simp [map_add]⟩

/-- **Exact infimal convolution attainment for `(f + g)⋆`** on `WeakDual ℝ E` under Rockafellar's
local upper-boundedness qualification. -/
theorem exists_isExactInfimalConvAt_fenchelConjugate_add_weakDual_pairing
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f g : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hg : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2})
    (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    (hqual : ∃ x₀ : E, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ M)
    {φ : WeakDual ℝ E} (hφ : fenchelConjugate (WeakDual.pairing ℝ E).flip (f + g) φ ≠ ⊤) :
    ∃ ψ : WeakDual ℝ E,
      fenchelConjugate (WeakDual.pairing ℝ E).flip (f + g) φ =
        fenchelConjugate (WeakDual.pairing ℝ E).flip f ψ +
          fenchelConjugate (WeakDual.pairing ℝ E).flip g (φ - ψ) ∧
      IsExactInfimalConvAt (fenchelConjugate (WeakDual.pairing ℝ E).flip f)
        (fenchelConjugate (WeakDual.pairing ℝ E).flip g) φ ψ := by
  let f' : E → EReal := fun x ↦ f x + (((WeakDual.pairing ℝ E).flip x (-φ) + 0 : ℝ) : EReal)
  have hf' : Convex ℝ {p : E × ℝ | f' p.1 ≤ p.2} :=
    (convex_epigraph_add_affine_iff (WeakDual.pairing ℝ E).flip (-φ) 0).2 hf
  have hf'_bot : ∀ z, f' z ≠ ⊥ := fun z ↦
    EReal.add_ne_bot_iff.2 ⟨hf_bot z, EReal.coe_ne_bot _⟩
  obtain ⟨x₀, hfx₀, _, M, hM⟩ := hqual
  obtain ⟨U, hU, hUM⟩ := Filter.eventually_iff_exists_mem.1 hM
  have hf'x₀ : f' x₀ ≠ ⊤ := EReal.add_ne_top hfx₀ (EReal.coe_ne_top _)
  have hq' : HasFenchelQualification f' g (ContinuousLinearMap.id ℝ E) :=
    hasFenchelQualification_iff.2 ⟨hf'_bot, hg_bot, x₀, U, M, hU, hf'x₀, hUM⟩
  have hterm (x : E) :
      f' x + g x = -((((WeakDual.pairing ℝ E).flip x φ : ℝ) : EReal) - (f + g) x) := by
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · simp [f', hfx, EReal.top_add_of_ne_bot (hg_bot x)]
    rcases eq_or_ne (g x) ⊤ with hgx | hgx
    · rw [hgx, EReal.add_top_of_ne_bot (hf'_bot x), Pi.add_apply, hgx,
        EReal.add_top_of_ne_bot (hf_bot x), EReal.sub_top, EReal.neg_bot]
    dsimp only [f']
    rw [Pi.add_apply, ← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgx (hg_bot x),
      map_neg, LinearMap.flip_apply, WeakDual.pairing_apply_apply, add_zero,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_neg]
    exact congrArg ((↑) : ℝ → EReal) (by ring)
  have hprimal :
      fenchelPrimalVal f' g (ContinuousLinearMap.id ℝ E) =
        -fenchelConjugate (WeakDual.pairing ℝ E).flip (f + g) φ := by
    rw [fenchelPrimalVal_def, fenchelConjugate_apply]
    simp_rw [ContinuousLinearMap.id_apply, hterm]
    refine le_antisymm ?_ ?_
    · rw [EReal.le_neg]
      exact iSup_le fun x ↦ by
        have hle := iInf_le (fun z ↦ -((((WeakDual.pairing ℝ E).flip z φ : ℝ) : EReal) -
          (f + g) z)) x
        rwa [EReal.le_neg] at hle
    · refine le_iInf fun x ↦ EReal.neg_le_neg_iff.2 ?_
      exact le_iSup (fun z ↦ (((WeakDual.pairing ℝ E).flip z φ : ℝ) : EReal) - (f + g) z) x
  have hprimal_ne_bot : fenchelPrimalVal f' g (ContinuousLinearMap.id ℝ E) ≠ ⊥ := by
    rw [hprimal, ne_eq, EReal.neg_eq_bot_iff]; exact hφ
  have hconj_f' (yStar : StrongDual ℝ E) :
      fenchelConjugate strongDualPairing f' (-yStar ∘SL ContinuousLinearMap.id ℝ E) =
        fenchelConjugate (WeakDual.pairing ℝ E).flip f (φ - StrongDual.toWeakDual yStar) := by
    rw [fenchelConjugate_apply, fenchelConjugate_apply]
    refine iSup_congr fun x ↦ ?_
    rcases eq_or_ne (f x) ⊤ with hfx | hfx
    · simp [f', hfx]
    dsimp only [f']
    rw [← EReal.coe_toReal hfx (hf_bot x), strongDualPairing_apply,
      ContinuousLinearMap.comp_id, show (-yStar) x = -(yStar x) from rfl, map_neg, map_sub,
      LinearMap.flip_apply, LinearMap.flip_apply, WeakDual.pairing_apply_apply,
      WeakDual.pairing_apply_apply, StrongDual.toWeakDual_apply, add_zero,
      ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]
    exact congrArg ((↑) : ℝ → EReal) (by ring)
  obtain ⟨yStar, -, hatt⟩ := exists_fenchelDual_attainment hf' hg hq' hprimal_ne_bot
  rw [hprimal, hconj_f', strongDualPairing_def,
    ← fenchelConjugate_weakDual_pairing_flip_toWeakDual] at hatt
  have hsum :
      fenchelConjugate (WeakDual.pairing ℝ E).flip (f + g) φ =
        fenchelConjugate (WeakDual.pairing ℝ E).flip f (φ - StrongDual.toWeakDual yStar) +
          fenchelConjugate (WeakDual.pairing ℝ E).flip g (StrongDual.toWeakDual yStar) :=
    neg_injective hatt
  refine ⟨φ - StrongDual.toWeakDual yStar, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using hsum
  · rw [isExactInfimalConvAt_iff_forall_le]
    intro η
    rw [sub_sub_cancel, ← hsum]
    have hle : -(fenchelConjugate (WeakDual.pairing ℝ E).flip f η +
        fenchelConjugate (WeakDual.pairing ℝ E).flip g (φ - η)) ≤
        -fenchelConjugate (WeakDual.pairing ℝ E).flip (f + g) φ := by
      rw [← hprimal, fenchelPrimalVal_def]
      refine le_iInf fun x ↦ ?_
      have h1 := neg_add_fenchelConjugate_le_add (A := ContinuousLinearMap.id ℝ E)
        hf'_bot hg_bot x (WeakDual.toStrongDual (φ - η))
      rw [hconj_f', strongDualPairing_def, ← fenchelConjugate_weakDual_pairing_flip,
        WeakDual.toWeakDual_toStrongDual, sub_sub_cancel] at h1
      simpa only [ContinuousLinearMap.id_apply] using h1
    exact EReal.neg_le_neg_iff.1 hle

end WeakDualConvexBridges

/-! ### Closure arithmetic and closed convex hull bipolarity -/

section ClosureArithmetic

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- In any topological additive group, `closure (closure D + S) = closure (D + S)`. -/
theorem closure_closure_add (D S : Set E) : closure (closure D + S) = closure (D + S) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (add_subset_add subset_closure Subset.rfl))
  rintro _ ⟨_, hx, y, hy, rfl⟩
  have himg := image_closure_subset_closure_image
    (continuous_id.add (continuous_const (y := y))) (Set.mem_image_of_mem _ hx)
  refine closure_mono ?_ himg
  rintro _ ⟨z, hz, rfl⟩
  exact Set.add_mem_add hz hy

/-- In any topological additive group, `closure (D + closure S) = closure (D + S)`. -/
theorem closure_add_closure (D S : Set E) : closure (D + closure S) = closure (D + S) := by
  rw [add_comm D (closure S), closure_closure_add, add_comm S D]

end ClosureArithmetic

section ClosedConvexHullBipolar

/-- **Hahn–Banach closed convex hull representation**: in a locally convex real topological vector
space `E` equipped with a continuous bilinear pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` representing
`StrongDual ℝ E`, `closure (convexHull ℝ D) = {x : E | ∀ y : F, (B x y : EReal) ≤ δ_D⋆ y}`. -/
theorem closure_convexHull_eq_setOf_le_fenchelConjugate_erealIndicator {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [AddCommMonoid F] [Module ℝ F]
    {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hB : ∀ ℓ : E →L[ℝ] ℝ, ∃ y : F, ∀ x : E, B x y = ℓ x)
    (hBc : ∀ y : F, Continuous fun x : E ↦ B x y) (D : Set E) :
    closure (convexHull ℝ D) =
      {x : E | ∀ y : F, (B x y : EReal) ≤ fenchelConjugate B (erealIndicator D) y} := by
  ext x
  rw [mem_ofPred_eq]
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · simp only [convexHull_empty, closure_empty, erealIndicator_empty,
      fenchelConjugate_top, le_bot_iff, EReal.coe_ne_bot]
    exact ⟨fun h ↦ h.elim, fun h ↦ h 0⟩
  constructor
  · intro hx y
    have hclosed : IsClosed {z : E | (B z y : EReal) ≤ fenchelConjugate B (erealIndicator D) y} :=
      isClosed_le (continuous_coe_real_ereal.comp (hBc y)) continuous_const
    have hconv : Convex ℝ {z : E | (B z y : EReal) ≤ fenchelConjugate B (erealIndicator D) y} := by
      rcases eq_or_ne (fenchelConjugate B (erealIndicator D) y) ⊤ with hy_top | hy_top
      · simp only [hy_top, le_top, Set.ofPred_true]; exact convex_univ
      · have hy_bot : fenchelConjugate B (erealIndicator D) y ≠ ⊥ :=
          (isProper_erealIndicator_iff.2 hDne).fenchelConjugate_ne_bot B y
        have heq : {z : E | (B z y : EReal) ≤ fenchelConjugate B (erealIndicator D) y} =
            {z : E | (B.flip y) z ≤ (fenchelConjugate B (erealIndicator D) y).toReal} := by
          ext z
          simp only [mem_ofPred_eq, LinearMap.flip_apply]
          conv_lhs => rw [← EReal.coe_toReal hy_top hy_bot]
          exact EReal.coe_le_coe_iff
        rw [heq]
        exact convex_halfSpace_le (B.flip y).isLinear _
    have hsub : D ⊆ {z : E | (B z y : EReal) ≤ fenchelConjugate B (erealIndicator D) y} :=
      fun z hz ↦ by
        have h := sub_le_fenchelConjugate B (erealIndicator D) z y
        rwa [erealIndicator_of_mem hz, sub_zero] at h
    exact closure_minimal (convexHull_min hsub hconv) hclosed hx
  · intro hx
    by_contra hx_not
    obtain ⟨ℓ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ D).closure isClosed_closure hx_not
    obtain ⟨y, hy⟩ := hB (-ℓ)
    have hle : fenchelConjugate B (erealIndicator D) y ≤ ((-u : ℝ) : EReal) := by
      refine fenchelConjugate_le B fun z ↦ ?_
      by_cases hz : z ∈ D
      · rw [erealIndicator_of_mem hz, sub_zero, hy z, neg_apply, EReal.coe_le_coe_iff]
        linarith [hgt z (subset_closure (subset_convexHull ℝ D hz))]
      · rw [erealIndicator_of_notMem hz, EReal.sub_top]; exact bot_le
    have hxy := (hx y).trans hle
    rw [hy x, neg_apply, EReal.coe_le_coe_iff] at hxy
    linarith

/-- Closed convex hull representation in `E` with respect to `WeakDual ℝ E`. -/
theorem closure_convexHull_eq_setOf_le_weakDual {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (D : Set E) :
    closure (convexHull ℝ D) =
      {x : E | ∀ φ : WeakDual ℝ E,
        (φ x : EReal) ≤ fenchelConjugate (WeakDual.pairing ℝ E).flip (erealIndicator D) φ} :=
  closure_convexHull_eq_setOf_le_fenchelConjugate_erealIndicator
    represents_weakDual_pairing_flip (fun φ ↦ map_continuous φ) D

/-- Closed convex hull representation in `WeakDual ℝ E` (weak-$*$ topology) with respect to `E`. -/
theorem closure_convexHull_weakDual_eq_setOf_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (D : Set (WeakDual ℝ E)) :
    closure (convexHull ℝ D) =
      {φ : WeakDual ℝ E | ∀ x : E,
        (φ x : EReal) ≤ fenchelConjugate (WeakDual.pairing ℝ E) (erealIndicator D) x} := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakDual.instLocallyConvexSpaceReal
  exact closure_convexHull_eq_setOf_le_fenchelConjugate_erealIndicator
    represents_weakDual_pairing (fun x ↦ WeakDual.continuous_eval (𝕜 := ℝ) continuous_id x) D

/-- Closed convex hull representation in `WeakDual ℝ E × ℝ` with respect to `E × ℝ` under
`(prodPairing (WeakDual.pairing ℝ E).flip).flip`. -/
theorem closure_convexHull_weakDual_prod_eq_setOf_le {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (D : Set (WeakDual ℝ E × ℝ)) :
    closure (convexHull ℝ D) =
      {p : WeakDual ℝ E × ℝ | ∀ q : E × ℝ,
        ((p.1 q.1 + p.2 * q.2 : ℝ) : EReal) ≤
          fenchelConjugate (prodPairing (WeakDual.pairing ℝ E).flip).flip
            (erealIndicator D) q} := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakDual.instLocallyConvexSpaceReal
  have hrep : ∀ Φ : StrongDual ℝ (WeakDual ℝ E × ℝ),
      ∃ q : E × ℝ, ∀ p : WeakDual ℝ E × ℝ,
        (prodPairing (WeakDual.pairing ℝ E).flip).flip p q = Φ p := fun Φ ↦ by
    obtain ⟨a, s, has⟩ := exists_eval_eq_weakDual_prod Φ
    exact ⟨(a, s), fun ⟨φ, r⟩ ↦ by simp [has φ r, mul_comm]⟩
  have hcont : ∀ q : E × ℝ,
      Continuous fun p : WeakDual ℝ E × ℝ ↦
        (prodPairing (WeakDual.pairing ℝ E).flip).flip p q := fun q ↦ by
    simp only [LinearMap.flip_apply, prodPairing_apply]
    exact continuous_add.comp
      ((WeakDual.continuous_eval (𝕜 := ℝ) continuous_fst q.1).prodMk
        (continuous_const.mul continuous_snd))
  simpa [LinearMap.flip_apply, prodPairing_apply, WeakDual.pairing_apply_apply, mul_comm] using
    closure_convexHull_eq_setOf_le_fenchelConjugate_erealIndicator hrep hcont D

end ClosedConvexHullBipolar

/-! ### Recession cone calculus and sublevel characterization -/

section RecessionCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- For a closed convex set `D ⊆ E` and any basepoint `a ∈ D`, a direction `v` belongs to
`Set.recessionCone ℝ D` if and only if the ray `a + t • v` stays in `D` for all `t ≥ 0`. -/
theorem mem_recessionCone_iff_mem_ray_of_isClosed [ContinuousAdd E] [ContinuousSMul ℝ E]
    {D : Set E} (hDc : Convex ℝ D) (hDcl : IsClosed D) {a : E} (ha : a ∈ D) {v : E} :
    v ∈ Set.recessionCone ℝ D ↔ ∀ t : ℝ, 0 ≤ t → a + t • v ∈ D := by
  refine ⟨fun hv t ht ↦ (Set.mem_recessionCone.1 hv) a ha t ht, fun hray ↦ ?_⟩
  rw [Set.mem_recessionCone]; intro x hx t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hx
  · have hlim : Tendsto (fun ε : ℝ ↦ (1 - ε) • x + ε • (a + (t / ε) • v)) (𝓝[>] 0)
        (𝓝 (x + t • v)) := by
      have hsub : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (1 - ε) • x + ε • (a + (t / ε) • v) = (1 - ε) • x + ε • a + t • v :=
        eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
          rw [smul_add, smul_smul, mul_div_cancel₀ t hε.ne', add_assoc]
      have hcont : Continuous fun ε : ℝ ↦ (1 - ε) • x + ε • a + t • v :=
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)).add continuous_const
      refine Filter.Tendsto.congr' (EventuallyEq.symm hsub) ?_
      simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    refine hDcl.mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    exact hDc hx (hray (t / ε) (div_nonneg ht_pos.le hε.1.le))
      (sub_nonneg.2 hε.2.le) hε.1.le (sub_add_cancel 1 ε)

/-- The recession cone of a nonempty intersection of closed convex sets equals the intersection of
their recession cones. -/
theorem recessionCone_iInter [ContinuousAdd E] [ContinuousSMul ℝ E] {ι : Type*}
    {D : ι → Set E} (hne : (⋂ i, D i).Nonempty) (hconv : ∀ i, Convex ℝ (D i))
    (hclosed : ∀ i, IsClosed (D i)) :
    Set.recessionCone ℝ (⋂ i, D i) = ⨅ i, Set.recessionCone ℝ (D i) := by
  obtain ⟨a, ha⟩ := hne
  rw [mem_iInter] at ha
  ext v
  simp only [Submodule.mem_iInf]
  constructor
  · intro hv i
    rw [mem_recessionCone_iff_mem_ray_of_isClosed (hconv i) (hclosed i) (ha i)]
    intro t ht
    exact mem_iInter.1 ((Set.mem_recessionCone.1 hv) a (mem_iInter.2 ha) t ht) i
  · intro hv
    rw [Set.mem_recessionCone]; intro x hx t ht
    rw [mem_iInter] at hx ⊢
    exact fun i ↦ (Set.mem_recessionCone.1 (hv i)) x (hx i) t ht

section LocallyConvexRecession

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- **Support-function duality on `WeakDual ℝ E`:** for a proper, lower semicontinuous functional
`f : E → EReal` with convex real epigraph, `recessionFun f d` equals the supremum of `φ d` over
`dom(f⋆)` in `WeakDual ℝ E`. -/
theorem recessionFun_eq_sSup_weakDual {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) (d : E) :
    recessionFun f d =
      sSup ((fun φ : WeakDual ℝ E ↦ (φ d : EReal)) ''
        {φ : WeakDual ℝ E | fenchelConjugate (WeakDual.pairing ℝ E).flip f φ ≠ ⊤}) := by
  rw [recessionFun_eq_sSup_strongDual hf hconv hlsc d]
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨ℓ, hℓ, rfl⟩
    exact le_sSup ⟨StrongDual.toWeakDual ℓ,
      by simpa [fenchelConjugate_weakDual_pairing_flip_toWeakDual] using hℓ, rfl⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact le_sSup ⟨WeakDual.toStrongDual φ,
      by simpa [fenchelConjugate_weakDual_pairing_flip] using hφ, rfl⟩

/-- **Conjugate-indicator formula for `recessionFun`:** `recessionFun f = δ_{dom f⋆}⋆` under
`(WeakDual.pairing ℝ E)` for any proper, lower semicontinuous functional `f` with convex real
epigraph. -/
theorem recessionFun_eq_fenchelConjugate_erealIndicator_dom {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) (d : E) :
    recessionFun f d =
      fenchelConjugate (WeakDual.pairing ℝ E)
        (erealIndicator {φ : WeakDual ℝ E | fenchelConjugate (WeakDual.pairing ℝ E).flip f φ ≠ ⊤})
        d := by
  rw [recessionFun_eq_sSup_weakDual hf hconv hlsc d, fenchelConjugate_apply]
  refine le_antisymm (sSup_le ?_) (iSup_le fun φ ↦ ?_)
  · rintro _ ⟨φ, hφ, rfl⟩
    have hmem : φ ∈ {ψ' : WeakDual ℝ E | fenchelConjugate (WeakDual.pairing ℝ E).flip f ψ' ≠ ⊤} :=
      hφ
    have hle := le_iSup
      (fun ψ : WeakDual ℝ E ↦
        ((WeakDual.pairing ℝ E ψ d : ℝ) : EReal) -
          erealIndicator
            {ψ' : WeakDual ℝ E | fenchelConjugate (WeakDual.pairing ℝ E).flip f ψ' ≠ ⊤} ψ) φ
    simpa [erealIndicator_of_mem hmem] using hle
  · by_cases hφ : fenchelConjugate (WeakDual.pairing ℝ E).flip f φ = ⊤
    · have hnot : φ ∉ {ψ' : WeakDual ℝ E |
          fenchelConjugate (WeakDual.pairing ℝ E).flip f ψ' ≠ ⊤} := by simp [hφ]
      rw [erealIndicator_of_notMem hnot, EReal.sub_top]; exact bot_le
    · have hmem : φ ∈ {ψ' : WeakDual ℝ E |
          fenchelConjugate (WeakDual.pairing ℝ E).flip f ψ' ≠ ⊤} := hφ
      rw [erealIndicator_of_mem hmem, sub_zero, WeakDual.pairing_apply_apply]
      exact le_sSup ⟨φ, hφ, rfl⟩

/-- **Zero sublevel of `recessionFun` as negative polar of `dom(f⋆)`:**
`{d : E | recessionFun f d ≤ 0} = {d : E | ∀ φ, f⋆ φ ≠ ⊤ → φ d ≤ 0}`. -/
theorem sublevel_zero_recessionFun_eq_negPolar {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    {d : E | recessionFun f d ≤ 0} =
      {d : E | ∀ φ : WeakDual ℝ E,
        fenchelConjugate (WeakDual.pairing ℝ E).flip f φ ≠ ⊤ → φ d ≤ 0} := by
  ext d; simp only [mem_ofPred_eq, recessionFun_eq_sSup_weakDual hf hconv hlsc d, sSup_le_iff]
  constructor
  · intro h φ hφ
    exact EReal.coe_nonpos.1 (h _ ⟨φ, hφ, rfl⟩)
  · rintro h _ ⟨φ, hφ, rfl⟩
    exact EReal.coe_nonpos.2 (h φ hφ)

/-- **Recession cone of a nonempty sublevel set:** for any proper, lower semicontinuous functional
`h : E → EReal` with convex real epigraph and any `r : ℝ` such that `{x | h x ≤ r}.Nonempty`,
`Set.recessionCone ℝ {x | h x ≤ (r : EReal)} = {d | recessionFun h d ≤ 0}`. -/
theorem recessionCone_sublevel_eq {h : E → EReal} (hh : IsProper h)
    (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h)
    {r : ℝ} (hne : {x : E | h x ≤ (r : EReal)}.Nonempty) :
    (Set.recessionCone ℝ {x : E | h x ≤ (r : EReal)} : Set E) =
      {d : E | recessionFun h d ≤ 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_top : h x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hx₀
  ext d
  simp only [SetLike.mem_coe, Set.mem_recessionCone, mem_ofPred_eq]
  constructor
  · intro hd
    have htend : Tendsto (fun t : ℝ ↦ ((t⁻¹ : ℝ) : EReal) * (h (x₀ + t • d) - (h x₀).toReal))
        atTop (𝓝 (recessionFun h d)) :=
      tendsto_recessionQuotient_atTop_recessionFun hh hconv hlsc hx₀_top d
    have hconst : Tendsto (fun t : ℝ ↦ (((t⁻¹ * (r - (h x₀).toReal) : ℝ) : EReal)))
        atTop (𝓝 (0 : EReal)) := by
      rw [← EReal.coe_zero]
      exact EReal.tendsto_coe.2 <| by
        simpa using (tendsto_inv_atTop_zero.mul_const (r - (h x₀).toReal))
    refine le_of_tendsto_of_tendsto htend hconst ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hmem : h (x₀ + t • d) ≤ (r : EReal) := hd x₀ hx₀ t ht.le
    have hsub : h (x₀ + t • d) - (h x₀).toReal ≤ ((r - (h x₀).toReal : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact EReal.sub_le_sub hmem le_rfl
    simpa [← EReal.coe_sub, ← EReal.coe_mul] using
      mul_le_mul_of_nonneg_left hsub (EReal.coe_nonneg.2 (inv_pos.2 ht).le)
  · intro hd x hx t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa using hx
    · have hrec : recessionFun h (t • d) ≤ 0 := by
        rw [recessionFun_smul_of_pos ht_pos d]
        exact EReal.mul_nonpos_iff.2 (.inl ⟨EReal.coe_nonneg.2 ht_pos.le, hd⟩)
      have hx_top : h x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hx
      calc h (x + t • d) ≤ h x + recessionFun h (t • d) := hh.apply_add_le_add_recessionFun hx_top
        _ ≤ (r : EReal) + 0 := add_le_add hx hrec
        _ = (r : EReal) := add_zero _

end LocallyConvexRecession

end RecessionCalculus

/-! ### Epigraph closedness, positive scaling, and support of epigraphs -/

section EpigraphClosednessAndScaling

/-- The real epigraph `{p : E × ℝ | f p.1 ≤ (p.2 : EReal)}` of a lower semicontinuous functional
`f : E → EReal` is closed in `E × ℝ`. -/
theorem isClosed_epigraph_of_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    {f : E → EReal} (hlsc : LowerSemicontinuous f) :
    IsClosed {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
  hlsc.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

/-- The real epigraph of `f⋆` in `WeakDual ℝ E × ℝ` is weak-$*$ × `ℝ` closed for any
`f : E → EReal`. -/
theorem isClosed_epigraph_fenchelConjugate_weakDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E → EReal) :
    IsClosed {p : WeakDual ℝ E × ℝ |
      fenchelConjugate (WeakDual.pairing ℝ E).flip f p.1 ≤ p.2} :=
  isClosed_epigraph_of_lowerSemicontinuous
    (lowerSemicontinuous_fenchelConjugate (WeakDual.pairing ℝ E).flip
      (fun x ↦ WeakDual.continuous_eval continuous_id x) f)

section Scaling

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- Real epigraph of `(c * f)⋆` for `0 < c` equals `c • epi f⋆`. -/
theorem epigraph_fenchelConjugate_coe_mul_of_pos {c : ℝ} (hc : 0 < c) (f : E → EReal) :
    {p : F × ℝ | fenchelConjugate B (fun x ↦ (c : EReal) * f x) p.1 ≤ (p.2 : EReal)} =
      c • {p : F × ℝ | fenchelConjugate B f p.1 ≤ (p.2 : EReal)} := by
  ext ⟨y, r⟩
  simp only [mem_ofPred_eq, Set.mem_smul_set]
  rw [fenchelConjugate_const_mul B hc f y]
  constructor
  · intro h
    refine ⟨(c⁻¹ • y, c⁻¹ * r), ?_,
      Prod.ext (smul_inv_smul₀ hc.ne' y) (mul_inv_cancel_left₀ hc.ne' r)⟩
    have hmul := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at hmul
  · rintro ⟨⟨z, s⟩, hz, hzs⟩
    simp only [Prod.smul_mk, smul_eq_mul] at hzs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hzs
    rw [inv_smul_smul₀ hc.ne', EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.2 hc.le)

/-- Subdifferential of `(c * f)` for `0 < c` equals `c • ∂f(x)`. -/
theorem subdifferential_coe_mul_of_pos {c : ℝ} (hc : 0 < c) (f : E → EReal) (x : E) :
    subdifferential B (fun z ↦ (c : EReal) * f z) x = c • subdifferential B f x := by
  ext y; rw [Set.mem_smul_set]
  constructor
  · intro hy
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    rw [mem_subdifferential_iff] at hy ⊢
    refine ⟨fun hbot ↦ hy.1 (by rw [hbot, EReal.coe_mul_bot_of_pos hc]),
      fun htop ↦ hy.2.1 (by rw [htop, EReal.coe_mul_top_of_pos hc]), fun x' ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hy.2.2 x') (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
    have hmul' : ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * f x + (B (x' - x) y : EReal)) =
        f x + (B (x' - x) (c⁻¹ • y) : EReal) := by
      rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (inv_pos.2 hc).le)
          (EReal.coe_ne_top _),
        ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
        ← EReal.coe_mul, map_smul, smul_eq_mul]
    rwa [hmul', ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one,
      one_mul] at hmul
  · rintro ⟨z, hz, rfl⟩
    rw [mem_subdifferential_iff] at hz ⊢
    refine ⟨fun hbot ↦ hz.1 (by
        have h1 := congrArg (fun u : EReal ↦ ((c⁻¹ : ℝ) : EReal) * u) hbot
        rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
          EReal.coe_mul_bot_of_pos (inv_pos.2 hc)] at h1),
      fun htop ↦ hz.2.1 (by
        have h1 := congrArg (fun u : EReal ↦ ((c⁻¹ : ℝ) : EReal) * u) htop
        rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
          EReal.coe_mul_top_of_pos (inv_pos.2 hc)] at h1),
      fun x' ↦ ?_⟩
    have hmul := mul_le_mul_of_nonneg_left (hz.2.2 x') (EReal.coe_nonneg.2 hc.le)
    rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top _),
      ← EReal.coe_mul] at hmul
    rwa [map_smul, smul_eq_mul]

end Scaling

section EpigraphSupport

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Support function of the real epigraph of a proper functional `g : E → EReal` at `(y, r)` with
`r < 0`: `δ_{epi g}⋆ (y, r) = (-r) * g⋆ ((-r)⁻¹ • y)`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_neg (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {g : E → EReal} (hg : IsProper g) (y : F) {r : ℝ} (hr : r < 0) :
    fenchelConjugate (prodPairing B) (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (y, r) =
      ((-r : ℝ) : EReal) * fenchelConjugate B g ((-r)⁻¹ • y) := by
  have hnr : 0 < -r := neg_pos.2 hr
  refine le_antisymm (fenchelConjugate_le (prodPairing B) fun ⟨x, s⟩ ↦ ?_) ?_
  · by_cases hx : g x ≤ (s : EReal)
    · have hmem : (x, s) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} := hx
      rw [erealIndicator_of_mem hmem, sub_zero, prodPairing_apply]
      have hx_top : g x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top s) hx
      have hx_bot : g x ≠ ⊥ := hg.ne_bot x
      have hxs : (g x).toReal ≤ s := by
        rwa [← EReal.coe_toReal hx_top hx_bot, EReal.coe_le_coe_iff] at hx
      have hsr : s * r ≤ (g x).toReal * r := mul_le_mul_of_nonpos_right hxs hr.le
      have hfg : (((B x ((-r)⁻¹ • y) - (g x).toReal : ℝ) : EReal)) ≤
          fenchelConjugate B g ((-r)⁻¹ • y) := by
        rw [EReal.coe_sub, EReal.coe_toReal hx_top hx_bot]
        exact sub_le_fenchelConjugate B g x ((-r)⁻¹ • y)
      have hmul := mul_le_mul_of_nonneg_left hfg (EReal.coe_nonneg.2 hnr.le)
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) hmul
      simp only [map_smul, smul_eq_mul]
      calc B x y + s * r ≤ B x y + (g x).toReal * r := by linarith
        _ = (-r) * ((-r)⁻¹ * B x y - (g x).toReal) := by field_simp [hnr.ne', hr.ne]; ring
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
    have hlt : ((z / (-r) : ℝ) : EReal) < fenchelConjugate B g ((-r)⁻¹ • y) := by
      by_contra hle; push Not at hle
      have hmul := mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 hnr.le)
      rw [← EReal.coe_mul, mul_div_cancel₀ _ hnr.ne'] at hmul
      exact not_lt_of_ge hmul hz
    rw [fenchelConjugate_apply, lt_iSup_iff] at hlt
    obtain ⟨x, hx⟩ := hlt
    have hx_top : g x ≠ ⊤ := fun ht ↦ not_lt_bot (by rwa [ht, EReal.sub_top] at hx)
    rw [← EReal.coe_toReal hx_top (hg.ne_bot x), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hx
    have hmem : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
      EReal.le_coe_toReal hx_top
    have hsub := sub_le_fenchelConjugate (prodPairing B)
      (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (x, (g x).toReal) (y, r)
    rw [erealIndicator_of_mem hmem, sub_zero, prodPairing_apply] at hsub
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
    have hdiv := (div_lt_iff₀ hnr).1 (by
      simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hx)
    have hsimp : ((-r)⁻¹ * B x y - (g x).toReal) * -r = B x y + (g x).toReal * r := by
      field_simp [hnr.ne', hr.ne]; ring
    linarith

/-- Support function of the real epigraph of a proper functional `g : E → EReal` at `(y, 0)`:
`δ_{epi g}⋆ (y, 0) = δ_{dom g}⋆ y`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_zero (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {g : E → EReal} (y : F) :
    fenchelConjugate (prodPairing B) (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (y, 0) =
      fenchelConjugate B (erealIndicator {x : E | g x ≠ ⊤}) y := by
  refine le_antisymm (fenchelConjugate_le (prodPairing B) fun ⟨x, s⟩ ↦ ?_)
    (fenchelConjugate_le B fun x ↦ ?_)
  · by_cases hx : g x ≤ (s : EReal)
    · rw [erealIndicator_of_mem hx, sub_zero, prodPairing_apply, mul_zero, add_zero]
      have hx_dom : x ∈ {z : E | g z ≠ ⊤} := ne_top_of_le_ne_top (EReal.coe_ne_top s) hx
      simpa [erealIndicator_of_mem hx_dom] using
        sub_le_fenchelConjugate B (erealIndicator {z : E | g z ≠ ⊤}) x y
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
  · by_cases hx : g x ≠ ⊤
    · have hmem_dom : x ∈ {z : E | g z ≠ ⊤} := hx
      have hmem_epi : (x, (g x).toReal) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
        EReal.le_coe_toReal hx
      rw [erealIndicator_of_mem hmem_dom, sub_zero]
      simpa [erealIndicator_of_mem hmem_epi, prodPairing_apply] using
        sub_le_fenchelConjugate (prodPairing B)
          (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (x, (g x).toReal) (y, 0)
    · rw [erealIndicator_of_notMem hx, EReal.sub_top]; exact bot_le

/-- Support function of the real epigraph of a proper functional `g : E → EReal` at `(y, r)` with
`0 < r`: `δ_{epi g}⋆ (y, r) = ⊤`. -/
theorem fenchelConjugate_erealIndicator_epigraph_of_pos (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    {g : E → EReal} (hg : IsProper g) (y : F) {r : ℝ} (hr : 0 < r) :
    fenchelConjugate (prodPairing B) (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (y, r) =
      ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hg.exists_ne_top
  refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ ?_)
  set s : ℝ := max (g x₀).toReal ((z + 1 - B x₀ y) / r)
  have hmem : (x₀, s) ∈ {p : E × ℝ | g p.1 ≤ (p.2 : EReal)} :=
    (EReal.le_coe_toReal hx₀).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  have hsub := sub_le_fenchelConjugate (prodPairing B)
    (erealIndicator {p : E × ℝ | g p.1 ≤ (p.2 : EReal)}) (x₀, s) (y, r)
  rw [erealIndicator_of_mem hmem, sub_zero, prodPairing_apply] at hsub
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) hsub
  have hmul := (div_le_iff₀ hr).1 (le_max_right (g x₀).toReal ((z + 1 - B x₀ y) / r))
  linarith

end EpigraphSupport

section WeakDualEpigraphSupport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Support function of `epi h⋆` at `(x, 0)` for `h : E → EReal`: equals `δ_{dom h⋆}⋆ x`. -/
theorem fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero
    (h : E → EReal) (x : E) :
    fenchelConjugate (prodPairing (WeakDual.pairing ℝ E).flip).flip
        (erealIndicator {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) (x, 0) =
      fenchelConjugate (WeakDual.pairing ℝ E)
        (erealIndicator {φ : WeakDual ℝ E |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h φ ≠ ⊤}) x := by
  have hform := fenchelConjugate_erealIndicator_epigraph_of_zero
    (WeakDual.pairing ℝ E) (g := fenchelConjugate (WeakDual.pairing ℝ E).flip h) x
  have hpair : prodPairing (WeakDual.pairing ℝ E) =
      (prodPairing (WeakDual.pairing ℝ E).flip).flip := by
    rw [prodPairing_flip, LinearMap.flip_flip]
  rwa [hpair] at hform

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

private lemma exists_mem_dom_fenchelConjugate_weakDual {f : E → EReal} (hf : IsProper f)
    (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f) :
    ∃ φ : WeakDual ℝ E, fenchelConjugate (WeakDual.pairing ℝ E).flip f φ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  have ht : (((f x₀).toReal - 1 : ℝ) : EReal) < f x₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hx₀ (hf.ne_bot x₀))
  obtain ⟨ℓ, c, hle, -⟩ := exists_affine_le_of_lt hconv hlsc hf.ne_bot ht
  refine ⟨StrongDual.toWeakDual ℓ, ne_top_of_le_ne_top (EReal.coe_ne_top (-c))
    (fenchelConjugate_le _ fun z ↦ ?_)⟩
  rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply, StrongDual.toWeakDual_apply,
    EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
  exact hle z

private lemma isProper_fenchelConjugate_weakDual {h : E → EReal} (hh : IsProper h)
    (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hlsc : LowerSemicontinuous h) :
    IsProper (fenchelConjugate (WeakDual.pairing ℝ E).flip h) :=
  isProper_iff.2 ⟨fun φ ↦ hh.fenchelConjugate_ne_bot _ φ,
    exists_mem_dom_fenchelConjugate_weakDual hh hconv hlsc⟩

/-- Support function of `epi h⋆` at `(x, r)` with `r < 0` for `h` proper, convex, and lsc:
`δ_{epi h⋆}⋆ (x, r) = (-r) * h ((-r)⁻¹ • x)`. -/
theorem fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_neg
    {h : E → EReal} (hh : IsProper h) (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) (x : E) {r : ℝ} (hr : r < 0) :
    fenchelConjugate (prodPairing (WeakDual.pairing ℝ E).flip).flip
        (erealIndicator {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) (x, r) =
      ((-r : ℝ) : EReal) * h ((-r)⁻¹ • x) := by
  have hform := fenchelConjugate_erealIndicator_epigraph_of_neg (WeakDual.pairing ℝ E)
    (isProper_fenchelConjugate_weakDual hh hconv hlsc) x hr
  have hpair : prodPairing (WeakDual.pairing ℝ E) =
      (prodPairing (WeakDual.pairing ℝ E).flip).flip := by
    rw [prodPairing_flip, LinearMap.flip_flip]
  rw [hpair] at hform
  rw [hform, fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq hconv hlsc hh.ne_bot]

/-- Support function of `epi h⋆` at `(x, 0)` equals `recessionFun h x` for proper convex lsc `h`. -/
theorem fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_eq_recessionFun
    {h : E → EReal} (hh : IsProper h) (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) (x : E) :
    fenchelConjugate (prodPairing (WeakDual.pairing ℝ E).flip).flip
        (erealIndicator {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) (x, 0) =
      recessionFun h x := by
  rw [fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_zero,
    recessionFun_eq_fenchelConjugate_erealIndicator_dom hh hconv hlsc x]

/-- Support function of `epi h⋆` at `(x, r)` with `0 < r` for `h` proper, convex, and lsc:
equals `⊤`. -/
theorem fenchelConjugate_erealIndicator_epigraph_fenchelConjugate_of_pos
    {h : E → EReal} (hh : IsProper h) (hconv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous h) (x : E) {r : ℝ} (hr : 0 < r) :
    fenchelConjugate (prodPairing (WeakDual.pairing ℝ E).flip).flip
        (erealIndicator {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) (x, r) = ⊤ := by
  have hform := fenchelConjugate_erealIndicator_epigraph_of_pos (WeakDual.pairing ℝ E)
    (isProper_fenchelConjugate_weakDual hh hconv hlsc) x hr
  have hpair : prodPairing (WeakDual.pairing ℝ E) =
      (prodPairing (WeakDual.pairing ℝ E).flip).flip := by
    rw [prodPairing_flip, LinearMap.flip_flip]
  rwa [hpair] at hform

end WeakDualEpigraphSupport

end EpigraphClosednessAndScaling

/-! ### Weak-$*$ epigraph addition and supremum theorems -/

section EpigraphAdditionAndSupremum

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private lemma epigraph_fenchelConjugate_add_superset {g h : E → EReal}
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ x, h x ≠ ⊥) :
    {p : WeakDual ℝ E × ℝ | fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ p.2} +
        {p : WeakDual ℝ E × ℝ | fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ p.2} ⊆
      {p : WeakDual ℝ E × ℝ | fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) p.1 ≤ p.2} := by
  rintro _ ⟨⟨φ₁, r₁⟩, h₁, ⟨φ₂, r₂⟩, h₂, rfl⟩
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, EReal.coe_add] at h₁ h₂ ⊢
  refine fenchelConjugate_le _ fun x ↦ ?_
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · simp [Pi.add_apply, hgx, EReal.top_add_of_ne_bot (hh_bot x)]
  rcases eq_or_ne (h x) ⊤ with hhx | hhx
  · simp [Pi.add_apply, hhx, EReal.add_top_of_ne_bot (hg_bot x)]
  have hgb := fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip hgx φ₁
  have hhb := fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip hhx φ₂
  have h1t : fenchelConjugate (WeakDual.pairing ℝ E).flip g φ₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r₁) h₁
  have h2t : fenchelConjugate (WeakDual.pairing ℝ E).flip h φ₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r₂) h₂
  have hy1 := le_toReal_add_toReal_fenchelConjugate (WeakDual.pairing ℝ E).flip hgx h1t
  have hy2 := le_toReal_add_toReal_fenchelConjugate (WeakDual.pairing ℝ E).flip hhx h2t
  have hr1 : (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ₁).toReal ≤ r₁ := by
    rwa [← EReal.coe_toReal h1t hgb, EReal.coe_le_coe_iff] at h₁
  have hr2 : (fenchelConjugate (WeakDual.pairing ℝ E).flip h φ₂).toReal ≤ r₂ := by
    rwa [← EReal.coe_toReal h2t hhb, EReal.coe_le_coe_iff] at h₂
  rw [Pi.add_apply, ← EReal.coe_toReal hgx (hg_bot x), ← EReal.coe_toReal hhx (hh_bot x),
    ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  simp only [LinearMap.flip_apply, WeakDual.pairing_apply_apply, add_apply] at hy1 hy2 ⊢
  linarith

private lemma iSup_le_add_iSup_of_pair_le {α β : Type*} (u : α → EReal) (v : β → EReal)
    {c : EReal} (huv : ∀ i j, u i + v j ≤ c) :
    (⨆ i, u i) + (⨆ j, v j) ≤ c := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  obtain ⟨i, hi⟩ := lt_iSup_iff.1 ha
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 hb
  exact (add_le_add hi.le hj.le).trans (huv i j)

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- **Weak-$*$ closure of epigraph sum:** for proper, lower semicontinuous functionals
`g, h : E → EReal` with convex real epigraphs meeting at some point `x₀` (`g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤`),
`epi (g + h)⋆ = closure (epi g⋆ + epi h⋆)` in `WeakDual ℝ E × ℝ`. -/
theorem epigraph_fenchelConjugate_add_eq_closure [LocallyConvexSpace ℝ E] {g h : E → EReal}
    (hg : IsProper g) (hgc : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgl : LowerSemicontinuous g)
    (hh : IsProper h) (hhc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hhl : LowerSemicontinuous h)
    (hdom : ∃ x₀ : E, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤) :
    {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) p.1 ≤ (p.2 : EReal)} =
      closure
        ({p : WeakDual ℝ E × ℝ |
            fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ (p.2 : EReal)} +
          {p : WeakDual ℝ E × ℝ |
            fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) := by
  let Eg := {p : WeakDual ℝ E × ℝ |
    fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ (p.2 : EReal)}
  let Eh := {p : WeakDual ℝ E × ℝ |
    fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}
  refine Subset.antisymm (fun ⟨w, r⟩ hw ↦ ?_)
    (closure_minimal (epigraph_fenchelConjugate_add_superset hg.ne_bot hh.ne_bot)
      (isClosed_epigraph_fenchelConjugate_weakDual (g + h)))
  by_contra hnot
  have hloc : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakDual.instLocallyConvexSpaceReal
  have hconv_sum : Convex ℝ (closure (Eg + Eh)) :=
    ((convex_epigraph_fenchelConjugate (WeakDual.pairing ℝ E).flip g).add
      (convex_epigraph_fenchelConjugate (WeakDual.pairing ℝ E).flip h)).closure
  obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed hconv_sum isClosed_closure hnot
  obtain ⟨a, p, hΦ⟩ := exists_eval_eq_weakDual_prod Φ
  obtain ⟨φ₀, hφ₀⟩ := exists_mem_dom_fenchelConjugate_weakDual hg hgc hgl
  obtain ⟨ψ₀, hψ₀⟩ := exists_mem_dom_fenchelConjugate_weakDual hh hhc hhl
  have hs₁ : (φ₀, (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ₀).toReal) ∈ Eg :=
    EReal.le_coe_toReal hφ₀
  have hs₂ : (ψ₀, (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ₀).toReal) ∈ Eh :=
    EReal.le_coe_toReal hψ₀
  have hp_nonneg : 0 ≤ p := by
    by_contra hp_neg; push Not at hp_neg
    set s₁ := (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ₀).toReal
    set s₂ := (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ₀).toReal
    set t : ℝ := max 0 (((φ₀ + ψ₀) a + p * (s₁ + s₂) - u + 1) / (-p))
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have hs₂t : (ψ₀, s₂ + t) ∈ Eh := by
      change fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ₀ ≤ ((s₂ + t : ℝ) : EReal)
      exact (EReal.le_coe_toReal hψ₀).trans (EReal.coe_le_coe_iff.2 (by linarith))
    have hmem_t : (φ₀ + ψ₀, s₁ + s₂ + t) ∈ Eg + Eh :=
      ⟨(φ₀, s₁), hs₁, (ψ₀, s₂ + t), hs₂t, Prod.ext rfl (by dsimp; ring)⟩
    have hsep := hgt _ (subset_closure hmem_t)
    rw [hΦ] at hsep
    have hdiv : ((φ₀ + ψ₀) a + p * (s₁ + s₂) - u + 1) ≤ t * (-p) :=
      (div_le_iff₀ (neg_pos.2 hp_neg)).1 (le_max_right _ _)
    have hmul : p * (s₁ + s₂ + t) = p * (s₁ + s₂) - t * (-p) := by ring
    linarith
  have hw_sep : w a + p * r < u := by simpa [hΦ] using hlt
  have hsum_sep : ∀ (φ : WeakDual ℝ E) (s₁ : ℝ) (ψ : WeakDual ℝ E) (s₂ : ℝ),
      fenchelConjugate (WeakDual.pairing ℝ E).flip g φ ≤ (s₁ : EReal) →
      fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ ≤ (s₂ : EReal) →
      u < (φ a + p * s₁) + (ψ a + p * s₂) := fun φ s₁ ψ s₂ hφ hψ ↦ by
    have hmem : (φ + ψ, s₁ + s₂) ∈ Eg + Eh := ⟨(φ, s₁), hφ, (ψ, s₂), hψ, Prod.ext rfl rfl⟩
    have hsep := hgt _ (subset_closure hmem)
    rw [hΦ, add_apply] at hsep
    linarith
  rcases eq_or_lt_of_le hp_nonneg with rfl | hp_pos
  · obtain ⟨x₀, hgx₀, hhx₀⟩ := hdom
    have hg_rec_ne_bot := hg.recessionFun_ne_bot (-a)
    have hh_rec_ne_bot := hh.recessionFun_ne_bot (-a)
    have hpair_le : ∀ (φ ψ : WeakDual ℝ E),
        fenchelConjugate (WeakDual.pairing ℝ E).flip g φ ≠ ⊤ →
        fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ ≠ ⊤ →
        (φ (-a) : EReal) + (ψ (-a) : EReal) ≤ ((-u : ℝ) : EReal) := fun φ ψ hφ hψ ↦ by
      have hsep := hsum_sep φ (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ).toReal
        ψ (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ).toReal
        (EReal.le_coe_toReal hφ) (EReal.le_coe_toReal hψ)
      simp only [zero_mul, add_zero, map_neg] at hsep ⊢
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    have hrec_le : recessionFun g (-a) + recessionFun h (-a) ≤ ((-u : ℝ) : EReal) := by
      rw [recessionFun_eq_sSup_weakDual hg hgc hgl (-a),
        recessionFun_eq_sSup_weakDual hh hhc hhl (-a), sSup_image', sSup_image']
      exact iSup_le_add_iSup_of_pair_le _ _ fun φ ψ ↦ hpair_le φ.val ψ.val φ.property ψ.property
    have hrec_g_top : recessionFun g (-a) ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top (-u)
        (top_le_iff.1 (by rwa [htop, EReal.top_add_of_ne_bot hh_rec_ne_bot] at hrec_le))
    have hrec_h_top : recessionFun h (-a) ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top (-u)
        (top_le_iff.1 (by rwa [htop, EReal.add_top_of_ne_bot hg_rec_ne_bot] at hrec_le))
    have hrec_real : (recessionFun g (-a)).toReal + (recessionFun h (-a)).toReal ≤ -u := by
      rwa [← EReal.coe_toReal hrec_g_top hg_rec_ne_bot,
        ← EReal.coe_toReal hrec_h_top hh_rec_ne_bot, ← EReal.coe_add, EReal.coe_le_coe_iff]
        at hrec_le
    simp only [zero_mul, add_zero] at hw_sep
    have huw : 0 < u - w a := sub_pos.2 hw_sep
    set C : ℝ := w x₀ - (g x₀).toReal - (h x₀).toReal
    set t : ℝ := max 1 ((r - C + 1) / (u - w a))
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hg_step : g (x₀ + t • (-a)) ≤
        (((g x₀).toReal + t * (recessionFun g (-a)).toReal : ℝ) : EReal) := by
      have h1 := hg.apply_add_le_add_recessionFun hgx₀ (d := t • (-a))
      rw [recessionFun_smul_of_pos ht_pos (-a),
        ← EReal.coe_toReal hgx₀ (hg.ne_bot x₀),
        ← EReal.coe_toReal hrec_g_top hg_rec_ne_bot,
        ← EReal.coe_mul, ← EReal.coe_add] at h1
      exact h1
    have hh_step : h (x₀ + t • (-a)) ≤
        (((h x₀).toReal + t * (recessionFun h (-a)).toReal : ℝ) : EReal) := by
      have h1 := hh.apply_add_le_add_recessionFun hhx₀ (d := t • (-a))
      rw [recessionFun_smul_of_pos ht_pos (-a),
        ← EReal.coe_toReal hhx₀ (hh.ne_bot x₀),
        ← EReal.coe_toReal hrec_h_top hh_rec_ne_bot,
        ← EReal.coe_mul, ← EReal.coe_add] at h1
      exact h1
    have hg_t_top : g (x₀ + t • (-a)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hg_step
    have hh_t_top : h (x₀ + t • (-a)) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hh_step
    have hgt_real : (g (x₀ + t • (-a))).toReal ≤
        (g x₀).toReal + t * (recessionFun g (-a)).toReal := by
      rwa [← EReal.coe_toReal hg_t_top (hg.ne_bot _), EReal.coe_le_coe_iff] at hg_step
    have hht_real : (h (x₀ + t • (-a))).toReal ≤
        (h x₀).toReal + t * (recessionFun h (-a)).toReal := by
      rwa [← EReal.coe_toReal hh_t_top (hh.ne_bot _), EReal.coe_le_coe_iff] at hh_step
    have hconj := (sub_le_fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h)
      (x₀ + t • (-a)) w).trans hw
    rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply, Pi.add_apply,
      ← EReal.coe_toReal hg_t_top (hg.ne_bot _), ← EReal.coe_toReal hh_t_top (hh.ne_bot _),
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      map_add, map_smul, map_neg, smul_eq_mul] at hconj
    have hdiv : r - C + 1 ≤ t * (u - w a) :=
      (div_le_iff₀ huw).1 (le_max_right 1 ((r - C + 1) / (u - w a)))
    nlinarith [mul_le_mul_of_nonneg_left hrec_real ht_pos.le]
  · set x : E := -(p⁻¹ • a)
    have heval (η : WeakDual ℝ E) : (WeakDual.pairing ℝ E).flip x η = -(p⁻¹ * η a) := by
      rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply, map_neg, map_smul, smul_eq_mul]
    have hpair_le : ∀ (φ ψ : WeakDual ℝ E),
        ((WeakDual.pairing ℝ E).flip x φ - fenchelConjugate (WeakDual.pairing ℝ E).flip g φ) +
          ((WeakDual.pairing ℝ E).flip x ψ - fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ) ≤
            ((-(u / p) : ℝ) : EReal) := fun φ ψ ↦ by
      rcases eq_or_ne (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ) ⊤ with hφ | hφ
      · simp [hφ]
      rcases eq_or_ne (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ) ⊤ with hψ | hψ
      · simp [hψ]
      have hgb := hg.fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip φ
      have hhb := hh.fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip ψ
      have hsep := hsum_sep φ (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ).toReal
        ψ (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ).toReal
        (EReal.le_coe_toReal hφ) (EReal.le_coe_toReal hψ)
      rw [← EReal.coe_toReal hφ hgb, ← EReal.coe_toReal hψ hhb, heval φ, heval ψ,
        ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hdiv := div_lt_div_of_pos_right hsep hp_pos
      have hcalc : (φ a + p * (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ).toReal +
            (ψ a + p * (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ).toReal)) / p =
          p⁻¹ * φ a + (fenchelConjugate (WeakDual.pairing ℝ E).flip g φ).toReal +
            (p⁻¹ * ψ a + (fenchelConjugate (WeakDual.pairing ℝ E).flip h ψ).toReal) := by
        field_simp [hp_pos.ne']
      linarith
    have hbi_g := fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq hgc hgl hg.ne_bot
    have hbi_h := fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq hhc hhl hh.ne_bot
    have hsum_le : g x + h x ≤ ((-(u / p) : ℝ) : EReal) := by
      conv_lhs => rw [← hbi_g, ← hbi_h]
      rw [fenchelConjugate_apply, fenchelConjugate_apply]
      refine iSup_le_add_iSup_of_pair_le _ _ fun φ ψ ↦ ?_
      simpa only [LinearMap.flip_apply, WeakDual.pairing_apply_apply]
        using hpair_le φ ψ
    have hgx_top : g x ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top (-(u / p))
        (top_le_iff.1 (by rwa [htop, EReal.top_add_of_ne_bot (hh.ne_bot x)] at hsum_le))
    have hhx_top : h x ≠ ⊤ := fun htop ↦
      EReal.coe_ne_top (-(u / p))
        (top_le_iff.1 (by rwa [htop, EReal.add_top_of_ne_bot (hg.ne_bot x)] at hsum_le))
    have hconj := (sub_le_fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) x w).trans hw
    rw [heval w, Pi.add_apply,
      ← EReal.coe_toReal hgx_top (hg.ne_bot x), ← EReal.coe_toReal hhx_top (hh.ne_bot x),
      ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj
    rw [← EReal.coe_toReal hgx_top (hg.ne_bot x), ← EReal.coe_toReal hhx_top (hh.ne_bot x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum_le
    have hdiv := div_lt_div_of_pos_right hw_sep hp_pos
    have hcalc : (w a + p * r) / p = p⁻¹ * w a + r := by field_simp [hp_pos.ne']
    linarith

/-- **Exactness of conjugate epigraph sum under local upper-boundedness:** when `g` and `h` never
take `⊥`, have convex real epigraphs, and satisfy Rockafellar's qualification at some `x₀`
(`g x₀ ≠ ⊤`, `h x₀ ≠ ⊤`, and `h` is bounded above on a neighborhood of `x₀`),
`epi (g + h)⋆ = epi g⋆ + epi h⋆` in `WeakDual ℝ E × ℝ`. -/
theorem epigraph_fenchelConjugate_add_eq_add_of_bddAbove_nhds {g h : E → EReal}
    (hgc : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hhc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ x, h x ≠ ⊥)
    (hqual : ∃ x₀ : E, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, h w ≤ M) :
    {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) p.1 ≤ (p.2 : EReal)} =
      {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ (p.2 : EReal)} +
        {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)} := by
  refine Subset.antisymm ?_ (epigraph_fenchelConjugate_add_superset hg_bot hh_bot)
  rintro ⟨φ, r⟩ hφ
  simp only [mem_ofPred_eq] at hφ
  have hφ_top : fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) φ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r) hφ
  obtain ⟨ψ, hsum, -⟩ :=
    exists_isExactInfimalConvAt_fenchelConjugate_add_weakDual_pairing hgc hhc hg_bot hh_bot
      hqual hφ_top
  obtain ⟨x₀, hgx₀, hhx₀, -, -⟩ := hqual
  have hgb := fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip hgx₀ ψ
  have hhb := fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip hhx₀ (φ - ψ)
  have hψ_top : fenchelConjugate (WeakDual.pairing ℝ E).flip g ψ ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.top_add_of_ne_bot hhb] at hsum; exact hφ_top hsum
  have hφψ_top : fenchelConjugate (WeakDual.pairing ℝ E).flip h (φ - ψ) ≠ ⊤ := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot hgb] at hsum; exact hφ_top hsum
  set r₁ := (fenchelConjugate (WeakDual.pairing ℝ E).flip g ψ).toReal
  set r₂ := r - r₁
  have hsum_le : r₁ + (fenchelConjugate (WeakDual.pairing ℝ E).flip h (φ - ψ)).toReal ≤ r := by
    have hle := hsum ▸ hφ
    rwa [← EReal.coe_toReal hψ_top hgb, ← EReal.coe_toReal hφψ_top hhb,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  refine ⟨(ψ, r₁), EReal.le_coe_toReal hψ_top, (φ - ψ, r₂), ?_,
    Prod.ext (add_sub_cancel ψ φ) (by dsimp; ring)⟩
  simp only [mem_ofPred_eq, r₂]
  rw [← EReal.coe_toReal hφψ_top hhb, EReal.coe_le_coe_iff]
  linarith

/-- **Exactness of conjugate epigraph sum when one summand is finite and continuous at a point in
the effective domain of the other.** -/
theorem epigraph_fenchelConjugate_add_eq_add_of_continuousAt {g h : E → EReal}
    (hgc : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hhc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ x, h x ≠ ⊥)
    {x₀ : E} (hgx₀ : g x₀ ≠ ⊤) (hhx₀ : h x₀ ≠ ⊤) (hcont : ContinuousAt h x₀) :
    {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip (g + h) p.1 ≤ (p.2 : EReal)} =
      {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ (p.2 : EReal)} +
        {p : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)} := by
  have hlt : h x₀ < (((h x₀).toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hhx₀ (hh_bot x₀)]
    exact EReal.coe_lt_coe_iff.2 (lt_add_one _)
  have hqual : ∃ z₀ : E, g z₀ ≠ ⊤ ∧ h z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, h w ≤ M :=
    ⟨x₀, hgx₀, hhx₀, (h x₀).toReal + 1,
      (hcont.eventually (isOpen_Iio.mem_nhds hlt)).mono fun _ hw ↦ hw.le⟩
  exact epigraph_fenchelConjugate_add_eq_add_of_bddAbove_nhds hgc hhc hg_bot hh_bot hqual

/-- Closedness of `epi g⋆ + epi h⋆` in `WeakDual ℝ E × ℝ` under Rockafellar's qualification. -/
theorem isClosed_epigraph_fenchelConjugate_add_of_bddAbove_nhds {g h : E → EReal}
    (hgc : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hhc : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2})
    (hg_bot : ∀ x, g x ≠ ⊥) (hh_bot : ∀ x, h x ≠ ⊥)
    (hqual : ∃ x₀ : E, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, h w ≤ M) :
    IsClosed ({p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip g p.1 ≤ (p.2 : EReal)} +
      {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip h p.1 ≤ (p.2 : EReal)}) := by
  rw [← epigraph_fenchelConjugate_add_eq_add_of_bddAbove_nhds hgc hhc hg_bot hh_bot hqual]
  exact isClosed_epigraph_fenchelConjugate_weakDual (g + h)

/-- **Weak-$*$ closed convex hull of epigraphs of a pointwise supremum:** for a family
`h : ι → E → EReal` of proper, lower semicontinuous functionals with convex real epigraphs whose
pointwise supremum `H x := ⨆ i, h i x` is proper,
`epi H⋆ = closure (convexHull ℝ (⋃ i, epi (h i)⋆))` in `WeakDual ℝ E × ℝ`. -/
theorem epigraph_fenchelConjugate_iSup_eq_closure_convexHull [LocallyConvexSpace ℝ E] {ι : Type*}
    {h : ι → E → EReal}
    (hh : ∀ i, IsProper (h i)) (hhc : ∀ i, Convex ℝ {p : E × ℝ | h i p.1 ≤ p.2})
    (hhl : ∀ i, LowerSemicontinuous (h i))
    (hH : IsProper (fun x : E ↦ ⨆ i : ι, h i x)) :
    {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip (fun x ↦ ⨆ i : ι, h i x) p.1 ≤ (p.2 : EReal)} =
      closure (convexHull ℝ (⋃ i : ι, {p : WeakDual ℝ E × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) p.1 ≤ (p.2 : EReal)})) := by
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    obtain ⟨x₀, _⟩ := hH.exists_ne_top
    have hbot : (⨆ i : ι, h i x₀) = ⊥ := iSup_of_empty _
    exact hH.ne_bot x₀ hbot
  obtain ⟨i₀⟩ := hne
  refine Subset.antisymm (fun ⟨w, r⟩ hw ↦ ?_) (closure_minimal (convexHull_min (iUnion_subset
    fun i p hp ↦ ?_) (convex_epigraph_fenchelConjugate (WeakDual.pairing ℝ E).flip _))
    (isClosed_epigraph_fenchelConjugate_weakDual _))
  · by_contra hnot
    have hloc : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakDual.instLocallyConvexSpaceReal
    obtain ⟨Φ, u, hlt, hgt⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _).closure isClosed_closure hnot
    obtain ⟨a, p, hΦ⟩ := exists_eval_eq_weakDual_prod Φ
    obtain ⟨φ₀, hφ₀⟩ := exists_mem_dom_fenchelConjugate_weakDual (hh i₀) (hhc i₀) (hhl i₀)
    have hp_nonneg : 0 ≤ p := by
      by_contra hp_neg; push Not at hp_neg
      set s₀ := (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i₀) φ₀).toReal
      set t : ℝ := max 0 ((φ₀ a + p * s₀ - u + 1) / (-p))
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      have hmem_t : (φ₀, s₀ + t) ∈ ⋃ i : ι, {q : WeakDual ℝ E × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) q.1 ≤ (q.2 : EReal)} := by
        refine mem_iUnion.2 ⟨i₀, ?_⟩
        change fenchelConjugate (WeakDual.pairing ℝ E).flip (h i₀) φ₀ ≤ ((s₀ + t : ℝ) : EReal)
        exact (EReal.le_coe_toReal hφ₀).trans (EReal.coe_le_coe_iff.2 (by linarith))
      have hsep := hgt _ (subset_closure (subset_convexHull ℝ _ hmem_t))
      rw [hΦ] at hsep
      have hdiv : (φ₀ a + p * s₀ - u + 1) ≤ t * (-p) :=
        (div_le_iff₀ (neg_pos.2 hp_neg)).1 (le_max_right _ _)
      have hmul : p * (s₀ + t) = p * s₀ - t * (-p) := by ring
      linarith
    have hw_sep : w a + p * r < u := by simpa [hΦ] using hlt
    rcases eq_or_lt_of_le hp_nonneg with rfl | hp_pos
    · obtain ⟨x₀, hx₀⟩ := hH.exists_ne_top
      have hi_top (i : ι) : h i x₀ ≠ ⊤ := ne_top_of_le_ne_top hx₀ (le_iSup (fun j ↦ h j x₀) i)
      have hi_rec (i : ι) : recessionFun (h i) (-a) ≤ ((-u : ℝ) : EReal) := by
        rw [recessionFun_eq_sSup_weakDual (hh i) (hhc i) (hhl i) (-a)]
        refine sSup_le ?_
        rintro _ ⟨φ, hφ, rfl⟩
        have hmem : (φ, (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) φ).toReal) ∈
            ⋃ j : ι, {q : WeakDual ℝ E × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ E).flip (h j) q.1 ≤ (q.2 : EReal)} := by
          exact mem_iUnion.2 ⟨i, EReal.le_coe_toReal hφ⟩
        have hsep := hgt _ (subset_closure (subset_convexHull ℝ _ hmem))
        simp only [hΦ, zero_mul, add_zero] at hsep
        dsimp only; rw [map_neg, EReal.coe_le_coe_iff]; linarith
      simp only [zero_mul, add_zero] at hw_sep
      have huw : 0 < u - w a := sub_pos.2 hw_sep
      set C : ℝ := w x₀ - (⨆ j : ι, h j x₀).toReal
      set t : ℝ := max 1 ((r - C + 1) / (u - w a))
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hH_step : (⨆ i : ι, h i (x₀ + t • (-a))) ≤
          (((⨆ i : ι, h i x₀).toReal + t * (-u) : ℝ) : EReal) := by
        refine iSup_le fun i ↦ ?_
        have hstep := (hh i).apply_add_le_add_recessionFun (hi_top i) (d := t • (-a))
        rw [recessionFun_smul_of_pos ht_pos (-a)] at hstep
        refine hstep.trans ?_
        rw [EReal.coe_add, EReal.coe_mul]
        exact add_le_add ((le_iSup (fun j ↦ h j x₀) i).trans (EReal.le_coe_toReal hx₀))
          (mul_le_mul_of_nonneg_left (hi_rec i) (EReal.coe_nonneg.2 ht_pos.le))
      have hH_t_top : (⨆ i : ι, h i (x₀ + t • (-a))) ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top _) hH_step
      have hH_t_bot : (⨆ i : ι, h i (x₀ + t • (-a))) ≠ ⊥ := hH.ne_bot _
      have hconj := (sub_le_fenchelConjugate (WeakDual.pairing ℝ E).flip
        (fun x ↦ ⨆ i : ι, h i x) (x₀ + t • (-a)) w).trans hw
      rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply,
        ← EReal.coe_toReal hH_t_top hH_t_bot, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hconj
      have hstep_real : (⨆ i : ι, h i (x₀ + t • (-a))).toReal ≤
          (⨆ i : ι, h i x₀).toReal + t * (-u) := by
        rwa [← EReal.coe_toReal hH_t_top hH_t_bot, EReal.coe_le_coe_iff] at hH_step
      rw [map_add, map_smul, map_neg, smul_eq_mul] at hconj
      have hdiv : r - C + 1 ≤ t * (u - w a) :=
        (div_le_iff₀ huw).1 (le_max_right 1 ((r - C + 1) / (u - w a)))
      nlinarith
    · set x : E := -(p⁻¹ • a)
      have heval (η : WeakDual ℝ E) : (WeakDual.pairing ℝ E).flip x η = -(p⁻¹ * η a) := by
        rw [LinearMap.flip_apply, WeakDual.pairing_apply_apply, map_neg, map_smul, smul_eq_mul]
      have hH_le : (⨆ i : ι, h i x) ≤ ((-(u / p) : ℝ) : EReal) := by
        refine iSup_le fun i ↦ ?_
        have hbi := fenchelConjugate_flip_fenchelConjugate_weakDual_pairing_eq
          (hhc i) (hhl i) (hh i).ne_bot
        rw [← hbi, fenchelConjugate_apply]
        refine iSup_le fun φ ↦ ?_
        rcases eq_or_ne (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) φ) ⊤ with hφ | hφ
        · simp [hφ]
        have hgb := (hh i).fenchelConjugate_ne_bot (WeakDual.pairing ℝ E).flip φ
        have hmem : (φ, (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) φ).toReal) ∈
            ⋃ j : ι, {q : WeakDual ℝ E × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ E).flip (h j) q.1 ≤ (q.2 : EReal)} :=
          mem_iUnion.2 ⟨i, EReal.le_coe_toReal hφ⟩
        have hsep := hgt _ (subset_closure (subset_convexHull ℝ _ hmem))
        rw [hΦ] at hsep
        rw [← LinearMap.flip_apply, heval φ,
          ← EReal.coe_toReal hφ hgb, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hdiv := div_lt_div_of_pos_right hsep hp_pos
        have hcalc : (φ a + p * (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) φ).toReal) / p =
            p⁻¹ * φ a + (fenchelConjugate (WeakDual.pairing ℝ E).flip (h i) φ).toReal := by
          field_simp [hp_pos.ne']
        linarith
      have hH_top : (⨆ i : ι, h i x) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hH_le
      have hH_bot : (⨆ i : ι, h i x) ≠ ⊥ := hH.ne_bot x
      have hconj := (sub_le_fenchelConjugate (WeakDual.pairing ℝ E).flip
        (fun z ↦ ⨆ i : ι, h i z) x w).trans hw
      rw [heval w, ← EReal.coe_toReal hH_top hH_bot, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hconj
      rw [← EReal.coe_toReal hH_top hH_bot, EReal.coe_le_coe_iff] at hH_le
      have hdiv := div_lt_div_of_pos_right hw_sep hp_pos
      have hcalc : (w a + p * r) / p = p⁻¹ * w a + r := by field_simp [hp_pos.ne']
      linarith
  · simp only [mem_ofPred_eq] at hp ⊢
    exact (fenchelConjugate_antitone _ (fun x ↦ le_iSup (fun j ↦ h j x) i) p.1).trans hp

end EpigraphAdditionAndSupremum

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `ℝ`: `g = erealIndicator (Ici 0)` and `h x = x^2` satisfy exact epigraph
addition `epi (g + h)⋆ = epi g⋆ + epi h⋆` and sublevel recession identity. -/
theorem exists_weakDual_epigraph_add_closed_eq :
    ∃ (g h : ℝ → EReal),
      IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsProper h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧ LowerSemicontinuous h ∧
      {p : WeakDual ℝ ℝ × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ ℝ).flip (g + h) p.1 ≤ (p.2 : EReal)} =
        {p : WeakDual ℝ ℝ × ℝ |
            fenchelConjugate (WeakDual.pairing ℝ ℝ).flip g p.1 ≤ (p.2 : EReal)} +
          {p : WeakDual ℝ ℝ × ℝ |
            fenchelConjugate (WeakDual.pairing ℝ ℝ).flip h p.1 ≤ (p.2 : EReal)} ∧
      (Set.recessionCone ℝ {x : ℝ | g x ≤ (0 : EReal)} : Set ℝ) =
        {d : ℝ | recessionFun g d ≤ 0} := by
  let g : ℝ → EReal := erealIndicator (Ici (0 : ℝ))
  let h : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  have hg_prop : IsProper g := isProper_erealIndicator_iff.2 ⟨0, le_rfl⟩
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_Ici 0)
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_erealIndicator_iff.2 isClosed_Ici
  have hh_prop : IsProper h := isProper_coe (fun x : ℝ ↦ x ^ 2)
  have hh_sq_conv : ConvexOn ℝ univ (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} := by
    have heq : {p : ℝ × ℝ | h p.1 ≤ p.2} =
        {p : ℝ × ℝ | (if p.1 ∈ (univ : Set ℝ) then (p.1 ^ 2 : EReal) else ⊤) ≤ p.2} := by
      ext p; simp [h]
    rw [heq]; exact convexOn_iff_convex_epigraph_ite.1 hh_sq_conv
  have hh_lsc : LowerSemicontinuous h :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous
  have hh_cont : ContinuousAt h 0 :=
    (continuous_coe_real_ereal.comp (continuous_pow 2)).continuousAt
  refine ⟨g, h, hg_prop, hg_conv, hg_lsc, hh_prop, hh_conv, hh_lsc,
    epigraph_fenchelConjugate_add_eq_add_of_continuousAt hg_conv hh_conv hg_prop.ne_bot
      hh_prop.ne_bot (x₀ := 0) (by simp [g]) (by simp [h]) hh_cont,
    recessionCone_sublevel_eq hg_prop hg_conv hg_lsc ⟨0, by simp [g]⟩⟩

/-- Sharpness witness on `ℝ × ℝ`: `g = erealIndicator {(x, 0)}` and `h = erealIndicator {(x, 1)}`
have disjoint effective domains (`g + h ≡ ⊤`) and satisfy
`epi (g + h)⋆ = univ ≠ closure (epi g⋆ + epi h⋆)`. -/
theorem exists_weakDual_epigraph_add_not_eq_closure_of_disjoint_dom :
    ∃ (g h : (ℝ × ℝ) → EReal),
      IsProper g ∧ Convex ℝ {p : (ℝ × ℝ) × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsProper h ∧ Convex ℝ {p : (ℝ × ℝ) × ℝ | h p.1 ≤ p.2} ∧ LowerSemicontinuous h ∧
      {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
          fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip (g + h) p.1 ≤ (p.2 : EReal)} ≠
        closure
          ({p : WeakDual ℝ (ℝ × ℝ) × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip g p.1 ≤ (p.2 : EReal)} +
            {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip h p.1 ≤ (p.2 : EReal)}) := by
  let S₁ : Set (ℝ × ℝ) := {p | p.2 = 0}
  let S₂ : Set (ℝ × ℝ) := {p | p.2 = 1}
  let g : (ℝ × ℝ) → EReal := erealIndicator S₁
  let h : (ℝ × ℝ) → EReal := erealIndicator S₂
  have hS₁_conv : Convex ℝ S₁ := by
    intro a ha b hb u v _ _ _
    simp only [S₁, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, mul_zero, mul_zero, add_zero]
  have hS₂_conv : Convex ℝ S₂ := by
    intro a ha b hb u v _ _ huv
    simp only [S₂, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at ha hb ⊢
    linear_combination u * ha + v * hb + huv
  have hS₁_cl : IsClosed S₁ := isClosed_eq continuous_snd continuous_const
  have hS₂_cl : IsClosed S₂ := isClosed_eq continuous_snd continuous_const
  refine ⟨g, h, isProper_erealIndicator_iff.2 ⟨(0, 0), rfl⟩,
    convex_epigraph_erealIndicator_iff.2 hS₁_conv, lowerSemicontinuous_erealIndicator_iff.2 hS₁_cl,
    isProper_erealIndicator_iff.2 ⟨(0, 1), rfl⟩,
    convex_epigraph_erealIndicator_iff.2 hS₂_conv, lowerSemicontinuous_erealIndicator_iff.2 hS₂_cl,
    fun heq ↦ ?_⟩
  have hgh : g + h = ⊤ := funext fun p ↦ by
    by_cases h1 : p.2 = 0
    · have h2 : p.2 ≠ 1 := by linarith
      simp [g, h, S₁, S₂, h1]
    · simp [g, h, S₁, h1]
  let φ₀ : WeakDual ℝ (ℝ × ℝ) := StrongDual.toWeakDual (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hmem_lhs : (φ₀, (0 : ℝ)) ∈ {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
      fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip (g + h) p.1 ≤ (p.2 : EReal)} := by
    simp [hgh]
  rw [heq] at hmem_lhs
  have hclosed_sub : IsClosed {q : WeakDual ℝ (ℝ × ℝ) × ℝ | q.1 (1, 0) = 0} :=
    isClosed_eq (WeakDual.continuous_eval (𝕜 := ℝ) continuous_fst (1, 0)) continuous_const
  have hsub : {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip g p.1 ≤ (p.2 : EReal)} +
      {p : WeakDual ℝ (ℝ × ℝ) × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip h p.1 ≤ (p.2 : EReal)} ⊆
      {q : WeakDual ℝ (ℝ × ℝ) × ℝ | q.1 (1, 0) = 0} := by
    rintro _ ⟨⟨φ₁, r₁⟩, hφ₁, ⟨φ₂, r₂⟩, hφ₂, rfl⟩
    simp only [mem_ofPred_eq] at hφ₁ hφ₂ ⊢
    have h1 : φ₁ (1, 0) = 0 := by
      by_contra hne
      have ht : fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip g φ₁ = ⊤ :=
        top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ by
          set t : ℝ := (z + 1) / φ₁ (1, 0)
          have hsub := sub_le_fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip g (t, 0) φ₁
          simp only [g, erealIndicator_of_mem (show (t, (0 : ℝ)) ∈ S₁ from rfl), sub_zero,
            LinearMap.flip_apply, WeakDual.pairing_apply_apply] at hsub
          have hmul : φ₁ (t, 0) = t * φ₁ (1, 0) := by
            rw [show ((t, (0 : ℝ)) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) by simp,
              map_smul, smul_eq_mul]
          rw [hmul, div_mul_cancel₀ _ hne] at hsub
          exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hsub)
      exact EReal.coe_ne_top r₁ (top_le_iff.1 (ht ▸ hφ₁))
    have h2 : φ₂ (1, 0) = 0 := by
      by_contra hne
      have ht : fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip h φ₂ = ⊤ :=
        top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ by
          set t : ℝ := (z + 1 - φ₂ (0, 1)) / φ₂ (1, 0)
          have hsub := sub_le_fenchelConjugate (WeakDual.pairing ℝ (ℝ × ℝ)).flip h (t, 1) φ₂
          simp only [h, erealIndicator_of_mem (show (t, (1 : ℝ)) ∈ S₂ from rfl), sub_zero,
            LinearMap.flip_apply, WeakDual.pairing_apply_apply] at hsub
          have hmul : φ₂ (t, 1) = t * φ₂ (1, 0) + φ₂ (0, 1) := by
            rw [show ((t, (1 : ℝ)) : ℝ × ℝ) = t • ((1 : ℝ), (0 : ℝ)) + (0, 1) by simp,
              map_add, map_smul, smul_eq_mul]
          rw [hmul, div_mul_cancel₀ _ hne] at hsub
          exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hsub)
      exact EReal.coe_ne_top r₂ (top_le_iff.1 (ht ▸ hφ₂))
    simp [add_apply, h1, h2]
  have hmem := (closure_minimal hsub hclosed_sub) hmem_lhs
  simp [φ₀] at hmem

/-- Sharpness witness on `ℝ`: `g(x) = -√x` on `[0, ∞)` (else `⊤`) and `erealIndicator (Iic 0)`
are proper, convex, and lower semicontinuous with `0 ∈ dom g ∩ dom h`, yet `epi g⋆ + epi h⋆` fails
to be weak-$*$ × `ℝ` closed (`(0, 0) ∈ closure (epi g⋆ + epi h⋆) \ (epi g⋆ + epi h⋆)`). -/
theorem exists_weakDual_epigraph_add_not_isClosed_without_qual :
    ∃ (g h : ℝ → EReal),
      IsProper g ∧ Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsProper h ∧ Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} ∧ LowerSemicontinuous h ∧
      (∃ x₀ : ℝ, g x₀ ≠ ⊤ ∧ h x₀ ≠ ⊤) ∧
      ¬ IsClosed
          ({p : WeakDual ℝ ℝ × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ ℝ).flip g p.1 ≤ (p.2 : EReal)} +
            {p : WeakDual ℝ ℝ × ℝ |
              fenchelConjugate (WeakDual.pairing ℝ ℝ).flip h p.1 ≤ (p.2 : EReal)}) := by
  let g : ℝ → EReal := fun x ↦ if x ∈ Ici (0 : ℝ) then ((-Real.sqrt x : ℝ) : EReal) else ⊤
  let h : ℝ → EReal := erealIndicator (Iic (0 : ℝ))
  have hg_prop : IsProper g := isProper_ite (s := Ici (0 : ℝ)) ⟨0, le_rfl⟩ (fun x ↦ -Real.sqrt x)
  have hg_conv : Convex ℝ {p : ℝ × ℝ | g p.1 ≤ p.2} := by
    refine (convexOn_iff_convex_epigraph_ite (Ω := Ici (0 : ℝ)) (u := fun x : ℝ ↦ -Real.sqrt x)).1
      ⟨convex_Ici (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [mem_Ici, smul_eq_mul] at hx hy ⊢
    have h1 := add_nonneg (mul_nonneg ha (Real.sqrt_nonneg x)) (mul_nonneg hb (Real.sqrt_nonneg y))
    have hsq : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 ≤ a * x + b * y := by
      have hd := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (Real.sqrt x - Real.sqrt y))
      calc (a * Real.sqrt x + b * Real.sqrt y) ^ 2
          = (a + b) * (a * Real.sqrt x ^ 2 + b * Real.sqrt y ^ 2) -
              a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
        _ ≤ 1 * (a * x + b * y) - 0 := by rw [hab, Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith
        _ = a * x + b * y := by ring
    linarith [(Real.le_sqrt h1 (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))).2 hsq]
  have hg_lsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]; intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · simp [isClosed_univ]
    rcases eq_or_ne y ⊥ with rfl | hy_bot
    · convert isClosed_empty; ext x; simp [g]; split_ifs <;> simp
    lift y to ℝ using ⟨hy_top, hy_bot⟩
    have hpre : g ⁻¹' Iic (y : EReal) = Ici 0 ∩ {x : ℝ | -Real.sqrt x ≤ y} := by
      ext x; simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Ici, mem_ofPred_eq, g]
      by_cases hx : 0 ≤ x
      · rw [ite_eq_left hx, EReal.coe_le_coe_iff]; exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · simp [hx]
    exact hpre ▸ isClosed_Ici.inter (isClosed_le Real.continuous_sqrt.neg continuous_const)
  have hh_prop : IsProper h := isProper_erealIndicator_iff.2 ⟨0, le_rfl⟩
  have hh_conv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 (convex_Iic 0)
  have hh_lsc : LowerSemicontinuous h := lowerSemicontinuous_erealIndicator_iff.2 isClosed_Iic
  have hg0 : g 0 ≠ ⊤ := by simp [g]
  refine ⟨g, h, hg_prop, hg_conv, hg_lsc, hh_prop, hh_conv, hh_lsc,
    ⟨0, hg0, by simp [h]⟩, fun hcl ↦ ?_⟩
  have heq := epigraph_fenchelConjugate_add_eq_closure hg_prop hg_conv hg_lsc
    hh_prop hh_conv hh_lsc ⟨0, hg0, by simp [h]⟩
  rw [hcl.closure_eq] at heq
  have hzero_mem : ((0 : WeakDual ℝ ℝ), (0 : ℝ)) ∈
      {p : WeakDual ℝ ℝ × ℝ |
        fenchelConjugate (WeakDual.pairing ℝ ℝ).flip (g + h) p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq]
    refine fenchelConjugate_le _ fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hgx : g x = ⊤ := ite_eq_right (not_le.2 hx)
      rw [Pi.add_apply, hgx, EReal.top_add_of_ne_bot (erealIndicator_ne_bot _ _), EReal.sub_top]
      exact bot_le
    · have hh0 : h 0 = 0 := erealIndicator_of_mem (mem_Iic.2 le_rfl)
      rw [Pi.add_apply, hh0]; simp [g]
    · rw [Pi.add_apply, show h x = erealIndicator (Iic 0) x from rfl,
        erealIndicator_of_notMem (not_le.2 hx),
        EReal.add_top_of_ne_bot (hg_prop.ne_bot x), EReal.sub_top]
      exact bot_le
  rw [heq] at hzero_mem
  rcases Set.mem_add.1 hzero_mem with ⟨⟨φ₁, r₁⟩, hφ₁, ⟨φ₂, r₂⟩, hφ₂, hsum⟩
  simp only [mem_ofPred_eq, Prod.mk_add_mk, Prod.mk.injEq] at hφ₁ hφ₂ hsum
  obtain ⟨hφ_sum, hr_sum⟩ := hsum
  have hc₁ : φ₁ 1 < 0 := by
    by_contra hnn; push Not at hnn
    have ht : fenchelConjugate (WeakDual.pairing ℝ ℝ).flip g φ₁ = ⊤ :=
      top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun z _ ↦ by
        set t : ℝ := (max z 0 + 1) ^ 2
        have ht_nn : 0 ≤ t := sq_nonneg _
        have hsub := sub_le_fenchelConjugate (WeakDual.pairing ℝ ℝ).flip g t φ₁
        have hgt : g t = ((-Real.sqrt t : ℝ) : EReal) := ite_eq_left ht_nn
        rw [hgt, LinearMap.flip_apply, WeakDual.pairing_apply_apply, ← EReal.coe_sub] at hsub
        have hmul : φ₁ t = t * φ₁ 1 := by simpa [smul_eq_mul] using map_smul φ₁ t (1 : ℝ)
        have hsqrt : Real.sqrt t = max z 0 + 1 := Real.sqrt_sq (by positivity)
        rw [hmul, hsqrt] at hsub
        exact (EReal.coe_le_coe_iff.2 (by nlinarith [le_max_left z 0])).trans hsub)
    exact EReal.coe_ne_top r₁ (top_le_iff.1 (ht ▸ hφ₁))
  have hr₁_pos : 0 < r₁ := by
    have htest := (sub_le_fenchelConjugate (WeakDual.pairing ℝ ℝ).flip g
      ((-(2 * φ₁ 1))⁻¹ ^ 2) φ₁).trans hφ₁
    have hgt : g ((-(2 * φ₁ 1))⁻¹ ^ 2) = ((-Real.sqrt ((-(2 * φ₁ 1))⁻¹ ^ 2) : ℝ) : EReal) :=
      ite_eq_left (sq_nonneg _)
    rw [hgt, LinearMap.flip_apply, WeakDual.pairing_apply_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at htest
    have hmul : φ₁ ((-(2 * φ₁ 1))⁻¹ ^ 2) = (-(2 * φ₁ 1))⁻¹ ^ 2 * φ₁ 1 := by
      simpa only [smul_eq_mul, mul_one] using map_smul φ₁ ((-(2 * φ₁ 1))⁻¹ ^ 2) (1 : ℝ)
    have hsqrt : Real.sqrt ((-(2 * φ₁ 1))⁻¹ ^ 2) = (-(2 * φ₁ 1))⁻¹ :=
      Real.sqrt_sq (inv_nonneg.2 (by linarith))
    rw [hmul, hsqrt] at htest
    have hcalc : (-(2 * φ₁ 1))⁻¹ ^ 2 * φ₁ 1 - -(-(2 * φ₁ 1))⁻¹ = -(4 * φ₁ 1)⁻¹ := by
      field_simp [hc₁.ne]; ring
    rw [hcalc] at htest
    have hpos : 0 < -(4 * φ₁ 1)⁻¹ := neg_pos.2 (inv_neg_iff.2 (by linarith))
    linarith
  have hr₂_nn : 0 ≤ r₂ := by
    have h0 := (sub_le_fenchelConjugate (WeakDual.pairing ℝ ℝ).flip h 0 φ₂).trans hφ₂
    simp only [h, erealIndicator_of_mem (mem_Iic.2 (le_refl (0 : ℝ))), map_zero] at h0
    simpa using h0
  linarith

end Witnesses

end TauCeti
