module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed Halfspace Polyhedra and Finite Polyhedral Unions

Foundational theory of not-necessarily closed convex polyhedra cut out by finitely many
non-strict and strict continuous affine inequalities over a real topological vector space,
extending `TauCeti.IsConvexPolyhedron`:

- **Mixed halfspace polyhedra (`Convex.IsMixedPolyhedron`)**: solution sets
  `{x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)}` for finite families of continuous affine
  functionals, closed under finite intersections and continuous affine preimages.
- **Closures and parameter slices**: nonempty mixed polyhedra close by relaxing `< 0` to `≤ 0`
  (`Convex.IsMixedPolyhedron.closure_eq_of_nonempty`), yielding closed convex polyhedra and
  commuting with nonempty product slices (`Convex.IsMixedPolyhedron.closure_slice_eq_of_nonempty`).
- **Finite polyhedral unions (`Convex.IsPolyhedralUnion`)**: finite unions of mixed halfspace
  polyhedra form a Boolean algebra closed under continuous affine preimages.
- **Concrete witnesses**: a planar open-closed wedge `Convex.openClosedWedge` and non-polyhedrality
  of the Euclidean open and closed unit disks in `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Convex.IsMixedPolyhedron`, `Convex.isMixedPolyhedron_def`, `Convex.isMixedPolyhedron_iff`,
  `Convex.isMixedPolyhedron_setOf_forall`, `Convex.IsMixedPolyhedron.of_isConvexPolyhedron`,
  `Convex.isMixedPolyhedron_univ`, `Convex.isMixedPolyhedron_empty`,
  `Convex.isMixedPolyhedron_setOf_le`, `Convex.isMixedPolyhedron_setOf_lt`,
  `Convex.IsMixedPolyhedron.convex`, `Convex.IsMixedPolyhedron.inter`,
  `Convex.isMixedPolyhedron_iInter`, `Convex.IsMixedPolyhedron.preimage`.
- `Convex.IsMixedPolyhedron.closure_eq_of_nonempty`,
  `Convex.IsMixedPolyhedron.closure_eq_of_interior_nonempty`,
  `Convex.IsMixedPolyhedron.isConvexPolyhedron_closure`,
  `Convex.IsMixedPolyhedron.closure_slice_eq_of_nonempty`.
- `Convex.IsPolyhedralUnion`, `Convex.isPolyhedralUnion_def`, `Convex.isPolyhedralUnion_iff`,
  `Convex.isPolyhedralUnion_iUnion`, `Convex.IsMixedPolyhedron.isPolyhedralUnion`,
  `Convex.IsPolyhedralUnion.of_isConvexPolyhedron`, `Convex.isPolyhedralUnion_empty`,
  `Convex.isPolyhedralUnion_univ`, `Convex.IsPolyhedralUnion.union`,
  `Convex.IsPolyhedralUnion.inter`, `Convex.isPolyhedralUnion_iInter`,
  `Convex.IsMixedPolyhedron.compl_isPolyhedralUnion`, `Convex.IsPolyhedralUnion.compl`,
  `Convex.IsPolyhedralUnion.preimage`.
- `Convex.openClosedWedge`, `Convex.closure_openClosedWedge`,
  `Convex.not_isConvexPolyhedron_closedBall_euclideanFinTwo`,
  `Convex.not_isMixedPolyhedron_ball_euclideanFinTwo`,
  `Convex.not_isPolyhedralUnion_ball_euclideanFinTwo`.

## References

* Forrest Laine, *Mathematical Program Networks*, arXiv:2404.03767 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Mixed halfspace polyhedra -/

section Basic

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {s t : Set E}

/-- A *mixed halfspace polyhedron* in a real topological vector space is the solution set of
finitely many non-strict continuous affine inequalities `g i x ≤ 0` and finitely many strict
continuous affine inequalities `h j x < 0`. -/
def IsMixedPolyhedron (s : Set E) : Prop :=
  ∃ (m k : ℕ) (g : Fin m → (E →ᴬ[ℝ] ℝ)) (h : Fin k → (E →ᴬ[ℝ] ℝ)),
    s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)}

/-- Definitional equality unfolding `Convex.IsMixedPolyhedron`. -/
theorem isMixedPolyhedron_def (s : Set E) :
    IsMixedPolyhedron s =
      (∃ (m k : ℕ) (g : Fin m → (E →ᴬ[ℝ] ℝ)) (h : Fin k → (E →ᴬ[ℝ] ℝ)),
        s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)}) := rfl

/-- Characterization of `Convex.IsMixedPolyhedron` via finite `Fin`-indexed families. -/
theorem isMixedPolyhedron_iff :
    IsMixedPolyhedron s ↔
      ∃ (m k : ℕ) (g : Fin m → (E →ᴬ[ℝ] ℝ)) (h : Fin k → (E →ᴬ[ℝ] ℝ)),
        s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)} := Iff.rfl

/-- The solution set of arbitrary finite families of non-strict and strict continuous affine
inequalities is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_setOf_forall {ι κ : Type*} [Finite ι] [Finite κ]
    (g : ι → (E →ᴬ[ℝ] ℝ)) (h : κ → (E →ᴬ[ℝ] ℝ)) :
    IsMixedPolyhedron {x : E | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)} := by
  obtain ⟨m, ⟨e₁⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨k, ⟨e₂⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨m, k, g ∘ e₁.symm, h ∘ e₂.symm,
    by simp [e₁.symm.forall_congr_left, e₂.symm.forall_congr_left]⟩

/-- Every closed convex polyhedron (`TauCeti.IsConvexPolyhedron`) is a mixed halfspace
polyhedron. -/
theorem IsMixedPolyhedron.of_isConvexPolyhedron
    (hs : TauCeti.IsConvexPolyhedron s) : IsMixedPolyhedron s := by
  rw [TauCeti.isConvexPolyhedron_iff] at hs
  obtain ⟨m, g, rfl⟩ := hs
  exact ⟨m, 0, g, Fin.elim0, by ext x; simp⟩

/-- The whole space `Set.univ` is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_univ : IsMixedPolyhedron (univ : Set E) :=
  IsMixedPolyhedron.of_isConvexPolyhedron TauCeti.isConvexPolyhedron_univ

/-- The empty set `∅` is a mixed halfspace polyhedron, cut out by `1 ≤ 0`. -/
theorem isMixedPolyhedron_empty : IsMixedPolyhedron (∅ : Set E) :=
  ⟨1, 0, fun _ ↦ ContinuousAffineMap.const ℝ E 1, Fin.elim0, by ext x; simp⟩

/-- A single closed affine halfspace `{x | g x ≤ 0}` is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_setOf_le (g : E →ᴬ[ℝ] ℝ) :
    IsMixedPolyhedron {x : E | g x ≤ 0} :=
  IsMixedPolyhedron.of_isConvexPolyhedron (TauCeti.isConvexPolyhedron_setOf_le g)

/-- A single open affine halfspace `{x | h x < 0}` is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_setOf_lt (h : E →ᴬ[ℝ] ℝ) :
    IsMixedPolyhedron {x : E | h x < 0} :=
  ⟨0, 1, Fin.elim0, fun _ ↦ h, by ext x; simp⟩

/-- Every mixed halfspace polyhedron is convex. -/
theorem IsMixedPolyhedron.convex (hs : IsMixedPolyhedron s) : Convex ℝ s := by
  obtain ⟨m, k, g, h, rfl⟩ := hs
  have heq : {x : E | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)} =
      (⋂ i, {x : E | g i x ≤ 0}) ∩ (⋂ j, {x : E | h j x < 0}) := by
    ext x; simp
  rw [heq]
  exact Convex.inter
    (convex_iInter fun i ↦ (convex_Iic 0).affine_preimage (g i).toAffineMap)
    (convex_iInter fun j ↦ (convex_Iio 0).affine_preimage (h j).toAffineMap)

/-- The intersection of two mixed halfspace polyhedra is a mixed halfspace polyhedron. -/
theorem IsMixedPolyhedron.inter (hs : IsMixedPolyhedron s) (ht : IsMixedPolyhedron t) :
    IsMixedPolyhedron (s ∩ t) := by
  obtain ⟨m₁, k₁, g₁, h₁, rfl⟩ := hs
  obtain ⟨m₂, k₂, g₂, h₂, rfl⟩ := ht
  have heq : {x : E | (∀ i, g₁ i x ≤ 0) ∧ (∀ j, h₁ j x < 0)} ∩
      {x : E | (∀ i, g₂ i x ≤ 0) ∧ (∀ j, h₂ j x < 0)} =
      {x : E | (∀ i, Sum.elim g₁ g₂ i x ≤ 0) ∧ (∀ j, Sum.elim h₁ h₂ j x < 0)} := by
    ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, Sum.forall]
    tauto
  rw [heq]
  exact isMixedPolyhedron_setOf_forall (Sum.elim g₁ g₂) (Sum.elim h₁ h₂)

private lemma iInter_of_fin {E : Type*} (C : Set E → Prop)
    (huniv : C univ) (hinter : ∀ A B, C A → C B → C (A ∩ B))
    (n : ℕ) (Q : Fin n → Set E) (hQ : ∀ j, C (Q j)) : C (⋂ j, Q j) := by
  induction n with
  | zero => simpa using huniv
  | succ n ih =>
    have hsucc : (⋂ j : Fin (n + 1), Q j) = Q 0 ∩ (⋂ j : Fin n, Q j.succ) := by
      ext x; simp [Fin.forall_fin_succ]
    rw [hsucc]
    exact hinter _ _ (hQ 0) (ih (fun j ↦ Q j.succ) fun j ↦ hQ j.succ)

private lemma iInter_of_finite {E ι : Type*} [Finite ι] (C : Set E → Prop)
    (huniv : C univ) (hinter : ∀ A B, C A → C B → C (A ∩ B))
    (P : ι → Set E) (hP : ∀ i, C (P i)) : C (⋂ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have heq : (⋂ i, P i) = ⋂ j : Fin n, P (e.symm j) := by
    ext x; simp [e.symm.forall_congr_left]
  rw [heq]
  exact iInter_of_fin C huniv hinter n (P ∘ e.symm) fun j ↦ hP (e.symm j)

/-- A finite intersection of mixed halfspace polyhedra is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_iInter {ι : Type*} [Finite ι] (P : ι → Set E)
    (hP : ∀ i, IsMixedPolyhedron (P i)) : IsMixedPolyhedron (⋂ i, P i) :=
  iInter_of_finite IsMixedPolyhedron isMixedPolyhedron_univ
    (fun _ _ ↦ IsMixedPolyhedron.inter) P hP

/-- The preimage of a mixed halfspace polyhedron under a continuous affine map is a mixed
halfspace polyhedron. -/
theorem IsMixedPolyhedron.preimage {u : Set F} (hu : IsMixedPolyhedron u) (A : E →ᴬ[ℝ] F) :
    IsMixedPolyhedron (A ⁻¹' u) := by
  obtain ⟨m, k, g, h, rfl⟩ := hu
  exact ⟨m, k, fun i ↦ (g i).comp A, fun j ↦ (h j).comp A, by ext x; simp⟩

end Basic

/-! ### 2. Closures and parameter slice closures -/

section Closure

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F]

/-- If a set `s` cut out by continuous affine non-strict and strict inequalities is nonempty, its
closure is obtained by relaxing all strict defining inequalities `h j x < 0` to `h j x ≤ 0`. -/
theorem IsMixedPolyhedron.closure_eq_of_nonempty {ι κ : Type*}
    {g : ι → (E →ᴬ[ℝ] ℝ)} {h : κ → (E →ᴬ[ℝ] ℝ)} {s : Set E}
    (hs : s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)}) (hne : s.Nonempty) :
    closure s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x ≤ 0)} := by
  subst hs
  let Phat : Set E := {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x ≤ 0)}
  have hPhat_closed : IsClosed Phat := by
    rw [show Phat = (⋂ i, {x : E | g i x ≤ 0}) ∩ (⋂ j, {x : E | h j x ≤ 0}) by ext x; simp [Phat]]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le (g i).continuous continuous_const)
      (isClosed_iInter fun j ↦ isClosed_le (h j).continuous continuous_const)
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨hx.1, fun j ↦ (hx.2 j).le⟩)
    hPhat_closed) fun x hx ↦ ?_
  obtain ⟨x₀, hx₀⟩ := hne
  have hγ_cont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • x₀) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ_tendsto : Tendsto (fun t : ℝ ↦ (1 - t) • x + t • x₀) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have h0 : ((1 - (0 : ℝ)) • x + (0 : ℝ) • x₀) = x := by simp
    have htend := hγ_cont.continuousAt.tendsto (x := (0 : ℝ))
    rw [h0] at htend
    exact htend.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hγ_tendsto ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht0 ht
  rw [Set.mem_Ioi] at ht0; rw [Set.mem_Ioo] at ht
  have hlm : (1 - t) • x + t • x₀ = AffineMap.lineMap x x₀ t :=
    (AffineMap.lineMap_apply_module x x₀ t).symm
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hlm, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) (hx.1 i)
    have h2 := mul_nonpos_of_nonneg_of_nonpos ht0.le (hx₀.1 i)
    simp only [smul_eq_mul]; linarith
  · rw [hlm, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2.le) (hx.2 j)
    have h2 := mul_neg_of_pos_of_neg ht0 (hx₀.2 j)
    simp only [smul_eq_mul]; linarith

/-- If a set `s` cut out by continuous affine non-strict and strict inequalities has nonempty
interior, its closure is obtained by relaxing all strict inequalities `h j x < 0` to `h j x ≤ 0`. -/
theorem IsMixedPolyhedron.closure_eq_of_interior_nonempty {ι κ : Type*}
    {g : ι → (E →ᴬ[ℝ] ℝ)} {h : κ → (E →ᴬ[ℝ] ℝ)} {s : Set E}
    (hs : s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)})
    (hint : (interior s).Nonempty) :
    closure s = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x ≤ 0)} :=
  closure_eq_of_nonempty hs (hint.mono interior_subset)

/-- The closure of every mixed halfspace polyhedron (including `∅`) is a closed convex
polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem IsMixedPolyhedron.isConvexPolyhedron_closure {s : Set E}
    (hs : IsMixedPolyhedron s) : TauCeti.IsConvexPolyhedron (closure s) := by
  rcases eq_empty_or_nonempty s with rfl | hne
  · rw [closure_empty, TauCeti.isConvexPolyhedron_iff]
    exact ⟨1, fun _ ↦ ContinuousAffineMap.const ℝ E 1, by ext x; simp⟩
  · obtain ⟨m, k, g, h, rfl⟩ := hs
    rw [closure_eq_of_nonempty rfl hne]
    simpa [Sum.forall] using TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim g h)

/-- In a product space `E × F`, if the parameter slice `{x | (x, w) ∈ P}` of a mixed halfspace
polyhedron `P` is nonempty, then the closure of the slice equals the slice of the closure. -/
theorem IsMixedPolyhedron.closure_slice_eq_of_nonempty
    {P : Set (E × F)} (hP : IsMixedPolyhedron P) {w : F}
    (hne : {x | (x, w) ∈ P}.Nonempty) :
    closure {x | (x, w) ∈ P} = {x | (x, w) ∈ closure P} := by
  obtain ⟨m, k, g, h, rfl⟩ := hP
  have ⟨x₀, hx₀⟩ := hne
  rw [closure_eq_of_nonempty rfl ⟨(x₀, w), hx₀⟩]
  let ιw : E →ᴬ[ℝ] E × F :=
    ContinuousAffineMap.prod (ContinuousAffineMap.id ℝ E) (ContinuousAffineMap.const ℝ E w)
  have hslice_eq : {x : E | (x, w) ∈ {p : E × F | (∀ i, g i p ≤ 0) ∧ (∀ j, h j p < 0)}} =
      {x : E | (∀ i, (g i).comp ιw x ≤ 0) ∧ (∀ j, (h j).comp ιw x < 0)} := by
    ext x; simp [ιw]
  rw [hslice_eq] at hne ⊢
  rw [closure_eq_of_nonempty rfl hne]
  ext x; simp [ιw]

end Closure

/-! ### 3. Finite polyhedral unions and Boolean algebra -/

section PolyhedralUnion

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {s t : Set E}

/-- A *polyhedral union* in a real topological vector space is a finite union of mixed halfspace
polyhedra. -/
def IsPolyhedralUnion (s : Set E) : Prop :=
  ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, IsMixedPolyhedron (P i)) ∧ s = ⋃ i, P i

/-- Definitional equality unfolding `Convex.IsPolyhedralUnion`. -/
theorem isPolyhedralUnion_def (s : Set E) :
    IsPolyhedralUnion s =
      (∃ (n : ℕ) (P : Fin n → Set E), (∀ i, IsMixedPolyhedron (P i)) ∧ s = ⋃ i, P i) := rfl

/-- Characterization of `Convex.IsPolyhedralUnion` via finite `Fin`-indexed unions. -/
theorem isPolyhedralUnion_iff :
    IsPolyhedralUnion s ↔
      ∃ (n : ℕ) (P : Fin n → Set E), (∀ i, IsMixedPolyhedron (P i)) ∧ s = ⋃ i, P i := Iff.rfl

/-- Any finite union of mixed halfspace polyhedra indexed by an arbitrary `[Finite ι]` type is a
polyhedral union. -/
theorem isPolyhedralUnion_iUnion {ι : Type*} [Finite ι] (P : ι → Set E)
    (hP : ∀ i, IsMixedPolyhedron (P i)) : IsPolyhedralUnion (⋃ i, P i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, P ∘ e.symm, fun i ↦ hP (e.symm i), ?_⟩
  ext x
  simp [e.symm.exists_congr_left]

/-- Every mixed halfspace polyhedron is a polyhedral union. -/
theorem IsMixedPolyhedron.isPolyhedralUnion (hs : IsMixedPolyhedron s) :
    IsPolyhedralUnion s :=
  ⟨1, fun _ ↦ s, fun _ ↦ hs, by ext x; simp⟩

/-- Every closed convex polyhedron (`TauCeti.IsConvexPolyhedron`) is a polyhedral union. -/
theorem IsPolyhedralUnion.of_isConvexPolyhedron
    (hs : TauCeti.IsConvexPolyhedron s) : IsPolyhedralUnion s :=
  (IsMixedPolyhedron.of_isConvexPolyhedron hs).isPolyhedralUnion

/-- The empty set `∅` is a polyhedral union. -/
theorem isPolyhedralUnion_empty : IsPolyhedralUnion (∅ : Set E) :=
  ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- The whole space `Set.univ` is a polyhedral union. -/
theorem isPolyhedralUnion_univ : IsPolyhedralUnion (univ : Set E) :=
  isMixedPolyhedron_univ.isPolyhedralUnion

/-- The union of two polyhedral unions is a polyhedral union. -/
theorem IsPolyhedralUnion.union (hs : IsPolyhedralUnion s) (ht : IsPolyhedralUnion t) :
    IsPolyhedralUnion (s ∪ t) := by
  obtain ⟨n₁, P₁, hP₁, rfl⟩ := hs
  obtain ⟨n₂, P₂, hP₂, rfl⟩ := ht
  have heq : (⋃ i, P₁ i) ∪ (⋃ j, P₂ j) = ⋃ k : Fin n₁ ⊕ Fin n₂, Sum.elim P₁ P₂ k := by
    ext x; simp [Sum.exists]
  rw [heq]
  exact isPolyhedralUnion_iUnion (Sum.elim P₁ P₂) fun k ↦ Sum.casesOn k hP₁ hP₂

/-- The intersection of two polyhedral unions is a polyhedral union. -/
theorem IsPolyhedralUnion.inter (hs : IsPolyhedralUnion s) (ht : IsPolyhedralUnion t) :
    IsPolyhedralUnion (s ∩ t) := by
  obtain ⟨n₁, P₁, hP₁, rfl⟩ := hs
  obtain ⟨n₂, P₂, hP₂, rfl⟩ := ht
  have heq : (⋃ i, P₁ i) ∩ (⋃ j, P₂ j) = ⋃ p : Fin n₁ × Fin n₂, P₁ p.1 ∩ P₂ p.2 := by
    ext x; simp
  rw [heq]
  exact isPolyhedralUnion_iUnion (fun p : Fin n₁ × Fin n₂ ↦ P₁ p.1 ∩ P₂ p.2)
    fun p ↦ (hP₁ p.1).inter (hP₂ p.2)

/-- A finite intersection of polyhedral unions is a polyhedral union. -/
theorem isPolyhedralUnion_iInter {ι : Type*} [Finite ι] (U : ι → Set E)
    (hU : ∀ i, IsPolyhedralUnion (U i)) : IsPolyhedralUnion (⋂ i, U i) :=
  iInter_of_finite IsPolyhedralUnion isPolyhedralUnion_univ
    (fun _ _ ↦ IsPolyhedralUnion.inter) U hU

/-- The complement of a mixed halfspace polyhedron is a polyhedral union. -/
theorem IsMixedPolyhedron.compl_isPolyhedralUnion (hs : IsMixedPolyhedron s) :
    IsPolyhedralUnion sᶜ := by
  obtain ⟨m, k, g, h, rfl⟩ := hs
  have heq : ({x : E | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x < 0)})ᶜ =
      (⋃ i, {x : E | (-g i) x < 0}) ∪ (⋃ j, {x : E | (-h j) x ≤ 0}) := by
    ext x
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_le, not_lt,
      mem_union, mem_iUnion, ContinuousAffineMap.neg_apply, neg_lt_zero, neg_nonpos]
  rw [heq]
  exact (isPolyhedralUnion_iUnion _ fun i ↦ isMixedPolyhedron_setOf_lt (-g i)).union
    (isPolyhedralUnion_iUnion _ fun j ↦ isMixedPolyhedron_setOf_le (-h j))

/-- The complement of a polyhedral union is a polyhedral union. -/
theorem IsPolyhedralUnion.compl (hs : IsPolyhedralUnion s) : IsPolyhedralUnion sᶜ := by
  obtain ⟨n, P, hP, rfl⟩ := hs
  rw [compl_iUnion]
  exact isPolyhedralUnion_iInter (fun i ↦ (P i)ᶜ) fun i ↦ (hP i).compl_isPolyhedralUnion

/-- The preimage of a polyhedral union under a continuous affine map is a polyhedral union. -/
theorem IsPolyhedralUnion.preimage {u : Set F} (hu : IsPolyhedralUnion u) (A : E →ᴬ[ℝ] F) :
    IsPolyhedralUnion (A ⁻¹' u) := by
  obtain ⟨n, P, hP, rfl⟩ := hu
  rw [preimage_iUnion]
  exact ⟨n, fun i ↦ A ⁻¹' P i, fun i ↦ (hP i).preimage A, rfl⟩

end PolyhedralUnion

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- The open-closed planar wedge `{(x₀, x₁) ∈ ℝ² | x₀ - x₁ ≤ 0 ∧ -x₀ < 0}` (equivalently
`0 < x₀ ≤ x₁`), a nonempty mixed halfspace polyhedron whose closure is the closed wedge
`{(x₀, x₁) ∈ ℝ² | x₀ - x₁ ≤ 0 ∧ -x₀ ≤ 0}`. -/
def openClosedWedge : Set (Fin 2 → ℝ) :=
  {x | x 0 - x 1 ≤ 0 ∧ -x 0 < 0}

/-- Definitional unfolding of `Convex.openClosedWedge`. -/
theorem openClosedWedge_def :
    openClosedWedge = {x : Fin 2 → ℝ | x 0 - x 1 ≤ 0 ∧ -x 0 < 0} := rfl

/-- Membership characterization for `Convex.openClosedWedge`. -/
@[simp, grind =]
theorem mem_openClosedWedge_iff {x : Fin 2 → ℝ} :
    x ∈ openClosedWedge ↔ x 0 - x 1 ≤ 0 ∧ -x 0 < 0 := Iff.rfl

private def wedgeLeMap : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).toContinuousAffineMap

private def wedgeLtMap : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).toContinuousAffineMap

private lemma openClosedWedge_eq :
    openClosedWedge =
      {x : Fin 2 → ℝ | (∀ _ : Fin 1, wedgeLeMap x ≤ 0) ∧ (∀ _ : Fin 1, wedgeLtMap x < 0)} := by
  ext x; simp [openClosedWedge, wedgeLeMap, wedgeLtMap]

/-- `Convex.openClosedWedge` is a mixed halfspace polyhedron. -/
theorem isMixedPolyhedron_openClosedWedge : IsMixedPolyhedron openClosedWedge :=
  openClosedWedge_eq ▸
    isMixedPolyhedron_setOf_forall (fun _ : Fin 1 ↦ wedgeLeMap) (fun _ : Fin 1 ↦ wedgeLtMap)

/-- `Convex.openClosedWedge` is nonempty (witnessed by `(1, 1)`). -/
theorem openClosedWedge_nonempty : openClosedWedge.Nonempty :=
  ⟨fun _ ↦ 1, by simp [openClosedWedge]⟩

/-- The closure of `Convex.openClosedWedge` is the closed wedge
`{x : Fin 2 → ℝ | x 0 - x 1 ≤ 0 ∧ -x 0 ≤ 0}`. -/
theorem closure_openClosedWedge :
    closure openClosedWedge = {x : Fin 2 → ℝ | x 0 - x 1 ≤ 0 ∧ -x 0 ≤ 0} := by
  rw [IsMixedPolyhedron.closure_eq_of_nonempty openClosedWedge_eq openClosedWedge_nonempty]
  ext x; simp [wedgeLeMap, wedgeLtMap]

/-- The apex `(0, 0)` does not belong to `Convex.openClosedWedge`. -/
theorem zero_notMem_openClosedWedge : (0 : Fin 2 → ℝ) ∉ openClosedWedge := by
  simp [openClosedWedge]

/-- The apex `(0, 0)` belongs to `closure Convex.openClosedWedge`. -/
theorem zero_mem_closure_openClosedWedge : (0 : Fin 2 → ℝ) ∈ closure openClosedWedge := by
  simp [closure_openClosedWedge]

/-- The closure of `Convex.openClosedWedge` is a closed convex polyhedron. -/
theorem isConvexPolyhedron_closure_openClosedWedge :
    TauCeti.IsConvexPolyhedron (closure openClosedWedge) :=
  isMixedPolyhedron_openClosedWedge.isConvexPolyhedron_closure

/-- `Convex.openClosedWedge` is not a closed convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem not_isConvexPolyhedron_openClosedWedge :
    ¬ TauCeti.IsConvexPolyhedron openClosedWedge := fun h ↦
  zero_notMem_openClosedWedge (h.isClosed.closure_eq ▸ zero_mem_closure_openClosedWedge)

private noncomputable def circleRat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)]

private lemma norm_circleRat (t : ℝ) : ‖circleRat t‖ = 1 := by
  have hsq : ‖circleRat t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [circleRat, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp; ring
  nlinarith [norm_nonneg (circleRat t)]

private lemma circleRat_injective : Function.Injective circleRat := by
  intro t₁ t₂ h
  have hx : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
    simpa [circleRat] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have hy : (2 * t₁) / (1 + t₁ ^ 2) = (2 * t₂) / (1 + t₂ ^ 2) := by
    simpa [circleRat] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have h1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  field_simp at hx hy
  have hsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
  exact mul_left_cancel₀ h2 (by rw [hsq] at hy; linarith)

private lemma eq_of_active_eq_subset_closedBall
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Q ⊆ Metric.closedBall 0 1)
    {n : ℕ} {g : Fin n → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)}
    (hg : Q = {x | ∀ i, g i x ≤ 0})
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁Q : u₁ ∈ Q) (hu₁_norm : ‖u₁‖ = 1) (hu₂_norm : ‖u₂‖ = 1)
    (hact : ∀ i : Fin n, g i u₁ = 0 ↔ g i u₂ = 0) : u₁ = u₂ := by
  by_contra hne
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h2b := hQ (by rw [hg]; intro i; exact Fin.elim0 i : (2 : ℝ) • u₁ ∈ Q)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
      hu₁_norm] at h2b
    linarith
  have hsub_sq_pos : 0 < ‖u₁ - u₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hinner : 2 * ⟪u₁, u₁ - u₂⟫ = ‖u₁ - u₂‖ ^ 2 := by
    have h1 := norm_sub_sq_real u₁ u₂
    have h2 : ⟪u₁, u₁ - u₂⟫ = ⟪u₁, u₁⟫ - ⟪u₁, u₂⟫ := inner_sub_right u₁ u₁ u₂
    have h3 : ⟪u₁, u₁⟫ = ‖u₁‖ ^ 2 := real_inner_self_eq_norm_sq u₁
    rw [hu₁_norm] at h1 h3; rw [hu₂_norm] at h1; linarith
  let δ : Fin n → ℝ := fun i ↦
    if g i u₁ = 0 then 1 else (-g i u₁) / (2 * (|g i u₁ - g i u₂| + 1))
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let t : ℝ := Finset.univ.inf' hne_univ δ
  have ht_pos : 0 < t := (Finset.lt_inf'_iff hne_univ).mpr fun i _ ↦ by
    dsimp [δ]; split_ifs with hi
    · exact zero_lt_one
    · have hlt : 0 < -g i u₁ := neg_pos.mpr (lt_of_le_of_ne ((hg ▸ hu₁Q) i) hi); positivity
  let z : EuclideanSpace ℝ (Fin 2) := u₁ + t • (u₁ - u₂)
  have hz_ball : ‖z‖ ≤ 1 := by
    rw [← dist_zero_right, ← Metric.mem_closedBall]
    refine hQ (hg ▸ fun i ↦ ?_)
    have haff : g i z = (1 + t) * g i u₁ - t * g i u₂ := by
      have hz_lm : z = AffineMap.lineMap u₂ u₁ (1 + t) := by
        simp only [z, AffineMap.lineMap_apply_module]; module
      rw [hz_lm, ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]; ring
    rw [haff]
    by_cases hi : g i u₁ = 0
    · simp [hi, (hact i).mp hi]
    · have hlt : g i u₁ < 0 := lt_of_le_of_ne ((hg ▸ hu₁Q) i) hi
      have hti : t ≤ (-g i u₁) / (2 * (|g i u₁ - g i u₂| + 1)) := by
        simpa [δ, hi] using Finset.inf'_le δ (Finset.mem_univ i)
      have hden : 0 < |g i u₁ - g i u₂| + 1 := by positivity
      have hmul : t * (g i u₁ - g i u₂) ≤ (-g i u₁) / 2 :=
        calc t * (g i u₁ - g i u₂)
            ≤ t * (|g i u₁ - g i u₂| + 1) := by
              gcongr; exact (le_abs_self _).trans (lt_add_one _).le
          _ ≤ ((-g i u₁) / (2 * (|g i u₁ - g i u₂| + 1))) * (|g i u₁ - g i u₂| + 1) := by gcongr
          _ = (-g i u₁) / 2 := by field_simp
      linarith
  have hz_sq : ‖z‖ ^ 2 = 1 + (t + t ^ 2) * ‖u₁ - u₂‖ ^ 2 := by
    have h1 := norm_add_sq_real u₁ (t • (u₁ - u₂))
    have h2 : ⟪u₁, t • (u₁ - u₂)⟫ = t * ⟪u₁, u₁ - u₂⟫ := real_inner_smul_right u₁ (u₁ - u₂) t
    have h3 : ‖t • (u₁ - u₂)‖ ^ 2 = t ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
    calc ‖z‖ ^ 2
        = 1 ^ 2 + t * (2 * ⟪u₁, u₁ - u₂⟫) + t ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
          dsimp [z]; rw [h1, h2, h3, hu₁_norm]; ring
      _ = 1 + (t + t ^ 2) * ‖u₁ - u₂‖ ^ 2 := by rw [hinner]; ring
  nlinarith [norm_nonneg z]

private lemma active_iff_of_fin_fun_eq {m : ℕ} {n : Fin m → ℕ}
    {g : ∀ r, Fin (n r) → (EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ)}
    {r₁ r₂ : Fin m} (hr : r₁ = r₂) (x₁ x₂ : EuclideanSpace ℝ (Fin 2))
    (hfn : (fun j : Fin (Finset.univ.sup n) ↦
      if hj : j.val < n r₁ then decide (g r₁ ⟨j.val, hj⟩ x₁ = 0) else false) =
      (fun j : Fin (Finset.univ.sup n) ↦
      if hj : j.val < n r₂ then decide (g r₂ ⟨j.val, hj⟩ x₂ = 0) else false))
    (i : Fin (n r₁)) : g r₁ i x₁ = 0 ↔ g r₁ i x₂ = 0 := by
  subst hr
  simpa [i.isLt] using congrFun hfn ⟨i.val,
    lt_of_lt_of_le i.isLt (Finset.le_sup (Finset.mem_univ r₁))⟩

private lemma not_exists_union_isConvexPolyhedron_eq_closedBall
    (m : ℕ) (Q : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (hQ : ∀ r, TauCeti.IsConvexPolyhedron (Q r))
    (huniv : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = ⋃ r, Q r) : False := by
  classical
  choose n g hg using fun r ↦ (TauCeti.isConvexPolyhedron_iff).mp (hQ r)
  let K := Fin m × (Fin (Finset.univ.sup n) → Bool)
  have hex_r : ∀ k : Fin (Fintype.card K + 1), ∃ r : Fin m, circleRat (k : ℝ) ∈ Q r := fun k ↦ by
    have hk : circleRat (k : ℝ) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleRat]
    rwa [huniv, mem_iUnion] at hk
  choose r hr using hex_r
  let φ : Fin (Fintype.card K + 1) → K := fun k ↦
    ⟨r k, fun j ↦ if hj : j.val < n (r k) then decide (g (r k) ⟨j.val, hj⟩ (circleRat k) = 0)
      else false⟩
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by simp)
  obtain ⟨hr_eq, hf_eq⟩ := Prod.mk.inj heq
  exact hne (Fin.ext (Nat.cast_injective (circleRat_injective (eq_of_active_eq_subset_closedBall
    (huniv ▸ subset_iUnion Q (r k₁)) (hg (r k₁)) (hr k₁) (norm_circleRat k₁) (norm_circleRat k₂)
    (active_iff_of_fin_fun_eq hr_eq (circleRat k₁) (circleRat k₂) hf_eq)))))

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` is not a closed convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem not_isConvexPolyhedron_closedBall_euclideanFinTwo :
    ¬ TauCeti.IsConvexPolyhedron (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun h ↦
  not_exists_union_isConvexPolyhedron_eq_closedBall 1 (fun _ ↦ Metric.closedBall 0 1)
    (fun _ ↦ h) (by ext x; simp)

/-- The open unit ball in `EuclideanSpace ℝ (Fin 2)` is not a polyhedral union
(`Convex.IsPolyhedralUnion`). -/
theorem not_isPolyhedralUnion_ball_euclideanFinTwo :
    ¬ IsPolyhedralUnion (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rintro ⟨m, P, hP, hball⟩
  have hunion : (⋃ r : Fin m, P r) = ⋃ r ∈ (Finset.univ : Finset (Fin m)), P r := by simp
  have hcl : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = ⋃ r, closure (P r) := by
    rw [← closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, hball, hunion,
      Finset.closure_biUnion]
    simp
  exact not_exists_union_isConvexPolyhedron_eq_closedBall m (fun r ↦ closure (P r))
    (fun r ↦ (hP r).isConvexPolyhedron_closure) hcl

/-- The open unit ball in `EuclideanSpace ℝ (Fin 2)` is not a mixed halfspace polyhedron
(`Convex.IsMixedPolyhedron`). -/
theorem not_isMixedPolyhedron_ball_euclideanFinTwo :
    ¬ IsMixedPolyhedron (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  fun h ↦ not_isPolyhedralUnion_ball_euclideanFinTwo h.isPolyhedralUnion

end Witnesses

end Convex
