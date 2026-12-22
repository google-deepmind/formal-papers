module

public import PaperLib.Combinatorics.RibbonGraph.PartialDual

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Edge-Sliding Surgery and Vertex-Gluing Ribbon Join

This module develops Chmutov's edge-sliding surgery on uncolored finite ribbon graphs and its
unconditional invariance of Euler characteristic, connected components, and surface genus, together
with the vertex-gluing ribbon join operation and exact additivity of surface genus.

## Main declarations

* `PaperLib.RibbonGraph.slideEdge`, `PaperLib.RibbonGraph.rot_slideEdge`,
  `PaperLib.RibbonGraph.edgeRev_slideEdge`, `PaperLib.RibbonGraph.vertexCount_slideEdge_of_ne`,
  `PaperLib.RibbonGraph.faceCount_slideEdge_of_ne`,
  `PaperLib.RibbonGraph.vertexCount_slideEdge_of_edgeOf_ne`,
  `PaperLib.RibbonGraph.faceCount_slideEdge_of_edgeOf_ne`,
  `PaperLib.RibbonGraph.eulerChar_slideEdge`, `PaperLib.RibbonGraph.componentCount_slideEdge`,
  `PaperLib.RibbonGraph.isConnected_slideEdge_iff`, `PaperLib.RibbonGraph.surfaceGenus_slideEdge`,
  `PaperLib.RibbonGraph.genus_slideEdge`:
  edge-sliding surgery `M.slideEdge x`, non-degenerate vertex and face preservation when sliding
  one edge-ribbon along a distinct edge-ribbon, and unconditional topological invariance.
* `PaperLib.RibbonGraph.ribbonJoin`, `PaperLib.RibbonGraph.rot_ribbonJoin_inl`,
  `PaperLib.RibbonGraph.rot_ribbonJoin_inr`, `PaperLib.RibbonGraph.edgeRev_ribbonJoin_inl`,
  `PaperLib.RibbonGraph.edgeRev_ribbonJoin_inr`, `PaperLib.RibbonGraph.vertexCount_ribbonJoin`,
  `PaperLib.RibbonGraph.edgeCount_ribbonJoin`, `PaperLib.RibbonGraph.faceCount_ribbonJoin`,
  `PaperLib.RibbonGraph.eulerChar_ribbonJoin`, `PaperLib.RibbonGraph.componentCount_ribbonJoin`,
  `PaperLib.RibbonGraph.surfaceGenus_ribbonJoin`, `PaperLib.RibbonGraph.isConnected_ribbonJoin_iff`:
  vertex-gluing ribbon join along two distinguished darts and exact genus additivity.

## References

* Sergei Chmutov, *Partial-dual genus polynomial as a weight system*, arXiv:2307.15211 (2023)
  (source licensed under CC0 1.0).
-/

public section

open Equiv Equiv.Perm Finset TauCeti

universe u

namespace PaperLib.RibbonGraph

private theorem closure_pair_eq {α β : Type*} (rot edgeRev : Perm α) (f : α → β)
    (hrot : ∀ d, f (rot d) = f d) (hedge : ∀ d, f (edgeRev d) = f d)
    {g : Perm α} (hg : g ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α))) (x : α) :
    f (g x) = f x := by
  have hall : ∀ τ ∈ Subgroup.closure ({rot, edgeRev} : Set (Perm α)), ∀ y, f (τ y) = f y :=
    fun τ hτ ↦ Subgroup.closure_induction
      (fun ρ hρ y ↦ by
        rcases hρ with rfl | rfl
        · exact hrot y
        · exact hedge y)
      (fun _ ↦ rfl)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ y ↦ (ih₁ (ρ₂ y)).trans (ih₂ y))
      (fun ρ _ ih y ↦ by simpa using (ih (ρ⁻¹ y)).symm)
      hτ
  exact hall g hg x

/-! ### 1. Edge-sliding surgery and unconditional genus invariance -/

section SlideEdge

private theorem edgeRev_mul_swap {α : Type*} [DecidableEq α] (edgeRev : Perm α)
    (u v : α) :
    edgeRev * Equiv.swap u v = Equiv.swap (edgeRev u) (edgeRev v) * edgeRev := by
  ext w
  simp only [Perm.mul_apply]
  by_cases hwu : w = u
  · subst hwu
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hwv : w = v
    · subst hwv
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hwu hwv,
        Equiv.swap_apply_of_ne_of_ne (edgeRev.injective.ne hwu) (edgeRev.injective.ne hwv)]

private theorem orbitCount_mul_swap_of_apply_eq {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {u v : α} (huv : u ≠ v) (hσ : σ u = v) :
    orbitCount σ + 1 = orbitCount (σ * Equiv.swap u v) := by
  have hfix : (σ * Equiv.swap u v) v = v := by simp [hσ]
  have hmul : (σ * Equiv.swap u v) * Equiv.swap u v = σ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have h := orbitCount_mul_swap_add_one hfix huv
  rwa [hmul] at h

private theorem orbitCount_swap_mul_of_apply_eq {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {u v : α} (huv : u ≠ v) (hσ : σ u = v) :
    orbitCount σ + 1 = orbitCount (Equiv.swap u v * σ) := by
  rw [orbitCount_mul_comm]
  exact orbitCount_mul_swap_of_apply_eq huv hσ

private theorem componentOf_swap_eq (M : RibbonGraph.{u}) {a b : M.D}
    (hab : M.componentOf a = M.componentOf b) (w : M.D) :
    M.componentOf (Equiv.swap a b w) = M.componentOf w := by
  by_cases hwa : w = a
  · subst hwa
    simp [hab]
  · by_cases hwb : w = b
    · subst hwb
      simp [hab]
    · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]

/-- **Edge-sliding surgery.** Sliding the dart `x` along `{M.rot x, M.edgeRev (M.rot x)}`
transforms `rot` to `Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))`
while keeping the same dart set `M.D` and edge-reversal involution `M.edgeRev`. -/
@[expose] def slideEdge (M : RibbonGraph.{u}) (x : M.D) : RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `M.slideEdge x`. -/
@[simp]
theorem rot_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).rot = Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x)) :=
  (rfl)

/-- The edge reversal of `M.slideEdge x` is `M.edgeRev`. -/
@[simp]
theorem edgeRev_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).edgeRev = M.edgeRev := (rfl)

/-- When `x` is not a leaf (`M.rot x ≠ x`) and `M.edgeRev (M.rot x) ≠ x`, edge sliding preserves the
number of vertices. -/
theorem vertexCount_slideEdge_of_ne (M : RibbonGraph.{u}) {x : M.D}
    (hxy : M.rot x ≠ x) (hxz : M.edgeRev (M.rot x) ≠ x) :
    (M.slideEdge x).vertexCount = M.vertexCount := by
  rw [(M.slideEdge x).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
  change orbitCount (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))) =
    orbitCount M.rot
  have h1 : orbitCount M.rot + 1 = orbitCount (Equiv.swap x (M.rot x) * M.rot) :=
    orbitCount_swap_mul_of_apply_eq hxy.symm rfl
  have hfix : (Equiv.swap x (M.rot x) * M.rot) x = x := by simp
  have h2 := orbitCount_mul_swap_add_one hfix hxz
  rw [Equiv.swap_comm (M.edgeRev (M.rot x)) x] at h2
  omega

/-- When `x` is not a leaf (`M.rot x ≠ x`) and `M.edgeRev (M.rot x) ≠ x`, edge sliding preserves the
number of faces. -/
theorem faceCount_slideEdge_of_ne (M : RibbonGraph.{u}) {x : M.D}
    (hxy : M.rot x ≠ x) (hxz : M.edgeRev (M.rot x) ≠ x) :
    (M.slideEdge x).faceCount = M.faceCount := by
  rw [(M.slideEdge x).faceCount_eq_orbitCount_mul, M.faceCount_eq_orbitCount_mul]
  change orbitCount
      (M.edgeRev * (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x)))) =
    orbitCount (M.edgeRev * M.rot)
  let φ := M.edgeRev * M.rot
  have hφx : φ x = M.edgeRev (M.rot x) := rfl
  have hprod : M.edgeRev * (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))) =
      Equiv.swap (M.edgeRev x) (M.edgeRev (M.rot x)) *
        (φ * Equiv.swap x (M.edgeRev (M.rot x))) := by
    rw [← mul_assoc, ← mul_assoc, edgeRev_mul_swap M.edgeRev x (M.rot x)]
    rfl
  rw [hprod]
  have h1 : orbitCount φ + 1 = orbitCount (φ * Equiv.swap x (M.edgeRev (M.rot x))) :=
    orbitCount_mul_swap_of_apply_eq hxz.symm hφx
  have hfix : (φ * Equiv.swap x (M.edgeRev (M.rot x))) (M.edgeRev (M.rot x)) =
      M.edgeRev (M.rot x) := by
    simp [hφx]
  have hne : M.edgeRev x ≠ M.edgeRev (M.rot x) := fun h ↦ hxy.symm (M.edgeRev.injective h)
  have h2 := orbitCount_mul_swap_add_one hfix hne
  rw [orbitCount_mul_comm] at h2
  change orbitCount (Equiv.swap (M.edgeRev x) (M.edgeRev (M.rot x)) *
    (φ * Equiv.swap x (M.edgeRev (M.rot x)))) = orbitCount φ
  omega

/-- Sliding one edge-ribbon along a distinct edge-ribbon (`M.edgeOf x ≠ M.edgeOf (M.rot x)`)
preserves the number of vertices. -/
theorem vertexCount_slideEdge_of_edgeOf_ne (M : RibbonGraph.{u}) {x : M.D}
    (hne : M.edgeOf x ≠ M.edgeOf (M.rot x)) :
    (M.slideEdge x).vertexCount = M.vertexCount :=
  M.vertexCount_slideEdge_of_ne
    (fun h ↦ hne (congrArg M.edgeOf h.symm))
    (fun h ↦ hne ((congrArg M.edgeOf h).symm.trans (M.edgeOf_edgeRev (M.rot x))))

/-- Sliding one edge-ribbon along a distinct edge-ribbon (`M.edgeOf x ≠ M.edgeOf (M.rot x)`)
preserves the number of faces. -/
theorem faceCount_slideEdge_of_edgeOf_ne (M : RibbonGraph.{u}) {x : M.D}
    (hne : M.edgeOf x ≠ M.edgeOf (M.rot x)) :
    (M.slideEdge x).faceCount = M.faceCount :=
  M.faceCount_slideEdge_of_ne
    (fun h ↦ hne (congrArg M.edgeOf h.symm))
    (fun h ↦ hne ((congrArg M.edgeOf h).symm.trans (M.edgeOf_edgeRev (M.rot x))))

/-- Edge sliding unconditionally preserves the Euler characteristic of any finite ribbon graph. -/
@[simp]
theorem eulerChar_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).eulerChar = M.eulerChar := by
  have hE : (M.slideEdge x).edgeCount = M.edgeCount := Fintype.card_congr (Equiv.refl _)
  by_cases hxy : M.rot x = x
  · have hV : (M.slideEdge x).vertexCount + 1 = M.vertexCount := by
      rw [(M.slideEdge x).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
      change orbitCount (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))) + 1 =
        orbitCount M.rot
      rw [hxy, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, Equiv.swap_comm]
      exact orbitCount_mul_swap_add_one hxy (M.edgeRev_ne x)
    have hF : M.faceCount + 1 = (M.slideEdge x).faceCount := by
      rw [(M.slideEdge x).faceCount_eq_orbitCount_mul, M.faceCount_eq_orbitCount_mul]
      change orbitCount (M.edgeRev * M.rot) + 1 =
        orbitCount
          (M.edgeRev * (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x))))
      rw [hxy, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, ← mul_assoc]
      have hfix : (M.edgeRev * M.rot) x = M.edgeRev x := by
        change M.edgeRev (M.rot x) = M.edgeRev x
        rw [hxy]
      exact orbitCount_mul_swap_of_apply_eq (M.edgeRev_ne x).symm hfix
    rw [(M.slideEdge x).eulerChar_def, M.eulerChar_def]
    omega
  · by_cases hxz : M.edgeRev (M.rot x) = x
    · have hV : M.vertexCount + 1 = (M.slideEdge x).vertexCount := by
        rw [(M.slideEdge x).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
        change orbitCount M.rot + 1 =
          orbitCount (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x)))
        rw [hxz, Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
        exact orbitCount_swap_mul_of_apply_eq (Ne.symm hxy) rfl
      have hF : (M.slideEdge x).faceCount + 1 = M.faceCount := by
        rw [(M.slideEdge x).faceCount_eq_orbitCount_mul, M.faceCount_eq_orbitCount_mul]
        change orbitCount
            (M.edgeRev * (Equiv.swap x (M.rot x) * M.rot * Equiv.swap x (M.edgeRev (M.rot x)))) +
            1 =
          orbitCount (M.edgeRev * M.rot)
        rw [hxz, Equiv.swap_self, ← Equiv.Perm.one_def, mul_one, ← mul_assoc,
          edgeRev_mul_swap M.edgeRev x (M.rot x), hxz, mul_assoc, orbitCount_mul_comm]
        have hfix : (M.edgeRev * M.rot) x = x := hxz
        exact orbitCount_mul_swap_add_one hfix (M.edgeRev_ne x)
      rw [(M.slideEdge x).eulerChar_def, M.eulerChar_def]
      omega
    · have hV := M.vertexCount_slideEdge_of_ne hxy hxz
      have hF := M.faceCount_slideEdge_of_ne hxy hxz
      rw [(M.slideEdge x).eulerChar_def, M.eulerChar_def, hV, hE, hF]

/-- Edge sliding preserves the connected components of a ribbon graph. -/
@[simp]
theorem componentCount_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).componentCount = M.componentCount := by
  let N := M.slideEdge x
  let y := M.rot x
  let z := M.edgeRev y
  have hMy : M.componentOf y = M.componentOf x := M.componentOf_rot x
  have hMz : M.componentOf z = M.componentOf x := (M.componentOf_edgeRev y).trans hMy
  have hNz_y : N.componentOf z = N.componentOf y := N.componentOf_edgeRev y
  have hNx_z : N.componentOf z = N.componentOf x := by
    by_cases hxz : x = z
    · rw [hxz]
    · have hrot_z : N.rot z = x := by
        change Equiv.swap x y (M.rot (Equiv.swap x z z)) = x
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      rw [← hrot_z, N.componentOf_rot z]
  have hNy : N.componentOf x = N.componentOf y := hNx_z.symm.trans hNz_y
  have hcomp (u v : M.D) :
      N.componentOf u = N.componentOf v ↔ M.componentOf u = M.componentOf v := by
    refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
    · obtain ⟨⟨g, hg⟩, hgu⟩ := N.componentOf_eq_componentOf_iff.mp huv
      rw [N.monodromyGroup_def] at hg
      have hres := closure_pair_eq N.rot N.edgeRev M.componentOf
        (fun w ↦ by
          have hr : N.rot w = Equiv.swap x y (M.rot (Equiv.swap x z w)) := rfl
          rw [hr]
          exact (componentOf_swap_eq M hMy.symm _).trans
            ((M.componentOf_rot _).trans (componentOf_swap_eq M hMz.symm w)))
        (fun w ↦ M.componentOf_edgeRev w) hg v
      change M.componentOf (g v) = M.componentOf v at hres
      rwa [show (g : Perm N.D) v = u from hgu] at hres
    · obtain ⟨⟨g, hg⟩, hgu⟩ := M.componentOf_eq_componentOf_iff.mp huv
      rw [M.monodromyGroup_def] at hg
      have hres := closure_pair_eq M.rot M.edgeRev N.componentOf
        (fun w ↦ by
          have hrotM : M.rot w = Equiv.swap x y (N.rot (Equiv.swap x z w)) := by
            change M.rot w = Equiv.swap x y
              ((Equiv.swap x y * M.rot * Equiv.swap x z) (Equiv.swap x z w))
            simp [y, z]
          rw [hrotM]
          exact (componentOf_swap_eq N hNy _).trans
            ((N.componentOf_rot _).trans (componentOf_swap_eq N hNx_z.symm w)))
        (fun w ↦ N.componentOf_edgeRev w) hg v
      change N.componentOf (g v) = N.componentOf v at hres
      rwa [show (g : Perm M.D) v = u from hgu] at hres
  rw [(M.slideEdge x).componentCount_def, M.componentCount_def]
  exact Fintype.card_congr (Quotient.congr (Equiv.refl M.D) fun u v ↦
    (@Quotient.eq'' (M.slideEdge x).D
      (MulAction.orbitRel (M.slideEdge x).monodromyGroup (M.slideEdge x).D) u v).symm.trans
      ((hcomp u v).trans
      (@Quotient.eq'' M.D (MulAction.orbitRel M.monodromyGroup M.D) u v)))

/-- Edge sliding preserves connectedness of a ribbon graph. -/
@[simp]
theorem isConnected_slideEdge_iff (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).IsConnected ↔ M.IsConnected := by
  rw [(M.slideEdge x).isConnected_iff_componentCount_eq_one,
    M.isConnected_iff_componentCount_eq_one, M.componentCount_slideEdge]

/-- Edge sliding unconditionally preserves the surface genus of any finite ribbon graph. -/
@[simp]
theorem surfaceGenus_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).surfaceGenus = M.surfaceGenus := by
  have h1 := (M.slideEdge x).two_mul_surfaceGenus_add_eulerChar
  have h2 := M.two_mul_surfaceGenus_add_eulerChar
  rw [M.componentCount_slideEdge, M.eulerChar_slideEdge] at h1
  omega

/-- Edge sliding unconditionally preserves the combinatorial genus of any finite ribbon graph. -/
@[simp]
theorem genus_slideEdge (M : RibbonGraph.{u}) (x : M.D) :
    (M.slideEdge x).genus = M.genus := by
  rw [(M.slideEdge x).genus_def, M.genus_def, M.eulerChar_slideEdge]

end SlideEdge

/-! ### 2. Vertex-gluing ribbon join and genus additivity -/

section RibbonJoin

private theorem sumCongr_zpow {α β : Type*} (σ : Perm α) (τ : Perm β) (k : ℤ) :
    Perm.sumCongr σ τ ^ k = Perm.sumCongr (σ ^ k) (τ ^ k) := by
  induction k using Int.induction_on with
  | zero => ext x; rcases x with a | b <;> rfl
  | succ k ih =>
    rw [zpow_add, zpow_add, zpow_add, zpow_one, zpow_one, zpow_one, ih, Perm.sumCongr_mul]
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, zpow_neg_one,
      ih, Perm.sumCongr_inv, Perm.sumCongr_mul]

private def sumSameCycleRel {α β : Type*} (σ : Perm α) (τ : Perm β) : α ⊕ β → α ⊕ β → Prop
  | Sum.inl a₁, Sum.inl a₂ => σ.SameCycle a₁ a₂
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b₁, Sum.inr b₂ => τ.SameCycle b₁ b₂

private theorem sumCongr_sameCycle_iff {α β : Type*} (σ : Perm α) (τ : Perm β) (x y : α ⊕ β) :
    (Perm.sumCongr σ τ).SameCycle x y ↔ sumSameCycleRel σ τ x y := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · simp only [sumSameCycleRel, Perm.SameCycle]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl] at hk
      exact Sum.inl.inj hk
    · rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl, hk]
  · simp only [sumSameCycleRel, iff_false]
    rintro ⟨k, hk⟩
    rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inl] at hk
    exact Sum.inl_ne_inr hk
  · simp only [sumSameCycleRel, iff_false]
    rintro ⟨k, hk⟩
    rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr] at hk
    exact Sum.inr_ne_inl hk
  · simp only [sumSameCycleRel, Perm.SameCycle]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
    · rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr] at hk
      exact Sum.inr.inj hk
    · rw [sumCongr_zpow, Perm.sumCongr_apply, Sum.map_inr, hk]

private theorem orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) :
    orbitCount (Perm.sumCongr σ τ) = orbitCount σ + orbitCount τ := by
  classical
  have hsc := sumCongr_sameCycle_iff σ τ
  let _ : Fintype (Quotient (SameCycle.setoid (Perm.sumCongr σ τ))) := Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid σ)) := Fintype.ofFinite _
  let _ : Fintype (Quotient (SameCycle.setoid τ)) := Fintype.ofFinite _
  let qEquiv : Quotient (SameCycle.setoid (Perm.sumCongr σ τ)) ≃
      Quotient (SameCycle.setoid σ) ⊕ Quotient (SameCycle.setoid τ) :=
    { toFun := Quotient.lift (fun x ↦ x.elim (fun a ↦ Sum.inl (Quotient.mk _ a))
        (fun b ↦ Sum.inr (Quotient.mk _ b))) fun x y h ↦ by
        have h' := (hsc x y).mp h
        rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
        · exact congrArg Sum.inl (Quotient.sound h')
        · exact False.elim h'
        · exact False.elim h'
        · exact congrArg Sum.inr (Quotient.sound h')
      invFun := Sum.elim
        (Quotient.lift (fun a ↦ Quotient.mk _ (Sum.inl a))
          fun a₁ a₂ h ↦ Quotient.sound ((hsc (Sum.inl a₁) (Sum.inl a₂)).mpr h))
        (Quotient.lift (fun b ↦ Quotient.mk _ (Sum.inr b))
          fun b₁ b₂ h ↦ Quotient.sound ((hsc (Sum.inr b₁) (Sum.inr b₂)).mpr h))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by rcases x with a | b <;> rfl
      right_inv := fun q ↦ by rcases q with q | q <;> refine Quotient.inductionOn q fun _ ↦ rfl }
  have hc := Fintype.card_congr qEquiv
  rw [Fintype.card_sum] at hc
  simpa only [orbitCount_def, Nat.card_eq_fintype_card] using hc

private theorem not_sameCycle_sumCongr_inl_inr {α β : Type*} (σ : Perm α) (τ : Perm β)
    (a : α) (b : β) : ¬ (Perm.sumCongr σ τ).SameCycle (Sum.inl a) (Sum.inr b) :=
  (sumCongr_sameCycle_iff σ τ (Sum.inl a) (Sum.inr b)).not.mpr (by simp [sumSameCycleRel])

private theorem orbitCount_swap_mul_sumCongr {α β : Type*} [Finite α] [Finite β]
    [DecidableEq α] [DecidableEq β] (σ : Perm α) (τ : Perm β) (a : α) (b : β) :
    orbitCount (Equiv.swap (Sum.inl a) (Sum.inr b) * Perm.sumCongr σ τ) + 1 =
      orbitCount σ + orbitCount τ := by
  classical
  have hmerge := orbitCount_swap_mul_add_one_of_not_sameCycle
    (not_sameCycle_sumCongr_inl_inr σ τ a b)
  rw [orbitCount_sumCongr] at hmerge
  exact hmerge

/-- **Vertex-gluing ribbon join.** Given two finite ribbon graphs `M₁` and `M₂` with distinguished
darts `d₁ : M₁.D` and `d₂ : M₂.D`, `M₁.ribbonJoin M₂ d₁ d₂` glues the vertex of `d₁` and the
vertex of `d₂` along the corner between `d₁` and `d₂`. -/
@[expose] def ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    RibbonGraph.{u} where
  D := M₁.D ⊕ M₂.D
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.swap (Sum.inl d₁) (Sum.inr d₂) * Perm.sumCongr M₁.rot M₂.rot
  edgeRev := Perm.sumCongr M₁.edgeRev M₂.edgeRev
  isPerfectMatching_edgeRev := by
    rw [isPerfectMatching_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rcases x with a | b <;> simp
    · rcases x with a | b
      · exact Sum.inl.inj_iff.ne.mpr (M₁.edgeRev_ne a)
      · exact Sum.inr.inj_iff.ne.mpr (M₂.edgeRev_ne b)

/-- Action of `(M₁.ribbonJoin M₂ d₁ d₂).rot` on a left dart `Sum.inl x`. -/
@[simp]
theorem rot_ribbonJoin_inl (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) (x : M₁.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).rot (Sum.inl x) =
      if M₁.rot x = d₁ then Sum.inr d₂ else Sum.inl (M₁.rot x) := by
  change (Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inl (M₁.rot x)) = _
  by_cases hx : M₁.rot x = d₁
  · simp [hx]
  · simp [hx, Equiv.swap_apply_of_ne_of_ne]

/-- Action of `(M₁.ribbonJoin M₂ d₁ d₂).rot` on a right dart `Sum.inr y`. -/
@[simp]
theorem rot_ribbonJoin_inr (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) (y : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).rot (Sum.inr y) =
      if M₂.rot y = d₂ then Sum.inl d₁ else Sum.inr (M₂.rot y) := by
  change (Equiv.swap (Sum.inl d₁) (Sum.inr d₂)) (Sum.inr (M₂.rot y)) = _
  by_cases hy : M₂.rot y = d₂
  · simp [hy]
  · simp [hy, Equiv.swap_apply_of_ne_of_ne]

/-- Action of `(M₁.ribbonJoin M₂ d₁ d₂).edgeRev` on a left dart `Sum.inl x`. -/
@[simp]
theorem edgeRev_ribbonJoin_inl (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D)
    (x : M₁.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).edgeRev (Sum.inl x) = Sum.inl (M₁.edgeRev x) := (rfl)

/-- Action of `(M₁.ribbonJoin M₂ d₁ d₂).edgeRev` on a right dart `Sum.inr y`. -/
@[simp]
theorem edgeRev_ribbonJoin_inr (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D)
    (y : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).edgeRev (Sum.inr y) = Sum.inr (M₂.edgeRev y) := (rfl)

/-- The vertex count of `M₁.ribbonJoin M₂ d₁ d₂` satisfies
`V(M₁ ∨ M₂) + 1 = V(M₁) + V(M₂)`. -/
theorem vertexCount_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).vertexCount + 1 = M₁.vertexCount + M₂.vertexCount := by
  rw [(M₁.ribbonJoin M₂ d₁ d₂).vertexCount_eq_orbitCount, M₁.vertexCount_eq_orbitCount,
    M₂.vertexCount_eq_orbitCount]
  exact orbitCount_swap_mul_sumCongr M₁.rot M₂.rot d₁ d₂

/-- The edge count of `M₁.ribbonJoin M₂ d₁ d₂` is `E(M₁) + E(M₂)`. -/
theorem edgeCount_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).edgeCount = M₁.edgeCount + M₂.edgeCount := by
  have h1 := (M₁.ribbonJoin M₂ d₁ d₂).two_mul_edgeCount
  have h2 := M₁.two_mul_edgeCount
  have h3 := M₂.two_mul_edgeCount
  have hD : Fintype.card (M₁.ribbonJoin M₂ d₁ d₂).D = Fintype.card M₁.D + Fintype.card M₂.D :=
    Fintype.card_sum
  omega

/-- The face count of `M₁.ribbonJoin M₂ d₁ d₂` satisfies `F(M₁ ∨ M₂) + 1 = F(M₁) + F(M₂)`. -/
theorem faceCount_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).faceCount + 1 = M₁.faceCount + M₂.faceCount := by
  let J := M₁.ribbonJoin M₂ d₁ d₂
  rw [J.faceCount_eq_orbitCount_mul, M₁.faceCount_eq_orbitCount_mul, M₂.faceCount_eq_orbitCount_mul]
  have hprod_eq (x : M₁.D ⊕ M₂.D) :
      (J.edgeRev * J.rot) x =
        (Equiv.swap (Sum.inl (M₁.edgeRev d₁)) (Sum.inr (M₂.edgeRev d₂)) *
          Perm.sumCongr (M₁.edgeRev * M₁.rot) (M₂.edgeRev * M₂.rot)) x := by
    rcases x with a | b
    · have h1 : (J.edgeRev * J.rot) (Sum.inl a) = J.edgeRev (J.rot (Sum.inl a)) := rfl
      rw [h1, rot_ribbonJoin_inl]
      by_cases ha : M₁.rot a = d₁
      · rw [ite_eq_left ha]
        simp [J, ha]
        rfl
      · rw [ite_eq_right ha]
        change Sum.inl (M₁.edgeRev (M₁.rot a)) =
          Equiv.swap (Sum.inl (M₁.edgeRev d₁)) (Sum.inr (M₂.edgeRev d₂))
            (Sum.inl (M₁.edgeRev (M₁.rot a)))
        exact (Equiv.swap_apply_of_ne_of_ne (Sum.inl.inj_iff.ne.mpr (M₁.edgeRev.injective.ne ha))
          Sum.inl_ne_inr).symm
    · have h1 : (J.edgeRev * J.rot) (Sum.inr b) = J.edgeRev (J.rot (Sum.inr b)) := rfl
      rw [h1, rot_ribbonJoin_inr]
      by_cases hb : M₂.rot b = d₂
      · rw [ite_eq_left hb]
        simp [J, hb]
        rfl
      · rw [ite_eq_right hb]
        change Sum.inr (M₂.edgeRev (M₂.rot b)) =
          Equiv.swap (Sum.inl (M₁.edgeRev d₁)) (Sum.inr (M₂.edgeRev d₂))
            (Sum.inr (M₂.edgeRev (M₂.rot b)))
        exact (Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl
          (Sum.inr.inj_iff.ne.mpr (M₂.edgeRev.injective.ne hb))).symm
  have hprod : J.edgeRev * J.rot =
      Equiv.swap (Sum.inl (M₁.edgeRev d₁)) (Sum.inr (M₂.edgeRev d₂)) *
        Perm.sumCongr (M₁.edgeRev * M₁.rot) (M₂.edgeRev * M₂.rot) := by
    ext x
    exact hprod_eq x
  rw [hprod]
  exact orbitCount_swap_mul_sumCongr (M₁.edgeRev * M₁.rot) (M₂.edgeRev * M₂.rot)
    (M₁.edgeRev d₁) (M₂.edgeRev d₂)

/-- The Euler characteristic of `M₁.ribbonJoin M₂ d₁ d₂` is `χ(M₁) + χ(M₂) - 2`. -/
theorem eulerChar_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).eulerChar = M₁.eulerChar + M₂.eulerChar - 2 := by
  have hV := M₁.vertexCount_ribbonJoin M₂ d₁ d₂
  have hE := M₁.edgeCount_ribbonJoin M₂ d₁ d₂
  have hF := M₁.faceCount_ribbonJoin M₂ d₁ d₂
  rw [(M₁.ribbonJoin M₂ d₁ d₂).eulerChar_def, M₁.eulerChar_def, M₂.eulerChar_def]
  omega

private theorem symm_eq_of_step_avoid {α β : Type*} [Finite α] (σ : Perm α) (d : α)
    (f : α → β) (hstep : ∀ x, σ x ≠ d → f (σ x) = f x) :
    f (σ.symm d) = f d := by
  classical
  obtain ⟨a, b, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (σ ^ n) d)
  have hex : ∃ m : ℕ, 0 < m ∧ (σ ^ m) d = d := by
    rcases lt_or_gt_of_ne hne with hab | hab
    · refine ⟨b - a, Nat.sub_pos_of_lt hab, (σ ^ a).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
      exact heq.symm
    · refine ⟨a - b, Nat.sub_pos_of_lt hab, (σ ^ b).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le]
      exact heq
  let m := Nat.find hex
  have hm0 : 0 < m := (Nat.find_spec hex).1
  have hmm : (σ ^ m) d = d := (Nat.find_spec hex).2
  have hk_eq : ∀ k : ℕ, k < m → f ((σ ^ k) d) = f d := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hne' : σ ((σ ^ k) d) ≠ d := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
        exact fun hret ↦ Nat.find_min hex hk ⟨Nat.succ_pos k, hret⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hstep _ hne']
      exact ih (Nat.lt_of_succ_lt hk)
  have hsymm : (σ ^ (m - 1)) d = σ.symm d :=
    σ.injective (by rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
      Nat.sub_add_cancel hm0, hmm])
  rw [← hsymm]
  exact hk_eq (m - 1) (Nat.sub_lt hm0 Nat.one_pos)

private theorem componentOf_ribbonJoin_inl_symm_rot (M₁ M₂ : RibbonGraph.{u})
    (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inl (M₁.rot.symm d₁)) =
      (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inl d₁) :=
  symm_eq_of_step_avoid M₁.rot d₁ (fun x ↦ (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inl x))
    fun x hne ↦ by
      have hr : (M₁.ribbonJoin M₂ d₁ d₂).rot (Sum.inl x) = Sum.inl (M₁.rot x) :=
        (rot_ribbonJoin_inl M₁ M₂ d₁ d₂ x).trans (ite_eq_right hne)
      have hc := (M₁.ribbonJoin M₂ d₁ d₂).componentOf_rot (Sum.inl x)
      rwa [hr] at hc

private theorem componentOf_ribbonJoin_inr_symm_rot (M₁ M₂ : RibbonGraph.{u})
    (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inr (M₂.rot.symm d₂)) =
      (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inr d₂) :=
  symm_eq_of_step_avoid M₂.rot d₂ (fun y ↦ (M₁.ribbonJoin M₂ d₁ d₂).componentOf (Sum.inr y))
    fun y hne ↦ by
      have hr : (M₁.ribbonJoin M₂ d₁ d₂).rot (Sum.inr y) = Sum.inr (M₂.rot y) :=
        (rot_ribbonJoin_inr M₁ M₂ d₁ d₂ y).trans (ite_eq_right hne)
      have hc := (M₁.ribbonJoin M₂ d₁ d₂).componentOf_rot (Sum.inr y)
      rwa [hr] at hc

/-- The connected-component count of `M₁.ribbonJoin M₂ d₁ d₂` satisfies
`c(M₁ ∨ M₂) + 1 = c(M₁) + c(M₂)`. -/
theorem componentCount_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).componentCount + 1 = M₁.componentCount + M₂.componentCount := by
  let J := M₁.ribbonJoin M₂ d₁ d₂
  have hinl (x₁ x₂ : M₁.D) (h : M₁.componentOf x₁ = M₁.componentOf x₂) :
      J.componentOf (Sum.inl x₁) = J.componentOf (Sum.inl x₂) := by
    obtain ⟨⟨g, hg⟩, hgx⟩ := M₁.componentOf_eq_componentOf_iff.mp h
    rw [M₁.monodromyGroup_def] at hg
    have hres := closure_pair_eq M₁.rot M₁.edgeRev (fun w ↦ J.componentOf (Sum.inl w))
      (fun w ↦ by
        by_cases hw : M₁.rot w = d₁
        · have hw' : w = M₁.rot.symm d₁ := M₁.rot.eq_symm_apply.mpr hw
          rw [hw, hw', componentOf_ribbonJoin_inl_symm_rot M₁ M₂ d₁ d₂]
        · have hr : J.rot (Sum.inl w) = Sum.inl (M₁.rot w) :=
            (rot_ribbonJoin_inl M₁ M₂ d₁ d₂ w).trans (ite_eq_right hw)
          have hc := J.componentOf_rot (Sum.inl w)
          rwa [hr] at hc)
      (fun w ↦ J.componentOf_edgeRev (Sum.inl w)) hg x₂
    have hgx' : g x₂ = x₁ := hgx
    rwa [hgx'] at hres
  have hbridge : J.componentOf (Sum.inr d₂) = J.componentOf (Sum.inl d₁) := by
    have h1 : J.rot (Sum.inl (M₁.rot.symm d₁)) = Sum.inr d₂ :=
      (rot_ribbonJoin_inl M₁ M₂ d₁ d₂ (M₁.rot.symm d₁)).trans
        (ite_eq_left (M₁.rot.apply_symm_apply d₁))
    have hc1 : J.componentOf (Sum.inr d₂) = J.componentOf (Sum.inl (M₁.rot.symm d₁)) := by
      have h := J.componentOf_rot (Sum.inl (M₁.rot.symm d₁))
      rwa [h1] at h
    exact hc1.trans (componentOf_ribbonJoin_inl_symm_rot M₁ M₂ d₁ d₂)
  have hinr (y₁ y₂ : M₂.D) (h : M₂.componentOf y₁ = M₂.componentOf y₂) :
      J.componentOf (Sum.inr y₁) = J.componentOf (Sum.inr y₂) := by
    obtain ⟨⟨g, hg⟩, hgy⟩ := M₂.componentOf_eq_componentOf_iff.mp h
    rw [M₂.monodromyGroup_def] at hg
    have hres := closure_pair_eq M₂.rot M₂.edgeRev (fun w ↦ J.componentOf (Sum.inr w))
      (fun w ↦ by
        by_cases hw : M₂.rot w = d₂
        · have hw' : w = M₂.rot.symm d₂ := M₂.rot.eq_symm_apply.mpr hw
          rw [hw, hw', componentOf_ribbonJoin_inr_symm_rot M₁ M₂ d₁ d₂]
        · have hr : J.rot (Sum.inr w) = Sum.inr (M₂.rot w) :=
            (rot_ribbonJoin_inr M₁ M₂ d₁ d₂ w).trans (ite_eq_right hw)
          have hc := J.componentOf_rot (Sum.inr w)
          rwa [hr] at hc)
      (fun w ↦ J.componentOf_edgeRev (Sum.inr w)) hg y₂
    have hgy' : g y₂ = y₁ := hgy
    rwa [hgy'] at hres
  let f : M₁.D ⊕ M₂.D →
      M₁.ConnectedComponent ⊕ {c : M₂.ConnectedComponent // ¬ (c = M₂.componentOf d₂)} :=
    fun z ↦ match z with
      | Sum.inl x => Sum.inl (M₁.componentOf x)
      | Sum.inr y =>
        if h : M₂.componentOf y = M₂.componentOf d₂ then Sum.inl (M₁.componentOf d₁)
        else Sum.inr ⟨M₂.componentOf y, h⟩
  have hf_inv : ∀ u v : M₁.D ⊕ M₂.D,
      J.componentOf u = J.componentOf v → f u = f v := by
    intro u v huv
    obtain ⟨⟨g, hg⟩, hgu⟩ := J.componentOf_eq_componentOf_iff.mp huv
    rw [J.monodromyGroup_def] at hg
    have hres := closure_pair_eq J.rot J.edgeRev f
      (fun w ↦ by
        rcases w with x | y
        · rw [rot_ribbonJoin_inl]
          by_cases hx : M₁.rot x = d₁
          · have hc : M₁.componentOf x = M₁.componentOf d₁ := by rw [← hx, M₁.componentOf_rot]
            simp only [hx, ↓reduceIte, f, ↓reduceDIte, hc]
          · simp only [hx, ↓reduceIte, f, M₁.componentOf_rot]
        · rw [rot_ribbonJoin_inr]
          by_cases hy : M₂.rot y = d₂
          · have hc : M₂.componentOf y = M₂.componentOf d₂ := by rw [← hy, M₂.componentOf_rot]
            simp only [hy, ↓reduceIte, f, hc, ↓reduceDIte]
          · simp only [hy, ↓reduceIte, f, M₂.componentOf_rot])
      (fun w ↦ by
        rcases w with x | y
        · simp only [J, edgeRev_ribbonJoin_inl, f, M₁.componentOf_edgeRev]
        · simp only [J, edgeRev_ribbonJoin_inr, f, M₂.componentOf_edgeRev])
      hg v
    have hgu' : g v = u := hgu
    rwa [hgu'] at hres
  let e : J.ConnectedComponent ≃
      M₁.ConnectedComponent ⊕ {c : M₂.ConnectedComponent // ¬ (c = M₂.componentOf d₂)} :=
    { toFun := Quotient.lift f fun u v hz ↦ hf_inv u v (Quotient.sound hz)
      invFun := Sum.elim
        (Quotient.lift (fun x ↦ J.componentOf (Sum.inl x))
          fun _ _ h ↦ hinl _ _ (Quotient.sound h))
        (fun c ↦ (Quotient.lift (fun y ↦ J.componentOf (Sum.inr y))
          fun _ _ h ↦ hinr _ _ (Quotient.sound h)) c.val)
      left_inv := fun q ↦ Quotient.inductionOn q fun z ↦ by
        rcases z with x | y
        · rfl
        · change Sum.elim _ _ (f (Sum.inr y)) = _
          dsimp only [f]
          split_ifs with h
          · exact hbridge.symm.trans (hinr _ _ h.symm)
          · rfl
      right_inv := fun s ↦ by
        rcases s with c₁ | ⟨c₂, hc₂⟩
        · refine Quotient.inductionOn c₁ fun _ ↦ rfl
        · refine Quotient.inductionOn c₂ (fun y hy ↦ ?_) hc₂
          change f (Sum.inr y) = _
          dsimp only [f]
          split_ifs with heq
          · exact False.elim (hy heq)
          · rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_subtype_compl] at hcard
  have huniq : Fintype.card {x : M₂.ConnectedComponent // x = M₂.componentOf d₂} = 1 :=
    Fintype.card_unique
  have hpos : 0 < Fintype.card M₂.ConnectedComponent :=
    Fintype.card_pos_iff.mpr ⟨M₂.componentOf d₂⟩
  rw [J.componentCount_def, M₁.componentCount_def, M₂.componentCount_def]
  change Fintype.card J.ConnectedComponent = _ at hcard
  omega

/-- Surface genus is strictly additive under vertex-gluing ribbon join:
`surfaceGenus (M₁.ribbonJoin M₂ d₁ d₂) = M₁.surfaceGenus + M₂.surfaceGenus`. -/
@[simp]
theorem surfaceGenus_ribbonJoin (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).surfaceGenus = M₁.surfaceGenus + M₂.surfaceGenus := by
  have h := (M₁.ribbonJoin M₂ d₁ d₂).two_mul_surfaceGenus_add_eulerChar
  have h1 := M₁.two_mul_surfaceGenus_add_eulerChar
  have h2 := M₂.two_mul_surfaceGenus_add_eulerChar
  have hc := M₁.componentCount_ribbonJoin M₂ d₁ d₂
  have hχ := M₁.eulerChar_ribbonJoin M₂ d₁ d₂
  omega

/-- Connectedness of `M₁.ribbonJoin M₂ d₁ d₂` is equivalent to connectedness of both factors. -/
theorem isConnected_ribbonJoin_iff (M₁ M₂ : RibbonGraph.{u}) (d₁ : M₁.D) (d₂ : M₂.D) :
    (M₁.ribbonJoin M₂ d₁ d₂).IsConnected ↔ M₁.IsConnected ∧ M₂.IsConnected := by
  rw [(M₁.ribbonJoin M₂ d₁ d₂).isConnected_iff_componentCount_eq_one,
    M₁.isConnected_iff_componentCount_eq_one, M₂.isConnected_iff_componentCount_eq_one]
  have hc := M₁.componentCount_ribbonJoin M₂ d₁ d₂
  have h1 : 0 < M₁.componentCount := by
    rw [M₁.componentCount_def]
    exact Fintype.card_pos_iff.mpr ⟨M₁.componentOf d₁⟩
  have h2 : 0 < M₂.componentCount := by
    rw [M₂.componentCount_def]
    exact Fintype.card_pos_iff.mpr ⟨M₂.componentOf d₂⟩
  omega

end RibbonJoin

end PaperLib.RibbonGraph
