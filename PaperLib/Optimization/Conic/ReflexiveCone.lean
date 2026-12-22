module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.PSeries

/-!
# Strong Dual Cones, Strict Dual Cones, and the Casini–Miglierina Theorem

This module develops the duality theory of proper convex cones (`ProperCone`) in real normed and
reflexive Banach spaces, culminating in the Casini–Miglierina characterization of the topological
interior of the strong dual cone:

1. **Strong dual and predual cones**: `ProperCone.strongDual` and `ProperCone.predual`, order and
   extremal laws, the bipolar identity `(K.strongDual).predual = K`, and the reflexive bidual
   identities `(L.predual).strongDual = L` and
   `(K.strongDual).strongDual.comap (NormedSpace.inclusionInDoubleDual ℝ E) = K`.
2. **Strict positive dual cone and coercivity**: `ProperCone.strictDual` (`C^{*s}`), convexity and
   cone-addition closure, uniform coercivity `r * ‖x‖ ≤ w x` for functionals
   `w ∈ interior (K.strongDual : Set (StrongDual ℝ E))`, the inclusion
   `interior K.strongDual ⊆ K.strictDual`, and boundedness of cone bases `{x ∈ K | w x = 1}`.
3. **Weak compactness and Casini–Miglierina theorem**: weak compactness of closed bounded convex
   sets in reflexive normed spaces
   (`NormedSpace.isCompact_toWeakSpace_of_isClosed_convex_isBounded`),
   weak compactness of cone bases (`ProperCone.isCompact_toWeakSpace_coneBase`), and the
   Casini–Miglierina equality `interior (K.strongDual : Set (StrongDual ℝ E)) = K.strictDual` when
   `E` is reflexive and `interior (K.strongDual : Set (StrongDual ℝ E))` is nonempty.
4. **Non-vacuity and sharpness witnesses**: positive and negative witnesses on
   `ProperCone.nonnegOrthant (Fin 2)` and an explicit Hilbert-space counterexample on
   `ProperCone.nonnegL2Cone` in `ℓ²(ℕ)` showing that nonemptiness of `interior K.strongDual` is
   essential in the Casini–Miglierina theorem.

## Main declarations

- `NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace`,
  `NormedSpace.isCompact_toWeakSpace_of_isClosed_convex_isBounded`.
- `ProperCone.strongDual`, `ProperCone.predual`, `ProperCone.predual_strongDual_eq`,
  `ProperCone.strongDual_predual_eq`, `ProperCone.strongDual_comap_inclusionInDoubleDual`.
- `ProperCone.strictDual`, `ProperCone.exists_pos_mul_norm_le_of_mem_interior_strongDual`,
  `ProperCone.interior_strongDual_subset_strictDual`,
  `ProperCone.isBounded_coneBase_of_mem_interior_strongDual`.
- `ProperCone.isCompact_toWeakSpace_coneBase`, `ProperCone.interior_strongDual_eq_strictDual`.
- `ProperCone.exists_mem_interior_strongDual_nonnegOrthant`,
  `ProperCone.zero_notMem_strictDual_nonnegOrthant`, `ProperCone.nonnegL2Cone`,
  `ProperCone.exists_mem_strictDual_and_interior_strongDual_eq_empty_nonnegL2Cone`.

## References

* Nikos Dimou, *On the Equivalence of Zero-Sum Games and Conic Programs*, arXiv:2302.03066
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal RealInnerProductSpace

namespace NormedSpace

/-- Every complete real inner product space is reflexive: the canonical inclusion into the double
strong dual is bijective. -/
theorem bijective_inclusionInDoubleDual_of_innerProductSpace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Bijective (inclusionInDoubleDual ℝ H) := by
  refine ⟨(inclusionInDoubleDualLi (𝕜 := ℝ) (E := H)).injective, fun Φ ↦ ?_⟩
  let toDualCLE : H ≃L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let Ψ : StrongDual ℝ H := Φ.comp toDualCLE.toContinuousLinearMap
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hy : InnerProductSpace.toDual ℝ H y = f :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply f
  calc
    inclusionInDoubleDual ℝ H ((InnerProductSpace.toDual ℝ H).symm Ψ) f
      = f ((InnerProductSpace.toDual ℝ H).symm Ψ) := rfl
    _ = ⟪y, (InnerProductSpace.toDual ℝ H).symm Ψ⟫ := by
      rw [← hy, InnerProductSpace.toDual_apply_apply]
    _ = ⟪(InnerProductSpace.toDual ℝ H).symm Ψ, y⟫ := real_inner_comm _ _
    _ = Ψ y := InnerProductSpace.toDual_symm_apply
    _ = Φ (InnerProductSpace.toDual ℝ H y) := rfl
    _ = Φ f := by rw [hy]

/-- In a reflexive real normed space, the image in `WeakSpace ℝ E` of every closed, convex, and
bounded subset of `E` is weakly compact. -/
theorem isCompact_toWeakSpace_of_isClosed_convex_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrefl : Function.Bijective (inclusionInDoubleDual ℝ E))
    {S : Set E} (hclosed : IsClosed S) (hconv : Convex ℝ S) (hbdd : Bornology.IsBounded S) :
    IsCompact (toWeakSpace ℝ E '' S) := by
  have hcomp := isCompact_closure_of_isBounded (𝕜 := ℝ) (X := E) (S := toWeakSpace ℝ E '' S)
    (by rwa [Set.preimage_image_eq S (toWeakSpace ℝ E).injective]) (by
      refine (Set.subset_univ _).trans_eq (Function.Surjective.range_eq ?_).symm
      intro w
      obtain ⟨x, hx⟩ := hrefl.surjective (StrongDual.toWeakDual.symm w)
      refine ⟨toWeakSpace ℝ E x, ?_⟩
      exact (congrArg StrongDual.toWeakDual hx).trans (StrongDual.toWeakDual.apply_symm_apply w))
  rwa [← hconv.toWeakSpace_closure ℝ, hclosed.closure_eq] at hcomp

end NormedSpace

namespace ProperCone

/-! ### Strong dual cone and predual cone -/

section StrongDualSeminormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strong dual cone `K^* = {f ∈ E^* | ∀ x ∈ K, 0 ≤ f x}` of a proper cone `K` in a real
seminormed space. -/
def strongDual (K : ProperCone ℝ E) : ProperCone ℝ (StrongDual ℝ E) where
  carrier := {f : StrongDual ℝ E | ∀ ⦃x : E⦄, x ∈ K → 0 ≤ f x}
  add_mem' {f g} hf hg x hx := add_nonneg (hf hx) (hg hx)
  zero_mem' _ _ := le_rfl
  smul_mem' c {f} hf x hx := mul_nonneg c.val_nonneg (hf hx)
  isClosed' := by
    rw [show {f : StrongDual ℝ E | ∀ ⦃x : E⦄, x ∈ K → 0 ≤ f x} =
      ⋂ x : ↥(K : Set E), {f : StrongDual ℝ E | 0 ≤ f x.val} by ext; simp]
    exact isClosed_iInter fun x ↦
      isClosed_Ici.preimage (ContinuousLinearMap.apply ℝ ℝ x.val).continuous

/-- Definitional carrier equality for `ProperCone.strongDual`. -/
lemma strongDual_def (K : ProperCone ℝ E) :
    (K.strongDual : Set (StrongDual ℝ E)) = {f : StrongDual ℝ E | ∀ ⦃x : E⦄, x ∈ K → 0 ≤ f x} :=
  rfl

/-- Membership in `K.strongDual` means nonnegativity on every vector in `K`. -/
@[simp, grind =] lemma mem_strongDual {K : ProperCone ℝ E} {f : StrongDual ℝ E} :
    f ∈ K.strongDual ↔ ∀ ⦃x : E⦄, x ∈ K → 0 ≤ f x := .rfl

/-- Taking the strong dual cone is antitone with respect to cone inclusion. -/
theorem strongDual_antitone : Antitone (strongDual (E := E)) :=
  fun _ _ h _ hf _ hx ↦ hf (h hx)

/-- The strong dual cone of the zero cone `⊥` is the total cone `⊤`. -/
@[simp] theorem strongDual_bot [T1Space E] : (⊥ : ProperCone ℝ E).strongDual = ⊤ := by
  ext f; simp

/-- The strong dual cone of the total cone `⊤` is the zero cone `⊥`. -/
@[simp] theorem strongDual_top : (⊤ : ProperCone ℝ E).strongDual = ⊥ := by
  ext f
  rw [mem_strongDual, ClosedSubmodule.mem_bot]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  exact le_antisymm (neg_nonneg.mp (by simpa using h (x := -x) trivial)) (h trivial)

/-- The predual cone `L_* = {x ∈ E | ∀ f ∈ L, 0 ≤ f x}` of a proper cone `L` in `StrongDual ℝ E`. -/
def predual (L : ProperCone ℝ (StrongDual ℝ E)) : ProperCone ℝ E where
  carrier := {x : E | ∀ ⦃f : StrongDual ℝ E⦄, f ∈ L → 0 ≤ f x}
  add_mem' {x y} hx hy f hf := by rw [map_add]; exact add_nonneg (hx hf) (hy hf)
  zero_mem' _ _ := by simp
  smul_mem' c {x} hx f hf := by
    change 0 ≤ f ((c : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.val_nonneg (hx hf)
  isClosed' := by
    rw [show {x : E | ∀ ⦃f : StrongDual ℝ E⦄, f ∈ L → 0 ≤ f x} =
      ⋂ f : ↥(L : Set (StrongDual ℝ E)), {x : E | 0 ≤ f.val x} by ext; simp]
    exact isClosed_iInter fun f ↦ isClosed_Ici.preimage f.val.continuous

/-- Definitional carrier equality for `ProperCone.predual`. -/
lemma predual_def (L : ProperCone ℝ (StrongDual ℝ E)) :
    (L.predual : Set E) = {x : E | ∀ ⦃f : StrongDual ℝ E⦄, f ∈ L → 0 ≤ f x} := rfl

/-- Membership in `L.predual` means every functional in `L` evaluates nonnegatively at `x`. -/
@[simp, grind =] lemma mem_predual {L : ProperCone ℝ (StrongDual ℝ E)} {x : E} :
    x ∈ L.predual ↔ ∀ ⦃f : StrongDual ℝ E⦄, f ∈ L → 0 ≤ f x := .rfl

/-- Taking the predual cone is antitone with respect to cone inclusion. -/
theorem predual_antitone : Antitone (predual (E := E)) :=
  fun _ _ h _ hx _ hf ↦ hx (h hf)

/-- Every proper cone is contained in the predual of its strong dual cone. -/
theorem subset_predual_strongDual (K : ProperCone ℝ E) : K ≤ K.strongDual.predual :=
  fun _ hx _ hf ↦ hf hx

end StrongDualSeminormed

section StrongDualNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bipolar theorem for strong dual cones in real normed spaces: `K.strongDual.predual = K`. -/
@[simp] theorem predual_strongDual_eq (K : ProperCone ℝ E) : K.strongDual.predual = K := by
  refine le_antisymm (fun x hx ↦ ?_) K.subset_predual_strongDual
  by_contra hxK
  obtain ⟨f, hfK, hfx⟩ := K.hyperplane_separation_point hxK
  exact absurd (hx (mem_strongDual.mpr hfK)) hfx.not_ge

/-- In a reflexive real normed space, `L.predual.strongDual = L` for every proper cone `L` in
`StrongDual ℝ E`. -/
@[simp] theorem strongDual_predual_eq
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E))
    (L : ProperCone ℝ (StrongDual ℝ E)) : L.predual.strongDual = L := by
  refine le_antisymm (fun f hf ↦ ?_) (fun f hf x hx ↦ hx hf)
  by_contra hfL
  obtain ⟨Φ, hΦL, hΦf⟩ := L.hyperplane_separation_point hfL
  obtain ⟨x, hx⟩ := hrefl.surjective Φ
  have hxL : x ∈ L.predual := fun g hg ↦ by
    have hgx : g x = Φ g := by
      simpa [NormedSpace.dual_def] using congrFun (congrArg DFunLike.coe hx) g
    rw [hgx]
    exact hΦL g hg
  have hfx : f x = Φ f := by
    simpa [NormedSpace.dual_def] using congrFun (congrArg DFunLike.coe hx) f
  have h0 : 0 ≤ f x := hf hxL
  rw [hfx] at h0
  exact hΦf.not_ge h0

/-- The bidual cone `K.strongDual.strongDual` pulls back to `K` under `inclusionInDoubleDual`. -/
@[simp] theorem strongDual_comap_inclusionInDoubleDual (K : ProperCone ℝ E) :
    K.strongDual.strongDual.comap (NormedSpace.inclusionInDoubleDual ℝ E) = K := by
  ext x
  rw [mem_comap, mem_strongDual]
  simp_rw [NormedSpace.dual_def]
  rw [← mem_predual, predual_strongDual_eq]

end StrongDualNormed

/-! ### Strict dual cone and coercivity of interior functionals -/

section StrictDual
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strict positive dual cone `C^{*s} = {f ∈ E^* | ∀ x ∈ C, x ≠ 0 → 0 < f x}`. -/
def strictDual (C : ProperCone ℝ E) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | ∀ ⦃x : E⦄, x ∈ C → x ≠ 0 → 0 < f x}

/-- Definitional equality for `ProperCone.strictDual`. -/
lemma strictDual_def (C : ProperCone ℝ E) :
    C.strictDual = {f : StrongDual ℝ E | ∀ ⦃x : E⦄, x ∈ C → x ≠ 0 → 0 < f x} := rfl

/-- Membership in `C.strictDual` means strict positivity on every nonzero element of `C`. -/
@[simp, grind =] lemma mem_strictDual {C : ProperCone ℝ E} {f : StrongDual ℝ E} :
    f ∈ C.strictDual ↔ ∀ ⦃x : E⦄, x ∈ C → x ≠ 0 → 0 < f x := .rfl

/-- Every functional in the strict dual cone belongs to the strong dual cone. -/
theorem strictDual_subset_strongDual (C : ProperCone ℝ E) :
    C.strictDual ⊆ (C.strongDual : Set (StrongDual ℝ E)) := by
  intro f hf x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · exact (hf hx hx0).le

/-- The strict dual cone is convex. -/
theorem convex_strictDual (C : ProperCone ℝ E) : Convex ℝ C.strictDual := by
  intro f hf g hg a b ha hb hab x hx hx0
  simp only [add_apply, smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; rw [hab]; simpa using hg hx hx0
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hf hx hx0))
      (mul_nonneg hb (hg hx hx0).le)

/-- `C.strictDual` is closed under addition. -/
theorem add_mem_strictDual {C : ProperCone ℝ E} {f g : StrongDual ℝ E}
    (hf : f ∈ C.strictDual) (hg : g ∈ C.strictDual) : f + g ∈ C.strictDual :=
  fun _ hx hx0 ↦ add_pos (hf hx hx0) (hg hx hx0)

/-- `C.strictDual` is closed under positive scalar multiplication. -/
theorem smul_mem_strictDual {C : ProperCone ℝ E} {c : ℝ} (hc : 0 < c) {f : StrongDual ℝ E}
    (hf : f ∈ C.strictDual) : c • f ∈ C.strictDual :=
  fun _ hx hx0 ↦ mul_pos hc (hf hx hx0)

/-- Adding a functional from `C.strongDual` to a functional in `C.strictDual` stays in
`C.strictDual`. -/
theorem add_mem_strictDual_of_strongDual {C : ProperCone ℝ E} {f g : StrongDual ℝ E}
    (hf : f ∈ C.strictDual) (hg : g ∈ C.strongDual) : f + g ∈ C.strictDual :=
  fun _ hx hx0 ↦ add_pos_of_pos_of_nonneg (hf hx hx0) (hg hx)

end StrictDual

section InteriorCoercivity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Coercivity of interior dual functionals**: every functional `w` in the norm interior of
`K.strongDual` admits `r > 0` such that `r * ‖x‖ ≤ w x` for all `x ∈ K`. -/
theorem exists_pos_mul_norm_le_of_mem_interior_strongDual {K : ProperCone ℝ E}
    {w : StrongDual ℝ E} (hw : w ∈ interior (K.strongDual : Set (StrongDual ℝ E))) :
    ∃ r > 0, ∀ x ∈ K, r * ‖x‖ ≤ w x := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine ⟨ε / 2, half_pos hε, fun x hx ↦ ?_⟩
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ x
  have hmem : w - (ε / 2) • g ∈ K.strongDual := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (half_pos hε).le]
    calc
      ε / 2 * ‖g‖ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left hg_norm (half_pos hε).le
      _ = ε / 2 := mul_one _
      _ < ε := half_lt_self hε
  have h0 : 0 ≤ (w - (ε / 2) • g) x := hmem hx
  rw [sub_apply, smul_apply, smul_eq_mul, hg_eq, sub_nonneg] at h0
  exact h0

/-- Every functional in `interior (K.strongDual : Set (StrongDual ℝ E))` belongs to
`K.strictDual`. -/
theorem interior_strongDual_subset_strictDual (K : ProperCone ℝ E) :
    interior (K.strongDual : Set (StrongDual ℝ E)) ⊆ K.strictDual := by
  intro w hw x hx hx0
  obtain ⟨r, hr, hle⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hw
  exact (mul_pos hr (norm_pos_iff.mpr hx0)).trans_le (hle x hx)

/-- Adding an element of `K.strongDual` to an element of `interior K.strongDual` remains in
`interior K.strongDual`. -/
theorem add_mem_interior_strongDual_of_strongDual {K : ProperCone ℝ E} {w g : StrongDual ℝ E}
    (hw : w ∈ interior (K.strongDual : Set (StrongDual ℝ E))) (hg : g ∈ K.strongDual) :
    w + g ∈ interior (K.strongDual : Set (StrongDual ℝ E)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun u hu ↦ ?_⟩)
  have huw : u - g ∈ K.strongDual := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_right_comm]
    rw [Metric.mem_ball, dist_eq_norm, sub_add_eq_sub_sub] at hu
    exact hu)
  simpa using K.strongDual.add_mem huw hg

/-- `interior (K.strongDual : Set (StrongDual ℝ E))` is closed under addition. -/
theorem add_mem_interior_strongDual {K : ProperCone ℝ E} {w₁ w₂ : StrongDual ℝ E}
    (hw₁ : w₁ ∈ interior (K.strongDual : Set (StrongDual ℝ E)))
    (hw₂ : w₂ ∈ interior (K.strongDual : Set (StrongDual ℝ E))) :
    w₁ + w₂ ∈ interior (K.strongDual : Set (StrongDual ℝ E)) :=
  add_mem_interior_strongDual_of_strongDual hw₁ (interior_subset hw₂)

/-- `interior (K.strongDual : Set (StrongDual ℝ E))` is closed under positive scalar
multiplication. -/
theorem smul_mem_interior_strongDual {K : ProperCone ℝ E} {c : ℝ} (hc : 0 < c)
    {w : StrongDual ℝ E} (hw : w ∈ interior (K.strongDual : Set (StrongDual ℝ E))) :
    c • w ∈ interior (K.strongDual : Set (StrongDual ℝ E)) := by
  let e : StrongDual ℝ E ≃ₜ StrongDual ℝ E := Homeomorph.smulOfNeZero c hc.ne'
  refine interior_mono ?_ (by rw [← e.image_interior]; exact ⟨w, hw, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩
  exact K.strongDual.smul_mem hg hc.le

/-- Any functional `w ∈ interior (K.strongDual : Set (StrongDual ℝ E))` cuts a norm-bounded
base `{x ∈ K | w x = 1}` of `K`. -/
theorem isBounded_coneBase_of_mem_interior_strongDual {K : ProperCone ℝ E}
    {w : StrongDual ℝ E} (hw : w ∈ interior (K.strongDual : Set (StrongDual ℝ E))) :
    Bornology.IsBounded {x : E | x ∈ K ∧ w x = 1} := by
  obtain ⟨r, hr, hle⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hw
  refine Metric.isBounded_iff_subset_closedBall (0 : E) |>.mpr ⟨r⁻¹, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrx : r * ‖x‖ ≤ 1 := by simpa [hx.2] using hle x hx.1
  exact ((le_inv_mul_iff₀ hr).mpr (by simpa [mul_comm] using hrx)).trans_eq (mul_one _)

end InteriorCoercivity

/-! ### Weak compactness of cone bases and the Casini–Miglierina theorem -/

section CasiniMiglierina
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a reflexive real normed space, the cone base `{x ∈ K | w x = 1}` induced by any
`w ∈ interior (K.strongDual : Set (StrongDual ℝ E))` has compact image in `WeakSpace ℝ E`. -/
theorem isCompact_toWeakSpace_coneBase
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : ProperCone ℝ E} {w : StrongDual ℝ E}
    (hw : w ∈ interior (K.strongDual : Set (StrongDual ℝ E))) :
    IsCompact (toWeakSpace ℝ E '' {x : E | x ∈ K ∧ w x = 1}) := by
  have hclosed : IsClosed {x : E | x ∈ K ∧ w x = 1} :=
    K.isClosed.inter (isClosed_eq w.continuous continuous_const)
  have hconv : Convex ℝ {x : E | x ∈ K ∧ w x = 1} := by
    rw [show {x : E | x ∈ K ∧ w x = 1} = (K : Set E) ∩ {x : E | w x = 1} from rfl]
    refine K.convex.inter fun x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, mul_one, mul_one, hab]
  exact NormedSpace.isCompact_toWeakSpace_of_isClosed_convex_isBounded hrefl hclosed hconv
    (isBounded_coneBase_of_mem_interior_strongDual hw)

/-- **Casini–Miglierina Theorem**: in a reflexive real normed space `E`, if the strong dual cone
`K.strongDual` of a proper cone `K` has nonempty norm interior, then its norm interior coincides
with the strict positive dual cone `K.strictDual`. -/
theorem interior_strongDual_eq_strictDual
    (hrefl : Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ E))
    (K : ProperCone ℝ E)
    (hne : (interior (K.strongDual : Set (StrongDual ℝ E))).Nonempty) :
    interior (K.strongDual : Set (StrongDual ℝ E)) = K.strictDual := by
  refine le_antisymm K.interior_strongDual_subset_strictDual fun f hf ↦ ?_
  obtain ⟨w, hw⟩ := hne
  let B : Set E := {x : E | x ∈ K ∧ w x = 1}
  rcases B.eq_empty_or_nonempty with hB | hB
  · have hKbot : K = ⊥ := by
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      by_contra hx0
      have hwx : 0 < w x := K.interior_strongDual_subset_strictDual hw hx hx0
      have hmem : (w x)⁻¹ • x ∈ B := ⟨K.smul_mem hx (inv_nonneg.mpr hwx.le), by
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hwx.ne']⟩
      rw [hB] at hmem
      exact hmem
    have htop : K.strongDual = ⊤ := by rw [hKbot, strongDual_bot]
    rw [htop, ClosedSubmodule.coe_top, interior_univ]
    trivial
  · have hcomp : IsCompact (toWeakSpace ℝ E '' B) :=
      isCompact_toWeakSpace_coneBase hrefl hw
    let φ : WeakSpace ℝ E → ℝ := fun u ↦ WeakSpace.pairing ℝ E u f
    have hcont : ContinuousOn φ (toWeakSpace ℝ E '' B) :=
      (LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ E) (hB := WeakSpace.isWeak)
        f).continuousOn
    obtain ⟨u₀, hu₀, hmin⟩ := hcomp.exists_isMinOn (hB.image _) hcont
    obtain ⟨x₀, hx₀B, rfl⟩ := hu₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have h1 := hx₀B.2; rw [h0, map_zero] at h1; exact zero_ne_one h1
    set δ : ℝ := f x₀
    have hδ : 0 < δ := hf hx₀B.1 hx₀_ne
    have hle_base : ∀ x ∈ B, δ ≤ f x := fun x hx ↦ hmin ⟨x, hx, rfl⟩
    have hle_cone : ∀ x ∈ K, δ * w x ≤ f x := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hwx : 0 < w x := K.interior_strongDual_subset_strictDual hw hx hx0
        have hmem : (w x)⁻¹ • x ∈ B := ⟨K.smul_mem hx (inv_nonneg.mpr hwx.le), by
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hwx.ne']⟩
        have h1 := hle_base _ hmem
        rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hwx, mul_comm] at h1
        exact h1
    obtain ⟨r, hr, hcoerc⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hw
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨δ * r, mul_pos hδ hr, fun g hg x hx ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hg
    have hdiff : (f - g) x ≤ ‖f - g‖ * ‖x‖ := (le_abs_self _).trans ((f - g).le_opNorm x)
    have hfg : ‖f - g‖ * ‖x‖ ≤ (δ * r) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hg.le (norm_nonneg x)
    have hdx : (δ * r) * ‖x‖ ≤ f x := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hcoerc x hx) hδ.le).trans (hle_cone x hx)
    rw [sub_apply] at hdiff
    linarith

end CasiniMiglierina

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the sum functional lies in the interior of
`((ProperCone.positive ℝ (Fin 2 → ℝ)).comap (EuclideanSpace.equiv (Fin 2) ℝ : _)).strongDual`
and hence in its strict dual cone. -/
theorem exists_mem_interior_strongDual_nonnegOrthant :
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (ProperCone.positive ℝ (Fin 2 → ℝ)).comap
        (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
    ∃ w : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      w ∈ interior (K.strongDual : Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) ∧
      w ∈ K.strictDual := by
  let K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (ProperCone.positive ℝ (Fin 2 → ℝ)).comap
      (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
  let w : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0) +
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1)
  have hw : w ∈ interior (K.strongDual :
      Set (StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1, zero_lt_one, fun g hg x hx ↦ ?_⟩)
    rw [ProperCone.mem_comap, ProperCone.mem_positive] at hx
    have hx' : ∀ i : Fin 2, 0 ≤ x i := hx
    have hsq : ‖x‖ ^ 2 ≤ (w x) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w, add_apply, PiLp.proj_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [hx' 0, hx' 1]
    have hw_nonneg : 0 ≤ w x := by
      simp only [w, add_apply, PiLp.proj_apply]
      exact add_nonneg (hx' 0) (hx' 1)
    have hnorm_le : ‖x‖ ≤ w x := by
      rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq hw_nonneg]
      exact Real.sqrt_le_sqrt hsq
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hg
    have hdiff : (w - g) x ≤ ‖w - g‖ * ‖x‖ := (le_abs_self _).trans ((w - g).le_opNorm x)
    have hle1 : ‖w - g‖ * ‖x‖ ≤ 1 * ‖x‖ :=
      mul_le_mul_of_nonneg_right hg.le (norm_nonneg x)
    rw [sub_apply] at hdiff
    linarith
  exact ⟨w, hw, K.interior_strongDual_subset_strictDual hw⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: the zero functional does not belong to
`((ProperCone.positive ℝ (Fin 2 → ℝ)).comap (EuclideanSpace.equiv (Fin 2) ℝ : _)).strictDual`. -/
theorem zero_notMem_strictDual_nonnegOrthant :
    let K : ProperCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (ProperCone.positive ℝ (Fin 2 → ℝ)).comap
        (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
    (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) ∉ K.strictDual := by
  intro K h0
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hx : x ∈ K := by
    rw [ProperCone.mem_comap, ProperCone.mem_positive]
    intro _; exact zero_le_one
  have hx0 : x ≠ 0 := fun h ↦ by
    have h1 : x.ofLp 0 = 0 := by rw [h]; rfl
    simp [x] at h1
  have hlt := h0 hx hx0
  simp at hlt

/-- The nonnegative orthant cone `{x : ℓ²(ℕ) | ∀ n, 0 ≤ x n}` in the separable Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def nonnegL2Cone : ProperCone ℝ (lp (fun _ : ℕ ↦ ℝ) 2) where
  carrier := {x | ∀ n, 0 ≤ x n}
  add_mem' ha hb n := add_nonneg (ha n) (hb n)
  zero_mem' _ := le_rfl
  smul_mem' c _ ha n := mul_nonneg c.val_nonneg (ha n)
  isClosed' := by
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    rw [show {x : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n, 0 ≤ x n} =
      ⋂ n : ℕ, {x : lp (fun _ : ℕ ↦ ℝ) 2 | 0 ≤ x n} by ext; simp]
    exact isClosed_iInter fun n ↦
      isClosed_Ici.preimage (lp.lipschitzWith_one_eval (E := fun _ : ℕ ↦ ℝ) 2 n).continuous

/-- Definitional carrier equality for `ProperCone.nonnegL2Cone`. -/
lemma nonnegL2Cone_def :
    (nonnegL2Cone : Set (lp (fun _ : ℕ ↦ ℝ) 2)) = {x | ∀ n, 0 ≤ x n} := rfl

/-- Membership in `ProperCone.nonnegL2Cone` means every coordinate is nonnegative. -/
@[simp, grind =] lemma mem_nonnegL2Cone_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ nonnegL2Cone ↔ ∀ n, 0 ≤ x n := .rfl

/-- Sharpness of the nonemptiness hypothesis in the Casini–Miglierina theorem: in the reflexive
Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, the cone `nonnegL2Cone` has nonempty strict dual cone
`nonnegL2Cone.strictDual`, yet `interior (nonnegL2Cone.strongDual : Set _) = ∅`. -/
theorem exists_mem_strictDual_and_interior_strongDual_eq_empty_nonnegL2Cone :
    Function.Bijective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      nonnegL2Cone.strictDual.Nonempty ∧
      interior (nonnegL2Cone.strongDual :
        Set (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))) = ∅ := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hsumm : Summable (fun n : ℕ ↦ ‖(1 : ℝ) / ((n : ℝ) + 1)‖ ^ (2 : ℝ≥0∞).toReal) := by
    have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr one_lt_two
    refine h0.congr fun n ↦ ?_
    simp only [ENNReal.toReal_ofNat, one_div, Real.norm_eq_abs, abs_inv,
      Real.inv_rpow (abs_nonneg _)]
  let v : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ 1 / ((n : ℝ) + 1), memℓp_gen hsumm⟩
  let w : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := InnerProductSpace.toDual ℝ _ v
  refine ⟨NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace,
    ⟨w, fun x hx hx0 ↦ ?_⟩, ?_⟩
  · have hne : ∃ n, x n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx0 (lp.ext (funext hall))
    obtain ⟨n, hn⟩ := hne
    have hxn : 0 < x n := lt_of_le_of_ne (hx n) hn.symm
    have hv_pos : ∀ k : ℕ, 0 < v k := fun k ↦ by
      change 0 < (1 : ℝ) / ((k : ℝ) + 1)
      positivity
    have hs : Summable (fun k ↦ ⟪v k, x k⟫) := lp.summable_inner v x
    have hle : ⟪v n, x n⟫ ≤ ∑' k, ⟪v k, x k⟫ :=
      hs.le_tsum n fun k _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_nonneg (hx k) (hv_pos k).le
    have hterm : 0 < ⟪v n, x n⟫ := by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_pos hxn (hv_pos n)
    have hinner : w x = ∑' k, ⟪v k, x k⟫ := by
      rw [← lp.inner_eq_tsum v x]
      exact InnerProductSpace.toDual_apply_apply
    rw [hinner]
    exact hterm.trans_le hle
  · refine Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_
    obtain ⟨r, hr, hcoerc⟩ := exists_pos_mul_norm_le_of_mem_interior_strongDual hg
    let h : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ _).symm g
    have hs : Summable (fun n ↦ ‖h n‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp h).summable (by norm_num)
    have htend := hs.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (r ^ 2) (sq_pos_of_pos hr)
    have hN' : ‖h N‖ ^ (2 : ℝ) < r ^ 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖h N‖ ^ (2 : ℝ))] using
        hN N le_rfl
    have hN_lt : h N < r := by
      have hsq : (h N) ^ 2 < r ^ 2 := by simpa [Real.norm_eq_abs] using hN'
      nlinarith [sq_nonneg (h N), hr]
    have he_mem : lp.single 2 N (1 : ℝ) ∈ nonnegL2Cone := fun k ↦ by
      rcases eq_or_ne k N with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    have he_norm : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)‖ = 1 := by
      have hsq : ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, lp.inner_single_right (𝕜 := ℝ)]
        simp
      nlinarith [norm_nonneg (lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ))]
    have hge : r ≤ g (lp.single 2 N (1 : ℝ)) := by simpa [he_norm] using hcoerc _ he_mem
    have hval : g (lp.single 2 N (1 : ℝ)) = h N := by
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)
        (x := lp.single 2 N (1 : ℝ)) (y := g)]
      change ⟪h, lp.single (E := fun _ : ℕ ↦ ℝ) 2 N (1 : ℝ)⟫ = h N
      rw [lp.inner_single_right (𝕜 := ℝ) N (1 : ℝ) h]
      simp
    linarith

end Witnesses

end ProperCone
