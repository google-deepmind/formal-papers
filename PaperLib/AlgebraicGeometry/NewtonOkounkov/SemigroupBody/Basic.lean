module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.Convex.Cone.Closure
public import TauCeti.Geometry.Convex.Cone.Slice

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Graded Semigroups, Okounkov Cones, and Newton–Okounkov Bodies

Given an additive commutative monoid `M`, a real vector space `E`, a graded additive submonoid
`S : AddSubmonoid (M × ℕ)`, and an additive homomorphism `ι : M →+ E`, this module constructs
`S.gradedLevel m`, `S.veronese p`, `S.scaledLevel ι m = (m : ℝ)⁻¹ • (ι '' S_m)`,
`S.rescaledPoints ι`, `S.okounkovCone ι`, `S.newtonOkounkovCore ι`, and
`S.newtonOkounkovBody ι = closure (S.newtonOkounkovCore ι)`, and establishes directed convex-hull
unions, Minkowski superadditivity, Veronese homogeneity, rational density, height-one and
height-zero closed-cone slices, and `ConvexBody E` bundling.

## Main declarations

* `AddSubmonoid.gradedLevel`, `AddSubmonoid.HasZeroDegreeBase`, `AddSubmonoid.veronese`,
  `AddSubmonoid.okounkovEmbed`, `AddSubmonoid.scaledLevel`, `AddSubmonoid.rescaledPoints`,
  `AddSubmonoid.okounkovCone`, `AddSubmonoid.newtonOkounkovCore`,
  `AddSubmonoid.newtonOkounkovBody`: graded levels, zero-degree base, Veronese submonoids,
  positive-degree rescaled points, Okounkov cone, algebraic core, and closed body.
* `AddSubmonoid.scaledLevel_subset_mul`, `AddSubmonoid.newtonOkounkovCore_eq_iUnion_convexHull`,
  `AddSubmonoid.weighted_add_convexHull_scaledLevel_subset`,
  `AddSubmonoid.newtonOkounkovCore_add_subset`, `AddSubmonoid.newtonOkounkovBody_add_subset`,
  `AddSubmonoid.newtonOkounkovCore_veronese`, `AddSubmonoid.newtonOkounkovBody_veronese`,
  `AddSubmonoid.rat_combo_mem_rescaledPoints`,
  `AddSubmonoid.newtonOkounkovBody_eq_closure_rescaledPoints`,
  `AddSubmonoid.newtonOkounkovBody_eq_slice_closure_okounkovCone`,
  `AddSubmonoid.isExtreme_slice_closure_okounkovCone`,
  `AddSubmonoid.zero_slice_closure_okounkovCone_eq_singleton`, `AddSubmonoid.toConvexBody`:
  directed unions, superadditivity, Veronese homogeneity, rational density, height-one and
  height-zero closed-cone slices, and `ConvexBody E` bundling.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped Pointwise Topology

/-! ### 1. Graded Semigroups, Level Sets, Okounkov Cones, and Newton–Okounkov Bodies -/

namespace AddSubmonoid

section GradedSemigroup
variable {M : Type*} [AddCommMonoid M]

/-- The degree-`m` graded level set `{x : M | (x, m) ∈ S}` of `S : AddSubmonoid (M × ℕ)`. -/
def gradedLevel (S : AddSubmonoid (M × ℕ)) (m : ℕ) : Set M := {x : M | (x, m) ∈ S}

/-- Definitional unfolding of `S.gradedLevel m` as `{x : M | (x, m) ∈ S}`. -/
theorem gradedLevel_def (S : AddSubmonoid (M × ℕ)) (m : ℕ) :
    S.gradedLevel m = {x : M | (x, m) ∈ S} := rfl

/-- Membership in `S.gradedLevel m` holds iff `(x, m) ∈ S`. -/
@[simp, grind =] theorem mem_gradedLevel_iff {S : AddSubmonoid (M × ℕ)} {m : ℕ} {x : M} :
    x ∈ S.gradedLevel m ↔ (x, m) ∈ S := Iff.rfl

/-- Zero always belongs to the degree-zero graded level set `S.gradedLevel 0`. -/
theorem zero_mem_gradedLevel_zero (S : AddSubmonoid (M × ℕ)) : (0 : M) ∈ S.gradedLevel 0 :=
  S.zero_mem

/-- Taking degree-`m` graded level sets is monotone in the submonoid `S`. -/
@[gcongr] theorem gradedLevel_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂) (m : ℕ) :
    S₁.gradedLevel m ⊆ S₂.gradedLevel m := fun _ hx ↦ h hx

/-- Pointwise addition of `S.gradedLevel m` and `S.gradedLevel n` lands in degree `m + n`. -/
theorem gradedLevel_add_subset (S : AddSubmonoid (M × ℕ)) (m n : ℕ) :
    S.gradedLevel m + S.gradedLevel n ⊆ S.gradedLevel (m + n) :=
  fun _ ⟨_, hx, _, hy, hxy⟩ ↦ hxy ▸ S.add_mem hx hy

/-- Multiplying `x ∈ S.gradedLevel m` by `k : ℕ` yields `k • x ∈ S.gradedLevel (k * m)`. -/
theorem nsmul_mem_gradedLevel_mul (S : AddSubmonoid (M × ℕ)) {m : ℕ} {x : M}
    (hx : x ∈ S.gradedLevel m) (k : ℕ) : k • x ∈ S.gradedLevel (k * m) := by
  simpa only [mem_gradedLevel_iff, Prod.smul_mk, smul_eq_mul] using S.nsmul_mem hx k

/-- `S` has a **trivial zero-degree base** if `(x, 0) ∈ S` forces `x = 0`. -/
def HasZeroDegreeBase (S : AddSubmonoid (M × ℕ)) : Prop := ∀ x : M, (x, 0) ∈ S → x = 0

/-- Definitional unfolding of `S.HasZeroDegreeBase`. -/
theorem hasZeroDegreeBase_def (S : AddSubmonoid (M × ℕ)) :
    S.HasZeroDegreeBase = (∀ x : M, (x, 0) ∈ S → x = 0) := rfl

/-- `S.HasZeroDegreeBase` holds iff every `(x, 0) ∈ S` satisfies `x = 0`. -/
@[grind =] theorem hasZeroDegreeBase_iff {S : AddSubmonoid (M × ℕ)} :
    S.HasZeroDegreeBase ↔ ∀ x : M, (x, 0) ∈ S → x = 0 := Iff.rfl

/-- `S.HasZeroDegreeBase` holds iff the degree-zero level set `S.gradedLevel 0` equals `{0}`. -/
theorem hasZeroDegreeBase_iff_gradedLevel_zero_eq_singleton {S : AddSubmonoid (M × ℕ)} :
    S.HasZeroDegreeBase ↔ S.gradedLevel 0 = {0} :=
  ⟨fun h ↦ Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr (h x hx))
      (singleton_subset_iff.mpr S.zero_mem_gradedLevel_zero),
    fun h _ hx ↦ mem_singleton_iff.mp (h ▸ hx)⟩

/-- The bottom submonoid `⊥` has a trivial zero-degree base. -/
theorem HasZeroDegreeBase.bot : (⊥ : AddSubmonoid (M × ℕ)).HasZeroDegreeBase :=
  fun _ hx ↦ congrArg Prod.fst (AddSubmonoid.mem_bot.mp hx)

/-- `HasZeroDegreeBase` descends to submonoids. -/
theorem HasZeroDegreeBase.mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂)
    (h₂ : S₂.HasZeroDegreeBase) : S₁.HasZeroDegreeBase := fun x hx ↦ h₂ x (h hx)

/-- The `p`-th **Veronese submonoid** `{(x, m) | (x, p * m) ∈ S}` of `S : AddSubmonoid (M × ℕ)`. -/
def veronese (S : AddSubmonoid (M × ℕ)) (p : ℕ) : AddSubmonoid (M × ℕ) where
  carrier := {q : M × ℕ | (q.1, p * q.2) ∈ S}
  zero_mem' := by
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, mul_zero]
    exact S.zero_mem
  add_mem' ha hb := by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, mul_add]
    exact S.add_mem ha hb

/-- The underlying set of `S.veronese p` is `{q : M × ℕ | (q.1, p * q.2) ∈ S}`. -/
theorem coe_veronese (S : AddSubmonoid (M × ℕ)) (p : ℕ) :
    (S.veronese p : Set (M × ℕ)) = {q : M × ℕ | (q.1, p * q.2) ∈ S} := rfl

/-- Membership in `S.veronese p` holds iff `(q.1, p * q.2) ∈ S`. -/
@[simp, grind =] theorem mem_veronese_iff {S : AddSubmonoid (M × ℕ)} {p : ℕ} {q : M × ℕ} :
    q ∈ S.veronese p ↔ (q.1, p * q.2) ∈ S := Iff.rfl

/-- The degree-`m` level of `S.veronese p` equals `S.gradedLevel (p * m)`. -/
@[simp] theorem gradedLevel_veronese (S : AddSubmonoid (M × ℕ)) (p m : ℕ) :
    (S.veronese p).gradedLevel m = S.gradedLevel (p * m) := rfl

/-- The `1`-st Veronese submonoid `S.veronese 1` equals `S`. -/
@[simp] theorem veronese_one (S : AddSubmonoid (M × ℕ)) : S.veronese 1 = S :=
  AddSubmonoid.ext fun q ↦ by simp

/-- Iterated Veronese submonoids compose by multiplying the exponents. -/
theorem veronese_veronese (S : AddSubmonoid (M × ℕ)) (p q : ℕ) :
    (S.veronese p).veronese q = S.veronese (p * q) :=
  AddSubmonoid.ext fun r ↦ by simp [mul_assoc]

/-- `HasZeroDegreeBase` is preserved by every Veronese submonoid `S.veronese p`. -/
theorem HasZeroDegreeBase.veronese {S : AddSubmonoid (M × ℕ)} (h : S.HasZeroDegreeBase) (p : ℕ) :
    (S.veronese p).HasZeroDegreeBase := fun x hx ↦ h x (by simpa using hx)
end GradedSemigroup
section OkounkovEmbed
variable {M E : Type*} [AddCommMonoid M] [AddCommMonoid E]

/-- The canonical additive embedding `M × ℕ →+ E × ℝ` sending `(x, m)` to `(ι x, (m : ℝ))`. -/
def okounkovEmbed (ι : M →+ E) : M × ℕ →+ E × ℝ where
  toFun q := (ι q.1, (q.2 : ℝ))
  map_zero' := by simp
  map_add' a b := by ext <;> simp

/-- Definitional unfolding of `okounkovEmbed ι q` as `(ι q.1, (q.2 : ℝ))`. -/
theorem okounkovEmbed_def (ι : M →+ E) (q : M × ℕ) :
    okounkovEmbed ι q = (ι q.1, (q.2 : ℝ)) := rfl

/-- Evaluating `okounkovEmbed ι` at `(x, m)` yields `(ι x, (m : ℝ))`. -/
@[simp, grind =] theorem okounkovEmbed_apply (ι : M →+ E) (x : M) (m : ℕ) :
    okounkovEmbed ι (x, m) = (ι x, (m : ℝ)) := rfl

/-- The first coordinate of `okounkovEmbed ι q` is `ι q.1`. -/
@[simp] theorem fst_okounkovEmbed (ι : M →+ E) (q : M × ℕ) : (okounkovEmbed ι q).1 = ι q.1 := rfl

/-- The second coordinate of `okounkovEmbed ι q` is `(q.2 : ℝ)`. -/
@[simp] theorem snd_okounkovEmbed (ι : M →+ E) (q : M × ℕ) :
    (okounkovEmbed ι q).2 = (q.2 : ℝ) := rfl
end OkounkovEmbed
section RescaledAndCone
variable {M E : Type*} [AddCommMonoid M] [AddCommMonoid E] [Module ℝ E]

/-- The rescaled degree-`m` level set `(m : ℝ)⁻¹ • (ι '' S.gradedLevel m)` in `E`. -/
noncomputable def scaledLevel (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) (m : ℕ) : Set E :=
  ((m : ℝ)⁻¹) • (ι '' S.gradedLevel m)

/-- Definitional unfolding of `S.scaledLevel ι m` as `(m : ℝ)⁻¹ • (ι '' S.gradedLevel m)`. -/
theorem scaledLevel_def (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) (m : ℕ) :
    S.scaledLevel ι m = ((m : ℝ)⁻¹) • (ι '' S.gradedLevel m) := rfl

/-- `v ∈ S.scaledLevel ι m` holds iff `v = (m : ℝ)⁻¹ • ι x` for some `x ∈ S.gradedLevel m`. -/
@[simp, grind =] theorem mem_scaledLevel_iff {S : AddSubmonoid (M × ℕ)} {ι : M →+ E} {m : ℕ}
    {v : E} : v ∈ S.scaledLevel ι m ↔ ∃ x ∈ S.gradedLevel m, ((m : ℝ)⁻¹) • ι x = v := by
  simp only [scaledLevel, mem_smul_set, mem_image, exists_exists_and_eq_and]

/-- Rescaled degree-`m` level sets are monotone in the submonoid `S`. -/
@[gcongr] theorem scaledLevel_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂) (ι : M →+ E)
    (m : ℕ) : S₁.scaledLevel ι m ⊆ S₂.scaledLevel ι m :=
  smul_set_mono (image_mono (gradedLevel_mono h m))

/-- Positive-degree rescaled points `⋃ (m : ℕ) (_ : 1 ≤ m), S.scaledLevel ι m` (`1 ≤ m`). -/
noncomputable def rescaledPoints (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) : Set E :=
  ⋃ (m : ℕ) (_ : 1 ≤ m), S.scaledLevel ι m

/-- Definitional unfolding of `S.rescaledPoints ι` as the union of `S.scaledLevel ι m`
(`1 ≤ m`). -/
theorem rescaledPoints_def (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.rescaledPoints ι = ⋃ (m : ℕ) (_ : 1 ≤ m), S.scaledLevel ι m := rfl

/-- Membership in `S.rescaledPoints ι` holds iff `v = (m : ℝ)⁻¹ • ι x` for some `1 ≤ m` and
`x ∈ S.gradedLevel m`. -/
@[simp, grind =] theorem mem_rescaledPoints_iff {S : AddSubmonoid (M × ℕ)} {ι : M →+ E} {v : E} :
    v ∈ S.rescaledPoints ι ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ x ∈ S.gradedLevel m, ((m : ℝ)⁻¹) • ι x = v := by
  simp only [rescaledPoints, mem_iUnion, mem_scaledLevel_iff, exists_prop]

/-- Every rescaled level `S.scaledLevel ι m` (`1 ≤ m`) is a subset of `S.rescaledPoints ι`. -/
theorem scaledLevel_subset_rescaledPoints (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {m : ℕ}
    (hm : 1 ≤ m) : S.scaledLevel ι m ⊆ S.rescaledPoints ι :=
  fun _ hv ↦ mem_iUnion₂.mpr ⟨m, hm, hv⟩

/-- Positive-degree rescaled points are monotone in the submonoid `S`. -/
@[gcongr] theorem rescaledPoints_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂) (ι : M →+ E) :
    S₁.rescaledPoints ι ⊆ S₂.rescaledPoints ι :=
  iUnion₂_mono fun m _ ↦ scaledLevel_mono h ι m

/-- The **Okounkov cone** `PointedCone.hull ℝ (okounkovEmbed ι '' S)` in `E × ℝ`. -/
def okounkovCone (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) : PointedCone ℝ (E × ℝ) :=
  PointedCone.hull ℝ (okounkovEmbed ι '' (S : Set (M × ℕ)))

/-- Definitional unfolding of `S.okounkovCone ι` as `PointedCone.hull ℝ (okounkovEmbed ι '' S)`. -/
theorem okounkovCone_def (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.okounkovCone ι = PointedCone.hull ℝ (okounkovEmbed ι '' (S : Set (M × ℕ))) := rfl

/-- The embedded image `okounkovEmbed ι q` of any `q ∈ S` lies in `S.okounkovCone ι`. -/
theorem okounkovEmbed_mem_okounkovCone {S : AddSubmonoid (M × ℕ)} (ι : M →+ E) {q : M × ℕ}
    (hq : q ∈ S) : okounkovEmbed ι q ∈ S.okounkovCone ι := PointedCone.subset_hull ⟨q, hq, rfl⟩

/-- The Okounkov cone `S.okounkovCone ι` is monotone in the submonoid `S`. -/
@[gcongr] theorem okounkovCone_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂) (ι : M →+ E) :
    S₁.okounkovCone ι ≤ S₂.okounkovCone ι := Submodule.span_mono (image_mono h)

/-- Every point of `S.okounkovCone ι` has nonnegative height in its second coordinate. -/
theorem snd_nonneg_of_mem_okounkovCone {S : AddSubmonoid (M × ℕ)} {ι : M →+ E} {p : E × ℝ}
    (hp : p ∈ S.okounkovCone ι) : 0 ≤ p.2 :=
  Submodule.span_induction (fun _ ⟨q, _, hq⟩ ↦ hq ▸ Nat.cast_nonneg q.2) (by simp)
    (fun _ _ _ _ ha hb ↦ add_nonneg ha hb) (fun c _ _ ha ↦ mul_nonneg c.val_nonneg ha) hp

/-- Every `u ∈ S.rescaledPoints ι` embeds at height `1` into `S.okounkovCone ι`. -/
theorem mem_okounkovCone_one_of_mem_rescaledPoints {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    {u : E} (hu : u ∈ S.rescaledPoints ι) : (u, (1 : ℝ)) ∈ S.okounkovCone ι := by
  obtain ⟨m, hm, x, hx, rfl⟩ := mem_rescaledPoints_iff.mp hu
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  convert PointedCone.smul_mem (S.okounkovCone ι)
    (inv_nonneg.mpr (Nat.cast_nonneg m)) (okounkovEmbed_mem_okounkovCone ι hx) using 1
  exact Prod.ext rfl (by simp [hm0])

/-- The Okounkov cone of `AddSubmonoid.closure s` is generated by `okounkovEmbed ι '' s`. -/
theorem okounkovCone_closure_eq_hull (s : Set (M × ℕ)) (ι : M →+ E) :
    (AddSubmonoid.closure s).okounkovCone ι = PointedCone.hull ℝ (okounkovEmbed ι '' s) := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (image_mono AddSubmonoid.subset_closure))
  rintro _ ⟨q, hq, rfl⟩
  exact AddSubmonoid.closure_induction (fun x hx ↦ PointedCone.subset_hull ⟨x, hx, rfl⟩)
    ((map_zero (okounkovEmbed ι)).symm ▸ (PointedCone.hull ℝ _).zero_mem)
    (fun x y _ _ hx hy ↦ (map_add (okounkovEmbed ι) x y).symm ▸
      (PointedCone.hull ℝ _).add_mem hx hy) hq

/-- The algebraic **Newton–Okounkov core** `convexHull ℝ (S.rescaledPoints ι)`. -/
noncomputable def newtonOkounkovCore (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) : Set E :=
  convexHull ℝ (S.rescaledPoints ι)

/-- Definitional unfolding of `S.newtonOkounkovCore ι` as `convexHull ℝ (S.rescaledPoints ι)`. -/
theorem newtonOkounkovCore_def (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovCore ι = convexHull ℝ (S.rescaledPoints ι) := rfl

/-- The rescaled points `S.rescaledPoints ι` are contained in `S.newtonOkounkovCore ι`. -/
theorem rescaledPoints_subset_newtonOkounkovCore (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.rescaledPoints ι ⊆ S.newtonOkounkovCore ι := subset_convexHull ℝ _

/-- `S.newtonOkounkovCore ι` is convex over `ℝ`. -/
theorem convex_newtonOkounkovCore (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    Convex ℝ (S.newtonOkounkovCore ι) := convex_convexHull ℝ _

/-- The algebraic Newton–Okounkov core `S.newtonOkounkovCore ι` is monotone in `S`. -/
@[gcongr] theorem newtonOkounkovCore_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂)
    (ι : M →+ E) : S₁.newtonOkounkovCore ι ⊆ S₂.newtonOkounkovCore ι :=
  convexHull_mono (rescaledPoints_mono h ι)

/-- Every point of `S.newtonOkounkovCore ι` lies in the height-one slice of `S.okounkovCone ι`. -/
theorem mem_okounkovCone_one_of_mem_newtonOkounkovCore {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    {v : E} (hv : v ∈ S.newtonOkounkovCore ι) : (v, (1 : ℝ)) ∈ S.okounkovCone ι :=
  convexHull_min (fun _ hu ↦ mem_okounkovCone_one_of_mem_rescaledPoints hu)
    (PointedCone.convex_slice (S.okounkovCone ι) 1) hv

section Topological
variable [TopologicalSpace E]

/-- The **Newton–Okounkov body** `closure (S.newtonOkounkovCore ι)` of `(S, ι)`. -/
noncomputable def newtonOkounkovBody (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) : Set E :=
  _root_.closure (S.newtonOkounkovCore ι)

/-- Definitional unfolding of `S.newtonOkounkovBody ι` as `closure (S.newtonOkounkovCore ι)`. -/
theorem newtonOkounkovBody_def (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovBody ι = _root_.closure (S.newtonOkounkovCore ι) := rfl

/-- The algebraic core `S.newtonOkounkovCore ι` is contained in `S.newtonOkounkovBody ι`. -/
theorem newtonOkounkovCore_subset_newtonOkounkovBody (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovCore ι ⊆ S.newtonOkounkovBody ι := _root_.subset_closure

/-- The rescaled points `S.rescaledPoints ι` are contained in `S.newtonOkounkovBody ι`. -/
theorem rescaledPoints_subset_newtonOkounkovBody (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.rescaledPoints ι ⊆ S.newtonOkounkovBody ι :=
  (S.rescaledPoints_subset_newtonOkounkovCore ι).trans _root_.subset_closure

/-- The Newton–Okounkov body `S.newtonOkounkovBody ι` is closed. -/
theorem isClosed_newtonOkounkovBody (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    IsClosed (S.newtonOkounkovBody ι) := isClosed_closure

/-- The Newton–Okounkov body `S.newtonOkounkovBody ι` is monotone in the submonoid `S`. -/
@[gcongr] theorem newtonOkounkovBody_mono {S₁ S₂ : AddSubmonoid (M × ℕ)} (h : S₁ ≤ S₂)
    (ι : M →+ E) : S₁.newtonOkounkovBody ι ⊆ S₂.newtonOkounkovBody ι :=
  _root_.closure_mono (newtonOkounkovCore_mono h ι)

/-- `S.newtonOkounkovBody ι` is convex under continuous addition and constant `ℝ`-scaling. -/
theorem convex_newtonOkounkovBody [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) : Convex ℝ (S.newtonOkounkovBody ι) := by
  intro x hx y hy a b ha hb hab
  have hf : Continuous (Function.uncurry fun x' y' : E ↦ a • x' + b • y') :=
    (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  exact map_mem_closure₂ (f := fun x' y' : E ↦ a • x' + b • y') hf hx hy fun x' hx' y' hy' ↦
    (S.convex_newtonOkounkovCore ι) hx' hy' ha hb hab
end Topological
end RescaledAndCone

/-! ### 2. Directed Convex Hulls, Superadditivity, Veronese Homogeneity, and Cone Slices -/

section DirectedAndVeronese
variable {M E : Type*} [AddCommMonoid M] [AddCommMonoid E] [Module ℝ E]

/-- Rescaled level sets grow along positive multiples (`1 ≤ m, k`). -/
theorem scaledLevel_subset_mul (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) : S.scaledLevel ι m ⊆ S.scaledLevel ι (k * m) := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_scaledLevel_iff.mp hv
  refine mem_scaledLevel_iff.mpr ⟨k • x, S.nsmul_mem_gradedLevel_mul hx k, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, mul_inv, smul_smul]
  congr 1
  field_simp

/-- `S.newtonOkounkovCore ι` equals the directed union of `convexHull ℝ (S.scaledLevel ι m)`. -/
theorem newtonOkounkovCore_eq_iUnion_convexHull (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovCore ι = ⋃ (m : ℕ) (_ : 1 ≤ m), convexHull ℝ (S.scaledLevel ι m) := by
  refine Subset.antisymm (convexHull_min (iUnion₂_mono fun m _ ↦ subset_convexHull ℝ _) ?_)
    (iUnion₂_subset fun m hm ↦ convexHull_mono (S.scaledLevel_subset_rescaledPoints ι hm))
  have hconv : Convex ℝ (⋃ p : {m : ℕ // 1 ≤ m}, convexHull ℝ (S.scaledLevel ι p.val)) := by
    refine Directed.convex_iUnion ?_ (fun _ ↦ convex_convexHull ℝ _)
    exact fun p₁ p₂ ↦ ⟨⟨p₁.val * p₂.val, Nat.mul_le_mul p₁.property p₂.property⟩,
      convexHull_mono (by simpa only [mul_comm] using
        S.scaledLevel_subset_mul ι p₁.property p₂.property),
      convexHull_mono (S.scaledLevel_subset_mul ι p₂.property p₁.property)⟩
  simpa only [iUnion_subtype] using hconv

/-- Rescaled levels of `S.veronese p` scale by `(p : ℝ)` (`1 ≤ p`). -/
theorem scaledLevel_veronese (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {p : ℕ} (hp : 1 ≤ p)
    (m : ℕ) : (S.veronese p).scaledLevel ι m = (p : ℝ) • S.scaledLevel ι (p * m) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaledLevel_def, gradedLevel_veronese, scaledLevel_def, smul_smul, Nat.cast_mul, mul_inv]
  congr 1
  field_simp

/-- Rescaled points of `S.veronese p` (`1 ≤ p`) equal `(p : ℝ) • S.rescaledPoints ι`. -/
theorem rescaledPoints_veronese (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {p : ℕ} (hp : 1 ≤ p) :
    (S.veronese p).rescaledPoints ι = (p : ℝ) • S.rescaledPoints ι := by
  refine Subset.antisymm (iUnion₂_subset fun m hm ↦ ?_) ?_
  · rw [S.scaledLevel_veronese ι hp m]
    exact smul_set_mono (S.scaledLevel_subset_rescaledPoints ι (Nat.mul_le_mul hp hm))
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨m, hm, hv_m⟩ := mem_iUnion₂.mp hv
    have hmem : (p : ℝ) • v ∈ (p : ℝ) • S.scaledLevel ι (p * m) :=
      smul_mem_smul_set (S.scaledLevel_subset_mul ι hm hp hv_m)
    rw [← S.scaledLevel_veronese ι hp m] at hmem
    exact (S.veronese p).scaledLevel_subset_rescaledPoints ι hm hmem

/-- Veronese homogeneity of `newtonOkounkovCore` (`1 ≤ p`). -/
theorem newtonOkounkovCore_veronese (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {p : ℕ}
    (hp : 1 ≤ p) : (S.veronese p).newtonOkounkovCore ι = (p : ℝ) • S.newtonOkounkovCore ι := by
  rw [newtonOkounkovCore, S.rescaledPoints_veronese ι hp, convexHull_smul, newtonOkounkovCore]

/-- Veronese homogeneity of `newtonOkounkovBody` (`1 ≤ p`). -/
theorem newtonOkounkovBody_veronese [TopologicalSpace E] [ContinuousConstSMul ℝ E]
    (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {p : ℕ} (hp : 1 ≤ p) :
    (S.veronese p).newtonOkounkovBody ι = (p : ℝ) • S.newtonOkounkovBody ι := by
  let u : ℝˣ := (Ne.isUnit (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))).unit
  have hu : ∀ s : Set E, (p : ℝ) • s = u • s := fun _ ↦ rfl
  rw [newtonOkounkovBody, S.newtonOkounkovCore_veronese ι hp, hu, closure_smul, ← hu,
    newtonOkounkovBody]
end DirectedAndVeronese
section Superadditivity
variable {M E : Type*} [AddCommMonoid M] [AddCommGroup E] [Module ℝ E]

/-- Weighted Minkowski superadditivity of rescaled level sets for `1 ≤ m` and `1 ≤ n`. -/
theorem weighted_add_scaledLevel_subset (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) / (m + n : ℝ)) • S.scaledLevel ι m +
        ((n : ℝ) / (m + n : ℝ)) • S.scaledLevel ι n ⊆ S.scaledLevel ι (m + n) := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := mem_scaledLevel_iff.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_scaledLevel_iff.mp hw
  refine mem_scaledLevel_iff.mpr ⟨x + y, S.gradedLevel_add_subset m n ⟨x, hx, y, hy, rfl⟩, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmn0 : (m : ℝ) + (n : ℝ) ≠ 0 := by positivity
  simp only [map_add, Nat.cast_add, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp

/-- Minkowski superadditivity of the convex hulls of rescaled level sets (`1 ≤ m, n`). -/
theorem weighted_add_convexHull_scaledLevel_subset (S : AddSubmonoid (M × ℕ)) (ι : M →+ E)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((m : ℝ) / (m + n : ℝ)) • convexHull ℝ (S.scaledLevel ι m) +
        ((n : ℝ) / (m + n : ℝ)) • convexHull ℝ (S.scaledLevel ι n) ⊆
      convexHull ℝ (S.scaledLevel ι (m + n)) := by
  rw [← convexHull_smul, ← convexHull_smul, ← convexHull_add]
  exact convexHull_mono (S.weighted_add_scaledLevel_subset ι hm hn)

/-- Pointwise superadditivity of rescaled points from levelwise graded-sum inclusions. -/
theorem rescaledPoints_add_subset {S₁ S₂ S₃ : AddSubmonoid (M × ℕ)} (ι : M →+ E)
    (h : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m) :
    S₁.rescaledPoints ι + S₂.rescaledPoints ι ⊆ S₃.rescaledPoints ι := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  obtain ⟨m, hm, hu_m⟩ := mem_iUnion₂.mp hu
  obtain ⟨n, hn, hv_n⟩ := mem_iUnion₂.mp hv
  have hmn : 1 ≤ m * n := Nat.mul_le_mul hm hn
  have hsub₁ : S₁.scaledLevel ι m ⊆ S₁.scaledLevel ι (m * n) := by
    simpa only [mul_comm] using S₁.scaledLevel_subset_mul ι hm hn
  obtain ⟨x, hx, rfl⟩ := mem_scaledLevel_iff.mp (hsub₁ hu_m)
  obtain ⟨y, hy, rfl⟩ := mem_scaledLevel_iff.mp (S₂.scaledLevel_subset_mul ι hn hm hv_n)
  refine S₃.scaledLevel_subset_rescaledPoints ι hmn (mem_scaledLevel_iff.mpr
    ⟨x + y, h (m * n) hmn ⟨x, hx, y, hy, rfl⟩, ?_⟩)
  rw [map_add, smul_add]

/-- Semigroup-sum superadditivity of algebraic Newton–Okounkov cores. -/
theorem newtonOkounkovCore_add_subset {S₁ S₂ S₃ : AddSubmonoid (M × ℕ)} (ι : M →+ E)
    (h : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m) :
    S₁.newtonOkounkovCore ι + S₂.newtonOkounkovCore ι ⊆ S₃.newtonOkounkovCore ι := by
  rw [newtonOkounkovCore, newtonOkounkovCore, ← convexHull_add]
  exact convexHull_mono (rescaledPoints_add_subset ι h)

/-- Semigroup-sum superadditivity of closed Newton–Okounkov bodies. -/
theorem newtonOkounkovBody_add_subset [TopologicalSpace E] [ContinuousAdd E]
    {S₁ S₂ S₃ : AddSubmonoid (M × ℕ)} (ι : M →+ E)
    (h : ∀ m : ℕ, 1 ≤ m → S₁.gradedLevel m + S₂.gradedLevel m ⊆ S₃.gradedLevel m) :
    S₁.newtonOkounkovBody ι + S₂.newtonOkounkovBody ι ⊆ S₃.newtonOkounkovBody ι := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact map_mem_closure₂ continuous_add hx hy fun x' hx' y' hy' ↦
    newtonOkounkovCore_add_subset ι h ⟨x', hx', y', hy', rfl⟩
end Superadditivity
section RationalDensityAndSlice
variable {M E : Type*} [AddCommMonoid M]

/-- Clearing rational denominators puts normalized nonnegative rational sums in `rescaledPoints`. -/
private theorem rat_smul_sum_mem_rescaledPoints [AddCommMonoid E] [Module ℝ E]
    (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {α : Type*} (s : Finset α) (q : α → ℚ)
    (g : α → M × ℕ) (hq : ∀ i ∈ s, 0 ≤ q i) (hg : ∀ i ∈ s, g i ∈ S)
    (hpos : 0 < ∑ i ∈ s, (q i : ℝ) * ((g i).2 : ℝ)) :
    (∑ i ∈ s, (q i : ℝ) * ((g i).2 : ℝ))⁻¹ • (∑ i ∈ s, (q i : ℝ) • ι (g i).1) ∈
      S.rescaledPoints ι := by
  classical
  let D : ℕ := ∏ i ∈ s, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).pos
  let a : α → ℕ := fun i ↦ (q i).num.natAbs * ∏ j ∈ s.erase i, (q j).den
  have ha_eq : ∀ i ∈ s, (a i : ℝ) = (D : ℝ) * (q i : ℝ) := fun i hi ↦ by
    have hnum_r : (((q i).num.natAbs : ℕ) : ℝ) = ((q i).num : ℝ) :=
      congrArg Int.cast (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hq i hi)))
    have hprod : D = (q i).den * ∏ j ∈ s.erase i, (q j).den :=
      (Finset.mul_prod_erase s (fun j ↦ (q j).den) hi).symm
    have hden0 : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).pos.ne'
    simp only [a, Nat.cast_mul, hprod, hnum_r, Rat.cast_def]
    field_simp
  let X : M := ∑ i ∈ s, a i • (g i).1
  let N : ℕ := ∑ i ∈ s, a i * (g i).2
  have hXN : (X, N) ∈ S := by
    have hsum : ∑ i ∈ s, a i • g i ∈ S := S.sum_mem fun i hi ↦ S.nsmul_mem (hg i hi) (a i)
    have heq : ∑ i ∈ s, a i • g i = (X, N) :=
      Prod.ext (by simp [X, Prod.fst_sum]) (by simp [N, Prod.snd_sum])
    rwa [heq] at hsum
  have hN_real : (N : ℝ) = (D : ℝ) * ∑ i ∈ s, (q i : ℝ) * ((g i).2 : ℝ) := by
    simp only [N, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ha_eq i hi, mul_assoc]
  have hN_pos : 0 < N := by exact_mod_cast (hN_real ▸ mul_pos (Nat.cast_pos.mpr hD_pos) hpos)
  refine mem_rescaledPoints_iff.mpr ⟨N, hN_pos, X, hXN, ?_⟩
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hsum0 : ∑ i ∈ s, (q i : ℝ) * ((g i).2 : ℝ) ≠ 0 := hpos.ne'
  have hX_real : ι X = (D : ℝ) • ∑ i ∈ s, (q i : ℝ) • ι (g i).1 := by
    simp only [X, map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [ha_eq i hi, mul_smul]
  rw [hN_real, hX_real, mul_inv, smul_smul]
  congr 1
  field_simp

/-- `S.rescaledPoints ι` is closed under rational convex combinations (`q ∈ [0, 1] ∩ ℚ`). -/
theorem rat_combo_mem_rescaledPoints [AddCommGroup E] [Module ℝ E]
    (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {x y : E}
    (hx : x ∈ S.rescaledPoints ι) (hy : y ∈ S.rescaledPoints ι)
    {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (q : ℝ) • x + (1 - (q : ℝ)) • y ∈ S.rescaledPoints ι := by
  obtain ⟨m, hm, xm, hxm, rfl⟩ := mem_rescaledPoints_iff.mp hx
  obtain ⟨n, hn, yn, hyn, rfl⟩ := mem_rescaledPoints_iff.mp hy
  let w : Fin 2 → ℚ := ![q / m, (1 - q) / n]
  let g : Fin 2 → M × ℕ := ![(xm, m), (yn, n)]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i
    · exact div_nonneg hq0 (Nat.cast_nonneg m)
    · exact div_nonneg (sub_nonneg.mpr hq1) (Nat.cast_nonneg n)
  have hgS : ∀ i ∈ (Finset.univ : Finset (Fin 2)), g i ∈ S := fun i _ ↦ by
    fin_cases i
    · exact hxm
    · exact hyn
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_one : ∑ i : Fin 2, (w i : ℝ) * ((g i).2 : ℝ) = 1 := by
    simp only [Fin.sum_univ_two, w, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one]
    field_simp
    ring
  have hmem := S.rat_smul_sum_mem_rescaledPoints ι Finset.univ w g hw0 hgS
    (hsum_one.symm ▸ one_pos)
  rw [hsum_one, inv_one, one_smul] at hmem
  convert hmem using 1
  simp only [Fin.sum_univ_two, w, g, Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
  push_cast
  simp only [div_eq_mul_inv]

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
/-- Positive-height cone points `(w, t)` (`t > 0`) normalize into `closure (rescaledPoints)`. -/
theorem inv_smul_mem_closure_rescaledPoints_of_mem_okounkovCone
    (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) {w : E} {t : ℝ}
    (hwt : (w, t) ∈ S.okounkovCone ι) (ht : 0 < t) :
    t⁻¹ • w ∈ _root_.closure (S.rescaledPoints ι) := by
  classical
  obtain ⟨c, hsupp, hc_nonneg, hsum⟩ := PointedCone.mem_hull_set.mp hwt
  let s := c.support
  have hp_mem : ∀ p ∈ s, p ∈ okounkovEmbed ι '' (S : Set (M × ℕ)) := fun p hp ↦ hsupp hp
  let g : E × ℝ → M × ℕ := fun p ↦ if hp : p ∈ s then (hp_mem p hp).choose else 0
  have hgS : ∀ p ∈ s, g p ∈ S := fun p hp ↦ by
    simp only [g, hp, dite_true]
    exact (hp_mem p hp).choose_spec.1
  have hg_eq : ∀ p ∈ s, okounkovEmbed ι (g p) = p := fun p hp ↦ by
    simpa only [g, hp, dite_true] using (hp_mem p hp).choose_spec.2
  have hsum_eq : ∑ p ∈ s, c p • okounkovEmbed ι (g p) = (w, t) :=
    (Finset.sum_congr rfl fun p hp ↦ by rw [hg_eq p hp]).trans hsum
  have hw_eq : ∑ p ∈ s, c p • ι (g p).1 = w := by
    simpa only [okounkovEmbed_def, Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hsum_eq
  have ht_eq : ∑ p ∈ s, c p * ((g p).2 : ℝ) = t := by
    simpa only [okounkovEmbed_def, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      using congrArg Prod.snd hsum_eq
  have hex : ∀ (k : ℕ) (p : E × ℝ),
      ∃ q : ℚ, c p < (q : ℝ) ∧ (q : ℝ) < c p + 1 / ((k : ℝ) + 1) := fun k p ↦
    exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
  choose q hq_gt hq_lt using hex
  have hq_nonneg : ∀ (k : ℕ), ∀ p ∈ s, 0 ≤ q k p := fun k p _ ↦ by
    exact_mod_cast ((hc_nonneg p).trans_lt (hq_gt k p)).le
  have hq_pos : ∀ k : ℕ, 0 < ∑ p ∈ s, (q k p : ℝ) * ((g p).2 : ℝ) := fun k ↦
    ht.trans_le (ht_eq.symm ▸ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_right (hq_gt k p).le (Nat.cast_nonneg _))
  let u : ℕ → E := fun k ↦
    (∑ p ∈ s, (q k p : ℝ) * ((g p).2 : ℝ))⁻¹ • ∑ p ∈ s, (q k p : ℝ) • ι (g p).1
  have hu_mem : ∀ k, u k ∈ S.rescaledPoints ι := fun k ↦
    S.rat_smul_sum_mem_rescaledPoints ι s (q k) g (hq_nonneg k) hgS (hq_pos k)
  have hq_tendsto : ∀ p : E × ℝ, Tendsto (fun k ↦ (q k p : ℝ)) atTop (nhds (c p)) := fun p ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := c p)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ (hq_gt k p).le) (fun k ↦ (hq_lt k p).le)
  have hden : Tendsto (fun k ↦ ∑ p ∈ s, (q k p : ℝ) * ((g p).2 : ℝ)) atTop (nhds t) :=
    ht_eq ▸ tendsto_finsetSum s fun p _ ↦ (hq_tendsto p).mul_const _
  have hnum : Tendsto (fun k ↦ ∑ p ∈ s, (q k p : ℝ) • ι (g p).1) atTop (nhds w) :=
    hw_eq ▸ tendsto_finsetSum s fun p _ ↦ (hq_tendsto p).smul_const _
  exact mem_closure_of_tendsto ((hden.inv₀ ht.ne').smul hnum) (Eventually.of_forall hu_mem)

/-- The topological closure `closure (S.rescaledPoints ι)` is convex over `ℝ`. -/
theorem convex_closure_rescaledPoints (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    Convex ℝ (_root_.closure (S.rescaledPoints ι)) := by
  intro x hx y hy a b ha hb hab
  have hf : Continuous (Function.uncurry fun x' y' : E ↦ a • x' + b • y') :=
    (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  have hmaps : ∀ x' ∈ S.rescaledPoints ι, ∀ y' ∈ S.rescaledPoints ι,
      a • x' + b • y' ∈ _root_.closure (S.rescaledPoints ι) := fun x' hx' y' hy' ↦ by
    have hcomb := (PointedCone.convex_slice (S.okounkovCone ι) 1)
      (mem_okounkovCone_one_of_mem_rescaledPoints hx')
      (mem_okounkovCone_one_of_mem_rescaledPoints hy') ha hb hab
    simpa only [inv_one, one_smul] using
      S.inv_smul_mem_closure_rescaledPoints_of_mem_okounkovCone ι hcomb one_pos
  have hcl := map_mem_closure₂ (f := fun x' y' : E ↦ a • x' + b • y') hf hx hy hmaps
  rwa [closure_closure] at hcl

/-- **Rational Density**: `S.newtonOkounkovBody ι = closure (S.rescaledPoints ι)`. -/
theorem newtonOkounkovBody_eq_closure_rescaledPoints (S : AddSubmonoid (M × ℕ)) (ι : M →+ E) :
    S.newtonOkounkovBody ι = _root_.closure (S.rescaledPoints ι) :=
  Subset.antisymm
    (closure_minimal (convexHull_min _root_.subset_closure (S.convex_closure_rescaledPoints ι))
      isClosed_closure)
    (_root_.closure_mono (S.rescaledPoints_subset_newtonOkounkovCore ι))

/-- **Height-One Closed-Cone Slice**: `S.newtonOkounkovBody ι` is the height-`1` closed slice. -/
theorem newtonOkounkovBody_eq_slice_closure_okounkovCone (S : AddSubmonoid (M × ℕ))
    (ι : M →+ E) :
    S.newtonOkounkovBody ι =
      {v : E | (v, (1 : ℝ)) ∈ _root_.closure (S.okounkovCone ι : Set (E × ℝ))} := by
  refine Subset.antisymm (closure_minimal (fun _ hv ↦
      _root_.subset_closure (mem_okounkovCone_one_of_mem_newtonOkounkovCore hv))
      (isClosed_closure.preimage (continuous_id.prodMk continuous_const))) ?_
  intro v hv
  rw [S.newtonOkounkovBody_eq_closure_rescaledPoints ι, mem_closure_iff]
  intro U hU hvU
  let φ : E × ℝ → E := fun p ↦ p.2⁻¹ • p.1
  have hφ_contAt : ContinuousAt φ (v, (1 : ℝ)) :=
    (continuous_snd.continuousAt.inv₀ one_ne_zero).smul continuous_fst.continuousAt
  have hφ_v : φ (v, (1 : ℝ)) = v := by simp [φ]
  have hpre : φ ⁻¹' U ∩ {p : E × ℝ | 0 < p.2} ∈ nhds (v, (1 : ℝ)) :=
    Filter.inter_mem (hφ_contAt (hU.mem_nhds (hφ_v.symm ▸ hvU)))
      ((isOpen_lt continuous_const continuous_snd).mem_nhds one_pos)
  obtain ⟨⟨w, t⟩, ⟨hwU, ht_pos⟩, hwt_cone⟩ :=
    mem_closure_iff_nhds.mp hv (φ ⁻¹' U ∩ {p : E × ℝ | 0 < p.2}) hpre
  exact mem_closure_iff.mp
    (S.inv_smul_mem_closure_rescaledPoints_of_mem_okounkovCone ι hwt_cone ht_pos) U hU hwU

/-- Every face of `(S.okounkovCone ι).closure` cuts out an extreme subset at height `1`. -/
theorem isExtreme_slice_closure_okounkovCone (S : AddSubmonoid (M × ℕ)) (ι : M →+ E)
    {G : PointedCone ℝ (E × ℝ)} (hG : G.IsFaceOf (S.okounkovCone ι).closure) :
    IsExtreme ℝ (S.newtonOkounkovBody ι) {v : E | (v, (1 : ℝ)) ∈ G} :=
  S.newtonOkounkovBody_eq_slice_closure_okounkovCone ι ▸ hG.isExtreme_slice 1
end RationalDensityAndSlice
section NormedAndConvexBody
variable {M E : Type*} [AddCommMonoid M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conical norm bound `‖p.1‖ ≤ max C 0 * p.2` on `S.okounkovCone ι` from bounded rescalings. -/
theorem norm_le_mul_of_mem_okounkovCone {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    (h0 : S.HasZeroDegreeBase) {C : ℝ} (hC : ∀ u ∈ S.rescaledPoints ι, ‖u‖ ≤ C)
    {p : E × ℝ} (hp : p ∈ S.okounkovCone ι) : ‖p.1‖ ≤ max C 0 * p.2 := by
  let B : ℝ := max C 0
  refine Submodule.span_induction ?_ (by simp) ?_ ?_ hp
  · rintro _ ⟨⟨x, m⟩, hxm, rfl⟩
    simp only [okounkovEmbed_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0 x hxm, map_zero, norm_zero, Nat.cast_zero, mul_zero]
    · have hres : ((m : ℝ)⁻¹) • ι x ∈ S.rescaledPoints ι :=
        mem_rescaledPoints_iff.mpr ⟨m, hm, x, hxm, rfl⟩
      have hbound : ‖((m : ℝ)⁻¹) • ι x‖ ≤ B := (hC _ hres).trans (le_max_left C 0)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast] at hbound
      linarith [(inv_mul_le_iff₀ (Nat.cast_pos.mpr hm)).mp hbound]
  · rintro ⟨w₁, t₁⟩ ⟨w₂, t₂⟩ _ _ hw₁ hw₂
    exact (norm_add_le _ _).trans ((add_le_add hw₁ hw₂).trans_eq (mul_add B t₁ t₂).symm)
  · rintro c ⟨w, t⟩ _ hw
    have hc : 0 ≤ (c : ℝ) := c.val_nonneg
    calc ‖(c : ℝ) • w‖ = (c : ℝ) * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hc]
      _ ≤ (c : ℝ) * (B * t) := mul_le_mul_of_nonneg_left hw hc
      _ = B * ((c : ℝ) * t) := by ring

/-- **Zero-Height Slice**: under `HasZeroDegreeBase` and boundedness, slice `0` equals `{0}`. -/
theorem zero_slice_closure_okounkovCone_eq_singleton {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    (h0 : S.HasZeroDegreeBase) (hbdd : Bornology.IsBounded (S.rescaledPoints ι)) :
    {v : E | (v, (0 : ℝ)) ∈ _root_.closure (S.okounkovCone ι : Set (E × ℝ))} = {0} := by
  refine Subset.antisymm ?_ ?_
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have hR_bound : ∀ u ∈ S.rescaledPoints ι, ‖u‖ ≤ R := fun u hu ↦ by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR hu
    have hsub : _root_.closure (S.okounkovCone ι : Set (E × ℝ)) ⊆
        {p : E × ℝ | ‖p.1‖ ≤ max R 0 * p.2} :=
      closure_minimal (fun _ hp ↦ norm_le_mul_of_mem_okounkovCone h0 hR_bound hp)
        (isClosed_le (continuous_norm.comp continuous_fst) (continuous_const.mul continuous_snd))
    intro v hv
    have hv_le : ‖v‖ ≤ max R 0 * 0 := hsub hv
    exact mem_singleton_iff.mpr (norm_le_zero_iff.mp (by simpa using hv_le))
  · rw [singleton_subset_iff, mem_ofPred_eq]
    exact _root_.subset_closure (S.okounkovCone ι).zero_mem

/-- Boundedness of `S.rescaledPoints ι` transfers to `S.newtonOkounkovBody ι`. -/
theorem isBounded_newtonOkounkovBody {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    (hbdd : Bornology.IsBounded (S.rescaledPoints ι)) :
    Bornology.IsBounded (S.newtonOkounkovBody ι) := (isBounded_convexHull.mpr hbdd).closure

/-- A nonempty positive-degree level `S.gradedLevel m` (`m ≥ 1`) makes the body nonempty. -/
theorem nonempty_newtonOkounkovBody {S : AddSubmonoid (M × ℕ)} (ι : M →+ E)
    (hne : ∃ m : ℕ, 1 ≤ m ∧ (S.gradedLevel m).Nonempty) :
    (S.newtonOkounkovBody ι).Nonempty := by
  obtain ⟨m, hm, x, hx⟩ := hne
  exact ⟨((m : ℝ)⁻¹) • ι x,
    S.rescaledPoints_subset_newtonOkounkovBody ι (mem_rescaledPoints_iff.mpr ⟨m, hm, x, hx, rfl⟩)⟩

/-- `S.newtonOkounkovBody ι` is compact in proper normed spaces when `rescaledPoints` is bounded. -/
theorem isCompact_newtonOkounkovBody [ProperSpace E] {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    (hbdd : Bornology.IsBounded (S.rescaledPoints ι)) : IsCompact (S.newtonOkounkovBody ι) :=
  S.newtonOkounkovBody_eq_closure_rescaledPoints ι ▸ hbdd.isCompact_closure

/-- Bundle `S.newtonOkounkovBody ι` as a `ConvexBody E` in a proper real normed space. -/
noncomputable def toConvexBody [ProperSpace E] (S : AddSubmonoid (M × ℕ)) (ι : M →+ E)
    (hbdd : Bornology.IsBounded (S.rescaledPoints ι))
    (hne : ∃ m : ℕ, 1 ≤ m ∧ (S.gradedLevel m).Nonempty) : ConvexBody E where
  carrier := S.newtonOkounkovBody ι
  convex' := S.convex_newtonOkounkovBody ι
  isCompact' := isCompact_newtonOkounkovBody hbdd
  nonempty' := S.nonempty_newtonOkounkovBody ι hne

/-- Coercing `S.toConvexBody ι hbdd hne` to `Set E` recovers `S.newtonOkounkovBody ι`. -/
@[simp, norm_cast] theorem coe_toConvexBody [ProperSpace E] (S : AddSubmonoid (M × ℕ)) (ι : M →+ E)
    (hbdd : Bornology.IsBounded (S.rescaledPoints ι))
    (hne : ∃ m : ℕ, 1 ≤ m ∧ (S.gradedLevel m).Nonempty) :
    (S.toConvexBody ι hbdd hne : Set E) = S.newtonOkounkovBody ι := rfl

/-- Membership in `S.toConvexBody ι hbdd hne` coincides with membership in
`S.newtonOkounkovBody ι`. -/
@[simp] theorem mem_toConvexBody_iff [ProperSpace E] {S : AddSubmonoid (M × ℕ)} {ι : M →+ E}
    {hbdd : Bornology.IsBounded (S.rescaledPoints ι)}
    {hne : ∃ m : ℕ, 1 ≤ m ∧ (S.gradedLevel m).Nonempty} {v : E} :
    v ∈ S.toConvexBody ι hbdd hne ↔ v ∈ S.newtonOkounkovBody ι := Iff.rfl
end NormedAndConvexBody

end AddSubmonoid
