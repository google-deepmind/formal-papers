module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry

/-!
# Bilinear Similitudes, Orthogonal Complements, and Character-Twisted Actions

Given a bilinear form $B$ on an $R$-module $M$, an $R$-linear endomorphism $f : M \to M$ is a
*similitude* of $B$ with multiplier $c \in R$
(`PaperLib.LinearMap.BilinForm.IsSimilitudeWith B c f`) when $B(f(x), f(y)) = c \cdot B(x, y)$ for
all $x, y \in M$. Specializing to $c = 1$ recovers `TauCeti.BilinForm.IsIsometry`.

Pairs $(e, u) \in \mathrm{Aut}_R(M) \times R^\times$ such that $e$ scales $B$ by $u$ form the
bundled *similitude group* `PaperLib.LinearMap.BilinForm.similitudeGroup B`, equipped with
projections `PaperLib.LinearMap.BilinForm.similitudeAutHom` (onto
`PaperLib.LinearMap.BilinForm.similitudeAutSubgroup B`) and
`PaperLib.LinearMap.BilinForm.similitudeMultiplier` to $R^\times$. Its kernel is isomorphic to
`LinearMap.BilinForm.isometryGroup B`
(`PaperLib.LinearMap.BilinForm.kerSimilitudeMultiplierEquivIsometryGroup`), and when $B$ attains a
non-zero-divisor value over a commutative ring $R$,
`PaperLib.LinearMap.BilinForm.similitudeGroupMulEquivAutSubgroup` identifies bundled and unbundled
similitudes.

We prove orthogonal-complement and Lagrangian invariance under unit-multiplier similitudes, show
that character-twisted equivariant group actions
(`PaperLib.LinearMap.BilinForm.IsTwistedEquivariant B χ`) factor canonically through
`similitudeGroup B` and restrict on $\ker(\chi)$ to `B.isometryGroup`, establish equivariant
transport along `B.congr φ`, and exhibit positive and negative witnesses on the standard alternating
form `PaperLib.LinearMap.BilinForm.intPlaneAltForm` on $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `PaperLib.LinearMap.BilinForm.IsSimilitudeWith`,
  `PaperLib.LinearMap.BilinForm.isSimilitudeWith_one_iff`,
  `PaperLib.LinearMap.BilinForm.isSimilitudeWith_iff_comp`: unbundled similitude predicate and
  closure API.
- `PaperLib.LinearMap.BilinForm.similitudeGroup`,
  `PaperLib.LinearMap.BilinForm.similitudeAutHom`,
  `PaperLib.LinearMap.BilinForm.similitudeMultiplier`,
  `PaperLib.LinearMap.BilinForm.similitudeAutSubgroup`,
  `PaperLib.LinearMap.BilinForm.kerSimilitudeMultiplierEquivIsometryGroup`,
  `PaperLib.LinearMap.BilinForm.similitudeGroupMulEquivAutSubgroup`: bundled similitude group,
  multiplier character, kernel bridge to `B.isometryGroup`, and regular-value isomorphism.
- `PaperLib.LinearMap.BilinForm.IsSimilitudeWith.map_orthogonal_le`,
  `PaperLib.LinearMap.BilinForm.IsSimilitudeWith.map_orthogonal_eq`,
  `PaperLib.LinearMap.BilinForm.IsSimilitudeWith.le_orthogonal_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsSimilitudeWith.orthogonal_le_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsSimilitudeWith.eq_orthogonal_map_iff`: orthogonal-complement and
  Lagrangian invariance.
- `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant`,
  `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant.toSimilitudeGroup`,
  `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant.kerToIsometryGroup`,
  `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant.congr`,
  `PaperLib.LinearMap.BilinForm.isTwistedEquivariant_congr_iff`: character-twisted equivariant
  actions and induced homomorphisms.
- `PaperLib.LinearMap.BilinForm.intPlaneAltForm`,
  `PaperLib.LinearMap.BilinForm.intPlaneScaleFst`,
  `PaperLib.LinearMap.BilinForm.intPlaneProjFst`,
  `PaperLib.LinearMap.BilinForm.isSimilitudeWith_intPlaneScaleFst`,
  `PaperLib.LinearMap.BilinForm.not_isIsometry_intPlaneScaleFst_two`,
  `PaperLib.LinearMap.BilinForm.not_isSimilitudeWith_intPlaneScaleFst_zero_of_ne_zero`,
  `PaperLib.LinearMap.BilinForm.not_isSimilitudeWith_intPlaneProjFst_of_ne_zero`,
  `PaperLib.LinearMap.BilinForm.isTwistedEquivariant_intPlaneAltForm_id`: witnesses on
  $\mathbb{Z} \times \mathbb{Z}$.

## References

- Larry C. Grove, *Classical Groups and Geometric Algebra*, Graduate Studies in Mathematics 39,
  American Mathematical Society, Providence, RI, 2001, doi:10.1090/gsm/039.
- Max-Albert Knus, Alexander Merkurjev, Markus Rost, and Jean-Pierre Tignol, *The Book of
  Involutions*, American Mathematical Society Colloquium Publications 44, American Mathematical
  Society, Providence, RI, 1998, doi:10.1090/coll/044.
- Richard Elman, Nikita Karpenko, and Alexander Merkurjev, *The Algebraic and Geometric Theory of
  Quadratic Forms*, American Mathematical Society Colloquium Publications 56, American Mathematical
  Society, Providence, RI, 2008, doi:10.1090/coll/056, ISBN 978-0-8218-4329-1.
- Nicolas Bourbaki, *Elements of Mathematics. General Topology. Chapters 1–4*, Hermann, Paris;
  Addison-Wesley, Reading, MA, 1966, ISBN 978-3-540-64241-1.
-/

public section

open LinearMap (BilinForm)
open LinearMap.BilinForm
open TauCeti.BilinForm

namespace PaperLib.LinearMap.BilinForm

/-! ### 1. Intrinsic bilinear similitudes and the similitude group -/

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An $R$-linear endomorphism $f : M \to M$ is a *similitude* of a bilinear form $B$ on $M$ with
multiplier $c \in R$ if $B(f(x), f(y)) = c \cdot B(x, y)$ for all $x, y \in M$. -/
@[expose] def IsSimilitudeWith (B : BilinForm R M) (c : R) (f : M →ₗ[R] M) : Prop :=
  ∀ x y, B (f x) (f y) = c * B x y

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsSimilitudeWith`. -/
lemma isSimilitudeWith_def (B : BilinForm R M) (c : R) (f : M →ₗ[R] M) :
    IsSimilitudeWith B c f = ∀ x y, B (f x) (f y) = c * B x y :=
  rfl

variable {B : BilinForm R M} {c c₁ c₂ : R} {f g : M →ₗ[R] M}

/-- Pointwise characterization of `PaperLib.LinearMap.BilinForm.IsSimilitudeWith`. -/
lemma isSimilitudeWith_iff :
    IsSimilitudeWith B c f ↔ ∀ x y, B (f x) (f y) = c * B x y :=
  Iff.rfl

/-- A similitude with multiplier $1$ is an isometry of $B$. -/
@[simp, grind =]
lemma isSimilitudeWith_one_iff :
    IsSimilitudeWith B 1 f ↔ IsIsometry B f := by
  simp [isSimilitudeWith_iff, isIsometry_iff]

/-- An endomorphism $f$ is a similitude of $B$ with multiplier $c$ if and only if precomposing $B$
with $f$ in both arguments yields $c \bullet B$. -/
lemma isSimilitudeWith_iff_comp :
    IsSimilitudeWith B c f ↔ B.comp f f = c • B :=
  ⟨fun h ↦ ext fun x y ↦ h x y, fun h x y ↦ congr_fun h x y⟩

/-- Evaluating $B$ on images under a similitude with multiplier $c$ scales $B(x, y)$ by $c$. -/
@[grind =>]
protected theorem IsSimilitudeWith.apply (hf : IsSimilitudeWith B c f) (x y : M) :
    B (f x) (f y) = c * B x y :=
  isSimilitudeWith_iff.mp hf x y

/-- The identity linear map is a similitude of any bilinear form $B$ with multiplier $1$. -/
theorem IsSimilitudeWith.id (B : BilinForm R M) :
    IsSimilitudeWith B 1 LinearMap.id :=
  fun x y ↦ (one_mul (B x y)).symm

/-- Composing similitudes multiplies their multipliers: if $f$ has multiplier $c_1$ and $g$ has
multiplier $c_2$, then $f \circ g$ has multiplier $c_1 c_2$. -/
theorem IsSimilitudeWith.comp (hf : IsSimilitudeWith B c₁ f) (hg : IsSimilitudeWith B c₂ g) :
    IsSimilitudeWith B (c₁ * c₂) (f ∘ₗ g) :=
  fun x y ↦ by rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.apply, hg.apply, mul_assoc]

/-- Scaling a similitude $f$ of multiplier $c$ by a scalar $r \in R$ produces a similitude of
multiplier $r^2 c$. -/
theorem IsSimilitudeWith.smul_map (hf : IsSimilitudeWith B c f) (r : R) :
    IsSimilitudeWith B (r ^ 2 * c) (r • f) :=
  fun x y ↦ by
    simp only [LinearMap.smul_apply, smul_left, smul_right, hf.apply]
    ring

/-- A similitude preserving a submodule $N \le M$ restricts to a similitude of $B|_N$ with the same
multiplier. -/
theorem IsSimilitudeWith.restrict {N : Submodule R M} (hf : IsSimilitudeWith B c f)
    (hN : ∀ x ∈ N, f x ∈ N) :
    IsSimilitudeWith (B.restrict N) c (f.restrict hN) :=
  fun x y ↦ hf.apply x y

/-- The inverse of a linear equivalence $e : M \simeq_R M$ that is a similitude of $B$ with unit
multiplier $u \in R^\times$ is a similitude of $B$ with multiplier $u^{-1}$. -/
theorem IsSimilitudeWith.symm {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith B (u : R) e.toLinearMap) :
    IsSimilitudeWith B (↑u⁻¹ : R) e.symm.toLinearMap := by
  intro x y
  have hxy := he.apply (e.symm x) (e.symm y)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at hxy ⊢
  calc B (e.symm x) (e.symm y)
      = ((↑u⁻¹ : R) * (u : R)) * B (e.symm x) (e.symm y) := by rw [Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : R) * ((u : R) * B (e.symm x) (e.symm y)) := mul_assoc _ _ _
    _ = (↑u⁻¹ : R) * B x y := by rw [← hxy]

/-- If $B(x, y) = 1$ for some pair $(x, y)$, then any endomorphism $f$ has at most one similitude
multiplier with respect to $B$. -/
theorem IsSimilitudeWith.eq_of_apply_eq_one (hf₁ : IsSimilitudeWith B c₁ f)
    (hf₂ : IsSimilitudeWith B c₂ f) {x y : M} (hxy : B x y = 1) :
    c₁ = c₂ := by
  calc c₁ = c₁ * B x y := by rw [hxy, mul_one]
    _ = B (f x) (f y) := (hf₁.apply x y).symm
    _ = c₂ * B x y := hf₂.apply x y
    _ = c₂ := by rw [hxy, mul_one]

/-- The bundled *similitude group* of a bilinear form $B$ on $M$: the subgroup of
$(M \simeq_R M) \times R^\times$ consisting of pairs $(e, u)$ such that $e$ scales $B$ by the unit
$u$. Bundling the multiplier inside the group avoids requiring nondegeneracy of $B$ over general
commutative semirings. -/
@[expose] def similitudeGroup (B : BilinForm R M) : Subgroup ((M ≃ₗ[R] M) × Rˣ) where
  carrier := {p | IsSimilitudeWith B (p.2 : R) p.1.toLinearMap}
  one_mem' := IsSimilitudeWith.id B
  mul_mem' ha hb := ha.comp hb
  inv_mem' ha := ha.symm

/-- A pair $(e, u) \in (M \simeq_R M) \times R^\times$ belongs to `similitudeGroup B` if and only
if $e$ is a similitude of $B$ with multiplier $u$. -/
@[simp, grind =]
lemma mem_similitudeGroup_iff {p : (M ≃ₗ[R] M) × Rˣ} :
    p ∈ similitudeGroup B ↔ IsSimilitudeWith B (p.2 : R) p.1.toLinearMap :=
  Iff.rfl

/-- Forgetful group homomorphism from `similitudeGroup B` to the linear automorphism group
$M \simeq_R M$ projecting onto the first factor. -/
@[expose] def similitudeAutHom (B : BilinForm R M) : similitudeGroup B →* (M ≃ₗ[R] M) :=
  (MonoidHom.fst (M ≃ₗ[R] M) Rˣ).comp (similitudeGroup B).subtype

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.similitudeAutHom`. -/
lemma similitudeAutHom_def (B : BilinForm R M) :
    similitudeAutHom B = (MonoidHom.fst (M ≃ₗ[R] M) Rˣ).comp (similitudeGroup B).subtype :=
  rfl

/-- Evaluating `similitudeAutHom B` on a bundled similitude extracts its underlying linear
automorphism. -/
@[simp, grind =]
lemma similitudeAutHom_apply (g : similitudeGroup B) :
    similitudeAutHom B g = (g : (M ≃ₗ[R] M) × Rˣ).1 :=
  rfl

/-- The *multiplier character* $\mu_B : \mathrm{GAut}_R(M, B) \to R^\times$ projecting a bundled
similitude onto its unit scalar multiplier. -/
@[expose] def similitudeMultiplier (B : BilinForm R M) : similitudeGroup B →* Rˣ :=
  (MonoidHom.snd (M ≃ₗ[R] M) Rˣ).comp (similitudeGroup B).subtype

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.similitudeMultiplier`. -/
lemma similitudeMultiplier_def (B : BilinForm R M) :
    similitudeMultiplier B = (MonoidHom.snd (M ≃ₗ[R] M) Rˣ).comp (similitudeGroup B).subtype :=
  rfl

/-- Evaluating `similitudeMultiplier B` on a bundled similitude extracts its unit scalar
multiplier. -/
@[simp, grind =]
lemma similitudeMultiplier_apply (g : similitudeGroup B) :
    similitudeMultiplier B g = (g : (M ≃ₗ[R] M) × Rˣ).2 :=
  rfl

/-- The subgroup of $M \simeq_R M$ consisting of linear automorphisms that admit at least one unit
similitude multiplier for $B$. -/
@[expose] def similitudeAutSubgroup (B : BilinForm R M) : Subgroup (M ≃ₗ[R] M) where
  carrier := {e | ∃ u : Rˣ, IsSimilitudeWith B (u : R) e.toLinearMap}
  one_mem' := ⟨1, IsSimilitudeWith.id B⟩
  mul_mem' := fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ * u₂, hu₁.comp hu₂⟩
  inv_mem' := fun ⟨u, hu⟩ ↦ ⟨u⁻¹, hu.symm⟩

/-- A linear automorphism $e : M \simeq_R M$ belongs to `similitudeAutSubgroup B` if and only if it
admits a unit similitude multiplier $u \in R^\times$ for $B$. -/
@[grind =]
lemma mem_similitudeAutSubgroup_iff {e : M ≃ₗ[R] M} :
    e ∈ similitudeAutSubgroup B ↔ ∃ u : Rˣ, IsSimilitudeWith B (u : R) e.toLinearMap :=
  Iff.rfl

/-- The image of `similitudeAutHom B` inside $M \simeq_R M$ is `similitudeAutSubgroup B`. -/
theorem range_similitudeAutHom (B : BilinForm R M) :
    (similitudeAutHom B).range = similitudeAutSubgroup B := by
  ext e
  simp only [MonoidHom.mem_range, Subtype.exists, mem_similitudeGroup_iff, Prod.exists,
    similitudeAutHom_apply, mem_similitudeAutSubgroup_iff]
  exact ⟨fun ⟨_, u, hu, he⟩ ↦ ⟨u, he ▸ hu⟩, fun ⟨u, hu⟩ ↦ ⟨e, u, hu, rfl⟩⟩

/-- An element of `similitudeGroup B` lies in the kernel of `similitudeMultiplier B` if and only
if its unit multiplier is $1$. -/
lemma mem_ker_similitudeMultiplier_iff {g : similitudeGroup B} :
    g ∈ (similitudeMultiplier B).ker ↔ (g : (M ≃ₗ[R] M) × Rˣ).2 = 1 :=
  MonoidHom.mem_ker

/-- Canonical group isomorphism between the kernel of the similitude multiplier character
`similitudeMultiplier B` and the isometry group `B.isometryGroup`. -/
@[expose] def kerSimilitudeMultiplierEquivIsometryGroup (B : BilinForm R M) :
    (similitudeMultiplier B).ker ≃* B.isometryGroup where
  toFun g := ⟨(g.val : (M ≃ₗ[R] M) × Rˣ).1, by
    have hg := g.val.property
    rw [mem_similitudeGroup_iff, mem_ker_similitudeMultiplier_iff.mp g.property, Units.val_one,
      isSimilitudeWith_one_iff] at hg
    exact mem_isometryGroup.mpr hg⟩
  invFun e := ⟨⟨(e.val, 1), by
    rw [mem_similitudeGroup_iff, Units.val_one, isSimilitudeWith_one_iff]
    exact mem_isometryGroup.mp e.property⟩, rfl⟩
  left_inv g := by
    ext : 2
    exact Prod.ext rfl (mem_ker_similitudeMultiplier_iff.mp g.property).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Applying `kerSimilitudeMultiplierEquivIsometryGroup B` extracts the underlying linear
automorphism of an element in $\ker(\mu_B)$. -/
@[simp, grind =]
lemma kerSimilitudeMultiplierEquivIsometryGroup_apply (g : (similitudeMultiplier B).ker) :
    (kerSimilitudeMultiplierEquivIsometryGroup B g : M ≃ₗ[R] M) =
      ((g : similitudeGroup B) : (M ≃ₗ[R] M) × Rˣ).1 :=
  rfl

/-- Applying the inverse of `kerSimilitudeMultiplierEquivIsometryGroup B` pairs an isometry in
`B.isometryGroup` with the unit multiplier $1$. -/
@[simp, grind =]
lemma kerSimilitudeMultiplierEquivIsometryGroup_symm_apply (e : B.isometryGroup) :
    (((kerSimilitudeMultiplierEquivIsometryGroup B).symm e : similitudeGroup B) :
      (M ≃ₗ[R] M) × Rˣ) = ((e : M ≃ₗ[R] M), 1) :=
  rfl

end CommSemiring

section AddCommGroupSemiring

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {c : R} {f : M →ₗ[R] M}

/-- A similitude of a left-separating bilinear form $B$ whose multiplier $c$ is a non-zero-divisor
in $R$ is injective. -/
theorem IsSimilitudeWith.injective_of_separatingLeft (hf : IsSimilitudeWith B c f)
    (hB : B.SeparatingLeft) (hc : c ∈ nonZeroDivisors R) :
    Function.Injective f := by
  intro x y hxy
  rw [← sub_eq_zero]
  refine hB (x - y) fun z ↦ hc.1 (B (x - y) z) ?_
  rw [← hf.apply, map_sub, hxy, sub_self, zero_left]

end AddCommGroupSemiring

section CommRingMonoid

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
  {B : BilinForm R M} {c₁ c₂ : R} {f : M →ₗ[R] M}

/-- Over a commutative ring $R$, if $B(x, y)$ is a non-zero-divisor in $R$ for some pair $(x, y)$,
then the similitude multiplier of any endomorphism $f$ is uniquely determined. -/
theorem IsSimilitudeWith.eq_of_mem_nonZeroDivisors (hf₁ : IsSimilitudeWith B c₁ f)
    (hf₂ : IsSimilitudeWith B c₂ f) {x y : M} (hxy : B x y ∈ nonZeroDivisors R) :
    c₁ = c₂ :=
  (mul_cancel_right_mem_nonZeroDivisors hxy).mp ((hf₁.apply x y).symm.trans (hf₂.apply x y))

/-- When $B$ attains at least one non-zero-divisor value in $R$, forgetting the multiplier via
`similitudeAutHom B` is injective. -/
theorem similitudeAutHom_injective_of_exists_mem_nonZeroDivisors {x y : M}
    (hxy : B x y ∈ nonZeroDivisors R) :
    Function.Injective (similitudeAutHom B) := by
  intro g₁ g₂ h
  have hlin : (g₁ : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap = (g₂ : (M ≃ₗ[R] M) × Rˣ).1.toLinearMap :=
    congrArg LinearEquiv.toLinearMap h
  have hu : ((g₁ : (M ≃ₗ[R] M) × Rˣ).2 : R) = ((g₂ : (M ≃ₗ[R] M) × Rˣ).2 : R) :=
    g₁.property.eq_of_mem_nonZeroDivisors (hlin ▸ g₂.property) hxy
  exact Subtype.ext (Prod.ext h (Units.ext hu))

/-- When $B$ attains at least one non-zero-divisor value in $R$, projecting onto the underlying
linear automorphism yields a group isomorphism between `similitudeGroup B` and
`similitudeAutSubgroup B`. -/
@[expose] noncomputable def similitudeGroupMulEquivAutSubgroup {x y : M}
    (hxy : B x y ∈ nonZeroDivisors R) :
    similitudeGroup B ≃* similitudeAutSubgroup B :=
  (MulEquiv.ofBijective (similitudeAutHom B).rangeRestrict
    ⟨fun _ _ h ↦
      similitudeAutHom_injective_of_exists_mem_nonZeroDivisors hxy (congrArg Subtype.val h),
      (similitudeAutHom B).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_similitudeAutHom B))

/-- Coercing `similitudeGroupMulEquivAutSubgroup hxy g` to $M \simeq_R M$ extracts the first
component of the bundled similitude $g$. -/
@[simp]
lemma coe_similitudeGroupMulEquivAutSubgroup_apply {x y : M}
    (hxy : B x y ∈ nonZeroDivisors R) (g : similitudeGroup B) :
    (similitudeGroupMulEquivAutSubgroup hxy g : M ≃ₗ[R] M) = (g : (M ≃ₗ[R] M) × Rˣ).1 :=
  rfl

end CommRingMonoid

section CommRingGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {c : R} {f : M →ₗ[R] M}

/-- Negating a similitude preserves its multiplier: $-f$ is a similitude of $B$ with the same
multiplier $c$ as $f$. -/
theorem IsSimilitudeWith.neg (hf : IsSimilitudeWith B c f) :
    IsSimilitudeWith B c (-f) :=
  fun x y ↦ by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_left, neg_right, neg_neg, hf.apply]

end CommRingGroup

/-! ### 2. Orthogonal complement and Lagrangian invariance -/

section Orthogonal

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : BilinForm R M}

/-- Any similitude $f$ of $B$ maps the right orthogonal complement $N^\perp$ into $(f(N))^\perp$. -/
theorem IsSimilitudeWith.map_orthogonal_le {c : R} {f : M →ₗ[R] M}
    (hf : IsSimilitudeWith B c f) (N : Submodule R M) :
    (B.orthogonal N).map f ≤ B.orthogonal (N.map f) := by
  rintro - ⟨x, hx, rfl⟩
  rw [mem_orthogonal_iff]
  rintro - ⟨n, hn, rfl⟩
  rw [hf.apply, mem_orthogonal_iff.mp hx n hn, mul_zero]

/-- A linear equivalence $e : M \simeq_R M$ that is a similitude of $B$ with unit multiplier
$u \in R^\times$ commutes with taking right orthogonal complements:
$e(N^\perp) = (e(N))^\perp$. -/
theorem IsSimilitudeWith.map_orthogonal_eq {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith B (u : R) e.toLinearMap) (N : Submodule R M) :
    (B.orthogonal N).map e.toLinearMap = B.orthogonal (N.map e.toLinearMap) := by
  refine le_antisymm (he.map_orthogonal_le N) ?_
  calc B.orthogonal (N.map e.toLinearMap)
      = ((B.orthogonal (N.map e.toLinearMap)).map e.symm.toLinearMap).map e.toLinearMap := by
        rw [← Submodule.map_comp, e.comp_symm, Submodule.map_id]
    _ ≤ (B.orthogonal ((N.map e.toLinearMap).map e.symm.toLinearMap)).map e.toLinearMap :=
        Submodule.map_mono (he.symm.map_orthogonal_le (N.map e.toLinearMap))
    _ = (B.orthogonal N).map e.toLinearMap := by
        rw [← Submodule.map_comp, e.symm_comp, Submodule.map_id]

/-- Unit-multiplier similitudes preserve isotropy ($N \le N^\perp$). -/
theorem IsSimilitudeWith.le_orthogonal_map_iff {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith B (u : R) e.toLinearMap) (N : Submodule R M) :
    N.map e.toLinearMap ≤ B.orthogonal (N.map e.toLinearMap) ↔ N ≤ B.orthogonal N := by
  rw [← he.map_orthogonal_eq N, Submodule.map_le_map_iff_of_injective e.injective]

/-- Unit-multiplier similitudes preserve coisotropy ($N^\perp \le N$). -/
theorem IsSimilitudeWith.orthogonal_le_map_iff {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith B (u : R) e.toLinearMap) (N : Submodule R M) :
    B.orthogonal (N.map e.toLinearMap) ≤ N.map e.toLinearMap ↔ B.orthogonal N ≤ N := by
  rw [← he.map_orthogonal_eq N, Submodule.map_le_map_iff_of_injective e.injective]

/-- Unit-multiplier similitudes preserve self-orthogonality / Lagrangian submodules ($N = N^\perp$).
-/
theorem IsSimilitudeWith.eq_orthogonal_map_iff {e : M ≃ₗ[R] M} {u : Rˣ}
    (he : IsSimilitudeWith B (u : R) e.toLinearMap) (N : Submodule R M) :
    N.map e.toLinearMap = B.orthogonal (N.map e.toLinearMap) ↔ N = B.orthogonal N := by
  rw [le_antisymm_iff, le_antisymm_iff, he.le_orthogonal_map_iff N, he.orthogonal_le_map_iff N]

end Orthogonal

/-! ### 3. Character-twisted equivariant group actions -/

section TwistedEquivariantDefs

variable {R M G : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Group G] [DistribMulAction G M]

/-- A group action of $G$ on an $R$-module $M$ is *character-twisted equivariant* with respect to a
bilinear form $B$ and a group homomorphism $\chi : G \to R^\times$ if
$B(g \bullet x, g \bullet y) = \chi(g) \cdot B(x, y)$ for all $g \in G$ and $x, y \in M$. -/
@[expose] def IsTwistedEquivariant (B : BilinForm R M) (χ : G →* Rˣ) : Prop :=
  ∀ g x y, B (g • x) (g • y) = (χ g : R) * B x y

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant`. -/
lemma isTwistedEquivariant_def (B : BilinForm R M) (χ : G →* Rˣ) :
    IsTwistedEquivariant B χ = ∀ g x y, B (g • x) (g • y) = (χ g : R) * B x y :=
  rfl

variable {B : BilinForm R M} {χ : G →* Rˣ}

/-- Pointwise characterization of `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant`. -/
lemma isTwistedEquivariant_iff :
    IsTwistedEquivariant B χ ↔ ∀ g x y, B (g • x) (g • y) = (χ g : R) * B x y :=
  Iff.rfl

/-- Evaluating $B$ on $G$-translates under a $\chi$-twisted equivariant action scales $B$ by
$\chi(g)$. -/
@[grind =>]
protected theorem IsTwistedEquivariant.apply (h : IsTwistedEquivariant B χ) (g : G) (x y : M) :
    B (g • x) (g • y) = (χ g : R) * B x y :=
  h g x y

section Congr

variable {M' : Type*} [AddCommMonoid M'] [Module R M'] [DistribMulAction G M']

/-- Transporting a $\chi$-twisted equivariant bilinear form $B$ across an $R$-linear $G$-equivariant
equivalence $\varphi : M \simeq_R M'$ yields a $\chi$-twisted equivariant form `B.congr φ` on $M'$.
-/
theorem IsTwistedEquivariant.congr (h : IsTwistedEquivariant B χ) (φ : M ≃ₗ[R] M')
    (hφ : ∀ (g : G) (x : M), φ (g • x) = g • φ x) :
    IsTwistedEquivariant (B.congr φ) χ := by
  have hsymm : ∀ (g : G) (x' : M'), φ.symm (g • x') = g • φ.symm x' := fun g x' ↦
    φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])
  intro g x' y'
  rw [congr_apply, hsymm, hsymm, h.apply, congr_apply]

/-- An $R$-linear $G$-equivariant equivalence $\varphi : M \simeq_R M'$ preserves and reflects
$\chi$-twisted equivariance between $B$ and `B.congr φ`. -/
theorem isTwistedEquivariant_congr_iff (φ : M ≃ₗ[R] M')
    (hφ : ∀ (g : G) (x : M), φ (g • x) = g • φ x) :
    IsTwistedEquivariant (B.congr φ) χ ↔ IsTwistedEquivariant B χ := by
  refine ⟨fun h' g x y ↦ ?_, fun h ↦ h.congr φ hφ⟩
  have hxy := h'.apply g (φ x) (φ y)
  simpa only [← hφ, congr_apply, LinearEquiv.symm_apply_apply] using hxy

end Congr

end TwistedEquivariantDefs

section TwistedEquivariantLinear

variable {R M G : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Group G] [DistribMulAction G M] [SMulCommClass G R M]
  {B : BilinForm R M} {χ : G →* Rˣ}

/-- Under a $\chi$-twisted equivariant $R$-linear action of $G$ on $M$, each group element $g \in G$
acts as a similitude of $B$ with unit multiplier $\chi(g)$. -/
theorem IsTwistedEquivariant.isSimilitudeWith (h : IsTwistedEquivariant B χ) (g : G) :
    IsSimilitudeWith B (χ g : R) (DistribMulAction.toLinearEquiv R M g).toLinearMap :=
  fun x y ↦ h.apply g x y

/-- Canonical group homomorphism $G \to \mathrm{GAut}_R(M, B)$ into `similitudeGroup B` induced by
a $\chi$-twisted equivariant $R$-linear action of $G$ on $M$. -/
@[expose] def IsTwistedEquivariant.toSimilitudeGroup (h : IsTwistedEquivariant B χ) :
    G →* similitudeGroup B where
  toFun g := ⟨(DistribMulAction.toLinearEquiv R M g, χ g), h.isSimilitudeWith g⟩
  map_one' := Subtype.ext <| Prod.ext (LinearEquiv.ext fun x ↦ one_smul G x) (map_one χ)
  map_mul' g₁ g₂ :=
    Subtype.ext <| Prod.ext (LinearEquiv.ext fun x ↦ mul_smul g₁ g₂ x) (map_mul χ g₁ g₂)

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.IsTwistedEquivariant.toSimilitudeGroup`.
-/
lemma IsTwistedEquivariant.toSimilitudeGroup_def (h : IsTwistedEquivariant B χ) (g : G) :
    h.toSimilitudeGroup g = ⟨(DistribMulAction.toLinearEquiv R M g, χ g), h.isSimilitudeWith g⟩ :=
  rfl

/-- Coercing `h.toSimilitudeGroup g` to $(M \simeq_R M) \times R^\times$ yields the pair
consisting of the action of $g$ on $M$ and the multiplier $\chi(g)$. -/
@[simp, grind =]
lemma coe_toSimilitudeGroup_apply (h : IsTwistedEquivariant B χ) (g : G) :
    (h.toSimilitudeGroup g : (M ≃ₗ[R] M) × Rˣ) = (DistribMulAction.toLinearEquiv R M g, χ g) :=
  rfl

/-- Applying `similitudeMultiplier B` to `h.toSimilitudeGroup g` recovers the character value
$\chi(g)$. -/
@[grind =]
lemma similitudeMultiplier_toSimilitudeGroup (h : IsTwistedEquivariant B χ) (g : G) :
    similitudeMultiplier B (h.toSimilitudeGroup g) = χ g :=
  rfl

/-- Applying the underlying linear automorphism of `h.toSimilitudeGroup g` to $x \in M$ evaluates to
$g \bullet x$. -/
lemma similitudeAutHom_toSimilitudeGroup_apply (h : IsTwistedEquivariant B χ) (g : G) (x : M) :
    similitudeAutHom B (h.toSimilitudeGroup g) x = g • x :=
  rfl

/-- Composing `similitudeMultiplier B` with `h.toSimilitudeGroup` recovers the character $\chi$. -/
theorem similitudeMultiplier_comp_toSimilitudeGroup (h : IsTwistedEquivariant B χ) :
    (similitudeMultiplier B).comp h.toSimilitudeGroup = χ :=
  MonoidHom.ext fun g ↦ similitudeMultiplier_toSimilitudeGroup h g

/-- Every element $g \in \ker(\chi)$ acts on $M$ by an isometry in `B.isometryGroup`. -/
theorem IsTwistedEquivariant.mem_isometryGroup_of_mem_ker (h : IsTwistedEquivariant B χ) {g : G}
    (hg : g ∈ χ.ker) :
    DistribMulAction.toLinearEquiv R M g ∈ B.isometryGroup := by
  rw [mem_isometryGroup, ← isSimilitudeWith_one_iff]
  have hsim := h.isSimilitudeWith g
  rwa [MonoidHom.mem_ker.mp hg, Units.val_one] at hsim

/-- Restriction of a $\chi$-twisted equivariant $G$-action to $\ker(\chi)$ as a group homomorphism
into `B.isometryGroup`. -/
@[expose] def IsTwistedEquivariant.kerToIsometryGroup (h : IsTwistedEquivariant B χ) :
    χ.ker →* B.isometryGroup where
  toFun g := ⟨DistribMulAction.toLinearEquiv R M g.val, h.mem_isometryGroup_of_mem_ker g.property⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun x ↦ one_smul G x
  map_mul' g₁ g₂ := Subtype.ext <| LinearEquiv.ext fun x ↦ mul_smul g₁.val g₂.val x

/-- Evaluating the restricted isometric representation `h.kerToIsometryGroup g` on $x \in M$
applies the group action of $g$. -/
@[simp, grind =]
lemma IsTwistedEquivariant.kerToIsometryGroup_apply (h : IsTwistedEquivariant B χ) (g : χ.ker)
    (x : M) :
    (h.kerToIsometryGroup g : M ≃ₗ[R] M) x = (g : G) • x :=
  rfl

end TwistedEquivariantLinear

/-! ### 4. Domain-authentic witnesses on `ℤ × ℤ` -/

section IntPlaneWitnesses

/-- The standard alternating bilinear form $\omega((x_1, x_2), (y_1, y_2)) = x_2 y_1 - x_1 y_2$ on
the integral symplectic plane $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def intPlaneAltForm : BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.mk₂ ℤ (fun x y ↦ x.2 * y.1 - x.1 * y.2)
    (fun x x' y ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Evaluating `intPlaneAltForm` on pairs $(x_1, x_2)$ and $(y_1, y_2)$ yields
$x_2 y_1 - x_1 y_2$. -/
@[simp, grind =]
theorem intPlaneAltForm_apply (x y : ℤ × ℤ) :
    intPlaneAltForm x y = x.2 * y.1 - x.1 * y.2 :=
  rfl

/-- The bilinear form `intPlaneAltForm` on $\mathbb{Z} \times \mathbb{Z}$ is alternating. -/
theorem isAlt_intPlaneAltForm : intPlaneAltForm.IsAlt :=
  fun x ↦ by simp [mul_comm]

/-- Endomorphism of $\mathbb{Z} \times \mathbb{Z}$ scaling the first coordinate by
$k \in \mathbb{Z}$ and fixing the second: $(x_1, x_2) \mapsto (k x_1, x_2)$. -/
@[expose] def intPlaneScaleFst (k : ℤ) : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (k * x.1, x.2)
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' r x := by ext <;> simp [mul_left_comm]

/-- Definitional unfolding of `PaperLib.LinearMap.BilinForm.intPlaneScaleFst` on pairs. -/
lemma intPlaneScaleFst_def (k : ℤ) (x : ℤ × ℤ) :
    intPlaneScaleFst k x = (k * x.1, x.2) :=
  rfl

/-- Evaluating `intPlaneScaleFst k` on a pair $(x_1, x_2)$ scales the first coordinate by $k$. -/
@[simp, grind =]
theorem intPlaneScaleFst_apply (k : ℤ) (x : ℤ × ℤ) :
    intPlaneScaleFst k x = (k * x.1, x.2) :=
  rfl

/-- Positive similitude witness on $\mathbb{Z} \times \mathbb{Z}$: scaling the first coordinate by
$k \in \mathbb{Z}$ is a similitude of `intPlaneAltForm` with multiplier $k$. -/
theorem isSimilitudeWith_intPlaneScaleFst (k : ℤ) :
    IsSimilitudeWith intPlaneAltForm k (intPlaneScaleFst k) := by
  intro x y
  simp only [intPlaneAltForm_apply, intPlaneScaleFst_apply]
  ring

/-- Non-isometry witness: `intPlaneScaleFst 2` is a similitude of `intPlaneAltForm` (with multiplier
$2$) that is not an isometry. -/
theorem not_isIsometry_intPlaneScaleFst_two :
    ¬ IsIsometry intPlaneAltForm (intPlaneScaleFst 2) := by
  intro h
  have hval := h.apply (0, 1) (1, 0)
  norm_num at hval

/-- Negative similitude witness: for every nonzero $c \in \mathbb{Z}$, `intPlaneScaleFst 0` is not a
similitude of `intPlaneAltForm` with multiplier $c$. -/
theorem not_isSimilitudeWith_intPlaneScaleFst_zero_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    ¬ IsSimilitudeWith intPlaneAltForm c (intPlaneScaleFst 0) := by
  intro h
  have hval := h.apply (0, 1) (1, 0)
  simp only [intPlaneScaleFst_apply, mul_zero, intPlaneAltForm_apply, mul_one, sub_zero] at hval
  exact hc hval.symm

/-- First-coordinate projection endomorphism $(x_1, x_2) \mapsto (x_1, 0)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def intPlaneProjFst : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.1, 0)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Definitional unfolding of the underlying function of
`PaperLib.LinearMap.BilinForm.intPlaneProjFst`. -/
lemma intPlaneProjFst_def :
    ⇑intPlaneProjFst = fun x : ℤ × ℤ ↦ (x.1, 0) :=
  rfl

/-- Evaluating `intPlaneProjFst` on $(x_1, x_2)$ projects onto the first coordinate $(x_1, 0)$. -/
@[simp, grind =]
lemma intPlaneProjFst_apply (x : ℤ × ℤ) :
    intPlaneProjFst x = (x.1, 0) :=
  rfl

/-- Negative similitude witness: for every nonzero $c \in \mathbb{Z}$, the first-coordinate
projection `intPlaneProjFst` is not a similitude of `intPlaneAltForm` with multiplier $c$. -/
theorem not_isSimilitudeWith_intPlaneProjFst_of_ne_zero {c : ℤ} (hc : c ≠ 0) :
    ¬ IsSimilitudeWith intPlaneAltForm c intPlaneProjFst := by
  intro h
  have hval := h.apply (0, 1) (1, 0)
  simp only [intPlaneProjFst_apply, intPlaneAltForm_apply, mul_zero, sub_self, mul_one,
    sub_zero] at hval
  exact hc hval.symm

/-- Negative twisted-equivariance witness: under the standard diagonal scalar action of
$\mathbb{Z}^\times$ on $\mathbb{Z} \times \mathbb{Z}$ (which scales `intPlaneAltForm` by $u^2 = 1$),
`intPlaneAltForm` is not $\mathrm{id}_{\mathbb{Z}^\times}$-twisted equivariant. -/
theorem not_isTwistedEquivariant_intPlaneAltForm_id_diagonal :
    ¬ IsTwistedEquivariant intPlaneAltForm (MonoidHom.id ℤˣ) := by
  intro h
  have hval := h.apply (-1 : ℤˣ) (0, 1) (1, 0)
  norm_num [Units.smul_def] at hval

namespace IntPlaneScaleFst

/-- Scalar action of $\mathbb{Z}^\times$ on $\mathbb{Z} \times \mathbb{Z}$ scaling the first
coordinate: $(u, (x_1, x_2)) \mapsto (u x_1, x_2)$, registered as a `scoped` instance so it does
not collide with the default diagonal `Units` action. -/
@[instance_reducible]
scoped instance instSMulIntUnits : SMul ℤˣ (ℤ × ℤ) where
  smul u x := ((u : ℤ) * x.1, x.2)

/-- Distributive multiplicative action of $\mathbb{Z}^\times$ on $\mathbb{Z} \times \mathbb{Z}$
via first-coordinate scaling $(u, (x_1, x_2)) \mapsto (u x_1, x_2)$. -/
@[instance_reducible]
scoped instance instDistribMulActionIntUnits :
    DistribMulAction ℤˣ (ℤ × ℤ) where
  smul := (· • ·)
  one_smul x := Prod.ext (one_mul x.1) rfl
  mul_smul u₁ u₂ x :=
    Prod.ext ((congrArg (· * x.1) (Units.val_mul u₁ u₂)).trans (mul_assoc _ _ _)) rfl
  smul_zero u := Prod.ext (mul_zero (u : ℤ)) rfl
  smul_add u x y := Prod.ext (mul_add (u : ℤ) x.1 y.1) rfl

/-- Under `PaperLib.LinearMap.BilinForm.IntPlaneScaleFst`, the $\mathbb{Z}^\times$-action on
$\mathbb{Z} \times \mathbb{Z}$ commutes with $\mathbb{Z}$-scalar multiplication. -/
scoped instance instSMulCommClassIntUnits :
    SMulCommClass ℤˣ ℤ (ℤ × ℤ) where
  smul_comm u r x := Prod.ext (mul_left_comm (u : ℤ) r x.1) rfl

end IntPlaneScaleFst

section IntUnitsScaleFst

open scoped IntPlaneScaleFst

/-- Positive twisted-equivariance witness: $\mathbb{Z}^\times$ acting on
$\mathbb{Z} \times \mathbb{Z}$ via $(u, (x_1, x_2)) \mapsto (u x_1, x_2)$ satisfies
`IsTwistedEquivariant intPlaneAltForm (MonoidHom.id ℤˣ)`. -/
theorem isTwistedEquivariant_intPlaneAltForm_id :
    IsTwistedEquivariant intPlaneAltForm (MonoidHom.id ℤˣ) := by
  intro u x y
  change intPlaneAltForm ((u : ℤ) * x.1, x.2) ((u : ℤ) * y.1, y.2) =
    (u : ℤ) * intPlaneAltForm x y
  simp only [intPlaneAltForm_apply]
  ring

/-- Evaluating the multiplier character at $-1 \in \mathbb{Z}^\times$ under the first-coordinate
$\mathbb{Z}^\times$-action yields $-1 \in \mathbb{Z}^\times$. -/
@[simp]
theorem similitudeMultiplier_intPlaneAltForm_neg_one :
    similitudeMultiplier intPlaneAltForm
      (isTwistedEquivariant_intPlaneAltForm_id.toSimilitudeGroup (-1 : ℤˣ)) = -1 :=
  rfl

/-- Active non-isometric group-element witness: $-1 \in \mathbb{Z}^\times$ acts on
`intPlaneAltForm` with nontrivial multiplier $-1 \ne 1$. -/
theorem similitudeMultiplier_intPlaneAltForm_neg_one_ne_one :
    similitudeMultiplier intPlaneAltForm
      (isTwistedEquivariant_intPlaneAltForm_id.toSimilitudeGroup (-1 : ℤˣ)) ≠ 1 := by
  decide

end IntUnitsScaleFst

end IntPlaneWitnesses

end PaperLib.LinearMap.BilinForm
