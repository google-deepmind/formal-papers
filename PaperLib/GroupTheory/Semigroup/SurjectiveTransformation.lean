module

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.TransformationGreen
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Surjective Transformation Monoids, Minimal Ideals, and Semigroup Kernels

This module develops two general pieces of semigroup infrastructure on canonical carriers:

1. **Semigroup kernels (`Semigroup.kernel`) and minimal-ideal equivalence**:
   bridge `Semigroup.isIdeal_iff_nonempty_and_isTwoSidedIdeal` connecting
   `PaperLib.Combinatorics.CentralSet.IdealKernel`'s `Semigroup.IsIdeal` with
   `Semigroup.IsTwoSidedIdeal`, the intersection `Semigroup.kernel`, characterization
   `Semigroup.isMinimalIdeal_iff_eq_kernel`, and invariance across `MulEquiv` and `MulOpposite`.
2. **The surjective transformation monoid `Semigroup.surjectiveEndOp X` ($\Omega(X)$)**: realized as
   a submonoid of `(Function.End X)ᵐᵒᵖ` with diagram-order composition
   `((α * β).1.unop) x = β.1.unop (α.1.unop x)`, units characterization as bijections,
   characterization of von Neumann regularity
   (`Semigroup.isVonNeumannRegularElem_surjectiveEndOp_iff` and
   `Semigroup.isRegular_surjectiveEndOp_iff_finite`), and `Semigroup.IsIndexedPartition` for
   $X$-indexed partitions.
3. **Konieczny's Green's relations on `Semigroup.surjectiveEndOp X`**: exact fiber-cardinality and
   kernel characterizations of $\le_{\mathcal{L}}$, $\mathcal{L}$, $\le_{\mathcal{R}}$,
   $\mathcal{R}$, $\mathcal{H}$, $\mathcal{D}$, $\le_{\mathcal{J}}$, and $\mathcal{J}$,
   together with the finiteness dichotomy `(∀ α β, GreenD α β ↔ GreenJ α β) ↔ Finite X`.
4. **Non-full fibers, ideals, and kernel of `Semigroup.surjectiveEndOp X`**: the non-full fiber set
   `Semigroup.nonFullFiberSet` ($N(\alpha)$) and cardinal count `Semigroup.nonFullFiberCard`
   ($n(\alpha)$), the sub-multiplicativity bound `n(α * β) ≤ min (n α) (n β)`, ideal generation via
   indexed partitions, and Konieczny's kernel theorem
   `K(surjectiveEndOp X) = {α | nonFullFiberCard α.1.unop = 0}` when `Infinite X`.

## Main declarations

- `Semigroup.isIdeal_iff_nonempty_and_isTwoSidedIdeal`, `Semigroup.kernel`,
  `Semigroup.mem_kernel_iff`, `Semigroup.kernel_eq_of_isMinimalIdeal`,
  `Semigroup.isMinimalIdeal_kernel_of_nonempty`, `Semigroup.isMinimalIdeal_iff_eq_kernel`,
  `MulEquiv.image_kernel`, `MulEquiv.isMinimalIdeal_image_iff`, `Semigroup.isMinimalIdeal_op_iff`:
  semigroup kernels and minimal two-sided ideals.
- `Semigroup.surjectiveEndOp`, `Semigroup.mem_surjectiveEndOp_iff`, `Semigroup.mkSurjectiveEndOp`,
  `Semigroup.isUnit_surjectiveEndOp_iff_bijective`,
  `Semigroup.isVonNeumannRegularElem_surjectiveEndOp_iff`,
  `Semigroup.isRegular_surjectiveEndOp_iff_finite`: the surjective transformation monoid and its
  units and regularity.
- `Semigroup.IsIndexedPartition`, `Semigroup.IsIndexedPartition.surjective_selector`,
  `Semigroup.surjectiveEndOp_greenLLE_iff`, `Semigroup.surjectiveEndOp_greenL_iff`,
  `Semigroup.surjectiveEndOp_greenRLE_iff`, `Semigroup.surjectiveEndOp_greenR_iff`,
  `Semigroup.surjectiveEndOp_greenH_iff`, `Semigroup.surjectiveEndOp_greenD_iff`,
  `Semigroup.surjectiveEndOp_greenJLE_iff`, `Semigroup.surjectiveEndOp_greenJ_iff`,
  `Semigroup.surjectiveEndOp_greenD_iff_greenJ_iff_finite`: Konieczny's Green's relations on
  $\Omega(X)$.
- `Semigroup.nonFullFiberSet`, `Semigroup.nonFullFiberCard`,
  `Semigroup.nonFullFiberCard_comp_le_min`, `Semigroup.surjectiveEndOp.idealGen`,
  `Semigroup.surjectiveEndOp.isTwoSidedIdeal_iff`,
  `Semigroup.surjectiveEndOp.isMinimalIdeal_nonFullFiberCard_eq_zero`,
  `Semigroup.surjectiveEndOp.kernel_eq`: non-full fibers, ideal classification, and kernel of
  $\Omega(X)$, plus concrete `[Nontrivial]` witnesses on `ℕ`.

## References

* Mosarof Sarkar, Shubh N. Singh, *On certain semigroups of transformations with an invariant
  set*, arXiv:2107.00726 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

/-! ### 1. Minimal Two-Sided Ideals and Semigroup Kernels -/

section MinimalIdealAndKernel

/-- A subset $I \subseteq S$ is a (nonempty two-sided) ideal (`Semigroup.IsIdeal S I`) if and
only if $I$ is nonempty and satisfies `Semigroup.IsTwoSidedIdeal I`. -/
theorem isIdeal_iff_nonempty_and_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S} :
    IsIdeal S I ↔ I.Nonempty ∧ IsTwoSidedIdeal I :=
  ⟨fun hI ↦ ⟨hI.nonempty, ⟨fun s _ hp ↦ hI.mul_left s hp, fun _ s hx ↦ hI.mul_right hx s⟩⟩,
   fun ⟨hne, hI⟩ ↦ ⟨⟨hne, hI.1⟩, ⟨hne, fun p hp s ↦ hI.2 p s hp⟩⟩⟩

/-- A subset $I \subseteq S$ is a minimal ideal (`Semigroup.IsMinimalIdeal S I`) if and only if
$I$ is nonempty, two-sided, and contained in every nonempty two-sided ideal of $S$. -/
theorem isMinimalIdeal_iff_forall_subset {S : Type*} [Semigroup S] {I : Set S} :
    IsMinimalIdeal S I ↔
      I.Nonempty ∧ IsTwoSidedIdeal I ∧
        ∀ J : Set S, J.Nonempty → IsTwoSidedIdeal J → I ⊆ J := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hI, hsub⟩ ↦ ?_⟩
  · obtain ⟨hne, hI⟩ := isIdeal_iff_nonempty_and_isTwoSidedIdeal.mp h.isIdeal
    exact ⟨hne, hI, fun J hJ_ne hJ ↦
      h.subset_of_isIdeal (isIdeal_iff_nonempty_and_isTwoSidedIdeal.mpr ⟨hJ_ne, hJ⟩)⟩
  · refine isMinimalIdeal_iff.mpr
      ⟨isIdeal_iff_nonempty_and_isTwoSidedIdeal.mpr ⟨hne, hI⟩, fun J hJI hJ ↦ ?_⟩
    obtain ⟨hJ_ne, hJ'⟩ := isIdeal_iff_nonempty_and_isTwoSidedIdeal.mp hJ
    exact Set.Subset.antisymm hJI (hsub J hJ_ne hJ')

/-- The *kernel* $K(S)$ of a semigroup $S$, defined as the intersection of all nonempty two-sided
ideals of $S$ (equal to the unique minimal ideal whenever one exists). -/
@[expose] noncomputable def kernel (S : Type*) [Semigroup S] : Set S :=
  ⋂₀ {I : Set S | I.Nonempty ∧ IsTwoSidedIdeal I}

/-- Definitional unfolding of `Semigroup.kernel`. -/
lemma kernel_def (S : Type*) [Semigroup S] :
    kernel S = ⋂₀ {I : Set S | I.Nonempty ∧ IsTwoSidedIdeal I} := rfl

/-- Membership characterization for `Semigroup.kernel`. -/
@[grind =] theorem mem_kernel_iff {S : Type*} [Semigroup S] {x : S} :
    x ∈ kernel S ↔ ∀ I : Set S, I.Nonempty → IsTwoSidedIdeal I → x ∈ I := by
  simp only [kernel, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- `Semigroup.kernel S` is contained in every nonempty two-sided ideal of $S$. -/
theorem kernel_subset_of_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hne : I.Nonempty) (hI : IsTwoSidedIdeal I) : kernel S ⊆ I :=
  Set.sInter_subset_of_mem ⟨hne, hI⟩

/-- `Semigroup.kernel S` is a two-sided ideal of $S$. -/
theorem isTwoSidedIdeal_kernel {S : Type*} [Semigroup S] :
    IsTwoSidedIdeal (kernel S) :=
  isTwoSidedIdeal_sInter fun _ ⟨_, hI⟩ ↦ hI

/-- Whenever `I` is a minimal ideal of $S$, `Semigroup.kernel S = I`. -/
theorem kernel_eq_of_isMinimalIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hI : IsMinimalIdeal S I) : kernel S = I := by
  obtain ⟨hne, hI'⟩ := isIdeal_iff_nonempty_and_isTwoSidedIdeal.mp hI.isIdeal
  exact Set.Subset.antisymm (kernel_subset_of_isTwoSidedIdeal hne hI')
    (Set.subset_sInter fun _ ⟨hJ_ne, hJ⟩ ↦
      hI.subset_of_isIdeal (isIdeal_iff_nonempty_and_isTwoSidedIdeal.mpr ⟨hJ_ne, hJ⟩))

/-- If `Semigroup.kernel S` is nonempty, then it is the minimal ideal of $S$. -/
theorem isMinimalIdeal_kernel_of_nonempty {S : Type*} [Semigroup S]
    (hne : (kernel S).Nonempty) : IsMinimalIdeal S (kernel S) :=
  isMinimalIdeal_iff_forall_subset.mpr
    ⟨hne, isTwoSidedIdeal_kernel, fun _ hJ_ne hJ ↦ kernel_subset_of_isTwoSidedIdeal hJ_ne hJ⟩

/-- A subset $I \subseteq S$ is the minimal ideal of $S$ iff $I$ is nonempty and
$I = \mathrm{kernel}(S)$. -/
theorem isMinimalIdeal_iff_eq_kernel {S : Type*} [Semigroup S] {I : Set S} :
    IsMinimalIdeal S I ↔ I.Nonempty ∧ I = kernel S :=
  ⟨fun h ↦ ⟨h.nonempty, (kernel_eq_of_isMinimalIdeal h).symm⟩,
   fun ⟨hne, hEq⟩ ↦ hEq ▸ isMinimalIdeal_kernel_of_nonempty (hEq ▸ hne)⟩

/-- Passing to `MulOpposite` preserves and reflects `IsMinimalIdeal` under `MulOpposite.op '' _`.
-/
theorem isMinimalIdeal_op_iff {S : Type*} [Semigroup S] {I : Set S} :
    IsMinimalIdeal Sᵐᵒᵖ (MulOpposite.op '' I) ↔ IsMinimalIdeal S I := by
  have hideal : ∀ J : Set S,
      IsTwoSidedIdeal (MulOpposite.op '' J) ↔ IsTwoSidedIdeal J := fun J ↦ by
    refine ⟨fun hJ ↦ ⟨fun s x hx ↦ ?_, fun x s hx ↦ ?_⟩, fun hJ ↦ ⟨?_, ?_⟩⟩
    · rcases hJ.2 (MulOpposite.op x) (MulOpposite.op s) ⟨x, hx, rfl⟩ with ⟨y, hy, hyEq⟩
      rw [← MulOpposite.op_mul] at hyEq
      exact MulOpposite.op_injective hyEq ▸ hy
    · rcases hJ.1 (MulOpposite.op s) (MulOpposite.op x) ⟨x, hx, rfl⟩ with ⟨y, hy, hyEq⟩
      rw [← MulOpposite.op_mul] at hyEq
      exact MulOpposite.op_injective hyEq ▸ hy
    · rintro s _ ⟨x, hx, rfl⟩
      exact ⟨x * s.unop, hJ.2 x s.unop hx, by rw [MulOpposite.op_mul, MulOpposite.op_unop]⟩
    · rintro _ s ⟨x, hx, rfl⟩
      exact ⟨s.unop * x, hJ.1 s.unop x hx, by rw [MulOpposite.op_mul, MulOpposite.op_unop]⟩
  rw [isMinimalIdeal_iff_forall_subset, isMinimalIdeal_iff_forall_subset]
  refine ⟨fun ⟨hne, hI, hsub⟩ ↦ ⟨hne.of_image, (hideal I).mp hI, fun J hJ_ne hJ ↦ ?_⟩,
    fun ⟨hne, hI, hsub⟩ ↦ ⟨hne.image _, (hideal I).mpr hI, fun J hJ_ne hJ ↦ ?_⟩⟩
  · exact Set.image_subset_image_iff MulOpposite.op_injective |>.mp
      (hsub (MulOpposite.op '' J) (hJ_ne.image _) ((hideal J).mpr hJ))
  · have hpre : IsTwoSidedIdeal (MulOpposite.op ⁻¹' J) :=
      ⟨fun s x hx ↦ by
          change MulOpposite.op (s * x) ∈ J
          rw [MulOpposite.op_mul]
          exact hJ.2 (MulOpposite.op x) (MulOpposite.op s) hx,
       fun x s hx ↦ by
          change MulOpposite.op (x * s) ∈ J
          rw [MulOpposite.op_mul]
          exact hJ.1 (MulOpposite.op s) (MulOpposite.op x) hx⟩
    have hpre_ne : (MulOpposite.op ⁻¹' J).Nonempty :=
      ⟨hJ_ne.some.unop, by simpa only [Set.mem_preimage, MulOpposite.op_unop] using hJ_ne.some_mem⟩
    have hI_sub := hsub (MulOpposite.op ⁻¹' J) hpre_ne hpre
    rintro z ⟨w, hwI, rfl⟩
    exact hI_sub hwI

end MinimalIdealAndKernel

end Semigroup

namespace MulEquiv

open Semigroup

/-- Any multiplicative equivalence preserves `Semigroup.kernel`. -/
theorem image_kernel {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    e '' kernel S = kernel T := by
  ext y
  simp only [Set.mem_image, mem_kernel_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, fun I hI_ne hI ↦ ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩ I hI_ne hI
    have hpre := hx (e ⁻¹' I) ⟨e.symm hI_ne.some, by
        simpa only [Set.mem_preimage, apply_symm_apply] using hI_ne.some_mem⟩
      (hI.preimage e.toMulHom)
    simpa only [Set.mem_preimage] using hpre
  · have hpre := hy (e.symm ⁻¹' I) ⟨e hI_ne.some, by
        simpa only [Set.mem_preimage, symm_apply_apply] using hI_ne.some_mem⟩
      (hI.preimage e.symm.toMulHom)
    simpa only [Set.mem_preimage] using hpre

/-- Any multiplicative equivalence preserves and reflects `Semigroup.IsMinimalIdeal`. -/
theorem isMinimalIdeal_image_iff {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T)
    {I : Set S} : IsMinimalIdeal T (e '' I) ↔ IsMinimalIdeal S I := by
  simp only [isMinimalIdeal_iff_eq_kernel, Set.image_nonempty, ← e.image_kernel,
    Set.image_eq_image e.injective]

end MulEquiv

namespace Semigroup

/-! ### 2. The Surjective Transformation Monoid `Semigroup.surjectiveEndOp X` ($\Omega(X)$) -/

section SurjectiveEndOp

/-- The monoid $\Omega(X)$ of all surjective self-maps of $X$, realized as a submonoid of
`(Function.End X)ᵐᵒᵖ` with diagram-order multiplication `(α * β).1.unop x = β.1.unop (α.1.unop x)`.
-/
@[expose] def surjectiveEndOp (X : Type*) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | Function.Surjective α.unop}
  one_mem' := Function.surjective_id
  mul_mem' hα hβ := hβ.comp hα

/-- Definitional unfolding of `Semigroup.surjectiveEndOp`. -/
lemma surjectiveEndOp_def (X : Type*) :
    (surjectiveEndOp X : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | Function.Surjective α.unop} := rfl

/-- Membership characterization for `Semigroup.surjectiveEndOp`. -/
@[simp, grind =] theorem mem_surjectiveEndOp_iff {X : Type*} {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ surjectiveEndOp X ↔ Function.Surjective α.unop := Iff.rfl

/-- Extensionality for elements of `Semigroup.surjectiveEndOp X`. -/
@[ext] theorem surjectiveEndOp_ext {X : Type*} {α β : surjectiveEndOp X}
    (h : ∀ x : X, α.val.unop x = β.val.unop x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Every element of `Semigroup.surjectiveEndOp X` has a surjective underlying self-map. -/
theorem surjectiveEndOp.surjective {X : Type*} (α : surjectiveEndOp X) :
    Function.Surjective α.val.unop := α.property

/-- Underlying action of the identity element of `Semigroup.surjectiveEndOp X`. -/
@[grind =] theorem surjectiveEndOp_unop_one {X : Type*} (x : X) :
    ((1 : surjectiveEndOp X) : (Function.End X)ᵐᵒᵖ).unop x = x := rfl

/-- Underlying action of a product in `Semigroup.surjectiveEndOp X` in diagram order. -/
@[grind =] theorem surjectiveEndOp_unop_mul {X : Type*} (α β : surjectiveEndOp X) (x : X) :
    ((α * β : surjectiveEndOp X) : (Function.End X)ᵐᵒᵖ).unop x = β.val.unop (α.val.unop x) := rfl

/-- Constructs an element of `Semigroup.surjectiveEndOp X` from a surjective map `f : X → X`. -/
@[expose]
def mkSurjectiveEndOp {X : Type*} (f : X → X) (hf : Function.Surjective f) : surjectiveEndOp X :=
  ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkSurjectiveEndOp`. -/
lemma mkSurjectiveEndOp_def {X : Type*} (f : X → X) (hf : Function.Surjective f) :
    mkSurjectiveEndOp f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkSurjectiveEndOp`. -/
@[simp, grind =] theorem mkSurjectiveEndOp_unop {X : Type*} (f : X → X)
    (hf : Function.Surjective f) (x : X) :
    (mkSurjectiveEndOp f hf).val.unop x = f x := rfl

/-- An element of `Semigroup.surjectiveEndOp X` is a unit iff its underlying map is bijective. -/
theorem isUnit_surjectiveEndOp_iff_bijective {X : Type*} {α : surjectiveEndOp X} :
    IsUnit α ↔ Function.Bijective α.val.unop := by
  refine ⟨fun hunit ↦ ?_, fun hbij ↦ ?_⟩
  · have hu : IsUnit (α : (Function.End X)ᵐᵒᵖ) := hunit.map (surjectiveEndOp X).subtype
    rw [← MulOpposite.op_unop (α : (Function.End X)ᵐᵒᵖ)] at hu
    exact isUnit_endOp_iff_bijective.mp hu
  · let e : X ≃ X := Equiv.ofBijective α.val.unop hbij
    refine ⟨{ val := α
              inv := mkSurjectiveEndOp e.symm e.symm.surjective
              val_inv := surjectiveEndOp_ext e.symm_apply_apply
              inv_val := surjectiveEndOp_ext e.apply_symm_apply }, rfl⟩

/-- When `X` is finite, every element of `Semigroup.surjectiveEndOp X` is a unit, so
`surjectiveEndOp X` equals the group of units of `(Function.End X)ᵐᵒᵖ`. -/
theorem surjectiveEndOp_eq_isUnit_submonoid_of_finite (X : Type*) [Finite X] :
    surjectiveEndOp X = IsUnit.submonoid (Function.End X)ᵐᵒᵖ := by
  ext α
  rw [mem_surjectiveEndOp_iff, IsUnit.mem_submonoid_iff, ← MulOpposite.op_unop α,
    isUnit_endOp_iff_bijective, MulOpposite.unop_op]
  exact ⟨fun h ↦ Finite.surjective_iff_bijective.mp h, fun h ↦ h.2⟩

/-- An element of `Semigroup.surjectiveEndOp X` is von Neumann regular iff it is a unit
(equivalently, its underlying map is bijective). -/
theorem isVonNeumannRegularElem_surjectiveEndOp_iff {X : Type*} {α : surjectiveEndOp X} :
    IsVonNeumannRegularElem α ↔ IsUnit α := by
  refine ⟨fun ⟨β, hβ⟩ ↦ isUnit_surjectiveEndOp_iff_bijective.mpr ⟨fun x₁ x₂ hx ↦ ?_, α.property⟩,
    fun hu ↦ hu.isVonNeumannRegularElem⟩
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  have hcomp : Function.Surjective (βf ∘ αf) := β.property.comp α.property
  obtain ⟨z₁, hz₁⟩ := hcomp x₁
  obtain ⟨z₂, hz₂⟩ := hcomp x₂
  have h1 : αf (βf (αf z₁)) = αf z₁ :=
    congrArg (fun γ : surjectiveEndOp X ↦ γ.val.unop z₁) hβ.eq
  have h2 : αf (βf (αf z₂)) = αf z₂ :=
    congrArg (fun γ : surjectiveEndOp X ↦ γ.val.unop z₂) hβ.eq
  have hx₁ : βf (αf z₁) = x₁ := hz₁
  have hx₂ : βf (αf z₂) = x₂ := hz₂
  have hz : αf z₁ = αf z₂ := by
    calc αf z₁ = αf (βf (αf z₁)) := h1.symm
      _ = αf x₁ := by rw [hx₁]
      _ = αf x₂ := hx
      _ = αf (βf (αf z₂)) := by rw [hx₂]
      _ = αf z₂ := h2
  calc x₁ = βf (αf z₁) := hx₁.symm
    _ = βf (αf z₂) := congrArg βf hz
    _ = x₂ := hx₂

/-- The surjective transformation monoid `Semigroup.surjectiveEndOp X` is regular iff `X` is
finite. -/
theorem isRegular_surjectiveEndOp_iff_finite {X : Type*} :
    IsRegular (surjectiveEndOp X) ↔ Finite X := by
  classical
  refine ⟨fun hreg ↦ ?_, fun hfin α ↦ ?_⟩
  · by_contra hnotfin
    have hinf : Infinite X := not_finite_iff_infinite.mp hnotfin
    let ι : ℕ ↪ X := Infinite.natEmbedding X
    let f : X → X := fun x ↦
      if hx : x ∈ Set.range ι then ι (Classical.choose hx - 1) else x
    have hf_surj : Function.Surjective f := fun y ↦ by
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨n, rfl⟩ := hy
        have hex : ∃ m : ℕ, ι m = ι (n + 1) := ⟨n + 1, rfl⟩
        refine ⟨ι (n + 1), ?_⟩
        have hch : Classical.choose hex = n + 1 := ι.injective (Classical.choose_spec hex)
        have hmem : ι (n + 1) ∈ Set.range ι := hex
        have hspec : Classical.choose hmem = n + 1 := hch
        simp only [f, hmem, ↓reduceDIte, hspec, Nat.add_sub_cancel]
      · exact ⟨y, by simp only [f, hy, ↓reduceDIte]⟩
    let α : surjectiveEndOp X := mkSurjectiveEndOp f hf_surj
    have hbij : Function.Bijective f :=
      isUnit_surjectiveEndOp_iff_bijective.mp
        (isVonNeumannRegularElem_surjectiveEndOp_iff.mp (hreg α))
    have hmem0 : ι 0 ∈ Set.range ι := ⟨0, rfl⟩
    have hmem1 : ι 1 ∈ Set.range ι := ⟨1, rfl⟩
    have hc0 : Classical.choose hmem0 = 0 := ι.injective (Classical.choose_spec hmem0)
    have hc1 : Classical.choose hmem1 = 1 := ι.injective (Classical.choose_spec hmem1)
    have h01 : f (ι 0) = f (ι 1) := by
      simp only [f, hmem0, hmem1, ↓reduceDIte, hc0, hc1]
    exact Nat.zero_ne_one (ι.injective (hbij.1 h01))
  · exact isVonNeumannRegularElem_surjectiveEndOp_iff.mpr
      (isUnit_surjectiveEndOp_iff_bijective.mpr ⟨Finite.injective_iff_surjective.mpr α.property,
          α.property⟩)

end SurjectiveEndOp

/-! ### 3. Indexed Partitions and Konieczny's Green's Relations on $\Omega(X)$ -/

section IndexedPartition

/-- A family `P : Y → Set Y` is a *$Y$-indexed partition* of $Y$ if every block `P y` is nonempty,
distinct blocks are pairwise disjoint, and `⋃ y, P y = Set.univ`. -/
@[expose] def IsIndexedPartition {Y : Type*} (P : Y → Set Y) : Prop :=
  (∀ y : Y, (P y).Nonempty) ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧ ⋃ y : Y, P y = Set.univ

/-- Definitional unfolding of `Semigroup.IsIndexedPartition`. -/
lemma isIndexedPartition_def {Y : Type*} (P : Y → Set Y) :
    IsIndexedPartition P =
      ((∀ y : Y, (P y).Nonempty) ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
        ⋃ y : Y, P y = Set.univ) := rfl

/-- Characterization of `Semigroup.IsIndexedPartition`. -/
@[grind =] theorem isIndexedPartition_iff {Y : Type*} {P : Y → Set Y} :
    IsIndexedPartition P ↔
      (∀ y : Y, (P y).Nonempty) ∧ (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
        ⋃ y : Y, P y = Set.univ := Iff.rfl

/-- Every element belongs to a unique block of a `Semigroup.IsIndexedPartition`. -/
theorem IsIndexedPartition.existsUnique {Y : Type*} {P : Y → Set Y} (hP : IsIndexedPartition P)
    (w : Y) : ∃! y : Y, w ∈ P y := by
  have hw : w ∈ ⋃ y : Y, P y := hP.2.2 ▸ Set.mem_univ w
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hw
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hP.2.1 hne) hy' hy

/-- The discrete singleton partition `y ↦ {y}` is a `Semigroup.IsIndexedPartition`. -/
theorem isIndexedPartition_singleton (Y : Type*) : IsIndexedPartition (fun y : Y ↦ ({y} : Set Y)) :=
  ⟨fun y ↦ ⟨y, rfl⟩, fun _ _ hne ↦ Set.disjoint_singleton.mpr hne, Set.ext fun x ↦ by simp⟩

/-- The fibers `y ↦ f ⁻¹' {y}` of any surjective map `f : Y → Y` form an indexed partition. -/
theorem isIndexedPartition_preimage_of_surjective {Y : Type*} {f : Y → Y}
    (hf : Function.Surjective f) : IsIndexedPartition (fun y : Y ↦ f ⁻¹' {y}) :=
  ⟨fun y ↦ hf y, fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂),
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨f x, rfl⟩⟩

/-- Any indexed partition `P` of $Y$ induces a surjective self-map `δ : Y → Y` whose fibers are
precisely `P y`. -/
theorem IsIndexedPartition.surjective_selector {Y : Type*} {P : Y → Set Y}
    (hP : IsIndexedPartition P) :
    ∃ δ : Y → Y, Function.Surjective δ ∧ ∀ y : Y, δ ⁻¹' {y} = P y := by
  classical
  let δ : Y → Y := fun w ↦ Classical.choose (hP.existsUnique w).exists
  have hmem : ∀ w : Y, w ∈ P (δ w) := fun w ↦ Classical.choose_spec (hP.existsUnique w).exists
  refine ⟨δ, fun y ↦ ?_, fun y ↦ Set.ext fun w ↦ ⟨fun hw ↦ hw ▸ hmem w, fun hw ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := hP.1 y
    exact ⟨w, (hP.existsUnique w).unique (hmem w) hw⟩
  · exact (hP.existsUnique w).unique (hmem w) hw

end IndexedPartition

section KoniecznyGreen

private lemma surjective_of_nonempty_of_mk_le.{u} {A B : Type u} (hA : Nonempty A)
    (hcard : Cardinal.mk A ≤ Cardinal.mk B) :
    ∃ φ : B → A, Function.Surjective φ := by
  classical
  obtain ⟨ι⟩ := (Cardinal.le_def A B).mp hcard
  let a₀ : A := Classical.arbitrary A
  let φ : B → A := fun b ↦ if hb : ∃ a : A, ι a = b then Classical.choose hb else a₀
  refine ⟨φ, fun a ↦ ⟨ι a, ?_⟩⟩
  have hex : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
  have hch : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
  simp only [φ, dite_eq_left hex, hch]

private lemma nonempty_fiber_of_surjective {X : Type*} {f : X → X} (hf : Function.Surjective f)
    (y : X) : Nonempty ↑(f ⁻¹' {y}) :=
  let ⟨x, hx⟩ := hf y
  ⟨⟨x, hx⟩⟩

/-- **Konieczny's $\le_{\mathcal{L}}$-characterization**: in `surjectiveEndOp X`, `GreenLLE α β`
holds iff every fiber of `α` has cardinality at least that of the corresponding fiber of `β`. -/
theorem surjectiveEndOp_greenLLE_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenLLE α β ↔
        ∀ y : X, Cardinal.mk ↑(β.val.unop ⁻¹' {y}) ≤ Cardinal.mk ↑(α.val.unop ⁻¹' {y}) := by
  classical
  rw [greenLLE_monoid_iff]
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  refine ⟨?_, fun hcard ↦ ?_⟩
  · rintro ⟨γ, hγ⟩ y
    let γf : X → X := γ.val.unop
    have hpre : αf ⁻¹' {y} = γf ⁻¹' (βf ⁻¹' {y}) := by
      ext x
      have hx : βf (γf x) = αf x :=
        congrArg (fun η : surjectiveEndOp X ↦ η.val.unop x) hγ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hx]
    let φ : ↑(αf ⁻¹' {y}) → ↑(βf ⁻¹' {y}) := fun ⟨x, hx⟩ ↦
      ⟨γf x, by
        have hx' : x ∈ γf ⁻¹' (βf ⁻¹' {y}) := hpre ▸ hx
        exact hx'⟩
    refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨z, hz⟩ ↦ ?_
    obtain ⟨x, rfl⟩ := γ.property z
    exact ⟨⟨x, hpre.symm ▸ hz⟩, rfl⟩
  · have hφ : ∀ y : X,
        ∃ φ : ↑(αf ⁻¹' {y}) → ↑(βf ⁻¹' {y}), Function.Surjective φ := fun y ↦
      surjective_of_nonempty_of_mk_le (nonempty_fiber_of_surjective β.property y) (hcard y)
    choose φ hφ_surj using hφ
    let h : X → X := fun x ↦ (φ (αf x) ⟨x, rfl⟩).val
    have hh_comp : ∀ x : X, βf (h x) = αf x := fun x ↦
      (φ (αf x) ⟨x, rfl⟩).property
    have hh_surj : Function.Surjective h := fun z ↦ by
      obtain ⟨⟨x, hx⟩, hxz⟩ := hφ_surj (βf z) ⟨z, rfl⟩
      have hfn : ∀ (y : X) (hy : αf x = y), h x = (φ y ⟨x, hy⟩).val := fun y hy ↦ by
        cases hy
        rfl
      exact ⟨x, (hfn (βf z) hx).trans (congrArg Subtype.val hxz)⟩
    exact ⟨mkSurjectiveEndOp h hh_surj, surjectiveEndOp_ext hh_comp⟩

/-- **Konieczny ($\mathcal{L}$)**: in `surjectiveEndOp X`, `GreenL α β` holds iff `α` and `β` have
equipotent fibers at every point of `X`. -/
theorem surjectiveEndOp_greenL_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenL α β ↔ ∀ y : X, Cardinal.mk ↑(α.val.unop ⁻¹' {y}) =
        Cardinal.mk ↑(β.val.unop ⁻¹' {y}) := by
  rw [greenL_iff, surjectiveEndOp_greenLLE_iff, surjectiveEndOp_greenLLE_iff]
  exact ⟨fun ⟨h₁, h₂⟩ y ↦ le_antisymm (h₂ y) (h₁ y), fun h ↦ ⟨fun y ↦ (h y).ge, fun y ↦ (h y).le⟩⟩

/-- **Konieczny ($\le_{\mathcal{R}}$)**: in `surjectiveEndOp X`, `GreenRLE α β` holds iff
`Setoid.ker β.1.unop ≤ Setoid.ker α.1.unop`. -/
theorem surjectiveEndOp_greenRLE_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenRLE α β ↔ Setoid.ker β.val.unop ≤ Setoid.ker α.val.unop := by
  rw [greenRLE_monoid_iff]
  refine ⟨fun ⟨γ, hγ⟩ x y hxy ↦ ?_, fun hker ↦ ?_⟩
  · have hx : γ.val.unop (β.val.unop x) = α.val.unop x :=
      congrArg (fun η : surjectiveEndOp X ↦ η.val.unop x) hγ
    have hy : γ.val.unop (β.val.unop y) = α.val.unop y :=
      congrArg (fun η : surjectiveEndOp X ↦ η.val.unop y) hγ
    change α.val.unop x = α.val.unop y
    rw [← hx, ← hy, show β.val.unop x = β.val.unop y from hxy]
  · obtain ⟨u, hu⟩ := greenRLE_monoid_iff.mp
      (endOp_greenRLE_iff_ker_le.mpr (show Setoid.ker β.val.unop ≤ Setoid.ker α.val.unop from hker))
    have hu_surj : Function.Surjective u.unop := fun y ↦ by
      obtain ⟨x, hx⟩ := α.property y
      have hcomp : u.unop (β.val.unop x) = α.val.unop x :=
        congrArg (fun γ : (Function.End X)ᵐᵒᵖ ↦ γ.unop x) hu
      exact ⟨β.val.unop x, hcomp.trans hx⟩
    refine ⟨⟨u, hu_surj⟩, Subtype.ext hu⟩

/-- **Konieczny ($\mathcal{R}$)**: in `surjectiveEndOp X`, `GreenR α β` holds iff
`Setoid.ker α.1.unop = Setoid.ker β.1.unop`. -/
theorem surjectiveEndOp_greenR_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenR α β ↔ Setoid.ker α.val.unop = Setoid.ker β.val.unop := by
  rw [greenR_iff, surjectiveEndOp_greenRLE_iff, surjectiveEndOp_greenRLE_iff, le_antisymm_iff,
    and_comm]

/-- **Konieczny ($\mathcal{H}$)**: in `surjectiveEndOp X`, `GreenH α β` holds iff `α` and `β` have
equipotent fibers at every point and equal kernels. -/
theorem surjectiveEndOp_greenH_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenH α β ↔
      (∀ y : X, Cardinal.mk ↑(α.val.unop ⁻¹' {y}) = Cardinal.mk ↑(β.val.unop ⁻¹' {y})) ∧
        Setoid.ker α.val.unop = Setoid.ker β.val.unop := by
  rw [greenH_iff, surjectiveEndOp_greenL_iff, surjectiveEndOp_greenR_iff]

/-- **Konieczny's $\mathcal{D}$-characterization**: in `surjectiveEndOp X`, `GreenD α β` holds iff
there exists a permutation `π : Equiv.Perm X` matching fiber cardinalities of `α` and `β`. -/
theorem surjectiveEndOp_greenD_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenD α β ↔
      ∃ π : Equiv.Perm X,
        ∀ y : X, Cardinal.mk ↑(α.val.unop ⁻¹' {y}) = Cardinal.mk ↑(β.val.unop ⁻¹' {π y}) := by
  classical
  let βf : X → X := β.val.unop
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hL, hR⟩
    let γf : X → X := γ.val.unop
    have hker : Setoid.ker γf = Setoid.ker βf := surjectiveEndOp_greenR_iff.mp hR
    let toF : X → X := fun y ↦ βf (Classical.choose (γ.property y))
    let invF : X → X := fun z ↦ γf (Classical.choose (β.property z))
    have hleft : ∀ y : X, invF (toF y) = y := fun y ↦ by
      have h1 : βf (Classical.choose (β.property (toF y))) = βf (Classical.choose (γ.property y)) :=
        Classical.choose_spec (β.property (toF y))
      have hker1 : Setoid.ker βf (Classical.choose (β.property (toF y))) (Classical.choose
          (γ.property y)) := h1
      have hker2 : Setoid.ker γf (Classical.choose (β.property (toF y))) (Classical.choose
          (γ.property y)) :=
        hker ▸ hker1
      exact hker2.trans (Classical.choose_spec (γ.property y))
    have hright : ∀ z : X, toF (invF z) = z := fun z ↦ by
      have h1 : γf (Classical.choose (γ.property (invF z))) =
          γf (Classical.choose (β.property z)) :=
        Classical.choose_spec (γ.property (invF z))
      have hker1 : Setoid.ker γf (Classical.choose (γ.property (invF z))) (Classical.choose
          (β.property z)) := h1
      have hker2 : Setoid.ker βf (Classical.choose (γ.property (invF z))) (Classical.choose
          (β.property z)) :=
        hker.symm ▸ hker1
      exact hker2.trans (Classical.choose_spec (β.property z))
    let π : Equiv.Perm X := ⟨toF, invF, hleft, hright⟩
    refine ⟨π, fun y ↦ (surjectiveEndOp_greenL_iff.mp hL y).trans (congrArg Cardinal.mk ?_)⟩
    have hpre : γf ⁻¹' {y} = βf ⁻¹' {π y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · exact (Setoid.ext_iff.mp hker x (Classical.choose (γ.property y))).mp
          (hx.trans (Classical.choose_spec (γ.property y)).symm)
      · exact ((Setoid.ext_iff.mp hker x (Classical.choose (γ.property y))).mpr hx).trans
          (Classical.choose_spec (γ.property y))
    rw [hpre]
  · rintro ⟨π, hπ⟩
    let γ : surjectiveEndOp X := mkSurjectiveEndOp (π.symm ∘ βf) (π.symm.surjective.comp β.property)
    refine ⟨γ, surjectiveEndOp_greenL_iff.mpr fun y ↦ ?_, surjectiveEndOp_greenR_iff.mpr ?_⟩
    · have hpre : γ.val.unop ⁻¹' {y} = βf ⁻¹' {π y} := by
        ext x
        change π.symm (βf x) = y ↔ βf x = π y
        exact Equiv.symm_apply_eq π
      rw [hpre]
      exact hπ y
    · ext x₁ x₂
      change π.symm (βf x₁) = π.symm (βf x₂) ↔ βf x₁ = βf x₂
      exact π.symm.injective.eq_iff

private lemma card_fiber_of_comp_surjective {X : Type*} (γ : surjectiveEndOp X) (s : Set X) :
    Cardinal.mk s ≤ Cardinal.mk ↑(γ.val.unop ⁻¹' s) := by
  let γf : X → X := γ.val.unop
  let φ : ↑(γf ⁻¹' s) → s := fun ⟨x, hx⟩ ↦ ⟨γf x, hx⟩
  refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, hx⟩ := γ.property y
  have hx' : γf x = y := hx
  exact ⟨⟨x, (hx'.symm ▸ hy : γf x ∈ s)⟩, Subtype.ext hx'⟩

private lemma card_preimage_singleton_sum {X : Type*} (β : X → X) (S : Set X) :
    Cardinal.mk ↑(β ⁻¹' S) = Cardinal.sum (fun w : S ↦ Cardinal.mk ↑(β ⁻¹' {w.val})) := by
  have hdisj : Pairwise (fun w₁ w₂ : S ↦ Disjoint (β ⁻¹' {w₁.val}) (β ⁻¹' {w₂.val})) :=
    fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hunion : (⋃ w : S, β ⁻¹' {w.val}) = β ⁻¹' S := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨β x, hx, rfl⟩⟩
  rw [← hunion, Cardinal.mk_iUnion_eq_sum_mk hdisj]

private lemma cardinal_sum_singleton {X : Type*} (f : X → Cardinal) (y : X) :
    Cardinal.sum (fun w : ({y} : Set X) ↦ f w.val) = f y := by
  have h1 : Cardinal.sum (fun w : ({y} : Set X) ↦ f w.val) =
      Cardinal.mk (Σ w : ({y} : Set X), Quotient.out (f w.val)) := by
    rw [Cardinal.mk_sigma]
    exact congrArg Cardinal.sum (funext fun w ↦ (Cardinal.mk_out (f w.val)).symm)
  let eqv : (Σ w : ({y} : Set X), Quotient.out (f w.val)) ≃ Quotient.out (f y) :=
    { toFun := fun ⟨⟨w, hw⟩, z⟩ ↦ (Set.mem_singleton_iff.mp hw) ▸ z
      invFun := fun z ↦ ⟨⟨y, rfl⟩, z⟩
      left_inv := fun ⟨⟨w, hw⟩, z⟩ ↦ by
        obtain rfl := Set.mem_singleton_iff.mp hw
        rfl
      right_inv := fun z ↦ rfl }
  rw [h1, Cardinal.mk_congr eqv, Cardinal.mk_out]

/-- **Konieczny's $\le_{\mathcal{J}}$-characterization**: in `surjectiveEndOp X`, `GreenJLE α β`
holds iff there is an $X$-indexed partition `P` of $X$ such that for all `y : X`,
`|α⁻¹'{y}| ≥ ∑_{w ∈ P y} |β⁻¹'{w}|`. -/
theorem surjectiveEndOp_greenJLE_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenJLE α β ↔
      ∃ P : X → Set X, IsIndexedPartition P ∧
        ∀ y : X, Cardinal.sum (fun w : P y ↦ Cardinal.mk ↑(β.val.unop ⁻¹' {w.val})) ≤
          Cardinal.mk ↑(α.val.unop ⁻¹' {y}) := by
  rw [greenJLE_monoid_iff]
  let αf : X → X := α.val.unop
  let βf : X → X := β.val.unop
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, δ, hcomp⟩
    let γf : X → X := γ.val.unop
    let δf : X → X := δ.val.unop
    refine ⟨fun y ↦ δf ⁻¹' {y}, isIndexedPartition_preimage_of_surjective δ.property, fun y ↦ ?_⟩
    have hpre : αf ⁻¹' {y} = γf ⁻¹' (βf ⁻¹' (δf ⁻¹' {y})) := by
      ext x
      have hx : δf (βf (γf x)) = αf x :=
        congrArg (fun η : surjectiveEndOp X ↦ η.val.unop x) hcomp
      change αf x = y ↔ δf (βf (γf x)) = y
      rw [hx]
    change Cardinal.sum (fun w : (δf ⁻¹' {y}) ↦ Cardinal.mk ↑(βf ⁻¹' {w.val})) ≤
      Cardinal.mk ↑(αf ⁻¹' {y})
    rw [hpre, ← card_preimage_singleton_sum βf (δf ⁻¹' {y})]
    exact card_fiber_of_comp_surjective γ (βf ⁻¹' (δf ⁻¹' {y}))
  · rintro ⟨P, hP, hsum⟩
    obtain ⟨δ_fun, hδ_surj, hδ_pre⟩ := hP.surjective_selector
    let δ : surjectiveEndOp X := mkSurjectiveEndOp δ_fun hδ_surj
    have hle : GreenLLE α (β * δ) := surjectiveEndOp_greenLLE_iff.mpr fun y ↦ by
      have hpre : ((β * δ : surjectiveEndOp X).val.unop : X → X) ⁻¹' {y} = βf ⁻¹' (P y) := by
        ext x
        change δ_fun (βf x) = y ↔ βf x ∈ P y
        rw [← hδ_pre y, Set.mem_preimage, Set.mem_singleton_iff]
      change Cardinal.mk ↑(((β * δ : surjectiveEndOp X).val.unop : X → X) ⁻¹' {y}) ≤
        Cardinal.mk ↑(αf ⁻¹' {y})
      rw [hpre, card_preimage_singleton_sum βf (P y)]
      exact hsum y
    obtain ⟨γ, hγ⟩ := greenLLE_monoid_iff.mp hle
    exact ⟨γ, δ, by simpa only [mul_assoc] using hγ⟩

/-- **Konieczny ($\mathcal{J}$)**: in `surjectiveEndOp X`, `GreenJ α β` holds iff there exist
$X$-indexed partitions `P` and `Q` satisfying both fiber-sum inequalities. -/
theorem surjectiveEndOp_greenJ_iff {X : Type*} {α β : surjectiveEndOp X} :
    GreenJ α β ↔
      (∃ P : X → Set X, IsIndexedPartition P ∧
        ∀ y : X, Cardinal.sum (fun w : P y ↦ Cardinal.mk ↑(β.val.unop ⁻¹' {w.val})) ≤
          Cardinal.mk ↑(α.val.unop ⁻¹' {y})) ∧
      (∃ Q : X → Set X, IsIndexedPartition Q ∧
        ∀ y : X, Cardinal.sum (fun w : Q y ↦ Cardinal.mk ↑(α.val.unop ⁻¹' {w.val})) ≤
          Cardinal.mk ↑(β.val.unop ⁻¹' {y})) := by
  rw [greenJ_iff, surjectiveEndOp_greenJLE_iff, surjectiveEndOp_greenJLE_iff]

/-- Helper splitting an infinite type $Y$ into three sets $A, B, C$ each of cardinality `#Y`. -/
private lemma infinite_split_three {Y : Type*} [Infinite Y] :
    ∃ (A B : Set Y), Disjoint A B ∧
      Nonempty (Y ≃ A) ∧ Nonempty (Y ≃ B) ∧ Nonempty (Y ≃ ↑((A ∪ B)ᶜ : Set Y)) := by
  have hle : Cardinal.aleph0 ≤ Cardinal.mk Y := Cardinal.aleph0_le_mk Y
  have hcard : Cardinal.mk Y = Cardinal.mk (Y × ULift (Fin 3)) := by
    simp only [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_id,
      Cardinal.lift_natCast]
    exact (le_antisymm
      (Cardinal.mul_le_of_le hle le_rfl (Cardinal.natCast_lt_aleph0.le.trans hle))
      (Cardinal.le_mul_right (by norm_num : (3 : Cardinal) ≠ 0))).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let A : Set Y := {y | (e y).2.down = 0}
  let B : Set Y := {y | (e y).2.down = 1}
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun y hyA hyB ↦ by
    have h0 : (e y).2.down = 0 := hyA
    have h1 : (e y).2.down = 1 := hyB
    exact absurd (h0.symm.trans h1) (by decide)
  have eA : Y ≃ A :=
    { toFun := fun y ↦ ⟨e.symm (y, ⟨0⟩), by simp [A]⟩
      invFun := fun y ↦ (e y.val).1
      left_inv := fun y ↦ by simp
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
        have hy' : (e y).2 = ⟨0⟩ := congrArg ULift.up hy
        simpa only [← hy'] using e.symm_apply_apply y) }
  have eB : Y ≃ B :=
    { toFun := fun y ↦ ⟨e.symm (y, ⟨1⟩), by simp [B]⟩
      invFun := fun y ↦ (e y.val).1
      left_inv := fun y ↦ by simp
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
        have hy' : (e y).2 = ⟨1⟩ := congrArg ULift.up hy
        simpa only [← hy'] using e.symm_apply_apply y) }
  have eC : Y ≃ ↑((A ∪ B)ᶜ : Set Y) :=
    { toFun := fun y ↦ ⟨e.symm (y, ⟨2⟩), by
        simp only [Set.mem_compl_iff, Set.mem_union, A, B, Set.mem_ofPred_eq,
          Equiv.apply_symm_apply]
        decide⟩
      invFun := fun y ↦ (e y.val).1
      left_inv := fun y ↦ by simp
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
        have hy' : (e y).2 = ⟨2⟩ := by
          have ha0 : (e y).2.down ≠ 0 := fun h ↦ hy (Or.inl h)
          have ha1 : (e y).2.down ≠ 1 := fun h ↦ hy (Or.inr h)
          have h2 : (e y).2.down = 2 := by omega
          exact congrArg ULift.up h2
        simpa only [← hy'] using e.symm_apply_apply y) }
  exact ⟨A, B, hAB, ⟨eA⟩, ⟨eB⟩, ⟨eC⟩⟩

/-- Every infinite type $X$ admits a pair of $\mathcal{J}$-related elements of `surjectiveEndOp X`
that are not $\mathcal{D}$-related. -/
theorem exists_greenJ_and_not_greenD_surjectiveEndOp {X : Type*} [Infinite X] :
    ∃ α β : surjectiveEndOp X, GreenJ α β ∧ ¬ GreenD α β := by
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  obtain ⟨A, B, hAB, ⟨eA⟩, ⟨eB⟩, ⟨eC⟩⟩ := infinite_split_three (Y := X)
  have hCpq_card : Cardinal.mk ↑((A ∪ B)ᶜ : Set X) = Cardinal.mk ↑(({p, q}ᶜ : Set X)) := by
    rw [← Cardinal.mk_congr eC, Cardinal.mk_compl_of_infinite {p, q}
      (lt_of_lt_of_le (by simp) (Cardinal.aleph0_le_mk X))]
  have hCp_card : Cardinal.mk ↑((A ∪ B)ᶜ : Set X) = Cardinal.mk ↑(({p}ᶜ : Set X)) := by
    rw [← Cardinal.mk_congr eC, Cardinal.mk_compl_of_infinite {p}
      (lt_of_lt_of_le (by simp) (Cardinal.aleph0_le_mk X))]
  obtain ⟨epq⟩ := Cardinal.eq.mp hCpq_card
  obtain ⟨ep⟩ := Cardinal.eq.mp hCp_card
  let fFun : X → X := fun x ↦
    if x ∈ A then p else if x ∈ B then q else if hC : x ∈ (A ∪ B)ᶜ then (epq ⟨x, hC⟩).val else p
  let gFun : X → X := fun x ↦
    if x ∈ A ∪ B then p else if hC : x ∈ (A ∪ B)ᶜ then (ep ⟨x, hC⟩).val else p
  have hf_surj : Function.Surjective fFun := fun y ↦ by
    by_cases hyp : y = p
    · subst hyp
      refine ⟨eA y, ?_⟩
      simp only [fFun, (eA y).property, ↓reduceIte]
    · by_cases hyq : y = q
      · subst hyq
        refine ⟨eB y, ?_⟩
        have hnotA : (eB y).val ∉ A := Set.disjoint_right.mp hAB (eB y).property
        simp only [fFun, hnotA, ↓reduceIte, (eB y).property]
      · have hyc : y ∈ ({p, q}ᶜ : Set X) := by simp [hyp, hyq]
        refine ⟨(epq.symm ⟨y, hyc⟩).val, ?_⟩
        have hmem : (epq.symm ⟨y, hyc⟩).val ∈ (A ∪ B)ᶜ := (epq.symm ⟨y, hyc⟩).property
        have hnotA : (epq.symm ⟨y, hyc⟩).val ∉ A := fun hA ↦ hmem (Or.inl hA)
        have hnotB : (epq.symm ⟨y, hyc⟩).val ∉ B := fun hB ↦ hmem (Or.inr hB)
        simp only [fFun, hnotA, hnotB, ↓reduceIte, dite_eq_left hmem, Subtype.coe_eta,
          Equiv.apply_symm_apply]
  have hg_surj : Function.Surjective gFun := fun y ↦ by
    by_cases hyp : y = p
    · subst hyp
      refine ⟨eA y, ?_⟩
      simp only [gFun, Set.mem_union, (eA y).property, true_or, ↓reduceIte]
    · have hyc : y ∈ ({p}ᶜ : Set X) := by simp [hyp]
      refine ⟨(ep.symm ⟨y, hyc⟩).val, ?_⟩
      have hmem : (ep.symm ⟨y, hyc⟩).val ∈ (A ∪ B)ᶜ := (ep.symm ⟨y, hyc⟩).property
      have hnotAB : (ep.symm ⟨y, hyc⟩).val ∉ A ∪ B := hmem
      simp only [gFun, hnotAB, ↓reduceIte, dite_eq_left hmem, Subtype.coe_eta,
        Equiv.apply_symm_apply]
  let α : surjectiveEndOp X := mkSurjectiveEndOp fFun hf_surj
  let β : surjectiveEndOp X := mkSurjectiveEndOp gFun hg_surj
  have hf_pre_p : fFun ⁻¹' {p} = A := by
    ext x
    simp only [fFun, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hxA : x ∈ A
    · simp [hxA]
    · by_cases hxB : x ∈ B
      · simp [hxA, hxB, hpq.symm]
      · have hxC : x ∈ (A ∪ B)ᶜ := fun h ↦ h.elim hxA hxB
        have hnp : (epq ⟨x, hxC⟩).val ≠ p := fun hp ↦ (epq ⟨x, hxC⟩).property (Or.inl hp)
        simp [hxA, hxB, hnp]
  have hf_pre_q : fFun ⁻¹' {q} = B := by
    ext x
    simp only [fFun, Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hxA : x ∈ A
    · have hxB : x ∉ B := Set.disjoint_left.mp hAB hxA
      simp [hxA, hxB, hpq]
    · by_cases hxB : x ∈ B
      · simp [hxA, hxB]
      · have hxC : x ∈ (A ∪ B)ᶜ := fun h ↦ h.elim hxA hxB
        have hnq : (epq ⟨x, hxC⟩).val ≠ q := fun hq ↦ (epq ⟨x, hxC⟩).property (Or.inr hq)
        simp [hxA, hxB, hnq]
  have hf_pre_other : ∀ y : X, y ≠ p → y ≠ q → ∃ x : X, fFun ⁻¹' {y} = {x} := fun y hyp hyq ↦ by
    have hyc : y ∈ ({p, q}ᶜ : Set X) := by simp [hyp, hyq]
    let x₀ := epq.symm ⟨y, hyc⟩
    refine ⟨x₀.val, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      by_cases hxA : x ∈ A
      · simp only [fFun, hxA, ↓reduceIte] at hx; exact (hyp hx.symm).elim
      · by_cases hxB : x ∈ B
        · simp only [fFun, hxA, hxB, ↓reduceIte] at hx; exact (hyq hx.symm).elim
        · have hxC : x ∈ (A ∪ B)ᶜ := fun h ↦ h.elim hxA hxB
          have hfeq : fFun x = (epq ⟨x, hxC⟩).val := by
            simp only [fFun, hxA, hxB, ↓reduceIte, dite_eq_left hxC]
          have heq' : (epq ⟨x, hxC⟩).val = (epq x₀).val := by
            rw [← hfeq, hx]
            simp [x₀]
          have : (⟨x, hxC⟩ : ↑((A ∪ B)ᶜ : Set X)) = x₀ := epq.injective (Subtype.ext heq')
          exact congrArg Subtype.val this
    · rw [Set.mem_singleton_iff.mp hx]
      have hmem : x₀.val ∈ (A ∪ B)ᶜ := x₀.property
      have hnotA : x₀.val ∉ A := fun hA ↦ hmem (Or.inl hA)
      have hnotB : x₀.val ∉ B := fun hB ↦ hmem (Or.inr hB)
      simp only [Set.mem_preimage, Set.mem_singleton_iff, fFun, hnotA, hnotB, ↓reduceIte,
        dite_eq_left hmem, Subtype.coe_eta, Equiv.apply_symm_apply, x₀]
  have hg_pre_p : gFun ⁻¹' {p} = A ∪ B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hxAB : x ∈ A ∪ B
    · have hgx : gFun x = p := by simp only [gFun, hxAB, ↓reduceIte]
      simp [hgx, hxAB]
    · have hxC : x ∈ (A ∪ B)ᶜ := hxAB
      have hgx : gFun x = (ep ⟨x, hxC⟩).val := by
        simp only [gFun, hxAB, ↓reduceIte, dite_eq_left hxC]
      have hnp : (ep ⟨x, hxC⟩).val ≠ p := fun hp ↦ (ep ⟨x, hxC⟩).property hp
      rw [hgx]
      exact ⟨fun h ↦ (hnp h).elim, fun h ↦ (hxAB h).elim⟩
  have hg_pre_other : ∀ y : X, y ≠ p → ∃ x : X, gFun ⁻¹' {y} = {x} := fun y hyp ↦ by
    have hyc : y ∈ ({p}ᶜ : Set X) := by simp [hyp]
    let x₀ := ep.symm ⟨y, hyc⟩
    refine ⟨x₀.val, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
      by_cases hxAB : x ∈ A ∪ B
      · simp only [gFun, hxAB, ↓reduceIte] at hx; exact (hyp hx.symm).elim
      · have hxC : x ∈ (A ∪ B)ᶜ := hxAB
        have hgeq : gFun x = (ep ⟨x, hxC⟩).val := by
          simp only [gFun, hxAB, ↓reduceIte, dite_eq_left hxC]
        have heq' : (ep ⟨x, hxC⟩).val = (ep x₀).val := by
          rw [← hgeq, hx]
          simp [x₀]
        have : (⟨x, hxC⟩ : ↑((A ∪ B)ᶜ : Set X)) = x₀ := ep.injective (Subtype.ext heq')
        exact congrArg Subtype.val this
    · rw [Set.mem_singleton_iff.mp hx]
      have hmem : x₀.val ∈ (A ∪ B)ᶜ := x₀.property
      have hnotAB : x₀.val ∉ A ∪ B := hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff, gFun, hnotAB, ↓reduceIte,
        dite_eq_left hmem, Subtype.coe_eta, Equiv.apply_symm_apply, x₀]
  have hα_card_p : Cardinal.mk ↑(α.val.unop ⁻¹' {p}) = Cardinal.mk X := by
    change Cardinal.mk ↑(fFun ⁻¹' {p}) = Cardinal.mk X
    rw [hf_pre_p]
    exact (Cardinal.mk_congr eA).symm
  have hα_card_q : Cardinal.mk ↑(α.val.unop ⁻¹' {q}) = Cardinal.mk X := by
    change Cardinal.mk ↑(fFun ⁻¹' {q}) = Cardinal.mk X
    rw [hf_pre_q]
    exact (Cardinal.mk_congr eB).symm
  have hα_card_other : ∀ y : X, y ≠ p → y ≠ q → Cardinal.mk ↑(α.val.unop ⁻¹' {y}) = 1 :=
    fun y hyp hyq ↦ by
      obtain ⟨x, hx⟩ := hf_pre_other y hyp hyq
      change Cardinal.mk ↑(fFun ⁻¹' {y}) = 1
      rw [hx]
      exact Cardinal.mk_singleton x
  have hβ_card_p : Cardinal.mk ↑(β.val.unop ⁻¹' {p}) = Cardinal.mk X := by
    change Cardinal.mk ↑(gFun ⁻¹' {p}) = Cardinal.mk X
    rw [hg_pre_p]
    have hsum : Cardinal.mk ↑(A ∪ B) = Cardinal.mk A + Cardinal.mk B := by
      rw [Cardinal.mk_congr (Equiv.Set.union hAB), Cardinal.mk_sum, Cardinal.lift_id,
        Cardinal.lift_id]
    rw [hsum, ← Cardinal.mk_congr eA, ← Cardinal.mk_congr eB]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_mk X)
  have hβ_card_other : ∀ y : X, y ≠ p → Cardinal.mk ↑(β.val.unop ⁻¹' {y}) = 1 := fun y hyp ↦ by
    obtain ⟨x, hx⟩ := hg_pre_other y hyp
    change Cardinal.mk ↑(gFun ⁻¹' {y}) = 1
    rw [hx]
    exact Cardinal.mk_singleton x
  let fCard : X → Cardinal := fun w ↦ Cardinal.mk ↑((α.val.unop : X → X) ⁻¹' {w})
  let gCard : X → Cardinal := fun w ↦ Cardinal.mk ↑((β.val.unop : X → X) ⁻¹' {w})
  refine ⟨α, β, surjectiveEndOp_greenJ_iff.mpr ⟨?_, ?_⟩, fun hD ↦ ?_⟩
  · refine ⟨fun y ↦ {y}, isIndexedPartition_singleton X, fun y ↦ ?_⟩
    change Cardinal.sum (fun w : ({y} : Set X) ↦ gCard w.val) ≤ fCard y
    rw [cardinal_sum_singleton]
    dsimp only [fCard, gCard]
    by_cases hyp : y = p
    · rw [hyp, hβ_card_p, hα_card_p]
    · rw [hβ_card_other y hyp]
      have := nonempty_fiber_of_surjective α.property y
      exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)
  · have hXpq_card : Cardinal.mk ↑(({p, q}ᶜ : Set X)) = Cardinal.mk ↑(({p}ᶜ : Set X)) := by
      rw [Cardinal.mk_compl_of_infinite {p, q} (lt_of_lt_of_le (by simp) (Cardinal.aleph0_le_mk X)),
        Cardinal.mk_compl_of_infinite {p} (lt_of_lt_of_le (by simp) (Cardinal.aleph0_le_mk X))]
    obtain ⟨θ⟩ := Cardinal.eq.mp hXpq_card
    let Q : X → Set X := fun y ↦ if hy : y = p then {p, q} else {(θ.symm ⟨y, hy⟩).val}
    have hQ : IsIndexedPartition Q := by
      refine ⟨fun y ↦ ?_, fun y₁ y₂ hne ↦ ?_, Set.eq_univ_of_forall fun w ↦ ?_⟩
      · by_cases hy : y = p
        · exact ⟨p, by simp [Q, hy]⟩
        · exact ⟨(θ.symm ⟨y, hy⟩).val, by simp [Q, hy]⟩
      · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        by_cases h₁ : y₁ = p <;> by_cases h₂ : y₂ = p
        · exact hne (h₁.trans h₂.symm)
        · simp only [Q, h₁, ↓reduceDIte, h₂, Set.mem_singleton_iff] at hw₁ hw₂
          have hmem := (θ.symm ⟨y₂, h₂⟩).property
          rw [← hw₂] at hmem
          exact hmem hw₁
        · simp only [Q, h₁, ↓reduceDIte, h₂, Set.mem_singleton_iff] at hw₁ hw₂
          have hmem := (θ.symm ⟨y₁, h₁⟩).property
          rw [← hw₁] at hmem
          exact hmem hw₂
        · simp only [Q, h₁, ↓reduceDIte, h₂, Set.mem_singleton_iff] at hw₁ hw₂
          have heq : (⟨y₁, h₁⟩ : ↑(({p}ᶜ : Set X))) = ⟨y₂, h₂⟩ := by
            apply θ.symm.injective
            exact Subtype.ext (hw₁.symm.trans hw₂)
          exact hne (congrArg Subtype.val heq)
      · by_cases hwp : w = p
        · exact Set.mem_iUnion.mpr ⟨p, by simp [Q, hwp]⟩
        · by_cases hwq : w = q
          · exact Set.mem_iUnion.mpr ⟨p, by simp [Q, hwq]⟩
          · have hwc : w ∈ ({p, q}ᶜ : Set X) := by simp [hwp, hwq]
            let y := (θ ⟨w, hwc⟩).val
            have hyp : y ≠ p := (θ ⟨w, hwc⟩).property
            refine Set.mem_iUnion.mpr ⟨y, ?_⟩
            simp only [Q, hyp, ↓reduceDIte, Set.mem_singleton_iff]
            have heq : θ.symm ⟨y, hyp⟩ = ⟨w, hwc⟩ := by
              change θ.symm (θ ⟨w, hwc⟩) = ⟨w, hwc⟩
              exact θ.symm_apply_apply ⟨w, hwc⟩
            exact (congrArg Subtype.val heq).symm
    refine ⟨Q, hQ, fun y ↦ ?_⟩
    by_cases hyp : y = p
    · have hQy : Q y = {p, q} := by simp [Q, hyp]
      change Cardinal.sum (fun w : Q y ↦ fCard w.val) ≤ gCard y
      rw [hQy]
      dsimp only [fCard, gCard]
      rw [hyp, hβ_card_p]
      have hsub : ∀ w : ({p, q} : Set X), Cardinal.mk ↑(α.val.unop ⁻¹' {w.val}) ≤ Cardinal.mk X :=
        fun w ↦ Cardinal.mk_subtype_le _
      have hsum_le : Cardinal.sum (fun w :
          ({p, q} : Set X) ↦ Cardinal.mk ↑(α.val.unop ⁻¹' {w.val})) ≤
          Cardinal.mk ↑(({p, q} : Set X)) * Cardinal.mk X :=
        (Cardinal.sum_le_sum _ (fun _ ↦ Cardinal.mk X) hsub).trans (by
          rw [Cardinal.sum_const'])
      refine hsum_le.trans ?_
      have hfin2 : Cardinal.mk ↑(({p, q} : Set X)) = 2 := by
        rw [Cardinal.mk_insert (fun h ↦ hpq (Set.mem_singleton_iff.mp h)), Cardinal.mk_singleton]
        norm_num
      rw [hfin2]
      exact Cardinal.mul_le_of_le (Cardinal.aleph0_le_mk X)
        (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk X)) le_rfl
    · have hQy : Q y = {(θ.symm ⟨y, hyp⟩).val} := by simp [Q, hyp]
      change Cardinal.sum (fun w : Q y ↦ fCard w.val) ≤ gCard y
      rw [hQy, cardinal_sum_singleton]
      dsimp only [fCard, gCard]
      have hmem := (θ.symm ⟨y, hyp⟩).property
      have h1 : (θ.symm ⟨y, hyp⟩).val ≠ p := fun h ↦ hmem (Or.inl h)
      have h2 : (θ.symm ⟨y, hyp⟩).val ≠ q := fun h ↦ hmem (Or.inr h)
      rw [hα_card_other _ h1 h2, hβ_card_other y hyp]
  · obtain ⟨π, hπ⟩ := surjectiveEndOp_greenD_iff.mp hD
    have hinf_X : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
    have h1 : Cardinal.mk ↑(α.val.unop ⁻¹' {p}) = Cardinal.mk ↑(β.val.unop ⁻¹' {π p}) := hπ p
    have h2 : Cardinal.mk ↑(α.val.unop ⁻¹' {q}) = Cardinal.mk ↑(β.val.unop ⁻¹' {π q}) := hπ q
    rw [hα_card_p] at h1
    rw [hα_card_q] at h2
    have hπp : π p = p := by
      by_contra hne
      rw [hβ_card_other (π p) hne] at h1
      exact absurd h1.symm (ne_of_lt (Cardinal.one_lt_aleph0.trans_le hinf_X))
    have hπq : π q = p := by
      by_contra hne
      rw [hβ_card_other (π q) hne] at h2
      exact absurd h2.symm (ne_of_lt (Cardinal.one_lt_aleph0.trans_le hinf_X))
    exact hpq (π.injective (hπp.trans hπq.symm))

/-- In `Semigroup.surjectiveEndOp X`, Green's relations $\mathcal{D}$ and $\mathcal{J}$ coincide
iff `X` is finite. -/
theorem surjectiveEndOp_greenD_iff_greenJ_iff_finite {X : Type*} :
    (∀ α β : surjectiveEndOp X, GreenD α β ↔ GreenJ α β) ↔ Finite X := by
  refine ⟨fun hDJ ↦ ?_, fun hfin α β ↦ ⟨fun hD ↦ hD.greenJ, fun _ ↦ ?_⟩⟩
  · by_contra hnotfin
    have : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨α, β, hJ, hnD⟩ := exists_greenJ_and_not_greenD_surjectiveEndOp (X := X)
    exact hnD ((hDJ α β).mpr hJ)
  · rw [surjectiveEndOp_greenD_iff]
    refine ⟨Equiv.refl X, fun y ↦ ?_⟩
    let αf : X → X := α.val.unop
    let βf : X → X := β.val.unop
    have hα : Function.Bijective αf := ⟨Finite.injective_iff_surjective.mpr α.property, α.property⟩
    have hβ : Function.Bijective βf := ⟨Finite.injective_iff_surjective.mpr β.property, β.property⟩
    let eα := Equiv.ofBijective αf hα
    let eβ := Equiv.ofBijective βf hβ
    have ha1 : αf ⁻¹' {y} = {eα.symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact eα.eq_symm_apply.symm
    have hb1 : βf ⁻¹' {y} = {eβ.symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact eβ.eq_symm_apply.symm
    change Cardinal.mk ↑(αf ⁻¹' {y}) = Cardinal.mk ↑(βf ⁻¹' {y})
    rw [ha1, hb1, Cardinal.mk_singleton, Cardinal.mk_singleton]

end KoniecznyGreen

/-! ### 4. Non-Full Fibers, Ideals, and Kernel of `Semigroup.surjectiveEndOp X` -/

section NonFullFibersAndKernel

/-- The set $N(\alpha) = \{y \in X \mid \lvert \alpha^{-1}(y) \rvert < \lvert X \rvert\}$ of points
whose fiber under $\alpha$ has cardinality strictly smaller than $\lvert X \rvert$. -/
@[expose] def nonFullFiberSet {X : Type*} (α : Function.End X) : Set X :=
  {y : X | Cardinal.mk ↑(α ⁻¹' {y}) < Cardinal.mk X}

/-- Definitional unfolding of `Semigroup.nonFullFiberSet`. -/
lemma nonFullFiberSet_def {X : Type*} (α : Function.End X) :
    nonFullFiberSet α = {y : X | Cardinal.mk ↑(α ⁻¹' {y}) < Cardinal.mk X} := rfl

/-- Membership characterization for `Semigroup.nonFullFiberSet`. -/
@[simp, grind =] theorem mem_nonFullFiberSet_iff {X : Type*} {α : Function.End X} {y : X} :
    y ∈ nonFullFiberSet α ↔ Cardinal.mk ↑(α ⁻¹' {y}) < Cardinal.mk X := Iff.rfl

/-- The cardinal invariant $n(\alpha) = \lvert N(\alpha) \rvert$. -/
@[expose] noncomputable def nonFullFiberCard {X : Type*} (α : Function.End X) : Cardinal :=
  Cardinal.mk ↑(nonFullFiberSet α)

/-- Definitional unfolding of `Semigroup.nonFullFiberCard`. -/
lemma nonFullFiberCard_def {X : Type*} (α : Function.End X) :
    nonFullFiberCard α = Cardinal.mk ↑(nonFullFiberSet α) := rfl

/-- The bound $n(\alpha) \le \lvert X \rvert$ holds for every self-map $\alpha$. -/
theorem nonFullFiberCard_le {X : Type*} (α : Function.End X) :
    nonFullFiberCard α ≤ Cardinal.mk X :=
  Cardinal.mk_subtype_le _

/-- **Sub-multiplicativity of non-full fiber count**: for `α β : surjectiveEndOp X`,
`nonFullFiberCard (α * β).1.unop ≤ min (nonFullFiberCard α.1.unop) (nonFullFiberCard β.1.unop)`. -/
theorem nonFullFiberCard_comp_le_min {X : Type*} (α β : surjectiveEndOp X) :
    nonFullFiberCard (α * β : surjectiveEndOp X).val.unop ≤
      min (nonFullFiberCard α.val.unop) (nonFullFiberCard β.val.unop) := by
  refine le_min ?_ ?_
  · have hsub : nonFullFiberSet (α * β : surjectiveEndOp X).val.unop ⊆
        β.val.unop '' nonFullFiberSet α.val.unop := fun y hy ↦ by
      obtain ⟨x, hx⟩ := β.property y
      refine ⟨x, ?_, hx⟩
      have hsub_pre : α.val.unop ⁻¹' {x} ⊆ (α * β : surjectiveEndOp X).val.unop ⁻¹' {y} :=
          fun z hz ↦ by
        change β.val.unop (α.val.unop z) = y
        rw [hz, hx]
      exact (Cardinal.mk_le_mk_of_subset hsub_pre).trans_lt hy
    exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le
  · have hsub : nonFullFiberSet (α * β : surjectiveEndOp X).val.unop ⊆
        nonFullFiberSet β.val.unop := fun y hy ↦ by
      have hcard_le : Cardinal.mk ↑(β.val.unop ⁻¹' {y}) ≤
          Cardinal.mk ↑((α * β : surjectiveEndOp X).val.unop ⁻¹' {y}) := by
        let φ : ↑((α * β : surjectiveEndOp X).val.unop ⁻¹' {y}) → ↑(β.val.unop ⁻¹' {y}) :=
          fun ⟨z, hz⟩ ↦ ⟨α.val.unop z, hz⟩
        refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨w, hw⟩ ↦ ?_
        obtain ⟨z, rfl⟩ := α.property w
        exact ⟨⟨z, hw⟩, rfl⟩
      exact hcard_le.trans_lt hy
    exact Cardinal.mk_le_mk_of_subset hsub

/-- Every infinite type $X$ admits a surjective transformation $\alpha \in \Omega(X)$ all of whose
fibers have full cardinality $\lvert X \rvert$ (so `nonFullFiberCard α.1.unop = 0`). -/
theorem exists_surjectiveEndOp_forall_mk_fiber_eq {X : Type*} [Infinite X] :
    ∃ α : surjectiveEndOp X, ∀ y : X, Cardinal.mk ↑(α.val.unop ⁻¹' {y}) = Cardinal.mk X := by
  have hcard : Cardinal.mk X = Cardinal.mk (X × X) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id]
    exact (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk X)).symm
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let f : X → X := fun x ↦ (e x).1
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨e.symm (y, y), by simp [f]⟩
  refine ⟨mkSurjectiveEndOp f hf_surj, fun y ↦ ?_⟩
  let eqv : ↑(f ⁻¹' {y}) ≃ X :=
    { toFun := fun x ↦ (e x.val).2
      invFun := fun z ↦ ⟨e.symm (y, z), by simp [f]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have hx' : (e x).1 = y := hx
        simpa only [← hx'] using e.symm_apply_apply x)
      right_inv := fun z ↦ by simp }
  exact Cardinal.mk_congr eqv

/-- Two-sided ideal generated by a subset $F \subseteq \Omega(X)$ via Konieczny's characterization
of $\le_{\mathcal{J}}$ on `surjectiveEndOp X`. -/
@[expose] def surjectiveEndOp.idealGen {X : Type*} (F : Set (surjectiveEndOp X)) :
    Set (surjectiveEndOp X) :=
  {α : surjectiveEndOp X | ∃ β ∈ F, GreenJLE α β}

/-- Definitional unfolding of `Semigroup.surjectiveEndOp.idealGen`. -/
lemma surjectiveEndOp.idealGen_def {X : Type*} (F : Set (surjectiveEndOp X)) :
    surjectiveEndOp.idealGen F = {α : surjectiveEndOp X | ∃ β ∈ F, GreenJLE α β} := rfl

/-- Membership characterization for `Semigroup.surjectiveEndOp.idealGen` via indexed partitions. -/
theorem surjectiveEndOp.mem_idealGen_iff {X : Type*} {F : Set (surjectiveEndOp X)}
    {α : surjectiveEndOp X} :
    α ∈ surjectiveEndOp.idealGen F ↔
      ∃ β ∈ F, ∃ P : X → Set X, IsIndexedPartition P ∧
        ∀ y : X, Cardinal.sum (fun w : P y ↦ Cardinal.mk ↑(β.val.unop ⁻¹' {w.val})) ≤
          Cardinal.mk ↑(α.val.unop ⁻¹' {y}) := by
  simp only [surjectiveEndOp.idealGen_def, Set.mem_ofPred_eq, surjectiveEndOp_greenJLE_iff]

/-- For every subset $F \subseteq \Omega(X)$, `surjectiveEndOp.idealGen F` is a two-sided ideal. -/
theorem surjectiveEndOp.isTwoSidedIdeal_idealGen {X : Type*} (F : Set (surjectiveEndOp X)) :
    IsTwoSidedIdeal (surjectiveEndOp.idealGen F) :=
  ⟨fun s _ ⟨β, hβ, hJ⟩ ↦ ⟨β, hβ, (greenJLE_mul_left s _).trans hJ⟩,
   fun _ s ⟨β, hβ, hJ⟩ ↦ ⟨β, hβ, (greenJLE_mul_right _ s).trans hJ⟩⟩

/-- Ideal characterization for `surjectiveEndOp X`: a nonempty subset $I \subseteq \Omega(X)$ is
a two-sided ideal iff $I = \mathrm{idealGen}(F)$ for some nonempty subset $F$. -/
theorem surjectiveEndOp.isTwoSidedIdeal_iff {X : Type*} {I : Set (surjectiveEndOp X)}
    (hI_ne : I.Nonempty) :
    IsTwoSidedIdeal I ↔
      ∃ F : Set (surjectiveEndOp X), F.Nonempty ∧ I = surjectiveEndOp.idealGen F := by
  refine ⟨fun hI ↦ ⟨I, hI_ne, Set.Subset.antisymm (fun α hα ↦ ⟨α, hα, GreenJLE.refl α⟩)
    (fun α ⟨β, hβ, hJ⟩ ↦ ?_)⟩, fun ⟨_, _, hEq⟩ ↦ hEq ▸ surjectiveEndOp.isTwoSidedIdeal_idealGen _⟩
  obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp hJ
  exact huv ▸ hI.mul_right (hI.mul_left u hβ) v

/-- **Konieczny's Kernel Theorem for $\Omega(X)$**: when $X$ is infinite, the set of all surjective
transformations whose every fiber has cardinality $\lvert X \rvert$
(`nonFullFiberCard α.1.unop = 0`) is the unique minimal ideal of `surjectiveEndOp X`. -/
theorem surjectiveEndOp.isMinimalIdeal_nonFullFiberCard_eq_zero (X : Type*) [Infinite X] :
    IsMinimalIdeal (surjectiveEndOp X)
      {α : surjectiveEndOp X | nonFullFiberCard α.val.unop = 0} := by
  let K : Set (surjectiveEndOp X) := {α : surjectiveEndOp X | nonFullFiberCard α.val.unop = 0}
  obtain ⟨α₀, hα₀⟩ := exists_surjectiveEndOp_forall_mk_fiber_eq (X := X)
  have hK_ne : K.Nonempty := ⟨α₀, by
    change nonFullFiberCard α₀.val.unop = 0
    rw [nonFullFiberCard_def, Cardinal.mk_eq_zero_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_⟩
    have hy' : Cardinal.mk ↑(α₀.val.unop ⁻¹' {y}) < Cardinal.mk X := hy
    rw [hα₀ y] at hy'
    exact lt_irrefl _ hy'⟩
  have hK_ideal : IsTwoSidedIdeal K := by
    refine ⟨fun s α hα ↦ ?_, fun α s hα ↦ ?_⟩
    · change nonFullFiberCard (s * α).val.unop = 0
      exact le_antisymm ((nonFullFiberCard_comp_le_min s α).trans ((min_le_right _ _).trans hα.le))
        zero_le
    · change nonFullFiberCard (α * s).val.unop = 0
      exact le_antisymm ((nonFullFiberCard_comp_le_min α s).trans ((min_le_left _ _).trans hα.le))
        zero_le
  refine isMinimalIdeal_iff_forall_subset.mpr ⟨hK_ne, hK_ideal, fun J hJ_ne hJ α hα ↦ ?_⟩
  obtain ⟨β, hβ⟩ := hJ_ne
  have hα_full : ∀ y : X, Cardinal.mk ↑(α.val.unop ⁻¹' {y}) = Cardinal.mk X := fun y ↦ by
    refine le_antisymm (Cardinal.mk_subtype_le _) ?_
    by_contra hlt
    push Not at hlt
    have hy_mem : y ∈ nonFullFiberSet α.val.unop := hlt
    have heq0 : Cardinal.mk ↑(nonFullFiberSet α.val.unop) = 0 := hα
    rw [Cardinal.mk_eq_zero_iff] at heq0
    exact heq0.false ⟨y, hy_mem⟩
  let fβ : X → Cardinal := fun w ↦ Cardinal.mk ↑((β.val.unop : X → X) ⁻¹' {w})
  have hle : GreenJLE α β := surjectiveEndOp_greenJLE_iff.mpr
    ⟨fun y ↦ {y}, isIndexedPartition_singleton X, fun y ↦ by
      change Cardinal.sum (fun w : ({y} : Set X) ↦ fβ w.val) ≤ Cardinal.mk ↑(α.val.unop ⁻¹' {y})
      rw [cardinal_sum_singleton]
      dsimp only [fβ]
      rw [hα_full y]
      exact Cardinal.mk_subtype_le _⟩
  obtain ⟨u, v, huv⟩ := greenJLE_monoid_iff.mp hle
  exact huv ▸ hJ.mul_right (hJ.mul_left u hβ) v

/-- When `X` is infinite, `Semigroup.kernel (surjectiveEndOp X)` equals
`{α : surjectiveEndOp X | nonFullFiberCard α.1.unop = 0}`. -/
theorem surjectiveEndOp.kernel_eq (X : Type*) [Infinite X] :
    kernel (surjectiveEndOp X) = {α : surjectiveEndOp X | nonFullFiberCard α.val.unop = 0} :=
  kernel_eq_of_isMinimalIdeal (surjectiveEndOp.isMinimalIdeal_nonFullFiberCard_eq_zero X)

end NonFullFibersAndKernel

section Witnesses

/-- Concrete `[Nontrivial]` non-regular witness in `surjectiveEndOp ℕ`: `n ↦ n / 2` is surjective
yet not von Neumann regular in `surjectiveEndOp ℕ`. -/
theorem natDivTwo_not_isVonNeumannRegularElem_surjectiveEndOp :
    ∃ α : surjectiveEndOp ℕ, ¬ IsVonNeumannRegularElem α := by
  let f : ℕ → ℕ := fun n ↦ n / 2
  have hf_surj : Function.Surjective f := fun n ↦ ⟨2 * n, by simp [f]⟩
  refine ⟨mkSurjectiveEndOp f hf_surj, fun hreg ↦ ?_⟩
  have hbij := isUnit_surjectiveEndOp_iff_bijective.mp
    (isVonNeumannRegularElem_surjectiveEndOp_iff.mp hreg)
  have h01 : f 0 = f 1 := by simp [f]
  exact Nat.zero_ne_one (hbij.1 h01)

/-- Concrete witness in `kernel (surjectiveEndOp ℕ)`: `Nat.unpair · |>.1` belongs to
`Semigroup.kernel (surjectiveEndOp ℕ)`. -/
theorem natUnpairFst_mem_kernel_surjectiveEndOp :
    mkSurjectiveEndOp (fun n : ℕ ↦ (Nat.unpair n).1)
      (fun m ↦ ⟨Nat.pair m 0, by simp only [Nat.unpair_pair]⟩) ∈
        kernel (surjectiveEndOp ℕ) := by
  rw [surjectiveEndOp.kernel_eq ℕ]
  let fFun : ℕ → ℕ := fun n ↦ (Nat.unpair n).1
  let fEnd : Function.End ℕ := fFun
  change nonFullFiberCard fEnd = 0
  rw [nonFullFiberCard_def, Cardinal.mk_eq_zero_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_⟩
  have hcard : Cardinal.mk ↑(fFun ⁻¹' {m}) = Cardinal.mk ℕ := by
    let eqv : ↑(fFun ⁻¹' {m}) ≃ ℕ :=
      { toFun := fun n ↦ (Nat.unpair n.val).2
        invFun := fun k ↦ ⟨Nat.pair m k, by
          simp only [fFun, Set.mem_preimage, Set.mem_singleton_iff, Nat.unpair_pair]⟩
        left_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (by
          dsimp only
          have hn' : (Nat.unpair n).1 = m := hn
          rw [← hn', Nat.pair_unpair])
        right_inv := fun k ↦ by simp }
    exact Cardinal.mk_congr eqv
  rw [mem_nonFullFiberSet_iff] at hm
  change Cardinal.mk ↑(fFun ⁻¹' {m}) < Cardinal.mk ℕ at hm
  rw [hcard] at hm
  exact lt_irrefl _ hm

end Witnesses

end Semigroup
