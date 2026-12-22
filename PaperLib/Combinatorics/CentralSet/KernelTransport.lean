module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich

/-!
# Kernel Transport, Stone--Čech Homomorphisms, and Tail Finite-Sum Subsemigroups

This module develops functorial transport of the minimal kernel `K(S)` in compact Hausdorff right
topological semigroups and Stone--Čech compactifications, together with the closed subsemigroup of
tail finite sums in `Ultrafilter S`:
1. The minimal kernel of a closed subsemigroup intersecting `K(S)` equals the intersection with
   `K(S)`, in both multiplicative and additive settings, yielding minimal idempotents inside such
   closed subsemigroups.
2. Minimal kernels of product semigroups (`K(S₁ × S₂) = K(S₁) ×ˢ K(S₂)`) and preservation of the
   minimal kernel under surjective semigroup homomorphisms (`φ '' K(S) = K(T)`).
3. Continuity, semigroup homomorphism property, surjectivity, injectivity, and range
   characterization of `Ultrafilter.map`, the canonical surjective product homomorphism
   `Ultrafilter (S₁ × S₂) →ₙ+ Ultrafilter S₁ × Ultrafilter S₂`, and forward/backward transport of
   additively central and piecewise syndetic sets along homomorphisms.
4. The closed nonempty additive subsemigroup `Ultrafilter.tailFinsetSumsClosure x` of ultrafilters
   concentrating on all tail finite sums `Set.tailFinsetSums x m` of a sequence `x : ℕ+ → S` in a
   commutative additive semigroup, together with existence of idempotents and minimal idempotents.
5. Concrete `[Nontrivial]` positive and negative witnesses on `ℤ` and `ℤ × ℤ`.

## Main declarations

- `Semigroup.image_minimalIdeal_mulEquiv`, `Semigroup.minimalIdeal_subsemigroup_eq_inter`,
  `Semigroup.mem_minimalIdeal_subsemigroup_iff`,
  `Semigroup.exists_minimalIdempotent_mem_of_closed_subsemigroup`,
  `AddSemigroup.minimalIdeal_subsemigroup_eq_inter`,
  `AddSemigroup.mem_minimalIdeal_subsemigroup_iff`,
  `AddSemigroup.exists_minimalIdempotent_mem_of_closed_subsemigroup`.
- `Semigroup.IsMinimalLeftIdeal.prod`, `Semigroup.minimalIdeal_prod`,
  `AddSemigroup.minimalIdeal_prod`, `Semigroup.IsMinimalLeftIdeal.image_of_surjective`,
  `Semigroup.image_minimalIdeal_of_surjective`, `AddSemigroup.image_minimalIdeal_of_surjective`.
- `Ultrafilter.continuous_map`, `Ultrafilter.map_mul_hom`, `Ultrafilter.map_add_hom`,
  `Ultrafilter.mapMulHom`, `Ultrafilter.mapAddHom`, `Ultrafilter.map_surjective_of_surjective`,
  `Ultrafilter.map_injective_of_injective`, `Ultrafilter.isClosedEmbedding_map_of_injective`,
  `Ultrafilter.range_map_eq_mem_range`, `Ultrafilter.isClosed_range_map`.
- `Ultrafilter.mulProdHom`, `Ultrafilter.addProdHom`, `Ultrafilter.continuous_mulProdHom`,
  `Ultrafilter.continuous_addProdHom`, `Ultrafilter.surjective_mulProdHom`,
  `Ultrafilter.surjective_addProdHom`, `Ultrafilter.image_minimalIdeal_mulProdHom`,
  `Ultrafilter.image_minimalIdeal_addProdHom`, `Ultrafilter.prod_mem_of_map_fst_snd`,
  `Ultrafilter.exists_mem_minimalIdeal_prod_map`,
  `Ultrafilter.exists_mem_minimalIdeal_prod_of_mem`, `Set.IsAddPiecewiseSyndeticSet.prod`.
- `Ultrafilter.image_minimalIdeal_mapAddHom_of_isAddPiecewiseSyndeticSet`,
  `Ultrafilter.map_mem_minimalIdeal_of_isAddPiecewiseSyndeticSet`,
  `Set.IsAddCentralSet.image_of_isAddPiecewiseSyndeticSet`,
  `Set.IsAddCentralSet.preimage_of_injective_inter_range`,
  `Set.isAddCentralSet_preimage_iff_inter_range`, `Set.IsAddCentralSet.inter_isIPStar`,
  `Set.IsAddCentralSet.preimage_of_injective_of_forall_idempotent`,
  `Set.IsAddCentralSet.preimage_of_injective_of_isIPStar`.
- `Set.tailFinsetSums`, `Set.apply_mem_tailFinsetSums`, `Set.tailFinsetSums_nonempty`,
  `Set.tailFinsetSums_anti`, `Ultrafilter.tailFinsetSumsClosure`,
  `Ultrafilter.isClosed_tailFinsetSumsClosure`, `Ultrafilter.tailFinsetSumsClosure_nonempty`,
  `Ultrafilter.tailFinsetSumsClosure_add_mem`, `Ultrafilter.tailFinsetSumsSubsemigroup`,
  `Ultrafilter.exists_idempotent_mem_tailFinsetSumsClosure`,
  `Ultrafilter.exists_minimalIdempotent_mem_tailFinsetSumsClosure`.
- `Ultrafilter.exists_nontrivial_kernelTransport_witnesses`.

## References

* Aninda Chakraborty, *Combined Algebraic Properties in Gaussian and Quaternion Ring*,
  arXiv:2010.10306 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Minimal Ideal of Closed Subsemigroups -/

namespace Semigroup

section ClosedSubsemigroup

private lemma isLeftIdeal_image_mulEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T)
    {L : Set S} (hL : IsLeftIdeal S L) : IsLeftIdeal T (e '' L) := by
  refine ⟨hL.nonempty.image e, ?_⟩
  rintro t _ ⟨x, hxL, rfl⟩
  exact ⟨e.symm t * x, hL.mul_mem (e.symm t) hxL, by simp⟩

private lemma isMinimalLeftIdeal_image_mulEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T)
    {L : Set S} (hL : IsMinimalLeftIdeal S L) : IsMinimalLeftIdeal T (e '' L) := by
  refine ⟨isLeftIdeal_image_mulEquiv e hL.isLeftIdeal, fun J hJL hJ ↦ ?_⟩
  have hpre_sub : e.symm '' J ⊆ L := by
    rintro _ ⟨y, hyJ, rfl⟩
    obtain ⟨x, hxL, rfl⟩ := hJL hyJ
    simpa using hxL
  have hpre_eq : e.symm '' J = L :=
    hL.eq_of_subset hpre_sub (isLeftIdeal_image_mulEquiv e.symm hJ)
  rw [← hpre_eq]
  ext y
  simp only [Set.mem_image]
  exact ⟨fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩,
    fun ⟨_, ⟨z, hzJ, hzy⟩, hxy⟩ ↦ by rw [← hxy, ← hzy, e.apply_symm_apply]; exact hzJ⟩

/-- A multiplicative equivalence transports the minimal kernel bijectively. -/
theorem image_minimalIdeal_mulEquiv {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) :
    e '' minimalIdeal S = minimalIdeal T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨L, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
    exact mem_minimalIdeal_iff.mpr ⟨e '' L, isMinimalLeftIdeal_image_mulEquiv e hL, ⟨x, hxL, rfl⟩⟩
  · intro hy
    obtain ⟨M, hM, hyM⟩ := mem_minimalIdeal_iff.mp hy
    refine ⟨e.symm y, mem_minimalIdeal_iff.mpr ⟨e.symm '' M,
      isMinimalLeftIdeal_image_mulEquiv e.symm hM, ⟨y, hyM, rfl⟩⟩, e.apply_symm_apply y⟩

/-- In a compact Hausdorff right topological semigroup `S`, if `T` is a closed subsemigroup
meeting `minimalIdeal S`, then the minimal kernel of `T` equals `T ∩ minimalIdeal S`. -/
theorem minimalIdeal_subsemigroup_eq_inter {S : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    (T : Subsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) :
    (Subtype.val : T → S) '' minimalIdeal T = (T : Set S) ∩ minimalIdeal S := by
  obtain ⟨y₀, hy₀T, hy₀K⟩ := hne
  have : Nonempty T := ⟨⟨y₀, hy₀T⟩⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.property, ?_⟩
    have hI : IsTwoSidedIdeal ((Subtype.val : T → S) ⁻¹' minimalIdeal S) :=
      ⟨fun t _ hz ↦ isTwoSidedIdeal_minimalIdeal.1 t.val _ hz,
        fun _ t hz ↦ isTwoSidedIdeal_minimalIdeal.2 _ t.val hz⟩
    exact minimalIdeal_subset_of_isTwoSidedIdeal hI ⟨⟨y₀, hy₀T⟩, hy₀K⟩ hx
  · rintro ⟨hyT, hyK⟩
    refine ⟨⟨y, hyT⟩, ?_, rfl⟩
    let x : T := ⟨y, hyT⟩
    obtain ⟨L_T, hLT_sub, hLT_min⟩ :=
      exists_isMinimalLeftIdeal_subset (isLeftIdeal_principalLeftIdeal x)
    obtain ⟨e, heLT, he_idem⟩ := exists_isIdempotentElem_mem_of_isMinimalLeftIdeal hLT_min
    have hxe_mem : x * e ∈ minimalIdeal T :=
      isTwoSidedIdeal_minimalIdeal.1 x e (hLT_min.subset_minimalIdeal heLT)
    obtain ⟨t, ht⟩ := mem_principalLeftIdeal_iff.mp (hLT_sub heLT)
    have he_prin : e.val ∈ principalLeftIdeal x.val :=
      mem_principalLeftIdeal_iff.mpr ⟨t.val, congrArg Subtype.val ht⟩
    obtain ⟨L_S, hLS_min, hxLS⟩ := mem_minimalIdeal_iff.mp hyK
    have heLS : e.val ∈ L_S := (hLS_min.principalLeftIdeal_eq_of_mem hxLS) ▸ he_prin
    have he1_idem : IsIdempotentElem e.val := by
      rw [isIdempotentElem_iff]
      exact congrArg Subtype.val he_idem.eq
    have hxe_eq : x * e = x := Subtype.ext <|
      mul_eq_self_of_mem_isMinimalLeftIdeal_of_isIdempotentElem hLS_min hxLS heLS he1_idem
    change x ∈ minimalIdeal T
    rwa [← hxe_eq]

/-- Membership in the minimal kernel of a closed subsemigroup `T` intersecting `minimalIdeal S`
is equivalent to membership of the underlying element in `minimalIdeal S`. -/
theorem mem_minimalIdeal_subsemigroup_iff {S : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    (T : Subsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) {x : T} :
    x ∈ minimalIdeal T ↔ (x : S) ∈ minimalIdeal S := by
  have hEq := minimalIdeal_subsemigroup_eq_inter T hTcl hne
  constructor
  · intro hx
    have hmem : (x : S) ∈ (T : Set S) ∩ minimalIdeal S := hEq ▸ ⟨x, hx, rfl⟩
    exact hmem.2
  · intro hx
    have hmem : (x : S) ∈ (Subtype.val : T → S) '' minimalIdeal T := hEq.symm ▸ ⟨x.property, hx⟩
    obtain ⟨y, hy, hyx⟩ := hmem
    exact (Subtype.ext hyx) ▸ hy

/-- Every closed subsemigroup `T` of a compact Hausdorff right topological semigroup `S` meeting
`minimalIdeal S` contains a minimal idempotent of `S`. -/
theorem exists_minimalIdempotent_mem_of_closed_subsemigroup {S : Type*} [Semigroup S]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S]
    (T : Subsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) :
    ∃ e ∈ T, IsMinimalIdempotentElem e := by
  have ⟨y₀, hy₀T, _⟩ := hne
  have : Nonempty T := ⟨⟨y₀, hy₀T⟩⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  obtain ⟨e, he_min⟩ := exists_isMinimalIdempotentElem (S := T)
  obtain ⟨heK, he_idem⟩ := isMinimalIdempotentElem_iff_mem_minimalIdeal.mp he_min
  refine ⟨e.val, e.property, isMinimalIdempotentElem_iff_mem_minimalIdeal.mpr ⟨?_, ?_⟩⟩
  · exact (mem_minimalIdeal_subsemigroup_iff T hTcl hne).mp heK
  · rw [isIdempotentElem_iff]
    exact congrArg Subtype.val he_idem.eq

end ClosedSubsemigroup

end Semigroup

namespace AddSemigroup

section ClosedAddSubsemigroup

private lemma t2Space_multiplicative {S : Type*} [TopologicalSpace S] [T2Space S] :
    T2Space (Multiplicative S) :=
  (Homeomorph.ofAdd (X := S)).symm.isEmbedding.t2Space

private def toSubsemigroupMultiplicative {S : Type*} [AddSemigroup S]
    (T : AddSubsemigroup S) : Subsemigroup (Multiplicative S) where
  carrier := Multiplicative.toAdd ⁻¹' (T : Set S)
  mul_mem' ha hb := T.add_mem ha hb

private def mulEquivMultiplicativeSubsemigroup {S : Type*} [AddSemigroup S]
    (T : AddSubsemigroup S) : Multiplicative T ≃* toSubsemigroupMultiplicative T where
  toFun x := ⟨Multiplicative.ofAdd x.toAdd.val, x.toAdd.property⟩
  invFun y := Multiplicative.ofAdd ⟨y.val.toAdd, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- In a compact Hausdorff right topological additive semigroup `S`, if `T` is a closed additive
subsemigroup meeting `AddSemigroup.minimalIdeal S`, then the additive minimal kernel of `T` equals
`T ∩ AddSemigroup.minimalIdeal S`. -/
theorem minimalIdeal_subsemigroup_eq_inter {S : Type*} [AddSemigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup (Multiplicative S)]
    (T : AddSubsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) :
    (Subtype.val : T → S) '' minimalIdeal T = (T : Set S) ∩ minimalIdeal S := by
  have : T2Space (Multiplicative S) := t2Space_multiplicative
  let T' : Subsemigroup (Multiplicative S) := toSubsemigroupMultiplicative T
  have hT'cl : IsClosed (T' : Set (Multiplicative S)) :=
    hTcl.preimage (Homeomorph.ofAdd (X := S)).symm.continuous
  have hT'ne : ((T' : Set (Multiplicative S)) ∩
      Semigroup.minimalIdeal (Multiplicative S)).Nonempty :=
    let ⟨y, hyT, hyK⟩ := hne
    ⟨Multiplicative.ofAdd y, hyT, preimage_minimalIdeal_multiplicative (S := S) ▸ hyK⟩
  have hEq := Semigroup.minimalIdeal_subsemigroup_eq_inter T' hT'cl hT'ne
  have hMul := Semigroup.image_minimalIdeal_mulEquiv (mulEquivMultiplicativeSubsemigroup T)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxM : Multiplicative.ofAdd x ∈ Semigroup.minimalIdeal (Multiplicative T) :=
      preimage_minimalIdeal_multiplicative (S := T) ▸ hx
    have hxT' : mulEquivMultiplicativeSubsemigroup T (Multiplicative.ofAdd x) ∈
        Semigroup.minimalIdeal T' := hMul ▸ ⟨Multiplicative.ofAdd x, hxM, rfl⟩
    have hyM : Multiplicative.ofAdd (x : S) ∈
        (T' : Set (Multiplicative S)) ∩ Semigroup.minimalIdeal (Multiplicative S) :=
      hEq ▸ ⟨mulEquivMultiplicativeSubsemigroup T (Multiplicative.ofAdd x), hxT', rfl⟩
    have hyM2 : Multiplicative.ofAdd (x : S) ∈ Multiplicative.toAdd ⁻¹' minimalIdeal S := by
      rw [preimage_minimalIdeal_multiplicative]
      exact hyM.2
    exact ⟨x.property, hyM2⟩
  · rintro ⟨hyT, hyK⟩
    have hyM : Multiplicative.ofAdd y ∈
        (Subtype.val : T' → Multiplicative S) '' Semigroup.minimalIdeal T' :=
      hEq.symm ▸ ⟨hyT, preimage_minimalIdeal_multiplicative (S := S) ▸ hyK⟩
    obtain ⟨z, hzK, hzy⟩ := hyM
    have hzM : (mulEquivMultiplicativeSubsemigroup T).symm z ∈
        Semigroup.minimalIdeal (Multiplicative T) := by
      have hz_img : z ∈ mulEquivMultiplicativeSubsemigroup T ''
          Semigroup.minimalIdeal (Multiplicative T) := hMul.symm ▸ hzK
      obtain ⟨w, hw, hwz⟩ := hz_img
      rw [← hwz, MulEquiv.symm_apply_apply]
      exact hw
    have hxK : (mulEquivMultiplicativeSubsemigroup T).symm z ∈
        Multiplicative.toAdd ⁻¹' minimalIdeal T := by
      rwa [preimage_minimalIdeal_multiplicative]
    refine ⟨((mulEquivMultiplicativeSubsemigroup T).symm z).toAdd, hxK, ?_⟩
    exact congrArg Multiplicative.toAdd hzy

/-- Membership in the additive minimal kernel of a closed additive subsemigroup `T` intersecting
`AddSemigroup.minimalIdeal S` is equivalent to membership in `AddSemigroup.minimalIdeal S`. -/
theorem mem_minimalIdeal_subsemigroup_iff {S : Type*} [AddSemigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup (Multiplicative S)]
    (T : AddSubsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) {x : T} :
    x ∈ minimalIdeal T ↔ (x : S) ∈ minimalIdeal S := by
  have hEq := minimalIdeal_subsemigroup_eq_inter T hTcl hne
  constructor
  · intro hx
    exact (hEq ▸ ⟨x, hx, rfl⟩ : (x : S) ∈ (T : Set S) ∩ minimalIdeal S).2
  · intro hx
    have hmem : (x : S) ∈ (Subtype.val : T → S) '' minimalIdeal T := hEq.symm ▸ ⟨x.property, hx⟩
    obtain ⟨y, hy, hyx⟩ := hmem
    exact (Subtype.ext hyx) ▸ hy

/-- Every closed additive subsemigroup `T` of a compact Hausdorff right topological additive
semigroup `S` meeting `AddSemigroup.minimalIdeal S` contains a minimal additive idempotent of
`S`. -/
theorem exists_minimalIdempotent_mem_of_closed_subsemigroup {S : Type*} [AddSemigroup S]
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup (Multiplicative S)]
    (T : AddSubsemigroup S) (hTcl : IsClosed (T : Set S))
    (hne : ((T : Set S) ∩ minimalIdeal S).Nonempty) :
    ∃ e ∈ T, IsMinimalIdempotentElem e := by
  have : T2Space (Multiplicative S) := t2Space_multiplicative
  let T' : Subsemigroup (Multiplicative S) := toSubsemigroupMultiplicative T
  have hT'cl : IsClosed (T' : Set (Multiplicative S)) :=
    hTcl.preimage (Homeomorph.ofAdd (X := S)).symm.continuous
  have hT'ne : ((T' : Set (Multiplicative S)) ∩
      Semigroup.minimalIdeal (Multiplicative S)).Nonempty :=
    let ⟨y, hyT, hyK⟩ := hne
    ⟨Multiplicative.ofAdd y, hyT, preimage_minimalIdeal_multiplicative (S := S) ▸ hyK⟩
  obtain ⟨e, heT', he_min⟩ :=
    Semigroup.exists_minimalIdempotent_mem_of_closed_subsemigroup T' hT'cl hT'ne
  exact ⟨e.toAdd, heT', isMinimalIdempotentElem_multiplicative_iff.mp (by simpa using he_min)⟩

end ClosedAddSubsemigroup

end AddSemigroup

/-! ### 2. Product Minimal Ideal and Surjective Homomorphism Transport -/

namespace Semigroup

section ProductAndSurjective

/-- The Cartesian product of minimal left ideals is a minimal left ideal of the product
semigroup. -/
theorem IsMinimalLeftIdeal.prod {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂]
    {L₁ : Set S₁} {L₂ : Set S₂}
    (hL₁ : IsMinimalLeftIdeal S₁ L₁) (hL₂ : IsMinimalLeftIdeal S₂ L₂) :
    IsMinimalLeftIdeal (S₁ × S₂) (L₁ ×ˢ L₂) := by
  refine ⟨⟨hL₁.nonempty.prod hL₂.nonempty,
      fun s _ hp ↦ ⟨hL₁.mul_mem s.1 hp.1, hL₂.mul_mem s.2 hp.2⟩⟩,
    fun J hJL hJ ↦ Set.Subset.antisymm hJL ?_⟩
  obtain ⟨⟨x₁, x₂⟩, hxJ⟩ := hJ.nonempty
  obtain ⟨hx₁, hx₂⟩ := hJL hxJ
  rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
  obtain ⟨s₁, hs₁⟩ := mem_principalLeftIdeal_iff.mp
    ((hL₁.principalLeftIdeal_eq_of_mem hx₁).symm ▸ hy₁)
  obtain ⟨s₂, hs₂⟩ := mem_principalLeftIdeal_iff.mp
    ((hL₂.principalLeftIdeal_eq_of_mem hx₂).symm ▸ hy₂)
  have hmul : (s₁, s₂) * (x₁, x₂) = (y₁, y₂) := Prod.ext hs₁ hs₂
  exact hmul ▸ hJ.mul_mem (s₁, s₂) hxJ

/-- The minimal kernel of a product semigroup equals the Cartesian product of the minimal
kernels of its factors. -/
theorem minimalIdeal_prod {S₁ S₂ : Type*} [Semigroup S₁] [Semigroup S₂] :
    minimalIdeal (S₁ × S₂) = minimalIdeal S₁ ×ˢ minimalIdeal S₂ := by
  ext ⟨x₁, x₂⟩
  constructor
  · intro hx
    obtain ⟨L, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
    refine ⟨mem_minimalIdeal_iff.mpr ⟨Prod.fst '' L, ?_, ⟨(x₁, x₂), hxL, rfl⟩⟩,
      mem_minimalIdeal_iff.mpr ⟨Prod.snd '' L, ?_, ⟨(x₁, x₂), hxL, rfl⟩⟩⟩
    · refine ⟨⟨⟨x₁, (x₁, x₂), hxL, rfl⟩,
          fun s₁ _ ⟨⟨y₁, y₂⟩, hyL, hy₁⟩ ↦
            ⟨(s₁, y₂) * (y₁, y₂), hL.mul_mem (s₁, y₂) hyL, by simpa using congrArg (s₁ * ·) hy₁⟩⟩,
        fun J hJL hJ ↦ Set.Subset.antisymm hJL ?_⟩
      let K : Set (S₁ × S₂) := {z ∈ L | z.1 ∈ J}
      have hKne : K.Nonempty := by
        obtain ⟨z₁, hz₁J⟩ := hJ.nonempty
        obtain ⟨⟨w₁, w₂⟩, hwL, hw₁⟩ := hJL hz₁J
        exact ⟨(w₁, w₂), hwL, hw₁.symm ▸ hz₁J⟩
      have hKL : K = L := hL.eq_of_subset (fun _ hz ↦ hz.1)
        ⟨hKne, fun s _ ⟨hzL, hzJ⟩ ↦ ⟨hL.mul_mem s hzL, hJ.mul_mem s.1 hzJ⟩⟩
      rintro _ ⟨z, hzL, rfl⟩
      exact (hKL ▸ hzL).2
    · refine ⟨⟨⟨x₂, (x₁, x₂), hxL, rfl⟩,
          fun s₂ _ ⟨⟨y₁, y₂⟩, hyL, hy₂⟩ ↦
            ⟨(y₁, s₂) * (y₁, y₂), hL.mul_mem (y₁, s₂) hyL, by simpa using congrArg (s₂ * ·) hy₂⟩⟩,
        fun J hJL hJ ↦ Set.Subset.antisymm hJL ?_⟩
      let K : Set (S₁ × S₂) := {z ∈ L | z.2 ∈ J}
      have hKne : K.Nonempty := by
        obtain ⟨z₂, hz₂J⟩ := hJ.nonempty
        obtain ⟨⟨w₁, w₂⟩, hwL, hw₂⟩ := hJL hz₂J
        exact ⟨(w₁, w₂), hwL, hw₂.symm ▸ hz₂J⟩
      have hKL : K = L := hL.eq_of_subset (fun _ hz ↦ hz.1)
        ⟨hKne, fun s _ ⟨hzL, hzJ⟩ ↦ ⟨hL.mul_mem s hzL, hJ.mul_mem s.2 hzJ⟩⟩
      rintro _ ⟨z, hzL, rfl⟩
      exact (hKL ▸ hzL).2
  · rintro ⟨hx₁, hx₂⟩
    obtain ⟨L₁, hL₁, hx₁L₁⟩ := mem_minimalIdeal_iff.mp hx₁
    obtain ⟨L₂, hL₂, hx₂L₂⟩ := mem_minimalIdeal_iff.mp hx₂
    exact (hL₁.prod hL₂).subset_minimalIdeal ⟨hx₁L₁, hx₂L₂⟩

/-- The image of a minimal left ideal under a surjective semigroup homomorphism is a minimal left
ideal of the codomain. -/
theorem IsMinimalLeftIdeal.image_of_surjective {S T : Type*} [Semigroup S] [Semigroup T]
    (φ : S →ₙ* T) (hsurj : Function.Surjective φ) {L : Set S} (hL : IsMinimalLeftIdeal S L) :
    IsMinimalLeftIdeal T (φ '' L) := by
  refine ⟨⟨hL.nonempty.image φ, ?_⟩, fun J hJL hJ ↦ Set.Subset.antisymm hJL ?_⟩
  · rintro t _ ⟨x, hxL, rfl⟩
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨s * x, hL.mul_mem s hxL, map_mul φ s x⟩
  · let K : Set S := φ ⁻¹' J ∩ L
    have hKne : K.Nonempty := by
      obtain ⟨z, hzJ⟩ := hJ.nonempty
      obtain ⟨x, hxL, rfl⟩ := hJL hzJ
      exact ⟨x, hzJ, hxL⟩
    have hKL : K = L := hL.eq_of_subset Set.inter_subset_right
      ⟨hKne, fun s x ⟨hxJ, hxL⟩ ↦
        ⟨by change φ (s * x) ∈ J; rw [map_mul]; exact hJ.mul_mem (φ s) hxJ, hL.mul_mem s hxL⟩⟩
    rintro _ ⟨x, hxL, rfl⟩
    exact (hKL ▸ hxL).1

/-- A surjective semigroup homomorphism from a compact Hausdorff right topological semigroup maps
the minimal kernel onto the minimal kernel of the codomain. -/
theorem image_minimalIdeal_of_surjective {S T : Type*} [Semigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup S] [Semigroup T]
    (φ : S →ₙ* T) (hsurj : Function.Surjective φ) :
    φ '' minimalIdeal S = minimalIdeal T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨L, hL, hxL⟩ := mem_minimalIdeal_iff.mp hx
    exact (hL.image_of_surjective φ hsurj).subset_minimalIdeal ⟨x, hxL, rfl⟩
  · intro hy
    obtain ⟨M, hM, hyM⟩ := mem_minimalIdeal_iff.mp hy
    have hI : IsLeftIdeal S (φ ⁻¹' M) := by
      obtain ⟨x₀, hx₀⟩ := hsurj y
      refine ⟨⟨x₀, by change φ x₀ ∈ M; rw [hx₀]; exact hyM⟩, fun s x hx ↦ ?_⟩
      change φ (s * x) ∈ M
      rw [map_mul]
      exact hM.mul_mem (φ s) hx
    obtain ⟨L, hLsub, hLmin⟩ := exists_isMinimalLeftIdeal_subset hI
    have himg_eq : φ '' L = M :=
      hM.eq_of_subset (Set.image_subset_iff.mpr hLsub)
        (hLmin.image_of_surjective φ hsurj).isLeftIdeal
    obtain ⟨x, hxL, rfl⟩ := himg_eq.symm ▸ hyM
    exact ⟨x, hLmin.subset_minimalIdeal hxL, rfl⟩

end ProductAndSurjective

end Semigroup

namespace AddSemigroup

section ProductAndSurjectiveAdditive

private def mulEquivMultiplicativeProd (S₁ S₂ : Type*) [Add S₁] [Add S₂] :
    Multiplicative (S₁ × S₂) ≃* Multiplicative S₁ × Multiplicative S₂ where
  toFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  invFun y := Multiplicative.ofAdd (y.1.toAdd, y.2.toAdd)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The additive minimal kernel of a product of additive semigroups equals the Cartesian product
of the additive minimal kernels of its factors. -/
theorem minimalIdeal_prod {S₁ S₂ : Type*} [AddSemigroup S₁] [AddSemigroup S₂] :
    minimalIdeal (S₁ × S₂) = minimalIdeal S₁ ×ˢ minimalIdeal S₂ := by
  have hMul := Semigroup.image_minimalIdeal_mulEquiv (mulEquivMultiplicativeProd S₁ S₂)
  ext ⟨x₁, x₂⟩
  have hiff : Multiplicative.ofAdd (x₁, x₂) ∈ Semigroup.minimalIdeal (Multiplicative (S₁ × S₂)) ↔
      (Multiplicative.ofAdd x₁, Multiplicative.ofAdd x₂) ∈
        Semigroup.minimalIdeal (Multiplicative S₁ × Multiplicative S₂) := by
    rw [← hMul]
    exact (mulEquivMultiplicativeProd S₁ S₂).injective.mem_set_image.symm
  change Multiplicative.ofAdd (x₁, x₂) ∈ Multiplicative.toAdd ⁻¹' minimalIdeal (S₁ × S₂) ↔
    Multiplicative.ofAdd x₁ ∈ Multiplicative.toAdd ⁻¹' minimalIdeal S₁ ∧
      Multiplicative.ofAdd x₂ ∈ Multiplicative.toAdd ⁻¹' minimalIdeal S₂
  rw [preimage_minimalIdeal_multiplicative, preimage_minimalIdeal_multiplicative,
    preimage_minimalIdeal_multiplicative, hiff, Semigroup.minimalIdeal_prod, Set.mem_prod]

/-- A surjective additive semigroup homomorphism from a compact Hausdorff right topological additive
semigroup maps the additive minimal kernel onto the additive minimal kernel of the codomain. -/
theorem image_minimalIdeal_of_surjective {S T : Type*} [AddSemigroup S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [IsRightTopologicalSemigroup (Multiplicative S)]
    [AddSemigroup T] (φ : S →ₙ+ T) (hsurj : Function.Surjective φ) :
    φ '' minimalIdeal S = minimalIdeal T := by
  have : T2Space (Multiplicative S) := t2Space_multiplicative
  let φ' : Multiplicative S →ₙ* Multiplicative T :=
    ⟨fun x ↦ Multiplicative.ofAdd (φ x.toAdd), fun x y ↦ by
      change Multiplicative.ofAdd (φ (x.toAdd + y.toAdd)) =
        Multiplicative.ofAdd (φ x.toAdd) * Multiplicative.ofAdd (φ y.toAdd)
      rw [map_add, ofAdd_add]⟩
  have hsurj' : Function.Surjective φ' := fun y ↦
    let ⟨x, hx⟩ := hsurj y.toAdd
    ⟨Multiplicative.ofAdd x, by change Multiplicative.ofAdd (φ x) = y; rw [hx, ofAdd_toAdd]⟩
  have hEq := Semigroup.image_minimalIdeal_of_surjective φ' hsurj'
  ext y
  have hy : Multiplicative.ofAdd y ∈ φ' '' Semigroup.minimalIdeal (Multiplicative S) ↔
      Multiplicative.ofAdd y ∈ Semigroup.minimalIdeal (Multiplicative T) := by rw [hEq]
  rw [← preimage_minimalIdeal_multiplicative, ← preimage_minimalIdeal_multiplicative] at hy
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hy.mp ⟨Multiplicative.ofAdd x, hx, rfl⟩
  · intro hyK
    obtain ⟨x, hx, hxy⟩ := hy.mpr hyK
    exact ⟨x.toAdd, hx, congrArg Multiplicative.toAdd hxy⟩

end ProductAndSurjectiveAdditive

end AddSemigroup

/-! ### 3. Stone--Čech Homomorphism Extensions, Product Projections, and Central Set Transport -/

namespace Ultrafilter

section MapAndExtensions

open scoped PaperLib.UltrafilterSemigroup

/-- For any map `f : α → β`, the pushforward `Ultrafilter.map f : Ultrafilter α → Ultrafilter β`
is continuous. -/
theorem continuous_map {α β : Type*} (f : α → β) : Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)

/-- Pushforward along a semigroup homomorphism preserves Stone--Čech multiplication. -/
@[to_additive
  /-- Pushforward along an additive semigroup homomorphism preserves Stone--Čech addition. -/]
theorem map_mul_hom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (p q : Ultrafilter S) :
    (p * q).map f = p.map f * q.map f := by
  refine Ultrafilter.ext fun A ↦ ?_
  change (∀ᶠ x in ↑(p * q), f x ∈ A) ↔ (∀ᶠ y in ↑(p.map f * q.map f), y ∈ A)
  simp only [Ultrafilter.eventually_mul, Ultrafilter.coe_map, Filter.eventually_map, map_mul]

/-- The Stone--Čech semigroup homomorphism `Ultrafilter S →ₙ* Ultrafilter T` induced by
`f : S →ₙ* T`. -/
@[to_additive
  /-- The Stone--Čech additive semigroup homomorphism `Ultrafilter S →ₙ+ Ultrafilter T` induced by
  `f : S →ₙ+ T`. -/]
def mapMulHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) : Ultrafilter S →ₙ* Ultrafilter T where
  toFun := Ultrafilter.map f
  map_mul' := map_mul_hom f

/-- Definitional formula for `Ultrafilter.mapMulHom`. -/
@[to_additive /-- Definitional formula for `Ultrafilter.mapAddHom`. -/]
theorem mapMulHom_def {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) :
    (mapMulHom f : Ultrafilter S → Ultrafilter T) = Ultrafilter.map f := rfl

@[to_additive (attr := simp, grind =)]
theorem mapMulHom_apply {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (p : Ultrafilter S) :
    mapMulHom f p = p.map f := rfl

/-- If `f : α → β` is surjective, then `Ultrafilter.map f` is surjective. -/
theorem map_surjective_of_surjective {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    Function.Surjective (Ultrafilter.map f) := by
  intro q
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine ⟨q.map g, ?_⟩
  rw [Ultrafilter.map_map]
  have hfg : f ∘ g = id := funext hg
  rw [hfg, Ultrafilter.map_id]

/-- If `f : α → β` is injective, then `Ultrafilter.map f` is injective. -/
theorem map_injective_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Ultrafilter.map f) := by
  intro p₁ p₂ hp
  ext A
  have h1 : A ∈ p₁ ↔ f '' A ∈ p₁.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  have h2 : A ∈ p₂ ↔ f '' A ∈ p₂.map f := by
    rw [Ultrafilter.mem_map, Set.preimage_image_eq A hf]
  rw [h1, h2, hp]

/-- If `f : α → β` is injective, then `Ultrafilter.map f` is a closed topological embedding. -/
theorem isClosedEmbedding_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) : Topology.IsClosedEmbedding (Ultrafilter.map f) :=
  (continuous_map f).isClosedEmbedding (map_injective_of_injective hf)

/-- The range of `Ultrafilter.map f : Ultrafilter α → Ultrafilter β` consists precisely of those
ultrafilters on `β` containing `Set.range f`. -/
theorem range_map_eq_mem_range {α β : Type*} (f : α → β) :
    Set.range (Ultrafilter.map f) = {q : Ultrafilter β | Set.range f ∈ q} := by
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset Filter.univ_mem fun a _ ↦ ⟨a, rfl⟩)
  · intro hrange
    have hne : (Filter.comap f (q : Filter β)).NeBot := Filter.comap_neBot_iff.mpr fun t ht ↦ by
      obtain ⟨y, hy, ⟨a, rfl⟩⟩ := q.nonempty_of_mem (Filter.inter_mem ht hrange)
      exact ⟨a, hy⟩
    let p : Ultrafilter α := Ultrafilter.of (Filter.comap f (q : Filter β))
    refine ⟨p, Ultrafilter.eq_of_le ?_⟩
    exact (Filter.map_mono (Ultrafilter.of_le _)).trans Filter.map_comap_le

private lemma isClosed_ultrafilter_basic {α : Type*} (A : Set α) :
    IsClosed {p : Ultrafilter α | A ∈ p} := by
  rw [← isOpen_compl_iff]
  have hcompl : ({p : Ultrafilter α | A ∈ p})ᶜ = {p : Ultrafilter α | Aᶜ ∈ p} := by
    ext p
    simp [Ultrafilter.compl_mem_iff_notMem]
  rw [hcompl]
  exact ultrafilter_isOpen_basic Aᶜ

/-- For any map `f : α → β`, the range of `Ultrafilter.map f` is closed in `Ultrafilter β`. -/
theorem isClosed_range_map {α β : Type*} (f : α → β) :
    IsClosed (Set.range (Ultrafilter.map f)) := by
  rw [range_map_eq_mem_range]
  exact isClosed_ultrafilter_basic (Set.range f)

end MapAndExtensions

section ProductHom

open scoped PaperLib.UltrafilterSemigroup

/-- The canonical semigroup homomorphism `Ultrafilter (S₁ × S₂) →ₙ* Ultrafilter S₁ × Ultrafilter S₂`
given by `p ↦ (p.map Prod.fst, p.map Prod.snd)`. -/
@[to_additive addProdHom
  /-- The canonical additive semigroup homomorphism
  `Ultrafilter (S₁ × S₂) →ₙ+ Ultrafilter S₁ × Ultrafilter S₂` given by
  `p ↦ (p.map Prod.fst, p.map Prod.snd)`. -/]
def mulProdHom (S₁ S₂ : Type*) [Mul S₁] [Mul S₂] :
    Ultrafilter (S₁ × S₂) →ₙ* Ultrafilter S₁ × Ultrafilter S₂ where
  toFun p := (p.map Prod.fst, p.map Prod.snd)
  map_mul' p q := Prod.ext
    (map_mul_hom ⟨Prod.fst, fun _ _ ↦ rfl⟩ p q)
    (map_mul_hom ⟨Prod.snd, fun _ _ ↦ rfl⟩ p q)

/-- Definitional formula for `Ultrafilter.mulProdHom`. -/
@[to_additive addProdHom_def /-- Definitional formula for `Ultrafilter.addProdHom`. -/]
theorem mulProdHom_def (S₁ S₂ : Type*) [Mul S₁] [Mul S₂] :
    (mulProdHom S₁ S₂ : Ultrafilter (S₁ × S₂) → Ultrafilter S₁ × Ultrafilter S₂) =
      fun p ↦ (p.map Prod.fst, p.map Prod.snd) := rfl

@[to_additive (attr := simp, grind =) addProdHom_apply]
theorem mulProdHom_apply {S₁ S₂ : Type*} [Mul S₁] [Mul S₂] (p : Ultrafilter (S₁ × S₂)) :
    mulProdHom S₁ S₂ p = (p.map Prod.fst, p.map Prod.snd) := rfl

/-- The canonical product homomorphism `Ultrafilter.mulProdHom S₁ S₂` is continuous. -/
@[to_additive continuous_addProdHom
  /-- The canonical product homomorphism `Ultrafilter.addProdHom S₁ S₂` is continuous. -/]
theorem continuous_mulProdHom (S₁ S₂ : Type*) [Mul S₁] [Mul S₂] :
    Continuous (mulProdHom S₁ S₂) :=
  (continuous_map (Prod.fst : S₁ × S₂ → S₁)).prodMk (continuous_map (Prod.snd : S₁ × S₂ → S₂))

/-- The canonical product homomorphism `Ultrafilter.mulProdHom S₁ S₂` is surjective. -/
@[to_additive surjective_addProdHom
  /-- The canonical product homomorphism `Ultrafilter.addProdHom S₁ S₂` is surjective. -/]
theorem surjective_mulProdHom (S₁ S₂ : Type*) [Mul S₁] [Mul S₂] :
    Function.Surjective (mulProdHom S₁ S₂) := by
  rintro ⟨p₁, p₂⟩
  have hne : ((p₁ : Filter S₁) ×ˢ (p₂ : Filter S₂)).NeBot :=
    Filter.prod_neBot.mpr ⟨p₁.neBot, p₂.neBot⟩
  let q : Ultrafilter (S₁ × S₂) := Ultrafilter.of ((p₁ : Filter S₁) ×ˢ (p₂ : Filter S₂))
  refine ⟨q, Prod.ext (Ultrafilter.eq_of_le ?_) (Ultrafilter.eq_of_le ?_)⟩
  · exact (Filter.map_mono (Ultrafilter.of_le _)).trans (by simp [Filter.map_fst_prod])
  · exact (Filter.map_mono (Ultrafilter.of_le _)).trans (by simp [Filter.map_snd_prod])

/-- `Ultrafilter.mulProdHom S₁ S₂` maps `Semigroup.minimalIdeal (Ultrafilter (S₁ × S₂))` onto
`Semigroup.minimalIdeal (Ultrafilter S₁) ×ˢ Semigroup.minimalIdeal (Ultrafilter S₂)`. -/
theorem image_minimalIdeal_mulProdHom (S₁ S₂ : Type*) [Semigroup S₁] [Semigroup S₂] :
    mulProdHom S₁ S₂ '' Semigroup.minimalIdeal (Ultrafilter (S₁ × S₂)) =
      Semigroup.minimalIdeal (Ultrafilter S₁) ×ˢ Semigroup.minimalIdeal (Ultrafilter S₂) := by
  rw [Semigroup.image_minimalIdeal_of_surjective (mulProdHom S₁ S₂) (surjective_mulProdHom S₁ S₂),
    Semigroup.minimalIdeal_prod]

/-- `Ultrafilter.addProdHom S₁ S₂` maps `AddSemigroup.minimalIdeal (Ultrafilter (S₁ × S₂))` onto
`AddSemigroup.minimalIdeal (Ultrafilter S₁) ×ˢ AddSemigroup.minimalIdeal (Ultrafilter S₂)`. -/
theorem image_minimalIdeal_addProdHom (S₁ S₂ : Type*) [AddSemigroup S₁] [AddSemigroup S₂] :
    addProdHom S₁ S₂ '' AddSemigroup.minimalIdeal (Ultrafilter (S₁ × S₂)) =
      AddSemigroup.minimalIdeal (Ultrafilter S₁) ×ˢ AddSemigroup.minimalIdeal (Ultrafilter S₂) := by
  rw [AddSemigroup.image_minimalIdeal_of_surjective (addProdHom S₁ S₂)
      (surjective_addProdHom S₁ S₂),
    AddSemigroup.minimalIdeal_prod]

/-- If `A₁ ∈ q.map Prod.fst` and `A₂ ∈ q.map Prod.snd`, then `A₁ ×ˢ A₂ ∈ q`. -/
theorem prod_mem_of_map_fst_snd {α β : Type*} {q : Ultrafilter (α × β)}
    {A₁ : Set α} {A₂ : Set β} (h₁ : A₁ ∈ q.map Prod.fst) (h₂ : A₂ ∈ q.map Prod.snd) :
    A₁ ×ˢ A₂ ∈ q :=
  Filter.inter_mem (Ultrafilter.mem_map.mp h₁) (Ultrafilter.mem_map.mp h₂)

/-- For any `p₁ ∈ K(β S₁)` and `p₂ ∈ K(β S₂)`, there exists `q ∈ K(β (S₁ × S₂))` projecting to
`p₁` and `p₂`. -/
theorem exists_mem_minimalIdeal_prod_map {S₁ S₂ : Type*} [AddSemigroup S₁] [AddSemigroup S₂]
    {p₁ : Ultrafilter S₁} {p₂ : Ultrafilter S₂}
    (hp₁ : p₁ ∈ AddSemigroup.minimalIdeal (Ultrafilter S₁))
    (hp₂ : p₂ ∈ AddSemigroup.minimalIdeal (Ultrafilter S₂)) :
    ∃ q ∈ AddSemigroup.minimalIdeal (Ultrafilter (S₁ × S₂)),
      q.map Prod.fst = p₁ ∧ q.map Prod.snd = p₂ := by
  have hmem : (p₁, p₂) ∈ addProdHom S₁ S₂ '' AddSemigroup.minimalIdeal (Ultrafilter (S₁ × S₂)) :=
    (image_minimalIdeal_addProdHom S₁ S₂).symm ▸ ⟨hp₁, hp₂⟩
  obtain ⟨q, hqK, hqeq⟩ := hmem
  exact ⟨q, hqK, congrArg Prod.fst hqeq, congrArg Prod.snd hqeq⟩

/-- For any `p₁ ∈ K(β S₁)`, `p₂ ∈ K(β S₂)`, `A₁ ∈ p₁`, and `A₂ ∈ p₂`, there exists
`q ∈ K(β (S₁ × S₂))` projecting to `p₁` and `p₂` with `A₁ ×ˢ A₂ ∈ q`. -/
theorem exists_mem_minimalIdeal_prod_of_mem {S₁ S₂ : Type*} [AddSemigroup S₁] [AddSemigroup S₂]
    {p₁ : Ultrafilter S₁} {p₂ : Ultrafilter S₂} {A₁ : Set S₁} {A₂ : Set S₂}
    (hp₁ : p₁ ∈ AddSemigroup.minimalIdeal (Ultrafilter S₁))
    (hp₂ : p₂ ∈ AddSemigroup.minimalIdeal (Ultrafilter S₂))
    (hA₁ : A₁ ∈ p₁) (hA₂ : A₂ ∈ p₂) :
    ∃ q ∈ AddSemigroup.minimalIdeal (Ultrafilter (S₁ × S₂)),
      q.map Prod.fst = p₁ ∧ q.map Prod.snd = p₂ ∧ A₁ ×ˢ A₂ ∈ q := by
  obtain ⟨q, hqK, hfst, hsnd⟩ := exists_mem_minimalIdeal_prod_map hp₁ hp₂
  exact ⟨q, hqK, hfst, hsnd, prod_mem_of_map_fst_snd (hfst.symm ▸ hA₁) (hsnd.symm ▸ hA₂)⟩

end ProductHom

section HomMinimalIdealTransport

open scoped PaperLib.UltrafilterSemigroup

/-- If `φ : S →ₙ+ T` is an additive semigroup homomorphism whose range is additively piecewise
syndetic in `T`, then `Ultrafilter.map φ` maps `AddSemigroup.minimalIdeal (Ultrafilter S)` onto
`Set.range (Ultrafilter.map φ) ∩ AddSemigroup.minimalIdeal (Ultrafilter T)`. -/
theorem image_minimalIdeal_mapAddHom_of_isAddPiecewiseSyndeticSet {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] (φ : S →ₙ+ T)
    (hps : Set.IsAddPiecewiseSyndeticSet (Set.range φ)) :
    Ultrafilter.map φ '' AddSemigroup.minimalIdeal (Ultrafilter S) =
      Set.range (Ultrafilter.map φ) ∩ AddSemigroup.minimalIdeal (Ultrafilter T) := by
  obtain ⟨G, hGne, _⟩ := Set.isAddPiecewiseSyndeticSet_iff.mp hps
  obtain ⟨t₀, _⟩ := hGne
  have : Nonempty T := ⟨t₀⟩
  obtain ⟨q₀, hq₀K, hq₀rng⟩ :=
    PaperLib.Set.isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hps
  let R : AddSubsemigroup (Ultrafilter T) :=
    { carrier := Set.range (Ultrafilter.map φ)
      add_mem' := by
        rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
        exact ⟨p₁ + p₂, map_add_hom φ p₁ p₂⟩ }
  have hRcl : IsClosed (R : Set (Ultrafilter T)) := isClosed_range_map φ
  have hRne : ((R : Set (Ultrafilter T)) ∩ AddSemigroup.minimalIdeal (Ultrafilter T)).Nonempty :=
    ⟨q₀, by change q₀ ∈ Set.range (Ultrafilter.map φ); rw [range_map_eq_mem_range]; exact hq₀rng,
      hq₀K⟩
  let ψ : Ultrafilter S →ₙ+ R :=
    ⟨fun p ↦ ⟨p.map φ, ⟨p, rfl⟩⟩, fun p₁ p₂ ↦ Subtype.ext (map_add_hom φ p₁ p₂)⟩
  have hψsurj : Function.Surjective ψ := fun ⟨_, ⟨p, hp⟩⟩ ↦ ⟨p, Subtype.ext hp⟩
  have hImg := AddSemigroup.image_minimalIdeal_of_surjective ψ hψsurj
  have hSub := AddSemigroup.minimalIdeal_subsemigroup_eq_inter R hRcl hRne
  calc
    Ultrafilter.map φ '' AddSemigroup.minimalIdeal (Ultrafilter S) =
        (Subtype.val : R → Ultrafilter T) '' (ψ '' AddSemigroup.minimalIdeal (Ultrafilter S)) := by
          rw [← Set.image_comp]; rfl
    _ = (Subtype.val : R → Ultrafilter T) '' AddSemigroup.minimalIdeal R := by rw [hImg]
    _ = Set.range (Ultrafilter.map φ) ∩ AddSemigroup.minimalIdeal (Ultrafilter T) := hSub

/-- If `φ : S →ₙ+ T` is an additive semigroup homomorphism with additively piecewise syndetic
range, then `p.map φ ∈ AddSemigroup.minimalIdeal (Ultrafilter T)` for every
`p ∈ AddSemigroup.minimalIdeal (Ultrafilter S)`. -/
theorem map_mem_minimalIdeal_of_isAddPiecewiseSyndeticSet {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] (φ : S →ₙ+ T)
    (hps : Set.IsAddPiecewiseSyndeticSet (Set.range φ)) {p : Ultrafilter S}
    (hp : p ∈ AddSemigroup.minimalIdeal (Ultrafilter S)) :
    p.map φ ∈ AddSemigroup.minimalIdeal (Ultrafilter T) := by
  have hmem : p.map φ ∈ Set.range (Ultrafilter.map φ) ∩ AddSemigroup.minimalIdeal (Ultrafilter T) :=
    (image_minimalIdeal_mapAddHom_of_isAddPiecewiseSyndeticSet φ hps) ▸ ⟨p, hp, rfl⟩
  exact hmem.2

end HomMinimalIdealTransport

end Ultrafilter

namespace Set

section CentralAndPiecewiseSyndeticTransport

open scoped PaperLib.UltrafilterSemigroup
open PaperLib.Set (IsAddCentralSet isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent
  isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal)

/-- The Cartesian product of two additively piecewise syndetic sets is additively piecewise
syndetic in the product semigroup. -/
theorem IsAddPiecewiseSyndeticSet.prod {S₁ S₂ : Type*} [AddSemigroup S₁] [AddSemigroup S₂]
    {A₁ : Set S₁} {A₂ : Set S₂}
    (hA₁ : IsAddPiecewiseSyndeticSet A₁) (hA₂ : IsAddPiecewiseSyndeticSet A₂) :
    IsAddPiecewiseSyndeticSet (A₁ ×ˢ A₂) := by
  obtain ⟨G₁, ⟨s₁, _⟩, _⟩ := isAddPiecewiseSyndeticSet_iff.mp hA₁
  obtain ⟨G₂, ⟨s₂, _⟩, _⟩ := isAddPiecewiseSyndeticSet_iff.mp hA₂
  have : Nonempty S₁ := ⟨s₁⟩
  have : Nonempty S₂ := ⟨s₂⟩
  obtain ⟨p₁, hp₁K, hp₁A₁⟩ := isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hA₁
  obtain ⟨p₂, hp₂K, hp₂A₂⟩ := isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mp hA₂
  obtain ⟨q, hqK, _, _, hqA⟩ :=
    Ultrafilter.exists_mem_minimalIdeal_prod_of_mem hp₁K hp₂K hp₁A₁ hp₂A₂
  exact isAddPiecewiseSyndeticSet_iff_exists_mem_minimalIdeal.mpr ⟨q, hqK, hqA⟩

/-- If `φ : S →ₙ+ T` is an additive semigroup homomorphism with additively piecewise syndetic
range and `A : Set S` is additively central, then `φ '' A` is additively central in `T`. -/
theorem IsAddCentralSet.image_of_isAddPiecewiseSyndeticSet {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] (φ : S →ₙ+ T)
    (hps : IsAddPiecewiseSyndeticSet (Set.range φ)) {A : Set S} (hA : IsAddCentralSet A) :
    IsAddCentralSet (φ '' A) := by
  obtain ⟨p, hpK, hpp, hAp⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  refine isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr ⟨p.map φ, ?_, ?_, ?_⟩
  · exact Ultrafilter.map_mem_minimalIdeal_of_isAddPiecewiseSyndeticSet φ hps hpK
  · rw [← Ultrafilter.map_add_hom φ p p, hpp]
  · exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hAp (Set.subset_preimage_image φ A))

/-- If `φ : S →ₙ+ T` is an injective additive semigroup homomorphism and `B ∩ Set.range φ` is
additively central in `T`, then `φ ⁻¹' B` is additively central in `S`. -/
theorem IsAddCentralSet.preimage_of_injective_inter_range {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] {φ : S →ₙ+ T} (hinj : Function.Injective φ) {B : Set T}
    (hB : IsAddCentralSet (B ∩ Set.range φ)) : IsAddCentralSet (φ ⁻¹' B) := by
  have hps : IsAddPiecewiseSyndeticSet (Set.range φ) :=
    hB.isAddPiecewiseSyndeticSet.mono Set.inter_subset_right
  obtain ⟨q, hqK, hqq, hBq⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hB
  have hqB : B ∈ q := Filter.mem_of_superset hBq Set.inter_subset_left
  have hqrng : Set.range φ ∈ q := Filter.mem_of_superset hBq Set.inter_subset_right
  have hmem : q ∈ Ultrafilter.map φ '' AddSemigroup.minimalIdeal (Ultrafilter S) :=
    (Ultrafilter.image_minimalIdeal_mapAddHom_of_isAddPiecewiseSyndeticSet φ hps).symm ▸
      ⟨(Ultrafilter.range_map_eq_mem_range φ).symm ▸ hqrng, hqK⟩
  obtain ⟨p, hpK, hpq⟩ := hmem
  have hpp : p + p = p := Ultrafilter.map_injective_of_injective hinj <| by
    rw [Ultrafilter.map_add_hom φ p p, hpq, hqq]
  exact isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr
    ⟨p, hpK, hpp, Ultrafilter.mem_map.mp (hpq.symm ▸ hqB)⟩

/-- For an injective additive semigroup homomorphism `φ : S →ₙ+ T` with additively piecewise
syndetic range, `φ ⁻¹' B` is additively central in `S` if and only if `B ∩ Set.range φ` is
additively central in `T`. -/
theorem isAddCentralSet_preimage_iff_inter_range {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] {φ : S →ₙ+ T} (hinj : Function.Injective φ)
    (hps : IsAddPiecewiseSyndeticSet (Set.range φ)) {B : Set T} :
    IsAddCentralSet (φ ⁻¹' B) ↔ IsAddCentralSet (B ∩ Set.range φ) := by
  refine ⟨fun h ↦ ?_, IsAddCentralSet.preimage_of_injective_inter_range hinj⟩
  rw [← Set.image_preimage_eq_inter_range]
  exact Set.IsAddCentralSet.image_of_isAddPiecewiseSyndeticSet φ hps h

/-- The intersection of an additively central set with an `IP*` set is additively central. -/
theorem IsAddCentralSet.inter_isIPStar {S : Type*} [AddSemigroup S] {A R : Set S}
    (hA : IsAddCentralSet A) (hR : R.IsIPStar) : IsAddCentralSet (A ∩ R) := by
  obtain ⟨p, hpK, hpp, hAp⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hA
  have hRp : R ∈ p := by
    by_contra hnot
    have hRc : Rᶜ ∈ p := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
    have hRc_cent : IsAddCentralSet Rᶜ :=
      isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr ⟨p, hpK, hpp, hRc⟩
    have hRc_ip : Rᶜ.IsIPSet := isIPSet_iff.mpr hRc_cent.exists_FS
    obtain ⟨x, hxR, hxRc⟩ := isIPStar_iff.mp hR hRc_ip
    exact hxRc hxR
  exact isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr
    ⟨p, hpK, hpp, Filter.inter_mem hAp hRp⟩

/-- If `φ : S →ₙ+ T` is injective, `B : Set T` is additively central, and `Set.range φ` belongs
to every minimal additive idempotent ultrafilter of `T`, then `φ ⁻¹' B` is additively central in
`S`. -/
theorem IsAddCentralSet.preimage_of_injective_of_forall_idempotent {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] {φ : S →ₙ+ T} (hinj : Function.Injective φ) {B : Set T}
    (hB : IsAddCentralSet B)
    (hrng : ∀ q ∈ AddSemigroup.minimalIdeal (Ultrafilter T), q + q = q → Set.range φ ∈ q) :
    IsAddCentralSet (φ ⁻¹' B) := by
  obtain ⟨q, hqK, hqq, hBq⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hB
  exact IsAddCentralSet.preimage_of_injective_inter_range hinj <|
    isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr
      ⟨q, hqK, hqq, Filter.inter_mem hBq (hrng q hqK hqq)⟩

/-- If `φ : S →ₙ+ T` is an injective additive semigroup homomorphism whose range is `IP*` in `T`,
then preimages of additively central sets in `T` are additively central in `S`. -/
theorem IsAddCentralSet.preimage_of_injective_of_isIPStar {S T : Type*}
    [AddSemigroup S] [AddSemigroup T] {φ : S →ₙ+ T} (hinj : Function.Injective φ)
    (hR : (Set.range φ).IsIPStar) {B : Set T} (hB : IsAddCentralSet B) :
    IsAddCentralSet (φ ⁻¹' B) :=
  IsAddCentralSet.preimage_of_injective_inter_range hinj (Set.IsAddCentralSet.inter_isIPStar hB hR)

end CentralAndPiecewiseSyndeticTransport

end Set

/-! ### 4. Tail Finite Sums Closed Subsemigroup -/

namespace Set

section TailFinsetSums

/-- The set of all finite nonempty sums of terms of `x : ℕ+ → S` with indices at least `m`. -/
def tailFinsetSums {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) : Set S :=
  {s : S | ∃ H : Finset ℕ+, ∃ hH : H.Nonempty, (∀ t ∈ H, m ≤ t) ∧ H.nonemptyAddSum hH x = s}

/-- Definitional unfolding of `Set.tailFinsetSums`. -/
theorem tailFinsetSums_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    tailFinsetSums x m =
      {s : S | ∃ H : Finset ℕ+, ∃ hH : H.Nonempty,
        (∀ t ∈ H, m ≤ t) ∧ H.nonemptyAddSum hH x = s} := rfl

@[simp, grind =]
theorem mem_tailFinsetSums_iff {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S} {m : ℕ+} {s : S} :
    s ∈ tailFinsetSums x m ↔
      ∃ H : Finset ℕ+, ∃ hH : H.Nonempty, (∀ t ∈ H, m ≤ t) ∧ H.nonemptyAddSum hH x = s := Iff.rfl

/-- Every term `x t` with `m ≤ t` belongs to `Set.tailFinsetSums x m`. -/
theorem apply_mem_tailFinsetSums {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) {m t : ℕ+}
    (hmt : m ≤ t) : x t ∈ tailFinsetSums x m :=
  ⟨{t}, Finset.singleton_nonempty t, fun _ hu ↦ (Finset.mem_singleton.mp hu) ▸ hmt,
    Finset.nonemptyAddSum_singleton t _ x⟩

/-- For every sequence `x : ℕ+ → S` and threshold `m : ℕ+`, `Set.tailFinsetSums x m` is
nonempty. -/
theorem tailFinsetSums_nonempty {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) (m : ℕ+) :
    (tailFinsetSums x m).Nonempty :=
  ⟨x m, apply_mem_tailFinsetSums x le_rfl⟩

/-- `m ↦ Set.tailFinsetSums x m` is antitone in the threshold `m`. -/
theorem tailFinsetSums_anti {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    Antitone (tailFinsetSums x) := fun _ _ hle _ ⟨H, hH, hHm, hsum⟩ ↦
  ⟨H, hH, fun t ht ↦ le_trans hle (hHm t ht), hsum⟩

end TailFinsetSums

end Set

namespace Ultrafilter

section TailFinsetSumsClosure

open scoped PaperLib.UltrafilterSemigroup

/-- The intersection `⋂ m : ℕ+, {p : Ultrafilter S | Set.tailFinsetSums x m ∈ p}` of closures of
tail finite-sum sets associated with a sequence `x : ℕ+ → S`. -/
def tailFinsetSumsClosure {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) : Set (Ultrafilter S) :=
  ⋂ m : ℕ+, {p : Ultrafilter S | Set.tailFinsetSums x m ∈ p}

/-- Definitional unfolding of `Ultrafilter.tailFinsetSumsClosure`. -/
theorem tailFinsetSumsClosure_def {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    tailFinsetSumsClosure x = ⋂ m : ℕ+, {p : Ultrafilter S | Set.tailFinsetSums x m ∈ p} := rfl

@[simp, grind =]
theorem mem_tailFinsetSumsClosure_iff {S : Type*} [AddCommSemigroup S] {x : ℕ+ → S}
    {p : Ultrafilter S} :
    p ∈ tailFinsetSumsClosure x ↔ ∀ m : ℕ+, Set.tailFinsetSums x m ∈ p := by
  simp [tailFinsetSumsClosure_def]

/-- `Ultrafilter.tailFinsetSumsClosure x` is closed in `Ultrafilter S`. -/
theorem isClosed_tailFinsetSumsClosure {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    IsClosed (tailFinsetSumsClosure x) :=
  isClosed_iInter fun m ↦ isClosed_ultrafilter_basic (Set.tailFinsetSums x m)

/-- `Ultrafilter.tailFinsetSumsClosure x` is nonempty for every sequence `x : ℕ+ → S`. -/
theorem tailFinsetSumsClosure_nonempty {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    (tailFinsetSumsClosure x).Nonempty := by
  let ℱ : Filter S := ⨅ m : ℕ+, Filter.principal (Set.tailFinsetSums x m)
  have hdir : Directed (· ≥ ·) (fun m : ℕ+ ↦ Filter.principal (Set.tailFinsetSums x m)) :=
    fun m₁ m₂ ↦ ⟨max m₁ m₂,
      Filter.principal_mono.mpr (Set.tailFinsetSums_anti x (le_max_left m₁ m₂)),
      Filter.principal_mono.mpr (Set.tailFinsetSums_anti x (le_max_right m₁ m₂))⟩
  have hne : ℱ.NeBot :=
    Filter.iInf_neBot_of_directed' hdir fun m ↦
      Filter.principal_neBot_iff.mpr (Set.tailFinsetSums_nonempty x m)
  refine ⟨Ultrafilter.of ℱ, mem_tailFinsetSumsClosure_iff.mpr fun m ↦ ?_⟩
  exact (Ultrafilter.of_le ℱ)
    ((iInf_le (fun n : ℕ+ ↦ Filter.principal (Set.tailFinsetSums x n)) m)
      (Filter.mem_principal_self _))

/-- `Ultrafilter.tailFinsetSumsClosure x` is closed under Stone--Čech addition. -/
theorem tailFinsetSumsClosure_add_mem {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S)
    {p q : Ultrafilter S} (hp : p ∈ tailFinsetSumsClosure x) (hq : q ∈ tailFinsetSumsClosure x) :
    p + q ∈ tailFinsetSumsClosure x := by
  rw [mem_tailFinsetSumsClosure_iff] at hp hq ⊢
  intro m
  rw [mem_add_iff_leftAddPreimageSet]
  refine Filter.mem_of_superset (hp m) fun s hs ↦ ?_
  obtain ⟨H, hH, hHm, rfl⟩ := Set.mem_tailFinsetSums_iff.mp hs
  let k : ℕ+ := H.max' hH + 1
  refine Filter.mem_of_superset (hq k) fun r hr ↦ ?_
  obtain ⟨K, hK, hKk, rfl⟩ := Set.mem_tailFinsetSums_iff.mp hr
  have hdisj : Disjoint H K := by
    rw [Finset.disjoint_left]
    intro t htH htK
    have h1 : (t : ℕ) ≤ (H.max' hH : ℕ) := Finset.le_max' H t htH
    have h2 : (k : ℕ) ≤ (t : ℕ) := hKk t htK
    have hk : (k : ℕ) = (H.max' hH : ℕ) + 1 := rfl
    omega
  have hHK : (H ∪ K).Nonempty := hH.mono Finset.subset_union_left
  refine Set.mem_tailFinsetSums_iff.mpr ⟨H ∪ K, hHK, fun t ht ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp ht with htH | htK
    · exact hHm t htH
    · have ⟨t₀, ht₀H⟩ := hH
      have h1 : m ≤ t₀ := hHm t₀ ht₀H
      have h2 : t₀ ≤ H.max' hH := Finset.le_max' H t₀ ht₀H
      have h3 : (H.max' hH : ℕ) ≤ (k : ℕ) := by
        change (H.max' hH : ℕ) ≤ (H.max' hH : ℕ) + 1; omega
      exact le_trans (le_trans h1 h2) (le_trans h3 (hKk t htK))
  · exact Finset.nonemptyAddSum_union hdisj hH hK hHK x

/-- The closed additive subsemigroup `Ultrafilter.tailFinsetSumsClosure x` of `Ultrafilter S`. -/
def tailFinsetSumsSubsemigroup {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    AddSubsemigroup (Ultrafilter S) where
  carrier := tailFinsetSumsClosure x
  add_mem' := tailFinsetSumsClosure_add_mem x

@[simp, grind =]
theorem coe_tailFinsetSumsSubsemigroup {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S) :
    (tailFinsetSumsSubsemigroup x : Set (Ultrafilter S)) = tailFinsetSumsClosure x := rfl

@[simp, grind =]
theorem mem_tailFinsetSumsSubsemigroup_iff {S : Type*} [AddCommSemigroup S] (x : ℕ+ → S)
    {p : Ultrafilter S} :
    p ∈ tailFinsetSumsSubsemigroup x ↔ p ∈ tailFinsetSumsClosure x := Iff.rfl

/-- Every sequence `x : ℕ+ → S` in a commutative additive semigroup admits an additive idempotent
ultrafilter in `Ultrafilter.tailFinsetSumsClosure x`. -/
theorem exists_idempotent_mem_tailFinsetSumsClosure {S : Type*} [AddCommSemigroup S]
    (x : ℕ+ → S) :
    ∃ p ∈ tailFinsetSumsClosure x, p + p = p := by
  let T' : Subsemigroup (Multiplicative (Ultrafilter S)) :=
    { carrier := Multiplicative.toAdd ⁻¹' tailFinsetSumsClosure x
      mul_mem' := tailFinsetSumsClosure_add_mem x }
  have hcl : IsClosed (T' : Set (Multiplicative (Ultrafilter S))) :=
    (isClosed_tailFinsetSumsClosure x).preimage
      (Homeomorph.ofAdd (X := Ultrafilter S)).symm.continuous
  obtain ⟨p₀, hp₀⟩ := tailFinsetSumsClosure_nonempty x
  have : Nonempty T' := ⟨⟨Multiplicative.ofAdd p₀, hp₀⟩⟩
  have : CompactSpace T' := isCompact_iff_compactSpace.mp hcl.isCompact
  have : T2Space (Multiplicative (Ultrafilter S)) :=
    (Homeomorph.ofAdd (X := Ultrafilter S)).symm.isEmbedding.t2Space
  obtain ⟨e, he⟩ := Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := T')
  refine ⟨e.val.toAdd, e.property, ?_⟩
  have hEq : e.val * e.val = e.val := congrArg Subtype.val he.eq
  exact congrArg Multiplicative.toAdd hEq

/-- If `Ultrafilter.tailFinsetSumsClosure x` meets `AddSemigroup.minimalIdeal (Ultrafilter S)`,
then it contains a minimal additive idempotent ultrafilter of `Ultrafilter S`. -/
theorem exists_minimalIdempotent_mem_tailFinsetSumsClosure {S : Type*} [AddCommSemigroup S]
    (x : ℕ+ → S)
    (hne : (tailFinsetSumsClosure x ∩ AddSemigroup.minimalIdeal (Ultrafilter S)).Nonempty) :
    ∃ p ∈ tailFinsetSumsClosure x, AddSemigroup.IsMinimalIdempotentElem p :=
  AddSemigroup.exists_minimalIdempotent_mem_of_closed_subsemigroup
    (tailFinsetSumsSubsemigroup x) (isClosed_tailFinsetSumsClosure x) hne

end TailFinsetSumsClosure

end Ultrafilter

/-! ### 5. `[Nontrivial]` Positive and Negative Witnesses -/

namespace Ultrafilter

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

private lemma minimalIdeal_int_mul : Semigroup.minimalIdeal ℤ = ({(0 : ℤ)} : Set ℤ) := by
  have hzero_min : Semigroup.IsMinimalLeftIdeal ℤ ({(0 : ℤ)} : Set ℤ) :=
    ⟨⟨Set.singleton_nonempty 0, fun _ _ hp ↦ by rw [Set.mem_singleton_iff.mp hp, mul_zero]; rfl⟩,
      fun J hJsub hJ ↦ Set.Subset.antisymm hJsub <| by
        obtain ⟨y, hy⟩ := hJ.nonempty
        rw [Set.mem_singleton_iff.mp (hJsub hy)] at hy
        exact Set.singleton_subset_iff.mpr hy⟩
  have hzero_two : Semigroup.IsTwoSidedIdeal ({(0 : ℤ)} : Set ℤ) :=
    ⟨fun _ _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, mul_zero]; rfl,
      fun _ _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, zero_mul]; rfl⟩
  exact Set.Subset.antisymm
    (Semigroup.minimalIdeal_subset_of_isTwoSidedIdeal hzero_two (Set.singleton_nonempty 0))
    hzero_min.subset_minimalIdeal

private lemma tailFinsetSums_pnatToInt_eq_Ici (m : ℕ+) :
    Set.tailFinsetSums (fun n : ℕ+ ↦ (n : ℤ)) m = Set.Ici (m : ℤ) := by
  ext z
  simp only [Set.mem_tailFinsetSums_iff, Set.mem_Ici]
  constructor
  · rintro ⟨H, hH, hHm, rfl⟩
    rw [Finset.nonemptyAddSum_eq_sum]
    obtain ⟨t₀, ht₀⟩ := hH
    have hsingle : (t₀ : ℤ) ≤ ∑ t ∈ H, (t : ℤ) :=
      Finset.single_le_sum (f := fun t : ℕ+ ↦ (t : ℤ)) (fun t _ ↦ Int.natCast_nonneg (t : ℕ)) ht₀
    have hmt₀ : (m : ℤ) ≤ (t₀ : ℤ) := Int.ofNat_le.mpr (hHm t₀ ht₀)
    exact le_trans hmt₀ hsingle
  · intro hm
    have hmpos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr m.pos
    have hzpos : 0 < z.toNat := by omega
    let k : ℕ+ := ⟨z.toNat, hzpos⟩
    have hmk : m ≤ k := by
      change (m : ℕ) ≤ z.toNat
      omega
    have hkz : (k : ℤ) = z := by
      change (z.toNat : ℤ) = z
      omega
    exact ⟨{k}, Finset.singleton_nonempty k, fun _ ht ↦ (Finset.mem_singleton.mp ht) ▸ hmk,
      by rw [Finset.nonemptyAddSum_singleton]; exact hkz⟩

/-- `[Nontrivial]` positive and negative witnesses on `ℤ` and `ℤ × ℤ` exercising
`Semigroup.minimalIdeal_prod`, `AddSemigroup.image_minimalIdeal_of_surjective`,
`Ultrafilter.image_minimalIdeal_addProdHom`,
`Set.IsAddCentralSet.image_of_isAddPiecewiseSyndeticSet`,
`Set.IsAddCentralSet.preimage_of_injective_of_isIPStar`, and
`Ultrafilter.exists_minimalIdempotent_mem_tailFinsetSumsClosure`. -/
theorem exists_nontrivial_kernelTransport_witnesses :
    (Nontrivial (ℤ × ℤ) ∧
      Semigroup.minimalIdeal (ℤ × ℤ) = ({(0 : ℤ)} : Set ℤ) ×ˢ ({(0 : ℤ)} : Set ℤ) ∧
      ((1 : ℤ), (0 : ℤ)) ∉ Semigroup.minimalIdeal (ℤ × ℤ)) ∧
    (addProdHom ℤ ℤ '' AddSemigroup.minimalIdeal (Ultrafilter (ℤ × ℤ)) =
        AddSemigroup.minimalIdeal (Ultrafilter ℤ) ×ˢ AddSemigroup.minimalIdeal (Ultrafilter ℤ) ∧
      Ultrafilter.map (Prod.fst : ℤ × ℤ → ℤ) '' AddSemigroup.minimalIdeal (Ultrafilter (ℤ × ℤ)) =
        AddSemigroup.minimalIdeal (Ultrafilter ℤ)) ∧
    (PaperLib.Set.IsAddCentralSet {z : ℤ | ∃ k : ℤ, 2 * k = z} ∧
      (1 : ℤ) ∉ {z : ℤ | ∃ k : ℤ, 2 * k = z} ∧
      ∀ B : Set ℤ, PaperLib.Set.IsAddCentralSet B →
        PaperLib.Set.IsAddCentralSet {k : ℤ | 2 * k ∈ B}) ∧
    ((∃ p ∈ tailFinsetSumsClosure (fun n : ℕ+ ↦ (n : ℤ)),
        AddSemigroup.IsMinimalIdempotentElem p) ∧
      (pure (0 : ℤ) : Ultrafilter ℤ) ∉ tailFinsetSumsClosure (fun n : ℕ+ ↦ (n : ℤ))) := by
  refine ⟨⟨inferInstance, ?_, ?_⟩, ⟨image_minimalIdeal_addProdHom ℤ ℤ, ?_⟩, ?_, ?_⟩
  · rw [Semigroup.minimalIdeal_prod, minimalIdeal_int_mul]
  · rw [Semigroup.minimalIdeal_prod, minimalIdeal_int_mul]
    simp
  · let fstHom : Ultrafilter (ℤ × ℤ) →ₙ+ Ultrafilter ℤ := mapAddHom ⟨Prod.fst, fun _ _ ↦ rfl⟩
    exact AddSemigroup.image_minimalIdeal_of_surjective fstHom
      (map_surjective_of_surjective Prod.fst_surjective)
  · let dbl : ℤ →ₙ+ ℤ := ⟨fun k ↦ 2 * k, fun a b ↦ by ring⟩
    have hdbl_inj : Function.Injective dbl := fun a b hab ↦ by
      change 2 * a = 2 * b at hab; omega
    have h2 := Set.IsIPStar.smul_int (A := Set.univ) Set.isIPStar_univ (m := (2 : ℤ)) (by norm_num)
    have hR_ipstar : (Set.range dbl).IsIPStar := h2.mono fun z hz ↦ by
      obtain ⟨y, _, rfl⟩ := Set.mem_smul_set.mp hz
      exact ⟨y, rfl⟩
    have hR_cent : PaperLib.Set.IsAddCentralSet (Set.range dbl) := by
      simpa using Set.IsAddCentralSet.inter_isIPStar PaperLib.Set.isAddCentralSet_univ hR_ipstar
    have himg : dbl '' (Set.univ : Set ℤ) = {z : ℤ | ∃ k : ℤ, 2 * k = z} := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
      rfl
    refine ⟨himg ▸ Set.IsAddCentralSet.image_of_isAddPiecewiseSyndeticSet dbl
        hR_cent.isAddPiecewiseSyndeticSet PaperLib.Set.isAddCentralSet_univ,
      fun ⟨k, hk⟩ ↦ by omega,
      fun B hB ↦ Set.IsAddCentralSet.preimage_of_injective_of_isIPStar hdbl_inj hR_ipstar hB⟩
  · let x : ℕ+ → ℤ := fun n ↦ (n : ℤ)
    have hleft : AddSemigroup.IsLeftIdeal (Ultrafilter ℤ) (tailFinsetSumsClosure x) := by
      refine ⟨tailFinsetSumsClosure_nonempty x, fun q p hp ↦ ?_⟩
      rw [mem_tailFinsetSumsClosure_iff] at hp ⊢
      intro m
      rw [mem_add_iff_leftAddPreimageSet]
      refine Filter.mem_of_superset Filter.univ_mem fun s _ ↦ ?_
      let k : ℕ+ := ⟨(max 1 ((m : ℤ) - s)).toNat, by omega⟩
      refine Filter.mem_of_superset (hp k) fun t ht ↦ ?_
      rw [Set.mem_leftAddPreimageSet_iff, tailFinsetSums_pnatToInt_eq_Ici]
      rw [tailFinsetSums_pnatToInt_eq_Ici] at ht
      change (m : ℤ) ≤ s + t
      have hk : (max 1 ((m : ℤ) - s)) ≤ (k : ℤ) := by
        change max 1 ((m : ℤ) - s) ≤ ((max 1 ((m : ℤ) - s)).toNat : ℤ)
        omega
      have htk : (k : ℤ) ≤ t := ht
      have hms : (m : ℤ) - s ≤ max 1 ((m : ℤ) - s) := le_max_right _ _
      omega
    obtain ⟨L, hLsub, hLmin⟩ := AddSemigroup.exists_isMinimalLeftIdeal_subset hleft
    obtain ⟨p₀, hp₀L⟩ := hLmin.nonempty
    refine ⟨exists_minimalIdempotent_mem_tailFinsetSumsClosure x
        ⟨p₀, hLsub hp₀L, hLmin.subset_minimalIdeal hp₀L⟩,
      fun h0 ↦ ?_⟩
    have h0mem : (0 : ℤ) ∈ Set.tailFinsetSums x 1 :=
      Ultrafilter.mem_pure.mp ((mem_tailFinsetSumsClosure_iff.mp h0) 1)
    rw [tailFinsetSums_pnatToInt_eq_Ici] at h0mem
    have h10 : (1 : ℤ) ≤ 0 := h0mem
    omega

end Witnesses

end Ultrafilter
