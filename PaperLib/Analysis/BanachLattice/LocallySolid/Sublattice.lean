module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.OrderConvergence

/-!
# Vector Sublattices, Regular Sublattices, and Order Density

Foundational Riesz-space infrastructure for vector sublattices
(`PaperLib.VectorLattice.IsVectorSublattice`), generated vector sublattices
(`PaperLib.VectorLattice.sublatticeSpan`), vector lattice homomorphisms
(`PaperLib.VectorLattice.IsLatticeHom`), regular sublattices
(`PaperLib.VectorLattice.IsRegularVectorSublattice`), regular and countably sup-preserving maps
(`PaperLib.VectorLattice.IsRegularHom`, `PaperLib.VectorLattice.PreservesCountableSup`), and
order-dense sublattices (`PaperLib.VectorLattice.IsOrderDense`), proved under standard Lean axioms.

## Main declarations

- `PaperLib.VectorLattice.IsVectorSublattice`, `PaperLib.VectorLattice.isVectorSublattice_iff`,
  `PaperLib.VectorLattice.isVectorSublattice_iff_abs_mem`,
  `PaperLib.VectorLattice.IsVectorSublattice.sup_of_isOrderIdeal`,
  `PaperLib.VectorLattice.sublatticeSpan`, `PaperLib.VectorLattice.sublatticeSpan_induction`,
  `PaperLib.VectorLattice.exists_finset_mem_sublatticeSpan`
- `PaperLib.VectorLattice.IsLatticeHom`, `PaperLib.VectorLattice.isLatticeHom_iff`,
  `PaperLib.VectorLattice.isLatticeHom_iff_map_abs`,
  `PaperLib.VectorLattice.isLatticeHom_iff_map_posPart`,
  `PaperLib.VectorLattice.IsLatticeHom.range_isVectorSublattice`,
  `PaperLib.VectorLattice.IsLatticeHom.le_iff_of_injective`
- `PaperLib.VectorLattice.IsRegularVectorSublattice`,
  `PaperLib.VectorLattice.isRegularVectorSublattice_iff_isGLB_zero`,
  `PaperLib.VectorLattice.IsRegularHom`, `PaperLib.VectorLattice.PreservesCountableSup`,
  `PaperLib.VectorLattice.isRegularHom_iff_isRegularVectorSublattice_range`,
  `PaperLib.VectorLattice.IsOrderDense`,
  `PaperLib.VectorLattice.IsOrderDense.isRegularVectorSublattice`,
  `PaperLib.VectorLattice.isOrderDense_iff_isLUB_setOf_le`
- `PaperLib.VectorLattice.diagSubmoduleRealProd`,
  `PaperLib.VectorLattice.isRegularVectorSublattice_diagSubmoduleRealProd`,
  `PaperLib.VectorLattice.not_isOrderDense_diagSubmoduleRealProd`

## References

* David Muñoz-Lahoz, Mitchell A. Taylor, Pedro Tradacete, *Aliprantis's questions on locally
  solid topologies*, arXiv:2609.29498 (2026) (source licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2609.29498):
  https://github.com/davidmunozlahoz/Aliprantis/blob/526881fef804/Aliprantis/Q1.lean.
-/

public section

open Set
open VectorLattice

namespace PaperLib.VectorLattice

/-! ### Vector Sublattices and Generated Sublattices -/

section VectorSublattice

variable {E : Type*}

/-- A real linear subspace `L : Submodule ℝ E` of a lattice-ordered real vector space is a
*vector sublattice* if it is closed under binary joins `x ⊔ y`. -/
class IsVectorSublattice [AddCommGroup E] [Lattice E] [Module ℝ E]
    (L : Submodule ℝ E) : Prop where
  /-- Closure under binary supremum `⊔`. -/
  sup_mem' : ∀ ⦃x y : E⦄, x ∈ L → y ∈ L → x ⊔ y ∈ L

theorem isVectorSublattice_def [AddCommGroup E] [Lattice E] [Module ℝ E]
    (L : Submodule ℝ E) :
    IsVectorSublattice L = ∀ ⦃x y : E⦄, x ∈ L → y ∈ L → x ⊔ y ∈ L :=
  propext ⟨fun h ↦ h.sup_mem', fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isVectorSublattice_iff [AddCommGroup E] [Lattice E] [Module ℝ E]
    {L : Submodule ℝ E} :
    IsVectorSublattice L ↔ ∀ ⦃x y : E⦄, x ∈ L → y ∈ L → x ⊔ y ∈ L :=
  ⟨fun h ↦ h.sup_mem', fun h ↦ ⟨h⟩⟩

section SublatticeBasic

variable [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A vector sublattice is closed under binary joins `⊔`. -/
theorem IsVectorSublattice.sup_mem {L : Submodule ℝ E} (hL : IsVectorSublattice L)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) : x ⊔ y ∈ L :=
  hL.sup_mem' hx hy

/-- A vector sublattice is closed under taking moduli `|·|`. -/
theorem IsVectorSublattice.abs_mem {L : Submodule ℝ E} (hL : IsVectorSublattice L)
    {x : E} (hx : x ∈ L) : |x| ∈ L :=
  hL.sup_mem hx (L.neg_mem hx)

/-- A vector sublattice is closed under positive parts `x⁺`. -/
theorem IsVectorSublattice.posPart_mem {L : Submodule ℝ E} (hL : IsVectorSublattice L)
    {x : E} (hx : x ∈ L) : x⁺ ∈ L :=
  hL.sup_mem hx L.zero_mem

/-- A vector sublattice is closed under negative parts `x⁻`. -/
theorem IsVectorSublattice.negPart_mem {L : Submodule ℝ E} (hL : IsVectorSublattice L)
    {x : E} (hx : x ∈ L) : x⁻ ∈ L :=
  hL.sup_mem (L.neg_mem hx) L.zero_mem

/-- The trivial zero subspace `⊥` is a vector sublattice. -/
instance instIsVectorSublatticeBot : IsVectorSublattice (⊥ : Submodule ℝ E) where
  sup_mem' x y hx hy := by
    rw [Submodule.mem_bot] at hx hy ⊢
    rw [hx, hy, sup_idem]

/-- The whole space `⊤` is a vector sublattice. -/
instance instIsVectorSublatticeTop : IsVectorSublattice (⊤ : Submodule ℝ E) where
  sup_mem' _ _ _ _ := trivial

/-- Arbitrary intersections (`sInf`) of vector sublattices are vector sublattices. -/
theorem isVectorSublattice_sInf {ℒ : Set (Submodule ℝ E)}
    (hℒ : ∀ L ∈ ℒ, IsVectorSublattice L) : IsVectorSublattice (sInf ℒ) where
  sup_mem' _ _ hx hy := Submodule.mem_sInf.mpr fun L hL ↦
    (hℒ L hL).sup_mem (Submodule.mem_sInf.mp hx L hL) (Submodule.mem_sInf.mp hy L hL)

/-- Indexed intersections (`iInf`) of vector sublattices are vector sublattices. -/
theorem isVectorSublattice_iInf {ι : Type*} {L : ι → Submodule ℝ E}
    (hL : ∀ i, IsVectorSublattice (L i)) : IsVectorSublattice (⨅ i, L i) :=
  isVectorSublattice_sInf <| forall_mem_range.mpr hL

/-- Binary intersections (`⊓`) of vector sublattices are vector sublattices. -/
instance instIsVectorSublatticeInf {L₁ L₂ : Submodule ℝ E}
    [h₁ : IsVectorSublattice L₁] [h₂ : IsVectorSublattice L₂] :
    IsVectorSublattice (L₁ ⊓ L₂) where
  sup_mem' _ _ hx hy := ⟨h₁.sup_mem hx.1 hy.1, h₂.sup_mem hx.2 hy.2⟩

end SublatticeBasic

section OrderedSublattice

variable [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

/-- A vector sublattice is closed under binary meets `⊓`. -/
theorem IsVectorSublattice.inf_mem {L : Submodule ℝ E} (hL : IsVectorSublattice L)
    {x y : E} (hx : x ∈ L) (hy : y ∈ L) : x ⊓ y ∈ L := by
  have h : -((-x) ⊔ (-y)) ∈ L := L.neg_mem (hL.sup_mem (L.neg_mem hx) (L.neg_mem hy))
  rwa [← neg_inf, neg_neg] at h

/-- In a real vector lattice, a linear subspace is a vector sublattice if and only if it is
closed under taking moduli `|·|`. -/
theorem isVectorSublattice_iff_abs_mem {L : Submodule ℝ E} :
    IsVectorSublattice L ↔ ∀ ⦃x : E⦄, x ∈ L → |x| ∈ L := by
  refine ⟨fun hL _ hx ↦ hL.abs_mem hx, fun habs ↦ ⟨fun x y hx hy ↦ ?_⟩⟩
  have h2 : (2 : ℝ) • (x ⊔ y) = (x + y) + |x - y| := by
    rw [two_smul, sup_eq_add_posPart_sub]
    have hpos : (x - y)⁺ + (x - y)⁺ = (x - y) + |x - y| := by
      rw [← two_nsmul, ← abs_add_eq_two_nsmul_posPart]
      abel
    calc y + (x - y)⁺ + (y + (x - y)⁺)
        = (y + y) + ((x - y)⁺ + (x - y)⁺) := by abel
      _ = (y + y) + ((x - y) + |x - y|) := by rw [hpos]
      _ = (x + y) + |x - y| := by abel
  have hmem : (1 / 2 : ℝ) • ((x + y) + |x - y|) ∈ L :=
    L.smul_mem (1 / 2) (L.add_mem (L.add_mem hx hy) (habs (L.sub_mem hx hy)))
  rwa [← h2, smul_smul, one_div_mul_cancel (by norm_num), one_smul] at hmem

/-- Every order ideal in a real vector lattice is a vector sublattice. -/
theorem IsOrderIdeal.isVectorSublattice {I : Submodule ℝ E} (hI : IsOrderIdeal I) :
    IsVectorSublattice I :=
  isVectorSublattice_iff_abs_mem.mpr fun _ hx ↦ hI.abs_mem hx

/-- The sum `Y + I` (`Y ⊔ I`) of a vector sublattice `Y` and an order ideal `I` is a vector
sublattice. -/
theorem IsVectorSublattice.sup_of_isOrderIdeal {Y I : Submodule ℝ E}
    (hY : IsVectorSublattice Y) (hI : IsOrderIdeal I) :
    IsVectorSublattice (Y ⊔ I) := by
  refine isVectorSublattice_iff_abs_mem.mpr fun x hx ↦ ?_
  obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  have hdiff : |(|y + v| - |y|)| ≤ |v| := by
    simpa [add_sub_cancel_left] using abs_abs_sub_abs_le (y + v) y
  have hv_diff : |y + v| - |y| ∈ I := hI hdiff hv
  have hy_abs : |y| ∈ Y := hY.abs_mem hy
  have heq : |y + v| = |y| + (|y + v| - |y|) := by abel
  rw [heq]
  exact Submodule.add_mem_sup hy_abs hv_diff

end OrderedSublattice

section SubtypeInstances

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  {L : Submodule ℝ E} [hL : IsVectorSublattice L]

/-- Pointwise binary join on a vector sublattice `L`. -/
instance instMaxCoe : Max L where
  max x y := ⟨x.val ⊔ y.val, hL.sup_mem x.property y.property⟩

/-- Pointwise binary meet on a vector sublattice `L`. -/
instance instMinCoe : Min L where
  min x y := ⟨x.val ⊓ y.val, hL.inf_mem x.property y.property⟩

omit [IsOrderedAddMonoid E] in
@[simp, norm_cast, grind =]
theorem coe_sup (x y : L) : ((x ⊔ y : L) : E) = (x : E) ⊔ (y : E) := rfl

@[simp, norm_cast, grind =]
theorem coe_inf (x y : L) : ((x ⊓ y : L) : E) = (x : E) ⊓ (y : E) := rfl

/-- Lattice structure on a vector sublattice `L`. -/
instance instLatticeCoe : Lattice L :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Translation-invariant ordered additive monoid structure on a vector sublattice `L`. -/
instance instIsOrderedAddMonoidCoe : IsOrderedAddMonoid L where
  add_le_add_left _ _ hxy z := add_le_add_left (show (_ : E) ≤ (_ : E) from hxy) z.val

/-- Nonnegative scalar monotonicity on a vector sublattice `L`. -/
instance instPosSMulMonoCoe [PosSMulMono ℝ E] : PosSMulMono ℝ L :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

@[simp, norm_cast, grind =]
theorem coe_posPart (x : L) : ((x⁺ : L) : E) = (x : E)⁺ := by
  change ((x ⊔ 0 : L) : E) = (x : E) ⊔ 0
  simp [coe_sup]

@[simp, norm_cast, grind =]
theorem coe_negPart (x : L) : ((x⁻ : L) : E) = (x : E)⁻ := by
  change (((-x) ⊔ 0 : L) : E) = (-(x : E)) ⊔ 0
  simp [coe_sup]

@[simp, norm_cast, grind =]
theorem coe_abs (x : L) : ((|x| : L) : E) = |(x : E)| := by
  change ((x ⊔ -x : L) : E) = (x : E) ⊔ -(x : E)
  simp [coe_sup]

end SubtypeInstances

section SublatticeSpan

variable [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The smallest vector sublattice of `E` containing `S : Set E`. -/
@[expose] def sublatticeSpan (S : Set E) : Submodule ℝ E :=
  sInf {L : Submodule ℝ E | IsVectorSublattice L ∧ S ⊆ (L : Set E)}

theorem sublatticeSpan_def (S : Set E) :
    sublatticeSpan S = sInf {L : Submodule ℝ E | IsVectorSublattice L ∧ S ⊆ (L : Set E)} := rfl

/-- `sublatticeSpan S` is a vector sublattice. -/
instance instIsVectorSublatticeSpan (S : Set E) :
    IsVectorSublattice (sublatticeSpan S) :=
  isVectorSublattice_sInf fun _ hL ↦ hL.1

/-- Every element of `S` belongs to `sublatticeSpan S`. -/
theorem subset_sublatticeSpan (S : Set E) : S ⊆ (sublatticeSpan S : Set E) :=
  fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hL ↦ hL.2 hx

/-- Universal property of `sublatticeSpan S`. -/
theorem sublatticeSpan_le_iff {S : Set E} {L : Submodule ℝ E} (hL : IsVectorSublattice L) :
    sublatticeSpan S ≤ L ↔ S ⊆ (L : Set E) :=
  ⟨fun h ↦ (subset_sublatticeSpan S).trans h, fun h ↦ sInf_le ⟨hL, h⟩⟩

/-- Monotonicity of `sublatticeSpan`. -/
theorem sublatticeSpan_mono {S T : Set E} (h : S ⊆ T) :
    sublatticeSpan S ≤ sublatticeSpan T :=
  (sublatticeSpan_le_iff (instIsVectorSublatticeSpan T)).mpr (h.trans (subset_sublatticeSpan T))

/-- Induction principle for membership in `sublatticeSpan S`: any predicate on `E` containing `0`
and `S` and closed under `+`, scalar multiplication by `ℝ`, and `⊔` holds on all of
`sublatticeSpan S`. -/
@[elab_as_elim]
theorem sublatticeSpan_induction {S : Set E} {P : E → Prop}
    (h0 : P 0)
    (hmem : ∀ x ∈ S, P x)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℝ) x, P x → P (c • x))
    (hsup : ∀ x y, P x → P y → P (x ⊔ y))
    {x : E} (hx : x ∈ sublatticeSpan S) : P x := by
  let L : Submodule ℝ E :=
    { carrier := {y | P y}
      zero_mem' := h0
      add_mem' := fun ha hb ↦ hadd _ _ ha hb
      smul_mem' := fun c _ ha ↦ hsmul c _ ha }
  have hL : IsVectorSublattice L := ⟨fun _ _ ha hb ↦ hsup _ _ ha hb⟩
  exact (sublatticeSpan_le_iff hL).mpr hmem hx

/-- Every element of the vector sublattice generated by `S` lies in the vector sublattice
generated by a finite subset of `S`. -/
theorem exists_finset_mem_sublatticeSpan {S : Set E} {x : E} (hx : x ∈ sublatticeSpan S) :
    ∃ F : Finset E, (F : Set E) ⊆ S ∧ x ∈ sublatticeSpan (F : Set E) := by
  classical
  refine sublatticeSpan_induction
    (⟨∅, by simp, Submodule.zero_mem _⟩)
    (fun y hy ↦ ⟨{y}, by simpa using hy,
      by rw [Finset.coe_singleton]; exact subset_sublatticeSpan {y} (Set.mem_singleton y)⟩)
    (fun a b ⟨F₁, hF₁, ha⟩ ⟨F₂, hF₂, hb⟩ ↦ ⟨F₁ ∪ F₂,
      Finset.coe_union F₁ F₂ ▸ union_subset hF₁ hF₂,
      Submodule.add_mem _
        (sublatticeSpan_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
        (sublatticeSpan_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb)⟩)
    (fun c a ⟨F, hF, ha⟩ ↦ ⟨F, hF, Submodule.smul_mem _ c ha⟩)
    (fun a b ⟨F₁, hF₁, ha⟩ ⟨F₂, hF₂, hb⟩ ↦ ⟨F₁ ∪ F₂,
      Finset.coe_union F₁ F₂ ▸ union_subset hF₁ hF₂,
      (instIsVectorSublatticeSpan _).sup_mem
        (sublatticeSpan_mono (Finset.coe_subset.mpr Finset.subset_union_left) ha)
        (sublatticeSpan_mono (Finset.coe_subset.mpr Finset.subset_union_right) hb)⟩)
    hx

end SublatticeSpan

end VectorSublattice

/-! ### Vector Lattice Homomorphisms -/

section LatticeHom

variable {E F G : Type*}
  [AddCommGroup E] [Lattice E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [Module ℝ F]
  [AddCommGroup G] [Lattice G] [Module ℝ G]

/-- A real linear map `f : E →ₗ[ℝ] F` between lattice-ordered real vector spaces is a *vector
lattice homomorphism* (Riesz homomorphism) if it preserves binary joins `⊔`. -/
@[expose] def IsLatticeHom (f : E →ₗ[ℝ] F) : Prop := ∀ x y : E, f (x ⊔ y) = f x ⊔ f y

theorem isLatticeHom_def (f : E →ₗ[ℝ] F) :
    IsLatticeHom f = ∀ x y : E, f (x ⊔ y) = f x ⊔ f y := rfl

@[grind =]
theorem isLatticeHom_iff {f : E →ₗ[ℝ] F} :
    IsLatticeHom f ↔ ∀ x y : E, f (x ⊔ y) = f x ⊔ f y := Iff.rfl

theorem IsLatticeHom.map_sup {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (x y : E) :
    f (x ⊔ y) = f x ⊔ f y := hf x y

private lemma two_smul_sup_eq_add_abs {H : Type*} [AddCommGroup H] [Lattice H]
    [IsOrderedAddMonoid H] [Module ℝ H] (a b : H) :
    (2 : ℝ) • (a ⊔ b) = (a + b) + |a - b| := by
  rw [two_smul, sup_eq_add_posPart_sub]
  have hpos : (a - b)⁺ + (a - b)⁺ = (a - b) + |a - b| := by
    rw [← two_nsmul, ← abs_add_eq_two_nsmul_posPart]
    abel
  calc b + (a - b)⁺ + (b + (a - b)⁺)
      = (b + b) + ((a - b)⁺ + (a - b)⁺) := by abel
    _ = (b + b) + ((a - b) + |a - b|) := by rw [hpos]
    _ = (a + b) + |a - b| := by abel

theorem IsLatticeHom.map_inf [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (x y : E) :
    f (x ⊓ y) = f x ⊓ f y := by
  have h : -f ((-x) ⊔ (-y)) = -(f (-x) ⊔ f (-y)) := by rw [hf (-x) (-y)]
  rw [← map_neg, ← neg_inf, neg_neg] at h
  rwa [map_neg, map_neg, ← neg_inf, neg_neg] at h

theorem IsLatticeHom.map_posPart {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (x : E) :
    f x⁺ = (f x)⁺ := by
  change f (x ⊔ 0) = f x ⊔ 0
  rw [hf x 0, map_zero]

theorem IsLatticeHom.map_negPart {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (x : E) :
    f x⁻ = (f x)⁻ := by
  change f ((-x) ⊔ 0) = (-f x) ⊔ 0
  rw [hf (-x) 0, map_neg, map_zero]

theorem IsLatticeHom.map_abs {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (x : E) :
    f |x| = |f x| := by
  change f (x ⊔ -x) = f x ⊔ -f x
  rw [hf x (-x), map_neg]

/-- The identity linear map is a vector lattice homomorphism. -/
theorem isLatticeHom_id : IsLatticeHom (LinearMap.id (R := ℝ) (M := E)) := fun _ _ ↦ rfl

/-- Composition of vector lattice homomorphisms is a vector lattice homomorphism. -/
theorem IsLatticeHom.comp {g : F →ₗ[ℝ] G} {f : E →ₗ[ℝ] F}
    (hg : IsLatticeHom g) (hf : IsLatticeHom f) : IsLatticeHom (g.comp f) :=
  fun x y ↦ by simp [hf.map_sup, hg.map_sup]

/-- Every vector lattice homomorphism is monotone. -/
theorem IsLatticeHom.monotone {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) : Monotone f := by
  intro x y hxy
  rw [← sup_eq_right] at hxy ⊢
  rw [← hf.map_sup, hxy]

/-- Every vector lattice homomorphism maps nonnegative elements to nonnegative elements. -/
theorem IsLatticeHom.nonneg_of_nonneg {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f)
    {x : E} (hx : 0 ≤ x) : 0 ≤ f x := by
  simpa using hf.monotone hx

/-- The range of a vector lattice homomorphism is a vector sublattice of the codomain. -/
theorem IsLatticeHom.range_isVectorSublattice {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) :
    IsVectorSublattice (LinearMap.range f) where
  sup_mem' _ _ := by
    rintro ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a ⊔ b, hf.map_sup a b⟩

/-- In ordered vector lattices, a linear map is a vector lattice homomorphism if and only if it
commutes with `|·|`. -/
theorem isLatticeHom_iff_map_abs [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} :
    IsLatticeHom f ↔ ∀ x : E, f |x| = |f x| := by
  refine ⟨fun hf ↦ hf.map_abs, fun habs x y ↦ ?_⟩
  have h2eq : (2 : ℝ) • f (x ⊔ y) = (2 : ℝ) • (f x ⊔ f y) := by
    rw [← f.map_smul, two_smul_sup_eq_add_abs x y, map_add, map_add, habs (x - y),
      map_sub, ← two_smul_sup_eq_add_abs (f x) (f y)]
  have h1 := congrArg ((1 / 2 : ℝ) • ·) h2eq
  simpa [smul_smul] using h1

/-- In ordered vector lattices, a linear map is a vector lattice homomorphism if and only if it
commutes with positive parts `posPart`. -/
theorem isLatticeHom_iff_map_posPart [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} :
    IsLatticeHom f ↔ ∀ x : E, f x⁺ = (f x)⁺ := by
  refine ⟨fun hf ↦ hf.map_posPart, fun hpos ↦ isLatticeHom_iff_map_abs.mpr fun x ↦ ?_⟩
  have hx : |x| = x⁺ + (-x)⁺ := by
    simpa [negPart_def] using (posPart_add_negPart x).symm
  have hfx : |f x| = (f x)⁺ + (-f x)⁺ := by
    simpa [negPart_def] using (posPart_add_negPart (f x)).symm
  rw [hx, map_add, hpos x, hpos (-x), map_neg, hfx]

/-- An injective vector lattice homomorphism reflects order: `f x ≤ f y ↔ x ≤ y`. -/
theorem IsLatticeHom.le_iff_of_injective [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (hinj : Function.Injective f) {x y : E} :
    f x ≤ f y ↔ x ≤ y := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ hf.monotone hle⟩
  have hpos : f (x - y)⁺ = 0 := by
    rw [hf.map_posPart, map_sub, posPart_eq_zero.mpr (sub_nonpos.mpr hle)]
  have h0 : (x - y)⁺ = 0 := hinj (hpos.trans (map_zero f).symm)
  exact sub_nonpos.mp (posPart_eq_zero.mp h0)

/-- An injective vector lattice homomorphism bundled as an `OrderEmbedding`. -/
@[expose] def IsLatticeHom.orderEmbedding [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (hinj : Function.Injective f) : E ↪o F where
  toFun := f
  inj' := hinj
  map_rel_iff' := hf.le_iff_of_injective hinj

@[simp, grind =]
theorem IsLatticeHom.orderEmbedding_apply [IsOrderedAddMonoid E] [IsOrderedAddMonoid F]
    {f : E →ₗ[ℝ] F} (hf : IsLatticeHom f) (hinj : Function.Injective f) (x : E) :
    hf.orderEmbedding hinj x = f x := rfl

end LatticeHom

/-! ### Regular Sublattices, Regular Maps, and Order Density -/

section RegularAndOrderDense

section Defs

variable {E F : Type*}

/-- A linear subspace `L : Submodule ℝ E` is a *regular vector sublattice* of `E` if it is a
vector sublattice and every supremum of a nonempty subset existing in `L` coincides with the
supremum in `E`. -/
@[expose] def IsRegularVectorSublattice [AddCommGroup E] [Lattice E] [Module ℝ E]
    (L : Submodule ℝ E) : Prop :=
  IsVectorSublattice L ∧
    ∀ ⦃S : Set L⦄ ⦃a : L⦄, S.Nonempty → IsLUB S a → IsLUB ((Subtype.val : L → E) '' S) a.val

theorem isRegularVectorSublattice_def [AddCommGroup E] [Lattice E] [Module ℝ E]
    (L : Submodule ℝ E) :
    IsRegularVectorSublattice L =
      (IsVectorSublattice L ∧
        ∀ ⦃S : Set L⦄ ⦃a : L⦄, S.Nonempty → IsLUB S a →
          IsLUB ((Subtype.val : L → E) '' S) a.val) := rfl

@[grind =]
theorem isRegularVectorSublattice_iff [AddCommGroup E] [Lattice E] [Module ℝ E]
    {L : Submodule ℝ E} :
    IsRegularVectorSublattice L ↔
      IsVectorSublattice L ∧
        ∀ ⦃S : Set L⦄ ⦃a : L⦄, S.Nonempty → IsLUB S a →
          IsLUB ((Subtype.val : L → E) '' S) a.val := Iff.rfl

/-- A regular vector sublattice is a vector sublattice. -/
theorem IsRegularVectorSublattice.isVectorSublattice [AddCommGroup E] [Lattice E] [Module ℝ E]
    {L : Submodule ℝ E} (hL : IsRegularVectorSublattice L) : IsVectorSublattice L := hL.1

/-- A regular vector sublattice preserves least upper bounds of nonempty subsets. -/
theorem IsRegularVectorSublattice.isLUB [AddCommGroup E] [Lattice E] [Module ℝ E]
    {L : Submodule ℝ E} (hL : IsRegularVectorSublattice L) {S : Set L} {a : L}
    (hne : S.Nonempty) (hS : IsLUB S a) :
    IsLUB ((Subtype.val : L → E) '' S) a.val := hL.2 hne hS

/-- A map `J : E → F` between posets is *regular* if it preserves all existing suprema of
nonempty subsets. -/
@[expose] def IsRegularHom [PartialOrder E] [PartialOrder F] (J : E → F) : Prop :=
  ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → IsLUB S a → IsLUB (J '' S) (J a)

theorem isRegularHom_def [PartialOrder E] [PartialOrder F] (J : E → F) :
    IsRegularHom J =
      ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → IsLUB S a → IsLUB (J '' S) (J a) := rfl

@[grind =]
theorem isRegularHom_iff [PartialOrder E] [PartialOrder F] {J : E → F} :
    IsRegularHom J ↔
      ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → IsLUB S a → IsLUB (J '' S) (J a) := Iff.rfl

/-- A map `J : E → F` between posets *preserves countable suprema* if it preserves `IsLUB`
for every nonempty countable subset `S ⊆ E`. -/
@[expose] def PreservesCountableSup [PartialOrder E] [PartialOrder F] (J : E → F) : Prop :=
  ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → S.Countable → IsLUB S a → IsLUB (J '' S) (J a)

theorem preservesCountableSup_def [PartialOrder E] [PartialOrder F] (J : E → F) :
    PreservesCountableSup J =
      ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → S.Countable → IsLUB S a →
        IsLUB (J '' S) (J a) := rfl

@[grind =]
theorem preservesCountableSup_iff [PartialOrder E] [PartialOrder F] {J : E → F} :
    PreservesCountableSup J ↔
      ∀ ⦃S : Set E⦄ ⦃a : E⦄, S.Nonempty → S.Countable → IsLUB S a →
        IsLUB (J '' S) (J a) := Iff.rfl

/-- Every regular map preserves countable suprema. -/
theorem IsRegularHom.preservesCountableSup [PartialOrder E] [PartialOrder F] {J : E → F}
    (hJ : IsRegularHom J) : PreservesCountableSup J :=
  fun _ _ hne _ hS ↦ hJ hne hS

/-- A subspace `L : Submodule ℝ E` is *order dense* in `E` if every strictly positive element
`x > 0` in `E` bounds some strictly positive element `y ∈ L`. -/
@[expose] def IsOrderDense [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    (L : Submodule ℝ E) : Prop :=
  ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ L, 0 < y ∧ y ≤ x

theorem isOrderDense_def [AddCommGroup E] [PartialOrder E] [Module ℝ E] (L : Submodule ℝ E) :
    IsOrderDense L = ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ L, 0 < y ∧ y ≤ x := rfl

@[grind =]
theorem isOrderDense_iff [AddCommGroup E] [PartialOrder E] [Module ℝ E]
    {L : Submodule ℝ E} :
    IsOrderDense L ↔ ∀ ⦃x : E⦄, 0 < x → ∃ y ∈ L, 0 < y ∧ y ≤ x := Iff.rfl

end Defs

section RegularCharacterization

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- Infimum preservation for nonempty subsets in regular sublattices. -/
theorem IsRegularVectorSublattice.isGLB {L : Submodule ℝ E}
    (hL : IsRegularVectorSublattice L) {S : Set L} {a : L} (hne : S.Nonempty) (hS : IsGLB S a) :
    IsGLB ((Subtype.val : L → E) '' S) a.val := by
  have hneg : IsLUB (Neg.neg '' S) (-a) := isLUB_neg_iff_isGLB.mpr hS
  have hlub := hL.isLUB (hne.image _) hneg
  have himg : (Subtype.val : L → E) '' (Neg.neg '' S) =
      Neg.neg '' ((Subtype.val : L → E) '' S) := by
    ext x
    simp only [mem_image, exists_exists_and_eq_and]
    rfl
  rw [himg] at hlub
  exact isLUB_neg_iff_isGLB.mp hlub

/-- A vector sublattice `L` is regular in `E` if and only if every nonempty subset `S ⊆ L₊` with
infimum `0` in `L` also has infimum `0` in `E`. -/
theorem isRegularVectorSublattice_iff_isGLB_zero {L : Submodule ℝ E} [IsVectorSublattice L] :
    IsRegularVectorSublattice L ↔
      ∀ ⦃S : Set L⦄, S.Nonempty → (∀ s ∈ S, 0 ≤ s) → IsGLB S 0 →
        IsGLB ((Subtype.val : L → E) '' S) 0 := by
  refine ⟨fun hL S hne _ hS ↦ hL.isGLB hne hS, fun h0 ↦ ⟨inferInstance, fun S a hne hS ↦ ?_⟩⟩
  let S' : Set L := (fun s : L ↦ a - s) '' S
  have hS'_nonneg : ∀ t ∈ S', 0 ≤ t := by
    rintro _ ⟨s, hs, rfl⟩
    exact sub_nonneg.mpr (hS.1 hs)
  have hS'_glb : IsGLB S' 0 := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact sub_nonneg.mpr (hS.1 hs)
    · have hle : a ≤ a - w := hS.2 fun s hs ↦ le_sub_comm.mp (hw ⟨s, hs, rfl⟩)
      exact (add_le_iff_nonpos_right a).mp (le_sub_iff_add_le.mp hle)
  have hE := h0 (hne.image _) hS'_nonneg hS'_glb
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hS.1 hs
  · have hw' : a.val - w ≤ 0 := by
      refine hE.2 ?_
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact sub_le_sub_left (hw ⟨s, hs, rfl⟩) a.val
    exact sub_nonpos.mp hw'

/-- A linear lattice homomorphism preserves existing infima of nonempty subsets whenever it is
regular. -/
theorem IsRegularHom.isGLB {J : E →ₗ[ℝ] F} (hJ : IsRegularHom J) {S : Set E} {a : E}
    (hne : S.Nonempty) (hS : IsGLB S a) : IsGLB (J '' S) (J a) := by
  have hneg : IsLUB (Neg.neg '' S) (-a) := isLUB_neg_iff_isGLB.mpr hS
  have hlub := hJ (hne.image _) hneg
  have himg : (J '' (Neg.neg '' S)) = Neg.neg '' (J '' S) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and, map_neg]
  rw [himg, map_neg] at hlub
  exact isLUB_neg_iff_isGLB.mp hlub

/-- A vector lattice homomorphism `J : E →ₗ[ℝ] F` is regular if and only if every nonempty subset
`S ⊆ E₊` with `IsGLB S 0` satisfies `IsGLB (J '' S) 0`. -/
theorem isRegularHom_iff_isGLB_zero {J : E →ₗ[ℝ] F} (hJ : IsLatticeHom J) :
    IsRegularHom J ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → (∀ s ∈ S, 0 ≤ s) → IsGLB S 0 → IsGLB (J '' S) 0 := by
  refine ⟨fun h S hne _ hS ↦ by simpa using h.isGLB hne hS, fun h0 S a hne hS ↦ ?_⟩
  let S' : Set E := (fun s ↦ a - s) '' S
  have hS'_nonneg : ∀ t ∈ S', 0 ≤ t := by
    rintro _ ⟨s, hs, rfl⟩
    exact sub_nonneg.mpr (hS.1 hs)
  have hS'_glb : IsGLB S' 0 := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact sub_nonneg.mpr (hS.1 hs)
    · have hle : a ≤ a - w := hS.2 fun s hs ↦ le_sub_comm.mp (hw ⟨s, hs, rfl⟩)
      exact (add_le_iff_nonpos_right a).mp (le_sub_iff_add_le.mp hle)
  have hF := h0 (hne.image _) hS'_nonneg hS'_glb
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hJ.monotone (hS.1 hs)
  · have hw' : J a - w ≤ 0 := by
      refine hF.2 ?_
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rw [map_sub]
      exact sub_le_sub_left (hw ⟨s, hs, rfl⟩) (J a)
    exact sub_nonpos.mp hw'

/-- An injective vector lattice homomorphism `J : E →ₗ[ℝ] F` is regular if and only if its range
`LinearMap.range J` is a regular vector sublattice of `F`. -/
theorem isRegularHom_iff_isRegularVectorSublattice_range {J : E →ₗ[ℝ] F} (hJ : IsLatticeHom J)
    (hinj : Function.Injective J) :
    IsRegularHom J ↔ IsRegularVectorSublattice (LinearMap.range J) := by
  constructor
  · refine fun hreg ↦ ⟨hJ.range_isVectorSublattice, fun S a hne hS ↦ ?_⟩
    let T : Set E := {x : E | (⟨J x, x, rfl⟩ : LinearMap.range J) ∈ S}
    obtain ⟨s₀, hs₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := s₀.property
    have hTne : T.Nonempty := ⟨x₀, by simpa [T, Subtype.ext_iff, hx₀] using hs₀⟩
    obtain ⟨a₀, ha₀⟩ := a.property
    have hT_lub : IsLUB T a₀ := by
      refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
      · have hle : J x ≤ a.val := hS.1 hx
        rw [← ha₀] at hle
        exact (hJ.le_iff_of_injective hinj).mp hle
      · have hle : a ≤ ⟨J w, w, rfl⟩ := hS.2 fun s hs ↦ by
          obtain ⟨x, hx⟩ := s.property
          have hxT : x ∈ T := by simpa [T, Subtype.ext_iff, hx] using hs
          have hj : J x ≤ J w := (hJ.le_iff_of_injective hinj).mpr (hw hxT)
          change s.val ≤ J w
          rwa [← hx]
        change a.val ≤ J w at hle
        rw [← ha₀] at hle
        exact (hJ.le_iff_of_injective hinj).mp hle
    have hJT := hreg hTne hT_lub
    have himg : J '' T = (Subtype.val : LinearMap.range J → F) '' S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨J x, x, rfl⟩, hx, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨x, hx⟩ := s.property
        have hxT : x ∈ T := by simpa [T, Subtype.ext_iff, hx] using hs
        exact ⟨x, hxT, hx⟩
    simpa [himg, ha₀] using hJT
  · intro hreg S a hne hS
    let L := LinearMap.range J
    let S' : Set L := (fun x : E ↦ (⟨J x, x, rfl⟩ : L)) '' S
    have hS'_lub : IsLUB S' ⟨J a, a, rfl⟩ := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact hJ.monotone (hS.1 hx)
      · obtain ⟨w₀, hw₀⟩ := w.property
        have ha_le : a ≤ w₀ := hS.2 fun x hx ↦ by
          have hle : J x ≤ w.val := hw ⟨x, hx, rfl⟩
          rw [← hw₀] at hle
          exact (hJ.le_iff_of_injective hinj).mp hle
        change J a ≤ w.val
        rw [← hw₀]
        exact hJ.monotone ha_le
    have hlub := hreg.isLUB (hne.image _) hS'_lub
    have himg : (Subtype.val : L → F) '' S' = J '' S := by
      ext y
      simp [S']
    rwa [himg] at hlub

/-- Every order ideal in a real vector lattice is a regular vector sublattice. -/
theorem IsOrderIdeal.isRegularVectorSublattice {I : Submodule ℝ E} (hI : IsOrderIdeal I) :
    IsRegularVectorSublattice I := by
  have _ : IsVectorSublattice I := IsOrderIdeal.isVectorSublattice hI
  refine isRegularVectorSublattice_iff_isGLB_zero.mpr fun S ⟨s₀, hs₀⟩ hSnonneg hS ↦
    ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hSnonneg s hs
  · have hw_le : w⁺ ≤ s₀.val := sup_le (hw ⟨s₀, hs₀, rfl⟩) (hSnonneg s₀ hs₀)
    have hw_abs : |w⁺| ≤ |s₀.val| := by
      rw [abs_of_nonneg (posPart_nonneg w)]
      exact hw_le.trans (le_abs_self s₀.val)
    have hw_mem : w⁺ ∈ I := hI hw_abs s₀.property
    have hw_low : (⟨w⁺, hw_mem⟩ : I) ≤ 0 := hS.2 fun s hs ↦
      sup_le (hw ⟨s, hs, rfl⟩) (hSnonneg s hs)
    exact (le_posPart w).trans hw_low

/-- Every order-dense vector sublattice of a real vector lattice is regular. -/
theorem IsOrderDense.isRegularVectorSublattice {L : Submodule ℝ E} [IsVectorSublattice L]
    (hL : IsOrderDense L) : IsRegularVectorSublattice L := by
  refine isRegularVectorSublattice_iff_isGLB_zero.mpr fun S _ hSnonneg hS ↦ ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hSnonneg s hs
  · have hwpos : w⁺ ≤ 0 := by
      by_contra hnot
      have hpos : (0 : E) < w⁺ := lt_of_le_of_ne (posPart_nonneg w) (fun h ↦ hnot (h ▸ le_rfl))
      obtain ⟨y, hyL, hypos, hyw⟩ := hL hpos
      have hy_le : ∀ s ∈ S, (⟨y, hyL⟩ : L) ≤ s := fun s hs ↦ by
        have hs' : w ≤ s.val := hw ⟨s, hs, rfl⟩
        have h0s : (0 : E) ≤ s.val := hSnonneg s hs
        exact hyw.trans (sup_le hs' h0s)
      have hy0 : (⟨y, hyL⟩ : L) ≤ 0 := hS.2 hy_le
      exact (not_le_of_gt hypos) hy0
    exact (le_posPart w).trans hwpos

/-- In an Archimedean real vector lattice, a vector sublattice `L` is order dense if and only if
every `x ≥ 0` is the supremum in `E` of `{y ∈ L | 0 ≤ y ≤ x}`. -/
theorem isOrderDense_iff_isLUB_setOf_le [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {L : Submodule ℝ E} :
    IsOrderDense L ↔ ∀ x : E, 0 ≤ x → IsLUB {y : E | y ∈ L ∧ 0 ≤ y ∧ y ≤ x} x := by
  constructor
  · intro hL x hx
    refine ⟨fun _ hy ↦ hy.2.2, fun z hz ↦ ?_⟩
    have hz0 : 0 ≤ z := hz ⟨L.zero_mem, le_rfl, hx⟩
    let z' := z ⊓ x
    have hz'0 : 0 ≤ z' := le_inf hz0 hx
    have hz'_le : z' ≤ x := inf_le_right
    suffices hxeq : x ≤ z' by exact hxeq.trans inf_le_left
    by_contra hnot
    have hdiff : 0 < x - z' := sub_pos.mpr (lt_of_le_of_ne hz'_le fun h ↦ hnot (h ▸ le_rfl))
    obtain ⟨y, hyL, hypos, hy_le⟩ := hL hdiff
    have hstep : ∀ k : ℕ, (k : ℝ) • y ≤ z' := by
      intro k
      induction k with
      | zero => simpa using hz'0
      | succ k ih =>
        have hle_x : ((k + 1 : ℕ) : ℝ) • y ≤ x := by
          rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          calc (k : ℝ) • y + y ≤ z' + (x - z') := add_le_add ih hy_le
            _ = x := add_sub_cancel z' x
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) • y :=
          smul_nonneg (Nat.cast_nonneg _) hypos.le
        have hmem : ((k + 1 : ℕ) : ℝ) • y ∈ {w : E | w ∈ L ∧ 0 ≤ w ∧ w ≤ x} :=
          ⟨L.smul_mem _ hyL, hnn, hle_x⟩
        exact le_inf (hz hmem) hle_x
    have hy0 : y ≤ 0 := (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      hypos.le hz'0 fun k ↦ by simpa [Nat.cast_smul_eq_nsmul] using hstep k).le
    exact (not_le_of_gt hypos) hy0
  · intro hlub x hx
    have h0 : 0 ≤ x := hx.le
    have hnot : ¬ (∀ y ∈ {y : E | y ∈ L ∧ 0 ≤ y ∧ y ≤ x}, y ≤ 0) := by
      intro hle
      have hx0 : x ≤ 0 := (hlub x h0).2 hle
      exact (not_le_of_gt hx) hx0
    push Not at hnot
    obtain ⟨y, ⟨hyL, hy0, hyx⟩, hynot⟩ := hnot
    exact ⟨y, hyL, lt_of_le_of_ne hy0 (fun h ↦ hynot (h ▸ le_rfl)), hyx⟩

end RegularCharacterization

end RegularAndOrderDense

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: `⊥` (`{0}`) in `ℝ` is a regular vector sublattice (by
`IsOrderIdeal.isRegularVectorSublattice`). -/
theorem isRegularVectorSublattice_bot_real : IsRegularVectorSublattice (⊥ : Submodule ℝ ℝ) := by
  have hI : IsOrderIdeal (⊥ : Submodule ℝ ℝ) := fun x y hxy hy ↦ by
    rw [Submodule.mem_bot] at hy ⊢
    rw [hy, abs_zero] at hxy
    exact abs_eq_zero.mp (le_antisymm hxy (abs_nonneg x))
  exact IsOrderIdeal.isRegularVectorSublattice hI

/-- Positive witness: the inclusion of `{0}` into `ℝ` is a regular homomorphism. -/
theorem isRegularHom_bot_subtype_real : IsRegularHom (⊥ : Submodule ℝ ℝ).subtype := by
  have hhom : IsLatticeHom (⊥ : Submodule ℝ ℝ).subtype := fun _ _ ↦ rfl
  refine (isRegularHom_iff_isRegularVectorSublattice_range hhom Subtype.val_injective).mpr ?_
  simpa [Submodule.range_subtype] using isRegularVectorSublattice_bot_real

/-- Positive witness: the inclusion of `{0}` into `ℝ` preserves countable suprema. -/
theorem preservesCountableSup_bot_subtype_real :
    PreservesCountableSup (⊥ : Submodule ℝ ℝ).subtype :=
  isRegularHom_bot_subtype_real.preservesCountableSup

/-- Positive witness: `⊤` in `ℝ` is a regular and order-dense vector sublattice. -/
theorem isRegularVectorSublattice_top_real : IsRegularVectorSublattice (⊤ : Submodule ℝ ℝ) := by
  refine ⟨inferInstance, fun S a _ hS ↦ ⟨?_, fun w hw ↦ ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hS.1 hs
  · have hub : (⟨w, trivial⟩ : (⊤ : Submodule ℝ ℝ)) ∈ upperBounds S := fun s hs ↦
      show s.val ≤ w from hw (mem_image_of_mem Subtype.val hs)
    exact hS.2 hub

/-- Positive witness: `⊤` in `ℝ` is order dense. -/
theorem isOrderDense_top_real : IsOrderDense (⊤ : Submodule ℝ ℝ) :=
  fun x hx ↦ ⟨x, trivial, hx, le_rfl⟩

/-- The diagonal subspace `{(t, t) | t : ℝ}` in `ℝ × ℝ`. -/
@[expose] def diagSubmoduleRealProd : Submodule ℝ (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | p.1 = p.2}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_add, Prod.snd_add, ha, hb]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.smul_fst, Prod.smul_snd, ha]

theorem diagSubmoduleRealProd_def :
    (diagSubmoduleRealProd : Set (ℝ × ℝ)) = {p : ℝ × ℝ | p.1 = p.2} := rfl

@[simp, grind =]
theorem mem_diagSubmoduleRealProd_iff {p : ℝ × ℝ} :
    p ∈ diagSubmoduleRealProd ↔ p.1 = p.2 := Iff.rfl

/-- `diagSubmoduleRealProd` is a vector sublattice of `ℝ × ℝ`. -/
instance instIsVectorSublatticeDiagRealProd : IsVectorSublattice diagSubmoduleRealProd where
  sup_mem' _ _ ha hb := by
    simp only [mem_diagSubmoduleRealProd_iff, Prod.fst_sup, Prod.snd_sup] at ha hb ⊢
    rw [ha, hb]

/-- `diagSubmoduleRealProd` is a regular vector sublattice of `ℝ × ℝ`. -/
theorem isRegularVectorSublattice_diagSubmoduleRealProd :
    IsRegularVectorSublattice diagSubmoduleRealProd := by
  refine isRegularVectorSublattice_iff_isGLB_zero.mpr fun S _ hSnonneg hS ↦ ⟨?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hSnonneg s hs
  · have hdiag : (⟨(max w.1 w.2, max w.1 w.2), rfl⟩ : diagSubmoduleRealProd) ≤ 0 := by
      refine hS.2 fun s hs ↦ ?_
      have hws : w ≤ s.val := hw ⟨s, hs, rfl⟩
      have hseq : s.val.1 = s.val.2 := s.property
      exact ⟨max_le hws.1 (hseq ▸ hws.2), max_le (hseq ▸ hws.1) hws.2⟩
    exact ⟨(le_max_left w.1 w.2).trans hdiag.1, (le_max_right w.1 w.2).trans hdiag.2⟩

/-- `diagSubmoduleRealProd` is not order dense in `ℝ × ℝ`, separating regularity from order
density. -/
theorem not_isOrderDense_diagSubmoduleRealProd :
    ¬ IsOrderDense diagSubmoduleRealProd := by
  intro hd
  obtain ⟨y, hy, hypos, hyle⟩ := hd (x := (1, 0)) (by simp [Prod.lt_iff])
  rw [mem_diagSubmoduleRealProd_iff] at hy
  have hy0 : y.1 ≤ 0 := by simpa [hy] using hyle.2
  have hy_nonneg : 0 ≤ y.1 := hypos.le.1
  have hy1 : y.1 = 0 := le_antisymm hy0 hy_nonneg
  have hy_zero : y = (0, 0) := Prod.ext hy1 (hy.symm.trans hy1)
  exact hypos.ne' hy_zero

end Witnesses

end PaperLib.VectorLattice
