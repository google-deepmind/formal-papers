module

public import PaperLib.Algebra.VectorLattice.Fragment

import Mathlib.Topology.ContinuousMap.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Order Ideals, Bands, Band Projections, and Archimedean Atoms in Vector Lattices

Reusable Riesz-space band, projection, and Archimedean atomicity theory built on
`PaperLib.Algebra.VectorLattice.Fragment`:

1. **Order ideals and bands**: `VectorLattice.IsOrderIdeal`, `VectorLattice.IsBand`,
   `VectorLattice.disjointComplementSubmodule`, `VectorLattice.bandSpan`,
   `VectorLattice.principalBand`, and the Archimedean bipolar theorem $B_S = S^{dd}$.
2. **Projection bands and band projections**: `VectorLattice.IsProjectionBand`,
   `VectorLattice.isProjectionBand_of_decomp_nonneg`,
   `VectorLattice.isProjectionBand_of_isOrderIdeal`, and `VectorLattice.bandProj`.
3. **Archimedean atoms, principal projection property, and cofinal projection bands**:
   one-dimensionality and projection-band property of atomic principal bands in Archimedean Riesz
   spaces, `VectorLattice.HasPrincipalProjectionProperty`,
   `VectorLattice.HasCofinalProjectionBands`, and bridges from `ConditionallyCompleteLattice` and
   Archimedean atomicity.
4. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ`, `ℝ × ℝ`, and `Fin 2 → ℝ`,
   finitely supported sequences in `ℕ → ℝ`, `ℝ ×ₗ ℝ` (atomic non-Archimedean space lacking cofinal
   projection bands), and `C(ℝ, ℝ)` (non-atomic space).

## Main declarations

- `VectorLattice.IsOrderIdeal`, `VectorLattice.IsBand`,
  `VectorLattice.disjointComplementSubmodule`, `VectorLattice.isBand_disjointComplementSubmodule`,
  `VectorLattice.bandSpan`, `VectorLattice.principalBand`,
  `VectorLattice.bandSpan_eq_doubleDisjointComplement`,
  `VectorLattice.principalBand_eq_doubleDisjointComplement`
- `VectorLattice.IsProjectionBand`, `VectorLattice.isProjectionBand_of_isOrderIdeal`,
  `VectorLattice.bandProj`, `VectorLattice.bandProj_add_compl`
- `VectorLattice.eq_smul_of_nonneg_le_of_isAtom`, `VectorLattice.Icc_neg_self_of_isAtom`,
  `VectorLattice.principalBand_eq_span_of_isAtom`,
  `VectorLattice.isProjectionBand_principalBand_of_isAtom`
- `VectorLattice.HasPrincipalProjectionProperty`, `VectorLattice.HasCofinalProjectionBands`,
  `VectorLattice.isProjectionBand_of_conditionallyCompleteLattice`,
  `VectorLattice.hasPrincipalProjectionProperty_of_conditionallyCompleteLattice`,
  `VectorLattice.HasPrincipalProjectionProperty.hasCofinalProjectionBands`,
  `VectorLattice.IsAtomic.hasCofinalProjectionBands`

## References

* Mounsif Niouar, Tarik Boukara, Kawtar Ramdane, Youssef Bentaleb, *Decomposition of an $
  L^{1}(T) $-bounded martingale and Applications in Riesz spaces*, arXiv:2406.19517 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

private lemma abs_eq_zero' {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : E} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private lemma eq_zero_of_isLUB_empty {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : E} (hx : IsLUB (∅ : Set E) x) : x = 0 := by
  have hle : x ≤ x - |x| := hx.2 fun _ h ↦ h.elim
  exact abs_eq_zero'.mp (le_antisymm (by simpa using sub_le_sub_left hle x) (abs_nonneg x))

/-! ### Section 1: Order Ideals, Bands, and Band Projections -/

section OrderIdealsAndBands
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A real subspace `I : Submodule ℝ E` is an *order ideal* (solid subspace) if `|x| ≤ |y|` and
`y ∈ I` imply `x ∈ I`. -/
def IsOrderIdeal (I : Submodule ℝ E) : Prop := ∀ ⦃x y : E⦄, |x| ≤ |y| → y ∈ I → x ∈ I

lemma isOrderIdeal_def (I : Submodule ℝ E) :
    IsOrderIdeal I ↔ ∀ ⦃x y : E⦄, |x| ≤ |y| → y ∈ I → x ∈ I := Iff.rfl

@[simp, grind =] lemma isOrderIdeal_iff {I : Submodule ℝ E} :
    IsOrderIdeal I ↔ ∀ ⦃x y : E⦄, |x| ≤ |y| → y ∈ I → x ∈ I := Iff.rfl

/-- Bridge between `VectorLattice.IsOrderIdeal` and `LatticeOrderedAddCommGroup.IsSolid`. -/
theorem isOrderIdeal_iff_isSolid {I : Submodule ℝ E} :
    IsOrderIdeal I ↔ LatticeOrderedAddCommGroup.IsSolid (I : Set E) :=
  ⟨fun h _ hx _ hyx ↦ h hyx hx, fun h _ _ hxy hy ↦ h hy hxy⟩

/-- Solidness application for an order ideal. -/
theorem IsOrderIdeal.mem_of_abs_le {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x y : E}
    (hxy : |x| ≤ |y|) (hy : y ∈ I) : x ∈ I := hI hxy hy

/-- The whole space `⊤` is an order ideal. -/
theorem isOrderIdeal_top : IsOrderIdeal (⊤ : Submodule ℝ E) := fun _ _ _ _ ↦ trivial

/-- A subspace `B : Submodule ℝ E` is a *band* if it is an order ideal closed under arbitrary
existing suprema. -/
def IsBand (B : Submodule ℝ E) : Prop :=
  IsOrderIdeal B ∧ ∀ ⦃S : Set E⦄ ⦃x : E⦄, (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B

lemma isBand_def (B : Submodule ℝ E) :
    IsBand B ↔ IsOrderIdeal B ∧ ∀ ⦃S : Set E⦄ ⦃x : E⦄, (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B :=
  Iff.rfl

@[simp, grind =] lemma isBand_iff {B : Submodule ℝ E} :
    IsBand B ↔ IsOrderIdeal B ∧ ∀ ⦃S : Set E⦄ ⦃x : E⦄, (∀ s ∈ S, s ∈ B) → IsLUB S x → x ∈ B :=
  Iff.rfl

/-- Every band is an order ideal. -/
theorem IsBand.isOrderIdeal {B : Submodule ℝ E} (hB : IsBand B) : IsOrderIdeal B := hB.1

/-- Every band is closed under arbitrary existing suprema. -/
theorem IsBand.lub_mem {B : Submodule ℝ E} (hB : IsBand B) {S : Set E} {x : E}
    (hS : ∀ s ∈ S, s ∈ B) (hx : IsLUB S x) : x ∈ B := hB.2 hS hx

/-- The whole space `⊤` is a band. -/
theorem isBand_top : IsBand (⊤ : Submodule ℝ E) := ⟨isOrderIdeal_top, fun _ _ _ _ ↦ trivial⟩

/-- Arbitrary intersections (`sInf`) of bands are bands. -/
theorem isBand_sInf {ℬ : Set (Submodule ℝ E)} (hℬ : ∀ B ∈ ℬ, IsBand B) : IsBand (sInf ℬ) :=
  ⟨fun _ _ hxy hy ↦ Submodule.mem_sInf.mpr fun B hB ↦
      (hℬ B hB).1 hxy (Submodule.mem_sInf.mp hy B hB),
    fun _ _ hS hx ↦ Submodule.mem_sInf.mpr fun B hB ↦
      (hℬ B hB).2 (fun s hs ↦ Submodule.mem_sInf.mp (hS s hs) B hB) hx⟩

/-- The smallest band containing a subset `S : Set E`. -/
def bandSpan (S : Set E) : Submodule ℝ E :=
  sInf {B : Submodule ℝ E | IsBand B ∧ S ⊆ (B : Set E)}

lemma bandSpan_def (S : Set E) :
    bandSpan S = sInf {B : Submodule ℝ E | IsBand B ∧ S ⊆ (B : Set E)} := rfl

/-- `bandSpan S` is a band. -/
theorem isBand_bandSpan (S : Set E) : IsBand (bandSpan S) := isBand_sInf fun _ hB ↦ hB.1

/-- Every subset `S` is contained in `bandSpan S`. -/
theorem subset_bandSpan (S : Set E) : S ⊆ (bandSpan S : Set E) :=
  fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hB ↦ hB.2 hx

/-- Universal property of `bandSpan S`: for any band `B`, `bandSpan S ≤ B ↔ S ⊆ B`. -/
theorem bandSpan_le_iff {S : Set E} {B : Submodule ℝ E} (hB : IsBand B) :
    bandSpan S ≤ B ↔ S ⊆ (B : Set E) :=
  ⟨fun h ↦ (subset_bandSpan S).trans h, fun h ↦ sInf_le ⟨hB, h⟩⟩

/-- For any band `B`, `bandSpan B = B`. -/
theorem bandSpan_eq_self {B : Submodule ℝ E} (hB : IsBand B) : bandSpan (B : Set E) = B :=
  le_antisymm ((bandSpan_le_iff hB).mpr Set.Subset.rfl) (subset_bandSpan (B : Set E))

/-- The principal band $B_x$ generated by an element `x : E`. -/
def principalBand (x : E) : Submodule ℝ E := bandSpan {x}

lemma principalBand_def (x : E) : principalBand x = bandSpan {x} := rfl

/-- `principalBand x` is a band. -/
theorem isBand_principalBand (x : E) : IsBand (principalBand x) := isBand_bandSpan {x}

/-- Every element belongs to the principal band it generates. -/
theorem mem_principalBand_self (x : E) : x ∈ principalBand x :=
  subset_bandSpan {x} (Set.mem_singleton x)

/-- Universal property of `principalBand x`: for any band `B`, `principalBand x ≤ B ↔ x ∈ B`. -/
theorem principalBand_le_iff {x : E} {B : Submodule ℝ E} (hB : IsBand B) :
    principalBand x ≤ B ↔ x ∈ B := (bandSpan_le_iff hB).trans Set.singleton_subset_iff

/-- A subspace `B : Submodule ℝ E` is a *projection band* if it is a band and every `x : E`
decomposes as `x = b + c` with `b ∈ B` and `c ∈ B^d`. -/
def IsProjectionBand (B : Submodule ℝ E) : Prop :=
  IsBand B ∧ ∀ x : E, ∃ b ∈ B, ∃ c ∈ disjointComplement (B : Set E), x = b + c

lemma isProjectionBand_def (B : Submodule ℝ E) :
    IsProjectionBand B ↔
      IsBand B ∧ ∀ x : E, ∃ b ∈ B, ∃ c ∈ disjointComplement (B : Set E), x = b + c := Iff.rfl

@[simp, grind =] lemma isProjectionBand_iff {B : Submodule ℝ E} :
    IsProjectionBand B ↔
      IsBand B ∧ ∀ x : E, ∃ b ∈ B, ∃ c ∈ disjointComplement (B : Set E), x = b + c := Iff.rfl

/-- Every projection band is a band. -/
theorem IsProjectionBand.isBand {B : Submodule ℝ E} (hB : IsProjectionBand B) : IsBand B := hB.1

section OrderedIdealAPI
variable [IsOrderedAddMonoid E]

/-- Order convexity of an order ideal on the nonnegative cone. -/
theorem IsOrderIdeal.mem_of_nonneg_of_le {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x y : E}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  hI ((abs_of_nonneg hx).trans_le (hxy.trans (le_abs_self y))) hy

/-- Every order ideal is closed under taking moduli. -/
theorem IsOrderIdeal.abs_mem {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x : E} (hx : x ∈ I) :
    |x| ∈ I := hI (by rw [abs_abs]) hx

/-- An element belongs to an order ideal if and only if its modulus does. -/
theorem IsOrderIdeal.abs_mem_iff {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x : E} :
    |x| ∈ I ↔ x ∈ I := ⟨fun hx ↦ hI (by rw [abs_abs]) hx, hI.abs_mem⟩

/-- Every order ideal is closed under positive parts. -/
theorem IsOrderIdeal.posPart_mem {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x : E} (hx : x ∈ I) :
    x⁺ ∈ I :=
  hI.mem_of_nonneg_of_le (posPart_nonneg x) (sup_le (le_abs_self x) (abs_nonneg x)) (hI.abs_mem hx)

/-- Every order ideal is closed under negative parts. -/
theorem IsOrderIdeal.negPart_mem {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x : E} (hx : x ∈ I) :
    x⁻ ∈ I :=
  hI.mem_of_nonneg_of_le (negPart_nonneg x) (sup_le (neg_le_abs x) (abs_nonneg x)) (hI.abs_mem hx)

/-- Every order ideal is closed under binary suprema. -/
theorem IsOrderIdeal.sup_mem {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x y : E}
    (hx : x ∈ I) (hy : y ∈ I) : x ⊔ y ∈ I := by
  rw [sup_eq_add_posPart_sub]; exact I.add_mem hy (hI.posPart_mem (I.sub_mem hx hy))

/-- Every order ideal is closed under binary infima. -/
theorem IsOrderIdeal.inf_mem {I : Submodule ℝ E} (hI : IsOrderIdeal I) {x y : E}
    (hx : x ∈ I) (hy : y ∈ I) : x ⊓ y ∈ I := by
  have h : -((-x) ⊔ (-y)) ∈ I := I.neg_mem (hI.sup_mem (I.neg_mem hx) (I.neg_mem hy))
  rwa [← neg_inf, neg_neg] at h

/-- Bridge: the underlying additive subgroup of an order ideal is a convex $\ell$-subgroup. -/
theorem IsOrderIdeal.toIsConvexLatticeSubgroup {I : Submodule ℝ E} (hI : IsOrderIdeal I) :
    AddSubgroup.IsConvexLatticeSubgroup E I.toAddSubgroup :=
  AddSubgroup.isConvexLatticeSubgroup_iff_abs_le.mpr fun _ _ hxy hy ↦ hI hxy hy

/-- The zero subspace `⊥` is an order ideal. -/
theorem isOrderIdeal_bot : IsOrderIdeal (⊥ : Submodule ℝ E) := fun x _ hxy hy ↦ by
  rw [Submodule.mem_bot] at hy ⊢
  exact abs_eq_zero'.mp (le_antisymm (by rwa [hy, abs_zero] at hxy) (abs_nonneg x))

/-- Every band is closed under arbitrary existing infima. -/
theorem IsBand.glb_mem {B : Submodule ℝ E} (hB : IsBand B) {S : Set E} {x : E}
    (hS : ∀ s ∈ S, s ∈ B) (hx : IsGLB S x) : x ∈ B := by
  simpa using B.neg_mem (hB.lub_mem (by rintro _ ⟨y, hy, rfl⟩; exact B.neg_mem (hS y hy))
    (isLUB_neg_iff_isGLB.mpr hx))

/-- Positive-cone criterion for bands: an order ideal `B` is a band if and only if it is closed
under existing suprema of subsets of `B ∩ E⁺`. -/
theorem isBand_iff_nonneg {B : Submodule ℝ E} :
    IsBand B ↔ IsOrderIdeal B ∧
      ∀ ⦃S : Set E⦄ ⦃x : E⦄, (∀ s ∈ S, s ∈ B ∧ 0 ≤ s) → IsLUB S x → x ∈ B := by
  refine ⟨fun hB ↦ ⟨hB.1, fun _ _ hS hx ↦ hB.2 (fun s hs ↦ (hS s hs).1) hx⟩,
    fun ⟨hI, hpos⟩ ↦ ⟨hI, fun S x hS hx ↦ ?_⟩⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [eq_zero_of_isLUB_empty hx]; exact B.zero_mem
  · have hxneg : x⁻ ∈ B := hI.mem_of_nonneg_of_le (negPart_nonneg x)
      (sup_le_sup_right (neg_le_neg (hx.1 hs₀)) 0) (hI.negPart_mem (hS s₀ hs₀))
    have hlub : IsLUB ((· ⊔ 0) '' S) x⁺ :=
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact sup_le_sup_right (hx.1 hs) 0, fun w hw ↦
        sup_le (hx.2 fun s hs ↦ le_sup_left.trans (hw ⟨s, hs, rfl⟩))
          (le_sup_right.trans (hw ⟨s₀, hs₀, rfl⟩))⟩
    have hxpos : x⁺ ∈ B := hpos (by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨hI.posPart_mem (hS s hs), posPart_nonneg s⟩) hlub
    rw [← posPart_sub_negPart x]; exact B.sub_mem hxpos hxneg

/-- The zero subspace `⊥` is a band. -/
theorem isBand_bot : IsBand (⊥ : Submodule ℝ E) := by
  refine ⟨isOrderIdeal_bot, fun S x hS hx ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [eq_zero_of_isLUB_empty hx]; exact Submodule.zero_mem ⊥
  · have h0 : s₀ = 0 := (Submodule.mem_bot ℝ).mp (hS s₀ hs₀)
    exact (Submodule.mem_bot ℝ).mpr (le_antisymm
      (hx.2 fun s hs ↦ ((Submodule.mem_bot ℝ).mp (hS s hs)).le) (h0 ▸ hx.1 hs₀))

/-- `principalBand |x| = principalBand x`. -/
theorem principalBand_abs (x : E) : principalBand |x| = principalBand x :=
  le_antisymm
    ((principalBand_le_iff (isBand_principalBand x)).mpr
      ((isBand_principalBand x).isOrderIdeal.abs_mem (mem_principalBand_self x)))
    ((principalBand_le_iff (isBand_principalBand |x|)).mpr
      ((isBand_principalBand |x|).isOrderIdeal.abs_mem_iff.mp (mem_principalBand_self |x|)))

/-- `principalBand 0 = ⊥`. -/
theorem principalBand_zero : principalBand (0 : E) = ⊥ :=
  le_antisymm ((principalBand_le_iff isBand_bot).mpr (Submodule.zero_mem ⊥)) bot_le

/-- The zero band `⊥` is a projection band. -/
theorem isProjectionBand_bot : IsProjectionBand (⊥ : Submodule ℝ E) :=
  ⟨isBand_bot, fun x ↦ ⟨0, Submodule.zero_mem ⊥, x,
    fun _ hy ↦ ((Submodule.mem_bot ℝ).mp hy) ▸ disjoint_zero_right x, (zero_add x).symm⟩⟩

/-- The whole space `⊤` is a projection band. -/
theorem isProjectionBand_top : IsProjectionBand (⊤ : Submodule ℝ E) :=
  ⟨isBand_top, fun x ↦ ⟨x, trivial, 0, fun y _ ↦ disjoint_zero_left y, (add_zero x).symm⟩⟩

/-- Uniqueness of direct-sum decomposition `x = b + c` with `b ∈ B` and `c ∈ B^d`. -/
theorem eq_of_decomp_disjointComplement {B : Submodule ℝ E} {b₁ b₂ c₁ c₂ : E}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hc₁ : c₁ ∈ disjointComplement (B : Set E))
    (hc₂ : c₂ ∈ disjointComplement (B : Set E)) (heq : b₁ + c₁ = b₂ + c₂) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  have hdiff : b₁ - b₂ = c₂ - c₁ := eq_sub_of_add_eq <|
    calc (b₁ - b₂) + c₁ = (b₁ + c₁) - b₂ := by abel
      _ = (b₂ + c₂) - b₂ := by rw [heq]
      _ = c₂ := by abel
  have hmemD : b₁ - b₂ ∈ disjointComplement (B : Set E) := fun y hy ↦ by
    rw [hdiff, sub_eq_add_neg]
    exact disjoint_add_left (hc₂ y hy) (disjoint_neg_left.mpr (hc₁ y hy))
  have h0 : b₁ - b₂ = 0 := disjoint_self_iff.mp (hmemD (b₁ - b₂) (B.sub_mem hb₁ hb₂))
  exact ⟨sub_eq_zero.mp h0, (sub_eq_zero.mp (hdiff.symm.trans h0)).symm⟩

/-- Positivity of components in a disjoint decomposition of a nonnegative element. -/
theorem nonneg_of_decomp_disjointComplement {B : Submodule ℝ E} {x b c : E}
    (hx : 0 ≤ x) (hb : b ∈ B) (hc : c ∈ disjointComplement (B : Set E)) (heq : x = b + c) :
    0 ≤ b ∧ 0 ≤ c := by
  have hneg : 0 = b⁻ + c⁻ := by
    rw [← negPart_eq_zero.mpr hx, heq, negPart_add_eq_of_disjoint (hc b hb).symm]
  exact ⟨negPart_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_right (negPart_nonneg c)).trans_eq hneg.symm) (negPart_nonneg b)),
    negPart_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_left (negPart_nonneg b)).trans_eq hneg.symm) (negPart_nonneg c))⟩

/-! #### Disjoint Complement Submodule, Bipolar Theorem, and Band Projections -/

section RealVectorLattice
variable [PosSMulMono ℝ E]

/-- The disjoint complement $S^d$ bundled as a `Submodule ℝ E`. -/
def disjointComplementSubmodule (S : Set E) : Submodule ℝ E where
  carrier := disjointComplement S
  zero_mem' y _ := disjoint_zero_left y
  add_mem' ha hb y hy := disjoint_add_left (ha y hy) (hb y hy)
  smul_mem' r _ hx y hy := disjoint_smul_left r (hx y hy)

lemma disjointComplementSubmodule_def (S : Set E) :
    (disjointComplementSubmodule S : Set E) = disjointComplement S := rfl

@[simp, grind =] lemma mem_disjointComplementSubmodule_iff {S : Set E} {x : E} :
    x ∈ disjointComplementSubmodule S ↔ ∀ y ∈ S, Disjoint x y := Iff.rfl

@[simp] lemma coe_disjointComplementSubmodule (S : Set E) :
    (disjointComplementSubmodule S : Set E) = disjointComplement S := rfl

/-- In every Riesz space, the disjoint complement $S^d$ of any subset `S` is a band. -/
theorem isBand_disjointComplementSubmodule (S : Set E) :
    IsBand (disjointComplementSubmodule S) := by
  refine ⟨fun _ _ hxy hy z hz ↦ disjoint_of_abs_le_left hxy (hy z hz), fun A x hA hx ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · rw [eq_zero_of_isLUB_empty hx]; exact (disjointComplementSubmodule S).zero_mem
  · intro z hz
    have hpos : Disjoint x⁺ z := by
      let _ : DistribLattice E := AddGroup.toDistribLattice E
      rw [disjoint_iff, abs_of_nonneg (posPart_nonneg x), posPart_def, inf_sup_right,
        inf_eq_left.mpr (abs_nonneg z)]
      have hle0 : x ⊓ |z| ≤ 0 := (isLUB_image_inf_right hx |z|).2 <| by
        rintro _ ⟨a, ha, rfl⟩
        exact (inf_le_inf_right |z| (le_abs_self a)).trans_eq (hA a ha z hz)
      exact sup_eq_right.mpr hle0
    have hneg : Disjoint x⁻ z := disjoint_of_abs_le_left
      (by rw [abs_of_nonneg (negPart_nonneg x)]
          exact (sup_le_sup_right (neg_le_neg (hx.1 ha₀)) 0).trans
            (sup_le (neg_le_abs a₀) (abs_nonneg a₀))) (hA a₀ ha₀ z hz)
    rw [← posPart_sub_negPart x, sub_eq_add_neg]
    exact disjoint_add_left hpos (disjoint_neg_left.mpr hneg)

/-- **Bipolar Band Theorem**: in an Archimedean real vector lattice, the band generated by any
subset `S` equals its double disjoint complement $S^{dd}$. -/
theorem bandSpan_eq_doubleDisjointComplement [IsArchimedeanLatticeGroup E] (S : Set E) :
    bandSpan S = disjointComplementSubmodule (disjointComplement S) := by
  set B := bandSpan S; set D := disjointComplementSubmodule (disjointComplement S)
  have hB : IsBand B := isBand_bandSpan S
  have hD : IsBand D := isBand_disjointComplementSubmodule (disjointComplement S)
  refine le_antisymm
    ((bandSpan_le_iff hD).mpr (subset_disjointComplement_disjointComplement S)) ?_
  have hnonneg : ∀ x : E, 0 ≤ x → x ∈ D → x ∈ B := fun x hx0 hxD ↦ by
    let A : Set E := {b : E | b ∈ B ∧ 0 ≤ b ∧ b ≤ x}
    refine hB.lub_mem (S := A) (fun _ hb ↦ hb.1) ⟨fun _ hb ↦ hb.2.2, fun y hy ↦ ?_⟩
    set w := x - (x ⊓ y); have hw0 : 0 ≤ w := sub_nonneg.mpr inf_le_left
    have hwD : w ∈ D := hD.isOrderIdeal.mem_of_nonneg_of_le hw0
      (sub_le_self x (le_inf hx0 (hy ⟨B.zero_mem, le_rfl, hx0⟩))) hxD
    have hwSd : w ∈ disjointComplement S := fun s hs ↦ by
      set z := w ⊓ |s|; have hz0 : 0 ≤ z := le_inf hw0 (abs_nonneg s)
      have hzB : z ∈ B := hB.isOrderIdeal.mem_of_nonneg_of_le hz0 inf_le_right
        (hB.isOrderIdeal.abs_mem (subset_bandSpan S hs))
      have hnsmul : ∀ n : ℕ, n • z ≤ x := fun n ↦ by
        induction n with
        | zero => simpa using hx0
        | succ k ih =>
          have hkA : k • z ∈ A := ⟨B.nsmul_mem hzB k, nsmul_nonneg hz0 k, ih⟩
          calc (k + 1) • z = k • z + z := succ_nsmul z k
            _ ≤ (x ⊓ y) + w := add_le_add (le_inf ih (hy hkA)) inf_le_left
            _ = x := add_sub_cancel (x ⊓ y) x
      have hz_eq : z = 0 := IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hz0 hx0 hnsmul
      rwa [disjoint_iff, abs_of_nonneg hw0]
    exact (sub_eq_zero.mp (disjoint_self_iff.mp (hwD w hwSd))).le.trans inf_le_right
  intro x hxD; rw [← posPart_sub_negPart x]
  exact B.sub_mem (hnonneg x⁺ (posPart_nonneg x) (hD.isOrderIdeal.posPart_mem hxD))
    (hnonneg x⁻ (negPart_nonneg x) (hD.isOrderIdeal.negPart_mem hxD))

/-- In an Archimedean real vector lattice, the principal band generated by `x` equals `{x}^{dd}`. -/
theorem principalBand_eq_doubleDisjointComplement [IsArchimedeanLatticeGroup E] (x : E) :
    principalBand x = disjointComplementSubmodule (disjointComplement {x}) :=
  bandSpan_eq_doubleDisjointComplement {x}

/-- In an Archimedean real vector lattice, a subspace `B` is a band if and only if `B = B^{dd}`. -/
theorem isBand_iff_eq_doubleDisjointComplement [IsArchimedeanLatticeGroup E]
    {B : Submodule ℝ E} :
    IsBand B ↔ B = disjointComplementSubmodule (disjointComplement (B : Set E)) :=
  ⟨fun hB ↦ (bandSpan_eq_self hB).symm.trans (bandSpan_eq_doubleDisjointComplement (B : Set E)),
    fun h ↦ h ▸ isBand_disjointComplementSubmodule (disjointComplement (B : Set E))⟩

/-- Any subspace `B` such that every nonnegative element splits into `B + B^d` is automatically a
band and hence a projection band. -/
theorem isProjectionBand_of_decomp_nonneg {B : Submodule ℝ E}
    (hdecomp : ∀ x : E, 0 ≤ x → ∃ b ∈ B, ∃ c ∈ disjointComplement (B : Set E), x = b + c) :
    IsProjectionBand B := by
  have hall : ∀ x : E, ∃ b ∈ B, ∃ c ∈ disjointComplement (B : Set E), x = b + c := fun x ↦ by
    obtain ⟨b₁, hb₁, c₁, hc₁, hx₁⟩ := hdecomp x⁺ (posPart_nonneg x)
    obtain ⟨b₂, hb₂, c₂, hc₂, hx₂⟩ := hdecomp x⁻ (negPart_nonneg x)
    exact ⟨b₁ - b₂, B.sub_mem hb₁ hb₂, c₁ - c₂,
      (disjointComplementSubmodule (B : Set E)).sub_mem hc₁ hc₂, by
        rw [← posPart_sub_negPart x, hx₁, hx₂]; abel⟩
  have hBeq : B = disjointComplementSubmodule (disjointComplement (B : Set E)) := by
    refine le_antisymm (subset_disjointComplement_disjointComplement (B : Set E)) fun x hx ↦ ?_
    obtain ⟨b, hb, c, hc, rfl⟩ := hall x
    have hcDD : c ∈ disjointComplementSubmodule (disjointComplement (B : Set E)) := by
      simpa using (disjointComplementSubmodule (disjointComplement (B : Set E))).sub_mem hx
        (subset_disjointComplement_disjointComplement (B : Set E) hb)
    simpa [disjoint_self_iff.mp (hcDD c hc)] using hb
  exact ⟨hBeq ▸ isBand_disjointComplementSubmodule (disjointComplement (B : Set E)), hall⟩

/-- An order ideal `I` is a projection band whenever for every `x ≥ 0`, the set
`{y ∈ I | 0 ≤ y ≤ x}` has a supremum in `I`. -/
theorem isProjectionBand_of_isOrderIdeal {I : Submodule ℝ E} (hI : IsOrderIdeal I)
    (hlub : ∀ x : E, 0 ≤ x → ∃ b ∈ I, IsLUB {y : E | y ∈ I ∧ 0 ≤ y ∧ y ≤ x} b) :
    IsProjectionBand I := by
  refine isProjectionBand_of_decomp_nonneg fun x hx0 ↦ ?_
  obtain ⟨b, hbI, hblub⟩ := hlub x hx0
  have hb0 : 0 ≤ b := hblub.1 ⟨I.zero_mem, le_rfl, hx0⟩
  have hbx : b ≤ x := hblub.2 fun _ (hy : _ ∈ I ∧ _ ∧ _) ↦ hy.2.2
  refine ⟨b, hbI, x - b, fun u hu ↦ ?_, (add_sub_cancel b x).symm⟩
  have hxb0 : 0 ≤ x - b := sub_nonneg.mpr hbx
  set z := (x - b) ⊓ |u|; have hz0 : 0 ≤ z := le_inf hxb0 (abs_nonneg u)
  have hbz : b + z ≤ b := hblub.1 ⟨I.add_mem hbI
      (hI.mem_of_nonneg_of_le hz0 inf_le_right (hI.abs_mem hu)),
    add_nonneg hb0 hz0, (add_le_add_right inf_le_left b).trans_eq (add_sub_cancel b x)⟩
  rw [disjoint_iff, abs_of_nonneg hxb0]
  exact le_antisymm (by simpa using sub_le_sub_left hbz b) hz0

/-- The disjoint complement of a projection band is again a projection band. -/
theorem isProjectionBand_disjointComplementSubmodule {B : Submodule ℝ E}
    (hB : IsProjectionBand B) : IsProjectionBand (disjointComplementSubmodule (B : Set E)) := by
  refine ⟨isBand_disjointComplementSubmodule (B : Set E), fun x ↦ ?_⟩
  obtain ⟨b, hb, c, hc, hx⟩ := hB.2 x
  exact ⟨c, hc, b, subset_disjointComplement_disjointComplement (B : Set E) hb,
    by rw [add_comm, hx]⟩

/-- The canonical band projection `P_B : E →ₗ[ℝ] E` onto a projection band `B`. -/
noncomputable def bandProj (B : Submodule ℝ E) (hB : IsProjectionBand B) : E →ₗ[ℝ] E where
  toFun x := (hB.2 x).choose
  map_add' x y := by
    set bx := (hB.2 x).choose; set by_ := (hB.2 y).choose; set bxy := (hB.2 (x + y)).choose
    obtain ⟨hbx, cx, hcx, hx_eq⟩ := (hB.2 x).choose_spec
    obtain ⟨hby, cy, hcy, hy_eq⟩ := (hB.2 y).choose_spec
    obtain ⟨hbxy, cxy, hcxy, hxy_eq⟩ := (hB.2 (x + y)).choose_spec
    refine (eq_of_decomp_disjointComplement hbxy (B.add_mem hbx hby) hcxy
      ((disjointComplementSubmodule (B : Set E)).add_mem hcx hcy) ?_).1
    calc bxy + cxy = x + y := hxy_eq.symm
      _ = (bx + cx) + (by_ + cy) := by rw [hx_eq, hy_eq]
      _ = (bx + by_) + (cx + cy) := by abel
  map_smul' r x := by
    set bx := (hB.2 x).choose; set brx := (hB.2 (r • x)).choose
    obtain ⟨hbx, cx, hcx, hx_eq⟩ := (hB.2 x).choose_spec
    obtain ⟨hbrx, crx, hcrx, hrx_eq⟩ := (hB.2 (r • x)).choose_spec
    refine (eq_of_decomp_disjointComplement hbrx (B.smul_mem r hbx) hcrx
      ((disjointComplementSubmodule (B : Set E)).smul_mem r hcx) ?_).1
    calc brx + crx = r • x := hrx_eq.symm
      _ = r • (bx + cx) := by rw [hx_eq]
      _ = r • bx + r • cx := smul_add r bx cx

/-- Every value of `bandProj B hB` lies in `B`. -/
theorem bandProj_mem (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    bandProj B hB x ∈ B := (hB.2 x).choose_spec.1

/-- For every `x : E`, `x - bandProj B hB x` lies in `B^d`. -/
theorem sub_bandProj_mem_disjointComplement (B : Submodule ℝ E) (hB : IsProjectionBand B)
    (x : E) : x - bandProj B hB x ∈ disjointComplement (B : Set E) := by
  set b := (hB.2 x).choose; obtain ⟨_, c, hc, hxeq⟩ := (hB.2 x).choose_spec
  exact (show x - b = c by rw [hxeq, add_sub_cancel_left]) ▸ hc

/-- Formula for `bandProj B hB x` from any decomposition `x = b + c` (`b ∈ B`, `c ∈ B^d`). -/
theorem bandProj_eq_of_decomp {B : Submodule ℝ E} (hB : IsProjectionBand B) {x b c : E}
    (hb : b ∈ B) (hc : c ∈ disjointComplement (B : Set E)) (heq : x = b + c) :
    bandProj B hB x = b :=
  (eq_of_decomp_disjointComplement (bandProj_mem B hB x) hb
    (sub_bandProj_mem_disjointComplement B hB x) hc (by rw [add_sub_cancel, heq])).1

/-- Idempotence of a band projection: `P_B (P_B x) = P_B x`. -/
@[simp] theorem bandProj_idem (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    bandProj B hB (bandProj B hB x) = bandProj B hB x :=
  bandProj_eq_of_decomp hB (bandProj_mem B hB x) (fun y _ ↦ disjoint_zero_left y) (add_zero _).symm

/-- Band projections preserve nonnegativity: `0 ≤ x → 0 ≤ P_B x`. -/
theorem bandProj_nonneg (B : Submodule ℝ E) (hB : IsProjectionBand B) {x : E} (hx : 0 ≤ x) :
    0 ≤ bandProj B hB x :=
  (nonneg_of_decomp_disjointComplement hx (bandProj_mem B hB x)
    (sub_bandProj_mem_disjointComplement B hB x) (add_sub_cancel _ _).symm).1

/-- On nonnegative elements, a band projection is dominated by the identity: `0 ≤ x → P_B x ≤ x`. -/
theorem bandProj_le (B : Submodule ℝ E) (hB : IsProjectionBand B) {x : E} (hx : 0 ≤ x) :
    bandProj B hB x ≤ x :=
  sub_nonneg.mp (nonneg_of_decomp_disjointComplement hx (bandProj_mem B hB x)
    (sub_bandProj_mem_disjointComplement B hB x) (add_sub_cancel _ _).symm).2

/-- Band projections are monotone linear operators. -/
theorem bandProj_mono (B : Submodule ℝ E) (hB : IsProjectionBand B) {x y : E} (hxy : x ≤ y) :
    bandProj B hB x ≤ bandProj B hB y := by
  have h := bandProj_nonneg B hB (sub_nonneg.mpr hxy); rwa [map_sub, sub_nonneg] at h

/-- For every `x : E`, `bandProj B hB x` is a fragment of `x`. -/
theorem isFragment_bandProj (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    IsFragment (bandProj B hB x) x :=
  (sub_bandProj_mem_disjointComplement B hB x (bandProj B hB x) (bandProj_mem B hB x)).symm

/-- Band projections preserve disjointness. -/
theorem Disjoint.map_bandProj {B : Submodule ℝ E} (hB : IsProjectionBand B) {x y : E}
    (h : Disjoint x y) : Disjoint (bandProj B hB x) (bandProj B hB y) :=
  disjoint_of_abs_le_right (isFragment_bandProj B hB y).abs_le
    (disjoint_of_abs_le_left (isFragment_bandProj B hB x).abs_le h)

/-- Band projections commute with positive parts. -/
theorem bandProj_posPart (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    bandProj B hB x⁺ = (bandProj B hB x)⁺ :=
  eq_posPart_of_inf_eq_zero_of_eq_sub
    ((disjoint_iff_of_nonneg (bandProj_nonneg B hB (posPart_nonneg x))
      (bandProj_nonneg B hB (negPart_nonneg x))).mp ((disjoint_posPart_negPart x).map_bandProj hB))
    (by rw [← map_sub, posPart_sub_negPart])

/-- Band projections commute with moduli: `|P_B x| = P_B |x|`. -/
theorem bandProj_abs (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    |bandProj B hB x| = bandProj B hB |x| := by
  have hneg : bandProj B hB x⁻ = (bandProj B hB x)⁻ := by
    rw [← posPart_neg, bandProj_posPart, map_neg, posPart_neg]
  rw [← posPart_add_negPart, ← bandProj_posPart, ← hneg, ← map_add, posPart_add_negPart]

/-- Fixed-point characterization of a band projection: `P_B x = x ↔ x ∈ B`. -/
theorem bandProj_eq_self_iff {B : Submodule ℝ E} (hB : IsProjectionBand B) {x : E} :
    bandProj B hB x = x ↔ x ∈ B :=
  ⟨fun h ↦ h ▸ bandProj_mem B hB x,
    fun hx ↦ bandProj_eq_of_decomp hB hx (fun y _ ↦ disjoint_zero_left y) (add_zero x).symm⟩

/-- Kernel characterization of a band projection: `P_B x = 0 ↔ x ∈ B^d`. -/
theorem bandProj_eq_zero_iff {B : Submodule ℝ E} (hB : IsProjectionBand B) {x : E} :
    bandProj B hB x = 0 ↔ x ∈ disjointComplement (B : Set E) :=
  ⟨fun h ↦ by simpa [h] using sub_bandProj_mem_disjointComplement B hB x,
    fun hx ↦ bandProj_eq_of_decomp hB B.zero_mem hx (zero_add x).symm⟩

/-- Complementary band projections sum to the identity: `P_B x + P_{B^d} x = x`. -/
theorem bandProj_add_compl (B : Submodule ℝ E) (hB : IsProjectionBand B) (x : E) :
    bandProj B hB x +
      bandProj (disjointComplementSubmodule (B : Set E))
        (isProjectionBand_disjointComplementSubmodule hB) x = x := by
  have hcompl :
      bandProj (disjointComplementSubmodule (B : Set E))
        (isProjectionBand_disjointComplementSubmodule hB) x = x - bandProj B hB x :=
    bandProj_eq_of_decomp (isProjectionBand_disjointComplementSubmodule hB)
      (sub_bandProj_mem_disjointComplement B hB x)
      (subset_disjointComplement_disjointComplement (B : Set E) (bandProj_mem B hB x)) (by abel)
  rw [hcompl, add_sub_cancel]

end RealVectorLattice
end OrderedIdealAPI
end OrderIdealsAndBands

/-! ### Section 2: Archimedean Atoms, Principal Projection Property, and Cofinal Bands -/

section AtomsAndProjectionProperties

/-! #### Atoms in Archimedean Riesz Spaces -/

section ArchimedeanAtoms
variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]

private lemma span_singleton_eq_span_abs {u : E} (hu : IsAtom u) :
    Submodule.span ℝ {u} = Submodule.span ℝ {|u|} := by
  rcases hu.pos_or_neg with hpos | hneg
  · rw [abs_of_pos hpos]
  · rw [abs_of_neg hneg]
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · simpa using Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton (-u)))
    · exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton u))

variable [PosSMulMono ℝ E]

private lemma smul_le_smul_of_nonneg_right' {r s : ℝ} {u : E} (hrs : r ≤ s) (hu : 0 ≤ u) :
    r • u ≤ s • u := by
  have h := smul_nonneg (sub_nonneg.mpr hrs) hu; rwa [sub_smul, sub_nonneg] at h

/-- In an Archimedean real vector lattice, every element `0 ≤ x ≤ u` below a nonnegative atom `u`
is a scalar multiple `r • u` with `0 ≤ r ≤ 1`. -/
theorem eq_smul_of_nonneg_le_of_isAtom [IsArchimedeanLatticeGroup E] {u x : E}
    (hu : IsAtom u) (hu0 : 0 ≤ u) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x = r • u := by
  let S : Set ℝ := {t : ℝ | t • u ≤ x}
  have h0S : (0 : ℝ) ∈ S := by simp [S, hx0]
  have h1ub : (1 : ℝ) ∈ upperBounds S := fun t ht ↦ by
    by_contra hlt; push Not at hlt; have hpos : 0 < t - 1 := sub_pos.mpr hlt
    have hzero : (t - 1) • u = 0 := le_antisymm
      (by rw [sub_smul, one_smul, sub_nonpos]; exact ht.trans hxu) (smul_nonneg hpos.le hu0)
    exact hu.1 ((smul_eq_zero.mp hzero).resolve_left hpos.ne')
  have hbdd : BddAbove S := ⟨1, h1ub⟩; set r := sSup S
  have hdich : ∀ t : ℝ, t • u ≤ x ∨ x ≤ t • u := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl ((smul_le_smul_of_nonneg_right' ht hu0).trans (by simpa using hx0))
    · set a := (x - t • u)⁺; set b := (x - t • u)⁻
      have ha_le : a ≤ |u| := by
        rw [abs_of_nonneg hu0]; exact sup_le ((sub_le_self x (smul_nonneg ht.le hu0)).trans hxu) hu0
      have hb_le : t⁻¹ • b ≤ |u| := by
        rw [abs_of_nonneg hu0]
        have hb_tu : b ≤ t • u :=
          sup_le (by rw [neg_sub]; exact sub_le_self (t • u) hx0) (smul_nonneg ht.le hu0)
        simpa [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left hb_tu (inv_nonneg.mpr ht.le)
      rcases hu.2 (posPart_nonneg _) ha_le
          (smul_nonneg (inv_nonneg.mpr ht.le) (negPart_nonneg _)) hb_le
          (disjoint_smul_right t⁻¹ (disjoint_posPart_negPart (x - t • u))) with ha0 | hb0
      · exact Or.inr (sub_nonpos.mp (posPart_eq_zero.mp ha0))
      · exact Or.inl (sub_nonneg.mp (negPart_eq_zero.mp
          ((smul_eq_zero.mp hb0).resolve_left (inv_ne_zero ht.ne'))))
  refine ⟨r, le_csSup hbdd h0S, csSup_le ⟨0, h0S⟩ h1ub,
    IsArchimedeanLatticeGroup.eq_of_abs_le_forall_pos_smul hu0 fun ε hε ↦ ?_⟩
  have hupper : x ≤ (r + ε) • u :=
    (hdich (r + ε)).resolve_left fun hmem ↦ (lt_add_of_pos_right r hε).not_ge (le_csSup hbdd hmem)
  obtain ⟨t, htS, hrt⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self r hε)
  have hlower : (r - ε) • u ≤ x := (smul_le_smul_of_nonneg_right' hrt.le hu0).trans htS
  refine sup_le (by rw [add_smul] at hupper; exact sub_le_iff_le_add'.mpr hupper) ?_
  rw [neg_sub]; rw [sub_smul] at hlower; exact sub_le_comm.mp hlower

/-- In an Archimedean real vector lattice, the symmetric order interval `[-u, u]` of a nonnegative
atom `u` equals `{r • u | r ∈ [-1, 1]}`. -/
theorem Icc_neg_self_of_isAtom [IsArchimedeanLatticeGroup E] {u : E}
    (hu : IsAtom u) (hu0 : 0 ≤ u) :
    Set.Icc (-u) u = (· • u) '' Set.Icc (-1 : ℝ) 1 := by
  refine Set.Subset.antisymm (fun x ⟨hlo, hhi⟩ ↦ ?_) ?_
  · have hy0 : 0 ≤ (1 / 2 : ℝ) • (x + u) :=
      smul_nonneg (by norm_num) (neg_le_iff_add_nonneg.mp hlo)
    have hyu : (1 / 2 : ℝ) • (x + u) ≤ u := by
      have hsum : x + u ≤ (2 : ℝ) • u := by rw [two_smul]; exact add_le_add_left hhi u
      simpa [smul_smul] using smul_le_smul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
    obtain ⟨t, ht0, ht1, ht_eq⟩ := eq_smul_of_nonneg_le_of_isAtom hu hu0 hy0 hyu
    refine ⟨2 * t - 1, ⟨by linarith, by linarith⟩, ?_⟩
    have h2 : x + u = (2 * t) • u := by simpa [smul_smul] using congrArg ((2 : ℝ) • ·) ht_eq
    dsimp only; rw [sub_smul, one_smul, ← h2, add_sub_cancel_right]
  · rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
    exact ⟨by simpa using smul_le_smul_of_nonneg_right' hr1 hu0,
      by simpa using smul_le_smul_of_nonneg_right' hr2 hu0⟩

/-- In an Archimedean real vector lattice, the line `ℝ • u` spanned by an atom `u` is an order
ideal. -/
theorem isOrderIdeal_span_of_isAtom [IsArchimedeanLatticeGroup E] {u : E} (hu : IsAtom u) :
    IsOrderIdeal (Submodule.span ℝ {u}) := by
  rw [span_singleton_eq_span_abs hu]; intro x y hxy hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_smul, abs_zero] at hxy
    rw [abs_eq_zero'.mp (le_antisymm hxy (abs_nonneg x))]; exact Submodule.zero_mem _
  · have hpos : 0 < |r| := abs_pos.mpr hr
    have hle : |(|r|⁻¹ • x)| ≤ |u| := by
      rw [abs_smul, abs_of_pos (inv_pos.mpr hpos)]
      have h := smul_le_smul_of_nonneg_left hxy (inv_nonneg.mpr hpos.le)
      rwa [abs_smul, abs_abs, inv_smul_smul₀ hpos.ne'] at h
    have hIcc : |r|⁻¹ • x ∈ Set.Icc (-|u|) |u| :=
      ⟨neg_le.mp ((neg_le_abs _).trans hle), (le_abs_self _).trans hle⟩
    rw [Icc_neg_self_of_isAtom hu.abs (abs_nonneg u)] at hIcc
    obtain ⟨s, _, hs⟩ := hIcc
    exact Submodule.mem_span_singleton.mpr
      ⟨|r| * s, by simpa [smul_smul, mul_inv_cancel₀ hpos.ne'] using congrArg (|r| • ·) hs⟩

/-- In an Archimedean real vector lattice, the span `ℝ • u` of an atom `u` is a projection band. -/
theorem isProjectionBand_span_of_isAtom [IsArchimedeanLatticeGroup E] {u : E} (hu : IsAtom u) :
    IsProjectionBand (Submodule.span ℝ {u}) := by
  rw [span_singleton_eq_span_abs hu]; refine isProjectionBand_of_decomp_nonneg fun x hx0 ↦ ?_
  set v := |u|; have hv : IsAtom v := hu.abs; have hv0 : 0 ≤ v := abs_nonneg u
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • v ≤ x}; have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa⟩
  have hbdd : BddAbove T := by
    by_contra hnb
    have hnsmul : ∀ n : ℕ, n • v ≤ x := fun n ↦ by
      have hnotub : (n : ℝ) ∉ upperBounds T := fun hub ↦ hnb ⟨n, hub⟩
      simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
      obtain ⟨t, htT, hnt⟩ := hnotub
      have h1 : (n : ℝ) • v ≤ t • v := smul_le_smul_of_nonneg_right' hnt.le hv0
      rw [Nat.cast_smul_eq_nsmul] at h1; exact h1.trans htT.2
    exact hv.1 (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hv0 hx0 hnsmul)
  set r := sSup T; have hr0 : 0 ≤ r := le_csSup hbdd h0T
  have hrv : r • v ≤ x := IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul hv0 fun ε hε ↦ by
    obtain ⟨t, htT, hrt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (sub_lt_self r hε)
    have h1 : (r - ε) • v ≤ x := (smul_le_smul_of_nonneg_right' hrt.le hv0).trans htT.2
    rw [sub_smul] at h1; exact sub_le_iff_le_add.mp h1
  set c := x - r • v; have hc0 : 0 ≤ c := sub_nonneg.mpr hrv
  have hdisj : Disjoint c v := by
    obtain ⟨s, hs0, _, hs_eq⟩ :=
      eq_smul_of_nonneg_le_of_isAtom hv hv0 (le_inf hc0 hv0) inf_le_right
    have hrsT : r + s ∈ T := ⟨add_nonneg hr0 hs0, by
      rw [add_smul, ← hs_eq]; exact add_le_of_le_sub_left inf_le_left⟩
    have hs_zero : s = 0 := le_antisymm (by linarith [le_csSup hbdd hrsT]) hs0
    rw [disjoint_iff_of_nonneg hc0 hv0]; simpa [hs_zero] using hs_eq
  refine ⟨r • v, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩, c, fun y hy ↦ ?_,
    (add_sub_cancel _ _).symm⟩
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact disjoint_smul_right α hdisj

/-- In an Archimedean real vector lattice, the principal band generated by an atom `u` equals its
one-dimensional linear span `ℝ • u`. -/
theorem principalBand_eq_span_of_isAtom [IsArchimedeanLatticeGroup E] {u : E} (hu : IsAtom u) :
    principalBand u = Submodule.span ℝ {u} :=
  le_antisymm
    ((principalBand_le_iff (isProjectionBand_span_of_isAtom hu).isBand).mpr
      (Submodule.subset_span (Set.mem_singleton u)))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_principalBand_self u)))

/-- In an Archimedean real vector lattice, the principal band generated by an atom is a projection
band. -/
theorem isProjectionBand_principalBand_of_isAtom [IsArchimedeanLatticeGroup E] {u : E}
    (hu : IsAtom u) : IsProjectionBand (principalBand u) :=
  (principalBand_eq_span_of_isAtom hu).symm ▸ isProjectionBand_span_of_isAtom hu
end ArchimedeanAtoms

/-! #### Principal Projection Property and Cofinal Projection Bands -/

private lemma exists_mem_ne_zero_of_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {B : Submodule ℝ E} (hBne : B ≠ ⊥) : ∃ x ∈ B, x ≠ 0 := by
  by_contra h; push Not at h
  exact hBne (le_antisymm (fun x hx ↦ (Submodule.mem_bot ℝ).mpr (h x hx)) bot_le)

section ProjectionProperties
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

variable (E) in
/-- A real vector lattice `E` has the *principal projection property* if every principal band
`principalBand x` is a projection band. -/
def HasPrincipalProjectionProperty : Prop := ∀ x : E, IsProjectionBand (principalBand x)

lemma hasPrincipalProjectionProperty_def :
    HasPrincipalProjectionProperty E ↔ ∀ x : E, IsProjectionBand (principalBand x) := Iff.rfl

@[simp, grind =] lemma hasPrincipalProjectionProperty_iff :
    HasPrincipalProjectionProperty E ↔ ∀ x : E, IsProjectionBand (principalBand x) := Iff.rfl

variable (E) in
/-- A real vector lattice `E` has a *cofinal family of projection bands* if every nonzero band
contains a nonzero projection band. -/
def HasCofinalProjectionBands : Prop :=
  ∀ ⦃B : Submodule ℝ E⦄, IsBand B → B ≠ ⊥ →
    ∃ D : Submodule ℝ E, IsProjectionBand D ∧ D ≠ ⊥ ∧ D ≤ B

lemma hasCofinalProjectionBands_def :
    HasCofinalProjectionBands E ↔
      ∀ ⦃B : Submodule ℝ E⦄, IsBand B → B ≠ ⊥ →
        ∃ D : Submodule ℝ E, IsProjectionBand D ∧ D ≠ ⊥ ∧ D ≤ B := Iff.rfl

@[simp, grind =] lemma hasCofinalProjectionBands_iff :
    HasCofinalProjectionBands E ↔
      ∀ ⦃B : Submodule ℝ E⦄, IsBand B → B ≠ ⊥ →
        ∃ D : Submodule ℝ E, IsProjectionBand D ∧ D ≠ ⊥ ∧ D ≤ B := Iff.rfl

/-- The principal projection property implies the existence of a cofinal family of projection
bands. -/
theorem HasPrincipalProjectionProperty.hasCofinalProjectionBands
    (hP : HasPrincipalProjectionProperty E) : HasCofinalProjectionBands E := by
  intro B hB hBne; obtain ⟨x, hxB, hx0⟩ := exists_mem_ne_zero_of_ne_bot hBne
  exact ⟨principalBand x, hP x, fun hbot ↦ hx0 ((Submodule.mem_bot ℝ).mp
    (hbot ▸ mem_principalBand_self x)), (principalBand_le_iff hB).mpr hxB⟩

/-- Every Archimedean atomic real vector lattice has a cofinal family of projection bands. -/
theorem IsAtomic.hasCofinalProjectionBands [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] (hA : IsAtomic E) : HasCofinalProjectionBands E := by
  intro B hB hBne; obtain ⟨x, hxB, hx0⟩ := exists_mem_ne_zero_of_ne_bot hBne
  obtain ⟨u, hu0, hux, huAtom⟩ :=
    hA |x| (lt_of_le_of_ne (abs_nonneg x) fun h ↦ hx0 (abs_eq_zero'.mp h.symm))
  exact ⟨principalBand u, isProjectionBand_principalBand_of_isAtom huAtom,
    fun hbot ↦ huAtom.1 ((Submodule.mem_bot ℝ).mp (hbot ▸ mem_principalBand_self u)),
    (principalBand_le_iff hB).mpr
      (hB.isOrderIdeal.mem_of_nonneg_of_le hu0.le hux (hB.isOrderIdeal.abs_mem hxB))⟩
end ProjectionProperties

section DedekindComplete
variable {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- **Riesz's Projection Theorem**: in a Dedekind complete (`ConditionallyCompleteLattice`) real
vector lattice, every band is a projection band. -/
theorem isProjectionBand_of_conditionallyCompleteLattice {B : Submodule ℝ E} (hB : IsBand B) :
    IsProjectionBand B := by
  refine isProjectionBand_of_isOrderIdeal hB.isOrderIdeal fun x hx0 ↦ ?_
  let A : Set E := {y : E | y ∈ B ∧ 0 ≤ y ∧ y ≤ x}
  have hblub : IsLUB A (sSup A) :=
    isLUB_csSup ⟨0, B.zero_mem, le_rfl, hx0⟩ ⟨x, fun _ (hy : _ ∈ B ∧ _ ∧ _) ↦ hy.2.2⟩
  exact ⟨sSup A, hB.lub_mem (fun _ (hy : _ ∈ B ∧ _ ∧ _) ↦ hy.1) hblub, hblub⟩

variable (E) in
/-- Every Dedekind complete (`ConditionallyCompleteLattice`) real vector lattice has the principal
projection property. -/
theorem hasPrincipalProjectionProperty_of_conditionallyCompleteLattice :
    HasPrincipalProjectionProperty E :=
  fun x ↦ isProjectionBand_of_conditionallyCompleteLattice (isBand_principalBand x)
end DedekindComplete
end AtomsAndProjectionProperties

/-! ### Section 3: Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma prod_abs_real (p : ℝ × ℝ) : |p| = (|p.1|, |p.2|) := rfl

private lemma min_abs_eq_zero_of_ne {a b : ℝ} (h : min |a| |b| = 0) (hb : b ≠ 0) : a = 0 :=
  (min_choice |a| |b|).elim (fun hm ↦ abs_eq_zero.mp (hm ▸ h))
    fun hm ↦ (hb (abs_eq_zero.mp (hm ▸ h))).elim

private lemma isAtom_pi_single {ι : Type*} [DecidableEq ι] (i₀ : ι) {c : ℝ} (hc : c ≠ 0) :
    IsAtom (fun i ↦ if i = i₀ then c else 0) := by
  let u : ι → ℝ := fun i ↦ if i = i₀ then c else 0
  refine ⟨fun h ↦ hc (by simpa [u] using congrFun h i₀), fun x y hx hxu hy hyu hxy ↦ ?_⟩
  have hx0 : ∀ i ≠ i₀, x i = 0 := fun i hi ↦ le_antisymm (by simpa [u, hi] using hxu i) (hx i)
  have hy0 : ∀ i ≠ i₀, y i = 0 := fun i hi ↦ le_antisymm (by simpa [u, hi] using hyu i) (hy i)
  have hinf : x i₀ ⊓ y i₀ = 0 := congrFun ((disjoint_iff_of_nonneg hx hy).mp hxy) i₀
  rcases min_choice (x i₀) (y i₀) with h | h
  · exact Or.inl (funext fun i ↦ if hi : i = i₀ then hi ▸ (h ▸ hinf) else hx0 i hi)
  · exact Or.inr (funext fun i ↦ if hi : i = i₀ then hi ▸ (h ▸ hinf) else hy0 i hi)

/-- Positive witness: `ℝ` has the principal projection property. -/
theorem hasPrincipalProjectionProperty_real : HasPrincipalProjectionProperty ℝ :=
  hasPrincipalProjectionProperty_of_conditionallyCompleteLattice ℝ

/-- Positive witness: `ℝ` has a cofinal family of projection bands. -/
theorem hasCofinalProjectionBands_real : HasCofinalProjectionBands ℝ :=
  hasPrincipalProjectionProperty_real.hasCofinalProjectionBands

/-- Positive witness: `Fin 2 → ℝ` has the principal projection property. -/
theorem hasPrincipalProjectionProperty_fin_two_real :
    HasPrincipalProjectionProperty (Fin 2 → ℝ) :=
  hasPrincipalProjectionProperty_of_conditionallyCompleteLattice (Fin 2 → ℝ)

/-- Positive witness: `ℝ × ℝ` has the principal projection property. -/
theorem hasPrincipalProjectionProperty_real_prod : HasPrincipalProjectionProperty (ℝ × ℝ) := by
  intro p; rw [principalBand_eq_doubleDisjointComplement p]
  refine isProjectionBand_of_decomp_nonneg fun x _ ↦ ?_
  let b : ℝ × ℝ := (if p.1 = 0 then 0 else x.1, if p.2 = 0 then 0 else x.2)
  let c : ℝ × ℝ := (if p.1 = 0 then x.1 else 0, if p.2 = 0 then x.2 else 0)
  refine ⟨b, fun y hy ↦ ?_, c, fun y hy ↦ (hy c fun z hz ↦ ?_).symm,
    Prod.ext (by dsimp [b, c]; split_ifs <;> simp) (by dsimp [b, c]; split_ifs <;> simp)⟩
  · have h := hy p (Set.mem_singleton p); rw [disjoint_iff, prod_abs_real, prod_abs_real] at h ⊢
    refine Prod.ext ?_ ?_
    · change min |(if p.1 = 0 then 0 else x.1)| |y.1| = 0
      split_ifs with h1 <;> [simp; simp [min_abs_eq_zero_of_ne (congrArg Prod.fst h) h1]]
    · change min |(if p.2 = 0 then 0 else x.2)| |y.2| = 0
      split_ifs with h2 <;> [simp; simp [min_abs_eq_zero_of_ne (congrArg Prod.snd h) h2]]
  · rw [Set.mem_singleton_iff.mp hz, disjoint_iff, prod_abs_real, prod_abs_real]
    refine Prod.ext ?_ ?_
    · change min |(if p.1 = 0 then x.1 else 0)| |p.1| = 0; split_ifs with h1 <;> simp [h1]
    · change min |(if p.2 = 0 then x.2 else 0)| |p.2| = 0; split_ifs with h2 <;> simp [h2]

/-- Positive witness: `ℝ × ℝ` has a cofinal family of projection bands. -/
theorem hasCofinalProjectionBands_real_prod : HasCofinalProjectionBands (ℝ × ℝ) :=
  hasPrincipalProjectionProperty_real_prod.hasCofinalProjectionBands

/-- Negative witness: the diagonal line `span {(1, 1)}` in `ℝ × ℝ` is not an order ideal. -/
theorem not_isOrderIdeal_span_one_one_real_prod :
    ¬ IsOrderIdeal (Submodule.span ℝ {((1, 1) : ℝ × ℝ)}) := fun hI ↦ by
  have hle : |((1, 0) : ℝ × ℝ)| ≤ |((1, 1) : ℝ × ℝ)| := by
    rw [prod_abs_real, prod_abs_real]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (hI hle (Submodule.subset_span (Set.mem_singleton _)))
  linarith [show r = 1 by simpa using congrArg Prod.fst hr,
    show r = 0 by simpa using congrArg Prod.snd hr]

/-- Positive witness: `Fin 2 → ℝ` is atomic. -/
theorem isAtomic_fin_two_real : IsAtomic (Fin 2 → ℝ) := fun f hf ↦ by
  have hex : ∃ i : Fin 2, 0 < f i := by
    by_contra h; push Not at h; exact hf.ne' (funext fun i ↦ le_antisymm (h i) (hf.le i))
  obtain ⟨i₀, hi₀⟩ := hex; have hatom := isAtom_pi_single i₀ hi₀.ne'
  exact ⟨_, lt_of_le_of_ne (fun i ↦ by dsimp only; split_ifs <;> [exact hi₀.le; exact le_rfl])
    hatom.1.symm, fun i ↦ by dsimp only; split_ifs with h <;> [exact h ▸ le_rfl; exact hf.le i],
    hatom⟩

/-- Separation witness: finitely supported sequences in `ℕ → ℝ` form an order ideal that is not a
band (and hence not a projection band). -/
theorem exists_isOrderIdeal_not_isBand :
    ∃ I : Submodule ℝ (ℕ → ℝ), IsOrderIdeal I ∧ ¬ IsBand I ∧ ¬ IsProjectionBand I := by
  let I : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f : ℕ → ℝ | {n : ℕ | f n ≠ 0}.Finite}, zero_mem' := by simp
      add_mem' := fun hf hg ↦ (hf.union hg).subset fun n hn ↦ by
        by_contra h; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (by simp [h.1, h.2])
      smul_mem' := fun _ _ hf ↦ hf.subset fun _ hn hfn ↦ hn (by simp [hfn]) }
  have hI : IsOrderIdeal I := fun f _ hfg hg ↦ hg.subset fun n hfn hgn ↦
    hfn (abs_eq_zero.mp (le_antisymm (by simpa [hgn] using hfg n) (abs_nonneg (f n))))
  have hnotB : ¬ IsBand I := fun hB ↦ by
    let S : Set (ℕ → ℝ) := {f : ℕ → ℝ | ∃ k : ℕ, f = fun n ↦ if n ≤ k then (1 : ℝ) else 0}
    have hSI : ∀ f ∈ S, f ∈ I := by
      rintro _ ⟨k, rfl⟩; exact (Set.finite_le_nat k).subset fun n hn ↦ by
        simp only [Set.mem_ofPred_eq] at hn ⊢; by_contra hlt; exact hn (by simp [hlt])
    have hlub : IsLUB S (fun _ : ℕ ↦ (1 : ℝ)) :=
      ⟨by rintro _ ⟨k, rfl⟩ n; dsimp only; split_ifs <;> norm_num,
        fun _ hw n ↦ by simpa using hw ⟨n, rfl⟩ n⟩
    exact (by simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) :
      ({n : ℕ | (1 : ℝ) ≠ 0}).Infinite) (hB.lub_mem hSI hlub)
  exact ⟨I, hI, hnotB, fun hP ↦ hnotB hP.isBand⟩

/-- Positive witness: the lexicographic real plane `ℝ ×ₗ ℝ` is atomic. -/
theorem isAtomic_realLexProd : IsAtomic (ℝ ×ₗ ℝ) :=
  fun x hx ↦ ⟨x, hx, le_rfl, isAtom_of_linearOrder hx.ne'⟩

/-- Separation witness (sharpness of Archimedeanness in `IsAtomic.hasCofinalProjectionBands`):
`ℝ ×ₗ ℝ` is atomic yet lacks a cofinal family of projection bands. -/
theorem not_hasCofinalProjectionBands_realLexProd : ¬ HasCofinalProjectionBands (ℝ ×ₗ ℝ) := by
  intro hC
  let B : Submodule ℝ (ℝ ×ₗ ℝ) :=
    { carrier := {p : ℝ ×ₗ ℝ | (ofLex p).1 = 0}, zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by change (ofLex a).1 + (ofLex b).1 = 0; rw [ha, hb, add_zero]
      smul_mem' := fun r a ha ↦ by change r * (ofLex a).1 = 0; rw [ha, mul_zero] }
  have hB : IsBand B := by
    refine ⟨fun x y hxy hy ↦ ?_, fun S x hS hx ↦ ?_⟩
    · have hyabs : (ofLex |y|).1 = 0 := (le_total 0 y).elim (fun h ↦ by rwa [abs_of_nonneg h])
        fun h ↦ by rw [abs_of_nonpos h]; change -(ofLex y).1 = 0; rw [hy, neg_zero]
      have hxabs : (ofLex |x|).1 = 0 := le_antisymm
        ((Prod.Lex.le_iff.mp hxy).elim (fun h ↦ (hyabs ▸ h).le) fun h ↦ (hyabs ▸ h.1).le)
        ((Prod.Lex.le_iff.mp (abs_nonneg x)).elim le_of_lt fun h ↦ h.1.le)
      exact (le_total 0 x).elim (fun h ↦ by rwa [abs_of_nonneg h] at hxabs)
        fun h ↦ neg_eq_zero.mp (by rwa [abs_of_nonpos h] at hxabs)
    · rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
      · exact congrArg (fun p : ℝ ×ₗ ℝ ↦ (ofLex p).1) (eq_zero_of_isLUB_empty hx)
      · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases Prod.Lex.le_iff.mp (hx.1 hs₀) with h | ⟨h, _⟩ <;> rw [hS s₀ hs₀] at h
          · exact lt_asymm h hlt
          · exact hlt.ne' h
        · let y : ℝ ×ₗ ℝ := toLex ((ofLex x).1, (ofLex x).2 - 1)
          have hxy : x ≤ y := hx.2 fun s hs ↦ Prod.Lex.le_iff.mpr (Or.inl (by
            have hs0 : (ofLex s).1 = 0 := hS s hs; dsimp only [y, ofLex_toLex]; linarith))
          rcases Prod.Lex.le_iff.mp hxy with h | ⟨_, h2⟩
          · exact lt_irrefl _ h
          · dsimp only [y, ofLex_toLex] at h2; linarith
  have hBne : B ≠ ⊥ := fun h ↦ by
    have hmem : toLex ((0 : ℝ), (1 : ℝ)) ∈ B := rfl
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg (fun p : ℝ ×ₗ ℝ ↦ (ofLex p).2) hmem)
  obtain ⟨D, hDproj, hDne, hDB⟩ := hC hB hBne
  obtain ⟨d, hdD, hd0⟩ := exists_mem_ne_zero_of_ne_bot hDne
  obtain ⟨b, hbD, c, hcD, hdecomp⟩ := hDproj.2 (toLex ((1 : ℝ), (0 : ℝ)))
  have hc0 : c = 0 := (min_choice |c| |d|).elim (fun h ↦ abs_eq_zero.mp (h ▸ hcD d hdD))
    fun h ↦ (hd0 (abs_eq_zero.mp (h ▸ hcD d hdD))).elim
  exact one_ne_zero (hDB ((show toLex ((1 : ℝ), (0 : ℝ)) = b by simpa [hc0] using hdecomp) ▸ hbD))

/-- Negative witness: `ℝ ×ₗ ℝ` does not have the principal projection property. -/
theorem not_hasPrincipalProjectionProperty_realLexProd :
    ¬ HasPrincipalProjectionProperty (ℝ ×ₗ ℝ) :=
  fun hP ↦ not_hasCofinalProjectionBands_realLexProd hP.hasCofinalProjectionBands

/-- Negative witness: there exists a nontrivial real vector lattice (`C(ℝ, ℝ)`) that is not
atomic. -/
theorem exists_nontrivial_not_isAtomic :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Lattice E) (_ : IsOrderedAddMonoid E)
      (_ : Module ℝ E) (_ : PosSMulMono ℝ E), Nontrivial E ∧ ¬ IsAtomic E := by
  refine ⟨C(ℝ, ℝ), inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun _ hr _ _ h x ↦ mul_le_mul_of_nonneg_left (h x) hr⟩,
    ⟨0, ContinuousMap.const ℝ (1 : ℝ), fun h ↦ zero_ne_one (DFunLike.congr_fun h (0 : ℝ))⟩,
    fun hA ↦ ?_⟩
  obtain ⟨u, hu0, _, huAtom⟩ := hA (ContinuousMap.const ℝ 1)
    (lt_of_le_of_ne (fun _ ↦ zero_le_one) fun h ↦ zero_ne_one (DFunLike.congr_fun h (0 : ℝ)))
  have hex : ∃ x₀ : ℝ, 0 < u x₀ := by
    by_contra h; push Not at h
    exact hu0.ne' (ContinuousMap.ext fun x ↦ le_antisymm (h x) (hu0.le x))
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp u.continuous.continuousAt (u x₀ / 2) (half_pos hx₀)
  let c : ℝ := u x₀ / (2 * δ); have hc0 : 0 ≤ c := div_nonneg hx₀.le (by positivity)
  let tent (a : ℝ) : C(ℝ, ℝ) := ⟨fun x ↦ c * max 0 (δ / 2 - |x - a|), by fun_prop⟩
  have htent0 (a : ℝ) : 0 ≤ tent a := fun _ ↦ mul_nonneg hc0 (le_max_left _ _)
  have htent_le (a : ℝ) (ha : |a - x₀| ≤ δ / 2) : tent a ≤ |u| := fun x ↦ by
    rw [abs_of_nonneg hu0.le]; change c * max 0 (δ / 2 - |x - a|) ≤ u x
    by_cases h : |x - a| < δ / 2
    · have hx : |x - x₀| < δ := by rw [abs_lt] at h ⊢; rw [abs_le] at ha; constructor <;> linarith
      have hdist : |u x - u x₀| < u x₀ / 2 := by simpa [Real.dist_eq] using hball hx
      have hmul : c * max 0 (δ / 2 - |x - a|) ≤ c * (δ / 2) :=
        mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith [abs_nonneg (x - a)])) hc0
      have hval : c * (δ / 2) = u x₀ / 4 := by dsimp only [c]; field_simp; ring
      linarith [(abs_lt.mp hdist).1]
    · rw [max_eq_left (by linarith [not_lt.mp h]), mul_zero]; exact hu0.le x
  have hdisj : Disjoint (tent (x₀ - δ / 2)) (tent (x₀ + δ / 2)) := by
    rw [disjoint_iff_of_nonneg (htent0 _) (htent0 _)]; ext x
    change min (c * max 0 (δ / 2 - |x - (x₀ - δ / 2)|))
      (c * max 0 (δ / 2 - |x - (x₀ + δ / 2)|)) = 0
    rcases le_total x x₀ with hle | hge
    · rw [max_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith :
          δ / 2 - |x - (x₀ + δ / 2)| ≤ 0), mul_zero,
        min_eq_right (mul_nonneg hc0 (le_max_left _ _))]
    · rw [max_eq_left (by rw [abs_of_nonneg (by linarith)]; linarith :
          δ / 2 - |x - (x₀ - δ / 2)| ≤ 0), mul_zero,
        min_eq_left (mul_nonneg hc0 (le_max_left _ _))]
  have ha1 : |(x₀ - δ / 2) - x₀| ≤ δ / 2 := by
    rw [show (x₀ - δ / 2) - x₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
  have ha2 : |(x₀ + δ / 2) - x₀| ≤ δ / 2 := by
    rw [show (x₀ + δ / 2) - x₀ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
  have hpos : 0 < c * (δ / 2) := mul_pos (div_pos hx₀ (by positivity)) (half_pos hδ)
  rcases huAtom.2 (htent0 _) (htent_le _ ha1) (htent0 _) (htent_le _ ha2) hdisj with h1 | h2
  · linarith [show c * (δ / 2) = 0 by
      simpa [tent, max_eq_right (half_pos hδ).le] using DFunLike.congr_fun h1 (x₀ - δ / 2)]
  · linarith [show c * (δ / 2) = 0 by
      simpa [tent, max_eq_right (half_pos hδ).le] using DFunLike.congr_fun h2 (x₀ + δ / 2)]

end Witnesses
end VectorLattice
