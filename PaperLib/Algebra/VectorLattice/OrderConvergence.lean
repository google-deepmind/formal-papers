/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.Archimedean

/-!
# Order Convergence, Archimedean Properties, and Order Continuity

This module unifies order convergence and order continuity in partially ordered abelian groups,
ordered vector spaces, and vector lattices (`PaperLib.Algebra.VectorLattice.Archimedean`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Downward-directed infimum convergence (`PaperLib.VectorLattice.TendstoDown`)**:
   `Antitone x ∧ IsGLB (Set.range x) a`, uniqueness, translation, product-net addition, scaling,
   and monotone cofinal reindexing.
2. **Generating cones, order units, and Archimedean vs almost Archimedean OVSs**:
   `isDirectedOrder_iff_sub_nonneg`, `exists_nonneg_neg_le_le`,
   `Order.isOrderUnit_iff_exists_real_nonneg`, `IsArchimedeanOVS`, `IsAlmostArchimedeanOVS`,
   infimum/downward/closed-cone criteria, `IsArchimedeanLatticeGroup` equivalence, and
   `ℝ`/`Prod`/`Pi` instances.
3. **Symmetric-bound order convergence and order continuity (`PaperLib.OrderedVectorSpace`)**:
   `OrderTendsto`, `IsOrderContinuous`, dominating-net equivalence, algebraic calculus, squeezing,
   eventual boundedness, Archimedean $n^{-1} u$ convergence, and Kelley lifting.
4. **Vector-lattice order convergence and strong order convergence (`PaperLib.VectorLattice`)**:
   `OrderTendsto`, `StrongOrderTendsto`, Abramovich–Sirotkin equivalence in Dedekind complete
   lattice-ordered groups, equivalence with `OrderedVectorSpace`, lattice ops (`⊔`, `⊓`, `|·|`),
   and order continuity.
5. **Separating almost Archimedean cone (`PaperLib.OrderedVectorSpace.almostArchCone`)**:
   `{(a, b) | 0 ≤ a ∧ 0 < b} ∪ {(0, 0)}` on `ℝ × ℝ`, almost Archimedean yet not Archimedean.

## Main definitions

- `PaperLib.VectorLattice.TendstoDown`, `PaperLib.VectorLattice.OrderTendsto`,
  `PaperLib.VectorLattice.StrongOrderTendsto`, `PaperLib.VectorLattice.IsOrderContinuous`
- `PaperLib.OrderedVectorSpace.IsArchimedeanOVS`,
  `PaperLib.OrderedVectorSpace.IsAlmostArchimedeanOVS`, `PaperLib.OrderedVectorSpace.OrderTendsto`,
  `PaperLib.OrderedVectorSpace.IsOrderContinuous`, `PaperLib.OrderedVectorSpace.almostArchCone`

## Main results

- `PaperLib.OrderedVectorSpace.isDirectedOrder_iff_sub_nonneg`,
  `PaperLib.OrderedVectorSpace.exists_nonneg_neg_le_le`,
  `PaperLib.Order.isOrderUnit_iff_exists_real_nonneg`
- `PaperLib.OrderedVectorSpace.isArchimedeanOVS_iff_isGLB_nat_inv_smul`,
  `PaperLib.OrderedVectorSpace.isArchimedeanOVS_iff_tendstoDown_nat_inv_smul`,
  `PaperLib.OrderedVectorSpace.isArchimedeanOVS_of_orderClosedTopology`,
  `PaperLib.OrderedVectorSpace.isAlmostArchimedeanOVS_iff_isArchimedeanLatticeGroup`,
  `PaperLib.OrderedVectorSpace.isArchimedeanOVS_iff_isArchimedeanLatticeGroup`
- `PaperLib.OrderedVectorSpace.orderTendsto_iff_exists_net`,
  `PaperLib.OrderedVectorSpace.OrderTendsto.unique`,
  `PaperLib.OrderedVectorSpace.OrderTendsto.squeeze_eventually`,
  `PaperLib.OrderedVectorSpace.IsOrderContinuous.orderTendsto`,
  `PaperLib.OrderedVectorSpace.IsOrderContinuous.tendstoDown_of_monotone`
- `PaperLib.VectorLattice.orderTendsto_iff_strongOrderTendsto`,
  `PaperLib.OrderedVectorSpace.orderTendsto_iff_vectorLattice`,
  `PaperLib.OrderedVectorSpace.isOrderContinuous_iff_vectorLattice`,
  `PaperLib.VectorLattice.OrderTendsto.sup`, `PaperLib.VectorLattice.OrderTendsto.inf`,
  `PaperLib.VectorLattice.OrderTendsto.abs`
- `PaperLib.OrderedVectorSpace.isAlmostArchimedeanOVS_almostArchCone`,
  `PaperLib.OrderedVectorSpace.not_isArchimedeanOVS_almostArchCone`,
  `PaperLib.OrderedVectorSpace.not_tendstoDown_of_pos_almostArchCone`,
  `PaperLib.OrderedVectorSpace.not_orderTendsto_zero_of_cofinal_ne_zero_almostArchCone`

## References

- Y. A. Abramovich and G. Sirotkin, *On Order Convergence of Nets*, Positivity **9** (2005),
  287–292 (`doi:10.1007/s11117-004-7543-x`).
- R. DeMarr, *Order convergence in linear topological spaces*, Pacific J. Math. **14** (1964),
  17–20 (`doi:10.2140/pjm.1964.14.17`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, Dordrecht, 2006
  (`doi:10.1007/978-1-4020-5008-4`).
- C. D. Aliprantis and R. Tourky, *Cones and Duality*, American Mathematical Society, Providence,
  RI, 2007 (`doi:10.1090/gsm/084`).
- A. Kalauch and O. van Gaans, *Pre-Riesz Spaces*, De Gruyter, Berlin, 2018
  (`doi:10.1515/9783110476293`).
- H. H. Schaefer, *Topological Vector Spaces*, Springer-Verlag, New York, 1971
  (`doi:10.1007/978-1-4684-9928-5`).
* Akbar Bahramnezhad, Kazem Haghnejad Azar, *Strongly order continuous operators on Riesz
  spaces*, arXiv:1712.04275 (2017) (source licensed under CC BY 4.0).

## Tags

ordered vector space, vector lattice, Riesz space, order convergence, strong order convergence,
order continuity, Archimedean, almost Archimedean
-/

public section

namespace PaperLib

private structure KelleyNetIndex.{u} {X : Type u} (S : Set X) (P : ↥S → X → Prop) : Type u where
  bound : ↥S
  val : X
  mem : P bound val

private lemma smul_le_smul_right_of_nonneg {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {r s : ℝ} {u : X}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u :=
  sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrs) hu)

/-! ### Downward-Directed Infimum Convergence -/

namespace VectorLattice

section TendstoDown

/-- A net `x : ι → E` decreases to `a` (`x_α ↓ a`) if it is antitone and `a` is the greatest lower
bound of its range. -/
@[expose] def TendstoDown {ι E : Type*} [Preorder ι] [Preorder E] (x : ι → E) (a : E) : Prop :=
  Antitone x ∧ IsGLB (Set.range x) a

/-- Unfolding characterization of `PaperLib.VectorLattice.TendstoDown`. -/
@[grind =]
lemma tendstoDown_iff {ι E : Type*} [Preorder ι] [Preorder E] {x : ι → E} {a : E} :
    TendstoDown x a ↔ Antitone x ∧ IsGLB (Set.range x) a := Iff.rfl

/-- A net decreasing to `a` is antitone. -/
lemma TendstoDown.antitone {ι E : Type*} [Preorder ι] [Preorder E] {x : ι → E} {a : E}
    (h : TendstoDown x a) : Antitone x := h.1

/-- A net decreasing to `a` has `a` as the greatest lower bound of its range. -/
lemma TendstoDown.isGLB {ι E : Type*} [Preorder ι] [Preorder E] {x : ι → E} {a : E}
    (h : TendstoDown x a) : IsGLB (Set.range x) a := h.2

/-- Every term of a net decreasing to `a` lies above `a`. -/
lemma TendstoDown.ge {ι E : Type*} [Preorder ι] [Preorder E] {x : ι → E} {a : E}
    (h : TendstoDown x a) (i : ι) : a ≤ x i := h.2.1 ⟨i, rfl⟩

/-- Every term of a net decreasing to `0` is nonnegative. -/
lemma TendstoDown.nonneg {ι E : Type*} [Preorder ι] [Preorder E] [Zero E] {x : ι → E}
    (h : TendstoDown x 0) (i : ι) : 0 ≤ x i := h.ge i

/-- The limit of a decreasing net is unique in a partial order. -/
theorem TendstoDown.unique {ι E : Type*} [Preorder ι] [PartialOrder E] {x : ι → E} {a b : E}
    (ha : TendstoDown x a) (hb : TendstoDown x b) : a = b := ha.2.unique hb.2

/-- Translation equivalence: `x_α ↓ a` if and only if `(x_α - a) ↓ 0`. -/
theorem TendstoDown.sub_self {ι E : Type*} [Preorder ι] [AddGroup E] [PartialOrder E]
    [AddRightMono E] {x : ι → E} {a : E} :
    TendstoDown x a ↔ TendstoDown (fun i ↦ x i - a) 0 := by
  have hrange : Set.range (fun i ↦ x i - a) = (· + (-a)) '' Set.range x := by
    rw [show (fun i ↦ x i - a) = (· + (-a)) ∘ x by funext i; exact sub_eq_add_neg _ _,
      Set.range_comp]
  have hanti : Antitone (fun i ↦ x i - a) ↔ Antitone x := by
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ sub_le_sub_right (h hij) a⟩
    have hsub := h hij
    rwa [sub_le_sub_iff_right] at hsub
  have hglb : IsGLB (Set.range (fun i ↦ x i - a)) 0 ↔ IsGLB (Set.range x) a := by
    rw [hrange]
    have h0 : a + (-a) = 0 := add_neg_cancel a
    simpa [h0] using (OrderIso.addRight (-a)).isGLB_image' (s := Set.range x) (x := a)
  exact and_congr hanti.symm hglb.symm

/-- Product-net addition: if `x_α ↓ a` and `y_β ↓ b`, then `(x_α + y_β)_{(α, β)} ↓ a + b`. -/
theorem TendstoDown.add {ι₁ ι₂ E : Type*} [Preorder ι₁] [Preorder ι₂]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    {x : ι₁ → E} {y : ι₂ → E} {a b : E}
    (hx : TendstoDown x a) (hy : TendstoDown y b) :
    TendstoDown (fun p : ι₁ × ι₂ ↦ x p.1 + y p.2) (a + b) := by
  refine ⟨fun p q hpq ↦ add_le_add (hx.1 hpq.1) (hy.1 hpq.2), ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact add_le_add (hx.ge p.1) (hy.ge p.2)
  · intro w hw
    have hwa : ∀ j : ι₂, w - a ≤ y j := fun j ↦ by
      have hwj : w - y j ≤ a := hx.2.2 fun _ ⟨i, hi⟩ ↦
        hi ▸ sub_le_iff_le_add.mpr (hw ⟨(i, j), rfl⟩)
      exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp hwj)
    exact sub_le_iff_le_add'.mp (hy.2.2 fun _ ⟨j, hj⟩ ↦ hj ▸ hwa j)

/-- Product-net addition at zero: if `x_α ↓ 0` and `y_β ↓ 0`, then `(x_α + y_β)_{(α, β)} ↓ 0`. -/
theorem TendstoDown.add_zero {ι₁ ι₂ E : Type*} [Preorder ι₁] [Preorder ι₂]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
    {x : ι₁ → E} {y : ι₂ → E} (hx : TendstoDown x 0) (hy : TendstoDown y 0) :
    TendstoDown (fun p : ι₁ × ι₂ ↦ x p.1 + y p.2) 0 := by
  simpa using hx.add hy

/-- Positive scaling preserves downward infimum convergence. -/
theorem TendstoDown.smul_of_pos {𝕜 ι E : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder ι] [AddCommGroup E] [PartialOrder E]
    [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : ι → E} {a : E} {c : 𝕜}
    (hx : TendstoDown x a) (hc : 0 < c) :
    TendstoDown (fun i ↦ c • x i) (c • a) := by
  refine ⟨fun i j hij ↦ smul_le_smul_of_nonneg_left (hx.1 hij) hc.le, ?_⟩
  rw [show (fun i ↦ c • x i) = (c • ·) ∘ x from rfl, Set.range_comp]
  exact _root_.VectorLattice.isGLB_image_smul_of_pos hc hx.2

/-- Nonnegative scaling preserves downward infimum convergence of nonempty nets. -/
theorem TendstoDown.smul_of_nonneg {𝕜 ι E : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder ι] [Nonempty ι] [AddCommGroup E] [PartialOrder E]
    [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : ι → E} {a : E} {c : 𝕜}
    (hx : TendstoDown x a) (hc : 0 ≤ c) :
    TendstoDown (fun i ↦ c • x i) (c • a) := by
  refine ⟨fun i j hij ↦ smul_le_smul_of_nonneg_left (hx.1 hij) hc, ?_⟩
  rw [show (fun i ↦ c • x i) = (c • ·) ∘ x from rfl, Set.range_comp]
  exact _root_.VectorLattice.isGLB_image_smul_of_nonneg hc (Set.range_nonempty x) hx.2

/-- Nonnegative scaling of a nonempty net decreasing to `0` decreases to `0`. -/
theorem TendstoDown.smul_zero_of_nonneg {𝕜 ι E : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder ι] [Nonempty ι] [AddCommGroup E] [PartialOrder E]
    [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : ι → E} {c : 𝕜}
    (hx : TendstoDown x 0) (hc : 0 ≤ c) :
    TendstoDown (fun i ↦ c • x i) 0 := by
  simpa using hx.smul_of_nonneg hc

/-- Reindexing a decreasing net along a monotone cofinal map preserves downward convergence. -/
theorem TendstoDown.comp_monotone_cofinal {ι ι' E : Type*} [Preorder ι] [Preorder ι'] [Preorder E]
    {x : ι → E} {a : E} {φ : ι' → ι} (hx : TendstoDown x a) (hφ : Monotone φ)
    (hcof : ∀ i : ι, ∃ j : ι', i ≤ φ j) :
    TendstoDown (x ∘ φ) a := by
  refine ⟨hx.1.comp_monotone hφ, fun _ ⟨j, hj⟩ ↦ hj ▸ hx.ge (φ j), fun w hw ↦ hx.2.2 ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hcof i
  exact (hw ⟨j, rfl⟩).trans (hx.1 hj)

end TendstoDown

end VectorLattice

/-! ### Generating Cones, Symmetric Absorption, Order Units, and Archimedean OVSs -/

namespace OrderedVectorSpace

section GeneratingAndUnits

/-- An ordered additive commutative group is directed if and only if its positive cone is
generating: every `x : X` writes as `x = y - z` with `0 ≤ y` and `0 ≤ z`. -/
theorem isDirectedOrder_iff_sub_nonneg {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] :
    IsDirectedOrder X ↔ ∀ x : X, ∃ y z : X, 0 ≤ y ∧ 0 ≤ z ∧ x = y - z := by
  refine ⟨fun _ x ↦ ?_, fun hgen ↦ ⟨fun a b ↦ ?_⟩⟩
  · obtain ⟨y, hyx, hy0⟩ := exists_ge_ge x 0
    exact ⟨y, y - x, hy0, sub_nonneg.mpr hyx, (sub_sub_cancel y x).symm⟩
  · obtain ⟨y, z, hy, hz, hab⟩ := hgen (a - b)
    refine ⟨b + y, ?_, le_add_of_nonneg_right hy⟩
    have hdiff : b + y - a = z := by
      calc b + y - a = y - (a - b) := by abel
        _ = y - (y - z) := by rw [hab]
        _ = z := by abel
    exact sub_nonneg.mp (hdiff ▸ hz)

/-- In a directed ordered additive commutative group, every `x : X` is absorbed symmetrically by
some nonnegative element `u ≥ 0`: `-u ≤ x ≤ u`. -/
theorem exists_nonneg_neg_le_le {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] [IsDirectedOrder X] (x : X) :
    ∃ u : X, 0 ≤ u ∧ -u ≤ x ∧ x ≤ u := by
  obtain ⟨y, z, hy, hz, rfl⟩ := isDirectedOrder_iff_sub_nonneg.mp ‹_› x
  refine ⟨y + z, add_nonneg hy hz, ?_, ?_⟩
  · rw [neg_add, sub_eq_add_neg]
    exact add_le_add (neg_le_self hy) le_rfl
  · exact (sub_le_self y hz).trans (le_add_of_nonneg_right hz)

end GeneratingAndUnits

end OrderedVectorSpace

/-- Real-scalar characterization of `Order.IsOrderUnit`: `u` is an order unit if and only if
`0 ≤ u` and every `x : X` satisfies `-(r • u) ≤ x ≤ r • u` for some real `r ≥ 0`. -/
theorem Order.isOrderUnit_iff_exists_real_nonneg {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {u : X} :
    _root_.Order.IsOrderUnit u ↔
      0 ≤ u ∧ ∀ x : X, ∃ r : ℝ, 0 ≤ r ∧ -(r • u) ≤ x ∧ x ≤ r • u := by
  rw [_root_.Order.isOrderUnit_iff]
  refine and_congr_right fun hu ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨n, hlo, hhi⟩ := h x
    refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_, ?_⟩
    · simpa [Nat.cast_smul_eq_nsmul] using hlo
    · simpa [Nat.cast_smul_eq_nsmul] using hhi
  · obtain ⟨r, _, hlo, hhi⟩ := h x
    have hle : r • u ≤ (Nat.ceil r : ℝ) • u :=
      smul_le_smul_right_of_nonneg (Nat.le_ceil r) hu
    refine ⟨Nat.ceil r, ?_, ?_⟩
    · simpa [Nat.cast_smul_eq_nsmul] using (neg_le_neg hle).trans hlo
    · simpa [Nat.cast_smul_eq_nsmul] using hhi.trans hle

namespace OrderedVectorSpace

section ArchimedeanDefs

/-- An ordered additive commutative group `X` is an *Archimedean OVS* if whenever `n • x ≤ y`
holds for all positive `n : ℕ`, one has `x ≤ 0`. -/
class IsArchimedeanOVS (X : Type*) [AddCommGroup X] [PartialOrder X] : Prop where
  /-- Infinitesimal upper bounds force nonpositivity. -/
  le_zero_of_forall_pos_nsmul_le : ∀ ⦃x y : X⦄, (∀ n : ℕ, 0 < n → n • x ≤ y) → x ≤ 0

/-- Unfolding characterization of `PaperLib.OrderedVectorSpace.IsArchimedeanOVS`. -/
@[grind =]
lemma isArchimedeanOVS_iff (X : Type*) [AddCommGroup X] [PartialOrder X] :
    IsArchimedeanOVS X ↔ ∀ ⦃x y : X⦄, (∀ n : ℕ, 0 < n → n • x ≤ y) → x ≤ 0 :=
  ⟨fun h ↦ h.le_zero_of_forall_pos_nsmul_le, fun h ↦ ⟨h⟩⟩

/-- Projection from `IsArchimedeanOVS`: `(∀ n > 0, n • x ≤ y) → x ≤ 0`. -/
theorem IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le' {X : Type*} [AddCommGroup X]
    [PartialOrder X] [IsArchimedeanOVS X] {x y : X} (h : ∀ n : ℕ, 0 < n → n • x ≤ y) : x ≤ 0 :=
  IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le h

/-- In an Archimedean OVS, `(∀ n : ℕ, n • x ≤ y) → x ≤ 0`. -/
theorem IsArchimedeanOVS.le_zero_of_forall_nsmul_le {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsArchimedeanOVS X] {x y : X} (h : ∀ n : ℕ, n • x ≤ y) : x ≤ 0 :=
  IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n _ ↦ h n

/-- In an Archimedean OVS over `ℝ`, if `x ≤ ε • u` for all `ε > 0`, then `x ≤ 0`. -/
theorem IsArchimedeanOVS.le_zero_of_forall_pos_smul {X : Type*} [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanOVS X] {x u : X}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ε • u) : x ≤ 0 := by
  refine IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le (y := u) fun n hn ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle := smul_le_smul_of_nonneg_left (h (n : ℝ)⁻¹ (inv_pos.mpr hn_pos)) hn_pos.le
  rwa [Nat.cast_smul_eq_nsmul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at hle

/-- In an Archimedean OVS over `ℝ`, if `x ≤ y + ε • u` for all `ε > 0`, then `x ≤ y`. -/
theorem IsArchimedeanOVS.le_of_forall_add_pos_smul {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanOVS X] {x y u : X}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ y + ε • u) : x ≤ y :=
  sub_nonpos.mp <| IsArchimedeanOVS.le_zero_of_forall_pos_smul fun ε hε ↦
    sub_le_iff_le_add'.mpr (h ε hε)

/-- In an Archimedean OVS over `ℝ`, if `-(ε • u) ≤ x - y ≤ ε • u` for all `ε > 0`, then
`x = y`. -/
theorem IsArchimedeanOVS.eq_of_neg_le_and_le_forall_pos_smul {X : Type*} [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanOVS X]
    {x y u : X} (h : ∀ ε : ℝ, 0 < ε → -(ε • u) ≤ x - y ∧ x - y ≤ ε • u) : x = y := by
  have h1 : x - y ≤ 0 := IsArchimedeanOVS.le_zero_of_forall_pos_smul fun ε hε ↦ (h ε hε).2
  have h2 : y - x ≤ 0 := IsArchimedeanOVS.le_zero_of_forall_pos_smul fun ε hε ↦ by
    have hneg := neg_le_neg (h ε hε).1
    rwa [neg_neg, neg_sub] at hneg
  exact le_antisymm (sub_nonpos.mp h1) (sub_nonpos.mp h2)

/-- An OVS `X` is Archimedean if and only if `0` is the greatest lower bound of
`{(n : ℝ)⁻¹ • u | 0 < n}` for every `0 ≤ u`. -/
theorem isArchimedeanOVS_iff_isGLB_nat_inv_smul {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] :
    IsArchimedeanOVS X ↔
      ∀ u : X, 0 ≤ u → IsGLB {x : X | ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹ • u} 0 := by
  rw [isArchimedeanOVS_iff]
  refine ⟨fun hArch u hu ↦ ⟨fun _ ⟨n, _, hEq⟩ ↦ ?_, fun y hy ↦ ?_⟩,
    fun hGLB x y hb ↦ ?_⟩
  · exact hEq ▸ smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hu
  · refine hArch (x := y) (y := u) fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle := smul_le_smul_of_nonneg_left (hy ⟨n, hn, rfl⟩) hn_pos.le
    rwa [Nat.cast_smul_eq_nsmul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at hle
  · have h1 : x ≤ y := by simpa using hb 1 Nat.one_pos
    refine (hGLB (y - x) (sub_nonneg.mpr h1)).2 ?_
    rintro _ ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsucc : n • x + x ≤ y := by simpa [succ_nsmul] using hb (n + 1) (Nat.succ_pos n)
    have hnx : (n : ℝ) • x ≤ y - x := by
      rw [Nat.cast_smul_eq_nsmul]
      exact le_sub_iff_add_le.mpr hsucc
    have hsmul := smul_le_smul_of_nonneg_left hnx (inv_nonneg.mpr hn_pos.le)
    rwa [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at hsmul

/-- An OVS `X` is Archimedean if and only if `((n + 1 : ℕ) : ℝ)⁻¹ • u ↓ 0` for every `0 ≤ u`. -/
theorem isArchimedeanOVS_iff_tendstoDown_nat_inv_smul {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] :
    IsArchimedeanOVS X ↔
      ∀ u : X, 0 ≤ u → VectorLattice.TendstoDown (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • u) 0 := by
  rw [isArchimedeanOVS_iff_isGLB_nat_inv_smul]
  have hrange : ∀ u : X, Set.range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • u) =
      {x : X | ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)⁻¹ • u} := fun u ↦ by
    ext y
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n + 1, Nat.succ_pos n, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨k, rfl⟩
  refine ⟨fun h u hu ↦ ⟨fun m n hmn ↦ ?_, by rw [hrange]; exact h u hu⟩,
    fun h u hu ↦ by rw [← hrange]; exact (h u hu).isGLB⟩
  exact smul_le_smul_right_of_nonneg
    ((inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
      (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1))) hu

/-- Every real topological vector space whose positive cone is closed (`OrderClosedTopology`) is an
Archimedean OVS. -/
theorem isArchimedeanOVS_of_orderClosedTopology (X : Type*) [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] [ContinuousSMul ℝ X] [PartialOrder X] [PosSMulMono ℝ X]
    [OrderClosedTopology X] :
    IsArchimedeanOVS X := by
  refine ⟨fun x y h ↦ ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • y) Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [one_div] using hdiv
    simpa [Nat.cast_add, Nat.cast_one, zero_smul] using ht.smul_const y
  refine ge_of_tendsto' hlim fun n ↦ ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hle := smul_le_smul_of_nonneg_left (h (n + 1) (Nat.succ_pos n)) (inv_nonneg.mpr hn_pos.le)
  rwa [← Nat.cast_smul_eq_nsmul ℝ (n + 1) x, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at hle

/-- An ordered additive commutative group `X` is an *almost Archimedean OVS* if whenever
`-y ≤ n • x ≤ y` holds for all `n : ℕ`, one has `x = 0`. -/
class IsAlmostArchimedeanOVS (X : Type*) [AddCommGroup X] [PartialOrder X] : Prop where
  /-- Symmetrically bounded elements vanish. -/
  eq_zero_of_forall_nsmul_abs_le : ∀ ⦃x y : X⦄, (∀ n : ℕ, -y ≤ n • x ∧ n • x ≤ y) → x = 0

/-- Unfolding characterization of `PaperLib.OrderedVectorSpace.IsAlmostArchimedeanOVS`. -/
@[grind =]
lemma isAlmostArchimedeanOVS_iff (X : Type*) [AddCommGroup X] [PartialOrder X] :
    IsAlmostArchimedeanOVS X ↔
      ∀ ⦃x y : X⦄, (∀ n : ℕ, -y ≤ n • x ∧ n • x ≤ y) → x = 0 :=
  ⟨fun h ↦ h.eq_zero_of_forall_nsmul_abs_le, fun h ↦ ⟨h⟩⟩

/-- Projection from `IsAlmostArchimedeanOVS`. -/
theorem IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le' {X : Type*} [AddCommGroup X]
    [PartialOrder X] [IsAlmostArchimedeanOVS X] {x y : X}
    (h : ∀ n : ℕ, -y ≤ n • x ∧ n • x ≤ y) : x = 0 :=
  IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le h

/-- In an almost Archimedean OVS over `ℝ`, if `0 ≤ u` and `-(ε • u) ≤ x ≤ ε • u` for all `ε > 0`,
then `x = 0`. -/
theorem IsAlmostArchimedeanOVS.eq_zero_of_forall_pos_smul_abs_le {X : Type*} [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsAlmostArchimedeanOVS X] {x u : X}
    (hu : 0 ≤ u) (h : ∀ ε : ℝ, 0 < ε → -(ε • u) ≤ x ∧ x ≤ ε • u) : x = 0 := by
  refine IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le (y := u) fun n ↦ ?_
  cases n with
  | zero => exact ⟨by simpa using neg_nonpos.mpr hu, by simpa using hu⟩
  | succ k =>
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    obtain ⟨hlo, hhi⟩ := h ((k + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr hn_pos)
    refine ⟨?_, ?_⟩
    · have hle := smul_le_smul_of_nonneg_left hlo hn_pos.le
      rwa [smul_neg, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, Nat.cast_smul_eq_nsmul] at hle
    · have hle := smul_le_smul_of_nonneg_left hhi hn_pos.le
      rwa [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, Nat.cast_smul_eq_nsmul] at hle

/-- In an almost Archimedean OVS over `ℝ`, if `0 ≤ u` and `-(ε • u) ≤ x - y ≤ ε • u` for all
`ε > 0`, then `x = y`. -/
theorem IsAlmostArchimedeanOVS.eq_of_neg_le_and_le_forall_pos_smul {X : Type*} [AddCommGroup X]
    [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [IsAlmostArchimedeanOVS X] {x y u : X}
    (hu : 0 ≤ u) (h : ∀ ε : ℝ, 0 < ε → -(ε • u) ≤ x - y ∧ x - y ≤ ε • u) : x = y :=
  sub_eq_zero.mp (IsAlmostArchimedeanOVS.eq_zero_of_forall_pos_smul_abs_le hu h)

/-- Every Archimedean OVS with translation-invariant order is almost Archimedean. -/
instance IsArchimedeanOVS.toIsAlmostArchimedeanOVS (X : Type*) [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [IsArchimedeanOVS X] : IsAlmostArchimedeanOVS X where
  eq_zero_of_forall_nsmul_abs_le x y h := by
    have hle : x ≤ 0 := IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n _ ↦ (h n).2
    have hge : -x ≤ 0 := IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n _ ↦ by
      have hn := neg_le_neg (h n).1
      rwa [neg_neg, ← neg_nsmul] at hn
    exact le_antisymm hle (neg_nonpos.mp hge)

/-- On a commutative `ℓ`-group, `IsAlmostArchimedeanOVS` coincides with
`IsArchimedeanLatticeGroup`. -/
theorem isAlmostArchimedeanOVS_iff_isArchimedeanLatticeGroup (X : Type*) [AddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] :
    IsAlmostArchimedeanOVS X ↔ IsArchimedeanLatticeGroup X := by
  rw [isAlmostArchimedeanOVS_iff, isArchimedeanLatticeGroup_iff]
  refine ⟨fun h x y hx hy hb ↦ h fun n ↦ ⟨(neg_nonpos.mpr hy).trans (nsmul_nonneg hx n), hb n⟩,
    fun h x y hb ↦ ?_⟩
  have hy : 0 ≤ y := by simpa using (hb 0).2
  have hbound : ∀ n : ℕ, n • |x| ≤ y := fun n ↦ by
    rw [← abs_nsmul_of_addGroup]
    exact abs_le'.mpr ⟨(hb n).2, neg_le.mp (hb n).1⟩
  have habs : |x| = 0 := h (x := |x|) (y := y) (abs_nonneg x) hy hbound
  exact le_antisymm ((le_abs_self x).trans_eq habs)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq habs))

/-- On a commutative `ℓ`-group, `IsArchimedeanOVS` coincides with `IsArchimedeanLatticeGroup`. -/
theorem isArchimedeanOVS_iff_isArchimedeanLatticeGroup (X : Type*) [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] :
    IsArchimedeanOVS X ↔ IsArchimedeanLatticeGroup X := by
  refine ⟨fun h ↦ (isAlmostArchimedeanOVS_iff_isArchimedeanLatticeGroup X).mp
      (IsArchimedeanOVS.toIsAlmostArchimedeanOVS X), fun h ↦ ⟨fun x y hb ↦ ?_⟩⟩
  refine posPart_eq_zero.mp (h.eq_zero_of_forall_nsmul_le (posPart_nonneg x) (posPart_nonneg y)
    fun n ↦ ?_)
  cases n with
  | zero => simp [posPart_nonneg]
  | succ k =>
    rw [← nsmul_posPart]
    exact sup_le ((hb (k + 1) (Nat.succ_pos k)).trans (le_posPart y)) (posPart_nonneg y)

instance instIsArchimedeanOVSReal : IsArchimedeanOVS ℝ :=
  (isArchimedeanOVS_iff_isArchimedeanLatticeGroup ℝ).mpr inferInstance

namespace Prod

instance instIsArchimedeanOVS {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [IsArchimedeanOVS X] [AddCommGroup Y] [PartialOrder Y] [IsArchimedeanOVS Y] :
    IsArchimedeanOVS (X × Y) where
  le_zero_of_forall_pos_nsmul_le _ _ h :=
    ⟨IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n hn ↦ (h n hn).1,
     IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n hn ↦ (h n hn).2⟩

instance instIsAlmostArchimedeanOVS {X Y : Type*} [AddCommGroup X] [PartialOrder X]
    [IsAlmostArchimedeanOVS X] [AddCommGroup Y] [PartialOrder Y] [IsAlmostArchimedeanOVS Y] :
    IsAlmostArchimedeanOVS (X × Y) where
  eq_zero_of_forall_nsmul_abs_le _ _ h := _root_.Prod.ext
    (IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le fun n ↦ ⟨(h n).1.1, (h n).2.1⟩)
    (IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le fun n ↦ ⟨(h n).1.2, (h n).2.2⟩)

end Prod

namespace Pi

instance instIsArchimedeanOVS {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, PartialOrder (X i)] [∀ i, IsArchimedeanOVS (X i)] : IsArchimedeanOVS (∀ i, X i) where
  le_zero_of_forall_pos_nsmul_le _ _ h i :=
    IsArchimedeanOVS.le_zero_of_forall_pos_nsmul_le fun n hn ↦ h n hn i

instance instIsAlmostArchimedeanOVS {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    [∀ i, PartialOrder (X i)] [∀ i, IsAlmostArchimedeanOVS (X i)] :
    IsAlmostArchimedeanOVS (∀ i, X i) where
  eq_zero_of_forall_nsmul_abs_le _ _ h := funext fun i ↦
    IsAlmostArchimedeanOVS.eq_zero_of_forall_nsmul_abs_le fun n ↦ ⟨(h n).1 i, (h n).2 i⟩

end Pi

end ArchimedeanDefs

/-! ### Order Convergence and Order Continuity in Ordered Vector Spaces -/

section OrderTendsto

/-- Order convergence of a net `x : Γ → X` to `a` (`x_α →^o a`) in an ordered additive group
`X`: there exists a nonempty downward-directed subset `S ⊆ X` with `inf S = 0` such that
`-s ≤ x α - a ≤ s` eventually for every `s ∈ S`. -/
@[expose] def OrderTendsto {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    (x : Γ → X) (a : X) : Prop :=
  ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
    ∀ s ∈ S, ∃ α₀ : Γ, ∀ α ≥ α₀, -s ≤ x α - a ∧ x α - a ≤ s

/-- Unfolding characterization of `PaperLib.OrderedVectorSpace.OrderTendsto`. -/
@[grind =]
lemma orderTendsto_iff {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    {x : Γ → X} {a : X} :
    OrderTendsto x a ↔
      ∃ S : Set X, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : Γ, ∀ α ≥ α₀, -s ≤ x α - a ∧ x α - a ≤ s := Iff.rfl

/-- Universe-polymorphic net criterion for order convergence in an OVS: any nonempty directed net
`z : Λ → X` decreasing to `0` that eventually dominates `±(x α - a)` witnesses `OrderTendsto x a`.
-/
theorem OrderTendsto.of_net.{u, v, w} {Γ : Type u} {X : Type v} {Λ : Type w}
    [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {x : Γ → X} {a : X} (z : Λ → X) (hz : VectorLattice.TendstoDown z 0)
    (hbound : ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, -z β ≤ x α - a ∧ x α - a ≤ z β) :
    OrderTendsto x a := by
  refine ⟨Set.range z, Set.range_nonempty z, ?_, hz.isGLB, fun _ ⟨β, hβ⟩ ↦ hβ ▸ hbound β⟩
  rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩
  obtain ⟨β₃, h₁, h₂⟩ := exists_ge_ge β₁ β₂
  exact ⟨z β₃, ⟨β₃, rfl⟩, hz.antitone h₁, hz.antitone h₂⟩

/-- Every order-convergent net admits a dominating decreasing net indexed in the same universe
as the codomain `X`. -/
theorem OrderTendsto.exists_net.{u, v} {X : Type u} {Γ : Type v}
    [Preorder Γ] [AddCommGroup X] [PartialOrder X] {x : Γ → X} {a : X} (h : OrderTendsto x a) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (z : Λ → X),
      VectorLattice.TendstoDown z 0 ∧
        ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, -z β ≤ x α - a ∧ x α - a ≤ z β := by
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := h
  let Λ : Type u := (↥S)ᵒᵈ
  have hne : Nonempty Λ := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
  have hdirΛ : IsDirectedOrder Λ := ⟨fun β₁ β₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ :=
        hdir _ (OrderDual.ofDual β₁).property _ (OrderDual.ofDual β₂).property
    exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
  refine ⟨Λ, inferInstance, hne, hdirΛ, fun β ↦ (OrderDual.ofDual β).val, ?_,
    fun β ↦ hbound _ (OrderDual.ofDual β).property⟩
  refine VectorLattice.tendstoDown_iff.mpr ⟨fun _ _ hβ ↦ hβ, ?_⟩
  have hrange : Set.range (fun β : Λ ↦ (OrderDual.ofDual β).val) = S := by
    ext y
    exact ⟨fun ⟨β, hy⟩ ↦ hy ▸ (OrderDual.ofDual β).property,
      fun hy ↦ ⟨OrderDual.toDual ⟨y, hy⟩, rfl⟩⟩
  rwa [hrange]

/-- Characterization of `PaperLib.OrderedVectorSpace.OrderTendsto` by existence of a dominating
decreasing net indexed in the universe of `X`. -/
theorem orderTendsto_iff_exists_net.{u, v} {X : Type u} {Γ : Type v}
    [Preorder Γ] [AddCommGroup X] [PartialOrder X] {x : Γ → X} {a : X} :
    OrderTendsto x a ↔
      ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (z : Λ → X),
        VectorLattice.TendstoDown z 0 ∧
          ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, -z β ≤ x α - a ∧ x α - a ≤ z β :=
  ⟨OrderTendsto.exists_net, fun ⟨_, _, _, _, z, hz, hb⟩ ↦ OrderTendsto.of_net z hz hb⟩

private lemma orderTendsto_of_eventually_add_bounds {Γ X : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    {x y z : Γ → X} {a b c : X} (hx : OrderTendsto x a) (hy : OrderTendsto y b)
    (hle : ∃ α₁ : Γ, ∀ α ≥ α₁, ∀ s₁ s₂ : X, 0 ≤ s₁ → 0 ≤ s₂ →
      -s₁ ≤ x α - a → x α - a ≤ s₁ → -s₂ ≤ y α - b → y α - b ≤ s₂ →
      -(s₁ + s₂) ≤ z α - c ∧ z α - c ≤ s₁ + s₂) :
    OrderTendsto z c := by
  obtain ⟨α₁, hα₁⟩ := hle
  obtain ⟨S₁, hne₁, hdir₁, hglb₁, hbound₁⟩ := hx
  obtain ⟨S₂, hne₂, hdir₂, hglb₂, hbound₂⟩ := hy
  refine ⟨Set.image2 (· + ·) S₁ S₂, hne₁.image2 hne₂, ?_, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    obtain ⟨u₁, hu₁, h₁, h₁'⟩ := hdir₁ _ hs₁ _ ht₁
    obtain ⟨u₂, hu₂, h₂, h₂'⟩ := hdir₂ _ hs₂ _ ht₂
    exact ⟨u₁ + u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, add_le_add h₁ h₂, add_le_add h₁' h₂'⟩
  · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    exact add_nonneg (hglb₁.1 hs₁) (hglb₂.1 hs₂)
  · intro w hw
    refine hglb₂.2 fun s₂ hs₂ ↦ sub_nonpos.mp <| hglb₁.2 fun s₁ hs₁ ↦
      sub_le_iff_le_add.mpr (hw ⟨s₁, hs₁, s₂, hs₂, rfl⟩)
  · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    obtain ⟨α₂, hα₂⟩ := hbound₁ s₁ hs₁
    obtain ⟨α₃, hα₃⟩ := hbound₂ s₂ hs₂
    obtain ⟨β, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    obtain ⟨α₀, hβ, h₃⟩ := exists_ge_ge β α₃
    exact ⟨α₀, fun α hα ↦ hα₁ α (h₁.trans (hβ.trans hα)) s₁ s₂ (hglb₁.1 hs₁) (hglb₂.1 hs₂)
      (hα₂ α (h₂.trans (hβ.trans hα))).1 (hα₂ α (h₂.trans (hβ.trans hα))).2
      (hα₃ α (h₃.trans hα)).1 (hα₃ α (h₃.trans hα)).2⟩

section AlgebraicProperties

variable {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]

/-- A constant net on a nonempty preorder order-converges to its value. -/
theorem orderTendsto_const [Nonempty Γ] (a : X) :
    OrderTendsto (fun _ : Γ ↦ a) a := by
  refine ⟨{0}, Set.singleton_nonempty 0, directedOn_singleton 0, isGLB_singleton, ?_⟩
  rintro _ rfl
  exact ⟨Classical.arbitrary Γ, fun _ _ ↦ by simp⟩

/-- Every order-convergent net is eventually order bounded around its limit. -/
theorem OrderTendsto.eventually_bdd {x : Γ → X} {a : X} (h : OrderTendsto x a) :
    ∃ α₀ : Γ, ∃ u : X, 0 ≤ u ∧ ∀ α ≥ α₀, -u ≤ x α - a ∧ x α - a ≤ u := by
  obtain ⟨S, ⟨s, hs⟩, _, hglb, hbound⟩ := h
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  exact ⟨α₀, s, hglb.1 hs, hα₀⟩

variable [IsOrderedAddMonoid X]

/-- Order convergence is preserved by negation. -/
theorem OrderTendsto.neg {x : Γ → X} {a : X} (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ -x α) (-a) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have hEq : -x α - -a = -(x α - a) := by abel
  rw [hEq]
  exact ⟨neg_le_neg (hα₀ α hα).2, neg_le.mp (hα₀ α hα).1⟩

/-- Order convergence is preserved by scalar multiplication over an ordered field. -/
theorem OrderTendsto.smul {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 X] [PosSMulMono 𝕜 X] {x : Γ → X} {a : X} (c : 𝕜) (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ c • x α) (c • a) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨(|c| • ·) '' S, hne.image _,
    hdir.mono_comp fun _ _ h ↦ smul_le_smul_of_nonneg_left h (abs_nonneg c),
    by simpa using _root_.VectorLattice.isGLB_image_smul_of_nonneg (abs_nonneg c) hne hglb, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [← smul_sub]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact ⟨(smul_neg c s) ▸ smul_le_smul_of_nonneg_left (hα₀ α hα).1 hc,
      smul_le_smul_of_nonneg_left (hα₀ α hα).2 hc⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    rw [abs_of_nonpos hc]
    have h1 := smul_le_smul_of_nonneg_left (neg_le_neg (hα₀ α hα).2) hnc
    have h2 := smul_le_smul_of_nonneg_left (neg_le.mp (hα₀ α hα).1) hnc
    refine ⟨?_, ?_⟩
    · calc -((-c) • s) = (-c) • (-s) := (smul_neg (-c) s).symm
        _ ≤ (-c) • -(x α - a) := h1
        _ = c • (x α - a) := by rw [smul_neg, neg_smul, neg_neg]
    · calc c • (x α - a) = (-c) • -(x α - a) := by rw [smul_neg, neg_smul, neg_neg]
        _ ≤ (-c) • s := h2

/-- Order limits of a directed net in an OVS are unique. -/
theorem OrderTendsto.unique [IsDirectedOrder Γ] {x : Γ → X} {a b : X}
    (ha : OrderTendsto x a) (hb : OrderTendsto x b) : a = b := by
  obtain ⟨S₁, _, _, hglb₁, hbound₁⟩ := ha
  obtain ⟨S₂, _, _, hglb₂, hbound₂⟩ := hb
  have hdiff_le : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, a - b ≤ s₁ + s₂ ∧ b - a ≤ s₁ + s₂ :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
    obtain ⟨α₁, hα₁⟩ := hbound₁ s₁ hs₁
    obtain ⟨α₂, hα₂⟩ := hbound₂ s₂ hs₂
    obtain ⟨α, h₁, h₂⟩ := exists_ge_ge α₁ α₂
    have hx1 := hα₁ α h₁
    have hx2 := hα₂ α h₂
    refine ⟨?_, ?_⟩
    · calc a - b = -(x α - a) + (x α - b) := by abel
        _ ≤ s₁ + s₂ := add_le_add (neg_le.mp hx1.1) hx2.2
    · calc b - a = (x α - a) + -(x α - b) := by abel
        _ ≤ s₁ + s₂ := add_le_add hx1.2 (neg_le.mp hx2.1)
  have hle0₁ : a - b ≤ 0 := hglb₂.2 fun s₂ hs₂ ↦ sub_nonpos.mp <| hglb₁.2 fun s₁ hs₁ ↦
    sub_le_iff_le_add.mpr (hdiff_le s₁ hs₁ s₂ hs₂).1
  have hle0₂ : b - a ≤ 0 := hglb₂.2 fun s₂ hs₂ ↦ sub_nonpos.mp <| hglb₁.2 fun s₁ hs₁ ↦
    sub_le_iff_le_add.mpr (hdiff_le s₁ hs₁ s₂ hs₂).2
  exact le_antisymm (sub_nonpos.mp hle0₁) (sub_nonpos.mp hle0₂)

/-- Order convergence is preserved by addition of nets on a directed index set. -/
theorem OrderTendsto.add [IsDirectedOrder Γ] {x y : Γ → X} {a b : X}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α + y α) (a + b) := by
  have ⟨S₁, ⟨s₁, hs₁⟩, _, _, hbound₁⟩ := hx
  obtain ⟨α₁, _⟩ := hbound₁ s₁ hs₁
  refine orderTendsto_of_eventually_add_bounds hx hy ⟨α₁, fun α _ s₁ s₂ _ _ hx1 hx2 hy1 hy2 ↦ ?_⟩
  have hEq : x α + y α - (a + b) = (x α - a) + (y α - b) := by abel
  rw [hEq, neg_add]
  exact ⟨add_le_add hx1 hy1, add_le_add hx2 hy2⟩

/-- Order convergence is preserved by subtraction of nets on a directed index set. -/
theorem OrderTendsto.sub [IsDirectedOrder Γ] {x y : Γ → X} {a b : X}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Squeeze theorem for order convergence in an OVS under eventual order bounds. -/
theorem OrderTendsto.squeeze_eventually [IsDirectedOrder Γ] {x y z : Γ → X} {a : X}
    (hx : OrderTendsto x a) (hz : OrderTendsto z a)
    (h : ∃ α₀ : Γ, ∀ α ≥ α₀, x α ≤ y α ∧ y α ≤ z α) :
    OrderTendsto y a := by
  obtain ⟨α₀, hα₀⟩ := h
  refine orderTendsto_of_eventually_add_bounds hx hz ⟨α₀, fun α hα s₁ s₂ hs₁ hs₂ hx1 _ _ hz2 ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · calc -(s₁ + s₂) = -s₁ + -s₂ := neg_add s₁ s₂
      _ ≤ -s₁ + 0 := add_le_add le_rfl (neg_nonpos.mpr hs₂)
      _ = -s₁ := add_zero _
      _ ≤ x α - a := hx1
      _ ≤ y α - a := sub_le_sub_right (hα₀ α hα).1 a
  · calc y α - a ≤ z α - a := sub_le_sub_right (hα₀ α hα).2 a
      _ ≤ s₂ := hz2
      _ = 0 + s₂ := (zero_add s₂).symm
      _ ≤ s₁ + s₂ := add_le_add hs₁ le_rfl

/-- Squeeze theorem for order convergence in an OVS. -/
theorem OrderTendsto.squeeze [IsDirectedOrder Γ] {x y z : Γ → X} {a : X}
    (hx : OrderTendsto x a) (hz : OrderTendsto z a)
    (hxy : ∀ α, x α ≤ y α) (hyz : ∀ α, y α ≤ z α) :
    OrderTendsto y a := by
  have ⟨S₁, ⟨s₁, hs₁⟩, _, _, hbound₁⟩ := hx
  obtain ⟨α₀, _⟩ := hbound₁ s₁ hs₁
  exact hx.squeeze_eventually hz ⟨α₀, fun α _ ↦ ⟨hxy α, hyz α⟩⟩

/-- In a directed OVS, every order-convergent net is eventually order bounded symmetrically around
`0`. -/
theorem OrderTendsto.eventually_bdd_origin [IsDirectedOrder X] {x : Γ → X} {a : X}
    (h : OrderTendsto x a) :
    ∃ α₀ : Γ, ∃ u : X, 0 ≤ u ∧ ∀ α ≥ α₀, -u ≤ x α ∧ x α ≤ u := by
  obtain ⟨α₀, s, hs, hbound⟩ := h.eventually_bdd
  obtain ⟨v, hv, hav_lo, hav_hi⟩ := exists_nonneg_neg_le_le a
  refine ⟨α₀, s + v, add_nonneg hs hv, fun α hα ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · calc -(s + v) = -s + -v := neg_add s v
      _ ≤ (x α - a) + a := add_le_add (hbound α hα).1 hav_lo
      _ = x α := sub_add_cancel (x α) a
  · calc x α = (x α - a) + a := (sub_add_cancel (x α) a).symm
      _ ≤ s + v := add_le_add (hbound α hα).2 hav_hi

/-- Any decreasing net `x_α ↓ a` on a nonempty directed index set order-converges to `a`. -/
theorem OrderTendsto.of_tendstoDown [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → X} {a : X}
    (h : VectorLattice.TendstoDown x a) : OrderTendsto x a := by
  have hz : VectorLattice.TendstoDown (fun α ↦ x α - a) 0 :=
    VectorLattice.TendstoDown.sub_self.mp h
  refine OrderTendsto.of_net (fun α ↦ x α - a) hz fun β ↦ ⟨β, fun α hα ↦ ?_⟩
  exact ⟨(neg_nonpos.mpr (hz.nonneg β)).trans (sub_nonneg.mpr (h.ge α)), hz.antitone hα⟩

/-- Archimedean $n^{-1} u$ convergence criterion in an OVS: if `0 ≤ u` and
`±(x α - a) ≤ (n : ℝ)⁻¹ • u` eventually for every `n > 0`, then `x_α →^o a`. -/
theorem OrderTendsto.of_forall_pos_nat_inv_smul [Module ℝ X] [PosSMulMono ℝ X]
    [IsArchimedeanOVS X] {x : Γ → X} {a u : X} (hu : 0 ≤ u)
    (hbound : ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀,
      -((n : ℝ)⁻¹ • u) ≤ x α - a ∧ x α - a ≤ (n : ℝ)⁻¹ • u) :
    OrderTendsto x a := by
  refine ⟨{y : X | ∃ n : ℕ, 0 < n ∧ y = (n : ℝ)⁻¹ • u},
    ⟨(1 : ℝ)⁻¹ • u, 1, Nat.one_pos, by simp⟩, ?_,
    isArchimedeanOVS_iff_isGLB_nat_inv_smul.mp inferInstance u hu,
    fun _ ⟨n, hn, hEq⟩ ↦ hEq ▸ hbound n hn⟩
  rintro _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
  let m : ℕ := max n₁ n₂
  have hm : 0 < m := lt_of_lt_of_le hn₁ (le_max_left n₁ n₂)
  refine ⟨(m : ℝ)⁻¹ • u, ⟨m, hm, rfl⟩,
    smul_le_smul_right_of_nonneg ((inv_le_inv₀ (Nat.cast_pos.mpr hm)
      (Nat.cast_pos.mpr hn₁)).mpr (Nat.cast_le.mpr (le_max_left n₁ n₂))) hu,
    smul_le_smul_right_of_nonneg ((inv_le_inv₀ (Nat.cast_pos.mpr hm)
      (Nat.cast_pos.mpr hn₂)).mpr (Nat.cast_le.mpr (le_max_right n₁ n₂))) hu⟩

end AlgebraicProperties

section OrderContinuity

universe u v w

/-- A map `f : X → Y` between ordered additive groups is *order continuous* if it preserves order
convergence of nonempty directed nets indexed in the universe of `X`. -/
@[expose] def IsOrderContinuous {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [AddCommGroup Y] [PartialOrder Y] (f : X → Y) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
    OrderTendsto x a → OrderTendsto (f ∘ x) (f a)

/-- Unfolding characterization of `PaperLib.OrderedVectorSpace.IsOrderContinuous`. -/
@[grind =]
lemma isOrderContinuous_iff {X : Type u} {Y : Type v}
    [AddCommGroup X] [PartialOrder X] [AddCommGroup Y] [PartialOrder Y] {f : X → Y} :
    IsOrderContinuous f ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
        OrderTendsto x a → OrderTendsto (f ∘ x) (f a) := Iff.rfl

/-- The identity map is order continuous. -/
theorem IsOrderContinuous.id {X : Type u} [AddCommGroup X] [PartialOrder X] :
    IsOrderContinuous (id : X → X) := fun _ _ _ _ _ _ hx ↦ hx

/-- **Universe-polymorphic Kelley lift**: an order-continuous map `f : X → Y` preserves order
convergence of nets `x : Γ → X` indexed by a preorder `Γ : Type w` in any universe `w`. -/
theorem IsOrderContinuous.orderTendsto.{u', v', w'} {X : Type u'} {Y : Type v'} {Γ : Type w'}
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [PartialOrder Y] [Preorder Γ]
    {f : X → Y} (hf : IsOrderContinuous f) {x : Γ → X} {a : X} (hx : OrderTendsto x a) :
    OrderTendsto (f ∘ x) (f a) := by
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := hx
  let α₀ : ↥S → Γ := fun s ↦ (hbound s.val s.property).choose
  have hα₀ : ∀ s : ↥S, ∀ α ≥ α₀ s, -s.val ≤ x α - a ∧ x α - a ≤ s.val :=
    fun s ↦ (hbound s.val s.property).choose_spec
  let Δ : Type u' := KelleyNetIndex S (fun s e ↦ ∃ α : Γ, α₀ s ≤ α ∧ x α = e)
  let _ : Preorder Δ :=
    { le := fun δ₁ δ₂ ↦ δ₂.bound.val ≤ δ₁.bound.val
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₂.trans h₁ }
  have hneΔ : Nonempty Δ := ⟨⟨⟨s₀, hs₀⟩, x (α₀ ⟨s₀, hs₀⟩), α₀ ⟨s₀, hs₀⟩, le_rfl, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ δ₁.bound.property _ δ₂.bound.property
    exact ⟨⟨⟨s₃, hs₃⟩, x (α₀ ⟨s₃, hs₃⟩), α₀ ⟨s₃, hs₃⟩, le_rfl, rfl⟩, h₁, h₂⟩⟩
  have hy : OrderTendsto (fun δ : Δ ↦ δ.val) a := by
    refine ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ?_⟩
    refine ⟨⟨⟨s, hs⟩, x (α₀ ⟨s, hs⟩), α₀ ⟨s, hs⟩, le_rfl, rfl⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨α, hα, hEq⟩ := δ.mem
    have hbd := hEq ▸ hα₀ δ.bound α hα
    exact ⟨(neg_le_neg hδ).trans hbd.1, hbd.2.trans hδ⟩
  obtain ⟨T, hTne, hTdir, hTglb, hTbound⟩ := hf (fun δ : Δ ↦ δ.val) a hy
  refine ⟨T, hTne, hTdir, hTglb, fun t ht ↦ ?_⟩
  obtain ⟨δ₀, hδ₀⟩ := hTbound t ht
  exact ⟨α₀ δ₀.bound, fun α hα ↦ hδ₀ ⟨δ₀.bound, x α, α, hα, rfl⟩ le_rfl⟩

/-- Composition of order-continuous maps is order continuous across arbitrary universes. -/
theorem IsOrderContinuous.comp {X : Type u} {Y : Type v} {Z : Type w}
    [AddCommGroup X] [PartialOrder X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    [AddCommGroup Z] [PartialOrder Z]
    {f : X → Y} {g : Y → Z} (hg : IsOrderContinuous g) (hf : IsOrderContinuous f) :
    IsOrderContinuous (g ∘ f) := fun _ _ _ _ x a hx ↦ hg.orderTendsto (hf x a hx)

/-- An order-continuous monotone map preserves downward infimum convergence `TendstoDown` on any
nonempty directed index set. -/
theorem IsOrderContinuous.tendstoDown_of_monotone.{u', v', w'} {X : Type u'} {Y : Type v'}
    {Γ : Type w'} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y]
    {f : X → Y} (hf : IsOrderContinuous f) (hmono : Monotone f) {x : Γ → X} {a : X}
    (hx : VectorLattice.TendstoDown x a) : VectorLattice.TendstoDown (f ∘ x) (f a) := by
  refine ⟨hmono.comp_antitone hx.antitone, fun _ ⟨α, hα⟩ ↦ hα ▸ hmono (hx.ge α), fun w hw ↦ ?_⟩
  obtain ⟨S, _, _, hglb, hbound⟩ := hf.orderTendsto (OrderTendsto.of_tendstoDown hx)
  refine sub_nonpos.mp <| hglb.2 fun s hs ↦ ?_
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  exact (sub_le_sub_right (hw ⟨α₀, rfl⟩) (f a)).trans (hα₀ α₀ le_rfl).2

end OrderContinuity

end OrderTendsto

end OrderedVectorSpace

/-! ### Vector-Lattice Order Convergence, Strong Order Convergence, and Order Continuity -/

namespace VectorLattice

section OrderTendstoDefs

/-- Order convergence of a net `x : Γ → E` to `a` (`x_α →^o a`), formulated via a nonempty
downward-directed subset `S ⊆ E` with `inf S = 0` that eventually dominates `|x α - a|`. -/
@[expose] def OrderTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∃ S : Set E, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
    ∀ s ∈ S, ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ s

/-- Unfolding characterization of `PaperLib.VectorLattice.OrderTendsto`. -/
@[grind =]
lemma orderTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    OrderTendsto x a ↔
      ∃ S : Set E, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ s := Iff.rfl

/-- Universe-polymorphic net criterion for order convergence: any nonempty directed net
`z : Λ → E` in an arbitrary universe decreasing to `0` that eventually dominates `|x α - a|`
witnesses `OrderTendsto x a`. -/
theorem OrderTendsto.of_net.{u, v, w} {Γ : Type u} {E : Type v} {Λ : Type w}
    [Preorder Γ] [AddCommGroup E] [Lattice E]
    [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {x : Γ → E} {a : E} (z : Λ → E) (hz : TendstoDown z 0)
    (hbound : ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ z β) :
    OrderTendsto x a := by
  refine ⟨Set.range z, Set.range_nonempty z, ?_, hz.isGLB, fun _ ⟨β, hβ⟩ ↦ hβ ▸ hbound β⟩
  rintro _ ⟨β₁, rfl⟩ _ ⟨β₂, rfl⟩
  obtain ⟨β₃, h₁, h₂⟩ := exists_ge_ge β₁ β₂
  exact ⟨z β₃, ⟨β₃, rfl⟩, hz.antitone h₁, hz.antitone h₂⟩

/-- Every order-convergent net admits a dominating decreasing net indexed in the same universe
as the codomain `E`. -/
theorem OrderTendsto.exists_net.{u, v} {E : Type u} {Γ : Type v}
    [Preorder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} (h : OrderTendsto x a) :
    ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (z : Λ → E),
      TendstoDown z 0 ∧ ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ z β := by
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := h
  let Λ : Type u := (↥S)ᵒᵈ
  have hne : Nonempty Λ := ⟨OrderDual.toDual ⟨s₀, hs₀⟩⟩
  have hdirΛ : IsDirectedOrder Λ := ⟨fun β₁ β₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ :=
        hdir _ (OrderDual.ofDual β₁).property _ (OrderDual.ofDual β₂).property
    exact ⟨OrderDual.toDual ⟨s₃, hs₃⟩, h₁, h₂⟩⟩
  refine ⟨Λ, inferInstance, hne, hdirΛ, fun β ↦ (OrderDual.ofDual β).val, ⟨fun _ _ hβ ↦ hβ, ?_⟩,
    fun β ↦ hbound _ (OrderDual.ofDual β).property⟩
  have hrange : Set.range (fun β : Λ ↦ (OrderDual.ofDual β).val) = S := by
    ext y
    exact ⟨fun ⟨β, hy⟩ ↦ hy ▸
        (OrderDual.ofDual β).property, fun hy ↦ ⟨OrderDual.toDual ⟨y, hy⟩, rfl⟩⟩
  rwa [hrange]

/-- Characterization of `OrderTendsto x a` by existence of a dominating decreasing net indexed
in the universe of `E`. -/
theorem orderTendsto_iff_exists_net.{u, v} {E : Type u} {Γ : Type v}
    [Preorder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} :
    OrderTendsto x a ↔
      ∃ (Λ : Type u) (_ : Preorder Λ) (_ : Nonempty Λ) (_ : IsDirectedOrder Λ) (z : Λ → E),
        TendstoDown z 0 ∧ ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ z β :=
  ⟨OrderTendsto.exists_net, fun ⟨_, _, _, _, z, hz, hb⟩ ↦ OrderTendsto.of_net z hz hb⟩

/-- Strong order convergence of a net `x : Γ → E` to `a` (`x_α →^{so} a`): domination by a
same-indexed net `z : Γ → E` with `z_α ↓ 0`. -/
@[expose] def StrongOrderTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∃ z : Γ → E, TendstoDown z 0 ∧ ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ z α

/-- Unfolding characterization of `PaperLib.VectorLattice.StrongOrderTendsto`. -/
@[grind =]
lemma strongOrderTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    StrongOrderTendsto x a ↔
      ∃ z : Γ → E, TendstoDown z 0 ∧ ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ z α := Iff.rfl

/-- Strong order convergence implies order convergence on any nonempty directed index set. -/
theorem StrongOrderTendsto.orderTendsto {Γ E : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} (h : StrongOrderTendsto x a) :
    OrderTendsto x a := by
  obtain ⟨z, hz, α₀, hbound⟩ := h
  refine OrderTendsto.of_net z hz fun β ↦ ?_
  obtain ⟨γ, hα₀, hβ⟩ := exists_ge_ge α₀ β
  exact ⟨γ, fun α hα ↦ (hbound α (hα₀.trans hα)).trans (hz.antitone (hβ.trans hα))⟩

/-- **Abramovich–Sirotkin equivalence**: in a Dedekind complete lattice-ordered abelian group,
order convergence and strong order convergence coincide on every nonempty directed index set. -/
theorem orderTendsto_iff_strongOrderTendsto {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
    {x : Γ → E} {a : E} :
    OrderTendsto x a ↔ StrongOrderTendsto x a := by
  refine ⟨fun h ↦ ?_, StrongOrderTendsto.orderTendsto⟩
  classical
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := h
  obtain ⟨α₀, hα₀⟩ := hbound s₀ hs₀
  let f : Γ → E := fun β ↦ |x β - a|
  have hbdd : ∀ α : Γ, α₀ ≤ α → BddAbove (f '' Set.Ici α) := fun α hα ↦
    ⟨s₀, by rintro _ ⟨β, hβ, rfl⟩; exact hα₀ β (hα.trans hβ)⟩
  have hne : ∀ α : Γ, (f '' Set.Ici α).Nonempty := fun α ↦ ⟨f α, α, le_rfl, rfl⟩
  let z : Γ → E := fun α ↦ if α₀ ≤ α then sSup (f '' Set.Ici α) else s₀
  refine ⟨z, ⟨?_, ?_, ?_⟩, α₀, fun α hα ↦ ?_⟩
  · intro α₁ α₂ hle
    by_cases h₁ : α₀ ≤ α₁
    · have h₂ : α₀ ≤ α₂ := h₁.trans hle
      simpa [z, h₁, h₂] using
        csSup_le_csSup (hbdd α₁ h₁) (hne α₂) (Set.image_mono (Set.Ici_subset_Ici.mpr hle))
    · by_cases h₂ : α₀ ≤ α₂
      · simp only [z, h₁, h₂, ite_false, ite_true]
        exact csSup_le (hne α₂) fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ hα₀ β (h₂.trans hβ)
      · simp [z, h₁, h₂]
  · rintro _ ⟨α, rfl⟩
    by_cases hα : α₀ ≤ α
    · simp only [z, hα, ite_true]
      exact (abs_nonneg (x α - a)).trans (le_csSup (hbdd α hα) ⟨α, le_rfl, rfl⟩)
    · simpa [z, hα] using hglb.1 hs₀
  · intro w hw
    refine hglb.2 fun s hs ↦ ?_
    obtain ⟨α₁, hα₁⟩ := hbound s hs
    obtain ⟨γ, hγ₀, hγ₁⟩ := exists_ge_ge α₀ α₁
    have hzγ : z γ ≤ s := by
      simp only [z, hγ₀, ite_true]
      exact csSup_le (hne γ) fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ hα₁ β (hγ₁.trans hβ)
    exact (hw ⟨γ, rfl⟩).trans hzγ
  · simp only [z, hα, ite_true]
    exact le_csSup (hbdd α hα) ⟨α, le_rfl, rfl⟩

end OrderTendstoDefs

end VectorLattice

namespace OrderedVectorSpace

/-- On a commutative `ℓ`-group, `OrderedVectorSpace.OrderTendsto` coincides with
`VectorLattice.OrderTendsto`. -/
theorem orderTendsto_iff_vectorLattice {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {x : Γ → X} {a : X} :
    OrderTendsto x a ↔ VectorLattice.OrderTendsto x a := by
  rw [orderTendsto_iff, VectorLattice.orderTendsto_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ exists_congr fun α₀ ↦
      forall₂_congr fun α _ ↦ ?_
  rw [abs_le', and_comm, neg_le]

end OrderedVectorSpace

namespace VectorLattice

section AlgebraicProperties

private lemma orderTendsto_of_abs_le {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] {x y : Γ → E} {a b : E}
    (hx : OrderTendsto x a) (hle : ∀ α, |y α - b| ≤ |x α - a|) :
    OrderTendsto y b := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  exact ⟨α₀, fun α hα ↦ (hle α).trans (hα₀ α hα)⟩

private lemma orderTendsto_of_abs_le_add {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x y z : Γ → E} {a b c : E} (hx : OrderTendsto x a) (hy : OrderTendsto y b)
    (hle : ∀ α, |z α - c| ≤ |x α - a| + |y α - b|) :
    OrderTendsto z c := by
  have hsum : OrderTendsto (fun α ↦ |x α - a| + |y α - b|) 0 := by
    have hax : OrderTendsto (fun α ↦ |x α - a|) 0 :=
      orderTendsto_of_abs_le hx fun α ↦ by rw [sub_zero, abs_of_nonneg (abs_nonneg _)]
    have hay : OrderTendsto (fun α ↦ |y α - b|) 0 :=
      orderTendsto_of_abs_le hy fun α ↦ by rw [sub_zero, abs_of_nonneg (abs_nonneg _)]
    simpa only [add_zero] using OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp <|
      (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hax).add
        (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hay)
  exact orderTendsto_of_abs_le hsum fun α ↦ by
    rw [sub_zero, abs_of_nonneg (add_nonneg (abs_nonneg (x α - a)) (abs_nonneg (y α - b)))]
    exact hle α

variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]

/-- Order convergence is preserved by negation. -/
theorem OrderTendsto.neg {x : Γ → E} {a : E} (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ -x α) (-a) :=
  orderTendsto_of_abs_le hx fun α ↦ by
    have hEq : -x α - -a = -(x α - a) := by abel
    rw [hEq, abs_neg]

/-- Order convergence is preserved by scalar multiplication in a vector lattice over an ordered
field. -/
theorem OrderTendsto.smul {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : Γ → E} {a : E} (c : 𝕜) (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ c • x α) (c • a) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := hx
  refine ⟨(|c| • ·) '' S, hne.image _,
    hdir.mono_comp fun _ _ h ↦ smul_le_smul_of_nonneg_left h (abs_nonneg c),
    by simpa using _root_.VectorLattice.isGLB_image_smul_of_nonneg (abs_nonneg c) hne hglb, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [← smul_sub, _root_.VectorLattice.abs_smul]
  exact smul_le_smul_of_nonneg_left (hα₀ α hα) (abs_nonneg c)

variable [IsOrderedAddMonoid E]

/-- A constant net on a nonempty preorder order-converges to its value. -/
theorem orderTendsto_const [Nonempty Γ] (a : E) :
    OrderTendsto (fun _ : Γ ↦ a) a :=
  OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp (OrderedVectorSpace.orderTendsto_const a)

/-- Order limits of a directed net are unique. -/
theorem OrderTendsto.unique [IsDirectedOrder Γ] {x : Γ → E} {a b : E}
    (ha : OrderTendsto x a) (hb : OrderTendsto x b) : a = b :=
  (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr ha).unique
    (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hb)

/-- Order convergence is preserved by addition of nets on a directed index set. -/
theorem OrderTendsto.add [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α + y α) (a + b) :=
  OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp <|
    (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hx).add
      (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hy)

/-- Order convergence is preserved by subtraction of nets on a directed index set. -/
theorem OrderTendsto.sub [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Order convergence is preserved by binary suprema `⊔` on a directed index set. -/
theorem OrderTendsto.sup [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α ⊔ y α) (a ⊔ b) :=
  orderTendsto_of_abs_le_add hx hy fun α ↦ by
    calc |(x α ⊔ y α) - (a ⊔ b)|
        = |((x α ⊔ y α) - (a ⊔ y α)) + ((a ⊔ y α) - (a ⊔ b))| := by abel_nf
      _ ≤ |(x α ⊔ y α) - (a ⊔ y α)| + |(a ⊔ y α) - (a ⊔ b)| := abs_add_le _ _
      _ ≤ |x α - a| + |y α - b| := by
        refine add_le_add (abs_sup_sub_sup_le_abs (x α) a (y α)) ?_
        simpa only [sup_comm] using abs_sup_sub_sup_le_abs (y α) b a

/-- Order convergence is preserved by binary infima `⊓` on a directed index set. -/
theorem OrderTendsto.inf [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : OrderTendsto x a) (hy : OrderTendsto y b) :
    OrderTendsto (fun α ↦ x α ⊓ y α) (a ⊓ b) :=
  orderTendsto_of_abs_le_add hx hy fun α ↦ by
    calc |(x α ⊓ y α) - (a ⊓ b)|
        = |((x α ⊓ y α) - (a ⊓ y α)) + ((a ⊓ y α) - (a ⊓ b))| := by abel_nf
      _ ≤ |(x α ⊓ y α) - (a ⊓ y α)| + |(a ⊓ y α) - (a ⊓ b)| := abs_add_le _ _
      _ ≤ |x α - a| + |y α - b| := by
        refine add_le_add (abs_inf_sub_inf_le_abs (x α) a (y α)) ?_
        simpa only [inf_comm] using abs_inf_sub_inf_le_abs (y α) b a

/-- Order convergence is preserved by lattice modulus `|·|`. -/
theorem OrderTendsto.abs {x : Γ → E} {a : E} (hx : OrderTendsto x a) :
    OrderTendsto (fun α ↦ |x α|) |a| :=
  orderTendsto_of_abs_le hx fun α ↦ abs_abs_sub_abs_le (x α) a

/-- Squeeze theorem for order convergence under eventual order bounds. -/
theorem OrderTendsto.squeeze_eventually [IsDirectedOrder Γ] {x y z : Γ → E} {a : E}
    (hx : OrderTendsto x a) (hz : OrderTendsto z a)
    (h : ∃ α₀ : Γ, ∀ α ≥ α₀, x α ≤ y α ∧ y α ≤ z α) :
    OrderTendsto y a :=
  OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp <|
    (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hx).squeeze_eventually
      (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hz) h

/-- Squeeze theorem for order convergence: if `x_α ≤ y_α ≤ z_α` and `x_α, z_α →^o a`, then
`y_α →^o a`. -/
theorem OrderTendsto.squeeze [IsDirectedOrder Γ] {x y z : Γ → E} {a : E}
    (hx : OrderTendsto x a) (hz : OrderTendsto z a)
    (hxy : ∀ α, x α ≤ y α) (hyz : ∀ α, y α ≤ z α) :
    OrderTendsto y a :=
  OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp <|
    (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hx).squeeze
      (OrderedVectorSpace.orderTendsto_iff_vectorLattice.mpr hz) hxy hyz

/-- Every order-convergent net is eventually order bounded. -/
theorem OrderTendsto.eventually_bdd {x : Γ → E} {a : E} (h : OrderTendsto x a) :
    ∃ α₀ : Γ, ∃ u : E, 0 ≤ u ∧ ∀ α ≥ α₀, |x α| ≤ u := by
  obtain ⟨S, ⟨s, hs⟩, _, hglb, hbound⟩ := h
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, s + |a|, add_nonneg (hglb.1 hs) (abs_nonneg a), fun α hα ↦ ?_⟩
  calc |x α| = |(x α - a) + a| := by abel_nf
    _ ≤ |x α - a| + |a| := abs_add_le _ _
    _ ≤ s + |a| := add_le_add_left (hα₀ α hα) |a|

/-- Any decreasing net `x_α ↓ a` on a nonempty directed index set order-converges to `a`. -/
theorem OrderTendsto.of_tendstoDown [Nonempty Γ] [IsDirectedOrder Γ] {x : Γ → E} {a : E}
    (h : TendstoDown x a) : OrderTendsto x a :=
  OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp
    (OrderedVectorSpace.OrderTendsto.of_tendstoDown h)

/-- Archimedean $n^{-1} u$ convergence criterion: if `0 ≤ u` and `|x α - a| ≤ n⁻¹ • u` eventually
for every positive `n : ℕ`, then `x_α →^o a`. -/
theorem OrderTendsto.of_forall_pos_nat_inv_smul [Module ℝ E] [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] {x : Γ → E} {a u : E} (hu : 0 ≤ u)
    (hbound : ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ (n : ℝ)⁻¹ • u) :
    OrderTendsto x a := by
  let _ : OrderedVectorSpace.IsArchimedeanOVS E :=
    (OrderedVectorSpace.isArchimedeanOVS_iff_isArchimedeanLatticeGroup E).mpr inferInstance
  refine OrderedVectorSpace.orderTendsto_iff_vectorLattice.mp <|
    OrderedVectorSpace.OrderTendsto.of_forall_pos_nat_inv_smul hu fun n hn ↦ ?_
  obtain ⟨α₀, hα₀⟩ := hbound n hn
  exact ⟨α₀, fun α hα ↦ by simpa [abs_le', and_comm, neg_le] using hα₀ α hα⟩

end AlgebraicProperties

section OrderContinuity

universe u v w

/-- A map `f : E → F` between lattice-ordered abelian groups is *order continuous* if it preserves
order convergence of nonempty directed nets indexed in the universe of `E`. -/
@[expose] def IsOrderContinuous {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] (f : E → F) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
    OrderTendsto x a → OrderTendsto (f ∘ x) (f a)

/-- Unfolding characterization of `PaperLib.VectorLattice.IsOrderContinuous`. -/
@[grind =]
lemma isOrderContinuous_iff {E : Type u} {F : Type v}
    [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] {f : E → F} :
    IsOrderContinuous f ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → E) (a : E),
        OrderTendsto x a → OrderTendsto (f ∘ x) (f a) := Iff.rfl

/-- The identity map is order continuous. -/
theorem IsOrderContinuous.id {E : Type u} [AddCommGroup E] [Lattice E] :
    IsOrderContinuous (id : E → E) := fun _ _ _ _ _ _ hx ↦ hx

/-- **Universe-polymorphic Kelley lift**: an order-continuous map `f : E → F` preserves order
convergence of nets `x : Γ → E` indexed by a preorder `Γ : Type w` in any universe `w`. -/
theorem IsOrderContinuous.orderTendsto.{u', v', w'} {E : Type u'} {F : Type v'} {Γ : Type w'}
    [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] [Preorder Γ]
    {f : E → F} (hf : IsOrderContinuous f) {x : Γ → E} {a : E} (hx : OrderTendsto x a) :
    OrderTendsto (f ∘ x) (f a) := by
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := hx
  let α₀ : ↥S → Γ := fun s ↦ (hbound s.val s.property).choose
  have hα₀ : ∀ s : ↥S, ∀ α ≥ α₀ s, |x α - a| ≤ s.val :=
      fun s ↦ (hbound s.val s.property).choose_spec
  let Δ : Type u' := KelleyNetIndex S (fun s e ↦ ∃ α : Γ, α₀ s ≤ α ∧ x α = e)
  let _ : Preorder Δ :=
    { le := fun δ₁ δ₂ ↦ δ₂.bound.val ≤ δ₁.bound.val
      le_refl := fun _ ↦ le_rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ h₂.trans h₁ }
  have hneΔ : Nonempty Δ := ⟨⟨⟨s₀, hs₀⟩, x (α₀ ⟨s₀, hs₀⟩), α₀ ⟨s₀, hs₀⟩, le_rfl, rfl⟩⟩
  have hdirΔ : IsDirectedOrder Δ := ⟨fun δ₁ δ₂ ↦ by
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ δ₁.bound.property _ δ₂.bound.property
    exact ⟨⟨⟨s₃, hs₃⟩, x (α₀ ⟨s₃, hs₃⟩), α₀ ⟨s₃, hs₃⟩, le_rfl, rfl⟩, h₁, h₂⟩⟩
  have hy : OrderTendsto (fun δ : Δ ↦ δ.val) a := by
    refine ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, fun s hs ↦ ?_⟩
    refine ⟨⟨⟨s, hs⟩, x (α₀ ⟨s, hs⟩), α₀ ⟨s, hs⟩, le_rfl, rfl⟩, fun δ hδ ↦ ?_⟩
    obtain ⟨α, hα, hEq⟩ := δ.mem
    exact (hEq ▸ hα₀ δ.bound α hα).trans hδ
  obtain ⟨T, hTne, hTdir, hTglb, hTbound⟩ := hf (fun δ : Δ ↦ δ.val) a hy
  refine ⟨T, hTne, hTdir, hTglb, fun t ht ↦ ?_⟩
  obtain ⟨δ₀, hδ₀⟩ := hTbound t ht
  exact ⟨α₀ δ₀.bound, fun α hα ↦ hδ₀ ⟨δ₀.bound, x α, α, hα, rfl⟩ le_rfl⟩

/-- Composition of order-continuous maps is order continuous across arbitrary universes. -/
theorem IsOrderContinuous.comp {E : Type u} {F : Type v} {G : Type w}
    [AddCommGroup E] [Lattice E] [AddCommGroup F] [Lattice F] [AddCommGroup G] [Lattice G]
    {f : E → F} {g : F → G} (hg : IsOrderContinuous g) (hf : IsOrderContinuous f) :
    IsOrderContinuous (g ∘ f) := fun _ _ _ _ x a hx ↦ hg.orderTendsto (hf x a hx)

end OrderContinuity

section StandardRealExamples

/-- The harmonic sequence `((n + 1 : ℕ) : ℝ)⁻¹` decreases to `0` in `ℝ`. -/
theorem tendstoDown_inv_succ_real :
    TendstoDown (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 := by
  refine ⟨fun m n hmn ↦ ?_, fun _ ⟨n, hn⟩ ↦ hn ▸ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
  · exact (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
      (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1))
  · intro w hw
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hle : w ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := hw ⟨n, rfl⟩
    have hlt : ((n + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hn
    linarith

/-- The harmonic sequence `((n + 1 : ℕ) : ℝ)⁻¹` strongly order-converges to `0` in `ℝ`. -/
theorem strongOrderTendsto_inv_succ_real :
    StrongOrderTendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 := by
  refine ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹, tendstoDown_inv_succ_real, 0, fun n _ ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- The harmonic sequence `((n + 1 : ℕ) : ℝ)⁻¹` order-converges to `0` in `ℝ`. -/
theorem orderTendsto_inv_succ_real :
    OrderTendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 :=
  strongOrderTendsto_inv_succ_real.orderTendsto

/-- The identity map `id : ℝ → ℝ` is order continuous. -/
theorem isOrderContinuous_id_real : IsOrderContinuous (id : ℝ → ℝ) :=
  IsOrderContinuous.id

example : ¬ OrderTendsto (fun _ : ℕ ↦ (1 : ℝ)) 0 := fun h ↦
  one_ne_zero ((orderTendsto_const (Γ := ℕ) (1 : ℝ)).unique h)

end StandardRealExamples

end VectorLattice

namespace OrderedVectorSpace

/-- On commutative `ℓ`-groups, `OrderedVectorSpace.IsOrderContinuous` coincides with
`VectorLattice.IsOrderContinuous`. -/
theorem isOrderContinuous_iff_vectorLattice.{u, v} {X : Type u} {Y : Type v}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] {f : X → Y} :
    IsOrderContinuous f ↔ VectorLattice.IsOrderContinuous f := by
  rw [isOrderContinuous_iff, VectorLattice.isOrderContinuous_iff]
  constructor <;> intro h Γ _ _ _ x a hx
  · exact orderTendsto_iff_vectorLattice.mp (h x a (orderTendsto_iff_vectorLattice.mpr hx))
  · exact orderTendsto_iff_vectorLattice.mpr (h x a (orderTendsto_iff_vectorLattice.mp hx))

/-! ### Separation Witness: An Almost Archimedean Generating Cone That Is Not Archimedean -/

section AlmostArchimedeanCone

/-- The strict-second-coordinate half-plane cone `{(a, b) ∈ ℝ × ℝ | 0 ≤ a ∧ 0 < b} ∪ {(0, 0)}`.
Its induced partial order via `Order.WithCone almostArchCone` is directed (generating) and almost
Archimedean, yet fails the Archimedean property. -/
@[expose] def almostArchCone : AddSubmonoid (ℝ × ℝ) where
  carrier := {p : ℝ × ℝ | (0 ≤ p.1 ∧ 0 < p.2) ∨ p = 0}
  zero_mem' := Or.inr rfl
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩ | rfl
    · rcases hb with ⟨hb1, hb2⟩ | rfl
      · exact Or.inl ⟨add_nonneg ha1 hb1, add_pos ha2 hb2⟩
      · simpa using Or.inl ⟨ha1, ha2⟩
    · simpa using hb

/-- Membership characterization for `PaperLib.OrderedVectorSpace.almostArchCone`. -/
@[simp, grind =]
theorem mem_almostArchCone_iff {p : ℝ × ℝ} :
    p ∈ almostArchCone ↔ (0 ≤ p.1 ∧ 0 < p.2) ∨ p = 0 := Iff.rfl

/-- `PaperLib.OrderedVectorSpace.almostArchCone` is pointed (`C ∩ -C = {0}`). -/
theorem isPointed_almostArchCone : almostArchCone.IsPointed := by
  rintro ⟨a, b⟩ ha hna
  rw [mem_almostArchCone_iff] at ha hna
  rcases ha with ⟨_, ha2⟩ | h0
  · rcases hna with ⟨_, hnb2⟩ | hn0
    · exfalso; have hneg : -b > 0 := hnb2; linarith
    · exact neg_eq_zero.mp hn0
  · exact h0

/-- Partial order induced by the pointed cone `almostArchCone`. -/
instance instPartialOrderAlmostArchCone :
    PartialOrder (_root_.Order.WithCone almostArchCone) :=
  @_root_.Order.WithCone.instPartialOrder (ℝ × ℝ) _ almostArchCone ⟨isPointed_almostArchCone⟩

/-- Ordered additive commutative group structure on `Order.WithCone almostArchCone`. -/
instance instIsOrderedAddMonoidAlmostArchCone :
    IsOrderedAddMonoid (_root_.Order.WithCone almostArchCone) :=
  @_root_.Order.WithCone.instIsOrderedAddMonoid (ℝ × ℝ) _ almostArchCone ⟨isPointed_almostArchCone⟩

private lemma fact_isPointed_almostArchCone : Fact almostArchCone.IsPointed :=
  ⟨isPointed_almostArchCone⟩

attribute [local instance] fact_isPointed_almostArchCone

/-- Real vector space structure on `Order.WithCone almostArchCone`. -/
instance instModuleRealAlmostArchCone : Module ℝ (_root_.Order.WithCone almostArchCone) :=
  let _ : SMul ℝ (_root_.Order.WithCone almostArchCone) :=
    ⟨fun r x ↦ _root_.Order.WithCone.toCone almostArchCone
      (r • _root_.Order.WithCone.ofCone almostArchCone x)⟩
  Function.Injective.module ℝ (_root_.Order.WithCone.ofCone almostArchCone).toAddMonoidHom
    (_root_.Order.WithCone.ofCone almostArchCone).injective fun _ _ ↦ rfl

@[simp, grind =]
theorem ofCone_smul_almostArchCone (r : ℝ) (x : _root_.Order.WithCone almostArchCone) :
    _root_.Order.WithCone.ofCone almostArchCone (r • x) =
      r • _root_.Order.WithCone.ofCone almostArchCone x := rfl

@[simp, grind =]
theorem toCone_smul_almostArchCone (r : ℝ) (p : ℝ × ℝ) :
    _root_.Order.WithCone.toCone almostArchCone (r • p) =
      r • _root_.Order.WithCone.toCone almostArchCone p := rfl

/-- Monotonicity of nonnegative real scaling on `Order.WithCone almostArchCone`. -/
instance instPosSMulMonoRealAlmostArchCone :
    PosSMulMono ℝ (_root_.Order.WithCone almostArchCone) where
  smul_le_smul_of_nonneg_left {r} hr {x y} hxy := by
    rw [_root_.Order.WithCone.le_iff_sub_mem] at hxy ⊢
    rw [ofCone_smul_almostArchCone, ofCone_smul_almostArchCone, ← smul_sub, mem_almostArchCone_iff]
    rcases hr.eq_or_lt with rfl | hrpos
    · right; simp
    · rcases mem_almostArchCone_iff.mp hxy with ⟨h1, h2⟩ | h0
      · exact Or.inl ⟨mul_nonneg hrpos.le h1, mul_pos hrpos h2⟩
      · right; simp [h0]

/-- `Order.WithCone almostArchCone` is directed (generating cone). -/
theorem isDirectedOrder_almostArchCone :
    IsDirectedOrder (_root_.Order.WithCone almostArchCone) := by
  rw [_root_.Order.WithCone.isDirectedOrder_iff]
  rintro ⟨a, b⟩
  let u : ℝ := max a 0 + 1; let v : ℝ := max b 0 + 1
  refine ⟨(u, v), Or.inl ⟨by dsimp [u]; positivity, by dsimp [v]; positivity⟩,
    (u - a, v - b), Or.inl ⟨by dsimp [u]; linarith [le_max_left a 0],
      by dsimp [v]; linarith [le_max_left b 0]⟩, ?_⟩
  ext <;> simp

/-- `Order.WithCone almostArchCone` is an almost Archimedean OVS. -/
theorem isAlmostArchimedeanOVS_almostArchCone :
    IsAlmostArchimedeanOVS (_root_.Order.WithCone almostArchCone) := by
  refine ⟨fun x y h ↦ ?_⟩
  rcases hxEq : _root_.Order.WithCone.ofCone almostArchCone x with ⟨a, b⟩
  rcases hyEq : _root_.Order.WithCone.ofCone almostArchCone y with ⟨c, d⟩
  have h0 : (c, d) ∈ almostArchCone := by
    simpa [_root_.Order.WithCone.le_iff_sub_mem, hyEq] using (h 0).2
  have hmem : ∀ n : ℕ, ((n : ℝ) * a + c, (n : ℝ) * b + d) ∈ almostArchCone ∧
      (c - (n : ℝ) * a, d - (n : ℝ) * b) ∈ almostArchCone := fun n ↦ by
    have h1 := (h n).1; have h2 := (h n).2
    rw [_root_.Order.WithCone.le_iff_sub_mem, map_nsmul, map_neg, hxEq, hyEq] at h1
    rw [_root_.Order.WithCone.le_iff_sub_mem, map_nsmul, hxEq, hyEq] at h2
    exact ⟨by convert h1 using 1; ext <;> simp [sub_eq_add_neg],
      by convert h2 using 1; ext <;> simp [sub_eq_add_neg]⟩
  have harch_coord : ∀ u v : ℝ, (∀ n : ℕ, -v ≤ (n : ℝ) * u ∧ (n : ℝ) * u ≤ v) → u = 0 := by
    intro u v hb; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn⟩ := exists_nat_gt (v / (-u))
      have hmul := (div_lt_iff₀ (neg_pos.mpr hlt)).mp hn; linarith [(hb n).1]
    · obtain ⟨n, hn⟩ := exists_nat_gt (v / u)
      have hmul := (div_lt_iff₀ hgt).mp hn; linarith [(hb n).2]
  have hb0 : b = 0 := harch_coord b d fun n ↦ by
    obtain ⟨h1, h2⟩ := hmem n; rw [mem_almostArchCone_iff] at h1 h2
    have h1' : 0 ≤ (n : ℝ) * b + d := by
      rcases h1 with ⟨_, hp⟩ | hz <;> [exact hp.le; exact (congrArg _root_.Prod.snd hz).ge]
    have h2' : 0 ≤ d - (n : ℝ) * b := by
      rcases h2 with ⟨_, hp⟩ | hz <;> [exact hp.le; exact (congrArg _root_.Prod.snd hz).ge]
    exact ⟨by linarith, by linarith⟩
  have ha0 : a = 0 := by
    rcases mem_almostArchCone_iff.mp h0 with ⟨_, _⟩ | hcd0
    · refine harch_coord a c fun n ↦ ?_
      obtain ⟨h1, h2⟩ := hmem n; rw [mem_almostArchCone_iff] at h1 h2
      have h1' : 0 ≤ (n : ℝ) * a + c := by
        rcases h1 with ⟨hp, _⟩ | hz <;> [exact hp; exact (congrArg _root_.Prod.fst hz).ge]
      have h2' : 0 ≤ c - (n : ℝ) * a := by
        rcases h2 with ⟨hp, _⟩ | hz <;> [exact hp; exact (congrArg _root_.Prod.fst hz).ge]
      exact ⟨by linarith, by linarith⟩
    · have h2 := (hmem 1).2; obtain ⟨rfl, rfl⟩ := _root_.Prod.mk_eq_zero.mp hcd0
      rw [hb0, mem_almostArchCone_iff] at h2
      rcases h2 with ⟨_, hlt⟩ | hzero <;> [exact False.elim (by simp at hlt);
        simpa using congrArg _root_.Prod.fst hzero]
  apply (_root_.Order.WithCone.ofCone almostArchCone).injective
  rw [map_zero, hxEq, ha0, hb0]; rfl

private lemma not_neg_one_zero_le_zero_almostArchCone :
    ¬ _root_.Order.WithCone.toCone almostArchCone (-1, 0) ≤
      (0 : _root_.Order.WithCone almostArchCone) := by
  intro hx0
  rw [_root_.Order.WithCone.le_iff_sub_mem, map_zero, _root_.Order.WithCone.ofCone_toCone,
    mem_almostArchCone_iff] at hx0
  rcases hx0 with ⟨_, h0⟩ | hzero
  · simp at h0
  · exact absurd (congrArg _root_.Prod.fst hzero) (by norm_num)

/-- `Order.WithCone almostArchCone` is NOT an Archimedean OVS:
`n • (-1, 0) ≤ (0, 1)` for all `n > 0`, yet `¬ (-1, 0) ≤ 0`. -/
theorem not_isArchimedeanOVS_almostArchCone :
    ¬ IsArchimedeanOVS (_root_.Order.WithCone almostArchCone) := by
  intro hArch
  let x : _root_.Order.WithCone almostArchCone :=
    _root_.Order.WithCone.toCone almostArchCone (-1, 0)
  let y : _root_.Order.WithCone almostArchCone :=
    _root_.Order.WithCone.toCone almostArchCone (0, 1)
  have hbound : ∀ n : ℕ, 0 < n → n • x ≤ y := fun n _ ↦ by
    rw [_root_.Order.WithCone.le_iff_sub_mem, map_nsmul, _root_.Order.WithCone.ofCone_toCone,
      _root_.Order.WithCone.ofCone_toCone, mem_almostArchCone_iff]
    left
    change 0 ≤ (0 : ℝ) - n • (-1 : ℝ) ∧ 0 < (1 : ℝ) - n • (0 : ℝ)
    simp only [nsmul_eq_mul, mul_neg, mul_one, sub_neg_eq_add, mul_zero, sub_zero, zero_lt_one,
      and_true]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact not_neg_one_zero_le_zero_almostArchCone (hArch.le_zero_of_forall_pos_nsmul_le hbound)

private lemma neg_one_zero_le_of_pos_almostArchCone
    {z : _root_.Order.WithCone almostArchCone} (hz : 0 < z) :
    _root_.Order.WithCone.toCone almostArchCone (-1, 0) ≤ z := by
  have hz_mem : _root_.Order.WithCone.ofCone almostArchCone z ∈ almostArchCone :=
    (_root_.Order.WithCone.nonneg_iff_mem).mp hz.le
  have hz_ne : _root_.Order.WithCone.ofCone almostArchCone z ≠ 0 := fun h0 ↦
    hz.ne' ((_root_.Order.WithCone.ofCone almostArchCone).injective (h0.trans (map_zero _).symm))
  rcases mem_almostArchCone_iff.mp hz_mem with ⟨h1, h2⟩ | h0
  · rw [_root_.Order.WithCone.le_iff_sub_mem, _root_.Order.WithCone.ofCone_toCone,
      mem_almostArchCone_iff]
    exact Or.inl ⟨by simpa [_root_.Prod.fst_sub, sub_neg_eq_add] using add_nonneg h1 zero_le_one,
      by simpa [_root_.Prod.snd_sub] using h2⟩
  · exact (hz_ne h0).elim

/-- In `Order.WithCone almostArchCone`, no strictly positive net `z : Λ → X` can decrease to `0`
(`¬ TendstoDown z 0`), because `(-1, 0)` is a lower bound of `z` that is not `≤ 0`. -/
theorem not_tendstoDown_of_pos_almostArchCone {Λ : Type*} [Preorder Λ]
    (z : Λ → _root_.Order.WithCone almostArchCone) (hz : ∀ β : Λ, 0 < z β) :
    ¬ VectorLattice.TendstoDown z 0 := fun hdown ↦
  not_neg_one_zero_le_zero_almostArchCone <| hdown.isGLB.2 fun _ ⟨β, hβ⟩ ↦
    hβ ▸ neg_one_zero_le_of_pos_almostArchCone (hz β)

/-- In `Order.WithCone almostArchCone`, no cofinally nonzero nonnegative net can order-converge
to `0`. -/
theorem not_orderTendsto_zero_of_cofinal_ne_zero_almostArchCone {Γ : Type*} [Preorder Γ]
    {x : Γ → _root_.Order.WithCone almostArchCone} (hx_nonneg : ∀ α : Γ, 0 ≤ x α)
    (hx_cofinal : ∀ α₀ : Γ, ∃ α ≥ α₀, x α ≠ 0) :
    ¬ OrderTendsto x 0 := by
  intro hconv
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := hconv
  have hpos : ∀ s ∈ S, 0 < s := fun s hs ↦
    lt_of_le_of_ne (hglb.1 hs) (Ne.symm fun hs0 ↦ by
      obtain ⟨α₀, hα₀⟩ := hbound s hs
      obtain ⟨α, hα, hne⟩ := hx_cofinal α₀
      have hle := (hα₀ α hα).2
      rw [sub_zero, hs0] at hle
      exact hne (le_antisymm hle (hx_nonneg α)))
  exact not_neg_one_zero_le_zero_almostArchCone <|
    hglb.2 fun s hs ↦ neg_one_zero_le_of_pos_almostArchCone (hpos s hs)

end AlmostArchimedeanCone

end OrderedVectorSpace

end PaperLib
