module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Commutator.Basic

import Mathlib.GroupTheory.Index

/-!
# Internal Central Products of Subgroups

Two subgroups $A, B \le G$ form an *internal central product* of $G$ (`Subgroup.IsCentralProduct`)
when their elementwise product covers $G$ and every element of $A$ commutes with every element of
$B$. Equivalently, $A \sqcup B = \top$ and $B \le C_G(A)$ (or $[A, B] = \bot$). Both factors are
normal, their intersection $A \sqcap B$ lies in $Z(G)$, centralizers of joins of subgroups inside
the factors split as joins of factorwise centralizers, the ambient center splits as
$Z(G) = Z(A) \sqcup Z(B)$ (via subtype inclusions), and cardinalities satisfy
$|G| \cdot |A \sqcap B| = |A| \cdot |B|$ unconditionally in $\mathbb{N}$.

We also treat *proper central products* (`Subgroup.IsProperCentralProduct`), where both factors
strictly contain $Z(G)$ and are proper subgroups of $G$, bridging internal central products to the
external central product `Group.CentralProduct` and direct products $A \times B$, and recording
concrete nontrivial witnesses on `QuaternionGroup 2`.

## Main declarations

- **Internal central products and equivalences**: `Subgroup.IsCentralProduct`,
  `Subgroup.isCentralProduct_def`, `Subgroup.isCentralProduct_iff`,
  `Subgroup.IsCentralProduct.coe_mul_eq_univ`, `Subgroup.IsCentralProduct.commute`,
  `Subgroup.IsCentralProduct.symm`, `Subgroup.isCentralProduct_comm`,
  `Subgroup.IsCentralProduct.sup_eq_top`, `Subgroup.IsCentralProduct.le_centralizer_left`,
  `Subgroup.IsCentralProduct.le_centralizer_right`,
  `Subgroup.isCentralProduct_iff_sup_eq_top_and_commute`,
  `Subgroup.isCentralProduct_iff_sup_eq_top_and_le_centralizer`,
  `Subgroup.isCentralProduct_iff_sup_eq_top_and_commutator_eq_bot`.
- **Structural properties**: `Subgroup.IsCentralProduct.normal_left`,
  `Subgroup.IsCentralProduct.normal_right`, `Subgroup.IsCentralProduct.inf_le_center`,
  `Subgroup.IsCentralProduct.coe_mul_eq_sup_of_le`, `Subgroup.IsCentralProduct.coe_mul_comm_of_le`,
  `Subgroup.IsCentralProduct.centralizer_sup_of_le`,
  `Subgroup.IsCentralProduct.coe_mul_centralizer_eq_centralizer_sup_of_le`,
  `Subgroup.IsCentralProduct.centralizer_eq_sup_of_le_left`,
  `Subgroup.IsCentralProduct.centralizer_eq_sup_of_le_right`,
  `Subgroup.IsCentralProduct.mul_centralizer_eq_univ_of_le_left`,
  `Subgroup.IsCentralProduct.mul_centralizer_eq_univ_of_le_right`,
  `Subgroup.IsCentralProduct.center_eq_sup`, `Subgroup.IsCentralProduct.inf_le_map_center_left`,
  `Subgroup.IsCentralProduct.inf_le_map_center_right`, `Subgroup.IsCentralProduct.map_mulEquiv`,
  `Subgroup.isCentralProduct_map_mulEquiv_iff`, `Subgroup.isCentralProduct_top_center`,
  `Subgroup.isCentralProduct_center_top`, `Subgroup.isCentralProduct_of_le_center_right`,
  `Subgroup.isCentralProduct_of_le_center_left`,
  `Subgroup.isCentralProduct_of_coe_mul_eq_univ_of_le_center_right`,
  `Subgroup.isCentralProduct_subgroupOf_iff`,
  `Subgroup.isCentralProduct_subgroupOf_sup_centralizer`,
  `Subgroup.IsCentralProduct.natCard_mul_inf`,
  `Subgroup.IsCentralProduct.natCard_sup_mul_inf_of_le`.
- **Bridges to external central products and direct products**:
  `Group.CentralProduct.isCentralProduct_inl_inr`, `Subgroup.isCentralProduct_prod_inl_inr`,
  `Subgroup.range_prod_inl_inf_range_prod_inr`,
  `Subgroup.IsCentralProduct.internalDirectProductMulEquiv`,
  `Subgroup.IsCentralProduct.internalDirectProductMulEquiv_apply`,
  `Subgroup.IsCentralProduct.map_prod_internalDirectProductMulEquiv`.
- **Proper central products**: `Subgroup.IsProperCentralProduct`,
  `Subgroup.isProperCentralProduct_def`, `Subgroup.isProperCentralProduct_iff`,
  `Subgroup.IsProperCentralProduct.isCentralProduct`, `Subgroup.IsProperCentralProduct.symm`,
  `Subgroup.isProperCentralProduct_comm`,
  `Subgroup.IsProperCentralProduct.not_isMulCommutative_left`,
  `Subgroup.IsProperCentralProduct.not_isMulCommutative_right`,
  `Subgroup.IsProperCentralProduct.not_le_center_left`,
  `Subgroup.IsProperCentralProduct.not_le_center_right`,
  `Subgroup.not_isProperCentralProduct_of_le_center_left`,
  `Subgroup.not_isProperCentralProduct_of_le_center_right`,
  `Subgroup.not_isProperCentralProduct_of_isMulCommutative_left`,
  `Subgroup.not_isProperCentralProduct_of_isMulCommutative_right`,
  `Subgroup.not_isProperCentralProduct_of_isMulCommutative`,
  `Subgroup.IsProperCentralProduct.map_mulEquiv`,
  `Subgroup.isProperCentralProduct_map_mulEquiv_iff`,
  `Group.CentralProduct.isProperCentralProduct_inl_inr_iff`,
  `Group.CentralProduct.isProperCentralProduct_inl_inr`.
- **Concrete witnesses**:
  `Group.CentralProduct.isProperCentralProduct_quaternionGroup_two`,
  `Group.CentralProduct.not_isProperCentralProduct_quaternionGroup_two_bot`,
  `Subgroup.isCentralProduct_top_center_quaternionGroup_two`,
  `Subgroup.not_isProperCentralProduct_top_center_quaternionGroup_two`.

## References

* William Cocke, Ryan McCulloch, *Central Products and the Chermak-Delgado Lattice*,
  arXiv:2206.12758 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Internal Central Products and Equivalences -/

section Defs

variable {G : Type*} [Group G]

/-- Subgroups $A, B \le G$ form an *internal central product* of $G$ if their elementwise product
covers $G$ and every element of $A$ commutes with every element of $B$. -/
@[expose] def IsCentralProduct (A B : Subgroup G) : Prop :=
  (A : Set G) * (B : Set G) = Set.univ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b

/-- Definitional unfolding of `Subgroup.IsCentralProduct`. -/
theorem isCentralProduct_def (A B : Subgroup G) :
    IsCentralProduct A B =
      ((A : Set G) * (B : Set G) = Set.univ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b) := rfl

/-- Characterization of `Subgroup.IsCentralProduct A B` as `(A : Set G) * (B : Set G) = Set.univ`
together with elementwise commutativity between $A$ and $B$. -/
@[simp, grind =]
theorem isCentralProduct_iff {A B : Subgroup G} :
    IsCentralProduct A B ↔ (A : Set G) * (B : Set G) = Set.univ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b :=
  Iff.rfl

private lemma le_normalizer_of_commute {H K : Subgroup G}
    (hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k) :
    K ≤ normalizer (H : Set G) := fun k hk ↦
  mem_normalizer_iff.mpr fun h ↦ by
    refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
    · rwa [(hcomm h hh k hk).symm.eq, mul_inv_cancel_right]
    · have hba := (hcomm (k * h * k⁻¹) hh k hk).symm.eq
      have h' : h = k * h * k⁻¹ := by
        calc h = k⁻¹ * (k * h * k⁻¹ * k) := by group
          _ = k⁻¹ * (k * (k * h * k⁻¹)) := by rw [← hba]
          _ = k * h * k⁻¹ := by group
      exact h'.symm ▸ hh

variable {A B : Subgroup G}

/-- The elementwise product of the two factors of an internal central product covers the ambient
group. -/
theorem IsCentralProduct.coe_mul_eq_univ (hAB : A.IsCentralProduct B) :
    (A : Set G) * (B : Set G) = Set.univ := hAB.1

/-- Elements from the two factors of an internal central product commute. -/
theorem IsCentralProduct.commute (hAB : A.IsCentralProduct B) {a b : G} (ha : a ∈ A) (hb : b ∈ B) :
    Commute a b := hAB.2 a ha b hb

/-- Internal central products are symmetric in the two factors. -/
theorem IsCentralProduct.symm (hAB : A.IsCentralProduct B) : B.IsCentralProduct A := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun g ↦ ?_, fun b hb a ha ↦ (hAB.commute ha hb).symm⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
  exact ⟨b, hb, a, ha, (hAB.commute ha hb).symm.eq⟩

/-- Symmetry equivalence for `Subgroup.IsCentralProduct`. -/
theorem isCentralProduct_comm : A.IsCentralProduct B ↔ B.IsCentralProduct A :=
  ⟨IsCentralProduct.symm, IsCentralProduct.symm⟩

/-- The join of the two factors of an internal central product is `⊤`. -/
theorem IsCentralProduct.sup_eq_top (hAB : A.IsCentralProduct B) : A ⊔ B = ⊤ := by
  rw [eq_top_iff']
  intro g
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
  exact mul_mem_sup ha hb

/-- In an internal central product `A.IsCentralProduct B`, $B \le C_G(A)$. -/
theorem IsCentralProduct.le_centralizer_left (hAB : A.IsCentralProduct B) :
    B ≤ centralizer (A : Set G) := fun _ hb ↦
  mem_centralizer_iff.mpr fun _ ha ↦ (hAB.commute ha hb).eq

/-- In an internal central product `A.IsCentralProduct B`, $A \le C_G(B)$. -/
theorem IsCentralProduct.le_centralizer_right (hAB : A.IsCentralProduct B) :
    A ≤ centralizer (B : Set G) :=
  hAB.symm.le_centralizer_left

/-- Subgroups $A, B \le G$ form an internal central product if and only if $A \sqcup B = \top$ and
every element of $A$ commutes with every element of $B$. -/
theorem isCentralProduct_iff_sup_eq_top_and_commute :
    IsCentralProduct A B ↔ A ⊔ B = ⊤ ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  refine ⟨fun h ↦ ⟨h.sup_eq_top, h.2⟩, fun ⟨hsup, hcomm⟩ ↦ ⟨?_, hcomm⟩⟩
  rw [← coe_mul_of_right_le_normalizer_left A B (le_normalizer_of_commute hcomm), hsup, coe_top]

/-- Subgroups $A, B \le G$ form an internal central product if and only if $A \sqcup B = \top$ and
$B \le C_G(A)$. -/
theorem isCentralProduct_iff_sup_eq_top_and_le_centralizer :
    IsCentralProduct A B ↔ A ⊔ B = ⊤ ∧ B ≤ centralizer (A : Set G) := by
  rw [isCentralProduct_iff_sup_eq_top_and_commute]
  refine and_congr_right fun _ ↦ ⟨fun h _ hb ↦ mem_centralizer_iff.mpr fun _ ha ↦ (h _ ha _ hb).eq,
    fun h a ha b hb ↦ mem_centralizer_iff.mp (h hb) a ha⟩

/-- Subgroups $A, B \le G$ form an internal central product if and only if $A \sqcup B = \top$ and
$[A, B] = \bot$. -/
theorem isCentralProduct_iff_sup_eq_top_and_commutator_eq_bot :
    IsCentralProduct A B ↔ A ⊔ B = ⊤ ∧ ⁅A, B⁆ = ⊥ := by
  rw [isCentralProduct_iff_sup_eq_top_and_le_centralizer, commutator_eq_bot_iff_le_centralizer,
    le_centralizer_iff]

end Defs

/-! ### 2. Structural Properties -/

section Structure

variable {G G' : Type*} [Group G] [Group G'] {A B : Subgroup G}

/-- The left factor of an internal central product is normal in $G$. -/
theorem IsCentralProduct.normal_left (hAB : A.IsCentralProduct B) : A.Normal where
  conj_mem a ha g := by
    obtain ⟨a', ha', b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
    have hcomm : b * a = a * b := (hAB.commute ha hb).symm.eq
    have heq : (a' * b) * a * (a' * b)⁻¹ = a' * a * a'⁻¹ := by
      calc (a' * b) * a * (a' * b)⁻¹ = a' * (b * a) * b⁻¹ * a'⁻¹ := by group
        _ = a' * (a * b) * b⁻¹ * a'⁻¹ := by rw [hcomm]
        _ = a' * a * a'⁻¹ := by group
    rw [heq]
    exact mul_mem (mul_mem ha' ha) (inv_mem ha')

/-- The right factor of an internal central product is normal in $G$. -/
theorem IsCentralProduct.normal_right (hAB : A.IsCentralProduct B) : B.Normal :=
  hAB.symm.normal_left

/-- The intersection $A \sqcap B$ of an internal central product lies in the center $Z(G)$. -/
theorem IsCentralProduct.inf_le_center (hAB : A.IsCentralProduct B) : A ⊓ B ≤ center G := by
  intro x ⟨hxA, hxB⟩
  rw [mem_center_iff]
  intro g
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
  have h1 : a * x = x * a := (hAB.commute ha hxB).eq
  have h2 : b * x = x * b := (hAB.commute hxA hb).symm.eq
  calc a * b * x = a * (b * x) := mul_assoc a b x
    _ = a * (x * b) := by rw [h2]
    _ = (a * x) * b := (mul_assoc a x b).symm
    _ = (x * a) * b := by rw [h1]
    _ = x * (a * b) := mul_assoc x a b

/-- In an internal central product, the elementwise product of any subgroups $H \le A$ and
$K \le B$ is the underlying set of their join $H \sqcup K$. -/
theorem IsCentralProduct.coe_mul_eq_sup_of_le (hAB : A.IsCentralProduct B) {H K : Subgroup G}
    (hHA : H ≤ A) (hKB : K ≤ B) :
    (H : Set G) * (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) :=
  (coe_mul_of_right_le_normalizer_left H K
    (le_normalizer_of_commute fun _ hh _ hk ↦ hAB.commute (hHA hh) (hKB hk))).symm

/-- In an internal central product, the elementwise product of subgroups $H \le A$ and $K \le B$
commutes: `(H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)`. -/
theorem IsCentralProduct.coe_mul_comm_of_le (hAB : A.IsCentralProduct B) {H K : Subgroup G}
    (hHA : H ≤ A) (hKB : K ≤ B) :
    (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
  rw [hAB.coe_mul_eq_sup_of_le hHA hKB, sup_comm, hAB.symm.coe_mul_eq_sup_of_le hKB hHA]

/-- In an internal central product `A.IsCentralProduct B`, the centralizer of $H \sqcup K$ (for
$H \le A$, $K \le B$) splits as the join of $(A \sqcap C_G(H))$ and $(B \sqcap C_G(K))$. -/
theorem IsCentralProduct.centralizer_sup_of_le (hAB : A.IsCentralProduct B) {H K : Subgroup G}
    (hHA : H ≤ A) (hKB : K ≤ B) :
    centralizer ((H ⊔ K : Subgroup G) : Set G) =
      (A ⊓ centralizer (H : Set G)) ⊔ (B ⊓ centralizer (K : Set G)) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
    have haH : a ∈ centralizer (H : Set G) := mem_centralizer_iff.mpr fun h hh ↦ by
      have hgab := mem_centralizer_iff.mp hg h (mem_sup_left hh)
      have hhb := (hAB.commute (hHA hh) hb).eq
      have : (h * a) * b = (a * h) * b := by
        calc (h * a) * b = h * (a * b) := mul_assoc h a b
          _ = (a * b) * h := hgab
          _ = a * (b * h) := mul_assoc a b h
          _ = a * (h * b) := by rw [← hhb]
          _ = (a * h) * b := (mul_assoc a h b).symm
      exact mul_right_cancel this
    have hbK : b ∈ centralizer (K : Set G) := mem_centralizer_iff.mpr fun k hk ↦ by
      have hgab := mem_centralizer_iff.mp hg k (mem_sup_right hk)
      have hak := (hAB.commute ha (hKB hk)).eq
      have : a * (k * b) = a * (b * k) := by
        calc a * (k * b) = (a * k) * b := (mul_assoc a k b).symm
          _ = (k * a) * b := by rw [hak]
          _ = k * (a * b) := mul_assoc k a b
          _ = (a * b) * k := hgab
          _ = a * (b * k) := mul_assoc a b k
      exact mul_left_cancel this
    exact mul_mem_sup ⟨ha, haH⟩ ⟨hb, hbK⟩
  · refine sup_le ?_ ?_
    · rintro a ⟨haA, haH⟩
      rw [mem_centralizer_iff]
      intro x hx
      rw [← hAB.coe_mul_eq_sup_of_le hHA hKB] at hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      have h1 : h * a = a * h := mem_centralizer_iff.mp haH h hh
      have h2 : k * a = a * k := (hAB.commute haA (hKB hk)).symm.eq
      calc h * k * a = h * (k * a) := mul_assoc h k a
        _ = h * (a * k) := by rw [h2]
        _ = (h * a) * k := (mul_assoc h a k).symm
        _ = (a * h) * k := by rw [h1]
        _ = a * (h * k) := mul_assoc a h k
    · rintro b ⟨hbB, hbK⟩
      rw [mem_centralizer_iff]
      intro x hx
      rw [← hAB.coe_mul_eq_sup_of_le hHA hKB] at hx
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
      have h1 : h * b = b * h := (hAB.commute (hHA hh) hbB).eq
      have h2 : k * b = b * k := mem_centralizer_iff.mp hbK k hk
      calc h * k * b = h * (k * b) := mul_assoc h k b
        _ = h * (b * k) := by rw [h2]
        _ = (h * b) * k := (mul_assoc h b k).symm
        _ = (b * h) * k := by rw [h1]
        _ = b * (h * k) := mul_assoc b h k

/-- Set-product form of `Subgroup.IsCentralProduct.centralizer_sup_of_le`. -/
theorem IsCentralProduct.coe_mul_centralizer_eq_centralizer_sup_of_le (hAB : A.IsCentralProduct B)
    {H K : Subgroup G} (hHA : H ≤ A) (hKB : K ≤ B) :
    ((A ⊓ centralizer (H : Set G) : Subgroup G) : Set G) *
        ((B ⊓ centralizer (K : Set G) : Subgroup G) : Set G) =
      (centralizer ((H ⊔ K : Subgroup G) : Set G) : Set G) := by
  rw [hAB.coe_mul_eq_sup_of_le inf_le_left inf_le_left, hAB.centralizer_sup_of_le hHA hKB]

/-- In an internal central product `A.IsCentralProduct B`, the centralizer of any $H \le A$ splits
as $(A \sqcap C_G(H)) \sqcup B$. -/
theorem IsCentralProduct.centralizer_eq_sup_of_le_left (hAB : A.IsCentralProduct B)
    {H : Subgroup G} (hHA : H ≤ A) :
    centralizer (H : Set G) = (A ⊓ centralizer (H : Set G)) ⊔ B := by
  have h := hAB.centralizer_sup_of_le hHA (bot_le : (⊥ : Subgroup G) ≤ B)
  have hbot : centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
    rw [eq_top_iff']
    intro g
    rw [mem_centralizer_iff]
    intro x hx
    rw [SetLike.mem_coe, mem_bot] at hx
    rw [hx, one_mul, mul_one]
  rw [sup_bot_eq, hbot, inf_top_eq] at h
  exact h

/-- In an internal central product `A.IsCentralProduct B`, the centralizer of any $K \le B$ splits
as $A \sqcup (B \sqcap C_G(K))$. -/
theorem IsCentralProduct.centralizer_eq_sup_of_le_right (hAB : A.IsCentralProduct B)
    {K : Subgroup G} (hKB : K ≤ B) :
    centralizer (K : Set G) = A ⊔ (B ⊓ centralizer (K : Set G)) := by
  rw [sup_comm]
  exact hAB.symm.centralizer_eq_sup_of_le_left hKB

/-- In an internal central product `A.IsCentralProduct B`, $A \cdot C_G(H) = G$ for every
$H \le A$. -/
theorem IsCentralProduct.mul_centralizer_eq_univ_of_le_left (hAB : A.IsCentralProduct B)
    {H : Subgroup G} (hHA : H ≤ A) :
    (A : Set G) * (centralizer (H : Set G) : Set G) = Set.univ := by
  refine Set.eq_univ_of_subset ?_ hAB.coe_mul_eq_univ
  refine Set.mul_subset_mul_left fun b hb ↦ ?_
  exact mem_centralizer_iff.mpr fun h hh ↦ (hAB.commute (hHA hh) hb).eq

/-- In an internal central product `A.IsCentralProduct B`, $B \cdot C_G(K) = G$ for every
$K \le B$. -/
theorem IsCentralProduct.mul_centralizer_eq_univ_of_le_right (hAB : A.IsCentralProduct B)
    {K : Subgroup G} (hKB : K ≤ B) :
    (B : Set G) * (centralizer (K : Set G) : Set G) = Set.univ :=
  hAB.symm.mul_centralizer_eq_univ_of_le_left hKB

private lemma map_subtype_center_eq (H : Subgroup G) :
    (center H).map H.subtype = H ⊓ centralizer (H : Set G) := by
  ext x
  simp only [mem_map, mem_center_iff, mem_inf, mem_centralizer_iff, Subtype.exists, subtype_apply,
    exists_and_right, exists_eq_right]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ congrArg Subtype.val (h ⟨y, hy⟩)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun ⟨y, hy⟩ ↦ Subtype.ext (h y hy)⟩⟩

/-- The center of an internal central product splits as the join of the centers of its factors:
$Z(G) = Z(A) \sqcup Z(B)$ (viewed inside $G$ via subtype inclusions). -/
theorem IsCentralProduct.center_eq_sup (hAB : A.IsCentralProduct B) :
    center G = (center A).map A.subtype ⊔ (center B).map B.subtype := by
  have h := hAB.centralizer_sup_of_le (le_refl A) (le_refl B)
  rw [hAB.sup_eq_top, coe_top, centralizer_univ, ← map_subtype_center_eq A,
    ← map_subtype_center_eq B] at h
  exact h

/-- The intersection $A \sqcap B$ of an internal central product is contained in $Z(A)$ (viewed in
$G$). -/
theorem IsCentralProduct.inf_le_map_center_left (hAB : A.IsCentralProduct B) :
    A ⊓ B ≤ (center A).map A.subtype := by
  rw [map_subtype_center_eq]
  exact le_inf inf_le_left (inf_le_right.trans hAB.le_centralizer_left)

/-- The intersection $A \sqcap B$ of an internal central product is contained in $Z(B)$ (viewed in
$G$). -/
theorem IsCentralProduct.inf_le_map_center_right (hAB : A.IsCentralProduct B) :
    A ⊓ B ≤ (center B).map B.subtype :=
  inf_comm (a := A) (b := B) ▸ hAB.symm.inf_le_map_center_left

private lemma map_symm_map_mulEquiv (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by
  ext x
  simp

/-- Internal central products are preserved under group isomorphisms `e : G ≃* G'`. -/
theorem IsCentralProduct.map_mulEquiv (hAB : A.IsCentralProduct B) (e : G ≃* G') :
    (A.map e.toMonoidHom).IsCentralProduct (B.map e.toMonoidHom) := by
  rw [isCentralProduct_iff]
  refine ⟨Set.eq_univ_iff_forall.mpr fun y ↦ ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ (e.symm y))
    refine Set.mem_mul.mpr ⟨e a, ⟨a, ha, rfl⟩, e b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_mul, hab, e.apply_symm_apply]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hAB.commute ha hb).map e.toMonoidHom

/-- Group isomorphisms preserve and reflect `Subgroup.IsCentralProduct`. -/
theorem isCentralProduct_map_mulEquiv_iff (e : G ≃* G') :
    (A.map e.toMonoidHom).IsCentralProduct (B.map e.toMonoidHom) ↔ A.IsCentralProduct B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  rwa [map_symm_map_mulEquiv e A, map_symm_map_mulEquiv e B] at h'

/-- Every group $G$ is the trivial internal central product of $\top$ and $Z(G)$. -/
theorem isCentralProduct_top_center : (⊤ : Subgroup G).IsCentralProduct (center G) :=
  isCentralProduct_iff_sup_eq_top_and_le_centralizer.mpr
    ⟨top_sup_eq _, center_le_centralizer _⟩

/-- Every group $G$ is the trivial internal central product of $Z(G)$ and $\top$. -/
theorem isCentralProduct_center_top : (center G).IsCentralProduct (⊤ : Subgroup G) :=
  isCentralProduct_top_center.symm

/-- If $A \sqcup B = \top$ and $B \le Z(G)$, then $A$ and $B$ form an internal central product. -/
theorem isCentralProduct_of_le_center_right (hsup : A ⊔ B = ⊤) (hB : B ≤ center G) :
    A.IsCentralProduct B :=
  isCentralProduct_iff_sup_eq_top_and_le_centralizer.mpr
    ⟨hsup, hB.trans (center_le_centralizer _)⟩

/-- If $A \sqcup B = \top$ and $A \le Z(G)$, then $A$ and $B$ form an internal central product. -/
theorem isCentralProduct_of_le_center_left (hsup : A ⊔ B = ⊤) (hA : A ≤ center G) :
    A.IsCentralProduct B :=
  (isCentralProduct_of_le_center_right (sup_comm (a := A) (b := B) ▸ hsup) hA).symm

/-- If $(A : \mathrm{Set}\, G) \cdot (B : \mathrm{Set}\, G) = \mathrm{Set.univ}$ and $B \le Z(G)$,
then $A$ and $B$ form an internal central product. -/
theorem isCentralProduct_of_coe_mul_eq_univ_of_le_center_right
    (hmul : (A : Set G) * (B : Set G) = Set.univ) (hB : B ≤ center G) :
    A.IsCentralProduct B :=
  ⟨hmul, fun a _ _ hb ↦ mem_center_iff.mp (hB hb) a⟩

/-- Subgroups $A, B \le S$ form an internal central product inside $S$
(`(A.subgroupOf S).IsCentralProduct (B.subgroupOf S)`) if and only if $A \sqcup B = S$ and
every element of $A$ commutes with every element of $B$. -/
theorem isCentralProduct_subgroupOf_iff {S A B : Subgroup G} (hA : A ≤ S) (hB : B ≤ S) :
    (A.subgroupOf S).IsCentralProduct (B.subgroupOf S) ↔
      A ⊔ B = S ∧ ∀ a ∈ A, ∀ b ∈ B, Commute a b := by
  rw [isCentralProduct_iff_sup_eq_top_and_commute]
  have hsup : A.subgroupOf S ⊔ B.subgroupOf S = ⊤ ↔ A ⊔ B = S := by
    have htop : (⊤ : Subgroup S).map S.subtype = S := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
    rw [← map_subtype_inj (H := S), map_sup, map_subgroupOf_eq_of_le hA,
      map_subgroupOf_eq_of_le hB, htop]
  have hcomm :
      (∀ a ∈ A.subgroupOf S, ∀ b ∈ B.subgroupOf S, Commute a b) ↔
        (∀ a ∈ A, ∀ b ∈ B, Commute a b) := by
    constructor
    · intro h a ha b hb
      exact congrArg Subtype.val (h ⟨a, hA ha⟩ ha ⟨b, hB hb⟩ hb)
    · rintro h ⟨a, _⟩ ha ⟨b, _⟩ hb
      exact Subtype.ext (h a ha b hb)
  exact and_congr hsup hcomm

/-- For any subgroup $H \le G$, $H$ and $C_G(H)$ form an internal central product of their join
$H \sqcup C_G(H)$. -/
theorem isCentralProduct_subgroupOf_sup_centralizer (H : Subgroup G) :
    (H.subgroupOf (H ⊔ centralizer (H : Set G))).IsCentralProduct
      ((centralizer (H : Set G)).subgroupOf (H ⊔ centralizer (H : Set G))) :=
  (isCentralProduct_subgroupOf_iff le_sup_left le_sup_right).mpr
    ⟨rfl, fun a ha _ hb ↦ mem_centralizer_iff.mp hb a ha⟩

/-- Unconditional cardinality identity $|G| \cdot |A \sqcap B| = |A| \cdot |B|$ for an internal
central product `A.IsCentralProduct B`. -/
theorem IsCentralProduct.natCard_mul_inf (hAB : A.IsCentralProduct B) :
    Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have : B.Normal := hAB.normal_right
  have hindexB : B.index = B.relIndex A := by
    have h := B.relIndex_sup_right (H := A)
    rw [hAB.sup_eq_top, relIndex_top_right] at h
    exact h
  calc Nat.card G * Nat.card ↥(A ⊓ B)
      = (Nat.card B * B.index) * Nat.card ↥(A ⊓ B) := by rw [B.card_mul_index]
    _ = (B.relIndex A * Nat.card ↥(B ⊓ A)) * Nat.card B := by
        rw [hindexB, inf_comm B A]; ring
    _ = Nat.card A * Nat.card B := by rw [B.relIndex_mul_card]

/-- Unconditional cardinality identity $|H \sqcup K| \cdot |A \sqcap B| = |H| \cdot |K|$ for
subgroups $A \sqcap B \le H \le A$ and $A \sqcap B \le K \le B$ of an internal central product. -/
theorem IsCentralProduct.natCard_sup_mul_inf_of_le (hAB : A.IsCentralProduct B)
    {H K : Subgroup G} (hinfH : A ⊓ B ≤ H) (hHA : H ≤ A) (hinfK : A ⊓ B ≤ K) (hKB : K ≤ B) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(A ⊓ B) = Nat.card H * Nat.card K := by
  have hHK_inf : H ⊓ K = A ⊓ B :=
    le_antisymm (inf_le_inf hHA hKB) (le_inf hinfH hinfK)
  have hcp : (H.subgroupOf (H ⊔ K)).IsCentralProduct (K.subgroupOf (H ⊔ K)) :=
    (isCentralProduct_subgroupOf_iff le_sup_left le_sup_right).mpr
      ⟨rfl, fun _ hh _ hk ↦ hAB.commute (hHA hh) (hKB hk)⟩
  have hcard := hcp.natCard_mul_inf
  have hcardH : Nat.card ↥(H.subgroupOf (H ⊔ K)) = Nat.card H :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : H ≤ H ⊔ K)).toEquiv
  have hcardK : Nat.card ↥(K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).toEquiv
  have hinf_eq : H.subgroupOf (H ⊔ K) ⊓ K.subgroupOf (H ⊔ K) = (A ⊓ B).subgroupOf (H ⊔ K) := by
    rw [← hHK_inf]
    rfl
  have hcardInf : Nat.card ↥(H.subgroupOf (H ⊔ K) ⊓ K.subgroupOf (H ⊔ K)) = Nat.card ↥(A ⊓ B) := by
    rw [hinf_eq]
    exact Nat.card_congr (subgroupOfEquivOfLe (hinfH.trans le_sup_left)).toEquiv
  rwa [hcardH, hcardK, hcardInf] at hcard

end Structure

end Subgroup

/-! ### 3. Bridges to External Central Products and Direct Products -/

namespace Group.CentralProduct

section InternalBridge

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

/-- The canonical factor images $\iota_1(G_1)$ and $\iota_2(G_2)$ inside the external central
product `Group.CentralProduct hZ₁ hZ₂ θ` form an internal central product. -/
theorem isCentralProduct_inl_inr (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) :
    (inl hZ₁ hZ₂ θ).range.IsCentralProduct (inr hZ₁ hZ₂ θ).range := by
  rw [Subgroup.isCentralProduct_iff_sup_eq_top_and_commute]
  refine ⟨inl_range_sup_inr_range_eq_top hZ₁ hZ₂ θ, ?_⟩
  rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
  exact commute_inl_inr hZ₁ hZ₂ θ g₁ g₂

end InternalBridge

end Group.CentralProduct

namespace Subgroup

section DirectProductBridge

/-- In a direct product $G_1 \times G_2$, the canonical factor images `(MonoidHom.inl G₁ G₂).range`
and `(MonoidHom.inr G₁ G₂).range` form an internal central product. -/
theorem isCentralProduct_prod_inl_inr (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (MonoidHom.inl G₁ G₂).range.IsCentralProduct (MonoidHom.inr G₁ G₂).range := by
  rw [isCentralProduct_iff]
  refine ⟨Set.eq_univ_iff_forall.mpr fun ⟨g₁, g₂⟩ ↦ ?_, ?_⟩
  · exact ⟨(g₁, 1), ⟨g₁, rfl⟩, (1, g₂), ⟨g₂, rfl⟩, by simp⟩
  · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
    exact Prod.ext (by simp) (by simp)

/-- In a direct product $G_1 \times G_2$, the ranges of `MonoidHom.inl` and `MonoidHom.inr` have
trivial intersection. -/
theorem range_prod_inl_inf_range_prod_inr (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    (MonoidHom.inl G₁ G₂).range ⊓ (MonoidHom.inr G₁ G₂).range = ⊥ := by
  ext ⟨g₁, g₂⟩
  simp only [mem_inf, MonoidHom.mem_range, MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk.injEq,
    mem_bot, Prod.mk_eq_one]
  constructor
  · rintro ⟨⟨a, rfl, h2⟩, ⟨b, h1, rfl⟩⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨1, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- An internal central product with trivial intersection $A \sqcap B = \bot$ yields a canonical
group isomorphism $A \times B \simeq_* G$ sending $(a, b) \mapsto a b$. -/
@[expose]
noncomputable def IsCentralProduct.internalDirectProductMulEquiv (hAB : A.IsCentralProduct B)
    (hdisj : A ⊓ B = ⊥) : A × B ≃* G :=
  let f : A × B →* G :=
    { toFun := fun p ↦ (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, coe_mul]
        have hcomm : (p.2 : G) * (q.1 : G) = (q.1 : G) * (p.2 : G) :=
          (hAB.commute q.1.property p.2.property).symm.eq
        calc (p.1 : G) * (q.1 : G) * ((p.2 : G) * (q.2 : G))
            = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by group
          _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by rw [hcomm]
          _ = (p.1 : G) * (p.2 : G) * ((q.1 : G) * (q.2 : G)) := by group }
  MulEquiv.ofBijective f
    ⟨fun p q hpq ↦ by
      have hmul : (q.1 : G)⁻¹ * (p.1 : G) = (q.2 : G) * (p.2 : G)⁻¹ := by
        have hpq' : (p.1 : G) * (p.2 : G) = (q.1 : G) * (q.2 : G) := hpq
        calc (q.1 : G)⁻¹ * (p.1 : G)
            = (q.1 : G)⁻¹ * ((p.1 : G) * (p.2 : G)) * (p.2 : G)⁻¹ := by group
          _ = (q.1 : G)⁻¹ * ((q.1 : G) * (q.2 : G)) * (p.2 : G)⁻¹ := by rw [hpq']
          _ = (q.2 : G) * (p.2 : G)⁻¹ := by group
      have hmem : (q.1 : G)⁻¹ * (p.1 : G) ∈ A ⊓ B :=
        ⟨A.mul_mem (A.inv_mem q.1.property) p.1.property, hmul ▸ B.mul_mem q.2.property
            (B.inv_mem p.2.property)⟩
      rw [hdisj, mem_bot] at hmem
      have h1 : p.1 = q.1 := Subtype.ext (eq_of_inv_mul_eq_one hmem).symm
      have h2 : p.2 = q.2 := Subtype.ext (eq_of_mul_inv_eq_one (hmul.symm.trans hmem)).symm
      exact Prod.ext h1 h2,
    fun g ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (hAB.coe_mul_eq_univ ▸ Set.mem_univ g)
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩⟩

/-- Pointwise evaluation of `Subgroup.IsCentralProduct.internalDirectProductMulEquiv`. -/
@[simp, grind =]
theorem IsCentralProduct.internalDirectProductMulEquiv_apply (hAB : A.IsCentralProduct B)
    (hdisj : A ⊓ B = ⊥) (p : A × B) :
    hAB.internalDirectProductMulEquiv hdisj p = (p.1 : G) * (p.2 : G) := rfl

/-- The isomorphism `internalDirectProductMulEquiv` sends any product subgroup `X.prod Y` to the
join `X.map A.subtype ⊔ Y.map B.subtype`. -/
theorem IsCentralProduct.map_prod_internalDirectProductMulEquiv (hAB : A.IsCentralProduct B)
    (hdisj : A ⊓ B = ⊥) (X : Subgroup A) (Y : Subgroup B) :
    (X.prod Y).map (hAB.internalDirectProductMulEquiv hdisj).toMonoidHom =
      X.map A.subtype ⊔ Y.map B.subtype := by
  have hXA : X.map A.subtype ≤ A := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property
  have hYB : Y.map B.subtype ≤ B := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property
  ext g
  rw [mem_map, ← SetLike.mem_coe, ← hAB.coe_mul_eq_sup_of_le hXA hYB, Set.mem_mul]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨haX, hbY⟩, rfl⟩
    exact ⟨a, ⟨a, haX, rfl⟩, b, ⟨b, hbY, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, haX, rfl⟩, _, ⟨b, hbY, rfl⟩, rfl⟩
    exact ⟨(a, b), ⟨haX, hbY⟩, rfl⟩

end DirectProductBridge

/-! ### 4. Proper Central Products -/

section Proper

variable {G G' : Type*} [Group G] [Group G']

/-- Subgroups $A, B \le G$ form a *proper central product* of $G$ if they form an internal central
product and each factor strictly lies between $Z(G)$ and $\top$. -/
@[expose] def IsProperCentralProduct (A B : Subgroup G) : Prop :=
  A.IsCentralProduct B ∧ center G < A ∧ A < ⊤ ∧ center G < B ∧ B < ⊤

/-- Definitional unfolding of `Subgroup.IsProperCentralProduct`. -/
theorem isProperCentralProduct_def (A B : Subgroup G) :
    IsProperCentralProduct A B =
      (A.IsCentralProduct B ∧ center G < A ∧ A < ⊤ ∧ center G < B ∧ B < ⊤) := rfl

/-- Characterization of `Subgroup.IsProperCentralProduct A B`. -/
@[simp, grind =]
theorem isProperCentralProduct_iff {A B : Subgroup G} :
    IsProperCentralProduct A B ↔
      A.IsCentralProduct B ∧ center G < A ∧ A < ⊤ ∧ center G < B ∧ B < ⊤ := Iff.rfl

variable {A B : Subgroup G}

/-- Every proper central product is an internal central product. -/
theorem IsProperCentralProduct.isCentralProduct (hAB : A.IsProperCentralProduct B) :
    A.IsCentralProduct B := hAB.1

/-- Proper central products are symmetric in the two factors. -/
theorem IsProperCentralProduct.symm (hAB : A.IsProperCentralProduct B) :
    B.IsProperCentralProduct A :=
  ⟨hAB.1.symm, hAB.2.2.2.1, hAB.2.2.2.2, hAB.2.1, hAB.2.2.1⟩

/-- Symmetry equivalence for `Subgroup.IsProperCentralProduct`. -/
theorem isProperCentralProduct_comm :
    A.IsProperCentralProduct B ↔ B.IsProperCentralProduct A :=
  ⟨IsProperCentralProduct.symm, IsProperCentralProduct.symm⟩

/-- The left factor of a proper central product is noncommutative. -/
theorem IsProperCentralProduct.not_isMulCommutative_left (hAB : A.IsProperCentralProduct B) :
    ¬ IsMulCommutative A := fun hcomm ↦ by
  have hAleZ : A ≤ center G := by
    intro a ha
    rw [mem_center_iff]
    intro g
    obtain ⟨a', ha', b, hb, rfl⟩ := Set.mem_mul.mp (hAB.1.coe_mul_eq_univ ▸ Set.mem_univ g)
    have h1 : a' * a = a * a' :=
      congrArg Subtype.val (@mul_comm' A _ hcomm ⟨a', ha'⟩ ⟨a, ha⟩)
    have h2 : b * a = a * b := (hAB.1.commute ha hb).symm.eq
    calc a' * b * a = a' * (b * a) := mul_assoc a' b a
      _ = a' * (a * b) := by rw [h2]
      _ = (a' * a) * b := (mul_assoc a' a b).symm
      _ = (a * a') * b := by rw [h1]
      _ = a * (a' * b) := mul_assoc a a' b
  exact hAB.2.1.not_ge hAleZ

/-- The right factor of a proper central product is noncommutative. -/
theorem IsProperCentralProduct.not_isMulCommutative_right (hAB : A.IsProperCentralProduct B) :
    ¬ IsMulCommutative B := hAB.symm.not_isMulCommutative_left

/-- The left factor of a proper central product is not contained in $Z(G)$. -/
theorem IsProperCentralProduct.not_le_center_left (hAB : A.IsProperCentralProduct B) :
    ¬ A ≤ center G := hAB.2.1.not_ge

/-- The right factor of a proper central product is not contained in $Z(G)$. -/
theorem IsProperCentralProduct.not_le_center_right (hAB : A.IsProperCentralProduct B) :
    ¬ B ≤ center G := hAB.2.2.2.1.not_ge

/-- No subgroup contained in $Z(G)$ can be the left factor of a proper central product. -/
theorem not_isProperCentralProduct_of_le_center_left (hA : A ≤ center G) :
    ¬ A.IsProperCentralProduct B := fun h ↦ h.not_le_center_left hA

/-- No subgroup contained in $Z(G)$ can be the right factor of a proper central product. -/
theorem not_isProperCentralProduct_of_le_center_right (hB : B ≤ center G) :
    ¬ A.IsProperCentralProduct B := fun h ↦ h.not_le_center_right hB

/-- No commutative subgroup can be the left factor of a proper central product. -/
theorem not_isProperCentralProduct_of_isMulCommutative_left [IsMulCommutative A] :
    ¬ A.IsProperCentralProduct B := fun h ↦ h.not_isMulCommutative_left inferInstance

/-- No commutative subgroup can be the right factor of a proper central product. -/
theorem not_isProperCentralProduct_of_isMulCommutative_right [IsMulCommutative B] :
    ¬ A.IsProperCentralProduct B := fun h ↦ h.not_isMulCommutative_right inferInstance

/-- A commutative group admits no proper central product decomposition. -/
theorem not_isProperCentralProduct_of_isMulCommutative [IsMulCommutative G] :
    ¬ A.IsProperCentralProduct B :=
  not_isProperCentralProduct_of_le_center_left (center_eq_top (G := G) ▸ le_top)

private lemma map_center_mulEquiv (e : G ≃* G') :
    (center G).map e.toMonoidHom = center G' := by
  ext y
  rw [mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, mem_center_iff.mpr fun a ↦
    e.injective (by simpa using mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  refine mem_center_iff.mpr fun b ↦ ?_
  calc b * e x = e (e.symm b * x) := by simp
    _ = e (x * e.symm b) := by rw [mem_center_iff.mp hx]
    _ = e x * b := by simp

private lemma map_strictMono_mulEquiv (e : G ≃* G') {H K : Subgroup G} (hHK : H < K) :
    H.map e.toMonoidHom < K.map e.toMonoidHom := by
  refine lt_of_le_of_ne (map_mono hHK.le) fun heq ↦ hHK.ne ?_
  rw [← map_symm_map_mulEquiv e H, ← map_symm_map_mulEquiv e K, heq]

/-- Proper central products are preserved under group isomorphisms `e : G ≃* G'`. -/
theorem IsProperCentralProduct.map_mulEquiv (hAB : A.IsProperCentralProduct B) (e : G ≃* G') :
    (A.map e.toMonoidHom).IsProperCentralProduct (B.map e.toMonoidHom) := by
  have htop : (⊤ : Subgroup G).map e.toMonoidHom = ⊤ := map_top_of_surjective _ e.surjective
  refine ⟨hAB.1.map_mulEquiv e, ?_, ?_, ?_, ?_⟩
  · rw [← map_center_mulEquiv e]; exact map_strictMono_mulEquiv e hAB.2.1
  · rw [← htop]; exact map_strictMono_mulEquiv e hAB.2.2.1
  · rw [← map_center_mulEquiv e]; exact map_strictMono_mulEquiv e hAB.2.2.2.1
  · rw [← htop]; exact map_strictMono_mulEquiv e hAB.2.2.2.2

/-- Group isomorphisms preserve and reflect `Subgroup.IsProperCentralProduct`. -/
theorem isProperCentralProduct_map_mulEquiv_iff (e : G ≃* G') :
    (A.map e.toMonoidHom).IsProperCentralProduct (B.map e.toMonoidHom) ↔
      A.IsProperCentralProduct B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  rwa [map_symm_map_mulEquiv e A, map_symm_map_mulEquiv e B] at h'

end Proper

end Subgroup

namespace Group.CentralProduct

section ProperBridge

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}

private lemma map_center_inl_eq (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) :
    (Subgroup.center (inl hZ₁ hZ₂ θ).range).map (inl hZ₁ hZ₂ θ).range.subtype =
      (Subgroup.center G₁).map (inl hZ₁ hZ₂ θ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, Subtype.exists, Subgroup.subtype_apply,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨⟨g₁, rfl⟩, hcomm⟩
    refine ⟨g₁, fun a ↦ (inl_injective hZ₁ hZ₂ θ) ?_, rfl⟩
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hcomm ⟨inl hZ₁ hZ₂ θ a, ⟨a, rfl⟩⟩)
  · rintro ⟨g₁, hg₁, rfl⟩
    refine ⟨⟨g₁, rfl⟩, ?_⟩
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, ← map_mul, ← map_mul, hg₁ a])

private lemma map_center_inr_eq (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) :
    (Subgroup.center (inr hZ₁ hZ₂ θ).range).map (inr hZ₁ hZ₂ θ).range.subtype =
      (Subgroup.center G₂).map (inr hZ₁ hZ₂ θ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff, Subtype.exists, Subgroup.subtype_apply,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨⟨g₂, rfl⟩, hcomm⟩
    refine ⟨g₂, fun b ↦ (inr_injective hZ₁ hZ₂ θ) ?_, rfl⟩
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hcomm ⟨inr hZ₁ hZ₂ θ b, ⟨b, rfl⟩⟩)
  · rintro ⟨g₂, hg₂, rfl⟩
    refine ⟨⟨g₂, rfl⟩, ?_⟩
    rintro ⟨_, ⟨b, rfl⟩⟩
    exact Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, ← map_mul, ← map_mul, hg₂ b])

private lemma map_inl_eq_map_inr (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) :
    Z₁.map (inl hZ₁ hZ₂ θ) = Z₂.map (inr hZ₁ hZ₂ θ) := by
  ext x
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨z₁, hz₁, rfl⟩
    exact ⟨(θ ⟨z₁, hz₁⟩ : G₂), (θ ⟨z₁, hz₁⟩).property,
        (inl_coe_eq_inr_theta hZ₁ hZ₂ θ ⟨z₁, hz₁⟩).symm⟩
  · rintro ⟨z₂, hz₂, rfl⟩
    refine ⟨(θ.symm ⟨z₂, hz₂⟩ : G₁), (θ.symm ⟨z₂, hz₂⟩).property, ?_⟩
    simpa using inl_coe_eq_inr_theta hZ₁ hZ₂ θ (θ.symm ⟨z₂, hz₂⟩)

private lemma center_eq_map_inl_sup_map_inr (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    Subgroup.center (CentralProduct hZ₁ hZ₂ θ) =
      (Subgroup.center G₁).map (inl hZ₁ hZ₂ θ) ⊔ (Subgroup.center G₂).map (inr hZ₁ hZ₂ θ) := by
  rw [(isCentralProduct_inl_inr hZ₁ hZ₂ θ).center_eq_sup,
    map_center_inl_eq hZ₁ hZ₂ θ, map_center_inr_eq hZ₁ hZ₂ θ]

/-- The canonical factor images $\iota_1(G_1)$ and $\iota_2(G_2)$ inside `Group.CentralProduct`
form a proper central product if and only if $Z_1 = Z(G_1)$, $Z_2 = Z(G_2)$, and both $G_1$ and
$G_2$ are noncommutative. -/
theorem isProperCentralProduct_inl_inr_iff (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    (inl hZ₁ hZ₂ θ).range.IsProperCentralProduct (inr hZ₁ hZ₂ θ).range ↔
      Z₁ = Subgroup.center G₁ ∧ Z₂ = Subgroup.center G₂ ∧
        ¬ IsMulCommutative G₁ ∧ ¬ IsMulCommutative G₂ := by
  constructor
  · intro h
    have hZ₂_le : Subgroup.center G₂ ≤ Z₂ := by
      intro z₂ hz₂
      have hmem : inr hZ₁ hZ₂ θ z₂ ∈ (inl hZ₁ hZ₂ θ).range ⊓ (inr hZ₁ hZ₂ θ).range := by
        refine ⟨h.2.1.le ?_, ⟨z₂, rfl⟩⟩
        rw [center_eq_map_inl_sup_map_inr]
        exact Subgroup.mem_sup_right ⟨z₂, hz₂, rfl⟩
      rw [inl_range_inf_inr_range, map_inl_eq_map_inr] at hmem
      obtain ⟨w, hw, heq⟩ := hmem
      exact (inr_injective hZ₁ hZ₂ θ heq) ▸ hw
    have hZ₁_le : Subgroup.center G₁ ≤ Z₁ := by
      intro z₁ hz₁
      have hmem : inl hZ₁ hZ₂ θ z₁ ∈ (inl hZ₁ hZ₂ θ).range ⊓ (inr hZ₁ hZ₂ θ).range := by
        refine ⟨⟨z₁, rfl⟩, h.2.2.2.1.le ?_⟩
        rw [center_eq_map_inl_sup_map_inr]
        exact Subgroup.mem_sup_left ⟨z₁, hz₁, rfl⟩
      rw [inl_range_inf_inr_range] at hmem
      obtain ⟨w, hw, heq⟩ := hmem
      exact (inl_injective hZ₁ hZ₂ θ heq) ▸ hw
    have hnc₁ : ¬ IsMulCommutative G₁ := fun hc ↦ h.not_isMulCommutative_left <|
      ⟨⟨fun a b ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul,
          @mul_comm' G₁ _ hc x y]⟩⟩
    have hnc₂ : ¬ IsMulCommutative G₂ := fun hc ↦ h.not_isMulCommutative_right <|
      ⟨⟨fun a b ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := a.property; obtain ⟨y, hy⟩ := b.property
        rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hx, ← hy, ← map_mul, ← map_mul,
          @mul_comm' G₂ _ hc x y]⟩⟩
    exact ⟨le_antisymm hZ₁ hZ₁_le, le_antisymm hZ₂ hZ₂_le, hnc₁, hnc₂⟩
  · rintro ⟨hZ₁_eq, hZ₂_eq, hnc₁, hnc₂⟩
    have hmap₁ : Z₁.map (inl hZ₁ hZ₂ θ) = (Subgroup.center G₁).map (inl hZ₁ hZ₂ θ) :=
      congrArg (Subgroup.map (inl hZ₁ hZ₂ θ)) hZ₁_eq
    have hmap₂ : Z₂.map (inr hZ₁ hZ₂ θ) = (Subgroup.center G₂).map (inr hZ₁ hZ₂ θ) :=
      congrArg (Subgroup.map (inr hZ₁ hZ₂ θ)) hZ₂_eq
    have hZ_eq₁ : Subgroup.center (CentralProduct hZ₁ hZ₂ θ) =
        (Subgroup.center G₁).map (inl hZ₁ hZ₂ θ) := by
      rw [center_eq_map_inl_sup_map_inr, ← hmap₂, ← map_inl_eq_map_inr, hmap₁, sup_idem]
    have hZ_eq₂ : Subgroup.center (CentralProduct hZ₁ hZ₂ θ) =
        (Subgroup.center G₂).map (inr hZ₁ hZ₂ θ) := by
      rw [center_eq_map_inl_sup_map_inr, ← hmap₁, map_inl_eq_map_inr, hmap₂, sup_idem]
    have hlt₁ : Subgroup.center (CentralProduct hZ₁ hZ₂ θ) < (inl hZ₁ hZ₂ θ).range := by
      rw [hZ_eq₁]
      refine lt_of_le_of_ne (fun _ ⟨z, _, hz⟩ ↦ hz ▸ ⟨z, rfl⟩) fun heq ↦ hnc₁ ?_
      rw [← Subgroup.center_eq_top_iff, Subgroup.eq_top_iff']
      intro g₁
      obtain ⟨z₁, hz₁, hzeq⟩ : inl hZ₁ hZ₂ θ g₁ ∈ (Subgroup.center G₁).map (inl hZ₁ hZ₂ θ) :=
        heq ▸ ⟨g₁, rfl⟩
      exact (inl_injective hZ₁ hZ₂ θ hzeq) ▸ hz₁
    have hlt₂ : Subgroup.center (CentralProduct hZ₁ hZ₂ θ) < (inr hZ₁ hZ₂ θ).range := by
      rw [hZ_eq₂]
      refine lt_of_le_of_ne (fun _ ⟨z, _, hz⟩ ↦ hz ▸ ⟨z, rfl⟩) fun heq ↦ hnc₂ ?_
      rw [← Subgroup.center_eq_top_iff, Subgroup.eq_top_iff']
      intro g₂
      obtain ⟨z₂, hz₂, hzeq⟩ : inr hZ₁ hZ₂ θ g₂ ∈ (Subgroup.center G₂).map (inr hZ₁ hZ₂ θ) :=
        heq ▸ ⟨g₂, rfl⟩
      exact (inr_injective hZ₁ hZ₂ θ hzeq) ▸ hz₂
    have htop₁ : (inl hZ₁ hZ₂ θ).range < ⊤ :=
      lt_of_le_of_ne le_top fun heq ↦ hlt₂.not_ge <| by
        have hle : (inr hZ₁ hZ₂ θ).range ≤ (inl hZ₁ hZ₂ θ).range ⊓ (inr hZ₁ hZ₂ θ).range :=
          le_inf (heq ▸ le_top) le_rfl
        rwa [inl_range_inf_inr_range, hmap₁, ← hZ_eq₁] at hle
    have htop₂ : (inr hZ₁ hZ₂ θ).range < ⊤ :=
      lt_of_le_of_ne le_top fun heq ↦ hlt₁.not_ge <| by
        have hle : (inl hZ₁ hZ₂ θ).range ≤ (inl hZ₁ hZ₂ θ).range ⊓ (inr hZ₁ hZ₂ θ).range :=
          le_inf le_rfl (heq ▸ le_top)
        rwa [inl_range_inf_inr_range, hmap₁, ← hZ_eq₁] at hle
    exact ⟨isCentralProduct_inl_inr hZ₁ hZ₂ θ, hlt₁, htop₁, hlt₂, htop₂⟩

/-- If $Z_1 = Z(G_1)$, $Z_2 = Z(G_2)$, and both $G_1$ and $G_2$ are noncommutative, then the
canonical factor images inside `Group.CentralProduct hZ₁ hZ₂ θ` form a proper central product. -/
theorem isProperCentralProduct_inl_inr (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (hZ₁_eq : Z₁ = Subgroup.center G₁) (hZ₂_eq : Z₂ = Subgroup.center G₂)
    (hnc₁ : ¬ IsMulCommutative G₁) (hnc₂ : ¬ IsMulCommutative G₂) :
    (inl hZ₁ hZ₂ θ).range.IsProperCentralProduct (inr hZ₁ hZ₂ θ).range :=
  (isProperCentralProduct_inl_inr_iff hZ₁ hZ₂ θ).mpr ⟨hZ₁_eq, hZ₂_eq, hnc₁, hnc₂⟩

end ProperBridge

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Positive witness: the central product of `QuaternionGroup 2` with itself along its center
admits a proper central product decomposition into its two canonical factors. -/
theorem isProperCentralProduct_quaternionGroup_two :
    (inl (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (QuaternionGroup 2)))
        (MulEquiv.refl _)).range.IsProperCentralProduct
      (inr (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _)).range := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnc : ¬ IsMulCommutative (QuaternionGroup 2) :=
    isExtraspecialPGroup_two_quaternionGroup_two.not_isMulCommutative
  exact isProperCentralProduct_inl_inr (le_refl _) (le_refl _) (MulEquiv.refl _) rfl rfl hnc hnc

/-- Sharpness witness: forming `Group.CentralProduct` of `QuaternionGroup 2` with itself along
the trivial subgroup `⊥` yields an internal central product that is not a proper central product,
because the ambient center is not contained in either factor. -/
theorem not_isProperCentralProduct_quaternionGroup_two_bot :
    ¬ (inl (bot_le : (⊥ : Subgroup (QuaternionGroup 2)) ≤ Subgroup.center (QuaternionGroup 2))
        (bot_le : (⊥ : Subgroup (QuaternionGroup 2)) ≤ Subgroup.center (QuaternionGroup 2))
        (MulEquiv.refl _)).range.IsProperCentralProduct
      (inr (bot_le : (⊥ : Subgroup (QuaternionGroup 2)) ≤ Subgroup.center (QuaternionGroup 2))
        (bot_le : (⊥ : Subgroup (QuaternionGroup 2)) ≤ Subgroup.center (QuaternionGroup 2))
        (MulEquiv.refl _)).range := by
  rw [isProperCentralProduct_inl_inr_iff]
  rintro ⟨hbot, -, -, -⟩
  have hcard : Nat.card ↥(Subgroup.center (QuaternionGroup 2)) = 2 :=
    (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
  rw [← hbot, Subgroup.card_bot] at hcard
  omega

end Witnesses

end Group.CentralProduct

namespace Subgroup

section Witnesses

/-- Trivial-factor witness: in `QuaternionGroup 2`, `⊤` and `center (QuaternionGroup 2)` form an
internal central product. -/
theorem isCentralProduct_top_center_quaternionGroup_two :
    (⊤ : Subgroup (QuaternionGroup 2)).IsCentralProduct (center (QuaternionGroup 2)) :=
  isCentralProduct_top_center

/-- Negative witness: in `QuaternionGroup 2`, `⊤` and `center (QuaternionGroup 2)` do not form a
proper central product. -/
theorem not_isProperCentralProduct_top_center_quaternionGroup_two :
    ¬ (⊤ : Subgroup (QuaternionGroup 2)).IsProperCentralProduct (center (QuaternionGroup 2)) :=
  not_isProperCentralProduct_of_le_center_right le_rfl

end Witnesses

end Subgroup
