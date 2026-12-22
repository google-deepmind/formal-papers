module

public import PaperLib.GroupTheory.Factorization.Basic
public import PaperLib.GroupTheory.PGroup.Extraspecial

/-!
# Internal Central Products of Subgroups and Equivalence with External Central Products

This module develops the theory of **internal central products** of subgroups (`G = H ∘ K` and
local central products `S = H ∘ K`), without any ambient finiteness assumptions, and bridges the
internal theory to `Group.CentralProduct` from `PaperLib.GroupTheory.PGroup.Extraspecial`.

1. **Definitions, lattice characterizations, and basic bridges**:
   `Subgroup.IsInternalCentralProduct` and `Subgroup.IsInternalLocalCentralProduct`, elementwise
   and join characterizations (`H ⊔ K = ⊤` with elementwise commutation), symmetry, boundary laws
   (`⊥`, `⊤`, `center G`), ambient-subgroup reduction via `Subgroup.subgroupOf`, and bridges to
   `Subgroup.IsFactorization` and `Subgroup.IsLocalFactorization`.
2. **Structure theory and factor centers (Robinson, §5.3)**: elementwise commutation, normality of
   both factors (`normal_left`, `normal_right`, and local `subgroupOf` variants), central overlap
   containments (`H ⊓ K ≤ (center H).map H.subtype`, `H ⊓ K ≤ (center K).map K.subtype`,
   `H ⊓ K ≤ center G`), identification of factor centers with `H ⊓ center G` and `K ⊓ center G`,
   local central-product decomposition of `center G` (`center G = Z(H) ⊔ Z(K)`), homomorphic
   functoriality, isomorphism invariance, and unconditional `Cardinal.mk` and `Nat.card` overlap
   identities.
3. **External vs. internal central product equivalence**: the canonical embeddings into
   `Group.CentralProduct hZ₁ hZ₂ θ` realize an internal central product
   (`Group.CentralProduct.isInternalCentralProduct_inl_range_inr_range`); conversely, every internal
   central product `H.IsInternalCentralProduct K` of `G` induces a canonical overlap isomorphism
   `Subgroup.centralOverlapEquiv H K` between `(H ⊓ K).subgroupOf H` and `(H ⊓ K).subgroupOf K` and
   an explicit isomorphism `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct` onto
   `Group.CentralProduct`, constructed from multiplication `(h, k) ↦ (h : G) * (k : G)` with kernel
   `Subgroup.centralProductDiag`.
4. **Domain-authentic witnesses and sharpness**: a non-direct central product `D₄ ∘ D₄` of order
   `32` built from two copies of `DihedralGroup 4` along their order-`2` centers, together with
   negative sharpness witnesses in `DihedralGroup 4` separating `IsFactorization`, mutual
   commutation `⁅C, D⁆ = ⊥`, and `IsInternalCentralProduct`.

## Main declarations

- **Definitions and bridges**:
  `Subgroup.IsInternalCentralProduct`, `Subgroup.isInternalCentralProduct_def`,
  `Subgroup.isInternalCentralProduct_iff`,
  `Subgroup.isInternalCentralProduct_iff_exists_mul_eq_and_commute`,
  `Subgroup.isInternalCentralProduct_iff_sup_eq_top_and_commute`,
  `Subgroup.IsInternalCentralProduct.isFactorization`,
  `Subgroup.IsInternalCentralProduct.symm`, `Subgroup.isInternalCentralProduct_comm`,
  `Subgroup.IsInternalCentralProduct.of_commutator_eq_bot`,
  `Subgroup.IsInternalCentralProduct.of_sup_eq_top_of_commutator_eq_bot`,
  `Subgroup.IsInternalCentralProduct.of_sup_eq_top_of_commute`,
  `Subgroup.bot_isInternalCentralProduct_iff`, `Subgroup.isInternalCentralProduct_bot_iff`,
  `Subgroup.top_isInternalCentralProduct_iff`, `Subgroup.isInternalCentralProduct_top_iff`,
  `Subgroup.IsInternalLocalCentralProduct`, `Subgroup.isInternalLocalCentralProduct_def`,
  `Subgroup.isInternalLocalCentralProduct_iff`,
  `Subgroup.IsInternalLocalCentralProduct.isLocalFactorization`,
  `Subgroup.IsInternalLocalCentralProduct.symm`,
  `Subgroup.isInternalLocalCentralProduct_comm`,
  `Subgroup.IsInternalLocalCentralProduct.of_commutator_eq_bot`,
  `Subgroup.isInternalLocalCentralProduct_top_iff`,
  `Subgroup.isInternalLocalCentralProduct_iff_isInternalCentralProduct_subgroupOf`,
  `Subgroup.IsInternalLocalCentralProduct.isInternalCentralProduct_subgroupOf`,
  `Subgroup.isInternalLocalCentralProduct_iff_sup_eq_and_commute`.
- **Structure theory and center decomposition**:
  `Subgroup.IsInternalCentralProduct.commute_of_mem`,
  `Subgroup.IsInternalLocalCentralProduct.commute_of_mem`,
  `Subgroup.IsInternalCentralProduct.normal_left`,
  `Subgroup.IsInternalCentralProduct.normal_right`,
  `Subgroup.IsInternalLocalCentralProduct.normal_left_subgroupOf`,
  `Subgroup.IsInternalLocalCentralProduct.normal_right_subgroupOf`,
  `Subgroup.IsInternalCentralProduct.inf_subgroupOf_left_le_center`,
  `Subgroup.IsInternalCentralProduct.inf_subgroupOf_right_le_center`,
  `Subgroup.IsInternalCentralProduct.inf_le_center_left`,
  `Subgroup.IsInternalCentralProduct.inf_le_center_right`,
  `Subgroup.IsInternalCentralProduct.inf_le_center`,
  `Subgroup.IsInternalCentralProduct.map_subtype_center_left`,
  `Subgroup.IsInternalCentralProduct.map_subtype_center_right`,
  `Subgroup.IsInternalCentralProduct.isInternalLocalCentralProduct_center`,
  `Subgroup.IsInternalCentralProduct.isLocalFactorization_center`,
  `Subgroup.IsInternalCentralProduct.center_eq_sup_center_factors`,
  `Subgroup.IsInternalCentralProduct.isMulCommutative`,
  `Subgroup.IsInternalCentralProduct.map_of_surjective`,
  `Subgroup.IsInternalCentralProduct.quotient`,
  `Subgroup.isInternalCentralProduct_map_mulEquiv_iff`,
  `Subgroup.IsInternalCentralProduct.cardinal_mk_mul_inf`,
  `Subgroup.IsInternalCentralProduct.natCard_mul_inf`.
- **External vs. internal central product equivalence**:
  `Group.CentralProduct.isInternalCentralProduct_inl_range_inr_range`,
  `Subgroup.centralOverlapEquiv`, `Subgroup.centralOverlapEquiv_def`,
  `Subgroup.coe_centralOverlapEquiv`, `Subgroup.coe_centralOverlapEquiv_symm`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_symm_mkHom`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_symm_inl`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_symm_inr`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_coe_left`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_coe_right`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_map_left`,
  `Subgroup.IsInternalCentralProduct.mulEquivCentralProduct_map_right`.
- **Domain-authentic witnesses and sharpness**:
  `Group.CentralProduct.dihedralGroup_four_centralProduct_witness`,
  `Subgroup.dihedralGroup_four_isFactorization_not_internalCentralProduct_witness`,
  `Subgroup.dihedralGroup_four_commuting_not_internalCentralProduct_witness`.

## References

* Fabio Bagarello, Yanga Bavuma, Francesco G. Russo, *On the Pauli group on 2-qubits in
  dynamical systems with pseudofermions*, arXiv:2308.05185 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Pointwise commutatorElement

namespace Subgroup

/-! ### 1. Definitions, Characterizations, Boundary Laws, and Factorization Bridges -/

section Definitions

variable {G : Type*} [Group G]

/-- Two subgroups `H, K ≤ G` form an *internal central product* of `G` (`G = H ∘ K`) if their
pointwise product covers `G` and their mutual commutator subgroup `⁅H, K⁆` is trivial. -/
class IsInternalCentralProduct (H K : Subgroup G) : Prop where
  /-- Pointwise product of `H` and `K` equals `Set.univ`. -/
  mul_eq_univ : (H : Set G) * (K : Set G) = Set.univ
  /-- Elements of `H` and `K` commute pairwise (`⁅H, K⁆ = ⊥`). -/
  commutator_eq_bot : ⁅H, K⁆ = ⊥

/-- Defining pointwise-product and commutator characterization of
`Subgroup.IsInternalCentralProduct`. -/
theorem isInternalCentralProduct_def (H K : Subgroup G) :
    H.IsInternalCentralProduct K ↔ (H : Set G) * (K : Set G) = Set.univ ∧ ⁅H, K⁆ = ⊥ :=
  ⟨fun h ↦ ⟨h.mul_eq_univ, h.commutator_eq_bot⟩, fun ⟨hmul, hcomm⟩ ↦ ⟨hmul, hcomm⟩⟩

/-- Canonical characterization of `Subgroup.IsInternalCentralProduct`. -/
@[simp, grind =]
theorem isInternalCentralProduct_iff {H K : Subgroup G} :
    H.IsInternalCentralProduct K ↔ (H : Set G) * (K : Set G) = Set.univ ∧ ⁅H, K⁆ = ⊥ :=
  isInternalCentralProduct_def H K

private lemma commutator_eq_bot_iff_forall_commute {H K : Subgroup G} :
    ⁅H, K⁆ = ⊥ ↔ ∀ h ∈ H, ∀ k ∈ K, Commute h k := by
  rw [commutator_eq_bot_iff_le_centralizer]
  refine ⟨fun hle h hh k hk ↦ (mem_centralizer_iff.mp (hle hh) k hk).symm,
    fun hcomm h hh ↦ mem_centralizer_iff.mpr fun k hk ↦ (hcomm h hh k hk).eq.symm⟩

/-- Elementwise decomposition and commutation characterization of
`Subgroup.IsInternalCentralProduct`. -/
theorem isInternalCentralProduct_iff_exists_mul_eq_and_commute {H K : Subgroup G} :
    H.IsInternalCentralProduct K ↔
      (∀ g : G, ∃ h ∈ H, ∃ k ∈ K, h * k = g) ∧ ∀ h ∈ H, ∀ k ∈ K, Commute h k := by
  rw [isInternalCentralProduct_iff, ← isFactorization_iff, isFactorization_iff_exists_mul_eq,
    commutator_eq_bot_iff_forall_commute]

/-- Every internal central product `H.IsInternalCentralProduct K` is in particular a global
factorization `H.IsFactorization K`. -/
theorem IsInternalCentralProduct.isFactorization {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : H.IsFactorization K :=
  ⟨h.mul_eq_univ⟩

/-- Internal central product is symmetric in its two factors. -/
theorem IsInternalCentralProduct.symm {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : K.IsInternalCentralProduct H :=
  ⟨h.isFactorization.symm.mul_eq_univ, (commutator_comm K H).trans h.commutator_eq_bot⟩

/-- Symmetry equivalence for `Subgroup.IsInternalCentralProduct`. -/
theorem isInternalCentralProduct_comm {H K : Subgroup G} :
    H.IsInternalCentralProduct K ↔ K.IsInternalCentralProduct H :=
  ⟨IsInternalCentralProduct.symm, IsInternalCentralProduct.symm⟩

/-- Construct an internal central product from a global factorization `H.IsFactorization K` and
vanishing mutual commutator `⁅H, K⁆ = ⊥`. -/
theorem IsInternalCentralProduct.of_commutator_eq_bot {H K : Subgroup G}
    (hf : H.IsFactorization K) (hc : ⁅H, K⁆ = ⊥) : H.IsInternalCentralProduct K :=
  ⟨hf.mul_eq_univ, hc⟩

/-- Construct an internal central product from `H ⊔ K = ⊤` and vanishing mutual commutator
`⁅H, K⁆ = ⊥`. -/
theorem IsInternalCentralProduct.of_sup_eq_top_of_commutator_eq_bot {H K : Subgroup G}
    (hsup : H ⊔ K = ⊤) (hc : ⁅H, K⁆ = ⊥) : H.IsInternalCentralProduct K := by
  have hnorm : H ≤ normalizer (K : Set G) :=
    (commutator_eq_bot_iff_le_centralizer.mp hc).trans (centralizer_le_normalizer (K : Set G))
  have hmul : (H : Set G) * (K : Set G) = Set.univ := by
    rw [← (coe_sup_eq_mul_iff_commute H K).mpr (commute_coe_of_le_normalizer_right hnorm), hsup,
      coe_top]
  exact ⟨hmul, hc⟩

/-- Construct an internal central product from `H ⊔ K = ⊤` and elementwise commutation between `H`
and `K`. -/
theorem IsInternalCentralProduct.of_sup_eq_top_of_commute {H K : Subgroup G}
    (hsup : H ⊔ K = ⊤) (hc : ∀ h ∈ H, ∀ k ∈ K, Commute h k) : H.IsInternalCentralProduct K :=
  IsInternalCentralProduct.of_sup_eq_top_of_commutator_eq_bot hsup
    (commutator_eq_bot_iff_forall_commute.mpr hc)

/-- Join and elementwise commutation characterization of `Subgroup.IsInternalCentralProduct`. -/
theorem isInternalCentralProduct_iff_sup_eq_top_and_commute {H K : Subgroup G} :
    H.IsInternalCentralProduct K ↔ H ⊔ K = ⊤ ∧ ∀ h ∈ H, ∀ k ∈ K, Commute h k :=
  ⟨fun h ↦ ⟨h.isFactorization.sup_eq_top,
      commutator_eq_bot_iff_forall_commute.mp h.commutator_eq_bot⟩,
    fun ⟨hsup, hc⟩ ↦ IsInternalCentralProduct.of_sup_eq_top_of_commute hsup hc⟩

/-- Boundary law on the left trivial factor: `⊥` and `K` form an internal central product of `G`
if and only if `K = ⊤`. -/
theorem bot_isInternalCentralProduct_iff {K : Subgroup G} :
    (⊥ : Subgroup G).IsInternalCentralProduct K ↔ K = ⊤ := by
  simp

/-- Boundary law on the right trivial factor: `H` and `⊥` form an internal central product of `G`
if and only if `H = ⊤`. -/
theorem isInternalCentralProduct_bot_iff {H : Subgroup G} :
    H.IsInternalCentralProduct ⊥ ↔ H = ⊤ := by
  rw [isInternalCentralProduct_comm, bot_isInternalCentralProduct_iff]

/-- Boundary law on the left ambient factor: `⊤` and `K` form an internal central product of `G`
if and only if `K ≤ Subgroup.center G`. -/
theorem top_isInternalCentralProduct_iff {K : Subgroup G} :
    (⊤ : Subgroup G).IsInternalCentralProduct K ↔ K ≤ center G := by
  simp

/-- Boundary law on the right ambient factor: `H` and `⊤` form an internal central product of `G`
if and only if `H ≤ Subgroup.center G`. -/
theorem isInternalCentralProduct_top_iff {H : Subgroup G} :
    H.IsInternalCentralProduct ⊤ ↔ H ≤ center G := by
  rw [isInternalCentralProduct_comm, top_isInternalCentralProduct_iff]

/-- Subgroups `H, K ≤ G` form an *internal local central product* of `S ≤ G` (`S = H ∘ K` with
`H, K ≤ S`) if both lie in `S`, their pointwise product equals `S`, and `⁅H, K⁆ = ⊥`. -/
class IsInternalLocalCentralProduct (H K S : Subgroup G) : Prop where
  /-- The left factor is contained in `S`. -/
  left_le : H ≤ S
  /-- The right factor is contained in `S`. -/
  right_le : K ≤ S
  /-- Pointwise product of `H` and `K` equals the carrier of `S`. -/
  mul_eq_coe : (H : Set G) * (K : Set G) = (S : Set G)
  /-- Elements of `H` and `K` commute pairwise (`⁅H, K⁆ = ⊥`). -/
  commutator_eq_bot : ⁅H, K⁆ = ⊥

/-- Defining conjunction characterization of `Subgroup.IsInternalLocalCentralProduct`. -/
theorem isInternalLocalCentralProduct_def (H K S : Subgroup G) :
    H.IsInternalLocalCentralProduct K S ↔
      H ≤ S ∧ K ≤ S ∧ (H : Set G) * (K : Set G) = (S : Set G) ∧ ⁅H, K⁆ = ⊥ :=
  ⟨fun h ↦ ⟨h.left_le, h.right_le, h.mul_eq_coe, h.commutator_eq_bot⟩,
    fun ⟨hH, hK, hmul, hc⟩ ↦ ⟨hH, hK, hmul, hc⟩⟩

/-- Canonical characterization of `Subgroup.IsInternalLocalCentralProduct`. -/
@[simp, grind =]
theorem isInternalLocalCentralProduct_iff {H K S : Subgroup G} :
    H.IsInternalLocalCentralProduct K S ↔
      H ≤ S ∧ K ≤ S ∧ (H : Set G) * (K : Set G) = (S : Set G) ∧ ⁅H, K⁆ = ⊥ :=
  isInternalLocalCentralProduct_def H K S

/-- Every internal local central product is a local factorization of `S`. -/
theorem IsInternalLocalCentralProduct.isLocalFactorization {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) : H.IsLocalFactorization K S :=
  ⟨h.left_le, h.right_le, h.mul_eq_coe⟩

/-- Internal local central product is symmetric in its two factors. -/
theorem IsInternalLocalCentralProduct.symm {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) : K.IsInternalLocalCentralProduct H S :=
  ⟨h.right_le, h.left_le, h.isLocalFactorization.symm.mul_eq_coe,
    (commutator_comm K H).trans h.commutator_eq_bot⟩

/-- Symmetry equivalence for `Subgroup.IsInternalLocalCentralProduct`. -/
theorem isInternalLocalCentralProduct_comm {H K S : Subgroup G} :
    H.IsInternalLocalCentralProduct K S ↔ K.IsInternalLocalCentralProduct H S :=
  ⟨IsInternalLocalCentralProduct.symm, IsInternalLocalCentralProduct.symm⟩

/-- Construct an internal local central product from a local factorization and `⁅H, K⁆ = ⊥`. -/
theorem IsInternalLocalCentralProduct.of_commutator_eq_bot {H K S : Subgroup G}
    (hf : H.IsLocalFactorization K S) (hc : ⁅H, K⁆ = ⊥) :
    H.IsInternalLocalCentralProduct K S :=
  ⟨hf.left_le, hf.right_le, hf.mul_eq_coe, hc⟩

/-- Internal local central products of `⊤` coincide with global internal central products. -/
theorem isInternalLocalCentralProduct_top_iff {H K : Subgroup G} :
    H.IsInternalLocalCentralProduct K ⊤ ↔ H.IsInternalCentralProduct K := by
  simp

private lemma commutator_subgroupOf_eq_bot_iff {H K S : Subgroup G} (hHS : H ≤ S) (hKS : K ≤ S) :
    ⁅H.subgroupOf S, K.subgroupOf S⁆ = ⊥ ↔ ⁅H, K⁆ = ⊥ := by
  have hinj : Function.Injective (Subgroup.map S.subtype) :=
    Subgroup.map_injective S.subtype_injective
  rw [← hinj.eq_iff, Subgroup.map_commutator, Subgroup.map_bot,
    Subgroup.map_subgroupOf_eq_of_le hHS, Subgroup.map_subgroupOf_eq_of_le hKS]

/-- Local-to-global bridge: for `H ≤ S` and `K ≤ S`, `H` and `K` form an internal local central
product of `S` in `G` if and only if `H.subgroupOf S` and `K.subgroupOf S` form an internal
central product of `S`. -/
theorem isInternalLocalCentralProduct_iff_isInternalCentralProduct_subgroupOf
    {H K S : Subgroup G} (hHS : H ≤ S) (hKS : K ≤ S) :
    H.IsInternalLocalCentralProduct K S ↔
      (H.subgroupOf S).IsInternalCentralProduct (K.subgroupOf S) := by
  rw [isInternalLocalCentralProduct_iff, isInternalCentralProduct_iff, and_iff_right hHS,
    and_iff_right hKS, ← isFactorization_iff,
    ← isLocalFactorization_iff_isFactorization_subgroupOf hHS hKS, isLocalFactorization_iff,
    and_iff_right hHS, and_iff_right hKS, commutator_subgroupOf_eq_bot_iff hHS hKS]

/-- View an internal local central product of `S` as a global internal central product inside
`S`. -/
theorem IsInternalLocalCentralProduct.isInternalCentralProduct_subgroupOf {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) :
    (H.subgroupOf S).IsInternalCentralProduct (K.subgroupOf S) :=
  (isInternalLocalCentralProduct_iff_isInternalCentralProduct_subgroupOf
    h.left_le h.right_le).mp h

/-- Join and elementwise commutation characterization of
`Subgroup.IsInternalLocalCentralProduct`. -/
theorem isInternalLocalCentralProduct_iff_sup_eq_and_commute {H K S : Subgroup G} :
    H.IsInternalLocalCentralProduct K S ↔ H ⊔ K = S ∧ ∀ h ∈ H, ∀ k ∈ K, Commute h k := by
  refine ⟨fun h ↦ ⟨h.isLocalFactorization.sup_eq,
      commutator_eq_bot_iff_forall_commute.mp h.commutator_eq_bot⟩, fun ⟨hsup, hc⟩ ↦ ?_⟩
  have hHS : H ≤ S := hsup ▸ le_sup_left
  have hKS : K ≤ S := hsup ▸ le_sup_right
  have hcbot : ⁅H, K⁆ = ⊥ := commutator_eq_bot_iff_forall_commute.mpr hc
  have hnorm : H ≤ normalizer (K : Set G) :=
    (commutator_eq_bot_iff_le_centralizer.mp hcbot).trans (centralizer_le_normalizer (K : Set G))
  have hmul : (H : Set G) * (K : Set G) = (S : Set G) := by
    rw [← (coe_sup_eq_mul_iff_commute H K).mpr (commute_coe_of_le_normalizer_right hnorm), hsup]
  exact ⟨hHS, hKS, hmul, hcbot⟩

end Definitions

/-! ### 2. Structure Theory, Factor Centers, Functoriality, and Cardinality -/

section StructureTheory

variable {G G' : Type*} [Group G] [Group G']

/-- Any element of `H` commutes with any element of `K` in an internal central product
`H.IsInternalCentralProduct K`. -/
theorem IsInternalCentralProduct.commute_of_mem {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) {x y : G} (hx : x ∈ H) (hy : y ∈ K) : Commute x y :=
  commutator_eq_bot_iff_forall_commute.mp h.commutator_eq_bot x hx y hy

/-- Any element of `H` commutes with any element of `K` in an internal local central product
`H.IsInternalLocalCentralProduct K S`. -/
theorem IsInternalLocalCentralProduct.commute_of_mem {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) {x y : G} (hx : x ∈ H) (hy : y ∈ K) : Commute x y :=
  commutator_eq_bot_iff_forall_commute.mp h.commutator_eq_bot x hx y hy

/-- In an internal central product `H.IsInternalCentralProduct K`, the left factor `H` is normal
in `G`. -/
theorem IsInternalCentralProduct.normal_left {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : H.Normal := by
  rw [← normalizer_eq_top_iff, eq_top_iff, ← h.isFactorization.sup_eq_top]
  have hKH : ⁅K, H⁆ = ⊥ := (commutator_comm K H).trans h.commutator_eq_bot
  exact sup_le le_normalizer
    ((commutator_eq_bot_iff_le_centralizer.mp hKH).trans (centralizer_le_normalizer (H : Set G)))

/-- In an internal central product `H.IsInternalCentralProduct K`, the right factor `K` is normal
in `G`. -/
theorem IsInternalCentralProduct.normal_right {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : K.Normal :=
  h.symm.normal_left

/-- In an internal local central product `H.IsInternalLocalCentralProduct K S`, the left factor
`H` is normal in `S` (`(H.subgroupOf S).Normal`). -/
theorem IsInternalLocalCentralProduct.normal_left_subgroupOf {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) : (H.subgroupOf S).Normal :=
  h.isInternalCentralProduct_subgroupOf.normal_left

/-- In an internal local central product `H.IsInternalLocalCentralProduct K S`, the right factor
`K` is normal in `S` (`(K.subgroupOf S).Normal`). -/
theorem IsInternalLocalCentralProduct.normal_right_subgroupOf {H K S : Subgroup G}
    (h : H.IsInternalLocalCentralProduct K S) : (K.subgroupOf S).Normal :=
  h.isInternalCentralProduct_subgroupOf.normal_right

/-- The overlap `(H ⊓ K).subgroupOf H` lies in `Subgroup.center H` in an internal central
product `H.IsInternalCentralProduct K`. -/
theorem IsInternalCentralProduct.inf_subgroupOf_left_le_center {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : (H ⊓ K).subgroupOf H ≤ center H := by
  intro x hx
  rw [mem_center_iff]
  intro y
  exact Subtype.ext (h.commute_of_mem y.property (mem_subgroupOf.mp hx).2).eq

/-- The overlap `(H ⊓ K).subgroupOf K` lies in `Subgroup.center K` in an internal central
product `H.IsInternalCentralProduct K`. -/
theorem IsInternalCentralProduct.inf_subgroupOf_right_le_center {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : (H ⊓ K).subgroupOf K ≤ center K :=
  h.symm.inf_subgroupOf_left_le_center.trans' (by rw [inf_comm])

/-- The intersection `H ⊓ K` lies in the embedded left factor center `(center H).map H.subtype`. -/
theorem IsInternalCentralProduct.inf_le_center_left {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : H ⊓ K ≤ (center H).map H.subtype := by
  simpa only [map_subgroupOf_eq_of_le (inf_le_left : H ⊓ K ≤ H)] using
    map_mono (f := H.subtype) h.inf_subgroupOf_left_le_center

/-- The intersection `H ⊓ K` lies in the embedded right factor center
`(center K).map K.subtype`. -/
theorem IsInternalCentralProduct.inf_le_center_right {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : H ⊓ K ≤ (center K).map K.subtype :=
  inf_comm H K ▸ h.symm.inf_le_center_left

/-- In an internal central product `H.IsInternalCentralProduct K`, the intersection `H ⊓ K` is
central in `G` (`H ⊓ K ≤ Subgroup.center G`). -/
theorem IsInternalCentralProduct.inf_le_center {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : H ⊓ K ≤ center G := by
  intro z ⟨hzH, hzK⟩
  have htop : centralizer ({z} : Set G) = ⊤ := by
    rw [eq_top_iff, ← h.isFactorization.sup_eq_top]
    refine sup_le (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    · exact mem_centralizer_singleton_iff.mpr (h.commute_of_mem ha hzK).eq
    · exact mem_centralizer_singleton_iff.mpr (h.commute_of_mem hzH hb).eq.symm
  exact (centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton z)

/-- In an internal central product `H.IsInternalCentralProduct K`, the embedded center of `H`
coincides with `H ⊓ Subgroup.center G`. -/
theorem IsInternalCentralProduct.map_subtype_center_left {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : (center H).map H.subtype = H ⊓ center G := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨a, haH⟩, haZ, rfl⟩
    refine ⟨haH, mem_center_iff.mpr fun g ↦ ?_⟩
    obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := h.isFactorization.exists_mul_eq g
    have hha : h₁ * a = a * h₁ := by
      simpa only [Subtype.ext_iff, coe_mul] using mem_center_iff.mp haZ ⟨h₁, hh₁⟩
    have hka : k₁ * a = a * k₁ := (h.commute_of_mem haH hk₁).eq.symm
    calc h₁ * k₁ * a = h₁ * (k₁ * a) := mul_assoc h₁ k₁ a
      _ = h₁ * (a * k₁) := by rw [hka]
      _ = (h₁ * a) * k₁ := (mul_assoc h₁ a k₁).symm
      _ = (a * h₁) * k₁ := by rw [hha]
      _ = a * (h₁ * k₁) := mul_assoc a h₁ k₁
  · rintro a ⟨haH, haZ⟩
    refine ⟨⟨a, haH⟩, mem_center_iff.mpr fun x ↦ Subtype.ext ?_, rfl⟩
    exact mem_center_iff.mp haZ x

/-- In an internal central product `H.IsInternalCentralProduct K`, the embedded center of `K`
coincides with `K ⊓ Subgroup.center G`. -/
theorem IsInternalCentralProduct.map_subtype_center_right {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) : (center K).map K.subtype = K ⊓ center G :=
  h.symm.map_subtype_center_left

/-- **Center decomposition (local central product)**: in an internal central product
`H.IsInternalCentralProduct K`, the embedded factor centers `(center H).map H.subtype` and
`(center K).map K.subtype` form an internal local central product of `Subgroup.center G`. -/
theorem IsInternalCentralProduct.isInternalLocalCentralProduct_center {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) :
    ((center H).map H.subtype).IsInternalLocalCentralProduct
      ((center K).map K.subtype) (center G) := by
  have hL : (center H).map H.subtype ≤ center G :=
    h.map_subtype_center_left.symm ▸ inf_le_right
  have hR : (center K).map K.subtype ≤ center G :=
    h.map_subtype_center_right.symm ▸ inf_le_right
  have hcomm : ⁅(center H).map H.subtype, (center K).map K.subtype⁆ = ⊥ :=
    le_bot_iff.mp (commutator_mono_left hL |>.trans (commutator_center_left _).le)
  refine ⟨hL, hR, Set.Subset.antisymm (mul_subset hL hR) fun z hz ↦ ?_, hcomm⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.isFactorization.exists_mul_eq z
  have ha_center : a ∈ (center H).map H.subtype := by
    refine ⟨⟨a, ha⟩, mem_center_iff.mpr fun ⟨x, hx⟩ ↦ Subtype.ext ?_, rfl⟩
    have hbx : (b⁻¹ : G) * x = x * b⁻¹ := (h.commute_of_mem hx (K.inv_mem hb)).eq.symm
    have hzx : x * z = z * x := mem_center_iff.mp hz x
    calc x * a = x * (z * b⁻¹) := by rw [← hab, mul_inv_cancel_right]
      _ = (x * z) * b⁻¹ := (mul_assoc x z b⁻¹).symm
      _ = (z * x) * b⁻¹ := by rw [hzx]
      _ = z * (x * b⁻¹) := mul_assoc z x b⁻¹
      _ = z * (b⁻¹ * x) := by rw [hbx]
      _ = (z * b⁻¹) * x := (mul_assoc z b⁻¹ x).symm
      _ = a * x := by rw [← hab, mul_inv_cancel_right]
  have hb_center : b ∈ (center K).map K.subtype := by
    rw [h.map_subtype_center_right]
    have haZ : a ∈ center G := hL ha_center
    have hbeq : b = a⁻¹ * z := eq_inv_mul_of_mul_eq hab
    exact ⟨hb, hbeq ▸ (center G).mul_mem ((center G).inv_mem haZ) hz⟩
  exact ⟨a, ha_center, b, hb_center, hab⟩

/-- **Center decomposition (local factorization)**: the embedded factor centers locally factor
`Subgroup.center G`. -/
theorem IsInternalCentralProduct.isLocalFactorization_center {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) :
    ((center H).map H.subtype).IsLocalFactorization
      ((center K).map K.subtype) (center G) :=
  h.isInternalLocalCentralProduct_center.isLocalFactorization

/-- **Center decomposition (join form)**: in an internal central product
`H.IsInternalCentralProduct K`, the center of `G` is the join of the embedded factor centers:
`Subgroup.center G = (Subgroup.center H).map H.subtype ⊔ (Subgroup.center K).map K.subtype`. -/
theorem IsInternalCentralProduct.center_eq_sup_center_factors {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) :
    center G = (center H).map H.subtype ⊔ (center K).map K.subtype :=
  h.isLocalFactorization_center.sup_eq.symm

/-- An internal central product of two commutative subgroups is commutative. -/
theorem IsInternalCentralProduct.isMulCommutative {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) [IsMulCommutative H] [IsMulCommutative K] :
    IsMulCommutative G := by
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := h.isFactorization.exists_mul_eq x
  obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := h.isFactorization.exists_mul_eq y
  have hh : Commute h₁ h₂ := setLike_mul_comm hh₁ hh₂
  have hk : Commute k₁ k₂ := setLike_mul_comm hk₁ hk₂
  have hc12 : Commute h₁ k₂ := h.commute_of_mem hh₁ hk₂
  have hc21 : Commute k₁ h₂ := (h.commute_of_mem hh₂ hk₁).symm
  calc (h₁ * k₁) * (h₂ * k₂)
      = h₁ * (k₁ * h₂) * k₂ := by simp only [mul_assoc]
    _ = h₁ * (h₂ * k₁) * k₂ := by rw [hc21.eq]
    _ = (h₁ * h₂) * (k₁ * k₂) := by simp only [mul_assoc]
    _ = (h₂ * h₁) * (k₂ * k₁) := by rw [hh.eq, hk.eq]
    _ = h₂ * (h₁ * k₂) * k₁ := by simp only [mul_assoc]
    _ = h₂ * (k₂ * h₁) * k₁ := by rw [hc12.eq]
    _ = (h₂ * k₂) * (h₁ * k₁) := by simp only [mul_assoc]

/-- Surjective group homomorphisms push internal central products forward. -/
theorem IsInternalCentralProduct.map_of_surjective {H K : Subgroup G} {f : G →* G'}
    (h : H.IsInternalCentralProduct K) (hf : Function.Surjective f) :
    (H.map f).IsInternalCentralProduct (K.map f) :=
  ⟨(h.isFactorization.map_of_surjective hf).mul_eq_univ,
    by rw [← map_commutator, h.commutator_eq_bot, map_bot]⟩

/-- Quotient pushforward of an internal central product modulo any normal subgroup `N ◁ G`. -/
theorem IsInternalCentralProduct.quotient {H K : Subgroup G} (h : H.IsInternalCentralProduct K)
    (N : Subgroup G) [N.Normal] :
    (H.map (QuotientGroup.mk' N)).IsInternalCentralProduct (K.map (QuotientGroup.mk' N)) :=
  h.map_of_surjective (QuotientGroup.mk'_surjective N)

/-- Group isomorphisms preserve and reflect internal central products. -/
@[grind =]
theorem isInternalCentralProduct_map_mulEquiv_iff {H K : Subgroup G} (e : G ≃* G') :
    (H.map (e : G →* G')).IsInternalCentralProduct (K.map (e : G →* G')) ↔
      H.IsInternalCentralProduct K := by
  have hinj : Function.Injective (Subgroup.map (e : G →* G')) := Subgroup.map_injective e.injective
  rw [isInternalCentralProduct_iff, isInternalCentralProduct_iff, ← isFactorization_iff,
    ← isFactorization_iff, isFactorization_map_mulEquiv_iff e, ← map_commutator,
    ← map_bot (e : G →* G'), hinj.eq_iff]

/-- **Unconditional cardinal product formula** for internal central products:
`#G * #(H ⊓ K) = #H * #K` in `Cardinal` with zero finiteness assumptions. -/
theorem IsInternalCentralProduct.cardinal_mk_mul_inf {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) :
    Cardinal.mk G * Cardinal.mk ↥(H ⊓ K) = Cardinal.mk H * Cardinal.mk K :=
  h.isFactorization.cardinal_mk_mul_inf

/-- **Unconditional `Nat.card` product formula** for internal central products:
`Nat.card G * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K`. -/
theorem IsInternalCentralProduct.natCard_mul_inf {H K : Subgroup G}
    (h : H.IsInternalCentralProduct K) :
    Nat.card G * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K :=
  h.isFactorization.card_mul_card_inf

end StructureTheory

end Subgroup

/-! ### 3. External vs. Internal Central Product Equivalence -/

namespace Group.CentralProduct

section ExternalToInternal

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
  (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)

/-- The canonical factor embeddings into the external central product
`Group.CentralProduct hZ₁ hZ₂ θ` realize an internal central product of `Group.CentralProduct`. -/
theorem isInternalCentralProduct_inl_range_inr_range :
    (inl hZ₁ hZ₂ θ).range.IsInternalCentralProduct (inr hZ₁ hZ₂ θ).range := by
  refine Subgroup.IsInternalCentralProduct.of_sup_eq_top_of_commute
    (inl_range_sup_inr_range_eq_top hZ₁ hZ₂ θ) ?_
  rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
  exact commute_inl_inr hZ₁ hZ₂ θ g₁ g₂

end ExternalToInternal

end Group.CentralProduct

namespace Subgroup

section InternalToExternal

variable {G : Type*} [Group G]

/-- Canonical identification `(H ⊓ K).subgroupOf H ≃* (H ⊓ K).subgroupOf K` induced by the
ambient intersection `H ⊓ K` of two subgroups `H, K ≤ G`. -/
def centralOverlapEquiv (H K : Subgroup G) :
    ↥((H ⊓ K).subgroupOf H) ≃* ↥((H ⊓ K).subgroupOf K) :=
  (subgroupOfEquivOfLe inf_le_left).trans (subgroupOfEquivOfLe inf_le_right).symm

/-- Definitional composition formula for `Subgroup.centralOverlapEquiv`. -/
theorem centralOverlapEquiv_def (H K : Subgroup G) :
    centralOverlapEquiv H K =
      (subgroupOfEquivOfLe inf_le_left).trans (subgroupOfEquivOfLe inf_le_right).symm := by
  rw [centralOverlapEquiv]

/-- Evaluating `Subgroup.centralOverlapEquiv H K` preserves the ambient element in `G`. -/
@[simp, grind =]
theorem coe_centralOverlapEquiv (H K : Subgroup G) (z : ↥((H ⊓ K).subgroupOf H)) :
    ((centralOverlapEquiv H K z : K) : G) = ((z : H) : G) := by
  rw [centralOverlapEquiv_def]
  rfl

/-- Evaluating `(Subgroup.centralOverlapEquiv H K).symm` preserves the ambient element in `G`. -/
@[simp, grind =]
theorem coe_centralOverlapEquiv_symm (H K : Subgroup G) (w : ↥((H ⊓ K).subgroupOf K)) :
    (((centralOverlapEquiv H K).symm w : H) : G) = ((w : K) : G) := by
  rw [centralOverlapEquiv_def]
  rfl

private def internalMulHom {H K : Subgroup G} (hHK : H.IsInternalCentralProduct K) :
    H × K →* G where
  toFun p := (p.1 : G) * (p.2 : G)
  map_one' := by simp
  map_mul' p q := by
    change ((p.1 * q.1 : H) : G) * ((p.2 * q.2 : K) : G) =
      ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G))
    simp only [coe_mul, mul_assoc]
    rw [← mul_assoc (q.1 : G) (p.2 : G),
        (hHK.commute_of_mem q.1.property p.2.property).eq, mul_assoc (p.2 : G)]

private lemma internalMulHom_surjective {H K : Subgroup G} (hHK : H.IsInternalCentralProduct K) :
    Function.Surjective (internalMulHom hHK) := fun g ↦ by
  obtain ⟨h, hh, k, hk, rfl⟩ := hHK.isFactorization.exists_mul_eq g
  exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩

private lemma ker_internalMulHom {H K : Subgroup G} (hHK : H.IsInternalCentralProduct K) :
    (internalMulHom hHK).ker =
      centralProductDiag hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) := by
  ext ⟨h, k⟩
  simp only [MonoidHom.mem_ker, internalMulHom, MonoidHom.coe_mk, OneHom.coe_mk,
    mem_centralProductDiag_iff]
  constructor
  · intro hmul
    have hinv : (h : G) = (k : G)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hkmem : (h : G) ∈ K := hinv ▸ K.inv_mem k.property
    refine ⟨⟨h, h.property, hkmem⟩, Prod.ext rfl (Subtype.ext ?_)⟩
    calc ((centralOverlapEquiv H K ⟨h, h.property, hkmem⟩ : K) : G)⁻¹
        = (h : G)⁻¹ := by simp
      _ = (k : G) := by rw [hinv, inv_inv]
  · rintro ⟨z, hz⟩
    have hh : (z : H) = h := congrArg Prod.fst hz
    have hk : (centralOverlapEquiv H K z : K)⁻¹ = k := congrArg Prod.snd hz
    rw [← hh, ← hk, coe_inv, coe_centralOverlapEquiv, mul_inv_cancel]

private noncomputable def centralProductLiftEquiv {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) :
    Group.CentralProduct hHK.inf_subgroupOf_left_le_center
      hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) ≃* G :=
  QuotientGroup.liftEquiv
    (centralProductDiag hHK.inf_subgroupOf_left_le_center
      hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K))
    (internalMulHom_surjective hHK) (ker_internalMulHom hHK).symm

/-- **Internal-to-external central product equivalence**: every internal central product
`H.IsInternalCentralProduct K` of `G` is canonically isomorphic to the external central product
`Group.CentralProduct` of `H` and `K` amalgamated over `H ⊓ K` along
`Subgroup.centralOverlapEquiv`. -/
noncomputable def IsInternalCentralProduct.mulEquivCentralProduct {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) :
    G ≃* Group.CentralProduct hHK.inf_subgroupOf_left_le_center
      hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) :=
  (centralProductLiftEquiv hHK).symm

/-- Inverse evaluation of `mulEquivCentralProduct` on `Group.CentralProduct.mkHom p` gives
`(p.1 : G) * (p.2 : G)`. Because `Group.CentralProduct.inl_apply` and `inr_apply` simplify
`inl` and `inr` to `mkHom`, tagging this lemma `@[simp, grind =]` automatically simplifies
`mulEquivCentralProduct.symm (inl h)` and `mulEquivCentralProduct.symm (inr k)` as well. -/
@[simp, grind =]
theorem IsInternalCentralProduct.mulEquivCentralProduct_symm_mkHom {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) (p : H × K) :
    hHK.mulEquivCentralProduct.symm
      (Group.CentralProduct.mkHom hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) p) =
      (p.1 : G) * (p.2 : G) := by
  rw [mulEquivCentralProduct, MulEquiv.symm_symm, centralProductLiftEquiv,
    Group.CentralProduct.mkHom_def]
  exact QuotientGroup.liftEquiv_mk _ _ _ p

/-- Inverse evaluation of `mulEquivCentralProduct` on `Group.CentralProduct.inl h` recovers
`(h : G)`. -/
theorem IsInternalCentralProduct.mulEquivCentralProduct_symm_inl {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) (h : H) :
    hHK.mulEquivCentralProduct.symm
      (Group.CentralProduct.inl hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) h) = (h : G) := by
  simp

/-- Inverse evaluation of `mulEquivCentralProduct` on `Group.CentralProduct.inr k` recovers
`(k : G)`. -/
theorem IsInternalCentralProduct.mulEquivCentralProduct_symm_inr {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) (k : K) :
    hHK.mulEquivCentralProduct.symm
      (Group.CentralProduct.inr hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) k) = (k : G) := by
  simp

/-- Forward evaluation of `mulEquivCentralProduct` on `h : H` gives `Group.CentralProduct.inl h`.
-/
theorem IsInternalCentralProduct.mulEquivCentralProduct_coe_left {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) (h : H) :
    hHK.mulEquivCentralProduct (h : G) =
      Group.CentralProduct.inl hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) h := by
  apply hHK.mulEquivCentralProduct.symm.injective
  simp

/-- Forward evaluation of `mulEquivCentralProduct` on `k : K` gives `Group.CentralProduct.inr k`.
-/
theorem IsInternalCentralProduct.mulEquivCentralProduct_coe_right {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) (k : K) :
    hHK.mulEquivCentralProduct (k : G) =
      Group.CentralProduct.inr hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K) k := by
  apply hHK.mulEquivCentralProduct.symm.injective
  simp

/-- `mulEquivCentralProduct` maps `H` onto the range of `Group.CentralProduct.inl`. -/
theorem IsInternalCentralProduct.mulEquivCentralProduct_map_left {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) :
    H.map hHK.mulEquivCentralProduct.toMonoidHom =
      (Group.CentralProduct.inl hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K)).range := by
  ext q
  simp only [mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  refine ⟨?_, fun ⟨h, hq⟩ ↦ ⟨h.val, h.property, hq ▸ hHK.mulEquivCentralProduct_coe_left h⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, (hHK.mulEquivCentralProduct_coe_left ⟨x, hx⟩).symm⟩

/-- `mulEquivCentralProduct` maps `K` onto the range of `Group.CentralProduct.inr`. -/
theorem IsInternalCentralProduct.mulEquivCentralProduct_map_right {H K : Subgroup G}
    (hHK : H.IsInternalCentralProduct K) :
    K.map hHK.mulEquivCentralProduct.toMonoidHom =
      (Group.CentralProduct.inr hHK.inf_subgroupOf_left_le_center
        hHK.inf_subgroupOf_right_le_center (centralOverlapEquiv H K)).range := by
  ext q
  simp only [mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  refine ⟨?_, fun ⟨k, hq⟩ ↦ ⟨k.val, k.property, hq ▸ hHK.mulEquivCentralProduct_coe_right k⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, (hHK.mulEquivCentralProduct_coe_right ⟨x, hx⟩).symm⟩

end InternalToExternal

end Subgroup

/-! ### 4. Domain-Authentic Witnesses and Sharpness -/

namespace Group.CentralProduct

/-- Positive non-direct central product witness on `DihedralGroup 4` ($D_4$ of order $8$): the
external central product $D_4 \circ_{\mathrm{id}} D_4$ amalgamating the order-$2$ centers of two
copies of $D_4$ has order $32$, while the embedded factors $\iota_1(D_4)$ and $\iota_2(D_4)$ form
an internal central product, are each isomorphic to $D_4$ (order $8$), and intersect in a central
subgroup of order $2$ (`¬ Disjoint`). -/
theorem dihedralGroup_four_centralProduct_witness :
    let hZ : Subgroup.center (DihedralGroup 4) ≤ Subgroup.center (DihedralGroup 4) := le_rfl
    let θ := MulEquiv.refl ↥(Subgroup.center (DihedralGroup 4))
    let G := CentralProduct hZ hZ θ
    let H := (inl hZ hZ θ).range
    let K := (inr hZ hZ θ).range
    Nontrivial G ∧
      H.IsInternalCentralProduct K ∧
      Nonempty (↥H ≃* DihedralGroup 4) ∧
      Nonempty (↥K ≃* DihedralGroup 4) ∧
      Nat.card ↥(H ⊓ K) = 2 ∧
      ¬ Disjoint H K ∧
      Nat.card G = 32 := by
  intro hZ θ G H K
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD4 : IsExtraspecialPGroup 2 (DihedralGroup 4) := isExtraspecialPGroup_two_dihedralGroup_four
  have hicp : H.IsInternalCentralProduct K := isInternalCentralProduct_inl_range_inr_range hZ hZ θ
  have heH : ↥H ≃* DihedralGroup 4 := (MonoidHom.ofInjective (inl_injective hZ hZ θ)).symm
  have heK : ↥K ≃* DihedralGroup 4 := (MonoidHom.ofInjective (inr_injective hZ hZ θ)).symm
  have hinf_card : Nat.card ↥(H ⊓ K) = 2 := by
    rw [show H ⊓ K = (Subgroup.center (DihedralGroup 4)).map (inl hZ hZ θ) from
        inl_range_inf_inr_range hZ hZ θ,
      ← Nat.card_congr
        (Subgroup.equivMapOfInjective _ (inl hZ hZ θ) (inl_injective hZ hZ θ)).toEquiv]
    exact (isExtraspecialPGroup_iff.mp hD4).2.2.2
  have hnotdisj : ¬ Disjoint H K := fun hdisj ↦ by
    have h1 : Nat.card ↥(H ⊓ K) = 1 := by
      rw [disjoint_iff.mp hdisj]
      exact Subgroup.card_bot
    omega
  have hG_card : Nat.card G = 32 := by
    rw [natCard_of_isExtraspecialPGroup hD4 θ, DihedralGroup.nat_card]
  have hG_nontriv : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hG_card]; decide)
  exact ⟨hG_nontriv, hicp, ⟨heH⟩, ⟨heK⟩, hinf_card, hnotdisj, hG_card⟩

end Group.CentralProduct

namespace Subgroup

/-- Negative sharpness witness in `DihedralGroup 4`: the rotation subgroup $A = \langle r_1 \rangle$
and Klein-four reflection subgroup $B = \langle r_2, s r_0 \rangle$ form a global factorization
`A.IsFactorization B`, yet `⁅A, B⁆ ≠ ⊥` (`⁅r_1, s r_0⁆ ≠ 1`), so `¬ A.IsInternalCentralProduct B`.
-/
theorem dihedralGroup_four_isFactorization_not_internalCentralProduct_witness :
    let A : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 1)
    let B : Subgroup (DihedralGroup 4) := closure {DihedralGroup.r 2, DihedralGroup.sr 0}
    A.IsFactorization B ∧ ⁅A, B⁆ ≠ ⊥ ∧ ¬ A.IsInternalCentralProduct B := by
  intro A B
  have hfact : A.IsFactorization B := dihedralGroup_four_isFactorization_not_disjoint_witness.2.1
  have hcomm_ne :
      ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ ≠ 1 := by
    decide
  have hbot : ⁅A, B⁆ ≠ ⊥ := fun heq ↦ hcomm_ne <| mem_bot.mp <| heq ▸
    commutator_mem_commutator (mem_zpowers (DihedralGroup.r 1 : DihedralGroup 4))
      (subset_closure (Or.inr rfl))
  exact ⟨hfact, hbot, fun hicp ↦ hbot hicp.commutator_eq_bot⟩

/-- Negative sharpness witness in `DihedralGroup 4`: the nontrivial proper cyclic subgroups
$C = \langle r_2 \rangle$ and $D = \langle s r_0 \rangle$ commute pairwise (`⁅C, D⁆ = ⊥`), yet
fail to cover `DihedralGroup 4` (`¬ C.IsFactorization D` and `¬ C.IsInternalCentralProduct D`). -/
theorem dihedralGroup_four_commuting_not_internalCentralProduct_witness :
    let C : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.r 2)
    let D : Subgroup (DihedralGroup 4) := zpowers (DihedralGroup.sr 0)
    C ≠ ⊥ ∧ C ≠ ⊤ ∧ D ≠ ⊥ ∧ D ≠ ⊤ ∧ ⁅C, D⁆ = ⊥ ∧
      ¬ C.IsFactorization D ∧ ¬ C.IsInternalCentralProduct D := by
  intro C D
  have hC_ne_bot : C ≠ ⊥ := fun hbot ↦ by
    have hr2 : (DihedralGroup.r 2 : DihedralGroup 4) = 1 :=
      mem_bot.mp (hbot ▸ mem_zpowers (DihedralGroup.r 2 : DihedralGroup 4))
    revert hr2
    decide
  have hD_ne_bot : D ≠ ⊥ := fun hbot ↦ by
    have hsr0 : (DihedralGroup.sr 0 : DihedralGroup 4) = 1 :=
      mem_bot.mp (hbot ▸ mem_zpowers (DihedralGroup.sr 0 : DihedralGroup 4))
    revert hsr0
    decide
  have hnotcomm : ¬ IsMulCommutative (DihedralGroup 4) := fun hc ↦ by
    have heq : (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 1 := @mul_comm' _ _ hc _ _
    revert heq
    decide
  have hC_ne_top : C ≠ ⊤ := fun htop ↦
    hnotcomm ⟨⟨fun x y ↦ setLike_mul_comm (htop ▸ mem_top x) (htop ▸ mem_top y)⟩⟩
  have hD_ne_top : D ≠ ⊤ := fun htop ↦
    hnotcomm ⟨⟨fun x y ↦ setLike_mul_comm (htop ▸ mem_top x) (htop ▸ mem_top y)⟩⟩
  have hcbot : ⁅C, D⁆ = ⊥ := by
    rw [commutator_eq_bot_iff_forall_commute]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    have hcomm : Commute (DihedralGroup.r 2 : DihedralGroup 4) (DihedralGroup.sr 0) :=
      (by decide : (DihedralGroup.r 2 : DihedralGroup 4) * DihedralGroup.sr 0 =
        DihedralGroup.sr 0 * DihedralGroup.r 2)
    exact hcomm.zpow_zpow m n
  have hnotfact : ¬ C.IsFactorization D := fun hfact ↦
    hnotcomm (IsInternalCentralProduct.of_commutator_eq_bot hfact hcbot).isMulCommutative
  exact ⟨hC_ne_bot, hC_ne_top, hD_ne_bot, hD_ne_top, hcbot, hnotfact,
    fun hicp ↦ hnotfact hicp.isFactorization⟩

end Subgroup
