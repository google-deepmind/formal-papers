module

public import PaperLib.GroupTheory.ExteriorPower.NonabelianSquare
public import PaperLib.GroupTheory.ExteriorPower.NonabelianTensor
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Finite

/-!
# The Non-Abelian Exterior Product of Two Normal Subgroups

This module develops the **Brown–Loday non-abelian exterior product** $H \wedge K$ of two normal
subgroups $H, K \trianglelefteq G$ acting compatibly on each other by conjugation, together with
the commutator epimorphisms, the central kernel $J(G, H, K)$, the Schur multiplier of a triple
$M(G, H, K)$, and $(H, K)$-swap symmetries (centralizer subgroups and their centralizer-quotient
embedding live in `PaperLib.GroupTheory.ExteriorPower.ExteriorCentralizer`):

- **Compatible conjugation actions** (`Subgroup.conjActionOn`,
  `Subgroup.instIsCompatibleActionPairConjActionOn`): for normal subgroups $H, K \trianglelefteq G$,
  conjugation restricts to homomorphisms $H \to_* \mathrm{MulAut}(K)$ and
  $K \to_* \mathrm{MulAut}(H)$ forming a compatible action pair.
- **Commutator epimorphism and central kernel** (`Subgroup.tensorKappaHom`,
  `Subgroup.tensorKernel`, `Subgroup.tensorKernel_le_center`): the surjective commutator map
  $\kappa_{H, K} : H \otimes K \twoheadrightarrow [H, K]$ sending $h \otimes k \mapsto [h, k]$
  shares its kernel $J(G, H, K)$ with both Brown–Loday boundary maps and hence lies in
  $Z(H \otimes K)$.
- **The non-abelian exterior product and triple Schur multiplier** (`Subgroup.nablaSubgroup`,
  `Subgroup.NonabelianExterior`, `Subgroup.NonabelianExterior.wedge`,
  `Subgroup.NonabelianExterior.lift`, `Subgroup.NonabelianExterior.exteriorKappaHom`,
  `Subgroup.schurMultiplierTriple`, `Subgroup.NonabelianExterior.topTopMulEquiv`): quotienting
  $H \otimes K$ by the central subgroup $\nabla(H \cap K) = \langle x \otimes x \mid x \in H \cap
  K \rangle$ yields $H \wedge K$, with commutator epimorphism $\kappa'_{H, K} : H \wedge K
  \twoheadrightarrow [H, K]$, central kernel $M(G, H, K) = \ker \kappa'_{H, K}$, descended left and
  right actions, and the canonical identification
  $G \wedge G \simeq_* \mathrm{NonabelianExteriorSquare}(G)$ for $H = K = \top$.
- **Swap symmetries and nontriviality witnesses** (`Subgroup.tensorSwapMulEquiv`,
  `Subgroup.natCard_tensorKernel_comm`, `Subgroup.exteriorSwapMulEquiv`): canonical swap
  isomorphisms $H \otimes K \simeq_* K \otimes H$ and $H \wedge K \simeq_* K \wedge H$ preserving
  $J(G, H, K)$, together with explicit non-abelian nontriviality instances on $S_3$ and
  $C_2 \times C_2$.

## Main declarations

- `Subgroup.conjActionOn`, `Subgroup.instIsCompatibleActionPairConjActionOn`.
- `Subgroup.tensorKappaHom`, `Subgroup.tensorKappaHom_surjective`, `Subgroup.tensorKernel`,
  `Subgroup.tensorKernel_eq_ker_boundaryLeft`, `Subgroup.tensorKernel_eq_ker_boundaryRight`,
  `Subgroup.tensorKernel_le_center`, `Subgroup.quotientTensorKernelMulEquiv`.
- `Subgroup.nablaSubgroup`, `Subgroup.NonabelianExterior`,
  `Subgroup.NonabelianExterior.wedge`, `Subgroup.NonabelianExterior.lift`,
  `Subgroup.NonabelianExterior.hom_ext`, `Subgroup.NonabelianExterior.induction_on`,
  `Subgroup.NonabelianExterior.instFinite`, `Subgroup.NonabelianExterior.exteriorKappaHom`,
  `Subgroup.NonabelianExterior.exteriorKappaHom_surjective`, `Subgroup.schurMultiplierTriple`,
  `Subgroup.schurMultiplierTriple_le_center`, `Subgroup.quotientSchurMultiplierTripleMulEquiv`,
  `Subgroup.NonabelianExterior.actionLeft`, `Subgroup.NonabelianExterior.actionRight`,
  `Subgroup.NonabelianExterior.topTopMulEquiv`.
- `Subgroup.tensorSwapMulEquiv`, `Subgroup.tprod_eq_one_iff_swap`,
  `Subgroup.natCard_tensorKernel_comm`, `Subgroup.exteriorSwapMulEquiv`,
  `Subgroup.wedge_eq_one_iff_swap`.

## References

* Ahmad M. A. Alghamdi, Francesco G. Russo, *Remarks on the tensor degree of finite groups*,
  arXiv:1309.5983 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped commutatorElement

namespace Subgroup

open Group

/-! ### Compatible conjugation actions on normal subgroups -/

section CompatibleSubgroupActions

variable {G : Type*} [Group G]

/-- Conjugation action of a subgroup `H` on a normal subgroup `K` of `G` as a group homomorphism
`H →* MulAut K`, sending `h : H` to `MulAut.conjNormal (h : G)`. -/
def conjActionOn (H K : Subgroup G) [K.Normal] : H →* MulAut K :=
  MulAut.conjNormal.comp H.subtype

/-- Definitional equality for `Subgroup.conjActionOn`. -/
lemma conjActionOn_def (H K : Subgroup G) [K.Normal] :
    H.conjActionOn K = MulAut.conjNormal.comp H.subtype :=
  rfl

@[simp, grind =]
theorem coe_conjActionOn_apply {H K : Subgroup G} [K.Normal] (h : H) (k : K) :
    ((H.conjActionOn K h k : K) : G) = (h : G) * (k : G) * (h : G)⁻¹ :=
  MulAut.conjNormal_apply (h : G) k

@[simp, grind =]
theorem coe_conjActionOn_symm_apply {H K : Subgroup G} [K.Normal] (h : H) (k : K) :
    (((H.conjActionOn K h).symm k : K) : G) = (h : G)⁻¹ * (k : G) * (h : G) :=
  MulAut.conjNormal_symm_apply (h : G) k

/-- Inverse-action evaluation of `Subgroup.conjActionOn` coerced to the ambient group `G`. -/
theorem coe_conjActionOn_inv_apply {H K : Subgroup G} [K.Normal] (h : H) (k : K) :
    (((H.conjActionOn K h)⁻¹ k : K) : G) = (h : G)⁻¹ * (k : G) * (h : G) :=
  MulAut.conjNormal_inv_apply (h : G) k

/-- Any two normal subgroups `H` and `K` of a group `G` act compatibly upon one another by
conjugation in `G`. -/
instance instIsCompatibleActionPairConjActionOn (H K : Subgroup G) [H.Normal] [K.Normal] :
    IsCompatibleActionPair (H.conjActionOn K) (K.conjActionOn H) where
  compat_left h₁ h₂ k := by
    apply Subtype.ext
    change (((K.conjActionOn H (H.conjActionOn K h₁ k) (h₁ * h₂ * h₁⁻¹) : H) : G)) =
      ((h₁ * K.conjActionOn H k h₂ * h₁⁻¹ : H) : G)
    simp only [coe_conjActionOn_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
    group
  compat_right k₁ k₂ h := by
    apply Subtype.ext
    change (((H.conjActionOn K (K.conjActionOn H k₁ h) (k₁ * k₂ * k₁⁻¹) : K) : G)) =
      ((k₁ * H.conjActionOn K h k₂ * k₁⁻¹ : K) : G)
    simp only [coe_conjActionOn_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
    group

end CompatibleSubgroupActions

/-! ### Commutator epimorphism `κ_{H,K}` and central kernel `J(G, H, K)` -/

section TensorCommutatorAndKernel

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- The ambient commutator map `(h, k) ↦ ⁅(h : G), (k : G)⁆` into `⁅H, K⁆` is a non-abelian
tensor map for the conjugation actions of normal subgroups `H` and `K`. -/
theorem isNonabelianTensorMap_commutator :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun h : H ↦ fun k : K ↦
        (⟨⁅(h : G), (k : G)⁆, Subgroup.commutator_mem_commutator h.property k.property⟩ : ↥⁅H,
            K⁆)) := by
  refine ⟨fun h₁ h₂ k ↦ Subtype.ext ?_, fun h k₁ k₂ ↦ Subtype.ext ?_⟩
  · change ⁅(h₁ : G) * (h₂ : G), (k : G)⁆ =
      ⁅((h₁ * h₂ * h₁⁻¹ : H) : G), ((H.conjActionOn K h₁ k : K) : G)⁆ * ⁅(h₁ : G), (k : G)⁆
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, commutatorElement_def]
    group
  · change ⁅(h : G), (k₁ : G) * (k₂ : G)⁆ =
      ⁅(h : G), (k₁ : G)⁆ * ⁅((K.conjActionOn H k₁ h : H) : G), ((k₁ * k₂ * k₁⁻¹ : K) : G)⁆
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, commutatorElement_def]
    group

/-- Canonical commutator homomorphism `κ_{H, K} : H ⊗ K →* ⁅H, K⁆` sending `h ⊗ k` to `⁅h, k⁆`. -/
def tensorKappaHom :
    NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) →* ↥⁅H, K⁆ :=
  NonabelianTensorProduct.lift _ (isNonabelianTensorMap_commutator H K)

/-- Definitional equality for `Subgroup.tensorKappaHom`. -/
lemma tensorKappaHom_def :
    H.tensorKappaHom K =
      NonabelianTensorProduct.lift _ (isNonabelianTensorMap_commutator H K) :=
  rfl

@[simp, grind =]
theorem tensorKappaHom_tprod (h : H) (k : K) :
    H.tensorKappaHom K (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) =
      ⟨⁅(h : G), (k : G)⁆, Subgroup.commutator_mem_commutator h.property k.property⟩ :=
  NonabelianTensorProduct.lift_tprod _ (isNonabelianTensorMap_commutator H K) h k

/-- Coercion to `G` of `tensorKappaHom H K` evaluated on a pure tensor `h ⊗ k`. -/
theorem coe_tensorKappaHom_tprod (h : H) (k : K) :
    (H.tensorKappaHom K (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) :
        G) =
      ⁅(h : G), (k : G)⁆ :=
  congrArg Subtype.val (tensorKappaHom_tprod H K h k)

/-- The commutator homomorphism `κ_{H, K} : H ⊗ K →* ⁅H, K⁆` is surjective. -/
theorem tensorKappaHom_surjective : Function.Surjective (H.tensorKappaHom K) := by
  rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']
  intro x
  have hle : ⁅H, K⁆ ≤ ((H.tensorKappaHom K).range).map (⁅H, K⁆).subtype := by
    rw [Subgroup.commutator_le]
    intro h hh k hk
    exact ⟨H.tensorKappaHom K (NonabelianTensorProduct.tprod _ _ ⟨h, hh⟩ ⟨k, hk⟩),
      ⟨_, rfl⟩, coe_tensorKappaHom_tprod H K ⟨h, hh⟩ ⟨k, hk⟩⟩
  obtain ⟨y, hy, hyx⟩ := hle x.property
  have hy_eq : y = x := Subtype.ext hyx
  exact hy_eq ▸ hy

/-- Left Brown–Loday boundary `boundaryLeft` coincides with `tensorKappaHom` upon embedding into
`G`. -/
theorem subtype_comp_boundaryLeft_eq_tensorKappaHom :
    H.subtype.comp (NonabelianTensorProduct.boundaryLeft (H.conjActionOn K) (K.conjActionOn H)) =
      (⁅H, K⁆).subtype.comp (H.tensorKappaHom K) := by
  refine NonabelianTensorProduct.hom_ext fun h k ↦ ?_
  change ((NonabelianTensorProduct.boundaryLeft (H.conjActionOn K) (K.conjActionOn H)
      (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) : H) : G) =
    (H.tensorKappaHom K
      (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) : G)
  rw [NonabelianTensorProduct.boundaryLeft_tprod, coe_tensorKappaHom_tprod]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, commutatorElement_def]
  group

/-- Right Brown–Loday boundary `boundaryRight` coincides with `tensorKappaHom` upon embedding into
`G`. -/
theorem subtype_comp_boundaryRight_eq_tensorKappaHom :
    K.subtype.comp (NonabelianTensorProduct.boundaryRight (H.conjActionOn K) (K.conjActionOn H)) =
      (⁅H, K⁆).subtype.comp (H.tensorKappaHom K) := by
  refine NonabelianTensorProduct.hom_ext fun h k ↦ ?_
  change ((NonabelianTensorProduct.boundaryRight (H.conjActionOn K) (K.conjActionOn H)
      (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) : K) : G) =
    (H.tensorKappaHom K
      (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) : G)
  rw [NonabelianTensorProduct.boundaryRight_tprod, coe_tensorKappaHom_tprod]
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, commutatorElement_def]

/-- The central kernel `J(G, H, K) = ker κ_{H, K}` of the commutator epimorphism `H ⊗ K →* ⁅H, K⁆`.
-/
def tensorKernel : Subgroup (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) :=
  (H.tensorKappaHom K).ker

/-- Definitional equality for `Subgroup.tensorKernel`. -/
lemma tensorKernel_def : H.tensorKernel K = (H.tensorKappaHom K).ker :=
  rfl

@[simp, grind =]
theorem mem_tensorKernel_iff
    {t : NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)} :
    t ∈ H.tensorKernel K ↔ H.tensorKappaHom K t = 1 :=
  MonoidHom.mem_ker

/-- Normality of the tensor commutator kernel `J(G, H, K)` in `H ⊗ K`. -/
instance instNormalTensorKernel : (H.tensorKernel K).Normal := by
  change (H.tensorKappaHom K).ker.Normal
  infer_instance

/-- `J(G, H, K)` equals the kernel of `NonabelianTensorProduct.boundaryLeft`. -/
theorem tensorKernel_eq_ker_boundaryLeft :
    H.tensorKernel K =
      (NonabelianTensorProduct.boundaryLeft (H.conjActionOn K) (K.conjActionOn H)).ker := by
  ext t
  rw [mem_tensorKernel_iff, MonoidHom.mem_ker]
  have hcoe := DFunLike.congr_fun (subtype_comp_boundaryLeft_eq_tensorKappaHom H K) t
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hcoe
  exact ⟨fun h ↦ Subtype.ext (hcoe.trans (congrArg Subtype.val h)),
    fun h ↦ Subtype.ext (hcoe.symm.trans (congrArg Subtype.val h))⟩

/-- `J(G, H, K)` equals the kernel of `NonabelianTensorProduct.boundaryRight`. -/
theorem tensorKernel_eq_ker_boundaryRight :
    H.tensorKernel K =
      (NonabelianTensorProduct.boundaryRight (H.conjActionOn K) (K.conjActionOn H)).ker := by
  ext t
  rw [mem_tensorKernel_iff, MonoidHom.mem_ker]
  have hcoe := DFunLike.congr_fun (subtype_comp_boundaryRight_eq_tensorKappaHom H K) t
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hcoe
  exact ⟨fun h ↦ Subtype.ext (hcoe.trans (congrArg Subtype.val h)),
    fun h ↦ Subtype.ext (hcoe.symm.trans (congrArg Subtype.val h))⟩

/-- The kernel `J(G, H, K)` lies in the center of `H ⊗ K`. -/
theorem tensorKernel_le_center :
    H.tensorKernel K ≤
      Subgroup.center (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) := by
  rw [tensorKernel_eq_ker_boundaryLeft H K]
  exact NonabelianTensorProduct.ker_boundaryLeft_le_center

/-- Commutativity of the central tensor kernel `J(G, H, K)`. -/
instance instIsMulCommutativeTensorKernel : IsMulCommutative ↥(H.tensorKernel K) :=
  ⟨⟨fun a b ↦ Subtype.ext ((Subgroup.mem_center_iff.mp
    (tensorKernel_le_center H K a.property) b.val).symm)⟩⟩

/-- Membership of a pure tensor `h ⊗ k` in `J(G, H, K)` is equivalent to `h` and `k` commuting in
`G`. -/
theorem mem_tensorKernel_tprod_iff {h : H} {k : K} :
    NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k ∈ H.tensorKernel K ↔
      Commute (h : G) (k : G) := by
  rw [mem_tensorKernel_iff, tensorKappaHom_tprod, Subtype.ext_iff, OneMemClass.coe_one,
    commutatorElement_eq_one_iff_commute]

/-- Canonical isomorphism `(H ⊗ K) ⧸ J(G, H, K) ≃* ⁅H, K⁆`. -/
noncomputable def quotientTensorKernelMulEquiv :
    (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) ⧸ H.tensorKernel K) ≃*
      ↥⁅H, K⁆ :=
  QuotientGroup.quotientKerEquivOfSurjective (H.tensorKappaHom K) (tensorKappaHom_surjective H K)

/-- Definitional equality for `Subgroup.quotientTensorKernelMulEquiv`. -/
lemma quotientTensorKernelMulEquiv_def :
    H.quotientTensorKernelMulEquiv K =
      QuotientGroup.quotientKerEquivOfSurjective (H.tensorKappaHom K)
        (tensorKappaHom_surjective H K) :=
  rfl

@[simp, grind =]
theorem quotientTensorKernelMulEquiv_mk
    (t : NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) :
    H.quotientTensorKernelMulEquiv K (QuotientGroup.mk t) = H.tensorKappaHom K t :=
  rfl

@[simp, grind =]
theorem quotientTensorKernelMulEquiv_symm_tensorKappaHom
    (t : NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) :
    (H.quotientTensorKernelMulEquiv K).symm (H.tensorKappaHom K t) = QuotientGroup.mk t :=
  (H.quotientTensorKernelMulEquiv K).symm_apply_eq.mpr
    (quotientTensorKernelMulEquiv_mk H K t).symm

@[simp, grind =]
theorem quotientTensorKernelMulEquiv_symm_commutator (h : H) (k : K) :
    (H.quotientTensorKernelMulEquiv K).symm
        ⟨⁅(h : G), (k : G)⁆, Subgroup.commutator_mem_commutator h.property k.property⟩ =
      QuotientGroup.mk
        (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) := by
  rw [← tensorKappaHom_tprod H K h k, quotientTensorKernelMulEquiv_symm_tensorKappaHom]

end TensorCommutatorAndKernel

/-! ### The diagonal subgroup `∇(H ∩ K)`, non-abelian exterior product `H ∧ K`, and `M(G, H, K)` -/

section NablaAndExterior

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- The central diagonal subgroup `∇(H ∩ K) = ⟨x ⊗ x | x ∈ H ∩ K⟩` of `H ⊗ K`. -/
def nablaSubgroup :
    Subgroup (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) :=
  Subgroup.closure
    {t | ∃ (x : G) (hx : x ∈ H ⊓ K),
      t = NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H)
        ⟨x, hx.1⟩ ⟨x, hx.2⟩}

/-- Definitional equality for `Subgroup.nablaSubgroup`. -/
lemma nablaSubgroup_def :
    H.nablaSubgroup K =
      Subgroup.closure
        {t | ∃ (x : G) (hx : x ∈ H ⊓ K),
          t = NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H)
            ⟨x, hx.1⟩ ⟨x, hx.2⟩} :=
  rfl

/-- Every diagonal pure tensor `x ⊗ x` (`x ∈ H ⊓ K`) belongs to `∇(H ∩ K)`. -/
theorem tprod_mem_nablaSubgroup {x : G} (hx : x ∈ H ⊓ K) :
    NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) ⟨x, hx.1⟩ ⟨x, hx.2⟩ ∈
      H.nablaSubgroup K :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- `∇(H ∩ K)` is contained in `J(G, H, K)`. -/
theorem nablaSubgroup_le_tensorKernel : H.nablaSubgroup K ≤ H.tensorKernel K := by
  rw [nablaSubgroup_def, Subgroup.closure_le]
  rintro t ⟨x, hx, rfl⟩
  exact (mem_tensorKernel_tprod_iff H K).mpr rfl

/-- `∇(H ∩ K)` lies in the center of `H ⊗ K`. -/
theorem nablaSubgroup_le_center :
    H.nablaSubgroup K ≤
      Subgroup.center (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) :=
  (nablaSubgroup_le_tensorKernel H K).trans (tensorKernel_le_center H K)

/-- Normality of the diagonal subgroup `∇(H ∩ K)` in `H ⊗ K`. -/
instance instNormalNablaSubgroup : (H.nablaSubgroup K).Normal :=
  Subgroup.normal_of_le_center (nablaSubgroup_le_center H K)

/-- The **Brown–Loday non-abelian exterior product** `H ∧ K = (H ⊗ K) ⧸ ∇(H ∩ K)` of two normal
subgroups `H, K ◁ G`. -/
def NonabelianExterior : Type _ :=
  NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) ⧸ H.nablaSubgroup K
  deriving Group

end NablaAndExterior

namespace NonabelianExterior

section ExteriorUniversal

variable {G : Type*} [Group G]

/-- Canonical quotient homomorphism `H ⊗ K →* H ∧ K`. -/
def mkHom (H K : Subgroup G) [H.Normal] [K.Normal] :
    NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) →* H.NonabelianExterior K :=
  QuotientGroup.mk' (H.nablaSubgroup K)

/-- Definitional equality for `Subgroup.NonabelianExterior.mkHom`. -/
lemma mkHom_def (H K : Subgroup G) [H.Normal] [K.Normal] :
    mkHom H K = QuotientGroup.mk' (H.nablaSubgroup K) :=
  rfl

/-- The canonical quotient homomorphism `H ⊗ K →* H ∧ K` is surjective. -/
theorem mkHom_surjective (H K : Subgroup G) [H.Normal] [K.Normal] :
    Function.Surjective (mkHom H K) :=
  QuotientGroup.mk'_surjective (H.nablaSubgroup K)

variable {H K : Subgroup G} [H.Normal] [K.Normal]

/-- Pure exterior generator `h ∧ k ∈ H ∧ K`. -/
def wedge (h : H) (k : K) : H.NonabelianExterior K :=
  QuotientGroup.mk (s := H.nablaSubgroup K)
    (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k)

/-- Definitional equality for `Subgroup.NonabelianExterior.wedge`. -/
lemma wedge_def (h : H) (k : K) :
    wedge h k =
      QuotientGroup.mk (s := H.nablaSubgroup K)
        (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) :=
  rfl

@[simp, grind =]
theorem mkHom_tprod (h : H) (k : K) :
    mkHom H K (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) =
      wedge h k :=
  rfl

/-- Left crossed-multiplicativity in `H ∧ K`. -/
theorem wedge_mul_left (h₁ h₂ : H) (k : K) :
    wedge (h₁ * h₂) k = wedge (h₁ * h₂ * h₁⁻¹) (H.conjActionOn K h₁ k) * wedge h₁ k := by
  change mkHom H K _ = mkHom H K _ * mkHom H K _
  rw [← map_mul, NonabelianTensorProduct.tprod_mul_left]

/-- Right crossed-multiplicativity in `H ∧ K`. -/
theorem wedge_mul_right (h : H) (k₁ k₂ : K) :
    wedge h (k₁ * k₂) = wedge h k₁ * wedge (K.conjActionOn H k₁ h) (k₁ * k₂ * k₁⁻¹) := by
  change mkHom H K _ = mkHom H K _ * mkHom H K _
  rw [← map_mul, NonabelianTensorProduct.tprod_mul_right]

@[simp, grind =]
theorem wedge_one_left (k : K) : wedge (1 : H) k = 1 := by
  change mkHom H K _ = 1
  rw [NonabelianTensorProduct.tprod_one_left, map_one]

@[simp, grind =]
theorem wedge_one_right (h : H) : wedge h (1 : K) = 1 := by
  change mkHom H K _ = 1
  rw [NonabelianTensorProduct.tprod_one_right, map_one]

/-- Left-inverse rule in `H ∧ K`. -/
theorem wedge_inv_left (h : H) (k : K) :
    wedge h⁻¹ k = (wedge h (H.conjActionOn K h⁻¹ k))⁻¹ := by
  change mkHom H K _ = (mkHom H K _)⁻¹
  rw [NonabelianTensorProduct.tprod_inv_left, map_inv]

/-- Right-inverse rule in `H ∧ K`. -/
theorem wedge_inv_right (h : H) (k : K) :
    wedge h k⁻¹ = (wedge (K.conjActionOn H k⁻¹ h) k)⁻¹ := by
  change mkHom H K _ = (mkHom H K _)⁻¹
  rw [NonabelianTensorProduct.tprod_inv_right, map_inv]

/-- Diagonal vanishing `x ∧ x = 1` for every `x ∈ H ⊓ K`. -/
@[simp, grind =]
theorem wedge_self_of_mem_inf (x : G) (hx : x ∈ H ⊓ K) :
    wedge (⟨x, hx.1⟩ : H) (⟨x, hx.2⟩ : K) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (tprod_mem_nablaSubgroup H K hx)

/-- Any pair `h : H`, `k : K` with equal ambient values `(h : G) = (k : G)` satisfies `h ∧ k = 1`.
-/
theorem wedge_eq_one_of_coe_eq {h : H} {k : K} (heq : (h : G) = (k : G)) :
    wedge h k = 1 := by
  have hx : (h : G) ∈ H ⊓ K := ⟨h.property, heq ▸ k.property⟩
  have h₁ : h = ⟨(h : G), hx.1⟩ := Subtype.ext rfl
  have hk : k = ⟨(h : G), hx.2⟩ := Subtype.ext heq.symm
  rw [h₁, hk]
  exact wedge_self_of_mem_inf (h : G) hx

/-- Multiplicativity of `k ↦ wedge h k` whenever `K.conjActionOn H k₂ h = h`. -/
theorem wedge_mul_right_of_fix {h : H} (k₁ : K) {k₂ : K} (hk₂ : K.conjActionOn H k₂ h = h) :
    wedge h (k₁ * k₂) = wedge h k₁ * wedge h k₂ := by
  change mkHom H K _ = mkHom H K _ * mkHom H K _
  rw [← map_mul, NonabelianTensorProduct.tprod_mul_right_of_fix k₁ hk₂]

/-- Multiplicativity of `h ↦ wedge h k` whenever `H.conjActionOn K h₂ k = k`. -/
theorem wedge_mul_left_of_fix (h₁ : H) {h₂ : H} {k : K} (hh₂ : H.conjActionOn K h₂ k = k) :
    wedge (h₁ * h₂) k = wedge h₁ k * wedge h₂ k := by
  change mkHom H K _ = mkHom H K _ * mkHom H K _
  rw [← map_mul, NonabelianTensorProduct.tprod_mul_left_of_fix h₁ hh₂]

/-- Every non-abelian tensor map vanishing on diagonal pairs `(x, x)` (`x ∈ H ⊓ K`)
annihilates `H.nablaSubgroup K` under `NonabelianTensorProduct.lift`. -/
theorem nablaSubgroup_le_ker_lift {Q : Type*} [Group Q] (f : H → K → Q)
    (hf : IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H) f)
    (hdiag : ∀ (x : G) (hx : x ∈ H ⊓ K), f ⟨x, hx.1⟩ ⟨x, hx.2⟩ = 1) :
    H.nablaSubgroup K ≤ (NonabelianTensorProduct.lift f hf).ker := by
  rw [nablaSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  change NonabelianTensorProduct.lift f hf
    (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) ⟨x, hx.1⟩ ⟨x, hx.2⟩) = 1
  rw [NonabelianTensorProduct.lift_tprod]
  exact hdiag x hx

/-- Universal property of `H ∧ K`: any non-abelian tensor map vanishing on diagonal pairs
`(x, x)` (`x ∈ H ⊓ K`) descends to a group homomorphism `H.NonabelianExterior K →* Q`. -/
def lift {Q : Type*} [Group Q] (f : H → K → Q)
    (hf : IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H) f)
    (hdiag : ∀ (x : G) (hx : x ∈ H ⊓ K), f ⟨x, hx.1⟩ ⟨x, hx.2⟩ = 1) :
    H.NonabelianExterior K →* Q :=
  QuotientGroup.lift (H.nablaSubgroup K) (NonabelianTensorProduct.lift f hf)
    (nablaSubgroup_le_ker_lift f hf hdiag)

/-- Definitional equality for `Subgroup.NonabelianExterior.lift`. -/
lemma lift_def {Q : Type*} [Group Q] (f : H → K → Q)
    (hf : IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H) f)
    (hdiag : ∀ (x : G) (hx : x ∈ H ⊓ K), f ⟨x, hx.1⟩ ⟨x, hx.2⟩ = 1) :
    lift f hf hdiag =
      QuotientGroup.lift (H.nablaSubgroup K) (NonabelianTensorProduct.lift f hf)
        (nablaSubgroup_le_ker_lift f hf hdiag) :=
  rfl

@[simp, grind =]
theorem lift_wedge {Q : Type*} [Group Q] (f : H → K → Q)
    (hf : IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H) f)
    (hdiag : ∀ (x : G) (hx : x ∈ H ⊓ K), f ⟨x, hx.1⟩ ⟨x, hx.2⟩ = 1) (h : H) (k : K) :
    lift f hf hdiag (wedge h k) = f h k := by
  change QuotientGroup.lift (H.nablaSubgroup K) (NonabelianTensorProduct.lift f hf)
    (nablaSubgroup_le_ker_lift f hf hdiag) (QuotientGroup.mk _) = f h k
  rw [QuotientGroup.lift_mk, NonabelianTensorProduct.lift_tprod]

/-- Two homomorphisms out of `H ∧ K` are equal if they agree on all pure exterior generators
`h ∧ k`. -/
@[ext]
theorem hom_ext {Q : Type*} [Group Q] {Φ Ψ : H.NonabelianExterior K →* Q}
    (h : ∀ (h₀ : H) (k₀ : K), Φ (wedge h₀ k₀) = Ψ (wedge h₀ k₀)) : Φ = Ψ := by
  ext x
  obtain ⟨t, rfl⟩ := mkHom_surjective H K x
  exact DFunLike.congr_fun
    (NonabelianTensorProduct.hom_ext (Φ := Φ.comp (mkHom H K)) (Ψ := Ψ.comp (mkHom H K))
      fun h₀ k₀ ↦ h h₀ k₀) t

/-- Induction principle on `H ∧ K` over pure exterior generators `h ∧ k`. -/
theorem induction_on {P : H.NonabelianExterior K → Prop} (x : H.NonabelianExterior K)
    (hone : P 1)
    (hwedge : ∀ (h : H) (k : K), P (wedge h k))
    (hinv : ∀ (h : H) (k : K), P (wedge h k) → P (wedge h k)⁻¹)
    (hmul : ∀ a b, P a → P b → P (a * b)) : P x := by
  obtain ⟨t, rfl⟩ := mkHom_surjective H K x
  refine NonabelianTensorProduct.induction_on t
    (P := fun t₀ ↦ P (mkHom H K t₀)) ?_ hwedge hinv ?_
  · rw [map_one]
    exact hone
  · intro t₁ t₂ h₁ h₂
    rw [map_mul]
    exact hmul _ _ h₁ h₂

/-- Every subgroup of `H ∧ K` containing all pure exterior generators `h ∧ k` equals `⊤`. -/
theorem eq_top_of_forall_wedge_mem {S : Subgroup (H.NonabelianExterior K)}
    (hS : ∀ (h : H) (k : K), wedge h k ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact induction_on x S.one_mem hS (fun _ _ hx ↦ S.inv_mem hx) fun _ _ hx hy ↦ S.mul_mem hx hy

/-- When `G` is finite, `H ∧ K` is finite. -/
instance instFinite [Finite G] : Finite (H.NonabelianExterior K) := by
  change Finite (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) ⧸
    H.nablaSubgroup K)
  infer_instance

/-- Canonical commutator epimorphism `κ'_{H, K} : H ∧ K →* ⁅H, K⁆` sending `h ∧ k` to `⁅h, k⁆`.
-/
def exteriorKappaHom (H K : Subgroup G) [H.Normal] [K.Normal] :
    H.NonabelianExterior K →* ↥⁅H, K⁆ :=
  QuotientGroup.lift (H.nablaSubgroup K) (H.tensorKappaHom K)
    ((tensorKernel_def H K) ▸ nablaSubgroup_le_tensorKernel H K)

/-- Definitional equality for `Subgroup.NonabelianExterior.exteriorKappaHom`. -/
lemma exteriorKappaHom_def (H K : Subgroup G) [H.Normal] [K.Normal] :
    exteriorKappaHom H K =
      QuotientGroup.lift (H.nablaSubgroup K) (H.tensorKappaHom K)
        ((tensorKernel_def H K) ▸ nablaSubgroup_le_tensorKernel H K) :=
  rfl

@[simp, grind =]
theorem exteriorKappaHom_wedge (h : H) (k : K) :
    exteriorKappaHom H K (wedge h k) =
      ⟨⁅(h : G), (k : G)⁆, Subgroup.commutator_mem_commutator h.property k.property⟩ := by
  change QuotientGroup.lift (H.nablaSubgroup K) (H.tensorKappaHom K)
    ((tensorKernel_def H K) ▸ nablaSubgroup_le_tensorKernel H K) (QuotientGroup.mk _) = _
  rw [QuotientGroup.lift_mk, tensorKappaHom_tprod]

/-- Factoring `tensorKappaHom` through `mkHom` and `exteriorKappaHom`. -/
theorem exteriorKappaHom_mkHom (H K : Subgroup G) [H.Normal] [K.Normal] :
    (exteriorKappaHom H K).comp (mkHom H K) = H.tensorKappaHom K := by
  refine NonabelianTensorProduct.hom_ext fun h k ↦ ?_
  rw [MonoidHom.comp_apply, mkHom_tprod, exteriorKappaHom_wedge, tensorKappaHom_tprod]

/-- The commutator homomorphism `κ'_{H, K} : H ∧ K →* ⁅H, K⁆` is surjective. -/
theorem exteriorKappaHom_surjective (H K : Subgroup G) [H.Normal] [K.Normal] :
    Function.Surjective (exteriorKappaHom H K) := by
  intro y
  obtain ⟨t, rfl⟩ := tensorKappaHom_surjective H K y
  exact ⟨mkHom H K t, DFunLike.congr_fun (exteriorKappaHom_mkHom H K) t⟩

/-- Tensor-map property of the left conjugation action `h₀` descended to `H ∧ K`. -/
theorem isNonabelianTensorMap_actionLeft_wedge (h₀ : H) :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun h k ↦ wedge (h₀ * h * h₀⁻¹) (H.conjActionOn K h₀ k)) := by
  have hcomp := NonabelianTensorProduct.isNonabelianTensorMap_tprod.comp_monoidHom
    ((mkHom H K).comp
      (NonabelianTensorProduct.actionLeft
        (H.conjActionOn K) (K.conjActionOn H) h₀).toMonoidHom)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    NonabelianTensorProduct.actionLeft_tprod, mkHom_tprod] using hcomp

/-- Tensor-map property of the right conjugation action `k₀` descended to `H ∧ K`. -/
theorem isNonabelianTensorMap_actionRight_wedge (k₀ : K) :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun h k ↦ wedge (K.conjActionOn H k₀ h) (k₀ * k * k₀⁻¹)) := by
  have hcomp := NonabelianTensorProduct.isNonabelianTensorMap_tprod.comp_monoidHom
    ((mkHom H K).comp
      (NonabelianTensorProduct.actionRight
        (H.conjActionOn K) (K.conjActionOn H) k₀).toMonoidHom)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    NonabelianTensorProduct.actionRight_tprod, mkHom_tprod] using hcomp

/-- Diagonal annihilation for the left conjugation action `h₀` on `H ∧ K`. -/
theorem actionLeft_wedge_diag (h₀ : H) (x : G) (hx : x ∈ H ⊓ K) :
    wedge (h₀ * ⟨x, hx.1⟩ * h₀⁻¹) (H.conjActionOn K h₀ ⟨x, hx.2⟩) = 1 :=
  wedge_eq_one_of_coe_eq (by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply])

/-- Diagonal annihilation for the right conjugation action `k₀` on `H ∧ K`. -/
theorem actionRight_wedge_diag (k₀ : K) (x : G) (hx : x ∈ H ⊓ K) :
    wedge (K.conjActionOn H k₀ ⟨x, hx.1⟩) (k₀ * ⟨x, hx.2⟩ * k₀⁻¹) = 1 :=
  wedge_eq_one_of_coe_eq (by
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply])

/-- Descended left conjugation action `H →* MulAut (H ∧ K)`. -/
def actionLeft (H K : Subgroup G) [H.Normal] [K.Normal] :
    H →* MulAut (H.NonabelianExterior K) :=
  let act : H → H.NonabelianExterior K →* H.NonabelianExterior K := fun h₀ ↦
    lift (fun h k ↦ wedge (h₀ * h * h₀⁻¹) (H.conjActionOn K h₀ k))
      (isNonabelianTensorMap_actionLeft_wedge h₀) (actionLeft_wedge_diag h₀)
  { toFun h₀ :=
      { toFun := act h₀
        invFun := act h₀⁻¹
        left_inv x := by
          have hcomp : (act h₀⁻¹).comp (act h₀) = MonoidHom.id _ := hom_ext fun h k ↦ by
            change act h₀⁻¹ (act h₀ (wedge h k)) = wedge h k
            dsimp only [act]
            rw [lift_wedge, lift_wedge, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              MulAut.one_apply]
            congr 1; group
          exact DFunLike.congr_fun hcomp x
        right_inv x := by
          have hcomp : (act h₀).comp (act h₀⁻¹) = MonoidHom.id _ := hom_ext fun h k ↦ by
            change act h₀ (act h₀⁻¹ (wedge h k)) = wedge h k
            dsimp only [act]
            rw [lift_wedge, lift_wedge, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              MulAut.one_apply]
            congr 1; group
          exact DFunLike.congr_fun hcomp x
        map_mul' := map_mul (act h₀) }
    map_one' := by
      ext x
      have hid : act 1 = MonoidHom.id _ := hom_ext fun h k ↦ by
        change act 1 (wedge h k) = wedge h k
        dsimp only [act]
        rw [lift_wedge, one_mul, inv_one, mul_one, map_one, MulAut.one_apply]
      exact DFunLike.congr_fun hid x
    map_mul' h₁ h₂ := by
      ext x
      have hcomp : act (h₁ * h₂) = (act h₁).comp (act h₂) := hom_ext fun h k ↦ by
        change act (h₁ * h₂) (wedge h k) = act h₁ (act h₂ (wedge h k))
        dsimp only [act]
        simp only [lift_wedge, map_mul, MulAut.mul_apply]; congr 1; group
      exact DFunLike.congr_fun hcomp x }

/-- Definitional equality for `Subgroup.NonabelianExterior.actionLeft` as a monoid homomorphism
on `H ∧ K`. -/
lemma actionLeft_def (H K : Subgroup G) [H.Normal] [K.Normal] (h₀ : H) :
    (actionLeft H K h₀).toMonoidHom =
      lift (fun h k ↦ wedge (h₀ * h * h₀⁻¹) (H.conjActionOn K h₀ k))
        (isNonabelianTensorMap_actionLeft_wedge h₀) (actionLeft_wedge_diag h₀) :=
  rfl

/-- Evaluation of `Subgroup.NonabelianExterior.actionLeft` on an element `x : H ∧ K`. -/
theorem actionLeft_apply (H K : Subgroup G) [H.Normal] [K.Normal] (h₀ : H)
    (x : H.NonabelianExterior K) :
    actionLeft H K h₀ x =
      lift (fun h k ↦ wedge (h₀ * h * h₀⁻¹) (H.conjActionOn K h₀ k))
        (isNonabelianTensorMap_actionLeft_wedge h₀) (actionLeft_wedge_diag h₀) x :=
  rfl

/-- Descended right conjugation action `K →* MulAut (H ∧ K)`. -/
def actionRight (H K : Subgroup G) [H.Normal] [K.Normal] :
    K →* MulAut (H.NonabelianExterior K) :=
  let act : K → H.NonabelianExterior K →* H.NonabelianExterior K := fun k₀ ↦
    lift (fun h k ↦ wedge (K.conjActionOn H k₀ h) (k₀ * k * k₀⁻¹))
      (isNonabelianTensorMap_actionRight_wedge k₀) (actionRight_wedge_diag k₀)
  { toFun k₀ :=
      { toFun := act k₀
        invFun := act k₀⁻¹
        left_inv x := by
          have hcomp : (act k₀⁻¹).comp (act k₀) = MonoidHom.id _ := hom_ext fun h k ↦ by
            change act k₀⁻¹ (act k₀ (wedge h k)) = wedge h k
            dsimp only [act]
            rw [lift_wedge, lift_wedge, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
              MulAut.one_apply]
            congr 1; group
          exact DFunLike.congr_fun hcomp x
        right_inv x := by
          have hcomp : (act k₀).comp (act k₀⁻¹) = MonoidHom.id _ := hom_ext fun h k ↦ by
            change act k₀ (act k₀⁻¹ (wedge h k)) = wedge h k
            dsimp only [act]
            rw [lift_wedge, lift_wedge, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
              MulAut.one_apply]
            congr 1; group
          exact DFunLike.congr_fun hcomp x
        map_mul' := map_mul (act k₀) }
    map_one' := by
      ext x
      have hid : act 1 = MonoidHom.id _ := hom_ext fun h k ↦ by
        change act 1 (wedge h k) = wedge h k
        dsimp only [act]
        rw [lift_wedge, map_one, MulAut.one_apply, one_mul, inv_one, mul_one]
      exact DFunLike.congr_fun hid x
    map_mul' k₁ k₂ := by
      ext x
      have hcomp : act (k₁ * k₂) = (act k₁).comp (act k₂) := hom_ext fun h k ↦ by
        change act (k₁ * k₂) (wedge h k) = act k₁ (act k₂ (wedge h k))
        dsimp only [act]
        simp only [lift_wedge, map_mul, MulAut.mul_apply]; congr 1; group
      exact DFunLike.congr_fun hcomp x }

/-- Definitional equality for `Subgroup.NonabelianExterior.actionRight` as a monoid homomorphism
on `H ∧ K`. -/
lemma actionRight_def (H K : Subgroup G) [H.Normal] [K.Normal] (k₀ : K) :
    (actionRight H K k₀).toMonoidHom =
      lift (fun h k ↦ wedge (K.conjActionOn H k₀ h) (k₀ * k * k₀⁻¹))
        (isNonabelianTensorMap_actionRight_wedge k₀) (actionRight_wedge_diag k₀) :=
  rfl

/-- Evaluation of `Subgroup.NonabelianExterior.actionRight` on an element `x : H ∧ K`. -/
theorem actionRight_apply (H K : Subgroup G) [H.Normal] [K.Normal] (k₀ : K)
    (x : H.NonabelianExterior K) :
    actionRight H K k₀ x =
      lift (fun h k ↦ wedge (K.conjActionOn H k₀ h) (k₀ * k * k₀⁻¹))
        (isNonabelianTensorMap_actionRight_wedge k₀) (actionRight_wedge_diag k₀) x :=
  rfl

@[simp, grind =]
theorem actionLeft_wedge (h₀ h : H) (k : K) :
    actionLeft H K h₀ (wedge h k) = wedge (h₀ * h * h₀⁻¹) (H.conjActionOn K h₀ k) :=
  lift_wedge _ (isNonabelianTensorMap_actionLeft_wedge h₀) (actionLeft_wedge_diag h₀) h k

@[simp, grind =]
theorem actionRight_wedge (k₀ : K) (h : H) (k : K) :
    actionRight H K k₀ (wedge h k) = wedge (K.conjActionOn H k₀ h) (k₀ * k * k₀⁻¹) :=
  lift_wedge _ (isNonabelianTensorMap_actionRight_wedge k₀) (actionRight_wedge_diag k₀) h k

end ExteriorUniversal

section TopTopEquiv

variable {G : Type*} [Group G]

/-- Auxiliary check that `(h, k) ↦ NonabelianExteriorSquare.wedge (h : G) (k : G)` is a
non-abelian tensor map for `(⊤ : Subgroup G)`. -/
theorem isNonabelianTensorMap_topTopWedge :
    IsNonabelianTensorMap
      ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤)
      (fun h k : ↥(⊤ : Subgroup G) ↦ NonabelianExteriorSquare.wedge (h : G) (k : G)) :=
  ⟨fun h₁ h₂ k ↦ by
    dsimp only
    rw [Subgroup.coe_mul, NonabelianExteriorSquare.wedge_mul_left]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply],
   fun h k₁ k₂ ↦ by
    dsimp only
    rw [Subgroup.coe_mul, NonabelianExteriorSquare.wedge_mul_right]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply]⟩

/-- Diagonal vanishing for `(h, k) ↦ NonabelianExteriorSquare.wedge (h : G) (k : G)`. -/
theorem topTopWedge_diag (x : G) (_hx : x ∈ (⊤ : Subgroup G) ⊓ ⊤) :
    NonabelianExteriorSquare.wedge
      ((⟨x, trivial⟩ : ↥(⊤ : Subgroup G)) : G)
      ((⟨x, trivial⟩ : ↥(⊤ : Subgroup G)) : G) = 1 :=
  NonabelianExteriorSquare.wedge_self x

/-- Auxiliary check that `(g₁, g₂) ↦ NonabelianExterior.wedge ⟨g₁, trivial⟩ ⟨g₂, trivial⟩` is
crossed-alternating. -/
theorem isCrossedAlternating_topTopWedge :
    IsCrossedAlternating (fun g₁ g₂ : G ↦
      wedge (⟨g₁, (trivial : g₁ ∈ (⊤ : Subgroup G))⟩ : ↥(⊤ : Subgroup G))
        (⟨g₂, (trivial : g₂ ∈ (⊤ : Subgroup G))⟩ : ↥(⊤ : Subgroup G))) :=
  ⟨fun g₁ g₂ h ↦ by
    dsimp only
    let mk : G → ↥(⊤ : Subgroup G) := fun x ↦ ⟨x, trivial⟩
    have hl := wedge_mul_left (mk g₁) (mk g₂) (mk h)
    have e₀ : mk (g₁ * g₂) = mk g₁ * mk g₂ := Subtype.ext rfl
    have e₁ : mk (g₁ * g₂ * g₁⁻¹) = mk g₁ * mk g₂ * (mk g₁)⁻¹ := Subtype.ext rfl
    have e₂ : mk (g₁ * h * g₁⁻¹) = (⊤ : Subgroup G).conjActionOn ⊤ (mk g₁) (mk h) :=
      Subtype.ext (coe_conjActionOn_apply (mk g₁) (mk h)).symm
    change wedge (mk (g₁ * g₂)) (mk h) =
      wedge (mk (g₁ * g₂ * g₁⁻¹)) (mk (g₁ * h * g₁⁻¹)) * wedge (mk g₁) (mk h)
    rw [e₀, e₁, e₂, hl],
   fun g h₁ h₂ ↦ by
    dsimp only
    let mk : G → ↥(⊤ : Subgroup G) := fun x ↦ ⟨x, trivial⟩
    have hr := wedge_mul_right (mk g) (mk h₁) (mk h₂)
    have e₀ : mk (h₁ * h₂) = mk h₁ * mk h₂ := Subtype.ext rfl
    have e₁ : mk (h₁ * g * h₁⁻¹) = (⊤ : Subgroup G).conjActionOn ⊤ (mk h₁) (mk g) :=
      Subtype.ext (coe_conjActionOn_apply (mk h₁) (mk g)).symm
    have e₂ : mk (h₁ * h₂ * h₁⁻¹) = mk h₁ * mk h₂ * (mk h₁)⁻¹ := Subtype.ext rfl
    change wedge (mk g) (mk (h₁ * h₂)) =
      wedge (mk g) (mk h₁) * wedge (mk (h₁ * g * h₁⁻¹)) (mk (h₁ * h₂ * h₁⁻¹))
    rw [e₀, e₁, e₂, hr],
   fun g ↦ wedge_self_of_mem_inf g ⟨trivial, trivial⟩⟩

/-- Canonical identification `(⊤ : Subgroup G).NonabelianExterior ⊤ ≃* NonabelianExteriorSquare G`.
-/
def topTopMulEquiv :
    (⊤ : Subgroup G).NonabelianExterior ⊤ ≃* NonabelianExteriorSquare G :=
  let fwd : (⊤ : Subgroup G).NonabelianExterior ⊤ →* NonabelianExteriorSquare G :=
    lift (fun h k : ↥(⊤ : Subgroup G) ↦ NonabelianExteriorSquare.wedge (h : G) (k : G))
      isNonabelianTensorMap_topTopWedge topTopWedge_diag
  let bwd : NonabelianExteriorSquare G →* (⊤ : Subgroup G).NonabelianExterior ⊤ :=
    NonabelianExteriorSquare.lift
      (fun g₁ g₂ : G ↦
        wedge (⟨g₁, trivial⟩ : ↥(⊤ : Subgroup G)) (⟨g₂, trivial⟩ : ↥(⊤ : Subgroup G)))
      isCrossedAlternating_topTopWedge
  { toFun := fwd
    invFun := bwd
    map_mul' := map_mul fwd
    left_inv x := by
      have hcomp : bwd.comp fwd = MonoidHom.id _ := hom_ext fun h k ↦ by
        change bwd (fwd (wedge h k)) = wedge h k
        dsimp only [fwd, bwd]
        rw [lift_wedge, NonabelianExteriorSquare.lift_wedge]
      exact DFunLike.congr_fun hcomp x
    right_inv y := by
      have hcomp : fwd.comp bwd = MonoidHom.id _ := NonabelianExteriorSquare.hom_ext fun g h ↦ by
        change fwd (bwd (NonabelianExteriorSquare.wedge g h)) = NonabelianExteriorSquare.wedge g h
        dsimp only [fwd, bwd]
        rw [NonabelianExteriorSquare.lift_wedge, lift_wedge]
      exact DFunLike.congr_fun hcomp y }

@[simp, grind =]
theorem topTopMulEquiv_wedge (h k : ↥(⊤ : Subgroup G)) :
    topTopMulEquiv (G := G) (wedge h k) = NonabelianExteriorSquare.wedge (h : G) (k : G) :=
  lift_wedge _ isNonabelianTensorMap_topTopWedge topTopWedge_diag h k

@[simp, grind =]
theorem topTopMulEquiv_symm_wedge (g₁ g₂ : G) :
    (topTopMulEquiv (G := G)).symm (NonabelianExteriorSquare.wedge g₁ g₂) =
      wedge (⟨g₁, trivial⟩ : ↥(⊤ : Subgroup G)) (⟨g₂, trivial⟩ : ↥(⊤ : Subgroup G)) :=
  NonabelianExteriorSquare.lift_wedge _ isCrossedAlternating_topTopWedge g₁ g₂

end TopTopEquiv

end NonabelianExterior

section SchurMultiplier

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- The Schur multiplier `M(G, H, K) = ker κ'_{H, K}` of the triple `(G, H, K)`. -/
def schurMultiplierTriple : Subgroup (H.NonabelianExterior K) :=
  (NonabelianExterior.exteriorKappaHom H K).ker

/-- Definitional equality for `Subgroup.schurMultiplierTriple`. -/
lemma schurMultiplierTriple_def :
    H.schurMultiplierTriple K = (NonabelianExterior.exteriorKappaHom H K).ker :=
  rfl

@[simp, grind =]
theorem mem_schurMultiplierTriple_iff {x : H.NonabelianExterior K} :
    x ∈ H.schurMultiplierTriple K ↔ NonabelianExterior.exteriorKappaHom H K x = 1 :=
  MonoidHom.mem_ker

/-- Normality of the Schur multiplier `M(G, H, K)` of the triple `(G, H, K)` in `H ∧ K`. -/
instance instNormalSchurMultiplierTriple : (H.schurMultiplierTriple K).Normal := by
  change (NonabelianExterior.exteriorKappaHom H K).ker.Normal
  infer_instance

/-- `M(G, H, K)` equals the image of `J(G, H, K)` under `NonabelianExterior.mkHom H K`. -/
theorem schurMultiplierTriple_eq_map_tensorKernel :
    H.schurMultiplierTriple K =
      (H.tensorKernel K).map (NonabelianExterior.mkHom H K) := by
  ext x
  obtain ⟨t, rfl⟩ := NonabelianExterior.mkHom_surjective H K x
  rw [mem_schurMultiplierTriple_iff, Subgroup.mem_map]
  constructor
  · intro ht
    refine ⟨t, ?_, rfl⟩
    rw [mem_tensorKernel_iff, ← NonabelianExterior.exteriorKappaHom_mkHom H K,
      MonoidHom.comp_apply, ht]
  · rintro ⟨s, hs, hst⟩
    rw [← hst, ← MonoidHom.comp_apply, NonabelianExterior.exteriorKappaHom_mkHom H K,
      (mem_tensorKernel_iff H K).mp hs]

/-- `M(G, H, K)` lies in the center of `H ∧ K`. -/
theorem schurMultiplierTriple_le_center :
    H.schurMultiplierTriple K ≤ Subgroup.center (H.NonabelianExterior K) := by
  rw [schurMultiplierTriple_eq_map_tensorKernel H K]
  rintro x ⟨t, ht, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨s, rfl⟩ := NonabelianExterior.mkHom_surjective H K y
  have hcomm := Subgroup.mem_center_iff.mp (tensorKernel_le_center H K ht) s
  rw [← map_mul, ← map_mul, hcomm]

/-- Commutativity of the central Schur multiplier `M(G, H, K)` of the triple `(G, H, K)`. -/
instance instIsMulCommutativeSchurMultiplierTriple :
    IsMulCommutative ↥(H.schurMultiplierTriple K) :=
  ⟨⟨fun a b ↦ Subtype.ext ((Subgroup.mem_center_iff.mp
    (schurMultiplierTriple_le_center H K a.property) b.val).symm)⟩⟩

/-- Canonical isomorphism `(H ∧ K) ⧸ M(G, H, K) ≃* ⁅H, K⁆`. -/
noncomputable def quotientSchurMultiplierTripleMulEquiv :
    (H.NonabelianExterior K ⧸ H.schurMultiplierTriple K) ≃* ↥⁅H, K⁆ :=
  QuotientGroup.quotientKerEquivOfSurjective (NonabelianExterior.exteriorKappaHom H K)
    (NonabelianExterior.exteriorKappaHom_surjective H K)

/-- Definitional equality for `Subgroup.quotientSchurMultiplierTripleMulEquiv`. -/
lemma quotientSchurMultiplierTripleMulEquiv_def :
    H.quotientSchurMultiplierTripleMulEquiv K =
      QuotientGroup.quotientKerEquivOfSurjective (NonabelianExterior.exteriorKappaHom H K)
        (NonabelianExterior.exteriorKappaHom_surjective H K) :=
  rfl

@[simp, grind =]
theorem quotientSchurMultiplierTripleMulEquiv_mk (x : H.NonabelianExterior K) :
    H.quotientSchurMultiplierTripleMulEquiv K (QuotientGroup.mk x) =
      NonabelianExterior.exteriorKappaHom H K x :=
  rfl

@[simp, grind =]
theorem quotientSchurMultiplierTripleMulEquiv_symm_exteriorKappaHom
    (x : H.NonabelianExterior K) :
    (H.quotientSchurMultiplierTripleMulEquiv K).symm
        (NonabelianExterior.exteriorKappaHom H K x) =
      QuotientGroup.mk x :=
  (H.quotientSchurMultiplierTripleMulEquiv K).symm_apply_eq.mpr
    (quotientSchurMultiplierTripleMulEquiv_mk H K x).symm

@[simp, grind =]
theorem quotientSchurMultiplierTripleMulEquiv_symm_commutator (h : H) (k : K) :
    (H.quotientSchurMultiplierTripleMulEquiv K).symm
        ⟨⁅(h : G), (k : G)⁆, Subgroup.commutator_mem_commutator h.property k.property⟩ =
      QuotientGroup.mk (NonabelianExterior.wedge h k) := by
  rw [← NonabelianExterior.exteriorKappaHom_wedge h k,
    quotientSchurMultiplierTripleMulEquiv_symm_exteriorKappaHom]

end SchurMultiplier

/-! ### Symmetry of tensor products, exterior products, and kernels -/

section Symmetry

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- Swap anti-isomorphism check: `(h, k) ↦ (k ⊗ h)⁻¹` is a non-abelian tensor map `H → K → (K ⊗ H)`.
-/
theorem isNonabelianTensorMap_swapTprod :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun (h : H) (k : K) ↦
        (NonabelianTensorProduct.tprod (K.conjActionOn H) (H.conjActionOn K) k h)⁻¹) := by
  refine ⟨fun h₁ h₂ k ↦ ?_, fun h k₁ k₂ ↦ ?_⟩
  · dsimp only
    rw [NonabelianTensorProduct.tprod_mul_right, mul_inv_rev]
  · dsimp only
    rw [NonabelianTensorProduct.tprod_mul_left, mul_inv_rev]

/-- Canonical swap isomorphism `H ⊗ K ≃* K ⊗ H` sending `h ⊗ k ↦ (k ⊗ h)⁻¹`. -/
def tensorSwapMulEquiv :
    NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) ≃*
      NonabelianTensorProduct (K.conjActionOn H) (H.conjActionOn K) :=
  let fwd := NonabelianTensorProduct.lift _ (isNonabelianTensorMap_swapTprod H K)
  let bwd := NonabelianTensorProduct.lift _ (isNonabelianTensorMap_swapTprod K H)
  { toFun := fwd
    invFun := bwd
    map_mul' := map_mul fwd
    left_inv x := by
      have hcomp : bwd.comp fwd = MonoidHom.id _ := NonabelianTensorProduct.hom_ext fun h k ↦ by
        change bwd (fwd (NonabelianTensorProduct.tprod _ _ h k)) =
          NonabelianTensorProduct.tprod _ _ h k
        dsimp only [fwd, bwd]
        rw [NonabelianTensorProduct.lift_tprod, map_inv, NonabelianTensorProduct.lift_tprod,
          inv_inv]
      exact DFunLike.congr_fun hcomp x
    right_inv y := by
      have hcomp : fwd.comp bwd = MonoidHom.id _ := NonabelianTensorProduct.hom_ext fun k h ↦ by
        change fwd (bwd (NonabelianTensorProduct.tprod _ _ k h)) =
          NonabelianTensorProduct.tprod _ _ k h
        dsimp only [fwd, bwd]
        rw [NonabelianTensorProduct.lift_tprod, map_inv, NonabelianTensorProduct.lift_tprod,
          inv_inv]
      exact DFunLike.congr_fun hcomp y }

@[simp, grind =]
theorem tensorSwapMulEquiv_tprod (h : H) (k : K) :
    tensorSwapMulEquiv H K
        (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k) =
      (NonabelianTensorProduct.tprod (K.conjActionOn H) (H.conjActionOn K) k h)⁻¹ :=
  NonabelianTensorProduct.lift_tprod _ (isNonabelianTensorMap_swapTprod H K) h k

@[simp]
theorem tensorSwapMulEquiv_symm :
    (tensorSwapMulEquiv H K).symm = tensorSwapMulEquiv K H :=
  rfl

/-- Inverse evaluation of `Subgroup.tensorSwapMulEquiv` on a pure tensor `k ⊗ h`. -/
theorem tensorSwapMulEquiv_symm_tprod (k : K) (h : H) :
    (tensorSwapMulEquiv H K).symm
        (NonabelianTensorProduct.tprod (K.conjActionOn H) (H.conjActionOn K) k h) =
      (NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k)⁻¹ :=
  tensorSwapMulEquiv_tprod K H k h

/-- Vanishing equivalence `h ⊗ k = 1 ↔ k ⊗ h = 1`. -/
theorem tprod_eq_one_iff_swap {h : H} {k : K} :
    NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k = 1 ↔
      NonabelianTensorProduct.tprod (K.conjActionOn H) (H.conjActionOn K) k h = 1 := by
  constructor
  · intro ht
    have hsw := congrArg (tensorSwapMulEquiv H K) ht
    rwa [tensorSwapMulEquiv_tprod, map_one, inv_eq_one] at hsw
  · intro ht
    have hsw := congrArg (tensorSwapMulEquiv K H) ht
    rwa [tensorSwapMulEquiv_tprod, map_one, inv_eq_one] at hsw

private theorem tensorKappaHom_comp_tensorSwapMulEquiv :
    (MulEquiv.subgroupCongr (Subgroup.commutator_comm H K)).toMonoidHom.comp
        (H.tensorKappaHom K) =
      (K.tensorKappaHom H).comp (tensorSwapMulEquiv H K).toMonoidHom := by
  refine NonabelianTensorProduct.hom_ext fun h k ↦ Subtype.ext ?_
  change (H.tensorKappaHom K (NonabelianTensorProduct.tprod _ _ h k) : G) =
    (K.tensorKappaHom H (tensorSwapMulEquiv H K
      (NonabelianTensorProduct.tprod _ _ h k)) : G)
  rw [coe_tensorKappaHom_tprod, tensorSwapMulEquiv_tprod, map_inv, InvMemClass.coe_inv,
    coe_tensorKappaHom_tprod, commutatorElement_inv]

/-- Swap symmetry of `J(G, H, K)`: `tensorSwapMulEquiv H K t ∈ K.tensorKernel H ↔
t ∈ H.tensorKernel K`. -/
theorem tensorSwapMulEquiv_mem_tensorKernel_iff
    {t : NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)} :
    tensorSwapMulEquiv H K t ∈ K.tensorKernel H ↔ t ∈ H.tensorKernel K := by
  rw [mem_tensorKernel_iff, mem_tensorKernel_iff]
  have hcomp := DFunLike.congr_fun (tensorKappaHom_comp_tensorSwapMulEquiv H K) t
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hcomp
  rw [← hcomp, map_eq_one_iff _ (MulEquiv.subgroupCongr _).injective]

/-- Symmetry of the commutator kernel `|J(G, H, K)| = |J(G, K, H)|`. -/
theorem natCard_tensorKernel_comm :
    Nat.card ↥(H.tensorKernel K) = Nat.card ↥(K.tensorKernel H) := by
  let e : ↥(H.tensorKernel K) ≃* ↥(K.tensorKernel H) :=
    { toFun := fun t ↦ ⟨tensorSwapMulEquiv H K t.val,
        (tensorSwapMulEquiv_mem_tensorKernel_iff H K).mpr t.property⟩
      invFun := fun s ↦ ⟨(tensorSwapMulEquiv H K).symm s.val, by
        rw [← tensorSwapMulEquiv_mem_tensorKernel_iff H K, MulEquiv.apply_symm_apply]
        exact s.property⟩
      left_inv := fun t ↦ Subtype.ext ((tensorSwapMulEquiv H K).symm_apply_apply t.val)
      right_inv := fun s ↦ Subtype.ext ((tensorSwapMulEquiv H K).apply_symm_apply s.val)
      map_mul' := fun a b ↦ Subtype.ext (map_mul (tensorSwapMulEquiv H K) a.val b.val) }
  exact Nat.card_congr e.toEquiv

/-- Swap anti-isomorphism check: `(h, k) ↦ (k ∧ h)⁻¹` is a non-abelian tensor map. -/
theorem isNonabelianTensorMap_swapWedge :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun (h : H) (k : K) ↦ (NonabelianExterior.wedge k h)⁻¹) :=
  ⟨fun h₁ h₂ k ↦ by dsimp only; rw [NonabelianExterior.wedge_mul_right, mul_inv_rev],
   fun h k₁ k₂ ↦ by dsimp only; rw [NonabelianExterior.wedge_mul_left, mul_inv_rev]⟩

/-- Canonical swap isomorphism `H ∧ K ≃* K ∧ H` sending `h ∧ k ↦ (k ∧ h)⁻¹`. -/
def exteriorSwapMulEquiv : H.NonabelianExterior K ≃* K.NonabelianExterior H :=
  let fwd := NonabelianExterior.lift _ (isNonabelianTensorMap_swapWedge H K) fun x hx ↦ by
    simp only [NonabelianExterior.wedge_self_of_mem_inf (H := K) (K := H) x ⟨hx.2, hx.1⟩, inv_one]
  let bwd := NonabelianExterior.lift _ (isNonabelianTensorMap_swapWedge K H) fun x hx ↦ by
    simp only [NonabelianExterior.wedge_self_of_mem_inf (H := H) (K := K) x ⟨hx.2, hx.1⟩, inv_one]
  { toFun := fwd
    invFun := bwd
    map_mul' := map_mul fwd
    left_inv x := by
      have hcomp : bwd.comp fwd = MonoidHom.id _ := NonabelianExterior.hom_ext fun h k ↦ by
        change bwd (fwd (NonabelianExterior.wedge h k)) = NonabelianExterior.wedge h k
        dsimp only [fwd, bwd]
        rw [NonabelianExterior.lift_wedge, map_inv, NonabelianExterior.lift_wedge, inv_inv]
      exact DFunLike.congr_fun hcomp x
    right_inv y := by
      have hcomp : fwd.comp bwd = MonoidHom.id _ := NonabelianExterior.hom_ext fun k h ↦ by
        change fwd (bwd (NonabelianExterior.wedge k h)) = NonabelianExterior.wedge k h
        dsimp only [fwd, bwd]
        rw [NonabelianExterior.lift_wedge, map_inv, NonabelianExterior.lift_wedge, inv_inv]
      exact DFunLike.congr_fun hcomp y }

@[simp, grind =]
theorem exteriorSwapMulEquiv_wedge (h : H) (k : K) :
    exteriorSwapMulEquiv H K (NonabelianExterior.wedge h k) =
      (NonabelianExterior.wedge k h)⁻¹ :=
  NonabelianExterior.lift_wedge _ (isNonabelianTensorMap_swapWedge H K)
    (fun x hx ↦ by
      simp only [NonabelianExterior.wedge_self_of_mem_inf (H := K) (K := H) x ⟨hx.2, hx.1⟩,
        inv_one]) h k

@[simp]
theorem exteriorSwapMulEquiv_symm :
    (exteriorSwapMulEquiv H K).symm = exteriorSwapMulEquiv K H :=
  rfl

/-- Inverse evaluation of `Subgroup.exteriorSwapMulEquiv` on a pure exterior generator `k ∧ h`. -/
theorem exteriorSwapMulEquiv_symm_wedge (k : K) (h : H) :
    (exteriorSwapMulEquiv H K).symm (NonabelianExterior.wedge k h) =
      (NonabelianExterior.wedge h k)⁻¹ :=
  exteriorSwapMulEquiv_wedge K H k h

/-- Vanishing equivalence `h ∧ k = 1 ↔ k ∧ h = 1`. -/
theorem wedge_eq_one_iff_swap {h : H} {k : K} :
    NonabelianExterior.wedge h k = 1 ↔ NonabelianExterior.wedge k h = 1 :=
  ⟨fun hw ↦ by
    have hsw := congrArg (exteriorSwapMulEquiv H K) hw
    rwa [exteriorSwapMulEquiv_wedge, map_one, inv_eq_one] at hsw,
   fun hw ↦ by
    have hsw := congrArg (exteriorSwapMulEquiv K H) hw
    rwa [exteriorSwapMulEquiv_wedge, map_one, inv_eq_one] at hsw⟩

end Symmetry

/-! ### Explicit nontriviality witnesses -/

section Witnesses

private def signZModTwo : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2) where
  toFun g := if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g₁) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign g₂) with h₂ | h₂ <;>
      · simp only [h₁, h₂, mul_neg, neg_neg, mul_one]; decide

private lemma signZModTwo_conj (x y : Equiv.Perm (Fin 3)) :
    signZModTwo (x * y * x⁻¹) = signZModTwo y := by
  simp only [map_mul, map_inv]; rw [mul_comm (signZModTwo x), mul_inv_cancel_right]

private lemma isNonabelianTensorMap_signMul :
    IsNonabelianTensorMap
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
      (fun g h : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) ↦
        Multiplicative.ofAdd
          (Multiplicative.toAdd (signZModTwo g.val) * Multiplicative.toAdd
              (signZModTwo h.val))) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · dsimp only
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, signZModTwo_conj]
    rw [signZModTwo.map_mul, toAdd_mul, add_mul, ofAdd_add, mul_comm]
  · dsimp only
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_conjActionOn_apply, signZModTwo_conj]
    rw [signZModTwo.map_mul, toAdd_mul, mul_add, ofAdd_add]

/-- Non-abelian nontriviality witness for `J(S₃) = J(S₃, ⊤, ⊤)`: `(0 1) ⊗ (0 1)` is a non-identity
element of `(⊤ : Subgroup (Equiv.Perm (Fin 3))).tensorKernel ⊤`. -/
instance instNontrivialTensorKernelPermFin3 :
    Nontrivial ↥((⊤ : Subgroup (Equiv.Perm (Fin 3))).tensorKernel ⊤) := by
  let s : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) := ⟨Equiv.swap 0 1, trivial⟩
  let t := NonabelianTensorProduct.tprod ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
    ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤) s s
  have ht_ker : t ∈ (⊤ : Subgroup (Equiv.Perm (Fin 3))).tensorKernel ⊤ :=
    (mem_tensorKernel_tprod_iff (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤).mpr rfl
  refine ⟨⟨⟨t, ht_ker⟩, 1, fun h1 ↦ ?_⟩⟩
  have hφ := congrArg (NonabelianTensorProduct.lift _ isNonabelianTensorMap_signMul)
    (congrArg Subtype.val h1)
  rw [OneMemClass.coe_one, map_one] at hφ
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  change Multiplicative.ofAdd (Multiplicative.toAdd (signZModTwo (Equiv.swap 0 1)) *
    Multiplicative.toAdd (signZModTwo (Equiv.swap 0 1))) = 1 at hφ
  simp [signZModTwo, hsign] at hφ

/-- Non-abelian witness that `(⊤ : Subgroup (Equiv.Perm (Fin 3))).NonabelianExterior ⊤` is
nontrivial, detected by `(0 1) ∧ (1 2) ≠ 1`. -/
instance instNontrivialNonabelianExteriorPermFin3 :
    Nontrivial ((⊤ : Subgroup (Equiv.Perm (Fin 3))).NonabelianExterior ⊤) := by
  refine ⟨⟨NonabelianExterior.wedge (⟨Equiv.swap 0 1, trivial⟩ :
    ↥(⊤ : Subgroup (Equiv.Perm (Fin 3)))) ⟨Equiv.swap 1 2, trivial⟩, 1, fun h1 ↦ ?_⟩⟩
  have hk := congrArg (NonabelianExterior.exteriorKappaHom ⊤ ⊤) h1
  rw [NonabelianExterior.exteriorKappaHom_wedge, map_one, Subtype.ext_iff,
    OneMemClass.coe_one] at hk
  exact (by decide : ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ ≠ 1) hk

/-- Nontriviality witness for `M(C₂ × C₂, ⊤, ⊤)`: in `G = Multiplicative (ZMod 2) ×
Multiplicative (ZMod 2)`, `(1, 0) ∧ (0, 1)` is a non-identity element of
`(⊤ : Subgroup G).schurMultiplierTriple ⊤`. -/
instance instNontrivialSchurMultiplierTripleZModTwoProd :
    Nontrivial
      ↥((⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).schurMultiplierTriple
        ⊤) := by
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
  let det2 : ↥(⊤ : Subgroup G) → ↥(⊤ : Subgroup G) → Multiplicative (ZMod 2) := fun x y ↦
    Multiplicative.ofAdd (Multiplicative.toAdd x.val.1 * Multiplicative.toAdd y.val.2 -
      Multiplicative.toAdd y.val.1 * Multiplicative.toAdd x.val.2)
  have hdet2 : IsNonabelianTensorMap
      ((⊤ : Subgroup G).conjActionOn ⊤) ((⊤ : Subgroup G).conjActionOn ⊤) det2 := by
    refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩ <;>
      · dsimp only [det2]
        simp only [Subgroup.coe_mul, coe_conjActionOn_apply, mul_inv_cancel_comm]
        rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul, toAdd_mul, ← ofAdd_add]; congr 1; ring
  let φ := NonabelianExterior.lift det2 hdet2 fun x _ ↦ by
    dsimp only [det2]; rw [sub_self, ofAdd_zero]
  let a : ↥(⊤ : Subgroup G) := ⟨(Multiplicative.ofAdd 1, 1), trivial⟩
  let b : ↥(⊤ : Subgroup G) := ⟨(1, Multiplicative.ofAdd 1), trivial⟩
  have hw_ker : NonabelianExterior.wedge a b ∈ (⊤ : Subgroup G).schurMultiplierTriple ⊤ := by
    rw [mem_schurMultiplierTriple_iff, NonabelianExterior.exteriorKappaHom_wedge]
    exact Subtype.ext (commutatorElement_eq_one_iff_commute.mpr (Commute.all a.val b.val))
  refine ⟨⟨⟨NonabelianExterior.wedge a b, hw_ker⟩, 1, fun h1 ↦ ?_⟩⟩
  have hval := congrArg (fun z : ↥((⊤ : Subgroup G).schurMultiplierTriple ⊤) ↦ φ z.val) h1
  rw [OneMemClass.coe_one, map_one] at hval
  change φ (NonabelianExterior.wedge a b) = 1 at hval
  rw [NonabelianExterior.lift_wedge] at hval
  simp [det2, a, b] at hval

end Witnesses

end Subgroup
