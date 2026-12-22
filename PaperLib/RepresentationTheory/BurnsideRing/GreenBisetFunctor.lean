module

public import PaperLib.RepresentationTheory.BurnsideRing.BisetCategory
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Biset Functors and Bouc's Green Biset Functors

This module develops the diagonal homomorphism and biset-category Frobenius and projection exchange
identities, Bouc's replete group classes (`RepleteGroupClass`) and $R$-linear biset categories
$R\mathcal{D}$ (`BisetCatObj`), biset functors $\mathcal{F}_R$ and $\mathcal{F}_{\mathcal{D}, R}$
(`BisetFunctor`, `DBisetFunctor`), and Bouc's monoidal Green biset functors (`GreenBisetFunctor`,
`DGreenBisetFunctor`) with their categories and restriction functors.

## Main declarations

- `BurnsideRing.diagHom`, `BurnsideRing.comp_rightHomBiset_diag_cross_leftHomBiset_id`,
  `BurnsideRing.comp_rightHomBiset_diag_cross_id_leftHomBiset`,
  `BurnsideRing.comp_leftHomBiset_prodMap_id_rightHomBiset_fst`,
  `BurnsideRing.comp_leftHomBiset_id_prodMap_rightHomBiset_snd`: diagonal homomorphism and
  biset-category Frobenius and projection exchange identities.
- `BurnsideRing.BisetFunctor`, `BurnsideRing.BisetFunctor.resMap`,
  `BurnsideRing.BisetFunctor.indMap`, `BurnsideRing.BisetFunctor.infMap`,
  `BurnsideRing.BisetFunctor.defMap`, `BurnsideRing.BisetFunctor.isoMap`,
  `BurnsideRing.BisetFunctor.Hom`, `BurnsideRing.BisetFunctor.instCategory`: biset functors
  over a commutative ring $R$, elementary functorial operations, morphisms, and category structure.
- `BurnsideRing.GreenBisetFunctor`, `BurnsideRing.GreenBisetFunctor.Hom`,
  `BurnsideRing.GreenBisetFunctor.instCategory`: Bouc's monoidal Green biset functors and their
  category.
- `BurnsideRing.RepleteGroupClass`, `BurnsideRing.BisetCatObj`,
  `BurnsideRing.DBisetFunctor`, `BurnsideRing.DBisetFunctor.Hom`,
  `BurnsideRing.DBisetFunctor.instCategory`, `BurnsideRing.DGreenBisetFunctor`,
  `BurnsideRing.DGreenBisetFunctor.Hom`, `BurnsideRing.DGreenBisetFunctor.instCategory`,
  `BurnsideRing.BisetFunctor.restrict`, `BurnsideRing.GreenBisetFunctor.restrict`: replete group
  classes $\mathcal{D}$, full $R$-linear biset subcategories $R\mathcal{D}$, $\mathcal{D}$-biset
  functors $\mathcal{F}_{\mathcal{D}, R}$, Green $\mathcal{D}$-biset functors, and restriction
  from $\mathcal{C}$ to $\mathcal{D}$.

## References

* Ibrahima Tounkara, *Simplicial Burnside ring*, arXiv:2109.12620 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open CategoryTheory
open scoped Pointwise TensorProduct

universe v u w

namespace BurnsideRing

section BisetCategoryIdentities

/-- Diagonal group homomorphism $G \to^* G \times G$, $g \mapsto (g, g)$. -/
def diagHom (G : Type*) [Group G] : G →* G × G :=
  (MonoidHom.id G).prod (MonoidHom.id G)

/-- Definitional unfolding for `BurnsideRing.diagHom`. -/
lemma diagHom_def (G : Type*) [Group G] :
    diagHom G = (MonoidHom.id G).prod (MonoidHom.id G) := by rfl

/-- Pointwise evaluation of `BurnsideRing.diagHom` sends $g$ to $(g, g)$. -/
@[simp, grind =] lemma diagHom_apply {G : Type*} [Group G] (g : G) :
    diagHom G g = (g, g) := by rfl

private lemma ofBiset_eq_basis_of_orb {H G U : Type*} [Group H] [Group G] [Finite H] [Finite G]
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] (w₀ : U)
    (h_orb : ∀ q : U, ∃ (h : H) (g : G), h • (MulOpposite.op g • w₀) = q)
    (L : Subgroup (H × G))
    (hmem : ∀ h g, (h, g) ∈ MulAction.bisetPointStabilizer H G w₀ ↔ (h, g) ∈ L) :
    BisetGroup.ofBiset (H := H) (G := G) U = BisetGroup.basis (OrbitType.mk L) := by
  have hTr : MulAction.IsTransitiveBiset H G U := ⟨⟨w₀⟩, fun q₁ q₂ ↦ by
    obtain ⟨h₁, g₁, rfl⟩ := h_orb q₁
    obtain ⟨h₂, g₂, rfl⟩ := h_orb q₂
    refine ⟨h₂ * h₁⁻¹, g₁⁻¹ * g₂, ?_⟩
    rw [smul_comm (h₂ * h₁⁻¹), mul_smul h₂ h₁⁻¹, inv_smul_smul, ← smul_comm h₂, ← mul_smul,
      ← MulOpposite.op_mul, mul_inv_cancel_left]⟩
  rw [BisetGroup.ofBiset_eq_basis_of_isTransitiveBiset hTr w₀]
  congr 2; ext ⟨h, g⟩; exact hmem h g

private lemma mem_bisetPointStabilizer_amalgamated_mk_iff {H K G A B : Type*}
    [Group H] [Group K] [Group G] [MulAction H A] [MulAction Kᵐᵒᵖ A] [SMulCommClass H Kᵐᵒᵖ A]
    [MulAction K B] [MulAction Gᵐᵒᵖ B] [SMulCommClass K Gᵐᵒᵖ B] (a₀ : A) (b₀ : B)
    (h : H) (g : G) :
    (h, g) ∈ MulAction.bisetPointStabilizer H G (MulAction.AmalgamatedBiset.mk K a₀ b₀) ↔
      ∃ k : K, MulOpposite.op k • a₀ = h • a₀ ∧ k⁻¹ • b₀ = MulOpposite.op g⁻¹ • b₀ := by
  rw [MulAction.mem_bisetPointStabilizer_iff, MulAction.bisetProdSMul_apply,
    MulAction.AmalgamatedBiset.right_smul_mk, MulAction.AmalgamatedBiset.left_smul_mk,
    MulAction.AmalgamatedBiset.mk_eq_mk_iff]
  exact ⟨fun ⟨s, hs₁, hs₂⟩ ↦ ⟨s⁻¹,
      by conv_lhs => rw [hs₁, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul],
      by conv_lhs => rw [inv_inv, hs₂, smul_inv_smul]⟩,
    fun ⟨k, hk₁, hk₂⟩ ↦ ⟨k⁻¹,
      by conv_rhs => rw [← hk₁, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul],
      by conv_rhs => rw [← hk₂, inv_inv, smul_inv_smul]⟩⟩

/-- Biset-category identity underlying left Frobenius reciprocity for $\alpha : K \to^* G$:
$\mathrm{rightHomBiset}(\Delta_G) \circ (\mathrm{leftHomBiset}(\alpha) \times \mathrm{id}_G) =
\mathrm{leftHomBiset}(\alpha) \circ \mathrm{rightHomBiset}(\Delta_K) \circ
(\mathrm{id}_K \times \mathrm{rightHomBiset}(\alpha))$. -/
theorem comp_rightHomBiset_diag_cross_leftHomBiset_id
    {K G : Type*} [Group K] [Finite K] [Group G] [Finite G] (α : K →* G) :
    BisetGroup.comp (rightHomBiset (diagHom G))
        (BisetGroup.cross (leftHomBiset α) (BisetGroup.id : BisetGroup G G)) =
      BisetGroup.comp (leftHomBiset α)
        (BisetGroup.comp (rightHomBiset (diagHom K))
          (BisetGroup.cross (BisetGroup.id : BisetGroup K K) (rightHomBiset α))) := by
  rw [← rightHomBiset_id (G := K), cross_rightHomBiset, comp_rightHomBiset,
    rightHomBiset_eq_basis (α := ((MonoidHom.id K).prodMap α).comp (diagHom K)),
    comp_leftHomBiset_basis, ← leftHomBiset_id (G := G), cross_leftHomBiset, rightHomBiset_def,
    leftHomBiset_def, BisetGroup.comp_ofBiset]
  let U := MulAction.AmalgamatedBiset (G × G) (MulAction.RightHomBiset (diagHom G))
    (MulAction.LeftHomBiset (α.prodMap (MonoidHom.id G)))
  let _ : Finite U := Quotient.finite _
  let w₀ : U := MulAction.AmalgamatedBiset.mk (G × G)
    (MulAction.RightHomBiset.ofGroup (1, 1)) (MulAction.LeftHomBiset.ofGroup (1, 1))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · refine MulAction.AmalgamatedBiset.ind fun ⟨⟨x₁, x₂⟩⟩ ⟨⟨y₁, y₂⟩⟩ ↦
      ⟨x₁ * y₁, (1, (x₁ * y₁)⁻¹ * (x₂ * y₂)), (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨(y₁⁻¹, (x₁ * y₁)⁻¹ * x₂), ?_, ?_⟩⟩
    · ext <;> simp [diagHom_apply, mul_assoc]
    · ext <;> simp [mul_assoc]
  · intro g p
    rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    constructor
    · rintro ⟨⟨s₁, s₂⟩, hs₁, hs₂⟩
      rw [MulAction.RightHomBiset.ext_iff, MulAction.RightHomBiset.val_right_smul,
        MulAction.RightHomBiset.val_left_smul] at hs₁
      rw [MulAction.LeftHomBiset.ext_iff, MulAction.LeftHomBiset.val_left_smul,
        MulAction.LeftHomBiset.val_right_smul] at hs₂
      have hs11 : s₁ = g := by simpa [diagHom_apply] using congrArg Prod.fst hs₁
      have hs12 : s₂ = g := by simpa [diagHom_apply] using congrArg Prod.snd hs₁
      have hs21 : s₁⁻¹ = (α p.1)⁻¹ := by
        simpa [MulOpposite.unop_op] using congrArg Prod.fst hs₂
      have hs22 : s₂⁻¹ = p.2⁻¹ := by
        simpa [MulOpposite.unop_op] using congrArg Prod.snd hs₂
      have hg1 : α p.1 = g := (inv_injective hs21).symm.trans hs11
      have hg2 : α p.1 = p.2 := (hg1.trans hs12.symm).trans (inv_injective hs22)
      refine Subgroup.mem_map.mpr ⟨(p.1, (p.1, α p.1)),
        by simp [MonoidHom.mem_graph, diagHom_apply], ?_⟩
      exact Prod.ext hg1 (Prod.ext rfl hg2)
    · intro hmem
      rcases Subgroup.mem_map.mp hmem with ⟨⟨k₀, p'⟩, hp', heq⟩
      rw [MonoidHom.mem_graph] at hp'
      have hg : α k₀ = g := congrArg Prod.fst heq
      have hp1 : p'.1 = p.1 := congrArg (Prod.fst ∘ Prod.snd) heq
      have hp2 : p'.2 = p.2 := congrArg (Prod.snd ∘ Prod.snd) heq
      have hk1 : k₀ = p.1 := by simpa [hp1] using congrArg Prod.fst hp'
      have hk2 : α k₀ = p.2 := by simpa [hp2] using congrArg Prod.snd hp'
      exact ⟨(g, g), by ext <;> simp [diagHom_apply],
        by ext <;> simp [← hg, hk1, ← hk2]⟩

/-- Biset-category identity underlying right Frobenius reciprocity for $\alpha : K \to^* G$:
$\mathrm{rightHomBiset}(\Delta_G) \circ (\mathrm{id}_G \times \mathrm{leftHomBiset}(\alpha)) =
\mathrm{leftHomBiset}(\alpha) \circ \mathrm{rightHomBiset}(\Delta_K) \circ
(\mathrm{rightHomBiset}(\alpha) \times \mathrm{id}_K)$. -/
theorem comp_rightHomBiset_diag_cross_id_leftHomBiset
    {K G : Type*} [Group K] [Finite K] [Group G] [Finite G] (α : K →* G) :
    BisetGroup.comp (rightHomBiset (diagHom G))
        (BisetGroup.cross (BisetGroup.id : BisetGroup G G) (leftHomBiset α)) =
      BisetGroup.comp (leftHomBiset α)
        (BisetGroup.comp (rightHomBiset (diagHom K))
          (BisetGroup.cross (rightHomBiset α) (BisetGroup.id : BisetGroup K K))) := by
  rw [← rightHomBiset_id (G := K), cross_rightHomBiset, comp_rightHomBiset,
    rightHomBiset_eq_basis (α := (α.prodMap (MonoidHom.id K)).comp (diagHom K)),
    comp_leftHomBiset_basis, ← leftHomBiset_id (G := G), cross_leftHomBiset, rightHomBiset_def,
    leftHomBiset_def, BisetGroup.comp_ofBiset]
  let U := MulAction.AmalgamatedBiset (G × G) (MulAction.RightHomBiset (diagHom G))
    (MulAction.LeftHomBiset ((MonoidHom.id G).prodMap α))
  let _ : Finite U := Quotient.finite _
  let w₀ : U := MulAction.AmalgamatedBiset.mk (G × G)
    (MulAction.RightHomBiset.ofGroup (1, 1)) (MulAction.LeftHomBiset.ofGroup (1, 1))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · refine MulAction.AmalgamatedBiset.ind fun ⟨⟨x₁, x₂⟩⟩ ⟨⟨y₁, y₂⟩⟩ ↦
      ⟨x₂ * y₂, ((x₂ * y₂)⁻¹ * (x₁ * y₁), 1), (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨((x₂ * y₂)⁻¹ * x₁, y₂⁻¹), ?_, ?_⟩⟩
    · ext <;> simp [diagHom_apply, mul_assoc]
    · ext <;> simp [mul_assoc]
  · intro g p
    rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    constructor
    · rintro ⟨⟨s₁, s₂⟩, hs₁, hs₂⟩
      rw [MulAction.RightHomBiset.ext_iff, MulAction.RightHomBiset.val_right_smul,
        MulAction.RightHomBiset.val_left_smul] at hs₁
      rw [MulAction.LeftHomBiset.ext_iff, MulAction.LeftHomBiset.val_left_smul,
        MulAction.LeftHomBiset.val_right_smul] at hs₂
      have hs11 : s₁ = g := by simpa [diagHom_apply] using congrArg Prod.fst hs₁
      have hs12 : s₂ = g := by simpa [diagHom_apply] using congrArg Prod.snd hs₁
      have hs21 : s₁⁻¹ = p.1⁻¹ := by
        simpa [MulOpposite.unop_op] using congrArg Prod.fst hs₂
      have hs22 : s₂⁻¹ = (α p.2)⁻¹ := by
        simpa [MulOpposite.unop_op] using congrArg Prod.snd hs₂
      have hg2 : α p.2 = g := (inv_injective hs22).symm.trans hs12
      have hg1 : α p.2 = p.1 := (hg2.trans hs11.symm).trans (inv_injective hs21)
      refine Subgroup.mem_map.mpr ⟨(p.2, (α p.2, p.2)),
        by simp [MonoidHom.mem_graph, diagHom_apply], ?_⟩
      exact Prod.ext hg2 (Prod.ext hg1 rfl)
    · intro hmem
      rcases Subgroup.mem_map.mp hmem with ⟨⟨k₀, p'⟩, hp', heq⟩
      rw [MonoidHom.mem_graph] at hp'
      have hg : α k₀ = g := congrArg Prod.fst heq
      have hp1 : p'.1 = p.1 := congrArg (Prod.fst ∘ Prod.snd) heq
      have hp2 : p'.2 = p.2 := congrArg (Prod.snd ∘ Prod.snd) heq
      have hk1 : α k₀ = p.1 := by simpa [hp1] using congrArg Prod.fst hp'
      have hk2 : k₀ = p.2 := by simpa [hp2] using congrArg Prod.snd hp'
      exact ⟨(g, g), by ext <;> simp [diagHom_apply],
        by ext <;> simp [← hg, ← hk1, hk2]⟩

/-- Exchange law for left-product homomorphism bisets and first-coordinate projections:
$\mathrm{leftHomBiset}(\alpha \times \mathrm{id}_H) \circ \mathrm{rightHomBiset}(\mathrm{fst}_{G,H})
= \mathrm{rightHomBiset}(\mathrm{fst}_{G',H}) \circ \mathrm{leftHomBiset}(\alpha)$. -/
theorem comp_leftHomBiset_prodMap_id_rightHomBiset_fst
    {G G' H : Type*} [Group G] [Finite G] [Group G'] [Finite G'] [Group H] [Finite H]
    (α : G →* G') :
    BisetGroup.comp (leftHomBiset (α.prodMap (MonoidHom.id H)))
        (rightHomBiset (MonoidHom.fst G H)) =
      BisetGroup.comp (rightHomBiset (MonoidHom.fst G' H)) (leftHomBiset α) := by
  rw [rightHomBiset_eq_basis, comp_leftHomBiset_basis, leftHomBiset_eq_basis,
    comp_rightHomBiset_basis_of_surjective (fun g' ↦ ⟨(g', 1), rfl⟩)]
  congr 2; ext ⟨⟨g', h⟩, g⟩
  rw [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨⟨⟨g₀, h₀⟩, g₁⟩, hg01, heq⟩
    rw [MonoidHom.mem_graph, MonoidHom.coe_fst] at hg01
    have hg0 : g₀ = g₁ := hg01
    have h1 : α g₀ = g' := congrArg (Prod.fst ∘ Prod.fst) heq
    have h2 : g₁ = g := congrArg Prod.snd heq
    exact Subgroup.mem_map.mpr ⟨(g, α g), rfl, Prod.ext (by simp [← h1, hg0, h2]) rfl⟩
  · intro hmem
    rcases Subgroup.mem_map.mp hmem with ⟨⟨x, y⟩, hxy, heq⟩
    rw [MonoidHom.mem_graph] at hxy
    have hx : x = g := congrArg Prod.snd heq
    have hy : y = g' := congrArg Prod.fst heq
    exact ⟨((g, h), g), rfl, by ext <;> simp [← hx, ← hy, hxy]⟩

/-- Exchange law for right-product homomorphism bisets and second-coordinate projections:
$\mathrm{leftHomBiset}(\mathrm{id}_G \times \beta) \circ \mathrm{rightHomBiset}(\mathrm{snd}_{G,H})
= \mathrm{rightHomBiset}(\mathrm{snd}_{G,H'}) \circ \mathrm{leftHomBiset}(\beta)$. -/
theorem comp_leftHomBiset_id_prodMap_rightHomBiset_snd
    {G H H' : Type*} [Group G] [Finite G] [Group H] [Finite H] [Group H'] [Finite H']
    (β : H →* H') :
    BisetGroup.comp (leftHomBiset ((MonoidHom.id G).prodMap β))
        (rightHomBiset (MonoidHom.snd G H)) =
      BisetGroup.comp (rightHomBiset (MonoidHom.snd G H')) (leftHomBiset β) := by
  rw [rightHomBiset_eq_basis, comp_leftHomBiset_basis, leftHomBiset_eq_basis,
    comp_rightHomBiset_basis_of_surjective (fun h' ↦ ⟨(1, h'), rfl⟩)]
  congr 2; ext ⟨⟨g, h'⟩, h⟩
  rw [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨⟨⟨g₀, h₀⟩, h₁⟩, hh01, heq⟩
    rw [MonoidHom.mem_graph, MonoidHom.coe_snd] at hh01
    have hh0 : h₀ = h₁ := hh01
    have h1 : β h₀ = h' := congrArg (Prod.snd ∘ Prod.fst) heq
    have h2 : h₁ = h := congrArg Prod.snd heq
    exact Subgroup.mem_map.mpr ⟨(h, β h), rfl, Prod.ext (by simp [← h1, hh0, h2]) rfl⟩
  · intro hmem
    rcases Subgroup.mem_map.mp hmem with ⟨⟨x, y⟩, hxy, heq⟩
    rw [MonoidHom.mem_graph] at hxy
    have hx : x = h := congrArg Prod.snd heq
    have hy : y = h' := congrArg Prod.fst heq
    exact ⟨((g, h), h), rfl, by ext <;> simp [← hx, ← hy, hxy]⟩

end BisetCategoryIdentities

section BisetFunctors

/-- A biset functor over a commutative ring $R$, assigning to each finite group $G$ an $R$-module
$F(G)$ and to each biset class $u \in B(H, G)$ an $R$-linear map $F(u) : F(G) \to_R F(H)$
functorially. -/
structure BisetFunctor (R : Type v) [CommRing R] where
  /-- $R$-module assigned to a finite group $G$. -/
  obj : ∀ (G : Type u) [Group G] [Finite G], Type w
  /-- Additive commutative group structure on $F(G)$. -/
  [addCommGroup : ∀ (G : Type u) [Group G] [Finite G], AddCommGroup (obj G)]
  /-- $R$-module structure on $F(G)$. -/
  [module : ∀ (G : Type u) [Group G] [Finite G], Module R (obj G)]
  /-- Functorial action of bisets $B(H, G) \to^+ (F(G) \to_R F(H))$. -/
  map {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] :
    BisetGroup H G →+ (obj G →ₗ[R] obj H)
  /-- Identity biset acts as the identity map. -/
  map_id (G : Type u) [Group G] [Finite G] : map (BisetGroup.id : BisetGroup G G) = LinearMap.id
  /-- Composition of bisets maps to composition of $R$-linear maps. -/
  map_comp {K H G : Type u} [Group K] [Finite K] [Group H] [Finite H] [Group G] [Finite G]
    (v : BisetGroup K H) (u : BisetGroup H G) :
    map (BisetGroup.comp v u) = (map v).comp (map u)

attribute [instance] BisetFunctor.addCommGroup BisetFunctor.module

namespace BisetFunctor

variable {R : Type v} [CommRing R]

/-- Pointwise evaluation of `F.map BisetGroup.id` is the identity. -/
@[simp, grind =] theorem map_id_apply (F : BisetFunctor.{v, u, w} R)
    {G : Type u} [Group G] [Finite G] (x : F.obj G) :
    F.map (BisetGroup.id : BisetGroup G G) x = x :=
  DFunLike.congr_fun (F.map_id G) x

/-- Pointwise evaluation of `F.map (BisetGroup.comp v u)` agrees with `F.map v (F.map u x)`. -/
@[simp, grind =] theorem map_comp_apply (F : BisetFunctor.{v, u, w} R)
    {K H G : Type u} [Group K] [Finite K] [Group H] [Finite H] [Group G] [Finite G]
    (v : BisetGroup K H) (u : BisetGroup H G) (x : F.obj G) :
    F.map (BisetGroup.comp v u) x = F.map v (F.map u x) :=
  DFunLike.congr_fun (F.map_comp v u) x

/-- Restriction map $F(\mathrm{Res}_H^G) : F(G) \to_R F(H)$ for a subgroup $H \le G$. -/
noncomputable def resMap (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : F.obj G →ₗ[R] F.obj H := F.map (resBiset H)

/-- Definitional unfolding for `BisetFunctor.resMap`. -/
lemma resMap_def (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : F.resMap H = F.map (resBiset H) := by rfl

/-- Pointwise evaluation of `BisetFunctor.resMap`. -/
@[simp, grind =] lemma resMap_apply (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (x : F.obj G) : F.resMap H x = F.map (resBiset H) x := by rfl

/-- Induction map $F(\mathrm{Ind}_H^G) : F(H) \to_R F(G)$ for a subgroup $H \le G$. -/
noncomputable def indMap (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : F.obj H →ₗ[R] F.obj G := F.map (indBiset H)

/-- Definitional unfolding for `BisetFunctor.indMap`. -/
lemma indMap_def (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) : F.indMap H = F.map (indBiset H) := by rfl

/-- Pointwise evaluation of `BisetFunctor.indMap`. -/
@[simp, grind =] lemma indMap_apply (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (x : F.obj H) : F.indMap H x = F.map (indBiset H) x := by rfl

/-- Inflation map $F(\mathrm{Inf}_{G/N}^G) : F(G/N) \to_R F(G)$ for $N \trianglelefteq G$. -/
noncomputable def infMap (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : F.obj (G ⧸ N) →ₗ[R] F.obj G := F.map (infBiset N)

/-- Definitional unfolding for `BisetFunctor.infMap`. -/
lemma infMap_def (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : F.infMap N = F.map (infBiset N) := by rfl

/-- Pointwise evaluation of `BisetFunctor.infMap`. -/
@[simp, grind =] lemma infMap_apply (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (x : F.obj (G ⧸ N)) :
    F.infMap N x = F.map (infBiset N) x := by rfl

/-- Deflation map $F(\mathrm{Def}_{G/N}^G) : F(G) \to_R F(G/N)$ for $N \trianglelefteq G$. -/
noncomputable def defMap (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : F.obj G →ₗ[R] F.obj (G ⧸ N) := F.map (defBiset N)

/-- Definitional unfolding for `BisetFunctor.defMap`. -/
lemma defMap_def (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : F.defMap N = F.map (defBiset N) := by rfl

/-- Pointwise evaluation of `BisetFunctor.defMap`. -/
@[simp, grind =] lemma defMap_apply (F : BisetFunctor.{v, u, w} R) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (x : F.obj G) :
    F.defMap N x = F.map (defBiset N) x := by rfl

/-- Transport map $F(\mathrm{Iso}(e)) : F(G) \to_R F(H)$ induced by $e : G \simeq^* H$. -/
noncomputable def isoMap (F : BisetFunctor.{v, u, w} R) {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (e : G ≃* H) : F.obj G →ₗ[R] F.obj H := F.map (isoBiset e)

/-- Definitional unfolding for `BisetFunctor.isoMap`. -/
lemma isoMap_def (F : BisetFunctor.{v, u, w} R) {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (e : G ≃* H) : F.isoMap e = F.map (isoBiset e) := by rfl

/-- Pointwise evaluation of `BisetFunctor.isoMap`. -/
@[simp, grind =] lemma isoMap_apply (F : BisetFunctor.{v, u, w} R) {G H : Type u} [Group G]
    [Finite G] [Group H] [Finite H] (e : G ≃* H) (x : F.obj G) :
    F.isoMap e x = F.map (isoBiset e) x := by rfl

/-- `F.isoMap` along the identity isomorphism is the identity map. -/
@[simp] theorem isoMap_refl (F : BisetFunctor.{v, u, w} R) (G : Type u) [Group G] [Finite G] :
    F.isoMap (MulEquiv.refl G) = LinearMap.id := by
  rw [isoMap_def, isoBiset_def]
  change F.map (leftHomBiset (MonoidHom.id G)) = LinearMap.id
  rw [leftHomBiset_id, F.map_id]

/-- Composing `F.isoMap e.symm` with `F.isoMap e` yields the identity linear map on `F.obj G`. -/
@[simp] theorem isoMap_symm_comp (F : BisetFunctor.{v, u, w} R) {G H : Type u}
    [Group G] [Finite G] [Group H] [Finite H] (e : G ≃* H) :
    (F.isoMap e.symm).comp (F.isoMap e) = LinearMap.id := by
  rw [isoMap_def, isoMap_def, ← F.map_comp, isoBiset_def, isoBiset_def, comp_leftHomBiset]
  have h : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by ext; simp
  rw [h, leftHomBiset_id, F.map_id]

/-- Composing `F.isoMap e` with `F.isoMap e.symm` yields the identity linear map on `F.obj H`. -/
@[simp] theorem isoMap_comp_symm (F : BisetFunctor.{v, u, w} R) {G H : Type u}
    [Group G] [Finite G] [Group H] [Finite H] (e : G ≃* H) :
    (F.isoMap e).comp (F.isoMap e.symm) = LinearMap.id := by
  simpa using F.isoMap_symm_comp e.symm

/-- Natural transformation between two biset functors $F_1 \to F_2$. -/
@[ext] structure Hom (F₁ F₂ : BisetFunctor.{v, u, w} R) where
  /-- Component $R$-linear map $F_1(G) \to_R F_2(G)$ at each finite group $G$. -/
  app : ∀ (G : Type u) [Group G] [Finite G], F₁.obj G →ₗ[R] F₂.obj G
  /-- Naturality with respect to every biset class $u \in B(H, G)$. -/
  naturality {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (u : BisetGroup H G) :
    (app H).comp (F₁.map u) = (F₂.map u).comp (app G)

namespace Hom

variable {F₁ F₂ F₃ : BisetFunctor.{v, u, w} R}

/-- Identity morphism on a biset functor `F`. -/
@[expose] def id (F : BisetFunctor.{v, u, w} R) : Hom F F where
  app _ := LinearMap.id
  naturality _ := rfl

/-- Component of `Hom.id F` at $G$ is `LinearMap.id`. -/
@[simp, grind =] theorem id_app (F : BisetFunctor.{v, u, w} R) (G : Type u) [Group G] [Finite G] :
    (id F).app G = LinearMap.id := by rfl

/-- Composition of morphisms of biset functors. -/
@[expose] def comp (η : Hom F₁ F₂) (θ : Hom F₂ F₃) : Hom F₁ F₃ where
  app G := (θ.app G).comp (η.app G)
  naturality u := by
    rw [LinearMap.comp_assoc, η.naturality u, ← LinearMap.comp_assoc, θ.naturality u,
      LinearMap.comp_assoc]

/-- Component of the composite morphism `η.comp θ` at $G$. -/
@[simp, grind =] theorem comp_app (η : Hom F₁ F₂) (θ : Hom F₂ F₃) (G : Type u)
    [Group G] [Finite G] : (η.comp θ).app G = (θ.app G).comp (η.app G) := by rfl

end Hom

/-- Category structure on `BisetFunctor R`. -/
instance instCategory : Category (BisetFunctor.{v, u, w} R) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- Component of the categorical identity `𝟙 F` at $G$. -/
@[simp, grind =] theorem category_id_app (F : BisetFunctor.{v, u, w} R) (G : Type u)
    [Group G] [Finite G] : Hom.app (𝟙 F) G = LinearMap.id := by rfl

/-- Component of the categorical composite `η ≫ θ` at $G$. -/
@[simp, grind =] theorem category_comp_app {F₁ F₂ F₃ : BisetFunctor.{v, u, w} R}
    (η : F₁ ⟶ F₂) (θ : F₂ ⟶ F₃) (G : Type u) [Group G] [Finite G] :
    Hom.app (η ≫ θ) G = (Hom.app θ G).comp (Hom.app η G) := by rfl

end BisetFunctor

end BisetFunctors

section BoucGreenBisetFunctors

/-- Bouc's monoidal definition of a Green biset functor over a commutative ring $R$: a biset
functor $A$ equipped with an associative, unital, functorial bilinear external product
$\times : A(G) \otimes_R A(H) \to A(G \times H)$ and unit $1 \in A(\mathrm{PUnit})$. -/
structure GreenBisetFunctor (R : Type v) [CommRing R] extends BisetFunctor.{v, u, w} R where
  /-- Bilinear external product $A(G) \to_R A(H) \to_R A(G \times H)$. -/
  mul {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] :
    obj G →ₗ[R] obj H →ₗ[R] obj (G × H)
  /-- Unit element in $A(\mathrm{PUnit})$. -/
  one : obj PUnit.{u + 1}
  /-- Associativity of external product up to `MulEquiv.prodAssoc`. -/
  mul_assoc {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (a : obj G) (b : obj H) (c : obj K) :
    mul (mul a b) c =
      map (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm) (mul a (mul b c))
  /-- Left unit law via `MulEquiv.uniqueProd`. -/
  one_mul {G : Type u} [Group G] [Finite G] (a : obj G) :
    map (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1}))) (mul one a) = a
  /-- Right unit law via `MulEquiv.prodUnique`. -/
  mul_one {G : Type u} [Group G] [Finite G] (a : obj G) :
    map (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1}))) (mul a one) = a
  /-- Functoriality of external product with respect to `BisetGroup.cross`. -/
  map_cross_mul {G' G H' H : Type u} [Group G'] [Finite G'] [Group G] [Finite G]
    [Group H'] [Finite H'] [Group H] [Finite H]
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H) (a : obj G) (b : obj H) :
    map (BisetGroup.cross φ ψ) (mul a b) = mul (map φ a) (map ψ b)

namespace GreenBisetFunctor

variable {R : Type v} [CommRing R]

/-- Morphism of Bouc Green biset functors, preserving the biset functor structure, external
product, and unit. -/
@[ext] structure Hom (A B : GreenBisetFunctor.{v, u, w} R) extends
    BisetFunctor.Hom A.toBisetFunctor B.toBisetFunctor where
  /-- Compatibility with the bilinear external product. -/
  map_mul {G H : Type u} [Group G] [Finite G] [Group H] [Finite H] (a : A.obj G) (b : A.obj H) :
    app (G × H) (A.mul a b) = B.mul (app G a) (app H b)
  /-- Compatibility with the unit element in `obj PUnit`. -/
  map_one : app PUnit.{u + 1} A.one = B.one

namespace Hom

variable {A B C : GreenBisetFunctor.{v, u, w} R}

/-- Identity morphism on a Green biset functor `A`. -/
@[expose] def id (A : GreenBisetFunctor.{v, u, w} R) : Hom A A where
  toHom := BisetFunctor.Hom.id A.toBisetFunctor
  map_mul _ _ := rfl
  map_one := rfl

/-- Component of `Hom.id A` at $G$ is `LinearMap.id`. -/
@[simp, grind =] theorem id_app (A : GreenBisetFunctor.{v, u, w} R) (G : Type u)
    [Group G] [Finite G] : (id A).app G = LinearMap.id := by rfl

/-- Composition of morphisms of Green biset functors. -/
@[expose] def comp (η : Hom A B) (θ : Hom B C) : Hom A C where
  toHom := η.toHom.comp θ.toHom
  map_mul a b := by
    change θ.app _ (η.app _ (A.mul a b)) = _
    rw [η.map_mul, θ.map_mul]; rfl
  map_one := by
    change θ.app _ (η.app _ A.one) = C.one
    rw [η.map_one, θ.map_one]

/-- Component of the composite morphism `η.comp θ` at $G$. -/
@[simp, grind =] theorem comp_app (η : Hom A B) (θ : Hom B C) (G : Type u)
    [Group G] [Finite G] : (η.comp θ).app G = (θ.app G).comp (η.app G) := by rfl

end Hom

/-- Category structure on `GreenBisetFunctor R`. -/
instance instCategory : Category (GreenBisetFunctor.{v, u, w} R) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- Component of the categorical identity `𝟙 A` at $G$. -/
@[simp, grind =] theorem category_id_app (A : GreenBisetFunctor.{v, u, w} R) (G : Type u)
    [Group G] [Finite G] : (𝟙 A : Hom A A).app G = LinearMap.id := by rfl

/-- Component of the categorical composite `η ≫ θ` at $G$. -/
@[simp, grind =] theorem category_comp_app {A B C : GreenBisetFunctor.{v, u, w} R}
    (η : A ⟶ B) (θ : B ⟶ C) (G : Type u) [Group G] [Finite G] :
    (η ≫ θ).app G = (θ.app G).comp (η.app G) := by rfl

end GreenBisetFunctor

end BoucGreenBisetFunctors

section RepleteGroupClasses

/-- A nonempty class $\mathcal{D}$ of finite groups closed under group isomorphisms (replete),
subgroups, normal quotients, and finite Cartesian products, defining a full replete subcategory
$R\mathcal{D}$ of the biset category $R\mathcal{C}$ in the sense of Bouc. -/
structure RepleteGroupClass where
  /-- Membership predicate on finite groups in `Type u`. -/
  mem : ∀ (G : Type u) [Group G] [Finite G], Prop
  /-- The class contains at least one finite group. -/
  nonempty : ∃ (G : Type u) (_ : Group G) (_ : Finite G), mem G
  /-- Closure under group isomorphisms (repleteness). -/
  iso_mem : ∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H],
    G ≃* H → mem G → mem H
  /-- Closure under subgroups. -/
  subgroup_mem : ∀ {G : Type u} [Group G] [Finite G], mem G → ∀ (H : Subgroup G), mem H
  /-- Closure under quotients by normal subgroups. -/
  quotient_mem : ∀ {G : Type u} [Group G] [Finite G],
    mem G → ∀ (N : Subgroup G) [N.Normal], mem (G ⧸ N)
  /-- Closure under binary Cartesian products. -/
  prod_mem : ∀ {G H : Type u} [Group G] [Finite G] [Group H] [Finite H],
    mem G → mem H → mem (G × H)

namespace RepleteGroupClass

/-- The class of all finite groups in `Type u`. -/
instance instTop : Top RepleteGroupClass.{u} where
  top :=
    { mem := fun _ _ _ ↦ True
      nonempty := ⟨PUnit.{u + 1}, inferInstance, inferInstance, trivial⟩
      iso_mem := fun _ _ ↦ trivial
      subgroup_mem := fun _ _ ↦ trivial
      quotient_mem := fun _ _ ↦ trivial
      prod_mem := fun _ _ ↦ trivial }

/-- Every finite group belongs to the top class `⊤ : RepleteGroupClass.{u}`. -/
@[simp] theorem top_mem (G : Type u) [Group G] [Finite G] :
    (⊤ : RepleteGroupClass.{u}).mem G := trivial

/-- Any nonempty replete class closed under subgroups and isomorphisms contains the trivial
group `PUnit.{u + 1}`. -/
theorem punit_mem (D : RepleteGroupClass.{u}) : D.mem PUnit.{u + 1} := by
  obtain ⟨G, _, _, hG⟩ := D.nonempty
  let e : ↥(⊥ : Subgroup G) ≃* PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ 1
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Subgroup.mem_bot.mp hx).symm
      right_inv := fun ⟨⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact D.iso_mem e (D.subgroup_mem hG ⊥)

/-- Membership in a replete class is invariant under group isomorphisms. -/
theorem mem_iff_iso (D : RepleteGroupClass.{u}) {G H : Type u}
    [Group G] [Finite G] [Group H] [Finite H] (e : G ≃* H) :
    D.mem G ↔ D.mem H :=
  ⟨D.iso_mem e, D.iso_mem e.symm⟩

/-- The replete class of all finite abelian groups in `Type u`. -/
def abelian : RepleteGroupClass.{u} where
  mem G _ _ := ∀ x y : G, x * y = y * x
  nonempty := ⟨PUnit.{u + 1}, inferInstance, inferInstance, fun ⟨⟩ ⟨⟩ ↦ rfl⟩
  iso_mem e h x y := by
    apply e.symm.injective
    simp [h (e.symm x) (e.symm y)]
  subgroup_mem h H x y := Subtype.ext (h x.val y.val)
  quotient_mem h N _ x y := Quotient.inductionOn₂ x y fun a b ↦ by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h a b]
  prod_mem hG hH x y := Prod.ext (hG x.1 y.1) (hH x.2 y.2)

/-- Non-degeneracy witness: the symmetric group $S_3$ does not belong to `abelian`. -/
theorem not_abelian_mem_perm_fin3 :
    ¬ RepleteGroupClass.abelian.{0}.mem (Equiv.Perm (Fin 3)) := by
  intro h
  have hne := h (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  have hev := congrFun (congrArg DFunLike.coe hne) 0
  simp [Equiv.swap_apply_def] at hev

end RepleteGroupClass

end RepleteGroupClasses

section BisetCategorySubcategory

/-- Object of the $R$-linear biset subcategory $R\mathcal{D}$: a finite group $G$ belonging to
the replete group class $\mathcal{D}$. -/
@[ext] structure BisetCatObj (R : Type v) (D : RepleteGroupClass.{u}) where
  /-- Underlying finite group in `Type u`. -/
  group : Type u
  /-- Group instance on `group`. -/
  [instGroup : Group group]
  /-- Finiteness instance on `group`. -/
  [instFinite : Finite group]
  /-- Witness that `group` belongs to $\mathcal{D}$. -/
  mem : D.mem group

attribute [instance] BisetCatObj.instGroup BisetCatObj.instFinite

namespace BisetCatObj

private noncomputable def compPure {R : Type v} [CommRing R] {G H K : Type u}
    [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (r : R) (u : BisetGroup H G) : (R ⊗[ℤ] BisetGroup K H) →ₗ[ℤ] (R ⊗[ℤ] BisetGroup K G) :=
  TensorProduct.lift
    { toFun := fun s ↦
        { toFun := fun v ↦ (s * r) ⊗ₜ[ℤ] BisetGroup.comp v u
          map_add' := fun v₁ v₂ ↦ by
            rw [map_add, AddMonoidHom.add_apply, TensorProduct.tmul_add]
          map_smul' := fun z v ↦ by
            simp only [RingHom.id_apply, map_zsmul, AddMonoidHom.smul_apply,
              ← TensorProduct.tmul_smul] }
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun v ↦ by simp [add_mul, TensorProduct.add_tmul]
      map_smul' := fun z s ↦ LinearMap.ext fun v ↦ by
        change (z • s * r) ⊗ₜ[ℤ] BisetGroup.comp v u =
          z • ((s * r) ⊗ₜ[ℤ] BisetGroup.comp v u)
        rw [smul_mul_assoc, TensorProduct.smul_tmul'] }

private lemma compPure_tmul {R : Type v} [CommRing R] {G H K : Type u}
    [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (r s : R) (u : BisetGroup H G) (v : BisetGroup K H) :
    compPure r u (s ⊗ₜ[ℤ] v) = (s * r) ⊗ₜ[ℤ] BisetGroup.comp v u := by
  unfold compPure
  exact TensorProduct.lift.tmul s v

/-- $R$-bilinear composition map on morphisms of the $R$-linear biset category $R\mathcal{D}$. -/
noncomputable def compHom {R : Type v} [CommRing R] {G H K : Type u}
    [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K] :
    (R ⊗[ℤ] BisetGroup H G) →ₗ[ℤ] (R ⊗[ℤ] BisetGroup K H) →ₗ[ℤ] (R ⊗[ℤ] BisetGroup K G) :=
  TensorProduct.lift
    { toFun := fun r ↦
        { toFun := fun u ↦ compPure r u
          map_add' := fun u₁ u₂ ↦ TensorProduct.ext' fun s v ↦ by
            change compPure r (u₁ + u₂) (s ⊗ₜ[ℤ] v) =
              compPure r u₁ (s ⊗ₜ[ℤ] v) + compPure r u₂ (s ⊗ₜ[ℤ] v)
            rw [compPure_tmul, compPure_tmul, compPure_tmul, map_add, TensorProduct.tmul_add]
          map_smul' := fun z u ↦ TensorProduct.ext' fun s v ↦ by
            change compPure r (z • u) (s ⊗ₜ[ℤ] v) = z • compPure r u (s ⊗ₜ[ℤ] v)
            rw [compPure_tmul, compPure_tmul, map_zsmul, ← TensorProduct.tmul_smul] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun u ↦ TensorProduct.ext' fun s v ↦ by
        change compPure (r₁ + r₂) u (s ⊗ₜ[ℤ] v) =
          compPure r₁ u (s ⊗ₜ[ℤ] v) + compPure r₂ u (s ⊗ₜ[ℤ] v)
        rw [compPure_tmul, compPure_tmul, compPure_tmul, mul_add, TensorProduct.add_tmul]
      map_smul' := fun z r ↦ LinearMap.ext fun u ↦ TensorProduct.ext' fun s v ↦ by
        change compPure (z • r) u (s ⊗ₜ[ℤ] v) = z • compPure r u (s ⊗ₜ[ℤ] v)
        rw [compPure_tmul, compPure_tmul, mul_smul_comm]
        exact TensorProduct.smul_tmul' z (s * r) (BisetGroup.comp v u) }

/-- Evaluation of `compHom` on pure tensors. -/
@[simp] theorem compHom_tmul {R : Type v} [CommRing R] {G H K : Type u}
    [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (r s : R) (u : BisetGroup H G) (v : BisetGroup K H) :
    compHom (r ⊗ₜ[ℤ] u) (s ⊗ₜ[ℤ] v) = (s * r) ⊗ₜ[ℤ] BisetGroup.comp v u := by
  have h1 : compHom (K := K) (r ⊗ₜ[ℤ] u) = compPure (K := K) r u := by
    unfold compHom
    exact TensorProduct.lift.tmul r u
  rw [h1, compPure_tmul]

/-- Category structure on `BisetCatObj R D`, representing Bouc's $R$-linear full replete
subcategory $R\mathcal{D}$ with morphisms $\mathrm{Hom}_{R\mathcal{D}}(G, H) =
R \otimes_{\mathbb{Z}} B(H, G)$. -/
noncomputable instance instCategory {R : Type v} [CommRing R]
    {D : RepleteGroupClass.{u}} : Category (BisetCatObj.{v, u} R D) where
  Hom G H := R ⊗[ℤ] BisetGroup H.group G.group
  id G := (1 : R) ⊗ₜ[ℤ] (BisetGroup.id : BisetGroup G.group G.group)
  comp f g := compHom f g
  id_comp f := by
    induction f using TensorProduct.inductionOn with
    | tmul r u => change compHom _ _ = _; rw [compHom_tmul, mul_one, BisetGroup.comp_id]
    | add _ _ h₁ h₂ => change compHom _ _ = _ at h₁ h₂ ⊢; rw [map_add, h₁, h₂]
  comp_id f := by
    induction f using TensorProduct.inductionOn with
    | tmul r u => change compHom _ _ = _; rw [compHom_tmul, one_mul, BisetGroup.id_comp]
    | add _ _ h₁ h₂ =>
      change compHom _ _ = _ at h₁ h₂ ⊢; rw [map_add, LinearMap.add_apply, h₁, h₂]
  assoc f g h := by
    induction f using TensorProduct.inductionOn with
    | tmul r u =>
      induction g using TensorProduct.inductionOn with
      | tmul s v =>
        induction h using TensorProduct.inductionOn with
        | tmul t w =>
          change compHom (compHom _ _) _ = compHom _ (compHom _ _)
          rw [compHom_tmul, compHom_tmul, compHom_tmul, compHom_tmul, mul_assoc,
            BisetGroup.comp_assoc]
        | add _ _ h₁ h₂ =>
          change compHom (compHom _ _) _ = compHom _ (compHom _ _) at h₁ h₂ ⊢
          rw [map_add, map_add, map_add, h₁, h₂]
      | add _ _ h₁ h₂ =>
        change compHom (compHom _ _) _ = compHom _ (compHom _ _) at h₁ h₂ ⊢
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, h₁, h₂]
    | add _ _ h₁ h₂ =>
      change compHom (compHom _ _) _ = compHom _ (compHom _ _) at h₁ h₂ ⊢
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add,
        LinearMap.add_apply, h₁, h₂]

/-- Identity morphism in `BisetCatObj R D` is `1 ⊗ₜ BisetGroup.id`. -/
lemma id_def {R : Type v} [CommRing R] {D : RepleteGroupClass.{u}} (G : BisetCatObj.{v, u} R D) :
    (𝟙 G : G ⟶ G) = (1 : R) ⊗ₜ[ℤ] (BisetGroup.id : BisetGroup G.group G.group) := rfl

/-- Composition of pure tensors in `BisetCatObj R D`. -/
@[simp] theorem comp_tmul {R : Type v} [CommRing R] {D : RepleteGroupClass.{u}}
    {G H K : BisetCatObj.{v, u} R D} (r s : R) (u : BisetGroup H.group G.group)
    (v : BisetGroup K.group H.group) :
    (((r ⊗ₜ[ℤ] u : G ⟶ H) ≫ (s ⊗ₜ[ℤ] v : H ⟶ K)) : G ⟶ K) =
      (s * r) ⊗ₜ[ℤ] BisetGroup.comp v u :=
  compHom_tmul r s u v

end BisetCatObj

end BisetCategorySubcategory

section RepleteBisetFunctors

/-- A $\mathcal{D}$-biset functor in $\mathcal{F}_{\mathcal{D}, R}$, assigning to each finite
group $G \in \mathcal{D}$ an $R$-module $F(G)$ and to each biset class $u \in B(H, G)$
($G, H \in \mathcal{D}$) an $R$-linear map $F(u) : F(G) \to_R F(H)$ functorially. -/
structure DBisetFunctor (D : RepleteGroupClass.{u}) (R : Type v) [CommRing R] where
  /-- $R$-module assigned to each finite group $G \in \mathcal{D}$. -/
  obj : ∀ (G : Type u) [Group G] [Finite G], D.mem G → Type w
  /-- Additive commutative group structure on $F(G)$. -/
  [addCommGroup : ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G), AddCommGroup (obj G hG)]
  /-- $R$-module structure on $F(G)$. -/
  [module : ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G), Module R (obj G hG)]
  /-- Functorial action of bisets $B(H, G) \to^+ (F(G) \to_R F(H))$ for $G, H \in \mathcal{D}$. -/
  map {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) : BisetGroup H G →+ (obj G hG →ₗ[R] obj H hH)
  /-- Identity biset acts as the identity map. -/
  map_id (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    map hG hG (BisetGroup.id : BisetGroup G G) = LinearMap.id
  /-- Composition of bisets maps to composition of $R$-linear maps. -/
  map_comp {K H G : Type u} [Group K] [Finite K] [Group H] [Finite H] [Group G] [Finite G]
    (hK : D.mem K) (hH : D.mem H) (hG : D.mem G)
    (v : BisetGroup K H) (u : BisetGroup H G) :
    map hG hK (BisetGroup.comp v u) = (map hH hK v).comp (map hG hH u)

attribute [instance] DBisetFunctor.addCommGroup DBisetFunctor.module

namespace DBisetFunctor

variable {D : RepleteGroupClass.{u}} {R : Type v} [CommRing R]

/-- Pointwise evaluation of `F.map hG hG BisetGroup.id` is the identity. -/
@[simp, grind =] theorem map_id_apply (F : DBisetFunctor.{v, u, w} D R)
    {G : Type u} [Group G] [Finite G] (hG : D.mem G) (x : F.obj G hG) :
    F.map hG hG (BisetGroup.id : BisetGroup G G) x = x :=
  DFunLike.congr_fun (F.map_id G hG) x

/-- Pointwise evaluation of `F.map hG hK (BisetGroup.comp v u)` agrees with
`F.map hH hK v (F.map hG hH u x)`. -/
@[simp, grind =] theorem map_comp_apply (F : DBisetFunctor.{v, u, w} D R)
    {K H G : Type u} [Group K] [Finite K] [Group H] [Finite H] [Group G] [Finite G]
    (hK : D.mem K) (hH : D.mem H) (hG : D.mem G)
    (v : BisetGroup K H) (u : BisetGroup H G) (x : F.obj G hG) :
    F.map hG hK (BisetGroup.comp v u) x = F.map hH hK v (F.map hG hH u x) :=
  DFunLike.congr_fun (F.map_comp hK hH hG v u) x

/-- Restriction map $F(\mathrm{Res}_H^G) : F(G) \to_R F(H)$ for $G \in \mathcal{D}$ and
subgroup $H \le G$. -/
noncomputable def resMap (F : DBisetFunctor.{v, u, w} D R) {G : Type u} [Group G] [Finite G]
    (hG : D.mem G) (H : Subgroup G) : F.obj G hG →ₗ[R] F.obj H (D.subgroup_mem hG H) :=
  F.map hG (D.subgroup_mem hG H) (resBiset H)

/-- Induction map $F(\mathrm{Ind}_H^G) : F(H) \to_R F(G)$ for $G \in \mathcal{D}$ and
subgroup $H \le G$. -/
noncomputable def indMap (F : DBisetFunctor.{v, u, w} D R) {G : Type u} [Group G] [Finite G]
    (hG : D.mem G) (H : Subgroup G) : F.obj H (D.subgroup_mem hG H) →ₗ[R] F.obj G hG :=
  F.map (D.subgroup_mem hG H) hG (indBiset H)

/-- Inflation map $F(\mathrm{Inf}_{G/N}^G) : F(G/N) \to_R F(G)$ for $G \in \mathcal{D}$ and
normal subgroup $N \trianglelefteq G$. -/
noncomputable def infMap (F : DBisetFunctor.{v, u, w} D R) {G : Type u} [Group G] [Finite G]
    (hG : D.mem G) (N : Subgroup G) [N.Normal] :
    F.obj (G ⧸ N) (D.quotient_mem hG N) →ₗ[R] F.obj G hG :=
  F.map (D.quotient_mem hG N) hG (infBiset N)

/-- Deflation map $F(\mathrm{Def}_{G/N}^G) : F(G) \to_R F(G/N)$ for $G \in \mathcal{D}$ and
normal subgroup $N \trianglelefteq G$. -/
noncomputable def defMap (F : DBisetFunctor.{v, u, w} D R) {G : Type u} [Group G] [Finite G]
    (hG : D.mem G) (N : Subgroup G) [N.Normal] :
    F.obj G hG →ₗ[R] F.obj (G ⧸ N) (D.quotient_mem hG N) :=
  F.map hG (D.quotient_mem hG N) (defBiset N)

/-- Transport map $F(\mathrm{Iso}(e)) : F(G) \to_R F(H)$ for $G \in \mathcal{D}$ and group
isomorphism $e : G \simeq^* H$. -/
noncomputable def isoMap (F : DBisetFunctor.{v, u, w} D R) {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (hG : D.mem G) (e : G ≃* H) :
    F.obj G hG →ₗ[R] F.obj H (D.iso_mem e hG) :=
  F.map hG (D.iso_mem e hG) (isoBiset e)

private noncomputable def evalRBisetInt (F : DBisetFunctor.{v, u, w} D R)
    {G H : BisetCatObj.{v, u} R D} :
    (R ⊗[ℤ] BisetGroup H.group G.group) →ₗ[ℤ]
      (F.obj G.group G.mem →ₗ[R] F.obj H.group H.mem) :=
  TensorProduct.lift
    { toFun := fun r ↦
        { toFun := fun u ↦ r • F.map G.mem H.mem u
          map_add' := fun u₁ u₂ ↦ by rw [map_add, smul_add]
          map_smul' := fun z u ↦ by
            simp only [RingHom.id_apply, map_zsmul]
            exact smul_comm r z (F.map G.mem H.mem u) }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun u ↦ by
        simp [add_smul]
      map_smul' := fun z r ↦ LinearMap.ext fun u ↦ by
        change (z • r) • F.map G.mem H.mem u = z • (r • F.map G.mem H.mem u)
        rw [smul_assoc] }

private lemma evalRBisetInt_tmul (F : DBisetFunctor.{v, u, w} D R)
    {G H : BisetCatObj.{v, u} R D} (r : R) (u : BisetGroup H.group G.group) :
    F.evalRBisetInt (r ⊗ₜ[ℤ] u) = r • F.map G.mem H.mem u := by
  unfold evalRBisetInt
  exact TensorProduct.lift.tmul r u

/-- $R$-linear action of morphisms in $R\mathcal{D}$ (`BisetCatObj R D`) induced by
`F : DBisetFunctor D R`. -/
noncomputable def evalRBiset (F : DBisetFunctor.{v, u, w} D R)
    {G H : BisetCatObj.{v, u} R D} :
    (R ⊗[ℤ] BisetGroup H.group G.group) →ₗ[R]
      (F.obj G.group G.mem →ₗ[R] F.obj H.group H.mem) where
  toFun := F.evalRBisetInt
  map_add' := map_add F.evalRBisetInt
  map_smul' r₁ x := by
    change F.evalRBisetInt (r₁ • x) = r₁ • F.evalRBisetInt x
    induction x using TensorProduct.inductionOn with
    | tmul r₂ u =>
      change F.evalRBisetInt ((r₁ • r₂) ⊗ₜ[ℤ] u) = r₁ • F.evalRBisetInt (r₂ ⊗ₜ[ℤ] u)
      rw [evalRBisetInt_tmul, evalRBisetInt_tmul]
      exact mul_smul r₁ r₂ (F.map G.mem H.mem u)
    | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

@[simp] theorem evalRBiset_tmul (F : DBisetFunctor.{v, u, w} D R)
    {G H : BisetCatObj.{v, u} R D} (r : R) (u : BisetGroup H.group G.group) :
    F.evalRBiset (r ⊗ₜ[ℤ] u) = r • F.map G.mem H.mem u :=
  F.evalRBisetInt_tmul r u

@[simp] theorem evalRBiset_id (F : DBisetFunctor.{v, u, w} D R) (G : BisetCatObj.{v, u} R D) :
    F.evalRBiset (𝟙 G : G ⟶ G) = LinearMap.id := by
  rw [BisetCatObj.id_def, evalRBiset_tmul, F.map_id, one_smul]

theorem evalRBiset_comp (F : DBisetFunctor.{v, u, w} D R)
    {G H K : BisetCatObj.{v, u} R D} (f : G ⟶ H) (g : H ⟶ K) :
    F.evalRBiset (f ≫ g) = (F.evalRBiset g).comp (F.evalRBiset f) := by
  let f' : R ⊗[ℤ] BisetGroup H.group G.group := f
  let g' : R ⊗[ℤ] BisetGroup K.group H.group := g
  change F.evalRBiset (BisetCatObj.compHom f' g') = (F.evalRBiset g').comp (F.evalRBiset f')
  clear_value f' g'
  induction f' using TensorProduct.inductionOn with
  | tmul r u =>
    induction g' using TensorProduct.inductionOn with
    | tmul s v =>
      rw [BisetCatObj.compHom_tmul, evalRBiset_tmul, evalRBiset_tmul, evalRBiset_tmul,
        F.map_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_comp, h₁, h₂]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.comp_add, h₁, h₂]

/-- Natural transformation between two $\mathcal{D}$-biset functors $F_1 \to F_2$. -/
@[ext] structure Hom (F₁ F₂ : DBisetFunctor.{v, u, w} D R) where
  /-- Component $R$-linear map $F_1(G) \to_R F_2(G)$ at each $G \in \mathcal{D}$. -/
  app : ∀ (G : Type u) [Group G] [Finite G] (hG : D.mem G), F₁.obj G hG →ₗ[R] F₂.obj G hG
  /-- Naturality with respect to every biset class $u \in B(H, G)$ ($G, H \in \mathcal{D}$). -/
  naturality {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) (u : BisetGroup H G) :
    (app H hH).comp (F₁.map hG hH u) = (F₂.map hG hH u).comp (app G hG)

namespace Hom

variable {F₁ F₂ F₃ : DBisetFunctor.{v, u, w} D R}

/-- Identity morphism on a $\mathcal{D}$-biset functor `F`. -/
@[expose] def id (F : DBisetFunctor.{v, u, w} D R) : Hom F F where
  app _ _ _ _ := LinearMap.id
  naturality _ _ _ := rfl

/-- Component of `Hom.id F` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem id_app (F : DBisetFunctor.{v, u, w} D R) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) : (id F).app G hG = LinearMap.id := rfl

/-- Composition of morphisms of $\mathcal{D}$-biset functors. -/
@[expose] def comp (η : Hom F₁ F₂) (θ : Hom F₂ F₃) : Hom F₁ F₃ where
  app G _ _ hG := (θ.app G hG).comp (η.app G hG)
  naturality hG hH u := by
    rw [LinearMap.comp_assoc, η.naturality hG hH u, ← LinearMap.comp_assoc, θ.naturality hG hH u,
      LinearMap.comp_assoc]

/-- Component of the composite morphism `η.comp θ` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem comp_app (η : Hom F₁ F₂) (θ : Hom F₂ F₃) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) :
    (η.comp θ).app G hG = (θ.app G hG).comp (η.app G hG) := rfl

end Hom

/-- Category structure on `DBisetFunctor D R` ($\mathcal{F}_{\mathcal{D}, R}$). -/
instance instCategory : Category (DBisetFunctor.{v, u, w} D R) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- Component of the categorical identity `𝟙 F` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem category_id_app (F : DBisetFunctor.{v, u, w} D R) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) : Hom.app (𝟙 F) G hG = LinearMap.id := rfl

/-- Component of the categorical composite `η ≫ θ` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem category_comp_app {F₁ F₂ F₃ : DBisetFunctor.{v, u, w} D R}
    (η : F₁ ⟶ F₂) (θ : F₂ ⟶ F₃) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    Hom.app (η ≫ θ) G hG = (Hom.app θ G hG).comp (Hom.app η G hG) := rfl

/-- Interpret a `DBisetFunctor ⊤ R` over the full class `⊤` as a `BisetFunctor R`. -/
@[expose] def ofTop (F : DBisetFunctor.{v, u, w} ⊤ R) : BisetFunctor.{v, u, w} R where
  obj G := F.obj G (RepleteGroupClass.top_mem G)
  addCommGroup G := F.addCommGroup G (RepleteGroupClass.top_mem G)
  module G := F.module G (RepleteGroupClass.top_mem G)
  map {G H} := F.map (RepleteGroupClass.top_mem G) (RepleteGroupClass.top_mem H)
  map_id G := F.map_id G (RepleteGroupClass.top_mem G)
  map_comp v u := F.map_comp (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _)
    (RepleteGroupClass.top_mem _) v u

end DBisetFunctor

/-- Restrict a biset functor `F : BisetFunctor R` to any replete group class `D`. -/
@[expose] def BisetFunctor.restrict {R : Type v} [CommRing R] (F : BisetFunctor.{v, u, w} R)
    (D : RepleteGroupClass.{u}) : DBisetFunctor.{v, u, w} D R where
  obj G _ _ _ := F.obj G
  addCommGroup G _ _ _ := F.addCommGroup G
  module G _ _ _ := F.module G
  map _ _ := F.map
  map_id G _ _ _ := F.map_id G
  map_comp _ _ _ v u := F.map_comp v u

/-- Restrict a biset functor morphism `η : BisetFunctor.Hom F₁ F₂` to any replete class `D`. -/
@[expose] def BisetFunctor.Hom.restrict {R : Type v} [CommRing R] {F₁ F₂ : BisetFunctor.{v, u, w} R}
    (η : BisetFunctor.Hom F₁ F₂) (D : RepleteGroupClass.{u}) :
    DBisetFunctor.Hom (F₁.restrict D) (F₂.restrict D) where
  app G _ _ _ := η.app G
  naturality _ _ u := η.naturality u

end RepleteBisetFunctors

section RepleteGreenBisetFunctors

/-- Bouc's monoidal definition of a Green $\mathcal{D}$-biset functor over a commutative ring $R$
for any replete group class $\mathcal{D}$ (Definition 6.1 / Bouc Definition 8.5.1). -/
structure DGreenBisetFunctor (D : RepleteGroupClass.{u}) (R : Type v) [CommRing R] extends
    DBisetFunctor.{v, u, w} D R where
  /-- Bilinear external product $A(G) \to_R A(H) \to_R A(G \times H)$ for $G, H \in \mathcal{D}$.
-/
  mul {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) :
    obj G hG →ₗ[R] obj H hH →ₗ[R] obj (G × H) (D.prod_mem hG hH)
  /-- Unit element $\epsilon_A \in A(\mathrm{PUnit})$. -/
  one : obj PUnit.{u + 1} D.punit_mem
  /-- Associativity of external product up to `MulEquiv.prodAssoc`. -/
  mul_assoc {G H K : Type u} [Group G] [Finite G] [Group H] [Finite H] [Group K] [Finite K]
    (hG : D.mem G) (hH : D.mem H) (hK : D.mem K)
    (a : obj G hG) (b : obj H hH) (c : obj K hK) :
    mul (D.prod_mem hG hH) hK (mul hG hH a b) c =
      map (D.prod_mem hG (D.prod_mem hH hK)) (D.prod_mem (D.prod_mem hG hH) hK)
        (isoBiset (MulEquiv.prodAssoc (M := G) (N := H) (P := K)).symm)
        (mul hG (D.prod_mem hH hK) a (mul hH hK b c))
  /-- Left unit law via `MulEquiv.uniqueProd`. -/
  one_mul {G : Type u} [Group G] [Finite G] (hG : D.mem G) (a : obj G hG) :
    map (D.prod_mem D.punit_mem hG) hG
      (isoBiset (MulEquiv.uniqueProd (M := G) (N := PUnit.{u + 1})))
      (mul D.punit_mem hG one a) = a
  /-- Right unit law via `MulEquiv.prodUnique`. -/
  mul_one {G : Type u} [Group G] [Finite G] (hG : D.mem G) (a : obj G hG) :
    map (D.prod_mem hG D.punit_mem) hG
      (isoBiset (MulEquiv.prodUnique (M := G) (N := PUnit.{u + 1})))
      (mul hG D.punit_mem a one) = a
  /-- Functoriality of external product with respect to `BisetGroup.cross`. -/
  map_cross_mul {G' G H' H : Type u} [Group G'] [Finite G'] [Group G] [Finite G]
    [Group H'] [Finite H'] [Group H] [Finite H]
    (hG' : D.mem G') (hG : D.mem G) (hH' : D.mem H') (hH : D.mem H)
    (φ : BisetGroup G' G) (ψ : BisetGroup H' H) (a : obj G hG) (b : obj H hH) :
    map (D.prod_mem hG hH) (D.prod_mem hG' hH') (BisetGroup.cross φ ψ) (mul hG hH a b) =
      mul hG' hH' (map hG hG' φ a) (map hH hH' ψ b)

namespace DGreenBisetFunctor

variable {D : RepleteGroupClass.{u}} {R : Type v} [CommRing R]

/-- Morphism of Green $\mathcal{D}$-biset functors (Definition 6.3): a natural transformation of
$\mathcal{D}$-biset functors preserving the external product and unit $\epsilon_A \in A(1)$. -/
@[ext] structure Hom (A B : DGreenBisetFunctor.{v, u, w} D R) extends
    DBisetFunctor.Hom A.toDBisetFunctor B.toDBisetFunctor where
  /-- Compatibility with the bilinear external product for all $G, H \in \mathcal{D}$. -/
  map_mul {G H : Type u} [Group G] [Finite G] [Group H] [Finite H]
    (hG : D.mem G) (hH : D.mem H) (a : A.obj G hG) (b : A.obj H hH) :
    app (G × H) (D.prod_mem hG hH) (A.mul hG hH a b) = B.mul hG hH (app G hG a) (app H hH b)
  /-- Compatibility with the unit element in `obj PUnit`. -/
  map_one : app PUnit.{u + 1} D.punit_mem A.one = B.one

namespace Hom

variable {A B C : DGreenBisetFunctor.{v, u, w} D R}

/-- Identity morphism on a Green $\mathcal{D}$-biset functor `A`. -/
@[expose] def id (A : DGreenBisetFunctor.{v, u, w} D R) : Hom A A where
  toHom := DBisetFunctor.Hom.id A.toDBisetFunctor
  map_mul _ _ _ _ := rfl
  map_one := rfl

/-- Component of `Hom.id A` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem id_app (A : DGreenBisetFunctor.{v, u, w} D R) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) : (id A).app G hG = LinearMap.id := rfl

/-- Composition of morphisms of Green $\mathcal{D}$-biset functors. -/
@[expose] def comp (η : Hom A B) (θ : Hom B C) : Hom A C where
  toHom := η.toHom.comp θ.toHom
  map_mul hG hH a b := by
    change θ.app _ _ (η.app _ _ (A.mul hG hH a b)) = _
    rw [η.map_mul hG hH, θ.map_mul hG hH]; rfl
  map_one := by
    change θ.app _ _ (η.app _ _ A.one) = C.one
    rw [η.map_one, θ.map_one]

/-- Component of the composite morphism `η.comp θ` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem comp_app (η : Hom A B) (θ : Hom B C) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) :
    (η.comp θ).app G hG = (θ.app G hG).comp (η.app G hG) := rfl

end Hom

/-- Category structure on `DGreenBisetFunctor D R`. -/
instance instCategory : Category (DGreenBisetFunctor.{v, u, w} D R) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := by ext; simp
  comp_id _ := by ext; simp
  assoc _ _ _ := by ext; simp

/-- Component of the categorical identity `𝟙 A` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem category_id_app (A : DGreenBisetFunctor.{v, u, w} D R) (G : Type u)
    [Group G] [Finite G] (hG : D.mem G) : (𝟙 A : Hom A A).app G hG = LinearMap.id := rfl

/-- Component of the categorical composite `η ≫ θ` at $G \in \mathcal{D}$. -/
@[simp, grind =] theorem category_comp_app {A B C : DGreenBisetFunctor.{v, u, w} D R}
    (η : A ⟶ B) (θ : B ⟶ C) (G : Type u) [Group G] [Finite G] (hG : D.mem G) :
    (η ≫ θ).app G hG = (θ.app G hG).comp (η.app G hG) := rfl

/-- Interpret a `DGreenBisetFunctor ⊤ R` over the full class `⊤` as a `GreenBisetFunctor R`. -/
@[expose] def ofTop (A : DGreenBisetFunctor.{v, u, w} ⊤ R) : GreenBisetFunctor.{v, u, w} R where
  toBisetFunctor := A.toDBisetFunctor.ofTop
  mul := A.mul (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _)
  one := A.one
  mul_assoc a b c := A.mul_assoc (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _)
    (RepleteGroupClass.top_mem _) a b c
  one_mul a := A.one_mul (RepleteGroupClass.top_mem _) a
  mul_one a := A.mul_one (RepleteGroupClass.top_mem _) a
  map_cross_mul φ ψ a b := A.map_cross_mul (RepleteGroupClass.top_mem _)
    (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _) (RepleteGroupClass.top_mem _)
    φ ψ a b

end DGreenBisetFunctor

/-- Restrict a Green biset functor `A : GreenBisetFunctor R` to any replete group class `D`. -/
@[expose] def GreenBisetFunctor.restrict {R : Type v} [CommRing R]
    (A : GreenBisetFunctor.{v, u, w} R) (D : RepleteGroupClass.{u}) :
    DGreenBisetFunctor.{v, u, w} D R where
  toDBisetFunctor := A.toBisetFunctor.restrict D
  mul _ _ := A.mul
  one := A.one
  mul_assoc _ _ _ a b c := A.mul_assoc a b c
  one_mul _ a := A.one_mul a
  mul_one _ a := A.mul_one a
  map_cross_mul _ _ _ _ φ ψ a b := A.map_cross_mul φ ψ a b

/-- Restrict a morphism `η : GreenBisetFunctor.Hom A B` to any replete group class `D`. -/
@[expose] def GreenBisetFunctor.Hom.restrict {R : Type v} [CommRing R]
    {A B : GreenBisetFunctor.{v, u, w} R}
    (η : GreenBisetFunctor.Hom A B) (D : RepleteGroupClass.{u}) :
    A.restrict D ⟶ B.restrict D where
  toHom := η.toHom.restrict D
  map_mul _ _ a b := η.map_mul a b
  map_one := η.map_one

/-- Restriction of the identity morphism `𝟙 A` to `D` is `𝟙 (A.restrict D)`. -/
@[simp] theorem GreenBisetFunctor.Hom.restrict_id {R : Type v} [CommRing R]
    (A : GreenBisetFunctor.{v, u, w} R) (D : RepleteGroupClass.{u}) :
    GreenBisetFunctor.Hom.restrict (𝟙 A) D = 𝟙 (A.restrict D) := rfl

/-- Restriction to `D` preserves categorical composition of morphisms of Green biset functors. -/
@[simp] theorem GreenBisetFunctor.Hom.restrict_comp {R : Type v} [CommRing R]
    {A B C : GreenBisetFunctor.{v, u, w} R}
    (η : A ⟶ B) (θ : B ⟶ C) (D : RepleteGroupClass.{u}) :
    GreenBisetFunctor.Hom.restrict (η ≫ θ) D =
      GreenBisetFunctor.Hom.restrict η D ≫ GreenBisetFunctor.Hom.restrict θ D := rfl

end RepleteGreenBisetFunctors

end BurnsideRing
