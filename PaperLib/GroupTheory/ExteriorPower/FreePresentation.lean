module

public import PaperLib.GroupTheory.ExteriorPower.MillerIsomorphism

/-!
# Free Presentations, Injectivity on Free Groups, and the Exterior Center

This module provides free-presentation and `Group.exteriorCenter` compatibility wrappers factored
onto `PaperLib.GroupTheory.ExteriorPower.MillerIsomorphism`:

1. **Free-group commutator isomorphism**
   (`NonabelianExteriorSquare.freeGroupCommutatorMulEquiv` via
   `NonabelianExteriorSquare.freeGroupCommutatorEquiv`).
2. **Free-presentation quotient and Schur multiplier identification**
   (`NonabelianExteriorSquare.commutatorQuotMulEquiv` via
   `NonabelianExteriorSquare.centralCoverMulEquiv`, and
   `NonabelianExteriorSquare.kerCommutatorHomMulEquiv` via
   `NonabelianExteriorSquare.kerCommutatorHomMulEquivSchurMultiplier`).
3. **Exterior center and capability** (`Group.exteriorCenter` factored onto
   `NonabelianExteriorSquare.exteriorCenter`, capability characterization, and finite-group
   witnesses on $S_3$, $D_8$, $\mathbb{Z}/4\mathbb{Z}$, and $\mathbb{Z}/4\mathbb{Z} \times
   \mathbb{Z}/2\mathbb{Z}$).

## Main declarations

- `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv`,
  `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_freeGroupCommutatorMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_freeGroupCommutatorMulEquiv`,
  `NonabelianExteriorSquare.freeGroupCommutatorMulEquiv_symm_commutatorElement`
- `NonabelianExteriorSquare.commutatorQuotMulEquiv`,
  `NonabelianExteriorSquare.commutatorQuotMulEquiv_wedge`,
  `NonabelianExteriorSquare.coe_commutatorQuotMulEquiv_wedge`,
  `NonabelianExteriorSquare.commutatorQuotMulEquiv_symm_commutatorElement`,
  `NonabelianExteriorSquare.coe_commutatorQuotMulEquiv_comp_proj`,
  `NonabelianExteriorSquare.kerCommutatorHomMulEquiv`,
  `NonabelianExteriorSquare.hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff`,
  `NonabelianExteriorSquare.kerCommutatorHomMulEquiv_symm_hopfFreeAddEquiv_symm`
- `Group.exteriorCenter`, `Group.exteriorCenter_def`, `Group.mem_exteriorCenter_iff`,
  `Group.exteriorCenter_le_center`, `Group.instNormalExteriorCenter`,
  `Group.mem_exteriorCenter_map_iff`, `Group.exteriorCenter_congr`,
  `Group.exteriorCenter_eq_epicenter`, `Group.isCapable_iff_exteriorCenter_eq_bot`,
  `Group.exteriorCenter_le_of_isCapable_quotient`, `Group.exteriorCenter_eq_top_of_isCyclic`
- `Group.exteriorCenter_perm_fin_three`, `Group.exteriorCenter_dihedralGroup_four`,
  `Group.exteriorCenter_multiplicative_zmod_four`

## References

- C. Miller (1952), "The second homology group of a group; relations among commutators",
  Proc. Amer. Math. Soc. 3, 588–595.
- R. Brown and J.-L. Loday (1987), "Van Kampen theorems for diagrams of spaces",
  Topology 26, 311–335.
- F. R. Beyl and J. Tappe (1982), *Group Extensions, Representations, and the Schur Multiplicator*;
  G. Ellis (1995), "Tensor products and $q$-crossed modules", J. London Math. Soc. 51, 243–258.
* Ammu E. Antony, Sathasivam K, Viji Z. Thomas, *Invariance of Schur multiplier, Bogomolov
  multiplier and the minimal number of generators under a variant of isoclinism*,
  arXiv:2207.06005 (2022) (source licensed under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

universe u v

/-! ## 1. Free-Group Commutator Equivalence and Presentation Quotient -/

namespace NonabelianExteriorSquare

open PaperLib PaperLib.NonabelianExteriorSquare

section FreeGroupInjectivity

/-- Canonical group isomorphism $F_\alpha \wedge F_\alpha \simeq_* [F_\alpha, F_\alpha]$ for any
free group $F_\alpha = \mathrm{FreeGroup}(\alpha)$, induced by `commutatorHom`. -/
@[expose]
noncomputable def freeGroupCommutatorMulEquiv (α : Type*) :
    NonabelianExteriorSquare (FreeGroup α) ≃* commutator (FreeGroup α) :=
  freeGroupCommutatorEquiv α

/-- Evaluation of `freeGroupCommutatorMulEquiv` on a pure exterior generator $g \wedge h$. -/
@[simp, grind =]
theorem freeGroupCommutatorMulEquiv_wedge (α : Type*) (g h : FreeGroup α) :
    freeGroupCommutatorMulEquiv α (wedge g h) =
      ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)⟩ :=
  Subtype.ext (freeGroupCommutatorEquiv_wedge α g h)

/-- Underlying element in $\mathrm{FreeGroup}(\alpha)$ of
`freeGroupCommutatorMulEquiv α (wedge g h)`. -/
theorem coe_freeGroupCommutatorMulEquiv_wedge (α : Type*) (g h : FreeGroup α) :
    ((freeGroupCommutatorMulEquiv α (wedge g h) : commutator (FreeGroup α)) : FreeGroup α) =
      ⁅g, h⁆ :=
  freeGroupCommutatorEquiv_wedge α g h

/-- Underlying element in $\mathrm{FreeGroup}(\alpha)$ of `freeGroupCommutatorMulEquiv α t`. -/
@[simp, grind =]
theorem coe_freeGroupCommutatorMulEquiv (α : Type*)
    (t : NonabelianExteriorSquare (FreeGroup α)) :
    ((freeGroupCommutatorMulEquiv α t : commutator (FreeGroup α)) : FreeGroup α) =
      commutatorHom t :=
  coe_freeGroupCommutatorEquiv α t

/-- Inverse evaluation of `freeGroupCommutatorMulEquiv` on a commutator $[g, h]$. -/
@[simp, grind =]
theorem freeGroupCommutatorMulEquiv_symm_commutatorElement (α : Type*) (g h : FreeGroup α) :
    (freeGroupCommutatorMulEquiv α).symm
        ⟨⁅g, h⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)⟩ =
      wedge g h :=
  freeGroupCommutatorEquiv_symm_commutator α g h

end FreeGroupInjectivity

section FreePresentationQuotient

private noncomputable def centralCoverEquivCommutatorQuot {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) :
    π.CentralCover ≃*
      commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) := by
  let N := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆
  let q : FreeGroup α →* FreeGroup α ⧸ N := QuotientGroup.mk' N
  let qComm : commutator (FreeGroup α) →* commutator (FreeGroup α ⧸ N) :=
    (q.comp (commutator (FreeGroup α)).subtype).codRestrict _ fun c ↦ by
      rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact ⟨c.val, c.property, rfl⟩
  have hker : N.subgroupOf (commutator (FreeGroup α)) ≤ qComm.ker := by
    intro x hx
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact (QuotientGroup.eq_one_iff x.val).mpr hx
  have hsurj : Function.Surjective qComm := by
    rintro ⟨y, hy⟩
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hy
    obtain ⟨c, hc, rfl⟩ := hy
    exact ⟨⟨c, hc⟩, rfl⟩
  refine MulEquiv.ofBijective (MonoidHom.CentralCover.desc qComm hker) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨c, rfl⟩ := MonoidHom.CentralCover.mk_surjective π x
    rw [MonoidHom.CentralCover.desc_mk, Subtype.ext_iff] at hx
    exact (MonoidHom.CentralCover.mk_eq_one_iff π).mpr ((QuotientGroup.eq_one_iff c.val).mp hx)
  · intro y
    obtain ⟨c, rfl⟩ := hsurj y
    exact ⟨MonoidHom.CentralCover.mk π c, MonoidHom.CentralCover.desc_mk π qComm hker c⟩

private lemma centralCoverEquivCommutatorQuot_mk {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (c : commutator (FreeGroup α)) :
    centralCoverEquivCommutatorQuot π (MonoidHom.CentralCover.mk π c) =
      ⟨QuotientGroup.mk c.val, by
        rw [← map_commutator_of_surjective
          (QuotientGroup.mk'_surjective ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆)]
        exact ⟨c.val, c.property, rfl⟩⟩ := by
  dsimp only [centralCoverEquivCommutatorQuot]
  exact MonoidHom.CentralCover.desc_mk π _ _ c

/-- **Free Presentation Quotient Theorem**: for any free presentation
$\pi : \mathrm{FreeGroup}(\alpha) \twoheadrightarrow G$ of an arbitrary group $G$,
$G \wedge G$ is canonically isomorphic to $[F / [F, R], F / [F, R]]$, where $R = \ker(\pi)$. -/
noncomputable def commutatorQuotMulEquiv {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    NonabelianExteriorSquare G ≃*
      commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) :=
  (centralCoverMulEquiv π hπ).trans (centralCoverEquivCommutatorQuot π)

/-- Evaluation of `commutatorQuotMulEquiv` on a pure exterior generator
$\pi(f_1) \wedge \pi(f_2)$. -/
@[simp, grind =]
theorem commutatorQuotMulEquiv_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂)) =
      ⟨⁅QuotientGroup.mk f₁, QuotientGroup.mk f₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ := by
  dsimp only [commutatorQuotMulEquiv, MulEquiv.trans_apply]
  rw [centralCoverMulEquiv_wedge, centralCoverEquivCommutatorQuot_mk]
  rfl

/-- Underlying quotient element of `commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂))`. -/
theorem coe_commutatorQuotMulEquiv_wedge {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    ((commutatorQuotMulEquiv π hπ (wedge (π f₁) (π f₂)) :
        commutator (FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆)) :
        FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) =
      ⁅QuotientGroup.mk (s := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) f₁,
        QuotientGroup.mk (s := ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) f₂⁆ :=
  congrArg Subtype.val (commutatorQuotMulEquiv_wedge π hπ f₁ f₂)

/-- Inverse evaluation of `commutatorQuotMulEquiv` on a commutator class $[f_1, f_2]$ in
$F / [F, R]$. -/
@[simp, grind =]
theorem commutatorQuotMulEquiv_symm_commutatorElement {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (f₁ f₂ : FreeGroup α) :
    (commutatorQuotMulEquiv π hπ).symm
        ⟨⁅QuotientGroup.mk f₁, QuotientGroup.mk f₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ =
      wedge (π f₁) (π f₂) := by
  apply (commutatorQuotMulEquiv π hπ).injective
  rw [MulEquiv.apply_symm_apply, commutatorQuotMulEquiv_wedge]

/-- Compatibility of `commutatorQuotMulEquiv` with the canonical projection
$F / [F, R] \to_* G$ and `commutatorHom` ($G \wedge G \to_* G$). -/
theorem coe_commutatorQuotMulEquiv_comp_proj {α : Type v} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) (t : NonabelianExteriorSquare G) :
    QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π
        (fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx)
        (commutatorQuotMulEquiv π hπ t :
          FreeGroup α ⧸ ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) =
      commutatorHom t := by
  let p₀ := QuotientGroup.lift (⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆) π
    (fun _ hx ↦ Subgroup.commutator_le_right ⊤ π.ker hx)
  have hhom :
      p₀.comp ((commutator _).subtype.comp (commutatorQuotMulEquiv π hπ).toMonoidHom) =
        commutatorHom := by
    refine hom_ext fun g₁ g₂ ↦ ?_
    obtain ⟨f₁, rfl⟩ := hπ g₁
    obtain ⟨f₂, rfl⟩ := hπ g₂
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.coe_subtype,
      coe_commutatorQuotMulEquiv_wedge, commutatorHom_wedge, map_commutatorElement]
    rfl
  exact DFunLike.congr_fun hhom t

/-- **Hopf–Schur Kernel Identification**: for any group $G$, the kernel $\ker(\kappa_G)$ of the
commutator homomorphism $G \wedge G \to_* G$ is canonically isomorphic to
$\mathrm{Multiplicative}(M(G))$. -/
@[expose]
noncomputable def kerCommutatorHomMulEquiv (G : Type u) [Group G] :
    (commutatorHom (G := G)).ker ≃* Multiplicative (Group.SchurMultiplier G) :=
  kerCommutatorHomMulEquivSchurMultiplier G

/-- Characterization of `kerCommutatorHomMulEquiv G` via `Group.SchurMultiplier.hopfFreeAddEquiv`
and `commutatorQuotMulEquiv`: a kernel element $t \in \ker(\kappa_G)$ corresponds to the Hopf
class of $c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$ if and only if
`commutatorQuotMulEquiv` sends $t$ to `QuotientGroup.mk c.1`. -/
theorem hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff (G : Type u) [Group G]
    (t : (commutatorHom (G := G)).ker)
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
        FreeGroup.prod_surjective (Multiplicative.toAdd (kerCommutatorHomMulEquiv G t)) =
      Additive.ofMul (QuotientGroup.mk c) ↔
      (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G) FreeGroup.prod_surjective
          t.val :
          FreeGroup G ⧸ ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆) =
        QuotientGroup.mk c.val := by
  let π : FreeGroup G →* G := FreeGroup.prod
  let hπ : Function.Surjective π := FreeGroup.prod_surjective
  rw [show kerCommutatorHomMulEquiv G t = kerCommutatorHomMulEquivSchurMultiplier G t from rfl,
    hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquivSchurMultiplier_iff G t c]
  have hiff :
      centralCoverMulEquiv π hπ t.val = MonoidHom.CentralCover.mk π ⟨c.val, c.property.2⟩ ↔
        (centralCoverEquivCommutatorQuot π (centralCoverMulEquiv π hπ t.val) :
          FreeGroup G ⧸ ⁅(⊤ : Subgroup (FreeGroup G)), π.ker⁆) = QuotientGroup.mk c.val := by
    rw [← Subtype.ext_iff (a1 :=
        centralCoverEquivCommutatorQuot π (centralCoverMulEquiv π hπ t.val))
        (a2 := ⟨QuotientGroup.mk c.val, by
          rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective _)]
          exact ⟨c.val, c.property.2, rfl⟩⟩),
      ← centralCoverEquivCommutatorQuot_mk π ⟨c.val, c.property.2⟩,
      (centralCoverEquivCommutatorQuot π).apply_eq_iff_eq]
  exact hiff

/-- Inverse evaluation of `kerCommutatorHomMulEquiv G` on the Hopf image of a cycle
$c \in \ker(\mathrm{FreeGroup.prod}) \cap [F, F]$. -/
theorem kerCommutatorHomMulEquiv_symm_hopfFreeAddEquiv_symm (G : Type u) [Group G]
    (c : ↥((FreeGroup.prod : FreeGroup G →* G).ker ⊓ commutator (FreeGroup G))) :
    ((kerCommutatorHomMulEquiv G).symm
        (Multiplicative.ofAdd
          ((Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
              FreeGroup.prod_surjective).symm (Additive.ofMul (QuotientGroup.mk c)))) :
        NonabelianExteriorSquare G) =
      (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G)
          FreeGroup.prod_surjective).symm
        ⟨QuotientGroup.mk c.val, by
          rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective
            ⁅(⊤ : Subgroup (FreeGroup G)), (FreeGroup.prod : FreeGroup G →* G).ker⁆)]
          exact ⟨c.val, c.property.2, rfl⟩⟩ := by
  let x := Multiplicative.ofAdd
    ((Group.SchurMultiplier.hopfFreeAddEquiv (FreeGroup.prod : FreeGroup G →* G)
      FreeGroup.prod_surjective).symm (Additive.ofMul (QuotientGroup.mk c)))
  have hx := (hopfFreeAddEquiv_toAdd_kerCommutatorHomMulEquiv_iff G
    ((kerCommutatorHomMulEquiv G).symm x) c).mp (by
      rw [MulEquiv.apply_symm_apply]
      change Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective
        ((Group.SchurMultiplier.hopfFreeAddEquiv FreeGroup.prod FreeGroup.prod_surjective).symm _) =
        _
      rw [AddEquiv.apply_symm_apply])
  apply (commutatorQuotMulEquiv (FreeGroup.prod : FreeGroup G →* G)
    FreeGroup.prod_surjective).injective
  rw [MulEquiv.apply_symm_apply]
  exact Subtype.ext hx

end FreePresentationQuotient

end NonabelianExteriorSquare

/-! ## 2. The Exterior Center `Group.exteriorCenter` and Capability -/

namespace Group

section ExteriorCenter

open NonabelianExteriorSquare PaperLib.NonabelianExteriorSquare

/-- The **exterior center** $Z^\wedge(G)$ of a group $G$: the subgroup consisting of elements
$g \in G$ such that $g \wedge h = 1$ in $G \wedge G$ for all $h \in G$. -/
@[expose]
def exteriorCenter (G : Type*) [Group G] : Subgroup G :=
  NonabelianExteriorSquare.exteriorCenter G

/-- Definitional carrier characterization of `Group.exteriorCenter`. -/
theorem exteriorCenter_def (G : Type*) [Group G] :
    (exteriorCenter G : Set G) = {g : G | ∀ h : G, wedge g h = 1} :=
  NonabelianExteriorSquare.exteriorCenter_def G

/-- Membership characterization for `Group.exteriorCenter G`. -/
@[simp, grind =]
theorem mem_exteriorCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ exteriorCenter G ↔ ∀ h : G, wedge g h = 1 :=
  NonabelianExteriorSquare.mem_exteriorCenter_iff

/-- The exterior center $Z^\wedge(G)$ is contained in the center $Z(G)$. -/
theorem exteriorCenter_le_center (G : Type*) [Group G] :
    exteriorCenter G ≤ Subgroup.center G :=
  NonabelianExteriorSquare.exteriorCenter_le_center G

/-- The exterior center $Z^\wedge(G)$ is a normal subgroup of $G$. -/
instance instNormalExteriorCenter (G : Type*) [Group G] : (exteriorCenter G).Normal :=
  NonabelianExteriorSquare.instNormalExteriorCenter G

/-- A group isomorphism preserves and reflects membership in `Group.exteriorCenter`. -/
theorem mem_exteriorCenter_map_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {g : G} : e g ∈ exteriorCenter H ↔ g ∈ exteriorCenter G :=
  NonabelianExteriorSquare.mem_exteriorCenter_map_iff e

/-- The exterior center is invariant under group isomorphisms:
$e(Z^\wedge(G)) = Z^\wedge(H)$. -/
theorem exteriorCenter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (exteriorCenter G).map e.toMonoidHom = exteriorCenter H :=
  NonabelianExteriorSquare.exteriorCenter_congr e

/-- **Ellis–Beyl–Tappe Coincidence Theorem**: for any group $G$, the exterior center
$Z^\wedge(G)$ equals the Beyl–Tappe epicenter $Z^*(G)$. -/
theorem exteriorCenter_eq_epicenter (G : Type*) [Group G] :
    exteriorCenter G = epicenter G :=
  NonabelianExteriorSquare.exteriorCenter_eq_epicenter G

/-- **Exterior Center Capability Criterion**: a group $G$ is capable if and only if its exterior
center $Z^\wedge(G)$ is trivial. -/
theorem isCapable_iff_exteriorCenter_eq_bot {G : Type u} [Group G] :
    IsCapable G ↔ exteriorCenter G = ⊥ :=
  NonabelianExteriorSquare.isCapable_iff_exteriorCenter_eq_bot

/-- If $G / N$ is capable for a normal subgroup $N \trianglelefteq G$, then
$Z^\wedge(G) \le N$. -/
theorem exteriorCenter_le_of_isCapable_quotient {G : Type u} [Group G]
    {N : Subgroup G} [N.Normal] (hcap : IsCapable (G ⧸ N)) :
    exteriorCenter G ≤ N :=
  NonabelianExteriorSquare.exteriorCenter_le_of_isCapable_quotient hcap

/-- For any cyclic group $G$, the exterior center equals the whole group: $Z^\wedge(G) = \top$. -/
theorem exteriorCenter_eq_top_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    exteriorCenter G = ⊤ :=
  NonabelianExteriorSquare.exteriorCenter_eq_top_of_isCyclic G

end ExteriorCenter

section Witnesses

private def dihedralEightToFourHom : DihedralGroup 8 →* DihedralGroup 4 where
  toFun
    | .r i => DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
    | .sr i => DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i)
  map_one' := rfl
  map_mul' a b := by
    cases a with
    | r i =>
      cases b with
      | r j =>
        change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (i + j)) =
          DihedralGroup.r _ * DihedralGroup.r _
        rw [map_add]
        rfl
      | sr j =>
        change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j - i)) =
          DihedralGroup.r _ * DihedralGroup.sr _
        rw [map_sub]
        rfl
    | sr i =>
      cases b with
      | r j =>
        change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (i + j)) =
          DihedralGroup.sr _ * DihedralGroup.r _
        rw [map_add]
        rfl
      | sr j =>
        change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j - i)) =
          DihedralGroup.sr _ * DihedralGroup.sr _
        rw [map_sub]
        rfl

private lemma surjective_dihedralEightToFourHom :
    Function.Surjective dihedralEightToFourHom := by
  intro y
  cases y with
  | r j =>
    refine ⟨DihedralGroup.r (j.val : ZMod 8), ?_⟩
    change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j.val : ZMod 8)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  | sr j =>
    refine ⟨DihedralGroup.sr (j.val : ZMod 8), ?_⟩
    change DihedralGroup.sr (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) (j.val : ZMod 8)) = _
    rw [map_natCast, ZMod.natCast_zmod_val]

private lemma center_dihedralEight_eq_ker :
    Subgroup.center (DihedralGroup 8) = dihedralEightToFourHom.ker := by
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  constructor
  · intro hg
    cases g with
    | r i =>
      have hsr := hg (.sr 0)
      rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at hsr
      have hi : (0 : ZMod 8) + i = 0 - i := DihedralGroup.sr.inj hsr
      change DihedralGroup.r (ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i) = DihedralGroup.r 0
      congr 1
      fin_cases i <;> revert hi <;> decide
    | sr i =>
      have hr := hg (.r 1)
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at hr
      have h := DihedralGroup.sr.inj hr
      fin_cases i <;> revert h <;> decide
  · intro hg y
    cases g with
    | sr i =>
      change DihedralGroup.sr _ = DihedralGroup.r 0 at hg
      cases hg
    | r i =>
      have hi0 : ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) i = 0 :=
        DihedralGroup.r.inj hg
      rw [← ZMod.natCast_zmod_val i, map_natCast, ZMod.natCast_eq_zero_iff] at hi0
      have hlt : i.val < 8 := ZMod.val_lt i
      have hi : i = 0 ∨ i = 4 := by
        rcases (by omega : i.val = 0 ∨ i.val = 4) with h0 | h4
        · exact Or.inl (by rw [← ZMod.natCast_zmod_val i, h0, Nat.cast_zero])
        · exact Or.inr (by rw [← ZMod.natCast_zmod_val i, h4]; rfl)
      rcases hi with rfl | rfl
      · rw [show DihedralGroup.r (0 : ZMod 8) = 1 from rfl, one_mul, mul_one]
      · cases y with
        | r j =>
          change DihedralGroup.r (j + 4) = DihedralGroup.r (4 + j)
          rw [add_comm]
        | sr j =>
          change DihedralGroup.sr (j + 4) = DihedralGroup.sr (j - 4)
          congr 1
          fin_cases j <;> decide

/-- Negative witness: the exterior center of $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ is trivial. -/
theorem exteriorCenter_perm_fin_three :
    exteriorCenter (Equiv.Perm (Fin 3)) = ⊥ :=
  isCapable_iff_exteriorCenter_eq_bot.mp inferInstance

/-- Negative witness: the exterior center of $D_8 = \mathrm{DihedralGroup}\, 4$ is trivial. -/
theorem exteriorCenter_dihedralGroup_four :
    exteriorCenter (DihedralGroup 4) = ⊥ := by
  have hcap : IsCapable (DihedralGroup 4) :=
    ⟨⟨DihedralGroup 8, inferInstance,
      ⟨(QuotientGroup.quotientMulEquivOfEq center_dihedralEight_eq_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective dihedralEightToFourHom
          surjective_dihedralEightToFourHom)⟩⟩⟩
  exact isCapable_iff_exteriorCenter_eq_bot.mp hcap

/-- Positive cyclic witness: $Z^\wedge(\mathbb{Z}/4\mathbb{Z}) = \top$. -/
theorem exteriorCenter_multiplicative_zmod_four :
    exteriorCenter (Multiplicative (ZMod 4)) = ⊤ :=
  exteriorCenter_eq_top_of_isCyclic (Multiplicative (ZMod 4))

-- Nontrivial proper exterior center witness on Multiplicative (ZMod 4) × Multiplicative (ZMod 2).
example :
    let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
    ⊥ < exteriorCenter G ∧ exteriorCenter G < ⊤ := by
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let x : G := (Multiplicative.ofAdd (1 : ZMod 4), 1)
  let z : G := (Multiplicative.ofAdd (2 : ZMod 4), 1)
  have hz_eq : z = x * x := by
    apply Prod.ext
    · change Multiplicative.ofAdd (2 : ZMod 4) =
        Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4)
      rw [← ofAdd_add]
      rfl
    · rfl
  have hz_mem : z ∈ exteriorCenter G := by
    rw [mem_exteriorCenter_iff]
    intro ⟨h₁, h₂⟩
    have hsplit : (h₁, h₂) = (h₁, (1 : Multiplicative (ZMod 2))) * (1, h₂) := by
      ext <;> simp
    rw [hsplit, NonabelianExteriorSquare.wedge_mul_right_of_commGroup]
    have h1 : NonabelianExteriorSquare.wedge z (h₁, (1 : Multiplicative (ZMod 2))) = 1 := by
      have hx1 : (h₁, (1 : Multiplicative (ZMod 2))) = x ^ h₁.toAdd.val := by
        apply Prod.ext
        · change h₁ = Multiplicative.ofAdd (1 : ZMod 4) ^ h₁.toAdd.val
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
        · change (1 : Multiplicative (ZMod 2)) =
            (MonoidHom.snd (Multiplicative (ZMod 4)) (Multiplicative (ZMod 2)))
              (x ^ h₁.toAdd.val)
          rw [map_pow]
          simp [x]
      have hz2 : z = x ^ 2 := by rw [hz_eq, sq]
      rw [hz2, hx1]
      have hpow_l : ∀ m : ℕ, NonabelianExteriorSquare.wedge (x ^ m) (x ^ h₁.toAdd.val) =
          (NonabelianExteriorSquare.wedge x (x ^ h₁.toAdd.val)) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup, ih, pow_succ]
      have hpow_r : ∀ k : ℕ, NonabelianExteriorSquare.wedge x (x ^ k) = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, NonabelianExteriorSquare.wedge_mul_right_of_commGroup, ih,
            NonabelianExteriorSquare.wedge_self, mul_one]
      rw [hpow_l, hpow_r, one_pow]
    have h2 : NonabelianExteriorSquare.wedge z (1, h₂) = 1 := by
      have hh2 : (1, h₂) * ((1 : Multiplicative (ZMod 4)), h₂) = 1 := by
        apply Prod.ext
        · simp
        · change h₂ * h₂ = 1
          apply Multiplicative.toAdd.injective
          rw [toAdd_mul, toAdd_one]
          fin_cases h₂ <;> decide
      rw [hz_eq, NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup,
        ← NonabelianExteriorSquare.wedge_mul_right_of_commGroup, hh2,
        NonabelianExteriorSquare.wedge_one_right]
    rw [h1, h2, mul_one]
  have hz_ne : z ≠ 1 := by decide
  have hx_not : x ∉ exteriorCenter G := by
    rw [mem_exteriorCenter_iff]
    intro hx
    let cHom : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    let f : (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) →
        (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) → Multiplicative (ZMod 2) :=
      fun a b ↦
        Multiplicative.ofAdd (cHom a.1.toAdd * b.2.toAdd - cHom b.1.toAdd * a.2.toAdd)
    have hf : IsCrossedAlternating f := by
      refine isCrossedAlternating_iff.mpr ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [f]
        simp only [mul_inv_cancel_comm, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add]
        rw [← ofAdd_add]
        congr 1
        ring
      · dsimp only [f]
        simp only [mul_inv_cancel_comm, Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add]
        rw [← ofAdd_add]
        congr 1
        ring
      · dsimp only [f]
        rw [mul_comm (cHom a.1.toAdd), sub_self, ofAdd_zero]
    have hev := congrArg (NonabelianExteriorSquare.lift f hf) (hx (1, Multiplicative.ofAdd 1))
    rw [NonabelianExteriorSquare.lift_wedge, MonoidHom.map_one] at hev
    dsimp only [f, x] at hev
    rw [toAdd_ofAdd, toAdd_one, toAdd_one, toAdd_ofAdd] at hev
    revert hev
    decide
  exact ⟨lt_of_le_of_ne bot_le fun hbot ↦ hz_ne (Subgroup.mem_bot.mp (hbot ▸ hz_mem)),
    lt_of_le_of_ne le_top fun htop ↦ hx_not (htop.symm ▸ Subgroup.mem_top x)⟩

end Witnesses

end Group

end
