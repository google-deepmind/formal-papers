module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisComplex
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.ArithmeticLattice.Congruence
import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity

/-!
# Torsion-Free Finite-Index Quotients of the Davis Complex

For a finite simple graph `Γ : SimpleGraph V`, this module constructs torsion-free finite-index
normal subgroups `Λ ≤ W(Γ)` avoiding arbitrarily large finite balls in the Coxeter word metric
(combining the integral matrix representation `Γ.racgMatrixHom`, Minkowski's principal congruence
subgroup of level `3`, and residual finiteness of `W(Γ)`), forms the quotient cubical complex
`D_Γ / Λ` (`davisQuotientCubes`), and establishes local `2`-ball lifting
(`davisQuotientTwoBallIso`), hypercube face structure, and quotient vertex links on `D_Γ / Λ`.
The `1`-skeleton properties and covering map `|D_Γ| ⟶ |D_Γ / Λ|` are proved in
`DavisQuotientCovering.lean`.

## Main declarations

- **Subgroup construction**: `SimpleGraph.exists_torsionFree_quotient_subgroup`,
  `SimpleGraph.exists_torsionFree_quotient_subgroup_length_gt`.
- **Quotient cubes & cubical properties**: `SimpleGraph.DavisQuotientVertex`,
  `SimpleGraph.davisQuotientProj`, `SimpleGraph.davisQuotientCubes`,
  `SimpleGraph.finite_davisQuotientCubes`, `SimpleGraph.injOn_davisQuotientProj_davisCube`,
  `SimpleGraph.inter_mem_davisQuotientCubes`, `SimpleGraph.davisQuotientCubeEquivBool`,
  `SimpleGraph.davisQuotientCubeFaceEquiv`, `SimpleGraph.davisQuotientVertexLinkOrderIso`,
  `SimpleGraph.davisQuotientTwoNeighborhood`, `SimpleGraph.davisQuotientTwoBallIso`.
-/

public section

noncomputable section

open TauCeti

namespace SimpleGraph

/-! ### Torsion-free finite-index normal subgroups avoiding a finite ball -/

section SubgroupExistence

variable {V : Type*} (Γ : SimpleGraph V)

/-- Every finite-rank Right-Angled Coxeter Group `W(Γ)` admits a torsion-free finite-index normal
subgroup `Λ` containing no nontrivial element of a prescribed finite set `F`. -/
theorem exists_torsionFree_quotient_subgroup [Finite V] (F : Finset Γ.RightAngledCoxeterGroup) :
    ∃ Λ : Subgroup Γ.RightAngledCoxeterGroup,
      Λ.Normal ∧ Λ.FiniteIndex ∧ IsMulTorsionFree Λ ∧ ∀ g ∈ Λ, g ∈ F → g = 1 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let K₀ : Subgroup Γ.RightAngledCoxeterGroup :=
    (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod V 3).comap Γ.racgMatrixHom
  have hK₀_norm : K₀.Normal := inferInstance
  have hK₀_fin : K₀.FiniteIndex := inferInstance
  have hK₀_tf : IsMulTorsionFree K₀ := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder]
    rintro ⟨g, hg⟩ hg1 hfin
    apply hg1
    apply Subtype.ext
    apply Γ.racgMatrixHom_injective
    change Γ.racgMatrixHom g = Γ.racgMatrixHom 1
    rw [map_one]
    refine Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder
      (le_refl 3) hg ?_
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨m, hm0, hm⟩ := hfin
    exact ⟨m, hm0, by rw [← map_pow, show g ^ m = 1 from congrArg Subtype.val hm, map_one]⟩
  have havoid : ∀ g : Γ.RightAngledCoxeterGroup, g ∈ F.erase 1 →
      ∃ Kg : Subgroup Γ.RightAngledCoxeterGroup, Kg.Normal ∧ Kg.FiniteIndex ∧ g ∉ Kg := by
    intro g hg
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g (Finset.ne_of_mem_erase hg)
    exact ⟨H.toSubgroup, inferInstance, inferInstance, hH⟩
  choose Kg hKg_norm hKg_fin hKg_not using
    fun g : {x // x ∈ F.erase 1} ↦ havoid g.val g.property
  let Λ : Subgroup Γ.RightAngledCoxeterGroup := K₀ ⊓ ⨅ g : {x // x ∈ F.erase 1}, Kg g
  have hiInf_norm : (⨅ g : {x // x ∈ F.erase 1}, Kg g).Normal :=
    ⟨fun n hn g ↦ Subgroup.mem_iInf.mpr fun i ↦
      (hKg_norm i).conj_mem n (Subgroup.mem_iInf.mp hn i) g⟩
  have hΛ_norm : Λ.Normal := by
    have : K₀.Normal := hK₀_norm
    have : (⨅ g : {x // x ∈ F.erase 1}, Kg g).Normal := hiInf_norm
    exact inferInstance
  refine ⟨Λ, hΛ_norm, ?_, ?_, ?_⟩
  · have : (⨅ g : {x // x ∈ F.erase 1}, Kg g).FiniteIndex :=
      Subgroup.finiteIndex_iInf hKg_fin
    infer_instance
  · rw [isMulTorsionFree_iff_not_isOfFinOrder]
    rintro ⟨g, hg⟩ hg1 hfin
    have hK₀_mem : g ∈ K₀ := hg.1
    rw [isMulTorsionFree_iff_not_isOfFinOrder] at hK₀_tf
    refine hK₀_tf (a := ⟨g, hK₀_mem⟩)
      (fun h ↦ hg1 (Subtype.ext (congrArg (Subtype.val : K₀ → _) h))) ?_
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨m, hm0, hm⟩ := hfin
    exact ⟨m, hm0, Subtype.ext (congrArg (Subtype.val : Λ → _) hm)⟩
  · intro g hgΛ hgF
    by_contra hg1
    have hmem := (Subgroup.mem_iInf.mp hgΛ.2) ⟨g, Finset.mem_erase.mpr ⟨hg1, hgF⟩⟩
    exact hKg_not ⟨g, Finset.mem_erase.mpr ⟨hg1, hgF⟩⟩ hmem

/-- Every finite-rank Right-Angled Coxeter Group `W(Γ)` admits a torsion-free finite-index normal
subgroup `Λ` whose nontrivial elements all have Coxeter word length strictly greater than `r`. -/
theorem exists_torsionFree_quotient_subgroup_length_gt [Finite V] (r : ℕ) :
    ∃ Λ : Subgroup Γ.RightAngledCoxeterGroup,
      Λ.Normal ∧ Λ.FiniteIndex ∧ IsMulTorsionFree Λ ∧
        ∀ g ∈ Λ, g ≠ 1 → r < Γ.rightAngledCoxeterSystem.length g := by
  classical
  let F : Finset Γ.RightAngledCoxeterGroup := (Γ.finite_length_le r).toFinset
  obtain ⟨Λ, hnorm, hfin, htf, havoid⟩ := Γ.exists_torsionFree_quotient_subgroup F
  refine ⟨Λ, hnorm, hfin, htf, fun g hg hg1 ↦ ?_⟩
  by_contra hle
  push Not at hle
  exact hg1 (havoid g hg ((Set.Finite.mem_toFinset _).mpr hle))

end SubgroupExistence

/-! ### Quotient cubical structure `D_Γ / Λ` and local `2`-ball lifting -/

section QuotientCubes

variable {V : Type*} (Γ : SimpleGraph V)

/-- Vertices of the quotient Davis complex `D_Γ / Λ`, given by left-multiplication orbits of
`Λ` on `W(Γ)`. -/
abbrev DavisQuotientVertex (Λ : Subgroup Γ.RightAngledCoxeterGroup) :=
  MulAction.orbitRel.Quotient Λ Γ.RightAngledCoxeterGroup

/-- Quotient map from vertices of `D_Γ` to vertices of `D_Γ / Λ`. -/
def davisQuotientProj (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    Γ.RightAngledCoxeterGroup → Γ.DavisQuotientVertex Λ :=
  Quotient.mk (MulAction.orbitRel Λ Γ.RightAngledCoxeterGroup)

/-- Two vertices of `D_Γ` have the same image under `Γ.davisQuotientProj Λ` iff they differ on
the left by an element of `Λ`. -/
theorem davisQuotientProj_eq_iff (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    {u v : Γ.RightAngledCoxeterGroup} :
    Γ.davisQuotientProj Λ u = Γ.davisQuotientProj Λ v ↔
      ∃ g ∈ Λ, (g : Γ.RightAngledCoxeterGroup) * u = v := by
  rw [davisQuotientProj, Quotient.eq'', MulAction.orbitRel_apply]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.val⁻¹, Subgroup.inv_mem _ g.property, by
    change g.val * v = u at hg; rw [← hg]; group⟩,
    fun ⟨g, hg, hgu⟩ ↦ ⟨⟨g⁻¹, Subgroup.inv_mem _ hg⟩, by
      change g⁻¹ * v = u; rw [← hgu]; group⟩⟩

/-- Surjectivity of `Γ.davisQuotientProj Λ`. -/
theorem davisQuotientProj_surjective (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    Function.Surjective (Γ.davisQuotientProj Λ) :=
  Quotient.mk_surjective

/-- Left translation by an element of `Λ` is invariant under `Γ.davisQuotientProj Λ`. -/
@[simp]
theorem davisQuotientProj_mul_mem (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    {g : Γ.RightAngledCoxeterGroup} (hg : g ∈ Λ) (w : Γ.RightAngledCoxeterGroup) :
    Γ.davisQuotientProj Λ (g * w) = Γ.davisQuotientProj Λ w :=
  (Γ.davisQuotientProj_eq_iff Λ).mpr ⟨g⁻¹, Subgroup.inv_mem _ hg, by group⟩

/-- Cubes of the quotient complex `D_Γ / Λ`: images of Davis cubes under `Γ.davisQuotientProj Λ`.
-/
@[expose] def davisQuotientCubes (Λ : Subgroup Γ.RightAngledCoxeterGroup) :
    Set (Finset (Γ.DavisQuotientVertex Λ)) :=
  {τ | ∃ σ ∈ Γ.davisCubes,
    τ = by classical exact σ.image (Γ.davisQuotientProj Λ)}

/-- Membership characterization for `Γ.davisQuotientCubes Λ`. -/
theorem mem_davisQuotientCubes_iff (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    {τ : Finset (Γ.DavisQuotientVertex Λ)} :
    τ ∈ Γ.davisQuotientCubes Λ ↔
      ∃ σ ∈ Γ.davisCubes, τ = by classical exact σ.image (Γ.davisQuotientProj Λ) :=
  Iff.rfl

/-- Every cube in `Γ.davisQuotientCubes Λ` is nonempty. -/
theorem nonempty_of_mem_davisQuotientCubes {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    {τ : Finset (Γ.DavisQuotientVertex Λ)} (hτ : τ ∈ Γ.davisQuotientCubes Λ) :
    τ.Nonempty := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := hτ
  exact (Γ.nonempty_of_mem_davisCubes hσ).image _

/-- Every singleton `{q}` is a `0`-cube of `Γ.davisQuotientCubes Λ`. -/
theorem singleton_mem_davisQuotientCubes (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    (q : Γ.DavisQuotientVertex Λ) : {q} ∈ Γ.davisQuotientCubes Λ := by
  classical
  obtain ⟨w, rfl⟩ := Γ.davisQuotientProj_surjective Λ q
  exact ⟨{w}, Γ.singleton_mem_davisCubes w, by simp⟩

/-- When `Λ` has finite index in `W(Γ)`, the quotient `D_Γ / Λ` has finitely many vertices and
finitely many cubes. -/
theorem finite_davisQuotientCubes (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    [Λ.FiniteIndex] : Set.Finite (Γ.davisQuotientCubes Λ) := by
  have hfin_vert : Finite (Γ.DavisQuotientVertex Λ) := by
    let f : Γ.RightAngledCoxeterGroup ⧸ Λ → Γ.DavisQuotientVertex Λ :=
      Quotient.lift (fun w ↦ Γ.davisQuotientProj Λ w⁻¹) fun a b hab ↦ by
        change QuotientGroup.leftRel Λ a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        exact (Γ.davisQuotientProj_eq_iff Λ).mpr
          ⟨(a⁻¹ * b)⁻¹, Subgroup.inv_mem _ hab, by group⟩
    have hf : Function.Surjective f := fun q ↦ by
      obtain ⟨w, rfl⟩ := Γ.davisQuotientProj_surjective Λ q
      exact ⟨QuotientGroup.mk w⁻¹, by simp [f]⟩
    exact Finite.of_surjective f hf
  exact Set.toFinite _

/-- Every element of a clique parabolic subgroup `W_S` has order dividing `2` (`x * x = 1`). -/
theorem mul_self_eq_one_of_mem_parabolic_clique {S : Set V} (hS : Γ.IsClique S)
    {x : Γ.RightAngledCoxeterGroup} (hx : x ∈ Γ.rightAngledCoxeterSystem.parabolic S) :
    x * x = 1 := by
  refine Γ.injOn_racgAbelianization_parabolic hS (Subgroup.mul_mem _ hx hx) (by simp) ?_
  apply Multiplicative.toAdd.injective
  rw [map_mul, toAdd_mul, map_one, toAdd_one]
  ext v
  simp [CharTwo.add_self_eq_zero]

/-- If `Λ` is torsion-free, then `Γ.davisQuotientProj Λ` is injective on every Davis
cube `σ ∈ Γ.davisCubes`. -/
theorem injOn_davisQuotientProj_davisCube {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (htf : IsMulTorsionFree Λ)
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes) :
    Set.InjOn (Γ.davisQuotientProj Λ) (σ : Set Γ.RightAngledCoxeterGroup) := by
  intro x hx y hy heq
  obtain ⟨g, hg, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp heq
  obtain ⟨S, hS, hσeq⟩ := Γ.exists_davisCube_eq hσ hx
  have hy_par : x⁻¹ * y ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
    rw [Finset.mem_coe, hσeq, Γ.mem_davisCube_iff] at hy
    exact hy
  have hconj : x⁻¹ * g * x = x⁻¹ * y := by rw [← hgx]; group
  have hsq : (x⁻¹ * g * x) * (x⁻¹ * g * x) = 1 := by
    rw [hconj]
    exact Γ.mul_self_eq_one_of_mem_parabolic_clique hS hy_par
  have hg2 : g ^ 2 = 1 := by
    have : x⁻¹ * (g ^ 2) * x = 1 := by
      calc x⁻¹ * g ^ 2 * x = x⁻¹ * (g * g) * x := by rw [sq]
        _ = (x⁻¹ * g * x) * (x⁻¹ * g * x) := by group
        _ = 1 := hsq
    calc g ^ 2 = x * (x⁻¹ * g ^ 2 * x) * x⁻¹ := by group
      _ = 1 := by rw [this]; group
  have hfin : IsOfFinOrder (⟨g, hg⟩ : Λ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, Subtype.ext (by simpa using hg2)⟩
  have hg1 : (⟨g, hg⟩ : Λ) = 1 := by
    rw [isMulTorsionFree_iff_not_isOfFinOrder] at htf
    by_contra hne
    exact htf hne hfin
  have hg_eq : g = 1 := congrArg Subtype.val hg1
  rw [← hgx, hg_eq, one_mul]

private lemma length_inv_mul_le_of_mem_davisCube [Finite V]
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {u v : Γ.RightAngledCoxeterGroup} (hu : u ∈ σ) (hv : v ∈ σ) :
    Γ.rightAngledCoxeterSystem.length (u⁻¹ * v) ≤ Nat.card V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS, hσeq⟩ := Γ.exists_davisCube_eq hσ hu
  rw [hσeq, Γ.mem_davisCube_iff] at hv
  obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hv
  rw [hTeq, Γ.length_racgProd]
  calc T.card ≤ Fintype.card V := Finset.card_le_univ T
    _ = Nat.card V := (Nat.card_eq_fintype_card).symm

private lemma image_mul_mem_davisCubes (k : Γ.RightAngledCoxeterGroup)
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes) :
    (by classical exact σ.image (k * ·)) ∈ Γ.davisCubes := by
  classical
  obtain ⟨u, S, hS, hσeq⟩ := hσ
  refine ⟨k * u, S, hS, ?_⟩
  ext x
  simp only [Finset.coe_image, Set.mem_image, hσeq]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by group⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨u * p, ⟨p, hp, rfl⟩, by group⟩

private lemma image_proj_image_mul {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    {g : Γ.RightAngledCoxeterGroup} (hg : g ∈ Λ) (σ : Finset Γ.RightAngledCoxeterGroup) :
    (by classical exact (σ.image (g * ·)).image (Γ.davisQuotientProj Λ)) =
      (by classical exact σ.image (Γ.davisQuotientProj Λ)) := by
  classical
  ext q
  simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hq⟩ ↦ ⟨x, hx, by
      rw [Γ.davisQuotientProj_mul_mem Λ hg] at hq; exact hq⟩,
    fun ⟨x, hx, hq⟩ ↦ ⟨g * x, ⟨x, hx, rfl⟩, by
      rw [Γ.davisQuotientProj_mul_mem Λ hg]; exact hq⟩⟩

/-- If `Λ` is normal and avoids nontrivial elements of length `≤ 2 * Nat.card V`, then two Davis
cubes with a common projected vertex lift uniquely once the vertex lift is fixed: if
`σ₁.image proj ⊆ σ₂.image proj` and `w ∈ σ₁` has `proj w ∈ σ₂.image proj`, there exists `g ∈ Λ`
with `g • σ₁ ⊆ σ₂` (and `g * w ∈ σ₂`). -/
theorem exists_smul_subset_of_image_subset [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {σ₁ σ₂ : Finset Γ.RightAngledCoxeterGroup} (hσ₁ : σ₁ ∈ Γ.davisCubes)
    (hσ₂ : σ₂ ∈ Γ.davisCubes)
    (hsub : ((by classical exact σ₁.image (Γ.davisQuotientProj Λ)) :
        Finset (Γ.DavisQuotientVertex Λ)) ⊆
      ((by classical exact σ₂.image (Γ.davisQuotientProj Λ)) :
        Finset (Γ.DavisQuotientVertex Λ))) :
    ∃ g ∈ Λ, by classical exact σ₁.image (fun x ↦ (g : Γ.RightAngledCoxeterGroup) * x) ⊆ σ₂ := by
  classical
  obtain ⟨w, hw₁⟩ := Γ.nonempty_of_mem_davisCubes hσ₁
  have hmem₂ := hsub (Finset.mem_image_of_mem _ hw₁)
  obtain ⟨w₂, hw₂, hproj_w⟩ := Finset.mem_image.mp hmem₂
  obtain ⟨g₀, hg₀, hgw⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hproj_w
  refine ⟨g₀⁻¹, Subgroup.inv_mem _ hg₀, fun y hy ↦ ?_⟩
  obtain ⟨x, hx₁, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨y₂, hy₂, hproj_x⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx₁))
  obtain ⟨g₁, hg₁, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hproj_x
  let h : Γ.RightAngledCoxeterGroup := w₂⁻¹ * (g₁⁻¹ * g₀) * w₂
  have hhΛ : h ∈ Λ := hnorm.conj_mem' _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg₁) hg₀) w₂
  have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ 2 * Nat.card V := by
    have heq : h = (w₂⁻¹ * y₂) * (w⁻¹ * x)⁻¹ := by
      simp only [h, ← hgw, ← hgx]; group
    rw [heq]
    have h1 := Γ.length_inv_mul_le_of_mem_davisCube hσ₂ hw₂ hy₂
    have h2 := Γ.length_inv_mul_le_of_mem_davisCube hσ₁ hw₁ hx₁
    have h3 : Γ.rightAngledCoxeterSystem.length ((w⁻¹ * x)⁻¹) =
        Γ.rightAngledCoxeterSystem.length (w⁻¹ * x) :=
      Γ.rightAngledCoxeterSystem.length_inv _
    exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
  have hh1 : h = 1 := by
    by_contra hne
    have := hr h hhΛ hne
    omega
  have hg_eq : g₀ = g₁ := by
    have : g₁⁻¹ * g₀ = 1 := by
      calc g₁⁻¹ * g₀ = w₂ * h * w₂⁻¹ := by simp only [h]; group
        _ = 1 := by rw [hh1]; group
    exact (inv_mul_eq_one.mp this).symm
  have hval : g₀⁻¹ * x = y₂ := by
    calc g₀⁻¹ * x = g₀⁻¹ * (g₁ * y₂) := by rw [← hgx]
      _ = g₁⁻¹ * (g₁ * y₂) := by rw [hg_eq]
      _ = y₂ := inv_mul_cancel_left _ _
  exact hval ▸ hy₂

/-- **Intersection closure of quotient cubes**: if `Λ` is normal, torsion-free, and avoids
nontrivial elements of length `≤ 2 * Nat.card V`, then the intersection of two quotient cubes is
again a quotient cube whenever it is nonempty. -/
theorem inter_mem_davisQuotientCubes [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    [DecidableEq (Γ.DavisQuotientVertex Λ)]
    (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {τ₁ τ₂ : Finset (Γ.DavisQuotientVertex Λ)}
    (hτ₁ : τ₁ ∈ Γ.davisQuotientCubes Λ) (hτ₂ : τ₂ ∈ Γ.davisQuotientCubes Λ)
    (hne : (τ₁ ∩ τ₂).Nonempty) :
    τ₁ ∩ τ₂ ∈ Γ.davisQuotientCubes Λ := by
  classical
  obtain ⟨σ₁, hσ₁, hτ₁eq⟩ := hτ₁
  obtain ⟨σ₂, hσ₂, hτ₂eq⟩ := hτ₂
  have hmem₁ : ∀ q, q ∈ τ₁ ↔ ∃ x ∈ σ₁, Γ.davisQuotientProj Λ x = q := fun q ↦ by
    rw [hτ₁eq]; simp only [Finset.mem_image]
  have hmem₂ : ∀ q, q ∈ τ₂ ↔ ∃ x ∈ σ₂, Γ.davisQuotientProj Λ x = q := fun q ↦ by
    rw [hτ₂eq]; simp only [Finset.mem_image]
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨hq₁, hq₂⟩ := Finset.mem_inter.mp hq₀
  obtain ⟨w₁, hw₁, rfl⟩ := (hmem₁ _).mp hq₁
  obtain ⟨w₂, hw₂, hproj_w⟩ := (hmem₂ _).mp hq₂
  obtain ⟨g₀, hg₀, hgw⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hproj_w
  let σ₂' : Finset Γ.RightAngledCoxeterGroup := σ₂.image (fun x ↦ g₀ * x)
  have hσ₂' : σ₂' ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g₀ hσ₂
  have hw₁₂ : w₁ ∈ σ₁ ∩ σ₂' := Finset.mem_inter.mpr ⟨hw₁,
    Finset.mem_image.mpr ⟨w₂, hw₂, hgw⟩⟩
  refine ⟨σ₁ ∩ σ₂', Γ.inter_mem_davisCubes hσ₁ hσ₂' ⟨w₁, hw₁₂⟩, ?_⟩
  ext q
  simp only [Finset.mem_inter, hmem₁, hmem₂, Finset.mem_image]
  constructor
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hqx⟩⟩
    obtain ⟨g₁, hg₁, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hqx
    let h : Γ.RightAngledCoxeterGroup := w₁⁻¹ * (g₁ * g₀⁻¹) * w₁
    have hhΛ : h ∈ Λ := hnorm.conj_mem' _ (Subgroup.mul_mem _ hg₁ (Subgroup.inv_mem _ hg₀)) w₁
    have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ 2 * Nat.card V := by
      have hx₂' : g₀ * x₂ ∈ σ₂' := Finset.mem_image.mpr ⟨x₂, hx₂, rfl⟩
      have hw₁' : w₁ ∈ σ₂' := (Finset.mem_inter.mp hw₁₂).2
      have heq : h = (w₁⁻¹ * x₁) * (w₁⁻¹ * (g₀ * x₂))⁻¹ := by
        simp only [h, ← hgx]; group
      rw [heq]
      have h1 := Γ.length_inv_mul_le_of_mem_davisCube hσ₂' hw₁' hx₂'
      have h2 := Γ.length_inv_mul_le_of_mem_davisCube hσ₁ hw₁ hx₁
      have h3 : Γ.rightAngledCoxeterSystem.length ((w₁⁻¹ * (g₀ * x₂))⁻¹) =
          Γ.rightAngledCoxeterSystem.length (w₁⁻¹ * (g₀ * x₂)) :=
        Γ.rightAngledCoxeterSystem.length_inv _
      exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
    have hh1 : h = 1 := by
      by_contra hne
      have := hr h hhΛ hne
      omega
    have hg_eq : g₁ = g₀ := by
      have : g₁ * g₀⁻¹ = 1 := by
        calc g₁ * g₀⁻¹ = w₁ * h * w₁⁻¹ := by simp only [h]; group
          _ = 1 := by rw [hh1]; group
      exact mul_inv_eq_one.mp this
    refine ⟨x₁, ⟨hx₁, Finset.mem_image.mpr ⟨x₂, hx₂, ?_⟩⟩, rfl⟩
    rw [← hgx, hg_eq]
  · rintro ⟨x, ⟨hx₁, hx₂'⟩, rfl⟩
    obtain ⟨y, hy₂, hxy⟩ := Finset.mem_image.mp hx₂'
    refine ⟨⟨x, hx₁, rfl⟩, ⟨y, hy₂, ?_⟩⟩
    rw [← hxy, Γ.davisQuotientProj_mul_mem Λ hg₀]

/-- Every quotient cube `τ` arising from a Davis cube `σ ∈ Γ.davisCubes` (when `Λ` is
torsion-free) is in canonical bijection with `S → Bool` for some clique `S` of `Γ`. -/
def davisQuotientCubeEquivBool {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (htf : IsMulTorsionFree Λ) {τ : Finset (Γ.DavisQuotientVertex Λ)}
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    (hτeq : τ = by classical exact σ.image (Γ.davisQuotientProj Λ))
    {w : Γ.RightAngledCoxeterGroup} {S : Finset V} (hS : Γ.IsClique (S : Set V))
    (hσeq : (σ : Set Γ.RightAngledCoxeterGroup) =
      (w * ·) '' (Γ.rightAngledCoxeterSystem.parabolic (S : Set V) : Set _)) :
    τ ≃ (S → Bool) := by
  classical
  subst hτeq
  let e_proj : σ ≃ σ.image (Γ.davisQuotientProj Λ) :=
    { toFun := fun x ↦ ⟨Γ.davisQuotientProj Λ x.val, Finset.mem_image_of_mem _ x.property⟩
      invFun := fun q ↦
        let h := Finset.mem_image.mp q.property
        ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact Γ.injOn_davisQuotientProj_davisCube htf hσ
          (Finset.mem_image.mp (Finset.mem_image_of_mem
              (Γ.davisQuotientProj Λ) x.property)).choose_spec.1
          x.property
          (Finset.mem_image.mp (Finset.mem_image_of_mem
              (Γ.davisQuotientProj Λ) x.property)).choose_spec.2
      right_inv := fun q ↦ by
        apply Subtype.ext
        exact (Finset.mem_image.mp q.property).choose_spec.2 }
  exact e_proj.symm.trans (Γ.davisCubeBoolEquiv hS hσeq)

/-- Under `Λ` normal, torsion-free, and avoiding nontrivial elements of length `≤ 2 * Nat.card V`,
the face poset `{τ' ∈ Γ.davisQuotientCubes Λ | τ' ⊆ τ}` of a quotient cube `τ = proj(σ)` is
order-isomorphic to the face poset `{σ' ∈ Γ.davisCubes | σ' ⊆ σ}` of `σ`. -/
def davisQuotientCubeFaceEquiv [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes) :
    {σ' : Finset Γ.RightAngledCoxeterGroup // σ' ∈ Γ.davisCubes ∧ σ' ⊆ σ} ≃o
      {τ' : Finset (Γ.DavisQuotientVertex Λ) //
        τ' ∈ Γ.davisQuotientCubes Λ ∧
          τ' ⊆ by classical exact σ.image (Γ.davisQuotientProj Λ)} := by
  classical
  have hinj_on : ∀ σ₁ σ₂ : Finset Γ.RightAngledCoxeterGroup, σ₁ ⊆ σ → σ₂ ⊆ σ →
      σ₁.image (Γ.davisQuotientProj Λ) ⊆ σ₂.image (Γ.davisQuotientProj Λ) → σ₁ ⊆ σ₂ := by
    intro σ₁ σ₂ h₁ h₂ hsub x hx₁
    obtain ⟨y, hy₂, hxy⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx₁))
    have heq := Γ.injOn_davisQuotientProj_davisCube htf hσ (h₁ hx₁) (h₂ hy₂) hxy.symm
    exact heq ▸ hy₂
  have hex_lift : ∀ {τ' : Finset (Γ.DavisQuotientVertex Λ)},
      τ' ∈ Γ.davisQuotientCubes Λ → τ' ⊆ σ.image (Γ.davisQuotientProj Λ) →
      ∃ σ' ∈ Γ.davisCubes, σ' ⊆ σ ∧ σ'.image (Γ.davisQuotientProj Λ) = τ' := by
    intro τ' hτ' hsub
    obtain ⟨σ₀, hσ₀, rfl⟩ := hτ'
    obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr hσ₀ hσ hsub
    let σ' := σ₀.image (fun x ↦ (g : Γ.RightAngledCoxeterGroup) * x)
    exact ⟨σ', Γ.image_mul_mem_davisCubes g hσ₀, hgsub, Γ.image_proj_image_mul hg σ₀⟩
  exact
    { toFun := fun σ' ↦ ⟨σ'.val.image (Γ.davisQuotientProj Λ),
        ⟨σ'.val, σ'.property.1, rfl⟩, Finset.image_subset_image σ'.property.2⟩
      invFun := fun τ' ↦
        let h := hex_lift τ'.property.1 τ'.property.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
      left_inv := fun σ' ↦ Subtype.ext (by
        let h := hex_lift ⟨σ'.val, σ'.property.1, rfl⟩ (Finset.image_subset_image σ'.property.2)
        exact Finset.Subset.antisymm
          (hinj_on _ _ h.choose_spec.2.1 σ'.property.2 h.choose_spec.2.2.subset)
          (hinj_on _ _ σ'.property.2 h.choose_spec.2.1 h.choose_spec.2.2.symm.subset))
      right_inv := fun τ' ↦ Subtype.ext (hex_lift τ'.property.1 τ'.property.2).choose_spec.2.2
      map_rel_iff' := fun {σ₁ σ₂} ↦
        ⟨fun h ↦ hinj_on _ _ σ₁.property.2 σ₂.property.2 h, Finset.image_subset_image⟩ }

/-- **Vertex link in `D_Γ / Λ`**: when `Λ` is normal, torsion-free, and avoids nontrivial elements
of length `≤ 2 * Nat.card V`, the link poset `{τ ∈ Γ.davisQuotientCubes Λ | {proj w} ⊂ τ}` is
order-isomorphic to `{S : Finset V // S ∈ Γ.cliqueComplex}`. -/
def davisQuotientVertexLinkOrderIso [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (w : Γ.RightAngledCoxeterGroup) :
    {τ : Finset (Γ.DavisQuotientVertex Λ) //
      τ ∈ Γ.davisQuotientCubes Λ ∧ {Γ.davisQuotientProj Λ w} ⊂ τ} ≃o
      {S : Finset V // S ∈ Γ.cliqueComplex} := by
  classical
  have hlhs : ∀ τ : {τ : Finset (Γ.DavisQuotientVertex Λ) //
      τ ∈ Γ.davisQuotientCubes Λ ∧ {Γ.davisQuotientProj Λ w} ⊂ τ},
      ∃ σ ∈ Γ.davisCubes, {w} ⊂ σ ∧ σ.image (Γ.davisQuotientProj Λ) = τ.val := by
    intro τ
    obtain ⟨σ₀, hσ₀, hτeq⟩ := τ.property.1
    have hsub : ({w} : Finset _).image (Γ.davisQuotientProj Λ) ⊆ σ₀.image (Γ.davisQuotientProj Λ) :=
      by rw [Finset.image_singleton, ← hτeq]; exact τ.property.2.subset
    obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
      (Γ.singleton_mem_davisCubes w) hσ₀ hsub
    have hgw : g * w ∈ σ₀ := hgsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self w))
    let σ := σ₀.image (fun x ↦ (g⁻¹ : Γ.RightAngledCoxeterGroup) * x)
    have hσ : σ ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g⁻¹ hσ₀
    have him : σ.image (Γ.davisQuotientProj Λ) = τ.val := by
      rw [hτeq]
      exact Γ.image_proj_image_mul (Subgroup.inv_mem _ hg) σ₀
    have hwσ : w ∈ σ := Finset.mem_image.mpr ⟨g * w, hgw, by group⟩
    have hss : {w} ⊂ σ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.singleton_subset_iff.mpr hwσ, fun heq ↦ by
        apply τ.property.2.ne
        rw [← him, ← heq, Finset.image_singleton]⟩
    exact ⟨σ, hσ, hss, him⟩
  have hlink : {τ : Finset (Γ.DavisQuotientVertex Λ) //
        τ ∈ Γ.davisQuotientCubes Λ ∧ {Γ.davisQuotientProj Λ w} ⊂ τ} ≃o
      {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes ∧ {w} ⊂ σ} :=
    { toFun := fun τ ↦ let h := hlhs τ; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
      invFun := fun σ ↦ ⟨σ.val.image (Γ.davisQuotientProj Λ), ⟨σ.val, σ.property.1, rfl⟩, by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _
            (σ.property.2.subset (Finset.mem_singleton_self w))), fun heq ↦ ?_⟩
        apply σ.property.2.ne
        ext x
        rw [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · rw [hx]; exact σ.property.2.subset (Finset.mem_singleton_self w)
        · have him : Γ.davisQuotientProj Λ x ∈ ({Γ.davisQuotientProj Λ w} : Finset _) := by
            rw [heq]; exact Finset.mem_image_of_mem _ hx
          rw [Finset.mem_singleton] at him
          exact Γ.injOn_davisQuotientProj_davisCube htf σ.property.1 hx
            (σ.property.2.subset (Finset.mem_singleton_self w)) him⟩
      left_inv := fun τ ↦ Subtype.ext (hlhs τ).choose_spec.2.2
      right_inv := fun σ ↦ Subtype.ext (by
        let τ₀ : {τ : Finset (Γ.DavisQuotientVertex Λ) //
            τ ∈ Γ.davisQuotientCubes Λ ∧ {Γ.davisQuotientProj Λ w} ⊂ τ} :=
          ⟨σ.val.image (Γ.davisQuotientProj Λ), ⟨σ.val, σ.property.1, rfl⟩, by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _
                (σ.property.2.subset (Finset.mem_singleton_self w))), fun heq ↦ ?_⟩
            apply σ.property.2.ne
            ext x
            rw [Finset.mem_singleton]
            refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
            · rw [hx]; exact σ.property.2.subset (Finset.mem_singleton_self w)
            · have him : Γ.davisQuotientProj Λ x ∈ ({Γ.davisQuotientProj Λ w} : Finset _) := by
                rw [heq]; exact Finset.mem_image_of_mem _ hx
              rw [Finset.mem_singleton] at him
              exact Γ.injOn_davisQuotientProj_davisCube htf σ.property.1 hx
                (σ.property.2.subset (Finset.mem_singleton_self w)) him⟩
        let h := hlhs τ₀
        have hw1 : w ∈ h.choose := h.choose_spec.2.1.subset (Finset.mem_singleton_self w)
        have hw2 : w ∈ σ.val := σ.property.2.subset (Finset.mem_singleton_self w)
        have heq1 : h.choose.image (Γ.davisQuotientProj Λ) ⊆ σ.val.image (Γ.davisQuotientProj Λ) :=
          h.choose_spec.2.2.subset
        have heq2 : σ.val.image (Γ.davisQuotientProj Λ) ⊆ h.choose.image (Γ.davisQuotientProj Λ) :=
          h.choose_spec.2.2.symm.subset
        obtain ⟨g₁, hg₁, hg₁sub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
          h.choose_spec.1 σ.property.1 heq1
        obtain ⟨g₂, hg₂, hg₂sub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
          σ.property.1 h.choose_spec.1 heq2
        have hg₁_1 : g₁ = 1 := by
          have := Γ.injOn_davisQuotientProj_davisCube htf σ.property.1
            (hg₁sub (Finset.mem_image_of_mem _ hw1)) hw2 (Γ.davisQuotientProj_mul_mem Λ hg₁ w)
          exact mul_right_cancel (this.trans (one_mul w).symm)
        have hg₂_1 : g₂ = 1 := by
          have := Γ.injOn_davisQuotientProj_davisCube htf h.choose_spec.1
            (hg₂sub (Finset.mem_image_of_mem _ hw2)) hw1 (Γ.davisQuotientProj_mul_mem Λ hg₂ w)
          exact mul_right_cancel (this.trans (one_mul w).symm)
        refine Finset.Subset.antisymm ?_ ?_
        · intro x hx
          simpa [hg₁_1] using hg₁sub (Finset.mem_image_of_mem _ hx)
        · intro x hx
          simpa [hg₂_1] using hg₂sub (Finset.mem_image_of_mem _ hx))
      map_rel_iff' := fun {τ₁ τ₂} ↦ by
        let h₁ := hlhs τ₁
        let h₂ := hlhs τ₂
        change h₁.choose ⊆ h₂.choose ↔ τ₁.val ⊆ τ₂.val
        refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_⟩
        · rw [← h₁.choose_spec.2.2, ← h₂.choose_spec.2.2]
          exact Finset.image_subset_image hsub
        · have hsub' : h₁.choose.image (Γ.davisQuotientProj Λ) ⊆
              h₂.choose.image (Γ.davisQuotientProj Λ) := by
            rwa [h₁.choose_spec.2.2, h₂.choose_spec.2.2]
          obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr
            h₁.choose_spec.1 h₂.choose_spec.1 hsub'
          have hw1 : w ∈ h₁.choose := h₁.choose_spec.2.1.subset (Finset.mem_singleton_self w)
          have hw2 : w ∈ h₂.choose := h₂.choose_spec.2.1.subset (Finset.mem_singleton_self w)
          have hg1 : g = 1 := by
            have := Γ.injOn_davisQuotientProj_davisCube htf h₂.choose_spec.1
              (hgsub (Finset.mem_image_of_mem _ hw1)) hw2 (Γ.davisQuotientProj_mul_mem Λ hg w)
            exact mul_right_cancel (this.trans (one_mul w).symm)
          intro x hx
          simpa [hg1] using hgsub (Finset.mem_image_of_mem _ hx) }
  exact hlink.trans (Γ.davisVertexLinkOrderIso w)

/-- Cubical `2`-neighborhood of a vertex `q₀` in `D_Γ / Λ`: cubes contained in some cube `τ₂`
meeting a cube `τ₁ ∋ q₀`. -/
@[expose] def davisQuotientTwoNeighborhood (Λ : Subgroup Γ.RightAngledCoxeterGroup)
    (q₀ : Γ.DavisQuotientVertex Λ) : Set (Finset (Γ.DavisQuotientVertex Λ)) :=
  {τ | τ ∈ Γ.davisQuotientCubes Λ ∧ ∃ τ₁ ∈ Γ.davisQuotientCubes Λ,
    ∃ τ₂ ∈ Γ.davisQuotientCubes Λ, q₀ ∈ τ₁ ∧ (∃ v, v ∈ τ₁ ∧ v ∈ τ₂) ∧ τ ⊆ τ₂}

private lemma length_inv_mul_le_two_card_of_mem_davisTwoNeighborhood [Finite V]
    {w₀ : Γ.RightAngledCoxeterGroup} {σ : Finset Γ.RightAngledCoxeterGroup}
    (hσ : σ ∈ Γ.davisTwoNeighborhood w₀) {x : Γ.RightAngledCoxeterGroup} (hx : x ∈ σ) :
    Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) ≤ 2 * Nat.card V := by
  obtain ⟨_, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨v, hv₁, hv₂⟩, hστ₂⟩ := hσ
  have h1 := Γ.length_inv_mul_le_of_mem_davisCube hτ₁ hw₀ hv₁
  have h2 := Γ.length_inv_mul_le_of_mem_davisCube hτ₂ hv₂ (hστ₂ hx)
  have heq : w₀⁻¹ * x = (w₀⁻¹ * v) * (v⁻¹ * x) := by group
  rw [heq]
  exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)

/-- **Local `2`-ball lifting**: if `Λ` is normal, torsion-free, and avoids nontrivial elements of
length `≤ 4 * Nat.card V`, then `Γ.davisQuotientProj Λ` restricts to an order isomorphism from the
cubical `2`-neighborhood of `w₀` in `D_Γ` to the cubical `2`-neighborhood of `proj w₀` in `D_Γ / Λ`.
-/
def davisQuotientTwoBallIso [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 4 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (w₀ : Γ.RightAngledCoxeterGroup) :
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisTwoNeighborhood w₀} ≃o
      {τ : Finset (Γ.DavisQuotientVertex Λ) //
        τ ∈ Γ.davisQuotientTwoNeighborhood Λ (Γ.davisQuotientProj Λ w₀)} := by
  classical
  have hr2 : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt (by omega) (hr g hg hg1)
  have hinj_two : ∀ {σ₁ σ₂ : Finset Γ.RightAngledCoxeterGroup},
      σ₁ ∈ Γ.davisTwoNeighborhood w₀ → σ₂ ∈ Γ.davisTwoNeighborhood w₀ →
      ∀ x ∈ σ₁, ∀ y ∈ σ₂, Γ.davisQuotientProj Λ x = Γ.davisQuotientProj Λ y → x = y := by
    intro σ₁ σ₂ h₁ h₂ x hx y hy hxy
    obtain ⟨g, hg, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hxy
    let h : Γ.RightAngledCoxeterGroup := w₀⁻¹ * g * w₀
    have hhΛ : h ∈ Λ := hnorm.conj_mem' _ hg w₀
    have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ 4 * Nat.card V := by
      have heq : h = (w₀⁻¹ * y) * (w₀⁻¹ * x)⁻¹ := by
        simp only [h, ← hgx]; group
      rw [heq]
      have h1 := Γ.length_inv_mul_le_two_card_of_mem_davisTwoNeighborhood h₂ hy
      have h2 := Γ.length_inv_mul_le_two_card_of_mem_davisTwoNeighborhood h₁ hx
      have h3 : Γ.rightAngledCoxeterSystem.length ((w₀⁻¹ * x)⁻¹) =
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) :=
        Γ.rightAngledCoxeterSystem.length_inv _
      exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
    have hh1 : h = 1 := by
      by_contra hne
      have := hr h hhΛ hne
      omega
    have hg1 : g = 1 := by
      calc g = w₀ * h * w₀⁻¹ := by simp only [h]; group
        _ = 1 := by rw [hh1]; group
    rw [← hgx, hg1, one_mul]
  have him_sub : ∀ {σ₁ σ₂ : Finset Γ.RightAngledCoxeterGroup},
      σ₁ ∈ Γ.davisTwoNeighborhood w₀ → σ₂ ∈ Γ.davisTwoNeighborhood w₀ →
      σ₁.image (Γ.davisQuotientProj Λ) ⊆ σ₂.image (Γ.davisQuotientProj Λ) → σ₁ ⊆ σ₂ := by
    intro σ₁ σ₂ h₁ h₂ hsub x hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx))
    rwa [hinj_two h₁ h₂ x hx y hy hxy.symm]
  have hmem_img : ∀ {σ : Finset Γ.RightAngledCoxeterGroup},
      σ ∈ Γ.davisTwoNeighborhood w₀ →
      σ.image (Γ.davisQuotientProj Λ) ∈
        Γ.davisQuotientTwoNeighborhood Λ (Γ.davisQuotientProj Λ w₀) := by
    rintro σ ⟨hσ, τ₁, hτ₁, τ₂, hτ₂, hw₀, ⟨v, hv₁, hv₂⟩, hστ₂⟩
    refine ⟨⟨σ, hσ, rfl⟩, τ₁.image (Γ.davisQuotientProj Λ), ⟨τ₁, hτ₁, rfl⟩,
      τ₂.image (Γ.davisQuotientProj Λ), ⟨τ₂, hτ₂, rfl⟩,
      Finset.mem_image_of_mem _ hw₀,
      ⟨Γ.davisQuotientProj Λ v, Finset.mem_image_of_mem _ hv₁, Finset.mem_image_of_mem _ hv₂⟩,
      Finset.image_subset_image hστ₂⟩
  have h_lift : ∀ {τ : Finset (Γ.DavisQuotientVertex Λ)},
      τ ∈ Γ.davisQuotientTwoNeighborhood Λ (Γ.davisQuotientProj Λ w₀) →
      ∃ σ ∈ Γ.davisTwoNeighborhood w₀, σ.image (Γ.davisQuotientProj Λ) = τ := by
    rintro τ ⟨⟨σ₀, hσ₀, rfl⟩, _, ⟨τ₁₀, hτ₁₀, rfl⟩, _, ⟨τ₂₀, hτ₂₀, rfl⟩, hq₀, ⟨qv, hqv₁, hqv₂⟩, hsub⟩
    obtain ⟨g₁, hg₁, hg₁mem⟩ := by
      have hsub1 : ({w₀} : Finset _).image (Γ.davisQuotientProj Λ) ⊆
          τ₁₀.image (Γ.davisQuotientProj Λ) := by
        rw [Finset.image_singleton]
        exact Finset.singleton_subset_iff.mpr hq₀
      exact Γ.exists_smul_subset_of_image_subset hnorm hr2
        (Γ.singleton_mem_davisCubes w₀) hτ₁₀ hsub1
    let τ₁ : Finset Γ.RightAngledCoxeterGroup := τ₁₀.image (fun x ↦ g₁⁻¹ * x)
    have hτ₁ : τ₁ ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g₁⁻¹ hτ₁₀
    have hw₀τ₁ : w₀ ∈ τ₁ := Finset.mem_image.mpr
      ⟨g₁ * w₀, hg₁mem (Finset.mem_image_of_mem _ (Finset.mem_singleton_self w₀)), by group⟩
    have hτ₁_img : τ₁.image (Γ.davisQuotientProj Λ) = τ₁₀.image (Γ.davisQuotientProj Λ) :=
      Γ.image_proj_image_mul (Subgroup.inv_mem _ hg₁) τ₁₀
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp (hτ₁_img ▸ hqv₁)
    obtain ⟨v₂₀, hv₂₀, hv₂₀eq⟩ := Finset.mem_image.mp hqv₂
    obtain ⟨g₂, hg₂, hgv⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hv₂₀eq
    let τ₂ : Finset Γ.RightAngledCoxeterGroup := τ₂₀.image (fun x ↦ g₂ * x)
    have hτ₂ : τ₂ ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g₂ hτ₂₀
    have hv₁τ₂ : v₁ ∈ τ₂ := Finset.mem_image.mpr ⟨v₂₀, hv₂₀, hgv⟩
    have hτ₂_img : τ₂.image (Γ.davisQuotientProj Λ) = τ₂₀.image (Γ.davisQuotientProj Λ) :=
      Γ.image_proj_image_mul hg₂ τ₂₀
    have hsub' : σ₀.image (Γ.davisQuotientProj Λ) ⊆ τ₂.image (Γ.davisQuotientProj Λ) := by
      rwa [hτ₂_img]
    obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr2 hσ₀ hτ₂ hsub'
    let σ : Finset Γ.RightAngledCoxeterGroup := σ₀.image (fun x ↦ g * x)
    exact ⟨σ, ⟨Γ.image_mul_mem_davisCubes g hσ₀, τ₁, hτ₁, τ₂, hτ₂, hw₀τ₁, ⟨v₁, hv₁, hv₁τ₂⟩, hgsub⟩,
      Γ.image_proj_image_mul hg σ₀⟩
  exact
    { toFun := fun σ ↦ ⟨σ.val.image (Γ.davisQuotientProj Λ), hmem_img σ.property⟩
      invFun := fun τ ↦ let h := h_lift τ.property; ⟨h.choose, h.choose_spec.1⟩
      left_inv := fun σ ↦ Subtype.ext (by
        let h := h_lift (hmem_img σ.property)
        exact Finset.Subset.antisymm
          (him_sub h.choose_spec.1 σ.property h.choose_spec.2.subset)
          (him_sub σ.property h.choose_spec.1 h.choose_spec.2.symm.subset))
      right_inv := fun τ ↦ Subtype.ext (h_lift τ.property).choose_spec.2
      map_rel_iff' := fun {σ₁ σ₂} ↦
        ⟨fun h ↦ him_sub σ₁.property σ₂.property h, Finset.image_subset_image⟩ }

end QuotientCubes


end SimpleGraph
