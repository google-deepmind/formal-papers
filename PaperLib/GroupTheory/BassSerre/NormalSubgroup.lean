module

public import PaperLib.GroupTheory.BassSerre.MinimalSubtree

import Mathlib.Data.Int.Associated

/-!
# Baumslag's Theorem on Finitely Generated Normal Subgroups of Free Products

This module establishes the Bass–Serre theory of finitely generated normal subgroups acting on
trees and proves **Baumslag's Theorem (1966)** for indexed (`Monoid.CoprodI`) and binary
(`Monoid.Coprod`) nontrivial free products, together with its non-abelian and infinite-quotient
corollaries:

1. **Subgroup restriction bridges**: restricting a `G`-tree `T` to `H ≤ G` preserves ellipticity,
   hyperbolicity, translation lengths, and minimal displacement sets; for a normal subgroup
   `N ⊴ G`, the hyperbolic core `(T.restrictSubgroup N).hyperbolicCore` is `G`-invariant.
2. **Normal subgroups on `G`-trees**: if `N ⊴ G` is finitely generated, non-elliptic on `T`, and
   every dart stabilizer of `T` in `G` is finite, then `N.FiniteIndex` (via cocompactness of the
   minimal `N`-subtree). In particular, on an edge-free `G`-tree with no global fixed vertex,
   every nontrivial finitely generated normal subgroup has finite index.
3. **Baumslag's Theorem (1966) and infinite-quotient corollaries**: in any indexed free product
   `Monoid.CoprodI G` with at least two nontrivial factors (and in particular in any binary free
   product `Monoid.Coprod G₀ G₁` of nontrivial groups), every nontrivial finitely generated normal
   subgroup has finite index. Consequently, such free products are non-commutative, no surjective
   homomorphism to an infinite group with nontrivial kernel has finitely generated kernel, and
   every surjective homomorphism to an infinite abelian group (in particular `Multiplicative ℤ`)
   has non-finitely-generated kernel.
4. **Concrete `[Nontrivial]` witnesses**: an explicit proper nontrivial finitely generated
   finite-index normal subgroup (the parity kernel) and an explicit nontrivial
   non-finitely-generated kernel (the folding homomorphism to `Multiplicative ℤ`) on
   `Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ)`.

## Main declarations

* `TauCeti.GTree.isElliptic_restrictSubgroup_iff`,
  `TauCeti.GTree.isHyperbolic_restrictSubgroup_iff`,
  `TauCeti.GTree.translationLength_restrictSubgroup`,
  `TauCeti.GTree.minSet_restrictSubgroup`,
  `TauCeti.GTree.isEllipticSubgroup_top_restrictSubgroup_iff`,
  `TauCeti.GTree.smul_mem_hyperbolicCore_restrictSubgroup`.
* `TauCeti.GTree.not_isEllipticSubgroup_of_normal_ne_bot`,
  `TauCeti.GTree.finiteIndex_of_normal_fg_not_isEllipticSubgroup`,
  `TauCeti.GTree.finiteIndex_of_normal_fg_of_stabilizer_dart_eq_bot`.
* `Monoid.CoprodI.not_isEllipticSubgroup_top_bassSerreGTree`,
  `Monoid.CoprodI.finiteIndex_of_normal_fg`,
  `Monoid.CoprodI.not_isMulCommutative`,
  `Monoid.CoprodI.not_fg_ker_of_surjective_infinite`,
  `Monoid.CoprodI.not_fg_ker_of_surjective_commGroup`,
  `Monoid.CoprodI.not_fg_ker_of_surjective_int`.
* `Monoid.Coprod.finiteIndex_of_normal_fg`,
  `Monoid.Coprod.not_isMulCommutative`,
  `Monoid.Coprod.not_fg_ker_of_surjective_infinite`,
  `Monoid.Coprod.not_fg_ker_of_surjective_commGroup`,
  `Monoid.Coprod.not_fg_ker_of_surjective_int`.
* `Monoid.Coprod.exists_nontrivial_normal_fg_finiteIndex_coprod_int`,
  `Monoid.Coprod.exists_nontrivial_normal_not_fg_ker_fold_int`.

## References

* Montserrat Casals-Ruiz, Ilya Kazachkov, Mallika Roy, *Presentation of kernels of rational
  characters of right‐angled Artin groups*, arXiv:2409.06315 (2024) (source licensed under CC BY
  4.0).
-/

public section

universe u v w x

namespace TauCeti.GTree
open SerreGraph _root_.MulAction

/-! ### Subgroup restriction bridges for translation axes -/

section RestrictSubgroupAPI
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- An element of `H ≤ G` is elliptic on `T.restrictSubgroup H` iff its ambient image is elliptic
on `T`. -/
@[simp, grind =] theorem isElliptic_restrictSubgroup_iff (H : Subgroup G) (h : H) :
    (T.restrictSubgroup H).IsElliptic h ↔ T.IsElliptic (h : G) := by
  rw [isElliptic_iff, isElliptic_iff]; rfl

/-- An element of `H ≤ G` is hyperbolic on `T.restrictSubgroup H` iff its ambient image is
hyperbolic on `T`. -/
@[simp, grind =] theorem isHyperbolic_restrictSubgroup_iff (H : Subgroup G) (h : H) :
    (T.restrictSubgroup H).IsHyperbolic h ↔ T.IsHyperbolic (h : G) := by
  rw [isHyperbolic_iff, isHyperbolic_iff]; rfl

/-- The translation length of `h : H` on `T.restrictSubgroup H` equals that of `(h : G)` on `T`. -/
@[simp, grind =] theorem translationLength_restrictSubgroup (H : Subgroup G) (h : H) :
    (T.restrictSubgroup H).translationLength h = T.translationLength (h : G) := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := T.exists_dist_eq_translationLength (h : G)
    exact ((T.restrictSubgroup H).translationLength_le h v).trans hv.le
  · obtain ⟨v, hv⟩ := (T.restrictSubgroup H).exists_dist_eq_translationLength h
    exact (T.translationLength_le (h : G) v).trans hv.le

/-- The minimal displacement set of `h : H` on `T.restrictSubgroup H` coincides with
`T.minSet (h : G)`. -/
@[simp, grind =] theorem minSet_restrictSubgroup (H : Subgroup G) (h : H) :
    (T.restrictSubgroup H).minSet h = T.minSet (h : G) :=
  Set.ext fun (v : T.V) ↦
    (mem_minSet_iff (T := T.restrictSubgroup H) (v := v)).trans <|
      (by rw [T.translationLength_restrictSubgroup H h]; rfl :
        (T.restrictSubgroup H).dist v (h • (v : (T.restrictSubgroup H).V)) =
            (T.restrictSubgroup H).translationLength h ↔
          T.dist v ((h : G) • v) = T.translationLength (h : G)).trans
      (mem_minSet_iff (T := T) (v := v)).symm

/-- The top subgroup of `H` is elliptic on `T.restrictSubgroup H` iff `H` is elliptic on `T`. -/
@[simp, grind =] theorem isEllipticSubgroup_top_restrictSubgroup_iff (H : Subgroup G) :
    (T.restrictSubgroup H).IsEllipticSubgroup ⊤ ↔ T.IsEllipticSubgroup H := by
  simp only [isEllipticSubgroup_iff_forall, Subgroup.mem_top, true_implies, Subtype.forall]
  rfl

/-- For a normal subgroup `N ⊴ G`, the hyperbolic core of `T.restrictSubgroup N` is
`G`-invariant. -/
theorem smul_mem_hyperbolicCore_restrictSubgroup (N : Subgroup G) [N.Normal] (g : G) {v : T.V}
    (hv : v ∈ (T.restrictSubgroup N).hyperbolicCore) :
    g • v ∈ (T.restrictSubgroup N).hyperbolicCore := by
  rcases mem_hyperbolicCore_iff.mp hv with ⟨n, hn_hyp, hv_min⟩
  let m : N := ⟨g * (n : G) * g⁻¹, ‹N.Normal›.conj_mem n.val n.property g⟩
  refine mem_hyperbolicCore_iff.mpr ⟨m, ?_, ?_⟩
  · rw [T.isHyperbolic_restrictSubgroup_iff] at hn_hyp ⊢
    exact isHyperbolic_conj_iff.mpr hn_hyp
  · rw [T.minSet_restrictSubgroup] at hv_min ⊢
    change g • v ∈ T.minSet (g * (n : G) * g⁻¹)
    rw [T.minSet_conj]
    exact Set.mem_smul_set.mpr ⟨v, hv_min, rfl⟩

end RestrictSubgroupAPI

/-! ### Finite-index theorem for finitely generated normal subgroups on `G`-trees -/

section NormalSubgroup
variable {G : Type w} [Group G] (T : GTree.{u, v} G)

/-- On an edge-free `G`-tree with no global fixed vertex, no nontrivial normal subgroup `N ⊴ G`
can fix a vertex. -/
theorem not_isEllipticSubgroup_of_normal_ne_bot (hG : ¬ T.IsEllipticSubgroup ⊤)
    (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : ¬ T.IsEllipticSubgroup N := by
  intro hEll
  obtain ⟨v, hv⟩ := isEllipticSubgroup_iff_nonempty_fixedPoints.mp hEll
  have hg_exists : ∃ g : G, g • v ≠ v := by
    by_contra hall
    push Not at hall
    exact hG (isEllipticSubgroup_iff_forall.mpr ⟨v, fun g _ ↦ hall g⟩)
  obtain ⟨g, hgv⟩ := hg_exists
  have hgv_fix : g • v ∈ fixedPoints N T.V := T.smul_mem_fixedPoints_normal N g hv
  have hne_darts : Path.darts T.toSerreGraph (T.isTree.reducedPath v (g • v)) ≠ [] := fun hnil ↦
    hgv (Path.eq_of_darts_eq_nil T.toSerreGraph (T.isTree.reducedPath v (g • v)) hnil).symm
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne_darts
  apply hN
  refine eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr ?_
  have hn_v : T.action n • v = v := hv ⟨n, hn⟩
  have hn_gv : T.action n • (g • v) = g • v := hgv_fix ⟨n, hn⟩
  have hn_e : n • e = e := Aut.smul_eq_of_mem_darts T.isTree.isAcyclic (T.action n) hn_v hn_gv
    (T.isTree.reducedPath_isReduced v (g • v)) he
  have hmem : n ∈ MulAction.stabilizer G e := mem_stabilizer_iff.mpr hn_e
  rwa [htriv e, Subgroup.mem_bot] at hmem

/-- **Bass–Serre Finite-Index Theorem for Normal Subgroups**: if a finitely generated normal
subgroup `N ⊴ G` fixes no vertex of a `G`-tree `T` with finite dart stabilizers, then
`N.FiniteIndex`. -/
theorem finiteIndex_of_normal_fg_not_isEllipticSubgroup (N : Subgroup G) [N.Normal] [Group.FG N]
    (hnot : ¬ T.IsEllipticSubgroup N) (hfin : ∀ e : T.E, Finite (MulAction.stabilizer G e)) :
    N.FiniteIndex := by
  classical
  let T_N := T.restrictSubgroup N
  have hnot_top : ¬ T_N.IsEllipticSubgroup ⊤ := fun h ↦
    hnot ((T.isEllipticSubgroup_top_restrictSubgroup_iff N).mp h)
  have hhyp : ∃ n : N, T_N.IsHyperbolic n := T_N.exists_isHyperbolic_of_fg hnot_top
  let S : Set T.V := T_N.hyperbolicCore
  have hS_inv : ∀ g : G, ∀ v ∈ S, g • v ∈ S :=
    fun g _ hv ↦ T.smul_mem_hyperbolicCore_restrictSubgroup N g hv
  have hS_conv : T.IsConvex S := T_N.isConvex_hyperbolicCore
  let M : GTree.{u, v} N := (PaperLib.GroupTheory.BassSerre.minimalSubtree T_N) hhyp
  have hfinE : Finite (M.toSerreGraph.quotientGraph N).E :=
    (T_N.minimalSubtree_isMinimal hhyp).finite_quotientGraph_E
  obtain ⟨n₀, hn₀⟩ := hhyp
  obtain ⟨v₀', hv₀_min⟩ := T_N.minSet_nonempty n₀
  let v₀ : T.V := v₀'
  have hv₀ : v₀ ∈ S := hn₀.minSet_subset_hyperbolicCore hv₀_min
  have hnv₀ : (n₀ : G) • v₀ ∈ S :=
    hn₀.minSet_subset_hyperbolicCore (T_N.g_smul_mem_minSet_iff.mpr hv₀_min)
  have hne_v : (n₀ : G) • v₀ ≠ v₀ := isHyperbolic_iff.mp hn₀ v₀'
  have hne_darts : Path.darts T.toSerreGraph (T.isTree.reducedPath v₀ ((n₀ : G) • v₀)) ≠ [] :=
    fun hnil ↦ hne_v (Path.eq_of_darts_eq_nil T.toSerreGraph _ hnil).symm
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne_darts
  have he₀_src : T.src e₀ ∈ S := isConvex_iff.mp hS_conv v₀ hv₀ ((n₀ : G) • v₀) hnv₀ _
    (T.isTree.reducedPath_isReduced v₀ ((n₀ : G) • v₀)) e₀ he₀
  have he₀_tgt : T.tgt e₀ ∈ S := hS_conv.tgt_mem hv₀ hnv₀
    (T.isTree.reducedPath_isReduced v₀ ((n₀ : G) • v₀)) he₀
  let actE : G → M.E := fun g ↦
    ⟨g • e₀, by
      change T.src (g • e₀) ∈ S ∧ T.tgt (g • e₀) ∈ S
      rw [T.src_smul, T.tgt_smul]
      exact ⟨hS_inv g _ he₀_src, hS_inv g _ he₀_tgt⟩⟩
  let ψ₀ : G → (M.toSerreGraph.quotientGraph N).E :=
    fun g ↦ (M.toSerreGraph.quotientHom N).mapE (actE g)
  have hψ_wd : ∀ g₁ g₂ : G, QuotientGroup.leftRel N g₁ g₂ → ψ₀ g₁ = ψ₀ g₂ := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have hconj : g₂ * g₁⁻¹ ∈ N := by
      have h := ‹N.Normal›.conj_mem (g₁⁻¹ * g₂) hrel g₁
      simpa [mul_assoc] using h
    refine (M.toSerreGraph.quotientHom_mapE_eq_iff N).mpr ⟨⟨g₂ * g₁⁻¹, hconj⟩, Subtype.ext ?_⟩
    change (g₂ * g₁⁻¹) • (g₁ • e₀) = g₂ • e₀
    rw [← mul_smul, inv_mul_cancel_right]
  let ψ : G ⧸ N → (M.toSerreGraph.quotientGraph N).E := fun q ↦ Quotient.liftOn' q ψ₀ hψ_wd
  have hfiber : ∀ q : (M.toSerreGraph.quotientGraph N).E, Finite {x : G ⧸ N // ψ x = q} := by
    intro q
    by_cases hne : ∃ x : G ⧸ N, ψ x = q
    · obtain ⟨x₀, hx₀⟩ := hne
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective x₀
      have hsub : {x : G ⧸ N | ψ x = q} ⊆
          Set.range (fun s : MulAction.stabilizer G e₀ ↦ QuotientGroup.mk (g₀ * (s : G))) := by
        intro x hx
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        have heq : ψ₀ g = ψ₀ g₀ := hx.trans hx₀.symm
        obtain ⟨n, hn⟩ := (M.toSerreGraph.quotientHom_mapE_eq_iff N).mp heq
        have hval : (n : G) • (g • e₀) = g₀ • e₀ := congrArg Subtype.val hn
        have hs_mem : g₀⁻¹ * (n : G) * g ∈ MulAction.stabilizer G e₀ := by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, hval, inv_smul_smul]
        refine ⟨⟨g₀⁻¹ * (n : G) * g, hs_mem⟩, ?_⟩
        change QuotientGroup.mk (g₀ * (g₀⁻¹ * (n : G) * g)) = QuotientGroup.mk g
        have hmul : g₀ * (g₀⁻¹ * (n : G) * g) = (n : G) * g := by group
        rw [hmul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (n : G)).mpr n.property, one_mul]
      have : Finite (MulAction.stabilizer G e₀) := hfin e₀
      exact ((Set.finite_range _).subset hsub).to_subtype
    · push Not at hne
      have : IsEmpty {x : G ⧸ N // ψ x = q} := ⟨fun x ↦ hne x.val x.property⟩
      exact Finite.of_subsingleton
  have : Finite (G ⧸ N) := Finite.of_equiv _ (Equiv.sigmaFiberEquiv ψ)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- On an edge-free `G`-tree with no global fixed vertex, every nontrivial finitely generated
normal subgroup `N ⊴ G` has finite index. -/
theorem finiteIndex_of_normal_fg_of_stabilizer_dart_eq_bot (hG : ¬ T.IsEllipticSubgroup ⊤)
    (htriv : ∀ e : T.E, MulAction.stabilizer G e = ⊥)
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) [Group.FG N] : N.FiniteIndex :=
  T.finiteIndex_of_normal_fg_not_isEllipticSubgroup N
    (T.not_isEllipticSubgroup_of_normal_ne_bot hG htriv N hN)
    fun e ↦ by
      rw [htriv e]
      exact Finite.of_subsingleton

end NormalSubgroup
end TauCeti.GTree

/-! ### Baumslag's theorem for indexed free products (`Monoid.CoprodI`) -/

namespace Monoid.CoprodI
open TauCeti

section IndexedFreeProduct

private theorem of_not_mem_range_of_ne {I : Type u} {G : I → Type w} [∀ i, Group (G i)]
    {i j : I} (hji : j ≠ i) {x : G j} (hx : x ≠ 1) :
    CoprodI.of (M := G) (i := j) x ∉ (CoprodI.of (M := G) (i := i)).range := by
  classical
  rintro ⟨y, hy⟩
  let f : ∀ k : I, G k →* G j := fun k ↦
    if h : k = j then h ▸ MonoidHom.id (G k) else 1
  have hmap := congrArg (CoprodI.lift f) hy
  rw [CoprodI.lift_of, CoprodI.lift_of] at hmap
  have hfi : f i y = 1 := by simp [f, hji.symm]
  have hfj : f j x = x := by simp [f]
  exact hx (hfj.symm.trans (hmap.symm.trans hfi))

/-- If at least two factors `G i₀`, `G i₁` (`i₀ ≠ i₁`) are nontrivial, then `CoprodI G` fixes no
vertex of its canonical bipartite star Bass–Serre tree `bassSerreGTree G`. -/
theorem not_isEllipticSubgroup_top_bassSerreGTree {I : Type u} (G : I → Type w)
    [∀ i, Group (G i)] {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)] :
    ¬ (bassSerreGTree G).IsEllipticSubgroup ⊤ := by
  intro hEll
  obtain ⟨v, hv⟩ := GTree.isEllipticSubgroup_iff.mp hEll
  have htop : MulAction.stabilizer (CoprodI G) v = ⊤ := top_unique hv
  rcases stabilizer_bassSerreGTree_vertex_eq_bot_or_conj G v with hbot | ⟨i, c, hconj⟩
  · obtain ⟨x, hx⟩ := exists_ne (1 : G i₀)
    have hmem : CoprodI.of (M := G) (i := i₀) x ∈ MulAction.stabilizer (CoprodI G) v :=
      htop ▸ Subgroup.mem_top _
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hx (CoprodI.of_injective i₀ (hmem.trans (map_one _).symm))
  · have hex : ∃ j : I, j ≠ i ∧ ∃ x : G j, x ≠ 1 := by
      by_cases h0 : i₀ = i
      · subst h0
        exact ⟨i₁, hne.symm, exists_ne (1 : G i₁)⟩
      · exact ⟨i₀, h0, exists_ne (1 : G i₀)⟩
    obtain ⟨j, hji, x, hx⟩ := hex
    have hmem : c * CoprodI.of (M := G) (i := j) x * c⁻¹ ∈ MulAction.stabilizer (CoprodI G) v :=
      htop ▸ Subgroup.mem_top _
    rw [hconj, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] at hmem
    have hsimp : c⁻¹ * (c * CoprodI.of (M := G) (i := j) x * c⁻¹) * c =
        CoprodI.of (M := G) (i := j) x := by group
    rw [hsimp] at hmem
    exact of_not_mem_range_of_ne hji hx hmem

/-- **Baumslag's Theorem (1966) for Indexed Free Products**: if `CoprodI G` has at least two
nontrivial factors `G i₀`, `G i₁` (`i₀ ≠ i₁`), then every nontrivial finitely generated normal
subgroup `N ⊴ CoprodI G` has finite index. -/
theorem finiteIndex_of_normal_fg {I : Type u} {G : I → Type w} [∀ i, Group (G i)]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)]
    (N : Subgroup (CoprodI G)) [N.Normal] (hN : N ≠ ⊥) [Group.FG N] : N.FiniteIndex :=
  (bassSerreGTree G).finiteIndex_of_normal_fg_of_stabilizer_dart_eq_bot
    (not_isEllipticSubgroup_top_bassSerreGTree G hne)
    (stabilizer_bassSerreGTree_dart G) N hN

/-- An indexed free product of monoids with at least two nontrivial factors is not commutative. -/
theorem not_isMulCommutative {I : Type u} {G : I → Type w} [∀ i, Monoid (G i)]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)] :
    ¬ IsMulCommutative (CoprodI G) := by
  classical
  intro hcomm
  obtain ⟨a, ha⟩ := exists_ne (1 : G i₀)
  obtain ⟨b, hb⟩ := exists_ne (1 : G i₁)
  let w₁ : Word G :=
    Word.cons a (Word.cons b Word.empty (by simp [Word.fstIdx]) hb) (by simp [hne.symm]) ha
  let w₂ : Word G :=
    Word.cons b (Word.cons a Word.empty (by simp [Word.fstIdx]) ha) (by simp [hne]) hb
  have hprod : w₁.prod = w₂.prod := by
    simp only [w₁, w₂, Word.prod_cons, Word.prod_empty, mul_one]
    exact IsMulCommutative.is_comm.comm _ _
  have hw : w₁ = w₂ := Word.equiv.symm.injective hprod
  have hfst : w₁.fstIdx = w₂.fstIdx := congrArg Word.fstIdx hw
  simp only [w₁, w₂, Word.fstIdx_cons, Option.some.injEq] at hfst
  exact hne hfst

/-- No surjective homomorphism from a nontrivial indexed free product `CoprodI G` (with at least
two nontrivial factors) onto an infinite group `Q` with nontrivial kernel can have finitely
generated kernel. -/
theorem not_fg_ker_of_surjective_infinite {I : Type u} {G : I → Type w} [∀ i, Group (G i)]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)]
    {Q : Type x} [Group Q] [Infinite Q] (φ : CoprodI G →* Q)
    (hφ : Function.Surjective φ) (hker : φ.ker ≠ ⊥) : ¬ Group.FG φ.ker := by
  intro hfg
  have hfin : φ.ker.FiniteIndex := finiteIndex_of_normal_fg hne φ.ker hker
  have : Finite (CoprodI G ⧸ φ.ker) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite Q := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  exact not_finite Q

/-- Every surjective homomorphism from a nontrivial indexed free product `CoprodI G` (with at least
two nontrivial factors) onto an infinite commutative group has non-finitely-generated kernel. -/
theorem not_fg_ker_of_surjective_commGroup {I : Type u} {G : I → Type w} [∀ i, Group (G i)]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)]
    {Q : Type x} [CommGroup Q] [Infinite Q] (φ : CoprodI G →* Q)
    (hφ : Function.Surjective φ) : ¬ Group.FG φ.ker := by
  refine not_fg_ker_of_surjective_infinite hne φ hφ fun hbot ↦ ?_
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
  exact not_isMulCommutative (G := G) hne <| IsMulCommutative.of_comm fun a b ↦ hinj <| by
    rw [map_mul, map_mul, mul_comm]

/-- Every surjective homomorphism from a nontrivial indexed free product `CoprodI G` (with at least
two nontrivial factors) onto `Multiplicative ℤ` has non-finitely-generated kernel. -/
theorem not_fg_ker_of_surjective_int {I : Type u} {G : I → Type w} [∀ i, Group (G i)]
    {i₀ i₁ : I} (hne : i₀ ≠ i₁) [Nontrivial (G i₀)] [Nontrivial (G i₁)]
    (φ : CoprodI G →* Multiplicative ℤ) (hφ : Function.Surjective φ) : ¬ Group.FG φ.ker :=
  not_fg_ker_of_surjective_commGroup hne φ hφ

end IndexedFreeProduct
end Monoid.CoprodI

/-! ### Baumslag's theorem for binary free products (`Monoid.Coprod`) -/

namespace Monoid.Coprod

private def boolFamily (G₀ : Type u) (G₁ : Type v) : Bool → Type (max u v)
  | false => ULift.{v} G₀
  | true => ULift.{u} G₁

private def equivCoprodI {G₀ : Type u} {G₁ : Type v} [Monoid G₀] [Monoid G₁]
    (F : Bool → Type (max u v)) [∀ b, Monoid (F b)]
    (e₀ : G₀ ≃* F false) (e₁ : G₁ ≃* F true) : Coprod G₀ G₁ ≃* CoprodI F := by
  let toI : Coprod G₀ G₁ →* CoprodI F :=
    Coprod.lift
      ((CoprodI.of (M := F) (i := false)).comp e₀.toMonoidHom)
      ((CoprodI.of (M := F) (i := true)).comp e₁.toMonoidHom)
  let ofI : CoprodI F →* Coprod G₀ G₁ :=
    CoprodI.lift fun
      | false => Coprod.inl.comp e₀.symm.toMonoidHom
      | true => Coprod.inr.comp e₁.symm.toMonoidHom
  refine MonoidHom.toMulEquiv toI ofI ?_ ?_
  · apply Coprod.hom_ext
    · ext x; simp [toI, ofI]
    · ext x; simp [toI, ofI]
  · refine CoprodI.ext_hom _ _ fun b ↦ ?_
    cases b <;> (ext x; simp [toI, ofI])

section BinaryFreeProduct

/-- **Baumslag's Theorem (1966) for Binary Free Products**: if `G₀` and `G₁` are nontrivial groups,
then every nontrivial finitely generated normal subgroup `N ⊴ G₀ ∗ G₁` has finite index. -/
theorem finiteIndex_of_normal_fg {G₀ : Type u} {G₁ : Type v} [Group G₀] [Group G₁]
    [Nontrivial G₀] [Nontrivial G₁] (N : Subgroup (Coprod G₀ G₁)) [N.Normal] (hN : N ≠ ⊥)
    [Group.FG N] : N.FiniteIndex := by
  let _ : ∀ b, Group (boolFamily G₀ G₁ b) := fun
    | false => inferInstanceAs (Group (ULift.{v} G₀))
    | true => inferInstanceAs (Group (ULift.{u} G₁))
  let e : Coprod G₀ G₁ ≃* CoprodI (boolFamily G₀ G₁) :=
    equivCoprodI (boolFamily G₀ G₁) (MulEquiv.ulift : ULift.{v} G₀ ≃* G₀).symm
      (MulEquiv.ulift : ULift.{u} G₁ ≃* G₁).symm
  let N' : Subgroup (CoprodI (boolFamily G₀ G₁)) := N.map e.toMonoidHom
  have hN'_norm : N'.Normal := Subgroup.Normal.map ‹N.Normal› e.toMonoidHom e.surjective
  have hN'_ne : N' ≠ ⊥ := fun hbot ↦ hN <| eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr <| by
    have hmem : e x ∈ N' := Subgroup.mem_map_of_mem e.toMonoidHom hx
    rw [hbot, Subgroup.mem_bot] at hmem
    exact e.injective (hmem.trans (map_one e).symm)
  have hN'_fg : Group.FG N' :=
    Group.fg_of_surjective (f := (e.subgroupMap N).toMonoidHom) (e.subgroupMap N).surjective
  have : Nontrivial (boolFamily G₀ G₁ false) := (Equiv.ulift : ULift.{v} G₀ ≃ G₀).nontrivial
  have : Nontrivial (boolFamily G₀ G₁ true) := (Equiv.ulift : ULift.{u} G₁ ≃ G₁).nontrivial
  have hfin' : N'.FiniteIndex :=
    CoprodI.finiteIndex_of_normal_fg (G := boolFamily G₀ G₁) Bool.false_ne_true N' hN'_ne
  have hcomap : N'.comap e.toMonoidHom = N :=
    Subgroup.comap_map_eq_self_of_injective e.injective N
  rw [← hcomap]
  infer_instance

/-- The binary free product of two nontrivial monoids is not commutative. -/
theorem not_isMulCommutative {G₀ : Type u} {G₁ : Type v} [Monoid G₀] [Monoid G₁]
    [Nontrivial G₀] [Nontrivial G₁] : ¬ IsMulCommutative (Coprod G₀ G₁) := by
  intro hcomm
  let _ : ∀ b, Monoid (boolFamily G₀ G₁ b) := fun
    | false => inferInstanceAs (Monoid (ULift.{v} G₀))
    | true => inferInstanceAs (Monoid (ULift.{u} G₁))
  let e : Coprod G₀ G₁ ≃* CoprodI (boolFamily G₀ G₁) :=
    equivCoprodI (boolFamily G₀ G₁) (MulEquiv.ulift : ULift.{v} G₀ ≃* G₀).symm
      (MulEquiv.ulift : ULift.{u} G₁ ≃* G₁).symm
  have : Nontrivial (boolFamily G₀ G₁ false) := (Equiv.ulift : ULift.{v} G₀ ≃ G₀).nontrivial
  have : Nontrivial (boolFamily G₀ G₁ true) := (Equiv.ulift : ULift.{u} G₁ ≃ G₁).nontrivial
  refine CoprodI.not_isMulCommutative (G := boolFamily G₀ G₁) Bool.false_ne_true ?_
  refine IsMulCommutative.of_comm fun a b ↦ ?_
  have h := IsMulCommutative.is_comm.comm (e.symm a) (e.symm b)
  have h' := congrArg e h
  simpa only [map_mul, MulEquiv.apply_symm_apply] using h'

/-- No surjective homomorphism from a binary free product of nontrivial groups onto an infinite
group `Q` with nontrivial kernel can have finitely generated kernel. -/
theorem not_fg_ker_of_surjective_infinite {G₀ : Type u} {G₁ : Type v} [Group G₀] [Group G₁]
    [Nontrivial G₀] [Nontrivial G₁] {Q : Type w} [Group Q] [Infinite Q]
    (φ : Coprod G₀ G₁ →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≠ ⊥) :
    ¬ Group.FG φ.ker := by
  intro hfg
  have hfin : φ.ker.FiniteIndex := finiteIndex_of_normal_fg φ.ker hker
  have : Finite (Coprod G₀ G₁ ⧸ φ.ker) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite Q := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv
  exact not_finite Q

/-- Every surjective homomorphism from a binary free product of nontrivial groups onto an infinite
commutative group has non-finitely-generated kernel. -/
theorem not_fg_ker_of_surjective_commGroup {G₀ : Type u} {G₁ : Type v} [Group G₀] [Group G₁]
    [Nontrivial G₀] [Nontrivial G₁] {Q : Type w} [CommGroup Q] [Infinite Q]
    (φ : Coprod G₀ G₁ →* Q) (hφ : Function.Surjective φ) : ¬ Group.FG φ.ker := by
  refine not_fg_ker_of_surjective_infinite φ hφ fun hbot ↦ ?_
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hbot
  exact not_isMulCommutative (G₀ := G₀) (G₁ := G₁) <| IsMulCommutative.of_comm fun a b ↦ hinj <| by
    rw [map_mul, map_mul, mul_comm]

/-- Every surjective homomorphism from a binary free product of nontrivial groups onto
`Multiplicative ℤ` has non-finitely-generated kernel. -/
theorem not_fg_ker_of_surjective_int {G₀ : Type u} {G₁ : Type v} [Group G₀] [Group G₁]
    [Nontrivial G₀] [Nontrivial G₁] (φ : Coprod G₀ G₁ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) : ¬ Group.FG φ.ker :=
  not_fg_ker_of_surjective_commGroup φ hφ

end BinaryFreeProduct

/-! ### Concrete `[Nontrivial]` witnesses on `Multiplicative ℤ ∗ Multiplicative ℤ` -/

section Witnesses

private theorem int_coprod_parity_closure :
    let F := Coprod (Multiplicative ℤ) (Multiplicative ℤ)
    let p : Multiplicative ℤ →* ℤˣ := zpowersHom ℤˣ (-1)
    let φ : F →* ℤˣ := Coprod.lift p p
    let a : F := Coprod.inl (Multiplicative.ofAdd (1 : ℤ))
    let b : F := Coprod.inr (Multiplicative.ofAdd (1 : ℤ))
    φ.ker = Subgroup.closure ({a * a, b * b, a * b} : Set F) := by
  intro F p φ a b
  let K : Subgroup F := Subgroup.closure ({a * a, b * b, a * b} : Set F)
  have ha2 : a * a ∈ K := Subgroup.subset_closure (by simp)
  have hb2 : b * b ∈ K := Subgroup.subset_closure (by simp)
  have hab : a * b ∈ K := Subgroup.subset_closure (by simp)
  have hba : b * a ∈ K := by
    have h : b * a = (b * b) * (a * b)⁻¹ * (a * a) := by group
    rw [h]
    exact K.mul_mem (K.mul_mem hb2 (K.inv_mem hab)) ha2
  have hφa : φ a = -1 := by
    change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd (1 : ℤ)) = -1
    simp [zpowersHom_apply]
  have hφb : φ b = -1 := by
    change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd (1 : ℤ)) = -1
    simp [zpowersHom_apply]
  have hle : K ≤ φ.ker := (Subgroup.closure_le φ.ker).mpr fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;>
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, hφa, hφb, neg_mul_neg, one_mul]
  have hconj_a : ∀ k ∈ K, a * k * a⁻¹ ∈ K := fun k hk ↦
    Subgroup.closure_induction (p := fun k _ ↦ a * k * a⁻¹ ∈ K)
      (fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · have h : a * (a * a) * a⁻¹ = a * a := by group
          rw [h]; exact ha2
        · have h : a * (b * b) * a⁻¹ = (a * b) * (b * a) * (a * a)⁻¹ := by group
          rw [h]; exact K.mul_mem (K.mul_mem hab hba) (K.inv_mem ha2)
        · have h : a * (a * b) * a⁻¹ = (a * a) * (b * a) * (a * a)⁻¹ := by group
          rw [h]; exact K.mul_mem (K.mul_mem ha2 hba) (K.inv_mem ha2))
      (by simp [K.one_mem])
      (fun x y _ _ ihx ihy ↦ by
        have h : a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        rw [h]; exact K.mul_mem ihx ihy)
      (fun x _ ihx ↦ by
        have h : a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ := by group
        rw [h]; exact K.inv_mem ihx)
      hk
  have hpow_a : ∀ k : ℤ, Coprod.inl (Multiplicative.ofAdd k) = a ^ k := fun k ↦ by
    have hk : k = k • (1 : ℤ) := by simp
    conv_lhs => rw [hk]
    rw [ofAdd_zsmul, map_zpow]
  have hpow_b : ∀ k : ℤ, Coprod.inr (Multiplicative.ofAdd k) = b ^ k := fun k ↦ by
    have hk : k = k • (1 : ℤ) := by simp
    conv_lhs => rw [hk]
    rw [ofAdd_zsmul, map_zpow]
  have hpow_even_a : ∀ q : ℤ, a ^ (2 * q) ∈ K := fun q ↦ by
    have h : a ^ (2 * q) = (a * a) ^ q := by rw [zpow_mul, zpow_two]
    rw [h]; exact K.zpow_mem ha2 q
  have hpow_even_b : ∀ q : ℤ, b ^ (2 * q) ∈ K := fun q ↦ by
    have h : b ^ (2 * q) = (b * b) ^ q := by rw [zpow_mul, zpow_two]
    rw [h]; exact K.zpow_mem hb2 q
  have hmain : ∀ x : F, (φ x = 1 → x ∈ K) ∧ (φ x = -1 → a * x ∈ K) := fun x ↦ by
    induction x using Coprod.induction_on with
    | inl z =>
      obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
      rw [hpow_a k]
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨fun _ ↦ by rw [← two_mul]; exact hpow_even_a q, fun h ↦ ?_⟩
        rw [map_zpow, hφa, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow] at h
        exact absurd h (by decide)
      · refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
        · rw [map_zpow, hφa, zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
            one_mul, zpow_one] at h
          exact absurd h (by decide)
        · have h : a * a ^ (2 * q + 1) = a ^ (2 * (q + 1)) := by
            rw [← zpow_one_add]; congr 1; omega
          rw [h]; exact hpow_even_a (q + 1)
    | inr z =>
      obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
      rw [hpow_b k]
      rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · refine ⟨fun _ ↦ by rw [← two_mul]; exact hpow_even_b q, fun h ↦ ?_⟩
        rw [map_zpow, hφb, ← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow] at h
        exact absurd h (by decide)
      · refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
        · rw [map_zpow, hφb, zpow_add, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow,
            one_mul, zpow_one] at h
          exact absurd h (by decide)
        · have h : a * b ^ (2 * q + 1) = (a * b) * b ^ (2 * q) := by
            rw [add_comm, zpow_add, zpow_one, mul_assoc]
          rw [h]; exact K.mul_mem hab (hpow_even_b q)
    | mul x y ihx ihy =>
      rcases Int.units_eq_one_or (φ x) with hx | hx <;>
        rcases Int.units_eq_one_or (φ y) with hy | hy
      · refine ⟨fun _ ↦ K.mul_mem (ihx.1 hx) (ihy.1 hy), fun h ↦ ?_⟩
        rw [map_mul, hx, hy, one_mul] at h; exact absurd h (by decide)
      · refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
        · rw [map_mul, hx, hy, one_mul] at h; exact absurd h (by decide)
        · have h : a * (x * y) = (a * x * a⁻¹) * (a * y) := by group
          rw [h]; exact K.mul_mem (hconj_a x (ihx.1 hx)) (ihy.2 hy)
      · refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
        · rw [map_mul, hx, hy, mul_one] at h; exact absurd h (by decide)
        · rw [← mul_assoc]; exact K.mul_mem (ihx.2 hx) (ihy.1 hy)
      · refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
        · have h : x * y = (a * a)⁻¹ * (a * (a * x) * a⁻¹) * (a * y) := by group
          rw [h]; exact K.mul_mem (K.mul_mem (K.inv_mem ha2) (hconj_a _ (ihx.2 hx))) (ihy.2 hy)
        · rw [map_mul, hx, hy, neg_mul_neg, one_mul] at h; exact absurd h (by decide)
  exact le_antisymm (fun x hx ↦ (hmain x).1 hx) hle

/-- Active `[Nontrivial]` positive witness for Baumslag's theorem: the parity kernel inside
`Multiplicative ℤ ∗ Multiplicative ℤ` is a proper, nontrivial, finitely generated normal subgroup
of finite index. -/
theorem exists_nontrivial_normal_fg_finiteIndex_coprod_int :
    ∃ N : Subgroup (Coprod (Multiplicative ℤ) (Multiplicative ℤ)),
      N.Normal ∧ Nontrivial N ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ Group.FG N ∧ N.FiniteIndex := by
  let F := Coprod (Multiplicative ℤ) (Multiplicative ℤ)
  let p : Multiplicative ℤ →* ℤˣ := zpowersHom ℤˣ (-1)
  let φ : F →* ℤˣ := Coprod.lift p p
  let a : F := Coprod.inl (Multiplicative.ofAdd (1 : ℤ))
  let b : F := Coprod.inr (Multiplicative.ofAdd (1 : ℤ))
  have hker_eq : φ.ker = Subgroup.closure ({a * a, b * b, a * b} : Set F) :=
    int_coprod_parity_closure
  have ha2_ker : a * a ∈ φ.ker := hker_eq ▸ Subgroup.subset_closure (by simp)
  have ha2_ne : a * a ≠ 1 := fun h ↦ by
    have hf : Coprod.fst (a * a) = 1 := by rw [h, map_one]
    simp only [a, map_mul, Coprod.fst_apply_inl] at hf
    have hadd : (1 : ℤ) + 1 = 0 := Multiplicative.toAdd.congr_arg hf
    omega
  have hnt : Nontrivial φ.ker := ⟨⟨⟨a * a, ha2_ker⟩, 1, fun h ↦ ha2_ne (congrArg Subtype.val h)⟩⟩
  have hne_bot : φ.ker ≠ ⊥ := fun hbot ↦ ha2_ne (Subgroup.mem_bot.mp (hbot ▸ ha2_ker))
  have hne_top : φ.ker ≠ ⊤ := fun htop ↦ by
    have hmem : a ∈ φ.ker := htop ▸ Subgroup.mem_top a
    change zpowersHom ℤˣ (-1) (Multiplicative.ofAdd (1 : ℤ)) = 1 at hmem
    simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one] at hmem
    exact absurd hmem (by decide)
  have hfg : Group.FG φ.ker := by
    rw [hker_eq]
    have : Finite ({a * a, b * b, a * b} : Set F) :=
      ((Set.finite_singleton _).insert _).insert _
    infer_instance
  have hfin : φ.ker.FiniteIndex := finiteIndex_of_normal_fg φ.ker hne_bot
  exact ⟨φ.ker, inferInstance, hnt, hne_bot, hne_top, hfg, hfin⟩

/-- Active `[Nontrivial]` negative witness: the folding homomorphism
`Multiplicative ℤ ∗ Multiplicative ℤ →* Multiplicative ℤ` is surjective with a nontrivial normal
kernel that is neither finitely generated nor of finite index. -/
theorem exists_nontrivial_normal_not_fg_ker_fold_int :
    ∃ φ : Coprod (Multiplicative ℤ) (Multiplicative ℤ) →* Multiplicative ℤ,
      Function.Surjective φ ∧ φ.ker.Normal ∧ Nontrivial φ.ker ∧ φ.ker ≠ ⊥ ∧
        ¬ Group.FG φ.ker ∧ ¬ φ.ker.FiniteIndex := by
  let F := Coprod (Multiplicative ℤ) (Multiplicative ℤ)
  let φ : F →* Multiplicative ℤ := Coprod.lift (.id _) (.id _)
  have hsurj : Function.Surjective φ := fun z ↦ ⟨Coprod.inl z, rfl⟩
  let w : F := Coprod.inl (Multiplicative.ofAdd (1 : ℤ)) *
    (Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹
  have hw_ker : w ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    exact mul_inv_cancel (Multiplicative.ofAdd (1 : ℤ))
  have hw_ne : w ≠ 1 := fun h ↦ by
    have hf : Coprod.fst w = 1 := by rw [h, map_one]
    simp only [w, map_mul, map_inv, Coprod.fst_apply_inl, Coprod.fst_apply_inr, inv_one,
      mul_one] at hf
    exact one_ne_zero (Multiplicative.toAdd.congr_arg hf : (1 : ℤ) = 0)
  have hnt : Nontrivial φ.ker := ⟨⟨⟨w, hw_ker⟩, 1, fun h ↦ hw_ne (congrArg Subtype.val h)⟩⟩
  have hne_bot : φ.ker ≠ ⊥ := fun hbot ↦ hw_ne (Subgroup.mem_bot.mp (hbot ▸ hw_ker))
  have hnot_fg : ¬ Group.FG φ.ker := not_fg_ker_of_surjective_int φ hsurj
  have hnot_fin : ¬ φ.ker.FiniteIndex := fun hfin ↦ by
    have : Finite (F ⧸ φ.ker) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (Multiplicative ℤ) :=
      Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    exact not_finite (Multiplicative ℤ)
  exact ⟨φ, hsurj, inferInstance, hnt, hne_bot, hnot_fg, hnot_fin⟩

end Witnesses
end Monoid.Coprod
end
