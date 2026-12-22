/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
public import TauCeti.CategoryTheory.Codiscrete

/-!
# Normal Subgroupoids, Groupoid Congruences, and Quotient Groupoids

This module develops the complete lattice algebra of full, isotropy-disconnected, wide, and normal
subgroupoids of a groupoid `C` (with sharp `[Nontrivial]` counterexamples on
`Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))` and
`Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))`), normal subgroupoid congruences
`CategoryTheory.Subgroupoid.homRel` and quotient groupoids `CategoryTheory.Subgroupoid.Quotient`,
the order isomorphism between totally disconnected normal subgroupoids and categorical congruences
on `C`, and universal quotient factorization together with the First Isomorphism Theorem for
groupoids and vertex groups. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CategoryTheory.Subgroupoid.boolPairZero`, `CategoryTheory.Subgroupoid.boolPairOne`: wide
  subgroupoids of `Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))` separating
  `(S ⊔ T).disconnect` from `S.disconnect ⊔ T.disconnect`.
* `CategoryTheory.Subgroupoid.fin3PairZero`, `CategoryTheory.Subgroupoid.fin3PairOne`: wide normal
  subgroupoids of `Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))` whose supremum is not
  normal.
* `CategoryTheory.instPartialOrderSubtypeCongruence`: partial order on bundled categorical
  congruences `{r : HomRel C // Congruence r}` ordered arrowwise.
* `CategoryTheory.Subgroupoid.homRel`, `CategoryTheory.Subgroupoid.Quotient`,
  `CategoryTheory.Subgroupoid.quotientFunctor`: parallel-arrow congruence `∼_N` attached to a
  normal subgroupoid `N`, quotient groupoid `C / N`, and canonical quotient functor.
* `CategoryTheory.Subgroupoid.ofCongruence`,
  `CategoryTheory.Subgroupoid.totallyDisconnectedNormalOrderIsoCongruence`: totally disconnected
  normal subgroupoid `ker (Quotient.functor r)` associated to a congruence `r` and the resulting
  order isomorphism `{N : Subgroupoid C // N.IsNormal ∧ N.IsTotallyDisconnected} ≃o
  {r : HomRel C // Congruence r}`.
* `CategoryTheory.Subgroupoid.quotientLift`, `CategoryTheory.Subgroupoid.kerLift`,
  `CategoryTheory.Subgroupoid.quotientVertexGroupMulEquiv`,
  `CategoryTheory.Subgroupoid.vertexGroupQuotientKerMulEquivRange`,
  `CategoryTheory.Subgroupoid.quotientKerDisconnectEquivalence`: universal quotient descent,
  factorization through the isotropy kernel, vertex-group First Isomorphism Theorems, and the
  global equivalence `(ker Φ).disconnect.Quotient ≌ D`.

## Main results

* `CategoryTheory.Subgroupoid.full_le_full_iff`, `CategoryTheory.Subgroupoid.full_injective`,
  `CategoryTheory.Subgroupoid.full_inf`, `CategoryTheory.Subgroupoid.full_iInf`,
  `CategoryTheory.Subgroupoid.full_sInf`: order-embedding and infimum preservation for `full`.
* `CategoryTheory.Subgroupoid.disconnect_eq_inf_top_disconnect`,
  `CategoryTheory.Subgroupoid.disconnect_mono`, `CategoryTheory.Subgroupoid.disconnect_idem`,
  `CategoryTheory.Subgroupoid.disconnect_eq_self_iff`, `CategoryTheory.Subgroupoid.disconnect_inf`,
  `CategoryTheory.Subgroupoid.disconnect_sInf_of_nonempty`,
  `CategoryTheory.Subgroupoid.disconnect_iInf`, `CategoryTheory.Subgroupoid.iSup_disconnect_le`,
  `CategoryTheory.Subgroupoid.isTotallyDisconnected_sSup`,
  `CategoryTheory.Subgroupoid.isTotallyDisconnected_iSup`,
  `CategoryTheory.Subgroupoid.isTotallyDisconnected_sup`: isotropy-disconnection algebra.
* `CategoryTheory.Subgroupoid.isWide_iff_discrete_le`, `CategoryTheory.Subgroupoid.IsWide.inf`,
  `CategoryTheory.Subgroupoid.IsWide.sInf`, `CategoryTheory.Subgroupoid.IsWide.iInf`,
  `CategoryTheory.Subgroupoid.IsWide.sSup`, `CategoryTheory.Subgroupoid.IsWide.iSup`,
  `CategoryTheory.Subgroupoid.IsNormal.inf`, `CategoryTheory.Subgroupoid.IsNormal.iInf`,
  `CategoryTheory.Subgroupoid.IsNormal.sSup_of_isTotallyDisconnected`,
  `CategoryTheory.Subgroupoid.IsNormal.iSup_of_isTotallyDisconnected`,
  `CategoryTheory.Subgroupoid.IsNormal.sup_of_isTotallyDisconnected`: lattice closure of wide,
  normal, and totally disconnected normal subgroupoids.
* `CategoryTheory.Subgroupoid.sup_boolPairZero_boolPairOne_disconnect_ne`,
  `CategoryTheory.Subgroupoid.not_isNormal_sup_fin3PairZero_fin3PairOne`: sharp `[Nontrivial]`
  counterexamples showing `disconnect` and `IsNormal` fail to distribute over/preserve joins in
  general.
* `CategoryTheory.Subgroupoid.IsNormal.homRel_four_iff`,
  `CategoryTheory.Subgroupoid.IsNormal.congruence`,
  `CategoryTheory.Subgroupoid.quotientFunctor_map_eq_iff`,
  `CategoryTheory.Subgroupoid.ker_quotientFunctor`,
  `CategoryTheory.Subgroupoid.ofCongruence_homRel`,
  `CategoryTheory.Subgroupoid.ofCongruence_homRel_self`: four-way equivalence for `homRel`,
  congruence criterion, kernel of `quotientFunctor`, and mutual inverse laws.
* `CategoryTheory.Subgroupoid.respects_homRel_iff_disconnect_le_ker`,
  `CategoryTheory.Subgroupoid.existsUnique_quotientLift`,
  `CategoryTheory.Subgroupoid.instFaithfulKerLift`,
  `CategoryTheory.Subgroupoid.faithful_iff_ker_disconnect_eq_discrete`,
  `CategoryTheory.Subgroupoid.faithful_iff_forall_mapVertexGroup_ker_eq_bot`,
  `CategoryTheory.Subgroupoid.ker_eq_discrete_iff`,
  `CategoryTheory.Subgroupoid.mapVertexGroup_quotientFunctor_ker`,
  `CategoryTheory.Subgroupoid.mapVertexGroup_quotientFunctor_surjective`,
  `CategoryTheory.Subgroupoid.mapVertexGroup_ker`,
  `CategoryTheory.Subgroupoid.instIsEquivalenceKerLift`: universal quotient property, faithfulness
  and kernel-discreteness criteria, vertex-group exactness, and the First Isomorphism Theorem.

## References

* Philip J. Higgins, *Notes on Categories and Groupoids*, Van Nostrand Reinhold Mathematical
  Studies **32**, London, 1971.
* Ronald Brown, *Topology and Groupoids*, BookSurge, 2006.
* Ronald Brown and Christopher B. Spencer, *Double groupoids and crossed modules*, Cahiers
  Topologie Géom. Différentielle Catég. **17** (1976).
* Giulia dal Verme, Thomas Weigel, *Bass-Serre theory for groupoids*, arXiv:2107.09576 (2021)
  (source licensed under CC BY 4.0).

## Tags

groupoid, normal subgroupoid, congruence, quotient groupoid, first isomorphism theorem
-/

public section

namespace CategoryTheory
open Set
universe v₁ v₂ u₁ u₂

namespace Subgroupoid

/-! ### 1. Lattice Algebra of `full`, `disconnect`, `IsWide`, and `IsNormal` -/

section LatticeAlgebra
variable {C : Type u₁} [Groupoid.{v₁} C]

/-- Membership characterization for arrows of `S ⊓ T`. -/
@[simp] theorem mem_inf_arrows_iff {S T : Subgroupoid C} {c d : C} {f : c ⟶ d} :
    f ∈ (S ⊓ T).arrows c d ↔ f ∈ S.arrows c d ∧ f ∈ T.arrows c d := Iff.rfl

/-- Membership characterization for arrows of an indexed infimum `⨅ i, S i`. -/
@[simp] theorem mem_iInf_arrows_iff {ι : Sort*} {S : ι → Subgroupoid C} {c d : C} {f : c ⟶ d} :
    f ∈ (⨅ i, S i).arrows c d ↔ ∀ i, f ∈ (S i).arrows c d := by
  change f ∈ (sInf (range S)).arrows c d ↔ _
  rw [mem_sInf_arrows, forall_mem_range]

/-- `full A ≤ full B` holds if and only if `A ⊆ B`. -/
@[simp, grind =] theorem full_le_full_iff {A B : Set C} : full A ≤ full B ↔ A ⊆ B :=
  ⟨fun h _ hx ↦ (full_objs B ▸ le_objs h) ((full_objs A).symm ▸ hx), full_mono⟩

/-- The full-subgroupoid map `full : Set C → Subgroupoid C` is injective. -/
theorem full_injective : Function.Injective (full (C := C)) :=
  fun _ _ h ↦ Subset.antisymm (full_le_full_iff.mp h.le) (full_le_full_iff.mp h.ge)

/-- `Subgroupoid.full` preserves binary intersections. -/
@[simp] theorem full_inf (A B : Set C) : full (A ∩ B) = full A ⊓ full B := by
  ext c d f
  simp only [mem_full_iff, mem_inter_iff, mem_inf_arrows_iff]
  tauto

/-- `Subgroupoid.full` preserves arbitrary indexed intersections. -/
theorem full_iInf {ι : Sort*} (A : ι → Set C) : full (⋂ i, A i) = ⨅ i, full (A i) := by
  ext c d f
  simp only [mem_full_iff, mem_iInter, mem_iInf_arrows_iff, forall_and]

/-- `Subgroupoid.full` sends set intersections `⋂₀ As` to `sInf (full '' As)`. -/
theorem full_sInf (As : Set (Set C)) : full (⋂₀ As) = sInf (full '' As) := by
  rw [sInter_eq_biInter, sInf_image]
  ext c d f
  simp only [mem_full_iff, mem_iInter, mem_iInf_arrows_iff, forall_and]

/-- Membership characterization for arrows of `S.disconnect`. -/
@[simp, grind =] theorem mem_disconnect_arrows_iff {S : Subgroupoid C} {c d : C} {f : c ⟶ d} :
    f ∈ S.disconnect.arrows c d ↔ c = d ∧ f ∈ S.arrows c d := Iff.rfl

/-- `S.disconnect` is the meet of `S` with `(⊤ : Subgroupoid C).disconnect`. -/
theorem disconnect_eq_inf_top_disconnect (S : Subgroupoid C) :
    S.disconnect = S ⊓ (⊤ : Subgroupoid C).disconnect := by
  ext c d f
  simp only [mem_disconnect_arrows_iff, mem_inf_arrows_iff, mem_top]
  tauto

/-- The isotropy-disconnection operator `Subgroupoid.disconnect` is monotone. -/
@[gcongr] theorem disconnect_mono : Monotone (disconnect (C := C)) :=
  fun _ _ hST ↦ by
    rw [le_iff] at hST ⊢
    exact fun hf ↦ ⟨hf.1, hST hf.2⟩

/-- Isotropy disconnection is idempotent. -/
@[simp] theorem disconnect_idem (S : Subgroupoid C) : S.disconnect.disconnect = S.disconnect := by
  ext c d f
  simp only [mem_disconnect_arrows_iff, and_self_left]

/-- A subgroupoid is fixed by `disconnect` if and only if it is totally disconnected. -/
@[simp] theorem disconnect_eq_self_iff {S : Subgroupoid C} :
    S.disconnect = S ↔ S.IsTotallyDisconnected :=
  ⟨fun h ↦ h ▸ S.disconnect_isTotallyDisconnected, fun h ↦ le_antisymm S.disconnect_le <| by
    rw [le_iff]
    exact fun {c d f} hf ↦ ⟨(isTotallyDisconnected_iff S).mp h c d ⟨f, hf⟩, hf⟩⟩

private lemma isTotallyDisconnected_iff_le_top_disconnect {S : Subgroupoid C} :
    S.IsTotallyDisconnected ↔ S ≤ (⊤ : Subgroupoid C).disconnect := by
  rw [← disconnect_eq_self_iff, disconnect_eq_inf_top_disconnect, inf_eq_left]

/-- `Subgroupoid.disconnect` preserves binary infima. -/
@[simp] theorem disconnect_inf (S T : Subgroupoid C) :
    (S ⊓ T).disconnect = S.disconnect ⊓ T.disconnect := by
  ext c d f
  simp only [mem_disconnect_arrows_iff, mem_inf_arrows_iff]
  tauto

/-- `Subgroupoid.disconnect` preserves nonempty `sInf`. -/
theorem disconnect_sInf_of_nonempty {s : Set (Subgroupoid C)} (hs : s.Nonempty) :
    (sInf s).disconnect = ⨅ S ∈ s, S.disconnect := by
  obtain ⟨S₀, hS₀⟩ := hs
  ext c d f
  simp only [mem_disconnect_arrows_iff, mem_sInf_arrows, mem_iInf_arrows_iff]
  exact ⟨fun ⟨hcd, hall⟩ S hS ↦ ⟨hcd, hall S hS⟩,
    fun hall ↦ ⟨(hall S₀ hS₀).1, fun S hS ↦ (hall S hS).2⟩⟩

/-- `Subgroupoid.disconnect` preserves indexed infima over `[Nonempty ι]`. -/
theorem disconnect_iInf {ι : Sort*} [Nonempty ι] (S : ι → Subgroupoid C) :
    (⨅ i, S i).disconnect = ⨅ i, (S i).disconnect := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext c d f
  simp only [mem_disconnect_arrows_iff, mem_iInf_arrows_iff]
  exact ⟨fun ⟨hcd, hall⟩ i ↦ ⟨hcd, hall i⟩, fun hall ↦ ⟨(hall i₀).1, fun i ↦ (hall i).2⟩⟩

/-- The supremum of disconnections is contained in the disconnection of the supremum. -/
theorem iSup_disconnect_le {ι : Sort*} (S : ι → Subgroupoid C) :
    (⨆ i, (S i).disconnect) ≤ (⨆ i, S i).disconnect :=
  iSup_le fun i ↦ disconnect_mono (le_iSup S i)

/-- Set-supremum form of `iSup_disconnect_le`. -/
theorem sSup_disconnect_le (s : Set (Subgroupoid C)) :
    sSup (disconnect '' s) ≤ (sSup s).disconnect := by
  rw [sSup_image]
  exact iSup_le fun S ↦ iSup_le fun hS ↦ disconnect_mono (le_sSup hS)

/-- Binary-supremum form of `iSup_disconnect_le`. -/
theorem sup_disconnect_le (S T : Subgroupoid C) :
    S.disconnect ⊔ T.disconnect ≤ (S ⊔ T).disconnect :=
  sup_le (disconnect_mono le_sup_left) (disconnect_mono le_sup_right)

/-- Arbitrary suprema (`sSup`) of totally disconnected subgroupoids are totally disconnected. -/
theorem isTotallyDisconnected_sSup {s : Set (Subgroupoid C)}
    (hs : ∀ S ∈ s, S.IsTotallyDisconnected) : (sSup s).IsTotallyDisconnected :=
  isTotallyDisconnected_iff_le_top_disconnect.mpr <|
    sSup_le fun _ hS ↦ isTotallyDisconnected_iff_le_top_disconnect.mp (hs _ hS)

/-- Arbitrary indexed suprema (`iSup`) of totally disconnected subgroupoids are totally
disconnected. -/
theorem isTotallyDisconnected_iSup {ι : Sort*} {S : ι → Subgroupoid C}
    (hS : ∀ i, (S i).IsTotallyDisconnected) : (⨆ i, S i).IsTotallyDisconnected :=
  isTotallyDisconnected_iff_le_top_disconnect.mpr <|
    iSup_le fun i ↦ isTotallyDisconnected_iff_le_top_disconnect.mp (hS i)

/-- Binary suprema (`⊔`) of totally disconnected subgroupoids are totally disconnected. -/
theorem isTotallyDisconnected_sup {S T : Subgroupoid C}
    (hS : S.IsTotallyDisconnected) (hT : T.IsTotallyDisconnected) : (S ⊔ T).IsTotallyDisconnected :=
  isTotallyDisconnected_iff_le_top_disconnect.mpr <|
    sup_le (isTotallyDisconnected_iff_le_top_disconnect.mp hS)
      (isTotallyDisconnected_iff_le_top_disconnect.mp hT)

/-- A subgroupoid `S` is wide if and only if `discrete ≤ S`. -/
@[simp, grind =] theorem isWide_iff_discrete_le {S : Subgroupoid C} : S.IsWide ↔ discrete ≤ S := by
  rw [le_iff]
  refine ⟨fun h c d f hf ↦ ?_, fun h ↦ ⟨fun c ↦ h ((mem_discrete_iff (𝟙 c)).mpr ⟨rfl, rfl⟩)⟩⟩
  obtain ⟨rfl, rfl⟩ := (mem_discrete_iff f).mp hf
  exact h.wide c

/-- Binary infima of wide subgroupoids are wide. -/
theorem IsWide.inf {S T : Subgroupoid C} (hS : S.IsWide) (hT : T.IsWide) : (S ⊓ T).IsWide :=
  isWide_iff_discrete_le.mpr (le_inf (isWide_iff_discrete_le.mp hS) (isWide_iff_discrete_le.mp hT))

/-- Arbitrary `sInf` of wide subgroupoids is wide. -/
theorem IsWide.sInf {s : Set (Subgroupoid C)} (hs : ∀ S ∈ s, S.IsWide) : (sInf s).IsWide :=
  isWide_iff_discrete_le.mpr (le_sInf fun S hS ↦ isWide_iff_discrete_le.mp (hs S hS))

/-- Arbitrary indexed `iInf` of wide subgroupoids is wide. -/
theorem IsWide.iInf {ι : Sort*} {S : ι → Subgroupoid C} (hS : ∀ i, (S i).IsWide) :
    (⨅ i, S i).IsWide :=
  isWide_iff_discrete_le.mpr (le_iInf fun i ↦ isWide_iff_discrete_le.mp (hS i))

/-- If `S` is wide, then `S ⊔ T` is wide for any subgroupoid `T`. -/
theorem IsWide.sup_left {S T : Subgroupoid C} (hS : S.IsWide) : (S ⊔ T).IsWide :=
  isWide_iff_discrete_le.mpr ((isWide_iff_discrete_le.mp hS).trans le_sup_left)

/-- If `T` is wide, then `S ⊔ T` is wide for any subgroupoid `S`. -/
theorem IsWide.sup_right {S T : Subgroupoid C} (hT : T.IsWide) : (S ⊔ T).IsWide :=
  isWide_iff_discrete_le.mpr ((isWide_iff_discrete_le.mp hT).trans le_sup_right)

/-- If a set `s` contains at least one wide subgroupoid, then `sSup s` is wide. -/
theorem IsWide.sSup {s : Set (Subgroupoid C)} {S₀ : Subgroupoid C} (hmem : S₀ ∈ s)
    (hS₀ : S₀.IsWide) : (sSup s).IsWide :=
  isWide_iff_discrete_le.mpr ((isWide_iff_discrete_le.mp hS₀).trans (le_sSup hmem))

/-- Indexed supremum of wide subgroupoids over `[Nonempty ι]` is wide. -/
theorem IsWide.iSup {ι : Sort*} [Nonempty ι] {S : ι → Subgroupoid C}
    (hS : ∀ i, (S i).IsWide) : (⨆ i, S i).IsWide :=
  let ⟨i₀⟩ := ‹Nonempty ι›
  isWide_iff_discrete_le.mpr ((isWide_iff_discrete_le.mp (hS i₀)).trans (le_iSup S i₀))

/-- Binary infima of normal subgroupoids are normal. -/
theorem IsNormal.inf {S T : Subgroupoid C} (hS : S.IsNormal) (hT : T.IsNormal) : (S ⊓ T).IsNormal :=
  { wide := fun c ↦ ⟨hS.wide c, hT.wide c⟩, conj := fun p _ hγ ↦ ⟨hS.conj p hγ.1, hT.conj p hγ.2⟩ }

/-- Arbitrary indexed infima of normal subgroupoids are normal. -/
theorem IsNormal.iInf {ι : Sort*} {S : ι → Subgroupoid C} (hS : ∀ i, (S i).IsNormal) :
    (⨅ i, S i).IsNormal :=
  sInf_isNormal (range S) (forall_mem_range.mpr hS)

/-- Nonempty `sSup` of totally disconnected normal subgroupoids is normal. -/
theorem IsNormal.sSup_of_isTotallyDisconnected {s : Set (Subgroupoid C)} (hne : s.Nonempty)
    (hnorm : ∀ N ∈ s, N.IsNormal) (hdisc : ∀ N ∈ s, N.IsTotallyDisconnected) :
    (sSup s).IsNormal := by
  -- Step 1: Assemble the totally disconnected candidate `M` from vertex-group joins `H x`.
  let H : ∀ x : C, Subgroup (x ⟶ x) :=
    fun x ↦ ⨆ N : s, N.val.vertexSubgroup (N.val.mem_objs_of_src ((hnorm N.val N.property).wide x))
  let M : Subgroupoid C :=
    { arrows := fun x y ↦ {f | ∃ h : x = y, eqToHom h.symm ≫ f ∈ H y}
      inv := fun {_ _ _} ⟨hxy, hf⟩ ↦ ⟨hxy.symm, by
        subst hxy
        simp only [eqToHom_refl, Category.id_comp] at hf ⊢
        exact (H _).inv_mem hf⟩
      mul := fun {_ _ _ _} ⟨hxy, hf⟩ {_} ⟨hyz, hg⟩ ↦ ⟨hxy.trans hyz, by
        subst hxy hyz
        simp only [eqToHom_refl, Category.id_comp] at hf hg ⊢
        exact (H _).mul_mem hf hg⟩ }
  -- Step 2: Verify normality of `M` via conjugation of the vertex-group joins.
  have hMnorm : M.IsNormal :=
    { wide := fun x ↦ ⟨rfl, by
        simp only [eqToHom_refl, Category.id_comp]
        exact (H x).one_mem⟩
      conj := fun {c d} p {γ} ⟨_, hγ⟩ ↦ ⟨rfl, by
        simp only [eqToHom_refl, Category.id_comp] at hγ ⊢
        exact (iSup_le fun N _ hδ ↦ Subgroup.mem_iSup_of_mem N ((hnorm N.val N.property).conj p hδ)
          :
          H c ≤ (H d).comap (Groupoid.vertexGroupIsomOfMap p).toMonoidHom) hγ⟩ }
  -- Step 3: Identify `sSup s` with `M` by antisymmetry.
  have hsSup : sSup s = M := le_antisymm
    (sSup_le fun N hN ↦ by
      rw [le_iff]
      intro x y f hf
      have hxy : x = y := (isTotallyDisconnected_iff N).mp (hdisc N hN) x y ⟨f, hf⟩
      subst hxy
      refine ⟨rfl, ?_⟩
      simp only [eqToHom_refl, Category.id_comp]
      exact Subgroup.mem_iSup_of_mem (⟨N, hN⟩ : s)
        (hf : f ∈ N.vertexSubgroup (N.mem_objs_of_src ((hnorm N hN).wide x))))
    (by
      rw [le_iff]
      rintro x y f ⟨rfl, hf⟩
      simp only [eqToHom_refl, Category.id_comp] at hf
      obtain ⟨N₀, hN₀⟩ := hne
      have hx : x ∈ (sSup s).objs :=
        le_objs (le_sSup hN₀) (N₀.mem_objs_of_src ((hnorm N₀ hN₀).wide x))
      exact (iSup_le fun N _ hγ ↦ (le_iff N.val (sSup s)).mp (le_sSup N.property) hγ :
        H x ≤ (sSup s).vertexSubgroup hx) hf)
  exact hsSup ▸ hMnorm

/-- Nonempty indexed suprema of totally disconnected normal subgroupoids are normal. -/
theorem IsNormal.iSup_of_isTotallyDisconnected {ι : Sort*} [Nonempty ι] {N : ι → Subgroupoid C}
    (hnorm : ∀ i, (N i).IsNormal) (hdisc : ∀ i, (N i).IsTotallyDisconnected) :
    (⨆ i, N i).IsNormal :=
  IsNormal.sSup_of_isTotallyDisconnected (range_nonempty N)
    (forall_mem_range.mpr hnorm) (forall_mem_range.mpr hdisc)

/-- Binary suprema of totally disconnected normal subgroupoids are normal. -/
theorem IsNormal.sup_of_isTotallyDisconnected {S T : Subgroupoid C}
    (hS : S.IsNormal) (hT : T.IsNormal)
    (hdS : S.IsTotallyDisconnected) (hdT : T.IsTotallyDisconnected) : (S ⊔ T).IsNormal := by
  rw [← sSup_pair]
  refine IsNormal.sSup_of_isTotallyDisconnected ⟨S, mem_insert S {T}⟩ ?_ ?_
  · rintro U (rfl | hU)
    exacts [hS, (mem_singleton_iff.mp hU) ▸ hT]
  · rintro U (rfl | hU)
    exacts [hdS, (mem_singleton_iff.mp hU) ▸ hdT]

end LatticeAlgebra

/-! ### 2. Sharp `[Nontrivial]` Counterexamples for `disconnect` and `IsNormal` under `⊔` -/

section Counterexamples

/-- Local `Groupoid` instance on `Codiscrete X` for pair-groupoid counterexamples. -/
local instance instGroupoidCodiscrete (X : Type*) : Groupoid (Codiscrete X) where
  inv _ := ()

/-- Local `Nontrivial` transfer from `X` to `Codiscrete X`. -/
local instance instNontrivialCodiscrete (X : Type*) [Nontrivial X] : Nontrivial (Codiscrete X) :=
  codiscreteEquiv.nontrivial

private theorem zmod2_comp_label {α : Type*}
    {x y z : Codiscrete α × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) (g : y ⟶ z) :
    Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) =
      Multiplicative.toAdd (g.2 : Multiplicative (ZMod 2)) +
        Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) := rfl

private theorem zmod2_inv_label {α : Type*}
    {x y : Codiscrete α × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) :
    Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) =
      -Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) := rfl

/-- Wide subgroupoid of `Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))` of label-`0` arrows.
-/
@[expose] def boolPairZero :
    Subgroupoid (Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))) where
  arrows _ _ := {f | Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0}
  inv {_ _ f} hf := by
    change Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 0
    rw [zmod2_inv_label, hf, neg_zero]
  mul {_ _ _ f} hf {g} hg := by
    change Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 0
    rw [zmod2_comp_label, hf, hg, add_zero]

/-- Definitional unfolding of `boolPairZero`. -/
theorem boolPairZero_def :
    boolPairZero =
      { arrows := fun _ _ ↦ {f | Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0}
        inv := boolPairZero.inv, mul := boolPairZero.mul } := rfl

/-- Arrow membership characterization for `boolPairZero`. -/
@[simp, grind =] theorem mem_boolPairZero_arrows_iff
    {x y : Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) :
    f ∈ boolPairZero.arrows x y ↔
      Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0 := Iff.rfl

/-- Wide subgroupoid of `Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))` with identity loops
and off-diagonal arrows of `ZMod 2`-label `1`. -/
@[expose] def boolPairOne :
    Subgroupoid (Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))) where
  arrows x y := {f |
    (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
      (x.1 ≠ y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1)}
  inv {x y f} hf := by
    change (y.1 = x.1 ∧ Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 0) ∨
      (y.1 ≠ x.1 ∧ Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 1)
    rw [zmod2_inv_label]
    exact hf.elim (fun ⟨hxy, hf2⟩ ↦ Or.inl ⟨hxy.symm, by rw [hf2, neg_zero]⟩)
      fun ⟨hxy, hf2⟩ ↦ Or.inr ⟨hxy.symm, by rw [hf2]; decide⟩
  mul {x y z f} hf {g} hg := by
    change (x.1 = z.1 ∧ Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 0) ∨
      (x.1 ≠ z.1 ∧ Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 1)
    rw [zmod2_comp_label]
    rcases hf with ⟨hxy, hf2⟩ | ⟨hxy, hf2⟩ <;> rcases hg with ⟨hyz, hg2⟩ | ⟨hyz, hg2⟩
    · exact Or.inl ⟨hxy.trans hyz, by rw [hf2, hg2, add_zero]⟩
    · exact Or.inr ⟨fun hxz ↦ hyz (hxy.symm.trans hxz), by rw [hf2, hg2, add_zero]⟩
    · exact Or.inr ⟨fun hxz ↦ hxy (hxz.trans hyz.symm), by rw [hf2, hg2, zero_add]⟩
    · refine Or.inl ⟨?_, by rw [hf2, hg2]; decide⟩
      rcases x with ⟨⟨bx⟩, _⟩
      rcases y with ⟨⟨by_⟩, _⟩
      rcases z with ⟨⟨bz⟩, _⟩
      cases bx <;> cases by_ <;> cases bz <;> simp_all [Codiscrete.ext_iff]

/-- Definitional unfolding of `boolPairOne`. -/
theorem boolPairOne_def :
    boolPairOne =
      { arrows := fun x y ↦ {f |
          (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
            (x.1 ≠ y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1)}
        inv := boolPairOne.inv, mul := boolPairOne.mul } := rfl

/-- Arrow membership characterization for `boolPairOne`. -/
@[simp, grind =] theorem mem_boolPairOne_arrows_iff
    {x y : Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) :
    f ∈ boolPairOne.arrows x y ↔
      (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
        (x.1 ≠ y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1) := Iff.rfl

/-- `boolPairZero` is wide. -/
theorem boolPairZero_isWide : boolPairZero.IsWide := ⟨fun _ ↦ rfl⟩

/-- `boolPairOne` is wide. -/
theorem boolPairOne_isWide : boolPairOne.IsWide := ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩

/-- Every loop of `boolPairZero` is an identity arrow, so `boolPairZero.disconnect = discrete`. -/
@[simp] theorem boolPairZero_disconnect : boolPairZero.disconnect = discrete := by
  ext x y f
  rw [mem_disconnect_arrows_iff, mem_boolPairZero_arrows_iff, mem_discrete_iff]
  refine ⟨?_, fun ⟨h, hf⟩ ↦ by subst h hf; exact ⟨rfl, rfl⟩⟩
  rintro ⟨rfl, hf⟩
  rcases f with ⟨⟨⟩, f2⟩
  have hf2 : f2 = 1 := Multiplicative.toAdd.injective hf
  subst hf2
  exact ⟨rfl, rfl⟩

/-- Every loop of `boolPairOne` is an identity arrow, so `boolPairOne.disconnect = discrete`. -/
@[simp] theorem boolPairOne_disconnect : boolPairOne.disconnect = discrete := by
  ext x y f
  rw [mem_disconnect_arrows_iff, mem_boolPairOne_arrows_iff, mem_discrete_iff]
  refine ⟨?_, fun ⟨h, hf⟩ ↦ by subst h hf; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨rfl, ⟨_, hf⟩ | ⟨hirr, _⟩⟩
  · rcases f with ⟨⟨⟩, f2⟩
    have hf2 : f2 = 1 := Multiplicative.toAdd.injective hf
    subst hf2
    exact ⟨rfl, rfl⟩
  · exact False.elim (hirr rfl)

/-- The supremum of the disconnections of `boolPairZero` and `boolPairOne` is `discrete`. -/
theorem boolPairZero_disconnect_sup_boolPairOne_disconnect :
    boolPairZero.disconnect ⊔ boolPairOne.disconnect = discrete := by
  rw [boolPairZero_disconnect, boolPairOne_disconnect, sup_idem]

/-- `Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))` is `[Nontrivial]`. -/
theorem nontrivial_boolPair :
    Nontrivial (Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))) := inferInstance

/-- Sharp counterexample on `[Nontrivial]` `Codiscrete Bool × SingleObj (Multiplicative (ZMod 2))`:
`(boolPairZero ⊔ boolPairOne).disconnect ≠ boolPairZero.disconnect ⊔ boolPairOne.disconnect`. -/
theorem sup_boolPairZero_boolPairOne_disconnect_ne :
    (boolPairZero ⊔ boolPairOne).disconnect ≠
      boolPairZero.disconnect ⊔ boolPairOne.disconnect := by
  rw [boolPairZero_disconnect_sup_boolPairOne_disconnect]
  intro heq
  let x₀ : Codiscrete Bool × SingleObj (Multiplicative (ZMod 2)) :=
    (⟨false⟩, SingleObj.star (Multiplicative (ZMod 2)))
  let x₁ : Codiscrete Bool × SingleObj (Multiplicative (ZMod 2)) :=
    (⟨true⟩, SingleObj.star (Multiplicative (ZMod 2)))
  let f₀ : x₀ ⟶ x₁ := ((), Multiplicative.ofAdd (0 : ZMod 2))
  let f₁ : x₁ ⟶ x₀ := ((), Multiplicative.ofAdd (1 : ZMod 2))
  have hf₀ : f₀ ∈ (boolPairZero ⊔ boolPairOne).arrows x₀ x₁ :=
    (le_iff boolPairZero _).mp le_sup_left rfl
  have hf₁ : f₁ ∈ (boolPairZero ⊔ boolPairOne).arrows x₁ x₀ :=
    (le_iff boolPairOne _).mp le_sup_right (Or.inr ⟨by simp [x₀, x₁, Codiscrete.ext_iff], rfl⟩)
  have hloop : f₀ ≫ f₁ ∈ (boolPairZero ⊔ boolPairOne).disconnect.arrows x₀ x₀ :=
    ⟨rfl, (boolPairZero ⊔ boolPairOne).mul hf₀ hf₁⟩
  rw [heq, mem_discrete_iff] at hloop
  obtain ⟨_, hEq⟩ := hloop
  have hval := congrArg (fun u : x₀ ⟶ x₀ ↦ Multiplicative.toAdd (u.2 : Multiplicative (ZMod 2))) hEq
  change (1 : ZMod 2) + 0 = 0 at hval
  exact absurd hval (by decide)

/-- Wide normal subgroupoid of `Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))` having
identity loops on `{0, 1, 2}` and label-`0` arrows between `{0, 1}`. -/
@[expose] def fin3PairZero :
    Subgroupoid (Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))) where
  arrows x y := {f |
    Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0 ∧
      (x.1 = y.1 ∨ (x.1.as ≠ 2 ∧ y.1.as ≠ 2))}
  inv {x y f} hf := by
    change Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 0 ∧
      (y.1 = x.1 ∨ (y.1.as ≠ 2 ∧ x.1.as ≠ 2))
    rw [zmod2_inv_label, hf.1, neg_zero]
    exact ⟨rfl, hf.2.elim (Or.inl ∘ Eq.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩⟩
  mul {x y z f} hf {g} hg := by
    change Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 0 ∧
      (x.1 = z.1 ∨ (x.1.as ≠ 2 ∧ z.1.as ≠ 2))
    rw [zmod2_comp_label, hf.1, hg.1, add_zero]
    refine ⟨rfl, ?_⟩
    rcases hf.2 with hxy | ⟨hx, hy⟩ <;> rcases hg.2 with hyz | ⟨hy', hz⟩
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hxy ▸ hy', hz⟩
    · exact Or.inr ⟨hx, hyz ▸ hy⟩
    · exact Or.inr ⟨hx, hz⟩

/-- Definitional unfolding of `fin3PairZero`. -/
theorem fin3PairZero_def :
    fin3PairZero =
      { arrows := fun x y ↦ {f |
          Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0 ∧
            (x.1 = y.1 ∨ (x.1.as ≠ 2 ∧ y.1.as ≠ 2))}
        inv := fin3PairZero.inv, mul := fin3PairZero.mul } := rfl

/-- Arrow membership characterization for `fin3PairZero`. -/
@[simp, grind =] theorem mem_fin3PairZero_arrows_iff
    {x y : Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) :
    f ∈ fin3PairZero.arrows x y ↔
      Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0 ∧
        (x.1 = y.1 ∨ (x.1.as ≠ 2 ∧ y.1.as ≠ 2)) := Iff.rfl

/-- Wide normal subgroupoid of `Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))` having
identity loops on `{0, 1, 2}` and label-`1` arrows between `{0, 1}`. -/
@[expose] def fin3PairOne :
    Subgroupoid (Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))) where
  arrows x y := {f |
    (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
      (x.1 ≠ y.1 ∧ x.1.as ≠ 2 ∧ y.1.as ≠ 2 ∧
        Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1)}
  inv {x y f} hf := by
    change (y.1 = x.1 ∧ Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 0) ∨
      (y.1 ≠ x.1 ∧ y.1.as ≠ 2 ∧ x.1.as ≠ 2 ∧
        Multiplicative.toAdd ((Groupoid.inv f).2 : Multiplicative (ZMod 2)) = 1)
    rw [zmod2_inv_label]
    exact hf.elim (fun ⟨hxy, hf2⟩ ↦ Or.inl ⟨hxy.symm, by rw [hf2, neg_zero]⟩)
      fun ⟨hxy, hx, hy, hf2⟩ ↦ Or.inr ⟨hxy.symm, hy, hx, by rw [hf2]; decide⟩
  mul {x y z f} hf {g} hg := by
    change (x.1 = z.1 ∧ Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 0) ∨
      (x.1 ≠ z.1 ∧ x.1.as ≠ 2 ∧ z.1.as ≠ 2 ∧
        Multiplicative.toAdd ((f ≫ g).2 : Multiplicative (ZMod 2)) = 1)
    rw [zmod2_comp_label]
    rcases hf with ⟨hxy, hf2⟩ | ⟨hxy, hx, hy, hf2⟩ <;>
      rcases hg with ⟨hyz, hg2⟩ | ⟨hyz, hy', hz, hg2⟩
    · exact Or.inl ⟨hxy.trans hyz, by rw [hf2, hg2, add_zero]⟩
    · exact Or.inr ⟨fun hxz ↦ hyz (hxy.symm.trans hxz), hxy ▸ hy', hz, by rw [hf2, hg2, add_zero]⟩
    · exact Or.inr ⟨fun hxz ↦ hxy (hxz.trans hyz.symm), hx, hyz ▸ hy, by rw [hf2, hg2, zero_add]⟩
    · refine Or.inl ⟨?_, by rw [hf2, hg2]; decide⟩
      rcases x with ⟨⟨ix⟩, _⟩
      rcases y with ⟨⟨iy⟩, _⟩
      rcases z with ⟨⟨iz⟩, _⟩
      fin_cases ix <;> fin_cases iy <;> fin_cases iz <;> simp_all [Codiscrete.ext_iff]

/-- Definitional unfolding of `fin3PairOne`. -/
theorem fin3PairOne_def :
    fin3PairOne =
      { arrows := fun x y ↦ {f |
          (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
            (x.1 ≠ y.1 ∧ x.1.as ≠ 2 ∧ y.1.as ≠ 2 ∧
              Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1)}
        inv := fin3PairOne.inv, mul := fin3PairOne.mul } := rfl

/-- Arrow membership characterization for `fin3PairOne`. -/
@[simp, grind =] theorem mem_fin3PairOne_arrows_iff
    {x y : Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))} (f : x ⟶ y) :
    f ∈ fin3PairOne.arrows x y ↔
      (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0) ∨
        (x.1 ≠ y.1 ∧ x.1.as ≠ 2 ∧ y.1.as ≠ 2 ∧
          Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 1) := Iff.rfl

/-- `fin3PairZero` is a wide normal subgroupoid. -/
theorem fin3PairZero_isNormal : fin3PairZero.IsNormal where
  wide _ := ⟨rfl, Or.inl rfl⟩
  conj {_ _} _ {_} hγ := by
    rw [mem_fin3PairZero_arrows_iff] at hγ ⊢
    refine ⟨?_, Or.inl rfl⟩
    rw [zmod2_comp_label, zmod2_comp_label, zmod2_inv_label, hγ.1, add_zero, add_neg_cancel]

/-- `fin3PairOne` is a wide normal subgroupoid. -/
theorem fin3PairOne_isNormal : fin3PairOne.IsNormal where
  wide _ := Or.inl ⟨rfl, rfl⟩
  conj {_ _} _ {_} hγ := by
    rw [mem_fin3PairOne_arrows_iff] at hγ ⊢
    exact hγ.elim (fun ⟨_, hγ0⟩ ↦ Or.inl ⟨rfl, by
        rw [zmod2_comp_label, zmod2_comp_label, zmod2_inv_label, hγ0, add_zero, add_neg_cancel]⟩)
      fun ⟨hirr, _⟩ ↦ False.elim (hirr rfl)

/-- `Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))` is `[Nontrivial]`. -/
theorem nontrivial_fin3Pair :
    Nontrivial (Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))) := inferInstance

/-- Sharp counterexample on `[Nontrivial]`
`Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))`: `fin3PairZero` and `fin3PairOne` are
wide normal subgroupoids whose supremum `fin3PairZero ⊔ fin3PairOne` is not normal. -/
theorem not_isNormal_sup_fin3PairZero_fin3PairOne :
    ¬ (fin3PairZero ⊔ fin3PairOne).IsNormal := by
  intro hN
  -- Step 1: Trap `fin3PairZero ⊔ fin3PairOne` inside `M`, which isolates vertex `2` to label `0`.
  let M : Subgroupoid (Codiscrete (Fin 3) × SingleObj (Multiplicative (ZMod 2))) :=
    { arrows := fun x y ↦ {f |
        (x.1.as ≠ 2 ∧ y.1.as ≠ 2) ∨
          (x.1 = y.1 ∧ Multiplicative.toAdd (f.2 : Multiplicative (ZMod 2)) = 0)}
      inv := fun {_ _ f} hf ↦ hf.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)
        fun ⟨hxy, hf0⟩ ↦ Or.inr ⟨hxy.symm, by rw [zmod2_inv_label, hf0, neg_zero]⟩
      mul := fun {_ _ _ f} hf {g} hg ↦ by
        rcases hf with ⟨hx, hy⟩ | ⟨hxy, hf0⟩ <;> rcases hg with ⟨hy', hz⟩ | ⟨hyz, hg0⟩
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inl ⟨hx, hyz ▸ hy⟩
        · exact Or.inl ⟨hxy ▸ hy', hz⟩
        · exact Or.inr ⟨hxy.trans hyz, by rw [zmod2_comp_label, hf0, hg0, add_zero]⟩ }
  have hleM : fin3PairZero ⊔ fin3PairOne ≤ M := by
    refine sup_le ?_ ?_ <;> rw [le_iff] <;> intro x y f hf
    · exact hf.2.elim (fun hxy ↦ Or.inr ⟨hxy, hf.1⟩) Or.inl
    · exact hf.elim Or.inr fun ⟨_, hx, hy, _⟩ ↦ Or.inl ⟨hx, hy⟩
  -- Step 2: Form a label-`1` loop at `0` in the join and conjugate it to `2`.
  let s := SingleObj.star (Multiplicative (ZMod 2))
  let f₀ : (Codiscrete.mk (0 : Fin 3), s) ⟶ (Codiscrete.mk 1, s) :=
    ((), Multiplicative.ofAdd (0 : ZMod 2))
  let f₁ : (Codiscrete.mk (1 : Fin 3), s) ⟶ (Codiscrete.mk 0, s) :=
    ((), Multiplicative.ofAdd (1 : ZMod 2))
  let p : (Codiscrete.mk (0 : Fin 3), s) ⟶ (Codiscrete.mk 2, s) :=
    ((), Multiplicative.ofAdd (0 : ZMod 2))
  have hf₀ : f₀ ∈ (fin3PairZero ⊔ fin3PairOne).arrows _ _ :=
    (le_iff fin3PairZero _).mp le_sup_left ⟨rfl, Or.inr ⟨by decide, by decide⟩⟩
  have hf₁ : f₁ ∈ (fin3PairZero ⊔ fin3PairOne).arrows _ _ :=
    (le_iff fin3PairOne _).mp le_sup_right <|
      Or.inr ⟨by simp [Codiscrete.ext_iff], by decide, by decide, rfl⟩
  rcases (le_iff _ M).mp hleM (hN.conj p ((fin3PairZero ⊔ fin3PairOne).mul hf₀ hf₁)) with
      ⟨hx₂, _⟩ | ⟨_, hzero⟩
  · exact hx₂ rfl
  · change (0 : ZMod 2) + ((1 : ZMod 2) + 0) + -0 = 0 at hzero
    exact absurd hzero (by decide)

end Counterexamples

/-! ### 3. Normal Subgroupoid Congruences, Quotient Groupoids, and the Order Isomorphism -/

end Subgroupoid

section BundledCongruenceOrder
variable {C : Type u₁} [Category.{v₁} C]

/-- Partial order on bundled categorical congruences `{r : HomRel C // Congruence r}` given by
arrowwise implication `∀ ⦃x y⦄ ⦃f g : x ⟶ y⦄, r₁ f g → r₂ f g`. -/
instance instPartialOrderSubtypeCongruence :
    PartialOrder {r : HomRel C // Congruence r} where
  le r₁ r₂ := ∀ ⦃x y : C⦄ ⦃f g : x ⟶ y⦄, r₁.val f g → r₂.val f g
  le_refl _ _ _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := Subtype.ext <| by
    funext x y f g
    exact propext ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

/-- Arrowwise implication characterization of `≤` on bundled categorical congruences. -/
@[simp, grind =] theorem subtypeCongruence_le_iff {r₁ r₂ : {r : HomRel C // Congruence r}} :
    r₁ ≤ r₂ ↔ ∀ ⦃x y : C⦄ ⦃f g : x ⟶ y⦄, r₁.val f g → r₂.val f g := Iff.rfl

end BundledCongruenceOrder

namespace Subgroupoid

section NormalCongruence
variable {C : Type u₁} [Groupoid.{v₁} C]

/-- Parallel-arrow relation `∼_N` of `N : Subgroupoid C`: `f ≫ Groupoid.inv g ∈ N.arrows x x`. -/
@[expose] def homRel (N : Subgroupoid C) : HomRel C :=
  fun {x _} f g ↦ f ≫ Groupoid.inv g ∈ N.arrows x x

/-- Definitional unfolding of `Subgroupoid.homRel`. -/
theorem homRel_def (N : Subgroupoid C) :
    N.homRel = fun {x _} f g ↦ f ≫ Groupoid.inv g ∈ N.arrows x x := rfl

/-- Arrow characterization of `Subgroupoid.homRel`. -/
@[simp, grind =] theorem homRel_iff {N : Subgroupoid C} {x y : C} (f g : x ⟶ y) :
    N.homRel f g ↔ f ≫ Groupoid.inv g ∈ N.arrows x x := Iff.rfl

/-- `N.homRel` depends only on the isotropy loops of `N`: `N.disconnect.homRel = N.homRel`. -/
@[simp] theorem disconnect_homRel (N : Subgroupoid C) : N.disconnect.homRel = N.homRel := by
  funext x y f g
  exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- For normal `N`, `Groupoid.inv g ≫ f ∈ N.arrows y y ↔ f ≫ Groupoid.inv g ∈ N.arrows x x`. -/
theorem IsNormal.inv_comp_mem_iff {N : Subgroupoid C} (hN : N.IsNormal) {x y : C} (f g : x ⟶ y) :
    Groupoid.inv g ≫ f ∈ N.arrows y y ↔ f ≫ Groupoid.inv g ∈ N.arrows x x :=
  ⟨fun h ↦ by
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      IsIso.hom_inv_id_assoc] using hN.conj' g h,
   fun h ↦ by
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id_assoc] using hN.conj f h⟩

/-- Inversion symmetry `g ≫ Groupoid.inv f ∈ N.arrows x x ↔ f ≫ Groupoid.inv g ∈ N.arrows x x`. -/
theorem comp_inv_swap_mem_iff {N : Subgroupoid C} {x y : C} (f g : x ⟶ y) :
    g ≫ Groupoid.inv f ∈ N.arrows x x ↔ f ≫ Groupoid.inv g ∈ N.arrows x x :=
  ⟨fun h ↦ by simpa only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv] using N.inv h,
   fun h ↦ by simpa only [Groupoid.inv_eq_inv, IsIso.inv_comp, IsIso.inv_inv] using N.inv h⟩

/-- For normal `N`, `Groupoid.inv f ≫ g ∈ N.arrows y y ↔ f ≫ Groupoid.inv g ∈ N.arrows x x`. -/
theorem IsNormal.inv_comp_swap_mem_iff {N : Subgroupoid C} (hN : N.IsNormal) {x y : C}
    (f g : x ⟶ y) : Groupoid.inv f ≫ g ∈ N.arrows y y ↔ f ≫ Groupoid.inv g ∈ N.arrows x x :=
  (hN.inv_comp_mem_iff g f).trans (comp_inv_swap_mem_iff f g)

/-- Four-way equivalence characterizing `f ∼_N g` for a normal subgroupoid `N`. -/
theorem IsNormal.homRel_four_iff {N : Subgroupoid C} (hN : N.IsNormal) {x y : C} (f g : x ⟶ y) :
    (f ≫ Groupoid.inv g ∈ N.arrows x x ↔ Groupoid.inv g ≫ f ∈ N.arrows y y) ∧
      (f ≫ Groupoid.inv g ∈ N.arrows x x ↔ g ≫ Groupoid.inv f ∈ N.arrows x x) ∧
      (f ≫ Groupoid.inv g ∈ N.arrows x x ↔ Groupoid.inv f ≫ g ∈ N.arrows y y) :=
  ⟨(hN.inv_comp_mem_iff f g).symm, (comp_inv_swap_mem_iff f g).symm,
    (hN.inv_comp_swap_mem_iff f g).symm⟩

/-- For any normal subgroupoid `N`, `N.homRel` is a categorical congruence on `C`. -/
theorem IsNormal.congruence {N : Subgroupoid C} (hN : N.IsNormal) : Congruence N.homRel where
  comp_left {_ _ _} h {_ _} hf := by
    rw [homRel_iff] at hf ⊢
    simpa only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc] using hN.conj' h hf
  comp_right {_ _ _} {_ _} _ hf := by
    rw [homRel_iff] at hf ⊢
    simpa only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc]
      using hf
  equivalence {x _} :=
    { refl := fun f ↦ by
        rw [homRel_iff, Groupoid.comp_inv]
        exact hN.wide x
      symm := fun {f g} hfg ↦ by
        rw [homRel_iff] at hfg ⊢
        exact (comp_inv_swap_mem_iff f g).mpr hfg
      trans := fun {_ _ _} hfg hgh ↦ by
        rw [homRel_iff] at hfg hgh ⊢
        simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id_assoc]
          using N.mul hfg hgh }

/-- Quotient groupoid `C / N` of `C` by `N.homRel` (inheriting `CategoryTheory.Quotient.groupoid`).
-/
abbrev Quotient (N : Subgroupoid C) := CategoryTheory.Quotient N.homRel

/-- Canonical quotient functor `q_N : C ⥤ N.Quotient` into the quotient groupoid `C / N`. -/
@[expose] def quotientFunctor (N : Subgroupoid C) : C ⥤ N.Quotient :=
  CategoryTheory.Quotient.functor N.homRel

/-- Definitional unfolding of `Subgroupoid.quotientFunctor`. -/
theorem quotientFunctor_def (N : Subgroupoid C) :
    N.quotientFunctor = CategoryTheory.Quotient.functor N.homRel := rfl

/-- `N.quotientFunctor` is full on every hom-set. -/
instance instFullQuotientFunctor (N : Subgroupoid C) : (quotientFunctor N).Full :=
  CategoryTheory.Quotient.full_functor N.homRel

/-- `N.quotientFunctor` is essentially surjective. -/
instance instEssSurjQuotientFunctor (N : Subgroupoid C) : (quotientFunctor N).EssSurj :=
  CategoryTheory.Quotient.essSurj_functor N.homRel

/-- `N.quotientFunctor` is injective on objects. -/
theorem quotientFunctor_obj_injective (N : Subgroupoid C) :
    Function.Injective (quotientFunctor N).obj := fun _ _ h ↦ congrArg CategoryTheory.Quotient.as h

/-- When `N` is normal, two parallel arrows have equal images in `N.Quotient` iff `N.homRel f g`. -/
theorem quotientFunctor_map_eq_iff {N : Subgroupoid C} (hN : N.IsNormal) {x y : C} (f g : x ⟶ y) :
    (quotientFunctor N).map f = (quotientFunctor N).map g ↔ N.homRel f g := by
  have : Congruence N.homRel := hN.congruence
  exact CategoryTheory.Quotient.functor_map_eq_iff N.homRel f g

/-- For a normal subgroupoid `N`, the kernel of `N.quotientFunctor` equals `N.disconnect`. -/
theorem ker_quotientFunctor {N : Subgroupoid C} (hN : N.IsNormal) :
    ker (quotientFunctor N) = N.disconnect := by
  ext x y f
  rw [mem_ker_iff, mem_disconnect_arrows_iff]
  refine ⟨fun ⟨hobj, hmap⟩ ↦ ?_, fun ⟨hxy, hf⟩ ↦ ?_⟩
  · have hxy : x = y := quotientFunctor_obj_injective N hobj
    subst hxy
    simp only [eqToHom_refl] at hmap
    rw [← (quotientFunctor N).map_id x, quotientFunctor_map_eq_iff hN, homRel_iff,
      Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id] at hmap
    exact ⟨rfl, hmap⟩
  · subst hxy
    refine ⟨rfl, ?_⟩
    simp only [eqToHom_refl]
    rwa [← (quotientFunctor N).map_id x, quotientFunctor_map_eq_iff hN, homRel_iff,
      Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]

/-- When `N` is normal and totally disconnected, `ker (quotientFunctor N) = N`. -/
theorem ker_quotientFunctor_of_isTotallyDisconnected {N : Subgroupoid C} (hN : N.IsNormal)
    (hdisc : N.IsTotallyDisconnected) : ker (quotientFunctor N) = N :=
  (ker_quotientFunctor hN).trans (disconnect_eq_self_iff.mpr hdisc)

/-- Totally disconnected normal subgroupoid `K_r = ker (Quotient.functor r)` of a relation `r`. -/
@[expose] def ofCongruence (r : HomRel C) : Subgroupoid C :=
  ker (CategoryTheory.Quotient.functor r)

/-- Definitional unfolding of `Subgroupoid.ofCongruence`. -/
theorem ofCongruence_def (r : HomRel C) :
    ofCongruence r = ker (CategoryTheory.Quotient.functor r) := rfl

/-- Arrow characterization of `ofCongruence r` via `r f (eqToHom h)` when `[Congruence r]`. -/
@[simp, grind =] theorem mem_ofCongruence_arrows_iff (r : HomRel C) [Congruence r] {x y : C}
    (f : x ⟶ y) : f ∈ (ofCongruence r).arrows x y ↔ ∃ h : x = y, r f (eqToHom h) := by
  rw [ofCongruence_def, mem_ker_iff]
  refine ⟨fun ⟨hobj, hmap⟩ ↦ ?_, fun ⟨hxy, hr⟩ ↦ ?_⟩
  · have hxy : x = y := congrArg CategoryTheory.Quotient.as hobj
    subst hxy
    simp only [eqToHom_refl] at hmap
    rw [← (CategoryTheory.Quotient.functor r).map_id x,
      CategoryTheory.Quotient.functor_map_eq_iff r] at hmap
    exact ⟨rfl, hmap⟩
  · subst hxy
    refine ⟨rfl, ?_⟩
    simp only [eqToHom_refl] at hr ⊢
    rwa [← (CategoryTheory.Quotient.functor r).map_id x,
      CategoryTheory.Quotient.functor_map_eq_iff r]

/-- Loop-transport arrow characterization of `ofCongruence r`:
`f ∈ (ofCongruence r).arrows x y ↔ ∃ h : x = y, r (eqToHom h.symm ≫ f) (𝟙 y)`. -/
theorem mem_ofCongruence_arrows_iff_eqToHom_comp (r : HomRel C) [Congruence r] {x y : C}
    (f : x ⟶ y) :
    f ∈ (ofCongruence r).arrows x y ↔ ∃ h : x = y, r (eqToHom h.symm ≫ f) (𝟙 y) := by
  rw [mem_ofCongruence_arrows_iff]
  constructor <;> rintro ⟨rfl, hr⟩ <;>
    exact ⟨rfl, by simpa only [eqToHom_refl, Category.id_comp] using hr⟩

/-- `ofCongruence r` is a normal subgroupoid of `C`. -/
theorem ofCongruence_isNormal (r : HomRel C) : (ofCongruence r).IsNormal :=
  ker_isNormal (CategoryTheory.Quotient.functor r)

/-- `ofCongruence r` is totally disconnected. -/
theorem ofCongruence_isTotallyDisconnected (r : HomRel C) :
    (ofCongruence r).IsTotallyDisconnected := by
  rw [isTotallyDisconnected_iff]
  rintro x y ⟨f, hf⟩
  rw [ofCongruence_def, mem_ker_iff] at hf
  exact congrArg CategoryTheory.Quotient.as hf.1

/-- Right-inverse identity: the congruence attached to `ofCongruence r` recovers `r`. -/
@[simp] theorem ofCongruence_homRel (r : HomRel C) [Congruence r] :
    (ofCongruence r).homRel = r := by
  funext x y f g
  apply propext
  rw [homRel_iff, mem_ofCongruence_arrows_iff]
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hr ↦ ⟨rfl, ?_⟩⟩
  · simp only [eqToHom_refl] at hr
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp] using HomRel.comp_right g hr
  · simp only [eqToHom_refl]
    simpa only [Groupoid.comp_inv] using HomRel.comp_right (Groupoid.inv g) hr

/-- Left-inverse identity: for totally disconnected normal `N`, `ofCongruence N.homRel = N`. -/
@[simp] theorem ofCongruence_homRel_self {N : Subgroupoid C} (hN : N.IsNormal)
    (hdisc : N.IsTotallyDisconnected) : ofCongruence N.homRel = N :=
  ker_quotientFunctor_of_isTotallyDisconnected hN hdisc

/-- Explicit order isomorphism between totally disconnected normal subgroupoids of `C` and
categorical congruences on `C`. -/
@[expose] def totallyDisconnectedNormalOrderIsoCongruence :
    {N : Subgroupoid C // N.IsNormal ∧ N.IsTotallyDisconnected} ≃o
      {r : HomRel C // Congruence r} where
  toFun N := ⟨N.val.homRel, N.property.1.congruence⟩
  invFun r := ⟨ofCongruence r.val,
    ⟨ofCongruence_isNormal r.val, ofCongruence_isTotallyDisconnected r.val⟩⟩
  left_inv N := Subtype.ext (ofCongruence_homRel_self N.property.1 N.property.2)
  right_inv r := Subtype.ext (@ofCongruence_homRel C _ r.val r.property)
  map_rel_iff' {N₁ N₂} := by
    change (∀ ⦃x y : C⦄ ⦃f g : x ⟶ y⦄, N₁.val.homRel f g → N₂.val.homRel f g) ↔ N₁.val ≤ N₂.val
    rw [le_iff]
    refine ⟨fun h x y f hf ↦ ?_, fun h _ _ _ _ hfg ↦ h hfg⟩
    have hxy : x = y := (isTotallyDisconnected_iff N₁.val).mp N₁.property.2 x y ⟨f, hf⟩
    subst hxy
    have hrel : N₁.val.homRel f (𝟙 x) := by
      simpa only [homRel_iff, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id] using hf
    simpa only [homRel_iff, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id] using h hrel

/-- Underlying relation of `totallyDisconnectedNormalOrderIsoCongruence N`. -/
@[simp, grind =] theorem totallyDisconnectedNormalOrderIsoCongruence_apply_coe
    (N : {N : Subgroupoid C // N.IsNormal ∧ N.IsTotallyDisconnected}) :
    (totallyDisconnectedNormalOrderIsoCongruence N).val = N.val.homRel := rfl

/-- Underlying subgroupoid of `totallyDisconnectedNormalOrderIsoCongruence.symm r`. -/
@[simp, grind =] theorem totallyDisconnectedNormalOrderIsoCongruence_symm_apply_coe
    (r : {r : HomRel C // Congruence r}) :
    (totallyDisconnectedNormalOrderIsoCongruence.symm r).val = ofCongruence r.val := rfl

end NormalCongruence

/-! ### 4. Universal Quotient Factorization and the First Isomorphism Theorem for Groupoids -/

section FirstIsomorphism
variable {C : Type u₁} {D : Type u₂} [Groupoid.{v₁} C] [Groupoid.{v₂} D]

/-- A functor `Φ : C ⥤ D` respects `N.homRel` iff `N.disconnect ≤ Subgroupoid.ker Φ`. -/
theorem respects_homRel_iff_disconnect_le_ker {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D) :
    (∀ (x y : C) (f g : x ⟶ y), N.homRel f g → Φ.map f = Φ.map g) ↔ N.disconnect ≤ ker Φ := by
  have hwide := hN.wide
  rw [le_iff]
  refine ⟨fun h x y γ ⟨hxy, hγ⟩ ↦ ?_, fun h x y f g hfg ↦ ?_⟩
  · subst hxy
    rw [mem_ker_iff]
    refine ⟨rfl, ?_⟩
    simp only [eqToHom_refl]
    have hid : γ ≫ Groupoid.inv (𝟙 x) ∈ N.arrows x x := by
      simpa only [Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id]
        using N.mul hγ (N.inv (hwide x))
    rw [← Φ.map_id x]
    exact h x x γ (𝟙 x) hid
  · obtain ⟨_, hmap⟩ := (mem_ker_iff Φ (f ≫ Groupoid.inv g)).mp (h ⟨rfl, hfg⟩)
    simp only [eqToHom_refl, Groupoid.inv_eq_inv, Functor.map_comp, Functor.map_inv] at hmap
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
      using hmap =≫ Φ.map g

/-- Specialization of `respects_homRel_iff_disconnect_le_ker` when `N` is totally disconnected. -/
theorem respects_homRel_iff_le_ker_of_isTotallyDisconnected {N : Subgroupoid C} (hN : N.IsNormal)
    (hdisc : N.IsTotallyDisconnected) (Φ : C ⥤ D) :
    (∀ (x y : C) (f g : x ⟶ y), N.homRel f g → Φ.map f = Φ.map g) ↔ N ≤ ker Φ := by
  rw [respects_homRel_iff_disconnect_le_ker hN Φ, disconnect_eq_self_iff.mpr hdisc]

/-- Universal descended functor `N.Quotient ⥤ D` induced by `Φ : C ⥤ D` when
`N.disconnect ≤ Subgroupoid.ker Φ`. -/
@[expose] def quotientLift {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) : N.Quotient ⥤ D :=
  CategoryTheory.Quotient.lift N.homRel Φ ((respects_homRel_iff_disconnect_le_ker hN Φ).mpr hΦ)

/-- Definitional unfolding of `Subgroupoid.quotientLift`. -/
theorem quotientLift_def {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) :
    quotientLift hN Φ hΦ = CategoryTheory.Quotient.lift N.homRel Φ
      ((respects_homRel_iff_disconnect_le_ker hN Φ).mpr hΦ) := rfl

/-- Precomposing `quotientLift hN Φ hΦ` with `N.quotientFunctor` recovers `Φ`. -/
@[simp] theorem quotientFunctor_comp_quotientLift {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) : quotientFunctor N ⋙ quotientLift hN Φ hΦ = Φ :=
  CategoryTheory.Quotient.lift_spec N.homRel Φ _

/-- Uniqueness of universal quotient descent through `N.Quotient`. -/
theorem quotientLift_unique {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) (Ψ : N.Quotient ⥤ D) (hΨ : quotientFunctor N ⋙ Ψ = Φ) :
    Ψ = quotientLift hN Φ hΦ := CategoryTheory.Quotient.lift_unique N.homRel Φ _ Ψ hΨ

/-- Existence and uniqueness of the descended functor `N.Quotient ⥤ D` factoring `Φ`. -/
theorem existsUnique_quotientLift {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) : ∃! Ψ : N.Quotient ⥤ D, quotientFunctor N ⋙ Ψ = Φ :=
  ⟨quotientLift hN Φ hΦ, quotientFunctor_comp_quotientLift hN Φ hΦ, quotientLift_unique hN Φ hΦ⟩

/-- Object action of `quotientLift` on `N.quotientFunctor`. -/
@[simp, grind =] theorem quotientLift_obj {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) (x : C) :
    (quotientLift hN Φ hΦ).obj ((quotientFunctor N).obj x) = Φ.obj x := rfl

/-- Morphism action of `quotientLift` on `N.quotientFunctor`. -/
@[simp, grind =] theorem quotientLift_map {N : Subgroupoid C} (hN : N.IsNormal) (Φ : C ⥤ D)
    (hΦ : N.disconnect ≤ ker Φ) {x y : C} (f : x ⟶ y) :
    (quotientLift hN Φ hΦ).map ((quotientFunctor N).map f) = Φ.map f := rfl

/-- Canonical descended functor `(Subgroupoid.ker Φ).disconnect.Quotient ⥤ D` factoring an
arbitrary functor `Φ : C ⥤ D` between groupoids through its isotropy kernel. -/
@[expose] def kerLift (Φ : C ⥤ D) : (ker Φ).disconnect.Quotient ⥤ D :=
  quotientLift ((ker Φ).disconnect_normal (ker_isNormal Φ)) Φ
    (by rw [disconnect_idem]; exact disconnect_le (ker Φ))

/-- Definitional unfolding of `Subgroupoid.kerLift`. -/
theorem kerLift_def (Φ : C ⥤ D) :
    kerLift Φ = quotientLift ((ker Φ).disconnect_normal (ker_isNormal Φ)) Φ
      (by rw [disconnect_idem]; exact disconnect_le (ker Φ)) := rfl

/-- Precomposing `kerLift Φ` with `(ker Φ).disconnect.quotientFunctor` recovers `Φ`. -/
@[simp] theorem quotientFunctor_comp_kerLift (Φ : C ⥤ D) :
    quotientFunctor (ker Φ).disconnect ⋙ kerLift Φ = Φ :=
  quotientFunctor_comp_quotientLift _ Φ _

/-- Uniqueness of `kerLift Φ` among functors `(ker Φ).disconnect.Quotient ⥤ D` factoring `Φ`. -/
theorem kerLift_unique (Φ : C ⥤ D) (Ψ : (ker Φ).disconnect.Quotient ⥤ D)
    (hΨ : quotientFunctor (ker Φ).disconnect ⋙ Ψ = Φ) : Ψ = kerLift Φ :=
  quotientLift_unique _ Φ _ Ψ hΨ

/-- Object action of `kerLift Φ` on `(ker Φ).disconnect.quotientFunctor`. -/
@[simp, grind =] theorem kerLift_obj (Φ : C ⥤ D) (x : C) :
    (kerLift Φ).obj ((quotientFunctor (ker Φ).disconnect).obj x) = Φ.obj x := rfl

/-- Morphism action of `kerLift Φ` on `(ker Φ).disconnect.quotientFunctor`. -/
@[simp, grind =] theorem kerLift_map (Φ : C ⥤ D) {x y : C} (f : x ⟶ y) :
    (kerLift Φ).map ((quotientFunctor (ker Φ).disconnect).map f) = Φ.map f := rfl

/-- For any functor `Φ : C ⥤ D` between groupoids, `kerLift Φ` is faithful. -/
instance instFaithfulKerLift (Φ : C ⥤ D) : (kerLift Φ).Faithful where
  map_injective {u v} fbar gbar h := by
    obtain ⟨x, rfl⟩ : ∃ x : C, (quotientFunctor (ker Φ).disconnect).obj x = u := ⟨u.as, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y : C, (quotientFunctor (ker Φ).disconnect).obj y = v := ⟨v.as, rfl⟩
    obtain ⟨f, rfl⟩ := (quotientFunctor (ker Φ).disconnect).map_surjective fbar
    obtain ⟨g, rfl⟩ := (quotientFunctor (ker Φ).disconnect).map_surjective gbar
    rw [kerLift_map, kerLift_map] at h
    rw [quotientFunctor_map_eq_iff ((ker Φ).disconnect_normal (ker_isNormal Φ)),
      homRel_iff, mem_disconnect_arrows_iff, mem_ker_iff]
    exact ⟨rfl, rfl, by
      simp only [eqToHom_refl, Groupoid.inv_eq_inv, Functor.map_comp, Functor.map_inv, h,
        IsIso.hom_inv_id]⟩

/-- A functor `Φ : C ⥤ D` between groupoids is faithful if and only if
`(ker Φ).disconnect = Subgroupoid.discrete`. -/
theorem faithful_iff_ker_disconnect_eq_discrete (Φ : C ⥤ D) :
    Φ.Faithful ↔ (ker Φ).disconnect = discrete := by
  refine ⟨fun hF ↦ le_antisymm ?_
      (isWide_iff_discrete_le.mp ((ker Φ).disconnect_normal (ker_isNormal Φ)).toIsWide),
    fun hdisc ↦ ⟨fun {x y} f g hfg ↦ ?_⟩⟩
  · rw [le_iff]
    rintro x y γ ⟨rfl, hγ⟩
    obtain ⟨_, hmap⟩ := (mem_ker_iff Φ γ).mp hγ
    simp only [eqToHom_refl] at hmap
    rw [← Φ.map_id x] at hmap
    exact (mem_discrete_iff γ).mpr ⟨rfl, hF.map_injective hmap⟩
  · have hmem : f ≫ Groupoid.inv g ∈ discrete.arrows x x := hdisc ▸
      ⟨rfl, (mem_ker_iff Φ _).mpr ⟨rfl, by
        simp only [eqToHom_refl, Groupoid.inv_eq_inv, Functor.map_comp, Functor.map_inv, hfg,
          IsIso.hom_inv_id]⟩⟩
    obtain ⟨_, hcomp⟩ := (mem_discrete_iff _).mp hmem
    simp only [eqToHom_refl] at hcomp
    simpa only [Groupoid.inv_eq_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp] using hcomp =≫ g

/-- The vertex subgroup of `Subgroupoid.ker Φ` at any vertex `x` is normal in `x ⟶ x`. -/
instance instNormalVertexSubgroupKer (Φ : C ⥤ D) (x : C) :
    ((ker Φ).vertexSubgroup ((ker Φ).mem_objs_of_src ((ker_isNormal Φ).wide x))).Normal :=
  IsNormal.vertexSubgroup (ker Φ) (ker_isNormal Φ) x
    ((ker Φ).mem_objs_of_src ((ker_isNormal Φ).wide x))

/-- `(Φ.mapVertexGroup x).ker` equals the vertex subgroup of `Subgroupoid.ker Φ` at `x`. -/
theorem mapVertexGroup_ker (Φ : C ⥤ D) (x : C) :
    (Φ.mapVertexGroup x).ker =
      (ker Φ).vertexSubgroup ((ker Φ).mem_objs_of_src ((ker_isNormal Φ).wide x)) := by
  ext γ
  rw [MonoidHom.mem_ker, Functor.mapVertexGroup_apply]
  change Φ.map γ = 𝟙 (Φ.obj x) ↔ γ ∈ (ker Φ).arrows x x
  rw [mem_ker_iff]
  exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The vertex subgroup of `(ker Φ).disconnect` at `x` coincides with `(Φ.mapVertexGroup x).ker`. -/
theorem mapVertexGroup_ker_eq_disconnect_vertexSubgroup (Φ : C ⥤ D) (x : C) :
    (Φ.mapVertexGroup x).ker =
      (ker Φ).disconnect.vertexSubgroup
        ((ker Φ).disconnect.mem_objs_of_src
          (((ker Φ).disconnect_normal (ker_isNormal Φ)).wide x)) := by
  ext γ
  rw [mapVertexGroup_ker]
  exact ⟨fun h ↦ ⟨rfl, h⟩, fun h ↦ h.2⟩

/-- `Φ : C ⥤ D` is faithful iff every vertex-group homomorphism `Φ.mapVertexGroup x` has trivial
kernel. -/
theorem faithful_iff_forall_mapVertexGroup_ker_eq_bot (Φ : C ⥤ D) :
    Φ.Faithful ↔ ∀ x : C, (Φ.mapVertexGroup x).ker = ⊥ := by
  rw [faithful_iff_ker_disconnect_eq_discrete]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [mapVertexGroup_ker]
    ext γ
    rw [Subgroup.mem_bot]
    change γ ∈ (ker Φ).arrows x x ↔ γ = 𝟙 x
    rw [show (γ ∈ (ker Φ).arrows x x) ↔ γ ∈ (ker Φ).disconnect.arrows x x from
      ⟨fun hγ ↦ ⟨rfl, hγ⟩, fun hγ ↦ hγ.2⟩, h, mem_discrete_iff]
    exact ⟨fun ⟨_, hγ⟩ ↦ hγ, fun hγ ↦ ⟨rfl, hγ⟩⟩
  · ext x y γ
    rw [mem_disconnect_arrows_iff, mem_discrete_iff]
    refine ⟨fun ⟨hxy, hγ⟩ ↦ ?_,
      fun ⟨hxy, hγ⟩ ↦ by subst hxy hγ; exact ⟨rfl, (ker_isNormal Φ).wide x⟩⟩
    subst hxy
    exact ⟨rfl, Subgroup.mem_bot.mp (by rw [← h x, mapVertexGroup_ker]; exact hγ)⟩

/-- `Subgroupoid.ker Φ = discrete` iff `Φ` is faithful and `(ker Φ).IsTotallyDisconnected`. -/
theorem ker_eq_discrete_iff (Φ : C ⥤ D) :
    ker Φ = discrete ↔ Φ.Faithful ∧ (ker Φ).IsTotallyDisconnected := by
  rw [faithful_iff_ker_disconnect_eq_discrete, ← disconnect_eq_self_iff]
  have hdisc : (discrete : Subgroupoid C).disconnect = discrete := disconnect_eq_self_iff.mpr <| by
    rw [isTotallyDisconnected_iff]
    rintro x y ⟨f, hf⟩
    exact ((mem_discrete_iff f).mp hf).1
  exact ⟨fun h ↦ by rw [h]; exact ⟨hdisc, hdisc⟩, fun ⟨h₁, h₂⟩ ↦ h₂.symm.trans h₁⟩

/-- Whenever `Φ : C ⥤ D` is injective on objects, `Subgroupoid.ker Φ` is totally disconnected. -/
theorem ker_isTotallyDisconnected_of_obj_injective {Φ : C ⥤ D}
    (hinj : Function.Injective Φ.obj) : (ker Φ).IsTotallyDisconnected := by
  rw [isTotallyDisconnected_iff]
  rintro x y ⟨f, hf⟩
  exact hinj ((mem_ker_iff Φ f).mp hf).1

/-- If `Φ : C ⥤ D` is faithful and injective on objects, then `Subgroupoid.ker Φ = discrete`. -/
theorem ker_eq_discrete_of_faithful_of_obj_injective (Φ : C ⥤ D) [Φ.Faithful]
    (hinj : Function.Injective Φ.obj) : ker Φ = discrete :=
  (ker_eq_discrete_iff Φ).mpr ⟨inferInstance, ker_isTotallyDisconnected_of_obj_injective hinj⟩

/-- For normal `N` and `x : C`, `((quotientFunctor N).mapVertexGroup x).ker = N.vertexSubgroup _`.
-/
theorem mapVertexGroup_quotientFunctor_ker {N : Subgroupoid C} (hN : N.IsNormal) (x : C) :
    ((quotientFunctor N).mapVertexGroup x).ker =
      N.vertexSubgroup (N.mem_objs_of_src (hN.wide x)) := by
  rw [mapVertexGroup_ker]
  ext γ
  change γ ∈ (ker (quotientFunctor N)).arrows x x ↔ γ ∈ N.arrows x x
  rw [ker_quotientFunctor hN, mem_disconnect_arrows_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- `(quotientFunctor N).mapVertexGroup x` is surjective onto the quotient vertex group. -/
theorem mapVertexGroup_quotientFunctor_surjective (N : Subgroupoid C) (x : C) :
    Function.Surjective ((quotientFunctor N).mapVertexGroup x) :=
  fun u ↦ (quotientFunctor N).map_surjective u

/-- Vertex-group First Isomorphism Theorem for a normal subgroupoid `N` at `x : C`:
`(x ⟶ x) ⧸ N.vertexSubgroup _ ≃* ((quotientFunctor N).obj x ⟶ (quotientFunctor N).obj x)`. -/
@[expose] noncomputable def quotientVertexGroupMulEquiv {N : Subgroupoid C} (hN : N.IsNormal)
    (x : C) :
    @MulEquiv ((x ⟶ x) ⧸ N.vertexSubgroup (N.mem_objs_of_src (hN.wide x)))
      ((quotientFunctor N).obj x ⟶ (quotientFunctor N).obj x)
      (@QuotientGroup.Quotient.group _ _ _
        (IsNormal.vertexSubgroup N hN x (N.mem_objs_of_src (hN.wide x)))).toMul
      inferInstance :=
  @MulEquiv.trans _ _ _
    (@QuotientGroup.Quotient.group _ _ _
      (IsNormal.vertexSubgroup N hN x (N.mem_objs_of_src (hN.wide x)))).toMul
    inferInstance inferInstance
    (@QuotientGroup.quotientMulEquivOfEq _ _ _ _
      (IsNormal.vertexSubgroup N hN x (N.mem_objs_of_src (hN.wide x))) inferInstance
      (mapVertexGroup_quotientFunctor_ker hN x).symm)
    (QuotientGroup.quotientKerEquivOfRightInverse ((quotientFunctor N).mapVertexGroup x)
      Quot.out Quot.out_eq)

/-- Evaluation of `quotientVertexGroupMulEquiv` on quotient classes. -/
@[simp, grind =] theorem quotientVertexGroupMulEquiv_mk {N : Subgroupoid C} (hN : N.IsNormal)
    (x : C) (γ : x ⟶ x) :
    quotientVertexGroupMulEquiv hN x (QuotientGroup.mk γ) = (quotientFunctor N).map γ := rfl

/-- Vertex-group First Isomorphism Theorem for any groupoid functor `Φ : C ⥤ D` at `x : C`:
`(x ⟶ x) ⧸ (ker Φ).vertexSubgroup _ ≃* (Φ.mapVertexGroup x).range`. -/
@[expose] noncomputable def vertexGroupQuotientKerMulEquivRange (Φ : C ⥤ D) (x : C) :
    (x ⟶ x) ⧸ (ker Φ).vertexSubgroup ((ker Φ).mem_objs_of_src ((ker_isNormal Φ).wide x)) ≃*
      (Φ.mapVertexGroup x).range :=
  (QuotientGroup.quotientMulEquivOfEq (mapVertexGroup_ker Φ x).symm).trans
    (QuotientGroup.quotientKerEquivRange (Φ.mapVertexGroup x))

/-- Evaluation of `vertexGroupQuotientKerMulEquivRange` on quotient classes. -/
@[simp, grind =] theorem vertexGroupQuotientKerMulEquivRange_mk (Φ : C ⥤ D) (x : C) (γ : x ⟶ x) :
    (vertexGroupQuotientKerMulEquivRange Φ x (QuotientGroup.mk γ) : Φ.obj x ⟶ Φ.obj x) =
      Φ.map γ := rfl

/-- When `Φ : C ⥤ D` is full, `kerLift Φ` is full. -/
instance instFullKerLift (Φ : C ⥤ D) [Φ.Full] : (kerLift Φ).Full where
  map_surjective {u v} g := by
    obtain ⟨x⟩ := u
    obtain ⟨y⟩ := v
    obtain ⟨f, rfl⟩ := Φ.map_surjective g
    exact ⟨(quotientFunctor (ker Φ).disconnect).map f, kerLift_map Φ f⟩

/-- When `Φ : C ⥤ D` is essentially surjective, `kerLift Φ` is essentially surjective. -/
instance instEssSurjKerLift (Φ : C ⥤ D) [Φ.EssSurj] : (kerLift Φ).EssSurj where
  mem_essImage d :=
    ⟨(quotientFunctor (ker Φ).disconnect).obj (Φ.objPreimage d), ⟨Φ.objObjPreimageIso d⟩⟩

/-- Global First Isomorphism Theorem for groupoids: when `Φ : C ⥤ D` is full and essentially
surjective, `kerLift Φ : (ker Φ).disconnect.Quotient ⥤ D` is an equivalence of categories. -/
instance instIsEquivalenceKerLift (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj] :
    (kerLift Φ).IsEquivalence where

/-- Bundled equivalence `(ker Φ).disconnect.Quotient ≌ D` induced by a full and essentially
surjective functor `Φ : C ⥤ D` between groupoids. -/
@[expose] noncomputable def quotientKerDisconnectEquivalence (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj] :
    (ker Φ).disconnect.Quotient ≌ D := (kerLift Φ).asEquivalence

/-- The underlying functor of `quotientKerDisconnectEquivalence Φ` is `kerLift Φ`. -/
@[simp] theorem quotientKerDisconnectEquivalence_functor (Φ : C ⥤ D) [Φ.Full] [Φ.EssSurj] :
    (quotientKerDisconnectEquivalence Φ).functor = kerLift Φ := rfl

end FirstIsomorphism

end Subgroupoid
end CategoryTheory
