module

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.ForestPolynomial
public import Mathlib.Order.Partition.Finpartition

/-!
# Unique-Source Acyclic Orientations and the Greene–Zaslavsky Expansion

This module develops unique-source acyclic orientations $\mathrm{AO}(H, v)$, their count
`SimpleGraph.uniqueSourceAOCount` ($\mathrm{ao}(H, v)$), and the Greene–Zaslavsky vertex-partition
polynomial `SimpleGraph.acyclicExpansionPoly` ($A_G(X)$) with respect to an explicit vertex linear
order `linV : LinearOrder V` (with zero `[Fintype]`, `[DecidableEq]`, or `[DecidableRel]` binders on
the definitions), proving incoming-arc, reachability, and `Order.posetHeight` criteria, local
unique-source deletion–contraction, polynomial deletion–contraction at $\min(V)$, the
Greene–Zaslavsky theorem $A_G(X) = F_G(X)$, source invariance
$\mathrm{ao}(H, u) = \mathrm{ao}(H, v)$, and witnesses on `completeGraph (Fin 3)` and
`cycleGraph 4`.

## Main declarations

* `SimpleGraph.AcyclicOrientation.HasUniqueSource`, `SimpleGraph.uniqueSourceAOCount`,
  `SimpleGraph.comapVertexLinearOrder`, `SimpleGraph.acyclicExpansionPoly`,
  `SimpleGraph.acyclicExpansionPoly_eq_sum_finpartition`.
* `SimpleGraph.AcyclicOrientation.hasUniqueSource_iff_forall_ne_exists_adj`,
  `SimpleGraph.AcyclicOrientation.hasUniqueSource_iff_forall_reachable`,
  `SimpleGraph.AcyclicOrientation.HasUniqueSource.posetHeight_eq_one_iff`,
  `SimpleGraph.uniqueSourceAOCount_of_subsingleton`,
  `SimpleGraph.uniqueSourceAOCount_eq_zero_of_not_connected`,
  `SimpleGraph.Iso.uniqueSourceAOCount_eq`,
  `SimpleGraph.uniqueSourceAOCount_eq_deleteEdges_add_contractEdge`.
* `SimpleGraph.acyclicExpansionPoly_of_isEmpty`, `SimpleGraph.acyclicExpansionPoly_bot`,
  `SimpleGraph.acyclicExpansionPoly_of_forall_not_adj_min`, `SimpleGraph.contractVertexLinearOrder`,
  `SimpleGraph.acyclicExpansionPoly_eq_X_mul_contractEdge_add_deleteEdges`,
  `SimpleGraph.acyclicExpansionPoly_eq_forestPolynomial`,
  `SimpleGraph.chromaticPolynomial_eq_sum_finpartition_uniqueSourceAOCount`,
  `SimpleGraph.aeval_chromaticPolynomial_eq_pow_mul_acyclicExpansionPoly`,
  `SimpleGraph.uniqueSourceAOCount_eq_coeff_forestPolynomial`, `SimpleGraph.uniqueSourceAOCount_eq`.

## References

* Ferenc Bencs, Guus Regts, *Improved bounds on the zeros of the chromatic polynomial of graphs
  and claw-free graphs*, arXiv:2505.04366 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section Definitions
/-- An acyclic orientation `ρ` of `H` has *unique source* `v` (`ρ ∈ AO(H, v)`) if `v` is the
unique source vertex of `ρ.toDigraph`. -/
def AcyclicOrientation.HasUniqueSource {W : Type*} {H : SimpleGraph W}
    (ρ : H.AcyclicOrientation) (v : W) : Prop := ∀ w : W, ρ.toDigraph.IsSource w ↔ w = v

/-- Definitional expansion of `SimpleGraph.AcyclicOrientation.HasUniqueSource`. -/
theorem AcyclicOrientation.hasUniqueSource_def {W : Type*} {H : SimpleGraph W}
    (ρ : H.AcyclicOrientation) (v : W) :
    ρ.HasUniqueSource v = ∀ w : W, ρ.toDigraph.IsSource w ↔ w = v := rfl

/-- Characterization of `SimpleGraph.AcyclicOrientation.HasUniqueSource`. -/
@[simp, grind =] theorem AcyclicOrientation.hasUniqueSource_iff {W : Type*} {H : SimpleGraph W}
    {ρ : H.AcyclicOrientation} {v : W} :
    ρ.HasUniqueSource v ↔ ∀ w : W, ρ.toDigraph.IsSource w ↔ w = v := Iff.rfl

/-- Number $\mathrm{ao}(H, v) = |\mathrm{AO}(H, v)|$ of acyclic orientations of `H` with unique
source `v`. -/
noncomputable def uniqueSourceAOCount {W : Type*} (H : SimpleGraph W) (v : W) : ℕ :=
  Nat.card {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v}

/-- Definitional expansion of `SimpleGraph.uniqueSourceAOCount`. -/
theorem uniqueSourceAOCount_def {W : Type*} (H : SimpleGraph W) (v : W) :
    H.uniqueSourceAOCount v = Nat.card {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} := rfl

/-- Pull back an explicit vertex `LinearOrder` along an embedding `f : W ↪ V`. -/
@[instance_reducible] def comapVertexLinearOrder {V W : Type*} (linV : LinearOrder V)
    (f : W ↪ V) : LinearOrder W := @LinearOrder.lift' W V linV f f.injective

/-- Definitional expansion of `SimpleGraph.comapVertexLinearOrder`. -/
theorem comapVertexLinearOrder_def {V W : Type*} (linV : LinearOrder V) (f : W ↪ V) :
    comapVertexLinearOrder linV f = @LinearOrder.lift' W V linV f f.injective := rfl

/-- `le` characterization for `SimpleGraph.comapVertexLinearOrder`. -/
theorem comapVertexLinearOrder_le_iff {V W : Type*} (linV : LinearOrder V) (f : W ↪ V)
    (x y : W) : (comapVertexLinearOrder linV f).le x y ↔ linV.le (f x) (f y) := Iff.rfl

/-- `lt` characterization for `SimpleGraph.comapVertexLinearOrder`. -/
theorem comapVertexLinearOrder_lt_iff {V W : Type*} (linV : LinearOrder V) (f : W ↪ V)
    (x y : W) : (comapVertexLinearOrder linV f).lt x y ↔ linV.lt (f x) (f y) := Iff.rfl

/-- Greene–Zaslavsky vertex-partition unique-source polynomial
$A_G(X) = \sum_{\pi \in \mathcal{P}(V)} \prod_{S \in \pi} \mathrm{ao}(G[S], \min(S)) X^{|S| - 1}$
with respect to an explicit vertex linear order `linV` (`0` when `V` is infinite). -/
noncomputable def acyclicExpansionPoly {V : Type*} (G : SimpleGraph V)
    (linV : LinearOrder V) : Polynomial ℤ :=
  ∑ᶠ p : Σ ft : Fintype V,
      @Finpartition (Finset V) (@Finset.instLattice V linV.toDecidableEq) _ (@Finset.univ V ft),
    ∏ S ∈ (@Finpartition.parts (Finset V) (@Finset.instLattice V linV.toDecidableEq) _
        (@Finset.univ V p.1) p.2).attach,
      ((G.induce (S.val : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV S.val
            (@Finpartition.nonempty_of_mem_parts V linV.toDecidableEq _ p.2 S.val S.property),
          @Finset.min'_mem V linV S.val
            (@Finpartition.nonempty_of_mem_parts V linV.toDecidableEq _ p.2 S.val S.property)⟩ :
        Polynomial ℤ) * Polynomial.X ^ (S.val.card - 1)

/-- Definitional expansion of `SimpleGraph.acyclicExpansionPoly`. -/
theorem acyclicExpansionPoly_def {V : Type*} (G : SimpleGraph V) (linV : LinearOrder V) :
    G.acyclicExpansionPoly linV =
      ∑ᶠ p : Σ ft : Fintype V,
          @Finpartition (Finset V) (@Finset.instLattice V linV.toDecidableEq) _ (@Finset.univ V ft),
        ∏ S ∈ (@Finpartition.parts (Finset V) (@Finset.instLattice V linV.toDecidableEq) _
            (@Finset.univ V p.1) p.2).attach,
          ((G.induce (S.val : Set V)).uniqueSourceAOCount
            ⟨@Finset.min' V linV S.val
                (@Finpartition.nonempty_of_mem_parts V linV.toDecidableEq _ p.2
                  S.val S.property),
              @Finset.min'_mem V linV S.val
                (@Finpartition.nonempty_of_mem_parts V linV.toDecidableEq _ p.2
                  S.val S.property)⟩ :
            Polynomial ℤ) * Polynomial.X ^ (S.val.card - 1) := rfl

private def finpartitionCastDecEq {V : Type*} (d₁ d₂ : DecidableEq V) {u₁ u₂ : Finset V}
    (hu : u₁ = u₂) (π : @Finpartition (Finset V) (@Finset.instLattice V d₁) _ u₁) :
    @Finpartition (Finset V) (@Finset.instLattice V d₂) _ u₂ :=
  @Finpartition.ofExistsUnique V d₂ u₂
    (@Finpartition.parts (Finset V) (@Finset.instLattice V d₁) _ u₁ π)
    (fun p hp ↦ hu ▸ @Finpartition.subset V d₁ u₁ π p hp)
    (fun a ha ↦ @Finpartition.existsUnique_mem V d₁ u₁ π a (hu.symm ▸ ha))
    (@Finpartition.bot_notMem (Finset V) (@Finset.instLattice V d₁) _ u₁ π)

/-- Explicit `Finpartition` sum formula for `SimpleGraph.acyclicExpansionPoly` under any
`[Fintype V]` and `[DecidableEq V]` instances. -/
theorem acyclicExpansionPoly_eq_sum_finpartition {V : Type*} [ft : Fintype V] [de : DecidableEq V]
    (G : SimpleGraph V) (linV : LinearOrder V) :
    G.acyclicExpansionPoly linV = ∑ π : Finpartition (Finset.univ : Finset V),
      ∏ S ∈ π.parts.attach, ((G.induce (S.val : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV S.val (π.nonempty_of_mem_parts S.property),
          @Finset.min'_mem V linV S.val (π.nonempty_of_mem_parts S.property)⟩ : Polynomial ℤ) *
        Polynomial.X ^ (S.val.card - 1) := by
  have huniv : ∀ ft' : Fintype V, @Finset.univ V ft' = @Finset.univ V ft := fun _ ↦ by
    ext; simp [@Finset.mem_univ]
  let eqv : @Finpartition (Finset V) (@Finset.instLattice V de) _ (@Finset.univ V ft) ≃
      Σ ft' : Fintype V, @Finpartition (Finset V) (@Finset.instLattice V linV.toDecidableEq) _
        (@Finset.univ V ft') :=
    { toFun := fun π ↦ ⟨ft, finpartitionCastDecEq de linV.toDecidableEq rfl π⟩
      invFun := fun p ↦ finpartitionCastDecEq linV.toDecidableEq de (huniv p.1) p.2
      left_inv := fun _ ↦ by apply @Finpartition.ext (Finset V) (@Finset.instLattice V de); rfl
      right_inv := fun ⟨ft', _⟩ ↦ by
        cases Subsingleton.elim ft' ft; refine Sigma.ext rfl (heq_of_eq ?_)
        apply @Finpartition.ext (Finset V) (@Finset.instLattice V linV.toDecidableEq); rfl }
  let _ : Fintype (Σ ft' : Fintype V, @Finpartition (Finset V)
      (@Finset.instLattice V linV.toDecidableEq) _ (@Finset.univ V ft')) := Fintype.ofEquiv _ eqv
  rw [acyclicExpansionPoly_def, finsum_eq_sum_of_fintype, ← eqv.sum_comp]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ rfl
end Definitions

section BasicPropertiesAndLocalDC
namespace AcyclicOrientation
variable {W : Type*} {H : SimpleGraph W}
/-- If `ρ.HasUniqueSource v`, then `v` is a source of `ρ.toDigraph`. -/
theorem HasUniqueSource.isSource {ρ : H.AcyclicOrientation} {v : W} (h : ρ.HasUniqueSource v) :
    ρ.toDigraph.IsSource v := (h v).mpr rfl

/-- If `ρ.HasUniqueSource v`, any source of `ρ.toDigraph` equals `v`. -/
theorem HasUniqueSource.eq_of_isSource {ρ : H.AcyclicOrientation} {v w : W}
    (h : ρ.HasUniqueSource v) (hw : ρ.toDigraph.IsSource w) : w = v := (h w).mp hw

/-- Unique-source vertices of an acyclic orientation are unique. -/
theorem HasUniqueSource.unique {ρ : H.AcyclicOrientation} {u v : W}
    (hu : ρ.HasUniqueSource u) (hv : ρ.HasUniqueSource v) : u = v := hv.eq_of_isSource hu.isSource

private lemma isMin_inducedPoset_iff_isSource (ρ : H.AcyclicOrientation) (w : W) :
    IsMin (⟨w⟩ : ρ.InducedPoset) ↔ ρ.toDigraph.IsSource w := by
  rw [Digraph.isSource_iff]
  refine ⟨fun hmin u huw ↦ not_lt_of_ge (hmin (InducedPoset.mk_lt_mk_of_adj huw).le)
    (InducedPoset.mk_lt_mk_of_adj huw), fun hsrc y hyw ↦ (InducedPoset.ext
      ((Digraph.isSource_iff.mpr hsrc).eq_of_reflTransGen (InducedPoset.le_iff.mp hyw))).ge⟩

/-- Incoming-arc criterion for `SimpleGraph.AcyclicOrientation.HasUniqueSource` on `[Finite W]`. -/
theorem hasUniqueSource_iff_forall_ne_exists_adj [Finite W] {ρ : H.AcyclicOrientation} {v : W} :
    ρ.HasUniqueSource v ↔ ∀ w ≠ v, ∃ u, ρ.toDigraph.Adj u w := by
  rw [hasUniqueSource_iff]; refine ⟨fun h w hw ↦ ?_, fun hall ↦ ?_⟩
  · have hns : ¬ ρ.toDigraph.IsSource w := (h w).not.mpr hw
    rw [Digraph.isSource_iff] at hns; push Not at hns; exact hns
  · have _ : Nonempty W := ⟨v⟩; obtain ⟨s, hs⟩ := ρ.isAcyclic.exists_isSource
    have hsv : s = v := by by_contra hne; obtain ⟨u, hus⟩ := hall s hne; exact hs.not_adj u hus
    subst hsv; exact fun w ↦ ⟨fun hw ↦ by
      by_contra hne; obtain ⟨u, huw⟩ := hall w hne; exact hw.not_adj u huw, fun h ↦ h ▸ hs⟩

/-- Directed-reachability criterion for `HasUniqueSource` on `[Finite W]`. -/
theorem hasUniqueSource_iff_forall_reachable [Finite W] {ρ : H.AcyclicOrientation} {v : W} :
    ρ.HasUniqueSource v ↔ ∀ w, Relation.ReflTransGen ρ.toDigraph.Adj v w := by
  refine ⟨fun h w ↦ ?_, fun hreach ↦ ?_⟩
  · obtain ⟨s, hs_le, hs_min⟩ := (Set.toFinite (Set.Iic (⟨w⟩ : ρ.InducedPoset))).exists_minimal
      ⟨⟨w⟩, Set.mem_Iic.mpr le_rfl⟩
    exact h.eq_of_isSource ((isMin_inducedPoset_iff_isSource ρ s.toVertex).mp
      fun z hzs ↦ hs_min (hzs.trans hs_le) hzs) ▸ InducedPoset.le_iff.mp hs_le
  · rw [hasUniqueSource_iff]
    have hv_src : ρ.toDigraph.IsSource v := Digraph.isSource_iff.mpr fun u huv ↦
      ρ.isAcyclic v (Relation.TransGen.tail' (hreach u) huv)
    exact fun w ↦ ⟨fun hw ↦ (hw.eq_of_reflTransGen (hreach w)).symm, fun h ↦ h ▸ hv_src⟩

/-- Poset-height criterion for `HasUniqueSource`: on `[Finite W]`, `v` is the unique vertex of
height `1` in `ρ.InducedPoset`. -/
theorem HasUniqueSource.posetHeight_eq_one_iff [Finite W] {ρ : H.AcyclicOrientation} {v w : W}
    (h : ρ.HasUniqueSource v) :
    Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm w) = 1 ↔ w = v := by
  rw [InducedPoset.equivVertex_symm_apply, Order.posetHeight_eq_one_iff,
    isMin_inducedPoset_iff_isSource]; exact h w

/-- Adjacent vertices in `H` have distinct `Order.posetHeight` in `ρ.InducedPoset`. -/
theorem posetHeight_ne_of_adj [Finite W] (ρ : H.AcyclicOrientation) {u w : W} (hadj : H.Adj u w) :
    Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm u) ≠
      Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm w) := by
  rw [InducedPoset.equivVertex_symm_apply, InducedPoset.equivVertex_symm_apply]
  exact (ρ.adj_iff_or_rev.mp hadj).elim
    (fun h ↦ (Order.posetHeight_lt_of_lt (InducedPoset.mk_lt_mk_of_adj h)).ne)
    fun h ↦ (Order.posetHeight_lt_of_lt (InducedPoset.mk_lt_mk_of_adj h)).ne'

/-- Every vertex of height `> 1` in `ρ.InducedPoset` has an incoming arc from height one less. -/
theorem exists_adj_posetHeight_add_one [Finite W] (ρ : H.AcyclicOrientation) {w : W}
    (hw : 1 < Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm w)) :
    ∃ u : W, ρ.toDigraph.Adj u w ∧
      Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm u) + 1 =
        Order.posetHeight ρ.InducedPoset ((InducedPoset.equivVertex ρ).symm w) := by
  rw [InducedPoset.equivVertex_symm_apply] at hw
  obtain ⟨y, hylt, hyh⟩ := Order.exists_lt_posetHeight_add_one hw
  obtain ⟨u, hyu, huw⟩ := Relation.TransGen.tail'_iff.mp (InducedPoset.lt_iff.mp hylt)
  have hle : Order.posetHeight ρ.InducedPoset y ≤ Order.posetHeight ρ.InducedPoset ⟨u⟩ :=
    Order.posetHeight_mono (InducedPoset.le_iff.mpr hyu)
  have hlt : Order.posetHeight ρ.InducedPoset ⟨u⟩ < Order.posetHeight ρ.InducedPoset ⟨w⟩ :=
    Order.posetHeight_lt_of_lt (InducedPoset.mk_lt_mk_of_adj huw)
  refine ⟨u, huw, ?_⟩
  rw [InducedPoset.equivVertex_symm_apply, InducedPoset.equivVertex_symm_apply]; omega

/-- If `H` on `[Finite W]` admits an acyclic orientation with unique source `v`, `H` is connected.
-/
theorem HasUniqueSource.connected [Finite W] {ρ : H.AcyclicOrientation} {v : W}
    (h : ρ.HasUniqueSource v) : H.Connected := by
  have hreach := hasUniqueSource_iff_forall_reachable.mp h
  have hwalk : ∀ {a b : W}, Relation.ReflTransGen ρ.toDigraph.Adj a b → H.Reachable a b := by
    intro a b hab; induction hab with
    | refl => exact .refl _ | tail _ hxy ih => exact ih.trans (ρ.adj_of_toDigraph_adj hxy).reachable
  let _ : Nonempty W := ⟨v⟩
  exact Connected.mk fun x y ↦ (hwalk (hreach x)).symm.trans (hwalk (hreach y))
end AcyclicOrientation

/-- On a subsingleton vertex type, `H.uniqueSourceAOCount v = 1`. -/
@[simp] theorem uniqueSourceAOCount_of_subsingleton {W : Type*} [Subsingleton W]
    (H : SimpleGraph W) (v : W) : H.uniqueSourceAOCount v = 1 := by
  have hH : H = ⊥ := Subsingleton.elim _ _
  let _ : Unique {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} :=
    { default := ⟨⟨⊥, hH ▸ Digraph.isOrientationOf_bot_iff.mpr rfl, Digraph.isAcyclic_bot⟩,
        AcyclicOrientation.hasUniqueSource_iff.mpr fun w ↦
          ⟨fun _ ↦ Subsingleton.elim w v, fun _ ↦ Digraph.isSource_bot w⟩⟩
      uniq := fun ⟨ρ, _⟩ ↦ Subtype.ext <| AcyclicOrientation.ext <|
        Digraph.isOrientationOf_bot_iff.mp (hH ▸ ρ.isOrientationOf) }
  rw [uniqueSourceAOCount_def, Nat.card_unique]

/-- If `H` is disconnected on `[Finite W]`, then `H.uniqueSourceAOCount v = 0`. -/
theorem uniqueSourceAOCount_eq_zero_of_not_connected {W : Type*} [Finite W]
    {H : SimpleGraph W} {v : W} (h : ¬ H.Connected) : H.uniqueSourceAOCount v = 0 := by
  have _ : IsEmpty {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} :=
    ⟨fun ⟨_, hρ⟩ ↦ h hρ.connected⟩
  rw [uniqueSourceAOCount_def, Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty _›)]

private def mapAOPriv {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) (ρ : H₁.AcyclicOrientation) : H₂.AcyclicOrientation where
  toDigraph := ⟨fun x y ↦ ρ.toDigraph.Adj (f.symm x) (f.symm y)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by ext; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
        iff_false, not_and]; exact ρ.not_adj_symm, ?_⟩
    ext; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
    rw [← ρ.adj_iff_or_rev, ← f.symm.map_rel_iff]
  isAcyclic := (Digraph.Iso.isAcyclic_iff
    { toEquiv := f.toEquiv, map_rel_iff' := fun {a b} ↦ by
        change ρ.toDigraph.Adj (f.symm (f a)) (f.symm (f b)) ↔ _; simp }).mp ρ.isAcyclic

private lemma mapAOPriv_hasUniqueSource {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : H₁ ≃g H₂)
    {ρ : H₁.AcyclicOrientation} {v : W₁} (h : ρ.HasUniqueSource v) :
    (mapAOPriv f ρ).HasUniqueSource (f v) := by
  rw [AcyclicOrientation.hasUniqueSource_iff]; intro y; obtain ⟨w, rfl⟩ := f.surjective y
  have hsrc : (mapAOPriv f ρ).toDigraph.IsSource (f w) ↔ ρ.toDigraph.IsSource w := by
    rw [Digraph.isSource_iff, Digraph.isSource_iff]
    refine ⟨fun hw u huw ↦ hw (f u) (by
        change ρ.toDigraph.Adj (f.symm (f u)) (f.symm (f w)); simpa using huw), fun hw z hzw ↦ ?_⟩
    obtain ⟨u, rfl⟩ := f.surjective z
    exact hw u (by simpa using (show ρ.toDigraph.Adj (f.symm (f u)) (f.symm (f w)) from hzw))
  rw [hsrc, AcyclicOrientation.hasUniqueSource_iff.mp h w, f.injective.eq_iff]

/-- Graph isomorphisms preserve `SimpleGraph.uniqueSourceAOCount` (without finiteness). -/
theorem Iso.uniqueSourceAOCount_eq {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (f : H₁ ≃g H₂) (v : W₁) : H₁.uniqueSourceAOCount v = H₂.uniqueSourceAOCount (f v) := by
  let eqvAO : H₁.AcyclicOrientation ≃ H₂.AcyclicOrientation :=
    { toFun := mapAOPriv f, invFun := mapAOPriv f.symm
      left_inv := fun ρ ↦ by ext x y; change ρ.toDigraph.Adj (f.symm (f x)) _ ↔ _; simp
      right_inv := fun ρ ↦ by ext x y; change ρ.toDigraph.Adj (f (f.symm x)) _ ↔ _; simp }
  rw [uniqueSourceAOCount_def, uniqueSourceAOCount_def]
  exact Nat.card_congr <| Equiv.subtypeEquiv eqvAO fun ρ ↦
    ⟨mapAOPriv_hasUniqueSource f, fun h ↦ by
      have h' := mapAOPriv_hasUniqueSource f.symm h
      have hinv : mapAOPriv f.symm (eqvAO ρ) = ρ := eqvAO.left_inv ρ
      rwa [hinv, f.symm_apply_apply] at h'⟩

private lemma contractProj_eq_left_iff {W : Type*} {v w₀ x : W} :
    contractProj s(v, w₀) x = contractProj s(v, w₀) v ↔ x = v ∨ x = w₀ := by
  rw [contractProj_eq_iff, Sym2.eq_iff]
  refine ⟨?_, fun h ↦ h.elim Or.inl fun hxw ↦ Or.inr (Or.inr ⟨hxw, rfl⟩)⟩
  rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩) <;> [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl]

private lemma eq_of_contractProj_eq_of_ne {W : Type*} {v w₀ x y : W} (hxv : x ≠ v) (hxw : x ≠ w₀)
    (heq : contractProj s(v, w₀) x = contractProj s(v, w₀) y) : x = y :=
  (contractProj_eq_iff.mp heq).elim id fun hp ↦
    (Sym2.eq_iff.mp hp).elim (fun ⟨h1, _⟩ ↦ (hxv h1).elim) fun ⟨h1, _⟩ ↦ (hxw h1).elim

private noncomputable def deleteArcEquiv {W : Type*} {H : SimpleGraph W} {v w₀ : W}
    (hadj : H.Adj v w₀) : {ρ : H.AcyclicOrientation // ρ.HasUniqueSource v} ≃
      {ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation //
        ρ'.toDigraph.IsSource v ∧ ∀ z : W, ρ'.toDigraph.IsSource z → z = v ∨ z = w₀} := by
  have hne : v ≠ w₀ := hadj.ne
  let delD (D : Digraph W) : Digraph W := ⟨fun x y ↦ D.Adj x y ∧ ¬ (x = v ∧ y = w₀)⟩
  let insD (D' : Digraph W) : Digraph W := ⟨fun x y ↦ D'.Adj x y ∨ (x = v ∧ y = w₀)⟩
  have hdel_or : ∀ ρ : H.AcyclicOrientation, ρ.toDigraph.IsSource v →
      (delD ρ.toDigraph).IsOrientationOf (H.deleteEdges {s(v, w₀)}) := fun ρ hvs ↦ by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by ext; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
        iff_false, not_and]; exact fun h₁ h₂ ↦ ρ.not_adj_symm h₁.1 h₂.1, ?_⟩
    ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj, deleteEdges_adj,
      Set.mem_singleton_iff]
    change (ρ.toDigraph.Adj x y ∧ ¬ (x = v ∧ y = w₀)) ∨
      (ρ.toDigraph.Adj y x ∧ ¬ (y = v ∧ x = w₀)) ↔ H.Adj x y ∧ s(x, y) ≠ s(v, w₀)
    refine ⟨?_, fun ⟨hH, hs⟩ ↦ ?_⟩
    · rintro (⟨hxy, hn⟩ | ⟨hyx, hn⟩)
      · refine ⟨ρ.adj_of_toDigraph_adj hxy, fun hs ↦ ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
        exacts [hn ⟨hx, hy⟩, hvs.not_adj w₀ (hx ▸ hy ▸ hxy)]
      · refine ⟨(ρ.adj_of_toDigraph_adj hyx).symm, fun hs ↦ ?_⟩
        rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
        exacts [hvs.not_adj w₀ (hx ▸ hy ▸ hyx), hn ⟨hy, hx⟩]
    · rcases ρ.adj_iff_or_rev.mp hH with hxy | hyx
      exacts [Or.inl ⟨hxy, fun ⟨hx, hy⟩ ↦ hs (by rw [hx, hy])⟩,
        Or.inr ⟨hyx, fun ⟨hy, hx⟩ ↦ hs (by rw [hx, hy, Sym2.eq_swap])⟩]
  have hins_or : ∀ ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation,
      (insD ρ'.toDigraph).IsOrientationOf H := fun ρ' ↦ by
    have hnot₂ : ¬ ρ'.toDigraph.Adj w₀ v := fun h ↦
      (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj h)).2 Sym2.eq_swap
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro (hxy | ⟨rfl, rfl⟩) (hyx | ⟨hy, hx⟩)
      exacts [ρ'.not_adj_symm hxy hyx, hnot₂ (hx ▸ hy ▸ hxy), hnot₂ hyx, hne hy.symm]
    · ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      change (ρ'.toDigraph.Adj x y ∨ (x = v ∧ y = w₀)) ∨
        (ρ'.toDigraph.Adj y x ∨ (y = v ∧ x = w₀)) ↔ H.Adj x y
      refine ⟨?_, fun hH ↦ ?_⟩
      · rintro ((hxy | ⟨rfl, rfl⟩) | (hyx | ⟨rfl, rfl⟩))
        exacts [(deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hxy)).1, hadj,
          (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hyx)).1.symm, hadj.symm]
      · by_cases hs : s(x, y) = s(v, w₀)
        · rcases Sym2.eq_iff.mp hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
          exacts [Or.inl (Or.inr ⟨hx, hy⟩), Or.inr (Or.inr ⟨hy, hx⟩)]
        · exact (ρ'.adj_iff_or_rev.mp (deleteEdges_adj.mpr ⟨hH, hs⟩)).imp Or.inl Or.inl
  have hins_ac : ∀ ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation,
      ρ'.toDigraph.IsSource v → (insD ρ'.toDigraph).IsAcyclic := fun ρ' hv' ↦ by
    classical
    obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp ρ'.isAcyclic
    let emb : W ↪ ℕ ×ₗ W := ⟨fun x ↦ toLex (if x = v then 0 else 1, x),
      fun _ _ h ↦ congrArg (fun p ↦ (ofLex p).2) h⟩
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨comapVertexLinearOrder (@Prod.Lex.instLinearOrder ℕ W inferInstance l) emb, fun x y hxy ↦ ?_⟩
    change @LT.lt (ℕ ×ₗ W) (@Prod.Lex.instLinearOrder ℕ W inferInstance l).toLT
      (toLex (if x = v then 0 else 1, x)) (toLex (if y = v then 0 else 1, y))
    rw [@Prod.Lex.lt_iff ℕ W inferInstance l.toLT]
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · have hyv : y ≠ v := fun h ↦ hv'.not_adj x (h ▸ hxy)
      by_cases hxv : x = v <;> simp [hxv, hyv, hl hxy]
    · simp [hne.symm]
  refine
    { toFun := fun ⟨ρ, hρ⟩ ↦ ⟨⟨delD ρ.toDigraph, hdel_or ρ hρ.isSource,
          ρ.isAcyclic.anti fun _ _ h ↦ h.1⟩, hρ.isSource.anti fun _ _ h ↦ h.1, fun z hz ↦ by
        classical exact if hzw : z = w₀ then Or.inr hzw else Or.inl <| hρ.eq_of_isSource <|
          Digraph.isSource_iff.mpr fun u huz ↦ hz.not_adj u ⟨huz, fun h ↦ hzw h.2⟩⟩
      invFun := fun ⟨ρ', hv', hz'⟩ ↦ ⟨⟨insD ρ'.toDigraph, hins_or ρ', hins_ac ρ' hv'⟩,
        AcyclicOrientation.hasUniqueSource_iff.mpr fun z ↦
          ⟨fun hz ↦ (hz' z (hz.anti fun _ _ h ↦ Or.inl h)).resolve_right fun hzw ↦
            hz.not_adj v (Or.inr ⟨rfl, hzw⟩), fun h ↦ by
              subst h; exact Digraph.isSource_iff.mpr fun u hu ↦
                hu.elim (hv'.not_adj u) fun ⟨_, hvw⟩ ↦ hne hvw⟩⟩
      left_inv := fun ⟨ρ, hρ⟩ ↦ by
        apply Subtype.ext; ext x y
        change (ρ.toDigraph.Adj x y ∧ ¬ (x = v ∧ y = w₀)) ∨ (x = v ∧ y = w₀) ↔ ρ.toDigraph.Adj x y
        refine ⟨fun h ↦ h.elim And.left fun ⟨hx, hy⟩ ↦ ?_, fun h ↦ ?_⟩
        · rw [hx, hy]; exact (ρ.adj_iff_or_rev.mp hadj).resolve_right (hρ.isSource.not_adj w₀)
        · classical exact if hvw : x = v ∧ y = w₀ then Or.inr hvw else Or.inl ⟨h, hvw⟩
      right_inv := fun ⟨ρ', _, _⟩ ↦ by
        apply Subtype.ext; ext x y
        change (ρ'.toDigraph.Adj x y ∨ (x = v ∧ y = w₀)) ∧ ¬ (x = v ∧ y = w₀) ↔ ρ'.toDigraph.Adj x y
        refine ⟨fun ⟨h, hn⟩ ↦ h.resolve_right hn, fun h ↦ ⟨Or.inl h, fun ⟨hx, hy⟩ ↦ ?_⟩⟩
        rw [hx, hy] at h; exact (deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj h)).2 rfl }

private noncomputable def twoSourceContractEquiv {W : Type*} {H : SimpleGraph W} (v w₀ : W) :
    {ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation //
      ∀ z : W, ρ'.toDigraph.IsSource z ↔ z = v ∨ z = w₀} ≃
      {ρ : (H.contractEdge s(v, w₀)).AcyclicOrientation //
        ρ.HasUniqueSource (contractProj s(v, w₀) v)} := by
  let pushD (D' : Digraph W) : Digraph (Quotient (edgeSetoid s(v, w₀))) :=
    ⟨fun c₁ c₂ ↦ ∃ x y : W,
      D'.Adj x y ∧ contractProj s(v, w₀) x = c₁ ∧ contractProj s(v, w₀) y = c₂⟩
  let pullD (D : Digraph (Quotient (edgeSetoid s(v, w₀)))) : Digraph W :=
    ⟨fun x y ↦ (H.deleteEdges {s(v, w₀)}).Adj x y ∧
      D.Adj (contractProj s(v, w₀) x) (contractProj s(v, w₀) y)⟩
  have hne_vw : ∀ {x y : W}, contractProj s(v, w₀) x ≠ contractProj s(v, w₀) v →
      contractProj s(v, w₀) x = contractProj s(v, w₀) y → x = y := fun hnot heq ↦
    eq_of_contractProj_eq_of_ne (fun h ↦ hnot (contractProj_eq_left_iff.mpr (Or.inl h)))
      (fun h ↦ hnot (contractProj_eq_left_iff.mpr (Or.inr h))) heq
  have hpush_src : ∀ (ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation),
      (∀ z : W, ρ'.toDigraph.IsSource z ↔ z = v ∨ z = w₀) →
      (pushD ρ'.toDigraph).IsSource (contractProj s(v, w₀) v) := fun ρ' hsrc ↦
    Digraph.isSource_iff.mpr fun _ ⟨x, y, hxy, _, hyv⟩ ↦
      ((hsrc y).mpr (contractProj_eq_left_iff.mp hyv)).not_adj x hxy
  have hpush_or : ∀ (ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation),
      (∀ z : W, ρ'.toDigraph.IsSource z ↔ z = v ∨ z = w₀) →
      (pushD ρ'.toDigraph).IsOrientationOf (H.contractEdge s(v, w₀)) := fun ρ' hsrc ↦ by
    have hv_src := hpush_src ρ' hsrc
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]; refine ⟨?_, ?_⟩
    · ext; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro ⟨x₁, y₁, h₁, rfl, rfl⟩ ⟨x₂, y₂, h₂, hx₂, hy₂⟩
      have hx₁ : contractProj s(v, w₀) x₁ ≠ contractProj s(v, w₀) v := fun h ↦
        hv_src.not_adj _ ⟨x₂, y₂, h₂, rfl, hy₂.trans h⟩
      have hy₁ : contractProj s(v, w₀) y₁ ≠ contractProj s(v, w₀) v := fun h ↦
        hv_src.not_adj _ ⟨x₁, y₁, h₁, rfl, h⟩
      exact ρ'.not_adj_symm h₁ (hne_vw hx₁ hy₂.symm ▸ hne_vw hy₁ hx₂.symm ▸ h₂)
    · ext c₁ c₂; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj,
        contractEdge_adj_iff]; constructor
      · rintro (⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hyx, rfl, rfl⟩)
        · obtain ⟨hH, hs⟩ := deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hxy)
          exact ⟨fun hp ↦ hs ((contractProj_eq_iff.mp hp).resolve_left hH.ne), x, y, hH, rfl, rfl⟩
        · obtain ⟨hH, hs⟩ := deleteEdges_adj.mp (ρ'.adj_of_toDigraph_adj hyx)
          exact ⟨fun hp ↦ hs (Sym2.eq_swap.trans
            ((contractProj_eq_iff.mp hp).resolve_left hH.symm.ne)), y, x, hH.symm, rfl, rfl⟩
      · rintro ⟨hcne, x, y, hH, rfl, rfl⟩
        have hs : s(x, y) ≠ s(v, w₀) := fun h ↦ hcne (contractProj_eq_iff.mpr (Or.inr h))
        rcases ρ'.adj_iff_or_rev.mp (deleteEdges_adj.mpr ⟨hH, hs⟩) with hxy | hyx
        exacts [Or.inl ⟨x, y, hxy, rfl, rfl⟩, Or.inr ⟨y, x, hyx, rfl, rfl⟩]
  have hpush_ac : ∀ (ρ' : (H.deleteEdges {s(v, w₀)}).AcyclicOrientation),
      (∀ z : W, ρ'.toDigraph.IsSource z ↔ z = v ∨ z = w₀) →
      (pushD ρ'.toDigraph).IsAcyclic := fun ρ' hsrc ↦ by
    classical
    obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp ρ'.isAcyclic
    let fn (x : W) : ℕ ×ₗ W := if x = v ∨ x = w₀ then toLex (0, v) else toLex (1, x)
    have hfn_wd : ∀ x y : W, (edgeSetoid s(v, w₀)).r x y → fn x = fn y := by
      intro x y hxy; rcases hxy with rfl | hp
      · rfl
      · rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fn]
    let emb : Quotient (edgeSetoid s(v, w₀)) ↪ ℕ ×ₗ W :=
      ⟨Quotient.lift fn hfn_wd, fun c₁ c₂ heq ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
        change fn x = fn y at heq
        by_cases hx : x = v ∨ x = w₀ <;> by_cases hy : y = v ∨ y = w₀
        · exact (contractProj_eq_left_iff.mpr hx).trans (contractProj_eq_left_iff.mpr hy).symm
        · simp only [fn, hx, hy, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
            zero_ne_one, false_and] at heq
        · simp only [fn, hx, hy, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
            one_ne_zero, false_and] at heq
        · simp only [fn, hx, hy, ↓reduceIte, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
            true_and] at heq
          exact congrArg _ heq⟩
    refine Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨comapVertexLinearOrder (@Prod.Lex.instLinearOrder ℕ W inferInstance l) emb, ?_⟩
    rintro c₁ c₂ ⟨x, y, hxy, rfl, rfl⟩
    have hy : ¬ (y = v ∨ y = w₀) := fun h ↦ ((hsrc y).mpr h).not_adj x hxy
    change @LT.lt (ℕ ×ₗ W) (@Prod.Lex.instLinearOrder ℕ W inferInstance l).toLT (fn x) (fn y)
    rw [@Prod.Lex.lt_iff ℕ W inferInstance l.toLT]
    by_cases hx : x = v ∨ x = w₀ <;> simp [fn, hx, hy, hl hxy]
  have hpull_or : ∀ ρ : (H.contractEdge s(v, w₀)).AcyclicOrientation,
      (pullD ρ.toDigraph).IsOrientationOf (H.deleteEdges {s(v, w₀)}) := fun ρ ↦ by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨by ext; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj,
        iff_false, not_and]; exact fun h₁ h₂ ↦ ρ.not_adj_symm h₁.2 h₂.2, ?_⟩
    ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
    change ((H.deleteEdges {s(v, w₀)}).Adj x y ∧
      ρ.toDigraph.Adj (contractProj s(v, w₀) x) (contractProj s(v, w₀) y)) ∨
      ((H.deleteEdges {s(v, w₀)}).Adj y x ∧
      ρ.toDigraph.Adj (contractProj s(v, w₀) y) (contractProj s(v, w₀) x)) ↔
      (H.deleteEdges {s(v, w₀)}).Adj x y
    refine ⟨fun h ↦ h.elim And.left fun h₂ ↦ h₂.1.symm, fun hxy ↦ ?_⟩
    obtain ⟨hH, hs⟩ := deleteEdges_adj.mp hxy
    exact (ρ.adj_iff_or_rev.mp <| contractEdge_adj_iff.mpr
      ⟨fun hp ↦ hs ((contractProj_eq_iff.mp hp).resolve_left hH.ne), x, y, hH, rfl, rfl⟩).imp
      (fun h₁ ↦ ⟨hxy, h₁⟩) fun h₂ ↦ ⟨hxy.symm, h₂⟩
  refine
    { toFun := fun ⟨ρ', hsrc⟩ ↦ ⟨⟨pushD ρ'.toDigraph, hpush_or ρ' hsrc, hpush_ac ρ' hsrc⟩,
        AcyclicOrientation.hasUniqueSource_iff.mpr fun c ↦
          ⟨fun hc ↦ by
            obtain ⟨z, rfl⟩ := Quotient.exists_rep c
            exact contractProj_eq_left_iff.mpr ((hsrc z).mp <| Digraph.isSource_iff.mpr
              fun u huz ↦ hc.not_adj _ ⟨u, z, huz, rfl, rfl⟩), fun h ↦ h ▸ hpush_src ρ' hsrc⟩⟩
      invFun := fun ⟨ρ, hρ⟩ ↦ ⟨⟨pullD ρ.toDigraph, hpull_or ρ,
          Digraph.Hom.isAcyclic_of_codomain ⟨contractProj s(v, w₀), fun h ↦ h.2⟩ ρ.isAcyclic⟩,
        fun z ↦ ⟨fun hz ↦ by
          by_contra hnot
          have hns : ¬ ρ.toDigraph.IsSource (contractProj s(v, w₀) z) :=
            (AcyclicOrientation.hasUniqueSource_iff.mp hρ _).not.mpr
              (mt contractProj_eq_left_iff.mp hnot)
          rw [Digraph.isSource_iff] at hns; push Not at hns; obtain ⟨c, hcz⟩ := hns
          obtain ⟨hcne, a, b, hab, rfl, hbz⟩ := contractEdge_adj_iff.mp (ρ.adj_of_toDigraph_adj hcz)
          have hbeq : z = b := hne_vw (mt contractProj_eq_left_iff.mp hnot) hbz.symm
          subst hbeq; exact hz.not_adj a ⟨deleteEdges_adj.mpr ⟨hab, fun h ↦
            hcne (contractProj_eq_iff.mpr (Or.inr h))⟩, hcz⟩,
          fun hzv ↦ Digraph.isSource_iff.mpr fun u ⟨_, hu⟩ ↦
            hρ.isSource.not_adj _ ((contractProj_eq_left_iff.mpr hzv) ▸ hu)⟩⟩
      left_inv := fun ⟨ρ', hsrc⟩ ↦ by
        apply Subtype.ext; ext x y
        change (H.deleteEdges {s(v, w₀)}).Adj x y ∧
          (∃ a b : W, ρ'.toDigraph.Adj a b ∧ contractProj s(v, w₀) a = contractProj s(v, w₀) x ∧
            contractProj s(v, w₀) b = contractProj s(v, w₀) y) ↔ ρ'.toDigraph.Adj x y
        refine ⟨fun ⟨hxy, a, b, hab, hax, hby⟩ ↦ ?_, fun hxy ↦
          ⟨ρ'.adj_of_toDigraph_adj hxy, x, y, hxy, rfl, rfl⟩⟩
        have hb_not : ¬ (b = v ∨ b = w₀) := fun h ↦ ((hsrc b).mpr h).not_adj a hab
        have hby_eq : y = b := hne_vw
          (fun hy ↦ hb_not (contractProj_eq_left_iff.mp (hby.trans hy))) hby.symm
        subst hby_eq; classical
        exact if hxv : x = v ∨ x = w₀ then
          (ρ'.adj_iff_or_rev.mp hxy).resolve_right (((hsrc x).mpr hxv).not_adj y)
        else hne_vw (mt contractProj_eq_left_iff.mp hxv) hax.symm ▸ hab
      right_inv := fun ⟨ρ, _⟩ ↦ by
        apply Subtype.ext; ext c₁ c₂
        change (∃ x y : W, ((H.deleteEdges {s(v, w₀)}).Adj x y ∧
          ρ.toDigraph.Adj (contractProj s(v, w₀) x) (contractProj s(v, w₀) y)) ∧
          contractProj s(v, w₀) x = c₁ ∧ contractProj s(v, w₀) y = c₂) ↔ ρ.toDigraph.Adj c₁ c₂
        refine ⟨fun ⟨_, _, ⟨_, h⟩, hx, hy⟩ ↦ hx ▸ hy ▸ h, fun h ↦ ?_⟩
        obtain ⟨hcne, x, y, hab, hx, hy⟩ := contractEdge_adj_iff.mp (ρ.adj_of_toDigraph_adj h)
        exact ⟨x, y, ⟨deleteEdges_adj.mpr ⟨hab, fun heq ↦
          hcne (hx.symm.trans ((contractProj_eq_iff.mpr (Or.inr heq)).trans hy))⟩,
          hx.symm ▸ hy.symm ▸ h⟩, hx, hy⟩ }

/-- Local unique-source deletion–contraction: for any edge `H.Adj v w₀` incident to `v` on `[Finite
W]`, $\mathrm{ao}(H, v) = \mathrm{ao}(H \setminus \{v, w_0\}, v) +
\mathrm{ao}(H / \{v, w_0\}, \bar{v})$. -/
theorem uniqueSourceAOCount_eq_deleteEdges_add_contractEdge {W : Type*} [Finite W]
    (H : SimpleGraph W) {v w₀ : W} (hadj : H.Adj v w₀) :
    H.uniqueSourceAOCount v = (H.deleteEdges {s(v, w₀)}).uniqueSourceAOCount v +
      (H.contractEdge s(v, w₀)).uniqueSourceAOCount (contractProj s(v, w₀) v) := by
  classical
  let H' := H.deleteEdges {s(v, w₀)}
  let eqvBranch : {ρ' : H'.AcyclicOrientation //
        ρ'.toDigraph.IsSource v ∧ ∀ z : W, ρ'.toDigraph.IsSource z → z = v ∨ z = w₀} ≃
      {ρ' : H'.AcyclicOrientation // ρ'.HasUniqueSource v} ⊕
      {ρ' : H'.AcyclicOrientation // ∀ z : W, ρ'.toDigraph.IsSource z ↔ z = v ∨ z = w₀} :=
    { toFun := fun ⟨ρ', hv, hz⟩ ↦ if hw : ρ'.toDigraph.IsSource w₀ then
          Sum.inr ⟨ρ', fun z ↦ ⟨hz z, fun h ↦ h.elim (fun hzv ↦ hzv ▸ hv) (fun hzw ↦ hzw ▸ hw)⟩⟩
        else Sum.inl ⟨ρ', AcyclicOrientation.hasUniqueSource_iff.mpr fun z ↦
          ⟨fun hzs ↦ (hz z hzs).resolve_right fun hzw ↦ hw (hzw ▸ hzs), fun hzv ↦ hzv ▸ hv⟩⟩
      invFun := Sum.elim (fun ⟨ρ', h⟩ ↦ ⟨ρ', h.isSource, fun z hz ↦ Or.inl (h.eq_of_isSource hz)⟩)
        fun ⟨ρ', h⟩ ↦ ⟨ρ', (h v).mpr (Or.inl rfl), fun z hz ↦ (h z).mp hz⟩
      left_inv := fun ⟨ρ', _, _⟩ ↦ by by_cases hw : ρ'.toDigraph.IsSource w₀ <;> simp [hw]
      right_inv := by
        rintro (⟨ρ', h⟩ | ⟨ρ', h⟩)
        · simp [show ¬ ρ'.toDigraph.IsSource w₀ from fun hw ↦ hadj.ne (h.eq_of_isSource hw).symm]
        · simp [(h w₀).mpr (Or.inr rfl)] }
  let _ : Finite (Quotient (edgeSetoid s(v, w₀))) := Finite.of_surjective _ Quot.mk_surjective
  rw [uniqueSourceAOCount_def, uniqueSourceAOCount_def, uniqueSourceAOCount_def,
    Nat.card_congr ((deleteArcEquiv hadj).trans
      (eqvBranch.trans (Equiv.sumCongr (Equiv.refl _) (twoSourceContractEquiv v w₀)))),
    Nat.card_sum]

/-- Dot-notation alias of `SimpleGraph.uniqueSourceAOCount_eq_deleteEdges_add_contractEdge`. -/
theorem Adj.uniqueSourceAOCount_eq_deleteEdges_add_contractEdge {W : Type*} [Finite W]
    {H : SimpleGraph W} {v w₀ : W} (hadj : H.Adj v w₀) :
    H.uniqueSourceAOCount v = (H.deleteEdges {s(v, w₀)}).uniqueSourceAOCount v +
      (H.contractEdge s(v, w₀)).uniqueSourceAOCount (contractProj s(v, w₀) v) :=
  SimpleGraph.uniqueSourceAOCount_eq_deleteEdges_add_contractEdge H hadj

/-- When `s(v, w₀)` is a bridge of `H` (`H.Adj v w₀`), $\mathrm{ao}(H, v) =
\mathrm{ao}(H / \{v, w_0\}, \bar{v})$. -/
theorem uniqueSourceAOCount_eq_contractEdge_of_isBridge {W : Type*} [Finite W]
    (H : SimpleGraph W) {v w₀ : W} (hadj : H.Adj v w₀) (hb : H.IsBridge s(v, w₀)) :
    H.uniqueSourceAOCount v =
      (H.contractEdge s(v, w₀)).uniqueSourceAOCount (contractProj s(v, w₀) v) := by
  rw [uniqueSourceAOCount_eq_deleteEdges_add_contractEdge H hadj,
    uniqueSourceAOCount_eq_zero_of_not_connected
      (fun hc ↦ (isBridge_iff.mp hb) (hc.preconnected v w₀)), zero_add]
end BasicPropertiesAndLocalDC

section PolynomialRecursionAndGreeneZaslavsky
private noncomputable def blockTerm {V : Type*} (G : SimpleGraph V) (linV : LinearOrder V)
    (S : Finset V) : Polynomial ℤ :=
  if hS : S.Nonempty then ((G.induce (S : Set V)).uniqueSourceAOCount
    ⟨@Finset.min' V linV S hS, @Finset.min'_mem V linV S hS⟩ : Polynomial ℤ) *
    Polynomial.X ^ (S.card - 1) else 1

private lemma acyclicExpansionPoly_eq_sum_prod_blockTerm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (linV : LinearOrder V) : G.acyclicExpansionPoly linV =
      ∑ π : Finpartition (Finset.univ : Finset V), ∏ S ∈ π.parts, blockTerm G linV S := by
  rw [acyclicExpansionPoly_eq_sum_finpartition]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [← Finset.prod_attach π.parts (blockTerm G linV)]; refine Finset.prod_congr rfl fun S _ ↦ ?_
  have hne : S.val.Nonempty := π.nonempty_of_mem_parts S.property
  simp only [blockTerm, hne, ↓reduceDIte]

private lemma blockTerm_singleton {V : Type*} (G : SimpleGraph V) (linV : LinearOrder V) (u : V) :
    blockTerm G linV {u} = 1 := by
  let _ : Subsingleton ({u} : Finset V) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext
    ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)⟩
  simp [blockTerm, Finset.singleton_nonempty u]

private lemma blockTerm_congr_induce {V : Type*} {G₁ G₂ : SimpleGraph V} (linV : LinearOrder V)
    {S : Finset V} (h : G₁.induce (S : Set V) = G₂.induce (S : Set V)) :
    blockTerm G₁ linV S = blockTerm G₂ linV S := by
  by_cases hS : S.Nonempty <;> simp only [blockTerm, hS, ↓reduceDIte, h]

private lemma finset_min'_map_emb {V W : Type*} (linV : LinearOrder V) (f : W ↪ V)
    {T : Finset W} (hT : T.Nonempty) : @Finset.min' V linV (T.map f) hT.map =
      f (@Finset.min' W (comapVertexLinearOrder linV f) T hT) := by
  let linW := comapVertexLinearOrder linV f; let m := @Finset.min' W linW T hT
  refine @le_antisymm V linV.toPartialOrder _ _
    (@Finset.min'_le V linV (T.map f) (f m)
      (Finset.mem_map_of_mem f (@Finset.min'_mem W linW T hT)))
    (@Finset.le_min' V linV (T.map f) hT.map (f m) fun y hy ↦ ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy; exact @Finset.min'_le W linW T x hx

private lemma blockTerm_comap {V W : Type*} (G : SimpleGraph V) (linV : LinearOrder V)
    (f : W ↪ V) (T : Finset W) :
    blockTerm (G.comap f) (comapVertexLinearOrder linV f) T = blockTerm G linV (T.map f) := by
  by_cases hT : T.Nonempty
  · have hTm : (T.map f).Nonempty := hT.map
    simp only [blockTerm, hT, hTm, ↓reduceDIte, Finset.card_map]; congr 1; congr 1
    let iso : (G.comap f).induce (T : Set W) ≃g G.induce ((T.map f : Finset V) : Set V) :=
      { toEquiv := ⟨fun x ↦ ⟨f x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem f x.property)⟩,
          fun y ↦ ⟨(Finset.mem_map.mp y.property).choose,
            (Finset.mem_map.mp y.property).choose_spec.1⟩,
          fun x ↦ Subtype.ext (f.injective (Finset.mem_map.mp
            (Finset.mem_coe.mpr (Finset.mem_map_of_mem f x.property))).choose_spec.2),
          fun y ↦ Subtype.ext (Finset.mem_map.mp y.property).choose_spec.2⟩
        map_rel_iff' := Iff.rfl }
    rw [iso.uniqueSourceAOCount_eq]
    exact congrArg _ (Subtype.ext (finset_min'_map_emb linV f hT).symm)
  · simp only [blockTerm, hT, show ¬ (T.map f).Nonempty from fun h ↦ hT (Finset.map_nonempty.mp h),
      ↓reduceDIte]

private lemma finpartition_univ_eq_iff_part_eq {α : Type*} [Fintype α] [DecidableEq α]
    {P Q : Finpartition (Finset.univ : Finset α)} : P = Q ↔ ∀ x : α, P.part x = Q.part x := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Finpartition.ext_iff.mpr ?_⟩
  ext S; refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hS
    exact P.part_eq_of_mem hS hx ▸ h x ▸ Q.part_mem.mpr (Finset.mem_univ x)
  · obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hS
    exact Q.part_eq_of_mem hS hx ▸ (h x).symm ▸ P.part_mem.mpr (Finset.mem_univ x)

private lemma exists_contractProj_rep {W : Type*} (e : Sym2 W) (c : Quotient (edgeSetoid e)) :
    ∃ x : W, contractProj e x = c := Quotient.exists_rep c

private lemma sum_parts_card_sub_one {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (Finset.univ : Finset α)) :
    (∑ S ∈ π.parts, (S.card - 1)) = Fintype.card α - π.parts.card := by
  have hadd : (∑ S ∈ π.parts, (S.card - 1)) + π.parts.card = ∑ S ∈ π.parts, S.card := by
    rw [show π.parts.card = ∑ _ ∈ π.parts, 1 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S hS ↦
      Nat.sub_add_cancel (Finset.one_le_card.mpr (π.nonempty_of_mem_parts hS))
  have htot : (∑ S ∈ π.parts, S.card) = Fintype.card α := by simpa using π.sum_card_parts
  omega

/-- On an empty vertex type, `G.acyclicExpansionPoly linV = 1`. -/
@[simp] theorem acyclicExpansionPoly_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V)
    (linV : LinearOrder V) : G.acyclicExpansionPoly linV = 1 := by
  cases nonempty_fintype V; classical
  rw [acyclicExpansionPoly_eq_sum_prod_blockTerm]
  have huniv : (Finset.univ : Finset V) = ⊥ := Finset.eq_empty_of_isEmpty _
  have huniq : ∀ π : Finpartition (Finset.univ : Finset V), π.parts = ∅ := fun _ ↦
    Finpartition.parts_eq_empty_iff.mpr huniv
  let π₀ : Finpartition (Finset.univ : Finset V) := (Finpartition.empty (Finset V)).copy huniv.symm
  rw [Finset.sum_eq_single π₀
    (fun π _ hne ↦ (hne (Finpartition.ext_iff.mpr ((huniq π).trans (huniq π₀).symm))).elim)
    (fun h ↦ (h (Finset.mem_univ π₀)).elim), huniq π₀, Finset.prod_empty]

/-- Isolated-minimum invariance for `SimpleGraph.acyclicExpansionPoly`: if `u₀` is `linV`-minimum
and isolated in `G`, then `G.acyclicExpansionPoly linV` equals the expansion polynomial of
`G.induce {x | x ≠ u₀}` under the restricted linear order. -/
theorem acyclicExpansionPoly_of_forall_not_adj_min {V : Type*} [Finite V]
    {G : SimpleGraph V} (linV : LinearOrder V) {u₀ : V}
    (hmin : ∀ x : V, linV.le u₀ x) (hiso : ∀ w : V, ¬ G.Adj u₀ w) :
    G.acyclicExpansionPoly linV = (G.induce {x : V | x ≠ u₀}).acyclicExpansionPoly
      (comapVertexLinearOrder linV (Function.Embedding.subtype _)) := by
  cases nonempty_fintype V; classical
  let emb : {x : V | x ≠ u₀} ↪ V := Function.Embedding.subtype _
  rw [acyclicExpansionPoly_eq_sum_prod_blockTerm, acyclicExpansionPoly_eq_sum_prod_blockTerm]
  have hvanish : ∀ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset V))),
      ({u₀} : Finset V) ∉ π.parts → (∏ S ∈ π.parts, blockTerm G linV S) = 0 := by
    intro π _ hnot; let S₀ := π.part u₀
    have hS₀_mem : S₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ u₀)
    have hu₀_mem : u₀ ∈ S₀ := π.mem_part (Finset.mem_univ u₀)
    have hex_ne : ∃ y ∈ S₀, y ≠ u₀ := by
      by_contra! hall
      exact hnot ((Finset.ext fun y ↦ ⟨fun hy ↦ Finset.mem_singleton.mpr (hall y hy),
        fun hy ↦ Finset.mem_singleton.mp hy ▸ hu₀_mem⟩ : S₀ = {u₀}) ▸ hS₀_mem)
    obtain ⟨y, hy_mem, hy_ne⟩ := hex_ne; refine Finset.prod_eq_zero hS₀_mem ?_
    have hne₀ : S₀.Nonempty := ⟨u₀, hu₀_mem⟩
    have hmin_S₀ : @Finset.min' V linV S₀ hne₀ = u₀ :=
      @le_antisymm V linV.toPartialOrder _ _ (@Finset.min'_le V linV S₀ u₀ hu₀_mem) (hmin _)
    have hempty_ao : IsEmpty {ρ : (G.induce (S₀ : Set V)).AcyclicOrientation //
        ρ.HasUniqueSource ⟨@Finset.min' V linV S₀ hne₀, @Finset.min'_mem V linV S₀ hne₀⟩} :=
      ⟨fun ⟨ρ, hρ⟩ ↦ by
        have hρ' : ρ.HasUniqueSource ⟨u₀, hu₀_mem⟩ := by
          rwa [show (⟨u₀, hu₀_mem⟩ : (S₀ : Set V)) =
            ⟨@Finset.min' V linV S₀ hne₀, @Finset.min'_mem V linV S₀ hne₀⟩ from
            Subtype.ext hmin_S₀.symm]
        rcases Relation.ReflTransGen.cases_head
          (AcyclicOrientation.hasUniqueSource_iff_forall_reachable.mp hρ' ⟨y, hy_mem⟩) with
          heq | ⟨z, hadj, _⟩
        exacts [hy_ne (congrArg Subtype.val heq).symm, hiso z.val (ρ.adj_of_toDigraph_adj hadj)]⟩
    have hzero_ao : (G.induce (S₀ : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV S₀ hne₀, @Finset.min'_mem V linV S₀ hne₀⟩ = 0 := by
      rw [uniqueSourceAOCount_def, Nat.card_eq_zero.mpr (Or.inl hempty_ao)]
    simp only [blockTerm, hne₀, ↓reduceDIte, hzero_ao, Nat.cast_zero, zero_mul]
  rw [← Finset.sum_filter_of_ne fun π hπ hnz ↦ by_contra fun hn ↦ hnz (hvanish π hπ hn)]; symm
  let keyU (π' : Finpartition (Finset.univ : Finset {x : V | x ≠ u₀})) (x : V) :
      Option (Finset {x : V | x ≠ u₀}) := if hx : x = u₀ then none else some (π'.part ⟨x, hx⟩)
  let liftU (π' : Finpartition (Finset.univ : Finset {x : V | x ≠ u₀})) :
      Finpartition (Finset.univ : Finset V) := Finpartition.ofSetoid (Setoid.ker (keyU π'))
  have hpart_u₀ : ∀ π', (liftU π').part u₀ = {u₀} := fun π' ↦ by
    ext y; change y ∈ (Finpartition.ofSetoid (Setoid.ker (keyU π'))).part u₀ ↔ y ∈ ({u₀} : Finset V)
    rw [Finpartition.mem_part_ofSetoid_iff_rel, Finset.mem_singleton]
    change keyU π' u₀ = keyU π' y ↔ y = u₀; by_cases hy : y = u₀ <;> simp [keyU, hy]
  have hpart_ne : ∀ π' (z : {x : V | x ≠ u₀}), (liftU π').part z.val = (π'.part z).map emb := by
    intro π' z; ext y
    change y ∈ (Finpartition.ofSetoid (Setoid.ker (keyU π'))).part z.val ↔ y ∈ (π'.part z).map emb
    rw [Finpartition.mem_part_ofSetoid_iff_rel, Finset.mem_map]
    change keyU π' z.val = keyU π' y ↔ ∃ a ∈ π'.part z, emb a = y
    have hz : z.val ≠ u₀ := z.property
    by_cases hy : y = u₀
    · simp only [keyU, hz, hy, ↓reduceDIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro w _ hwy; exact w.property hwy
    · simp only [keyU, hz, hy, ↓reduceDIte, Option.some.injEq]
      refine ⟨fun h ↦ ⟨⟨y, hy⟩, ?_, rfl⟩, fun ⟨w, hw, hwy⟩ ↦ (π'.part_eq_of_mem
        (π'.part_mem.mpr (Finset.mem_univ z)) ((Subtype.ext hwy : w = ⟨y, hy⟩) ▸ hw)).symm⟩
      have hmem : (⟨y, hy⟩ : {x : V | x ≠ u₀}) ∈ π'.part ⟨y, hy⟩ := π'.mem_part (Finset.mem_univ _)
      rwa [← h] at hmem
  have hparts_eq : ∀ π', (liftU π').parts =
      insert {u₀} (π'.parts.map ⟨fun T ↦ T.map emb, Finset.map_injective emb⟩) := by
    intro π'; ext S; simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun hS ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := (liftU π').nonempty_of_mem_parts hS
      have hSx := (liftU π').part_eq_of_mem hS hx
      by_cases hxu : x = u₀
      · exact Or.inl (hSx.symm.trans (hxu ▸ hpart_u₀ π'))
      · exact Or.inr ⟨π'.part ⟨x, hxu⟩, π'.part_mem.mpr (Finset.mem_univ _),
          (hpart_ne π' ⟨x, hxu⟩).symm.trans hSx⟩
    · rintro (rfl | ⟨T, hT, rfl⟩)
      · exact hpart_u₀ π' ▸ (liftU π').part_mem.mpr (Finset.mem_univ u₀)
      · obtain ⟨z, hz⟩ := π'.nonempty_of_mem_parts hT
        exact (π'.part_eq_of_mem hT hz) ▸ hpart_ne π' z ▸
          (liftU π').part_mem.mpr (Finset.mem_univ z.val)
  refine Finset.sum_bij (fun π' _ ↦ liftU π')
    (fun π' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hparts_eq π' ▸ Finset.mem_insert_self _ _⟩)
    (fun π₁ _ π₂ _ heq ↦ finpartition_univ_eq_iff_part_eq.mpr fun z ↦ Finset.map_injective emb <| by
      rw [← hpart_ne π₁ z, ← hpart_ne π₂ z, heq]) (fun π hπ ↦ ?_) (fun π' _ ↦ ?_)
  · have hu₀_part : π.part u₀ = {u₀} :=
      π.part_eq_of_mem (Finset.mem_filter.mp hπ).2 (Finset.mem_singleton_self u₀)
    let π' : Finpartition (Finset.univ : Finset {x : V | x ≠ u₀}) :=
      Finpartition.ofSetoid (Setoid.ker fun z : {x : V | x ≠ u₀} ↦ π.part z.val)
    refine ⟨π', Finset.mem_univ _, finpartition_univ_eq_iff_part_eq.mpr fun x ↦ ?_⟩
    by_cases hx : x = u₀
    · rw [hx]; exact (hpart_u₀ π').trans hu₀_part.symm
    · ext y; rw [hpart_ne π' ⟨x, hx⟩, Finset.mem_map]
      refine ⟨fun ⟨w, hw, hwy⟩ ↦ ?_, fun hy ↦ ?_⟩
      · have hrel : π.part x = π.part w.val :=
          (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker fun z : {x : V | x ≠ u₀} ↦
            π.part z.val)).mp hw
        exact hwy ▸ (hrel.symm ▸ π.mem_part (Finset.mem_univ w.val))
      · have hyu : y ≠ u₀ := fun h ↦ hx <| Finset.mem_singleton.mp <|
          hu₀_part ▸ (π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ x)) (h ▸ hy)).symm ▸
            π.mem_part (Finset.mem_univ x)
        exact ⟨⟨y, hyu⟩, (Finpartition.mem_part_ofSetoid_iff_rel
          (s := Setoid.ker fun z : {x : V | x ≠ u₀} ↦ π.part z.val)).mpr
            (π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ x)) hy).symm, rfl⟩
  · have hnotMem : ({u₀} : Finset V) ∉
        π'.parts.map ⟨fun T ↦ T.map emb, Finset.map_injective emb⟩ := by
      intro hm; obtain ⟨T, _, hTeq⟩ := Finset.mem_map.mp hm
      have hu_in : u₀ ∈ T.map emb := by rw [show T.map emb = {u₀} from hTeq]; simp
      obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hu_in; exact z.property hz
    rw [hparts_eq π', Finset.prod_insert hnotMem, blockTerm_singleton, one_mul, Finset.prod_map]
    exact Finset.prod_congr rfl fun T _ ↦ blockTerm_comap G linV emb T

/-- Embedding `Quotient (edgeSetoid e) ↪ V` sending each contraction equivalence class to its
`linV`-minimum representative in `V`. -/
def contractMinEmb {V : Type*} (linV : LinearOrder V) (e : Sym2 V) :
    Quotient (edgeSetoid e) ↪ V := by
  let m : V := Sym2.lift ⟨fun a b ↦ @min V linV.toMin a b, fun a b ↦ @min_comm V linV a b⟩ e
  have hm_mem : m ∈ e := by
    induction e with | mk a b =>
      change @min V linV.toMin a b ∈ s(a, b); rcases @min_choice V linV a b with h | h <;> rw [h]
      exacts [Sym2.mem_mk_left a b, Sym2.mem_mk_right a b]
  let g : V → V := fun x ↦ @ite V (x ∈ e) (@Sym2.Mem.decidable V linV.toDecidableEq x e) m x
  have hg_wd : ∀ x y : V, (edgeSetoid e).r x y → g x = g y := by
    intro x y hxy; rcases hxy with rfl | hpair
    · rfl
    · subst hpair; simp only [g, Sym2.mem_mk_left x y, Sym2.mem_mk_right x y, ↓reduceIte]
  refine ⟨Quotient.lift g hg_wd, fun c₁ c₂ heq ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
  change g x = g y at heq
  let _ : Decidable (x ∈ e) := @Sym2.Mem.decidable V linV.toDecidableEq x e
  let _ : Decidable (y ∈ e) := @Sym2.Mem.decidable V linV.toDecidableEq y e
  by_cases hxe : x ∈ e <;> by_cases hye : y ∈ e <;> simp only [g, hxe, hye, ↓reduceIte] at heq
  · induction e with | mk a b =>
      apply Quotient.sound; change x = y ∨ s(x, y) = s(a, b)
      rcases Sym2.mem_iff.mp hxe with rfl | rfl <;> rcases Sym2.mem_iff.mp hye with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr Sym2.eq_swap, Or.inl rfl]
  exacts [(hye (heq ▸ hm_mem)).elim, (hxe (heq.symm ▸ hm_mem)).elim, congrArg _ heq]

/-- Contracted vertex `LinearOrder` on `Quotient (edgeSetoid e)` induced by `linV` via class
minima ($C_1 \le_e C_2 \iff \min(C_1) \le \min(C_2)$). -/
@[instance_reducible] def contractVertexLinearOrder {V : Type*} (linV : LinearOrder V)
    (e : Sym2 V) : LinearOrder (Quotient (edgeSetoid e)) :=
  comapVertexLinearOrder linV (contractMinEmb linV e)

/-- Definitional expansion of `SimpleGraph.contractVertexLinearOrder`. -/
theorem contractVertexLinearOrder_def {V : Type*} (linV : LinearOrder V) (e : Sym2 V) :
    contractVertexLinearOrder linV e = comapVertexLinearOrder linV (contractMinEmb linV e) := rfl

private lemma contractMinEmb_contractProj_of_min {V : Type*} (linV : LinearOrder V)
    {u₀ v₀ : V} (hmin : ∀ x : V, linV.le u₀ x) :
    contractMinEmb linV s(u₀, v₀) (contractProj s(u₀, v₀) u₀) = u₀ := by
  let _ : Decidable (u₀ ∈ s(u₀, v₀)) := @Sym2.Mem.decidable V linV.toDecidableEq u₀ s(u₀, v₀)
  change (if u₀ ∈ s(u₀, v₀) then @min V linV.toMin u₀ v₀ else u₀) = u₀
  simp only [Sym2.mem_mk_left u₀ v₀, ↓reduceIte]; exact @min_eq_left V linV u₀ v₀ (hmin v₀)

private lemma contractMinEmb_contractProj_of_notMem {V : Type*} (linV : LinearOrder V)
    {e : Sym2 V} {x : V} (hx : x ∉ e) : contractMinEmb linV e (contractProj e x) = x := by
  let _ : Decidable (x ∈ e) := @Sym2.Mem.decidable V linV.toDecidableEq x e
  change (if x ∈ e then _ else x) = x; simp only [hx, ↓reduceIte]

private noncomputable def contractEdgeInduceIso {V : Type*} (G : SimpleGraph V) {u₀ v₀ : V}
    {B₀ : Finset (Quotient (edgeSetoid s(u₀, v₀)))} {S : Finset V}
    (hS : ∀ x : V, x ∈ S ↔ contractProj s(u₀, v₀) x ∈ B₀) (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ S) :
    (G.induce (S : Set V)).contractEdge s(⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩) ≃g
      (G.contractEdge s(u₀, v₀)).induce (B₀ : Set (Quotient (edgeSetoid s(u₀, v₀)))) where
  toEquiv := Equiv.ofBijective
    (Quotient.lift (fun a : (S : Set V) ↦
        ⟨contractProj s(u₀, v₀) a.val, Finset.mem_coe.mpr ((hS a.val).mp a.property)⟩)
      fun a b hab ↦ Subtype.ext (Quotient.sound (by
        simpa only [edgeSetoid_rel_iff, Sym2.eq_iff, Subtype.ext_iff] using hab)))
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
      exact Quotient.sound (by
        have hq' := contractProj_eq_iff.mp (congrArg Subtype.val hq)
        simpa only [edgeSetoid_rel_iff, Sym2.eq_iff, Subtype.ext_iff] using hq'),
    fun ⟨c, hc⟩ ↦ by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨contractProj _ ⟨x, (hS x).mpr hc⟩, rfl⟩⟩
  map_rel_iff' := fun {q₁ q₂} ↦ by
    have hrel : ∀ a b : (S : Set V), (edgeSetoid s((⟨u₀, hu₀⟩ : (S : Set V)), ⟨v₀, hv₀⟩)).r a b ↔
        (edgeSetoid s(u₀, v₀)).r a.val b.val := fun a b ↦ by
      simp only [edgeSetoid_rel_iff, Sym2.eq_iff, Subtype.ext_iff]
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    change (G.contractEdge s(u₀, v₀)).Adj (contractProj s(u₀, v₀) a.val)
        (contractProj s(u₀, v₀) b.val) ↔
      ((G.induce (S : Set V)).contractEdge s(⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩)).Adj
        (contractProj _ a) (contractProj _ b)
    rw [contractEdge_adj_iff, contractEdge_adj_iff]
    refine ⟨fun ⟨hne, x, y, hxy, hx, hy⟩ ↦ ?_, fun ⟨hne, x, y, hxy, hx, hy⟩ ↦
      ⟨fun hp ↦ hne (contractProj_eq_iff.mpr ((hrel a b).mpr (contractProj_eq_iff.mp hp))),
        x.val, y.val, hxy, contractProj_eq_iff.mpr ((hrel x a).mp (contractProj_eq_iff.mp hx)),
        contractProj_eq_iff.mpr ((hrel y b).mp (contractProj_eq_iff.mp hy))⟩⟩
    have hxS : x ∈ S := (hS x).mpr (hx.symm ▸ (hS a.val).mp a.property)
    have hyS : y ∈ S := (hS y).mpr (hy.symm ▸ (hS b.val).mp b.property)
    exact ⟨fun hp ↦ hne (Quotient.sound ((hrel a b).mp (contractProj_eq_iff.mp hp))),
      ⟨x, hxS⟩, ⟨y, hyS⟩, hxy,
      contractProj_eq_iff.mpr ((hrel ⟨x, hxS⟩ a).mpr (contractProj_eq_iff.mp hx)),
      contractProj_eq_iff.mpr ((hrel ⟨y, hyS⟩ b).mpr (contractProj_eq_iff.mp hy))⟩

private lemma contractEdgeInduceIso_val_contractProj {V : Type*} (G : SimpleGraph V) {u₀ v₀ : V}
    {B₀ : Finset (Quotient (edgeSetoid s(u₀, v₀)))} {S : Finset V}
    (hS : ∀ x : V, x ∈ S ↔ contractProj s(u₀, v₀) x ∈ B₀) (hu₀ : u₀ ∈ S) (hv₀ : v₀ ∈ S)
    (a : (S : Set V)) :
    (contractEdgeInduceIso G hS hu₀ hv₀ (contractProj s(⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩) a)).val =
      contractProj s(u₀, v₀) a.val := rfl

private lemma contractEdge_sum_eq_join_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (linV : LinearOrder V) {u₀ v₀ : V} (hadj : G.Adj u₀ v₀)
    (hmin : ∀ x : V, linV.le u₀ x) [Fintype (Quotient (edgeSetoid s(u₀, v₀)))]
    [DecidableEq (Quotient (edgeSetoid s(u₀, v₀)))] :
    (∑ πQ : Finpartition (Finset.univ : Finset (Quotient (edgeSetoid s(u₀, v₀)))),
      ∏ B ∈ πQ.parts,
        blockTerm (G.contractEdge s(u₀, v₀)) (contractVertexLinearOrder linV s(u₀, v₀)) B) =
    ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset V))).filter
        (fun π ↦ v₀ ∈ π.part u₀),
      (if hv : v₀ ∈ π.part u₀ then
        (((G.induce ((π.part u₀ : Finset V) : Set V)).contractEdge
            s(⟨u₀, π.mem_part (Finset.mem_univ u₀)⟩, ⟨v₀, hv⟩)).uniqueSourceAOCount
            (contractProj _ ⟨u₀, π.mem_part (Finset.mem_univ u₀)⟩) : Polynomial ℤ) *
          Polynomial.X ^ ((π.part u₀).card - 2) *
          ∏ T ∈ π.parts.erase (π.part u₀), blockTerm G linV T
      else 0) := by
  classical
  have huv_proj : contractProj s(u₀, v₀) v₀ = contractProj s(u₀, v₀) u₀ :=
    contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  let preSet (B : Finset (Quotient (edgeSetoid s(u₀, v₀)))) : Finset V :=
    Finset.univ.filter fun x ↦ contractProj s(u₀, v₀) x ∈ B
  have hpre_inj : ∀ {B₁ B₂}, preSet B₁ = preSet B₂ → B₁ = B₂ := fun h ↦ by
    ext c; obtain ⟨x, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c
    simpa only [preSet, Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp h x
  let liftQ (πQ : Finpartition (Finset.univ : Finset (Quotient (edgeSetoid s(u₀, v₀))))) :
      Finpartition (Finset.univ : Finset V) :=
    Finpartition.ofExistsUnique (πQ.parts.image preSet) (fun _ _ _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ by
        obtain ⟨B, ⟨hB, hxB⟩, hBu⟩ :=
          πQ.existsUnique_mem (Finset.mem_univ (contractProj s(u₀, v₀) x))
        refine ⟨preSet B, ⟨Finset.mem_image_of_mem _ hB,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxB⟩⟩, fun T ⟨hT, hxT⟩ ↦ ?_⟩
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hT
        exact congrArg preSet (hBu B' ⟨hB', (Finset.mem_filter.mp hxT).2⟩))
      (fun hemp ↦ by
        obtain ⟨B, hB, hBe⟩ := Finset.mem_image.mp hemp
        obtain ⟨c, hc⟩ := πQ.nonempty_of_mem_parts hB
        obtain ⟨x, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c
        exact Finset.notMem_empty x (hBe ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩))
  have hlift_part : ∀ πQ (x : V),
      (liftQ πQ).part x = preSet (πQ.part (contractProj s(u₀, v₀) x)) := fun πQ x ↦
    (liftQ πQ).part_eq_of_mem (Finset.mem_image_of_mem _ (πQ.part_mem.mpr (Finset.mem_univ _)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, πQ.mem_part (Finset.mem_univ _)⟩)
  have hlift_join : ∀ πQ, v₀ ∈ (liftQ πQ).part u₀ := fun πQ ↦ by
    rw [hlift_part]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, ?_⟩
    rw [huv_proj]; exact πQ.mem_part (Finset.mem_univ _)
  refine Finset.sum_bij (fun πQ _ ↦ liftQ πQ)
    (fun πQ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_join πQ⟩)
    (fun π₁ _ π₂ _ heq ↦ finpartition_univ_eq_iff_part_eq.mpr fun c ↦ by
      obtain ⟨x, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c; apply hpre_inj
      rw [← hlift_part π₁ x, ← hlift_part π₂ x, heq]) (fun π hπ ↦ ?_) (fun πQ _ ↦ ?_)
  · have hj : v₀ ∈ π.part u₀ := (Finset.mem_filter.mp hπ).2
    have hwd : ∀ x y : V, (edgeSetoid s(u₀, v₀)).r x y → π.part x = π.part y := by
      intro x y hxy; rcases hxy with rfl | hpair
      · rfl
      · have hp : π.part v₀ = π.part u₀ :=
          π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ u₀)) hj
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hp.symm; exact hp]
    let πQ : Finpartition (Finset.univ : Finset (Quotient (edgeSetoid s(u₀, v₀)))) :=
      Finpartition.ofSetoid (Setoid.ker (Quotient.lift π.part hwd))
    refine ⟨πQ, Finset.mem_univ _, finpartition_univ_eq_iff_part_eq.mpr fun x ↦ ?_⟩
    ext y; rw [hlift_part]; simp only [preSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change contractProj s(u₀, v₀) y ∈
      (Finpartition.ofSetoid (Setoid.ker (Quotient.lift π.part hwd))).part
        (contractProj s(u₀, v₀) x) ↔ y ∈ π.part x
    rw [Finpartition.mem_part_ofSetoid_iff_rel]; change π.part x = π.part y ↔ y ∈ π.part x
    rw [eq_comm]; exact (π.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x)).symm
  · rw [dite_eq_left_of_eq_true (eq_true (hlift_join πQ))]
    let uBar := contractProj s(u₀, v₀) u₀; let B₀ := πQ.part uBar
    have hB₀ : B₀ ∈ πQ.parts := πQ.part_mem.mpr (Finset.mem_univ uBar)
    have huBar : uBar ∈ B₀ := πQ.mem_part (Finset.mem_univ uBar)
    let S₀ := (liftQ πQ).part u₀; have hS₀_eq : S₀ = preSet B₀ := hlift_part πQ u₀
    have hu₀_S : u₀ ∈ S₀ := (liftQ πQ).mem_part (Finset.mem_univ u₀)
    have hv₀_S : v₀ ∈ S₀ := hlift_join πQ
    rw [← Finset.mul_prod_erase πQ.parts
      (blockTerm (G.contractEdge s(u₀, v₀)) (contractVertexLinearOrder linV s(u₀, v₀))) hB₀]
    have herase_img : (liftQ πQ).parts.erase S₀ = (πQ.parts.erase B₀).image preSet := by
      change (πQ.parts.image preSet).erase S₀ = _; rw [hS₀_eq]; ext T
      simp only [Finset.mem_erase, Finset.mem_image]
      exact ⟨fun ⟨hne, B, hB, hBT⟩ ↦ ⟨B, ⟨fun hBB₀ ↦ hne (hBT ▸ hBB₀ ▸ rfl), hB⟩, hBT⟩,
        fun ⟨B, ⟨hBB₀, hB⟩, hBT⟩ ↦ ⟨fun hT ↦ hBB₀ (hpre_inj (hBT.trans hT)), B, hB, hBT⟩⟩
    have hprod_rest : (∏ B ∈ πQ.parts.erase B₀,
          blockTerm (G.contractEdge s(u₀, v₀)) (contractVertexLinearOrder linV s(u₀, v₀)) B) =
        ∏ T ∈ (liftQ πQ).parts.erase S₀, blockTerm G linV T := by
      rw [herase_img, Finset.prod_image fun _ _ _ _ h ↦ hpre_inj h]
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      have huBar_not : uBar ∉ B := fun huB ↦
        (Finset.ne_of_mem_erase hB) (πQ.eq_of_mem_parts (Finset.mem_of_mem_erase hB) hB₀ huB huBar)
      have hnot_e : ∀ x ∈ preSet B, x ∉ s(u₀, v₀) := fun x hx hxe ↦ by
        have hcB : contractProj s(u₀, v₀) x ∈ B := (Finset.mem_filter.mp hx).2
        rcases Sym2.mem_iff.mp hxe with hx_eq | hx_eq
        · rw [hx_eq] at hcB; exact huBar_not hcB
        · rw [hx_eq, huv_proj] at hcB; exact huBar_not hcB
      have hmap_B : B.map (contractMinEmb linV s(u₀, v₀)) = preSet B := by
        ext x; simp only [Finset.mem_map, preSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_, fun hxB ↦ ⟨contractProj s(u₀, v₀) x, hxB,
          contractMinEmb_contractProj_of_notMem linV
            (hnot_e x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxB⟩))⟩⟩
        obtain ⟨y, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c
        exact ((contractMinEmb_contractProj_of_notMem linV
          (hnot_e y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hc⟩))).symm.trans hcx) ▸ hc
      have hind_B : (G.contractEdge s(u₀, v₀)).induce (B : Set _) =
          (G.comap (contractMinEmb linV s(u₀, v₀))).induce (B : Set _) := by
        ext ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
        obtain ⟨x₁, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c₁
        obtain ⟨x₂, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c₂
        change (G.contractEdge s(u₀, v₀)).Adj (contractProj s(u₀, v₀) x₁)
            (contractProj s(u₀, v₀) x₂) ↔
          G.Adj (contractMinEmb linV s(u₀, v₀) (contractProj s(u₀, v₀) x₁))
            (contractMinEmb linV s(u₀, v₀) (contractProj s(u₀, v₀) x₂))
        have hx₁_not := hnot_e x₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩)
        have hx₂_not := hnot_e x₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩)
        rw [contractMinEmb_contractProj_of_notMem linV hx₁_not,
          contractMinEmb_contractProj_of_notMem linV hx₂_not, contractEdge_adj_iff]
        refine ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦
          ((contractProj_eq_iff.mp ha).resolve_right
            fun hs ↦ hx₁_not (hs ▸ Sym2.mem_mk_right a x₁)) ▸
          ((contractProj_eq_iff.mp hb).resolve_right
            fun hs ↦ hx₂_not (hs ▸ Sym2.mem_mk_right b x₂)) ▸ hab,
          fun h₁₂ ↦ ⟨fun hp ↦ h₁₂.ne ((contractProj_eq_iff.mp hp).resolve_right
            fun hs ↦ hx₁_not (hs ▸ Sym2.mem_mk_left x₁ x₂)), x₁, x₂, h₁₂, rfl, rfl⟩⟩
      rw [blockTerm_congr_induce _ hind_B, contractVertexLinearOrder_def,
        blockTerm_comap G linV (contractMinEmb linV s(u₀, v₀)) B, hmap_B]
    have hB₀_term : blockTerm (G.contractEdge s(u₀, v₀))
          (contractVertexLinearOrder linV s(u₀, v₀)) B₀ =
        (((G.induce (S₀ : Set V)).contractEdge s(⟨u₀, hu₀_S⟩, ⟨v₀, hv₀_S⟩)).uniqueSourceAOCount
            (contractProj _ ⟨u₀, hu₀_S⟩) : Polynomial ℤ) * Polynomial.X ^ (S₀.card - 2) := by
      let linQ := contractVertexLinearOrder linV s(u₀, v₀)
      have hneB₀ : B₀.Nonempty := ⟨uBar, huBar⟩
      have hmin_B₀ : @Finset.min' _ linQ B₀ hneB₀ = uBar := by
        refine @le_antisymm _ linQ.toPartialOrder _ _ (@Finset.min'_le _ linQ B₀ uBar huBar) ?_
        change linV.le (contractMinEmb linV s(u₀, v₀) uBar)
          (contractMinEmb linV s(u₀, v₀) (@Finset.min' _ linQ B₀ hneB₀))
        rw [contractMinEmb_contractProj_of_min linV hmin]; exact hmin _
      have hcard_B₀ : B₀.card + 1 = S₀.card := by
        have himg_er : (S₀.erase v₀).image (contractProj s(u₀, v₀)) = B₀ := by
          ext c; simp only [Finset.mem_image, Finset.mem_erase]
          obtain ⟨x, rfl⟩ := exists_contractProj_rep s(u₀, v₀) c
          refine ⟨fun ⟨y, ⟨_, hyS⟩, hyx⟩ ↦ ?_, fun hxB ↦ ?_⟩
          · have hyP : y ∈ preSet B₀ := hS₀_eq ▸ hyS; exact hyx ▸ (Finset.mem_filter.mp hyP).2
          · by_cases hxv : x = v₀
            · exact ⟨u₀, ⟨hadj.ne, hu₀_S⟩, hxv ▸ huv_proj.symm⟩
            · exact ⟨x, ⟨hxv, hS₀_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxB⟩⟩, rfl⟩
        have hinj_er : Set.InjOn (contractProj s(u₀, v₀)) (S₀.erase v₀) := fun x hx y hy hxy ↦
          (contractProj_eq_iff.mp hxy).elim id fun hp ↦ (Sym2.eq_iff.mp hp).elim
            (fun ⟨_, hyv⟩ ↦ ((Finset.mem_erase.mp hy).1 hyv).elim)
            fun ⟨hxv, _⟩ ↦ ((Finset.mem_erase.mp hx).1 hxv).elim
        rw [← himg_er, Finset.card_image_of_injOn hinj_er, Finset.card_erase_add_one hv₀_S]
      have hiff_S₀ : ∀ x : V, x ∈ S₀ ↔ contractProj s(u₀, v₀) x ∈ B₀ :=
        fun x ↦ by rw [hS₀_eq]; simp [preSet]
      simp only [blockTerm, hneB₀, ↓reduceDIte, show B₀.card - 1 = S₀.card - 2 by omega,
        (contractEdgeInduceIso G hiff_S₀ hu₀_S hv₀_S).uniqueSourceAOCount_eq]
      congr 1; congr 1; refine congrArg _ (Subtype.ext ?_)
      rw [contractEdgeInduceIso_val_contractProj]; exact hmin_B₀
    rw [hB₀_term, hprod_rest, mul_assoc]

/-- Deletion–contraction at `min(V)` for `SimpleGraph.acyclicExpansionPoly`: for any edge
`G.Adj u₀ v₀` incident to a `linV`-minimum vertex `u₀`,
$A_G(X) = X\,A_{G / \{u_0, v_0\}}(X) + A_{G \setminus \{u_0, v_0\}}(X)$. -/
theorem acyclicExpansionPoly_eq_X_mul_contractEdge_add_deleteEdges {V : Type*} [Finite V]
    {G : SimpleGraph V} (linV : LinearOrder V) {u₀ v₀ : V} (hadj : G.Adj u₀ v₀)
    (hmin : ∀ x : V, linV.le u₀ x) :
    G.acyclicExpansionPoly linV = Polynomial.X * (G.contractEdge s(u₀, v₀)).acyclicExpansionPoly
      (contractVertexLinearOrder linV s(u₀, v₀)) +
      (G.deleteEdges {s(u₀, v₀)}).acyclicExpansionPoly linV := by
  cases nonempty_fintype V; classical
  let G' := G.deleteEdges {s(u₀, v₀)}
  rw [acyclicExpansionPoly_eq_sum_prod_blockTerm, acyclicExpansionPoly_eq_sum_prod_blockTerm,
    acyclicExpansionPoly_eq_sum_prod_blockTerm, contractEdge_sum_eq_join_sum linV hadj hmin]
  have hind_unchanged : ∀ {T : Finset V}, ¬ (u₀ ∈ T ∧ v₀ ∈ T) →
      G'.induce (T : Set V) = G.induce (T : Set V) := by
    intro T hnot; ext ⟨a, ha⟩ ⟨b, hb⟩; change G'.Adj a b ↔ G.Adj a b
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨And.left, fun hab ↦ ⟨hab, fun hs ↦ hnot ?_⟩⟩
    rcases Sym2.eq_iff.mp hs with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
    exacts [⟨ha_eq ▸ ha, hb_eq ▸ hb⟩, ⟨hb_eq ▸ hb, ha_eq ▸ ha⟩]
  let joinP (π : Finpartition (Finset.univ : Finset V)) : Prop := v₀ ∈ π.part u₀
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ joinP fun π ↦
      ∏ S ∈ π.parts, blockTerm G linV S,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ joinP fun π ↦
      ∏ S ∈ π.parts, blockTerm G' linV S]
  have hsep_eq : ∑ π ∈ Finset.univ.filter (fun π ↦ ¬ joinP π),
      (∏ S ∈ π.parts, blockTerm G linV S) =
      ∑ π ∈ Finset.univ.filter (fun π ↦ ¬ joinP π),
        (∏ S ∈ π.parts, blockTerm G' linV S) := by
    refine Finset.sum_congr rfl fun π hπ ↦ Finset.prod_congr rfl fun T hT ↦ ?_
    refine (blockTerm_congr_induce linV (hind_unchanged fun ⟨huT, hvT⟩ ↦ ?_)).symm
    have hv_in : v₀ ∈ π.part u₀ := (π.part_eq_of_mem hT huT).symm ▸ hvT
    exact (Finset.mem_filter.mp hπ).2 hv_in
  have hjoin_split : ∀ π ∈ Finset.univ.filter joinP,
      (∏ S ∈ π.parts, blockTerm G linV S) = (∏ S ∈ π.parts, blockTerm G' linV S) +
        Polynomial.X * (if hv : v₀ ∈ π.part u₀ then
          (((G.induce ((π.part u₀ : Finset V) : Set V)).contractEdge
              s(⟨u₀, π.mem_part (Finset.mem_univ u₀)⟩, ⟨v₀, hv⟩)).uniqueSourceAOCount
              (contractProj _ ⟨u₀, π.mem_part (Finset.mem_univ u₀)⟩) : Polynomial ℤ) *
            Polynomial.X ^ ((π.part u₀).card - 2) *
            ∏ T ∈ π.parts.erase (π.part u₀), blockTerm G linV T else 0) := by
    intro π hπ; let S₀ := π.part u₀
    have hS₀ : S₀ ∈ π.parts := π.part_mem.mpr (Finset.mem_univ u₀)
    have hu₀ : u₀ ∈ S₀ := π.mem_part (Finset.mem_univ u₀)
    have hv₀ : v₀ ∈ S₀ := (Finset.mem_filter.mp hπ).2
    rw [dite_eq_left_of_eq_true (eq_true hv₀)]
    have hne₀ : S₀.Nonempty := ⟨u₀, hu₀⟩
    have hmin_S₀ : @Finset.min' V linV S₀ hne₀ = u₀ :=
      @le_antisymm V linV.toPartialOrder _ _ (@Finset.min'_le V linV S₀ u₀ hu₀) (hmin _)
    have hcard_two : 2 ≤ S₀.card := Finset.one_lt_card.mpr ⟨u₀, hu₀, v₀, hv₀, hadj.ne⟩
    have hpow : Polynomial.X ^ (S₀.card - 1) =
        (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (S₀.card - 2) := by
      rw [show S₀.card - 1 = (S₀.card - 2) + 1 by omega, pow_succ']
    have herase_eq : (∏ T ∈ π.parts.erase S₀, blockTerm G' linV T) =
        ∏ T ∈ π.parts.erase S₀, blockTerm G linV T :=
      Finset.prod_congr rfl fun T hT ↦ blockTerm_congr_induce linV <| hind_unchanged fun ⟨huT, _⟩ ↦
        (Finset.ne_of_mem_erase hT) (π.eq_of_mem_parts (Finset.mem_of_mem_erase hT) hS₀ huT hu₀)
    have hind_del : (G.induce (S₀ : Set V)).deleteEdges
        {s((⟨u₀, hu₀⟩ : (S₀ : Set V)), ⟨v₀, hv₀⟩)} = G'.induce (S₀ : Set V) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩; rw [deleteEdges_adj, Set.mem_singleton_iff]
      change G.Adj a b ∧ s((⟨a, ha⟩ : (S₀ : Set V)), ⟨b, hb⟩) ≠ s(⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩) ↔
        (G.deleteEdges {s(u₀, v₀)}).Adj a b
      simp only [deleteEdges_adj, Set.mem_singleton_iff, ne_eq, Sym2.eq_iff, Subtype.ext_iff]
    have hdc := uniqueSourceAOCount_eq_deleteEdges_add_contractEdge (G.induce (S₀ : Set V))
      (show (G.induce (S₀ : Set V)).Adj ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ from hadj)
    rw [← Finset.mul_prod_erase π.parts (blockTerm G linV) hS₀,
      ← Finset.mul_prod_erase π.parts (blockTerm G' linV) hS₀, herase_eq]
    have hbG : blockTerm G linV S₀ =
        ((G.induce (S₀ : Set V)).uniqueSourceAOCount ⟨u₀, hu₀⟩ : Polynomial ℤ) *
          Polynomial.X ^ (S₀.card - 1) := by
      simp only [blockTerm, hne₀, ↓reduceDIte]; congr 1; congr 1
      exact congrArg _ (Subtype.ext hmin_S₀)
    have hbG' : blockTerm G' linV S₀ =
        ((G'.induce (S₀ : Set V)).uniqueSourceAOCount ⟨u₀, hu₀⟩ : Polynomial ℤ) *
          Polynomial.X ^ (S₀.card - 1) := by
      simp only [blockTerm, hne₀, ↓reduceDIte]; congr 1; congr 1
      exact congrArg _ (Subtype.ext hmin_S₀)
    rw [hbG, hbG', hdc, hind_del, Nat.cast_add, add_mul, hpow]; ring
  rw [Finset.sum_congr rfl hjoin_split, Finset.sum_add_distrib, ← Finset.mul_sum, hsep_eq]; ring

private lemma acyclicExpansionPoly_eq_forestPolynomial_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V) (linV : LinearOrder V),
      Nat.card V + G.edgeSet.ncard ≤ n → G.acyclicExpansionPoly linV = G.forestPolynomial
  | 0, V, _, G, linV, hn => by
      let _ : IsEmpty V := (Nat.card_eq_zero.mp (by omega : Nat.card V = 0)).resolve_right
        (not_infinite_iff_finite.mpr ‹_›)
      rw [acyclicExpansionPoly_of_isEmpty, forestPolynomial_of_isEmpty]
  | n + 1, V, _, G, linV, hn => by
      classical
      by_cases hempty : IsEmpty V
      · rw [acyclicExpansionPoly_of_isEmpty, forestPolynomial_of_isEmpty]
      · have _ : Nonempty V := not_isEmpty_iff.mp hempty; cases nonempty_fintype V
        let u₀ := @Finset.min' V linV Finset.univ Finset.univ_nonempty
        have hmin : ∀ x : V, linV.le u₀ x :=
          fun x ↦ @Finset.min'_le V linV Finset.univ x (Finset.mem_univ x)
        by_cases hex : ∃ v₀ : V, G.Adj u₀ v₀
        · obtain ⟨v₀, hadj⟩ := hex
          have hdel_card : (G.deleteEdges {s(u₀, v₀)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
            rw [edgeSet_deleteEdges]
            have h := Set.ncard_sdiff_add_ncard_of_subset
              (Set.singleton_subset_iff.mpr (G.mem_edgeSet.mpr hadj)) (Set.toFinite _)
            rwa [Set.ncard_singleton] at h
          have hq_v := hadj.natCard_quotient_edgeSetoid_add_one
          have hq_e := hadj.ncard_edgeSet_contractEdge_add_one_le
          let _ : Finite (Quotient (edgeSetoid s(u₀, v₀))) :=
            Finite.of_surjective _ Quot.mk_surjective
          rw [acyclicExpansionPoly_eq_X_mul_contractEdge_add_deleteEdges linV hadj hmin,
            acyclicExpansionPoly_eq_forestPolynomial_aux n (G.contractEdge s(u₀, v₀)) _ (by omega),
            acyclicExpansionPoly_eq_forestPolynomial_aux n (G.deleteEdges {s(u₀, v₀)}) _ (by omega),
            hadj.forestPolynomial_eq_deleteEdges_add_X_mul_contractEdge, add_comm]
        · push Not at hex
          have hcard_u : Nat.card {x : V | x ≠ u₀} + 1 = Nat.card V := by
            rw [show ({x : V | x ≠ u₀} : Set V) = {u₀}ᶜ from rfl, Nat.card_coe_set_eq,
              Set.ncard_compl, Set.ncard_singleton]
            have := Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨‹Nonempty V›, inferInstance⟩)
            omega
          have hedge_le : (G.induce {x : V | x ≠ u₀}).edgeSet.ncard ≤ G.edgeSet.ncard := by
            let emb : {x : V | x ≠ u₀} ↪ V := Function.Embedding.subtype _
            rw [← Set.ncard_image_of_injective _ (Sym2.map.injective emb.injective)]
            refine Set.ncard_le_ncard ?_ (Set.toFinite _); rintro _ ⟨f, hf, rfl⟩
            induction f with | mk a b => exact G.mem_edgeSet.mpr ((G.induce _).mem_edgeSet.mp hf)
          rw [acyclicExpansionPoly_of_forall_not_adj_min linV hmin hex,
            acyclicExpansionPoly_eq_forestPolynomial_aux n (G.induce {x : V | x ≠ u₀}) _ (by omega),
            forestPolynomial_induce_ne_of_forall_not_adj hex]

/-- **Greene–Zaslavsky Theorem** (`A_G(X) = F_G(X)`): on any finite vertex type `V` and for any
explicit vertex linear order `linV`, `G.acyclicExpansionPoly linV = G.forestPolynomial`. -/
theorem acyclicExpansionPoly_eq_forestPolynomial {V : Type*} [Finite V]
    (G : SimpleGraph V) (linV : LinearOrder V) :
    G.acyclicExpansionPoly linV = G.forestPolynomial :=
  acyclicExpansionPoly_eq_forestPolynomial_aux (Nat.card V + G.edgeSet.ncard) G linV le_rfl

/-- On an edgeless graph `⊥` over a finite vertex type, `(⊥ : SimpleGraph V).acyclicExpansionPoly
linV = 1`. -/
@[simp] theorem acyclicExpansionPoly_bot {V : Type*} [Finite V] (linV : LinearOrder V) :
    (⊥ : SimpleGraph V).acyclicExpansionPoly linV = 1 := by
  rw [acyclicExpansionPoly_eq_forestPolynomial, forestPolynomial_bot]

/-- **Greene–Zaslavsky set-partition expansion of the chromatic polynomial**:
$\chi_G(X) = \sum_{\pi \in \mathcal{P}(V)} (-1)^{|V| - |\pi|}
  \left(\prod_{S \in \pi} \mathrm{ao}(G[S], \min(S))\right) X^{|\pi|}$. -/
theorem chromaticPolynomial_eq_sum_finpartition_uniqueSourceAOCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (linV : LinearOrder V) :
    (PaperLib.Combinatorics.chromaticPolynomial G) = ∑ π : Finpartition (Finset.univ : Finset V),
      (-1 : Polynomial ℤ) ^ (Fintype.card V - π.parts.card) *
        (∏ S ∈ π.parts.attach, ((G.induce (S.val : Set V)).uniqueSourceAOCount
          ⟨@Finset.min' V linV S.val (π.nonempty_of_mem_parts S.property),
            @Finset.min'_mem V linV S.val (π.nonempty_of_mem_parts S.property)⟩ : Polynomial ℤ)) *
        Polynomial.X ^ π.parts.card := by
  symm; refine eq_chromaticPolynomial_of_eval fun q hq ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_natCast, ← G.aeval_chromaticPolynomial_nat q,
    G.aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial hq0,
    ← G.acyclicExpansionPoly_eq_forestPolynomial linV, acyclicExpansionPoly_eq_sum_finpartition,
    Nat.card_eq_fintype_card, Polynomial.eval_finsetSum, Int.cast_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hfact : (∏ S ∈ π.parts.attach, ((G.induce (S.val : Set V)).uniqueSourceAOCount
      ⟨@Finset.min' V linV S.val (π.nonempty_of_mem_parts S.property),
        @Finset.min'_mem V linV S.val (π.nonempty_of_mem_parts S.property)⟩ : Polynomial ℤ) *
      Polynomial.X ^ (S.val.card - 1)) =
      (∏ S ∈ π.parts.attach, ((G.induce (S.val : Set V)).uniqueSourceAOCount
        ⟨@Finset.min' V linV S.val (π.nonempty_of_mem_parts S.property),
          @Finset.min'_mem V linV S.val (π.nonempty_of_mem_parts S.property)⟩ : Polynomial ℤ)) *
        Polynomial.X ^ (Fintype.card V - π.parts.card) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.sum_attach π.parts fun S ↦ S.card - 1, sum_parts_card_sub_one]
  rw [hfact]
  have hqpow : (q : ℚ) ^ Fintype.card V =
      (q : ℚ) ^ (Fintype.card V - π.parts.card) * (q : ℚ) ^ π.parts.card := by
    rw [← pow_add, Nat.sub_add_cancel (by simpa using π.card_parts_le_card)]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_natCast, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_prod, map_mul, map_pow, map_prod,
    map_natCast, Polynomial.aeval_X, hqpow]
  calc (-1 : ℚ) ^ (Fintype.card V - π.parts.card) * _ * (q : ℚ) ^ π.parts.card
      = ((q : ℚ) * (-1 / (q : ℚ))) ^ (Fintype.card V - π.parts.card) *
          (q : ℚ) ^ π.parts.card * _ := by
            rw [show (q : ℚ) * (-1 / (q : ℚ)) = -1 by field_simp [hq0]]; ring
    _ = _ := by rw [mul_pow]; ring

/-- Reciprocal evaluation identity relating `G.chromaticPolynomial` and `G.acyclicExpansionPoly`
over any field `K` (`x ≠ 0`). -/
theorem aeval_chromaticPolynomial_eq_pow_mul_acyclicExpansionPoly {V K : Type*} [Finite V]
    [Field K] (G : SimpleGraph V) (linV : LinearOrder V) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x (PaperLib.Combinatorics.chromaticPolynomial G) =
      x ^ Nat.card V * Polynomial.aeval (-1 / x) (G.acyclicExpansionPoly linV) := by
  rw [G.acyclicExpansionPoly_eq_forestPolynomial linV,
    G.aeval_chromaticPolynomial_eq_pow_mul_forestPolynomial hx]

/-- Dual reciprocal evaluation identity expressing `G.acyclicExpansionPoly` in terms of
`G.chromaticPolynomial` over any field `K` (`x ≠ 0`). -/
theorem aeval_acyclicExpansionPoly_eq_neg_pow_mul_chromaticPolynomial {V K : Type*} [Finite V]
    [Field K] (G : SimpleGraph V) (linV : LinearOrder V) {x : K} (hx : x ≠ 0) :
    Polynomial.aeval x (G.acyclicExpansionPoly linV) =
      (-x) ^ Nat.card V * Polynomial.aeval (-1 / x) (PaperLib.Combinatorics.chromaticPolynomial G)
        := by
  rw [G.acyclicExpansionPoly_eq_forestPolynomial linV,
    G.aeval_forestPolynomial_eq_neg_pow_mul_chromaticPolynomial hx]

/-- **Greene–Zaslavsky coefficient identity**: for every vertex `u` of a finite graph `H`,
$\mathrm{ao}(H, u) = [X^{|W| - 1}]\,F_H(X)$. -/
theorem uniqueSourceAOCount_eq_coeff_forestPolynomial {W : Type*} [Finite W]
    (H : SimpleGraph W) (u : W) :
    (H.uniqueSourceAOCount u : ℤ) = H.forestPolynomial.coeff (Nat.card W - 1) := by
  let _ : Nonempty W := ⟨u⟩; cases nonempty_fintype W; classical
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨u⟩
  let e₀ := Fintype.equivFin W
  let σ : W ≃ Fin (Fintype.card W) := e₀.trans (Equiv.swap (e₀ u) ⟨0, hpos⟩)
  let linW : LinearOrder W := comapVertexLinearOrder inferInstance σ.toEmbedding
  have hmin : ∀ x : W, linW.le u x := fun x ↦ by
    change σ u ≤ σ x; rw [show σ u = ⟨0, hpos⟩ by simp [σ]]; exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  rw [← H.acyclicExpansionPoly_eq_forestPolynomial linW, acyclicExpansionPoly_eq_sum_prod_blockTerm,
    Nat.card_eq_fintype_card, Polynomial.finsetSum_coeff]
  have huniv_ne : (Finset.univ : Finset W) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  let π₀ : Finpartition (Finset.univ : Finset W) := Finpartition.indiscrete huniv_ne
  rw [Finset.sum_eq_single π₀]
  · rw [show π₀.parts = {Finset.univ} from rfl, Finset.prod_singleton]
    have hmin_univ : @Finset.min' W linW Finset.univ Finset.univ_nonempty = u :=
      @le_antisymm W linW.toPartialOrder _ _
        (@Finset.min'_le W linW Finset.univ u (Finset.mem_univ u)) (hmin _)
    let isoU : H.induce ((Finset.univ : Finset W) : Set W) ≃g H :=
      { toEquiv := ⟨Subtype.val, fun w ↦ ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w)⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
        map_rel_iff' := Iff.rfl }
    have hu_eq : (H.induce ((Finset.univ : Finset W) : Set W)).uniqueSourceAOCount
        ⟨@Finset.min' W linW Finset.univ Finset.univ_nonempty,
          @Finset.min'_mem W linW Finset.univ Finset.univ_nonempty⟩ = H.uniqueSourceAOCount u := by
      rw [isoU.uniqueSourceAOCount_eq]; exact congrArg H.uniqueSourceAOCount hmin_univ
    simp only [blockTerm, Finset.univ_nonempty, ↓reduceDIte, Finset.card_univ, hu_eq,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte,
      mul_one]
  · intro π _ hne
    have hgt : 1 < π.parts.card := by
      have h1 : 1 ≤ π.parts.card := Finset.one_le_card.mpr (π.parts_nonempty huniv_ne)
      by_contra hle; obtain ⟨S, hS⟩ := Finset.card_eq_one.mp (by omega : π.parts.card = 1)
      exact hne (Finpartition.ext_iff.mpr (hS.trans (congrArg singleton
        (by simpa [hS] using π.sup_parts : S = Finset.univ))))
    have hprod_eq : (∏ S ∈ π.parts, blockTerm H linW S) =
        Polynomial.C (∏ S ∈ π.parts, if hS : S.Nonempty then
          ((H.induce (S : Set W)).uniqueSourceAOCount
            ⟨@Finset.min' W linW S hS, @Finset.min'_mem W linW S hS⟩ : ℤ) else 1) *
          Polynomial.X ^ (Fintype.card W - π.parts.card) := by
      rw [map_prod, ← sum_parts_card_sub_one π, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun S hS ↦ by simp [blockTerm, π.nonempty_of_mem_parts hS]
    have hle_parts : π.parts.card ≤ Fintype.card W := by simpa using π.card_parts_le_card
    have hne_deg : Fintype.card W - 1 ≠ Fintype.card W - π.parts.card := by omega
    simp only [hprod_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne_deg, ↓reduceIte,
      mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ π₀)).elim

/-- Signed linear-coefficient identity $\mathrm{ao}(H, u) = (-1)^{|W| - 1} [X^1]\,\chi_H(X)$. -/
theorem uniqueSourceAOCount_eq_signed_coeff_chromaticPolynomial {W : Type*} [Finite W]
    (H : SimpleGraph W) (u : W) : (H.uniqueSourceAOCount u : ℤ) =
      (-1 : ℤ) ^ (Nat.card W - 1) * (PaperLib.Combinatorics.chromaticPolynomial H).coeff 1 := by
  have hpos : 1 ≤ Nat.card W :=
    Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨u⟩, inferInstance⟩)
  rw [H.uniqueSourceAOCount_eq_coeff_forestPolynomial u,
    H.coeff_forestPolynomial (Nat.sub_le _ 1), show Nat.card W - (Nat.card W - 1) = 1 by omega]

/-- **Greene–Zaslavsky source invariance**: on any finite simple graph `H`,
$\mathrm{ao}(H, u) = \mathrm{ao}(H, v)$ for all vertices `u, v : W`. -/
theorem uniqueSourceAOCount_eq {W : Type*} [Finite W] (H : SimpleGraph W) (u v : W) :
    H.uniqueSourceAOCount u = H.uniqueSourceAOCount v :=
  Int.ofNat.inj <| (H.uniqueSourceAOCount_eq_coeff_forestPolynomial u).trans
    (H.uniqueSourceAOCount_eq_coeff_forestPolynomial v).symm
end PolynomialRecursionAndGreeneZaslavsky

section Witnesses
/-- Concrete orientation witness on `completeGraph (Fin 3)`: the standard linear-order acyclic
orientation has unique source `0`. -/
theorem hasUniqueSource_ofLinearOrder_completeGraph_fin_three :
    (AcyclicOrientation.ofLinearOrder (completeGraph (Fin 3))).HasUniqueSource 0 := by
  rw [AcyclicOrientation.hasUniqueSource_iff_forall_ne_exists_adj]; intro w hw
  exact ⟨0, (AcyclicOrientation.ofLinearOrder_adj_iff (completeGraph (Fin 3)) 0 w).mpr
    ⟨hw.symm, Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)⟩⟩

/-- Triangle witness: `(completeGraph (Fin 3)).uniqueSourceAOCount u = 2` for every `u : Fin 3`. -/
theorem uniqueSourceAOCount_completeGraph_fin_three (u : Fin 3) :
    (completeGraph (Fin 3)).uniqueSourceAOCount u = 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [uniqueSourceAOCount_eq_coeff_forestPolynomial, forestPolynomial_completeGraph_fin_three,
    Nat.card_fin]; simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Triangle polynomial witness: `(completeGraph (Fin 3)).acyclicExpansionPoly linV =
1 + 3X + 2X^2` for every linear order `linV` on `Fin 3`. -/
theorem acyclicExpansionPoly_completeGraph_fin_three (linV : LinearOrder (Fin 3)) :
    (completeGraph (Fin 3)).acyclicExpansionPoly linV =
      1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [acyclicExpansionPoly_eq_forestPolynomial, forestPolynomial_completeGraph_fin_three]

/-- Four-cycle witness: `(cycleGraph 4).uniqueSourceAOCount u = 3` for every `u : Fin 4`. -/
theorem uniqueSourceAOCount_cycleGraph_four (u : Fin 4) :
    (cycleGraph 4).uniqueSourceAOCount u = 3 := by
  apply Nat.cast_injective (R := ℤ)
  rw [uniqueSourceAOCount_eq_coeff_forestPolynomial, forestPolynomial_cycleGraph_four,
    Nat.card_fin]; simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Four-cycle polynomial witness: `(cycleGraph 4).acyclicExpansionPoly linV =
1 + 4X + 6X^2 + 3X^3` for every linear order `linV` on `Fin 4`. -/
theorem acyclicExpansionPoly_cycleGraph_four (linV : LinearOrder (Fin 4)) :
    (cycleGraph 4).acyclicExpansionPoly linV =
      1 + 4 * Polynomial.X + 6 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 := by
  rw [acyclicExpansionPoly_eq_forestPolynomial, forestPolynomial_cycleGraph_four]
end Witnesses
end SimpleGraph
