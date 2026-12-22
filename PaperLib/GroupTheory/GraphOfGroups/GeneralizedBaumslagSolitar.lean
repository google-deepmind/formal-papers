module

public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import PaperLib.GroupTheory.SpecificGroups.Affine
public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar

/-!
# Generalized Baumslag–Solitar Groups and Kropholler's Theorem

This module defines generalized Baumslag–Solitar (GBS) graphs of groups and GBS groups over Serre
graphs, constructs the one-dimensional rational affine group `Group.AffOneRat` via
`TauCeti.affineAction ℚ` and `TauCeti.AffineGroup ℚ`, proves Kropholler's theorem that every GBS
group is free-by-metabelian, and realizes classical Baumslag–Solitar groups `BaumslagSolitar m n`
($m, n \neq 0$) together with concrete positive and negative witnesses.

## Main declarations

- `TauCeti.GraphOfGroups.IsGBS`, `TauCeti.GraphOfGroups.isGBS_def`,
  `TauCeti.GraphOfGroups.isGBS_iff`,
  `TauCeti.GraphOfGroups.IsGBS.isMulTorsionFree_vertexGroup`,
  `TauCeti.GraphOfGroups.IsGBS.isMulTorsionFree_π₁Tree`:
  GBS graphs of groups and torsion-freeness of their fundamental groups.
- `Group.IsGeneralizedBaumslagSolitar`, `Group.isGeneralizedBaumslagSolitar_def`,
  `Group.isGeneralizedBaumslagSolitar_iff`, `Group.IsGeneralizedBaumslagSolitar.congr`,
  `Group.isGeneralizedBaumslagSolitar_congr`,
  `Group.IsGeneralizedBaumslagSolitar.isMulTorsionFree`:
  GBS groups, isomorphism invariance, and torsion-freeness.
- `Group.affOneRatScaleAction`, `Group.affOneRatScaleAction_def`,
  `Group.affOneRatScaleAction_apply_toAdd`, `Group.affOneRatScaleAction_apply_ofAdd`,
  `Group.AffOneRat`, `Group.affOneRatEquivAffineGroup`, `Group.derivedSeries_two_affOneRat`,
  `Group.instIsSolvableAffOneRat`:
  the rational affine group $\mathrm{Aff}_1(\mathbb{Q}) = \mathbb{Q} \rtimes \mathbb{Q}^\times$
  and its metabelian solvability.
- `TauCeti.GraphOfGroups.IsGBS.exists_hom_affOneRat_injective_vertex`,
  `TauCeti.GraphOfGroups.IsGBS.exists_free_ker_metabelian_quotient`,
  `Group.IsGeneralizedBaumslagSolitar.exists_free_normal_metabelian_quotient`:
  Kropholler's rational affine representation and free-by-metabelian theorem.
- `BaumslagSolitar.isGeneralizedBaumslagSolitar`,
  `Group.isGeneralizedBaumslagSolitar_multiplicative_int`,
  `Group.isGeneralizedBaumslagSolitar_baumslagSolitar_two_three`,
  `Group.not_isGeneralizedBaumslagSolitar_multiplicative_zmod_two`:
  realization of `BaumslagSolitar m n` ($m, n \neq 0$) and `[Nontrivial]` positive and negative
  witnesses.
-/

public section

universe u v w x

/-! ### Part 1: Rational affine group `Group.AffOneRat` and metabelian solvability -/

namespace Group

/-- Scaling action `ℚˣ →* MulAut (Multiplicative ℚ)` by rational multiplication, defined via
`TauCeti.affineAction ℚ`. -/
@[expose] def affOneRatScaleAction : ℚˣ →* MulAut (Multiplicative ℚ) :=
  TauCeti.affineAction ℚ

/-- Definitional unfolding of `Group.affOneRatScaleAction`. -/
theorem affOneRatScaleAction_def :
    affOneRatScaleAction = TauCeti.affineAction ℚ := (rfl)

/-- Action of `Group.affOneRatScaleAction u` on `x : Multiplicative ℚ` in additive coordinates. -/
@[simp, grind =] theorem affOneRatScaleAction_apply_toAdd (u : ℚˣ) (x : Multiplicative ℚ) :
    (affOneRatScaleAction u x).toAdd = (u : ℚ) * x.toAdd :=
  TauCeti.affineAction_apply_toAdd u x

/-- Action of `Group.affOneRatScaleAction u` on `Multiplicative.ofAdd q`. -/
@[simp, grind =] theorem affOneRatScaleAction_apply_ofAdd (u : ℚˣ) (q : ℚ) :
    affOneRatScaleAction u (Multiplicative.ofAdd q) = Multiplicative.ofAdd ((u : ℚ) * q) :=
  Multiplicative.toAdd.injective (TauCeti.affineAction_apply_toAdd u (Multiplicative.ofAdd q))

/-- The one-dimensional rational affine group $\mathrm{Aff}_1(\mathbb{Q}) =
\mathbb{Q} \rtimes \mathbb{Q}^\times$. -/
abbrev AffOneRat : Type := Multiplicative ℚ ⋊[affOneRatScaleAction] ℚˣ

/-- Canonical isomorphism identifying `Group.AffOneRat` with `TauCeti.AffineGroup ℚ`. -/
@[expose] def affOneRatEquivAffineGroup : AffOneRat ≃* TauCeti.AffineGroup ℚ where
  toFun g := ⟨g.left, g.right⟩
  invFun g := ⟨g.left, g.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := SemidirectProduct.ext rfl rfl

@[simp, grind =] theorem affOneRatEquivAffineGroup_left (g : AffOneRat) :
    (affOneRatEquivAffineGroup g).left = g.left := (rfl)

@[simp, grind =] theorem affOneRatEquivAffineGroup_right (g : AffOneRat) :
    (affOneRatEquivAffineGroup g).right = g.right := (rfl)

@[simp, grind =] theorem affOneRatEquivAffineGroup_symm_left (g : TauCeti.AffineGroup ℚ) :
    (affOneRatEquivAffineGroup.symm g).left = g.left := (rfl)

@[simp, grind =] theorem affOneRatEquivAffineGroup_symm_right (g : TauCeti.AffineGroup ℚ) :
    (affOneRatEquivAffineGroup.symm g).right = g.right := (rfl)

/-- Conjugating a pure translation in `Group.AffOneRat` by a pure scaling element scales its
rational translation parameter. -/
@[simp, grind =] theorem affOneRat_inr_mul_inl_mul_inr_inv (u : ℚˣ) (q : ℚ) :
    (SemidirectProduct.inr u : AffOneRat) * SemidirectProduct.inl (Multiplicative.ofAdd q) *
      (SemidirectProduct.inr u)⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((u : ℚ) * q)) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut, affOneRatScaleAction_apply_ofAdd]

/-- The second derived subgroup of `Group.AffOneRat` is trivial: `Group.AffOneRat` is
metabelian. -/
theorem derivedSeries_two_affOneRat : Subgroup.derivedSeries AffOneRat 2 = ⊥ := by
  have hbot : Subgroup.derivedSeries (TauCeti.AffineGroup ℚ) 2 = ⊥ :=
    TauCeti.AffineGroup.derivedSeries_two_eq_bot ℚ
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (affOneRatEquivAffineGroup.injective ?_)
  have hmem : affOneRatEquivAffineGroup g ∈ Subgroup.derivedSeries (TauCeti.AffineGroup ℚ) 2 :=
    Subgroup.map_derivedSeries_le_derivedSeries affOneRatEquivAffineGroup.toMonoidHom 2
      ⟨g, hg, rfl⟩
  rw [hbot, Subgroup.mem_bot] at hmem
  simpa only [map_one] using hmem

/-- `Group.AffOneRat` is solvable (of derived length at most `2`). -/
instance instIsSolvableAffOneRat : IsSolvable AffOneRat :=
  ⟨⟨2, derivedSeries_two_affOneRat⟩⟩

end Group

/-! ### Part 2: Generalized Baumslag–Solitar graphs of groups and Kropholler's theorem -/

namespace TauCeti.GraphOfGroups

/-- A graph of groups `𝔸` over a Serre graph `Γ` is a *generalized Baumslag–Solitar (GBS) graph
of groups* when `Γ` has finitely many vertices and darts and every vertex group and geometric-edge
group is isomorphic to `Multiplicative ℤ`. -/
def IsGBS {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) : Prop :=
  Finite Γ.V ∧ Finite Γ.E ∧
    (∀ v : Γ.V, Nonempty (𝔸.vertexGroup v ≃* Multiplicative ℤ)) ∧
    (∀ e : Γ.GeomEdge, Nonempty (𝔸.edgeGroup e ≃* Multiplicative ℤ))

/-- Definitional unfolding of `TauCeti.GraphOfGroups.IsGBS`. -/
theorem isGBS_def {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    𝔸.IsGBS =
      (Finite Γ.V ∧ Finite Γ.E ∧
        (∀ v : Γ.V, Nonempty (𝔸.vertexGroup v ≃* Multiplicative ℤ)) ∧
        (∀ e : Γ.GeomEdge, Nonempty (𝔸.edgeGroup e ≃* Multiplicative ℤ))) :=
  (rfl)

/-- Characterization of `TauCeti.GraphOfGroups.IsGBS`. -/
@[simp, grind =] theorem isGBS_iff {Γ : SerreGraph.{u, v}} (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    𝔸.IsGBS ↔
      Finite Γ.V ∧ Finite Γ.E ∧
        (∀ v : Γ.V, Nonempty (𝔸.vertexGroup v ≃* Multiplicative ℤ)) ∧
        (∀ e : Γ.GeomEdge, Nonempty (𝔸.edgeGroup e ≃* Multiplicative ℤ)) :=
  Iff.rfl

namespace IsGBS

section Torsion

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- Every vertex group of a GBS graph of groups is torsion-free. -/
theorem isMulTorsionFree_vertexGroup (hGBS : 𝔸.IsGBS) (v : Γ.V) :
    IsMulTorsionFree (𝔸.vertexGroup v) := by
  obtain ⟨ψ⟩ := hGBS.2.2.1 v
  exact IsMulTorsionFree.of_not_isOfFinOrder fun g hg hfin ↦ by
    have hfin' : IsOfFinOrder (ψ g) := ψ.toMonoidHom.isOfFinOrder hfin
    exact hg (ψ.injective ((hfin'.eq_one').trans (map_one ψ).symm))

/-- Over any spanning tree `T`, the fundamental group `π₁(𝔸, T.darts)` of a GBS graph of groups
is torsion-free. -/
theorem isMulTorsionFree_π₁Tree (hGBS : 𝔸.IsGBS) (T : Γ.SpanningTree) :
    IsMulTorsionFree (𝔸.π₁Tree T.darts) := by
  have : ∀ v : Γ.V, IsMulTorsionFree (𝔸.vertexGroup v) := hGBS.isMulTorsionFree_vertexGroup
  exact π₁Tree.isMulTorsionFree_of_vertexGroup T

end Torsion

section Kropholler

/-- Over a spanning tree `T` with base vertex `a`, any reversal-equivariant dart weight
`wt : Γ.E → ℚˣ` (`wt (Γ.rev e) = (wt e)⁻¹`) trivializes along `T` via `s v := weight (T.path a v)`:
for every `e ∈ T.darts`, `s (Γ.src e) * wt e = s (Γ.tgt e)`. -/
private theorem treeWeight_src_mul_eq_tgt {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree)
    (a : Γ.V) (wt : Γ.E → ℚˣ) (hwt : ∀ e, wt (Γ.rev e) = (wt e)⁻¹)
    {e : Γ.E} (he : e ∈ T.darts) :
    (T.path a (Γ.src e)).weight (fun {x y : Γ.V} (d : x ⟶ y) ↦ wt d.val) * wt e =
      (T.path a (Γ.tgt e)).weight (fun {x y : Γ.V} (d : x ⟶ y) ↦ wt d.val) := by
  let S := Γ.restrict T.darts T.rev_mem
  let j := Γ.restrictInclusion T.darts T.rev_mem
  have hmem_src : ∀ d ∈ SerreGraph.Path.darts Γ (T.path a (Γ.src e)), d ∈ T.darts :=
    fun _ hd ↦ T.mem_of_mem_darts_path hd
  have hmem_tgt : ∀ d ∈ SerreGraph.Path.darts Γ (T.path a (Γ.tgt e)), d ∈ T.darts :=
    fun _ hd ↦ T.mem_of_mem_darts_path hd
  obtain ⟨p, hp⟩ := Γ.exists_restrict_path T.darts T.rev_mem (T.path a (Γ.src e)) hmem_src
  obtain ⟨q, hq⟩ := Γ.exists_restrict_path T.darts T.rev_mem (T.path a (Γ.tgt e)) hmem_tgt
  let p' : S.Path a (S.tgt ⟨e, he⟩) := p.cons (S.dart ⟨e, he⟩)
  have hred : SerreGraph.Path.reduce S p' = SerreGraph.Path.reduce S q :=
    T.isTree.isAcyclic.eq_of_isReduced
      (SerreGraph.Path.isReduced_reduce S p') (SerreGraph.Path.isReduced_reduce S q)
  have hhom : SerreGraph.Path.Homotopic S p' q :=
    (SerreGraph.Path.homotopic_iff_reduce_eq S).mpr hred
  have hwtS : ∀ d : S.E, wt (S.rev d).val = (wt d.val)⁻¹ := fun d ↦ hwt d.val
  have hweq := hhom.weight_eq S (fun d ↦ wt d.val) hwtS
  have hmap_weight : ∀ {x y : S.V} (r : S.Path x y),
      ((Γ.restrictInclusion T.darts T.rev_mem).toPrefunctor.mapPath r).weight
          (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) =
        r.weight (fun {u₁ u₂ : S.V} (d : u₁ ⟶ u₂) ↦ wt d.val) := by
    intro x y r
    induction r with
    | nil => simp only [Prefunctor.mapPath_nil, Quiver.Path.weight_nil]
    | cons r d ih => simp only [Prefunctor.mapPath_cons, Quiver.Path.weight_cons, ih]; rfl
  have hwp : (T.path a (Γ.src e)).weight (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) =
      ((Γ.restrictInclusion T.darts T.rev_mem).toPrefunctor.mapPath p).weight
        (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) :=
    congrArg (Quiver.Path.weight (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val)) hp.symm
  have hwq : ((Γ.restrictInclusion T.darts T.rev_mem).toPrefunctor.mapPath q).weight
        (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) =
      (T.path a (Γ.tgt e)).weight (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) :=
    congrArg (Quiver.Path.weight (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val)) hq
  calc (T.path a (Γ.src e)).weight (fun {x y : Γ.V} (d : x ⟶ y) ↦ wt d.val) * wt e
      = p.weight (fun {u₁ u₂ : S.V} (d : u₁ ⟶ u₂) ↦ wt d.val) * wt e := by
        rw [hwp, hmap_weight p]
    _ = p'.weight (fun {u₁ u₂ : S.V} (d : u₁ ⟶ u₂) ↦ wt d.val) := by
        simp only [p', Quiver.Path.weight_cons, SerreGraph.dart_val]
    _ = q.weight (fun {u₁ u₂ : S.V} (d : u₁ ⟶ u₂) ↦ wt d.val) := hweq
    _ = (T.path a (Γ.tgt e)).weight (fun {u₁ u₂ : Γ.V} (d : u₁ ⟶ u₂) ↦ wt d.val) := by
        rw [← hmap_weight q, hwq]

private theorem cast_edgeGroup_symm_ofAdd_one {Γ : SerreGraph.{u, v}}
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ}
    (η : ∀ y : Γ.GeomEdge, 𝔸.edgeGroup y ≃* Multiplicative ℤ) (e : Γ.E) :
    MulEquiv.cast (M := 𝔸.edgeGroup) (Γ.toGeomEdge_rev e)
        ((η (Γ.toGeomEdge (Γ.rev e))).symm (Multiplicative.ofAdd 1)) =
      (η (Γ.toGeomEdge e)).symm (Multiplicative.ofAdd 1) := by
  have key : ∀ (y₁ y₂ : Γ.GeomEdge) (h : y₁ = y₂),
      MulEquiv.cast (M := 𝔸.edgeGroup) h ((η y₁).symm (Multiplicative.ofAdd 1)) =
        (η y₂).symm (Multiplicative.ofAdd 1) := by
    rintro y₁ _ rfl; rfl
  exact key _ _ (Γ.toGeomEdge_rev e)

private theorem isDerivedSeries_bot_of_injective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) {n : ℕ}
    (hn : Subgroup.derivedSeries H n = ⊥) : Subgroup.derivedSeries G n = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hf ?_)
  have hmem : f g ∈ Subgroup.derivedSeries H n :=
    Subgroup.map_derivedSeries_le_derivedSeries f n ⟨g, hg, rfl⟩
  rw [hn, Subgroup.mem_bot] at hmem
  simpa only [map_one] using hmem

/-- **Kropholler's Rational Affine Representation** (`[Kropholler_GBS, Thm C]`): for any GBS graph
of groups `𝔸` over `Γ` and spanning tree `T`, there exists a group homomorphism
`φ : 𝔸.π₁Tree T.darts →* Group.AffOneRat` that is injective on every vertex group along
`π₁Tree.of T.darts v`. -/
theorem exists_hom_affOneRat_injective_vertex {Γ : SerreGraph.{u, v}}
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} (hGBS : 𝔸.IsGBS) (T : Γ.SpanningTree) :
    ∃ φ : 𝔸.π₁Tree T.darts →* Group.AffOneRat,
      ∀ v : Γ.V, Function.Injective (φ.comp (π₁Tree.of T.darts v)) := by
  classical
  let ψ : ∀ v : Γ.V, 𝔸.vertexGroup v ≃* Multiplicative ℤ :=
    fun v ↦ (hGBS.2.2.1 v).some
  let η : ∀ y : Γ.GeomEdge, 𝔸.edgeGroup y ≃* Multiplicative ℤ :=
    fun y ↦ (hGBS.2.2.2 y).some
  let cGen : ∀ e : Γ.E, 𝔸.edgeGroup (Γ.toGeomEdge e) :=
    fun e ↦ (η (Γ.toGeomEdge e)).symm (Multiplicative.ofAdd 1)
  let m : Γ.E → ℤ := fun e ↦ Multiplicative.toAdd (ψ (Γ.src e) (𝔸.α e (cGen e)))
  let n : Γ.E → ℤ := fun e ↦ Multiplicative.toAdd (ψ (Γ.tgt e) (𝔸.ω e (cGen e)))
  have hc_ne : ∀ e : Γ.E, cGen e ≠ 1 := fun e h ↦ by
    have h1 : (Multiplicative.ofAdd (1 : ℤ)) = 1 := by
      simpa only [cGen, map_one, MulEquiv.apply_symm_apply] using congrArg (η (Γ.toGeomEdge e)) h
    have h0 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
    omega
  have hm_ne : ∀ e : Γ.E, m e ≠ 0 := fun e h ↦ hc_ne e <|
    𝔸.α_injective e <| (ψ (Γ.src e)).injective <| Multiplicative.toAdd.injective <| by
      simpa only [m, map_one, toAdd_one] using h
  have hn_ne : ∀ e : Γ.E, n e ≠ 0 := fun e h ↦ hc_ne e <|
    𝔸.ω_injective e <| (ψ (Γ.tgt e)).injective <| Multiplicative.toAdd.injective <| by
      simpa only [n, map_one, toAdd_one] using h
  have hm_rev : ∀ e : Γ.E, m (Γ.rev e) = n e := fun e ↦ by
    dsimp only [m, n]
    have hcast : ∀ (v₁ v₂ : Γ.V) (hv : v₁ = v₂) (g : 𝔸.vertexGroup v₁),
        Multiplicative.toAdd (ψ v₂ (MulEquiv.cast (M := 𝔸.vertexGroup) hv g)) =
          Multiplicative.toAdd (ψ v₁ g) := by
      rintro v₁ _ rfl g; rfl
    have hα : 𝔸.α (Γ.rev e) (cGen (Γ.rev e)) = 𝔸.ω e (cGen e) := by
      rw [𝔸.α_rev_apply e (cGen (Γ.rev e)), cast_edgeGroup_symm_ofAdd_one η e]
    rw [hα]
    exact hcast (Γ.tgt e) (Γ.src (Γ.rev e)) (Γ.src_rev e).symm (𝔸.ω e (cGen e))
  have hn_rev : ∀ e : Γ.E, n (Γ.rev e) = m e := fun e ↦ by
    simpa only [Γ.rev_rev] using (hm_rev (Γ.rev e)).symm
  let wt : Γ.E → ℚˣ := fun e ↦ Units.mk0 ((m e : ℚ) / (n e : ℚ))
    (div_ne_zero (Int.cast_ne_zero.mpr (hm_ne e)) (Int.cast_ne_zero.mpr (hn_ne e)))
  have hwt : ∀ e : Γ.E, wt (Γ.rev e) = (wt e)⁻¹ := fun e ↦ Units.ext <| by
    simp only [wt, Units.val_inv_eq_inv_val, Units.val_mk0, hm_rev e, hn_rev e, inv_div]
  obtain ⟨a⟩ := (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1
  let s : Γ.V → ℚˣ := fun v ↦ (T.path a v).weight (fun {x y : Γ.V} (d : x ⟶ y) ↦ wt d.val)
  have hs_tree : ∀ {e : Γ.E}, e ∈ T.darts → s (Γ.src e) * wt e = s (Γ.tgt e) :=
    fun he ↦ treeWeight_src_mul_eq_tgt T a wt hwt he
  let φv : ∀ v : Γ.V, 𝔸.vertexGroup v →* Group.AffOneRat := fun v ↦
    { toFun := fun g ↦
        SemidirectProduct.inl (Multiplicative.ofAdd ((s v : ℚ) * Multiplicative.toAdd (ψ v g)))
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [map_mul, toAdd_mul, Int.cast_add, mul_add, ofAdd_add] }
  let u : Γ.E → ℚˣ := fun e ↦ s (Γ.src e) * wt e * (s (Γ.tgt e))⁻¹
  have hu_tree : ∀ e ∈ T.darts, u e = 1 := fun e he ↦ by
    simp only [u, hs_tree he, mul_inv_cancel]
  have hu_rev : ∀ e : Γ.E, u (Γ.rev e) = (u e)⁻¹ := fun e ↦ by
    simp only [u, Γ.src_rev, Γ.tgt_rev, hwt e]
    group
  let hDart : Γ.E → Group.AffOneRat := fun e ↦ SemidirectProduct.inr (u e)
  have hT : ∀ e ∈ T.darts, hDart e = 1 := fun e he ↦ by
    simp only [hDart, hu_tree e he, map_one]
  have hrev : ∀ e : Γ.E, hDart (Γ.rev e) = (hDart e)⁻¹ := fun e ↦ by
    simp only [hDart, hu_rev e, map_inv]
  have hrel : ∀ (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)),
      hDart e * φv (Γ.tgt e) (𝔸.ω e c) * (hDart e)⁻¹ = φv (Γ.src e) (𝔸.α e c) := by
    intro e c
    let k : ℤ := Multiplicative.toAdd (η (Γ.toGeomEdge e) c)
    have hc_pow : c = cGen e ^ k := by
      apply (η (Γ.toGeomEdge e)).injective
      simp only [cGen, map_zpow, MulEquiv.apply_symm_apply, k]
      exact Multiplicative.toAdd.injective (by simp)
    have hα_val : Multiplicative.toAdd (ψ (Γ.src e) (𝔸.α e c)) = k * m e := by
      rw [hc_pow, map_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
    have hω_val : Multiplicative.toAdd (ψ (Γ.tgt e) (𝔸.ω e c)) = k * n e := by
      rw [hc_pow, map_zpow, map_zpow, toAdd_zpow, smul_eq_mul]
    simp only [hDart, φv, MonoidHom.coe_mk, OneHom.coe_mk,
      Group.affOneRat_inr_mul_inl_mul_inr_inv, hα_val, hω_val, Int.cast_mul]
    congr 2
    have hu_eq : (u e : ℚ) = (s (Γ.src e) : ℚ) * ((m e : ℚ) / (n e : ℚ)) * (s (Γ.tgt e) : ℚ)⁻¹ := by
      simp [u, wt]
    have hn0 : (n e : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hn_ne e)
    have hs0 : (s (Γ.tgt e) : ℚ) ≠ 0 := Units.ne_zero _
    rw [hu_eq]
    field_simp
  refine ⟨π₁Tree.lift φv hDart hT hrev hrel, fun v g₁ g₂ h ↦ ?_⟩
  simp only [MonoidHom.comp_apply, π₁Tree.lift_of] at h
  have hadd : (s v : ℚ) * (Multiplicative.toAdd (ψ v g₁) : ℤ) =
      (s v : ℚ) * (Multiplicative.toAdd (ψ v g₂) : ℤ) :=
    Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
  have hmul : (Multiplicative.toAdd (ψ v g₁) : ℤ) = Multiplicative.toAdd (ψ v g₂) :=
    Int.cast_injective (mul_left_cancel₀ (Units.ne_zero (s v)) hadd)
  exact (ψ v).injective (Multiplicative.toAdd.injective hmul)

/-- **Kropholler's Free-by-Metabelian Theorem (Graph-of-Groups Form)** (`[Kropholler_GBS, Thm C]`):
for any GBS graph of groups `𝔸` over `Γ` with spanning tree `T`, there exists
`φ : 𝔸.π₁Tree T.darts →* Group.AffOneRat` such that `φ.ker` is a free group,
`Subgroup.derivedSeries (𝔸.π₁Tree T.darts ⧸ φ.ker) 2 = ⊥`, and
`Group.IsSolvable (𝔸.π₁Tree T.darts ⧸ φ.ker)`. -/
theorem exists_free_ker_metabelian_quotient {Γ : SerreGraph.{u, v}}
    {𝔸 : GraphOfGroups.{u, v, w, x} Γ} (hGBS : 𝔸.IsGBS) (T : Γ.SpanningTree) :
    ∃ φ : 𝔸.π₁Tree T.darts →* Group.AffOneRat,
      IsFreeGroup φ.ker ∧
        Subgroup.derivedSeries (𝔸.π₁Tree T.darts ⧸ φ.ker) 2 = ⊥ ∧
        Group.IsSolvable (𝔸.π₁Tree T.darts ⧸ φ.ker) := by
  obtain ⟨φ, hinj⟩ := hGBS.exists_hom_affOneRat_injective_vertex T
  have hfree : IsFreeGroup φ.ker :=
    π₁Tree.isFreeGroup_ker_of_injective_of T 𝔸 φ hinj
  let emb : 𝔸.π₁Tree T.darts ⧸ φ.ker →* Group.AffOneRat :=
    φ.range.subtype.comp (QuotientGroup.quotientKerEquivRange φ).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    Subtype.coe_injective.comp (QuotientGroup.quotientKerEquivRange φ).injective
  have hder : Subgroup.derivedSeries (𝔸.π₁Tree T.darts ⧸ φ.ker) 2 = ⊥ :=
    isDerivedSeries_bot_of_injective emb hemb_inj Group.derivedSeries_two_affOneRat
  exact ⟨φ, hfree, hder, ⟨⟨2, hder⟩⟩⟩

end Kropholler

end IsGBS

end TauCeti.GraphOfGroups

/-! ### Part 3: GBS groups and Kropholler's theorem in `Group` -/

namespace Group

/-- A group `G` is a *generalized Baumslag–Solitar (GBS) group* if it is isomorphic to the
fundamental group `π₁(𝔸, T.darts)` of a connected finite GBS graph of groups `𝔸` over
`SerreGraph.{0, 0}` relative to a spanning tree `T`. -/
def IsGeneralizedBaumslagSolitar (G : Type u) [Group G] : Prop :=
  ∃ (Γ : TauCeti.SerreGraph.{0, 0}) (_ : Γ.Connected)
    (𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} Γ) (T : Γ.SpanningTree),
    𝔸.IsGBS ∧ Nonempty (G ≃* 𝔸.π₁Tree T.darts)

/-- Definitional unfolding of `Group.IsGeneralizedBaumslagSolitar`. -/
theorem isGeneralizedBaumslagSolitar_def (G : Type u) [Group G] :
    IsGeneralizedBaumslagSolitar G =
      (∃ (Γ : TauCeti.SerreGraph.{0, 0}) (_ : Γ.Connected)
        (𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} Γ) (T : Γ.SpanningTree),
        𝔸.IsGBS ∧ Nonempty (G ≃* 𝔸.π₁Tree T.darts)) :=
  (rfl)

/-- Characterization of `Group.IsGeneralizedBaumslagSolitar`. -/
@[simp, grind =] theorem isGeneralizedBaumslagSolitar_iff (G : Type u) [Group G] :
    IsGeneralizedBaumslagSolitar G ↔
      ∃ (Γ : TauCeti.SerreGraph.{0, 0}) (_ : Γ.Connected)
        (𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} Γ) (T : Γ.SpanningTree),
        𝔸.IsGBS ∧ Nonempty (G ≃* 𝔸.π₁Tree T.darts) :=
  Iff.rfl

/-- `Group.IsGeneralizedBaumslagSolitar` is preserved under group isomorphism. -/
theorem IsGeneralizedBaumslagSolitar.congr {G : Type u} {H : Type v} [Group G] [Group H]
    (hG : IsGeneralizedBaumslagSolitar G) (e : G ≃* H) :
    IsGeneralizedBaumslagSolitar H := by
  obtain ⟨Γ, hconn, 𝔸, T, hGBS, ⟨iso⟩⟩ := hG
  exact ⟨Γ, hconn, 𝔸, T, hGBS, ⟨e.symm.trans iso⟩⟩

/-- Two isomorphic groups are simultaneously GBS groups. -/
theorem isGeneralizedBaumslagSolitar_congr {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : IsGeneralizedBaumslagSolitar G ↔ IsGeneralizedBaumslagSolitar H :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

/-- Every generalized Baumslag–Solitar group is torsion-free. -/
theorem IsGeneralizedBaumslagSolitar.isMulTorsionFree {G : Type u} [Group G]
    (hG : IsGeneralizedBaumslagSolitar G) : IsMulTorsionFree G := by
  obtain ⟨_, _, _, T, hGBS, ⟨iso⟩⟩ := hG
  have : IsMulTorsionFree _ := hGBS.isMulTorsionFree_π₁Tree T
  exact IsMulTorsionFree.of_not_isOfFinOrder fun g hg hfin ↦
    hg (iso.injective ((iso.toMonoidHom.isOfFinOrder hfin).eq_one'.trans (map_one iso).symm))

/-- **Kropholler's Free-by-Metabelian Theorem (`[Kropholler_GBS, Thm C Cor 2]`)**: every
generalized Baumslag–Solitar group `G` admits a free normal subgroup `N` whose quotient `G ⧸ N` has
trivial second derived subgroup and is solvable. -/
theorem IsGeneralizedBaumslagSolitar.exists_free_normal_metabelian_quotient
    {G : Type u} [Group G] (hG : IsGeneralizedBaumslagSolitar G) :
    ∃ (N : Subgroup G) (_ : N.Normal),
      IsFreeGroup N ∧ Subgroup.derivedSeries (G ⧸ N) 2 = ⊥ ∧ IsSolvable (G ⧸ N) := by
  obtain ⟨Γ, _, 𝔸, T, hGBS, ⟨iso⟩⟩ := hG
  obtain ⟨φ, hfree, -, -⟩ := hGBS.exists_free_ker_metabelian_quotient T
  let ψ : G →* AffOneRat := φ.comp iso.toMonoidHom
  let N : Subgroup G := ψ.ker
  have hN : N.Normal := inferInstance
  have hker_iso : φ.ker ≃* N :=
    { toFun := fun x ↦ ⟨iso.symm x.val, by
        change φ (iso (iso.symm x.val)) = 1
        simpa only [MulEquiv.apply_symm_apply] using MonoidHom.mem_ker.mp x.property⟩
      invFun := fun y ↦ ⟨iso y.val, y.property⟩
      left_inv := fun x ↦ Subtype.ext (iso.apply_symm_apply x.val)
      right_inv := fun y ↦ Subtype.ext (iso.symm_apply_apply y.val)
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul iso.symm x₁.val x₂.val) }
  have hfreeN : IsFreeGroup N := IsFreeGroup.ofMulEquiv hker_iso
  let emb : G ⧸ N →* AffOneRat :=
    ψ.range.subtype.comp (QuotientGroup.quotientKerEquivRange ψ).toMonoidHom
  have hemb_inj : Function.Injective emb :=
    Subtype.coe_injective.comp (QuotientGroup.quotientKerEquivRange ψ).injective
  have hder : Subgroup.derivedSeries (G ⧸ N) 2 = ⊥ :=
    eq_bot_iff.mpr fun q hq ↦ Subgroup.mem_bot.mpr <| hemb_inj <| by
      have hmem : emb q ∈ Subgroup.derivedSeries AffOneRat 2 :=
        Subgroup.map_derivedSeries_le_derivedSeries emb 2 ⟨q, hq, rfl⟩
      rw [derivedSeries_two_affOneRat, Subgroup.mem_bot] at hmem
      simpa only [map_one] using hmem
  exact ⟨N, hN, hfreeN, hder, ⟨⟨2, hder⟩⟩⟩

end Group

/-! ### Part 4: Classical Baumslag–Solitar groups and concrete witnesses -/

namespace BaumslagSolitar

private def mulIntZPow (k : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := x ^ k
  map_one' := one_zpow k
  map_mul' x y := mul_zpow x y k

private theorem mulIntZPow_injective {k : ℤ} (hk : k ≠ 0) :
    Function.Injective (mulIntZPow k) := fun x y h ↦ by
  have hadd : k * Multiplicative.toAdd x = k * Multiplicative.toAdd y := by
    simpa only [mulIntZPow, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_zpow, smul_eq_mul] using
      congrArg Multiplicative.toAdd h
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ hk hadd)

/-- Every classical Baumslag–Solitar group `BaumslagSolitar m n` with nonzero parameters
`m ≠ 0` and `n ≠ 0` is a generalized Baumslag–Solitar group. -/
theorem isGeneralizedBaumslagSolitar {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Group.IsGeneralizedBaumslagSolitar (BaumslagSolitar m n) := by
  let 𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} (TauCeti.SerreGraph.rose Unit) :=
    TauCeti.GraphOfGroups.loop (mulIntZPow m) (mulIntZPow n)
      (mulIntZPow_injective hm) (mulIntZPow_injective hn)
  let T := TauCeti.SerreGraph.roseTree Unit
  have hfinE : Finite (TauCeti.SerreGraph.rose Unit).E :=
    inferInstanceAs (Finite (Unit × Bool))
  have hGBS : 𝔸.IsGBS := by
    refine ⟨inferInstance, hfinE, fun _ ↦ ⟨MulEquiv.refl _⟩, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  let v₀ : (TauCeti.SerreGraph.rose Unit).V := PUnit.unit
  let e₀ : (TauCeti.SerreGraph.rose Unit).E := (PUnit.unit, false)
  let e₁ : (TauCeti.SerreGraph.rose Unit).E := (PUnit.unit, true)
  let a₀ : 𝔸.π₁Tree T.darts :=
    TauCeti.GraphOfGroups.π₁Tree.of T.darts v₀ (Multiplicative.ofAdd (1 : ℤ))
  let t₀ : 𝔸.π₁Tree T.darts :=
    TauCeti.GraphOfGroups.π₁Tree.edge T.darts e₀
  have hrel₀ : t₀ * a₀ ^ m * t₀⁻¹ = a₀ ^ n := by
    have h := TauCeti.GraphOfGroups.π₁Tree.edge_mul_of_ω_mul_edge_inv
      (𝔸 := 𝔸) (T := T.darts) e₀ (Multiplicative.ofAdd (1 : ℤ))
    have h' : t₀ * TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀
          ((Multiplicative.ofAdd (1 : ℤ)) ^ m) * t₀⁻¹ =
        TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀
          (𝔸.α ((), false) (Multiplicative.ofAdd (1 : ℤ))) := h
    rw [TauCeti.GraphOfGroups.loop_α_false] at h'
    have hL : TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀
        ((Multiplicative.ofAdd (1 : ℤ)) ^ m) = a₀ ^ m :=
      map_zpow (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀)
        (Multiplicative.ofAdd (1 : ℤ)) m
    have hR : TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀
        (mulIntZPow n (Multiplicative.ofAdd (1 : ℤ))) = a₀ ^ n :=
      map_zpow (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀)
        (Multiplicative.ofAdd (1 : ℤ)) n
    exact (congrArg (fun x ↦ t₀ * x * t₀⁻¹) hL.symm).trans (h'.trans hR)
  let toTree : BaumslagSolitar m n →* 𝔸.π₁Tree T.darts := lift a₀ t₀ hrel₀
  let φv : ∀ v : (TauCeti.SerreGraph.rose Unit).V, 𝔸.vertexGroup v →* BaumslagSolitar m n :=
    fun _ ↦ zpowersHom (BaumslagSolitar m n) (a m n)
  let hDart : (TauCeti.SerreGraph.rose Unit).E → BaumslagSolitar m n :=
    fun e ↦ cond e.2 (t m n)⁻¹ (t m n)
  have hT : ∀ e ∈ T.darts, hDart e = 1 := fun _ he ↦ by simp [T] at he
  have hrev : ∀ e : (TauCeti.SerreGraph.rose Unit).E, hDart ((TauCeti.SerreGraph.rose Unit).rev e) =
      (hDart e)⁻¹ := by
    rintro ⟨⟨⟩, _ | _⟩ <;> simp [hDart]
  have hrel : ∀ (e : (TauCeti.SerreGraph.rose Unit).E)
      (c : 𝔸.edgeGroup ((TauCeti.SerreGraph.rose Unit).toGeomEdge e)),
      hDart e * φv ((TauCeti.SerreGraph.rose Unit).tgt e) (𝔸.ω e c) * (hDart e)⁻¹ =
        φv ((TauCeti.SerreGraph.rose Unit).src e) (𝔸.α e c) := by
    rintro ⟨⟨⟩, _ | _⟩ (c : Multiplicative ℤ)
    · have hα : 𝔸.α ((), false) c = mulIntZPow n c :=
        congrFun (congrArg DFunLike.coe (TauCeti.GraphOfGroups.loop_α_false _ _ _ _)) c
      change t m n * (a m n) ^ (m * Multiplicative.toAdd c) * (t m n)⁻¹ =
        φv v₀ (𝔸.α ((), false) c)
      rw [hα]
      change t m n * (a m n) ^ (m * Multiplicative.toAdd c) * (t m n)⁻¹ =
        (a m n) ^ (n * Multiplicative.toAdd c)
      rw [zpow_mul, zpow_mul, ← conj_zpow, conj_t_a_zpow m n]
    · have hα : 𝔸.α ((), true) c = mulIntZPow m c :=
        congrFun (congrArg DFunLike.coe (TauCeti.GraphOfGroups.loop_α_true _ _ _ _)) c
      change (t m n)⁻¹ * (a m n) ^ (n * Multiplicative.toAdd c) * ((t m n)⁻¹)⁻¹ =
        φv v₀ (𝔸.α ((), true) c)
      rw [hα]
      change (t m n)⁻¹ * (a m n) ^ (n * Multiplicative.toAdd c) * ((t m n)⁻¹)⁻¹ =
        (a m n) ^ (m * Multiplicative.toAdd c)
      rw [zpow_mul, zpow_mul, ← conj_zpow, inv_inv, conj_t_inv_a_zpow m n]
  let fromTree : 𝔸.π₁Tree T.darts →* BaumslagSolitar m n :=
    TauCeti.GraphOfGroups.π₁Tree.lift φv hDart hT hrev hrel
  have hfrom_a₀ : fromTree a₀ = a m n :=
    (TauCeti.GraphOfGroups.π₁Tree.lift_of φv hDart hT hrev hrel v₀
      (Multiplicative.ofAdd (1 : ℤ))).trans (by
      change (zpowersHom (BaumslagSolitar m n) (a m n)) (Multiplicative.ofAdd (1 : ℤ)) = a m n
      rw [zpowersHom_apply, toAdd_ofAdd, zpow_one])
  have hfrom_t₀ : fromTree t₀ = t m n :=
    TauCeti.GraphOfGroups.π₁Tree.lift_edge φv hDart hT hrev hrel e₀
  have hleft : fromTree.comp toTree = MonoidHom.id (BaumslagSolitar m n) := by
    ext
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]; dsimp only [toTree]; rw [lift_a, hfrom_a₀]
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]; dsimp only [toTree]; rw [lift_t, hfrom_t₀]
  have hright : toTree.comp fromTree = MonoidHom.id (𝔸.π₁Tree T.darts) := by
    refine TauCeti.GraphOfGroups.π₁Tree.hom_ext (fun v ↦ ?_) (fun e ↦ ?_)
    · obtain rfl : v = v₀ := Subsingleton.elim _ _
      refine MonoidHom.ext fun c ↦ ?_
      let c' : Multiplicative ℤ := c
      have hc : c' = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd c' := by
        apply Multiplicative.toAdd.injective; simp
      have hof : TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀ c =
          a₀ ^ Multiplicative.toAdd c' :=
        (congrArg (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀) hc).trans
          (map_zpow (TauCeti.GraphOfGroups.π₁Tree.of (𝔸 := 𝔸) T.darts v₀)
            (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.toAdd c'))
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [hof, map_zpow, map_zpow, hfrom_a₀]
      dsimp only [toTree]; rw [lift_a]
    · obtain ⟨⟨⟩, _ | _⟩ := e
      · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
        change toTree (fromTree t₀) = t₀
        rw [hfrom_t₀]; dsimp only [toTree]; rw [lift_t]
      · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
        have he₁ : TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts e₁ = t₀⁻¹ :=
          TauCeti.GraphOfGroups.π₁Tree.edge_rev (𝔸 := 𝔸) (T := T.darts) e₀
        change toTree (fromTree (TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts e₁)) =
          TauCeti.GraphOfGroups.π₁Tree.edge (𝔸 := 𝔸) T.darts e₁
        rw [he₁, map_inv, map_inv, hfrom_t₀]; dsimp only [toTree]; rw [lift_t]
  exact ⟨TauCeti.SerreGraph.rose Unit, TauCeti.SerreGraph.rose_connected Unit, 𝔸, T, hGBS,
    ⟨MonoidHom.toMulEquiv toTree fromTree hleft hright⟩⟩

end BaumslagSolitar

namespace Group

/-- Positive witness: `Multiplicative ℤ` is a generalized Baumslag–Solitar group. -/
theorem isGeneralizedBaumslagSolitar_multiplicative_int :
    IsGeneralizedBaumslagSolitar (Multiplicative ℤ) := by
  let Γ := TauCeti.SerreGraph.noEdge.{0, 0} PUnit
  have hconn : Γ.Connected :=
    TauCeti.SerreGraph.noEdge_connected_iff.mpr ⟨⟨PUnit.unit⟩, inferInstance⟩
  let 𝔸 : TauCeti.GraphOfGroups.{0, 0, 0, 0} Γ :=
    { vertexGroup := fun _ ↦ Multiplicative ℤ
      edgeGroup := fun _ ↦ Multiplicative ℤ
      ω := fun e ↦ PEmpty.elim e
      ω_injective := fun e ↦ PEmpty.elim e }
  let T : Γ.SpanningTree :=
    { darts := ∅
      rev_mem := fun _ h ↦ h.elim
      isTree := (TauCeti.SerreGraph.isTree_iff _).mpr
        ⟨(TauCeti.SerreGraph.connected_iff _).mpr ⟨⟨PUnit.unit⟩,
          (TauCeti.SerreGraph.preconnected_iff _).mpr fun u v ↦ by
            cases u; cases v
            exact ⟨(@Quiver.Path.nil (Γ.restrict ∅ _).V (Γ.restrict ∅ _).toQuiver PUnit.unit)⟩⟩,
          Γ.isAcyclic_restrict_empty⟩ }
  have hGBS : 𝔸.IsGBS :=
    ⟨inferInstance, inferInstance, fun _ ↦ ⟨MulEquiv.refl _⟩, fun _ ↦ ⟨MulEquiv.refl _⟩⟩
  exact ⟨Γ, hconn, 𝔸, T, hGBS,
    ⟨TauCeti.GraphOfGroups.π₁Tree.vertexEquivOfIsEmpty 𝔸 T.darts⟩⟩

/-- Positive witness: the non-Hopfian, non-residually-finite group `BaumslagSolitar 2 3` is a
generalized Baumslag–Solitar group. -/
theorem isGeneralizedBaumslagSolitar_baumslagSolitar_two_three :
    IsGeneralizedBaumslagSolitar (BaumslagSolitar 2 3) :=
  BaumslagSolitar.isGeneralizedBaumslagSolitar (by decide) (by decide)

/-- Negative witness: `Multiplicative (ZMod 2)` is not a generalized Baumslag–Solitar group
because it contains a nontrivial torsion element. -/
theorem not_isGeneralizedBaumslagSolitar_multiplicative_zmod_two :
    ¬ IsGeneralizedBaumslagSolitar (Multiplicative (ZMod 2)) := by
  intro hGBS
  have htf : IsMulTorsionFree (Multiplicative (ZMod 2)) := hGBS.isMulTorsionFree
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hx_ne : x ≠ 1 := fun h ↦ by
    have h1 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hx_fin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • (1 : ZMod 2) = 0
    decide⟩
  exact hx_ne hx_fin.eq_one'

end Group
