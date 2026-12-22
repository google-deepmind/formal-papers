/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Finite.CommutingGraph.Basic

/-!
# Noncommuting Graphs of Groups: Functoriality, Connectedness, and Diameter Two

This module develops the foundational theory of the noncommuting graph
`PaperLib.Group.noncommutingGraph G` of a group `G` on its type of noncentral elements
`PaperLib.Group.Noncentral G`, all proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Noncentral vertex carrier and functoriality**: defines `PaperLib.Group.Noncentral G` as the
   subtype `{x : G // x ∉ Subgroup.center G}`, characterizes emptiness
   (`PaperLib.Group.isEmpty_noncentral_iff`) and nonemptiness
   (`PaperLib.Group.nonempty_noncentral_iff`) via `IsMulCommutative G`, provides computable
   finiteness and decidability instances, and lifts group isomorphisms `e : G ≃* H` functorially to
   bijections `PaperLib.MulEquiv.noncentralEquiv`.
2. **Noncommuting graph, complement duality, and isomorphism invariance**: defines
   `PaperLib.Group.noncommutingGraph G` with adjacency `¬ Commute x.1 y.1`, identifies it as the
   graph complement `(PaperLib.Group.commutingGraph G)ᶜ`
   (`PaperLib.Group.noncommutingGraph_eq_compl_commutingGraph`), proves absence of isolated
   vertices, and lifts group isomorphisms `e : G ≃* H` functorially to graph isomorphisms
   `PaperLib.MulEquiv.noncommutingGraphIso`.
3. **Abdollahi–Akbari–Maimani connectivity and diameter theorem**: for arbitrary (not necessarily
   finite) groups `G`, proves the universal common-neighbor theorem
   (`PaperLib.Group.exists_adj_both_noncommutingGraph`), deduces the geodesic distance bound
   `edist x y ≤ 2` and connectedness when `¬ IsMulCommutative G`, proves the existence of distinct
   commuting noncentral elements (`PaperLib.Group.exists_ne_and_commute_noncentral`) and
   non-completeness (`PaperLib.Group.noncommutingGraph_ne_top`), and establishes the exact diameter
   formulas `ediam = 2` and `diam = 2` (`PaperLib.Group.ediam_noncommutingGraph`,
   `PaperLib.Group.diam_noncommutingGraph`).

## Main definitions

- `PaperLib.Group.Noncentral`, `PaperLib.Group.Noncentral.mk`: noncentral vertex subtype
  `{x : G // x ∉ Subgroup.center G}` and constructor.
- `PaperLib.MulEquiv.noncentralEquiv`: functorial bijection on noncentral elements induced by
  `e : G ≃* H`.
- `PaperLib.Group.noncommutingGraph`: the noncommuting simple graph on
  `PaperLib.Group.Noncentral G`.
- `PaperLib.MulEquiv.noncommutingGraphIso`: functorial graph isomorphism between noncommuting
  graphs induced by `e : G ≃* H`.

## Main results

- `PaperLib.Group.Noncentral.ext`, `PaperLib.Group.isEmpty_noncentral_iff`,
  `PaperLib.Group.nonempty_noncentral_iff`,
  `PaperLib.Group.Noncentral.subsingleton_of_isMulCommutative`.
- `PaperLib.Group.noncommutingGraph_adj`, `PaperLib.Group.not_noncommutingGraph_adj`,
  `PaperLib.Group.noncommutingGraph_eq_compl_commutingGraph`,
  `PaperLib.Group.exists_adj_noncommutingGraph`.
- `PaperLib.Group.exists_adj_both_noncommutingGraph`,
  `PaperLib.Group.commonNeighbors_noncommutingGraph_nonempty`,
  `PaperLib.Group.edist_noncommutingGraph_le_two`,
  `PaperLib.Group.dist_noncommutingGraph_le_two`,
  `PaperLib.Group.edist_noncommutingGraph_eq_two_of_commute`,
  `PaperLib.Group.dist_noncommutingGraph_eq_two_of_commute`,
  `PaperLib.Group.connected_noncommutingGraph`,
  `PaperLib.Group.exists_ne_and_commute_noncentral`,
  `PaperLib.Group.nontrivial_noncentral_of_not_isMulCommutative`,
  `PaperLib.Group.noncommutingGraph_ne_top`, `PaperLib.Group.ediam_noncommutingGraph`,
  `PaperLib.Group.diam_noncommutingGraph`.

## References

* A. Abdollahi, S. Akbari, and H. R. Maimani, *Non-commuting graph of a group*, J. Algebra
  (2006), `doi:10.1016/j.jalgebra.2006.02.015`.
* B. H. Neumann, *A problem of Paul Erdős on groups*, J. Austral. Math. Soc. Ser. A **21**
  (1976), 467–472, `doi:10.1017/s1446788700019303`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, 2008, `doi:10.1090/gsm/092`.
* Stefano Nardulli, Francesco G. Russo, *Two bounds on the noncommuting graph*, arXiv:1502.01287
  (2015) (source licensed under CC BY 3.0).

## Tags

noncommuting graph, noncentral elements, commuting graph, group theory, diameter, connectedness
-/

public section

namespace PaperLib

namespace Group

/-! ### Noncentral Elements of a Group -/

section Noncentral

variable {G : Type*} [Group G]

variable (G) in
/-- The type of noncentral elements $G \setminus Z(G)$ of a group `G`, consisting of elements
`x : G` not belonging to `Subgroup.center G`. -/
@[expose] def Noncentral : Type _ :=
  {x : G // x ∉ Subgroup.center G}

variable (G) in
/-- Definitional expansion of `PaperLib.Group.Noncentral`. -/
lemma noncentral_def : Noncentral G = {x : G // x ∉ Subgroup.center G} := rfl

/-- Constructs a noncentral element of `G` from `x : G` and a proof `hx : x ∉ Subgroup.center G`.
-/
@[expose] def Noncentral.mk (x : G) (hx : x ∉ Subgroup.center G) : Noncentral G :=
  ⟨x, hx⟩

@[simp, grind =]
theorem Noncentral.val_mk (x : G) (hx : x ∉ Subgroup.center G) :
    (Noncentral.mk x hx).val = x :=
  rfl

/-- Two noncentral elements are equal if and only if their underlying elements in `G` coincide. -/
@[ext]
theorem Noncentral.ext {x y : Noncentral G} (h : x.val = y.val) : x = y :=
  Subtype.ext h

/-- Every `x : PaperLib.Group.Noncentral G` lies outside `Subgroup.center G`. -/
theorem Noncentral.notMem_center (x : Noncentral G) : x.val ∉ Subgroup.center G :=
  x.property

/-- Every noncentral element of a group `G` is distinct from the identity `1`. -/
theorem Noncentral.ne_one (x : Noncentral G) : x.val ≠ 1 :=
  fun h ↦ x.property (h ▸ one_mem (Subgroup.center G))

/-- When `G` is finite, `PaperLib.Group.Noncentral G` is finite. -/
@[expose] instance instFiniteNoncentral [Finite G] : Finite (Noncentral G) :=
  Subtype.finite

/-- Decidable equality on `G` induces decidable equality on `PaperLib.Group.Noncentral G`. -/
instance instDecidableEqNoncentral [DecidableEq G] : DecidableEq (Noncentral G) :=
  inferInstanceAs (DecidableEq {x : G // x ∉ Subgroup.center G})

/-- Computable `Fintype` structure on `PaperLib.Group.Noncentral G` from `Fintype G` and decidable
membership in `Subgroup.center G`. -/
instance instFintypeNoncentral [Fintype G] [DecidablePred (· ∈ Subgroup.center G)] :
    Fintype (Noncentral G) :=
  Subtype.fintype fun x : G ↦ x ∉ Subgroup.center G

/-- `PaperLib.Group.Noncentral G` is empty if and only if `G` is multiplicatively commutative. -/
theorem isEmpty_noncentral_iff : IsEmpty (Noncentral G) ↔ IsMulCommutative G := by
  rw [← Subgroup.center_eq_top_iff, Subgroup.eq_top_iff']
  exact ⟨fun h x ↦ Classical.byContradiction fun hx ↦ h.false ⟨x, hx⟩,
    fun h ↦ ⟨fun x ↦ x.property (h x.val)⟩⟩

/-- `PaperLib.Group.Noncentral G` is nonempty if and only if `G` is not multiplicatively
commutative. -/
theorem nonempty_noncentral_iff : Nonempty (Noncentral G) ↔ ¬ IsMulCommutative G := by
  rw [← not_isEmpty_iff, isEmpty_noncentral_iff]

/-- Every commutative group has an empty type of noncentral elements. -/
@[expose] instance instIsEmptyNoncentral [IsMulCommutative G] : IsEmpty (Noncentral G) :=
  isEmpty_noncentral_iff.mpr ‹_›

/-- When `G` is multiplicatively commutative, `PaperLib.Group.Noncentral G` is a subsingleton. -/
theorem Noncentral.subsingleton_of_isMulCommutative [IsMulCommutative G] :
    Subsingleton (Noncentral G) :=
  inferInstance

end Noncentral

end Group

/-! ### Functorial Bijection on Noncentral Elements -/

namespace MulEquiv

section NoncentralEquiv

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` restricts to a bijection between `PaperLib.Group.Noncentral G`
and `PaperLib.Group.Noncentral H`. -/
@[expose] def noncentralEquiv (e : G ≃* H) : Group.Noncentral G ≃ Group.Noncentral H where
  toFun x := ⟨e x.val, fun h ↦ x.property ((MulEquivClass.apply_mem_center_iff e).mp h)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property ((MulEquivClass.apply_mem_center_iff e.symm).mp h)⟩
  left_inv x := Group.Noncentral.ext (e.symm_apply_apply x.val)
  right_inv y := Group.Noncentral.ext (e.apply_symm_apply y.val)

/-- Definitional expansion of `PaperLib.MulEquiv.noncentralEquiv` on underlying group elements. -/
lemma noncentralEquiv_def (e : G ≃* H) (x : Group.Noncentral G) :
    (noncentralEquiv e x).val = e x.val :=
  rfl

@[simp, grind =]
theorem noncentralEquiv_apply (e : G ≃* H) (x : Group.Noncentral G) :
    (noncentralEquiv e x).val = e x.val :=
  rfl

@[simp, grind =]
theorem noncentralEquiv_symm_apply (e : G ≃* H) (y : Group.Noncentral H) :
    ((noncentralEquiv e).symm y).val = e.symm y.val :=
  rfl

@[simp]
theorem noncentralEquiv_refl :
    noncentralEquiv (_root_.MulEquiv.refl G) = Equiv.refl (Group.Noncentral G) :=
  rfl

@[simp]
theorem noncentralEquiv_symm (e : G ≃* H) :
    noncentralEquiv e.symm = (noncentralEquiv e).symm :=
  rfl

@[simp]
theorem noncentralEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    noncentralEquiv (e₁.trans e₂) = (noncentralEquiv e₁).trans (noncentralEquiv e₂) :=
  rfl

end NoncentralEquiv

end MulEquiv

namespace Group

/-! ### The Noncommuting Graph -/

section NoncommutingGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The noncommuting graph $\Gamma_G$ of a group `G`: vertices are the noncentral elements
`PaperLib.Group.Noncentral G`, and two vertices `x` and `y` are adjacent if and only if
`¬ Commute x.1 y.1` (i.e. `x.1 * y.1 ≠ y.1 * x.1`). -/
@[expose] def noncommutingGraph : SimpleGraph (Noncentral G) where
  Adj x y := ¬ Commute x.val y.val
  symm := ⟨fun _ _ h hc ↦ h hc.symm⟩
  loopless := ⟨fun x h ↦ h (Commute.refl x.val)⟩

variable (G) in
/-- Definitional expansion of `PaperLib.Group.noncommutingGraph`. -/
lemma noncommutingGraph_def :
    noncommutingGraph G =
      { Adj := fun x y ↦ ¬ Commute x.val y.val
        symm := ⟨fun _ _ h hc ↦ h hc.symm⟩
        loopless := ⟨fun x h ↦ h (Commute.refl x.val)⟩ } :=
  rfl

@[simp, grind =]
theorem noncommutingGraph_adj {x y : Noncentral G} :
    (noncommutingGraph G).Adj x y ↔ ¬ Commute x.val y.val :=
  Iff.rfl

/-- Two vertices `x, y : PaperLib.Group.Noncentral G` fail to be adjacent in
`PaperLib.Group.noncommutingGraph G` if and only if `x.1` and `y.1` commute in `G`. -/
theorem not_noncommutingGraph_adj {x y : Noncentral G} :
    ¬ (noncommutingGraph G).Adj x y ↔ Commute x.val y.val :=
  Classical.not_not

/-- The noncommuting graph `PaperLib.Group.noncommutingGraph G` is the simple-graph complement of
the commuting graph `PaperLib.Group.commutingGraph G` on `PaperLib.Group.Noncentral G`. -/
theorem noncommutingGraph_eq_compl_commutingGraph :
    noncommutingGraph G = (commutingGraph G)ᶜ :=
  SimpleGraph.ext <| funext₂ fun (u v : {x : G // x ∉ Subgroup.center G}) ↦ propext <| by
    change ¬ Commute u.val v.val ↔ ((commutingGraph G)ᶜ).Adj u v
    rw [SimpleGraph.compl_adj, commutingGraph_adj]
    exact ⟨fun h ↦ ⟨fun heq ↦ h (heq ▸ Commute.refl u.val), fun hc ↦ h hc.1⟩,
      fun ⟨hne, hnc⟩ hc ↦ hnc ⟨hc, hne⟩⟩

/-- Computable decidability of adjacency in `PaperLib.Group.noncommutingGraph G` from
`DecidableEq G`. -/
instance instDecidableRelNoncommutingGraphAdj [DecidableEq G] :
    DecidableRel (noncommutingGraph G).Adj :=
  fun x y ↦ decidable_of_iff (x.val * y.val ≠ y.val * x.val) (by simp [commute_iff_eq])

/-- No vertex of `PaperLib.Group.noncommutingGraph G` is isolated: every noncentral element `x`
fails to commute with at least one other noncentral element `y`. -/
theorem exists_adj_noncommutingGraph (x : Noncentral G) :
    ∃ y : Noncentral G, (noncommutingGraph G).Adj x y := by
  have hx : ¬ ∀ g : G, g * x.val = x.val * g := Subgroup.mem_center_iff.not.mp x.property
  push Not at hx
  obtain ⟨y, hy⟩ := hx
  have hyc : y ∉ Subgroup.center G := fun hz ↦ hy ((Subgroup.mem_center_iff.mp hz x.val).symm)
  exact ⟨⟨y, hyc⟩, fun hc ↦ hy hc.symm.eq⟩

end NoncommutingGraph

end Group

/-! ### Functorial Graph Isomorphism on Noncommuting Graphs -/

namespace MulEquiv

section NoncommutingGraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`PaperLib.Group.noncommutingGraph G` and `PaperLib.Group.noncommutingGraph H`. -/
@[expose] def noncommutingGraphIso (e : G ≃* H) :
    Group.noncommutingGraph G ≃g Group.noncommutingGraph H where
  toEquiv := noncentralEquiv e
  map_rel_iff' := by
    intro x y
    simp [Group.noncommutingGraph_adj, commute_iff_eq, ← map_mul, e.injective.eq_iff]

/-- Definitional expansion of `PaperLib.MulEquiv.noncommutingGraphIso` on vertices. -/
lemma noncommutingGraphIso_def (e : G ≃* H) :
    (noncommutingGraphIso e : Group.Noncentral G → Group.Noncentral H) = noncentralEquiv e :=
  rfl

@[simp, grind =]
theorem noncommutingGraphIso_apply (e : G ≃* H) (x : Group.Noncentral G) :
    noncommutingGraphIso e x = noncentralEquiv e x :=
  rfl

@[simp, grind =]
theorem noncommutingGraphIso_symm_apply (e : G ≃* H) (y : Group.Noncentral H) :
    (noncommutingGraphIso e).symm y = (noncentralEquiv e).symm y :=
  rfl

@[simp]
theorem noncommutingGraphIso_refl :
    noncommutingGraphIso (_root_.MulEquiv.refl G) = SimpleGraph.Iso.refl :=
  rfl

@[simp]
theorem noncommutingGraphIso_symm (e : G ≃* H) :
    noncommutingGraphIso e.symm = (noncommutingGraphIso e).symm :=
  rfl

@[simp]
theorem noncommutingGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    noncommutingGraphIso (e₁.trans e₂) =
      (noncommutingGraphIso e₁).trans (noncommutingGraphIso e₂) :=
  rfl

end NoncommutingGraphIso

end MulEquiv

namespace Group

/-! ### Abdollahi–Akbari–Maimani Connectivity and Exact Diameter Theorems -/

section Diameter

variable {G : Type*} [Group G]

/-- Every pair of noncentral elements `x, y : PaperLib.Group.Noncentral G` (not necessarily
distinct and whether or not they commute) admits a common neighbor `z` in
`PaperLib.Group.noncommutingGraph G`. -/
theorem exists_adj_both_noncommutingGraph (x y : Noncentral G) :
    ∃ z : Noncentral G, (noncommutingGraph G).Adj x z ∧ (noncommutingGraph G).Adj z y := by
  obtain ⟨a, hxa⟩ := exists_adj_noncommutingGraph x
  obtain ⟨b, hyb⟩ := exists_adj_noncommutingGraph y
  by_cases hay : ¬ Commute a.val y.val
  · exact ⟨a, hxa, hay⟩
  · push Not at hay
    by_cases hxb : ¬ Commute x.val b.val
    · exact ⟨b, hxb, hyb.symm⟩
    · push Not at hxb
      have hxab : ¬ Commute x.val (a.val * b.val) := by
        intro hc
        apply hxa
        rw [commute_iff_eq] at hc hxb ⊢
        have hcalc : x.val * a.val * b.val = a.val * x.val * b.val := by
          calc
            x.val * a.val * b.val = x.val * (a.val * b.val) := mul_assoc _ _ _
            _ = a.val * b.val * x.val := hc
            _ = a.val * (b.val * x.val) := mul_assoc _ _ _
            _ = a.val * (x.val * b.val) := by rw [hxb.symm]
            _ = a.val * x.val * b.val := (mul_assoc _ _ _).symm
        exact mul_right_cancel hcalc
      have haby : ¬ Commute (a.val * b.val) y.val := by
        intro hc
        apply hyb.symm
        rw [commute_iff_eq] at hc hay ⊢
        have hcalc : a.val * (b.val * y.val) = a.val * (y.val * b.val) := by
          calc
            a.val * (b.val * y.val) = a.val * b.val * y.val := (mul_assoc _ _ _).symm
            _ = y.val * (a.val * b.val) := hc
            _ = y.val * a.val * b.val := (mul_assoc _ _ _).symm
            _ = a.val * y.val * b.val := by rw [hay.symm]
            _ = a.val * (y.val * b.val) := mul_assoc _ _ _
        exact mul_left_cancel hcalc
      have hab_nc : a.val * b.val ∉ Subgroup.center G :=
        fun hz ↦ hxab ((Subgroup.mem_center_iff.mp hz x.val))
      exact ⟨⟨a.val * b.val, hab_nc⟩, hxab, haby⟩

/-- For any two vertices `x, y : PaperLib.Group.Noncentral G`, their common neighborhood in
`PaperLib.Group.noncommutingGraph G` is nonempty. -/
theorem commonNeighbors_noncommutingGraph_nonempty (x y : Noncentral G) :
    ((noncommutingGraph G).commonNeighbors x y).Nonempty := by
  obtain ⟨z, hxz, hzy⟩ := exists_adj_both_noncommutingGraph x y
  exact ⟨z, hxz, hzy.symm⟩

/-- In `PaperLib.Group.noncommutingGraph G`, the extended geodesic distance between any two
vertices is at most `2`. -/
theorem edist_noncommutingGraph_le_two (x y : Noncentral G) :
    (noncommutingGraph G).edist x y ≤ 2 := by
  obtain ⟨z, hxz, hzy⟩ := exists_adj_both_noncommutingGraph x y
  exact SimpleGraph.edist_le (.cons hxz (.cons hzy .nil))

/-- In `PaperLib.Group.noncommutingGraph G`, the natural-number geodesic distance between any two
vertices is at most `2`. -/
theorem dist_noncommutingGraph_le_two (x y : Noncentral G) :
    (noncommutingGraph G).dist x y ≤ 2 :=
  ENat.toNat_le_toNat (edist_noncommutingGraph_le_two x y) (by decide)

/-- Distinct commuting noncentral elements lie at extended geodesic distance `2` in
`PaperLib.Group.noncommutingGraph G`. -/
theorem edist_noncommutingGraph_eq_two_of_commute {x y : Noncentral G} (hne : x ≠ y)
    (hxy : Commute x.val y.val) :
    (noncommutingGraph G).edist x y = 2 :=
  SimpleGraph.edist_eq_two_iff.mpr
    ⟨hne, not_noncommutingGraph_adj.mpr hxy, commonNeighbors_noncommutingGraph_nonempty x y⟩

/-- Distinct commuting noncentral elements lie at geodesic distance `2` in
`PaperLib.Group.noncommutingGraph G`. -/
theorem dist_noncommutingGraph_eq_two_of_commute {x y : Noncentral G} (hne : x ≠ y)
    (hxy : Commute x.val y.val) :
    (noncommutingGraph G).dist x y = 2 := by
  rw [SimpleGraph.dist, edist_noncommutingGraph_eq_two_of_commute hne hxy]
  rfl

/-- For every non-commutative group `G`, `PaperLib.Group.noncommutingGraph G` is connected. -/
theorem connected_noncommutingGraph (hG : ¬ IsMulCommutative G) :
    (noncommutingGraph G).Connected := by
  have : Nonempty (Noncentral G) := nonempty_noncentral_iff.mpr hG
  refine ⟨fun x y ↦ SimpleGraph.reachable_of_edist_ne_top ?_⟩
  exact ne_top_of_le_ne_top (by decide) (edist_noncommutingGraph_le_two x y)

private lemma isMulCommutative_of_forall_sq_eq_one (hsq : ∀ g : G, g ^ 2 = 1) :
    IsMulCommutative G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq g)
  refine ⟨⟨fun a b ↦ ?_⟩⟩
  calc
    a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv b, hinv a]

/-- Every non-commutative group `G` contains a pair of distinct commuting noncentral elements. -/
theorem exists_ne_and_commute_noncentral (hG : ¬ IsMulCommutative G) :
    ∃ x y : Noncentral G, x ≠ y ∧ Commute x.val y.val := by
  by_contra hno
  push Not at hno
  obtain ⟨x₀⟩ := nonempty_noncentral_iff.mpr hG
  have hcenter : ∀ z ∈ Subgroup.center G, z = 1 := by
    intro z hz
    have hzx_nc : z * x₀.val ∉ Subgroup.center G := by
      intro hmem
      have hx₀ : x₀.val ∈ Subgroup.center G := by
        have hprod := (Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem hz) hmem
        simpa using hprod
      exact x₀.property hx₀
    have hcomm : Commute x₀.val (z * x₀.val) := by
      rw [commute_iff_eq, ← mul_assoc, Subgroup.mem_center_iff.mp hz x₀.val, mul_assoc]
    have heq : x₀ = ⟨z * x₀.val, hzx_nc⟩ := by
      by_contra hne
      exact hno x₀ _ hne hcomm
    have hval : x₀.val = z * x₀.val := congrArg Subtype.val heq
    simpa using hval.symm
  have hsq : ∀ g : G, g ^ 2 = 1 := by
    intro g
    by_cases hg : g ∈ Subgroup.center G
    · rw [hcenter g hg, one_pow]
    · by_cases hg2 : g ^ 2 ∈ Subgroup.center G
      · exact hcenter (g ^ 2) hg2
      · have hcomm : Commute g (g ^ 2) := Commute.pow_right (Commute.refl g) 2
        have heq : (⟨g, hg⟩ : Noncentral G) = ⟨g ^ 2, hg2⟩ := by
          by_contra hne
          exact hno ⟨g, hg⟩ ⟨g ^ 2, hg2⟩ hne hcomm
        have hval : g = g * g := by simpa [sq] using congrArg Subtype.val heq
        have hg1 : g = 1 := by simpa using hval.symm
        exact (hg (hg1 ▸ one_mem _)).elim
  exact hG (isMulCommutative_of_forall_sq_eq_one hsq)

/-- For every non-commutative group `G`, `PaperLib.Group.Noncentral G` has at least two distinct
elements. -/
theorem nontrivial_noncentral_of_not_isMulCommutative (hG : ¬ IsMulCommutative G) :
    Nontrivial (Noncentral G) := by
  obtain ⟨x, y, hne, -⟩ := exists_ne_and_commute_noncentral hG
  exact ⟨⟨x, y, hne⟩⟩

/-- For every non-commutative group `G`, `PaperLib.Group.noncommutingGraph G` is not complete. -/
theorem noncommutingGraph_ne_top (hG : ¬ IsMulCommutative G) :
    noncommutingGraph G ≠ ⊤ := by
  obtain ⟨x, y, hne, hcomm⟩ := exists_ne_and_commute_noncentral hG
  intro htop
  have hadj : (noncommutingGraph G).Adj x y := by
    rw [htop]
    exact hne
  exact not_noncommutingGraph_adj.mpr hcomm hadj

/-- **Abdollahi–Akbari–Maimani Diameter Theorem** (extended metric form): for every
non-commutative group `G`, the extended diameter of `PaperLib.Group.noncommutingGraph G` is `2`. -/
theorem ediam_noncommutingGraph (hG : ¬ IsMulCommutative G) :
    (noncommutingGraph G).ediam = 2 := by
  apply le_antisymm
  · exact SimpleGraph.ediam_le_of_edist_le edist_noncommutingGraph_le_two
  · obtain ⟨x, y, hne, hcomm⟩ := exists_ne_and_commute_noncentral hG
    rw [← edist_noncommutingGraph_eq_two_of_commute hne hcomm]
    exact SimpleGraph.edist_le_ediam

/-- **Abdollahi–Akbari–Maimani Diameter Theorem**: for every non-commutative group `G`, the
diameter of `PaperLib.Group.noncommutingGraph G` is `2`. -/
theorem diam_noncommutingGraph (hG : ¬ IsMulCommutative G) :
    (noncommutingGraph G).diam = 2 := by
  rw [SimpleGraph.diam, ediam_noncommutingGraph hG]
  rfl

end Diameter

end Group

end PaperLib
