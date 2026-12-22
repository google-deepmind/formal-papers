module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.GenericRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity

import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Whiteley's 3D Vertex-Splitting Theorem and Gluck's Generic 3-Rigidity Induction

This module proves Whiteley's three-dimensional vertex-splitting theorem and deduces full generic
$3$-rigidity for every maximal Wagner-planar graph on $|V| \ge 4$ vertices:

1. **Whiteley's 3D vertex-splitting theorem (`SimpleGraph.isRigidityIndep_three_of_contractEdge`)**:
   If contracting an edge $uv$ with $N_G(u) \cap N_G(v) = \{x, y\}$ produces an
   $\mathcal{R}_3$-independent graph $G / uv$, then $G$ itself is $\mathcal{R}_3$-independent.
   The proof establishes linear independence of the degenerate $t = 0$ rigidity rows obtained by
   placing $u$ and $v$ at the contracted vertex and replacing the $uv$-row by an off-plane normal
   direction $z$, then specializes a nonvanishing polynomial minor over `Polynomial ℝ` to some
   $t \ne 0$.
2. **Maximal Wagner-planar generic $3$-rigidity
   (`SimpleGraph.IsWagnerPlanar.rigidityRank_three_add_six`)**:
   Strong induction on $|V| \ge 4$ combining the $|V| = 4$ base case, the contractible-edge lemma
   from `PlanarSparsity`, and Whiteley's 3D vertex-splitting theorem.

## Main declarations

* `SimpleGraph.isRigidityIndep_three_of_contractEdge`
* `SimpleGraph.IsWagnerPlanar.rigidityRank_three_add_six`
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace SimpleGraph

/-! ### 1. Whiteley's 3D vertex-splitting theorem -/

section VertexSplitting

private lemma fiber_map_contractProj_eq {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (hcommon : G.neighborSet u ∩ G.neighborSet v = {x, y})
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet)
    (hne₁ : e₁ ≠ s(u, v)) (hne₂ : e₂ ≠ s(u, v))
    (hmap : Sym2.map (contractProj s(u, v)) e₁ = Sym2.map (contractProj s(u, v)) e₂) :
    e₁ = e₂ ∨ (e₁ = s(u, x) ∧ e₂ = s(v, x)) ∨ (e₁ = s(v, x) ∧ e₂ = s(u, x)) ∨
      (e₁ = s(u, y) ∧ e₂ = s(v, y)) ∨ (e₁ = s(v, y) ∧ e₂ = s(u, y)) := by
  have hpair : ∀ {a b c d : V}, G.Adj a b → s(a, b) ≠ s(u, v) → G.Adj c d → s(c, d) ≠ s(u, v) →
      contractProj s(u, v) a = contractProj s(u, v) c →
      contractProj s(u, v) b = contractProj s(u, v) d →
      s(a, b) = s(c, d) ∨ (s(a, b) = s(u, x) ∧ s(c, d) = s(v, x)) ∨
        (s(a, b) = s(v, x) ∧ s(c, d) = s(u, x)) ∨
        (s(a, b) = s(u, y) ∧ s(c, d) = s(v, y)) ∨
        (s(a, b) = s(v, y) ∧ s(c, d) = s(u, y)) := by
    intro a b c d hab hne_ab hcd _ hac hbd
    rcases contractProj_eq_iff.mp hac with rfl | hac_e
    · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hbd_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha_mem : a ∈ ({x, y} : Set V) := hcommon ▸ ⟨hab.symm, hcd.symm⟩
          rcases ha_mem with rfl | rfl
          · exact Or.inr (Or.inl ⟨Sym2.eq_swap, Sym2.eq_swap⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, Sym2.eq_swap⟩)))
        · have ha_mem : a ∈ ({x, y} : Set V) := hcommon ▸ ⟨hcd.symm, hab.symm⟩
          rcases ha_mem with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, Sym2.eq_swap⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, Sym2.eq_swap⟩)))
    · rcases contractProj_eq_iff.mp hbd with rfl | hbd_e
      · rcases Sym2.eq_iff.mp hac_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hb_mem : b ∈ ({x, y} : Set V) := hcommon ▸ ⟨hab, hcd⟩
          rcases hb_mem with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · have hb_mem : b ∈ ({x, y} : Set V) := hcommon ▸ ⟨hcd, hab⟩
          rcases hb_mem with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      · exfalso
        have ha_uv : a = u ∨ a = v :=
          (Sym2.eq_iff.mp hac_e).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
        have hb_uv : b = u ∨ b = v :=
          (Sym2.eq_iff.mp hbd_e).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
        rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
        · exact hab.ne rfl
        · exact hne_ab rfl
        · exact hne_ab Sym2.eq_swap
        · exact hab.ne rfl
  induction e₁ using Sym2.inductionOn with | _ a b =>
  induction e₂ using Sym2.inductionOn with | _ c d =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hmap
  rcases hmap with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact hpair (G.mem_edgeSet.mp he₁) hne₁ (G.mem_edgeSet.mp he₂) hne₂ hac hbd
  · simpa only [Sym2.eq_swap (a := d) (b := c)] using
      hpair (G.mem_edgeSet.mp he₁) hne₁ (G.mem_edgeSet.mp he₂).symm
        (Sym2.eq_swap.trans_ne hne₂) had hbc

private lemma exists_linearIndependent_three_of_generic {W : Type*}
    {p' : W → EuclideanSpace ℝ (Fin 3)} (hp' : EuclideanGeometry.IsGenericConfig p')
    {w₀ x' y' : W} (hwx : w₀ ≠ x') (hwy : w₀ ≠ y') (hxy : x' ≠ y') :
    ∃ z : EuclideanSpace ℝ (Fin 3),
      LinearIndependent ℝ ![z, p' w₀ - p' x', p' w₀ - p' y'] := by
  classical
  let S : Finset W := {w₀, x', y'}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hwx, hwy]), Finset.card_pair hxy]
  have haff : AffineIndependent ℝ (fun a : S ↦ p' a.val) :=
    hp'.inGeneralPosition S (by omega)
  let wS : S := ⟨w₀, by simp [S]⟩
  let xS : S := ⟨x', by simp [S]⟩
  let yS : S := ⟨y', by simp [S]⟩
  have hli_vsub :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun a : S ↦ p' a.val) wS).mp haff
  let a₁ : EuclideanSpace ℝ (Fin 3) := p' w₀ - p' x'
  let a₂ : EuclideanSpace ℝ (Fin 3) := p' w₀ - p' y'
  have hli_pair : LinearIndependent ℝ ![a₁, a₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    let g : {a : S // a ≠ wS} → ℝ := fun a ↦
      if a.val = xS then -s else if a.val = yS then -t else 0
    have hx_ne : xS ≠ wS := fun h ↦ hwx (congrArg Subtype.val h).symm
    have hy_ne : yS ≠ wS := fun h ↦ hwy (congrArg Subtype.val h).symm
    have hxy_S : xS ≠ yS := fun h ↦ hxy (congrArg Subtype.val h)
    have hsum : ∑ a : {a : S // a ≠ wS}, g a • (p' a.val.val -ᵥ p' wS.val) = 0 := by
      have huniv :
          (Finset.univ : Finset {a : S // a ≠ wS}) = {⟨xS, hx_ne⟩, ⟨yS, hy_ne⟩} := by
        ext ⟨⟨u, hu⟩, hne⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact Or.inl rfl
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp hu''))
      rw [huniv, Finset.sum_pair (fun h ↦ hxy_S (congrArg Subtype.val h))]
      simp only [g, ↓reduceIte, hxy_S.symm, vsub_eq_sub, wS, xS, yS]
      convert hst using 1
      simp only [a₁, a₂]; module
    have h0 := Fintype.linearIndependent_iff.mp hli_vsub g hsum
    have hs : -s = 0 := by simpa [g] using h0 ⟨xS, hx_ne⟩
    have ht : -t = 0 := by simpa [g, hxy_S.symm] using h0 ⟨yS, hy_ne⟩
    exact ⟨neg_eq_zero.mp hs, neg_eq_zero.mp ht⟩
  have hne_top : Submodule.span ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 3))) ≠ ⊤ := by
    intro htop
    have hfr := congrArg (fun M : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) ↦
      Module.finrank ℝ M) htop
    rw [finrank_top, finrank_euclideanSpace_fin] at hfr
    have hle :
        Module.finrank ℝ (Submodule.span ℝ ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 :=
      (finrank_span_le_card ({a₁, a₂} : Set (EuclideanSpace ℝ (Fin 3)))).trans
        (by simpa using Finset.card_le_two (a := a₁) (b := a₂))
    omega
  have hex_z : ∃ z : EuclideanSpace ℝ (Fin 3), z ∉ Submodule.span ℝ ({a₁, a₂} : Set _) := by
    by_contra! hall
    exact hne_top (eq_top_iff.mpr fun z _ ↦ hall z)
  obtain ⟨z, hz⟩ := hex_z
  refine ⟨z, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_⟩
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    have hz_eq : z = (-(c 1 / c 0)) • a₁ + (-(c 2 / c 0)) • a₂ := by
      have h1 : c 0 • z = -(c 1 • a₁ + c 2 • a₂) := eq_neg_of_add_eq_zero_left (by
        rw [← add_assoc]; exact hc)
      have h2 := congrArg ((c 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at h2
      rw [h2]; simp only [smul_neg, smul_add, smul_smul, div_eq_inv_mul, neg_add]; module
    rw [hz_eq] at hz
    exact hz (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert a₁ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))))
  rw [hc0, zero_smul, zero_add] at hc
  obtain ⟨hc1, hc2⟩ := LinearIndependent.pair_iff.mp hli_pair (c 1) (c 2) hc
  intro i; fin_cases i <;> assumption

private lemma evalCoord_injective_fin3 {V : Type*} [Finite V] [DecidableEq V] :
    Function.Injective (fun (φ : (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) (ak : V × Fin 3) ↦
      φ (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))) := by
  cases nonempty_fintype V
  intro φ₁ φ₂ h
  refine LinearMap.ext fun f ↦ ?_
  have hf : f = ∑ ak : V × Fin 3,
      f ak.1 ak.2 • Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)) := by
    ext a k
    simp [Fintype.sum_prod_type, Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.single_apply, EuclideanSpace.single]
  conv_lhs => rw [hf]
  conv_rhs => rw [hf]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun ak _ ↦ congrArg (f ak.1 ak.2 • ·) (congr_fun h ak)

private lemma poly_eval_rigidityEntry {V : Type*} [DecidableEq V]
    (Q : V → Fin 3 → Polynomial ℝ) (q : V → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hQ : ∀ a k, (Q a k).eval t = q a k) (e : Sym2 V) (ak : V × Fin 3) :
    (Sym2.lift ⟨fun a b ↦
      (if ak.1 = a then Q a ak.2 - Q b ak.2 else 0) +
      (if ak.1 = b then Q b ak.2 - Q a ak.2 else 0),
      fun _ _ ↦ add_comm _ _⟩ e).eval t =
      EuclideanGeometry.undirectedRigidityRow q e
        (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ))) := by
  induction e using Sym2.inductionOn with | _ a b =>
  rw [Sym2.lift_mk, EuclideanGeometry.undirectedRigidityRow_mk, PiLp.inner_apply,
    Finset.sum_eq_single ak.2]
  · simp only [Polynomial.eval_add, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply, Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, eq_comm, EuclideanSpace.single, hQ]
  · intro k _ hkx
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Pi.single_apply]
    by_cases hxa : a = ak.1 <;> by_cases hxb : b = ak.1 <;>
      simp [hxa, hxb, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ ak.2)).elim

private lemma inner_single_sub_single {V : Type*} [DecidableEq V]
    (z : EuclideanSpace ℝ (Fin 3)) (u v : V) (ak : V × Fin 3) :
    let f : V → EuclideanSpace ℝ (Fin 3) :=
      Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ))
    ⟪z, f u - f v⟫_ℝ =
      (if ak.1 = u then z ak.2 else 0) - (if ak.1 = v then z ak.2 else 0) := by
  intro f
  dsimp only [f]
  rw [PiLp.inner_apply, Finset.sum_eq_single ak.2]
  · simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Pi.single_apply]
    by_cases hxu : u = ak.1 <;> by_cases hxv : v = ak.1 <;>
      simp [hxu, hxv, eq_comm, EuclideanSpace.single]
  · intro k _ hkx
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Pi.single_apply]
    by_cases hxu : u = ak.1 <;> by_cases hxv : v = ak.1 <;>
      simp [hxu, hxv, EuclideanSpace.single, hkx]
  · exact fun hx ↦ (hx (Finset.mem_univ ak.2)).elim

/-- **Whiteley's 3D vertex-splitting theorem**: if contracting an edge `u ~ v` with exactly two
common neighbors `x ≠ y` produces an $\mathcal{R}_3$-independent graph `G.contractEdge s(u, v)`,
then `G` itself is $\mathcal{R}_3$-independent. -/
theorem isRigidityIndep_three_of_contractEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v x y : V} (hadj : G.Adj u v) (hxy : x ≠ y)
    (hcommon : G.neighborSet u ∩ G.neighborSet v = {x, y})
    (hG' : (G.contractEdge s(u, v)).IsRigidityIndep 3) :
    G.IsRigidityIndep 3 := by
  cases nonempty_fintype V
  classical
  let V' := Quotient (edgeSetoid s(u, v))
  let G' := G.contractEdge s(u, v)
  let π : V → V' := contractProj s(u, v)
  have hπ_uv : π u = π v := contractProj_eq_iff.mpr (Or.inr rfl)
  have hx_mem : G.Adj u x ∧ G.Adj v x := by
    have : x ∈ G.neighborSet u ∩ G.neighborSet v := hcommon ▸ Set.mem_insert x _
    exact this
  have hy_mem : G.Adj u y ∧ G.Adj v y := by
    have : y ∈ G.neighborSet u ∩ G.neighborSet v := hcommon ▸ Set.mem_insert_of_mem x rfl
    exact this
  have hux_ne : u ≠ x := hx_mem.1.ne
  have hvx_ne : v ≠ x := hx_mem.2.ne
  have huy_ne : u ≠ y := hy_mem.1.ne
  have hvy_ne : v ≠ y := hy_mem.2.ne
  have hπ_ux : π u ≠ π x := fun h ↦ by
    rcases contractProj_eq_iff.mp h with h1 | h2
    · exact hux_ne h1
    · rcases Sym2.eq_iff.mp h2 with ⟨_, hxv⟩ | ⟨huv, _⟩
      · exact hvx_ne hxv.symm
      · exact hadj.ne huv
  have hπ_uy : π u ≠ π y := fun h ↦ by
    rcases contractProj_eq_iff.mp h with h1 | h2
    · exact huy_ne h1
    · rcases Sym2.eq_iff.mp h2 with ⟨_, hyv⟩ | ⟨huv, _⟩
      · exact hvy_ne hyv.symm
      · exact hadj.ne huv
  have hπ_xy : π x ≠ π y := fun h ↦ by
    rcases contractProj_eq_iff.mp h with h1 | h2
    · exact hxy h1
    · rcases Sym2.eq_iff.mp h2 with ⟨hxu, _⟩ | ⟨hxv, _⟩
      · exact hux_ne hxu.symm
      · exact hvx_ne hxv.symm
  obtain ⟨p', hp'⟩ := EuclideanGeometry.exists_isGenericConfig V' 3
  have hli' : LinearIndependent ℝ (fun e : G'.edgeSet ↦
      EuclideanGeometry.undirectedRigidityRow p' e.val) := by
    have hrk := (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet G' 3).mp hG'
    rw [rigidityRank_eq_finrank_range_of_isGenericConfig G' hp',
      EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff] at hrk
    exact hrk
  obtain ⟨z, hz_li⟩ := exists_linearIndependent_three_of_generic hp' hπ_ux hπ_uy hπ_xy
  let e_uv : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
  let e_ux : G.edgeSet := ⟨s(u, x), G.mem_edgeSet.mpr hx_mem.1⟩
  let e_vx : G.edgeSet := ⟨s(v, x), G.mem_edgeSet.mpr hx_mem.2⟩
  let e_uy : G.edgeSet := ⟨s(u, y), G.mem_edgeSet.mpr hy_mem.1⟩
  let e_vy : G.edgeSet := ⟨s(v, y), G.mem_edgeSet.mpr hy_mem.2⟩
  let row_uv : (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ⟪z, f u - f v⟫_ℝ
      map_add' := fun f₁ f₂ ↦ by
        simp only [Pi.add_apply]
        rw [show f₁ u + f₂ u - (f₁ v + f₂ v) = (f₁ u - f₁ v) + (f₂ u - f₂ v) by abel,
          inner_add_right]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  let row₀ : G.edgeSet → ((V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) := fun e ↦
    if e = e_uv then row_uv else EuclideanGeometry.undirectedRigidityRow (p' ∘ π) e.val
  -- Step A: Linear independence of the degenerate limit rows `row₀`.
  have hli₀ : LinearIndependent ℝ row₀ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : ∀ f : V → EuclideanSpace ℝ (Fin 3), ∑ e : G.edgeSet, g e * row₀ e f = 0 :=
      fun f ↦ by
        have h := congrArg (fun φ : (V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ ↦ φ f) hg
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
    -- Test 1: f = f' ∘ π annihilates row_uv and pushes remaining rows to G'.
    have hmap_mem : ∀ e : G.edgeSet, e ≠ e_uv → Sym2.map π e.val ∈ G'.edgeSet := by
      intro ⟨e, he⟩ hne
      induction e using Sym2.inductionOn with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp he
      rw [Sym2.map_mk, mem_edgeSet, contractEdge_adj_iff]
      refine ⟨fun hp ↦ hne (Subtype.ext ((contractProj_eq_iff.mp hp).resolve_left hab.ne)),
        a, b, hab, rfl, rfl⟩
    let φ : {e : G.edgeSet // e ≠ e_uv} → G'.edgeSet :=
      fun e ↦ ⟨Sym2.map π e.val.val, hmap_mem e.val e.property⟩
    have hfiber_zero : ∀ e' : G'.edgeSet,
        ∑ e ∈ Finset.univ.filter (fun e : {e : G.edgeSet // e ≠ e_uv} ↦ φ e = e'),
          g e.val = 0 := by
      refine Fintype.linearIndependent_iff.mp hli' _ (LinearMap.ext fun f' ↦ ?_)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
      have h0 := hsum (f' ∘ π)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e_uv)] at h0
      have huv_zero : row₀ e_uv (f' ∘ π) = 0 := by
        simp [row₀, row_uv, Function.comp_apply, hπ_uv]
      rw [huv_zero, mul_zero, zero_add] at h0
      have hbij_ne : ∑ e ∈ Finset.univ.erase e_uv, g e * row₀ e (f' ∘ π) =
          ∑ e : {e : G.edgeSet // e ≠ e_uv},
            g e.val * EuclideanGeometry.undirectedRigidityRow p' (φ e).val f' := by
        refine Finset.sum_bij (fun e he ↦ ⟨e, (Finset.mem_erase.mp he).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun e _ ↦ ⟨e.val, Finset.mem_erase.mpr ⟨e.property, Finset.mem_univ _⟩, rfl⟩) fun e he
              ↦ ?_
        have hne : e ≠ e_uv := (Finset.mem_erase.mp he).1
        simp only [row₀, hne, ↓reduceIte]
        rcases e with ⟨e, heG⟩
        induction e using Sym2.inductionOn with | _ a b =>
        simp [φ, Function.comp_apply]
      rw [hbij_ne] at h0
      rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
    have hux_ne_uv : e_ux ≠ e_uv := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hxv⟩ | ⟨huv, _⟩
      · exact hvx_ne hxv.symm
      · exact hadj.ne huv
    have hvx_ne_uv : e_vx ≠ e_uv := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hvu, _⟩ | ⟨_, hxu⟩
      · exact hadj.ne hvu.symm
      · exact hux_ne hxu.symm
    have huy_ne_uv : e_uy ≠ e_uv := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hyv⟩ | ⟨huv, _⟩
      · exact hvy_ne hyv.symm
      · exact hadj.ne huv
    have hvy_ne_uv : e_vy ≠ e_uv := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hvu, _⟩ | ⟨_, hyu⟩
      · exact hadj.ne hvu.symm
      · exact huy_ne hyu.symm
    have hux_ne_vx : e_ux ≠ e_vx := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huv, _⟩ | ⟨hux, _⟩
      · exact hadj.ne huv
      · exact hux_ne hux
    have huy_ne_vy : e_uy ≠ e_vy := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huv, _⟩ | ⟨huy, _⟩
      · exact hadj.ne huv
      · exact huy_ne huy
    have hux_ne_uy : e_ux ≠ e_uy := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hxy'⟩ | ⟨huy, _⟩
      · exact hxy hxy'
      · exact huy_ne huy
    have hux_ne_vy : e_ux ≠ e_vy := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨huv, _⟩ | ⟨huy, _⟩
      · exact hadj.ne huv
      · exact huy_ne huy
    have hvx_ne_uy : e_vx ≠ e_uy := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hvu, _⟩ | ⟨hvy, _⟩
      · exact hadj.ne hvu.symm
      · exact hvy_ne hvy
    have hvx_ne_vy : e_vx ≠ e_vy := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hxy'⟩ | ⟨hvy, _⟩
      · exact hxy hxy'
      · exact hvy_ne hvy
    have hother_zero : ∀ e : G.edgeSet, e ≠ e_uv → e ≠ e_ux → e ≠ e_vx → e ≠ e_uy → e ≠ e_vy →
        g e = 0 := by
      intro e h1 h2 h3 h4 h5
      have hfib : Finset.univ.filter (fun e₁ : {e : G.edgeSet // e ≠ e_uv} ↦
          φ e₁ = φ ⟨e, h1⟩) = {⟨e, h1⟩} := by
        ext ⟨e₁, he₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.mk.injEq]
        refine ⟨fun hφ ↦ ?_, by rintro rfl; rfl⟩
        have hmap : Sym2.map π e₁.val = Sym2.map π e.val := congrArg Subtype.val hφ
        rcases fiber_map_contractProj_eq hcommon e₁.property e.property
            (fun h ↦ he₁ (Subtype.ext h)) (fun h ↦ h1 (Subtype.ext h)) hmap with
          heq | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
        · exact Subtype.ext heq
        · exact absurd (Subtype.ext heq) h3
        · exact absurd (Subtype.ext heq) h2
        · exact absurd (Subtype.ext heq) h5
        · exact absurd (Subtype.ext heq) h4
      have hz := hfiber_zero (φ ⟨e, h1⟩)
      rwa [hfib, Finset.sum_singleton] at hz
    have hsum_x : g e_ux + g e_vx = 0 := by
      have hfib : Finset.univ.filter (fun e₁ : {e : G.edgeSet // e ≠ e_uv} ↦
          φ e₁ = φ ⟨e_ux, hux_ne_uv⟩) = {⟨e_ux, hux_ne_uv⟩, ⟨e_vx, hvx_ne_uv⟩} := by
        ext ⟨e₁, he₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.mk.injEq]
        constructor
        · intro hφ
          have hmap : Sym2.map π e₁.val = Sym2.map π e_ux.val := congrArg Subtype.val hφ
          rcases fiber_map_contractProj_eq hcommon e₁.property e_ux.property
              (fun h ↦ he₁ (Subtype.ext h)) (fun h ↦ hux_ne_uv (Subtype.ext h)) hmap with
            heq | ⟨_, heq⟩ | ⟨heq, _⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
          · exact Or.inl (Subtype.ext heq)
          · exact absurd (Subtype.ext heq) hux_ne_vx
          · exact Or.inr (Subtype.ext heq)
          · exact absurd (Subtype.ext heq) hux_ne_vy
          · exact absurd (Subtype.ext heq) hux_ne_uy
        · rintro (rfl | rfl)
          · rfl
          · exact Subtype.ext (by simp [φ, e_ux, e_vx, hπ_uv])
      have hz := hfiber_zero (φ ⟨e_ux, hux_ne_uv⟩)
      rw [hfib, Finset.sum_pair (fun h ↦ hux_ne_vx (congrArg Subtype.val h))] at hz
      exact hz
    have hsum_y : g e_uy + g e_vy = 0 := by
      have hfib : Finset.univ.filter (fun e₁ : {e : G.edgeSet // e ≠ e_uv} ↦
          φ e₁ = φ ⟨e_uy, huy_ne_uv⟩) = {⟨e_uy, huy_ne_uv⟩, ⟨e_vy, hvy_ne_uv⟩} := by
        ext ⟨e₁, he₁⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Subtype.mk.injEq]
        constructor
        · intro hφ
          have hmap : Sym2.map π e₁.val = Sym2.map π e_uy.val := congrArg Subtype.val hφ
          rcases fiber_map_contractProj_eq hcommon e₁.property e_uy.property
              (fun h ↦ he₁ (Subtype.ext h)) (fun h ↦ huy_ne_uv (Subtype.ext h)) hmap with
            heq | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨heq, _⟩
          · exact Or.inl (Subtype.ext heq)
          · exact absurd (Subtype.ext heq) hvx_ne_uy.symm
          · exact absurd (Subtype.ext heq) hux_ne_uy.symm
          · exact absurd (Subtype.ext heq) huy_ne_vy
          · exact Or.inr (Subtype.ext heq)
        · rintro (rfl | rfl)
          · rfl
          · exact Subtype.ext (by simp [φ, e_uy, e_vy, hπ_uv])
      have hz := hfiber_zero (φ ⟨e_uy, huy_ne_uv⟩)
      rw [hfib, Finset.sum_pair (fun h ↦ huy_ne_vy (congrArg Subtype.val h))] at hz
      exact hz
    -- Test 2: f = Pi.single u ξ isolates the three edges s(u,v), s(u,x), s(u,y).
    have hcomb_inner : ∀ ξ : EuclideanSpace ℝ (Fin 3),
        ⟪g e_uv • z + g e_ux • (p' (π u) - p' (π x)) + g e_uy • (p' (π u) - p' (π y)),
          ξ⟫_ℝ = 0 := by
      intro ξ
      have h0 := hsum (Pi.single u ξ)
      let T : Finset G.edgeSet := {e_uv, e_ux, e_uy}
      have hsub_sum : ∑ e : G.edgeSet, g e * row₀ e (Pi.single u ξ) =
          ∑ e ∈ T, g e * row₀ e (Pi.single u ξ) := by
        refine (Finset.sum_subset (Finset.subset_univ T) fun e _ heT ↦ ?_).symm
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at heT
        by_cases hvx : e = e_vx
        · subst hvx
          simp [row₀, hvx_ne_uv, e_vx, hadj.ne.symm, hux_ne.symm]
        · by_cases hvy : e = e_vy
          · subst hvy
            simp [row₀, hvy_ne_uv, e_vy, hadj.ne.symm, huy_ne.symm]
          · rw [hother_zero e heT.1 heT.2.1 hvx heT.2.2 hvy, zero_mul]
      rw [hsub_sum] at h0
      rw [Finset.sum_insert (by simp [hux_ne_uv.symm, huy_ne_uv.symm]),
        Finset.sum_pair hux_ne_uy] at h0
      simp only [row₀, ↓reduceIte, hux_ne_uv, huy_ne_uv, row_uv, LinearMap.coe_mk, AddHom.coe_mk,
        e_ux, e_uy, EuclideanGeometry.undirectedRigidityRow_mk, Function.comp_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne hadj.ne.symm, Pi.single_eq_of_ne hux_ne.symm,
        Pi.single_eq_of_ne huy_ne.symm, sub_zero] at h0
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      linarith
    have hvec_zero : g e_uv • z + g e_ux • (p' (π u) - p' (π x)) +
        g e_uy • (p' (π u) - p' (π y)) = 0 :=
      inner_self_eq_zero.mp (hcomb_inner _)
    have hcoeff : ∀ i : Fin 3, ![g e_uv, g e_ux, g e_uy] i = 0 :=
      Fintype.linearIndependent_iff.mp hz_li ![g e_uv, g e_ux, g e_uy] (by
        rw [Fin.sum_univ_three]
        simpa [add_assoc] using hvec_zero)
    have hguv : g e_uv = 0 := hcoeff 0
    have hgux : g e_ux = 0 := hcoeff 1
    have hguy : g e_uy = 0 := hcoeff 2
    have hgvx : g e_vx = 0 := by linarith
    have hgvy : g e_vy = 0 := by linarith
    intro e
    by_cases h1 : e = e_uv; · exact h1 ▸ hguv
    by_cases h2 : e = e_ux; · exact h2 ▸ hgux
    by_cases h3 : e = e_vx; · exact h3 ▸ hgvx
    by_cases h4 : e = e_uy; · exact h4 ▸ hguy
    by_cases h5 : e = e_vy; · exact h5 ▸ hgvy
    exact hother_zero e h1 h2 h3 h4 h5
  -- Step B: Polynomial minor specialization from `t = 0` to some `t ≠ 0`.
  let evalCoord : ((V → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ) →ₗ[ℝ] (V × Fin 3 → ℝ) :=
    { toFun := fun φ ak ↦ φ (Pi.single ak.1 (EuclideanSpace.single ak.2 (1 : ℝ)))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have heval_ker : LinearMap.ker evalCoord = ⊥ :=
    LinearMap.ker_eq_bot.mpr evalCoord_injective_fin3
  let Q : V → Fin 3 → Polynomial ℝ := fun a k ↦
    Polynomial.C (p' (π a) k) + if a = u then Polynomial.X * Polynomial.C (z k) else 0
  let polyEntry : Sym2 V → V × Fin 3 → Polynomial ℝ := fun e ak ↦
    Sym2.lift ⟨fun a b ↦
      (if ak.1 = a then Q a ak.2 - Q b ak.2 else 0) +
      (if ak.1 = b then Q b ak.2 - Q a ak.2 else 0),
      fun _ _ ↦ add_comm _ _⟩ e
  let N : Matrix G.edgeSet (V × Fin 3) (Polynomial ℝ) := Matrix.of fun e ak ↦
    if e = e_uv then Polynomial.C (evalCoord (row₀ e_uv) ak) else polyEntry e.val ak
  have hQ0 : ∀ a k, (Q a k).eval 0 = (p' ∘ π) a k := fun a k ↦ by
    by_cases ha : a = u <;> simp [Q, ha, Function.comp_apply]
  have hN0_row : (N.map (Polynomial.evalRingHom 0)).row = evalCoord ∘ row₀ := by
    ext e ak
    simp only [Matrix.row_apply, Matrix.map_apply, N, Matrix.of_apply, Polynomial.coe_evalRingHom,
      Function.comp_apply]
    by_cases he : e = e_uv
    · subst he; simp [row₀]
    · simp only [he, ↓reduceIte, row₀]
      exact poly_eval_rigidityEntry Q (p' ∘ π) 0 hQ0 e.val ak
  have hli_N0 : LinearIndependent ℝ (N.map (Polynomial.evalRingHom 0)).row :=
    hN0_row ▸ (LinearMap.linearIndependent_iff evalCoord heval_ker).mpr hli₀
  obtain ⟨c, hc0⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli_N0
  let P : Polynomial ℝ := (N.submatrix id c).det
  have hP0 : P.eval 0 ≠ 0 := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
      ← Matrix.submatrix_map]
    exact hc0
  have hXP_ne : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun hP ↦ by
    rw [hP, Polynomial.eval_zero] at hP0; exact hP0 rfl
  have hex_t : ∃ t : ℝ, (Polynomial.X * P).eval t ≠ 0 := by
    by_contra! hall
    have hsub : (Set.univ : Set ℝ) ⊆ ((Polynomial.X * P).roots.toFinset : Set ℝ) := fun t _ ↦ by
      simp [Polynomial.mem_roots hXP_ne, Polynomial.IsRoot.def, hall t]
    exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
  obtain ⟨t, ht_prod⟩ := hex_t
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at ht_prod
  obtain ⟨ht0, hPt⟩ := ht_prod
  let q_t : V → EuclideanSpace ℝ (Fin 3) := fun a ↦
    p' (π a) + if a = u then t • z else 0
  have hQt : ∀ a k, (Q a k).eval t = q_t a k := fun a k ↦ by
    by_cases ha : a = u
    · simp [Q, q_t, ha]; ring
    · simp [Q, q_t, ha]
  let M_t : Matrix G.edgeSet (V × Fin 3) ℝ :=
    Matrix.of fun e ak ↦ (polyEntry e.val ak).eval t
  have hMt_row : M_t.row =
      evalCoord ∘ fun e : G.edgeSet ↦ EuclideanGeometry.undirectedRigidityRow q_t e.val := by
    ext e ak
    exact poly_eval_rigidityEntry Q q_t t hQt e.val ak
  have hMt_eq_update : M_t.submatrix id c =
      ((N.map (Polynomial.evalRingHom t)).submatrix id c).updateRow e_uv
        (t • ((N.map (Polynomial.evalRingHom t)).submatrix id c e_uv)) := by
    ext e j
    by_cases he : e = e_uv
    · subst he
      have hQ_uv : (Q u (c j).2).eval t - (Q v (c j).2).eval t = t * z (c j).2 := by
        simp [Q, hadj.ne.symm, hπ_uv]; ring
      have hQ_vu : (Q v (c j).2).eval t - (Q u (c j).2).eval t = -(t * z (c j).2) := by
        linarith
      have hrhs : evalCoord (row₀ e_uv) (c j) =
          (if (c j).1 = u then z (c j).2 else 0) - (if (c j).1 = v then z (c j).2 else 0) := by
        simpa [evalCoord, row₀, row_uv] using inner_single_sub_single z u v (c j)
      simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
        Matrix.map_apply, N, ↓reduceIte, Matrix.of_apply, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, hrhs, M_t, polyEntry, e_uv, Sym2.lift_mk, Polynomial.eval_add]
      by_cases hcu : (c j).1 = u
      · simp [hcu, hadj.ne, hQ_uv]
      · by_cases hcv : (c j).1 = v
        · simp [hcv, hadj.ne.symm, hQ_vu]
        · simp [hcu, hcv]
    · simp [M_t, N, he]
  have hdet_Mt : (M_t.submatrix id c).det ≠ 0 := by
    rw [hMt_eq_update, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hdet_Nt : ((N.map (Polynomial.evalRingHom t)).submatrix id c).det = P.eval t := by
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
        ← Matrix.submatrix_map]
    rw [hdet_Nt]
    exact mul_ne_zero ht0 hPt
  have hli_qt : LinearIndependent ℝ (fun e : G.edgeSet ↦
      EuclideanGeometry.undirectedRigidityRow q_t e.val) :=
    (LinearMap.linearIndependent_iff evalCoord heval_ker).mp <|
      hMt_row ▸ Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr ⟨c, hdet_Mt⟩
  have hfr_qt : Module.finrank ℝ (LinearMap.range (EuclideanGeometry.asimowRothRigidityMap G q_t)) =
      Nat.card G.edgeSet :=
    (EuclideanGeometry.finrank_range_asimowRothRigidityMap_eq_card_edgeSet_iff G q_t).mpr hli_qt
  have hle1 := finrank_range_asimowRothRigidityMap_le_rigidityRank G q_t
  have hle2 := rigidityRank_le_card_edgeSet G 3
  rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet]
  omega

end VertexSplitting

/-! ### 2. Gluck's 3-rigidity theorem for maximal Wagner-planar graphs -/

section GluckInduction

private lemma rigidityRank_three_add_six_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → 4 ≤ n → G.IsWagnerPlanar → G.edgeSet.ncard + 6 = 3 * n →
      G.rigidityRank 3 + 6 = 3 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard h4 hwag hedge
    by_cases hn4 : n = 4
    · have hindep : G.IsRigidityIndep 3 := isRigidityIndep_of_card_le G (by omega)
      have hrk := (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet G 3).mp hindep
      rw [hrk, Nat.card_coe_set_eq]
      exact hedge
    · obtain ⟨u, v, x, y, hadj, hxy, hcomm, hwag', hedge'⟩ :=
        hwag.exists_contractible_edge (by omega) (by rw [hcard]; exact hedge)
      classical
      have hcard' : Fintype.card (Quotient (edgeSetoid s(u, v))) = n - 1 := by
        have h1 := hadj.card_quotient_edgeSetoid_add_one
        omega
      have hedge'' : (G.contractEdge s(u, v)).edgeSet.ncard + 6 = 3 * (n - 1) := by
        rwa [Nat.card_eq_fintype_card, hcard'] at hedge'
      have hrk' := ih (n - 1) (by omega) hcard' (by omega) hwag' hedge''
      have hindep' : (G.contractEdge s(u, v)).IsRigidityIndep 3 := by
        rw [isRigidityIndep_iff_rigidityRank_eq_card_edgeSet, Nat.card_coe_set_eq]
        omega
      have hindep : G.IsRigidityIndep 3 :=
        isRigidityIndep_three_of_contractEdge hadj hxy hcomm hindep'
      have hrk := (isRigidityIndep_iff_rigidityRank_eq_card_edgeSet G 3).mp hindep
      rw [hrk, Nat.card_coe_set_eq]
      exact hedge

/-- Every finite maximal Wagner-planar graph on $|V| \ge 4$ vertices ($|E_G| + 6 = 3|V|$) has
full generic $3$-rigidity rank $r_3(G) + 6 = 3|V|$. -/
theorem IsWagnerPlanar.rigidityRank_three_add_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : 4 ≤ Fintype.card V) (hwag : G.IsWagnerPlanar)
    (hedge : G.edgeSet.ncard + 6 = 3 * Fintype.card V) :
    G.rigidityRank 3 + 6 = 3 * Fintype.card V :=
  rigidityRank_three_add_six_aux (Fintype.card V) rfl hV hwag hedge

end GluckInduction

end SimpleGraph
