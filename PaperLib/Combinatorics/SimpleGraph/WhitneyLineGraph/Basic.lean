module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Tactic.FinCases

/-!
# Line-Graph Automorphism Homomorphism and Whitney's Injectivity Criterion

This module defines the group homomorphism `SimpleGraph.Iso.lineGraphHom` sending each graph
automorphism to the induced automorphism of its line graph, and proves Whitney's injectivity
criterion on arbitrary (possibly infinite) vertex types:

1. **Line-graph homomorphism (`Iso.lineGraphHom`)**: for any simple graph `G : SimpleGraph V`,
   `Iso.lineGraphHom G : (G ≃g G) →* (G.lineGraph ≃g G.lineGraph)` sends `φ` to `φ.lineGraph`,
   with defining and evaluation lemmas `Iso.lineGraphHom_def`, `Iso.lineGraphHom_apply_val`, and
   `Iso.lineGraphHom_symm_apply_val`.
2. **Injectivity (`injective_lineGraphHom`)**: on an arbitrary vertex type `V`,
   `Iso.lineGraphHom G` is injective provided `G` has at most one isolated vertex and no `K_2`
   connected component.

## Main declarations

- `SimpleGraph.Iso.lineGraphHom`, `SimpleGraph.Iso.lineGraphHom_def`,
  `SimpleGraph.Iso.lineGraphHom_apply_val`, `SimpleGraph.Iso.lineGraphHom_symm_apply_val`
- `SimpleGraph.injective_lineGraphHom`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. The Line-Graph Automorphism Homomorphism -/

section LineGraphHom

/-- The group homomorphism sending each automorphism `φ` of `G` to the induced automorphism
`φ.lineGraph` of `G.lineGraph`. -/
def Iso.lineGraphHom {V : Type*} (G : SimpleGraph V) :
    (G ≃g G) →* (G.lineGraph ≃g G.lineGraph) where
  toFun := Iso.lineGraph
  map_one' := RelIso.ext fun e ↦ Subtype.ext (by
    change e.val.map (1 : G ≃g G) = e.val
    simp [RelIso.one_def])
  map_mul' φ ψ := RelIso.ext fun e ↦ Subtype.ext (by
    change e.val.map (φ * ψ) = (e.val.map ψ).map φ
    simp [RelIso.mul_def, Sym2.map_map])

/-- Definitional unfolding of `Iso.lineGraphHom`. -/
theorem Iso.lineGraphHom_def {V : Type*} (G : SimpleGraph V) (φ : G ≃g G) :
    Iso.lineGraphHom G φ = φ.lineGraph := rfl

/-- Evaluation of `Iso.lineGraphHom G φ` on an edge of `G`. -/
@[simp, grind =]
theorem Iso.lineGraphHom_apply_val {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    (e : G.edgeSet) :
    ((Iso.lineGraphHom G φ) e).val = e.val.map φ := rfl

/-- Evaluation of `(Iso.lineGraphHom G φ).symm` on an edge of `G`. -/
theorem Iso.lineGraphHom_symm_apply_val {V : Type*} (G : SimpleGraph V) (φ : G ≃g G)
    (e : G.edgeSet) :
    ((Iso.lineGraphHom G φ).symm e).val = e.val.map φ.symm := rfl

end LineGraphHom

/-! ### 2. Injectivity of the Line-Graph Homomorphism -/

section Injectivity

private lemma walk_mem_pair_of_adj_eq {V : Type*} {G : SimpleGraph V} {x y : V}
    (hx_nb : ∀ z : V, G.Adj x z → z = y) (hy_nb : ∀ w : V, G.Adj y w → w = x) :
    ∀ {u v : V}, G.Walk u v → (u = x ∨ u = y) → (v = x ∨ v = y)
  | _, _, .nil, hu => hu
  | _, _, .cons hadj q, hu =>
    walk_mem_pair_of_adj_eq hx_nb hy_nb q (by
      rcases hu with rfl | rfl
      · exact Or.inr (hx_nb _ hadj)
      · exact Or.inl (hy_nb _ hadj))

private lemma eq_self_of_lineGraphHom_eq_one {V : Type*} {G : SimpleGraph V}
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))))
    {φ : G ≃g G} (hφ : Iso.lineGraphHom G φ = 1) (x : V) : φ x = x := by
  classical
  have hedge : ∀ {u v : V}, G.Adj u v → (φ u = u ∧ φ v = v) ∨ (φ u = v ∧ φ v = u) := by
    intro u v huv
    have hEq := congrArg (fun θ ↦ (θ ⟨s(u, v), huv⟩).val) hφ
    simpa [Sym2.eq_iff] using hEq
  by_cases hxIso : G.IsIsolated x
  · have hφxIso : G.IsIsolated (φ x) := fun w hadj ↦ by
      have hadj' : G.Adj (φ x) (φ (φ.symm w)) := by simpa using hadj
      exact hxIso (φ.symm w) (φ.map_rel_iff.mp hadj')
    exact (hIso x (φ x) hxIso hφxIso).symm
  · obtain ⟨y, hxy⟩ := exists_adj_iff_not_isIsolated.mpr hxIso
    rcases hedge hxy with ⟨hfx, _⟩ | ⟨hfx, hfy⟩
    · exact hfx
    · exfalso
      have hx_nb : ∀ z : V, G.Adj x z → z = y := fun z hxz ↦ by
        rcases hedge hxz with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxy.ne (h1.symm.trans hfx)).elim
        · exact h1.symm.trans hfx
      have hy_nb : ∀ w : V, G.Adj y w → w = x := fun w hyw ↦ by
        rcases hedge hyw with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxy.ne.symm (h1.symm.trans hfy)).elim
        · exact h1.symm.trans hfy
      let c := G.connectedComponentMk x
      have hx_supp : x ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
      have hy_supp : y ∈ c.supp := (c.mem_supp_congr_adj hxy).mp hx_supp
      have hc_sub : ∀ v : V, v ∈ c.supp → v = x ∨ v = y := fun v hv ↦ by
        obtain ⟨p⟩ := G.reachable_comm.mp (ConnectedComponent.exact hv)
        exact walk_mem_pair_of_adj_eq hx_nb hy_nb p (Or.inl rfl)
      let f : Fin 2 → c.supp := fun | 0 => ⟨x, hx_supp⟩ | 1 => ⟨y, hy_supp⟩
      let g : c.supp → Fin 2 := fun v ↦ if v.val = x then 0 else 1
      let hfg : Equiv (Fin 2) c.supp :=
        { toFun := f
          invFun := g
          left_inv := fun i ↦ by fin_cases i <;> simp [f, g, hxy.ne.symm]
          right_inv := fun v ↦ by
            rcases hc_sub v.val v.property with hvx | hvy
            · exact Subtype.ext (by simp [f, g, hvx])
            · exact Subtype.ext (by simp [f, g, hvy, hxy.ne.symm]) }
      let ψ : (⊤ : SimpleGraph (Fin 2)) ≃g c.toSimpleGraph :=
        { toEquiv := hfg
          map_rel_iff' := fun {i j} ↦ by
            fin_cases i <;> fin_cases j <;>
              simp [hfg, f, c.toSimpleGraph_adj, hxy, hxy.symm] }
      exact (hK2 c).false ψ.symm

/-- **Injectivity of the Line-Graph Homomorphism**: on an arbitrary vertex type `V`,
`Iso.lineGraphHom G` is injective whenever `G` has at most one isolated vertex and no `K_2`
connected component. -/
theorem injective_lineGraphHom {V : Type*} {G : SimpleGraph V}
    (hIso : ∀ u v : V, G.IsIsolated u → G.IsIsolated v → u = v)
    (hK2 : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))) :
    Function.Injective (Iso.lineGraphHom G) :=
  (injective_iff_map_eq_one (Iso.lineGraphHom G)).mpr fun _ hφ ↦
    RelIso.ext (eq_self_of_lineGraphHom_eq_one hIso hK2 hφ)

end Injectivity

end SimpleGraph
