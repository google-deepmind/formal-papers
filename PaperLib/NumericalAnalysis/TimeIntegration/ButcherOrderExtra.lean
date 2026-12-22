module

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherTree
public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta

/-!
# Butcher's Fundamental Simplifying-Assumption Order Theorem

Proves Butcher's theorem (1964) relating simplifying assumptions `B(p)` (`HasQuadratureOrder p`),
`C(q)` (`HasStageOrder q`), and `D(r)` (`HasAdjointOrder r`) to classical Runge–Kutta order `p`
on Butcher trees:

* `ButcherTableau.elemWeight_eq_of_hasStageOrder`: under `C(q)`, every Butcher tree `τ` with
  `τ.order ≤ q + 1` satisfies `T.elemWeight τ i = c_i^{|τ|-1} |τ| / γ(τ)`.
* `ButcherTableau.isOrder_of_simplifyingAssumptions`: if `T` satisfies `B(p)`, `C(q)`, and `D(r)`
  with `p ≤ q + r + 1` and `p ≤ 2 * q + 2`, then `T.IsOrder p`.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace ButcherTableau

section SimplifyingAssumptions
variable {s : ℕ}

private lemma mem_order_le_of_mem_node {cs : List ButcherTree} {c : ButcherTree}
    (hc : c ∈ cs) : c.order < (ButcherTree.node cs).order := by
  have hsum : c.order ≤ (cs.map ButcherTree.order).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hc)
  rw [ButcherTree.order_node]
  omega

private lemma pow_div_density_prod (x : ℝ) (l : List ButcherTree) :
    (l.map fun c ↦ x ^ c.order / (c.density : ℝ)).prod =
      x ^ (l.map ButcherTree.order).sum / ((l.map ButcherTree.density).prod : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul]
    rw [ih, pow_add]
    ring

private lemma elemWeight_eq_aux {T : ButcherTableau s} {q : ℕ} (hC : T.HasStageOrder q) :
    ∀ (τ : ButcherTree), τ.order ≤ q + 1 → ∀ i : Fin s,
      T.elemWeight τ i = T.nodes i ^ (τ.order - 1) * (τ.order : ℝ) / (τ.density : ℝ)
  | .leaf, _, i => by
    simp [ButcherTableau.elemWeight_leaf, ButcherTree.order_leaf, ButcherTree.density_leaf]
  | .node cs, hord, i => by
    have hchild : ∀ c ∈ cs,
        (∑ j : Fin s, T.matrix i j * T.elemWeight c j) =
          T.nodes i ^ c.order / (c.density : ℝ) := by
      intro c hc
      have hcord_lt : c.order < (ButcherTree.node cs).order := mem_order_le_of_mem_node hc
      have hcord_le : c.order ≤ q := by omega
      have hih : ∀ j : Fin s,
          T.elemWeight c j = T.nodes j ^ (c.order - 1) * (c.order : ℝ) / (c.density : ℝ) :=
        fun j ↦ elemWeight_eq_aux hC c (by omega) j
      simp_rw [hih]
      have hsum : (∑ j : Fin s, T.matrix i j *
            (T.nodes j ^ (c.order - 1) * (c.order : ℝ) / (c.density : ℝ))) =
          ((c.order : ℝ) / (c.density : ℝ)) *
            (∑ j : Fin s, T.matrix i j * T.nodes j ^ (c.order - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hc_stage := (ButcherTableau.hasStageOrder_iff.mp hC) i c.order c.order_pos hcord_le
      rw [hsum, hc_stage]
      have hc_ne : (c.order : ℝ) ≠ 0 := by have := c.order_pos; positivity
      field_simp [hc_ne]
    rw [ButcherTableau.elemWeight_node, ButcherTree.density_node, ButcherTree.order_node]
    have hprod_eq : (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod =
        (cs.map fun c ↦ T.nodes i ^ c.order / (c.density : ℝ)).prod := by
      congr 1
      exact List.map_congr_left hchild
    rw [hprod_eq, pow_div_density_prod]
    have htau_ne : (1 + ((cs.map ButcherTree.order).sum : ℝ)) ≠ 0 := by positivity
    push_cast at htau_ne ⊢
    simp only [Nat.add_sub_cancel_left]
    field_simp [htau_ne]

/-- Under Butcher's stage-order simplifying assumption `C(q)`, every Butcher tree `τ` of order
`τ.order ≤ q + 1` satisfies `T.elemWeight τ i = c_i^{|τ|-1} |τ| / γ(τ)`. -/
theorem elemWeight_eq_of_hasStageOrder {T : ButcherTableau s} {q : ℕ} (hC : T.HasStageOrder q)
    {τ : ButcherTree} (hτ : τ.order ≤ q + 1) (i : Fin s) :
    T.elemWeight τ i = T.nodes i ^ (τ.order - 1) * (τ.order : ℝ) / (τ.density : ℝ) :=
  elemWeight_eq_aux hC τ hτ i

private lemma sum_weights_elemWeight_strong {T : ButcherTableau s} {p q r : ℕ}
    (hB : T.HasQuadratureOrder p) (hC : T.HasStageOrder q) (hD : T.HasAdjointOrder r)
    (hpqr : p ≤ q + r + 1) (hpq2 : p ≤ 2 * q + 2) :
    ∀ (n : ℕ) (τ : ButcherTree), τ.order ≤ n → ∀ m : ℕ, m + τ.order ≤ p →
      (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight τ i) =
        (τ.order : ℝ) / (((m + τ.order : ℕ) : ℝ) * (τ.density : ℝ))
  | 0, τ, hτ, _, _ => absurd τ.order_pos (by omega)
  | n + 1, .node cs, hτn, m, hmτ => by
    have hbase : (∀ c ∈ cs, c.order ≤ q) →
        (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight (.node cs) i) =
          ((ButcherTree.node cs).order : ℝ) /
            (((m + (ButcherTree.node cs).order : ℕ) : ℝ) *
              ((ButcherTree.node cs).density : ℝ)) := by
      intro hsmall
      have helem : ∀ i : Fin s,
          T.elemWeight (.node cs) i =
            T.nodes i ^ ((ButcherTree.node cs).order - 1) *
              ((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ) := by
        intro i
        have hchild : ∀ c ∈ cs,
            (∑ j : Fin s, T.matrix i j * T.elemWeight c j) =
              T.nodes i ^ c.order / (c.density : ℝ) := by
          intro c hc
          have hcord : c.order ≤ q := hsmall c hc
          simp_rw [elemWeight_eq_aux hC c (by omega)]
          have hsum : (∑ j : Fin s, T.matrix i j *
                (T.nodes j ^ (c.order - 1) * (c.order : ℝ) / (c.density : ℝ))) =
              ((c.order : ℝ) / (c.density : ℝ)) *
                (∑ j : Fin s, T.matrix i j * T.nodes j ^ (c.order - 1)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hc_stage :=
            (ButcherTableau.hasStageOrder_iff.mp hC) i c.order c.order_pos hcord
          rw [hsum, hc_stage]
          have hc_ne : (c.order : ℝ) ≠ 0 := by have := c.order_pos; positivity
          field_simp [hc_ne]
        rw [ButcherTableau.elemWeight_node, ButcherTree.density_node, ButcherTree.order_node]
        have hprod_eq : (cs.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod =
            (cs.map fun c ↦ T.nodes i ^ c.order / (c.density : ℝ)).prod := by
          congr 1; exact List.map_congr_left hchild
        rw [hprod_eq, pow_div_density_prod]
        have htau_ne : (1 + ((cs.map ButcherTree.order).sum : ℝ)) ≠ 0 := by positivity
        push_cast at htau_ne ⊢
        simp only [Nat.add_sub_cancel_left]; field_simp [htau_ne]
      simp_rw [helem]
      have hpow_sum : ∀ i : Fin s,
          T.weights i * T.nodes i ^ m *
              (T.nodes i ^ ((ButcherTree.node cs).order - 1) *
                ((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) =
            (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
              (T.weights i * T.nodes i ^ ((m + (ButcherTree.node cs).order) - 1)) := fun i ↦ by
        have h1 : T.nodes i ^ m * T.nodes i ^ ((ButcherTree.node cs).order - 1) =
            T.nodes i ^ ((m + (ButcherTree.node cs).order) - 1) := by
          rw [← pow_add]; congr 1; have := (ButcherTree.node cs).order_pos; omega
        calc T.weights i * T.nodes i ^ m *
              (T.nodes i ^ ((ButcherTree.node cs).order - 1) *
                ((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ))
            = (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
                (T.weights i * (T.nodes i ^ m *
                  T.nodes i ^ ((ButcherTree.node cs).order - 1))) := by ring
          _ = (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
                (T.weights i * T.nodes i ^ ((m + (ButcherTree.node cs).order) - 1)) := by rw [h1]
      simp_rw [hpow_sum, ← Finset.mul_sum]
      have hm1 : 1 ≤ m + (ButcherTree.node cs).order := by
        have := (ButcherTree.node cs).order_pos; omega
      rw [(ButcherTableau.hasQuadratureOrder_iff.mp hB) (m + (ButcherTree.node cs).order) hm1 hmτ]
      have hdens_ne : ((ButcherTree.node cs).density : ℝ) ≠ 0 := by
        have := (ButcherTree.node cs).density_pos; positivity
      have hm_ne : ((m + (ButcherTree.node cs).order : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hdens_ne, hm_ne]
    by_cases hcs : ∀ c ∈ cs, c.order ≤ q
    · exact hbase hcs
    · push Not at hcs
      obtain ⟨u, hu_mem, hu_gt⟩ := hcs
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu_mem
      set rest := l₁ ++ l₂
      have hrest_small : ∀ c ∈ rest, c.order ≤ q := by
        intro c hc
        have hsum_split : ((l₁ ++ u :: l₂).map ButcherTree.order).sum =
            (l₁.map ButcherTree.order).sum + u.order + (l₂.map ButcherTree.order).sum := by
          simp [List.map_append, List.sum_append, add_assoc]
        have hlt : u.order + c.order ≤ ((l₁ ++ u :: l₂).map ButcherTree.order).sum := by
          rcases List.mem_append.mp hc with hc1 | hc2
          · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ButcherTree.order) hc1); omega
          · have := List.le_sum_of_mem (List.mem_map_of_mem (f := ButcherTree.order) hc2); omega
        have hord_node : (ButcherTree.node (l₁ ++ u :: l₂)).order ≤ p := by omega
        rw [ButcherTree.order_node] at hord_node
        omega
      have hu_ord_lt : u.order ≤ n := by
        have hlt := mem_order_le_of_mem_node (c := u) (cs := l₁ ++ u :: l₂) (by simp)
        omega
      have hrest_child : ∀ c ∈ rest,
          (∑ j : Fin s, T.matrix · j * T.elemWeight c j) =
            fun i ↦ T.nodes i ^ c.order / (c.density : ℝ) := by
        intro c hc; ext i
        simp_rw [elemWeight_eq_aux hC c (by have := hrest_small c hc; omega)]
        have hsum : (∑ j : Fin s, T.matrix i j *
              (T.nodes j ^ (c.order - 1) * (c.order : ℝ) / (c.density : ℝ))) =
            ((c.order : ℝ) / (c.density : ℝ)) *
              (∑ j : Fin s, T.matrix i j * T.nodes j ^ (c.order - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hc_stage :=
          (ButcherTableau.hasStageOrder_iff.mp hC) i c.order c.order_pos (hrest_small c hc)
        rw [hsum, hc_stage]
        have hc_ne : (c.order : ℝ) ≠ 0 := by have := c.order_pos; positivity
        field_simp [hc_ne]
      set S_rest : ℕ := (rest.map ButcherTree.order).sum
      set D_rest : ℕ := (rest.map ButcherTree.density).prod
      have hD_pos : (0 : ℝ) < (D_rest : ℝ) := by
        dsimp only [D_rest]
        exact_mod_cast List.prod_pos fun d hd ↦ by
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
          exact c.density_pos
      have hord_eq : (ButcherTree.node (l₁ ++ u :: l₂)).order = u.order + S_rest + 1 := by
        rw [ButcherTree.order_node]
        simp only [S_rest, rest, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      have hdens_eq : (ButcherTree.node (l₁ ++ u :: l₂)).density =
          (ButcherTree.node (l₁ ++ u :: l₂)).order * (u.density * D_rest) := by
        rw [ButcherTree.density_node]
        simp only [D_rest, rest, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        ring
      have helem_factor : ∀ i : Fin s,
          T.elemWeight (ButcherTree.node (l₁ ++ u :: l₂)) i =
            (T.nodes i ^ S_rest / (D_rest : ℝ)) *
              (∑ j : Fin s, T.matrix i j * T.elemWeight u j) := fun i ↦ by
        rw [ButcherTableau.elemWeight_node, List.map_append, List.map_cons, List.prod_append,
          List.prod_cons]
        have h1 : (l₁.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod *
            ((∑ j : Fin s, T.matrix i j * T.elemWeight u j) *
              (l₂.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod) =
            ((rest.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod) *
              (∑ j : Fin s, T.matrix i j * T.elemWeight u j) := by
          dsimp only [rest]; rw [List.map_append, List.prod_append]; ring
        rw [h1]
        have hrest_prod : (rest.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod =
            (rest.map fun c ↦ T.nodes i ^ c.order / (c.density : ℝ)).prod := by
          congr 1; exact List.map_congr_left fun c hc ↦ congrFun (hrest_child c hc) i
        rw [hrest_prod, pow_div_density_prod]
      set k' : ℕ := m + S_rest + 1
      have hk'_pos : 1 ≤ k' := by omega
      have hk'_le : k' ≤ r := by omega
      have hswap : (∑ i : Fin s, T.weights i * T.nodes i ^ m *
            T.elemWeight (ButcherTree.node (l₁ ++ u :: l₂)) i) =
          (D_rest : ℝ)⁻¹ * ∑ j : Fin s,
            ((∑ i : Fin s, T.weights i * T.nodes i ^ (k' - 1) * T.matrix i j) *
              T.elemWeight u j) := by
        simp_rw [helem_factor]
        calc (∑ i : Fin s, T.weights i * T.nodes i ^ m *
                ((T.nodes i ^ S_rest / (D_rest : ℝ)) *
                  (∑ j : Fin s, T.matrix i j * T.elemWeight u j)))
            = (D_rest : ℝ)⁻¹ * ∑ i : Fin s, ∑ j : Fin s,
                (T.weights i * T.nodes i ^ (k' - 1) * T.matrix i j) * T.elemWeight u j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hpow : T.nodes i ^ m * T.nodes i ^ S_rest = T.nodes i ^ (k' - 1) := by
                rw [← pow_add, show m + S_rest = k' - 1 by omega]
              calc T.weights i * T.nodes i ^ m *
                    ((T.nodes i ^ S_rest / (D_rest : ℝ)) * (T.matrix i j * T.elemWeight u j))
                  = (D_rest : ℝ)⁻¹ *
                      (T.weights i * (T.nodes i ^ m * T.nodes i ^ S_rest) *
                        T.matrix i j * T.elemWeight u j) := by ring
                _ = (D_rest : ℝ)⁻¹ *
                      (T.weights i * T.nodes i ^ (k' - 1) * T.matrix i j * T.elemWeight u j) := by
                    rw [hpow]
          _ = (D_rest : ℝ)⁻¹ * ∑ j : Fin s,
                ((∑ i : Fin s, T.weights i * T.nodes i ^ (k' - 1) * T.matrix i j) *
                  T.elemWeight u j) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      have hD_term : ∀ j : Fin s,
          (∑ i : Fin s, T.weights i * T.nodes i ^ (k' - 1) * T.matrix i j) =
            T.weights j / (k' : ℝ) * (1 - T.nodes j ^ k') := fun j ↦
        (ButcherTableau.hasAdjointOrder_iff.mp hD) j k' hk'_pos hk'_le
      rw [hswap]
      simp_rw [hD_term]
      have hsplit_sum : (∑ j : Fin s, T.weights j / (k' : ℝ) * (1 - T.nodes j ^ k') *
            T.elemWeight u j) =
          (k' : ℝ)⁻¹ *
            ((∑ j : Fin s, T.weights j * T.nodes j ^ 0 * T.elemWeight u j) -
              ∑ j : Fin s, T.weights j * T.nodes j ^ k' * T.elemWeight u j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [pow_zero, mul_one]; ring
      rw [hsplit_sum]
      have h0u := sum_weights_elemWeight_strong hB hC hD hpqr hpq2 n u hu_ord_lt 0 (by omega)
      have hku := sum_weights_elemWeight_strong hB hC hD hpqr hpq2 n u hu_ord_lt k' (by omega)
      rw [h0u, hku]
      have hu_dens_pos : (0 : ℝ) < (u.density : ℝ) := Nat.cast_pos.mpr u.density_pos
      have hk'_ne : (k' : ℝ) ≠ 0 := by positivity
      have hud_ne : (u.density : ℝ) ≠ 0 := hu_dens_pos.ne'
      have hd_ne : (D_rest : ℝ) ≠ 0 := hD_pos.ne'
      rw [hdens_eq, hord_eq]
      have hcast1 : ((0 + u.order : ℕ) : ℝ) = (u.order : ℝ) := by simp
      have hcast2 : ((k' + u.order : ℕ) : ℝ) = ((m + (u.order + S_rest + 1) : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast1, hcast2]
      have hu_ord_ne : (u.order : ℝ) ≠ 0 := by have := u.order_pos; positivity
      have hm_ne : ((m + (u.order + S_rest + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hcomb : (u.order : ℝ) / ((u.order : ℝ) * (u.density : ℝ)) -
          (u.order : ℝ) / (((m + (u.order + S_rest + 1) : ℕ) : ℝ) * (u.density : ℝ)) =
          (k' : ℝ) / (((m + (u.order + S_rest + 1) : ℕ) : ℝ) * (u.density : ℝ)) := by
        have hk_eq : (k' : ℝ) =
            ((m + (u.order + S_rest + 1) : ℕ) : ℝ) - (u.order : ℝ) := by
          push_cast [k']; ring
        rw [hk_eq]
        field_simp [hu_ord_ne, hud_ne, hm_ne]
      rw [hcomb]
      push_cast
      field_simp [hd_ne, hk'_ne, hud_ne, hm_ne]

/-- **Butcher's Fundamental Order Theorem**: any `s`-stage Runge–Kutta tableau satisfying
quadrature order `B(p)`, stage order `C(q)`, and adjoint order `D(r)` with `p ≤ q + r + 1` and
`p ≤ 2 * q + 2` has classical Butcher-tree order `p` (`T.IsOrder p`). -/
theorem isOrder_of_simplifyingAssumptions {T : ButcherTableau s} {p q r : ℕ}
    (hB : T.HasQuadratureOrder p) (hC : T.HasStageOrder q) (hD : T.HasAdjointOrder r)
    (hpqr : p ≤ q + r + 1) (hpq2 : p ≤ 2 * q + 2) : T.IsOrder p := by
  rw [ButcherTableau.isOrder_iff]
  intro τ hτ
  have h := sum_weights_elemWeight_strong hB hC hD hpqr hpq2 τ.order τ le_rfl 0 (by omega)
  simp only [pow_zero, mul_one, zero_add] at h
  rw [ButcherTableau.treeWeight_apply, h]
  have hord_ne : (τ.order : ℝ) ≠ 0 := by have := τ.order_pos; positivity
  field_simp [hord_ne]

end SimplifyingAssumptions

end ButcherTableau
