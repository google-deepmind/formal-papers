module

public import PaperLib.NumericalAnalysis.TimeIntegration.RadauRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherSeries
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaPerturbation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Butcher Superconvergence Order Theorem and Non-Autonomous Local Error Bounds

Quadrature error bounds from $B(p)$ via `Quadrature.UnitRule`, Butcher's superconvergence theorem
deducing classical tree-order `ButcherTableau.IsOrder p` from simplifying assumptions $B(p)$,
$C(q)$, and $D(r)$ with $p \le 2q + 2$ and $p \le q + r + 1$, the converse necessity of $B(p)$ for
node-consistent methods, sharp order-5 certificates for the 3-stage Radau IIA and Radau IA
methods, non-autonomous $O(|h|^{q+1})$ stage-error bounds from $C(q)$, and $O(|h|^{p+1})$ local
truncation error bounds for autonomous and non-autonomous Runge–Kutta steps of order `p`.

## Main declarations

- Quadrature order bridge and integral error:
  `ButcherTableau.toUnitRule`, `ButcherTableau.toUnitRule_def`, `ButcherTableau.toUnitRule_nodes`,
  `ButcherTableau.toUnitRule_weights`, `ButcherTableau.toUnitRule_weightNorm`,
  `ButcherTableau.hasQuadratureOrder_iff_toUnitRule`,
  `ButcherTableau.norm_integral_sub_evalInterval_le_of_hasQuadratureOrder`.
- Butcher's superconvergence theorem and 3-stage Radau order certificates:
  `ButcherTableau.elemWeight_eq_of_children_le_stageOrder`,
  `ButcherTableau.elemWeight_eq_of_le_stageOrder`,
  `ButcherTableau.sum_weights_nodes_pow_mul_elemWeight_eq`,
  `ButcherTableau.isOrder_of_quadrature_stage_adjoint`,
  `ButcherTableau.IsOrder.hasQuadratureOrder`,
  `ButcherTableau.radauIIA3Tableau_isOrder_five`,
  `ButcherTableau.not_radauIIA3Tableau_isOrder_six`,
  `ButcherTableau.radauIA3Tableau_nodes_mem_Icc`,
  `ButcherTableau.radauIA3Tableau_isOrder_five`,
  `ButcherTableau.not_radauIA3Tableau_isOrder_six`.
- Non-autonomous stage-order error bounds:
  `ButcherTableau.norm_stage_taylor_defect_le_of_hasStageOrder`,
  `ButcherTableau.norm_stage_sub_exact_le_of_hasStageOrder`.
- Local step error bounds `O(|h|^{p+1})` and Radau specializations:
  `ButcherTableau.exists_norm_stageOut_sub_flowOfLipschitz_le_of_isOrder`,
  `ButcherTableau.exists_norm_stageOutNonauto_sub_exact_le_of_isOrder`,
  `ButcherTableau.exists_norm_stageOutNonauto_sub_exact_le_of_isOrder_of_lipschitz`,
  `ButcherTableau.exists_norm_stageOutNonauto_sub_exact_le_radauIIA3`,
  `ButcherTableau.exists_norm_stageOutNonauto_sub_exact_le_radauIA3`.

## References

* Radoslaw Pytlak, Damian Suski, *Numerical procedure for optimal control of hybrid systems with
  sliding modes, Part I*, arXiv:2101.05829 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace ButcherTableau

/-! ### Quadrature Order B(p) Error via Quadrature.UnitRule -/

section QuadratureError

variable {s : ℕ}

/-- View a Butcher tableau `T` as a unit quadrature rule on `[0, 1]` with the same nodes and
weights. -/
def toUnitRule (T : ButcherTableau s) : Quadrature.UnitRule s :=
  ⟨T.nodes, T.weights⟩

/-- Definitional unfolding of `ButcherTableau.toUnitRule`. -/
lemma toUnitRule_def (T : ButcherTableau s) :
    T.toUnitRule = ⟨T.nodes, T.weights⟩ := by rfl

/-- The nodes of `T.toUnitRule` coincide with `T.nodes`. -/
@[simp, grind =]
lemma toUnitRule_nodes (T : ButcherTableau s) : T.toUnitRule.nodes = T.nodes := by rfl

/-- The weights of `T.toUnitRule` coincide with `T.weights`. -/
@[simp, grind =]
lemma toUnitRule_weights (T : ButcherTableau s) : T.toUnitRule.weights = T.weights := by rfl

/-- The quadrature weight norm of `T.toUnitRule` equals `T.weightNorm`. -/
lemma toUnitRule_weightNorm (T : ButcherTableau s) :
    T.toUnitRule.weightNorm = T.weightNorm := by
  rw [Quadrature.UnitRule.weightNorm_apply, ButcherTableau.weightNorm_def, toUnitRule_weights]

/-- For `1 ≤ p`, Butcher quadrature order `B(p)` holds if and only if `T.toUnitRule` is exact on
polynomials of degree at most `p - 1`. -/
theorem hasQuadratureOrder_iff_toUnitRule (T : ButcherTableau s) {p : ℕ} (hp : 1 ≤ p) :
    T.HasQuadratureOrder p ↔ T.toUnitRule.IsExactOfDegree (p - 1) := by
  rw [hasQuadratureOrder_iff, Quadrature.UnitRule.isExactOfDegree_iff_pow]
  refine ⟨fun hB k hk ↦ ?_, fun hQ k hk1 hkp ↦ ?_⟩
  · have hBk := hB (k + 1) (Nat.succ_pos k) (by omega)
    simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] using hBk
  · have hQk := hQ (k - 1) (by omega)
    simp only [Quadrature.UnitRule.eval_apply, toUnitRule_weights, toUnitRule_nodes,
      smul_eq_mul] at hQk
    rwa [Nat.cast_sub hk1, Nat.cast_one, sub_add_cancel] at hQk

/-- **Quadrature error bound from `B(p)`**: if `1 ≤ p`, `T.HasQuadratureOrder p`, all nodes lie in
`[0, 1]`, `0 < dt`, and `f : ℝ → E` is `C^p` on `[t₀, t₀ + dt]` with `‖f^(p)‖ ≤ B`, then the
quadrature error over `[t₀, t₀ + dt]` is at most `(1 + T.weightNorm) * B / p! * dt^(p + 1)`. -/
theorem norm_integral_sub_evalInterval_le_of_hasQuadratureOrder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ButcherTableau s) {p : ℕ} (hp : 1 ≤ p) (hB_ord : T.HasQuadratureOrder p)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    {t₀ dt B : ℝ} (hdt : 0 < dt) {f : ℝ → E}
    (hf : ContDiffOn ℝ p f (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ u ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin p f (Set.Icc t₀ (t₀ + dt)) u‖ ≤ B) :
    ‖(∫ t in t₀..(t₀ + dt), f t) -
        dt • ∑ i : Fin s, T.weights i • f (t₀ + dt * T.nodes i)‖ ≤
      (1 + T.weightNorm) * B / (p.factorial : ℝ) * dt ^ (p + 1) := by
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hpd : ((p - 1 : ℕ) : WithTop ℕ∞) + 1 = (p : WithTop ℕ∞) := by
    exact_mod_cast hd
  have hf' : ContDiffOn ℝ ((p - 1 : ℕ) + 1) f (Set.Icc t₀ (t₀ + dt)) := by
    rwa [hpd]
  have hB' : ∀ u ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (p - 1 + 1) f (Set.Icc t₀ (t₀ + dt)) u‖ ≤ B := by
    simpa only [hd] using hB
  have hQ_mem : T.toUnitRule.IsInUnitInterval :=
    (Quadrature.UnitRule.isInUnitInterval_iff T.toUnitRule).mpr hnodes
  have hQ_deg : T.toUnitRule.IsExactOfDegree (p - 1) :=
    (T.hasQuadratureOrder_iff_toUnitRule hp).mp hB_ord
  have hres := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    hQ_mem hQ_deg hdt hf' hB'
  simpa only [Quadrature.UnitRule.evalInterval_apply, toUnitRule_weights, toUnitRule_nodes,
    toUnitRule_weightNorm, hd, show p - 1 + 2 = p + 1 by omega] using hres

end QuadratureError

/-! ### Butcher's Superconvergence Theorem (B(p), C(q), D(r) -> IsOrder p) -/

section Superconvergence

open ButcherTree

variable {s : ℕ}

private lemma list_map_div_prod (x : ℝ) (cs : List ButcherTree) :
    (cs.map fun c ↦ x ^ c.order / (c.density : ℝ)).prod =
      x ^ (cs.map ButcherTree.order).sum / ((cs.map ButcherTree.density).prod : ℝ) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    rw [div_mul_div_comm, ← pow_add, ← Nat.cast_mul]

/-- If `T` satisfies stage order `C(q)` and every direct child `c ∈ cs` has order at most `q`,
then the elementary weight of `.node cs` satisfies
`T.elemWeight (.node cs) i = (|(node cs)| / γ(node cs)) * T.nodes i ^ (|(node cs)| - 1)`. -/
theorem elemWeight_eq_of_children_le_stageOrder {T : ButcherTableau s} {q : ℕ}
    (hC : T.HasStageOrder q) {cs : List ButcherTree} (hcs : ∀ c ∈ cs, c.order ≤ q)
    (i : Fin s) :
    T.elemWeight (.node cs) i =
      (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
        T.nodes i ^ ((ButcherTree.node cs).order - 1) := by
  suffices hstrong : ∀ n : ℕ, ∀ cs' : List ButcherTree,
      (ButcherTree.node cs').order = n → (∀ c ∈ cs', c.order ≤ q) →
      ∀ j : Fin s, T.elemWeight (.node cs') j =
        (((ButcherTree.node cs').order : ℝ) / ((ButcherTree.node cs').density : ℝ)) *
          T.nodes j ^ ((ButcherTree.node cs').order - 1) from
    hstrong (ButcherTree.node cs).order cs rfl hcs i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro cs' hn hcs' j
    have hsub : ∀ c ∈ cs',
        (∑ l : Fin s, T.matrix j l * T.elemWeight c l) =
          T.nodes j ^ c.order / (c.density : ℝ) := by
      intro c hc
      cases c with
      | node c_sub =>
        have hc_lt : (ButcherTree.node c_sub).order < n := by
          rw [← hn]; exact ButcherTree.order_mem_lt hc
        have h_sub_le : ∀ c' ∈ c_sub, c'.order ≤ q := fun c' hc' ↦
          (ButcherTree.order_mem_lt hc').le.trans (hcs' _ hc)
        have h_elem : ∀ l : Fin s, T.elemWeight (.node c_sub) l =
            (((ButcherTree.node c_sub).order : ℝ) / ((ButcherTree.node c_sub).density : ℝ)) *
              T.nodes l ^ ((ButcherTree.node c_sub).order - 1) :=
          ih (ButcherTree.node c_sub).order hc_lt c_sub rfl h_sub_le
        simp_rw [h_elem]
        have hCq := hC j (ButcherTree.node c_sub).order (ButcherTree.order_pos _) (hcs' _ hc)
        have hord_ne : ((ButcherTree.node c_sub).order : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ButcherTree.order_pos (.node c_sub); omega)
        calc (∑ l : Fin s, T.matrix j l *
                (((ButcherTree.node c_sub).order : ℝ) /
                    ((ButcherTree.node c_sub).density : ℝ) *
                  T.nodes l ^ ((ButcherTree.node c_sub).order - 1)))
            = ((ButcherTree.node c_sub).order : ℝ) / ((ButcherTree.node c_sub).density : ℝ) *
                ∑ l : Fin s, T.matrix j l * T.nodes l ^ ((ButcherTree.node c_sub).order - 1) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ((ButcherTree.node c_sub).order : ℝ) / ((ButcherTree.node c_sub).density : ℝ) *
                (T.nodes j ^ (ButcherTree.node c_sub).order /
                  ((ButcherTree.node c_sub).order : ℝ)) := by rw [hCq]
          _ = T.nodes j ^ (ButcherTree.node c_sub).order /
                ((ButcherTree.node c_sub).density : ℝ) := by
              field_simp [hord_ne]
    rw [elemWeight_node]
    have hmap : cs'.map (fun c ↦ ∑ l : Fin s, T.matrix j l * T.elemWeight c l) =
        cs'.map (fun c ↦ T.nodes j ^ c.order / (c.density : ℝ)) :=
      List.map_congr_left hsub
    rw [hmap, list_map_div_prod]
    have hord_eq : (ButcherTree.node cs').order - 1 = (cs'.map ButcherTree.order).sum := by
      rw [ButcherTree.order_node]; omega
    have hord_ne : ((ButcherTree.node cs').order : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := ButcherTree.order_pos (.node cs'); omega)
    have hdens_ne : ((cs'.map ButcherTree.density).prod : ℝ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact List.prod_ne_zero fun h0 ↦ by
        rcases List.mem_map.mp h0 with ⟨c, _, hc0⟩
        have := ButcherTree.density_pos c; omega
    rw [hord_eq, ButcherTree.density_node, Nat.cast_mul]
    field_simp [hord_ne, hdens_ne]

/-- Under stage order `C(q)`, every Butcher tree `τ` of order at most `q + 1` has elementary
weight `(τ.order / τ.density) * T.nodes i ^ (τ.order - 1)`. -/
theorem elemWeight_eq_of_le_stageOrder {T : ButcherTableau s} {q : ℕ}
    (hC : T.HasStageOrder q) {τ : ButcherTree} (hτ : τ.order ≤ q + 1) (i : Fin s) :
    T.elemWeight τ i = ((τ.order : ℝ) / (τ.density : ℝ)) * T.nodes i ^ (τ.order - 1) := by
  cases τ with
  | node cs =>
    refine elemWeight_eq_of_children_le_stageOrder hC (fun c hc ↦ ?_) i
    have := ButcherTree.order_mem_lt hc
    omega

/-- **Butcher's inductive superconvergence identity** (Hairer–Nørsett–Wanner, Theorem 7.4):
if `T` satisfies `B(p)`, `C(q)`, and `D(r)` with `p ≤ 2 * q + 2` and `p ≤ q + r + 1`, then for
every `m : ℕ` and Butcher tree `τ` with `m + τ.order ≤ p`,
`∑ i, T.weights i * T.nodes i ^ m * T.elemWeight τ i = τ.order / (τ.density * (m + τ.order))`. -/
theorem sum_weights_nodes_pow_mul_elemWeight_eq (T : ButcherTableau s) {p q r : ℕ}
    (hB : T.HasQuadratureOrder p) (hC : T.HasStageOrder q) (hD : T.HasAdjointOrder r)
    (hpq : p ≤ 2 * q + 2) (hpqr : p ≤ q + r + 1)
    (m : ℕ) (τ : ButcherTree) (hmt : m + τ.order ≤ p) :
    (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight τ i) =
      (τ.order : ℝ) / ((τ.density : ℝ) * ((m + τ.order : ℕ) : ℝ)) := by
  suffices hstrong : ∀ n : ℕ, ∀ m : ℕ, ∀ τ : ButcherTree, τ.order = n → m + τ.order ≤ p →
      (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight τ i) =
        (τ.order : ℝ) / ((τ.density : ℝ) * ((m + τ.order : ℕ) : ℝ)) from
    hstrong τ.order m τ rfl hmt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m τ hn hmt
    cases τ with
    | node cs =>
      by_cases hcs : ∀ c ∈ cs, c.order ≤ q
      · have hτ_pos := ButcherTree.order_pos (.node cs)
        have hBm := hB (m + (ButcherTree.node cs).order) (by omega) hmt
        have hm_pow : ∀ i : Fin s,
            T.nodes i ^ m * T.nodes i ^ ((ButcherTree.node cs).order - 1) =
              T.nodes i ^ (m + (ButcherTree.node cs).order - 1) := fun i ↦ by
          rw [← pow_add]; congr 1; omega
        calc (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight (.node cs) i)
            = ∑ i : Fin s, T.weights i * T.nodes i ^ m *
                ((((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
                  T.nodes i ^ ((ButcherTree.node cs).order - 1)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [elemWeight_eq_of_children_le_stageOrder hC hcs i]
          _ = (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
                ∑ i : Fin s, T.weights i *
                  T.nodes i ^ (m + (ButcherTree.node cs).order - 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hm_pow i]; ring
          _ = (((ButcherTree.node cs).order : ℝ) / ((ButcherTree.node cs).density : ℝ)) *
                ((m + (ButcherTree.node cs).order : ℕ) : ℝ)⁻¹ := by rw [hBm]
          _ = ((ButcherTree.node cs).order : ℝ) /
                (((ButcherTree.node cs).density : ℝ) *
                  ((m + (ButcherTree.node cs).order : ℕ) : ℝ)) := by ring
      · push Not at hcs
        obtain ⟨c₀, hc₀_mem, hc₀_gt⟩ := hcs
        let cs' := cs.erase c₀
        let u := ButcherTree.node cs'
        have hperm : cs.Perm (c₀ :: cs') := List.perm_cons_erase hc₀_mem
        have hord_sum : (cs.map ButcherTree.order).sum =
            c₀.order + (cs'.map ButcherTree.order).sum := by
          simpa using (hperm.map ButcherTree.order).sum_eq
        have hdens_prod : (cs.map ButcherTree.density).prod =
            c₀.density * (cs'.map ButcherTree.density).prod := by
          simpa using (hperm.map ButcherTree.density).prod_eq
        have hord_eq : (ButcherTree.node cs).order = u.order + c₀.order := by
          simp only [u, ButcherTree.order_node, hord_sum]; omega
        have hdens_eq : (ButcherTree.node cs).density * u.order =
            (ButcherTree.node cs).order * u.density * c₀.density := by
          simp only [u, ButcherTree.density_node, hdens_prod]; ring
        have hcs'_le : ∀ c ∈ cs', c.order ≤ q := fun c hc ↦ by
          have hc_le_sum : c.order ≤ (cs'.map ButcherTree.order).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hc)
          have hu_ord : u.order = 1 + (cs'.map ButcherTree.order).sum :=
            ButcherTree.order_node cs'
          omega
        have hu_pos : 1 ≤ u.order := ButcherTree.order_pos u
        have hc₀_lt : c₀.order < n := by
          rw [← hn]; exact ButcherTree.order_mem_lt hc₀_mem
        have h_elem : ∀ i : Fin s, T.elemWeight (.node cs) i =
            ((u.order : ℝ) / (u.density : ℝ)) * T.nodes i ^ (u.order - 1) *
              ∑ j : Fin s, T.matrix i j * T.elemWeight c₀ j := fun i ↦ by
          rw [elemWeight_node,
            (hperm.map fun c ↦ ∑ j : Fin s, T.matrix i j * T.elemWeight c j).prod_eq,
            List.map_cons, List.prod_cons, ← elemWeight_node T cs' i,
            elemWeight_eq_of_children_le_stageOrder hC hcs'_le i]
          ring
        have hIH_zero := ih c₀.order hc₀_lt 0 c₀ rfl (by omega)
        have hIH_m := ih c₀.order hc₀_lt (m + u.order) c₀ rfl (by omega)
        have hc₀_ord_ne : (c₀.order : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ButcherTree.order_pos c₀; omega)
        have hIH_zero' :
            (∑ j : Fin s, T.weights j * T.elemWeight c₀ j) = 1 / (c₀.density : ℝ) := by
          have := hIH_zero
          simp only [pow_zero, mul_one, zero_add] at this
          rw [this, mul_comm (c₀.density : ℝ), div_mul_eq_div_div, div_self hc₀_ord_ne]
        have hsum_swap :
            (∑ i : Fin s, T.weights i * T.nodes i ^ m * T.elemWeight (.node cs) i) =
              ((u.order : ℝ) / (u.density : ℝ)) *
                ∑ j : Fin s,
                  (∑ i : Fin s, T.weights i * T.nodes i ^ (m + u.order - 1) * T.matrix i j) *
                    T.elemWeight c₀ j := by
          simp_rw [h_elem]
          have h1 : ∀ i : Fin s,
              T.weights i * T.nodes i ^ m *
                  (((u.order : ℝ) / (u.density : ℝ)) * T.nodes i ^ (u.order - 1) *
                    ∑ j : Fin s, T.matrix i j * T.elemWeight c₀ j) =
                ((u.order : ℝ) / (u.density : ℝ)) *
                  ∑ j : Fin s,
                    (T.weights i * T.nodes i ^ (m + u.order - 1) * T.matrix i j) *
                      T.elemWeight c₀ j := fun i ↦ by
            have hpow : T.nodes i ^ m * T.nodes i ^ (u.order - 1) =
                T.nodes i ^ (m + u.order - 1) := by
              rw [← pow_add]; congr 1; omega
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            calc T.weights i * T.nodes i ^ m *
                  (((u.order : ℝ) / (u.density : ℝ)) * T.nodes i ^ (u.order - 1) *
                    (T.matrix i j * T.elemWeight c₀ j))
                = ((u.order : ℝ) / (u.density : ℝ)) *
                    (T.weights i * (T.nodes i ^ m * T.nodes i ^ (u.order - 1)) *
                      T.matrix i j * T.elemWeight c₀ j) := by ring
              _ = ((u.order : ℝ) / (u.density : ℝ)) *
                    (T.weights i * T.nodes i ^ (m + u.order - 1) * T.matrix i j *
                      T.elemWeight c₀ j) := by rw [hpow]
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
        have hDr : ∀ j : Fin s,
            (∑ i : Fin s, T.weights i * T.nodes i ^ (m + u.order - 1) * T.matrix i j) =
              T.weights j / ((m + u.order : ℕ) : ℝ) * (1 - T.nodes j ^ (m + u.order)) :=
          fun j ↦ hD j (m + u.order) (by omega) (by omega)
        have hsum_j :
            (∑ j : Fin s,
                (∑ i : Fin s, T.weights i * T.nodes i ^ (m + u.order - 1) * T.matrix i j) *
                  T.elemWeight c₀ j) =
              ((m + u.order : ℕ) : ℝ)⁻¹ *
                ((∑ j : Fin s, T.weights j * T.elemWeight c₀ j) -
                  (∑ j : Fin s,
                    T.weights j * T.nodes j ^ (m + u.order) * T.elemWeight c₀ j)) := by
          simp_rw [hDr]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum_swap, hsum_j, hIH_zero', hIH_m]
        have hmu_eq : m + u.order + c₀.order = m + (ButcherTree.node cs).order := by omega
        rw [hmu_eq]
        have hu_ord_ne : (u.order : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := hu_pos; omega)
        have hu_dens_ne : (u.density : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ButcherTree.density_pos u; omega)
        have hc₀_dens_ne : (c₀.density : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ButcherTree.density_pos c₀; omega)
        have hτ_dens_ne : ((ButcherTree.node cs).density : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := ButcherTree.density_pos (.node cs); omega)
        have hmu_ne : ((m + u.order : ℕ) : ℝ) ≠ 0 := by
          rw [Nat.cast_ne_zero]; omega
        have hmτ_ne : ((m + (ButcherTree.node cs).order : ℕ) : ℝ) ≠ 0 := by
          rw [Nat.cast_ne_zero]; have := ButcherTree.order_pos (.node cs); omega
        have hdens_cast :
            ((ButcherTree.node cs).density : ℝ) * (u.order : ℝ) =
              ((ButcherTree.node cs).order : ℝ) * (u.density : ℝ) * (c₀.density : ℝ) := by
          exact_mod_cast hdens_eq
        have hc₀_cast :
            ((m + (ButcherTree.node cs).order : ℕ) : ℝ) - (c₀.order : ℝ) =
              ((m + u.order : ℕ) : ℝ) := by
          have : m + (ButcherTree.node cs).order = m + u.order + c₀.order := by omega
          rw [this, Nat.cast_add]; ring
        field_simp [hu_ord_ne, hu_dens_ne, hc₀_dens_ne, hτ_dens_ne, hmu_ne, hmτ_ne]
        calc (u.order : ℝ) *
              (((m + (ButcherTree.node cs).order : ℕ) : ℝ) - (c₀.order : ℝ)) *
              ((ButcherTree.node cs).density : ℝ)
            = ((m + u.order : ℕ) : ℝ) *
                (((ButcherTree.node cs).density : ℝ) * (u.order : ℝ)) := by
              rw [hc₀_cast]; ring
          _ = ((m + u.order : ℕ) : ℝ) *
                (((ButcherTree.node cs).order : ℝ) * (u.density : ℝ) * (c₀.density : ℝ)) := by
              rw [hdens_cast]
          _ = (u.density : ℝ) * ((m + u.order : ℕ) : ℝ) * (c₀.density : ℝ) *
                ((ButcherTree.node cs).order : ℝ) := by ring

/-- **Butcher's Superconvergence Theorem**: if a tableau `T` satisfies `B(p)`, `C(q)`, and `D(r)`
with `p ≤ 2 * q + 2` and `p ≤ q + r + 1`, then `T.IsOrder p`. -/
theorem isOrder_of_quadrature_stage_adjoint (T : ButcherTableau s) {p q r : ℕ}
    (hB : T.HasQuadratureOrder p) (hC : T.HasStageOrder q) (hD : T.HasAdjointOrder r)
    (hpq : p ≤ 2 * q + 2) (hpqr : p ≤ q + r + 1) :
    T.IsOrder p := by
  rw [isOrder_iff]
  intro τ hτ
  have h := T.sum_weights_nodes_pow_mul_elemWeight_eq hB hC hD hpq hpqr 0 τ (by simpa using hτ)
  rw [treeWeight_apply]
  have hτ0 : (τ.order : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ButcherTree.order_pos τ; omega)
  simp only [pow_zero, mul_one, zero_add] at h
  rw [h, mul_comm (τ.density : ℝ), div_mul_eq_div_div, div_self hτ0]

/-- For any node-consistent Butcher tableau, classical order `IsOrder p` implies quadrature order
`B(p)` (tested on bushy trees). -/
theorem IsOrder.hasQuadratureOrder {T : ButcherTableau s} (hnc : T.IsNodeConsistent)
    {p : ℕ} (hord : T.IsOrder p) : T.HasQuadratureOrder p := by
  rw [hasQuadratureOrder_iff]
  intro k hk1 hkp
  let τ : ButcherTree := .node (List.replicate (k - 1) ButcherTree.leaf)
  have hτ_ord : τ.order = k := by
    simp only [τ, ButcherTree.order_node, List.map_replicate, ButcherTree.order_leaf,
      List.sum_replicate, smul_eq_mul, mul_one]
    omega
  have hτ_dens : τ.density = k := by
    have hτ_ord' :
        (ButcherTree.node (List.replicate (k - 1) ButcherTree.leaf)).order = k := hτ_ord
    simp only [τ, ButcherTree.density_node, hτ_ord', List.map_replicate,
      ButcherTree.density_leaf, List.prod_replicate, one_pow, mul_one]
  have hτ_elem : ∀ i : Fin s, T.elemWeight τ i = T.nodes i ^ (k - 1) := fun i ↦ by
    simp only [τ, elemWeight_node, List.map_replicate, elemWeight_leaf, mul_one,
      ← isNodeConsistent_iff.mp hnc i, List.prod_replicate]
  have htw := hord.treeWeight_eq (τ := τ) (by rw [hτ_ord]; exact hkp)
  rw [treeWeight_apply, hτ_dens, one_div] at htw
  simpa only [hτ_elem] using htw

/-- The 3-stage Radau IIA tableau has classical Butcher-tree order `5`. -/
theorem radauIIA3Tableau_isOrder_five : radauIIA3Tableau.IsOrder 5 :=
  radauIIA3Tableau.isOrder_of_quadrature_stage_adjoint
    radauIIA3Tableau_hasQuadratureOrder_five
    radauIIA3Tableau_hasStageOrder_three
    radauIIA3Tableau_hasAdjointOrder_two
    (by omega) (by omega)

/-- Sharpness of order 5: `radauIIA3Tableau` does not have classical order `6`. -/
theorem not_radauIIA3Tableau_isOrder_six : ¬ radauIIA3Tableau.IsOrder 6 := fun h ↦
  not_radauIIA3Tableau_hasQuadratureOrder_six
    (h.hasQuadratureOrder radauIIA3Tableau_isNodeConsistent)

/-- Every node of `radauIA3Tableau` lies in `[0, 1]`. -/
theorem radauIA3Tableau_nodes_mem_Icc (i : Fin 3) :
    radauIA3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [radauIA3Tableau_def, adjointTableau_nodes_apply]
  have hi := radauIIA3Tableau_nodes_mem_Icc i
  exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

/-- The 3-stage Radau IA tableau has classical Butcher-tree order `5`. -/
theorem radauIA3Tableau_isOrder_five : radauIA3Tableau.IsOrder 5 :=
  radauIA3Tableau.isOrder_of_quadrature_stage_adjoint
    radauIA3Tableau_hasQuadratureOrder_five
    radauIA3Tableau_hasStageOrder_two
    radauIA3Tableau_hasAdjointOrder_three
    (by omega) (by omega)

/-- Sharpness of order 5: `radauIA3Tableau` does not have classical order `6`. -/
theorem not_radauIA3Tableau_isOrder_six : ¬ radauIA3Tableau.IsOrder 6 := fun h ↦
  not_radauIA3Tableau_hasQuadratureOrder_six
    (h.hasQuadratureOrder radauIA3Tableau_isNodeConsistent)

end Superconvergence

/-! ### Non-Autonomous Stage-Order Error Bounds (C(q) -> O(|h|^{q+1})) -/

section StageOrderError

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem iteratedDerivWithin_clm_comp {a b : ℝ} (hab : a < b) (ψ : StrongDual ℝ E)
    {k : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ k f (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun u ↦ ψ (f u)) (Set.Icc a b) t =
      ψ (iteratedDerivWithin k f (Set.Icc a b) t) := by
  have h := ψ.iteratedFDerivWithin_comp_left (hf t ht) (uniqueDiffOn_Icc hab) ht le_rfl
  change (iteratedFDerivWithin ℝ k (ψ ∘ f) (Set.Icc a b) t) (fun _ ↦ 1) =
    ψ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) t) (fun _ ↦ 1))
  rw [h]; rfl

private theorem norm_sub_taylorWithinEval_abs_le {d : ℕ} {a b B : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContDiffOn ℝ (d + 1) f (Set.Icc a b))
    (hB : ∀ u ∈ Set.Icc a b, ‖iteratedDerivWithin (d + 1) f (Set.Icc a b) u‖ ≤ B)
    {t₀ x : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖ ≤
      B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
  rcases eq_or_ne x t₀ with rfl | hxt
  · simp [taylorWithinEval_self]
  · obtain ⟨ψ, hψ_norm, hψ_eq⟩ :=
      exists_dual_vector'' ℝ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)
    have hψ_cd : ContDiffOn ℝ (d + 1) (fun t ↦ ψ (f t)) (Set.Icc a b) :=
      ψ.contDiff.comp_contDiffOn hf
    have hsub : Set.uIcc t₀ x ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ hx
    have hderiv_sub : ∀ k ≤ d + 1, ∀ u ∈ Set.uIcc t₀ x,
        iteratedDerivWithin k (fun t ↦ ψ (f t)) (Set.uIcc t₀ x) u =
          iteratedDerivWithin k (fun t ↦ ψ (f t)) (Set.Icc a b) u := fun k hk u hu ↦
      congrArg (fun m ↦ m (fun _ ↦ 1))
        (iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc hxt.symm) (uniqueDiffOn_Icc hab)
          (hψ_cd.of_le (by exact_mod_cast hk)) hu)
    have hψ_taylor : ψ (taylorWithinEval f d (Set.Icc a b) t₀ x) =
        taylorWithinEval (fun t ↦ ψ (f t)) d (Set.uIcc t₀ x) t₀ x := by
      rw [taylor_within_apply, taylor_within_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ d)
      rw [map_smul, smul_eq_mul, smul_eq_mul,
        hderiv_sub k hkd t₀ Set.left_mem_uIcc,
        iteratedDerivWithin_clm_comp hab ψ (hf.of_le (by exact_mod_cast hkd)) ht₀]
    have hψ_cd_u : ContDiffOn ℝ (d + 1) (fun t ↦ ψ (f t)) (Set.uIcc t₀ x) := hψ_cd.mono hsub
    obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange hxt.symm hψ_cd_u.of_succ
      ((hψ_cd_u.differentiableOn_iteratedDerivWithin (mod_cast Nat.lt_succ_self d)
        (uniqueDiffOn_uIcc hxt.symm)).mono Set.Ioo_subset_Icc_self)
    have hc_u : c ∈ Set.uIcc t₀ x := Set.Ioo_subset_Icc_self hc_mem
    have hc_bound : |iteratedDerivWithin (d + 1) (fun t ↦ ψ (f t)) (Set.uIcc t₀ x) c| ≤ B := by
      rw [hderiv_sub (d + 1) le_rfl c hc_u,
        iteratedDerivWithin_clm_comp hab ψ hf (hsub hc_u), ← Real.norm_eq_abs]
      exact (ψ.le_opNorm _).trans
        ((mul_le_mul hψ_norm (hB c (hsub hc_u)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    calc ‖f x - taylorWithinEval f d (Set.Icc a b) t₀ x‖
        = |ψ (f x - taylorWithinEval f d (Set.Icc a b) t₀ x)| := by
            rw [hψ_eq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg _)]
      _ = |ψ (f x) - taylorWithinEval (fun t ↦ ψ (f t)) d (Set.uIcc t₀ x) t₀ x| := by
            rw [map_sub, hψ_taylor]
      _ = |iteratedDerivWithin (d + 1) (fun t ↦ ψ (f t)) (Set.uIcc t₀ x) c| /
            ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by
            rw [hc_eq, abs_div, abs_mul, abs_of_pos hfac_pos, abs_pow, mul_div_right_comm]
      _ ≤ B / ((d + 1).factorial : ℝ) * |x - t₀| ^ (d + 1) := by gcongr

/-- **Non-autonomous stage-order defect bound** (Hairer–Nørsett–Wanner, Lemma 7.5):
if `1 ≤ q`, `T.HasStageOrder q`, and `y` is `C^{q+1}` on `[a, b]` with `‖y^{(q+1)}‖ ≤ M`,
then the defect when substituting the exact solution `y` into the Runge–Kutta stage equations
at `(t₀, h)` is bounded by
`M * cMax ^ q * (cMax / (q + 1)! + T.rowSumNorm / q!) * |h| ^ (q + 1)`. -/
theorem norm_stage_taylor_defect_le_of_hasStageOrder (T : ButcherTableau s) {q : ℕ} (hq : 1 ≤ q)
    (hC : T.HasStageOrder q) {a b t₀ h cMax M : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hnodes_mem : ∀ j : Fin s, t₀ + h * T.nodes j ∈ Set.Icc a b) (hcMax : 0 ≤ cMax)
    (hc : ∀ j : Fin s, |T.nodes j| ≤ cMax) {y : ℝ → E}
    (hy : ContDiffOn ℝ (q + 1) y (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖iteratedDerivWithin (q + 1) y (Set.Icc a b) u‖ ≤ M) (i : Fin s) :
    ‖y (t₀ + h * T.nodes i) - (y t₀ + h • ∑ j : Fin s,
        T.matrix i j • iteratedDerivWithin 1 y (Set.Icc a b) (t₀ + h * T.nodes j))‖ ≤
      M * cMax ^ q * (cMax / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) *
        |h| ^ (q + 1) := by
  let S := Set.Icc a b
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hab
  let y' : ℝ → E := derivWithin y S
  have hy'_eq : iteratedDerivWithin 1 y S = y' := iteratedDerivWithin_one
  have hy'_deriv : ∀ (k : ℕ), ∀ u ∈ S,
      iteratedDerivWithin k y' S u = iteratedDerivWithin (k + 1) y S u := fun k u _ ↦ by
    rw [iteratedDerivWithin_succ']
  have hq_cast : ((q - 1 : ℕ) : WithTop ℕ∞) + 1 = (q : WithTop ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel hq
  have hy'_cd : ContDiffOn ℝ ((q - 1 : ℕ) + 1) y' S := by
    rw [hq_cast]
    exact hy.derivWithin hu le_rfl
  have hMy' : ∀ u ∈ S, ‖iteratedDerivWithin ((q - 1 : ℕ) + 1) y' S u‖ ≤ M := fun u hu_mem ↦ by
    have hqd : q - 1 + 1 = q := Nat.sub_add_cancel hq
    rw [hqd, hy'_deriv q u hu_mem]
    exact hM u hu_mem
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀)
  let P : ℝ → E := fun x ↦ taylorWithinEval y q S t₀ x
  let Q : ℝ → E := fun x ↦ taylorWithinEval y' (q - 1) S t₀ x
  have hPQ_cancel : P (t₀ + h * T.nodes i) =
      y t₀ + h • ∑ j : Fin s, T.matrix i j • Q (t₀ + h * T.nodes j) := by
    have hP_eq : P (t₀ + h * T.nodes i) = y t₀ + ∑ k ∈ Finset.range q,
        (((k + 1).factorial : ℝ)⁻¹ * (h * T.nodes i) ^ (k + 1)) •
          iteratedDerivWithin (k + 1) y S t₀ := by
      dsimp only [P]
      rw [taylor_within_apply, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
        iteratedDerivWithin_zero, one_smul, add_sub_cancel_left]
      rw [add_comm]
    have hQ_eq : ∀ j : Fin s, Q (t₀ + h * T.nodes j) = ∑ k ∈ Finset.range q,
        ((k.factorial : ℝ)⁻¹ * (h * T.nodes j) ^ k) •
          iteratedDerivWithin (k + 1) y S t₀ := fun j ↦ by
      dsimp only [Q]
      rw [taylor_within_apply, Nat.sub_add_cancel hq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hy'_deriv k t₀ ht₀, add_sub_cancel_left]
    rw [hP_eq]
    congr 1
    simp_rw [hQ_eq, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < q := Finset.mem_range.mp hk
    have hC_k := hC i (k + 1) (by omega) hk_lt
    simp only [add_tsub_cancel_right] at hC_k
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hsum_coef :
        (∑ j : Fin s, h • T.matrix i j • ((k.factorial : ℝ)⁻¹ * (h * T.nodes j) ^ k) •
            iteratedDerivWithin (k + 1) y S t₀) =
          (((k + 1).factorial : ℝ)⁻¹ * (h * T.nodes i) ^ (k + 1)) •
            iteratedDerivWithin (k + 1) y S t₀ := by
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      calc (∑ j : Fin s, h * (T.matrix i j * ((k.factorial : ℝ)⁻¹ * (h * T.nodes j) ^ k)))
          = h ^ (k + 1) * (k.factorial : ℝ)⁻¹ *
              ∑ j : Fin s, T.matrix i j * T.nodes j ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [mul_pow, pow_succ]
            ring
        _ = h ^ (k + 1) * (k.factorial : ℝ)⁻¹ * (T.nodes i ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
            rw [hC_k]
        _ = ((k + 1).factorial : ℝ)⁻¹ * (h * T.nodes i) ^ (k + 1) := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_inv_rev]
            ring
    exact hsum_coef.symm
  have hsplit : y (t₀ + h * T.nodes i) - (y t₀ + h • ∑ j : Fin s,
        T.matrix i j • iteratedDerivWithin 1 y S (t₀ + h * T.nodes j)) =
      (y (t₀ + h * T.nodes i) - P (t₀ + h * T.nodes i)) -
        h • ∑ j : Fin s, T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j)) := by
    rw [hy'_eq, hPQ_cancel]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  have hP_bd : ‖y (t₀ + h * T.nodes i) - P (t₀ + h * T.nodes i)‖ ≤
      M * cMax ^ (q + 1) / ((q + 1).factorial : ℝ) * |h| ^ (q + 1) := by
    have hrem := norm_sub_taylorWithinEval_abs_le hab hy hM ht₀ (hnodes_mem i)
    simp only [add_sub_cancel_left, abs_mul] at hrem
    calc ‖y (t₀ + h * T.nodes i) - P (t₀ + h * T.nodes i)‖
        ≤ M / ((q + 1).factorial : ℝ) * (|h| * |T.nodes i|) ^ (q + 1) := hrem
      _ ≤ M / ((q + 1).factorial : ℝ) * (|h| * cMax) ^ (q + 1) := by gcongr; exact hc i
      _ = M * cMax ^ (q + 1) / ((q + 1).factorial : ℝ) * |h| ^ (q + 1) := by ring
  have hQ_bd : ∀ j : Fin s, ‖y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j)‖ ≤
      M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q := fun j ↦ by
    have hrem := norm_sub_taylorWithinEval_abs_le hab hy'_cd hMy' ht₀ (hnodes_mem j)
    have hqd : (q - 1) + 1 = q := Nat.sub_add_cancel hq
    simp only [hqd, add_sub_cancel_left, abs_mul] at hrem
    calc ‖y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j)‖
        ≤ M / (q.factorial : ℝ) * (|h| * |T.nodes j|) ^ q := hrem
      _ ≤ M / (q.factorial : ℝ) * (|h| * cMax) ^ q := by gcongr; exact hc j
      _ = M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q := by ring
  have hsum_bd :
      ‖h • ∑ j : Fin s, T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j))‖ ≤
        M * cMax ^ q * T.rowSumNorm / (q.factorial : ℝ) * |h| ^ (q + 1) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinner :
        ‖∑ j : Fin s, T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j))‖ ≤
          T.rowSumNorm * (M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q) :=
      (norm_sum_le _ _).trans (by
        simp_rw [norm_smul, Real.norm_eq_abs]
        calc ∑ j : Fin s, |T.matrix i j| * ‖y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j)‖
            ≤ ∑ j : Fin s, |T.matrix i j| * (M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hQ_bd j) (abs_nonneg _)
          _ ≤ T.rowSumNorm * (M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q) := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity))
    calc |h| * ‖∑ j : Fin s,
            T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j))‖
        ≤ |h| * (T.rowSumNorm * (M * cMax ^ q / (q.factorial : ℝ) * |h| ^ q)) :=
          mul_le_mul_of_nonneg_left hinner (abs_nonneg h)
      _ = M * cMax ^ q * T.rowSumNorm / (q.factorial : ℝ) * |h| ^ (q + 1) := by
          rw [pow_succ']; ring
  calc ‖y (t₀ + h * T.nodes i) - (y t₀ + h • ∑ j : Fin s,
          T.matrix i j • iteratedDerivWithin 1 y S (t₀ + h * T.nodes j))‖
      = ‖(y (t₀ + h * T.nodes i) - P (t₀ + h * T.nodes i)) -
          h • ∑ j : Fin s,
            T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j))‖ := by
          rw [hsplit]
    _ ≤ ‖y (t₀ + h * T.nodes i) - P (t₀ + h * T.nodes i)‖ +
          ‖h • ∑ j : Fin s,
            T.matrix i j • (y' (t₀ + h * T.nodes j) - Q (t₀ + h * T.nodes j))‖ :=
          norm_sub_le _ _
    _ ≤ M * cMax ^ (q + 1) / ((q + 1).factorial : ℝ) * |h| ^ (q + 1) +
          M * cMax ^ q * T.rowSumNorm / (q.factorial : ℝ) * |h| ^ (q + 1) :=
          add_le_add hP_bd hsum_bd
    _ = M * cMax ^ q * (cMax / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) *
          |h| ^ (q + 1) := by
          rw [pow_succ cMax q]; ring

/-- **Non-autonomous stage-order error bound** (Hairer–Nørsett–Wanner, Lemma 7.5):
under stage order `C(q)` (`1 ≤ q`) and stage-time Lipschitz contraction
`|h| * T.rowSumNorm * L ≤ θ < 1`, every stage solution `Y` of `y' = f(t, y)` satisfies
`‖Y i - y (t₀ + h * c_i)‖ ≤
  (1 - θ)⁻¹ * M * cMax ^ q * (cMax / (q+1)! + T.rowSumNorm / q!) * |h| ^ (q+1)`. -/
theorem norm_stage_sub_exact_le_of_hasStageOrder (T : ButcherTableau s) {q : ℕ} (hq : 1 ≤ q)
    (hC : T.HasStageOrder q) {f : ℝ → E → E} {y : ℝ → E} {a b t₀ h L θ cMax M : ℝ}
    (hab : a < b) (ht₀ : t₀ ∈ Set.Icc a b)
    (hnodes_mem : ∀ j : Fin s, t₀ + h * T.nodes j ∈ Set.Icc a b)
    (hcMax : 0 ≤ cMax) (hc : ∀ j : Fin s, |T.nodes j| ≤ cMax)
    (hy : ContDiffOn ℝ (q + 1) y (Set.Icc a b))
    (hM : ∀ u ∈ Set.Icc a b, ‖iteratedDerivWithin (q + 1) y (Set.Icc a b) u‖ ≤ M)
    (hy_ode : ∀ j : Fin s,
      HasDerivWithinAt y (f (t₀ + h * T.nodes j) (y (t₀ + h * T.nodes j)))
        (Set.Icc a b) (t₀ + h * T.nodes j))
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    {Y : Fin s → E} (hY : T.IsStageSolutionNonauto f t₀ h (y t₀) Y) (i : Fin s) :
    ‖Y i - y (t₀ + h * T.nodes i)‖ ≤
      (1 - θ)⁻¹ * (M * cMax ^ q *
          (cMax / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) *
        |h| ^ (q + 1)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t₀ ht₀)
  let Y_ex : Fin s → E := fun j ↦ y (t₀ + h * T.nodes j)
  let δ : Fin s → E := fun j ↦
    Y_ex j - (y t₀ + h • ∑ k : Fin s, T.matrix j k • f (t₀ + h * T.nodes k) (Y_ex k))
  let Δ : ℝ := M * cMax ^ q *
    (cMax / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) * |h| ^ (q + 1)
  have hΔ : 0 ≤ Δ := by
    have := T.rowSumNorm_nonneg
    positivity
  have hderiv : ∀ k : Fin s,
      iteratedDerivWithin 1 y (Set.Icc a b) (t₀ + h * T.nodes k) =
        f (t₀ + h * T.nodes k) (y (t₀ + h * T.nodes k)) := fun k ↦ by
    rw [iteratedDerivWithin_one]
    exact (hy_ode k).derivWithin (uniqueDiffOn_Icc hab _ (hnodes_mem k))
  have hδ : ∀ j : Fin s, ‖δ j‖ ≤ Δ := fun j ↦ by
    have hd := T.norm_stage_taylor_defect_le_of_hasStageOrder hq hC hab ht₀ hnodes_mem hcMax hc
      hy hM j
    simpa only [δ, Y_ex, hderiv] using hd
  have hpert : ∀ j : Fin s,
      Y_ex j = y t₀ + h • ∑ k : Fin s, T.matrix j k • f (t₀ + h * T.nodes k) (Y_ex k) + δ j :=
    fun j ↦ by dsimp only [δ]; abel
  rw [norm_sub_rev]
  exact T.norm_stage_apply_sub_of_perturbed_le hf hL hθ0 hθ1 hh hΔ hY hpert hδ i

end StageOrderError

/-! ### Local Step Error O(|h|^{p+1}) (Autonomous and Non-Autonomous) -/

section LocalStepError

variable {s : ℕ}

/-- **Autonomous local step error bound `O(|h|^{p+1})`**: for any tableau `T` with `T.IsOrder p`
and any globally Lipschitz `C^{p+1}` autonomous field `f : E → E` on a finite-dimensional real
normed space `E`, every stage solution `Y` in the contraction regime satisfies
`‖T.stageOut f h y Y - TauCeti.flowOfLipschitz f hf_lip h y‖ ≤ C * |h| ^ (p + 1)` uniformly on
closed balls. -/
theorem exists_norm_stageOut_sub_flowOfLipschitz_le_of_isOrder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ButcherTableau s) {p : ℕ} (hord : T.IsOrder p) {f : E → E}
    {K : NNReal} {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hf_lip : LipschitzWith K f) (hf_cd : ContDiff ℝ (p + 1) f)
    (x₀ : E) {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      |h| * T.rowSumNorm * L ≤ θ → ∀ Y : Fin s → E, T.IsStageSolution f h y Y →
      ‖T.stageOut f h y Y - TauCeti.flowOfLipschitz f hf_lip h y‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
    T.exists_norm_stageOut_sub_bSeriesStepSum_le_of_isStageSolution hf hL hθ hf_cd x₀ hR
  obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
    ButcherTree.exists_norm_flowOfLipschitz_sub_exactBSeriesSum_le hf_lip hf_cd x₀ hR hh₀
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun y hy h hh_h₀ hh_θ Y hY ↦ ?_⟩
  have h1 := hC₁ y hy h hh_θ Y hY
  have h2 := hC₂ y hy h hh_h₀
  have hsp : T.stageOut f h y Y - TauCeti.flowOfLipschitz f hf_lip h y =
      (T.stageOut f h y Y - T.bSeriesStepSum f p h y) -
        (TauCeti.flowOfLipschitz f hf_lip h y - ButcherTree.exactBSeriesSum f p h y) := by
    rw [T.bSeriesStepSum_eq_exactBSeriesSum_of_isOrder hord f h y]
    abel
  calc ‖T.stageOut f h y Y - TauCeti.flowOfLipschitz f hf_lip h y‖
      ≤ ‖T.stageOut f h y Y - T.bSeriesStepSum f p h y‖ +
          ‖TauCeti.flowOfLipschitz f hf_lip h y - ButcherTree.exactBSeriesSum f p h y‖ :=
        hsp ▸ norm_sub_le _ _
    _ ≤ C₁ * |h| ^ (p + 1) + C₂ * |h| ^ (p + 1) := add_le_add h1 h2
    _ = (C₁ + C₂) * |h| ^ (p + 1) := by ring

/-- **Non-autonomous local step error bound `O(|h|^{p+1})`** via smooth cutoff suspension on
`ℝ × E`: if `T` is node-consistent and has order `p`, `f : ℝ → E → E` is jointly `C^{p+1}`, and
`y` solves `y' = f(t, y)` on `uIcc t₀ (t₀ + h)` inside `closedBall x₀ R` while stages stay in
`closedBall x₀ (R + 1)`, then `‖T.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * |h|^(p+1)`
uniformly for `|h| ≤ h₀` (positive or negative). -/
theorem exists_norm_stageOutNonauto_sub_exact_le_of_isOrder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ButcherTableau s) (hnc : T.IsNodeConsistent) {p : ℕ} (hord : T.IsOrder p)
    {f : ℝ → E → E} (hf_cd : ContDiff ℝ (p + 1) (Function.uncurry f))
    {a b : ℝ} (hab : a ≤ b) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin s → E),
      t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      (∀ j : Fin s, t₀ + h * T.nodes j ∈ Set.Icc a b) →
      (∀ t ∈ Set.uIcc t₀ (t₀ + h),
        y t ∈ Metric.closedBall x₀ R ∧
          HasDerivWithinAt y (f t (y t)) (Set.uIcc t₀ (t₀ + h)) t) →
      |h| ≤ h₀ → (∀ j : Fin s, Y j ∈ Metric.closedBall x₀ (R + 1)) →
      T.IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖T.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * |h| ^ (p + 1) := by
  let tMid : ℝ := (a + b) / 2
  let rt : ℝ := (b - a) / 2
  have hrt : 0 ≤ rt := by dsimp only [rt]; linarith
  let χ_t : ContDiffBump tMid := ⟨rt + 1, rt + 2, by linarith, by linarith⟩
  let χ_y : ContDiffBump x₀ := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let G_cut : ℝ × E → ℝ × E := fun z ↦ ((0 : ℝ), (χ_t z.1 * χ_y z.2) • f z.1 z.2)
  let F_cut : ℝ × E → ℝ × E := fun z ↦ ((1 : ℝ), (0 : E)) + G_cut z
  have hG_cd : ContDiff ℝ (p + 1) G_cut := by
    refine contDiff_const.prodMk ?_
    have hχt : ContDiff ℝ (p + 1) (fun z : ℝ × E ↦ χ_t z.1) :=
      χ_t.contDiff.comp contDiff_fst
    have hχy : ContDiff ℝ (p + 1) (fun z : ℝ × E ↦ χ_y z.2) :=
      χ_y.contDiff.comp contDiff_snd
    exact (hχt.mul hχy).smul hf_cd
  have hF_cd : ContDiff ℝ (p + 1) F_cut := contDiff_const.add hG_cd
  have hG_supp : HasCompactSupport G_cut := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall tMid (rt + 2)).prod (isCompact_closedBall x₀ (R + 2)))
      fun z hz ↦ ?_
    simp only [Set.mem_prod, Metric.mem_closedBall, not_and_or, not_le] at hz
    have hmul0 : χ_t z.1 * χ_y z.2 = 0 := by
      rcases hz with hzt | hzy
      · rw [χ_t.zero_of_le_dist hzt.le, zero_mul]
      · rw [χ_y.zero_of_le_dist hzy.le, mul_zero]
    change ((0 : ℝ), (χ_t z.1 * χ_y z.2) • f z.1 z.2) = 0
    rw [hmul0, zero_smul]
    rfl
  obtain ⟨K_cut, hG_lip⟩ :=
    (hG_cd.of_le (by exact_mod_cast Nat.le_add_left 1 p)).lipschitzWith_of_hasCompactSupport
      hG_supp one_ne_zero
  have hF_lip : LipschitzWith K_cut F_cut := LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [F_cut, dist_eq_norm] using hG_lip.dist_le_mul u v
  have hF_eq : ∀ t ∈ Set.Icc a b, ∀ u ∈ Metric.closedBall x₀ (R + 1),
      F_cut (t, u) = (1, f t u) := fun t ht u hu ↦ by
    have hχt1 : χ_t t = 1 := χ_t.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp only [χ_t, tMid, rt]
      constructor <;> linarith [ht.1, ht.2])
    have hχy1 : χ_y u = 1 := χ_y.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall] at hu ⊢
      exact hu)
    change ((1 : ℝ), (0 : E)) + ((0 : ℝ), (χ_t t * χ_y u) • f t u) = (1, f t u)
    rw [hχt1, hχy1, one_mul, one_smul]
    ext <;> simp
  let θ : ℝ := 1 / 2
  have hθ : θ ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let h₀ : ℝ :=
    if T.rowSumNorm * (K_cut : ℝ) = 0 then 1
    else min 1 ((1 / 2) / (T.rowSumNorm * (K_cut : ℝ)))
  have hh₀ : 0 < h₀ := by
    dsimp only [h₀]
    split_ifs with h0
    · exact zero_lt_one
    · have hpos : 0 < T.rowSumNorm * (K_cut : ℝ) :=
        lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg K_cut.coe_nonneg) (Ne.symm h0)
      exact lt_min zero_lt_one (div_pos (by norm_num) hpos)
  let R_prod : ℝ := max rt R
  have hR_prod : 0 ≤ R_prod := le_max_of_le_left hrt
  obtain ⟨C, hC_nn, hC⟩ :=
    T.exists_norm_stageOut_sub_flowOfLipschitz_le_of_isOrder hord hF_lip.norm_sub_le
      K_cut.coe_nonneg hθ hF_lip hF_cd (tMid, x₀) hR_prod hh₀
  refine ⟨C, hC_nn, h₀, hh₀, fun t₀ h y Y ht₀ ht₁ hnodes_mem hy_ode hh hY_mem hY ↦ ?_⟩
  have hz₀ : (t₀, y t₀) ∈ Metric.closedBall (tMid, x₀) R_prod := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_le]
      dsimp only [tMid, R_prod, rt]
      constructor <;> linarith [ht₀.1, ht₀.2, le_max_left ((b - a) / 2) R]
    · have hy₀ := (hy_ode t₀ Set.left_mem_uIcc).1
      rw [Metric.mem_closedBall] at hy₀
      exact hy₀.trans (le_max_right rt R)
  have hh_θ : |h| * T.rowSumNorm * (K_cut : ℝ) ≤ θ := by
    dsimp only [h₀] at hh
    split_ifs at hh with h0
    · rw [mul_assoc, h0, mul_zero]; exact hθ.1
    · have hpos : 0 < T.rowSumNorm * (K_cut : ℝ) :=
        lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg K_cut.coe_nonneg) (Ne.symm h0)
      have hh' : |h| ≤ (1 / 2) / (T.rowSumNorm * (K_cut : ℝ)) := hh.trans (min_le_right _ _)
      rw [mul_assoc]
      exact (le_div_iff₀ hpos).mp hh'
  let Z : Fin s → ℝ × E := fun j ↦ (t₀ + h * T.nodes j, Y j)
  have hZF : ∀ j : Fin s, F_cut (Z j) = (1, f (t₀ + h * T.nodes j) (Y j)) := fun j ↦
    hF_eq _ (hnodes_mem j) _ (hY_mem j)
  have hZ_sol : T.IsStageSolution F_cut h (t₀, y t₀) Z := by
    rw [isStageSolution_iff_forall]
    intro i
    have hY_i := isStageSolutionNonauto_iff_forall.mp hY i
    have hnc_i := isNodeConsistent_iff.mp hnc i
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, hZF, smul_eq_mul, mul_one]
      rw [← hnc_i]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, hZF]
      exact hY_i
  have hout_eq : (T.stageOut F_cut h (t₀, y t₀) Z).2 = T.stageOutNonauto f t₀ h (y t₀) Y := by
    simp only [stageOut_apply, stageOutNonauto_apply, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sum, hZF]
  let γ : ℝ → ℝ × E := fun u ↦ (t₀ + u, y (t₀ + u))
  have hγ_int : IsIntegralCurveOn γ (fun _ z ↦ F_cut z) (Set.uIcc 0 h) := by
    intro u hu
    have hu_t : t₀ + u ∈ Set.uIcc t₀ (t₀ + h) := by
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le hh0] at hu
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      · rw [Set.uIcc_of_ge hh0] at hu
        rw [Set.uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsub_t : Set.uIcc t₀ (t₀ + h) ⊆ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht₁
    have hyu := hy_ode (t₀ + u) hu_t
    have hyu_cb : y (t₀ + u) ∈ Metric.closedBall x₀ (R + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hyu.1
    have hF_u : F_cut (γ u) = (1, f (t₀ + u) (y (t₀ + u))) :=
      hF_eq (t₀ + u) (hsub_t hu_t) (y (t₀ + u)) hyu_cb
    dsimp only
    rw [hF_u]
    have h1 : HasDerivWithinAt (fun v : ℝ ↦ t₀ + v) 1 (Set.uIcc 0 h) u :=
      ((hasDerivAt_id u).const_add t₀).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun v : ℝ ↦ t₀ + v) (Set.uIcc 0 h) (Set.uIcc t₀ (t₀ + h)) := by
      intro v hv
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le hh0] at hv
        rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
      · rw [Set.uIcc_of_ge hh0] at hv
        rw [Set.uIcc_of_ge (by linarith)]
        exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h2 : HasDerivWithinAt (fun v : ℝ ↦ y (t₀ + v))
        (f (t₀ + u) (y (t₀ + u))) (Set.uIcc 0 h) u := by
      have hs := hyu.2.scomp u h1 hmaps
      rwa [one_smul] at hs
    exact h1.prodMk h2
  have hflow_eq : γ h = TauCeti.flowOfLipschitz F_cut hF_lip h (t₀, y t₀) := by
    simpa [γ] using TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hF_lip hγ_int Set.Subset.rfl
  have hy_flow : y (t₀ + h) = (TauCeti.flowOfLipschitz F_cut hF_lip h (t₀, y t₀)).2 :=
    congrArg Prod.snd hflow_eq
  calc ‖T.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖
      = ‖(T.stageOut F_cut h (t₀, y t₀) Z -
          TauCeti.flowOfLipschitz F_cut hF_lip h (t₀, y t₀)).2‖ := by
        rw [Prod.snd_sub, hout_eq, hy_flow]
    _ ≤ ‖T.stageOut F_cut h (t₀, y t₀) Z -
          TauCeti.flowOfLipschitz F_cut hF_lip h (t₀, y t₀)‖ := norm_snd_le _
    _ ≤ C * |h| ^ (p + 1) := hC (t₀, y t₀) hz₀ h hh hh_θ Z hZ_sol

/-- **Non-autonomous local step error bound under `y`-Lipschitz continuity**: when `f` is also
`L`-Lipschitz in its state argument on `[a, b]`, the stage-ball membership
`Y j ∈ closedBall x₀ (R + 1)` follows automatically for sufficiently small `|h|`. -/
theorem exists_norm_stageOutNonauto_sub_exact_le_of_isOrder_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ButcherTableau s) (hnc : T.IsNodeConsistent) {p : ℕ} (hord : T.IsOrder p)
    {f : ℝ → E → E} (hf_cd : ContDiff ℝ (p + 1) (Function.uncurry f))
    {a b : ℝ} {L : ℝ}
    (hf_lip : ∀ t ∈ Set.Icc a b, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hab : a ≤ b) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin s → E),
      t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      (∀ j : Fin s, t₀ + h * T.nodes j ∈ Set.Icc a b) →
      (∀ t ∈ Set.uIcc t₀ (t₀ + h),
        y t ∈ Metric.closedBall x₀ R ∧
          HasDerivWithinAt y (f t (y t)) (Set.uIcc t₀ (t₀ + h)) t) →
      |h| ≤ h₀ → T.IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖T.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * |h| ^ (p + 1) := by
  obtain ⟨C, hC_nn, h₀_base, hh₀_base, hbase⟩ :=
    T.exists_norm_stageOutNonauto_sub_exact_le_of_isOrder hnc hord hf_cd hab x₀ hR
  obtain ⟨M_f, hM_f⟩ :=
    ((isCompact_Icc (a := a) (b := b)).prod
      (isCompact_closedBall x₀ R)).exists_bound_of_continuousOn
      hf_cd.continuous.norm.continuousOn
  let M : ℝ := max M_f 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ t ∈ Set.Icc a b, ∀ y ∈ Metric.closedBall x₀ R, ‖f t y‖ ≤ M := fun t ht y hy ↦ by
    have h1 : ‖Function.uncurry f (t, y)‖ ≤ M_f := by
      simpa only [Real.norm_eq_abs, abs_norm] using hM_f (t, y) ⟨ht, hy⟩
    exact h1.trans (le_max_left _ _)
  let h₁ : ℝ := if T.rowSumNorm * L = 0 then 1 else min 1 ((1 / 2) / (T.rowSumNorm * L))
  have hh₁ : 0 < h₁ := by
    dsimp only [h₁]
    split_ifs with h0
    · exact zero_lt_one
    · have hpos : 0 < T.rowSumNorm * L :=
        lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg hL) (Ne.symm h0)
      exact lt_min zero_lt_one (div_pos (by norm_num) hpos)
  let h₂ : ℝ := if 2 * T.rowSumNorm * M = 0 then 1 else 1 / (2 * T.rowSumNorm * M)
  have hh₂ : 0 < h₂ := by
    dsimp only [h₂]
    split_ifs with h0
    · exact zero_lt_one
    · exact div_pos zero_lt_one
        (lt_of_le_of_ne
          (mul_nonneg (mul_nonneg zero_le_two T.rowSumNorm_nonneg) hM_nn) (Ne.symm h0))
  refine ⟨C, hC_nn, min h₀_base (min h₁ h₂), lt_min hh₀_base (lt_min hh₁ hh₂),
    fun t₀ h y Y ht₀ ht₁ hnodes_mem hy_ode hh hY ↦ ?_⟩
  have hh_base : |h| ≤ h₀_base := hh.trans (min_le_left _ _)
  have hh_1 : |h| ≤ h₁ := hh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_2 : |h| ≤ h₂ := hh.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh_lip : |h| * T.rowSumNorm * L ≤ 1 / 2 := by
    dsimp only [h₁] at hh_1
    split_ifs at hh_1 with h0
    · rw [mul_assoc, h0, mul_zero]; norm_num
    · have hpos : 0 < T.rowSumNorm * L :=
        lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg hL) (Ne.symm h0)
      rw [mul_assoc]
      exact (le_div_iff₀ hpos).mp (hh_1.trans (min_le_right _ _))
  have hy₀_mem : y t₀ ∈ Metric.closedBall x₀ R := (hy_ode t₀ Set.left_mem_uIcc).1
  have hcomp : ∀ j : Fin s,
      ‖Y j - y t₀‖ ≤ (1 / 2) * ‖fun k ↦ Y k - y t₀‖ + |h| * T.rowSumNorm * M := fun j ↦ by
    have hYj : Y j - y t₀ = h • ∑ k : Fin s, T.matrix j k •
        ((f (t₀ + h * T.nodes k) (Y k) - f (t₀ + h * T.nodes k) (y t₀)) +
          f (t₀ + h * T.nodes k) (y t₀)) := by
      rw [(isStageSolutionNonauto_iff_forall.mp hY j).symm, add_sub_cancel_left]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hYj, norm_smul, Real.norm_eq_abs]
    have hsum : ‖∑ k : Fin s, T.matrix j k •
        ((f (t₀ + h * T.nodes k) (Y k) - f (t₀ + h * T.nodes k) (y t₀)) +
          f (t₀ + h * T.nodes k) (y t₀))‖ ≤
        T.rowSumNorm * (L * ‖fun k ↦ Y k - y t₀‖ + M) := (norm_sum_le _ _).trans (by
      simp_rw [norm_smul, Real.norm_eq_abs]
      refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((hf_lip _ (hnodes_mem k) (Y k) (y t₀)).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun m ↦ Y m - y t₀) k) hL))
          (hM_bd _ (hnodes_mem k) _ hy₀_mem))) (abs_nonneg _)).trans (by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm j) (by positivity)))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans (by
      have := mul_le_mul_of_nonneg_right hh_lip (norm_nonneg (fun k ↦ Y k - y t₀))
      linarith)
  have hpi : ‖fun k ↦ Y k - y t₀‖ ≤ (1 / 2) * ‖fun k ↦ Y k - y t₀‖ + |h| * T.rowSumNorm * M :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hM_nn))).mpr hcomp
  have hY_mem : ∀ j : Fin s, Y j ∈ Metric.closedBall x₀ (R + 1) := fun j ↦ by
    have hYj_dist : ‖Y j - y t₀‖ ≤ 2 * |h| * T.rowSumNorm * M := by
      have hsup : ‖fun k ↦ Y k - y t₀‖ ≤ 2 * |h| * T.rowSumNorm * M := by linarith
      exact (norm_le_pi_norm (fun k ↦ Y k - y t₀) j).trans hsup
    have hYj_le1 : ‖Y j - y t₀‖ ≤ 1 := by
      refine hYj_dist.trans ?_
      dsimp only [h₂] at hh_2
      split_ifs at hh_2 with h0
      · calc 2 * |h| * T.rowSumNorm * M
            = |h| * (2 * T.rowSumNorm * M) := by ring
          _ = 0 := by rw [h0, mul_zero]
          _ ≤ 1 := zero_le_one
      · have hpos : 0 < 2 * T.rowSumNorm * M :=
          lt_of_le_of_ne
            (mul_nonneg (mul_nonneg zero_le_two T.rowSumNorm_nonneg) hM_nn) (Ne.symm h0)
        calc 2 * |h| * T.rowSumNorm * M
            = |h| * (2 * T.rowSumNorm * M) := by ring
          _ ≤ (1 / (2 * T.rowSumNorm * M)) * (2 * T.rowSumNorm * M) :=
              mul_le_mul_of_nonneg_right hh_2 hpos.le
          _ = 1 := one_div_mul_cancel hpos.ne'
    rw [Metric.mem_closedBall, dist_eq_norm] at hy₀_mem ⊢
    calc ‖Y j - x₀‖ = ‖(Y j - y t₀) + (y t₀ - x₀)‖ := by abel_nf
      _ ≤ ‖Y j - y t₀‖ + ‖y t₀ - x₀‖ := norm_add_le _ _
      _ ≤ 1 + R := add_le_add hYj_le1 hy₀_mem
      _ = R + 1 := add_comm 1 R
  exact hbase t₀ h y Y ht₀ ht₁ hnodes_mem hy_ode hh_base hY_mem hY

/-- Fifth-order `O(|h|^6)` non-autonomous local error bound for the 3-stage Radau IIA method. -/
theorem exists_norm_stageOutNonauto_sub_exact_le_radauIIA3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} (hf_cd : ContDiff ℝ 6 (Function.uncurry f))
    {a b : ℝ} (hab : a ≤ b) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin 3 → E),
      t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      (∀ t ∈ Set.uIcc t₀ (t₀ + h),
        y t ∈ Metric.closedBall x₀ R ∧
          HasDerivWithinAt y (f t (y t)) (Set.uIcc t₀ (t₀ + h)) t) →
      |h| ≤ h₀ → (∀ j : Fin 3, Y j ∈ Metric.closedBall x₀ (R + 1)) →
      radauIIA3Tableau.IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖radauIIA3Tableau.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * |h| ^ 6 := by
  obtain ⟨C, hC_nn, h₀, hh₀, hbd⟩ :=
    radauIIA3Tableau.exists_norm_stageOutNonauto_sub_exact_le_of_isOrder
      radauIIA3Tableau_isNodeConsistent radauIIA3Tableau_isOrder_five hf_cd hab x₀ hR
  refine ⟨C, hC_nn, h₀, hh₀, fun t₀ h y Y ht₀ ht₁ hy_ode hh hY_mem hY ↦ ?_⟩
  have hnodes_mem : ∀ j : Fin 3, t₀ + h * radauIIA3Tableau.nodes j ∈ Set.Icc a b := fun j ↦ by
    have hj := radauIIA3Tableau_nodes_mem_Icc j
    have hu : t₀ + h * radauIIA3Tableau.nodes j ∈ Set.uIcc t₀ (t₀ + h) := by
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
      · rw [Set.uIcc_of_ge (by linarith)]
        exact ⟨by nlinarith [hj.2], by nlinarith [hj.1]⟩
    exact Set.uIcc_subset_Icc ht₀ ht₁ hu
  exact hbd t₀ h y Y ht₀ ht₁ hnodes_mem hy_ode hh hY_mem hY

/-- Fifth-order `O(|h|^6)` non-autonomous local error bound for the 3-stage Radau IA method. -/
theorem exists_norm_stageOutNonauto_sub_exact_le_radauIA3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} (hf_cd : ContDiff ℝ 6 (Function.uncurry f))
    {a b : ℝ} (hab : a ≤ b) (x₀ : E) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ (t₀ h : ℝ) (y : ℝ → E) (Y : Fin 3 → E),
      t₀ ∈ Set.Icc a b → t₀ + h ∈ Set.Icc a b →
      (∀ t ∈ Set.uIcc t₀ (t₀ + h),
        y t ∈ Metric.closedBall x₀ R ∧
          HasDerivWithinAt y (f t (y t)) (Set.uIcc t₀ (t₀ + h)) t) →
      |h| ≤ h₀ → (∀ j : Fin 3, Y j ∈ Metric.closedBall x₀ (R + 1)) →
      radauIA3Tableau.IsStageSolutionNonauto f t₀ h (y t₀) Y →
      ‖radauIA3Tableau.stageOutNonauto f t₀ h (y t₀) Y - y (t₀ + h)‖ ≤ C * |h| ^ 6 := by
  obtain ⟨C, hC_nn, h₀, hh₀, hbd⟩ :=
    radauIA3Tableau.exists_norm_stageOutNonauto_sub_exact_le_of_isOrder
      radauIA3Tableau_isNodeConsistent radauIA3Tableau_isOrder_five hf_cd hab x₀ hR
  refine ⟨C, hC_nn, h₀, hh₀, fun t₀ h y Y ht₀ ht₁ hy_ode hh hY_mem hY ↦ ?_⟩
  have hnodes_mem : ∀ j : Fin 3, t₀ + h * radauIA3Tableau.nodes j ∈ Set.Icc a b := fun j ↦ by
    have hj := radauIA3Tableau_nodes_mem_Icc j
    have hu : t₀ + h * radauIA3Tableau.nodes j ∈ Set.uIcc t₀ (t₀ + h) := by
      rcases le_total 0 h with hh0 | hh0
      · rw [Set.uIcc_of_le (by linarith)]
        exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
      · rw [Set.uIcc_of_ge (by linarith)]
        exact ⟨by nlinarith [hj.2], by nlinarith [hj.1]⟩
    exact Set.uIcc_subset_Icc ht₀ ht₁ hu
  exact hbd t₀ h y Y ht₀ ht₁ hnodes_mem hy_ode hh hY_mem hY

end LocalStepError

end ButcherTableau
