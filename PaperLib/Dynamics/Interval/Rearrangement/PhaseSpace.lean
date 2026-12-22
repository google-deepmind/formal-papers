module

public import PaperLib.Dynamics.Interval.Rearrangement.TwoArc

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# Interval Rearrangement Phase Spaces, Piecewise Shift Maps, and Benchmark Witnesses

This module develops spatial endpoint ordering along two-arc cycles, the disjoint-union phase space
$\bigsqcup_{c} J_c$ (`Dynamics.IRPhaseSpace`), the partitions into beginning intervals
(`Dynamics.ireBeginInterval`) and ending intervals (`Dynamics.ireEndInterval`), unique-label
membership lookup, the piecewise linear shift map (`Dynamics.ireShiftMap`), its inverse
(`Dynamics.ireShiftInvMap`), and concrete `Fin 2` / `Fin 3` benchmark witnesses.

## Main declarations

- `Dynamics.strictMono_eval_cycleTopArc`, `Dynamics.strictMono_eval_cycleBotArc`,
  `Dynamics.cycleFirstB_lt_cycleRightE`,
  `Dynamics.cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b`,
  `Dynamics.cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e`: spatial monotonicity and endpoint
  containment along two-arc cycles under `Dynamics.IREEndpointPositive`.
- `Dynamics.ireCycleSegment`, `Dynamics.IRPhaseSpace`, `Dynamics.irPhaseSpace_ext`,
  `Dynamics.ireBeginInterval`, `Dynamics.ireEndInterval`,
  `Dynamics.pairwiseDisjoint_ireBeginInterval`, `Dynamics.iUnion_ireBeginInterval_eq_univ`,
  `Dynamics.existsUnique_mem_ireBeginInterval`, `Dynamics.mem_ireBeginInterval_unique`,
  `Dynamics.pairwiseDisjoint_ireEndInterval`, `Dynamics.iUnion_ireEndInterval_eq_univ`,
  `Dynamics.existsUnique_mem_ireEndInterval`, `Dynamics.mem_ireEndInterval_unique`: disjoint-union
  phase space, partitions, and unique-label lookup.
- `Dynamics.ireShiftMap`, `Dynamics.ireShiftInvMap`,
  `Dynamics.ireShiftMap_apply_of_mem_ireBeginInterval`,
  `Dynamics.ireShiftInvMap_apply_of_mem_ireEndInterval`, `Dynamics.ireShiftInvMap_ireShiftMap`,
  `Dynamics.ireShiftMap_ireShiftInvMap`, `Dynamics.bijective_ireShiftMap`,
  `Dynamics.ireShiftEquiv`: piecewise linear shift map, inverse, bijectivity, and bundled
  equivalence on `Dynamics.IRPhaseSpace`.
- `Dynamics.fin2ExchangeScheme`, `Dynamics.fin2ExchangeEndpoints`,
  `Dynamics.fin2ExchangeDualEndpoints`, `Dynamics.isRotationalIRScheme_fin2ExchangeScheme`:
  positive `Fin 2` rotational IET witness.
- `Dynamics.fin3NonPosTwoArcScheme`, `Dynamics.isTwoArcIRScheme_fin3NonPosTwoArcScheme`,
  `Dynamics.not_isPositiveIRScheme_fin3NonPosTwoArcScheme`: `Fin 3` two-arc non-positive sharpness
  witness.

Classical interval exchange and interval rearrangement theory following M. Keane, *Math. Z.* 141
(1975), 25--31; G. Rauzy, *Acta Arith.* 34 (1979), 315--328; W. A. Veech, *Ann. of Math.* 115
(1982), 201--242; A. Teplinsky, *Ukrainian Math. J.* 75 (2023), 282--304; and A. Teplinsky,
*Ukrainian Math. J.* 76 (2024), 501--521. Matches
(

  ).

## References

* Alexey Teplinsky, *Linear-fractional rotational interval exchange transformations*,
  arXiv:2609.40261 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

/-! ### 1. Endpoint ordering along two-arc cycles -/

section EndpointOrdering
variable {𝒜 : Type*} [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
  {c : Quotient (Equiv.Perm.SameCycle.setoid σ)}

private theorem strictMono_fin_of_lt_succ {m : ℕ} {f : Fin m → ℝ}
    (h : ∀ i (hi : i + 1 < m), f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i < j at hij
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with hlt | rfl
    · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hlt) (h j hj)
    · exact h i hj

/-- Strictly increasing spatial values along `cycleTopArc σ c` under `IREEndpointPositive σ x`. -/
theorem strictMono_eval_cycleTopArc (hx : IREEndpointPositive σ x) (hc : IsTwoArcIRCycle σ c) :
    StrictMono (fun i : Fin (cycleTopArc σ c).length ↦ x ((cycleTopArc σ c)[i], .b)) := by
  refine strictMono_fin_of_lt_succ fun i hi ↦ ?_
  have hlt := (hx ((cycleTopArc σ c)[i])).1; rwa [cycleTopArc_step hc hi] at hlt

/-- Strictly increasing spatial values along `cycleBotArc σ c` under `IREEndpointPositive σ x`. -/
theorem strictMono_eval_cycleBotArc (hx : IREEndpointPositive σ x) (hc : IsTwoArcIRCycle σ c) :
    StrictMono (fun i : Fin (cycleBotArc σ c).length ↦ x ((cycleBotArc σ c)[i], .e)) := by
  refine strictMono_fin_of_lt_succ fun i hi ↦ ?_
  have hlt := (hx ((cycleBotArc σ c)[i + 1])).2; rwa [cycleBotArc_step hc hi] at hlt

/-- On any two-arc cycle with positive endpoints, `x (cycleFirstB σ c) < x (cycleRightE σ c)`. -/
theorem cycleFirstB_lt_cycleRightE (hx : IREEndpointPositive σ x) (hc : IsTwoArcIRCycle σ c) :
    x (cycleFirstB σ c) < x (cycleRightE σ c) := by
  have hm := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)
  have hle := (strictMono_eval_cycleTopArc hx hc).monotone
    (show (⟨0, hm⟩ : Fin _) ≤ ⟨(cycleTopArc σ c).length - 1, Nat.sub_lt hm Nat.one_pos⟩ from
      Fin.mk_le_mk.mpr (Nat.zero_le _))
  simp only [Fin.getElem_fin] at hle
  have h0 : ((cycleTopArc σ c)[0], IRSide.b) = cycleFirstB σ c :=
    Prod.ext (cycleTopArc_getElem_zero hc) (cycleFirstB_snd hc).symm
  have hlast : ((cycleTopArc σ c)[(cycleTopArc σ c).length - 1], IRSide.b) = cycleLastB σ c :=
    Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm
  rw [h0, hlast] at hle
  have hstep := (hx (cycleLastB σ c).1).1
  rw [show ((cycleLastB σ c).1, IRSide.b) = cycleLastB σ c from
    Prod.ext rfl (cycleLastB_snd hc).symm, ← cycleRightE_def] at hstep
  exact lt_of_le_of_lt hle hstep

/-- Every beginning interval in cycle `c` lies inside
$[x(\mathrm{cycleFirstB}), x(\mathrm{cycleRightE})]$. -/
theorem cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b (hx : IREEndpointPositive σ x)
    (hc : IsTwoArcIRCycle σ c) {α : 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) = c) :
    x (cycleFirstB σ c) ≤ x (α, .b) ∧ x (σ (α, .b)) ≤ x (cycleRightE σ c) := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ((mem_cycleTopArc_iff hc).mpr hmk)
  have hm := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)
  have hmono := (strictMono_eval_cycleTopArc hx hc).monotone
  have h0 : ((cycleTopArc σ c)[0], IRSide.b) = cycleFirstB σ c :=
    Prod.ext (cycleTopArc_getElem_zero hc) (cycleFirstB_snd hc).symm
  have hlast : ((cycleTopArc σ c)[(cycleTopArc σ c).length - 1], IRSide.b) = cycleLastB σ c :=
    Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm
  refine ⟨?_, ?_⟩
  · have h0i := hmono (show (⟨0, hm⟩ : Fin _) ≤ ⟨i, hi⟩ from Fin.mk_le_mk.mpr (Nat.zero_le i))
    simp only [Fin.getElem_fin] at h0i; rw [h0, hget] at h0i; exact h0i
  · by_cases hi1 : i + 1 < (cycleTopArc σ c).length
    · rw [← hget, cycleTopArc_step hc hi1]
      have hilast := hmono (show (⟨i + 1, hi1⟩ : Fin _) ≤
        ⟨(cycleTopArc σ c).length - 1, Nat.sub_lt hm Nat.one_pos⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only [Fin.getElem_fin] at hilast; rw [hlast] at hilast
      have hlast_lt := (hx (cycleLastB σ c).1).1
      rw [show ((cycleLastB σ c).1, IRSide.b) = cycleLastB σ c from
        Prod.ext rfl (cycleLastB_snd hc).symm, ← cycleRightE_def] at hlast_lt
      exact le_of_lt (lt_of_le_of_lt hilast hlast_lt)
    · have hα : (α, IRSide.b) = cycleLastB σ c := by
        rw [← hget]; simp_rw [show i = (cycleTopArc σ c).length - 1 by omega]; exact hlast
      rw [hα, ← cycleRightE_def]

/-- Every ending interval in cycle `c` lies inside
$[x(\mathrm{cycleFirstB}), x(\mathrm{cycleRightE})]$. -/
theorem cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e (hx : IREEndpointPositive σ x)
    (hc : IsTwoArcIRCycle σ c) {β : 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .e) = c) :
    x (cycleFirstB σ c) ≤ x (σ (β, .e)) ∧ x (β, .e) ≤ x (cycleRightE σ c) := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ((mem_cycleBotArc_iff hc).mpr hmk)
  have hn := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hc)
  have hmono := (strictMono_eval_cycleBotArc hx hc).monotone
  have h0 : ((cycleBotArc σ c)[0], IRSide.e) = cycleLastE σ c :=
    Prod.ext (cycleBotArc_getElem_zero hc) (cycleLastE_snd hc).symm
  have hlast : ((cycleBotArc σ c)[(cycleBotArc σ c).length - 1], IRSide.e) = cycleRightE σ c :=
    Prod.ext (cycleBotArc_getElem_last hc) (cycleRightE_snd hc).symm
  refine ⟨?_, ?_⟩
  · by_cases hj0 : j = 0
    · have hβ : (β, IRSide.e) = cycleLastE σ c := by rw [← hget]; simp_rw [hj0]; exact h0
      rw [hβ, apply_cycleLastE]
    · have hjpred : j - 1 + 1 < (cycleBotArc σ c).length := by omega
      have hstep := cycleBotArc_step hc hjpred
      have hget' : (cycleBotArc σ c)[j - 1 + 1]'hjpred = β := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hget
      rw [hget'] at hstep; rw [hstep]
      have h0le := hmono (show (⟨0, hn⟩ : Fin _) ≤ ⟨j - 1, by omega⟩ from
        Fin.mk_le_mk.mpr (Nat.zero_le _))
      simp only [Fin.getElem_fin] at h0le; rw [h0] at h0le
      have hfirst_lt := (hx (cycleLastE σ c).1).2
      rw [show ((cycleLastE σ c).1, IRSide.e) = cycleLastE σ c from
        Prod.ext rfl (cycleLastE_snd hc).symm, apply_cycleLastE] at hfirst_lt
      exact le_of_lt (lt_of_lt_of_le hfirst_lt h0le)
  · have hjlast := hmono (show (⟨j, hj⟩ : Fin _) ≤
      ⟨(cycleBotArc σ c).length - 1, Nat.sub_lt hn Nat.one_pos⟩ from Fin.mk_le_mk.mpr (by omega))
    simp only [Fin.getElem_fin] at hjlast; rw [hlast, hget] at hjlast; exact hjlast
end EndpointOrdering

/-! ### 2. Disjoint-union phase space, partitions, and piecewise linear shift map -/

section PhaseSpace
variable {𝒜 : Type*}

/-- Half-open segment $J_c = [x(\mathrm{cycleFirstB}), x(\mathrm{cycleRightE})) \subseteq
\mathbb{R}$ corresponding to cycle `c` of scheme `σ`. -/
@[expose] noncomputable def ireCycleSegment (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : Set ℝ :=
  Set.Ico (x (cycleFirstB σ c)) (x (cycleRightE σ c))

theorem ireCycleSegment_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    ireCycleSegment σ x c = Set.Ico (x (cycleFirstB σ c)) (x (cycleRightE σ c)) := rfl

@[simp] theorem mem_ireCycleSegment_iff {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}
    {c : Quotient (Equiv.Perm.SameCycle.setoid σ)} {t : ℝ} :
    t ∈ ireCycleSegment σ x c ↔ x (cycleFirstB σ c) ≤ t ∧ t < x (cycleRightE σ c) := Iff.rfl

/-- Disjoint-union phase space $\bigsqcup_{c} J_c$ of an interval rearrangement ensemble `(σ, x)`
indexed by the cycles `c` of `σ`. -/
@[expose] def IRPhaseSpace (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) : Type _ :=
  Σ c : Quotient (Equiv.Perm.SameCycle.setoid σ), { t : ℝ // t ∈ ireCycleSegment σ x c }

/-- Extensionality theorem for `IRPhaseSpace σ x`. -/
theorem irPhaseSpace_ext {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {p q : IRPhaseSpace σ x}
    (hc : p.1 = q.1) (ht : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨c₁, ⟨t₁, _⟩⟩; rcases q with ⟨c₂, ⟨t₂, _⟩⟩
  dsimp at hc ht; subst hc; congr 1; exact Subtype.ext ht

/-- Beginning interval $I_{\alpha\mathrm{b}} \subseteq \bigsqcup_c J_c$. -/
@[expose] def ireBeginInterval (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    Set (IRPhaseSpace σ x) :=
  { p | p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) ∧
    p.2.val ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) }

theorem ireBeginInterval_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    ireBeginInterval σ x α =
      { p : IRPhaseSpace σ x |
        p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) ∧
          p.2.val ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) } := rfl

@[simp] theorem mem_ireBeginInterval_iff {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {α : 𝒜}
    {p : IRPhaseSpace σ x} :
    p ∈ ireBeginInterval σ x α ↔
      p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) ∧
        p.2.val ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) := Iff.rfl

/-- Ending interval $I_{\alpha\mathrm{e}} \subseteq \bigsqcup_c J_c$. -/
@[expose] def ireEndInterval (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    Set (IRPhaseSpace σ x) :=
  { p | p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) ∧
    p.2.val ∈ Set.Ico (x (σ (α, .e))) (x (α, .e)) }

theorem ireEndInterval_def (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ) (α : 𝒜) :
    ireEndInterval σ x α =
      { p : IRPhaseSpace σ x |
        p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) ∧
          p.2.val ∈ Set.Ico (x (σ (α, .e))) (x (α, .e)) } := rfl

@[simp] theorem mem_ireEndInterval_iff {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ} {α : 𝒜}
    {p : IRPhaseSpace σ x} :
    p ∈ ireEndInterval σ x α ↔
      p.1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) ∧
        p.2.val ∈ Set.Ico (x (σ (α, .e))) (x (α, .e)) := Iff.rfl

private theorem exists_mem_Ico_of_strictMono_chain {m : ℕ} (hm : 0 < m) (y : ℕ → ℝ)
    (hy : ∀ i < m, y i < y (i + 1)) {t : ℝ} (ht0 : y 0 ≤ t) (htm : t < y m) :
    ∃ i < m, y i ≤ t ∧ t < y (i + 1) := by
  induction m with
  | zero => exact absurd hm (Nat.not_lt_zero 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact ⟨0, Nat.one_pos, ht0, htm⟩
    · by_cases htm' : t < y m
      · obtain ⟨i, hi, h1, h2⟩ := ih hmpos (fun i hi ↦ hy i (Nat.lt_succ_of_lt hi)) htm'
        exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, le_of_not_gt htm', htm⟩

section PhaseSpacePartition
variable [Finite 𝒜] {σ : IRScheme 𝒜} {x : IRLabel 𝒜 → ℝ}

/-- The beginning intervals `ireBeginInterval σ x α` are pairwise disjoint on `IRPhaseSpace σ x`. -/
theorem pairwiseDisjoint_ireBeginInterval (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) : (Set.univ : Set 𝒜).PairwiseDisjoint (ireBeginInterval σ x) := by
  intro α _ β _ hab; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro p hpα hpβ; rw [mem_ireBeginInterval_iff] at hpα hpβ
  set c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)
  have hc := htwo c
  obtain ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp ((mem_cycleTopArc_iff hc).mpr rfl)
  obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp
    ((mem_cycleTopArc_iff hc).mpr (hpβ.1.symm.trans hpα.1))
  have hij : i ≠ j := fun h ↦ hab (by rw [← hgeti, ← hgetj]; simp [h])
  have hmono := strictMono_eval_cycleTopArc hx hc
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hstep := cycleTopArc_step hc (by omega : i + 1 < (cycleTopArc σ c).length)
    have hle : x ((cycleTopArc σ c)[i + 1]'(by omega), .b) ≤ x ((cycleTopArc σ c)[j]'hj, .b) :=
      hmono.monotone (show (⟨i + 1, by omega⟩ : Fin _) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (by omega))
    rw [hgeti] at hstep; rw [← hstep, hgetj] at hle; linarith [hpα.2.2, hpβ.2.1]
  · have hstep := cycleTopArc_step hc (by omega : j + 1 < (cycleTopArc σ c).length)
    have hle : x ((cycleTopArc σ c)[j + 1]'(by omega), .b) ≤ x ((cycleTopArc σ c)[i]'hi, .b) :=
      hmono.monotone (show (⟨j + 1, by omega⟩ : Fin _) ≤ ⟨i, hi⟩ from Fin.mk_le_mk.mpr (by omega))
    rw [hgetj] at hstep; rw [← hstep, hgeti] at hle; linarith [hpα.2.1, hpβ.2.2]

/-- The beginning intervals `ireBeginInterval σ x α` cover `IRPhaseSpace σ x`. -/
theorem iUnion_ireBeginInterval_eq_univ (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) : (⋃ α : 𝒜, ireBeginInterval σ x α) = Set.univ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; rcases p with ⟨c, ⟨t, ht⟩⟩
  have hc := htwo c; set as := cycleTopArc σ c; set m := as.length
  have hm : 0 < m := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)
  have h0 : (as[0], IRSide.b) = cycleFirstB σ c :=
    Prod.ext (cycleTopArc_getElem_zero hc) (cycleFirstB_snd hc).symm
  have hlast : (as[m - 1]'(Nat.sub_lt hm Nat.one_pos), IRSide.b) = cycleLastB σ c :=
    Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm
  let y : ℕ → ℝ := fun i ↦ if hi : i < m then x (as[i], .b) else x (cycleRightE σ c)
  have hy_lt : ∀ i < m, y i < y (i + 1) := fun i hi ↦ by
    simp only [y, hi, ↓reduceDIte]
    by_cases hi1 : i + 1 < m
    · simp only [hi1, ↓reduceDIte]; have hlt := (hx (as[i])).1; rwa [cycleTopArc_step hc hi1] at hlt
    · simp only [hi1, ↓reduceDIte]; have hlt := (hx (as[i])).1
      have hlast' : (as[i], IRSide.b) = cycleLastB σ c := by
        simp_rw [show i = m - 1 by omega]; exact hlast
      simpa only [hlast', ← cycleRightE_def] using hlt
  have ht0 : y 0 ≤ t := by simp only [y, hm, ↓reduceDIte]; rw [h0]; exact ht.1
  have htm : t < y m := by simp only [y, lt_irrefl m, ↓reduceDIte]; exact ht.2
  obtain ⟨i, hi, h1, h2⟩ := exists_mem_Ico_of_strictMono_chain hm y hy_lt ht0 htm
  refine ⟨as[i], ((mem_cycleTopArc_iff hc).mp (List.getElem_mem hi)).symm,
    by simpa [y, hi] using h1, ?_⟩
  by_cases hi1 : i + 1 < m
  · rw [cycleTopArc_step hc hi1]; simpa [y, hi1] using h2
  · have hlast' : (as[i], IRSide.b) = cycleLastB σ c := by
      simp_rw [show i = m - 1 by omega]; exact hlast
    rw [hlast', ← cycleRightE_def]; simpa [y, hi1] using h2

/-- Unique membership among beginning intervals: if `p` belongs to `ireBeginInterval σ x α` and
`ireBeginInterval σ x β`, then `α = β`. -/
theorem mem_ireBeginInterval_unique (hx : IREEndpointPositive σ x) (htwo : IsTwoArcIRScheme σ)
    {p : IRPhaseSpace σ x} {α β : 𝒜} (hα : p ∈ ireBeginInterval σ x α)
    (hβ : p ∈ ireBeginInterval σ x β) : α = β := by
  by_contra hne
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_ireBeginInterval hx htwo (Set.mem_univ α) (Set.mem_univ β) hne) hα hβ

/-- Every point of `IRPhaseSpace σ x` belongs to a unique beginning interval. -/
theorem existsUnique_mem_ireBeginInterval (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) (p : IRPhaseSpace σ x) :
    ∃! α : 𝒜, p ∈ ireBeginInterval σ x α := by
  have hp : p ∈ ⋃ α : 𝒜, ireBeginInterval σ x α := by
    rw [iUnion_ireBeginInterval_eq_univ hx htwo]; exact Set.mem_univ p
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hp
  exact ⟨α, hα, fun β hβ ↦ (mem_ireBeginInterval_unique hx htwo hα hβ).symm⟩

/-- The ending intervals `ireEndInterval σ x α` are pairwise disjoint on `IRPhaseSpace σ x`. -/
theorem pairwiseDisjoint_ireEndInterval (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) : (Set.univ : Set 𝒜).PairwiseDisjoint (ireEndInterval σ x) := by
  intro α _ β _ hab; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro p hpα hpβ; rw [mem_ireEndInterval_iff] at hpα hpβ
  set c := Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e)
  have hc := htwo c
  obtain ⟨i, hi, hgeti⟩ := List.mem_iff_getElem.mp ((mem_cycleBotArc_iff hc).mpr rfl)
  obtain ⟨j, hj, hgetj⟩ := List.mem_iff_getElem.mp
    ((mem_cycleBotArc_iff hc).mpr (hpβ.1.symm.trans hpα.1))
  have hij : i ≠ j := fun h ↦ hab (by rw [← hgeti, ← hgetj]; simp [h])
  have hmono := strictMono_eval_cycleBotArc hx hc
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hj1 : j - 1 + 1 < (cycleBotArc σ c).length := by omega
    have hstep := cycleBotArc_step hc hj1
    have hgetj' : (cycleBotArc σ c)[j - 1 + 1]'hj1 = β := by
      simp_rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; exact hgetj
    have hle : x ((cycleBotArc σ c)[i]'hi, .e) ≤ x ((cycleBotArc σ c)[j - 1]'(by omega), .e) :=
      hmono.monotone (show (⟨i, hi⟩ : Fin _) ≤ ⟨j - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    rw [hgetj'] at hstep; rw [hgeti, ← hstep] at hle; linarith [hpα.2.2, hpβ.2.1]
  · have hi1 : i - 1 + 1 < (cycleBotArc σ c).length := by omega
    have hstep := cycleBotArc_step hc hi1
    have hgeti' : (cycleBotArc σ c)[i - 1 + 1]'hi1 = α := by
      simp_rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]; exact hgeti
    have hle : x ((cycleBotArc σ c)[j]'hj, .e) ≤ x ((cycleBotArc σ c)[i - 1]'(by omega), .e) :=
      hmono.monotone (show (⟨j, hj⟩ : Fin _) ≤ ⟨i - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    rw [hgeti'] at hstep; rw [hgetj, ← hstep] at hle; linarith [hpα.2.1, hpβ.2.2]

/-- The ending intervals `ireEndInterval σ x α` cover `IRPhaseSpace σ x`. -/
theorem iUnion_ireEndInterval_eq_univ (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) : (⋃ α : 𝒜, ireEndInterval σ x α) = Set.univ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; rcases p with ⟨c, ⟨t, ht⟩⟩
  have hc := htwo c; set bs := cycleBotArc σ c; set n := bs.length
  have hn : 0 < n := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hc)
  have h0 : (bs[0], IRSide.e) = cycleLastE σ c :=
    Prod.ext (cycleBotArc_getElem_zero hc) (cycleLastE_snd hc).symm
  have hlast : (bs[n - 1]'(Nat.sub_lt hn Nat.one_pos), IRSide.e) = cycleRightE σ c :=
    Prod.ext (cycleBotArc_getElem_last hc) (cycleRightE_snd hc).symm
  let z : ℕ → ℝ := fun j ↦ match j with
    | 0 => x (cycleFirstB σ c)
    | k + 1 => if hk : k < n then x (bs[k]'hk, .e) else x (cycleRightE σ c)
  have hz_lt : ∀ j < n, z j < z (j + 1) := fun j hj ↦ by
    cases j with
    | zero =>
      simp only [z, hn, ↓reduceDIte]
      have hlt := (hx (bs[0]'hn)).2; rwa [h0, apply_cycleLastE, ← h0] at hlt
    | succ k =>
      simp only [z, Nat.lt_of_succ_lt hj, hj, ↓reduceDIte]
      have hlt := (hx (bs[k + 1]'hj)).2; rwa [cycleBotArc_step hc hj] at hlt
  have htm : t < z n := by
    have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    conv_rhs => rw [show n = (n - 1) + 1 by omega]
    simp only [z, hn1, ↓reduceDIte]; rw [hlast]; exact ht.2
  obtain ⟨j, hj, h1, h2⟩ := exists_mem_Ico_of_strictMono_chain hn z hz_lt ht.1 htm
  refine ⟨bs[j]'hj, ((mem_cycleBotArc_iff hc).mp (List.getElem_mem hj)).symm, ?_,
    by simpa [z, hj] using h2⟩
  cases j with
  | zero => rw [h0, apply_cycleLastE]; exact h1
  | succ k => rw [cycleBotArc_step hc hj]; simpa [z, Nat.lt_of_succ_lt hj] using h1

/-- Unique membership among ending intervals: if `q` belongs to `ireEndInterval σ x α` and
`ireEndInterval σ x β`, then `α = β`. -/
theorem mem_ireEndInterval_unique (hx : IREEndpointPositive σ x) (htwo : IsTwoArcIRScheme σ)
    {q : IRPhaseSpace σ x} {α β : 𝒜} (hα : q ∈ ireEndInterval σ x α)
    (hβ : q ∈ ireEndInterval σ x β) : α = β := by
  by_contra hne
  exact Set.disjoint_left.mp
    (pairwiseDisjoint_ireEndInterval hx htwo (Set.mem_univ α) (Set.mem_univ β) hne) hα hβ

/-- Every point of `IRPhaseSpace σ x` belongs to a unique ending interval. -/
theorem existsUnique_mem_ireEndInterval (hx : IREEndpointPositive σ x)
    (htwo : IsTwoArcIRScheme σ) (q : IRPhaseSpace σ x) :
    ∃! α : 𝒜, q ∈ ireEndInterval σ x α := by
  have hq : q ∈ ⋃ α : 𝒜, ireEndInterval σ x α := by
    rw [iUnion_ireEndInterval_eq_univ hx htwo]; exact Set.mem_univ q
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hq
  exact ⟨α, hα, fun β hβ ↦ (mem_ireEndInterval_unique hx htwo hα hβ).symm⟩

/-- Piecewise linear shift map on `IRPhaseSpace σ x`, translating each beginning interval
`ireBeginInterval σ x α` onto `ireEndInterval σ x α` by `x (σ (α, .e)) - x (α, .b)`. -/
noncomputable def ireShiftMap (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (p : IRPhaseSpace σ x) : IRPhaseSpace σ x :=
  @dite _ (∃ α : 𝒜, p ∈ ireBeginInterval σ x α ∧
      p.2.val + (x (σ (α, .e)) - x (α, .b)) ∈
        ireCycleSegment σ x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e)))
    (Classical.propDecidable _)
    (fun h ↦ ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (Classical.choose h, .e),
      ⟨p.2.val + (x (σ (Classical.choose h, .e)) - x (Classical.choose h, .b)),
        (Classical.choose_spec h).2⟩⟩)
    (fun _ ↦ p)

/-- Inverse piecewise linear shift map on `IRPhaseSpace σ x`, translating each ending interval
`ireEndInterval σ x α` back onto `ireBeginInterval σ x α` by `x (α, .b) - x (σ (α, .e))`. -/
noncomputable def ireShiftInvMap (σ : IRScheme 𝒜) (x : IRLabel 𝒜 → ℝ)
    (q : IRPhaseSpace σ x) : IRPhaseSpace σ x :=
  @dite _ (∃ α : 𝒜, q ∈ ireEndInterval σ x α ∧
      q.2.val + (x (α, .b) - x (σ (α, .e))) ∈
        ireCycleSegment σ x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b)))
    (Classical.propDecidable _)
    (fun h ↦ ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (Classical.choose h, .b),
      ⟨q.2.val + (x (Classical.choose h, .b) - x (σ (Classical.choose h, .e))),
        (Classical.choose_spec h).2⟩⟩)
    (fun _ ↦ q)

/-- On `ireBeginInterval σ x α`, `ireShiftMap σ x` shifts into `ireEndInterval σ x α`. -/
theorem ireShiftMap_apply_of_mem_ireBeginInterval (hpos : IsPositiveIRE σ x)
    (htwo : IsTwoArcIRScheme σ) {p : IRPhaseSpace σ x} {α : 𝒜}
    (hp : p ∈ ireBeginInterval σ x α) :
    (ireShiftMap σ x p).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) ∧
      (ireShiftMap σ x p).2.val = p.2.val + (x (σ (α, .e)) - x (α, .b)) ∧
      ireShiftMap σ x p ∈ ireEndInterval σ x α := by
  have hall := hpos.1 α
  have hIco : p.2.val + (x (σ (α, .e)) - x (α, .b)) ∈ Set.Ico (x (σ (α, .e))) (x (α, .e)) :=
    ⟨by linarith [(mem_ireBeginInterval_iff.mp hp).2.1],
      by linarith [(mem_ireBeginInterval_iff.mp hp).2.2, hall]⟩
  have hbounds := cycleFirstB_le_apply_and_le_cycleRightE_of_mk_e hpos.endpointPositive
    (htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e))) rfl
  have hex : ∃ β : 𝒜, p ∈ ireBeginInterval σ x β ∧
      p.2.val + (x (σ (β, .e)) - x (β, .b)) ∈
        ireCycleSegment σ x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .e)) :=
    ⟨α, hp, ⟨le_trans hbounds.1 hIco.1, lt_of_lt_of_le hIco.2 hbounds.2⟩⟩
  have hmap : ireShiftMap σ x p =
      ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (Classical.choose hex, .e),
        ⟨p.2.val + (x (σ (Classical.choose hex, .e)) - x (Classical.choose hex, .b)),
          (Classical.choose_spec hex).2⟩⟩ := dite_eq_left hex
  have hα : Classical.choose hex = α :=
    mem_ireBeginInterval_unique hpos.endpointPositive htwo (Classical.choose_spec hex).1 hp
  have hfst : (ireShiftMap σ x p).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .e) := by
    rw [hmap]; dsimp; rw [hα]
  have hsnd : (ireShiftMap σ x p).2.val = p.2.val + (x (σ (α, .e)) - x (α, .b)) := by
    rw [hmap]; dsimp; rw [hα]
  exact ⟨hfst, hsnd, mem_ireEndInterval_iff.mpr ⟨hfst, by simpa only [hsnd] using hIco⟩⟩

/-- On `ireEndInterval σ x α`, `ireShiftInvMap σ x` shifts back into `ireBeginInterval σ x α`. -/
theorem ireShiftInvMap_apply_of_mem_ireEndInterval (hpos : IsPositiveIRE σ x)
    (htwo : IsTwoArcIRScheme σ) {q : IRPhaseSpace σ x} {α : 𝒜}
    (hq : q ∈ ireEndInterval σ x α) :
    (ireShiftInvMap σ x q).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) ∧
      (ireShiftInvMap σ x q).2.val = q.2.val + (x (α, .b) - x (σ (α, .e))) ∧
      ireShiftInvMap σ x q ∈ ireBeginInterval σ x α := by
  have hall := hpos.1 α
  have hIco : q.2.val + (x (α, .b) - x (σ (α, .e))) ∈ Set.Ico (x (α, .b)) (x (σ (α, .b))) :=
    ⟨by linarith [(mem_ireEndInterval_iff.mp hq).2.1],
      by linarith [(mem_ireEndInterval_iff.mp hq).2.2, hall]⟩
  have hbounds := cycleFirstB_le_and_apply_le_cycleRightE_of_mk_b hpos.endpointPositive
    (htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b))) rfl
  have hex : ∃ β : 𝒜, q ∈ ireEndInterval σ x β ∧
      q.2.val + (x (β, .b) - x (σ (β, .e))) ∈
        ireCycleSegment σ x (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .b)) :=
    ⟨α, hq, ⟨le_trans hbounds.1 hIco.1, lt_of_lt_of_le hIco.2 hbounds.2⟩⟩
  have hmap : ireShiftInvMap σ x q =
      ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (Classical.choose hex, .b),
        ⟨q.2.val + (x (Classical.choose hex, .b) - x (σ (Classical.choose hex, .e))),
          (Classical.choose_spec hex).2⟩⟩ := dite_eq_left hex
  have hα : Classical.choose hex = α :=
    mem_ireEndInterval_unique hpos.endpointPositive htwo (Classical.choose_spec hex).1 hq
  have hfst : (ireShiftInvMap σ x q).1 = Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) := by
    rw [hmap]; dsimp; rw [hα]
  have hsnd : (ireShiftInvMap σ x q).2.val = q.2.val + (x (α, .b) - x (σ (α, .e))) := by
    rw [hmap]; dsimp; rw [hα]
  exact ⟨hfst, hsnd, mem_ireBeginInterval_iff.mpr ⟨hfst, by simpa only [hsnd] using hIco⟩⟩

/-- `ireShiftInvMap σ x` is a left inverse to `ireShiftMap σ x` for any positive two-arc IRE. -/
theorem ireShiftInvMap_ireShiftMap (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ)
    (p : IRPhaseSpace σ x) : ireShiftInvMap σ x (ireShiftMap σ x p) = p := by
  obtain ⟨α, hp, -⟩ := existsUnique_mem_ireBeginInterval hpos.endpointPositive htwo p
  obtain ⟨_, hsnd, hmem⟩ := ireShiftMap_apply_of_mem_ireBeginInterval hpos htwo hp
  obtain ⟨hfst', hsnd', _⟩ := ireShiftInvMap_apply_of_mem_ireEndInterval hpos htwo hmem
  exact irPhaseSpace_ext (hfst'.trans (mem_ireBeginInterval_iff.mp hp).1.symm)
    (by rw [hsnd', hsnd]; ring)

/-- `ireShiftInvMap σ x` is a right inverse to `ireShiftMap σ x` for any positive two-arc IRE. -/
theorem ireShiftMap_ireShiftInvMap (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ)
    (q : IRPhaseSpace σ x) : ireShiftMap σ x (ireShiftInvMap σ x q) = q := by
  obtain ⟨α, hq, -⟩ := existsUnique_mem_ireEndInterval hpos.endpointPositive htwo q
  obtain ⟨_, hsnd, hmem⟩ := ireShiftInvMap_apply_of_mem_ireEndInterval hpos htwo hq
  obtain ⟨hfst', hsnd', _⟩ := ireShiftMap_apply_of_mem_ireBeginInterval hpos htwo hmem
  exact irPhaseSpace_ext (hfst'.trans (mem_ireEndInterval_iff.mp hq).1.symm)
    (by rw [hsnd', hsnd]; ring)

/-- The piecewise linear shift map `ireShiftMap σ x` of a positive two-arc IRE `(σ, x)` is a
bijection on `IRPhaseSpace σ x`. -/
theorem bijective_ireShiftMap (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ) :
    Function.Bijective (ireShiftMap σ x) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨ireShiftInvMap σ x, ireShiftInvMap_ireShiftMap hpos htwo, ireShiftMap_ireShiftInvMap hpos htwo⟩

/-- Bundled equivalence on `IRPhaseSpace σ x` induced by `ireShiftMap σ x` and
`ireShiftInvMap σ x`. -/
@[expose] noncomputable def ireShiftEquiv (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ) :
    IRPhaseSpace σ x ≃ IRPhaseSpace σ x where
  toFun := ireShiftMap σ x
  invFun := ireShiftInvMap σ x
  left_inv := ireShiftInvMap_ireShiftMap hpos htwo
  right_inv := ireShiftMap_ireShiftInvMap hpos htwo

@[simp] theorem ireShiftEquiv_apply (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ)
    (p : IRPhaseSpace σ x) : ireShiftEquiv hpos htwo p = ireShiftMap σ x p := rfl

@[simp] theorem ireShiftEquiv_symm_apply (hpos : IsPositiveIRE σ x) (htwo : IsTwoArcIRScheme σ)
    (q : IRPhaseSpace σ x) : (ireShiftEquiv hpos htwo).symm q = ireShiftInvMap σ x q := rfl
end PhaseSpacePartition
end PhaseSpace

/-! ### 3. Concrete benchmark witnesses -/

section Witnesses

private theorem sameCycle_of_apply_eq {α : Type*} {σ : Equiv.Perm α} {x y : α}
    (h : σ x = y) : σ.SameCycle x y := ⟨1, by simpa using h⟩

/-- Classical 2-interval exchange scheme `[(0, 1); (1, 0)]` with single 4-cycle
`((0, .b), (1, .b), (0, .e), (1, .e))`. -/
@[expose] def fin2ExchangeScheme : IRScheme (Fin 2) where
  toFun | (0, .b) => (1, .b) | (1, .b) => (0, .e) | (0, .e) => (1, .e) | (1, .e) => (0, .b)
  invFun | (1, .b) => (0, .b) | (0, .e) => (1, .b) | (1, .e) => (0, .e) | (0, .b) => (1, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- Positive endpoint vector for `fin2ExchangeScheme` with lengths `v₀ = 1`, `v₁ = 2`. -/
@[expose] def fin2ExchangeEndpoints : IRLabel (Fin 2) → ℝ
  | (0, .b) => 0 | (1, .b) => 1 | (0, .e) => 3 | (1, .e) => 2

/-- Positive endpoint vector for `dualIRScheme fin2ExchangeScheme`. -/
@[expose] def fin2ExchangeDualEndpoints : IRLabel (Fin 2) → ℝ
  | (1, .b) => 0 | (0, .b) => 2 | (1, .e) => 3 | (0, .e) => 1

/-- `fin2ExchangeEndpoints` gives a positive IRE for `fin2ExchangeScheme`. -/
theorem isPositiveIRE_fin2ExchangeScheme :
    IsPositiveIRE fin2ExchangeScheme fin2ExchangeEndpoints := by
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩ <;>
    fin_cases α <;> norm_num [ireLength_def, fin2ExchangeScheme, fin2ExchangeEndpoints]

/-- `fin2ExchangeDualEndpoints` gives a positive IRE for `dualIRScheme fin2ExchangeScheme`. -/
theorem isPositiveIRE_dual_fin2ExchangeScheme :
    IsPositiveIRE (dualIRScheme fin2ExchangeScheme) fin2ExchangeDualEndpoints := by
  refine ⟨fun α ↦ ?_, fun α ↦ ?_⟩ <;> fin_cases α <;>
    norm_num [ireLength_def, dualIRScheme_apply, fin2ExchangeScheme, fin2ExchangeDualEndpoints]

/-- `fin2ExchangeScheme` is a two-arc scheme. -/
theorem isTwoArcIRScheme_fin2ExchangeScheme : IsTwoArcIRScheme fin2ExchangeScheme := fun c ↦ by
  induction c using Quotient.inductionOn with
  | _ l =>
    have h0b : fin2ExchangeScheme.SameCycle (0, .b) (1, .b) := sameCycle_of_apply_eq rfl
    have h1b : fin2ExchangeScheme.SameCycle (1, .b) (0, .e) := sameCycle_of_apply_eq rfl
    have h0e : fin2ExchangeScheme.SameCycle (0, .e) (1, .e) := sameCycle_of_apply_eq rfl
    have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) l =
        Quotient.mk (Equiv.Perm.SameCycle.setoid fin2ExchangeScheme) (0, .b) := by
      rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> dsimp
      · exact Quotient.sound (h0b.trans h1b).symm
      · exact Quotient.sound h0b.symm
      · exact Quotient.sound (h0b.trans (h1b.trans h0e)).symm
    rw [hmk, isTwoArcIRCycle_iff_existsUnique_transition]
    refine ⟨(1, .b), ⟨Quotient.sound h0b.symm, rfl, rfl⟩, fun u ⟨_, hub, hue⟩ ↦ ?_⟩
    rcases u with ⟨i, s⟩; fin_cases i <;> cases s <;> simp_all [fin2ExchangeScheme]

/-- `dualIRScheme fin2ExchangeScheme` is a two-arc scheme. -/
theorem isTwoArcIRScheme_dual_fin2ExchangeScheme :
    IsTwoArcIRScheme (dualIRScheme fin2ExchangeScheme) := fun c ↦ by
  induction c using Quotient.inductionOn with
  | _ l =>
    have h1b : (dualIRScheme fin2ExchangeScheme).SameCycle (1, .b) (0, .b) :=
      sameCycle_of_apply_eq rfl
    have h0b : (dualIRScheme fin2ExchangeScheme).SameCycle (0, .b) (1, .e) :=
      sameCycle_of_apply_eq rfl
    have h1e : (dualIRScheme fin2ExchangeScheme).SameCycle (1, .e) (0, .e) :=
      sameCycle_of_apply_eq rfl
    have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin2ExchangeScheme)) l =
        Quotient.mk (Equiv.Perm.SameCycle.setoid (dualIRScheme fin2ExchangeScheme)) (1, .b) := by
      rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> dsimp
      · exact Quotient.sound h1b.symm
      · exact Quotient.sound (h1b.trans (h0b.trans h1e)).symm
      · exact Quotient.sound (h1b.trans h0b).symm
    rw [hmk, isTwoArcIRCycle_iff_existsUnique_transition]
    refine ⟨(0, .b), ⟨Quotient.sound h1b.symm, rfl, rfl⟩, fun u ⟨_, hub, hue⟩ ↦ ?_⟩
    rcases u with ⟨i, s⟩
    fin_cases i <;> cases s <;> simp_all [dualIRScheme_apply, fin2ExchangeScheme]

/-- **Positive rotational benchmark witness:** `fin2ExchangeScheme` is a rotational IET scheme. -/
theorem isRotationalIRScheme_fin2ExchangeScheme : IsRotationalIRScheme fin2ExchangeScheme :=
  ⟨⟨⟨fin2ExchangeEndpoints, isPositiveIRE_fin2ExchangeScheme⟩, isTwoArcIRScheme_fin2ExchangeScheme⟩,
    ⟨⟨fin2ExchangeDualEndpoints, isPositiveIRE_dual_fin2ExchangeScheme⟩,
      isTwoArcIRScheme_dual_fin2ExchangeScheme⟩⟩

/-- Two-arc IRE scheme on `Fin 3` with cycles `((0, .b), (1, .b), (0, .e))` and
`((2, .b), (2, .e), (1, .e))`, which is non-positive because the first cycle forces `v₁ = 0`. -/
@[expose] def fin3NonPosTwoArcScheme : IRScheme (Fin 3) where
  toFun
    | (0, .b) => (1, .b) | (1, .b) => (0, .e) | (0, .e) => (0, .b)
    | (2, .b) => (2, .e) | (2, .e) => (1, .e) | (1, .e) => (2, .b)
  invFun
    | (1, .b) => (0, .b) | (0, .e) => (1, .b) | (0, .b) => (0, .e)
    | (2, .e) => (2, .b) | (1, .e) => (2, .e) | (2, .b) => (1, .e)
  left_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl
  right_inv l := by rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

private def fin3CycleInv : IRLabel (Fin 3) → Bool
  | (0, .b) | (1, .b) | (0, .e) => true
  | (2, .b) | (2, .e) | (1, .e) => false

private theorem fin3CycleInv_apply (l : IRLabel (Fin 3)) :
    fin3CycleInv (fin3NonPosTwoArcScheme l) = fin3CycleInv l := by
  rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

/-- `fin3NonPosTwoArcScheme` is a two-arc IRE scheme. -/
theorem isTwoArcIRScheme_fin3NonPosTwoArcScheme : IsTwoArcIRScheme fin3NonPosTwoArcScheme :=
  fun c ↦ by
    induction c using Quotient.inductionOn with
    | _ l =>
      have h0b : fin3NonPosTwoArcScheme.SameCycle (0, .b) (1, .b) := sameCycle_of_apply_eq rfl
      have h1b : fin3NonPosTwoArcScheme.SameCycle (1, .b) (0, .e) := sameCycle_of_apply_eq rfl
      have h2b : fin3NonPosTwoArcScheme.SameCycle (2, .b) (2, .e) := sameCycle_of_apply_eq rfl
      have h2e : fin3NonPosTwoArcScheme.SameCycle (2, .e) (1, .e) := sameCycle_of_apply_eq rfl
      have hcase : Quotient.mk (Equiv.Perm.SameCycle.setoid fin3NonPosTwoArcScheme) l =
            Quotient.mk (Equiv.Perm.SameCycle.setoid fin3NonPosTwoArcScheme) (0, .b) ∨
          Quotient.mk (Equiv.Perm.SameCycle.setoid fin3NonPosTwoArcScheme) l =
            Quotient.mk (Equiv.Perm.SameCycle.setoid fin3NonPosTwoArcScheme) (2, .b) := by
        rcases l with ⟨i, s⟩; fin_cases i <;> cases s <;> dsimp
        · exact Or.inl rfl
        · exact Or.inl (Quotient.sound (h0b.trans h1b).symm)
        · exact Or.inl (Quotient.sound h0b.symm)
        · exact Or.inr (Quotient.sound (h2b.trans h2e).symm)
        · exact Or.inr rfl
        · exact Or.inr (Quotient.sound h2b.symm)
      rcases hcase with hc | hc <;> rw [hc, isTwoArcIRCycle_iff_existsUnique_transition]
      · refine ⟨(1, .b), ⟨Quotient.sound h0b.symm, rfl, rfl⟩, fun u ⟨hu, hub, hue⟩ ↦ ?_⟩
        have hbool := (Quotient.exact hu).apply_eq_of_apply_eq fin3CycleInv_apply
        rcases u with ⟨i, s⟩; fin_cases i <;> cases s <;> simp_all [fin3NonPosTwoArcScheme,
          fin3CycleInv]
      · refine ⟨(2, .b), ⟨rfl, rfl, rfl⟩, fun u ⟨hu, hub, hue⟩ ↦ ?_⟩
        have hbool := (Quotient.exact hu).apply_eq_of_apply_eq fin3CycleInv_apply
        rcases u with ⟨i, s⟩; fin_cases i <;> cases s <;> simp_all [fin3NonPosTwoArcScheme,
          fin3CycleInv]

/-- **Negative sharpness witness:** `fin3NonPosTwoArcScheme` is a two-arc scheme that admits no
positive endpoint vector (hence is not an IET scheme). -/
theorem not_isPositiveIRScheme_fin3NonPosTwoArcScheme :
    ¬ IsPositiveIRScheme fin3NonPosTwoArcScheme := by
  rintro ⟨x, hall, hpos⟩
  have h0 : x (1, .b) - x (0, .b) = x (0, .e) - x (0, .b) := hall 0
  have h1 : 0 < x (0, .e) - x (1, .b) := hpos 1
  linarith

end Witnesses

end Dynamics
