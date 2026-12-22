module

public import PaperLib.Dynamics.Interval.Rearrangement.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.Perm.Basic

/-!
# Two-Arc Cycles, Spatial Arc Lists, and Interval Exchange / Rotational Schemes

This module develops the topological two-arc condition on cycles of an interval rearrangement
scheme $\sigma$, canonical extremal endpoints of two-arc cycles, ordered spatial lists of beginning
and ending labels (`Dynamics.cycleTopArc` and `Dynamics.cycleBotArc`), and interval exchange
(`Dynamics.IsIETScheme`) and rotational (`Dynamics.IsRotationalIRScheme`) schemes.

## Main declarations

- `Dynamics.IsTwoArcIRCycle`, `Dynamics.IsTwoArcIRScheme`,
  `Dynamics.isTwoArcIRCycle_iff_existsUnique_transition`: two-arc cycle and scheme predicates.
- `Dynamics.cycleLastB`, `Dynamics.cycleFirstB`, `Dynamics.cycleLastE`, `Dynamics.cycleRightE`,
  `Dynamics.cycleLastB_spec`, `Dynamics.cycleLastB_eq`, `Dynamics.cycleFirstB_spec`,
  `Dynamics.cycleFirstB_eq`, `Dynamics.cycleLastE_eq`, `Dynamics.cycleRightE_eq`: canonical
  extremal labels of a two-arc cycle and their uniqueness theorems.
- `Dynamics.cycleTopArc`, `Dynamics.cycleBotArc`, `Dynamics.cycleTopArc_ne_nil`,
  `Dynamics.cycleBotArc_ne_nil`, `Dynamics.nodup_cycleTopArc`, `Dynamics.nodup_cycleBotArc`,
  `Dynamics.cycleTopArc_getElem_zero`, `Dynamics.cycleTopArc_getElem_last`,
  `Dynamics.cycleBotArc_getElem_zero`, `Dynamics.cycleBotArc_getElem_last`,
  `Dynamics.cycleTopArc_step`, `Dynamics.cycleBotArc_step`, `Dynamics.mem_cycleTopArc_iff`,
  `Dynamics.mem_cycleBotArc_iff`, `Dynamics.isTwoArcIRCycle_iff_exists_arcs`: ordered spatial arcs.
- `Dynamics.IsIETScheme`, `Dynamics.IsRotationalIRScheme`,
  `Dynamics.isRotationalIRScheme_dual_iff`: interval exchange and rotational IRE schemes.
- `Dynamics.fin2AlternatingScheme`, `Dynamics.isPositiveIRScheme_fin2AlternatingScheme`,
  `Dynamics.not_isTwoArcIRScheme_fin2AlternatingScheme`, `Dynamics.isIETScheme_unitSwapScheme`,
  `Dynamics.not_isRotationalIRScheme_unitSwapScheme`: separating scheme witnesses.

Classical interval exchange and interval rearrangement theory following M. Keane, *Math. Z.* 141
(1975), 25--31; G. Rauzy, *Acta Arith.* 34 (1979), 315--328; W. A. Veech, *Ann. of Math.* 115
(1982), 201--242; A. Teplinsky, *Ukrainian Math. J.* 75 (2023), 282--304; and A. Teplinsky,
*Ukrainian Math. J.* 76 (2024), 501--521. Matches.

## References

* Alexey Teplinsky, *Linear-fractional rotational interval exchange transformations*,
  arXiv:2609.40261 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

/-! ### 1. Two-arc cycles and canonical extremal endpoints -/

section TwoArc
variable {𝒜 : Type*}

/-- A cycle `c` of `σ` is a *two-arc cycle* if it contains a `.b` label, an `.e` label, and a
unique transition `u` in `c` with `u.2 = .b` and `(σ u).2 = .e`. -/
@[expose] def IsTwoArcIRCycle (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : Prop :=
  (∃ x : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = c ∧ x.2 = .b) ∧
    (∃ y : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y = c ∧ y.2 = .e) ∧
    ∃! u : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ u).2 = .e

theorem isTwoArcIRCycle_def (σ : IRScheme 𝒜) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    IsTwoArcIRCycle σ c =
      ((∃ x : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = c ∧ x.2 = .b) ∧
        (∃ y : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y = c ∧ y.2 = .e) ∧
        ∃! u : IRLabel 𝒜,
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ u).2 = .e) := rfl

theorem isTwoArcIRCycle_iff (σ : IRScheme 𝒜) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    IsTwoArcIRCycle σ c ↔
      (∃ x : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = c ∧ x.2 = .b) ∧
        (∃ y : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y = c ∧ y.2 = .e) ∧
        ∃! u : IRLabel 𝒜,
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ u).2 = .e := Iff.rfl

/-- An IRE scheme `σ` is a *two-arc scheme* if every cycle of `σ` is a two-arc cycle. -/
@[expose] def IsTwoArcIRScheme (σ : IRScheme 𝒜) : Prop :=
  ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), IsTwoArcIRCycle σ c

theorem isTwoArcIRScheme_def (σ : IRScheme 𝒜) :
    IsTwoArcIRScheme σ = ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), IsTwoArcIRCycle σ c := rfl

theorem isTwoArcIRScheme_iff (σ : IRScheme 𝒜) :
    IsTwoArcIRScheme σ ↔ ∀ c : Quotient (Equiv.Perm.SameCycle.setoid σ), IsTwoArcIRCycle σ c :=
  Iff.rfl

/-- A cycle is two-arc if and only if it has a unique `.b → .e` transition. -/
theorem isTwoArcIRCycle_iff_existsUnique_transition (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    IsTwoArcIRCycle σ c ↔
      ∃! u : IRLabel 𝒜,
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ u).2 = .e := by
  refine ⟨fun hc ↦ hc.2.2, fun ⟨u, hu, huniq⟩ ↦ ?_⟩
  have hσu : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ u) = c := by
    rw [← hu.1]
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ u))
  exact ⟨⟨u, hu.1, hu.2.1⟩, ⟨σ u, hσu, hu.2.2⟩, ⟨u, hu, huniq⟩⟩

/-- Canonical last `.b` element $\alpha_m\mathrm{b}$ of a two-arc cycle `c`. -/
@[expose] noncomputable def cycleLastB (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : IRLabel 𝒜 :=
  @dite _ (∃ u : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ u).2 = .e)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ c.out)

/-- Canonical first `.b` element $\alpha_1\mathrm{b}$ of a two-arc cycle `c`. -/
@[expose] noncomputable def cycleFirstB (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : IRLabel 𝒜 :=
  @dite _ (∃ u : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c ∧ u.2 = .b ∧ (σ⁻¹ u).2 = .e)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ c.out)

/-- Canonical last `.e` element $\beta_1\mathrm{e} = \sigma^{-1}(\alpha_1\mathrm{b})$ in cycle
order (the leftmost `.e` endpoint spatially). -/
@[expose] noncomputable def cycleLastE (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : IRLabel 𝒜 := σ⁻¹ (cycleFirstB σ c)

/-- Canonical first `.e` element $\beta_n\mathrm{e} = \sigma(\alpha_m\mathrm{b})$ in cycle order
(the rightmost `.e` endpoint spatially). -/
@[expose] noncomputable def cycleRightE (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : IRLabel 𝒜 := σ (cycleLastB σ c)

theorem cycleLastE_def (σ : IRScheme 𝒜) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    cycleLastE σ c = σ⁻¹ (cycleFirstB σ c) := rfl

theorem cycleRightE_def (σ : IRScheme 𝒜) (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    cycleRightE σ c = σ (cycleLastB σ c) := rfl

@[simp] theorem symm_cycleRightE (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    σ⁻¹ (cycleRightE σ c) = cycleLastB σ c := σ.symm_apply_apply (cycleLastB σ c)

@[simp] theorem apply_cycleLastE (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    σ (cycleLastE σ c) = cycleFirstB σ c := σ.apply_symm_apply (cycleFirstB σ c)

section ExtremalProps
variable {σ : IRScheme 𝒜} {c : Quotient (Equiv.Perm.SameCycle.setoid σ)}

/-- Specification of `cycleLastB σ c` on a two-arc cycle. -/
theorem cycleLastB_spec (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleLastB σ c) = c ∧
      (cycleLastB σ c).2 = .b ∧ (σ (cycleLastB σ c)).2 = .e := by
  obtain ⟨u, hu, -⟩ := hc.2.2
  have hex : ∃ w : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c ∧ w.2 = .b ∧ (σ w).2 = .e := ⟨u, hu⟩
  rw [cycleLastB, dite_eq_left hex]; exact Classical.choose_spec hex

/-- `cycleLastB σ c` belongs to cycle `c`. -/
theorem cycleLastB_mk (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleLastB σ c) = c := (cycleLastB_spec hc).1

/-- `cycleLastB σ c` is a beginning label. -/
theorem cycleLastB_snd (hc : IsTwoArcIRCycle σ c) : (cycleLastB σ c).2 = .b :=
  (cycleLastB_spec hc).2.1

/-- Applying `σ` to `cycleLastB σ c` yields an ending label. -/
theorem apply_cycleLastB_snd (hc : IsTwoArcIRCycle σ c) : (σ (cycleLastB σ c)).2 = .e :=
  (cycleLastB_spec hc).2.2

/-- Uniqueness of `cycleLastB σ c` as the `.b → .e` transition label in `c`. -/
theorem cycleLastB_eq (hc : IsTwoArcIRCycle σ c) {u : IRLabel 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u = c)
    (hb : u.2 = .b) (he : (σ u).2 = .e) : cycleLastB σ c = u :=
  hc.2.2.unique (cycleLastB_spec hc) ⟨hmk, hb, he⟩

/-- `cycleRightE σ c` belongs to cycle `c`. -/
theorem cycleRightE_mk (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleRightE σ c) = c := by
  conv_rhs => rw [← cycleLastB_mk hc]
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ _))

/-- `cycleRightE σ c` is an ending label. -/
theorem cycleRightE_snd (hc : IsTwoArcIRCycle σ c) : (cycleRightE σ c).2 = .e :=
  apply_cycleLastB_snd hc

/-- Uniqueness of `cycleRightE σ c` as the `.e` label in `c` whose predecessor is `.b`. -/
theorem cycleRightE_eq (hc : IsTwoArcIRCycle σ c) {w : IRLabel 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c)
    (he : w.2 = .e) (hb : (σ⁻¹ w).2 = .b) : cycleRightE σ c = w := by
  have humk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ⁻¹ w) = c := by
    rw [← hmk]; exact Quotient.sound ⟨1, by simp⟩
  rw [cycleRightE_def, cycleLastB_eq hc humk hb (by simpa using he)]; simp
end ExtremalProps

private theorem exists_side_transition {P : ℕ → IRSide} {s₁ s₂ : IRSide} (hne : s₁ ≠ s₂) :
    ∀ {n : ℕ}, P 0 = s₁ → P n = s₂ → ∃ k < n, P k = s₁ ∧ P (k + 1) = s₂
  | 0, h0, hn => absurd (h0.symm.trans hn) hne
  | n + 1, h0, hn => by
    have htwo : P n = s₁ ∨ P n = s₂ := by cases P n <;> cases s₁ <;> cases s₂ <;> simp_all
    rcases htwo with h1 | h2
    · exact ⟨n, Nat.lt_succ_self n, h1, hn⟩
    · obtain ⟨k, hk, hk1, hk2⟩ := exists_side_transition hne h0 h2
      exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk2⟩

private theorem perm_pow_getElem_of_step {α : Type*} (σ : Equiv.Perm α) (L : List α)
    (hLpos : 0 < L.length)
    (hstep : ∀ i (hi : i < L.length), σ (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos))
    (k : ℕ) : (σ ^ k) (L[0]'hLpos) = L[k % L.length]'(Nat.mod_lt _ hLpos) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hLpos]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]; congr 1; simp [Nat.add_mod]

section FiniteTwoArc
variable [Finite 𝒜] {σ : IRScheme 𝒜} {c : Quotient (Equiv.Perm.SameCycle.setoid σ)}

/-- On a finite alphabet, every two-arc cycle has a unique first `.b` label (`v.2 = .b` and
`(σ⁻¹ v).2 = .e`), proved via `Equiv.Perm.card_filter_not_and_apply_eq`. -/
theorem IsTwoArcIRCycle.existsUnique_firstB (hc : IsTwoArcIRCycle σ c) :
    ∃! v : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v = c ∧ v.2 = .b ∧ (σ⁻¹ v).2 = .e := by
  classical
  have _instF : Fintype (IRLabel 𝒜) := Fintype.ofFinite _
  let p : IRLabel 𝒜 → Prop := fun l ↦
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l = c ∧ l.2 = .b
  have hmk_step (l : IRLabel 𝒜) :
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (σ l) =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l :=
    Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ l))
  have hrhs : (Finset.univ.filter fun l : IRLabel 𝒜 ↦ ¬p (σ l) ∧ p l) = {cycleLastB σ c} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, p]
    refine ⟨fun ⟨hnot, hmk, hb⟩ ↦ ?_, fun h ↦ ?_⟩
    · cases hs : (σ l).2
      · exact absurd ⟨(hmk_step l).trans hmk, hs⟩ hnot
      · exact (cycleLastB_eq hc hmk hb hs).symm
    · subst h; refine ⟨fun ⟨_, hb⟩ ↦ ?_, cycleLastB_mk hc, cycleLastB_snd hc⟩
      have he := apply_cycleLastB_snd hc; rw [hb] at he; cases he
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
    (by rw [Equiv.Perm.card_filter_not_and_apply_eq σ p, hrhs, Finset.card_singleton])
  have hwmem : ¬p w ∧ p (σ w) := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (hw ▸ Finset.mem_singleton_self w : w ∈ Finset.univ.filter _)
  have hw_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c :=
    (hmk_step w).symm.trans hwmem.2.1
  have hw_e : w.2 = .e := by cases hs : w.2 <;> [exact absurd ⟨hw_mk, hs⟩ hwmem.1; rfl]
  refine ⟨σ w, ⟨(hmk_step w).trans hw_mk, hwmem.2.2, by simpa using hw_e⟩,
    fun v ⟨hvmk, hvb, hv⟩ ↦ ?_⟩
  have hvin : σ⁻¹ v ∈ Finset.univ.filter fun l : IRLabel 𝒜 ↦ ¬p l ∧ p (σ l) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
    refine ⟨fun ⟨_, hb⟩ ↦ ?_, by simpa using hvmk, by simpa using hvb⟩
    rw [hb] at hv; cases hv
  exact ((Equiv.eq_symm_apply σ).mp (Finset.mem_singleton.mp (hw ▸ hvin)).symm).symm

/-- Specification of `cycleFirstB σ c` on a two-arc cycle of a finite alphabet. -/
theorem cycleFirstB_spec (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleFirstB σ c) = c ∧
      (cycleFirstB σ c).2 = .b ∧ (σ⁻¹ (cycleFirstB σ c)).2 = .e := by
  obtain ⟨v, hv, -⟩ := hc.existsUnique_firstB
  have hex : ∃ w : IRLabel 𝒜,
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c ∧ w.2 = .b ∧ (σ⁻¹ w).2 = .e := ⟨v, hv⟩
  rw [cycleFirstB, dite_eq_left hex]; exact Classical.choose_spec hex

/-- `cycleFirstB σ c` belongs to cycle `c`. -/
theorem cycleFirstB_mk (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleFirstB σ c) = c := (cycleFirstB_spec hc).1

/-- `cycleFirstB σ c` is a beginning label. -/
theorem cycleFirstB_snd (hc : IsTwoArcIRCycle σ c) : (cycleFirstB σ c).2 = .b :=
  (cycleFirstB_spec hc).2.1

/-- Applying `σ⁻¹` to `cycleFirstB σ c` yields an ending label. -/
theorem symm_cycleFirstB_snd (hc : IsTwoArcIRCycle σ c) : (σ⁻¹ (cycleFirstB σ c)).2 = .e :=
  (cycleFirstB_spec hc).2.2

/-- Uniqueness of `cycleFirstB σ c`. -/
theorem cycleFirstB_eq (hc : IsTwoArcIRCycle σ c) {v : IRLabel 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) v = c)
    (hb : v.2 = .b) (he : (σ⁻¹ v).2 = .e) : cycleFirstB σ c = v :=
  hc.existsUnique_firstB.unique (cycleFirstB_spec hc) ⟨hmk, hb, he⟩

/-- `cycleLastE σ c` belongs to cycle `c`. -/
theorem cycleLastE_mk (hc : IsTwoArcIRCycle σ c) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (cycleLastE σ c) = c := by
  conv_rhs => rw [← cycleFirstB_mk hc]
  rw [cycleLastE_def]; exact Quotient.sound ⟨(1 : ℤ), by simp⟩

/-- `cycleLastE σ c` is an ending label. -/
theorem cycleLastE_snd (hc : IsTwoArcIRCycle σ c) : (cycleLastE σ c).2 = .e :=
  symm_cycleFirstB_snd hc

/-- Uniqueness of `cycleLastE σ c` as the `.e → .b` transition label in `c`. -/
theorem cycleLastE_eq (hc : IsTwoArcIRCycle σ c) {w : IRLabel 𝒜}
    (hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c)
    (he : w.2 = .e) (hb : (σ w).2 = .b) : cycleLastE σ c = w := by
  rw [cycleLastE_def]; apply Equiv.Perm.inv_eq_iff_eq.mpr
  refine cycleFirstB_eq hc ?_ hb (by simpa using he)
  rw [← hmk]
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ w))

end FiniteTwoArc

/-! ### 2. Spatial top and bottom arc lists -/

private noncomputable def walkLen (τ : IRScheme 𝒜) (u₀ u₁ : IRLabel 𝒜)
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) : ℕ :=
  @Nat.find (fun k ↦ (τ ^ k) u₀ = u₁) (Classical.decPred _) h

private noncomputable def walkArc (τ : IRScheme 𝒜) (u₀ u₁ : IRLabel 𝒜) : List 𝒜 :=
  @dite (List 𝒜) (∃ k : ℕ, (τ ^ k) u₀ = u₁) (Classical.propDecidable _)
    (fun h ↦ (List.range (walkLen τ u₀ u₁ h + 1)).map fun k ↦ ((τ ^ k) u₀).1) (fun _ ↦ [])

/-- Ordered list `[α₁, …, αₘ]` of beginning labels along a two-arc cycle `c` spatially. -/
noncomputable def cycleTopArc (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : List 𝒜 :=
  walkArc σ (cycleFirstB σ c) (cycleLastB σ c)

/-- Ordered list `[β₁, …, βₙ]` of ending labels along a two-arc cycle `c` spatially. -/
noncomputable def cycleBotArc (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) : List 𝒜 :=
  walkArc σ⁻¹ (cycleLastE σ c) (cycleRightE σ c)

private theorem walkLen_spec {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜}
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) : (τ ^ walkLen τ u₀ u₁ h) u₀ = u₁ :=
  @Nat.find_spec _ (Classical.decPred _) h

private theorem walkLen_min {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜}
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) {m : ℕ} (hm : m < walkLen τ u₀ u₁ h) : (τ ^ m) u₀ ≠ u₁ :=
  @Nat.find_min _ (Classical.decPred _) h m hm

private theorem walkArc_eq {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜} (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) :
    walkArc τ u₀ u₁ = (List.range (walkLen τ u₀ u₁ h + 1)).map fun k ↦ ((τ ^ k) u₀).1 :=
  dite_eq_left h

private theorem walkArc_ne_nil {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜}
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) : walkArc τ u₀ u₁ ≠ [] := by rw [walkArc_eq h]; simp

private theorem walkArc_getElem_zero {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜}
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) :
    (walkArc τ u₀ u₁)[0]'(List.length_pos_of_ne_nil (walkArc_ne_nil h)) = u₀.1 := by
  simp_rw [walkArc_eq h]; simp

private theorem walkArc_getElem_last {τ : IRScheme 𝒜} {u₀ u₁ : IRLabel 𝒜}
    (h : ∃ k : ℕ, (τ ^ k) u₀ = u₁) :
    (walkArc τ u₀ u₁)[(walkArc τ u₀ u₁).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (walkArc_ne_nil h)) Nat.one_pos) = u₁.1 := by
  simp_rw [walkArc_eq h]; simp [walkLen_spec h]

private theorem walkArc_snd_eq {τ : IRScheme 𝒜} {s : IRSide} {u₀ u₁ : IRLabel 𝒜}
    (hreach : ∃ k : ℕ, (τ ^ k) u₀ = u₁) (hu₀ : u₀.2 = s)
    (htrans : ∀ j < walkLen τ u₀ u₁ hreach, ((τ ^ j) u₀).2 = s →
      ((τ ^ (j + 1)) u₀).2 = s.flip → (τ ^ j) u₀ = u₁)
    {j : ℕ} (hj : j ≤ walkLen τ u₀ u₁ hreach) : ((τ ^ j) u₀).2 = s := by
  by_contra hne
  have hflip : ((τ ^ j) u₀).2 = s.flip := by
    cases hs : s <;> cases hj' : ((τ ^ j) u₀).2 <;> simp_all
  obtain ⟨i, hilt, his, hisf⟩ := exists_side_transition (P := fun t ↦ ((τ ^ t) u₀).2)
    s.self_ne_flip hu₀ hflip
  exact walkLen_min hreach (lt_of_lt_of_le hilt hj) (htrans i (lt_of_lt_of_le hilt hj) his hisf)

private theorem walkArc_nodup {τ : IRScheme 𝒜} {s : IRSide} {u₀ u₁ : IRLabel 𝒜}
    (hreach : ∃ k : ℕ, (τ ^ k) u₀ = u₁) (hu₀ : u₀.2 = s)
    (htrans : ∀ j < walkLen τ u₀ u₁ hreach, ((τ ^ j) u₀).2 = s →
      ((τ ^ (j + 1)) u₀).2 = s.flip → (τ ^ j) u₀ = u₁) : (walkArc τ u₀ u₁).Nodup := by
  rw [walkArc_eq hreach, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj hij
  rw [List.mem_range] at hi hj
  have hsi := walkArc_snd_eq hreach hu₀ htrans (Nat.lt_succ_iff.mp hi)
  have hsj := walkArc_snd_eq hreach hu₀ htrans (Nat.lt_succ_iff.mp hj)
  have hlt_absurd (a b : ℕ) (hb : b ≤ walkLen τ u₀ u₁ hreach) (hab : a < b)
      (heq : (τ ^ a) u₀ = (τ ^ b) u₀) : False := by
    have hloop : (τ ^ (b - a)) u₀ = u₀ := (τ ^ a).injective
      (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, heq])
    have hreach' : (τ ^ (walkLen τ u₀ u₁ hreach - (b - a))) u₀ = u₁ :=
      calc (τ ^ (walkLen τ u₀ u₁ hreach - (b - a))) u₀
          = (τ ^ (walkLen τ u₀ u₁ hreach - (b - a))) ((τ ^ (b - a)) u₀) := by rw [hloop]
        _ = u₁ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega),
              walkLen_spec hreach]
    exact walkLen_min hreach (by omega) hreach'
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hlt_absurd i j (Nat.lt_succ_iff.mp hj) hlt
      (Prod.ext hij (hsi.trans hsj.symm)))
  · rfl
  · exact False.elim (hlt_absurd j i (Nat.lt_succ_iff.mp hi) hgt
      (Prod.ext hij.symm (hsj.trans hsi.symm)))

private theorem walkArc_getElem_pair {τ : IRScheme 𝒜} {s : IRSide} {u₀ u₁ : IRLabel 𝒜}
    (hreach : ∃ k : ℕ, (τ ^ k) u₀ = u₁) (hu₀ : u₀.2 = s)
    (htrans : ∀ j < walkLen τ u₀ u₁ hreach, ((τ ^ j) u₀).2 = s →
      ((τ ^ (j + 1)) u₀).2 = s.flip → (τ ^ j) u₀ = u₁)
    {i : ℕ} (hi : i < (walkArc τ u₀ u₁).length) :
    ((walkArc τ u₀ u₁)[i]'hi, s) = (τ ^ i) u₀ := by
  have hilt : i < walkLen τ u₀ u₁ hreach + 1 := by
    have := hi; rw [walkArc_eq hreach] at this; simpa using this
  have hget : (walkArc τ u₀ u₁)[i]'hi = ((τ ^ i) u₀).1 := by simp_rw [walkArc_eq hreach]; simp
  exact Prod.ext hget (walkArc_snd_eq hreach hu₀ htrans (Nat.lt_succ_iff.mp hilt)).symm

section ArcProperties

variable [Finite 𝒜] {σ : IRScheme 𝒜} {c : Quotient (Equiv.Perm.SameCycle.setoid σ)}

private theorem exists_pow_cycleFirstB_eq_cycleLastB (hc : IsTwoArcIRCycle σ c) :
    ∃ k : ℕ, (σ ^ k) (cycleFirstB σ c) = cycleLastB σ c := by
  obtain ⟨k, -, hk⟩ := (Quotient.exact ((cycleFirstB_mk hc).trans
    (cycleLastB_mk hc).symm)).exists_pos_pow_eq_of_mem_periodicPts (σ.injective.mem_periodicPts _)
  exact ⟨k, hk⟩

private theorem exists_pow_inv_cycleLastE_eq_cycleRightE (hc : IsTwoArcIRCycle σ c) :
    ∃ k : ℕ, (σ⁻¹ ^ k) (cycleLastE σ c) = cycleRightE σ c := by
  have hsame : (σ⁻¹).SameCycle (cycleLastE σ c) (cycleRightE σ c) := by
    rw [Equiv.Perm.sameCycle_inv]
    exact Quotient.exact ((cycleLastE_mk hc).trans (cycleRightE_mk hc).symm)
  obtain ⟨k, -, hk⟩ := hsame.exists_pos_pow_eq_of_mem_periodicPts (σ⁻¹.injective.mem_periodicPts _)
  exact ⟨k, hk⟩

private theorem top_trans (hc : IsTwoArcIRCycle σ c) (j : ℕ)
    (hj1 : ((σ ^ j) (cycleFirstB σ c)).2 = .b)
    (hj2 : ((σ ^ (j + 1)) (cycleFirstB σ c)).2 = IRSide.b.flip) :
    (σ ^ j) (cycleFirstB σ c) = cycleLastB σ c := by
  have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) ((σ ^ j) (cycleFirstB σ c)) = c := by
    conv_rhs => rw [← cycleFirstB_mk hc]
    exact Quotient.sound ⟨-(j : ℤ), by simp⟩
  exact (cycleLastB_eq hc hmk hj1 (by simpa [pow_succ', Equiv.Perm.mul_apply] using hj2)).symm

private theorem bot_trans (hc : IsTwoArcIRCycle σ c) (j : ℕ)
    (hj1 : ((σ⁻¹ ^ j) (cycleLastE σ c)).2 = .e)
    (hj2 : ((σ⁻¹ ^ (j + 1)) (cycleLastE σ c)).2 = IRSide.e.flip) :
    (σ⁻¹ ^ j) (cycleLastE σ c) = cycleRightE σ c := by
  let w := (σ⁻¹ ^ (j + 1)) (cycleLastE σ c)
  have hw_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) w = c := by
    conv_rhs => rw [← cycleLastE_mk hc]
    exact Quotient.sound ⟨((j + 1 : ℕ) : ℤ), by
      dsimp [w]; rw [show (↑j + (1 : ℤ)) = ((j + 1 : ℕ) : ℤ) by omega, zpow_natCast,
        ← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]⟩
  have hw_apply : σ w = (σ⁻¹ ^ j) (cycleLastE σ c) := by
    dsimp [w]; rw [pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]
  rw [← hw_apply, (cycleLastB_eq hc hw_mk hj2 (hw_apply ▸ hj1)).symm, cycleRightE_def]

/-- `cycleTopArc σ c` is nonempty on any two-arc cycle over a finite alphabet. -/
theorem cycleTopArc_ne_nil (hc : IsTwoArcIRCycle σ c) : cycleTopArc σ c ≠ [] :=
  walkArc_ne_nil (exists_pow_cycleFirstB_eq_cycleLastB hc)

/-- `cycleBotArc σ c` is nonempty on any two-arc cycle over a finite alphabet. -/
theorem cycleBotArc_ne_nil (hc : IsTwoArcIRCycle σ c) : cycleBotArc σ c ≠ [] :=
  walkArc_ne_nil (exists_pow_inv_cycleLastE_eq_cycleRightE hc)

/-- `cycleTopArc σ c` has no duplicate letters. -/
theorem nodup_cycleTopArc (hc : IsTwoArcIRCycle σ c) : (cycleTopArc σ c).Nodup :=
  walkArc_nodup (exists_pow_cycleFirstB_eq_cycleLastB hc) (cycleFirstB_snd hc)
    fun j _ ↦ top_trans hc j

/-- `cycleBotArc σ c` has no duplicate letters. -/
theorem nodup_cycleBotArc (hc : IsTwoArcIRCycle σ c) : (cycleBotArc σ c).Nodup :=
  walkArc_nodup (exists_pow_inv_cycleLastE_eq_cycleRightE hc) (cycleLastE_snd hc)
    fun j _ ↦ bot_trans hc j

/-- First entry of `cycleTopArc σ c` is the letter of `cycleFirstB σ c`. -/
theorem cycleTopArc_getElem_zero (hc : IsTwoArcIRCycle σ c) :
    (cycleTopArc σ c)[0]'(List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)) =
      (cycleFirstB σ c).1 :=
  walkArc_getElem_zero (exists_pow_cycleFirstB_eq_cycleLastB hc)

/-- First entry of `cycleBotArc σ c` is the letter of `cycleLastE σ c`. -/
theorem cycleBotArc_getElem_zero (hc : IsTwoArcIRCycle σ c) :
    (cycleBotArc σ c)[0]'(List.length_pos_of_ne_nil (cycleBotArc_ne_nil hc)) =
      (cycleLastE σ c).1 :=
  walkArc_getElem_zero (exists_pow_inv_cycleLastE_eq_cycleRightE hc)

/-- Last entry of `cycleTopArc σ c` is the letter of `cycleLastB σ c`. -/
theorem cycleTopArc_getElem_last (hc : IsTwoArcIRCycle σ c) :
    (cycleTopArc σ c)[(cycleTopArc σ c).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)) Nat.one_pos) = (cycleLastB σ c).1 :=
  walkArc_getElem_last (exists_pow_cycleFirstB_eq_cycleLastB hc)

/-- Last entry of `cycleBotArc σ c` is the letter of `cycleRightE σ c`. -/
theorem cycleBotArc_getElem_last (hc : IsTwoArcIRCycle σ c) :
    (cycleBotArc σ c)[(cycleBotArc σ c).length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil (cycleBotArc_ne_nil hc)) Nat.one_pos) = (cycleRightE σ c).1 :=
  walkArc_getElem_last (exists_pow_inv_cycleLastE_eq_cycleRightE hc)

/-- Explicit power formula for the `i`-th beginning label along `cycleTopArc σ c`. -/
theorem cycleTopArc_getElem_pair (hc : IsTwoArcIRCycle σ c) {i : ℕ}
    (hi : i < (cycleTopArc σ c).length) :
    ((cycleTopArc σ c)[i], IRSide.b) = (σ ^ i) (cycleFirstB σ c) :=
  walkArc_getElem_pair (exists_pow_cycleFirstB_eq_cycleLastB hc) (cycleFirstB_snd hc)
    (fun j _ ↦ top_trans hc j) hi

/-- Explicit inverse-power formula for the `i`-th ending label along `cycleBotArc σ c`. -/
theorem cycleBotArc_getElem_pair (hc : IsTwoArcIRCycle σ c) {i : ℕ}
    (hi : i < (cycleBotArc σ c).length) :
    ((cycleBotArc σ c)[i], IRSide.e) = (σ⁻¹ ^ i) (cycleLastE σ c) :=
  walkArc_getElem_pair (exists_pow_inv_cycleLastE_eq_cycleRightE hc) (cycleLastE_snd hc)
    (fun j _ ↦ bot_trans hc j) hi

/-- Consecutive entries of `cycleTopArc σ c` are stepped forward by `σ` on `.b` labels. -/
theorem cycleTopArc_step (hc : IsTwoArcIRCycle σ c) {i : ℕ}
    (hi : i + 1 < (cycleTopArc σ c).length) :
    σ ((cycleTopArc σ c)[i], .b) = ((cycleTopArc σ c)[i + 1], .b) := by
  rw [cycleTopArc_getElem_pair hc (Nat.lt_of_succ_lt hi), cycleTopArc_getElem_pair hc hi,
    ← Equiv.Perm.mul_apply, ← pow_succ']

/-- Consecutive entries of `cycleBotArc σ c` are stepped backward by `σ` on `.e` labels. -/
theorem cycleBotArc_step (hc : IsTwoArcIRCycle σ c) {i : ℕ}
    (hi : i + 1 < (cycleBotArc σ c).length) :
    σ ((cycleBotArc σ c)[i + 1], .e) = ((cycleBotArc σ c)[i], .e) := by
  rw [cycleBotArc_getElem_pair hc (Nat.lt_of_succ_lt hi), cycleBotArc_getElem_pair hc hi,
    pow_succ', Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem cycle_list_steps_and_covers (hc : IsTwoArcIRCycle σ c) :
    let as := cycleTopArc σ c
    let bs := cycleBotArc σ c
    let L := as.map (fun α ↦ (α, IRSide.b)) ++ bs.reverse.map (fun β ↦ (β, IRSide.e))
    (∀ i (hi : i < L.length),
      σ (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil (by
        intro hL
        exact cycleTopArc_ne_nil hc (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp hL).1))))) ∧
      (∀ l : IRLabel 𝒜, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) l = c ↔ l ∈ L) := by
  set as := cycleTopArc σ c; set bs := cycleBotArc σ c
  set m := as.length; set n := bs.length
  have hm : 0 < m := List.length_pos_of_ne_nil (cycleTopArc_ne_nil hc)
  have hn : 0 < n := List.length_pos_of_ne_nil (cycleBotArc_ne_nil hc)
  let L := as.map (fun α ↦ (α, IRSide.b)) ++ bs.reverse.map (fun β ↦ (β, IRSide.e))
  have hLlen : L.length = m + n := by simp [L, m, n]
  have hLpos : 0 < L.length := by omega
  have hget_top (i : ℕ) (hi : i < m) : L[i]'(by omega) = (as[i], IRSide.b) := by
    simp [L, List.getElem_append_left (show i < (as.map _).length by simpa [m] using hi)]
  have hget_bot (j : ℕ) (hj : j < n) :
      L[m + j]'(by omega) = (bs[n - 1 - j]'(by omega), IRSide.e) := by
    dsimp only [L]; rw [List.getElem_append_right (by simp [m])]; simp [m, n, List.getElem_reverse]
  have h0_first : L[0]'hLpos = cycleFirstB σ c :=
    (hget_top 0 hm).trans (Prod.ext (cycleTopArc_getElem_zero hc) (cycleFirstB_snd hc).symm)
  have hmod {k : ℕ} (hk : k < L.length) : L[k % L.length]'(Nat.mod_lt _ hLpos) = L[k]'hk := by
    congr 1; exact Nat.mod_eq_of_lt hk
  have hstep : ∀ i (hi : i < L.length),
      σ (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) := fun i hi ↦ by
    have hi' : i < m + n := hLlen ▸ hi
    by_cases him : i + 1 < m
    · rw [hmod (by omega), hget_top i (by omega), hget_top (i + 1) him]
      exact cycleTopArc_step hc him
    · by_cases him_eq : i + 1 = m
      · have hLi : L[i]'hi = L[m - 1]'(by omega) := by congr 1; omega
        have htop : L[i]'hi = cycleLastB σ c := (hLi.trans (hget_top (m - 1) (by omega))).trans
          (Prod.ext (cycleTopArc_getElem_last hc) (cycleLastB_snd hc).symm)
        have hm0 : L[i + 1]'(by omega) = L[m + 0]'(by omega) := by congr 1
        have hbot : L[i + 1]'(by omega) = cycleRightE σ c := by
          rw [hm0, hget_bot 0 hn, show (bs[n - 1 - 0]'(by omega), IRSide.e) =
            (bs[n - 1]'(by omega), IRSide.e) by congr 2]
          exact Prod.ext (cycleBotArc_getElem_last hc) (cycleRightE_snd hc).symm
        rw [hmod (by omega), htop, hbot, cycleRightE_def]
      · set j := i - m; have hj : j < n := by omega
        by_cases hj1 : j + 1 < n
        · have hidx : L[i + 1]'(by omega) = L[m + (j + 1)]'(by omega) := by congr 1; omega
          have hLi : L[i]'hi = L[m + j]'(by omega) := by congr 1; omega
          have hst := cycleBotArc_step hc (i := n - 1 - (j + 1))
            (show n - 1 - (j + 1) + 1 < bs.length by change n - 1 - (j + 1) + 1 < n; omega)
          have hbs_eq : (bs[n - 1 - j]'(by omega), IRSide.e) =
              (bs[(n - 1 - (j + 1)) + 1]'(by change _ < n; omega), IRSide.e) := by congr 2; omega
          rw [hmod (by omega), hidx, hLi, hget_bot j hj, hget_bot (j + 1) hj1, hbs_eq]
          exact hst
        · have hidx : L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) = L[0]'hLpos := by
            congr 1; rw [show i + 1 = L.length by omega, Nat.mod_self]
          have hLi : L[i]'hi = L[m + (n - 1)]'(by omega) := by congr 1; omega
          have hL1 : L[i]'hi = cycleLastE σ c := by
            rw [hLi, hget_bot (n - 1) (by omega), show (bs[n - 1 - (n - 1)]'(by omega), IRSide.e) =
              (bs[0]'hn, IRSide.e) by congr 2; omega]
            exact Prod.ext (cycleBotArc_getElem_zero hc) (cycleLastE_snd hc).symm
          rw [hidx, h0_first, hL1, apply_cycleLastE]
  have hL0_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (L[0]'hLpos) = c :=
    h0_first ▸ cycleFirstB_mk hc
  refine ⟨hstep, fun l ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
  · obtain ⟨k, _, hk⟩ :=
      (Quotient.exact (hL0_mk.trans hl.symm)).exists_pos_pow_eq_of_mem_periodicPts
        (σ.injective.mem_periodicPts _)
    rw [← hk, perm_pow_getElem_of_step σ L hLpos hstep k]; exact List.getElem_mem _
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hl
    have hpow : (σ ^ k) (L[0]'hLpos) = L[k]'hk :=
      (perm_pow_getElem_of_step σ L hLpos hstep k).trans (hmod hk)
    rw [← hpow, ← hL0_mk]; exact Quotient.sound ⟨-(k : ℤ), by simp⟩

/-- Membership in `cycleTopArc σ c`: `α` appears if and only if `(α, .b)` lies in `c`. -/
theorem mem_cycleTopArc_iff (hc : IsTwoArcIRCycle σ c) {α : 𝒜} :
    α ∈ cycleTopArc σ c ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (α, .b) = c := by
  obtain ⟨-, hcov⟩ := cycle_list_steps_and_covers hc; rw [hcov (α, .b)]; simp

/-- Membership in `cycleBotArc σ c`: `β` appears if and only if `(β, .e)` lies in `c`. -/
theorem mem_cycleBotArc_iff (hc : IsTwoArcIRCycle σ c) {β : 𝒜} :
    β ∈ cycleBotArc σ c ↔ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (β, .e) = c := by
  obtain ⟨-, hcov⟩ := cycle_list_steps_and_covers hc; rw [hcov (β, .e)]; simp

/-- **Two-arc cycle equivalence:** on a finite alphabet, `c` is a two-arc cycle if and only if it
is cyclically traced by two nonempty duplicate-free lists `as` and `bs`. -/
theorem isTwoArcIRCycle_iff_exists_arcs (σ : IRScheme 𝒜)
    (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
    IsTwoArcIRCycle σ c ↔
      ∃ as bs : List 𝒜, as ≠ [] ∧ bs ≠ [] ∧ as.Nodup ∧ bs.Nodup ∧
        let L := as.map (fun α ↦ (α, IRSide.b)) ++ bs.reverse.map (fun β ↦ (β, IRSide.e))
        ∀ hL : 0 < L.length,
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (L[0]'hL) = c ∧
            ∀ i (hi : i < L.length),
              σ (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ hL) := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨hstep, hcov⟩ := cycle_list_steps_and_covers hc
    exact ⟨cycleTopArc σ c, cycleBotArc σ c, cycleTopArc_ne_nil hc, cycleBotArc_ne_nil hc,
      nodup_cycleTopArc hc, nodup_cycleBotArc hc,
      fun hL ↦ ⟨(hcov _).mpr (List.getElem_mem hL), hstep⟩⟩
  · rintro ⟨as, bs, has, hbs, -, -, hprop⟩
    let L := as.map (fun α ↦ (α, IRSide.b)) ++ bs.reverse.map (fun β ↦ (β, IRSide.e))
    have has_pos : 0 < as.length := List.length_pos_of_ne_nil has
    have hbs_pos : 0 < bs.length := List.length_pos_of_ne_nil hbs
    have hLpos : 0 < L.length := by simp [L]; omega
    obtain ⟨hL0_mk, hstep⟩ := hprop hLpos
    have hmod {k : ℕ} (hk : k < L.length) : L[k % L.length]'(Nat.mod_lt _ hLpos) = L[k]'hk := by
      congr 1; exact Nat.mod_eq_of_lt hk
    let u₀ := L[as.length - 1]'(by simp [L]; omega)
    have hu₀_b : u₀.2 = .b := by
      dsimp only [u₀, L]; rw [List.getElem_append_left (by simp; omega)]; simp
    have hlt_len : as.length < L.length := by dsimp only [L]; simp; omega
    have hσu₀ : σ u₀ = L[as.length]'hlt_len := by
      have hst := hstep (as.length - 1) (by change as.length - 1 < L.length; omega)
      have hidx : L[(as.length - 1 + 1) % L.length]'(Nat.mod_lt _ hLpos) =
          L[as.length]'hlt_len := by
        congr 1; rw [Nat.sub_add_cancel has_pos, Nat.mod_eq_of_lt hlt_len]
      rwa [hidx] at hst
    have hu₀_e : (σ u₀).2 = .e := by
      rw [hσu₀]; dsimp only [L]; rw [List.getElem_append_right (by simp)]; simp
    have hu₀_mk : Quotient.mk (Equiv.Perm.SameCycle.setoid σ) u₀ = c := by
      have hpow := (perm_pow_getElem_of_step σ L hLpos hstep (as.length - 1)).trans
        (hmod (by simp [L]; omega))
      have hsame : σ.SameCycle (L[0]'hLpos) u₀ := ⟨((as.length - 1 : ℕ) : ℤ), by simpa using hpow⟩
      exact (Quotient.sound hsame.symm).trans hL0_mk
    refine (isTwoArcIRCycle_iff_existsUnique_transition σ c).mpr ⟨u₀, ⟨hu₀_mk, hu₀_b, hu₀_e⟩, ?_⟩
    intro u ⟨humk, hub, hue⟩
    obtain ⟨k, _, hk⟩ :=
      (Quotient.exact (hL0_mk.trans humk.symm)).exists_pos_pow_eq_of_mem_periodicPts
        (σ.injective.mem_periodicPts _)
    have humem : u ∈ L := by
      rw [← hk, perm_pow_getElem_of_step σ L hLpos hstep k]; exact List.getElem_mem _
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp humem
    have hi_lt_as : i < as.length := by
      by_contra hge
      have hside : (L[i]'hi).2 = .e := by
        dsimp only [L]; rw [List.getElem_append_right (by simpa using hge)]; simp
      rw [hside] at hub; cases hub
    by_cases hi1 : i + 1 < as.length
    · have hnext := (hstep i hi).trans (hmod (by simp [L]; omega))
      have hside : (σ (L[i]'hi)).2 = .b := by
        rw [hnext]; dsimp only [L]; rw [List.getElem_append_left (by simpa using hi1)]; simp
      rw [hside] at hue; cases hue
    · congr 1; omega
end ArcProperties
end TwoArc

/-! ### 3. Interval exchange and rotational IRE schemes -/

section SchemeClasses
variable {𝒜 : Type*}

/-- An IRE scheme is an *interval exchange (IET) scheme* if it is both positive and two-arc. -/
@[expose] def IsIETScheme (σ : IRScheme 𝒜) : Prop := IsPositiveIRScheme σ ∧ IsTwoArcIRScheme σ

theorem isIETScheme_def (σ : IRScheme 𝒜) :
    IsIETScheme σ = (IsPositiveIRScheme σ ∧ IsTwoArcIRScheme σ) := rfl

theorem isIETScheme_iff (σ : IRScheme 𝒜) :
    IsIETScheme σ ↔ IsPositiveIRScheme σ ∧ IsTwoArcIRScheme σ := Iff.rfl

/-- An IRE scheme is *rotational* if both `σ` and `dualIRScheme σ` are IET schemes. -/
@[expose] def IsRotationalIRScheme (σ : IRScheme 𝒜) : Prop :=
  IsIETScheme σ ∧ IsIETScheme (dualIRScheme σ)

theorem isRotationalIRScheme_def (σ : IRScheme 𝒜) :
    IsRotationalIRScheme σ = (IsIETScheme σ ∧ IsIETScheme (dualIRScheme σ)) := rfl

theorem isRotationalIRScheme_iff (σ : IRScheme 𝒜) :
    IsRotationalIRScheme σ ↔ IsIETScheme σ ∧ IsIETScheme (dualIRScheme σ) := Iff.rfl

/-- Rotationality is invariant under the duality involution. -/
@[simp] theorem isRotationalIRScheme_dual_iff (σ : IRScheme 𝒜) :
    IsRotationalIRScheme (dualIRScheme σ) ↔ IsRotationalIRScheme σ := by
  simp only [isRotationalIRScheme_iff, dualIRScheme_dualIRScheme, and_comm]
end SchemeClasses

/-! ### 4. Concrete witnesses separating positivity, two-arc, IET, and rotationality -/

section Witnesses

/-- `unitSwapScheme` is a two-arc scheme on `Unit`. -/
theorem isTwoArcIRScheme_unitSwapScheme : IsTwoArcIRScheme unitSwapScheme := fun c ↦ by
  induction c using Quotient.inductionOn with
  | _ l =>
    have hmk : Quotient.mk (Equiv.Perm.SameCycle.setoid unitSwapScheme) l =
        Quotient.mk (Equiv.Perm.SameCycle.setoid unitSwapScheme) ((), .b) := by
      rcases l with ⟨⟨⟩, s⟩; cases s <;> [rfl; exact Quotient.sound ⟨-1, rfl⟩]
    rw [hmk, isTwoArcIRCycle_iff_existsUnique_transition]
    refine ⟨((), .b), ⟨rfl, rfl, rfl⟩, fun u ⟨_, hub, _⟩ ↦ ?_⟩
    rcases u with ⟨⟨⟩, s⟩; cases s <;> simp_all

/-- `unitSwapScheme` is an IET scheme on `Unit`. -/
theorem isIETScheme_unitSwapScheme : IsIETScheme unitSwapScheme :=
  ⟨isPositiveIRScheme_unitSwapScheme, isTwoArcIRScheme_unitSwapScheme⟩

/-- `unitSwapScheme` is an IET scheme that is not rotational. -/
theorem not_isRotationalIRScheme_unitSwapScheme : ¬ IsRotationalIRScheme unitSwapScheme :=
  fun hrot ↦ not_isPositiveIRScheme_one (dualIRScheme_unitSwapScheme ▸ hrot.2.1)

/-- Alternating 4-cycle scheme on `Fin 2` sending `(0, .b) ↦ (0, .e) ↦ (1, .b) ↦ (1, .e) ↦ (0, .b)`
with two `.b → .e` transitions in a single cycle. -/
@[expose] def fin2AlternatingScheme : IRScheme (Fin 2) :=
  Equiv.swap (0, .b) (1, .b) * flipLabelPerm

/-- Positive endpoint vector `(α, .b) ↦ 0`, `(α, .e) ↦ 1` for `fin2AlternatingScheme`. -/
@[expose] def fin2AlternatingEndpoints : IRLabel (Fin 2) → ℝ
  | (_, .b) => 0
  | (_, .e) => 1

/-- `fin2AlternatingScheme` is a positive IRE scheme on `Fin 2`. -/
theorem isPositiveIRScheme_fin2AlternatingScheme : IsPositiveIRScheme fin2AlternatingScheme := by
  refine ⟨fin2AlternatingEndpoints, fun α ↦ ?_, fun α ↦ ?_⟩ <;> fin_cases α <;>
    simp [ireLength_def, fin2AlternatingScheme, fin2AlternatingEndpoints, Equiv.swap_apply_def]

/-- `fin2AlternatingScheme` is not a two-arc scheme because `(0, .b)` and `(1, .b)` share a cycle
and both transition from `.b` to `.e`. -/
theorem not_isTwoArcIRScheme_fin2AlternatingScheme : ¬ IsTwoArcIRScheme fin2AlternatingScheme := by
  intro htwo
  have hc := htwo (Quotient.mk (Equiv.Perm.SameCycle.setoid fin2AlternatingScheme) (0, .b))
  have h1mk : Quotient.mk (Equiv.Perm.SameCycle.setoid fin2AlternatingScheme) (1, .b) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid fin2AlternatingScheme) (0, .b) :=
    Quotient.sound ⟨-2, by decide⟩
  have h0e : (fin2AlternatingScheme (0, .b)).2 = .e := by decide
  have h1e : (fin2AlternatingScheme (1, .b)).2 = .e := by decide
  exact absurd (congrArg Prod.fst (hc.2.2.unique ⟨rfl, rfl, h0e⟩ ⟨h1mk, rfl, h1e⟩)) (by decide)

end Witnesses

end Dynamics
