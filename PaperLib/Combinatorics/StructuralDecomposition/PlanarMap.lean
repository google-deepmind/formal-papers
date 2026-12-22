module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.RibbonGraph.Contraction

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Planar Maps and Minor-Closed Map Planarity

Develops combinatorial genus-zero ribbon maps (`SimpleGraph.IsPlanarMap`) and minor-closed map
planarity (`SimpleGraph.IsMapPlanar`) on finite simple graphs, proving closure under subgraph
copies, single-edge contractions, and arbitrary finite minors, together with Euler edge bounds
excluding $K_5$ and $K_{3,3}$ so that `IsMapPlanar G → IsWagnerPlanar G`.

## Main declarations

* `SimpleGraph.IsPlanarMap`, `SimpleGraph.IsPlanarMap.permCongr`,
  `SimpleGraph.IsPlanarMap.delete`, `SimpleGraph.IsPlanarMap.contract`,
  `SimpleGraph.IsPlanarMap.restrict`, `SimpleGraph.IsPlanarMap.restrict_orbit_euler`.
* `SimpleGraph.IsMapPlanar`, `SimpleGraph.IsMapPlanar.of_copy`,
  `SimpleGraph.IsMapPlanar.contractEdge`, `SimpleGraph.IsMapPlanar.of_isMinor`,
  `SimpleGraph.not_isMapPlanar_completeGraph_fin5`,
  `SimpleGraph.not_isMapPlanar_completeBipartiteGraph_fin3`,
  `SimpleGraph.IsMapPlanar.isWagnerPlanar`.
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Combinatorial Planar Maps (`IsPlanarMap`) -/

section PlanarMap

/-- A pair of permutations `(ρ, α)` on a finite dart set `X` is a **planar map** if `α` is an
involution and the Euler bound holds with equality:
`orbitCount ρ + orbitCount α + orbitCount (α * ρ) = Nat.card X + 2 * (# <ρ, α>-orbits)`. -/
def IsPlanarMap {X : Type*} (ρ α : Perm X) : Prop :=
  Function.Involutive α ∧
    orbitCount ρ + orbitCount α + orbitCount (α * ρ) =
      Nat.card X +
        2 * Nat.card (orbitRel.Quotient (Subgroup.closure ({ρ, α} : Set (Perm X))) X)

private lemma subgroup_closure_rel_preserved {X : Type*} {S : Set (Perm X)} {r : X → X → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (hS : ∀ g ∈ S, ∀ x, r x (g x)) :
    ∀ g ∈ Subgroup.closure S, ∀ x, r x (g x) := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h => exact hS g h
  | one => intro x; exact hrefl x
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    intro x
    exact htrans (ih₂ x) (ih₁ (g₂ x))
  | inv g _ ih =>
    intro x
    have h := ih (g⁻¹ x)
    rw [Perm.inv_def, g.apply_symm_apply] at h
    exact hsymm h

private lemma sameCycle_swap_mul_of_not_sameCycle {X : Type*} [Finite X] [DecidableEq X]
    {ρ : Perm X} {a b : X} (h : ¬ ρ.SameCycle a b) :
    (Equiv.swap a b * ρ).SameCycle a b ∧
      ∀ x y, ρ.SameCycle x y → (Equiv.swap a b * ρ).SameCycle x y := by
  set ρ' : Perm X := Equiv.swap a b * ρ
  have hab : ρ'.SameCycle a b :=
    TauCeti.sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
      (ρ.injective.mem_periodicPts b) h
  have hwalk : ∀ (c d : X), ¬ ρ.SameCycle c d →
      ∀ (k : ℕ), k < Function.minimalPeriod ρ c →
        ((Equiv.swap c d * ρ) ^ k) c = (ρ ^ k) c := by
    intro c d hcd k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < Function.minimalPeriod ρ c := Nat.lt_of_succ_lt hk
      rw [pow_succ', Perm.mul_apply, ih hk', Perm.mul_apply]
      have hstep : ρ ((ρ ^ k) c) = (ρ ^ (k + 1)) c := by rw [pow_succ', Perm.mul_apply]
      have hne_c : (ρ ^ (k + 1)) c ≠ c := by
        intro heq
        have hper : Function.IsPeriodicPt ρ (k + 1) c := by
          rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact heq
        exact Nat.not_lt.mpr (hper.minimalPeriod_le (Nat.succ_pos k)) hk
      have hne_d : (ρ ^ (k + 1)) c ≠ d := fun heq ↦
        hcd ⟨(k + 1 : ℕ), by rw [zpow_natCast]; exact heq⟩
      rw [hstep, Equiv.swap_apply_of_ne_of_ne hne_c hne_d]
  have hcyc_reach : ∀ (c d : X), ¬ ρ.SameCycle c d →
      ∀ x, ρ.SameCycle c x → (Equiv.swap c d * ρ).SameCycle c x := by
    intro c d hcd x hcx
    have hper : c ∈ Function.periodicPts ρ := ρ.injective.mem_periodicPts c
    have hpos : 0 < Function.minimalPeriod ρ c := Function.minimalPeriod_pos_of_mem_periodicPts hper
    obtain ⟨m, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hcx
    refine ⟨((m % Function.minimalPeriod ρ c : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, hwalk c d hcd _ (Nat.mod_lt m hpos)]
    have hmod := Function.iterate_mod_minimalPeriod_eq (f := ρ) (x := c) (n := m)
    simpa only [Perm.coe_pow] using hmod
  refine ⟨hab, fun x y hxy ↦ ?_⟩
  by_cases hax : ρ.SameCycle a x
  · exact (hcyc_reach a b h x hax).symm.trans (hcyc_reach a b h y (hax.trans hxy))
  · by_cases hbx : ρ.SameCycle b x
    · have hba : ¬ ρ.SameCycle b a := fun h' ↦ h h'.symm
      have hswap : Equiv.swap b a * ρ = ρ' := by rw [Equiv.swap_comm]
      have hx' := hcyc_reach b a hba x hbx
      have hy' := hcyc_reach b a hba y (hbx.trans hxy)
      rw [hswap] at hx' hy'
      exact hx'.symm.trans hy'
    · obtain ⟨k, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hxy
      have hpow_eq : ∀ n : ℕ, (ρ' ^ n) x = (ρ ^ n) x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih, Perm.mul_apply]
          have hstep : ρ ((ρ ^ n) x) = (ρ ^ (n + 1)) x := by rw [pow_succ', Perm.mul_apply]
          have hne_a : ρ ((ρ ^ n) x) ≠ a := fun heq ↦ by
            have hxa : ρ.SameCycle x a := ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← hstep, heq]⟩
            exact hax hxa.symm
          have hne_b : ρ ((ρ ^ n) x) ≠ b := fun heq ↦ by
            have hxb : ρ.SameCycle x b := ⟨((n + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← hstep, heq]⟩
            exact hbx hxb.symm
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, hstep]
      exact ⟨(k : ℤ), by rw [zpow_natCast, hpow_eq k]⟩

/-- Transporting a planar map along a bijection of dart sets preserves `IsPlanarMap`. -/
theorem IsPlanarMap.permCongr {X Y : Type*} {ρ α : Perm X}
    (h : IsPlanarMap ρ α) (e : X ≃ Y) :
    IsPlanarMap (e.permCongr ρ) (e.permCongr α) := by
  refine ⟨fun y ↦ by simp [h.1 (e.symm y)], ?_⟩
  set K₁ : Subgroup (Perm X) := Subgroup.closure {ρ, α}
  set K₂ : Subgroup (Perm Y) := Subgroup.closure {e.permCongr ρ, e.permCongr α}
  have hmem₁ : ∀ g ∈ K₁, e.permCongr g ∈ K₂ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    | one =>
      have : e.permCongr (1 : Perm X) = 1 := by ext y; simp
      rw [this]; exact K₂.one_mem
    | mul g₁ g₂ _ _ ih₁ ih₂ => rw [Equiv.permCongr_mul]; exact K₂.mul_mem ih₁ ih₂
    | inv g _ ih =>
      have : e.permCongr g⁻¹ = (e.permCongr g)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← Equiv.permCongr_mul, inv_mul_cancel]; ext y; simp)
      rw [this]; exact K₂.inv_mem ih
  have hmem₂ : ∀ g ∈ K₂, e.symm.permCongr g ∈ K₁ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · have : e.symm.permCongr (e.permCongr ρ) = ρ := by ext x; simp
        rw [this]; exact Subgroup.subset_closure (by simp)
      · have : e.symm.permCongr (e.permCongr α) = α := by ext x; simp
        rw [this]; exact Subgroup.subset_closure (by simp)
    | one =>
      have : e.symm.permCongr (1 : Perm Y) = 1 := by ext x; simp
      rw [this]; exact K₁.one_mem
    | mul g₁ g₂ _ _ ih₁ ih₂ => rw [Equiv.permCongr_mul]; exact K₁.mul_mem ih₁ ih₂
    | inv g _ ih =>
      have : e.symm.permCongr g⁻¹ = (e.symm.permCongr g)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← Equiv.permCongr_mul, inv_mul_cancel]; ext x; simp)
      rw [this]; exact K₁.inv_mem ih
  have horb : ∀ x₁ x₂ : X,
      (orbitRel K₁ X) x₁ x₂ ↔ (orbitRel K₂ Y) (e x₁) (e x₂) := by
    intro x₁ x₂
    simp only [orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact ⟨⟨e.permCongr g, hmem₁ g hg⟩, by simp⟩
    · rintro ⟨⟨g, hg⟩, hgx⟩
      refine ⟨⟨e.symm.permCongr g, hmem₂ g hg⟩, ?_⟩
      change e.symm (g (e x₂)) = x₁
      have hgx' : g (e x₂) = e x₁ := hgx
      rw [hgx', e.symm_apply_apply]
  let qEquiv : orbitRel.Quotient K₁ X ≃ orbitRel.Quotient K₂ Y :=
    { toFun := Quotient.lift (fun x ↦ ⟦e x⟧) fun _ _ hrel ↦ Quotient.sound ((horb _ _).mp hrel)
      invFun := Quotient.lift (fun y ↦ ⟦e.symm y⟧) fun y₁ y₂ hrel ↦
        Quotient.sound ((horb _ _).mpr (by simpa using hrel))
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by simp
      right_inv := fun q ↦ Quotient.inductionOn q fun y ↦ by simp }
  have hcard_q : Nat.card (orbitRel.Quotient K₂ Y) = Nat.card (orbitRel.Quotient K₁ X) :=
    (Nat.card_congr qEquiv).symm
  rw [← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr,
    Equiv.orbitCount_permCongr, Nat.card_congr e.symm, hcard_q]
  exact h.2

/-- Deleting an edge `{x, α x}` from a planar map preserves `IsPlanarMap`. -/
theorem IsPlanarMap.delete {X : Type*} [Finite X] [DecidableEq X] {ρ α : Perm X}
    (h : IsPlanarMap ρ α) (x : X) :
    IsPlanarMap ρ (TauCeti.deleteInvolution α x) := by
  refine ⟨TauCeti.involutive_deleteInvolution h.1 x, ?_⟩
  have hcyc : α.SameCycle x (α x) := ⟨1, rfl⟩
  have h0 : orbitCount α + orbitCount ρ + orbitCount (ρ * α) =
      Nat.card X +
        2 * Nat.card (orbitRel.Quotient (Subgroup.closure ({α, ρ} : Set (Perm X))) X) := by
    rw [orbitCount_mul_comm ρ α, Set.pair_comm α ρ]
    have := h.2
    omega
  have h1 := TauCeti.orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq hcyc h0
  rw [← TauCeti.deleteInvolution_def, orbitCount_mul_comm ρ (TauCeti.deleteInvolution α x),
    Set.pair_comm (TauCeti.deleteInvolution α x) ρ] at h1
  omega

/-- Contracting a non-loop edge `{x, α x}` (`¬ ρ.SameCycle x (α x)`) preserves `IsPlanarMap`. -/
theorem IsPlanarMap.contract {X : Type*} [Finite X] [DecidableEq X] {ρ α : Perm X}
    (h : IsPlanarMap ρ α) (x : X) (hx : ¬ ρ.SameCycle x (α x)) :
    IsPlanarMap (TauCeti.contractRot ρ α x) (TauCeti.deleteInvolution α x) := by
  have hne : α x ≠ x := fun heq ↦ hx (by rw [heq])
  set ρ' : Perm X := TauCeti.contractRot ρ α x
  set α' : Perm X := TauCeti.deleteInvolution α x
  have hρ'_def : ρ' = Equiv.swap x (α x) * ρ := TauCeti.contractRot_def ρ α x
  have hα'_def : α' = Equiv.swap x (α x) * α := TauCeti.deleteInvolution_def α x
  set K : Subgroup (Perm X) := Subgroup.closure {ρ, α}
  set K' : Subgroup (Perm X) := Subgroup.closure {ρ', α'}
  refine ⟨TauCeti.involutive_deleteInvolution h.1 x, ?_⟩
  have hrot : orbitCount ρ' + 1 = orbitCount ρ := by
    rw [hρ'_def]
    exact TauCeti.orbitCount_swap_mul_add_one_of_not_sameCycle hx
  have hα' : orbitCount α' = orbitCount α + 1 := TauCeti.orbitCount_deleteInvolution hne
  have hface : α' * ρ' = α * ρ := TauCeti.deleteInvolution_mul_contractRot h.1 ρ x
  have hrel_K_K' : ∀ y z : X, (orbitRel K' X) y z ↔ (orbitRel K X) y z := by
    have hmem_K : ∀ y, (orbitRel K X) y (Equiv.swap x (α x) y) := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        rw [Equiv.swap_apply_left]
        exact ⟨⟨α⁻¹, K.inv_mem (Subgroup.subset_closure (by simp))⟩, by
          change α⁻¹ (α y) = y; simp⟩
      · by_cases hyα : y = α x
        · subst hyα
          rw [Equiv.swap_apply_right]
          exact ⟨⟨α, Subgroup.subset_closure (by simp)⟩, rfl⟩
        · rw [Equiv.swap_apply_of_ne_of_ne hyx hyα]
    have hK'_in_K : ∀ g ∈ K', ∀ y, (orbitRel K X) y (g y) :=
      subgroup_closure_rel_preserved (orbitRel K X).refl (orbitRel K X).symm
        (orbitRel K X).trans fun g hg y ↦ by
          rcases hg with h1 | h2
          · rw [h1, hρ'_def, Perm.mul_apply]
            have hr : (orbitRel K X) y (ρ y) :=
              ⟨⟨ρ⁻¹, K.inv_mem (Subgroup.subset_closure (by simp))⟩, by
                change ρ⁻¹ (ρ y) = y; simp⟩
            exact (orbitRel K X).trans hr (hmem_K (ρ y))
          · rw [h2, hα'_def, Perm.mul_apply]
            have ha : (orbitRel K X) y (α y) :=
              ⟨⟨α⁻¹, K.inv_mem (Subgroup.subset_closure (by simp))⟩, by
                change α⁻¹ (α y) = y; simp⟩
            exact (orbitRel K X).trans ha (hmem_K (α y))
    have hswap_K' : (orbitRel K' X) x (α x) := by
      obtain ⟨k, hk⟩ := (sameCycle_swap_mul_of_not_sameCycle hx).1
      rw [← hρ'_def] at hk
      refine ⟨⟨(ρ' ^ k)⁻¹, K'.inv_mem (K'.zpow_mem (Subgroup.subset_closure (by simp)) k)⟩, ?_⟩
      change (ρ' ^ k)⁻¹ (α x) = x
      rw [← hk]; simp
    have hmem_K' : ∀ y, (orbitRel K' X) y (Equiv.swap x (α x) y) := by
      intro y
      by_cases hyx : y = x
      · subst hyx; rw [Equiv.swap_apply_left]; exact hswap_K'
      · by_cases hyα : y = α x
        · subst hyα; rw [Equiv.swap_apply_right]; exact (orbitRel K' X).symm hswap_K'
        · rw [Equiv.swap_apply_of_ne_of_ne hyx hyα]
    have hK_in_K' : ∀ g ∈ K, ∀ y, (orbitRel K' X) y (g y) :=
      subgroup_closure_rel_preserved (orbitRel K' X).refl (orbitRel K' X).symm
        (orbitRel K' X).trans fun g hg y ↦ by
          rcases hg with h1 | h2
          · rw [h1]
            have hr : (orbitRel K' X) y (ρ' y) :=
              ⟨⟨ρ'⁻¹, K'.inv_mem (Subgroup.subset_closure (by simp))⟩, by
                change ρ'⁻¹ (ρ' y) = y; simp⟩
            have heq : Equiv.swap x (α x) (ρ' y) = ρ y := by
              rw [hρ'_def]
              change (Equiv.swap x (α x) * (Equiv.swap x (α x) * ρ)) y = ρ y
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
            exact heq ▸ (orbitRel K' X).trans hr (hmem_K' (ρ' y))
          · rw [h2]
            have ha : (orbitRel K' X) y (α' y) :=
              ⟨⟨α'⁻¹, K'.inv_mem (Subgroup.subset_closure (by simp))⟩, by
                change α'⁻¹ (α' y) = y; simp⟩
            have heq : Equiv.swap x (α x) (α' y) = α y := by
              rw [hα'_def]
              change (Equiv.swap x (α x) * (Equiv.swap x (α x) * α)) y = α y
              rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
            exact heq ▸ (orbitRel K' X).trans ha (hmem_K' (α' y))
    intro y z
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact (orbitRel K X).symm (hK'_in_K g hg z)
    · rintro ⟨⟨g, hg⟩, rfl⟩
      exact (orbitRel K' X).symm (hK_in_K' g hg z)
  have hcard_q : Nat.card (orbitRel.Quotient K' X) = Nat.card (orbitRel.Quotient K X) := by
    refine Nat.card_congr
      { toFun := Quotient.lift (fun y ↦ Quotient.mk (orbitRel K X) y) fun _ _ hr ↦
          Quotient.sound ((hrel_K_K' _ _).mp hr)
        invFun := Quotient.lift (fun y ↦ Quotient.mk (orbitRel K' X) y) fun _ _ hr ↦
          Quotient.sound ((hrel_K_K' _ _).mpr hr)
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }
  have h2 : orbitCount ρ + orbitCount α + orbitCount (α * ρ) =
      Nat.card X + 2 * Nat.card (orbitRel.Quotient K X) := h.2
  change orbitCount ρ' + orbitCount α' + orbitCount (α' * ρ') =
    Nat.card X + 2 * Nat.card (orbitRel.Quotient K' X)
  rw [hface, hcard_q]
  omega

/-- Restricting a planar map `(ρ, α)` to a `<ρ, α>`-invariant subset `S` preserves `IsPlanarMap`. -/
theorem IsPlanarMap.restrict {X : Type*} [Finite X] {ρ α : Perm X} (h : IsPlanarMap ρ α)
    (S : Set X) (hρ : ∀ x, ρ x ∈ S ↔ x ∈ S) (hα : ∀ x, α x ∈ S ↔ x ∈ S) :
    IsPlanarMap (ρ.subtypePerm hρ) (α.subtypePerm hα) := by
  classical
  have hρc : ∀ x, ρ x ∈ Sᶜ ↔ x ∈ Sᶜ := fun x ↦ not_congr (hρ x)
  have hαc : ∀ x, α x ∈ Sᶜ ↔ x ∈ Sᶜ := fun x ↦ not_congr (hα x)
  set ρ₁ : Perm S := ρ.subtypePerm hρ
  set α₁ : Perm S := α.subtypePerm hα
  set ρ₂ : Perm (Sᶜ : Set X) := ρ.subtypePerm hρc
  set α₂ : Perm (Sᶜ : Set X) := α.subtypePerm hαc
  let e : S ⊕ (Sᶜ : Set X) ≃ X := Equiv.Set.sumCompl S
  have heρ : e.permCongr (Perm.sumCongr ρ₁ ρ₂) = ρ := by
    ext x
    by_cases hx : x ∈ S
    · have : e.symm x = Sum.inl ⟨x, hx⟩ := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hx]
      simp [this, e, ρ₁]
    · have : e.symm x = Sum.inr ⟨x, hx⟩ := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
      simp [this, e, ρ₂]
  have heα : e.permCongr (Perm.sumCongr α₁ α₂) = α := by
    ext x
    by_cases hx : x ∈ S
    · have : e.symm x = Sum.inl ⟨x, hx⟩ := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hx]
      simp [this, e, α₁]
    · have : e.symm x = Sum.inr ⟨x, hx⟩ := by
        simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
      simp [this, e, α₂]
  have hsum_map : IsPlanarMap (Perm.sumCongr ρ₁ ρ₂) (Perm.sumCongr α₁ α₂) := by
    have h' := h.permCongr e.symm
    have h1 : e.symm.permCongr ρ = Perm.sumCongr ρ₁ ρ₂ := by
      rw [← heρ]; ext z; simp
    have h2 : e.symm.permCongr α = Perm.sumCongr α₁ α₂ := by
      rw [← heα]; ext z; simp
    rwa [h1, h2] at h'
  set K₁ : Subgroup (Perm S) := Subgroup.closure {ρ₁, α₁}
  set K₂ : Subgroup (Perm (Sᶜ : Set X)) := Subgroup.closure {ρ₂, α₂}
  set K : Subgroup (Perm (S ⊕ (Sᶜ : Set X))) :=
    Subgroup.closure {Perm.sumCongr ρ₁ ρ₂, Perm.sumCongr α₁ α₂}
  have hK_eq : ∀ g ∈ K, ∃ g₁ ∈ K₁, ∃ g₂ ∈ K₂, g = Perm.sumCongr g₁ g₂ := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · exact ⟨ρ₁, Subgroup.subset_closure (by simp), ρ₂, Subgroup.subset_closure (by simp), rfl⟩
      · exact ⟨α₁, Subgroup.subset_closure (by simp), α₂, Subgroup.subset_closure (by simp), rfl⟩
    | one => exact ⟨1, K₁.one_mem, 1, K₂.one_mem, by simp⟩
    | mul g g' _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      rcases ih₂ with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      exact ⟨a₁ * b₁, K₁.mul_mem ha₁ hb₁, a₂ * b₂, K₂.mul_mem ha₂ hb₂, by rw [Perm.sumCongr_mul]⟩
    | inv g _ ih =>
      rcases ih with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      exact ⟨a₁⁻¹, K₁.inv_mem ha₁, a₂⁻¹, K₂.inv_mem ha₂, by simp⟩
  have hK₁_lift : ∀ g₁ ∈ K₁, ∃ g₂ ∈ K₂, Perm.sumCongr g₁ g₂ ∈ K := by
    intro g₁ hg₁
    induction hg₁ using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · exact ⟨ρ₂, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
      · exact ⟨α₂, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
    | one => exact ⟨1, K₂.one_mem, by simp⟩
    | mul a b _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₂, ha₂, ha⟩; rcases ih₂ with ⟨b₂, hb₂, hb⟩
      exact ⟨a₂ * b₂, K₂.mul_mem ha₂ hb₂, by rw [← Perm.sumCongr_mul]; exact K.mul_mem ha hb⟩
    | inv a _ ih =>
      rcases ih with ⟨a₂, ha₂, ha⟩
      refine ⟨a₂⁻¹, K₂.inv_mem ha₂, ?_⟩
      have hinv : (Perm.sumCongr a a₂)⁻¹ = Perm.sumCongr a⁻¹ a₂⁻¹ := by ext z; cases z <;> rfl
      rw [← hinv]; exact K.inv_mem ha
  have hK₂_lift : ∀ g₂ ∈ K₂, ∃ g₁ ∈ K₁, Perm.sumCongr g₁ g₂ ∈ K := by
    intro g₂ hg₂
    induction hg₂ using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · exact ⟨ρ₁, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
      · exact ⟨α₁, Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩
    | one => exact ⟨1, K₁.one_mem, by simp⟩
    | mul a b _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁, ha⟩; rcases ih₂ with ⟨b₁, hb₁, hb⟩
      exact ⟨a₁ * b₁, K₁.mul_mem ha₁ hb₁, by rw [← Perm.sumCongr_mul]; exact K.mul_mem ha hb⟩
    | inv a _ ih =>
      rcases ih with ⟨a₁, ha₁, ha⟩
      refine ⟨a₁⁻¹, K₁.inv_mem ha₁, ?_⟩
      have hinv : (Perm.sumCongr a₁ a)⁻¹ = Perm.sumCongr a₁⁻¹ a⁻¹ := by ext z; cases z <;> rfl
      rw [← hinv]; exact K.inv_mem ha
  let qEquiv : orbitRel.Quotient K (S ⊕ (Sᶜ : Set X)) ≃
      orbitRel.Quotient K₁ S ⊕ orbitRel.Quotient K₂ (Sᶜ : Set X) :=
    { toFun := Quotient.lift (Sum.elim (fun a ↦ Sum.inl ⟦a⟧) (fun b ↦ Sum.inr ⟦b⟧))
        fun x y hrel ↦ by
        rcases hrel with ⟨⟨g, hg⟩, rfl⟩
        rcases hK_eq g hg with ⟨g₁, hg₁, g₂, hg₂, rfl⟩
        cases y with
        | inl a => exact congrArg Sum.inl (Quotient.sound ⟨⟨g₁, hg₁⟩, rfl⟩)
        | inr b => exact congrArg Sum.inr (Quotient.sound ⟨⟨g₂, hg₂⟩, rfl⟩)
      invFun := Sum.elim
        (Quotient.lift (fun a ↦ ⟦Sum.inl a⟧) fun a₁ a₂ hrel ↦ by
          rcases hrel with ⟨⟨g₁, hg₁⟩, rfl⟩
          rcases hK₁_lift g₁ hg₁ with ⟨g₂, _, hg⟩
          exact Quotient.sound ⟨⟨Perm.sumCongr g₁ g₂, hg⟩, rfl⟩)
        (Quotient.lift (fun b ↦ ⟦Sum.inr b⟧) fun b₁ b₂ hrel ↦ by
          rcases hrel with ⟨⟨g₂, hg₂⟩, rfl⟩
          rcases hK₂_lift g₂ hg₂ with ⟨g₁, _, hg⟩
          exact Quotient.sound ⟨⟨Perm.sumCongr g₁ g₂, hg⟩, rfl⟩)
      left_inv := fun q ↦ Quotient.inductionOn q fun z ↦ by cases z <;> rfl
      right_inv := fun q ↦ by
        rcases q with q | q <;> exact Quotient.inductionOn q fun _ ↦ rfl }
  have hq : Nat.card (orbitRel.Quotient K (S ⊕ (Sᶜ : Set X))) =
      Nat.card (orbitRel.Quotient K₁ S) + Nat.card (orbitRel.Quotient K₂ (Sᶜ : Set X)) := by
    rw [Nat.card_congr qEquiv, Nat.card_sum]
  have h1 := ρ₁.orbitCount_add_orbitCount_add_orbitCount_mul_le α₁
  have h2 := ρ₂.orbitCount_add_orbitCount_add_orbitCount_mul_le α₂
  change orbitCount ρ₁ + orbitCount α₁ + orbitCount (α₁ * ρ₁) ≤
    Nat.card S + 2 * Nat.card (orbitRel.Quotient K₁ S) at h1
  change orbitCount ρ₂ + orbitCount α₂ + orbitCount (α₂ * ρ₂) ≤
    Nat.card (Sᶜ : Set X) + 2 * Nat.card (orbitRel.Quotient K₂ (Sᶜ : Set X)) at h2
  have hsum := hsum_map.2
  rw [Perm.sumCongr_mul, Perm.orbitCount_sumCongr, Perm.orbitCount_sumCongr,
    Perm.orbitCount_sumCongr, Nat.card_sum, hq] at hsum
  refine ⟨fun a ↦ Subtype.ext (h.1 a.val), ?_⟩
  change orbitCount ρ₁ + orbitCount α₁ + orbitCount (α₁ * ρ₁) =
    Nat.card S + 2 * Nat.card (orbitRel.Quotient K₁ S)
  omega

/-- Restricting a planar map `(ρ, α)` to a single `<ρ, α>`-orbit yields Euler characteristic `2`. -/
theorem IsPlanarMap.restrict_orbit_euler {X : Type*} [Finite X] {ρ α : Perm X}
    (h : IsPlanarMap ρ α) (x₀ : X) :
    let K : Subgroup (Perm X) := Subgroup.closure {ρ, α}
    let O : Set X := MulAction.orbit K x₀
    have hρ : ∀ x, ρ x ∈ O ↔ x ∈ O := fun x ↦
      ⟨fun ⟨⟨g, hg⟩, hx⟩ ↦
        ⟨⟨ρ⁻¹ * g, K.mul_mem (K.inv_mem (Subgroup.subset_closure (by simp))) hg⟩,
          by change ρ⁻¹ (g x₀) = x; have hx' : g x₀ = ρ x := hx; rw [hx']; simp⟩,
       fun ⟨⟨g, hg⟩, hx⟩ ↦
        ⟨⟨ρ * g, K.mul_mem (Subgroup.subset_closure (by simp)) hg⟩,
          by change ρ (g x₀) = ρ x; have hx' : g x₀ = x := hx; rw [hx']⟩⟩
    have hα : ∀ x, α x ∈ O ↔ x ∈ O := fun x ↦
      ⟨fun ⟨⟨g, hg⟩, hx⟩ ↦
        ⟨⟨α⁻¹ * g, K.mul_mem (K.inv_mem (Subgroup.subset_closure (by simp))) hg⟩,
          by change α⁻¹ (g x₀) = x; have hx' : g x₀ = α x := hx; rw [hx']; simp⟩,
       fun ⟨⟨g, hg⟩, hx⟩ ↦
        ⟨⟨α * g, K.mul_mem (Subgroup.subset_closure (by simp)) hg⟩,
          by change α (g x₀) = α x; have hx' : g x₀ = x := hx; rw [hx']⟩⟩
    orbitCount (ρ.subtypePerm hρ) + orbitCount (α.subtypePerm hα) +
        orbitCount ((α.subtypePerm hα) * (ρ.subtypePerm hρ)) =
      Nat.card O + 2 := by
  intro K O hρ hα
  have hres := IsPlanarMap.restrict h O hρ hα
  set ρO : Perm O := ρ.subtypePerm hρ
  set αO : Perm O := α.subtypePerm hα
  set KO : Subgroup (Perm O) := Subgroup.closure {ρO, αO}
  have hlift : ∀ g ∈ K, ∃ gO ∈ KO, ∀ y : O, (gO y).val = g y.val := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases h with rfl | rfl
      · exact ⟨ρO, Subgroup.subset_closure (by simp), fun _ ↦ rfl⟩
      · exact ⟨αO, Subgroup.subset_closure (by simp), fun _ ↦ rfl⟩
    | one => exact ⟨1, KO.one_mem, fun _ ↦ rfl⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨a₁, ha₁, h₁⟩; rcases ih₂ with ⟨a₂, ha₂, h₂⟩
      refine ⟨a₁ * a₂, KO.mul_mem ha₁ ha₂, fun y ↦ ?_⟩
      change (a₁ (a₂ y)).val = g₁ (g₂ y.val)
      rw [h₁, h₂]
    | inv g _ ih =>
      rcases ih with ⟨a, ha, h₁⟩
      refine ⟨a⁻¹, KO.inv_mem ha, fun y ↦ ?_⟩
      have h' := h₁ (a⁻¹ y)
      rw [Perm.inv_def, a.apply_symm_apply] at h'
      have h'' := congrArg (fun x ↦ g⁻¹ x) h'
      simpa using h''.symm
  have htrans : IsPretransitive KO O := by
    refine ⟨fun y z ↦ ?_⟩
    obtain ⟨⟨gy, hgy⟩, hgy_eq⟩ := y.property
    obtain ⟨⟨gz, hgz⟩, hgz_eq⟩ := z.property
    have hgy' : gy x₀ = y.val := hgy_eq
    have hgz' : gz x₀ = z.val := hgz_eq
    obtain ⟨gO, hgO, hgO_eq⟩ := hlift (gz * gy⁻¹) (K.mul_mem hgz (K.inv_mem hgy))
    refine ⟨⟨gO, hgO⟩, Subtype.ext ?_⟩
    change (gO y).val = z.val
    rw [hgO_eq y]
    change gz (gy⁻¹ y.val) = z.val
    rw [← hgy', Perm.inv_def, gy.symm_apply_apply, hgz']
  have hne : Nonempty O := ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
  have hcard : Nat.card (orbitRel.Quotient KO O) = 1 :=
    @MulAction.card_orbitRelQuotient_eq_one KO O _ _ _ htrans
  have h2 := hres.2
  rw [hcard] at h2
  exact h2

end PlanarMap

/-! ### 2. Map Planarity (`IsMapPlanar`) and Wagner Planarity -/

section MapPlanar

/-- A simple graph `G` is **map-planar** if it can be realized on a finite planar dart map
`(ρ, α)` on `Fin n` with vertex labels `vtx : Fin n → Option V` constant on `ρ`-cycles,
injective on `some`-labeled `ρ`-cycles, and realizing every edge of `G` by an `α`-pair. -/
def IsMapPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (ρ α : Perm (Fin n)) (vtx : Fin n → Option V),
    IsPlanarMap ρ α ∧
    (∀ x, vtx (ρ x) = vtx x) ∧
    (∀ x y v, vtx x = some v → vtx y = some v → ρ.SameCycle x y) ∧
    (∀ u v, G.Adj u v → ∃ x, vtx x = some u ∧ vtx (α x) = some v)

/-- Subgraph copies preserve `IsMapPlanar`. -/
theorem IsMapPlanar.of_copy {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H.Copy G) (hG : G.IsMapPlanar) : H.IsMapPlanar := by
  classical
  rcases hG with ⟨n, ρ, α, vtx, hmap, hconst, hinj, hadj⟩
  let vtx' : Fin n → Option W := fun x ↦
    match vtx x with
    | none => none
    | some v => if h : ∃ w, f w = v then some h.choose else none
  refine ⟨n, ρ, α, vtx', hmap, fun x ↦ ?_, fun x y w hx hy ↦ ?_, fun u v huv ↦ ?_⟩
  · simp only [vtx', hconst x]
  · have hpull : ∀ z, vtx' z = some w → vtx z = some (f w) := by
      intro z hz
      simp only [vtx'] at hz
      cases hzv : vtx z with
      | none => simp [hzv] at hz
      | some v =>
        simp only [hzv] at hz
        split_ifs at hz with hex
        · cases hz
          rw [hex.choose_spec]
    exact hinj x y (f w) (hpull x hx) (hpull y hy)
  · obtain ⟨x, hxu, hxv⟩ := hadj (f u) (f v) (f.toHom.map_adj huv)
    refine ⟨x, ?_, ?_⟩
    · simp only [vtx', hxu]
      have hex : ∃ w, f w = f u := ⟨u, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg some (f.injective hex.choose_spec)
    · simp only [vtx', hxv]
      have hex : ∃ w, f w = f v := ⟨v, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact congrArg some (f.injective hex.choose_spec)

/-- Single-edge contraction preserves `IsMapPlanar`. -/
theorem IsMapPlanar.contractEdge {V : Type*} {G : SimpleGraph V} (hG : G.IsMapPlanar)
    {u v : V} (huv : G.Adj u v) : (G.contractEdge s(u, v)).IsMapPlanar := by
  classical
  rcases hG with ⟨n, ρ, α, vtx, hmap, hconst, hinj, hadj⟩
  obtain ⟨x₀, hx₀u, hx₀v⟩ := hadj u v huv
  have hinv_const : ∀ z, vtx (ρ⁻¹ z) = vtx z := fun z ↦ by
    have := hconst (ρ⁻¹ z); rw [Perm.inv_def, ρ.apply_symm_apply] at this; exact this.symm
  have hvtx_pow : ∀ (k : ℤ) (x : Fin n), vtx ((ρ ^ k) x) = vtx x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih => intro x; rw [zpow_add_one, Perm.mul_apply, ih (ρ x), hconst x]
    | pred k ih => intro x; rw [zpow_sub_one, Perm.mul_apply, ih (ρ⁻¹ x), hinv_const x]
  have hvtx_same : ∀ x y, ρ.SameCycle x y → vtx x = vtx y := fun x y ⟨k, hk⟩ ↦ by
    rw [← hk, hvtx_pow]
  have hns : ¬ ρ.SameCycle x₀ (α x₀) := by
    intro hcyc
    have := hvtx_same x₀ (α x₀) hcyc
    rw [hx₀u, hx₀v] at this
    exact huv.ne (Option.some.inj this)
  set ρ' : Perm (Fin n) := TauCeti.contractRot ρ α x₀
  set α' : Perm (Fin n) := TauCeti.deleteInvolution α x₀
  have hρ'_def : ρ' = Equiv.swap x₀ (α x₀) * ρ := TauCeti.contractRot_def ρ α x₀
  let vtx' : Fin n → Option (Quotient (edgeSetoid s(u, v))) :=
    fun x ↦ (vtx x).map (contractProj s(u, v))
  have hproj_uv : contractProj s(u, v) u = contractProj s(u, v) v :=
    contractProj_eq_iff.mpr (Or.inr rfl)
  refine ⟨n, ρ', α', vtx', IsPlanarMap.contract hmap x₀ hns,
    fun x ↦ ?_, fun x y c hx hy ↦ ?_, fun c₁ c₂ hc ↦ ?_⟩
  · have hρ'x : ρ' x = Equiv.swap x₀ (α x₀) (ρ x) := by rw [hρ'_def]; rfl
    simp only [vtx', hρ'x]
    by_cases h1 : ρ x = x₀
    · rw [h1, Equiv.swap_apply_left, ← hconst x, h1, hx₀u, hx₀v]
      simp [hproj_uv]
    · by_cases h2 : ρ x = α x₀
      · rw [h2, Equiv.swap_apply_right, ← hconst x, h2, hx₀u, hx₀v]
        simp [hproj_uv]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hconst x]
  · simp only [vtx', Option.map_eq_some_iff] at hx hy
    rcases hx with ⟨a, hxa, rfl⟩
    rcases hy with ⟨b, hyb, hba⟩
    rw [hρ'_def]
    have hsc := sameCycle_swap_mul_of_not_sameCycle hns
    rcases contractProj_eq_iff.mp hba.symm with rfl | hpair
    · exact hsc.2 x y (hinj x y a hxa hyb)
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hsc.2 x x₀ (hinj x x₀ a hxa hx₀u)).trans
          (hsc.1.trans (hsc.2 (α x₀) y (hinj (α x₀) y b hx₀v hyb)))
      · exact (hsc.2 x (α x₀) (hinj x (α x₀) a hxa hx₀v)).trans
          (hsc.1.symm.trans (hsc.2 x₀ y (hinj x₀ y b hx₀u hyb)))
  · rcases contractEdge_adj_iff.mp hc with ⟨hne, a, b, hab, rfl, rfl⟩
    obtain ⟨x, hxa, hxb⟩ := hadj a b hab
    have hne1 : x ≠ x₀ := by
      rintro rfl
      have hau : a = u := Option.some.inj (hxa.symm.trans hx₀u)
      have hbv : b = v := Option.some.inj (hxb.symm.trans hx₀v)
      exact hne (by subst hau; subst hbv; exact hproj_uv)
    have hne2 : x ≠ α x₀ := by
      rintro rfl
      have hav : a = v := Option.some.inj (hxa.symm.trans hx₀v)
      have hbu : b = u := Option.some.inj (by rw [hmap.1 x₀] at hxb; exact hxb.symm.trans hx₀u)
      exact hne (by subst hav; subst hbu; exact hproj_uv.symm)
    refine ⟨x, by simp [vtx', hxa], ?_⟩
    rw [TauCeti.deleteInvolution_apply_of_ne hmap.1 hne1 hne2]
    simp [vtx', hxb]

/-- Every finite minor of a map-planar graph is map-planar. -/
theorem IsMapPlanar.of_isMinor {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (hHG : IsMinor H G) (hG : G.IsMapPlanar) :
    H.IsMapPlanar := by
  cases nonempty_fintype W
  cases nonempty_fintype V
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card W)) := H.map eW.toEmbedding
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
  let isoW : H ≃g H' :=
    { toEquiv := eW
      map_rel_iff' := by
        intro a b
        refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_, fun h ↦ ⟨eW.injective.ne h.ne, a, b, h, rfl, rfl⟩⟩
        rw [← eW.injective hx, ← eW.injective hy]; exact hxy }
  let isoV : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := by
        intro a b
        refine ⟨fun ⟨_, x, y, hxy, hx, hy⟩ ↦ ?_, fun h ↦ ⟨eV.injective.ne h.ne, a, b, h, rfl, rfl⟩⟩
        rw [← eV.injective hx, ← eV.injective hy]; exact hxy }
  have hmin' : IsMinor H' G' :=
    (isoW.symm.toCopy.isMinor.trans hHG).trans isoV.toCopy.isMinor
  have hstep : IsStepMinor H' G' := isMinor_iff_isStepMinor.mp hmin'
  have hG' : G'.IsMapPlanar := hG.of_copy isoV.symm.toCopy
  have haux : ∀ {A B : Type} {F₁ : SimpleGraph A} {F₂ : SimpleGraph B},
      IsStepMinor F₁ F₂ → F₂.IsMapPlanar → F₁.IsMapPlanar := by
    intro A B F₁ F₂ hs
    induction hs with
    | of_copy f => exact fun h ↦ h.of_copy f
    | @contract V₀ G₀ e he =>
      intro h
      induction e using Sym2.ind with
      | _ a b => exact h.contractEdge (G₀.mem_edgeSet.mp he)
    | refl _ => exact id
    | trans _ _ ih₁ ih₂ => exact fun h ↦ ih₁ (ih₂ h)
  exact (haux hstep hG').of_copy isoW.toCopy

private lemma isPlanarMap_delete_finset {X : Type*} [Finite X]
    {ρ α : Perm X} (h : IsPlanarMap ρ α) (T : Finset X)
    (hT : ∀ x, x ∈ T ↔ α x ∈ T) :
    ∃ α' : Perm X, IsPlanarMap ρ α' ∧
      (∀ x ∈ T, α' x = x) ∧ (∀ x ∉ T, α' x = α x) := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | ind k ih =>
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let T' : Finset X := (T.erase x).erase (α x)
      have hT'_sub : T' ⊆ T := fun y hy ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hT'_inv : ∀ y, y ∈ T' ↔ α y ∈ T' := by
        intro y
        simp only [T', Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun heq ↦ h2 (α.injective heq), fun heq ↦ h1 (by rw [← heq, h.1 y]),
            (hT y).mp h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun heq ↦ h2 (by rw [heq, h.1 x]), fun heq ↦ h1 (by rw [heq]),
            (hT y).mpr h3⟩
      have hlt : T'.card < k := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hT'_sub, fun heq ↦ by
            have : x ∈ T' := heq ▸ hx
            simp [T'] at this⟩)
      obtain ⟨α₁, hmap₁, hfix₁, hkeep₁⟩ := ih T'.card hlt T' hT'_inv rfl
      have hx_not : x ∉ T' := by simp [T']
      have hα₁x : α₁ x = α x := hkeep₁ x hx_not
      refine ⟨TauCeti.deleteInvolution α₁ x, IsPlanarMap.delete hmap₁ x, ?_, ?_⟩
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; exact TauCeti.deleteInvolution_apply_self α₁ y
        · by_cases hyα : y = α x
          · subst hyα
            rw [← hα₁x]
            exact TauCeti.deleteInvolution_apply_partner hmap₁.1 x
          · have hy' : y ∈ T' := by simp [T', hy, hyx, hyα]
            rw [TauCeti.deleteInvolution_apply_of_ne hmap₁.1 hyx (hα₁x.symm ▸ hyα)]
            exact hfix₁ y hy'
      · intro y hy
        have hyx : y ≠ x := fun heq ↦ hy (heq ▸ hx)
        have hyα : y ≠ α x := fun heq ↦ hy (heq ▸ (hT x).mp hx)
        have hy' : y ∉ T' := fun h' ↦ hy (hT'_sub h')
        rw [TauCeti.deleteInvolution_apply_of_ne hmap₁.1 hyx (hα₁x.symm ▸ hyα)]
        exact hkeep₁ y hy'
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨α, h, by simp, fun _ _ ↦ rfl⟩

/-- Prunes a planar map realization of a connected graph `G` with `δ(G) ≥ 2` to a single
connected Euler-characteristic-`2` component with exactly one active dart pair per edge of `G`. -/
private lemma exists_pruned_map_of_isMapPlanar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hmp : G.IsMapPlanar) :
    ∃ (X : Type) (_ : Fintype X) (ρ α : Perm X) (lbl : X → V),
      Function.Involutive α ∧
      orbitCount ρ + orbitCount α + orbitCount (α * ρ) = Fintype.card X + 2 ∧
      (∀ x, lbl (ρ x) = lbl x) ∧
      (∀ x y, lbl x = lbl y → ρ.SameCycle x y) ∧
      (∀ x, α x ≠ x → G.Adj (lbl x) (lbl (α x))) ∧
      (∀ u v, G.Adj u v → ∃ x, α x ≠ x ∧ lbl x = u ∧ lbl (α x) = v) ∧
      (∀ x y, α x ≠ x → α y ≠ y → lbl x = lbl y → lbl (α x) = lbl (α y) → x = y) := by
  classical
  rcases hmp with ⟨n, ρ, α, vtx, hmap, hconst, hinj, hadj⟩
  have hpick : ∀ e : G.edgeFinset, ∃ x : Fin n, ∃ u v : V,
      e.val = s(u, v) ∧ G.Adj u v ∧ vtx x = some u ∧ vtx (α x) = some v := by
    rintro ⟨e, he⟩
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he'
      obtain ⟨x, hxu, hxv⟩ := hadj u v huv
      exact ⟨x, u, v, rfl, huv, hxu, hxv⟩
  let chosen : G.edgeFinset → Fin n := fun e ↦ (hpick e).choose
  have hchosen : ∀ e : G.edgeFinset, ∃ u v : V,
      e.val = s(u, v) ∧ G.Adj u v ∧ vtx (chosen e) = some u ∧ vtx (α (chosen e)) = some v :=
    fun e ↦ (hpick e).choose_spec
  let Skeep : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ ∃ e : G.edgeFinset, x = chosen e ∨ x = α (chosen e)
  have hSkeep_inv : ∀ x, x ∈ Skeep ↔ α x ∈ Skeep := by
    intro x
    simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, rfl | rfl⟩
      · exact ⟨e, Or.inr rfl⟩
      · exact ⟨e, Or.inl (hmap.1 (chosen e))⟩
    · rintro ⟨e, h1 | h2⟩
      · exact ⟨e, Or.inr (by rw [← h1, hmap.1 x])⟩
      · exact ⟨e, Or.inl (α.injective h2)⟩
  obtain ⟨α', hmap', hfix, hkeep⟩ :=
    isPlanarMap_delete_finset hmap Skeepᶜ fun x ↦ by
      simp only [Finset.mem_compl]; exact not_congr (hSkeep_inv x)
  have hact_iff : ∀ x, α' x ≠ x ↔ x ∈ Skeep := by
    intro x
    by_cases hx : x ∈ Skeep
    · rw [hkeep x (Finset.mem_compl.not.mpr (not_not.mpr hx))]
      refine ⟨fun _ ↦ hx, fun _ hEq ↦ ?_⟩
      simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨e, rfl | rfl⟩
      · rcases hchosen e with ⟨u, v, _, huv, h1, h2⟩
        exact huv.ne (Option.some.inj (h1.symm.trans (hEq ▸ h2)))
      · rcases hchosen e with ⟨u, v, _, huv, h1, h2⟩
        rw [hmap.1 (chosen e)] at hEq
        exact huv.ne (Option.some.inj (h1.symm.trans ((congrArg vtx hEq).trans h2)))
    · rw [hfix x (Finset.mem_compl.mpr hx)]
      simp [hx]
  have hact_adj : ∀ x, α' x ≠ x → ∃ u v, G.Adj u v ∧ vtx x = some u ∧ vtx (α' x) = some v := by
    intro x hx
    have hxs : x ∈ Skeep := (hact_iff x).mp hx
    rw [hkeep x (Finset.mem_compl.not.mpr (not_not.mpr hxs))]
    simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
    rcases hxs with ⟨e, rfl | rfl⟩
    · rcases hchosen e with ⟨u, v, _, huv, h1, h2⟩; exact ⟨u, v, huv, h1, h2⟩
    · rcases hchosen e with ⟨u, v, _, huv, h1, h2⟩
      exact ⟨v, u, huv.symm, h2, by rw [hmap.1]; exact h1⟩
  have hact_exists : ∀ u v, G.Adj u v →
      ∃ x, α' x ≠ x ∧ vtx x = some u ∧ vtx (α' x) = some v := by
    intro u v huv
    let e : G.edgeFinset := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
    rcases hchosen e with ⟨a, b, heq, _, ha, hb⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hmem : chosen e ∈ Skeep := by
        simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨e, Or.inl rfl⟩
      refine ⟨chosen e, (hact_iff _).mpr hmem, ha, ?_⟩
      rw [hkeep _ (Finset.mem_compl.not.mpr (not_not.mpr hmem))]; exact hb
    · have hmem : α (chosen e) ∈ Skeep := by
        simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨e, Or.inr rfl⟩
      refine ⟨α (chosen e), (hact_iff _).mpr hmem, hb, ?_⟩
      rw [hkeep _ (Finset.mem_compl.not.mpr (not_not.mpr hmem)), hmap.1]; exact ha
  have hact_unique : ∀ x y u v, α' x ≠ x → α' y ≠ y →
      vtx x = some u → vtx (α' x) = some v → vtx y = some u → vtx (α' y) = some v → x = y := by
    intro x y u v hx hy hxu hxv hyu hyv
    have hxs : x ∈ Skeep := (hact_iff x).mp hx
    have hys : y ∈ Skeep := (hact_iff y).mp hy
    rw [hkeep x (Finset.mem_compl.not.mpr (not_not.mpr hxs))] at hxv
    rw [hkeep y (Finset.mem_compl.not.mpr (not_not.mpr hys))] at hyv
    simp only [Skeep, Finset.mem_filter, Finset.mem_univ, true_and] at hxs hys
    rcases hxs with ⟨e₁, h1⟩; rcases hys with ⟨e₂, h2⟩
    have hedge : ∀ (e : G.edgeFinset) (z : Fin n),
        (z = chosen e ∨ z = α (chosen e)) → vtx z = some u → vtx (α z) = some v →
        e.val = s(u, v) := by
      intro e z hz hzu hzv
      rcases hchosen e with ⟨a, b, he, _, ha, hb⟩
      rcases hz with rfl | rfl
      · have hau : u = a := Option.some.inj (hzu.symm.trans ha)
        have hbv : v = b := Option.some.inj (hzv.symm.trans hb)
        rw [hau, hbv]; exact he
      · have hub : u = b := Option.some.inj (hzu.symm.trans hb)
        rw [hmap.1] at hzv
        have hva : v = a := Option.some.inj (hzv.symm.trans ha)
        rw [hub, hva]; exact he.trans Sym2.eq_swap
    have heq : e₁ = e₂ := Subtype.ext ((hedge e₁ x h1 hxu hxv).trans (hedge e₂ y h2 hyu hyv).symm)
    subst heq
    have huv : u ≠ v := by
      rcases hact_adj x hx with ⟨a, b, hab, ha, hb⟩
      rw [hkeep x (Finset.mem_compl.not.mpr (not_not.mpr ((hact_iff x).mp hx)))] at hb
      have hau : u = a := Option.some.inj (hxu.symm.trans ha)
      have hbv : v = b := Option.some.inj (hxv.symm.trans hb)
      rw [hau, hbv]; exact hab.ne
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rfl
    · rw [hmap.1] at hyv
      exact (huv (Option.some.inj (hxu.symm.trans hyv))).elim
    · rw [hmap.1] at hxv
      exact (huv (Option.some.inj (hyu.symm.trans hxv))).elim
    · rfl
  obtain ⟨v₀⟩ := hconn.nonempty
  have hdeg₀ : 0 < G.degree v₀ := Nat.lt_of_lt_of_le (by decide) (hdeg v₀)
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree v₀).symm ▸ hdeg₀)
  obtain ⟨x₀, _, hx₀v, _⟩ := hact_exists v₀ w₀ ((G.mem_neighborFinset v₀ w₀).mp hw₀)
  set K : Subgroup (Perm (Fin n)) := Subgroup.closure {ρ, α'}
  set O : Set (Fin n) := MulAction.orbit K x₀
  have hρO : ∀ x, ρ x ∈ O ↔ x ∈ O := fun x ↦
    ⟨fun ⟨⟨g, hg⟩, hx⟩ ↦
      ⟨⟨ρ⁻¹ * g, K.mul_mem (K.inv_mem (Subgroup.subset_closure (by simp))) hg⟩,
        by change ρ⁻¹ (g x₀) = x; have hx' : g x₀ = ρ x := hx; rw [hx']; simp⟩,
     fun ⟨⟨g, hg⟩, hx⟩ ↦
      ⟨⟨ρ * g, K.mul_mem (Subgroup.subset_closure (by simp)) hg⟩,
        by change ρ (g x₀) = ρ x; have hx' : g x₀ = x := hx; rw [hx']⟩⟩
  have hαO : ∀ x, α' x ∈ O ↔ x ∈ O := fun x ↦
    ⟨fun ⟨⟨g, hg⟩, hx⟩ ↦
      ⟨⟨α'⁻¹ * g, K.mul_mem (K.inv_mem (Subgroup.subset_closure (by simp))) hg⟩,
        by change α'⁻¹ (g x₀) = x; have hx' : g x₀ = α' x := hx; rw [hx']; simp⟩,
     fun ⟨⟨g, hg⟩, hx⟩ ↦
      ⟨⟨α' * g, K.mul_mem (Subgroup.subset_closure (by simp)) hg⟩,
        by change α' (g x₀) = α' x; have hx' : g x₀ = x := hx; rw [hx']⟩⟩
  have hpres_isSome : ∀ g ∈ K, ∀ y, (vtx (g y)).isSome = (vtx y).isSome := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g' h' =>
      rcases h' with h1 | h2
      · intro y; rw [h1, hconst y]
      · intro y; rw [h2]
        by_cases hact : α' y ≠ y
        · rcases hact_adj y hact with ⟨u, w, _, hu, hw⟩; rw [hu, hw]; rfl
        · push Not at hact; rw [hact]
    | one => intro y; rfl
    | mul g₁ g₂ _ _ ih₁ ih₂ => intro y; exact (ih₁ (g₂ y)).trans (ih₂ y)
    | inv g' _ ih =>
      intro y; have := ih (g'⁻¹ y); rw [Perm.inv_def, g'.apply_symm_apply] at this; exact this.symm
  have hO_some : ∀ x ∈ O, ∃ v : V, vtx x = some v := by
    rintro x ⟨⟨g, hg⟩, hgx⟩
    have hgx' : g x₀ = x := hgx
    have h := hpres_isSome g hg x₀
    rw [hgx', hx₀v] at h
    exact Option.isSome_iff_exists.mp h
  have hO_all_some : ∀ x, (∃ v : V, vtx x = some v) → x ∈ O := by
    intro x ⟨u, hxu⟩
    have hreach : ∀ {a b : V}, G.Walk a b →
        ∀ xa xb, vtx xa = some a → vtx xb = some b → xa ∈ O → xb ∈ O := by
      intro a b p
      induction p with
      | nil =>
        intro xa xb ha hb hxa
        obtain ⟨k, hk⟩ := hinj xa xb _ ha hb
        obtain ⟨⟨g, hg⟩, hgx⟩ := hxa
        have hgx' : g x₀ = xa := hgx
        exact ⟨⟨ρ ^ k * g, K.mul_mem (K.zpow_mem (Subgroup.subset_closure (by simp)) k) hg⟩,
          by change (ρ ^ k) (g x₀) = xb; rw [hgx', hk]⟩
      | @cons a b c hab _ ih =>
        intro xa xc ha hc hxa
        obtain ⟨y, _, hya, hyb⟩ := hact_exists a b hab
        have hyO : y ∈ O := by
          obtain ⟨k, hk⟩ := hinj xa y a ha hya
          obtain ⟨⟨g, hg⟩, hgx⟩ := hxa
          have hgx' : g x₀ = xa := hgx
          exact ⟨⟨ρ ^ k * g, K.mul_mem (K.zpow_mem (Subgroup.subset_closure (by simp)) k) hg⟩,
            by change (ρ ^ k) (g x₀) = y; rw [hgx', hk]⟩
        exact ih (α' y) xc hyb hc ((hαO y).mpr hyO)
    obtain ⟨p⟩ := hconn.preconnected v₀ u
    exact hreach p x₀ x hx₀v hxu (MulAction.mem_orbit_self x₀)
  set ρO : Perm O := ρ.subtypePerm hρO
  set αO : Perm O := α'.subtypePerm hαO
  let lbl : O → V := fun y ↦ (hO_some y.val y.property).choose
  have hlbl : ∀ y : O, vtx y.val = some (lbl y) := fun y ↦ (hO_some y.val y.property).choose_spec
  have heuler := IsPlanarMap.restrict_orbit_euler hmap' x₀
  dsimp only at heuler
  rw [Nat.card_eq_fintype_card] at heuler
  refine ⟨O, inferInstance, ρO, αO, lbl, fun y ↦ Subtype.ext (hmap'.1 y.val), heuler,
    fun y ↦ Option.some.inj ((hlbl (ρO y)).symm.trans ((hconst y.val).trans (hlbl y))),
    fun y₁ y₂ hfeq ↦ ?_, fun y hy ↦ ?_, fun u v huv ↦ ?_, fun y₁ y₂ hy₁ hy₂ h1 h2 ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hinj y₁.val y₂.val (lbl y₁) (hlbl y₁) (hfeq ▸ hlbl y₂)
    refine ⟨k, Subtype.ext ?_⟩
    have hinv : ∀ z : O, (ρO⁻¹ z).val = ρ⁻¹ z.val := fun z ↦
      ρ.injective (by
        have h1 : (ρO (ρO⁻¹ z)).val = z.val := by
          have := congrArg Subtype.val (ρO.apply_symm_apply z)
          rwa [← Perm.inv_def] at this
        change ρ (ρO⁻¹ z).val = z.val at h1
        rw [h1, Perm.inv_def, ρ.apply_symm_apply])
    have hcoe : ∀ (m : ℤ) (z : O), ((ρO ^ m) z).val = (ρ ^ m) z.val := by
      intro m
      induction m using Int.induction_on with
      | zero => intro z; simp
      | succ m ih =>
        intro z
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, ih (ρO z)]
        rfl
      | pred m ih =>
        intro z
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, ih (ρO⁻¹ z), hinv z]
    rw [hcoe k y₁, hk]
  · have hy' : α' y.val ≠ y.val := fun h ↦ hy (Subtype.ext h)
    obtain ⟨u, w, huw, hu, hw⟩ := hact_adj y.val hy'
    have h1 : lbl y = u := Option.some.inj ((hlbl y).symm.trans hu)
    have h2 : lbl (αO y) = w := Option.some.inj ((hlbl (αO y)).symm.trans hw)
    rwa [h1, h2]
  · obtain ⟨x, hx, hxu, hxv⟩ := hact_exists u v huv
    let y : O := ⟨x, hO_all_some x ⟨u, hxu⟩⟩
    refine ⟨y, fun h ↦ hx (congrArg Subtype.val h),
      Option.some.inj ((hlbl y).symm.trans hxu), Option.some.inj ((hlbl (αO y)).symm.trans hxv)⟩
  · apply Subtype.ext
    exact hact_unique y₁.val y₂.val (lbl y₁) (lbl (αO y₁))
      (fun h ↦ hy₁ (Subtype.ext h)) (fun h ↦ hy₂ (Subtype.ext h))
      (hlbl y₁) (hlbl (αO y₁)) (h1 ▸ hlbl y₂) (h2 ▸ hlbl (αO y₂))

private lemma euler_edge_bound_of_isMapPlanar {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v : V, 2 ≤ G.degree v) (hmp : G.IsMapPlanar) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V ∧
      (G.CliqueFree 3 → G.edgeFinset.card + 4 ≤ 2 * Fintype.card V) := by
  classical
  obtain ⟨X, _, ρ, α, lbl, hα_inv, heuler, hconst, hinj, hact_adj, hact_exists, hact_unique⟩ :=
    exists_pruned_map_of_isMapPlanar hconn hdeg hmp
  set φ : Perm X := α * ρ
  have hlbl_pow : ∀ (m : ℕ) (z : X), lbl ((ρ ^ m) z) = lbl z := by
    intro m z
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Perm.mul_apply, hconst, ih]
  have hV_eq : orbitCount ρ = Fintype.card V := by
    have hsc : ∀ x y : X, ρ.SameCycle x y ↔ lbl x = lbl y := fun x y ↦
      ⟨fun h ↦ by obtain ⟨m, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h; exact (hlbl_pow m x).symm,
       hinj x y⟩
    have hex_v : ∀ v : V, ∃ x : X, lbl x = v := fun v ↦ by
      have hd : 0 < G.degree v := Nat.lt_of_lt_of_le (by decide) (hdeg v)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree v).symm ▸ hd)
      obtain ⟨x, _, hxv, _⟩ := hact_exists v w ((G.mem_neighborFinset v w).mp hw)
      exact ⟨x, hxv⟩
    let eV : Quotient (SameCycle.setoid ρ) ≃ V :=
      { toFun := Quotient.lift lbl fun _ _ h ↦ (hsc _ _).mp h
        invFun := fun v ↦ ⟦(hex_v v).choose⟧
        left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
          Quotient.sound ((hsc _ _).mpr (hex_v (lbl x)).choose_spec)
        right_inv := fun v ↦ (hex_v v).choose_spec }
    rw [orbitCount_def, Nat.card_congr eV, Nat.card_eq_fintype_card]
  have hmoved_card : Fintype.card {x : X // α x ≠ x} = 2 * G.edgeFinset.card := by
    have hbij : Fintype.card {x : X // α x ≠ x} = Fintype.card G.Dart := by
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(lbl x.val, lbl (α x.val)), hact_adj x.val x.property⟩
          invFun := fun d ↦
            ⟨(hact_exists d.fst d.snd d.adj).choose,
              (hact_exists d.fst d.snd d.adj).choose_spec.1⟩
          left_inv := fun x ↦ Subtype.ext (hact_unique _ x.val
            (hact_exists (lbl x.val) (lbl (α x.val))
                (hact_adj x.val x.property)).choose_spec.1 x.property
            (hact_exists (lbl x.val) (lbl (α x.val)) (hact_adj x.val x.property)).choose_spec.2.1
            (hact_exists (lbl x.val) (lbl (α x.val)) (hact_adj x.val x.property)).choose_spec.2.2)
          right_inv := fun d ↦ by
            cases d with | mk p hp =>
            cases p with | mk u v =>
            apply Dart.ext; apply Prod.ext
            · exact (hact_exists u v hp).choose_spec.2.1
            · exact (hact_exists u v hp).choose_spec.2.2 }
    rw [hbij, G.dart_card_eq_twice_card_edges]
  have hE_eq : involutionEdgeCount α = G.edgeFinset.card := by
    have h2 := TauCeti.two_mul_involutionEdgeCount hα_inv
    rw [hmoved_card] at h2; omega
  have heuler_int : Fintype.card V + orbitCount φ = G.edgeFinset.card + 2 := by
    have hsum := TauCeti.involutionEdgeCount_add_orbitCount α
    rw [hV_eq] at heuler; omega
  let A : Finset X := Finset.univ.filter fun x ↦ α (ρ x) ≠ ρ x
  have hA_card : A.card = 2 * G.edgeFinset.card := by
    have hbij : A.card = Fintype.card {x : X // α x ≠ x} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun y ↦ ⟨ρ y.val, (Finset.mem_filter.mp y.property).2⟩
          invFun := fun z ↦ ⟨ρ⁻¹ z.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using
              z.property⟩⟩
          left_inv := fun y ↦ Subtype.ext (by simp)
          right_inv := fun z ↦ Subtype.ext (by simp) }
    rw [hbij, hmoved_card]
  have hA_nonempty_of_face : ∀ y : X, ∃ z ∈ A, φ.SameCycle y z := by
    intro y
    by_contra hnone
    push Not at hnone
    have hφ_eq : ∀ z, φ.SameCycle y z → φ z = ρ z := fun z hz ↦ by
      have hnotA : z ∉ A := fun hA ↦ hnone z hA hz
      simpa [A, φ] using hnotA
    have hpow : ∀ k : ℕ, (φ ^ k) y = (ρ ^ k) y := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : φ ((φ ^ k) y) = ρ ((φ ^ k) y) := hφ_eq ((φ ^ k) y) ⟨k, by rw [zpow_natCast]⟩
        calc (φ ^ (k + 1)) y = φ ((φ ^ k) y) := by rw [pow_succ', Perm.mul_apply φ (φ ^ k)]
          _ = ρ ((ρ ^ k) y) := by rw [h1, ih]
          _ = (ρ ^ (k + 1)) y := by rw [pow_succ', Perm.mul_apply ρ (ρ ^ k)]
    have hdv : 0 < G.degree (lbl y) := Nat.lt_of_lt_of_le (by decide) (hdeg (lbl y))
    obtain ⟨w, hw⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree (lbl y)).symm ▸ hdv)
    obtain ⟨x, hxact, hxv, _⟩ := hact_exists (lbl y) w ((G.mem_neighborFinset (lbl y) w).mp hw)
    have hρcyc : ρ.SameCycle y (ρ⁻¹ x) := hinj y (ρ⁻¹ x) (by
      have := hconst (ρ⁻¹ x)
      rw [Perm.inv_def, ρ.apply_symm_apply] at this
      exact hxv.symm.trans this)
    obtain ⟨m, hm⟩ := Perm.SameCycle.exists_nat_pow_eq hρcyc
    have hφcyc : φ.SameCycle y (ρ⁻¹ x) := ⟨m, by rw [zpow_natCast, hpow m, hm]⟩
    have hmemA : ρ⁻¹ x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxact⟩
    exact hnone (ρ⁻¹ x) hmemA hφcyc
  have hnext_ex : ∀ y ∈ A, ∃ k : ℕ, (φ ^ (k + 1)) y ∈ A := by
    intro y hy
    have hper := φ.injective.mem_periodicPts y
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
    refine ⟨Function.minimalPeriod φ y - 1, ?_⟩
    rw [Nat.sub_add_cancel hpos]
    have hfix' : (φ ^ Function.minimalPeriod φ y) y = y := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := φ) (x := y)
    rwa [hfix']
  have hnext_step : ∀ y (hy : y ∈ A),
      let k := Nat.find (hnext_ex y hy)
      let y' := (φ ^ (k + 1)) y
      y' ∈ A ∧ φ.SameCycle y y' ∧
        (∀ j < k, α (ρ ((ρ ^ j) (φ y))) = ρ ((ρ ^ j) (φ y))) ∧
        y' = (ρ ^ k) (φ y) := by
    intro y hy
    set k := Nat.find (hnext_ex y hy)
    have hk_mem : (φ ^ (k + 1)) y ∈ A := Nat.find_spec (hnext_ex y hy)
    have hk_min : ∀ j < k, (φ ^ (j + 1)) y ∉ A := fun j hj ↦ Nat.find_min (hnext_ex y hy) hj
    have hpow : ∀ j ≤ k, (φ ^ j) (φ y) = (ρ ^ j) (φ y) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hjlt : j < k := Nat.lt_of_succ_le hj
        have hnotA : (φ ^ (j + 1)) y ∉ A := hk_min j hjlt
        have heq : (φ ^ j) (φ y) = (φ ^ (j + 1)) y := by
          rw [pow_succ, Perm.mul_apply (φ ^ j) φ]
        have hstep : φ ((φ ^ j) (φ y)) = ρ ((φ ^ j) (φ y)) := by
          rw [heq]; simpa [A, φ] using hnotA
        calc (φ ^ (j + 1)) (φ y) = φ ((φ ^ j) (φ y)) := by rw [pow_succ', Perm.mul_apply φ (φ ^ j)]
          _ = ρ ((ρ ^ j) (φ y)) := by rw [hstep, ih (Nat.le_of_lt hjlt)]
          _ = (ρ ^ (j + 1)) (φ y) := by rw [pow_succ', Perm.mul_apply ρ (ρ ^ j)]
    refine ⟨hk_mem, ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩, fun j hj ↦ ?_, ?_⟩
    · have hnotA : (φ ^ (j + 1)) y ∉ A := hk_min j hj
      have heq : (ρ ^ j) (φ y) = (φ ^ (j + 1)) y := by
        rw [← hpow j (Nat.le_of_lt hj), pow_succ, Perm.mul_apply (φ ^ j) φ]
      rw [heq]; simpa [A] using hnotA
    · rw [pow_succ, Perm.mul_apply (φ ^ k) φ, hpow k (le_refl k)]
  have hnext_adj : ∀ y (hy : y ∈ A),
      G.Adj (lbl y) (lbl ((φ ^ (Nat.find (hnext_ex y hy) + 1)) y)) ∧
        lbl ((φ ^ (Nat.find (hnext_ex y hy) + 1)) y) = lbl (φ y) := by
    intro y hy
    have hst := hnext_step y hy
    have hact : α (ρ y) ≠ ρ y := (Finset.mem_filter.mp hy).2
    have hlbl_eq : lbl ((φ ^ (Nat.find (hnext_ex y hy) + 1)) y) = lbl (φ y) := by
      rw [hst.2.2.2, hlbl_pow]
    refine ⟨?_, hlbl_eq⟩
    rw [hlbl_eq, ← hconst y]
    exact hact_adj (ρ y) hact
  have hnext_ne : ∀ y (hy : y ∈ A), (φ ^ (Nat.find (hnext_ex y hy) + 1)) y ≠ y := fun y hy heq ↦
    (hnext_adj y hy).1.ne (congrArg lbl heq).symm
  have hnext2_ne : ∀ y (hy : y ∈ A),
      let y₁ := (φ ^ (Nat.find (hnext_ex y hy) + 1)) y
      let hy₁ : y₁ ∈ A := (hnext_step y hy).1
      (φ ^ (Nat.find (hnext_ex y₁ hy₁) + 1)) y₁ ≠ y := by
    intro y hy y₁ hy₁ heq2
    have hact_y : α (ρ y) ≠ ρ y := (Finset.mem_filter.mp hy).2
    have hact_y₁ : α (ρ y₁) ≠ ρ y₁ := (Finset.mem_filter.mp hy₁).2
    have hact_φy : α (φ y) ≠ φ y := by
      change α (α (ρ y)) ≠ α (ρ y); rw [hα_inv]; exact hact_y.symm
    have hρy₁_eq : ρ y₁ = φ y := by
      refine hact_unique (ρ y₁) (φ y) hact_y₁ hact_φy ?_ ?_
      · rw [hconst y₁]; exact (hnext_adj y hy).2
      · have h1 : lbl (α (ρ y₁)) = lbl y := by
          have := (hnext_adj y₁ hy₁).2; rw [heq2] at this; exact this.symm
        have h2 : lbl (α (φ y)) = lbl y := by
          change lbl (α (α (ρ y))) = lbl y; rw [hα_inv, hconst]
        exact h1.trans h2.symm
    have hst := hnext_step y hy
    set k := Nat.find (hnext_ex y hy)
    have hper_k : (ρ ^ (k + 1)) (φ y) = φ y := by
      rw [pow_succ', Perm.mul_apply, ← hst.2.2.2, hρy₁_eq]
    have hinact : ∀ j < k, α ((ρ ^ (j + 1)) (φ y)) = (ρ ^ (j + 1)) (φ y) := fun j hj ↦ by
      rw [pow_succ', Perm.mul_apply]; exact hst.2.2.1 j hj
    have hdegw : 2 ≤ (G.neighborFinset (lbl (φ y))).card := by
      rw [G.card_neighborFinset_eq_degree]; exact hdeg (lbl (φ y))
    have hne_sub : ((G.neighborFinset (lbl (φ y))).erase (lbl y)).Nonempty := by
      rw [← Finset.card_pos]
      by_cases hmem : lbl y ∈ G.neighborFinset (lbl (φ y))
      · have := Finset.card_erase_of_mem hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨z, hz⟩ := hne_sub
    have hzu : z ≠ lbl y := (Finset.mem_erase.mp hz).1
    have hwz : G.Adj (lbl (φ y)) z :=
      (G.mem_neighborFinset (lbl (φ y)) z).mp (Finset.mem_erase.mp hz).2
    obtain ⟨d, hdact, hdw, hdz⟩ := hact_exists (lbl (φ y)) z hwz
    obtain ⟨m, hm⟩ := Perm.SameCycle.exists_nat_pow_eq (hinj (φ y) d hdw.symm)
    have hper_mul : ∀ q : ℕ, (ρ ^ ((k + 1) * q)) (φ y) = φ y := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hper_k, ih]
    have hmod_eq : (ρ ^ (m % (k + 1))) (φ y) = d := by
      have hdiv : m = m % (k + 1) + (k + 1) * (m / (k + 1)) := by
        rw [Nat.add_comm, Nat.div_add_mod]
      have hm' := hm
      rw [hdiv, pow_add, Perm.mul_apply, hper_mul] at hm'
      exact hm'
    set r := m % (k + 1)
    have hr : r < k + 1 := Nat.mod_lt m (Nat.succ_pos k)
    cases hr_eq : r with
    | zero =>
      rw [hr_eq, pow_zero, Perm.coe_one, id_eq] at hmod_eq
      have h4 : lbl (α (φ y)) = lbl y := by
        change lbl (α (α (ρ y))) = lbl y; rw [hα_inv, hconst]
      rw [hmod_eq, hdz] at h4
      exact hzu h4
    | succ j =>
      rw [hr_eq] at hr hmod_eq
      exact hdact (by rw [← hmod_eq]; exact hinact j (Nat.lt_of_succ_lt_succ hr))
  have hfiber_ge : ∀ (t : ℕ),
      (∀ y (hy : y ∈ A), t ≤ (A.filter fun z ↦ φ.SameCycle y z).card) →
      t * orbitCount φ ≤ 2 * G.edgeFinset.card := by
    intro t ht
    let _ : Fintype (Quotient (SameCycle.setoid φ)) := Fintype.ofFinite _
    have hsum_card := Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (SameCycle.setoid φ)) (s := A) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _
    have hle : ∑ q : Quotient (SameCycle.setoid φ), t ≤
        ∑ q : Quotient (SameCycle.setoid φ),
          (A.filter fun z ↦ Quotient.mk (SameCycle.setoid φ) z = q).card := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      obtain ⟨y₀, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, hyA, hycyc⟩ := hA_nonempty_of_face y₀
      have heq_f : A.filter (fun z ↦ φ.SameCycle y z) =
          A.filter (fun z ↦ Quotient.mk (SameCycle.setoid φ) z = ⟦y₀⟧) := by
        ext z
        simp only [Finset.mem_filter, Quotient.eq]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ (hycyc.trans h).symm, fun h ↦ hycyc.symm.trans h.symm⟩
      rw [← heq_f]
      exact ht y hyA
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← hsum_card, hA_card] at hle
    rwa [orbitCount_def, Nat.card_eq_fintype_card]
  constructor
  · have h3 : 3 * orbitCount φ ≤ 2 * G.edgeFinset.card := hfiber_ge 3 fun y hy ↦ by
      set y₁ := (φ ^ (Nat.find (hnext_ex y hy) + 1)) y
      have hy₁ : y₁ ∈ A := (hnext_step y hy).1
      set y₂ := (φ ^ (Nat.find (hnext_ex y₁ hy₁) + 1)) y₁
      have hy₂ : y₂ ∈ A := (hnext_step y₁ hy₁).1
      have h01 : y ≠ y₁ := (hnext_ne y hy).symm
      have h12 : y₁ ≠ y₂ := (hnext_ne y₁ hy₁).symm
      have h02 : y ≠ y₂ := (hnext2_ne y hy).symm
      have hsub : ({y, y₁, y₂} : Finset X) ⊆ A.filter (fun z ↦ φ.SameCycle y z) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hy, Perm.SameCycle.refl φ z⟩
        · exact Finset.mem_filter.mpr ⟨hy₁, (hnext_step y hy).2.1⟩
        · exact Finset.mem_filter.mpr ⟨hy₂, (hnext_step y hy).2.1.trans (hnext_step y₁ hy₁).2.1⟩
      have hcard3 : ({y, y₁, y₂} : Finset X).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h12
        · simp [h01, h02]
      exact hcard3 ▸ Finset.card_le_card hsub
    omega
  · intro hcf
    have h4 : 4 * orbitCount φ ≤ 2 * G.edgeFinset.card := hfiber_ge 4 fun y hy ↦ by
      set y₁ := (φ ^ (Nat.find (hnext_ex y hy) + 1)) y
      have hy₁ : y₁ ∈ A := (hnext_step y hy).1
      set y₂ := (φ ^ (Nat.find (hnext_ex y₁ hy₁) + 1)) y₁
      have hy₂ : y₂ ∈ A := (hnext_step y₁ hy₁).1
      set y₃ := (φ ^ (Nat.find (hnext_ex y₂ hy₂) + 1)) y₂
      have hy₃ : y₃ ∈ A := (hnext_step y₂ hy₂).1
      have h01 : y ≠ y₁ := (hnext_ne y hy).symm
      have h12 : y₁ ≠ y₂ := (hnext_ne y₁ hy₁).symm
      have h23 : y₂ ≠ y₃ := (hnext_ne y₂ hy₂).symm
      have h02 : y ≠ y₂ := (hnext2_ne y hy).symm
      have h13 : y₁ ≠ y₃ := (hnext2_ne y₁ hy₁).symm
      have h03 : y ≠ y₃ := fun heq ↦ by
        have h01a : G.Adj (lbl y) (lbl y₁) := (hnext_adj y hy).1
        have h12a : G.Adj (lbl y₁) (lbl y₂) := (hnext_adj y₁ hy₁).1
        have h20a : G.Adj (lbl y₂) (lbl y) := by rw [heq]; exact (hnext_adj y₂ hy₂).1
        have hcl : G.IsNClique 3 {lbl y, lbl y₁, lbl y₂} := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact (hab rfl).elim
            · exact h01a
            · exact h20a.symm
            · exact h01a.symm
            · exact (hab rfl).elim
            · exact h12a
            · exact h20a
            · exact h12a.symm
            · exact (hab rfl).elim
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simpa using h12a.ne
            · simp [h01a.ne, h20a.ne.symm]
        exact hcf {lbl y, lbl y₁, lbl y₂} hcl
      have hsub : ({y, y₁, y₂, y₃} : Finset X) ⊆ A.filter (fun z ↦ φ.SameCycle y z) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hy, Perm.SameCycle.refl φ z⟩
        · exact Finset.mem_filter.mpr ⟨hy₁, (hnext_step y hy).2.1⟩
        · exact Finset.mem_filter.mpr ⟨hy₂, (hnext_step y hy).2.1.trans (hnext_step y₁ hy₁).2.1⟩
        · exact Finset.mem_filter.mpr ⟨hy₃,
            ((hnext_step y hy).2.1.trans (hnext_step y₁ hy₁).2.1).trans (hnext_step y₂ hy₂).2.1⟩
      have hcard4 : ({y, y₁, y₂, y₃} : Finset X).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h23
        · simp [h12, h13]
        · simp [h01, h02, h03]
      exact hcard4 ▸ Finset.card_le_card hsub
    omega

/-- The complete graph $K_5$ is not map-planar. -/
theorem not_isMapPlanar_completeGraph_fin5 : ¬ (completeGraph (Fin 5)).IsMapPlanar := by
  intro hmp
  have hconn : (completeGraph (Fin 5)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases h : u = v
    · subst h; exact .refl _
    · exact Adj.reachable h
  have hdeg : ∀ v : Fin 5, 2 ≤ (completeGraph (Fin 5)).degree v := fun v ↦ by
    have : (completeGraph (Fin 5)).degree v = 4 := by decide +revert
    omega
  have hb := (euler_edge_bound_of_isMapPlanar hconn hdeg hmp).1
  have hE : (completeGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hV : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  omega

/-- The complete bipartite graph $K_{3,3}$ is not map-planar. -/
theorem not_isMapPlanar_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsMapPlanar := by
  classical
  intro hmp
  let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
  have hconn : K33.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    rcases u with u | u <;> rcases v with v | v
    · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : K33.Adj (Sum.inl u) (Sum.inr 0))).trans
        (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : K33.Adj (Sum.inr 0) (Sum.inl v)))
    · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    · exact Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    · exact (Adj.reachable (Or.inr ⟨rfl, rfl⟩ : K33.Adj (Sum.inr u) (Sum.inl 0))).trans
        (Adj.reachable (Or.inl ⟨rfl, rfl⟩ : K33.Adj (Sum.inl 0) (Sum.inr v)))
  have hdeg_eq : ∀ v : Fin 3 ⊕ Fin 3, K33.degree v = 3 := by
    intro v
    rw [← K33.card_neighborFinset_eq_degree v]
    cases v with
    | inl i =>
      have hset : K33.neighborFinset (Sum.inl i) = Finset.univ.image Sum.inr := by
        ext x; cases x <;> simp [K33]
      rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
    | inr j =>
      have hset : K33.neighborFinset (Sum.inr j) = Finset.univ.image Sum.inl := by
        ext x; cases x <;> simp [K33]
      rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  have hdeg : ∀ v : Fin 3 ⊕ Fin 3, 2 ≤ K33.degree v := fun v ↦ by rw [hdeg_eq v]; decide
  have hcf : K33.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by rw [hs.card_eq]; decide : 1 < s.card)
    have hne : (s \ {a, b}).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_ab : ({a, b} : Finset (Fin 3 ⊕ Fin 3)).card = 2 := Finset.card_pair hab
      have hsub : {a, b} ⊆ s := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
      rw [Finset.card_sdiff_of_subset hsub, hcard_ab, hs.card_eq]
      decide
    obtain ⟨c, hc⟩ := hne
    have hcs : c ∈ s := (Finset.mem_sdiff.mp hc).1
    have hca : c ≠ a := fun h ↦ (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have hcb : c ≠ b := fun h ↦ (Finset.mem_sdiff.mp hc).2 (by simp [h])
    have h1 := hs.isClique ha hb hab
    have h2 := hs.isClique ha hcs hca.symm
    have h3 := hs.isClique hb hcs hcb.symm
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp [K33, completeBipartiteGraph] at h1 h2 h3
  have hb := (euler_edge_bound_of_isMapPlanar hconn hdeg hmp).2 hcf
  have hsum := K33.sum_degrees_eq_twice_card_edges
  have hsum_val : ∑ v : Fin 3 ⊕ Fin 3, K33.degree v = 18 := by
    simp [hdeg_eq]
  have hV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  omega

/-- Every finite map-planar simple graph is Wagner-planar (has neither $K_5$ nor $K_{3,3}$ as a
minor). -/
theorem IsMapPlanar.isWagnerPlanar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsMapPlanar) : G.IsWagnerPlanar :=
  ⟨fun h5 ↦ not_isMapPlanar_completeGraph_fin5 (hG.of_isMinor h5),
   fun h33 ↦ not_isMapPlanar_completeBipartiteGraph_fin3 (hG.of_isMinor h33)⟩

end MapPlanar

end SimpleGraph
