/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronCauchy
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronReduction
public import Mathlib.Algebra.Colimit.Ring

import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Characteristic `p` Cauchy Tower Colimit (Case II, `r = d + 1`)

This module assembles the stages constructed in `NeronCauchy` into the directed system
`A₀ → A₁ → A₂ → ⋯` of regular local `k`-algebras of dimension `D`, proves the higher-order Cauchy
estimate `φ_{e+n+1}(ψ_{e,e+n+1}(a)) - φ_{e+n}(ψ_{e,e+n}(a)) ∈ 𝔪_R^{p^{n+1}}`, constructs the
filtered colimit `A_∞ = colim A_e` together with the limit homomorphism `φ_∞ : A_∞ →ₐ[k] R`, and
verifies all algebraic properties needed for Popescu's Case II induction step:

* `A_∞` is a Noetherian local `k`-algebra (`IsNoetherianRing` via miracle flatness at every stage,
  equational flatness of the colimit, faithful flatness, and descent of Noetherianity).
* `HasSmoothFactorization k A_∞` (every finitely presented `k`-algebra map into `A_∞` factors
  through some finite stage `A_e`).
* `FiberDimLE A_∞ R (some d)` when `D = d + 1`.
* `A_∞` is generated as a subring by `k`, `A_∞^p`, and distinguished lifts `x_w` of `W_∞ = ⋃ W_e`,
  where `Λ̄₀ ∪ W_∞` is `p`-independent in `ResidueField R` and `φ_∞ (x_w) = s w`.

## Main definitions and theorems

* `Algebra.cauchyTowerStage`, `Algebra.cauchyTowerTrans`, `Algebra.cauchyTower_cauchy`: directed
  system on `ℕ` and its higher-order Cauchy convergence estimate.
* `Algebra.cauchyColimit`, `Algebra.cauchyPhiInf`, `Algebra.cauchyRhoInf`: the filtered colimit
  `A_∞`, limit homomorphism `φ_∞ : A_∞ →ₐ[k] R`, and residue homomorphism `ρ_∞ : A_∞ →ₐ[k] κ`.
* `Algebra.exists_cauchy_colimit_charP_caseII`: bundled Case II intermediate ring `A_∞` for the
  characteristic-`p` induction step.
-/

@[expose] public section

universe u

open IsLocalRing
open PaperLib.AlgebraicGeometry.ResolutionOfSingularities

namespace Algebra

section CauchyTower

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {p D : ℕ} [Fact p.Prime] [CharP k p] [CharP (ResidueField R) p]

/-- Stage `e : ℕ` of the characteristic-`p` Cauchy tower. -/
noncomputable def cauchyTowerStage (ctx : RegularLocalPBasisDecomp k R p D) :
    ℕ → EtaleApproxStage ctx
  | 0 => (exists_etaleApproxStage_zero ctx).choose
  | e + 1 => (Classical.choice (exists_etaleApproxStage_step (cauchyTowerStage ctx e))).st'

/-- Inductive step data connecting stage `e` to stage `e + 1`. -/
noncomputable abbrev cauchyTowerStep (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ) :
    EtaleApproxStep (cauchyTowerStage ctx e) :=
  Classical.choice (exists_etaleApproxStage_step (cauchyTowerStage ctx e))

/-- Base-stage parameters `g : Fin D → stageA (cauchyTowerStage ctx 0)` approximating `ctx.u`. -/
noncomputable def cauchyTowerZeroG (ctx : RegularLocalPBasisDecomp k R p D) :
    Fin D → stageA (cauchyTowerStage ctx 0) :=
  (exists_etaleApproxStage_zero ctx).choose_spec.choose

/-- Each base-stage approximating parameter `g_j` lies in the maximal ideal of `A₀`. -/
lemma cauchyTowerZeroG_mem (ctx : RegularLocalPBasisDecomp k R p D) (j : Fin D) :
    cauchyTowerZeroG ctx j ∈ maximalIdeal (stageA (cauchyTowerStage ctx 0)) :=
  (exists_etaleApproxStage_zero ctx).choose_spec.choose_spec.1 j

/-- The image of `g_j` under `φ₀ : A₀ →ₐ[k] R` agrees with `ctx.u j` modulo `𝔪_R^p`. -/
lemma cauchyTowerZeroG_diff (ctx : RegularLocalPBasisDecomp k R p D) (j : Fin D) :
    stagePhiA (cauchyTowerStage ctx 0) (cauchyTowerZeroG ctx j) - ctx.u j ∈
      maximalIdeal R ^ p :=
  (exists_etaleApproxStage_zero ctx).choose_spec.choose_spec.2 j

/-- The finite residue sets `W_e ⊆ ResidueField R` grow monotonically with the tower index `e`. -/
lemma cauchyTowerW_mono (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    (cauchyTowerStage ctx e₁).W ⊆ (cauchyTowerStage ctx e₂).W := by
  induction e₂ with
  | zero =>
    have h0 : e₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h0
    exact Finset.Subset.rfl
  | succ e₂ ih =>
    by_cases heq : e₁ = e₂ + 1
    · subst heq; exact Finset.Subset.rfl
    · exact (ih (by omega)).trans (cauchyTowerStep ctx e₂).hW_le

/-- Transition `k`-algebra homomorphism `stageA (e₁) →ₐ[k] stageA (e₂)` for `e₁ ≤ e₂`. -/
noncomputable def cauchyTowerTrans (ctx : RegularLocalPBasisDecomp k R p D) (e₁ : ℕ) :
    ∀ (e₂ : ℕ), e₁ ≤ e₂ →
      (stageA (cauchyTowerStage ctx e₁) →ₐ[k] stageA (cauchyTowerStage ctx e₂))
  | 0, h => by
    have h0 : e₁ = 0 := Nat.eq_zero_of_le_zero h
    exact h0 ▸ AlgHom.id k _
  | e₂ + 1, h =>
    if heq : e₁ = e₂ + 1 then heq ▸ AlgHom.id k _
    else (cauchyTowerStep ctx e₂).ψ.comp
      (cauchyTowerTrans ctx e₁ e₂ (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

/-- The self-transition map on stage `e` is the identity. -/
@[simp]
lemma cauchyTowerTrans_refl (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    cauchyTowerTrans ctx e e le_rfl a = a := by
  cases e with
  | zero => rfl
  | succ e => simp [cauchyTowerTrans]

/-- Transitioning from `e₁` to `e₂ + 1` factors through the step map `ψ_{e₂}` after stage `e₂`. -/
lemma cauchyTowerTrans_succ (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (a : stageA (cauchyTowerStage ctx e₁)) :
    cauchyTowerTrans ctx e₁ (e₂ + 1) (Nat.le_succ_of_le h) a =
      (cauchyTowerStep ctx e₂).ψ (cauchyTowerTrans ctx e₁ e₂ h a) := by
  have hne : e₁ ≠ e₂ + 1 := by omega
  simp only [cauchyTowerTrans, hne, ↓reduceDIte]
  rfl

/-- Tower transition homomorphisms compose transitively across indices `e₁ ≤ e₂ ≤ e₃`. -/
lemma cauchyTowerTrans_comp (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ e₃ : ℕ}
    (h₁₂ : e₁ ≤ e₂) (h₂₃ : e₂ ≤ e₃) (a : stageA (cauchyTowerStage ctx e₁)) :
    cauchyTowerTrans ctx e₂ e₃ h₂₃ (cauchyTowerTrans ctx e₁ e₂ h₁₂ a) =
      cauchyTowerTrans ctx e₁ e₃ (h₁₂.trans h₂₃) a := by
  induction e₃ with
  | zero =>
    have h1 : e₁ = 0 := by omega
    have h2 : e₂ = 0 := by omega
    subst h1; subst h2
    simp [cauchyTowerTrans_refl]
  | succ e₃ ih =>
    by_cases h23' : e₂ = e₃ + 1
    · subst h23'
      exact cauchyTowerTrans_refl ctx (e₃ + 1) _
    · have h23'' : e₂ ≤ e₃ := by omega
      have h13'' : e₁ ≤ e₃ := h₁₂.trans h23''
      rw [cauchyTowerTrans_succ ctx h23'', cauchyTowerTrans_succ ctx h13'', ih h23'']

/-- Transition ring homomorphism `stageA (e₁) →+* stageA (e₂)` for the direct limit. -/
noncomputable abbrev cauchyTowerRingHom (ctx : RegularLocalPBasisDecomp k R p D)
    (e₁ e₂ : ℕ) (h : e₁ ≤ e₂) :
    stageA (cauchyTowerStage ctx e₁) →+* stageA (cauchyTowerStage ctx e₂) :=
  (cauchyTowerTrans ctx e₁ e₂ h).toRingHom

/-- `DirectedSystem` instance for the stage rings `A_e` and tower transition ring homomorphisms. -/
instance cauchyTowerDirectedSystem (ctx : RegularLocalPBasisDecomp k R p D) :
    DirectedSystem (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (fun e₁ e₂ h ↦ (cauchyTowerRingHom ctx e₁ e₂ h :
        stageA (cauchyTowerStage ctx e₁) → stageA (cauchyTowerStage ctx e₂))) where
  map_self e a := cauchyTowerTrans_refl ctx e a
  map_map _ _ _ h₁₂ h₂₃ a := cauchyTowerTrans_comp ctx h₁₂ h₂₃ a

/-- Tower transition homomorphisms commute with the stage residue maps `ρ_e : A_e →ₐ[k] κ`. -/
lemma cauchyTowerTrans_rho (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (a : stageA (cauchyTowerStage ctx e₁)) :
    stageRhoA (cauchyTowerStage ctx e₂) (cauchyTowerTrans ctx e₁ e₂ h a) =
      stageRhoA (cauchyTowerStage ctx e₁) a := by
  induction e₂ with
  | zero =>
    have h0 : e₁ = 0 := by omega
    subst h0
    rw [cauchyTowerTrans_refl]
  | succ e₂ ih =>
    by_cases heq : e₁ = e₂ + 1
    · subst heq; rw [cauchyTowerTrans_refl]
    · have h' : e₁ ≤ e₂ := by omega
      rw [cauchyTowerTrans_succ ctx h']
      change stageRhoA (cauchyTowerStep ctx e₂).st'
        ((cauchyTowerStep ctx e₂).ψ (cauchyTowerTrans ctx e₁ e₂ h' a)) = _
      rw [(cauchyTowerStep ctx e₂).hψ_rho, ih h']

/-- Tower transition homomorphisms preserve the distinguished lifts `stageXW` of elements of `W`. -/
lemma cauchyTowerTrans_XW (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (w : (cauchyTowerStage ctx e₁).W) :
    cauchyTowerTrans ctx e₁ e₂ h (stageXW (cauchyTowerStage ctx e₁) w) =
      stageXW (cauchyTowerStage ctx e₂) ⟨w.val, cauchyTowerW_mono ctx h w.property⟩ := by
  induction e₂ with
  | zero =>
    have h0 : e₁ = 0 := by omega
    subst h0
    rw [cauchyTowerTrans_refl]
  | succ e₂ ih =>
    by_cases heq : e₁ = e₂ + 1
    · subst heq; rw [cauchyTowerTrans_refl]
    · have h' : e₁ ≤ e₂ := by omega
      rw [cauchyTowerTrans_succ ctx h', ih h', (cauchyTowerStep ctx e₂).hψ_XW]
      rfl

/-- Higher-order Cauchy estimate along the tower:
`φ_{e+n+1}(ψ_{e,e+n+1}(a)) - φ_{e+n}(ψ_{e,e+n}(a)) ∈ 𝔪_R^{p^{n+1}}`. -/
theorem cauchyTower_cauchy (ctx : RegularLocalPBasisDecomp k R p D) :
    ∀ (n e : ℕ) (a : stageA (cauchyTowerStage ctx e)),
      stagePhiA (cauchyTowerStage ctx (e + n + 1))
        (cauchyTowerTrans ctx e (e + n + 1) (by omega) a) -
      stagePhiA (cauchyTowerStage ctx (e + n))
        (cauchyTowerTrans ctx e (e + n) (by omega) a) ∈
        maximalIdeal R ^ (p ^ (n + 1)) := by
  have hp : p.Prime := Fact.out
  have hCharR : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  intro n
  induction n with
  | zero =>
    intro e a
    rw [pow_one]
    change stagePhiA (cauchyTowerStage ctx (e + 1))
        (cauchyTowerTrans ctx e (e + 1) (Nat.le_succ e) a) -
      stagePhiA (cauchyTowerStage ctx e)
        (cauchyTowerTrans ctx e e le_rfl a) ∈ maximalIdeal R ^ p
    rw [cauchyTowerTrans_succ ctx le_rfl, cauchyTowerTrans_refl]
    exact (cauchyTowerStep ctx e).hψ_diff a
  | succ n ih =>
    intro e a
    let e' := e + 1
    let a₁ : stageA (cauchyTowerStage ctx e') := (cauchyTowerStep ctx e).ψ a
    have hphi_eq : ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (h1 : e ≤ m₁) (h2 : e' ≤ m₂),
        stagePhiA (cauchyTowerStage ctx m₁) (cauchyTowerTrans ctx e m₁ h1 a) =
        stagePhiA (cauchyTowerStage ctx m₂) (cauchyTowerTrans ctx e' m₂ h2 a₁) := by
      rintro m _ rfl h1 h2
      have hcomp := cauchyTowerTrans_comp ctx (e₁ := e) (e₂ := e') (e₃ := m)
        (Nat.le_succ e) h2 a
      have ha₁ : cauchyTowerTrans ctx e e' (Nat.le_succ e) a = a₁ := by
        rw [cauchyTowerTrans_succ ctx le_rfl, cauchyTowerTrans_refl]
      rw [← hcomp, ha₁]
    rw [hphi_eq (m₂ := e' + n + 1) (by omega) (by omega) (by omega),
      hphi_eq (m₂ := e' + n) (by omega) (by omega) (by omega)]
    let f₁ : stageA (cauchyTowerStage ctx e') →ₐ[k] R :=
      (stagePhiA (cauchyTowerStage ctx (e' + n + 1))).comp
        (cauchyTowerTrans ctx e' (e' + n + 1) (by omega))
    let f₀ : stageA (cauchyTowerStage ctx e') →ₐ[k] R :=
      (stagePhiA (cauchyTowerStage ctx (e' + n))).comp
        (cauchyTowerTrans ctx e' (e' + n) (by omega))
    let I : Ideal R := maximalIdeal R ^ (p ^ (n + 2))
    change f₁ a₁ - f₀ a₁ ∈ I
    let S : Subring (stageA (cauchyTowerStage ctx e')) :=
      { carrier := {b | f₁ b - f₀ b ∈ I}
        zero_mem' := by simp [I]
        one_mem' := by simp [I]
        add_mem' := fun {x y} hx hy ↦ by
          change f₁ (x + y) - f₀ (x + y) ∈ I
          rw [map_add, map_add,
            show f₁ x + f₁ y - (f₀ x + f₀ y) = (f₁ x - f₀ x) + (f₁ y - f₀ y) by ring]
          exact Ideal.add_mem _ hx hy
        neg_mem' := fun {x} hx ↦ by
          change f₁ (-x) - f₀ (-x) ∈ I
          rw [map_neg, map_neg, show -f₁ x - -f₀ x = -(f₁ x - f₀ x) by ring]
          exact neg_mem hx
        mul_mem' := fun {x y} hx hy ↦ by
          change f₁ (x * y) - f₀ (x * y) ∈ I
          rw [map_mul, map_mul,
            show f₁ x * f₁ y - f₀ x * f₀ y = (f₁ x - f₀ x) * f₁ y + f₀ x * (f₁ y - f₀ y) by ring]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (Ideal.mul_mem_left _ _ hy) }
    have hle : Subring.closure
        (Set.range (algebraMap k (stageA (cauchyTowerStage ctx e'))) ∪
          Set.range (fun x : stageA (cauchyTowerStage ctx e') ↦ x ^ p) ∪
          Set.range (fun w : (cauchyTowerStage ctx e).W ↦
            stageXW (cauchyTowerStage ctx e') ⟨w.val,
                (cauchyTowerStep ctx e).hW_le w.property⟩)) ≤ S := by
      refine Subring.closure_le.mpr (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · rintro _ ⟨c, rfl⟩
        change f₁ (algebraMap k _ c) - f₀ (algebraMap k _ c) ∈ I
        rw [f₁.commutes, f₀.commutes, sub_self]
        exact Ideal.zero_mem _
      · rintro _ ⟨x, rfl⟩
        change f₁ (x ^ p) - f₀ (x ^ p) ∈ I
        rw [map_pow, map_pow, ← sub_pow_char]
        have hpow : (maximalIdeal R ^ (p ^ (n + 1))) ^ p = I := by
          dsimp only [I]
          rw [← pow_mul, ← pow_succ]
        rw [← hpow]
        exact Ideal.pow_mem_pow (ih e' x) p
      · rintro _ ⟨w, rfl⟩
        change f₁ (stageXW (cauchyTowerStage ctx e') ⟨w.val,
            (cauchyTowerStep ctx e).hW_le w.property⟩) -
          f₀ (stageXW (cauchyTowerStage ctx e') ⟨w.val,
              (cauchyTowerStep ctx e).hW_le w.property⟩) ∈ I
        dsimp only [f₁, f₀, AlgHom.comp_apply]
        rw [cauchyTowerTrans_XW, cauchyTowerTrans_XW, stagePhiA_XW, stagePhiA_XW, sub_self]
        exact Ideal.zero_mem _
    exact hle ((cauchyTowerStep ctx e).hψ_mem a)

end CauchyTower

section CauchyLimit

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  {p D : ℕ} [Fact p.Prime] [CharP k p] [CharP (ResidueField R) p]

/-- The sequence `n ↦ φ_{e+n}(ψ_{e,e+n}(a))` in `R` attached to `a ∈ A_e`. -/
noncomputable def cauchySeq (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) (n : ℕ) : R :=
  stagePhiA (cauchyTowerStage ctx (e + n))
    (cauchyTowerTrans ctx e (e + n) (by omega) a)

/-- For `m ≤ n`, the terms of `cauchySeq ctx e a` agree modulo `𝔪_R^{p^{m + 1}}`. -/
lemma cauchySeq_diff (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) {m n : ℕ} (hmn : m ≤ n) :
    cauchySeq ctx e a n - cauchySeq ctx e a m ∈ maximalIdeal R ^ (p ^ (m + 1)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ih =>
    have hadd : m + (d + 1) = m + d + 1 := Nat.add_assoc m d 1
    rw [hadd, show cauchySeq ctx e a (m + d + 1) - cauchySeq ctx e a m =
      (cauchySeq ctx e a (m + d + 1) - cauchySeq ctx e a (m + d)) +
      (cauchySeq ctx e a (m + d) - cauchySeq ctx e a m) by ring]
    refine Ideal.add_mem _ ?_ ih
    have hstep := cauchyTower_cauchy ctx (m + d) e a
    have hle : maximalIdeal R ^ (p ^ (m + d + 1)) ≤ maximalIdeal R ^ (p ^ (m + 1)) :=
      Ideal.pow_le_pow_right (Nat.pow_le_pow_right hp.pos (by omega))
    exact hle hstep

/-- By `𝔪_R`-adic completeness of `R`, the sequence `cauchySeq ctx e a` has an `𝔪_R`-adic limit
in `R`. -/
lemma exists_cauchySeq_limit (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    ∃ L : R, ∀ n : ℕ, cauchySeq ctx e a n - L ∈ maximalIdeal R ^ n := by
  have hp : p.Prime := Fact.out
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      cauchySeq ctx e a m ≡ cauchySeq ctx e a n
        [SMOD (maximalIdeal R ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hdiff := cauchySeq_diff ctx e a hmn
    have hneg : cauchySeq ctx e a m - cauchySeq ctx e a n ∈ maximalIdeal R ^ (p ^ (m + 1)) := by
      rw [show cauchySeq ctx e a m - cauchySeq ctx e a n =
        -(cauchySeq ctx e a n - cauchySeq ctx e a m) by ring]
      exact neg_mem hdiff
    have hpow_le : m ≤ p ^ (m + 1) :=
      le_trans (le_of_lt (Nat.lt_pow_self hp.one_lt)) (Nat.pow_le_pow_right hp.pos (by omega))
    exact Ideal.pow_le_pow_right hpow_le hneg
  obtain ⟨L, hL⟩ := (isPrecomplete_iff.mp (inferInstance : IsPrecomplete (maximalIdeal R) R))
    (cauchySeq ctx e a) hcauchy
  refine ⟨L, fun n ↦ ?_⟩
  have hn := hL n
  rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn

/-- The `𝔪_R`-adic limit of `cauchySeq ctx e a` is unique by separatedness of `R`. -/
lemma cauchySeq_limit_unique (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) {L₁ L₂ : R}
    (h₁ : ∀ n : ℕ, cauchySeq ctx e a n - L₁ ∈ maximalIdeal R ^ n)
    (h₂ : ∀ n : ℕ, cauchySeq ctx e a n - L₂ ∈ maximalIdeal R ^ n) :
    L₁ = L₂ := by
  rw [IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  rw [show L₁ - L₂ = (cauchySeq ctx e a n - L₂) - (cauchySeq ctx e a n - L₁) by ring]
  exact Ideal.sub_mem _ (h₂ n) (h₁ n)

/-- Stage Cauchy limit homomorphism `φ_{e,∞} : stageA (e) →ₐ[k] R`. -/
noncomputable def cauchyLimStage (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ) :
    stageA (cauchyTowerStage ctx e) →ₐ[k] R :=
  let L : stageA (cauchyTowerStage ctx e) → R := fun a ↦ (exists_cauchySeq_limit ctx e a).choose
  let hL : ∀ a n, cauchySeq ctx e a n - L a ∈ maximalIdeal R ^ n :=
    fun a n ↦ (exists_cauchySeq_limit ctx e a).choose_spec n
  { toFun := L
    map_one' := by
      refine cauchySeq_limit_unique ctx e 1 (hL 1) fun n ↦ ?_
      simp [cauchySeq]
    map_zero' := by
      refine cauchySeq_limit_unique ctx e 0 (hL 0) fun n ↦ ?_
      simp [cauchySeq]
    map_add' := fun a b ↦ by
      refine cauchySeq_limit_unique ctx e (a + b) (hL (a + b)) fun n ↦ ?_
      have hseq : cauchySeq ctx e (a + b) n = cauchySeq ctx e a n + cauchySeq ctx e b n := by
        simp [cauchySeq]
      rw [hseq, show cauchySeq ctx e a n + cauchySeq ctx e b n - (L a + L b) =
        (cauchySeq ctx e a n - L a) + (cauchySeq ctx e b n - L b) by ring]
      exact Ideal.add_mem _ (hL a n) (hL b n)
    map_mul' := fun a b ↦ by
      refine cauchySeq_limit_unique ctx e (a * b) (hL (a * b)) fun n ↦ ?_
      have hseq : cauchySeq ctx e (a * b) n = cauchySeq ctx e a n * cauchySeq ctx e b n := by
        simp [cauchySeq]
      rw [hseq, show cauchySeq ctx e a n * cauchySeq ctx e b n - L a * L b =
        (cauchySeq ctx e a n - L a) * cauchySeq ctx e b n +
          L a * (cauchySeq ctx e b n - L b) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hL a n)) (Ideal.mul_mem_left _ _ (hL b n))
    commutes' := fun c ↦ by
      refine cauchySeq_limit_unique ctx e (algebraMap k _ c) (hL _) fun n ↦ ?_
      have hseq : cauchySeq ctx e (algebraMap k _ c) n = algebraMap k R c := by
        simp [cauchySeq]
      rw [hseq, sub_self]
      exact Ideal.zero_mem _ }

/-- The `n`-th term `cauchySeq ctx e a n` approximates `cauchyLimStage ctx e a` modulo `𝔪_R^n`. -/
lemma cauchyLimStage_approx (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) (n : ℕ) :
    cauchySeq ctx e a n - cauchyLimStage ctx e a ∈ maximalIdeal R ^ n :=
  (exists_cauchySeq_limit ctx e a).choose_spec n

/-- The stage limit map `φ_{e,∞}` agrees with the stage map `φ_e` modulo `𝔪_R^p`. -/
lemma cauchyLimStage_diff_pow (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    cauchyLimStage ctx e a - stagePhiA (cauchyTowerStage ctx e) a ∈ maximalIdeal R ^ p := by
  have h0 : cauchySeq ctx e a 0 = stagePhiA (cauchyTowerStage ctx e) a := by
    simp [cauchySeq, cauchyTowerTrans_refl]
  rw [← h0, show cauchyLimStage ctx e a - cauchySeq ctx e a 0 =
    (cauchySeq ctx e a p - cauchySeq ctx e a 0) -
      (cauchySeq ctx e a p - cauchyLimStage ctx e a) by ring]
  refine Ideal.sub_mem _ ?_ (cauchyLimStage_approx ctx e a p)
  have h1 := cauchySeq_diff ctx e a (Nat.zero_le p)
  simpa only [Nat.zero_add, pow_one] using h1

/-- Composing `φ_{e,∞} : A_e →ₐ[k] R` with `residue R` recovers the stage residue map `ρ_e`. -/
lemma cauchyLimStage_residue (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    residue R (cauchyLimStage ctx e a) = stageRhoA (cauchyTowerStage ctx e) a := by
  have hp : p.Prime := Fact.out
  rw [← stagePhiA_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact Ideal.pow_le_self hp.ne_zero (cauchyLimStage_diff_pow ctx e a)

/-- The stage limit map `φ_{e,∞}` sends each distinguished lift `stageXW` of `w ∈ W_e` to
`ctx.s w`. -/
lemma cauchyLimStage_XW (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (w : (cauchyTowerStage ctx e).W) :
    cauchyLimStage ctx e (stageXW (cauchyTowerStage ctx e) w) = ctx.s w.val := by
  refine cauchySeq_limit_unique ctx e (stageXW (cauchyTowerStage ctx e) w)
    (cauchyLimStage_approx ctx e _) fun n ↦ ?_
  have hseq : cauchySeq ctx e (stageXW (cauchyTowerStage ctx e) w) n = ctx.s w.val := by
    dsimp only [cauchySeq]
    rw [cauchyTowerTrans_XW, stagePhiA_XW]
  rw [hseq, sub_self]
  exact Ideal.zero_mem _

/-- The stage limit homomorphisms `φ_{e,∞} : A_e →ₐ[k] R` are compatible with the tower
transitions. -/
lemma cauchyLimStage_comp_trans (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (a : stageA (cauchyTowerStage ctx e₁)) :
    cauchyLimStage ctx e₂ (cauchyTowerTrans ctx e₁ e₂ h a) = cauchyLimStage ctx e₁ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine cauchySeq_limit_unique ctx e₁ a ?_ (cauchyLimStage_approx ctx e₁ a)
  intro n
  have h1 := cauchyLimStage_approx ctx (e₁ + d) (cauchyTowerTrans ctx e₁ (e₁ + d) h a) n
  have hseq : cauchySeq ctx (e₁ + d) (cauchyTowerTrans ctx e₁ (e₁ + d) h a) n =
      cauchySeq ctx e₁ a (d + n) := by
    have haux : ∀ {m₁ m₂ : ℕ} (_ : m₁ = m₂) (h1 : e₁ + d ≤ m₁) (h2 : e₁ ≤ m₂),
        stagePhiA (cauchyTowerStage ctx m₁)
          (cauchyTowerTrans ctx (e₁ + d) m₁ h1 (cauchyTowerTrans ctx e₁ (e₁ + d) h a)) =
        stagePhiA (cauchyTowerStage ctx m₂) (cauchyTowerTrans ctx e₁ m₂ h2 a) := by
      rintro m _ rfl h1 h2
      rw [cauchyTowerTrans_comp]
    exact haux (Nat.add_assoc e₁ d n) (by omega) (by omega)
  rw [hseq] at h1
  rw [show cauchySeq ctx e₁ a n -
      cauchyLimStage ctx (e₁ + d) (cauchyTowerTrans ctx e₁ (e₁ + d) h a) =
    (cauchySeq ctx e₁ a (d + n) -
      cauchyLimStage ctx (e₁ + d) (cauchyTowerTrans ctx e₁ (e₁ + d) h a)) -
    (cauchySeq ctx e₁ a (d + n) - cauchySeq ctx e₁ a n) by ring]
  refine Ideal.sub_mem _ h1 ?_
  have hp : p.Prime := Fact.out
  have hdiff := cauchySeq_diff ctx e₁ a (m := n) (n := d + n) (by omega)
  have hpow_le : n ≤ p ^ (n + 1) :=
    le_trans (le_of_lt (Nat.lt_pow_self hp.one_lt)) (Nat.pow_le_pow_right hp.pos (by omega))
  exact Ideal.pow_le_pow_right hpow_le hdiff

/-- The image of the maximal ideal of `A_e` under `φ_{e,∞}` generates `maximalIdeal R`. -/
lemma cauchyLimStage_map_maximalIdeal (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ) :
    (maximalIdeal (stageA (cauchyTowerStage ctx e))).map (cauchyLimStage ctx e).toRingHom =
      maximalIdeal R := by
  have hp : p.Prime := Fact.out
  -- First show the statement at stage `e = 0` via Nakayama's lemma.
  have h0 : (maximalIdeal (stageA (cauchyTowerStage ctx 0))).map
      (cauchyLimStage ctx 0).toRingHom = maximalIdeal R := by
    let M₀ : Ideal R := (maximalIdeal (stageA (cauchyTowerStage ctx 0))).map
      (cauchyLimStage ctx 0).toRingHom
    have hle : M₀ ≤ maximalIdeal R := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, ← residue_eq_zero_iff]
      change residue R (cauchyLimStage ctx 0 a) = 0
      rw [cauchyLimStage_residue]
      have hker := stageKer_rhoA (cauchyTowerStage ctx 0)
      exact (RingHom.mem_ker.mp (hker.symm ▸ ha))
    have hge : maximalIdeal R ≤ M₀ := by
      refine Submodule.le_of_le_smul_of_le_jacobson
        (IsNoetherian.noetherian (maximalIdeal R))
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
      have hspan : Ideal.span (Set.range ctx.u) ≤ M₀ ⊔ maximalIdeal R • maximalIdeal R := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        have hg_mem : cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) ∈ M₀ :=
          Ideal.mem_map_of_mem _ (cauchyTowerZeroG_mem ctx j)
        have hdiff_p : cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) - ctx.u j ∈
            maximalIdeal R ^ p := by
          rw [show cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) - ctx.u j =
            (cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) -
              stagePhiA (cauchyTowerStage ctx 0) (cauchyTowerZeroG ctx j)) +
            (stagePhiA (cauchyTowerStage ctx 0) (cauchyTowerZeroG ctx j) - ctx.u j) by ring]
          exact Ideal.add_mem _ (cauchyLimStage_diff_pow ctx 0 _) (cauchyTowerZeroG_diff ctx j)
        have hdiff_sq : ctx.u j - cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) ∈
            maximalIdeal R • maximalIdeal R := by
          rw [smul_eq_mul, ← sq, show ctx.u j - cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) =
            -(cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) - ctx.u j) by ring]
          exact neg_mem (Ideal.pow_le_pow_right hp.two_le hdiff_p)
        rw [show ctx.u j = cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j) +
          (ctx.u j - cauchyLimStage ctx 0 (cauchyTowerZeroG ctx j)) by ring]
        exact Submodule.add_mem_sup hg_mem hdiff_sq
      rwa [ctx.hu_span] at hspan
    exact le_antisymm hle hge
  -- Now deduce stage `e` from stage `0` via `cauchyLimStage_comp_trans`.
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, ← residue_eq_zero_iff]
    change residue R (cauchyLimStage ctx e a) = 0
    rw [cauchyLimStage_residue]
    exact RingHom.mem_ker.mp ((stageKer_rhoA (cauchyTowerStage ctx e)).symm ▸ ha)
  · rw [← h0]
    have hcomp : (cauchyLimStage ctx 0).toRingHom =
        (cauchyLimStage ctx e).toRingHom.comp
          (cauchyTowerTrans ctx 0 e (Nat.zero_le e)).toRingHom :=
      RingHom.ext fun a ↦ (cauchyLimStage_comp_trans ctx (Nat.zero_le e) a).symm
    rw [hcomp, ← Ideal.map_map]
    refine Ideal.map_mono ?_
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, ← stageKer_rhoA, RingHom.mem_ker]
    change stageRhoA (cauchyTowerStage ctx e) (cauchyTowerTrans ctx 0 e (Nat.zero_le e) a) = 0
    rw [cauchyTowerTrans_rho]
    exact RingHom.mem_ker.mp ((stageKer_rhoA (cauchyTowerStage ctx 0)).symm ▸ ha)

/-- Each stage limit homomorphism `φ_{e,∞} : A_e → R` is flat (by miracle flatness). -/
lemma cauchyLimStage_flat (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ) :
    let : Algebra (stageA (cauchyTowerStage ctx e)) R := (cauchyLimStage ctx e).toRingHom.toAlgebra
    Module.Flat (stageA (cauchyTowerStage ctx e)) R := by
  let : Algebra (stageA (cauchyTowerStage ctx e)) R := (cauchyLimStage ctx e).toRingHom.toAlgebra
  have hloc : IsLocalHom (algebraMap (stageA (cauchyTowerStage ctx e)) R) :=
    ⟨fun a ha ↦ by
      have hres : residue R (cauchyLimStage ctx e a) ≠ 0 := by
        intro h0
        exact ((mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp h0)) ha
      rw [cauchyLimStage_residue] at hres
      exact of_not_not fun hnu ↦
        hres (RingHom.mem_ker.mp
          ((stageKer_rhoA (cauchyTowerStage ctx e)).symm ▸ (mem_maximalIdeal _).mpr hnu))⟩
  have hCM : Module.IsCohenMacaulay R R := TauCeti.IsRegularLocalRing.isCohenMacaulay
  have hquot_dim : ringKrullDim
      (R ⧸ (maximalIdeal (stageA (cauchyTowerStage ctx e))).map
        (algebraMap (stageA (cauchyTowerStage ctx e)) R)) = 0 := by
    have hmap : (maximalIdeal (stageA (cauchyTowerStage ctx e))).map
        (algebraMap (stageA (cauchyTowerStage ctx e)) R) = maximalIdeal R :=
      cauchyLimStage_map_maximalIdeal ctx e
    rw [hmap]
    exact ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp (maximalIdeal.isMaximal R))
  have hdim_eq : ringKrullDim R = ringKrullDim (stageA (cauchyTowerStage ctx e)) +
      ringKrullDim (R ⧸ (maximalIdeal (stageA (cauchyTowerStage ctx e))).map
        (algebraMap (stageA (cauchyTowerStage ctx e)) R)) := by
    rw [ctx.hdim, stageRingKrullDim (cauchyTowerStage ctx e), hquot_dim, add_zero]
  exact TauCeti.Algebra.flat_of_isCohenMacaulay hCM hdim_eq

/-- Filtered colimit `A_∞ = colim_e A_e` of the characteristic-`p` Cauchy tower. -/
abbrev cauchyColimit (ctx : RegularLocalPBasisDecomp k R p D) : Type u :=
  Ring.DirectLimit (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ cauchyTowerRingHom ctx e₁ e₂ h)

/-- Canonical `k`-algebra structure on `A_∞`. -/
noncomputable instance cauchyColimitAlg (ctx : RegularLocalPBasisDecomp k R p D) :
    Algebra k (cauchyColimit ctx) :=
  ((Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ cauchyTowerRingHom ctx e₁ e₂ h) 0).comp
    (algebraMap k (stageA (cauchyTowerStage ctx 0)))).toAlgebra

/-- Canonical `k`-algebra map `A_e →ₐ[k] A_∞`. -/
noncomputable def cauchyOf (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ) :
    stageA (cauchyTowerStage ctx e) →ₐ[k] cauchyColimit ctx where
  toRingHom := Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ cauchyTowerRingHom ctx e₁ e₂ h) e
  commutes' c := by
    change Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) e (algebraMap k _ c) =
      Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) 0 (algebraMap k _ c)
    rw [← (cauchyTowerTrans ctx 0 e (Nat.zero_le e)).commutes c]
    exact Ring.DirectLimit.of_f (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) (Nat.zero_le e) _

/-- The canonical colimit maps `cauchyOf ctx e : A_e →ₐ[k] A_∞` commute with tower transitions. -/
lemma cauchyOf_comp_trans (ctx : RegularLocalPBasisDecomp k R p D) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (a : stageA (cauchyTowerStage ctx e₁)) :
    cauchyOf ctx e₂ (cauchyTowerTrans ctx e₁ e₂ h a) = cauchyOf ctx e₁ a := by
  change Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) e₂ (cauchyTowerRingHom ctx e₁ e₂ h a) =
    Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) e₁ a
  exact Ring.DirectLimit.of_f (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h)) h a

/-- Limit `k`-algebra homomorphism `φ_∞ : A_∞ →ₐ[k] R`. -/
noncomputable def cauchyPhiInf (ctx : RegularLocalPBasisDecomp k R p D) :
    cauchyColimit ctx →ₐ[k] R where
  toRingHom := Ring.DirectLimit.lift
    (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
    R (fun e ↦ (cauchyLimStage ctx e).toRingHom)
    (fun _ _ h a ↦ cauchyLimStage_comp_trans ctx h a)
  commutes' c := by
    have h := Ring.DirectLimit.lift_of
      (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
      (P := R) (fun e ↦ (cauchyLimStage ctx e).toRingHom)
      (fun _ _ h a ↦ cauchyLimStage_comp_trans ctx h a) 0 (algebraMap k _ c)
    exact h.trans ((cauchyLimStage ctx 0).commutes c)

/-- Evaluating `φ_∞ : A_∞ →ₐ[k] R` on the image of `A_e` recovers `φ_{e,∞}`. -/
lemma cauchyPhiInf_of (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    cauchyPhiInf ctx (cauchyOf ctx e a) = cauchyLimStage ctx e a :=
  Ring.DirectLimit.lift_of
    (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
    (P := R) (fun e ↦ (cauchyLimStage ctx e).toRingHom)
    (fun _ _ h a ↦ cauchyLimStage_comp_trans ctx h a) e a

/-- Limit residue `k`-algebra homomorphism `ρ_∞ : A_∞ →ₐ[k] ResidueField R`. -/
noncomputable def cauchyRhoInf (ctx : RegularLocalPBasisDecomp k R p D) :
    cauchyColimit ctx →ₐ[k] ResidueField R where
  toRingHom := Ring.DirectLimit.lift
    (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
    (ResidueField R) (fun e ↦ (stageRhoA (cauchyTowerStage ctx e)).toRingHom)
    (fun _ _ h a ↦ cauchyTowerTrans_rho ctx h a)
  commutes' c := by
    have h := Ring.DirectLimit.lift_of
      (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
      (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
      (P := ResidueField R) (fun e ↦ (stageRhoA (cauchyTowerStage ctx e)).toRingHom)
      (fun _ _ h a ↦ cauchyTowerTrans_rho ctx h a) 0 (algebraMap k _ c)
    exact h.trans ((stageRhoA (cauchyTowerStage ctx 0)).commutes c)

/-- Evaluating `ρ_∞ : A_∞ →ₐ[k] ResidueField R` on the image of `A_e` recovers `ρ_e`. -/
lemma cauchyRhoInf_of (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (a : stageA (cauchyTowerStage ctx e)) :
    cauchyRhoInf ctx (cauchyOf ctx e a) = stageRhoA (cauchyTowerStage ctx e) a :=
  Ring.DirectLimit.lift_of
    (G := fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
    (f := fun e₁ e₂ h ↦ ⇑(cauchyTowerRingHom ctx e₁ e₂ h))
    (P := ResidueField R) (fun e ↦ (stageRhoA (cauchyTowerStage ctx e)).toRingHom)
    (fun _ _ h a ↦ cauchyTowerTrans_rho ctx h a) e a

/-- Composing `φ_∞ : A_∞ →ₐ[k] R` with `residue R` equals `ρ_∞`. -/
lemma cauchyPhiInf_residue (ctx : RegularLocalPBasisDecomp k R p D) (z : cauchyColimit ctx) :
    residue R (cauchyPhiInf ctx z) = cauchyRhoInf ctx z := by
  induction z using Ring.DirectLimit.induction_on with
  | ih e a =>
    change residue R (cauchyPhiInf ctx (cauchyOf ctx e a)) =
      cauchyRhoInf ctx (cauchyOf ctx e a)
    rw [cauchyPhiInf_of, cauchyRhoInf_of, cauchyLimStage_residue]

/-- An element of `A_∞` is a unit if and only if its image under `ρ_∞` is nonzero. -/
lemma cauchyColimit_isUnit_iff (ctx : RegularLocalPBasisDecomp k R p D) (z : cauchyColimit ctx) :
    IsUnit z ↔ cauchyRhoInf ctx z ≠ 0 := by
  constructor
  · intro hz h0
    have hu : IsUnit (cauchyRhoInf ctx z) := hz.map (cauchyRhoInf ctx).toRingHom
    rw [h0] at hu
    exact not_isUnit_zero hu
  · intro hne
    obtain ⟨e, a, rfl⟩ := Ring.DirectLimit.exists_of z
    change cauchyRhoInf ctx (cauchyOf ctx e a) ≠ 0 at hne
    rw [cauchyRhoInf_of] at hne
    have ha_unit : IsUnit a := of_not_not fun hnu ↦
      hne (RingHom.mem_ker.mp
        ((stageKer_rhoA (cauchyTowerStage ctx e)).symm ▸ (mem_maximalIdeal _).mpr hnu))
    exact ha_unit.map (cauchyOf ctx e).toRingHom

/-- `A_∞` is a local ring whose maximal ideal is `ker ρ_∞`. -/
noncomputable instance cauchyColimitLocal (ctx : RegularLocalPBasisDecomp k R p D) :
    IsLocalRing (cauchyColimit ctx) := by
  have : Nontrivial (cauchyColimit ctx) :=
    RingHom.domain_nontrivial (cauchyRhoInf ctx).toRingHom
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy ↦ ?_
  have h1 : cauchyRhoInf ctx x = 0 :=
    of_not_not fun h ↦ hx ((cauchyColimit_isUnit_iff ctx x).mpr h)
  have h2 : cauchyRhoInf ctx y = 0 :=
    of_not_not fun h ↦ hy ((cauchyColimit_isUnit_iff ctx y).mpr h)
  have h3 : cauchyRhoInf ctx (x + y) ≠ 0 := (cauchyColimit_isUnit_iff ctx (x + y)).mp hxy
  rw [map_add, h1, h2, add_zero] at h3
  exact h3 rfl

/-- The limit homomorphism `φ_∞ : A_∞ →+* R` is a local ring homomorphism. -/
lemma cauchyColimit_isLocalHom (ctx : RegularLocalPBasisDecomp k R p D) :
    IsLocalHom (cauchyPhiInf ctx).toRingHom :=
  ⟨fun z hz ↦ by
    refine (cauchyColimit_isUnit_iff ctx z).mpr fun h0 ↦ ?_
    have hres : residue R (cauchyPhiInf ctx z) = 0 := by
      rw [cauchyPhiInf_residue, h0]
    exact ((mem_maximalIdeal _).mp ((residue_eq_zero_iff _).mp hres)) hz⟩

/-- The extension of `maximalIdeal A_∞` along `φ_∞` equals `maximalIdeal R`. -/
lemma cauchyColimit_map_maximalIdeal (ctx : RegularLocalPBasisDecomp k R p D) :
    (maximalIdeal (cauchyColimit ctx)).map (cauchyPhiInf ctx).toRingHom = maximalIdeal R := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, ← residue_eq_zero_iff]
    change residue R (cauchyPhiInf ctx z) = 0
    rw [cauchyPhiInf_residue]
    exact of_not_not fun hne ↦
      ((mem_maximalIdeal _).mp hz) ((cauchyColimit_isUnit_iff ctx z).mpr hne)
  · rw [← cauchyLimStage_map_maximalIdeal ctx 0]
    have hcomp : (cauchyLimStage ctx 0).toRingHom =
        (cauchyPhiInf ctx).toRingHom.comp (cauchyOf ctx 0).toRingHom :=
      RingHom.ext fun a ↦ (cauchyPhiInf_of ctx 0 a).symm
    rw [hcomp, ← Ideal.map_map]
    refine Ideal.map_mono ?_
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, mem_maximalIdeal]
    change ¬ IsUnit (cauchyOf ctx 0 a)
    rw [cauchyColimit_isUnit_iff, cauchyRhoInf_of]
    push Not
    exact RingHom.mem_ker.mp ((stageKer_rhoA (cauchyTowerStage ctx 0)).symm ▸ ha)

/-- The limit homomorphism `φ_∞ : A_∞ → R` is flat (via the equational criterion over the
directed system). -/
lemma cauchyColimit_flat (ctx : RegularLocalPBasisDecomp k R p D) :
    let : Algebra (cauchyColimit ctx) R := (cauchyPhiInf ctx).toRingHom.toAlgebra
    Module.Flat (cauchyColimit ctx) R := by
  classical
  let : Algebra (cauchyColimit ctx) R := (cauchyPhiInf ctx).toRingHom.toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hsum ↦ ?_
  choose ei ai hai using fun i : Fin l ↦ Ring.DirectLimit.exists_of (f i)
  let e : ℕ := Finset.univ.sup ei
  let fe : Fin l → stageA (cauchyTowerStage ctx e) :=
    fun i ↦ cauchyTowerTrans ctx (ei i) e (Finset.le_sup (Finset.mem_univ i)) (ai i)
  have hfe_of : ∀ i : Fin l, cauchyOf ctx e (fe i) = f i := fun i ↦ by
    dsimp only [fe]
    rw [cauchyOf_comp_trans]
    exact hai i
  let : Algebra (stageA (cauchyTowerStage ctx e)) R := (cauchyLimStage ctx e).toRingHom.toAlgebra
  have hflat_e : Module.Flat (stageA (cauchyTowerStage ctx e)) R := cauchyLimStage_flat ctx e
  have hsum_e : ∑ i : Fin l, fe i • x i = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change cauchyLimStage ctx e (fe i) * x i = cauchyPhiInf ctx (f i) * x i
    rw [← hfe_of i, cauchyPhiInf_of]
  obtain ⟨m, aMat, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hsum_e
  refine ⟨m, fun i j ↦ cauchyOf ctx e (aMat i j), y, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hx i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change cauchyLimStage ctx e (aMat i j) * y j =
      cauchyPhiInf ctx (cauchyOf ctx e (aMat i j)) * y j
    rw [cauchyPhiInf_of]
  · have hpush : ∑ i : Fin l, f i * cauchyOf ctx e (aMat i j) =
        cauchyOf ctx e (∑ i : Fin l, fe i * aMat i j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hfe_of i]
    rw [hpush, ha j, map_zero]

/-- The colimit ring `A_∞` is Noetherian, descending from `R` along the faithfully flat map
`φ_∞`. -/
lemma cauchyColimit_noetherian (ctx : RegularLocalPBasisDecomp k R p D) :
    IsNoetherianRing (cauchyColimit ctx) := by
  let : Algebra (cauchyColimit ctx) R := (cauchyPhiInf ctx).toRingHom.toAlgebra
  have : Module.Flat (cauchyColimit ctx) R := cauchyColimit_flat ctx
  have : IsLocalHom (algebraMap (cauchyColimit ctx) R) := cauchyColimit_isLocalHom ctx
  have : Module.FaithfullyFlat (cauchyColimit ctx) R :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact IsNoetherianRing.of_faithfullyFlat R

/-- `A_∞` admits smooth factorization over `k`, since every finitely presented `k`-algebra map
into `A_∞` factors through a finite stage `A_e`. -/
lemma cauchyColimit_hasSmoothFactorization (ctx : RegularLocalPBasisDecomp k R p D) :
    HasSmoothFactorization k (cauchyColimit ctx) := by
  classical
  intro B _ _ _ φ
  obtain ⟨n, m, rels, ⟨eB⟩⟩ := exists_mvPolynomial_quotient_equiv (A := k) (B := B)
  let π : MvPolynomial (Fin n) k →ₐ[k] B := eB.toAlgHom.comp (Ideal.Quotient.mkₐ k _)
  choose ei ai hai using fun i : Fin n ↦ Ring.DirectLimit.exists_of (φ (π (MvPolynomial.X i)))
  let e₁ : ℕ := Finset.univ.sup ei
  let xi : Fin n → stageA (cauchyTowerStage ctx e₁) :=
    fun i ↦ cauchyTowerTrans ctx (ei i) e₁ (Finset.le_sup (Finset.mem_univ i)) (ai i)
  let f₁ : MvPolynomial (Fin n) k →ₐ[k] stageA (cauchyTowerStage ctx e₁) := MvPolynomial.aeval xi
  have hf₁_comp : (cauchyOf ctx e₁).comp f₁ = φ.comp π := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, f₁, MvPolynomial.aeval_X, xi]
    rw [cauchyOf_comp_trans]
    exact hai i
  have hrel_zero : ∀ j : Fin m, ∃ (kj : ℕ) (hkj : e₁ ≤ kj),
      cauchyTowerTrans ctx e₁ kj hkj (f₁ (rels j)) = 0 := fun j ↦ by
    have h0 : Ring.DirectLimit.of (fun e : ℕ ↦ stageA (cauchyTowerStage ctx e))
        (fun a b h ↦ cauchyTowerRingHom ctx a b h) e₁ (f₁ (rels j)) = 0 := by
      change ((cauchyOf ctx e₁).comp f₁) (rels j) = 0
      rw [hf₁_comp]
      change φ (eB (Ideal.Quotient.mk (Ideal.span (Set.range rels)) (rels j))) = 0
      have hmem : rels j ∈ Ideal.span (Set.range rels) := Ideal.subset_span ⟨j, rfl⟩
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, map_zero]
    exact Ring.DirectLimit.of.zero_exact h0
  choose kj hkj hrel_kj using hrel_zero
  let e₂ : ℕ := max e₁ (Finset.univ.sup kj)
  have he₁₂ : e₁ ≤ e₂ := le_max_left _ _
  let f₂ : MvPolynomial (Fin n) k →ₐ[k] stageA (cauchyTowerStage ctx e₂) :=
    (cauchyTowerTrans ctx e₁ e₂ he₁₂).comp f₁
  have hspan_le : Ideal.span (Set.range rels) ≤ RingHom.ker f₂.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change cauchyTowerTrans ctx e₁ e₂ he₁₂ (f₁ (rels j)) = 0
    have hle_j : kj j ≤ e₂ := le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)
    rw [← cauchyTowerTrans_comp ctx (hkj j) hle_j, hrel_kj j, map_zero]
  let ψ_B : B →ₐ[k] stageA (cauchyTowerStage ctx e₂) :=
    (Ideal.Quotient.liftₐ (Ideal.span (Set.range rels)) f₂
      (fun a ha ↦ show f₂ a = 0 from RingHom.mem_ker.mp (hspan_le ha))).comp eB.symm.toAlgHom
  have hψ_comp : (cauchyOf ctx e₂).comp ψ_B = φ := by
    have hcomp_π : ((cauchyOf ctx e₂).comp ψ_B).comp π = φ.comp π := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      change cauchyOf ctx e₂ (Ideal.Quotient.liftₐ (Ideal.span (Set.range rels)) f₂
        (fun a ha ↦ show f₂ a = 0 from RingHom.mem_ker.mp (hspan_le ha))
        (eB.symm (eB (Ideal.Quotient.mk _ (MvPolynomial.X i))))) = φ (π (MvPolynomial.X i))
      rw [eB.symm_apply_apply]
      change cauchyOf ctx e₂ (f₂ (MvPolynomial.X i)) = φ (π (MvPolynomial.X i))
      dsimp only [f₂, AlgHom.comp_apply]
      rw [cauchyOf_comp_trans]
      exact AlgHom.congr_fun hf₁_comp (MvPolynomial.X i)
    ext b
    obtain ⟨q, rfl⟩ := eB.surjective b
    obtain ⟨p₀, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact AlgHom.congr_fun hcomp_π p₀
  obtain ⟨C, _, _, g, h, hSmooth, hg⟩ := stageHasSmoothFactorization (cauchyTowerStage ctx e₂) B ψ_B
  refine ⟨C, inferInstance, inferInstance, g, (cauchyOf ctx e₂).comp h, hSmooth, ?_⟩
  rw [AlgHom.comp_assoc, hg, hψ_comp]

/-- When `D = d + 1`, every fiber of `φ_∞ : A_∞ → R` has Krull dimension at most `d`. -/
lemma cauchyColimit_fiberDimLE {d : ℕ} (ctx : RegularLocalPBasisDecomp k R p (d + 1)) :
    let : Algebra (cauchyColimit ctx) R := (cauchyPhiInf ctx).toRingHom.toAlgebra
    FiberDimLE (cauchyColimit ctx) R (some d) := by
  intro _ q hq
  have hiso := PrimeSpectrum.preimageOrderIsoFiber (cauchyColimit ctx) R ⟨q, hq⟩
  dsimp only [ringKrullDim]
  rw [← Order.krullDim_eq_of_orderIso hiso]
  dsimp only [Order.krullDim]
  refine iSup_le fun l ↦ ?_
  have hlen : l.length ≤ d := by
    by_cases hqmax : q = maximalIdeal (cauchyColimit ctx)
    · have hsub : Subsingleton
          (PrimeSpectrum.comap (algebraMap (cauchyColimit ctx) R) ⁻¹' {⟨q, hq⟩}) := by
        refine ⟨fun P₁ P₂ ↦ Subtype.ext (PrimeSpectrum.ext ?_)⟩
        have hP_eq : ∀ P : PrimeSpectrum.comap (algebraMap (cauchyColimit ctx) R) ⁻¹' {⟨q, hq⟩},
            P.val.asIdeal = maximalIdeal R := fun P ↦ by
          have hcomap : P.val.asIdeal.comap (algebraMap (cauchyColimit ctx) R) =
              maximalIdeal (cauchyColimit ctx) := by
            have := congrArg PrimeSpectrum.asIdeal P.property
            exact this.trans hqmax
          have hle : maximalIdeal R ≤ P.val.asIdeal := by
            rw [← cauchyColimit_map_maximalIdeal ctx, ← hcomap]
            exact Ideal.map_comap_le
          exact ((maximalIdeal.isMaximal R).eq_of_le P.val.isPrime.ne_top hle).symm
        rw [hP_eq P₁, hP_eq P₂]
      have hl0 : l.length = 0 := by
        by_contra hne
        have hpos : 0 < l.length := Nat.pos_of_ne_zero hne
        have hlt : l ⟨0, by omega⟩ < l ⟨1, by omega⟩ :=
          l.strictMono (Fin.mk_lt_mk.mpr (by omega))
        rw [Subsingleton.elim (l ⟨0, by omega⟩) (l ⟨1, by omega⟩)] at hlt
        exact lt_irrefl _ hlt
      omega
    · have hlt_q : q < maximalIdeal (cauchyColimit ctx) :=
        lt_of_le_of_ne (le_maximalIdeal hq.ne_top) hqmax
      obtain ⟨a, ha_max, ha_not⟩ := exists_mem_notMem_of_lt hlt_q
      let mR : PrimeSpectrum R := ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime⟩
      have hlast_lt : l.last.val < mR := by
        refine lt_of_le_of_ne (le_maximalIdeal l.last.val.isPrime.ne_top) fun heq ↦ ha_not ?_
        have hcomap : l.last.val.asIdeal.comap (algebraMap (cauchyColimit ctx) R) = q :=
          congrArg PrimeSpectrum.asIdeal l.last.property
        rw [← hcomap, Ideal.mem_comap]
        have h1 : algebraMap (cauchyColimit ctx) R a ∈ maximalIdeal R := by
          rw [← cauchyColimit_map_maximalIdeal ctx]
          exact Ideal.mem_map_of_mem _ ha_max
        have heq_ideal : l.last.val.asIdeal = maximalIdeal R := congrArg PrimeSpectrum.asIdeal heq
        rwa [heq_ideal]
      let lR : LTSeries (PrimeSpectrum R) := l.map Subtype.val fun _ _ h ↦ h
      let lR' : LTSeries (PrimeSpectrum R) := lR.snoc mR hlast_lt
      have hle_dim : (lR'.length : WithBot ℕ∞) ≤ ringKrullDim R :=
        le_iSup (fun s : LTSeries (PrimeSpectrum R) ↦ (s.length : WithBot ℕ∞)) lR'
      rw [ctx.hdim] at hle_dim
      have hlen_snoc : lR'.length = l.length + 1 := rfl
      rw [hlen_snoc] at hle_dim
      have hnat : l.length + 1 ≤ d + 1 := by exact_mod_cast hle_dim
      omega
  exact_mod_cast hlen

/-- Union `W_∞ = ⋃_e W_e ⊆ ResidueField R` across all stages of the Cauchy tower. -/
noncomputable def cauchyWInf (ctx : RegularLocalPBasisDecomp k R p D) : Set (ResidueField R) :=
  ⋃ e : ℕ, ((cauchyTowerStage ctx e).W : Set (ResidueField R))

/-- Distinguished lift `x_w ∈ A_∞` for each `w ∈ W_∞`. -/
noncomputable def cauchyXWInf (ctx : RegularLocalPBasisDecomp k R p D) (w : cauchyWInf ctx) :
    cauchyColimit ctx :=
  let e : ℕ := (Set.mem_iUnion.mp w.property).choose
  let hw : w.val ∈ (cauchyTowerStage ctx e).W := (Set.mem_iUnion.mp w.property).choose_spec
  cauchyOf ctx e (stageXW (cauchyTowerStage ctx e) ⟨w.val, hw⟩)

/-- The colimit lift `cauchyXWInf` of `w ∈ W_e` equals the image of `stageXW` from stage `e`. -/
lemma cauchyXWInf_eq (ctx : RegularLocalPBasisDecomp k R p D) (e : ℕ)
    (w : (cauchyTowerStage ctx e).W) :
    cauchyXWInf ctx ⟨w.val, Set.mem_iUnion.mpr ⟨e, w.property⟩⟩ =
      cauchyOf ctx e (stageXW (cauchyTowerStage ctx e) w) := by
  have hw_mem : w.val ∈ cauchyWInf ctx := Set.mem_iUnion.mpr ⟨e, w.property⟩
  change cauchyOf ctx (Set.mem_iUnion.mp hw_mem).choose
      (stageXW (cauchyTowerStage ctx (Set.mem_iUnion.mp hw_mem).choose)
        ⟨w.val, (Set.mem_iUnion.mp hw_mem).choose_spec⟩) =
    cauchyOf ctx e (stageXW (cauchyTowerStage ctx e) w)
  set e₀ := (Set.mem_iUnion.mp hw_mem).choose
  set hw₀ : w.val ∈ (cauchyTowerStage ctx e₀).W := (Set.mem_iUnion.mp hw_mem).choose_spec
  rw [← cauchyOf_comp_trans ctx (le_max_left e₀ e),
    ← cauchyOf_comp_trans ctx (le_max_right e₀ e),
    cauchyTowerTrans_XW, cauchyTowerTrans_XW]

/-- The limit map `φ_∞` sends each distinguished lift `cauchyXWInf ctx w` to `ctx.s w`. -/
lemma cauchyPhiInf_XWInf (ctx : RegularLocalPBasisDecomp k R p D) (w : cauchyWInf ctx) :
    cauchyPhiInf ctx (cauchyXWInf ctx w) = ctx.s w.val := by
  dsimp only [cauchyXWInf]
  rw [cauchyPhiInf_of, cauchyLimStage_XW]

/-- The colimit residue set `W_∞` is disjoint from the image of `ctx.Λ₀` in `ResidueField R`. -/
lemma cauchyWInf_disj (ctx : RegularLocalPBasisDecomp k R p D) :
    Disjoint (algebraMap k (ResidueField R) '' ctx.Λ₀) (cauchyWInf ctx) := by
  rw [Set.disjoint_left]
  intro y hy hyW
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hyW
  exact Set.disjoint_left.mp (cauchyTowerStage ctx e).hW_disj hy he

/-- The union of the image of `ctx.Λ₀` and `W_∞` is `p`-independent in `ResidueField R`. -/
lemma cauchyWInf_pIndep (ctx : RegularLocalPBasisDecomp k R p D) :
    PIndep p (ResidueField R)
      (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪ cauchyWInf ctx) := by
  classical
  rw [pIndep_iff]
  intro x hx hx_mem
  obtain ⟨U, hU_sub, hxU⟩ := mem_adjoinPow_iff_exists_finset.mp hx_mem
  -- Find a single stage `e` containing `x` (if `x ∈ W_∞`) and all `y ∈ U ∩ W_∞`.
  let e_of : ResidueField R → ℕ := fun y ↦
    if hy : y ∈ cauchyWInf ctx then (Set.mem_iUnion.mp hy).choose else 0
  let e : ℕ := max (e_of x) (U.sup e_of)
  have hmem_e : ∀ y ∈ cauchyWInf ctx, e_of y ≤ e → y ∈ (cauchyTowerStage ctx e).W := by
    intro y hy hle
    have hchoose : y ∈ (cauchyTowerStage ctx (e_of y)).W := by
      simp only [e_of, hy, ↓reduceDIte]
      exact (Set.mem_iUnion.mp hy).choose_spec
    exact cauchyTowerW_mono ctx hle hchoose
  have hx_e : x ∈ algebraMap k (ResidueField R) '' ctx.Λ₀ ∪
      ((cauchyTowerStage ctx e).W : Set (ResidueField R)) := by
    rcases hx with hΛ | hW
    · exact Or.inl hΛ
    · exact Or.inr (hmem_e x hW (le_max_left _ _))
  have hU_e : (U : Set (ResidueField R)) ⊆
      (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪
        ((cauchyTowerStage ctx e).W : Set (ResidueField R))) \ {x} := by
    intro y hyU
    have hy := hU_sub hyU
    refine ⟨?_, hy.2⟩
    rcases hy.1 with hΛ | hW
    · exact Or.inl hΛ
    · exact Or.inr (hmem_e y hW (le_trans (Finset.le_sup hyU) (le_max_right _ _)))
  exact (pIndep_iff.mp (cauchyTowerStage ctx e).hW_pi) x hx_e
    (adjoinPow_mono hU_e hxU)

/-- `A_∞` is generated as a subring by the image of `k`, `p`-th powers in `A_∞`, and the
distinguished lifts `cauchyXWInf`. -/
lemma cauchyColimit_subring_gen (ctx : RegularLocalPBasisDecomp k R p D) :
    Subring.closure
      (Set.range (algebraMap k (cauchyColimit ctx)) ∪
        Set.range (fun z : cauchyColimit ctx ↦ z ^ p) ∪
        Set.range (cauchyXWInf ctx)) = ⊤ := by
  let T : Subring (cauchyColimit ctx) := Subring.closure
    (Set.range (algebraMap k (cauchyColimit ctx)) ∪
      Set.range (fun z : cauchyColimit ctx ↦ z ^ p) ∪
      Set.range (cauchyXWInf ctx))
  refine le_antisymm le_top fun z _ ↦ ?_
  obtain ⟨e, a, rfl⟩ := Ring.DirectLimit.exists_of z
  change cauchyOf ctx e a ∈ T
  rw [← cauchyOf_comp_trans ctx (Nat.le_succ e), cauchyTowerTrans_succ ctx le_rfl,
    cauchyTowerTrans_refl]
  let S_pre : Subring (stageA (cauchyTowerStage ctx (e + 1))) :=
    T.comap (cauchyOf ctx (e + 1)).toRingHom
  have hle : Subring.closure
      (Set.range (algebraMap k (stageA (cauchyTowerStage ctx (e + 1)))) ∪
        Set.range (fun x : stageA (cauchyTowerStage ctx (e + 1)) ↦ x ^ p) ∪
        Set.range (fun w : (cauchyTowerStage ctx e).W ↦
          stageXW (cauchyTowerStage ctx (e + 1))
            ⟨w.val, (cauchyTowerStep ctx e).hW_le w.property⟩)) ≤ S_pre := by
    refine Subring.closure_le.mpr (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · rintro _ ⟨c, rfl⟩
      change cauchyOf ctx (e + 1) (algebraMap k _ c) ∈ T
      rw [(cauchyOf ctx (e + 1)).commutes]
      exact Subring.subset_closure (Or.inl (Or.inl ⟨c, rfl⟩))
    · rintro _ ⟨x, rfl⟩
      change cauchyOf ctx (e + 1) (x ^ p) ∈ T
      rw [map_pow]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨cauchyOf ctx (e + 1) x, rfl⟩))
    · rintro _ ⟨w, rfl⟩
      change cauchyOf ctx (e + 1)
        (stageXW (cauchyTowerStage ctx (e +
            1)) ⟨w.val, (cauchyTowerStep ctx e).hW_le w.property⟩) ∈ T
      rw [← cauchyXWInf_eq ctx (e + 1) ⟨w.val, (cauchyTowerStep ctx e).hW_le w.property⟩]
      exact Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  exact hle ((cauchyTowerStep ctx e).hψ_mem a)

/-- **Characteristic `p` Case II Colimit Package**: given a Case II (`r = d + 1`) `p`-basis
power-series decomposition of a complete regular local `k`-algebra `R` of dimension `d + 1`,
constructs an intermediate Noetherian local `k`-algebra `A_∞ → R` with flat structure map, smooth
factorization over `k`, fiber dimension `≤ d`, and a `p`-independent residue set `W_∞` lifted into
`A_∞` whose image together with `k` and `A_∞^p` generates `A_∞` as a subring. -/
theorem exists_cauchy_colimit_charP_caseII {d : ℕ} (ctx : RegularLocalPBasisDecomp k R p (d + 1)) :
    ∃ (Ainf : Type u) (_ : CommRing Ainf) (_ : IsLocalRing Ainf) (_ : IsNoetherianRing Ainf)
      (_ : Algebra k Ainf) (_ : Algebra Ainf R) (_ : IsScalarTower k Ainf R)
      (_ : Module.Flat Ainf R),
      HasSmoothFactorization k Ainf ∧
      FiberDimLE Ainf R (some d) ∧
      ∃ (Winf : Set (ResidueField R)) (xW : Winf → Ainf),
        PIndep p (ResidueField R) (algebraMap k (ResidueField R) '' ctx.Λ₀ ∪ Winf) ∧
        Disjoint (algebraMap k (ResidueField R) '' ctx.Λ₀) Winf ∧
        (∀ w : Winf, algebraMap Ainf R (xW w) = ctx.s w.val) ∧
        Subring.closure
          (Set.range (algebraMap k Ainf) ∪ Set.range (fun z : Ainf ↦ z ^ p) ∪ Set.range xW) =
          ⊤ := by
  let : Algebra (cauchyColimit ctx) R := (cauchyPhiInf ctx).toRingHom.toAlgebra
  have : IsScalarTower k (cauchyColimit ctx) R :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((cauchyPhiInf ctx).commutes c).symm
  have : IsNoetherianRing (cauchyColimit ctx) := cauchyColimit_noetherian ctx
  have : Module.Flat (cauchyColimit ctx) R := cauchyColimit_flat ctx
  refine ⟨cauchyColimit ctx, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    cauchyColimit_hasSmoothFactorization ctx,
    cauchyColimit_fiberDimLE ctx,
    cauchyWInf ctx, cauchyXWInf ctx,
    cauchyWInf_pIndep ctx,
    cauchyWInf_disj ctx,
    cauchyPhiInf_XWInf ctx,
    cauchyColimit_subring_gen ctx⟩

end CauchyLimit

end Algebra
