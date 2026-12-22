module

public import PaperLib.GroupTheory.Factorization.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.GroupTheory.Perm.Jordan

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.Perm.Imprimitivity
import TauCeti.GroupTheory.Perm.Recognition

/-!
# Permutation Support, Large-Prime Cycles, and Factorization Restriction Helpers

This module provides (under standard Lean axioms) permutation-group utilities for alternating group
factorizations:
prime-cycle and transposition extraction from order divisibility, large-prime primitivity and
primitive-orbit extraction, alternating lifting from subset restrictions, and Dedekind modular
restriction of permutation-group factorizations.

## Main declarations

- `Equiv.Perm.exists_isCycle_of_prime_dvd_card_gt_half`: a prime $p > |X|/2$ dividing $|H|$ yields
  a $p$-cycle in $H$.
- `Equiv.Perm.exists_isConj_mem_of_card_sylow_dvd`: Sylow conjugacy transfer of an element from a
  maximal $p$-subgroup of $\mathrm{Sym}(X)$ into any subgroup of divisible order.
- `Equiv.Perm.exists_isCycle_of_sq_prime_dvd_card`: for an odd prime $p$, $p^2 \mid |H|$ with
  $|X| < 3p$ yields a $p$-cycle in $H$.
- `Equiv.Perm.exists_isSwap_of_sixteen_dvd_card_six`: a subgroup of $\mathrm{Sym}(X)$ with
  $|X| = 6$ and $16 \mid |H|$ contains a transposition.
- `Equiv.Perm.isPreprimitive_of_prime_dvd_card_gt_half`: a transitive subgroup of $\mathrm{Sym}(X)$
  whose order is divisible by a prime $p > |X|/2$ is primitive.
- `Equiv.Perm.restrictStabHom`, `Equiv.Perm.exists_orbit_primitive_of_prime_dvd_card_gt_half`:
  restriction homomorphism for a stabilized finset and existence of a primitive orbit $\Delta$ of
  size $\ge p$ with restricted order divisible by $p$.
- `Equiv.Perm.alternating_fixer_le_of_restrict_ge`: lifting $A_\Omega \le K|_\Omega$ to the
  pointwise fixer of $\Omega^c$ inside $K$ when $|\Omega| \ge 5$ and $|\Omega^c| < |\Omega|$.
- `Equiv.Perm.exists_perm_image_eq_initial`: conjugating any $k$-subset of $\mathrm{Fin}\,n$ to
  $\{i : \mathrm{Fin}\,n \mid i < k\}$.
- `Equiv.Perm.isKHomogeneous_of_stabilizes_of_factorization`: if $A_n \le G = HK$ and $K$
  stabilizes a $k$-subset, then $H$ is $k$-homogeneous.
- `Equiv.Perm.finsetStab`, `Equiv.Perm.dedekind_finsetStab_factorization`,
  `Equiv.Perm.alternatingGroup_le_range_restrictStabHom_finsetStab`: setwise finset stabilizers
  and Dedekind modular restriction of a factorization $G = HK$.
- `Equiv.Perm.card_mul_card_inf_of_factorization`, `Equiv.Perm.card_dvd_mul_card_of_factorization`,
  `Equiv.Perm.prime_dvd_card_or_of_factorization`: order identities and prime-divisor splitting for
  factorizations.
-/

@[expose] public section

open MulAction Finset Subgroup
open scoped Pointwise

namespace Equiv.Perm

section CycleExtraction

/-- If a prime `p` satisfies `Fintype.card α < 2 * p` and `p ∣ Nat.card H`, then `H` contains a
`p`-cycle. -/
theorem exists_isCycle_of_prime_dvd_card_gt_half {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α < 2 * p)
    (hdvd : p ∣ Nat.card H) :
    ∃ g ∈ H, g.IsCycle ∧ g.supportFinset.card = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨g, hgH⟩, hord⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hord' : orderOf g = p := by simpa [Subgroup.orderOf_coe] using hord
  have hlt : g.supportFinset.card < 2 * p := lt_of_le_of_lt (card_le_univ _) hcard
  have hcyc : g.IsCycle := isCycle_of_prime_order (hord' ▸ hp) (by rwa [hord'])
  refine ⟨g, hgH, hcyc, ?_⟩
  rw [← hcyc.orderOf, hord']

/-- If `Q ≤ Perm α` is a `p`-subgroup of maximal order `p ^ v_p(|α|!)` and `Q` contains an element
`σ`, then every subgroup `H ≤ Perm α` with `Nat.card Q ∣ Nat.card H` contains a conjugate of `σ`. -/
theorem exists_isConj_mem_of_card_sylow_dvd {α : Type*} [Fintype α]
    {H Q : Subgroup (Perm α)} {p : ℕ} (hp : p.Prime)
    (hQcard : Nat.card Q = p ^ (Fintype.card α).factorial.factorization p)
    (hdvd : Nat.card Q ∣ Nat.card H) {σ : Perm α} (hσQ : σ ∈ Q) :
    ∃ g ∈ H, IsConj σ g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  let P' : Subgroup (Perm α) := P.toSubgroup.map H.subtype
  have hP'_card : Nat.card P' = Nat.card P :=
    Nat.card_congr (P.toSubgroup.equivMapOfInjective H.subtype H.subtype_injective).toEquiv.symm
  have hP_card : Nat.card P = p ^ (Nat.card H).factorization p := by
    rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card, Nat.factorization_def _ hp]
  have hle1 : (Fintype.card α).factorial.factorization p ≤ (Nat.card H).factorization p := by
    rw [hQcard] at hdvd
    exact (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  have hle2 : (Nat.card H).factorization p ≤ (Fintype.card α).factorial.factorization p := by
    have hH_dvd : Nat.card H ∣ (Fintype.card α).factorial := by
      have h1 : Nat.card H ∣ Nat.card (Perm α) := Subgroup.card_subgroup_dvd_card H
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] at h1
      exact h1
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' (Nat.factorial_ne_zero _)).mpr hH_dvd p
  have hfac_eq : (Nat.card H).factorization p = (Fintype.card α).factorial.factorization p :=
    le_antisymm hle2 hle1
  have hperm_fac : (Nat.card (Perm α)).factorization p =
      (Fintype.card α).factorial.factorization p := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card]
  let SQ : Sylow p (Perm α) :=
    Sylow.ofCard Q (by rw [hQcard, hperm_fac])
  let SP : Sylow p (Perm α) :=
    Sylow.ofCard P' (by rw [hP'_card, hP_card, hfac_eq, hperm_fac])
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (Perm α) SQ SP
  have hmem : u * σ * u⁻¹ ∈ P' := by
    have h1 : (u • SQ).toSubgroup = P' := congrArg Sylow.toSubgroup hu
    rw [← h1]
    exact ⟨σ, hσQ, rfl⟩
  obtain ⟨⟨g, hgH⟩, _, hg_eq⟩ := hmem
  exact ⟨g, hgH, isConj_iff.mpr ⟨u, hg_eq.symm⟩⟩

private lemma factorization_factorial_eq_div_of_lt_sq {n p : ℕ} (hp : p.Prime)
    (hlt : n < p ^ 2) :
    n.factorial.factorization p = n / p := by
  have hlog : Nat.log p n < 2 := by
    by_cases hn0 : n = 0
    · simp [hn0]
    · exact Nat.log_lt_of_lt_pow hn0 hlt
  rw [Nat.factorization_factorial hp hlog, Finset.sum_Ico_succ_top (by omega),
    Finset.Ico_self, Finset.sum_empty, zero_add, pow_one]

/-- If `p` is an odd prime, `Fintype.card α < 3 * p`, and `p ^ 2 ∣ Nat.card H`, then `H` contains
a `p`-cycle. -/
theorem exists_isCycle_of_sq_prime_dvd_card {α : Type*} [Fintype α] [DecidableEq α]
    {H : Subgroup (Perm α)} {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hcard : Fintype.card α < 3 * p) (hdvd : p ^ 2 ∣ Nat.card H) :
    ∃ g ∈ H, g.IsCycle ∧ g.supportFinset.card = p := by
  have hH_dvd : Nat.card H ∣ (Fintype.card α).factorial := by
    have h1 : Nat.card H ∣ Nat.card (Perm α) := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] at h1
    exact h1
  have hp2_fac : p ^ 2 ∣ (Fintype.card α).factorial := hdvd.trans hH_dvd
  have hlt_sq : Fintype.card α < p ^ 2 := by nlinarith
  have hvp_div : (Fintype.card α).factorial.factorization p = Fintype.card α / p :=
    factorization_factorial_eq_div_of_lt_sq hp hlt_sq
  have h2le : 2 ≤ (Fintype.card α).factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hp2_fac
  have h2p_le : 2 * p ≤ Fintype.card α := by
    rw [hvp_div] at h2le
    have := Nat.div_mul_le_self (Fintype.card α) p
    nlinarith
  have hvp : (Fintype.card α).factorial.factorization p = 2 := by
    have hlt3 : Fintype.card α / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
    omega
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let f₁ : Fin p ↪ Fin (Fintype.card α) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f₂ : Fin p ↪ Fin (Fintype.card α) :=
    ⟨fun i ↦ ⟨i.val + p, by omega⟩, fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let s₁ : Finset α := univ.map (f₁.trans e.toEmbedding)
  let s₂ : Finset α := univ.map (f₂.trans e.toEmbedding)
  let e₁ : Fin p ≃ {x : α // x ∈ s₁} :=
    (Equiv.ofInjective (f₁.trans e.toEmbedding) (f₁.trans e.toEmbedding).injective).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [s₁])
  let e₂ : Fin p ≃ {x : α // x ∈ s₂} :=
    (Equiv.ofInjective (f₂.trans e.toEmbedding) (f₂.trans e.toEmbedding).injective).trans
      (Equiv.subtypeEquivRight fun x ↦ by simp [s₂])
  let σ₁ : Perm α := (finRotate p).extendDomain e₁
  let σ₂ : Perm α := (finRotate p).extendDomain e₂
  have hdisj_set : _root_.Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, mem_map, mem_univ, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      true_and] at hx1 hx2
    obtain ⟨i, rfl⟩ := hx1
    obtain ⟨j, hj⟩ := hx2
    have hval : j.val + p = i.val := congrArg Fin.val (e.injective hj)
    omega
  have hσ₁_cyc : σ₁.IsCycle := (isCycle_finRotate_of_le hp.two_le).extendDomain e₁
  have hσ₂_cyc : σ₂.IsCycle := (isCycle_finRotate_of_le hp.two_le).extendDomain e₂
  have hσ₁_ord : orderOf σ₁ = p := by
    have hsupp : σ₁.supportFinset = s₁ := by
      ext x
      simp only [mem_supportFinset_iff]
      by_cases hx : x ∈ s₁
      · refine ⟨fun _ ↦ hx, fun _ hfix ↦ ?_⟩
        have h1 := extendDomain_apply_subtype (finRotate p) e₁ hx
        rw [hfix] at h1
        have h2 : finRotate p (e₁.symm ⟨x, hx⟩) = e₁.symm ⟨x, hx⟩ := by
          apply e₁.injective
          exact Subtype.ext (by rw [e₁.apply_symm_apply]; exact h1.symm)
        have hmem : e₁.symm ⟨x, hx⟩ ∈ (finRotate p).supportFinset := by
          rw [supportFinset_finRotate_of_le hp.two_le]; exact mem_univ _
        exact (mem_supportFinset_iff.mp hmem) h2
      · exact ⟨fun h ↦ (h (extendDomain_apply_not_subtype (finRotate p) e₁ hx)).elim,
          fun h ↦ (hx h).elim⟩
    rw [hσ₁_cyc.orderOf, hsupp, card_map, card_univ, Fintype.card_fin]
  have hσ₂_ord : orderOf σ₂ = p := by
    have hsupp : σ₂.supportFinset = s₂ := by
      ext x
      simp only [mem_supportFinset_iff]
      by_cases hx : x ∈ s₂
      · refine ⟨fun _ ↦ hx, fun _ hfix ↦ ?_⟩
        have h1 := extendDomain_apply_subtype (finRotate p) e₂ hx
        rw [hfix] at h1
        have h2 : finRotate p (e₂.symm ⟨x, hx⟩) = e₂.symm ⟨x, hx⟩ := by
          apply e₂.injective
          exact Subtype.ext (by rw [e₂.apply_symm_apply]; exact h1.symm)
        have hmem : e₂.symm ⟨x, hx⟩ ∈ (finRotate p).supportFinset := by
          rw [supportFinset_finRotate_of_le hp.two_le]; exact mem_univ _
        exact (mem_supportFinset_iff.mp hmem) h2
      · exact ⟨fun h ↦ (h (extendDomain_apply_not_subtype (finRotate p) e₂ hx)).elim,
          fun h ↦ (hx h).elim⟩
    rw [hσ₂_cyc.orderOf, hsupp, card_map, card_univ, Fintype.card_fin]
  have hdisj : σ₁.Disjoint σ₂ := by
    intro x
    by_cases hx : x ∈ s₁
    · right; exact extendDomain_apply_not_subtype (finRotate p) e₂
        (Finset.disjoint_left.mp hdisj_set hx)
    · left; exact extendDomain_apply_not_subtype (finRotate p) e₁ hx
  have hcomm_zpow : ∀ (x : Subgroup.zpowers σ₁) (y : Subgroup.zpowers σ₂),
      Commute (x : Perm α) (y : Perm α) := by
    rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩
    exact (hdisj.commute.zpow_left a).zpow_right b
  let φ : Subgroup.zpowers σ₁ × Subgroup.zpowers σ₂ →* Perm α :=
    { toFun := fun xy ↦ (xy.1 : Perm α) * (xy.2 : Perm α)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change (x.1 : Perm α) * (y.1 : Perm α) * ((x.2 : Perm α) * (y.2 : Perm α)) =
          (x.1 : Perm α) * (x.2 : Perm α) * ((y.1 : Perm α) * (y.2 : Perm α))
        have hc := (hcomm_zpow y.1 x.2).eq
        calc (x.1 : Perm α) * (y.1 : Perm α) * ((x.2 : Perm α) * (y.2 : Perm α))
            = (x.1 : Perm α) * ((y.1 : Perm α) * (x.2 : Perm α)) * (y.2 : Perm α) := by group
          _ = (x.1 : Perm α) * ((x.2 : Perm α) * (y.1 : Perm α)) * (y.2 : Perm α) := by rw [hc]
          _ = (x.1 : Perm α) * (x.2 : Perm α) * ((y.1 : Perm α) * (y.2 : Perm α)) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨_, ⟨a, rfl⟩⟩, ⟨_, ⟨b, rfl⟩⟩⟩ hxy
    change σ₁ ^ a * σ₂ ^ b = 1 at hxy
    have ha1 : σ₁ ^ a = 1 := by
      ext y
      by_cases hy : y ∈ s₁
      · have h2 : (σ₂ ^ b) y = y := Function.IsFixedPt.perm_zpow
          (extendDomain_apply_not_subtype (finRotate p) e₂
            (Finset.disjoint_left.mp hdisj_set hy)) b
        have h12 := Equiv.Perm.congr_fun hxy y
        simp only [Perm.mul_apply, Perm.one_apply, h2] at h12
        exact h12
      · exact Function.IsFixedPt.perm_zpow (extendDomain_apply_not_subtype (finRotate p) e₁ hy) a
    have hb1 : σ₂ ^ b = 1 := by simpa [ha1] using hxy
    exact Prod.ext (Subtype.ext ha1) (Subtype.ext hb1)
  have hQcard : Nat.card φ.range = p ^ 2 := by
    let eQ : (Subgroup.zpowers σ₁ × Subgroup.zpowers σ₂) ≃ φ.range :=
      Equiv.ofBijective (fun x ↦ ⟨φ x, x, rfl⟩)
        ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    rw [Nat.card_congr eQ.symm, Nat.card_prod,
      Nat.card_zpowers, Nat.card_zpowers, hσ₁_ord, hσ₂_ord, sq]
  have hσ₁_mem : σ₁ ∈ φ.range :=
    ⟨(⟨σ₁, Subgroup.mem_zpowers σ₁⟩, 1), by simp [φ]⟩
  obtain ⟨g, hgH, hconj⟩ :=
    exists_isConj_mem_of_card_sylow_dvd (H := H) (Q := φ.range) hp
      (by rw [hQcard, hvp]) (by rw [hQcard]; exact hdvd) hσ₁_mem
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
  refine ⟨u * σ₁ * u⁻¹, hgH, hσ₁_cyc.conj, ?_⟩
  rw [← hσ₁_cyc.conj.orderOf, show u * σ₁ * u⁻¹ = MulAut.conj u σ₁ from rfl,
    MulEquiv.orderOf_eq, hσ₁_ord]

private def sylowTwoFinSixFun : DihedralGroup 4 × Multiplicative (ZMod 2) → Perm (Fin 6) :=
  fun x ↦
    let c : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 2 3
    let r : Perm (Fin 6) := swap 0 2
    let t : Perm (Fin 6) := swap 4 5
    let d : Perm (Fin 6) := match x.1 with
      | DihedralGroup.r i => c ^ i.val
      | DihedralGroup.sr i => r * c ^ i.val
    d * t ^ (Multiplicative.toAdd x.2).val

private lemma sylowTwoFinSixFun_mul (x y : DihedralGroup 4 × Multiplicative (ZMod 2)) :
    sylowTwoFinSixFun (x * y) = sylowTwoFinSixFun x * sylowTwoFinSixFun y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma sylowTwoFinSixFun_inj : Function.Injective sylowTwoFinSixFun := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first | rfl | (exfalso; revert h; decide)

/-- Every subgroup of `Perm α` with `Fintype.card α = 6` and `16 ∣ Nat.card H` contains a
transposition. -/
theorem exists_isSwap_of_sixteen_dvd_card_six {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 6) {H : Subgroup (Perm α)} (hdvd : 16 ∣ Nat.card H) :
    ∃ g ∈ H, g.IsSwap := by
  let e : Fin 6 ≃ α := (Fintype.equivFinOfCardEq hα).symm
  let ψ : DihedralGroup 4 × Multiplicative (ZMod 2) →* Perm (Fin 6) :=
    MonoidHom.mk' sylowTwoFinSixFun sylowTwoFinSixFun_mul
  have hψ_inj : Function.Injective ψ := sylowTwoFinSixFun_inj
  have hQ0_card : Nat.card ψ.range = 16 := by
    let eQ0 : (DihedralGroup 4 × Multiplicative (ZMod 2)) ≃ ψ.range :=
      Equiv.ofBijective (fun x ↦ ⟨ψ x, x, rfl⟩)
        ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    rw [Nat.card_congr eQ0.symm, Nat.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, DihedralGroup.card,
      Fintype.card_multiplicative, ZMod.card]
  let φ : Perm (Fin 6) ≃* Perm α :=
    { toEquiv := Equiv.permCongr e
      map_mul' := fun _ _ ↦ by ext x; simp }
  let Q : Subgroup (Perm α) := ψ.range.map φ.toMonoidHom
  have hQcard : Nat.card Q = 16 := by
    rw [Nat.card_congr (ψ.range.equivMapOfInjective φ.toMonoidHom φ.injective).toEquiv.symm,
      hQ0_card]
  have hfac : (Fintype.card α).factorial.factorization 2 = 4 := by
    rw [hα, show (6 : ℕ).factorial = 2 ^ 4 * 45 by decide,
      Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
  have ht_val : ψ (DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)) = swap 4 5 := by decide
  have htQ : φ (swap 4 5) ∈ Q :=
    ⟨swap 4 5, ⟨(DihedralGroup.r 0, Multiplicative.ofAdd (1 : ZMod 2)), ht_val⟩, rfl⟩
  obtain ⟨g, hgH, hconj⟩ := exists_isConj_mem_of_card_sylow_dvd (H := H) (Q := Q) Nat.prime_two
    (by rw [hQcard, hfac]; rfl) (by rw [hQcard]; exact hdvd) htQ
  have ht_swap : (φ (swap 4 5)).IsSwap := by
    have : φ (swap 4 5) = swap (e 4) (e 5) := by
      ext x
      simp only [φ, MulEquiv.coe_mk, Equiv.permCongr_apply, Equiv.swap_apply_def, e.symm_apply_eq]
      split_ifs <;> simp
    rw [this]
    exact ⟨e 4, e 5, fun h ↦ by have := e.injective h; omega, rfl⟩
  obtain ⟨u, rfl⟩ := isConj_iff.mp hconj
  exact ⟨u * φ (swap 4 5) * u⁻¹, hgH, isSwap_iff_cycleType.mpr
    (by rw [cycleType_conj, ← isSwap_iff_cycleType]; exact ht_swap)⟩

end CycleExtraction

section PrimitivityAndOrbits

/-- A transitive subgroup `H ≤ Perm α` whose order is divisible by a prime `p` with
`Fintype.card α < 2 * p` is primitive on `α`. -/
theorem isPreprimitive_of_prime_dvd_card_gt_half {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} [MulAction.IsPretransitive H α] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α < 2 * p) (hdvd : p ∣ Nat.card H) :
    MulAction.IsPreprimitive H α := by
  classical
  refine ⟨fun {B} hB ↦ ?_⟩
  by_cases hne : B.Nonempty
  · have : Nonempty α := ⟨hne.some⟩
    have hdvd_card : B.ncard ∣ Nat.card α := hB.ncard_dvd_card hne
    have hpos : 0 < B.ncard := hne.ncard_pos
    obtain ⟨r, hr⟩ := hdvd_card
    have hcardα : Nat.card α = Fintype.card α := Nat.card_eq_fintype_card
    have hBfin : B.ncard = B.toFinset.card := by
      rw [Set.ncard_eq_toFinset_card' B]
    by_cases hB1 : B.ncard ≤ 1
    · left
      intro x hx y hy
      have : B.toFinset.card ≤ 1 := hBfin ▸ hB1
      exact Finset.card_le_one.mp this x (Set.mem_toFinset.mpr hx) y (Set.mem_toFinset.mpr hy)
    · by_cases hr1 : r ≤ 1
      · right
        have hr_pos : 0 < r := by
          by_contra h0
          have : r = 0 := by omega
          rw [this, mul_zero] at hr
          have := Nat.card_pos (α := α)
          omega
        have hr_eq : r = 1 := by omega
        rw [hr_eq, mul_one, hcardα, hBfin] at hr
        have huniv : B.toFinset = univ := Finset.eq_univ_of_card B.toFinset hr.symm
        ext x
        simpa [Set.mem_toFinset] using congrArg (x ∈ ·) huniv
      · exfalso
        have hb_lt : B.ncard < p := by nlinarith
        have hr_lt : r < p := by nlinarith
        have hB_eq : Nat.card B = B.ncard := Nat.card_coe_set_eq B
        have horb_eq : Nat.card (MulAction.orbit H B) = r := by
          have hmul := hB.ncard_block_mul_ncard_orbit_eq hne
          rw [Nat.card_coe_set_eq]
          have h1 : B.ncard * (MulAction.orbit H B).ncard = B.ncard * r := by
            rw [hmul, hr]
          exact Nat.eq_of_mul_eq_mul_left hpos h1
        have hfaith : FaithfulSMul H α :=
          ⟨fun h ↦ Subtype.ext (Equiv.ext fun x ↦ h x)⟩
        have hinj : Function.Injective (hB.toWreathProduct hne) :=
          (hB.toWreathProduct_injective_iff hne).mpr hfaith
        have hH_dvd :
            Nat.card H ∣ Nat.card (TauCeti.WreathProduct (Perm B) (MulAction.orbit H B)) :=
          Subgroup.card_dvd_of_injective _ hinj
        have hW_card :
            Nat.card (TauCeti.WreathProduct (Perm B) (MulAction.orbit H B)) =
              (B.ncard.factorial) ^ r * r.factorial := by
          rw [TauCeti.WreathProduct.card, Nat.card_perm, hB_eq, horb_eq]
        rw [hW_card] at hH_dvd
        have hp_dvd_prod : p ∣ B.ncard.factorial ^ r * r.factorial := hdvd.trans hH_dvd
        rcases hp.dvd_mul.mp hp_dvd_prod with hp1 | hp2
        · exact absurd (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hp1)) (by omega)
        · exact absurd (hp.dvd_factorial.mp hp2) (by omega)
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact Set.subsingleton_empty

/-- Restricting a subgroup `H ≤ Perm α` stabilizing a finset `s` to `Perm s`. -/
def restrictStabHom {α : Type*} (s : Finset α)
    (H : Subgroup (Perm α)) (hstab : ∀ g ∈ H, ∀ x, x ∈ s ↔ g x ∈ s) :
    H →* Perm s where
  toFun g := g.val.subtypePerm (fun x ↦ (hstab g.val g.property x).symm)
  map_one' := by ext ⟨x, hx⟩; rfl
  map_mul' g₁ g₂ := by ext ⟨x, hx⟩; rfl

/-- Coercing the action of `restrictStabHom s H hstab g` on `x : s` back to `α` agrees with
`g.1 x.1`. -/
@[simp, grind =]
lemma restrictStabHom_apply {α : Type*} (s : Finset α)
    (H : Subgroup (Perm α)) (hstab : ∀ g ∈ H, ∀ x, x ∈ s ↔ g x ∈ s)
    (g : H) (x : s) :
    (restrictStabHom s H hstab g x : α) = g.val x.val := rfl

/-- If a prime `p` satisfies `Fintype.card α < 2 * p` and `p ∣ Nat.card H`, then `H` has an orbit
`Δ : Finset α` with `p ≤ Δ.card` on which `H` acts primitively with restricted order divisible by
`p`. -/
theorem exists_orbit_primitive_of_prime_dvd_card_gt_half {α : Type*} [Fintype α]
    {H : Subgroup (Perm α)} {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α < 2 * p)
    (hdvd : p ∣ Nat.card H) :
    ∃ (Δ : Finset α) (hstab : ∀ g ∈ H, ∀ x, x ∈ Δ ↔ g x ∈ Δ),
      p ≤ Δ.card ∧
      MulAction.IsPreprimitive (restrictStabHom Δ H hstab).range Δ ∧
      p ∣ Nat.card (restrictStabHom Δ H hstab).range := by
  classical
  obtain ⟨g, hgH, hgc, hgsupp⟩ := exists_isCycle_of_prime_dvd_card_gt_half hp hcard hdvd
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hgsupp]; exact hp.pos)
  let Δ : Finset α := (MulAction.orbit H x₀).toFinset
  have hmemΔ : ∀ x, x ∈ Δ ↔ x ∈ MulAction.orbit H x₀ := fun x ↦ Set.mem_toFinset
  have hstab : ∀ h ∈ H, ∀ x, x ∈ Δ ↔ h x ∈ Δ := by
    intro h hh x
    rw [hmemΔ, hmemΔ]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨⟨h, hh⟩ * a, by dsimp only at ha ⊢; rw [mul_smul, ha]; rfl⟩,
      fun ⟨a, ha⟩ ↦ ⟨⟨h, hh⟩⁻¹ * a, by
        dsimp only at ha ⊢
        rw [mul_smul, ha]
        change h⁻¹ (h x) = x
        exact h.symm_apply_apply x⟩⟩
  have hsupp_sub : g.supportFinset ⊆ Δ := by
    intro y hy
    rw [hmemΔ]
    obtain ⟨k, hk⟩ := hgc.sameCycle (mem_supportFinset_iff.mp hx₀) (mem_supportFinset_iff.mp hy)
    exact ⟨⟨g ^ k, zpow_mem hgH k⟩, hk⟩
  have hp_le : p ≤ Δ.card := hgsupp ▸ Finset.card_le_card hsupp_sub
  let φ := restrictStabHom Δ H hstab
  have htrans : MulAction.IsPretransitive φ.range Δ := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
    rw [hmemΔ] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    refine ⟨⟨φ (b * a⁻¹), ⟨b * a⁻¹, rfl⟩⟩, Subtype.ext ?_⟩
    change ((b * a⁻¹ : H) : Perm α) ((a : Perm α) x₀) = (b : Perm α) x₀
    simp
  have hgp_dvd : p ∣ Nat.card φ.range := by
    have hord_g : orderOf (φ ⟨g, hgH⟩) = p := by
      have hg_ord : orderOf g = p := by rw [hgc.orderOf, hgsupp]
      have hdvd_ord : orderOf (φ ⟨g, hgH⟩) ∣ p := by
        rw [orderOf_dvd_iff_pow_eq_one, ← map_pow]
        have hgp1 : (⟨g, hgH⟩ : H) ^ p = 1 := Subtype.ext (by
          change g ^ p = 1; rw [← hg_ord, pow_orderOf_eq_one])
        rw [hgp1, map_one]
      rcases hp.eq_one_or_self_of_dvd _ hdvd_ord with h1 | hp_eq
      · exfalso
        have hφ1 : φ ⟨g, hgH⟩ = 1 := orderOf_eq_one_iff.mp h1
        have hx₀Δ : x₀ ∈ Δ := hsupp_sub hx₀
        have := Equiv.Perm.congr_fun hφ1 ⟨x₀, hx₀Δ⟩
        have hfix : g x₀ = x₀ := congrArg Subtype.val this
        exact (mem_supportFinset_iff.mp hx₀) hfix
      · exact hp_eq
    have hmem_ran : φ ⟨g, hgH⟩ ∈ φ.range := ⟨⟨g, hgH⟩, rfl⟩
    rw [← hord_g]
    have : orderOf (⟨φ ⟨g, hgH⟩, hmem_ran⟩ : φ.range) = orderOf (φ ⟨g, hgH⟩) :=
      (Subgroup.orderOf_coe (⟨φ ⟨g, hgH⟩, hmem_ran⟩ : φ.range)).symm
    rw [← this]
    exact orderOf_dvd_natCard _
  have hΔ_lt : Fintype.card Δ < 2 * p := by
    rw [Fintype.card_coe]
    exact lt_of_le_of_lt (card_le_univ Δ) hcard
  have hprim : MulAction.IsPreprimitive φ.range Δ :=
    isPreprimitive_of_prime_dvd_card_gt_half hp hΔ_lt hgp_dvd
  exact ⟨Δ, hstab, hp_le, hprim, hgp_dvd⟩

end PrimitivityAndOrbits

section AlternatingLifting

/-- **Alternating lifting**: if `K ≤ Perm α` stabilizes `S` with `5 ≤ Sᶜ.card` and
`S.card < Sᶜ.card`, and the restriction of `K` to `Sᶜ` contains `alternatingGroup ↥(Sᶜ)`,
then `K` contains every even permutation fixing `S` pointwise. -/
theorem alternating_fixer_le_of_restrict_ge {α : Type*} [Fintype α] [DecidableEq α]
    {K : Subgroup (Perm α)} {S : Finset α}
    (hstab : ∀ g ∈ K, ∀ x, x ∈ S ↔ g x ∈ S)
    (hd : 5 ≤ Sᶜ.card) (hkd : S.card < Sᶜ.card)
    (hA : alternatingGroup ↥(Sᶜ) ≤
      (restrictStabHom Sᶜ K (fun g hg x ↦ by simp [hstab g hg x])).range) :
    ∀ σ ∈ alternatingGroup α, (∀ x ∈ S, σ x = x) → σ ∈ K := by
  have hstabC : ∀ g ∈ K, ∀ x, x ∈ Sᶜ ↔ g x ∈ Sᶜ := fun g hg x ↦ by simp [hstab g hg x]
  let φC : K →* Perm ↥(Sᶜ) := restrictStabHom Sᶜ K hstabC
  let φS : K →* Perm S := restrictStabHom S K hstab
  let N : Subgroup (Perm ↥(Sᶜ)) := (φS.ker).map φC
  let M : Subgroup (alternatingGroup ↥(Sᶜ)) := N.subgroupOf (alternatingGroup ↥(Sᶜ))
  have hM_norm : M.Normal := by
    constructor
    intro a ha b
    change (b : Perm ↥(Sᶜ)) * (a : Perm ↥(Sᶜ)) * (b : Perm ↥(Sᶜ))⁻¹ ∈ N
    obtain ⟨kb, hkb⟩ := hA b.property
    obtain ⟨ka, hka_ker, hka_eq⟩ := ha
    refine ⟨kb * ka * kb⁻¹, ?_, by rw [map_mul, map_mul, map_inv, hkb, hka_eq]; rfl⟩
    exact MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hka_ker, mul_one, mul_inv_cancel])
  have hsimple : IsSimpleGroup (alternatingGroup ↥(Sᶜ)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact hd)
  rcases hM_norm.eq_bot_or_eq_top with hbot | htop
  · exfalso
    let L : Subgroup K := (alternatingGroup ↥(Sᶜ)).comap φC
    have hker_bot : L ⊓ φS.ker = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨g, hgK⟩ ⟨hgL, hgS⟩
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      ext x
      by_cases hx : x ∈ S
      · have := Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hgS) ⟨x, hx⟩
        exact congrArg Subtype.val this
      · have hmemM : (⟨φC ⟨g, hgK⟩, hgL⟩ : alternatingGroup ↥(Sᶜ)) ∈ M :=
          ⟨⟨g, hgK⟩, hgS, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmemM
        have hC1 : φC ⟨g, hgK⟩ = 1 := congrArg Subtype.val hmemM
        have := Equiv.Perm.congr_fun hC1 ⟨x, Finset.mem_compl.mpr hx⟩
        exact congrArg Subtype.val this
    have hL_inj : Function.Injective (φS.comp L.subtype) := by
      rw [injective_iff_map_eq_one]
      intro x hx
      have hx_mem : (x : K) ∈ L ⊓ φS.ker := ⟨x.property, hx⟩
      rw [hker_bot, Subgroup.mem_bot] at hx_mem
      exact Subtype.ext hx_mem
    have hL_surj : Function.Surjective (fun x : L ↦
        (⟨φC x.val, x.property⟩ : alternatingGroup ↥(Sᶜ))) := by
      intro y
      obtain ⟨k, hk⟩ := hA y.property
      exact ⟨⟨k, by change φC k ∈ alternatingGroup ↥(Sᶜ); rw [hk]; exact y.property⟩, Subtype.ext
          hk⟩
    have hcard_le1 : Nat.card (alternatingGroup ↥(Sᶜ)) ≤ Nat.card L :=
      Nat.card_le_card_of_surjective _ hL_surj
    have hcard_le2 : Nat.card L ≤ Nat.card (Perm S) :=
      Nat.card_le_card_of_injective _ hL_inj
    have hcard_A : 2 * Nat.card (alternatingGroup ↥(Sᶜ)) = Sᶜ.card.factorial := by
      have hnt : Nontrivial ↥(Sᶜ) := Fintype.one_lt_card_iff_nontrivial.mp
        (by rw [Fintype.card_coe]; omega)
      have hidx := alternatingGroup.index_eq_two (α := ↥(Sᶜ))
      have hmul := Subgroup.card_mul_index (alternatingGroup ↥(Sᶜ))
      rw [hidx, mul_comm, Nat.card_perm, Nat.card_eq_fintype_card (α := ↥(Sᶜ)),
        Fintype.card_coe] at hmul
      exact hmul
    have hcard_S : Nat.card (Perm S) = S.card.factorial := by
      rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hlt : 2 * S.card.factorial < Sᶜ.card.factorial := by
      have h1 : S.card.factorial ∣ (Sᶜ.card - 1).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hpos : 0 < (Sᶜ.card - 1).factorial := Nat.factorial_pos _
      have h2 : S.card.factorial ≤ (Sᶜ.card - 1).factorial := Nat.le_of_dvd hpos h1
      have h3 : Sᶜ.card.factorial = Sᶜ.card * (Sᶜ.card - 1).factorial := by
        cases h : Sᶜ.card with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      nlinarith
    omega
  · intro σ hσA hσfix
    have hσstab : ∀ x, x ∈ Sᶜ ↔ σ x ∈ Sᶜ := by
      intro x
      simp only [Finset.mem_compl, not_iff_not]
      refine ⟨fun hx ↦ (hσfix x hx).symm ▸ hx, fun hσx ↦ ?_⟩
      have h1 : σ (σ x) = σ x := hσfix (σ x) hσx
      exact (σ.injective h1) ▸ hσx
    let τ : Perm ↥(Sᶜ) := σ.subtypePerm (fun x ↦ (hσstab x).symm)
    have hτ_eq : σ = Equiv.Perm.ofSubtype τ := by
      ext x
      by_cases hx : x ∈ Sᶜ
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hx]; rfl
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ hx]
        exact hσfix x (by simpa using hx)
    have hτA : τ ∈ alternatingGroup ↥(Sᶜ) := by
      rw [mem_alternatingGroup] at hσA ⊢
      rwa [hτ_eq, Equiv.Perm.sign_ofSubtype] at hσA
    have hτN : τ ∈ N := by
      have : (⟨τ, hτA⟩ : alternatingGroup ↥(Sᶜ)) ∈ M := htop ▸ Subgroup.mem_top _
      exact this
    obtain ⟨⟨k, hkK⟩, hk_ker, hk_eq⟩ := hτN
    have hk_eq_σ : k = σ := by
      ext x
      by_cases hx : x ∈ S
      · rw [hσfix x hx]
        have := Equiv.Perm.congr_fun (MonoidHom.mem_ker.mp hk_ker) ⟨x, hx⟩
        exact congrArg Subtype.val this
      · have hxC : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        have := Equiv.Perm.congr_fun hk_eq ⟨x, hxC⟩
        exact congrArg Subtype.val this
    exact hk_eq_σ ▸ hkK

/-- For any finset `S : Finset (Fin n)` with `S.card = k`, there exists `π : Perm (Fin n)` mapping
`S` onto `{i : Fin n | i.val < k}`. -/
theorem exists_perm_image_eq_initial {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ π : Perm (Fin n), ∀ i : Fin n, i ∈ S ↔ (π i).val < k := by
  let T : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < k)
  have hkn : k ≤ n := hS ▸ (card_le_univ S).trans (by simp)
  have hTcard : T.card = k := by
    let f : Fin k ↪ Fin n :=
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hTeq : T = univ.map f := by
      ext i
      simp only [T, mem_filter, mem_univ, true_and, mem_map, f]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hTeq, card_map, card_univ, Fintype.card_fin]
  have hS_eq : Fintype.card S = Fintype.card T := by
    rw [Fintype.card_coe, Fintype.card_coe, hS, hTcard]
  have hSc_eq : Fintype.card (Sᶜ : Finset (Fin n)) = Fintype.card (Tᶜ : Finset (Fin n)) := by
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl, hS, hTcard]
  let e₁ : {x : Fin n // x ∈ S} ≃ {x : Fin n // x ∈ T} := Fintype.equivOfCardEq hS_eq
  let e₂ : {x : Fin n // x ∉ S} ≃ {x : Fin n // x ∉ T} :=
    (Equiv.subtypeEquivRight fun x ↦ by simp).trans
      ((Fintype.equivOfCardEq hSc_eq).trans (Equiv.subtypeEquivRight fun x ↦ by simp))
  let π : Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨π, fun i ↦ ?_⟩
  by_cases hi : i ∈ S
  · have hπi : π i = (e₁ ⟨i, hi⟩).val := by simp [π, hi]
    have hmemT : π i ∈ T := hπi ▸ (e₁ ⟨i, hi⟩).property
    simp only [T, mem_filter, mem_univ, true_and] at hmemT
    exact ⟨fun _ ↦ hmemT, fun _ ↦ hi⟩
  · have hπi : π i = (e₂ ⟨i, hi⟩).val := by simp [π, hi]
    have hnotT : π i ∉ T := hπi ▸ (e₂ ⟨i, hi⟩).property
    simp only [T, mem_filter, mem_univ, true_and] at hnotT
    exact ⟨fun h ↦ (hi h).elim, fun h ↦ (hnotT h).elim⟩

end AlternatingLifting

section FactorizationHelpers

/-- If `3 ≤ n`, `alternatingGroup (Fin n) ≤ G`, `H` and `K` form a factorization of `G`, and `K`
stabilizes a `k`-subset `S₀`, then `H` acts transitively on all `k`-subsets of `Fin n`. -/
theorem isKHomogeneous_of_stabilizes_of_factorization {n k : ℕ} (hn : 3 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S₀ : Finset (Fin n)} (hS₀ : S₀.card = k) (hKstab : ∀ σ ∈ K, S₀.image σ = S₀) :
    ∀ s t : Finset (Fin n), s.card = k → t.card = k → ∃ σ ∈ H, s.image σ = t := by
  have hGtrans : ∀ u v : Finset (Fin n), u.card = k → v.card = k → ∃ g ∈ G, u.image g = v := by
    intro u v hu hv
    have hu_eq : Fintype.card u = Fintype.card v := by
      rw [Fintype.card_coe, Fintype.card_coe, hu, hv]
    have huc_eq : Fintype.card (uᶜ : Finset (Fin n)) = Fintype.card (vᶜ : Finset (Fin n)) := by
      rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl, hu, hv]
    let e₁ : {x : Fin n // x ∈ u} ≃ {x : Fin n // x ∈ v} := Fintype.equivOfCardEq hu_eq
    let e₂ : {x : Fin n // x ∉ u} ≃ {x : Fin n // x ∉ v} :=
      (Equiv.subtypeEquivRight fun x ↦ by simp).trans
        ((Fintype.equivOfCardEq huc_eq).trans (Equiv.subtypeEquivRight fun x ↦ by simp))
    let π : Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ u)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ v)))
    have hπimg : u.image π = v := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have : π x = (e₁ ⟨x, hx⟩).val := by simp [π, hx]
        exact this ▸ (e₁ ⟨x, hx⟩).property
      · intro hy
        refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
        have hmem := (e₁.symm ⟨y, hy⟩).property
        simp [π, hmem]
    by_cases hsign : sign π = 1
    · exact ⟨π, hAG (mem_alternatingGroup.mpr hsign), hπimg⟩
    · by_cases h2 : 2 ≤ v.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < v.card)
        let π' : Perm (Fin n) := swap a b * π
        have hsign' : sign π' = 1 := by
          rw [map_mul, sign_swap hab]
          rcases Int.units_eq_one_or (sign π) with h1 | hm1
          · exact (hsign h1).elim
          · rw [hm1]; decide
        have himg' : u.image π' = v := by
          rw [show u.image π' = (u.image π).image (swap a b) by
            ext x; simp [π', Finset.mem_image], hπimg]
          ext y
          simp only [mem_image]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, hx, rfl⟩
            by_cases hxa : x = a
            · rw [hxa, swap_apply_left]; exact hb
            · by_cases hxb : x = b
              · rw [hxb, swap_apply_right]; exact ha
              · rw [swap_apply_of_ne_of_ne hxa hxb]; exact hx
          · intro hy
            refine ⟨swap a b y, ?_, swap_apply_self a b y⟩
            by_cases hya : y = a
            · rw [hya, swap_apply_left]; exact hb
            · by_cases hyb : y = b
              · rw [hyb, swap_apply_right]; exact ha
              · rw [swap_apply_of_ne_of_ne hya hyb]; exact hy
        exact ⟨π', hAG (mem_alternatingGroup.mpr hsign'), himg'⟩
      · have h2c : 2 ≤ vᶜ.card := by
          have := card_compl_add_card v
          rw [Fintype.card_fin] at this
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < vᶜ.card)
        rw [mem_compl] at ha hb
        let π' : Perm (Fin n) := swap a b * π
        have hsign' : sign π' = 1 := by
          rw [map_mul, sign_swap hab]
          rcases Int.units_eq_one_or (sign π) with h1 | hm1
          · exact (hsign h1).elim
          · rw [hm1]; decide
        have himg' : u.image π' = v := by
          rw [show u.image π' = (u.image π).image (swap a b) by
            ext x; simp [π', Finset.mem_image], hπimg]
          ext y
          simp only [mem_image]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, hx, rfl⟩
            have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
            have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
            rw [swap_apply_of_ne_of_ne hxa hxb]
            exact hx
          · intro hy
            have hya : y ≠ a := fun h ↦ ha (h ▸ hy)
            have hyb : y ≠ b := fun h ↦ hb (h ▸ hy)
            exact ⟨y, hy, swap_apply_of_ne_of_ne hya hyb⟩
        exact ⟨π', hAG (mem_alternatingGroup.mpr hsign'), himg'⟩
  have hfromS₀ : ∀ u : Finset (Fin n), u.card = k → ∃ h ∈ H, S₀.image h = u := by
    intro u hu
    obtain ⟨g, hgG, hgimg⟩ := hGtrans S₀ u hS₀ hu
    obtain ⟨⟨h, hhG⟩, hhH, ⟨k', hk'G⟩, hk'K, hmul⟩ := hFact.exists_mul_eq ⟨g, hgG⟩
    have hmul' : h * k' = g := congrArg Subtype.val hmul
    refine ⟨h, hhH, ?_⟩
    calc S₀.image h = (S₀.image k').image h := by rw [hKstab k' hk'K]
      _ = S₀.image (h * k') := by ext x; simp [Finset.mem_image]
      _ = u := by rw [hmul', hgimg]
  intro s t hs ht
  obtain ⟨h₁, hh₁, h1img⟩ := hfromS₀ s hs
  obtain ⟨h₂, hh₂, h2img⟩ := hfromS₀ t ht
  refine ⟨h₂ * h₁⁻¹, mul_mem hh₂ (inv_mem hh₁), ?_⟩
  rw [← h1img]
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    rw [← h2img, mem_image]
    exact ⟨z, hz, by simp⟩
  · intro hy
    rw [← h2img, mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨h₁ z, ⟨z, hz, rfl⟩, by simp⟩

/-- The setwise stabilizer of a finset `S : Finset α` in `Perm α`. -/
def finsetStab {α : Type*} (S : Finset α) : Subgroup (Perm α) where
  carrier := {σ | ∀ x, x ∈ S ↔ σ x ∈ S}
  one_mem' _ := Iff.rfl
  mul_mem' h₁ h₂ x := (h₂ x).trans (h₁ _)
  inv_mem' {σ} h₁ x := by
    have := h₁ (σ⁻¹ x); simpa using this.symm

/-- A permutation belongs to `finsetStab S` if and only if it preserves membership in `S`. -/
@[simp, grind =]
lemma mem_finsetStab_iff {α : Type*} (S : Finset α) (σ : Perm α) :
    σ ∈ finsetStab S ↔ ∀ x, x ∈ S ↔ σ x ∈ S := Iff.rfl

/-- A permutation in `finsetStab S` fixes `S` setwise as a finset image. -/
lemma image_eq_self_of_mem_finsetStab {α : Type*} [DecidableEq α] {S : Finset α} {σ : Perm α}
    (h : σ ∈ finsetStab S) : S.image σ = S := by
  ext y
  simp only [mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h x).mp hx,
    fun hy ↦ ⟨σ⁻¹ y, (h (σ⁻¹ y)).mpr (by simpa using hy), by simp⟩⟩

/-- Dedekind modular restriction: if `H, K ≤ G ≤ Perm α` satisfy `(H.subgroupOf G).IsFactorization
(K.subgroupOf G)` and `H ≤ finsetStab S`, then `G ⊓ finsetStab S` factorizes into `H` and
`K ⊓ finsetStab S`. -/
theorem dedekind_finsetStab_factorization {α : Type*}
    {G H K : Subgroup (Perm α)}
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {S : Finset α} (hHstab : H ≤ finsetStab S) :
    (H.subgroupOf (G ⊓ finsetStab S)).IsFactorization
      ((K ⊓ finsetStab S).subgroupOf (G ⊓ finsetStab S)) := by
  rw [Subgroup.isFactorization_iff_exists_mul_eq]
  rintro ⟨g, hgG, hgS⟩
  obtain ⟨⟨h, hhG⟩, hhH, ⟨k, hkG⟩, hkK, hmul⟩ := hFact.exists_mul_eq ⟨g, hgG⟩
  have hmul' : h * k = g := congrArg Subtype.val hmul
  have hkS : k ∈ finsetStab S := by
    have hk_eq : k = h⁻¹ * g := by rw [← hmul', inv_mul_cancel_left]
    rw [hk_eq]
    exact mul_mem (inv_mem (hHstab hhH)) hgS
  exact ⟨⟨h, hhG, hHstab hhH⟩, hhH, ⟨k, hkG, hkS⟩, ⟨hkK, hkS⟩, Subtype.ext hmul'⟩

/-- If `alternatingGroup α ≤ G`, then restricting `G ⊓ finsetStab S` to `Perm S` contains
`alternatingGroup S`. -/
theorem alternatingGroup_le_range_restrictStabHom_finsetStab {α : Type*} [Fintype α]
    [DecidableEq α] {G : Subgroup (Perm α)} (hAG : alternatingGroup α ≤ G) (S : Finset α) :
    alternatingGroup S ≤
      (restrictStabHom S (G ⊓ finsetStab S) (fun _ hg ↦ hg.2)).range := by
  intro τ hτ
  let σ : Perm α := Equiv.Perm.ofSubtype τ
  have hσA : σ ∈ alternatingGroup α := by
    rw [mem_alternatingGroup] at hτ ⊢
    simpa [σ] using hτ
  have hσS : σ ∈ finsetStab S := by
    intro x
    by_cases hx : x ∈ S
    · exact ⟨fun _ ↦ by
        have : σ x = (τ ⟨x, hx⟩ : α) := Equiv.Perm.ofSubtype_apply_of_mem τ hx
        exact this ▸ (τ ⟨x, hx⟩).property, fun _ ↦ hx⟩
    · have : σ x = x := Equiv.Perm.ofSubtype_apply_of_not_mem τ hx
      rw [this]
  refine ⟨⟨σ, hAG hσA, hσS⟩, ?_⟩
  ext ⟨x, hx⟩
  exact Equiv.Perm.ofSubtype_apply_of_mem τ hx

/-- Cardinality product identity for a factorization `G = H * K` of subgroups of `Perm α`. -/
theorem card_mul_card_inf_of_factorization {α : Type*}
    {G H K : Subgroup (Perm α)} (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G)) :
    Nat.card H * Nat.card K = Nat.card G * Nat.card ↥(H ⊓ K) := by
  have h := hFact.card_mul_card_inf
  have hH : Nat.card (H.subgroupOf G) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHG).toEquiv
  have hK : Nat.card (K.subgroupOf G) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKG).toEquiv
  have hHK : Nat.card ↥(H.subgroupOf G ⊓ K.subgroupOf G) = Nat.card ↥(H ⊓ K) := by
    have heq : H.subgroupOf G ⊓ K.subgroupOf G = (H ⊓ K).subgroupOf G := rfl
    rw [heq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans hHG)).toEquiv
  rw [hH, hK, hHK] at h
  exact h.symm

/-- For a factorization `G = H * K`, `Nat.card G ∣ Nat.card H * Nat.card K`. -/
theorem card_dvd_mul_card_of_factorization {α : Type*}
    {G H K : Subgroup (Perm α)} (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G)) :
    Nat.card G ∣ Nat.card H * Nat.card K :=
  ⟨Nat.card ↥(H ⊓ K), card_mul_card_inf_of_factorization hHG hKG hFact⟩

/-- For a factorization `G = H * K` with `alternatingGroup (Fin n) ≤ G` (`4 ≤ n`) and any prime
`p ≤ n`, either `p ∣ Nat.card H` or `p ∣ Nat.card K`. -/
theorem prime_dvd_card_or_of_factorization {n : ℕ} (hn : 4 ≤ n)
    {G H K : Subgroup (Perm (Fin n))} (hAG : alternatingGroup (Fin n) ≤ G)
    (hHG : H ≤ G) (hKG : K ≤ G)
    (hFact : (H.subgroupOf G).IsFactorization (K.subgroupOf G))
    {p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ Nat.card H ∨ p ∣ Nat.card K := by
  have hA_dvd : Nat.card (alternatingGroup (Fin n)) ∣ Nat.card H * Nat.card K :=
    (Subgroup.card_dvd_of_le hAG).trans (card_dvd_mul_card_of_factorization hHG hKG hFact)
  have hnt : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  have h2A : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have hidx := alternatingGroup.index_eq_two (α := Fin n)
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
    rw [hidx, mul_comm, Nat.card_perm, Nat.card_fin] at hmul
    exact hmul
  have hp_dvd_A : p ∣ Nat.card (alternatingGroup (Fin n)) := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h4 : 4 ∣ n.factorial :=
        (by decide : (4 : ℕ) ∣ (4 : ℕ).factorial).trans (Nat.factorial_dvd_factorial hn)
      rw [← h2A] at h4
      obtain ⟨m, hm⟩ := h4
      exact ⟨m, by omega⟩
    · have hp_fac : p ∣ n.factorial := (Nat.Prime.dvd_factorial hp).mpr hpn
      rw [← h2A] at hp_fac
      exact (hp.dvd_mul.mp hp_fac).resolve_left (fun h2 ↦ by
        have := Nat.le_of_dvd (by decide) h2
        have := hp.two_le
        omega)
  exact hp.dvd_mul.mp (hp_dvd_A.trans hA_dvd)

end FactorizationHelpers

end Equiv.Perm
