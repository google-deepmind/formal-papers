module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.LinearAlgebra.QuadraticForm.FiniteTraceTransfer
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# Type II Partial Difference Sets from Nondegenerate Quadrics in All Characteristics

This module formalizes Ma's theorem (Ma 1994, Theorem 2.6) constructing Type II regular partial
difference sets from the nonzero isotropic vectors of a nondegenerate quadratic form
`Q : V → K` on an even-dimensional vector space (`Module.finrank K V = 2 * m`, `1 ≤ m`) over an
arbitrary finite field `K` of order `q := Fintype.card K` (in all characteristics, including
characteristic `2`), proved entirely under standard Lean axioms.

Given `Q : QuadraticForm K V`, define the punctured quadric finset
`Finset.quadricZeroFinset Q := {v : V | v ≠ 0 ∧ Q v = 0}`.
When `Q` is nondegenerate with `Module.finrank K V = 2 * m` (`1 ≤ m`) and finite quadric sign
`ε := Q.finiteQuadricSign ∈ {1, -1}`, we establish:

1. **Cardinality and difference multiplicities**:
   - `(#(quadricZeroFinset Q) : ℤ) = q ^ (2 * m - 1) + ε * q ^ (m - 1) * (q - 1) - 1`.
   - For every nonzero `d ∈ V`,
     `addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d` equals
     `q ^ (2 * m - 2) + ε * q ^ (m - 1) * (q - 1) - 2` when `Q d = 0` and
     `q ^ (2 * m - 2) + ε * q ^ (m - 1)` when `Q d ≠ 0`.
2. **Type II partial difference set theorem** (`Finset.isTypeIIPDS_quadricZeroFinset` and natural-
   number specializations):
   - For `2 ≤ m` or `ε = 1`, `quadricZeroFinset Q` is a Type II regular PDS in `(V, +)` with
     parameters `(q ^ (2 * m), k, l, μ)` and discriminant `(q ^ m) ^ 2`.
   - When `m = 1` (`Module.finrank K V = 2`) and `ε = -1`, `Q` is anisotropic, so
     `quadricZeroFinset Q = ∅` is a degenerate Type II regular `(q ^ 2, 0, 0, 0)`-PDS.
3. **Concrete witnesses**: explicit Type II quadric PDSs in both characteristic `2` and odd
   characteristic (`ZMod 2` and `ZMod 3`), for both signs `ε = 1` and `ε = -1`.

## Main declarations

- `Finset.quadricZeroFinset`, `Finset.quadricZeroFinset_def`, `Finset.mem_quadricZeroFinset_iff`,
  `Finset.zero_notMem_quadricZeroFinset`, `Finset.isNegClosed_quadricZeroFinset`,
  `Finset.quadricZeroFinset_eq_empty_of_anisotropic`.
- `Finset.card_quadricZeroFinset_int`,
  `Finset.addDiffCount_quadricZeroFinset_of_eq_zero`,
  `Finset.addDiffCount_quadricZeroFinset_of_ne_zero`.
- `Finset.quadricZeroFinset_params_nonneg`, `Finset.pdsDiscriminant_quadricZeroFinset`,
  `Finset.isPartialDifferenceSet_quadricZeroFinset`,
  `Finset.isRegularPDS_quadricZeroFinset`, `Finset.isTypeIIPDS_quadricZeroFinset`.
- `Finset.isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_one`,
  `Finset.isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_neg_one`,
  `Finset.isTypeIIPDS_quadricZeroFinset_of_finrank_two_neg_one`.

## References

* James A. Davis, Sophie Huczynska, Laura Johnson, John Polhill, *Denniston partial difference
  sets exist in the odd prime case*, arXiv:2311.00512 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-! ### 1. The Punctured Quadric Zero Finset and Basic Properties -/

section Basic

variable {K V : Type*}

/-- The finset of nonzero isotropic vectors `{v : V | v ≠ 0 ∧ Q v = 0}` of a quadratic form
`Q : QuadraticForm K V`. -/
def quadricZeroFinset [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype V]
    [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V) : Finset V :=
  Finset.univ.filter fun v ↦ v ≠ 0 ∧ Q v = 0

/-- Definitional unfolding of `Finset.quadricZeroFinset`. -/
lemma quadricZeroFinset_def [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype V]
    [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V) :
    quadricZeroFinset Q = Finset.univ.filter fun v ↦ v ≠ 0 ∧ Q v = 0 := by rfl

/-- Membership characterization for `Finset.quadricZeroFinset`. -/
@[simp, grind =]
lemma mem_quadricZeroFinset_iff [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype V]
    [DecidableEq V] [DecidableEq K] {Q : QuadraticForm K V} {v : V} :
    v ∈ quadricZeroFinset Q ↔ v ≠ 0 ∧ Q v = 0 := by
  rw [quadricZeroFinset_def, mem_filter, and_iff_right (mem_univ v)]

/-- Zero does not belong to `Finset.quadricZeroFinset Q`. -/
lemma zero_notMem_quadricZeroFinset [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype V]
    [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V) :
    (0 : V) ∉ quadricZeroFinset Q := by
  simp

/-- For any quadratic form on a module over a commutative ring, `Finset.quadricZeroFinset Q` is
negation-closed. -/
theorem isNegClosed_quadricZeroFinset [CommRing K] [AddCommGroup V] [Module K V] [Fintype V]
    [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V) :
    (quadricZeroFinset Q).IsNegClosed := by
  intro v hv
  rw [mem_quadricZeroFinset_iff] at hv ⊢
  exact ⟨neg_ne_zero.mpr hv.1, by simp [hv.2]⟩

/-- The punctured quadric zero finset of an anisotropic quadratic form is empty. -/
theorem quadricZeroFinset_eq_empty_of_anisotropic [CommSemiring K] [AddCommMonoid V] [Module K V]
    [Fintype V] [DecidableEq V] [DecidableEq K] {Q : QuadraticForm K V} (hQ : Q.Anisotropic) :
    quadricZeroFinset Q = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    rw [mem_quadricZeroFinset_iff] at hv
    exact hv.1 (hQ v hv.2)

end Basic

/-! ### 2. Cardinality and Difference Multiplicities -/

section Counting

private lemma card_quadricZeroFinset_eq_sub_one {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V) :
    (#(quadricZeroFinset Q) : ℤ) =
      (((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card : ℤ) - 1 := by
  have herase : ((Finset.univ : Finset V).filter fun v ↦ Q v = 0).erase 0 =
      quadricZeroFinset Q := by
    ext v
    simp [mem_quadricZeroFinset_iff]
  have h0 : (0 : V) ∈ (Finset.univ : Finset V).filter fun v ↦ Q v = 0 := by
    simp [map_zero Q]
  rw [← herase, card_erase_of_mem h0]
  have hpos : 1 ≤ ((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card :=
    card_pos.mpr ⟨0, h0⟩
  zify [hpos]

/-- Integer-valued cardinality of `Finset.quadricZeroFinset Q` for a nondegenerate quadratic form
on a `2 * m`-dimensional vector space (`1 ≤ m`) over a finite field `K`. -/
theorem card_quadricZeroFinset_int {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) :
    (#(quadricZeroFinset Q) : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1 := by
  rw [card_quadricZeroFinset_eq_sub_one,
    QuadraticMap.card_filter_eq_zero_of_finiteQuadricSign Q hQ hm hV]

private lemma addDiffCount_quadricZeroFinset_eq_card_filter {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (d : V) :
    addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d =
      #((Finset.univ : Finset V).filter fun v ↦
        v ≠ 0 ∧ v + d ≠ 0 ∧ Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d) := by
  rw [addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product, mem_quadricZeroFinset_iff, mem_quadricZeroFinset_iff] at hp
    rcases hp with ⟨⟨⟨ha0, haQ⟩, ⟨hb0, hbQ⟩⟩, hab⟩
    have ha_eq : a = b + d := by rw [← hab]; abel
    subst ha_eq
    have hpol : QuadraticMap.polar Q d b = -Q d := by
      rw [QuadraticMap.map_add Q, hbQ, zero_add, QuadraticMap.polar_comm] at haQ
      exact eq_neg_of_add_eq_zero_right haQ
    exact mem_filter.mpr ⟨mem_univ b, hb0, ha0, hbQ, hpol⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
    rw [mem_filter] at hp₁ hp₂
    have ha : a₁ = a₂ := by
      calc a₁ = (a₁ - b₁) + b₁ := (sub_add_cancel a₁ b₁).symm
      _ = d + b₁ := by rw [hp₁.2]
      _ = (a₂ - b₁) + b₁ := by rw [hp₂.2]
      _ = a₂ := sub_add_cancel a₂ b₁
    exact Prod.ext ha rfl
  · intro v hv
    rw [mem_filter] at hv
    rcases hv with ⟨_, hv0, hvd0, hvQ, hvpol⟩
    refine ⟨(v + d, v), mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩, rfl⟩
    · refine mem_quadricZeroFinset_iff.mpr ⟨hvd0, ?_⟩
      rw [QuadraticMap.map_add Q, hvQ, zero_add, QuadraticMap.polar_comm, hvpol, add_neg_cancel]
    · exact mem_quadricZeroFinset_iff.mpr ⟨hv0, hvQ⟩
    · simp only [add_sub_cancel_left]

private lemma addDiffCount_quadricZeroFinset_add_two_of_eq_zero {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) {d : V} (hd : d ≠ 0) (hdQ : Q d = 0) :
    addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d + 2 =
      #((Finset.univ : Finset V).filter fun v ↦
        Q v = 0 ∧ QuadraticMap.polar Q d v = 0) := by
  rw [addDiffCount_quadricZeroFinset_eq_card_filter]
  set S : Finset V := (Finset.univ : Finset V).filter fun v ↦
    v ≠ 0 ∧ v + d ≠ 0 ∧ Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d
  set T : Finset V := (Finset.univ : Finset V).filter fun v ↦
    Q v = 0 ∧ QuadraticMap.polar Q d v = 0
  set E : Finset V := ({0, -d} : Finset V)
  have hE_card : #E = 2 := card_pair (Ne.symm (neg_ne_zero.mpr hd))
  have hdisj : Disjoint S E := by
    rw [disjoint_left]
    intro v hvS hvE
    rw [mem_filter] at hvS
    rcases mem_insert.mp hvE with rfl | hvE'
    · exact hvS.2.1 rfl
    · rw [mem_singleton] at hvE'; subst hvE'; exact hvS.2.2.1 (neg_add_cancel d)
  have hunion : S ∪ E = T := by
    ext v
    simp only [S, T, E, mem_union, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      hdQ, neg_zero]
    constructor
    · rintro (⟨_, _, hvQ, hvpol⟩ | rfl | rfl)
      · exact ⟨hvQ, hvpol⟩
      · exact ⟨map_zero Q, QuadraticMap.polar_zero_right Q d⟩
      · exact ⟨by simp [hdQ], by simp [QuadraticMap.polar_neg_right, QuadraticMap.polar_self,
          hdQ]⟩
    · rintro ⟨hvQ, hvpol⟩
      by_cases hv0 : v = 0
      · exact Or.inr (Or.inl hv0)
      · by_cases hvd : v + d = 0
        · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hvd))
        · exact Or.inl ⟨hv0, hvd, hvQ, hvpol⟩
  rw [← hE_card, ← card_union_of_disjoint hdisj, hunion]

private lemma card_filter_eq_zero_and_polar_eq_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) {d : V} (hd : d ≠ 0) (hdQ : Q d = 0) :
    (((Finset.univ : Finset V).filter fun v ↦
        Q v = 0 ∧ QuadraticMap.polar Q d v = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hker : Q.polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q) ⟨m, by omega⟩).mpr hQ)
  obtain ⟨y, hyQ, hdy⟩ := QuadraticMap.exists_hyperbolicPartner hker hd hdQ
  set H : Submodule K V := Submodule.span K ({d, y} : Set V)
  set W : Submodule K V := LinearMap.BilinForm.orthogonal Q.polarBilin H
  have hcompl := QuadraticMap.isCompl_orthogonal_span_hyperbolicPair hdQ hyQ hdy
  have hWker := QuadraticMap.ker_polarBilin_restrict_orthogonal_hyperbolicPair hker hdQ hyQ hdy
  have hHfin := QuadraticMap.finrank_span_hyperbolicPair hdQ hyQ hdy
  have hWfin_sum : Module.finrank K H + Module.finrank K W = Module.finrank K V :=
    Submodule.finrank_add_eq_of_isCompl hcompl
  rw [hHfin, hV] at hWfin_sum
  have : Finite W := Finite.of_injective Subtype.val Subtype.coe_injective
  let : Fintype W := Fintype.ofFinite W
  have hd_mem : d ∈ H := Submodule.subset_span (by simp)
  have hdd : QuadraticMap.polar Q d d = 0 := by rw [QuadraticMap.polar_self, hdQ, smul_zero]
  have hbij :
      ((Finset.univ : Finset V).filter fun v ↦ Q v = 0 ∧ QuadraticMap.polar Q d v = 0).card =
        ((Finset.univ : Finset K) ×ˢ
          ((Finset.univ : Finset W).filter fun w : W ↦ (Q.restrict W) w = 0)).card := by
    refine (Finset.card_bij (fun (aw : K × W) _ ↦ aw.1 • d + (aw.2 : V)) ?_ ?_ ?_).symm
    · rintro ⟨a, w⟩ haw
      rw [mem_product, mem_filter] at haw
      have hw_orth : QuadraticMap.polar Q d (w : V) = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp w.property d hd_mem
      have hQv : Q (a • d + (w : V)) = 0 := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, hdQ, smul_zero, zero_add,
          QuadraticMap.polar_smul_left, hw_orth, smul_zero, add_zero]
        exact haw.2.2
      have hpol : QuadraticMap.polar Q d (a • d + (w : V)) = 0 := by
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, hdd, hw_orth,
          smul_zero, add_zero]
      exact mem_filter.mpr ⟨mem_univ _, hQv, hpol⟩
    · rintro ⟨a₁, w₁⟩ _ ⟨a₂, w₂⟩ _ heq
      have hdiff : (a₁ - a₂) • d = ((w₂ - w₁ : W) : V) := by
        simp only [Submodule.coe_sub, sub_smul]
        rw [sub_eq_sub_iff_add_eq_add, add_comm (w₂ : V)]
        exact heq
      have hbot : (a₁ - a₂) • d ∈ H ⊓ W :=
        Submodule.mem_inf.mpr ⟨Submodule.smul_mem H _ hd_mem, hdiff ▸ (w₂ - w₁).property⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot, smul_eq_zero] at hbot
      have ha : a₁ = a₂ := sub_eq_zero.mp (hbot.resolve_right hd)
      subst ha
      exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
    · intro v hv
      rw [mem_filter] at hv
      obtain ⟨h, hh, w, hw, hsum⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := v))
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
      have hw_orth : QuadraticMap.polar Q d w = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp hw d hd_mem
      have hb : b = 0 := by
        have hvpol := hv.2.2
        rw [← hsum, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
          QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, hdd, hdy, hw_orth,
          smul_zero, smul_eq_mul, mul_one, zero_add, add_zero] at hvpol
        exact hvpol
      subst hb
      rw [zero_smul, add_zero] at hsum
      have hwQ : (Q.restrict W) ⟨w, hw⟩ = 0 := by
        change Q w = 0
        have hvQ := hv.2.1
        rw [← hsum, QuadraticMap.map_add Q, QuadraticMap.map_smul, hdQ, smul_zero, zero_add,
          QuadraticMap.polar_smul_left, hw_orth, smul_zero, add_zero] at hvQ
        exact hvQ
      exact ⟨(a, ⟨w, hw⟩), mem_product.mpr ⟨mem_univ a, mem_filter.mpr ⟨mem_univ _, hwQ⟩⟩, hsum⟩
  rw [hbij, card_product, card_univ]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hWfin0 : Module.finrank K W = 0 := by omega
    have hWbot : W = ⊥ := Submodule.finrank_eq_zero.mp hWfin0
    have hWuniv : (Finset.univ : Finset W).filter (fun w : W ↦ (Q.restrict W) w = 0) =
        Finset.univ := by
      rw [filter_eq_self]
      intro w _
      have hw0 : w = 0 := Subtype.ext ((Submodule.mem_bot K).mp (hWbot ▸ w.property))
      rw [hw0, map_zero]
    have hWcard : Fintype.card W = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨0, fun w ↦ Subtype.ext ((Submodule.mem_bot K).mp (hWbot ▸ w.property))⟩
    have hε : Q.finiteQuadricSign = 1 := by
      have hge : 2 ≤ ((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card := by
        have hsub : ({0, d} : Finset V) ⊆ (Finset.univ : Finset V).filter fun v ↦ Q v = 0 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · simp [map_zero Q]
          · rw [mem_singleton] at hx'; subst hx'; simp [hdQ]
        calc 2 = ({0, d} : Finset V).card := (card_pair hd.symm).symm
        _ ≤ _ := card_le_card hsub
      have hcard := QuadraticMap.card_filter_eq_zero_of_finiteQuadricSign Q hQ le_rfl hV
      rcases Q.finiteQuadricSign_eq_one_or_neg_one with hpos | hneg
      · exact hpos
      · have hgeZ : (2 : ℤ) ≤ ((Finset.univ : Finset V).filter fun v ↦ Q v = 0).card := by
          exact_mod_cast hge
        rw [hneg, show 2 * 1 - 1 = 1 by rfl, show (1 : ℕ) - 1 = 0 by rfl, pow_one, pow_zero]
          at hcard
        linarith
    rw [hWuniv, card_univ, hWcard, mul_one, hε]
    simp only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul]
    ring
  · have hm1 : 1 ≤ m - 1 := by omega
    have hWfin : Module.finrank K W = 2 * (m - 1) := by omega
    have hWnondeg : (Q.restrict W).Nondegenerate :=
      QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot hWker
    let eH := QuadraticMap.hyperbolicPlaneIsometryEquiv hdQ hyQ hdy
    let eProd := QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q H hcompl
    let eFull : ((QuadraticForm.dualProd K K).prod (Q.restrict W)).IsometryEquiv Q :=
      (eH.symm.prod (QuadraticMap.IsometryEquiv.refl (Q.restrict W))).trans eProd
    have hdual_fin : Module.finrank K (Module.Dual K K × K) = 2 * 1 := by
      rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]
    have hε_eq : Q.finiteQuadricSign = (Q.restrict W).finiteQuadricSign := by
      have h1 := eFull.symm.finiteQuadricSign_eq hQ hm hV
      have h2 := QuadraticMap.finiteQuadricSign_prod (QuadraticForm.dualProd K K) (Q.restrict W)
        (QuadraticMap.nondegenerate_dualProd K) hWnondeg le_rfl hm1 hdual_fin hWfin
      rw [QuadraticMap.finiteQuadricSign_dualProd, one_mul] at h2
      exact h1.trans h2
    have hWcount := QuadraticMap.card_filter_eq_zero_of_finiteQuadricSign (Q.restrict W)
      hWnondeg hm1 hWfin
    push_cast
    rw [hWcount, ← hε_eq]
    have hpow1 : (Fintype.card K : ℤ) ^ (2 * m - 2) =
        (Fintype.card K : ℤ) * (Fintype.card K : ℤ) ^ (2 * (m - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpow2 : (Fintype.card K : ℤ) ^ (m - 1) =
        (Fintype.card K : ℤ) * (Fintype.card K : ℤ) ^ (m - 1 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow1, hpow2]
    ring

/-- Difference multiplicity in `Finset.quadricZeroFinset Q` at a nonzero isotropic vector `d`
(`Q d = 0`, i.e. `d ∈ quadricZeroFinset Q`). -/
theorem addDiffCount_quadricZeroFinset_of_eq_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) {d : V} (hd : d ≠ 0) (hdQ : Q d = 0) :
    (addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2 := by
  have hadd := addDiffCount_quadricZeroFinset_add_two_of_eq_zero Q hd hdQ
  have hcount := card_filter_eq_zero_and_polar_eq_zero Q hQ hm hV hd hdQ
  have hcast : ((addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d : ℤ) + 2) =
      (((Finset.univ : Finset V).filter fun v ↦
        Q v = 0 ∧ QuadraticMap.polar Q d v = 0).card : ℤ) := by
    exact_mod_cast hadd
  linarith

private lemma addDiffCount_quadricZeroFinset_of_ne_zero_eq_card_filter {K V : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) {d : V} (hdQ : Q d ≠ 0) :
    addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d =
      #((Finset.univ : Finset V).filter fun v ↦
        Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d) := by
  rw [addDiffCount_quadricZeroFinset_eq_card_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨_, _, hvQ, hvpol⟩ ↦ ⟨hvQ, hvpol⟩, fun ⟨hvQ, hvpol⟩ ↦ ?_⟩
  have hv0 : v ≠ 0 := by
    intro h
    subst h
    rw [QuadraticMap.polar_zero_right] at hvpol
    exact hdQ (neg_eq_zero.mp hvpol.symm)
  have hvd0 : v + d ≠ 0 := by
    intro h
    have hvneg : v = -d := eq_neg_of_add_eq_zero_left h
    rw [hvneg, QuadraticMap.map_neg] at hvQ
    exact hdQ hvQ
  exact ⟨hv0, hvd0, hvQ, hvpol⟩

private lemma ker_polarBilin_restrict_orthogonal_of_isCompl {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (hker : Q.polarBilin.ker = ⊥)
    (H : Submodule K V) (hcompl : IsCompl H (LinearMap.BilinForm.orthogonal Q.polarBilin H)) :
    (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin H)).Nondegenerate := by
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [LinearMap.ker_eq_bot']
  intro ⟨w, hw⟩ hwker
  ext
  have hw_bot : w ∈ Q.polarBilin.ker := by
    rw [LinearMap.mem_ker]
    ext v
    obtain ⟨h, hh, w', hw', hsum⟩ :=
      Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := v))
    have hwh : QuadraticMap.polar Q w h = 0 := by
      rw [QuadraticMap.polar_comm]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hw h hh
    have hww' : QuadraticMap.polar Q w w' = 0 := by
      have h0 := LinearMap.congr_fun hwker ⟨w', hw'⟩
      simpa [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
        QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] using h0
    rw [← hsum]
    simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_right]
      using congrArg₂ (· + ·) hwh hww'
  rw [hker, Submodule.mem_bot] at hw_bot
  exact hw_bot

private lemma spanPair_eq_zero_of_polar_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) {x y : V}
    (hdet : QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2 ≠ 0)
    {a b : K} (hx0 : QuadraticMap.polar Q x (a • x + b • y) = 0)
    (hy0 : QuadraticMap.polar Q y (a • x + b • y) = 0) : a = 0 ∧ b = 0 := by
  have hx : a * QuadraticMap.polar Q x x + b * QuadraticMap.polar Q x y = 0 := by
    simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right] using hx0
  have hy : a * QuadraticMap.polar Q x y + b * QuadraticMap.polar Q y y = 0 := by
    simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_comm Q y x] using hy0
  have ha_mul : a * (QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2) = 0 := by
    linear_combination QuadraticMap.polar Q y y * hx - QuadraticMap.polar Q x y * hy
  have hb_mul : b * (QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2) = 0 := by
    linear_combination QuadraticMap.polar Q x x * hy - QuadraticMap.polar Q x y * hx
  exact ⟨(mul_eq_zero.mp ha_mul).resolve_right hdet,
    (mul_eq_zero.mp hb_mul).resolve_right hdet⟩

private lemma spanPair_linearIndependent {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V}
    (hdet : QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2 ≠ 0)
    {a b : K} (hab : a • x + b • y = 0) : a = 0 ∧ b = 0 :=
  spanPair_eq_zero_of_polar_eq_zero Q hdet
    (by rw [hab, QuadraticMap.polar_zero_right])
    (by rw [hab, QuadraticMap.polar_zero_right])

private noncomputable def polarPairEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V}
    (hdet : QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2 ≠ 0) :
    (K × K) ≃ₗ[K] Submodule.span K ({x, y} : Set V) :=
  LinearEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨p.1 • x + p.2 • y,
         Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
           (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
       map_add' := fun p q ↦ Subtype.ext (by
         simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, add_smul]
         abel)
       map_smul' := fun c p ↦ Subtype.ext (by
         simp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, smul_add,
           smul_eq_mul, mul_smul]) } : (K × K) →ₗ[K] Submodule.span K ({x, y} : Set V))
    ⟨fun p q hpq ↦ by
        have hdiff : (p.1 - q.1) • x + (p.2 - q.2) • y = 0 := by
          have hv := congrArg Subtype.val hpq
          change p.1 • x + p.2 • y = q.1 • x + q.2 • y at hv
          calc (p.1 - q.1) • x + (p.2 - q.2) • y
              = (p.1 • x + p.2 • y) - (q.1 • x + q.2 • y) := by
                simp only [sub_smul]; abel
          _ = 0 := sub_eq_zero.mpr hv
        have h0 := spanPair_linearIndependent Q hdet hdiff
        exact Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2),
      fun ⟨v, hv⟩ ↦ by
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
        exact ⟨(a, b), rfl⟩⟩

private lemma polarPairEquiv_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {x y : V}
    (hdet : QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2 ≠ 0) (p : K × K) :
    (polarPairEquiv Q hdet p : V) = p.1 • x + p.2 • y := rfl

private lemma polarPair_isCompl_and_nondegenerate {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) (hker : Q.polarBilin.ker = ⊥) {x y : V}
    (hdet : QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
      QuadraticMap.polar Q x y ^ 2 ≠ 0) :
    let H := Submodule.span K ({x, y} : Set V)
    let W := LinearMap.BilinForm.orthogonal Q.polarBilin H
    Module.finrank K H = 2 ∧ IsCompl H W ∧ (Q.restrict H).Nondegenerate ∧
      (Q.restrict W).Nondegenerate := by
  intro H W
  have hHfin : Module.finrank K H = 2 := by
    rw [← (polarPairEquiv Q hdet).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hcompl : IsCompl H W := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.mpr fun v hv ↦ ?_, eq_top_iff.mpr fun v _ ↦ ?_⟩
    · obtain ⟨hvH, hvW⟩ := Submodule.mem_inf.mp hv
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hvH
      have hx0 : QuadraticMap.polar Q x (a • x + b • y) = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp hvW x (Submodule.subset_span (by simp))
      have hy0 : QuadraticMap.polar Q y (a • x + b • y) = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp hvW y (Submodule.subset_span (by simp))
      have h0 := spanPair_eq_zero_of_polar_eq_zero Q hdet hx0 hy0
      simp [h0]
    · let Δ : K := QuadraticMap.polar Q x x * QuadraticMap.polar Q y y -
        QuadraticMap.polar Q x y ^ 2
      have hΔ : Δ ≠ 0 := hdet
      let α : K := (QuadraticMap.polar Q v x * QuadraticMap.polar Q y y -
        QuadraticMap.polar Q v y * QuadraticMap.polar Q x y) * Δ⁻¹
      let β : K := (QuadraticMap.polar Q x x * QuadraticMap.polar Q v y -
        QuadraticMap.polar Q x y * QuadraticMap.polar Q v x) * Δ⁻¹
      let vH : V := α • x + β • y
      have hvH : vH ∈ H :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hvW : v - vH ∈ W := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro h hh
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hh
        have hpx : QuadraticMap.polar Q x (v - vH) = 0 := by
          simp only [vH, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
            QuadraticMap.polar_smul_right, smul_eq_mul, QuadraticMap.polar_comm Q x v]
          dsimp only [α, β]
          field_simp [hΔ]
          dsimp only [Δ]
          ring
        have hpy : QuadraticMap.polar Q y (v - vH) = 0 := by
          simp only [vH, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
            QuadraticMap.polar_smul_right, smul_eq_mul, QuadraticMap.polar_comm Q y v,
            QuadraticMap.polar_comm Q y x]
          dsimp only [α, β]
          field_simp [hΔ]
          dsimp only [Δ]
          ring
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, hpx, hpy, smul_zero,
          smul_zero, add_zero]
      rw [← add_sub_cancel vH v]
      exact Submodule.add_mem_sup hvH hvW
  have hHnondeg : (Q.restrict H).Nondegenerate := by
    apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    rw [LinearMap.ker_eq_bot']
    intro ⟨h, hh⟩ hhker
    ext
    have hw : h ∈ W := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro h' hh'
      have h0 := LinearMap.congr_fun hhker ⟨h', hh'⟩
      simpa [QuadraticMap.polarBilin_restrict, LinearMap.domRestrict₁₂_apply,
        QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
        LinearMap.zero_apply] using h0
    have hbot : h ∈ H ⊓ W := Submodule.mem_inf.mpr ⟨hh, hw⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    exact hbot
  exact ⟨hHfin, hcompl, hHnondeg, ker_polarBilin_restrict_orthogonal_of_isCompl Q hker H hcompl⟩

private lemma card_filter_spanPair_eq_zero {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) (e₁ e₂ : V)
    (he₁ : Q e₁ ≠ 0) {y₀ : K} (hy₀ : y₀ ≠ 0) :
    ((Finset.univ : Finset (K × K)).filter fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0).card =
      1 + (Fintype.card K - 1) *
        ((Finset.univ : Finset K).filter fun x ↦ Q (x • e₁ + y₀ • e₂) = 0).card := by
  classical
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun p : K × K ↦ p.2)
    (s := (Finset.univ : Finset (K × K)).filter fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0)
    (t := (Finset.univ : Finset K)) (fun _ _ ↦ mem_univ _)
  rw [hpart, ← add_sum_erase Finset.univ _ (mem_univ (0 : K))]
  have hzero : #(((Finset.univ : Finset (K × K)).filter
      fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0).filter fun p ↦ p.2 = 0) = 1 := by
    have heq : ((Finset.univ : Finset (K × K)).filter
        fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0).filter (fun p ↦ p.2 = 0) = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hQ, rfl⟩
        rw [zero_smul, add_zero, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hQ
        exact ⟨mul_self_eq_zero.mp (hQ.resolve_right he₁), rfl⟩
      · rintro ⟨rfl, rfl⟩
        simp [map_zero Q]
    rw [heq, card_singleton]
  have hnonzero : ∀ y ∈ (Finset.univ : Finset K).erase 0,
      #(((Finset.univ : Finset (K × K)).filter
        fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0).filter fun p ↦ p.2 = y) =
      ((Finset.univ : Finset K).filter fun x ↦ Q (x • e₁ + y₀ • e₂) = 0).card := by
    intro y hy
    have hy0 : y ≠ 0 := (mem_erase.mp hy).1
    refine Finset.card_bij (fun p _ ↦ (y₀ * y⁻¹) * p.1) ?_ ?_ ?_
    · rintro ⟨x, y'⟩ hp
      rw [mem_filter, mem_filter] at hp
      obtain ⟨⟨_, hQ⟩, hy'⟩ := hp
      change y' = y at hy'
      rw [hy'] at hQ
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hmul : y₀ * y⁻¹ * y = y₀ := by rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      have hvec : ((y₀ * y⁻¹) * x) • e₁ + y₀ • e₂ = (y₀ * y⁻¹) • (x • e₁ + y • e₂) := by
        rw [smul_add, smul_smul, smul_smul, hmul]
      rw [hvec, QuadraticMap.map_smul, smul_eq_mul, hQ, mul_zero]
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hx
      rw [mem_filter] at hp₁ hp₂
      have hy1 : y₁ = y := hp₁.2
      have hy2 : y₂ = y := hp₂.2
      subst hy1; subst hy2
      dsimp at hx
      exact Prod.ext (mul_left_cancel₀ (mul_ne_zero hy₀ (inv_ne_zero hy0)) hx) rfl
    · intro x' hx'
      rw [mem_filter] at hx'
      refine ⟨((y * y₀⁻¹) * x', y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩
      · have hmul : y * y₀⁻¹ * y₀ = y := by rw [mul_assoc, inv_mul_cancel₀ hy₀, mul_one]
        have hvec : ((y * y₀⁻¹) * x') • e₁ + y • e₂ = (y * y₀⁻¹) • (x' • e₁ + y₀ • e₂) := by
          rw [smul_add, smul_smul, smul_smul, hmul]
        rw [hvec, QuadraticMap.map_smul, smul_eq_mul, hx'.2, mul_zero]
      · dsimp
        field_simp [hy0, hy₀]
  rw [hzero, sum_congr rfl hnonzero, sum_const, card_erase_of_mem (mem_univ (0 : K)), card_univ,
    smul_eq_mul]

private lemma plane_line_count {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {e₁ e₂ d : V} (he₁Q : Q e₁ ≠ 0)
    (e : (K × K) ≃ₗ[K] Submodule.span K ({e₁, e₂} : Set V))
    (he_apply : ∀ p : K × K, (e p : V) = p.1 • e₁ + p.2 • e₂)
    (hHfin : Module.finrank K (Submodule.span K ({e₁, e₂} : Set V)) = 2)
    (hHnondeg : (Q.restrict (Submodule.span K ({e₁, e₂} : Set V))).Nondegenerate)
    {c : K} (hc : c ≠ 0)
    (hpol_iff : ∀ a b : K, QuadraticMap.polar Q d (e (a, b) : V) = -Q d ↔ b = c) :
    Nat.card {h : Submodule.span K ({e₁, e₂} : Set V) // QuadraticMap.polar Q d h = -Q d} =
        Fintype.card K ∧
      (Nat.card {h : Submodule.span K ({e₁, e₂} : Set V) //
        QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} : ℤ) =
        1 + (Q.restrict (Submodule.span K ({e₁, e₂} : Set V))).finiteQuadricSign := by
  classical
  let H := Submodule.span K ({e₁, e₂} : Set V)
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hq_ne : (Fintype.card K : ℤ) - 1 ≠ 0 := by omega
  have hsnd_eq : ∀ h : H, QuadraticMap.polar Q d h = -Q d → (e.symm h).2 = c := fun h hh ↦ by
    refine (hpol_iff (e.symm h).1 (e.symm h).2).mp ?_
    rwa [e.apply_symm_apply]
  have hL_card : Nat.card {h : H // QuadraticMap.polar Q d h = -Q d} = Fintype.card K := by
    have heq : {h : H // QuadraticMap.polar Q d h = -Q d} ≃ K :=
      { toFun := fun ⟨h, _⟩ ↦ (e.symm h).1
        invFun := fun a ↦ ⟨e (a, c), (hpol_iff a c).mpr rfl⟩
        left_inv := fun ⟨h, hh⟩ ↦ Subtype.ext (e.symm.injective (by
          rw [e.symm_apply_apply]
          exact Prod.ext rfl (hsnd_eq h hh).symm))
        right_inv := fun a ↦ by simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  have hL0_eq :
      Nat.card {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} =
        ((Finset.univ : Finset K).filter fun a ↦ Q (a • e₁ + c • e₂) = 0).card := by
    have heq : {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} ≃
        {a : K // Q (a • e₁ + c • e₂) = 0} :=
      { toFun := fun ⟨h, hhP, hhQ⟩ ↦ ⟨(e.symm h).1, by
          have hv : (e.symm h).1 • e₁ + c • e₂ = (h : V) := by
            rw [← hsnd_eq h hhP, ← he_apply (e.symm h), e.apply_symm_apply]
          rwa [hv]⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨e (a, c), (hpol_iff a c).mpr rfl, by
          change Q (e (a, c) : V) = 0
          rw [he_apply]
          exact ha⟩
        left_inv := fun ⟨h, hhP, _⟩ ↦ Subtype.ext (e.symm.injective (by
          rw [e.symm_apply_apply]
          exact Prod.ext rfl (hsnd_eq h hhP).symm))
        right_inv := fun ⟨a, _⟩ ↦ by simp }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hH0_eq :
      Nat.card {h : H // (Q.restrict H) h = 0} =
        ((Finset.univ : Finset (K × K)).filter fun p ↦ Q (p.1 • e₁ + p.2 • e₂) = 0).card := by
    have heq : {h : H // (Q.restrict H) h = 0} ≃
        {p : K × K // Q (p.1 • e₁ + p.2 • e₂) = 0} :=
      Equiv.subtypeEquiv e.symm.toEquiv (fun h ↦ by
        change Q (h : V) = 0 ↔ Q ((e.symm h).1 • e₁ + (e.symm h).2 • e₂) = 0
        rw [← he_apply (e.symm h), e.apply_symm_apply])
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcount := card_filter_spanPair_eq_zero Q e₁ e₂ he₁Q hc
  have hnat := QuadraticMap.natCard_eq_zero_of_finiteQuadricSign (Q.restrict H) hHnondeg
    le_rfl hHfin
  rw [Nat.card_eq_fintype_card (α := K)] at hnat
  rw [hH0_eq, hcount, ← hL0_eq] at hnat
  have hL0_int :
      (Nat.card {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} : ℤ) =
        1 + (Q.restrict H).finiteQuadricSign := by
    have hnat' : (1 : ℤ) + ((Fintype.card K : ℤ) - 1) *
        (Nat.card {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} : ℤ) =
        (Fintype.card K : ℤ) + (Q.restrict H).finiteQuadricSign * ((Fintype.card K : ℤ) - 1) := by
      have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
      push_cast at hnat
      zify [hq1] at hnat
      simpa [pow_one, pow_zero, one_mul] using hnat
    have hmul : ((Fintype.card K : ℤ) - 1) *
        ((Nat.card {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} : ℤ) -
          (1 + (Q.restrict H).finiteQuadricSign)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hq_ne)
  exact ⟨hL_card, hL0_int⟩

private lemma exists_plane_of_ne_zero {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V) (hker : Q.polarBilin.ker = ⊥)
    {m : ℕ} (hm : 1 ≤ m) (hV : Module.finrank K V = 2 * m) {d : V} (hd : d ≠ 0)
    (hdQ : Q d ≠ 0) :
    ∃ H : Submodule K V, d ∈ H ∧ Module.finrank K H = 2 ∧
      IsCompl H (LinearMap.BilinForm.orthogonal Q.polarBilin H) ∧
      (Q.restrict H).Nondegenerate ∧
      (Q.restrict (LinearMap.BilinForm.orthogonal Q.polarBilin H)).Nondegenerate ∧
      Nat.card {h : H // QuadraticMap.polar Q d h = -Q d} = Fintype.card K ∧
      (Nat.card {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} : ℤ) =
        1 + (Q.restrict H).finiteQuadricSign := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  by_cases h2 : (2 : K) = 0
  · obtain ⟨y', hy'⟩ : ∃ y' : V, QuadraticMap.polar Q d y' ≠ 0 := by
      by_contra! h
      apply hd
      rw [← Submodule.mem_bot (R := K) (M := V), ← hker, LinearMap.mem_ker]
      ext z
      simpa [QuadraticMap.polarBilin_apply_apply] using h z
    let u : V := (QuadraticMap.polar Q d y')⁻¹ • y'
    have hdu : QuadraticMap.polar Q d u = 1 := by
      dsimp only [u]; rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy']
    have hdd : QuadraticMap.polar Q d d = 0 := by
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]
    have huu : QuadraticMap.polar Q u u = 0 := by
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]
    have hdet : QuadraticMap.polar Q d d * QuadraticMap.polar Q u u -
        QuadraticMap.polar Q d u ^ 2 ≠ 0 := by
      rw [hdd, huu, hdu]; norm_num
    obtain ⟨hHfin, hcompl, hHnondeg, hWnondeg⟩ := polarPair_isCompl_and_nondegenerate Q hker hdet
    have hpol_iff : ∀ a b : K,
        QuadraticMap.polar Q d (polarPairEquiv Q hdet (a, b) : V) = -Q d ↔ b = -Q d := by
      intro a b
      rw [polarPairEquiv_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, hdd, hdu, smul_zero, zero_add, smul_eq_mul, mul_one]
    obtain ⟨hL_card, hL0_int⟩ := plane_line_count Q hdQ (polarPairEquiv Q hdet)
      (polarPairEquiv_apply Q hdet) hHfin hHnondeg (neg_ne_zero.mpr hdQ) hpol_iff
    exact ⟨Submodule.span K ({d, u} : Set V), Submodule.subset_span (by simp), hHfin, hcompl,
      hHnondeg, hWnondeg, hL_card, hL0_int⟩
  · set H₁ : Submodule K V := Submodule.span K ({d} : Set V)
    set W₁ : Submodule K V := LinearMap.BilinForm.orthogonal Q.polarBilin H₁
    have hdd : Q.polarBilin d d ≠ 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
        Nat.cast_ofNat]
      exact mul_ne_zero h2 hdQ
    have hcompl₁ : IsCompl H₁ W₁ := LinearMap.BilinForm.isCompl_span_singleton_orthogonal hdd
    have hW₁nondeg : (Q.restrict W₁).Nondegenerate :=
      ker_polarBilin_restrict_orthogonal_of_isCompl Q hker H₁ hcompl₁
    have hW₁fin : 0 < Module.finrank K W₁ := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompl₁
      rw [finrank_span_singleton hd, hV] at hsum
      omega
    have : Nontrivial W₁ := Module.nontrivial_of_finrank_pos hW₁fin
    obtain ⟨u', hu'⟩ := QuadraticMap.Nondegenerate.exists_isUnit hW₁nondeg
    set u : V := (u' : V)
    have huQ : Q u ≠ 0 := hu'.ne_zero
    have hud : QuadraticMap.polar Q u d = 0 := by
      rw [QuadraticMap.polar_comm]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp u'.property d
        (Submodule.mem_span_singleton_self d)
    have hdd_pol : QuadraticMap.polar Q d d = 2 * Q d := by
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    have huu_pol : QuadraticMap.polar Q u u = 2 * Q u := by
      rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat]
    have hdet : QuadraticMap.polar Q u u * QuadraticMap.polar Q d d -
        QuadraticMap.polar Q u d ^ 2 ≠ 0 := by
      rw [huu_pol, hdd_pol, hud]
      simp only [ne_eq, zero_pow (by decide : 2 ≠ 0), sub_zero]
      exact mul_ne_zero (mul_ne_zero h2 huQ) (mul_ne_zero h2 hdQ)
    obtain ⟨hHfin, hcompl, hHnondeg, hWnondeg⟩ := polarPair_isCompl_and_nondegenerate Q hker hdet
    let c : K := -(2 : K)⁻¹
    have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
    have hpol_iff : ∀ a b : K,
        QuadraticMap.polar Q d (polarPairEquiv Q hdet (a, b) : V) = -Q d ↔ b = c := by
      intro a b
      rw [polarPairEquiv_apply, QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q d u, hud, hdd_pol, smul_zero,
        zero_add, smul_eq_mul]
      constructor
      · intro h
        have h' : (2 * b + 1) * Q d = 0 := by linear_combination h
        have h2b : 2 * b = -1 :=
          eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h').resolve_right hdQ)
        dsimp only [c]
        calc b = (2 : K)⁻¹ * (2 * b) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        _ = (2 : K)⁻¹ * (-1) := by rw [h2b]
        _ = -(2 : K)⁻¹ := by ring
      · rintro rfl
        dsimp only [c]
        calc -(2 : K)⁻¹ * (2 * Q d) = -((2 : K)⁻¹ * 2) * Q d := by ring
        _ = -1 * Q d := by rw [inv_mul_cancel₀ h2]
        _ = -Q d := neg_one_mul _
    obtain ⟨hL_card, hL0_int⟩ := plane_line_count Q huQ (polarPairEquiv Q hdet)
      (polarPairEquiv_apply Q hdet) hHfin hHnondeg hc hpol_iff
    exact ⟨Submodule.span K ({u, d} : Set V), Submodule.subset_span (by simp), hHfin, hcompl,
      hHnondeg, hWnondeg, hL_card, hL0_int⟩

/-- Difference multiplicity in `Finset.quadricZeroFinset Q` at a nonzero anisotropic vector `d`
(`Q d ≠ 0`, i.e. `d ∉ quadricZeroFinset Q`). -/
theorem addDiffCount_quadricZeroFinset_of_ne_zero {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) {d : V} (hd : d ≠ 0) (hdQ : Q d ≠ 0) :
    (addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hker : Q.polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := Q) ⟨m, by omega⟩).mpr hQ)
  obtain ⟨H, hd_mem, hHfin, hcompl, hHnondeg, hWnondeg, hL_card, hL0_int⟩ :=
    exists_plane_of_ne_zero Q hker hm hV hd hdQ
  set W : Submodule K V := LinearMap.BilinForm.orthogonal Q.polarBilin H
  let eProd := QuadraticMap.IsometryEquiv.prodRestrictOrthogonal Q H hcompl
  have hfilter_nat :
      addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d =
        Nat.card {v : V // Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d} := by
    rw [addDiffCount_quadricZeroFinset_of_ne_zero_eq_card_filter Q hdQ,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hHtop : H = ⊤ := Submodule.eq_top_of_finrank_eq (hHfin.trans hV.symm)
    let eHTop : (Q.restrict H).IsometryEquiv Q :=
      { toLinearEquiv := (LinearEquiv.ofEq _ _ hHtop).trans Submodule.topEquiv
        map_app' := fun _ ↦ rfl }
    have hε_eq : (Q.restrict H).finiteQuadricSign = Q.finiteQuadricSign :=
      eHTop.finiteQuadricSign_eq hHnondeg le_rfl hHfin
    have hbij :
        {v : V // Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d} ≃
          {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} :=
      { toFun := fun ⟨v, hvQ, hvP⟩ ↦ ⟨⟨v, hHtop ▸ Submodule.mem_top⟩, hvP, hvQ⟩
        invFun := fun ⟨h, hhP, hhQ⟩ ↦ ⟨h, hhQ, hhP⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [hfilter_nat, Nat.card_congr hbij, hL0_int, hε_eq]
    simp only [Nat.sub_self, pow_zero, mul_one]
  · have hm1 : 1 ≤ m - 1 := by omega
    have hWfin : Module.finrank K W = 2 * (m - 1) := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
      rw [hHfin, hV] at hsum
      omega
    have hε_eq : Q.finiteQuadricSign =
        (Q.restrict H).finiteQuadricSign * (Q.restrict W).finiteQuadricSign := by
      have h1 := eProd.symm.finiteQuadricSign_eq hQ hm hV
      have h2 := QuadraticMap.finiteQuadricSign_prod (Q.restrict H) (Q.restrict W)
        hHnondeg hWnondeg le_rfl hm1 hHfin hWfin
      exact h1.trans h2
    have hprod_equiv :
        {v : V // Q v = 0 ∧ QuadraticMap.polar Q d v = -Q d} ≃
          {p : H × W // QuadraticMap.polar Q d p.1 = -Q d ∧ (Q.restrict W) p.2 = -Q (p.1 : V)} :=
      { toFun := fun ⟨v, hvQ, hvP⟩ ↦
          ⟨eProd.symm v, by
              have hv_sum : ((eProd.symm v).1 : V) + ((eProd.symm v).2 : V) = v := by
                have h := eProd.apply_symm_apply v
                rw [QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply] at h
                exact h
              have hw_orth : QuadraticMap.polar Q d ((eProd.symm v).2 : V) = 0 :=
                LinearMap.BilinForm.mem_orthogonal_iff.mp (eProd.symm v).2.property d hd_mem
              rw [← hv_sum, QuadraticMap.polar_add_right, hw_orth, add_zero] at hvP
              exact hvP,
            by
              change Q ((eProd.symm v).2 : V) = -Q ((eProd.symm v).1 : V)
              have hmap := eProd.map_app (eProd.symm v)
              rw [eProd.apply_symm_apply, hvQ] at hmap
              simp only [QuadraticMap.prod_apply, QuadraticMap.restrict_apply] at hmap
              exact eq_neg_of_add_eq_zero_right hmap.symm⟩
        invFun := fun ⟨⟨h, w⟩, hhP, hwQ⟩ ↦
          ⟨eProd (h, w), by
              have hmap := eProd.map_app (h, w)
              change Q (eProd (h, w)) = (Q.restrict H) h + (Q.restrict W) w at hmap
              rw [hmap, QuadraticMap.restrict_apply, hwQ, add_neg_cancel],
            by
              have hsum : (eProd (h, w) : V) = (h : V) + (w : V) :=
                QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply Q H hcompl (h, w)
              have hw_orth : QuadraticMap.polar Q d (w : V) = 0 :=
                LinearMap.BilinForm.mem_orthogonal_iff.mp w.property d hd_mem
              rw [hsum, QuadraticMap.polar_add_right, hw_orth, add_zero]
              exact hhP⟩
        left_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (eProd.apply_symm_apply v)
        right_inv := fun ⟨p, _, _⟩ ↦ Subtype.ext (eProd.symm_apply_apply p) }
    have hsig :
        {p : H × W // QuadraticMap.polar Q d p.1 = -Q d ∧ (Q.restrict W) p.2 = -Q (p.1 : V)} ≃
          Σ h : {h : H // QuadraticMap.polar Q d h = -Q d},
            {w : W // (Q.restrict W) w = -Q (h : V)} :=
      { toFun := fun ⟨⟨h, w⟩, hhP, hwQ⟩ ↦ ⟨⟨h, hhP⟩, ⟨w, hwQ⟩⟩
        invFun := fun ⟨⟨h, hhP⟩, ⟨w, hwQ⟩⟩ ↦ ⟨(h, w), hhP, hwQ⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    have : Finite {h : H // QuadraticMap.polar Q d h = -Q d} :=
      Finite.of_injective (fun x ↦ (x.val : V)) fun _ _ hxy ↦ Subtype.ext (Subtype.ext hxy)
    have : Finite {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} :=
      Finite.of_injective (fun x ↦ (x.val : V)) fun _ _ hxy ↦ Subtype.ext (Subtype.ext hxy)
    have : ∀ h : {h : H // QuadraticMap.polar Q d h = -Q d},
        Finite {w : W // (Q.restrict W) w = -Q (h.val : V)} := fun _ ↦
      Finite.of_injective (fun x ↦ (x.val : V)) fun _ _ hxy ↦ Subtype.ext (Subtype.ext hxy)
    let : Fintype {h : H // QuadraticMap.polar Q d h = -Q d} := Fintype.ofFinite _
    let : ∀ h : {h : H // QuadraticMap.polar Q d h = -Q d},
        Fintype {w : W // (Q.restrict W) w = -Q (h.val : V)} := fun _ ↦ Fintype.ofFinite _
    have hsigma_card :
        (addDiffCount (quadricZeroFinset Q) (quadricZeroFinset Q) d : ℤ) =
          ∑ h : {h : H // QuadraticMap.polar Q d h = -Q d},
            (Nat.card {w : W // (Q.restrict W) w = -Q (h.val : V)} : ℤ) := by
      rw [hfilter_nat, Nat.card_congr (hprod_equiv.trans hsig), Nat.card_eq_fintype_card,
        Fintype.card_sigma]
      push_cast
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Nat.card_eq_fintype_card]
    let q : ℤ := Fintype.card K
    let ε₂ : ℤ := (Q.restrict H).finiteQuadricSign
    let εW : ℤ := (Q.restrict W).finiteQuadricSign
    let A : ℤ := q ^ (2 * m - 3)
    let B : ℤ := εW * q ^ (m - 2)
    have hterm : ∀ h : {h : H // QuadraticMap.polar Q d h = -Q d},
        (Nat.card {w : W // (Q.restrict W) w = -Q (h.val : V)} : ℤ) =
          (A - B) + if Q (h.val : V) = 0 then q * B else 0 := by
      intro h
      split_ifs with hh0
      · rw [hh0, neg_zero]
        have hW0 := QuadraticMap.natCard_eq_zero_of_finiteQuadricSign (Q.restrict W)
          hWnondeg hm1 hWfin
        rw [Nat.card_eq_fintype_card (α := K)] at hW0
        rw [show 2 * (m - 1) - 1 = 2 * m - 3 by omega,
          show m - 1 - 1 = m - 2 by omega] at hW0
        dsimp only [A, B, εW, q]; rw [hW0]; ring
      · rw [add_zero]
        have hWc := QuadraticMap.natCard_eq_of_ne_zero_of_finiteQuadricSign (Q.restrict W)
          hWnondeg hm1 hWfin (neg_ne_zero.mpr hh0)
        rw [Nat.card_eq_fintype_card (α := K)] at hWc
        rw [show 2 * (m - 1) - 1 = 2 * m - 3 by omega,
          show m - 1 - 1 = m - 2 by omega] at hWc
        exact hWc
    rw [hsigma_card]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hL_int : (Fintype.card {h : H // QuadraticMap.polar Q d h = -Q d} : ℤ) = q := by
      rw [← Nat.card_eq_fintype_card, hL_card]
    have hL0_fin :
        (((Finset.univ : Finset {h : H // QuadraticMap.polar Q d h = -Q d}).filter
          fun h ↦ Q (h.val : V) = 0).card : ℤ) = 1 + ε₂ := by
      rw [← hL0_int]
      congr 1
      have heq : {h : {h : H // QuadraticMap.polar Q d h = -Q d} // Q (h.val : V) = 0} ≃
          {h : H // QuadraticMap.polar Q d h = -Q d ∧ Q h = 0} :=
        { toFun := fun ⟨⟨h, hhP⟩, hhQ⟩ ↦ ⟨h, hhP, hhQ⟩
          invFun := fun ⟨h, hhP, hhQ⟩ ↦ ⟨⟨h, hhP⟩, hhQ⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr heq]
    rw [hL_int, hL0_fin]
    have hpow1 : q ^ (2 * m - 2) = q * A := by dsimp only [A]; rw [← pow_succ']; congr 1; omega
    have hpow2 : q ^ (m - 1) = q * q ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
    rw [hpow1, hpow2, hε_eq]
    dsimp only [B, ε₂, εW]
    ring

end Counting

/-! ### 3. Type II Partial Difference Set Theorems and Discriminant -/

section MainTheorem

/-- Nonnegativity of the integer-valued `(k, l, μ)` quadric PDS parameters when `1 ≤ m` and
either `2 ≤ m` or `Q.finiteQuadricSign = 1`. -/
theorem quadricZeroFinset_params_nonneg {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V)
    {m : ℕ} (hm : 1 ≤ m) (hcase : 2 ≤ m ∨ Q.finiteQuadricSign = 1) :
    0 ≤ (Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) - 1 ∧
      0 ≤ (Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) - 2 ∧
      0 ≤ (Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) := by
  set q : ℕ := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  rcases Q.finiteQuadricSign_eq_one_or_neg_one with hε | hε <;> rw [hε]
  · have h1 : (1 : ℤ) ≤ (q : ℤ) ^ (2 * m - 1) := one_le_pow₀ (by omega)
    have h2 : (1 : ℤ) ≤ (q : ℤ) ^ (2 * m - 2) := one_le_pow₀ (by omega)
    have h3 : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) := one_le_pow₀ (by omega)
    have h4 : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) :=
      one_le_mul_of_one_le_of_one_le h3 (by omega)
    refine ⟨by linarith, by linarith, by linarith⟩
  · have hm2 : 2 ≤ m := hcase.resolve_right (by rw [hε]; decide)
    have hqpow : (q : ℤ) ≤ (q : ℤ) ^ (m - 1) := by
      calc (q : ℤ) = (q : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℤ) ^ (m - 1) := pow_le_pow_right₀ (by omega) (by omega)
    have hmul1 : (q : ℤ) ^ (2 * m - 1) = (q : ℤ) ^ (m - 1) * (q : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    have hmul2 : (q : ℤ) ^ (2 * m - 2) = (q : ℤ) ^ (m - 1) * (q : ℤ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hqm : (q : ℤ) ≤ (q : ℤ) ^ m := by
      calc (q : ℤ) = (q : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℤ) ^ m := pow_le_pow_right₀ (by omega) (by omega)
    have hdiff_k : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) * ((q : ℤ) ^ m - ((q : ℤ) - 1)) :=
      one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    have hdiff_l : (2 : ℤ) ≤ (q : ℤ) ^ (m - 1) * ((q : ℤ) ^ (m - 1) - ((q : ℤ) - 1)) := by
      have : (1 : ℤ) ≤ (q : ℤ) ^ (m - 1) - ((q : ℤ) - 1) := by omega
      nlinarith
    have hdiff_mu : (0 : ℤ) ≤ (q : ℤ) ^ (m - 1) * ((q : ℤ) ^ (m - 1) - 1) :=
      mul_nonneg (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul1]; linarith
    · rw [hmul2]; linarith
    · rw [hmul2]; linarith

/-- The PDS discriminant of the unified quadric parameters equals `(Fintype.card K ^ m) ^ 2`. -/
theorem pdsDiscriminant_quadricZeroFinset {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] (Q : QuadraticForm K V)
    {m : ℕ} (hm : 1 ≤ m) (hcase : 2 ≤ m ∨ Q.finiteQuadricSign = 1) :
    pdsDiscriminant
      ((Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1)).toNat =
      ((Fintype.card K : ℤ) ^ m) ^ 2 := by
  obtain ⟨hk, hl, hmu⟩ := quadricZeroFinset_params_nonneg Q hm hcase
  rw [pdsDiscriminant_def, Int.toNat_of_nonneg hk, Int.toNat_of_nonneg hl,
    Int.toNat_of_nonneg hmu]
  set q : ℤ := (Fintype.card K : ℤ)
  set ε : ℤ := Q.finiteQuadricSign
  have hεsq : ε ^ 2 = 1 := by
    rcases Q.finiteQuadricSign_eq_one_or_neg_one with h | h <;> simp [ε, h]
  have hpow1 : q ^ (2 * m - 1) = q * q ^ (2 * m - 2) := by rw [← pow_succ']; congr 1; omega
  have hpow2 : q ^ (2 * m - 2) = (q ^ (m - 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  have hpow3 : (q ^ m) ^ 2 = q ^ 2 * (q ^ (m - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow1, hpow3, ← hpow2]
  calc ((q ^ (2 * m - 2) + ε * q ^ (m - 1) * (q - 1) - 2) -
          (q ^ (2 * m - 2) + ε * q ^ (m - 1))) ^ 2 +
        4 * ((q * q ^ (2 * m - 2) + ε * q ^ (m - 1) * (q - 1) - 1) -
          (q ^ (2 * m - 2) + ε * q ^ (m - 1)))
      = ε ^ 2 * (q ^ (m - 1)) ^ 2 * (q - 2) ^ 2 + 4 * (q - 1) * q ^ (2 * m - 2) := by ring
    _ = 1 * q ^ (2 * m - 2) * (q - 2) ^ 2 + 4 * (q - 1) * q ^ (2 * m - 2) := by
          rw [hεsq, hpow2]
    _ = q ^ 2 * q ^ (2 * m - 2) := by ring

/-- **Ma's quadric partial difference set theorem** (Ma 1994, Theorem 2.6, unified `Int.toNat`
form in arbitrary characteristic): for any nondegenerate quadratic form `Q : V → K` on a
`2 * m`-dimensional vector space (`1 ≤ m`) over a finite field `K` with `2 ≤ m ∨ ε(Q) = 1`,
`quadricZeroFinset Q` is an additive partial difference set in `(V, +)`. -/
theorem isPartialDifferenceSet_quadricZeroFinset {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) (hcase : 2 ≤ m ∨ Q.finiteQuadricSign = 1) :
    (quadricZeroFinset Q).IsPartialDifferenceSet
      (Fintype.card K ^ (2 * m))
      ((Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1)).toNat := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨hk, hl, hmu⟩ := quadricZeroFinset_params_nonneg Q hm hcase
  refine ⟨?_, ?_, fun d hd ↦ ?_⟩
  · rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := V),
      Nat.card_eq_fintype_card, hV]
  · exact Int.natCast_inj.mp (by
      rw [Int.toNat_of_nonneg hk]; exact card_quadricZeroFinset_int Q hQ hm hV)
  · constructor
    · intro hd_mem
      have hdQ : Q d = 0 := (mem_quadricZeroFinset_iff.mp hd_mem).2
      exact Int.natCast_inj.mp (by
        rw [Int.toNat_of_nonneg hl]
        exact addDiffCount_quadricZeroFinset_of_eq_zero Q hQ hm hV hd hdQ)
    · intro hd_notMem
      have hdQ : Q d ≠ 0 := fun h0 ↦ hd_notMem (mem_quadricZeroFinset_iff.mpr ⟨hd, h0⟩)
      exact Int.natCast_inj.mp (by
        rw [Int.toNat_of_nonneg hmu]
        exact addDiffCount_quadricZeroFinset_of_ne_zero Q hQ hm hV hd hdQ)

/-- `Finset.quadricZeroFinset Q` is a regular partial difference set in `(V, +)`. -/
theorem isRegularPDS_quadricZeroFinset {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) (hcase : 2 ≤ m ∨ Q.finiteQuadricSign = 1) :
    (quadricZeroFinset Q).IsRegularPDS
      (Fintype.card K ^ (2 * m))
      ((Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1)).toNat :=
  ⟨isPartialDifferenceSet_quadricZeroFinset Q hQ hm hV hcase,
    zero_notMem_quadricZeroFinset Q, isNegClosed_quadricZeroFinset Q⟩

/-- `Finset.quadricZeroFinset Q` is a Type II regular partial difference set in `(V, +)`. -/
theorem isTypeIIPDS_quadricZeroFinset {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) (hcase : 2 ≤ m ∨ Q.finiteQuadricSign = 1) :
    (quadricZeroFinset Q).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      ((Fintype.card K : ℤ) ^ (2 * m - 1) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 1).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1) *
          ((Fintype.card K : ℤ) - 1) - 2).toNat
      ((Fintype.card K : ℤ) ^ (2 * m - 2) +
        Q.finiteQuadricSign * (Fintype.card K : ℤ) ^ (m - 1)).toNat :=
  ⟨isRegularPDS_quadricZeroFinset Q hQ hm hV hcase,
    ⟨(Fintype.card K : ℤ) ^ m, by
      rw [pdsDiscriminant_quadricZeroFinset Q hm hcase, sq]⟩⟩

/-- Natural-number parameter specialization of Ma's quadric Type II PDS theorem when
`Q.finiteQuadricSign = 1` (hyperbolic quadrics, `1 ≤ m`). -/
theorem isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_one {K V : Type*} [Field K]
    [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 1 ≤ m)
    (hV : Module.finrank K V = 2 * m) (hε : Q.finiteQuadricSign = 1) :
    (quadricZeroFinset Q).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      (Fintype.card K ^ (2 * m - 1) + Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 1)
      (Fintype.card K ^ (2 * m - 2) + Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 2)
      (Fintype.card K ^ (2 * m - 2) + Fintype.card K ^ (m - 1)) := by
  have hmain := isTypeIIPDS_quadricZeroFinset Q hQ hm hV (Or.inr hε)
  obtain ⟨hk_nonneg, hl_nonneg, hmu_nonneg⟩ := quadricZeroFinset_params_nonneg Q hm (Or.inr hε)
  rw [hε] at hk_nonneg hl_nonneg hmu_nonneg hmain
  set q : ℕ := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hk_le : 1 ≤ q ^ (2 * m - 1) + q ^ (m - 1) * (q - 1) := by
    have : 1 ≤ q ^ (2 * m - 1) := Nat.one_le_pow _ _ hq1
    omega
  have hl_le : 2 ≤ q ^ (2 * m - 2) + q ^ (m - 1) * (q - 1) := by
    have h1 : 1 ≤ q ^ (2 * m - 2) := Nat.one_le_pow _ _ hq1
    have h2 : 1 ≤ q ^ (m - 1) := Nat.one_le_pow _ _ hq1
    have h3 : 1 ≤ q ^ (m - 1) * (q - 1) := Nat.succ_le_of_lt (Nat.mul_pos h2 (by omega))
    omega
  have hk_eq : ((q : ℤ) ^ (2 * m - 1) +
      (1 : ℤ) * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 1).toNat =
      q ^ (2 * m - 1) + q ^ (m - 1) * (q - 1) - 1 :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hk_nonneg]; zify [hk_le, hq1]; ring)
  have hl_eq : ((q : ℤ) ^ (2 * m - 2) +
      (1 : ℤ) * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2).toNat =
      q ^ (2 * m - 2) + q ^ (m - 1) * (q - 1) - 2 :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hl_nonneg]; zify [hl_le, hq1]; ring)
  have hmu_eq : ((q : ℤ) ^ (2 * m - 2) + (1 : ℤ) * (q : ℤ) ^ (m - 1)).toNat =
      q ^ (2 * m - 2) + q ^ (m - 1) :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hmu_nonneg]; push_cast; ring)
  rwa [hk_eq, hl_eq, hmu_eq] at hmain

/-- Natural-number parameter specialization of Ma's quadric Type II PDS theorem when
`Q.finiteQuadricSign = -1` and `2 ≤ m` (elliptic quadrics in dimension `≥ 4`). -/
theorem isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_neg_one {K V : Type*} [Field K]
    [Fintype K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) {m : ℕ} (hm : 2 ≤ m)
    (hV : Module.finrank K V = 2 * m) (hε : Q.finiteQuadricSign = -1) :
    (quadricZeroFinset Q).IsTypeIIPDS
      (Fintype.card K ^ (2 * m))
      (Fintype.card K ^ (2 * m - 1) - Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 1)
      (Fintype.card K ^ (2 * m - 2) - Fintype.card K ^ (m - 1) * (Fintype.card K - 1) - 2)
      (Fintype.card K ^ (2 * m - 2) - Fintype.card K ^ (m - 1)) := by
  have hm1 : 1 ≤ m := by omega
  have hmain := isTypeIIPDS_quadricZeroFinset Q hQ hm1 hV (Or.inl hm)
  obtain ⟨hk_nonneg, hl_nonneg, hmu_nonneg⟩ := quadricZeroFinset_params_nonneg Q hm1 (Or.inl hm)
  rw [hε] at hk_nonneg hl_nonneg hmu_nonneg hmain
  set q : ℕ := Fintype.card K
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hqpow : q ≤ q ^ (m - 1) := by
    calc q = q ^ 1 := (pow_one _).symm
    _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right hq1 (by omega)
  have hqm : q ≤ q ^ m := by
    calc q = q ^ 1 := (pow_one _).symm
    _ ≤ q ^ m := Nat.pow_le_pow_right hq1 hm1
  have hmul1 : q ^ (2 * m - 1) = q ^ (m - 1) * q ^ m := by rw [← pow_add]; congr 1; omega
  have hmul2 : q ^ (2 * m - 2) = q ^ (m - 1) * q ^ (m - 1) := by rw [← pow_add]; congr 1; omega
  have hk_sub1 : q ^ (m - 1) * (q - 1) ≤ q ^ (2 * m - 1) := by
    rw [hmul1]; exact Nat.mul_le_mul_left _ (by omega)
  have hl_sub1 : q ^ (m - 1) * (q - 1) ≤ q ^ (2 * m - 2) := by
    rw [hmul2]; exact Nat.mul_le_mul_left _ (by omega)
  have hk_sub2 : 1 ≤ q ^ (2 * m - 1) - q ^ (m - 1) * (q - 1) := by
    have h1 : 1 ≤ q ^ (m - 1) * (q ^ m - (q - 1)) :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    zify [hk_sub1, hq1, (by omega : q - 1 ≤ q ^ m)] at h1 ⊢
    have hmul1Z : (q : ℤ) ^ (2 * m - 1) = (q : ℤ) ^ (m - 1) * (q : ℤ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [hmul1Z]; linarith
  have hl_sub2 : 2 ≤ q ^ (2 * m - 2) - q ^ (m - 1) * (q - 1) := by
    have h1 : 2 ≤ q ^ (m - 1) * (q ^ (m - 1) - (q - 1)) := by
      have : 1 ≤ q ^ (m - 1) - (q - 1) := by omega
      nlinarith
    zify [hl_sub1, hq1, (by omega : q - 1 ≤ q ^ (m - 1))] at h1 ⊢
    have hmul2Z : (q : ℤ) ^ (2 * m - 2) = (q : ℤ) ^ (m - 1) * (q : ℤ) ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hmul2Z]; linarith
  have hmu_sub : q ^ (m - 1) ≤ q ^ (2 * m - 2) := by
    rw [hmul2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hk_eq : ((q : ℤ) ^ (2 * m - 1) +
      (-1 : ℤ) * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 1).toNat =
      q ^ (2 * m - 1) - q ^ (m - 1) * (q - 1) - 1 :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hk_nonneg]; zify [hk_sub1, hk_sub2, hq1]; ring)
  have hl_eq : ((q : ℤ) ^ (2 * m - 2) +
      (-1 : ℤ) * (q : ℤ) ^ (m - 1) * ((q : ℤ) - 1) - 2).toNat =
      q ^ (2 * m - 2) - q ^ (m - 1) * (q - 1) - 2 :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hl_nonneg]; zify [hl_sub1, hl_sub2, hq1]; ring)
  have hmu_eq : ((q : ℤ) ^ (2 * m - 2) + (-1 : ℤ) * (q : ℤ) ^ (m - 1)).toNat =
      q ^ (2 * m - 2) - q ^ (m - 1) :=
    Int.natCast_inj.mp (by rw [Int.toNat_of_nonneg hmu_nonneg]; zify [hmu_sub]; ring)
  rwa [hk_eq, hl_eq, hmu_eq] at hmain

/-- In dimension `2` (`m = 1`) with `Q.finiteQuadricSign = -1`, `Q` is anisotropic, so
`quadricZeroFinset Q = ∅` and forms a degenerate Type II `(Fintype.card K ^ 2, 0, 0, 0)`-PDS. -/
theorem isTypeIIPDS_quadricZeroFinset_of_finrank_two_neg_one {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V] [DecidableEq K]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) (hV : Module.finrank K V = 2)
    (hε : Q.finiteQuadricSign = -1) :
    quadricZeroFinset Q = ∅ ∧ (quadricZeroFinset Q).IsTypeIIPDS (Fintype.card K ^ 2) 0 0 0 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hcard_int := card_quadricZeroFinset_int Q hQ le_rfl hV
  rw [hε] at hcard_int
  have hzero_int : (#(quadricZeroFinset Q) : ℤ) = 0 := by rw [hcard_int]; ring
  have hzero : #(quadricZeroFinset Q) = 0 := Int.natCast_inj.mp hzero_int
  have hempty : quadricZeroFinset Q = ∅ := card_eq_zero.mp hzero
  refine ⟨hempty, ⟨⟨⟨?_, hzero, fun g _ ↦ ⟨fun hg ↦ by simp [hempty] at hg, fun _ ↦ ?_⟩⟩, ?_, ?_⟩,
    0, by decide⟩⟩
  · rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := V),
      Nat.card_eq_fintype_card, hV]
  · simp [hempty]
  · exact zero_notMem_quadricZeroFinset Q
  · exact isNegClosed_quadricZeroFinset Q

end MainTheorem

/-! ### 4. Concrete Finite-Field Witnesses -/

section Witnesses

private noncomputable def mulPairIsometryDualProd (K : Type*) [CommRing K] :
    (QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)).IsometryEquiv
      (QuadraticForm.dualProd K K) where
  toLinearEquiv :=
    ({ toFun := fun a ↦ a • (LinearMap.id : K →ₗ[K] K)
       invFun := fun f ↦ f 1
       map_add' := fun a b ↦ LinearMap.ext fun t ↦ by simp [add_mul]
       map_smul' := fun c a ↦ LinearMap.ext fun t ↦ by simp [mul_assoc]
       left_inv := fun a ↦ by simp
       right_inv := fun f ↦ LinearMap.ext fun t ↦ by
         simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
         calc f 1 * t = f (t • (1 : K)) := by rw [map_smul, smul_eq_mul, mul_comm]
         _ = f t := by simp } : K ≃ₗ[K] Module.Dual K K).prodCongr (LinearEquiv.refl K K)
  map_app' p := by
    change (p.1 • (LinearMap.id : K →ₗ[K] K)) p.2 = p.1 * p.2
    simp [smul_eq_mul]

private lemma nondegenerate_mulPair (K : Type*) [Field K] :
    (QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)).Nondegenerate := by
  have e := mulPairIsometryDualProd K
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [LinearMap.ker_eq_bot']
  intro p hp
  have hker2 : (QuadraticForm.dualProd K K).polarBilin.ker = ⊥ :=
    LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((QuadraticMap.nondegenerate_polar_iff_of_even_finrank (Q := QuadraticForm.dualProd K K)
        ⟨1, by rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_self]⟩).mpr
        (QuadraticMap.nondegenerate_dualProd K))
  apply e.toLinearEquiv.injective
  rw [map_zero, ← Submodule.mem_bot (R := K) (M := Module.Dual K K × K), ← hker2,
    LinearMap.mem_ker]
  apply LinearMap.ext
  intro q
  have h0 := LinearMap.congr_fun hp (e.symm q)
  simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at h0 ⊢
  have hpol : QuadraticMap.polar (QuadraticForm.dualProd K K) (e p) q =
      QuadraticMap.polar (QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K))
        p (e.symm q) := by
    have hq : e (e.symm q) = q := e.apply_symm_apply q
    have hadd : e (p + e.symm q) = e p + q := by simp [hq]
    calc QuadraticMap.polar (QuadraticForm.dualProd K K) (e p) q
        = (QuadraticForm.dualProd K K) (e (p + e.symm q)) -
            (QuadraticForm.dualProd K K) (e p) -
            (QuadraticForm.dualProd K K) (e (e.symm q)) := by
          simp only [QuadraticMap.polar, hadd, hq]
      _ = QuadraticMap.polar
            (QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K))
            p (e.symm q) := by
          simp only [QuadraticMap.polar, e.map_app]
  exact hpol.trans h0

private lemma finiteQuadricSign_mulPair (K : Type*) [Field K] [Finite K] :
    (QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)).finiteQuadricSign =
      1 := by
  have hfin : Module.finrank K (K × K) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [(mulPairIsometryDualProd K).finiteQuadricSign_eq (nondegenerate_mulPair K) le_rfl hfin,
    QuadraticMap.finiteQuadricSign_dualProd]

private lemma zmod_two_aniso_props :
    let Q := QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
        (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) +
      QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
        (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) +
      QuadraticMap.linMulLin (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
        (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
    Q.Nondegenerate ∧ Q.finiteQuadricSign = -1 := by
  intro Q
  have hnd : Q.Nondegenerate := by
    apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
    rw [LinearMap.ker_eq_bot']
    intro ⟨a, b⟩ hab
    have h1 := LinearMap.congr_fun hab (0, 1)
    have h2 := LinearMap.congr_fun hab (1, 0)
    simp only [Q, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, add_apply,
      QuadraticMap.linMulLin_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.zero_apply] at h1 h2
    fin_cases a <;> fin_cases b <;> revert h1 h2 <;> decide
  have hfin : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  refine ⟨hnd, QuadraticMap.finiteQuadricSign_eq_of_card_filter_eq_zero _ hnd le_rfl hfin ?_⟩
  have hcard : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).filter fun v ↦ Q v = 0).card = 1 := by
    decide
  rw [hcard, ZMod.card 2]
  norm_num

private lemma zmod_three_aniso_props :
    let Q := (QuadraticMap.sq : QuadraticForm (ZMod 3) (ZMod 3)).prod QuadraticMap.sq
    Q.Nondegenerate ∧ Q.finiteQuadricSign = -1 := by
  intro Q
  have haniso : Q.Anisotropic := by
    intro ⟨a, b⟩ h
    fin_cases a <;> fin_cases b <;> revert h <;> decide
  let : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  have hnd : Q.Nondegenerate := haniso.nondegenerate
  have hfin : Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  refine ⟨hnd, QuadraticMap.finiteQuadricSign_eq_of_card_filter_eq_zero _ hnd le_rfl hfin ?_⟩
  have hcard : ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter fun v ↦ Q v = 0).card = 1 := by
    decide
  rw [hcard, ZMod.card 3]
  norm_num

/-- Characteristic-`2` hyperbolic witness (`m = 2`, `q = 2`, `ε = 1`): `quadricZeroFinset` of
`(x₁, y₁, x₂, y₂) ↦ x₁ y₁ + x₂ y₂` on `(ZMod 2 × ZMod 2)²` is a Type II regular
`(16, 9, 4, 6)`-PDS. -/
theorem isTypeIIPDS_quadricZeroFinset_zmod_two_hyp :
    (quadricZeroFinset
      ((QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))).prod
        (QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))))).IsTypeIIPDS 16 9 4 6 := by
  set Q₁ := QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  have hfin1 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hfin : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) = 2 * 2 := by
    rw [Module.finrank_prod, hfin1]
  have hnd : (Q₁.prod Q₁).Nondegenerate :=
    QuadraticMap.nondegenerate_prod_of_even_finrank (nondegenerate_mulPair (ZMod 2))
      (nondegenerate_mulPair (ZMod 2)) ⟨1, by rw [hfin1]⟩ ⟨1, by rw [hfin1]⟩
  have hε : (Q₁.prod Q₁).finiteQuadricSign = 1 := by
    rw [QuadraticMap.finiteQuadricSign_prod Q₁ Q₁ (nondegenerate_mulPair (ZMod 2))
      (nondegenerate_mulPair (ZMod 2)) le_rfl le_rfl hfin1 hfin1,
      finiteQuadricSign_mulPair (ZMod 2), mul_one]
  have hres := isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_one (Q₁.prod Q₁) hnd
    (by decide : 1 ≤ 2) hfin hε
  rw [ZMod.card 2] at hres
  exact hres

/-- Characteristic-`2` elliptic witness (`m = 2`, `q = 2`, `ε = -1`): `quadricZeroFinset` of
`(x₁, y₁, x₂, y₂) ↦ x₁ y₁ + x₂² + x₂ y₂ + y₂²` on `(ZMod 2 × ZMod 2)²` is a Type II regular
`(16, 5, 0, 2)`-PDS. -/
theorem isTypeIIPDS_quadricZeroFinset_zmod_two_elliptic :
    (quadricZeroFinset
      ((QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
          (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))).prod
        (QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
            (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) +
          QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
            (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) +
          QuadraticMap.linMulLin (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
            (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))))).IsTypeIIPDS 16 5 0 2 := by
  set Q₁ := QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  set Q₂ := QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) +
    QuadraticMap.linMulLin (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) +
    QuadraticMap.linMulLin (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
      (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  obtain ⟨h2nd, h2ε⟩ := zmod_two_aniso_props
  have hfin1 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hfin : Module.finrank (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) = 2 * 2 := by
    rw [Module.finrank_prod, hfin1]
  have hnd : (Q₁.prod Q₂).Nondegenerate :=
    QuadraticMap.nondegenerate_prod_of_even_finrank (nondegenerate_mulPair (ZMod 2))
      h2nd ⟨1, by rw [hfin1]⟩ ⟨1, by rw [hfin1]⟩
  have hε : (Q₁.prod Q₂).finiteQuadricSign = -1 := by
    rw [QuadraticMap.finiteQuadricSign_prod Q₁ Q₂ (nondegenerate_mulPair (ZMod 2))
      h2nd le_rfl le_rfl hfin1 hfin1, finiteQuadricSign_mulPair (ZMod 2), h2ε, one_mul]
  have hres := isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_neg_one (Q₁.prod Q₂) hnd
    le_rfl hfin hε
  rw [ZMod.card 2] at hres
  exact hres

/-- Odd-characteristic binary hyperbolic witness (`m = 1`, `q = 3`, `ε = 1`): `quadricZeroFinset`
of `(x, y) ↦ x y` on `ZMod 3 × ZMod 3` is a Type II regular `(9, 4, 1, 2)`-PDS. -/
theorem isTypeIIPDS_quadricZeroFinset_zmod_three_hyp :
    (quadricZeroFinset
      (QuadraticMap.linMulLin (LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3))
        (LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)))).IsTypeIIPDS 9 4 1 2 := by
  set Q₁ := QuadraticMap.linMulLin (LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3))
    (LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3))
  have hfin : Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2 * 1 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hres := isTypeIIPDS_quadricZeroFinset_of_finiteQuadricSign_eq_one Q₁
    (nondegenerate_mulPair (ZMod 3)) le_rfl hfin (finiteQuadricSign_mulPair (ZMod 3))
  rw [ZMod.card 3] at hres
  exact hres

/-- Odd-characteristic binary anisotropic witness (`m = 1`, `q = 3`, `ε = -1`):
`quadricZeroFinset` of `x² + y²` on `ZMod 3 × ZMod 3` is empty and forms a degenerate Type II
regular `(9, 0, 0, 0)`-PDS. -/
theorem isTypeIIPDS_quadricZeroFinset_zmod_three_aniso :
    quadricZeroFinset
        ((QuadraticMap.sq : QuadraticForm (ZMod 3) (ZMod 3)).prod QuadraticMap.sq) = ∅ ∧
      (quadricZeroFinset
        ((QuadraticMap.sq : QuadraticForm (ZMod 3) (ZMod 3)).prod QuadraticMap.sq)).IsTypeIIPDS
        9 0 0 0 := by
  set Q₂ := (QuadraticMap.sq : QuadraticForm (ZMod 3) (ZMod 3)).prod QuadraticMap.sq
  obtain ⟨h3nd, h3ε⟩ := zmod_three_aniso_props
  have hfin : Module.finrank (ZMod 3) (ZMod 3 × ZMod 3) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hres := isTypeIIPDS_quadricZeroFinset_of_finrank_two_neg_one Q₂ h3nd hfin h3ε
  rw [ZMod.card 3] at hres
  exact hres

end Witnesses

end Finset
