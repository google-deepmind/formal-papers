module

public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Zorn

/-!
# Distributive Join-Semilattices with Zero and Grätzer's Prime Ideal Separation Theorem

This module develops bounded-below join-semilattices (`[SemilatticeSup L] [OrderBot L]`), their
axiomatic reconstruction from Grätzer's partial-order/join axioms, ideal and prime-ideal
characterizations in join-semilattices, Grätzer's distributive join-semilattice condition `(ad)`
(`IsDistribJoinSemilattice`), finite join decomposition and common refinement lemmas, and Grätzer's
Prime Ideal Separation Theorem (`IsDistribJoinSemilattice.exists_prime_ideal_disjoint`) together
with its dual prime-filter formulation and positive/negative witnesses.

## Main declarations

- `SemilatticeSup.ofOrderBotAxioms`: constructs `[SemilatticeSup L] [OrderBot L]` from Grätzer's
  seven axioms `(1)–(7)` on `[LE L] [Bot L] [Max L]`.
- `Order.isIdeal_iff_mem_sup_iff`, `Order.Ideal.ofSupIff`, `Order.isPFilter_iff_mem_of_le`,
  `Order.Ideal.isPrime_iff_compl_isPFilter`: join-semilattice characterizations of ideals, dual
  ideals (`Order.PFilter`), and prime ideals (`Order.Ideal.IsPrime`).
- `IsDistribJoinSemilattice`, `IsDistribJoinSemilattice.isDistribJoinSemilattice_iff`,
  `IsDistribJoinSemilattice.instOfDistribLattice`, `IsDistribJoinSemilattice.of_orderIso`:
  Grätzer's distributivity condition `(ad)` ($x \le a \sqcup b \implies \exists a' \le a,\,
  b' \le b,\, x = a' \sqcup b'$), automatic instance from distributive lattices with bottom, and
  order-isomorphism transfer.
- `IsDistribJoinSemilattice.exists_finset_sup_eq_of_le`,
  `IsDistribJoinSemilattice.exists_fin_sup_eq_of_le`,
  `IsDistribJoinSemilattice.exists_common_refinement`: finite join decomposition `(d_n)` and common
  refinement of finitely many finite join presentations.
- `IsDistribJoinSemilattice.exists_prime_ideal_disjoint`,
  `IsDistribJoinSemilattice.exists_prime_pfilter_disjoint`: Grätzer's Prime Ideal and Prime Filter
  Separation Theorems for distributive join-semilattices with zero.
- `Fin4SevenFamily`, `Fin4SevenFamily.instSemilatticeSup`, `Fin4SevenFamily.instBoundedOrder`,
  `Fin4SevenFamily.not_isDistribJoinSemilattice`, `Set.instIsDistribJoinSemilatticeFinFour`:
  nontrivial seven-element join-semilattice separation witness and distributive witness.

## References

* Tatyana Ivanova, *Contact join-semilattices*, arXiv:2012.00148 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

/-! ### Join-Semilattice Axioms, Ideals, Dual Ideals, and Prime Ideals -/

section JoinSemilatticeAxioms

namespace SemilatticeSup

/-- Constructs a `[SemilatticeSup L]` and `[OrderBot L]` instance pair on `[LE L] [Bot L] [Max L]`
from Grätzer's seven axioms `(1)–(7)` for join-semilattices with zero. -/
@[instance_reducible]
def ofOrderBotAxioms {L : Type*} [LE L] [Bot L] [Max L]
    (refl : ∀ x : L, x ≤ x)
    (antisymm : ∀ ⦃x y : L⦄, x ≤ y → y ≤ x → x = y)
    (trans : ∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → x ≤ z)
    (sup_comm : ∀ x y : L, x ⊔ y = y ⊔ x)
    (le_sup_left : ∀ x y : L, x ≤ x ⊔ y)
    (sup_le : ∀ ⦃x y z : L⦄, x ≤ z → y ≤ z → x ⊔ y ≤ z)
    (bot_le : ∀ x : L, ⊥ ≤ x) :
    SemilatticeSup L × OrderBot L :=
  let hSem : SemilatticeSup L :=
    { le := (· ≤ ·)
      sup := (· ⊔ ·)
      le_refl := refl
      le_trans := trans
      le_antisymm := antisymm
      le_sup_left := le_sup_left
      le_sup_right := fun x y ↦ sup_comm y x ▸ le_sup_left y x
      sup_le := sup_le }
  let hBot : OrderBot L := @OrderBot.mk L hSem.toLE ‹Bot L› bot_le
  (hSem, hBot)

/-- The seven Grätzer axioms `(1)–(7)` hold in any `[SemilatticeSup L] [OrderBot L]`. -/
theorem orderBotAxioms_of_semilatticeSup {L : Type*} [SemilatticeSup L] [OrderBot L] :
    (∀ x : L, x ≤ x) ∧
      (∀ ⦃x y : L⦄, x ≤ y → y ≤ x → x = y) ∧
      (∀ ⦃x y z : L⦄, x ≤ y → y ≤ z → x ≤ z) ∧
      (∀ x y : L, x ⊔ y = y ⊔ x) ∧
      (∀ x y : L, x ≤ x ⊔ y) ∧
      (∀ ⦃x y z : L⦄, x ≤ z → y ≤ z → x ⊔ y ≤ z) ∧
      (∀ x : L, ⊥ ≤ x) :=
  ⟨fun _ ↦ le_rfl, fun _ _ ↦ le_antisymm, fun _ _ _ ↦ le_trans,
    sup_comm, fun _ _ ↦ le_sup_left, fun _ _ _ ↦ sup_le, fun _ ↦ bot_le⟩

end SemilatticeSup

end JoinSemilatticeAxioms

namespace Order

section JoinIdealsAndDualIdeals

/-- In a join-semilattice `L`, a subset `I : Set L` is an order ideal (`Order.IsIdeal I`) if and
only if `I` is nonempty and satisfies `a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I` for all `a, b : L`. -/
theorem isIdeal_iff_mem_sup_iff {L : Type*} [SemilatticeSup L] {I : Set L} :
    IsIdeal I ↔ I.Nonempty ∧ ∀ ⦃a b : L⦄, a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I := by
  refine ⟨fun hI ↦ ⟨hI.Nonempty, fun a b ↦ ?_⟩, fun ⟨hne, hsup⟩ ↦ ?_⟩
  · refine ⟨fun hab ↦ ⟨hI.IsLowerSet le_sup_left hab, hI.IsLowerSet le_sup_right hab⟩, ?_⟩
    rintro ⟨ha, hb⟩
    obtain ⟨c, hc, hac, hbc⟩ := hI.Directed a ha b hb
    exact hI.IsLowerSet (sup_le hac hbc) hc
  · refine ⟨?_, hne, fun a ha b hb ↦ ⟨a ⊔ b, (hsup).mpr ⟨ha, hb⟩, le_sup_left, le_sup_right⟩⟩
    intro y x hxy hy
    have hsupEq : y ⊔ x = y := sup_eq_left.mpr hxy
    exact ((hsup).mp (hsupEq ▸ hy)).2

/-- Constructs an `Order.Ideal L` on `[SemilatticeSup L]` from nonemptiness and the join-membership
equivalence `a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I`. -/
def Ideal.ofSupIff {L : Type*} [SemilatticeSup L] (I : Set L) (hne : I.Nonempty)
    (hsup : ∀ ⦃a b : L⦄, a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I) : Ideal L :=
  (isIdeal_iff_mem_sup_iff.mpr ⟨hne, hsup⟩).toIdeal

/-- Membership in `Order.Ideal.ofSupIff` coincides with membership in the underlying set. -/
@[simp, grind =]
lemma Ideal.mem_ofSupIff {L : Type*} [SemilatticeSup L] {I : Set L} (hne : I.Nonempty)
    (hsup : ∀ ⦃a b : L⦄, a ⊔ b ∈ I ↔ a ∈ I ∧ b ∈ I) {x : L} :
    x ∈ Ideal.ofSupIff I hne hsup ↔ x ∈ I := Iff.rfl

/-- Characterization of a nonempty dual ideal (`Order.IsPFilter F`) on a preorder `L`: `F` is
nonempty, upward closed, and downward directed. -/
theorem isPFilter_iff_mem_of_le {L : Type*} [Preorder L] {F : Set L} :
    IsPFilter F ↔
      F.Nonempty ∧
        (∀ ⦃a x : L⦄, a ∈ F → a ≤ x → x ∈ F) ∧
        (∀ ⦃a b : L⦄, a ∈ F → b ∈ F → ∃ d ∈ F, d ≤ a ∧ d ≤ b) := by
  refine ⟨fun hF ↦ ⟨hF.Nonempty, fun a x ha hax ↦ hF.toPFilter.mem_of_le hax ha,
    fun a b ha hb ↦ hF.Directed a ha b hb⟩, fun ⟨hne, hup, hdir⟩ ↦ ?_⟩
  exact IsPFilter.of_def hne (fun a ha b hb ↦ hdir ha hb) (fun {_ _} h ha ↦ hup ha h)

/-- An ideal `I : Order.Ideal L` on a preorder `L` is prime if and only if `(I : Set L) ≠ Set.univ`
and its complement `(I : Set L)ᶜ` is a dual ideal (`Order.IsPFilter`). -/
theorem Ideal.isPrime_iff_compl_isPFilter {L : Type*} [Preorder L] {I : Ideal L} :
    I.IsPrime ↔ (I : Set L) ≠ Set.univ ∧ IsPFilter (I : Set L)ᶜ := by
  rw [Ideal.isPrime_iff, Ideal.isProper_iff]

/-- In a preorder `L`, an ideal `I` is prime if and only if `(I : Set L) ≠ Set.univ` and every
pair of elements outside `I` has a common lower bound outside `I`. -/
theorem Ideal.isPrime_iff_ne_univ_and_compl_directed {L : Type*} [Preorder L] {I : Ideal L} :
    I.IsPrime ↔
      (I : Set L) ≠ Set.univ ∧ ∀ ⦃a b : L⦄, a ∉ I → b ∉ I → ∃ d, d ∉ I ∧ d ≤ a ∧ d ≤ b := by
  rw [Ideal.isPrime_iff_compl_isPFilter, isPFilter_iff_mem_of_le]
  refine ⟨fun ⟨huniv, _, _, hdir⟩ ↦ ⟨huniv, hdir⟩, fun ⟨huniv, hdir⟩ ↦ ⟨huniv, ?_, ?_, hdir⟩⟩
  · exact Set.nonempty_compl.mpr huniv
  · exact fun a x ha hax hx ↦ ha (I.lower hax hx)

end JoinIdealsAndDualIdeals

end Order

/-! ### Distributive Join-Semilattices and Finite Refinement -/

/-- A join-semilattice with zero `(L, ≤, ⊥, ⊔)` is **distributive** (Grätzer's condition `(ad)`)
if whenever `x ≤ a ⊔ b`, there exist `a' ≤ a` and `b' ≤ b` such that `x = a' ⊔ b'`. -/
class IsDistribJoinSemilattice (L : Type*) [SemilatticeSup L] [OrderBot L] : Prop where
  /-- Grätzer's axiom `(ad)`: any `x ≤ a ⊔ b` decomposes as `a' ⊔ b'` with `a' ≤ a` and `b' ≤ b`. -/
  exists_sup_eq_of_le_sup : ∀ ⦃x a b : L⦄, x ≤ a ⊔ b → ∃ a' ≤ a, ∃ b' ≤ b, x = a' ⊔ b'

namespace IsDistribJoinSemilattice

/-- Equational characterization of `IsDistribJoinSemilattice`. -/
@[grind =]
theorem isDistribJoinSemilattice_iff {L : Type*} [SemilatticeSup L] [OrderBot L] :
    IsDistribJoinSemilattice L ↔
      ∀ ⦃x a b : L⦄, x ≤ a ⊔ b → ∃ a' ≤ a, ∃ b' ≤ b, x = a' ⊔ b' :=
  ⟨fun h ↦ h.exists_sup_eq_of_le_sup, fun h ↦ ⟨h⟩⟩

/-- Every distributive lattice with a bottom element is a distributive join-semilattice. -/
instance instOfDistribLattice {L : Type*} [DistribLattice L] [OrderBot L] :
    IsDistribJoinSemilattice L where
  exists_sup_eq_of_le_sup {x a b} hx :=
    ⟨x ⊓ a, inf_le_right, x ⊓ b, inf_le_right, by rw [← inf_sup_left, ← left_eq_inf.mpr hx]⟩

/-- Transport of `IsDistribJoinSemilattice` along an order isomorphism `L₁ ≃o L₂`. -/
theorem of_orderIso {L₁ L₂ : Type*} [SemilatticeSup L₁] [OrderBot L₁]
    [SemilatticeSup L₂] [OrderBot L₂] [IsDistribJoinSemilattice L₁] (e : L₁ ≃o L₂) :
    IsDistribJoinSemilattice L₂ where
  exists_sup_eq_of_le_sup {x a b} hx := by
    have hpre : e.symm x ≤ e.symm a ⊔ e.symm b := by
      simpa [map_sup] using e.symm.monotone hx
    obtain ⟨a', ha', b', hb', hxeq⟩ := exists_sup_eq_of_le_sup hpre
    refine ⟨e a', e.le_symm_apply.mp ha', e b', e.le_symm_apply.mp hb', ?_⟩
    calc
      x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = e (a' ⊔ b') := congrArg e hxeq
      _ = e a' ⊔ e b' := map_sup e a' b'

section Refinement

variable {L : Type*} [SemilatticeSup L] [OrderBot L] [IsDistribJoinSemilattice L]

/-- Generalized Grätzer join-decomposition over any finite index set `s : Finset ι`:
if `x ≤ s.sup f`, then `x = s.sup g` for some `g : ι → L` satisfying `∀ i ∈ s, g i ≤ f i`. -/
theorem exists_finset_sup_eq_of_le {ι : Type*} (s : Finset ι) {f : ι → L} {x : L}
    (hx : x ≤ s.sup f) :
    ∃ g : ι → L, (∀ i ∈ s, g i ≤ f i) ∧ x = s.sup g := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨fun _ ↦ ⊥, fun i hi ↦ False.elim (Finset.notMem_empty i hi), ?_⟩
    rw [Finset.sup_empty] at hx ⊢
    exact le_bot_iff.mp hx
  | @insert a t hat ih =>
    rw [Finset.sup_insert] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := exists_sup_eq_of_le_sup hx
    obtain ⟨g, hgf, hzsup⟩ := ih hz
    refine ⟨fun i ↦ if i = a then y else g i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hit
      · simpa using hy
      · have hne : i ≠ a := fun h ↦ hat (h ▸ hit)
        simpa [hne] using hgf i hit
    · have htsup : t.sup (fun i ↦ if i = a then y else g i) = t.sup g := by
        refine Finset.sup_congr rfl fun i hit ↦ ?_
        have hne : i ≠ a := fun h ↦ hat (h ▸ hit)
        simp [hne]
      rw [Finset.sup_insert, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), htsup, ← hzsup]

/-- Indexed `Fin (n + 1)` join-decomposition property `(d_{n+1})` for distributive
join-semilattices. -/
theorem exists_fin_sup_eq_of_le {n : ℕ} {f : Fin (n + 1) → L} {x : L}
    (hx : x ≤ Finset.univ.sup f) :
    ∃ g : Fin (n + 1) → L, (∀ i : Fin (n + 1), g i ≤ f i) ∧ x = Finset.univ.sup g := by
  obtain ⟨g, hg, heq⟩ := exists_finset_sup_eq_of_le Finset.univ hx
  exact ⟨g, fun i ↦ hg i (Finset.mem_univ i), heq⟩

/-- Common refinement lemma: if `x` is simultaneously expressed as `m + 1` finite joins of length
`i + 1` (`∀ j : Fin (m + 1), x = Finset.univ.sup (f j)`), then `x` admits a single finite join
presentation `x = Finset.univ.sup t` (`t : Fin (k + 1) → L`) such that each summand `t z` lies
below some summand `f j (l j)` in every presentation `j`. -/
theorem exists_common_refinement :
    ∀ {m i : ℕ} {x : L} {f : Fin (m + 1) → Fin (i + 1) → L},
      (∀ j : Fin (m + 1), x = Finset.univ.sup (f j)) →
      ∃ (k : ℕ) (t : Fin (k + 1) → L),
        x = Finset.univ.sup t ∧
        ∀ z : Fin (k + 1), ∃ l : Fin (m + 1) → Fin (i + 1), ∀ j : Fin (m + 1), t z ≤ f j (l j)
  | 0, i, x, f, hx => by
    refine ⟨i, f 0, hx 0, fun z ↦ ⟨fun _ ↦ z, fun j ↦ ?_⟩⟩
    obtain rfl : j = 0 := Fin.eq_zero j
    exact le_rfl
  | m + 1, i, x, f, hx => by
    obtain ⟨k, t, hxt, htle⟩ :=
      exists_common_refinement (f := fun j : Fin (m + 1) ↦ f j.succ) fun j ↦ hx j.succ
    have hsplit : ∀ z : Fin (k + 1),
        ∃ v : Fin (i + 1) → L, (∀ c : Fin (i + 1), v c ≤ f 0 c) ∧ t z = Finset.univ.sup v := by
      intro z
      refine exists_fin_sup_eq_of_le ?_
      rw [← hx 0, hxt]
      exact Finset.le_sup (Finset.mem_univ z)
    choose v hvle hvsup using hsplit
    let prodEquiv : Fin (k + 1) × Fin (i + 1) ≃ Fin ((k * i + k + i) + 1) :=
      finProdFinEquiv.trans
        (finCongr (by simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega))
    let f' : Fin ((k * i + k + i) + 1) → L :=
      fun w ↦ v (prodEquiv.symm w).1 (prodEquiv.symm w).2
    refine ⟨k * i + k + i, f', ?_, ?_⟩
    · refine le_antisymm ?_ ?_
      · rw [hxt]
        refine Finset.sup_le fun z _ ↦ ?_
        rw [hvsup z]
        refine Finset.sup_le fun c _ ↦ ?_
        have hmem := Finset.le_sup (f := f') (Finset.mem_univ (prodEquiv (z, c)))
        simpa [f'] using hmem
      · refine Finset.sup_le fun w _ ↦ ?_
        calc
          f' w = v (prodEquiv.symm w).1 (prodEquiv.symm w).2 := rfl
          _ ≤ Finset.univ.sup (v (prodEquiv.symm w).1) :=
            Finset.le_sup (Finset.mem_univ (prodEquiv.symm w).2)
          _ = t (prodEquiv.symm w).1 := (hvsup (prodEquiv.symm w).1).symm
          _ ≤ Finset.univ.sup t := Finset.le_sup (Finset.mem_univ (prodEquiv.symm w).1)
          _ = x := hxt.symm
    · intro w
      obtain ⟨l', hl'⟩ := htle (prodEquiv.symm w).1
      refine ⟨Fin.cons (prodEquiv.symm w).2 l', fun j ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact hvle (prodEquiv.symm w).1 (prodEquiv.symm w).2
      | succ j =>
        calc
          f' w = v (prodEquiv.symm w).1 (prodEquiv.symm w).2 := rfl
          _ ≤ Finset.univ.sup (v (prodEquiv.symm w).1) :=
            Finset.le_sup (Finset.mem_univ (prodEquiv.symm w).2)
          _ = t (prodEquiv.symm w).1 := (hvsup _).symm
          _ ≤ f j.succ (l' j) := hl' j

end Refinement

/-! ### Grätzer's Prime Ideal and Prime Filter Separation Theorems -/

section PrimeIdealSeparation

variable {L : Type*} [SemilatticeSup L] [OrderBot L]

private noncomputable def adjoinElemIdeal (P : Order.Ideal L) (a : L) : Order.Ideal L :=
  { toLowerSet :=
      { carrier := {x : L | ∃ p ∈ P, x ≤ p ⊔ a}
        lower' := fun _ _ hxy ⟨p, hp, hyp⟩ ↦ ⟨p, hp, hxy.trans hyp⟩ }
    nonempty' := ⟨⊥, ⟨⊥, P.bot_mem, bot_le⟩⟩
    directed' := fun _ ⟨p₁, hp₁, hx₁⟩ _ ⟨p₂, hp₂, hx₂⟩ ↦
      ⟨p₁ ⊔ p₂ ⊔ a, ⟨p₁ ⊔ p₂, P.sup_mem hp₁ hp₂, le_rfl⟩,
        hx₁.trans (sup_le_sup_right le_sup_left a),
        hx₂.trans (sup_le_sup_right le_sup_right a)⟩ }

private lemma le_adjoinElemIdeal (P : Order.Ideal L) (a : L) : P ≤ adjoinElemIdeal P a :=
  fun p hp ↦ ⟨p, hp, le_sup_left⟩

private lemma mem_adjoinElemIdeal_self (P : Order.Ideal L) (a : L) : a ∈ adjoinElemIdeal P a :=
  ⟨⊥, P.bot_mem, le_sup_right⟩

private lemma mem_adjoinElemIdeal_iff {P : Order.Ideal L} {a x : L} :
    x ∈ adjoinElemIdeal P a ↔ ∃ p ∈ P, x ≤ p ⊔ a := Iff.rfl

variable [IsDistribJoinSemilattice L]

/-- **Grätzer's Prime Ideal Separation Theorem**: In a distributive join-semilattice with zero `L`,
if an ideal `I : Order.Ideal L` and a nonempty dual ideal `F : Order.PFilter L` are disjoint, then
there exists a prime ideal `P : Order.Ideal L` extending `I` and disjoint from `F`. -/
theorem exists_prime_ideal_disjoint {I : Order.Ideal L} {F : Order.PFilter L}
    (hdisj : Disjoint (I : Set L) F) :
    ∃ P : Order.Ideal L, P.IsPrime ∧ I ≤ P ∧ Disjoint (P : Set L) F := by
  let S : Set (Order.Ideal L) := {J : Order.Ideal L | I ≤ J ∧ Disjoint (J : Set L) F}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ J ∈ c, J ≤ ub := by
    intro c hcS hch
    by_cases hne : c.Nonempty
    · obtain ⟨J₀, hJ₀c⟩ := hne
      let U : Order.Ideal L :=
        { toLowerSet :=
            { carrier := ⋃ J ∈ c, (J : Set L)
              lower' := fun x y hxy hy ↦ by
                rcases Set.mem_iUnion₂.mp hy with ⟨J, hJc, hyJ⟩
                exact Set.mem_iUnion₂.mpr ⟨J, hJc, J.lower hxy hyJ⟩ }
          nonempty' := ⟨⊥, Set.mem_iUnion₂.mpr ⟨J₀, hJ₀c, J₀.bot_mem⟩⟩
          directed' := fun x hx y hy ↦ by
            rcases Set.mem_iUnion₂.mp hx with ⟨J₁, hJ₁c, hxJ₁⟩
            rcases Set.mem_iUnion₂.mp hy with ⟨J₂, hJ₂c, hyJ₂⟩
            rcases hch.total hJ₁c hJ₂c with hle | hle
            · refine ⟨x ⊔ y, Set.mem_iUnion₂.mpr ⟨J₂, hJ₂c, J₂.sup_mem (hle hxJ₁) hyJ₂⟩,
                le_sup_left, le_sup_right⟩
            · refine ⟨x ⊔ y, Set.mem_iUnion₂.mpr ⟨J₁, hJ₁c, J₁.sup_mem hxJ₁ (hle hyJ₂)⟩,
                le_sup_left, le_sup_right⟩ }
      refine ⟨U, ⟨(hcS hJ₀c).1.trans fun x hx ↦ Set.mem_iUnion₂.mpr ⟨J₀, hJ₀c, hx⟩, ?_⟩,
        fun J hJc x hx ↦ Set.mem_iUnion₂.mpr ⟨J, hJc, hx⟩⟩
      rw [Set.disjoint_left]
      intro x hxU hxF
      rcases Set.mem_iUnion₂.mp hxU with ⟨J, hJc, hxJ⟩
      exact Set.disjoint_left.mp (hcS hJc).2 hxJ hxF
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨I, ⟨le_rfl, hdisj⟩, fun _ hJ ↦ False.elim hJ⟩
  obtain ⟨P, hPS, hPmax⟩ := zorn_le₀ S hchain
  have hPprime : P.IsPrime := by
    rw [Order.Ideal.isPrime_iff_ne_univ_and_compl_directed]
    refine ⟨?_, ?_⟩
    · intro huniv
      obtain ⟨f₀, hf₀⟩ := F.nonempty
      have hf₀P : f₀ ∈ P := by rw [← SetLike.mem_coe, huniv]; trivial
      exact Set.disjoint_left.mp hPS.2 hf₀P hf₀
    · intro a b haP hbP
      by_contra hno
      push Not at hno
      have not_disj_adjoin : ∀ c : L, c ∉ P → ∃ f ∈ F, ∃ p ∈ P, f ≤ p ⊔ c := by
        intro c hcP
        let J := adjoinElemIdeal P c
        have hIJ : I ≤ J := hPS.1.trans (le_adjoinElemIdeal P c)
        have hcJ : c ∈ J := mem_adjoinElemIdeal_self P c
        have hP_lt_J : ¬ J ≤ P := fun hle ↦ hcP (hle hcJ)
        have hnotS : ¬ Disjoint (J : Set L) F := fun hJF ↦
          hP_lt_J (hPmax ⟨hIJ, hJF⟩ (le_adjoinElemIdeal P c))
        obtain ⟨f, hfJ, hfF⟩ := Set.not_disjoint_iff.mp hnotS
        obtain ⟨p, hp, hfp⟩ := mem_adjoinElemIdeal_iff.mp hfJ
        exact ⟨f, hfF, p, hp, hfp⟩
      obtain ⟨f₁, hf₁F, p₁, hp₁P, hf₁le⟩ := not_disj_adjoin a haP
      obtain ⟨f₂, hf₂F, p₂, hp₂P, hf₂le⟩ := not_disj_adjoin b hbP
      obtain ⟨f, hfF, hff₁, hff₂⟩ := F.directed f₁ hf₁F f₂ hf₂F
      let p := p₁ ⊔ p₂
      have hpP : p ∈ P := P.sup_mem hp₁P hp₂P
      have hfa : f ≤ p ⊔ a := hff₁.trans (hf₁le.trans (sup_le_sup_right le_sup_left a))
      have hfb : f ≤ p ⊔ b := hff₂.trans (hf₂le.trans (sup_le_sup_right le_sup_right b))
      obtain ⟨q₁, hq₁p, d₁, hd₁a, hfqd⟩ := exists_sup_eq_of_le_sup hfa
      have hd₁fb : d₁ ≤ p ⊔ b := (le_sup_right.trans_eq hfqd.symm).trans hfb
      obtain ⟨q₂, hq₂p, d, hdb, hd₁qd⟩ := exists_sup_eq_of_le_sup hd₁fb
      have hdP : d ∈ P := by
        by_contra hdnotP
        exact hno d hdnotP ((le_sup_right.trans_eq hd₁qd.symm).trans hd₁a) hdb
      have hq₁P : q₁ ∈ P := P.lower hq₁p hpP
      have hq₂P : q₂ ∈ P := P.lower hq₂p hpP
      have hfP : f ∈ P := by
        rw [hfqd, hd₁qd]
        exact P.sup_mem hq₁P (P.sup_mem hq₂P hdP)
      exact Set.disjoint_left.mp hPS.2 hfP hfF
  exact ⟨P, hPprime, hPS.1, hPS.2⟩

/-- Dual formulation of Grätzer's separation theorem: in a distributive join-semilattice with zero
`L`, if an ideal `I` and a nonempty dual ideal `F` are disjoint, then there exists a prime filter
`G` extending `F` and disjoint from `I`. -/
theorem exists_prime_pfilter_disjoint {I : Order.Ideal L} {F : Order.PFilter L}
    (hdisj : Disjoint (I : Set L) F) :
    ∃ G : Order.PFilter L, G.IsPrime ∧ F ≤ G ∧ Disjoint (I : Set L) G := by
  obtain ⟨P, hPprime, hIP, hPF⟩ := exists_prime_ideal_disjoint hdisj
  let Gpair := Order.Ideal.primeComplEquiv L ⟨P, hPprime⟩
  refine ⟨Gpair.val, Gpair.property, fun x hxF ↦ ?_, ?_⟩
  · change x ∈ (P : Set L)ᶜ
    exact fun hxP ↦ Set.disjoint_left.mp hPF hxP hxF
  · rw [Set.disjoint_left]
    intro x hxI hxG
    have hxP : x ∈ P := hIP hxI
    exact hxG hxP

end PrimeIdealSeparation

end IsDistribJoinSemilattice

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Set (Fin 4)` forms a distributive join-semilattice with bottom. -/
theorem Set.instIsDistribJoinSemilatticeFinFour : IsDistribJoinSemilattice (Set (Fin 4)) :=
  inferInstance

/-- The explicit seven-element family of subsets of `Fin 4`
$\{\emptyset, \{0,1,2,3\}, \{0,2\}, \{1,3\}, \{0,1\}, \{0,1,2\}, \{0,1,3\}\}$, closed under binary
unions and containing $\emptyset$ and $\mathrm{univ}$, failing Grätzer's distributivity condition
`(ad)`. -/
def fin4SevenSet : Finset (Finset (Fin 4)) :=
  {∅, Finset.univ, {0, 2}, {1, 3}, {0, 1}, {0, 1, 2}, {0, 1, 3}}

/-- Carrier type of the seven-element family `fin4SevenSet`. -/
@[ext]
structure Fin4SevenFamily where
  /-- Underlying finite subset of `Fin 4`. -/
  val : Finset (Fin 4)
  /-- Proof that `val` belongs to `fin4SevenSet`. -/
  mem : val ∈ fin4SevenSet
  deriving DecidableEq

namespace Fin4SevenFamily

instance instPartialOrder : PartialOrder Fin4SevenFamily where
  le a b := a.val ⊆ b.val
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h1 h2 := Fin4SevenFamily.ext (Finset.Subset.antisymm h1 h2)

instance instSemilatticeSup : SemilatticeSup Fin4SevenFamily where
  sup a b :=
    ⟨a.val ∪ b.val,
      (by decide : ∀ x ∈ fin4SevenSet, ∀ y ∈ fin4SevenSet, x ∪ y ∈ fin4SevenSet)
        a.val a.mem b.val b.mem⟩
  le_sup_left _ _ := Finset.subset_union_left
  le_sup_right _ _ := Finset.subset_union_right
  sup_le _ _ _ h1 h2 := Finset.union_subset h1 h2

instance instBoundedOrder : BoundedOrder Fin4SevenFamily where
  top := ⟨Finset.univ, by decide⟩
  bot := ⟨∅, by decide⟩
  le_top a := Finset.subset_univ a.val
  bot_le a := Finset.empty_subset a.val

instance instNontrivial : Nontrivial Fin4SevenFamily where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have hval : (⊥ : Fin4SevenFamily).val = (⊤ : Fin4SevenFamily).val :=
      congrArg Fin4SevenFamily.val h
    have hmem : (0 : Fin 4) ∈ (∅ : Finset (Fin 4)) := by
      rw [show (∅ : Finset (Fin 4)) = (⊥ : Fin4SevenFamily).val from rfl, hval]
      exact Finset.mem_univ 0
    simp at hmem⟩

@[simp, grind =] lemma le_iff_val_subset {a b : Fin4SevenFamily} :
    a ≤ b ↔ a.val ⊆ b.val := Iff.rfl

@[simp, grind =] lemma val_sup (a b : Fin4SevenFamily) :
    (a ⊔ b).val = a.val ∪ b.val := rfl

@[simp, grind =] lemma val_bot : (⊥ : Fin4SevenFamily).val = ∅ := rfl

@[simp, grind =] lemma val_top : (⊤ : Fin4SevenFamily).val = Finset.univ := rfl

/-- Negative separation witness: `Fin4SevenFamily` is a nontrivial bounded join-semilattice that
is **not** distributive (`IsDistribJoinSemilattice`), because $\{0,1\} \subseteq \{0,2\} \cup
\{1,3\}$ admits no decomposition $\{0,1\} = a' \cup b'$ inside `Fin4SevenFamily` with
$a' \subseteq \{0,2\}$ and $b' \subseteq \{1,3\}$. -/
theorem not_isDistribJoinSemilattice : ¬ IsDistribJoinSemilattice Fin4SevenFamily := by
  intro hdist
  let x : Fin4SevenFamily := ⟨{0, 1}, by decide⟩
  let a : Fin4SevenFamily := ⟨{0, 2}, by decide⟩
  let b : Fin4SevenFamily := ⟨{1, 3}, by decide⟩
  have hx : x ≤ a ⊔ b := by
    rw [le_iff_val_subset, val_sup]
    decide
  obtain ⟨a', ha', b', hb', hxeq⟩ := hdist.exists_sup_eq_of_le_sup hx
  have hxval : ({0, 1} : Finset (Fin 4)) = a'.val ∪ b'.val := congrArg Fin4SevenFamily.val hxeq
  have h1 : ∀ s ∈ fin4SevenSet, ∀ t ∈ fin4SevenSet,
      s ⊆ ({0, 2} : Finset (Fin 4)) → t ⊆ ({1, 3} : Finset (Fin 4)) →
      ({0, 1} : Finset (Fin 4)) ≠ s ∪ t := by decide
  exact h1 a'.val a'.mem b'.val b'.mem ha' hb' hxval

end Fin4SevenFamily

end Witnesses
