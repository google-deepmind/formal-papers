module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.Padics.Module

/-!
# Profinite $\mathbb{Z}_p$-Extensions, Layer Classification, and the Rational Cyclotomic Tower

This module formalizes the closed-subgroup structure of the additive profinite group of $p$-adic
integers $\mathbb{Z}_p$ (written multiplicatively as `Multiplicative ℤ_[p]`), the Galois-theoretic
subfield and open-subgroup classification of arbitrary $\mathbb{Z}_p$-extensions $L / K$ of fields,
and the explicit construction of the rational cyclotomic $\mathbb{Z}_p$-extension
$\mathbb{Q}_{\infty, p} / \mathbb{Q}$ for every prime $p$ (including $p = 2$).

First, we equip `ClosedSubgroup G` with its canonical `CompleteLattice` structure on Hausdorff
topological groups and combine `TauCeti.padicIntLevel`,
`TauCeti.closedAddSubgroupPadicIntSubmoduleOrderIso`, and the discrete valuation ring ideal theory
of `ℤ_[p]` to prove that every closed subgroup of `Multiplicative ℤ_[p]` is either `⊥` or uniquely
of the form `Iwasawa.padicIntClosedLevel p n` ($p^n \mathbb{Z}_p$), assembling the explicit order
isomorphism `Iwasawa.padicIntClosedSubgroupOrderIso : ℕ∞ᵒᵈ ≃o ClosedSubgroup (Multiplicative ℤ_[p])`
and proving topological characteristic invariance under every continuous group automorphism.

Second, we define the mixin predicate `Iwasawa.IsZpExtension p K L` and establish Washington's
complete rigidity theorem: every $\mathbb{Z}_p$-extension admits a canonical generator-independent
filtration `Iwasawa.zpGaloisLevel p K L n` of unique open normal subgroups of index $p^n$ with
cyclic quotients isomorphic to `Multiplicative (ZMod (p ^ n))` and trivial intersection, fixed
finite Galois layers `Iwasawa.zpLayer p K L n` of exact degree $p^n$ over $K$, and an explicit
complete-lattice order isomorphism
`Iwasawa.zpIntermediateFieldOrderIso p K L : ℕ∞ ≃o IntermediateField K L` sending `(n : ℕ)` to
`zpLayer p K L n` and `⊤` to `⊤`.

Finally, composing `TauCeti.continuousLocalCyclotomicCharacter p ℚ` with the $\mathbb{Z}_p$-factor
projection of `TauCeti.padicIntUnitsEquivZModUnitsProd p` produces the surjective continuous
character `Iwasawa.ratCyclotomicZpChar p` whose kernel cuts out the rational cyclotomic
$\mathbb{Z}_p$-extension `Iwasawa.ratCyclotomicZpExtension p` for every prime $p$, contrasted with
the non-existence of $\mathbb{Z}_p$-extensions among finite-dimensional extensions.

## Main declarations

* `ClosedSubgroup.instCompleteLattice`: complete lattice structure on closed subgroups of a $T_1$
  topological group.
* `Iwasawa.padicIntClosedLevel`: the closed subgroup $p^n \mathbb{Z}_p$ of
  `Multiplicative ℤ_[p]` corresponding to `TauCeti.padicIntLevel p n`.
* `Iwasawa.closedSubgroup_padicInt_eq_bot_or_existsUnique`: dichotomy classifying every closed
  subgroup of `Multiplicative ℤ_[p]` as `⊥` or `padicIntClosedLevel p n` for a unique `n : ℕ`.
* `Iwasawa.padicIntClosedSubgroupOrderIso`: order isomorphism
  `ℕ∞ᵒᵈ ≃o ClosedSubgroup (Multiplicative ℤ_[p])`.
* `Iwasawa.map_aut_closedSubgroup_padicInt`: characteristic invariance of every closed subgroup of
  `Multiplicative ℤ_[p]` under continuous group automorphisms.
* `Iwasawa.IsZpExtension`: mixin class asserting that $L / K$ is Galois with
  `Nonempty (Gal(L/K) ≃ₜ* Multiplicative ℤ_[p])`.
* `Iwasawa.zpGaloisLevel`, `Iwasawa.zpLayer`: the canonical open normal subgroup $\Gamma_n$ of
  index $p^n$ and its fixed cyclic intermediate field $K_n = L^{\Gamma_n}$ of degree $p^n$.
* `Iwasawa.zpIntermediateFieldOrderIso`: order isomorphism `ℕ∞ ≃o IntermediateField K L`
  classifying all intermediate fields of a $\mathbb{Z}_p$-extension.
* `Iwasawa.ratCyclotomicZpChar`, `Iwasawa.ratCyclotomicZpExtension`,
  `Iwasawa.instIsZpExtensionRatCyclotomic`: the surjective rational cyclotomic $\mathbb{Z}_p$
  character and the rational cyclotomic tower $\mathbb{Q}_{\infty, p} / \mathbb{Q}$ for every
  prime $p$.
* `Iwasawa.not_isZpExtension_of_finiteDimensional`, `Iwasawa.not_isZpExtension_self`: negative
  witnesses showing that no finite-dimensional extension is a $\mathbb{Z}_p$-extension.
-/

public section

open TauCeti

namespace ClosedSubgroup

section Basic
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The whole group `G` as the top closed subgroup. -/
@[to_additive /-- The whole additive group `G` as the top closed additive subgroup. -/]
instance instTop : Top (ClosedSubgroup G) := ⟨⟨⊤, isClosed_univ⟩⟩

/-- Every element of `G` belongs to the top closed subgroup `⊤`. -/
@[to_additive (attr := simp)
  /-- Every element of `G` belongs to the top closed additive subgroup `⊤`. -/]
theorem mem_top (x : G) : x ∈ (⊤ : ClosedSubgroup G) := trivial

/-- The underlying subgroup of `⊤ : ClosedSubgroup G` is `⊤ : Subgroup G`. -/
@[to_additive (attr := simp)
  /-- The underlying additive subgroup of `⊤ : ClosedAddSubgroup G` is `⊤`. -/]
theorem toSubgroup_top : (⊤ : ClosedSubgroup G).toSubgroup = ⊤ := by rfl

/-- `ClosedSubgroup G` has `⊤` as greatest element. -/
@[to_additive /-- `ClosedAddSubgroup G` has `⊤` as greatest element. -/]
instance instOrderTop : OrderTop (ClosedSubgroup G) where
  top := ⊤
  le_top _ := Set.subset_univ _

/-- Arbitrary intersection of closed subgroups is a closed subgroup. -/
@[to_additive /-- Arbitrary intersection of closed additive subgroups. -/]
instance instInfSet : InfSet (ClosedSubgroup G) where
  sInf S := ⟨⨅ s ∈ S, s.toSubgroup, by
    change IsClosed ((⨅ s ∈ S, s.toSubgroup : Subgroup G) : Set G)
    push_cast
    exact isClosed_biInter fun s _ ↦ s.isClosed'⟩

/-- The underlying subgroup of `sInf S` is the infimum of the underlying subgroups in `S`. -/
@[to_additive (attr := simp)
  /-- The underlying additive subgroup of `sInf S` is the infimum over `S`. -/]
theorem toSubgroup_sInf (S : Set (ClosedSubgroup G)) :
    (sInf S).toSubgroup = ⨅ s ∈ S, s.toSubgroup := by rfl

/-- The underlying subgroup of an indexed infimum `⨅ i, f i` is `⨅ i, (f i).toSubgroup`. -/
@[to_additive (attr := simp)
  /-- The underlying additive subgroup of `⨅ i, f i` is `⨅ i, (f i).toAddSubgroup`. -/]
theorem toSubgroup_iInf {ι : Sort*} (f : ι → ClosedSubgroup G) :
    (⨅ i, f i).toSubgroup = ⨅ i, (f i).toSubgroup := by rw [iInf, toSubgroup_sInf, iInf_range]

/-- Order on `ClosedSubgroup G` agrees with inclusion of underlying subgroups. -/
@[to_additive (attr := simp)
  /-- Order on `ClosedAddSubgroup G` agrees with inclusion of underlying additive subgroups. -/]
theorem toSubgroup_le_toSubgroup {U V : ClosedSubgroup G} :
    U.toSubgroup ≤ V.toSubgroup ↔ U ≤ V := Iff.rfl

/-- `ClosedSubgroup G` forms a complete inf-semilattice under intersection. -/
@[to_additive /-- `ClosedAddSubgroup G` forms a complete inf-semilattice under intersection. -/]
instance instCompleteSemilatticeInf : CompleteSemilatticeInf (ClosedSubgroup G) where
  isGLB_sInf _ := .of_image toSubgroup_le_toSubgroup isGLB_biInf

end Basic

section T1Space
variable {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]

/-- The trivial subgroup `{1}` as the bottom closed subgroup of a $T_1$ group. -/
@[to_additive /-- The trivial subgroup `{0}` as the bottom closed additive subgroup. -/]
instance instBot : Bot (ClosedSubgroup G) := ⟨⟨⊥, isClosed_singleton⟩⟩

/-- An element belongs to the bottom closed subgroup `⊥` if and only if it equals `1`. -/
@[to_additive (attr := simp)
  /-- An element belongs to the bottom closed additive subgroup `⊥` iff it equals `0`. -/]
theorem mem_bot {x : G} : x ∈ (⊥ : ClosedSubgroup G) ↔ x = 1 := Subgroup.mem_bot

/-- The underlying subgroup of `⊥ : ClosedSubgroup G` is `⊥ : Subgroup G`. -/
@[to_additive (attr := simp)
  /-- The underlying additive subgroup of `⊥ : ClosedAddSubgroup G` is `⊥`. -/]
theorem toSubgroup_bot : (⊥ : ClosedSubgroup G).toSubgroup = ⊥ := by rfl

/-- `ClosedSubgroup G` has `⊥` as least element when `G` is $T_1$. -/
@[to_additive /-- `ClosedAddSubgroup G` has `⊥` as least element when `G` is $T_1$. -/]
instance instOrderBot : OrderBot (ClosedSubgroup G) where
  bot := ⊥
  bot_le s _ hx := Subgroup.mem_bot.mp hx ▸ s.one_mem

end T1Space

section IsTopologicalGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Join of two closed subgroups as the topological closure of their subgroup join. -/
@[to_additive /-- Join of two closed additive subgroups via topological closure. -/]
instance instMax : Max (ClosedSubgroup G) where
  max U V := ⟨(U.toSubgroup ⊔ V.toSubgroup).topologicalClosure,
    Subgroup.isClosed_topologicalClosure _⟩

/-- Supremum of a set of closed subgroups as the topological closure of their subgroup supremum. -/
@[to_additive /-- Supremum of closed additive subgroups via topological closure. -/]
instance instSupSet : SupSet (ClosedSubgroup G) where
  sSup S := ⟨(⨆ s ∈ S, s.toSubgroup).topologicalClosure,
    Subgroup.isClosed_topologicalClosure _⟩

/-- `ClosedSubgroup G` is a sup-semilattice in any topological group. -/
@[to_additive /-- `ClosedAddSubgroup G` is a sup-semilattice in any topological additive group. -/]
instance instSemilatticeSup : SemilatticeSup (ClosedSubgroup G) where
  sup := (· ⊔ ·)
  le_sup_left U V := (le_sup_left : U.toSubgroup ≤ U.toSubgroup ⊔ V.toSubgroup).trans
    (Subgroup.le_topologicalClosure _)
  le_sup_right U V := (le_sup_right : V.toSubgroup ≤ U.toSubgroup ⊔ V.toSubgroup).trans
    (Subgroup.le_topologicalClosure _)
  sup_le _ _ W hU hV := Subgroup.topologicalClosure_minimal _ (sup_le hU hV) W.isClosed'

/-- `ClosedSubgroup G` is a complete sup-semilattice in any topological group. -/
@[to_additive /-- `ClosedAddSubgroup G` is a complete sup-semilattice. -/]
instance instCompleteSemilatticeSup : CompleteSemilatticeSup (ClosedSubgroup G) where
  isLUB_sSup _ := ⟨fun _ hs ↦
      (le_biSup (fun t : ClosedSubgroup G ↦ t.toSubgroup) hs).trans
        (Subgroup.le_topologicalClosure _),
    fun b hb ↦ Subgroup.topologicalClosure_minimal _ (iSup₂_le hb) b.isClosed'⟩

/-- `ClosedSubgroup G` is a lattice in any topological group. -/
@[to_additive /-- `ClosedAddSubgroup G` is a lattice in any topological additive group. -/]
instance instLattice : Lattice (ClosedSubgroup G) where

/-- `ClosedSubgroup G` is a complete lattice in any $T_1$ topological group. -/
@[to_additive /-- `ClosedAddSubgroup G` is a complete lattice in any $T_1$ group. -/]
instance instCompleteLattice [T1Space G] : CompleteLattice (ClosedSubgroup G) where

end IsTopologicalGroup

end ClosedSubgroup

namespace Iwasawa

/-! ### Closed subgroups of $\mathbb{Z}_p$ -/

section PadicClosedSubgroups
variable (p : ℕ) [hp : Fact p.Prime]

/-- The $n$-th congruence level $p^n \mathbb{Z}_p$ (`TauCeti.padicIntLevel p n`) bundled as a
closed subgroup of `Multiplicative ℤ_[p]`. -/
noncomputable def padicIntClosedLevel (n : ℕ) : ClosedSubgroup (Multiplicative ℤ_[p]) where
  toSubgroup := (padicIntLevel p n).toSubgroup
  isClosed' := (padicIntLevel p n).toOpenSubgroup.isClosed

/-- Definitional expansion of `Iwasawa.padicIntClosedLevel`. -/
theorem padicIntClosedLevel_def (n : ℕ) :
    padicIntClosedLevel p n =
      ⟨(padicIntLevel p n).toSubgroup, (padicIntLevel p n).toOpenSubgroup.isClosed⟩ := by rfl

/-- The underlying subgroup of `padicIntClosedLevel p n` is `(padicIntLevel p n).toSubgroup`. -/
@[simp, grind =]
theorem padicIntClosedLevel_toSubgroup (n : ℕ) :
    (padicIntClosedLevel p n).toSubgroup = (padicIntLevel p n).toSubgroup := by rfl

/-- An element `x : Multiplicative ℤ_[p]` belongs to `padicIntClosedLevel p n` if and only if
`p ^ n ∣ x.toAdd`. -/
@[simp, grind =]
theorem mem_padicIntClosedLevel_iff {n : ℕ} {x : Multiplicative ℤ_[p]} :
    x ∈ padicIntClosedLevel p n ↔ (p : ℤ_[p]) ^ n ∣ x.toAdd := mem_padicIntLevel_iff p n

/-- At level `0`, the congruence closed subgroup `padicIntClosedLevel p 0` is `⊤`. -/
@[simp, grind =]
theorem padicIntClosedLevel_zero : padicIntClosedLevel p 0 = ⊤ := SetLike.ext fun _ ↦ by simp

/-- Every congruence level $p^n \mathbb{Z}_p$ is nontrivial ($p^n \neq 0$ in $\mathbb{Z}_p$). -/
@[simp]
theorem padicIntClosedLevel_ne_bot (n : ℕ) : padicIntClosedLevel p n ≠ ⊥ := by
  intro h
  have hmem : Multiplicative.ofAdd ((p : ℤ_[p]) ^ n) ∈ padicIntClosedLevel p n := by simp
  rw [h] at hmem
  have hzero : ((p : ℤ_[p]) ^ n) = 0 := by
    simpa using congrArg Multiplicative.toAdd (ClosedSubgroup.mem_bot.mp hmem)
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) hzero

/-- Order-reversal of $p$-adic levels: $p^n \mathbb{Z}_p \le p^m \mathbb{Z}_p \iff m \le n$. -/
@[simp, grind =]
theorem padicIntClosedLevel_le_iff {m n : ℕ} :
    padicIntClosedLevel p n ≤ padicIntClosedLevel p m ↔ m ≤ n := by
  constructor
  · intro h
    have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hmem : Multiplicative.ofAdd ((p : ℤ_[p]) ^ n) ∈ padicIntClosedLevel p m := h (by simp)
    have hdvd : (p : ℤ_[p]) ^ m ∣ (p : ℤ_[p]) ^ n := by
      simpa using (mem_padicIntClosedLevel_iff p).mp hmem
    have hspan := (PadicInt.mem_span_pow_iff_le_valuation _ hp0 m).mp
      (Ideal.mem_span_singleton.mpr hdvd)
    have hval : ((p : ℤ_[p]) ^ n).valuation = n := by simp
    omega
  · intro hmn x hx
    exact (mem_padicIntClosedLevel_iff p).mpr
      ((pow_dvd_pow (p : ℤ_[p]) hmn).trans ((mem_padicIntClosedLevel_iff p).mp hx))

/-- The level assignment $n \mapsto p^n \mathbb{Z}_p$ on closed subgroups is injective. -/
theorem padicIntClosedLevel_injective : Function.Injective (padicIntClosedLevel p) :=
  fun _ _ hmn ↦ le_antisymm ((padicIntClosedLevel_le_iff p).mp hmn.ge)
    ((padicIntClosedLevel_le_iff p).mp hmn.le)

/-- Two $p$-adic closed levels `padicIntClosedLevel p m` and `padicIntClosedLevel p n` coincide
if and only if `m = n`. -/
@[simp, grind =]
theorem padicIntClosedLevel_inj {m n : ℕ} :
    padicIntClosedLevel p m = padicIntClosedLevel p n ↔ m = n :=
  (padicIntClosedLevel_injective p).eq_iff

/-- The intersection $\bigcap_{n \in \mathbb{N}} p^n \mathbb{Z}_p$ in `Multiplicative ℤ_[p]` is
trivial. -/
@[simp]
theorem iInf_padicIntLevel : (⨅ n : ℕ, (padicIntLevel p n).toSubgroup) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  have hall : ∀ n : ℕ, PadicInt.toZModPow n x.toAdd = 0 := fun n ↦ by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact (mem_padicIntLevel_iff p n).mp (Subgroup.mem_iInf.mp hx n)
  exact Multiplicative.toAdd.injective
    (PadicInt.ext_of_toZModPow.mp fun n ↦ by simpa using hall n)

/-- The intersection `⨅ n, padicIntClosedLevel p n` in `ClosedSubgroup (Multiplicative ℤ_[p])` is
`⊥`. -/
@[simp]
theorem iInf_padicIntClosedLevel : (⨅ n : ℕ, padicIntClosedLevel p n) = ⊥ :=
  ClosedSubgroup.toSubgroup_injective (by simp [iInf_padicIntLevel])

/-- Every closed subgroup of `Multiplicative ℤ_[p]` is either trivial (`⊥`) or equal to
`padicIntClosedLevel p n` ($p^n \mathbb{Z}_p$) for a unique $n \in \mathbb{N}$. -/
theorem closedSubgroup_padicInt_eq_bot_or_existsUnique
    (H : ClosedSubgroup (Multiplicative ℤ_[p])) :
    H = ⊥ ∨ ∃! n : ℕ, H = padicIntClosedLevel p n := by
  let Ha : ClosedAddSubgroup ℤ_[p] :=
    ⟨AddSubgroup.toSubgroup.symm H.toSubgroup, H.isClosed'.preimage continuous_ofAdd⟩
  let I : Ideal ℤ_[p] := ((closedAddSubgroupPadicIntSubmoduleOrderIso p) Ha).toSubmodule
  have hxI (x : Multiplicative ℤ_[p]) : x ∈ H ↔ x.toAdd ∈ I := by
    change x ∈ H ↔ x.toAdd ∈ ((closedAddSubgroupPadicIntSubmoduleOrderIso p) Ha).toSubmodule
    rw [ClosedSubmodule.mem_toSubmodule_iff, closedAddSubgroupPadicIntSubmoduleOrderIso_apply,
      ClosedAddSubgroup.mem_toPadicIntSubmodule]
    exact Iff.rfl
  by_cases hI : I = ⊥
  · left
    refine SetLike.ext fun x ↦ ?_
    rw [ClosedSubgroup.mem_bot, hxI x, hI, Ideal.mem_bot]
    exact ⟨fun h ↦ Multiplicative.toAdd.injective (by simpa using h), fun h ↦ by simp [h]⟩
  · right
    obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hI
    have hHn : H = padicIntClosedLevel p n :=
      SetLike.ext fun x ↦ by rw [hxI x, hn, Ideal.mem_span_singleton, mem_padicIntClosedLevel_iff]
    exact ⟨n, hHn, fun m hm ↦ (padicIntClosedLevel_inj p).mp (hm.symm.trans hHn)⟩

private noncomputable def padicIntClosedSubgroupOfENat :
    ℕ∞ → ClosedSubgroup (Multiplicative ℤ_[p])
  | (n : ℕ) => padicIntClosedLevel p n
  | ⊤ => ⊥

private theorem padicIntClosedSubgroupOfENat_top : padicIntClosedSubgroupOfENat p ⊤ = ⊥ := rfl

private theorem padicIntClosedSubgroupOfENat_nat (n : ℕ) :
    padicIntClosedSubgroupOfENat p (n : ℕ∞) = padicIntClosedLevel p n := rfl

private theorem padicIntClosedSubgroupOfENat_le_iff {a b : ℕ∞} :
    padicIntClosedSubgroupOfENat p a ≤ padicIntClosedSubgroupOfENat p b ↔ b ≤ a := by
  cases a with
  | top => cases b <;> simp [padicIntClosedSubgroupOfENat_top, padicIntClosedSubgroupOfENat_nat]
  | coe n =>
    cases b with
    | top =>
      rw [padicIntClosedSubgroupOfENat_nat, padicIntClosedSubgroupOfENat_top]
      simp [padicIntClosedLevel_ne_bot p n, ENat.natCast_ne_top]
    | coe m =>
      rw [padicIntClosedSubgroupOfENat_nat, padicIntClosedSubgroupOfENat_nat]
      simp

private theorem padicIntClosedSubgroupOfENat_injective :
    Function.Injective (padicIntClosedSubgroupOfENat p) :=
  fun _ _ h ↦ le_antisymm ((padicIntClosedSubgroupOfENat_le_iff p).mp h.ge)
    ((padicIntClosedSubgroupOfENat_le_iff p).mp h.le)

/-- Order isomorphism between $(\mathbb{N} \cup \{\infty\})^{\mathrm{op}}$ and the complete lattice
of closed subgroups of `Multiplicative ℤ_[p]`, sending $(n : \mathbb{N})$ to $p^n \mathbb{Z}_p$
(`padicIntClosedLevel p n`) and $\bot$ (the order-dual of $\top = \infty$) to `⊥`. -/
noncomputable def padicIntClosedSubgroupOrderIso :
    ℕ∞ᵒᵈ ≃o ClosedSubgroup (Multiplicative ℤ_[p]) :=
  OrderIso.ofSurjective
    { toFun a := padicIntClosedSubgroupOfENat p (OrderDual.ofDual a)
      inj' _ _ h := OrderDual.ofDual.injective (padicIntClosedSubgroupOfENat_injective p h)
      map_rel_iff' := padicIntClosedSubgroupOfENat_le_iff p }
    fun H ↦ by
      rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p H with rfl | ⟨n, rfl, _⟩
      · exact ⟨OrderDual.toDual ⊤, rfl⟩
      · exact ⟨OrderDual.toDual (n : ℕ∞), rfl⟩

/-- Evaluating `padicIntClosedSubgroupOrderIso p` at `(n : ℕ∞ᵒᵈ)` yields
`padicIntClosedLevel p n`. -/
@[simp, grind =]
theorem padicIntClosedSubgroupOrderIso_apply_nat (n : ℕ) :
    padicIntClosedSubgroupOrderIso p (n : ℕ∞ᵒᵈ) = padicIntClosedLevel p n := by
  rfl

/-- Evaluation of `padicIntClosedSubgroupOrderIso` on `OrderDual.toDual (n : ℕ∞)`. -/
@[grind =]
theorem padicIntClosedSubgroupOrderIso_apply_toDual_nat (n : ℕ) :
    padicIntClosedSubgroupOrderIso p (OrderDual.toDual (n : ℕ∞)) = padicIntClosedLevel p n := by
  rfl

/-- Evaluation of `padicIntClosedSubgroupOrderIso` at `⊥ : ℕ∞ᵒᵈ`. -/
@[grind =]
theorem padicIntClosedSubgroupOrderIso_apply_bot :
    padicIntClosedSubgroupOrderIso p ⊥ = ⊥ := (padicIntClosedSubgroupOrderIso p).map_bot

/-- Evaluation of `padicIntClosedSubgroupOrderIso` on `OrderDual.toDual (⊤ : ℕ∞)`. -/
theorem padicIntClosedSubgroupOrderIso_apply_toDual_top :
    padicIntClosedSubgroupOrderIso p (OrderDual.toDual (⊤ : ℕ∞)) = ⊥ := by rfl

/-- Evaluation of `padicIntClosedSubgroupOrderIso` at `⊤ : ℕ∞ᵒᵈ`. -/
@[grind =]
theorem padicIntClosedSubgroupOrderIso_apply_top :
    padicIntClosedSubgroupOrderIso p ⊤ = ⊤ := (padicIntClosedSubgroupOrderIso p).map_top

/-- Applying `(padicIntClosedSubgroupOrderIso p).symm` to `padicIntClosedLevel p n` yields
`(n : ℕ∞ᵒᵈ)`. -/
@[simp, grind =]
theorem padicIntClosedSubgroupOrderIso_symm_padicIntClosedLevel (n : ℕ) :
    (padicIntClosedSubgroupOrderIso p).symm (padicIntClosedLevel p n) = (n : ℕ∞ᵒᵈ) :=
  (padicIntClosedSubgroupOrderIso p).symm_apply_eq.mpr
    (padicIntClosedSubgroupOrderIso_apply_nat p n).symm

/-- Evaluation of `(padicIntClosedSubgroupOrderIso p).symm` on the trivial subgroup `⊥`. -/
@[grind =]
theorem padicIntClosedSubgroupOrderIso_symm_bot :
    (padicIntClosedSubgroupOrderIso p).symm ⊥ = ⊥ :=
  (padicIntClosedSubgroupOrderIso p).symm.map_bot

/-- Evaluation of `(padicIntClosedSubgroupOrderIso p).symm` on the full group `⊤`. -/
@[grind =]
theorem padicIntClosedSubgroupOrderIso_symm_top :
    (padicIntClosedSubgroupOrderIso p).symm ⊤ = ⊤ :=
  (padicIntClosedSubgroupOrderIso p).symm.map_top

/-- Inverse characterization of `padicIntClosedSubgroupOrderIso`: a closed subgroup maps to the
dual of `(n : ℕ∞)` iff it equals `padicIntClosedLevel p n`. -/
theorem padicIntClosedSubgroupOrderIso_symm_eq_nat_iff
    {H : ClosedSubgroup (Multiplicative ℤ_[p])} {n : ℕ} :
    (padicIntClosedSubgroupOrderIso p).symm H = OrderDual.toDual (n : ℕ∞) ↔
      H = padicIntClosedLevel p n := by
  rw [(padicIntClosedSubgroupOrderIso p).symm_apply_eq,
    padicIntClosedSubgroupOrderIso_apply_toDual_nat]

/-- Inverse characterization at `⊥`: a closed subgroup maps to `⊥` (dual of `⊤ : ℕ∞`) iff it is
`⊥`. -/
theorem padicIntClosedSubgroupOrderIso_symm_eq_bot_iff
    {H : ClosedSubgroup (Multiplicative ℤ_[p])} :
    (padicIntClosedSubgroupOrderIso p).symm H = ⊥ ↔ H = ⊥ := by
  rw [(padicIntClosedSubgroupOrderIso p).symm_apply_eq,
    padicIntClosedSubgroupOrderIso_apply_bot]

/-- Every closed subgroup of `Multiplicative ℤ_[p]` is topologically characteristic: it is fixed
under transport along every continuous group automorphism of `Multiplicative ℤ_[p]`. -/
@[simp]
theorem map_aut_closedSubgroup_padicInt
    (α : Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p])
    (H : ClosedSubgroup (Multiplicative ℤ_[p])) :
    α.closedSubgroupOrderIso H = H := by
  rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p H with rfl | ⟨n, rfl, _⟩
  · exact α.closedSubgroupOrderIso.map_bot
  · let φ : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] := α.symm.toContinuousMonoidHom
    have hφ (y : Multiplicative ℤ_[p]) :
        (α.symm y).toAdd = (α.symm (Multiplicative.ofAdd 1)).toAdd * y.toAdd :=
      toAdd_apply_multiplicative_padicInt φ y
    have hu : IsUnit (α.symm (Multiplicative.ofAdd 1)).toAdd := by
      refine isUnit_iff_exists_inv.mpr ⟨(α (Multiplicative.ofAdd 1)).toAdd, ?_⟩
      have h1 := hφ (α (Multiplicative.ofAdd 1))
      rw [α.symm_apply_apply, toAdd_ofAdd] at h1
      exact h1.symm
    refine SetLike.ext fun x ↦ ?_
    rw [α.mem_closedSubgroupOrderIso, mem_padicIntClosedLevel_iff, mem_padicIntClosedLevel_iff,
      hφ x, hu.dvd_mul_left]

/-- Underlying `Subgroup.map` form of characteristic invariance of closed subgroups of
`Multiplicative ℤ_[p]`. -/
theorem subgroup_map_aut_closedSubgroup_padicInt
    (α : Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p])
    (H : ClosedSubgroup (Multiplicative ℤ_[p])) :
    H.toSubgroup.map α.toMulEquiv.toMonoidHom = H.toSubgroup := by
  have h := congrArg ClosedSubgroup.toSubgroup (map_aut_closedSubgroup_padicInt p α H)
  rwa [α.closedSubgroupOrderIso_apply_toSubgroup] at h

/-- Preimage (`OpenNormalSubgroup.comap`) invariance of `padicIntLevel p n` under every continuous
automorphism of `Multiplicative ℤ_[p]`. -/
@[simp]
theorem comap_aut_padicIntLevel
    (α : Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) :
    (padicIntLevel p n).comap (α : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p])
      (show Continuous (α : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p]) from α.continuous) =
      padicIntLevel p n := by
  have h := map_aut_closedSubgroup_padicInt p α.symm (padicIntClosedLevel p n)
  refine SetLike.ext fun x ↦ ?_
  rw [OpenNormalSubgroup.mem_comap]
  have hx : x ∈ α.symm.closedSubgroupOrderIso (padicIntClosedLevel p n) ↔
      x ∈ padicIntClosedLevel p n := by rw [h]
  rw [α.symm.mem_closedSubgroupOrderIso] at hx
  exact hx

end PadicClosedSubgroups

/-! ### $\mathbb{Z}_p$-extensions of fields and layer classification -/

/-- A field extension $L / K$ is a *$\mathbb{Z}_p$-extension* (`IsZpExtension p K L`) if $L / K$ is
algebraic and Galois and its Krull-topologized Galois group `Gal(L/K)` is topologically isomorphic
to `Multiplicative ℤ_[p]`. -/
class IsZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] : Prop
    extends IsGalois K L where
  /-- Existence of a topological group isomorphism
  $\mathrm{Gal}(L / K) \simeq_{\mathrm{top}} \mathbb{Z}_p$. -/
  nonempty_galoisEquiv : Nonempty (Gal(L/K) ≃ₜ* Multiplicative ℤ_[p])

/-- Unpacking characterization of `IsZpExtension p K L` as `IsGalois K L` together with
`Nonempty (Gal(L/K) ≃ₜ* Multiplicative ℤ_[p])`. -/
@[grind =]
theorem isZpExtension_iff (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra K L] :
    IsZpExtension p K L ↔ IsGalois K L ∧ Nonempty (Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) :=
  ⟨fun h ↦ ⟨h.toIsGalois, h.nonempty_galoisEquiv⟩,
    fun ⟨hG, hE⟩ ↦ { toIsGalois := hG, nonempty_galoisEquiv := hE }⟩

/-- Transfer of `IsZpExtension` along a base-preserving field equivalence $L \simeq_K L'$. -/
theorem IsZpExtension.of_algEquiv {p : ℕ} [Fact p.Prime] {K L L' : Type*} [Field K] [Field L]
    [Field L'] [Algebra K L] [Algebra K L'] [IsZpExtension p K L] (e : L ≃ₐ[K] L') :
    IsZpExtension p K L' := by
  have hgal : IsGalois K L' := IsGalois.of_algEquiv e
  obtain ⟨κ⟩ := IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)
  let trMul : Gal(L'/K) ≃* Gal(L/K) := e.symm.autCongr
  have hcont1 : Continuous trMul := by
    refine continuous_of_continuousAt_one trMul.toMonoidHom (continuousAt_def.mpr fun N hN ↦ ?_)
    rw [map_one] at hN
    obtain ⟨M, hMfin, hMN⟩ := (krullTopology_mem_nhds_one_iff K L N).mp hN
    have _ : FiniteDimensional K M := hMfin
    have hmap_fin : FiniteDimensional K (M.map e.toAlgHom) :=
      Module.Finite.equiv (IntermediateField.equivMap M e.toAlgHom).toLinearEquiv
    refine (krullTopology_mem_nhds_one_iff K L' _).mpr
      ⟨M.map e.toAlgHom, hmap_fin, fun σ hσ ↦ hMN ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
    intro x hx
    have hσe := hσ (e x) ((M.map_mem_map e.toAlgHom).mpr hx)
    change e.symm (σ (e x)) = x
    rw [hσe, e.symm_apply_apply]
  have hcont2 : Continuous trMul.symm :=
    let _ : CompactSpace Gal(L'/K) := inferInstance
    hcont1.continuous_symm_of_equiv_compact_to_t2 (f := trMul.toEquiv)
  exact { toIsGalois := hgal
          nonempty_galoisEquiv := ⟨(ContinuousMulEquiv.mk trMul hcont1 hcont2).trans κ⟩ }

/-- Equivalence invariance of `IsZpExtension` along a $K$-algebra isomorphism $L \simeq_K L'$. -/
theorem isZpExtension_congr {p : ℕ} [Fact p.Prime] {K L L' : Type*} [Field K] [Field L]
    [Field L'] [Algebra K L] [Algebra K L'] (e : L ≃ₐ[K] L') :
    IsZpExtension p K L ↔ IsZpExtension p K L' :=
  ⟨fun h ↦ @IsZpExtension.of_algEquiv p _ K L L' _ _ _ _ _ h e,
    fun h ↦ @IsZpExtension.of_algEquiv p _ K L' L _ _ _ _ _ h e.symm⟩

section ZpTower
variable (p : ℕ) [hp : Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [IsZpExtension p K L]

private noncomputable def chosenZpGaloisEquiv : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p] :=
  (IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)).some

/-- The canonical $n$-th open normal subgroup $\Gamma_n \trianglelefteq \mathrm{Gal}(L / K)$ of a
$\mathbb{Z}_p$-extension $L / K$, independent of the choice of topological isomorphism
$\mathrm{Gal}(L / K) \simeq_{\mathrm{top}} \mathbb{Z}_p$. -/
noncomputable def zpGaloisLevel (n : ℕ) : OpenNormalSubgroup Gal(L/K) :=
  (padicIntLevel p n).comap (chosenZpGaloisEquiv p K L).toMulEquiv.toMonoidHom
    (chosenZpGaloisEquiv p K L).continuous

private theorem toSubgroup_zpGaloisLevel_eq_comap
    (κ : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) :
    (zpGaloisLevel p K L n).toSubgroup =
      (padicIntLevel p n).toSubgroup.comap κ.toMulEquiv.toMonoidHom := by
  set κ₀ := chosenZpGaloisEquiv p K L
  let α : Multiplicative ℤ_[p] ≃ₜ* Multiplicative ℤ_[p] := κ₀.symm.trans κ
  have hα : (padicIntLevel p n).toSubgroup =
      (padicIntLevel p n).toSubgroup.comap α.toMulEquiv.toMonoidHom :=
    congrArg (fun U : OpenNormalSubgroup (Multiplicative ℤ_[p]) ↦ U.toSubgroup)
      (comap_aut_padicIntLevel p α n).symm
  change (padicIntLevel p n).toSubgroup.comap κ₀.toMulEquiv.toMonoidHom =
    (padicIntLevel p n).toSubgroup.comap κ.toMulEquiv.toMonoidHom
  conv_lhs => rw [hα]
  ext σ
  simp [α]

/-- For *every* topological group isomorphism $\kappa : \mathrm{Gal}(L / K) \simeq_{\mathrm{top}}
\mathbb{Z}_p$, the subgroup `zpGaloisLevel p K L n` equals $\kappa^{-1}(p^n \mathbb{Z}_p)$,
establishing generator-independence. -/
theorem zpGaloisLevel_eq_comap (κ : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) (n : ℕ) :
    zpGaloisLevel p K L n =
      (padicIntLevel p n).comap κ.toMulEquiv.toMonoidHom
        (show Continuous κ.toMulEquiv.toMonoidHom from κ.continuous) :=
  OpenNormalSubgroup.toSubgroup_injective (toSubgroup_zpGaloisLevel_eq_comap p K L κ n)

/-- Membership in `zpGaloisLevel p K L n` tested through any topological isomorphism
$\kappa : \mathrm{Gal}(L / K) \simeq_{\mathrm{top}} \mathbb{Z}_p$. -/
theorem mem_zpGaloisLevel_iff_of_equiv (κ : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]) {n : ℕ}
    {σ : Gal(L/K)} :
    σ ∈ zpGaloisLevel p K L n ↔ (p : ℤ_[p]) ^ n ∣ (κ σ).toAdd := by
  change σ ∈ (zpGaloisLevel p K L n).toSubgroup ↔ _
  rw [toSubgroup_zpGaloisLevel_eq_comap p K L κ n, Subgroup.mem_comap]
  exact mem_padicIntLevel_iff p n

include p in
/-- The Galois group of any $\mathbb{Z}_p$-extension is commutative. -/
theorem mul_comm_galois_of_isZpExtension (σ τ : Gal(L/K)) : σ * τ = τ * σ :=
  (chosenZpGaloisEquiv p K L).injective (by rw [map_mul, map_mul, mul_comm])

/-- The canonical open normal subgroup $\Gamma_0$ is the full Galois group `⊤`. -/
@[simp, grind =]
theorem zpGaloisLevel_zero : zpGaloisLevel p K L 0 = ⊤ :=
  SetLike.ext fun σ ↦ ⟨fun _ ↦ OpenNormalSubgroup.mem_top σ, fun _ ↦ by
    rw [mem_zpGaloisLevel_iff_of_equiv p K L (chosenZpGaloisEquiv p K L)]; simp⟩

private theorem map_chosen_zpGaloisLevel (n : ℕ) :
    (zpGaloisLevel p K L n).toSubgroup.map
      (chosenZpGaloisEquiv p K L).toMulEquiv.toMonoidHom =
      (padicIntLevel p n).toSubgroup :=
  Subgroup.map_comap_eq_self_of_surjective (chosenZpGaloisEquiv p K L).surjective
    (padicIntLevel p n).toSubgroup

/-- Order-reversal of the canonical open normal subgroup filtration:
$\Gamma_n \le \Gamma_m \iff m \le n$. -/
@[simp, grind =]
theorem zpGaloisLevel_le_zpGaloisLevel_iff {m n : ℕ} :
    zpGaloisLevel p K L n ≤ zpGaloisLevel p K L m ↔ m ≤ n := by
  constructor
  · intro h
    rw [← padicIntClosedLevel_le_iff p]
    intro x hx
    obtain ⟨σ, rfl⟩ := (chosenZpGaloisEquiv p K L).surjective x
    have hσ : σ ∈ zpGaloisLevel p K L n := by
      rwa [mem_zpGaloisLevel_iff_of_equiv p K L (chosenZpGaloisEquiv p K L),
        ← mem_padicIntClosedLevel_iff p]
    have hσm : σ ∈ zpGaloisLevel p K L m := h hσ
    rwa [mem_zpGaloisLevel_iff_of_equiv p K L (chosenZpGaloisEquiv p K L),
      ← mem_padicIntClosedLevel_iff p] at hσm
  · intro hmn σ hσ
    rw [mem_zpGaloisLevel_iff_of_equiv p K L (chosenZpGaloisEquiv p K L)] at hσ ⊢
    exact (pow_dvd_pow (p : ℤ_[p]) hmn).trans hσ

/-- The index $[\mathrm{Gal}(L / K) : \Gamma_n]$ equals $p^n$. -/
@[simp, grind =]
theorem index_zpGaloisLevel (n : ℕ) : (zpGaloisLevel p K L n).toSubgroup.index = p ^ n := by
  let κ := chosenZpGaloisEquiv p K L
  have hsurj : Function.Surjective κ.toMulEquiv.toMonoidHom := κ.surjective
  change ((padicIntLevel p n).toSubgroup.comap κ.toMulEquiv.toMonoidHom).index = p ^ n
  rw [Subgroup.index_comap_of_surjective _ hsurj, index_padicIntLevel]

private theorem infinite_padicInt : Infinite ℤ_[p] :=
  Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective

/-- Every open subgroup of $\mathrm{Gal}(L / K)$ equals `(zpGaloisLevel p K L m).toOpenSubgroup`
for a unique $m \in \mathbb{N}$. -/
theorem existsUnique_eq_zpGaloisLevel_of_openSubgroup (U : OpenSubgroup Gal(L/K)) :
    ∃! m : ℕ, U = (zpGaloisLevel p K L m).toOpenSubgroup := by
  let κ := chosenZpGaloisEquiv p K L
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.isClosed⟩
  rcases closedSubgroup_padicInt_eq_bot_or_existsUnique p (κ.closedSubgroupOrderIso H) with
    hbot | ⟨m, hm, _⟩
  · exfalso
    have hUbot : U.toSubgroup = ⊥ := congrArg ClosedSubgroup.toSubgroup
      (κ.closedSubgroupOrderIso.injective (hbot.trans κ.closedSubgroupOrderIso.map_bot.symm))
    have _ : Finite (Gal(L/K) ⧸ U.toSubgroup) := inferInstance
    have _ : Infinite ℤ_[p] := infinite_padicInt p
    have hcard : Nat.card (Gal(L/K) ⧸ U.toSubgroup) = 0 := by
      rw [← Subgroup.index_eq_card, hUbot, Subgroup.index_bot,
        Nat.card_congr κ.toEquiv, Nat.card_congr Multiplicative.toAdd]
      exact Nat.card_eq_zero_of_infinite
    exact Nat.card_pos.ne' hcard
  · have hUm : U = (zpGaloisLevel p K L m).toOpenSubgroup := by
      apply OpenSubgroup.toSubgroup_injective
      have htarget : κ.closedSubgroupOrderIso ⟨(zpGaloisLevel p K L m).toSubgroup,
          (zpGaloisLevel p K L m).toOpenSubgroup.isClosed⟩ = padicIntClosedLevel p m := by
        apply ClosedSubgroup.toSubgroup_injective
        rw [κ.closedSubgroupOrderIso_apply_toSubgroup, padicIntClosedLevel_toSubgroup]
        exact map_chosen_zpGaloisLevel p K L m
      exact congrArg ClosedSubgroup.toSubgroup
        (κ.closedSubgroupOrderIso.injective (hm.trans htarget.symm))
    refine ⟨m, hUm, fun k hk ↦ ?_⟩
    have hmk : zpGaloisLevel p K L m = zpGaloisLevel p K L k :=
      OpenNormalSubgroup.toSubgroup_injective
        (congrArg OpenSubgroup.toSubgroup (hUm.symm.trans hk))
    exact le_antisymm ((zpGaloisLevel_le_zpGaloisLevel_iff p K L (m := k) (n := m)).mp hmk.le)
      ((zpGaloisLevel_le_zpGaloisLevel_iff p K L (m := m) (n := k)).mp hmk.ge)

/-- `zpGaloisLevel p K L n` is the unique open subgroup of `Gal(L/K)` of index $p^n$. -/
theorem eq_zpGaloisLevel_of_index_eq (U : OpenSubgroup Gal(L/K)) {n : ℕ}
    (hU : U.toSubgroup.index = p ^ n) :
    U = (zpGaloisLevel p K L n).toOpenSubgroup := by
  obtain ⟨m, rfl, _⟩ := existsUnique_eq_zpGaloisLevel_of_openSubgroup p K L U
  have hpow : p ^ m = p ^ n := (index_zpGaloisLevel p K L m).symm.trans hU
  exact congrArg (fun k ↦ (zpGaloisLevel p K L k).toOpenSubgroup)
    (Nat.pow_right_injective hp.out.one_lt hpow)

/-- Uniqueness among `OpenNormalSubgroup Gal(L/K)`: `zpGaloisLevel p K L n` is the unique open
normal subgroup of `Gal(L/K)` of index $p^n$. -/
theorem existsUnique_openNormalSubgroup_index_eq (n : ℕ) :
    ∃! U : OpenNormalSubgroup Gal(L/K), U.toSubgroup.index = p ^ n :=
  ⟨zpGaloisLevel p K L n, index_zpGaloisLevel p K L n, fun U hU ↦
    OpenNormalSubgroup.toSubgroup_injective
      (congrArg OpenSubgroup.toSubgroup (eq_zpGaloisLevel_of_index_eq p K L U.toOpenSubgroup hU))⟩

/-- The quotient $\mathrm{Gal}(L / K) / \Gamma_n$ is isomorphic to the cyclic group
`Multiplicative (ZMod (p ^ n))`. -/
theorem nonempty_quotientZpGaloisLevelMulEquiv (n : ℕ) :
    Nonempty ((Gal(L/K) ⧸ (zpGaloisLevel p K L n).toSubgroup) ≃*
      Multiplicative (ZMod (p ^ n))) := by
  let κ := chosenZpGaloisEquiv p K L
  let e1 := QuotientGroup.congr (zpGaloisLevel p K L n).toSubgroup
    (padicIntLevel p n).toSubgroup κ.toMulEquiv (map_chosen_zpGaloisLevel p K L n)
  let e2 := (QuotientGroup.quotientMulEquivOfEq (padicIntLevel_toSubgroup p n)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (surjective_toMultiplicative_toZModPow p n))
  exact ⟨e1.trans e2⟩

/-- The intersection $\bigcap_{n \in \mathbb{N}} \Gamma_n$ in $\mathrm{Gal}(L / K)$ is trivial. -/
@[simp]
theorem iInf_zpGaloisLevel : (⨅ n : ℕ, (zpGaloisLevel p K L n).toSubgroup) = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ Subgroup.mem_bot.mpr ?_
  let κ := chosenZpGaloisEquiv p K L
  have hκ : κ σ ∈ ⨅ n : ℕ, (padicIntLevel p n).toSubgroup :=
    Subgroup.mem_iInf.mpr fun n ↦ Subgroup.mem_iInf.mp hσ n
  rw [iInf_padicIntLevel p, Subgroup.mem_bot] at hκ
  exact κ.injective (hκ.trans (map_one κ).symm)

/-- The $n$-th finite cyclic layer $K_n := L^{\Gamma_n}$ of a $\mathbb{Z}_p$-extension $L / K$,
defined as the intermediate field fixed by `zpGaloisLevel p K L n`. -/
noncomputable def zpLayer (n : ℕ) : IntermediateField K L :=
  IntermediateField.fixedField (zpGaloisLevel p K L n).toSubgroup

/-- Definitional expansion of `Iwasawa.zpLayer`. -/
theorem zpLayer_def (n : ℕ) :
    zpLayer p K L n = IntermediateField.fixedField (zpGaloisLevel p K L n).toSubgroup := by rfl

/-- An element `x : L` belongs to `zpLayer p K L n` if and only if it is fixed by every
`σ ∈ zpGaloisLevel p K L n`. -/
@[grind =]
theorem mem_zpLayer_iff {n : ℕ} {x : L} :
    x ∈ zpLayer p K L n ↔ ∀ σ ∈ zpGaloisLevel p K L n, σ x = x := by
  rw [zpLayer_def, IntermediateField.mem_fixedField_iff]; rfl

/-- The fixing subgroup of the $n$-th layer `zpLayer p K L n` is
`(zpGaloisLevel p K L n).toSubgroup`. -/
@[simp, grind =]
theorem fixingSubgroup_zpLayer (n : ℕ) :
    (zpLayer p K L n).fixingSubgroup = (zpGaloisLevel p K L n).toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨(zpGaloisLevel p K L n).toSubgroup, (zpGaloisLevel p K L n).toOpenSubgroup.isClosed⟩

/-- Every layer $K_n / K$ of a $\mathbb{Z}_p$-extension is Galois over $K$. -/
instance isGalois_zpLayer (n : ℕ) : IsGalois K (zpLayer p K L n) :=
  (InfiniteGalois.normal_iff_isGalois (zpLayer p K L n)).mp
    ((fixingSubgroup_zpLayer p K L n).symm ▸ (zpGaloisLevel p K L n).isNormal')

/-- Every layer $K_n / K$ of a $\mathbb{Z}_p$-extension is normal over $K$. -/
instance normal_zpLayer (n : ℕ) : Normal K (zpLayer p K L n) :=
  (isGalois_zpLayer p K L n).to_normal

/-- Every layer $K_n / K$ of a $\mathbb{Z}_p$-extension is finite-dimensional over $K$. -/
instance finiteDimensional_zpLayer (n : ℕ) : FiniteDimensional K (zpLayer p K L n) := by
  refine (InfiniteGalois.isOpen_iff_finite (zpLayer p K L n)).mp ?_
  change IsOpen ((zpLayer p K L n).fixingSubgroup : Set Gal(L/K))
  rw [fixingSubgroup_zpLayer]
  exact (zpGaloisLevel p K L n).toOpenSubgroup.isOpen

/-- The Galois group $\mathrm{Gal}(K_n / K)$ of the $n$-th layer is isomorphic to the cyclic group
`Multiplicative (ZMod (p ^ n))`. -/
theorem nonempty_galoisZpLayerMulEquiv (n : ℕ) :
    Nonempty (Gal(↥(zpLayer p K L n)/K) ≃* Multiplicative (ZMod (p ^ n))) := by
  let U := zpGaloisLevel p K L n
  let e1 : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(↥(zpLayer p K L n)/K) :=
    InfiniteGalois.normalAutEquivQuotient ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  obtain ⟨e2⟩ := nonempty_quotientZpGaloisLevelMulEquiv p K L n
  exact ⟨e1.symm.trans e2⟩

/-- The Galois group $\mathrm{Gal}(K_n / K)$ of every layer $K_n / K$ is cyclic. -/
instance isCyclic_galois_zpLayer (n : ℕ) : IsCyclic Gal(↥(zpLayer p K L n)/K) := by
  obtain ⟨e⟩ := nonempty_galoisZpLayerMulEquiv p K L n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- The degree $[K_n : K]$ of the $n$-th layer over $K$ is exactly $p^n$. -/
@[simp]
theorem finrank_zpLayer (n : ℕ) : Module.finrank K (zpLayer p K L n) = p ^ n := by
  obtain ⟨e⟩ := nonempty_galoisZpLayerMulEquiv p K L n
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Complete-lattice order isomorphism $\Phi : \mathbb{N} \cup \{\infty\} \simeq_o
\mathrm{Int}(L / K)$ sending $(n : \mathbb{N})$ to $K_n = \mathrm{zpLayer}\ p\ K\ L\ n$ and $\top$
to $L = \top$, built by cancelling the two order reversals of Krull's Galois correspondence and
`padicIntClosedSubgroupOrderIso`. -/
noncomputable def zpIntermediateFieldOrderIso : ℕ∞ ≃o IntermediateField K L :=
  (((padicIntClosedSubgroupOrderIso p).trans
    (chosenZpGaloisEquiv p K L).closedSubgroupOrderIso.symm).dual).trans
    InfiniteGalois.IntermediateFieldEquivClosedSubgroup.symm

/-- Evaluating `zpIntermediateFieldOrderIso p K L` at `(n : ℕ∞)` yields `zpLayer p K L n`. -/
@[simp, grind =]
theorem zpIntermediateFieldOrderIso_apply_nat (n : ℕ) :
    zpIntermediateFieldOrderIso p K L (n : ℕ∞) = zpLayer p K L n := by
  let κ := chosenZpGaloisEquiv p K L
  have hsub : (κ.closedSubgroupOrderIso.symm (padicIntClosedLevel p n)).toSubgroup =
      (zpGaloisLevel p K L n).toSubgroup := by
    ext σ
    change σ ∈ κ.closedSubgroupOrderIso.symm (padicIntClosedLevel p n) ↔
      σ ∈ zpGaloisLevel p K L n
    rw [κ.mem_closedSubgroupOrderIso_symm, mem_padicIntClosedLevel_iff,
      mem_zpGaloisLevel_iff_of_equiv p K L κ]
  change IntermediateField.fixedField
    ((κ.closedSubgroupOrderIso.symm (padicIntClosedLevel p n)).toSubgroup) = zpLayer p K L n
  rw [hsub, zpLayer_def]

/-- Evaluation of `zpIntermediateFieldOrderIso` at `⊤ : ℕ∞`. -/
@[grind =]
theorem zpIntermediateFieldOrderIso_apply_top :
    zpIntermediateFieldOrderIso p K L ⊤ = ⊤ := (zpIntermediateFieldOrderIso p K L).map_top

/-- Evaluating `zpIntermediateFieldOrderIso p K L` at `0 : ℕ∞` yields the base field `⊥`. -/
@[simp, grind =]
theorem zpIntermediateFieldOrderIso_apply_zero :
    zpIntermediateFieldOrderIso p K L 0 = ⊥ := (zpIntermediateFieldOrderIso p K L).map_bot

/-- Applying `(zpIntermediateFieldOrderIso p K L).symm` to `zpLayer p K L n` yields `(n : ℕ∞)`. -/
@[simp, grind =]
theorem zpIntermediateFieldOrderIso_symm_zpLayer (n : ℕ) :
    (zpIntermediateFieldOrderIso p K L).symm (zpLayer p K L n) = (n : ℕ∞) :=
  (zpIntermediateFieldOrderIso p K L).symm_apply_eq.mpr
    (zpIntermediateFieldOrderIso_apply_nat p K L n).symm

/-- Evaluation of `(zpIntermediateFieldOrderIso p K L).symm` on the top field `⊤`. -/
@[grind =]
theorem zpIntermediateFieldOrderIso_symm_top :
    (zpIntermediateFieldOrderIso p K L).symm ⊤ = ⊤ :=
  (zpIntermediateFieldOrderIso p K L).symm.map_top

/-- Evaluation of `(zpIntermediateFieldOrderIso p K L).symm` on the base field `⊥`. -/
@[grind =]
theorem zpIntermediateFieldOrderIso_symm_bot :
    (zpIntermediateFieldOrderIso p K L).symm ⊥ = 0 :=
  (zpIntermediateFieldOrderIso p K L).symm.map_bot

/-- Inverse characterization of `zpIntermediateFieldOrderIso`: an intermediate field maps to
`(n : ℕ∞)` iff it equals `zpLayer p K L n`. -/
theorem zpIntermediateFieldOrderIso_symm_eq_nat_iff {E : IntermediateField K L} {n : ℕ} :
    (zpIntermediateFieldOrderIso p K L).symm E = (n : ℕ∞) ↔ E = zpLayer p K L n := by
  rw [(zpIntermediateFieldOrderIso p K L).symm_apply_eq, zpIntermediateFieldOrderIso_apply_nat]

/-- The initial layer $K_0$ equals the base field $K$ (`⊥`). -/
@[simp, grind =]
theorem zpLayer_zero : zpLayer p K L 0 = ⊥ := by
  rw [← zpIntermediateFieldOrderIso_apply_nat p K L 0]
  exact zpIntermediateFieldOrderIso_apply_zero p K L

/-- Strict monotonicity / order reflection of layers: $K_m \le K_n \iff m \le n$. -/
@[simp, grind =]
theorem zpLayer_le_zpLayer_iff {m n : ℕ} :
    zpLayer p K L m ≤ zpLayer p K L n ↔ m ≤ n := by
  rw [← zpIntermediateFieldOrderIso_apply_nat p K L m,
    ← zpIntermediateFieldOrderIso_apply_nat p K L n,
    (zpIntermediateFieldOrderIso p K L).le_iff_le, ENat.natCast_le_natCast]

/-- Injectivity of the layer indexing $n \mapsto K_n$. -/
theorem zpLayer_injective : Function.Injective (zpLayer p K L) :=
  fun _ _ h ↦ le_antisymm ((zpLayer_le_zpLayer_iff p K L).mp h.le)
    ((zpLayer_le_zpLayer_iff p K L).mp h.ge)

/-- Two finite layers `zpLayer p K L m` and `zpLayer p K L n` coincide if and only if `m = n`. -/
@[simp, grind =]
theorem zpLayer_inj {m n : ℕ} : zpLayer p K L m = zpLayer p K L n ↔ m = n :=
  (zpLayer_injective p K L).eq_iff

/-- Every finite layer $K_n$ is a proper subfield of $L$ ($K_n \neq \top$). -/
@[simp]
theorem zpLayer_ne_top (n : ℕ) : zpLayer p K L n ≠ ⊤ := by
  rw [← zpIntermediateFieldOrderIso_apply_nat p K L n,
    ← zpIntermediateFieldOrderIso_apply_top p K L, ne_eq,
    (zpIntermediateFieldOrderIso p K L).eq_iff_eq]
  exact ENat.natCast_ne_top n

/-- The compositum (supremum) $\bigcup_{n \in \mathbb{N}} K_n$ of all finite layers equals the
entire $\mathbb{Z}_p$-extension $L$ (`⊤`). -/
@[simp]
theorem iSup_zpLayer : (⨆ n : ℕ, zpLayer p K L n) = ⊤ := by
  have hsup : (⨆ n : ℕ, (n : ℕ∞)) = ⊤ :=
    ENat.iSup_natCast_eq_top.mpr fun ⟨M, hM⟩ ↦
      Nat.not_succ_le_self M (hM (Set.mem_range_self (M + 1)))
  calc (⨆ n : ℕ, zpLayer p K L n)
      = ⨆ n : ℕ, zpIntermediateFieldOrderIso p K L (n : ℕ∞) := by
          simp_rw [zpIntermediateFieldOrderIso_apply_nat]
    _ = zpIntermediateFieldOrderIso p K L (⨆ n : ℕ, (n : ℕ∞)) :=
          ((zpIntermediateFieldOrderIso p K L).map_iSup _).symm
    _ = ⊤ := by rw [hsup, zpIntermediateFieldOrderIso_apply_top]

/-- Complete intermediate-field dichotomy: every intermediate field
$E$ of a $\mathbb{Z}_p$-extension $L / K$ is either $L$ itself (`⊤`) or equal to $K_n$
(`zpLayer p K L n`) for a unique $n \in \mathbb{N}$. -/
theorem eq_top_or_existsUnique_eq_zpLayer (E : IntermediateField K L) :
    E = ⊤ ∨ ∃! n : ℕ, E = zpLayer p K L n := by
  cases ha : (zpIntermediateFieldOrderIso p K L).symm E with
  | top =>
    left
    exact (zpIntermediateFieldOrderIso p K L).symm.injective
      (ha.trans (zpIntermediateFieldOrderIso_symm_top p K L).symm)
  | coe n =>
    right
    have hEn : E = zpLayer p K L n := (zpIntermediateFieldOrderIso_symm_eq_nat_iff p K L).mp ha
    exact ⟨n, hEn, fun m hm ↦ (zpLayer_inj p K L).mp (hm.symm.trans hEn)⟩

include p in
/-- Any $\mathbb{Z}_p$-extension $L / K$ is infinite-dimensional over $K$. -/
theorem not_finiteDimensional_of_isZpExtension : ¬FiniteDimensional K L := by
  intro _
  obtain ⟨κ⟩ := IsZpExtension.nonempty_galoisEquiv (p := p) (K := K) (L := L)
  have _ : Finite Gal(L/K) := inferInstance
  have _ : Infinite ℤ_[p] := infinite_padicInt p
  have _ : Finite ℤ_[p] := Finite.of_equiv Gal(L/K) (κ.toEquiv.trans Multiplicative.toAdd)
  exact not_finite ℤ_[p]

include p in
/-- An intermediate field $E$ of a $\mathbb{Z}_p$-extension $L / K$ is finite-dimensional over $K$
if and only if $E \neq \top$. -/
theorem finiteDimensional_iff_ne_top (E : IntermediateField K L) :
    FiniteDimensional K E ↔ E ≠ ⊤ := by
  rcases eq_top_or_existsUnique_eq_zpLayer p K L E with rfl | ⟨n, rfl, _⟩
  · simp only [ne_eq, not_true_eq_false, iff_false]
    intro _
    exact not_finiteDimensional_of_isZpExtension p K L
      (Module.Finite.equiv (IntermediateField.topEquiv (F := K) (E := L)).toLinearEquiv)
  · simp only [ne_eq, zpLayer_ne_top p K L n, not_false_eq_true, iff_true]
    exact finiteDimensional_zpLayer p K L n

include p in
/-- Every intermediate field $E$ of a $\mathbb{Z}_p$-extension $L / K$ is Galois over $K$. -/
theorem isGalois_intermediateField_of_isZpExtension (E : IntermediateField K L) :
    IsGalois K E := by
  rcases eq_top_or_existsUnique_eq_zpLayer p K L E with rfl | ⟨n, rfl, _⟩
  · exact IsGalois.of_algEquiv (IntermediateField.topEquiv (F := K) (E := L)).symm
  · exact isGalois_zpLayer p K L n

end ZpTower

/-! ### Rational cyclotomic $\mathbb{Z}_p$-extension and negative witnesses -/

section RatCyclotomic

/-- No finite-dimensional extension $E / K$ is a $\mathbb{Z}_p$-extension. -/
theorem not_isZpExtension_of_finiteDimensional (p : ℕ) [Fact p.Prime] {K E : Type*}
    [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] :
    ¬IsZpExtension p K E :=
  fun h ↦ @not_finiteDimensional_of_isZpExtension p _ K E _ _ _ h ‹_›

/-- In particular, the trivial extension $\mathbb{Q} / \mathbb{Q}$ is not a
$\mathbb{Z}_p$-extension for any prime $p$. -/
theorem not_isZpExtension_self (p : ℕ) [Fact p.Prime] : ¬IsZpExtension p ℚ ℚ :=
  not_isZpExtension_of_finiteDimensional p

variable (p : ℕ) [Fact p.Prime]

/-- The rational cyclotomic $\mathbb{Z}_p$-character
$\psi_p : \mathrm{Gal}(\overline{\mathbb{Q}} / \mathbb{Q}) \to \mathbb{Z}_p$, obtained by composing
the $p$-adic cyclotomic character `TauCeti.continuousLocalCyclotomicCharacter p ℚ` with the
$\mathbb{Z}_p$-projection of the logarithmic decomposition
`TauCeti.padicIntUnitsEquivZModUnitsProd p`. -/
noncomputable def ratCyclotomicZpChar :
    Field.absoluteGaloisGroup ℚ →ₜ* Multiplicative ℤ_[p] :=
  (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
    ((padicIntUnitsEquivZModUnitsProd p).toContinuousMonoidHom.comp
      (continuousLocalCyclotomicCharacter p ℚ))

/-- Definitional expansion of `Iwasawa.ratCyclotomicZpChar`. -/
theorem ratCyclotomicZpChar_def :
    ratCyclotomicZpChar p =
      (ContinuousMonoidHom.snd (ZMod (p ^ padicUnitsDepth p))ˣ (Multiplicative ℤ_[p])).comp
        ((padicIntUnitsEquivZModUnitsProd p).toContinuousMonoidHom.comp
          (continuousLocalCyclotomicCharacter p ℚ)) := by rfl

/-- Pointwise evaluation of `ratCyclotomicZpChar p` via the $\mathbb{Z}_p$-factor of
`padicIntUnitsEquivZModUnitsProd p`. -/
@[simp, grind =]
theorem ratCyclotomicZpChar_apply (σ : Field.absoluteGaloisGroup ℚ) :
    ratCyclotomicZpChar p σ =
      (padicIntUnitsEquivZModUnitsProd p (localCyclotomicCharacter p ℚ σ)).2 := by
  simp [ratCyclotomicZpChar_def]

/-- The rational cyclotomic $\mathbb{Z}_p$-character `ratCyclotomicZpChar p` is surjective for
every prime $p$ (including $p = 2$). -/
theorem surjective_ratCyclotomicZpChar : Function.Surjective (ratCyclotomicZpChar p) := by
  intro y
  obtain ⟨u, hu⟩ := (padicIntUnitsEquivZModUnitsProd p).surjective (1, y)
  obtain ⟨σ, hσ⟩ := surjective_localCyclotomicCharacter_rat p u
  exact ⟨σ, by simp [hσ, hu]⟩

/-- The kernel of `ratCyclotomicZpChar p` is a closed normal subgroup of
$\mathrm{Gal}(\overline{\mathbb{Q}} / \mathbb{Q})$. -/
theorem isClosed_ker_ratCyclotomicZpChar :
    IsClosed (((ratCyclotomicZpChar p).ker : Subgroup (Field.absoluteGaloisGroup ℚ)) :
      Set (Field.absoluteGaloisGroup ℚ)) :=
  (ratCyclotomicZpChar p).isClosed_ker

/-- The kernel of `ratCyclotomicZpChar p` viewed on `Gal(AlgebraicClosure ℚ/ℚ)`. -/
noncomputable def ratCyclotomicZpKer : Subgroup Gal(AlgebraicClosure ℚ/ℚ) :=
  (ratCyclotomicZpChar p).ker

/-- An element `σ : Gal(AlgebraicClosure ℚ/ℚ)` belongs to `ratCyclotomicZpKer p` if and only if
`ratCyclotomicZpChar p σ = 1`. -/
@[simp, grind =]
theorem mem_ratCyclotomicZpKer_iff {σ : Gal(AlgebraicClosure ℚ/ℚ)} :
    σ ∈ ratCyclotomicZpKer p ↔ ratCyclotomicZpChar p σ = 1 := Iff.rfl

/-- The rational cyclotomic $\mathbb{Z}_p$-extension
$\mathbb{Q}_{\infty, p} := \overline{\mathbb{Q}}^{\ker(\psi_p)}$ inside `AlgebraicClosure ℚ`,
defined for every prime $p$ (including $p = 2$). -/
noncomputable def ratCyclotomicZpExtension : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  IntermediateField.fixedField (ratCyclotomicZpKer p)

/-- Definitional expansion of `Iwasawa.ratCyclotomicZpExtension`. -/
theorem ratCyclotomicZpExtension_def :
    ratCyclotomicZpExtension p = IntermediateField.fixedField (ratCyclotomicZpKer p) := by rfl

/-- An element `x : AlgebraicClosure ℚ` belongs to `ratCyclotomicZpExtension p` if and only if it
is fixed by every `σ : Gal(AlgebraicClosure ℚ/ℚ)` with `ratCyclotomicZpChar p σ = 1`. -/
@[grind =]
theorem mem_ratCyclotomicZpExtension_iff {x : AlgebraicClosure ℚ} :
    x ∈ ratCyclotomicZpExtension p ↔
      ∀ σ : Gal(AlgebraicClosure ℚ/ℚ), ratCyclotomicZpChar p σ = 1 → σ x = x := by
  rw [ratCyclotomicZpExtension_def, IntermediateField.mem_fixedField_iff]
  simp only [mem_ratCyclotomicZpKer_iff]

/-- The Galois fixing subgroup of `ratCyclotomicZpExtension p` is `ratCyclotomicZpKer p`. -/
@[simp]
theorem fixingSubgroup_ratCyclotomicZpExtension :
    (ratCyclotomicZpExtension p).fixingSubgroup = ratCyclotomicZpKer p :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨ratCyclotomicZpKer p, (ratCyclotomicZpChar p).isClosed_ker⟩

/-- For every prime $p$ (including $p = 2$), the rational cyclotomic tower
$\mathbb{Q}_{\infty, p} / \mathbb{Q}$ (`ratCyclotomicZpExtension p`) is a $\mathbb{Z}_p$-extension
of $\mathbb{Q}$. -/
instance instIsZpExtensionRatCyclotomic :
    IsZpExtension p ℚ (ratCyclotomicZpExtension p) := by
  have hHnorm : (ratCyclotomicZpKer p).Normal := (ratCyclotomicZpChar p).toMonoidHom.normal_ker
  have hfix : (ratCyclotomicZpExtension p).fixingSubgroup = ratCyclotomicZpKer p :=
    fixingSubgroup_ratCyclotomicZpExtension p
  have hgal : IsGalois ℚ (ratCyclotomicZpExtension p) :=
    (InfiniteGalois.normal_iff_isGalois (ratCyclotomicZpExtension p)).mp (hfix ▸ hHnorm)
  have _ : Normal ℚ (ratCyclotomicZpExtension p) := hgal.to_normal
  let Habs : Subgroup (Field.absoluteGaloisGroup ℚ) := (ratCyclotomicZpChar p).ker
  have _ : Habs.Normal := (ratCyclotomicZpChar p).toMonoidHom.normal_ker
  let ψbar : Field.absoluteGaloisGroup ℚ ⧸ Habs ≃* Multiplicative ℤ_[p] :=
    QuotientGroup.quotientKerEquivOfSurjective (ratCyclotomicZpChar p).toMonoidHom
      (surjective_ratCyclotomicZpChar p)
  have hψbar_cont : Continuous ψbar :=
    (QuotientGroup.isQuotientMap_mk Habs).continuous_iff.mpr (ratCyclotomicZpChar p).continuous
  let ψbarTop : Field.absoluteGaloisGroup ℚ ⧸ Habs ≃ₜ* Multiplicative ℤ_[p] :=
    ContinuousMulEquiv.mk ψbar hψbar_cont
      (hψbar_cont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv))
  let qEquiv : Field.absoluteGaloisGroup ℚ ⧸ Habs ≃ₜ* Gal(↥(ratCyclotomicZpExtension p)/ℚ) :=
    absoluteGaloisGroupQuotientEquivOfEq (K := ℚ) (M := ratCyclotomicZpExtension p) hfix.symm
  exact { toIsGalois := hgal, nonempty_galoisEquiv := ⟨qEquiv.symm.trans ψbarTop⟩ }

end RatCyclotomic

end Iwasawa
