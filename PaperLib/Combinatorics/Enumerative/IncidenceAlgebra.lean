module

public import Mathlib.Data.Finset.Interval
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Data.Finset.Basic

/-!
# Chain Enumeration, Philip Hall's Formula, and Subset Möbius Inversion in Incidence Algebras

This module develops chain enumeration by convolution powers, Philip Hall's alternating strict-chain
formula for the Möbius function, and Boolean-lattice subset and superset Möbius inversion in
incidence algebras of locally finite partial orders, building on
`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra` and
`TauCeti.Combinatorics.Enumerative.IncidenceAlgebra`:

- **Strict incidence element, multichains, and strict chains**: `IncidenceAlgebra.strictZeta`
  ($\eta = \zeta - 1$, taking the value $1$ on strict inequalities $a < b$ and $0$ otherwise),
  finite $k$-step interval multichains `IncidenceAlgebra.intervalMultichains`, finite $k$-interior
  strict chains `IncidenceAlgebra.strictChains`, and invariance under order isomorphisms.
- **Chain enumeration by convolution powers and Philip Hall's theorem**: exact formulas
  $\zeta^{k+1}(a, b) = |\mathcal{M}_k(a, b)|$ (`IncidenceAlgebra.zeta_pow_succ_apply`) and
  $\eta^{k+1}(a, b) = |\mathcal{C}_k(a, b)|$ (`IncidenceAlgebra.strictZeta_pow_succ_apply`) over
  any semiring, local nilpotence $\eta^m(a, b) = 0$ for $m > |(a, b]|$
  (`IncidenceAlgebra.strictZeta_pow_apply_eq_zero_of_card_Ioc_lt`), Philip Hall's alternating power
  and strict-chain formulas (`IncidenceAlgebra.mu_apply_eq_sum_strictZeta_pow`,
  `IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains`), and the reduced Euler
  characteristic identity (`IncidenceAlgebra.eulerChar_eq_alternating_sum_strictChains`).
- **Boolean-lattice Möbius formula and subset/superset inversion**: the explicit relative-complement
  order isomorphism $[s, t] \simeq_o \mathcal{P}(t \setminus s)$ (`Finset.iccSdiffOrderIso`), closed
  evaluation $\mu(s, t) = (-1)^{|t \setminus s|}$ for $s \subseteq t$
  (`IncidenceAlgebra.mu_finset_apply`, `IncidenceAlgebra.mu_finset_of_subset`), and bidirectional
  subset and upper-interval Möbius inversion over arbitrary index types and additive commutative
  groups (`Finset.subset_moebius_inversion_iff`, `Finset.superset_moebius_inversion_iff`).

## Main declarations

- `IncidenceAlgebra.strictZeta`, `IncidenceAlgebra.one_add_strictZeta`,
  `IncidenceAlgebra.strictZeta_add_one`, `IncidenceAlgebra.zeta_sub_one`: the strict incidence
  element $\eta$ and its identity $1 + \eta = \eta + 1 = \zeta$.
- `IncidenceAlgebra.intervalMultichains`, `IncidenceAlgebra.strictChains`: finite sets of $k$-step
  interval multichains and $k$-interior strict chains between $a$ and $b$.
- `IncidenceAlgebra.zeta_pow_succ_apply`, `IncidenceAlgebra.strictZeta_pow_succ_apply`,
  `IncidenceAlgebra.strictZeta_pow_apply_eq_zero_of_card_Ioc_lt`: convolution-power enumeration and
  local nilpotence of $\eta$.
- `IncidenceAlgebra.mu_apply_eq_sum_strictZeta_pow`,
  `IncidenceAlgebra.mu_apply_eq_alternating_sum_strictChains`,
  `IncidenceAlgebra.eulerChar_eq_alternating_sum_strictChains`: Philip Hall's alternating chain
  theorem and reduced Euler characteristic specialization.
- `Finset.iccSdiffOrderIso`, `IncidenceAlgebra.mu_finset_apply`,
  `IncidenceAlgebra.mu_finset_of_subset`, `Finset.subset_moebius_inversion_iff`,
  `Finset.superset_moebius_inversion_iff`: Boolean interval order isomorphism, Boolean Möbius
  formula, and subset/superset Möbius inversion.

## References

* Michele Caprio, Teddy Seidenfeld, *Constriction for sets of probabilities*, arXiv:2301.05655
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

/-! ### Strict incidence element, interval multichains, and strict chains -/

namespace IncidenceAlgebra

section StrictZeta

/-- The strict incidence element $\eta \in I(\alpha, \mathbb{k})$, assigning $1$ to strictly
ordered pairs $a < b$ and $0$ otherwise. -/
def strictZeta (𝕜 : Type*) {α : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLT α] :
    IncidenceAlgebra 𝕜 α :=
  ⟨fun a b ↦ if a < b then 1 else 0, fun _a _b h ↦ ite_eq_right_iff.2 fun hh ↦ (h hh.le).elim⟩

/-- Function-level unfolding equation for `IncidenceAlgebra.strictZeta`. -/
theorem strictZeta_def (𝕜 : Type*) {α : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLT α] :
    ⇑(strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) = fun a b ↦ if a < b then 1 else 0 := rfl

/-- Pointwise evaluation of `IncidenceAlgebra.strictZeta`. -/
@[simp, grind =]
theorem strictZeta_apply {𝕜 α : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLT α]
    (a b : α) : strictZeta 𝕜 a b = if a < b then 1 else 0 := rfl

/-- On strictly comparable elements $a < b$, `strictZeta 𝕜 a b` equals $1$. -/
theorem strictZeta_of_lt {𝕜 α : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLT α]
    {a b : α} (h : a < b) : strictZeta 𝕜 a b = 1 := ite_eq_left h

/-- Diagonal vanishing $\eta(a, a) = 0$ of `IncidenceAlgebra.strictZeta`. -/
@[grind =]
theorem strictZeta_self {𝕜 α : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [DecidableLT α] (a : α) :
    strictZeta 𝕜 a a = 0 := by simp [strictZeta_apply]

/-- Decomposition $1 + \eta = \zeta$ in the incidence algebra of a partial order. -/
@[simp]
theorem one_add_strictZeta {𝕜 α : Type*} [AddZeroClass 𝕜] [One 𝕜] [PartialOrder α]
    [DecidableEq α] [DecidableLE α] [DecidableLT α] :
    (1 + strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) = zeta 𝕜 := by
  ext a b hab
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  · simp [hab, hlt, hlt.ne]

/-- Decomposition $\eta + 1 = \zeta$ in the incidence algebra of a partial order. -/
@[simp]
theorem strictZeta_add_one {𝕜 α : Type*} [AddZeroClass 𝕜] [One 𝕜] [PartialOrder α]
    [DecidableEq α] [DecidableLE α] [DecidableLT α] :
    (strictZeta 𝕜 + 1 : IncidenceAlgebra 𝕜 α) = zeta 𝕜 := by
  ext a b hab
  obtain rfl | hlt := hab.eq_or_lt
  · simp
  · simp [hab, hlt, hlt.ne]

/-- Over an additive group equipped with $1$, $\zeta - 1 = \eta$ in `IncidenceAlgebra 𝕜 α`. -/
@[simp]
theorem zeta_sub_one {𝕜 α : Type*} [AddGroup 𝕜] [One 𝕜] [PartialOrder α]
    [DecidableEq α] [DecidableLE α] [DecidableLT α] :
    (zeta 𝕜 - 1 : IncidenceAlgebra 𝕜 α) = strictZeta 𝕜 :=
  sub_eq_of_eq_add strictZeta_add_one.symm

end StrictZeta

section Chains

/-- The finite set $\mathcal{M}_k(a, b)$ of $k$-step interval multichains
$a \le x_0 \le \dots \le x_{k-1} \le b$ in a locally finite partial order (consisting of the unique
empty tuple at $k = 0$ when $a \le b$, and empty whenever $a \not\le b$). -/
def intervalMultichains {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableLE α]
    (a b : α) (k : ℕ) : Finset (Fin k → α) :=
  {x ∈ Fintype.piFinset (fun _ : Fin k ↦ Icc a b) | a ≤ b ∧ Monotone x}

/-- Explicit finset definition of `IncidenceAlgebra.intervalMultichains`. -/
theorem intervalMultichains_def {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] (a b : α) (k : ℕ) :
    intervalMultichains a b k =
      {x ∈ Fintype.piFinset (fun _ : Fin k ↦ Icc a b) | a ≤ b ∧ Monotone x} := rfl

/-- Membership characterization for `IncidenceAlgebra.intervalMultichains`. -/
@[simp, grind =]
theorem mem_intervalMultichains {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] {a b : α} {k : ℕ} {x : Fin k → α} :
    x ∈ intervalMultichains a b k ↔ a ≤ b ∧ (∀ i, x i ∈ Icc a b) ∧ Monotone x := by
  rw [intervalMultichains_def, mem_filter, Fintype.mem_piFinset]
  tauto

/-- When $a \not\le b$, `intervalMultichains a b k` is empty for every $k \in \mathbb{N}$. -/
theorem intervalMultichains_eq_empty_of_not_le {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] {a b : α} (h : ¬ a ≤ b) (k : ℕ) :
    intervalMultichains a b k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  simp [h]

/-- At $k = 0$, `intervalMultichains a b 0` has cardinality $1$ when $a \le b$ and $0$ otherwise. -/
@[simp]
theorem card_intervalMultichains_zero {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] (a b : α) :
    #(intervalMultichains a b 0) = if a ≤ b then 1 else 0 := by
  split_ifs with hab
  · rw [card_eq_one]
    exact ⟨Fin.elim0, by ext x; simp [Subsingleton.elim x Fin.elim0, hab, Monotone]⟩
  · rw [intervalMultichains_eq_empty_of_not_le hab, card_empty]

/-- The finite set $\mathcal{C}_k(a, b)$ of $k$-interior strict chains
$a < x_0 < \dots < x_{k-1} < b$ in a locally finite partial order (consisting of the unique empty
tuple at $k = 0$ when $a < b$, and empty whenever $a \not< b$). -/
def strictChains {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableLT α]
    (a b : α) (k : ℕ) : Finset (Fin k → α) :=
  {x ∈ Fintype.piFinset (fun _ : Fin k ↦ Ioo a b) | a < b ∧ StrictMono x}

/-- Explicit finset definition of `IncidenceAlgebra.strictChains`. -/
theorem strictChains_def {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] (a b : α) (k : ℕ) :
    strictChains a b k =
      {x ∈ Fintype.piFinset (fun _ : Fin k ↦ Ioo a b) | a < b ∧ StrictMono x} := rfl

/-- Membership characterization for `IncidenceAlgebra.strictChains`. -/
@[simp, grind =]
theorem mem_strictChains {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] {a b : α} {k : ℕ} {x : Fin k → α} :
    x ∈ strictChains a b k ↔ a < b ∧ (∀ i, x i ∈ Ioo a b) ∧ StrictMono x := by
  rw [strictChains_def, mem_filter, Fintype.mem_piFinset]
  tauto

/-- When $a \not< b$, `strictChains a b k` is empty for every $k \in \mathbb{N}$. -/
theorem strictChains_eq_empty_of_not_lt {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] {a b : α} (h : ¬ a < b) (k : ℕ) :
    strictChains a b k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  simp [h]

/-- At $k = 0$, `strictChains a b 0` has cardinality $1$ when $a < b$ and $0$ otherwise. -/
@[simp]
theorem card_strictChains_zero {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] (a b : α) :
    #(strictChains a b 0) = if a < b then 1 else 0 := by
  split_ifs with hab
  · rw [card_eq_one]
    exact ⟨Fin.elim0, by ext x; simp [Subsingleton.elim x Fin.elim0, hab, StrictMono]⟩
  · rw [strictChains_eq_empty_of_not_lt hab, card_empty]

end Chains

end IncidenceAlgebra

namespace OrderIso

/-- Order isomorphisms preserve `IncidenceAlgebra.strictZeta`. -/
theorem strictZeta_map {𝕜 α β : Type*} [Zero 𝕜] [One 𝕜] [Preorder α] [Preorder β]
    [DecidableLT α] [DecidableLT β] (e : α ≃o β) (a b : α) :
    IncidenceAlgebra.strictZeta 𝕜 (e a) (e b) = IncidenceAlgebra.strictZeta 𝕜 a b := by simp

/-- Order isomorphisms preserve the cardinality of $k$-step interval multichains. -/
@[simp]
theorem card_intervalMultichains_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableLE α] [DecidableLE β]
    (e : α ≃o β) (a b : α) (k : ℕ) :
    #(IncidenceAlgebra.intervalMultichains (e a) (e b) k) =
      #(IncidenceAlgebra.intervalMultichains a b k) := by
  refine card_nbij' (fun f ↦ e.symm ∘ f) (fun g ↦ e ∘ g) ?_ ?_ (fun f _ ↦ by ext; simp)
    (fun g _ ↦ by ext; simp)
  · intro f hf
    rw [mem_coe, IncidenceAlgebra.mem_intervalMultichains] at hf ⊢
    rcases hf with ⟨hab, hmem, hmono⟩
    refine ⟨e.map_rel_iff.1 hab, fun i ↦ ?_, e.symm.monotone.comp hmono⟩
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hmem i)
    exact mem_Icc.2 ⟨by simpa using e.symm.monotone h1, by simpa using e.symm.monotone h2⟩
  · intro g hg
    rw [mem_coe, IncidenceAlgebra.mem_intervalMultichains] at hg ⊢
    rcases hg with ⟨hab, hmem, hmono⟩
    refine ⟨e.monotone hab, fun i ↦ ?_, e.monotone.comp hmono⟩
    obtain ⟨h1, h2⟩ := mem_Icc.1 (hmem i)
    exact mem_Icc.2 ⟨e.monotone h1, e.monotone h2⟩

/-- Order isomorphisms preserve the cardinality of $k$-interior strict chains. -/
@[simp]
theorem card_strictChains_map {α β : Type*} [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableLT α] [DecidableLT β]
    (e : α ≃o β) (a b : α) (k : ℕ) :
    #(IncidenceAlgebra.strictChains (e a) (e b) k) =
      #(IncidenceAlgebra.strictChains a b k) := by
  refine card_nbij' (fun f ↦ e.symm ∘ f) (fun g ↦ e ∘ g) ?_ ?_ (fun f _ ↦ by ext; simp)
    (fun g _ ↦ by ext; simp)
  · intro f hf
    rw [mem_coe, IncidenceAlgebra.mem_strictChains] at hf ⊢
    rcases hf with ⟨hab, hmem, hmono⟩
    refine ⟨by simpa using e.symm.strictMono hab, fun i ↦ ?_, e.symm.strictMono.comp hmono⟩
    obtain ⟨h1, h2⟩ := mem_Ioo.1 (hmem i)
    exact mem_Ioo.2 ⟨by simpa using e.symm.strictMono h1, by simpa using e.symm.strictMono h2⟩
  · intro g hg
    rw [mem_coe, IncidenceAlgebra.mem_strictChains] at hg ⊢
    rcases hg with ⟨hab, hmem, hmono⟩
    refine ⟨e.strictMono hab, fun i ↦ ?_, e.strictMono.comp hmono⟩
    obtain ⟨h1, h2⟩ := mem_Ioo.1 (hmem i)
    exact mem_Ioo.2 ⟨e.strictMono h1, e.strictMono h2⟩

end OrderIso

/-! ### Chain enumeration by convolution powers and Philip Hall's theorem -/

namespace IncidenceAlgebra

section PhilipHall

/-- Recursive decomposition of $(k + 1)$-step interval multichains by peeling off the final
coordinate $x_k \in [a, b]$. -/
theorem card_intervalMultichains_succ {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLE α] (a b : α) (k : ℕ) :
    #(intervalMultichains a b (k + 1)) = ∑ x ∈ Icc a b, #(intervalMultichains a x k) := by
  rw [← card_sigma]
  refine card_nbij' (fun f ↦ ⟨f (Fin.last k), Fin.init f⟩) (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_
    (fun f _ ↦ Fin.snoc_init_self f) (fun ⟨x, g⟩ _ ↦ by ext <;> simp [Fin.snoc_last, Fin.init_snoc])
  · intro f hf
    rw [mem_coe, mem_intervalMultichains] at hf
    rcases hf with ⟨_, hmem, hmono⟩
    have hlast := hmem (Fin.last k)
    refine mem_coe.2 (mem_sigma.2 ⟨hlast,
      mem_intervalMultichains.2 ⟨(mem_Icc.1 hlast).1, fun i ↦ ?_,
        fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.2 hij)⟩⟩)
    exact mem_Icc.2 ⟨(mem_Icc.1 (hmem i.castSucc)).1, hmono (Fin.le_last i.castSucc)⟩
  · intro p hp
    rcases mem_sigma.1 (mem_coe.1 hp) with ⟨hx, hg⟩
    rw [mem_Icc] at hx
    rw [mem_coe, mem_intervalMultichains]
    rw [mem_intervalMultichains] at hg
    rcases hg with ⟨_, hmem, hmono⟩
    refine ⟨hx.1.trans hx.2, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases (by simpa [Fin.snoc_last] using hx) (fun i' ↦ ?_) i
      simpa [Fin.snoc_castSucc] using
        ⟨(mem_Icc.1 (hmem i')).1, (mem_Icc.1 (hmem i')).2.trans hx.2⟩
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
      · refine Fin.lastCases (fun _ ↦ by simp [Fin.snoc_last]) (fun i' _ ↦ ?_) i
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using (mem_Icc.1 (hmem i')).2
      · refine Fin.lastCases (fun h ↦ absurd h (not_le_of_gt (Fin.castSucc_lt_last j')))
          (fun i' h ↦ ?_) i
        simpa [Fin.snoc_castSucc] using hmono (Fin.castSucc_le_castSucc_iff.1 h)

/-- Recursive decomposition of $(k + 1)$-interior strict chains by peeling off the final interior
coordinate $x_k \in (a, b)$. -/
theorem card_strictChains_succ {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] (a b : α) (k : ℕ) :
    #(strictChains a b (k + 1)) = ∑ x ∈ Ioo a b, #(strictChains a x k) := by
  rw [← card_sigma]
  refine card_nbij' (fun f ↦ ⟨f (Fin.last k), Fin.init f⟩) (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_
    (fun f _ ↦ Fin.snoc_init_self f) (fun ⟨x, g⟩ _ ↦ by ext <;> simp [Fin.snoc_last, Fin.init_snoc])
  · intro f hf
    rw [mem_coe, mem_strictChains] at hf
    rcases hf with ⟨_, hmem, hmono⟩
    have hlast := hmem (Fin.last k)
    refine mem_coe.2 (mem_sigma.2 ⟨hlast,
      mem_strictChains.2 ⟨(mem_Ioo.1 hlast).1, fun i ↦ ?_,
        fun i j hij ↦ hmono (Fin.castSucc_lt_castSucc_iff.2 hij)⟩⟩)
    exact mem_Ioo.2 ⟨(mem_Ioo.1 (hmem i.castSucc)).1, hmono (Fin.castSucc_lt_last i)⟩
  · intro p hp
    rcases mem_sigma.1 (mem_coe.1 hp) with ⟨hx, hg⟩
    rw [mem_Ioo] at hx
    rw [mem_coe, mem_strictChains]
    rw [mem_strictChains] at hg
    rcases hg with ⟨_, hmem, hmono⟩
    refine ⟨hx.1.trans hx.2, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · refine Fin.lastCases (by simpa [Fin.snoc_last] using hx) (fun i' ↦ ?_) i
      simpa [Fin.snoc_castSucc] using
        ⟨(mem_Ioo.1 (hmem i')).1, (mem_Ioo.1 (hmem i')).2.trans hx.2⟩
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
      · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i
        simpa [Fin.snoc_castSucc, Fin.snoc_last] using (mem_Ioo.1 (hmem i')).2
      · refine Fin.lastCases (fun h ↦ absurd (h.trans (Fin.castSucc_lt_last j')) (lt_irrefl _))
          (fun i' h ↦ ?_) i
        simpa [Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.1 h)

/-- Over any semiring $\mathbb{k}$, the $(k + 1)$-st convolution power $\zeta^{k+1}(a, b)$ counts
$k$-step interval multichains from $a$ to $b$. -/
theorem zeta_pow_succ_apply {𝕜 α : Type*} [Semiring 𝕜] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLE α] (a b : α) (k : ℕ) :
    ((zeta 𝕜 : IncidenceAlgebra 𝕜 α) ^ (k + 1)) a b = #(intervalMultichains a b k) := by
  induction k generalizing b with
  | zero =>
    rw [zero_add, pow_one, zeta_apply, card_intervalMultichains_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, mul_apply, card_intervalMultichains_succ, Nat.cast_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [ih x, zeta_of_le (mem_Icc.1 hx).2, mul_one]

/-- Over any semiring $\mathbb{k}$, the $(k + 1)$-st convolution power $\eta^{k+1}(a, b)$ of
`strictZeta` counts $k$-interior strict chains from $a$ to $b$. -/
theorem strictZeta_pow_succ_apply {𝕜 α : Type*} [Semiring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a b : α) (k : ℕ) :
    ((strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) ^ (k + 1)) a b = #(strictChains a b k) := by
  induction k generalizing b with
  | zero =>
    rw [zero_add, pow_one, strictZeta_apply, card_strictChains_zero]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, mul_apply, card_strictChains_succ, Nat.cast_sum]
    rw [← sum_subset Ioo_subset_Icc_self]
    · refine sum_congr rfl fun x hx ↦ ?_
      rw [ih x, strictZeta_of_lt (mem_Ioo.1 hx).2, mul_one]
    · intro x _ hnot
      rw [ih x, strictZeta_apply]
      rw [mem_Ioo, not_and_or] at hnot
      rcases hnot with hax | hxb
      · rw [strictChains_eq_empty_of_not_lt hax]
        simp
      · simp [hxb]

/-- Whenever $k \ge |(a, b]|$, there are no $k$-interior strict chains between $a$ and $b$. -/
theorem strictChains_eq_empty_of_card_Ioc_le {α : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableLT α] {a b : α} {k : ℕ} (hk : #(Ioc a b) ≤ k) :
    strictChains a b k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_strictChains] at hx
  rcases hx with ⟨hab, hmem, hmono⟩
  let y : Fin (k + 1) → α := Fin.snoc x b
  have hy_mono : StrictMono y := by
    intro i j hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j hij
    · refine Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ ?_) i
      simpa [y, Fin.snoc_castSucc, Fin.snoc_last] using (mem_Ioo.1 (hmem i')).2
    · refine Fin.lastCases (fun h ↦ absurd (h.trans (Fin.castSucc_lt_last j')) (lt_irrefl _))
        (fun i' h ↦ ?_) i
      simpa [y, Fin.snoc_castSucc] using hmono (Fin.castSucc_lt_castSucc_iff.1 h)
  have hsub : (univ.map ⟨y, hy_mono.injective⟩ : Finset α) ⊆ Ioc a b := by
    intro z hz
    rcases mem_map.1 hz with ⟨i, _, rfl⟩
    refine Fin.lastCases (by simpa [y, Fin.snoc_last] using mem_Ioc.2 ⟨hab, le_rfl⟩) (fun i' ↦ ?_) i
    have hi := mem_Ioo.1 (hmem i')
    simpa [y, Fin.snoc_castSucc] using mem_Ioc.2 ⟨hi.1, hi.2.le⟩
  have hcard := card_le_card hsub
  simp only [card_map, card_univ, Fintype.card_fin] at hcard
  omega

/-- Local nilpotence of `strictZeta`: over any semiring $\mathbb{k}$, if $|(a, b]| < m$, then
$\eta^m(a, b) = 0$. -/
theorem strictZeta_pow_apply_eq_zero_of_card_Ioc_lt {𝕜 α : Type*} [Semiring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} {m : ℕ}
    (hm : #(Ioc a b) < m) :
    ((strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) ^ m) a b = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  rw [strictZeta_pow_succ_apply, strictChains_eq_empty_of_card_Ioc_le (Nat.le_of_lt_succ hm),
    card_empty, Nat.cast_zero]

/-- At exponent $m = |(a, b]| + 1$, $\eta^{|(a, b]| + 1}(a, b) = 0$ over any semiring
$\mathbb{k}$. -/
@[simp]
theorem strictZeta_pow_card_Ioc_succ_apply {𝕜 α : Type*} [Semiring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] (a b : α) :
    ((strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) ^ (#(Ioc a b) + 1)) a b = 0 :=
  strictZeta_pow_apply_eq_zero_of_card_Ioc_lt (Nat.lt_succ_self _)

/-- **Philip Hall's alternating power formula**: over any ring $\mathbb{k}$, for every integer
$N > |(a, b]|$, $\mu(a, b) = \sum_{k=0}^{N-1} (-1)^k \eta^k(a, b)$. -/
theorem mu_apply_eq_sum_strictZeta_pow {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} {N : ℕ}
    (hN : #(Ioc a b) < N) :
    mu 𝕜 a b =
      ∑ k ∈ range N, (-1 : ℤ) ^ k • ((strictZeta 𝕜 : IncidenceAlgebra 𝕜 α) ^ k) a b := by
  let : DecidableLE α := Classical.decRel _
  set η : IncidenceAlgebra 𝕜 α := strictZeta 𝕜
  set S : IncidenceAlgebra 𝕜 α := ∑ k ∈ range N, (-η) ^ k
  have hzetaS : zeta 𝕜 * S = 1 - (-η) ^ N := by
    rw [← one_add_strictZeta, ← sub_neg_eq_add]
    exact mul_neg_geom_sum (-η) N
  have hS : S = mu 𝕜 - mu 𝕜 * (-η) ^ N := by
    calc
      S = (mu 𝕜 * zeta 𝕜) * S := by rw [mu_mul_zeta, one_mul]
      _ = mu 𝕜 * (zeta 𝕜 * S) := mul_assoc _ _ _
      _ = mu 𝕜 * (1 - (-η) ^ N) := by rw [hzetaS]
      _ = mu 𝕜 - mu 𝕜 * (-η) ^ N := by rw [mul_sub, mul_one]
  have hvanish : ((mu 𝕜 * (-η) ^ N : IncidenceAlgebra 𝕜 α) a b) = 0 := by
    rw [neg_pow, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, ← zsmul_eq_mul, mul_smul_comm,
      constSMul_apply, mul_apply]
    suffices ∑ x ∈ Icc a b, mu 𝕜 a x * (η ^ N) x b = 0 by rw [this, smul_zero]
    refine sum_eq_zero fun x hx ↦ ?_
    have hlt : #(Ioc x b) < N :=
      (card_le_card (Ioc_subset_Ioc_left (mem_Icc.1 hx).1)).trans_lt hN
    rw [strictZeta_pow_apply_eq_zero_of_card_Ioc_lt hlt, mul_zero]
  have heval : S a b = mu 𝕜 a b - (mu 𝕜 * (-η) ^ N : IncidenceAlgebra 𝕜 α) a b := by
    rw [hS, sub_apply]
  rw [hvanish, sub_zero] at heval
  rw [← heval]
  refine (map_sum
    { toFun := fun g : IncidenceAlgebra 𝕜 α ↦ g a b
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl : IncidenceAlgebra 𝕜 α →+ 𝕜 }
    (fun k ↦ (-η) ^ k) (range N)).trans (sum_congr rfl fun k _ ↦ ?_)
  rw [neg_pow, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow, ← zsmul_eq_mul, map_zsmul]
  rfl

/-- **Philip Hall's alternating strict-chain theorem**: over any ring $\mathbb{k}$, for every
integer $N > |(a, b]|$,
$\mu(a, b) = \mathbf{1}_{a = b} + \sum_{k=1}^{N-1} (-1)^k |\mathcal{C}_{k-1}(a, b)| \cdot 1$. -/
theorem mu_apply_eq_alternating_sum_strictChains {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {a b : α} {N : ℕ}
    (hN : #(Ioc a b) < N) :
    mu 𝕜 a b =
      (if a = b then 1 else 0) +
        ∑ k ∈ Ico 1 N, (-1 : ℤ) ^ k • (#(strictChains a b (k - 1)) : 𝕜) := by
  have hr : range N = cons 0 (Ico 1 N) (by simp) := by
    ext k
    simp only [mem_range, mem_cons, mem_Ico]
    omega
  rw [mu_apply_eq_sum_strictZeta_pow hN, hr, sum_cons, pow_zero, one_smul, pow_zero, one_apply]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (mem_Ico.1 hk).1
  have hpow := strictZeta_pow_succ_apply (𝕜 := 𝕜) a b (k - 1)
  rw [Nat.sub_add_cancel hk1] at hpow
  rw [hpow]

/-- In any locally finite bounded partial order with $\bot < \top$, the Möbius invariant
`eulerChar 𝕜 α = mu 𝕜 ⊥ ⊤` equals the alternating sum of interior strict-chain counts between
$\bot$ and $\top$. -/
theorem eulerChar_eq_alternating_sum_strictChains {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α]
    [BoundedOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    (h : (⊥ : α) < ⊤) :
    eulerChar 𝕜 α =
      ∑ k ∈ Ico 1 (#(Ioc (⊥ : α) ⊤) + 1),
        (-1 : ℤ) ^ k • (#(strictChains (⊥ : α) ⊤ (k - 1)) : 𝕜) := by
  change mu 𝕜 (⊥ : α) ⊤ = _
  rw [mu_apply_eq_alternating_sum_strictChains (Nat.lt_succ_self _),
    ite_eq_right_iff.2 fun heq ↦ (h.ne heq).elim, zero_add]

end PhilipHall

end IncidenceAlgebra

/-! ### Boolean subset lattices and subset/superset Möbius inversion -/

namespace Finset

/-- For finite subsets $s \subseteq t$ of any index type $\iota$, relative complementation
$u \mapsto u \setminus s$ is an order isomorphism from the closed interval $[s, t]$ onto the
powerset lattice of $t \setminus s$, with inverse $v \mapsto s \cup v$. -/
def iccSdiffOrderIso {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t) :
    {u : Finset ι // u ∈ Icc s t} ≃o {v : Finset ι // v ∈ (t \ s).powerset} where
  toFun u := ⟨u.val \ s, mem_powerset.2 (sdiff_subset_sdiff (mem_Icc.1 u.property).2 Subset.rfl)⟩
  invFun v := ⟨s ∪ v.val, mem_Icc.2 ⟨subset_union_left,
    union_subset hst ((mem_powerset.1 v.property).trans sdiff_subset)⟩⟩
  left_inv u := Subtype.ext (union_sdiff_of_subset (mem_Icc.1 u.property).1)
  right_inv v := Subtype.ext (union_sdiff_cancel_left
    (disjoint_sdiff.mono_right (mem_powerset.1 v.property)))
  map_rel_iff' {u₁ u₂} := by
    simp only [Equiv.coe_fn_mk, ← Subtype.coe_le_coe]
    refine ⟨fun h ↦ ?_, fun h ↦ sdiff_subset_sdiff h Subset.rfl⟩
    rw [← union_sdiff_of_subset (mem_Icc.1 u₁.property).1,
      ← union_sdiff_of_subset (mem_Icc.1 u₂.property).1]
    exact union_subset_union Subset.rfl h

/-- Forward evaluation of `Finset.iccSdiffOrderIso` on underlying finsets. -/
@[simp, grind =]
theorem iccSdiffOrderIso_apply {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (u : {u : Finset ι // u ∈ Icc s t}) :
    (iccSdiffOrderIso hst u : Finset ι) = u.val \ s := rfl

/-- Inverse evaluation of `Finset.iccSdiffOrderIso` on underlying finsets. -/
@[simp, grind =]
theorem iccSdiffOrderIso_symm_apply {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (v : {v : Finset ι // v ∈ (t \ s).powerset}) :
    ((iccSdiffOrderIso hst).symm v : Finset ι) = s ∪ v.val := rfl

/-- Invariance of the incidence-algebra Möbius function under `Finset.iccSdiffOrderIso`. -/
theorem mu_iccSdiffOrderIso {𝕜 ι : Type*} [AddCommGroup 𝕜] [One 𝕜] [DecidableEq ι]
    {s t : Finset ι} (hst : s ⊆ t) (u₁ u₂ : {u : Finset ι // u ∈ Icc s t}) :
    IncidenceAlgebra.mu 𝕜 (iccSdiffOrderIso hst u₁) (iccSdiffOrderIso hst u₂) =
      IncidenceAlgebra.mu 𝕜 u₁ u₂ :=
  (iccSdiffOrderIso hst).mu_map u₁ u₂

end Finset

namespace IncidenceAlgebra

/-- **Boolean-lattice Möbius formula**: over any ring $\mathbb{k}$ and any index type $\iota$, the
Möbius function of `Finset ι` ordered by inclusion is $(-1)^{|t \setminus s|}$ when $s \subseteq t$
and $0$ otherwise. -/
theorem mu_finset_apply {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] (s t : Finset ι) :
    mu 𝕜 s t = if s ⊆ t then (-1 : 𝕜) ^ #(t \ s) else 0 := by
  let ν : IncidenceAlgebra 𝕜 (Finset ι) :=
    ⟨fun a b ↦ if a ⊆ b then (-1 : 𝕜) ^ #(b \ a) else 0, fun _ _ h ↦ ite_eq_right h⟩
  have hν : ν * zeta 𝕜 = 1 := by
    ext a b hab
    change ∑ u ∈ Icc a b, (if a ⊆ u then (-1 : 𝕜) ^ #(u \ a) else 0) * zeta 𝕜 u b =
      if a = b then 1 else 0
    have hsum :
        ∑ u ∈ Icc a b, (if a ⊆ u then (-1 : 𝕜) ^ #(u \ a) else 0) * zeta 𝕜 u b =
          ∑ u ∈ Icc a b, (-1 : 𝕜) ^ (#u - #a) := by
      refine sum_congr rfl fun u hu ↦ ?_
      obtain ⟨hau, hub⟩ := mem_Icc.1 hu
      rw [ite_eq_left hau, zeta_of_le hub, mul_one, card_sdiff_of_subset hau]
    rw [hsum, sum_Icc_neg_one_pow_card_sub_card_left]
  have heq : ν = mu 𝕜 := left_inv_eq_right_inv hν (zeta_mul_mu (𝕜 := 𝕜) (α := Finset ι))
  exact (congr_fun (DFunLike.congr_fun heq s) t).symm

/-- On comparable finite subsets $s \subseteq t$, the Möbius function of `Finset ι` equals
$(-1)^{|t| - |s|}$. -/
theorem mu_finset_of_subset {𝕜 ι : Type*} [Ring 𝕜] [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) : mu 𝕜 s t = (-1 : 𝕜) ^ (#t - #s) := by
  rw [mu_finset_apply, ite_eq_left hst, card_sdiff_of_subset hst]

end IncidenceAlgebra

namespace Finset

/-- **Subset Möbius inversion (inclusion–exclusion)**: for any index type $\iota$, additive
commutative group $M$, and functions $f, g : \mathrm{Finset}\,\iota \to M$,
$g(s) = \sum_{t \subseteq s} f(t)$ holds for all $s$ if and only if
$f(s) = \sum_{t \subseteq s} (-1)^{|s| - |t|} \cdot g(t)$ holds for all $s$. -/
theorem subset_moebius_inversion_iff {ι M : Type*} [AddCommGroup M] (f g : Finset ι → M) :
    (∀ s : Finset ι, g s = ∑ t ∈ s.powerset, f t) ↔
      (∀ s : Finset ι, f s = ∑ t ∈ s.powerset, (-1 : ℤ) ^ (#s - #t) • g t) := by
  classical
  constructor
  · intro hg s
    symm
    simp_rw [hg, ← Iic_eq_powerset, smul_sum]
    rw [sum_comm' (t' := Iic s) (s' := fun r ↦ Icc r s) fun t r ↦ by
      simp only [mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, Subset.trans h.2 h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩]
    simp_rw [← sum_smul, sum_Icc_neg_one_pow_card_sub_card_right]
    simp
  · intro hf s
    symm
    simp_rw [hf, ← Iic_eq_powerset]
    rw [sum_comm' (t' := Iic s) (s' := fun r ↦ Icc r s) fun t r ↦ by
      simp only [mem_Iic, mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, Subset.trans h.2 h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩]
    simp_rw [← sum_smul, sum_Icc_neg_one_pow_card_sub_card_left]
    simp

/-- **Upper-interval (superset) Möbius inversion**: inside any ambient finite set
$u \in \mathrm{Finset}\,\iota$ and for any additive commutative group $M$,
$g(s) = \sum_{s \subseteq t \subseteq u} f(t)$ holds for all $s \subseteq u$ if and only if
$f(s) = \sum_{s \subseteq t \subseteq u} (-1)^{|t| - |s|} \cdot g(t)$ holds for all
$s \subseteq u$. -/
theorem superset_moebius_inversion_iff {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    (u : Finset ι) (f g : Finset ι → M) :
    (∀ s ⊆ u, g s = ∑ t ∈ Icc s u, f t) ↔
      (∀ s ⊆ u, f s = ∑ t ∈ Icc s u, (-1 : ℤ) ^ (#t - #s) • g t) := by
  constructor
  · intro hg s hs
    symm
    calc
      ∑ t ∈ Icc s u, (-1 : ℤ) ^ (#t - #s) • g t
        = ∑ t ∈ Icc s u, ∑ r ∈ Icc t u, (-1 : ℤ) ^ (#t - #s) • f r := by
          refine sum_congr rfl fun t ht ↦ ?_
          rw [hg t (mem_Icc.1 ht).2, smul_sum]
      _ = ∑ r ∈ Icc s u, (∑ t ∈ Icc s r, (-1 : ℤ) ^ (#t - #s)) • f r := by
          rw [sum_comm' (t' := Icc s u) (s' := fun r ↦ Icc s r) fun t r ↦ by
            simp only [mem_Icc]
            exact ⟨fun ⟨⟨hst, _⟩, ⟨htr, hru⟩⟩ ↦ ⟨⟨hst, htr⟩, ⟨Subset.trans hst htr, hru⟩⟩,
              fun ⟨⟨hst, htr⟩, ⟨_, hru⟩⟩ ↦ ⟨⟨hst, Subset.trans htr hru⟩, ⟨htr, hru⟩⟩⟩]
          simp_rw [← sum_smul]
      _ = f s := by
          simp_rw [sum_Icc_neg_one_pow_card_sub_card_left]
          have hmem : s ∈ Icc s u := mem_Icc.2 ⟨Subset.rfl, hs⟩
          simp [hmem]
  · intro hf s hs
    symm
    calc
      ∑ t ∈ Icc s u, f t
        = ∑ t ∈ Icc s u, ∑ r ∈ Icc t u, (-1 : ℤ) ^ (#r - #t) • g r :=
          sum_congr rfl fun t ht ↦ hf t (mem_Icc.1 ht).2
      _ = ∑ r ∈ Icc s u, (∑ t ∈ Icc s r, (-1 : ℤ) ^ (#r - #t)) • g r := by
          rw [sum_comm' (t' := Icc s u) (s' := fun r ↦ Icc s r) fun t r ↦ by
            simp only [mem_Icc]
            exact ⟨fun ⟨⟨hst, _⟩, ⟨htr, hru⟩⟩ ↦ ⟨⟨hst, htr⟩, ⟨Subset.trans hst htr, hru⟩⟩,
              fun ⟨⟨hst, htr⟩, ⟨_, hru⟩⟩ ↦ ⟨⟨hst, Subset.trans htr hru⟩, ⟨htr, hru⟩⟩⟩]
          simp_rw [← sum_smul]
      _ = g s := by
          simp_rw [sum_Icc_neg_one_pow_card_sub_card_right]
          have hmem : s ∈ Icc s u := mem_Icc.2 ⟨Subset.rfl, hs⟩
          simp [hmem]

end Finset

/-! ### Non-vacuity witnesses -/

namespace IncidenceAlgebra

/-- Concrete non-vacuity witness on `Fin 3` and `Finset (Fin 3)` over $\mathbb{Z}$, exhibiting
nonempty and empty interior strict-chain sets, $2$-step interval multichains, Philip Hall Möbius
evaluation, and the nonzero Boolean Euler characteristic $\chi(\mathcal{P}(\mathrm{Fin}\, 3)) = -1$.
-/
theorem fin3_chains_and_eulerChar_witness :
    #(strictChains (0 : Fin 3) 2 1) = 1 ∧
      #(strictChains (0 : Fin 3) 2 2) = 0 ∧
      #(intervalMultichains (0 : Fin 3) 2 2) = 6 ∧
      mu ℤ (0 : Fin 3) 1 = -1 ∧
      eulerChar ℤ (Finset (Fin 3)) = -1 ∧
      ∑ k ∈ Ico 1 (#(Ioc (⊥ : Finset (Fin 3)) ⊤) + 1),
        (-1 : ℤ) ^ k • (#(strictChains (⊥ : Finset (Fin 3)) ⊤ (k - 1)) : ℤ) = -1 := by
  have hchi : eulerChar ℤ (Finset (Fin 3)) = -1 := by
    change mu ℤ (∅ : Finset (Fin 3)) univ = -1
    rw [mu_finset_of_subset (empty_subset univ)]
    decide
  refine ⟨by decide, by decide, by decide, ?_, hchi, ?_⟩
  · rw [mu_apply_eq_alternating_sum_strictChains (N := 2) (by decide)]
    decide
  · rw [← eulerChar_eq_alternating_sum_strictChains (by decide : (⊥ : Finset (Fin 3)) < ⊤)]
    exact hchi

end IncidenceAlgebra

namespace Finset

/-- Nontrivial witness for subset and superset Möbius inversion over $\mathbb{Z}$ on
`Finset (Fin 3)`. -/
theorem exists_nontrivial_subset_moebius_inversion_int :
    ∃ (ι : Type) (_ : DecidableEq ι) (_ : Nontrivial (Finset ι))
      (u : Finset ι) (f g : Finset ι → ℤ),
      f ≠ g ∧ g ∅ ≠ g u ∧
        (∀ s, g s = ∑ t ∈ s.powerset, f t) ∧
        (∀ s, f s = ∑ t ∈ s.powerset, (-1 : ℤ) ^ (#s - #t) • g t) := by
  refine ⟨Fin 3, inferInstance, ⟨∅, univ, by decide⟩, univ, fun s ↦ (#s : ℤ),
    fun s ↦ ∑ t ∈ s.powerset, (#t : ℤ), ?_, by decide, fun _ ↦ rfl, ?_⟩
  · intro hfg
    have h := congr_fun hfg univ
    revert h
    decide
  · exact (subset_moebius_inversion_iff _ _).1 fun _ ↦ rfl

end Finset
