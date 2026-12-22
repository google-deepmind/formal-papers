module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 1D Additive Rainbow Schur Numbers

This module develops foundational theory for additive rainbow Schur numbers on finite subsets of
additive magmas and proves the exact logarithmic formula on integer intervals
$[m] = \{1, \dots, m\}$ under standard Lean axioms:

1. **Rainbow additive triples and rainbow-free sets** (`Finset.IsRainbowAddTriple`,
   `Finset.HasRainbowAdd`, `Finset.IsRainbowAddFree`): a triple $(x, y, z)$ in an additive magma
   is rainbow under a coloring $c$ if $x + y = z$ and $c(x), c(y), c(z)$ are pairwise distinct.
   Includes monotonicity under subset inclusion, contravariance under color-merging maps
   $f \circ c$, pullback along additive homomorphisms `AddMonoidHom`, and decidability instances.
2. **Exact colorings and rainbow Schur numbers** (`Finset.IsExactColoring`,
   `Finset.rainbowSchurNumber`, `AddEquiv.rainbowSchurNumber_map`): the rainbow Schur number
   $\mathrm{RS}(S)$ of a finite set $S$ is the least $r \ge 1$ such that every surjective coloring
   $c : S \to \{1, \dots, r\}$ admits a rainbow solution to $x + y = z$ in $S$. Establishes
   $1 \le \mathrm{RS}(S) \le |S| + 1$, threshold equivalences via color merging
   $x \mapsto \min(c(x), r)$, exact values for sum-free sets, and invariance under `AddEquiv`.
3. **First-appearance color indices and exponential growth** (`Nat.firstColorPos`,
   `Nat.firstColorIndex`, `Nat.two_mul_firstColorIndex_le_succ`, `Nat.two_pow_le_firstColorIndex`,
   `Nat.two_pow_mul_firstColorIndex_one_le`): ordering the first occurrence $s_0 < s_1 < \dots$ of
   each color appearing on $[m]$ gives $s_0 = 1$ and $2 s_i \le s_{i+1}$ whenever $[m]$ is
   rainbow-free, yielding $2^i \le s_i$, $2^{i-1} s_1 \le s_i$, and the color-count bounds
   $|c([m])| \le \lfloor \log_2 m + 1 \rfloor$ and $|c([m])| \le \log_2(m / s_1) + 2$.
4. **2-adic valuation coloring and exact values on $[m]$** (`Nat.isRainbowAddFree_Icc_padicValNat`,
   `Nat.rainbowSchurNumber_Icc_eq_log_add_two`, `Nat.rainbowSchurNumber_Icc_eq_floor_logb_add_two`):
   coloring $x \in [m]$ by $v_2(x) + 1$ uses $\lfloor \log_2 m \rfloor + 1$ colors without rainbow
   triples, establishing $\mathrm{RS}([m]) = \lfloor \log_2 m + 2 \rfloor$ for all $m \ge 3$
   together with concrete evaluations for $m \in \{1, 2, 3, 4\}$.

## Main declarations

- `Finset.IsRainbowAddTriple`, `Finset.isRainbowAddTriple_def`, `Finset.isRainbowAddTriple_iff`,
  `Finset.IsRainbowAddTriple.symm`, `Finset.IsRainbowAddTriple.comp`: rainbow solutions to
  $x + y = z$.
- `Finset.HasRainbowAdd`, `Finset.hasRainbowAdd_def`, `Finset.hasRainbowAdd_iff`,
  `Finset.HasRainbowAdd.mono`, `Finset.HasRainbowAdd.comp`: existence of rainbow additive triples
  in a finite set.
- `Finset.IsRainbowAddFree`, `Finset.isRainbowAddFree_def`, `Finset.isRainbowAddFree_iff`,
  `Finset.IsRainbowAddFree.mono`, `Finset.IsRainbowAddFree.comp`,
  `Finset.IsRainbowAddFree.of_addHom`: rainbow-free finite sets and homomorphism pullbacks.
- `Finset.IsExactColoring`, `Finset.isExactColoring_def`, `Finset.isExactColoring_iff`,
  `Finset.IsExactColoring.card_le`: surjective colorings onto a target palette.
- `Finset.rainbowSchurNumber`, `Finset.rainbowSchurNumber_def`, `Finset.rainbowSchurNumber_pos`,
  `Finset.one_le_rainbowSchurNumber`, `Finset.rainbowSchurNumber_le_card_add_one`,
  `Finset.rainbowSchurNumber_le_iff`, `Finset.lt_rainbowSchurNumber_iff`,
  `Finset.rainbowSchurNumber_eq_of_le_of_lt`,
  `Finset.rainbowSchurNumber_eq_card_add_one_of_no_add`, `AddEquiv.rainbowSchurNumber_map`:
  rainbow Schur number API and additive-equivalence invariance.
- `Nat.firstColorPos`, `Nat.firstColorPos_def`, `Nat.mem_firstColorPos_iff`,
  `Nat.firstColorPos_subset`, `Nat.card_firstColorPos_eq`, `Nat.firstColorIndex`,
  `Nat.firstColorIndex_def`, `Nat.firstColorIndex_apply`, `Nat.firstColorIndex_mem_firstColorPos`,
  `Nat.firstColorIndex_mem_Icc`, `Nat.firstColorIndex_strictMono`,
  `Nat.firstColorIndex_zero_eq_one`, `Nat.c_firstColorIndex_ne`,
  `Nat.exists_lt_firstColorIndex_eq`: first-appearance positions of colors on $[m]$.
- `Nat.two_mul_firstColorIndex_le_succ`, `Nat.two_pow_le_firstColorIndex`,
  `Nat.two_pow_mul_firstColorIndex_one_le`, `Nat.two_pow_sub_two_mul_firstColorIndex_one_le`,
  `Nat.card_image_Icc_le_log_add_one`, `Nat.card_image_Icc_le_logb_add_one`,
  `Nat.card_image_Icc_le_logb_add_two`: exponential doubling and logarithmic color bounds.
- `Nat.isRainbowAddFree_Icc_padicValNat`, `Nat.rainbowSchurNumber_Icc_eq_log_add_two`,
  `Nat.rainbowSchurNumber_Icc_eq_floor_logb_add_two`, `Nat.rainbowSchurNumber_Icc_one`,
  `Nat.rainbowSchurNumber_Icc_two`, `Nat.rainbowSchurNumber_Icc_three`,
  `Nat.rainbowSchurNumber_Icc_four`: exact rainbow Schur numbers of $[m]$.

## References

* Kean Fallon, Ethan Manhart, Joe Miller, Hunter Rehm, Nathan Warnberg, et al., *Rainbow numbers
  of $[m] \times [n]$ for $x_1 + x_2 = x_3$*, arXiv:2301.10349 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Finset

section RainbowTriple

/-- A triple `(x, y, z)` in an additive magma is rainbow under `c` if `x + y = z` and
`c x`, `c y`, `c z` are pairwise distinct. -/
def IsRainbowAddTriple {α β : Type*} [Add α] (c : α → β) (x y z : α) : Prop :=
  x + y = z ∧ c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z

/-- Definitional equality for `Finset.IsRainbowAddTriple`. -/
theorem isRainbowAddTriple_def {α β : Type*} [Add α] (c : α → β) (x y z : α) :
    IsRainbowAddTriple c x y z = (x + y = z ∧ c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z) :=
  rfl

/-- Characterization of `Finset.IsRainbowAddTriple`. -/
@[simp, grind =]
theorem isRainbowAddTriple_iff {α β : Type*} [Add α] {c : α → β} {x y z : α} :
    IsRainbowAddTriple c x y z ↔ x + y = z ∧ c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z :=
  Iff.rfl

/-- Symmetry of `Finset.IsRainbowAddTriple` in the first two arguments when addition is
commutative. -/
theorem IsRainbowAddTriple.symm {α β : Type*} [AddCommMagma α] {c : α → β} {x y z : α}
    (h : IsRainbowAddTriple c x y z) : IsRainbowAddTriple c y x z :=
  ⟨(add_comm x y).symm.trans h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩

/-- If `(x, y, z)` is rainbow under a post-composed coloring `f ∘ c`, it is rainbow under `c`. -/
theorem IsRainbowAddTriple.comp {α β γ : Type*} [Add α] {c : α → β} {f : β → γ} {x y z : α}
    (h : IsRainbowAddTriple (f ∘ c) x y z) : IsRainbowAddTriple c x y z :=
  ⟨h.1, fun hxy ↦ h.2.1 (congrArg f hxy), fun hxz ↦ h.2.2.1 (congrArg f hxz),
    fun hyz ↦ h.2.2.2 (congrArg f hyz)⟩

/-- Post-composing a coloring with an injective map preserves `Finset.IsRainbowAddTriple`. -/
theorem IsRainbowAddTriple.comp_injective {α β γ : Type*} [Add α] {c : α → β} {f : β → γ}
    (hf : Function.Injective f) {x y z : α} (h : IsRainbowAddTriple c x y z) :
    IsRainbowAddTriple (f ∘ c) x y z :=
  ⟨h.1, hf.ne h.2.1, hf.ne h.2.2.1, hf.ne h.2.2.2⟩

instance instDecidableIsRainbowAddTriple {α β : Type*} [Add α] [DecidableEq α] [DecidableEq β]
    (c : α → β) (x y z : α) : Decidable (IsRainbowAddTriple c x y z) :=
  inferInstanceAs (Decidable (x + y = z ∧ c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z))

end RainbowTriple

section RainbowFree

/-- A finite set `S` has a rainbow additive triple under `c` if there exist `x, y, z ∈ S`
forming a rainbow triple `x + y = z`. -/
def HasRainbowAdd {α β : Type*} [Add α] (S : Finset α) (c : α → β) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, IsRainbowAddTriple c x y z

/-- Definitional equality for `Finset.HasRainbowAdd`. -/
theorem hasRainbowAdd_def {α β : Type*} [Add α] (S : Finset α) (c : α → β) :
    S.HasRainbowAdd c = (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, IsRainbowAddTriple c x y z) :=
  rfl

/-- Characterization of `Finset.HasRainbowAdd`. -/
@[simp, grind =]
theorem hasRainbowAdd_iff {α β : Type*} [Add α] {S : Finset α} {c : α → β} :
    S.HasRainbowAdd c ↔ ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, IsRainbowAddTriple c x y z :=
  Iff.rfl

/-- Monotonicity of `Finset.HasRainbowAdd` under subset inclusion. -/
theorem HasRainbowAdd.mono {α β : Type*} [Add α] {S T : Finset α} {c : α → β}
    (hST : S ⊆ T) (h : S.HasRainbowAdd c) : T.HasRainbowAdd c := by
  obtain ⟨x, hx, y, hy, z, hz, htri⟩ := h
  exact ⟨x, hST hx, y, hST hy, z, hST hz, htri⟩

/-- Contravariance of `Finset.HasRainbowAdd` under post-composition of colorings. -/
theorem HasRainbowAdd.comp {α β γ : Type*} [Add α] {S : Finset α} {c : α → β} {f : β → γ}
    (h : S.HasRainbowAdd (f ∘ c)) : S.HasRainbowAdd c := by
  obtain ⟨x, hx, y, hy, z, hz, htri⟩ := h
  exact ⟨x, hx, y, hy, z, hz, htri.comp⟩

instance instDecidableHasRainbowAdd {α β : Type*} [Add α] [DecidableEq α] [DecidableEq β]
    (S : Finset α) (c : α → β) : Decidable (S.HasRainbowAdd c) :=
  inferInstanceAs (Decidable (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, IsRainbowAddTriple c x y z))

/-- A finite set `S` is rainbow-free under `c` if it contains no rainbow solution to `x + y = z`. -/
def IsRainbowAddFree {α β : Type*} [Add α] (S : Finset α) (c : α → β) : Prop :=
  ¬ S.HasRainbowAdd c

/-- Definitional equality for `Finset.IsRainbowAddFree`. -/
theorem isRainbowAddFree_def {α β : Type*} [Add α] (S : Finset α) (c : α → β) :
    S.IsRainbowAddFree c = ¬ S.HasRainbowAdd c :=
  rfl

/-- Universal-quantifier characterization of `Finset.IsRainbowAddFree`. -/
theorem isRainbowAddFree_iff {α β : Type*} [Add α] {S : Finset α} {c : α → β} :
    S.IsRainbowAddFree c ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ IsRainbowAddTriple c x y z := by
  rw [IsRainbowAddFree, hasRainbowAdd_iff]
  push Not
  rfl

/-- Contravariant monotonicity of `Finset.IsRainbowAddFree` under subset inclusion. -/
theorem IsRainbowAddFree.mono {α β : Type*} [Add α] {S T : Finset α} {c : α → β}
    (hST : S ⊆ T) (h : T.IsRainbowAddFree c) : S.IsRainbowAddFree c :=
  fun hS ↦ h (hS.mono hST)

/-- Merging colors preserves `Finset.IsRainbowAddFree`. -/
theorem IsRainbowAddFree.comp {α β γ : Type*} [Add α] {S : Finset α} {c : α → β}
    (h : S.IsRainbowAddFree c) (f : β → γ) : S.IsRainbowAddFree (f ∘ c) :=
  fun hfc ↦ h hfc.comp

/-- Pullback of `Finset.IsRainbowAddFree` along an additive homomorphism mapping `S` into `T`. -/
theorem IsRainbowAddFree.of_addHom {α β γ : Type*} [AddZeroClass α] [AddZeroClass γ]
    {S : Finset α} {T : Finset γ} {c : γ → β} (hT : T.IsRainbowAddFree c)
    (f : α →+ γ) (hST : ∀ x ∈ S, f x ∈ T) :
    S.IsRainbowAddFree (c ∘ f) := by
  intro ⟨x, hx, y, hy, z, hz, hsum, hxy, hxz, hyz⟩
  exact hT ⟨f x, hST x hx, f y, hST y hy, f z, hST z hz,
    by rw [← map_add, hsum], hxy, hxz, hyz⟩

instance instDecidableIsRainbowAddFree {α β : Type*} [Add α] [DecidableEq α] [DecidableEq β]
    (S : Finset α) (c : α → β) : Decidable (S.IsRainbowAddFree c) :=
  inferInstanceAs (Decidable (¬ S.HasRainbowAdd c))

end RainbowFree

section ExactColoring

/-- A coloring `c : α → β` is exact on `S` onto `T` when `S.image c = T`. -/
def IsExactColoring {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (c : α → β) : Prop :=
  S.image c = T

/-- Definitional equality for `Finset.IsExactColoring`. -/
theorem isExactColoring_def {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (c : α → β) : S.IsExactColoring T c = (S.image c = T) :=
  rfl

/-- Characterization of `Finset.IsExactColoring`. -/
@[simp, grind =]
theorem isExactColoring_iff {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    {c : α → β} : S.IsExactColoring T c ↔ S.image c = T :=
  Iff.rfl

/-- An exact coloring onto `T` requires `T.card ≤ S.card`. -/
theorem IsExactColoring.card_le {α β : Type*} [DecidableEq β] {S : Finset α} {T : Finset β}
    {c : α → β} (h : S.IsExactColoring T c) : T.card ≤ S.card := by
  rw [isExactColoring_iff] at h
  rw [← h]
  exact Finset.card_image_le

instance instDecidableIsExactColoring {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (c : α → β) : Decidable (S.IsExactColoring T c) :=
  inferInstanceAs (Decidable (S.image c = T))

end ExactColoring

section RainbowSchurNumber

/-- The rainbow Schur number `S.rainbowSchurNumber` of a finite set `S` in an additive magma:
the least positive integer `r` such that every exact `r`-coloring of `S` onto `{1, ..., r}`
admits a rainbow additive triple `x + y = z` in `S`. -/
noncomputable def rainbowSchurNumber {α : Type*} [Add α] (S : Finset α) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧
    ∀ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 r) c → S.HasRainbowAdd c}

/-- Definitional equality for `Finset.rainbowSchurNumber`. -/
theorem rainbowSchurNumber_def {α : Type*} [Add α] (S : Finset α) :
    S.rainbowSchurNumber = sInf {r : ℕ | 1 ≤ r ∧
      ∀ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 r) c → S.HasRainbowAdd c} :=
  rfl

private theorem card_add_one_mem_rainbowSchurSet {α : Type*} [Add α] (S : Finset α) :
    S.card + 1 ∈ {r : ℕ | 1 ≤ r ∧
      ∀ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 r) c → S.HasRainbowAdd c} := by
  refine ⟨Nat.le_add_left 1 S.card, fun c hc ↦ False.elim ?_⟩
  have hcard := hc.card_le
  rw [Nat.card_Icc] at hcard
  omega

/-- Upper bound `S.rainbowSchurNumber ≤ S.card + 1` for every finite set `S`. -/
theorem rainbowSchurNumber_le_card_add_one {α : Type*} [Add α] (S : Finset α) :
    S.rainbowSchurNumber ≤ S.card + 1 :=
  Nat.sInf_le (card_add_one_mem_rainbowSchurSet S)

private theorem spec_rainbowSchurNumber {α : Type*} [Add α] (S : Finset α) :
    1 ≤ S.rainbowSchurNumber ∧
      ∀ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 S.rainbowSchurNumber) c →
        S.HasRainbowAdd c :=
  Nat.sInf_mem ⟨S.card + 1, card_add_one_mem_rainbowSchurSet S⟩

/-- Every finite set `S` has `1 ≤ S.rainbowSchurNumber`. -/
theorem one_le_rainbowSchurNumber {α : Type*} [Add α] (S : Finset α) :
    1 ≤ S.rainbowSchurNumber :=
  (spec_rainbowSchurNumber S).1

/-- Every finite set `S` has strictly positive `S.rainbowSchurNumber`. -/
theorem rainbowSchurNumber_pos {α : Type*} [Add α] (S : Finset α) :
    0 < S.rainbowSchurNumber :=
  (spec_rainbowSchurNumber S).1

/-- Upper threshold characterization of `Finset.rainbowSchurNumber`, proved by merging colors
above `S.rainbowSchurNumber` via `fun x ↦ min (c x) S.rainbowSchurNumber`. -/
theorem rainbowSchurNumber_le_iff {α : Type*} [Add α] {S : Finset α} {r : ℕ} :
    S.rainbowSchurNumber ≤ r ↔
      1 ≤ r ∧ ∀ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 r) c → S.HasRainbowAdd c := by
  refine ⟨fun hle ↦ ?_, fun h ↦ Nat.sInf_le h⟩
  obtain ⟨hr₀, hc₀⟩ := spec_rainbowSchurNumber S
  refine ⟨hr₀.trans hle, fun c hc ↦ ?_⟩
  let r₀ := S.rainbowSchurNumber
  let c₀ : α → ℕ := fun x ↦ min (c x) r₀
  have hc₀_exact : S.IsExactColoring (Finset.Icc 1 r₀) c₀ := by
    rw [isExactColoring_iff] at hc ⊢
    ext k
    simp only [mem_image, mem_Icc, c₀]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hcx : c x ∈ Finset.Icc 1 r := hc ▸ mem_image_of_mem c hx
      rw [mem_Icc] at hcx
      exact ⟨le_min hcx.1 hr₀, min_le_right _ _⟩
    · rintro ⟨hk1, hkr₀⟩
      have hkr : k ∈ Finset.Icc 1 r := mem_Icc.mpr ⟨hk1, hkr₀.trans hle⟩
      rw [← hc, mem_image] at hkr
      obtain ⟨x, hx, rfl⟩ := hkr
      exact ⟨x, hx, min_eq_left hkr₀⟩
  exact (hc₀ c₀ hc₀_exact).comp (f := fun k ↦ min k r₀)

/-- Strict lower-bound characterization of `Finset.rainbowSchurNumber` for `1 ≤ r`:
`r < S.rainbowSchurNumber` if and only if `S` admits a rainbow-free exact `r`-coloring. -/
theorem lt_rainbowSchurNumber_iff {α : Type*} [Add α] {S : Finset α} {r : ℕ} (hr : 1 ≤ r) :
    r < S.rainbowSchurNumber ↔
      ∃ c : α → ℕ, S.IsExactColoring (Finset.Icc 1 r) c ∧ S.IsRainbowAddFree c := by
  rw [← not_le, rainbowSchurNumber_le_iff]
  simp [hr, IsRainbowAddFree]

/-- Exact characterization of `S.rainbowSchurNumber = r + 1` from upper and lower bounds. -/
theorem rainbowSchurNumber_eq_of_le_of_lt {α : Type*} [Add α] {S : Finset α} {r : ℕ}
    (hle : S.rainbowSchurNumber ≤ r + 1) (hlt : r < S.rainbowSchurNumber) :
    S.rainbowSchurNumber = r + 1 :=
  le_antisymm hle hlt

/-- If `S` has no solutions to `x + y = z`, then `S.rainbowSchurNumber = S.card + 1`. -/
theorem rainbowSchurNumber_eq_card_add_one_of_no_add {α : Type*} [Add α] {S : Finset α}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y ≠ z) :
    S.rainbowSchurNumber = S.card + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact le_antisymm (rainbowSchurNumber_le_card_add_one ∅) (one_le_rainbowSchurNumber ∅)
  · classical
    have hcard : 1 ≤ S.card := hne.card_pos
    let e := S.equivFin
    let c : α → ℕ := fun x ↦ if hx : x ∈ S then (e ⟨x, hx⟩).val + 1 else 0
    have hexact : S.IsExactColoring (Finset.Icc 1 S.card) c := by
      rw [isExactColoring_iff]
      ext k
      simp only [mem_image, mem_Icc, c]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hx)]
        exact ⟨Nat.le_add_left 1 _, (e ⟨x, hx⟩).isLt⟩
      · rintro ⟨hk1, hkc⟩
        have hmem := (e.symm ⟨k - 1, by omega⟩).property
        refine ⟨(e.symm ⟨k - 1, by omega⟩).val, hmem, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hmem), Subtype.coe_eta, e.apply_symm_apply,
          Fin.val_mk]
        omega
    have hfree : S.IsRainbowAddFree c := by
      rw [isRainbowAddFree_iff]
      intro x hx y hy z hz htri
      exact h x hx y hy z hz htri.1
    exact rainbowSchurNumber_eq_of_le_of_lt (rainbowSchurNumber_le_card_add_one S)
      ((lt_rainbowSchurNumber_iff hcard).mpr ⟨c, hexact, hfree⟩)

end RainbowSchurNumber

end Finset

/-- Invariance of `Finset.rainbowSchurNumber` under additive equivalences `AddEquiv`. -/
theorem AddEquiv.rainbowSchurNumber_map {α γ : Type*} [Add α] [Add γ]
    (S : Finset α) (e : α ≃+ γ) :
    (S.map e.toEquiv.toEmbedding).rainbowSchurNumber = S.rainbowSchurNumber := by
  simp only [Finset.rainbowSchurNumber_def]
  congr 1
  ext r
  refine and_congr_right fun _ ↦ ?_
  have himg : ∀ c' : γ → ℕ,
      (S.map e.toEquiv.toEmbedding).image c' = S.image (c' ∘ e) := by
    intro c'
    ext k
    simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
      Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  have hrain : ∀ c' : γ → ℕ,
      (S.map e.toEquiv.toEmbedding).HasRainbowAdd c' ↔ S.HasRainbowAdd (c' ∘ e) := by
    intro c'
    simp only [Finset.hasRainbowAdd_iff, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, hsum, h1, h2, h3⟩
      exact ⟨x, hx, y, hy, z, hz, e.injective ((map_add e x y).trans hsum), h1, h2, h3⟩
    · rintro ⟨x, hx, y, hy, z, hz, hsum, h1, h2, h3⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, e z, ⟨z, hz, rfl⟩,
        (map_add e x y).symm.trans (congrArg e hsum), h1, h2, h3⟩
  constructor
  · intro h c hc
    have hcomp : (c ∘ e.symm) ∘ e = c := by ext x; simp
    have hc' : (S.map e.toEquiv.toEmbedding).IsExactColoring (Finset.Icc 1 r) (c ∘ e.symm) := by
      rw [Finset.isExactColoring_iff, himg, hcomp]
      exact hc
    have hr' := (hrain (c ∘ e.symm)).mp (h (c ∘ e.symm) hc')
    rwa [hcomp] at hr'
  · intro h c' hc'
    rw [Finset.isExactColoring_iff, himg] at hc'
    exact (hrain c').mpr (h (c' ∘ e) hc')

namespace Nat

section FirstColorIndex

/-- The set of positions `x ∈ Finset.Icc 1 m` where color `c x` appears for the first time. -/
noncomputable def firstColorPos {β : Type*} (c : ℕ → β) (m : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x ↦ ∀ y ∈ Finset.Icc 1 m, y < x → c y ≠ c x)
    (Classical.decPred _) (Finset.Icc 1 m)

/-- Definitional equality for `Nat.firstColorPos`. -/
theorem firstColorPos_def {β : Type*} (c : ℕ → β) (m : ℕ) :
    firstColorPos c m =
      @Finset.filter ℕ (fun x ↦ ∀ y ∈ Finset.Icc 1 m, y < x → c y ≠ c x)
        (Classical.decPred _) (Finset.Icc 1 m) :=
  rfl

/-- Membership characterization for `Nat.firstColorPos`. -/
@[simp, grind =]
theorem mem_firstColorPos_iff {β : Type*} {c : ℕ → β} {m x : ℕ} :
    x ∈ firstColorPos c m ↔
      x ∈ Finset.Icc 1 m ∧ ∀ y ∈ Finset.Icc 1 m, y < x → c y ≠ c x :=
  @Finset.mem_filter ℕ _ (Classical.decPred _) (Finset.Icc 1 m) x

/-- Every first-appearance position lies in `Finset.Icc 1 m`. -/
theorem firstColorPos_subset {β : Type*} (c : ℕ → β) (m : ℕ) :
    firstColorPos c m ⊆ Finset.Icc 1 m :=
  @Finset.filter_subset ℕ _ (Classical.decPred _) (Finset.Icc 1 m)

/-- The number of first-appearance positions equals the number of distinct colors on `[m]`. -/
theorem card_firstColorPos_eq {β : Type*} [DecidableEq β] (c : ℕ → β) (m : ℕ) :
    (firstColorPos c m).card = ((Finset.Icc 1 m).image c).card := by
  refine Finset.card_bij (fun x _ ↦ c x) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_image_of_mem c (firstColorPos_subset c m hx)
  · intro x₁ hx₁ x₂ hx₂ h
    rw [mem_firstColorPos_iff] at hx₁ hx₂
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · exact False.elim (hx₂.2 x₁ hx₁.1 hlt h)
    · rfl
    · exact False.elim (hx₁.2 x₂ hx₂.1 hgt h.symm)
  · intro b hb
    rw [Finset.mem_image] at hb
    let S := (Finset.Icc 1 m).filter (fun y ↦ c y = b)
    have hS : S.Nonempty := by
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    let x := S.min' hS
    have hxS : x ∈ S := Finset.min'_mem S hS
    rw [Finset.mem_filter] at hxS
    refine ⟨x, mem_firstColorPos_iff.mpr ⟨hxS.1, fun y hy hyx hcy ↦ ?_⟩, hxS.2⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨hy, hcy.trans hxS.2⟩
    exact absurd (Finset.min'_le S y hyS) (not_le_of_gt hyx)

/-- The `k`-th smallest first-appearance position of a color on `Finset.Icc 1 m` (0-indexed),
defaulting to `0` when `k ≥ (firstColorPos c m).card`. -/
noncomputable def firstColorIndex {β : Type*} (c : ℕ → β) (m k : ℕ) : ℕ :=
  if h : k < (firstColorPos c m).card then
    (firstColorPos c m).orderEmbOfFin rfl ⟨k, h⟩
  else 0

/-- Definitional equality for `Nat.firstColorIndex`. -/
theorem firstColorIndex_def {β : Type*} (c : ℕ → β) (m k : ℕ) :
    firstColorIndex c m k =
      if h : k < (firstColorPos c m).card then
        (firstColorPos c m).orderEmbOfFin rfl ⟨k, h⟩
      else 0 :=
  rfl

/-- Evaluation of `Nat.firstColorIndex` within bounds. -/
@[simp]
theorem firstColorIndex_apply {β : Type*} (c : ℕ → β) (m : ℕ) {k : ℕ}
    (hk : k < (firstColorPos c m).card) :
    firstColorIndex c m k = (firstColorPos c m).orderEmbOfFin rfl ⟨k, hk⟩ := by
  rw [firstColorIndex, dite_eq_left_of_eq_true (eq_true hk)]

/-- For `k < (firstColorPos c m).card`, `firstColorIndex c m k` belongs to `firstColorPos c m`. -/
theorem firstColorIndex_mem_firstColorPos {β : Type*} (c : ℕ → β) {m k : ℕ}
    (hk : k < (firstColorPos c m).card) :
    firstColorIndex c m k ∈ firstColorPos c m := by
  rw [firstColorIndex_apply c m hk]
  exact Finset.orderEmbOfFin_mem (firstColorPos c m) rfl ⟨k, hk⟩

/-- For `k < ((Finset.Icc 1 m).image c).card`, `firstColorIndex c m k` lies in `Finset.Icc 1 m`. -/
theorem firstColorIndex_mem_Icc {β : Type*} [DecidableEq β] (c : ℕ → β) {m k : ℕ}
    (hk : k < ((Finset.Icc 1 m).image c).card) :
    firstColorIndex c m k ∈ Finset.Icc 1 m :=
  firstColorPos_subset c m
    (firstColorIndex_mem_firstColorPos c ((card_firstColorPos_eq c m).symm ▸ hk))

/-- Strict monotonicity of `Nat.firstColorIndex` on valid indices. -/
theorem firstColorIndex_strictMono {β : Type*} (c : ℕ → β) {m i j : ℕ}
    (hij : i < j) (hj : j < (firstColorPos c m).card) :
    firstColorIndex c m i < firstColorIndex c m j := by
  have hi : i < (firstColorPos c m).card := lt_trans hij hj
  rw [firstColorIndex_apply c m hi, firstColorIndex_apply c m hj]
  exact (firstColorPos c m).orderEmbOfFin rfl |>.strictMono hij

/-- For `1 ≤ m`, the first color index `firstColorIndex c m 0` is `1`. -/
theorem firstColorIndex_zero_eq_one {β : Type*} (c : ℕ → β) {m : ℕ} (hm : 1 ≤ m) :
    firstColorIndex c m 0 = 1 := by
  have h1 : 1 ∈ firstColorPos c m := by
    rw [mem_firstColorPos_iff]
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, fun y hy hy1 ↦ ?_⟩
    rw [Finset.mem_Icc] at hy
    omega
  have hpos : 0 < (firstColorPos c m).card := Finset.card_pos.mpr ⟨1, h1⟩
  have hmem := mem_firstColorPos_iff.mp (firstColorIndex_mem_firstColorPos c hpos)
  rw [Finset.mem_Icc] at hmem
  have hle : firstColorIndex c m 0 ≤ 1 := by
    obtain ⟨k, hk⟩ := (firstColorPos c m).orderIsoOfFin rfl |>.surjective ⟨1, h1⟩
    have hkval : (firstColorPos c m).orderEmbOfFin rfl k = 1 := congrArg Subtype.val hk
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hkeq : k = ⟨0, hpos⟩ := Fin.ext hk0
      rw [firstColorIndex_apply c m hpos, ← hkeq, hkval]
    · exact absurd ((firstColorIndex_strictMono c hkpos k.isLt).trans_eq
        (by rw [firstColorIndex_apply c m k.isLt, hkval])) (not_lt_of_ge hmem.1.1)
  omega

/-- Distinct valid indices yield distinct colors at `firstColorIndex`. -/
theorem c_firstColorIndex_ne {β : Type*} (c : ℕ → β) {m i j : ℕ}
    (hi : i < (firstColorPos c m).card) (hj : j < (firstColorPos c m).card) (hij : i ≠ j) :
    c (firstColorIndex c m i) ≠ c (firstColorIndex c m j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hxi : firstColorIndex c m i ∈ Finset.Icc 1 m :=
      firstColorPos_subset c m (firstColorIndex_mem_firstColorPos c hi)
    have hxj := mem_firstColorPos_iff.mp (firstColorIndex_mem_firstColorPos c hj)
    exact hxj.2 _ hxi (firstColorIndex_strictMono c hlt hj)
  · have hxj : firstColorIndex c m j ∈ Finset.Icc 1 m :=
      firstColorPos_subset c m (firstColorIndex_mem_firstColorPos c hj)
    have hxi := mem_firstColorPos_iff.mp (firstColorIndex_mem_firstColorPos c hi)
    exact (hxi.2 _ hxj (firstColorIndex_strictMono c hgt hi)).symm

/-- Every `x ∈ Finset.Icc 1 m` has a first-appearance index `i` with `firstColorIndex c m i ≤ x`
and `c (firstColorIndex c m i) = c x`. -/
theorem exists_lt_firstColorIndex_eq {β : Type*} (c : ℕ → β) {m x : ℕ}
    (hx : x ∈ Finset.Icc 1 m) :
    ∃ i < (firstColorPos c m).card,
      firstColorIndex c m i ≤ x ∧ c (firstColorIndex c m i) = c x := by
  classical
  let S := (Finset.Icc 1 m).filter (fun y ↦ c y = c x)
  have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, rfl⟩
  let y₀ := S.min' ⟨x, hxS⟩
  have hy₀S : y₀ ∈ S := Finset.min'_mem S ⟨x, hxS⟩
  rw [Finset.mem_filter] at hy₀S
  have hy₀_pos : y₀ ∈ firstColorPos c m := by
    rw [mem_firstColorPos_iff]
    refine ⟨hy₀S.1, fun z hz hzy hcz ↦ ?_⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz, hcz.trans hy₀S.2⟩
    exact absurd (Finset.min'_le S z hzS) (not_le_of_gt hzy)
  obtain ⟨⟨i, hi⟩, hik⟩ := (firstColorPos c m).orderIsoOfFin rfl |>.surjective ⟨y₀, hy₀_pos⟩
  have hval : firstColorIndex c m i = y₀ := by
    rw [firstColorIndex_apply c m hi]
    exact congrArg Subtype.val hik
  refine ⟨i, hi, ?_, ?_⟩
  · rw [hval]
    exact Finset.min'_le S x hxS
  · rw [hval, hy₀S.2]

end FirstColorIndex

section GrowthBounds

/-- Key exponential-doubling step: in a rainbow-free coloring of `Finset.Icc 1 m`, consecutive
first-appearance indices satisfy `2 * firstColorIndex c m i ≤ firstColorIndex c m (i + 1)`. -/
theorem two_mul_firstColorIndex_le_succ {β : Type*} [DecidableEq β] {c : ℕ → β} {m i : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c)
    (hi : i + 1 < ((Finset.Icc 1 m).image c).card) :
    2 * firstColorIndex c m i ≤ firstColorIndex c m (i + 1) := by
  have hi1' : i + 1 < (firstColorPos c m).card := (card_firstColorPos_eq c m).symm ▸ hi
  have hi' : i < (firstColorPos c m).card := Nat.lt_of_succ_lt hi1'
  let x := firstColorIndex c m i
  let z := firstColorIndex c m (i + 1)
  have hx_pos := mem_firstColorPos_iff.mp (firstColorIndex_mem_firstColorPos c hi')
  have hz_pos := mem_firstColorPos_iff.mp (firstColorIndex_mem_firstColorPos c hi1')
  have hx_icc := Finset.mem_Icc.mp hx_pos.1
  have hz_icc := Finset.mem_Icc.mp hz_pos.1
  have hxz : x < z := firstColorIndex_strictMono c (Nat.lt_succ_self i) hi1'
  by_contra! hlt
  let y := z - x
  have hy_icc : y ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hyx : y < x := by omega
  have hyz : y < z := by omega
  have hsum : x + y = z := by omega
  have hcyx : c x ≠ c y := (hx_pos.2 y hy_icc hyx).symm
  have hcxz : c x ≠ c z := hz_pos.2 x hx_pos.1 hxz
  have hcyz : c y ≠ c z := hz_pos.2 y hy_icc hyz
  exact hfree ⟨x, hx_pos.1, y, hy_icc, z, hz_pos.1, hsum, hcyx, hcxz, hcyz⟩

/-- Exponential lower bound `2 ^ i ≤ firstColorIndex c m i` for rainbow-free colorings. -/
theorem two_pow_le_firstColorIndex {β : Type*} [DecidableEq β] {c : ℕ → β} {m i : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c)
    (hi : i < ((Finset.Icc 1 m).image c).card) :
    2 ^ i ≤ firstColorIndex c m i := by
  induction i with
  | zero =>
    have hne : (Finset.Icc 1 m).Nonempty := by
      rw [← Finset.image_nonempty (f := c)]
      exact Finset.card_pos.mp hi
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_Icc] at hw
    rw [Nat.pow_zero, firstColorIndex_zero_eq_one c (by omega)]
  | succ k ih =>
    have hk : k < ((Finset.Icc 1 m).image c).card := Nat.lt_of_succ_lt hi
    have hstep := two_mul_firstColorIndex_le_succ hfree hi
    have ihk := ih hk
    rw [Nat.pow_succ']
    omega

/-- Refined exponential lower bound `2 ^ (i - 1) * firstColorIndex c m 1 ≤ firstColorIndex c m i`
for `1 ≤ i < ((Finset.Icc 1 m).image c).card`. -/
theorem two_pow_mul_firstColorIndex_one_le {β : Type*} [DecidableEq β] {c : ℕ → β} {m i : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c)
    (hi1 : 1 ≤ i) (hi : i < ((Finset.Icc 1 m).image c).card) :
    2 ^ (i - 1) * firstColorIndex c m 1 ≤ firstColorIndex c m i := by
  induction i, hi1 using Nat.le_induction with
  | base => simp
  | succ k hk1 ih =>
    have hk : k < ((Finset.Icc 1 m).image c).card := Nat.lt_of_succ_lt hi
    have hstep := two_mul_firstColorIndex_le_succ hfree hi
    have ihk := ih hk
    have hexp : k + 1 - 1 = (k - 1) + 1 := by omega
    calc 2 ^ (k + 1 - 1) * firstColorIndex c m 1
        = 2 * (2 ^ (k - 1) * firstColorIndex c m 1) := by
          rw [hexp, Nat.pow_succ']
          ring
      _ ≤ 2 * firstColorIndex c m k := Nat.mul_le_mul_left 2 ihk
      _ ≤ firstColorIndex c m (k + 1) := hstep

/-- For any rainbow-free coloring of `Finset.Icc 1 m` using `ℓ ≥ 2` colors,
`2 ^ (ℓ - 2) * firstColorIndex c m 1 ≤ m`. -/
theorem two_pow_sub_two_mul_firstColorIndex_one_le {β : Type*} [DecidableEq β] {c : ℕ → β}
    {m : ℕ} (hfree : (Finset.Icc 1 m).IsRainbowAddFree c)
    (h2 : 2 ≤ ((Finset.Icc 1 m).image c).card) :
    2 ^ (((Finset.Icc 1 m).image c).card - 2) * firstColorIndex c m 1 ≤ m := by
  set ℓ := ((Finset.Icc 1 m).image c).card
  have h1 : 1 ≤ ℓ - 1 := by omega
  have hlt : ℓ - 1 < ℓ := by omega
  have hpow := two_pow_mul_firstColorIndex_one_le hfree h1 hlt
  have hmem := Finset.mem_Icc.mp (firstColorIndex_mem_Icc c hlt)
  have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
  rw [hsub] at hpow
  exact hpow.trans hmem.2

/-- Any rainbow-free coloring of `Finset.Icc 1 m` uses at most `Nat.log 2 m + 1` colors. -/
theorem card_image_Icc_le_log_add_one {β : Type*} [DecidableEq β] {c : ℕ → β} {m : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c) :
    ((Finset.Icc 1 m).image c).card ≤ Nat.log 2 m + 1 := by
  set ℓ := ((Finset.Icc 1 m).image c).card
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · omega
  · have hlt : ℓ - 1 < ℓ := by omega
    have hpow := two_pow_le_firstColorIndex hfree hlt
    have hmem := Finset.mem_Icc.mp (firstColorIndex_mem_Icc c hlt)
    have hlog : ℓ - 1 ≤ Nat.log 2 m :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hpow.trans hmem.2)
    omega

private theorem floor_logb_two_natCast (m : ℕ) :
    ⌊Real.logb 2 (m : ℝ)⌋ = (Nat.log 2 m : ℤ) := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.floor_logb_natCast (Nat.cast_nonneg m), Int.log_natCast]

/-- Real-valued floor-logarithm bound: any rainbow-free coloring of `Finset.Icc 1 m` uses at most
`⌊Real.logb 2 m + 1⌋` colors. -/
theorem card_image_Icc_le_logb_add_one {β : Type*} [DecidableEq β] {c : ℕ → β} {m : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c) :
    (((Finset.Icc 1 m).image c).card : ℝ) ≤ ⌊Real.logb 2 m + 1⌋ := by
  have hnat := card_image_Icc_le_log_add_one hfree
  rw [Int.floor_add_one, floor_logb_two_natCast]
  exact_mod_cast hnat

/-- Refined real-logarithmic bound: when a rainbow-free coloring of `Finset.Icc 1 m` uses `ℓ ≥ 2`
colors and `s₂ = firstColorIndex c m 1`, we have `(ℓ : ℝ) ≤ Real.logb 2 (m / s₂) + 2`. -/
theorem card_image_Icc_le_logb_add_two {β : Type*} [DecidableEq β] {c : ℕ → β} {m : ℕ}
    (hfree : (Finset.Icc 1 m).IsRainbowAddFree c)
    (h2 : 2 ≤ ((Finset.Icc 1 m).image c).card) :
    (((Finset.Icc 1 m).image c).card : ℝ) ≤
      Real.logb 2 ((m : ℝ) / (firstColorIndex c m 1 : ℝ)) + 2 := by
  set ℓ := ((Finset.Icc 1 m).image c).card
  have hm : 1 ≤ m := by
    have hle : ℓ ≤ (Finset.Icc 1 m).card := Finset.card_image_le
    rw [Nat.card_Icc] at hle
    omega
  have hs2 : 2 ≤ firstColorIndex c m 1 := by
    have hstep := two_mul_firstColorIndex_le_succ hfree (by omega : 0 + 1 < ℓ)
    rw [firstColorIndex_zero_eq_one c hm] at hstep
    omega
  have hpow := two_pow_sub_two_mul_firstColorIndex_one_le hfree h2
  have hs2_pos : (0 : ℝ) < (firstColorIndex c m 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hdiv_pos : (0 : ℝ) < (m : ℝ) / (firstColorIndex c m 1 : ℝ) := by positivity
  have hrpow : (2 : ℝ) ^ ((ℓ : ℝ) - 2) * (firstColorIndex c m 1 : ℝ) ≤ (m : ℝ) := by
    have hcast : ((2 ^ (ℓ - 2) * firstColorIndex c m 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hpow
    have hsub : ((ℓ - 2 : ℕ) : ℝ) = (ℓ : ℝ) - 2 := by
      rw [Nat.cast_sub h2, Nat.cast_ofNat]
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, hsub] at hcast
  have hdiv : (2 : ℝ) ^ ((ℓ : ℝ) - 2) ≤ (m : ℝ) / (firstColorIndex c m 1 : ℝ) :=
    (le_div_iff₀ hs2_pos).mpr hrpow
  have hlog : (ℓ : ℝ) - 2 ≤ Real.logb 2 ((m : ℝ) / (firstColorIndex c m 1 : ℝ)) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hdiv_pos).mpr hdiv
  linarith

end GrowthBounds

section ExactIntervals

private theorem padicValNat_two_add_eq_left {x y : ℕ} (hx : x ≠ 0)
    (hxy : padicValNat 2 x < padicValNat 2 y) :
    padicValNat 2 (x + y) = padicValNat 2 x := by
  simp_rw [padicValNat_def] at hxy ⊢
  set a := multiplicity 2 x
  have hdvd_x : 2 ^ a ∣ x := pow_multiplicity_dvd 2 x
  have hdvd_y : 2 ^ (a + 1) ∣ y :=
    (Nat.pow_dvd_pow 2 hxy).trans (pow_multiplicity_dvd 2 y)
  have hdvd_sum : 2 ^ a ∣ x + y :=
    Nat.dvd_add hdvd_x ((Nat.pow_dvd_pow 2 (Nat.le_succ a)).trans hdvd_y)
  have hnot_dvd : ¬ 2 ^ (a + 1) ∣ x + y := by
    intro h
    exact @pow_succ_multiplicity_not_dvd 2 x ⟨Nat.prime_two⟩ hx
      ((Nat.dvd_add_left hdvd_y).mp h)
  have hsum_ne : x + y ≠ 0 := by omega
  have hle1 : a ≤ multiplicity 2 (x + y) :=
    (multiplicity_dvd_iff_le hsum_ne).mp hdvd_sum
  have hle2 : multiplicity 2 (x + y) ≤ a := by
    by_contra! hgt
    exact hnot_dvd ((multiplicity_dvd_iff_le hsum_ne).mpr hgt)
  exact le_antisymm hle2 hle1

/-- The 2-adic valuation coloring `c x = padicValNat 2 x + 1` is exact onto
`Finset.Icc 1 (Nat.log 2 m + 1)` and rainbow-free on `Finset.Icc 1 m` for all `1 ≤ m`. -/
theorem isRainbowAddFree_Icc_padicValNat {m : ℕ} (hm : 1 ≤ m) :
    (Finset.Icc 1 m).IsExactColoring (Finset.Icc 1 (Nat.log 2 m + 1))
      (fun x ↦ padicValNat 2 x + 1) ∧
    (Finset.Icc 1 m).IsRainbowAddFree (fun x ↦ padicValNat 2 x + 1) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.isExactColoring_iff]
    ext k
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hx1, hxm⟩, rfl⟩
      refine ⟨Nat.le_add_left 1 _, Nat.add_le_add_right ?_ 1⟩
      rw [padicValNat_def]
      exact (multiplicity_le_nat_log x).trans (Nat.log_mono_right hxm)
    · rintro ⟨hk1, hkm⟩
      refine ⟨2 ^ (k - 1), ⟨Nat.one_le_two_pow, ?_⟩, ?_⟩
      · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
          (Nat.pow_log_le_self 2 (by omega))
      · rw [padicValNat_def, @Nat.multiplicity_prime_pow 2 ⟨Nat.prime_two⟩ (k - 1)]
        omega
  · rw [Finset.isRainbowAddFree_iff]
    intro x hx y hy z hz ⟨hsum, hxy, hxz, hyz⟩
    dsimp only at hxy hxz hyz
    rw [Finset.mem_Icc] at hx hy
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    have hvne : padicValNat 2 x ≠ padicValNat 2 y := by omega
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · have hval := padicValNat_two_add_eq_left hx0 hlt
      rw [hsum] at hval
      exact hxz (by omega)
    · have hval := padicValNat_two_add_eq_left hy0 hgt
      rw [add_comm y x, hsum] at hval
      exact hyz (by omega)

/-- **Fallon--Giles--Rehm--Wagner--Warnberg Theorem 2.4**: for all `3 ≤ m`,
`(Finset.Icc 1 m).rainbowSchurNumber = Nat.log 2 m + 2`. -/
theorem rainbowSchurNumber_Icc_eq_log_add_two {m : ℕ} (hm : 3 ≤ m) :
    (Finset.Icc 1 m).rainbowSchurNumber = Nat.log 2 m + 2 := by
  set r := Nat.log 2 m + 1
  have hle : (Finset.Icc 1 m).rainbowSchurNumber ≤ r + 1 := by
    rw [Finset.rainbowSchurNumber_le_iff]
    refine ⟨by omega, fun c hc ↦ ?_⟩
    by_contra hnot
    have hfree : (Finset.Icc 1 m).IsRainbowAddFree c := hnot
    have hcard_le := card_image_Icc_le_log_add_one hfree
    rw [Finset.isExactColoring_iff] at hc
    have hcard_eq : ((Finset.Icc 1 m).image c).card = r + 1 := by
      rw [hc, Nat.card_Icc]
      omega
    omega
  have hlt : r < (Finset.Icc 1 m).rainbowSchurNumber := by
    rw [Finset.lt_rainbowSchurNumber_iff (by omega : 1 ≤ r)]
    exact ⟨fun x ↦ padicValNat 2 x + 1, isRainbowAddFree_Icc_padicValNat (by omega : 1 ≤ m)⟩
  exact Finset.rainbowSchurNumber_eq_of_le_of_lt hle hlt

/-- Floor-logarithm form of the exact rainbow Schur number on `[m]` for `3 ≤ m`:
`((Finset.Icc 1 m).rainbowSchurNumber : ℝ) = ⌊Real.logb 2 m + 2⌋`. -/
theorem rainbowSchurNumber_Icc_eq_floor_logb_add_two {m : ℕ} (hm : 3 ≤ m) :
    ((Finset.Icc 1 m).rainbowSchurNumber : ℝ) = ⌊Real.logb 2 m + 2⌋ := by
  rw [rainbowSchurNumber_Icc_eq_log_add_two hm]
  have hadd : Real.logb 2 (m : ℝ) + 2 = Real.logb 2 (m : ℝ) + ((2 : ℤ) : ℝ) := by norm_num
  rw [hadd, Int.floor_add_intCast, floor_logb_two_natCast]
  push_cast
  rfl

/-- Exact rainbow Schur number of `{1}`: `(Finset.Icc 1 1).rainbowSchurNumber = 2`. -/
theorem rainbowSchurNumber_Icc_one : (Finset.Icc 1 1).rainbowSchurNumber = 2 := by
  have hno : ∀ x ∈ Finset.Icc 1 1, ∀ y ∈ Finset.Icc 1 1, ∀ z ∈ Finset.Icc 1 1, x + y ≠ z := by
    intro x hx y hy z hz
    rw [Finset.mem_Icc] at hx hy hz
    omega
  rw [Finset.rainbowSchurNumber_eq_card_add_one_of_no_add hno, Nat.card_Icc]

/-- Exact rainbow Schur number of `{1, 2}`: `(Finset.Icc 1 2).rainbowSchurNumber = 3`. -/
theorem rainbowSchurNumber_Icc_two : (Finset.Icc 1 2).rainbowSchurNumber = 3 := by
  have hcard : (Finset.Icc 1 2).card = 2 := by decide
  have hle : (Finset.Icc 1 2).rainbowSchurNumber ≤ 2 + 1 :=
    hcard ▸ Finset.rainbowSchurNumber_le_card_add_one (Finset.Icc 1 2)
  have hlt : 2 < (Finset.Icc 1 2).rainbowSchurNumber := by
    rw [Finset.lt_rainbowSchurNumber_iff (by decide : 1 ≤ 2)]
    exact ⟨fun x : ℕ ↦ x, by decide⟩
  exact Finset.rainbowSchurNumber_eq_of_le_of_lt hle hlt

/-- Exact rainbow Schur number of `{1, 2, 3}`: `(Finset.Icc 1 3).rainbowSchurNumber = 3`. -/
theorem rainbowSchurNumber_Icc_three : (Finset.Icc 1 3).rainbowSchurNumber = 3 := by
  rw [rainbowSchurNumber_Icc_eq_log_add_two (by decide)]
  decide

/-- Exact rainbow Schur number of `{1, 2, 3, 4}`: `(Finset.Icc 1 4).rainbowSchurNumber = 4`. -/
theorem rainbowSchurNumber_Icc_four : (Finset.Icc 1 4).rainbowSchurNumber = 4 := by
  rw [rainbowSchurNumber_Icc_eq_log_add_two (by decide)]
  decide

end ExactIntervals

end Nat
