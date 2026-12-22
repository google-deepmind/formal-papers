module

public import PaperLib.Algebra.PseudoMVAlgebra.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Linearly Ordered Pseudo MV-Chains, Divisibility, and Unique Extraction of Roots

This module develops linearly ordered pseudo MV-algebras (`PseudoMVAlgebra.IsPseudoMVChain`),
strict monotonicity of partial addition and partial scalar multiples, triviality of the Boolean
skeleton of any chain, and the theory of $n$-divisibility (`PseudoMVAlgebra.IsNDivisible`),
divisibility (`PseudoMVAlgebra.IsDivisible`), and unique extraction of roots
(`PseudoMVAlgebra.HasUniqueRoots`) in pseudo MV-algebras.

## Main declarations

- `PseudoMVAlgebra.IsPseudoMVChain`, `PseudoMVAlgebra.IsPseudoMVChain.toLinearOrder`: linearly
  ordered pseudo MV-algebras, triviality of their Boolean skeleton
  (`PseudoMVAlgebra.IsPseudoMVChain.eq_zero_or_eq_one_of_isBooleanElement`), and strict
  monotonicity of partial addition (`PseudoMVAlgebra.partialAdd_strictMono_left`,
  `PseudoMVAlgebra.partialAdd_strictMono_right`, `PseudoMVAlgebra.partialNSMul_strictMono`).
- `PseudoMVAlgebra.IsNDivisible`, `PseudoMVAlgebra.IsDivisible`,
  `PseudoMVAlgebra.HasUniqueRoots`: $n$-divisibility, divisibility, and unique extraction of roots
  on pseudo MV-algebras, including:
  - unique extraction of roots on every linearly ordered pseudo MV-chain
    (`PseudoMVAlgebra.IsPseudoMVChain.hasUniqueRoots`),
  - preservation under isomorphisms and arbitrary products
    (`PseudoMVAlgebra.HasUniqueRoots.prod`, `PseudoMVAlgebra.HasUniqueRoots.pi`,
    `PseudoMVAlgebra.IsNDivisible.prod`, `PseudoMVAlgebra.IsNDivisible.pi`,
    `PseudoMVAlgebra.IsDivisible.prod`, `PseudoMVAlgebra.IsDivisible.pi`),
  - criteria on unit-interval pseudo MV-algebras $\Gamma(G, u)$
    (`UnitIntervalPseudoMV.isNDivisible_iff_forall_icc`,
    `UnitIntervalPseudoMV.hasUniqueRoots_of_nsmul_right_injective`), and
  - nontrivial positive and negative witnesses (`isDivisible_unitIntervalPseudoMV_real`,
    `hasUniqueRoots_unitIntervalPseudoMV_real`, `not_isNDivisible_two_threeChain`,
    `UnitIntervalPseudoMV.exists_nontrivial_not_hasUniqueRoots`,
    `UnitIntervalPseudoMV.exists_distinct_partialTwoNSMul_eq_one`, and
    `exists_nontrivial_not_hasUniqueRoots`).

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section PseudoMVChains

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

variable (M) in
/-- A pseudo MV-algebra `M` is a *pseudo MV-chain* (or *linearly ordered*) if `M` is nontrivial
(`(1 : M) ≠ 0`) and its natural order is total (`∀ x y : M, x ≤ y ∨ y ≤ x`). -/
def IsPseudoMVChain : Prop :=
  (1 : M) ≠ 0 ∧ ∀ x y : M, x ≤ y ∨ y ≤ x

/-- Definitional `@[simp, grind =]` characterization of `IsPseudoMVChain`. -/
@[simp, grind =]
theorem isPseudoMVChain_iff :
    IsPseudoMVChain M ↔ (1 : M) ≠ 0 ∧ ∀ x y : M, x ≤ y ∨ y ≤ x := Iff.rfl

/-- Equivalently, `IsPseudoMVChain M` holds iff `M` is `Nontrivial` and `≤` is total. -/
theorem isPseudoMVChain_iff_nontrivial_and_le_total :
    IsPseudoMVChain M ↔ Nontrivial M ∧ ∀ x y : M, x ≤ y ∨ y ≤ x := by
  rw [isPseudoMVChain_iff, ← not_subsingleton_iff_nontrivial, subsingleton_iff_one_eq_zero]

/-- In any pseudo MV-chain, `(1 : M) ≠ 0`. -/
theorem IsPseudoMVChain.one_ne_zero (h : IsPseudoMVChain M) : (1 : M) ≠ 0 := h.1

/-- Every pseudo MV-chain is nontrivial. -/
theorem IsPseudoMVChain.nontrivial (h : IsPseudoMVChain M) : Nontrivial M :=
  ((isPseudoMVChain_iff_nontrivial_and_le_total (M := M)).mp h).1

/-- Totality of `≤` in any pseudo MV-chain. -/
theorem IsPseudoMVChain.le_total (h : IsPseudoMVChain M) (x y : M) : x ≤ y ∨ y ≤ x := h.2 x y

/-- Positive witness: `PseudoMVAlgebra.ThreeChain` is a nontrivial pseudo MV-chain. -/
theorem isPseudoMVChain_threeChain : IsPseudoMVChain ThreeChain :=
  ⟨nofun, ThreeChain.le_total⟩

/-- Negative witness: `PseudoMVAlgebra.ThreeChain × PseudoMVAlgebra.ThreeChain` is a nontrivial
pseudo MV-algebra that is NOT a chain. -/
theorem not_isPseudoMVChain_prod_threeChain :
    ¬ IsPseudoMVChain (ThreeChain × ThreeChain) := by
  rw [isPseudoMVChain_iff]
  push Not
  intro _
  refine ⟨(ThreeChain.one, ThreeChain.zero), (ThreeChain.zero, ThreeChain.one), ?_, ?_⟩
  · intro h
    have h1 : ThreeChain.one ≤ ThreeChain.zero := h.1
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one] at h1
    exact absurd h1 (by decide)
  · intro h
    have h2 : ThreeChain.one ≤ ThreeChain.zero := h.2
    rw [PseudoMVAlgebra.le_iff_pNegL_add_eq_one] at h2
    exact absurd h2 (by decide)

/-- Noncomputable `LinearOrder M` upgrade of a `PseudoMVAlgebra M` satisfying `IsPseudoMVChain M`,
sharing the underlying `Lattice M` definitionally (`rfl`). -/
@[instance_reducible]
noncomputable def IsPseudoMVChain.toLinearOrder (hchain : IsPseudoMVChain M) :
    LinearOrder M :=
  @Lattice.toLinearOrder M inferInstance (Classical.decEq M) (Classical.decRel _)
    (Classical.decRel _) ⟨hchain.le_total⟩

/-- In any pseudo MV-chain, the only Boolean elements are `0` and `1`
($\mathcal{B}(M) = \{0, 1\}$). -/
theorem IsPseudoMVChain.eq_zero_or_eq_one_of_isBooleanElement
    (hchain : IsPseudoMVChain M) {e : M} (he : IsBooleanElement e) :
    e = 0 ∨ e = 1 := by
  have hinf : e ⊓ pNegL e = 0 := (isBooleanElement_iff_inf_pNegL_eq_zero e).mp he
  rcases hchain.le_total e (pNegL e) with h | h
  · left
    rwa [inf_eq_left.mpr h] at hinf
  · right
    rw [inf_eq_right.mpr h, pNegL_eq_zero_iff] at hinf
    exact hinf

/-- Downward closure of `IsPartialAddDefined` in the right summand. -/
theorem IsPartialAddDefined.mono_right {x y z : M} (hxy : x ≤ y)
    (hzy : IsPartialAddDefined z y) : IsPartialAddDefined z x := by
  rw [isPartialAddDefined_iff_le_pNegR] at hzy ⊢
  exact hxy.trans hzy

/-- Downward closure of `IsPartialAddDefined` in the left summand. -/
theorem IsPartialAddDefined.mono_left {x y z : M} (hxy : x ≤ y)
    (hyz : IsPartialAddDefined y z) : IsPartialAddDefined x z := by
  rw [isPartialAddDefined_iff_le_pNegL] at hyz ⊢
  exact hxy.trans hyz

/-- Strict left monotonicity of partial addition: if `x < y` and `IsPartialAddDefined z y`, then
`z + x < z + y`. -/
theorem partialAdd_strictMono_left {x y z : M} (hxy : x < y)
    (hzy : IsPartialAddDefined z y) : z + x < z + y := by
  refine lt_of_le_of_ne (add_mono le_rfl hxy.le) fun heq ↦ ?_
  exact hxy.ne (partialAdd_left_cancel (hzy.mono_right hxy.le) hzy heq)

/-- Strict right monotonicity of partial addition: if `x < y` and `IsPartialAddDefined y z`, then
`x + z < y + z`. -/
theorem partialAdd_strictMono_right {x y z : M} (hxy : x < y)
    (hyz : IsPartialAddDefined y z) : x + z < y + z := by
  refine lt_of_le_of_ne (add_mono hxy.le le_rfl) fun heq ↦ ?_
  exact hxy.ne (partialAdd_right_cancel (hyz.mono_left hxy.le) hyz heq)

/-- Monotonicity of `n`-fold truncated scalar multiplication `n • ·`. -/
theorem nsmul_mono {x y : M} (hxy : x ≤ y) : ∀ n : ℕ, n • x ≤ n • y
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact add_mono (nsmul_mono hxy n) hxy

/-- Downward closure of `IsPartialNSMulDefined` in the element argument. -/
theorem IsPartialNSMulDefined.mono {n : ℕ} {x y : M} (hxy : x ≤ y)
    (hy : IsPartialNSMulDefined n y) : IsPartialNSMulDefined n x := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [isPartialNSMulDefined_succ] at hy ⊢
    exact ⟨ih hy.1, (hy.2.mono_left (nsmul_mono hxy n)).mono_right hxy⟩

/-- Strict monotonicity of partial `n`-fold scalar multiples (`n ≥ 1`): if `x < y` and
`IsPartialNSMulDefined n y`, then `n • x < n • y`. -/
theorem partialNSMul_strictMono {n : ℕ} (hn : 1 ≤ n) {x y : M} (hxy : x < y)
    (hy : IsPartialNSMulDefined n y) : n • x < n • y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm 1 m] at hy ⊢
  induction m with
  | zero => simpa [one_nsmul] using hxy
  | succ k ih =>
    rw [isPartialNSMulDefined_succ] at hy
    have hlt := ih hy.1
    have hstep1 := partialAdd_strictMono_right hlt hy.2
    have hstep2 := partialAdd_strictMono_left hxy (hy.2.mono_left hlt.le)
    rw [succ_nsmul x (k + 1), succ_nsmul y (k + 1)]
    exact hstep2.trans hstep1

end PseudoMVAlgebra

end PseudoMVChains

section DivisibilityDefinitions

namespace PseudoMVAlgebra

/-- A pseudo MV-algebra `M` is *$n$-divisible* (`IsNDivisible n M`) if for every `x : M` there
exists `y : M` such that the partial multiple `n y` is defined and equals `x`. -/
def IsNDivisible (n : ℕ) (M : Type*) [PseudoMVAlgebra M] : Prop :=
  ∀ x : M, ∃ y : M, IsPartialNSMulDefined n y ∧ n • y = x

/-- A pseudo MV-algebra `M` is *divisible* (`IsDivisible M`) if it is $n$-divisible for every
integer $n \ge 1$. -/
def IsDivisible (M : Type*) [PseudoMVAlgebra M] : Prop :=
  ∀ n : ℕ, 1 ≤ n → IsNDivisible n M

/-- A pseudo MV-algebra `M` has *unique extraction of roots* (`HasUniqueRoots M`) if whenever
$n \ge 1$ and the partial multiples $n x$ and $n y$ are both defined and equal, $x = y$. -/
def HasUniqueRoots (M : Type*) [PseudoMVAlgebra M] : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃x y : M⦄,
    IsPartialNSMulDefined n x → IsPartialNSMulDefined n y → n • x = n • y → x = y

end PseudoMVAlgebra

end DivisibilityDefinitions

section DivisibilityBasic

variable {M : Type*} [PseudoMVAlgebra M]

namespace PseudoMVAlgebra

/-- Definitional `@[simp, grind =]` characterization of `IsNDivisible`. -/
@[simp, grind =]
theorem isNDivisible_iff (n : ℕ) :
    IsNDivisible n M ↔ ∀ x : M, ∃ y : M, IsPartialNSMulDefined n y ∧ n • y = x := Iff.rfl

/-- Definitional `@[simp, grind =]` characterization of `IsDivisible`. -/
@[simp, grind =]
theorem isDivisible_iff :
    IsDivisible M ↔ ∀ n : ℕ, 1 ≤ n → IsNDivisible n M := Iff.rfl

/-- Every pseudo MV-algebra is `1`-divisible (`1 • x = x`). -/
theorem isNDivisible_one : IsNDivisible 1 M :=
  fun x ↦ ⟨x, isPartialNSMulDefined_one x, one_nsmul x⟩

/-- `0`-divisibility holds if and only if `M` is trivial (`Subsingleton M`). -/
theorem isNDivisible_zero_iff_subsingleton : IsNDivisible 0 M ↔ Subsingleton M := by
  rw [isNDivisible_iff]
  refine ⟨fun h ↦ ?_, fun h x ↦ ⟨0, trivial, by simp [Subsingleton.elim x 0]⟩⟩
  obtain ⟨y, _, hy⟩ := h 1
  rw [zero_nsmul] at hy
  exact subsingleton_iff_one_eq_zero.mpr hy.symm

/-- Definitional `@[simp, grind =]` characterization of `HasUniqueRoots`. -/
@[simp, grind =]
theorem hasUniqueRoots_iff :
    HasUniqueRoots M ↔ ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃x y : M⦄,
      IsPartialNSMulDefined n x → IsPartialNSMulDefined n y → n • x = n • y → x = y := Iff.rfl

/-- Every linearly ordered pseudo MV-chain has unique extraction of roots. -/
theorem IsPseudoMVChain.hasUniqueRoots (hchain : IsPseudoMVChain M) : HasUniqueRoots M := by
  let _ : LinearOrder M := hchain.toLinearOrder
  intro n hn x y hx hy heq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd heq (partialNSMul_strictMono hn hlt hy).ne
  · rfl
  · exact absurd heq.symm (partialNSMul_strictMono hn hgt hx).ne

end PseudoMVAlgebra

export PseudoMVAlgebra (IsPseudoMVChain IsNDivisible IsDivisible HasUniqueRoots)

end DivisibilityBasic

section DivisibilityEquivAndProd

variable {M N : Type*} [PseudoMVAlgebra M] [PseudoMVAlgebra N]

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsPseudoMVChain`. -/
theorem PseudoMVEquiv.isPseudoMVChain_iff (e : PseudoMVEquiv M N) :
    IsPseudoMVChain M ↔ IsPseudoMVChain N := by
  rw [PseudoMVAlgebra.isPseudoMVChain_iff, PseudoMVAlgebra.isPseudoMVChain_iff]
  refine ⟨fun ⟨h1, ht⟩ ↦ ⟨?_, fun x y ↦ ?_⟩, fun ⟨h1, ht⟩ ↦ ⟨?_, fun x y ↦ ?_⟩⟩
  · intro hc
    exact h1 (EquivLike.injective e ((map_one e).trans (hc.trans (map_zero e).symm)))
  · rcases ht (e.symm x) (e.symm y) with h | h
    · left; simpa using e.map_le_map_iff.mpr h
    · right; simpa using e.map_le_map_iff.mpr h
  · intro hc
    exact h1 (EquivLike.injective e.symm
      ((map_one e.symm).trans (hc.trans (map_zero e.symm).symm)))
  · rcases ht (e x) (e y) with h | h
    · left; exact e.map_le_map_iff.mp h
    · right; exact e.map_le_map_iff.mp h

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsNDivisible n`. -/
theorem PseudoMVEquiv.isNDivisible_iff (e : PseudoMVEquiv M N) (n : ℕ) :
    IsNDivisible n M ↔ IsNDivisible n N := by
  rw [PseudoMVAlgebra.isNDivisible_iff, PseudoMVAlgebra.isNDivisible_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨z, hzdef, hzeq⟩ := h (e.symm y)
    refine ⟨e z, hzdef.map e, ?_⟩
    rw [← map_nsmul, hzeq, e.apply_symm_apply]
  · obtain ⟨z, hzdef, hzeq⟩ := h (e x)
    refine ⟨e.symm z, hzdef.map e.symm, ?_⟩
    rw [← map_nsmul, hzeq, e.symm_apply_apply]

/-- Pseudo MV-algebra isomorphisms preserve and reflect `IsDivisible`. -/
theorem PseudoMVEquiv.isDivisible_iff (e : PseudoMVEquiv M N) :
    IsDivisible M ↔ IsDivisible N := by
  rw [PseudoMVAlgebra.isDivisible_iff, PseudoMVAlgebra.isDivisible_iff]
  exact forall_congr' fun n ↦ imp_congr_right fun _ ↦ e.isNDivisible_iff n

/-- Pseudo MV-algebra isomorphisms preserve and reflect `HasUniqueRoots`. -/
theorem PseudoMVEquiv.hasUniqueRoots_iff (e : PseudoMVEquiv M N) :
    HasUniqueRoots M ↔ HasUniqueRoots N := by
  rw [PseudoMVAlgebra.hasUniqueRoots_iff, PseudoMVAlgebra.hasUniqueRoots_iff]
  refine ⟨fun h n hn x y hx hy heq ↦ ?_, fun h n hn x y hx hy heq ↦ EquivLike.injective e ?_⟩
  · have hsym := h hn (hx.map e.symm) (hy.map e.symm) (by rw [← map_nsmul, ← map_nsmul, heq])
    simpa using congr_arg e hsym
  · exact h hn (hx.map e) (hy.map e) (by rw [← map_nsmul, ← map_nsmul, heq])

/-- Binary product of $n$-divisible pseudo MV-algebras is $n$-divisible. -/
theorem PseudoMVAlgebra.IsNDivisible.prod {n : ℕ} (hM : IsNDivisible n M)
    (hN : IsNDivisible n N) : IsNDivisible n (M × N) := by
  intro p
  obtain ⟨x, hxdef, hxeq⟩ := hM p.1
  obtain ⟨y, hydef, hyeq⟩ := hN p.2
  exact ⟨(x, y), (Prod.isPartialNSMulDefined_prod_iff n (x, y)).mpr ⟨hxdef, hydef⟩,
    Prod.ext hxeq hyeq⟩

/-- Binary product of divisible pseudo MV-algebras is divisible. -/
theorem PseudoMVAlgebra.IsDivisible.prod (hM : IsDivisible M) (hN : IsDivisible N) :
    IsDivisible (M × N) :=
  fun _ hn ↦ (hM _ hn).prod (hN _ hn)

/-- Binary product of pseudo MV-algebras with unique roots has unique roots. -/
theorem PseudoMVAlgebra.HasUniqueRoots.prod (hM : HasUniqueRoots M) (hN : HasUniqueRoots N) :
    HasUniqueRoots (M × N) := by
  intro n hn p q hp hq heq
  rw [Prod.isPartialNSMulDefined_prod_iff] at hp hq
  exact Prod.ext
    (hM hn hp.1 hq.1 (congr_arg Prod.fst heq))
    (hN hn hp.2 hq.2 (congr_arg Prod.snd heq))

end DivisibilityEquivAndProd

section DivisibilityPi

variable {ι : Type*} {X : ι → Type*} [∀ i : ι, PseudoMVAlgebra (X i)]

/-- Dependent product of $n$-divisible pseudo MV-algebras is $n$-divisible. -/
theorem PseudoMVAlgebra.IsNDivisible.pi {n : ℕ} (h : ∀ i : ι, IsNDivisible n (X i)) :
    IsNDivisible n (∀ i : ι, X i) := by
  intro f
  choose g hgdef hgeq using fun i ↦ h i (f i)
  exact ⟨g, (Pi.isPartialNSMulDefined_pi_iff n g).mpr hgdef, funext hgeq⟩

/-- Dependent product of divisible pseudo MV-algebras is divisible. -/
theorem PseudoMVAlgebra.IsDivisible.pi (h : ∀ i : ι, IsDivisible (X i)) :
    IsDivisible (∀ i : ι, X i) :=
  fun _ hn ↦ PseudoMVAlgebra.IsNDivisible.pi fun i ↦ h i _ hn

/-- Dependent product of pseudo MV-algebras with unique roots has unique roots. -/
theorem PseudoMVAlgebra.HasUniqueRoots.pi (h : ∀ i : ι, HasUniqueRoots (X i)) :
    HasUniqueRoots (∀ i : ι, X i) := by
  intro n hn f g hf hg heq
  rw [Pi.isPartialNSMulDefined_pi_iff] at hf hg
  exact funext fun i ↦ h i hn (hf i) (hg i) (congr_fun heq i)

end DivisibilityPi

section DivisibilityUnitInterval

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- In $\Gamma(G, u)$, the partial `n`-fold scalar multiple `n x` is defined for any `n : ℕ` if
and only if `n • x.val ≤ u` in `G`. -/
@[simp, grind =]
theorem isPartialNSMulDefined_iff_nsmul_le :
    ∀ (n : ℕ) (x : UnitIntervalPseudoMV G u),
      IsPartialNSMulDefined n x ↔ n • x.val ≤ u
  | 0, _ => by simp [(Fact.out : 0 ≤ u)]
  | n + 1, x => isPartialNSMulDefined_succ_iff_nsmul_le n x

/-- When `IsPartialNSMulDefined n x` holds in $\Gamma(G, u)$, `(n • x).val = n • x.val`. -/
theorem val_nsmul_eq_of_isPartialNSMulDefined {n : ℕ} {x : UnitIntervalPseudoMV G u}
    (h : IsPartialNSMulDefined n x) : (n • x).val = n • x.val := by
  rw [val_nsmul]
  exact inf_eq_left.mpr ((isPartialNSMulDefined_iff_nsmul_le n x).mp h)

end UnitIntervalPseudoMV

end DivisibilityUnitInterval

section OrderedAddGroupNonnegRoot

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]

namespace UnitIntervalPseudoMV

/-- In any additive $\ell$-group `G`, `n • y ≥ 0` (`n ≥ 1`) implies `y ≥ 0` via the standard
$\ell$-group identity $k \cdot (y \sqcap 0) = \bigsqcap_{i=0}^k i y$. -/
theorem nonneg_of_nsmul_nonneg {n : ℕ} (hn : 1 ≤ n) {y : G} (hy : 0 ≤ n • y) : 0 ≤ y := by
  have hne (m : ℕ) : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hident : ∀ k : ℕ, k • (y ⊓ 0) = (Finset.range (k + 1)).inf' (hne k) (fun i ↦ i • y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, ih]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · calc
            (Finset.range (k + 1)).inf' (hne k) (fun i ↦ i • y) + (y ⊓ 0)
              ≤ 0 • y + 0 := add_le_add
                (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))) inf_le_right
            _ = 0 • y := by simp
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hjpos)
          have hi : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
          calc
            (Finset.range (k + 1)).inf' (hne k) (fun m ↦ m • y) + (y ⊓ 0)
              ≤ i • y + y := add_le_add (Finset.inf'_le _ hi) inf_le_left
            _ = (i + 1) • y := (succ_nsmul y i).symm
      · have hle1 : (Finset.range (k + 1 + 1)).inf' (hne (k + 1)) (fun i ↦ i • y) ≤
            (Finset.range (k + 1)).inf' (hne k) (fun i ↦ i • y) + 0 := by
          rw [add_zero]
          refine Finset.le_inf' _ _ fun i hi ↦ Finset.inf'_le _ ?_
          rw [Finset.mem_range] at hi ⊢
          omega
        have hle2 : (Finset.range (k + 1 + 1)).inf' (hne (k + 1)) (fun i ↦ i • y) ≤
            (Finset.range (k + 1)).inf' (hne k) (fun i ↦ i • y) + y := by
          rw [← sub_le_iff_le_add]
          refine Finset.le_inf' _ _ fun i hi ↦ ?_
          rw [sub_le_iff_le_add, ← succ_nsmul]
          refine Finset.inf'_le _ ?_
          rw [Finset.mem_range] at hi ⊢
          omega
        rw [add_inf]
        exact le_inf hle2 hle1
  have hstep : n • (y ⊓ 0) = (n - 1) • (y ⊓ 0) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 k, Nat.add_sub_cancel, hident (k + 1), hident k]
    apply le_antisymm (Finset.le_inf' _ _ fun i hi ↦ Finset.inf'_le _
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))
    refine Finset.le_inf' _ _ fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact Finset.inf'_le _ (Finset.mem_range.mpr hlt)
    · have h0 : (Finset.range (k + 1)).inf' (hne k) (fun j ↦ j • y) ≤ (0 : ℕ) • y :=
        Finset.inf'_le (fun j ↦ j • y) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
      exact h0.trans (by simpa [Nat.add_comm] using hy)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel, succ_nsmul] at hstep
  have hzero : y ⊓ 0 = 0 := add_left_cancel (hstep.trans (add_zero _).symm)
  exact inf_eq_right.mp hzero

end UnitIntervalPseudoMV

end OrderedAddGroupNonnegRoot

section DivisibilityUnitIntervalCriteria

namespace UnitIntervalPseudoMV

variable {G : Type*} [AddGroup G] [Lattice G] [AddLeftMono G] [AddRightMono G]
  {u : G} [Fact (0 ≤ u)]

/-- $\Gamma(G, u)$ is $n$-divisible (`n ≥ 1`) if and only if every element of $[0, u]$ is
$n$-divisible in `G`. -/
theorem isNDivisible_iff_forall_icc {n : ℕ} (hn : 1 ≤ n) :
    IsNDivisible n (UnitIntervalPseudoMV G u) ↔
      ∀ x : G, 0 ≤ x → x ≤ u → ∃ y : G, n • y = x := by
  rw [PseudoMVAlgebra.isNDivisible_iff]
  refine ⟨fun h x hx0 hxu ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨y, hydef, hyeq⟩ := h ⟨x, hx0, hxu⟩
    exact ⟨y.val, (val_nsmul_eq_of_isPartialNSMulDefined hydef).symm.trans (congr_arg val hyeq)⟩
  · obtain ⟨y, hy⟩ := h x.val x.val_nonneg x.val_le_unit
    have hy0 : 0 ≤ y := nonneg_of_nsmul_nonneg hn (hy.symm ▸ x.val_nonneg)
    have hyu : y ≤ u := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      calc
        y = 1 • y + 0 := by rw [one_nsmul, add_zero]
        _ ≤ 1 • y + k • y := add_le_add le_rfl (nsmul_nonneg hy0 k)
        _ = (1 + k) • y := (add_nsmul y 1 k).symm
        _ ≤ u := hy.symm ▸ x.val_le_unit
    have hdef : IsPartialNSMulDefined n (⟨y, hy0, hyu⟩ : UnitIntervalPseudoMV G u) := by
      rw [isPartialNSMulDefined_iff_nsmul_le]
      exact hy.symm ▸ x.val_le_unit
    exact ⟨⟨y, hy0, hyu⟩, hdef, ext ((val_nsmul_eq_of_isPartialNSMulDefined hdef).trans hy)⟩

/-- Whenever `n • ·` (`n ≥ 1`) is injective on `G` (for instance on any representable $\ell$-group),
$\Gamma(G, u)$ has unique extraction of roots. -/
theorem hasUniqueRoots_of_nsmul_right_injective
    (hinj : ∀ ⦃n : ℕ⦄, 1 ≤ n → Function.Injective fun g : G ↦ n • g) :
    HasUniqueRoots (UnitIntervalPseudoMV G u) := by
  intro n hn x y hx hy heq
  apply ext
  refine hinj hn ?_
  dsimp only
  rw [← val_nsmul_eq_of_isPartialNSMulDefined hx,
    ← val_nsmul_eq_of_isPartialNSMulDefined hy, heq]

end UnitIntervalPseudoMV

end DivisibilityUnitIntervalCriteria

section DivisibilityWitnesses

/-- Instance `Fact (0 ≤ (1 : ℝ))` for the standard real unit interval $[0, 1]$. -/
local instance instFactZeroLeOneReal : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩

namespace UnitIntervalPseudoMV

/-- `UnitIntervalPseudoMV ℝ (1 : ℝ)` is nontrivial (`0 ≠ 1`). -/
instance instNontrivialUnitIntervalPseudoMVReal :
    Nontrivial (UnitIntervalPseudoMV ℝ (1 : ℝ)) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hv := congr_arg UnitIntervalPseudoMV.val h
  simp only [UnitIntervalPseudoMV.val_zero, UnitIntervalPseudoMV.val_one] at hv
  exact zero_ne_one hv

end UnitIntervalPseudoMV

/-- Positive witness: `UnitIntervalPseudoMV ℝ (1 : ℝ)` is a nontrivial divisible pseudo
MV-algebra. -/
theorem isDivisible_unitIntervalPseudoMV_real :
    IsDivisible (UnitIntervalPseudoMV ℝ (1 : ℝ)) := by
  intro n hn
  rw [UnitIntervalPseudoMV.isNDivisible_iff_forall_icc hn]
  intro x _ _
  refine ⟨x / (n : ℝ), ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nsmul_eq_mul, mul_div_cancel₀ _ hn0]

/-- Positive witness: `UnitIntervalPseudoMV ℝ (1 : ℝ)` has unique extraction of roots. -/
theorem hasUniqueRoots_unitIntervalPseudoMV_real :
    HasUniqueRoots (UnitIntervalPseudoMV ℝ (1 : ℝ)) := by
  refine UnitIntervalPseudoMV.hasUniqueRoots_of_nsmul_right_injective fun n hn a b hab ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [nsmul_eq_mul] at hab
  exact mul_left_cancel₀ hn0 hab

/-- Negative witness: `PseudoMVAlgebra.ThreeChain` is a nontrivial pseudo MV-algebra that is NOT
`2`-divisible. -/
theorem not_isNDivisible_two_threeChain : ¬ IsNDivisible 2 PseudoMVAlgebra.ThreeChain := by
  rw [PseudoMVAlgebra.isNDivisible_iff]
  push Not
  refine ⟨PseudoMVAlgebra.ThreeChain.half, fun y hydef ↦ ?_⟩
  cases y with
  | zero =>
    change 2 • (0 : PseudoMVAlgebra.ThreeChain) ≠ PseudoMVAlgebra.ThreeChain.half
    rw [nsmul_zero]
    exact nofun
  | half =>
    rw [two_nsmul, PseudoMVAlgebra.ThreeChain.half_add_half]
    exact nofun
  | one =>
    exfalso
    rw [PseudoMVAlgebra.isPartialNSMulDefined_two,
      PseudoMVAlgebra.isPartialAddDefined_iff] at hydef
    exact absurd hydef (by decide)

/-- Negative witness: `PseudoMVAlgebra.ThreeChain` is NOT divisible. -/
theorem not_isDivisible_threeChain : ¬ IsDivisible PseudoMVAlgebra.ThreeChain :=
  fun h ↦ not_isNDivisible_two_threeChain (h 2 (by omega))

/-- Parity-wreath $\ell$-group $(\mathbb{Z} \times \mathbb{Z}) \rtimes \mathbb{Z}$ with
lexicographic-over-componentwise order (`k > 0 ∨ (k = 0 ∧ a ≥ 0 ∧ b ≥ 0)`), providing a
non-representable $\ell$-group in which `(0, 1, 1) ≠ (1, 0, 1)` have equal doubles `(1, 1, 2)`. -/
private structure WreathZ : Type where
  a : ℤ
  b : ℤ
  k : ℤ

namespace WreathZ

@[ext]
private lemma ext {p q : WreathZ} (ha : p.a = q.a) (hb : p.b = q.b) (hk : p.k = q.k) : p = q := by
  cases p; cases q; subst ha hb hk; rfl

private def swapA (k a b : ℤ) : ℤ := if k % 2 = 0 then a else b

private def swapB (k a b : ℤ) : ℤ := if k % 2 = 0 then b else a

private def zeroOp : WreathZ := ⟨0, 0, 0⟩

private def addOp (p q : WreathZ) : WreathZ :=
  ⟨p.a + swapA p.k q.a q.b, p.b + swapB p.k q.a q.b, p.k + q.k⟩

private def negOp (p : WreathZ) : WreathZ :=
  ⟨swapA (-p.k) (-p.a) (-p.b), swapB (-p.k) (-p.a) (-p.b), -p.k⟩

private instance : Zero WreathZ := ⟨zeroOp⟩

private instance : Add WreathZ := ⟨addOp⟩

private instance : Neg WreathZ := ⟨negOp⟩

private instance : AddGroup WreathZ where
  zero := zeroOp
  add := addOp
  neg := negOp
  add_assoc p q r := by
    have hswap (k₁ k₂ x₁ y₁ x₂ y₂ : ℤ) :
        swapA k₁ x₁ y₁ + swapA (k₁ + k₂) x₂ y₂ =
          swapA k₁ (x₁ + swapA k₂ x₂ y₂) (y₁ + swapB k₂ x₂ y₂) := by
      dsimp only [swapA, swapB]
      rcases Int.emod_two_eq_zero_or_one k₁ with h1 | h1 <;>
        rcases Int.emod_two_eq_zero_or_one k₂ with h2 | h2 <;>
        (have h12 : (k₁ + k₂) % 2 = (if k₁ % 2 = k₂ % 2 then 0 else 1) := by omega;
         simp [h1, h2, h12])
    have hBA (k x y : ℤ) : swapB k x y = swapA k y x := rfl
    ext
    · exact (add_assoc _ _ _).trans (congr_arg (p.a + ·) (hswap p.k q.k q.a q.b r.a r.b))
    · change (p.b + swapB p.k q.a q.b) + swapB (p.k + q.k) r.a r.b =
        p.b + swapB p.k (q.a + swapA q.k r.a r.b) (q.b + swapB q.k r.a r.b)
      simp only [hBA]
      exact (add_assoc _ _ _).trans (congr_arg (p.b + ·) (hswap p.k q.k q.b q.a r.b r.a))
    · exact add_assoc p.k q.k r.k
  zero_add p := by
    ext <;> [exact zero_add p.a; exact zero_add p.b; exact zero_add p.k]
  add_zero p := by
    ext
    · change p.a + swapA p.k 0 0 = p.a
      simp [swapA]
    · change p.b + swapB p.k 0 0 = p.b
      simp [swapB]
    · exact add_zero p.k
  neg_add_cancel p := by
    ext
    · change swapA (-p.k) (-p.a) (-p.b) + swapA (-p.k) p.a p.b = 0
      dsimp only [swapA]
      split_ifs <;> ring
    · change swapB (-p.k) (-p.a) (-p.b) + swapB (-p.k) p.a p.b = 0
      dsimp only [swapB]
      split_ifs <;> ring
    · exact neg_add_cancel p.k
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private def leOp (p q : WreathZ) : Prop :=
  p.k < q.k ∨ (p.k = q.k ∧ p.a ≤ q.a ∧ p.b ≤ q.b)

private def supOp (p q : WreathZ) : WreathZ :=
  if p.k < q.k then q
  else if q.k < p.k then p
  else ⟨p.a ⊔ q.a, p.b ⊔ q.b, p.k⟩

private def infOp (p q : WreathZ) : WreathZ :=
  if p.k < q.k then p
  else if q.k < p.k then q
  else ⟨p.a ⊓ q.a, p.b ⊓ q.b, p.k⟩

private instance : Lattice WreathZ where
  le := leOp
  le_refl p := Or.inr ⟨rfl, le_rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with h1 | ⟨h1, ha1, hb1⟩ <;> rcases hqr with h2 | ⟨h2, ha2, hb2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1.symm ▸ h2)
    · exact Or.inr ⟨h1.trans h2, ha1.trans ha2, hb1.trans hb2⟩
  le_antisymm p q hpq hqp := by
    rcases hpq with h1 | ⟨h1, ha1, hb1⟩ <;> rcases hqp with h2 | ⟨h2, ha2, hb2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by omega)
    · exact absurd h2 (by omega)
    · exact ext (le_antisymm ha1 ha2) (le_antisymm hb1 hb2) h1
  sup := supOp
  le_sup_left p q := by
    dsimp only [leOp, supOp]
    split_ifs with h1 h2
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, le_rfl, le_rfl⟩
    · exact Or.inr ⟨rfl, le_sup_left, le_sup_left⟩
  le_sup_right p q := by
    dsimp only [leOp, supOp]
    split_ifs with h1 h2
    · exact Or.inr ⟨rfl, le_rfl, le_rfl⟩
    · exact Or.inl h2
    · exact Or.inr ⟨by change q.k = p.k; omega, le_sup_right, le_sup_right⟩
  sup_le p q r hpr hqr := by
    dsimp only [leOp, supOp] at hpr hqr ⊢
    split_ifs with h1 h2
    · exact hqr
    · exact hpr
    · rcases hpr with hr1 | ⟨hr1, har1, hbr1⟩
      · exact Or.inl hr1
      · rcases hqr with hr2 | ⟨_, har2, hbr2⟩
        · exact absurd hr2 (by omega)
        · exact Or.inr ⟨hr1, sup_le har1 har2, sup_le hbr1 hbr2⟩
  inf := infOp
  inf_le_left p q := by
    dsimp only [leOp, infOp]
    split_ifs with h1 h2
    · exact Or.inr ⟨rfl, le_rfl, le_rfl⟩
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, inf_le_left, inf_le_left⟩
  inf_le_right p q := by
    dsimp only [leOp, infOp]
    split_ifs with h1 h2
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, le_rfl, le_rfl⟩
    · exact Or.inr ⟨by change p.k = q.k; omega, inf_le_right, inf_le_right⟩
  le_inf p q r hrp hrq := by
    dsimp only [leOp, infOp] at hrp hrq ⊢
    split_ifs with h1 h2
    · exact hrp
    · exact hrq
    · rcases hrp with hr1 | ⟨hr1, har1, hbr1⟩
      · exact Or.inl hr1
      · rcases hrq with hr2 | ⟨_, har2, hbr2⟩
        · exact absurd hr2 (by omega)
        · exact Or.inr ⟨hr1, le_inf har1 har2, le_inf hbr1 hbr2⟩

private instance : AddLeftMono WreathZ where
  elim p q r hqr := by
    rcases hqr with hk | ⟨hk, ha, hb⟩
    · exact Or.inl (by change p.k + q.k < p.k + r.k; omega)
    · refine Or.inr ⟨by change p.k + q.k = p.k + r.k; omega, ?_, ?_⟩
      · change p.a + swapA p.k q.a q.b ≤ p.a + swapA p.k r.a r.b
        dsimp only [swapA]; split_ifs <;> omega
      · change p.b + swapB p.k q.a q.b ≤ p.b + swapB p.k r.a r.b
        dsimp only [swapB]; split_ifs <;> omega

private instance : AddRightMono WreathZ where
  elim p q r hqr := by
    rcases hqr with hk | ⟨hk, ha, hb⟩
    · exact Or.inl (by change q.k + p.k < r.k + p.k; omega)
    · refine Or.inr ⟨by change q.k + p.k = r.k + p.k; omega, ?_, ?_⟩
      · change q.a + swapA q.k p.a p.b ≤ r.a + swapA r.k p.a p.b
        rw [hk]; omega
      · change q.b + swapB q.k p.a p.b ≤ r.b + swapB r.k p.a p.b
        rw [hk]; omega

private def u : WreathZ := ⟨1, 1, 2⟩

private instance instFactZeroLeU : Fact ((0 : WreathZ) ≤ u) :=
  ⟨Or.inl (by change (0 : ℤ) < 2; omega)⟩

private instance instNontrivialGamma : Nontrivial (UnitIntervalPseudoMV WreathZ u) := by
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have hk : (0 : UnitIntervalPseudoMV WreathZ u).val.k =
      (1 : UnitIntervalPseudoMV WreathZ u).val.k := congr_arg (fun z ↦ z.val.k) h
  exact absurd hk (by change (0 : ℤ) ≠ 2; omega)

private theorem not_hasUniqueRoots_gamma :
    ¬ HasUniqueRoots (UnitIntervalPseudoMV WreathZ u) := by
  rw [PseudoMVAlgebra.hasUniqueRoots_iff]
  push Not
  let x : UnitIntervalPseudoMV WreathZ u :=
    ⟨⟨0, 1, 1⟩, Or.inl (by change (0 : ℤ) < 1; omega), Or.inl (by change (1 : ℤ) < 2; omega)⟩
  let y : UnitIntervalPseudoMV WreathZ u :=
    ⟨⟨1, 0, 1⟩, Or.inl (by change (0 : ℤ) < 1; omega), Or.inl (by change (1 : ℤ) < 2; omega)⟩
  have hx2 : (2 : ℕ) • x.val = u := by
    rw [two_nsmul]
    ext <;> decide
  have hy2 : (2 : ℕ) • y.val = u := by
    rw [two_nsmul]
    ext <;> decide
  have hxdef : IsPartialNSMulDefined 2 x := by
    rw [UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le, hx2]
  have hydef : IsPartialNSMulDefined 2 y := by
    rw [UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le, hy2]
  refine ⟨2, by omega, x, y, hxdef, hydef, ?_, ?_⟩
  · apply UnitIntervalPseudoMV.ext
    rw [UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hxdef,
      UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined hydef, hx2, hy2]
  · intro hxy
    have ha : x.val.a = y.val.a := congr_arg (fun z ↦ z.val.a) hxy
    exact absurd ha (by decide)

private def rootX : UnitIntervalPseudoMV WreathZ u :=
  ⟨⟨0, 1, 1⟩, Or.inl (by change (0 : ℤ) < 1; omega), Or.inl (by change (1 : ℤ) < 2; omega)⟩

private def rootY : UnitIntervalPseudoMV WreathZ u :=
  ⟨⟨1, 0, 1⟩, Or.inl (by change (0 : ℤ) < 1; omega), Or.inl (by change (1 : ℤ) < 2; omega)⟩

private lemma two_nsmul_rootX_val : (2 : ℕ) • rootX.val = u := by
  rw [two_nsmul]; ext <;> decide

private lemma two_nsmul_rootY_val : (2 : ℕ) • rootY.val = u := by
  rw [two_nsmul]; ext <;> decide

private lemma isPartialNSMulDefined_two_rootX : IsPartialNSMulDefined 2 rootX := by
  rw [UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le, two_nsmul_rootX_val]

private lemma isPartialNSMulDefined_two_rootY : IsPartialNSMulDefined 2 rootY := by
  rw [UnitIntervalPseudoMV.isPartialNSMulDefined_iff_nsmul_le, two_nsmul_rootY_val]

private lemma two_nsmul_rootX_eq_one : (2 : ℕ) • rootX = 1 := by
  apply UnitIntervalPseudoMV.ext
  rw [UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined isPartialNSMulDefined_two_rootX,
    two_nsmul_rootX_val, UnitIntervalPseudoMV.val_one]

private lemma two_nsmul_rootY_eq_one : (2 : ℕ) • rootY = 1 := by
  apply UnitIntervalPseudoMV.ext
  rw [UnitIntervalPseudoMV.val_nsmul_eq_of_isPartialNSMulDefined isPartialNSMulDefined_two_rootY,
    two_nsmul_rootY_val, UnitIntervalPseudoMV.val_one]

private lemma rootX_ne_rootY : rootX ≠ rootY := by
  intro hxy
  have ha : rootX.val.a = rootY.val.a := congr_arg (fun z ↦ z.val.a) hxy
  exact absurd ha (by decide)

end WreathZ

/-- Unit-interval negative witness: there exists a lattice-ordered group $G$ and a nonnegative
element $u \in G$ such that the nontrivial unit-interval pseudo MV-algebra $\Gamma(G, u)$ fails
unique extraction of roots. -/
theorem UnitIntervalPseudoMV.exists_nontrivial_not_hasUniqueRoots :
    ∃ (G : Type) (_ : AddGroup G) (_ : Lattice G) (_ : AddLeftMono G) (_ : AddRightMono G)
      (u : G) (_ : Fact (0 ≤ u)) (_ : Nontrivial (UnitIntervalPseudoMV G u)),
      ¬ HasUniqueRoots (UnitIntervalPseudoMV G u) :=
  ⟨WreathZ, inferInstance, inferInstance, inferInstance, inferInstance, WreathZ.u, inferInstance,
    inferInstance, WreathZ.not_hasUniqueRoots_gamma⟩

/-- Explicit root-collision witness in a nontrivial unit-interval pseudo MV-algebra $\Gamma(G, u)$:
there exist an additive $\ell$-group $G$, $u \ge 0$, and distinct elements $x \ne y$ in
$\Gamma(G, u)$ with defined partial doubles satisfying $2 x = 1$ and $2 y = 1$. -/
theorem UnitIntervalPseudoMV.exists_distinct_partialTwoNSMul_eq_one :
    ∃ (G : Type) (_ : AddGroup G) (_ : Lattice G) (_ : AddLeftMono G) (_ : AddRightMono G)
      (u : G) (_ : Fact (0 ≤ u)) (_ : Nontrivial (UnitIntervalPseudoMV G u))
      (x y : UnitIntervalPseudoMV G u) (_ : IsPartialNSMulDefined 2 x)
      (_ : IsPartialNSMulDefined 2 y) (_ : 2 • x = 1) (_ : 2 • y = 1), x ≠ y :=
  ⟨WreathZ, inferInstance, inferInstance, inferInstance, inferInstance, WreathZ.u, inferInstance,
    inferInstance, WreathZ.rootX, WreathZ.rootY, WreathZ.isPartialNSMulDefined_two_rootX,
    WreathZ.isPartialNSMulDefined_two_rootY, WreathZ.two_nsmul_rootX_eq_one,
    WreathZ.two_nsmul_rootY_eq_one, WreathZ.rootX_ne_rootY⟩

/-- Negative witness: there exists a nontrivial pseudo MV-algebra `M` failing unique extraction of
roots. -/
theorem exists_nontrivial_not_hasUniqueRoots :
    ∃ (M : Type) (_ : PseudoMVAlgebra M) (_ : Nontrivial M), ¬ HasUniqueRoots M :=
  ⟨UnitIntervalPseudoMV WreathZ WreathZ.u, inferInstance, inferInstance,
    WreathZ.not_hasUniqueRoots_gamma⟩

end DivisibilityWitnesses
