module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Engel Commutators, Bounded $n$-Engel Groups, and Levi's $2$-Engel Theorem

For elements $x, y$ of a group $G$ and $n \in \mathbb{N}$, the left-normed Engel commutator
$[x, {}_n y] \in G$ is defined recursively by $[x, {}_0 y] = x$ and
$[x, {}_{n+1} y] = [[x, {}_n y], y]$. A group $G$ is an $n$-Engel group (`Group.IsBoundedEngel n G`)
if $[x, {}_n y] = 1$ for all $x, y \in G$, and an Engel group (`Group.IsEngel G`) if for every
$x, y \in G$ there exists $k \in \mathbb{N}$ with $[x, {}_k y] = 1$.

We prove homomorphism equivariance, subgroup/quotient/isomorphism/product permanence, upper and
lower central-series bridges, Levi's $2$-Engel nilpotency theorem ($\gamma_3(G) = \bot$,
$\mathrm{cl}(G) \le 3$, and $\mathrm{cl}(G) \le 2$ when $z \mapsto z^3$ is injective on $Z(G)$),
and sharpness witnesses on `TauCeti.HeisenbergGroup`, `Equiv.Perm (Fin 3)`, and `DihedralGroup 8`.

## Main declarations

* `engelCommutator`, `Group.IsBoundedEngel`, `Group.IsEngel`, `map_engelCommutator`,
  `Group.IsBoundedEngel.of_injective`, `Group.IsBoundedEngel.of_surjective`,
  `MulEquiv.isBoundedEngel_iff`, `Group.isBoundedEngel_prod_iff`,
  `Group.IsEngel.of_injective`, `Group.IsEngel.of_surjective`, `MulEquiv.isEngel_iff`,
  `Group.isEngel_prod_iff`.
* `engelCommutator_mem_upperCentralSeries`, `engelCommutator_mem_lowerCentralSeries`,
  `Group.isBoundedEngel_of_upperCentralSeries_eq_top`,
  `Group.isBoundedEngel_of_nilpotencyClass_le`, `Group.instIsEngelOfIsNilpotent`,
  `Group.isBoundedEngel_zero_iff`, `Group.isBoundedEngel_one_iff`.
* `Group.IsBoundedEngel.commute_commutatorElement_right`,
  `Group.IsBoundedEngel.commute_commutatorElement_left`,
  `Group.IsBoundedEngel.isMulCommutative_normalClosure_singleton`,
  `Group.IsBoundedEngel.commutatorElement_commutatorElement_rotate`,
  `Group.IsBoundedEngel.commutatorElement_commutatorElement_rotate_right`,
  `Group.IsBoundedEngel.commutatorElement_commutatorElement_pow_three`,
  `Group.IsBoundedEngel.commutatorElement_commutatorElement_mem_center`,
  `Group.IsBoundedEngel.lowerCentralSeries_three_eq_bot`,
  `Group.IsBoundedEngel.isNilpotent_of_two`, `Group.IsBoundedEngel.nilpotencyClass_le_three`,
  `Group.IsBoundedEngel.lowerCentralSeries_two_eq_bot_of_pow_three_injective`,
  `Group.IsBoundedEngel.nilpotencyClass_le_two_of_pow_three_injective`,
  `Group.IsBoundedEngel.nilpotencyClass_le_two_of_isMulTorsionFree`.
* `TauCeti.HeisenbergGroup.instIsBoundedEngelTwo`,
  `TauCeti.HeisenbergGroup.not_isBoundedEngel_one`,
  `TauCeti.HeisenbergGroup.instIsMulTorsionFreeInt`, `Equiv.Perm.not_isEngel_fin_three`,
  `DihedralGroup.instIsBoundedEngelThreeEight`, `DihedralGroup.not_isBoundedEngel_two_eight`.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Engel Commutators, Bounded $n$-Engel Groups, and Engel Groups -/

section EngelCommutator

variable {G : Type*} [Group G]

/-- The left-normed Engel commutator $[x, {}_n y] \in G$ of length $n \in \mathbb{N}$, defined
recursively by $[x, {}_0 y] = x$ and $[x, {}_{n+1} y] = [[x, {}_n y], y]$. -/
def engelCommutator (x y : G) : ℕ → G
  | 0 => x
  | n + 1 => ⁅engelCommutator x y n, y⁆

/-- Explicit recursion equation for `engelCommutator`. -/
theorem engelCommutator_def (x y : G) :
    ∀ n : ℕ, engelCommutator x y n = Nat.rec x (fun _ acc ↦ ⁅acc, y⁆) n
  | 0 => rfl
  | n + 1 => congrArg (⁅·, y⁆) (engelCommutator_def x y n)

/-- The length-$0$ left-normed Engel commutator $[x, {}_0 y]$ equals $x$. -/
@[simp, grind =]
theorem engelCommutator_zero (x y : G) : engelCommutator x y 0 = x := rfl

/-- Recursive step for left-normed Engel commutators: $[x, {}_{n+1} y] = [[x, {}_n y], y]$. -/
@[simp, grind =]
theorem engelCommutator_succ (x y : G) (n : ℕ) :
    engelCommutator x y (n + 1) = ⁅engelCommutator x y n, y⁆ := rfl

/-- Iterated Engel commutators with the identity on the left are trivial at every length $n$. -/
@[simp, grind =]
theorem engelCommutator_one_left (y : G) : ∀ n : ℕ, engelCommutator (1 : G) y n = 1
  | 0 => rfl
  | n + 1 => by rw [engelCommutator_succ, engelCommutator_one_left y n, commutatorElement_one_left]

/-- Iterated Engel commutators with the identity on the right vanish at every length $n \ne 0$. -/
theorem engelCommutator_one_right (x : G) {n : ℕ} (hn : n ≠ 0) :
    engelCommutator x (1 : G) n = 1 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ _ => simp only [engelCommutator_succ, commutatorElement_one_right]

/-- Addition law for left-normed Engel commutators: $[x, {}_{m+n} y] = [[x, {}_m y], {}_n y]$. -/
theorem engelCommutator_add (x y : G) (m : ℕ) :
    ∀ n : ℕ, engelCommutator x y (m + n) = engelCommutator (engelCommutator x y m) y n
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, engelCommutator_succ, engelCommutator_succ, engelCommutator_add x y m n]

end EngelCommutator

/-- Group homomorphisms preserve Engel commutators: $f([x, {}_n y]) = [f(x), {}_n f(y)]$. -/
@[simp]
theorem map_engelCommutator {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (x y : G) :
    ∀ n : ℕ, f (engelCommutator x y n) = engelCommutator (f x) (f y) n
  | 0 => rfl
  | n + 1 => by
    rw [engelCommutator_succ, map_commutatorElement, map_engelCommutator f x y n,
      engelCommutator_succ]

namespace Group

/-- A group $G$ is a bounded $n$-Engel group (`Group.IsBoundedEngel n G`) if $[x, {}_n y] = 1$ for
all $x, y \in G$. -/
class IsBoundedEngel (n : ℕ) (G : Type*) [Group G] : Prop where
  /-- Vanishing of all length-$n$ Engel commutators in $G$. -/
  engelCommutator_eq_one : ∀ x y : G, engelCommutator x y n = 1

/-- Definitional characterization of `Group.IsBoundedEngel n G`. -/
@[simp, grind =]
theorem isBoundedEngel_iff {n : ℕ} {G : Type*} [Group G] :
    IsBoundedEngel n G ↔ ∀ x y : G, engelCommutator x y n = 1 :=
  ⟨fun h ↦ h.engelCommutator_eq_one, fun h ↦ ⟨h⟩⟩

/-- Monotonicity of the $n$-Engel condition: if $m \le n$ and $G$ is $m$-Engel, then $G$ is
$n$-Engel. -/
theorem IsBoundedEngel.mono {m n : ℕ} {G : Type*} [Group G] (hmn : m ≤ n)
    (hG : IsBoundedEngel m G) : IsBoundedEngel n G where
  engelCommutator_eq_one x y := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [engelCommutator_add, hG.engelCommutator_eq_one, engelCommutator_one_left]

/-- A group $G$ is an Engel group (`Group.IsEngel G`) if for all $x, y \in G$ there exists
$k \in \mathbb{N}$ such that $[x, {}_k y] = 1$. -/
class IsEngel (G : Type*) [Group G] : Prop where
  /-- Pointwise eventual vanishing of left-normed Engel commutators. -/
  exists_engelCommutator_eq_one : ∀ x y : G, ∃ k : ℕ, engelCommutator x y k = 1

/-- Definitional characterization of `Group.IsEngel G`. -/
@[simp, grind =]
theorem isEngel_iff {G : Type*} [Group G] :
    IsEngel G ↔ ∀ x y : G, ∃ k : ℕ, engelCommutator x y k = 1 :=
  ⟨fun h ↦ h.exists_engelCommutator_eq_one, fun h ↦ ⟨h⟩⟩

/-- Every bounded $n$-Engel group is an Engel group. -/
theorem IsBoundedEngel.isEngel {n : ℕ} {G : Type*} [Group G] (hG : IsBoundedEngel n G) :
    IsEngel G where
  exists_engelCommutator_eq_one x y := ⟨n, hG.engelCommutator_eq_one x y⟩

/-! ### 2. Permanence of $n$-Engel and Engel Groups and Nilpotency Bridges -/

section HomPermanence

variable {n : ℕ} {G H F : Type*} [Group G] [Group H] [FunLike F G H] [MonoidHomClass F G H]

/-- Bounded $n$-Engel groups pull back along injective group homomorphisms. -/
theorem IsBoundedEngel.of_injective (hH : IsBoundedEngel n H) {f : F}
    (hf : Function.Injective f) : IsBoundedEngel n G where
  engelCommutator_eq_one x y := hf <| by
    rw [map_engelCommutator, map_one]
    exact hH.engelCommutator_eq_one (f x) (f y)

/-- Bounded $n$-Engel groups push forward along surjective group homomorphisms. -/
theorem IsBoundedEngel.of_surjective (hG : IsBoundedEngel n G) {f : F}
    (hf : Function.Surjective f) : IsBoundedEngel n H where
  engelCommutator_eq_one x y := by
    obtain ⟨x₀, rfl⟩ := hf x
    obtain ⟨y₀, rfl⟩ := hf y
    rw [← map_engelCommutator, hG.engelCommutator_eq_one, map_one]

/-- Engel groups pull back along injective group homomorphisms. -/
theorem IsEngel.of_injective (hH : IsEngel H) {f : F} (hf : Function.Injective f) :
    IsEngel G where
  exists_engelCommutator_eq_one x y := by
    obtain ⟨k, hk⟩ := hH.exists_engelCommutator_eq_one (f x) (f y)
    exact ⟨k, hf <| by rw [map_engelCommutator, map_one]; exact hk⟩

/-- Engel groups push forward along surjective group homomorphisms. -/
theorem IsEngel.of_surjective (hG : IsEngel G) {f : F} (hf : Function.Surjective f) :
    IsEngel H where
  exists_engelCommutator_eq_one x y := by
    obtain ⟨x₀, rfl⟩ := hf x
    obtain ⟨y₀, rfl⟩ := hf y
    obtain ⟨k, hk⟩ := hG.exists_engelCommutator_eq_one x₀ y₀
    exact ⟨k, by rw [← map_engelCommutator, hk, map_one]⟩

end HomPermanence
end Group

namespace MulEquiv

/-- Group isomorphisms preserve and reflect the $n$-Engel property. -/
theorem isBoundedEngel_iff {n : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsBoundedEngel n G ↔ Group.IsBoundedEngel n H :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_injective e.injective⟩

/-- Group isomorphisms preserve and reflect the Engel property. -/
theorem isEngel_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsEngel G ↔ Group.IsEngel H :=
  ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ h.of_injective e.injective⟩

end MulEquiv

namespace Subgroup

/-- Every subgroup $H \le G$ of an $n$-Engel group $G$ is $n$-Engel. -/
instance instIsBoundedEngel {n : ℕ} {G : Type*} [Group G] [hG : Group.IsBoundedEngel n G]
    (H : Subgroup G) : Group.IsBoundedEngel n H :=
  hG.of_injective (f := H.subtype) H.subtype_injective

/-- Every subgroup $H \le G$ of an Engel group $G$ is an Engel group. -/
instance instIsEngel {G : Type*} [Group G] [hG : Group.IsEngel G] (H : Subgroup G) :
    Group.IsEngel H :=
  hG.of_injective (f := H.subtype) H.subtype_injective

end Subgroup

namespace QuotientGroup

/-- Every quotient $G / N$ of an $n$-Engel group $G$ is $n$-Engel. -/
instance instIsBoundedEngel {n : ℕ} {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [hG : Group.IsBoundedEngel n G] : Group.IsBoundedEngel n (G ⧸ N) :=
  hG.of_surjective (f := QuotientGroup.mk' N) QuotientGroup.mk_surjective

/-- Every quotient $G / N$ of an Engel group $G$ is an Engel group. -/
instance instIsEngel {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [hG : Group.IsEngel G] :
    Group.IsEngel (G ⧸ N) :=
  hG.of_surjective (f := QuotientGroup.mk' N) QuotientGroup.mk_surjective

end QuotientGroup

/-- Left-normed Engel commutators in a binary direct product $G \times H$ are computed
coordinatewise. -/
@[simp]
theorem Prod.engelCommutator_mk {G H : Type*} [Group G] [Group H] (x₁ x₂ : G) (y₁ y₂ : H) :
    ∀ n : ℕ, engelCommutator (x₁, y₁) (x₂, y₂) n =
      (engelCommutator x₁ x₂ n, engelCommutator y₁ y₂ n)
  | 0 => rfl
  | n + 1 => by rw [engelCommutator_succ, Prod.engelCommutator_mk x₁ x₂ y₁ y₂ n]; rfl

/-- Left-normed Engel commutators in an indexed direct product $\prod_{i \in \iota} G_i$ are
computed coordinatewise. -/
@[simp]
theorem Pi.engelCommutator_apply {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (x y : ∀ i, G i) (i : ι) (n : ℕ) :
    engelCommutator x y n i = engelCommutator (x i) (y i) n :=
  map_engelCommutator (Pi.evalMonoidHom G i) x y n

namespace Group

section Products

variable {n : ℕ} {G H : Type*} [Group G] [Group H]

/-- The binary direct product $G \times H$ of two $n$-Engel groups is $n$-Engel. -/
instance instIsBoundedEngelProd [hG : IsBoundedEngel n G] [hH : IsBoundedEngel n H] :
    IsBoundedEngel n (G × H) where
  engelCommutator_eq_one x y := by
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    rw [Prod.engelCommutator_mk, hG.engelCommutator_eq_one, hH.engelCommutator_eq_one]; rfl

/-- A binary direct product $G \times H$ is $n$-Engel if and only if both factors are $n$-Engel. -/
theorem isBoundedEngel_prod_iff :
    IsBoundedEngel n (G × H) ↔ IsBoundedEngel n G ∧ IsBoundedEngel n H :=
  ⟨fun h ↦
    ⟨h.of_injective (f := MonoidHom.inl G H) (fun _ _ hxy ↦ congrArg Prod.fst hxy),
     h.of_injective (f := MonoidHom.inr G H) (fun _ _ hxy ↦ congrArg Prod.snd hxy)⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

/-- The binary direct product $G \times H$ of two Engel groups is an Engel group. -/
instance instIsEngelProd [hG : IsEngel G] [hH : IsEngel H] : IsEngel (G × H) where
  exists_engelCommutator_eq_one x y := by
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    obtain ⟨k₁, hk₁⟩ := hG.exists_engelCommutator_eq_one x₁ y₁
    obtain ⟨k₂, hk₂⟩ := hH.exists_engelCommutator_eq_one x₂ y₂
    refine ⟨max k₁ k₂, ?_⟩
    obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
    obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
    rw [Prod.engelCommutator_mk, hd₁, engelCommutator_add, hk₁, engelCommutator_one_left, ← hd₁,
      hd₂, engelCommutator_add, hk₂, engelCommutator_one_left]
    rfl

/-- A binary direct product $G \times H$ is an Engel group if and only if both factors are Engel. -/
theorem isEngel_prod_iff : IsEngel (G × H) ↔ IsEngel G ∧ IsEngel H :=
  ⟨fun h ↦
    ⟨h.of_injective (f := MonoidHom.inl G H) (fun _ _ hxy ↦ congrArg Prod.fst hxy),
     h.of_injective (f := MonoidHom.inr G H) (fun _ _ hxy ↦ congrArg Prod.snd hxy)⟩,
   fun ⟨_, _⟩ ↦ inferInstance⟩

end Products

/-- Indexed direct products $\prod_{i \in \iota} G_i$ of $n$-Engel groups are $n$-Engel. -/
instance instIsBoundedEngelPi {n : ℕ} {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [hG : ∀ i, IsBoundedEngel n (G i)] : IsBoundedEngel n (∀ i, G i) where
  engelCommutator_eq_one x y := funext fun i ↦ by
    rw [Pi.engelCommutator_apply, (hG i).engelCommutator_eq_one, Pi.one_apply]

/-- Finite indexed direct products $\prod_{i \in \iota} G_i$ of Engel groups are Engel groups. -/
instance instIsEngelPi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [Finite ι]
    [hG : ∀ i, IsEngel (G i)] : IsEngel (∀ i, G i) where
  exists_engelCommutator_eq_one x y := by
    classical
    cases nonempty_fintype ι
    choose k hk using fun i ↦ (hG i).exists_engelCommutator_eq_one (x i) (y i)
    refine ⟨Finset.univ.sup k, funext fun i ↦ ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ i))
    rw [Pi.engelCommutator_apply, hd, engelCommutator_add, hk i, engelCommutator_one_left,
      Pi.one_apply]
end Group

/-- If $x \in Z_{n+k}(G)$, then $[x, {}_k y] \in Z_n(G)$ for every $y \in G$. -/
theorem engelCommutator_mem_upperCentralSeries {G : Type*} [Group G] {n k : ℕ} {x : G} (y : G)
    (hx : x ∈ Subgroup.upperCentralSeries G (n + k)) :
    engelCommutator x y k ∈ Subgroup.upperCentralSeries G n := by
  induction k generalizing n with
  | zero => simpa only [Nat.add_zero, engelCommutator_zero] using hx
  | succ m ih =>
    have hx' : x ∈ Subgroup.upperCentralSeries G ((n + 1) + m) := by
      rwa [Nat.add_right_comm n 1 m, Nat.add_assoc]
    exact Subgroup.mem_upperCentralSeries_succ_iff.mp (ih hx') y

/-- Every length-$n$ Engel commutator $[x, {}_n y]$ belongs to $\gamma_n(G)$. -/
theorem engelCommutator_mem_lowerCentralSeries {G : Type*} [Group G] (x y : G) :
    ∀ n : ℕ, engelCommutator x y n ∈ (⊤ : Subgroup G).lowerCentralSeries n
  | 0 => Subgroup.mem_top x
  | n + 1 => Subgroup.commutator_mem_commutator (engelCommutator_mem_lowerCentralSeries x y n)
      (Subgroup.mem_top y)

namespace Group

section NilpotencyAndSmallN

variable {G : Type*} [Group G]

/-- If $Z_n(G) = \top$, then $G$ is $n$-Engel. -/
theorem isBoundedEngel_of_upperCentralSeries_eq_top {n : ℕ}
    (h : Subgroup.upperCentralSeries G n = ⊤) : IsBoundedEngel n G where
  engelCommutator_eq_one x y := by
    have hx : x ∈ Subgroup.upperCentralSeries G (0 + n) := by
      rw [Nat.zero_add, h]; exact Subgroup.mem_top x
    have hmem := engelCommutator_mem_upperCentralSeries y hx
    rwa [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hmem

/-- Every nilpotent group $G$ of nilpotency class at most $n$ is $n$-Engel. -/
theorem isBoundedEngel_of_nilpotencyClass_le [IsNilpotent G] {n : ℕ}
    (h : Group.nilpotencyClass G ≤ n) : IsBoundedEngel n G :=
  isBoundedEngel_of_upperCentralSeries_eq_top
    (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr h)

/-- Every nilpotent group is an Engel group. -/
instance instIsEngelOfIsNilpotent [IsNilpotent G] : IsEngel G :=
  (isBoundedEngel_of_nilpotencyClass_le le_rfl).isEngel

/-- A group $G$ is $0$-Engel if and only if $G$ is trivial (`Subsingleton G`). -/
theorem isBoundedEngel_zero_iff : IsBoundedEngel 0 G ↔ Subsingleton G := by
  rw [isBoundedEngel_iff]
  exact ⟨fun h ↦ Subsingleton.intro fun x y ↦ (h x 1).trans (h y 1).symm,
    fun h x _ ↦ @Subsingleton.elim _ h x 1⟩

/-- Every trivial group is $n$-Engel for every $n \in \mathbb{N}$. -/
instance instIsBoundedEngelOfSubsingleton (n : ℕ) [Subsingleton G] : IsBoundedEngel n G :=
  IsBoundedEngel.mono (Nat.zero_le n) (isBoundedEngel_zero_iff.mpr inferInstance)

/-- A group $G$ is $1$-Engel if and only if $G$ is commutative (`IsMulCommutative G`). -/
theorem isBoundedEngel_one_iff : IsBoundedEngel 1 G ↔ IsMulCommutative G := by
  simp only [isBoundedEngel_iff, engelCommutator_succ, engelCommutator_zero,
    commutatorElement_eq_one_iff_mul_comm]
  exact ⟨fun h ↦ ⟨⟨h⟩⟩, fun _ x y ↦ mul_comm' x y⟩

/-- Every commutative group is $1$-Engel. -/
instance instIsBoundedEngelOneOfIsMulCommutative [IsMulCommutative G] : IsBoundedEngel 1 G :=
  isBoundedEngel_one_iff.mpr inferInstance

end NilpotencyAndSmallN

/-! ### 3. Levi's $2$-Engel Theorem (1942) -/

namespace IsBoundedEngel

private lemma commutatorElement_mem_normalClosure_left {G : Type*} [Group G] {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a, g⁆ ∈ Subgroup.normalClosure ({x} : Set G) := by
  have hnorm : (Subgroup.normalClosure ({x} : Set G)).Normal := inferInstance
  simpa only [commutatorElement_def, mul_assoc] using
    mul_mem ha (hnorm.conj_mem a⁻¹ (inv_mem ha) g)

section Levi

variable {G : Type*} [Group G] [IsBoundedEngel 2 G]

/-- In a $2$-Engel group, every commutator $[x, y]$ commutes with its right entry $y$. -/
theorem commute_commutatorElement_right (x y : G) : Commute ⁅x, y⁆ y :=
  commutatorElement_eq_one_iff_commute.mp (IsBoundedEngel.engelCommutator_eq_one (n := 2) x y)

/-- In a $2$-Engel group, every commutator $[x, y]$ commutes with its left entry $x$. -/
theorem commute_commutatorElement_left (x y : G) : Commute ⁅x, y⁆ x := by
  rw [← commutatorElement_inv y x]
  exact (commute_commutatorElement_right y x).inv_left

/-- In a $2$-Engel group $G$, the normal closure $\langle x^G \rangle$ of every singleton
$\{x\} \subseteq G$ is commutative. -/
theorem isMulCommutative_normalClosure_singleton (x : G) :
    IsMulCommutative ↥(Subgroup.normalClosure ({x} : Set G)) := by
  refine Subgroup.isMulCommutative_closure fun a ha b hb _ ↦ ?_
  obtain ⟨u, hu, ⟨g, rfl⟩⟩ := by
    simpa only [Group.mem_conjugatesOfSet_iff, Set.mem_singleton_iff, isConj_iff] using ha
  obtain ⟨v, hv, ⟨h, rfl⟩⟩ := by
    simpa only [Group.mem_conjugatesOfSet_iff, Set.mem_singleton_iff, isConj_iff] using hb
  rw [hu, hv]
  have h1 : Commute x (g⁻¹ * h * x * (g⁻¹ * h)⁻¹) := by
    have hcomm := ((commute_commutatorElement_right (g⁻¹ * h) x).mul_left (Commute.refl x)).symm
    rwa [← conj_eq_commutatorElement_mul, MulAut.conj_apply] at hcomm
  simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc, mul_inv_cancel_left,
    mul_inv_rev, inv_inv, mul_inv_cancel, mul_one] using h1.map (MulAut.conj g).toMonoidHom

private lemma commute_of_mem_normalClosure_singleton {x a b : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G))
    (hb : b ∈ Subgroup.normalClosure ({x} : Set G)) : Commute a b := by
  have hcomm := isMulCommutative_normalClosure_singleton x
  exact congrArg Subtype.val
    (mul_comm' (⟨a, ha⟩ : ↥(Subgroup.normalClosure ({x} : Set G))) ⟨b, hb⟩)

private lemma commutatorElement_mul_left_of_mem_normalClosure {x a b : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G))
    (hb : b ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a * b, g⁆ = ⁅a, g⁆ * ⁅b, g⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    (commute_of_mem_normalClosure_singleton ha (commutatorElement_mem_normalClosure_left hb g)).eq,
    mul_inv_cancel_right]
  exact (commute_of_mem_normalClosure_singleton
    (commutatorElement_mem_normalClosure_left hb g)
    (commutatorElement_mem_normalClosure_left ha g)).eq

private lemma commutatorElement_inv_left_of_mem_normalClosure {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (g : G) :
    ⁅a⁻¹, g⁆ = ⁅a, g⁆⁻¹ := by
  apply mul_left_cancel (a := ⁅a, g⁆)
  rw [mul_inv_cancel, ← commutatorElement_mul_left_of_mem_normalClosure ha (inv_mem ha) g,
    mul_inv_cancel, commutatorElement_one_left]

private lemma commutatorElement_mul_right_of_mem_normalClosure {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅a, y * z⁆ = ⁅a, y⁆ * ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by
  have haz := commutatorElement_mem_normalClosure_left ha z
  have hconj : y * ⁅a, z⁆ * y⁻¹ = ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by
    calc y * ⁅a, z⁆ * y⁻¹
      _ = MulAut.conj y ⁅a, z⁆ := rfl
      _ = ⁅y, ⁅a, z⁆⁆ * ⁅a, z⁆ := conj_eq_commutatorElement_mul
      _ = ⁅⁅a, z⁆, y⁆⁻¹ * ⁅a, z⁆ := by rw [commutatorElement_inv]
      _ = ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ :=
        (commute_of_mem_normalClosure_singleton
          (inv_mem (commutatorElement_mem_normalClosure_left haz y)) haz).eq
  calc ⁅a, y * z⁆
    _ = ⁅a, y⁆ * (y * ⁅a, z⁆ * y⁻¹) := by
      simp only [commutatorElement_mul_right_eq_mul_conj, mul_assoc]
    _ = ⁅a, y⁆ * ⁅a, z⁆ * ⁅⁅a, z⁆, y⁆⁻¹ := by rw [hconj, ← mul_assoc]

private lemma engel2_expand {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅a, y⁆, z⁆ * ⁅⁅⁅a, y⁆, z⁆, y⁆⁻¹ * ⁅⁅a, z⁆, y⁆ *
      (⁅⁅⁅⁅a, z⁆, y⁆, z⁆, y⁆ * ⁅⁅⁅a, z⁆, y⁆, z⁆⁻¹) = 1 := by
  have hay := commutatorElement_mem_normalClosure_left ha y
  have haz := commutatorElement_mem_normalClosure_left ha z
  have hazy := commutatorElement_mem_normalClosure_left haz y
  have h1 : ⁅⁅a, y * z⁆, y * z⁆ = 1 := IsBoundedEngel.engelCommutator_eq_one (n := 2) a (y * z)
  rw [commutatorElement_mul_right_of_mem_normalClosure ha y z,
    commutatorElement_mul_left_of_mem_normalClosure (mul_mem hay haz) (inv_mem hazy) (y * z),
    commutatorElement_mul_left_of_mem_normalClosure hay haz (y * z),
    commutatorElement_inv_left_of_mem_normalClosure hazy (y * z),
    commutatorElement_mul_right_of_mem_normalClosure hay y z,
    commutatorElement_mul_right_of_mem_normalClosure haz y z,
    commutatorElement_mul_right_of_mem_normalClosure hazy y z] at h1
  have hyy : ∀ w : G, ⁅⁅w, y⁆, y⁆ = 1 := fun w ↦ IsBoundedEngel.engelCommutator_eq_one (n := 2) w y
  have hzz : ∀ w : G, ⁅⁅w, z⁆, z⁆ = 1 := fun w ↦ IsBoundedEngel.engelCommutator_eq_one (n := 2) w z
  simpa only [hyy, hzz, commutatorElement_one_left, inv_one, one_mul, mul_one,
    mul_inv_rev, inv_inv] using h1

private lemma commutatorElement_triple_sandwich {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅⁅a, y⁆, z⁆, y⁆ = 1 := by
  have hyy : ∀ w : G, ⁅⁅w, y⁆, y⁆ = 1 := fun w ↦ IsBoundedEngel.engelCommutator_eq_one (n := 2) w y
  have hzz : ∀ w : G, ⁅⁅w, z⁆, z⁆ = 1 := fun w ↦ IsBoundedEngel.engelCommutator_eq_one (n := 2) w z
  have h_apply_y : ∀ {b : G} (hb : b ∈ Subgroup.normalClosure ({x} : Set G)),
      ⁅⁅⁅b, y⁆, z⁆, y⁆ * ⁅⁅⁅⁅b, z⁆, y⁆, z⁆, y⁆⁻¹ = 1 := by
    intro b hb
    have hbyz := commutatorElement_mem_normalClosure_left
      (commutatorElement_mem_normalClosure_left hb y) z
    have hbzy := commutatorElement_mem_normalClosure_left
      (commutatorElement_mem_normalClosure_left hb z) y
    have hbyzy := commutatorElement_mem_normalClosure_left hbyz y
    have hbzyz := commutatorElement_mem_normalClosure_left hbzy z
    have hbzyzy := commutatorElement_mem_normalClosure_left hbzyz y
    have hexp := congrArg (fun u ↦ ⁅u, y⁆) (engel2_expand hb y z)
    rw [commutatorElement_one_left,
      commutatorElement_mul_left_of_mem_normalClosure
        (mul_mem (mul_mem hbyz (inv_mem hbyzy)) hbzy) (mul_mem hbzyzy (inv_mem hbzyz)) y,
      commutatorElement_mul_left_of_mem_normalClosure (mul_mem hbyz (inv_mem hbyzy)) hbzy y,
      commutatorElement_mul_left_of_mem_normalClosure hbyz (inv_mem hbyzy) y,
      commutatorElement_inv_left_of_mem_normalClosure hbyzy y,
      commutatorElement_mul_left_of_mem_normalClosure hbzyzy (inv_mem hbzyz) y,
      commutatorElement_inv_left_of_mem_normalClosure hbzyz y] at hexp
    simpa only [hyy, mul_one, one_mul, inv_one] using hexp
  have h4 := h_apply_y (commutatorElement_mem_normalClosure_left ha z)
  rw [hzz a, commutatorElement_one_left, commutatorElement_one_left, commutatorElement_one_left,
    inv_one, mul_one] at h4
  simpa only [h4, inv_one, mul_one] using h_apply_y ha

private lemma commutatorElement_anticomm_of_mem_normalClosure {x a : G}
    (ha : a ∈ Subgroup.normalClosure ({x} : Set G)) (y z : G) :
    ⁅⁅a, y⁆, z⁆ * ⁅⁅a, z⁆, y⁆ = 1 := by
  have hexp := engel2_expand ha y z
  rw [commutatorElement_triple_sandwich ha y z, commutatorElement_triple_sandwich ha z y,
    commutatorElement_one_left, inv_one, mul_one, mul_one, mul_one] at hexp
  exact hexp

/-- Cyclic invariance of triple commutators in a $2$-Engel group: $[[a, b], c] = [[b, c], a]$. -/
theorem commutatorElement_commutatorElement_rotate (a b c : G) :
    ⁅⁅a, b⁆, c⁆ = ⁅⁅b, c⁆, a⁆ := by
  have hrot : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ = ⁅⁅z, x⁆, y⁆ := fun x y z ↦ by
    have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton x)
    have hxz := commutatorElement_mem_normalClosure_left hx z
    rw [mul_eq_one_iff_eq_inv.mp (commutatorElement_anticomm_of_mem_normalClosure hx y z),
      ← commutatorElement_inv_left_of_mem_normalClosure hxz y, commutatorElement_inv]
  rw [hrot a b c, hrot c a b]

/-- Companion cyclic rotation of triple commutators in a $2$-Engel group:
$[[b, c], a] = [[c, a], b]$. -/
theorem commutatorElement_commutatorElement_rotate_right (a b c : G) :
    ⁅⁅b, c⁆, a⁆ = ⁅⁅c, a⁆, b⁆ :=
  commutatorElement_commutatorElement_rotate b c a

private lemma commutatorElement_quadruple_sq (x w z y : G) :
    ⁅⁅⁅x, w⁆, z⁆, y⁆ ^ 2 = 1 := by
  have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hxw := commutatorElement_mem_normalClosure_left hx w
  have hxwz := commutatorElement_mem_normalClosure_left hxw z
  have hxy := commutatorElement_mem_normalClosure_left hx y
  have hxz := commutatorElement_mem_normalClosure_left hx z
  have hxzy := commutatorElement_mem_normalClosure_left hxz y
  have hanti := commutatorElement_anticomm_of_mem_normalClosure hx (y * z) w
  rw [commutatorElement_mul_right_of_mem_normalClosure hx y z,
    commutatorElement_mul_left_of_mem_normalClosure (mul_mem hxy hxz) (inv_mem hxzy) w,
    commutatorElement_mul_left_of_mem_normalClosure hxy hxz w,
    commutatorElement_inv_left_of_mem_normalClosure hxzy w,
    commutatorElement_mul_right_of_mem_normalClosure hxw y z] at hanti
  have heq_quad : ⁅⁅⁅x, z⁆, y⁆, w⁆ = ⁅⁅⁅x, w⁆, z⁆, y⁆ := by
    rw [mul_eq_one_iff_eq_inv.mp (commutatorElement_anticomm_of_mem_normalClosure hxz y w),
      mul_eq_one_iff_eq_inv.mp (commutatorElement_anticomm_of_mem_normalClosure hx z w),
      commutatorElement_inv_left_of_mem_normalClosure hxwz y, inv_inv]
  rw [heq_quad] at hanti
  have hxzw := commutatorElement_mem_normalClosure_left hxz w
  have hxwy := commutatorElement_mem_normalClosure_left hxw y
  have hxwzy := commutatorElement_mem_normalClosure_left hxwz y
  have hcomm1 := (commute_of_mem_normalClosure_singleton hxzw hxwy).eq
  have hcomm2 := (commute_of_mem_normalClosure_singleton (inv_mem hxwzy) hxwy).eq
  have hcomm4 := (commute_of_mem_normalClosure_singleton (inv_mem hxwzy) hxwz).eq
  have hrearr : ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ *
      (⁅⁅x, w⁆, y⁆ * ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹) =
      (⁅⁅x, y⁆, w⁆ * ⁅⁅x, w⁆, y⁆) * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, z⁆) * (⁅⁅⁅x, w⁆, z⁆, y⁆ ^ 2)⁻¹ := by
    rw [sq, mul_inv_rev]
    calc ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ *
          (⁅⁅x, w⁆, y⁆ * ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹)
      _ = ⁅⁅x, y⁆, w⁆ * ⁅⁅x, z⁆, w⁆ * (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅x, w⁆, y⁆) *
          ⁅⁅x, w⁆, z⁆ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ := by simp only [mul_assoc]
      _ = ⁅⁅x, y⁆, w⁆ * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, y⁆) *
          (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅x, w⁆, z⁆) * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ := by
        rw [hcomm2]; simp only [mul_assoc]
      _ = (⁅⁅x, y⁆, w⁆ * ⁅⁅x, w⁆, y⁆) * (⁅⁅x, z⁆, w⁆ * ⁅⁅x, w⁆, z⁆) *
          (⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹ * ⁅⁅⁅x, w⁆, z⁆, y⁆⁻¹) := by
        rw [hcomm1, hcomm4]; simp only [mul_assoc]
  rwa [hrearr, commutatorElement_anticomm_of_mem_normalClosure hx y w,
    commutatorElement_anticomm_of_mem_normalClosure hx z w, one_mul, one_mul, inv_eq_one] at hanti

/-- In a $2$-Engel group, every triple commutator has cube equal to $1$: $[[a, b], c]^3 = 1$. -/
theorem commutatorElement_commutatorElement_pow_three (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ^ 3 = 1 := by
  have hterm : ∀ x y z : G, x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹ = ⁅⁅x, y⁆, z⁆⁻¹ := fun x y z ↦ by
    have hx : x ∈ Subgroup.normalClosure ({x} : Set G) :=
      Subgroup.subset_normalClosure (Set.mem_singleton x)
    have hxy := commutatorElement_mem_normalClosure_left hx y
    rw [commutatorElement_inv_left_of_mem_normalClosure hx y,
      commutatorElement_inv_left_of_mem_normalClosure hxy z,
      (commute_of_mem_normalClosure_singleton hx
        (inv_mem (commutatorElement_mem_normalClosure_left hxy z))).eq,
      mul_inv_cancel_right]
  have hhw' :
      (a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹) * (c * ⁅⁅c⁻¹, a⁆, b⁆ * c⁻¹) *
        (b * ⁅⁅b⁻¹, c⁆, a⁆ * b⁻¹) = 1 := by
    simpa only [mul_assoc] using conj_commutatorElement_left_commutatorElement_mul a b c
  rw [hterm a b c, hterm c a b, hterm b c a] at hhw'
  have hbc := (commutatorElement_commutatorElement_rotate a b c).symm
  have hca : ⁅⁅c, a⁆, b⁆ = ⁅⁅a, b⁆, c⁆ := by
    rw [← commutatorElement_commutatorElement_rotate b c a, hbc]
  rw [hca, hbc] at hhw'
  refine inv_eq_one.mp ?_
  rw [pow_three, mul_inv_rev, mul_inv_rev]
  exact hhw'

/-- In a $2$-Engel group, every triple commutator $[[a, b], c]$ lies in the center $Z(G)$. -/
theorem commutatorElement_commutatorElement_mem_center (a b c : G) :
    ⁅⁅a, b⁆, c⁆ ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro d
  suffices h : ⁅⁅⁅a, b⁆, c⁆, d⁆ = 1 from (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have h2 := commutatorElement_quadruple_sq a b c d
  have h3 := commutatorElement_commutatorElement_pow_three ⁅a, b⁆ c d
  calc ⁅⁅⁅a, b⁆, c⁆, d⁆
    _ = ⁅⁅⁅a, b⁆, c⁆, d⁆ ^ (1 + 2) * (⁅⁅⁅a, b⁆, c⁆, d⁆ ^ 2)⁻¹ := by
      rw [pow_add, pow_one, mul_inv_cancel_right]
    _ = 1 := by rw [h3, h2, inv_one, mul_one]

/-- **Levi's $2$-Engel theorem (lower central series form)**: $\gamma_3(G) = \bot$ in any $2$-Engel
group $G$. -/
theorem lowerCentralSeries_three_eq_bot : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
  refine Subgroup.lowerCentralSeries_succ_eq_bot _ ?_
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
    _root_.commutator_def, Subgroup.commutator_le]
  rintro x hx y -
  refine Subgroup.closure_induction (fun _ ⟨a, _, b, _, h⟩ ↦
      h ▸ commutatorElement_commutatorElement_mem_center a b y)
    (by rw [commutatorElement_one_left]; exact one_mem _)
    (fun u v _ _ ihu ihv ↦ ?_) (fun u _ ihu ↦ ?_) hx
  · rw [commutatorElement_mul_left_eq_conj_mul, Subgroup.mem_center_iff.mp ihv u,
      mul_inv_cancel_right]
    exact mul_mem ihv ihu
  · have hcent : ⁅u, y⁆⁻¹ ∈ Subgroup.center G := inv_mem ihu
    rw [commutatorElement_inv_left, ← commutatorElement_inv u y,
      Subgroup.mem_center_iff.mp hcent u⁻¹, inv_mul_cancel_right]
    exact hcent

/-- **Levi's $2$-Engel theorem**: every $2$-Engel group is nilpotent. -/
theorem isNilpotent_of_two : IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, lowerCentralSeries_three_eq_bot⟩

/-- **Levi's $2$-Engel theorem (class bound)**: every $2$-Engel group has nilpotency class at most
$3$. -/
theorem nilpotencyClass_le_three : Group.nilpotencyClass G ≤ 3 := by
  have hnil := isNilpotent_of_two (G := G)
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp lowerCentralSeries_three_eq_bot

/-- If $G$ is $2$-Engel and $z \mapsto z^3$ is injective on $Z(G)$, then $\gamma_2(G) = \bot$. -/
theorem lowerCentralSeries_two_eq_bot_of_pow_three_injective
    (h3 : Function.Injective fun z : ↥(Subgroup.center G) ↦ z ^ 3) :
    (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
  refine Subgroup.lowerCentralSeries_succ_eq_bot _ ?_
  rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
  rintro a - b -
  rw [Subgroup.mem_center_iff]
  intro y
  have hz : (⟨⁅⁅a, b⁆, y⁆, commutatorElement_commutatorElement_mem_center a b y⟩ :
      ↥(Subgroup.center G)) ^ 3 = 1 :=
    Subtype.ext (commutatorElement_commutatorElement_pow_three a b y)
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (congrArg Subtype.val (h3 (hz.trans (one_pow 3).symm)))).symm

/-- **Levi's $2$-Engel $3$-torsion-free refinement**: if $G$ is $2$-Engel and $z \mapsto z^3$ is
injective on $Z(G)$, then $G$ has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two_of_pow_three_injective
    (h3 : Function.Injective fun z : ↥(Subgroup.center G) ↦ z ^ 3) :
    Group.nilpotencyClass G ≤ 2 := by
  have hnil := isNilpotent_of_two (G := G)
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (lowerCentralSeries_two_eq_bot_of_pow_three_injective h3)

/-- Every torsion-free $2$-Engel group has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two_of_isMulTorsionFree [IsMulTorsionFree G] :
    Group.nilpotencyClass G ≤ 2 := by
  refine nilpotencyClass_le_two_of_pow_three_injective fun u v huv ↦ Subtype.ext ?_
  have hcomm : Commute (u : G) (v : G) := Subgroup.mem_center_iff.mp v.property u
  exact hcomm.eq_of_pow_eq_pow (by decide : 3 ≠ 0) (congrArg Subtype.val huv)

end Levi
end IsBoundedEngel
end Group

/-! ### 4. Domain-Authentic Positive and Negative Witnesses -/

namespace TauCeti.HeisenbergGroup

/-- For any ring $R$, `TauCeti.HeisenbergGroup R` is $2$-Engel: every commutator lies on the
central $z$-axis. -/
instance instIsBoundedEngelTwo {R : Type*} [Ring R] :
    Group.IsBoundedEngel 2 (TauCeti.HeisenbergGroup R) where
  engelCommutator_eq_one a b := by
    rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero]
    exact commutatorElement_eq_one_of_mem_zAxis (commutatorElement_mem_zAxis a b) b

/-- Over any nontrivial ring $R$ (in particular $\mathbb{Z}$), `TauCeti.HeisenbergGroup R` is not
$1$-Engel. -/
theorem not_isBoundedEngel_one {R : Type*} [Ring R] [Nontrivial R] :
    ¬ Group.IsBoundedEngel 1 (TauCeti.HeisenbergGroup R) := by
  intro h
  have h1 := h.engelCommutator_eq_one ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  rw [engelCommutator_succ, engelCommutator_zero, commutatorElement_eq] at h1
  have hz := congrArg TauCeti.HeisenbergGroup.z h1
  simp only [mul_one, mul_zero, sub_zero, one_z] at hz
  exact one_ne_zero hz

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is torsion-free, witnessing
`Group.IsBoundedEngel.nilpotencyClass_le_two_of_isMulTorsionFree` on a non-commutative group. -/
instance instIsMulTorsionFreeInt : IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) where
  eq_of_pow_eq_pow_of_commute n hn a b hab heq := by
    have hpow : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, heq, inv_pow, mul_inv_cancel]
    rw [pow_eq] at hpow
    have hx := congrArg TauCeti.HeisenbergGroup.x hpow
    have hy := congrArg TauCeti.HeisenbergGroup.y hpow
    have hz := congrArg TauCeti.HeisenbergGroup.z hpow
    simp only [Int.nsmul_eq_mul, one_x, one_y, one_z] at hx hy hz
    have hnc : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hax : (a * b⁻¹).x = 0 := (mul_eq_zero.mp hx).resolve_left hnc
    have hay : (a * b⁻¹).y = 0 := (mul_eq_zero.mp hy).resolve_left hnc
    rw [hax, zero_mul, mul_zero, add_zero] at hz
    have haz : (a * b⁻¹).z = 0 := (mul_eq_zero.mp hz).resolve_left hnc
    have h1 : a * b⁻¹ = 1 := by ext <;> assumption
    exact mul_inv_eq_one.mp h1

end TauCeti.HeisenbergGroup

namespace Equiv.Perm

private lemma engelCommutator_finRotate_swap_ne_one :
    ∀ k : ℕ, engelCommutator (finRotate 3) (Equiv.swap (0 : Fin 3) 1) k ≠ 1
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have h2 : engelCommutator (finRotate 3) (Equiv.swap (0 : Fin 3) 1) 2 = finRotate 3 := by
      decide
    rw [Nat.add_comm k 2, engelCommutator_add, h2]
    exact engelCommutator_finRotate_swap_ne_one k

/-- Negative witness: $\mathfrak{S}_3$ (`Equiv.Perm (Fin 3)`) is not an Engel group. -/
theorem not_isEngel_fin_three : ¬ Group.IsEngel (Equiv.Perm (Fin 3)) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_engelCommutator_eq_one (finRotate 3) (Equiv.swap 0 1)
  exact engelCommutator_finRotate_swap_ne_one k hk

end Equiv.Perm

namespace DihedralGroup

/-- The dihedral group `DihedralGroup 8` of order $16$ is $3$-Engel. -/
instance instIsBoundedEngelThreeEight : Group.IsBoundedEngel 3 (DihedralGroup 8) where
  engelCommutator_eq_one := by decide

/-- Negative witness for $n = 2$: `DihedralGroup 8` is $3$-Engel (hence Engel) but not $2$-Engel. -/
theorem not_isBoundedEngel_two_eight : ¬ Group.IsBoundedEngel 2 (DihedralGroup 8) := by
  intro h
  have h1 := h.engelCommutator_eq_one (r 1) (sr 0)
  revert h1
  decide

end DihedralGroup

end
