module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Zero-Sum-Free Sequences and Davenport's Constant of Finite Abelian Groups

Foundational theory of zero-sum-free finite sequences in additive commutative monoids,
one-product-free finite sequences in multiplicative commutative monoids, and Davenport's constant
$D(G)$ of finite abelian groups, including the prefix-sum pigeonhole bound, cyclic evaluations,
homomorphism monotonicity, short-exact subgroup--quotient extension inequalities, and finite
product bounds.

## Main declarations

* **Zero-sum-free and one-product-free sequences**:
  `AddCommMonoid.IsZeroSumFree`, `AddCommMonoid.isZeroSumFree_zero`,
  `AddCommMonoid.isZeroSumFree_one_iff`, `AddCommMonoid.IsZeroSumFree.ne_zero`,
  `AddCommMonoid.IsZeroSumFree.comp_injective`, `AddCommMonoid.IsZeroSumFree.of_map`,
  `AddCommMonoid.IsZeroSumFree.map_of_injective`, `AddEquiv.isZeroSumFree_comp_iff`,
  `AddCommMonoid.isZeroSumFree_const_one_zmod`, `AddCommMonoid.isZeroSumFree_fin_three_zmod_four`,
  `AddCommMonoid.not_isZeroSumFree_fin_four_zmod_four`, `CommMonoid.IsOneProdFree`,
  `CommMonoid.isZeroSumFree_ofMul_comp_iff`, `CommMonoid.isOneProdFree_ofAdd_comp_iff`,
  `MulEquiv.isOneProdFree_comp_iff`.
* **Pigeonhole bound, Davenport's constant, and cyclic evaluation**:
  `AddCommGroup.not_isZeroSumFree_of_card_le`, `AddCommGroup.davenportConstant`,
  `AddCommGroup.davenportConstant_pos`, `AddCommGroup.one_le_davenportConstant`,
  `AddCommGroup.not_isZeroSumFree_of_davenportConstant_le`,
  `AddCommGroup.exists_isZeroSumFree_of_lt_davenportConstant`,
  `AddCommGroup.exists_isZeroSumFree_davenportConstant_sub_one`,
  `AddCommGroup.davenportConstant_le_iff`, `AddCommGroup.lt_davenportConstant_iff`,
  `AddCommGroup.davenportConstant_eq_iff`, `AddCommGroup.davenportConstant_le_card`,
  `AddCommGroup.davenportConstant_eq_one_iff`,
  `AddCommGroup.davenportConstant_eq_one_iff_card_eq_one`,
  `AddCommGroup.davenportConstant_congr`, `AddCommGroup.davenportConstant_zmod`,
  `IsAddCyclic.davenportConstant_eq_card`.
* **Monotonicity, short-exact extensions, Product & `Pi` bounds, and `CommGroup` API**:
  `AddCommGroup.davenportConstant_le_of_injective`, `AddCommGroup.davenportConstant_addSubgroup_le`,
  `AddCommGroup.davenportConstant_le_of_surjective`, `AddCommGroup.davenportConstant_quotient_le`,
  `AddCommGroup.add_davenportConstant_le_succ`, `AddCommGroup.add_davenportConstant_sub_one_le`,
  `AddCommGroup.davenportConstant_le_mul_quotient`,
  `AddCommGroup.add_davenportConstant_sub_one_le_prod`,
  `AddCommGroup.davenportConstant_prod_le_mul`,
  `AddCommGroup.one_add_sum_davenportConstant_sub_one_le_pi`,
  `AddCommGroup.davenportConstant_pi_le_prod`,
  `AddCommGroup.one_add_sum_sub_one_le_davenportConstant_pi_zmod`,
  `CommGroup.davenportConstant`, `IsCyclic.davenportConstant_eq_card`,
  `CommGroup.add_davenportConstant_sub_one_le`, `CommGroup.davenportConstant_le_mul_quotient`.
-/

public section

/-! ### 1. Zero-sum-free and one-product-free finite sequences -/

namespace AddCommMonoid

section Basic

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A finite sequence $g : \mathrm{Fin}\,n \to M$ in an additive commutative monoid $M$ is
*zero-sum-free* if every nonempty subset $S \subseteq \mathrm{Fin}\,n$ satisfies
$\sum_{i \in S} g_i \neq 0$. -/
def IsZeroSumFree {n : ℕ} (g : Fin n → M) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, g i ≠ 0

/-- Definitional equality for `AddCommMonoid.IsZeroSumFree`. -/
theorem isZeroSumFree_def {n : ℕ} (g : Fin n → M) :
    IsZeroSumFree g = ∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, g i ≠ 0 := by rfl

/-- Equivalence characterization of `AddCommMonoid.IsZeroSumFree`. -/
@[grind =]
theorem isZeroSumFree_iff {n : ℕ} {g : Fin n → M} :
    IsZeroSumFree g ↔ ∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, g i ≠ 0 := Iff.rfl

/-- A finite sequence fails to be zero-sum-free iff some nonempty index subset sums to $0$. -/
theorem not_isZeroSumFree_iff {n : ℕ} {g : Fin n → M} :
    ¬ IsZeroSumFree g ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ i ∈ S, g i = 0 := by
  simp only [isZeroSumFree_iff]; push Not; rfl

/-- The empty sequence `Fin 0 → M` is vacuously zero-sum-free. -/
@[simp]
theorem isZeroSumFree_zero (g : Fin 0 → M) : IsZeroSumFree g := fun _ ⟨i, _⟩ ↦ i.elim0

/-- A length-$1$ sequence `Fin 1 → M` is zero-sum-free if and only if its sole term is nonzero. -/
@[simp]
theorem isZeroSumFree_one_iff {g : Fin 1 → M} : IsZeroSumFree g ↔ g 0 ≠ 0 := by
  refine ⟨fun hg ↦ by simpa using hg {0} (Finset.singleton_nonempty 0), fun hg S ⟨j, hj⟩ ↦ ?_⟩
  rw [Fin.eq_zero j] at hj
  have hS0 : S = {0} := by ext i; simp [Fin.eq_zero i, hj]
  simpa [hS0] using hg

/-- Every term of a zero-sum-free sequence is nonzero. -/
theorem IsZeroSumFree.ne_zero {n : ℕ} {g : Fin n → M} (hg : IsZeroSumFree g) (i : Fin n) :
    g i ≠ 0 := by simpa using hg {i} (Finset.singleton_nonempty i)

/-- Precomposing a zero-sum-free sequence with an injective index map preserves
zero-sum-freeness. -/
theorem IsZeroSumFree.comp_injective {m n : ℕ} {g : Fin n → M} (hg : IsZeroSumFree g)
    {f : Fin m → Fin n} (hf : Function.Injective f) : IsZeroSumFree (g ∘ f) := fun S hS ↦ by
  simpa [Finset.sum_map] using hg (S.map ⟨f, hf⟩) (Finset.map_nonempty.mpr hS)

/-- Pulling back zero-sum-freeness along an additive monoid homomorphism. -/
theorem IsZeroSumFree.of_map {n : ℕ} {g : Fin n → M} (φ : M →+ N) (h : IsZeroSumFree (φ ∘ g)) :
    IsZeroSumFree g := fun S hS hsum ↦ h S hS (by simp [← map_sum, hsum])

/-- Pushing forward a zero-sum-free sequence along an injective additive monoid homomorphism. -/
theorem IsZeroSumFree.map_of_injective {n : ℕ} {g : Fin n → M} (hg : IsZeroSumFree g)
    (φ : M →+ N) (hφ : Function.Injective φ) : IsZeroSumFree (φ ∘ g) :=
  fun S hS hsum ↦ hg S hS (hφ (by simpa [map_sum] using hsum))

end Basic

section ZModWitnesses

/-- For $n \ge 1$, the constant sequence $(1, \dots, 1)$ of length $n - 1$ in
$\mathbb{Z}/n\mathbb{Z}$
is zero-sum-free. -/
theorem isZeroSumFree_const_one_zmod (n : ℕ) [NeZero n] :
    IsZeroSumFree (fun _ : Fin (n - 1) ↦ (1 : ZMod n)) := by
  intro S hS hsum
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  have hle : S.card ≤ n - 1 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin (n - 1))
  have hdvd : n ∣ S.card := (ZMod.natCast_eq_zero_iff S.card n).mp (by simpa using hsum)
  have := Nat.le_of_dvd hpos hdvd
  have := NeZero.pos n
  omega

/-- Positive `[Nontrivial]` witness: $(1, 1, 1)$ in $\mathbb{Z}/4\mathbb{Z}$ is zero-sum-free. -/
theorem isZeroSumFree_fin_three_zmod_four :
    Nontrivial (ZMod 4) ∧ IsZeroSumFree (fun _ : Fin 3 ↦ (1 : ZMod 4)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance, isZeroSumFree_const_one_zmod 4⟩

/-- Negative `[Nontrivial]` witness: $(1, 1, 1, 1)$ in $\mathbb{Z}/4\mathbb{Z}$ is not
zero-sum-free. -/
theorem not_isZeroSumFree_fin_four_zmod_four :
    Nontrivial (ZMod 4) ∧ ¬ IsZeroSumFree (fun _ : Fin 4 ↦ (1 : ZMod 4)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance, fun h ↦ h Finset.univ Finset.univ_nonempty (by decide)⟩

end ZModWitnesses

end AddCommMonoid

namespace AddEquiv

/-- An additive equivalence preserves zero-sum-freeness under postcomposition. -/
@[simp]
theorem isZeroSumFree_comp_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) {n : ℕ} {g : Fin n → M} :
    AddCommMonoid.IsZeroSumFree (e ∘ g) ↔ AddCommMonoid.IsZeroSumFree g :=
  ⟨fun h ↦ h.of_map e.toAddMonoidHom, fun h ↦ h.map_of_injective e.toAddMonoidHom e.injective⟩

end AddEquiv

namespace CommMonoid

section Basic

variable {M N : Type*} [CommMonoid M] [CommMonoid N]

/-- A finite sequence $g : \mathrm{Fin}\,n \to M$ in a commutative monoid $M$ is *one-product-free*
if every nonempty subset $S \subseteq \mathrm{Fin}\,n$ has $\prod_{i \in S} g_i \neq 1$. -/
def IsOneProdFree {n : ℕ} (g : Fin n → M) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∏ i ∈ S, g i ≠ 1

/-- Definitional equality for `CommMonoid.IsOneProdFree`. -/
theorem isOneProdFree_def {n : ℕ} (g : Fin n → M) :
    IsOneProdFree g = ∀ S : Finset (Fin n), S.Nonempty → ∏ i ∈ S, g i ≠ 1 := by rfl

/-- Equivalence characterization of `CommMonoid.IsOneProdFree`. -/
@[grind =]
theorem isOneProdFree_iff {n : ℕ} {g : Fin n → M} :
    IsOneProdFree g ↔ ∀ S : Finset (Fin n), S.Nonempty → ∏ i ∈ S, g i ≠ 1 := Iff.rfl

/-- A finite sequence fails to be one-product-free iff some nonempty index subset has
product $1$. -/
theorem not_isOneProdFree_iff {n : ℕ} {g : Fin n → M} :
    ¬ IsOneProdFree g ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, g i = 1 := by
  simp only [isOneProdFree_iff]; push Not; rfl

/-- Transfer of zero-sum-freeness from `Additive M` to one-product-freeness in `M`. -/
@[simp]
theorem isZeroSumFree_ofMul_comp_iff {n : ℕ} {g : Fin n → M} :
    AddCommMonoid.IsZeroSumFree (fun i ↦ Additive.ofMul (g i)) ↔ IsOneProdFree g := by
  simp only [AddCommMonoid.isZeroSumFree_iff, isOneProdFree_iff, ← ofMul_prod, ne_eq, ofMul_eq_zero]

/-- Transfer of one-product-freeness from `Multiplicative A` to zero-sum-freeness in `A`. -/
@[simp]
theorem isOneProdFree_ofAdd_comp_iff {A : Type*} [AddCommMonoid A] {n : ℕ} {g : Fin n → A} :
    IsOneProdFree (fun i ↦ Multiplicative.ofAdd (g i)) ↔ AddCommMonoid.IsZeroSumFree g := by
  simp only [isOneProdFree_iff, AddCommMonoid.isZeroSumFree_iff, ← ofAdd_sum, ne_eq, ofAdd_eq_one]

/-- The empty sequence `Fin 0 → M` is vacuously one-product-free. -/
@[simp]
theorem isOneProdFree_zero (g : Fin 0 → M) : IsOneProdFree g :=
  isZeroSumFree_ofMul_comp_iff.mp (AddCommMonoid.isZeroSumFree_zero _)

/-- A length-$1$ sequence `Fin 1 → M` is one-product-free iff its sole term is not $1$. -/
@[simp]
theorem isOneProdFree_one_iff {g : Fin 1 → M} : IsOneProdFree g ↔ g 0 ≠ 1 := by
  rw [← isZeroSumFree_ofMul_comp_iff, AddCommMonoid.isZeroSumFree_one_iff, ne_eq, ofMul_eq_zero]

/-- Every term of a one-product-free sequence is distinct from $1$. -/
theorem IsOneProdFree.ne_one {n : ℕ} {g : Fin n → M} (hg : IsOneProdFree g) (i : Fin n) :
    g i ≠ 1 := ofMul_eq_zero.not.mp ((isZeroSumFree_ofMul_comp_iff.mpr hg).ne_zero i)

/-- Precomposing a one-product-free sequence with an injective index map preserves the property. -/
theorem IsOneProdFree.comp_injective {m n : ℕ} {g : Fin n → M} (hg : IsOneProdFree g)
    {f : Fin m → Fin n} (hf : Function.Injective f) : IsOneProdFree (g ∘ f) :=
  isZeroSumFree_ofMul_comp_iff.mp ((isZeroSumFree_ofMul_comp_iff.mpr hg).comp_injective hf)

/-- Pulling back one-product-freeness along a monoid homomorphism. -/
theorem IsOneProdFree.of_map {n : ℕ} {g : Fin n → M} (φ : M →* N) (h : IsOneProdFree (φ ∘ g)) :
    IsOneProdFree g :=
  isZeroSumFree_ofMul_comp_iff.mp
    ((isZeroSumFree_ofMul_comp_iff.mpr h).of_map (MonoidHom.toAdditive φ))

/-- Pushing forward a one-product-free sequence along an injective monoid homomorphism. -/
theorem IsOneProdFree.map_of_injective {n : ℕ} {g : Fin n → M} (hg : IsOneProdFree g)
    (φ : M →* N) (hφ : Function.Injective φ) : IsOneProdFree (φ ∘ g) :=
  isZeroSumFree_ofMul_comp_iff.mp
    ((isZeroSumFree_ofMul_comp_iff.mpr hg).map_of_injective (MonoidHom.toAdditive φ) hφ)

/-- Positive and negative `[Nontrivial]` witnesses for `CommMonoid.IsOneProdFree` on
`Multiplicative (ZMod 4)`. -/
theorem isOneProdFree_witness_multiplicative_zmod_four :
    Nontrivial (Multiplicative (ZMod 4)) ∧
      IsOneProdFree (fun _ : Fin 3 ↦ Multiplicative.ofAdd (1 : ZMod 4)) ∧
      ¬ IsOneProdFree (fun _ : Fin 4 ↦ Multiplicative.ofAdd (1 : ZMod 4)) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact ⟨inferInstance,
    isOneProdFree_ofAdd_comp_iff.mpr AddCommMonoid.isZeroSumFree_fin_three_zmod_four.2,
    isOneProdFree_ofAdd_comp_iff.not.mpr AddCommMonoid.not_isZeroSumFree_fin_four_zmod_four.2⟩

end Basic

end CommMonoid

namespace MulEquiv

/-- A multiplicative equivalence preserves one-product-freeness under postcomposition. -/
@[simp]
theorem isOneProdFree_comp_iff {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) {n : ℕ} {g : Fin n → M} :
    CommMonoid.IsOneProdFree (e ∘ g) ↔ CommMonoid.IsOneProdFree g :=
  ⟨fun h ↦ h.of_map e.toMonoidHom, fun h ↦ h.map_of_injective e.toMonoidHom e.injective⟩

end MulEquiv

/-! ### 2. Pigeonhole bound, Davenport's constant, and cyclic evaluation -/

namespace AddCommGroup

section Def

variable (G : Type*) [AddCommGroup G]

/-- *Davenport's constant* $D(G)$ of a finite additive abelian group $G$: the least positive
integer $d \ge 1$ such that no sequence of length $d$ in $G$ is zero-sum-free (taking the `sInf`
default $0$ when no such positive integer exists). -/
noncomputable def davenportConstant : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, ¬ AddCommMonoid.IsZeroSumFree g}

/-- Definitional unfolding of `AddCommGroup.davenportConstant`. -/
theorem davenportConstant_def :
    davenportConstant G =
      sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, ¬ AddCommMonoid.IsZeroSumFree g} := by rfl

variable {G}

/-- For every $n < D(G)$, there exists a zero-sum-free sequence of length $n$ in $G$. -/
theorem exists_isZeroSumFree_of_lt_davenportConstant {n : ℕ}
    (hn : n < davenportConstant G) : ∃ g : Fin n → G, AddCommMonoid.IsZeroSumFree g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨0, AddCommMonoid.isZeroSumFree_zero 0⟩
  · by_contra! h
    exact hn.not_ge (Nat.sInf_le ⟨hn0, h⟩)

end Def

section ImplicitFinite

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Prefix-sum pigeonhole bound: in a finite additive abelian group $G$, no sequence of length
$n \ge |G|$ is zero-sum-free. -/
theorem not_isZeroSumFree_of_card_le {n : ℕ} (hn : Nat.card G ≤ n) (g : Fin n → G) :
    ¬ AddCommMonoid.IsZeroSumFree g := by
  intro hg
  have : Fintype G := Fintype.ofFinite G
  let pref : Fin (n + 1) → G :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k.val), g i
  have hcard : Fintype.card G < Fintype.card (Fin (n + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  suffices ∀ x y : Fin (n + 1), x < y → pref x = pref y → False by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact this a b hlt hpref
    · exact hab rfl
    · exact this b a hgt hpref.symm
  intro x y hxy heq
  let A : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < x.val)
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x.val ≤ i.val ∧ i.val < y.val)
  let B : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < y.val)
  have hSne : S.Nonempty := ⟨⟨x.val, by omega⟩, by simp [S]; omega⟩
  have hdisj : Disjoint A S := Finset.disjoint_left.mpr fun i hiA hiS ↦ by
    simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiS; omega
  have hunion : A ∪ S = B := by
    ext i
    simp only [A, S, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsumB : ∑ i ∈ B, g i = ∑ i ∈ A, g i + ∑ i ∈ S, g i := by
    rw [← hunion, Finset.sum_union hdisj]
  have hS0 : ∑ i ∈ S, g i = 0 := by
    have h1 : ∑ i ∈ A, g i + 0 = ∑ i ∈ A, g i + ∑ i ∈ S, g i := by
      rw [add_zero, ← hsumB]; exact heq
    exact (add_left_cancel h1).symm
  exact hg S hSne hS0

private theorem davenportSet_nonempty :
    {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, ¬ AddCommMonoid.IsZeroSumFree g}.Nonempty :=
  ⟨Nat.card G, Nat.card_pos, not_isZeroSumFree_of_card_le le_rfl⟩

/-- Every sequence of length $n \ge D(G)$ in $G$ fails to be zero-sum-free. -/
theorem not_isZeroSumFree_of_davenportConstant_le {n : ℕ} (hn : davenportConstant G ≤ n)
    (g : Fin n → G) : ¬ AddCommMonoid.IsZeroSumFree g := fun hg ↦
  (Nat.sInf_mem (davenportSet_nonempty (G := G))).2 (g ∘ Fin.castLE hn)
    (hg.comp_injective (Fin.castLE_injective hn))

/-- For $d > 0$, $D(G) \le d$ iff no sequence of length $d$ in $G$ is zero-sum-free. -/
theorem davenportConstant_le_iff {d : ℕ} (hd : 0 < d) :
    davenportConstant G ≤ d ↔ ∀ g : Fin d → G, ¬ AddCommMonoid.IsZeroSumFree g :=
  ⟨not_isZeroSumFree_of_davenportConstant_le, fun h ↦ Nat.sInf_le ⟨hd, h⟩⟩

/-- Strict lower-bound characterization: $n < D(G)$ iff $G$ admits a zero-sum-free
sequence of length $n$. -/
theorem lt_davenportConstant_iff {n : ℕ} :
    n < davenportConstant G ↔ ∃ g : Fin n → G, AddCommMonoid.IsZeroSumFree g :=
  ⟨exists_isZeroSumFree_of_lt_davenportConstant, fun ⟨g, hg⟩ ↦
    not_le.mp fun hle ↦ not_isZeroSumFree_of_davenportConstant_le hle g hg⟩

end ImplicitFinite

section ExplicitFinite

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- Davenport's constant $D(G)$ of a finite additive abelian group is strictly positive. -/
theorem davenportConstant_pos : 0 < davenportConstant G :=
  (Nat.sInf_mem (davenportSet_nonempty (G := G))).1

/-- Davenport's constant satisfies $1 \le D(G)$. -/
theorem one_le_davenportConstant : 1 ≤ davenportConstant G := davenportConstant_pos G

/-- Extremal witness: there exists a zero-sum-free sequence of length $D(G) - 1$ in $G$. -/
theorem exists_isZeroSumFree_davenportConstant_sub_one :
    ∃ g : Fin (davenportConstant G - 1) → G, AddCommMonoid.IsZeroSumFree g :=
  exists_isZeroSumFree_of_lt_davenportConstant (Nat.sub_one_lt_of_lt (davenportConstant_pos G))

/-- Pigeonhole upper bound: $D(G) \le |G|$ for every finite additive abelian group $G$. -/
theorem davenportConstant_le_card : davenportConstant G ≤ Nat.card G :=
  (davenportConstant_le_iff Nat.card_pos).mpr (not_isZeroSumFree_of_card_le le_rfl)

end ExplicitFinite

section Characterizations

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- Exact characterization of $D(G) = d$ via length-$d$ obstruction and length-$(d - 1)$ witness. -/
theorem davenportConstant_eq_iff {d : ℕ} :
    davenportConstant G = d ↔
      0 < d ∧ (∀ g : Fin d → G, ¬ AddCommMonoid.IsZeroSumFree g) ∧
        ∃ g : Fin (d - 1) → G, AddCommMonoid.IsZeroSumFree g := by
  refine ⟨?_, fun ⟨hd, hup, hlow⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨davenportConstant_pos G, not_isZeroSumFree_of_davenportConstant_le le_rfl,
      exists_isZeroSumFree_davenportConstant_sub_one G⟩
  · have := (davenportConstant_le_iff hd).mpr hup
    have := lt_davenportConstant_iff.mpr hlow
    omega

/-- Davenport's constant of a finite additive abelian group $G$ equals $1$ if and only if $G$ is a
subsingleton. -/
@[simp]
theorem davenportConstant_eq_one_iff : davenportConstant G = 1 ↔ Subsingleton G := by
  have hpos := one_le_davenportConstant G
  have hle : davenportConstant G = 1 ↔ davenportConstant G ≤ 1 := ⟨by omega, by omega⟩
  rw [hle, davenportConstant_le_iff zero_lt_one]
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_, fun h g ↦ ?_⟩
  · by_contra hx; exact h (fun _ ↦ x) (AddCommMonoid.isZeroSumFree_one_iff.mpr hx)
  · rw [AddCommMonoid.isZeroSumFree_one_iff, not_not]; exact Subsingleton.elim (g 0) 0

/-- Triviality criterion in terms of group order: $D(G) = 1$ if and only if $|G| = 1$. -/
theorem davenportConstant_eq_one_iff_card_eq_one :
    davenportConstant G = 1 ↔ Nat.card G = 1 := by
  rw [davenportConstant_eq_one_iff, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Isomorphism invariance of Davenport's constant across additive group equivalences. -/
theorem davenportConstant_congr (e : G ≃+ H) : davenportConstant G = davenportConstant H := by
  refine le_antisymm ((davenportConstant_le_iff (davenportConstant_pos H)).mpr fun g hg ↦ ?_)
    ((davenportConstant_le_iff (davenportConstant_pos G)).mpr fun g hg ↦ ?_)
  · exact not_isZeroSumFree_of_davenportConstant_le le_rfl (e ∘ g) (e.isZeroSumFree_comp_iff.mpr hg)
  · exact not_isZeroSumFree_of_davenportConstant_le le_rfl (e.symm ∘ g)
      (e.symm.isZeroSumFree_comp_iff.mpr hg)

end Characterizations

/-- For every nonzero natural number $n$, Davenport's constant of $\mathbb{Z}/n\mathbb{Z}$ equals
$n$. -/
@[simp]
theorem davenportConstant_zmod (n : ℕ) [NeZero n] : davenportConstant (ZMod n) = n := by
  refine le_antisymm ((davenportConstant_le_card (ZMod n)).trans_eq (Nat.card_zmod n)) ?_
  have := lt_davenportConstant_iff.mpr ⟨_, AddCommMonoid.isZeroSumFree_const_one_zmod n⟩
  have := NeZero.pos n
  omega

end AddCommGroup

namespace IsAddCyclic

/-- For every finite cyclic additive group $G$, Davenport's constant equals $|G|$. -/
theorem davenportConstant_eq_card (G : Type*) [AddCommGroup G] [Finite G] [IsAddCyclic G] :
    AddCommGroup.davenportConstant G = Nat.card G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  rw [← AddCommGroup.davenportConstant_congr (zmodAddCyclicAddEquiv ‹IsAddCyclic G›),
    AddCommGroup.davenportConstant_zmod]

end IsAddCyclic

/-! ### 3. Monotonicity, short-exact extension inequalities, and product bounds -/

namespace AddCommGroup

section Extensions

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]

/-- Monotonicity along an injective additive homomorphism $f : G \hookrightarrow H$. -/
theorem davenportConstant_le_of_injective (f : G →+ H) (hf : Function.Injective f) :
    davenportConstant G ≤ davenportConstant H :=
  (davenportConstant_le_iff (davenportConstant_pos H)).mpr fun g hg ↦
    not_isZeroSumFree_of_davenportConstant_le le_rfl (f ∘ g) (hg.map_of_injective f hf)

/-- Subgroup monotonicity: $D(K) \le D(G)$ for every additive subgroup $K \le G$. -/
theorem davenportConstant_addSubgroup_le (K : AddSubgroup G) :
    davenportConstant K ≤ davenportConstant G :=
  davenportConstant_le_of_injective K.subtype K.subtype_injective

/-- Monotonicity along a surjective additive homomorphism $f : G \twoheadrightarrow H$. -/
theorem davenportConstant_le_of_surjective (f : G →+ H) (hf : Function.Surjective f) :
    davenportConstant H ≤ davenportConstant G := by
  rw [davenportConstant_le_iff (davenportConstant_pos G)]
  intro g hg
  choose g' hg' using fun i ↦ hf (g i)
  exact not_isZeroSumFree_of_davenportConstant_le le_rfl g' (((funext hg') ▸ hg).of_map f)

/-- Quotient monotonicity: $D(G / K) \le D(G)$ for every additive subgroup $K \le G$. -/
theorem davenportConstant_quotient_le (K : AddSubgroup G) :
    davenportConstant (G ⧸ K) ≤ davenportConstant G :=
  davenportConstant_le_of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)

/-- Subtraction-free short-exact superadditivity: $D(K) + D(G / K) \le D(G) + 1$. -/
theorem add_davenportConstant_le_succ (K : AddSubgroup G) :
    davenportConstant K + davenportConstant (G ⧸ K) ≤ davenportConstant G + 1 := by
  have hKpos := one_le_davenportConstant K
  have hQpos := one_le_davenportConstant (G ⧸ K)
  obtain ⟨a, ha⟩ := exists_isZeroSumFree_davenportConstant_sub_one K
  obtain ⟨bBar, hbBar⟩ := exists_isZeroSumFree_davenportConstant_sub_one (G ⧸ K)
  choose b hb using fun j ↦ QuotientAddGroup.mk'_surjective K (bBar j)
  let c : Fin ((davenportConstant K - 1) + (davenportConstant (G ⧸ K) - 1)) → G :=
    Sum.elim (fun i ↦ (a i : G)) b ∘ finSumFinEquiv.symm
  have hc : AddCommMonoid.IsZeroSumFree c := by
    intro S hS hsum
    let S' := S.map finSumFinEquiv.symm.toEmbedding
    have hsum' : (∑ i ∈ S'.toLeft, (a i : G)) + ∑ j ∈ S'.toRight, b j = 0 := by
      have hmap : ∑ k ∈ S, c k = ∑ x ∈ S', Sum.elim (fun i ↦ (a i : G)) b x := by
        simp [S', c, Finset.sum_map]
      rw [← Finset.toLeft_disjSum_toRight (u := S'), Finset.sum_disjSum] at hmap
      simpa using hmap.symm.trans hsum
    have hproj : ∑ j ∈ S'.toRight, bBar j = 0 := by
      have h0 := congrArg (QuotientAddGroup.mk' K) hsum'
      have ha0 : ∀ i ∈ S'.toLeft, QuotientAddGroup.mk' K (a i : G) = 0 := fun i _ ↦
        (QuotientAddGroup.eq_zero_iff (a i : G)).mpr (a i).property
      rw [map_zero, map_add, map_sum, map_sum, Finset.sum_eq_zero ha0, zero_add] at h0
      simpa only [hb] using h0
    have hRight : S'.toRight = ∅ := by
      by_contra hne; exact hbBar S'.toRight (Finset.ne_empty_iff_nonempty.mp hne) hproj
    have ha_sum : ∑ i ∈ S'.toLeft, a i = 0 := by
      apply Subtype.ext
      have hcoe : (K.subtype (∑ i ∈ S'.toLeft, a i) : G) = 0 := by
        rw [map_sum]; simpa [hRight] using hsum'
      exact hcoe
    have hLeft : S'.toLeft = ∅ := by
      by_contra hne; exact ha S'.toLeft (Finset.ne_empty_iff_nonempty.mp hne) ha_sum
    have hS'empty : S' = ∅ := by
      rw [← Finset.toLeft_disjSum_toRight (u := S'), hLeft, hRight]; rfl
    exact (Finset.map_nonempty.mpr hS).ne_empty hS'empty
  have := lt_davenportConstant_iff.mpr ⟨c, hc⟩
  omega

/-- Short-exact superadditivity: $D(K) + D(G / K) - 1 \le D(G)$ for every $K \le G$. -/
theorem add_davenportConstant_sub_one_le (K : AddSubgroup G) :
    davenportConstant K + davenportConstant (G ⧸ K) - 1 ≤ davenportConstant G := by
  have := add_davenportConstant_le_succ K; omega

/-- Short-exact submultiplicativity: $D(G) \le D(K) \cdot D(G / K)$ for every $K \le G$. -/
theorem davenportConstant_le_mul_quotient (K : AddSubgroup G) :
    davenportConstant G ≤ davenportConstant K * davenportConstant (G ⧸ K) := by
  let dK := davenportConstant K
  let dQ := davenportConstant (G ⧸ K)
  rw [davenportConstant_le_iff (Nat.mul_pos (davenportConstant_pos K) (davenportConstant_pos _))]
  intro g hg
  let π := QuotientAddGroup.mk' K
  choose T hT_ne hT_sum using fun u : Fin dK ↦ AddCommMonoid.not_isZeroSumFree_iff.mp <|
    not_isZeroSumFree_of_davenportConstant_le le_rfl (fun v ↦ π (g (finProdFinEquiv (u, v))))
  have hmemK : ∀ u : Fin dK, ∑ v ∈ T u, g (finProdFinEquiv (u, v)) ∈ K := fun u ↦ by
    rw [← QuotientAddGroup.eq_zero_iff]; simpa [π, map_sum] using hT_sum u
  let h : Fin dK → K := fun u ↦ ⟨∑ v ∈ T u, g (finProdFinEquiv (u, v)), hmemK u⟩
  obtain ⟨U, ⟨u₀, hu₀⟩, hU_sum⟩ := AddCommMonoid.not_isZeroSumFree_iff.mp <|
    not_isZeroSumFree_of_davenportConstant_le le_rfl h
  let blockSet : Fin dK → Finset (Fin dK × Fin dQ) :=
    fun u ↦ (T u).map ⟨Prod.mk u, Prod.mk_right_injective u⟩
  let S : Finset (Fin (dK * dQ)) := (U.biUnion blockSet).map finProdFinEquiv.toEmbedding
  obtain ⟨v₀, hv₀⟩ := hT_ne u₀
  have hS_ne : S.Nonempty := Finset.map_nonempty.mpr
    ⟨(u₀, v₀), Finset.mem_biUnion.mpr ⟨u₀, hu₀, by simp [blockSet, hv₀]⟩⟩
  have hdisj : (U : Set (Fin dK)).PairwiseDisjoint blockSet := fun u₁ _ u₂ _ hne ↦
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| by
      simp only [blockSet, Finset.mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, heq⟩
      exact (Prod.mk.inj heq).1.symm
  have hS_sum : ∑ idx ∈ S, g idx = 0 := by
    have hinner : ∀ u ∈ U, ∑ p ∈ blockSet u, g (finProdFinEquiv.toEmbedding p) = K.subtype (h u) :=
      fun u _ ↦ by simp [blockSet, h]; rfl
    rw [Finset.sum_map, Finset.sum_biUnion hdisj, Finset.sum_congr rfl hinner,
      ← map_sum, hU_sum, map_zero]
  exact hg S hS_ne hS_sum

end Extensions

section Products

private def fstKerAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    G ≃+ (AddMonoidHom.snd G H).ker where
  toFun g := ⟨(g, 0), rfl⟩
  invFun k := k.val.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Prod.ext rfl hk.symm)
  map_add' _ _ := by ext <;> simp

/-- Superadditivity on a binary direct product: $D(G) + D(H) - 1 \le D(G \times H)$. -/
theorem add_davenportConstant_sub_one_le_prod (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] :
    davenportConstant G + davenportConstant H - 1 ≤ davenportConstant (G × H) := by
  let K : AddSubgroup (G × H) := (AddMonoidHom.snd G H).ker
  rw [davenportConstant_congr (fstKerAddEquiv G H), ← davenportConstant_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (AddMonoidHom.snd G H) Prod.snd_surjective)]
  exact add_davenportConstant_sub_one_le K

/-- Submultiplicativity on a binary direct product: $D(G \times H) \le D(G) \cdot D(H)$. -/
theorem davenportConstant_prod_le_mul (G H : Type*) [AddCommGroup G] [AddCommGroup H]
    [Finite G] [Finite H] :
    davenportConstant (G × H) ≤ davenportConstant G * davenportConstant H := by
  let K : AddSubgroup (G × H) := (AddMonoidHom.snd G H).ker
  rw [davenportConstant_congr (fstKerAddEquiv G H), ← davenportConstant_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (AddMonoidHom.snd G H) Prod.snd_surjective)]
  exact davenportConstant_le_mul_quotient K

private def suppAddSubgroup {ι : Type*} (G : ι → Type*) [∀ i, AddCommGroup (G i)]
    (s : Finset ι) : AddSubgroup (∀ i : ι, G i) where
  carrier := {x | ∀ i, i ∉ s → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  neg_mem' hx i hi := by simp [hx i hi]

private def suppInsertAddEquiv {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, AddCommGroup (G i)] {s : Finset ι} {a : ι} (ha : a ∉ s) :
    suppAddSubgroup G (insert a s) ≃+ G a × suppAddSubgroup G s where
  toFun x := (x.val a, ⟨fun i ↦ if i = a then 0 else x.val i, fun i hi ↦ by
    by_cases hia : i = a
    · simp [hia]
    · simp [hia, x.property i (by simp [Finset.mem_insert, hia, hi])]⟩)
  invFun p := ⟨fun i ↦ if h : i = a then h ▸ p.1 else p.2.val i, fun i hi ↦ by
    simp only [Finset.mem_insert, not_or] at hi
    simp [hi.1, p.2.property i hi.2]⟩
  left_inv x := by
    ext i
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  right_inv := fun ⟨ga, y⟩ ↦ by
    ext1
    · simp
    · ext i
      by_cases hia : i = a
      · subst hia; simp [y.property i ha]
      · simp [hia]
  map_add' _ _ := by
    ext1
    · rfl
    · ext i
      by_cases hia : i = a <;> simp [hia]

private def suppUnivAddEquiv {ι : Type*} [Fintype ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)] :
    suppAddSubgroup G Finset.univ ≃+ (∀ i : ι, G i) where
  toFun x := x.val
  invFun x := ⟨x, fun i hi ↦ (hi (Finset.mem_univ i)).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Universal finite-product superadditive lower bound:
$1 + \sum_{i \in \iota} (D(G_i) - 1) \le D\bigl(\prod_{i \in \iota} G_i\bigr)$. -/
theorem one_add_sum_davenportConstant_sub_one_le_pi {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] :
    1 + ∑ i : ι, (davenportConstant (G i) - 1) ≤ davenportConstant (∀ i : ι, G i) := by
  classical
  rw [← davenportConstant_congr (suppUnivAddEquiv G)]
  suffices ∀ s : Finset ι,
      1 + ∑ i ∈ s, (davenportConstant (G i) - 1) ≤ davenportConstant (suppAddSubgroup G s) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using one_le_davenportConstant (suppAddSubgroup G ∅)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, davenportConstant_congr (suppInsertAddEquiv G ha)]
    have := one_le_davenportConstant (G a)
    have := add_davenportConstant_sub_one_le_prod (G a) (suppAddSubgroup G s)
    omega

/-- Finite-product submultiplicative upper bound:
$D\bigl(\prod_{i \in \iota} G_i\bigr) \le \prod_{i \in \iota} D(G_i)$. -/
theorem davenportConstant_pi_le_prod {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Finite (G i)] :
    davenportConstant (∀ i : ι, G i) ≤ ∏ i : ι, davenportConstant (G i) := by
  classical
  rw [← davenportConstant_congr (suppUnivAddEquiv G)]
  suffices ∀ s : Finset ι,
      davenportConstant (suppAddSubgroup G s) ≤ ∏ i ∈ s, davenportConstant (G i) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    have hsub : Subsingleton (suppAddSubgroup G ∅) := ⟨fun x y ↦ Subtype.ext (funext fun i ↦
      (x.property i (Finset.notMem_empty i)).trans (y.property i (Finset.notMem_empty i)).symm)⟩
    simp [davenportConstant_eq_one_iff.mpr hsub]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, davenportConstant_congr (suppInsertAddEquiv G ha)]
    exact (davenportConstant_prod_le_mul (G a) (suppAddSubgroup G s)).trans
      (Nat.mul_le_mul_left _ ih)

/-- Universal lower bound for finite products of finite cyclic groups: for any finite tuple
$(n_i)_{i \in \iota}$ of positive integers,
$1 + \sum_{i \in \iota} (n_i - 1) \le D\bigl(\prod_{i \in \iota} \mathbb{Z}/n_i\mathbb{Z}\bigr)$. -/
theorem one_add_sum_sub_one_le_davenportConstant_pi_zmod {ι : Type*} [Fintype ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)] :
    1 + ∑ i : ι, (n i - 1) ≤ davenportConstant (∀ i : ι, ZMod (n i)) := by
  simpa [davenportConstant_zmod] using
    one_add_sum_davenportConstant_sub_one_le_pi (fun i : ι ↦ ZMod (n i))

end Products

end AddCommGroup

/-! ### 4. Multiplicative finite abelian groups -/

namespace CommGroup

section Def

variable (G : Type*) [CommGroup G]

/-- *Davenport's constant* $D(G)$ of a finite multiplicative abelian group $G$, defined as
$D(\mathrm{Additive}\,G)$ (the least $d \ge 1$ such that no length-$d$ sequence is
one-product-free). -/
noncomputable def davenportConstant : ℕ := AddCommGroup.davenportConstant (Additive G)

/-- Definitional unfolding of `CommGroup.davenportConstant` via `Additive G`. -/
theorem davenportConstant_def :
    davenportConstant G = AddCommGroup.davenportConstant (Additive G) := by rfl

variable {G}

/-- For every $n < D(G)$, there exists a one-product-free sequence of length $n$ in $G$. -/
theorem exists_isOneProdFree_of_lt_davenportConstant {n : ℕ}
    (hn : n < davenportConstant G) : ∃ g : Fin n → G, CommMonoid.IsOneProdFree g :=
  let ⟨g, hg⟩ := AddCommGroup.exists_isZeroSumFree_of_lt_davenportConstant hn
  ⟨fun i ↦ Additive.toMul (g i), CommMonoid.isZeroSumFree_ofMul_comp_iff.mp hg⟩

end Def

section ExplicitFinite

variable (G : Type*) [CommGroup G] [Finite G]

/-- Davenport's constant $D(G)$ of a finite multiplicative abelian group is strictly positive. -/
theorem davenportConstant_pos : 0 < davenportConstant G :=
  AddCommGroup.davenportConstant_pos (Additive G)

/-- Davenport's constant satisfies $1 \le D(G)$. -/
theorem one_le_davenportConstant : 1 ≤ davenportConstant G :=
  AddCommGroup.one_le_davenportConstant (Additive G)

/-- Extremal witness: there exists a one-product-free sequence of length $D(G) - 1$ in $G$. -/
theorem exists_isOneProdFree_davenportConstant_sub_one :
    ∃ g : Fin (davenportConstant G - 1) → G, CommMonoid.IsOneProdFree g :=
  exists_isOneProdFree_of_lt_davenportConstant (Nat.sub_one_lt_of_lt (davenportConstant_pos G))

/-- Pigeonhole upper bound: $D(G) \le |G|$ for every finite multiplicative abelian group $G$. -/
theorem davenportConstant_le_card : davenportConstant G ≤ Nat.card G :=
  (AddCommGroup.davenportConstant_le_card (Additive G)).trans_eq (Nat.card_congr Additive.toMul)

end ExplicitFinite

section ImplicitFinite

variable {G H : Type*} [CommGroup G] [CommGroup H] [Finite G] [Finite H]

/-- Prefix-product pigeonhole bound: no length-$n$ tuple ($n \ge |G|$) is one-product-free. -/
theorem not_isOneProdFree_of_card_le {n : ℕ} (hn : Nat.card G ≤ n) (g : Fin n → G) :
    ¬ CommMonoid.IsOneProdFree g :=
  CommMonoid.isZeroSumFree_ofMul_comp_iff.not.mp <|
    AddCommGroup.not_isZeroSumFree_of_card_le ((Nat.card_congr Additive.toMul).trans_le hn) _

/-- Every sequence of length $n \ge D(G)$ in $G$ fails to be one-product-free. -/
theorem not_isOneProdFree_of_davenportConstant_le {n : ℕ} (hn : davenportConstant G ≤ n)
    (g : Fin n → G) : ¬ CommMonoid.IsOneProdFree g :=
  CommMonoid.isZeroSumFree_ofMul_comp_iff.not.mp
    (AddCommGroup.not_isZeroSumFree_of_davenportConstant_le hn _)

/-- Upper-bound characterization of $D(G)$ via `CommMonoid.IsOneProdFree`. -/
theorem davenportConstant_le_iff {d : ℕ} (hd : 0 < d) :
    davenportConstant G ≤ d ↔ ∀ g : Fin d → G, ¬ CommMonoid.IsOneProdFree g := by
  rw [davenportConstant_def, AddCommGroup.davenportConstant_le_iff hd]
  exact ⟨fun h g ↦ CommMonoid.isZeroSumFree_ofMul_comp_iff.not.mp (h _),
    fun h g ↦ CommMonoid.isZeroSumFree_ofMul_comp_iff.not.mpr (h fun i ↦ Additive.toMul (g i))⟩

/-- Strict lower-bound characterization of $D(G)$ via `CommMonoid.IsOneProdFree`. -/
theorem lt_davenportConstant_iff {n : ℕ} :
    n < davenportConstant G ↔ ∃ g : Fin n → G, CommMonoid.IsOneProdFree g :=
  ⟨exists_isOneProdFree_of_lt_davenportConstant, fun ⟨g, hg⟩ ↦
    not_le.mp fun hle ↦ not_isOneProdFree_of_davenportConstant_le hle g hg⟩

/-- Exact characterization of $D(G) = d$ for finite multiplicative abelian groups. -/
theorem davenportConstant_eq_iff {d : ℕ} :
    davenportConstant G = d ↔
      0 < d ∧ (∀ g : Fin d → G, ¬ CommMonoid.IsOneProdFree g) ∧
        ∃ g : Fin (d - 1) → G, CommMonoid.IsOneProdFree g := by
  refine ⟨?_, fun ⟨hd, hup, hlow⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨davenportConstant_pos G, not_isOneProdFree_of_davenportConstant_le le_rfl,
      exists_isOneProdFree_davenportConstant_sub_one G⟩
  · have := (davenportConstant_le_iff hd).mpr hup
    have := lt_davenportConstant_iff.mpr hlow
    omega

/-- Davenport's constant of a finite multiplicative abelian group $G$ equals $1$ if and only if $G$
is a subsingleton. -/
@[simp]
theorem davenportConstant_eq_one_iff : davenportConstant G = 1 ↔ Subsingleton G :=
  (AddCommGroup.davenportConstant_eq_one_iff (G := Additive G)).trans
    Additive.toMul.subsingleton_congr

/-- Triviality criterion in terms of group order: $D(G) = 1$ if and only if $|G| = 1$. -/
theorem davenportConstant_eq_one_iff_card_eq_one :
    davenportConstant G = 1 ↔ Nat.card G = 1 := by
  rw [davenportConstant_eq_one_iff, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- Isomorphism invariance of Davenport's constant across multiplicative group equivalences. -/
theorem davenportConstant_congr (e : G ≃* H) : davenportConstant G = davenportConstant H :=
  AddCommGroup.davenportConstant_congr (MulEquiv.toAdditive e)

/-- Monotonicity along an injective monoid homomorphism $f : G \hookrightarrow H$. -/
theorem davenportConstant_le_of_injective (f : G →* H) (hf : Function.Injective f) :
    davenportConstant G ≤ davenportConstant H :=
  AddCommGroup.davenportConstant_le_of_injective (MonoidHom.toAdditive f) hf

/-- Subgroup monotonicity: $D(K) \le D(G)$ for every subgroup $K \le G$. -/
theorem davenportConstant_subgroup_le (K : Subgroup G) :
    davenportConstant K ≤ davenportConstant G :=
  davenportConstant_le_of_injective K.subtype K.subtype_injective

/-- Monotonicity along a surjective monoid homomorphism $f : G \twoheadrightarrow H$. -/
theorem davenportConstant_le_of_surjective (f : G →* H) (hf : Function.Surjective f) :
    davenportConstant H ≤ davenportConstant G :=
  AddCommGroup.davenportConstant_le_of_surjective (MonoidHom.toAdditive f) hf

/-- Quotient monotonicity: $D(G / K) \le D(G)$ for every subgroup $K \le G$. -/
theorem davenportConstant_quotient_le (K : Subgroup G) :
    davenportConstant (G ⧸ K) ≤ davenportConstant G :=
  davenportConstant_le_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

private def additiveSubgroupAddEquiv (K : Subgroup G) : Additive K ≃+ K.toAddSubgroup where
  toFun x := ⟨Additive.ofMul ((Additive.toMul x : K) : G), (Additive.toMul x : K).property⟩
  invFun y := Additive.ofMul (⟨Additive.toMul (y : Additive G), y.property⟩ : K)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def quotientToAddSubgroupAddEquiv (K : Subgroup G) :
    Additive G ⧸ K.toAddSubgroup ≃+ Additive (G ⧸ K) :=
  let φ : Additive G →+ Additive (G ⧸ K) := MonoidHom.toAdditive (QuotientGroup.mk' K)
  have hker : φ.ker = K.toAddSubgroup := by ext x; exact QuotientGroup.eq_one_iff (Additive.toMul x)
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ (QuotientGroup.mk'_surjective K))

/-- Subtraction-free short-exact superadditivity for a subgroup $K \le G$:
$D(K) + D(G / K) \le D(G) + 1$. -/
theorem add_davenportConstant_le_succ (K : Subgroup G) :
    davenportConstant K + davenportConstant (G ⧸ K) ≤ davenportConstant G + 1 := by
  rw [davenportConstant_def K, davenportConstant_def (G ⧸ K), davenportConstant_def G,
    AddCommGroup.davenportConstant_congr (additiveSubgroupAddEquiv K),
    ← AddCommGroup.davenportConstant_congr (quotientToAddSubgroupAddEquiv K)]
  exact AddCommGroup.add_davenportConstant_le_succ K.toAddSubgroup

/-- Short-exact superadditivity for a subgroup $K \le G$: $D(K) + D(G / K) - 1 \le D(G)$. -/
theorem add_davenportConstant_sub_one_le (K : Subgroup G) :
    davenportConstant K + davenportConstant (G ⧸ K) - 1 ≤ davenportConstant G := by
  have := add_davenportConstant_le_succ K; omega

/-- Short-exact submultiplicativity for a subgroup $K \le G$: $D(G) \le D(K) \cdot D(G / K)$. -/
theorem davenportConstant_le_mul_quotient (K : Subgroup G) :
    davenportConstant G ≤ davenportConstant K * davenportConstant (G ⧸ K) := by
  rw [davenportConstant_def G, davenportConstant_def K, davenportConstant_def (G ⧸ K),
    AddCommGroup.davenportConstant_congr (additiveSubgroupAddEquiv K),
    ← AddCommGroup.davenportConstant_congr (quotientToAddSubgroupAddEquiv K)]
  exact AddCommGroup.davenportConstant_le_mul_quotient K.toAddSubgroup

end ImplicitFinite

section MultiplicativeProducts

/-- Superadditivity on a binary multiplicative direct product:
$D(G) + D(H) - 1 \le D(G \times H)$. -/
theorem add_davenportConstant_sub_one_le_prod (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] :
    davenportConstant G + davenportConstant H - 1 ≤ davenportConstant (G × H) := by
  rw [davenportConstant_def G, davenportConstant_def H, davenportConstant_def (G × H),
    AddCommGroup.davenportConstant_congr (AddEquiv.prodAdditive G H)]
  exact AddCommGroup.add_davenportConstant_sub_one_le_prod (Additive G) (Additive H)

/-- Submultiplicativity on a binary multiplicative direct product: $D(G \times H) \le D(G) D(H)$. -/
theorem davenportConstant_prod_le_mul (G H : Type*) [CommGroup G] [CommGroup H]
    [Finite G] [Finite H] :
    davenportConstant (G × H) ≤ davenportConstant G * davenportConstant H := by
  rw [davenportConstant_def G, davenportConstant_def H, davenportConstant_def (G × H),
    AddCommGroup.davenportConstant_congr (AddEquiv.prodAdditive G H)]
  exact AddCommGroup.davenportConstant_prod_le_mul (Additive G) (Additive H)

end MultiplicativeProducts

end CommGroup

namespace IsCyclic

/-- For every finite cyclic multiplicative abelian group $G$, Davenport's constant equals $|G|$. -/
theorem davenportConstant_eq_card (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] :
    CommGroup.davenportConstant G = Nat.card G := by
  have : IsAddCyclic (Additive G) := isAddCyclic_additive_iff.mpr ‹IsCyclic G›
  exact (IsAddCyclic.davenportConstant_eq_card (Additive G)).trans (Nat.card_congr Additive.toMul)

end IsCyclic

end
