module

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.Subgroup.CyclicExtension
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# General Power-Root Loci, Power Images, Frobenius's 1903 Theorem, and Relative Element Order

This module extends the power-solution locus machinery of
`PaperLib.GroupTheory.Order.FrobeniusCount` to power images $M^n = \{a \in M \mid \exists x \in M,\;
x^n = a\}$ (`Monoid.powImage`) and general power-root loci
$N_{n, l}(M) = \{x \in M \mid x^n = l\}$ (`Monoid.powEqSet`), proving:

- **Power images and prime-exponent order dichotomy**: characterization of $M^n$ on products,
  indexed products, commutative groups (`(powMonoidHom n).range`), and multiplicative
  isomorphisms, together with `orderOf x = orderOf a ∨ orderOf x = r * orderOf a` when
  $x^r = a$ for prime $r$.
- **Frobenius's 1903 theorem**: in any finite group $G$, for every $n \in \mathbb{N}$ and
  $l \in G$, $\gcd(n, |C_G(l)|) \mid |N_{n, l}(G)|$.
- **Iwasaki's / Klyachko--Mkrtchyan's subgroup root-sum theorem**: for any subgroup $L \le G$
  of a finite group $G$ and any $n \in \mathbb{N}$,
  $|L| \mid \sum_{l \in L} |N_{n, l}(G)| = |\{x \in G \mid x^n \in L\}|$.
- **Snapper's normal-subset theorem**: for any conjugation-invariant subset $L \subseteq G$
  of a finite group $G$ and any $n \in \mathbb{N}$,
  $\gcd(n, |G|) \mid \sum_{l \in L} |N_{n, l}(G)| = |\{x \in G \mid x^n \in L\}|$.
- **Relative-order root-count bridge** (`Subgroup.relOrder` from
  `PaperLib.GroupTheory.Subgroup.CyclicExtension`): identifies
  $\{x \in G \mid x^n \in L\}$ with $\{x \in G \mid o_L(x) \mid n\}$ and deduces
  $|L| \mid |\{x \in G \mid o_L(x) \mid n\}|$.

## Main declarations

- **Power-root loci and power images (`Monoid`, `CommGroup`, `MulEquiv`, `Group`)**:
  - `Monoid.powEqSet`, `Monoid.powEqSet_def`, `Monoid.mem_powEqSet_iff`,
    `Monoid.powEqSet_one_eq_powSolSet`, `Monoid.powEqSet_zero_one`,
    `Monoid.powEqSet_zero_of_ne_one`, `Monoid.powEqSet_one`, `Monoid.powEqSet_prod`,
    `Monoid.natCard_powEqSet_prod`.
  - `Monoid.powImage`, `Monoid.powImage_def`, `Monoid.mem_powImage_iff`,
    `Monoid.mem_powImage_iff_nonempty_powEqSet`, `Monoid.powImage_zero`, `Monoid.powImage_one`,
    `Monoid.one_mem_powImage`, `Monoid.powImage_prod`, `Monoid.natCard_powImage_prod`,
    `Monoid.powImage_pi`, `Monoid.natCard_powImage_pi`,
    `CommGroup.powImage_eq_range_powMonoidHom`.
  - `MulEquiv.image_powEqSet`, `MulEquiv.powEqSetEquiv`, `MulEquiv.powEqSetEquiv_apply`,
    `MulEquiv.powEqSetEquiv_symm_apply`, `MulEquiv.powEqSetEquiv_refl`,
    `MulEquiv.powEqSetEquiv_trans`, `MulEquiv.natCard_powEqSet_eq`.
  - `MulEquiv.image_powImage`, `MulEquiv.powImageEquiv`, `MulEquiv.powImageEquiv_apply`,
    `MulEquiv.powImageEquiv_symm_apply`, `MulEquiv.powImageEquiv_refl`,
    `MulEquiv.powImageEquiv_trans`, `MulEquiv.natCard_powImage_eq`.
  - `Group.orderOf_eq_or_eq_prime_mul_of_pow_eq`,
    `Group.orderOf_eq_or_eq_prime_mul_of_mem_powEqSet`,
    `Group.powEqSet_subset_centralizer`, `Group.natCard_powEqSet_eq_centralizer`,
    `Group.natCard_powEqSet_conj`.
- **Frobenius (1903), Iwasaki / Klyachko--Mkrtchyan, and Snapper (`Group`)**:
  - `Group.gcd_natCard_dvd_natCard_powEqSet_of_mem_center`,
    `Group.gcd_natCard_centralizer_dvd_natCard_powEqSet`.
  - `Group.sum_natCard_powEqSet_subgroup`,
    `Group.natCard_subgroup_dvd_natCard_pow_mem_subgroup`.
  - `Group.sum_natCard_powEqSet_set`,
    `Group.gcd_natCard_dvd_natCard_pow_mem_normalSubset`.
- **Relative-order bridge (`Subgroup`)**:
  - `Subgroup.set_pow_mem_eq_set_relOrder_dvd`,
    `Subgroup.natCard_pow_mem_eq_natCard_relOrder_dvd`,
    `Subgroup.natCard_subgroup_dvd_natCard_relOrder_dvd`.

## References

* Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, arXiv:2603.27026
  (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. General Power-Root Loci and Power Images in Monoids and Groups -/

namespace Monoid

/-- The $n$-th power-root locus $N_{n, l}(M) = \{x \in M \mid x^n = l\}$ of an element $l$ in
a monoid $M$. -/
@[expose]
def powEqSet {M : Type*} [Monoid M] (n : ℕ) (l : M) : Set M := {x : M | x ^ n = l}

/-- Definitional expansion of `Monoid.powEqSet`. -/
theorem powEqSet_def {M : Type*} [Monoid M] (n : ℕ) (l : M) :
    powEqSet n l = {x : M | x ^ n = l} := by rfl

/-- An element $x \in M$ lies in `Monoid.powEqSet n l` if and only if $x^n = l$. -/
@[simp, grind =]
theorem mem_powEqSet_iff {M : Type*} [Monoid M] {n : ℕ} {l x : M} :
    x ∈ powEqSet n l ↔ x ^ n = l := by rfl

/-- At $l = 1$, `Monoid.powEqSet n (1 : M)` coincides with `Monoid.powSolSet n M`. -/
theorem powEqSet_one_eq_powSolSet (n : ℕ) (M : Type*) [Monoid M] :
    powEqSet n (1 : M) = powSolSet n M := by rfl

/-- For $n = 0$ and $l = 1$, $N_{0, 1}(M) = M$. -/
@[simp]
theorem powEqSet_zero_one (M : Type*) [Monoid M] : powEqSet 0 (1 : M) = Set.univ := by
  ext; simp

/-- For $n = 0$ and $l \ne 1$, $N_{0, l}(M) = \emptyset$. -/
theorem powEqSet_zero_of_ne_one {M : Type*} [Monoid M] {l : M} (hl : l ≠ 1) :
    powEqSet 0 l = ∅ := by
  ext; simp [hl.symm]

/-- For $n = 1$, $N_{1, l}(M) = \{l\}$. -/
@[simp]
theorem powEqSet_one {M : Type*} [Monoid M] (l : M) : powEqSet 1 l = {l} := by
  ext; simp

/-- On a direct product of monoids, $N_{n, (l_1, l_2)}(M_1 \times M_2) =
N_{n, l_1}(M_1) \times N_{n, l_2}(M_2)$. -/
theorem powEqSet_prod {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (n : ℕ) (l₁ : M₁) (l₂ : M₂) :
    powEqSet n (l₁, l₂) = powEqSet n l₁ ×ˢ powEqSet n l₂ := by
  ext ⟨x₁, x₂⟩; simp [Prod.ext_iff]

/-- Multiplicativity of `Nat.card` for power-root loci across direct products. -/
theorem natCard_powEqSet_prod {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (n : ℕ) (l₁ : M₁) (l₂ : M₂) :
    Nat.card (powEqSet n (l₁, l₂)) =
      Nat.card (powEqSet n l₁) * Nat.card (powEqSet n l₂) := by
  rw [powEqSet_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powEqSet n l₁) (powEqSet n l₂))

/-- The $n$-th power image $M^n = \{a \in M \mid \exists x \in M,\; x^n = a\}$ of a monoid $M$. -/
@[expose]
def powImage (n : ℕ) (M : Type*) [Monoid M] : Set M := {a : M | ∃ x : M, x ^ n = a}

/-- Definitional expansion of `Monoid.powImage`. -/
theorem powImage_def (n : ℕ) (M : Type*) [Monoid M] :
    powImage n M = {a : M | ∃ x : M, x ^ n = a} := rfl

/-- An element $a \in M$ lies in `Monoid.powImage n M` if and only if $a = x^n$ for some
$x \in M$. -/
@[grind =]
theorem mem_powImage_iff {M : Type*} [Monoid M] {n : ℕ} {a : M} :
    a ∈ powImage n M ↔ ∃ x : M, x ^ n = a := Iff.rfl

/-- An element $a \in M$ lies in `Monoid.powImage n M` if and only if its power-root locus
`Monoid.powEqSet n a` is nonempty. -/
theorem mem_powImage_iff_nonempty_powEqSet {M : Type*} [Monoid M] {n : ℕ} {a : M} :
    a ∈ powImage n M ↔ (powEqSet n a).Nonempty := Iff.rfl

/-- The $0$-th power image of any monoid $M$ is $\{1\}$. -/
@[simp]
theorem powImage_zero (M : Type*) [Monoid M] : powImage 0 M = {1} := by
  ext a; simp [mem_powImage_iff, eq_comm]

/-- The $1$-st power image of any monoid $M$ is `Set.univ`. -/
@[simp]
theorem powImage_one (M : Type*) [Monoid M] : powImage 1 M = Set.univ := by
  ext a; simp [mem_powImage_iff]

/-- The identity $1$ always belongs to `Monoid.powImage n M`. -/
theorem one_mem_powImage (n : ℕ) (M : Type*) [Monoid M] : (1 : M) ∈ powImage n M :=
  ⟨1, one_pow n⟩

/-- On a direct product of monoids, $(M_1 \times M_2)^n = M_1^n \times M_2^n$. -/
theorem powImage_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    powImage n (M₁ × M₂) = powImage n M₁ ×ˢ powImage n M₂ := by
  ext ⟨a₁, a₂⟩
  simp only [mem_powImage_iff, Set.mem_prod, Prod.ext_iff]
  exact ⟨fun ⟨⟨x₁, x₂⟩, h₁, h₂⟩ ↦ ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩,
    fun ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ ↦ ⟨(x₁, x₂), h₁, h₂⟩⟩

/-- Multiplicativity of `Nat.card` for power images across direct products:
$|(M_1 \times M_2)^n| = |M_1^n| \cdot |M_2^n|$. -/
theorem natCard_powImage_prod (n : ℕ) (M₁ M₂ : Type*) [Monoid M₁] [Monoid M₂] :
    Nat.card (powImage n (M₁ × M₂)) = Nat.card (powImage n M₁) * Nat.card (powImage n M₂) := by
  rw [powImage_prod, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.Set.prod (powImage n M₁) (powImage n M₂))

/-- On an indexed product of monoids,
$(\prod_i M_i)^n = \mathrm{Set.pi}\;\mathrm{univ}\;(M_i^n)$. -/
theorem powImage_pi {ι : Type*} (n : ℕ) (M : ι → Type*) [∀ i, Monoid (M i)] :
    powImage n (∀ i, M i) = Set.univ.pi (fun i ↦ powImage n (M i)) := by
  ext f
  simp only [mem_powImage_iff, Set.mem_pi, Set.mem_univ, forall_true_left, funext_iff,
    Pi.pow_apply]
  exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, hx i⟩, fun h ↦
    ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- Multiplicativity of `Nat.card` for power images across finite indexed products:
$|(\prod_i M_i)^n| = \prod_i |M_i^n|$. -/
theorem natCard_powImage_pi {ι : Type*} [Fintype ι] (n : ℕ) (M : ι → Type*)
    [∀ i, Monoid (M i)] :
    Nat.card (powImage n (∀ i, M i)) = ∏ i : ι, Nat.card (powImage n (M i)) := by
  rw [powImage_pi, ← Nat.card_pi]
  exact Nat.card_congr (Equiv.Set.univPi (fun i ↦ powImage n (M i)))

end Monoid

namespace CommGroup

/-- In a commutative group $A$, `Monoid.powImage n A` equals the carrier of the subgroup
`(powMonoidHom n).range`. -/
theorem powImage_eq_range_powMonoidHom (n : ℕ) (A : Type*) [CommGroup A] :
    Monoid.powImage n A = ((powMonoidHom (α := A) n).range : Set A) := by
  ext a; simp [Monoid.mem_powImage_iff]

end CommGroup

namespace MulEquiv

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps $N_{n, l}(M_1)$ onto
$N_{n, e(l)}(M_2)$. -/
theorem image_powEqSet {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (l : M₁) :
    e '' Monoid.powEqSet n l = Monoid.powEqSet n (e l) := by
  ext y
  simp only [Set.mem_image, Monoid.mem_powEqSet_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  · rw [← hxy, ← map_pow, hx]
  · apply e.injective; rw [map_pow, e.apply_symm_apply, hy]

/-- Explicit equivalence $N_{n, l}(M_1) \simeq N_{n, e(l)}(M_2)$ induced by a multiplicative
isomorphism $e : M_1 \simeq_* M_2$. -/
@[expose]
def powEqSetEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (l : M₁) :
    Monoid.powEqSet n l ≃ Monoid.powEqSet n (e l) where
  toFun x := ⟨e x.val, by rw [Monoid.mem_powEqSet_iff, ← map_pow, Monoid.mem_powEqSet_iff.mp
      x.property]⟩
  invFun y := ⟨e.symm y.val, by
    rw [Monoid.mem_powEqSet_iff]
    apply e.injective
    rw [map_pow, e.apply_symm_apply, Monoid.mem_powEqSet_iff.mp y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Forward evaluation of `MulEquiv.powEqSetEquiv` applies the underlying isomorphism $e$. -/
@[simp, grind =]
theorem powEqSetEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (l : M₁) (x : Monoid.powEqSet n l) :
    (e.powEqSetEquiv n l x : M₂) = e x.val := by rfl

/-- Inverse evaluation of `MulEquiv.powEqSetEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powEqSetEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (l : M₁) (y : Monoid.powEqSet n (e l)) :
    ((e.powEqSetEquiv n l).symm y : M₁) = e.symm y.val := by rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powEqSet`. -/
@[simp]
theorem powEqSetEquiv_refl (M : Type*) [Monoid M] (n : ℕ) (l : M) :
    (MulEquiv.refl M).powEqSetEquiv n l = Equiv.refl _ := by rfl

/-- `MulEquiv.powEqSetEquiv` respects composition of monoid isomorphisms. -/
theorem powEqSetEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) (l : M₁) :
    (e₁₂.trans e₂₃).powEqSetEquiv n l =
      (e₁₂.powEqSetEquiv n l).trans (e₂₃.powEqSetEquiv n (e₁₂ l)) := by rfl

/-- Multiplicative isomorphisms preserve the cardinality of power-root loci:
$|N_{n, l}(M_1)| = |N_{n, e(l)}(M_2)|$. -/
theorem natCard_powEqSet_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (l : M₁) :
    Nat.card (Monoid.powEqSet n l) = Nat.card (Monoid.powEqSet n (e l)) :=
  Nat.card_congr (e.powEqSetEquiv n l)

/-- Any multiplicative equivalence $e : M_1 \simeq_* M_2$ maps $M_1^n$ onto $M_2^n$. -/
theorem image_powImage {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    e '' Monoid.powImage n M₁ = Monoid.powImage n M₂ := by
  ext a
  simp only [Set.mem_image, Monoid.mem_powImage_iff]
  refine ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ ↦ ⟨e x, by rw [← map_pow, h]⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm a, ⟨e.symm y, by rw [← map_pow, hy]⟩, e.apply_symm_apply a⟩⟩

/-- Explicit equivalence between $n$-th power images induced by $e : M_1 \simeq_* M_2$. -/
@[expose]
def powImageEquiv {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Monoid.powImage n M₁ ≃ Monoid.powImage n M₂ where
  toFun a := ⟨e a.val, let ⟨x, hx⟩ := a.property; ⟨e x, by rw [← map_pow, hx]⟩⟩
  invFun b := ⟨e.symm b.val, let ⟨y, hy⟩ := b.property; ⟨e.symm y, by rw [← map_pow, hy]⟩⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

/-- Forward evaluation of `MulEquiv.powImageEquiv` applies $e$. -/
@[simp, grind =]
theorem powImageEquiv_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (a : Monoid.powImage n M₁) :
    (e.powImageEquiv n a : M₂) = e a.val := rfl

/-- Inverse evaluation of `MulEquiv.powImageEquiv` applies $e^{-1}$. -/
@[simp, grind =]
theorem powImageEquiv_symm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (n : ℕ) (b : Monoid.powImage n M₂) :
    ((e.powImageEquiv n).symm b : M₁) = e.symm b.val := rfl

/-- The identity monoid isomorphism induces `Equiv.refl` on `Monoid.powImage`. -/
@[simp]
theorem powImageEquiv_refl (M : Type*) [Monoid M] (n : ℕ) :
    (MulEquiv.refl M).powImageEquiv n = Equiv.refl _ := rfl

/-- `MulEquiv.powImageEquiv` respects composition of monoid isomorphisms. -/
@[simp]
theorem powImageEquiv_trans {M₁ M₂ M₃ : Type*} [Monoid M₁] [Monoid M₂] [Monoid M₃]
    (e₁₂ : M₁ ≃* M₂) (e₂₃ : M₂ ≃* M₃) (n : ℕ) :
    (e₁₂.trans e₂₃).powImageEquiv n = (e₁₂.powImageEquiv n).trans (e₂₃.powImageEquiv n) := rfl

/-- Multiplicative isomorphisms preserve the cardinality of $n$-th power images. -/
theorem natCard_powImage_eq {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    Nat.card (Monoid.powImage n M₁) = Nat.card (Monoid.powImage n M₂) :=
  Nat.card_congr (e.powImageEquiv n)

end MulEquiv

namespace Group

/-- If $r$ is prime and $x^r = a$ in a group $G$, then $\mathrm{ord}(x) = \mathrm{ord}(a)$ or
$\mathrm{ord}(x) = r \cdot \mathrm{ord}(a)$. -/
theorem orderOf_eq_or_eq_prime_mul_of_pow_eq {G : Type*} [Group G] {r : ℕ} (hr : r.Prime)
    {x a : G} (hx : x ^ r = a) :
    orderOf x = orderOf a ∨ orderOf x = r * orderOf a := by
  have ha : orderOf a = orderOf x / (orderOf x).gcd r := by
    rw [← hx, orderOf_pow' x hr.ne_zero]
  rcases hr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right (orderOf x) r) with h1 | hr_gcd
  · left; rw [ha, h1, Nat.div_one]
  · right
    have hdvd : r ∣ orderOf x := hr_gcd ▸ Nat.gcd_dvd_left (orderOf x) r
    rw [ha, hr_gcd, Nat.mul_div_cancel' hdvd]

/-- If $r$ is prime and $x \in N_{r, a}(G)$, then $\mathrm{ord}(x) = \mathrm{ord}(a)$ or
$\mathrm{ord}(x) = r \cdot \mathrm{ord}(a)$. -/
theorem orderOf_eq_or_eq_prime_mul_of_mem_powEqSet {G : Type*} [Group G] {r : ℕ} (hr : r.Prime)
    {x a : G} (hx : x ∈ Monoid.powEqSet r a) :
    orderOf x = orderOf a ∨ orderOf x = r * orderOf a :=
  orderOf_eq_or_eq_prime_mul_of_pow_eq hr (Monoid.mem_powEqSet_iff.mp hx)

/-- Every $n$-th root of $l$ in a group $G$ commutes with $l$, and hence lies in the centralizer
$C_G(l) = \mathrm{centralizer}(\{l\})$. -/
theorem powEqSet_subset_centralizer {G : Type*} [Group G] (n : ℕ) (l : G) :
    Monoid.powEqSet n l ⊆ Subgroup.centralizer ({l} : Set G) := by
  intro x hx
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy, ← Monoid.mem_powEqSet_iff.mp hx, ← pow_succ, pow_succ']

/-- Identifying the $n$-th power-root locus $N_{n, l}(G)$ with $N_{n, l}(C_G(l))$ inside the
centralizer $C_G(l)$. -/
theorem natCard_powEqSet_eq_centralizer {G : Type*} [Group G] (n : ℕ) (l : G) :
    Nat.card (Monoid.powEqSet n l) =
      Nat.card (Monoid.powEqSet n
        (⟨l, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩ :
          Subgroup.centralizer ({l} : Set G))) := by
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x, powEqSet_subset_centralizer n l hx⟩,
          Monoid.mem_powEqSet_iff.mpr (Subtype.ext (Monoid.mem_powEqSet_iff.mp hx))⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨y.val, Monoid.mem_powEqSet_iff.mpr (by
          simpa only [Subgroup.coe_pow] using
            congrArg Subtype.val (Monoid.mem_powEqSet_iff.mp hy))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Conjugation preserves the cardinality of power-root loci:
$|N_{n, g l g^{-1}}(G)| = |N_{n, l}(G)|$. -/
theorem natCard_powEqSet_conj {G : Type*} [Group G] (g l : G) (n : ℕ) :
    Nat.card (Monoid.powEqSet n (g * l * g⁻¹)) = Nat.card (Monoid.powEqSet n l) := by
  simpa only [MulAut.conj_apply] using ((MulAut.conj g).natCard_powEqSet_eq n l).symm

/-! ### 2. Frobenius's 1903 Theorem on Solutions to $x^n = l$ -/

section Frobenius1903

open scoped Pointwise

universe u

private lemma natCard_sigma_eq_sum_finset {α : Type*} (s : Finset α) (β : α → Type*)
    [∀ a, Finite (β a)] :
    Nat.card (Σ a : {x // x ∈ s}, β a.val) = ∑ a ∈ s, Nat.card (β a) := by
  classical
  let _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]
  exact Finset.sum_coe_sort s (fun a ↦ Nat.card (β a))

private lemma exists_mul_modEq_one_of_coprime {m q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime m q) :
    ∃ t : ℕ, m * t ≡ 1 [MOD q] := by
  have hbez := Nat.gcd_eq_gcd_ab m q
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Int.toNat (Nat.gcdA m q % (q : ℤ)), ?_⟩
  rw [Nat.ModEq, ← Int.natCast_inj]
  push_cast
  have hnn : 0 ≤ Nat.gcdA m q % (q : ℤ) := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
  rw [Int.toNat_of_nonneg hnn, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have heq : (m : ℤ) * Nat.gcdA m q = 1 - (q : ℤ) * Nat.gcdB m q := by linarith
  rw [heq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod]

private lemma sigma_heq_mk {G : Type u} [Group G] {p n : ℕ} {l : G}
    {u₁ u₂ : {u : G // (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = TauCeti.pPart p l}}
    {s₁ : {s : G // Commute s u₁.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = TauCeti.pFreePart p l}}
    {s₂ : {s : G // Commute s u₂.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = TauCeti.pFreePart p l}}
    (hu : u₁.val = u₂.val) (hs : s₁.val = s₂.val) :
    (⟨u₁, s₁⟩ : Σ u : {u : G // (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = TauCeti.pPart p l},
      {s : G // Commute s u.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = TauCeti.pFreePart p l}) = ⟨u₂, s₂⟩ := by
  have hu' : u₁ = u₂ := Subtype.ext hu
  subst hu'
  exact congrArg (Sigma.mk u₁) (Subtype.ext hs)

private lemma exists_pFree_pPart_sigma_equiv {G : Type u} [Group G] [Finite G]
    {p n : ℕ} (hp : p.Prime) (l : G) :
    Nonempty (Monoid.powEqSet n l ≃
      Σ u : {u : G // (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = TauCeti.pPart p l},
        {s : G // Commute s u.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = TauCeti.pFreePart p l}) := by
  refine ⟨⟨?toFun, ?invFun, ?left, ?right⟩⟩
  · intro x
    have hx0 : orderOf x.val ≠ 0 := (orderOf_pos x.val).ne'
    let s := TauCeti.pFreePart p x.val
    let u := TauCeti.pPart p x.val
    have hcomm : Commute s u := TauCeti.commute_pFreePart_pPart p x.val
    have hs_not : ¬ p ∣ orderOf s := TauCeti.not_dvd_orderOf_pFreePart hp hx0
    have hu_ord : orderOf u = p ^ ((orderOf x.val).factorization p) :=
      TauCeti.orderOf_pPart p x.val
    have hmul_pow : s ^ n * u ^ n = l := by
      rw [← hcomm.mul_pow, TauCeti.pFreePart_mul_pPart, Monoid.mem_powEqSet_iff.mp x.property]
    have hcomm_pow : Commute (s ^ n) (u ^ n) := hcomm.pow_pow n n
    have hsn_not : ¬ p ∣ orderOf (s ^ n) := fun hd ↦ hs_not (hd.trans (orderOf_pow_dvd n))
    have hun_dvd : orderOf (u ^ n) ∣ p ^ ((orderOf x.val).factorization p) :=
      hu_ord ▸ orderOf_pow_dvd n
    have hu_eq : u ^ n = TauCeti.pPart p l := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hun_dvd
      exact TauCeti.eq_pPart hp hcomm_pow hmul_pow hsn_not hk
    have hs_eq : s ^ n = TauCeti.pFreePart p l := by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hun_dvd
      exact TauCeti.eq_pFreePart hp hcomm_pow hmul_pow hsn_not hk
    exact ⟨⟨u, ⟨_, hu_ord⟩, hu_eq⟩, ⟨s, hcomm, hs_not, hs_eq⟩⟩
  · rintro ⟨⟨u, _, hu_pow⟩, ⟨s, hcomm, _, hs_pow⟩⟩
    refine ⟨s * u, ?_⟩
    rw [Monoid.mem_powEqSet_iff, hcomm.mul_pow, hs_pow, hu_pow, TauCeti.pFreePart_mul_pPart]
  · intro x
    exact Subtype.ext (TauCeti.pFreePart_mul_pPart p x.val)
  · rintro ⟨⟨u, ⟨k, hk⟩, _⟩, ⟨s, hcomm, hs_not, _⟩⟩
    have hs' : s = TauCeti.pFreePart p (s * u) := TauCeti.eq_pFreePart hp hcomm rfl hs_not hk
    have hu' : u = TauCeti.pPart p (s * u) := TauCeti.eq_pPart hp hcomm rfl hs_not hk
    exact sigma_heq_mk hu'.symm hs'.symm

private lemma pow_coprime_eq_iff {G : Type u} [Group G] {m p r : ℕ} {l v : G}
    (hp : p.Prime) (hl_ord : orderOf l = p ^ r) (hm_cop : Nat.Coprime m p)
    (k_inv : ℕ) (hk_inv : m * k_inv ≡ 1 [MOD p ^ r])
    (hv_ord : ∃ k : ℕ, orderOf v = p ^ k) :
    v ^ m = l ↔ v = l ^ k_inv := by
  constructor
  · intro hvm
    obtain ⟨k, hk⟩ := hv_ord
    have hm_cop_k : Nat.Coprime m (p ^ k) := hm_cop.pow_right k
    obtain ⟨t, ht⟩ := exists_mul_modEq_one_of_coprime (pow_pos hp.pos k) hm_cop_k
    have hvt : v = l ^ t := by
      have hv1 : v ^ (m * t) = v := by
        calc v ^ (m * t) = v ^ 1 := pow_eq_pow_iff_modEq.mpr (hk ▸ ht)
          _ = v := pow_one v
      rw [← hvm, ← pow_mul, hv1]
    have htm_mod : t * m ≡ k_inv * m [MOD p ^ r] := by
      have h1 : t * m ≡ 1 [MOD p ^ r] := by
        rw [← hl_ord, ← pow_eq_pow_iff_modEq, pow_one, pow_mul, ← hvt, hvm]
      exact h1.trans (by rw [mul_comm]; exact hk_inv.symm)
    have htk : t ≡ k_inv [MOD p ^ r] :=
      Nat.ModEq.cancel_right_of_coprime (hm_cop.pow_right r).symm htm_mod
    rw [hvt]
    exact pow_eq_pow_iff_modEq.mpr (hl_ord ▸ htk)
  · rintro rfl
    rw [← pow_mul]
    calc l ^ (k_inv * m) = l ^ 1 :=
          pow_eq_pow_iff_modEq.mpr (by rw [hl_ord, mul_comm]; exact hk_inv)
      _ = l := pow_one l

private lemma orderOf_eq_pow_add_of_pow_eq {G : Type u} [Group G] {p b r : ℕ} {l' u : G}
    (hp : p.Prime) (hr : 1 ≤ r) (hl'_ord : orderOf l' = p ^ r)
    (hu_ord : ∃ k : ℕ, orderOf u = p ^ k) (hu_pow : u ^ p ^ b = l') :
    orderOf u = p ^ (b + r) := by
  obtain ⟨k, hk⟩ := hu_ord
  have hu_dvd : orderOf u ∣ p ^ (b + r) := by
    rw [orderOf_dvd_iff_pow_eq_one, pow_add, pow_mul, hu_pow, ← hl'_ord, pow_orderOf_eq_one]
  have hk_le : k ≤ b + r := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hk ▸ hu_dvd)
  have hnot_lt : ¬ k < b + r := fun hlt ↦ by
    have hk_le' : k ≤ b + (r - 1) := by omega
    have hu1 : u ^ p ^ (b + (r - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk ▸ pow_dvd_pow p hk_le')
    have hl'1 : l' ^ p ^ (r - 1) = 1 := by
      rw [← hu_pow, ← pow_mul, ← pow_add, hu1]
    have hdvd : p ^ r ∣ p ^ (r - 1) := hl'_ord ▸ orderOf_dvd_of_pow_eq_one hl'1
    have hle : r ≤ r - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  rw [hk, show k = b + r by omega]

private lemma prime_pow_dvd_powEqSet_of_pPart_ne_one {G : Type u} [Group G] [Finite G]
    {p a n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) (ha : p ^ a ∣ n)
    {l : G} (hlp : TauCeti.pPart p l ≠ 1) :
    p ^ a ∣ Nat.card (Monoid.powEqSet n l) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Subgroup G)
  let b := n.factorization p
  let m := ordCompl[p] n
  have hnm : p ^ b * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hab : a ≤ b := (hp.pow_dvd_iff_le_factorization hn0).mp ha
  have hm_cop : Nat.Coprime m p := (Nat.coprime_ordCompl hp hn0).symm
  let l_p := TauCeti.pPart p l
  let l_p' := TauCeti.pFreePart p l
  have hlp_ord : orderOf l_p = p ^ (orderOf l).factorization p := TauCeti.orderOf_pPart p l
  let r := (orderOf l).factorization p
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have h1 : orderOf l_p = 1 := by rw [hlp_ord]; change p ^ r = 1; rw [hr0, pow_zero]
    exact hlp (orderOf_eq_one_iff.mp h1)
  obtain ⟨k_inv, hk_inv⟩ :=
    exists_mul_modEq_one_of_coprime (pow_pos hp.pos r) (hm_cop.pow_right r)
  let l' := l_p ^ k_inv
  have hl'm : l' ^ m = l_p := by
    dsimp [l']
    rw [← pow_mul]
    calc l_p ^ (k_inv * m) = l_p ^ 1 :=
          pow_eq_pow_iff_modEq.mpr (by rw [hlp_ord, mul_comm]; exact hk_inv)
      _ = l_p := pow_one l_p
  have hl'_ord : orderOf l' = p ^ r := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← hlp_ord]; exact orderOf_pow_dvd k_inv
    · rw [← hlp_ord, ← hl'm]; exact orderOf_pow_dvd m
  have hu_iff : ∀ u : G, ((∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = l_p) ↔
      ((∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ p ^ b = l') := fun u ↦ by
    refine ⟨fun ⟨hu_ord, hun⟩ ↦ ⟨hu_ord, ?_⟩, fun ⟨hu_ord, hub⟩ ↦ ⟨hu_ord, ?_⟩⟩
    · obtain ⟨k, hk⟩ := hu_ord
      have hub_ord : ∃ k' : ℕ, orderOf (u ^ p ^ b) = p ^ k' := by
        obtain ⟨k', _, hk'⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ orderOf_pow_dvd (p ^ b))
        exact ⟨k', hk'⟩
      rw [← hnm, pow_mul] at hun
      exact (pow_coprime_eq_iff hp hlp_ord hm_cop k_inv hk_inv hub_ord).mp hun
    · rw [← hnm, pow_mul, hub]; exact hl'm
  let U : Finset G :=
    Finset.univ.filter fun u : G ↦ (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ p ^ b = l'
  have hcard_eq : Nat.card (Monoid.powEqSet n l) =
      ∑ u ∈ U, Nat.card {s : G // Commute s u ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'} := by
    rw [Nat.card_congr (exists_pFree_pPart_sigma_equiv hp l).some]
    have heq : (Σ u : {u : G // (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = l_p},
        {s : G // Commute s u.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'}) ≃
        (Σ u : {u : G // u ∈ U},
          {s : G // Commute s u.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'}) :=
      { toFun := fun ⟨u, s⟩ ↦
          ⟨⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hu_iff u.val).mp u.property⟩⟩, s⟩
        invFun := fun ⟨u, s⟩ ↦ ⟨⟨u.val, (hu_iff u.val).mpr (Finset.mem_filter.mp u.property).2⟩, s⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq, natCard_sigma_eq_sum_finset U
      (fun u ↦ {s : G // Commute s u ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'})]
  rw [hcard_eq]
  let C : Finset (Subgroup G) := U.image Subgroup.zpowers
  have hmaps : ∀ u ∈ U, Subgroup.zpowers u ∈ C :=
    fun u hu ↦ Finset.mem_image_of_mem Subgroup.zpowers hu
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun P hP ↦ ?_
  obtain ⟨u₀, hu₀U, rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨_, hu₀_ord, hu₀_pow⟩ := Finset.mem_filter.mp hu₀U
  have hu₀_eq : orderOf u₀ = p ^ (b + r) :=
    orderOf_eq_pow_add_of_pow_eq hp hr hl'_ord hu₀_ord hu₀_pow
  let P := Subgroup.zpowers u₀
  have hP_cyc : IsCyclic P := inferInstance
  have hP_card : Nat.card P = p ^ (b + r) := by rw [Nat.card_zpowers, hu₀_eq]
  have hfib_mem : ∀ v : G, v ∈ U.filter (fun w ↦ Subgroup.zpowers w = P) ↔
      (v ∈ P ∧ v ^ p ^ b = l') := fun v ↦ by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hvb⟩, hvP⟩
      exact ⟨hvP ▸ Subgroup.mem_zpowers v, hvb⟩
    · rintro ⟨hvP, hvb⟩
      have hvd : orderOf v ∣ p ^ (b + r) := hP_card ▸ P.orderOf_dvd_natCard hvP
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hvd
      have hv_eq : orderOf v = p ^ (b + r) :=
        orderOf_eq_pow_add_of_pow_eq hp hr hl'_ord ⟨k, hk⟩ hvb
      have hcard_le : Nat.card P ≤ Nat.card (Subgroup.zpowers v) := by
        rw [hP_card, Nat.card_zpowers, hv_eq]
      have hvP_eq : Subgroup.zpowers v = P :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hvP) hcard_le
      exact ⟨⟨⟨k, hk⟩, hvb⟩, hvP_eq⟩
  have hconst : ∀ v ∈ U.filter (fun w ↦ Subgroup.zpowers w = P),
      Nat.card {s : G // Commute s v ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'} =
        Nat.card {s : G //
          s ∈ Subgroup.centralizer (P : Set G) ∧ ¬ p ∣ orderOf s ∧ s ^ n = l_p'} := by
    intro v hv
    have hvP : Subgroup.zpowers v = P := (Finset.mem_filter.mp hv).2
    have hcent : Subgroup.centralizer ({v} : Set G) = Subgroup.centralizer (P : Set G) := by
      rw [← hvP, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s ↦ ?_)
    have hcomm_iff : Commute s v ↔ s ∈ Subgroup.centralizer (P : Set G) := by
      rw [← hcent, Subgroup.mem_centralizer_iff]
      exact ⟨fun h _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact h.symm.eq,
        fun h ↦ (h v rfl).symm⟩
    rw [hcomm_iff]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hfib_card : (U.filter fun w ↦ Subgroup.zpowers w = P).card = p ^ b := by
    let _ : CommGroup P := IsCyclic.commGroup
    have hl'P : l' ∈ P := hu₀_pow ▸ Subgroup.pow_mem P (Subgroup.mem_zpowers u₀) (p ^ b)
    have hcard_sol : Nat.card (Monoid.powSolSet (p ^ b) P) = p ^ b :=
      (isCyclic_iff_forall_dvd_natCard_powSolSet.mp hP_cyc) (p ^ b)
        (hP_card ▸ pow_dvd_pow p (Nat.le_add_right b r))
    rw [← hcard_sol, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun v ↦ ⟨(⟨u₀, Subgroup.mem_zpowers u₀⟩ : P)⁻¹ *
            ⟨v.val, ((hfib_mem v.val).mp v.property).1⟩, by
          rw [Monoid.mem_powSolSet_iff, mul_pow, inv_pow]
          apply Subtype.ext
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_pow,
            OneMemClass.coe_one]
          rw [hu₀_pow, ((hfib_mem v.val).mp v.property).2, inv_mul_cancel]⟩
        invFun := fun w ↦ ⟨(u₀ * w.val.val : G),
          (hfib_mem _).mpr ⟨P.mul_mem (Subgroup.mem_zpowers u₀) w.val.property, by
            have hw_pow : w.val ^ p ^ b = 1 := Monoid.mem_powSolSet_iff.mp w.property
            have hpow := congrArg Subtype.val
              (show ((⟨u₀, Subgroup.mem_zpowers u₀⟩ : P) * w.val) ^ p ^ b = ⟨l', hl'P⟩ by
                rw [mul_pow, hw_pow, mul_one]; exact Subtype.ext hu₀_pow)
            simpa only [Subgroup.coe_pow, Subgroup.coe_mul] using hpow⟩⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun w ↦ Subtype.ext (Subtype.ext (by simp)) }
  rw [hfib_card]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p hab) _

private lemma centralizer_conjAct_singleton {G : Type u} [Group G] (g : ConjAct G) (s : G) :
    Subgroup.centralizer ({g • s} : Set G) = g • Subgroup.centralizer ({s} : Set G) := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    Subgroup.mem_centralizer_iff]
  refine ⟨fun hx y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hy]
    have h := congrArg (g⁻¹ • ·) (hx (g • s) rfl)
    simpa only [smul_mul', inv_smul_smul] using h
  · rw [Set.mem_singleton_iff.mp hy]
    have h := congrArg (g • ·) (hx s rfl)
    simpa only [smul_mul', smul_inv_smul] using h

private lemma natCard_powSolSet_centralizer_conjAct_singleton {G : Type u} [Group G]
    (g : ConjAct G) (s : G) (m : ℕ) :
    Nat.card (Monoid.powSolSet m (Subgroup.centralizer ({g • s} : Set G))) =
      Nat.card (Monoid.powSolSet m (Subgroup.centralizer ({s} : Set G))) := by
  rw [centralizer_conjAct_singleton]
  exact ((Subgroup.equivSMul g (Subgroup.centralizer ({s} : Set G))).natCard_powSolSet_eq m).symm

private lemma natCard_orbit_conjAct_elem {G : Type u} [Group G] (s : G) :
    Nat.card (MulAction.orbit (ConjAct G) s) = (Subgroup.centralizer ({s} : Set G)).index := by
  have hcomap : Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) s) = Subgroup.centralizer ({s} : Set G) := by
    ext g
    change ConjAct.toConjAct g • s = s ↔ g ∈ Subgroup.centralizer ({s} : Set G)
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      rw [Set.mem_singleton_iff.mp hy]
      calc s * g = g * s * g⁻¹ * g := by rw [h]
        _ = g * s := by group
    · intro h
      calc g * s * g⁻¹ = s * g * g⁻¹ := by rw [h s rfl]
        _ = s := by group
  have hidx : (Subgroup.comap ConjAct.toConjAct.toMonoidHom
      (MulAction.stabilizer (ConjAct G) s)).index =
      (MulAction.stabilizer (ConjAct G) s).index :=
    Subgroup.index_comap_of_surjective _ ConjAct.toConjAct.surjective
  exact (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) s)).trans
    ((Subgroup.index_eq_card (MulAction.stabilizer (ConjAct G) s)).symm.trans
      (hidx.symm.trans (congrArg Subgroup.index hcomap)))

private lemma dvd_sum_conjAct_elem_invariant {G : Type u} [Group G]
    (S : Finset G) (hS : ∀ (g : ConjAct G), ∀ s ∈ S, g • s ∈ S)
    (f : G → ℕ) (hf : ∀ (g : ConjAct G), ∀ s ∈ S, f (g • s) = f s)
    {d : ℕ} (hdvd : ∀ s ∈ S, d ∣ (Subgroup.centralizer ({s} : Set G)).index * f s) :
    d ∣ ∑ s ∈ S, f s := by
  classical
  let Ω : Finset (MulAction.orbitRel.Quotient (ConjAct G) G) :=
    S.image (Quotient.mk (MulAction.orbitRel (ConjAct G) G))
  have hmaps : ∀ s ∈ S, Quotient.mk (MulAction.orbitRel (ConjAct G) G) s ∈ Ω :=
    fun s hs ↦ Finset.mem_image_of_mem _ hs
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.dvd_sum fun ω hω ↦ ?_
  obtain ⟨s₀, hs₀S, rfl⟩ := Finset.mem_image.mp hω
  let fib := S.filter fun s ↦
    Quotient.mk (MulAction.orbitRel (ConjAct G) G) s =
      Quotient.mk (MulAction.orbitRel (ConjAct G) G) s₀
  have hmem_fib : ∀ s, s ∈ fib ↔ s ∈ MulAction.orbit (ConjAct G) s₀ := fun s ↦ by
    simp only [fib, Finset.mem_filter, Quotient.eq, MulAction.orbitRel_apply]
    exact ⟨fun h ↦ h.2, fun ⟨g, hg⟩ ↦ ⟨hg ▸ hS g s₀ hs₀S, ⟨g, hg⟩⟩⟩
  have hconst : ∀ s ∈ fib, f s = f s₀ := fun s hs ↦ by
    obtain ⟨g, rfl⟩ := (hmem_fib s).mp hs
    exact hf g s₀ hs₀S
  have hcard_fib : fib.card = (Subgroup.centralizer ({s₀} : Set G)).index := by
    rw [← natCard_orbit_conjAct_elem s₀, ← Fintype.card_coe fib, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmem_fib)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hcard_fib]
  exact hdvd s₀ hs₀S

private lemma prime_pow_dvd_powEqSet_of_pPart_eq_one {G : Type u} [Group G] [Finite G]
    {p a n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0) (ha : p ^ a ∣ Nat.gcd n (Nat.card G))
    {l : G} (hl_center : l ∈ Subgroup.center G) (hlp : TauCeti.pPart p l = 1) :
    p ^ a ∣ Nat.card (Monoid.powEqSet n l) := by
  classical
  let _ := Fintype.ofFinite G
  let b := n.factorization p
  let m := ordCompl[p] n
  have hnm : p ^ b * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have ha_n : p ^ a ∣ n := ha.trans (Nat.gcd_dvd_left _ _)
  have ha_G : p ^ a ∣ Nat.card G := ha.trans (Nat.gcd_dvd_right _ _)
  have hab : a ≤ b := (hp.pow_dvd_iff_le_factorization hn0).mp ha_n
  have hm_cop : Nat.Coprime m p := (Nat.coprime_ordCompl hp hn0).symm
  have hlp' : TauCeti.pFreePart p l = l := by
    have h := TauCeti.pFreePart_mul_pPart p l
    rwa [hlp, mul_one] at h
  have hu_iff : ∀ u : G, ((∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = 1) ↔ u ^ p ^ b = 1 := by
    intro u
    constructor
    · rintro ⟨⟨k, hk⟩, hun⟩
      have hd1 : orderOf (u ^ p ^ b) ∣ p ^ k := hk ▸ orderOf_pow_dvd (p ^ b)
      have hd2 : orderOf (u ^ p ^ b) ∣ m :=
        orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, hnm, hun])
      have h1 : orderOf (u ^ p ^ b) ∣ 1 := by
        rw [← (hm_cop.pow_right k).symm.gcd_eq_one]
        exact Nat.dvd_gcd hd1 hd2
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
    · intro hub
      have hd : orderOf u ∣ p ^ b := orderOf_dvd_of_pow_eq_one hub
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact ⟨⟨k, hk⟩, by rw [← hnm, pow_mul, hub, one_pow]⟩
  let S : Finset G := Finset.univ.filter fun s : G ↦ ¬ p ∣ orderOf s ∧ s ^ n = l
  have hcard_eq : Nat.card (Monoid.powEqSet n l) =
      ∑ s ∈ S, Nat.card (Monoid.powSolSet (p ^ b) (Subgroup.centralizer ({s} : Set G))) := by
    rw [Nat.card_congr (exists_pFree_pPart_sigma_equiv hp l).some]
    have heq_swap : (Σ u : {u : G // (∃ k : ℕ, orderOf u = p ^ k) ∧ u ^ n = TauCeti.pPart p l},
        {s : G // Commute s u.val ∧ ¬ p ∣ orderOf s ∧ s ^ n = TauCeti.pFreePart p l}) ≃
        (Σ s : {s : G // s ∈ S},
          Monoid.powSolSet (p ^ b) (Subgroup.centralizer ({s.val} : Set G))) :=
      { toFun := fun ⟨u, s⟩ ↦
          ⟨⟨s.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.property.2.1, s.property.2.2.trans
              hlp'⟩⟩,
          ⟨⟨u.val, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
            rw [Set.mem_singleton_iff.mp hy]
            exact s.property.1.eq⟩,
            Monoid.mem_powSolSet_iff.mpr (Subtype.ext ((hu_iff u.val).mp
              ⟨u.property.1, u.property.2.trans hlp⟩))⟩⟩
        invFun := fun ⟨s, u⟩ ↦
          have hu_prop := (hu_iff u.val.val).mpr (by
            simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using
              congrArg Subtype.val (Monoid.mem_powSolSet_iff.mp u.property))
          have hcomm : Commute s.val u.val.val :=
            (Subgroup.mem_centralizer_iff.mp u.val.property) s.val rfl
          ⟨⟨u.val.val, hu_prop.1, hu_prop.2.trans hlp.symm⟩,
            ⟨s.val, hcomm, (Finset.mem_filter.mp s.property).2.1,
              (Finset.mem_filter.mp s.property).2.2.trans hlp'.symm⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr heq_swap,
      natCard_sigma_eq_sum_finset S (fun s ↦ Monoid.powSolSet (p ^ b)
        (Subgroup.centralizer ({s} : Set G)))]
  rw [hcard_eq]
  have hS_inv : ∀ (g : ConjAct G), ∀ s ∈ S, g • s ∈ S := fun g s hs ↦ by
    obtain ⟨_, hs_ord, hs_pow⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [ConjAct.smul_def, ← MulAut.conj_apply, (MulAut.conj _).orderOf_eq]; exact hs_ord
    · rw [ConjAct.smul_def, conj_pow, hs_pow]
      exact (Subgroup.mem_center_iff.mp hl_center _).symm ▸ by group
  refine dvd_sum_conjAct_elem_invariant S hS_inv
    (fun s ↦ Nat.card (Monoid.powSolSet (p ^ b) (Subgroup.centralizer ({s} : Set G))))
    (fun g s _ ↦ natCard_powSolSet_centralizer_conjAct_singleton g s (p ^ b)) fun s _ ↦ ?_
  have hgcd := Group.gcd_natCard_dvd_natCard_powSolSet (G := Subgroup.centralizer ({s} : Set G))
    (p ^ b)
  have hmul := mul_dvd_mul_left (Subgroup.centralizer ({s} : Set G)).index hgcd
  rw [← Nat.gcd_mul_left, mul_comm (Subgroup.centralizer ({s} : Set G)).index
    (Nat.card (Subgroup.centralizer ({s} : Set G))), Subgroup.card_mul_index] at hmul
  have hpa_gcd : p ^ a ∣
      Nat.gcd ((Subgroup.centralizer ({s} : Set G)).index * p ^ b) (Nat.card G) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (pow_dvd_pow p hab) _) ha_G
  exact hpa_gcd.trans hmul

/-- **Frobenius's 1903 theorem, central case**: if $l \in Z(G)$ lies in the center of a finite
group $G$, then $\gcd(n, |G|)$ divides $|N_{n, l}(G)|$ for every $n \in \mathbb{N}$. -/
theorem gcd_natCard_dvd_natCard_powEqSet_of_mem_center {G : Type u} [Group G] [Finite G]
    (n : ℕ) {l : G} (hl : l ∈ Subgroup.center G) :
    Nat.gcd n (Nat.card G) ∣ Nat.card (Monoid.powEqSet n l) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · by_cases hl1 : l = 1
    · subst hl1
      rw [Nat.gcd_zero_left, Monoid.powEqSet_zero_one, Nat.card_coe_set_eq, Set.ncard_univ]
    · rw [Monoid.powEqSet_zero_of_ne_one hl1, Nat.card_coe_set_eq, Set.ncard_empty]
      exact dvd_zero _
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp ha
    by_cases hlp : TauCeti.pPart p l = 1
    · exact prime_pow_dvd_powEqSet_of_pPart_eq_one hp hn_pos.ne' ha hl hlp
    · exact prime_pow_dvd_powEqSet_of_pPart_ne_one hp hn_pos.ne'
        (ha.trans (Nat.gcd_dvd_left _ _)) hlp

/-- **Frobenius's 1903 theorem**: in any finite group $G$, for every $n \in \mathbb{N}$ and
$l \in G$, $\gcd(n, |C_G(l)|)$ divides $|N_{n, l}(G)| = |\{x \in G \mid x^n = l\}|$. -/
theorem gcd_natCard_centralizer_dvd_natCard_powEqSet {G : Type u} [Group G] [Finite G]
    (n : ℕ) (l : G) :
    Nat.gcd n (Nat.card (Subgroup.centralizer ({l} : Set G))) ∣
      Nat.card (Monoid.powEqSet n l) := by
  rw [natCard_powEqSet_eq_centralizer n l]
  refine gcd_natCard_dvd_natCard_powEqSet_of_mem_center n ?_
  rw [Subgroup.mem_center_iff]
  intro y
  exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.property).eq

end Frobenius1903

/-! ### 3. Iwasaki / Klyachko--Mkrtchyan Subgroup Root-Sum Divisibility -/

section IwasakiSubgroup

universe u

/-- In a finite group $G$, the cardinality of $\{x \in G \mid x^n \in L\}$ for any subgroup
$L \le G$ equals the sum $\sum_{l \in L} |N_{n, l}(G)|$. -/
theorem sum_natCard_powEqSet_subgroup {G : Type*} [Group G] [Finite G]
    (L : Subgroup G) [Fintype L] (n : ℕ) :
    (∑ l : L, Nat.card (Monoid.powEqSet n (l : G))) = Nat.card {x : G | x ^ n ∈ L} := by
  classical
  let _ := Fintype.ofFinite G
  let S : Finset G := Finset.univ.filter fun x : G ↦ x ^ n ∈ L
  have hS_card : Nat.card {x : G | x ^ n ∈ L} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [hS_card, Finset.card_eq_sum_ones]
  have hmaps : ∀ x ∈ S,
      (if h : x ^ n ∈ L then (⟨x ^ n, h⟩ : L) else 1) ∈ (Finset.univ : Finset L) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfib : (S.filter fun x ↦ (if h : x ^ n ∈ L then (⟨x ^ n, h⟩ : L) else 1) = l).card =
      Nat.card (Monoid.powEqSet n (l : G)) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val, by
          obtain ⟨hxS, hxeq⟩ := Finset.mem_filter.mp x.property
          have hxL : x.val ^ n ∈ L := (Finset.mem_filter.mp hxS).2
          rw [dite_eq_left hxL] at hxeq
          exact congrArg Subtype.val hxeq⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Monoid.mem_powEqSet_iff.mp x.property]; exact l.property⟩,
            by have hxL : x.val ^ n ∈ L := by
                 rw [Monoid.mem_powEqSet_iff.mp x.property]; exact l.property
               rw [dite_eq_left hxL]
               exact Subtype.ext (Monoid.mem_powEqSet_iff.mp x.property)⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simpa only [Finset.card_eq_sum_ones] using hfib.symm

/-- **Iwasaki (1982) / Klyachko--Mkrtchyan (2014) theorem**: for any subgroup $L \le G$ of a
finite group $G$ and any $n \in \mathbb{N}$, $|L|$ divides
$|\{x \in G \mid x^n \in L\}| = \sum_{l \in L} |N_{n, l}(G)|$. -/
theorem natCard_subgroup_dvd_natCard_pow_mem_subgroup {G : Type u} [Group G] [Finite G]
    (L : Subgroup G) (n : ℕ) :
    Nat.card L ∣ Nat.card {x : G | x ^ n ∈ L} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : {x : G | x ^ 0 ∈ L} = Set.univ := by ext; simp [L.one_mem]
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ]
    exact L.card_subgroup_dvd_card
  · classical
    let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite (G ⧸ L)
    let Y := Fin n → G ⧸ L
    let σ : Y → Y := fun y i ↦ y ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    let S := {p : G × Y // p.1 • p.2 = σ p.2}
    have hσ_smul : ∀ (g : G) (y : Y), g • σ y = σ (g • y) := fun _ _ ↦ rfl
    have hind : ∀ (g : G) (y : Y), g • y = σ y →
        ∀ k : ℕ, (g ^ k) • y ⟨0, hn⟩ = y ⟨k % n, Nat.mod_lt k hn⟩ := by
      intro g y hy k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : g • y ⟨k % n, Nat.mod_lt k hn⟩ = y ⟨(k % n + 1) % n, Nat.mod_lt _ hn⟩ :=
          congrFun hy ⟨k % n, Nat.mod_lt k hn⟩
        have hmod : (k % n + 1) % n = (k + 1) % n := by simp [Nat.add_mod]
        rw [pow_succ', mul_smul, ih, hstep]
        simp only [hmod]
    have hway1 : Nat.card S = L.index * Nat.card {x : G | x ^ n ∈ L} := by
      let S1 := {p : G × (G ⧸ L) // (p.1 ^ n) • p.2 = p.2}
      have heq1 : S ≃ S1 :=
        { toFun := fun ⟨⟨g, y⟩, hy⟩ ↦ ⟨⟨g, y ⟨0, hn⟩⟩, by
            simpa only [Nat.mod_self] using hind g y hy n⟩
          invFun := fun ⟨⟨g, q⟩, hq⟩ ↦ ⟨⟨g, fun i : Fin n ↦ (g ^ i.val) • q⟩, funext fun i ↦ by
            have hpow_mul : ∀ m : ℕ, (g ^ (n * m)) • q = q := fun m ↦ by
              induction m with
              | zero => simp
              | succ m ih => rw [Nat.mul_succ, pow_add, mul_smul, hq, ih]
            have hpow_mod : ∀ k : ℕ, (g ^ k) • q = (g ^ (k % n)) • q := fun k ↦ by
              conv_lhs => rw [← Nat.mod_add_div k n, pow_add, mul_smul, hpow_mul]
            change g • ((g ^ i.val) • q) = (g ^ ((i.val + 1) % n)) • q
            rw [← mul_smul, ← pow_succ', hpow_mod]⟩
          left_inv := fun ⟨⟨g, y⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ by
            have hi := hind g y hy i.val
            simpa only [Nat.mod_eq_of_lt i.isLt] using hi))
          right_inv := fun ⟨⟨g, q⟩, hq⟩ ↦ Subtype.ext (Prod.ext rfl (by simp)) }
      let rep : (G ⧸ L) → G := fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
      have hrep : ∀ q : G ⧸ L, (rep q : G ⧸ L) = q :=
        fun q ↦ Classical.choose_spec (QuotientGroup.mk_surjective q)
      have heq2 : S1 ≃ (G ⧸ L) × {x : G | x ^ n ∈ L} :=
        { toFun := fun ⟨⟨g, q⟩, hq⟩ ↦
            ⟨q, (rep q)⁻¹ * g * rep q, by
              have hconj : ((rep q)⁻¹ * g * rep q) ^ n = (rep q)⁻¹ * g ^ n * rep q := by
                simpa only [inv_inv] using (conj_pow (i := n) (a := (rep q)⁻¹) (b := g))
              rw [Set.mem_ofPred_eq, hconj]
              have hsm : (rep q : G ⧸ L) = ((g ^ n * rep q : G) : G ⧸ L) := by
                rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, hrep q]
                exact hq.symm
              simpa only [mul_assoc] using QuotientGroup.eq.mp hsm⟩
          invFun := fun ⟨q, x⟩ ↦
            ⟨⟨rep q * x.val * (rep q)⁻¹, q⟩, by
              have hmem : (rep q)⁻¹ * (rep q * x.val ^ n * (rep q)⁻¹ * rep q) ∈ L := by
                simpa only [inv_mul_cancel_right, inv_mul_cancel_left] using
                  Set.mem_ofPred_eq.mp x.property
              have heq_q : ((rep q * x.val ^ n * (rep q)⁻¹ * rep q : G) : G ⧸ L) =
                  (rep q : G ⧸ L) :=
                (QuotientGroup.eq.mpr hmem).symm
              rw [conj_pow]
              simpa only [← smul_eq_mul, ← MulAction.Quotient.smul_mk, hrep q] using heq_q⟩
          left_inv := fun ⟨⟨g, q⟩, hq⟩ ↦ Subtype.ext (Prod.ext (by group) rfl)
          right_inv := fun ⟨q, x⟩ ↦ Prod.ext rfl (Subtype.ext (by group)) }
      rw [Nat.card_congr (heq1.trans heq2), Nat.card_prod, ← Subgroup.index_eq_card]
    have heq_S_fib : S ≃ Σ y : Y, {g : G // g • y = σ y} :=
      { toFun := fun ⟨⟨g, y⟩, hy⟩ ↦ ⟨y, ⟨g, hy⟩⟩
        invFun := fun ⟨y, ⟨g, hg⟩⟩ ↦ ⟨⟨g, y⟩, hg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hway2 : Nat.card G ∣ Nat.card S := by
      rw [Nat.card_congr heq_S_fib,
        Nat.card_eq_fintype_card (α := Σ y : Y, {g : G // g • y = σ y}), Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card]
      let Ω : Finset (MulAction.orbitRel.Quotient G Y) :=
        Finset.univ.image (Quotient.mk (MulAction.orbitRel G Y))
      have hmaps : ∀ y ∈ (Finset.univ : Finset Y),
          Quotient.mk (MulAction.orbitRel G Y) y ∈ Ω :=
        fun y _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ y)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.dvd_sum fun ω hω ↦ ?_
      obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hω
      let fib : Finset Y := Finset.univ.filter fun y ↦
        Quotient.mk (MulAction.orbitRel G Y) y = Quotient.mk (MulAction.orbitRel G Y) y₀
      have hmem_fib : ∀ y : Y, y ∈ fib ↔ y ∈ MulAction.orbit G y₀ := fun y ↦ by
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq,
          MulAction.orbitRel_apply]
      by_cases hex : ∃ g₀ : G, g₀ • y₀ = σ y₀
      · obtain ⟨g₀, hg₀⟩ := hex
        have hconst : ∀ y ∈ fib, Nat.card {g : G // g • y = σ y} =
            Nat.card (MulAction.stabilizer G y₀) := fun y hy ↦ by
          obtain ⟨h, rfl⟩ := (hmem_fib y).mp hy
          refine Nat.card_congr
            { toFun := fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * h⁻¹ * g * h, by
                rw [MulAction.mem_stabilizer_iff]
                calc (g₀⁻¹ * h⁻¹ * g * h) • y₀ = g₀⁻¹ • h⁻¹ • (g • (h • y₀)) := by
                      simp only [mul_smul]
                  _ = g₀⁻¹ • h⁻¹ • (σ (h • y₀)) := by rw [hg]
                  _ = g₀⁻¹ • h⁻¹ • (h • σ y₀) := by rw [← hσ_smul]
                  _ = g₀⁻¹ • (g₀ • y₀) := by rw [inv_smul_smul, hg₀]
                  _ = y₀ := inv_smul_smul _ _⟩
              invFun := fun ⟨k, hk⟩ ↦ ⟨h * g₀ * k * h⁻¹, by
                have hky : k • y₀ = y₀ := MulAction.mem_stabilizer_iff.mp hk
                calc (h * g₀ * k * h⁻¹) • (h • y₀) = h • g₀ • k • (h⁻¹ • (h • y₀)) := by
                      simp only [mul_smul]
                  _ = h • g₀ • y₀ := by rw [inv_smul_smul, hky]
                  _ = h • σ y₀ := by rw [hg₀]
                  _ = σ (h • y₀) := hσ_smul h y₀⟩
              left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (by group)
              right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (by group) }
        have hfib_card : fib.card = (MulAction.stabilizer G y₀).index := by
          rw [← Fintype.card_coe fib, ← Nat.card_eq_fintype_card,
            Nat.card_congr (Equiv.subtypeEquivRight hmem_fib),
            Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G y₀), Subgroup.index_eq_card]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hfib_card, mul_comm,
          Subgroup.card_mul_index]
      · have hzero : ∀ y ∈ fib, Nat.card {g : G // g • y = σ y} = 0 := fun y hy ↦ by
          obtain ⟨h, rfl⟩ := (hmem_fib y).mp hy
          have hemp : IsEmpty {g : G // g • (h • y₀) = σ (h • y₀)} := ⟨fun ⟨g, hg⟩ ↦ hex
            ⟨h⁻¹ * g * h, by
              rw [mul_smul, mul_smul, hg, ← hσ_smul, inv_smul_smul]⟩⟩
          exact Nat.card_of_isEmpty
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        exact dvd_zero _
    rw [hway1, ← Subgroup.card_mul_index L, mul_comm (Nat.card L) L.index] at hway2
    exact (Nat.mul_dvd_mul_iff_left Subgroup.index_pos).mp hway2

end IwasakiSubgroup

/-! ### 4. Snapper's Normal-Subset Root-Sum Divisibility -/

section SnapperNormalSubset

universe u

/-- In a finite group $G$, the cardinality of $\{x \in G \mid x^n \in L\}$ for any subset
$L \subseteq G$ equals $\sum_{l \in L} |N_{n, l}(G)|$. -/
theorem sum_natCard_powEqSet_set {G : Type*} [Group G] [Finite G]
    (L : Set G) [Fintype L] (n : ℕ) :
    (∑ l ∈ L.toFinset, Nat.card (Monoid.powEqSet n l)) = Nat.card {x : G | x ^ n ∈ L} := by
  classical
  let _ := Fintype.ofFinite G
  let S : Finset G := Finset.univ.filter fun x : G ↦ x ^ n ∈ L
  have hS_card : Nat.card {x : G | x ^ n ∈ L} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [hS_card, Finset.card_eq_sum_ones]
  have hmaps : ∀ x ∈ S, x ^ n ∈ L.toFinset := fun x hx ↦
    Set.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hfib : (S.filter fun x ↦ x ^ n = l).card = Nat.card (Monoid.powEqSet n l) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val, Monoid.mem_powEqSet_iff.mpr (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Monoid.mem_powEqSet_iff.mp x.property]; exact Set.mem_toFinset.mp hl⟩,
            Monoid.mem_powEqSet_iff.mp x.property⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simpa only [Finset.card_eq_sum_ones] using hfib.symm

/-- **Snapper's theorem (1969)**: for any conjugation-invariant subset $L \subseteq G$ of a
finite group $G$ and any $n \in \mathbb{N}$, $\gcd(n, |G|)$ divides
$|\{x \in G \mid x^n \in L\}| = \sum_{l \in L} |N_{n, l}(G)|$. -/
theorem gcd_natCard_dvd_natCard_pow_mem_normalSubset {G : Type u} [Group G] [Finite G]
    {L : Set G} (hL : ∀ g : G, ∀ l ∈ L, g * l * g⁻¹ ∈ L) (n : ℕ) :
    Nat.gcd n (Nat.card G) ∣ Nat.card {x : G | x ^ n ∈ L} := by
  classical
  let _ := Fintype.ofFinite L
  rw [← sum_natCard_powEqSet_set L n]
  have hL_inv : ∀ (g : ConjAct G), ∀ l ∈ L.toFinset, g • l ∈ L.toFinset := fun g l hl ↦ by
    rw [Set.mem_toFinset, ConjAct.smul_def]
    exact hL (ConjAct.ofConjAct g) l (Set.mem_toFinset.mp hl)
  refine dvd_sum_conjAct_elem_invariant L.toFinset hL_inv
    (fun l ↦ Nat.card (Monoid.powEqSet n l))
    (fun g l _ ↦ by rw [ConjAct.smul_def, natCard_powEqSet_conj]) fun l _ ↦ ?_
  have h1 := gcd_natCard_centralizer_dvd_natCard_powEqSet n l
  have hmul := mul_dvd_mul_left (Subgroup.centralizer ({l} : Set G)).index h1
  rw [← Nat.gcd_mul_left, mul_comm (Subgroup.centralizer ({l} : Set G)).index
    (Nat.card (Subgroup.centralizer ({l} : Set G))), Subgroup.card_mul_index] at hmul
  exact (Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    (Nat.gcd_dvd_right _ _)).trans hmul

end SnapperNormalSubset

end Group

/-! ### 5. Relative-Order Root-Sum Bridge -/

namespace Subgroup

section RelativeOrderBridge

variable {G : Type*} [Group G]

/-- Set-level equivalence $\{x \in G \mid x^n \in L\} = \{x \in G \mid o_L(x) \mid n\}$
expressed using `Subgroup.relOrder`. -/
theorem set_pow_mem_eq_set_relOrder_dvd (L : Subgroup G) (n : ℕ) :
    {x : G | x ^ n ∈ L} = {x : G | L.relOrder x ∣ n} := by
  ext x; exact L.pow_mem_iff_relOrder_dvd x n

/-- Counting equivalence $|\{x \in G \mid x^n \in L\}| = |\{x \in G \mid o_L(x) \mid n\}|$. -/
theorem natCard_pow_mem_eq_natCard_relOrder_dvd (L : Subgroup G) (n : ℕ) :
    Nat.card {x : G | x ^ n ∈ L} = Nat.card {x : G | L.relOrder x ∣ n} := by
  rw [set_pow_mem_eq_set_relOrder_dvd]

/-- Relative-order form of Iwasaki's / Klyachko--Mkrtchyan's divisibility theorem:
$|L| \mid |\{x \in G \mid o_L(x) \mid n\}|$. -/
theorem natCard_subgroup_dvd_natCard_relOrder_dvd [Finite G] (L : Subgroup G) (n : ℕ) :
    Nat.card L ∣ Nat.card {x : G | L.relOrder x ∣ n} := by
  rw [← natCard_pow_mem_eq_natCard_relOrder_dvd]
  exact Group.natCard_subgroup_dvd_natCard_pow_mem_subgroup L n

end RelativeOrderBridge

end Subgroup

/-! ### 6. Concrete Non-Vacuous Witnesses on $S_3$ and $D_4$ -/

namespace Group

section Witnesses

private lemma natCard_powEqSet_eq_card_filter {M : Type*} [Monoid M] [Fintype M]
    (n : ℕ) (l : M) [DecidablePred fun x : M ↦ x ^ n = l] :
    Nat.card (Monoid.powEqSet n l) = (Finset.univ.filter fun x : M ↦ x ^ n = l).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext; simp

private lemma natCard_centralizer_eq_card_filter {G : Type*} [Group G] [Fintype G]
    (l : G) [DecidablePred fun x : G ↦ x * l = l * x] :
    Nat.card (Subgroup.centralizer ({l} : Set G)) =
      (Finset.univ.filter fun x : G ↦ x * l = l * x).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext x
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ (h l rfl).symm, fun h _ hy ↦ by rw [hy]; exact h.symm⟩

private lemma natCard_pred_eq_card_filter {G : Type*} [Fintype G]
    (P : G → Prop) [DecidablePred P] :
    Nat.card {x : G | P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1

private lemma mem_zpowers_iff_exists_fin {G : Type*} [Group G] {g : G} {k : ℕ}
    (hk : 0 < k) (hgk : g ^ k = 1) (x : G) :
    x ∈ Subgroup.zpowers g ↔ ∃ i : Fin k, x = g ^ i.val := by
  constructor
  · intro hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hmod_nn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hk.ne')
    have hmod_lt : (m % (k : ℤ)).toNat < k := by
      have := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hk)
      omega
    refine ⟨⟨(m % (k : ℤ)).toNat, hmod_lt⟩, ?_⟩
    have hm : m = (k : ℤ) * (m / (k : ℤ)) + (m % (k : ℤ)) := (Int.mul_ediv_add_emod m k).symm
    conv_lhs => rw [hm, zpow_add, zpow_mul, zpow_natCast, hgk, one_zpow, one_mul]
    rw [← zpow_natCast, Int.ofNat_toNat, max_eq_left hmod_nn]
  · rintro ⟨i, rfl⟩
    exact Subgroup.npow_mem_zpowers g i.val

private lemma orderOf_eq_two_iff {G : Type*} [Monoid G] {x : G} :
    orderOf x = 2 ↔ x ≠ 1 ∧ x ^ 2 = 1 := by
  rw [orderOf_eq_iff (by omega)]
  constructor
  · rintro ⟨hx2, hm⟩
    exact ⟨by simpa using hm 1 (by omega) (by omega), hx2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨hx2, fun m hm2 _ ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    simpa using hx1

/-- Concrete non-vacuous witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ (non-abelian of order
$6$): verifies Frobenius's 1903 centralizer gcd divisibility for a $3$-cycle and a transposition,
Iwasaki's subgroup divisibility for the order-$3$ subgroup ($6$ square roots and $3$ cube roots),
Snapper's divisibility on the conjugacy class of transpositions, and relative-order behavior. -/
private theorem frobeniusRoots_perm_fin_three_witness :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let L : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c
    let K : Set (Equiv.Perm (Fin 3)) := {x | orderOf x = 2}
    (c * t ≠ t * c) ∧
    (Nat.card (Subgroup.centralizer ({c} : Set (Equiv.Perm (Fin 3)))) = 3 ∧
      Nat.card (Monoid.powEqSet 2 c) = 1) ∧
    (Nat.card (Subgroup.centralizer ({t} : Set (Equiv.Perm (Fin 3)))) = 2 ∧
      Nat.card (Monoid.powEqSet 3 t) = 1) ∧
    (Nat.card L = 3 ∧ Nat.card {x : Equiv.Perm (Fin 3) | x ^ 2 ∈ L} = 6 ∧
      Nat.card {x : Equiv.Perm (Fin 3) | x ^ 3 ∈ L} = 3) ∧
    ((∀ g : Equiv.Perm (Fin 3), ∀ l ∈ K, g * l * g⁻¹ ∈ K) ∧
      Nat.card {x : Equiv.Perm (Fin 3) | x ^ 3 ∈ K} = 3) ∧
    (L.relOrder c = 1 ∧ L.relOrder t = 2) := by
  intro c t L K
  have hc3 : c ^ 3 = 1 := by decide
  have hc_ord : orderOf c = 3 := orderOf_eq_iff (by omega) |>.mpr ⟨hc3, fun m hm3 _ ↦ by
    interval_cases m <;> decide⟩
  have hL_card : Nat.card L = 3 := by rw [Nat.card_zpowers, hc_ord]
  have hmemL : ∀ x : Equiv.Perm (Fin 3), x ∈ L ↔ x = 1 ∨ x = c ∨ x = c ^ 2 := fun x ↦ by
    rw [show L = Subgroup.zpowers c from rfl, mem_zpowers_iff_exists_fin (by omega) hc3]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have hK_iff : ∀ x : Equiv.Perm (Fin 3), x ∈ K ↔ x ≠ 1 ∧ x ^ 2 = 1 := fun x ↦
    orderOf_eq_two_iff
  refine ⟨by decide, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hL_card, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [natCard_centralizer_eq_card_filter]; decide
  · rw [natCard_powEqSet_eq_card_filter]; decide
  · rw [natCard_centralizer_eq_card_filter]; decide
  · rw [natCard_powEqSet_eq_card_filter]; decide
  · have hset : {x : Equiv.Perm (Fin 3) | x ^ 2 ∈ L} =
        {x : Equiv.Perm (Fin 3) | x ^ 2 = 1 ∨ x ^ 2 = c ∨ x ^ 2 = c ^ 2} := by
      ext x; exact hmemL (x ^ 2)
    rw [hset, natCard_pred_eq_card_filter]; decide
  · have hset : {x : Equiv.Perm (Fin 3) | x ^ 3 ∈ L} =
        {x : Equiv.Perm (Fin 3) | x ^ 3 = 1 ∨ x ^ 3 = c ∨ x ^ 3 = c ^ 2} := by
      ext x; exact hmemL (x ^ 3)
    rw [hset, natCard_pred_eq_card_filter]; decide
  · intro g l hl
    dsimp only [K] at hl ⊢
    rw [Set.mem_ofPred_eq] at hl ⊢
    rw [← MulAut.conj_apply g l, (MulAut.conj g).orderOf_eq]
    exact hl
  · have hset : {x : Equiv.Perm (Fin 3) | x ^ 3 ∈ K} =
        {x : Equiv.Perm (Fin 3) | x ^ 3 ≠ 1 ∧ (x ^ 3) ^ 2 = 1} := by
      ext x; exact hK_iff (x ^ 3)
    rw [hset, natCard_pred_eq_card_filter]; decide
  · rw [Subgroup.relOrder_eq_one_iff]; exact Subgroup.mem_zpowers c
  · have ht2 : t ^ 2 ∈ L := by
      rw [show t ^ 2 = 1 from by decide]
      exact L.one_mem
    have hdvd : L.relOrder t ∣ 2 := (L.pow_mem_iff_relOrder_dvd t 2).mp ht2
    have hpos : 0 < L.relOrder t := L.relOrder_pos_iff.mpr ⟨2, by omega, ht2⟩
    have hne1 : L.relOrder t ≠ 1 := by
      intro h1
      have htL : t ∈ L := L.relOrder_eq_one_iff.mp h1
      rw [hmemL] at htL
      exact absurd htL (by decide)
    have hle : L.relOrder t ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Concrete non-vacuous witness on $D_4 = \mathrm{DihedralGroup}\ 4$ (non-abelian of order $8$
with nontrivial center $\{1, r^2\}$): verifies Frobenius's 1903 theorem at the nontrivial central
involution $r^2$ ($|C_{D_4}(r^2)| = 8$, $|N_{2, r^2}(D_4)| = 2$) and the non-central reflection
$s$ ($|C_{D_4}(s)| = 4$, $|N_{2, s}(D_4)| = 0$, $|N_{3, s}(D_4)| = 1$), Iwasaki's theorem for the
non-normal subgroup $\langle s \rangle$ of order $2$ (with $6$ square roots into
$\langle s \rangle$) and the normal subgroup $\langle r \rangle$ of order $4$, Snapper's
theorem on the conjugacy class $\{r, r^3\}$, and relative orders
$o_{\langle r^2 \rangle}(r) = 2 < 4 = \mathrm{ord}(r)$ and $o_{\langle s \rangle}(r) = 4$. -/
private theorem frobeniusRoots_dihedral_four_witness :
    let r1 : DihedralGroup 4 := DihedralGroup.r 1
    let r2 : DihedralGroup 4 := DihedralGroup.r 2
    let s0 : DihedralGroup 4 := DihedralGroup.sr 0
    let Ls : Subgroup (DihedralGroup 4) := Subgroup.zpowers s0
    let Lr : Subgroup (DihedralGroup 4) := Subgroup.zpowers r1
    let Lz : Subgroup (DihedralGroup 4) := Subgroup.zpowers r2
    let K : Set (DihedralGroup 4) := {DihedralGroup.r 1, DihedralGroup.r 3}
    (r1 * s0 ≠ s0 * r1) ∧
    (Nat.card (Subgroup.centralizer ({r2} : Set (DihedralGroup 4))) = 8 ∧
      Nat.card (Monoid.powEqSet 2 r2) = 2) ∧
    (Nat.card (Subgroup.centralizer ({s0} : Set (DihedralGroup 4))) = 4 ∧
      Nat.card (Monoid.powEqSet 2 s0) = 0 ∧
      Nat.card (Monoid.powEqSet 3 s0) = 1) ∧
    (Nat.card Ls = 2 ∧ Nat.card {x : DihedralGroup 4 | x ^ 2 ∈ Ls} = 6) ∧
    (Nat.card Lr = 4 ∧ Nat.card {x : DihedralGroup 4 | x ^ 2 ∈ Lr} = 8) ∧
    ((∀ g : DihedralGroup 4, ∀ l ∈ K, g * l * g⁻¹ ∈ K) ∧
      Nat.card {x : DihedralGroup 4 | x ^ 3 ∈ K} = 2) ∧
    (Lz.relOrder r1 = 2 ∧ Ls.relOrder r1 = 4) := by
  intro r1 r2 s0 Ls Lr Lz K
  have hr1_4 : r1 ^ 4 = 1 := by decide
  have hs0_2 : s0 ^ 2 = 1 := by decide
  have hr2_2 : r2 ^ 2 = 1 := by decide
  have hLs_card : Nat.card Ls = 2 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have hLr_card : Nat.card Lr = 4 := by rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hmem_Ls : ∀ x : DihedralGroup 4, x ∈ Ls ↔ x = 1 ∨ x = s0 := fun x ↦ by
    rw [show Ls = Subgroup.zpowers s0 from rfl, mem_zpowers_iff_exists_fin (by omega) hs0_2]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hmem_Lr : ∀ x : DihedralGroup 4, x ∈ Lr ↔
      x = 1 ∨ x = r1 ∨ x = r1 ^ 2 ∨ x = r1 ^ 3 := fun x ↦ by
    rw [show Lr = Subgroup.zpowers r1 from rfl, mem_zpowers_iff_exists_fin (by omega) hr1_4]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
      · exact ⟨3, by simp⟩
  have hmem_Lz : ∀ x : DihedralGroup 4, x ∈ Lz ↔ x = 1 ∨ x = r2 := fun x ↦ by
    rw [show Lz = Subgroup.zpowers r2 from rfl, mem_zpowers_iff_exists_fin (by omega) hr2_2]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      interval_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  refine ⟨by decide, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨hLs_card, ?_⟩, ⟨hLr_card, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [natCard_centralizer_eq_card_filter]; decide
  · rw [natCard_powEqSet_eq_card_filter]; decide
  · rw [natCard_centralizer_eq_card_filter]; decide
  · rw [natCard_powEqSet_eq_card_filter]; decide
  · rw [natCard_powEqSet_eq_card_filter]; decide
  · have hset : {x : DihedralGroup 4 | x ^ 2 ∈ Ls} =
        {x : DihedralGroup 4 | x ^ 2 = 1 ∨ x ^ 2 = s0} := by
      ext x; exact hmem_Ls (x ^ 2)
    rw [hset, natCard_pred_eq_card_filter]; decide
  · have hset : {x : DihedralGroup 4 | x ^ 2 ∈ Lr} =
        {x : DihedralGroup 4 | x ^ 2 = 1 ∨ x ^ 2 = r1 ∨ x ^ 2 = r1 ^ 2 ∨ x ^ 2 = r1 ^ 3} := by
      ext x; exact hmem_Lr (x ^ 2)
    rw [hset, natCard_pred_eq_card_filter]; decide
  · intro g l hl
    dsimp only [K] at hl ⊢
    rcases hl with rfl | rfl
    · revert g; decide
    · revert g; decide
  · rw [natCard_pred_eq_card_filter]; decide
  · have h2 : r1 ^ 2 ∈ Lz := by rw [hmem_Lz]; right; decide
    have hdvd : Lz.relOrder r1 ∣ 2 := (Lz.pow_mem_iff_relOrder_dvd r1 2).mp h2
    have hpos : 0 < Lz.relOrder r1 := Lz.relOrder_pos_iff.mpr ⟨2, by omega, h2⟩
    have hne1 : Lz.relOrder r1 ≠ 1 := by
      intro h1
      have hmem := Lz.relOrder_eq_one_iff.mp h1
      rw [hmem_Lz] at hmem
      exact absurd hmem (by decide)
    have hle : Lz.relOrder r1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · have h4 : r1 ^ 4 ∈ Ls := by rw [hr1_4]; exact Ls.one_mem
    have hdvd : Ls.relOrder r1 ∣ 4 := (Ls.pow_mem_iff_relOrder_dvd r1 4).mp h4
    have hnot2 : ¬ Ls.relOrder r1 ∣ 2 := by
      intro h2
      have hmem : r1 ^ 2 ∈ Ls := (Ls.pow_mem_iff_relOrder_dvd r1 2).mpr h2
      rw [hmem_Ls] at hmem
      exact absurd hmem (by decide)
    have hpos : 0 < Ls.relOrder r1 := Ls.relOrder_pos_iff.mpr ⟨4, by omega, h4⟩
    have hle : Ls.relOrder r1 ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    interval_cases h : Ls.relOrder r1 <;> simp_all

end Witnesses

end Group
