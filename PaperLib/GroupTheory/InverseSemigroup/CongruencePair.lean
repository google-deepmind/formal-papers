/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Kernel–Trace Theory and Congruence Pairs on Inverse Semigroups

This module develops the Preston–Petrich–Howie kernel–trace correspondence and congruence-pair
theory for inverse semigroups (Howie, *Fundamentals of Semigroup Theory*, 1995, Section 5.3,
pp. 154–158; Lawson, *Inverse Semigroups*, 1998, Section 5.1):

1. **Semilattice multiplication on `Semigroup.IdempotentPoset S`**: commutative semigroup
   structure (`PaperLib.Semigroup.IdempotentPoset.instCommSemigroup`) with `e * f = e ⊓ f`.
2. **Normal inverse subsemigroups (`PaperLib.InverseSemigroup.IsNormalSubsemigroup`,
   `PaperLib.InverseSemigroup.NormalSubsemigroup`)**: full, self-conjugate inverse subsemigroups
   with `SetLike`, bounded `PartialOrder` (`⊥` given by $E(S)$ and `⊤` given by $S$), and
   conjugation closure.
3. **Normal traces (`PaperLib.InverseSemigroup.conjIdempotent`,
   `PaperLib.InverseSemigroup.IsNormalTrace`)**: conjugation-invariant congruences on
   $(E(S), \cdot)$, including universal normality on Clifford semigroups
   (`PaperLib.Semigroup.IsCliffordSemigroup.isNormalTrace`).
4. **Kernel and trace of a congruence (`PaperLib.InverseSemigroup.conKer`,
   `PaperLib.InverseSemigroup.conTrace`)**:
   $\mathrm{Ker}\,c = \{a \in S \mid [a]_c \in E(S / c)\}$ and
   $\mathrm{tr}\,c = c|_{E(S) \times E(S)}$.
5. **Congruence pairs and Howie's Theorem 5.3.3 (`PaperLib.InverseSemigroup.IsCongruencePair`,
   `PaperLib.InverseSemigroup.CongruencePair`, `PaperLib.InverseSemigroup.pairOfCon`,
   `PaperLib.InverseSemigroup.conOfPair`,
   `PaperLib.InverseSemigroup.conOrderIsoCongruencePair`)**: the order-isomorphism between
   congruences on $S$ and congruence pairs on $S$.
6. **Group congruences and Clifford specialization**: characterization of group congruences via
   universal trace (`PaperLib.InverseSemigroup.isGroupCongruence_iff_conTrace_eq_top`),
   universal-trace constructor `PaperLib.InverseSemigroup.CongruencePair.ofTopTrace`, and Clifford
   simplification (`PaperLib.Semigroup.IsCliffordSemigroup.isCongruencePair_iff`,
   `PaperLib.Semigroup.IsCliffordSemigroup.mkCongruencePair`).
7. **Sharpness counterexamples**: concrete witnesses showing that inversion closure on
   `Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)` and axiom `(CP2)` on
   `InverseSemigroup.PartialPerm ℕ` are both necessary.

## Main declarations

- `PaperLib.Semigroup.IdempotentPoset.instCommSemigroup`,
  `PaperLib.Semigroup.IdempotentPoset.val_mul`, `PaperLib.Semigroup.IdempotentPoset.mul_eq_inf`.
- `PaperLib.InverseSemigroup.IsNormalSubsemigroup`,
  `PaperLib.InverseSemigroup.NormalSubsemigroup`.
- `PaperLib.InverseSemigroup.conjIdempotent`, `PaperLib.InverseSemigroup.IsNormalTrace`,
  `PaperLib.Semigroup.IsCliffordSemigroup.isNormalTrace`.
- `PaperLib.InverseSemigroup.conKer`, `PaperLib.InverseSemigroup.conTrace`.
- `PaperLib.InverseSemigroup.IsCongruencePair`, `PaperLib.InverseSemigroup.CongruencePair`,
  `PaperLib.InverseSemigroup.pairOfCon`, `PaperLib.InverseSemigroup.conOfPair`,
  `PaperLib.InverseSemigroup.conOrderIsoCongruencePair`.
- `PaperLib.InverseSemigroup.isGroupCongruence_iff_conTrace_eq_top`,
  `PaperLib.InverseSemigroup.isGroupCongruence_conOfPair_iff`,
  `PaperLib.InverseSemigroup.CongruencePair.ofTopTrace`,
  `PaperLib.Semigroup.IsCliffordSemigroup.isCongruencePair_iff`,
  `PaperLib.Semigroup.IsCliffordSemigroup.mkCongruencePair`.
- `PaperLib.InverseSemigroup.exists_nonSymmetric_rel_of_not_star_mem`,
  `PaperLib.InverseSemigroup.not_left_mul_compat_of_not_trace_mul_star_self`.

## References

* Marzia Mazzotta, Vicent Pérez-Calabuig, Paola Stefanelli, *Set-theoretical solutions of the
  pentagon equation on Clifford semigroups*, arXiv:2301.09944 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.InverseSemigroup

/-! ### 1. Semilattice Multiplication on `Semigroup.IdempotentPoset S` -/

namespace PaperLib.Semigroup.IdempotentPoset

variable {S : Type*} [InverseSemigroup S]

/-- Commutative semigroup structure on `Semigroup.IdempotentPoset S` given by ambient multiplication
of idempotents, coinciding with the semilattice meet `e ⊓ f`. -/
instance instCommSemigroup :
    CommSemigroup (_root_.Semigroup.IdempotentPoset S) where
  mul e f :=
    ⟨e.val * f.val, _root_.InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent⟩
  mul_assoc a b c := _root_.Semigroup.IdempotentPoset.ext (mul_assoc a.val b.val c.val)
  mul_comm a b := _root_.Semigroup.IdempotentPoset.ext
    (_root_.InverseSemigroup.comm_of_idempotent a.isIdempotent b.isIdempotent)

/-- The underlying element of a product in `Semigroup.IdempotentPoset S` is the ambient product in
`S`. -/
@[simp, grind =]
lemma val_mul (e f : _root_.Semigroup.IdempotentPoset S) : (e * f).val = e.val * f.val := rfl

/-- In `Semigroup.IdempotentPoset S`, multiplication agrees with binary meet `⊓`. -/
theorem mul_eq_inf (e f : _root_.Semigroup.IdempotentPoset S) : e * f = e ⊓ f := rfl

end PaperLib.Semigroup.IdempotentPoset

namespace PaperLib.InverseSemigroup

/-! ### 2. Normal Inverse Subsemigroups -/

section NormalSubsemigroup

variable {S : Type*} [InverseSemigroup S]

/-- A subset $K \subseteq S$ of an inverse semigroup $S$ is a *normal inverse subsemigroup* if it
is a full ($E(S) \subseteq K$), self-conjugate ($a^* K a \subseteq K$) inverse subsemigroup. -/
@[expose] def IsNormalSubsemigroup (K : Set S) : Prop :=
  IsInverseSubsemigroup K ∧ idempotents S ⊆ K ∧ ∀ ⦃a k : S⦄, k ∈ K → star a * k * a ∈ K

/-- Definitional unfolding of `PaperLib.InverseSemigroup.IsNormalSubsemigroup`. -/
lemma isNormalSubsemigroup_def (K : Set S) :
    IsNormalSubsemigroup K =
      (IsInverseSubsemigroup K ∧ idempotents S ⊆ K ∧
        ∀ ⦃a k : S⦄, k ∈ K → star a * k * a ∈ K) := rfl

/-- Characterization of `PaperLib.InverseSemigroup.IsNormalSubsemigroup`. -/
@[grind =]
theorem isNormalSubsemigroup_iff {K : Set S} :
    IsNormalSubsemigroup K ↔
      IsInverseSubsemigroup K ∧ idempotents S ⊆ K ∧
        ∀ ⦃a k : S⦄, k ∈ K → star a * k * a ∈ K := Iff.rfl

/-- A normal inverse subsemigroup subset is closed under multiplication. -/
lemma IsNormalSubsemigroup.mul_mem {K : Set S} (hK : IsNormalSubsemigroup K)
    {a b : S} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K :=
  hK.1.mul_mem ha hb

/-- A normal inverse subsemigroup subset is closed under `star`. -/
lemma IsNormalSubsemigroup.star_mem {K : Set S} (hK : IsNormalSubsemigroup K)
    {a : S} (ha : a ∈ K) : star a ∈ K :=
  hK.1.star_mem ha

/-- A normal inverse subsemigroup subset contains all idempotents of `S`. -/
lemma IsNormalSubsemigroup.idempotents_subset {K : Set S} (hK : IsNormalSubsemigroup K) :
    idempotents S ⊆ K :=
  hK.2.1

/-- A normal inverse subsemigroup subset is closed under conjugation `star a * k * a`. -/
lemma IsNormalSubsemigroup.conj_mem {K : Set S} (hK : IsNormalSubsemigroup K)
    (a : S) {k : S} (hk : k ∈ K) : star a * k * a ∈ K :=
  hK.2.2 hk

/-- A normal inverse subsemigroup subset is closed under dual conjugation `a * k * star a`. -/
lemma IsNormalSubsemigroup.conj_star_mem {K : Set S} (hK : IsNormalSubsemigroup K)
    (a : S) {k : S} (hk : k ∈ K) : a * k * star a ∈ K := by
  simpa only [star_star] using hK.conj_mem (star a) hk

/-- The idempotent set $E(S)$ is a normal inverse subsemigroup of `S`. -/
theorem isNormalSubsemigroup_idempotents :
    IsNormalSubsemigroup (idempotents S) :=
  ⟨isInverseSubsemigroup_idempotents S, Set.Subset.rfl,
    fun a _ hk ↦ conj_mem_idempotents a hk⟩

/-- The full ambient set `Set.univ` is a normal inverse subsemigroup of `S`. -/
theorem isNormalSubsemigroup_univ :
    IsNormalSubsemigroup (Set.univ : Set S) :=
  ⟨isInverseSubsemigroup_univ, Set.subset_univ _, fun _ _ _ ↦ trivial⟩

end NormalSubsemigroup

section NormalSubsemigroupBundled

/-- Bundled normal inverse subsemigroup of an inverse semigroup $S$: a full, self-conjugate inverse
subsemigroup. -/
@[ext] structure NormalSubsemigroup (S : Type*) [InverseSemigroup S]
    extends InverseSubsemigroup S where
  /-- Fullness: every idempotent of $S$ belongs to `carrier`. -/
  idempotents_subset' : idempotents S ⊆ carrier
  /-- Self-conjugacy: $a^* k a \in \mathrm{carrier}$ for all $a \in S$ and $k \in \mathrm{carrier}$.
-/
  conj_mem' : ∀ ⦃a k : S⦄, k ∈ carrier → star a * k * a ∈ carrier

namespace NormalSubsemigroup

variable {S : Type*} [InverseSemigroup S]

/-- `SetLike` instance on `NormalSubsemigroup S` via its underlying carrier. -/
instance instSetLike : SetLike (NormalSubsemigroup S) S where
  coe K := K.carrier
  coe_injective _ _ h := NormalSubsemigroup.ext h

/-- Inclusion order on `NormalSubsemigroup S`. -/
instance instPartialOrder : PartialOrder (NormalSubsemigroup S) :=
  PartialOrder.ofSetLike (NormalSubsemigroup S)

/-- Coercion of a `NormalSubsemigroup` to `Set S` returns its `InverseSubsemigroup` carrier. -/
@[simp, grind =]
lemma coe_toInverseSubsemigroup (K : NormalSubsemigroup S) :
    (K.toInverseSubsemigroup : Set S) = K := rfl

/-- Membership in `K.toInverseSubsemigroup` is membership in `K`. -/
@[simp, grind =]
lemma mem_toInverseSubsemigroup_iff {K : NormalSubsemigroup S} {a : S} :
    a ∈ K.toInverseSubsemigroup ↔ a ∈ K := Iff.rfl

/-- A normal inverse subsemigroup is closed under multiplication. -/
lemma mul_mem (K : NormalSubsemigroup S) {a b : S} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K :=
  K.mul_mem' ha hb

/-- A normal inverse subsemigroup is closed under `star`. -/
lemma star_mem (K : NormalSubsemigroup S) {a : S} (ha : a ∈ K) : star a ∈ K :=
  K.star_mem' ha

/-- Every idempotent of $S$ belongs to any `K : NormalSubsemigroup S`. -/
lemma idempotents_subset (K : NormalSubsemigroup S) : idempotents S ⊆ K :=
  K.idempotents_subset'

/-- Every idempotent of $S$ belongs to `K`. -/
lemma mem_of_mem_idempotents (K : NormalSubsemigroup S) {e : S} (he : e ∈ idempotents S) :
    e ∈ K :=
  K.idempotents_subset he

/-- A normal inverse subsemigroup is closed under conjugation `star a * k * a`. -/
lemma conj_mem (K : NormalSubsemigroup S) (a : S) {k : S} (hk : k ∈ K) :
    star a * k * a ∈ K :=
  K.conj_mem' hk

/-- A normal inverse subsemigroup is closed under dual conjugation `a * k * star a`. -/
lemma conj_star_mem (K : NormalSubsemigroup S) (a : S) {k : S} (hk : k ∈ K) :
    a * k * star a ∈ K := by
  simpa only [star_star] using K.conj_mem (star a) hk

/-- The carrier of a bundled `NormalSubsemigroup` satisfies `IsNormalSubsemigroup`. -/
theorem isNormalSubsemigroup_coe (K : NormalSubsemigroup S) :
    IsNormalSubsemigroup (K : Set S) :=
  ⟨K.toInverseSubsemigroup.isInverseSubsemigroup_coe, K.idempotents_subset', K.conj_mem'⟩

/-- Construct a bundled `NormalSubsemigroup S` from a subset satisfying `IsNormalSubsemigroup`. -/
@[expose] def ofSet {K : Set S} (hK : IsNormalSubsemigroup K) : NormalSubsemigroup S where
  carrier := K
  mul_mem' := hK.1.1
  star_mem' := hK.1.2
  idempotents_subset' := hK.2.1
  conj_mem' := hK.2.2

/-- Definitional unfolding of `NormalSubsemigroup.ofSet`. -/
lemma ofSet_def {K : Set S} (hK : IsNormalSubsemigroup K) :
    ofSet hK = ⟨InverseSubsemigroup.ofSet hK.1, hK.2.1, hK.2.2⟩ := rfl

/-- The carrier of `NormalSubsemigroup.ofSet hK` is `K`. -/
@[simp, grind =]
lemma coe_ofSet {K : Set S} (hK : IsNormalSubsemigroup K) :
    (ofSet hK : Set S) = K := rfl

/-- Membership in `NormalSubsemigroup.ofSet hK` is membership in `K`. -/
@[simp, grind =]
lemma mem_ofSet_iff {K : Set S} (hK : IsNormalSubsemigroup K) {a : S} :
    a ∈ ofSet hK ↔ a ∈ K := Iff.rfl

/-- Least normal inverse subsemigroup `⊥` of `S`, consisting of `idempotents S`. -/
instance instBot : Bot (NormalSubsemigroup S) where
  bot := ofSet isNormalSubsemigroup_idempotents

/-- Greatest normal inverse subsemigroup `⊤` of `S`, consisting of `Set.univ`. -/
instance instTop : Top (NormalSubsemigroup S) where
  top := ofSet isNormalSubsemigroup_univ

/-- The underlying set of `⊥ : NormalSubsemigroup S` is `idempotents S`. -/
@[simp, grind =]
lemma coe_bot : ((⊥ : NormalSubsemigroup S) : Set S) = idempotents S := rfl

/-- Membership in `⊥ : NormalSubsemigroup S` is idempotency. -/
@[simp, grind =]
lemma mem_bot_iff {a : S} : a ∈ (⊥ : NormalSubsemigroup S) ↔ a ∈ idempotents S := Iff.rfl

/-- The underlying set of `⊤ : NormalSubsemigroup S` is `Set.univ`. -/
@[simp, grind =]
lemma coe_top : ((⊤ : NormalSubsemigroup S) : Set S) = Set.univ := rfl

/-- Every element of `S` belongs to `⊤ : NormalSubsemigroup S`. -/
@[simp]
lemma mem_top (a : S) : a ∈ (⊤ : NormalSubsemigroup S) := trivial

/-- `NormalSubsemigroup S` is a bounded order with bottom `idempotents S` and top `Set.univ`. -/
instance instBoundedOrder : BoundedOrder (NormalSubsemigroup S) where
  bot := ⊥
  bot_le K _ he := K.idempotents_subset he
  top := ⊤
  le_top _ _ _ := trivial

end NormalSubsemigroup

end NormalSubsemigroupBundled

/-! ### 3. Normal Traces on `IdempotentPoset S` -/

section NormalTrace

variable {S : Type*} [InverseSemigroup S]

/-- Conjugation action of `a : S` on an idempotent `e : Semigroup.IdempotentPoset S`, sending $e$
to $a^* e a$. -/
@[expose] def conjIdempotent (a : S) (e : _root_.Semigroup.IdempotentPoset S) :
    _root_.Semigroup.IdempotentPoset S :=
  ⟨star a * e.val * a, conj_mem_idempotents a e.isIdempotent⟩

/-- Definitional unfolding of `PaperLib.InverseSemigroup.conjIdempotent`. -/
lemma conjIdempotent_def (a : S) (e : _root_.Semigroup.IdempotentPoset S) :
    conjIdempotent a e = ⟨star a * e.val * a, conj_mem_idempotents a e.isIdempotent⟩ := rfl

/-- Underlying value of `conjIdempotent a e` in `S`. -/
@[simp, grind =]
lemma val_conjIdempotent (a : S) (e : _root_.Semigroup.IdempotentPoset S) :
    (conjIdempotent a e).val = star a * e.val * a := rfl

/-- Conjugation by `a` is multiplicative on `Semigroup.IdempotentPoset S`. -/
theorem conjIdempotent_mul (a : S) (e f : _root_.Semigroup.IdempotentPoset S) :
    conjIdempotent a (e * f) = conjIdempotent a e * conjIdempotent a f := by
  apply _root_.Semigroup.IdempotentPoset.ext
  rw [val_conjIdempotent, PaperLib.Semigroup.IdempotentPoset.val_mul,
    PaperLib.Semigroup.IdempotentPoset.val_mul, val_conjIdempotent, val_conjIdempotent]
  calc
    star a * (e.val * f.val) * a
        = (star a * a * star a) * (e.val * f.val) * a := by rw [star_mul_self_mul_star]
    _ = star a * ((a * star a) * e.val) * f.val * a := by simp only [mul_assoc]
    _ = star a * (e.val * (a * star a)) * f.val * a := by
          rw [_root_.InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents a)
            e.isIdempotent]
    _ = (star a * e.val * a) * (star a * f.val * a) := by simp only [mul_assoc]

/-- Conjugating by `star a` reverses conjugation by `a` up to dual `a * e.val * star a`. -/
@[grind =]
lemma val_conjIdempotent_star (a : S) (e : _root_.Semigroup.IdempotentPoset S) :
    (conjIdempotent (star a) e).val = a * e.val * star a := by
  rw [val_conjIdempotent, star_star]

/-- A congruence $\tau$ on $(E(S), \cdot)$ is a *normal trace* if it is invariant under
conjugation $e \mapsto a^* e a$ for all $a \in S$. -/
@[expose] def IsNormalTrace (τ : Con (_root_.Semigroup.IdempotentPoset S)) : Prop :=
  ∀ ⦃e f : _root_.Semigroup.IdempotentPoset S⦄, τ e f →
    ∀ a : S, τ (conjIdempotent a e) (conjIdempotent a f)

/-- Definitional unfolding of `PaperLib.InverseSemigroup.IsNormalTrace`. -/
lemma isNormalTrace_def (τ : Con (_root_.Semigroup.IdempotentPoset S)) :
    IsNormalTrace τ =
      ∀ ⦃e f : _root_.Semigroup.IdempotentPoset S⦄, τ e f →
        ∀ a : S, τ (conjIdempotent a e) (conjIdempotent a f) := rfl

/-- Characterization of `PaperLib.InverseSemigroup.IsNormalTrace`. -/
@[grind =]
theorem isNormalTrace_iff {τ : Con (_root_.Semigroup.IdempotentPoset S)} :
    IsNormalTrace τ ↔
      ∀ ⦃e f : _root_.Semigroup.IdempotentPoset S⦄, τ e f →
        ∀ a : S, τ (conjIdempotent a e) (conjIdempotent a f) := Iff.rfl

/-- A normal trace is also invariant under dual conjugation `conjIdempotent (star a)`. -/
lemma IsNormalTrace.conj_star {τ : Con (_root_.Semigroup.IdempotentPoset S)}
    (hτ : IsNormalTrace τ) {e f : _root_.Semigroup.IdempotentPoset S} (hef : τ e f) (a : S) :
    τ (conjIdempotent (star a) e) (conjIdempotent (star a) f) :=
  hτ hef (star a)

/-- The equality congruence `⊥` on `Semigroup.IdempotentPoset S` is a normal trace. -/
theorem isNormalTrace_bot :
    IsNormalTrace (⊥ : Con (_root_.Semigroup.IdempotentPoset S)) := by
  intro e f hef a
  change e = f at hef
  rw [hef]
  exact (⊥ : Con (_root_.Semigroup.IdempotentPoset S)).refl _

/-- The universal congruence `⊤` on `Semigroup.IdempotentPoset S` is a normal trace. -/
theorem isNormalTrace_top :
    IsNormalTrace (⊤ : Con (_root_.Semigroup.IdempotentPoset S)) :=
  fun _ _ _ _ ↦ trivial

end NormalTrace

end PaperLib.InverseSemigroup

namespace PaperLib.Semigroup

section CliffordNormalTrace

variable {S : Type*} [InverseSemigroup S]

/-- On a Clifford semigroup, every congruence `τ` on `Semigroup.IdempotentPoset S` is automatically
normal, because `star a * e.val * a = e.val * (star a * a)`. -/
theorem IsCliffordSemigroup.isNormalTrace (hC : _root_.Semigroup.IsCliffordSemigroup S)
    (τ : Con (_root_.Semigroup.IdempotentPoset S)) :
    PaperLib.InverseSemigroup.IsNormalTrace τ := by
  intro e f hef a
  have hconj : ∀ u : _root_.Semigroup.IdempotentPoset S,
      PaperLib.InverseSemigroup.conjIdempotent a u =
        u * ⟨star a * a, _root_.InverseSemigroup.star_mul_self_mem_idempotents a⟩ := fun u ↦ by
    apply _root_.Semigroup.IdempotentPoset.ext
    change star a * u.val * a = u.val * (star a * a)
    rw [← hC u.val u.isIdempotent (star a), mul_assoc]
  rw [hconj e, hconj f]
  exact τ.mul hef (τ.refl _)

end CliffordNormalTrace

end PaperLib.Semigroup

namespace PaperLib.InverseSemigroup

/-! ### 4. Kernel and Trace of a Congruence -/

section KernelAndTrace

variable {S : Type*} [InverseSemigroup S]

/-- The *kernel* $\mathrm{Ker}\,c = \{a \in S \mid [a]_c \in E(S / c)\}$ of a congruence $c$ on
an inverse semigroup $S$, bundled as a `NormalSubsemigroup S`. -/
@[expose] def conKer (c : Con S) : NormalSubsemigroup S where
  carrier := {a : S | (a : c.Quotient) ∈ idempotents c.Quotient}
  mul_mem' {a b} ha hb := by
    change ((a * b : S) : c.Quotient) ∈ idempotents c.Quotient
    rw [Con.coe_mul]
    exact mul_mem_idempotents ha hb
  star_mem' {a} ha := by
    change ((star a : S) : c.Quotient) ∈ idempotents c.Quotient
    rw [← Con.coe_star, star_eq_self_of_mem_idempotents ha]
    exact ha
  idempotents_subset' e he := by
    change (e : c.Quotient) ∈ idempotents c.Quotient
    exact (Con.mem_idempotents_quotient_iff c).mpr ⟨e, he, rfl⟩
  conj_mem' {a k} hk := by
    change ((star a * k * a : S) : c.Quotient) ∈ idempotents c.Quotient
    rw [Con.coe_mul, Con.coe_mul, ← Con.coe_star]
    exact conj_mem_idempotents (a : c.Quotient) hk

/-- Definitional unfolding of `PaperLib.InverseSemigroup.conKer`. -/
lemma conKer_def (c : Con S) :
    (conKer c : Set S) = {a : S | (a : c.Quotient) ∈ idempotents c.Quotient} := rfl

/-- Membership in `conKer c` holds iff `[a]_c` belongs to `idempotents c.Quotient`. -/
lemma mem_conKer_iff_coe_mem_idempotents (c : Con S) {a : S} :
    a ∈ conKer c ↔ (a : c.Quotient) ∈ idempotents c.Quotient := Iff.rfl

/-- Lallement's characterization of the kernel: $a \in \mathrm{Ker}\,c$ iff there exists an
idempotent $e \in E(S)$ with $c\,a\,e$. -/
@[grind =]
theorem mem_conKer_iff (c : Con S) {a : S} :
    a ∈ conKer c ↔ ∃ e ∈ idempotents S, c a e := by
  rw [mem_conKer_iff_coe_mem_idempotents, Con.mem_idempotents_quotient_iff]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, c.eq.mp h.symm⟩
  · rintro ⟨e, he, h⟩
    exact ⟨e, he, c.eq.mpr (c.symm h)⟩

/-- Idempotent-square characterization of the kernel: $a \in \mathrm{Ker}\,c \iff c\,(a * a)\,a$. -/
theorem mem_conKer_iff_mul_self (c : Con S) {a : S} :
    a ∈ conKer c ↔ c (a * a) a := by
  rw [mem_conKer_iff_coe_mem_idempotents, mem_idempotents_iff, ← Con.coe_mul, c.eq]

/-- An element $a \in \mathrm{Ker}\,c$ satisfies `c a (star a * a)` and `c a (a * star a)`. -/
theorem rel_star_mul_self_of_mem_conKer (c : Con S) {a : S} (ha : a ∈ conKer c) :
    c a (star a * a) ∧ c a (a * star a) := by
  have hq : (a : c.Quotient) ∈ idempotents c.Quotient :=
    (mem_conKer_iff_coe_mem_idempotents c).mp ha
  have hstar : star (a : c.Quotient) = (a : c.Quotient) :=
    star_eq_self_of_mem_idempotents hq
  have hsq : (a : c.Quotient) * (a : c.Quotient) = (a : c.Quotient) :=
    mem_idempotents_iff.mp hq
  refine ⟨?_, ?_⟩
  · rw [← c.eq, Con.coe_mul, ← Con.coe_star, hstar, hsq]
  · rw [← c.eq, Con.coe_mul, ← Con.coe_star, hstar, hsq]

/-- The *trace* $\mathrm{tr}\,c$ of a congruence $c$ on an inverse semigroup $S$, obtained by
restricting $c$ to `Semigroup.IdempotentPoset S`. -/
@[expose] def conTrace (c : Con S) : Con (_root_.Semigroup.IdempotentPoset S) where
  r e f := c e.val f.val
  iseqv :=
    { refl := fun e ↦ c.refl e.val
      symm := fun h ↦ c.symm h
      trans := fun h₁ h₂ ↦ c.trans h₁ h₂ }
  mul' h₁ h₂ := c.mul h₁ h₂

/-- Definitional characterization of `PaperLib.InverseSemigroup.conTrace`. -/
lemma conTrace_def (c : Con S) (e f : _root_.Semigroup.IdempotentPoset S) :
    conTrace c e f ↔ c e.val f.val := Iff.rfl

/-- Evaluation of `PaperLib.InverseSemigroup.conTrace c`. -/
@[simp, grind =]
lemma conTrace_apply (c : Con S) {e f : _root_.Semigroup.IdempotentPoset S} :
    conTrace c e f ↔ c e.val f.val := Iff.rfl

/-- The trace `conTrace c` of any congruence `c : Con S` is a normal trace on
`Semigroup.IdempotentPoset S`. -/
theorem isNormalTrace_conTrace (c : Con S) : IsNormalTrace (conTrace c) := by
  intro e f hef a
  rw [conTrace_apply, val_conjIdempotent, val_conjIdempotent]
  exact c.mul (c.mul (c.refl (star a)) hef) (c.refl a)

/-- Taking `conKer` is monotone with respect to inclusion of congruences. -/
theorem conKer_mono {c₁ c₂ : Con S} (h : c₁ ≤ c₂) : conKer c₁ ≤ conKer c₂ := by
  intro a ha
  obtain ⟨e, he, hae⟩ := (mem_conKer_iff c₁).mp ha
  exact (mem_conKer_iff c₂).mpr ⟨e, he, h hae⟩

/-- Taking `conTrace` is monotone with respect to inclusion of congruences. -/
theorem conTrace_mono {c₁ c₂ : Con S} (h : c₁ ≤ c₂) : conTrace c₁ ≤ conTrace c₂ :=
  fun _ _ hef ↦ h hef

end KernelAndTrace

/-! ### 5. Congruence Pairs and Howie's Theorem 5.3.3 -/

section CongruencePairsAndHowie

variable {S : Type*} [InverseSemigroup S]

/-- Predicate characterizing when a subset $K \subseteq S$ and a congruence $\tau$ on
`Semigroup.IdempotentPoset S` form a *congruence pair* of $S$: $K$ is a normal inverse
subsemigroup, $\tau$ is a normal trace, `(CP1)` holds
($a e \in K \land \tau\,e\,(a^* a) \implies a \in K$), and `(CP2)` holds
($k \in K \implies \tau\,(k k^*)\,(k^* k)$). -/
@[expose] def IsCongruencePair (K : Set S) (τ : Con (_root_.Semigroup.IdempotentPoset S)) : Prop :=
  IsNormalSubsemigroup K ∧ IsNormalTrace τ ∧
    (∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
      a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
    (∀ ⦃k : S⦄, k ∈ K →
      τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩)

/-- Definitional unfolding of `PaperLib.InverseSemigroup.IsCongruencePair`. -/
lemma isCongruencePair_def (K : Set S) (τ : Con (_root_.Semigroup.IdempotentPoset S)) :
    IsCongruencePair K τ =
      (IsNormalSubsemigroup K ∧ IsNormalTrace τ ∧
        (∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
          a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
        (∀ ⦃k : S⦄, k ∈ K →
          τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
            ⟨star k * k, star_mul_self_mem_idempotents k⟩)) := rfl

/-- Characterization of `PaperLib.InverseSemigroup.IsCongruencePair`. -/
@[grind =]
theorem isCongruencePair_iff {K : Set S} {τ : Con (_root_.Semigroup.IdempotentPoset S)} :
    IsCongruencePair K τ ↔
      IsNormalSubsemigroup K ∧ IsNormalTrace τ ∧
        (∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
          a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
        (∀ ⦃k : S⦄, k ∈ K →
          τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
            ⟨star k * k, star_mul_self_mem_idempotents k⟩) := Iff.rfl

end CongruencePairsAndHowie

section CongruencePairStructure

/-- A bundled *congruence pair* `(K, τ)` of an inverse semigroup $S$, consisting of a normal
inverse subsemigroup `ker`, a normal trace `trace` on `Semigroup.IdempotentPoset S`, and the
compatibility axioms `(CP1)` and `(CP2)`. -/
@[ext] structure CongruencePair (S : Type*) [InverseSemigroup S] where
  /-- The normal inverse subsemigroup component $K \subseteq S$. -/
  ker : NormalSubsemigroup S
  /-- The congruence component $\tau$ on $E(S)$. -/
  trace : Con (_root_.Semigroup.IdempotentPoset S)
  /-- Conjugation invariance of $\tau$. -/
  isNormalTrace : IsNormalTrace trace
  /-- Axiom `(CP1)`: $a e \in K$ and $(e, a^* a) \in \tau$ imply $a \in K$. -/
  mem_ker_of_mul_idempotent : ∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
    a * e.val ∈ ker → trace e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ ker
  /-- Axiom `(CP2)`: $k \in K$ implies $(k k^*, k^* k) \in \tau$. -/
  trace_mul_star_self : ∀ ⦃k : S⦄, k ∈ ker →
    trace ⟨k * star k, mul_star_self_mem_idempotents k⟩
      ⟨star k * k, star_mul_self_mem_idempotents k⟩

end CongruencePairStructure

section CongruencePairsAndHowieMaps

variable {S : Type*} [InverseSemigroup S]

namespace CongruencePair

/-- Componentwise partial order on `CongruencePair S`: `P₁ ≤ P₂` iff `P₁.ker ≤ P₂.ker` and
`P₁.trace ≤ P₂.trace`. -/
instance instPartialOrder : PartialOrder (CongruencePair S) where
  le P₁ P₂ := P₁.ker ≤ P₂.ker ∧ P₁.trace ≤ P₂.trace
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    CongruencePair.ext (le_antisymm h₁₂.1 h₂₁.1) (le_antisymm h₁₂.2 h₂₁.2)

/-- Characterization of the partial order on `CongruencePair S`. -/
@[simp, grind =]
lemma le_iff {P₁ P₂ : CongruencePair S} :
    P₁ ≤ P₂ ↔ P₁.ker ≤ P₂.ker ∧ P₁.trace ≤ P₂.trace := Iff.rfl

/-- Construct a bundled `CongruencePair S` from a set and a trace satisfying `IsCongruencePair`. -/
@[expose] def ofSet {K : Set S} {τ : Con (_root_.Semigroup.IdempotentPoset S)}
    (h : IsCongruencePair K τ) : CongruencePair S where
  ker := NormalSubsemigroup.ofSet h.1
  trace := τ
  isNormalTrace := h.2.1
  mem_ker_of_mul_idempotent := h.2.2.1
  trace_mul_star_self := h.2.2.2

/-- Any bundled `CongruencePair S` satisfies `IsCongruencePair` on its underlying set and trace. -/
theorem isCongruencePair (P : CongruencePair S) :
    IsCongruencePair (P.ker : Set S) P.trace :=
  ⟨P.ker.isNormalSubsemigroup_coe, P.isNormalTrace,
    P.mem_ker_of_mul_idempotent, P.trace_mul_star_self⟩

end CongruencePair

/-- The congruence pair `(conKer c, conTrace c)` associated to any congruence `c : Con S`. -/
@[expose] def pairOfCon (c : Con S) : CongruencePair S where
  ker := conKer c
  trace := conTrace c
  isNormalTrace := isNormalTrace_conTrace c
  mem_ker_of_mul_idempotent a e hae hea := by
    rw [mem_conKer_iff] at hae ⊢
    obtain ⟨f, hf, haef⟩ := hae
    have hae_rel : c a (a * e.val) := by
      have h1 : c (a * (star a * a)) (a * e.val) := c.mul (c.refl a) (c.symm hea)
      rwa [← mul_assoc, _root_.InverseSemigroup.mul_star_mul_self] at h1
    exact ⟨f, hf, c.trans hae_rel haef⟩
  trace_mul_star_self k hk := by
    have hk_rel := rel_star_mul_self_of_mem_conKer c hk
    exact c.trans (c.symm hk_rel.2) hk_rel.1

/-- The kernel component of `pairOfCon c` is `conKer c`. -/
@[simp, grind =]
lemma pairOfCon_ker (c : Con S) : (pairOfCon c).ker = conKer c := rfl

/-- The trace component of `pairOfCon c` is `conTrace c`. -/
@[simp, grind =]
lemma pairOfCon_trace (c : Con S) : (pairOfCon c).trace = conTrace c := rfl

private lemma conOfPair_trans (P : CongruencePair S) {a b c : S}
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ P.ker)
    (hbc_tr : P.trace ⟨star b * b, star_mul_self_mem_idempotents b⟩
      ⟨star c * c, star_mul_self_mem_idempotents c⟩)
    (hbc_ker : b * star c ∈ P.ker) :
    P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
        ⟨star c * c, star_mul_self_mem_idempotents c⟩ ∧
      a * star c ∈ P.ker := by
  refine ⟨P.trace.trans hab_tr hbc_tr, ?_⟩
  let e₀ : _root_.Semigroup.IdempotentPoset S :=
    ⟨c * (star b * b) * star c,
      mem_idempotents_iff_isIdempotentElem.mp <| by
        simpa only [star_star] using
          conj_mem_idempotents (star c) (star_mul_self_mem_idempotents b)⟩
  have hmul_mem : (a * star c) * e₀.val ∈ P.ker := by
    have heq : (a * star c) * e₀.val = (a * star b) * (b * star c) := by
      calc
        (a * star c) * (c * (star b * b) * star c)
            = a * ((star c * c) * (star b * b)) * star c := by simp only [mul_assoc]
        _ = a * ((star b * b) * (star c * c)) * star c := by
            rw [_root_.InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents c)
              (star_mul_self_mem_idempotents b)]
        _ = a * (star b * b) * (star c * c * star c) := by simp only [mul_assoc]
        _ = (a * star b) * (b * star c) := by
            rw [star_mul_self_mul_star]; simp only [mul_assoc]
    rw [heq]
    exact P.ker.mul_mem hab_ker hbc_ker
  have htr : P.trace e₀
      ⟨star (a * star c) * (a * star c), star_mul_self_mem_idempotents (a * star c)⟩ := by
    have hconj := P.isNormalTrace (P.trace.symm hab_tr) (star c)
    have hsrc : conjIdempotent (star c) ⟨star b * b, star_mul_self_mem_idempotents b⟩ = e₀ :=
      _root_.Semigroup.IdempotentPoset.ext (val_conjIdempotent_star c _)
    have htarget : conjIdempotent (star c) ⟨star a * a, star_mul_self_mem_idempotents a⟩ =
        ⟨star (a * star c) * (a * star c), star_mul_self_mem_idempotents (a * star c)⟩ := by
      apply _root_.Semigroup.IdempotentPoset.ext
      simp only [val_conjIdempotent_star, star_mul, star_star, mul_assoc]
    rwa [hsrc, htarget] at hconj
  exact P.mem_ker_of_mul_idempotent hmul_mem htr

private lemma conOfPair_star (P : CongruencePair S) {a b : S}
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ P.ker) :
    P.trace ⟨star (star a) * star a, star_mul_self_mem_idempotents (star a)⟩
        ⟨star (star b) * star b, star_mul_self_mem_idempotents (star b)⟩ ∧
      star a * star (star b) ∈ P.ker := by
  let k : S := a * star b
  have hk_tr := P.trace_mul_star_self hab_ker
  have ha_eq : conjIdempotent (star a) ⟨star a * a, star_mul_self_mem_idempotents a⟩ =
      ⟨a * star a, mul_star_self_mem_idempotents a⟩ := by
    apply _root_.Semigroup.IdempotentPoset.ext
    simp only [val_conjIdempotent_star, ← mul_assoc, _root_.InverseSemigroup.mul_star_mul_self]
  have hka_eq : conjIdempotent (star a) ⟨star b * b, star_mul_self_mem_idempotents b⟩ =
      ⟨k * star k, mul_star_self_mem_idempotents k⟩ := by
    apply _root_.Semigroup.IdempotentPoset.ext
    simp only [k, val_conjIdempotent_star, star_mul, star_star, mul_assoc]
  have hkb_eq : conjIdempotent (star b) ⟨star a * a, star_mul_self_mem_idempotents a⟩ =
      ⟨star k * k, star_mul_self_mem_idempotents k⟩ := by
    apply _root_.Semigroup.IdempotentPoset.ext
    simp only [k, val_conjIdempotent_star, star_mul, star_star, mul_assoc]
  have hb_eq : conjIdempotent (star b) ⟨star b * b, star_mul_self_mem_idempotents b⟩ =
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ := by
    apply _root_.Semigroup.IdempotentPoset.ext
    simp only [val_conjIdempotent_star, ← mul_assoc, _root_.InverseSemigroup.mul_star_mul_self]
  have h1 : P.trace ⟨a * star a, mul_star_self_mem_idempotents a⟩
      ⟨k * star k, mul_star_self_mem_idempotents k⟩ := by
    have hconj := P.isNormalTrace hab_tr (star a)
    rwa [ha_eq, hka_eq] at hconj
  have h2 : P.trace ⟨star k * k, star_mul_self_mem_idempotents k⟩
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ := by
    have hconj := P.isNormalTrace hab_tr (star b)
    rwa [hkb_eq, hb_eq] at hconj
  have hstar_tr : P.trace ⟨a * star a, mul_star_self_mem_idempotents a⟩
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ :=
    P.trace.trans (P.trace.trans h1 hk_tr) h2
  have hstar_tr' : P.trace ⟨star (star a) * star a, star_mul_self_mem_idempotents (star a)⟩
      ⟨star (star b) * star b, star_mul_self_mem_idempotents (star b)⟩ := by
    simpa only [star_star] using hstar_tr
  refine ⟨hstar_tr', ?_⟩
  rw [star_star]
  have hmul_mem : (star a * b) * (star a * a) ∈ P.ker := by
    have heq : (star a * b) * (star a * a) = star a * star k * a := by
      simp only [k, star_mul, star_star, mul_assoc]
    rw [heq]
    exact P.ker.conj_mem a (P.ker.star_mem hab_ker)
  have hconj_b : P.trace ⟨star b * b, star_mul_self_mem_idempotents b⟩
      ⟨star (star a * b) * (star a * b), star_mul_self_mem_idempotents (star a * b)⟩ := by
    have hconj := P.isNormalTrace (P.trace.symm hstar_tr) b
    have hl : conjIdempotent b ⟨b * star b, mul_star_self_mem_idempotents b⟩ =
        ⟨star b * b, star_mul_self_mem_idempotents b⟩ := by
      apply _root_.Semigroup.IdempotentPoset.ext
      change star b * (b * star b) * b = star b * b
      rw [← mul_assoc (star b) b (star b), star_mul_self_mul_star]
    have hr : conjIdempotent b ⟨a * star a, mul_star_self_mem_idempotents a⟩ =
        ⟨star (star a * b) * (star a * b), star_mul_self_mem_idempotents (star a * b)⟩ := by
      apply _root_.Semigroup.IdempotentPoset.ext
      simp only [val_conjIdempotent, star_mul, star_star, mul_assoc]
    rwa [hl, hr] at hconj
  exact P.mem_ker_of_mul_idempotent hmul_mem (P.trace.trans hab_tr hconj_b)

private lemma conOfPair_mul_right (P : CongruencePair S) {a b : S} (c : S)
    (hab_tr : P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hab_ker : a * star b ∈ P.ker) :
    P.trace ⟨star (a * c) * (a * c), star_mul_self_mem_idempotents (a * c)⟩
        ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩ ∧
      (a * c) * star (b * c) ∈ P.ker := by
  refine ⟨?_, ?_⟩
  · have hconj := P.isNormalTrace hab_tr c
    have hl : conjIdempotent c ⟨star a * a, star_mul_self_mem_idempotents a⟩ =
        ⟨star (a * c) * (a * c), star_mul_self_mem_idempotents (a * c)⟩ := by
      apply _root_.Semigroup.IdempotentPoset.ext
      simp only [val_conjIdempotent, star_mul, mul_assoc]
    have hr : conjIdempotent c ⟨star b * b, star_mul_self_mem_idempotents b⟩ =
        ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩ := by
      apply _root_.Semigroup.IdempotentPoset.ext
      simp only [val_conjIdempotent, star_mul, mul_assoc]
    rwa [hl, hr] at hconj
  · have heq : (a * c) * star (b * c) = (a * (c * star c) * star a) * (a * star b) := by
      calc
        (a * c) * star (b * c) = a * (c * star c) * star b := by
          simp only [star_mul, mul_assoc]
        _ = (a * (star a * a)) * (c * star c) * star b := by
          rw [← mul_assoc a (star a) a, _root_.InverseSemigroup.mul_star_mul_self]
        _ = a * ((star a * a) * (c * star c)) * star b := by simp only [mul_assoc]
        _ = a * ((c * star c) * (star a * a)) * star b := by
          rw [_root_.InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents a)
            (mul_star_self_mem_idempotents c)]
        _ = (a * (c * star c) * star a) * (a * star b) := by simp only [mul_assoc]
    rw [heq]
    refine P.ker.mul_mem (P.ker.mem_of_mem_idempotents ?_) hab_ker
    simpa only [star_star] using conj_mem_idempotents (star a) (mul_star_self_mem_idempotents c)

/-- The congruence $\rho_{(K, \tau)}$ on an inverse semigroup $S$ constructed from a congruence pair
`P : CongruencePair S` by `P.trace (star a * a) (star b * b) ∧ a * star b ∈ P.ker`. -/
@[expose] def conOfPair (P : CongruencePair S) : Con S where
  r a b :=
    P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ P.ker
  iseqv :=
    { refl := fun a ↦
        ⟨P.trace.refl _, P.ker.mem_of_mem_idempotents (mul_star_self_mem_idempotents a)⟩
      symm := fun h ↦ ⟨P.trace.symm h.1, by
        simpa only [star_mul, star_star] using P.ker.star_mem h.2⟩
      trans := fun {a b c} h₁ h₂ ↦ by
        exact conOfPair_trans P h₁.1 h₁.2 h₂.1 h₂.2 }
  mul' := by
    rintro a b c d ⟨hab_tr, hab_ker⟩ ⟨hcd_tr, hcd_ker⟩
    have h₁ := conOfPair_mul_right P c hab_tr hab_ker
    have hc_star := conOfPair_star P hcd_tr hcd_ker
    have hc_left_star := conOfPair_mul_right P (star b) hc_star.1 hc_star.2
    have h₂ := conOfPair_star P hc_left_star.1 hc_left_star.2
    have h₂' : P.trace ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩
          ⟨star (b * d) * (b * d), star_mul_self_mem_idempotents (b * d)⟩ ∧
        (b * c) * star (b * d) ∈ P.ker := by
      simpa only [star_mul, star_star] using h₂
    exact conOfPair_trans P h₁.1 h₁.2 h₂'.1 h₂'.2

/-- Definitional characterization of `PaperLib.InverseSemigroup.conOfPair P`. -/
@[simp, grind =]
theorem conOfPair_rel (P : CongruencePair S) {a b : S} :
    conOfPair P a b ↔
      P.trace ⟨star a * a, star_mul_self_mem_idempotents a⟩
        ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ P.ker :=
  Iff.rfl

/-- Recovering the kernel from `conOfPair P` yields `P.ker`. -/
@[simp]
theorem conKer_conOfPair (P : CongruencePair S) : conKer (conOfPair P) = P.ker := by
  ext a
  change a ∈ conKer (conOfPair P) ↔ a ∈ P.ker
  rw [mem_conKer_iff]
  refine ⟨fun ⟨e, he, hae⟩ ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨htr, hker⟩ := (conOfPair_rel P).mp hae
    have he_star : star e = e := star_eq_self_of_mem_idempotents he
    have hae' : a * e ∈ P.ker := by rwa [he_star] at hker
    have htr' : P.trace ⟨e, he⟩ ⟨star a * a, star_mul_self_mem_idempotents a⟩ := by
      have he_eq : (⟨star e * e, star_mul_self_mem_idempotents e⟩ :
          _root_.Semigroup.IdempotentPoset S) = ⟨e, he⟩ := by
        apply _root_.Semigroup.IdempotentPoset.ext
        change star e * e = e
        rw [he_star, mem_idempotents_iff.mp he]
      exact he_eq ▸ P.trace.symm htr
    exact P.mem_ker_of_mul_idempotent hae' htr'
  · refine ⟨star a * a, star_mul_self_mem_idempotents a, (conOfPair_rel P).mpr ⟨?_, ?_⟩⟩
    · have h_eq : (⟨star (star a * a) * (star a * a),
          star_mul_self_mem_idempotents (star a * a)⟩ : _root_.Semigroup.IdempotentPoset S) =
          ⟨star a * a, star_mul_self_mem_idempotents a⟩ := by
        apply _root_.Semigroup.IdempotentPoset.ext
        have hidem := star_mul_self_mem_idempotents a
        change star (star a * a) * (star a * a) = star a * a
        rw [star_eq_self_of_mem_idempotents hidem, mem_idempotents_iff.mp hidem]
      rw [h_eq]
      exact P.trace.refl _
    · have h_eq : a * star (star a * a) = a := by
        rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a), ← mul_assoc,
          _root_.InverseSemigroup.mul_star_mul_self]
      rwa [h_eq]

/-- Recovering the trace from `conOfPair P` yields `P.trace`. -/
@[simp]
theorem conTrace_conOfPair (P : CongruencePair S) : conTrace (conOfPair P) = P.trace := by
  ext e f
  rw [conTrace_apply, conOfPair_rel]
  have he_eq : (⟨star e.val * e.val, star_mul_self_mem_idempotents e.val⟩ :
      _root_.Semigroup.IdempotentPoset S) = e := by
    apply _root_.Semigroup.IdempotentPoset.ext
    change star e.val * e.val = e.val
    rw [star_eq_self_of_mem_idempotents e.isIdempotent, mem_idempotents_iff.mp e.isIdempotent]
  have hf_eq : (⟨star f.val * f.val, star_mul_self_mem_idempotents f.val⟩ :
      _root_.Semigroup.IdempotentPoset S) = f := by
    apply _root_.Semigroup.IdempotentPoset.ext
    change star f.val * f.val = f.val
    rw [star_eq_self_of_mem_idempotents f.isIdempotent, mem_idempotents_iff.mp f.isIdempotent]
  have hef_mem : e.val * star f.val ∈ P.ker := by
    rw [star_eq_self_of_mem_idempotents f.isIdempotent]
    exact P.ker.mem_of_mem_idempotents (mul_mem_idempotents e.isIdempotent f.isIdempotent)
  rw [he_eq, hf_eq]
  exact ⟨And.left, fun h ↦ ⟨h, hef_mem⟩⟩

/-- **Howie's Theorem 5.3.3 (congruence reconstruction)**: every congruence `c : Con S` equals
`conOfPair (pairOfCon c)`. -/
@[simp]
theorem conOfPair_pairOfCon (c : Con S) : conOfPair (pairOfCon c) = c := by
  ext a b
  rw [conOfPair_rel]
  refine ⟨fun ⟨htr, hker⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h_symm := star_rel_of_rel (conOfPair (pairOfCon c)) ((conOfPair_rel _).mpr ⟨htr, hker⟩)
    have hker' : star a * b ∈ conKer c := by
      have hk := ((conOfPair_rel (pairOfCon c)).mp h_symm).2
      simpa only [pairOfCon_ker, star_star] using hk
    have hker'' : a * star b ∈ conKer c := by simpa only [pairOfCon_ker] using hker
    have hL : _root_.Semigroup.GreenL (a : c.Quotient) (b : c.Quotient) := by
      rw [greenL_iff_star_mul_eq]
      change (((star a * a : S) : c.Quotient)) = ((star b * b : S) : c.Quotient)
      exact c.eq.mpr htr
    have hcompat : AreCompatible (a : c.Quotient) (b : c.Quotient) := by
      refine ⟨?_, ?_⟩
      · change ((star a * b : S) : c.Quotient) ∈ idempotents c.Quotient
        exact (mem_conKer_iff_coe_mem_idempotents c).mp hker'
      · change ((a * star b : S) : c.Quotient) ∈ idempotents c.Quotient
        exact (mem_conKer_iff_coe_mem_idempotents c).mp hker''
    exact c.eq.mp (eq_of_greenL_of_areCompatible hL hcompat)
  · refine ⟨c.mul (star_rel_of_rel c h) h, ?_⟩
    change a * star b ∈ conKer c
    rw [mem_conKer_iff]
    exact ⟨b * star b, mul_star_self_mem_idempotents b, c.mul h (c.refl (star b))⟩

/-- **Howie's Theorem 5.3.3 (pair reconstruction)**: `pairOfCon (conOfPair P) = P`. -/
@[simp]
theorem pairOfCon_conOfPair (P : CongruencePair S) : pairOfCon (conOfPair P) = P :=
  CongruencePair.ext (conKer_conOfPair P) (conTrace_conOfPair P)

end CongruencePairsAndHowieMaps

section CongruencePairOrderIso

/-- **Howie's Theorem 5.3.3 (order-isomorphism)**: the lattice of congruences `Con S` on an
inverse semigroup $S$ is order-isomorphic to the poset `CongruencePair S` via
`c ↦ (conKer c, conTrace c)` and `P ↦ conOfPair P`. -/
@[expose] def conOrderIsoCongruencePair (S : Type*) [InverseSemigroup S] :
    Con S ≃o CongruencePair S where
  toFun := pairOfCon
  invFun := conOfPair
  left_inv := conOfPair_pairOfCon
  right_inv := pairOfCon_conOfPair
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h a b hab ↦ ?_, fun h ↦ ⟨conKer_mono h, conTrace_mono h⟩⟩
    rw [← conOfPair_pairOfCon c₁, conOfPair_rel] at hab
    rw [← conOfPair_pairOfCon c₂, conOfPair_rel]
    exact ⟨h.2 hab.1, h.1 hab.2⟩

/-- Forward evaluation of `conOrderIsoCongruencePair`. -/
@[simp, grind =]
lemma conOrderIsoCongruencePair_apply {S : Type*} [InverseSemigroup S] (c : Con S) :
    conOrderIsoCongruencePair S c = pairOfCon c := rfl

/-- Inverse evaluation of `conOrderIsoCongruencePair`. -/
@[simp, grind =]
lemma conOrderIsoCongruencePair_symm_apply {S : Type*} [InverseSemigroup S]
    (P : CongruencePair S) :
    (conOrderIsoCongruencePair S).symm P = conOfPair P := rfl

end CongruencePairOrderIso

/-! ### 6. Group Congruences via Universal Trace -/

section GroupCongruences

variable {S : Type*} [InverseSemigroup S]

/-- **Howie's Proposition 5.3.1**: on a nonempty inverse semigroup $S$, a congruence `c : Con S` is
a group congruence if and only if its trace `conTrace c` is the universal congruence `⊤` on
`Semigroup.IdempotentPoset S`. -/
theorem isGroupCongruence_iff_conTrace_eq_top [Nonempty S] {c : Con S} :
    c.IsGroupCongruence ↔ conTrace c = ⊤ := by
  rw [isGroupCongruence_iff_forall_idempotent_rel]
  refine ⟨fun h ↦ Con.ext fun e f ↦
      ⟨fun _ ↦ trivial, fun _ ↦ h e.val e.isIdempotent f.val f.isIdempotent⟩,
    fun h e he f hf ↦ ?_⟩
  have hrel : conTrace c ⟨e, he⟩ ⟨f, hf⟩ := by
    rw [h]
    trivial
  exact hrel

/-- A congruence `conOfPair P` on a nonempty inverse semigroup is a group congruence if and only
if `P.trace = ⊤`. -/
theorem isGroupCongruence_conOfPair_iff [Nonempty S] (P : CongruencePair S) :
    (conOfPair P).IsGroupCongruence ↔ P.trace = ⊤ := by
  rw [isGroupCongruence_iff_conTrace_eq_top, conTrace_conOfPair]

/-- Construct a congruence pair with universal trace `⊤` from a normal inverse subsemigroup `K`
closed under right-idempotent cancellation (`e ∈ idempotents S → a * e ∈ K → a ∈ K`). -/
@[expose] def CongruencePair.ofTopTrace (K : NormalSubsemigroup S)
    (hK : ∀ ⦃a e : S⦄, e ∈ idempotents S → a * e ∈ K → a ∈ K) : CongruencePair S where
  ker := K
  trace := ⊤
  isNormalTrace := isNormalTrace_top
  mem_ker_of_mul_idempotent _ e hae _ := hK e.isIdempotent hae
  trace_mul_star_self _ _ := trivial

/-- The congruence pair `CongruencePair.ofTopTrace K hK` has kernel `K` and trace `⊤`. -/
@[simp, grind =]
lemma CongruencePair.ofTopTrace_ker (K : NormalSubsemigroup S)
    (hK : ∀ ⦃a e : S⦄, e ∈ idempotents S → a * e ∈ K → a ∈ K) :
    (CongruencePair.ofTopTrace K hK).ker = K := rfl

/-- The trace of `CongruencePair.ofTopTrace K hK` is `⊤`. -/
@[simp, grind =]
lemma CongruencePair.ofTopTrace_trace (K : NormalSubsemigroup S)
    (hK : ∀ ⦃a e : S⦄, e ∈ idempotents S → a * e ∈ K → a ∈ K) :
    (CongruencePair.ofTopTrace K hK).trace = ⊤ := rfl

/-- Characterization of when `(K, ⊤)` is a congruence pair of $S$. -/
theorem isCongruencePair_top_iff {K : Set S} :
    IsCongruencePair K (⊤ : Con (_root_.Semigroup.IdempotentPoset S)) ↔
      IsNormalSubsemigroup K ∧ ∀ ⦃a e : S⦄, e ∈ idempotents S → a * e ∈ K → a ∈ K := by
  rw [isCongruencePair_iff]
  refine ⟨fun ⟨hK, _, hcp1, _⟩ ↦ ⟨hK, fun a e he hae ↦ hcp1 (e := ⟨e, he⟩) hae trivial⟩,
    fun ⟨hK, h⟩ ↦ ⟨hK, isNormalTrace_top, fun _ e hae _ ↦ h e.isIdempotent hae,
      fun _ _ ↦ trivial⟩⟩

/-- When `S` is nonempty, `conOfPair (CongruencePair.ofTopTrace K hK)` is a group congruence with
kernel `K`. -/
theorem isGroupCongruence_conOfPair_ofTopTrace [Nonempty S] (K : NormalSubsemigroup S)
    (hK : ∀ ⦃a e : S⦄, e ∈ idempotents S → a * e ∈ K → a ∈ K) :
    (conOfPair (CongruencePair.ofTopTrace K hK)).IsGroupCongruence ∧
      conKer (conOfPair (CongruencePair.ofTopTrace K hK)) = K :=
  ⟨(isGroupCongruence_conOfPair_iff _).mpr rfl, conKer_conOfPair _⟩

end GroupCongruences

end PaperLib.InverseSemigroup

/-! ### 7. Specialization to Clifford Semigroups -/

namespace PaperLib.Semigroup

section CliffordCongruencePairs

variable {S : Type*} [InverseSemigroup S]

/-- On a Clifford semigroup, `(K, τ)` is a congruence pair iff `K` is a normal inverse subsemigroup
and `(CP1)` holds (both trace-normality and `(CP2)` are automatic). -/
theorem IsCliffordSemigroup.isCongruencePair_iff (hC : _root_.Semigroup.IsCliffordSemigroup S)
    {K : Set S} {τ : Con (_root_.Semigroup.IdempotentPoset S)} :
    PaperLib.InverseSemigroup.IsCongruencePair K τ ↔
      PaperLib.InverseSemigroup.IsNormalSubsemigroup K ∧
        ∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
          a * e.val ∈ K →
            τ e ⟨star a * a, _root_.InverseSemigroup.star_mul_self_mem_idempotents a⟩ →
              a ∈ K := by
  rw [PaperLib.InverseSemigroup.isCongruencePair_iff]
  refine ⟨fun ⟨hK, _, hcp1, _⟩ ↦ ⟨hK, hcp1⟩, fun ⟨hK, hcp1⟩ ↦
    ⟨hK, IsCliffordSemigroup.isNormalTrace hC τ, hcp1, fun k _ ↦ ?_⟩⟩
  have hkk : (⟨k * star k, _root_.InverseSemigroup.mul_star_self_mem_idempotents k⟩ :
        _root_.Semigroup.IdempotentPoset S) =
      ⟨star k * k, _root_.InverseSemigroup.star_mul_self_mem_idempotents k⟩ :=
    _root_.Semigroup.IdempotentPoset.ext (hC.mul_star_eq_star_mul k)
  rw [hkk]
  exact τ.refl _

/-- Construct a `CongruencePair S` on a Clifford semigroup from a normal inverse subsemigroup `K`,
any congruence `τ` on `Semigroup.IdempotentPoset S`, and axiom `(CP1)` alone. -/
@[expose] def IsCliffordSemigroup.mkCongruencePair (hC : _root_.Semigroup.IsCliffordSemigroup S)
    (K : PaperLib.InverseSemigroup.NormalSubsemigroup S)
    (τ : Con (_root_.Semigroup.IdempotentPoset S))
    (hcp1 : ∀ ⦃a : S⦄ ⦃e : _root_.Semigroup.IdempotentPoset S⦄,
      a * e.val ∈ K →
        τ e ⟨star a * a, _root_.InverseSemigroup.star_mul_self_mem_idempotents a⟩ →
          a ∈ K) :
    PaperLib.InverseSemigroup.CongruencePair S where
  ker := K
  trace := τ
  isNormalTrace := IsCliffordSemigroup.isNormalTrace hC τ
  mem_ker_of_mul_idempotent := hcp1
  trace_mul_star_self k _ := by
    have hkk : (⟨k * star k, _root_.InverseSemigroup.mul_star_self_mem_idempotents k⟩ :
          _root_.Semigroup.IdempotentPoset S) =
        ⟨star k * k, _root_.InverseSemigroup.star_mul_self_mem_idempotents k⟩ :=
      _root_.Semigroup.IdempotentPoset.ext (hC.mul_star_eq_star_mul k)
    rw [hkk]
    exact τ.refl _

end CliffordCongruencePairs

end PaperLib.Semigroup

/-! ### 8. Sharpness Counterexamples -/

namespace PaperLib.InverseSemigroup

section SharpnessCounterexamples

/-- Sharpness of inversion closure in `IsNormalSubsemigroup`: on
`Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)`, the nonnegative subsemigroup
`K = {x | 0 ≤ Multiplicative.toAdd x.val}` is closed under multiplication, contains all
idempotents, is conjugation-invariant, and satisfies `a * e ∈ K → a ∈ K`, yet the induced relation
`fun a b ↦ a * star b ∈ K` fails to be symmetric. -/
theorem exists_nonSymmetric_rel_of_not_star_mem :
    ∃ K : Set (_root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)),
      (∀ ⦃a b : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)⦄,
        a ∈ K → b ∈ K → a * b ∈ K) ∧
      idempotents (_root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)) ⊆ K ∧
      (∀ ⦃a k : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)⦄,
        k ∈ K → star a * k * a ∈ K) ∧
      (∀ ⦃a e : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)⦄,
        e ∈ idempotents (_root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)) →
          a * e ∈ K → a ∈ K) ∧
      ¬ Std.Symm (fun a b : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ) ↦
        a * star b ∈ K) := by
  let K : Set (_root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ)) :=
    {x | (0 : ℤ) ≤ Multiplicative.toAdd x.val}
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    change (0 : ℤ) ≤ Multiplicative.toAdd (a.val * b.val)
    rw [toAdd_mul]
    exact add_nonneg ha hb
  · intro e he
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    change (0 : ℤ) ≤ Multiplicative.toAdd e.val
    rw [he1]
    exact le_rfl
  · intro a k hk
    have hconj : star a * k * a = k := by
      change a⁻¹ * k * a = k
      apply _root_.Semigroup.GroupAsInverseSemigroup.ext
      change a.val⁻¹ * k.val * a.val = k.val
      rw [mul_comm a.val⁻¹ k.val, mul_assoc, inv_mul_cancel, mul_one]
    rwa [hconj]
  · intro a e he hae
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    rwa [he1, mul_one] at hae
  · intro hsymm
    let x₁ : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ) :=
      ⟨Multiplicative.ofAdd (1 : ℤ)⟩
    let x₀ : _root_.Semigroup.GroupAsInverseSemigroup (Multiplicative ℤ) :=
      ⟨Multiplicative.ofAdd (0 : ℤ)⟩
    have h10 : x₁ * star x₀ ∈ K := by
      change (0 : ℤ) ≤ Multiplicative.toAdd (x₁.val * x₀.val⁻¹)
      have h0 : x₀.val = 1 := rfl
      rw [h0, inv_one, mul_one]
      exact zero_le_one
    have h01 : x₀ * star x₁ ∈ K := hsymm.symm _ _ h10
    have hle : (0 : ℤ) ≤ -1 := by
      change (0 : ℤ) ≤ Multiplicative.toAdd (x₀.val * x₁.val⁻¹) at h01
      simpa only [x₀, x₁, toAdd_mul, toAdd_inv, toAdd_ofAdd, zero_add] using h01
    omega

/-- Sharpness of `(CP2)` on non-Clifford inverse semigroups: on `PartialPerm ℕ`, the pair
`(⊤ : NormalSubsemigroup (PartialPerm ℕ), ⊥)` satisfies `IsNormalSubsemigroup`, `IsNormalTrace`,
and `(CP1)`, yet fails `(CP2)` at `PartialPerm.shift01`, and the induced relation
`fun a b ↦ star a * a = star b * b ∧ a * star b ∈ (⊤ : NormalSubsemigroup (PartialPerm ℕ))` is not
compatible with left multiplication (`id1 * shift01` vs `id1 * id1`). -/
theorem not_left_mul_compat_of_not_trace_mul_star_self :
    let K : NormalSubsemigroup (PartialPerm ℕ) := ⊤
    let τ : Con (_root_.Semigroup.IdempotentPoset (PartialPerm ℕ)) := ⊥
    IsNormalSubsemigroup (K : Set (PartialPerm ℕ)) ∧
    IsNormalTrace τ ∧
    (∀ ⦃a : PartialPerm ℕ⦄ ⦃e : _root_.Semigroup.IdempotentPoset (PartialPerm ℕ)⦄,
      a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
    (¬ ∀ ⦃k : PartialPerm ℕ⦄, k ∈ K →
      τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩) ∧
    ¬ (∀ ⦃a b c : PartialPerm ℕ⦄,
      (τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
          ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ K) →
        τ ⟨star (c * a) * (c * a), star_mul_self_mem_idempotents (c * a)⟩
          ⟨star (c * b) * (c * b), star_mul_self_mem_idempotents (c * b)⟩ ∧
          (c * a) * star (c * b) ∈ K) := by
  refine ⟨isNormalSubsemigroup_univ, isNormalTrace_bot,
    fun _ _ _ _ ↦ trivial, ?_, ?_⟩
  · intro hcp2
    have hbot : (⟨PartialPerm.shift01 * star PartialPerm.shift01,
          mul_star_self_mem_idempotents PartialPerm.shift01⟩ :
          _root_.Semigroup.IdempotentPoset (PartialPerm ℕ)) =
        ⟨star PartialPerm.shift01 * PartialPerm.shift01,
          star_mul_self_mem_idempotents PartialPerm.shift01⟩ :=
      hcp2 (NormalSubsemigroup.mem_top PartialPerm.shift01)
    have hmul : PartialPerm.shift01 * star PartialPerm.shift01 = PartialPerm.id0 := by
      rw [PartialPerm.star_shift01]
      exact PartialPerm.ext (PEquiv.single_trans_single 0 1 0)
    have hsmul : star PartialPerm.shift01 * PartialPerm.shift01 = PartialPerm.id1 := by
      rw [PartialPerm.star_shift01]
      exact PartialPerm.ext (PEquiv.single_trans_single 1 0 1)
    have hid : PartialPerm.id0 = PartialPerm.id1 :=
      hmul ▸ hsmul ▸ congrArg _root_.Semigroup.IdempotentPoset.val hbot
    exact PartialPerm.id0_ne_id1 hid
  · intro hcompat
    have hsmul : star PartialPerm.shift01 * PartialPerm.shift01 = PartialPerm.id1 := by
      rw [PartialPerm.star_shift01]
      exact PartialPerm.ext (PEquiv.single_trans_single 1 0 1)
    have hid1_sq : star PartialPerm.id1 * PartialPerm.id1 = PartialPerm.id1 := by
      rw [star_eq_self_of_mem_idempotents PartialPerm.id1_mem_idempotents,
        mem_idempotents_iff.mp PartialPerm.id1_mem_idempotents]
    have hrel : (⊥ : Con (_root_.Semigroup.IdempotentPoset (PartialPerm ℕ)))
        ⟨star PartialPerm.shift01 * PartialPerm.shift01,
          star_mul_self_mem_idempotents PartialPerm.shift01⟩
        ⟨star PartialPerm.id1 * PartialPerm.id1,
          star_mul_self_mem_idempotents PartialPerm.id1⟩ := by
      change (⟨star PartialPerm.shift01 * PartialPerm.shift01, _⟩ :
          _root_.Semigroup.IdempotentPoset (PartialPerm ℕ)) =
        ⟨star PartialPerm.id1 * PartialPerm.id1, _⟩
      exact _root_.Semigroup.IdempotentPoset.ext (hsmul.trans hid1_sq.symm)
    have hleft := (hcompat (c := PartialPerm.id1) ⟨hrel, NormalSubsemigroup.mem_top _⟩).1
    have hval :
        star (PartialPerm.id1 * PartialPerm.shift01) *
            (PartialPerm.id1 * PartialPerm.shift01) =
          star (PartialPerm.id1 * PartialPerm.id1) * (PartialPerm.id1 * PartialPerm.id1) :=
      congrArg _root_.Semigroup.IdempotentPoset.val hleft
    have hzero : PartialPerm.id1 * PartialPerm.shift01 = ⟨⊥⟩ :=
      PartialPerm.ext_mem_iff fun x y ↦ by
        simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, PartialPerm.toPEquiv_id1,
          PartialPerm.toPEquiv_shift01, PEquiv.mem_single_iff]
        refine ⟨fun ⟨z, ⟨_, hzx⟩, hzy, _⟩ ↦ absurd (hzx.symm.trans hzy) (by decide),
          fun h ↦ False.elim (by cases h)⟩
    have h1_mem : (1 : ℕ) ∈ (star (PartialPerm.id1 * PartialPerm.id1) *
        (PartialPerm.id1 * PartialPerm.id1)).toPEquiv 1 := by
      rw [mem_idempotents_iff.mp PartialPerm.id1_mem_idempotents, hid1_sq]
      exact (PEquiv.mem_single_iff 1 1 1 1).mpr ⟨rfl, rfl⟩
    rw [← hval, hzero] at h1_mem
    rcases (PEquiv.mem_trans _ _ _ _).mp h1_mem with ⟨z, -, hz⟩
    cases hz

end SharpnessCounterexamples

end PaperLib.InverseSemigroup
