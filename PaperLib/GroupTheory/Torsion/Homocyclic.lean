module

public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Injective

import TauCeti.Data.ZMod.Divisibility

/-!
# Homocyclic Bounded-Exponent $p$-Groups and Prüfer's First Theorem

This module develops constant socle height $(p, m)$ and modular evaluation homomorphisms for
bounded-exponent additive commutative groups, element orders and order sets in homocyclic $p$-groups
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$, the homocyclic structure theorem and full
characterization for groups of constant socle height $(p, m)$, Baer's criterion for arbitrary
direct sums $\bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z})$ over $\mathbb{Z}/N\mathbb{Z}$, and
Prüfer's first theorem decomposing every bounded-exponent abelian $p$-group into a direct sum of
cyclic $p$-groups.

## Main declarations

- `AddCommGroup.HasConstantSocleHeight`: predicate expressing that $p^m \cdot x = 0$ on $A$ and
  every $p$-socle element lifts along multiplication by $p^{m - 1}$.
- `AddCommGroup.zmodEvalHom`, `AddCommGroup.modularEvalHom`, `AddCommGroup.modularEvalLinearMap`:
  single-generator and indexed modular evaluation homomorphisms and their
  $(\mathbb{Z}/N\mathbb{Z})$-linear map bridges out of $\mathbb{Z}/N\mathbb{Z}$ and
  $\bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z})$.
- `DirectSum.nsmul_zmod_eq_zero`, `DirectSum.isAddPGroup_zmod_pow`,
  `DirectSum.addOrderOf_of_zmod_prime_pow_sub`, `DirectSum.addOrderSet_univ_zmod_prime_pow`,
  `AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow`: torsion, element orders, extended
  order sets, and constant socle height of homocyclic $p$-groups.
- `AddCommGroup.modularEvalHom_injective_of_linearIndependent`,
  `AddCommGroup.modularEvalHom_bijective_of_basis`, `AddCommGroup.homocyclicAddEquivOfSocleBasis`,
  `AddCommGroup.HasConstantSocleHeight.homocyclicAddEquiv`,
  `AddCommGroup.hasConstantSocleHeight_iff_exists_addEquiv_directSum`: constant-socle-height
  homocyclic structure theorem and isomorphism characterization.
- `Module.Baer.directSum_zmod`,
  `AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero`: Baer's criterion for
  free $(\mathbb{Z}/N\mathbb{Z})$-modules and Prüfer's first theorem.
-/

@[expose] public section

open scoped DirectSum

/-! ### Constant Socle Height and Modular Evaluation Homomorphisms -/

section ConstantSocleHeightAndModularEvaluation
namespace AddCommGroup

/-- An additive commutative group $A$ has *constant socle height* $(p, m)$ if $p^m \cdot x = 0$ for
every $x \in A$ and every $x \in A[p]$ satisfies $p^{m - 1} \cdot y = x$ for some $y \in A$. -/
def HasConstantSocleHeight (A : Type*) [AddCommGroup A] (p m : ℕ) : Prop :=
  (∀ x : A, p ^ m • x = 0) ∧ ∀ x ∈ AddCommGroup.pSocle A p, ∃ y : A, p ^ (m - 1) • y = x

/-- Definitional unfolding of `AddCommGroup.HasConstantSocleHeight A p m`. -/
lemma hasConstantSocleHeight_def (A : Type*) [AddCommGroup A] (p m : ℕ) :
    HasConstantSocleHeight A p m = ((∀ x : A, p ^ m • x = 0) ∧
      ∀ x ∈ AddCommGroup.pSocle A p, ∃ y : A, p ^ (m - 1) • y = x) := rfl

/-- An additive commutative group $A$ has constant socle height $(p, m)$ if and only if
$p^m \cdot x = 0$ for all $x \in A$ and every element of $A[p]$ lifts along $p^{m - 1}$. -/
@[simp, grind =] lemma hasConstantSocleHeight_iff {A : Type*} [AddCommGroup A] {p m : ℕ} :
    HasConstantSocleHeight A p m ↔ (∀ x : A, p ^ m • x = 0) ∧
      ∀ x ∈ AddCommGroup.pSocle A p, ∃ y : A, p ^ (m - 1) • y = x := Iff.rfl

/-- Every element of a group of constant socle height $(p, m)$ is annihilated by $p^m$. -/
theorem HasConstantSocleHeight.pow_nsmul_eq_zero {A : Type*} [AddCommGroup A] {p m : ℕ}
    (h : HasConstantSocleHeight A p m) (x : A) : p ^ m • x = 0 := h.1 x

/-- Every $p$-socle element of a group of constant socle height $(p, m)$ lifts along $p^{m - 1}$. -/
theorem HasConstantSocleHeight.exists_pow_pred_nsmul_eq {A : Type*} [AddCommGroup A] {p m : ℕ}
    (h : HasConstantSocleHeight A p m) {x : A} (hx : x ∈ AddCommGroup.pSocle A p) :
    ∃ y : A, p ^ (m - 1) • y = x := h.2 x hx

/-- Every group of constant socle height $(p, m)$ is an additive $p$-group. -/
theorem HasConstantSocleHeight.isAddPGroup {A : Type*} [AddCommGroup A] {p m : ℕ}
    (h : HasConstantSocleHeight A p m) : IsAddPGroup p A := fun x ↦ ⟨m, h.1 x⟩

/-- Every subsingleton additive commutative group has constant socle height $(p, m)$. -/
theorem hasConstantSocleHeight_of_subsingleton (A : Type*) [AddCommGroup A] [Subsingleton A]
    (p m : ℕ) : HasConstantSocleHeight A p m :=
  ⟨fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Constant socle height $(p, 0)$ holds if and only if $A$ is a subsingleton. -/
theorem hasConstantSocleHeight_zero_iff {A : Type*} [AddCommGroup A] {p : ℕ} :
    HasConstantSocleHeight A p 0 ↔ Subsingleton A := by
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_, fun _ ↦
    hasConstantSocleHeight_of_subsingleton A p 0⟩
  simpa using h.1 x

/-- Constant socle height $(p, 1)$ holds if and only if $p \cdot x = 0$ for every $x \in A$. -/
theorem hasConstantSocleHeight_one_iff {A : Type*} [AddCommGroup A] {p : ℕ} :
    HasConstantSocleHeight A p 1 ↔ ∀ x : A, p • x = 0 := by simp

/-- For an additive commutative group $A$ annihilated by $N \in \mathbb{N}$ and $a \in A$, the
unique additive homomorphism $\varepsilon_a : \mathbb{Z}/N\mathbb{Z} \to^+ A$ sending $k \bmod N$
to $k \cdot a$. -/
def zmodEvalHom {A : Type*} [AddCommGroup A] {N : ℕ} (hN : ∀ x : A, N • x = 0) (a : A) :
    ZMod N →+ A :=
  ZMod.lift N ⟨zmultiplesHom A a, (zmultiplesHom_apply A a (N : ℤ)).trans
    ((natCast_zsmul a N).trans (hN a))⟩

/-- Definitional unfolding of `AddCommGroup.zmodEvalHom` via `ZMod.lift`. -/
lemma zmodEvalHom_def {A : Type*} [AddCommGroup A] {N : ℕ} (hN : ∀ x : A, N • x = 0) (a : A) :
    zmodEvalHom hN a = ZMod.lift N ⟨zmultiplesHom A a, (zmultiplesHom_apply A a (N : ℤ)).trans
      ((natCast_zsmul a N).trans (hN a))⟩ := rfl

/-- Evaluation of `AddCommGroup.zmodEvalHom` on an integer cast $k \in \mathbb{Z}$. -/
@[simp, grind =] lemma zmodEvalHom_intCast {A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) (a : A) (k : ℤ) : zmodEvalHom hN a (k : ZMod N) = k • a := by
  rw [zmodEvalHom_def, ZMod.lift_coe, zmultiplesHom_apply]

/-- Evaluation of `AddCommGroup.zmodEvalHom` on a natural-number cast $k \in \mathbb{N}$. -/
@[simp, grind =] lemma zmodEvalHom_natCast {A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) (a : A) (k : ℕ) : zmodEvalHom hN a (k : ZMod N) = k • a := by
  rw [← Int.cast_natCast k, zmodEvalHom_intCast, natCast_zsmul]

/-- Evaluation of `AddCommGroup.zmodEvalHom` at $1 \in \mathbb{Z}/N\mathbb{Z}$. -/
@[simp, grind =] lemma zmodEvalHom_one {A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) (a : A) : zmodEvalHom hN a 1 = a := by
  simpa using zmodEvalHom_natCast hN a 1

/-- For $N \ne 0$, `AddCommGroup.zmodEvalHom` evaluates at $c \in \mathbb{Z}/N\mathbb{Z}$ as
`c.val • a`. -/
theorem zmodEvalHom_eq_val_nsmul {A : Type*} [AddCommGroup A] {N : ℕ} [NeZero N]
    (hN : ∀ x : A, N • x = 0) (a : A) (c : ZMod N) : zmodEvalHom hN a c = c.val • a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact zmodEvalHom_natCast hN a c.val

/-- When $A$ carries a $(\mathbb{Z}/N\mathbb{Z})$-module structure, `AddCommGroup.zmodEvalHom`
agrees with scalar multiplication $c \mapsto c \cdot a$. -/
theorem zmodEvalHom_eq_smul {A : Type*} [AddCommGroup A] {N : ℕ} [Module (ZMod N) A]
    (hN : ∀ x : A, N • x = 0) (a : A) (c : ZMod N) : zmodEvalHom hN a c = c • a := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
  rw [zmodEvalHom_intCast, Int.cast_smul_eq_zsmul]

/-- Uniqueness of `AddCommGroup.zmodEvalHom`: any additive homomorphism
$f : \mathbb{Z}/N\mathbb{Z} \to^+ A$ sending $1$ to $a$ equals `zmodEvalHom hN a`. -/
theorem eq_zmodEvalHom_of_apply_one {A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) {a : A} {f : ZMod N →+ A} (hf : f 1 = a) : f = zmodEvalHom hN a := by
  ext x; obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hk1 : (k : ZMod N) = k • (1 : ZMod N) := by simp
  rw [zmodEvalHom_intCast, hk1, map_zsmul, hf]

/-- An additive homomorphism $f : \mathbb{Z}/N\mathbb{Z} \to^+ A$ equals `zmodEvalHom hN a` if and
only if $f(k \bmod N) = k \cdot a$ for every $k \in \mathbb{N}$. -/
theorem eq_zmodEvalHom_iff {A : Type*} [AddCommGroup A] {N : ℕ} (hN : ∀ x : A, N • x = 0)
    {a : A} {f : ZMod N →+ A} : f = zmodEvalHom hN a ↔ ∀ k : ℕ, f (k : ZMod N) = k • a :=
  ⟨fun h k ↦ h ▸ zmodEvalHom_natCast hN a k,
    fun h ↦ eq_zmodEvalHom_of_apply_one hN (by simpa using h 1)⟩

/-- $(\mathbb{Z}/N\mathbb{Z})$-linear lift of `AddCommGroup.zmodEvalHom` when $A$ carries a
$(\mathbb{Z}/N\mathbb{Z})$-module structure. -/
def zmodEvalLinearMap {A : Type*} [AddCommGroup A] {N : ℕ} [Module (ZMod N) A]
    (hN : ∀ x : A, N • x = 0) (a : A) : ZMod N →ₗ[ZMod N] A := (zmodEvalHom hN a).toZModLinearMap N

/-- Definitional unfolding of `AddCommGroup.zmodEvalLinearMap`. -/
lemma zmodEvalLinearMap_def {A : Type*} [AddCommGroup A] {N : ℕ} [Module (ZMod N) A]
    (hN : ∀ x : A, N • x = 0) (a : A) :
    zmodEvalLinearMap hN a = (zmodEvalHom hN a).toZModLinearMap N := rfl

/-- Coercing `AddCommGroup.zmodEvalLinearMap` to a function agrees with
`AddCommGroup.zmodEvalHom`. -/
@[simp, grind =] lemma coe_zmodEvalLinearMap {A : Type*} [AddCommGroup A] {N : ℕ}
    [Module (ZMod N) A] (hN : ∀ x : A, N • x = 0) (a : A) :
    ⇑(zmodEvalLinearMap hN a) = zmodEvalHom hN a := rfl

/-- The underlying additive homomorphism of `AddCommGroup.zmodEvalLinearMap` is
`AddCommGroup.zmodEvalHom`. -/
@[simp, grind =] lemma zmodEvalLinearMap_toAddMonoidHom {A : Type*} [AddCommGroup A] {N : ℕ}
    [Module (ZMod N) A] (hN : ∀ x : A, N • x = 0) (a : A) :
    (zmodEvalLinearMap hN a).toAddMonoidHom = zmodEvalHom hN a := rfl

/-- For an additive commutative group $A$ annihilated by $N \in \mathbb{N}$ and an indexed family
$g : \iota \to A$, the modular evaluation homomorphism
$\Phi_g : \bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z}) \to^+ A$ sending $(c_i)_{i \in \iota}$
to $\sum_{i \in \iota} \varepsilon_{g_i}(c_i)$. -/
noncomputable def modularEvalHom {ι A : Type*} [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) (g : ι → A) : (⨁ _ : ι, ZMod N) →+ A :=
  let _ : DecidableEq ι := Classical.decEq ι
  DirectSum.toAddMonoid fun i ↦ zmodEvalHom hN (g i)

/-- Definitional unfolding of `AddCommGroup.modularEvalHom`. -/
lemma modularEvalHom_def {ι A : Type*} [AddCommGroup A] {N : ℕ} (hN : ∀ x : A, N • x = 0)
    (g : ι → A) : modularEvalHom hN g = (let _ : DecidableEq ι := Classical.decEq ι
      DirectSum.toAddMonoid fun i ↦ zmodEvalHom hN (g i)) := rfl

/-- Under `[DecidableEq ι]`, `AddCommGroup.modularEvalHom` coincides with
`DirectSum.toAddMonoid`. -/
theorem modularEvalHom_eq_toAddMonoid {ι A : Type*} [inst : DecidableEq ι] [AddCommGroup A]
    {N : ℕ} (hN : ∀ x : A, N • x = 0) (g : ι → A) :
    modularEvalHom hN g = DirectSum.toAddMonoid fun i ↦ zmodEvalHom hN (g i) := by
  rw [modularEvalHom_def]; congr!

/-- Evaluation of `AddCommGroup.modularEvalHom` on a single-coordinate element `DirectSum.of`. -/
@[simp, grind =] lemma modularEvalHom_of {ι A : Type*} [DecidableEq ι] [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) (g : ι → A) (i : ι) (c : ZMod N) :
    modularEvalHom hN g (DirectSum.of (fun _ : ι ↦ ZMod N) i c) = zmodEvalHom hN (g i) c := by
  rw [modularEvalHom_eq_toAddMonoid, DirectSum.toAddMonoid_of]

/-- Precomposing `AddCommGroup.modularEvalHom` with the $i$-th summand inclusion `DirectSum.of`
yields `AddCommGroup.zmodEvalHom hN (g i)`. -/
@[simp, grind =] lemma modularEvalHom_comp_of {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    {N : ℕ} (hN : ∀ x : A, N • x = 0) (g : ι → A) (i : ι) :
    (modularEvalHom hN g).comp (DirectSum.of (fun _ : ι ↦ ZMod N) i) = zmodEvalHom hN (g i) :=
  AddMonoidHom.ext fun c ↦ modularEvalHom_of hN g i c

/-- Explicit finite-support summation formula for `AddCommGroup.modularEvalHom`. -/
theorem modularEvalHom_apply {ι A : Type*} [DecidableEq ι] [AddCommGroup A] {N : ℕ}
    [∀ c : ZMod N, Decidable (c ≠ 0)] (hN : ∀ x : A, N • x = 0) (g : ι → A)
    (x : ⨁ _ : ι, ZMod N) :
    modularEvalHom hN g x = ∑ i ∈ x.support, zmodEvalHom hN (g i) (x i) := by
  have hx : x = ∑ i ∈ x.support, DirectSum.of (fun _ : ι ↦ ZMod N) i (x i) :=
    (DFinsupp.sum_single (f := x)).symm
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ modularEvalHom_of hN g i (x i)

/-- For $N \ne 0$, `AddCommGroup.modularEvalHom` evaluates as $\sum_{i \in \mathrm{supp}(x)}
(x_i).\mathrm{val} \cdot g_i$. -/
theorem modularEvalHom_apply_eq_sum_val_nsmul {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    {N : ℕ} [NeZero N] [∀ c : ZMod N, Decidable (c ≠ 0)] (hN : ∀ x : A, N • x = 0) (g : ι → A)
    (x : ⨁ _ : ι, ZMod N) : modularEvalHom hN g x = ∑ i ∈ x.support, (x i).val • g i := by
  rw [modularEvalHom_apply]
  exact Finset.sum_congr rfl fun i _ ↦ zmodEvalHom_eq_val_nsmul hN (g i) (x i)

/-- Universal uniqueness of `AddCommGroup.modularEvalHom`: an additive homomorphism
$f : \bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z}) \to^+ A$ equals `modularEvalHom hN g` if and
only if $f(e_i(1)) = g_i$ for every $i \in \iota$. -/
theorem eq_modularEvalHom_iff {ι A : Type*} [DecidableEq ι] [AddCommGroup A] {N : ℕ}
    (hN : ∀ x : A, N • x = 0) {g : ι → A} {f : (⨁ _ : ι, ZMod N) →+ A} :
    f = modularEvalHom hN g ↔ ∀ i : ι, f (DirectSum.of (fun _ : ι ↦ ZMod N) i 1) = g i := by
  refine ⟨fun h i ↦ by rw [h, modularEvalHom_of, zmodEvalHom_one], fun h ↦ ?_⟩
  refine DirectSum.addHom_ext' fun i ↦ ?_
  rw [modularEvalHom_comp_of]; exact eq_zmodEvalHom_of_apply_one hN (h i)

/-- $(\mathbb{Z}/N\mathbb{Z})$-linear lift of `AddCommGroup.modularEvalHom` when $A$ carries a
$(\mathbb{Z}/N\mathbb{Z})$-module structure. -/
noncomputable def modularEvalLinearMap {ι A : Type*} [AddCommGroup A] {N : ℕ} [Module (ZMod N) A]
    (hN : ∀ x : A, N • x = 0) (g : ι → A) : (⨁ _ : ι, ZMod N) →ₗ[ZMod N] A :=
  (modularEvalHom hN g).toZModLinearMap N

/-- Definitional unfolding of `AddCommGroup.modularEvalLinearMap`. -/
lemma modularEvalLinearMap_def {ι A : Type*} [AddCommGroup A] {N : ℕ} [Module (ZMod N) A]
    (hN : ∀ x : A, N • x = 0) (g : ι → A) :
    modularEvalLinearMap hN g = (modularEvalHom hN g).toZModLinearMap N := rfl

/-- Coercing `AddCommGroup.modularEvalLinearMap` to a function agrees with
`AddCommGroup.modularEvalHom`. -/
@[simp, grind =] lemma coe_modularEvalLinearMap {ι A : Type*} [AddCommGroup A] {N : ℕ}
    [Module (ZMod N) A] (hN : ∀ x : A, N • x = 0) (g : ι → A) :
    ⇑(modularEvalLinearMap hN g) = modularEvalHom hN g := rfl

/-- The underlying additive homomorphism of `AddCommGroup.modularEvalLinearMap` is
`AddCommGroup.modularEvalHom`. -/
@[simp, grind =] lemma modularEvalLinearMap_toAddMonoidHom {ι A : Type*} [AddCommGroup A] {N : ℕ}
    [Module (ZMod N) A] (hN : ∀ x : A, N • x = 0) (g : ι → A) :
    (modularEvalLinearMap hN g).toAddMonoidHom = modularEvalHom hN g := rfl

/-- Evaluation of `AddCommGroup.modularEvalLinearMap` on a single-coordinate basis element
`DirectSum.lof (ZMod N) ι (fun _ ↦ ZMod N) i c`. -/
theorem modularEvalLinearMap_lof {ι A : Type*} [DecidableEq ι] [AddCommGroup A] {N : ℕ}
    [Module (ZMod N) A] (hN : ∀ x : A, N • x = 0) (g : ι → A) (i : ι) (c : ZMod N) :
    modularEvalLinearMap hN g (DirectSum.lof (ZMod N) ι (fun _ : ι ↦ ZMod N) i c) = c • g i := by
  rw [coe_modularEvalLinearMap, DirectSum.lof_eq_of, modularEvalHom_of, zmodEvalHom_eq_smul]

end AddCommGroup
end ConstantSocleHeightAndModularEvaluation

/-! ### Element Orders and Constant Socle Height in Homocyclic $p$-Groups -/

section HomocyclicElementOrders

/-- Every element of $\bigoplus_{i \in \iota} (\mathbb{Z}/n\mathbb{Z})$ is annihilated by $n$. -/
@[simp, grind =]
theorem DirectSum.nsmul_zmod_eq_zero {ι : Type*} (n : ℕ) (x : ⨁ _ : ι, ZMod n) : n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

/-- Every homocyclic group $\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ is an additive
$p$-group. -/
theorem DirectSum.isAddPGroup_zmod_pow (ι : Type*) (p m : ℕ) :
    IsAddPGroup p (⨁ _ : ι, ZMod (p ^ m)) := fun x ↦ ⟨m, DirectSum.nsmul_zmod_eq_zero (p ^ m) x⟩

/-- For prime $p$ and $k \le m$, the residue class $p^{m - k} \bmod p^m$ in
$\mathbb{Z}/p^m\mathbb{Z}$ has additive order $p^k$. -/
theorem ZMod.addOrderOf_prime_pow_sub {p m k : ℕ} (hp : p.Prime) (hk : k ≤ m) :
    addOrderOf ((p ^ (m - k) : ℕ) : ZMod (p ^ m)) = p ^ k := by
  rw [ZMod.addOrderOf_coe _ (pow_pos hp.pos m).ne',
    Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le m k))]
  have hmul : p ^ m = p ^ k * p ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hmul, Nat.mul_div_left _ (pow_pos hp.pos (m - k))]

/-- For prime $p$ and $k \le m$, the single-coordinate element $e_i(p^{m - k})$ in
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ has additive order $p^k$. -/
theorem DirectSum.addOrderOf_of_zmod_prime_pow_sub {ι : Type*} [DecidableEq ι] (i : ι)
    {p m k : ℕ} (hp : p.Prime) (hk : k ≤ m) :
    addOrderOf (DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i ((p ^ (m - k) : ℕ) : ZMod (p ^ m))) =
      p ^ k :=
  (addOrderOf_injective (DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i) (DirectSum.of_injective i)
    _).trans (ZMod.addOrderOf_prime_pow_sub hp hk)

/-- For prime $p$ and $k \le m$, the single-coordinate element $e_i(p^{m - k})$ in
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ has extended additive order $p^k$. -/
theorem DirectSum.extAddOrderOf_of_zmod_prime_pow_sub {ι : Type*} [DecidableEq ι] (i : ι)
    {p m k : ℕ} (hp : p.Prime) (hk : k ≤ m) :
    extAddOrderOf (DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i ((p ^ (m - k) : ℕ) : ZMod (p ^ m))) =
      ((p ^ k : ℕ) : ℕ∞) :=
  (extAddOrderOf_eq_coe_iff (pow_pos hp.pos k)).mpr
    (DirectSum.addOrderOf_of_zmod_prime_pow_sub i hp hk)

/-- When $\iota$ is nonempty and $p$ is prime, the extended order set of
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ equals $\{p^k : 0 \le k \le m\}$. -/
theorem DirectSum.addOrderSet_univ_zmod_prime_pow {ι : Type*} [Nonempty ι] {p : ℕ}
    (hp : p.Prime) (m : ℕ) :
    addOrderSet (Set.univ : Set (⨁ _ : ι, ZMod (p ^ m))) = {((p ^ k : ℕ) : ℕ∞) | k ≤ m} := by
  classical
  refine Set.ext fun r ↦ ⟨?_, ?_⟩
  · rintro ⟨x, -, rfl⟩
    have hx_fin : IsOfFinAddOrder x := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨p ^ m, pow_pos hp.pos m, DirectSum.nsmul_zmod_eq_zero (p ^ m) x⟩
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp
      (addOrderOf_dvd_of_nsmul_eq_zero (DirectSum.nsmul_zmod_eq_zero (p ^ m) x))
    exact ⟨k, hk_le, (congrArg Nat.cast hk_eq).symm.trans
      (extAddOrderOf_of_isOfFinAddOrder hx_fin).symm⟩
  · rintro ⟨k, hk_le, rfl⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i ((p ^ (m - k) : ℕ) : ZMod (p ^ m)),
      Set.mem_univ _, DirectSum.extAddOrderOf_of_zmod_prime_pow_sub i hp hk_le⟩

/-- Additive equivalences preserve constant socle height $(p, m)$. -/
theorem AddCommGroup.HasConstantSocleHeight.map_addEquiv {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] {p m : ℕ} (hA : AddCommGroup.HasConstantSocleHeight A p m) (e : A ≃+ B) :
    AddCommGroup.HasConstantSocleHeight B p m := by
  refine ⟨fun y ↦ e.symm.injective (by simp [map_nsmul, hA.1]), fun y hy ↦ ?_⟩
  have hpy : p • e.symm y = 0 := by
    rw [← map_nsmul, AddCommGroup.mem_pSocle_iff.mp hy, map_zero]
  obtain ⟨x, hx⟩ := hA.2 (e.symm y) hpy
  exact ⟨e x, by rw [← map_nsmul, hx, e.apply_symm_apply]⟩

/-- Constant socle height $(p, m)$ is invariant under additive isomorphism. -/
theorem AddCommGroup.hasConstantSocleHeight_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {p m : ℕ} :
    AddCommGroup.HasConstantSocleHeight A p m ↔ AddCommGroup.HasConstantSocleHeight B p m :=
  ⟨fun h ↦ h.map_addEquiv e, fun h ↦ h.map_addEquiv e.symm⟩

private lemma zmod_pow_pred_nsmul_val_div {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {c : ZMod (p ^ m)} (hc : p • c = 0) :
    p ^ (m - 1) • (((c.val / p ^ (m - 1) : ℕ) : ZMod (p ^ m))) = c := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hdvd_mul : p ^ m ∣ p * c.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hc
  have hpow : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  have hdvd : p ^ (m - 1) ∣ c.val :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp ((dvd_of_eq hpow).trans hdvd_mul)
  rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

/-- For prime $p$ and $m \ge 1$, every element $c \in \mathbb{Z}/p^m\mathbb{Z}$ with $p \cdot c = 0$
satisfies $p^{m - 1} \cdot y = c$ for some $y \in \mathbb{Z}/p^m\mathbb{Z}$. -/
theorem ZMod.exists_pow_pred_nsmul_eq_of_nsmul_eq_zero {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {c : ZMod (p ^ m)} (hc : p • c = 0) : ∃ y : ZMod (p ^ m), p ^ (m - 1) • y = c :=
  ⟨((c.val / p ^ (m - 1) : ℕ) : ZMod (p ^ m)), zmod_pow_pred_nsmul_val_div hp hm hc⟩

/-- Whenever $p$ is prime and $m \ge 1$, the cyclic group $\mathbb{Z}/p^m\mathbb{Z}$ has constant
socle height $(p, m)$. -/
theorem AddCommGroup.hasConstantSocleHeight_zmod_prime_pow {p m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) : AddCommGroup.HasConstantSocleHeight (ZMod (p ^ m)) p m :=
  ⟨fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ m)), ZMod.natCast_self, zero_smul],
    fun _ hx ↦ ZMod.exists_pow_pred_nsmul_eq_of_nsmul_eq_zero hp hm
      (AddCommGroup.mem_pSocle_iff.mp hx)⟩

/-- Whenever $p$ is prime and $m \ge 1$, the homocyclic group
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ has constant socle height $(p, m)$. -/
theorem AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow (ι : Type*) {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    AddCommGroup.HasConstantSocleHeight (⨁ _ : ι, ZMod (p ^ m)) p m := by
  refine ⟨DirectSum.nsmul_zmod_eq_zero (p ^ m), fun x hx ↦ ?_⟩
  rw [AddCommGroup.mem_pSocle_iff] at hx
  let y : ⨁ _ : ι, ZMod (p ^ m) :=
    DFinsupp.mapRange (fun _ (c : ZMod (p ^ m)) ↦ ((c.val / p ^ (m - 1) : ℕ) : ZMod (p ^ m)))
      (fun _ ↦ by simp) x
  refine ⟨y, DFinsupp.ext fun i ↦ ?_⟩
  have hxi : p • x i = 0 := by rw [← DFinsupp.nsmul_apply, hx, DFinsupp.zero_apply]
  exact zmod_pow_pred_nsmul_val_div hp hm hxi

/-- Explicit positive witness: $\bigoplus_{i \in \mathrm{Fin}\,2} (\mathbb{Z}/4\mathbb{Z})$ is a
nontrivial group of constant socle height $(2, 2)$. -/
theorem AddCommGroup.hasConstantSocleHeight_fin_two_zmod_four :
    Nontrivial (⨁ _ : Fin 2, ZMod 4) ∧
      AddCommGroup.HasConstantSocleHeight (⨁ _ : Fin 2, ZMod 4) 2 2 := by
  refine ⟨⟨0, DirectSum.of (fun _ : Fin 2 ↦ ZMod 4) 0 1, fun h ↦ ?_⟩,
    AddCommGroup.hasConstantSocleHeight_directSum_zmod_prime_pow (Fin 2) (m := 2) Nat.prime_two
      (by omega)⟩
  have h0 := DFunLike.congr_fun h 0
  rw [DFinsupp.zero_apply, DirectSum.of_eq_same] at h0
  exact (by decide : (0 : ZMod 4) ≠ 1) h0

/-- Explicit negative witness: $(\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$ is a
nontrivial $4$-torsion group failing constant socle height $(2, 2)$. -/
theorem AddCommGroup.not_hasConstantSocleHeight_zmod_four_prod_zmod_two :
    Nontrivial (ZMod 4 × ZMod 2) ∧ (∀ x : ZMod 4 × ZMod 2, 2 ^ 2 • x = 0) ∧
      ¬ AddCommGroup.HasConstantSocleHeight (ZMod 4 × ZMod 2) 2 2 := by
  refine ⟨inferInstance, by decide, fun h ↦ ?_⟩
  have hsoc : ((0 : ZMod 4), (1 : ZMod 2)) ∈ AddCommGroup.pSocle (ZMod 4 × ZMod 2) 2 := by
    rw [AddCommGroup.mem_pSocle_iff]; decide
  obtain ⟨⟨_, b⟩, hb⟩ := h.2 _ hsoc
  have hb2 : (2 : ℕ) • b = (1 : ZMod 2) := congrArg Prod.snd hb
  have hb0 : ∀ z : ZMod 2, (2 : ℕ) • z = 0 := by decide
  exact one_ne_zero (hb2.symm.trans (hb0 b))

/-- Non-vacuity witness: there exists a nontrivial additive commutative group of constant socle
height $(2, 2)$. -/
theorem AddCommGroup.exists_nontrivial_hasConstantSocleHeight :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A),
      AddCommGroup.HasConstantSocleHeight A 2 2 :=
  let ⟨hnt, hA⟩ := AddCommGroup.hasConstantSocleHeight_fin_two_zmod_four
  ⟨⨁ _ : Fin 2, ZMod 4, inferInstance, hnt, hA⟩

/-- Non-tautology witness: there exists a nontrivial $4$-torsion additive commutative group failing
constant socle height $(2, 2)$. -/
theorem AddCommGroup.exists_nontrivial_not_hasConstantSocleHeight :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Nontrivial A),
      (∀ x : A, 2 ^ 2 • x = 0) ∧ ¬ AddCommGroup.HasConstantSocleHeight A 2 2 :=
  let ⟨hnt, h4, hnot⟩ := AddCommGroup.not_hasConstantSocleHeight_zmod_four_prod_zmod_two
  ⟨ZMod 4 × ZMod 2, inferInstance, hnt, h4, hnot⟩

end HomocyclicElementOrders

/-! ### Constant-Socle-Height Homocyclic Structure Theorem -/

section ConstantSocleHeightStructure
attribute [local instance] AddCommGroup.instModuleZModPSocle
namespace AddCommGroup

private lemma dvd_of_sum_mul_pow_pred_nsmul_eq_zero {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    {b : ι → AddCommGroup.pSocle A p} (hb : LinearIndependent (ZMod p) b)
    {g : ι → A} (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) {S : Finset ι} {f : ι → ℕ}
    (hsum : ∑ i ∈ S, (f i * p ^ (m - 1)) • g i = 0) : ∀ i ∈ S, p ∣ f i := by
  have hsoc_sum : ∑ i ∈ S, (f i : ZMod p) • b i = 0 := by
    apply (AddCommGroup.pSocle A p).subtype_injective
    rw [map_zero, map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_subtype, AddSubgroup.coe_nsmul, ← hg i, mul_nsmul']
  intro i hi; rw [← ZMod.natCast_eq_zero_iff]
  exact linearIndependent_iff'.mp hb S (fun j ↦ (f j : ZMod p)) hsoc_sum i hi

/-- If $(b_i)_{i \in \iota}$ is $(\mathbb{Z}/p\mathbb{Z})$-linearly independent in $A[p]$ ($p$
prime, $p^m \cdot A = 0$) and $p^{m - 1} \cdot g_i = b_i$ for all $i \in \iota$, then
`AddCommGroup.modularEvalHom hbound g` is injective. -/
theorem modularEvalHom_injective_of_linearIndependent {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0) {b : ι → AddCommGroup.pSocle A p}
    (hb : LinearIndependent (ZMod p) b) {g : ι → A} (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) :
    Function.Injective (modularEvalHom hbound g) := by
  classical
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  rw [injective_iff_map_eq_zero]; intro x hx
  rw [modularEvalHom_apply_eq_sum_val_nsmul] at hx
  have hdvd_pow : ∀ k ≤ m, ∀ i ∈ x.support, p ^ k ∣ (x i).val := by
    intro k; induction k with
    | zero => exact fun _ _ _ ↦ one_dvd _
    | succ k ih =>
      intro hk_le
      have hk_prev : ∀ i ∈ x.support, p ^ k ∣ (x i).val := ih (Nat.le_of_succ_le hk_le)
      let q : ι → ℕ := fun i ↦ (x i).val / p ^ k
      have hscaled : ∑ i ∈ x.support, (q i * p ^ (m - 1)) • g i = 0 := by
        have h0 : p ^ (m - 1 - k) • (∑ i ∈ x.support, (x i).val • g i) = 0 := by
          rw [hx, nsmul_zero]
        rw [Finset.smul_sum] at h0
        refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans h0
        rw [← mul_nsmul']; congr 1
        have hval : (x i).val = q i * p ^ k := (Nat.div_mul_cancel (hk_prev i hi)).symm
        have hexp : p ^ (m - 1) = p ^ k * p ^ (m - 1 - k) := by rw [← pow_add]; congr 1; omega
        rw [hval, hexp]; ring
      have hp_q := dvd_of_sum_mul_pow_pred_nsmul_eq_zero hb hg hscaled
      intro i hi; rw [← Nat.div_mul_cancel (hk_prev i hi), pow_succ']
      exact mul_dvd_mul_right (hp_q i hi) (p ^ k)
  refine DFinsupp.ext fun i ↦ ?_
  by_cases hi : i ∈ x.support
  · exact (ZMod.val_eq_zero (x i)).mp
      (Nat.eq_zero_of_dvd_of_lt (hdvd_pow m le_rfl i hi) (ZMod.val_lt (x i)))
  · exact DFinsupp.notMem_support_iff.mp hi

/-- If $(b_i)_{i \in \iota}$ is a $(\mathbb{Z}/p\mathbb{Z})$-basis of $A[p]$ ($p$ prime,
$p^m \cdot A = 0$) and $p^{m - 1} \cdot g_i = b_i$ for all $i \in \iota$, then
`AddCommGroup.modularEvalHom hbound g` is surjective. -/
theorem modularEvalHom_surjective_of_basis {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) :
    Function.Surjective (modularEvalHom hbound g) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let R : AddSubgroup A := (modularEvalHom hbound g).range
  have hnsmul_mem : ∀ (i : ι) (n : ℕ), n • g i ∈ R := fun i n ↦
    ⟨DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i (n : ZMod (p ^ m)), by
      rw [modularEvalHom_of, zmodEvalHom_natCast]⟩
  have hind : ∀ r : ℕ, ∀ a : A, p ^ r • a = 0 → a ∈ R := by
    intro r; induction r with
    | zero =>
      intro a ha
      have ha0 : a = 0 := by simpa using ha
      exact ha0 ▸ R.zero_mem
    | succ r ih =>
      intro a ha
      by_cases hrm : m ≤ r
      · refine ih a ?_
        have hsplit : p ^ r = p ^ (r - m) * p ^ m := by rw [← pow_add, Nat.sub_add_cancel hrm]
        rw [hsplit, mul_nsmul', hbound a, nsmul_zero]
      · have hr_lt : r < m := Nat.lt_of_not_ge hrm
        have hz_soc : p ^ r • a ∈ AddCommGroup.pSocle A p := by
          rw [AddCommGroup.mem_pSocle_iff, ← mul_nsmul', ← pow_succ']; exact ha
        let z : AddCommGroup.pSocle A p := ⟨p ^ r • a, hz_soc⟩
        let c : ι →₀ ZMod p := b.repr z
        have hz_eq : p ^ r • a = ∑ i ∈ c.support, (c i).val • (b i : A) := by
          have hrepr := congrArg (AddCommGroup.pSocle A p).subtype (b.linearCombination_repr z).symm
          rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
            AddSubgroup.coe_subtype] at hrepr
          exact hrepr.trans (Finset.sum_congr rfl fun i _ ↦ AddCommGroup.coe_zmod_smul_pSocle _ _)
        let u : A := ∑ i ∈ c.support, ((c i).val * p ^ (m - 1 - r)) • g i
        have hu_mem : u ∈ R := R.sum_mem fun i _ ↦ hnsmul_mem i _
        have hru : p ^ r • u = p ^ r • a := by
          dsimp only [u]; rw [Finset.smul_sum, hz_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hexp : p ^ r * ((c i).val * p ^ (m - 1 - r)) = (c i).val * p ^ (m - 1) := by
            have hpow : p ^ (m - 1) = p ^ r * p ^ (m - 1 - r) := by rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
          rw [← mul_nsmul', hexp, mul_nsmul', hg i]
        have hdiff : a - u ∈ R := ih (a - u) (by rw [nsmul_sub, hru, sub_self])
        simpa only [sub_add_cancel] using R.add_mem hdiff hu_mem
  exact fun a ↦ hind m a (hbound a)

/-- If $(b_i)_{i \in \iota}$ is a $(\mathbb{Z}/p\mathbb{Z})$-basis of $A[p]$ ($p$ prime,
$p^m \cdot A = 0$) and $p^{m - 1} \cdot g_i = b_i$ for all $i \in \iota$, then
`AddCommGroup.modularEvalHom hbound g` is bijective. -/
theorem modularEvalHom_bijective_of_basis {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) :
    Function.Bijective (modularEvalHom hbound g) :=
  ⟨modularEvalHom_injective_of_linearIndependent hp hbound b.linearIndependent hg,
    modularEvalHom_surjective_of_basis hp hbound b hg⟩

/-- Homocyclic additive isomorphism $\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z}) \simeq^+ A$
induced by a $(\mathbb{Z}/p\mathbb{Z})$-basis $(b_i)_{i \in \iota}$ of $A[p]$ and lifts
$p^{m - 1} \cdot g_i = b_i$. -/
noncomputable def homocyclicAddEquivOfSocleBasis {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) : (⨁ _ : ι, ZMod (p ^ m)) ≃+ A :=
  AddEquiv.ofBijective (modularEvalHom hbound g)
    (modularEvalHom_bijective_of_basis hp hbound b hg)

/-- Definitional unfolding of `AddCommGroup.homocyclicAddEquivOfSocleBasis`. -/
lemma homocyclicAddEquivOfSocleBasis_def {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) :
    homocyclicAddEquivOfSocleBasis hp hbound b hg =
      AddEquiv.ofBijective (modularEvalHom hbound g)
        (modularEvalHom_bijective_of_basis hp hbound b hg) := rfl

/-- Evaluation of `AddCommGroup.homocyclicAddEquivOfSocleBasis` agrees with
`AddCommGroup.modularEvalHom`. -/
theorem homocyclicAddEquivOfSocleBasis_apply {ι A : Type*} [AddCommGroup A] {p m : ℕ}
    (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) (x : ⨁ _ : ι, ZMod (p ^ m)) :
    homocyclicAddEquivOfSocleBasis hp hbound b hg x = modularEvalHom hbound g x := rfl

/-- Evaluation of `AddCommGroup.homocyclicAddEquivOfSocleBasis` on a single-coordinate element
`DirectSum.of`. -/
@[simp, grind =] lemma homocyclicAddEquivOfSocleBasis_of {ι A : Type*} [DecidableEq ι]
    [AddCommGroup A] {p m : ℕ} (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) (i : ι) (c : ZMod (p ^ m)) :
    homocyclicAddEquivOfSocleBasis hp hbound b hg
        (DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i c) = zmodEvalHom hbound (g i) c :=
  modularEvalHom_of hbound g i c

/-- The inverse of `AddCommGroup.homocyclicAddEquivOfSocleBasis` maps each lift $g_i$ to the
single-coordinate generator $e_i(1)$. -/
theorem homocyclicAddEquivOfSocleBasis_symm_apply_gen {ι A : Type*} [DecidableEq ι]
    [AddCommGroup A] {p m : ℕ} (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    (b : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) (i : ι) :
    (homocyclicAddEquivOfSocleBasis hp hbound b hg).symm (g i) =
      DirectSum.of (fun _ : ι ↦ ZMod (p ^ m)) i 1 := by
  apply (homocyclicAddEquivOfSocleBasis hp hbound b hg).injective
  rw [AddEquiv.apply_symm_apply, homocyclicAddEquivOfSocleBasis_of, zmodEvalHom_one]

/-- Chosen family of $p^{m - 1}$-lifts of the canonical $(\mathbb{Z}/p\mathbb{Z})$-basis of $A[p]$
for a group $A$ of constant socle height $(p, m)$. -/
noncomputable def HasConstantSocleHeight.socleBasisLift {A : Type*} [AddCommGroup A] {p m : ℕ}
    [Fact p.Prime] (hA : HasConstantSocleHeight A p m) (i : HomocyclicSocleIndex A p) : A :=
  Classical.choose (hA.2 (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).val
    (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).property)

/-- Definitional unfolding of `HasConstantSocleHeight.socleBasisLift`. -/
lemma HasConstantSocleHeight.socleBasisLift_def {A : Type*} [AddCommGroup A] {p m : ℕ}
    [Fact p.Prime] (hA : HasConstantSocleHeight A p m) (i : HomocyclicSocleIndex A p) :
    hA.socleBasisLift i =
      Classical.choose (hA.2 (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).val
        (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).property) := rfl

/-- Multiplying `HasConstantSocleHeight.socleBasisLift i` by $p^{m - 1}$ recovers the $i$-th
canonical basis vector of the $p$-socle $A[p]$. -/
@[simp, grind =] lemma HasConstantSocleHeight.pow_pred_nsmul_socleBasisLift {A : Type*}
    [AddCommGroup A] {p m : ℕ} [Fact p.Prime] (hA : HasConstantSocleHeight A p m)
    (i : HomocyclicSocleIndex A p) :
    p ^ (m - 1) • hA.socleBasisLift i =
      (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i : A) :=
  Classical.choose_spec (hA.2 (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).val
    (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p) i).property)

/-- Canonical homocyclic isomorphism
$(\bigoplus_{i \in \mathrm{HomocyclicSocleIndex}(A, p)} (\mathbb{Z}/p^m\mathbb{Z})) \simeq^+ A$
for a group $A$ of constant socle height $(p, m)$ ($p$ prime). -/
noncomputable def HasConstantSocleHeight.homocyclicAddEquiv {A : Type*} [AddCommGroup A]
    {p m : ℕ} [Fact p.Prime] (hA : HasConstantSocleHeight A p m) :
    (⨁ _ : HomocyclicSocleIndex A p, ZMod (p ^ m)) ≃+ A :=
  homocyclicAddEquivOfSocleBasis (Fact.out : p.Prime) hA.1
    (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p)) hA.pow_pred_nsmul_socleBasisLift

/-- Definitional unfolding of `HasConstantSocleHeight.homocyclicAddEquiv`. -/
lemma HasConstantSocleHeight.homocyclicAddEquiv_def {A : Type*} [AddCommGroup A] {p m : ℕ}
    [Fact p.Prime] (hA : HasConstantSocleHeight A p m) :
    hA.homocyclicAddEquiv =
      homocyclicAddEquivOfSocleBasis (Fact.out : p.Prime) hA.1
        (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p)) hA.pow_pred_nsmul_socleBasisLift := rfl

/-- Evaluation of `HasConstantSocleHeight.homocyclicAddEquiv` agrees with
`AddCommGroup.modularEvalHom` on `socleBasisLift`. -/
theorem HasConstantSocleHeight.homocyclicAddEquiv_apply {A : Type*} [AddCommGroup A] {p m : ℕ}
    [Fact p.Prime] (hA : HasConstantSocleHeight A p m)
    (x : ⨁ _ : HomocyclicSocleIndex A p, ZMod (p ^ m)) :
    hA.homocyclicAddEquiv x = modularEvalHom hA.1 hA.socleBasisLift x := rfl

/-- Evaluation of `HasConstantSocleHeight.homocyclicAddEquiv` on a single-coordinate element
`DirectSum.of`. -/
@[simp, grind =] lemma HasConstantSocleHeight.homocyclicAddEquiv_of {A : Type*} [AddCommGroup A]
    {p m : ℕ} [Fact p.Prime] [DecidableEq (HomocyclicSocleIndex A p)]
    (hA : HasConstantSocleHeight A p m) (i : HomocyclicSocleIndex A p) (c : ZMod (p ^ m)) :
    hA.homocyclicAddEquiv
        (DirectSum.of (fun _ : HomocyclicSocleIndex A p ↦ ZMod (p ^ m)) i c) =
      zmodEvalHom hA.1 (hA.socleBasisLift i) c :=
  homocyclicAddEquivOfSocleBasis_of (Fact.out : p.Prime) hA.1
    (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p)) hA.pow_pred_nsmul_socleBasisLift i c

/-- The inverse of `HasConstantSocleHeight.homocyclicAddEquiv` maps `socleBasisLift i` to the
single-coordinate generator $e_i(1)$. -/
@[simp, grind =] lemma HasConstantSocleHeight.homocyclicAddEquiv_symm_socleBasisLift {A : Type*}
    [AddCommGroup A] {p m : ℕ} [Fact p.Prime] [DecidableEq (HomocyclicSocleIndex A p)]
    (hA : HasConstantSocleHeight A p m) (i : HomocyclicSocleIndex A p) :
    hA.homocyclicAddEquiv.symm (hA.socleBasisLift i) =
      DirectSum.of (fun _ : HomocyclicSocleIndex A p ↦ ZMod (p ^ m)) i 1 :=
  homocyclicAddEquivOfSocleBasis_symm_apply_gen (Fact.out : p.Prime) hA.1
    (Module.Basis.ofVectorSpace (ZMod p) (pSocle A p)) hA.pow_pred_nsmul_socleBasisLift i

/-- Existential form of the homocyclic isomorphism over `HomocyclicSocleIndex A p` for a group $A$
of constant socle height $(p, m)$ ($p$ prime). -/
theorem HasConstantSocleHeight.nonempty_homocyclicAddEquiv {A : Type*} [AddCommGroup A] {p m : ℕ}
    [Fact p.Prime] (hA : HasConstantSocleHeight A p m) :
    Nonempty ((⨁ _ : HomocyclicSocleIndex A p, ZMod (p ^ m)) ≃+ A) :=
  ⟨hA.homocyclicAddEquiv⟩

/-- Every additive commutative group $A$ of constant socle height $(p, m)$ ($p$ prime) is
isomorphic to $\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ indexed by a
$(\mathbb{Z}/p\mathbb{Z})$-basis $\iota$ of $A[p]$. -/
theorem HasConstantSocleHeight.exists_basis_addEquiv_directSum_zmod.{u} {A : Type u}
    [AddCommGroup A] {p m : ℕ} (hp : p.Prime) (hA : HasConstantSocleHeight A p m) :
    ∃ (ι : Type u) (_ : Module.Basis ι (ZMod p) (AddCommGroup.pSocle A p)),
      Nonempty ((⨁ _ : ι, ZMod (p ^ m)) ≃+ A) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨HomocyclicSocleIndex A p, Module.Basis.ofVectorSpace (ZMod p) (pSocle A p),
    ⟨hA.homocyclicAddEquiv⟩⟩

/-- For prime $p$ and $m \ge 1$, an additive commutative group $A$ has constant socle height
$(p, m)$ if and only if $A$ is isomorphic to a homocyclic group
$\bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$. -/
theorem hasConstantSocleHeight_iff_exists_addEquiv_directSum.{u} {A : Type u} [AddCommGroup A]
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    HasConstantSocleHeight A p m ↔ ∃ ι : Type u, Nonempty ((⨁ _ : ι, ZMod (p ^ m)) ≃+ A) :=
  ⟨fun hA ↦ let ⟨ι, _, he⟩ := hA.exists_basis_addEquiv_directSum_zmod hp; ⟨ι, he⟩,
    fun ⟨ι, ⟨e⟩⟩ ↦ (hasConstantSocleHeight_congr e).mp
      (hasConstantSocleHeight_directSum_zmod_prime_pow ι hp hm)⟩

end AddCommGroup
end ConstantSocleHeightStructure

/-! ### Baer's Criterion for Free Cyclic-Ring Modules and Prüfer's First Theorem -/

section BaerAndPruferFirstTheorem

/-- Every free $(\mathbb{Z}/N\mathbb{Z})$-module $\bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z})$
with $N \ne 0$ satisfies Baer's criterion over $\mathbb{Z}/N\mathbb{Z}$. -/
theorem Module.Baer.directSum_zmod (ι : Type*) (N : ℕ) [NeZero N] :
    Module.Baer (ZMod N) (⨁ _ : ι, ZMod N) := by
  classical
  have : IsPrincipalIdealRing (ZMod N) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod N)) ZMod.intCast_surjective
  intro I g
  obtain ⟨d, rfl⟩ : ∃ d : ZMod N, I = Ideal.span {d} :=
    ⟨_, (Ideal.span_singleton_generator I).symm⟩
  have hd : d ∈ Ideal.span ({d} : Set (ZMod N)) := Ideal.mem_span_singleton_self d
  let w : ⨁ _ : ι, ZMod N := g ⟨d, hd⟩
  have hdvd : ∀ i : ι, d ∣ w i := fun i ↦
    ZMod.dvd_iff_forall_mul_eq_zero.mpr fun r hr ↦ by
      have hrd : r • (⟨d, hd⟩ : Ideal.span ({d} : Set (ZMod N))) = 0 :=
        Subtype.ext (by simpa using hr)
      have hrw : r • w = 0 := by rw [← map_smul, hrd, map_zero]
      have hrwi := DFunLike.congr_fun hrw i
      rwa [DFinsupp.smul_apply, DFinsupp.zero_apply, smul_eq_mul] at hrwi
  choose q hq using hdvd
  let y : ⨁ _ : ι, ZMod N := ∑ i ∈ w.support, DirectSum.of (fun _ : ι ↦ ZMod N) i (q i)
  have hdy : d • y = w := by
    dsimp only [y]; rw [Finset.smul_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (DFinsupp.sum_single (f := w))
    rw [← DirectSum.lof_eq_of (ZMod N), ← map_smul, smul_eq_mul, ← hq i]; rfl
  refine ⟨LinearMap.toSpanSingleton (ZMod N) (⨁ _ : ι, ZMod N) y, fun r hr ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  have hs : (⟨s * d, hr⟩ : Ideal.span ({d} : Set (ZMod N))) = s • ⟨d, hd⟩ :=
    Subtype.ext (by simp [smul_eq_mul])
  rw [hs, map_smul, LinearMap.toSpanSingleton_apply, mul_smul, hdy]

/-- Every free $(\mathbb{Z}/N\mathbb{Z})$-module $\bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z})$
with $N \ge 1$ satisfies Baer's criterion over $\mathbb{Z}/N\mathbb{Z}$. -/
theorem Module.Baer.directSum_zmod_of_one_le (ι : Type*) {N : ℕ} (hN : 1 ≤ N) :
    Module.Baer (ZMod N) (⨁ _ : ι, ZMod N) :=
  have : NeZero N := ⟨by omega⟩
  Module.Baer.directSum_zmod ι N

/-- Every free $(\mathbb{Z}/N\mathbb{Z})$-module $\bigoplus_{i \in \iota} (\mathbb{Z}/N\mathbb{Z})$
with $N \ne 0$ is an injective $(\mathbb{Z}/N\mathbb{Z})$-module. -/
theorem Module.injective_directSum_zmod (ι : Type*) (N : ℕ) [NeZero N] :
    Module.Injective (ZMod N) (⨁ _ : ι, ZMod N) :=
  (Module.Baer.directSum_zmod ι N).injective

attribute [local instance] AddCommGroup.instModuleZModPSocle in
/-- Every $(\mathbb{Z}/p\mathbb{Z})$-linearly independent socle family with $p^{m - 1}$-lifts in a
$p^m$-bounded additive commutative group ($p$ prime) induces a split additive retraction
$A \to^+ \bigoplus_{i \in \iota} (\mathbb{Z}/p^m\mathbb{Z})$ of `AddCommGroup.modularEvalHom`. -/
theorem AddCommGroup.exists_retraction_modularEvalHom_of_linearIndependent {ι A : Type*}
    [AddCommGroup A] {p m : ℕ} (hp : p.Prime) (hbound : ∀ x : A, p ^ m • x = 0)
    {b : ι → AddCommGroup.pSocle A p} (hb : LinearIndependent (ZMod p) b) {g : ι → A}
    (hg : ∀ i, p ^ (m - 1) • g i = (b i : A)) :
    ∃ π : A →+ ⨁ _ : ι, ZMod (p ^ m),
      ∀ x : ⨁ _ : ι, ZMod (p ^ m), π (AddCommGroup.modularEvalHom hbound g x) = x := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let Φ := AddCommGroup.modularEvalHom hbound g
  have hΦ_inj : Function.Injective Φ :=
    AddCommGroup.modularEvalHom_injective_of_linearIndependent hp hbound hb hg
  let _ : Module (ZMod (p ^ m)) A := AddCommGroup.zmodModule hbound
  obtain ⟨π_lin, hπ_comp⟩ :=
    (Module.Baer.directSum_zmod ι (p ^ m)).extension_property
      (Φ.toZModLinearMap (p ^ m)) hΦ_inj LinearMap.id
  exact ⟨π_lin.toAddMonoidHom, fun x ↦ LinearMap.congr_fun hπ_comp x⟩

private def retractionSplitAddEquiv {F A : Type*} [AddCommGroup F] [AddCommGroup A]
    (Φ : F →+ A) (π : A →+ F) (hπΦ : ∀ x : F, π (Φ x) = x) : A ≃+ F × π.ker where
  toFun a := (π a, ⟨a - Φ (π a), by rw [AddMonoidHom.mem_ker, map_sub, hπΦ, sub_self]⟩)
  invFun p := Φ p.1 + p.2.val
  left_inv a := by dsimp only; exact add_sub_cancel (Φ (π a)) a
  right_inv p := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only; rw [map_add, hπΦ, p.2.property, add_zero]
    · dsimp only; rw [map_add, hπΦ, p.2.property, add_zero, add_sub_cancel_left]
  map_add' a b := Prod.ext (map_add π a b) (Subtype.ext (by simp [map_add]; abel))

private noncomputable def directSumProdAddEquivSum {ι₁ ι₂ : Type*} [DecidableEq ι₁]
    [DecidableEq ι₂] (β : ι₁ ⊕ ι₂ → Type*) [∀ k, AddCommMonoid (β k)] :
    ((⨁ i : ι₁, β (Sum.inl i)) × (⨁ j : ι₂, β (Sum.inr j))) ≃+ (⨁ k : ι₁ ⊕ ι₂, β k) := by
  let bwd : ((⨁ i : ι₁, β (Sum.inl i)) × (⨁ j : ι₂, β (Sum.inr j))) →+ (⨁ k : ι₁ ⊕ ι₂, β k) :=
    AddMonoidHom.coprod (DirectSum.toAddMonoid fun i ↦ DirectSum.of β (Sum.inl i))
      (DirectSum.toAddMonoid fun j ↦ DirectSum.of β (Sum.inr j))
  let fwd : (⨁ k : ι₁ ⊕ ι₂, β k) →+ ((⨁ i : ι₁, β (Sum.inl i)) × (⨁ j : ι₂, β (Sum.inr j))) :=
    DirectSum.toAddMonoid fun k ↦ match k with
      | Sum.inl i => (AddMonoidHom.inl _ _).comp (DirectSum.of (fun i' ↦ β (Sum.inl i')) i)
      | Sum.inr j => (AddMonoidHom.inr _ _).comp (DirectSum.of (fun j' ↦ β (Sum.inr j')) j)
  have hbf : ∀ z, bwd (fwd z) = z := fun z ↦ by
    change (bwd.comp fwd) z = AddMonoidHom.id _ z; congr 1
    refine DirectSum.addHom_ext fun k x ↦ ?_; cases k <;> simp [bwd, fwd]
  have hinl : (fwd.comp bwd).comp (AddMonoidHom.inl _ _) = AddMonoidHom.inl _ _ :=
    DirectSum.addHom_ext fun i x ↦ by simp [bwd, fwd]
  have hinr : (fwd.comp bwd).comp (AddMonoidHom.inr _ _) = AddMonoidHom.inr _ _ :=
    DirectSum.addHom_ext fun j y ↦ by simp [bwd, fwd]
  have hfb : ∀ p, fwd (bwd p) = p := by
    rintro ⟨u, v⟩
    have hsplit : (u, v) = AddMonoidHom.inl _ _ u + AddMonoidHom.inr _ _ v :=
      Prod.ext (add_zero u).symm (zero_add v).symm
    calc
      fwd (bwd (u, v)) = (fwd.comp bwd) (AddMonoidHom.inl _ _ u + AddMonoidHom.inr _ _ v) := by
        rw [← hsplit]; rfl
      _ = ((fwd.comp bwd).comp (AddMonoidHom.inl _ _)) u +
            ((fwd.comp bwd).comp (AddMonoidHom.inr _ _)) v := map_add (fwd.comp bwd) _ _
      _ = (u, v) := by rw [hinl, hinr, ← hsplit]
  exact { toFun := bwd, invFun := fwd, left_inv := hfb, right_inv := hbf, map_add' := bwd.map_add }

attribute [local instance] AddCommGroup.instModuleZModPSocle in
/-- **Prüfer's first theorem**: every additive commutative group $A$ annihilated by $p^m$ for a
prime $p$ and $m \in \mathbb{N}$ is isomorphic to $\bigoplus_{i \in \kappa}
(\mathbb{Z}/p^{e_i}\mathbb{Z})$ for an index type $\kappa$ and exponents $1 \le e_i \le m$. -/
theorem AddCommGroup.exists_addEquiv_directSum_zmod_prime_pow_of_pow_nsmul_eq_zero.{u}
    {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hbound : ∀ x : A, p ^ m • x = 0) :
    ∃ (κ : Type u) (e : κ → ℕ), (∀ i, 1 ≤ e i ∧ e i ≤ m) ∧
      Nonempty (A ≃+ ⨁ i : κ, ZMod (p ^ e i)) := by
  classical
  induction m generalizing A with
  | zero =>
    have hsub : Subsingleton A := subsingleton_of_forall_eq 0 fun x ↦ by simpa using hbound x
    exact ⟨PEmpty.{u + 1}, PEmpty.elim, fun i ↦ i.elim,
      ⟨AddEquiv.ofBijective (0 : A →+ ⨁ i : PEmpty.{u + 1}, ZMod (p ^ PEmpty.elim i))
        ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩
  | succ m ih =>
    let _ : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let S_top : Submodule (ZMod p) (AddCommGroup.pSocle A p) := AddSubgroup.toZModSubmodule p
      (((nsmulAddMonoidHom (p ^ m) : A →+ A).range).comap (AddCommGroup.pSocle A p).subtype)
    let ι₁ : Type u := Module.Basis.ofVectorSpaceIndex (ZMod p) S_top
    let b₀ : Module.Basis ι₁ (ZMod p) S_top := Module.Basis.ofVectorSpace (ZMod p) S_top
    let b : ι₁ → AddCommGroup.pSocle A p := fun i ↦ (b₀ i).val
    have hb_ind : LinearIndependent (ZMod p) b :=
      b₀.linearIndependent.map' S_top.subtype S_top.ker_subtype
    have hb_lift : ∀ i : ι₁, ∃ y : A, p ^ m • y = (b i : A) := fun i ↦ (b₀ i).property
    choose g hg using hb_lift
    let Φ : (⨁ _ : ι₁, ZMod (p ^ (m + 1))) →+ A := AddCommGroup.modularEvalHom hbound g
    obtain ⟨π, hπΦ⟩ :=
      AddCommGroup.exists_retraction_modularEvalHom_of_linearIndependent hp hbound hb_ind hg
    have hker_bound : ∀ k : π.ker, p ^ m • k = 0 := by
      intro k; apply Subtype.ext; rw [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero]
      let z : A := p ^ m • k.val
      have hz_soc : z ∈ AddCommGroup.pSocle A p := by
        rw [AddCommGroup.mem_pSocle_iff, ← mul_nsmul', ← pow_succ']; exact hbound k.val
      let z_top : S_top := ⟨⟨z, hz_soc⟩, ⟨k.val, rfl⟩⟩
      let c : ι₁ →₀ ZMod p := b₀.repr z_top
      have hz_eq : z = ∑ i ∈ c.support, (c i).val • (b i : A) := by
        have hrepr := congrArg
          ((AddCommGroup.pSocle A p).subtype.comp S_top.subtype.toAddMonoidHom)
          (b₀.linearCombination_repr z_top).symm
        rw [AddMonoidHom.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
          map_sum] at hrepr
        exact hrepr.trans (Finset.sum_congr rfl fun i _ ↦ by
          change (((c i • b₀ i : S_top).val : AddCommGroup.pSocle A p) : A) = (c i).val • (b i : A)
          rw [Submodule.coe_smul, AddCommGroup.coe_zmod_smul_pSocle])
      let u : ⨁ _ : ι₁, ZMod (p ^ (m + 1)) := ∑ i ∈ c.support,
        DirectSum.of (fun _ : ι₁ ↦ ZMod (p ^ (m + 1))) i ((c i).val : ZMod (p ^ (m + 1)))
      have hΦu : Φ (p ^ m • u) = z := by
        rw [map_nsmul]; dsimp only [u]; rw [map_sum, Finset.smul_sum, hz_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AddCommGroup.modularEvalHom_of, AddCommGroup.zmodEvalHom_natCast, ← mul_nsmul',
          mul_comm, mul_nsmul', hg i]
      have hpm_u : p ^ m • u = 0 := by
        calc
          p ^ m • u = π (Φ (p ^ m • u)) := (hπΦ (p ^ m • u)).symm
          _ = π z := by rw [hΦu]
          _ = p ^ m • π k.val := map_nsmul π (p ^ m) k.val
          _ = 0 := by rw [k.property, nsmul_zero]
      change z = 0; rw [← hΦu, hpm_u, map_zero]
    obtain ⟨κ', e', he', ⟨eK⟩⟩ := ih hker_bound
    let e : ι₁ ⊕ κ' → ℕ := Sum.elim (fun _ ↦ m + 1) e'
    refine ⟨ι₁ ⊕ κ', e, ?_, ?_⟩
    · rintro (i | j)
      · exact ⟨Nat.le_add_left 1 m, le_rfl⟩
      · exact ⟨(he' j).1, Nat.le_succ_of_le (he' j).2⟩
    · exact ⟨((retractionSplitAddEquiv Φ π hπΦ).trans
        (AddEquiv.prodCongr (.refl _) eK)).trans
        (directSumProdAddEquivSum fun k : ι₁ ⊕ κ' ↦ ZMod (p ^ e k))⟩

end BaerAndPruferFirstTheorem

end
