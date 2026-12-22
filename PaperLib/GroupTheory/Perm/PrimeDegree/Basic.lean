module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Algebra.Field.ZMod
import TauCeti.GroupTheory.GroupAction.Primitive.Basic
import TauCeti.GroupTheory.GroupAction.Primitive.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.Primitive.Socle
import TauCeti.GroupTheory.Perm.Centralizer.Basic
import TauCeti.GroupTheory.Perm.Centralizer.Orbit
import TauCeti.GroupTheory.Perm.Centralizer.Transitive
import TauCeti.GroupTheory.Perm.Recognition

/-!
# Prime-Degree Permutation Groups, Affine Normalizers, and Normal Subgroup Dichotomy

This module develops foundational results for permutation groups acting on finite sets of prime
cardinality $q$:

1. **Centralizers of transitive cyclic subgroups
   (`Equiv.Perm.centralizer_zpowers_eq_of_isPretransitive`)**:
   If $\langle g \rangle \le \mathrm{Sym}(\Omega)$ acts pretransitively on $\Omega$, then
   $C_{\mathrm{Sym}(\Omega)}(\langle g \rangle) = \langle g \rangle$.
2. **One-dimensional affine permutation group on $\mathrm{ZMod}\,q$
   (`Equiv.Perm.affinePermSubgroup`, `Equiv.Perm.mem_affinePermSubgroup_iff`,
   `Equiv.Perm.natCard_affinePermSubgroup`, `Equiv.Perm.normalizer_zpowers_addLeft_one`,
   `Equiv.Perm.isConj_addLeft_one_of_orderOf_eq`,
   `Equiv.Perm.exists_isConj_le_affinePermSubgroup_of_normal`)**:
   For prime $q$, the subgroup $\mathrm{AGL}(1, q) \le \mathrm{Sym}(\mathrm{ZMod}\,q)$ of maps
   $x \mapsto a x + b$ ($a \in (\mathrm{ZMod}\,q)^\times$, $b \in \mathrm{ZMod}\,q$) has order
   $q(q - 1)$ and equals the normalizer of $\langle x \mapsto x + 1 \rangle$; every $q$-cycle in
   $\mathrm{Sym}(\mathrm{ZMod}\,q)$ is conjugate to $x \mapsto x + 1$, and any transitive subgroup
   $A \le \mathrm{Sym}(\mathrm{ZMod}\,q)$ admitting a normal subgroup of order $q$ is conjugate
   into $\mathrm{AGL}(1, q)$.
3. **Normal subgroups in prime-degree permutation groups
   (`Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card`,
   `Equiv.Perm.simple_normal_le_of_normal_ne_bot_of_prime_card`,
   `Equiv.Perm.eq_bot_of_normal_of_not_dvd_index_of_prime_card`)**:
   Every nontrivial normal subgroup of a transitive group of prime degree is transitive; moreover,
   if $G \le \mathrm{Sym}(\Omega)$ ($|\Omega| = q$ prime) contains a transitive simple normal
   subgroup $H$, then $H$ is contained in every nontrivial normal subgroup of $G$, so any normal
   subgroup of $G$ whose index is divisible by a prime $p \nmid [G : H]$ is trivial.
4. **Witnesses**: concrete positive witness on `Fin 5` (`G = ⊤`, `H = alternatingGroup (Fin 5)`,
   `p = 3`) and composite-degree sharpness witness on `Fin 12` (`H ≅ A_5` in `H × C_2`).

## Main declarations

- `Equiv.Perm.centralizer_zpowers_eq_of_isPretransitive`: centralizer of a transitive cyclic
  permutation group equals itself.
- `Equiv.Perm.affinePermSubgroup`, `Equiv.Perm.affinePermSubgroup_def`,
  `Equiv.Perm.mem_affinePermSubgroup_iff`, `Equiv.Perm.natCard_affinePermSubgroup`: the affine
  subgroup of $\mathrm{Sym}(\mathrm{ZMod}\,q)$, its membership equivalence, and its cardinality
  $q(q - 1)$ for prime $q$.
- `Equiv.Perm.normalizer_zpowers_addLeft_one`: normalizer of
  $\langle \mathrm{Equiv.addLeft}\,1 \rangle$ in $\mathrm{Sym}(\mathrm{ZMod}\,q)$ equals
  `Equiv.Perm.affinePermSubgroup q`.
- `Equiv.Perm.isConj_addLeft_one_of_orderOf_eq`: any permutation of $\mathrm{ZMod}\,q$ of prime
  order $q$ is conjugate to $\mathrm{Equiv.addLeft}\,1$.
- `Equiv.Perm.isPretransitive_of_normal_of_ne_bot_of_prime_card`: nontrivial normal subgroups of
  transitive prime-degree permutation groups act transitively.
- `Equiv.Perm.exists_isConj_le_affinePermSubgroup_of_normal`: transitive subgroups of
  $\mathrm{Sym}(\mathrm{ZMod}\,q)$ with a normal subgroup of order $q$ conjugate into
  `Equiv.Perm.affinePermSubgroup q`.
- `Equiv.Perm.simple_normal_le_of_normal_ne_bot_of_prime_card`: a transitive simple normal
  subgroup $H \trianglelefteq G \le \mathrm{Sym}(\Omega)$ of prime degree lies in every nontrivial
  normal subgroup of $G$.
- `Equiv.Perm.eq_bot_of_normal_of_not_dvd_index_of_prime_card`: triviality of normal subgroups of
  $G$ whose index is divisible by a prime not dividing $[G : H]$.
- `Equiv.Perm.eq_bot_of_normal_of_not_dvd_index_witness_perm_fin_five`,
  `Equiv.Perm.not_simple_normal_le_composite_degree_twelve`: positive witness on `Fin 5` and
  sharpness witness on `Fin 12`.

## References

* Arda Demirhan, Jacob Miller, Yixu Qiu, Thomas J. Tucker, Zheng Zhu, *Transitive and
  non-transitive subgroups of permutation groups*, arXiv:2311.11497 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

section Centralizer

/-- If a cyclic subgroup $\langle g \rangle \le \mathrm{Sym}(\Omega)$ acts pretransitively on
$\Omega$, then its centralizer in $\mathrm{Sym}(\Omega)$ equals $\langle g \rangle$. -/
theorem centralizer_zpowers_eq_of_isPretransitive
    {Ω : Type*} (g : Equiv.Perm Ω)
    (hg : MulAction.IsPretransitive (Subgroup.zpowers g) Ω) :
    Subgroup.centralizer (Subgroup.zpowers g : Set (Equiv.Perm Ω)) = Subgroup.zpowers g := by
  refine le_antisymm (fun τ hτ ↦ ?_) (fun x hx ↦ ?_)
  · rcases isEmpty_or_nonempty Ω with hempty | ⟨⟨x₀⟩⟩
    · have htau : τ = 1 := Subsingleton.elim τ 1
      rw [htau]
      exact Subgroup.one_mem _
    · obtain ⟨⟨h, k, rfl⟩, hk⟩ := hg.exists_smul_eq x₀ (τ x₀)
      have hgx : (g ^ k) x₀ = τ x₀ := hk
      have hcomm : τ * (g ^ k)⁻¹ ∈
          Subgroup.centralizer (Subgroup.zpowers g : Set (Equiv.Perm Ω)) := by
        refine Subgroup.mul_mem _ hτ (Subgroup.inv_mem _ ?_)
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        obtain ⟨m, rfl⟩ := hy
        exact Commute.zpow_zpow (Commute.refl g) m k
      have hfix : (τ * (g ^ k)⁻¹) ((g ^ k) x₀) = (g ^ k) x₀ := by
        have hinv : (g ^ k)⁻¹ ((g ^ k) x₀) = x₀ := (g ^ k).symm_apply_apply x₀
        rw [Equiv.Perm.mul_apply, hinv, hgx]
      have hone : τ * (g ^ k)⁻¹ = 1 :=
        Subgroup.eq_one_of_mem_centralizer_of_apply_eq hg hcomm hfix
      have htau : τ = g ^ k := eq_of_mul_inv_eq_one hone
      rw [htau]
      exact Subgroup.zpow_mem_zpowers g k
  · rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact Commute.zpow_zpow (Commute.refl g) j i

end Centralizer

section Affine

/-- The subgroup of affine permutations $x \mapsto a x + b$ of $\mathrm{ZMod}\,q$ with
$a \in (\mathrm{ZMod}\,q)^\times$ and $b \in \mathrm{ZMod}\,q$. -/
def affinePermSubgroup (q : ℕ) : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {σ : Equiv.Perm (ZMod q) |
    ∃ (a : (ZMod q)ˣ) (b : ZMod q), ∀ x : ZMod q, σ x = (a : ZMod q) * x + b}
  one_mem' := ⟨1, 0, fun x ↦ by simp⟩
  mul_mem' := by
    rintro σ τ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩
    refine ⟨a₁ * a₂, (a₁ : ZMod q) * b₂ + b₁, fun x ↦ ?_⟩
    simp only [Equiv.Perm.mul_apply, h₂, h₁, Units.val_mul]
    ring
  inv_mem' := by
    rintro σ ⟨a, b, h⟩
    refine ⟨a⁻¹, -(((a⁻¹ : (ZMod q)ˣ) : ZMod q) * b), fun x ↦ ?_⟩
    apply σ.injective
    calc σ (σ⁻¹ x)
      _ = x := σ.apply_symm_apply x
      _ = 1 * x - 1 * b + b := by ring
      _ = ((a : ZMod q) * (a⁻¹ : (ZMod q)ˣ)) * x -
            ((a : ZMod q) * (a⁻¹ : (ZMod q)ˣ)) * b + b := by simp
      _ = (a : ZMod q) * (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * x +
            -(((a⁻¹ : (ZMod q)ˣ) : ZMod q) * b)) + b := by ring
      _ = σ (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * x +
            -(((a⁻¹ : (ZMod q)ˣ) : ZMod q) * b)) := (h _).symm

/-- Underlying set characterization of `Equiv.Perm.affinePermSubgroup`. -/
theorem affinePermSubgroup_def (q : ℕ) :
    (affinePermSubgroup q : Set (Equiv.Perm (ZMod q))) =
      {σ : Equiv.Perm (ZMod q) |
        ∃ (a : (ZMod q)ˣ) (b : ZMod q), ∀ x : ZMod q, σ x = (a : ZMod q) * x + b} :=
  rfl

/-- A permutation of $\mathrm{ZMod}\,q$ belongs to `Equiv.Perm.affinePermSubgroup q` if and only
if it has the form $x \mapsto a x + b$ for some unit $a \in (\mathrm{ZMod}\,q)^\times$ and
$b \in \mathrm{ZMod}\,q$. -/
@[simp, grind =]
theorem mem_affinePermSubgroup_iff {q : ℕ} {σ : Equiv.Perm (ZMod q)} :
    σ ∈ affinePermSubgroup q ↔
      ∃ (a : (ZMod q)ˣ) (b : ZMod q), ∀ x : ZMod q, σ x = (a : ZMod q) * x + b :=
  Iff.rfl

private def affinePermFun (q : ℕ) (a : (ZMod q)ˣ) (b : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := (a : ZMod q) * x + b
  invFun x := ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (x - b)
  left_inv x := by
    calc ((a⁻¹ : (ZMod q)ˣ) : ZMod q) * ((a : ZMod q) * x + b - b)
      _ = (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (a : ZMod q)) * x := by ring
      _ = 1 * x := by simp
      _ = x := one_mul x
  right_inv x := by
    calc (a : ZMod q) * (((a⁻¹ : (ZMod q)ˣ) : ZMod q) * (x - b)) + b
      _ = ((a : ZMod q) * ((a⁻¹ : (ZMod q)ˣ) : ZMod q)) * (x - b) + b := by ring
      _ = 1 * (x - b) + b := by simp
      _ = x := by ring

private lemma affinePerm_unit_mul_inv {q : ℕ} {σ : Equiv.Perm (ZMod q)}
    (hσ : σ ∈ affinePermSubgroup q) :
    (σ 1 - σ 0) * (σ⁻¹ 1 - σ⁻¹ 0) = 1 := by
  obtain ⟨a, b, hab⟩ := mem_affinePermSubgroup_iff.mp hσ
  have h10 : σ 1 - σ 0 = a := by
    rw [hab 1, hab 0]
    ring
  have hmul : (a : ZMod q) * (σ⁻¹ 1 - σ⁻¹ 0) = 1 := by
    have h1 : (a : ZMod q) * σ⁻¹ 1 + b = 1 := by
      rw [← hab]
      exact Equiv.apply_symm_apply σ 1
    have h0 : (a : ZMod q) * σ⁻¹ 0 + b = 0 := by
      rw [← hab]
      exact Equiv.apply_symm_apply σ 0
    calc (a : ZMod q) * (σ⁻¹ 1 - σ⁻¹ 0)
      _ = ((a : ZMod q) * σ⁻¹ 1 + b) - ((a : ZMod q) * σ⁻¹ 0 + b) := by ring
      _ = 1 - 0 := by rw [h1, h0]
      _ = 1 := sub_zero 1
  rw [h10, hmul]

private def affinePermEquiv (q : ℕ) : (ZMod q)ˣ × ZMod q ≃ affinePermSubgroup q where
  toFun p := ⟨affinePermFun q p.1 p.2, ⟨p.1, p.2, fun _ ↦ rfl⟩⟩
  invFun σ :=
    (⟨σ.val 1 - σ.val 0, σ.val⁻¹ 1 - σ.val⁻¹ 0, affinePerm_unit_mul_inv σ.property,
      by rw [mul_comm, affinePerm_unit_mul_inv σ.property]⟩, σ.val 0)
  left_inv p := by
    ext
    · simp [affinePermFun]
    · simp [affinePermFun]
  right_inv σ := by
    ext x
    obtain ⟨a, b, hab⟩ := mem_affinePermSubgroup_iff.mp σ.property
    have ha : σ.val 1 - σ.val 0 = a := by
      rw [hab 1, hab 0]
      ring
    have hb : σ.val 0 = b := by
      rw [hab 0]
      ring
    change (σ.val 1 - σ.val 0) * x + σ.val 0 = σ.val x
    rw [ha, hb, hab x]

/-- When $q$ is prime, the affine permutation group on $\mathrm{ZMod}\,q$ has cardinality
$q (q - 1)$. -/
theorem natCard_affinePermSubgroup (q : ℕ) [Fact q.Prime] :
    Nat.card (affinePermSubgroup q) = q * (q - 1) := by
  rw [Nat.card_congr (affinePermEquiv q).symm, Nat.card_prod, Nat.card_units, Nat.card_zmod,
    Nat.mul_comm]

private lemma zpow_addLeft_one_apply (q : ℕ) (k : ℤ) (x : ZMod q) :
    (Equiv.addLeft (1 : ZMod q) ^ k) x = (k : ZMod q) + x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    simp [Equiv.addLeft, Int.cast_add]
    ring
  | pred k ih =>
    have hinv : (Equiv.addLeft (1 : ZMod q))⁻¹ x = -1 + x := by
      apply (Equiv.addLeft (1 : ZMod q)).injective
      calc (Equiv.addLeft (1 : ZMod q)) ((Equiv.addLeft (1 : ZMod q))⁻¹ x)
        _ = x := (Equiv.addLeft (1 : ZMod q)).apply_symm_apply x
        _ = (Equiv.addLeft (1 : ZMod q)) (-1 + x) := by simp [Equiv.addLeft]
    rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
    simp [Int.cast_sub]
    ring

private lemma conj_addLeft_one_mem_zpowers_of_mem_affine {q : ℕ} [Fact q.Prime]
    {σ : Equiv.Perm (ZMod q)} (hσ : σ ∈ affinePermSubgroup q) :
    σ * Equiv.addLeft (1 : ZMod q) * σ⁻¹ ∈ Subgroup.zpowers (Equiv.addLeft (1 : ZMod q)) := by
  obtain ⟨a, b, hab⟩ := mem_affinePermSubgroup_iff.mp hσ
  have hne : NeZero q := NeZero.of_pos (Fact.out : q.Prime).pos
  refine Subgroup.mem_zpowers_iff.mpr ⟨((a : ZMod q).val : ℕ), ?_⟩
  ext x
  have hinv : σ (σ⁻¹ x) = x := Equiv.apply_symm_apply σ x
  calc (Equiv.addLeft (1 : ZMod q) ^ (((a : ZMod q).val : ℕ) : ℤ)) x
    _ = ((((a : ZMod q).val : ℕ) : ℤ) : ZMod q) + x := zpow_addLeft_one_apply q _ x
    _ = (a : ZMod q) + x := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    _ = (a : ZMod q) + σ (σ⁻¹ x) := by rw [hinv]
    _ = (a : ZMod q) + ((a : ZMod q) * σ⁻¹ x + b) := by rw [hab (σ⁻¹ x)]
    _ = (a : ZMod q) * (1 + σ⁻¹ x) + b := by ring
    _ = σ (1 + σ⁻¹ x) := (hab (1 + σ⁻¹ x)).symm
    _ = (σ * Equiv.addLeft (1 : ZMod q) * σ⁻¹) x := rfl

/-- For prime $q$, the normalizer in $\mathrm{Sym}(\mathrm{ZMod}\,q)$ of the cyclic translation
subgroup $\langle x \mapsto x + 1 \rangle$ is the affine permutation group
`Equiv.Perm.affinePermSubgroup q`. -/
theorem normalizer_zpowers_addLeft_one {q : ℕ} [Fact q.Prime] :
    Subgroup.normalizer (Subgroup.zpowers (Equiv.addLeft (1 : ZMod q))) =
      affinePermSubgroup q := by
  let τ : Equiv.Perm (ZMod q) := Equiv.addLeft (1 : ZMod q)
  refine le_antisymm (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
  · have hconj : σ * τ * σ⁻¹ ∈ Subgroup.zpowers τ :=
      (Subgroup.mem_normalizer_iff.mp hσ τ).mp (Subgroup.mem_zpowers τ)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj
    have hstep : ∀ y : ZMod q, σ (1 + y) = σ y + (k : ZMod q) := by
      intro y
      have hy : (σ * τ * σ⁻¹) (σ y) = (τ ^ k) (σ y) := by rw [hk]
      have hinv : σ⁻¹ (σ y) = y := Equiv.symm_apply_apply σ y
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv,
        Equiv.coe_addLeft, zpow_addLeft_one_apply, add_comm] at hy
      exact hy
    have hnat : ∀ n : ℕ, σ (n : ZMod q) = (k : ZMod q) * (n : ZMod q) + σ 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, add_comm (n : ZMod q) 1, hstep (n : ZMod q), ih]
        ring
    have hne : NeZero q := NeZero.of_pos (Fact.out : q.Prime).pos
    have hall : ∀ x : ZMod q, σ x = (k : ZMod q) * x + σ 0 := by
      intro x
      have hx := hnat x.val
      rwa [ZMod.natCast_zmod_val] at hx
    have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (Fact.out : q.Prime).ne_one
    have hk0 : (k : ZMod q) ≠ 0 := by
      intro hkzero
      have h10 : σ 1 = σ 0 := by
        rw [hall 1, hall 0, hkzero]
        ring
      exact one_ne_zero (σ.injective h10)
    exact mem_affinePermSubgroup_iff.mpr ⟨Units.mk0 (k : ZMod q) hk0, σ 0, hall⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      have hconj : σ * τ ^ j * σ⁻¹ = (σ * τ * σ⁻¹) ^ j := by
        simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj σ) τ j
      rw [hconj]
      exact Subgroup.zpow_mem _ (conj_addLeft_one_mem_zpowers_of_mem_affine hσ) j
    · intro hh
      have hinv : σ⁻¹ * (σ * h * σ⁻¹) * (σ⁻¹)⁻¹ ∈ Subgroup.zpowers τ := by
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hh
        rw [← hj]
        have hconj : σ⁻¹ * τ ^ j * (σ⁻¹)⁻¹ = (σ⁻¹ * τ * (σ⁻¹)⁻¹) ^ j := by
          simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj σ⁻¹) τ j
        rw [hconj]
        exact Subgroup.zpow_mem _
          (conj_addLeft_one_mem_zpowers_of_mem_affine (Subgroup.inv_mem _ hσ)) j
      have hid : σ⁻¹ * (σ * h * σ⁻¹) * (σ⁻¹)⁻¹ = h := by simp [mul_assoc]
      rwa [hid] at hinv

private lemma orderOf_addLeft_one (q : ℕ) [Fact q.Prime] :
    orderOf (Equiv.addLeft (1 : ZMod q)) = q := by
  let τ : Equiv.Perm (ZMod q) := Equiv.addLeft (1 : ZMod q)
  have hpow : τ ^ q = 1 := by
    ext x
    rw [← zpow_natCast, zpow_addLeft_one_apply, Int.cast_natCast, ZMod.natCast_self, zero_add,
      Equiv.Perm.one_apply]
  rcases (Fact.out : q.Prime).eq_one_or_self_of_dvd (orderOf τ)
      (orderOf_dvd_of_pow_eq_one hpow) with h1 | hq
  · exfalso
    have hτ1 : τ = 1 := orderOf_eq_one_iff.mp h1
    have hnt : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (Fact.out : q.Prime).ne_one
    have h01 : (1 : ZMod q) = 0 := by
      have h0 : τ 0 = (1 : Equiv.Perm (ZMod q)) 0 := by rw [hτ1]
      simp [τ] at h0
    exact one_ne_zero h01
  · exact hq

/-- Every permutation of $\mathrm{ZMod}\,q$ of prime order $q$ is conjugate in
$\mathrm{Sym}(\mathrm{ZMod}\,q)$ to the unit translation $\mathrm{Equiv.addLeft}\,1$. -/
theorem isConj_addLeft_one_of_orderOf_eq {q : ℕ} [Fact q.Prime]
    {g : Equiv.Perm (ZMod q)} (hg : orderOf g = q) :
    IsConj g (Equiv.addLeft (1 : ZMod q)) := by
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hprime : Nat.Prime (Fintype.card (ZMod q)) := by
    rw [hcard]
    exact Fact.out
  have horder : orderOf (Equiv.addLeft (1 : ZMod q)) = q := orderOf_addLeft_one q
  have hg_cyc : g.IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' hprime (hg.trans hcard.symm)
  have h1_cyc : (Equiv.addLeft (1 : ZMod q)).IsCycle :=
    Equiv.Perm.isCycle_of_prime_order'' hprime (horder.trans hcard.symm)
  rw [hg_cyc.isConj_iff h1_cyc, ← hg_cyc.orderOf, ← h1_cyc.orderOf, hg, horder]

end Affine

section PrimeDegreeNormal

/-- Every nontrivial normal subgroup of a pretransitive permutation group of prime degree acts
pretransitively. -/
theorem isPretransitive_of_normal_of_ne_bot_of_prime_card
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (A : Subgroup (Equiv.Perm Ω)) (hA : MulAction.IsPretransitive A Ω)
    (N : Subgroup A) [N.Normal] (hN : N ≠ ⊥) :
    MulAction.IsPretransitive N Ω := by
  have hfin : Fintype Ω := Fintype.ofFinite Ω
  have hprim : MulAction.IsPreprimitive A Ω :=
    MulAction.IsPreprimitive.of_prime_card (hq ▸ Fact.out)
  exact MulAction.IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN

/-- If $A \le \mathrm{Sym}(\mathrm{ZMod}\,q)$ ($q$ prime) acts pretransitively on
$\mathrm{ZMod}\,q$ and admits a normal subgroup $T \trianglelefteq A$ of order $q$, then $A$ is
conjugate in $\mathrm{Sym}(\mathrm{ZMod}\,q)$ into `Equiv.Perm.affinePermSubgroup q`. -/
theorem exists_isConj_le_affinePermSubgroup_of_normal
    {q : ℕ} [Fact q.Prime] (A : Subgroup (Equiv.Perm (ZMod q)))
    (hA : MulAction.IsPretransitive A (ZMod q))
    (T : Subgroup A) [T.Normal] (hT : Nat.card T = q) :
    ∃ σ : Equiv.Perm (ZMod q),
      Subgroup.map (MulAut.conj σ).toMonoidHom A ≤ affinePermSubgroup q := by
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    rw [hbot, Nat.card_unique] at hT
    exact (Fact.out : q.Prime).one_lt.ne hT
  have hT_trans : MulAction.IsPretransitive T (ZMod q) :=
    isPretransitive_of_normal_of_ne_bot_of_prime_card (Nat.card_zmod q) A hA T hT_ne
  have hT_cyc : IsCyclic T := isCyclic_of_prime_card hT
  obtain ⟨t, ht⟩ := hT_cyc.exists_generator
  let g : Equiv.Perm (ZMod q) := ((t : A) : Equiv.Perm (ZMod q))
  have hg_trans : MulAction.IsPretransitive (Subgroup.zpowers g) (ZMod q) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u, hu⟩ := hT_trans.exists_smul_eq x y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ht u)
    refine ⟨⟨g ^ k, Subgroup.zpow_mem_zpowers g k⟩, ?_⟩
    have hgu : (g ^ k) = ((u : A) : Equiv.Perm (ZMod q)) := by
      have hpow : (((t ^ k : T) : A) : Equiv.Perm (ZMod q)) = g ^ k := by
        simp [g]
      rw [← hpow, hk]
    change (g ^ k) x = y
    rw [hgu]
    exact hu
  have horder : orderOf g = q := by
    have hdvd1 : orderOf g ∣ q := by
      have hgt : orderOf g = orderOf t :=
        (Subgroup.orderOf_coe (t : A)).trans (Subgroup.orderOf_coe t)
      have hordT : orderOf t ∣ Nat.card T := orderOf_dvd_natCard t
      rw [hT] at hordT
      rwa [hgt]
    have hdvd2 : q ∣ orderOf g := by
      have hcardz : Nat.card (ZMod q) = q := Nat.card_zmod q
      have hdvd2' : Nat.card (ZMod q) ∣ Nat.card (Subgroup.zpowers g) :=
        TauCeti.natCard_dvd_natCard_of_isPretransitive (Subgroup.zpowers g)
      rwa [hcardz, Nat.card_zpowers] at hdvd2'
    exact Nat.dvd_antisymm hdvd1 hdvd2
  obtain ⟨σ, hσ⟩ := isConj_iff.mp (isConj_addLeft_one_of_orderOf_eq horder)
  refine ⟨σ, fun y hy ↦ ?_⟩
  obtain ⟨a, haA, rfl⟩ := Subgroup.mem_map.mp hy
  change σ * a * σ⁻¹ ∈ affinePermSubgroup q
  rw [← normalizer_zpowers_addLeft_one, Subgroup.mem_normalizer_iff]
  have hconj_zpow : ∀ b ∈ A, (σ * b * σ⁻¹) * Equiv.addLeft (1 : ZMod q) * (σ * b * σ⁻¹)⁻¹ ∈
      Subgroup.zpowers (Equiv.addLeft (1 : ZMod q)) := by
    intro b hbA
    let b' : A := ⟨b, hbA⟩
    have hmem : b' * (t : A) * b'⁻¹ ∈ T := ‹T.Normal›.conj_mem (t : A) t.property b'
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (ht ⟨b' * (t : A) * b'⁻¹, hmem⟩)
    have hm_perm : b * g * b⁻¹ = g ^ m := by
      have hm1 := congrArg (fun x : T ↦ ((x : A) : Equiv.Perm (ZMod q))) hm
      simpa [b', g] using hm1.symm
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
    rw [← hσ]
    have hpow : (σ * g * σ⁻¹) ^ m = σ * g ^ m * σ⁻¹ := by
      simpa only [MulAut.conj_apply] using (map_zpow (MulAut.conj σ) g m).symm
    rw [hpow, ← hm_perm]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
  have hconj_eq : ∀ (u : Equiv.Perm (ZMod q)) (j : ℤ),
      u * Equiv.addLeft (1 : ZMod q) ^ j * u⁻¹ =
        (u * Equiv.addLeft (1 : ZMod q) * u⁻¹) ^ j := by
    intro u j
    simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj u) (Equiv.addLeft (1 : ZMod q)) j
  intro z
  constructor
  · intro hz
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [hconj_eq (σ * a * σ⁻¹) j]
    exact Subgroup.zpow_mem _ (hconj_zpow a haA) j
  · intro hz
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hz
    have hinv_mem : (σ * a⁻¹ * σ⁻¹) * ((σ * a * σ⁻¹) * z * (σ * a * σ⁻¹)⁻¹) *
        (σ * a⁻¹ * σ⁻¹)⁻¹ ∈ Subgroup.zpowers (Equiv.addLeft (1 : ZMod q)) := by
      rw [← hj, hconj_eq (σ * a⁻¹ * σ⁻¹) j]
      exact Subgroup.zpow_mem _ (hconj_zpow a⁻¹ (A.inv_mem haA)) j
    have hid : (σ * a⁻¹ * σ⁻¹) * ((σ * a * σ⁻¹) * z * (σ * a * σ⁻¹)⁻¹) *
        (σ * a⁻¹ * σ⁻¹)⁻¹ = z := by
      group
    rwa [hid] at hinv_mem

/-- If $G \le \mathrm{Sym}(\Omega)$ acts on a finite set $\Omega$ of prime cardinality $q$ and
$H \trianglelefteq G$ is a simple normal subgroup acting pretransitively on $\Omega$, then $H$ is
contained in every nontrivial normal subgroup $N \trianglelefteq G$. -/
theorem simple_normal_le_of_normal_ne_bot_of_prime_card
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (G : Subgroup (Equiv.Perm Ω)) (H : Subgroup G) [H.Normal] [IsSimpleGroup H]
    (hH : MulAction.IsPretransitive H Ω) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    H ≤ N := by
  have hnorm : ((H ⊓ N).subgroupOf H).Normal := by
    refine ⟨fun x hx y ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact ⟨H.mul_mem (H.mul_mem y.property hx.1) (H.inv_mem y.property),
      ‹N.Normal›.conj_mem _ hx.2 y.val⟩
  rcases Subgroup.Normal.eq_bot_or_eq_top ((H ⊓ N).subgroupOf H) with hbot | htop
  · exfalso
    have hdisj : H ⊓ N = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have hx' : (⟨x, hx.1⟩ : H) ∈ (H ⊓ N).subgroupOf H := hx
      rw [hbot, Subgroup.mem_bot] at hx'
      exact congrArg Subtype.val hx'
    have hcomm : ∀ h ∈ H, ∀ n ∈ N, Commute h n := by
      intro h hh n hn
      have hc1 : h * n * h⁻¹ * n⁻¹ ∈ H := by
        rw [mul_assoc h n h⁻¹, mul_assoc h (n * h⁻¹) n⁻¹]
        exact H.mul_mem hh (‹H.Normal›.conj_mem _ (H.inv_mem hh) n)
      have hc2 : h * n * h⁻¹ * n⁻¹ ∈ N :=
        N.mul_mem (‹N.Normal›.conj_mem _ hn h) (N.inv_mem hn)
      have hcbot : h * n * h⁻¹ * n⁻¹ = 1 := by
        have hmem : h * n * h⁻¹ * n⁻¹ ∈ H ⊓ N := ⟨hc1, hc2⟩
        rwa [hdisj, Subgroup.mem_bot] at hmem
      exact eq_mul_of_mul_inv_eq (mul_inv_eq_one.mp hcbot)
    classical
    have hfin : Fintype Ω := Fintype.ofFinite Ω
    let Hperm : Subgroup (Equiv.Perm Ω) := H.map G.subtype
    have hHperm : MulAction.IsPretransitive Hperm Ω := by
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨h, hh⟩ := hH.exists_smul_eq x y
      exact ⟨⟨(h : G), h, h.property, rfl⟩, hh⟩
    have hqcard : Nat.Prime (Fintype.card Ω) := by
      rw [← Nat.card_eq_fintype_card, hq]
      exact Fact.out
    obtain ⟨g, hgH, hg_cyc, hg_supp⟩ :=
      TauCeti.exists_isCycle_mem_of_isPretransitive_of_prime_card hHperm hqcard
    obtain ⟨h₀, hh₀, hg_eq⟩ := Subgroup.mem_map.mp hgH
    subst hg_eq
    have hg_trans :
        MulAction.IsPretransitive (Subgroup.zpowers (G.subtype h₀)) Ω := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : (G.subtype h₀) x ≠ x :=
        mem_supportFinset_iff.mp (hg_supp ▸ Finset.mem_univ x)
      have hy : (G.subtype h₀) y ≠ y :=
        mem_supportFinset_iff.mp (hg_supp ▸ Finset.mem_univ y)
      obtain ⟨k, hk⟩ := hg_cyc.sameCycle hx hy
      exact ⟨⟨(G.subtype h₀) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, hk⟩
    have hcent := centralizer_zpowers_eq_of_isPretransitive (G.subtype h₀) hg_trans
    apply hN
    rw [Subgroup.eq_bot_iff_forall]
    intro n hn
    have hcn : Commute (G.subtype h₀) (n : Equiv.Perm Ω) :=
      congrArg (fun x : G ↦ (x : Equiv.Perm Ω)) (hcomm h₀ hh₀ n hn)
    have hn_cent : (n : Equiv.Perm Ω) ∈
        Subgroup.centralizer (Subgroup.zpowers (G.subtype h₀) : Set (Equiv.Perm Ω)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      obtain ⟨k, rfl⟩ := hz
      exact hcn.zpow_left k
    rw [hcent, Subgroup.mem_zpowers_iff] at hn_cent
    obtain ⟨k, hk⟩ := hn_cent
    have hnk : n = h₀ ^ k := by
      apply Subtype.val_injective
      simpa using hk.symm
    have hnH : n ∈ H := hnk ▸ H.zpow_mem hh₀ k
    have hn_bot : n ∈ H ⊓ N := ⟨hnH, hn⟩
    rwa [hdisj, Subgroup.mem_bot] at hn_bot
  · intro x hx
    have hx' : (⟨x, hx⟩ : H) ∈ (⊤ : Subgroup H) := Subgroup.mem_top _
    rw [← htop, Subgroup.mem_subgroupOf] at hx'
    exact hx'.2

/-- Under the hypotheses of `Equiv.Perm.simple_normal_le_of_normal_ne_bot_of_prime_card`, if $p$ is
a prime not dividing $[G : H]$, then any normal subgroup $N \trianglelefteq G$ with $p \mid [G : N]$
is trivial. -/
theorem eq_bot_of_normal_of_not_dvd_index_of_prime_card
    {Ω : Type*} [Finite Ω] {q : ℕ} [Fact q.Prime] (hq : Nat.card Ω = q)
    (G : Subgroup (Equiv.Perm Ω)) (H : Subgroup G) [H.Normal] [IsSimpleGroup H]
    (hH : MulAction.IsPretransitive H Ω) {p : ℕ} (hp : p.Prime)
    (hpH : ¬ p ∣ H.index) (N : Subgroup G) [N.Normal] (hpN : p ∣ N.index) :
    N = ⊥ := by
  by_contra hN
  have hle : H ≤ N :=
    simple_normal_le_of_normal_ne_bot_of_prime_card hq G H hH N hN
  have hcop : Nat.Coprime p H.index := hp.coprime_iff_not_dvd.mpr hpH
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl (hpN.trans (Subgroup.index_dvd_of_le hle)))

end PrimeDegreeNormal

section Witnesses

/-- Positive witness on `Fin 5`: for $G = \mathrm{Sym}(\mathrm{Fin}\,5)$ and
$H = \mathrm{Alt}(\mathrm{Fin}\,5)$, we have $3 \nmid [G : H] = 2$, so every normal subgroup of
$G$ of index divisible by $3$ is trivial. -/
theorem eq_bot_of_normal_of_not_dvd_index_witness_perm_fin_five :
    let G : Subgroup (Equiv.Perm (Fin 5)) := ⊤
    let H : Subgroup G := (alternatingGroup (Fin 5)).subgroupOf G
    H.Normal ∧ IsSimpleGroup H ∧ MulAction.IsPretransitive H (Fin 5) ∧
      ¬ 3 ∣ H.index ∧ ∀ N : Subgroup G, N.Normal → 3 ∣ N.index → N = ⊥ := by
  let G : Subgroup (Equiv.Perm (Fin 5)) := ⊤
  let H : Subgroup G := (alternatingGroup (Fin 5)).subgroupOf G
  have hH_norm : H.Normal := inferInstance
  have hA5_simp : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hH_simp : IsSimpleGroup H :=
    (Subgroup.subgroupOfEquivOfLe (le_top : alternatingGroup (Fin 5) ≤ G)).isSimpleGroup
  have hrot : finRotate 5 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  have hH_trans : MulAction.IsPretransitive H (Fin 5) := by
    refine ⟨fun x y ↦ ?_⟩
    let r : H := ⟨⟨finRotate 5, Subgroup.mem_top _⟩, hrot⟩
    refine ⟨r ^ ((y.val + 5 - x.val) % 5), ?_⟩
    change (finRotate 5 ^ ((y.val + 5 - x.val) % 5)) x = y
    fin_cases x <;> fin_cases y <;> decide
  have hH_idx : H.index = 2 := by
    have hmul : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
    have hcardH : Nat.card H = 60 := by
      have heq : Nat.card H = Nat.card (alternatingGroup (Fin 5)) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (le_top : alternatingGroup (Fin 5) ≤ G)).toEquiv
      have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
      have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
        rw [Nat.card_perm, Nat.card_fin]
        decide
      rw [hperm] at h2
      omega
    have hcardG : Nat.card G = 120 := by
      rw [Nat.card_congr (Subgroup.topEquiv : G ≃* Equiv.Perm (Fin 5)).toEquiv,
        Nat.card_perm, Nat.card_fin]
      decide
    rw [hcardH, hcardG] at hmul
    omega
  have h3H : ¬ 3 ∣ H.index := by
    rw [hH_idx]
    decide
  refine ⟨hH_norm, hH_simp, hH_trans, h3H, fun N hN hpN ↦ ?_⟩
  have h5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact eq_bot_of_normal_of_not_dvd_index_of_prime_card (Nat.card_fin 5) G H hH_trans
    Nat.prime_three h3H N hpN

/-- Sharpness witness in composite degree $q = 12$: in
$G = H \times C_2 \le \mathrm{Sym}(\mathrm{Fin}\,12)$ with $H \cong A_5$ acting transitively on the
$12$ cosets of a $5$-cycle subgroup, $H$ is a transitive simple normal subgroup of $G$ not contained
in the nontrivial normal subgroup $N = C_2 \trianglelefteq G$. -/
theorem not_simple_normal_le_composite_degree_twelve :
    ¬ Nat.Prime (Nat.card (Fin 12)) ∧
      ∃ (G : Subgroup (Equiv.Perm (Fin 12))) (H N : Subgroup G),
        H.Normal ∧ IsSimpleGroup H ∧ MulAction.IsPretransitive H (Fin 12) ∧
          N.Normal ∧ N ≠ ⊥ ∧ ¬ H ≤ N := by
  refine ⟨by rw [Nat.card_fin]; decide, ?_⟩
  let A5 := alternatingGroup (Fin 5)
  have hA5_simp : IsSimpleGroup A5 :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have hcardA5 : Nat.card A5 = 60 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 5)
    have hperm : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    rw [hperm] at h2
    dsimp only [A5]
    omega
  have hc_mem : finRotate 5 ∈ A5 := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let c : A5 := ⟨finRotate 5, hc_mem⟩
  have hc_pow : c ^ 5 = 1 := Subtype.ext (by change finRotate 5 ^ 5 = 1; decide)
  have hc_ord : orderOf c = 5 := by
    rcases Nat.prime_five.eq_one_or_self_of_dvd (orderOf c)
        (orderOf_dvd_of_pow_eq_one hc_pow) with h1 | h5
    · exfalso
      have hc1 : c = 1 := orderOf_eq_one_iff.mp h1
      have hne : finRotate 5 ≠ (1 : Equiv.Perm (Fin 5)) := by decide
      exact hne (congrArg Subtype.val hc1)
    · exact h5
  let K : Subgroup A5 := Subgroup.zpowers c
  have hcardK : Nat.card K = 5 := (Nat.card_zpowers c).trans hc_ord
  have hidxK : K.index = 12 := by
    have hmul := Subgroup.card_mul_index K
    rw [hcardK, hcardA5] at hmul
    omega
  have hcardQ : Nat.card (A5 ⧸ K) = 12 := hidxK
  have hfinQ : Fintype (A5 ⧸ K) := Fintype.ofFinite (A5 ⧸ K)
  let e : (A5 ⧸ K) ≃ Fin 12 :=
    Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      hcardQ, Nat.card_fin])
  let φ : A5 →* Equiv.Perm (A5 ⧸ K) := MulAction.toPermHom A5 (A5 ⧸ K)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hker_le : φ.ker ≤ K := by
      intro a ha
      rw [MonoidHom.mem_ker] at ha
      have h1 : φ a ((1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) := by
        rw [ha, Equiv.Perm.one_apply]
      change ((a * 1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) at h1
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at h1
      exact h1
    rcases Subgroup.Normal.eq_bot_or_eq_top φ.ker with hbot | htop
    · exact hbot
    · exfalso
      have hle : Nat.card A5 ≤ Nat.card K := by
        have htop_le : (⊤ : Subgroup A5) ≤ K := htop ▸ hker_le
        simpa using Subgroup.card_le_of_le htop_le
      omega
  let w_perm : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
  have hw_mem : w_perm ∈ A5 := by
    rw [Equiv.Perm.mem_alternatingGroup]
    decide
  let w : A5 := ⟨w_perm, hw_mem⟩
  have hw_sq : w * w = 1 := Subtype.ext (by change w_perm * w_perm = 1; decide)
  have hw_conj : w * c * w⁻¹ = c⁻¹ :=
    Subtype.ext (by change w_perm * finRotate 5 * w_perm⁻¹ = (finRotate 5)⁻¹; decide)
  have hw_not_mem : w ∉ K := by
    intro hwK
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hwK
    have hnn : 0 ≤ j % 5 := Int.emod_nonneg j (by decide)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = j % 5 :=
      ⟨(j % 5).toNat, Int.toNat_of_nonneg hnn⟩
    have hj_mod : c ^ k = w := by
      have hmod : j = 5 * (j / 5) + j % 5 := (Int.mul_ediv_add_emod j 5).symm
      have hc5 : c ^ (5 : ℤ) = 1 := hc_pow
      have hkp : c ^ (j % 5) = c ^ k := by rw [← hk, zpow_natCast]
      rw [hmod, zpow_add, zpow_mul, hc5, one_zpow, one_mul, hkp] at hj
      exact hj
    have hk_lt : k < 5 := by
      have hlt : j % 5 < 5 := Int.emod_lt_of_pos j (by decide)
      omega
    have hdec : ∀ m : Fin 5, finRotate 5 ^ (m : ℕ) ≠ w_perm := by decide
    exact hdec ⟨k, hk_lt⟩ (congrArg Subtype.val hj_mod)
  have hw_norm : ∀ x ∈ K, w⁻¹ * x * w ∈ K := by
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hinv : w⁻¹ = w := inv_eq_of_mul_eq_one_right hw_sq
    have hconj : w⁻¹ * c ^ j * w = c ^ (-j) := by
      calc w⁻¹ * c ^ j * w
        _ = w * c ^ j * w⁻¹ := by rw [hinv]
        _ = (w * c * w⁻¹) ^ j := by simp
        _ = (c⁻¹) ^ j := by rw [hw_conj]
        _ = (c ^ j)⁻¹ := by rw [inv_zpow]
        _ = c ^ (-j) := by rw [← zpow_neg]
    rw [hconj]
    exact Subgroup.zpow_mem_zpowers c (-j)
  let τ_fun : (A5 ⧸ K) → (A5 ⧸ K) :=
    Quotient.lift (fun g : A5 ↦ (g * w : A5 ⧸ K)) fun g₁ g₂ h12 ↦ by
      have hrel : g₁⁻¹ * g₂ ∈ K := (QuotientGroup.leftRel_apply).mp h12
      apply Quotient.sound
      change (QuotientGroup.leftRel K) (g₁ * w) (g₂ * w)
      rw [QuotientGroup.leftRel_apply]
      have hid : (g₁ * w)⁻¹ * (g₂ * w) = w⁻¹ * (g₁⁻¹ * g₂) * w := by group
      rw [hid]
      exact hw_norm (g₁⁻¹ * g₂) hrel
  have hτ_invol : Function.Involutive τ_fun := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      change ((g * w) * w : A5 ⧸ K) = (g : A5 ⧸ K)
      rw [mul_assoc, hw_sq, mul_one]
  let τ : Equiv.Perm (A5 ⧸ K) :=
    { toFun := τ_fun
      invFun := τ_fun
      left_inv := hτ_invol
      right_inv := hτ_invol }
  have hτ_ne : τ ≠ 1 := by
    intro h1
    have hq1 : τ ((1 : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) := by
      rw [h1, Equiv.Perm.one_apply]
    change ((1 * w : A5) : A5 ⧸ K) = ((1 : A5) : A5 ⧸ K) at hq1
    rw [one_mul, QuotientGroup.eq, mul_one, inv_mem_iff] at hq1
    exact hw_not_mem hq1
  have hφ_comm : ∀ a : A5, φ a * τ = τ * φ a := by
    intro a
    ext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change ((a * (g * w) : A5) : A5 ⧸ K) = (((a * g) * w : A5) : A5 ⧸ K)
      rw [mul_assoc]
  let ψ : A5 →* Equiv.Perm (Fin 12) :=
    { toFun := fun a ↦ e.permCongr (φ a)
      map_one' := by ext x; simp
      map_mul' := fun a b ↦ by simp [Equiv.permCongr_mul] }
  have hψ_inj : Function.Injective ψ :=
    e.permCongr.injective.comp hφ_inj
  let τ₀ : Equiv.Perm (Fin 12) := e.permCongr τ
  have hτ₀_ne : τ₀ ≠ 1 := by
    intro h1
    apply hτ_ne
    apply e.permCongr.injective
    ext x
    simp [τ₀, h1]
  have hψ_comm : ∀ x ∈ ψ.range, ∀ y ∈ Subgroup.zpowers τ₀, Commute x y := by
    rintro x ⟨a, rfl⟩ y ⟨k, rfl⟩
    have h1 : ψ a * τ₀ = τ₀ * ψ a := by
      change e.permCongr (φ a) * e.permCongr τ = e.permCongr τ * e.permCongr (φ a)
      rw [← Equiv.permCongr_mul, ← Equiv.permCongr_mul, hφ_comm a]
    exact Commute.zpow_right h1 k
  let G : Subgroup (Equiv.Perm (Fin 12)) := ψ.range ⊔ Subgroup.zpowers τ₀
  let H : Subgroup G := ψ.range.subgroupOf G
  let N : Subgroup G := (Subgroup.zpowers τ₀).subgroupOf G
  have hG_norm_H : G ≤ Subgroup.normalizer ψ.range := by
    refine sup_le Subgroup.le_normalizer fun y hy ↦ ?_
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      have hcomm : y * x = x * y := (hψ_comm x hx y hy).symm
      rwa [hcomm, mul_inv_cancel_right]
    · intro hx
      have hcomm : (y * x * y⁻¹) * y = y * (y * x * y⁻¹) :=
        hψ_comm (y * x * y⁻¹) hx y hy
      have hyx : y * x = y * (y * x * y⁻¹) := by
        simpa [mul_assoc] using hcomm
      have hxy : x = y * x * y⁻¹ := mul_left_cancel hyx
      rwa [hxy]
  have hG_norm_N : G ≤ Subgroup.normalizer (Subgroup.zpowers τ₀) := by
    refine sup_le (fun x hx ↦ ?_) Subgroup.le_normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have hcomm : x * y = y * x := hψ_comm x hx y hy
      rwa [hcomm, mul_inv_cancel_right]
    · intro hy
      have hcomm : x * (x * y * x⁻¹) = (x * y * x⁻¹) * x :=
        hψ_comm x hx (x * y * x⁻¹) hy
      have hxy : x * y = x * (x * y * x⁻¹) := by
        simpa [mul_assoc] using hcomm.symm
      have hyx : y = x * y * x⁻¹ := mul_left_cancel hxy
      rwa [hyx]
  have hH_norm : H.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hG_norm_H g.property) n).mp hn
  have hN_norm : N.Normal := by
    refine ⟨fun n hn g ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact (Subgroup.mem_normalizer_iff.mp (hG_norm_N g.property) n).mp hn
  have hH_simp : IsSimpleGroup H := by
    have e1 : A5 ≃* ψ.range := MonoidHom.ofInjective hψ_inj
    have e2 : H ≃* ψ.range := Subgroup.subgroupOfEquivOfLe le_sup_left
    exact (e2.trans e1.symm).isSimpleGroup
  have hH_trans : MulAction.IsPretransitive H (Fin 12) := by
    refine ⟨fun i j ↦ ?_⟩
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A5 (e.symm i) (e.symm j)
    refine ⟨⟨⟨ψ a, (le_sup_left : ψ.range ≤ G) ⟨a, rfl⟩⟩, ⟨a, rfl⟩⟩, ?_⟩
    change ψ a i = j
    have ha' : φ a (e.symm i) = e.symm j := ha
    change e.permCongr (φ a) i = j
    rw [Equiv.permCongr_apply, ha', e.apply_symm_apply]
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have hmem : (⟨τ₀, (le_sup_right : Subgroup.zpowers τ₀ ≤ G)
        (Subgroup.mem_zpowers τ₀)⟩ : G) ∈ N :=
      Subgroup.mem_zpowers τ₀
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hτ₀_ne (congrArg Subtype.val hmem)
  have hnot_le : ¬ H ≤ N := by
    intro hle
    have hcardH : Nat.card H = 60 := by
      have e1 : A5 ≃* ψ.range := MonoidHom.ofInjective hψ_inj
      have e2 : H ≃* ψ.range := Subgroup.subgroupOfEquivOfLe le_sup_left
      rw [Nat.card_congr (e2.trans e1.symm).toEquiv, hcardA5]
    have hcardN : Nat.card N = 2 := by
      have eN : N ≃* Subgroup.zpowers τ₀ := Subgroup.subgroupOfEquivOfLe le_sup_right
      rw [Nat.card_congr eN.toEquiv, Nat.card_zpowers]
      have hsq : τ₀ ^ 2 = 1 := by
        have hτ2 : τ * τ = 1 := Equiv.ext fun q ↦ hτ_invol q
        change e.permCongr τ * e.permCongr τ = 1
        rw [← Equiv.permCongr_mul, hτ2]
        ext x
        simp
      rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf τ₀)
          (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
      · exact (hτ₀_ne (orderOf_eq_one_iff.mp h1)).elim
      · exact h2
    have hcard_le := Subgroup.card_le_of_le hle
    omega
  exact ⟨G, H, N, hH_norm, hH_simp, hH_trans, hN_norm, hN_ne, hnot_le⟩

end Witnesses

end Equiv.Perm
