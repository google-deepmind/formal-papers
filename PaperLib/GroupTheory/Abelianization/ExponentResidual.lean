module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# $n$-Torsion Subgroups, Exponent Residuals $G^{[n]}$, and Coprime Splitting

This module develops the $n$-torsion subgroup `Subgroup.nTorsion A n` of a commutative group, its
identification with `rootsOfUnity n M` in unit groups, the $n$-exponent abelianization residual
`Subgroup.exponentResidual G n` ($G^{[n]} = [G, G] \vee \langle g^n \mid g \in G \rangle$),
its universal property and $n$-torsion homomorphism isomorphisms, coprime residual splitting,
the prime-power order realization lemma `Nat.Prime.exists_orderOf_eq_pow_of_dvd_exponent`, and
concrete witnesses on `Equiv.Perm (Fin 3)`, `Multiplicative (ZMod 12)`,
`Multiplicative (ZMod 4)`, and `ℚˣ`.

## Main declarations

- `Subgroup.nTorsion`: $n$-torsion subgroup API (`_def`, `mem_nTorsion_iff`, characteristicity,
  `nTorsion_dvd`, `nTorsion_inf`, `nTorsion_eq_nTorsion_gcd_exponent`, products, quotients).
- `Subgroup.exponentResidual`, `Subgroup.exponentResidual_le_iff_of_normal`,
  `Subgroup.exponentResidual_gcd_exponent_abelianization`,
  `QuotientGroup.quotientAbelianizationExponentResidualMulEquiv`: $G^{[n]}$ and its structural API.
- `QuotientGroup.exponentResidualLift`, `MonoidHom.nTorsionEquivMonoidHomNTorsion`,
  `MonoidHom.monoidHomNTorsionEquivQuotient`, `MonoidHom.quotientNTorsionEquivQuotient`,
  `MonoidHom.nTorsionEquivQuotient`, `MonoidHom.monoidHomNTorsionEquivQuotientTarget`: universal
  property and $n$-torsion homomorphism isomorphisms.
- `Nat.Prime.exists_orderOf_eq_pow_of_dvd_exponent`,
  `Subgroup.coprime_index_exponentResidual_relIndex_commutator`,
  `Subgroup.coprime_index_exponentResidual_relIndex_commutator_of_le`: prime-power element
  orders, coprimality of `[H : H^{[n]}]` and `[H^{[n]} : [H, H]]`, and witnesses.

## References

* Benjamín García, Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and
  cyclic fiber groups*, arXiv:2406.14513 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. The $n$-torsion subgroup `Subgroup.nTorsion` -/

namespace Subgroup

section NTorsion

variable (A : Type*) [CommGroup A]

/-- The $n$-torsion subgroup $A_n = \{a \in A \mid a^n = 1\}$ of a commutative group $A$. -/
def nTorsion (n : ℕ) : Subgroup A := (powMonoidHom n : A →* A).ker

/-- Definitional expansion of `Subgroup.nTorsion`. -/
theorem nTorsion_def (n : ℕ) : nTorsion A n = (powMonoidHom n : A →* A).ker := rfl

variable {A}

@[simp, grind =]
theorem mem_nTorsion_iff {n : ℕ} {a : A} : a ∈ nTorsion A n ↔ a ^ n = 1 := Iff.rfl

variable (A)

/-- The $n$-torsion subgroup `nTorsion A n` is characteristic in $A$. -/
instance instCharacteristicNTorsion (n : ℕ) : (nTorsion A n).Characteristic := by
  refine characteristic_iff_le_comap.mpr fun φ a ha ↦ ?_
  simp only [mem_comap, mem_nTorsion_iff, MulEquiv.coe_toMonoidHom, ← map_pow]
  rw [mem_nTorsion_iff.mp ha, map_one]

@[simp, grind =] theorem nTorsion_zero : nTorsion A 0 = ⊤ := by ext a; simp

@[simp, grind =] theorem nTorsion_one : nTorsion A 1 = ⊥ := by ext a; simp

variable {A}

/-- If $m \mid n$, then $A_m \le A_n$. -/
theorem nTorsion_dvd {m n : ℕ} (hmn : m ∣ n) : nTorsion A m ≤ nTorsion A n := by
  obtain ⟨k, rfl⟩ := hmn
  intro a ha; rw [mem_nTorsion_iff, pow_mul, mem_nTorsion_iff.mp ha, one_pow]

variable (A)

@[simp, grind =]
theorem nTorsion_inf (m n : ℕ) : nTorsion A m ⊓ nTorsion A n = nTorsion A (m.gcd n) := by
  ext a; simp [pow_gcd_eq_one]

/-- $A_n = \top$ if and only if $a^n = 1$ for all $a \in A$. -/
theorem nTorsion_eq_top_iff {n : ℕ} : nTorsion A n = ⊤ ↔ ∀ a : A, a ^ n = 1 := by
  simp [eq_top_iff']

/-- $A_n = \top$ if and only if $\mathrm{exp}(A) \mid n$. -/
theorem nTorsion_eq_top_iff_exponent_dvd {n : ℕ} :
    nTorsion A n = ⊤ ↔ Monoid.exponent A ∣ n := by
  rw [nTorsion_eq_top_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]

/-- In any commutative group $A$, $A_n = A_{\gcd(n, \mathrm{exp}(A))}$. -/
theorem nTorsion_eq_nTorsion_gcd_exponent (n : ℕ) :
    nTorsion A n = nTorsion A (n.gcd (Monoid.exponent A)) := by
  ext a; simp [pow_gcd_eq_one, Monoid.pow_exponent_eq_one]

variable {A}

/-- Any homomorphism $f : A \to^* B$ between commutative groups carries $A_n$ into $B_n$. -/
theorem map_nTorsion_le {B : Type*} [CommGroup B] (f : A →* B) (n : ℕ) :
    (nTorsion A n).map f ≤ nTorsion B n := by
  rintro _ ⟨a, ha, rfl⟩; rw [mem_nTorsion_iff, ← map_pow, mem_nTorsion_iff.mp ha, map_one]

/-- If $A_n = \top$, then $(A / N)_n = \top$ for any subgroup $N \le A$. -/
theorem nTorsion_quotient_eq_top {n : ℕ} (N : Subgroup A) (hA : nTorsion A n = ⊤) :
    nTorsion (A ⧸ N) n = ⊤ := by
  rw [nTorsion_eq_top_iff] at hA ⊢
  intro q; refine QuotientGroup.induction_on q fun a ↦ ?_
  rw [← QuotientGroup.mk_pow, hA a, QuotientGroup.mk_one]

end NTorsion

/-- The $n$-torsion subgroup of a product $A \times B$ is $A_n \times B_n$. -/
theorem nTorsion_prod (A B : Type*) [CommGroup A] [CommGroup B] (n : ℕ) :
    nTorsion (A × B) n = (nTorsion A n).prod (nTorsion B n) := by
  ext ⟨a, b⟩; simp [mem_prod]

/-- The $n$-torsion subgroup of an indexed product $\prod_i F_i$ is $\prod_i (F_i)_n$. -/
theorem nTorsion_pi {ι : Type*} (F : ι → Type*) [∀ i, CommGroup (F i)] (n : ℕ) :
    nTorsion (∀ i, F i) n = Subgroup.pi Set.univ (fun i ↦ nTorsion (F i) n) := by
  ext x; simp [mem_pi, funext_iff]

end Subgroup

namespace MulEquiv

@[simp, grind =]
theorem map_nTorsion {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) (n : ℕ) :
    (Subgroup.nTorsion A n).map (e : A →* B) = Subgroup.nTorsion B n := by
  refine le_antisymm (Subgroup.map_nTorsion_le _ n) fun b hb ↦ ⟨e.symm b, ?_, e.apply_symm_apply b⟩
  rw [SetLike.mem_coe, Subgroup.mem_nTorsion_iff, ← map_pow,
    Subgroup.mem_nTorsion_iff.mp hb, map_one]

end MulEquiv

/-! ### 2. The $n$-exponent abelianization residual $G^{[n]}$ -/

namespace Subgroup

section ExponentResidual

variable (G : Type*) [Group G]

/-- The *$n$-exponent abelianization residual*
$G^{[n]} = [G, G] \vee \langle g^n \mid g \in G \rangle$, the minimal normal subgroup of $G$ whose
quotient is an $n$-torsion commutative group. -/
def exponentResidual (n : ℕ) : Subgroup G :=
  _root_.commutator G ⊔ closure (Set.range (· ^ n : G → G))

/-- Definitional expansion of `Subgroup.exponentResidual`. -/
theorem exponentResidual_def (n : ℕ) :
    exponentResidual G n = _root_.commutator G ⊔ closure (Set.range (· ^ n : G → G)) := rfl

/-- $[G, G] \le G^{[n]}$. -/
theorem commutator_le_exponentResidual (n : ℕ) : _root_.commutator G ≤ exponentResidual G n :=
  le_sup_left

/-- $g^n \in G^{[n]}$ for all $g \in G$. -/
theorem pow_mem_exponentResidual (n : ℕ) (g : G) : g ^ n ∈ exponentResidual G n :=
  mem_sup_right (subset_closure ⟨g, rfl⟩)

/-- $G^{[n]}$ is characteristic in $G$. -/
instance instCharacteristicExponentResidual (n : ℕ) : (exponentResidual G n).Characteristic := by
  have hpow : (closure (Set.range (· ^ n : G → G))).Characteristic := by
    refine characteristic_iff_map_le.mpr fun φ ↦ ?_
    rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact subset_closure ⟨φ h, (map_pow φ h n).symm⟩
  exact characteristic_sup

/-- $G^{[n]}$ is normal in $G$. -/
instance instNormalExponentResidual (n : ℕ) : (exponentResidual G n).Normal :=
  normal_of_characteristic _

/-- $G / G^{[n]}$ is commutative. -/
instance instIsMulCommutativeQuotientExponentResidual (n : ℕ) :
    IsMulCommutative (G ⧸ exponentResidual G n) :=
  Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_exponentResidual G n)

/-- Every element of $G / G^{[n]}$ has $n$-th power $1$. -/
theorem pow_mk_exponentResidual_eq_one (n : ℕ) (q : G ⧸ exponentResidual G n) : q ^ n = 1 := by
  refine QuotientGroup.induction_on q fun g ↦ ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact pow_mem_exponentResidual G n g

/-- $\mathrm{exp}(G / G^{[n]}) \mid n$. -/
theorem exponent_quotient_exponentResidual_dvd (n : ℕ) :
    Monoid.exponent (G ⧸ exponentResidual G n) ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one (pow_mk_exponentResidual_eq_one G n)

variable {G}

/-- Minimality: for $N \trianglelefteq G$, $G^{[n]} \le N$ iff $G / N$ is commutative and
$q^n = 1$ for all $q \in G / N$. -/
theorem exponentResidual_le_iff_of_normal {n : ℕ} {N : Subgroup G} [N.Normal] :
    exponentResidual G n ≤ N ↔ IsMulCommutative (G ⧸ N) ∧ ∀ q : G ⧸ N, q ^ n = 1 := by
  constructor
  · intro hle
    refine ⟨Normal.quotient_commutative_iff_commutator_le.mpr
      ((commutator_le_exponentResidual G n).trans hle), fun q ↦ ?_⟩
    refine QuotientGroup.induction_on q fun g ↦ ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hle (pow_mem_exponentResidual G n g)
  · rintro ⟨hcomm, hpow⟩
    refine sup_le (Normal.quotient_commutative_iff_commutator_le.mp hcomm) ?_
    rw [closure_le]; rintro _ ⟨g, rfl⟩
    exact (QuotientGroup.eq_one_iff (g ^ n)).mp (by simpa [QuotientGroup.mk_pow] using hpow g)

/-- $G^{[n]} \le \ker f$ iff $(f(g))^n = 1$ for all $g \in G$, when $A$ is commutative. -/
theorem exponentResidual_le_ker_iff {A : Type*} [CommGroup A] {n : ℕ} (f : G →* A) :
    exponentResidual G n ≤ f.ker ↔ ∀ g : G, (f g) ^ n = 1 := by
  rw [exponentResidual_def, sup_le_iff, closure_le]
  refine ⟨fun ⟨_, hpow⟩ g ↦ ?_, fun hpow ↦ ⟨Group.Abelianization.commutator_le_ker f, ?_⟩⟩
  · simpa [MonoidHom.mem_ker, map_pow] using hpow ⟨g, rfl⟩
  · rintro _ ⟨g, rfl⟩; simp [MonoidHom.mem_ker, hpow g]

/-- $G^{[n]} \le \ker f$ iff $\mathrm{range}(f) \le A_n$, when $A$ is commutative. -/
theorem exponentResidual_le_ker_iff_range_le_nTorsion {A : Type*} [CommGroup A] {n : ℕ}
    (f : G →* A) : exponentResidual G n ≤ f.ker ↔ f.range ≤ nTorsion A n := by
  rw [exponentResidual_le_ker_iff]
  exact ⟨fun h _ ⟨g, hg⟩ ↦ hg ▸ h g, fun h g ↦ h ⟨g, rfl⟩⟩

variable (G)

@[simp, grind =]
theorem exponentResidual_zero : exponentResidual G 0 = _root_.commutator G := by
  rw [exponentResidual_def, sup_eq_left, closure_le]; rintro _ ⟨g, rfl⟩; simp

@[simp, grind =]
theorem exponentResidual_one : exponentResidual G 1 = ⊤ := by
  rw [eq_top_iff']; intro g; simpa only [pow_one] using pow_mem_exponentResidual G 1 g

@[simp]
theorem exponentResidual_exponent_abelianization :
    exponentResidual G (Monoid.exponent (Group.Abelianization G)) = _root_.commutator G := by
  refine le_antisymm (sup_le le_rfl ?_) (commutator_le_exponentResidual G _)
  rw [closure_le]; rintro _ ⟨g, rfl⟩
  change g ^ Monoid.exponent (Group.Abelianization G) ∈ _root_.commutator G
  rw [← Group.Abelianization.of_eq_one_iff, map_pow, Monoid.pow_exponent_eq_one]

@[simp]
theorem exponentResidual_exponent :
    exponentResidual G (Monoid.exponent G) = _root_.commutator G := by
  refine le_antisymm (sup_le le_rfl ?_) (commutator_le_exponentResidual G _)
  rw [closure_le]; rintro _ ⟨g, rfl⟩
  change g ^ Monoid.exponent G ∈ _root_.commutator G
  rw [Monoid.pow_exponent_eq_one]; exact one_mem _

/-- If $m \mid n$, then $G^{[n]} \le G^{[m]}$. -/
theorem exponentResidual_antitone_dvd {m n : ℕ} (hmn : m ∣ n) :
    exponentResidual G n ≤ exponentResidual G m := by
  obtain ⟨k, rfl⟩ := hmn
  refine sup_le (commutator_le_exponentResidual G m) ?_
  rw [closure_le]; rintro _ ⟨g, rfl⟩
  change g ^ (m * k) ∈ exponentResidual G m
  rw [pow_mul]; exact pow_mem (pow_mem_exponentResidual G m g) k

variable {G}

/-- Any homomorphism $f : G \to^* H$ maps $G^{[n]}$ into $H^{[n]}$. -/
theorem map_exponentResidual_le {H : Type*} [Group H] (f : G →* H) (n : ℕ) :
    (exponentResidual G n).map f ≤ exponentResidual H n := by
  rw [exponentResidual_def, map_sup, sup_le_iff]
  refine ⟨?_, ?_⟩
  · rw [map_commutator_eq]
    exact (commutator_mono le_top le_top).trans (commutator_le_exponentResidual H n)
  · rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; dsimp only
    rw [map_pow]; exact pow_mem_exponentResidual H n (f g)

/-- Surjective homomorphisms $f : G \to^* H$ map $G^{[n]}$ onto $H^{[n]}$. -/
theorem map_exponentResidual_of_surjective {H : Type*} [Group H] {f : G →* H}
    (hf : Function.Surjective f) (n : ℕ) :
    (exponentResidual G n).map f = exponentResidual H n := by
  refine le_antisymm (map_exponentResidual_le f n) (sup_le ?_ ?_)
  · rw [← map_commutator_of_surjective hf]; exact map_mono (commutator_le_exponentResidual G n)
  · rw [closure_le]; rintro _ ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨g ^ n, pow_mem_exponentResidual G n g, map_pow f g n⟩

/-- Subgroup monotonicity: for $H \le G$, $H^{[n]} \le G^{[n]}$ inside $G$. -/
theorem exponentResidual_mono (H : Subgroup G) (n : ℕ) :
    (exponentResidual H n).map H.subtype ≤ exponentResidual G n :=
  map_exponentResidual_le H.subtype n

/-- In a commutative group $A$, $A^{[n]} = \mathrm{range}(\mathrm{powMonoidHom}\, n)$. -/
theorem exponentResidual_eq_range_powMonoidHom {A : Type*} [CommGroup A] (n : ℕ) :
    exponentResidual A n = (powMonoidHom (α := A) n).range := by
  rw [exponentResidual_def, commutator_eq_bot, bot_sup_eq]
  refine le_antisymm ?_ ?_
  · rw [closure_le]; rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact subset_closure ⟨a, rfl⟩

/-- Quotient compatibility: $(G / N)^{[n]}$ is the image of $G^{[n]}$ under
`QuotientGroup.mk' N`. -/
theorem map_mk'_exponentResidual (N : Subgroup G) [N.Normal] (n : ℕ) :
    (exponentResidual G n).map (QuotientGroup.mk' N) = exponentResidual (G ⧸ N) n :=
  map_exponentResidual_of_surjective (QuotientGroup.mk'_surjective N) n

variable (G)

/-- Exponent-GCD invariance: $G^{[n]} = G^{[\gcd(n, \mathrm{exp}(G^{\mathrm{ab}}))]}$. -/
theorem exponentResidual_gcd_exponent_abelianization (n : ℕ) :
    exponentResidual G (n.gcd (Monoid.exponent (Group.Abelianization G))) =
      exponentResidual G n := by
  refine le_antisymm (sup_le (commutator_le_exponentResidual G n) ?_)
    (exponentResidual_antitone_dvd G (Nat.gcd_dvd_left n _))
  rw [closure_le]; rintro _ ⟨g, rfl⟩
  set e := Monoid.exponent (Group.Abelianization G)
  have hbez : (n.gcd e : ℤ) = n * Nat.gcdA n e + e * Nat.gcdB n e := Nat.gcd_eq_gcd_ab n e
  have hge : g ^ e ∈ exponentResidual G n := by
    apply commutator_le_exponentResidual G n
    rw [← Group.Abelianization.of_eq_one_iff, map_pow, Monoid.pow_exponent_eq_one]
  have hz : g ^ (n.gcd e : ℤ) ∈ exponentResidual G n := by
    rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem (pow_mem_exponentResidual G n g) _) (zpow_mem hge _)
  simpa only [SetLike.mem_coe, zpow_natCast] using hz

/-- Exponent-GCD invariance: $G^{[n]} = G^{[\gcd(n, \mathrm{exp}(G))]}$. -/
theorem exponentResidual_gcd_exponent (n : ℕ) :
    exponentResidual G (n.gcd (Monoid.exponent G)) = exponentResidual G n := by
  refine le_antisymm (sup_le (commutator_le_exponentResidual G n) ?_)
    (exponentResidual_antitone_dvd G (Nat.gcd_dvd_left n _))
  rw [closure_le]; rintro _ ⟨g, rfl⟩
  have hbez : (n.gcd (Monoid.exponent G) : ℤ) =
      n * Nat.gcdA n (Monoid.exponent G) +
        (Monoid.exponent G : ℤ) * Nat.gcdB n (Monoid.exponent G) :=
    Nat.gcd_eq_gcd_ab n (Monoid.exponent G)
  have hz : g ^ (n.gcd (Monoid.exponent G) : ℤ) ∈ exponentResidual G n := by
    rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
      Monoid.pow_exponent_eq_one, one_zpow, mul_one]
    exact zpow_mem (pow_mem_exponentResidual G n g) _
  simpa only [SetLike.mem_coe, zpow_natCast] using hz

end ExponentResidual

/-- Abelianization compatibility: $(G^{\mathrm{ab}})^{[n]}$ is the image of $G^{[n]}$. -/
theorem map_abelianization_of_exponentResidual (G : Type*) [Group G] (n : ℕ) :
    (exponentResidual G n).map (Group.Abelianization.of : G →* Group.Abelianization G) =
      exponentResidual (Group.Abelianization G) n :=
  map_exponentResidual_of_surjective (QuotientGroup.mk'_surjective (_root_.commutator G)) n

/-- Preimage of $(G^{\mathrm{ab}})^{[n]}$ under `Abelianization.of` equals $G^{[n]}$. -/
theorem comap_abelianization_of_exponentResidual (G : Type*) [Group G] (n : ℕ) :
    (exponentResidual (Group.Abelianization G)
      n).comap (Group.Abelianization.of : G →* Group.Abelianization G) =
      exponentResidual G n := by
  rw [← map_abelianization_of_exponentResidual G n, comap_map_eq, Group.Abelianization.ker_of,
    sup_of_le_left (commutator_le_exponentResidual G n)]

/-- Canonical isomorphism $(G^{\mathrm{ab}}) / (G^{\mathrm{ab}})^{[n]} \simeq^* G / G^{[n]}$. -/
def _root_.QuotientGroup.quotientAbelianizationExponentResidualMulEquiv (G : Type*) [Group G]
    (n : ℕ) :
    Group.Abelianization G ⧸ exponentResidual (Group.Abelianization G)
      n ≃* G ⧸ exponentResidual G n :=
  (QuotientGroup.quotientMulEquivOfEq (map_abelianization_of_exponentResidual G n).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient (_root_.commutator G) (exponentResidual G n)
      (commutator_le_exponentResidual G n))

/-- Definitional expansion of
`QuotientGroup.quotientAbelianizationExponentResidualMulEquiv`. -/
theorem _root_.QuotientGroup.quotientAbelianizationExponentResidualMulEquiv_def (G : Type*)
    [Group G] (n : ℕ) :
    QuotientGroup.quotientAbelianizationExponentResidualMulEquiv G n =
      (QuotientGroup.quotientMulEquivOfEq (map_abelianization_of_exponentResidual G n).symm).trans
        (QuotientGroup.quotientQuotientEquivQuotient (_root_.commutator G) (exponentResidual G n)
          (commutator_le_exponentResidual G n)) := rfl

@[simp, grind =]
theorem _root_.QuotientGroup.quotientAbelianizationExponentResidualMulEquiv_mk (G : Type*)
    [Group G] (n : ℕ) (g : G) :
    QuotientGroup.quotientAbelianizationExponentResidualMulEquiv G n
      ((Group.Abelianization.of g : Group.Abelianization G) :
        Group.Abelianization G ⧸ Subgroup.exponentResidual (Group.Abelianization G) n) =
      (g : G ⧸ Subgroup.exponentResidual G n) := by
  simp [QuotientGroup.quotientAbelianizationExponentResidualMulEquiv_def]; rfl

@[simp, grind =]
theorem _root_.QuotientGroup.quotientAbelianizationExponentResidualMulEquiv_symm_mk (G : Type*)
    [Group G] (n : ℕ) (g : G) :
    (QuotientGroup.quotientAbelianizationExponentResidualMulEquiv G n).symm
      (g : G ⧸ Subgroup.exponentResidual G n) =
      ((Group.Abelianization.of g : Group.Abelianization G) :
        Group.Abelianization G ⧸ Subgroup.exponentResidual (Group.Abelianization G) n) := by
  rw [MulEquiv.symm_apply_eq]
  exact QuotientGroup.quotientAbelianizationExponentResidualMulEquiv_mk G n g

/-- When `Abelianization G` is finite, $G / G^{[n]}$ is finite. -/
instance instFiniteQuotientExponentResidual (G : Type*) [Group G] [Finite (Group.Abelianization G)]
    (n : ℕ) : Finite (G ⧸ exponentResidual G n) :=
  Finite.of_equiv _ (QuotientGroup.quotientAbelianizationExponentResidualMulEquiv G n).toEquiv

end Subgroup

namespace MulEquiv

@[simp, grind =]
theorem map_exponentResidual {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    (Subgroup.exponentResidual G n).map (e : G →* H) = Subgroup.exponentResidual H n :=
  Subgroup.map_exponentResidual_of_surjective e.surjective n

end MulEquiv

/-! ### 3. Universal property and $n$-torsion homomorphism isomorphisms -/

namespace QuotientGroup

section Universal

variable {G A : Type*} [Group G] [CommGroup A]

/-- Universal lift of $f : G \to^* A$ satisfying $(f(g))^n = 1$ across
$G \twoheadrightarrow G / G^{[n]}$. -/
def exponentResidualLift {n : ℕ} (f : G →* A) (hf : ∀ g : G, (f g) ^ n = 1) :
    G ⧸ Subgroup.exponentResidual G n →* A :=
  lift (Subgroup.exponentResidual G n) f ((Subgroup.exponentResidual_le_ker_iff f).mpr hf)

/-- Definitional expansion of `QuotientGroup.exponentResidualLift`. -/
theorem exponentResidualLift_def {n : ℕ} (f : G →* A) (hf : ∀ g : G, (f g) ^ n = 1) :
    exponentResidualLift f hf =
      lift (Subgroup.exponentResidual G n) f ((Subgroup.exponentResidual_le_ker_iff f).mpr hf) :=
  rfl

@[simp, grind =]
theorem exponentResidualLift_mk {n : ℕ} (f : G →* A) (hf : ∀ g : G, (f g) ^ n = 1) (g : G) :
    exponentResidualLift f hf (g : G ⧸ Subgroup.exponentResidual G n) = f g := rfl

/-- Two homomorphisms out of $G / G^{[n]}$ agree if they agree on all cosets `mk' _ g`. -/
theorem hom_ext_exponentResidual {M : Type*} [Monoid M] {n : ℕ}
    {φ ψ : G ⧸ Subgroup.exponentResidual G n →* M}
    (h : ∀ g : G, φ (mk' (Subgroup.exponentResidual G n) g) =
      ψ (mk' (Subgroup.exponentResidual G n) g)) : φ = ψ :=
  MonoidHom.ext fun q ↦ induction_on q h

end Universal

end QuotientGroup

namespace MonoidHom

section NTorsionHomIsos

variable (G A : Type*) [Group G] [CommGroup A] (n : ℕ)

/-- Canonical group isomorphism $\mathrm{Hom}(G, A)_n \simeq^* \mathrm{Hom}(G, A_n)$. -/
def nTorsionEquivMonoidHomNTorsion :
    ↥(Subgroup.nTorsion (G →* A) n) ≃* (G →* ↥(Subgroup.nTorsion A n)) where
  toFun φ := φ.val.codRestrict (Subgroup.nTorsion A n) fun g ↦ DFunLike.congr_fun φ.property g
  invFun ψ := ⟨(Subgroup.nTorsion A n).subtype.comp ψ,
    MonoidHom.ext fun g ↦ Subgroup.mem_nTorsion_iff.mp (ψ g).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `MonoidHom.nTorsionEquivMonoidHomNTorsion`. -/
theorem nTorsionEquivMonoidHomNTorsion_def (φ : ↥(Subgroup.nTorsion (G →* A) n)) (g : G) :
    ((nTorsionEquivMonoidHomNTorsion G A n φ g : Subgroup.nTorsion A n) : A) = φ.val g := rfl

@[simp, grind =]
theorem coe_nTorsionEquivMonoidHomNTorsion_apply (φ : ↥(Subgroup.nTorsion (G →* A) n)) (g : G) :
    ((nTorsionEquivMonoidHomNTorsion G A n φ g : Subgroup.nTorsion A n) : A) = φ.val g := rfl

@[simp, grind =]
theorem coe_nTorsionEquivMonoidHomNTorsion_symm_apply (ψ : G →* ↥(Subgroup.nTorsion A n))
    (g : G) : ((nTorsionEquivMonoidHomNTorsion G A n).symm ψ : G →* A) g = (ψ g : A) := rfl

/-- Canonical group isomorphism $\mathrm{Hom}(G, A_n) \simeq^* \mathrm{Hom}(G / G^{[n]}, A_n)$. -/
def monoidHomNTorsionEquivQuotient :
    (G →* ↥(Subgroup.nTorsion A n)) ≃*
      (G ⧸ Subgroup.exponentResidual G n →* ↥(Subgroup.nTorsion A n)) where
  toFun ψ := QuotientGroup.exponentResidualLift ψ fun g ↦ Subtype.ext (ψ g).property
  invFun θ := θ.comp (QuotientGroup.mk' (Subgroup.exponentResidual G n))
  left_inv _ := rfl
  right_inv _ := QuotientGroup.hom_ext_exponentResidual fun _ ↦ rfl
  map_mul' _ _ := QuotientGroup.hom_ext_exponentResidual fun _ ↦ rfl

/-- Definitional expansion of `MonoidHom.monoidHomNTorsionEquivQuotient`. -/
theorem monoidHomNTorsionEquivQuotient_def (ψ : G →* ↥(Subgroup.nTorsion A n)) (g : G) :
    monoidHomNTorsionEquivQuotient G A n ψ (QuotientGroup.mk' _ g) = ψ g := rfl

@[simp, grind =]
theorem monoidHomNTorsionEquivQuotient_apply_mk (ψ : G →* ↥(Subgroup.nTorsion A n)) (g : G) :
    monoidHomNTorsionEquivQuotient G A n ψ (g : G ⧸ Subgroup.exponentResidual G n) = ψ g := rfl

@[simp, grind =]
theorem monoidHomNTorsionEquivQuotient_symm_apply
    (θ : G ⧸ Subgroup.exponentResidual G n →* ↥(Subgroup.nTorsion A n)) (g : G) :
    (monoidHomNTorsionEquivQuotient G A n).symm θ g = θ (QuotientGroup.mk' _ g) := rfl

/-- Canonical isomorphism
$\mathrm{Hom}(G / G^{[n]}, A_n) \simeq^* \mathrm{Hom}(G / G^{[n]}, A)$. -/
def quotientNTorsionEquivQuotient :
    (G ⧸ Subgroup.exponentResidual G n →* ↥(Subgroup.nTorsion A n)) ≃*
      (G ⧸ Subgroup.exponentResidual G n →* A) where
  toFun θ := (Subgroup.nTorsion A n).subtype.comp θ
  invFun η := η.codRestrict (Subgroup.nTorsion A n) fun q ↦ by
    rw [Subgroup.mem_nTorsion_iff, ← map_pow, Subgroup.pow_mk_exponentResidual_eq_one, map_one]
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Definitional expansion of `MonoidHom.quotientNTorsionEquivQuotient`. -/
theorem quotientNTorsionEquivQuotient_def
    (θ : G ⧸ Subgroup.exponentResidual G n →* ↥(Subgroup.nTorsion A n))
    (q : G ⧸ Subgroup.exponentResidual G n) :
    quotientNTorsionEquivQuotient G A n θ q = (θ q : A) := rfl

@[simp, grind =]
theorem quotientNTorsionEquivQuotient_apply
    (θ : G ⧸ Subgroup.exponentResidual G n →* ↥(Subgroup.nTorsion A n))
    (q : G ⧸ Subgroup.exponentResidual G n) :
    quotientNTorsionEquivQuotient G A n θ q = (θ q : A) := rfl

@[simp, grind =]
theorem coe_quotientNTorsionEquivQuotient_symm_apply
    (η : G ⧸ Subgroup.exponentResidual G n →* A) (q : G ⧸ Subgroup.exponentResidual G n) :
    ((quotientNTorsionEquivQuotient G A n).symm η q : A) = η q := rfl

/-- Composite canonical isomorphism
$\mathrm{Hom}(G, A)_n \simeq^* \mathrm{Hom}(G / G^{[n]}, A)$. -/
def nTorsionEquivQuotient :
    ↥(Subgroup.nTorsion (G →* A) n) ≃* (G ⧸ Subgroup.exponentResidual G n →* A) :=
  (nTorsionEquivMonoidHomNTorsion G A n).trans
    ((monoidHomNTorsionEquivQuotient G A n).trans (quotientNTorsionEquivQuotient G A n))

/-- Definitional expansion of `MonoidHom.nTorsionEquivQuotient`. -/
theorem nTorsionEquivQuotient_def :
    nTorsionEquivQuotient G A n =
      (nTorsionEquivMonoidHomNTorsion G A n).trans
        ((monoidHomNTorsionEquivQuotient G A n).trans (quotientNTorsionEquivQuotient G A n)) := rfl

@[simp, grind =]
theorem nTorsionEquivQuotient_apply_mk (φ : ↥(Subgroup.nTorsion (G →* A) n)) (g : G) :
    nTorsionEquivQuotient G A n φ (g : G ⧸ Subgroup.exponentResidual G n) = φ.val g := rfl

@[simp, grind =]
theorem coe_nTorsionEquivQuotient_symm_apply (η : G ⧸ Subgroup.exponentResidual G n →* A)
    (g : G) : ((nTorsionEquivQuotient G A n).symm η : G →* A) g = η (QuotientGroup.mk' _ g) := rfl

/-- Composite canonical isomorphism
$\mathrm{Hom}(G, A_n) \simeq^* \mathrm{Hom}(G / G^{[n]}, A)$. -/
def monoidHomNTorsionEquivQuotientTarget :
    (G →* ↥(Subgroup.nTorsion A n)) ≃* (G ⧸ Subgroup.exponentResidual G n →* A) :=
  (monoidHomNTorsionEquivQuotient G A n).trans (quotientNTorsionEquivQuotient G A n)

/-- Definitional expansion of `MonoidHom.monoidHomNTorsionEquivQuotientTarget`. -/
theorem monoidHomNTorsionEquivQuotientTarget_def :
    monoidHomNTorsionEquivQuotientTarget G A n =
      (monoidHomNTorsionEquivQuotient G A n).trans (quotientNTorsionEquivQuotient G A n) := rfl

@[simp, grind =]
theorem monoidHomNTorsionEquivQuotientTarget_apply_mk (ψ : G →* ↥(Subgroup.nTorsion A n))
    (g : G) :
    monoidHomNTorsionEquivQuotientTarget G A n ψ (g : G ⧸ Subgroup.exponentResidual G n) =
      (ψ g : A) :=
  rfl

@[simp, grind =]
theorem coe_monoidHomNTorsionEquivQuotientTarget_symm_apply
    (η : G ⧸ Subgroup.exponentResidual G n →* A) (g : G) :
    ((monoidHomNTorsionEquivQuotientTarget G A n).symm η g : A) = η (QuotientGroup.mk' _ g) := rfl

end NTorsionHomIsos

end MonoidHom

/-! ### 4. Prime-power element orders, coprime residual splitting, and witnesses -/

/-- For a prime $p$ and any $p^k \mid \mathrm{exp}(G)$ in a monoid with nonzero exponent,
there exists an element $g \in G$ of order $p^k$. -/
theorem Nat.Prime.exists_orderOf_eq_pow_of_dvd_exponent {G : Type*} [Monoid G] {p k : ℕ}
    (hp : p.Prime) (hexp : Monoid.exponent G ≠ 0) (hk : p ^ k ∣ Monoid.exponent G) :
    ∃ g : G, orderOf g = p ^ k := by
  have hle : k ≤ (Monoid.exponent G).factorization p := (hp.pow_dvd_iff_le_factorization hexp).mp hk
  obtain ⟨g, hg⟩ := hp.exists_orderOf_eq_pow_factorization_exponent G
  let d := p ^ ((Monoid.exponent G).factorization p - k)
  have hd_ne : d ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨g ^ d, ?_⟩
  rw [orderOf_pow' g hd_ne, hg, Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le _ _)),
    Nat.pow_div (Nat.sub_le _ _) hp.pos, Nat.sub_sub_self hle]

namespace Subgroup

section CoprimeSplitting

/-- Every prime divisor of $[H : H^{[n]}]$ divides $n$. -/
theorem prime_dvd_index_exponentResidual {H : Type*} [Group H] [Finite (Group.Abelianization H)]
    {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ (exponentResidual H n).index) : p ∣ n := by
  classical
  let _ : Fintype (H ⧸ exponentResidual H n) := Fintype.ofFinite _
  have hcard : p ∣ Fintype.card (H ⧸ exponentResidual H n) := by
    simpa only [← Nat.card_eq_fintype_card, Subgroup.index] using hdvd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card p hcard
  have hord : orderOf q ∣ Monoid.exponent (H ⧸ exponentResidual H n) :=
    Monoid.order_dvd_exponent q
  rw [hq] at hord
  exact hord.trans (exponent_quotient_exponentResidual_dvd H n)

/-- The exponent of $H^{[n]} / [H, H]$ divides
$\mathrm{exp}(H^{\mathrm{ab}}) / \gcd(\mathrm{exp}(H^{\mathrm{ab}}), n)$. -/
theorem exponent_exponentResidual_quotient_commutator_dvd (H : Type*) [Group H] (n : ℕ) :
    Monoid.exponent
        (↥(exponentResidual H n) ⧸ (_root_.commutator H).subgroupOf (exponentResidual H n)) ∣
      Monoid.exponent (Group.Abelianization H) / (Monoid.exponent (Group.Abelianization H)).gcd n :=
        by
  set e := Monoid.exponent (Group.Abelianization H)
  set d := e / e.gcd n
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
  refine QuotientGroup.induction_on q fun ⟨x, hx⟩ ↦ ?_
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, Subgroup.coe_pow]
  have hmul : e ∣ n * d := by
    have hed : e = e.gcd n * d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left e n)).symm
    conv_lhs => rw [hed]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right e n) d
  have hxab : Group.Abelianization.of x ∈ exponentResidual (Group.Abelianization H) n := by
    rw [← map_abelianization_of_exponentResidual H n]; exact mem_map_of_mem _ hx
  rw [exponentResidual_eq_range_powMonoidHom] at hxab
  obtain ⟨y, hy⟩ := hxab
  have hxd : Group.Abelianization.of (x ^ d) = 1 := by
    rw [map_pow, ← hy, powMonoidHom_apply, ← pow_mul]
    exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hmul) y
  exact Group.Abelianization.of_eq_one_iff.mp hxd

/-- Every prime divisor of $[H^{[n]} : [H, H]]$ divides
$\mathrm{exp}(H^{\mathrm{ab}}) / \gcd(\mathrm{exp}(H^{\mathrm{ab}}), n)$. -/
theorem prime_dvd_relIndex_commutator_exponentResidual {H : Type*} [Group H]
    [Finite (Group.Abelianization H)] {n p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ (_root_.commutator H).relIndex (exponentResidual H n)) :
    p ∣ Monoid.exponent (Group.Abelianization H)
      / (Monoid.exponent (Group.Abelianization H)).gcd n := by
  classical
  have hfin : Finite (↥(exponentResidual H n) ⧸
      (_root_.commutator H).subgroupOf (exponentResidual H n)) := by
    let ψ : ↥(exponentResidual H n) →* Group.Abelianization H :=
      Group.Abelianization.of.comp (exponentResidual H n).subtype
    have hker : ψ.ker = (_root_.commutator H).subgroupOf (exponentResidual H n) := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Group.Abelianization.of_eq_one_iff, Subgroup.mem_subgroupOf]
    exact Finite.of_equiv _ ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)).symm.toEquiv
  let _ : Fintype (↥(exponentResidual H n) ⧸
      (_root_.commutator H).subgroupOf (exponentResidual H n)) := Fintype.ofFinite _
  have hcard : p ∣ Fintype.card (↥(exponentResidual H n) ⧸
      (_root_.commutator H).subgroupOf (exponentResidual H n)) := by
    simpa only [← Nat.card_eq_fintype_card, Subgroup.relIndex, Subgroup.index] using hdvd
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card p hcard
  have hord : orderOf q ∣ Monoid.exponent (↥(exponentResidual H n) ⧸
      (_root_.commutator H).subgroupOf (exponentResidual H n)) :=
    Monoid.order_dvd_exponent q
  rw [hq] at hord
  exact hord.trans (exponent_exponentResidual_quotient_commutator_dvd H n)

/-- Whenever $n$ is coprime to
$\mathrm{exp}(H^{\mathrm{ab}}) / \gcd(\mathrm{exp}(H^{\mathrm{ab}}), n)$,
the indices $[H : H^{[n]}]$ and $[H^{[n]} : [H, H]]$ are coprime. -/
theorem coprime_index_exponentResidual_relIndex_commutator (H : Type*) [Group H]
    [Finite (Group.Abelianization H)] {n : ℕ}
    (hcop : n.Coprime
      (Monoid.exponent (Group.Abelianization H) / (Monoid.exponent (Group.Abelianization H)).gcd n))
        :
    ((exponentResidual H n).index).Coprime
      ((_root_.commutator H).relIndex (exponentResidual H n)) := by
  refine Nat.coprime_of_dvd fun p hp hpd1 hpd2 ↦ ?_
  have hpn : p ∣ n := prime_dvd_index_exponentResidual hp hpd1
  have hpd : p ∣ Monoid.exponent (Group.Abelianization H)
    / (Monoid.exponent (Group.Abelianization H)).gcd n :=
    prime_dvd_relIndex_commutator_exponentResidual hp hpd2
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn hpd)

/-- For $H \le G$ in a finite group $G$ and $n \mid \mathrm{exp}(G)$ with
$\gcd(n, \mathrm{exp}(G)/n) = 1$, $[H : H^{[n]}]$ and $[H^{[n]} : [H, H]]$ are coprime. -/
theorem coprime_index_exponentResidual_relIndex_commutator_of_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) {n : ℕ} (hn : n ∣ Monoid.exponent G)
    (hcop : n.Coprime (Monoid.exponent G / n)) :
    ((exponentResidual H n).index).Coprime
      ((_root_.commutator H).relIndex (exponentResidual H n)) := by
  refine coprime_index_exponentResidual_relIndex_commutator H ?_
  set e := Monoid.exponent (Group.Abelianization H)
  have he_dvd : e ∣ Monoid.exponent G :=
    (MonoidHom.exponent_dvd (QuotientGroup.mk'_surjective _)).trans
      (Monoid.exponent_submonoid_dvd H.toSubmonoid)
  have he_pos : 0 < e := Monoid.ExponentExists.of_finite.exponent_pos
  have ha_pos : 0 < e.gcd n := Nat.gcd_pos_of_pos_left n he_pos
  refine Nat.coprime_of_dvd fun p hp hpn hped ↦ ?_
  have hp_not_na : ¬ p ∣ n / e.gcd n := fun hdiv ↦
    hp.not_dvd_one ((Nat.coprime_div_gcd_div_gcd ha_pos) ▸ Nat.dvd_gcd hped hdiv)
  have hmul_e : p * e.gcd n ∣ e := by
    obtain ⟨k, hk⟩ := hped; refine ⟨k, ?_⟩
    calc e = e.gcd n * (e / e.gcd n) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left e n)).symm
      _ = e.gcd n * (p * k) := by rw [hk]
      _ = p * e.gcd n * k := by ring
  have hmul_M : p * e.gcd n ∣ (n / e.gcd n * (Monoid.exponent G / n)) * e.gcd n := by
    have hEq : (n / e.gcd n * (Monoid.exponent G / n)) * e.gcd n = Monoid.exponent G := by
      calc (n / e.gcd n * (Monoid.exponent G / n)) * e.gcd n
          = (e.gcd n * (n / e.gcd n)) * (Monoid.exponent G / n) := by ring
        _ = n * (Monoid.exponent G / n) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right e n)]
        _ = Monoid.exponent G := Nat.mul_div_cancel' hn
    rw [hEq]; exact hmul_e.trans he_dvd
  have hpg : p ∣ n / e.gcd n * (Monoid.exponent G / n) :=
    (Nat.mul_dvd_mul_iff_right ha_pos).mp hmul_M
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpn ((hp.dvd_mul.mp hpg).resolve_left hp_not_na))

end CoprimeSplitting

section Witnesses

/-- In `Equiv.Perm (Fin 3)`, the `2`-exponent residual equals `alternatingGroup (Fin 3)`. -/
@[simp]
theorem exponentResidual_two_perm_fin_three :
    exponentResidual (Equiv.Perm (Fin 3)) 2 = alternatingGroup (Fin 3) := by
  rw [← TauCeti.exponent_abelianization_perm_fin_three,
    exponentResidual_exponent_abelianization,
    TauCeti.commutator_perm_fin_three_eq_alternatingGroup]

/-- In `Equiv.Perm (Fin 3)`, the `3`-exponent residual is `⊤` even though `3 ∣ exp(S₃) = 6`. -/
@[simp]
theorem exponentResidual_three_perm_fin_three :
    exponentResidual (Equiv.Perm (Fin 3)) 3 = ⊤ := by
  rw [← exponentResidual_gcd_exponent_abelianization,
    TauCeti.exponent_abelianization_perm_fin_three]
  norm_num

/-- In `Equiv.Perm (Fin 3)`,
`stabilizer (0 : Fin 3) ⊔ exponentResidual (Equiv.Perm (Fin 3)) 2 = ⊤`. -/
theorem sup_stabilizer_exponentResidual_two_perm_fin_three :
    MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ⊔
      exponentResidual (Equiv.Perm (Fin 3)) 2 = ⊤ := by
  rw [exponentResidual_two_perm_fin_three, eq_top_iff']
  intro σ
  have hmem : Equiv.swap (1 : Fin 3) 2 ∈ MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) :=
    (TauCeti.mem_stabilizer_perm_fin_three_iff (0 : Fin 3) _).mpr (Or.inr (by decide))
  have hfin : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]; decide
  have h01 : Equiv.swap (0 : Fin 3) 1 = finRotate 3 * Equiv.swap 1 2 := by decide
  have h02 : Equiv.swap (0 : Fin 3) 2 = (finRotate 3)⁻¹ * Equiv.swap 1 2 := by decide
  rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_mem _
  · rw [h01]; exact mul_mem (mem_sup_right hfin) (mem_sup_left hmem)
  · exact mem_sup_left hmem
  · rw [h02]; exact mul_mem (mem_sup_right (inv_mem hfin)) (mem_sup_left hmem)
  · exact mem_sup_right hfin
  · exact mem_sup_right (inv_mem hfin)

/-- Positive witness on `Multiplicative (ZMod 12)` at `n = 4`: `⊥ < G^{[4]} < ⊤`, with coprime
indices `[G : G^{[4]}] = 4` and `[G^{[4]} : ⊥] = 3`. -/
theorem multiplicative_zmod_twelve_exponentResidual_four_witness :
    ⊥ < exponentResidual (Multiplicative (ZMod 12)) 4 ∧
      exponentResidual (Multiplicative (ZMod 12)) 4 < ⊤ ∧
      (exponentResidual (Multiplicative (ZMod 12)) 4).index = 4 ∧
      (_root_.commutator (Multiplicative (ZMod 12))).relIndex
        (exponentResidual (Multiplicative (ZMod 12)) 4) = 3 := by
  let G := Multiplicative (ZMod 12)
  have hres : exponentResidual G 4 = (powMonoidHom (α := G) 4).range :=
    exponentResidual_eq_range_powMonoidHom 4
  have hbot : ⊥ < exponentResidual G 4 := by
    rw [bot_lt_iff_ne_bot, ne_eq, eq_bot_iff, hres]
    intro hle
    have h4 : Multiplicative.ofAdd (4 : ZMod 12) ∈ (powMonoidHom (α := G) 4).range :=
      ⟨Multiplicative.ofAdd 1, rfl⟩
    have h1 := mem_bot.mp (hle h4)
    revert h1; decide
  have htop : exponentResidual G 4 < ⊤ := by
    rw [lt_top_iff_ne_top, ne_eq, eq_top_iff, hres]
    intro hle
    have hmem : Multiplicative.ofAdd (1 : ZMod 12) ∈ (powMonoidHom (α := G) 4).range :=
      hle trivial
    rcases hmem with ⟨x, hx⟩
    rw [powMonoidHom_apply] at hx
    have hx' := congrArg Multiplicative.toAdd hx
    rw [toAdd_pow, toAdd_ofAdd] at hx'
    revert x hx'; decide
  have hcard : Nat.card G = 12 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hidx : (exponentResidual G 4).index = 4 := by
    rw [hres, IsCyclic.index_powMonoidHom_range, hcard]; norm_num
  have hrel : (_root_.commutator G).relIndex (exponentResidual G 4) = 3 := by
    rw [commutator_eq_bot, relIndex_bot_left, hres, IsCyclic.card_powMonoidHom_range, hcard]
    norm_num
  exact ⟨hbot, htop, hidx, hrel⟩

/-- Sharpness witness for coprimality on `Multiplicative (ZMod 4)` at `n = 2`: when `n = 2` is not
coprime to `exp(G) / 2 = 2`, `[G : G^{[2]}] = 2` and `[G^{[2]} : ⊥] = 2` are not coprime. -/
theorem multiplicative_zmod_four_not_coprime_exponentResidual_two :
    ¬ ((exponentResidual (Multiplicative (ZMod 4)) 2).index).Coprime
      ((_root_.commutator (Multiplicative (ZMod 4))).relIndex
        (exponentResidual (Multiplicative (ZMod 4)) 2)) := by
  let G := Multiplicative (ZMod 4)
  have hres : exponentResidual G 2 = (powMonoidHom (α := G) 2).range :=
    exponentResidual_eq_range_powMonoidHom 2
  have hcard : Nat.card G = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hres, IsCyclic.index_powMonoidHom_range, commutator_eq_bot, relIndex_bot_left,
    IsCyclic.card_powMonoidHom_range, hcard]
  decide

/-- Sharpness witness at `n = 0` over `ℚ`: `nTorsion ℚˣ 0 = ⊤` is infinite (and non-cyclic). -/
theorem infinite_nTorsion_rat_units_zero : Infinite ↥(nTorsion ℚˣ 0) := by
  let f : ℕ → ↥(nTorsion ℚˣ 0) := fun k ↦ ⟨(Units.mk0 (2 : ℚ) two_ne_zero) ^ k, by simp⟩
  refine Infinite.of_injective f fun a b hab ↦ ?_
  have hval : ((2 : ℚ) ^ a) = (2 : ℚ) ^ b := by
    simpa [f, Subtype.ext_iff, Units.ext_iff] using hab
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective hval

end Witnesses

end Subgroup
