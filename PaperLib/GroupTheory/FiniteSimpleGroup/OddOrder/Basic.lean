module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder

import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Feit–Thompson Property, Small Odd Solvability, Minimal Simple Groups, and $N$-Groups

Under standard Lean axioms, structural foundations for
`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`:

1. **Definitions and isomorphism invariance** (`Group.FeitThompsonOddOrderStatement`,
   `Group.IsMinimalSimple`, `Group.IsNGroup`): odd-order solvability in `Type u`, minimal simple
   groups, and $N$-groups.
2. **Unconditional solvability of prime-product and small odd orders**: solvability of orders
   $p^k$, $p q$, and $p^2 q$ for primes $p, q$, hence of all odd orders $|G| < 60$, with sharpness
   witnessed by $|A_5| = 60$.
3. **Minimal simple subquotients, local $N$-group characterization, and $A_5$**: minimal simple
   subquotients of finite non-solvable groups, the local $p$-subgroup criterion for $N$-groups,
   minimal simplicity of $A_5$, and negative witnesses $\mathrm{Sym}(5)$ and
   $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$.

## Main declarations

- `Group.FeitThompsonOddOrderStatement`, `Group.IsMinimalSimple`, `Group.IsNGroup`: odd-order
  property, minimal simple groups, and $N$-groups with `_def`/`_iff` characterizations and
  `MulEquiv` transport.
- `Group.isSolvable_of_natCard_eq_prime_pow`, `Group.isSolvable_of_natCard_eq_prime_mul_prime`,
  `Group.isSolvable_of_natCard_eq_prime_sq_mul_prime`, `Group.isSolvable_of_odd_natCard_lt_sixty`,
  `alternatingGroup.natCard_eq_sixty_and_not_isSolvable_fin_five`: unconditional solvability for
  prime-product and $< 60$ odd orders, and sharpness at $A_5$.
- `Group.exists_isMinimalSimple_subquotient_of_not_isSolvable`,
  `Group.isNGroup_iff_forall_prime_isPGroup`, `Group.IsMinimalSimple.instIsNGroup`,
  `Group.instIsMinimalSimpleAlternatingGroupFinFive`: minimal simple subquotient reduction, local
  $N$-group criterion, and minimal simplicity of $A_5$.

## References

* Gonthier et al. (2013), A Machine-Checked Proof of the Odd Order Theorem, ITP 2013
  (Coq/MathComp) — landmark prior mechanization of the Feit-Thompson theorem and its finite
  group theory foundations.
* Feit, W. & Thompson, J. G. (1963), Solvability of groups of odd order, Pacific J. Math. 13(3),
  775-1029 — classical theorem formalized as Group.FeitThompsonOddOrderStatement (annotation
  metadata currently blank)
* Thompson, J. G. (1968), Nonsolvable finite groups all of whose local subgroups are solvable,
  Bull. Amer. Math. Soc. 74, 383-437 — classical definition of N-groups (Group.IsNGroup) and
  minimal simple groups.
* Prior mechanization — Coq/MathComp: Gonthier et al. (2013), A Machine-Checked Proof of the Odd
  Order Theorem (ITP 2013 / math-comp/odd-order)
* Misha Gavrilovich, *Formulating basic notions of finite group theory via the lifting
  property*, arXiv:1906.01636 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement Pointwise IsMulCommutative

universe u

/-! ### 1. Feit–Thompson property, minimal simple groups, and $N$-groups -/

section Defs

/-- The *Feit–Thompson odd-order solvability property* in group universe `Type u`: every finite
group in `Type u` of odd cardinality is solvable. -/
def Group.FeitThompsonOddOrderStatement : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G

/-- Definitional equality unfolding `Group.FeitThompsonOddOrderStatement`. -/
theorem Group.feitThompsonOddOrderStatement_def :
    Group.FeitThompsonOddOrderStatement.{u} =
      ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G := rfl

/-- Characterization of `Group.FeitThompsonOddOrderStatement` as solvability of every finite
odd-order group in `Type u`. -/
@[grind =]
theorem Group.feitThompsonOddOrderStatement_iff :
    Group.FeitThompsonOddOrderStatement.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G := Iff.rfl

/-- Reformulation of `Group.FeitThompsonOddOrderStatement` via non-divisibility $2 \nmid |G|$. -/
theorem Group.feitThompsonOddOrderStatement_iff_not_two_dvd :
    Group.FeitThompsonOddOrderStatement.{u} ↔
      ∀ (G : Type u) [Group G] [Finite G], ¬ 2 ∣ Nat.card G → Group.IsSolvable G := by
  rw [Group.feitThompsonOddOrderStatement_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    imp_congr_left (Nat.not_even_iff_odd.symm.trans (not_congr even_iff_two_dvd))

/-- A group $G$ is a *minimal simple group* if $G$ is a finite nonabelian simple group and every
proper subgroup $H < \top$ of $G$ is solvable. -/
class Group.IsMinimalSimple (G : Type*) [Group G] : Prop
    extends Group.IsNonabelianSimple G where
  /-- Every minimal simple group is finite. -/
  finite : Finite G
  /-- Every proper subgroup of a minimal simple group is solvable. -/
  isSolvable_of_lt_top : ∀ ⦃H : Subgroup G⦄, H < ⊤ → Group.IsSolvable ↥H

attribute [instance] Group.IsMinimalSimple.finite

/-- Characterization of `Group.IsMinimalSimple G` in terms of finiteness, nonabelian simplicity,
and solvability of all proper subgroups. -/
@[grind =]
theorem Group.isMinimalSimple_iff {G : Type*} [Group G] :
    Group.IsMinimalSimple G ↔
      Finite G ∧ Group.IsNonabelianSimple G ∧ ∀ ⦃H : Subgroup G⦄, H < ⊤ → Group.IsSolvable ↥H :=
  ⟨fun h ↦ ⟨h.finite, h.toIsNonabelianSimple, h.isSolvable_of_lt_top⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ @Group.IsMinimalSimple.mk _ _ h₂ h₁ h₃⟩

/-- Group isomorphisms preserve `Group.IsMinimalSimple`. -/
theorem Group.IsMinimalSimple.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [h : Group.IsMinimalSimple G₁] (e : G₁ ≃* G₂) : Group.IsMinimalSimple G₂ := by
  have : Group.IsNonabelianSimple G₂ := Group.IsNonabelianSimple.of_mulEquiv e
  refine ⟨Finite.of_equiv G₁ e.toEquiv, fun H hH ↦ ?_⟩
  have hlt : H.map e.symm.toMonoidHom < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hH.ne <| by
    calc H = (H.map e.symm.toMonoidHom).map e.toMonoidHom := by simp [Subgroup.map_map]
      _ = (⊤ : Subgroup G₁).map e.toMonoidHom := by rw [htop]
      _ = ⊤ := Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  exact (e.symm.subgroupMap H).isSolvable_congr.mpr (h.isSolvable_of_lt_top hlt)

/-- Two isomorphic groups are simultaneously minimal simple groups. -/
theorem MulEquiv.isMinimalSimple_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsMinimalSimple G₁ ↔ Group.IsMinimalSimple G₂ :=
  ⟨fun h ↦ @Group.IsMinimalSimple.of_mulEquiv _ _ _ _ h e,
   fun h ↦ @Group.IsMinimalSimple.of_mulEquiv _ _ _ _ h e.symm⟩

/-- A group $G$ is an *$N$-group* (in the sense of J. G. Thompson) if $G$ is finite and for every
nontrivial solvable subgroup $S \le G$ ($S \ne \bot$), its normalizer $N_G(S)$ is solvable. -/
class Group.IsNGroup (G : Type*) [Group G] : Prop where
  /-- Every $N$-group is finite. -/
  finite : Finite G
  /-- In an $N$-group, the normalizer of every nontrivial solvable subgroup is solvable. -/
  isSolvable_normalizer :
    ∀ ⦃S : Subgroup G⦄, S ≠ ⊥ → Group.IsSolvable ↥S →
      Group.IsSolvable ↥(Subgroup.normalizer (S : Set G))

attribute [instance] Group.IsNGroup.finite

/-- Characterization of `Group.IsNGroup G` in terms of finiteness and solvability of normalizers
of nontrivial solvable subgroups. -/
@[grind =]
theorem Group.isNGroup_iff {G : Type*} [Group G] :
    Group.IsNGroup G ↔
      Finite G ∧ ∀ ⦃S : Subgroup G⦄, S ≠ ⊥ → Group.IsSolvable ↥S →
        Group.IsSolvable ↥(Subgroup.normalizer (S : Set G)) :=
  ⟨fun h ↦ ⟨h.finite, h.isSolvable_normalizer⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

private lemma map_normalizer_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (S : Subgroup G₁) :
    (Subgroup.normalizer (S : Set G₁)).map e.toMonoidHom =
      Subgroup.normalizer ((S.map e.toMonoidHom : Subgroup G₂) : Set G₂) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Subgroup.mem_normalizer_iff]
  refine ⟨fun hx z ↦ ?_, fun hx w ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := e.surjective z
    simpa only [← map_inv, ← map_mul, SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx w
  · simpa only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, ← map_inv, ← map_mul,
      EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using hx (e w)

/-- Group isomorphisms preserve `Group.IsNGroup`. -/
theorem Group.IsNGroup.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] [h : Group.IsNGroup G₁]
    (e : G₁ ≃* G₂) : Group.IsNGroup G₂ := by
  refine ⟨Finite.of_equiv G₁ e.toEquiv, fun S hSne hSsolv ↦ ?_⟩
  let S₁ : Subgroup G₁ := S.map e.symm.toMonoidHom
  have hS₁_ne : S₁ ≠ ⊥ := fun hbot ↦ hSne <| by
    calc S = S₁.map e.toMonoidHom := by simp [S₁, Subgroup.map_map]
      _ = ⊥ := by rw [hbot, Subgroup.map_bot]
  have hS₁_solv : Group.IsSolvable ↥S₁ := (e.symm.subgroupMap S).isSolvable_congr.mp hSsolv
  have hnorm_solv : Group.IsSolvable ↥(Subgroup.normalizer (S₁ : Set G₁)) :=
    h.isSolvable_normalizer hS₁_ne hS₁_solv
  have hmap_eq : (Subgroup.normalizer (S₁ : Set G₁)).map e.toMonoidHom =
      Subgroup.normalizer (S : Set G₂) := by
    rw [map_normalizer_mulEquiv e S₁]
    congr 2
    ext y
    simp [S₁, Subgroup.mem_map]
  exact ((e.subgroupMap (Subgroup.normalizer (S₁ : Set G₁))).trans
    (MulEquiv.subgroupCongr hmap_eq)).isSolvable_congr.mp hnorm_solv

/-- Two isomorphic groups are simultaneously $N$-groups. -/
theorem MulEquiv.isNGroup_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsNGroup G₁ ↔ Group.IsNGroup G₂ :=
  ⟨fun h ↦ @Group.IsNGroup.of_mulEquiv _ _ _ _ h e,
   fun h ↦ @Group.IsNGroup.of_mulEquiv _ _ _ _ h e.symm⟩

/-- Every finite solvable group is an $N$-group. -/
theorem Group.IsNGroup.of_isSolvable (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] :
    Group.IsNGroup G :=
  ⟨inferInstance, fun _ _ _ ↦ inferInstance⟩

end Defs

/-! ### 2. Unconditional solvability of prime-product and small odd orders -/

section SmallOddSolvable

section PrimeProduct

variable {G : Type*} [Group G] [Finite G]

/-- Every finite group of prime-power cardinality $|G| = p^k$ is solvable. -/
theorem Group.isSolvable_of_natCard_eq_prime_pow {p k : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ k) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
  infer_instance

private lemma isSolvable_of_sylow_card_eq_one {r s m : ℕ} [Fact r.Prime] (hs : s.Prime)
    (P : Sylow r G) (hsub : Nat.card (Sylow r G) = 1) (hidx : (P : Subgroup G).index = s ^ m) :
    Group.IsSolvable G := by
  have : Subsingleton (Sylow r G) := (Nat.card_eq_one_iff_unique.mp hsub).1
  have : (P : Subgroup G).Normal := P.normal_of_subsingleton
  have hP_solv : Group.IsSolvable ↥(P : Subgroup G) := by
    have := P.isPGroup.isNilpotent; infer_instance
  have hQ_solv : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
    Group.isSolvable_of_natCard_eq_prime_pow hs ((P : Subgroup G).index_eq_card.symm.trans hidx)
  exact (Group.isSolvable_iff_subgroup_quotient (P : Subgroup G)).mpr ⟨hP_solv, hQ_solv⟩

private lemma sylow_index_of_natCard_eq_pow_mul_pow {r s a b : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r ≠ s) [Fact r.Prime] (P : Sylow r G) (hcard : Nat.card G = r ^ a * s ^ b) :
    (P : Subgroup G).index = s ^ b := by
  have hfact : (Nat.card G).factorization r = a := by
    rw [hcard, Nat.factorization_mul (pow_ne_zero a hr.ne_zero) (pow_ne_zero b hs.ne_zero),
      add_apply, hr.factorization_pow, Finsupp.single_eq_same,
      hs.factorization_pow, Finsupp.single_eq_of_ne hrs, add_zero]
  have hPcard : Nat.card ↥(P : Subgroup G) = r ^ a := by
    simpa [hfact] using P.card_eq_multiplicity
  have hmul : r ^ a * (P : Subgroup G).index = r ^ a * s ^ b := by
    calc r ^ a * (P : Subgroup G).index = Nat.card ↥(P : Subgroup G) * (P : Subgroup G).index := by
          rw [hPcard]
      _ = Nat.card G := (P : Subgroup G).card_mul_index
      _ = r ^ a * s ^ b := hcard
  exact mul_left_cancel₀ (pow_ne_zero a hr.ne_zero) hmul

private lemma isSolvable_of_prime_lt_prime_natCard_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : q < p) (hcard : Nat.card G = p * q) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hidx : (P : Subgroup G).index = q ^ 1 :=
    sylow_index_of_natCard_eq_pow_mul_pow hp hq hlt.ne' P (a := 1) (b := 1) (by simpa using hcard)
  have hdvd : Nat.card (Sylow p G) ∣ q := by simpa [hidx] using P.card_dvd_index
  have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq_eq
  · exact isSolvable_of_sylow_card_eq_one hq P h1 hidx
  · exfalso
    rw [hq_eq] at hmod
    have hp_dvd : p ∣ q - 1 := (Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm
    have hp_le : p ≤ q - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hp_dvd
    omega

/-- Every finite group whose cardinality is a product $|G| = p q$ of two primes $p, q$ is
solvable. -/
theorem Group.isSolvable_of_natCard_eq_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p * q) : Group.IsSolvable G := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact isSolvable_of_prime_lt_prime_natCard_eq hq hp hlt (by rw [mul_comm]; exact hcard)
  · exact Group.isSolvable_of_natCard_eq_prime_pow hp (by rw [sq]; exact hcard)
  · exact isSolvable_of_prime_lt_prime_natCard_eq hp hq hgt hcard

/-- Every finite group of cardinality $|G| = p^2 q$ for distinct primes $p \ne q$ satisfying
$q \nmid p^2 - 1$ or $p \nmid q - 1$ has a unique (hence normal) Sylow subgroup and is solvable. -/
theorem Group.isSolvable_of_natCard_eq_prime_sq_mul_prime_of_not_dvd {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hndvd : ¬ q ∣ p ^ 2 - 1 ∨ ¬ p ∣ q - 1)
    (hcard : Nat.card G = p ^ 2 * q) : Group.IsSolvable G := by
  rcases hndvd with hq_ndvd | hp_ndvd
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
    have hidx : (Q : Subgroup G).index = p ^ 2 :=
      sylow_index_of_natCard_eq_pow_mul_pow hq hp hpq.symm Q
        (by rw [mul_comm, pow_one]; exact hcard)
    have hdvd : Nat.card (Sylow q G) ∣ p ^ 2 := hidx ▸ Q.card_dvd_index
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hmod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
    interval_cases j
    · exact isSolvable_of_sylow_card_eq_one hp Q (by simpa using hj_eq) hidx
    · exfalso
      rw [hj_eq, pow_one] at hmod
      have hq_dvd_sub : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
      have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      have hsub_dvd : p - 1 ∣ p ^ 2 - 1 := ⟨p + 1, by zify [hp.one_lt.le, hp2_ge]; ring⟩
      exact hq_ndvd (hq_dvd_sub.trans hsub_dvd)
    · exfalso
      rw [hj_eq] at hmod
      have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      exact hq_ndvd ((Nat.modEq_iff_dvd' hp2_ge).mp hmod.symm)
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hidx : (P : Subgroup G).index = q ^ 1 :=
      sylow_index_of_natCard_eq_pow_mul_pow hp hq hpq P (a := 2) (b := 1)
        (by rw [pow_one]; exact hcard)
    have hdvd : Nat.card (Sylow p G) ∣ q := by simpa [hidx] using P.card_dvd_index
    have hmod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq_eq
    · exact isSolvable_of_sylow_card_eq_one hq P h1 hidx
    · exfalso
      rw [hq_eq] at hmod
      exact hp_ndvd ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm)

private lemma isSolvable_of_natCard_eq_twelve (hcard : Nat.card G = 12) : Group.IsSolvable G := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hidx : (P : Subgroup G).index = 3 := by
    simpa using sylow_index_of_natCard_eq_pow_mul_pow Nat.prime_two Nat.prime_three (by decide) P
      (a := 2) (b := 1) (by simpa using hcard)
  let φ : G →* Equiv.Perm (G ⧸ (P : Subgroup G)) := MulAction.toPermHom G (G ⧸ (P : Subgroup G))
  have hker : φ.ker ≤ (P : Subgroup G).subtype.range := by
    rw [Subgroup.range_subtype, ← Subgroup.normalCore_eq_ker]
    exact (P : Subgroup G).normalCore_le
  have : Group.IsSolvable ↥(P : Subgroup G) := by have := P.isPGroup.isNilpotent; infer_instance
  have hperm_card : Nat.card (Equiv.Perm (G ⧸ (P : Subgroup G))) = 2 * 3 := by
    let _ := Fintype.ofFinite (G ⧸ (P : Subgroup G))
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← (P : Subgroup G).index_eq_card, hidx]
    decide
  have : Group.IsSolvable (Equiv.Perm (G ⧸ (P : Subgroup G))) :=
    Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three hperm_card
  exact Group.isSolvable_of_ker_le_range (P : Subgroup G).subtype φ hker

/-- Every finite group of cardinality $|G| = p^2 q$ for primes $p, q$ is solvable. -/
theorem Group.isSolvable_of_natCard_eq_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p ^ 2 * q) : Group.IsSolvable G := by
  by_cases hpq : p = q
  · subst hpq
    exact Group.isSolvable_of_natCard_eq_prime_pow hp (k := 3) (by rw [hcard]; ring)
  · by_cases hndvd : ¬ q ∣ p ^ 2 - 1 ∨ ¬ p ∣ q - 1
    · exact Group.isSolvable_of_natCard_eq_prime_sq_mul_prime_of_not_dvd hp hq hpq hndvd hcard
    · push Not at hndvd
      obtain ⟨hq_dvd, hp_dvd⟩ := hndvd
      have hp_le_sub := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) hp_dvd
      have hp2_ge : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by zify [hp.one_lt.le, hp2_ge]; ring
      have hq_not_sub : ¬ q ∣ p - 1 := fun hd ↦ by
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd; omega
      have hq_add : q ∣ p + 1 := (hq.dvd_mul.mp (hfac ▸ hq_dvd)).resolve_left hq_not_sub
      have hq_le : q ≤ p + 1 := Nat.le_of_dvd (by omega) hq_add
      rcases hp.eq_two_or_odd with rfl | hp_odd
      · obtain rfl : q = 3 := by omega
        exact isSolvable_of_natCard_eq_twelve hcard
      · have h2q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ⟨(p + 1) / 2, by omega⟩
        have := hp.two_le; omega

private lemma odd_lt_sixty_cases {n : ℕ} (hpos : 0 < n) (hndvd : ¬ 2 ∣ n) (hlt : n < 60) :
    (∃ p k : ℕ, p.Prime ∧ n = p ^ k) ∨
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∨ n = 3 ^ 2 * 5 := by
  by_cases hn1 : n = 1
  · exact Or.inl ⟨3, 0, Nat.prime_three, hn1⟩
  by_cases hnp : n.Prime
  · exact Or.inl ⟨n, 1, hnp, (pow_one n).symm⟩
  interval_cases n <;> first
    | exact False.elim (hndvd (by decide))
    | exact False.elim (hn1 rfl)
    | exact False.elim (hnp (by decide))
    | exact Or.inl ⟨3, 2, Nat.prime_three, rfl⟩
    | exact Or.inl ⟨5, 2, Nat.prime_five, rfl⟩
    | exact Or.inl ⟨3, 3, Nat.prime_three, rfl⟩
    | exact Or.inl ⟨7, 2, by decide, rfl⟩
    | exact Or.inr (Or.inl ⟨3, 5, Nat.prime_three, Nat.prime_five, rfl⟩)
    | exact Or.inr (Or.inl ⟨3, 7, Nat.prime_three, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨3, 11, Nat.prime_three, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨5, 7, Nat.prime_five, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨3, 13, Nat.prime_three, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨3, 17, Nat.prime_three, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨5, 11, Nat.prime_five, by decide, rfl⟩)
    | exact Or.inr (Or.inl ⟨3, 19, Nat.prime_three, by decide, rfl⟩)
    | exact Or.inr (Or.inr rfl)

/-- Unconditionally, every finite group $G$ with $2 \nmid |G|$ and $|G| < 60$ is solvable. -/
theorem Group.isSolvable_of_not_two_dvd_natCard_lt_sixty (hndvd : ¬ 2 ∣ Nat.card G)
    (hlt : Nat.card G < 60) : Group.IsSolvable G := by
  rcases odd_lt_sixty_cases Nat.card_pos hndvd hlt with ⟨p, k, hp, hpk⟩ | ⟨p, q, hp, hq, hpq⟩ | h45
  · exact Group.isSolvable_of_natCard_eq_prime_pow hp hpk
  · exact Group.isSolvable_of_natCard_eq_prime_mul_prime hp hq hpq
  · exact Group.isSolvable_of_natCard_eq_prime_sq_mul_prime_of_not_dvd Nat.prime_three
      Nat.prime_five (by decide) (Or.inl (by decide)) h45

/-- Unconditionally, every finite group $G$ of odd cardinality $|G| < 60$ is solvable. -/
theorem Group.isSolvable_of_odd_natCard_lt_sixty (hodd : Odd (Nat.card G))
    (hlt : Nat.card G < 60) : Group.IsSolvable G :=
  Group.isSolvable_of_not_two_dvd_natCard_lt_sixty
    (fun hdvd ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)) hlt

end PrimeProduct

/-- The alternating group $A_5$ has cardinality $60$. -/
theorem alternatingGroup.natCard_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [nat_card_alternatingGroup]
  simp [Nat.factorial]

/-- Sharpness of the bound $60$ among general group orders: $|A_5| = 60$ and $A_5$ is not
solvable. -/
theorem alternatingGroup.natCard_eq_sixty_and_not_isSolvable_fin_five :
    Nat.card (alternatingGroup (Fin 5)) = 60 ∧ ¬ Group.IsSolvable (alternatingGroup (Fin 5)) :=
  ⟨alternatingGroup.natCard_fin_five, alternatingGroup.not_isSolvable_fin_five⟩

end SmallOddSolvable

/-! ### 3. Minimal simple subquotients, local $N$-group characterization, and $A_5$ -/

section MinimalSimpleAndNGroup

/-- **Minimal simple subquotient reduction**: every finite non-solvable group $G$ admits subgroups
$K \triangleleft H \le G$ (`K.IsCompositionStep H`) whose subquotient $H / K$ is a minimal simple
group. -/
theorem Group.exists_isMinimalSimple_subquotient_of_not_isSolvable {G : Type*} [Group G] [Finite G]
    (hnsolv : ¬ Group.IsSolvable G) :
    ∃ (K H : Subgroup G) (hKH : K.IsCompositionStep H),
      have := hKH.normal
      Group.IsMinimalSimple (↥H ⧸ K.subgroupOf H) := by
  have htop_mem : (⊤ : Subgroup G) ∈ {M : Subgroup G | ¬ Group.IsSolvable ↥M} :=
    fun hsolv ↦ hnsolv (Subgroup.topEquiv.isSolvable_congr.mp hsolv)
  obtain ⟨H, hH_nsolv, hH_min⟩ :=
    (wellFounded_lt (α := Subgroup G)).has_min {M : Subgroup G | ¬ Group.IsSolvable ↥M}
      ⟨⊤, htop_mem⟩
  have hproper_solv : ∀ ⦃L : Subgroup ↥H⦄, L < ⊤ → Group.IsSolvable ↥L := by
    intro L hL
    have hmap_lt : L.map H.subtype < H := lt_of_le_of_ne (Subgroup.map_subtype_le L) fun heq ↦
      hL.ne <| Subgroup.ext fun x ↦ ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ by
        have hx_mem : (x : G) ∈ L.map H.subtype := by rw [heq]; exact x.property
        obtain ⟨y, hyL, hyx⟩ := Subgroup.mem_map.mp hx_mem
        have hy_eq : y = x := H.subtype_injective hyx
        exact hy_eq ▸ hyL⟩
    have hmap_solv : Group.IsSolvable ↥(L.map H.subtype) := by
      by_contra hns
      exact hH_min (L.map H.subtype) hns hmap_lt
    exact (L.equivMapOfInjective H.subtype H.subtype_injective).isSolvable_congr.mpr hmap_solv
  have : Nontrivial ↥H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hH_nsolv inferInstance
  obtain ⟨N, ⟨hN_norm, hN_lt⟩, hN_max⟩ :=
    (wellFounded_gt (α := Subgroup ↥H)).has_min
      {N : Subgroup ↥H | N.Normal ∧ N < ⊤} ⟨⊥, inferInstance, bot_lt_top⟩
  let K : Subgroup G := N.map H.subtype
  have hK_sub : K.subgroupOf H = N :=
    Subgroup.ext fun x ↦
      ⟨fun ⟨y, hyN, hyx⟩ ↦ H.subtype_injective hyx ▸ hyN, fun hxN ↦ ⟨x, hxN, rfl⟩⟩
  have hKH_norm : K.IsNormalStep H := ⟨Subgroup.map_subtype_le N, hK_sub.symm ▸ hN_norm⟩
  have hKH : K.IsCompositionStep H := Subgroup.isCompositionStep_iff_maximal_normal.mpr
    ⟨lt_of_le_of_ne hKH_norm.le fun hKH_eq ↦ hN_lt.ne <| by
        rw [← hK_sub, hKH_eq, Subgroup.subgroupOf_self],
     hKH_norm, fun L hLH hKL ↦ by
      by_contra hL_ne
      have hNL : N < L.subgroupOf H := lt_of_le_of_ne (hK_sub ▸ Subgroup.subgroupOf_mono H hKL.le)
        fun hNL_eq ↦ hKL.ne <| le_antisymm hKL.le fun x hxL ↦ by
          have hxN : (⟨x, hLH.le hxL⟩ : ↥H) ∈ N := hNL_eq ▸ Subgroup.mem_subgroupOf.mpr hxL
          exact Subgroup.mem_map_of_mem H.subtype hxN
      have hLtop_ne : L.subgroupOf H ≠ ⊤ := fun htop ↦ hL_ne <| le_antisymm hLH.le fun x hxH ↦
        Subgroup.mem_subgroupOf.mp (htop ▸ Subgroup.mem_top (⟨x, hxH⟩ : ↥H))
      exact hN_max (L.subgroupOf H) ⟨hLH.normal_subgroupOf, lt_of_le_of_ne le_top hLtop_ne⟩ hNL⟩
  refine ⟨K, H, hKH, ?_⟩
  have := hKH.normal
  have := hKH.isSimpleGroup_quotient
  have hQ_ncomm : ¬ IsMulCommutative (↥H ⧸ K.subgroupOf H) := fun hcomm ↦ by
    have hK_solv : Group.IsSolvable ↥(K.subgroupOf H) := hproper_solv (hK_sub ▸ hN_lt)
    have hQ_solv : Group.IsSolvable (↥H ⧸ K.subgroupOf H) := inferInstance
    exact hH_nsolv
      ((Group.isSolvable_iff_subgroup_quotient (K.subgroupOf H)).mpr ⟨hK_solv, hQ_solv⟩)
  have : Group.IsNonabelianSimple (↥H ⧸ K.subgroupOf H) := ⟨hQ_ncomm⟩
  refine ⟨inferInstance, fun Q hQ ↦ ?_⟩
  let π := QuotientGroup.mk' (K.subgroupOf H)
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  let M : Subgroup ↥H := Q.comap π
  have hM_lt : M < ⊤ := lt_of_le_of_ne le_top fun hM_top ↦ hQ.ne <| by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ Q]
    change M.map π = ⊤
    rw [hM_top]
    exact Subgroup.map_top_of_surjective π hπ
  have : Group.IsSolvable ↥M := hproper_solv hM_lt
  let f : ↥M →* ↥Q := (π.comp M.subtype).codRestrict Q fun x ↦ x.property
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := hπ q
    exact ⟨⟨y, hq⟩, rfl⟩
  exact Group.isSolvable_of_surjective hf_surj

private lemma characteristic_map_subtype {G : Type*} [Group G] {A : Subgroup G}
    [hA : A.Characteristic] {E : Subgroup ↥A} [hE : E.Characteristic] :
    (E.map A.subtype).Characteristic := by
  refine Subgroup.characteristic_iff_comap_le.mpr fun φ x hx ↦ ?_
  obtain ⟨y, hyE, hyx⟩ := Subgroup.mem_map.mp hx
  have hφy : φ.symm y.val ∈ A := by
    have hmem : φ.symm y.val ∈ A.map φ.symm.toMonoidHom :=
      Subgroup.mem_map_of_mem φ.symm.toMonoidHom y.property
    rwa [Subgroup.characteristic_iff_map_eq.mp hA φ.symm] at hmem
  let ψ : ↥A ≃* ↥A :=
    (φ.symm.subgroupMap A).trans
      (MulEquiv.subgroupCongr (Subgroup.characteristic_iff_map_eq.mp hA φ.symm))
  have hψy : ψ y ∈ E := by
    rw [← Subgroup.characteristic_iff_map_eq.mp hE ψ]
    exact Subgroup.mem_map_of_mem ψ.toMonoidHom hyE
  have hx_eq : φ.symm y.val = x := by
    apply φ.injective
    simpa using hyx
  exact Subgroup.mem_map.mpr ⟨⟨φ.symm y.val, hφy⟩, hψy, hx_eq⟩

private lemma normalizer_le_normalizer_map_subtype_of_characteristic {G : Type*} [Group G]
    {S : Subgroup G} {E : Subgroup ↥S} [hE : E.Characteristic] :
    Subgroup.normalizer (S : Set G) ≤
      Subgroup.normalizer ((E.map S.subtype : Subgroup G) : Set G) := by
  intro g hg
  let α : MulAut ↥S := S.normalizerMonoidHom ⟨g, hg⟩
  have hα := Subgroup.characteristic_iff_map_eq.mp hE α
  have hα_symm := Subgroup.characteristic_iff_map_eq.mp hE α.symm
  refine Subgroup.mem_normalizer_iff.mpr fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨s, hsE, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_map.mpr ⟨α s, hα ▸ Subgroup.mem_map_of_mem α.toMonoidHom hsE, rfl⟩
  · obtain ⟨u, huE, hut⟩ := Subgroup.mem_map.mp hx
    have hsymm : α.symm u ∈ E := hα_symm ▸ Subgroup.mem_map_of_mem α.symm.toMonoidHom huE
    refine Subgroup.mem_map.mpr ⟨α.symm u, hsymm, ?_⟩
    have hcoe : (α (α.symm u) : G) = (u : G) := congrArg Subtype.val (α.apply_symm_apply u)
    have hact : (α (α.symm u) : G) = g * (α.symm u : G) * g⁻¹ := rfl
    have heq : g * (α.symm u : G) * g⁻¹ = g * x * g⁻¹ := (hact.symm.trans hcoe).trans hut
    simpa [mul_assoc] using congrArg (fun z ↦ g⁻¹ * z * g) heq

/-- **Local $p$-subgroup characterization of $N$-groups**: a finite group $G$ is an $N$-group if
and only if $N_G(P)$ is solvable for every prime $p$ and every nontrivial $p$-subgroup $P \le G$. -/
theorem Group.isNGroup_iff_forall_prime_isPGroup {G : Type*} [Group G] [Finite G] :
    Group.IsNGroup G ↔
      ∀ (p : ℕ), p.Prime → ∀ (P : Subgroup G), P ≠ ⊥ → IsPGroup p ↥P →
        Group.IsSolvable ↥(Subgroup.normalizer (P : Set G)) := by
  refine ⟨fun hG p hp P hP_ne hP ↦ ?_, fun hloc ↦ ⟨inferInstance, fun S hS_ne hS_solv ↦ ?_⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : Group.IsNilpotent ↥P := hP.isNilpotent
    exact hG.isSolvable_normalizer hP_ne inferInstance
  · classical
    have hex : ∃ n : ℕ, Subgroup.derivedSeries ↥S n = ⊥ := (Group.isSolvable_def ↥S).mp hS_solv
    let d := Nat.find hex
    have hd_spec : Subgroup.derivedSeries ↥S d = ⊥ := Nat.find_spec hex
    have : Nontrivial ↥S := (Subgroup.nontrivial_iff_ne_bot S).mpr hS_ne
    have hd_ne : d ≠ 0 := fun hd0 ↦ by simp [hd0] at hd_spec
    let m := d - 1
    have hm_succ : m + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_ne)
    let A : Subgroup ↥S := Subgroup.derivedSeries ↥S m
    have hA_ne : A ≠ ⊥ := Nat.find_min hex (by omega : m < d)
    have hA_comm_bot : ⁅A, A⁆ = ⊥ := by
      change Subgroup.derivedSeries ↥S (m + 1) = ⊥
      rw [hm_succ, hd_spec]
    have hA_comm : IsMulCommutative ↥A := .of_comm fun a b ↦ Subtype.ext <| by
      have hmem : ⁅(a : ↥S), (b : ↥S)⁆ ∈ ⁅A, A⁆ :=
          Subgroup.commutator_mem_commutator a.property b.property
      rw [hA_comm_bot, Subgroup.mem_bot] at hmem
      exact commutatorElement_eq_one_iff_mul_comm.mp hmem
    have hA_card : 1 < Nat.card ↥A := A.one_lt_card_iff_ne_bot.mpr hA_ne
    let p := (Nat.card ↥A).minFac
    have hp : p.Prime := Nat.minFac_prime hA_card.ne'
    have : Fact p.Prime := ⟨hp⟩
    let fpow : ↥A →* ↥A := ⟨⟨fun x ↦ x ^ p, one_pow p⟩,
      fun x y ↦ Commute.mul_pow ((commute_iff_eq x y).mpr (mul_comm' x y)) p⟩
    let E : Subgroup ↥A := fpow.ker
    have hE_char : E.Characteristic := Subgroup.characteristic_iff_comap_le.mpr fun φ x hx ↦ by
      change φ x ^ p = 1 at hx
      change x ^ p = 1
      exact φ.injective ((map_pow φ x p).trans (hx.trans (map_one φ).symm))
    let E_S : Subgroup ↥S := E.map A.subtype
    have hES_char : E_S.Characteristic := characteristic_map_subtype
    let P : Subgroup G := E_S.map S.subtype
    have hP_ne : P ≠ ⊥ := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ↥A) p (Nat.minFac_dvd _)
      have hxE : x ∈ E := by
        change x ^ p = 1
        rw [← hx, pow_orderOf_eq_one]
      intro hbot
      have hxP : (x : G) ∈ P :=
        Subgroup.mem_map_of_mem S.subtype (Subgroup.mem_map_of_mem A.subtype hxE)
      have hx1 : x = 1 := Subtype.ext (Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ hxP)))
      exact hp.ne_one (hx.symm.trans (hx1 ▸ orderOf_one))
    have hEP : IsPGroup p ↥E := fun x ↦
      ⟨1, Subtype.ext (by rw [pow_one]; exact MonoidHom.mem_ker.mp x.property)⟩
    have hPP : IsPGroup p ↥P := (hEP.map A.subtype).map S.subtype
    have hP_norm_solv : Group.IsSolvable ↥(Subgroup.normalizer (P : Set G)) :=
      hloc p hp P hP_ne hPP
    have hle : Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (P : Set G) :=
      normalizer_le_normalizer_map_subtype_of_characteristic
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)

namespace Group

namespace IsMinimalSimple

/-- Every minimal simple group is an $N$-group. -/
instance instIsNGroup {G : Type*} [Group G] [hG : Group.IsMinimalSimple G] :
    Group.IsNGroup G := by
  refine ⟨inferInstance, fun S hS_ne hS_solv ↦
    hG.isSolvable_of_lt_top (lt_of_le_of_ne le_top fun htop ↦ ?_)⟩
  have hS_norm : S.Normal := Subgroup.normalizer_eq_top_iff.mp htop
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal S with rfl | rfl
  · exact hS_ne rfl
  · exact Group.IsNonabelianSimple.not_isSolvable (T := G)
      (Subgroup.topEquiv.isSolvable_congr.mp hS_solv)

end IsMinimalSimple

/-- The alternating group $A_5$ is unconditionally a minimal simple group. -/
instance instIsMinimalSimpleAlternatingGroupFinFive :
    Group.IsMinimalSimple (alternatingGroup (Fin 5)) := by
  refine ⟨inferInstance, fun H hH ↦ ?_⟩
  classical
  let G := alternatingGroup (Fin 5)
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_le : φ.ker ≤ H := by
    rw [← Subgroup.normalCore_eq_ker]
    exact H.normalCore_le
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop ↦
      hH.not_ge (htop ▸ hker_le)
  have hφ_inj : Function.Injective φ := φ.ker_eq_bot_iff.mp hker_bot
  have hdvd_fact : 60 ∣ H.index.factorial := by
    have hdvd_perm : Nat.card G ∣ Nat.card (Equiv.Perm (G ⧸ H)) :=
      Subgroup.card_dvd_of_injective φ hφ_inj
    let _ := Fintype.ofFinite (G ⧸ H)
    rw [alternatingGroup.natCard_fin_five, Nat.card_eq_fintype_card, Fintype.card_perm,
      ← Nat.card_eq_fintype_card, ← H.index_eq_card] at hdvd_perm
    exact hdvd_perm
  have hmul : Nat.card ↥H * H.index = 60 :=
    H.card_mul_index.trans alternatingGroup.natCard_fin_five
  have hidx_gt1 : 1 < H.index := by
    by_contra hle
    have hidx1 : H.index = 1 := by
      have := H.index_ne_zero_of_finite
      omega
    exact hH.ne (H.index_eq_one.mp hidx1)
  have hidx_ge5 : 5 ≤ H.index := by
    by_contra hlt5
    have hle_fact : 60 ≤ H.index.factorial := Nat.le_of_dvd (Nat.factorial_pos _) hdvd_fact
    interval_cases hidx_val : H.index <;> revert hle_fact <;> decide
  have hcard_pos : 0 < Nat.card ↥H := Nat.card_pos
  have hcard_le12 : Nat.card ↥H ≤ 12 := by nlinarith
  have hcard_dvd60 : Nat.card ↥H ∣ 60 := ⟨H.index, hmul.symm⟩
  interval_cases hc : Nat.card ↥H <;>
    first
    | exact False.elim ((by decide : ¬ _ ∣ 60) hcard_dvd60)
    | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 0) hc
    | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 1) hc
    | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_three (k := 1) hc
    | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_two (k := 2) hc
    | exact Group.isSolvable_of_natCard_eq_prime_pow Nat.prime_five (k := 1) hc
    | exact Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_three hc
    | exact Group.isSolvable_of_natCard_eq_prime_mul_prime Nat.prime_two Nat.prime_five hc
    | exact Group.isSolvable_of_natCard_eq_prime_sq_mul_prime Nat.prime_two Nat.prime_three hc

end Group

/-- The alternating group $A_5$ is a simple $N$-group. -/
theorem Group.isNGroup_alternatingGroup_fin_five : Group.IsNGroup (alternatingGroup (Fin 5)) :=
  inferInstance

/-- The symmetric group $\mathrm{Sym}(5)$ is not a minimal simple group. -/
theorem Equiv.Perm.not_isMinimalSimple_fin_five : ¬ Group.IsMinimalSimple (Equiv.Perm (Fin 5)) :=
  fun h ↦ Equiv.Perm.not_isSimpleGroup_fin_five h.toIsSimpleGroup

/-- The direct product $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not an
$N$-group, because $\{1\} \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is a nontrivial
normal abelian subgroup whose normalizer is the entire non-solvable group. -/
theorem Group.not_isNGroup_alternatingGroup_fin_five_prod_zmod_two :
    ¬ Group.IsNGroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) := by
  intro hN
  let G := alternatingGroup (Fin 5) × Multiplicative (ZMod 2)
  let S : Subgroup G := (MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))).ker
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hmem : ((1 : alternatingGroup (Fin 5)), Multiplicative.ofAdd (1 : ZMod 2)) ∈ S := rfl
    have h1 : ((1 : alternatingGroup (Fin 5)), Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ hmem)
    have hz : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.snd h1
    revert hz; decide
  have hS_inj : Function.Injective ((MonoidHom.snd _ _).comp S.subtype) := fun x y hxy ↦
    Subtype.ext (Prod.ext (x.property.trans y.property.symm) hxy)
  have hS_solv : Group.IsSolvable ↥S := Group.isSolvable_of_isSolvable_injective hS_inj
  have hnorm_top : Subgroup.normalizer (S : Set G) = ⊤ :=
    Subgroup.normalizer_eq_top_iff.mpr inferInstance
  have htop_solv : Group.IsSolvable ↥(⊤ : Subgroup G) := by
    have h := hN.isSolvable_normalizer hS_ne hS_solv
    rwa [hnorm_top] at h
  have hG_solv : Group.IsSolvable G := Subgroup.topEquiv.isSolvable_congr.mp htop_solv
  have hfst_surj : Function.Surjective
      (MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))) :=
    fun a ↦ ⟨(a, 1), rfl⟩
  exact alternatingGroup.not_isSolvable_fin_five (Group.isSolvable_of_surjective hfst_surj)

end MinimalSimpleAndNGroup
