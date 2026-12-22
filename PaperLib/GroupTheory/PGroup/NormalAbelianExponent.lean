module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Data.Nat.Choose.Factorization
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Alperin's Theorem, Berkovich's Counting Congruence, and Rank–Automorphism Bounds for $p$-Groups

This module develops three interrelated structural results for finite $p$-groups ($p$ prime),
concerning abelian subgroups of bounded prime-power exponent, counting congruences modulo $p$,
and upper bounds on minimum generator rank and the $p$-part of the automorphism group:

1. **Alperin's theorem (1964)**: if $A \trianglelefteq G$ is a normal subgroup of a finite
   $p$-group $G$ and $2 < p^s$, then any abelian subgroup $B > A$ of exponent dividing $p^s$
   (equivalently, any element $x \in C_G(A) \setminus A$ with $x^{p^s} = 1$ when $A$ is abelian
   of exponent dividing $p^s$) yields a normal abelian subgroup $W \trianglelefteq G$ of order
   $p \cdot |A|$ with $A < W$ and $\exp(W) \mid p^s$. Consequently, every maximal normal abelian
   subgroup $A \trianglelefteq G$ of exponent dividing $p^s$ (or equal to $p^s$) satisfies
   $\Omega_s(C_G(A)) = A$.
2. **Berkovich's counting theorem (1998)**: if $G$ is a finite $p$-group, $2 < p^k$, and $A < B$
   with $B$ abelian of exponent dividing $p^k$, then the number of abelian subgroups $T > A$ of
   order $p \cdot |A|$ and exponent dividing $p^k$ is congruent to $1 \pmod p$.
3. **Rank and automorphism $p$-part bounds**: a finite abelian $p$-group $A$ of order $p^r$ and
   exponent $p^s$ satisfies $s \le r$ and $d(A) \le r - s + 1$; for any finite $p$-group $G$ of
   order $p^r$ and rank $d = d(G)$, $2 v_p(|\mathrm{GL}_d(\mathbb{F}_p)|) = d(d - 1)$ and
   $2 v_p(|\mathrm{Aut}(G)|) \le d(2r - d - 1)$.

All results are proved under standard Lean axioms.

## Main declarations

- `IsPGroup.exists_normal_abelian_exponent_dvd_of_lt_abelian`,
  `IsPGroup.exists_normal_abelian_exponent_dvd_of_exists_centralizer`: Alperin's existence theorem
  for normal abelian extensions of index $p$ and exponent dividing $p^s$.
- `IsPGroup.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd`,
  `IsPGroup.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_eq`: $\Omega_s(C_G(A)) = A$
  for maximal normal abelian subgroups of exponent dividing (or equal to) $p^s$.
- `IsPGroup.card_abelian_index_prime_exponent_dvd_modEq_one`: Berkovich's counting congruence
  modulo $p$ for abelian index-$p$ overgroups of exponent dividing $p^k$.
- `IsPGroup.rank_le_of_natCard_eq_pow`,
  `IsPGroup.rank_le_sub_add_one_of_exponent_eq_pow`: rank bounds $d(G) \le r$ and
  $d(A) \le r - s + 1$ for finite (abelian) $p$-groups.
- `IsPGroup.two_mul_factorization_gl_eq`, `IsPGroup.two_mul_factorization_mulAut_le`: exact
  $p$-adic valuation of $|\mathrm{GL}_d(\mathbb{F}_p)|$ and Hall's upper bound
  $2 v_p(|\mathrm{Aut}(G)|) \le d(2r - d - 1)$.

## References

* Stefanos Aivazidis, Maria Loukaki, *Subgroup congruences for groups of prime power order*,
  arXiv:2201.07504 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace IsPGroup

open scoped commutatorElement

universe u

variable {G : Type u} [Group G] {p : ℕ}

/-! ### Private subgroup and commutator utilities -/

private lemma comm_of_isMulCommutative {H : Subgroup G} [hH : IsMulCommutative ↥H]
    {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b = b * a :=
  congrArg Subtype.val (hH.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

private lemma natCard_subgroupOf_eq {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥H :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, hHK y.property⟩, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_map_subtype {K : Subgroup G} (L : Subgroup ↥K) :
    Nat.card ↥(L.map K.subtype) = Nat.card ↥L :=
  Nat.card_congr (Subgroup.equivMapOfInjective L K.subtype Subtype.val_injective).symm.toEquiv

private lemma lt_of_le_of_card_eq_prime_mul [Finite G] [hp : Fact p.Prime]
    {A B : Subgroup G} (hAB : A ≤ B) (hcard : Nat.card ↥B = p * Nat.card ↥A) : A < B :=
  lt_of_le_of_ne hAB fun hEq ↦ by
    have hpos : 0 < Nat.card ↥A := Nat.card_pos
    have h1 : 1 < p := hp.out.one_lt
    rw [← hEq] at hcard; nlinarith

private lemma subgroupOf_lt_of_lt {A B M : Subgroup G} (hAB : A < B) (hBM : B ≤ M) :
    A.subgroupOf M < B.subgroupOf M :=
  lt_of_le_of_ne (Subgroup.subgroupOf_mono M hAB.le) fun hEq ↦ hAB.ne <|
    le_antisymm hAB.le fun b hb ↦ by
      have : (⟨b, hBM hb⟩ : ↥M) ∈ B.subgroupOf M := hb
      rwa [← hEq] at this

private lemma isMulCommutative_of_le {H K : Subgroup G} (hHK : H ≤ K)
    [IsMulCommutative ↥K] : IsMulCommutative ↥H :=
  ⟨⟨fun a b ↦ Subtype.ext (comm_of_isMulCommutative (hHK a.property) (hHK b.property))⟩⟩

private lemma isMulCommutative_subgroupOf {H K : Subgroup G} [IsMulCommutative ↥H] :
    IsMulCommutative ↥(H.subgroupOf K) :=
  ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext (comm_of_isMulCommutative a.property b.property))⟩⟩

private lemma exponent_dvd_of_le {H K : Subgroup G} {n : ℕ} (hHK : H ≤ K)
    (hK : Monoid.exponent ↥K ∣ n) : Monoid.exponent ↥H ∣ n := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hK ⊢
  exact fun x ↦ Subtype.ext (by simpa using congrArg Subtype.val (hK ⟨x.val, hHK x.property⟩))

private lemma exponent_subgroupOf_dvd {H K : Subgroup G} {n : ℕ}
    (hH : Monoid.exponent ↥H ∣ n) : Monoid.exponent ↥(H.subgroupOf K) ∣ n := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hH ⊢
  exact fun x ↦
    Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val (hH ⟨x.val.val, x.property⟩)))

private lemma pow_eq_one_of_exponent_dvd {H : Subgroup G} {n : ℕ}
    (hH : Monoid.exponent ↥H ∣ n) {x : G} (hx : x ∈ H) : x ^ n = 1 := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one] at hH
  simpa using congrArg Subtype.val (hH ⟨x, hx⟩)

private lemma pow_natCard_eq_one [Finite G] (g : G) : g ^ Nat.card G = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one

private lemma orderOf_eq_prime_of_pow [hp : Fact p.Prime] {x : G}
    (hne : x ≠ 1) (hpow : x ^ p = 1) : orderOf x = p :=
  ((hp.out.dvd_iff_eq (mt orderOf_eq_one_iff.mp hne)).mp (orderOf_dvd_of_pow_eq_one hpow)).symm

private lemma pow_prime_mem_of_card_eq_prime_mul [Finite G] {A B : Subgroup G}
    (hAB : A ≤ B) [A.Normal] (hcard : Nat.card ↥B = p * Nat.card ↥A) {x : G} (hx : x ∈ B) :
    x ^ p ∈ A := by
  have hqcard : Nat.card (↥B ⧸ A.subgroupOf B) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
    rw [natCard_subgroupOf_eq hAB, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm
  have hpow : (QuotientGroup.mk' (A.subgroupOf B) ⟨x, hx⟩) ^ p = 1 := by
    rw [← hqcard]; exact pow_natCard_eq_one _
  rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hpow
  exact hpow

private lemma isMulCommutative_of_central_index_prime [Finite G] [hp : Fact p.Prime]
    {A W : Subgroup G} (hAW : A ≤ W) [A.Normal]
    (hWcent : W ≤ Subgroup.centralizer (A : Set G))
    (hcard : Nat.card ↥W = p * Nat.card ↥A) : IsMulCommutative ↥W := by
  have hqcard : Nat.card (↥W ⧸ A.subgroupOf W) = p := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf W)
    rw [natCard_subgroupOf_eq hAW, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm
  have : IsCyclic (↥W ⧸ A.subgroupOf W) := isCyclic_of_prime_card hqcard
  refine MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
    (QuotientGroup.mk' (A.subgroupOf W)) ?_
  intro z hz
  rw [QuotientGroup.ker_mk'] at hz
  exact Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (hWcent w.property z.val hz).symm

private lemma commutatorElement_mul_left_of_commute {a b v : G}
    (hca : Commute a ⁅b, v⁆) (hcab : Commute ⁅a, v⁆ ⁅b, v⁆) :
    ⁅a * b, v⁆ = ⁅a, v⁆ * ⁅b, v⁆ := by
  rw [hcab.eq]
  calc ⁅a * b, v⁆
      = (a * ⁅b, v⁆) * (v * a⁻¹ * v⁻¹) := by simp [commutatorElement_def, mul_assoc]
    _ = ⁅b, v⁆ * (a * v * a⁻¹ * v⁻¹) := by rw [hca.eq]; group
    _ = ⁅b, v⁆ * ⁅a, v⁆ := by simp [commutatorElement_def]

/-! ### Alperin's theorem -/

private lemma exists_normal_abelian_exponent_dvd_aux [hp : Fact p.Prime] {s : ℕ}
    (hs : 2 < p ^ s) :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G], Nat.card G = n → IsPGroup p G →
      ∀ {A B : Subgroup G}, A.Normal → A < B → IsMulCommutative ↥B →
        Monoid.exponent ↥B ∣ p ^ s →
        ∃ W : Subgroup G, W.Normal ∧ A < W ∧ IsMulCommutative ↥W ∧
          Nat.card ↥W = p * Nat.card ↥A ∧ Monoid.exponent ↥W ∣ p ^ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hGn hG A B hAnorm hAB hBcomm hBexp
    have : A.Normal := hAnorm
    have : IsMulCommutative ↥B := hBcomm
    -- Step 1: Shrink B to an index-p extension B' of A inside B.
    have hAB_sub : A.subgroupOf B < (⊤ : Subgroup ↥B) :=
      lt_top_iff_ne_top.mpr fun htop ↦ hAB.ne <| le_antisymm hAB.le fun b hb ↦
        show (⟨b, hb⟩ : ↥B) ∈ A.subgroupOf B from htop.symm ▸ Subgroup.mem_top _
    obtain ⟨K_B, _, hAK_B, _, hKB_card, _⟩ :=
      IsPGroup.exists_normal_step_of_lt (hG.to_subgroup B) hAB_sub
    let B' : Subgroup G := K_B.map B.subtype
    have hAB'le : A ≤ B' := fun a ha ↦ ⟨⟨a, hAB.le ha⟩, hAK_B ha, rfl⟩
    have hB'leB : B' ≤ B := by rintro _ ⟨x, _, rfl⟩; exact x.property
    have hB'card : Nat.card ↥B' = p * Nat.card ↥A := by
      rw [natCard_map_subtype, hKB_card, natCard_subgroupOf_eq hAB.le]
    have hAB' : A < B' := lt_of_le_of_card_eq_prime_mul hAB'le hB'card
    have hB'comm : IsMulCommutative ↥B' := isMulCommutative_of_le hB'leB
    have hB'exp : Monoid.exponent ↥B' ∣ p ^ s := exponent_dvd_of_le hB'leB hBexp
    -- Step 2: If B' = ⊤ we are done; else embed B' in a maximal subgroup M.
    rcases IsCoatomic.eq_top_or_exists_le_coatom B' with hB'top | ⟨M, hMcoat, hB'M⟩
    · exact ⟨B', hB'top ▸ inferInstance, hAB', hB'comm, hB'card, hB'exp⟩
    · have : Group.IsNilpotent G := hG.isNilpotent
      obtain ⟨hMnorm, hMind⟩ := hG.normal_and_index_eq_prime_of_isCoatom hMcoat
      have hMlt : Nat.card ↥M < n := by
        rw [← hGn]
        have hmul := Subgroup.card_mul_index M
        rw [hMind] at hmul
        have hpos : 0 < Nat.card ↥M := Nat.card_pos
        have h1 : 1 < p := hp.out.one_lt
        nlinarith
      -- Step 3: Apply the induction hypothesis inside M.
      have hAM : A ≤ M := hAB'le.trans hB'M
      obtain ⟨W_M, hWM_norm, hAW_M, hWM_comm, _, hWM_exp⟩ :=
        ih (Nat.card ↥M) hMlt ↥M rfl (hG.to_subgroup M) inferInstance
          (subgroupOf_lt_of_lt hAB' hB'M) isMulCommutative_subgroupOf
          (exponent_subgroupOf_dvd hB'exp)
      -- Step 4: Refine A.subgroupOf M < W_M in M to get [A₁, M] ≤ A and |A₁| = p * |A|.
      obtain ⟨K_M, hKM_norm, hAK_M, hKW_M, hKM_card, hKM_comm⟩ :=
        IsPGroup.exists_normal_step_commutator_le_of_lt (hG.to_subgroup M) hAW_M
      let A₁ : Subgroup G := K_M.map M.subtype
      have hAA₁_le : A ≤ A₁ := fun a ha ↦ ⟨⟨a, hAM ha⟩, hAK_M ha, rfl⟩
      have hA₁M : A₁ ≤ M := by rintro _ ⟨x, _, rfl⟩; exact x.property
      have hA₁card : Nat.card ↥A₁ = p * Nat.card ↥A := by
        rw [natCard_map_subtype, hKM_card, natCard_subgroupOf_eq hAM]
      have hAA₁ : A < A₁ := lt_of_le_of_card_eq_prime_mul hAA₁_le hA₁card
      have hA₁comm : IsMulCommutative ↥A₁ := by
        have : IsMulCommutative ↥K_M := isMulCommutative_of_le hKW_M
        refine ⟨⟨fun a b ↦ ?_⟩⟩
        rcases a.property with ⟨x, hx, hxa⟩; rcases b.property with ⟨y, hy, hyb⟩
        apply Subtype.ext
        simpa [← hxa, ← hyb] using congrArg Subtype.val (comm_of_isMulCommutative hx hy)
      have hA₁pow_s : ∀ x ∈ A₁, x ^ (p ^ s) = 1 := by
        rintro _ ⟨x, hx, rfl⟩
        simpa using congrArg Subtype.val
          (pow_eq_one_of_exponent_dvd (exponent_dvd_of_le hKW_M hWM_exp) hx)
      have hA₁pow_p : ∀ x ∈ A₁, x ^ p ∈ A := fun x hx ↦
        pow_prime_mem_of_card_eq_prime_mul hAA₁_le hA₁card hx
      have hA₁cent : A₁ ≤ Subgroup.centralizer (A : Set G) := fun x hx a ha ↦
        comm_of_isMulCommutative (hAA₁_le ha) hx
      have hA₁M_comm : ∀ x ∈ A₁, ∀ m ∈ M, ⁅x, m⁆ ∈ A := by
        rintro _ ⟨x, hx, rfl⟩ m hm
        exact hKM_comm (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top ⟨m, hm⟩))
      have hM_norm_A₁ : ∀ m ∈ M, ∀ x ∈ A₁, m * x * m⁻¹ ∈ A₁ := by
        rintro m hm _ ⟨x, hx, rfl⟩
        exact ⟨⟨m, hm⟩ * x * ⟨m, hm⟩⁻¹, hKM_norm.conj_mem x hx ⟨m, hm⟩, rfl⟩
      -- Step 5: Pick g ∉ M so that M ⊔ ⟨g⟩ = ⊤ and g ^ p ∈ M.
      obtain ⟨g, hgM⟩ : ∃ g : G, g ∉ M := by
        by_contra hall; push Not at hall
        exact hMcoat.ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
      have hMg_top : M ⊔ Subgroup.zpowers g = ⊤ :=
        hMcoat.2 _ (lt_of_le_of_ne le_sup_left fun hEq ↦ hgM <|
          hEq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g))
      have hgp_mem : g ^ p ∈ M := by
        have hqcard : Nat.card (G ⧸ M) = p := by rwa [Subgroup.index_eq_card] at hMind
        have hpow : (QuotientGroup.mk' M g) ^ p = 1 := by rw [← hqcard]; exact pow_natCard_eq_one _
        rwa [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hpow
      -- Step 6: Form E = ⨆ i : Fin p, A₁^(g^i) and establish its class-2 and exponent properties.
      let Aconj : ℕ → Subgroup G := fun k ↦ A₁.map (MulAut.conj (g ^ k)).toMonoidHom
      let E : Subgroup G := ⨆ i : Fin p, Aconj i.val
      have hA_le_conj : ∀ k, A ≤ Aconj k := fun k a ha ↦
        ⟨(g ^ k)⁻¹ * a * g ^ k, hAA₁_le (hAnorm.conj_mem' a ha (g ^ k)), by
          rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      have hconj_le_M : ∀ k, Aconj k ≤ M := by
        rintro k _ ⟨x, hx, rfl⟩
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact hMnorm.conj_mem x (hA₁M hx) (g ^ k)
      have hconj_pow_s : ∀ k, ∀ x ∈ Aconj k, x ^ (p ^ s) = 1 := by
        rintro k _ ⟨x, hx, rfl⟩; rw [← map_pow, hA₁pow_s x hx, map_one]
      have hconj_pow_p : ∀ k, ∀ x ∈ Aconj k, x ^ p ∈ A := by
        rintro k _ ⟨x, hx, rfl⟩
        rw [← map_pow, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        exact hAnorm.conj_mem (x ^ p) (hA₁pow_p x hx) (g ^ k)
      have hconj_cent : ∀ k, Aconj k ≤ Subgroup.centralizer (A : Set G) := by
        rintro k _ ⟨x, hx, rfl⟩ a ha
        have hcomm := hA₁cent hx _ (hAnorm.conj_mem' a ha (g ^ k))
        rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        calc a * (g ^ k * x * (g ^ k)⁻¹)
            = g ^ k * ((g ^ k)⁻¹ * a * g ^ k * x) * (g ^ k)⁻¹ := by group
          _ = g ^ k * (x * ((g ^ k)⁻¹ * a * g ^ k)) * (g ^ k)⁻¹ := by rw [hcomm]
          _ = g ^ k * x * (g ^ k)⁻¹ * a := by group
      have hconj_M_comm : ∀ k, ∀ x ∈ Aconj k, ∀ m ∈ M, ⁅x, m⁆ ∈ A := by
        rintro k _ ⟨x, hx, rfl⟩ m hm
        have hmem := hA₁M_comm x hx _ (hMnorm.conj_mem' m hm (g ^ k))
        have hEq : ⁅(MulAut.conj (g ^ k)).toMonoidHom x, m⁆ =
            g ^ k * ⁅x, (g ^ k)⁻¹ * m * g ^ k⁆ * (g ^ k)⁻¹ := by
          rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          simp [commutatorElement_def, mul_assoc]
        exact hEq ▸ hAnorm.conj_mem _ hmem (g ^ k)
      have hconj_zero : Aconj 0 = A₁ := by ext x; simp [Aconj]
      have hconj_p : Aconj p = A₁ := by
        ext x
        refine ⟨by
          rintro ⟨a, ha, rfl⟩
          rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact hM_norm_A₁ (g ^ p) hgp_mem a ha,
          fun hx ↦ ⟨(g ^ p)⁻¹ * x * g ^ p, ?_, by
            rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩⟩
        simpa [inv_inv] using hM_norm_A₁ (g ^ p)⁻¹ (M.inv_mem hgp_mem) x hx
      have hconj_succ : ∀ k, ∀ x ∈ Aconj k, g * x * g⁻¹ ∈ Aconj (k + 1) := by
        rintro k _ ⟨a, ha, rfl⟩; exact ⟨a, ha, by simp [MulAut.conj_apply, pow_succ', mul_assoc]⟩
      have hA₁_le_E : A₁ ≤ E := hconj_zero ▸ le_iSup (fun i : Fin p ↦ Aconj i.val) ⟨0, hp.out.pos⟩
      have hAE : A < E := lt_of_lt_of_le hAA₁ hA₁_le_E
      have hEM : E ≤ M := iSup_le fun i ↦ hconj_le_M i.val
      have hEcent : E ≤ Subgroup.centralizer (A : Set G) := iSup_le fun i ↦ hconj_cent i.val
      have hEM_comm : ∀ u ∈ E, ∀ m ∈ M, ⁅u, m⁆ ∈ A := by
        let Ncomm : Subgroup G :=
          (Subgroup.centralizer (M.map (QuotientGroup.mk' A) : Set (G ⧸ A))).comap
            (QuotientGroup.mk' A)
        have hE_le_Ncomm : E ≤ Ncomm := iSup_le fun i x hx _ ⟨m, hm, hmEq⟩ ↦
          hmEq ▸ (QuotientGroup.commute_mk_iff.mpr (hconj_M_comm i.val x hx m hm)).symm
        exact fun u hu m hm ↦ QuotientGroup.commute_mk_iff.mp
          (hE_le_Ncomm hu (QuotientGroup.mk' A m) ⟨m, hm, rfl⟩).symm
      have hEE_comm : ∀ u ∈ E, ∀ v ∈ E, ⁅u, v⁆ ∈ A := fun u hu v hv ↦ hEM_comm u hu v (hEM hv)
      have hE_comm_central : ∀ u ∈ E, ∀ v ∈ E, ∀ w ∈ E, Commute w ⁅u, v⁆ := fun u hu v hv w hw ↦
        (hEcent hw ⁅u, v⁆ (hEE_comm u hu v hv)).symm
      -- Show ⁅u, v⁆ ^ p = 1 for all u, v ∈ E.
      have hE_comm_pow_p : ∀ u ∈ E, ∀ v ∈ E, ⁅u, v⁆ ^ p = 1 := fun u hu v hv ↦ by
        let H_v : Subgroup G :=
          { carrier := {x : G | x ∈ E ∧ ⁅x, v⁆ ^ p = 1}
            mul_mem' := fun {a b} ⟨haE, hap⟩ ⟨hbE, hbp⟩ ↦ by
              have hcomm_ab : Commute ⁅a, v⁆ ⁅b, v⁆ :=
                (hEcent (hAA₁_le.trans hA₁_le_E (hEE_comm a haE v hv)) _ (hEE_comm b hbE v hv)).symm
              have hsplit := commutatorElement_mul_left_of_commute
                (hE_comm_central b hbE v hv a haE) hcomm_ab
              exact ⟨E.mul_mem haE hbE, by rw [hsplit, hcomm_ab.mul_pow, hap, hbp, mul_one]⟩
            one_mem' := ⟨E.one_mem, by simp⟩
            inv_mem' := fun {a} ⟨haE, hap⟩ ↦ by
              have hcomm_ai : Commute ⁅a, v⁆ ⁅a⁻¹, v⁆ :=
                (hEcent (hAA₁_le.trans hA₁_le_E (hEE_comm a haE v hv)) _
                  (hEE_comm a⁻¹ (E.inv_mem haE) v hv)).symm
              have hsplit := commutatorElement_mul_left_of_commute
                (hE_comm_central a⁻¹ (E.inv_mem haE) v hv a haE) hcomm_ai
              rw [mul_inv_cancel, commutatorElement_one_left] at hsplit
              exact ⟨E.inv_mem haE, by
                rw [eq_inv_of_mul_eq_one_right hsplit.symm, inv_pow, hap, inv_one]⟩ }
        have hE_le_Hv : E ≤ H_v := iSup_le fun i x hx ↦ by
          have hxE : x ∈ E := le_iSup (fun j : Fin p ↦ Aconj j.val) i hx
          refine ⟨hxE, ?_⟩
          rw [Commute.commutatorElement_pow_left (hE_comm_central x hxE v hv x hxE) p]
          exact commutatorElement_eq_one_iff_commute.mpr (hEcent hv _ (hconj_pow_p i.val x hx))
        exact (hE_le_Hv hu).2
      -- Show every u ∈ E satisfies u ^ (p ^ s) = 1.
      have hE_pow_s : ∀ u ∈ E, u ^ (p ^ s) = 1 := by
        let H_exp : Subgroup G :=
          { carrier := {x : G | x ∈ E ∧ x ^ (p ^ s) = 1}
            mul_mem' := fun {a b} ⟨haE, hap⟩ ⟨hbE, hbp⟩ ↦ by
              refine ⟨E.mul_mem haE hbE, ?_⟩
              rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
                (hE_comm_central b hbE a haE a haE) (hE_comm_central b hbE a haE b hbE),
                hap, hbp, one_mul, one_mul]
              rcases Nat.dvd_choose_of_lt_pow_factorization (n := p ^ s) (i := 2) (by decide)
                (by rwa [hp.out.factorization_pow, Finsupp.single_eq_same]) with ⟨t, ht⟩
              rw [ht, pow_mul, hE_comm_pow_p b hbE a haE, one_pow]
            one_mem' := ⟨E.one_mem, one_pow _⟩
            inv_mem' := fun ⟨haE, hap⟩ ↦ ⟨E.inv_mem haE, by rw [inv_pow, hap, inv_one]⟩ }
        have hE_le_Hexp : E ≤ H_exp := iSup_le fun i x hx ↦
          ⟨le_iSup (fun j : Fin p ↦ Aconj j.val) i hx, hconj_pow_s i.val x hx⟩
        exact fun u hu ↦ (hE_le_Hexp hu).2
      -- Step 7: Show E.Normal by verifying M and g normalize E.
      have hM_le_normE : M ≤ Subgroup.normalizer (E : Set G) := by
        have hmap_le : ∀ m' ∈ M, E.map (MulAut.conj m').toMonoidHom ≤ E := fun m' hm' ↦ by
          rw [Subgroup.map_le_iff_le_comap]
          refine iSup_le fun i x hx ↦ ?_
          have hEq : (MulAut.conj m').toMonoidHom x = ⁅x, m'⁆⁻¹ * x := by
            simp [commutatorElement_def, mul_assoc]
          exact le_iSup (fun j : Fin p ↦ Aconj j.val) i <|
            hEq ▸ (Aconj i.val).mul_mem
              (hA_le_conj i.val (A.inv_mem (hconj_M_comm i.val x hx m' hm'))) hx
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        refine fun x ↦ ⟨fun hx ↦ hmap_le m hm ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
        simpa [MulAut.conj_apply, mul_assoc] using
          hmap_le m⁻¹ (M.inv_mem hm) ⟨m * x * m⁻¹, hx, rfl⟩
      have hg_normE : g ∈ Subgroup.normalizer (E : Set G) := by
        have hmap_le : E.map (MulAut.conj g).toMonoidHom ≤ E := by
          rw [Subgroup.map_le_iff_le_comap]
          refine iSup_le fun i x hx ↦ ?_
          have hx1 := hconj_succ i.val x hx
          by_cases hlt : i.val + 1 < p
          · exact le_iSup (fun j : Fin p ↦ Aconj j.val) ⟨i.val + 1, hlt⟩ hx1
          · rw [show i.val + 1 = p by omega, hconj_p, ← hconj_zero] at hx1
            exact le_iSup (fun j : Fin p ↦ Aconj j.val) ⟨0, hp.out.pos⟩ hx1
        have hmap_eq : E.map (MulAut.conj g).toMonoidHom = E :=
          Subgroup.eq_of_le_of_card_ge hmap_le
            (le_of_eq (Nat.card_congr
              (Subgroup.equivMapOfInjective E _ (MulAut.conj g).injective).symm.toEquiv).symm)
        rw [Subgroup.mem_normalizer_iff]
        refine fun x ↦ ⟨fun hx ↦ hmap_le ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
        rw [← hmap_eq] at hx
        rcases hx with ⟨y, hy, hyx⟩
        exact ((MulAut.conj g).injective hyx) ▸ hy
      have hEnorm : E.Normal := by
        rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hMg_top]
        exact sup_le hM_le_normE (Subgroup.zpowers_le.mpr hg_normE)
      -- Step 8: Refine A < E in G to obtain W.
      obtain ⟨W, hWnorm, hAW_le, hWE_le, hWcard, _⟩ := IsPGroup.exists_normal_step_of_lt hG hAE
      refine ⟨W, hWnorm, lt_of_le_of_card_eq_prime_mul hAW_le hWcard,
        isMulCommutative_of_central_index_prime hAW_le (hWE_le.trans hEcent) hWcard, hWcard, ?_⟩
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      exact fun w ↦ Subtype.ext (by simpa using hE_pow_s w.val (hWE_le w.property))

/-- **Alperin's theorem** (subgroup form): if `G` is a finite `p`-group, `2 < p ^ s`, `A ◁ G`,
and `A < B` for an abelian subgroup `B` of exponent dividing `p ^ s`, then there exists a normal
abelian subgroup `W ◁ G` with `A < W`, `|W| = p * |A|`, and `Monoid.exponent W ∣ p ^ s`. -/
theorem exists_normal_abelian_exponent_dvd_of_lt_abelian
    [Finite G] [Fact p.Prime] (hG : IsPGroup p G) {s : ℕ} (hs : 2 < p ^ s)
    {A B : Subgroup G} [A.Normal] (hAB : A < B) [IsMulCommutative ↥B]
    (hBexp : Monoid.exponent ↥B ∣ p ^ s) :
    ∃ W : Subgroup G, W.Normal ∧ A < W ∧ IsMulCommutative ↥W ∧
      Nat.card ↥W = p * Nat.card ↥A ∧ Monoid.exponent ↥W ∣ p ^ s :=
  exists_normal_abelian_exponent_dvd_aux hs (Nat.card G) G rfl hG inferInstance hAB
    inferInstance hBexp

/-- **Alperin's theorem** (centralizer form): if `G` is a finite `p`-group, `2 < p ^ s`, `A ◁ G`
is abelian of exponent dividing `p ^ s`, and there exists `x ∈ C_G(A) \ A` with `x ^ (p ^ s) = 1`,
then there exists a normal abelian subgroup `W ◁ G` with `A < W`, `|W| = p * |A|`, and
`Monoid.exponent W ∣ p ^ s`. -/
theorem exists_normal_abelian_exponent_dvd_of_exists_centralizer
    [Finite G] [Fact p.Prime] (hG : IsPGroup p G) {s : ℕ} (hs : 2 < p ^ s)
    {A : Subgroup G} [A.Normal] [IsMulCommutative ↥A]
    (hAexp : Monoid.exponent ↥A ∣ p ^ s)
    (hC : ∃ x ∈ Subgroup.centralizer (A : Set G), x ∉ A ∧ x ^ (p ^ s) = 1) :
    ∃ W : Subgroup G, W.Normal ∧ A < W ∧ IsMulCommutative ↥W ∧
      Nat.card ↥W = p * Nat.card ↥A ∧ Monoid.exponent ↥W ∣ p ^ s := by
  rcases hC with ⟨x, hxC, hxA, hxpow⟩
  let B : Subgroup G := A ⊔ Subgroup.zpowers x
  have hAB : A < B := lt_of_le_of_ne le_sup_left fun hEq ↦
    hxA (hEq.symm ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hBcomm : IsMulCommutative ↥B := by
    have hcomm_gen : ∀ u ∈ (A : Set G) ∪ (Subgroup.zpowers x : Set G),
        ∀ v ∈ (A : Set G) ∪ (Subgroup.zpowers x : Set G), Commute u v := by
      rintro u (hu | ⟨k, rfl⟩) v (hv | ⟨l, rfl⟩)
      · exact comm_of_isMulCommutative hu hv
      · exact Commute.zpow_right (hxC u hu) l
      · exact Commute.zpow_left (hxC v hv).symm k
      · exact Commute.zpow_zpow_self x k l
    have hgen : B = Subgroup.closure ((A : Set G) ∪ (Subgroup.zpowers x : Set G)) := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    have hB_le : B ≤ Subgroup.centralizer (B : Set G) := by
      rw [hgen, Subgroup.closure_le]
      intro u hu v hv
      exact Subgroup.closure_induction (p := fun w _ ↦ Commute w u)
        (fun w hw ↦ (hcomm_gen u hu w hw).symm) (Commute.one_left u)
        (fun _ _ _ _ h1 h2 ↦ h1.mul_left h2) (fun _ _ h1 ↦ h1.inv_left) hv
    exact ⟨⟨fun a b ↦ Subtype.ext (hB_le b.property a.val a.property)⟩⟩
  have hBexp : Monoid.exponent ↥B ∣ p ^ s := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    have hB_le : B ≤
        { carrier := {y : G | y ∈ B ∧ y ^ (p ^ s) = 1}
          mul_mem' := fun {a b} ⟨haB, hap⟩ ⟨hbB, hbp⟩ ↦
            ⟨B.mul_mem haB hbB, by
              rw [Commute.mul_pow (comm_of_isMulCommutative haB hbB), hap, hbp, mul_one]⟩
          one_mem' := ⟨B.one_mem, one_pow _⟩
          inv_mem' := fun ⟨haB, hap⟩ ↦ ⟨B.inv_mem haB, by rw [inv_pow, hap, inv_one]⟩ :
          Subgroup G } := by
      refine sup_le
        (fun a ha ↦ ⟨Subgroup.mem_sup_left ha, pow_eq_one_of_exponent_dvd hAexp ha⟩) ?_
      rw [Subgroup.zpowers_le]
      exact ⟨Subgroup.mem_sup_right (Subgroup.mem_zpowers x), hxpow⟩
    exact fun b ↦ Subtype.ext (by simpa using (hB_le b.property).2)
  exact exists_normal_abelian_exponent_dvd_of_lt_abelian hG hs hAB hBexp

/-- **Alperin's theorem** (maximal normal abelian subgroup of exponent dividing `p ^ s`):
if `2 < p ^ s` and `A` is maximal among normal abelian subgroups of `G` of exponent dividing
`p ^ s`, then `Ω_s(C_G(A)) = A`. -/
theorem ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd
    [Finite G] [Fact p.Prime] (hG : IsPGroup p G) {s : ℕ} (hs : 2 < p ^ s)
    {A : Subgroup G}
    (hmax : Maximal
      (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ p ^ s) A) :
    (Subgroup.centralizer (A : Set G)).ohm p s = A := by
  rcases hmax.prop with ⟨hAnorm, hAcomm, hAexp⟩
  apply le_antisymm
  · rw [Subgroup.ohm_le_iff]
    intro x hxC hxpow
    by_contra hxA
    obtain ⟨W, hWnorm, hAW, hWcomm, _, hWexp⟩ :=
      exists_normal_abelian_exponent_dvd_of_exists_centralizer hG hs hAexp ⟨x, hxC, hxA, hxpow⟩
    exact hAW.not_ge (hmax.le_of_ge ⟨hWnorm, hWcomm, hWexp⟩ hAW.le)
  · intro a ha
    exact Subgroup.mem_ohm_of_pow_eq_one (fun b hb ↦ comm_of_isMulCommutative hb ha)
      (pow_eq_one_of_exponent_dvd hAexp ha)

/-- Variant of Alperin's theorem for a maximal normal abelian subgroup of exact exponent `p ^ s`:
if `2 < p ^ s` and `A` is maximal among normal abelian subgroups of `G` with
`Monoid.exponent A = p ^ s`, then `Ω_s(C_G(A)) = A`. -/
theorem ohm_centralizer_eq_of_maximal_normal_abelian_exponent_eq
    [Finite G] [Fact p.Prime] (hG : IsPGroup p G) {s : ℕ} (hs : 2 < p ^ s)
    {A : Subgroup G}
    (hmax : Maximal
      (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H = p ^ s) A) :
    (Subgroup.centralizer (A : Set G)).ohm p s = A := by
  refine ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd hG hs
    ⟨⟨hmax.prop.1, hmax.prop.2.1, hmax.prop.2.2 ▸ dvd_refl _⟩, ?_⟩
  rintro H ⟨hHnorm, hHcomm, hHexp⟩ hAH
  have hHeq : Monoid.exponent ↥H = p ^ s :=
    Nat.dvd_antisymm hHexp (hmax.prop.2.2 ▸ exponent_dvd_of_le hAH (dvd_refl _))
  exact hmax.le_of_ge ⟨hHnorm, hHcomm, hHeq⟩ hAH

/-! ### Berkovich's counting congruence -/

private lemma card_subtype_ne_one [Finite G] {S : Set G} (h1 : (1 : G) ∈ S) :
    Nat.card {x : ↥S // (x : G) ≠ 1} = Nat.card ↥S - 1 := by
  classical
  have : Fintype ↥S := Fintype.ofFinite _
  have h1card : Fintype.card {x : ↥S // (x : G) = 1} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨1, h1⟩, rfl⟩, fun x ↦ Subtype.ext (Subtype.ext x.property)⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, h1card]

/-- **Berkovich's theorem** (1998): if `G` is a finite `p`-group, `2 < p ^ k`, and `A < B` with
`B` abelian of exponent dividing `p ^ k`, then the number of abelian subgroups `T > A` of order
`p * |A|` and exponent dividing `p ^ k` is congruent to `1` modulo `p`. -/
theorem card_abelian_index_prime_exponent_dvd_modEq_one
    [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G) {k : ℕ} (hk : 2 < p ^ k)
    {A B : Subgroup G} [IsMulCommutative ↥B]
    (hAB : A < B) (hBexp : Monoid.exponent ↥B ∣ p ^ k) :
    Nat.card {T : Subgroup G | IsMulCommutative ↥T ∧ A < T ∧
      Nat.card ↥T = p * Nat.card ↥A ∧ Monoid.exponent ↥T ∣ p ^ k} ≡ 1 [MOD p] := by
  classical
  let C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hB_le_C : B ≤ C := fun b hb a ha ↦ comm_of_isMulCommutative (hAB.le ha) hb
  have hA_le_C : A ≤ C := hAB.le.trans hB_le_C
  let A_C : Subgroup ↥C := A.subgroupOf C
  have hAC_center : A_C ≤ Subgroup.center ↥C := fun a ha ↦
    Subgroup.mem_center_iff.mpr fun c ↦ Subtype.ext (c.property a.val ha).symm
  have : A_C.Normal := Subgroup.normal_of_le_center hAC_center
  have : IsMulCommutative ↥(B.subgroupOf C) := isMulCommutative_subgroupOf
  obtain ⟨N₀, hN₀norm, hAN₀, _, _, hN₀exp⟩ :=
    exists_normal_abelian_exponent_dvd_of_lt_abelian (hG.to_subgroup C) hk
      (subgroupOf_lt_of_lt hAB hB_le_C) (exponent_subgroupOf_dvd hBexp)
  obtain ⟨N, _, hAN_le, hNN₀, hNcard, hNcomm⟩ :=
    IsPGroup.exists_normal_step_commutator_le_of_lt (hG.to_subgroup C) hAN₀
  have hAN : A_C < N := lt_of_le_of_card_eq_prime_mul hAN_le hNcard
  obtain ⟨y, hyN, hyA⟩ : ∃ y : ↥C, y ∈ N ∧ y ∉ A_C := by
    by_contra hall; push Not at hall; exact hAN.ne (le_antisymm hAN_le hall)
  have hyp_mem : y ^ p ∈ A_C := pow_prime_mem_of_card_eq_prime_mul hAN_le hNcard hyN
  have hypk : y ^ (p ^ k) = 1 := pow_eq_one_of_exponent_dvd (exponent_dvd_of_le hNN₀ hN₀exp) hyN
  have hy_comm_mem : ∀ x : ↥C, ⁅y, x⁆ ∈ A_C := fun x ↦
    hNcomm (Subgroup.commutator_mem_commutator hyN (Subgroup.mem_top x))
  have hy_comm_pow_p : ∀ x : ↥C, ⁅y, x⁆ ^ p = 1 := fun x ↦ by
    rw [Commute.commutatorElement_pow_left
      (Subgroup.mem_center_iff.mp (hAC_center (hy_comm_mem x)) y) p]
    exact commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hAC_center hyp_mem) x).symm
  -- Pass to Q = C ⧸ A_C and define Sbar.
  let Q := ↥C ⧸ A_C
  let π : ↥C →* Q := QuotientGroup.mk' A_C
  let Sbar : Set Q := {q : Q | ∃ x : ↥C, π x = q ∧ x ^ p ∈ A_C ∧ x ^ (p ^ k) = 1}
  have hA_pow_k : ∀ a ∈ A_C, a ^ (p ^ k) = 1 := fun a ha ↦
    pow_eq_one_of_exponent_dvd (exponent_subgroupOf_dvd hBexp) (hAB.le ha)
  have hmem_Sbar_mk : ∀ x : ↥C, π x ∈ Sbar ↔ x ^ p ∈ A_C ∧ x ^ (p ^ k) = 1 := fun x ↦
    ⟨by
      rintro ⟨x', hx', hxp', hxpk'⟩
      have hdiff : x'⁻¹ * x ∈ A_C := by
        rw [← QuotientGroup.ker_mk' A_C, MonoidHom.mem_ker, map_mul, map_inv, hx', inv_mul_cancel]
      have hcomm : Commute x' (x'⁻¹ * x) := Subgroup.mem_center_iff.mp (hAC_center hdiff) x'
      rw [show x = x' * (x'⁻¹ * x) by simp, hcomm.mul_pow, hcomm.mul_pow]
      exact ⟨A_C.mul_mem hxp' (A_C.pow_mem hdiff p),
        by rw [hxpk', hA_pow_k _ hdiff, mul_one]⟩,
      fun h ↦ ⟨x, rfl, h.1, h.2⟩⟩
  -- Step A: Show p ∣ Nat.card ↥Sbar via the free action of ⟨π y⟩ on Sbar.
  let ybar : Q := π y
  have hybar_ne : ybar ≠ 1 := fun h ↦ hyA <| by
    rw [← QuotientGroup.ker_mk' A_C, MonoidHom.mem_ker]; exact h
  have hybar_pow : ybar ^ p = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hyp_mem
  have hybar_ord : orderOf ybar = p := orderOf_eq_prime_of_pow hybar_ne hybar_pow
  have hmul_ybar : ∀ q ∈ Sbar, ybar * q ∈ Sbar := by
    rintro q ⟨x, rfl, hxp, hxpk⟩
    have hEq : ybar * π x = π (x * y) := by
      rw [map_mul]; exact QuotientGroup.commute_mk_iff.mpr (hy_comm_mem x)
    rw [hEq, hmem_Sbar_mk]
    have hcx : Commute x ⁅y, x⁆ := Subgroup.mem_center_iff.mp (hAC_center (hy_comm_mem x)) x
    have hcy : Commute y ⁅y, x⁆ := Subgroup.mem_center_iff.mp (hAC_center (hy_comm_mem x)) y
    refine ⟨?_, ?_⟩
    · rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcx hcy]
      exact A_C.mul_mem (A_C.mul_mem hxp hyp_mem) (A_C.pow_mem (hy_comm_mem x) _)
    · rw [Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two hcx hcy,
        hxpk, hypk, one_mul, one_mul]
      rcases Nat.dvd_choose_of_lt_pow_factorization (n := p ^ k) (i := 2) (by decide)
        (by rwa [hp.out.factorization_pow, Finsupp.single_eq_same]) with ⟨t, ht⟩
      rw [ht, pow_mul, hy_comm_pow_p x, one_pow]
  have hpow_ybar : ∀ n : ℕ, ∀ q ∈ Sbar, ybar ^ n * q ∈ Sbar := fun n ↦ by
    induction n with
    | zero => intro q hq; simpa using hq
    | succ n ihn => intro q hq; rw [pow_succ', mul_assoc]; exact hmul_ybar _ (ihn q hq)
  let H_y : Subgroup Q := Subgroup.zpowers ybar
  have hHy_smul_mem : ∀ h : ↥H_y, ∀ q ∈ Sbar, (h : Q) * q ∈ Sbar := fun h q hq ↦ by
    rcases h.property with ⟨r, hr⟩
    dsimp only at hr
    have hmod : ybar ^ r = ybar ^ (r % (p : ℤ)).toNat := by
      have hp0 : (0 : ℤ) < p := Nat.cast_pos.mpr hp.out.pos
      have hdiv : r = (p : ℤ) * (r / p) + r % p := (Int.mul_ediv_add_emod r p).symm
      calc ybar ^ r
          = ybar ^ ((p : ℤ) * (r / p) + r % p) := by rw [← hdiv]
        _ = ybar ^ (r % (p : ℤ)) := by
            rw [zpow_add, zpow_mul, zpow_natCast, hybar_pow, one_zpow, one_mul]
        _ = ybar ^ (r % (p : ℤ)).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hp0.ne')]
    rw [← hr, hmod]
    exact hpow_ybar _ q hq
  let _ : MulAction ↥H_y ↥Sbar :=
    { smul := fun h q ↦ ⟨(h : Q) * q.val, hHy_smul_mem h q.val q.property⟩
      one_smul := fun q ↦ Subtype.ext (one_mul q.val)
      mul_smul := fun h₁ h₂ q ↦ Subtype.ext (mul_assoc (h₁ : Q) (h₂ : Q) q.val) }
  have hp_dvd_Sbar : p ∣ Nat.card ↥Sbar := by
    have : Fintype ↥H_y := Fintype.ofFinite _
    have : Fintype ↥Sbar := Fintype.ofFinite _
    have : Fintype (MulAction.orbitRel.Quotient ↥H_y ↥Sbar) := Fintype.ofFinite _
    have horbit : ∀ ω : MulAction.orbitRel.Quotient ↥H_y ↥Sbar,
        Fintype.card (MulAction.orbit ↥H_y (Quotient.out ω)) = p := fun ω ↦ by
      have hstab : Fintype.card ↥(MulAction.stabilizer ↥H_y (Quotient.out ω)) = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨1, fun g ↦ Subtype.ext (Subtype.ext <|
          mul_right_cancel ((congrArg Subtype.val g.property).trans (one_mul _).symm))⟩
      have heq := MulAction.card_orbit_mul_card_stabilizer_eq_card_group ↥H_y (Quotient.out ω)
      have hHy_card : Fintype.card ↥H_y = p := by
        rw [← Nat.card_eq_fintype_card]
        change Nat.card ↥(Subgroup.zpowers ybar) = p
        rw [Nat.card_zpowers, hybar_ord]
      rw [hstab, mul_one, hHy_card] at heq
      exact heq
    rw [Nat.card_eq_fintype_card,
      Fintype.card_congr (MulAction.selfEquivSigmaOrbits ↥H_y ↥Sbar), Fintype.card_sigma]
    simp_rw [horbit, Finset.sum_const, smul_eq_mul]
    exact dvd_mul_left p _
  -- Step B: Count Sbar = {1} ∪ Sbar' by fibers over the target set 𝒯.
  let 𝒯 : Set (Subgroup G) :=
    {T : Subgroup G | IsMulCommutative ↥T ∧ A < T ∧
      Nat.card ↥T = p * Nat.card ↥A ∧ Monoid.exponent ↥T ∣ p ^ k}
  let Sbar' : Set Q := {q : Q | q ∈ Sbar ∧ q ≠ 1}
  let Φ : Q → Subgroup G := fun q ↦ ((Subgroup.zpowers q).comap π).map C.subtype
  have hΦ_mem : ∀ q ∈ Sbar', Φ q ∈ 𝒯 := by
    rintro q ⟨⟨x, rfl, hxp, hxpk⟩, hq1⟩
    have hq_pow : (π x) ^ p = 1 := by
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hxp
    have hq_ord : orderOf (π x) = p := orderOf_eq_prime_of_pow hq1 hq_pow
    set Hq : Subgroup ↥C := (Subgroup.zpowers (π x)).comap π
    have hAC_le_Hq : A_C ≤ Hq := fun a ha ↦ by
      have hπa : π a = 1 := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact ha
      change π a ∈ Subgroup.zpowers (π x)
      rw [hπa]; exact Subgroup.one_mem _
    have hHq_card : Nat.card ↥Hq = p * Nat.card ↥A_C := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A_C.subgroupOf Hq)
      let φ : ↥Hq →* Subgroup.zpowers (π x) :=
        MonoidHom.codRestrict (π.comp Hq.subtype) _ fun z ↦ z.property
      have hsurj : Function.Surjective φ := fun ⟨u, hu⟩ ↦ by
        obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective A_C u; exact ⟨⟨z, hu⟩, rfl⟩
      have hker : φ.ker = A_C.subgroupOf Hq := by
        ext z
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change π z.val = 1 ↔ z.val ∈ A_C
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
      rw [hker, Nat.card_zpowers, hq_ord] at heq
      rw [heq, natCard_subgroupOf_eq hAC_le_Hq] at hmul
      exact hmul
    have hΦ_card : Nat.card ↥(Φ (π x)) = p * Nat.card ↥A := by
      rw [show Φ (π x) = Hq.map C.subtype from rfl, natCard_map_subtype, hHq_card,
        natCard_subgroupOf_eq hA_le_C]
    have hA_le_Φ : A ≤ Φ (π x) := fun a ha ↦ ⟨⟨a, hA_le_C ha⟩, hAC_le_Hq ha, rfl⟩
    have hHq_comm : IsMulCommutative ↥Hq :=
      isMulCommutative_of_central_index_prime hAC_le_Hq
        (fun z _ a ha ↦ (Subgroup.mem_center_iff.mp (hAC_center ha) z).symm) hHq_card
    have hΦ_comm : IsMulCommutative ↥(Φ (π x)) := ⟨⟨fun u v ↦ by
      rcases u.property with ⟨a, ha, hau⟩; rcases v.property with ⟨b, hb, hbv⟩
      apply Subtype.ext
      simpa [← hau, ← hbv] using congrArg Subtype.val (comm_of_isMulCommutative ha hb)⟩⟩
    have hΦ_exp : Monoid.exponent ↥(Φ (π x)) ∣ p ^ k := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨_, z, ⟨r, hr⟩, rfl⟩
      dsimp only at hr
      apply Subtype.ext
      change (z : G) ^ (p ^ k) = 1
      suffices h : z ^ (p ^ k) = 1 by simpa using congrArg Subtype.val h
      have hdiff : (x ^ r)⁻¹ * z ∈ A_C := by
        rw [← QuotientGroup.ker_mk' A_C, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hr,
          inv_mul_cancel]
      have hcomm : Commute (x ^ r) ((x ^ r)⁻¹ * z) :=
        Subgroup.mem_center_iff.mp (hAC_center hdiff) (x ^ r)
      rw [show z = x ^ r * ((x ^ r)⁻¹ * z) by simp, hcomm.mul_pow, ← zpow_natCast, ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast, hxpk, one_zpow, hA_pow_k _ hdiff, mul_one]
    exact ⟨hΦ_comm, lt_of_le_of_card_eq_prime_mul hA_le_Φ hΦ_card, hΦ_card, hΦ_exp⟩
  -- For each T ∈ 𝒯, the fiber {q ∈ Sbar' | Φ q = T} has cardinality p - 1.
  have hfiber_card : ∀ T : ↥𝒯, Nat.card {q : ↥Sbar' | Φ q.val = T.val} = p - 1 := by
    rintro ⟨T, hTcomm, hAT, hTcard, hTexp⟩
    have hT_le_C : T ≤ C := fun t ht a ha ↦ comm_of_isMulCommutative (hAT.le ha) ht
    set T_C : Subgroup ↥C := T.subgroupOf C
    have hAC_le_TC : A_C ≤ T_C := Subgroup.subgroupOf_mono C hAT.le
    set Q_T : Subgroup Q := T_C.map π
    have hQT_card : Nat.card ↥Q_T = p := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A_C.subgroupOf T_C)
      rw [natCard_subgroupOf_eq hAC_le_TC, natCard_subgroupOf_eq hT_le_C,
        natCard_subgroupOf_eq hA_le_C, hTcard] at hmul
      have hquot : Nat.card (↥T_C ⧸ A_C.subgroupOf T_C) = p :=
        Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm
      let φ : ↥T_C →* Q_T :=
        MonoidHom.codRestrict (π.comp T_C.subtype) Q_T fun z ↦ ⟨z.val, z.property, rfl⟩
      have hsurj : Function.Surjective φ := by rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
      have hker : φ.ker = A_C.subgroupOf T_C := by
        ext z
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change π z.val = 1 ↔ z.val ∈ A_C
        rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
      rw [hker, hquot] at heq; exact heq.symm
    have hQT_pow : ∀ u : ↥Q_T, (u : Q) ^ p = 1 := fun u ↦ by
      have h := congrArg Subtype.val (pow_natCard_eq_one u)
      rw [Subgroup.coe_pow, OneMemClass.coe_one, hQT_card] at h
      exact h
    have hTC_map : T_C.map C.subtype = T := by
      ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hT_le_C hx⟩, hx, rfl⟩⟩
    have hbij : {q : ↥Sbar' | Φ q.val = T} ≃ {u : ↥Q_T // (u : Q) ≠ 1} :=
      { toFun := fun q ↦ ⟨⟨q.val.val, by
          have hHq_eq : (Subgroup.zpowers q.val.val).comap π = T_C :=
            Subgroup.map_injective Subtype.val_injective (q.property.trans hTC_map.symm)
          have hmem : q.val.val ∈ ((Subgroup.zpowers q.val.val).comap π).map π := by
            rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective A_C)]
            exact Subgroup.mem_zpowers q.val.val
          rwa [hHq_eq] at hmem⟩, q.val.property.2⟩
        invFun := fun u ↦ ⟨⟨u.val.val, by
          rcases u.val.property with ⟨z, hz, hzq⟩
          refine ⟨⟨z, hzq, ?_, ?_⟩, u.property⟩
          · have hpow := hQT_pow u.val
            rwa [← hzq, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hpow
          · exact Subtype.ext (by simpa using pow_eq_one_of_exponent_dvd hTexp hz)⟩, by
          have hu_ord : orderOf (u.val : Q) = p :=
            orderOf_eq_prime_of_pow u.property (hQT_pow u.val)
          have hzeq : Subgroup.zpowers (u.val : Q) = Q_T :=
            Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr u.val.property)
              (by rw [Nat.card_zpowers, hu_ord, hQT_card])
          change ((Subgroup.zpowers (u.val : Q)).comap π).map C.subtype = T
          rw [hzeq, Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk']), hTC_map]⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [Nat.card_congr hbij]
    exact (card_subtype_ne_one (S := (Q_T : Set Q)) Q_T.one_mem).trans (by rw [← hQT_card]; rfl)
  -- Combine fiber count with p ∣ Nat.card ↥Sbar.
  have hSbar'_card : Nat.card ↥Sbar' = (p - 1) * Nat.card ↥𝒯 := by
    have : Fintype ↥Sbar' := Fintype.ofFinite _
    have : Fintype ↥𝒯 := Fintype.ofFinite _
    let f : ↥Sbar' → ↥𝒯 := fun q ↦ ⟨Φ q.val, hΦ_mem q.val q.property⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hterm : ∀ T : ↥𝒯, ({q ∈ (Finset.univ : Finset ↥Sbar') | f q = T}).card = p - 1 :=
      fun T ↦ by
      have hT := hfiber_card T
      rw [Nat.card_eq_fintype_card] at hT
      rw [← hT, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun q ↦
            ⟨q.val, by simpa [f, Subtype.ext_iff] using (Finset.mem_filter.mp q.property).2⟩
          invFun := fun q ↦
            ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext q.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hSbar_card : Nat.card ↥Sbar = 1 + (p - 1) * Nat.card ↥𝒯 := by
    have h1_mem : (1 : Q) ∈ Sbar := ⟨1, map_one π, by simp, one_pow _⟩
    have heq : ↥Sbar' ≃ {q : ↥Sbar // (q : Q) ≠ 1} :=
      { toFun := fun q ↦ ⟨⟨q.val, q.property.1⟩, q.property.2⟩
        invFun := fun q ↦ ⟨q.val.val, q.val.property, q.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hne : Nat.card ↥Sbar' = Nat.card ↥Sbar - 1 := by
      rw [Nat.card_congr heq, card_subtype_ne_one h1_mem]
    have hpos : 0 < Nat.card ↥Sbar := by
      have : Nonempty ↥Sbar := ⟨⟨1, h1_mem⟩⟩
      exact Nat.card_pos
    omega
  rw [hSbar_card] at hp_dvd_Sbar
  have hZ : ((Nat.card ↥𝒯 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    have h0 : ((1 + (p - 1) * Nat.card ↥𝒯 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_Sbar
    have hsub : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.out.one_lt.le, ZMod.natCast_self, Nat.cast_one, zero_sub]
    push_cast at h0
    rw [hsub, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h0
    simpa using h0.symm
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hZ

/-! ### Rank and automorphism group $p$-part bounds -/

/-- If `G` is a finite `p`-group of order `p ^ r`, then `Group.rank G ≤ r`. -/
theorem rank_le_of_natCard_eq_pow [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G)
    {r : ℕ} (hcard : Nat.card G = p ^ r) : Group.rank G ≤ r := by
  have hmul := Subgroup.card_mul_index (frattini G)
  rw [hG.index_frattini_eq_pow_rank, hcard] at hmul
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp ⟨Nat.card ↥(frattini G), by linarith⟩

/-- If `A` is a finite abelian `p`-group of order `p ^ r` and exponent `p ^ s`, then
`s ≤ r` and `Group.rank A ≤ r - s + 1`. -/
theorem rank_le_sub_add_one_of_exponent_eq_pow [Finite G] [hp : Fact p.Prime]
    [hGcomm : IsMulCommutative G] (hG : IsPGroup p G) {r s : ℕ}
    (hcard : Nat.card G = p ^ r) (hexp : Monoid.exponent G = p ^ s) :
    s ≤ r ∧ Group.rank G ≤ r - s + 1 := by
  have hs_le : s ≤ r := by
    have hdvd : Monoid.exponent G ∣ Nat.card G :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr pow_natCard_eq_one
    rw [hexp, hcard] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  refine ⟨hs_le, ?_⟩
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hGcomm.is_comm.comm }
  obtain ⟨x, hx⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
  rw [hexp] at hx
  let X : Subgroup G := Subgroup.zpowers x
  let Q := G ⧸ X
  have hQcard : Nat.card Q = p ^ (r - s) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup X
    rw [hcard, Nat.card_zpowers, hx,
      show p ^ r = p ^ (r - s) * p ^ s by rw [← pow_add, Nat.sub_add_cancel hs_le]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos s) hmul.symm
  have hQrank : Group.rank Q ≤ r - s := rank_le_of_natCard_eq_pow (hG.to_quotient X) hQcard
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec Q
  let lift : Q → G := Function.surjInv (QuotientGroup.mk'_surjective X)
  classical
  let T : Finset G := insert x (S.image lift)
  have hTgen : Subgroup.closure (T : Set G) = ⊤ := by
    let H : Subgroup G := Subgroup.closure (T : Set G)
    have hX_le : X ≤ H := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp [T]))
    have hmap_top : H.map (QuotientGroup.mk' X) = ⊤ := by
      rw [eq_top_iff, ← hSgen, Subgroup.closure_le]
      intro q hq
      exact ⟨lift q,
        Subgroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lift hq))),
        Function.surjInv_eq _ q⟩
    rw [eq_top_iff]
    intro g _
    rcases (hmap_top.symm ▸ Subgroup.mem_top _ : QuotientGroup.mk' X g ∈ H.map _) with
      ⟨h, hh, hhg⟩
    have hdiff : h⁻¹ * g ∈ X := by
      rw [← QuotientGroup.ker_mk' X, MonoidHom.mem_ker, map_mul, map_inv, hhg, inv_mul_cancel]
    exact (show g = h * (h⁻¹ * g) by simp) ▸ H.mul_mem hh (hX_le hdiff)
  calc Group.rank G ≤ T.card := Group.rank_le hTgen
    _ ≤ (S.image lift).card + 1 := Finset.card_insert_le _ _
    _ ≤ S.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = Group.rank Q + 1 := by rw [hScard]
    _ ≤ r - s + 1 := Nat.add_le_add_right hQrank 1

/-- Exact `p`-adic valuation of `|GL_d(ZMod p)|`:
`2 * (Nat.card (GL (Fin d) (ZMod p))).factorization p = d * (d - 1)`. -/
theorem two_mul_factorization_gl_eq {p : ℕ} [hp : Fact p.Prime] (d : ℕ) :
    2 * (Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p))).factorization p = d * (d - 1) := by
  have hcard : Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) =
      ∏ i : Fin d, (p ^ d - p ^ (i : ℕ)) := by
    simpa [Nat.card_zmod] using Matrix.card_GL_field (n := d) (𝔽 := ZMod p)
  rw [hcard]
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin d)), p ^ d - p ^ (i : ℕ) ≠ 0 := fun i _ ↦ by
    have := Nat.pow_lt_pow_right hp.out.one_lt i.isLt; omega
  rw [Nat.factorization_prod_apply hne]
  have hterm : ∀ i : Fin d, (p ^ d - p ^ (i : ℕ)).factorization p = i.val := fun i ↦ by
    have hsub : p ^ d - p ^ (i : ℕ) = p ^ (i : ℕ) * (p ^ (d - i.val) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
    have hcop_ne : p ^ (d - i.val) - 1 ≠ 0 := by
      have := one_lt_pow₀ hp.out.one_lt (show d - i.val ≠ 0 by omega); omega
    have hnot_dvd : ¬ p ∣ p ^ (d - i.val) - 1 := fun hdvd ↦ hp.out.not_dvd_one <|
      (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.out.pos)
        (dvd_pow_self p (by omega))).mp hdvd
    rw [hsub, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hcop_ne,
      add_apply, hp.out.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) d, mul_comm, Finset.sum_range_id_mul_two]

/-- Hall's automorphism `p`-part bound: if `G` is a finite `p`-group of order `p ^ r` and rank
`d = Group.rank G`, then `2 * (Nat.card (MulAut G)).factorization p ≤ d * (2 * r - d - 1)`. -/
theorem two_mul_factorization_mulAut_le [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G)
    {r : ℕ} (hcard : Nat.card G = p ^ r) :
    2 * (Nat.card (MulAut G)).factorization p ≤ Group.rank G * (2 * r - Group.rank G - 1) := by
  set d : ℕ := Group.rank G
  have hd_le : d ≤ r := rank_le_of_natCard_eq_pow hG hcard
  have hfratt_card : Nat.card ↥(frattini G) = p ^ (r - d) := by
    have hmul := Subgroup.card_mul_index (frattini G)
    rw [hG.index_frattini_eq_pow_rank, hcard,
      show p ^ r = p ^ (r - d) * p ^ d by rw [← pow_add, Nat.sub_add_cancel hd_le]] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos d) hmul
  have hdvd : Nat.card (MulAut G) ∣
      (p ^ (r - d)) ^ d * Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
    simpa [d, hfratt_card] using hG.natCard_mulAut_dvd
  have hgl_pos : 0 < Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := Nat.card_pos
  have hrhs_ne : (p ^ (r - d)) ^ d * Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)) hgl_pos.ne'
  have hfac_le : (Nat.card (MulAut G)).factorization p ≤
      ((p ^ (r - d)) ^ d * Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p))).factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.card_pos (α := MulAut G)).ne' hrhs_ne).mpr hdvd p
  rw [Nat.factorization_mul (pow_ne_zero _ (pow_ne_zero _ hp.out.ne_zero)) hgl_pos.ne',
    add_apply, ← pow_mul, hp.out.factorization_pow, Finsupp.single_eq_same] at hfac_le
  have h2le : 2 * (Nat.card (MulAut G)).factorization p ≤
      2 * ((r - d) * d) + d * (d - 1) := by
    have hgl := two_mul_factorization_gl_eq (p := p) d
    omega
  refine h2le.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · rw [hd0]; simp
  · rw [show 2 * r - d - 1 = 2 * (r - d) + (d - 1) by omega, mul_add]
    ring

end IsPGroup

end
