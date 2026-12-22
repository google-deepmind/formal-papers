module

public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarQuaternion

/-!
# Derived Length Bounds and Non-Central Prime-Order Elements in Low-Exponent $p$-Groups

This module establishes the classical low-exponent derived length bounds of Philip Hall for finite
$p$-groups via Burnside–Alperin's large abelian normal subgroup theorem, together with the existence
of non-central elements of order $p$ in non-abelian groups of order $p^3$ (and the quaternion
exception for $p = 2$, $|G| = 8$).

1. **Orders dividing $p^2$**: every group $G$ with $|G| \mid p^2$ ($p$ prime) is commutative, hence
   solvable of derived length at most $1$.
2. **Philip Hall's bound for exponents $a \le 5$**: every group $G$ of order $p^a$ ($p$ prime) with
   $a \le 5$ is metabelian, i.e., has derived length at most $2$. Indeed, Burnside–Alperin yields
   a normal abelian subgroup $A \trianglelefteq G$ of order $p^k$ with $2a \le k(k + 1)$, which
   for $a \le 5$ forces $a - k \le 2$; thus $|G / A| = p^{a - k} \mid p^2$, so $G / A$ is abelian
   and $[G, G] \le A$ is abelian.
3. **Non-central elements of order $p$ in non-abelian groups of order $p^3$**:
   - When $p$ is an odd prime, every non-abelian group $G$ of order $p^3$ has nilpotency class $2$
     and $(x y)^p = x^p y^p$ for all $x, y \in G$, guaranteeing an element $x \notin Z(G)$ of
     order $p$.
   - When $p = 2$ and $|G| = 8$, either $G$ admits a non-central involution $x \notin Z(G)$ of
     order $2$ (as in $D_8$), or every involution is central, forcing $G$ to have a unique
     involution and hence $Q_8 \simeq^* G$.
4. **Concrete witnesses**: $D_8$ (`DihedralGroup 4`) has order $8$, derived length $2$, and a
   non-central involution; $D_{32}$ (`DihedralGroup 16`) attains derived length $2$ at the
   boundary exponent $a = 5$; $Q_8$ (`QuaternionGroup 2`) has order $8$, derived length $2$, and
   every element of order $2$ lies in its center.

## Main declarations

- `IsPGroup.derivedLength_le_one_of_natCard_dvd_sq`: `Nat.card G ∣ p ^ 2 → derivedLength G ≤ 1`.
- `IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five`: Philip Hall's bound
  `Nat.card G = p ^ a → a ≤ 5 → derivedLength G ≤ 2`.
- `IsPGroup.exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube`: existence of
  $x \notin Z(G)$ with $\mathrm{ord}(x) = p$ for non-abelian $G$ of order $p^3$ ($p$ odd).
- `IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight`: dichotomy for
  non-abelian groups of order $8$ between a non-central involution and $Q_8 \simeq^* G$.
- `DihedralGroup.derivedLength_four`, `DihedralGroup.exists_noncentral_orderOf_eq_two_four`,
  `DihedralGroup.derivedLength_sixteen`, `QuaternionGroup.derivedLength_two`,
  `QuaternionGroup.forall_orderOf_eq_two_mem_center_two`: concrete witnesses.

## References

* Maria Loukaki, *Groups with 5 nontrivial conjugacy classes of non self-normalizing subgroups
  are solvable*, arXiv:2502.14480 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace IsPGroup

section LowExponentDerived

private lemma isMulCommutative_of_natCard_dvd_sq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G ∣ p ^ 2) : IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hp.ne_zero) hcard)
  obtain ⟨k, hk_le, hk_card⟩ := (Nat.dvd_prime_pow hp).mp hcard
  interval_cases k
  · have : Subsingleton G :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hk_card, pow_zero])
    infer_instance
  · have : IsCyclic G := isCyclic_of_prime_card (p := p) (by simpa using hk_card)
    infer_instance
  · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hk_card

/-- A finite group whose order divides $p^2$ ($p$ prime) is commutative, hence has derived length
at most $1$. -/
theorem derivedLength_le_one_of_natCard_dvd_sq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G ∣ p ^ 2) :
    TauCeti.derivedLength G ≤ 1 := by
  have : IsMulCommutative G := isMulCommutative_of_natCard_dvd_sq hp hcard
  exact Group.derivedLength_le_one_iff_isMulCommutative.mpr inferInstance

/-- **Philip Hall's low-exponent derived length bound**: every group $G$ of order $p^a$ ($p$ prime)
with $a \le 5$ is metabelian, satisfying $\mathrm{derivedLength}(G) \le 2$. -/
theorem derivedLength_le_two_of_natCard_eq_pow_le_five {G : Type*} [Group G] {p a : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ a) (ha : a ≤ 5) :
    TauCeti.derivedLength G ≤ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, k, hAnorm, hAcomm, _, hAk, hquad⟩ :=
    IsPGroup.exists_normal_isMulCommutative_natCard_eq_pow_two_mul_le hcard
  have hk_le : k ≤ a := by
    have hdvd : p ^ k ∣ p ^ a := by
      rw [← hAk, ← hcard]
      exact Subgroup.card_subgroup_dvd_card A
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hsub_le : a - k ≤ 2 := by
    interval_cases a <;> interval_cases k <;> omega
  have hQ_card : Nat.card (G ⧸ A) = p ^ (a - k) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hcard, hAk] at hmul
    have hsplit : p ^ a = p ^ (a - k) * p ^ k := by rw [← pow_add, Nat.sub_add_cancel hk_le]
    rw [hsplit] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) hmul.symm
  have hQ_dvd : Nat.card (G ⧸ A) ∣ p ^ 2 := by
    rw [hQ_card]
    exact pow_dvd_pow p hsub_le
  have hQ_comm : IsMulCommutative (G ⧸ A) := isMulCommutative_of_natCard_dvd_sq hp hQ_dvd
  have hcomm_le : commutator G ≤ A :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm
  have hcomm_comm : IsMulCommutative (commutator G) :=
    .of_comm fun x y ↦ Subtype.ext <| by
      simpa using congrArg (fun z : A ↦ (z : G))
        (hAcomm.is_comm.comm ⟨x.val, hcomm_le x.property⟩ ⟨y.val, hcomm_le y.property⟩)
  have hmeta : Group.IsMetabelian G :=
    Group.isMetabelian_iff_isMulCommutative_commutator.mpr hcomm_comm
  exact Group.derivedLength_le_two_iff_isMetabelian.mpr hmeta

end LowExponentDerived

section CubeStructure

private lemma center_and_quotient_of_natCard_eq_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ 3) (hnonab : ¬ IsMulCommutative G) :
    Nat.card (Subgroup.center G) = p ∧
      Nat.card (G ⧸ Subgroup.center G) = p ^ 2 ∧
      ¬ IsCyclic (G ⧸ Subgroup.center G) ∧
      (∀ x : G, x ^ p ∈ Subgroup.center G) ∧
      commutator G ≤ Subgroup.center G := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  obtain ⟨c, hc_pos, hc_card⟩ := IsPGroup.card_center_eq_prime_pow hcard (by decide)
  have hc_le : c ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp <| by
    rw [← hc_card, ← hcard]
    exact Subgroup.card_subgroup_dvd_card _
  have hQ_card_pow : Nat.card (G ⧸ Subgroup.center G) = p ^ (3 - c) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    rw [hcard, hc_card] at hmul
    have hsplit : p ^ 3 = p ^ (3 - c) * p ^ c := by rw [← pow_add, Nat.sub_add_cancel hc_le]
    rw [hsplit] at hmul
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos c) hmul.symm
  have hc_eq : c = 1 := by
    by_contra hne
    have hge2 : 2 ≤ c := by omega
    have hdvd : Nat.card (G ⧸ Subgroup.center G) ∣ p := by
      rw [hQ_card_pow]
      simpa using pow_dvd_pow p (by omega : 3 - c ≤ 1)
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_card_dvd_prime hdvd
    exact hnonab (isMulCommutative_of_isCyclic_quotient_center_self G)
  have hZ_card : Nat.card (Subgroup.center G) = p := by rw [hc_card, hc_eq, pow_one]
  have hQ_card : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
    rw [hQ_card_pow, hc_eq]
  have hQ_not_cyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦
    hnonab (isMulCommutative_of_isCyclic_quotient_center_self G)
  have hpow_mem : ∀ x : G, x ^ p ∈ Subgroup.center G := by
    intro x
    let q : G ⧸ Subgroup.center G := x
    have hord_dvd : orderOf q ∣ p ^ 2 := by
      rw [← hQ_card]
      exact orderOf_dvd_natCard q
    obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    have hm_ne2 : m ≠ 2 := by
      intro hm2
      rw [hm2, ← hQ_card] at hm_eq
      exact hQ_not_cyc (isCyclic_of_orderOf_eq_card q hm_eq)
    have hq_pow : q ^ p = 1 := by
      have hdvd_p : orderOf q ∣ p := by
        rw [hm_eq]
        simpa using pow_dvd_pow p (by omega : m ≤ 1)
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_p
    exact (QuotientGroup.eq_one_iff (x ^ p)).mp (by simpa [q] using hq_pow)
  have hQ_comm : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ_card
  have hcomm_le : commutator G ≤ Subgroup.center G :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQ_comm
  exact ⟨hZ_card, hQ_card, hQ_not_cyc, hpow_mem, hcomm_le⟩

private lemma exists_notMem_of_ne_top {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ x : G, x ∉ H := by
  by_contra h
  push Not at h
  exact hH (le_antisymm le_top fun x _ ↦ h x)

open scoped commutatorElement in
private lemma mul_pow_eq_pow_mul_pow_mul_commutator_choose_two {G : Type*} [Group G]
    (hcomm : commutator G ≤ Subgroup.center G) (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  let c : G := ⁅y, x⁆
  have hc_mem : c ∈ Subgroup.center G :=
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
  have hc_x : Commute c x := (Subgroup.mem_center_iff.mp hc_mem x).symm
  have hc_y : Commute c y := (Subgroup.mem_center_iff.mp hc_mem y).symm
  have hyx : y * x = x * y * c := by
    have hc_def : c = y * x * y⁻¹ * x⁻¹ := commutatorElement_def y x
    have h1 : c * x * y = y * x := by
      rw [hc_def]
      group
    rw [← h1, hc_x.eq, mul_assoc, hc_y.eq, ← mul_assoc]
  have hynx : ∀ k : ℕ, y ^ k * x = x * y ^ k * c ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        y ^ (k + 1) * x = y ^ k * (y * x) := by rw [pow_succ, mul_assoc]
        _ = y ^ k * (x * y * c) := by rw [hyx]
        _ = (y ^ k * x) * y * c := by simp only [mul_assoc]
        _ = x * y ^ k * (c ^ k * y) * c := by rw [ih]; simp only [mul_assoc]
        _ = x * y ^ k * (y * c ^ k) * c := by rw [(hc_y.pow_left k).eq]
        _ = x * y ^ (k + 1) * c ^ (k + 1) := by
          rw [pow_succ y k, pow_succ c k]
          simp only [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    have hc_xy : Commute (c ^ n.choose 2) (x * y) :=
      (hc_x.mul_right hc_y).pow_left (n.choose 2)
    calc
      (x * y) ^ (n + 1) = (x * y) ^ n * (x * y) := pow_succ (x * y) n
      _ = x ^ n * y ^ n * (c ^ n.choose 2 * (x * y)) := by
        rw [ih]
        dsimp only [c]
        simp only [mul_assoc]
      _ = x ^ n * (y ^ n * x) * y * c ^ n.choose 2 := by
        rw [hc_xy.eq]
        simp only [mul_assoc]
      _ = x ^ n * (x * y ^ n * c ^ n) * y * c ^ n.choose 2 := by rw [hynx n]
      _ = x ^ (n + 1) * y ^ n * (c ^ n * y) * c ^ n.choose 2 := by
        rw [pow_succ x n]
        simp only [mul_assoc]
      _ = x ^ (n + 1) * y ^ n * (y * c ^ n) * c ^ n.choose 2 := by rw [(hc_y.pow_left n).eq]
      _ = x ^ (n + 1) * y ^ (n + 1) * c ^ (n + 1).choose 2 := by
        have hch : (n + 1).choose 2 = n + n.choose 2 := by
          rw [Nat.choose_succ_succ n 1, Nat.choose_one_right n]
        rw [pow_succ y n, hch, pow_add c n (n.choose 2)]
        dsimp only [c]
        simp only [mul_assoc]

open scoped commutatorElement in
/-- Every non-abelian group $G$ of order $p^3$ for an odd prime $p$ contains a non-central element
of order $p$. -/
theorem exists_noncentral_orderOf_eq_prime_of_natCard_eq_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (hcard : Nat.card G = p ^ 3) (hnonab : ¬ IsMulCommutative G) :
    ∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 3 hp.ne_zero)
  obtain ⟨hZ_card, hQ_card, _, hpow_mem, hcomm_le⟩ :=
    center_and_quotient_of_natCard_eq_cube hp hcard hnonab
  have hmul_pow : ∀ a b : G, (a * b) ^ p = a ^ p * b ^ p := by
    intro a b
    rw [mul_pow_eq_pow_mul_pow_mul_commutator_choose_two hcomm_le a b p]
    have hc_mem : ⁅b, a⁆ ∈ Subgroup.center G :=
      hcomm_le (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top a))
    have hc_pow : ⁅b, a⁆ ^ p = 1 := by
      have hc_ord : orderOf (⟨⁅b, a⁆, hc_mem⟩ : Subgroup.center G) ∣ p := by
        rw [← hZ_card]
        exact orderOf_dvd_natCard _
      exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hc_ord)
    have hp_odd : Odd p := hp.odd_of_ne_two hodd
    have hchoose_dvd : p ∣ p.choose 2 := by
      obtain ⟨k, rfl⟩ := hp_odd
      rw [Nat.choose_two_right, show 2 * k + 1 - 1 = 2 * k by omega,
        mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
      exact dvd_mul_right _ k
    obtain ⟨m, hm⟩ := hchoose_dvd
    rw [hm, pow_mul, hc_pow, one_pow, mul_one]
  have hZ_ne_top : Subgroup.center G ≠ ⊤ := by
    intro htop
    exact hnonab (Subgroup.center_eq_top_iff.mp htop)
  obtain ⟨y, hy_not⟩ := exists_notMem_of_ne_top hZ_ne_top
  by_cases hyp : y ^ p = 1
  · refine ⟨y, hy_not, orderOf_eq_prime hyp ?_⟩
    intro hy1
    exact hy_not (hy1 ▸ (Subgroup.center G).one_mem)
  · have hy_p_mem : y ^ p ∈ Subgroup.center G := hpow_mem y
    have hzp_eq_Z : Subgroup.zpowers (⟨y ^ p, hy_p_mem⟩ : Subgroup.center G) = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, hZ_card]
      have hord_dvd : orderOf (⟨y ^ p, hy_p_mem⟩ : Subgroup.center G) ∣ p := by
        have hdvd := orderOf_dvd_natCard (⟨y ^ p, hy_p_mem⟩ : Subgroup.center G)
        rwa [hZ_card] at hdvd
      have hne1 : (⟨y ^ p, hy_p_mem⟩ : Subgroup.center G) ≠ 1 :=
        fun h ↦ hyp (congrArg Subtype.val h)
      exact ((hp.dvd_iff_eq (orderOf_eq_one_iff.not.mpr hne1)).mp hord_dvd).symm
    let qy : G ⧸ Subgroup.center G := y
    have hqy_ne : qy ≠ 1 := fun h ↦ hy_not ((QuotientGroup.eq_one_iff y).mp h)
    have hqy_pow : qy ^ p = 1 := by
      simpa [qy] using (QuotientGroup.eq_one_iff (y ^ p)).mpr hy_p_mem
    have hqy_ord : orderOf qy = p := orderOf_eq_prime hqy_pow hqy_ne
    have hH_ne_top : Subgroup.zpowers qy ≠ ⊤ := by
      intro htop
      have hc := congrArg (fun H : Subgroup (G ⧸ Subgroup.center G) ↦ Nat.card H) htop
      rw [Nat.card_zpowers, hqy_ord, Subgroup.card_top, hQ_card] at hc
      have hlt : p < p ^ 2 := by nlinarith [hp.one_lt]
      omega
    obtain ⟨qx, hqx_not⟩ := exists_notMem_of_ne_top hH_ne_top
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qx
    have hxp_inv : (⟨x ^ p, hpow_mem x⟩ : Subgroup.center G)⁻¹ ∈
        Submonoid.powers (⟨y ^ p, hy_p_mem⟩ : Subgroup.center G) := by
      rw [mem_powers_iff_mem_zpowers, hzp_eq_Z]
      exact Subgroup.mem_top _
    obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp hxp_inv
    have hm_val : (y ^ p) ^ m = (x ^ p)⁻¹ := congrArg Subtype.val hm
    refine ⟨x * y ^ m, ?_, ?_⟩
    · intro hw
      have hq_eq : (x : G ⧸ Subgroup.center G) = qy ^ (-(m : ℤ)) := by
        have h1 : (x : G ⧸ Subgroup.center G) * qy ^ (m : ℤ) = 1 := by
          have hq : ((x * y ^ m : G) : G ⧸ Subgroup.center G) = 1 :=
            (QuotientGroup.eq_one_iff _).mpr hw
          simpa [qy] using hq
        exact (eq_inv_of_mul_eq_one_left h1).trans (zpow_neg qy m).symm
      exact hqx_not (hq_eq ▸ Subgroup.zpow_mem_zpowers qy _)
    · have hw_pow : (x * y ^ m) ^ p = 1 := by
        rw [hmul_pow, ← pow_mul, mul_comm m p, pow_mul, hm_val, mul_inv_cancel]
      have hw_ne1 : x * y ^ m ≠ 1 := by
        intro hw1
        apply hqx_not
        have h1 : (x : G ⧸ Subgroup.center G) * qy ^ (m : ℤ) = 1 := by
          have hq : ((x * y ^ m : G) : G ⧸ Subgroup.center G) = 1 := by
            rw [hw1, QuotientGroup.mk_one]
          simpa [qy] using hq
        have h2 := eq_inv_of_mul_eq_one_left h1
        rw [← zpow_neg] at h2
        exact h2 ▸ Subgroup.zpow_mem_zpowers qy _
      exact orderOf_eq_prime hw_pow hw_ne1

/-- Every non-abelian group $G$ of order $8$ either possesses a non-central element of order $2$ or
is isomorphic to the quaternion group $Q_8$ (`QuaternionGroup 2`). -/
theorem exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnonab : ¬ IsMulCommutative G) :
    (∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = 2) ∨ Nonempty (QuaternionGroup 2 ≃* G) := by
  by_cases hex : ∃ x : G, x ∉ Subgroup.center G ∧ orderOf x = 2
  · exact Or.inl hex
  push Not at hex
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hG2 : IsPGroup 2 G := IsPGroup.of_card (n := 3) (by rw [hcard]; decide)
  have hcard_cube : Nat.card G = 2 ^ 3 := by rw [hcard]; decide
  obtain ⟨hZ_card, -⟩ := center_and_quotient_of_natCard_eq_cube Nat.prime_two hcard_cube hnonab
  have huniq : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x = y := by
    intro x y hx hy
    have hxZ : x ∈ Subgroup.center G := by by_contra hnx; exact hex x hnx hx
    have hyZ : y ∈ Subgroup.center G := by by_contra hny; exact hex y hny hy
    have hxz : (⟨x, hxZ⟩ : Subgroup.center G) ≠ 1 := fun h ↦ by
      have hx1 : x = 1 := congrArg Subtype.val h
      rw [hx1, orderOf_one] at hx
      omega
    have hyz : (⟨y, hyZ⟩ : Subgroup.center G) ≠ 1 := fun h ↦ by
      have hy1 : y = 1 := congrArg Subtype.val h
      rw [hy1, orderOf_one] at hy
      omega
    have hzp : Subgroup.zpowers (⟨x, hxZ⟩ : Subgroup.center G) = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [Nat.card_zpowers, hZ_card]
      have hord_x : orderOf (⟨x, hxZ⟩ : Subgroup.center G) = 2 := by
        rwa [Subgroup.orderOf_mk]
      exact hord_x
    have hy_mem : (⟨y, hyZ⟩ : Subgroup.center G) ∈
        Subgroup.zpowers (⟨x, hxZ⟩ : Subgroup.center G) := hzp ▸ Subgroup.mem_top _
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy_mem
    have hpow2 : (⟨x, hxZ⟩ : Subgroup.center G) ^ 2 = 1 := by
      ext
      exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hx])
    have hm_val : x ^ m = y := congrArg Subtype.val hm
    have hx2z : x ^ (2 : ℤ) = 1 := by
      have hx2 : x ^ 2 = 1 := congrArg Subtype.val hpow2
      exact_mod_cast hx2
    have hmod : x ^ m = x ^ (m % 2) := by
      conv_lhs =>
        rw [← Int.mul_ediv_add_emod m 2, zpow_add, zpow_mul, hx2z, one_zpow, one_mul]
    rw [hmod] at hm_val
    have hnn : 0 ≤ m % 2 := Int.emod_nonneg m (by decide)
    have hlt2 : m % 2 < 2 := Int.emod_lt_of_pos m (by decide)
    interval_cases hm2 : m % 2
    · rw [zpow_zero] at hm_val
      exact absurd (Subtype.ext hm_val.symm) hyz
    · rw [zpow_one] at hm_val
      exact hm_val
  rcases PraegerSocle.isCyclic_or_quaternion_of_unique_involution hG2 huniq with
    hcyc | ⟨m, _, ⟨e⟩⟩
  · exact absurd hcyc.isMulCommutative hnonab
  · have hcard_eq : 4 * 2 ^ (m - 1) = 8 := by
      rw [← QuaternionGroup.nat_card, Nat.card_congr e.toEquiv, hcard]
    have hpow_eq : 2 ^ (m - 1) = 2 := by omega
    rw [hpow_eq] at e
    exact Or.inr ⟨e⟩

end CubeStructure

end IsPGroup

section ConcreteWitnesses

/-- The dihedral group $D_8$ (`DihedralGroup 4`) of order $8 = 2^3$ has derived length $2$. -/
theorem DihedralGroup.derivedLength_four : TauCeti.derivedLength (DihedralGroup 4) = 2 := by
  have : Group.IsMetabelian (DihedralGroup 4) := DihedralGroup.isMetabelian 4
  have hle : TauCeti.derivedLength (DihedralGroup 4) ≤ 2 :=
    Group.derivedLength_le_two_iff_isMetabelian.mpr inferInstance
  have hgt : 1 < TauCeti.derivedLength (DihedralGroup 4) := by
    by_contra h1
    push Not at h1
    exact IsPGroup.not_isMulCommutative_dihedralGroup_four
      (Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  omega

/-- The dihedral group $D_8$ (`DihedralGroup 4`) contains a non-central element of order $2$
(the reflection `DihedralGroup.sr 0`). -/
theorem DihedralGroup.exists_noncentral_orderOf_eq_two_four :
    ∃ x : DihedralGroup 4, x ∉ Subgroup.center (DihedralGroup 4) ∧ orderOf x = 2 := by
  refine ⟨DihedralGroup.sr 0, fun hmem ↦ ?_, DihedralGroup.orderOf_sr 0⟩
  have hcomm := Subgroup.mem_center_iff.mp hmem (DihedralGroup.r 1)
  revert hcomm
  decide

/-- At the exponent boundary $a = 5$, $D_{32}$ (`DihedralGroup 16`) of order $32 = 2^5$ has
derived length $2$. -/
theorem DihedralGroup.derivedLength_sixteen : TauCeti.derivedLength (DihedralGroup 16) = 2 := by
  have hcard : Nat.card (DihedralGroup 16) = 2 ^ 5 := by
    rw [DihedralGroup.nat_card]
    decide
  have hle : TauCeti.derivedLength (DihedralGroup 16) ≤ 2 :=
    IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five Nat.prime_two hcard (by decide)
  have hnonab : ¬ IsMulCommutative (DihedralGroup 16) := fun hc ↦ by
    have hcomm := hc.is_comm.comm (DihedralGroup.r (1 : ZMod 16)) (DihedralGroup.sr (0 : ZMod 16))
    revert hcomm
    decide
  have : Group.IsMetabelian (DihedralGroup 16) := DihedralGroup.isMetabelian 16
  have hgt : 1 < TauCeti.derivedLength (DihedralGroup 16) := by
    by_contra h1
    push Not at h1
    exact hnonab (Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  omega

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) of order $8 = 2^3$ has derived length $2$. -/
theorem QuaternionGroup.derivedLength_two : TauCeti.derivedLength (QuaternionGroup 2) = 2 := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [QuaternionGroup.nat_card]
    decide
  have hle : TauCeti.derivedLength (QuaternionGroup 2) ≤ 2 :=
    IsPGroup.derivedLength_le_two_of_natCard_eq_pow_le_five Nat.prime_two hcard (by decide)
  have hnonab : ¬ IsMulCommutative (QuaternionGroup 2) := by
    rw [QuaternionGroup.commutative_iff]
    decide
  have : Group.IsNilpotent (QuaternionGroup 2) :=
    (QuaternionGroup.isNilpotent_iff 2).mpr ⟨1, rfl⟩
  have : Group.IsSolvable (QuaternionGroup 2) := inferInstance
  have hgt : 1 < TauCeti.derivedLength (QuaternionGroup 2) := by
    by_contra h1
    push Not at h1
    exact hnonab (Group.derivedLength_le_one_iff_isMulCommutative.mp h1)
  omega

/-- In $Q_8$ (`QuaternionGroup 2`), every element of order $2$ lies in the center, witnessing the
quaternion alternative in
`IsPGroup.exists_noncentral_orderOf_eq_two_or_quaternion_of_natCard_eq_eight`. -/
theorem QuaternionGroup.forall_orderOf_eq_two_mem_center_two :
    ∀ x : QuaternionGroup 2, orderOf x = 2 → x ∈ Subgroup.center (QuaternionGroup 2) := by
  intro x hx
  rw [QuaternionGroup.orderOf_eq_two_iff (by decide)] at hx
  rw [hx, QuaternionGroup.center_eq_zpowers_a (by decide)]
  exact Subgroup.mem_zpowers _

end ConcreteWitnesses
