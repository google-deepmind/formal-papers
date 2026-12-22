module

public import PaperLib.GroupTheory.SylowIntersection.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Odd-Order $p$-Groups with Cyclic Normal Abelian Subgroups and Regular Orbits

Proofs (under standard Lean axioms) of Burnside–Roquette cyclicity for finite odd $p$-groups whose
normal abelian
subgroups are cyclic, the odd-order nilpotent regular-orbit theorem over $\mathbb{F}_q$ ($q$ an odd
prime coprime to $|H|$), multiplicative elementary abelian $q$-group centralizer bridges, and
domain-authentic `[Nontrivial]` positive and hypothesis-sharpness witnesses on `QuaternionGroup 2`,
`Multiplicative (ZMod 9)`, `Multiplicative (ZMod 3)` acting on `ZMod 7`, and `DihedralGroup 4`
acting on `Fin 2 → ZMod 3`.

## Main declarations

- `IsPGroup.isCyclic_of_forall_normal_isMulCommutative_isCyclic`,
  `Group.IsNilpotent.isCyclic_of_odd_of_forall_normal_isMulCommutative_isCyclic`: if $p$ is an odd
  prime and every normal abelian subgroup of a finite $p$-group $P$ (or odd-order nilpotent group
  $H$) is cyclic, then $P$ (resp. $H$) is cyclic.
- `DistribMulAction.exists_stabilizer_eq_bot_of_odd_isNilpotent`: every faithful
  $\mathbb{F}_q$-linear action of a finite nilpotent group $H$ of odd order coprime to an odd prime
  $q$ on a finite `(ZMod q)`-module $V$ admits a regular vector (`MulAction.stabilizer H v = ⊥`).
- `MulAut.exists_eq_of_odd_isNilpotent_elementaryAbelian`,
  `Subgroup.exists_inf_centralizer_singleton_eq_inf_centralizer_of_odd_isNilpotent`,
  `Subgroup.exists_inf_centralizer_singleton_eq_bot_of_odd_isNilpotent`: multiplicative elementary
  abelian $q$-group bridges producing $v \in N$ with $C_H(v) = C_H(N)$ (and $C_H(v) = \bot$ when
  $C_H(N) = \bot$).
- `QuaternionGroup.nontrivial_and_isPGroup_two_and_not_isCyclic_of_two`,
  `IsPGroup.isCyclic_witness_multiplicative_zmod_nine`,
  `Group.c3ZMod7Action`, `DistribMulAction.stabilizer_eq_bot_c3_zmod_seven`,
  `DistribMulAction.forall_stabilizer_ne_bot_dihedral_four_f3_sq`: `[Nontrivial]` positive and
  sharpness witnesses.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement
/-! ### 1. Odd $p$-groups whose normal abelian subgroups are cyclic -/

section OddPGroupCyclic
private lemma zpow_eq_pow_emod {G : Type*} [Group G] {g : G} {p : ℕ} (hp : 0 < p)
    (hpow : g ^ p = 1) (m : ℤ) : g ^ m = g ^ (m % p).toNat := by
  have hpz : (0 : ℤ) < p := Nat.cast_pos.mpr hp
  have hm : m = p * (m / p) + m % p := (Int.mul_ediv_add_emod m p).symm
  conv_lhs => rw [hm, zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul]
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hpz.ne')]

private lemma zmod_prime_pow_pred_sq_eq_zero {p k : ℕ} (hk : 2 ≤ k) :
    (((p : ZMod (p ^ k)) ^ (k - 1)) ^ 2 : ZMod (p ^ k)) = 0 := by
  rw [← pow_mul]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (p ^ ((k - 1) * 2)) (p ^ k)).mpr
    (Nat.pow_dvd_pow p (by omega : k ≤ (k - 1) * 2))

private lemma zmod_prime_mul_pow_pred_eq_zero {p k : ℕ} (hk : 1 ≤ k) :
    (p : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1) = 0 := by
  rw [← pow_succ', show k - 1 + 1 = k by omega]
  exact_mod_cast ZMod.natCast_self (p ^ k)

private lemma one_add_mul_pow_pred_pow {p k : ℕ} (hk : 2 ≤ k) (c : ZMod (p ^ k)) (j : ℕ) :
    (1 + c * (p : ZMod (p ^ k)) ^ (k - 1)) ^ j =
      1 + (j : ZMod (p ^ k)) * c * (p : ZMod (p ^ k)) ^ (k - 1) := by
  let δ : ZMod (p ^ k) := (p : ZMod (p ^ k)) ^ (k - 1)
  have hδ2 : δ ^ 2 = 0 := zmod_prime_pow_pred_sq_eq_zero hk
  change (1 + c * δ) ^ j = 1 + (j : ZMod (p ^ k)) * c * δ
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    linear_combination (j : ZMod (p ^ k)) * c ^ 2 * hδ2

private lemma zmod_prime_pow_pred_ne_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ZMod (p ^ k)) ^ (k - 1) : ZMod (p ^ k)) ≠ 0 := by
  rw [← Nat.cast_pow]
  intro h0
  have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (k - 1)) (p ^ k)).mp h0
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos _)
    (Nat.pow_lt_pow_right hp.one_lt (by omega))) hdvd

private lemma exists_eq_one_add_mul_of_units_pow_eq_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 2 ≤ k) {u : (ZMod (p ^ k))ˣ} (hu : u ^ p = 1) :
    ∃ c : ZMod (p ^ k), (u : ZMod (p ^ k)) = 1 + c * (p : ZMod (p ^ k)) ^ (k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let δ : ZMod (p ^ k) := (p : ZMod (p ^ k)) ^ (k - 1)
  have hpow1 : (1 + δ) ^ p = 1 := by
    simpa only [δ, one_mul, mul_one, zmod_prime_mul_pow_pred_eq_zero (by omega : 1 ≤ k), add_zero]
      using one_add_mul_pow_pred_pow (p := p) hk 1 p
  let u₀ : (ZMod (p ^ k))ˣ := Units.ofPowEqOne (1 + δ) p hpow1 hp.ne_zero
  have hu₀_pow : u₀ ^ p = 1 := Units.ext (by simp [u₀])
  have hu₀_ne : u₀ ≠ 1 := fun h ↦
    zmod_prime_pow_pred_ne_zero hp (by omega : 1 ≤ k) (by simpa [u₀] using congrArg Units.val h)
  have : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
  have hle : Subgroup.zpowers u ≤ Subgroup.zpowers u₀ :=
    IsCyclic.subgroup_le_iff_card_dvd.mpr <| by
      rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_eq_prime hu₀_pow hu₀_ne]
      exact orderOf_dvd_of_pow_eq_one hu
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers u))
  exact ⟨((m % p).toNat : ZMod (p ^ k)), by
    rw [zpow_eq_pow_emod hp.pos hu₀_pow m, Units.val_pow_eq_pow_val]
    simpa [u₀, δ] using one_add_mul_pow_pred_pow (p := p) hk 1 (m % p).toNat⟩

private lemma exists_neg_nsmul_of_fix {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {c x₀ : ZMod (p ^ k)} (hc_ne : c * (p : ZMod (p ^ k)) ^ (k - 1) ≠ 0)
    (hfix : (1 + c * (p : ZMod (p ^ k)) ^ (k - 1)) * x₀ = x₀) :
    ∃ w : ZMod (p ^ k), x₀ = -(p • w) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let δ : ZMod (p ^ k) := (p : ZMod (p ^ k)) ^ (k - 1)
  have hpδ : (p : ZMod (p ^ k)) * δ = 0 := zmod_prime_mul_pow_pred_eq_zero (by omega)
  have hndvd_c : ¬ p ∣ c.val := by
    rintro ⟨t, ht⟩
    apply hc_ne
    have hc_eq : c = (t : ZMod (p ^ k)) * (p : ZMod (p ^ k)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, ht, Nat.cast_mul, mul_comm]
    rw [hc_eq, mul_assoc, hpδ, mul_zero]
  have hc_unit : IsUnit c := by
    rw [← ZMod.natCast_zmod_val c]
    exact (ZMod.isUnit_iff_coprime c.val (p ^ k)).mpr
      (((hp.coprime_iff_not_dvd.mpr hndvd_c).symm).pow_right k)
  have hδx0 : δ * x₀ = 0 := hc_unit.mul_right_eq_zero.mp (by linear_combination hfix)
  have hdvd_x0 : p ^ k ∣ p ^ (k - 1) * x₀.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; simpa [δ] using hδx0
  have hk_eq : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hdvd' : p ^ (k - 1) * p ∣ p ^ (k - 1) * x₀.val := hk_eq ▸ hdvd_x0
  obtain ⟨q, hq⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (k - 1)) hdvd'
  refine ⟨-(q : ZMod (p ^ k)), ?_⟩
  have hx₀_eq : x₀ = ((p * q : ℕ) : ZMod (p ^ k)) := by
    rw [← hq]; exact (ZMod.natCast_zmod_val x₀).symm
  rw [hx₀_eq]; push_cast; simp [nsmul_eq_mul]

private lemma choose_two_mul_pow_pred_eq_zero_of_odd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    (Nat.choose p 2 : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ (k - 1) = 0 := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  have hchoose : Nat.choose p 2 = p * t := by
    rw [Nat.choose_two_right, show p - 1 = 2 * t by omega,
      show p * (2 * t) = p * t * 2 by ring, Nat.mul_div_left _ zero_lt_two]
  rw [hchoose, Nat.cast_mul, mul_comm (p : ZMod (p ^ k)) (t : ZMod (p ^ k)), mul_assoc,
    zmod_prime_mul_pow_pred_eq_zero hk, mul_zero]

private lemma semidirect_pow_of_conj_one_add {G : Type*} [Group G] {A : Subgroup G}
    {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 2 ≤ k)
    (e : A ≃* Multiplicative (ZMod (p ^ k))) {g : G} {d : ZMod (p ^ k)}
    (hconj : ∀ x : ZMod (p ^ k),
      g * (e.symm (Multiplicative.ofAdd x) : G) * g⁻¹ =
        (e.symm (Multiplicative.ofAdd ((1 + d * (p : ZMod (p ^ k)) ^ (k - 1)) * x)) : G))
    (x : ZMod (p ^ k)) :
    ((e.symm (Multiplicative.ofAdd x) : G) * g) ^ p =
      (e.symm (Multiplicative.ofAdd x) : G) ^ p * g ^ p := by
  let δ : ZMod (p ^ k) := (p : ZMod (p ^ k)) ^ (k - 1)
  let liftA : ZMod (p ^ k) → G := fun z ↦ (e.symm (Multiplicative.ofAdd z) : G)
  have hlift_add : ∀ z₁ z₂ : ZMod (p ^ k), liftA (z₁ + z₂) = liftA z₁ * liftA z₂ :=
    fun _ _ ↦ by simp [liftA, ofAdd_add, map_mul]
  have hδ2 : δ ^ 2 = 0 := zmod_prime_pow_pred_sq_eq_zero hk
  have hstep : ∀ n : ℕ, (liftA x * g) ^ n =
      liftA ((n : ZMod (p ^ k)) * x + (Nat.choose n 2 : ZMod (p ^ k)) * d * δ * x) * g ^ n := by
    intro n; induction n with
    | zero => simp [liftA]
    | succ n ih =>
      rw [pow_succ', ih]
      let y_n : ZMod (p ^ k) :=
        (n : ZMod (p ^ k)) * x + (Nat.choose n 2 : ZMod (p ^ k)) * d * δ * x
      calc liftA x * g * (liftA y_n * g ^ n)
          = (liftA x * (g * liftA y_n * g⁻¹)) * (g * g ^ n) := by group
        _ = liftA (x + (1 + d * δ) * y_n) * g ^ (n + 1) := by
              rw [hconj y_n, ← pow_succ', ← hlift_add]
        _ = liftA (((n + 1 : ℕ) : ZMod (p ^ k)) * x +
              (Nat.choose (n + 1) 2 : ZMod (p ^ k)) * d * δ * x) * g ^ (n + 1) := by
              congr 2; rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]; push_cast
              simp only [y_n]; linear_combination (Nat.choose n 2 : ZMod (p ^ k)) * d ^ 2 * x * hδ2
  have hpow_lift : (liftA x) ^ p = liftA ((p : ZMod (p ^ k)) * x) := by
    rw [show liftA x = A.subtype (e.symm (Multiplicative.ofAdd x)) from rfl,
      ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]; rfl
  have h0 : (Nat.choose p 2 : ZMod (p ^ k)) * δ = 0 :=
    choose_two_mul_pow_pred_eq_zero_of_odd hp hp2 (by omega : 1 ≤ k)
  rw [hstep p, hpow_lift, show (Nat.choose p 2 : ZMod (p ^ k)) * d * δ * x = 0 by
    linear_combination d * x * h0, add_zero]

private lemma isMulCommutative_sup_zpowers_of_commute {G : Type*} [Group G] {a b : G}
    (hab : Commute a b) : IsMulCommutative ↥(Subgroup.zpowers a ⊔ Subgroup.zpowers b) := by
  have ha_cent : Subgroup.zpowers a ⊔ Subgroup.zpowers b ≤
      Subgroup.centralizer (Subgroup.zpowers a : Set G) :=
    sup_le (Subgroup.zpowers_le.mpr fun y hy ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact (Commute.refl a).zpow_left j)
      (Subgroup.zpowers_le.mpr fun y hy ↦ by
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact hab.zpow_left i)
  have hb_cent : Subgroup.zpowers a ⊔ Subgroup.zpowers b ≤
      Subgroup.centralizer (Subgroup.zpowers b : Set G) :=
    sup_le (Subgroup.zpowers_le.mpr fun y hy ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact hab.symm.zpow_left j)
      (Subgroup.zpowers_le.mpr fun y hy ↦ by
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact (Commute.refl b).zpow_left j)
  have hsup_cent : Subgroup.zpowers a ⊔ Subgroup.zpowers b ≤
      Subgroup.centralizer ((Subgroup.zpowers a ⊔ Subgroup.zpowers b : Subgroup G) : Set G) :=
    sup_le (fun x hx _ hy ↦ (ha_cent hy x hx).symm) fun x hx _ hy ↦ (hb_cent hy x hx).symm
  exact ⟨⟨fun u v ↦ Subtype.ext (hsup_cent v.property u.val u.property)⟩⟩

private lemma not_isCyclic_ohm_of_cyclic_normal_step {P : Type*} [Group P] [Finite P]
    {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk2 : 2 ≤ k)
    (A B : Subgroup P) [hAnorm : A.Normal] [hB_norm : B.Normal] [IsMulCommutative A]
    [hAcyc : IsCyclic A] (hCA : Subgroup.centralizer (A : Set P) = A) (hAk : Nat.card A = p ^ k)
    (hAB : A ≤ B) {y : P} (hyB : y ∈ B) (hy_not_A : y ∉ A) (hyp_A : y ^ p ∈ A)
    (hBy : ∀ b ∈ B, ∃ m : ℤ, (QuotientGroup.mk' A y) ^ m = QuotientGroup.mk' A b) :
    (B.ohm p 1).Normal ∧ IsMulCommutative ↥(B.ohm p 1) ∧ ¬ IsCyclic ↥(B.ohm p 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let eA : A ≃* Multiplicative (ZMod (p ^ k)) :=
    (zmodCyclicMulEquiv hAcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hAk).toAddEquiv)
  let σ : AddAut (ZMod (p ^ k)) :=
    (MulAutMultiplicative (ZMod (p ^ k))) (MulAut.congr eA (MulAut.conjNormal y))
  let u : (ZMod (p ^ k))ˣ := Additive.toMul (ZMod.AddAutEquivUnits (p ^ k) σ)
  have hσ_apply : ∀ x : ZMod (p ^ k), σ x = (u : ZMod (p ^ k)) * x := fun x ↦ by
    have h := (ZMod.AddAutEquivUnits (p ^ k)).left_inv σ
    simpa [u, Units.smul_def, smul_eq_mul] using
      congrArg (fun f : AddAut (ZMod (p ^ k)) ↦ f x) h.symm
  have hy_conj : ∀ x : ZMod (p ^ k),
      y * (eA.symm (Multiplicative.ofAdd x) : P) * y⁻¹ =
        (eA.symm (Multiplicative.ofAdd ((u : ZMod (p ^ k)) * x)) : P) := fun x ↦ by
    have h1 : eA (MulAut.conjNormal y (eA.symm (Multiplicative.ofAdd x))) =
        Multiplicative.ofAdd (σ x) := rfl
    rw [hσ_apply, ← eA.apply_symm_apply (Multiplicative.ofAdd ((u : ZMod (p ^ k)) * x))] at h1
    exact congrArg Subtype.val (eA.injective h1)
  have hu_pow : u ^ p = 1 := by
    have hconj_p : (MulAut.conjNormal (H := A) y) ^ p = 1 := by
      rw [← map_pow]; ext a
      rw [MulAut.conjNormal_apply, MulAut.one_apply,
        ← Subgroup.le_centralizer A hyp_A a.val a.property, mul_inv_cancel_right]
    let ψ_aut : MulAut A →* (ZMod (p ^ k))ˣ :=
      ((ZMod.AddAutEquivUnits (p ^ k)).toMultiplicative.toMonoidHom.comp
        (MulAutMultiplicative (ZMod (p ^ k))).toMonoidHom).comp (MulAut.congr eA).toMonoidHom
    change (ψ_aut (MulAut.conjNormal y)) ^ p = 1
    rw [← map_pow, hconj_p, map_one]
  have hu_ne : u ≠ 1 := fun hu1 ↦ hy_not_A <| by
    rw [← hCA, Subgroup.mem_centralizer_iff]
    intro a ha
    let x := Multiplicative.toAdd (eA ⟨a, ha⟩)
    have hxa : (eA.symm (Multiplicative.ofAdd x) : P) = a :=
      congrArg Subtype.val (eA.symm_apply_apply ⟨a, ha⟩)
    have hc := hy_conj x
    rw [hu1, Units.val_one, one_mul, hxa] at hc
    exact eq_comm.mp (mul_inv_eq_iff_eq_mul.mp hc)
  obtain ⟨c, hc_eq⟩ := exists_eq_one_add_mul_of_units_pow_eq_one hp hp2 hk2 hu_pow
  let δ : ZMod (p ^ k) := (p : ZMod (p ^ k)) ^ (k - 1)
  have hcδ_ne : c * δ ≠ 0 := fun h0 ↦ hu_ne <| Units.ext <| by
    rw [hc_eq, show c * (p : ZMod (p ^ k)) ^ (k - 1) = c * δ from rfl, h0, add_zero, Units.val_one]
  let x₀ : ZMod (p ^ k) := Multiplicative.toAdd (eA ⟨y ^ p, hyp_A⟩)
  have hx₀_fix : (1 + c * δ) * x₀ = x₀ := by
    have h1 := hy_conj x₀
    have hx₀_val : (eA.symm (Multiplicative.ofAdd x₀) : P) = y ^ p :=
      congrArg Subtype.val (eA.symm_apply_apply ⟨y ^ p, hyp_A⟩)
    rw [hx₀_val, show y * y ^ p * y⁻¹ = y ^ p by group, hc_eq] at h1
    have h2 : (⟨y ^ p, hyp_A⟩ : A) = eA.symm (Multiplicative.ofAdd ((1 + c * δ) * x₀)) :=
      Subtype.ext h1
    simpa [x₀, δ] using congrArg (fun a : A ↦ Multiplicative.toAdd (eA a)) h2.symm
  obtain ⟨w₀, hw₀⟩ := exists_neg_nsmul_of_fix hp hk2 hcδ_ne hx₀_fix
  let u_elem : P := (eA.symm (Multiplicative.ofAdd w₀) : P)
  have hu_elem_A : u_elem ∈ A := (eA.symm (Multiplicative.ofAdd w₀)).property
  have hu_elem_pow : u_elem ^ p = (y ^ p)⁻¹ := by
    have h1 : (⟨u_elem, hu_elem_A⟩ : A) ^ p = (⟨y ^ p, hyp_A⟩ : A)⁻¹ := eA.injective <| by
      rw [map_pow, map_inv, show (⟨u_elem, hu_elem_A⟩ : A) = eA.symm (Multiplicative.ofAdd w₀)
        from rfl, eA.apply_symm_apply]
      exact Multiplicative.toAdd.injective (by simp [x₀, hw₀])
    exact congrArg Subtype.val h1
  let z : P := u_elem * y
  have hzB : z ∈ B := B.mul_mem (hAB hu_elem_A) hyB
  have hz_not_A : z ∉ A := fun hzA ↦ hy_not_A ((A.mul_mem_cancel_left hu_elem_A).mp hzA)
  have hy_conj' : ∀ x : ZMod (p ^ k),
      y * (eA.symm (Multiplicative.ofAdd x) : P) * y⁻¹ =
        (eA.symm (Multiplicative.ofAdd ((1 + c * δ) * x)) : P) := fun x ↦ hc_eq ▸ hy_conj x
  have hz_pow : z ^ p = 1 := by
    change ((eA.symm (Multiplicative.ofAdd w₀) : P) * y) ^ p = 1
    rw [semidirect_pow_of_conj_one_add hp hp2 hk2 eA hy_conj' w₀,
      show (eA.symm (Multiplicative.ofAdd w₀) : P) = u_elem from rfl, hu_elem_pow, inv_mul_cancel]
  have hz_conj : ∀ x : ZMod (p ^ k),
      z * (eA.symm (Multiplicative.ofAdd x) : P) * z⁻¹ =
        (eA.symm (Multiplicative.ofAdd ((1 + c * δ) * x)) : P) := fun x ↦ by
    let ax : P := (eA.symm (Multiplicative.ofAdd x) : P)
    have hcomm_u : u_elem * (y * ax * y⁻¹) * u_elem⁻¹ = y * ax * y⁻¹ := by
      rw [← Subgroup.le_centralizer A hu_elem_A _ (hAnorm.conj_mem ax (eA.symm _).property y),
        mul_inv_cancel_right]
    calc z * ax * z⁻¹ = u_elem * (y * ax * y⁻¹) * u_elem⁻¹ := by simp [z, mul_assoc]
      _ = (eA.symm (Multiplicative.ofAdd ((1 + c * δ) * x)) : P) := hcomm_u.trans (hy_conj' x)
  have hzm_conj : ∀ (m : ℕ) (x : ZMod (p ^ k)),
      z ^ m * (eA.symm (Multiplicative.ofAdd x) : P) * (z ^ m)⁻¹ =
        (eA.symm (Multiplicative.ofAdd ((1 + ((m : ZMod (p ^ k)) * c) * δ) * x)) : P) := by
    intro m; induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have hδ2 : δ ^ 2 = 0 := zmod_prime_pow_pred_sq_eq_zero hk2
      calc z ^ (m + 1) * (eA.symm (Multiplicative.ofAdd x) : P) * (z ^ (m + 1))⁻¹
          = z * (z ^ m * (eA.symm (Multiplicative.ofAdd x) : P) * (z ^ m)⁻¹) * z⁻¹ := by
              rw [pow_succ']; group
        _ = (eA.symm (Multiplicative.ofAdd
              ((1 + c * δ) * ((1 + ((m : ZMod (p ^ k)) * c) * δ) * x))) : P) := by
              rw [ih x, hz_conj]
        _ = (eA.symm (Multiplicative.ofAdd
              ((1 + (((m + 1 : ℕ) : ZMod (p ^ k)) * c) * δ) * x)) : P) := by
              congr 3; push_cast
              linear_combination (m : ZMod (p ^ k)) * c ^ 2 * x * hδ2
  let a₁ : P := (eA.symm (Multiplicative.ofAdd δ) : P)
  have ha₁A : a₁ ∈ A := (eA.symm (Multiplicative.ofAdd δ)).property
  have ha₁_pow : a₁ ^ p = 1 := by
    have ha₁_sub : (⟨a₁, ha₁A⟩ : A) ^ p = 1 := eA.injective <| by
      rw [map_pow, map_one, show (⟨a₁, ha₁A⟩ : A) = eA.symm (Multiplicative.ofAdd δ) from rfl,
        eA.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul,
        zmod_prime_mul_pow_pred_eq_zero (by omega), ofAdd_zero]
    exact congrArg Subtype.val ha₁_sub
  have ha₁_ne : a₁ ≠ 1 := fun h1 ↦ by
    have ha₁_mk : (⟨a₁, ha₁A⟩ : A) = 1 := Subtype.ext h1
    have h2 : eA ⟨a₁, ha₁A⟩ = 1 := by rw [ha₁_mk, map_one]
    rw [show (⟨a₁, ha₁A⟩ : A) = eA.symm (Multiplicative.ofAdd δ) from rfl,
      eA.apply_symm_apply] at h2
    exact zmod_prime_pow_pred_ne_zero hp (by omega) (Multiplicative.ofAdd.injective h2)
  have hza₁_comm : Commute z a₁ := by
    rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul]
    have hδ2 : δ ^ 2 = 0 := zmod_prime_pow_pred_sq_eq_zero hk2
    simpa [show (1 + c * δ) * δ = δ by linear_combination c * hδ2] using hz_conj δ
  let E : Subgroup P := B.ohm p 1
  have hE_eq : E = Subgroup.zpowers a₁ ⊔ Subgroup.zpowers z := by
    apply le_antisymm
    · rw [Subgroup.ohm_le_iff]
      intro b hb hbp
      rw [pow_one] at hbp
      have hzb : QuotientGroup.mk' A z = QuotientGroup.mk' A y := by
        change QuotientGroup.mk' A (u_elem * y) = QuotientGroup.mk' A y
        have hu1 : QuotientGroup.mk' A u_elem = 1 := by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hu_elem_A
        rw [map_mul, hu1, one_mul]
      obtain ⟨m_int, hm_int⟩ := hBy b hb
      rw [← hzb, zpow_eq_pow_emod hp.pos (by rw [← map_pow, hz_pow, map_one]) m_int,
        ← map_pow] at hm_int
      let m := (m_int % p).toNat
      have hwA : b * (z ^ m)⁻¹ ∈ A := by
        rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker, map_mul, map_inv, ← hm_int,
          mul_inv_cancel]
      let w : A := ⟨b * (z ^ m)⁻¹, hwA⟩
      have hb_eq : b = (w : P) * z ^ m := by simp [w]
      let x := Multiplicative.toAdd (eA w)
      have hwx : (eA.symm (Multiplicative.ofAdd x) : P) = (w : P) :=
        congrArg Subtype.val (eA.symm_apply_apply w)
      have hbp' := semidirect_pow_of_conj_one_add hp hp2 hk2 eA (hzm_conj m) x
      rw [hwx, ← pow_mul, mul_comm m p, pow_mul, hz_pow, one_pow, mul_one, ← hb_eq] at hbp'
      have hpx0 : p • x = 0 := by
        have hw1 : w ^ p = 1 := Subtype.ext (hbp'.symm.trans hbp)
        simpa [x] using congrArg (fun t ↦ Multiplicative.toAdd (eA t)) hw1
      have hdvd_x : p ^ k ∣ p * x.val := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; simpa [nsmul_eq_mul] using hpx0
      have hk_eq : p ^ k = p * p ^ (k - 1) := by
        rw [mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
      have hdvd' : p * p ^ (k - 1) ∣ p * x.val := hk_eq ▸ hdvd_x
      obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd'
      have hw_a1 : (w : P) = a₁ ^ r := by
        have hx_eq : x = r • δ := by
          have hval : x = ((p ^ (k - 1) * r : ℕ) : ZMod (p ^ k)) := by
            rw [← hr]; exact (ZMod.natCast_zmod_val x).symm
          rw [hval]; push_cast; simp [δ, nsmul_eq_mul, mul_comm]
        rw [← hwx, hx_eq, ofAdd_nsmul, map_pow]; rfl
      rw [hb_eq, hw_a1]
      exact Subgroup.mul_mem_sup ((Subgroup.zpowers a₁).pow_mem (Subgroup.mem_zpowers a₁) r)
        ((Subgroup.zpowers z).pow_mem (Subgroup.mem_zpowers z) m)
    · refine sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
      · exact Subgroup.mem_ohm_of_pow_eq_one (hAB ha₁A) (by rwa [pow_one])
      · exact Subgroup.mem_ohm_of_pow_eq_one hzB (by rwa [pow_one])
  have hE_comm : IsMulCommutative ↥E :=
    hE_eq ▸ isMulCommutative_sup_zpowers_of_commute hza₁_comm.symm
  refine ⟨Subgroup.ohm_normal, hE_comm, fun hE_cyc ↦ ?_⟩
  let _ : CommGroup ↥E := { Subgroup.toGroup E with mul_comm := mul_comm' }
  have hE_exp : Monoid.exponent ↥E ∣ p := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ ?_
    let K_exp : Subgroup P :=
      { carrier := {x : P | x ∈ E ∧ x ^ p = 1}
        one_mem' := ⟨E.one_mem, one_pow p⟩
        mul_mem' := fun {x y} hx hy ↦ ⟨E.mul_mem hx.1 hy.1, by
          have hc : Commute x y := (commute_iff_eq x y).mpr
            (congrArg Subtype.val (mul_comm (⟨x, hx.1⟩ : E) ⟨y, hy.1⟩))
          rw [hc.mul_pow, hx.2, hy.2, one_mul]⟩
        inv_mem' := fun {x} hx ↦ ⟨E.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
    have hE_le : E ≤ K_exp := by
      rw [Subgroup.ohm_le_iff]
      exact fun x hx hxp ↦ ⟨Subgroup.mem_ohm_of_pow_eq_one hx hxp, pow_one p ▸ hxp⟩
    exact Subtype.ext (hE_le u.property).2
  have hE_card_dvd : Nat.card ↥E ∣ p := IsCyclic.exponent_eq_card (α := ↥E) ▸ hE_exp
  have ha₁E : Subgroup.zpowers a₁ ≤ E := hE_eq.symm ▸ le_sup_left
  have ha₁_eq_E : Subgroup.zpowers a₁ = E := Subgroup.eq_of_le_of_card_ge ha₁E
    ((Nat.le_of_dvd hp.pos hE_card_dvd).trans_eq
      ((Nat.card_zpowers a₁).trans (orderOf_eq_prime ha₁_pow ha₁_ne)).symm)
  have hzE : z ∈ E := hE_eq.symm ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  rw [← ha₁_eq_E] at hzE
  exact hz_not_A ((Subgroup.zpowers_le.mpr ha₁A) hzE)

/-- **Odd $p$-groups with cyclic normal abelian subgroups are cyclic**: if $p$ is an odd prime and
$P$ is a finite $p$-group in which every normal abelian subgroup is cyclic, then $P$ is cyclic. -/
theorem IsPGroup.isCyclic_of_forall_normal_isMulCommutative_isCyclic {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    (hcyc : ∀ A : Subgroup P, A.Normal → IsMulCommutative A → IsCyclic A) :
    IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, -, hmax⟩ := Finite.exists_le_maximal (a := (⊥ : Subgroup P))
    (p := fun H : Subgroup P ↦ H.Normal ∧ IsMulCommutative ↥H) ⟨inferInstance, inferInstance⟩
  have hAnorm : A.Normal := hmax.prop.1
  have hAcomm : IsMulCommutative ↥A := hmax.prop.2
  have hCA : Subgroup.centralizer (A : Set P) = A :=
    hP.centralizer_eq_self_of_maximal_normal_abelian hmax
  have hAcyc : IsCyclic ↥A := hcyc A hAnorm hAcomm
  rcases eq_or_lt_of_le (le_top : A ≤ ⊤) with rfl | hA_lt
  · exact (Subgroup.topEquiv (G := P)).isCyclic.mp hAcyc
  exfalso
  obtain ⟨k, hAk⟩ := (hP.to_subgroup A).exists_card_eq
  have hAut_cyc : IsCyclic (MulAut A) :=
    (IsCyclic.mulAutMulEquiv A).isCyclic.mpr (hAk ▸ ZMod.isCyclic_units_of_prime_pow p hp hp2 k)
  have hQA_cyc : IsCyclic (P ⧸ A) := isCyclic_of_injective (Subgroup.quotientConjNormalHom A)
    (Subgroup.quotientConjNormalHom_injective hCA)
  have hQA_comm : IsMulCommutative (P ⧸ A) := IsCyclic.isMulCommutative
  have hQA_nt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr hA_lt.ne
  have hp_dvd_QA : p ∣ Nat.card (P ⧸ A) :=
    (hP.to_quotient A).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  have hk2 : 2 ≤ k := by
    have hdvd_aut : Nat.card (P ⧸ A) ∣ Nat.totient (p ^ k) := by
      rw [← hAk, ← IsCyclic.card_mulAut A]
      exact Subgroup.natCard_quotient_dvd_natCard_mulAut_of_centralizer_eq_self hCA
    have hp_dvd_tot : p ∣ Nat.totient (p ^ k) := hp_dvd_QA.trans hdvd_aut
    by_contra hk_lt
    interval_cases k
    · rw [pow_zero, Nat.totient_one] at hp_dvd_tot; exact hp.not_dvd_one hp_dvd_tot
    · rw [pow_one, Nat.totient_prime hp] at hp_dvd_tot
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hp_dvd_tot
      have := hp.two_le; omega
  obtain ⟨qbar, hqbar_ord⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ A) p hp_dvd_QA
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective A qbar
  have hQ₁_norm : (Subgroup.zpowers (QuotientGroup.mk' A y)).Normal :=
    ⟨fun x hx g ↦ by simpa [mul_comm' g x, mul_inv_cancel_left] using hx⟩
  let B : Subgroup P := (Subgroup.zpowers (QuotientGroup.mk' A y)).comap (QuotientGroup.mk' A)
  have hB_norm : B.Normal := hQ₁_norm.comap (QuotientGroup.mk' A)
  have hAB : A ≤ B := (QuotientGroup.ker_mk' A).symm.le.trans (MonoidHom.ker_le_comap _ _)
  have hy_not_A : y ∉ A := fun hyA ↦ hp.ne_one <| hqbar_ord.symm.trans <| by
    have hy1 : QuotientGroup.mk' A y = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hyA
    rw [hy1, orderOf_one]
  have hyp_A : y ^ p ∈ A := by
    rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker, map_pow, ← hqbar_ord, pow_orderOf_eq_one]
  obtain ⟨hEn, hEc, hEnc⟩ := not_isCyclic_ohm_of_cyclic_normal_step hp hp2 hk2 A B hCA hAk hAB
    (Subgroup.mem_zpowers _) hy_not_A hyp_A fun _ hb ↦ Subgroup.mem_zpowers_iff.mp hb
  exact hEnc (hcyc _ hEn hEc)

/-- **Odd-order nilpotent groups with cyclic normal abelian subgroups are cyclic**: if $H$ is a
finite nilpotent group of odd order in which every normal abelian subgroup is cyclic, then $H$ is
cyclic. -/
theorem Group.IsNilpotent.isCyclic_of_odd_of_forall_normal_isMulCommutative_isCyclic
    {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H] (hodd : Odd (Nat.card H))
    (hcyc : ∀ A : Subgroup H, A.Normal → IsMulCommutative A → IsCyclic A) :
    IsCyclic H := by
  suffices key : ∀ (n : ℕ) {K : Type _} [Group K] [Finite K] [Group.IsNilpotent K],
      Nat.card K = n → Odd (Nat.card K) →
      (∀ A : Subgroup K, A.Normal → IsMulCommutative A → IsCyclic A) → IsCyclic K from
    key (Nat.card H) rfl hodd hcyc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ _ hcard hoddK hcycK
    by_cases hnt : Nontrivial K
    · let p := (Nat.card K).minFac
      have hp : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
      have : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ Nat.card K := Nat.minFac_dvd (Nat.card K)
      have hp2 : p ≠ 2 := fun hp2_eq ↦
        (Nat.not_even_iff_odd.mpr hoddK) (even_iff_two_dvd.mpr (hp2_eq ▸ hp_dvd))
      let e := Subgroup.piCoreProdComplMulEquiv ({p} : Set ℕ) K
      let P := Subgroup.piCore ({p} : Set ℕ) K
      let Q := Subgroup.piCore ({p}ᶜ : Set ℕ) K
      have hP_p : IsPGroup p ↥P :=
        isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore _ K)
      have lift_factor : ∀ {M₁ M₂ : Type _} [Group M₁] [Group M₂] (f_iso : M₁ × M₂ ≃* K)
          (A : Subgroup M₁), A.Normal → IsMulCommutative A → IsCyclic A := by
        intro M₁ M₂ _ _ f_iso A hAn hAc
        let A' : Subgroup K := (A.prod (⊥ : Subgroup M₂)).map f_iso.toMonoidHom
        have hprod_norm : (A.prod (⊥ : Subgroup M₂)).Normal :=
          ⟨fun x hx g ↦ ⟨hAn.conj_mem _ hx.1 g.1, by have hx2 : x.2 = 1 := hx.2; simp [hx2]⟩⟩
        have hA'_norm : A'.Normal := f_iso.normal_map_iff.mpr hprod_norm
        let φ : A ≃* A' := (MulEquiv.prodUnique (M := ↥A) (N := ↥(⊥ : Subgroup M₂))).symm.trans
          ((Subgroup.prodEquiv A (⊥ : Subgroup M₂)).symm.trans (f_iso.subgroupMap _))
        have hA'_comm : IsMulCommutative A' :=
          ⟨⟨fun x y ↦ φ.symm.injective (by simp [mul_comm' (φ.symm x) (φ.symm y)])⟩⟩
        exact φ.isCyclic.mpr (hcycK A' hA'_norm hA'_comm)
      have hP_cyc : IsCyclic ↥P :=
        hP_p.isCyclic_of_forall_normal_isMulCommutative_isCyclic hp hp2 (lift_factor e)
      have hP_gt1 : 1 < Nat.card ↥P := by
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p hp_dvd
        have hxP : x ∈ P := Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr <|
          isPiGroup_singleton_iff_isPGroup.mpr
            (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one]))
        have hne1 : (⟨x, hxP⟩ : P) ≠ 1 := fun h ↦ by
          have hx1 : x = 1 := congrArg Subtype.val h
          exact hp.ne_one (hx.symm.trans (by rw [hx1, orderOf_one]))
        have : Nontrivial ↥P := ⟨⟨x, hxP⟩, 1, hne1⟩
        exact Finite.one_lt_card
      have hmul_card : Nat.card ↥P * Nat.card ↥Q = Nat.card K :=
        (Nat.card_prod ↥P ↥Q).symm.trans (Nat.card_congr e.toEquiv)
      have hQ_lt : Nat.card ↥Q < n :=
        hcard ▸ hmul_card ▸ lt_mul_of_one_lt_left Nat.card_pos hP_gt1
      have hQ_cyc : IsCyclic ↥Q := ih (Nat.card ↥Q) hQ_lt rfl
        (Odd.of_dvd_nat hoddK ⟨Nat.card ↥P, by linarith⟩) (lift_factor (MulEquiv.prodComm.trans e))
      have hcop_PQ : (Nat.card ↥P).Coprime (Nat.card ↥Q) := by
        by_contra hnc
        obtain ⟨r, hr, hdP, hdQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
        exact (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore {p}ᶜ K) r hr hdQ)
          (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore {p} K) r hr hdP)
      exact e.isCyclic.mp (Group.isCyclic_prod_iff.mpr ⟨hP_cyc, hQ_cyc, hcop_PQ⟩)
    · rw [not_nontrivial_iff_subsingleton] at hnt; exact isCyclic_of_subsingleton
end OddPGroupCyclic
/-! ### 2. The odd-order nilpotent regular orbit theorem -/

section OddNilpotentRegularOrbit
open MonoidAlgebra

private lemma eq_one_of_sq_eq_one_of_odd {G : Type*} [Group G]
    (hodd : Odd (Nat.card G)) {g : G} (hg : g ^ 2 = 1) : g = 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (Odd.pos hodd).ne'
  have hdvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg
  have hodd_ord : Odd (orderOf g) := Odd.of_dvd_nat hodd (orderOf_dvd_natCard g)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · exact orderOf_eq_one_iff.mp h1
  · exfalso; rw [h2] at hodd_ord; exact Nat.not_odd_iff_even.mpr even_two hodd_ord

private lemma eq_zero_of_iSupIndep_sum_eq {R V ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [Fintype ι] {U : ι → Submodule R V} (hU : iSupIndep U) {w₁ w₂ : ι → V}
    (hw₁ : ∀ i, w₁ i ∈ U i) (hw₂ : ∀ i, w₂ i ∈ U i) (hsum : ∑ i, w₁ i = ∑ i, w₂ i) :
    ∀ i, w₁ i = w₂ i := by
  classical
  intro i
  have hsub : w₁ i - w₂ i = ∑ j ∈ Finset.univ.erase i, (w₂ j - w₁ j) := by
    have h1 : w₁ i + ∑ j ∈ Finset.univ.erase i, w₁ j = w₂ i + ∑ j ∈ Finset.univ.erase i, w₂ j := by
      rwa [Finset.add_sum_erase _ _ (Finset.mem_univ i),
        Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1, add_comm (w₂ i)])
  have hmem1 : w₁ i - w₂ i ∈ U i := (U i).sub_mem (hw₁ i) (hw₂ i)
  have hmem2 : w₁ i - w₂ i ∈ ⨆ (j) (_ : j ≠ i), U j := by
    rw [hsub]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) ((U j).sub_mem (hw₂ j) (hw₁ j)))
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (hU i) _ hmem1 hmem2)

private lemma exists_coprime_prod_ideal {R ι : Type*} [CommRing R] (s : Finset ι)
    {I : Ideal R} {J : ι → Ideal R} (hI : I.IsMaximal)
    (hJ : ∀ j ∈ s, (J j).IsMaximal ∧ J j ≠ I) :
    ∃ c ∈ I, ∃ b : ι → R, (∀ j ∈ s, b j ∈ J j) ∧ c + ∏ j ∈ s, b j = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, fun _ ↦ 1, fun _ h ↦ (Finset.notMem_empty _ h).elim, zero_add 1⟩
  | insert k s hks ih =>
    obtain ⟨c₀, hc₀, b₀, hb₀, hsum₀⟩ := ih (fun j hj ↦ hJ j (Finset.mem_insert_of_mem hj))
    obtain ⟨hk_max, hk_ne⟩ := hJ k (Finset.mem_insert_self k s)
    have hsup : I ⊔ J k = ⊤ := by
      by_contra hne_top
      exact hk_ne (hk_max.eq_of_le hI.ne_top
        (le_sup_right.trans (hI.eq_of_le hne_top le_sup_left).symm.le))
    obtain ⟨a_k, ha_k, d_k, hd_k, had_k⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top)
    let b : ι → R := fun j ↦ if j = k then d_k else b₀ j
    refine ⟨c₀ * a_k + c₀ * d_k + a_k * ∏ j ∈ s, b₀ j,
      I.add_mem (I.add_mem (I.mul_mem_right a_k hc₀) (I.mul_mem_right d_k hc₀))
        (I.mul_mem_right _ ha_k), b, fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · simpa [b] using hd_k
      · simpa [b, show j ≠ k from fun h ↦ hks (h ▸ hjs)] using hb₀ j hjs
    · have hprod : ∏ j ∈ s, b j = ∏ j ∈ s, b₀ j :=
        Finset.prod_congr rfl fun j hj ↦ by simp [b, show j ≠ k from fun h ↦ hks (h ▸ hj)]
      rw [Finset.prod_insert hks, hprod, show b k = d_k by simp [b]]
      calc c₀ * a_k + c₀ * d_k + a_k * ∏ j ∈ s, b₀ j + d_k * ∏ j ∈ s, b₀ j
          = (c₀ + ∏ j ∈ s, b₀ j) * (a_k + d_k) := by ring
        _ = 1 := by rw [hsum₀, had_k, one_mul]

private lemma isMaximal_of_isSimpleModule_quotient {R : Type*} [CommRing R] (I : Ideal R)
    [IsSimpleModule R (R ⧸ I)] : I.IsMaximal := by
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop ↦ ?_, fun J hIJ ↦ ?_⟩
  · subst htop
    have hsub : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    have hnt : Nontrivial (R ⧸ (⊤ : Ideal R)) := IsSimpleModule.nontrivial R (R ⧸ (⊤ : Ideal R))
    exact @false_of_nontrivial_of_subsingleton _ hnt hsub
  · obtain ⟨x, hxJ, hxI⟩ := exists_mem_notMem_of_lt hIJ
    let K : Submodule R (R ⧸ I) := Submodule.map (Submodule.mkQ I) (J : Submodule R R)
    have hKne : K ≠ ⊥ := fun hbot ↦ hxI <| (Submodule.Quotient.mk_eq_zero I).mp <| by
      have hm : Submodule.mkQ I x ∈ (⊥ : Submodule R (R ⧸ I)) :=
        hbot ▸ Submodule.mem_map_of_mem hxJ
      exact (Submodule.mem_bot R).mp hm
    have h1_mem : (1 : R ⧸ I) ∈ K :=
      ((eq_bot_or_eq_top K).resolve_left hKne).symm ▸ Submodule.mem_top
    obtain ⟨y, hyJ, hy1⟩ := Submodule.mem_map.mp h1_mem
    have hsub : y - 1 ∈ I := (Submodule.Quotient.eq I).mp hy1
    exact Ideal.eq_top_of_isUnit_mem J
      ((show (1 : R) = y - (y - 1) by ring) ▸ J.sub_mem hyJ (hIJ.le hsub)) isUnit_one

private lemma isMaximal_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {I : Ideal R} (hI : I.IsMaximal) : (I.map e.toRingHom).IsMaximal := by
  rw [Ideal.isMaximal_def] at hI ⊢
  refine ⟨fun htop ↦ hI.1 ?_, fun J hJ ↦ ?_⟩
  · obtain ⟨r, hr, hr1⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp
      (htop.symm ▸ Submodule.mem_top (x := (1 : S)))
    exact Ideal.eq_top_of_isUnit_mem I (e.injective (hr1.trans (map_one e).symm) ▸ hr) isUnit_one
  · obtain ⟨y, hyJ, hyI⟩ := exists_mem_notMem_of_lt hJ
    obtain ⟨x, rfl⟩ := e.surjective y
    have hIJ' : I < J.comap e.toRingHom := lt_of_le_of_ne
      (fun a ha ↦ hJ.le (Ideal.mem_map_of_mem _ ha))
      (fun heq ↦ hyI (Ideal.mem_map_of_mem _ (heq.symm ▸ hyJ)))
    have h1 : e 1 ∈ J := (show (1 : R) ∈ J.comap e.toRingHom from hI.2 _ hIJ' ▸ Submodule.mem_top)
    exact Ideal.eq_top_of_isUnit_mem J ((map_one e) ▸ h1) isUnit_one

private lemma exists_sSupIndep_perm_of_normal_not_isCyclic {q : ℕ} [Fact q.Prime]
    {G : Type*} [Group G] [Finite G] (hcopG : (Nat.card G).Coprime q)
    {A : Subgroup G} [A.Normal] [IsMulCommutative A] (hA_not_cyc : ¬ IsCyclic A)
    {W : Type*} [AddCommGroup W] [Module (ZMod q) W] [Nontrivial W]
    [DistribMulAction G W] [SMulCommClass G (ZMod q) W] [FaithfulSMul G W] :
    let ρ : Representation (ZMod q) G W := Representation.ofDistribMulAction (ZMod q) G W
    ∃ 𝒲 : Set (Submodule (ZMod q) W),
      𝒲.Nonempty ∧ sSupIndep 𝒲 ∧
      (∀ Y ∈ 𝒲, Y ≠ ⊥ ∧ Y ≠ ⊤) ∧
      ∀ (g : G), ∀ Y ∈ 𝒲, Y.map (ρ g) ∈ 𝒲 := by
  have hq : q.Prime := Fact.out
  let ρ : Representation (ZMod q) G W := Representation.ofDistribMulAction (ZMod q) G W
  let _ : CommGroup A := { Subgroup.toGroup A with mul_comm := mul_comm' }
  let R_A := (ZMod q)[A]
  have hcopA : (Nat.card A).Coprime q := hcopG.coprime_dvd_left A.card_subgroup_dvd_card
  have : NeZero (Nat.card A : ZMod q) := ⟨fun h0 ↦
    hq.not_dvd_one (hcopA.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h0) dvd_rfl)⟩
  have instCommA : SMulCommClass A (ZMod q) W := ⟨fun a c x ↦ smul_comm (a : G) c x⟩
  let ρ_A : Representation (ZMod q) A W := Representation.ofDistribMulAction (ZMod q) A W
  have : IsSemisimpleModule R_A ρ_A.asModule := inferInstance
  have : Finite R_A := Finite.of_injective (fun r : R_A ↦ (r.coeff : A → ZMod q)) fun a b h ↦ by
    ext x; exact congrFun h x
  let annSubmodule : Ideal R_A → Submodule (ZMod q) W :=
    fun I ↦ ⨅ r ∈ (I : Set R_A), LinearMap.ker (ρ_A.asAlgebraHom r)
  have mem_ann : ∀ {I : Ideal R_A} {v : W},
      v ∈ annSubmodule I ↔ ∀ r ∈ I, ρ_A.asAlgebraHom r v = 0 := fun {_ _} ↦ by
    simp [annSubmodule, Submodule.mem_iInf]
  let 𝓜 : Set (Ideal R_A) := {I : Ideal R_A | I.IsMaximal ∧ annSubmodule I ≠ ⊥}
  let 𝒲 : Set (Submodule (ZMod q) W) := annSubmodule '' 𝓜
  have hspan : sSup 𝒲 = ⊤ := by
    let U_R : Submodule R_A ρ_A.asModule :=
      { carrier := {x : ρ_A.asModule | ρ_A.asModuleEquiv x ∈ sSup 𝒲}
        zero_mem' := by simp
        add_mem' := fun hx hy ↦ (sSup 𝒲).add_mem hx hy
        smul_mem' := fun t x hx ↦ by
          have ht : ∀ Y ∈ 𝒲, ∀ w ∈ Y, ρ_A.asAlgebraHom t w ∈ Y := by
            rintro _ ⟨I, -, rfl⟩ w hw
            rw [mem_ann] at hw ⊢
            intro r hr
            rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_comm r t,
              map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hw r hr, map_zero]
          have hmap_le : (sSup 𝒲).map (ρ_A.asAlgebraHom t) ≤ sSup 𝒲 := by
            conv_lhs => rw [sSup_eq_iSup]
            rw [Submodule.map_iSup]
            refine iSup_le fun Y ↦ ?_
            rw [Submodule.map_iSup]
            exact iSup_le fun hY _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ le_sSup hY (ht Y hY w hw)
          exact hmap_le (Submodule.mem_map_of_mem hx) }
    have hUR_top : U_R = ⊤ := top_unique <| by
      rw [← IsSemisimpleModule.sSup_simples_eq_top]
      refine sSup_le fun N hN ↦ ?_
      have : IsSimpleModule R_A N := hN
      have : Nontrivial N := IsSimpleModule.nontrivial R_A N
      obtain ⟨s₀, hs₀_ne⟩ := exists_ne (0 : N)
      let ev : R_A →ₗ[R_A] N := LinearMap.toSpanSingleton R_A N s₀
      have hev_ne : LinearMap.range ev ≠ ⊥ := fun hbot ↦ hs₀_ne <| by
        have hm : s₀ ∈ (⊥ : Submodule R_A N) := hbot ▸ ⟨1, by simp [ev]⟩
        exact (Submodule.mem_bot R_A).mp hm
      have hev_surj : Function.Surjective ev :=
        LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range ev)).resolve_left hev_ne)
      let I : Ideal R_A := LinearMap.ker ev
      have : IsSimpleModule R_A (R_A ⧸ I) :=
        IsSimpleModule.congr (LinearMap.quotKerEquivOfSurjective ev hev_surj)
      have hI_max : I.IsMaximal := isMaximal_of_isSimpleModule_quotient I
      have hN_le_ann : ∀ y : N, ρ_A.asModuleEquiv y.val ∈ annSubmodule I := fun y ↦ by
        rw [mem_ann]; intro r hr; obtain ⟨t, ht⟩ := hev_surj y
        have hrs : r • y = 0 := by
          rw [← ht]; change r • (t • s₀) = 0; rw [← mul_smul, mul_comm r t, mul_smul]
          change t • ev r = 0; rw [LinearMap.mem_ker.mp hr, smul_zero]
        have hrs_val : r • y.val = 0 := congrArg Subtype.val hrs
        have hrs_eq : ρ_A.asModuleEquiv (r • y.val) = 0 := by rw [hrs_val, map_zero]
        rwa [Representation.asModuleEquiv_map_smul] at hrs_eq
      have hI_mem : I ∈ 𝓜 := ⟨hI_max, fun hbot ↦ hs₀_ne <| Subtype.ext <|
        ρ_A.asModuleEquiv.injective <| (Submodule.mem_bot (ZMod q)).mp (hbot ▸ hN_le_ann s₀)⟩
      intro x hxN
      change ρ_A.asModuleEquiv x ∈ sSup 𝒲
      exact le_sSup (show annSubmodule I ∈ 𝒲 from ⟨I, hI_mem, rfl⟩) (hN_le_ann ⟨x, hxN⟩)
    rw [eq_top_iff]
    exact fun v _ ↦ (show ρ_A.asModuleEquiv.symm v ∈ U_R from hUR_top.symm ▸ Submodule.mem_top)
  have hdisj_fin : ∀ {I : Ideal R_A}, I ∈ 𝓜 → ∀ (s : Finset (Ideal R_A)),
      (∀ J ∈ s, J ∈ 𝓜 ∧ J ≠ I) → Disjoint (annSubmodule I) (⨆ J ∈ s, annSubmodule J) := by
    intro I hI s hs; rw [Submodule.disjoint_def]; intro v hvI hvs
    obtain ⟨c, hcI, b, hbJ, hcb1⟩ :=
      exists_coprime_prod_ideal s hI.1 (fun J hJ ↦ ⟨(hs J hJ).1.1, (hs J hJ).2⟩)
    let P_prod : R_A := ∏ J ∈ s, b J
    have hle_ker : (⨆ J ∈ s, annSubmodule J) ≤ LinearMap.ker (ρ_A.asAlgebraHom P_prod) :=
      iSup₂_le fun J₀ hJ₀ y hy ↦ LinearMap.mem_ker.mpr <| by
        rw [show P_prod = (∏ J ∈ s.erase J₀, b J) * b J₀ by
          rw [mul_comm, Finset.mul_prod_erase s b hJ₀], map_mul, Module.End.mul_eq_comp,
          LinearMap.comp_apply, mem_ann.mp hy (b J₀) (hbJ J₀ hJ₀), map_zero]
    have hPv : ρ_A.asAlgebraHom P_prod v = 0 := LinearMap.mem_ker.mp (hle_ker hvs)
    calc v = ρ_A.asAlgebraHom (c + P_prod) v := by
            rw [hcb1, map_one, Module.End.one_eq_id, LinearMap.id_apply]
      _ = 0 := by rw [map_add, LinearMap.add_apply, mem_ann.mp hvI c hcI, hPv, add_zero]
  have hindep_W : sSupIndep 𝒲 := by
    classical
    rintro _ ⟨I, hI, rfl⟩
    let s_fin : Finset (Ideal R_A) := (Set.toFinite (𝓜 \ {I})).toFinset
    refine (hdisj_fin hI s_fin fun J hJ ↦ (Set.Finite.mem_toFinset _).mp hJ).mono_right (sSup_le ?_)
    rintro _ ⟨⟨J, hJ, rfl⟩, hnot⟩
    exact le_biSup annSubmodule ((Set.Finite.mem_toFinset _).mpr
      ⟨hJ, fun h ↦ hnot (Set.mem_singleton_iff.mpr (congrArg annSubmodule h))⟩)
  have hsemilin : ∀ (g : G) (r : R_A) (v : W),
      g • (ρ_A.asAlgebraHom r v) =
        ρ_A.asAlgebraHom (MonoidAlgebra.domCongr (ZMod q) (ZMod q)
          (MulAut.conjNormal g : A ≃* A) r) (g • v) := by
    intro g r v
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, smul_add, ih₁, ih₂]
    | single a c =>
      rw [MonoidAlgebra.domCongr_single, Representation.asAlgebraHom_single,
        Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
        Representation.ofDistribMulAction_apply_apply,
        Representation.ofDistribMulAction_apply_apply]
      change g • (c • ((a : G) • v)) = c • ((g * (a : G) * g⁻¹) • (g • v))
      rw [smul_comm g c, mul_smul, mul_smul, inv_smul_smul]
  refine ⟨𝒲, ?_, hindep_W, ?_, ?_⟩
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sSup_empty] at hspan
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact hw ((Submodule.mem_bot (ZMod q)).mp (hspan ▸ Submodule.mem_top (x := w)))
  · rintro _ ⟨I, hI, rfl⟩
    refine ⟨hI.2, fun htop ↦ hA_not_cyc ?_⟩
    have : I.IsMaximal := hI.1
    let _ : Field (R_A ⧸ I) := Ideal.Quotient.field I
    have : Finite (R_A ⧸ I) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
    let ψ : A →* (R_A ⧸ I)ˣ :=
      ((Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of (ZMod q) A)).toHomUnits
    refine isCyclic_of_injective ψ ((MonoidHom.ker_eq_bot_iff ψ).mp (eq_bot_iff.mpr fun a ha ↦ ?_))
    have hmemI : MonoidAlgebra.of (ZMod q) A a - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      exact sub_eq_zero.mpr (congrArg Units.val (MonoidHom.mem_ker.mp ha))
    refine Subgroup.mem_bot.mpr (Subtype.ext (eq_of_smul_eq_smul fun v : W ↦ ?_))
    have h0 := mem_ann.mp (htop.symm ▸ Submodule.mem_top (x := v)) _ hmemI
    rw [map_sub, map_one, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
      Representation.asAlgebraHom_of, Representation.ofDistribMulAction_apply_apply] at h0
    rw [OneMemClass.coe_one, one_smul]; exact sub_eq_zero.mp h0
  · rintro g _ ⟨I, hI, rfl⟩
    let e_g : R_A ≃+* R_A :=
      (MonoidAlgebra.domCongr (ZMod q) (ZMod q) (MulAut.conjNormal g : A ≃* A)).toRingEquiv
    let I' : Ideal R_A := I.map e_g.toRingHom
    have heq_sub : (annSubmodule I).map (ρ g) = annSubmodule I' := by
      ext w; simp only [Submodule.mem_map, mem_ann]
      refine ⟨?_, fun hw ↦ ⟨g⁻¹ • w, fun r hr ↦ ?_, smul_inv_smul g w⟩⟩
      · rintro ⟨v, hv, rfl⟩ r' hr'
        obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e_g.surjective).mp hr'
        change ρ_A.asAlgebraHom (e_g r) (g • v) = 0
        have h1 := hsemilin g r v; rw [hv r hr, smul_zero] at h1; exact h1.symm
      · have h1 := hsemilin g r (g⁻¹ • w); rw [smul_inv_smul] at h1
        have h2 := h1.trans (hw (e_g r) (Ideal.mem_map_of_mem e_g.toRingHom hr))
        simpa using congrArg (g⁻¹ • ·) h2
    refine ⟨I', ⟨isMaximal_map_ringEquiv e_g hI.1, ?_⟩, heq_sub.symm⟩
    rw [← heq_sub]; intro hbot; apply hI.2; rw [eq_bot_iff]; intro v hv
    have hgv : g • v = 0 := (Submodule.mem_bot (ZMod q)).mp (hbot ▸ Submodule.mem_map_of_mem hv)
    exact (Submodule.mem_bot (ZMod q)).mpr (by simpa using congrArg (g⁻¹ • ·) hgv)

private lemma natCard_prod_of_isCompl {R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {U₁ U₂ : Submodule R W} (hc : IsCompl U₁ U₂) :
    Nat.card U₁ * Nat.card U₂ = Nat.card W := by
  let f : U₁ × U₂ →ₗ[R] W := U₁.subtype.coprod U₂.subtype
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy ↦ ?_, fun w ↦ ?_⟩
    · change (x₁ : W) + (x₂ : W) = (y₁ : W) + (y₂ : W) at hxy
      have hdiff : (x₁ : W) - y₁ = (y₂ : W) - x₂ :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (y₂ : W), ← hxy])
      have hz : (x₁ : W) - y₁ = 0 := Submodule.disjoint_def.mp hc.disjoint _
        (U₁.sub_mem x₁.property y₁.property) (hdiff ▸ U₂.sub_mem y₂.property x₂.property)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp hz))
        (Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hz)).symm)
    · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
        Submodule.mem_sup.mp (codisjoint_iff.mp hc.codisjoint ▸ Submodule.mem_top (x := w))
      exact ⟨(⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩), rfl⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

/-- **Odd-Order Nilpotent Regular Orbit Theorem**: if $q$ is an odd prime, $V$ is a finite
`(ZMod q)`-module, and $H$ is a finite nilpotent group of odd order coprime to $q$ acting faithfully
and `(ZMod q)`-linearly on $V$, then there exists $v \in V$ whose stabilizer in $H$ is trivial
(`MulAction.stabilizer H v = ⊥`). -/
theorem DistribMulAction.exists_stabilizer_eq_bot_of_odd_isNilpotent
    {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    (hodd : Odd (Nat.card H)) (hcop : (Nat.card H).Coprime q)
    {V : Type*} [AddCommGroup V] [Module (ZMod q) V] [Finite V]
    [DistribMulAction H V] [SMulCommClass (ZMod q) H V] [FaithfulSMul H V] :
    ∃ v : V, MulAction.stabilizer H v = ⊥ := by
  have hq : q.Prime := Fact.out
  suffices main : ∀ (n : ℕ) {G : Type _} [Group G] [Finite G] [Group.IsNilpotent G]
      (hoddG : Odd (Nat.card G)) (hcopG : (Nat.card G).Coprime q)
      {W : Type _} [AddCommGroup W] [Module (ZMod q) W] [Finite W]
      [DistribMulAction G W] [SMulCommClass G (ZMod q) W] [FaithfulSMul G W],
      Nat.card G + Nat.card W = n → ∃ w : W, MulAction.stabilizer G w = ⊥ by
    have : SMulCommClass H (ZMod q) V := SMulCommClass.symm (ZMod q) H V
    exact main (Nat.card H + Nat.card V) hodd hcop rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hoddG hcopG W _ _ _ _ _ _ hmeas
    by_cases hG_sub : Subsingleton G
    · exact ⟨0, eq_bot_iff.mpr fun g _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim g 1)⟩
    rw [not_subsingleton_iff_nontrivial] at hG_sub
    have hW_nt : Nontrivial W := by
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      by_contra hsubW; rw [not_nontrivial_iff_subsingleton] at hsubW
      exact hg (eq_of_smul_eq_smul fun w : W ↦ Subsingleton.elim (g • w) (1 • w))
    have : NeZero (Nat.card G : ZMod q) := ⟨fun h0 ↦
      hq.not_dvd_one (hcopG.gcd_eq_one ▸
        Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp h0) dvd_rfl)⟩
    let ρ : Representation (ZMod q) G W := Representation.ofDistribMulAction (ZMod q) G W
    have hss : Representation.IsSemisimpleRepresentation ρ := inferInstance
    have apply_sub : ∀ (G₀ : Subgroup G) [Group.IsNilpotent G₀] (U₀ : Submodule (ZMod q) W)
        (hinv : ∀ (g : G₀) (u : W), u ∈ U₀ → (g : G) • u ∈ U₀)
        (hlt : (Nat.card G₀ ≤ Nat.card G ∧ Nat.card U₀ < Nat.card W) ∨
               (Nat.card G₀ < Nat.card G ∧ Nat.card U₀ ≤ Nat.card W)),
        ∃ u ∈ U₀, ∀ g : G₀, (g : G) • u = u → ∀ w ∈ U₀, (g : G) • w = w := by
      intro G₀ _ U₀ hinv hlt
      let ρ₀ : G₀ →* (U₀ →ₗ[ZMod q] U₀) :=
        { toFun := fun g ↦ (ρ (g : G)).restrict (hinv g)
          map_one' := by ext u; exact one_smul G u.val
          map_mul' := fun g₁ g₂ ↦ by ext u; exact mul_smul g₁.val g₂.val u.val }
      let K₀ : Subgroup G₀ := ρ₀.ker
      let actQ : (G₀ ⧸ K₀) →* (U₀ →ₗ[ZMod q] U₀) := QuotientGroup.lift K₀ ρ₀ fun _ hg ↦ hg
      let instAct : DistribMulAction (G₀ ⧸ K₀) U₀ :=
        { smul := fun gbar u ↦ actQ gbar u
          one_smul := fun u ↦ by
            change actQ 1 u = u; rw [map_one, Module.End.one_eq_id, LinearMap.id_apply]
          mul_smul := fun g₁ g₂ u ↦ by
            change actQ (g₁ * g₂) u = actQ g₁ (actQ g₂ u)
            rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
          smul_zero := fun gbar ↦ map_zero (actQ gbar)
          smul_add := fun gbar u₁ u₂ ↦ map_add (actQ gbar) u₁ u₂ }
      let _ : DistribMulAction (G₀ ⧸ K₀) U₀ := instAct
      have instComm : SMulCommClass (G₀ ⧸ K₀) (ZMod q) U₀ :=
        ⟨fun gbar c u ↦ map_smul (actQ gbar) c u⟩
      have instFaith : FaithfulSMul (G₀ ⧸ K₀) U₀ := ⟨fun {q₁ q₂} hq_eq ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective K₀ q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective K₀ q₂
        apply QuotientGroup.eq.mpr; rw [MonoidHom.mem_ker]; ext u
        have h1 : ρ₀ g₁ (ρ₀ (g₁⁻¹ * g₂) u) = ρ₀ g₁ u := by
          rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel_left]
          exact (hq_eq u).symm
        have h2 := congrArg (ρ₀ g₁⁻¹) h1
        simpa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul] using
          congrArg Subtype.val h2⟩
      have hdvd_Q₀ : Nat.card (G₀ ⧸ K₀) ∣ Nat.card G₀ :=
        ⟨Nat.card K₀, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup K₀]⟩
      have hdvd_G : Nat.card (G₀ ⧸ K₀) ∣ Nat.card G := hdvd_Q₀.trans G₀.card_subgroup_dvd_card
      have hcard_Q₀_le : Nat.card (G₀ ⧸ K₀) ≤ Nat.card G₀ := Nat.le_of_dvd Nat.card_pos hdvd_Q₀
      have hmeas_lt : Nat.card (G₀ ⧸ K₀) + Nat.card U₀ < n := by
        rw [← hmeas]; rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      obtain ⟨u₀, hu₀⟩ := ih (Nat.card (G₀ ⧸ K₀) + Nat.card U₀) hmeas_lt
        (Odd.of_dvd_nat hoddG hdvd_G) (hcopG.coprime_dvd_left hdvd_G) rfl
      refine ⟨u₀.val, u₀.property, fun g hg w hw ↦ ?_⟩
      have hmem : QuotientGroup.mk' K₀ g ∈ MulAction.stabilizer (G₀ ⧸ K₀) u₀ := Subtype.ext hg
      have hker : g ∈ K₀ := by
        rw [← QuotientGroup.ker_mk' K₀, MonoidHom.mem_ker]; exact Subgroup.mem_bot.mp (hu₀ ▸ hmem)
      exact congrArg Subtype.val (LinearMap.congr_fun (MonoidHom.mem_ker.mp hker) ⟨w, hw⟩)
    by_cases hred : ∃ S : Subrepresentation ρ, ⊥ < S ∧ S < ⊤
    · obtain ⟨S₁, hS₁_bot, hS₁_top⟩ := hred
      obtain ⟨S₂, hcompl⟩ := exists_isCompl S₁
      have hdisj : Disjoint S₁.toSubmodule S₂.toSubmodule :=
        disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot)
      have hcodisj : Codisjoint S₁.toSubmodule S₂.toSubmodule :=
        codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top)
      have : Nontrivial S₁.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr fun h ↦
        hS₁_bot.ne' (Subrepresentation.toSubmodule_injective (h.trans rfl))
      have : Nontrivial S₂.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr fun h ↦ by
        have h2 : S₂ = ⊥ := Subrepresentation.toSubmodule_injective (h.trans rfl)
        exact hS₁_top.ne (by simpa [h2] using hcompl.sup_eq_top)
      have hprod_card := natCard_prod_of_isCompl (IsCompl.mk hdisj hcodisj)
      have hcard_top : Nat.card ↥(⊤ : Subgroup G) ≤ Nat.card G :=
        (Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv).le
      obtain ⟨w₁, hw₁, hstab₁⟩ := apply_sub ⊤ S₁.toSubmodule
        (fun g _ hu ↦ S₁.apply_mem_toSubmodule g.val hu)
        (.inl ⟨hcard_top, hprod_card ▸ lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card⟩)
      obtain ⟨w₂, hw₂, hstab₂⟩ := apply_sub ⊤ S₂.toSubmodule
        (fun g _ hu ↦ S₂.apply_mem_toSubmodule g.val hu)
        (.inl ⟨hcard_top, hprod_card ▸ lt_mul_of_one_lt_left Nat.card_pos Finite.one_lt_card⟩)
      refine ⟨w₁ + w₂, eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_⟩
      change g • (w₁ + w₂) = w₁ + w₂ at hg; rw [smul_add] at hg
      have hdiff : g • w₁ - w₁ = w₂ - g • w₂ :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm w₂, ← hg])
      have hgw₁ : g • w₁ = w₁ := sub_eq_zero.mp <| Submodule.disjoint_def.mp hdisj _
        (S₁.toSubmodule.sub_mem (S₁.apply_mem_toSubmodule g hw₁) hw₁)
        (hdiff ▸ S₂.toSubmodule.sub_mem hw₂ (S₂.apply_mem_toSubmodule g hw₂))
      have hgw₂ : g • w₂ = w₂ := (sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr hgw₁))).symm
      refine eq_of_smul_eq_smul fun w : W ↦ ?_
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ :=
        Submodule.mem_sup.mp (codisjoint_iff.mp hcodisj ▸ Submodule.mem_top (x := w))
      rw [smul_add, one_smul, hstab₁ ⟨g, trivial⟩ hgw₁ u₁ hu₁, hstab₂ ⟨g, trivial⟩ hgw₂ u₂ hu₂]
    · have hirr : ∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤ := fun S ↦
        (eq_bot_or_bot_lt S).imp_right fun hbot ↦
          (eq_top_or_lt_top S).resolve_right fun htop ↦ hred ⟨S, hbot, htop⟩
      by_cases hall_cyc : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A
      · have : IsCyclic G :=
          Group.IsNilpotent.isCyclic_of_odd_of_forall_normal_isMulCommutative_isCyclic
            hoddG hall_cyc
        have : IsMulCommutative G := IsCyclic.isMulCommutative
        obtain ⟨w, hw⟩ := exists_ne (0 : W)
        refine ⟨w, eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_⟩
        change g • w = w at hg
        let FixSub : Subrepresentation ρ :=
          { toSubmodule := LinearMap.ker (ρ g - LinearMap.id)
            apply_mem_toSubmodule := fun h x hx ↦ by
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
              change g • x = x at hx; change g • (h • x) = h • x
              rw [← mul_smul, mul_comm' g h, mul_smul, hx] }
        have hw_mem : w ∈ FixSub.toSubmodule := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hg)
        have hFix_ne : FixSub ≠ ⊥ := fun hbot ↦ hw <| by
          have hb : FixSub.toSubmodule = (⊥ : Submodule (ZMod q) W) :=
            congrArg Subrepresentation.toSubmodule hbot
          rw [hb] at hw_mem
          exact (Submodule.mem_bot (ZMod q)).mp hw_mem
        have hFix_top : FixSub.toSubmodule = ⊤ :=
          congrArg Subrepresentation.toSubmodule ((hirr FixSub).resolve_left hFix_ne)
        refine eq_of_smul_eq_smul fun x : W ↦ ?_
        rw [one_smul]
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hFix_top.symm ▸ Submodule.mem_top (x := x)))
      · push Not at hall_cyc
        obtain ⟨A, hA_norm, hA_comm, hA_not_cyc⟩ := hall_cyc
        obtain ⟨𝒲, ⟨W₁, hW₁_mem⟩, hindep_W, hW_nontriv, hmap_W⟩ :=
          exists_sSupIndep_perm_of_normal_not_isCyclic hcopG hA_not_cyc (W := W)
        obtain ⟨hW₁_ne_bot, hW₁_ne_top⟩ := hW_nontriv W₁ hW₁_mem
        let S_stab : Subgroup G :=
          { carrier := {g : G | W₁.map (ρ g) = W₁}
            one_mem' := by
              change W₁.map (ρ 1) = W₁; rw [map_one, Module.End.one_eq_id, Submodule.map_id]
            mul_mem' := fun {g₁ g₂} hg₁ hg₂ ↦ by
              change W₁.map (ρ (g₁ * g₂)) = W₁
              change W₁.map (ρ g₁) = W₁ at hg₁; change W₁.map (ρ g₂) = W₁ at hg₂
              rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, hg₂, hg₁]
            inv_mem' := fun {g} hg ↦ by
              change W₁.map (ρ g⁻¹) = W₁; change W₁.map (ρ g) = W₁ at hg
              conv_lhs => rw [← hg]
              rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
                map_one, Module.End.one_eq_id, Submodule.map_id] }
        have hS_lt_top : S_stab < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
          let S_rep : Subrepresentation ρ :=
            { toSubmodule := W₁
              apply_mem_toSubmodule := fun g _ hv ↦ by
                have hg : g ∈ S_stab := htop.symm ▸ Subgroup.mem_top g
                change W₁.map (ρ g) = W₁ at hg; exact hg ▸ Submodule.mem_map_of_mem hv }
          rcases hirr S_rep with hbot | htop'
          · exact hW₁_ne_bot (congrArg Subrepresentation.toSubmodule hbot)
          · exact hW₁_ne_top (congrArg Subrepresentation.toSubmodule htop')
        obtain ⟨M, hSM, hM_max⟩ :=
          Finite.exists_le_maximal (p := fun K : Subgroup G ↦ K < ⊤) hS_lt_top
        have hM_coat : IsCoatom M := ⟨hM_max.prop.ne, fun K hMK ↦ by
          by_contra hK_ne
          exact hMK.ne (hM_max.eq_of_le (lt_top_iff_ne_top.mpr hK_ne) hMK.le)⟩
        have hM_norm : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
          Group.normalizerCondition_of_isNilpotent hM_coat
        have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM_coat.1
        let p := (Nat.card (G ⧸ M)).minFac
        have hp : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨xbar, hxbar_ord⟩ :=
          exists_prime_orderOf_dvd_card' (G := G ⧸ M) p (Nat.minFac_dvd _)
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M xbar
        have hmk_M_iff : ∀ y : G, QuotientGroup.mk' M y = 1 ↔ y ∈ M := fun y ↦ by
          rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        have hx_not_M : x ∉ M := fun hxM ↦ hp.ne_one <| hxbar_ord.symm.trans <| by
          rw [(hmk_M_iff x).mpr hxM, orderOf_one]
        have hxp_M : x ^ p ∈ M :=
          (hmk_M_iff (x ^ p)).mp (by rw [map_pow, ← hxbar_ord, pow_orderOf_eq_one])
        have hzpow_top : Subgroup.zpowers (QuotientGroup.mk' M x) = ⊤ := by
          have hlt_comap : M < (Subgroup.zpowers (QuotientGroup.mk' M x)).comap
              (QuotientGroup.mk' M) :=
            lt_of_le_of_ne ((QuotientGroup.ker_mk' M).symm.le.trans (MonoidHom.ker_le_comap _ _))
              fun heq ↦ hx_not_M (heq ▸ Subgroup.mem_zpowers _)
          have hm := congrArg (Subgroup.map (QuotientGroup.mk' M)) (hM_coat.2 _ hlt_comap)
          rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M),
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at hm
        have hp_odd : Odd p := Odd.of_dvd_nat hoddG <| by
          have hQM_card : Nat.card (G ⧸ M) = p := by
            rw [← Subgroup.card_top (G := G ⧸ M), ← hzpow_top, Nat.card_zpowers, hxbar_ord]
          rw [← hQM_card, ← M.index_eq_card]; exact ⟨Nat.card M, M.index_mul_card.symm⟩
        have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
        have hG_decomp : ∀ g : G, ∃ (r : ℕ), r < p ∧ ∃ m : M, g = x ^ r * (m : G) := fun g ↦ by
          obtain ⟨z_int, hz⟩ := Subgroup.mem_zpowers_iff.mp
            (hzpow_top.symm ▸ Subgroup.mem_top (QuotientGroup.mk' M g))
          have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
          let r : ℕ := (z_int % p).toNat
          have hr_lt : r < p := by
            have := Int.emod_lt_of_pos z_int hp_pos
            have := Int.emod_nonneg z_int hp_pos.ne'; omega
          rw [zpow_eq_pow_emod hp.pos (by rw [← map_pow, (hmk_M_iff _).mpr hxp_M]) z_int,
            ← map_pow] at hz
          have hmM : (x ^ r)⁻¹ * g ∈ M :=
            (hmk_M_iff _).mp (by rw [map_mul, map_inv, hz, inv_mul_cancel])
          exact ⟨r, hr_lt, ⟨(x ^ r)⁻¹ * g, hmM⟩, by simp⟩
        let 𝒪₀ : Set (Submodule (ZMod q) W) := (fun m : M ↦ W₁.map (ρ (m : G))) '' Set.univ
        let 𝒪 : Fin p → Set (Submodule (ZMod q) W) :=
          fun k ↦ (fun m : M ↦ W₁.map (ρ (x ^ k.val * (m : G)))) '' Set.univ
        have h𝒪_sub : ∀ k : Fin p, 𝒪 k ⊆ 𝒲 := by
          rintro k _ ⟨m, -, rfl⟩; exact hmap_W (x ^ k.val * (m : G)) W₁ hW₁_mem
        have h𝒪_disj : ∀ ⦃i j : Fin p⦄, i ≠ j → Disjoint (𝒪 i) (𝒪 j) := by
          have aux : ∀ {i j : Fin p}, i.val < j.val → Disjoint (𝒪 i) (𝒪 j) := by
            intro i j hij; rw [Set.disjoint_left]
            rintro _ ⟨m₁, -, rfl⟩ ⟨m₂, -, heq⟩
            dsimp only at heq
            have hstab_mem : (m₁ : G)⁻¹ * (x ^ i.val)⁻¹ * (x ^ j.val * (m₂ : G)) ∈ S_stab := by
              change W₁.map (ρ ((m₁ : G)⁻¹ * (x ^ i.val)⁻¹ * (x ^ j.val * (m₂ : G)))) = W₁
              rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, heq, ← Submodule.map_comp,
                ← Module.End.mul_eq_comp, ← map_mul,
                show ((m₁ : G)⁻¹ * (x ^ i.val)⁻¹) * (x ^ i.val * (m₁ : G)) = 1 by group,
                map_one, Module.End.one_eq_id, Submodule.map_id]
            have hxdiff_M : x ^ (j.val - i.val) ∈ M := by
              have h1 := M.mul_mem (M.mul_mem m₁.property (hSM hstab_mem)) (M.inv_mem m₂.property)
              have heq_pow : (m₁ : G) * ((m₁ : G)⁻¹ * (x ^ i.val)⁻¹ * (x ^ j.val * (m₂ : G))) *
                  (m₂ : G)⁻¹ = x ^ (j.val - i.val) := by
                calc (m₁ : G) * ((m₁ : G)⁻¹ * (x ^ i.val)⁻¹ * (x ^ j.val * (m₂ : G))) * (m₂ : G)⁻¹
                    = (x ^ i.val)⁻¹ * (x ^ i.val * x ^ (j.val - i.val)) := by
                        rw [← pow_add, Nat.add_sub_of_le hij.le]; group
                  _ = x ^ (j.val - i.val) := inv_mul_cancel_left _ _
              rwa [heq_pow] at h1
            have hj_lt : j.val < p := j.isLt
            exact pow_ne_one_of_lt_orderOf (by omega : j.val - i.val ≠ 0) (by rw [hxbar_ord]; omega)
              (by rw [← map_pow, (hmk_M_iff _).mpr hxdiff_M])
          intro i j hij; exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim aux fun h ↦ (aux h).symm
        let U₀ : Submodule (ZMod q) W := sSup 𝒪₀
        let U : Fin p → Submodule (ZMod q) W := fun k ↦ U₀.map (ρ (x ^ k.val))
        have hU_eq_sSup : ∀ k : Fin p, U k = sSup (𝒪 k) := fun k ↦ by
          change (sSup 𝒪₀).map (ρ (x ^ k.val)) = sSup (𝒪 k)
          conv_lhs => rw [sSup_eq_iSup]
          rw [Submodule.map_iSup]
          refine le_antisymm (iSup_le fun Y ↦ ?_) (sSup_le ?_)
          · rw [Submodule.map_iSup]; refine iSup_le ?_
            rintro ⟨m, -, rfl⟩; dsimp only
            rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
            exact le_sSup ⟨m, trivial, rfl⟩
          · rintro _ ⟨m, -, rfl⟩; dsimp only
            rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
            refine le_trans ?_ (le_iSup (fun Y ↦ (⨆ (_ : Y ∈ 𝒪₀), Y).map (ρ (x ^ k.val)))
              (W₁.map (ρ (m : G))))
            exact Submodule.map_mono (le_iSup_of_le ⟨m, trivial, rfl⟩ le_rfl)
        have hU_indep : iSupIndep U := by
          classical
          have hind_sub : iSupIndep ((↑) : 𝒲 → Submodule (ZMod q) W) :=
            (sSupIndep_iff 𝒲).mp hindep_W
          have : Finite 𝒲 := Finite.of_injective Subtype.val Subtype.coe_injective
          intro k
          let s_k : Set 𝒲 := {w : 𝒲 | w.val ∈ 𝒪 k}
          let t_k : Set 𝒲 := {w : 𝒲 | ∃ j : Fin p, j ≠ k ∧ w.val ∈ 𝒪 j}
          have hdisj_st : Disjoint s_k t_k := Set.disjoint_left.mpr fun w hws ⟨j, hjk, hwj⟩ ↦
            Set.disjoint_left.mp (h𝒪_disj hjk.symm) hws hwj
          have hUk_eq : U k = ⨆ w ∈ s_k, (w : Submodule (ZMod q) W) := by
            rw [hU_eq_sSup k, sSup_eq_iSup]
            exact le_antisymm
              (iSup₂_le fun Y hY ↦ le_biSup (fun w : 𝒲 ↦ (w : Submodule (ZMod q) W))
                (show (⟨Y, h𝒪_sub k hY⟩ : 𝒲) ∈ s_k from hY))
              (iSup₂_le fun _ hw ↦ le_biSup id hw)
          have hUt_le : (⨆ (j) (_ : j ≠ k), U j) ≤ ⨆ w ∈ t_k, (w : Submodule (ZMod q) W) :=
            iSup₂_le fun j hjk ↦ by
              rw [hU_eq_sSup j, sSup_eq_iSup]
              exact iSup₂_le fun Y hY ↦ le_biSup (fun w : 𝒲 ↦ (w : Submodule (ZMod q) W))
                (show (⟨Y, h𝒪_sub j hY⟩ : 𝒲) ∈ t_k from ⟨j, hjk, hY⟩)
          rw [hUk_eq]
          exact (hind_sub.disjoint_biSup_biSup' hdisj_st (Set.toFinite s_k)).mono_right hUt_le
        have hU₀_inv : ∀ (m : M) (u : W), u ∈ U₀ → (m : G) • u ∈ U₀ := fun m u hu ↦ by
          have hmap_le : U₀.map (ρ (m : G)) ≤ U₀ := by
            change (sSup 𝒪₀).map (ρ (m : G)) ≤ sSup 𝒪₀
            conv_lhs => rw [sSup_eq_iSup]
            rw [Submodule.map_iSup]; refine iSup_le fun _ ↦ ?_
            rw [Submodule.map_iSup]; refine iSup_le ?_
            rintro ⟨m', -, rfl⟩; dsimp only
            rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul]
            exact le_sSup (show W₁.map (ρ ((m * m' : M) : G)) ∈ 𝒪₀ from ⟨m * m', trivial, rfl⟩)
          exact hmap_le (Submodule.mem_map_of_mem hu)
        have hact_Uk : ∀ (r : ℕ) (m : M) (k : Fin p) {u : W}, u ∈ U₀ →
            (x ^ r * (m : G)) • (x ^ k.val • u) ∈ U ⟨(r + k.val) % p, Nat.mod_lt _ hp.pos⟩ := by
          intro r m k u hu
          let m₁ : G := (x ^ k.val)⁻¹ * (m : G) * x ^ k.val
          have hm₁ : m₁ ∈ M := by
            simpa [m₁, mul_assoc] using hM_norm.conj_mem (m : G) m.property (x ^ k.val)⁻¹
          let r_mod := (r + k.val) % p; let q_div := (r + k.val) / p
          let m₂ : G := (x ^ p) ^ q_div * m₁
          have hm₂ : m₂ ∈ M := M.mul_mem (M.pow_mem hxp_M _) hm₁
          have hmul_eq : x ^ r * (m : G) * x ^ k.val = x ^ r_mod * m₂ := by
            have hdiv : r + k.val = r_mod + p * q_div := (Nat.mod_add_div (r + k.val) p).symm
            calc x ^ r * (m : G) * x ^ k.val
                = x ^ (r + k.val) * m₁ := by simp [m₁, pow_add, mul_assoc]
              _ = x ^ (r_mod + p * q_div) * m₁ := by rw [← hdiv]
              _ = x ^ r_mod * m₂ := by rw [pow_add, pow_mul, mul_assoc]
          rw [← mul_smul, hmul_eq, mul_smul]
          exact Submodule.mem_map_of_mem (hU₀_inv ⟨m₂, hm₂⟩ u hu)
        have hW₁_le_U₀ : W₁ ≤ U₀ := le_sSup ⟨1, trivial, by
          dsimp only; rw [OneMemClass.coe_one, map_one, Module.End.one_eq_id, Submodule.map_id]⟩
        have hU_iSup_top : ⨆ k : Fin p, U k = ⊤ := by
          let SumRep : Subrepresentation ρ :=
            { toSubmodule := ⨆ k : Fin p, U k
              apply_mem_toSubmodule := fun g v hv ↦ by
                obtain ⟨r, -, m, rfl⟩ := hG_decomp g
                have hle : (⨆ k : Fin p, U k).map (ρ (x ^ r * (m : G))) ≤ ⨆ k : Fin p, U k := by
                  rw [Submodule.map_iSup]; refine iSup_le fun k ↦ ?_
                  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
                  exact Submodule.mem_iSup_of_mem ⟨(r + k.val) % p, Nat.mod_lt _ hp.pos⟩
                    (hact_Uk r m k hu)
                exact hle (Submodule.mem_map_of_mem hv) }
          have hW₁_le_U0 : W₁ ≤ U ⟨0, hp.pos⟩ := by
            simpa [U, pow_zero, map_one, Module.End.one_eq_id] using hW₁_le_U₀
          have hSum_ne : SumRep ≠ ⊥ := fun hbot ↦ hW₁_ne_bot <| le_bot_iff.mp <|
            (hW₁_le_U0.trans (le_iSup U ⟨0, hp.pos⟩)).trans
              (congrArg Subrepresentation.toSubmodule hbot).le
          exact congrArg Subrepresentation.toSubmodule ((hirr SumRep).resolve_left hSum_ne)
        have hM_lt_G : Nat.card M < Nat.card G :=
          (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hM_coat.1)).trans_eq Subgroup.card_top
        obtain ⟨u', hu'U₀, hstab_u'⟩ := apply_sub M U₀ hU₀_inv
          (.inr ⟨hM_lt_G, Nat.card_le_card_of_injective U₀.subtype U₀.subtype_injective⟩)
        obtain ⟨u₀, hu₀U₀, hu₀_ne, hstab_u₀⟩ : ∃ u₀ ∈ U₀, u₀ ≠ 0 ∧
            ∀ m : M, (m : G) • u₀ = u₀ → ∀ w ∈ U₀, (m : G) • w = w := by
          by_cases hu'0 : u' = 0
          · subst hu'0
            have hU₀_ne : U₀ ≠ ⊥ := fun hb ↦ hW₁_ne_bot (le_bot_iff.mp (hW₁_le_U₀.trans hb.le))
            have : Nontrivial U₀ := Submodule.nontrivial_iff_ne_bot.mpr hU₀_ne
            obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : U₀)
            exact ⟨u₀.val, u₀.property, fun h ↦ hu₀_ne (Subtype.ext h),
              fun m _ ↦ hstab_u' m (smul_zero (m : G))⟩
          · exact ⟨u', hu'U₀, hu'0, hstab_u'⟩
        let v_comp : Fin p → W :=
          fun k ↦ if k.val = p - 1 then -(x ^ k.val • u₀) else x ^ k.val • u₀
        have hv_mem : ∀ k : Fin p, v_comp k ∈ U k := fun k ↦ by
          dsimp only [v_comp]; split_ifs
          · exact (U k).neg_mem (Submodule.mem_map_of_mem hu₀U₀)
          · exact Submodule.mem_map_of_mem hu₀U₀
        refine ⟨∑ k : Fin p, v_comp k, eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_⟩
        change g • ∑ k : Fin p, v_comp k = ∑ k : Fin p, v_comp k at hg
        obtain ⟨r, hr_lt, m, rfl⟩ := hG_decomp g
        rcases eq_or_ne r 0 with rfl | hr_ne
        · simp only [pow_zero, one_mul] at hg ⊢
          have hmv_mem : ∀ k : Fin p, (m : G) • v_comp k ∈ U k := fun k ↦ by
            have hk_id : (⟨(0 + k.val) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = k :=
              Fin.ext (by simp [Nat.mod_eq_of_lt k.isLt])
            have hmem0 : (m : G) • (x ^ k.val • u₀) ∈ U k := by
              have h0 := hact_Uk 0 m k hu₀U₀; rw [hk_id, pow_zero, one_mul] at h0; exact h0
            dsimp only [v_comp]; split_ifs
            · rw [smul_neg]; exact (U k).neg_mem hmem0
            · exact hmem0
          rw [Finset.smul_sum] at hg
          have hcomp_eq := eq_zero_of_iSupIndep_sum_eq hU_indep hmv_mem hv_mem hg
          have hfix_Uk : ∀ (k : Fin p) (w : W), w ∈ U k → (m : G) • w = w := fun k w hw ↦ by
            have hk_eq := hcomp_eq k; dsimp only [v_comp] at hk_eq
            have hxk_eq : (m : G) • (x ^ k.val • u₀) = x ^ k.val • u₀ := by
              split_ifs at hk_eq
              · rwa [smul_neg, neg_inj] at hk_eq
              · exact hk_eq
            let mk : G := (x ^ k.val)⁻¹ * (m : G) * x ^ k.val
            have hmk_M : mk ∈ M := by
              simpa [mk, mul_assoc] using hM_norm.conj_mem (m : G) m.property (x ^ k.val)⁻¹
            have hmk_u₀ : mk • u₀ = u₀ := by
              simpa [mk, mul_smul] using congrArg ((x ^ k.val)⁻¹ • ·) hxk_eq
            obtain ⟨u, hu, rfl⟩ := hw
            change (m : G) • (x ^ k.val • u) = x ^ k.val • u
            calc (m : G) • (x ^ k.val • u) = x ^ k.val • (mk • u) := by simp [mk, mul_smul]
              _ = x ^ k.val • u := by rw [hstab_u₀ ⟨mk, hmk_M⟩ hmk_u₀ u hu]
          refine eq_of_smul_eq_smul fun w : W ↦ ?_
          rw [one_smul]
          exact Submodule.iSup_induction U (motive := fun z ↦ (m : G) • z = z)
            (hU_iSup_top.symm ▸ Submodule.mem_top) hfix_Uk (smul_zero (m : G))
            (fun _ _ h₁ h₂ ↦ by rw [smul_add, h₁, h₂])
        · let σ : Fin p ≃ Fin p :=
            { toFun := fun k ↦ ⟨(r + k.val) % p, Nat.mod_lt _ hp.pos⟩
              invFun := fun j ↦ ⟨(p - r + j.val) % p, Nat.mod_lt _ hp.pos⟩
              left_inv := fun k ↦ Fin.ext <| by
                dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show p - r + (r + k.val) = p + k.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt k.isLt]
              right_inv := fun j ↦ Fin.ext <| by
                dsimp only; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show r + (p - r + j.val) = p + j.val by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt] }
          let lhs_comp : Fin p → W := fun j ↦ (x ^ r * (m : G)) • v_comp (σ.symm j)
          have hlhs_mem : ∀ j : Fin p, lhs_comp j ∈ U j := fun j ↦ by
            let k := σ.symm j
            have hσk : σ k = j := σ.apply_symm_apply j
            have hmemk : (x ^ r * (m : G)) • (x ^ k.val • u₀) ∈ U j := hσk ▸ hact_Uk r m k hu₀U₀
            change (x ^ r * (m : G)) • v_comp k ∈ U j
            dsimp only [v_comp]; split_ifs
            · rw [smul_neg]; exact (U j).neg_mem hmemk
            · exact hmemk
          have hlhs_sum : ∑ j : Fin p, lhs_comp j = ∑ j : Fin p, v_comp j :=
            (Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl).trans (Finset.smul_sum.symm.trans hg)
          let j_last : Fin p := ⟨p - 1, by omega⟩
          have hj_eq := eq_zero_of_iSupIndep_sum_eq hU_indep hlhs_mem hv_mem hlhs_sum j_last
          let k₀ : Fin p := ⟨p - 1 - r, by omega⟩
          have hk₀_eq : σ.symm j_last = k₀ := σ.injective <| by
            rw [σ.apply_symm_apply]; refine Fin.ext ?_
            change p - 1 = (r + (p - 1 - r)) % p
            rw [show r + (p - 1 - r) = p - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          have hvk₀ : v_comp k₀ = x ^ (p - 1 - r) • u₀ := by
            have hne_last : k₀.val ≠ p - 1 := by dsimp [k₀]; omega
            simp [v_comp, k₀, hne_last]
          dsimp only [lhs_comp] at hj_eq
          rw [hk₀_eq, hvk₀, show v_comp j_last = -(x ^ (p - 1) • u₀) by simp [v_comp, j_last]]
            at hj_eq
          let m' : G := (x ^ (p - 1 - r))⁻¹ * (m : G) * x ^ (p - 1 - r)
          have hm'_M : m' ∈ M := by
            simpa [m', mul_assoc] using hM_norm.conj_mem (m : G) m.property (x ^ (p - 1 - r))⁻¹
          have hmul_last : x ^ r * (m : G) * x ^ (p - 1 - r) = x ^ (p - 1) * m' := by
            calc x ^ r * (m : G) * x ^ (p - 1 - r)
                = x ^ r * x ^ (p - 1 - r) * m' := by simp [m', mul_assoc]
              _ = x ^ (p - 1) * m' := by rw [← pow_add, show r + (p - 1 - r) = p - 1 by omega]
          rw [← mul_smul, hmul_last, mul_smul] at hj_eq
          have hm'_u₀ : m' • u₀ = -u₀ := by
            simpa [inv_smul_smul, smul_neg] using congrArg ((x ^ (p - 1))⁻¹ • ·) hj_eq
          have hm'2_u₀ : (((⟨m', hm'_M⟩ : M) ^ 2 : M) : G) • u₀ = u₀ := by
            rw [Subgroup.coe_pow, sq, mul_smul, hm'_u₀, smul_neg, hm'_u₀, neg_neg]
          let ρ_M : M →* (U₀ →ₗ[ZMod q] U₀) :=
            { toFun := fun s ↦ (ρ (s : G)).restrict (hU₀_inv s)
              map_one' := by ext u; exact one_smul G u.val
              map_mul' := fun s₁ s₂ ↦ by ext u; exact mul_smul s₁.val s₂.val u.val }
          have hm'2_ker : (⟨m', hm'_M⟩ : M) ^ 2 ∈ ρ_M.ker :=
            MonoidHom.mem_ker.mpr <| LinearMap.ext fun u ↦
              Subtype.ext (hstab_u₀ ((⟨m', hm'_M⟩ : M) ^ 2) hm'2_u₀ u.val u.property)
          have hdvd_M : Nat.card (M ⧸ ρ_M.ker) ∣ Nat.card M :=
            ⟨Nat.card ρ_M.ker, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ρ_M.ker]⟩
          have hdvd_QM : Nat.card (M ⧸ ρ_M.ker) ∣ Nat.card G :=
            hdvd_M.trans M.card_subgroup_dvd_card
          have hm'_ker : (⟨m', hm'_M⟩ : M) ∈ ρ_M.ker := by
            rw [← QuotientGroup.ker_mk' ρ_M.ker, MonoidHom.mem_ker]
            refine eq_one_of_sq_eq_one_of_odd (Odd.of_dvd_nat hoddG hdvd_QM) ?_
            rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
            exact hm'2_ker
          have hm'_fix : m' • u₀ = u₀ :=
            congrArg Subtype.val (LinearMap.congr_fun (MonoidHom.mem_ker.mp hm'_ker) ⟨u₀, hu₀U₀⟩)
          have h2u₀ : (2 : ZMod q) • u₀ = 0 := by
            rw [show (2 : ZMod q) = 1 + 1 by norm_num, add_smul, one_smul]
            exact add_eq_zero_iff_eq_neg.mpr (hm'_fix.symm.trans hm'_u₀)
          have h2_ne : (2 : ZMod q) ≠ 0 := fun h0 ↦
            hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)))
          exact (hu₀_ne ((smul_eq_zero.mp h2u₀).resolve_left h2_ne)).elim
end OddNilpotentRegularOrbit
/-! ### 3. Multiplicative elementary abelian $q$-group centralizer bridges -/

section MultiplicativeBridge
/-- **Multiplicative regular-orbit theorem for automorphisms of elementary abelian $q$-groups**:
if $q$ is an odd prime, $N$ is a finite commutative group of exponent dividing $q$, and $H$ is a
finite nilpotent group of odd order coprime to $q$ with an injective homomorphism
$\varphi : H \hookrightarrow \mathrm{Aut}(N)$, then there exists $v \in N$ whose stabilizer in $H$
is trivial ($\forall h \in H,\, \varphi(h)(v) = v \Rightarrow h = 1$). -/
theorem MulAut.exists_eq_of_odd_isNilpotent_elementaryAbelian
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    {N : Type*} [CommGroup N] [Finite N] (hexp : ∀ x : N, x ^ q = 1)
    {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    (hodd : Odd (Nat.card H)) (hcop : (Nat.card H).Coprime q)
    {φ : H →* MulAut N} (hφ : Function.Injective φ) :
    ∃ v : N, ∀ h : H, φ h v = v → h = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let V := Additive N
  let _ : Module (ZMod q) V := AddCommGroup.zmodModule fun v ↦
    Additive.toMul.injective (by rw [toMul_nsmul, toMul_zero, hexp])
  let _ : DistribMulAction H V :=
    { smul := fun h v ↦ Additive.ofMul (φ h (Additive.toMul v))
      one_smul := fun v ↦ by change Additive.ofMul (φ 1 (Additive.toMul v)) = v; rw [map_one]; rfl
      mul_smul := fun h₁ h₂ v ↦ by
        change Additive.ofMul (φ (h₁ * h₂) (Additive.toMul v)) =
          Additive.ofMul (φ h₁ (φ h₂ (Additive.toMul v))); rw [map_mul, MulAut.mul_apply]
      smul_zero := fun h ↦ by change Additive.ofMul (φ h 1) = 0; rw [map_one, ofMul_one]
      smul_add := fun h v₁ v₂ ↦ by
        change Additive.ofMul (φ h (Additive.toMul v₁ * Additive.toMul v₂)) =
          Additive.ofMul (φ h (Additive.toMul v₁)) + Additive.ofMul (φ h (Additive.toMul v₂))
        rw [map_mul, ofMul_mul] }
  have : SMulCommClass (ZMod q) H V := ⟨fun c h v ↦
    (ZMod.map_smul (DistribSMul.toAddMonoidHom V h) c v).symm⟩
  have : FaithfulSMul H V := ⟨fun {h₁ h₂} heq ↦ hφ <| MulEquiv.ext fun x ↦
    congrArg Additive.toMul (heq (Additive.ofMul x))⟩
  obtain ⟨v, hv⟩ := DistribMulAction.exists_stabilizer_eq_bot_of_odd_isNilpotent
    (q := q) hq2 hodd hcop (V := V)
  refine ⟨Additive.toMul v, fun h hh ↦ ?_⟩
  have hmem : h ∈ MulAction.stabilizer H v := Additive.toMul.injective hh
  rwa [hv, Subgroup.mem_bot] at hmem

/-- **Ambient centralizer bridge for normal elementary abelian $q$-subgroups**: if
$N \trianglelefteq G$ is a finite commutative normal subgroup of exponent dividing an odd prime $q$
and $H \le G$ is a finite nilpotent subgroup of odd order coprime to $q$, then there exists
$v \in N$ such that $H \cap C_G(\{v\}) = H \cap C_G(N)$. -/
theorem Subgroup.exists_inf_centralizer_singleton_eq_inf_centralizer_of_odd_isNilpotent
    {G : Type*} [Group G] {N H : Subgroup G} [N.Normal] [Finite N] [IsMulCommutative N]
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hexp : ∀ x ∈ N, x ^ q = 1)
    [Group.IsNilpotent H] (hodd : Odd (Nat.card H)) (hcop : (Nat.card H).Coprime q) :
    ∃ v ∈ N, H ⊓ Subgroup.centralizer {v} = H ⊓ Subgroup.centralizer (N : Set G) := by
  have : Finite H := Nat.finite_of_card_ne_zero (Odd.pos hodd).ne'
  let _ : CommGroup N := { Subgroup.toGroup N with mul_comm := mul_comm' }
  let ψ : H →* MulAut N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hker_eq : ψ.ker = (Subgroup.centralizer (N : Set G)).subgroupOf H := by
    ext h; simp only [ψ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.ext_iff, Subtype.ext_iff, MulAut.conjNormal_apply, MulAut.one_apply,
      Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    exact ⟨fun hh n hn ↦ eq_comm.mp (mul_inv_eq_iff_eq_mul.mp (hh ⟨n, hn⟩)),
      fun hh n ↦ by rw [← hh n.val n.property, mul_inv_cancel_right]⟩
  let φ : (H ⧸ ψ.ker) →* MulAut N := ψ.range.subtype.comp (QuotientGroup.rangeKerLift ψ)
  have hφ_inj : Function.Injective φ :=
    ψ.range.subtype_injective.comp (QuotientGroup.rangeKerLift_injective ψ)
  have hdvd : Nat.card (H ⧸ ψ.ker) ∣ Nat.card H :=
    ⟨Nat.card ψ.ker, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker]⟩
  obtain ⟨v, hv⟩ := MulAut.exists_eq_of_odd_isNilpotent_elementaryAbelian hq hq2
    (fun x ↦ Subtype.ext (hexp x.val x.property)) (Odd.of_dvd_nat hodd hdvd)
    (hcop.coprime_dvd_left hdvd) hφ_inj
  refine ⟨v.val, v.property, le_antisymm (fun g ⟨hgH, hgC⟩ ↦ ⟨hgH, ?_⟩)
    (inf_le_inf_left H (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr v.property)))⟩
  have hfix : φ (QuotientGroup.mk' ψ.ker ⟨g, hgH⟩) v = v := Subtype.ext <| by
    change g * v.val * g⁻¹ = v.val
    rw [← Subgroup.mem_centralizer_iff.mp hgC v.val rfl, mul_inv_cancel_right]
  have h1 := hv (QuotientGroup.mk' ψ.ker ⟨g, hgH⟩) hfix
  have hmem_ker : (⟨g, hgH⟩ : H) ∈ ψ.ker := by
    rw [← QuotientGroup.ker_mk' ψ.ker, MonoidHom.mem_ker]; exact h1
  rwa [hker_eq] at hmem_ker

/-- When $H \cap C_G(N) = \bot$, normal elementary abelian regular-orbit bridge yields $v \in N$
with $H \cap C_G(\{v\}) = \bot$. -/
theorem Subgroup.exists_inf_centralizer_singleton_eq_bot_of_odd_isNilpotent
    {G : Type*} [Group G] {N H : Subgroup G} [N.Normal] [Finite N] [IsMulCommutative N]
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hexp : ∀ x ∈ N, x ^ q = 1)
    [Group.IsNilpotent H] (hodd : Odd (Nat.card H)) (hcop : (Nat.card H).Coprime q)
    (hfaith : H ⊓ Subgroup.centralizer (N : Set G) = ⊥) :
    ∃ v ∈ N, H ⊓ Subgroup.centralizer {v} = ⊥ := by
  obtain ⟨v, hvN, hv⟩ :=
    Subgroup.exists_inf_centralizer_singleton_eq_inf_centralizer_of_odd_isNilpotent
      hq hq2 hexp hodd hcop (N := N) (H := H)
  exact ⟨v, hvN, hv.trans hfaith⟩
end MultiplicativeBridge
/-! ### 4. Domain-authentic `[Nontrivial]` positive and hypothesis-sharpness witnesses -/

section Witnesses
/-- **Sharpness witness for $p \neq 2$**: the quaternion group
$Q_8 = \mathrm{QuaternionGroup}(2)$ of order $8 = 2^3$ is a nontrivial non-cyclic $2$-group in which
every normal abelian subgroup (in fact every abelian subgroup) is cyclic. -/
theorem QuaternionGroup.nontrivial_and_isPGroup_two_and_not_isCyclic_of_two :
    Nontrivial (QuaternionGroup 2) ∧ IsPGroup 2 (QuaternionGroup 2) ∧
      ¬ IsCyclic (QuaternionGroup 2) ∧
      ∀ A : Subgroup (QuaternionGroup 2), A.Normal → IsMulCommutative A → IsCyclic A := by
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; decide
  have hnot_comm : ¬ IsMulCommutative (QuaternionGroup 2) := fun hc ↦ by
    have h := @mul_comm' (QuaternionGroup 2) _ hc (QuaternionGroup.a 1) (QuaternionGroup.xa 0)
    revert h; decide
  refine ⟨⟨QuaternionGroup.a 0, QuaternionGroup.a 1, by decide⟩, IsPGroup.of_card hcard,
    fun h ↦ hnot_comm (@IsCyclic.isMulCommutative _ _ h), fun A _ hAcomm ↦ ?_⟩
  obtain ⟨j, hj_le, hj_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ A.card_subgroup_dvd_card)
  interval_cases j
  · have : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp (by omega)
    exact isCyclic_of_subsingleton
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact isCyclic_of_prime_card (p := 2) hj_eq
  · by_contra hA_ncyc
    have hexp2 : ∀ x : A, x.val ^ 2 = 1 := fun x ↦ by
      obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show orderOf x ∣ 2 ^ 2 from hj_eq ▸ orderOf_dvd_natCard x)
      interval_cases r
      · rw [orderOf_eq_one_iff.mp hr]; rfl
      · exact congrArg Subtype.val (hr ▸ pow_orderOf_eq_one x)
      · exact (hA_ncyc (isCyclic_of_orderOf_eq_card x (hr.trans hj_eq.symm))).elim
    have hsub_two : ∀ g : QuaternionGroup 2, g ^ 2 = 1 →
        g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 2 := by decide
    let injMap : A → Fin 2 :=
      fun x ↦ if x.val = (QuaternionGroup.a 0 : QuaternionGroup 2) then 0 else 1
    have hinj : Function.Injective injMap := fun x y hxy ↦ Subtype.ext <| by
      dsimp only [injMap] at hxy
      rcases hsub_two x.val (hexp2 x) with hx | hx <;> rcases hsub_two y.val (hexp2 y) with hy | hy
      · exact hx.trans hy.symm
      · exfalso; rw [hx, hy] at hxy; revert hxy; decide
      · exfalso; rw [hx, hy] at hxy; revert hxy; decide
      · exact hx.trans hy.symm
    have := (Nat.card_le_card_of_injective injMap hinj).trans_eq (Nat.card_fin 2); omega
  · exfalso; have hA_top : A = ⊤ := Subgroup.eq_top_of_card_eq A (hj_eq.trans hcard.symm)
    exact hnot_comm ⟨⟨fun x y ↦ congrArg Subtype.val
      (mul_comm' (⟨x, hA_top.symm ▸ trivial⟩ : A) ⟨y, hA_top.symm ▸ trivial⟩)⟩⟩

/-- **Positive `[Nontrivial]` witness for **:
`Multiplicative (ZMod 9)` is a nontrivial finite odd $3$-group in which every normal abelian
subgroup is cyclic and the group itself is cyclic. -/
theorem IsPGroup.isCyclic_witness_multiplicative_zmod_nine :
    Nontrivial (Multiplicative (ZMod 9)) ∧ IsPGroup 3 (Multiplicative (ZMod 9)) ∧
      (∀ A : Subgroup (Multiplicative (ZMod 9)), A.Normal → IsMulCommutative A → IsCyclic A) ∧
      IsCyclic (Multiplicative (ZMod 9)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    IsPGroup.of_card (n := 2) ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 9)),
    fun A _ _ ↦ Subgroup.isCyclic A, inferInstance⟩

namespace Group

/-- Scalar multiplication action of $C_3 = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on
$\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$ via $k \mapsto (x \mapsto 2^k x \bmod 7)$. -/
def c3ZMod7Action : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun c :=
    { toFun := fun v ↦
        Multiplicative.ofAdd ((2 : ZMod 7) ^ (Multiplicative.toAdd c).val * Multiplicative.toAdd v)
      invFun := fun v ↦ Multiplicative.ofAdd
        ((2 : ZMod 7) ^ (Multiplicative.toAdd c⁻¹).val * Multiplicative.toAdd v)
      left_inv := fun v ↦ congrArg Multiplicative.ofAdd <|
        (by decide : ∀ (a : ZMod 3) (x : ZMod 7),
          (2 : ZMod 7) ^ (-a).val * ((2 : ZMod 7) ^ a.val * x) = x)
          (Multiplicative.toAdd c) (Multiplicative.toAdd v)
      right_inv := fun v ↦ congrArg Multiplicative.ofAdd <|
        (by decide : ∀ (a : ZMod 3) (x : ZMod 7),
          (2 : ZMod 7) ^ a.val * ((2 : ZMod 7) ^ (-a).val * x) = x)
          (Multiplicative.toAdd c) (Multiplicative.toAdd v)
      map_mul' := fun _ _ ↦ congrArg Multiplicative.ofAdd (mul_add _ _ _) }
  map_one' := by ext v; exact congrArg Multiplicative.ofAdd (one_mul (Multiplicative.toAdd v))
  map_mul' c₁ c₂ := by
    ext v; exact congrArg Multiplicative.ofAdd <|
      (by decide : ∀ (a b : ZMod 3) (x : ZMod 7),
        (2 : ZMod 7) ^ (a + b).val * x = (2 : ZMod 7) ^ a.val * ((2 : ZMod 7) ^ b.val * x))
        (Multiplicative.toAdd c₁) (Multiplicative.toAdd c₂) (Multiplicative.toAdd v)

@[simp, grind =]
theorem c3ZMod7Action_apply (c : Multiplicative (ZMod 3)) (v : Multiplicative (ZMod 7)) :
    c3ZMod7Action c v = Multiplicative.ofAdd
      ((2 : ZMod 7) ^ (Multiplicative.toAdd c).val * Multiplicative.toAdd v) := rfl

end Group

/-- **Positive `[Nontrivial]` witness for **: the
faithful action `Group.c3ZMod7Action` of $C_3$ (odd order $3$, nilpotent, coprime to $7$) on
$\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$ has trivial stabilizer at $1 \in \mathbb{Z}/7
\mathbb{Z}$ (`Multiplicative.ofAdd 1`). -/
theorem DistribMulAction.stabilizer_eq_bot_c3_zmod_seven :
    Nontrivial (Multiplicative (ZMod 3)) ∧ Odd (Nat.card (Multiplicative (ZMod 3))) ∧
      Function.Injective Group.c3ZMod7Action ∧
      ∀ c : Multiplicative (ZMod 3),
        Group.c3ZMod7Action c (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 → c = 1 := by
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 3)
  have hstab : ∀ c : Multiplicative (ZMod 3),
      Group.c3ZMod7Action c (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 → c = 1 := fun c hc ↦
    Multiplicative.toAdd.injective <|
      (by decide : ∀ a : ZMod 3, (2 : ZMod 7) ^ a.val * 1 = 1 → a = 0) (Multiplicative.toAdd c)
        (Multiplicative.ofAdd.injective hc)
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩,
    by rw [hcard]; exact ⟨1, rfl⟩, (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun c hc ↦
      Subgroup.mem_bot.mpr (hstab c (by rw [MonoidHom.mem_ker.mp hc]; rfl))), hstab⟩

/-- **Sharpness witness for `Odd (Nat.card H)` in **:
`DihedralGroup 4` ($D_8$, a finite nilpotent $2$-group of even order $8$ coprime to the odd prime
$q = 3$) acts faithfully and `(ZMod 3)`-linearly on `Fin 2 → ZMod 3` via `Group.f3SqD8Fun`, yet
every vector $v \in (\mathrm{Fin}\, 2 \to \mathbb{Z}/3\mathbb{Z})$ has a nontrivial stabilizer
element $d \neq 1$ in $D_8$. -/
theorem DistribMulAction.forall_stabilizer_ne_bot_dihedral_four_f3_sq :
    Nontrivial (DihedralGroup 4) ∧ Group.IsNilpotent (DihedralGroup 4) ∧
      Even (Nat.card (DihedralGroup 4)) ∧ (Nat.card (DihedralGroup 4)).Coprime 3 ∧
      (∀ d : DihedralGroup 4, (∀ v : Fin 2 → ZMod 3, Group.f3SqD8Fun d v = v) → d = 1) ∧
      ∀ v : Fin 2 → ZMod 3, ∃ d : DihedralGroup 4, d ≠ 1 ∧ Group.f3SqD8Fun d v = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  refine ⟨inferInstance, hP.isNilpotent, by rw [DihedralGroup.nat_card]; exact ⟨4, rfl⟩,
    by rw [DihedralGroup.nat_card]; decide, by decide, by decide⟩
end Witnesses
