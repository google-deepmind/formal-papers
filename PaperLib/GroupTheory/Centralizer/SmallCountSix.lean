module

public import PaperLib.GroupTheory.Centralizer.SmallCount
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import PaperLib.GroupTheory.Centralizer.Counting
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Affine
import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

/-!
# Small Centralizer Counts: Classification for $n \in \{6, 7\}$ and Affine Frobenius Groups

Building on `PaperLib.GroupTheory.Centralizer.SmallCount` (universal CA-rigidity for $n \le 9$
and central-quotient partition criteria), this module classifies the central quotient $G / Z(G)$
for $n \in \{6, 7\}$ and analyzes groups whose central quotient is the affine Frobenius group
$\mathrm{Aff}_1(\mathbb{F}_p)$ for an odd prime $p$:

* $n = 6$: $G / Z(G) \cong D_4$, $A_4$, $C_2^3$, or $C_2^4$;
* $n = 7$: $G / Z(G) \cong \mathrm{Aff}_1(\mathbb{F}_5)$ or $|G / Z(G)| \in \{10, 25\}$;
* for any odd prime $p$ and any group $G$ (finite or infinite) with
  $G / Z(G) \cong \mathrm{Aff}_1(\mathbb{F}_p)$, the derived subgroup $G'$ is cyclic of order $p$
  and $G$ has centralizer count $p + 2$; in particular, when
  $G / Z(G) \cong \mathrm{Aff}_1(\mathbb{F}_5)$, `Group.HasCentralizerCount G 7` holds, and
  `TauCeti.AffineGroup (ZMod 5)` is itself a $7$-centralizer group.

## Main declarations

* `Group.quotient_center_of_hasCentralizerCount_six`,
  `Group.quotient_center_of_hasCentralizerCount_seven`.
* `Group.commutator_of_quotient_center_affineGroup_zmod_prime`,
  `Group.hasCentralizerCount_of_quotient_center_affineGroup_zmod_prime`,
  `Group.hasCentralizerCount_of_quotient_center_affineGroup_zmod_five`,
  `Group.hasCentralizerCount_affineGroup_zmod_five`.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace Group

/-! ### 1. Private Group Recognition and Elimination Helpers -/

section PrivateHelpers

private lemma bijective_of_injective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩

private lemma not_isCyclic_quotient_center_of_hasCentralizerCount {G : Type*} [Group G] {n : ℕ}
    (hG : HasCentralizerCount G n) (hn : 2 ≤ n) : ¬ IsCyclic (G ⧸ Subgroup.center G) := fun _ ↦ by
  have hcomm : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
  have h1 := hasCentralizerCount_one_iff_isMulCommutative.mpr hcomm
  have heq : n = 1 := hG.2.symm.trans h1.2
  omega

private lemma exists_mem_quotientCentSet_of_ne_one {G : Type*} [Group G]
    {q : G ⧸ Subgroup.center G} (hq : q ≠ 1) : ∃ H ∈ quotientCentSet G, q ∈ H := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq ((QuotientGroup.eq_one_iff g).mpr hz)
  have hne : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := fun htop ↦
    hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))
  exact ⟨(Subgroup.centralizer {g}).map (QuotientGroup.mk' (Subgroup.center G)),
    mem_quotientCentSet_iff.mpr ⟨_, ⟨g, rfl⟩, hne, rfl⟩,
    Subgroup.mem_map_of_mem _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)⟩

private lemma factorization_eq_of_mul_not_dvd {n p k m : ℕ} (hp : p.Prime) (hn : n = p ^ k * m)
    (hm0 : m ≠ 0) (hndvd : ¬ p ∣ m) : n.factorization p = k := by
  rw [hn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd,
    add_zero]

private lemma sylow_card_of_mul_not_dvd {Q : Type*} [Group Q] [Finite Q] {p k m : ℕ}
    [Fact p.Prime] (P : Sylow p Q) (hcardQ : Nat.card Q = p ^ k * m) (hndvd : ¬ p ∣ m) :
    Nat.card ↥(P : Subgroup Q) = p ^ k := by
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hcardQ; exact Nat.card_pos.ne' hcardQ
  rw [P.card_eq_multiplicity, factorization_eq_of_mul_not_dvd Fact.out hcardQ hm0 hndvd]

private lemma commute_of_normal_inf_eq_bot {Q : Type*} [Group Q] {A B : Subgroup Q} [A.Normal]
    [B.Normal] (hbot : A ⊓ B = ⊥) {x y : Q} (hx : x ∈ A) (hy : y ∈ B) : Commute x y := by
  have h1 : x * y * x⁻¹ * y⁻¹ ∈ A := by
    have hconj : y * x⁻¹ * y⁻¹ ∈ A := ‹A.Normal›.conj_mem _ (A.inv_mem hx) y
    simpa [mul_assoc] using A.mul_mem hx hconj
  have h2 : x * y * x⁻¹ * y⁻¹ ∈ B := B.mul_mem (‹B.Normal›.conj_mem _ hy x) (B.inv_mem hy)
  exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (hbot ▸ ⟨h1, h2⟩))

private lemma isCyclic_of_natCard_eq_prime_mul_prime_not_dvd {Q : Type*} [Group Q] [Finite Q]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hndvd : ¬ p ∣ q - 1)
    (hcard : Nat.card Q = p * q) : IsCyclic Q := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Q))
  obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow q Q))
  have hPcard : Nat.card ↥(P : Subgroup Q) = p := by
    simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := q) (by simpa using hcard)
      ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr hpq.ne)
  have hRcard : Nat.card ↥(R : Subgroup Q) = q := by
    simpa using sylow_card_of_mul_not_dvd R (k := 1) (m := p) (by rw [hcard, mul_comm, pow_one])
      ((Nat.prime_dvd_prime_iff_eq hq hp).not.mpr hpq.ne')
  have hPidx : (P : Subgroup Q).index = q := by
    have hm := (P : Subgroup Q).card_mul_index; rw [hPcard, hcard] at hm
    exact Nat.mul_left_cancel hp.pos hm
  have hRidx : (R : Subgroup Q).index = p := by
    have hm := (R : Subgroup Q).card_mul_index; rw [hRcard, hcard, mul_comm p q] at hm
    exact Nat.mul_left_cancel hq.pos hm
  have hP_one : Nat.card (Sylow p Q) = 1 := by
    rcases hq.eq_one_or_self_of_dvd _ (hPidx ▸ P.card_dvd_index) with h1 | hq'
    · exact h1
    · exfalso; have hmod := card_sylow_modEq_one p Q; rw [hq'] at hmod
      exact hndvd ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hmod.symm)
  have hR_one : Nat.card (Sylow q Q) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ (hRidx ▸ R.card_dvd_index) with h1 | hp'
    · exact h1
    · exfalso; have hmod := card_sylow_modEq_one q Q; rw [hp'] at hmod
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
        ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm); omega
  have : Subsingleton (Sylow p Q) := (Nat.card_eq_one_iff_unique.mp hP_one).1
  have : Subsingleton (Sylow q Q) := (Nat.card_eq_one_iff_unique.mp hR_one).1
  have : (P : Subgroup Q).Normal := P.normal_of_subsingleton
  have : (R : Subgroup Q).Normal := R.normal_of_subsingleton
  have hdvdP : Nat.card ↥((P : Subgroup Q) ⊓ (R : Subgroup Q)) ∣ p :=
    @Eq.ndrec ℕ (Nat.card ↥(P : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup Q) ⊓ R ≤ P)) p hPcard
  have hdvdR : Nat.card ↥((P : Subgroup Q) ⊓ (R : Subgroup Q)) ∣ q :=
    @Eq.ndrec ℕ (Nat.card ↥(R : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup Q) ⊓ R ≤ R)) q hRcard
  have hPR_bot : (P : Subgroup Q) ⊓ (R : Subgroup Q) = ⊥ := Subgroup.eq_bot_of_card_eq _ <|
    Nat.dvd_one.mp (((Nat.coprime_primes hp hq).mpr hpq.ne).gcd_eq_one ▸ Nat.dvd_gcd hdvdP hdvdR)
  obtain ⟨⟨x, hxP⟩, hxord⟩ := exists_prime_orderOf_dvd_card' (G := (P : Subgroup Q)) p
    (by rw [hPcard])
  obtain ⟨⟨y, hyR⟩, hyord⟩ := exists_prime_orderOf_dvd_card' (G := (R : Subgroup Q)) q
    (by rw [hRcard])
  have hox : orderOf x = p := (Subgroup.orderOf_coe (⟨x, hxP⟩ : (P : Subgroup Q))).trans hxord
  have hoy : orderOf y = q := (Subgroup.orderOf_coe (⟨y, hyR⟩ : (R : Subgroup Q))).trans hyord
  have hoxy : orderOf (x * y) = p * q := by
    rw [(commute_of_normal_inf_eq_bot hPR_bot hxP hyR).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hox, hoy]; exact (Nat.coprime_primes hp hq).mpr hpq.ne), hox, hoy]
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨x * y, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hoxy, hcard])⟩

private lemma nonempty_mulEquiv_alternatingGroup_fin_four_of_sylow_three {Q : Type*} [Group Q]
    [Finite Q] (hcard : Nat.card Q = 12) (hn3 : Nat.card (Sylow 3 Q) = 4) :
    Nonempty (Q ≃* alternatingGroup (Fin 4)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ := Fintype.ofFinite (Sylow 3 Q)
  let φ : Q →* Equiv.Perm (Sylow 3 Q) := MulAction.toPermHom Q (Sylow 3 Q)
  have hP3 : ∀ P : Sylow 3 Q, Nat.card ↥(P : Subgroup Q) = 3 := fun P ↦ by
    simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := 4) (by rw [hcard]; norm_num) (by decide)
  have hnorm_eq : ∀ P : Sylow 3 Q, Subgroup.normalizer (P : Set Q) = P := fun P ↦ by
    have hidx : (Subgroup.normalizer (P : Set Q)).index = 4 := by
      rw [← Sylow.card_eq_index_normalizer P, hn3]
    have hncard : Nat.card ↥(Subgroup.normalizer (P : Set Q)) = 3 := by
      have hm := (Subgroup.normalizer (P : Set Q)).card_mul_index
      rw [hidx, hcard] at hm; omega
    have hge : Nat.card ↥(Subgroup.normalizer ((P : Subgroup Q) : Set Q)) ≤
        Nat.card ↥(P : Subgroup Q) := by
      have hc : Nat.card ↥(Subgroup.normalizer ((P : Subgroup Q) : Set Q)) = 3 := hncard
      rw [hc, hP3 P]
    exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer hge).symm
  have hker : φ.ker = ⊥ := by
    have : Nontrivial (Sylow 3 Q) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hn3]; decide)
    obtain ⟨P₁, P₂, hne⟩ := exists_pair_ne (Sylow 3 Q)
    have hinf : (P₁ : Subgroup Q) ⊓ (P₂ : Subgroup Q) = ⊥ := by
      have hdvd : Nat.card ↥((P₁ : Subgroup Q) ⊓ (P₂ : Subgroup Q)) ∣ 3 :=
        @Eq.ndrec ℕ (Nat.card ↥(P₁ : Subgroup Q))
          (fun m ↦ Nat.card ↥((P₁ : Subgroup Q) ⊓ P₂) ∣ m)
          (Subgroup.card_dvd_of_le (inf_le_left : (P₁ : Subgroup Q) ⊓ P₂ ≤ P₁)) 3 (hP3 P₁)
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd with h | h
      · exact Subgroup.eq_bot_of_card_eq _ h
      · exfalso; apply hne; apply Sylow.ext
        exact (Subgroup.eq_of_le_of_card_ge (inf_le_left : (P₁ : Subgroup Q) ⊓ P₂ ≤ P₁)
            (by rw [h, hP3 P₁])).symm.trans
          (Subgroup.eq_of_le_of_card_ge (inf_le_right : (P₁ : Subgroup Q) ⊓ P₂ ≤ P₂)
            (by rw [h, hP3 P₂]))
    refine eq_bot_iff.mpr fun g hg ↦ ?_
    have hfix : ∀ P : Sylow 3 Q, g ∈ (P : Subgroup Q) := fun P ↦ by
      rw [← hnorm_eq P, ← Sylow.smul_eq_iff_mem_normalizer]
      exact Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) P
    exact hinf ▸ ⟨hfix P₁, hfix P₂⟩
  let eFin : Sylow 3 Q ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hn3])
  let ePerm : Equiv.Perm (Sylow 3 Q) ≃* Equiv.Perm (Fin 4) :=
    { toEquiv := Equiv.permCongr eFin
      map_mul' := fun σ τ ↦ by ext i; simp [Equiv.permCongr_apply] }
  let ψ : Q →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ :=
    ePerm.injective.comp ((MonoidHom.ker_eq_bot_iff φ).mp hker)
  have hrange_card : Nat.card ↥ψ.range = 12 :=
    (Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv.symm).trans hcard
  have hrange_idx : ψ.range.index = 2 := by
    have hm := ψ.range.card_mul_index
    have hperm : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hrange_card, hperm] at hm; omega
  exact ⟨(MonoidHom.ofInjective hψ_inj).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))⟩

private lemma affineAction_bijective (m : ℕ) [NeZero m] :
    Function.Bijective (TauCeti.affineAction (ZMod m)) := by
  refine ⟨fun u v huv ↦ Units.ext ?_, fun α ↦ ?_⟩
  · have h := congrArg (fun f : MulAut (Multiplicative (ZMod m)) ↦
      (f (Multiplicative.ofAdd (1 : ZMod m))).toAdd) huv
    simpa [TauCeti.affineAction_apply_toAdd] using h
  · have hlin : ∀ (f : Multiplicative (ZMod m) →* Multiplicative (ZMod m)) (x : ZMod m),
        (f (Multiplicative.ofAdd x)).toAdd = x * (f (Multiplicative.ofAdd 1)).toAdd := fun f x ↦ by
      have hx : Multiplicative.ofAdd x = (Multiplicative.ofAdd (1 : ZMod m)) ^ x.val :=
        Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
      rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    let a : ZMod m := (α (Multiplicative.ofAdd 1)).toAdd
    let b : ZMod m := (α.symm (Multiplicative.ofAdd 1)).toAdd
    have hba : b * a = 1 := by
      have h1 := hlin α.toMonoidHom b
      have h2 : Multiplicative.ofAdd b = α.symm (Multiplicative.ofAdd 1) := by simp [b]
      rw [h2] at h1; simpa [a] using h1.symm
    let u : (ZMod m)ˣ := ⟨a, b, mul_comm b a ▸ hba, hba⟩
    refine ⟨u, MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_⟩
    rw [TauCeti.affineAction_apply_toAdd]
    simpa [u, a, mul_comm] using (hlin α.toMonoidHom x.toAdd).symm

private noncomputable def mulEquivZModOfIsCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {m : ℕ} (hm : 0 < m) (hcard : Nat.card C = m) : Multiplicative (ZMod m) ≃* C := by
  have : NeZero m := ⟨hm.ne'⟩
  let g : C := Classical.choose (IsCyclic.exists_generator (α := C))
  have hg : ∀ x : C, x ∈ Subgroup.zpowers g := Classical.choose_spec IsCyclic.exists_generator
  have hord : orderOf g = m := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
      Subgroup.card_top, hcard]
  have hgp : g ^ m = 1 := hord ▸ pow_orderOf_eq_one g
  have hmod : ∀ n : ℕ, g ^ (n % m) = g ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hgp, one_pow, one_mul]
  let φ : Multiplicative (ZMod m) →* C :=
    { toFun := fun x ↦ g ^ @ZMod.val m (Multiplicative.toAdd x)
      map_one' := by change g ^ @ZMod.val m 0 = 1; simp
      map_mul' := fun x y ↦ by
        change g ^ @ZMod.val m (Multiplicative.toAdd x + Multiplicative.toAdd y) =
          g ^ @ZMod.val m (Multiplicative.toAdd x) * g ^ @ZMod.val m (Multiplicative.toAdd y)
        rw [ZMod.val_add, hmod, pow_add] }
  have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun x hx ↦ by
    have hx' : g ^ @ZMod.val m (Multiplicative.toAdd x) = 1 := hx
    have hdvd0 := orderOf_dvd_of_pow_eq_one hx'; rw [hord] at hdvd0
    exact Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp
      (Nat.eq_zero_of_dvd_of_lt hdvd0 (@ZMod.val_lt m _ (Multiplicative.toAdd x))))
  exact MulEquiv.ofBijective φ (bijective_of_injective_of_natCard_eq hφ_inj
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard]))

private def mulAutCongrEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun α := (e.symm.trans α).trans e
  invFun β := (e.trans β).trans e.symm
  left_inv α := MulEquiv.ext fun x ↦ by simp
  right_inv β := MulEquiv.ext fun y ↦ by simp
  map_mul' α₁ α₂ := MulEquiv.ext fun y ↦ by simp [MulAut.mul_apply]

private lemma nonempty_mulEquiv_affineGroup_zmod {Q : Type*} [Group Q] [Finite Q] {p : ℕ}
    (hp : p.Prime) {N H : Subgroup Q} [N.Normal] (hcardQ : Nat.card Q = p * (p - 1))
    (hN : Nat.card ↥N = p) (hH : Nat.card ↥H = p - 1) (hinf : N ⊓ H = ⊥)
    (hfaith : ∀ h ∈ H, (∀ n ∈ N, h * n * h⁻¹ = n) → h = 1) :
    Nonempty (Q ≃* TauCeti.AffineGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic N := isCyclic_of_prime_card hN
  let eN : Multiplicative (ZMod p) ≃* N := mulEquivZModOfIsCyclic hp.pos hN
  let eAct : (ZMod p)ˣ ≃* MulAut (Multiplicative (ZMod p)) :=
    MulEquiv.ofBijective (TauCeti.affineAction (ZMod p)) (affineAction_bijective p)
  let conjH : H →* MulAut N :=
    { toFun := fun h ↦ MulAut.conjNormal (h : Q)
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc]) }
  let ψ : H →* (ZMod p)ˣ :=
    eAct.symm.toMonoidHom.comp ((mulAutCongrEquiv eN.symm).toMonoidHom.comp conjH)
  have hψ_inj : Function.Injective ψ := by
    refine eAct.symm.injective.comp ((mulAutCongrEquiv eN.symm).injective.comp ?_)
    refine (injective_iff_map_eq_one conjH).mpr fun h hh ↦
      Subtype.ext (hfaith h.val h.property fun n hn ↦ ?_)
    simpa [conjH] using congrArg Subtype.val (MulEquiv.ext_iff.mp hh ⟨n, hn⟩)
  let eH : H ≃* (ZMod p)ˣ := MulEquiv.ofBijective ψ
    (bijective_of_injective_of_natCard_eq hψ_inj (by rw [hH, Nat.card_units, Nat.card_zmod]))
  let lift : TauCeti.AffineGroup (ZMod p) →* Q :=
    SemidirectProduct.lift (N.subtype.comp eN.toMonoidHom) (H.subtype.comp eH.symm.toMonoidHom)
      fun u ↦ MonoidHom.ext fun x ↦ by
        change (eN (TauCeti.affineAction (ZMod p) u x) : Q) =
          (eH.symm u : Q) * (eN x : Q) * (eH.symm u : Q)⁻¹
        have hψ : eAct.symm (mulAutCongrEquiv eN.symm (conjH (eH.symm u))) = u :=
          eH.apply_symm_apply u
        have hact : eAct u = mulAutCongrEquiv eN.symm (conjH (eH.symm u)) :=
          (congrArg eAct hψ).symm.trans (eAct.apply_symm_apply _)
        have hx := congrArg (fun α : MulAut (Multiplicative (ZMod p)) ↦ (eN (α x) : Q)) hact
        simpa [eAct, mulAutCongrEquiv, conjH] using hx
  have hlift_inj : Function.Injective lift := (injective_iff_map_eq_one lift).mpr fun g hg ↦ by
    have hval : (eN g.left : Q) * (eH.symm g.right : Q) = 1 := hg
    have hmem : (eN g.left : Q) ∈ (⊥ : Subgroup Q) := hinf ▸
      ⟨(eN g.left).property, eq_inv_of_mul_eq_one_left hval ▸ H.inv_mem (eH.symm g.right).property⟩
    have hl1 : g.left = 1 := eN.injective (Subtype.ext (by
      rw [map_one, Subgroup.coe_one]; exact Subgroup.mem_bot.mp hmem))
    have hr1 : g.right = 1 := eH.symm.injective (Subtype.ext (by
      rw [map_one, Subgroup.coe_one]; rwa [hl1, map_one, Subgroup.coe_one, one_mul] at hval))
    exact SemidirectProduct.ext hl1 hr1
  exact ⟨(MulEquiv.ofBijective lift (bijective_of_injective_of_natCard_eq hlift_inj
    (by rw [TauCeti.card_affineGroup, Nat.card_zmod, hcardQ]))).symm⟩

private lemma forall_eq_of_sum_eq_card_mul {α : Type*} {s : Finset α}
    {f : α → ℕ} {M : ℕ} (hle : ∀ x ∈ s, f x ≤ M) (hsum : ∑ x ∈ s, f x = s.card * M) :
    ∀ x ∈ s, f x = M := fun x hx ↦ by
  classical
  by_contra hne
  have hlt : f x < M := lt_of_le_of_ne (hle x hx) hne
  have hrest : ∑ y ∈ s.erase x, f y ≤ (s.erase x).card * M :=
    (Finset.sum_le_sum fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsplit := Finset.add_sum_erase s f hx
  have hcard : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
  nlinarith

private lemma sum_two_values_card_filter {α : Type*} {s : Finset α} {f : α → ℕ}
    {a b : ℕ} (hmem : ∀ x ∈ s, f x = a ∨ f x = b) :
    ∑ x ∈ s, f x = (s.filter fun x ↦ f x = a).card * a +
      (s.card - (s.filter fun x ↦ f x = a).card) * b := by
  have hpart := (Finset.sum_filter_add_sum_filter_not s (fun x ↦ f x = a) f).symm
  have h1 : ∑ x ∈ s.filter (fun x ↦ f x = a), f x = (s.filter fun x ↦ f x = a).card * a := by
    rw [Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul]
  have h2 : ∑ x ∈ s.filter (fun x ↦ ¬ f x = a), f x =
      (s.filter fun x ↦ ¬ f x = a).card * b := by
    rw [Finset.sum_congr rfl fun x hx ↦
      (hmem x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2,
      Finset.sum_const, smul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := s) (p := fun x ↦ f x = a)
  have hsub : (s.filter fun x ↦ ¬ f x = a).card = s.card - (s.filter fun x ↦ f x = a).card := by
    omega
  rw [hpart, h1, h2, hsub]

end PrivateHelpers

/-! ### 2. Classification of $G / Z(G)$ for $n \in \{6, 7\}$ -/

section SmallCountSixSeven

private lemma involutions_card_ge_five_of_order_eight {H : Type*} [Group H] [Finite H]
    [Fintype (H ⧸ Subgroup.center H)] [DecidableEq (H ⧸ Subgroup.center H)]
    (hH : HasCentralizerCount H 6) (hCA : IsCAGroup H)
    {H₁ : Subgroup (H ⧸ Subgroup.center H)} (hH₁ : H₁ ∈ quotientCentSet H)
    (ha₁ : Nat.card ↥H₁ = 4)
    (hrest : ∀ K ∈ quotientCentSet H, K ≠ H₁ → Nat.card ↥K = 2) :
    5 ≤ (Finset.univ.filter fun q : H ⧸ Subgroup.center H ↦ q ≠ 1 ∧ q * q = 1).card := by
  classical
  let Q := H ⧸ Subgroup.center H
  let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA5 : A.card = 5 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hH).2
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase4 : (A.erase H₁).card = 4 := by rw [Finset.card_erase_of_mem hH₁A, hA5]
  have hinv_of_card2 : ∀ K ∈ A.erase H₁, ∃ x : Q, x ∈ K ∧ x ≠ 1 ∧ x * x = 1 := fun K hK ↦ by
    have hK2 : Nat.card ↥K = 2 :=
      hrest K ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
        (Finset.ne_of_mem_erase hK)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨x, hxK⟩, hx2⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 (by rw [hK2])
    have hox : orderOf x = 2 := (Subgroup.orderOf_coe (⟨x, hxK⟩ : K)).trans hx2
    exact ⟨x, hxK, fun h1 ↦ by rw [h1, orderOf_one] at hox; omega,
      by rw [← sq, ← hox, pow_orderOf_eq_one]⟩
  let invSet : Finset Q := Finset.univ.filter fun q : Q ↦ q ≠ 1 ∧ q * q = 1
  let f : ↥(A.erase H₁) → Q := fun K ↦ Classical.choose (hinv_of_card2 K.val K.property)
  have hf_spec : ∀ K : ↥(A.erase H₁), f K ∈ K.val ∧ f K ≠ 1 ∧ f K * f K = 1 := fun K ↦
    Classical.choose_spec (hinv_of_card2 K.val K.property)
  have hf_inj : Function.Injective f := fun K₁ K₂ heq ↦ by
    by_contra hne
    have hne' : K₁.val ≠ K₂.val := fun h ↦ hne (Subtype.ext h)
    have hbot := pairwise_inf_eq_bot_quotientCentSet hCA
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase K₁.property))
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase K₂.property)) hne'
    exact (hf_spec K₁).2.1 (Subgroup.mem_bot.mp (hbot ▸ ⟨(hf_spec K₁).1, heq ▸ (hf_spec K₂).1⟩))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨x₀, hx₀H₁⟩, hx₀2⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 2 (by rw [ha₁]; decide)
  have hox₀ : orderOf x₀ = 2 := (Subgroup.orderOf_coe (⟨x₀, hx₀H₁⟩ : H₁)).trans hx₀2
  have hx₀_mem : x₀ ∈ invSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun h1 ↦ by rw [h1, orderOf_one] at hox₀; omega, by rw [← sq, ← hox₀, pow_orderOf_eq_one]⟩
  let img : Finset Q := (A.erase H₁).attach.image f
  have himg_card : img.card = 4 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, herase4]
  have hx₀_not_img : x₀ ∉ img := fun hmem ↦ by
    obtain ⟨K, _, hKeq⟩ := Finset.mem_image.mp hmem
    have hbot := pairwise_inf_eq_bot_quotientCentSet hCA hH₁
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase K.property))
      (Finset.ne_of_mem_erase K.property).symm
    exact (hf_spec K).2.1 (Subgroup.mem_bot.mp (hbot ▸ ⟨hKeq.symm ▸ hx₀H₁, (hf_spec K).1⟩))
  have hsub : insert x₀ img ⊆ invSet := Finset.insert_subset_iff.mpr
    ⟨hx₀_mem, fun q hq ↦ by
      obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf_spec K).2⟩⟩
  have hconv : (Finset.univ.filter fun q : H ⧸ Subgroup.center H ↦ q ≠ 1 ∧ q * q = 1).card =
      invSet.card := by congr 1
  rw [hconv]
  calc 5 = (insert x₀ img).card := by rw [Finset.card_insert_of_notMem hx₀_not_img, himg_card]
    _ ≤ invSet.card := Finset.card_le_card hsub

private lemma card_inv_congr {Q R : Type*} [Group Q] [Group R] [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] (e : Q ≃* R) :
    (Finset.univ.filter fun q : Q ↦ q ≠ 1 ∧ q * q = 1).card =
      (Finset.univ.filter fun r : R ↦ r ≠ 1 ∧ r * r = 1).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨q, hq⟩ ↦ ⟨e q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h1 ↦ (Finset.mem_filter.mp hq).2.1 (e.injective (h1.trans (map_one e).symm)),
        by rw [← map_mul, (Finset.mem_filter.mp hq).2.2, map_one]⟩⟩
      invFun := fun ⟨r, hr⟩ ↦ ⟨e.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h1 ↦ (Finset.mem_filter.mp hr).2.1
          (e.symm.injective (h1.trans (map_one e.symm).symm)),
        by rw [← map_mul, (Finset.mem_filter.mp hr).2.2, map_one]⟩⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (e.symm_apply_apply q)
      right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (e.apply_symm_apply r) }

/-- **6-centralizer classification**: for every group `G` (finite or infinite) with
`HasCentralizerCount G 6`, `G ⧸ Subgroup.center G` is isomorphic to `DihedralGroup 4`,
`alternatingGroup (Fin 4)`, `C₂³`, or `C₂⁴`. -/
theorem quotient_center_of_hasCentralizerCount_six {G : Type*} [Group G]
    (hG : HasCentralizerCount G 6) :
    Nonempty (G ⧸ Subgroup.center G ≃* DihedralGroup 4) ∨
      Nonempty (G ⧸ Subgroup.center G ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (Fin 3 → ZMod 2)) ∨
      Nonempty (G ⧸ Subgroup.center G ≃* Multiplicative (Fin 4 → ZMod 2)) := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 6 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH (by decide)
  have hnc := not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide)
  obtain ⟨H₁, hH₁, hq, ha2, hr2, ha_le, hr_le, hle_a₁, hle_r₁, hsum_le⟩ :=
    exists_max_natCard_quotientCentSet hCA hH (by decide)
  set q := Nat.card (H ⧸ Subgroup.center H)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  change q = a₁ * r₁ at hq
  change 2 ≤ r₁ at hr2
  change a₁ ≤ 6 - 2 at ha_le
  change r₁ ≤ 6 - 2 at hr_le
  change q + (6 - 2) ≤ (6 - 1) * a₁ at hsum_le
  let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA5 : A.card = 5 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hH).2
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase4 : (A.erase H₁).card = 4 := by rw [Finset.card_erase_of_mem hH₁A, hA5]
  have hsum : q + 4 = ∑ K ∈ A, Nat.card ↥K :=
    sum_natCard_quotientCentSet_eq hCA hH (by decide)
  have hsum_split : q + 4 = a₁ + ∑ K ∈ A.erase H₁, Nat.card ↥K := by
    rw [hsum, ← Finset.add_sum_erase _ _ hH₁A]
  have hsum_ge10 : 10 ≤ ∑ K ∈ A, Nat.card ↥K := by
    calc 10 = ∑ _K ∈ A, 2 := by rw [Finset.sum_const, hA5]; decide
      _ ≤ ∑ K ∈ A, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
          (card_bounds_of_mem_quotientCentSet ((Set.Finite.mem_toFinset _).mp hK)).1
  have har : (a₁ = 2 ∧ r₁ = 2) ∨ (a₁ = 2 ∧ r₁ = 3) ∨ (a₁ = 3 ∧ r₁ = 2) ∨
      (a₁ = 3 ∧ r₁ = 3) ∨ (a₁ = 4 ∧ r₁ = 2) ∨ (a₁ = 4 ∧ r₁ = 3) ∨ (a₁ = 4 ∧ r₁ = 4) := by
    have hmul : a₁ * r₁ + 4 ≤ 5 * a₁ := hq ▸ hsum_le
    have h1 : a₁ = 2 ∨ a₁ = 3 ∨ a₁ = 4 := by omega
    rcases h1 with h | h | h <;> (rw [h] at hmul ⊢; omega)
  rcases har with ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩
  · exfalso; have hq4 : q = 4 := by rw [hq, hr, ha]
    omega
  · exfalso
    have hq6 : q = 6 := by rw [hq, hr, ha]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨x, hx3⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ Subgroup.center H) 3
      (by rw [show Nat.card (H ⧸ Subgroup.center H) = 6 from hq6]; decide)
    have hx1 : x ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hx3; omega
    obtain ⟨K, hKA, hxK⟩ := exists_mem_quotientCentSet_of_ne_one hx1
    have hK_le : Nat.card ↥K ≤ 2 := ha ▸ hle_a₁ K hKA
    have hdvd : 3 ∣ Nat.card ↥K := by
      rw [← hx3, Subgroup.orderOf_coe (⟨x, hxK⟩ : K)]; exact orderOf_dvd_natCard _
    have := Nat.le_of_dvd Nat.card_pos hdvd; omega
  · exfalso
    have hq6 : q = 6 := by rw [hq, hr, ha]
    have hge8 : 8 ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := by
      calc 8 = ∑ _K ∈ A.erase H₁, 2 := by rw [Finset.sum_const, herase4]; decide
        _ ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
            (card_bounds_of_mem_quotientCentSet
              ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))).1
    omega
  · exfalso
    have hq9 : q = 9 := by rw [hq, hr, ha]
    have hall3 : ∀ K ∈ A, Nat.card ↥K = 3 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hle : Nat.card ↥K ≤ 3 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 9 := hq9 ▸ hb.2.2
      have hne2 : Nat.card ↥K ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; exact absurd hdvd (by decide)
      omega
    have h15 : ∑ K ∈ A, Nat.card ↥K = 15 := by
      rw [Finset.sum_congr rfl fun K hK ↦ hall3 K hK, Finset.sum_const, hA5]; decide
    omega
  · have hq8 : Nat.card (H ⧸ Subgroup.center H) = 8 := by change q = 8; rw [hq, hr, ha]
    have hrest2 : ∀ K ∈ quotientCentSet H, K ≠ H₁ → Nat.card ↥K = 2 := fun K hK hne ↦ by
      have hge := (card_bounds_of_mem_quotientCentSet hK).1
      have hle : Nat.card ↥K ≤ r₁ := hle_r₁ K hK hne; omega
    by_cases hexp : ∀ x : H ⧸ Subgroup.center H, x ^ 2 = 1
    · have hcomm : IsMulCommutative (H ⧸ Subgroup.center H) := ⟨⟨fun a b ↦ by
        have hinv : ∀ x : H ⧸ Subgroup.center H, x⁻¹ = x := fun x ↦
          inv_eq_of_mul_eq_one_right (by simpa [sq] using hexp x)
        calc a * b = (a * b)⁻¹ := (hinv _).symm
          _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          _ = b * a := by rw [hinv, hinv]⟩⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨e⟩ := nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one (p := 2) (d := 3) hq8 hexp
      exact Or.inr (Or.inr (Or.inl ⟨eIso.quotCenterEquiv.trans e⟩))
    · push Not at hexp; obtain ⟨x, hx2⟩ := hexp
      have hox4 : orderOf x = 4 := by
        have hdvd8 : orderOf x ∣ 2 ^ 3 := by
          rw [show 2 ^ 3 = 8 by rfl, ← hq8]; exact orderOf_dvd_natCard x
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd8
        have hk3 : k ≠ 3 := fun h3 ↦ hnc (isCyclic_iff_exists_zpowers_eq_top.mpr
          ⟨x, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hk, h3, hq8]; rfl)⟩)
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hdvd : orderOf x ∣ 2 := by
            rw [hk]; simpa using pow_dvd_pow 2 (by omega : k ≤ 1)
          exact hx2 (orderOf_dvd_iff_pow_eq_one.mp hdvd)
        rw [hk, show k = 2 by omega]; rfl
      let C : Subgroup (H ⧸ Subgroup.center H) := Subgroup.zpowers x
      have hC_idx : C.index = 2 := by
        have hm := C.card_mul_index; rw [Nat.card_zpowers, hox4, hq8] at hm; omega
      let _ := Fintype.ofFinite (H ⧸ Subgroup.center H)
      have hinv5 := involutions_card_ge_five_of_order_eight hH hCA hH₁ ha hrest2
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
          (G := H ⧸ Subgroup.center H) (n := 3) hq8 hnc (A := C) hC_idx with
        e_non | ⟨h4, _⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨h4, _⟩
      · exfalso
        obtain ⟨e⟩ := e_non
        have h3 : (Finset.univ.filter fun r : Multiplicative (ZMod 2) × Multiplicative (ZMod 4) ↦
            r ≠ 1 ∧ r * r = 1).card = 3 := by decide
        have hc := card_inv_congr e
        have := hinv5.trans_eq (hc.trans h3); omega
      · omega
      · exact Or.inl ⟨eIso.quotCenterEquiv.trans e⟩
      · exfalso
        have h1 : (Finset.univ.filter fun r : QuaternionGroup 2 ↦
            r ≠ 1 ∧ r * r = 1).card = 1 := by decide
        have hc := card_inv_congr e
        have := hinv5.trans_eq (hc.trans h1); omega
      · omega
  · have hq12 : q = 12 := by rw [hq, hr, ha]
    have hrest3 : ∀ K ∈ A.erase H₁, Nat.card ↥K = 3 :=
      forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase4]; omega)
    have hfilt_eq :
        A.filter (fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 3 ^ 1) = A.erase H₁ := by
      ext K; simp only [Finset.mem_filter, Finset.mem_erase, pow_one]
      exact ⟨fun ⟨hKA, hK3⟩ ↦ ⟨fun h ↦ by subst h; omega, hKA⟩,
        fun ⟨hne, hKA⟩ ↦ ⟨hKA, hrest3 K (Finset.mem_erase.mpr ⟨hne, hKA⟩)⟩⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hn3 : Nat.card (Sylow 3 (H ⧸ Subgroup.center H)) = 4 := by
      have hcs := card_filter_sylow_quotientCentSet_eq (p := 3) (k := 1) (m := 4) hH
        (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
        (Finset.card_pos.mp (by rw [hfilt_eq, herase4]; decide))
      rw [hfilt_eq, herase4] at hcs; exact hcs.symm
    obtain ⟨e⟩ := nonempty_mulEquiv_alternatingGroup_fin_four_of_sylow_three hq12 hn3
    exact Or.inr (Or.inl ⟨eIso.quotCenterEquiv.trans e⟩)
  · have hq16 : q = 16 := by rw [hq, hr, ha]
    have hall4 : ∀ K ∈ quotientCentSet H, Nat.card ↥K = 4 := fun K hK ↦
      forall_eq_of_sum_eq_card_mul (M := 4)
        (fun M hM ↦ ha ▸ hle_a₁ M ((Set.Finite.mem_toFinset _).mp hM))
        (by rw [← hsum, hq16, hA5]) K ((Set.Finite.mem_toFinset _).mpr hK)
    obtain ⟨hcomm, p, hp, hpow⟩ :=
      isMulCommutative_and_exists_prime_pow_eq_one_of_quotientCentSet_card_eq_sqrt
        hCA hH (by decide) (by change q = 4 * 4; rw [hq16]) hall4
    have hp2 : p = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx2⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ Subgroup.center H) 2
        (by change 2 ∣ q; rw [hq16]; decide)
      have hdvd : 2 ∣ p := hx2 ▸ orderOf_dvd_of_pow_eq_one (hpow x)
      exact (hp.eq_one_or_self_of_dvd 2 hdvd).resolve_left (by decide) |>.symm
    subst hp2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_fin_zmod_of_pow_prime_eq_one (p := 2) (d := 4) hq16 hpow
    exact Or.inr (Or.inr (Or.inr ⟨eIso.quotCenterEquiv.trans e⟩))

/-- **7-centralizer classification**: for every group `G` (finite or infinite) with
`HasCentralizerCount G 7`, either `G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 5)` or
`Nat.card (G ⧸ Subgroup.center G) ∈ {10, 25}`. -/
theorem quotient_center_of_hasCentralizerCount_seven {G : Type*} [Group G]
    (hG : HasCentralizerCount G 7) :
    Nonempty (G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 5)) ∨
      Nat.card (G ⧸ Subgroup.center G) = 10 ∨ Nat.card (G ⧸ Subgroup.center G) = 25 := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 7 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hcard_eq : Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) :=
    Nat.card_congr eIso.quotCenterEquiv.toEquiv
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH (by decide)
  have hnc := not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide)
  obtain ⟨H₁, hH₁, hq, ha2, hr2, ha_le, hr_le, hle_a₁, hle_r₁, hsum_le⟩ :=
    exists_max_natCard_quotientCentSet hCA hH (by decide)
  set q := Nat.card (H ⧸ Subgroup.center H)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  change q = a₁ * r₁ at hq
  change 2 ≤ r₁ at hr2
  change a₁ ≤ 7 - 2 at ha_le
  change r₁ ≤ 7 - 2 at hr_le
  change q + (7 - 2) ≤ (7 - 1) * a₁ at hsum_le
  let A := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA6 : A.card = 6 := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact (ncard_quotientCentSet_eq_sub_one hH).2
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase5 : (A.erase H₁).card = 5 := by rw [Finset.card_erase_of_mem hH₁A, hA6]
  have hsum : q + 5 = ∑ K ∈ A, Nat.card ↥K :=
    sum_natCard_quotientCentSet_eq hCA hH (by decide)
  have hsum_split : q + 5 = a₁ + ∑ K ∈ A.erase H₁, Nat.card ↥K := by
    rw [hsum, ← Finset.add_sum_erase _ _ hH₁A]
  have hsum_ge : a₁ + 10 ≤ ∑ K ∈ A, Nat.card ↥K := by
    rw [← Finset.add_sum_erase _ _ hH₁A]
    have h10 : 10 ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := by
      calc 10 = ∑ _K ∈ A.erase H₁, 2 := by rw [Finset.sum_const, herase5]; decide
        _ ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
            (card_bounds_of_mem_quotientCentSet
              ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))).1
    omega
  have har : (a₁ = 3 ∧ r₁ = 3) ∨ (a₁ = 3 ∧ r₁ = 4) ∨ (a₁ = 4 ∧ r₁ = 3) ∨
      (a₁ = 4 ∧ r₁ = 4) ∨ (a₁ = 5 ∧ r₁ = 2) ∨ (a₁ = 5 ∧ r₁ = 3) ∨
      (a₁ = 5 ∧ r₁ = 4) ∨ (a₁ = 5 ∧ r₁ = 5) := by
    have hmul : a₁ * r₁ + 5 ≤ 6 * a₁ := hq ▸ hsum_le
    have hlow : a₁ + 10 ≤ a₁ * r₁ + 5 := by omega
    have h1 : a₁ = 2 ∨ a₁ = 3 ∨ a₁ = 4 ∨ a₁ = 5 := by omega
    rcases h1 with h | h | h | h <;> (rw [h] at hmul hlow ⊢; omega)
  rcases har with ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ |
    ⟨ha, hr⟩
  · exfalso
    have hq9 : q = 9 := by rw [hq, hr, ha]
    have hall3 : ∀ K ∈ A, Nat.card ↥K = 3 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hle : Nat.card ↥K ≤ 3 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 9 := hq9 ▸ hb.2.2
      have hne2 : Nat.card ↥K ≠ 2 := fun h2 ↦ by rw [h2] at hdvd; exact absurd hdvd (by decide)
      omega
    have h18 : ∑ K ∈ A, Nat.card ↥K = 18 := by
      rw [Finset.sum_congr rfl fun K hK ↦ hall3 K hK, Finset.sum_const, hA6]; decide
    omega
  · exfalso
    have hq12 : q = 12 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A, Nat.card ↥K = 3 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hge := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 3 := ha ▸ hle_a₁ K hK_mem
      omega
    have hs := sum_two_values_card_filter hmem
    have hc5 : (A.filter fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 3 ^ 1).card =
        5 := by
      simp only [pow_one]
      rw [← hsum, hq12, hA6] at hs; omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hn3 := card_filter_sylow_quotientCentSet_eq (p := 3) (k := 1) (m := 4) hH
      (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
      (Finset.card_pos.mp (by rw [hc5]; decide))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (H ⧸ Subgroup.center H)))
    have hP3 : Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) = 3 := by
      simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := 4)
        (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
    have hPidx : (P : Subgroup (H ⧸ Subgroup.center H)).index = 4 := by
      have hm := (P : Subgroup (H ⧸ Subgroup.center H)).card_mul_index
      change Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) *
        (P : Subgroup (H ⧸ Subgroup.center H)).index = q at hm
      rw [hP3, hq12] at hm; omega
    have hdvd : 5 ∣ 4 := by rw [← hc5, hn3, ← hPidx]; exact P.card_dvd_index
    exact absurd hdvd (by decide)
  · exfalso
    have hq12 : q = 12 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A.erase H₁, Nat.card ↥K = 3 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
      have hge := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 3 := hr ▸ hle_r₁ K hK_mem (Finset.ne_of_mem_erase hK)
      omega
    have hs := sum_two_values_card_filter hmem
    have hfilt_eq : A.filter (fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 3 ^ 1) =
        (A.erase H₁).filter (fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 3) := by
      ext K; simp only [Finset.mem_filter, Finset.mem_erase, pow_one]
      exact ⟨fun ⟨hKA, h3⟩ ↦ ⟨⟨fun h ↦ by subst h; omega, hKA⟩, h3⟩,
        fun ⟨⟨_, hKA⟩, h3⟩ ↦ ⟨hKA, h3⟩⟩
    have hc3 : (A.filter fun K : Subgroup (H ⧸ Subgroup.center H) ↦ Nat.card ↥K = 3 ^ 1).card =
        3 := by
      rw [hfilt_eq]
      rw [herase5] at hs
      have hsum_er : ∑ K ∈ A.erase H₁, Nat.card ↥K = 13 := by omega
      omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hn3 := card_filter_sylow_quotientCentSet_eq (p := 3) (k := 1) (m := 4) hH
      (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
      (Finset.card_pos.mp (by rw [hc3]; decide))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (H ⧸ Subgroup.center H)))
    have hP3 : Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) = 3 := by
      simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := 4)
        (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
    have hPidx : (P : Subgroup (H ⧸ Subgroup.center H)).index = 4 := by
      have hm := (P : Subgroup (H ⧸ Subgroup.center H)).card_mul_index
      change Nat.card ↥(P : Subgroup (H ⧸ Subgroup.center H)) *
        (P : Subgroup (H ⧸ Subgroup.center H)).index = q at hm
      rw [hP3, hq12] at hm; omega
    have hdvd : 3 ∣ 4 := by rw [← hc3, hn3, ← hPidx]; exact P.card_dvd_index
    exact absurd hdvd (by decide)
  · exfalso
    have hq16 : q = 16 := by rw [hq, hr, ha]
    have heven : ∀ K ∈ A, 2 ∣ Nat.card ↥K := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hdvd16 : Nat.card ↥K ∣ 2 ^ 4 := by
        rw [show 2 ^ 4 = 16 by rfl, ← hq16]; exact hb.2.2
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd16
      have hk1 : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hk; omega
      rw [hk]; exact dvd_pow_self 2 (by omega)
    have h2dvd : 2 ∣ ∑ K ∈ A, Nat.card ↥K := Finset.dvd_sum heven
    rw [← hsum, hq16] at h2dvd
    exact absurd h2dvd (by decide)
  · exact Or.inr (Or.inl (hcard_eq.trans (by rw [hq, hr, ha])))
  · exfalso
    exact hnc (isCyclic_of_natCard_eq_prime_mul_prime_not_dvd Nat.prime_three Nat.prime_five
      (by decide) (by decide) (by change q = 3 * 5; rw [hq, hr, ha]))
  · have hq20 : q = 20 := by rw [hq, hr, ha]
    have hrest4 : ∀ K ∈ A.erase H₁, Nat.card ↥K = 4 :=
      forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase5]; omega)
    have hH₁_norm : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hcard ↦ by
      by_contra hne
      have h4 := hrest4 K (Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr hK⟩)
      omega
    obtain ⟨H₂, hH₂e⟩ := Finset.card_pos.mp (by rw [herase5]; decide : 0 < (A.erase H₁).card)
    have hH₂_mem : H₂ ∈ quotientCentSet H :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH₂e)
    have hH₂_ne : H₂ ≠ H₁ := Finset.ne_of_mem_erase hH₂e
    have hH₂4 : Nat.card ↥H₂ = 4 := hrest4 H₂ hH₂e
    have hinf : H₁ ⊓ H₂ = ⊥ := pairwise_inf_eq_bot_quotientCentSet hCA hH₁ hH₂_mem hH₂_ne.symm
    have hfaith : ∀ h ∈ H₂, (∀ n ∈ H₁, h * n * h⁻¹ = n) → h = 1 := fun h hh hcent ↦ by
      by_contra hh1
      have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      obtain ⟨⟨x, hxH₁⟩, hx5⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 5
        (by change 5 ∣ a₁; rw [ha])
      have hox : orderOf x = 5 := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hx5
      have hcomm : Commute x h := by
        have hc := hcent x hxH₁
        calc x * h = (h * x * h⁻¹) * h := congrArg (· * h) hc.symm
          _ = h * x := by group
      have hoy_dvd : orderOf h ∣ 4 := by
        rw [Subgroup.orderOf_coe (⟨h, hh⟩ : H₂), ← hH₂4]; exact orderOf_dvd_natCard _
      have hoy_ge2 : 2 ≤ orderOf h := by
        have hpos := orderOf_pos h
        have hne1 : orderOf h ≠ 1 := fun h1 ↦ hh1 (orderOf_eq_one_iff.mp h1)
        omega
      have hcop : Nat.Coprime (orderOf x) (orderOf h) := by
        rw [hox]; exact Nat.Coprime.coprime_dvd_right hoy_dvd (by decide)
      exact not_coprime_commute_of_mem_quotientCentSet hCA hH₁ hH₂_mem hH₂_ne.symm hxH₁ hh hh1
        hcomm hcop fun K hK hKne hdvd ↦ by
          have hK4 : Nat.card ↥K = 4 :=
            hrest4 K (Finset.mem_erase.mpr ⟨hKne, (Set.Finite.mem_toFinset _).mpr hK⟩)
          have := Nat.le_of_dvd (by omega : 0 < Nat.card ↥K) hdvd
          rw [hox, hK4] at this; omega
    obtain ⟨e⟩ := nonempty_mulEquiv_affineGroup_zmod (Q := H ⧸ Subgroup.center H)
      Nat.prime_five hq20 ha hH₂4 hinf hfaith
    exact Or.inl ⟨eIso.quotCenterEquiv.trans e⟩
  · exact Or.inr (Or.inr (hcard_eq.trans (by rw [hq, hr, ha])))

end SmallCountSixSeven

/-! ### 3. Affine Frobenius Central Quotients: Derived Subgroup and Centralizer Counts -/

section AffineFrobenius

private lemma finite_centSet_of_quotient_center_mulEquiv_finite {G Q : Type*} [Group G] [Group Q]
    [Finite Q] (e : G ⧸ Subgroup.center G ≃* Q) : (centSet G).Finite := by
  classical
  have : Finite (G ⧸ Subgroup.center G) := Finite.of_equiv Q e.symm.toEquiv
  let π := QuotientGroup.mk' (Subgroup.center G)
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  let s : Finset (Subgroup G) :=
    Finset.univ.image fun H : Subgroup (G ⧸ Subgroup.center G) ↦ H.comap π
  refine (Finset.finite_toSet s).subset ?_
  rintro C ⟨x, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(Subgroup.centralizer {x}).map π,
    Finset.mem_univ _, Subgroup.comap_map_eq_self
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)⟩)

private lemma isMulCommutative_of_isCyclic_quotient_subgroupOf_center {G : Type*} [Group G]
    (C : Subgroup G) (hcyc : IsCyclic (C ⧸ (Subgroup.center G).subgroupOf C)) :
    IsMulCommutative C := by
  have hleZ : (Subgroup.center G).subgroupOf C ≤ Subgroup.center C := fun ⟨c, _⟩ hc ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hc y)
  let q := QuotientGroup.mk' ((Subgroup.center G).subgroupOf C)
  exact q.isMulCommutative_of_isCyclic_of_ker_le_center ((QuotientGroup.ker_mk' _).le.trans hleZ)

private def subgroupMapMulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (S : Subgroup B) :
    S ≃* S.comap e.toMonoidHom where
  toFun s := ⟨e.symm s.val, by simp⟩
  invFun t := ⟨e t.val, t.property⟩
  left_inv s := Subtype.ext (e.apply_symm_apply s.val)
  right_inv t := Subtype.ext (e.symm_apply_apply t.val)
  map_mul' a b := Subtype.ext (map_mul e.symm a.val b.val)

private lemma commutator_and_hasCentralizerCount_of_quotient_center_affineGroup_finite
    {H : Type*} [Group H] [Finite H] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (e : H ⧸ Subgroup.center H ≃* TauCeti.AffineGroup (ZMod p)) :
    (IsCyclic (_root_.commutator H) ∧ Nat.card (_root_.commutator H) = p) ∧
      HasCentralizerCount H (p + 2) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := QuotientGroup.mk' (Subgroup.center H)
  let Tbar : Subgroup (H ⧸ Subgroup.center H) :=
    (TauCeti.affineTranslationSubgroup (ZMod p)).comap e.toMonoidHom
  let Lbar : Subgroup (H ⧸ Subgroup.center H) :=
    (TauCeti.affineLinearSubgroup (ZMod p)).comap e.toMonoidHom
  let K : Subgroup H := Tbar.comap π
  let L : Subgroup H := Lbar.comap π
  have hZK : Subgroup.center H ≤ K := fun z hz ↦ by
    change e (π z) ∈ TauCeti.affineTranslationSubgroup (ZMod p)
    rw [show π z = 1 from (QuotientGroup.eq_one_iff z).mpr hz, map_one]
    exact one_mem _
  have hZL : Subgroup.center H ≤ L := fun z hz ↦ by
    change e (π z) ∈ TauCeti.affineLinearSubgroup (ZMod p)
    rw [show π z = 1 from (QuotientGroup.eq_one_iff z).mpr hz, map_one]
    exact one_mem _
  have hK_map : K.map π = Tbar := Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective (Subgroup.center H)) Tbar
  have hL_map : L.map π = Lbar := Subgroup.map_comap_eq_self_of_surjective
    (QuotientGroup.mk'_surjective (Subgroup.center H)) Lbar
  have hTbar_norm : Tbar.Normal := Subgroup.Normal.comap inferInstance e.toMonoidHom
  have hK_norm : K.Normal := Subgroup.Normal.comap hTbar_norm π
  have hTbar_card : Nat.card ↥Tbar = p := by
    have h1 := (Nat.card_congr
      (subgroupMapMulEquiv e (TauCeti.affineTranslationSubgroup (ZMod p))).toEquiv).symm
    rw [h1, TauCeti.card_affineTranslationSubgroup, Nat.card_zmod]
  have hLbar_cyc : IsCyclic Lbar := by
    let eL := subgroupMapMulEquiv e (TauCeti.affineLinearSubgroup (ZMod p))
    let φL : (ZMod p)ˣ →* TauCeti.affineLinearSubgroup (ZMod p) :=
      { toFun := fun u ↦ ⟨SemidirectProduct.inr u,
          (TauCeti.mem_affineLinearSubgroup_iff _).mpr rfl⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun u v ↦ Subtype.ext (map_mul _ u v) }
    have hφL_surj : Function.Surjective φL := fun ⟨g, hg⟩ ↦ by
      have hg0 : g.left.toAdd = 0 := (TauCeti.mem_affineLinearSubgroup_iff g).mp hg
      refine ⟨g.right, Subtype.ext (SemidirectProduct.ext ?_ rfl)⟩
      exact Multiplicative.toAdd.injective hg0.symm
    exact isCyclic_of_surjective (eL.toMonoidHom.comp φL) (eL.surjective.comp hφL_surj)
  have hTbar_cyc : IsCyclic Tbar := isCyclic_of_prime_card hTbar_card
  have hquot_eq : ∀ (S : Subgroup (H ⧸ Subgroup.center H)),
      Nonempty (S.comap π ⧸ (Subgroup.center H).subgroupOf (S.comap π) ≃* S) := fun S ↦ by
    let φ : S.comap π →* S :=
      { toFun := fun s ↦ ⟨π s.val, s.property⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b ↦ Subtype.ext (map_mul π a.val b.val) }
    have hsurj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨⟨g, hq⟩, rfl⟩
    have hker : φ.ker = (Subgroup.center H).subgroupOf (S.comap π) := by
      ext ⟨s, _⟩; simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩
  obtain ⟨hK_quot_eq⟩ := hquot_eq Tbar
  obtain ⟨hL_quot_eq⟩ := hquot_eq Lbar
  have hK_comm : IsMulCommutative K := isMulCommutative_of_isCyclic_quotient_subgroupOf_center K
    (isCyclic_of_surjective hK_quot_eq.symm hK_quot_eq.symm.surjective)
  have hL_comm : IsMulCommutative L := isMulCommutative_of_isCyclic_quotient_subgroupOf_center L
    (isCyclic_of_surjective hL_quot_eq.symm hL_quot_eq.symm.surjective)
  have hcomp_aff := TauCeti.isComplement'_affineTranslationSubgroup_affineLinearSubgroup (ZMod p)
  have hcomp_bar : Tbar.IsComplement' Lbar := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · refine Subgroup.disjoint_def.mpr ?_
      intro q hqT hqL
      have h1 : e q = 1 := Subgroup.disjoint_def.mp hcomp_aff.disjoint hqT hqL
      exact e.injective (h1.trans (map_one e).symm)
    · refine Set.eq_univ_iff_forall.mpr fun q ↦ ?_
      obtain ⟨⟨t, l⟩, htl⟩ := hcomp_aff.2 (e q)
      refine Set.mem_mul.mpr ⟨e.symm t.val, by simp [Tbar], e.symm l.val, by simp [Lbar], ?_⟩
      rw [← map_mul, show (t.val : TauCeti.AffineGroup (ZMod p)) * l.val = e q from htl,
        e.symm_apply_apply]
  have hFrob_aff : TauCeti.IsFrobeniusComplement (TauCeti.affineLinearSubgroup (ZMod p)) :=
    TauCeti.isFrobeniusComplement_affineLinearSubgroup (ZMod p) (by rw [Nat.card_zmod]; exact hp3)
  have hFrob_bar : TauCeti.IsFrobeniusComplement Lbar :=
    { ne_bot := fun hbot ↦ hFrob_aff.ne_bot <| eq_bot_iff.mpr fun g hg ↦ by
        have h1 : e.symm g ∈ (⊥ : Subgroup _) := hbot ▸ (by simpa [Lbar] using hg)
        rw [Subgroup.mem_bot] at h1 ⊢
        calc g = e (e.symm g) := (e.apply_symm_apply g).symm
          _ = 1 := by rw [h1, map_one]
      ne_top := fun htop ↦ hFrob_aff.ne_top <| eq_top_iff.mpr fun g _ ↦ by
        have hmem : e.symm g ∈ Lbar := htop ▸ Subgroup.mem_top _
        simpa [Lbar] using hmem
      isTISubgroup := hFrob_aff.isTISubgroup.comap e.toMonoidHom e.injective }
  have hHK_cyc : IsCyclic (H ⧸ K) := by
    let ψ : H ⧸ K →* (H ⧸ Subgroup.center H) ⧸ Tbar :=
      QuotientGroup.lift K ((QuotientGroup.mk' Tbar).comp π) fun x hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact hx
    have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun q hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (π x) = (1 : (H ⧸ Subgroup.center H) ⧸ Tbar) at hq
      exact (QuotientGroup.eq_one_iff x).mpr ((QuotientGroup.eq_one_iff (π x)).mp hq)
    have heq_quot := hcomp_bar.symm.QuotientMulEquiv
    exact isCyclic_of_injective (heq_quot.toMonoidHom.comp ψ) (heq_quot.injective.comp hψ_inj)
  have hisaacs := K.natCard_eq_natCard_commutator_mul_inf_center hK_comm hHK_cyc
  rw [inf_of_le_right hZK] at hisaacs
  have hcomm_card : Nat.card (_root_.commutator H) = p := by
    have hsub := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center H).subgroupOf K)
    have hsubZ : Nat.card ↥((Subgroup.center H).subgroupOf K) = Nat.card ↥(Subgroup.center H) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv
    have hq_card : Nat.card (K ⧸ (Subgroup.center H).subgroupOf K) = p :=
      (Nat.card_congr hK_quot_eq.toEquiv).trans hTbar_card
    rw [hq_card, hsubZ, hisaacs] at hsub
    exact Nat.mul_right_cancel Nat.card_pos hsub
  have hcomm_cyc : IsCyclic (_root_.commutator H) := isCyclic_of_prime_card hcomm_card
  have hcnt : HasCentralizerCount H (p + 2) := by
    rw [← hcomm_card]
    exact hasCentralizerCount_commutator_add_two_of_frobenius_quotient_center
      hZK hZL hK_comm hL_comm (by rwa [hK_map, hL_map]) (by rwa [hL_map])
  exact ⟨⟨hcomm_cyc, hcomm_card⟩, hcnt⟩

/-- **Derived subgroup of affine-quotient groups**: for every odd prime `p` and every group `G`
(finite or infinite) with `G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod p)`, the derived
subgroup `_root_.commutator G` is cyclic of order `p`. -/
theorem commutator_of_quotient_center_affineGroup_zmod_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (e : G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod p)) :
    IsCyclic (_root_.commutator G) ∧ Nat.card (_root_.commutator G) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : (centSet G).Finite := finite_centSet_of_quotient_center_mulEquiv_finite e
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hfin
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hH := commutator_and_hasCentralizerCount_of_quotient_center_affineGroup_finite hp hp3
    (eIso.quotCenterEquiv.symm.trans e)
  refine ⟨?_, (Nat.card_congr eIso.commutatorEquiv.toEquiv).trans hH.1.2⟩
  have : IsCyclic (_root_.commutator H) := hH.1.1
  exact isCyclic_of_surjective eIso.commutatorEquiv.symm eIso.commutatorEquiv.symm.surjective

/-- **Centralizer count of affine-quotient groups**: for every odd prime `p` and every group `G`
(finite or infinite) with `G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod p)`, `G` has
centralizer count `p + 2`. -/
theorem hasCentralizerCount_of_quotient_center_affineGroup_zmod_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p)
    (e : G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod p)) :
    HasCentralizerCount G (p + 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : (centSet G).Finite := finite_centSet_of_quotient_center_mulEquiv_finite e
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hfin
  have hiso' : IsIsoclinic G H := hiso
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hH := commutator_and_hasCentralizerCount_of_quotient_center_affineGroup_finite hp hp3
    (eIso.quotCenterEquiv.symm.trans e)
  exact hiso'.hasCentralizerCount_iff.mpr hH.2

/-- Every group `G` (finite or infinite) with
`G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 5)` is a `7`-centralizer group. -/
theorem hasCentralizerCount_of_quotient_center_affineGroup_zmod_five {G : Type*} [Group G]
    (e : G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 5)) :
    HasCentralizerCount G 7 :=
  hasCentralizerCount_of_quotient_center_affineGroup_zmod_prime Nat.prime_five (by decide) e

/-- The finite affine group `TauCeti.AffineGroup (ZMod 5)` of order `20` has exactly `7` element
centralizers. -/
theorem hasCentralizerCount_affineGroup_zmod_five :
    HasCentralizerCount (TauCeti.AffineGroup (ZMod 5)) 7 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Nontrivial (ZMod 5)ˣ := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [Nat.card_units, Nat.card_zmod]; decide)
  have hZ : Subgroup.center (TauCeti.AffineGroup (ZMod 5)) = ⊥ :=
    TauCeti.AffineGroup.center_eq_bot_of_nontrivial_units (ZMod 5)
  exact hasCentralizerCount_of_quotient_center_affineGroup_zmod_five
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans (QuotientGroup.quotientBot))

end AffineFrobenius

end Group
