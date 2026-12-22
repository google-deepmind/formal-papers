module

public import PaperLib.GroupTheory.Centralizer.SmallCountSix
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.SpecificGroups.Affine

/-!
# Small Centralizer Counts: Classification for $n = 9$ and $\mathrm{Aff}_1(\mathbb{F}_7)$

Building on `PaperLib.GroupTheory.Centralizer.SmallCount` and
`PaperLib.GroupTheory.Centralizer.SmallCountSix`, this module classifies the central quotient
$G / Z(G)$ of every $9$-centralizer group (finite or infinite) and establishes the affine
Frobenius realization $\mathrm{Aff}_1(\mathbb{F}_7)$:

* $n = 9$: either $G / Z(G) \cong \mathrm{Aff}_1(\mathbb{F}_7)$ or
  $|G / Z(G)| \in \{14, 21, 49\}$;
* every group $G$ (finite or infinite) with $G / Z(G) \cong \mathrm{Aff}_1(\mathbb{F}_7)$ is a
  $9$-centralizer group, and `TauCeti.AffineGroup (ZMod 7)` itself has centralizer count $9$.

## Main declarations

* `Group.quotient_center_of_hasCentralizerCount_nine`.
* `Group.hasCentralizerCount_of_quotient_center_affineGroup_zmod_seven`,
  `Group.hasCentralizerCount_affineGroup_zmod_seven`.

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
  have hdvdP : Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ p :=
    @Eq.ndrec ℕ (Nat.card ↥(P : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_left : (P : Subgroup Q) ⊓ R ≤ P)) p hPcard
  have hdvdR : Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ q :=
    @Eq.ndrec ℕ (Nat.card ↥(R : Subgroup Q)) (fun m ↦ Nat.card ↥((P : Subgroup Q) ⊓ R) ∣ m)
      (Subgroup.card_dvd_of_le (inf_le_right : (P : Subgroup Q) ⊓ R ≤ R)) q hRcard
  have hPR_bot : (P : Subgroup Q) ⊓ R = ⊥ := Subgroup.eq_bot_of_card_eq _ <|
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

private lemma card_mulAut_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C] {m : ℕ}
    (hm : 0 < m) (hcard : Nat.card C = m) : Nat.card (MulAut C) = Nat.card (ZMod m)ˣ := by
  have : NeZero m := ⟨hm.ne'⟩
  let eAut : (ZMod m)ˣ ≃* MulAut C :=
    (MulEquiv.ofBijective (TauCeti.affineAction (ZMod m)) (affineAction_bijective m)).trans
      (MulAut.congr (mulEquivZModOfIsCyclic hm hcard))
  exact (Nat.card_congr eAut.toEquiv).symm

private lemma exists_ne_one_commute_of_not_dvd_card_mulAut {Q : Type*} [Group Q]
    {N H : Subgroup Q} [N.Normal] (hndvd : ¬ Nat.card ↥H ∣ Nat.card (MulAut N)) :
    ∃ h ∈ H, h ≠ 1 ∧ ∀ n ∈ N, Commute n h := by
  let conjH : H →* MulAut N :=
    { toFun := fun h ↦ MulAut.conjNormal (h : Q)
      map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
      map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun _ ↦ Subtype.ext (by simp [mul_assoc]) }
  have hninj : ¬ Function.Injective conjH := fun hinj ↦ hndvd <| by
    have hcard : Nat.card ↥H = Nat.card ↥conjH.range :=
      Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
    rw [hcard]; exact Subgroup.card_subgroup_dvd_card conjH.range
  have hker : conjH.ker ≠ ⊥ := fun hbot ↦ hninj ((MonoidHom.ker_eq_bot_iff conjH).mp hbot)
  obtain ⟨⟨h, hhH⟩, hh1, hhker⟩ : ∃ x : H, x ≠ 1 ∧ x ∈ conjH.ker := by
    by_contra hall; push Not at hall
    exact hker (eq_bot_iff.mpr fun x hx ↦ by_contra fun hx1 ↦ hall x hx1 hx)
  refine ⟨h, hhH, fun h1 ↦ hh1 (Subtype.ext h1), fun n hn ↦ ?_⟩
  have hconj : h * n * h⁻¹ = n := by
    simpa [conjH] using congrArg Subtype.val
      (MulEquiv.ext_iff.mp (MonoidHom.mem_ker.mp hhker) ⟨n, hn⟩)
  exact (show n * h = h * n by calc n * h = (h * n * h⁻¹) * h := congrArg (· * h) hconj.symm
    _ = h * n := by group)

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
    eAct.symm.toMonoidHom.comp ((MulAut.congr eN.symm).toMonoidHom.comp conjH)
  have hψ_inj : Function.Injective ψ := by
    refine eAct.symm.injective.comp ((MulAut.congr eN.symm).injective.comp ?_)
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
        have hψ : eAct.symm (MulAut.congr eN.symm (conjH (eH.symm u))) = u :=
          eH.apply_symm_apply u
        have hact : eAct u = MulAut.congr eN.symm (conjH (eH.symm u)) :=
          (congrArg eAct hψ).symm.trans (eAct.apply_symm_apply _)
        have hx := congrArg (fun α : MulAut (Multiplicative (ZMod p)) ↦ (eN (α x) : Q)) hact
        simpa [eAct, conjH] using hx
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

private lemma forall_eq_of_sum_eq_card_mul {α : Type*} {s : Finset α} {f : α → ℕ} {M : ℕ}
    (hle : ∀ x ∈ s, f x ≤ M) (hsum : ∑ x ∈ s, f x = s.card * M) :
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
  rw [hpart, h1, h2, show (s.filter fun x ↦ ¬ f x = a).card =
    s.card - (s.filter fun x ↦ f x = a).card by omega]

private lemma card_filter_mem_subgroup_ne_one {Q : Type*} [Group Q] [Fintype Q] [DecidableEq Q]
    (K : Subgroup Q) [DecidablePred (· ∈ K)] {m : ℕ} (hm : Nat.card ↥K = m) :
    (Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1).card = m - 1 := by
  have h1 : (Finset.univ.filter fun q : Q ↦ q ∈ K).card = m := by
    rw [← hm, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Q ↦ q ∈ K) (p := fun q : Q ↦ q ≠ 1)
  have hones : (Finset.univ.filter fun q : Q ↦ q ∈ K).filter (fun q : Q ↦ ¬ q ≠ 1) = {1} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ one_mem _, h⟩⟩
  have heq : (Finset.univ.filter fun q : Q ↦ q ∈ K).filter (fun q : Q ↦ q ≠ 1) =
      Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1 := by ext q; simp [Finset.mem_filter]
  rw [heq, hones, Finset.card_singleton, h1] at hpart; omega

private lemma not_five_order_three_of_natCard_eighteen {H : Type*} [Group H] [Finite H]
    (hCA : IsCAGroup H) (hq18 : Nat.card (H ⧸ Subgroup.center H) = 18)
    (S3 : Finset (Subgroup (H ⧸ Subgroup.center H)))
    (hS3 : ∀ K ∈ S3, K ∈ quotientCentSet H ∧ Nat.card ↥K = 3)
    (hc3 : 5 ≤ S3.card) : False := by
  classical
  let Q := H ⧸ Subgroup.center H
  let _ := Fintype.ofFinite Q
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 Q))
  have hP9 : Nat.card ↥(P : Subgroup Q) = 9 := by
    simpa using sylow_card_of_mul_not_dvd P (k := 2) (m := 2) (by rw [hq18]; norm_num) (by decide)
  have hPidx : (P : Subgroup Q).index = 2 := by
    have hm := (P : Subgroup Q).card_mul_index; rw [hP9, hq18] at hm; omega
  have : P.Normal := Subgroup.normal_of_index_eq_two hPidx
  have hleP : ∀ K ∈ S3, K ≤ (P : Subgroup Q) := fun K hK ↦ by
    have hKp : IsPGroup 3 K := IsPGroup.of_card (by rw [(hS3 K hK).2, pow_one])
    obtain ⟨S, hKS⟩ := hKp.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q P S
    have hSeq : g • P = P := Sylow.smul_eq_of_normal
    exact hSeq ▸ hKS
  let fib (K : Subgroup Q) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1
  have hdisj : (S3 : Set (Subgroup Q)).PairwiseDisjoint fib :=
    fun K₁ h₁ K₂ h₂ hne ↦ Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqK₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      exact hq1 (Subgroup.mem_bot.mp
        (pairwise_inf_eq_bot_quotientCentSet hCA (hS3 K₁ h₁).1 (hS3 K₂ h₂).1 hne ▸
          ⟨hqK₁, (Finset.mem_filter.mp hq₂).2.1⟩))
  have hsub : S3.biUnion fib ⊆ Finset.univ.filter fun q : Q ↦ q ∈ (P : Subgroup Q) ∧ q ≠ 1 :=
    fun q hq ↦ by
      obtain ⟨K, hKS, hqf⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqK, hq1⟩ := (Finset.mem_filter.mp hqf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleP K hKS hqK, hq1⟩
  have hle8 : (S3.biUnion fib).card ≤ 8 :=
    (Finset.card_le_card hsub).trans (card_filter_mem_subgroup_ne_one (P : Subgroup Q) hP9).le
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun K hK ↦
      card_filter_mem_subgroup_ne_one K (hS3 K hK).2,
    Finset.sum_const, smul_eq_mul] at hle8
  omega

private lemma not_seven_order_four_of_natCard_twenty_four {H : Type*} [Group H] [Finite H]
    (hCA : IsCAGroup H) (hq24 : Nat.card (H ⧸ Subgroup.center H) = 24)
    (S4 : Finset (Subgroup (H ⧸ Subgroup.center H)))
    (hS4 : ∀ K ∈ S4, K ∈ quotientCentSet H ∧ Nat.card ↥K = 4)
    (hc4 : S4.card = 7) : False := by
  classical
  let Q := H ⧸ Subgroup.center H
  let _ := Fintype.ofFinite Q
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite (Sylow 2 Q)
  obtain ⟨S₀⟩ := (inferInstance : Nonempty (Sylow 2 Q))
  have hS8 : ∀ S : Sylow 2 Q, Nat.card ↥(S : Subgroup Q) = 8 := fun S ↦ by
    simpa using sylow_card_of_mul_not_dvd S (k := 3) (m := 3) (by rw [hq24]; norm_num) (by decide)
  have hidx3 : (S₀ : Subgroup Q).index = 3 := by
    have hm := (S₀ : Subgroup Q).card_mul_index; rw [hS8 S₀, hq24] at hm; omega
  have hdvd3 : Nat.card (Sylow 2 Q) ∣ 3 := hidx3 ▸ S₀.card_dvd_index
  let f (S : Sylow 2 Q) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ (S : Subgroup Q) ∧ q ≠ 1
  have hf7 : ∀ S : Sylow 2 Q, (f S).card = 7 := fun S ↦
    card_filter_mem_subgroup_ne_one (S : Subgroup Q) (hS8 S)
  have hle15 : ((Finset.univ : Finset (Sylow 2 Q)).biUnion f).card ≤ 15 := by
    rcases Nat.prime_three.eq_one_or_self_of_dvd _ hdvd3 with h1 | h3
    · have hcard1 : (Finset.univ : Finset (Sylow 2 Q)).card = 1 := by
        rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
      obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard1
      rw [hS, Finset.singleton_biUnion, hf7 S]; decide
    · have hinf_ge4 : ∀ S₁ S₂ : Sylow 2 Q,
          4 ≤ Nat.card ↥((S₁ : Subgroup Q) ⊓ (S₂ : Subgroup Q)) := fun S₁ S₂ ↦ by
        let A₁ : Subgroup Q := S₁
        let A₂ : Subgroup Q := S₂
        let K : Subgroup Q := A₁ ⊓ A₂
        let K₁ : Subgroup ↥A₁ := K.subgroupOf A₁
        have hK_card : Nat.card ↥K₁ = Nat.card ↥K :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
        have hm1 := K₁.card_mul_index; rw [hK_card, hS8 S₁] at hm1
        let g : (↥A₁ ⧸ K₁) × ↥A₂ → Q :=
          fun p ↦ ((Quotient.out p.1 : ↥A₁) : Q) * (p.2 : Q)
        have hginj : Function.Injective g := fun ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h ↦ by
          change ((Quotient.out q₁ : ↥A₁) : Q) * (b₁ : Q) =
            ((Quotient.out q₂ : ↥A₁) : Q) * (b₂ : Q) at h
          set a₁ := Quotient.out q₁; set a₂ := Quotient.out q₂
          have hrel : (a₁ : Q)⁻¹ * (a₂ : Q) = (b₁ : Q) * (b₂ : Q)⁻¹ := by
            calc (a₁ : Q)⁻¹ * (a₂ : Q) = (a₁ : Q)⁻¹ * ((a₂ : Q) * (b₂ : Q)) * (b₂ : Q)⁻¹ := by group
              _ = (a₁ : Q)⁻¹ * ((a₁ : Q) * (b₁ : Q)) * (b₂ : Q)⁻¹ := by rw [← h]
              _ = (b₁ : Q) * (b₂ : Q)⁻¹ := by group
          have hb_mem : (b₁ : Q) * (b₂ : Q)⁻¹ ∈ A₂ :=
              A₂.mul_mem b₁.property (A₂.inv_mem b₂.property)
          rw [← hrel] at hb_mem
          have hmemK₁ : a₁⁻¹ * a₂ ∈ K₁ := Subgroup.mem_subgroupOf.mpr
            ⟨A₁.mul_mem (A₁.inv_mem a₁.property) a₂.property, hb_mem⟩
          have hqeq : q₁ = q₂ := by
            rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact QuotientGroup.eq.mpr hmemK₁
          subst hqeq; exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
        have hle24 : K₁.index * 8 ≤ 24 := by
          have hc := Nat.card_le_card_of_injective g hginj
          rwa [Nat.card_prod, ← Subgroup.index_eq_card, hS8 S₂, hq24] at hc
        have hpos : 0 < Nat.card ↥K := Nat.card_pos
        change 4 ≤ Nat.card ↥K
        have hidx_le : K₁.index ≤ 3 := by omega
        rcases (show K₁.index = 0 ∨ K₁.index = 1 ∨ K₁.index = 2 ∨ K₁.index = 3 by omega) with
          h | h | h | h
        · rw [h, mul_zero] at hm1; omega
        · rw [h, mul_one] at hm1; omega
        · rw [h] at hm1; omega
        · rw [h] at hm1; omega
      have hcard3 : (Finset.univ : Finset (Sylow 2 Q)).card = 3 := by
        rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
      obtain ⟨S₁, S₂, S₃, _, _, _, huniv⟩ := Finset.card_eq_three.mp hcard3
      have hdiff_le4 : ∀ A B : Sylow 2 Q, (f B \ f A).card ≤ 4 := fun A B ↦ by
        have hsub : Finset.univ.filter
            (fun q : Q ↦ q ∈ ((A : Subgroup Q) ⊓ (B : Subgroup Q)) ∧ q ≠ 1) ⊆ f B ∩ f A :=
          fun q hq ↦ by
            obtain ⟨⟨hqA, hqB⟩, hq1⟩ := (Finset.mem_filter.mp hq).2
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqB, hq1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqA, hq1⟩⟩
        have := card_filter_mem_subgroup_ne_one ((A : Subgroup Q) ⊓ (B : Subgroup Q)) rfl
        have := hinf_ge4 A B; have := Finset.card_le_card hsub
        have := Finset.card_sdiff_add_card_inter (f B) (f A); have := hf7 B; omega
      rw [huniv, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
      have hsub : f S₁ ∪ (f S₂ ∪ f S₃) ⊆ f S₁ ∪ (f S₂ \ f S₁) ∪ (f S₃ \ f S₁) := fun q hq ↦ by
        simp only [Finset.mem_union, Finset.mem_sdiff] at hq ⊢; tauto
      have hu1 := (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have := hf7 S₁; have := hdiff_le4 S₁ S₂; have := hdiff_le4 S₁ S₃; omega
  let fib (K : Subgroup Q) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ K ∧ q ≠ 1
  have hdisj : (S4 : Set (Subgroup Q)).PairwiseDisjoint fib := fun K₁ h₁ K₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqK₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      exact hq1 (Subgroup.mem_bot.mp
        (pairwise_inf_eq_bot_quotientCentSet hCA (hS4 K₁ h₁).1 (hS4 K₂ h₂).1 hne ▸
          ⟨hqK₁, (Finset.mem_filter.mp hq₂).2.1⟩))
  have hsub : S4.biUnion fib ⊆ (Finset.univ : Finset (Sylow 2 Q)).biUnion f := fun q hq ↦ by
    obtain ⟨K, hKS4, hqf⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqK, hq1⟩ := (Finset.mem_filter.mp hqf).2
    have hK4 : Nat.card ↥K = 4 := (hS4 K hKS4).2
    have hKp : IsPGroup 2 K := IsPGroup.of_card (by rw [hK4]; norm_num : Nat.card ↥K = 2 ^ 2)
    obtain ⟨S, hKS⟩ := hKp.exists_le_sylow
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ S,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hKS hqK, hq1⟩⟩
  have hcard21 : (S4.biUnion fib).card = 21 := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun K hK ↦
        card_filter_mem_subgroup_ne_one K (hS4 K hK).2,
      Finset.sum_const, smul_eq_mul, hc4]
  have hle := (Finset.card_le_card hsub).trans hle15
  omega

private lemma card_quotientCentSet_toFinset_nine {H : Type*} [Group H]
    (hH : HasCentralizerCount H 9) :
    (ncard_quotientCentSet_eq_sub_one hH).1.toFinset.card = 8 := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  exact (ncard_quotientCentSet_eq_sub_one hH).2

private lemma not_natCard_thirty_of_hasCentralizerCount_nine {H : Type*} [Group H] [Finite H]
    (hCA : IsCAGroup H) (hH : HasCentralizerCount H 9)
    (hq30 : Nat.card (H ⧸ Subgroup.center H) = 30)
    {H₁ : Subgroup (H ⧸ Subgroup.center H)} (hH₁ : H₁ ∈ quotientCentSet H)
    (hle5 : ∀ K ∈ quotientCentSet H, K ≠ H₁ → Nat.card ↥K ≤ 5)
    (ha6 : Nat.card ↥H₁ ≤ 6) : False := by
  classical
  let Q := H ⧸ Subgroup.center H
  let A : Finset (Subgroup Q) := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA8 : A.card = 8 := card_quotientCentSet_toFinset_nine hH
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase7 : (A.erase H₁).card = 7 := by rw [Finset.card_erase_of_mem hH₁A, hA8]
  have hsum : 37 = ∑ K ∈ A, Nat.card ↥K := by
    simpa [hq30] using sum_natCard_quotientCentSet_eq hCA hH (by decide)
  have hsum_er : Nat.card ↥H₁ + ∑ K ∈ A.erase H₁, Nat.card ↥K = 37 :=
    (Finset.add_sum_erase A (fun K : Subgroup Q ↦ Nat.card ↥K) hH₁A).trans hsum.symm
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S5 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 5 ^ 1
  let R5 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ ¬ Nat.card ↥K = 5 ^ 1
  have hle3_not5 : ∀ K ∈ A.erase H₁, Nat.card ↥K ≠ 5 → Nat.card ↥K ≤ 3 := fun K hK hne5 ↦ by
    have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
    have hb := card_bounds_of_mem_quotientCentSet hK_mem
    have hge2 : 2 ≤ Nat.card ↥K := hb.1
    have h5 : Nat.card ↥K ≤ 5 := hle5 K hK_mem (Finset.ne_of_mem_erase hK)
    have hdvd30 : Nat.card ↥K ∣ 30 := hq30 ▸ hb.2.2
    have hne4 : Nat.card ↥K ≠ 4 := fun h4 ↦ by rw [h4] at hdvd30; exact absurd hdvd30 (by decide)
    omega
  have hex5 : S5.Nonempty := by
    by_contra hempt
    rw [Finset.not_nonempty_iff_eq_empty] at hempt
    have hub21 : ∑ K ∈ A.erase H₁, Nat.card ↥K ≤ 21 := by
      calc ∑ K ∈ A.erase H₁, Nat.card ↥K
          ≤ ∑ _K ∈ A.erase H₁, 3 := Finset.sum_le_sum fun K hK ↦
              hle3_not5 K hK fun h5 ↦ Finset.notMem_empty K
                (hempt ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hK, h5⟩)
        _ = 21 := by rw [Finset.sum_const, herase7]; decide
    omega
  have hn5 := card_filter_sylow_quotientCentSet_eq (p := 5) (k := 1) (m := 6) hH
    (by rw [hq30]; norm_num) (by decide) hex5
  have hmod5 : S5.card % 5 = 1 := by
    have hm := card_sylow_modEq_one 5 Q
    have heq : S5.card = Nat.card (Sylow 5 Q) := hn5
    rw [← heq] at hm; simpa [Nat.ModEq] using hm
  have hle8 : S5.card ≤ 8 := hA8 ▸ Finset.card_filter_le A _
  have hpart : ∑ K ∈ A, Nat.card ↥K = ∑ K ∈ S5, Nat.card ↥K + ∑ K ∈ R5, Nat.card ↥K :=
    (Finset.sum_filter_add_sum_filter_not A
      (fun K : Subgroup Q ↦ Nat.card ↥K = 5 ^ 1) (fun K : Subgroup Q ↦ Nat.card ↥K)).symm
  have hs5 : ∑ K ∈ S5, Nat.card ↥K = S5.card * 5 := by
    simp only [S5]
    rw [Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2, Finset.sum_const,
      smul_eq_mul, pow_one]
  have hcf : S5.card + R5.card = 8 :=
    (Finset.card_filter_add_card_filter_not (s := A)
      (p := fun K : Subgroup Q ↦ Nat.card ↥K = 5 ^ 1)).trans hA8
  rcases (show S5.card = 1 ∨ S5.card = 6 by omega) with hc1 | hc6
  · have hub : ∑ K ∈ R5, Nat.card ↥K ≤ 24 := by
      by_cases hH₁_not5 : H₁ ∈ R5
      · have hsp : Nat.card ↥H₁ + ∑ K ∈ R5.erase H₁, Nat.card ↥K = ∑ K ∈ R5, Nat.card ↥K :=
          Finset.add_sum_erase R5 (fun K : Subgroup Q ↦ Nat.card ↥K) hH₁_not5
        have her_le : (R5.erase H₁).card ≤ 6 := by rw [Finset.card_erase_of_mem hH₁_not5]; omega
        have hub18 : ∑ K ∈ R5.erase H₁, Nat.card ↥K ≤ 18 := by
          calc ∑ K ∈ R5.erase H₁, Nat.card ↥K
              ≤ ∑ _K ∈ R5.erase H₁, 3 := Finset.sum_le_sum fun K hK ↦
                  hle3_not5 K (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hK,
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK)).1⟩)
                    (by simpa using (Finset.mem_filter.mp (Finset.mem_of_mem_erase hK)).2)
            _ ≤ 18 := by rw [Finset.sum_const, smul_eq_mul]; omega
        omega
      · calc ∑ K ∈ R5, Nat.card ↥K
            ≤ ∑ _K ∈ R5, 3 := Finset.sum_le_sum fun K hK ↦
                hle3_not5 K (Finset.mem_erase.mpr ⟨fun h ↦ hH₁_not5 (h ▸ hK),
                  (Finset.mem_filter.mp hK).1⟩) (by simpa using (Finset.mem_filter.mp hK).2)
          _ = 21 := by rw [Finset.sum_const, show R5.card = 7 by omega]; decide
          _ ≤ 24 := by decide
    have hsum_eq : 37 = 5 + ∑ K ∈ R5, Nat.card ↥K := by rw [hsum, hpart, hs5, hc1, one_mul]
    omega
  · obtain ⟨K₁, K₂, hne12, hpair⟩ := Finset.card_eq_two.mp (show R5.card = 2 by omega)
    have hsum7 : Nat.card ↥K₁ + Nat.card ↥K₂ = 7 := by
      have hp2 : 37 = 30 + (Nat.card ↥K₁ + Nat.card ↥K₂) := by
        rw [hsum, hpart, hs5, hc6, hpair, Finset.sum_pair hne12]
      omega
    have hmem1 : K₁ ∈ R5 := hpair ▸ Finset.mem_insert_self _ _
    have hmem2 : K₂ ∈ R5 := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hge1 : 2 ≤ Nat.card ↥K₁ := (card_bounds_of_mem_quotientCentSet
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hmem1).1)).1
    have hge2 : 2 ≤ Nat.card ↥K₂ := (card_bounds_of_mem_quotientCentSet
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hmem2).1)).1
    have hnot_H₁_le3 : ∀ M ∈ R5, M ≠ H₁ → Nat.card ↥M ≤ 3 := fun M hM hne ↦
      hle3_not5 M (Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hM).1⟩)
        (by simpa using (Finset.mem_filter.mp hM).2)
    have hR5_not45 : ∀ M ∈ R5, Nat.card ↥M ≠ 5 ∧ Nat.card ↥M ≠ 4 := fun M hM ↦ by
      refine ⟨by simpa using (Finset.mem_filter.mp hM).2, fun h4 ↦ ?_⟩
      have hdvd : Nat.card ↥M ∣ 30 :=
        hq30 ▸ (card_bounds_of_mem_quotientCentSet
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hM).1)).2.2
      rw [h4] at hdvd; exact absurd hdvd (by decide)
    by_cases h1 : K₁ = H₁
    · have hk1 : Nat.card ↥K₁ ≤ 6 := h1 ▸ ha6
      have hk2 : Nat.card ↥K₂ ≤ 3 := hnot_H₁_le3 K₂ hmem2 (h1 ▸ hne12.symm)
      have ⟨_, _⟩ := hR5_not45 K₁ hmem1; omega
    · by_cases h2 : K₂ = H₁
      · have hk2 : Nat.card ↥K₂ ≤ 6 := h2 ▸ ha6
        have hk1 : Nat.card ↥K₁ ≤ 3 := hnot_H₁_le3 K₁ hmem1 h1
        have ⟨_, _⟩ := hR5_not45 K₂ hmem2; omega
      · have := hnot_H₁_le3 K₁ hmem1 h1; have := hnot_H₁_le3 K₂ hmem2 h2; omega

private lemma not_natCard_thirty_six_of_hasCentralizerCount_nine {H : Type*} [Group H] [Finite H]
    (hCA : IsCAGroup H) (hH : HasCentralizerCount H 9)
    (hq36 : Nat.card (H ⧸ Subgroup.center H) = 36)
    {H₁ : Subgroup (H ⧸ Subgroup.center H)} (hH₁ : H₁ ∈ quotientCentSet H)
    (ha6 : Nat.card ↥H₁ = 6)
    (hle6 : ∀ K ∈ quotientCentSet H, Nat.card ↥K ≤ 6) : False := by
  classical
  let Q := H ⧸ Subgroup.center H
  let A : Finset (Subgroup Q) := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA8 : A.card = 8 := card_quotientCentSet_toFinset_nine hH
  have hsum : 43 = ∑ K ∈ A, Nat.card ↥K := by
    simpa [hq36] using sum_natCard_quotientCentSet_eq hCA hH (by decide)
  let S4 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 4
  have hS4_one : S4.card = 1 := by
    have hdiv : ∀ K ∈ A, Nat.card ↥K = 6 ∨ Nat.card ↥K = 4 ∨ Nat.card ↥K = 3 ∨
        Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge2 : 2 ≤ Nat.card ↥K := hb.1
      have h6 : Nat.card ↥K ≤ 6 := hle6 K hK_mem
      have hdvd36 : Nat.card ↥K ∣ 36 := hq36 ▸ hb.2.2
      have hne5 : Nat.card ↥K ≠ 5 := fun h5 ↦ by
        rw [h5] at hdvd36; exact absurd hdvd36 (by decide)
      omega
    let S6 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 6
    let N6 : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦ ¬ Nat.card ↥K = 6
    let R : Finset (Subgroup Q) := A.filter fun K : Subgroup Q ↦
      Nat.card ↥K ≠ 6 ∧ Nat.card ↥K ≠ 4
    have hpart6 : ∑ K ∈ A, Nat.card ↥K = ∑ K ∈ S6, Nat.card ↥K + ∑ K ∈ N6, Nat.card ↥K :=
      (Finset.sum_filter_add_sum_filter_not A
        (fun K : Subgroup Q ↦ Nat.card ↥K = 6) (fun K : Subgroup Q ↦ Nat.card ↥K)).symm
    have hcf6 : S6.card + N6.card = 8 :=
      (Finset.card_filter_add_card_filter_not (s := A)
        (p := fun K : Subgroup Q ↦ Nat.card ↥K = 6)).trans hA8
    have hN6_4 : N6.filter (fun K : Subgroup Q ↦ Nat.card ↥K = 4) = S4 := by
      ext K; simp only [N6, S4, Finset.mem_filter]
      exact ⟨fun ⟨⟨hKA, _⟩, h4⟩ ↦ ⟨hKA, h4⟩, fun ⟨hKA, h4⟩ ↦ ⟨⟨hKA, by rw [h4]; decide⟩, h4⟩⟩
    have hN6_R : N6.filter (fun K : Subgroup Q ↦ ¬ Nat.card ↥K = 4) = R := by
      ext K; simp only [N6, R, Finset.mem_filter, and_assoc]
    have hpart4 : ∑ K ∈ N6, Nat.card ↥K = ∑ K ∈ S4, Nat.card ↥K + ∑ K ∈ R, Nat.card ↥K := by
      have hp := (Finset.sum_filter_add_sum_filter_not N6
        (fun K : Subgroup Q ↦ Nat.card ↥K = 4) (fun K : Subgroup Q ↦ Nat.card ↥K)).symm
      rwa [hN6_4, hN6_R] at hp
    have hcf4 : S4.card + R.card = N6.card := by
      have hc := Finset.card_filter_add_card_filter_not (s := N6)
        (p := fun K : Subgroup Q ↦ Nat.card ↥K = 4)
      rwa [hN6_4, hN6_R] at hc
    have hs6 : ∑ K ∈ S6, Nat.card ↥K = S6.card * 6 := by
      rw [Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2, Finset.sum_const,
        smul_eq_mul]
    have hs4 : ∑ K ∈ S4, Nat.card ↥K = S4.card * 4 := by
      rw [Finset.sum_congr rfl fun K hK ↦ (Finset.mem_filter.mp hK).2, Finset.sum_const,
        smul_eq_mul]
    have hR_lo : 2 * R.card ≤ ∑ K ∈ R, Nat.card ↥K := by
      calc 2 * R.card = ∑ _K ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ K ∈ R, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦ by
            have ⟨hKA, hne6, hne4⟩ := Finset.mem_filter.mp hK
            rcases hdiv K hKA with h | h | h | h <;> omega
    have hR_hi : ∑ K ∈ R, Nat.card ↥K ≤ 3 * R.card := by
      calc ∑ K ∈ R, Nat.card ↥K ≤ ∑ _K ∈ R, 3 := Finset.sum_le_sum fun K hK ↦ by
            have ⟨hKA, hne6, hne4⟩ := Finset.mem_filter.mp hK
            rcases hdiv K hKA with h | h | h | h <;> omega
        _ = 3 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h43 : 43 = S6.card * 6 + (S4.card * 4 + ∑ K ∈ R, Nat.card ↥K) := by
      rw [hsum, hpart6, hs6, hpart4, hs4]
    by_cases hS4_2 : S4.card = 2
    · exfalso
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hS4_eq : A.filter (fun K : Subgroup Q ↦ Nat.card ↥K = 2 ^ 2) = S4 := rfl
      have hn2 := card_filter_sylow_quotientCentSet_eq (p := 2) (k := 2) (m := 9) hH
        (by rw [hq36]; norm_num) (by decide)
        (Finset.card_pos.mp (by rw [hS4_eq, hS4_2]; decide))
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 Q))
      have hP4 : Nat.card ↥(P : Subgroup Q) = 4 := by
        simpa using sylow_card_of_mul_not_dvd P (k := 2) (m := 9)
          (by rw [hq36]; norm_num) (by decide)
      have hPidx : (P : Subgroup Q).index = 9 := by
        have hm := (P : Subgroup Q).card_mul_index; rw [hP4, hq36] at hm; omega
      exact absurd (by rw [← hS4_2, ← hS4_eq, hn2, ← hPidx]; exact P.card_dvd_index : 2 ∣ 9)
        (by decide)
    · omega
  obtain ⟨P₀, hP₀_sing⟩ := Finset.card_eq_one.mp hS4_one
  have hP₀S4 : P₀ ∈ S4 := hP₀_sing ▸ Finset.mem_singleton_self P₀
  have hP₀_mem : P₀ ∈ quotientCentSet H :=
    (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hP₀S4).1
  have hP₀4 : Nat.card ↥P₀ = 4 := (Finset.mem_filter.mp hP₀S4).2
  have : P₀.Normal := normal_of_unique_natCard_quotientCentSet hP₀_mem fun K hK hc ↦
    Finset.mem_singleton.mp (hP₀_sing ▸ Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr hK, hc.trans hP₀4⟩)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact not_prime_dvd_of_normal_sylow_mem_quotientCentSet hCA (p := 2) (k := 2) (m := 9)
    (by rw [hq36]; norm_num) (by decide) hP₀_mem hP₀4 hH₁
    (fun h ↦ by rw [h, hP₀4] at ha6; exact absurd ha6 (by decide)) (by rw [ha6]; decide)

private lemma nine_arith_cases {q a₁ r₁ : ℕ} (hq : q = a₁ * r₁) (ha2 : 2 ≤ a₁) (hr2 : 2 ≤ r₁)
    (ha_le : a₁ ≤ 7) (hr_le : r₁ ≤ 7) (hsum_le : q + 7 ≤ 8 * a₁) (hsum_ge : a₁ + 14 ≤ q + 7)
    (hsum_ub : q + 7 ≤ a₁ + 7 * r₁) :
    q = 14 ∨ q = 21 ∨ q = 49 ∨
      (a₁ = 3 ∧ r₁ = 4) ∨ (a₁ = 3 ∧ r₁ = 5) ∨
      (a₁ = 4 ∧ r₁ = 3) ∨ (a₁ = 4 ∧ r₁ = 4) ∨ (a₁ = 4 ∧ r₁ = 5) ∨ (a₁ = 4 ∧ r₁ = 6) ∨
      (a₁ = 5 ∧ r₁ = 3) ∨ (a₁ = 5 ∧ r₁ = 4) ∨ (a₁ = 5 ∧ r₁ = 5) ∨ (a₁ = 5 ∧ r₁ = 6) ∨
      (a₁ = 6 ∧ r₁ = 3) ∨ (a₁ = 6 ∧ r₁ = 4) ∨ (a₁ = 6 ∧ r₁ = 5) ∨ (a₁ = 6 ∧ r₁ = 6) ∨
      (a₁ = 7 ∧ r₁ = 4) ∨ (a₁ = 7 ∧ r₁ = 5) ∨ (a₁ = 7 ∧ r₁ = 6) := by
  subst hq
  interval_cases a₁ <;> interval_cases r₁ <;> simp_all

end PrivateHelpers

/-! ### 2. Classification of $G / Z(G)$ for $n = 9$ and $\mathrm{Aff}_1(\mathbb{F}_7)$ -/

section SmallCountNine

/-- **9-centralizer classification**: for every group `G` (finite or infinite) with
`HasCentralizerCount G 9`, either `G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 7)` or
`Nat.card (G ⧸ Subgroup.center G) ∈ {14, 21, 49}`. -/
theorem quotient_center_of_hasCentralizerCount_nine {G : Type*} [Group G]
    (hG : HasCentralizerCount G 9) :
    Nonempty (G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 7)) ∨
      Nat.card (G ⧸ Subgroup.center G) = 14 ∨ Nat.card (G ⧸ Subgroup.center G) = 21 ∨
      Nat.card (G ⧸ Subgroup.center G) = 49 := by
  classical
  obtain ⟨H, instH, hfinH, hiso⟩ := exists_finite_isIsoclinic_of_finite_centSet hG.1
  have hH : HasCentralizerCount H 9 := hiso.hasCentralizerCount_iff.mp hG
  obtain ⟨eIso⟩ := (isIsoclinic_iff _ _).mp hiso
  have hcard_eq : Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) :=
    Nat.card_congr eIso.quotCenterEquiv.toEquiv
  have hCA : IsCAGroup H := isCAGroup_of_hasCentralizerCount_le_nine hH le_rfl
  have hnc := not_isCyclic_quotient_center_of_hasCentralizerCount hH (by decide)
  obtain ⟨H₁, hH₁, hq, ha2, hr2, ha_le, hr_le, hle_a₁, hle_r₁, hsum_le⟩ :=
    exists_max_natCard_quotientCentSet hCA hH (by decide)
  set q := Nat.card (H ⧸ Subgroup.center H)
  set a₁ := Nat.card ↥H₁
  set r₁ := q / a₁
  change q = a₁ * r₁ at hq; change 2 ≤ r₁ at hr2
  change a₁ ≤ 9 - 2 at ha_le; change r₁ ≤ 9 - 2 at hr_le
  change q + (9 - 2) ≤ (9 - 1) * a₁ at hsum_le
  let Q := H ⧸ Subgroup.center H
  let A : Finset (Subgroup Q) := (ncard_quotientCentSet_eq_sub_one hH).1.toFinset
  have hA8 : A.card = 8 := card_quotientCentSet_toFinset_nine hH
  have hH₁A : H₁ ∈ A := (Set.Finite.mem_toFinset _).mpr hH₁
  have herase7 : (A.erase H₁).card = 7 := by rw [Finset.card_erase_of_mem hH₁A, hA8]
  have hsum : q + 7 = ∑ K ∈ A, Nat.card ↥K := sum_natCard_quotientCentSet_eq hCA hH (by decide)
  have hsum_split : q + 7 = a₁ + ∑ K ∈ A.erase H₁, Nat.card ↥K := by
    rw [hsum, ← Finset.add_sum_erase A (fun K : Subgroup Q ↦ Nat.card ↥K) hH₁A]
  have hsum_ge : a₁ + 14 ≤ q + 7 := by
    have h14 : 14 ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := by
      calc 14 = ∑ _K ∈ A.erase H₁, 2 := by rw [Finset.sum_const, herase7]; decide
        _ ≤ ∑ K ∈ A.erase H₁, Nat.card ↥K := Finset.sum_le_sum fun K hK ↦
            (card_bounds_of_mem_quotientCentSet
              ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))).1
    omega
  have hsum_ub : q + 7 ≤ a₁ + 7 * r₁ := by
    have hle : ∑ K ∈ A.erase H₁, Nat.card ↥K ≤ 7 * r₁ := by
      calc ∑ K ∈ A.erase H₁, Nat.card ↥K
          ≤ ∑ _K ∈ A.erase H₁, r₁ := Finset.sum_le_sum fun K hK ↦
              hle_r₁ K ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
                (Finset.ne_of_mem_erase hK)
        _ = 7 * r₁ := by rw [Finset.sum_const, herase7, smul_eq_mul]
    omega
  have har := nine_arith_cases hq ha2 hr2 ha_le hr_le hsum_le hsum_ge hsum_ub
  rcases har with hq14 | hq21 | hq49 |
      ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ |
      ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩ |
      ⟨ha, hr⟩ | ⟨ha, hr⟩ | ⟨ha, hr⟩
  · exact Or.inr (Or.inl (hcard_eq.trans hq14))
  · exact Or.inr (Or.inr (Or.inl (hcard_eq.trans hq21)))
  · exact Or.inr (Or.inr (Or.inr (hcard_eq.trans hq49)))
  · exfalso
    have hq12 : q = 12 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A, Nat.card ↥K = 3 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hge : 2 ≤ Nat.card ↥K := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 3 := ha ▸ hle_a₁ K hK_mem
      omega
    have hs := sum_two_values_card_filter hmem
    have hc3 : (A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 3 ^ 1).card = 3 := by
      simp only [pow_one]; rw [← hsum, hq12, hA8] at hs; omega
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hn3 := card_filter_sylow_quotientCentSet_eq (p := 3) (k := 1) (m := 4) hH
      (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
      (Finset.card_pos.mp (by rw [hc3]; decide))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 Q))
    have hP3 : Nat.card ↥(P : Subgroup Q) = 3 := by
      simpa using sylow_card_of_mul_not_dvd P (k := 1) (m := 4)
        (by change q = 3 ^ 1 * 4; rw [hq12]; norm_num) (by decide)
    have hPidx : (P : Subgroup Q).index = 4 := by
      have hm := (P : Subgroup Q).card_mul_index
      change Nat.card ↥(P : Subgroup Q) * (P : Subgroup Q).index = q at hm
      rw [hP3, hq12] at hm; omega
    exact absurd (by rw [← hc3, hn3, ← hPidx]; exact P.card_dvd_index : 3 ∣ 4) (by decide)
  · exfalso
    exact hnc (isCyclic_of_natCard_eq_prime_mul_prime_not_dvd Nat.prime_three Nat.prime_five
      (by decide) (by decide) (by change q = 3 * 5; rw [hq, hr, ha]))
  · exfalso
    have hq12 : q = 12 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A.erase H₁, Nat.card ↥K = 3 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
      have hge : 2 ≤ Nat.card ↥K := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 3 := hr ▸ hle_r₁ K hK_mem (Finset.ne_of_mem_erase hK)
      omega
    have hs := sum_two_values_card_filter hmem
    have hc3 : ((A.erase H₁).filter fun K : Subgroup Q ↦ Nat.card ↥K = 3).card = 1 := by
      rw [herase7] at hs
      have : ∑ K ∈ A.erase H₁, Nat.card ↥K = 15 := by omega
      omega
    obtain ⟨H₂, hH₂_singleton⟩ := Finset.card_eq_one.mp hc3
    have hH₂_in : H₂ ∈ (A.erase H₁).filter fun K : Subgroup Q ↦ Nat.card ↥K = 3 :=
      hH₂_singleton ▸ Finset.mem_singleton_self H₂
    have hH₂e : H₂ ∈ A.erase H₁ := (Finset.mem_filter.mp hH₂_in).1
    have hH₂_mem : H₂ ∈ quotientCentSet H :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH₂e)
    have hH₂3 : Nat.card ↥H₂ = 3 := (Finset.mem_filter.mp hH₂_in).2
    have : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hc ↦ by
      by_contra hne
      have : Nat.card ↥K ≤ 3 := hr ▸ hle_r₁ K hK hne
      have : Nat.card ↥H₁ = 4 := ha
      omega
    have : H₂.Normal := normal_of_unique_natCard_quotientCentSet hH₂_mem fun K hK hc ↦ by
      have hne1 : K ≠ H₁ := fun h ↦ by
        have h1 : Nat.card ↥H₁ = 4 := ha
        rw [h, h1] at hc; exact absurd (hc.trans hH₂3) (by decide)
      exact Finset.mem_singleton.mp (hH₂_singleton ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne1, (Set.Finite.mem_toFinset _).mpr hK⟩, hc.trans hH₂3⟩)
    have hinf : H₁ ⊓ H₂ = ⊥ :=
      pairwise_inf_eq_bot_quotientCentSet hCA hH₁ hH₂_mem (Finset.ne_of_mem_erase hH₂e).symm
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨x, hxH₁⟩, hx2⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 2
      (by change 2 ∣ a₁; rw [ha]; decide)
    obtain ⟨⟨y, hyH₂⟩, hy3⟩ := exists_prime_orderOf_dvd_card' (G := H₂) 3 (by rw [hH₂3])
    have hox : orderOf x = 2 := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hx2
    have hoy : orderOf y = 3 := (Subgroup.orderOf_coe (⟨y, hyH₂⟩ : H₂)).trans hy3
    have hy1 : y ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hoy; omega
    exact not_coprime_commute_of_mem_quotientCentSet hCA hH₁ hH₂_mem
      (Finset.ne_of_mem_erase hH₂e).symm hxH₁ hyH₂ hy1
      (commute_of_normal_inf_eq_bot hinf hxH₁ hyH₂) (by rw [hox, hoy]; decide)
      fun K hK _ hdvd ↦ by
        have hle4 : Nat.card ↥K ≤ 4 := ha ▸ hle_a₁ K hK
        have hpos : 0 < Nat.card ↥K := Nat.card_pos
        have := Nat.le_of_dvd hpos hdvd
        rw [hox, hoy] at this; omega
  · exfalso
    have hq16 : q = 16 := by rw [hq, hr, ha]
    have heven : ∀ K ∈ A, 2 ∣ Nat.card ↥K := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge2 : 2 ≤ Nat.card ↥K := hb.1
      have hdvd16 : Nat.card ↥K ∣ 2 ^ 4 := by
        rw [show 2 ^ 4 = 16 by rfl, ← hq16]; exact hb.2.2
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd16
      have hk1 : 1 ≤ k := by by_contra h0; rw [show k = 0 by omega, pow_zero] at hk; omega
      rw [hk]; exact dvd_pow_self 2 (by omega)
    have h2dvd : 2 ∣ ∑ K ∈ A, Nat.card ↥K := Finset.dvd_sum heven
    rw [← hsum, hq16] at h2dvd; exact absurd h2dvd (by decide)
  · exfalso
    have hq20 : q = 20 := by rw [hq, hr, ha]
    have heven : ∀ K ∈ A, 2 ∣ Nat.card ↥K := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge2 : 2 ≤ Nat.card ↥K := hb.1
      have hle : Nat.card ↥K ≤ 4 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 20 := hq20 ▸ hb.2.2
      have hne3 : Nat.card ↥K ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
      omega
    have h2dvd : 2 ∣ ∑ K ∈ A, Nat.card ↥K := Finset.dvd_sum heven
    rw [← hsum, hq20] at h2dvd; exact absurd h2dvd (by decide)
  · exfalso
    have hq24 : q = 24 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A, Nat.card ↥K = 4 ∨ Nat.card ↥K = 3 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hge : 2 ≤ Nat.card ↥K := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 4 := ha ▸ hle_a₁ K hK_mem
      by_contra hnot
      have hrest : ∑ M ∈ A.erase K, Nat.card ↥M ≤ 7 * 4 := by
        calc ∑ M ∈ A.erase K, Nat.card ↥M
            ≤ ∑ _M ∈ A.erase K, 4 := Finset.sum_le_sum fun M hM ↦
                ha ▸ hle_a₁ M ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hM))
          _ = 7 * 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem hK, hA8]; decide
      have hsp := Finset.add_sum_erase A (fun M : Subgroup Q ↦ Nat.card ↥M) hK
      omega
    have hs := sum_two_values_card_filter hmem
    have hc4 : (A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 4).card = 7 := by
      rw [← hsum, hq24, hA8] at hs; omega
    exact not_seven_order_four_of_natCard_twenty_four hCA hq24
      (A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 4)
      (fun K hK ↦ ⟨(Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hK).1,
        (Finset.mem_filter.mp hK).2⟩) hc4
  · exfalso
    exact hnc (isCyclic_of_natCard_eq_prime_mul_prime_not_dvd Nat.prime_three Nat.prime_five
      (by decide) (by decide) (by change q = 3 * 5; rw [hq, hr, ha]))
  · exfalso
    have hq20 : q = 20 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A.erase H₁, Nat.card ↥K = 4 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge2 : 2 ≤ Nat.card ↥K := hb.1
      have hle : Nat.card ↥K ≤ 4 := hr ▸ hle_r₁ K hK_mem (Finset.ne_of_mem_erase hK)
      have hdvd : Nat.card ↥K ∣ 20 := hq20 ▸ hb.2.2
      have hne3 : Nat.card ↥K ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
      omega
    have hs := sum_two_values_card_filter hmem
    have hfilt_eq : A.filter (fun K : Subgroup Q ↦ Nat.card ↥K = 2 ^ 2) =
        (A.erase H₁).filter (fun K : Subgroup Q ↦ Nat.card ↥K = 4) := by
      ext K; simp only [Finset.mem_filter, Finset.mem_erase, show 2 ^ 2 = 4 by rfl]
      refine ⟨fun ⟨hKA, h4⟩ ↦ ⟨⟨fun h ↦ ?_, hKA⟩, h4⟩, fun ⟨⟨_, hKA⟩, h4⟩ ↦ ⟨hKA, h4⟩⟩
      have h5 : Nat.card ↥H₁ = 5 := ha
      rw [h, h5] at h4; exact absurd h4 (by decide)
    have hc4 : (A.filter fun K : Subgroup Q ↦ Nat.card ↥K = 2 ^ 2).card = 4 := by
      rw [hfilt_eq]; rw [herase7] at hs
      have : ∑ K ∈ A.erase H₁, Nat.card ↥K = 22 := by omega
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hn2 := card_filter_sylow_quotientCentSet_eq (p := 2) (k := 2) (m := 5) hH
      (by change q = 2 ^ 2 * 5; rw [hq20]; norm_num) (by decide)
      (Finset.card_pos.mp (by rw [hc4]; decide))
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 Q))
    have hP4 : Nat.card ↥(P : Subgroup Q) = 4 := by
      simpa using sylow_card_of_mul_not_dvd P (k := 2) (m := 5)
        (by change q = 2 ^ 2 * 5; rw [hq20]; norm_num) (by decide)
    have hPidx : (P : Subgroup Q).index = 5 := by
      have hm := (P : Subgroup Q).card_mul_index
      change Nat.card ↥(P : Subgroup Q) * (P : Subgroup Q).index = q at hm
      rw [hP4, hq20] at hm; omega
    exact absurd (by rw [← hc4, hn2, ← hPidx]; exact P.card_dvd_index : 4 ∣ 5) (by decide)
  · exfalso
    have hq25 : q = 25 := by rw [hq, hr, ha]
    have hall5 : ∀ K ∈ A, Nat.card ↥K = 5 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp hK
      have hb := card_bounds_of_mem_quotientCentSet hK_mem
      have hge2 : 2 ≤ Nat.card ↥K := hb.1
      have hle : Nat.card ↥K ≤ 5 := ha ▸ hle_a₁ K hK_mem
      have hdvd : Nat.card ↥K ∣ 25 := hq25 ▸ hb.2.2
      have h2 : Nat.card ↥K ≠ 2 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      have h3 : Nat.card ↥K ≠ 3 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      have h4 : Nat.card ↥K ≠ 4 := fun h ↦ by rw [h] at hdvd; exact absurd hdvd (by decide)
      omega
    have h40 : ∑ K ∈ A, Nat.card ↥K = 40 := by
      rw [Finset.sum_congr rfl fun K hK ↦ hall5 K hK, Finset.sum_const, hA8]; decide
    omega
  · exfalso
    have hq30 : Nat.card (H ⧸ Subgroup.center H) = 30 := by change q = 30; rw [hq, hr, ha]
    exact not_natCard_thirty_of_hasCentralizerCount_nine hCA hH hq30 hH₁
      (fun K hK _ ↦ ha ▸ hle_a₁ K hK) (by change a₁ ≤ 6; omega)
  · exfalso
    have hq18 : q = 18 := by rw [hq, hr, ha]
    have hmem : ∀ K ∈ A.erase H₁, Nat.card ↥K = 3 ∨ Nat.card ↥K = 2 := fun K hK ↦ by
      have hK_mem := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK)
      have hge : 2 ≤ Nat.card ↥K := (card_bounds_of_mem_quotientCentSet hK_mem).1
      have hle : Nat.card ↥K ≤ 3 := hr ▸ hle_r₁ K hK_mem (Finset.ne_of_mem_erase hK)
      omega
    have hs := sum_two_values_card_filter hmem
    have hc3_er : ((A.erase H₁).filter fun K : Subgroup Q ↦ Nat.card ↥K = 3).card = 5 := by
      rw [herase7] at hs
      have : ∑ K ∈ A.erase H₁, Nat.card ↥K = 19 := by omega
      omega
    exact not_five_order_three_of_natCard_eighteen hCA hq18
      ((A.erase H₁).filter fun K : Subgroup Q ↦ Nat.card ↥K = 3)
      (fun K hK ↦ ⟨(Set.Finite.mem_toFinset _).mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hK).1), (Finset.mem_filter.mp hK).2⟩)
      (by rw [hc3_er])
  · exfalso
    have hq24 : q = 24 := by rw [hq, hr, ha]
    have hH₁_norm : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hc ↦ by
      by_contra hne
      have : Nat.card ↥K ≤ 4 := hr ▸ hle_r₁ K hK hne
      have : Nat.card ↥H₁ = 6 := ha
      omega
    have : IsMulCommutative H₁ := isMulCommutative_of_mem_quotientCentSet hCA hH₁
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨⟨x, hxH₁⟩, hx3⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 3
      (by change 3 ∣ a₁; rw [ha]; decide)
    have hox : orderOf x = 3 := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hx3
    have hx_uniq : ∀ w ∈ H₁, w ^ 3 = 1 → w ∈ Subgroup.zpowers x := fun w hw hw3 ↦ by
      have hcard_z : Nat.card ↥(Subgroup.zpowers (⟨x, hxH₁⟩ : H₁)) = 3 := by
        rw [Nat.card_zpowers, hx3]
      have hidx : (Subgroup.zpowers (⟨x, hxH₁⟩ : H₁)).index = 2 := by
        have hm := (Subgroup.zpowers (⟨x, hxH₁⟩ : H₁)).card_mul_index
        change _ * _ = a₁ at hm; rw [hcard_z, ha] at hm; omega
      let Zx : Subgroup H₁ := Subgroup.zpowers (⟨x, hxH₁⟩ : H₁)
      have : Zx.Normal := Subgroup.normal_of_index_eq_two hidx
      let wbar : H₁ ⧸ Zx := QuotientGroup.mk ⟨w, hw⟩
      have hwbar3 : wbar ^ 3 = 1 := by
        change QuotientGroup.mk (⟨w, hw⟩ ^ 3 : H₁) = 1
        have hw3' : (⟨w, hw⟩ : H₁) ^ 3 = 1 := Subtype.ext hw3
        rw [hw3', QuotientGroup.mk_one]
      have hwbar2 : wbar ^ 2 = 1 := by
        let _ := Fintype.ofFinite (H₁ ⧸ Zx)
        have hq2 : Fintype.card (H₁ ⧸ Zx) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hidx
        simpa [hq2] using pow_card_eq_one (x := wbar)
      have hwbar1 : wbar = 1 := by
        calc wbar = wbar ^ 3 * (wbar ^ 2)⁻¹ := by group
          _ = 1 := by rw [hwbar3, hwbar2]; simp
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff _).mp hwbar1)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
    have hZx_norm : (Subgroup.zpowers x).Normal := ⟨fun u hu g ↦ by
      have huH₁ : u ∈ H₁ := (Subgroup.zpowers_le.mpr hxH₁) hu
      have hguH₁ : g * u * g⁻¹ ∈ H₁ := hH₁_norm.conj_mem u huH₁ g
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      have hu3 : (x ^ k) ^ 3 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm k (3 : ℕ), zpow_mul, zpow_natCast,
          ← hox, pow_orderOf_eq_one, one_zpow]
      have hgu3 : (g * x ^ k * g⁻¹) ^ 3 = 1 := by
        rw [conj_pow, hu3, mul_one, mul_inv_cancel]
      exact hx_uniq _ hguH₁ hgu3⟩
    have hxp : IsPGroup 3 (Subgroup.zpowers x) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hox, pow_one])
    obtain ⟨S₀, hxS₀⟩ := hxp.exists_le_sylow
    have hS₀_card : Nat.card ↥(S₀ : Subgroup Q) = 3 := by
      simpa using sylow_card_of_mul_not_dvd S₀ (k := 1) (m := 8)
        (by change q = 3 ^ 1 * 8; rw [hq24]; norm_num) (by decide)
    have hS₀_eq : Subgroup.zpowers x = (S₀ : Subgroup Q) :=
      Subgroup.eq_of_le_of_card_ge hxS₀ (by rw [hS₀_card, Nat.card_zpowers, hox])
    have : (S₀ : Subgroup Q).Normal := hS₀_eq ▸ hZx_norm
    have hS₀_le_H₁ : (S₀ : Subgroup Q) ≤ H₁ := hS₀_eq ▸ Subgroup.zpowers_le.mpr hxH₁
    have heven : ∀ K ∈ A, 2 ∣ Nat.card ↥K := fun K hK ↦ by
      by_cases hKH₁ : K = H₁
      · rw [hKH₁]; change 2 ∣ a₁; rw [ha]; decide
      · have hK_mem := (Set.Finite.mem_toFinset _).mp hK
        have hb := card_bounds_of_mem_quotientCentSet hK_mem
        have hge2 : 2 ≤ Nat.card ↥K := hb.1
        have hle4 : Nat.card ↥K ≤ 4 := hr ▸ hle_r₁ K hK_mem hKH₁
        have hne3 : Nat.card ↥K ≠ 3 := fun hK3 ↦ by
          have hKp : IsPGroup 3 K := IsPGroup.of_card (by rw [hK3, pow_one])
          obtain ⟨S, hKS⟩ := hKp.exists_le_sylow
          obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq Q S₀ S
          have hSeq : g • S₀ = S₀ := Sylow.smul_eq_of_normal
          have hK_le_H₁ : K ≤ H₁ := (hSeq ▸ hKS).trans hS₀_le_H₁
          have hbot := pairwise_inf_eq_bot_quotientCentSet hCA hK_mem hH₁ hKH₁
          have h1 : Nat.card ↥K = 1 := Subgroup.card_eq_one.mpr (inf_eq_left.mpr hK_le_H₁ ▸ hbot)
          omega
        omega
    have h2dvd : 2 ∣ ∑ K ∈ A, Nat.card ↥K := Finset.dvd_sum heven
    rw [← hsum, hq24] at h2dvd; exact absurd h2dvd (by decide)
  · exfalso
    have hq30 : Nat.card (H ⧸ Subgroup.center H) = 30 := by change q = 30; rw [hq, hr, ha]
    exact not_natCard_thirty_of_hasCentralizerCount_nine hCA hH hq30 hH₁
      (fun K hK hne ↦ hr ▸ hle_r₁ K hK hne) (by change a₁ ≤ 6; omega)
  · exfalso
    have hq36 : Nat.card (H ⧸ Subgroup.center H) = 36 := by change q = 36; rw [hq, hr, ha]
    exact not_natCard_thirty_six_of_hasCentralizerCount_nine hCA hH hq36 hH₁ ha
      (fun K hK ↦ ha ▸ hle_a₁ K hK)
  · exfalso
    have hq28 : q = 28 := by rw [hq, hr, ha]
    have hrest4 : ∀ K ∈ A.erase H₁, Nat.card ↥K = 4 :=
      forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase7]; omega)
    have : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hc ↦ by
      by_contra hne
      have hK4 : Nat.card ↥K = 4 :=
        hrest4 K (Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr hK⟩)
      have hH₁7 : Nat.card ↥H₁ = 7 := ha
      exact absurd (hK4.symm.trans (hc.trans hH₁7)) (by decide)
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have : IsCyclic H₁ := isCyclic_of_prime_card ha
    have haut : Nat.card (MulAut H₁) = 6 := by
      rw [card_mulAut_of_isCyclic (by decide) ha, Nat.card_units, Nat.card_zmod]
    obtain ⟨H₂, hH₂e⟩ := Finset.card_pos.mp (by rw [herase7]; decide : 0 < (A.erase H₁).card)
    have hH₂4 : Nat.card ↥H₂ = 4 := hrest4 H₂ hH₂e
    obtain ⟨y, hyH₂, hy1, hcent⟩ := exists_ne_one_commute_of_not_dvd_card_mulAut (N := H₁) (H := H₂)
      (by rw [haut, hH₂4]; decide)
    obtain ⟨⟨x, hxH₁⟩, hx7⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 7
      (by change 7 ∣ a₁; rw [ha])
    have hox : orderOf x = 7 := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hx7
    have hoy_dvd : orderOf y ∣ 4 := by
      rw [Subgroup.orderOf_coe (⟨y, hyH₂⟩ : H₂), ← hH₂4]; exact orderOf_dvd_natCard _
    exact not_coprime_commute_of_mem_quotientCentSet hCA hH₁
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH₂e))
      (Finset.ne_of_mem_erase hH₂e).symm hxH₁ hyH₂ hy1 (hcent x hxH₁)
      (by rw [hox]; exact Nat.Coprime.coprime_dvd_right hoy_dvd (by decide))
      fun K hK hKne hdvd ↦ by
        have hoy_pos := orderOf_pos y
        have hoy_ne1 : orderOf y ≠ 1 := fun h1 ↦ hy1 (orderOf_eq_one_iff.mp h1)
        have hK4 : Nat.card ↥K = 4 :=
          hrest4 K (Finset.mem_erase.mpr ⟨hKne, (Set.Finite.mem_toFinset _).mpr hK⟩)
        have h14 : 7 * 2 ≤ Nat.card ↥K := (Nat.mul_le_mul_left 7 (by omega)).trans
          (hox ▸ Nat.le_of_dvd Nat.card_pos hdvd)
        omega
  · exfalso
    exact hnc (isCyclic_of_natCard_eq_prime_mul_prime_not_dvd (p := 5) (q := 7) Nat.prime_five
      (by decide) (by decide) (by decide) (by change q = 5 * 7; rw [hq, hr, ha]))
  · have hq42 : q = 42 := by rw [hq, hr, ha]
    have hrest6 : ∀ K ∈ A.erase H₁, Nat.card ↥K = 6 :=
      forall_eq_of_sum_eq_card_mul (fun K hK ↦ hr ▸ hle_r₁ K
          ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hK))
          (Finset.ne_of_mem_erase hK)) (by rw [herase7]; omega)
    have : H₁.Normal := normal_of_unique_natCard_quotientCentSet hH₁ fun K hK hc ↦ by
      by_contra hne
      have hK6 : Nat.card ↥K = 6 :=
        hrest6 K (Finset.mem_erase.mpr ⟨hne, (Set.Finite.mem_toFinset _).mpr hK⟩)
      have hH₁7 : Nat.card ↥H₁ = 7 := ha
      exact absurd (hK6.symm.trans (hc.trans hH₁7)) (by decide)
    obtain ⟨H₂, hH₂e⟩ := Finset.card_pos.mp (by rw [herase7]; decide : 0 < (A.erase H₁).card)
    have hH₂_mem : H₂ ∈ quotientCentSet H :=
      (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hH₂e)
    have hH₂_ne : H₂ ≠ H₁ := Finset.ne_of_mem_erase hH₂e
    have hH₂6 : Nat.card ↥H₂ = 6 := hrest6 H₂ hH₂e
    have hinf : H₁ ⊓ H₂ = ⊥ := pairwise_inf_eq_bot_quotientCentSet hCA hH₁ hH₂_mem hH₂_ne.symm
    have hp7 : Nat.Prime 7 := by decide
    have hfaith : ∀ h ∈ H₂, (∀ n ∈ H₁, h * n * h⁻¹ = n) → h = 1 := fun h hh hcent ↦ by
      by_contra hh1
      have : Fact (Nat.Prime 7) := ⟨hp7⟩
      obtain ⟨⟨x, hxH₁⟩, hx7⟩ := exists_prime_orderOf_dvd_card' (G := H₁) 7
        (by change 7 ∣ a₁; rw [ha])
      have hox : orderOf x = 7 := (Subgroup.orderOf_coe (⟨x, hxH₁⟩ : H₁)).trans hx7
      have hcomm : Commute x h := by
        have hc := hcent x hxH₁
        calc x * h = (h * x * h⁻¹) * h := congrArg (· * h) hc.symm
          _ = h * x := by group
      have hoy_dvd : orderOf h ∣ 6 := by
        rw [Subgroup.orderOf_coe (⟨h, hh⟩ : H₂), ← hH₂6]; exact orderOf_dvd_natCard _
      have hoh_pos := orderOf_pos h
      have hoh_ne1 : orderOf h ≠ 1 := fun h1 ↦ hh1 (orderOf_eq_one_iff.mp h1)
      exact not_coprime_commute_of_mem_quotientCentSet hCA hH₁ hH₂_mem hH₂_ne.symm hxH₁ hh hh1
        hcomm (by rw [hox]; exact Nat.Coprime.coprime_dvd_right hoy_dvd (by decide))
        fun K hK hKne hdvd ↦ by
          have hK6 : Nat.card ↥K = 6 :=
            hrest6 K (Finset.mem_erase.mpr ⟨hKne, (Set.Finite.mem_toFinset _).mpr hK⟩)
          have h14 : 7 * 2 ≤ Nat.card ↥K := (Nat.mul_le_mul_left 7 (by omega)).trans
            (hox ▸ Nat.le_of_dvd Nat.card_pos hdvd)
          omega
    obtain ⟨e⟩ := nonempty_mulEquiv_affineGroup_zmod (Q := H ⧸ Subgroup.center H)
      hp7 hq42 ha hH₂6 hinf hfaith
    exact Or.inl ⟨eIso.quotCenterEquiv.trans e⟩

/-- Every group `G` (finite or infinite) with
`G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 7)` is a `9`-centralizer group. -/
theorem hasCentralizerCount_of_quotient_center_affineGroup_zmod_seven {G : Type*} [Group G]
    (e : G ⧸ Subgroup.center G ≃* TauCeti.AffineGroup (ZMod 7)) :
    HasCentralizerCount G 9 :=
  hasCentralizerCount_of_quotient_center_affineGroup_zmod_prime (by decide) (by decide) e

/-- The finite affine group `TauCeti.AffineGroup (ZMod 7)` of order `42` has exactly `9` element
centralizers. -/
theorem hasCentralizerCount_affineGroup_zmod_seven :
    HasCentralizerCount (TauCeti.AffineGroup (ZMod 7)) 9 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Nontrivial (ZMod 7)ˣ := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [Nat.card_units, Nat.card_zmod]; decide)
  have hZ : Subgroup.center (TauCeti.AffineGroup (ZMod 7)) = ⊥ :=
    TauCeti.AffineGroup.center_eq_bot_of_nontrivial_units (ZMod 7)
  exact hasCentralizerCount_of_quotient_center_affineGroup_zmod_seven
    ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot)

end SmallCountNine

end Group
