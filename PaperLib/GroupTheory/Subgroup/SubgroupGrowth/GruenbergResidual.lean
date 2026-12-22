module

public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.NilpotentPolynomial
public import Mathlib.GroupTheory.PGroup

import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.FiniteAbelian.Basic
import PaperLib.GroupTheory.SubgroupGrowth.Basic

/-!
# Gruenberg's Residual `p`-Finiteness Theorem for Finitely Generated Nilpotent Groups

For a prime `p`, a group `G` has *no `p'`-torsion* (`PaperLib.HasNoPPrimeTorsion p G`) if every
element of finite order coprime to `p` is trivial. We prove Gruenberg's theorem (1957): every
finitely generated nilpotent group with no `p'`-torsion is residually a finite `p`-group, and in
fact every nontrivial element (or finite set of nontrivial elements) avoids a characteristic
finite-index subgroup `K` whose quotient `G ⧸ K` is a finite `p`-group.

## Main declarations

- `PaperLib.HasNoPPrimeTorsion`: predicate for having no nontrivial `p'`-torsion elements.
- `PaperLib.gruenberg_exists_char_pgroup_quotient`: Gruenberg's theorem separating a single
  nontrivial element by a characteristic finite `p`-group quotient.
- `PaperLib.gruenberg_exists_char_pgroup_quotient_finset`: simultaneous separation of any finite
  set of nontrivial elements by a single characteristic finite `p`-group quotient.

## References

- K. W. Gruenberg, *Residual properties of infinite soluble groups*, Proc. London Math. Soc. (3)
  **7** (1957), 29–62, Theorem 2.1.
- D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series **361**, Cambridge
  University Press, 2009.
-/

public section

open scoped commutatorElement Pointwise

namespace PaperLib

/-- A group `G` has no `p'`-torsion if every element `x : G` satisfying `x ^ k = 1` for some
positive `k` coprime to `p` is trivial. -/
@[expose]
def HasNoPPrimeTorsion (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ x : G, ∀ k : ℕ, 0 < k → p.Coprime k → x ^ k = 1 → x = 1

theorem HasNoPPrimeTorsion.subgroup {p : ℕ} {G : Type*} [Group G]
    (hG : HasNoPPrimeTorsion p G) (H : Subgroup G) : HasNoPPrimeTorsion p H := by
  intro x k hk hcop hxk
  ext
  exact hG x.val k hk hcop (by simpa using congrArg Subtype.val hxk)

theorem hasNoPPrimeTorsion_of_torsionFree {p : ℕ} {G : Type*} [Group G]
    (htf : ∀ x : G, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1) : HasNoPPrimeTorsion p G :=
  fun x k hk _ hxk ↦ htf x k hk hxk

section Helpers

private theorem isPGroup_of_injective_hom {p : ℕ} [Fact p.Prime] {G H : Type*} [Group G] [Group H]
    [Finite H] (f : G →* H) (hf : Function.Injective f) (hH : IsPGroup p H) :
    Finite G ∧ IsPGroup p G := by
  have hfinG : Finite G := Finite.of_injective f hf
  refine ⟨hfinG, ?_⟩
  rw [IsPGroup.iff_card] at hH ⊢
  obtain ⟨n, hn⟩ := hH
  have hdvd : Nat.card G ∣ Nat.card H := by
    let e : G ≃ f.range :=
      Equiv.ofBijective (fun g ↦ ⟨f g, ⟨g, rfl⟩⟩)
        ⟨fun a b h ↦ hf (congrArg Subtype.val h),
          fun y ↦ ⟨y.property.choose, Subtype.ext y.property.choose_spec⟩⟩
    rw [Nat.card_congr e]
    exact Subgroup.card_subgroup_dvd_card f.range
  rw [hn] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
  exact ⟨k, hk⟩

private theorem isPGroup_pi {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hG : ∀ i, IsPGroup p (G i)) : IsPGroup p (∀ i, G i) := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [IsPGroup.iff_card]
  have hcard : ∀ i, ∃ n : ℕ, Nat.card (G i) = p ^ n := fun i ↦ (IsPGroup.iff_card.mp (hG i))
  choose n hn using hcard
  refine ⟨∑ i : ι, n i, ?_⟩
  rw [Nat.card_pi]
  simp_rw [hn]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Upgrading a normal finite `p`-group quotient to a characteristic finite `p`-group quotient
in a finitely generated group, via Marshall Hall's finite subgroup growth. -/
private theorem exists_characteristic_le_of_normal_pgroup {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Group.FG G] (L : Subgroup G) [L.Normal] [L.FiniteIndex]
    (hL : IsPGroup p (G ⧸ L)) :
    ∃ (K : Subgroup G) (_ : K.Characteristic), K.FiniteIndex ∧ K ≤ L ∧ IsPGroup p (G ⧸ K) := by
  have hLfin : Finite (G ⧸ L) := Subgroup.finite_quotient_of_finiteIndex
  let n : ℕ := L.index
  have hn0 : n ≠ 0 := Subgroup.index_ne_zero_of_finite
  let S : Set (Subgroup G) := {M : Subgroup G | M.Normal ∧ M.index = n}
  have hSfin : S.Finite :=
    (Group.HasFiniteSubgroupGrowth.finite_subgroupsOfIndex (G := G) hn0).subset
      fun M hM ↦ Group.mem_subgroupsOfIndex_iff.mpr hM.2
  have hLS : L ∈ S := ⟨inferInstance, rfl⟩
  let K : Subgroup G := ⨅ M ∈ S, M
  have hKleL : K ≤ L := biInf_le (fun M ↦ M) hLS
  have hKchar : K.Characteristic := by
    refine Subgroup.characteristic_iff_comap_eq.mpr fun e ↦ ?_
    have hbij : ∀ M : Subgroup G, M.comap e.toMonoidHom ∈ S ↔ M ∈ S := by
      intro M
      refine ⟨fun ⟨hMn, hMi⟩ ↦ ?_, fun ⟨hMn, hMi⟩ ↦ ?_⟩
      · have hMeq : M = (M.comap e.toMonoidHom).comap e.symm.toMonoidHom := by
          ext x; simp
        refine ⟨hMeq ▸ Subgroup.Normal.comap hMn e.symm.toMonoidHom, ?_⟩
        rw [hMeq, Subgroup.index_comap_of_surjective _ e.symm.surjective, hMi]
      · exact ⟨Subgroup.Normal.comap hMn e.toMonoidHom,
          by rw [Subgroup.index_comap_of_surjective _ e.surjective, hMi]⟩
    ext x
    simp only [K, Subgroup.mem_comap, Subgroup.mem_iInf]
    constructor
    · intro h M hM
      have hM' : M.comap e.symm.toMonoidHom ∈ S := (hbij _).mp (by
        have heq : (M.comap e.symm.toMonoidHom).comap e.toMonoidHom = M := by ext y; simp
        rwa [heq])
      have hx := h (M.comap e.symm.toMonoidHom) hM'
      simpa using hx
    · intro h M hM
      exact h (M.comap e.toMonoidHom) ((hbij M).mpr hM)
  have : K.Normal := Subgroup.normal_of_characteristic K
  have hMnorm : ∀ M : S, M.val.Normal := fun M ↦ M.property.1
  have hMfin : ∀ M : S, Finite (G ⧸ M.val) := fun M ↦ by
    have : M.val.FiniteIndex := ⟨M.property.2 ▸ hn0⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  have hMp : ∀ M : S, IsPGroup p (G ⧸ M.val) := fun M ↦ by
    have := hMfin M
    rw [IsPGroup.iff_card] at hL ⊢
    obtain ⟨a, ha⟩ := hL
    refine ⟨a, ?_⟩
    have h1 : Nat.card (G ⧸ M.val) = M.val.index := (Subgroup.index_eq_card M.val).symm
    have h2 : Nat.card (G ⧸ L) = L.index := (Subgroup.index_eq_card L).symm
    rw [h1, M.property.2]
    exact h2.symm.trans ha
  let φ : G →* ∀ M : S, G ⧸ M.val :=
    MonoidHom.pi fun M ↦ QuotientGroup.mk' M.val
  have hker : φ.ker = K := by
    ext x
    simp only [MonoidHom.mem_ker, φ, funext_iff, MonoidHom.pi_apply, Pi.one_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, K, Subgroup.mem_iInf, Subtype.forall]
  let ψ : G ⧸ K →* ∀ M : S, G ⧸ M.val :=
    QuotientGroup.lift K φ (fun x hx ↦ hker.ge hx)
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff, ← hker]
    exact hq
  have : Finite S := hSfin.to_subtype
  have hpiP : IsPGroup p (∀ M : S, G ⧸ M.val) := isPGroup_pi hMp
  obtain ⟨hfinQ, hPQ⟩ := isPGroup_of_injective_hom ψ hψinj hpiP
  have hKfi : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨K, hKchar, hKfi, hKleL, hPQ⟩

/-- A group admitting a `CentralCyclicSeries G r` is finitely generated and nilpotent. -/
private theorem fg_and_nilpotent_of_centralCyclicSeries {G : Type*} [Group G] {r : ℕ}
    (C : CentralCyclicSeries G r) : Group.FG G ∧ Group.IsNilpotent G := by
  classical
  have hfg : Group.FG G := by
    refine Group.fg_iff'.mpr ⟨(Finset.univ.image C.gen).card, Finset.univ.image C.gen, rfl, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨P, rfl⟩ := C.exists_collectedProd g
    rw [collectedProd_eq]
    refine Subgroup.list_prod_mem (Subgroup.closure (↑(Finset.univ.image C.gen) : Set G))
      fun x hx ↦ ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact Subgroup.zpow_mem (Subgroup.closure (↑(Finset.univ.image C.gen) : Set G))
      (Subgroup.subset_closure (by simp)) _
  have hnil : Group.IsNilpotent G := by
    refine ⟨⟨r, ?_⟩⟩
    have hle : ∀ j : Fin (r + 1), C.sub j ≤ Subgroup.upperCentralSeries G j.val := by
      intro ⟨j, hj⟩
      induction j with
      | zero =>
        change C.sub 0 ≤ Subgroup.upperCentralSeries G 0
        rw [C.bot_eq, Subgroup.upperCentralSeries_zero]
      | succ k ih =>
        intro x hx
        rw [Subgroup.mem_upperCentralSeries_succ_iff]
        intro y
        exact ih (by omega) (C.central ⟨k, by omega⟩ x hx y)
    rw [eq_top_iff, ← C.top_eq]
    exact hle (Fin.last r)
  exact ⟨hfg, hnil⟩

/-- Any series-central automorphism of a finite `p`-group has `p`-power order. -/
private theorem exists_pow_prime_eq_one_of_central_aut {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hHp : IsPGroup p H) {r : ℕ}
    (S : Fin (r + 1) → Subgroup H) (hS0 : S 0 = ⊥) (hSr : S (Fin.last r) = ⊤)
    (hSmono : ∀ j : Fin r, S j.castSucc ≤ S j.succ)
    (α : MulAut H) (hα : ∀ j : Fin r, ∀ x ∈ S j.succ, x⁻¹ * α x ∈ S j.castSucc) :
    ∃ e : ℕ, α ^ (p ^ e) = 1 := by
  have hstep : ∀ k : Fin (r + 1), ∃ e : ℕ, ∀ x ∈ S k, (α ^ (p ^ e)) x = x := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      refine ⟨0, fun x hx ↦ ?_⟩
      change x ∈ S 0 at hx
      rw [hS0, Subgroup.mem_bot] at hx
      subst hx
      simp
    | succ m ih =>
      obtain ⟨e, he⟩ := ih (by omega)
      have : Fintype (S ⟨m, by omega⟩) := Fintype.ofFinite _
      have hpS : IsPGroup p (S ⟨m, by omega⟩) := hHp.to_subgroup _
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hpS
      let β : MulAut H := α ^ (p ^ e)
      have hβ_fix : ∀ u ∈ S ⟨m, by omega⟩, β u = u := he
      have hβ_shift : ∀ x ∈ S ⟨m + 1, hk⟩, x⁻¹ * β x ∈ S ⟨m, by omega⟩ := by
        have hpow : ∀ n : ℕ, ∀ x ∈ S ⟨m + 1, hk⟩, x⁻¹ * (α ^ n) x ∈ S ⟨m, by omega⟩ := by
          intro n
          induction n with
          | zero => intro x _; simp
          | succ n ihn =>
            intro x hx
            have h1 : x⁻¹ * (α ^ n) x ∈ S ⟨m, by omega⟩ := ihn x hx
            have h2 : (α ^ n) x ∈ S ⟨m + 1, hk⟩ := by
              have : (α ^ n) x = x * (x⁻¹ * (α ^ n) x) := by group
              rw [this]
              exact (S ⟨m + 1, hk⟩).mul_mem hx (hSmono ⟨m, by omega⟩ h1)
            have h3 : ((α ^ n) x)⁻¹ * α ((α ^ n) x) ∈ S ⟨m, by omega⟩ := hα ⟨m, by omega⟩ _ h2
            have heq : x⁻¹ * (α ^ (n + 1)) x =
                (x⁻¹ * (α ^ n) x) * (((α ^ n) x)⁻¹ * α ((α ^ n) x)) := by
              rw [pow_succ']
              change x⁻¹ * α ((α ^ n) x) = _
              group
            rw [heq]
            exact (S ⟨m, by omega⟩).mul_mem h1 h3
        exact hpow (p ^ e)
      refine ⟨e + a, fun x hx ↦ ?_⟩
      let c : H := x⁻¹ * β x
      have hc : c ∈ S ⟨m, by omega⟩ := hβ_shift x hx
      have hβpow : ∀ n : ℕ, (β ^ n) x = x * c ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ']
          change β ((β ^ n) x) = _
          rw [ihn, map_mul, map_pow, hβ_fix c hc]
          have hbx : β x = x * c := by simp [c]
          rw [hbx, mul_assoc, ← pow_succ']
      rw [pow_add, pow_mul]
      change (β ^ (p ^ a)) x = x
      rw [hβpow (p ^ a)]
      have hc_ord : (⟨c, hc⟩ : S ⟨m, by omega⟩) ^ (p ^ a) = 1 := by
        rw [← ha, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      have hc1 : c ^ (p ^ a) = 1 := congrArg Subtype.val hc_ord
      rw [hc1, mul_one]
  obtain ⟨e, he⟩ := hstep (Fin.last r)
  refine ⟨e, ?_⟩
  ext x
  exact he x (hSr.symm ▸ Subgroup.mem_top x)

/-- In a finite nilpotent group `Q`, any nontrivial element of `p`-power order survives in some
finite `p`-group quotient of `Q`. -/
private theorem exists_pgroup_quotient_of_finite_nilpotent {p : ℕ} [Fact p.Prime] {Q : Type*}
    [Group Q] [Finite Q] [Group.IsNilpotent Q] {y : Q} (hy : y ≠ 1) {a : ℕ}
    (hyp : y ^ (p ^ a) = 1) :
    ∃ (M : Subgroup Q) (_ : M.Normal), y ∉ M ∧ IsPGroup p (Q ⧸ M) := by
  have hp_dvd : p ∣ Nat.card Q := by
    have hord_ne1 : orderOf y ≠ 1 := fun h ↦ hy (orderOf_eq_one_iff.mp h)
    have hord_dvd_pa : orderOf y ∣ p ^ a := orderOf_dvd_of_pow_eq_one hyp
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hord_dvd_pa
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [pow_zero] at hk; exact absurd hk hord_ne1
      · exact hpos
    have hp_dvd_ord : p ∣ orderOf y := by
      rw [hk]; exact dvd_pow_self p (Nat.ne_of_gt hk_pos)
    exact dvd_trans hp_dvd_ord (orderOf_dvd_natCard y)
  have hcard_ne0 : Nat.card Q ≠ 0 := Nat.card_pos.ne'
  have hp_mem : p ∈ (Nat.card Q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Fact.out, hp_dvd, hcard_ne0⟩
  let e : (∀ q : (Nat.card Q).primeFactors, ∀ P : Sylow q Q, (P : Subgroup Q)) ≃* Q :=
    Sylow.directProductOfNormal fun {q _ P} ↦ inferInstance
  let P₀ : Sylow p Q := Classical.arbitrary _
  let φ : Q →* (P₀ : Subgroup Q) :=
    (Pi.evalMonoidHom (fun P : Sylow p Q ↦ (P : Subgroup Q)) P₀).comp
      ((Pi.evalMonoidHom (fun q : (Nat.card Q).primeFactors ↦
          ∀ P : Sylow q Q, (P : Subgroup Q)) ⟨p, hp_mem⟩).comp e.symm.toMonoidHom)
  have hP0_sub : Subsingleton (Sylow p Q) :=
    (Sylow.unique_of_normal P₀ inferInstance).instSubsingleton
  have hφy : φ y ≠ 1 := by
    intro h1
    have hsymm : e.symm y = 1 := by
      ext ⟨q, hq⟩ P
      by_cases hqp : q = p
      · subst hqp
        have hPeq : P = P₀ := Subsingleton.elim P P₀
        subst hPeq
        exact congrArg Subtype.val h1
      · have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
        have hqpow : (e.symm y ⟨q, hq⟩ P) ^ (p ^ a) = 1 := by
          have := congrArg (fun z ↦ (e.symm z) ⟨q, hq⟩ P) hyp
          simpa using this
        have hP_card : ∃ b, Nat.card (P : Subgroup Q) = q ^ b := by
          have : Fact q.Prime := ⟨hq_prime⟩
          exact IsPGroup.iff_card.mp P.isPGroup
        obtain ⟨b, hb⟩ := hP_card
        have : Fintype (P : Subgroup Q) := Fintype.ofFinite _
        have hqpow2 : (e.symm y ⟨q, hq⟩ P) ^ (q ^ b) = 1 := by
          rw [← hb, Nat.card_eq_fintype_card (α := (P : Subgroup Q))]
          exact pow_card_eq_one
        have hcop2 : Nat.Coprime (q ^ b) (p ^ a) :=
          ((Nat.coprime_primes hq_prime Fact.out).mpr hqp).pow _ _
        have hord_dvd : orderOf (e.symm y ⟨q, hq⟩ P) ∣ Nat.gcd (q ^ b) (p ^ a) :=
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hqpow2) (orderOf_dvd_of_pow_eq_one hqpow)
        rw [hcop2.gcd_eq_one, Nat.dvd_one] at hord_dvd
        exact congrArg Subtype.val (orderOf_eq_one_iff.mp hord_dvd)
    exact hy (e.symm.injective (hsymm.trans (map_one e.symm).symm))
  have hker_norm : φ.ker.Normal := MonoidHom.normal_ker φ
  refine ⟨φ.ker, hker_norm, fun hmem ↦ hφy hmem, ?_⟩
  let ψ : Q ⧸ φ.ker →* (P₀ : Subgroup Q) := QuotientGroup.lift φ.ker φ (fun _ hx ↦ hx)
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    exact hq
  exact (isPGroup_of_injective_hom ψ hψinj P₀.isPGroup).2

/-- Core induction on the length `r` of a `CentralCyclicSeries G r`: any nontrivial element of a
group with a central cyclic series and no `p'`-torsion avoids a normal finite `p`-group quotient. -/
private theorem exists_normal_pgroup_of_centralCyclicSeries {p : ℕ} [Fact p.Prime] {r : ℕ} :
    ∀ {G : Type*} [Group G], CentralCyclicSeries G r →
      HasNoPPrimeTorsion p G → ∀ x : G, x ≠ 1 →
        ∃ (L : Subgroup G) (_ : L.Normal), L.FiniteIndex ∧ x ∉ L ∧ IsPGroup p (G ⧸ L) := by
  induction r with
  | zero =>
    intro G _ C _ x hx
    have hx1 : x ∈ (⊥ : Subgroup G) := C.bot_eq ▸ (Fin.last 0).eq_zero.symm ▸ C.top_eq.symm ▸
      Subgroup.mem_top x
    exact absurd (Subgroup.mem_bot.mp hx1) hx
  | succ k ih =>
    intro G _ C hG x hx
    let H' : Subgroup G := C.sub (Fin.last k).castSucc
    have : H'.Normal := C.normal (Fin.last k).castSucc
    have hH'_no : HasNoPPrimeTorsion p H' := hG.subgroup H'
    have hH'_fg_nil := fg_and_nilpotent_of_centralCyclicSeries C.truncate
    have : Group.FG H' := hH'_fg_nil.1
    have hG_fg_nil := fg_and_nilpotent_of_centralCyclicSeries C
    have : Group.IsNilpotent G := hG_fg_nil.2
    let g0 : G := C.gen (Fin.last k)
    let q0 : G ⧸ H' := QuotientGroup.mk' H' g0
    let m : ℕ := orderOf q0
    have hq0_gen : ∀ q : G ⧸ H', ∃ z : ℤ, q = q0 ^ z := by
      intro q
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨u, hu, z, rfl⟩ := C.gen_cover (Fin.last k) w (C.top_eq.symm ▸ Subgroup.mem_top w)
      refine ⟨z, ?_⟩
      change QuotientGroup.mk' H' (u * g0 ^ z) = q0 ^ z
      have hu1 : QuotientGroup.mk' H' u = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact hu
      rw [map_mul, map_zpow, hu1, one_mul]
    -- Helper: any nontrivial element y ∈ H' avoids a normal finite p-group quotient of G.
    have helper_H' : ∀ y ∈ H', y ≠ 1 →
        ∃ (L : Subgroup G) (_ : L.Normal), L.FiniteIndex ∧ y ∉ L ∧ IsPGroup p (G ⧸ L) := by
      intro y hy hy1
      have hy_sub : (⟨y, hy⟩ : H') ≠ 1 := fun h ↦ hy1 (congrArg Subtype.val h)
      obtain ⟨L0, hL0n, hL0fi, hyL0, hL0p⟩ := ih C.truncate hH'_no ⟨y, hy⟩ hy_sub
      obtain ⟨K0, hK0char, hK0fi, hK0le, hK0p⟩ :=
        exists_characteristic_le_of_normal_pgroup L0 hL0p
      have hyK0 : (⟨y, hy⟩ : H') ∉ K0 := fun h ↦ hyL0 (hK0le h)
      let K : Subgroup G := K0.map H'.subtype
      have hKleH' : K ≤ H' := fun z hz ↦ by
        obtain ⟨u, _, rfl⟩ := hz; exact u.property
      have hKnorm : K.Normal := by
        refine ⟨fun z hz w ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := hz
        let conjH : H' ≃* H' :=
          { toFun := fun v ↦ ⟨w * v.val * w⁻¹, ‹H'.Normal›.conj_mem v.val v.property w⟩
            invFun := fun v ↦ ⟨w⁻¹ * v.val * w, by
              have := ‹H'.Normal›.conj_mem v.val v.property w⁻¹
              simpa using this⟩
            left_inv := fun v ↦ by ext; group
            right_inv := fun v ↦ by ext; group
            map_mul' := fun a b ↦ by ext; simp only [Subgroup.coe_mul]; group }
        have hmem : conjH u ∈ K0 := by
          have hfix : K0.comap conjH.toMonoidHom = K0 := Subgroup.Characteristic.fixed hK0char conjH
          change u ∈ K0.comap conjH.toMonoidHom
          rw [hfix]
          exact hu
        exact ⟨conjH u, hmem, rfl⟩
      have hyK : y ∉ K := by
        rintro ⟨u, hu, hu_eq⟩
        have hueq : u = ⟨y, hy⟩ := Subtype.ext hu_eq
        exact hyK0 (hueq ▸ hu)
      let π : G →* G ⧸ K := QuotientGroup.mk' K
      let Q := G ⧸ K
      let Hbar : Subgroup Q := H'.map π
      have : Hbar.Normal := Subgroup.Normal.map ‹H'.Normal› π (QuotientGroup.mk'_surjective K)
      let φH : H' →* Hbar :=
        { toFun := fun u ↦ ⟨π u.val, ⟨u.val, u.property, rfl⟩⟩
          map_one' := by ext; simp
          map_mul' := fun a b ↦ by ext; simp }
      have hφH_ker : φH.ker = K0 := by
        ext u
        change (⟨π u.val, ⟨u.val, u.property, rfl⟩⟩ : Hbar) = 1 ↔ u ∈ K0
        rw [Subtype.ext_iff, OneMemClass.coe_one]
        change QuotientGroup.mk' K u.val = 1 ↔ u ∈ K0
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        constructor
        · rintro ⟨v, hv, hv_eq⟩
          have hveq : v = u := Subtype.ext hv_eq
          exact hveq ▸ hv
        · intro hu; exact ⟨u, hu, rfl⟩
      have hφH_surj : Function.Surjective φH := by
        rintro ⟨_, ⟨u, hu, rfl⟩⟩; exact ⟨⟨u, hu⟩, rfl⟩
      let eH : H' ⧸ K0 ≃* Hbar :=
        (QuotientGroup.quotientMulEquivOfEq hφH_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective φH hφH_surj)
      have : Finite (H' ⧸ K0) := Subgroup.finite_quotient_of_finiteIndex
      have : Finite Hbar := Finite.of_equiv _ eH.toEquiv
      have hHbarP : IsPGroup p Hbar := (isPGroup_of_injective_hom eH.symm.toMonoidHom
        eH.symm.injective hK0p).2
      have hybar_ne1 : π y ≠ 1 := by
        intro h1
        apply hyK
        rw [← QuotientGroup.eq_one_iff]
        exact h1
      have hybar_mem : π y ∈ Hbar := ⟨y, hy, rfl⟩
      by_cases hm : m = 0
      · -- Infinite cyclic quotient G ⧸ H': use unipotent conjugation order p^e on Hbar!
        let gbar : Q := π g0
        let α : MulAut Hbar :=
          { toFun := fun v ↦ ⟨gbar * v.val * gbar⁻¹, ‹Hbar.Normal›.conj_mem v.val v.property gbar⟩
            invFun := fun v ↦ ⟨gbar⁻¹ * v.val * gbar, by
              have := ‹Hbar.Normal›.conj_mem v.val v.property gbar⁻¹
              simpa using this⟩
            left_inv := fun v ↦ by ext; group
            right_inv := fun v ↦ by ext; group
            map_mul' := fun a b ↦ by ext; simp only [Subgroup.coe_mul]; group }
        let S : Fin (k + 1) → Subgroup Hbar := fun j ↦
          ((C.sub j.castSucc).map π).subgroupOf Hbar
        have hS0 : S 0 = ⊥ := by
          ext v
          simp only [S, Subgroup.mem_subgroupOf, Fin.castSucc_zero, C.bot_eq, Subgroup.map_bot,
            Subgroup.mem_bot, Subtype.ext_iff, OneMemClass.coe_one]
        have hSk : S (Fin.last k) = ⊤ := by
          ext v
          simp only [S, Subgroup.mem_subgroupOf, Subgroup.mem_top, iff_true]
          exact v.property
        have hSmono : ∀ j : Fin k, S j.castSucc ≤ S j.succ := fun j v hv ↦
          Subgroup.map_mono (C.mono j.castSucc) hv
        have hα_cent : ∀ j : Fin k, ∀ v ∈ S j.succ, v⁻¹ * α v ∈ S j.castSucc := by
          intro j v hv
          obtain ⟨w, hw, hweq⟩ := hv
          have hcomm : ⁅w⁻¹, g0⁆ ∈ C.sub j.castSucc.castSucc :=
            C.central j.castSucc w⁻¹ ((C.sub j.castSucc.succ).inv_mem hw) g0
          have hval : (v⁻¹ * α v : Hbar).val = π ⁅w⁻¹, g0⁆ := by
            have h1 : (v⁻¹ * α v : Hbar).val = v.val⁻¹ * (gbar * v.val * gbar⁻¹) := rfl
            have hweq' : π w = v.val := hweq
            rw [h1, ← hweq']
            change (π w)⁻¹ * (π g0 * π w * (π g0)⁻¹) = π (w⁻¹ * g0 * (w⁻¹)⁻¹ * g0⁻¹)
            simp only [map_mul, map_inv, inv_inv]
            group
          exact ⟨⁅w⁻¹, g0⁆, hcomm, hval.symm⟩
        obtain ⟨e, he⟩ := exists_pow_prime_eq_one_of_central_aut hHbarP S hS0 hSk hSmono α hα_cent
        let P : ℕ := p ^ e
        have hP_pos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
        have hα_pow : ∀ n : ℕ, ∀ v : Hbar, ((α ^ n) v).val = gbar ^ n * v.val * (gbar ^ n)⁻¹ := by
          intro n
          induction n with
          | zero => intro v; simp
          | succ n ihn =>
            intro v
            rw [pow_succ']
            change gbar * ((α ^ n) v).val * gbar⁻¹ = _
            rw [ihn v, pow_succ']
            group
        have hgp_comm_Hbar : ∀ h ∈ Hbar, gbar ^ P * h = h * gbar ^ P := by
          intro h hh
          have h1 := congrArg Subtype.val (MulEquiv.congr_fun he ⟨h, hh⟩)
          rw [hα_pow P ⟨h, hh⟩] at h1
          exact mul_inv_eq_iff_eq_mul.mp h1
        have hQ_cover : ∀ z : Q, ∃ h ∈ Hbar, ∃ t : ℤ, z = h * gbar ^ t := by
          intro z
          obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K z
          obtain ⟨u, hu, t, rfl⟩ := C.gen_cover (Fin.last k) w (C.top_eq.symm ▸ Subgroup.mem_top w)
          refine ⟨π u, ⟨u, hu, rfl⟩, t, ?_⟩
          change π (u * g0 ^ t) = π u * (π g0) ^ t
          rw [map_mul, map_zpow]
        have hgp_center : gbar ^ P ∈ Subgroup.center Q := by
          rw [Subgroup.mem_center_iff]
          intro z
          obtain ⟨h, hh, t, rfl⟩ := hQ_cover z
          have hc1 : h * gbar ^ P = gbar ^ P * h := (hgp_comm_Hbar h hh).symm
          have hc2 : gbar ^ t * gbar ^ P = gbar ^ P * gbar ^ t := by
            rw [← zpow_natCast, ← zpow_add, add_comm, zpow_add, zpow_natCast]
          calc h * gbar ^ t * gbar ^ P
              = h * (gbar ^ t * gbar ^ P) := by rw [mul_assoc]
            _ = h * (gbar ^ P * gbar ^ t) := by rw [hc2]
            _ = (h * gbar ^ P) * gbar ^ t := by rw [← mul_assoc]
            _ = (gbar ^ P * h) * gbar ^ t := by rw [hc1]
            _ = gbar ^ P * (h * gbar ^ t) := by rw [mul_assoc]
        let M : Subgroup Q := Subgroup.zpowers (gbar ^ P)
        have hMnorm : M.Normal := by
          refine ⟨fun z hz w ↦ ?_⟩
          obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          have hc0 : Commute w (gbar ^ P) := (Subgroup.mem_center_iff.mp hgp_center w)
          have hc : w * (gbar ^ P) ^ t = (gbar ^ P) ^ t * w := (hc0.zpow_right t).eq
          rw [hc]
          have : (gbar ^ P) ^ t * w * w⁻¹ = (gbar ^ P) ^ t := by group
          rw [this]
          exact Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩
        have hM_inf_Hbar : M ⊓ Hbar = ⊥ := by
          rw [eq_bot_iff]
          rintro z ⟨hzM, hzH⟩
          obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hzM
          obtain ⟨u, hu, hueq⟩ := hzH
          have hmem : g0 ^ ((P : ℤ) * t) ∈ H' := by
            have hq : π (g0 ^ ((P : ℤ) * t)) = π u := by
              rw [zpow_mul, zpow_natCast, map_zpow, map_pow]
              exact hueq.symm
            have hdiff : u⁻¹ * g0 ^ ((P : ℤ) * t) ∈ K :=
              QuotientGroup.eq.mp hq.symm
            have : g0 ^ ((P : ℤ) * t) = u * (u⁻¹ * g0 ^ ((P : ℤ) * t)) := by group
            rw [this]
            exact H'.mul_mem hu (hKleH' hdiff)
          have hq1 : q0 ^ ((P : ℤ) * t) = 1 := by
            change (QuotientGroup.mk' H' g0) ^ ((P : ℤ) * t) = 1
            rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact hmem
          have hdvd : (m : ℤ) ∣ (P : ℤ) * t := orderOf_dvd_iff_zpow_eq_one.mpr hq1
          rw [hm, Nat.cast_zero, zero_dvd_iff] at hdvd
          have hP_ne : (P : ℤ) ≠ 0 := by omega
          have ht0 : t = 0 := (mul_eq_zero.mp hdvd).resolve_left hP_ne
          rw [ht0, zpow_zero]
          exact Subgroup.mem_bot.mpr rfl
        have hybar_notM : π y ∉ M := fun hyM ↦
          hybar_ne1 (Subgroup.mem_bot.mp (hM_inf_Hbar ▸ ⟨hyM, hybar_mem⟩))
        -- Compute |Q ⧸ M| = |Hbar| * P by exhibiting a bijection Hbar × Fin P ≃ Q ⧸ M!
        have hcardQM : Nat.card (Q ⧸ M) = Nat.card Hbar * P := by
          let f : Hbar × Fin P → Q ⧸ M :=
            fun ⟨h, i⟩ ↦ QuotientGroup.mk' M (h.val * gbar ^ i.val)
          have hf_bij : Function.Bijective f := by
            constructor
            · rintro ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ heq
              have hmem : (h₁.val * gbar ^ i₁.val)⁻¹ * (h₂.val * gbar ^ i₂.val) ∈ M :=
                QuotientGroup.eq.mp heq
              obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
              have hH_mem : gbar ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) ∈ Hbar := by
                have h1 : (h₁.val * gbar ^ i₁.val)⁻¹ * (h₂.val * gbar ^ i₂.val) =
                    (gbar ^ i₁.val)⁻¹ * (h₁.val⁻¹ * h₂.val) * gbar ^ i₁.val *
                      gbar ^ ((i₂.val : ℤ) - (i₁.val : ℤ)) := by
                  rw [zpow_sub, zpow_natCast, zpow_natCast]; group
                rw [h1] at ht
                have hconj : (gbar ^ i₁.val)⁻¹ * (h₁.val⁻¹ * h₂.val) * gbar ^ i₁.val ∈ Hbar := by
                  have := ‹Hbar.Normal›.conj_mem _
                    (Hbar.mul_mem (Hbar.inv_mem h₁.property) h₂.property) (gbar ^ i₁.val)⁻¹
                  simpa using this
                have heq2 : gbar ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) =
                    ((gbar ^ i₁.val)⁻¹ * (h₁.val⁻¹ * h₂.val) * gbar ^ i₁.val)⁻¹ := by
                  rw [zpow_sub, zpow_mul, zpow_natCast, ht]
                  group
                rw [heq2]
                exact Hbar.inv_mem hconj
              obtain ⟨u, hu, hueq⟩ := hH_mem
              have hq1 : q0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) = 1 := by
                have hqeq : π u = π (g0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t)) := by
                  rw [map_zpow]; exact hueq
                have hdiff : u⁻¹ * g0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) ∈ K :=
                  QuotientGroup.eq.mp hqeq
                have hmem' : g0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) ∈ H' := by
                  have : g0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t) =
                      u * (u⁻¹ * g0 ^ ((i₂.val : ℤ) - (i₁.val : ℤ) - (P : ℤ) * t)) := by group
                  rw [this]; exact H'.mul_mem hu (hKleH' hdiff)
                change (QuotientGroup.mk' H' g0) ^ _ = 1
                rw [← map_zpow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact hmem'
              have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hq1
              change (m : ℤ) ∣ _ at hdvd
              rw [hm, Nat.cast_zero, zero_dvd_iff] at hdvd
              have hi_eq : i₁ = i₂ := by
                ext
                have hi1 : (i₁.val : ℤ) < (P : ℤ) := by exact_mod_cast i₁.isLt
                have hi2 : (i₂.val : ℤ) < (P : ℤ) := by exact_mod_cast i₂.isLt
                have ht0 : t = 0 := by nlinarith
                rw [ht0, mul_zero] at hdvd
                omega
              subst hi_eq
              have ht0 : t = 0 := by
                have hP_ne : (P : ℤ) ≠ 0 := by omega
                have : (P : ℤ) * t = 0 := by omega
                exact (mul_eq_zero.mp this).resolve_left hP_ne
              rw [ht0, zpow_zero] at ht
              have hh_eq : h₁ = h₂ := by
                ext
                have h1 : h₁.val⁻¹ * h₂.val = 1 := by
                  have h2 : (h₁.val * gbar ^ i₁.val)⁻¹ * (h₂.val * gbar ^ i₁.val) = 1 := ht.symm
                  calc h₁.val⁻¹ * h₂.val
                      = gbar ^ i₁.val *
                          ((h₁.val * gbar ^ i₁.val)⁻¹ * (h₂.val * gbar ^ i₁.val)) *
                          (gbar ^ i₁.val)⁻¹ := by group
                    _ = gbar ^ i₁.val * 1 * (gbar ^ i₁.val)⁻¹ := by rw [h2]
                    _ = 1 := by group
                exact inv_mul_eq_one.mp h1
              exact Prod.ext hh_eq rfl
            · intro q
              obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective M q
              obtain ⟨h, hh, t, rfl⟩ := hQ_cover z
              have hP_pos_z : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP_pos
              let r_rem : ℤ := t % (P : ℤ)
              let q_div : ℤ := t / (P : ℤ)
              have hr_nn : 0 ≤ r_rem := Int.emod_nonneg t (ne_of_gt hP_pos_z)
              have hr_lt : r_rem < (P : ℤ) := Int.emod_lt_of_pos t hP_pos_z
              refine ⟨⟨⟨h, hh⟩, ⟨r_rem.toNat, by omega⟩⟩, ?_⟩
              change QuotientGroup.mk (h * gbar ^ r_rem.toNat) = QuotientGroup.mk (h * gbar ^ t)
              rw [QuotientGroup.eq]
              have hrt : (r_rem.toNat : ℤ) = r_rem := Int.toNat_of_nonneg hr_nn
              have hdiv : t = r_rem + (P : ℤ) * q_div := (Int.emod_add_mul_ediv t (P : ℤ)).symm
              have heq : (h * gbar ^ r_rem.toNat)⁻¹ * (h * gbar ^ t) =
                  (gbar ^ P) ^ q_div := by
                rw [← zpow_natCast, hrt, hdiv, zpow_add, zpow_mul, zpow_natCast]
                group
              rw [heq]
              exact Subgroup.mem_zpowers_iff.mpr ⟨q_div, rfl⟩
          rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod,
            Nat.card_eq_fintype_card (α := Fin P), Fintype.card_fin]
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hHbarP
        have hQMp : IsPGroup p (Q ⧸ M) := IsPGroup.of_card (by rw [hcardQM, ha, ← pow_add])
        have hQMfin : Finite (Q ⧸ M) := Nat.finite_of_card_ne_zero (by
          rw [hcardQM, ha, ← pow_add]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
        let L : Subgroup G := M.comap π
        have hLnorm : L.Normal := Subgroup.Normal.comap hMnorm π
        let eL : G ⧸ L ≃* Q ⧸ M :=
          (QuotientGroup.quotientMulEquivOfEq (by
            ext w
            change w ∈ L ↔ QuotientGroup.mk' M (π w) = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            rfl)).trans
            (QuotientGroup.quotientKerEquivOfSurjective
              ((QuotientGroup.mk' M).comp π)
              ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective K)))
        have : Finite (G ⧸ L) := Finite.of_equiv _ eL.symm.toEquiv
        have hLfi : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        have hLp : IsPGroup p (G ⧸ L) :=
          (isPGroup_of_injective_hom eL.toMonoidHom eL.injective hQMp).2
        exact ⟨L, hLnorm, hLfi, hybar_notM, hLp⟩
      · -- Finite cyclic quotient G ⧸ H': Q is finite nilpotent!
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have hQH_fin : Finite (G ⧸ H') := by
          have hsurj : Function.Surjective (fun i : Fin m ↦ q0 ^ i.val) := by
            intro q
            obtain ⟨z, rfl⟩ := hq0_gen q
            have hm_z : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
            refine ⟨⟨(z % (m : ℤ)).toNat, by
              have := Int.emod_lt_of_pos z hm_z
              have := Int.emod_nonneg z (ne_of_gt hm_z)
              omega⟩, ?_⟩
            have hrem : ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ) :=
              Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hm_z))
            have hdiv := Int.emod_add_mul_ediv z (m : ℤ)
            have hqm : q0 ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact pow_orderOf_eq_one q0
            dsimp only
            rw [← zpow_natCast, hrem]
            calc q0 ^ (z % (m : ℤ))
                = q0 ^ (z % (m : ℤ)) * (q0 ^ (m : ℤ)) ^ (z / (m : ℤ)) := by simp [hqm]
              _ = q0 ^ (z % (m : ℤ) + (m : ℤ) * (z / (m : ℤ))) := by rw [← zpow_mul, ← zpow_add]
              _ = q0 ^ z := by rw [hdiv]
          exact Finite.of_surjective _ hsurj
        have hQ_fin : Finite Q := by
          have hHbar_idx : Finite (Q ⧸ Hbar) := by
            let ψ : G ⧸ H' →* Q ⧸ Hbar :=
              QuotientGroup.lift H' ((QuotientGroup.mk' Hbar).comp π) (fun w hw ↦ by
                change QuotientGroup.mk' Hbar (π w) = 1
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact ⟨w, hw, rfl⟩)
            have hψ_surj : Function.Surjective ψ := by
              intro q
              obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
              obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective K z
              exact ⟨QuotientGroup.mk w, rfl⟩
            exact Finite.of_surjective ψ hψ_surj
          exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := Hbar)).symm
        have hQ_nil : Group.IsNilpotent Q := inferInstance
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hHbarP
        have hybar_pow : (π y) ^ (p ^ a) = 1 := by
          have : Fintype Hbar := Fintype.ofFinite _
          have h1 : (⟨π y, hybar_mem⟩ : Hbar) ^ (p ^ a) = 1 := by
            rw [← ha, Nat.card_eq_fintype_card (α := Hbar)]; exact pow_card_eq_one
          exact congrArg Subtype.val h1
        obtain ⟨M, hMn, hyM, hMp⟩ :=
          exists_pgroup_quotient_of_finite_nilpotent hybar_ne1 hybar_pow
        let L : Subgroup G := M.comap π
        have hLnorm : L.Normal := Subgroup.Normal.comap hMn π
        let eL : G ⧸ L ≃* Q ⧸ M :=
          (QuotientGroup.quotientMulEquivOfEq (by
            ext w
            change w ∈ L ↔ QuotientGroup.mk' M (π w) = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            rfl)).trans
            (QuotientGroup.quotientKerEquivOfSurjective
              ((QuotientGroup.mk' M).comp π)
              ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective K)))
        have : Finite (Q ⧸ M) := inferInstance
        have : Finite (G ⧸ L) := Finite.of_equiv _ eL.symm.toEquiv
        have hLfi : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        have hLp : IsPGroup p (G ⧸ L) :=
          (isPGroup_of_injective_hom eL.toMonoidHom eL.injective hMp).2
        exact ⟨L, hLnorm, hLfi, hyM, hLp⟩
    -- Main split on whether x ∈ H'
    by_cases hxH' : x ∈ H'
    · exact helper_H' x hxH' hx
    · let xbar : G ⧸ H' := QuotientGroup.mk' H' x
      have hxbar_ne1 : xbar ≠ 1 := fun h1 ↦ hxH' (by rw [← QuotientGroup.eq_one_iff]; exact h1)
      by_cases hm : m = 0
      · obtain ⟨z, hz⟩ := hq0_gen xbar
        have hz0 : z ≠ 0 := by
          rintro rfl; rw [zpow_zero] at hz; exact hxbar_ne1 hz
        let e : ℕ := z.natAbs + 1
        let P : ℕ := p ^ e
        have hP_pos : 0 < P := pow_pos (Fact.out : p.Prime).pos e
        have hpe_gt : z.natAbs < P :=
          lt_of_lt_of_le (Nat.lt_succ_self _)
            (le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
              (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le e))
        let M : Subgroup (G ⧸ H') := Subgroup.zpowers (q0 ^ P)
        have hMnorm : M.Normal := by
          refine ⟨fun a ha b ↦ ?_⟩
          obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
          obtain ⟨s, rfl⟩ := hq0_gen b
          have hcomm : q0 ^ s * (q0 ^ P) ^ t * (q0 ^ s)⁻¹ = (q0 ^ P) ^ t := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg, ← zpow_add]
            congr 1; ring
          rw [hcomm]; exact Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩
        have hxbar_notM : xbar ∉ M := by
          intro hxM
          obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hxM
          have hq1 : q0 ^ ((P : ℤ) * t - z) = 1 := by
            rw [zpow_sub, zpow_mul, zpow_natCast, ht, hz, mul_inv_cancel]
          have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hq1
          change (m : ℤ) ∣ _ at hdvd
          rw [hm, Nat.cast_zero, zero_dvd_iff] at hdvd
          have hzeq : z = (P : ℤ) * t := by omega
          have hdvd_nat : P ∣ z.natAbs := by
            refine ⟨t.natAbs, ?_⟩
            have := congrArg Int.natAbs hzeq
            simpa [Int.natAbs_mul] using this
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz0) hdvd_nat
          omega
        have hcardM : Nat.card ((G ⧸ H') ⧸ M) = P := by
          let f : Fin P → (G ⧸ H') ⧸ M := fun i ↦ QuotientGroup.mk' M (q0 ^ i.val)
          have hf_bij : Function.Bijective f := by
            constructor
            · intro i₁ i₂ heq
              have hmem : (q0 ^ i₁.val)⁻¹ * (q0 ^ i₂.val) ∈ M := QuotientGroup.eq.mp heq
              obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
              have hq1 : q0 ^ ((P : ℤ) * t - ((i₂.val : ℤ) - (i₁.val : ℤ))) = 1 := by
                rw [zpow_sub, zpow_mul, zpow_natCast, ht, zpow_sub, zpow_natCast, zpow_natCast]
                group
              have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr hq1
              change (m : ℤ) ∣ _ at hdvd
              rw [hm, Nat.cast_zero, zero_dvd_iff] at hdvd
              ext
              have hi1 : (i₁.val : ℤ) < (P : ℤ) := by exact_mod_cast i₁.isLt
              have hi2 : (i₂.val : ℤ) < (P : ℤ) := by exact_mod_cast i₂.isLt
              have ht0 : t = 0 := by nlinarith
              rw [ht0, mul_zero] at hdvd
              omega
            · intro q
              obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective M q
              obtain ⟨t, rfl⟩ := hq0_gen w
              have hP_pos_z : (0 : ℤ) < (P : ℤ) := by exact_mod_cast hP_pos
              have hr_lt : t % (P : ℤ) < (P : ℤ) := Int.emod_lt_of_pos t hP_pos_z
              have hr_nn : 0 ≤ t % (P : ℤ) := Int.emod_nonneg t (ne_of_gt hP_pos_z)
              refine ⟨⟨(t % (P : ℤ)).toNat, by omega⟩, ?_⟩
              change QuotientGroup.mk (q0 ^ (t % (P : ℤ)).toNat) = QuotientGroup.mk (q0 ^ t)
              rw [QuotientGroup.eq]
              have hrem : ((t % (P : ℤ)).toNat : ℤ) = t % (P : ℤ) := Int.toNat_of_nonneg hr_nn
              have hdiv := Int.emod_add_mul_ediv t (P : ℤ)
              refine Subgroup.mem_zpowers_iff.mpr ⟨t / (P : ℤ), ?_⟩
              rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, hrem]
              calc q0 ^ ((P : ℤ) * (t / (P : ℤ)))
                  = q0 ^ (-(t % (P : ℤ)) + t) := by congr 1; omega
                _ = (q0 ^ (t % (P : ℤ)))⁻¹ * q0 ^ t := by rw [zpow_add, zpow_neg]
          rw [← Nat.card_congr (Equiv.ofBijective f hf_bij),
            Nat.card_eq_fintype_card (α := Fin P), Fintype.card_fin]
        have hMp : IsPGroup p ((G ⧸ H') ⧸ M) := IsPGroup.of_card hcardM
        have : Finite ((G ⧸ H') ⧸ M) := Nat.finite_of_card_ne_zero (by
          rw [hcardM]; exact hP_pos.ne')
        let L : Subgroup G := M.comap (QuotientGroup.mk' H')
        have hLnorm : L.Normal := Subgroup.Normal.comap hMnorm (QuotientGroup.mk' H')
        let eL : G ⧸ L ≃* (G ⧸ H') ⧸ M :=
          (QuotientGroup.quotientMulEquivOfEq (by
            ext w
            change w ∈ L ↔ QuotientGroup.mk' M (QuotientGroup.mk' H' w) = 1
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            rfl)).trans
            (QuotientGroup.quotientKerEquivOfSurjective
              ((QuotientGroup.mk' M).comp (QuotientGroup.mk' H'))
              ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective H')))
        have : Finite (G ⧸ L) := Finite.of_equiv _ eL.symm.toEquiv
        have hLfi : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        have hLp : IsPGroup p (G ⧸ L) :=
          (isPGroup_of_injective_hom eL.toMonoidHom eL.injective hMp).2
        exact ⟨L, hLnorm, hLfi, hxbar_notM, hLp⟩
      · -- Finite cyclic quotient G ⧸ H' of order m > 0
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        let d : ℕ := orderOf xbar
        have hd_pos : 0 < d := by
          have hxbar_fin : IsOfFinOrder xbar := by
            obtain ⟨z, hz⟩ := hq0_gen xbar
            rw [hz]
            exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, by
              rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
                pow_orderOf_eq_one, one_zpow]⟩
          exact hxbar_fin.orderOf_pos
        by_cases hpd : p ∣ d
        · -- Factor m = p ^ s * t with p ∤ t; take M = zpowers (q0 ^ (p ^ s))
          let s : ℕ := m.factorization p
          let Ps : ℕ := p ^ s
          have hPs_pos : 0 < Ps := pow_pos (Fact.out : p.Prime).pos s
          have hps_dvd : Ps ∣ m := Nat.ordProj_dvd m p
          let t : ℕ := m / Ps
          have hmt : Ps * t = m := Nat.mul_div_cancel' hps_dvd
          have hcop_pt : p.Coprime t := by
            refine (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hp_dvd_t ↦ ?_
            have hps1 : p ^ (s + 1) ∣ m := by
              rw [pow_succ, ← hmt]; exact mul_dvd_mul_left Ps hp_dvd_t
            have hle : s + 1 ≤ s :=
              (Nat.Prime.pow_dvd_iff_le_factorization Fact.out hm).mp hps1
            omega
          let M : Subgroup (G ⧸ H') := Subgroup.zpowers (q0 ^ Ps)
          have hMnorm : M.Normal := by
            refine ⟨fun a ha b ↦ ?_⟩
            obtain ⟨u, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
            obtain ⟨v, rfl⟩ := hq0_gen b
            have hcomm : q0 ^ v * (q0 ^ Ps) ^ u * (q0 ^ v)⁻¹ = (q0 ^ Ps) ^ u := by
              rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg, ← zpow_add]
              congr 1; ring
            rw [hcomm]; exact Subgroup.mem_zpowers_iff.mpr ⟨u, rfl⟩
          have hxbar_notM : xbar ∉ M := by
            intro hxM
            obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.mp hxM
            have hxt : xbar ^ t = 1 := by
              rw [← hu, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
              have heq : (Ps : ℤ) * (u * (t : ℤ)) = (m : ℤ) * u := by
                have hmtz : (Ps : ℤ) * (t : ℤ) = (m : ℤ) := by exact_mod_cast hmt
                linear_combination u * hmtz
              rw [heq, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
            have hd_dvd_t : d ∣ t := orderOf_dvd_of_pow_eq_one hxt
            have hp_dvd_t : p ∣ t := dvd_trans hpd hd_dvd_t
            exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hcop_pt hp_dvd_t
          have hcardM : Nat.card ((G ⧸ H') ⧸ M) = Ps := by
            let f : Fin Ps → (G ⧸ H') ⧸ M := fun i ↦ QuotientGroup.mk' M (q0 ^ i.val)
            have hf_bij : Function.Bijective f := by
              constructor
              · intro i₁ i₂ heq
                have hmem : (q0 ^ i₁.val)⁻¹ * (q0 ^ i₂.val) ∈ M := QuotientGroup.eq.mp heq
                obtain ⟨u, hu⟩ := Subgroup.mem_zpowers_iff.mp hmem
                have hq1 : q0 ^ ((Ps : ℤ) * u - ((i₂.val : ℤ) - (i₁.val : ℤ))) = 1 := by
                  rw [zpow_sub, zpow_mul, zpow_natCast, hu, zpow_sub, zpow_natCast, zpow_natCast]
                  group
                have hdvd : (m : ℤ) ∣ (Ps : ℤ) * u - ((i₂.val : ℤ) - (i₁.val : ℤ)) :=
                  orderOf_dvd_iff_zpow_eq_one.mpr hq1
                have hps_dvd_diff : (Ps : ℤ) ∣ (i₂.val : ℤ) - (i₁.val : ℤ) := by
                  have hps_m : (Ps : ℤ) ∣ (m : ℤ) := by exact_mod_cast hps_dvd
                  have h1 : (Ps : ℤ) ∣ (Ps : ℤ) * u - ((i₂.val : ℤ) - (i₁.val : ℤ)) :=
                    dvd_trans hps_m hdvd
                  have h2 : (Ps : ℤ) ∣ (Ps : ℤ) * u := dvd_mul_right _ _
                  have h3 := dvd_sub h2 h1
                  simpa using h3
                obtain ⟨v, hv⟩ := hps_dvd_diff
                ext
                have hi1 : (i₁.val : ℤ) < (Ps : ℤ) := by exact_mod_cast i₁.isLt
                have hi2 : (i₂.val : ℤ) < (Ps : ℤ) := by exact_mod_cast i₂.isLt
                have hv0 : v = 0 := by nlinarith
                rw [hv0, mul_zero] at hv
                omega
              · intro q
                obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective M q
                obtain ⟨u, rfl⟩ := hq0_gen w
                have hPs_pos_z : (0 : ℤ) < (Ps : ℤ) := by exact_mod_cast hPs_pos
                have hr_lt : u % (Ps : ℤ) < (Ps : ℤ) := Int.emod_lt_of_pos u hPs_pos_z
                have hr_nn : 0 ≤ u % (Ps : ℤ) := Int.emod_nonneg u (ne_of_gt hPs_pos_z)
                refine ⟨⟨(u % (Ps : ℤ)).toNat, by omega⟩, ?_⟩
                change QuotientGroup.mk (q0 ^ (u % (Ps : ℤ)).toNat) = QuotientGroup.mk (q0 ^ u)
                rw [QuotientGroup.eq]
                have hrem : ((u % (Ps : ℤ)).toNat : ℤ) = u % (Ps : ℤ) := Int.toNat_of_nonneg hr_nn
                have hdiv := Int.emod_add_mul_ediv u (Ps : ℤ)
                refine Subgroup.mem_zpowers_iff.mpr ⟨u / (Ps : ℤ), ?_⟩
                rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, hrem]
                calc q0 ^ ((Ps : ℤ) * (u / (Ps : ℤ)))
                    = q0 ^ (-(u % (Ps : ℤ)) + u) := by congr 1; omega
                  _ = (q0 ^ (u % (Ps : ℤ)))⁻¹ * q0 ^ u := by rw [zpow_add, zpow_neg]
            rw [← Nat.card_congr (Equiv.ofBijective f hf_bij),
              Nat.card_eq_fintype_card (α := Fin Ps), Fintype.card_fin]
          have hMp : IsPGroup p ((G ⧸ H') ⧸ M) := IsPGroup.of_card hcardM
          have : Finite ((G ⧸ H') ⧸ M) := Nat.finite_of_card_ne_zero (by
            rw [hcardM]; exact hPs_pos.ne')
          let L : Subgroup G := M.comap (QuotientGroup.mk' H')
          have hLnorm : L.Normal := Subgroup.Normal.comap hMnorm (QuotientGroup.mk' H')
          let eL : G ⧸ L ≃* (G ⧸ H') ⧸ M :=
            (QuotientGroup.quotientMulEquivOfEq (by
              ext w
              change w ∈ L ↔ QuotientGroup.mk' M (QuotientGroup.mk' H' w) = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              rfl)).trans
              (QuotientGroup.quotientKerEquivOfSurjective
                ((QuotientGroup.mk' M).comp (QuotientGroup.mk' H'))
                ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective H')))
          have : Finite (G ⧸ L) := Finite.of_equiv _ eL.symm.toEquiv
          have hLfi : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
          have hLp : IsPGroup p (G ⧸ L) :=
            (isPGroup_of_injective_hom eL.toMonoidHom eL.injective hMp).2
          exact ⟨L, hLnorm, hLfi, hxbar_notM, hLp⟩
        · -- p ∤ d, so p.Coprime d, x ^ d ∈ H', and x ^ d ≠ 1 by HasNoPPrimeTorsion!
          have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpd
          have hxd_mem : x ^ d ∈ H' := by
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
            exact pow_orderOf_eq_one xbar
          have hxd_ne1 : x ^ d ≠ 1 := fun h1 ↦ hx (hG x d hd_pos hcop h1)
          obtain ⟨L, hLn, hLfi, hxdL, hLp⟩ := helper_H' (x ^ d) hxd_mem hxd_ne1
          exact ⟨L, hLn, hLfi, fun hxL ↦ hxdL (L.pow_mem hxL d), hLp⟩

end Helpers

/-- **Gruenberg's Residual `p`-Finiteness Theorem** (Gruenberg 1957, Theorem 2.1):
Every nontrivial element `x ≠ 1` of a finitely generated nilpotent group `G` with no `p'`-torsion
lies outside a characteristic finite-index subgroup `K` whose quotient `G ⧸ K` is a finite
`p`-group. -/
theorem gruenberg_exists_char_pgroup_quotient {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Group.FG G] [Group.IsNilpotent G] (hG : HasNoPPrimeTorsion p G) {x : G} (hx : x ≠ 1) :
    ∃ (K : Subgroup G) (_ : K.Characteristic), K.FiniteIndex ∧ x ∉ K ∧ IsPGroup p (G ⧸ K) := by
  obtain ⟨r, C, _, _⟩ := exists_centralCyclicSeries_through (H := G) ⊥
  obtain ⟨L, hLn, hLfi, hxL, hLp⟩ := exists_normal_pgroup_of_centralCyclicSeries C hG x hx
  obtain ⟨K, hKchar, hKfi, hKle, hKp⟩ := exists_characteristic_le_of_normal_pgroup L hLp
  exact ⟨K, hKchar, hKfi, fun hxK ↦ hxL (hKle hxK), hKp⟩

/-- Simultaneous Gruenberg separation for any finite set `S` of nontrivial elements of a finitely
generated nilpotent group `G` with no `p'`-torsion. -/
theorem gruenberg_exists_char_pgroup_quotient_finset {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Group.FG G] [Group.IsNilpotent G] (hG : HasNoPPrimeTorsion p G) (S : Finset G)
    (hS : ∀ x ∈ S, x ≠ 1) :
    ∃ (K : Subgroup G) (_ : K.Characteristic), K.FiniteIndex ∧ (∀ x ∈ S, x ∉ K) ∧
      IsPGroup p (G ⧸ K) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊤, inferInstance, inferInstance, by simp, ?_⟩
    exact IsPGroup.of_card (n := 0) (by simp)
  | insert a s ha ih =>
    obtain ⟨K₁, hK₁c, hK₁fi, hK₁s, hK₁p⟩ := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    obtain ⟨K₂, hK₂c, hK₂fi, hK₂a, hK₂p⟩ :=
      gruenberg_exists_char_pgroup_quotient hG (hS a (Finset.mem_insert_self a s))
    have : Finite (G ⧸ K₁) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (G ⧸ K₂) := Subgroup.finite_quotient_of_finiteIndex
    let K : Subgroup G := K₁ ⊓ K₂
    have hKchar : K.Characteristic := Subgroup.characteristic_iff_comap_eq.mpr fun e ↦ by
      simp only [K, Subgroup.comap_inf, Subgroup.Characteristic.fixed hK₁c,
        Subgroup.Characteristic.fixed hK₂c]
    have : K.Normal := Subgroup.normal_of_characteristic K
    let φ : G →* (G ⧸ K₁) × (G ⧸ K₂) :=
      MonoidHom.prod (QuotientGroup.mk' K₁) (QuotientGroup.mk' K₂)
    have hker : φ.ker = K := by
      ext x; simp [φ, K, MonoidHom.mem_ker]
    let ψ : G ⧸ K →* (G ⧸ K₁) × (G ⧸ K₂) := QuotientGroup.lift K φ (fun _ hx ↦ hker.ge hx)
    have hψinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [QuotientGroup.eq_one_iff, ← hker]
      exact hq
    have hprodP : IsPGroup p ((G ⧸ K₁) × (G ⧸ K₂)) := by
      obtain ⟨n₁, hn₁⟩ := IsPGroup.iff_card.mp hK₁p
      obtain ⟨n₂, hn₂⟩ := IsPGroup.iff_card.mp hK₂p
      exact IsPGroup.of_card (n := n₁ + n₂) (by rw [Nat.card_prod, hn₁, hn₂, pow_add])
    obtain ⟨hfinQ, hKp⟩ := isPGroup_of_injective_hom ψ hψinj hprodP
    have hKfi : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨K, hKchar, hKfi, ?_, hKp⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact fun hxK ↦ hK₂a hxK.2
    · exact fun hxK ↦ hK₁s x hxs hxK.1

end PaperLib
