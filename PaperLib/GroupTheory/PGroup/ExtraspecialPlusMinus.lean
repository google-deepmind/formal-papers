module

public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.PGroup.ExtraspecialStructure

import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

/-!
# Canonical Odd-Prime Extraspecial Families $p_+^{1+2n}$ and $p_-^{1+2n}$

This module realizes the canonical odd-prime extraspecial $p$-group family
`Group.ExtraspecialPlus p n` (order $p^{2n+3}$, exponent $p$) on the canonical symplectic cocycle
model `_root_.ExtraspecialPlus p (n + 1)` from
`PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models`,
and constructs the companion minus-type family `Group.ExtraspecialMinus p n` (order $p^{2n+3}$,
exponent $p^2$) from `ModularMaximalCyclicGroup p 0` and central products with
`Group.ExtraspecialPlus p k`, together with the explicit splitting
$\Omega_1(p_-^{1+2(k+2)}) \simeq_* C_p \times p_+^{1+2(k+1)}$.

## Main declarations

* `Group.ExtraspecialPlus`, `Group.ExtraspecialPlus.isExtraspecialPGroup`,
  `Group.ExtraspecialPlus.natCard`, `Group.ExtraspecialPlus.pow_prime_eq_one`,
  `Group.ExtraspecialPlus.exponent`: canonical extraspecial $p$-group family of order $p^{2n+3}$
  and exponent $p$ ($p$ odd), realized on `_root_.ExtraspecialPlus p (n + 1)`.
* `Group.ExtraspecialMinus`, `Group.ExtraspecialMinus.isExtraspecialPGroup`,
  `Group.ExtraspecialMinus.natCard`, `Group.ExtraspecialMinus.exponent`,
  `Group.ExtraspecialMinus.nonempty_top_ohm_one_mulEquiv_prod`: canonical extraspecial $p$-group
  family of order $p^{2n+3}$ and exponent $p^2$ ($p$ odd), with explicit $\Omega_1$-splitting.
-/

public section

namespace Group

private lemma bijective_of_injective_of_card_eq {A B : Type*} [Group A] [Group B] [Finite B]
    (ψ : A →* B) (hinj : Function.Injective ψ) (hcard : Nat.card A = Nat.card B) :
    Function.Bijective ψ := by
  refine ⟨hinj, MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq ψ.range ?_)⟩
  have hr : Nat.card ↥ψ.range = Nat.card ↥(Set.range ψ) := rfl
  rw [hr, Nat.card_congr (Equiv.ofInjective ψ hinj).symm, hcard]

private noncomputable def centerIsoOfIsExtraspecial {p : ℕ} [Fact p.Prime]
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup p G₁) (hG₂ : IsExtraspecialPGroup p G₂) :
    ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  let _ := hG₁.finite_center
  let _ := hG₂.finite_center
  have h1 := (isExtraspecialPGroup_iff.mp hG₁).2.2.2
  have h2 := (isExtraspecialPGroup_iff.mp hG₂).2.2.2
  have hp : p.Prime := Fact.out
  have _ : Nontrivial ↥(Subgroup.center G₁) :=
    Finite.one_lt_card_iff_nontrivial.mp (h1.symm ▸ hp.one_lt)
  have _ : Nontrivial ↥(Subgroup.center G₂) :=
    Finite.one_lt_card_iff_nontrivial.mp (h2.symm ▸ hp.one_lt)
  let g₁ := Classical.choose (exists_ne (1 : Subgroup.center G₁))
  let hg₁ : g₁ ≠ 1 := Classical.choose_spec (exists_ne (1 : Subgroup.center G₁))
  let g₂ := Classical.choose (exists_ne (1 : Subgroup.center G₂))
  let hg₂ : g₂ ≠ 1 := Classical.choose_spec (exists_ne (1 : Subgroup.center G₂))
  have hord₁ : orderOf g₁ = p :=
    orderOf_eq_prime (by rw [← h1]; exact pow_card_eq_one') hg₁
  have hord₂ : orderOf g₂ = p :=
    orderOf_eq_prime (by rw [← h2]; exact pow_card_eq_one') hg₂
  have hgen₁ : ∀ x : ↥(Subgroup.center G₁), x ∈ Subgroup.zpowers g₁ := fun x ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers g₁)
      (by rw [Nat.card_zpowers, hord₁, h1])).symm ▸ Subgroup.mem_top x
  have hgen₂ : ∀ x : ↥(Subgroup.center G₂), x ∈ Subgroup.zpowers g₂ := fun x ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers g₂)
      (by rw [Nat.card_zpowers, hord₂, h2])).symm ▸ Subgroup.mem_top x
  (zmodMulEquivOfGenerator hgen₁ h1).symm.trans (zmodMulEquivOfGenerator hgen₂ h2)

private lemma isExtraspecialPGroup_modularMaximalCyclicGroup_zero {p : ℕ} [Fact p.Prime] :
    IsExtraspecialPGroup p (ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  rw [isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    (ModularMaximalCyclicGroup.nat_card p 0)]
  exact ModularMaximalCyclicGroup.not_isMulCommutative hp 0

/-- Auxiliary package for constructing `Group.ExtraspecialMinus`. -/
private structure ExtraspecialCell (p : ℕ) where
  carrier : Type
  group : Group carrier
  finite : Finite carrier
  isExtraspecial : @IsExtraspecialPGroup p carrier group

/-- Canonical odd-prime extraspecial $p$-group $p_+^{1+2(n+1)}$ of order $p^{2n+3}$ and exponent
$p$, realized on the canonical symplectic cocycle model `_root_.ExtraspecialPlus p (n + 1)`. -/
@[expose]
def ExtraspecialPlus (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  Function.const (Fact p.Prime) (_root_.ExtraspecialPlus p (n + 1)) inferInstance

namespace ExtraspecialPlus

variable {p : ℕ} [Fact p.Prime]

/-- Canonical `Group` instance on `Group.ExtraspecialPlus p n`. -/
instance instGroup (n : ℕ) : Group (ExtraspecialPlus p n) :=
  inferInstanceAs (Group (_root_.ExtraspecialPlus p (n + 1)))

/-- Canonical `Finite` instance on `Group.ExtraspecialPlus p n`. -/
instance instFinite (n : ℕ) : Finite (ExtraspecialPlus p n) :=
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  inferInstanceAs (Finite (_root_.ExtraspecialPlus p (n + 1)))

/-- For every prime $p$ and $n \in \mathbb{N}$, `Group.ExtraspecialPlus p n` is an extraspecial
$p$-group. -/
theorem isExtraspecialPGroup (n : ℕ) : IsExtraspecialPGroup p (ExtraspecialPlus p n) :=
  _root_.ExtraspecialPlus.isExtraspecialPGroup (Nat.le_add_left 1 n)

/-- `Group.ExtraspecialPlus p n` has order $p^{2n+3}$. -/
theorem natCard (n : ℕ) : Nat.card (ExtraspecialPlus p n) = p ^ (2 * n + 3) := by
  rw [show Nat.card (ExtraspecialPlus p n) = Nat.card (_root_.ExtraspecialPlus p (n + 1)) from rfl,
    _root_.ExtraspecialPlus.natCard_eq]
  congr 1

/-- Every element of `Group.ExtraspecialPlus p n` for an odd prime $p$ satisfies $x^p = 1$. -/
theorem pow_prime_eq_one (hp2 : p ≠ 2) (n : ℕ) (x : ExtraspecialPlus p n) : x ^ p = 1 := by
  have hp : p.Prime := Fact.out
  exact _root_.ExtraspecialPlus.pow_prime_eq_one_of_odd hp (lt_of_le_of_ne hp.two_le hp2.symm) x

/-- For an odd prime $p$ and every $n \in \mathbb{N}$, `Group.ExtraspecialPlus p n` has exponent
$p$. -/
theorem exponent (hp2 : p ≠ 2) (n : ℕ) : Monoid.exponent (ExtraspecialPlus p n) = p := by
  have hp : p.Prime := Fact.out
  exact (hp.eq_one_or_self_of_dvd _
    (Monoid.exponent_dvd_of_forall_pow_eq_one (pow_prime_eq_one hp2 n))).resolve_left fun h1 ↦
      (isExtraspecialPGroup n).not_isMulCommutative ⟨⟨fun a b ↦ by
        rw [show a = 1 by rw [← pow_one a, ← h1, Monoid.pow_exponent_eq_one],
          show b = 1 by rw [← pow_one b, ← h1, Monoid.pow_exponent_eq_one]]⟩⟩

end ExtraspecialPlus

private noncomputable def extraspecialMinusAux (p : ℕ) [Fact p.Prime] : ℕ → ExtraspecialCell p
  | 0 => ⟨ModularMaximalCyclicGroup p 0, inferInstance, ModularMaximalCyclicGroup.finite Fact.out 0,
      isExtraspecialPGroup_modularMaximalCyclicGroup_zero⟩
  | k + 1 =>
      let _ : Finite (ModularMaximalCyclicGroup p 0) :=
        ModularMaximalCyclicGroup.finite (Fact.out : p.Prime) 0
      let θ := centerIsoOfIsExtraspecial
        (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p))
        (ExtraspecialPlus.isExtraspecialPGroup (p := p) k)
      ⟨Group.CentralProduct (le_refl _) (le_refl _) θ, inferInstance, inferInstance,
        Group.CentralProduct.isExtraspecialPGroup
          (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p))
          (ExtraspecialPlus.isExtraspecialPGroup (p := p) k) θ⟩

/-- Canonical odd-prime extraspecial $p$-group $p_-^{1+2(n+1)}$ of order $p^{2n+3}$ and exponent
$p^2$: `ModularMaximalCyclicGroup p 0` at $n = 0$, and the central product
$\mathrm{Mod}_{p, 0} \circ p_+^{1+2(k+1)}$ at $n = k + 1$. -/
def ExtraspecialMinus (p : ℕ) [Fact p.Prime] (n : ℕ) : Type :=
  (extraspecialMinusAux p n).carrier

namespace ExtraspecialMinus

variable {p : ℕ} [Fact p.Prime]

private def equivCell (n : ℕ) : ExtraspecialMinus p n ≃ (extraspecialMinusAux p n).carrier :=
  Equiv.refl _

/-- Canonical `Group` instance on `Group.ExtraspecialMinus p n`. -/
@[no_expose]
noncomputable instance instGroup (n : ℕ) : Group (ExtraspecialMinus p n) :=
  (extraspecialMinusAux p n).group

private noncomputable def mulEquivCell (n : ℕ) :
    let _ := (extraspecialMinusAux p n).group
    ExtraspecialMinus p n ≃* (extraspecialMinusAux p n).carrier :=
  let _ := (extraspecialMinusAux p n).group
  { toEquiv := equivCell n, map_mul' := fun _ _ ↦ rfl }

/-- Canonical `Finite` instance on `Group.ExtraspecialMinus p n`. -/
instance instFinite (n : ℕ) : Finite (ExtraspecialMinus p n) :=
  let _ := (extraspecialMinusAux p n).finite; Finite.of_equiv _ (equivCell n).symm

/-- For every prime $p$ and $n \in \mathbb{N}$, `Group.ExtraspecialMinus p n` is an extraspecial
$p$-group. -/
theorem isExtraspecialPGroup (n : ℕ) : IsExtraspecialPGroup p (ExtraspecialMinus p n) :=
  let _ := (extraspecialMinusAux p n).group
  (extraspecialMinusAux p n).isExtraspecial.of_mulEquiv (mulEquivCell n).symm

/-- `Group.ExtraspecialMinus p n` has order $p^{2n+3}$. -/
theorem natCard : ∀ n : ℕ, Nat.card (ExtraspecialMinus p n) = p ^ (2 * n + 3)
  | 0 => by
      rw [Nat.card_congr (equivCell 0)]
      change Nat.card (ModularMaximalCyclicGroup p 0) = p ^ 3
      rw [ModularMaximalCyclicGroup.nat_card]
  | k + 1 => by
      rw [Nat.card_congr (equivCell (k + 1))]
      have hp : p.Prime := Fact.out
      let θ := centerIsoOfIsExtraspecial
        (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p))
        (ExtraspecialPlus.isExtraspecialPGroup (p := p) k)
      have hmul := Group.CentralProduct.natCard_mul_prime_of_isExtraspecialPGroup
        (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p)) θ
      rw [ModularMaximalCyclicGroup.nat_card p 0, ExtraspecialPlus.natCard k] at hmul
      change Nat.card (Group.CentralProduct (le_refl _) (le_refl _) θ) = p ^ (2 * (k + 1) + 3)
      have hpow : p ^ 3 * p ^ (2 * k + 3) = p ^ (2 * (k + 1) + 3) * p := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      exact Nat.mul_right_cancel hp.pos (hmul.trans hpow)

private lemma modular_a_pow_prime_ne_one (hp2 : p ≠ 2) :
    (SplitMetacyclicGroup.a (p ^ 2) p (ModularMaximalCyclicGroup.scaleUnit p 0)
      (ModularMaximalCyclicGroup.scaleUnit_pow p 0)) ^ p ≠ 1 := by
  have hp : p.Prime := Fact.out
  intro h1
  rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2)] at h1
  have hl := congrArg (fun g : ModularMaximalCyclicGroup p 0 ↦ Multiplicative.toAdd g.left) h1
  simp only [SplitMetacyclicGroup.left_a, SemidirectProduct.left_inl, SemidirectProduct.one_left,
    toAdd_ofAdd, toAdd_one, mul_one] at hl
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hl)
  nlinarith [hp.two_le]

/-- For an odd prime $p$ and every $n \in \mathbb{N}$, `Group.ExtraspecialMinus p n` has exponent
$p^2$. -/
theorem exponent (hp2 : p ≠ 2) : ∀ n : ℕ, Monoid.exponent (ExtraspecialMinus p n) = p ^ 2
  | 0 => by
      rcases (isExtraspecialPGroup 0).exponent_eq_prime_or_sq_of_odd hp2 with ⟨hp1, _⟩ | ⟨hsq, _⟩
      · exfalso
        let e0 : ExtraspecialMinus p 0 ≃* ModularMaximalCyclicGroup p 0 := mulEquivCell 0
        have hpow : (e0.symm (SplitMetacyclicGroup.a (p ^ 2) p
            (ModularMaximalCyclicGroup.scaleUnit p 0)
            (ModularMaximalCyclicGroup.scaleUnit_pow p 0))) ^ p = 1 :=
          Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (dvd_of_eq hp1) _
        rw [← map_pow] at hpow
        exact modular_a_pow_prime_ne_one hp2 (e0.symm.injective (hpow.trans (map_one e0.symm).symm))
      · exact hsq
  | k + 1 => by
      let θ := centerIsoOfIsExtraspecial
        (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p))
        (ExtraspecialPlus.isExtraspecialPGroup (p := p) k)
      let e1 : ExtraspecialMinus p (k + 1) ≃*
          Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
            (le_refl (Subgroup.center (ExtraspecialPlus p k))) θ :=
        mulEquivCell (k + 1)
      let ι₁ : ModularMaximalCyclicGroup p 0 →* ExtraspecialMinus p (k + 1) :=
        e1.symm.toMonoidHom.comp
          (Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
            (le_refl (Subgroup.center (ExtraspecialPlus p k))) θ)
      rcases (isExtraspecialPGroup (k + 1)).exponent_eq_prime_or_sq_of_odd hp2 with
        ⟨hp1, _⟩ | ⟨hsq, _⟩
      · exfalso
        have hpow : (ι₁ (SplitMetacyclicGroup.a (p ^ 2) p (ModularMaximalCyclicGroup.scaleUnit p 0)
            (ModularMaximalCyclicGroup.scaleUnit_pow p 0))) ^ p = 1 :=
          Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (dvd_of_eq hp1) _
        rw [← map_pow] at hpow
        exact modular_a_pow_prime_ne_one hp2
          ((e1.symm.injective.comp (Group.CentralProduct.inl_injective _ _ θ))
            (hpow.trans (map_one ι₁).symm))
      · exact hsq

/-- **Explicit splitting of $\Omega_1(p_-^{1+2(k+2)})$**: for an odd prime $p$ and every
$k \in \mathbb{N}$,
$\Omega_1(\mathrm{ExtraspecialMinus}\ p\ (k + 1)) \simeq_* (\mathbb{Z}/p\mathbb{Z}) \times
\mathrm{ExtraspecialPlus}\ p\ k$. -/
theorem nonempty_top_ohm_one_mulEquiv_prod (hp2 : p ≠ 2) (k : ℕ) :
    Nonempty (((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) ≃*
      Multiplicative (ZMod p) × ExtraspecialPlus p k) := by
  have hp : p.Prime := Fact.out
  let θ := centerIsoOfIsExtraspecial
    (isExtraspecialPGroup_modularMaximalCyclicGroup_zero (p := p))
    (ExtraspecialPlus.isExtraspecialPGroup (p := p) k)
  let e1 : ExtraspecialMinus p (k + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ExtraspecialPlus p k))) θ :=
    mulEquivCell (k + 1)
  let ι₁₀ := Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ExtraspecialPlus p k))) θ
  let ι₂₀ := Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (le_refl (Subgroup.center (ExtraspecialPlus p k))) θ
  let ι₁ : ModularMaximalCyclicGroup p 0 →* ExtraspecialMinus p (k + 1) :=
    e1.symm.toMonoidHom.comp ι₁₀
  let ι₂ : ExtraspecialPlus p k →* ExtraspecialMinus p (k + 1) := e1.symm.toMonoidHom.comp ι₂₀
  let s : ModularMaximalCyclicGroup p 0 :=
    SplitMetacyclicGroup.s (p ^ 2) p (ModularMaximalCyclicGroup.scaleUnit p 0)
      (ModularMaximalCyclicGroup.scaleUnit_pow p 0)
  have hs_pow : s ^ p = 1 := by
    rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2)]; simp [s]
  have hs_notZ : s ∉ Subgroup.center (ModularMaximalCyclicGroup p 0) := by
    rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0,
      SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    rintro ⟨i, hi⟩
    have hr := congrArg SemidirectProduct.right hi
    simp only [SplitMetacyclicGroup.right_s, SemidirectProduct.right_inl, s] at hr
    exact one_ne_zero (Multiplicative.ofAdd.injective hr)
  let d : ExtraspecialMinus p (k + 1) := ι₁ s
  have hd_pow : d ^ p = 1 := by change (ι₁ s) ^ p = 1; rw [← map_pow, hs_pow, map_one]
  have hd_mem : d ∈ (⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1 :=
    ((isExtraspecialPGroup (k + 1)).mem_top_ohm_one_iff_of_odd hp2).mpr hd_pow
  have hι₂_mem : ∀ y : ExtraspecialPlus p k,
      ι₂ y ∈ (⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1 := fun y ↦
    ((isExtraspecialPGroup (k + 1)).mem_top_ohm_one_iff_of_odd hp2).mpr
      (by rw [← map_pow, ExtraspecialPlus.pow_prime_eq_one hp2 k y, map_one])
  have hι₁_inj : Function.Injective ι₁ :=
    e1.symm.injective.comp (Group.CentralProduct.inl_injective _ _ θ)
  have hι₂_inj : Function.Injective ι₂ :=
    e1.symm.injective.comp (Group.CentralProduct.inr_injective _ _ θ)
  have hd_ord : orderOf d = p :=
    orderOf_eq_prime hd_pow fun h ↦ hs_notZ (hι₁_inj (h.trans (map_one ι₁).symm) ▸ one_mem _)
  let D : Subgroup ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) :=
    Subgroup.zpowers (⟨d, hd_mem⟩ : ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1))
  let eC : Multiplicative (ZMod p) ≃* ↥D :=
    zmodMulEquivOfGenerator (g := ⟨⟨d, hd_mem⟩, Subgroup.mem_zpowers _⟩)
      (fun x ↦ by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.property
        exact ⟨m, Subtype.ext hm⟩)
      (by rw [Nat.card_zpowers, ← Subgroup.orderOf_coe, hd_ord])
  let φ₁ : Multiplicative (ZMod p) →* ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) :=
    D.subtype.comp eC.toMonoidHom
  let φ₂ : ExtraspecialPlus p k →* ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) :=
    { toFun := fun y ↦ ⟨ι₂ y, hι₂_mem y⟩
      map_one' := Subtype.ext (map_one ι₂)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext (map_mul ι₂ y₁ y₂) }
  have hcomm : ∀ c y, Commute (φ₁ c) (φ₂ y) := fun c y ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (eC c).property
    apply Subtype.ext
    change (φ₁ c : ExtraspecialMinus p (k + 1)) * ι₂ y =
      ι₂ y * (φ₁ c : ExtraspecialMinus p (k + 1))
    have hval : (φ₁ c : ExtraspecialMinus p (k + 1)) = d ^ m := by
      simpa [φ₁] using (congrArg Subtype.val hm).symm
    rw [hval]
    exact (((Group.CentralProduct.commute_inl_inr _ _ θ s y).map e1.symm).zpow_left m).eq
  let ψ : Multiplicative (ZMod p) × ExtraspecialPlus p k →*
      ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) :=
    { toFun := fun cy ↦ φ₁ cy.1 * φ₂ cy.2
      map_one' := by simp
      map_mul' := fun ⟨c₁, y₁⟩ ⟨c₂, y₂⟩ ↦ by
        change φ₁ (c₁ * c₂) * φ₂ (y₁ * y₂) = φ₁ c₁ * φ₂ y₁ * (φ₁ c₂ * φ₂ y₂)
        rw [map_mul, map_mul, mul_assoc (φ₁ c₁), ← mul_assoc (φ₁ c₂), (hcomm c₂ y₁).eq,
          mul_assoc, mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]; rintro ⟨c, y⟩ hcy
    have hmul1 : (φ₁ c : ExtraspecialMinus p (k + 1)) * ι₂ y = 1 := congrArg Subtype.val hcy
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (eC c).property
    have hval : (φ₁ c : ExtraspecialMinus p (k + 1)) = ι₁ (s ^ m) := by
      simpa [φ₁, d, map_zpow] using (congrArg Subtype.val hm).symm
    have hmul1₀ : ι₁₀ (s ^ m) * ι₂₀ y = 1 :=
      e1.symm.injective (by rw [map_mul, map_one]; exact hval ▸ hmul1)
    have hinf : ι₁₀ (s ^ m) ∈ ι₁₀.range ⊓ ι₂₀.range :=
      ⟨⟨s ^ m, rfl⟩, ⟨y⁻¹, by rw [map_inv]; exact (eq_inv_of_mul_eq_one_left hmul1₀).symm⟩⟩
    rw [Group.CentralProduct.inl_range_inf_inr_range _ _ θ] at hinf
    obtain ⟨z, hzZ, hzs⟩ := hinf
    have hsm_Z : s ^ m ∈ Subgroup.center (ModularMaximalCyclicGroup p 0) :=
      (Group.CentralProduct.inl_injective _ _ θ hzs) ▸ hzZ
    have hsm_eq1 : s ^ m = 1 := by
      rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0,
        SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff] at hsm_Z
      obtain ⟨i, hi⟩ := hsm_Z
      have hr := congrArg SemidirectProduct.right hi
      have hsr : (s ^ m).right = Multiplicative.ofAdd (m : ZMod p) := by
        dsimp only [s]
        rw [SplitMetacyclicGroup.s_def, ← map_zpow, SemidirectProduct.right_inr, ← ofAdd_zsmul,
          zsmul_one]
      rw [hsr, SemidirectProduct.right_inl] at hr
      obtain ⟨q, rfl⟩ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp (Multiplicative.ofAdd.injective hr)
      rw [zpow_mul, zpow_natCast, hs_pow, one_zpow]
    have hφ₁_eq1 : φ₁ c = 1 := Subtype.ext (by rw [hval, hsm_eq1, map_one]; rfl)
    exact Prod.ext
      (((Subgroup.subtype_injective _).comp eC.injective) (hφ₁_eq1.trans (map_one φ₁).symm))
      (hι₂_inj ((by simpa [hval, hsm_eq1] using hmul1 : ι₂ y = 1).trans (map_one ι₂).symm))
  have hcard_dom : Nat.card (Multiplicative (ZMod p) × ExtraspecialPlus p k) = p ^ (2 * k + 4) := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      ExtraspecialPlus.natCard k, ← pow_succ']
  have hcard_cod :
      Nat.card ↥((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1) = p ^ (2 * k + 4) := by
    have hidx : ((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1).index = p := by
      rcases (isExtraspecialPGroup (k + 1)).exponent_eq_prime_or_sq_of_odd hp2 with
        ⟨hp1, _⟩ | ⟨_, hidx⟩
      · exfalso; have : p ^ 2 = p := (exponent hp2 (k + 1)).symm.trans hp1; nlinarith [hp.two_le]
      · exact hidx
    have hm := ((⊤ : Subgroup (ExtraspecialMinus p (k + 1))).ohm p 1).card_mul_index
    rw [hidx, natCard (k + 1)] at hm
    have hpow : p ^ (2 * (k + 1) + 3) = p ^ (2 * k + 4) * p := by rw [← pow_succ]; congr 1
    exact Nat.mul_right_cancel hp.pos (hm.trans hpow)
  exact ⟨(MulEquiv.ofBijective ψ
    (bijective_of_injective_of_card_eq ψ hψ_inj
      (hcard_dom.trans hcard_cod.symm))).symm⟩

end ExtraspecialMinus
end Group

end
