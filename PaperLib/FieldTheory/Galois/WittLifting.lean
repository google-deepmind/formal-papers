module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import TauCeti.FieldTheory.Galois.Restriction

import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Witt's Central Galois Lifting Theorem and Inverse `p`-Group Realization over `RatFunc`

This module formalizes the fixed-field kernel bridge for nested Galois restrictions along
`AlgHom.restrictNormalHom`, Witt's central Galois lifting theorem (1936) for order-`p` Frattini
group extensions in prime characteristic `p`, inductive Frattini lifting for finite `p`-groups, and
the unconditional inverse Galois realization of every finite `p`-group over `RatFunc F` in
characteristic `p`.

## Main declarations

* `IntermediateField.fixedField_comap_ker_eq`, `IntermediateField.lift_fixedField_comap_ker_eq`:
  fixed-field kernel bridge for nested Galois restrictions along
  `(IntermediateField.inclusion hEL).restrictNormalHom`.
* `IsPGroup.normal_le_center_of_card_eq_prime`: every normal subgroup of prime order `p` in a
  `p`-group is central.
* `MonoidHom.IsFrattiniExtension.exists_galois_lift_of_le_center_of_card_ker_eq_prime`,
  `MonoidHom.IsFrattiniExtension.exists_galois_lift_of_card_ker_eq_prime`: Witt's single-step
  central order-`p` Frattini Galois lifting theorem in characteristic `p`.
* `MonoidHom.IsFrattiniExtension.exists_galois_lift`: inductive Frattini Galois lifting for finite
  `p`-groups in characteristic `p`.
* `IsPGroup.exists_galois_of_quotientFrattini`, `IsPGroup.exists_galois_ratFunc`: realization of
  finite `p`-groups from their Frattini quotients and unconditional realization over `RatFunc F`.
-/

@[expose] public section

open Function Subgroup Polynomial IntermediateField

/-! ### 1. Fixed-Field Kernel Bridge for Nested Galois Restrictions -/

section GaloisRestriction

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- Given nested Galois intermediate fields `E ≤ L` of `Ω / k` and isomorphisms
`φ : Gal(L/k) ≃* G` and `φbar : Gal(E/k) ≃* H` intertwined by `π : G →* H` and
`(IntermediateField.inclusion hEL).restrictNormalHom`, the fixed field in `L` of
`π.ker.comap φ.toMonoidHom` equals `IntermediateField.restrict hEL`. -/
theorem IntermediateField.fixedField_comap_ker_eq {G H : Type*} {E L : IntermediateField k Ω}
    (hEL : E ≤ L) [Normal k E] [FiniteDimensional k L] [IsGalois k L] [Group G] [Group H]
    (π : G →* H) (φ : Gal(L/k) ≃* G) (φbar : Gal(E/k) ≃* H)
    (hcompat : ∀ σ : Gal(L/k),
      π (φ σ) = φbar ((IntermediateField.inclusion hEL).restrictNormalHom σ)) :
    IntermediateField.fixedField (π.ker.comap φ.toMonoidHom) = IntermediateField.restrict hEL := by
  have hrange : (IntermediateField.inclusion hEL).fieldRange = IntermediateField.restrict hEL := by
    ext x
    rw [AlgHom.mem_fieldRange, IntermediateField.mem_restrict]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩
  have hker : π.ker.comap φ.toMonoidHom = (IntermediateField.restrict hEL).fixingSubgroup := by
    rw [← hrange, ← AlgHom.ker_restrictNormalHom]
    ext σ
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom, hcompat,
      map_eq_one_iff φbar φbar.injective, MonoidHom.mem_ker]
  rw [hker, IsGalois.fixedField_fixingSubgroup]

/-- Ambient-field form of `IntermediateField.fixedField_comap_ker_eq` via `IntermediateField.lift`
(or `.map L.val`). -/
theorem IntermediateField.lift_fixedField_comap_ker_eq {G H : Type*} {E L : IntermediateField k Ω}
    (hEL : E ≤ L) [Normal k E] [FiniteDimensional k L] [IsGalois k L] [Group G] [Group H]
    (π : G →* H) (φ : Gal(L/k) ≃* G) (φbar : Gal(E/k) ≃* H)
    (hcompat : ∀ σ : Gal(L/k),
      π (φ σ) = φbar ((IntermediateField.inclusion hEL).restrictNormalHom σ)) :
    (IntermediateField.fixedField (π.ker.comap φ.toMonoidHom)).map L.val = E := by
  rw [IntermediateField.fixedField_comap_ker_eq hEL π φ φbar hcompat]
  exact IntermediateField.lift_restrict hEL

end GaloisRestriction

/-! ### 2. Centrality of Order-`p` Normal Subgroups and Speiser Cocycle Trivialization -/

/-- Every normal subgroup `N` of prime order `p` in a `p`-group `G` is contained in
`Subgroup.center G`. -/
theorem IsPGroup.normal_le_center_of_card_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsPGroup p G) (N : Subgroup G) [N.Normal] (hcard : Nat.card N = p) :
    N ≤ Subgroup.center G := by
  intro x hx
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  let f : N →* N := (MulAut.conjNormal g : MulAut N).toMonoidHom
  obtain ⟨k, hk⟩ := hG g
  have hiter : ∀ a : N, f^[p ^ k] a = a := fun a ↦ by
    have hpow : ∀ m : ℕ, f^[m] a = MulAut.conjNormal (g ^ m) a := fun m ↦ by
      induction m with
      | zero => simp [f]
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, MulAut.mul_apply]; rfl
    rw [hpow, hk, map_one, MulAut.one_apply]
  have hfx := f.apply_eq_self_of_iterate_pow_eq_self hcard hiter ⟨x, hx⟩
  exact (eq_mul_inv_iff_mul_eq.mp (congr_arg Subtype.val hfx).symm).symm

section SpeiserAndCocycleHelpers

private lemma exists_galois_action_of_artinSchreier_shift (p : ℕ) [Fact p.Prime]
    {k E L G : Type*} [Field k] [Field E] [Field L] [CharP E p] [CharP L p]
    [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] [Group G]
    {a : E} {θ : L} (hθ_root : aeval θ (artinSchreier p a) = 0)
    (hθ_not_bot : θ ∉ (⊥ : IntermediateField E L))
    (htop_EL : (E⟮θ⟯ : IntermediateField E L) = ⊤)
    (σOf : G →* Gal(E/k)) (B : G → E) (hB_one : B 1 = 0)
    (hB_mul : ∀ g₁ g₂ : G, B (g₁ * g₂) = B g₁ + (σOf g₁) (B g₂))
    (hB_as : ∀ g : G, (σOf g) a - a = B g ^ p - B g) :
    ∃ Ψ : G →* Gal(L/k),
      (∀ (g : G) (x : E), Ψ g (algebraMap E L x) = algebraMap E L ((σOf g) x)) ∧
        (∀ g : G, Ψ g θ = θ + algebraMap E L (B g)) := by
  have hint_θ : IsIntegral E θ :=
    isIntegral_of_aeval_artinSchreier_eq_zero (Fact.out : p.Prime).one_lt hθ_root
  have hminpoly_eq : minpoly E θ = artinSchreier p a :=
    minpoly_eq_artinSchreier_of_notMem_bot p hθ_root hθ_not_bot
  let eRoot : AdjoinRoot (artinSchreier p a) ≃ₐ[E] L :=
    ((AdjoinRoot.algEquivOfEq E (artinSchreier p a) (minpoly E θ) hminpoly_eq.symm).trans
      (IntermediateField.adjoinRootEquivAdjoin E hint_θ)).trans
      ((IntermediateField.equivOfEq htop_EL).trans IntermediateField.topEquiv)
  have heRoot_root : eRoot (AdjoinRoot.root (artinSchreier p a)) = θ := by
    simp only [eRoot, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root,
      IntermediateField.adjoinRootEquivAdjoin_apply_root]; rfl
  have hroot_shift : ∀ g : G,
      (artinSchreier p a).eval₂ ((algebraMap E L).comp (σOf g).toRingHom)
        (θ + algebraMap E L (B g)) = 0 := fun g ↦ by
    rw [eval₂_artinSchreier]
    have hadd_pow := map_add (ExpChar.artinSchreierHom L p) θ (algebraMap E L (B g))
    simp only [ExpChar.artinSchreierHom_apply] at hadd_pow
    rw [hadd_pow, (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ_root, ← map_pow, ← map_sub,
      ← hB_as g, ← map_add, add_sub_cancel]
    exact sub_self _
  let actRing : G → (L →+* L) := fun g ↦
    (AdjoinRoot.lift ((algebraMap E L).comp (σOf g).toRingHom)
      (θ + algebraMap E L (B g)) (hroot_shift g)).comp eRoot.symm.toRingHom
  have hact_E : ∀ (g : G) (x : E), actRing g (algebraMap E L x) = algebraMap E L ((σOf g) x) :=
    fun g x ↦ by
      have hx : eRoot.symm (algebraMap E L x) = AdjoinRoot.of (artinSchreier p a) x := by
        rw [AlgEquiv.symm_apply_eq]; exact (eRoot.commutes x).symm
      change AdjoinRoot.lift _ _ (hroot_shift g) (eRoot.symm (algebraMap E L x)) = _
      rw [hx, AdjoinRoot.lift_of (hroot_shift g), RingHom.comp_apply]; rfl
  have hact_θ : ∀ g : G, actRing g θ = θ + algebraMap E L (B g) := fun g ↦ by
    have hθ : eRoot.symm θ = AdjoinRoot.root (artinSchreier p a) := by
      rw [AlgEquiv.symm_apply_eq, heRoot_root]
    change AdjoinRoot.lift _ _ (hroot_shift g) (eRoot.symm θ) = _
    rw [hθ, AdjoinRoot.lift_root (hroot_shift g)]
  let actAlg : G → (L →ₐ[k] L) := fun g ↦
    { actRing g with
      commutes' := fun r ↦ by
        change actRing g (algebraMap k L r) = algebraMap k L r
        rw [IsScalarTower.algebraMap_apply k E L, hact_E, (σOf g).commutes,
          ← IsScalarTower.algebraMap_apply k E L] }
  have hactAlg_eq : ∀ {f₁ f₂ : L →ₐ[k] L},
      (∀ x : E, f₁ (algebraMap E L x) = f₂ (algebraMap E L x)) → f₁ θ = f₂ θ → f₁ = f₂ :=
    fun {f₁ f₂} hE hθ ↦ by
      let S : IntermediateField E L :=
        { carrier := {z : L | f₁ z = f₂ z}
          mul_mem' := fun {a b} ha hb ↦ by
            change f₁ (a * b) = f₂ (a * b); rw [map_mul, map_mul, ha, hb]
          one_mem' := (map_one f₁).trans (map_one f₂).symm
          add_mem' := fun {a b} ha hb ↦ by
            change f₁ (a + b) = f₂ (a + b); rw [map_add, map_add, ha, hb]
          zero_mem' := (map_zero f₁).trans (map_zero f₂).symm
          inv_mem' := fun {a} ha ↦ by
            change f₁ a⁻¹ = f₂ a⁻¹; rw [map_inv₀, map_inv₀, ha]
          algebraMap_mem' := hE }
      have hle : (E⟮θ⟯ : IntermediateField E L) ≤ S :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hθ)
      exact AlgHom.ext fun z ↦ hle (htop_EL.symm ▸ IntermediateField.mem_top)
  have hact_one : actAlg 1 = AlgHom.id k L := hactAlg_eq
    (fun x ↦ by
      change actRing 1 (algebraMap E L x) = algebraMap E L x
      rw [hact_E, map_one, AlgEquiv.one_apply])
    (by change actRing 1 θ = θ; rw [hact_θ, hB_one, map_zero, add_zero])
  have hact_mul : ∀ g₁ g₂ : G, actAlg (g₁ * g₂) = (actAlg g₁).comp (actAlg g₂) := fun g₁ g₂ ↦
    hactAlg_eq
      (fun x ↦ by
        change actRing (g₁ * g₂) _ = actRing g₁ (actRing g₂ _)
        rw [hact_E, hact_E, hact_E, map_mul σOf, AlgEquiv.mul_apply])
      (by
        change actRing (g₁ * g₂) θ = actRing g₁ (actRing g₂ θ)
        rw [hact_θ, hact_θ, map_add (actRing g₁), hact_θ, hact_E, hB_mul, map_add, add_assoc])
  exact ⟨{
    toFun := fun g ↦ AlgEquiv.ofAlgHom (actAlg g) (actAlg g⁻¹)
      (by rw [← hact_mul, mul_inv_cancel, hact_one])
      (by rw [← hact_mul, inv_mul_cancel, hact_one])
    map_one' := by ext z; simpa using AlgHom.congr_fun hact_one z
    map_mul' := fun g₁ g₂ ↦ by ext z; simpa using AlgHom.congr_fun (hact_mul g₁ g₂) z
  }, hact_E, hact_θ⟩

private lemma exists_speiser_artinSchreier_trivialization (p : ℕ) [Fact p.Prime]
    {k E : Type*} [Field k] [Field E] [CharP E p] [Algebra k E]
    [FiniteDimensional k E] [IsGalois k E]
    (f : Gal(E/k) → Gal(E/k) → ZMod p)
    (hf_cocycle : ∀ σ τ ρ : Gal(E/k), f σ τ + f (σ * τ) ρ = f τ ρ + f σ (τ * ρ))
    (hf11 : f 1 1 = 0) :
    ∃ (w : Gal(E/k) → E) (a : E),
      w 1 = 0 ∧
        (∀ σ τ : Gal(E/k), w σ + σ (w τ) - w (σ * τ) = (ZMod.cast (f σ τ) : E)) ∧
        (∀ σ : Gal(E/k), σ a - a = w σ ^ p - w σ) := by
  let : Fintype Gal(E/k) := Fintype.ofFinite Gal(E/k)
  obtain ⟨α, _, -, -, hsum_α⟩ := IsGalois.exists_normalBasis_trace_eq_one k E
  have hsum_α' : ∑ μ : Gal(E/k), μ α = 1 := by convert hsum_α
  let w : Gal(E/k) → E := fun σ ↦ ∑ ρ : Gal(E/k), (ZMod.cast (f σ ρ) : E) * σ (ρ α)
  have hw_cobound : ∀ σ τ : Gal(E/k), w σ + σ (w τ) - w (σ * τ) = (ZMod.cast (f σ τ) : E) := by
    intro σ τ
    have hσwτ : σ (w τ) = ∑ ρ : Gal(E/k), (ZMod.cast (f τ ρ) : E) * (σ * τ * ρ) α := by
      simp only [w, map_sum, map_mul]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [show σ (ZMod.cast (f τ ρ) : E) = _ from RingHom.map_zmodCast σ.toRingHom _]; rfl
    have hwσ_reindex : w σ = ∑ ρ : Gal(E/k), (ZMod.cast (f σ (τ * ρ)) : E) * (σ * τ * ρ) α := by
      simp only [w]
      exact (Equiv.sum_comp (Equiv.mulLeft τ)
        (fun μ : Gal(E/k) ↦ (ZMod.cast (f σ μ) : E) * σ (μ α))).symm
    change w σ + σ (w τ) - ∑ ρ : Gal(E/k), (ZMod.cast (f (σ * τ) ρ) : E) * (σ * τ * ρ) α = _
    rw [hwσ_reindex, hσwτ, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hterm : ∀ ρ : Gal(E/k),
        ((ZMod.cast (f σ (τ * ρ)) : E) * (σ * τ * ρ) α +
          (ZMod.cast (f τ ρ) : E) * (σ * τ * ρ) α) -
          (ZMod.cast (f (σ * τ) ρ) : E) * (σ * τ * ρ) α =
        (ZMod.cast (f σ τ) : E) * (σ * τ * ρ) α := fun ρ ↦ by
      rw [← add_mul, ← sub_mul]; congr 1
      have hcoc := congr_arg (fun x : ZMod p ↦ (ZMod.cast x : E)) (hf_cocycle σ τ ρ)
      rw [ZMod.cast_add', ZMod.cast_add'] at hcoc
      linear_combination -hcoc
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_perm : ∑ ρ : Gal(E/k), (σ * τ * ρ) α = ∑ μ : Gal(E/k), μ α := by
      simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulLeft (σ * τ)) (fun μ : Gal(E/k) ↦ μ α)
    rw [hsum_perm, hsum_α', mul_one]
  have hw1 : w 1 = 0 := by
    have h := hw_cobound 1 1
    rw [mul_one, AlgEquiv.one_apply, hf11] at h; simp only [ZMod.cast_zero] at h
    linear_combination h
  let wp := ExpChar.artinSchreierHom E p
  let u : Gal(E/k) → E := fun σ ↦ wp (w σ)
  have hu_cocycle : groupCohomology.IsCocycle₁ u := fun σ τ ↦ by
    have hσu : σ • u τ = wp (σ (w τ)) := by
      simp only [AlgEquiv.smul_def, u, wp, ExpChar.artinSchreierHom_apply, map_sub, map_pow]
    have hsum_w : w σ + σ (w τ) = w (σ * τ) + (ZMod.cast (f σ τ) : E) := by
      linear_combination hw_cobound σ τ
    have hwp_cast : wp (ZMod.cast (f σ τ) : E) = 0 := by
      simp [wp, ExpChar.artinSchreierHom_apply, ← ZMod.cast_pow', ZMod.pow_card]
    rw [hσu, add_comm, ← wp.map_add, hsum_w, wp.map_add, hwp_cast, add_zero]
  obtain ⟨a, ha⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_aut u hu_cocycle
  exact ⟨w, a, hw1, hw_cobound, fun σ ↦ by
    simpa [AlgEquiv.smul_def, u, wp, ExpChar.artinSchreierHom_apply] using ha σ⟩

private lemma exists_zmod_pow_generator_of_card_eq_prime (p : ℕ) [Fact p.Prime]
    {K : Type*} [Group K] [Finite K] (hK_card : Nat.card K = p) :
    ∃ z₀ : K, z₀ ≠ 1 ∧
      (∀ a b : ZMod p, z₀ ^ (a + b).val = z₀ ^ a.val * z₀ ^ b.val) ∧
      Injective (fun c : ZMod p ↦ z₀ ^ c.val) ∧
      Surjective (fun c : ZMod p ↦ z₀ ^ c.val) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨z₀, hz₀_gen⟩ := (isCyclic_of_prime_card hK_card).exists_generator
  have hz₀_ne : z₀ ≠ 1 := by
    rintro rfl
    have h1 : Nat.card K = 1 := by
      have htop : Subgroup.zpowers (1 : K) = ⊤ := eq_top_iff.mpr fun x _ ↦ hz₀_gen x
      rw [← Nat.card_congr (Subgroup.topEquiv (G := K)).toEquiv, ← htop]; simp
    have hp1 : 1 < p := hp_prime.one_lt; omega
  have hz₀_ord : orderOf z₀ = p :=
    (hp_prime.eq_one_or_self_of_dvd _ (hK_card ▸ orderOf_dvd_natCard z₀)).resolve_left
      fun h1 ↦ hz₀_ne (orderOf_eq_one_iff.mp h1)
  have hz₀_pow_p : z₀ ^ p = 1 := hz₀_ord ▸ pow_orderOf_eq_one z₀
  have hpow_add : ∀ a b : ZMod p, z₀ ^ (a + b).val = z₀ ^ a.val * z₀ ^ b.val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) p, pow_add, pow_mul, hz₀_pow_p, one_pow,
      one_mul]
  have hinj : Injective (fun c : ZMod p ↦ z₀ ^ c.val) := fun a b hab ↦ by
    dsimp only at hab
    have hdvd : (p : ℤ) ∣ (b.val : ℤ) - a.val := by
      have hzeq : z₀ ^ (b.val : ℤ) = z₀ ^ (a.val : ℤ) := by rw [zpow_natCast, zpow_natCast, hab]
      have hdvd_ord : (orderOf z₀ : ℤ) ∣ (b.val : ℤ) - a.val :=
        orderOf_dvd_iff_zpow_eq_one.mpr (by rw [zpow_sub, hzeq, mul_inv_cancel])
      rwa [hz₀_ord] at hdvd_ord
    have hcast_eq : ((a.val : ℤ) : ZMod p) = ((b.val : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub a.val b.val p).mpr hdvd
    simpa [ZMod.natCast_zmod_val] using hcast_eq
  let : Fintype K := Fintype.ofFinite K
  have hcard_eq : Fintype.card (ZMod p) = Fintype.card K := by
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hK_card]
  exact ⟨z₀, hz₀_ne, hpow_add, hinj,
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩).2⟩

private lemma exists_cocycle_and_nonsplitting_of_le_center_of_card_ker_eq_prime (p : ℕ)
    [Fact p.Prime] {G Gbar Γ : Type*} [Group G] [Group Gbar] [Group Γ] [Finite G]
    {π : G →* Gbar} (hπ : π.IsFrattiniExtension) (hker_Z : π.ker ≤ Subgroup.center G)
    (hker_card : Nat.card π.ker = p) (φbar : Γ ≃* Gbar) :
    ∃ (f : Γ → Γ → ZMod p) (cOf : G → ZMod p),
      (∀ σ τ ρ : Γ, f σ τ + f (σ * τ) ρ = f τ ρ + f σ (τ * ρ)) ∧
        f 1 1 = 0 ∧
        (¬∃ c : Γ → ZMod p, ∀ σ τ : Γ, c σ + c τ + f σ τ = c (σ * τ)) ∧
        cOf 1 = 0 ∧
        (∀ g₁ g₂ : G,
          cOf (g₁ * g₂) = cOf g₁ + cOf g₂ + f (φbar.symm (π g₁)) (φbar.symm (π g₂))) ∧
        (∀ g : G, φbar.symm (π g) = 1 → cOf g = 0 → g = 1) := by
  classical
  obtain ⟨z₀, hz₀_ne, hpow_zmod_add, hpow_zmod_inj, hmem_zmod⟩ :=
    exists_zmod_pow_generator_of_card_eq_prime p hker_card
  have hs_ex : ∀ σ : Γ, ∃ g : G, π g = φbar σ := fun σ ↦ hπ.surjective (φbar σ)
  let s : Γ → G := fun σ ↦ if σ = 1 then 1 else (hs_ex σ).choose
  have hs_one : s 1 = 1 := by simp [s]
  have hs_proj : ∀ σ : Γ, π (s σ) = φbar σ := fun σ ↦ by
    by_cases h1 : σ = 1
    · subst h1; simp [s]
    · simp only [s, h1, ↓reduceIte]; exact (hs_ex σ).choose_spec
  have hcoc_mem : ∀ σ τ : Γ, s σ * s τ * (s (σ * τ))⁻¹ ∈ π.ker := fun σ τ ↦ by
    rw [MonoidHom.mem_ker]; simp [hs_proj, map_mul]
  let f : Γ → Γ → ZMod p := fun σ τ ↦
    (hmem_zmod ⟨s σ * s τ * (s (σ * τ))⁻¹, hcoc_mem σ τ⟩).choose
  have hf_spec : ∀ σ τ : Γ, (z₀.val : G) ^ (f σ τ).val = s σ * s τ * (s (σ * τ))⁻¹ := fun σ τ ↦
    congr_arg Subtype.val (hmem_zmod ⟨s σ * s τ * (s (σ * τ))⁻¹, hcoc_mem σ τ⟩).choose_spec
  have hs_mul : ∀ σ τ : Γ, s σ * s τ = (z₀.val : G) ^ (f σ τ).val * s (σ * τ) := fun σ τ ↦ by
    rw [hf_spec, inv_mul_cancel_right]
  have hz₀_comm : ∀ g : G, ∀ n : ℕ, g * (z₀.val : G) ^ n = (z₀.val : G) ^ n * g :=
    fun g n ↦ Subgroup.mem_center_iff.mp (pow_mem (hker_Z z₀.property) n) g
  have hf_cocycle : ∀ σ τ ρ : Γ, f σ τ + f (σ * τ) ρ = f τ ρ + f σ (τ * ρ) := fun σ τ ρ ↦ by
    apply hpow_zmod_inj; apply Subtype.ext; push_cast [hpow_zmod_add]
    have lhs : s σ * s τ * s ρ =
        (z₀.val : G) ^ (f σ τ).val * (z₀.val : G) ^ (f (σ * τ) ρ).val * s (σ * τ * ρ) := by
      calc s σ * s τ * s ρ = (z₀.val : G) ^ (f σ τ).val * (s (σ * τ) * s ρ) := by
            rw [hs_mul]; group
        _ = _ := by rw [hs_mul]; group
    have rhs : s σ * (s τ * s ρ) =
        (z₀.val : G) ^ (f τ ρ).val * (z₀.val : G) ^ (f σ (τ * ρ)).val * s (σ * (τ * ρ)) := by
      calc s σ * (s τ * s ρ) = (s σ * (z₀.val : G) ^ (f τ ρ).val) * s (τ * ρ) := by
            rw [hs_mul]; group
        _ = (z₀.val : G) ^ (f τ ρ).val * (s σ * s (τ * ρ)) := by rw [hz₀_comm]; group
        _ = _ := by rw [hs_mul]; group
    refine mul_right_cancel (b := s (σ * τ * ρ)) ?_
    rw [← lhs, mul_assoc (s σ), rhs, mul_assoc σ τ ρ]
  have hf11 : f 1 1 = 0 := hpow_zmod_inj <| Subtype.ext <| by
    dsimp only; push_cast; rw [hf_spec 1 1]; simp [hs_one]
  have hnonsplit : ¬∃ c : Γ → ZMod p, ∀ σ τ : Γ, c σ + c τ + f σ τ = c (σ * τ) := by
    rintro ⟨c, hfc⟩
    have hc_one : c 1 = 0 := by have h := hfc 1 1; rwa [mul_one, hf11, add_zero, add_eq_right] at h
    let ψ : Γ →* G :=
      { toFun := fun σ ↦ (z₀.val : G) ^ (c σ).val * s σ
        map_one' := by simp [hc_one, hs_one]
        map_mul' := fun σ τ ↦ by
          have hval3 := congr_arg Subtype.val ((hpow_zmod_add (c σ + c τ) (f σ τ)).trans
            (congr_arg (· * z₀ ^ (f σ τ).val) (hpow_zmod_add (c σ) (c τ))))
          push_cast at hval3
          calc (z₀.val : G) ^ (c (σ * τ)).val * s (σ * τ)
              = (z₀.val : G) ^ (c σ + c τ + f σ τ).val * s (σ * τ) := by rw [hfc]
            _ = (z₀.val : G) ^ (c σ).val * (z₀.val : G) ^ (c τ).val *
                  ((z₀.val : G) ^ (f σ τ).val * s (σ * τ)) := by rw [hval3, mul_assoc, mul_assoc]
            _ = (z₀.val : G) ^ (c σ).val * (z₀.val : G) ^ (c τ).val * (s σ * s τ) := by
                  rw [← hs_mul]
            _ = (z₀.val : G) ^ (c σ).val * ((z₀.val : G) ^ (c τ).val * s σ * s τ) := by group
            _ = _ := by rw [← hz₀_comm (s σ)]; group }
    let splitHom : Gbar →* G := ψ.comp φbar.symm.toMonoidHom
    have hsplit : ∀ x : Gbar, π (splitHom x) = x := fun x ↦ by
      simp only [splitHom, ψ, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        MulEquiv.coe_toMonoidHom, map_mul, map_pow]
      rw [show π z₀.val = 1 from z₀.property, one_pow, one_mul, hs_proj, φbar.apply_symm_apply]
    have hmap_top : splitHom.range.map π = ⊤ := eq_top_iff.mpr fun x _ ↦
      Subgroup.mem_map.mpr ⟨splitHom x, MonoidHom.mem_range.mpr ⟨x, rfl⟩, hsplit x⟩
    rcases MonoidHom.mem_range.mp
      ((hπ.eq_top_of_map_eq_top hmap_top).symm ▸ Subgroup.mem_top z₀.val) with ⟨x, hx⟩
    have hx1 : x = 1 := by
      have h := congr_arg π hx; rwa [hsplit, show π z₀.val = 1 from z₀.property] at h
    subst hx1; rw [map_one] at hx; exact hz₀_ne (Subtype.ext hx.symm)
  let σOf : G →* Γ := φbar.symm.toMonoidHom.comp π
  have hker_part : ∀ g : G, g * (s (σOf g))⁻¹ ∈ π.ker := fun g ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs_proj]; simp [σOf]
  let cOf : G → ZMod p := fun g ↦ (hmem_zmod ⟨g * (s (σOf g))⁻¹, hker_part g⟩).choose
  have hcOf_spec : ∀ g : G, (z₀.val : G) ^ (cOf g).val * s (σOf g) = g := fun g ↦ by
    have h := congr_arg Subtype.val (hmem_zmod ⟨g * (s (σOf g))⁻¹, hker_part g⟩).choose_spec
    dsimp only at h; push_cast at h
    change (z₀.val : G) ^ (cOf g).val = g * (s (σOf g))⁻¹ at h; rw [h, inv_mul_cancel_right]
  have hcOf_one : cOf 1 = 0 := hpow_zmod_inj <| Subtype.ext <| by
    have h := hcOf_spec 1; rw [map_one σOf, hs_one, mul_one] at h; simpa using h
  have hcOf_mul : ∀ g₁ g₂ : G, cOf (g₁ * g₂) = cOf g₁ + cOf g₂ + f (σOf g₁) (σOf g₂) :=
    fun g₁ g₂ ↦ hpow_zmod_inj <| Subtype.ext <| by
      dsimp only; push_cast [hpow_zmod_add]
      have hlhs := hcOf_spec (g₁ * g₂); rw [map_mul σOf] at hlhs
      have hrhs : g₁ * g₂ = (z₀.val : G) ^ (cOf g₁).val * (z₀.val : G) ^ (cOf g₂).val *
          (z₀.val : G) ^ (f (σOf g₁) (σOf g₂)).val * s (σOf g₁ * σOf g₂) := by
        calc g₁ * g₂ = ((z₀.val : G) ^ (cOf g₁).val * s (σOf g₁)) *
              ((z₀.val : G) ^ (cOf g₂).val * s (σOf g₂)) := by rw [hcOf_spec, hcOf_spec]
          _ = (z₀.val : G) ^ (cOf g₁).val * (s (σOf g₁) * (z₀.val : G) ^ (cOf g₂).val) *
              s (σOf g₂) := by group
          _ = (z₀.val : G) ^ (cOf g₁).val * (z₀.val : G) ^ (cOf g₂).val *
              (s (σOf g₁) * s (σOf g₂)) := by rw [hz₀_comm]; group
          _ = _ := by rw [hs_mul]; group
      exact mul_right_cancel (hlhs.trans hrhs)
  exact ⟨f, cOf, hf_cocycle, hf11, hnonsplit, hcOf_one, hcOf_mul, fun g hσ hc ↦ by
    have hσ' : σOf g = 1 := hσ
    rw [← hcOf_spec g, hc, hσ', ZMod.val_zero, pow_zero, one_mul, hs_one]⟩

private lemma notMem_of_nonsplitting_speiser (p : ℕ) [Fact p.Prime]
    {k E Ω : Type*} [Field k] [Field E] [Field Ω] [CharP E p]
    [Algebra k E] [Algebra E Ω] {f : Gal(E/k) → Gal(E/k) → ZMod p}
    (hnonsplit : ¬∃ c : Gal(E/k) → ZMod p, ∀ σ τ : Gal(E/k), c σ + c τ + f σ τ = c (σ * τ))
    {w : Gal(E/k) → E} {a : E}
    (hw_cobound : ∀ σ τ : Gal(E/k), w σ + σ (w τ) - w (σ * τ) = (ZMod.cast (f σ τ) : E))
    (hσa : ∀ σ : Gal(E/k), σ a - a = w σ ^ p - w σ)
    {θ : Ω} (hθ_eq : θ ^ p - θ = algebraMap E Ω a) (S : Set Ω)
    (hmem_iff : ∀ x : Ω, x ∈ S ↔ x ∈ Set.range (algebraMap E Ω)) : θ ∉ S := by
  intro hmem
  rcases (hmem_iff θ).mp hmem with ⟨y, rfl⟩
  have hy : y ^ p - y = a := (algebraMap E Ω).injective (by rw [map_sub, map_pow, hθ_eq])
  have hex_c : ∀ σ : Gal(E/k), ∃ c : ZMod p, (ZMod.cast c : E) = σ y - y - w σ := fun σ ↦ by
    have hker : σ y - y - w σ ∈ (ExpChar.iterateArtinSchreierHom E p 1).ker := by
      rw [AddMonoidHom.mem_ker, ExpChar.iterateArtinSchreierHom_one, map_sub, map_sub]
      simp only [ExpChar.artinSchreierHom_apply]
      rw [← map_pow, ← map_sub, hy, ← hσa σ]; ring
    rw [ExpChar.ker_iterateArtinSchreierHom, Subring.mem_toAddSubgroup,
      ExpChar.frobeniusFixedSubring_one_eq_range_castHom E p] at hker
    obtain ⟨c, hc⟩ := hker
    exact ⟨c, (ZMod.castHom_apply c).symm.trans hc⟩
  choose c hc_spec using hex_c
  refine hnonsplit ⟨c, fun σ τ ↦ ZMod.castHom_injective E ?_⟩
  simp only [ZMod.castHom_apply]
  have hσ_rhs : (ZMod.cast (c τ) : E) = σ (τ y) - σ y - σ (w τ) := by
    rw [show (ZMod.cast (c τ) : E) = σ (ZMod.cast (c τ) : E) from
      (RingHom.map_zmodCast σ.toRingHom (c τ)).symm, hc_spec τ, map_sub, map_sub]
  rw [ZMod.cast_add', ZMod.cast_add', hc_spec σ, hσ_rhs, hc_spec (σ * τ), ← hw_cobound]
  change (σ y - y - w σ + (σ (τ y) - σ y - σ (w τ))) + (w σ + σ (w τ) - w (σ * τ)) =
    (σ * τ) y - y - w (σ * τ)
  rw [AlgEquiv.mul_apply]; ring

end SpeiserAndCocycleHelpers

/-! ### 3. Witt's Central Galois Lifting Theorem and Inductive `p`-Group Realization -/

namespace MonoidHom

private lemma galois_lift_from_theta (p : ℕ) [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω]
    [CharP k p] [Algebra k Ω] {G H : Type*} [Group G] [Group H] [Finite G]
    {π : G →* H} (hπ : π.IsFrattiniExtension) (hker_card : Nat.card π.ker = p)
    (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E] (φ : Gal(E/k) ≃* H)
    {f : Gal(E/k) → Gal(E/k) → ZMod p} {cOf : G → ZMod p} (hcOf_one : cOf 1 = 0)
    (hcOf_mul : ∀ g₁ g₂ : G, cOf (g₁ * g₂) = cOf g₁ + cOf g₂ + f (φ.symm (π g₁)) (φ.symm (π g₂)))
    (hcOf_eq_one : ∀ g : G, φ.symm (π g) = 1 → cOf g = 0 → g = 1)
    {w : Gal(E/k) → E} {a : E} (hw1 : w 1 = 0)
    (hw_cobound : ∀ σ τ : Gal(E/k), w σ + σ (w τ) - w (σ * τ) = (ZMod.cast (f σ τ) : E))
    (hσa : ∀ σ : Gal(E/k), σ a - a = w σ ^ p - w σ)
    {θ : Ω} (hθ_eq : θ ^ p - θ = algebraMap E Ω a) (hθ_not_E : θ ∉ E) :
    ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (φtilde : Gal(L/k) ≃* G),
      (∀ τ : Gal(L/k), π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL := by
  have : Finite H := Finite.of_surjective π hπ.surjective
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  let Kθ : IntermediateField k Ω := k⟮θ⟯
  let L : IntermediateField k Ω := E ⊔ Kθ
  have hEL : E ≤ L := le_sup_left
  let _ : Algebra E L := (IntermediateField.inclusion hEL).toAlgebra
  have : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq' rfl
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let θL : L := ⟨θ, (le_sup_right : Kθ ≤ E ⊔ Kθ) (mem_adjoin_simple_self k θ)⟩
  have hθL_root : aeval θL (artinSchreier p a) = 0 := by
    rw [aeval_artinSchreier_eq_zero_iff]; exact Subtype.ext hθ_eq
  have hθL_not_bot : θL ∉ (⊥ : IntermediateField E L) := by
    rintro ⟨z, hz⟩
    have hval : (z : Ω) = θ := congr_arg Subtype.val hz
    exact hθ_not_E (hval ▸ z.property)
  have htop_EL : (E⟮θL⟯ : IntermediateField E L) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    let Lsub : IntermediateField k Ω :=
      (E⟮θL⟯ : IntermediateField E L).restrictScalars k |>.map (IsScalarTower.toAlgHom k L Ω)
    have hE_le : E ≤ Lsub := fun v hv ↦
      ⟨⟨v, (le_sup_left : E ≤ E ⊔ Kθ) hv⟩, E⟮θL⟯.algebraMap_mem ⟨v, hv⟩, rfl⟩
    have hK_le : Kθ ≤ Lsub := IntermediateField.adjoin_le_iff.mpr <|
      Set.singleton_subset_iff.mpr ⟨θL, mem_adjoin_simple_self E θL, rfl⟩
    rcases (sup_le hE_le hK_le) x.property with ⟨x', hx', hval⟩
    exact (Subtype.ext hval : x' = x) ▸ hx'
  have hfd_EL : FiniteDimensional E L :=
    finiteDimensional_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top hp1 hθL_root htop_EL
  have hfd_L : FiniteDimensional k L := Module.Finite.trans E L
  have hfinrank_EL : Module.finrank E L = p :=
    finrank_eq_of_aeval_artinSchreier_eq_zero_of_adjoin_eq_top p hθL_root hθL_not_bot htop_EL
  have : Module.Free E L := Module.Free.of_divisionRing E L
  have hcard_G : Nat.card G = Module.finrank k L := by
    have hindex : π.ker.index = Nat.card H := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hπ.surjective]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    calc Nat.card G = π.ker.index * Nat.card π.ker :=
          (Subgroup.card_mul_index π.ker).symm.trans (mul_comm _ _)
      _ = Nat.card Gal(E/k) * p := by rw [hindex, hker_card, Nat.card_congr φ.symm.toEquiv]
      _ = Module.finrank k L := by
        rw [IsGalois.card_aut_eq_finrank k E, ← hfinrank_EL, Module.finrank_mul_finrank k E L]
  let σOf : G →* Gal(E/k) := φ.symm.toMonoidHom.comp π
  let B : G → E := fun g ↦ (ZMod.cast (cOf g) : E) + w (σOf g)
  have hB_one : B 1 = 0 := by simp [B, hcOf_one, map_one, hw1]
  have hB_mul : ∀ g₁ g₂ : G, B (g₁ * g₂) = B g₁ + (σOf g₁) (B g₂) := fun g₁ g₂ ↦ by
    have hc_mul : cOf (g₁ * g₂) = cOf g₁ + cOf g₂ + f (σOf g₁) (σOf g₂) := hcOf_mul g₁ g₂
    simp only [B, hc_mul, map_mul σOf, ZMod.cast_add', map_add,
      show ∀ c : ZMod p, (σOf g₁) (ZMod.cast c : E) = (ZMod.cast c : E) from
        RingHom.map_zmodCast (σOf g₁).toRingHom]
    linear_combination -hw_cobound (σOf g₁) (σOf g₂)
  have hB_as : ∀ g : G, (σOf g) a - a = B g ^ p - B g := fun g ↦ by
    have hwp_B : B g ^ p - B g = w (σOf g) ^ p - w (σOf g) := by
      change ExpChar.artinSchreierHom E p (ZMod.cast (cOf g) + w (σOf g)) =
        ExpChar.artinSchreierHom E p (w (σOf g))
      rw [(ExpChar.artinSchreierHom E p).map_add]
      simp [ExpChar.artinSchreierHom_apply, ← ZMod.cast_pow', ZMod.pow_card]
    rw [hwp_B, hσa]
  obtain ⟨Ψ, hΨ_E, hΨ_θ⟩ := exists_galois_action_of_artinSchreier_shift (k := k) p
    hθL_root hθL_not_bot htop_EL σOf B hB_one hB_mul hB_as
  have hΨ_inj : Injective Ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg_id : ∀ z : L, Ψ g z = z := fun z ↦ AlgEquiv.congr_fun hg z
    have hσ_one : σOf g = 1 := AlgEquiv.ext fun x ↦ (algebraMap E L).injective <| by
      rw [← hΨ_E, hg_id, AlgEquiv.one_apply]
    have hBg_zero : B g = 0 := (algebraMap E L).injective <| by
      have hθ := (hΨ_θ g).symm.trans (hg_id θL); rw [map_zero]; linear_combination hθ
    have hc_zero : cOf g = 0 := by
      have hB : (ZMod.cast (cOf g) : E) + w (σOf g) = 0 := hBg_zero
      rw [hσ_one, hw1, add_zero, ← ZMod.castHom_apply (h := dvd_rfl)] at hB
      exact ZMod.castHom_injective E (hB.trans (map_zero _).symm)
    exact hcOf_eq_one g hσ_one hc_zero
  have hcard_le : Nat.card Gal(L/k) ≤ Module.finrank k L := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have hcard_aut : Nat.card Gal(L/k) = Module.finrank k L :=
    le_antisymm hcard_le (hcard_G ▸ Nat.card_le_card_of_injective Ψ hΨ_inj)
  have hgal_L : IsGalois k L := IsGalois.of_card_aut_eq_finrank (F := k) (E := L) hcard_aut
  let : Fintype G := Fintype.ofFinite G
  have hfintype_card : Fintype.card G = Fintype.card Gal(L/k) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_G, hcard_aut]
  let eΨ : G ≃* Gal(L/k) :=
    MulEquiv.ofBijective Ψ
      ((Fintype.bijective_iff_injective_and_card Ψ).mpr ⟨hΨ_inj, hfintype_card⟩)
  let φtilde : Gal(L/k) ≃* G := eΨ.symm
  have hcompat : ∀ τ : Gal(L/k),
      π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ) := by
    intro τ
    suffices hres : σOf (φtilde τ) = (IntermediateField.inclusion hEL).restrictNormalHom τ by
      rw [← hres]; exact (φ.apply_symm_apply (π (φtilde τ))).symm
    have hΨφ : Ψ (φtilde τ) = τ := eΨ.apply_symm_apply τ
    refine AlgEquiv.ext fun x ↦ (algebraMap E L).injective ?_
    rw [← hΨ_E (φtilde τ) x, hΨφ]
    exact ((IntermediateField.inclusion hEL).restrictNormalHom_commutes τ x).symm
  exact ⟨L, hEL, hfd_L, hgal_L, φtilde, hcompat,
    IntermediateField.fixedField_comap_ker_eq hEL π φtilde φ hcompat⟩

/-- **Witt's single-step central Galois lifting theorem (1936)**: let `p` be a prime, `k` a field
of characteristic `p` inside a separably closed extension `Ω`, and `E / k` a finite Galois
intermediate field. If `π : G →* H` is a Frattini extension of finite groups with
`π.ker ≤ Subgroup.center G` and `Nat.card π.ker = p`, and `φ : Gal(E/k) ≃* H`, then there exist a
finite Galois intermediate field `L` (`E ≤ L`) and `φtilde : Gal(L/k) ≃* G` lifting `φ` along
`(IntermediateField.inclusion hEL).restrictNormalHom` with
`IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) = IntermediateField.restrict hEL`. -/
theorem IsFrattiniExtension.exists_galois_lift_of_le_center_of_card_ker_eq_prime (p : ℕ)
    [Fact p.Prime] {k Ω : Type*} [Field k] [Field Ω] [CharP k p] [Algebra k Ω] [IsSepClosed Ω]
    {G H : Type*} [Group G] [Group H] [Finite G]
    {π : G →* H} (hπ : π.IsFrattiniExtension) (hker_Z : π.ker ≤ Subgroup.center G)
    (hker_card : Nat.card π.ker = p)
    (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E] (φ : Gal(E/k) ≃* H) :
    ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (φtilde : Gal(L/k) ≃* G),
      (∀ τ : Gal(L/k), π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL := by
  have hp_prime : p.Prime := Fact.out
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  obtain ⟨f, cOf, hf_cocycle, hf11, hnonsplit, hcOf_one, hcOf_mul, hcOf_eq_one⟩ :=
    exists_cocycle_and_nonsplitting_of_le_center_of_card_ker_eq_prime p hπ hker_Z hker_card φ
  obtain ⟨w, a, hw1, hw_cobound, hσa⟩ :=
    exists_speiser_artinSchreier_trivialization p f hf_cocycle hf11
  obtain ⟨θ, hθ_eval⟩ := exists_aeval_artinSchreier_eq_zero_of_isSepClosed Ω hp_prime.one_lt a
  have hθ_eq : θ ^ p - θ = algebraMap E Ω a := (aeval_artinSchreier_eq_zero_iff p a θ).mp hθ_eval
  have hθ_not_E : θ ∉ E :=
    notMem_of_nonsplitting_speiser p hnonsplit hw_cobound hσa hθ_eq (E : Set Ω)
      (fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩)
  exact galois_lift_from_theta p hπ hker_card E φ hcOf_one hcOf_mul hcOf_eq_one hw1 hw_cobound
    hσa hθ_eq hθ_not_E

/-- Specialization of Witt's single-step Frattini lifting theorem to finite `p`-groups `G` (where
any normal subgroup of prime order `p` is automatically central). -/
theorem IsFrattiniExtension.exists_galois_lift_of_card_ker_eq_prime {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [Field Ω] [CharP k p] [Algebra k Ω] [IsSepClosed Ω]
    {G H : Type*} [Group G] [Group H] [Finite G] (hG : IsPGroup p G)
    {π : G →* H} (hπ : π.IsFrattiniExtension) (hker_card : Nat.card π.ker = p)
    (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E] (φ : Gal(E/k) ≃* H) :
    ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (φtilde : Gal(L/k) ≃* G),
      (∀ τ : Gal(L/k), π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL :=
  hπ.exists_galois_lift_of_le_center_of_card_ker_eq_prime p
    (hG.normal_le_center_of_card_eq_prime π.ker hker_card) hker_card E φ

end MonoidHom

section InductiveFrattiniPGroupLifting

private lemma exists_normal_le_card_eq_prime_of_ne_bot {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (K : Subgroup G) [K.Normal] (hK : K ≠ ⊥) :
    ∃ (N : Subgroup G) (_ : N.Normal), N ≤ K ∧ Nat.card N = p := by
  have : Group.IsNilpotent G := hG.isNilpotent
  let ZK : Subgroup G := K ⊓ Subgroup.center G
  have : Nontrivial ZK :=
    (Subgroup.nontrivial_iff_ne_bot ZK).mpr (Group.IsNilpotent.inf_center_ne_bot_of_normal hK)
  obtain ⟨z, -, hz_ord⟩ := (hG.to_subgroup ZK).exists_mem_center_orderOf_eq_prime
  exact ⟨Subgroup.zpowers z.val,
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr z.property.2),
    Subgroup.zpowers_le.mpr z.property.1,
    by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]⟩

/-- **Inductive Witt Frattini `p`-group Galois lifting theorem**: over any field `k` of prime
characteristic `p` inside a separably closed field `Ω`, any Frattini extension `π : G →* H` out of
a finite `p`-group `G` lifts any finite Galois realization `φ : Gal(E/k) ≃* H` to a finite Galois
extension `L / k` (`E ≤ L`) with `φtilde : Gal(L/k) ≃* G` compatible with `π` and
`(IntermediateField.inclusion hEL).restrictNormalHom`. -/
theorem MonoidHom.IsFrattiniExtension.exists_galois_lift {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [Field Ω] [CharP k p] [Algebra k Ω] [IsSepClosed Ω]
    {G H : Type*} [Group G] [Group H] [Finite G] (hG : IsPGroup p G)
    {π : G →* H} (hπ : π.IsFrattiniExtension)
    (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E] (φ : Gal(E/k) ≃* H) :
    ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (φtilde : Gal(L/k) ≃* G),
      (∀ τ : Gal(L/k), π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL := by
  suffices hind : ∀ (n : ℕ) {G : Type _} [Group G] [Finite G] (hG : IsPGroup p G)
      {H : Type _} [Group H] {π : G →* H} (hπ : π.IsFrattiniExtension) (hn : Nat.card π.ker = n)
      (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E] (φ : Gal(E/k) ≃* H),
      ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
        (φtilde : Gal(L/k) ≃* G),
        (∀ τ : Gal(L/k),
          π (φtilde τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
          IntermediateField.fixedField (π.ker.comap φtilde.toMonoidHom) =
            IntermediateField.restrict hEL from
    hind (Nat.card π.ker) hG hπ rfl E φ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hG H _ π hπ hn E _ _ φ
    by_cases hker_bot : π.ker = ⊥
    · let eπ : G ≃* H := MulEquiv.ofBijective π ⟨π.ker_eq_bot_iff.mp hker_bot, hπ.surjective⟩
      have hcompat : ∀ τ : Gal(E/k),
          π ((φ.trans eπ.symm) τ) =
            φ ((IntermediateField.inclusion (le_rfl : E ≤ E)).restrictNormalHom τ) := fun τ ↦ by
        have hrefl : (IntermediateField.inclusion (le_rfl : E ≤ E)).restrictNormalHom τ = τ :=
          (AlgHom.restrictNormalHom_eq_iff _).mpr fun _ ↦ rfl
        rw [hrefl, MulEquiv.trans_apply]
        exact eπ.apply_symm_apply (φ τ)
      exact ⟨E, le_rfl, inferInstance, inferInstance, φ.trans eπ.symm, hcompat,
        IntermediateField.fixedField_comap_ker_eq le_rfl π (φ.trans eπ.symm) φ hcompat⟩
    · obtain ⟨N, _, hN_le_ker, hN_card⟩ :=
        exists_normal_le_card_eq_prime_of_ne_bot hG π.ker hker_bot
      let q : G →* G ⧸ N := QuotientGroup.mk' N
      let π' : (G ⧸ N) →* H := QuotientGroup.lift N π hN_le_ker
      have hcomp : π'.comp q = π := by ext g; rfl
      have hq_surj : Surjective q := QuotientGroup.mk'_surjective N
      have hq_frat : q.IsFrattiniExtension := (hcomp.symm ▸ hπ).of_comp_left hq_surj
      have hπ'_frat : π'.IsFrattiniExtension := (hcomp.symm ▸ hπ).of_comp_right hq_surj
      have hker_π'_eq : π'.ker = π.ker.map q := by
        ext x; obtain ⟨g, rfl⟩ := hq_surj x
        simp only [MonoidHom.mem_ker, Subgroup.mem_map]
        refine ⟨fun hg ↦ ⟨g, hg, rfl⟩, ?_⟩
        rintro ⟨g', hg', hq_eq⟩; exact hq_eq ▸ hg'
      let q_res : π.ker →* π'.ker :=
        { toFun := fun x ↦
            ⟨q x.val, by rw [hker_π'_eq]; exact Subgroup.mem_map_of_mem q x.property⟩
          map_one' := by ext; exact map_one q
          map_mul' := fun x y ↦ by ext; exact map_mul q x.val y.val }
      have hq_res_surj : Surjective q_res := by
        rintro ⟨y, hy⟩
        rcases Subgroup.mem_map.mp (hker_π'_eq ▸ hy) with ⟨g, hg, rfl⟩
        exact ⟨⟨g, hg⟩, rfl⟩
      have hker_q_res : q_res.ker = N.subgroupOf π.ker := by
        ext ⟨g, hg⟩; change q_res ⟨g, hg⟩ = 1 ↔ g ∈ N
        rw [Subtype.ext_iff]; exact QuotientGroup.eq_one_iff g
      have hmul_ker : Nat.card π'.ker * p = n := by
        have hidx : q_res.ker.index = Nat.card π'.ker := by
          rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hq_res_surj]
          exact Nat.card_congr Subgroup.topEquiv.toEquiv
        have hcard_N : Nat.card (N.subgroupOf π.ker) = p := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN_le_ker).toEquiv, hN_card]
        calc Nat.card π'.ker * p = q_res.ker.index * Nat.card q_res.ker := by
              rw [hidx, hker_q_res, hcard_N]
          _ = n := by rw [mul_comm, Subgroup.card_mul_index, hn]
      have hlt_n : Nat.card π'.ker < n := by
        have hpos_ker : 0 < Nat.card π'.ker := Nat.card_pos
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        nlinarith
      obtain ⟨M, hEM, hfd_M, hgal_M, φ_M, hcompat_M, -⟩ :=
        ih (Nat.card π'.ker) hlt_n (hG.to_quotient N) hπ'_frat rfl E φ
      have hq_ker_card : Nat.card q.ker = p := by rw [QuotientGroup.ker_mk', hN_card]
      obtain ⟨L, hML, hfd_L, hgal_L, φ_L, hcompat_L, -⟩ :=
        hq_frat.exists_galois_lift_of_card_ker_eq_prime hG hq_ker_card M φ_M
      have hEL : E ≤ L := hEM.trans hML
      have hcompat_EL : ∀ τ : Gal(L/k),
          π (φ_L τ) = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ) := fun τ ↦ by
        calc π (φ_L τ) = π' (q (φ_L τ)) := by rw [← hcomp]; rfl
          _ = φ ((IntermediateField.inclusion hEL).restrictNormalHom τ) := by
            rw [hcompat_L τ, hcompat_M, AlgHom.restrictNormalHom_restrictNormalHom]
            rfl
      exact ⟨L, hEL, hfd_L, hgal_L, φ_L, hcompat_EL,
        IntermediateField.fixedField_comap_ker_eq hEL π φ_L φ hcompat_EL⟩

/-- Realization of a finite `p`-group `G` over `k` in prime characteristic `p` from a Galois
realization of its Frattini quotient `G ⧸ frattini G`. -/
theorem IsPGroup.exists_galois_of_quotientFrattini {p : ℕ} [Fact p.Prime]
    {k Ω : Type*} [Field k] [Field Ω] [CharP k p] [Algebra k Ω] [IsSepClosed Ω]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (E : IntermediateField k Ω) [FiniteDimensional k E] [IsGalois k E]
    (φ : Gal(E/k) ≃* G ⧸ frattini G) :
    ∃ (L : IntermediateField k Ω) (hEL : E ≤ L) (_ : FiniteDimensional k L) (_ : IsGalois k L)
      (φtilde : Gal(L/k) ≃* G),
      (∀ τ : Gal(L/k),
        QuotientGroup.mk' (frattini G) (φtilde τ) =
          φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField ((frattini G).comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL := by
  obtain ⟨L, hEL, hfd_L, hgal_L, φtilde, hcompat, hfix⟩ :=
    (Subgroup.isFrattiniExtension_mk_frattini G).exists_galois_lift hG E φ
  rw [QuotientGroup.ker_mk'] at hfix
  exact ⟨L, hEL, hfd_L, hgal_L, φtilde, hcompat, hfix⟩

/-- **Witt's inverse Galois realization of every finite `p`-group over `RatFunc F` in
characteristic `p`**: for any field `F` of prime characteristic `p`, any separably closed extension
`Ω` of `RatFunc F`, and any finite `p`-group `G`, there exist finite Galois extensions `E ≤ L` of
`RatFunc F` inside `Ω` and `φtilde : Gal(L / RatFunc F) ≃* G` realizing `G` over its elementary
abelian Artin–Schreier Frattini quotient field `E`. -/
theorem IsPGroup.exists_galois_ratFunc {p : ℕ} [Fact p.Prime]
    {F Ω : Type*} [Field F] [Field Ω] [CharP F p] [Algebra (RatFunc F) Ω] [IsSepClosed Ω]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ (θ : Fin (Group.rank G) → Ω)
      (E L : IntermediateField (RatFunc F) Ω) (hEL : E ≤ L)
      (_ : FiniteDimensional (RatFunc F) E) (_ : IsGalois (RatFunc F) E)
      (_ : FiniteDimensional (RatFunc F) L) (_ : IsGalois (RatFunc F) L)
      (φ : Gal(E/(RatFunc F)) ≃* G ⧸ frattini G)
      (φtilde : Gal(L/(RatFunc F)) ≃* G),
      (∀ i : Fin (Group.rank G),
        aeval (θ i) (artinSchreier p ((RatFunc.X : RatFunc F) ^ (i.val * p + 1))) = 0) ∧
        E = (⨆ i : Fin (Group.rank G), (RatFunc F)⟮θ i⟯) ∧
        Module.finrank (RatFunc F) E = p ^ Group.rank G ∧
        (∀ τ : Gal(L/(RatFunc F)),
          QuotientGroup.mk' (frattini G) (φtilde τ) =
            φ ((IntermediateField.inclusion hEL).restrictNormalHom τ)) ∧
        IntermediateField.fixedField ((frattini G).comap φtilde.toMonoidHom) =
          IntermediateField.restrict hEL := by
  obtain ⟨θ, E, hfd_E, hgal_E, hθ, hE_eq, hdeg_E, ⟨φ_pi⟩⟩ :=
    RatFunc.exists_elementaryAbelian_artinSchreier_compositum (F := F) (Ω := Ω) p
      (Group.rank G)
  obtain ⟨e_frat⟩ := hG.nonempty_quotientFrattini_mulEquiv_pi_zmod
  let φ : Gal(E/(RatFunc F)) ≃* G ⧸ frattini G := φ_pi.trans e_frat.symm
  obtain ⟨L, hEL, hfd_L, hgal_L, φtilde, hcompat, hfix⟩ :=
    hG.exists_galois_of_quotientFrattini E φ
  exact ⟨θ, E, L, hEL, hfd_E, hgal_E, hfd_L, hgal_L, φ, φtilde, hθ, hE_eq, hdeg_E, hcompat, hfix⟩

end InductiveFrattiniPGroupLifting

end
