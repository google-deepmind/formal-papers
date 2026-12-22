module

public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import PaperLib.GroupTheory.Presentation.Tietze.Abelianization

import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Abelianization.Basic

/-!
# Verbally Closed Subgroups of Abelian Groups and Mazhuga's Theorem

This module develops the abelian theory of verbally closed subgroups:

1. **Word exponent sums and purity**:
   * `FreeGroup.evalWord_eq_prod_zpow_exponentSum`: every free-group word evaluated in a
     commutative group reduces to a product of integer powers `f r ^ (exponentSum w) r`.
   * `Subgroup.IsPure` (with `@[to_additive]` `AddSubgroup.IsPure`): a subgroup `H ≤ G` is pure
     if `g ^ m ∈ H` implies `∃ h ∈ H, h ^ m = g ^ m` (`m : ℕ`).
   * `Subgroup.isVerballyClosed_iff_isPure` and `AddSubgroup.isVerballyClosed_iff_isPure`: in any
     abelian group, verbal closedness coincides with purity.
2. **Splitting in finitely generated abelian groups and finite-quotient extensions**:
   * `AddSubgroup.IsPure.isRetract_of_fg_quotient`, `AddSubgroup.IsPure.isRetract_of_fg`,
     `AddSubgroup.IsVerballyClosed.isRetract_of_fg`: every pure (equivalently verbally closed)
     subgroup of an additive abelian group with finitely generated quotient (in particular, any
     finitely generated additive abelian group) is a retract.
   * `Subgroup.IsPure.isRetract_of_fg_quotient`,
     `Subgroup.IsVerballyClosed.isRetract_of_fg_quotient_abelian`,
     `Subgroup.IsVerballyClosed.isRetract_of_fg_abelian`,
     `Subgroup.isVerballyClosed_tfae_of_fg_abelian`: multiplicative counterparts and the full
     five-way `TFAE` equivalence.
3. **Mazhuga's theorem and KMM combination**:
   * `CommGroup.isStronglyVerballyClosed`: every commutative group `H : Type u` is strongly
     verbally closed (`Group.IsStronglyVerballyClosed H`).
   * `MonoidHom.IsVerballyClosed.isRetract_of_fg_comm`: combining Mazhuga's theorem, downward
     Löwenheim–Skolem, and KMM's criterion, every injective verbally closed homomorphism from an
     abelian group into any finitely generated (possibly nonabelian) group `G` is a retract.

## Main declarations

* `FreeGroup.evalWord_eq_prod_zpow_exponentSum`
* `Subgroup.IsPure`, `AddSubgroup.IsPure`, `Subgroup.isVerballyClosed_iff_isPure`,
  `AddSubgroup.IsVerballyClosed`, `AddSubgroup.isVerballyClosed_iff_isPure`
* `AddSubgroup.IsPure.isRetract_of_fg_quotient`, `AddSubgroup.IsVerballyClosed.isRetract_of_fg`,
  `Subgroup.IsPure.isRetract_of_fg_quotient`, `Subgroup.IsVerballyClosed.isRetract_of_fg_abelian`,
  `Subgroup.isVerballyClosed_tfae_of_fg_abelian`
* `CommGroup.isStronglyVerballyClosed`, `MonoidHom.IsVerballyClosed.isRetract_of_fg_comm`

## References

* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open TauCeti TauCeti.GroupAlgGeom

universe u v

/-! ### 1. Word Exponent Sums and Purity -/

/-- In any commutative group `A`, evaluating a word `w : FreeGroup (Fin n)` at `f : Fin n → A`
equals the product `∏ r, f r ^ Multiplicative.toAdd (FreeGroup.exponentSum w) r`. -/
theorem FreeGroup.evalWord_eq_prod_zpow_exponentSum {A : Type*} [CommGroup A] {n : ℕ}
    (w : FreeGroup (Fin n)) (f : Fin n → A) :
    FreeGroup.evalWord w f =
      ∏ r : Fin n, f r ^ (Multiplicative.toAdd (FreeGroup.exponentSum w) r) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rw [FreeGroup.evalWord_of, FreeGroup.exponentSum_of, toAdd_ofAdd, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | inv_of i ih =>
    rw [FreeGroup.evalWord_inv, ih, MonoidHom.map_inv, toAdd_inv]
    simp [Finset.prod_inv_distrib, zpow_neg, neg_apply]
  | mul u v hu hv =>
    rw [FreeGroup.evalWord_mul, hu, hv, MonoidHom.map_mul, toAdd_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [add_apply, zpow_add]

namespace Subgroup

/-- A subgroup `H : Subgroup G` is **pure** in `G` if whenever `g ^ m ∈ H` (`m : ℕ`, `g : G`),
there exists `h ∈ H` with `h ^ m = g ^ m`. -/
@[to_additive /-- An additive subgroup `H : AddSubgroup G` is **pure** in `G` if whenever
`m • g ∈ H` (`m : ℕ`, `g : G`), there exists `h ∈ H` with `m • h = m • g`. -/]
def IsPure {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ (m : ℕ) (g : G), g ^ m ∈ H → ∃ h ∈ H, h ^ m = g ^ m

/-- Definitional unfolding of `Subgroup.IsPure`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.IsPure`. -/]
theorem isPure_def {G : Type*} [Group G] (H : Subgroup G) :
    H.IsPure = ∀ (m : ℕ) (g : G), g ^ m ∈ H → ∃ h ∈ H, h ^ m = g ^ m :=
  rfl

/-- Logical equivalence unfolding `Subgroup.IsPure`. -/
@[to_additive /-- Logical equivalence unfolding `AddSubgroup.IsPure`. -/, grind =]
theorem isPure_iff {G : Type*} [Group G] {H : Subgroup G} :
    H.IsPure ↔ ∀ (m : ℕ) (g : G), g ^ m ∈ H → ∃ h ∈ H, h ^ m = g ^ m :=
  Iff.rfl

/-- Every verbally closed subgroup of an arbitrary group is pure. -/
theorem IsVerballyClosed.isPure {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.IsVerballyClosed) : H.IsPure := by
  intro m g hg
  obtain ⟨h', hh'⟩ := hH.exists_pow_eq m (h := ⟨g ^ m, hg⟩) rfl
  exact ⟨h'.val, h'.property, Subtype.ext_iff.mp hh'⟩

private lemma exists_finset_gcd_linear_comb {α : Type*} (f : α → ℤ) (s : Finset α) :
    ∃ (d : ℕ) (u : α → ℤ), (∀ x ∈ s, (d : ℤ) ∣ f x) ∧ ∑ x ∈ s, f x * u x = (d : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx), by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d₁, u₁, hdvd₁, hsum₁⟩ := ih
    let d := Nat.gcd (f a).natAbs d₁
    let c : ℤ := Nat.gcdA (f a).natAbs d₁
    let b : ℤ := Nat.gcdB (f a).natAbs d₁
    refine ⟨d, fun x ↦ if x = a then (f a).sign * c else u₁ x * b, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) (hdvd₁ x hxs)
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ s, f x * (if x = a then (f a).sign * c else u₁ x * b) =
          (∑ x ∈ s, f x * u₁ x) * b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hxa : x = a
        · exact absurd (hxa ▸ hx) ha
        · simp [hxa, mul_assoc]
      have hsign : f a * (f a).sign = ((f a).natAbs : ℤ) := by
        cases ha0 : f a with
        | ofNat n =>
          cases n with
          | zero => simp
          | succ m =>
            have hs1 : ((m + 1 : ℕ) : ℤ).sign = 1 := Int.sign_eq_one_iff_pos.mpr (by omega)
            rw [Int.ofNat_eq_natCast, hs1, mul_one, Int.natAbs_natCast]
        | negSucc n => simp
      rw [hsum, hsum₁, ← mul_assoc, hsign]
      simpa [d, c, b] using (Nat.gcd_eq_gcd_ab (f a).natAbs d₁).symm

/-- **Characterization of verbal closedness in abelian groups**: in any commutative group `A`, a
subgroup `H ≤ A` is verbally closed if and only if `H` is pure in `A`. -/
theorem isVerballyClosed_iff_isPure {A : Type*} [CommGroup A] {H : Subgroup A} :
    H.IsVerballyClosed ↔ H.IsPure := by
  refine ⟨IsVerballyClosed.isPure, fun hPure n w h ⟨g, hg⟩ ↦ ?_⟩
  let e : Fin n → ℤ := fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum w) r
  obtain ⟨d, u, hdvd, hu⟩ := exists_finset_gcd_linear_comb e Finset.univ
  choose c hc using fun r : Fin n ↦ hdvd r (Finset.mem_univ r)
  let base : A := ∏ r : Fin n, g r ^ c r
  have hpow : base ^ d = (h : A) := by
    rw [← hg, FreeGroup.evalWord_eq_prod_zpow_exponentSum]
    calc base ^ d
        = (∏ r : Fin n, g r ^ c r) ^ (d : ℤ) := (zpow_natCast base d).symm
      _ = ∏ r : Fin n, (g r ^ c r) ^ (d : ℤ) := (Finset.prod_zpow _ _ _).symm
      _ = ∏ r : Fin n, g r ^ (c r * (d : ℤ)) := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← zpow_mul]
      _ = ∏ r : Fin n, g r ^ e r := by
          refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [mul_comm, ← hc r]
  obtain ⟨h₀, hh₀_mem, hh₀_pow⟩ := hPure d base (hpow.symm ▸ h.property)
  refine ⟨fun r ↦ ⟨h₀, hh₀_mem⟩ ^ u r, ?_⟩
  apply Subtype.ext
  rw [FreeGroup.evalWord_eq_prod_zpow_exponentSum]
  have hprod_sum : ∀ (S : Finset (Fin n)) (a : A) (f : Fin n → ℤ),
      (∏ r ∈ S, a ^ f r) = a ^ ∑ r ∈ S, f r := fun S a f ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [hx, ih, zpow_add]
  calc ((∏ r : Fin n, ((⟨h₀, hh₀_mem⟩ : H) ^ u r) ^
          Multiplicative.toAdd (FreeGroup.exponentSum w) r : H) : A)
      = ∏ r : Fin n, h₀ ^ (u r * e r) := by
        push_cast
        refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← zpow_mul]
    _ = h₀ ^ (∑ r : Fin n, u r * e r) := hprod_sum Finset.univ h₀ _
    _ = h₀ ^ (d : ℤ) := by congr 1; simpa [mul_comm] using hu
    _ = h₀ ^ d := zpow_natCast h₀ d
    _ = (h : A) := hh₀_pow.trans hpow

end Subgroup

/-! ### 2. Splitting in Finitely Generated Abelian Groups -/

namespace AddSubgroup

/-- An additive subgroup `H : AddSubgroup G` is **verbally closed** in `G` if its multiplicative
counterpart `H.toSubgroup` is verbally closed in `Multiplicative G`. -/
def IsVerballyClosed {G : Type*} [AddGroup G] (H : AddSubgroup G) : Prop :=
  H.toSubgroup.IsVerballyClosed

/-- Definitional unfolding of `AddSubgroup.IsVerballyClosed`. -/
theorem isVerballyClosed_def {G : Type*} [AddGroup G] (H : AddSubgroup G) :
    H.IsVerballyClosed = H.toSubgroup.IsVerballyClosed :=
  rfl

/-- Logical equivalence unfolding `AddSubgroup.IsVerballyClosed`. -/
@[grind =]
theorem isVerballyClosed_iff {G : Type*} [AddGroup G] {H : AddSubgroup G} :
    H.IsVerballyClosed ↔ H.toSubgroup.IsVerballyClosed :=
  Iff.rfl

/-- In any additive commutative group `A`, verbal closedness coincides with purity. -/
theorem isVerballyClosed_iff_isPure {A : Type*} [AddCommGroup A] {H : AddSubgroup A} :
    H.IsVerballyClosed ↔ H.IsPure := by
  rw [isVerballyClosed_iff, Subgroup.isVerballyClosed_iff_isPure]
  constructor
  · intro h m g hg
    obtain ⟨x, hx, hpow⟩ := h m (Multiplicative.ofAdd g) hg
    exact ⟨Multiplicative.toAdd x, hx, hpow⟩
  · intro h m g hg
    obtain ⟨x, hx, hsmul⟩ := h m (Multiplicative.toAdd g) hg
    exact ⟨Multiplicative.ofAdd x, hx, hsmul⟩

private def zmodLiftAddHom {G : Type*} [AddCommGroup G] (m : ℕ) [NeZero m]
    (g : G) (hg : m • g = 0) : ZMod m →+ G where
  toFun k := k.val • g
  map_zero' := by simp
  map_add' x y := by
    rw [ZMod.val_add]
    conv_rhs =>
      rw [← add_smul, ← Nat.mod_add_div (x.val + y.val) m, add_smul, mul_comm m, mul_smul, hg,
        smul_zero, add_zero]

private lemma zmodLiftAddHom_apply_one {G : Type*} [AddCommGroup G] (m : ℕ) [NeZero m]
    (g : G) (hg : m • g = 0) : zmodLiftAddHom m g hg (1 : ZMod m) = g := by
  by_cases hm : m = 1
  · subst hm
    have hg0 : g = 0 := by simpa using hg
    simp [zmodLiftAddHom, hg0]
  · simp [zmodLiftAddHom, ZMod.val_one'' hm]

/-- **Splitting of pure subgroups with finitely generated quotient**: in any additive commutative
group `A`, if `H ≤ A` is pure and `A ⧸ H` is finitely generated, then `H` is a retract of `A`. -/
theorem IsPure.isRetract_of_fg_quotient {A : Type*} [AddCommGroup A] {H : AddSubgroup A}
    (hH : H.IsPure) [AddGroup.FG (A ⧸ H)] : H.IsRetract := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨eqv⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (A ⧸ H)
  let Tor := DirectSum ι (fun i ↦ ZMod (p i ^ e i))
  let π : A →+ (A ⧸ H) := QuotientAddGroup.mk' H
  have hπ_surj : Function.Surjective π := QuotientAddGroup.mk'_surjective H
  have hlift_free : ∃ s₁ : (Fin r →₀ ℤ) →+ A, π.comp s₁ = eqv.symm.toAddMonoidHom.comp
      (AddMonoidHom.inl (Fin r →₀ ℤ) Tor) := by
    let gen : Fin r → A := fun k ↦ (hπ_surj (eqv.symm (Finsupp.single k 1, 0))).choose
    have hgen : ∀ k, π (gen k) = eqv.symm (Finsupp.single k 1, 0) :=
      fun k ↦ (hπ_surj _).choose_spec
    let multHom : Fin r → (ℤ →+ A) := fun k ↦
      { toFun := fun n ↦ n • gen k
        map_zero' := zero_zsmul _
        map_add' := fun a b ↦ add_zsmul (gen k) a b }
    refine ⟨Finsupp.liftAddHom multHom, ?_⟩
    ext k
    simp [multHom, hgen]
  have hlift_tor : ∀ i : ι, ∃ sᵢ : ZMod (p i ^ e i) →+ A,
      π.comp sᵢ = eqv.symm.toAddMonoidHom.comp
        ((AddMonoidHom.inr (Fin r →₀ ℤ) Tor).comp
          (DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) i)) := by
    intro i
    have : NeZero (p i ^ e i) := ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
    let q : A ⧸ H := eqv.symm (0, DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) i 1)
    obtain ⟨g, hg⟩ := hπ_surj q
    have hmg : (p i ^ e i) • g ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change π ((p i ^ e i) • g) = 0
      rw [map_nsmul, hg]
      have h1 : (p i ^ e i) • (1 : ZMod (p i ^ e i)) = 0 := by simp
      have h2 : (p i ^ e i) • DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) i 1 = 0 := by
        rw [← map_nsmul (DirectSum.of (fun j : ι ↦ ZMod (p j ^ e j)) i), h1, map_zero]
      dsimp only [q]
      rw [← map_nsmul eqv.symm, Prod.smul_mk, smul_zero, h2]
      exact map_zero eqv.symm
    obtain ⟨h, hh, hmh⟩ := hH (p i ^ e i) g hmg
    let g' : A := g - h
    have hg'_pow : (p i ^ e i) • g' = 0 := by simp [g', smul_sub, hmh, sub_self]
    refine ⟨zmodLiftAddHom (p i ^ e i) g' hg'_pow, ?_⟩
    apply AddMonoidHom.ext
    intro z
    have h1 : z = z.val • (1 : ZMod (p i ^ e i)) := by simp [nsmul_eq_mul]
    conv_lhs => rw [h1, map_nsmul, AddMonoidHom.comp_apply, zmodLiftAddHom_apply_one]
    conv_rhs => rw [h1, map_nsmul]
    congr 1
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddMonoidHom.inr_apply,
      g', map_sub, hg]
    have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr hh
    rw [hπh, sub_zero]
  choose s_tor hs_tor using hlift_tor
  obtain ⟨s_free, hs_free⟩ := hlift_free
  let S_tor : Tor →+ A := DirectSum.toAddMonoid s_tor
  have hS_tor : π.comp S_tor = eqv.symm.toAddMonoidHom.comp
      (AddMonoidHom.inr (Fin r →₀ ℤ) Tor) := by
    apply DirectSum.addHom_ext
    intro i z
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    exact DFunLike.congr_fun (hs_tor i) z
  let S : ((Fin r →₀ ℤ) × Tor) →+ A := s_free.coprod S_tor
  have hS : π.comp S = eqv.symm.toAddMonoidHom := by
    apply AddMonoidHom.ext
    rintro ⟨a, b⟩
    have h1 := DFunLike.congr_fun hs_free a
    have h2 := DFunLike.congr_fun hS_tor b
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coprod_apply, map_add, S,
      AddMonoidHom.inl_apply, AddMonoidHom.inr_apply] at h1 h2 ⊢
    rw [h1, h2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  let σ : (A ⧸ H) →+ A := S.comp eqv.toAddMonoidHom
  have hσ : π.comp σ = AddMonoidHom.id (A ⧸ H) := by
    ext q; change π (S (eqv q)) = q; rw [← AddMonoidHom.comp_apply, hS]; simp
  let rRet : A →+ H :=
    { toFun := fun a ↦ ⟨a - σ (π a), by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π (a - σ (π a)) = 0
        rw [map_sub, ← AddMonoidHom.comp_apply, hσ, AddMonoidHom.id_apply, sub_self]⟩
      map_zero' := by ext; simp
      map_add' := fun x y ↦ by ext; simp [sub_add_sub_comm] }
  refine ⟨rRet, ?_⟩
  ext h
  have hh : π (h : A) = 0 := (QuotientAddGroup.eq_zero_iff (h : A)).mpr h.property
  simp [rRet, hh]

/-- Every pure subgroup of a finitely generated additive abelian group is a retract. -/
theorem IsPure.isRetract_of_fg {A : Type*} [AddCommGroup A] [AddGroup.FG A] {H : AddSubgroup A}
    (hH : H.IsPure) : H.IsRetract :=
  hH.isRetract_of_fg_quotient

/-- Every verbally closed subgroup of a finitely generated additive abelian group is a retract. -/
theorem IsVerballyClosed.isRetract_of_fg {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    {H : AddSubgroup A} (hH : H.IsVerballyClosed) : H.IsRetract :=
  (isVerballyClosed_iff_isPure.mp hH).isRetract_of_fg

/-- Equivalence of retractness, verbal closedness, and purity in a finitely generated additive
abelian group. -/
theorem isVerballyClosed_tfae_of_fg {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (H : AddSubgroup A) :
    List.TFAE [H.IsRetract, H.IsVerballyClosed, H.IsPure] := by
  tfae_have 1 → 2 := by
    rintro ⟨r, hr⟩
    refine Subgroup.IsRetract.isVerballyClosed ⟨
      { toFun := fun x ↦ ⟨Multiplicative.ofAdd (r (Multiplicative.toAdd x)).val,
          (r (Multiplicative.toAdd x)).property⟩
        map_one' := by ext; simp
        map_mul' := fun x y ↦ by ext; simp }, ?_⟩
    ext h
    exact congrArg (fun z : H ↦ Multiplicative.ofAdd (z : A)) (DFunLike.congr_fun hr h)
  tfae_have 2 → 3 := isVerballyClosed_iff_isPure.mp
  tfae_have 3 → 1 := IsPure.isRetract_of_fg
  tfae_finish

end AddSubgroup

namespace Subgroup

/-- Every pure subgroup `H ≤ A` of a commutative group `A` with finitely generated quotient
`A ⧸ H` is a retract of `A`. -/
theorem IsPure.isRetract_of_fg_quotient {A : Type*} [CommGroup A] {H : Subgroup A}
    (hH : H.IsPure) [Group.FG (A ⧸ H)] : H.IsRetract := by
  let toQ : Additive A →+ Additive (A ⧸ H) :=
    { toFun := fun x ↦ Additive.ofMul (QuotientGroup.mk' H (Additive.toMul x))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  let toQ_inv_mul : A →* Multiplicative (Additive A ⧸ H.toAddSubgroup) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (QuotientAddGroup.mk' H.toAddSubgroup (Additive.ofMul x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp }
  let e : Additive A ⧸ H.toAddSubgroup ≃+ Additive (A ⧸ H) :=
    { toFun := QuotientAddGroup.lift H.toAddSubgroup toQ fun x hx ↦
        congrArg Additive.ofMul ((QuotientGroup.eq_one_iff (Additive.toMul x)).mpr hx)
      invFun := fun q ↦ Additive.ofMul
        (QuotientGroup.lift H toQ_inv_mul (fun x hx ↦ by
          have hmem : Additive.ofMul x ∈ H.toAddSubgroup := hx
          exact congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).mpr hmem))
          (Additive.toMul q))
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup q; rfl
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H (Additive.toMul q); rfl
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup y
        simp [toQ] }
  have : AddGroup.FG (Additive A ⧸ H.toAddSubgroup) :=
    IsAddFG.of_surjective e.symm.toAddMonoidHom e.symm.surjective
  have hPureAdd : H.toAddSubgroup.IsPure := fun m g hg ↦ hH m g hg
  obtain ⟨r, hr⟩ := hPureAdd.isRetract_of_fg_quotient
  refine ⟨
    { toFun := fun a ↦ ⟨Additive.toMul (r (Additive.ofMul a)).val, (r (Additive.ofMul a)).property⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp }, ?_⟩
  ext h
  exact congrArg (fun z : H.toAddSubgroup ↦ Additive.toMul (z : Additive A))
    (DFunLike.congr_fun hr ⟨Additive.ofMul (h : A), h.property⟩)

/-- Every verbally closed subgroup `H ≤ A` of a commutative group `A` with finitely generated
quotient `A ⧸ H` is a retract of `A`. -/
theorem IsVerballyClosed.isRetract_of_fg_quotient_abelian {A : Type*} [CommGroup A]
    {H : Subgroup A} (hH : H.IsVerballyClosed) [Group.FG (A ⧸ H)] : H.IsRetract :=
  hH.isPure.isRetract_of_fg_quotient

/-- **Main splitting theorem for finitely generated abelian groups**: in any finitely generated
abelian group `A`, every verbally closed subgroup `H ≤ A` is a retract of `A`. -/
theorem IsVerballyClosed.isRetract_of_fg_abelian {A : Type*} [CommGroup A] [Group.FG A]
    {H : Subgroup A} (hH : H.IsVerballyClosed) : H.IsRetract :=
  hH.isRetract_of_fg_quotient_abelian

/-- Equivalence of all closedness and retract properties in a finitely generated abelian group. -/
theorem isVerballyClosed_tfae_of_fg_abelian {A : Type*} [CommGroup A] [Group.FG A]
    (H : Subgroup A) :
    List.TFAE [H.IsRetract, H.IsInfAlgebraicallyClosed, H.IsRelAlgebraicallyClosed,
      H.IsVerballyClosed, H.IsPure] := by
  tfae_have 1 → 2 := IsRetract.isInfAlgebraicallyClosed
  tfae_have 2 → 3 := IsInfAlgebraicallyClosed.isRelAlgebraicallyClosed
  tfae_have 3 → 4 := IsRelAlgebraicallyClosed.isVerballyClosed
  tfae_have 4 → 5 := IsVerballyClosed.isPure
  tfae_have 5 → 1 := fun hP ↦ (isVerballyClosed_iff_isPure.mpr hP).isRetract_of_fg_abelian
  tfae_finish

end Subgroup

/-! ### 3. Mazhuga's Theorem and KMM Combination -/

namespace CommGroup

open scoped commutatorElement

/-- **Mazhuga's Theorem**: every abelian group `H : Type u` is strongly verbally closed
(`Group.IsStronglyVerballyClosed H`): whenever `ι : H →* G` is injective and verbally closed into
an arbitrary (possibly nonabelian) group `G`, `ι` is relatively algebraically closed. -/
theorem isStronglyVerballyClosed (H : Type u) [CommGroup H] :
    Group.IsStronglyVerballyClosed H := by
  intro G _ ι hι hvc n S _ ⟨v, hv⟩
  let K : Subgroup G := ι.range ⊔ Subgroup.closure (Set.range v)
  let ιK : H →* K := ι.codRestrict K fun h ↦ Subgroup.mem_sup_left ⟨h, rfl⟩
  let A := Group.Abelianization K
  let j : H →* A := Group.Abelianization.of.comp ιK
  have hj_inj : Function.Injective j := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro h hh
    rw [MonoidHom.mem_ker] at hh
    change Group.Abelianization.of (ιK h) = 1 at hh
    rw [Group.Abelianization.of_eq_one_iff] at hh
    have hKsub : (_root_.commutator K).map K.subtype ≤ _root_.commutator G := by
      rw [Subgroup.map_subtype_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hcommG : ι h ∈ _root_.commutator G := hKsub ⟨ιK h, hh, rfl⟩
    have hvc_range : ι.range.IsVerballyClosed :=
      (MonoidHom.isVerballyClosed_iff_range hι).mp hvc
    have hmem : (⟨ι h, ⟨h, rfl⟩⟩ : ι.range) ∈ (_root_.commutator G).comap ι.range.subtype :=
      hcommG
    rw [hvc_range.comap_commutator_eq, commutator_eq_bot ι.range, Subgroup.mem_bot] at hmem
    exact hι ((Subtype.ext_iff.mp hmem).trans (map_one ι).symm)
  have hj_vc : j.IsVerballyClosed := by
    intro r w h ⟨q, hq⟩
    have hsurj : Function.Surjective (Group.Abelianization.of : K →* A) :=
      QuotientGroup.mk_surjective
    choose k hk using fun i ↦ hsurj (q i)
    have hk_eq : Group.Abelianization.of (FreeGroup.evalWord w k * (ιK h)⁻¹) = 1 := by
      rw [map_mul, map_inv, FreeGroup.map_evalWord Group.Abelianization.of w k]
      change FreeGroup.evalWord w (fun i ↦ Group.Abelianization.of (k i)) * (j h)⁻¹ = 1
      have h2 : (fun i ↦ Group.Abelianization.of (k i)) = q := funext hk
      rw [h2, hq, mul_inv_cancel]
    rw [Group.Abelianization.of_eq_one_iff] at hk_eq
    have hKsub : (_root_.commutator K).map K.subtype ≤ _root_.commutator G := by
      rw [Subgroup.map_subtype_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hcG : K.subtype (FreeGroup.evalWord w k * (ιK h)⁻¹) ∈ _root_.commutator G :=
      hKsub ⟨_, hk_eq, rfl⟩
    obtain ⟨m, p, hpeq⟩ := Subgroup.exists_commutator_list_prod hcG
    let pairWord : FreeGroup (Fin r ⊕ Fin m × Fin 2) :=
      (List.ofFn fun i : Fin m ↦
        ⁅(FreeGroup.of (Sum.inr (i, (0 : Fin 2))) : FreeGroup (Fin r ⊕ Fin m × Fin 2)),
          FreeGroup.of (Sum.inr (i, 1))⁆).prod
    let W : FreeGroup (Fin r ⊕ Fin m × Fin 2) :=
      pairWord⁻¹ * FreeGroup.map Sum.inl w
    let gFull : Fin r ⊕ Fin m × Fin 2 → G :=
      Sum.elim (fun i ↦ (k i : G)) (fun q ↦ if q.2 = 0 then (p q.1).1 else (p q.1).2)
    have hWG : FreeGroup.evalWord W gFull = ι h := by
      have h1 : FreeGroup.evalWord (FreeGroup.map Sum.inl w) gFull =
          K.subtype (FreeGroup.evalWord w k) := by
        have hlift : (FreeGroup.lift gFull).comp (FreeGroup.map Sum.inl) =
            K.subtype.comp (FreeGroup.lift k) := FreeGroup.ext_hom _ _ fun i ↦ by simp [gFull]
        simpa [FreeGroup.evalWord_def, FreeGroup.map_evalWord] using DFunLike.congr_fun hlift w
      have h2 : FreeGroup.evalWord pairWord gFull =
          (List.ofFn fun i : Fin m ↦ ⁅(p i).1, (p i).2⁆).prod := by
        simp [pairWord, FreeGroup.evalWord_def, map_list_prod, List.map_ofFn, Function.comp_def,
          gFull]
      dsimp only [W]
      rw [FreeGroup.evalWord_mul, FreeGroup.evalWord_inv, h1, h2, hpeq, map_mul, map_inv,
        mul_inv_rev, inv_inv]
      change (K.subtype (ιK h) * (K.subtype (FreeGroup.evalWord w k))⁻¹) *
        K.subtype (FreeGroup.evalWord w k) = _
      simp [ιK]
    have hvc_type := (MonoidHom.isVerballyClosed_iff_range hι).mp hvc
    obtain ⟨hFull, hhFull⟩ := hvc_type.exists_evalWord_eq W ⟨ι h, h, rfl⟩ ⟨gFull, hWG⟩
    refine ⟨fun i ↦ (MonoidHom.ofInjective hι).symm (hFull (Sum.inl i)), ?_⟩
    have hW_H : FreeGroup.evalWord W hFull =
        FreeGroup.evalWord (FreeGroup.map Sum.inl w) hFull := by
      have hprod1 : FreeGroup.evalWord pairWord hFull = 1 := by
        simp only [pairWord, FreeGroup.evalWord_def, map_list_prod, List.map_ofFn]
        refine List.prod_eq_one fun y hy ↦ ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        have hc : ⁅hFull (Sum.inr (i, 0)), hFull (Sum.inr (i, 1))⁆ = 1 := by
          apply Subtype.ext
          obtain ⟨a, ha⟩ := (hFull (Sum.inr (i, 0))).property
          obtain ⟨b, hb⟩ := (hFull (Sum.inr (i, 1))).property
          simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one,
            ← ha, ← hb]
          rw [← map_mul, ← map_inv, ← map_inv, ← map_mul, ← map_mul, mul_comm a b,
            mul_inv_cancel_right, mul_inv_cancel, map_one]
        simpa [Function.comp_def] using hc
      dsimp only [W]
      rw [FreeGroup.evalWord_mul, FreeGroup.evalWord_inv, hprod1, inv_one, one_mul]
    have hval := congrArg (MonoidHom.ofInjective hι).symm (hhFull.symm.trans hW_H)
    have hleft : (MonoidHom.ofInjective hι).symm ⟨ι h, h, rfl⟩ = h :=
      (MonoidHom.ofInjective hι).symm_apply_apply h
    have hcomp : FreeGroup.evalWord (FreeGroup.map Sum.inl w) hFull =
        FreeGroup.evalWord w (hFull ∘ Sum.inl) := by
      have hlift : (FreeGroup.lift hFull).comp (FreeGroup.map Sum.inl) =
          FreeGroup.lift (hFull ∘ Sum.inl) :=
        FreeGroup.ext_hom _ _ fun _ ↦ by simp [FreeGroup.map.of, FreeGroup.lift_apply_of]
      exact DFunLike.congr_fun hlift w
    rw [hleft, hcomp] at hval
    exact (FreeGroup.map_evalWord (MonoidHom.ofInjective hι).symm.toMonoidHom w
      (hFull ∘ Sum.inl)).symm.trans hval.symm
  have hQ_fg : Group.FG (A ⧸ j.range) := by
    classical
    let ψ : K →* A ⧸ j.range := (QuotientGroup.mk' j.range).comp Group.Abelianization.of
    let gen : Fin n → A ⧸ j.range := fun i ↦
      ψ ⟨v i, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)⟩
    refine Group.isMulFG_iff.mpr ⟨Finset.univ.image gen, ?_⟩
    rw [eq_top_iff]
    rintro q _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective j.range q
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective a
    change ψ k ∈ Subgroup.closure (Finset.univ.image gen : Set (A ⧸ j.range))
    let P : (x : G) → x ∈ K → Prop := fun x hx ↦
      ψ ⟨x, hx⟩ ∈ Subgroup.closure (Finset.univ.image gen : Set (A ⧸ j.range))
    have hk_sup : (k : G) ∈ Subgroup.closure ((ι.range : Set G) ∪
        (Subgroup.closure (Set.range v) : Set G)) := by
      have hk2 : (k : G) ∈ ι.range ⊔ Subgroup.closure (Set.range v) := k.property
      rwa [Subgroup.sup_eq_closure] at hk2
    have hclosure_le : Subgroup.closure ((ι.range : Set G) ∪
        (Subgroup.closure (Set.range v) : Set G)) ≤ K := by
      dsimp only [K]; rw [Subgroup.sup_eq_closure]
    change P k.val k.property
    refine Subgroup.closure_induction (p := fun x hx ↦ P x (hclosure_le hx)) ?_ ?_ ?_ ?_ hk_sup
    · rintro y (hy1 | hy2)
      · obtain ⟨h₀, rfl⟩ := hy1
        have ha_one : ψ ⟨ι h₀, Subgroup.mem_sup_left ⟨h₀, rfl⟩⟩ = 1 := by
          change QuotientGroup.mk' j.range (j h₀) = 1
          exact (QuotientGroup.eq_one_iff _).mpr ⟨h₀, rfl⟩
        change ψ ⟨ι h₀, _⟩ ∈ _
        rw [ha_one]
        exact Subgroup.one_mem _
      · refine Subgroup.closure_induction (p := fun b hb ↦ P b (Subgroup.mem_sup_right hb))
          ?_ ?_ ?_ ?_ hy2
        · rintro _ ⟨i, rfl⟩
          exact Subgroup.subset_closure
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem gen (Finset.mem_univ i)))
        · change ψ 1 ∈ _; rw [map_one]; exact Subgroup.one_mem _
        · intro x y hx hy ihx ihy
          have hmul' : (⟨x * y, Subgroup.mem_sup_right (Subgroup.mul_mem _ hx hy)⟩ : K) =
              ⟨x, Subgroup.mem_sup_right hx⟩ * ⟨y, Subgroup.mem_sup_right hy⟩ := rfl
          change ψ ⟨x * y, _⟩ ∈ _
          rw [hmul', map_mul]
          exact Subgroup.mul_mem _ ihx ihy
        · intro x hx ihx
          have hinv' : (⟨x⁻¹, Subgroup.mem_sup_right (Subgroup.inv_mem _ hx)⟩ : K) =
              (⟨x, Subgroup.mem_sup_right hx⟩ : K)⁻¹ := rfl
          change ψ ⟨x⁻¹, _⟩ ∈ _
          rw [hinv', map_inv]
          exact Subgroup.inv_mem _ ihx
    · change ψ 1 ∈ _; rw [map_one]; exact Subgroup.one_mem _
    · intro x y hx hy ihx ihy
      have hxK : x ∈ K := hclosure_le hx
      have hyK : y ∈ K := hclosure_le hy
      have hmul' : (⟨x * y, Subgroup.mul_mem _ hxK hyK⟩ : K) =
          ⟨x, hxK⟩ * ⟨y, hyK⟩ := rfl
      change ψ ⟨x * y, _⟩ ∈ _
      rw [hmul', map_mul]
      exact Subgroup.mul_mem _ ihx ihy
    · intro x hx ihx
      have hxK : x ∈ K := hclosure_le hx
      have hinv' : (⟨x⁻¹, Subgroup.inv_mem _ hxK⟩ : K) = (⟨x, hxK⟩ : K)⁻¹ := rfl
      change ψ ⟨x⁻¹, _⟩ ∈ _
      rw [hinv', map_inv]
      exact Subgroup.inv_mem _ ihx
  have hj_range_vc : j.range.IsVerballyClosed :=
    (MonoidHom.isVerballyClosed_iff_range hj_inj).mp hj_vc
  obtain ⟨rA, hrA⟩ := Subgroup.IsVerballyClosed.isRetract_of_fg_quotient_abelian hj_range_vc
  obtain ⟨r, hr⟩ := (MonoidHom.isRetract_iff_range hj_inj).mpr ⟨rA, hrA⟩
  let ρ : K →* H := r.comp Group.Abelianization.of
  have hρ : ρ.comp ιK = MonoidHom.id H := by rw [MonoidHom.comp_assoc]; exact hr
  let vK : Fin n → K := fun i ↦ ⟨v i, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)⟩
  refine ⟨ρ ∘ vK, mem_V.mpr fun s hs ↦ ?_⟩
  have heq1 : K.subtype (eval ιK vK s) = eval ι v s :=
    DFunLike.congr_fun (MonoidHom.comp_eval K.subtype (ι := ιK) (v := vK)) s
  have heq2 : eval ιK vK s = 1 :=
    K.subtype_injective ((heq1.trans (mem_V.mp hv s hs)).trans (map_one K.subtype).symm)
  have hcomp3 : ρ.comp (eval ιK vK) = eval (.id H) (ρ ∘ vK) := by
    rw [MonoidHom.comp_eval, hρ]
  have heq3 : eval (.id H) (ρ ∘ vK) s = ρ (eval ιK vK s) :=
    (DFunLike.congr_fun hcomp3 s).symm
  rw [heq3, heq2, map_one]

end CommGroup

namespace MonoidHom

/-- Combining Mazhuga's theorem, downward Löwenheim–Skolem, and KMM's criterion: every
injective verbally closed homomorphism from an abelian group `H : Type u` into any finitely
generated (possibly nonabelian) group `G : Type v` is a retract. -/
theorem IsVerballyClosed.isRetract_of_fg_comm {H : Type u} {G : Type v} [CommGroup H] [Group G]
    [Group.FG G] {ι : H →* G} (hι : Function.Injective ι) (hvc : ι.IsVerballyClosed) :
    ι.IsRetract := by
  have hrac : ι.IsRelAlgebraicallyClosed :=
    (CommGroup.isStronglyVerballyClosed H).isRelAlgebraicallyClosed_of_inj ι hι hvc
  have hrac_range : ι.range.IsRelAlgebraicallyClosed :=
    (isRelAlgebraicallyClosed_iff_range hι).mp hrac
  let e : H ≃* ι.range := MonoidHom.ofInjective hι
  have hEN_H : IsEquationallyNoetherian e.symm.toMonoidHom :=
    isEquationallyNoetherian_of_commGroup e.symm.toMonoidHom
  have hEN : IsEquationallyNoetherian (MonoidHom.id ι.range) :=
    hEN_H.of_injective ⟨e.symm.toMonoidHom, fun _ ↦ rfl⟩ e.symm.injective
  exact (isRetract_iff_range hι).mpr
    (hrac_range.isRetract_of_isEquationallyNoetherian_of_fg hEN)

end MonoidHom
