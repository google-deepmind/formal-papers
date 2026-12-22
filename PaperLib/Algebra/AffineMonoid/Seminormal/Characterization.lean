module

public import PaperLib.Algebra.AffineMonoid.Seminormal.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Swan's Characterizations of Seminormality and Separating Witnesses

This module establishes Swan's three-way `List.TFAE` characterization of seminormality (via
`(2, 3)`-multiples, asymptotic saturation, and coprime multiples), idempotence of
`asymptoticSaturation` and seminormality of `AddCommMonoid.seminormalization`, intrinsic
cancellative characterizations and permanence of seminormality under products and faces, and the
strict hierarchy `ℕ × ℕ`, the Whitney pinch-point monoid `AffineAddMonoid.whitneySubmonoid`, and
the numerical cusp monoid `AffineAddMonoid.cuspSubmonoid` separating normal, seminormal, and
general pointed affine monoids.

## Main declarations

- `asymptotic_nsmul_mem_mrange_iff_coprime`, `two_three_nsmul_mem_mrange_iff_asymptotic`,
  `two_three_nsmul_mem_mrange_iff_coprime`, `isSeminormalAddMonoid_iff_asymptotic`,
  `isSeminormalAddMonoid_iff_seminormalization_eq_mrange`, `isSeminormalAddMonoid_iff_coprime`,
  `isSeminormalAddMonoid_tfae`: Swan's three-way characterization of seminormality.
- `IsNormalMonoid.isSeminormalMonoid`, `Submonoid.asymptoticSaturation_idem`,
  `AddCommMonoid.mrange_of_le_seminormalization`,
  `AddCommMonoid.seminormalization_le_normalization`, `AddSubmonoid.isSeminormalAddMonoid_iff`,
  `AddCommMonoid.isSeminormalAddMonoid_seminormalization`: closure properties and idempotence of
  asymptotic saturation and seminormalization.
- `isSeminormalMonoid_iff_of_isCancelMul`, `Pi.isSeminormalMonoid`, `Prod.isSeminormalMonoid`,
  `Submonoid.MulSaturated.isSeminormalMonoid`: intrinsic characterization and permanence of
  seminormality.
- `AffineAddMonoid.isNormalAddMonoid_nat_prod_nat`, `AffineAddMonoid.dim_nat_prod_nat`,
  `AffineAddMonoid.whitneySubmonoid`, `AffineAddMonoid.mem_whitneySubmonoid_iff`,
  `AffineAddMonoid.dim_whitneySubmonoid`, `AffineAddMonoid.isSeminormalAddMonoid_whitneySubmonoid`,
  `AffineAddMonoid.not_isNormalAddMonoid_whitneySubmonoid`,
  `AffineAddMonoid.not_isSeminormalAddMonoid_cuspSubmonoid`,
  `AffineAddMonoid.not_isNormalAddMonoid_cuspSubmonoid`: separating examples.
-/

@[expose] public section

open Algebra Function

/-! ### Swan's Characterizations of Seminormality and Idempotence of Seminormalization -/

section SeminormalTFAE

private lemma grothendieck_addLift_of {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (m : M) : GrothendieckAddGroup.lift f (GrothendieckAddGroup.of m) = f m :=
  DFunLike.congr_fun ((GrothendieckAddGroup.lift_symm_apply _).symm.trans
    (GrothendieckAddGroup.lift.symm_apply_apply f)) m

private lemma grothendieck_addHom_ext {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    {f g : GrothendieckAddGroup M →+ G}
    (h : ∀ m : M, f (GrothendieckAddGroup.of m) = g (GrothendieckAddGroup.of m)) : f = g :=
  GrothendieckAddGroup.lift.symm.injective (AddMonoidHom.ext h)

@[to_additive submonoid_eventually_nsmul_mem_of_two_three]
private lemma submonoid_eventually_pow_mem_of_sq_cube {G : Type*} [CommMonoid G] (S : Submonoid G)
    (h23 : ∀ y : G, y ^ 2 ∈ S → y ^ 3 ∈ S → y ∈ S) {x : G}
    (hx : ∃ N : ℕ, ∀ n ≥ N, x ^ n ∈ S) : x ∈ S := by
  obtain ⟨N, hN⟩ := hx
  have hdesc : ∀ d k : ℕ, 1 ≤ k → (∀ n ≥ k + d, x ^ n ∈ S) → x ^ k ∈ S := by
    intro d; induction d with
    | zero => exact fun k _ hk ↦ hk k (by omega)
    | succ d ih =>
      intro k hk1 hall
      have hpow_step : ∀ m ≥ k + 1, x ^ m ∈ S := fun m hm ↦ by
        by_cases hmd : m ≥ k + 1 + d
        · exact hall m (by omega)
        · exact ih m (by omega) fun n hn ↦ hall n (by omega)
      exact h23 (x ^ k) (by rw [← pow_mul]; exact hpow_step (k * 2) (by omega))
        (by rw [← pow_mul]; exact hpow_step (k * 3) (by omega))
  simpa only [pow_one] using hdesc N 1 le_rfl fun n hn ↦ hN n (by omega)

private lemma exists_nat_linear_comb_of_coprime {a b n : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a)
    (hb : 0 < b) (hn : a * b ≤ n) : ∃ r s : ℕ, n = r * a + s * b := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b; rwa [hab.gcd_eq_one, Nat.cast_one] at h
  let u : ℤ := (n : ℤ) * Nat.gcdA a b
  let rInt : ℤ := u % (b : ℤ); let q : ℤ := u / (b : ℤ)
  have hb_int : (0 : ℤ) < b := Int.natCast_pos.mpr hb
  have hr_nonneg : 0 ≤ rInt := Int.emod_nonneg u hb_int.ne'
  have hr_lt : rInt < b := Int.emod_lt_of_pos u hb_int
  have hdiv : (b : ℤ) * q + rInt = u := Int.mul_ediv_add_emod u b
  let sInt : ℤ := (a : ℤ) * q + (n : ℤ) * Nat.gcdB a b
  have hlin : (n : ℤ) = rInt * a + sInt * b := by
    calc
      (n : ℤ) = (n : ℤ) * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) := by
        rw [← hbez, mul_one]
      _ = ((b : ℤ) * q + rInt) * a + (n : ℤ) * Nat.gcdB a b * b := by
        rw [hdiv]; dsimp only [u]; ring
      _ = rInt * a + sInt * b := by dsimp only [sInt]; ring
  have hs_nonneg : 0 ≤ sInt := by
    have hra : rInt * (a : ℤ) ≤ ((b : ℤ) - 1) * a :=
      mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg a)
    have hab_le : (a : ℤ) * b ≤ n := by exact_mod_cast hn
    have ha_int : (0 : ℤ) < a := Int.natCast_pos.mpr ha
    exact le_of_lt (pos_of_mul_pos_left (by nlinarith : 0 < sInt * b) hb_int.le)
  refine ⟨rInt.toNat, sInt.toNat, Nat.cast_injective (R := ℤ) ?_⟩
  push_cast; rw [Int.toNat_of_nonneg hr_nonneg, Int.toNat_of_nonneg hs_nonneg, ← hlin]

private lemma submonoid_coprime_nsmul_mem_of_asymptotic {G : Type*} [AddCommMonoid G]
    (S : AddSubmonoid G) (hasat : ∀ y : G, (∃ N : ℕ, ∀ n ≥ N, n • y ∈ S) → y ∈ S) {x : G}
    {a b : ℕ} (hab : Nat.Coprime a b) (ha : a • x ∈ S) (hb : b • x ∈ S) : x ∈ S := by
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · simpa [Nat.coprime_zero_left b |>.mp hab] using hb
  · rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · simpa [Nat.coprime_zero_right a |>.mp hab] using ha
    · refine hasat x ⟨a * b, fun n hn ↦ ?_⟩
      obtain ⟨r, s, rfl⟩ := exists_nat_linear_comb_of_coprime hab hapos hbpos hn
      rw [add_nsmul, mul_nsmul', mul_nsmul']; exact add_mem (nsmul_mem ha r) (nsmul_mem hb s)

/-- Equivalence between asymptotic saturation and Swan's coprime-multiple condition. -/
theorem asymptotic_nsmul_mem_mrange_iff_coprime (M : Type*) [AddCommMonoid M] :
    (∀ x : GrothendieckAddGroup M,
        (∃ N : ℕ, ∀ n ≥ N, n • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) ↔
      ∀ (x : GrothendieckAddGroup M) (a b : ℕ), Nat.Coprime a b →
        a • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        b • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := by
  refine ⟨fun h x a b hab ha hb ↦ submonoid_coprime_nsmul_mem_of_asymptotic _ h hab ha hb,
    fun h x ⟨N, hN⟩ ↦ ?_⟩
  have hcop : Nat.Coprime (N + 1) (N + 2) := by
    rw [show N + 2 = (N + 1) + 1 by omega]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (N + 1))
  exact h x (N + 1) (N + 2) hcop (hN (N + 1) (by omega)) (hN (N + 2) (by omega))

/-- Equivalence between `(2, 3)`-multiples and asymptotic saturation in `GrothendieckAddGroup M`. -/
theorem two_three_nsmul_mem_mrange_iff_asymptotic (M : Type*) [AddCommMonoid M] :
    (∀ x : GrothendieckAddGroup M,
        2 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        3 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) ↔
      ∀ x : GrothendieckAddGroup M,
        (∃ N : ℕ, ∀ n ≥ N, n • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of :=
  ⟨fun h x hx ↦ submonoid_eventually_nsmul_mem_of_two_three _ h hx, fun h x h2 h3 ↦
    submonoid_coprime_nsmul_mem_of_asymptotic _ h (by decide : Nat.Coprime 2 3) h2 h3⟩

/-- Equivalence between `(2, 3)`-multiples and coprime multiples in `GrothendieckAddGroup M`. -/
theorem two_three_nsmul_mem_mrange_iff_coprime (M : Type*) [AddCommMonoid M] :
    (∀ x : GrothendieckAddGroup M,
        2 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        3 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) ↔
      ∀ (x : GrothendieckAddGroup M) (a b : ℕ), Nat.Coprime a b →
        a • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        b • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of :=
  (two_three_nsmul_mem_mrange_iff_asymptotic M).trans (asymptotic_nsmul_mem_mrange_iff_coprime M)

/-- `M` is seminormal iff its Grothendieck image is asymptotically saturated. -/
theorem isSeminormalAddMonoid_iff_asymptotic (M : Type*) [AddCommMonoid M] :
    IsSeminormalAddMonoid M ↔ ∀ x : GrothendieckAddGroup M,
      (∃ N : ℕ, ∀ n ≥ N, n • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) →
        x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of :=
  (isSeminormalAddMonoid_iff M).trans (two_three_nsmul_mem_mrange_iff_asymptotic M)

/-- `M` is seminormal iff `seminormalization M = AddMonoidHom.mrange GrothendieckAddGroup.of`. -/
theorem isSeminormalAddMonoid_iff_seminormalization_eq_mrange (M : Type*) [AddCommMonoid M] :
    IsSeminormalAddMonoid M ↔
      AddCommMonoid.seminormalization M = AddMonoidHom.mrange GrothendieckAddGroup.of := by
  rw [isSeminormalAddMonoid_iff_asymptotic]
  exact ⟨fun h ↦ le_antisymm (fun x hx ↦ h x hx) (AddSubmonoid.le_asymptoticSaturation _),
    fun h x hx ↦ h ▸ hx⟩

/-- Swan's coprime characterization of `IsSeminormalAddMonoid M`. -/
theorem isSeminormalAddMonoid_iff_coprime (M : Type*) [AddCommMonoid M] :
    IsSeminormalAddMonoid M ↔ ∀ (x : GrothendieckAddGroup M) (a b : ℕ), Nat.Coprime a b →
      a • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
      b • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of :=
  (isSeminormalAddMonoid_iff M).trans (two_three_nsmul_mem_mrange_iff_coprime M)

/-- Swan's three-way characterization (`List.TFAE`) of seminormality. -/
theorem isSeminormalAddMonoid_tfae (M : Type*) [AddCommMonoid M] : [∀ x : GrothendieckAddGroup M,
        2 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        3 • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of,
      ∀ x : GrothendieckAddGroup M,
        (∃ N : ℕ, ∀ n ≥ N, n • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of) →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of,
      ∀ (x : GrothendieckAddGroup M) (a b : ℕ), Nat.Coprime a b →
        a • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
        b • x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of →
          x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of].TFAE := by
  tfae_have 1 ↔ 2 := two_three_nsmul_mem_mrange_iff_asymptotic M
  tfae_have 2 ↔ 3 := asymptotic_nsmul_mem_mrange_iff_coprime M
  tfae_finish

namespace IsNormalMonoid

/-- Every normal commutative monoid is seminormal. -/
@[to_additive /-- Every normal additive commutative monoid is seminormal. -/]
instance (priority := 100) toIsSeminormalMonoid {M : Type*} [CommMonoid M]
    [IsNormalMonoid M] : IsSeminormalMonoid M where
  mem_mrange_of_sq_and_cube_mem h2 _ :=
    mem_mrange_of_pow_mem (by decide : 0 < 2) h2

end IsNormalMonoid

/-- Every normal commutative monoid is seminormal. -/
@[to_additive /-- Every normal additive commutative monoid is seminormal. -/]
theorem IsNormalMonoid.isSeminormalMonoid {M : Type*} [CommMonoid M] [IsNormalMonoid M] :
    IsSeminormalMonoid M := inferInstance

/-- Asymptotic saturation of submonoids is idempotent. -/
@[to_additive (attr := simp) /-- Asymptotic saturation of additive submonoids is idempotent. -/]
theorem Submonoid.asymptoticSaturation_idem {G : Type*} [CommMonoid G] (S : Submonoid G) :
    S.asymptoticSaturation.asymptoticSaturation = S.asymptoticSaturation := by
  refine le_antisymm (fun x hx ↦ ?_) S.asymptoticSaturation.le_asymptoticSaturation
  refine submonoid_eventually_pow_mem_of_sq_cube S.asymptoticSaturation ?_ hx
  intro y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩; let B : ℕ := max N₁ N₂ + 1
  refine ⟨5 * B + 3, fun n hn ↦ ?_⟩
  by_cases heven : (n - 3 * B) % 2 = 0
  · let u : ℕ := (n - 3 * B) / 2
    rw [show n = 2 * u + 3 * B by omega, pow_add, pow_mul, pow_mul]
    exact mul_mem (h₁ u (by omega)) (h₂ B (by omega))
  · let u : ℕ := (n - 3 * (B + 1)) / 2
    rw [show n = 2 * u + 3 * (B + 1) by omega, pow_add, pow_mul, pow_mul]
    exact mul_mem (h₁ u (by omega)) (h₂ (B + 1) (by omega))

/-- The canonical Grothendieck image of `M` is contained in `AddCommMonoid.seminormalization M`. -/
theorem AddCommMonoid.mrange_of_le_seminormalization (M : Type*) [AddCommMonoid M] :
    AddMonoidHom.mrange (GrothendieckAddGroup.of (M := M)) ≤ AddCommMonoid.seminormalization M :=
  AddSubmonoid.le_asymptoticSaturation _

/-- `AddCommMonoid.seminormalization M` is contained in `AddCommMonoid.normalization M`. -/
theorem AddCommMonoid.seminormalization_le_normalization (M : Type*) [AddCommMonoid M] :
    AddCommMonoid.seminormalization M ≤ AddCommMonoid.normalization M :=
  AddSubmonoid.asymptoticSaturation_le_nsmulSaturation _

/-- An additive submonoid `S` of an abelian group `G` is seminormal if and only if
`S.asymptoticSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S`. -/
theorem AddSubmonoid.isSeminormalAddMonoid_iff {G : Type*} [AddCommGroup G] (S : AddSubmonoid G) :
    IsSeminormalAddMonoid S ↔
      S.asymptoticSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid = S := by
  rw [isSeminormalAddMonoid_iff_asymptotic]
  constructor
  · intro h; refine le_antisymm ?_ (le_inf S.le_asymptoticSaturation fun x hx ↦
      AddSubgroup.subset_closure hx)
    rintro g ⟨⟨N, hN⟩, hg_cl⟩; let x := S.grothendieckAddGroupEquiv.symm ⟨g, hg_cl⟩
    have hx : x ∈ AddMonoidHom.mrange GrothendieckAddGroup.of := h x ⟨N, fun n hn ↦ by
      rw [S.grothendieckAddGroupEquiv_mem_mrange_iff, map_nsmul]; simpa [x] using hN n hn⟩
    simpa [x] using S.grothendieckAddGroupEquiv_mem_mrange_iff.mp hx
  · intro h x ⟨N, hN⟩; rw [S.grothendieckAddGroupEquiv_mem_mrange_iff]
    have hmem : ((S.grothendieckAddGroupEquiv x : AddSubgroup.closure (S : Set G)) : G) ∈
        S.asymptoticSaturation ⊓ (AddSubgroup.closure (S : Set G)).toAddSubmonoid :=
      ⟨⟨N, fun n hn ↦ by
        have hnx := S.grothendieckAddGroupEquiv_mem_mrange_iff.mp (hN n hn)
        rwa [map_nsmul] at hnx⟩, (S.grothendieckAddGroupEquiv x).property⟩
    rwa [h] at hmem

namespace AddCommMonoid

/-- For every additive commutative monoid `M`, `AddCommMonoid.seminormalization M` is seminormal.
-/
instance instIsSeminormalAddMonoidSeminormalization (M : Type*) [AddCommMonoid M] :
    IsSeminormalAddMonoid (seminormalization M) := by
  rw [AddSubmonoid.isSeminormalAddMonoid_iff,
    AddSubgroup.closure_eq_top_of_mrange_grothendieckOf_le
      (mrange_of_le_seminormalization M),
    AddSubgroup.top_toAddSubmonoid, inf_top_eq, seminormalization_def,
    AddSubmonoid.asymptoticSaturation_idem]

end AddCommMonoid

/-- The seminormalization `AddCommMonoid.seminormalization M` is seminormal. -/
theorem AddCommMonoid.isSeminormalAddMonoid_seminormalization (M : Type*) [AddCommMonoid M] :
    IsSeminormalAddMonoid (AddCommMonoid.seminormalization M) := inferInstance

/-- Intrinsic cancellative characterization of seminormality. -/
@[to_additive /-- Intrinsic cancellative characterization of additive seminormality. -/]
theorem isSeminormalMonoid_iff_of_isCancelMul {M : Type*} [CommMonoid M] [IsCancelMul M] :
    IsSeminormalMonoid M ↔ ∀ u v : M, u ^ 3 = v ^ 2 → ∃ w : M, u = w ^ 2 ∧ v = w ^ 3 := by
  rw [isSeminormalMonoid_iff]
  constructor
  · intro h u v huv
    let x : GrothendieckGroup M := GrothendieckGroup.of v / GrothendieckGroup.of u
    have hx2 : x ^ 2 = GrothendieckGroup.of u := by
      rw [div_pow, ← map_pow, ← map_pow, ← huv, pow_succ, map_mul, mul_div_cancel_left]
    have hx3 : x ^ 3 = GrothendieckGroup.of v := by rw [pow_succ, hx2, mul_div_cancel]
    obtain ⟨w, hw⟩ := h x ⟨u, hx2.symm⟩ ⟨v, hx3.symm⟩
    exact ⟨w, GrothendieckGroup.of_injective (by rw [map_pow, hw, hx2]),
      GrothendieckGroup.of_injective (by rw [map_pow, hw, hx3])⟩
  · intro h x ⟨u, hu⟩ ⟨v, hv⟩
    have huv : u ^ 3 = v ^ 2 := GrothendieckGroup.of_injective <| by
      rw [map_pow, hu, ← pow_mul, mul_comm 2 3, pow_mul, ← hv, map_pow]
    obtain ⟨w, rfl, rfl⟩ := h u v huv; refine ⟨w, ?_⟩
    rw [show GrothendieckGroup.of w = GrothendieckGroup.of (w ^ 3) / GrothendieckGroup.of (w ^ 2) by
      rw [pow_succ, map_mul, mul_div_cancel_left], hv, hu, pow_succ, mul_div_cancel_left]

namespace Pi

/-- Arbitrary indexed products of seminormal commutative monoids are seminormal. -/
@[to_additive /-- Arbitrary indexed products of seminormal additive commutative monoids are
seminormal. -/]
instance instIsSeminormalMonoid {ι : Type*} {M : ι → Type*} [∀ i, CommMonoid (M i)]
    [∀ i, IsSeminormalMonoid (M i)] : IsSeminormalMonoid (∀ i, M i) where
  mem_mrange_of_sq_and_cube_mem {x} h2 h3 := by
    rw [Algebra.GrothendieckGroup.piEquiv_mem_mrange_iff] at h2 h3 ⊢
    intro i; have hi2 := h2 i; have hi3 := h3 i; rw [map_pow, Pi.pow_apply] at hi2 hi3
    exact IsSeminormalMonoid.mem_mrange_of_sq_and_cube_mem hi2 hi3

end Pi

/-- Arbitrary indexed products of seminormal monoids are seminormal. -/
@[to_additive /-- Arbitrary indexed products of seminormal additive monoids are seminormal. -/]
theorem Pi.isSeminormalMonoid {ι : Type*} {M : ι → Type*} [∀ i, CommMonoid (M i)]
    [∀ i, IsSeminormalMonoid (M i)] : IsSeminormalMonoid (∀ i, M i) := inferInstance

namespace Prod

/-- Binary products of seminormal commutative monoids are seminormal. -/
@[to_additive /-- Binary products of seminormal additive commutative monoids are seminormal. -/]
instance instIsSeminormalMonoid.{u, v} {M : Type u} {N : Type v} [CommMonoid M] [CommMonoid N]
    [IsSeminormalMonoid M] [IsSeminormalMonoid N] : IsSeminormalMonoid (M × N) where
  mem_mrange_of_sq_and_cube_mem {x} h2 h3 := by
    rw [Algebra.GrothendieckGroup.prodEquiv_mem_mrange_iff] at h2 h3 ⊢
    rw [map_pow, pow_fst, pow_snd] at h2 h3
    exact ⟨IsSeminormalMonoid.mem_mrange_of_sq_and_cube_mem h2.1 h3.1,
      IsSeminormalMonoid.mem_mrange_of_sq_and_cube_mem h2.2 h3.2⟩

end Prod

/-- Binary products of seminormal monoids are seminormal. -/
@[to_additive /-- Binary products of seminormal additive monoids are seminormal. -/]
theorem Prod.isSeminormalMonoid {M N : Type*} [CommMonoid M] [CommMonoid N]
    [IsSeminormalMonoid M] [IsSeminormalMonoid N] : IsSeminormalMonoid (M × N) := inferInstance

/-- Multiplicatively saturated submonoids (faces) of cancellative seminormal monoids are seminormal.
-/
@[to_additive /-- Additively saturated submonoids (faces) of cancellative seminormal additive
monoids are seminormal. -/]
theorem Submonoid.MulSaturated.isSeminormalMonoid {M : Type*} [CommMonoid M] [IsCancelMul M]
    [IsSeminormalMonoid M] {F : Submonoid M} (hF : F.MulSaturated) : IsSeminormalMonoid F := by
  let _ : IsCancelMul F := F.subtype_injective.isCancelMul F.subtype (map_mul F.subtype)
  rw [isSeminormalMonoid_iff_of_isCancelMul]; intro u v huv
  obtain ⟨w, hwu, hwv⟩ := (isSeminormalMonoid_iff_of_isCancelMul (M := M)).mp inferInstance u v
    (congrArg Subtype.val huv)
  have hw2 : w * w ∈ F := by rw [← sq, ← hwu]; exact u.property
  exact ⟨⟨w, (hF hw2).1⟩, Subtype.ext hwu, Subtype.ext hwv⟩

end SeminormalTFAE

/-! ### Strict Hierarchy Separating Normal, Seminormal, and General Affine Monoids -/

section SeparatingWitnesses

namespace AffineAddMonoid

/-- `ℕ × ℕ` is a normal additive monoid. -/
theorem isNormalAddMonoid_nat_prod_nat : IsNormalAddMonoid (ℕ × ℕ) := inferInstance

/-- `ℕ × ℕ` is a seminormal additive monoid. -/
theorem isSeminormalAddMonoid_nat_prod_nat : IsSeminormalAddMonoid (ℕ × ℕ) := inferInstance

/-- `ℕ × ℕ` has Grothendieck dimension `2`. -/
theorem dim_nat_prod_nat : dim (ℕ × ℕ) = 2 := by rw [dim_prod, dim_nat]

/-- The Whitney pinch-point monoid `W = ⟨(1, 0), (1, 1), (0, 2)⟩_ℕ ⊆ ℕ × ℕ`. -/
def whitneySubmonoid : AddSubmonoid (ℕ × ℕ) := AddSubmonoid.closure {(1, 0), (1, 1), (0, 2)}

/-- Definitional unfolding of `AffineAddMonoid.whitneySubmonoid`. -/
lemma whitneySubmonoid_def : whitneySubmonoid = AddSubmonoid.closure {(1, 0), (1, 1), (0, 2)} := rfl

/-- Membership in `AffineAddMonoid.whitneySubmonoid` holds if and only if `p.1 = 0` implies
`2 ∣ p.2`. -/
@[simp, grind =]
theorem mem_whitneySubmonoid_iff {p : ℕ × ℕ} : p ∈ whitneySubmonoid ↔ (p.1 = 0 → 2 ∣ p.2) := by
  constructor
  · intro hp
    refine AddSubmonoid.closure_induction (motive := fun q _ ↦ q.1 = 0 → 2 ∣ q.2)
      (fun q hq hq0 ↦ ?_) (fun _ ↦ dvd_zero 2) (fun a b _ _ iha ihb hab0 ↦ ?_) hp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl <;> [simp at hq0; simp at hq0; exact dvd_refl 2]
    · rw [Prod.fst_add] at hab0; rw [Prod.snd_add]; exact dvd_add (iha (by omega)) (ihb (by omega))
  · rcases p with ⟨x, y⟩; intro hxy
    have h10 : ((1, 0) : ℕ × ℕ) ∈ whitneySubmonoid := AddSubmonoid.subset_closure (by simp)
    have h11 : ((1, 1) : ℕ × ℕ) ∈ whitneySubmonoid := AddSubmonoid.subset_closure (by simp)
    have h02 : ((0, 2) : ℕ × ℕ) ∈ whitneySubmonoid := AddSubmonoid.subset_closure (by simp)
    rcases x with _ | m
    · obtain ⟨k, rfl⟩ := hxy rfl
      simpa [Prod.smul_mk, smul_eq_mul, mul_comm] using nsmul_mem h02 k
    · rcases Nat.even_or_odd' y with ⟨k, rfl | rfl⟩
      · rw [show (m + 1, 2 * k) = (m + 1) • ((1, 0) : ℕ × ℕ) + k • ((0, 2) : ℕ × ℕ) by
          ext <;> simp [mul_comm]]
        exact add_mem (nsmul_mem h10 (m + 1)) (nsmul_mem h02 k)
      · rw [show (m + 1, 2 * k + 1) =
          m • ((1, 0) : ℕ × ℕ) + ((1, 1) : ℕ × ℕ) + k • ((0, 2) : ℕ × ℕ) by
            ext <;> [simp; (simp; omega)]]
        exact add_mem (add_mem (nsmul_mem h10 m) h11) (nsmul_mem h02 k)

/-- `whitneySubmonoid` is nontrivial. -/
scoped instance instNontrivialWhitneySubmonoid : Nontrivial whitneySubmonoid :=
  ⟨⟨0, ⟨(1, 0), by simp⟩, by decide⟩⟩

/-- Cancellative additive commutative monoid structure on `whitneySubmonoid`. -/
scoped instance instAddCancelCommMonoidWhitneySubmonoid : AddCancelCommMonoid whitneySubmonoid :=
  { whitneySubmonoid.toAddCommMonoid with add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Finite generation of `whitneySubmonoid`. -/
scoped instance instFGWhitneySubmonoid : AddMonoid.FG whitneySubmonoid := by
  have hset : ({(1, 0), (1, 1), (0, 2)} : Set (ℕ × ℕ)) =
      (({(1, 0), (1, 1), (0, 2)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by simp
  rw [AddMonoid.fg_iff_addSubmonoid_fg, whitneySubmonoid_def, hset]
  exact AddSubmonoid.isAddFG_iff.mpr ⟨{(1, 0), (1, 1), (0, 2)}, rfl⟩

/-- Unique division on `whitneySubmonoid`. -/
scoped instance instHasUniqueDivWhitneySubmonoid : HasUniqueDiv whitneySubmonoid :=
  Function.Injective.hasUniqueDiv whitneySubmonoid.subtype whitneySubmonoid.subtype_injective

/-- `whitneySubmonoid` is an affine additive monoid. -/
theorem isAffineAddMonoid_whitneySubmonoid : IsAffineAddMonoid whitneySubmonoid := inferInstance

/-- `whitneySubmonoid` is pointed (`Subsingleton (AddUnits whitneySubmonoid)`). -/
theorem subsingleton_addUnits_whitneySubmonoid : Subsingleton (AddUnits whitneySubmonoid) :=
  inferInstance

/-- `whitneySubmonoid` has Grothendieck dimension `2`. -/
theorem dim_whitneySubmonoid : dim whitneySubmonoid = 2 := by
  let w10 : whitneySubmonoid := ⟨(1, 0), by simp⟩
  let w11 : whitneySubmonoid := ⟨(1, 1), by simp⟩
  let w02 : whitneySubmonoid := ⟨(0, 2), by simp⟩
  let castHom : whitneySubmonoid →+ ℤ × ℤ :=
    { toFun := fun p ↦ ((p.val.1 : ℤ), (p.val.2 : ℤ)), map_zero' := rfl
      map_add' := fun p q ↦ by ext <;> simp }
  let Φ : GrothendieckAddGroup whitneySubmonoid →+ ℤ × ℤ := GrothendieckAddGroup.lift castHom
  let Ψ : ℤ × ℤ →+ GrothendieckAddGroup whitneySubmonoid :=
    (zmultiplesHom _ (GrothendieckAddGroup.of w10)).coprod
      (zmultiplesHom _ (GrothendieckAddGroup.of w11 - GrothendieckAddGroup.of w10))
  have hΨ_sub : ∀ p : whitneySubmonoid,
      Ψ ((p.val.1 : ℤ), (p.val.2 : ℤ)) = GrothendieckAddGroup.of p := by
    rintro ⟨p, hp⟩
    refine AddSubmonoid.closure_induction
      (motive := fun (q : ℕ × ℕ) (hq : q ∈ whitneySubmonoid) ↦
        Ψ ((q.1 : ℤ), (q.2 : ℤ)) = GrothendieckAddGroup.of ⟨q, hq⟩)
      (fun q hq ↦ ?_) ?_
      (fun a b ha hb iha ihb ↦ by
        rw [show (((a + b).1 : ℤ), ((a + b).2 : ℤ)) =
          ((a.1 : ℤ), (a.2 : ℤ)) + ((b.1 : ℤ), (b.2 : ℤ)) by ext <;> simp,
          map_add, iha, ihb, ← map_add]; rfl) hp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · simp [Ψ, w10]
      · simp [Ψ, w10, w11]
      · have hof := congrArg GrothendieckAddGroup.of
          (Subtype.ext (by decide) : (2 : ℕ) • w11 = (2 : ℕ) • w10 + w02)
        rw [map_nsmul, map_add, map_nsmul] at hof
        simp only [Ψ, AddMonoidHom.coprod_apply, zmultiplesHom_apply, Nat.cast_zero, zero_smul,
          zero_add]
        change (2 : ℕ) • (GrothendieckAddGroup.of w11 - GrothendieckAddGroup.of w10) =
          GrothendieckAddGroup.of w02
        rwa [smul_sub, sub_eq_iff_eq_add']
    · have h0 : (⟨(0 : ℕ × ℕ), AddSubmonoid.zero_mem _⟩ : whitneySubmonoid) = 0 := rfl
      rw [h0]; change Ψ 0 = GrothendieckAddGroup.of 0; rw [map_zero, map_zero]
  have e : GrothendieckAddGroup whitneySubmonoid ≃+ ℤ × ℤ :=
    AddMonoidHom.toAddEquiv Φ Ψ
      (grothendieck_addHom_ext fun p ↦ by
        rw [AddMonoidHom.comp_apply, grothendieck_addLift_of castHom p]; exact hΨ_sub p)
      (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
        have hw10 : Φ (GrothendieckAddGroup.of w10) = (1, 0) := grothendieck_addLift_of castHom w10
        have hw11 : Φ (GrothendieckAddGroup.of w11) = (1, 1) := grothendieck_addLift_of castHom w11
        rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        dsimp only [Ψ, AddMonoidHom.coprod_apply, zmultiplesHom_apply]
        rw [map_add, map_zsmul, map_zsmul, map_sub, hw10, hw11]; ext <;> simp)
  exact e.toIntLinearEquiv.finrank_eq.trans
    ((Module.finrank_prod (R := ℤ) (M := ℤ) (M' := ℤ)).trans (by rw [Module.finrank_self]))

/-- The Whitney pinch-point monoid `whitneySubmonoid` is seminormal. -/
scoped instance instIsSeminormalAddMonoidWhitneySubmonoid :
    IsSeminormalAddMonoid whitneySubmonoid := by
  rw [isSeminormalAddMonoid_iff_of_isCancelAdd]
  rintro ⟨⟨ux, uy⟩, hu⟩ ⟨⟨vx, vy⟩, hv⟩ huv
  have hx : 3 * ux = 2 * vx := by simpa using congrArg (fun p : whitneySubmonoid ↦ p.val.1) huv
  have hy : 3 * uy = 2 * vy := by simpa using congrArg (fun p : whitneySubmonoid ↦ p.val.2) huv
  let wx : ℕ := vx - ux; let wy : ℕ := vy - uy
  have hw_mem : (wx, wy) ∈ whitneySubmonoid := by
    rw [mem_whitneySubmonoid_iff]; intro hwx
    obtain ⟨k, hk⟩ := (mem_whitneySubmonoid_iff.mp hv) (by omega)
    exact ⟨k - wy, by omega⟩
  refine ⟨⟨(wx, wy), hw_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [AddSubmonoidClass.coe_nsmul]
    ext <;> dsimp only [Prod.smul_mk, smul_eq_mul, wx, wy] <;> omega
  · rw [AddSubmonoidClass.coe_nsmul]
    ext <;> dsimp only [Prod.smul_mk, smul_eq_mul, wx, wy] <;> omega

/-- The Whitney pinch-point monoid `whitneySubmonoid` is a seminormal additive monoid. -/
theorem isSeminormalAddMonoid_whitneySubmonoid : IsSeminormalAddMonoid whitneySubmonoid :=
  inferInstance

/-- The Whitney pinch-point monoid `whitneySubmonoid` is not normal. -/
theorem not_isNormalAddMonoid_whitneySubmonoid : ¬ IsNormalAddMonoid whitneySubmonoid := by
  rw [isNormalAddMonoid_iff_of_isCancelAdd]; intro h
  obtain ⟨d, hd⟩ := h ⟨(1, 1), by simp⟩ ⟨(1, 0), by simp⟩ 2 (by decide)
    ⟨⟨(0, 2), by simp⟩, Subtype.ext (by decide)⟩
  have hd1 : d.val.1 = 0 := by
    have hfst := congrArg (fun p : whitneySubmonoid ↦ p.val.1) hd
    change 1 = 1 + d.val.1 at hfst; omega
  have hd2 : d.val.2 = 1 := by
    have hsnd := congrArg (fun p : whitneySubmonoid ↦ p.val.2) hd
    change 1 = 0 + d.val.2 at hsnd; omega
  obtain ⟨k, hk⟩ := (mem_whitneySubmonoid_iff.mp d.property) hd1; omega

/-- The numerical cusp submonoid `cuspSubmonoid = ⟨2, 3⟩_ℕ` is nontrivial. -/
scoped instance instNontrivialCuspSubmonoid : Nontrivial cuspSubmonoid :=
  ⟨⟨0, ⟨2, by simp⟩, by decide⟩⟩

/-- The numerical cusp submonoid `cuspSubmonoid = ⟨2, 3⟩_ℕ` is not seminormal. -/
theorem not_isSeminormalAddMonoid_cuspSubmonoid : ¬ IsSeminormalAddMonoid cuspSubmonoid := by
  rw [isSeminormalAddMonoid_iff_of_isCancelAdd]; intro h
  obtain ⟨w, hwu, _⟩ := h ⟨2, by simp⟩ ⟨3, by simp⟩ (Subtype.ext (by decide))
  have hval : 2 = 2 * w.val := by simpa using congrArg Subtype.val hwu
  exact (mem_cuspSubmonoid_iff.mp w.property) (by omega)

/-- The numerical cusp submonoid `cuspSubmonoid = ⟨2, 3⟩_ℕ` is not normal. -/
theorem not_isNormalAddMonoid_cuspSubmonoid : ¬ IsNormalAddMonoid cuspSubmonoid :=
  fun h ↦ not_isSeminormalAddMonoid_cuspSubmonoid h.isSeminormalAddMonoid

/-- `Multiplicative whitneySubmonoid` is a nontrivial seminormal commutative monoid. -/
theorem isSeminormalMonoid_multiplicative_whitneySubmonoid :
    IsSeminormalMonoid (Multiplicative whitneySubmonoid) :=
  isSeminormalMonoid_multiplicative_iff.mpr isSeminormalAddMonoid_whitneySubmonoid

/-- `Multiplicative whitneySubmonoid` is seminormal yet not normal. -/
theorem not_isNormalMonoid_multiplicative_whitneySubmonoid :
    ¬ IsNormalMonoid (Multiplicative whitneySubmonoid) :=
  mt isNormalMonoid_multiplicative_iff.mp not_isNormalAddMonoid_whitneySubmonoid

/-- `Multiplicative cuspSubmonoid` is a nontrivial commutative monoid that is not seminormal. -/
theorem not_isSeminormalMonoid_multiplicative_cuspSubmonoid :
    ¬ IsSeminormalMonoid (Multiplicative cuspSubmonoid) :=
  mt isSeminormalMonoid_multiplicative_iff.mp not_isSeminormalAddMonoid_cuspSubmonoid

/-- `Multiplicative cuspSubmonoid` is a nontrivial commutative monoid that is not normal. -/
theorem not_isNormalMonoid_multiplicative_cuspSubmonoid :
    ¬ IsNormalMonoid (Multiplicative cuspSubmonoid) :=
  mt isNormalMonoid_multiplicative_iff.mp not_isNormalAddMonoid_cuspSubmonoid

end AffineAddMonoid

end SeparatingWitnesses
