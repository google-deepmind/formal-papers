module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.Nilpotent.MalcevCompletion
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.MarkedGroup.Orderable
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-!
# Bi-Order Extensions on Mal'cev Completions

This module proves Mal'cev's theorem that every bi-order on a group `G` extends uniquely to any
torsion-free locally nilpotent overgroup `D` in which `G` embeds with full isolator
`(ι.range).isolator = ⊤`, and in particular every bi-orderable group whose Mal'cev completion is
defined admits a canonical bi-order on `Group.MalcevCompletion G` extending the order on `G`.

## Main declarations

- `Group.extensionPositiveCone`, `Group.mem_extensionPositiveCone_iff`,
  `Group.mem_extensionPositiveCone_iff_forall`, `Group.isBiPositiveCone_extensionPositiveCone`,
  `Group.isBiOrderable_of_isolator_eq_top`: root-extension positive cone and bi-orderability
  theorem for torsion-free locally nilpotent groups with full-isolator subgroup.
- `Group.extensionLinearOrder`, `Group.extensionLinearOrder_mulLeftMono`,
  `Group.extensionLinearOrder_mulRightMono`, `Group.extensionLinearOrder_lt_iff`,
  `Group.extensionLinearOrder_le_iff`, `Group.extensionOrderMonoidHom`,
  `Group.eq_extensionLinearOrder_of_monotone`: induced bi-order, ordered embedding `G →*o D`,
  and uniqueness of the extended bi-order.
- `Group.MalcevCompletion.biPositiveCone`, `Group.isBiOrderable_malcevCompletion`,
  `Group.MalcevCompletion.linearOrder`, `Group.MalcevCompletion.mulLeftMono`,
  `Group.MalcevCompletion.mulRightMono`, `Group.MalcevCompletion.lt_iff`,
  `Group.MalcevCompletion.le_iff`, `Group.toMalcevCompletionOrderMonoidHom`,
  `Group.MalcevCompletion.eq_linearOrder_of_monotone`: specialization to
  `Group.MalcevCompletion G`.
- `AddGroup.exists_biOrdered_divisible_locallyNilpotent_embedding`: additive linearly bi-ordered
  divisible locally nilpotent embedding theorem.
- `Group.malcevCompletion_heisenberg_int_biOrderable_witness`,
  `Group.not_isBiOrderable_zmod_two_witness`: non-abelian positive and torsion negative
  witnesses.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots II. Closures*, arXiv:2306.06114 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Subgroup
open scoped commutatorElement

universe u

namespace Group

/-! ### 1. Root-Extension Positive Cone -/

section ExtensionConeDef

/-- The root-extension positive cone in `D` associated to a homomorphism `ι : G →* D` from an
ordered group `G`: `{x : D | ∃ (n : ℕ) (g : G), 0 < n ∧ 1 < g ∧ ι g = x ^ n}`. -/
def extensionPositiveCone {G D : Type*} [Group G] [LT G] [Group D] (ι : G →* D) : Set D :=
  {x : D | ∃ (n : ℕ) (g : G), 0 < n ∧ 1 < g ∧ ι g = x ^ n}

/-- Membership characterization for `Group.extensionPositiveCone`. -/
@[simp, grind =]
theorem mem_extensionPositiveCone_iff {G D : Type*} [Group G] [LT G] [Group D]
    {ι : G →* D} {x : D} :
    x ∈ extensionPositiveCone ι ↔ ∃ (n : ℕ) (g : G), 0 < n ∧ 1 < g ∧ ι g = x ^ n :=
  Iff.rfl

/-- Definitional unfolding of `Group.extensionPositiveCone`. -/
theorem extensionPositiveCone_def {G D : Type*} [Group G] [LT G] [Group D] (ι : G →* D) :
    extensionPositiveCone ι = {x : D | ∃ (n : ℕ) (g : G), 0 < n ∧ 1 < g ∧ ι g = x ^ n} :=
  Set.ext fun _ ↦ mem_extensionPositiveCone_iff

private lemma one_lt_pow_iff_of_biOrdered {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] {g : G} {n : ℕ} (hn : 0 < n) : 1 < g ^ n ↔ 1 < g := by
  refine ⟨fun h ↦ ?_, fun hg ↦ ?_⟩
  · by_contra hle
    exact h.not_ge (pow_le_one (not_lt.mp hle) n)
  · simpa only [one_zpow, zpow_natCast, one_pow] using
      (zpow_left_strictMono_of_pos (G := G) (n := (n : ℤ)) (Int.natCast_pos.mpr hn) hg)

/-- Independence of the witness exponent: `x ∈ extensionPositiveCone ι` iff every positive
power of `x` landing in `ι.range` comes from a strictly positive element of `G`. -/
theorem mem_extensionPositiveCone_iff_forall {G D : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [Group D] [IsLocallyNilpotent D]
    {ι : G →* D} (hι : Function.Injective ι)
    (hiso : ι.range.isolator = ⊤) {x : D} :
    x ∈ extensionPositiveCone ι ↔ ∀ (n : ℕ) (g : G), 0 < n → ι g = x ^ n → 1 < g := by
  constructor
  · rintro ⟨m, g₀, hm, hg₀, hgm⟩ n g hn hgn
    have hpow : ι (g₀ ^ n) = ι (g ^ m) := by
      rw [map_pow, map_pow, hgm, hgn, ← pow_mul, ← pow_mul, Nat.mul_comm]
    have hpowG : g₀ ^ n = g ^ m := hι hpow
    have h1 : 1 < g ^ m := hpowG ▸ (one_lt_pow_iff_of_biOrdered hn).mpr hg₀
    exact (one_lt_pow_iff_of_biOrdered hm).mp h1
  · intro hall
    have hx : x ∈ ι.range.isolator := hiso ▸ Subgroup.mem_top x
    obtain ⟨n, hn, g, hgn⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
    exact ⟨n, g, hn, hall n g hn hgn, hgn⟩

/-- `1` does not belong to `Group.extensionPositiveCone ι` when `ι` is injective. -/
theorem one_notMem_extensionPositiveCone {G D : Type*} [Group G] [LinearOrder G] [Group D]
    {ι : G →* D} (hι : Function.Injective ι) : (1 : D) ∉ extensionPositiveCone ι := by
  rintro ⟨n, g, _, hg, h1⟩
  have hg1 : g = 1 := hι (h1.trans (by simp))
  exact hg.ne' hg1

/-- Trichotomy on `D` for `Group.extensionPositiveCone ι` whenever `D` is torsion-free locally
nilpotent and `ι.range.isolator = ⊤`. -/
theorem trichotomy_extensionPositiveCone {G D : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D] {ι : G →* D}
    (hiso : ι.range.isolator = ⊤) (x : D) :
    x = 1 ∨ x ∈ extensionPositiveCone ι ∨ x⁻¹ ∈ extensionPositiveCone ι := by
  have hx : x ∈ ι.range.isolator := hiso ▸ Subgroup.mem_top x
  obtain ⟨n, hn, g, hgn⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hx
  rcases lt_trichotomy (1 : G) g with hg | hg | hg
  · exact Or.inr (Or.inl ⟨n, g, hn, hg, hgn⟩)
  · left
    have hxn : x ^ n = 1 := by rw [← hgn, ← hg, map_one]
    exact (Group.isMulTorsionFree_iff_pow_eq_one.mp ‹_›) n hn x hxn
  · refine Or.inr (Or.inr ⟨n, g⁻¹, hn, Left.one_lt_inv_iff.mpr hg, ?_⟩)
    rw [map_inv, hgn, ← inv_pow]

end ExtensionConeDef

/-! ### 2. Finite-Index Core Reduction, Conjugation Positivity, and Convex Normality -/

section CoreReduction

private lemma exists_pow_mem_of_finite_quotient {H : Type*} [Group H] (K : Subgroup H)
    [K.Normal] [Finite (H ⧸ K)] (w : H) : ∃ r : ℕ, 0 < r ∧ w ^ r ∈ K := by
  let q : H ⧸ K := QuotientGroup.mk w
  have hfin : IsOfFinOrder q := isOfFinOrder_of_finite q
  refine ⟨orderOf q, hfin.orderOf_pos, ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, pow_orderOf_eq_one]

private noncomputable def conePullbackMap {G D : Type*} [Group G] [Group D] {ι : G →* D}
    (hι : Function.Injective ι) {H : Subgroup D} {K : Subgroup H}
    (hK : K ≤ ι.range.subgroupOf H) : K →* G where
  toFun u := (hK u.property).choose
  map_one' := hι <| by rw [map_one]; exact (hK (one_mem K)).choose_spec
  map_mul' u v := hι <| by
    rw [map_mul, (hK (mul_mem u.property v.property)).choose_spec, (hK u.property).choose_spec,
      (hK v.property).choose_spec]
    rfl

private lemma conePullbackMap_spec {G D : Type*} [Group G] [Group D] {ι : G →* D}
    (hι : Function.Injective ι) {H : Subgroup D} {K : Subgroup H}
    (hK : K ≤ ι.range.subgroupOf H) (u : K) :
    ι (conePullbackMap hι hK u) = u.val.val :=
  (hK u.property).choose_spec

private lemma conePullbackMap_injective {G D : Type*} [Group G] [Group D] {ι : G →* D}
    (hι : Function.Injective ι) {H : Subgroup D} {K : Subgroup H}
    (hK : K ≤ ι.range.subgroupOf H) :
    Function.Injective (conePullbackMap hι hK) := fun u v huv ↦ by
  apply Subtype.ext ∘ Subtype.ext
  rw [← conePullbackMap_spec hι hK u, ← conePullbackMap_spec hι hK v, huv]

@[instance_reducible]
private noncomputable def linearOrderPullback {α β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : LinearOrder α :=
  LinearOrder.lift' f hf

private lemma mulLeftMono_of_monoidHom_injective {K G : Type*} [Group K] [Group G]
    [LinearOrder K] [LinearOrder G] [MulLeftMono G] (φ : K →* G)
    (hφ : ∀ a b : K, a ≤ b ↔ φ a ≤ φ b) : MulLeftMono K where
  elim c a b hab := (hφ _ _).mpr <| by
    rw [map_mul, map_mul]
    exact mul_le_mul_right ((hφ a b).mp hab) (φ c)

private lemma mulRightMono_of_monoidHom_injective {K G : Type*} [Group K] [Group G]
    [LinearOrder K] [LinearOrder G] [MulRightMono G] (φ : K →* G)
    (hφ : ∀ a b : K, a ≤ b ↔ φ a ≤ φ b) : MulRightMono K where
  elim c a b hab := (hφ _ _).mpr <| by
    rw [map_mul, map_mul]
    exact mul_le_mul_left ((hφ a b).mp hab) (φ c)

private def conjSub {H : Type*} [Group H] (K : Subgroup H) [hK : K.Normal] (w : H) (u : K) :
    K :=
  ⟨w * u.val * w⁻¹, hK.conj_mem _ u.property w⟩

private lemma conjSub_one {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w : H) :
    conjSub K w 1 = 1 :=
  Subtype.ext (by simp [conjSub])

private lemma conjSub_mul {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w : H) (u v : K) :
    conjSub K w (u * v) = conjSub K w u * conjSub K w v :=
  Subtype.ext (by simp [conjSub, mul_assoc])

private lemma conjSub_inv {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w : H) (u : K) :
    conjSub K w u⁻¹ = (conjSub K w u)⁻¹ :=
  Subtype.ext (by simp [conjSub, mul_assoc])

private lemma conjSub_comp {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w₁ w₂ : H)
    (u : K) : conjSub K (w₁ * w₂) u = conjSub K w₁ (conjSub K w₂ u) :=
  Subtype.ext (by simp [conjSub, mul_assoc])

private lemma conjSub_inv_self {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w : H)
    (u : K) : conjSub K w (conjSub K w⁻¹ u) = u :=
  Subtype.ext (by simp [conjSub, mul_assoc])

private lemma conjSub_self_inv {H : Type*} [Group H] (K : Subgroup H) [K.Normal] (w : H)
    (u : K) : conjSub K w⁻¹ (conjSub K w u) = u :=
  Subtype.ext (by simp [conjSub, mul_assoc])

private lemma conjSub_one_lt_of_mem_upperCentralSeries {H : Type*} [Group H] (K : Subgroup H)
    [K.Normal] [Finite (H ⧸ K)] [LinearOrder K] [MulLeftMono K] [MulRightMono K] :
    ∀ k : ℕ, ∀ (w : H) (u : K),
      u.val ∈ Subgroup.upperCentralSeries H k → 1 < u → 1 < conjSub K w u
  | 0, w, u, hu, h1 => by
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hu
    exact absurd (Subtype.ext hu) h1.ne'
  | k + 1, w, u, hu, h1 => by
    by_contra hle
    push Not at hle
    let z : K := conjSub K w u * u⁻¹
    have hz_lt : z < 1 :=
      (mul_lt_mul_of_le_of_lt hle (Left.inv_lt_one_iff.mpr h1)).trans_eq (mul_one 1)
    have hz_mem : z.val ∈ Subgroup.upperCentralSeries H k := by
      have hcomm : ⁅u.val, w⁆ ∈ Subgroup.upperCentralSeries H k :=
        Subgroup.mem_upperCentralSeries_succ_iff.mp hu w
      have hinv : ⁅u.val, w⁆⁻¹ ∈ Subgroup.upperCentralSeries H k := inv_mem hcomm
      have heq : z.val = ⁅u.val, w⁆⁻¹ := by
        change w * u.val * w⁻¹ * u.val⁻¹ = (u.val * w * u.val⁻¹ * w⁻¹)⁻¹
        group
      rwa [heq]
    have hzt_lt : ∀ t : H, conjSub K t z < 1 := fun t ↦ by
      have hpos := conjSub_one_lt_of_mem_upperCentralSeries K k t z⁻¹ (inv_mem hz_mem)
        (Left.one_lt_inv_iff.mpr hz_lt)
      rw [conjSub_inv, Left.one_lt_inv_iff] at hpos
      exact hpos
    have hstep : ∀ j : ℕ, conjSub K (w ^ (j + 1)) u < conjSub K (w ^ j) u := fun j ↦ by
      rw [pow_succ, conjSub_comp]
      have hzu : conjSub K w u = z * u := by simp [z, mul_assoc]
      rw [hzu, conjSub_mul]
      simpa using mul_lt_mul_right (hzt_lt (w ^ j)) (conjSub K (w ^ j) u)
    have hle_pow : ∀ j : ℕ, 1 ≤ j → conjSub K (w ^ j) u ≤ 1 := by
      intro j hj
      induction j with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hm | hm
        · subst hm; simpa using hle
        · exact (hstep m).le.trans (ih hm)
    obtain ⟨r, hr, hwr⟩ := exists_pow_mem_of_finite_quotient K w
    let v : K := ⟨w ^ r, hwr⟩
    have hconj_v : conjSub K (w ^ r) u = v * u * v⁻¹ := Subtype.ext rfl
    have hv_gt : 1 < conjSub K (w ^ r) u := by
      rw [hconj_v]
      simpa using (mul_lt_mul_iff_right v⁻¹).mpr ((mul_lt_mul_iff_left v).mpr h1)
    exact hv_gt.not_ge (hle_pow r hr)

private lemma conjSub_one_lt {H : Type*} [Group H] [IsNilpotent H] (K : Subgroup H) [K.Normal]
    [Finite (H ⧸ K)] [LinearOrder K] [MulLeftMono K] [MulRightMono K]
    (w : H) {u : K} (hu : 1 < u) : 1 < conjSub K w u :=
  conjSub_one_lt_of_mem_upperCentralSeries K (Group.nilpotencyClass H) w u
    (Subgroup.upperCentralSeries_nilpotencyClass (G := H) ▸ Subgroup.mem_top u.val) hu

private lemma conjSub_one_le {H : Type*} [Group H] [IsNilpotent H] (K : Subgroup H) [K.Normal]
    [Finite (H ⧸ K)] [LinearOrder K] [MulLeftMono K] [MulRightMono K]
    (w : H) {u : K} (hu : 1 ≤ u) : 1 ≤ conjSub K w u := by
  rcases hu.lt_or_eq with hlt | rfl
  · exact (conjSub_one_lt K w hlt).le
  · rw [conjSub_one]

private lemma conjSub_lt_one {H : Type*} [Group H] [IsNilpotent H] (K : Subgroup H) [K.Normal]
    [Finite (H ⧸ K)] [LinearOrder K] [MulLeftMono K] [MulRightMono K]
    (w : H) {u : K} (hu : u < 1) : conjSub K w u < 1 := by
  have hpos := conjSub_one_lt K w (Left.one_lt_inv_iff.mpr hu)
  rwa [conjSub_inv, Left.one_lt_inv_iff] at hpos

private lemma convexSubgroup_conj_mem_of_mem_upperCentralSeries {H : Type*} [Group H]
    [IsNilpotent H] (K : Subgroup H) [K.Normal] [Finite (H ⧸ K)]
    [LinearOrder K] [MulLeftMono K] [MulRightMono K] :
    ∀ k : ℕ, ∀ (C : TauCeti.ConvexSubgroup K) (c : K),
      c.val ∈ Subgroup.upperCentralSeries H k → c ∈ C → ∀ w : H, conjSub K w c ∈ C
  | 0, C, c, hc, _, w => by
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hc
    have hc1 : c = 1 := Subtype.ext hc
    rw [hc1, conjSub_one]
    exact one_mem C
  | k + 1, C, c, hc, hcC, w => by
    have hpos : ∀ {d : K}, d.val ∈ Subgroup.upperCentralSeries H (k + 1) →
        d ∈ C → 1 ≤ d → conjSub K w d ∈ C := fun {d} hd hdC hd1 ↦ by
      rcases hd1.lt_or_eq with hd_lt | rfl
      · by_contra hnot
        have hconj_gt : 1 < conjSub K w d := conjSub_one_lt K w hd_lt
        let z : K := conjSub K w d * d⁻¹
        have hz_lt_d : d < conjSub K w d :=
          C.lt_of_notMem_of_one_le hnot hconj_gt.le hdC
        have hz_gt : 1 < z := lt_mul_inv_iff_lt.mpr (by simpa using hz_lt_d)
        have hz_notC : z ∉ C := fun hzC ↦ by
          have hmem : z * d ∈ C := mul_mem hzC hdC
          exact hnot (by simpa [z, mul_assoc] using hmem)
        have hz_mem : z.val ∈ Subgroup.upperCentralSeries H k := by
          have hcomm : ⁅d.val, w⁆ ∈ Subgroup.upperCentralSeries H k :=
            Subgroup.mem_upperCentralSeries_succ_iff.mp hd w
          have hinv : ⁅d.val, w⁆⁻¹ ∈ Subgroup.upperCentralSeries H k := inv_mem hcomm
          have heq : z.val = ⁅d.val, w⁆⁻¹ := by
            change w * d.val * w⁻¹ * d.val⁻¹ = (d.val * w * d.val⁻¹ * w⁻¹)⁻¹
            group
          rwa [heq]
        let Cz : TauCeti.ConvexSubgroup K :=
          sSup {C' : TauCeti.ConvexSubgroup K | z ∉ C'}
        have hCz_le : C ≤ Cz := le_sSup hz_notC
        have hz_notCz : z ∉ Cz := fun hzCz ↦ by
          rcases TauCeti.ConvexSubgroup.mem_sSup_iff.mp hzCz with h1 | ⟨C', hC', hzC'⟩
          · exact hz_gt.ne' h1
          · exact hC' hzC'
        have hwinv_z_notCz : conjSub K w⁻¹ z ∉ Cz := fun hmem ↦ by
          have hconj_z : (conjSub K w⁻¹ z).val ∈ Subgroup.upperCentralSeries H k := by
            change w⁻¹ * z.val * (w⁻¹)⁻¹ ∈ Subgroup.upperCentralSeries H k
            exact (Subgroup.normal_of_characteristic
              (Subgroup.upperCentralSeries H k)).conj_mem _ hz_mem w⁻¹
          have hwz := convexSubgroup_conj_mem_of_mem_upperCentralSeries K k Cz
            (conjSub K w⁻¹ z) hconj_z hmem w
          rw [conjSub_inv_self] at hwz
          exact hz_notCz hwz
        have hwinv_z_gt : 1 < conjSub K w⁻¹ z := conjSub_one_lt K w⁻¹ hz_gt
        have hd_lt_winv_z : d < conjSub K w⁻¹ z :=
          Cz.lt_of_notMem_of_one_le hwinv_z_notCz hwinv_z_gt.le (hCz_le hdC)
        have hwinv_z_eq : conjSub K w⁻¹ z = d * (conjSub K w⁻¹ d)⁻¹ := Subtype.ext <| by
          simp only [z, conjSub, Subgroup.coe_mul, Subgroup.coe_inv]
          group
        rw [hwinv_z_eq] at hd_lt_winv_z
        have hinv_gt : 1 < (conjSub K w⁻¹ d)⁻¹ := by
          simpa using (mul_lt_mul_iff_left d).mp (by simpa using hd_lt_winv_z)
        have hlt1 : conjSub K w⁻¹ d < 1 := Left.one_lt_inv_iff.mp hinv_gt
        exact (conjSub_one_lt K w⁻¹ hd_lt).not_gt hlt1
      · rw [conjSub_one]; exact one_mem C
    rcases le_total 1 c with h1c | hc1
    · exact hpos hc hcC h1c
    · have hcinv := hpos (inv_mem hc) (inv_mem hcC) (Left.one_le_inv_iff.mpr hc1)
      rw [conjSub_inv] at hcinv
      simpa using inv_mem hcinv

private lemma convexSubgroup_conj_mem {H : Type*} [Group H] [IsNilpotent H]
    (K : Subgroup H) [K.Normal] [Finite (H ⧸ K)]
    [LinearOrder K] [MulLeftMono K] [MulRightMono K]
    (C : TauCeti.ConvexSubgroup K) (w : H) {c : K} (hc : c ∈ C) :
    conjSub K w c ∈ C :=
  convexSubgroup_conj_mem_of_mem_upperCentralSeries K (Group.nilpotencyClass H) C c
    (Subgroup.upperCentralSeries_nilpotencyClass (G := H) ▸ Subgroup.mem_top c.val) hc w

private lemma finiteIndex_normalCore_of_finite_quotient {H : Type*} [Group H] (N : Subgroup H)
    [Finite (H ⧸ N)] : Finite (H ⧸ N.normalCore) := by
  let φ : H ⧸ N.normalCore →* Equiv.Perm (H ⧸ N) :=
    QuotientGroup.lift N.normalCore (MulAction.toPermHom H (H ⧸ N)) (le_of_eq N.normalCore_eq_ker)
  refine Finite.of_injective φ ((MonoidHom.ker_eq_bot_iff φ).mp <| eq_bot_iff.mpr fun z hz ↦ ?_)
  induction z using QuotientGroup.induction_on with | _ h =>
  change φ (h : H ⧸ N.normalCore) = 1 at hz
  rw [QuotientGroup.lift_mk, ← MonoidHom.mem_ker, ← N.normalCore_eq_ker] at hz
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hz

private lemma fg_closure_pair {D : Type*} [Group D] (a b : D) :
    let H := Subgroup.closure ({a, b} : Set D)
    Group.FG H := by
  intro H
  exact (Group.fg_iff_subgroup_fg H).mpr ((Subgroup.fg_iff H).mpr ⟨{a, b}, rfl, by simp⟩)

private lemma closure_pair_eq_top {D : Type*} [Group D] (a b : D) :
    let H := Subgroup.closure ({a, b} : Set D)
    Subgroup.closure
      ({⟨a, Subgroup.subset_closure (by simp)⟩,
        ⟨b, Subgroup.subset_closure (by simp)⟩} : Set H) = ⊤ := by
  intro H
  let S : Set H :=
    {⟨a, Subgroup.subset_closure (by simp)⟩, ⟨b, Subgroup.subset_closure (by simp)⟩}
  let L : Subgroup D := (Subgroup.closure S).map H.subtype
  have haL : a ∈ L :=
    ⟨⟨a, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp [S]), rfl⟩
  have hbL : b ∈ L :=
    ⟨⟨b, Subgroup.subset_closure (by simp)⟩, Subgroup.subset_closure (by simp [S]), rfl⟩
  have hHL : H ≤ L := (Subgroup.closure_le L).mpr (by rintro z (rfl | rfl) <;> assumption)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ _
  obtain ⟨y, hy, hyz⟩ := hHL hz
  have hy_eq : y = ⟨z, hz⟩ := Subtype.ext hyz
  exact hy_eq ▸ hy

end CoreReduction

/-! ### 3. Multiplication Closure and Bi-Positivity of `extensionPositiveCone` -/

section ConeClosure

private lemma finite_quotient_pair_of_isolator {G D : Type*} [Group G] [Group D]
    [IsLocallyNilpotent D] {ι : G →* D} (hiso : ι.range.isolator = ⊤) (a b : D) :
    let H := Subgroup.closure ({a, b} : Set D)
    Finite (H ⧸ ι.range.subgroupOf H) := by
  intro H
  have _ : Group.FG H := fg_closure_pair a b
  have _ : Group.IsNilpotent H := Group.IsLocallyNilpotent.isNilpotent_of_fg
  refine Subgroup.finite_quotient_of_closure_eq_top_of_pow_mem
    (Set.Finite.insert _ (Set.finite_singleton _)) (closure_pair_eq_top a b) ?_
  intro s _
  have hs : s.val ∈ ι.range.isolator := hiso ▸ Subgroup.mem_top s.val
  obtain ⟨e, he, hxe⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hs
  exact ⟨e, he, hxe⟩

private lemma conj_mem_extensionPositiveCone {G D : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [Group D] [IsLocallyNilpotent D]
    {ι : G →* D} (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤)
    (w : D) {a : D} (ha : a ∈ extensionPositiveCone ι) :
    w * a * w⁻¹ ∈ extensionPositiveCone ι := by
  obtain ⟨n, g, hn, hg, hgn⟩ := ha
  let H := Subgroup.closure ({w, a} : Set D)
  have _ : Group.FG H := fg_closure_pair w a
  have _ : Group.IsNilpotent H := Group.IsLocallyNilpotent.isNilpotent_of_fg
  let N : Subgroup H := ι.range.subgroupOf H
  let _ : Finite (H ⧸ N) := finite_quotient_pair_of_isolator hiso w a
  let K : Subgroup H := N.normalCore
  have _ : K.Normal := N.normalCore_normal
  have hK_le : K ≤ N := N.normalCore_le
  have _ : Finite (H ⧸ K) := finiteIndex_normalCore_of_finite_quotient N
  let φ : K →* G := conePullbackMap hι hK_le
  let _ : LinearOrder K := linearOrderPullback φ (conePullbackMap_injective hι hK_le)
  have hφ_iff : ∀ u v : K, u ≤ v ↔ φ u ≤ φ v := fun _ _ ↦ Iff.rfl
  have _ : MulLeftMono K := mulLeftMono_of_monoidHom_injective φ hφ_iff
  have _ : MulRightMono K := mulRightMono_of_monoidHom_injective φ hφ_iff
  let aH : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let wH : H := ⟨w, Subgroup.subset_closure (by simp)⟩
  obtain ⟨t, ht, hmem⟩ := exists_pow_mem_of_finite_quotient K (aH ^ n)
  let u : K := ⟨(aH ^ n) ^ t, hmem⟩
  have hu_gt : 1 < u := by
    change φ 1 < φ u
    rw [map_one]
    have hφu : φ u = g ^ t := hι <| by
      rw [conePullbackMap_spec, map_pow, hgn]
      change (a ^ n) ^ t = ((aH ^ n) ^ t).val
      rfl
    rw [hφu]
    exact (one_lt_pow_iff_of_biOrdered ht).mpr hg
  have hconj_gt : 1 < conjSub K wH u := conjSub_one_lt K wH hu_gt
  refine ⟨n * t, φ (conjSub K wH u), Nat.mul_pos hn ht, ?_, ?_⟩
  · change φ 1 < φ (conjSub K wH u) at hconj_gt
    rwa [map_one] at hconj_gt
  · rw [conePullbackMap_spec]
    change w * (a ^ n) ^ t * w⁻¹ = (w * a * w⁻¹) ^ (n * t)
    rw [← pow_mul, conj_pow]

private lemma mul_mem_extensionPositiveCone_of_le {G D : Type*} [Group G] [LinearOrder G]
    [Group D] [IsLocallyNilpotent D]
    {ι : G →* D} {H : Subgroup D} [Group.IsNilpotent H]
    (K : Subgroup H) [K.Normal] [Finite (H ⧸ K)]
    {φ : K →* G} [LinearOrder K] [MulLeftMono K] [MulRightMono K]
    (hφ_spec : ∀ u : K, ι (φ u) = u.val.val) (hφ_iff : ∀ u v : K, u ≤ v ↔ φ u ≤ φ v)
    (x y : H) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (u₁ u₂ : K) (hu₁ : 1 < u₁) (hu₂ : 1 < u₂)
    (hx_eq : x ^ n = u₁.val) (hy_eq : y ^ m = u₂.val) (hgen : Subgroup.closure {x, y} = ⊤)
    (hcle : TauCeti.ConvexSubgroup.closure ({u₁} : Set K) ≤
      TauCeti.ConvexSubgroup.closure ({u₂} : Set K)) :
    x.val * y.val ∈ extensionPositiveCone ι := by
  let C₁ : TauCeti.ConvexSubgroup K := TauCeti.ConvexSubgroup.closure ({u₂} : Set K)
  let C₀ : TauCeti.ConvexSubgroup K := sSup {C : TauCeti.ConvexSubgroup K | u₂ ∉ C}
  have hu₂_notC₀ : u₂ ∉ C₀ := fun h ↦ by
    rcases TauCeti.ConvexSubgroup.mem_sSup_iff.mp h with h1 | ⟨C, hC, hu₂C⟩
    · exact hu₂.ne' h1
    · exact hC hu₂C
  have hC₀_lt_C₁ : C₀ < C₁ := TauCeti.ConvexSubgroup.lt_closure_singleton hu₂_notC₀
  have hu₁_C₁ : u₁ ∈ C₁ := hcle (TauCeti.ConvexSubgroup.subset_closure _ rfl)
  have hC₀_conj : ∀ (w : H) {c : K}, c ∈ C₀ → conjSub K w c ∈ C₀ :=
    fun w _ hc ↦ convexSubgroup_conj_mem K C₀ w hc
  have hC₁_conj : ∀ (w : H) {c : K}, c ∈ C₁ → conjSub K w c ∈ C₁ :=
    fun w _ hc ↦ convexSubgroup_conj_mem K C₁ w hc
  let C₀H : Subgroup H := C₀.toSubgroup.map K.subtype
  let C₁H : Subgroup H := C₁.toSubgroup.map K.subtype
  have _ : C₀H.Normal := ⟨fun _ ⟨c, hc, hce⟩ w ↦
    ⟨conjSub K w c, hC₀_conj w hc, by simp [conjSub, ← hce]⟩⟩
  have _ : C₁H.Normal := ⟨fun _ ⟨c, hc, hce⟩ w ↦
    ⟨conjSub K w c, hC₁_conj w hc, by simp [conjSub, ← hce]⟩⟩
  let inclC₁ : C₁.toSubgroup →*o K :=
    OrderMonoidHom.mk C₁.toSubgroup.subtype fun _ _ h ↦ Subtype.coe_le_coe.mpr h
  let C₀' : TauCeti.ConvexSubgroup C₁.toSubgroup := TauCeti.ConvexSubgroup.comap inclC₁ C₀
  have _ : C₀'.toSubgroup.Normal := ⟨fun c hc d ↦ by
    rw [TauCeti.ConvexSubgroup.mem_toSubgroup, TauCeti.ConvexSubgroup.mem_comap] at hc ⊢
    exact hC₀_conj d.val.val hc⟩
  let Q := C₁.toSubgroup ⧸ C₀'.toSubgroup
  have _ : MulLeftMono C₁.toSubgroup :=
    ⟨fun c _ _ hab ↦ mul_le_mul_right (Subtype.coe_le_coe.mpr hab) c.val⟩
  have _ : MulRightMono C₁.toSubgroup :=
    ⟨fun c _ _ hab ↦ mul_le_mul_left (Subtype.coe_le_coe.mpr hab) c.val⟩
  let _ : LinearOrder Q := C₀'.normalQuotientLinearOrder
  have _ : MulLeftMono Q := C₀'.normalQuotientMulLeftMono
  have _ : MulRightMono Q := C₀'.normalQuotientMulRightMono
  let q : C₁.toSubgroup →*o Q :=
    OrderMonoidHom.mk (QuotientGroup.mk' C₀'.toSubgroup) C₀'.normalQuotientMk_monotone
  have hQ_le_iff : ∀ u v : C₁.toSubgroup, q u ≤ q v ↔ u ≤ v ∨ u⁻¹ * v ∈ C₀' := fun u v ↦ by
    change C₀'.normalQuotientLinearOrder.le (QuotientGroup.mk u) (QuotientGroup.mk v) ↔ _
    exact TauCeti.ConvexSubgroup.normalQuotient_le_iff C₀' u v
  have hQ_arch : IsArchimedeanGroup Q := by
    rw [isArchimedeanGroup_iff_forall_convexSubgroup_eq_bot_or_eq_top]
    intro L
    let L' : TauCeti.ConvexSubgroup C₁.toSubgroup := TauCeti.ConvexSubgroup.comap q L
    let LK : TauCeti.ConvexSubgroup K :=
      { toSubgroup := L'.toSubgroup.map C₁.toSubgroup.subtype
        ordConnected' := ⟨by
          rintro a ⟨a', ha', rfl⟩ b ⟨b', hb', rfl⟩ z hz
          have hzC₁ : z ∈ C₁ := C₁.convex a'.property b'.property hz.1 hz.2
          refine ⟨⟨z, hzC₁⟩, ?_, rfl⟩
          exact L'.convex ha' hb' hz.1 hz.2⟩ }
    have hLK_le_C₁ : LK ≤ C₁ := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.property
    have hC₀_le_LK : C₀ ≤ LK := fun c hc ↦ by
      have hcC₁ : c ∈ C₁ := hC₀_lt_C₁.le hc
      refine ⟨⟨c, hcC₁⟩, (TauCeti.ConvexSubgroup.mem_comap (f := q)).mpr ?_, rfl⟩
      have hq1 : q ⟨c, hcC₁⟩ = 1 := by
        change QuotientGroup.mk' C₀'.toSubgroup ⟨c, hcC₁⟩ = 1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
          TauCeti.ConvexSubgroup.mem_toSubgroup, TauCeti.ConvexSubgroup.mem_comap]
        exact hc
      rw [hq1]
      exact one_mem L
    by_cases hu₂L : u₂ ∈ LK
    · right
      have hC₁_le_LK : C₁ ≤ LK := TauCeti.ConvexSubgroup.closure_le.mpr (by simpa using hu₂L)
      rw [eq_top_iff]
      intro z _
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup z
      obtain ⟨y, hyL', hyc⟩ := hC₁_le_LK c.property
      have hcL' : c ∈ L' := (Subtype.ext hyc) ▸ hyL'
      exact (TauCeti.ConvexSubgroup.mem_comap (f := q)).mp hcL'
    · left
      have hLK_le_C₀ : LK ≤ C₀ := le_sSup hu₂L
      rw [eq_bot_iff]
      intro z hzL
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup z
      have hcLK : c.val ∈ LK := ⟨c, (TauCeti.ConvexSubgroup.mem_comap (f := q)).mpr hzL, rfl⟩
      have hcC₀ : c ∈ C₀'.toSubgroup :=
        TauCeti.ConvexSubgroup.mem_toSubgroup.mpr
          (TauCeti.ConvexSubgroup.mem_comap.mpr (hLK_le_C₀ hcLK))
      rw [TauCeti.ConvexSubgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hcC₀
  have hQ_comm : ∀ a b : Q, a * b = b * a := IsArchimedeanGroup.mul_comm
  have hQ_tf : IsMulTorsionFree Q := Group.isMulTorsionFree_of_mulLeftMono
  have hfin_HC₁ : Finite (H ⧸ C₁H) := by
    refine Group.finite_of_closure_eq_top_of_isOfFinOrder
      (S := (QuotientGroup.mk' C₁H '' ({x, y} : Set H))) ?_ ?_ ?_
    · exact ((Set.Finite.insert _ (Set.finite_singleton _)).image _)
    · rw [← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective C₁H)]
    · rintro _ ⟨s, hs, rfl⟩
      rw [isOfFinOrder_iff_pow_eq_one]
      rcases hs with rfl | rfl
      · refine ⟨n, hn, ?_⟩
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨u₁, hcle (TauCeti.ConvexSubgroup.subset_closure _ rfl), hx_eq.symm⟩
      · refine ⟨m, hm, ?_⟩
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨u₂, TauCeti.ConvexSubgroup.subset_closure _ rfl, hy_eq.symm⟩
  let j : Q →* H ⧸ C₀H :=
    QuotientGroup.lift C₀'.toSubgroup
      ((QuotientGroup.mk' C₀H).comp (K.subtype.comp C₁.toSubgroup.subtype)) fun c hc ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨c.val, (TauCeti.ConvexSubgroup.mem_comap (f := inclC₁)).mp
        (TauCeti.ConvexSubgroup.mem_toSubgroup.mp hc), rfl⟩
  have hj_mk : ∀ u : C₁.toSubgroup, j (q u) = QuotientGroup.mk' C₀H u.val.val := fun u ↦ by
    change QuotientGroup.lift C₀'.toSubgroup _ _ (QuotientGroup.mk u) = _
    rw [QuotientGroup.lift_mk]
    rfl
  have hj_inj : Function.Injective j := (MonoidHom.ker_eq_bot_iff j).mp <| by
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup z
    dsimp only [j] at hz
    rw [MonoidHom.mem_ker, QuotientGroup.mk'_apply, QuotientGroup.lift_mk,
      MonoidHom.comp_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hz
    obtain ⟨d, hd, hde⟩ := hz
    have hdc : d = c.val := Subtype.ext hde
    rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      TauCeti.ConvexSubgroup.mem_toSubgroup, TauCeti.ConvexSubgroup.mem_comap]
    change c.val ∈ C₀
    exact hdc ▸ hd
  have hj_cent : ∀ (w : H) (z : Q),
      j z = QuotientGroup.mk' C₀H w * j z * (QuotientGroup.mk' C₀H w)⁻¹ := by
    intro w z
    let conjMap : C₁.toSubgroup →* C₁.toSubgroup :=
      { toFun := fun c ↦ ⟨conjSub K w c.val, hC₁_conj w c.property⟩
        map_one' := Subtype.ext (conjSub_one K w)
        map_mul' := fun _ _ ↦ Subtype.ext (conjSub_mul K w _ _) }
    let conjInvMap : C₁.toSubgroup →* C₁.toSubgroup :=
      { toFun := fun c ↦ ⟨conjSub K w⁻¹ c.val, hC₁_conj w⁻¹ c.property⟩
        map_one' := Subtype.ext (conjSub_one K w⁻¹)
        map_mul' := fun _ _ ↦ Subtype.ext (conjSub_mul K w⁻¹ _ _) }
    let conjHom : Q →* Q :=
      QuotientGroup.lift C₀'.toSubgroup ((QuotientGroup.mk' C₀'.toSubgroup).comp conjMap)
        fun c hc ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, TauCeti.ConvexSubgroup.mem_toSubgroup,
            TauCeti.ConvexSubgroup.mem_comap]
          exact hC₀_conj w ((TauCeti.ConvexSubgroup.mem_comap (f := inclC₁)).mp
            (TauCeti.ConvexSubgroup.mem_toSubgroup.mp hc))
    let conjInvHom : Q →* Q :=
      QuotientGroup.lift C₀'.toSubgroup ((QuotientGroup.mk' C₀'.toSubgroup).comp conjInvMap)
        fun c hc ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, TauCeti.ConvexSubgroup.mem_toSubgroup,
            TauCeti.ConvexSubgroup.mem_comap]
          exact hC₀_conj w⁻¹ ((TauCeti.ConvexSubgroup.mem_comap (f := inclC₁)).mp
            (TauCeti.ConvexSubgroup.mem_toSubgroup.mp hc))
    have hconjHom_mk : ∀ c : C₁.toSubgroup, conjHom (q c) = q (conjMap c) := fun c ↦ by
      change QuotientGroup.lift C₀'.toSubgroup _ _ (QuotientGroup.mk' C₀'.toSubgroup c) = _
      rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk]
      rfl
    let conjQ : Q ≃*o Q :=
      { toFun := conjHom
        invFun := conjInvHom
        left_inv := fun y ↦ by
          obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup y
          rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk, MonoidHom.comp_apply,
            QuotientGroup.mk'_apply, QuotientGroup.lift_mk, MonoidHom.comp_apply]
          apply congrArg (QuotientGroup.mk' C₀'.toSubgroup)
          exact Subtype.ext (conjSub_self_inv K w c.val)
        right_inv := fun y ↦ by
          obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup y
          rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk, MonoidHom.comp_apply,
            QuotientGroup.mk'_apply, QuotientGroup.lift_mk, MonoidHom.comp_apply]
          apply congrArg (QuotientGroup.mk' C₀'.toSubgroup)
          exact Subtype.ext (conjSub_inv_self K w c.val)
        map_mul' := fun a b ↦ map_mul conjHom a b
        map_le_map_iff' := by
          intro a b
          obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup a
          obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup b
          change conjHom (q a') ≤ conjHom (q b') ↔ q a' ≤ q b'
          rw [hconjHom_mk a', hconjHom_mk b', hQ_le_iff, hQ_le_iff]
          have heq_conj : conjSub K w (a'.val⁻¹ * b'.val) =
              (conjSub K w a'.val)⁻¹ * conjSub K w b'.val := by
            rw [conjSub_mul, conjSub_inv]
          constructor
          · rintro (hle | hmem)
            · left
              change a'.val ≤ b'.val
              by_contra hlt
              have hlt' : b'.val < a'.val := not_le.mp (fun h ↦ hlt (Subtype.coe_le_coe.mp h))
              have hba : 1 < b'.val⁻¹ * a'.val := by
                simpa only [inv_mul_cancel] using (mul_lt_mul_iff_left b'.val⁻¹).mpr hlt'
              have hconj_gt := conjSub_one_lt K w hba
              rw [conjSub_mul, conjSub_inv] at hconj_gt
              have hgt : conjSub K w b'.val < conjSub K w a'.val := by
                simpa only [mul_inv_cancel_left, mul_one] using
                  (mul_lt_mul_iff_left (conjSub K w b'.val)).mpr hconj_gt
              exact hgt.not_ge (Subtype.coe_le_coe.mp hle)
            · right
              rw [TauCeti.ConvexSubgroup.mem_comap (f := inclC₁)] at hmem ⊢
              change (conjSub K w a'.val)⁻¹ * conjSub K w b'.val ∈ C₀ at hmem
              change a'.val⁻¹ * b'.val ∈ C₀
              rw [← heq_conj] at hmem
              simpa [conjSub_self_inv] using hC₀_conj w⁻¹ hmem
          · rintro (hle | hmem)
            · left
              change conjSub K w a'.val ≤ conjSub K w b'.val
              have hba : 1 ≤ a'.val⁻¹ * b'.val := by
                simpa only [inv_mul_cancel] using
                  (mul_le_mul_iff_left a'.val⁻¹).mpr (Subtype.coe_le_coe.mp hle)
              have hconj_ge := conjSub_one_le K w hba
              rw [heq_conj] at hconj_ge
              simpa only [mul_inv_cancel_left, mul_one] using
                (mul_le_mul_iff_left (conjSub K w a'.val)).mpr hconj_ge
            · right
              rw [TauCeti.ConvexSubgroup.mem_comap (f := inclC₁)] at hmem ⊢
              change (conjSub K w a'.val)⁻¹ * conjSub K w b'.val ∈ C₀
              change a'.val⁻¹ * b'.val ∈ C₀ at hmem
              rw [← heq_conj]
              exact hC₀_conj w hmem }
    have hconj_iter : ∀ (k : ℕ) (c : C₁.toSubgroup),
        (conjQ^[k]) (QuotientGroup.mk' C₀'.toSubgroup c) =
          QuotientGroup.mk' C₀'.toSubgroup ⟨conjSub K (w ^ k) c.val, hC₁_conj
              (w ^ k) c.property⟩ := by
      intro k
      induction k with
      | zero => intro c; simp [conjSub]
      | succ k ih =>
        intro c
        rw [Function.iterate_succ_apply', ih, pow_succ']
        change conjHom (q ⟨conjSub K (w ^ k) c.val, _⟩) = _
        rw [hconjHom_mk]
        apply congrArg (QuotientGroup.mk' C₀'.toSubgroup)
        exact Subtype.ext (conjSub_comp K w (w ^ k) c.val).symm
    obtain ⟨r, hr, hwr⟩ := exists_pow_mem_of_finite_quotient C₁H w
    obtain ⟨v, hv, hvw⟩ := hwr
    have hiter_id : ∀ y : Q, (conjQ^[r]) y = y := fun y ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup y
      rw [hconj_iter r c]
      have hv_eq : (⟨conjSub K (w ^ r) c.val, hC₁_conj (w ^ r) c.property⟩ : C₁.toSubgroup) =
          ⟨v, hv⟩ * c * (⟨v, hv⟩ : C₁.toSubgroup)⁻¹ :=
        Subtype.ext (Subtype.ext <| by
          change (w ^ r) * c.val.val * (w ^ r)⁻¹ = v.val * c.val.val * (v.val)⁻¹
          exact (congrArg (fun t ↦ t * c.val.val * t⁻¹) hvw).symm)
      rw [hv_eq, map_mul, map_mul, map_inv, hQ_comm (QuotientGroup.mk' C₀'.toSubgroup ⟨v, hv⟩),
        mul_inv_cancel_right]
    have hq_fix : conjQ z = z := by
      rcases lt_trichotomy z (conjQ z) with hlt | heq | hgt
      · have hinc : ∀ k : ℕ, 1 ≤ k → z < (conjQ^[k]) z := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk0
            · simpa using hlt
            · rw [Function.iterate_succ_apply']
              exact hlt.trans (conjQ.strictMono (ih hk0))
        exact absurd (hinc r hr) (by rw [hiter_id z]; exact lt_irrefl z)
      · exact heq.symm
      · have hdec : ∀ k : ℕ, 1 ≤ k → (conjQ^[k]) z < z := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk0
            · simpa using hgt
            · rw [Function.iterate_succ_apply']
              exact (conjQ.strictMono (ih hk0)).trans hgt
        exact absurd (hdec r hr) (by rw [hiter_id z]; exact lt_irrefl z)
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective C₀'.toSubgroup z
    have hj_conj : j (conjQ (QuotientGroup.mk' C₀'.toSubgroup c)) =
        QuotientGroup.mk' C₀H w * j (QuotientGroup.mk' C₀'.toSubgroup c) *
          (QuotientGroup.mk' C₀H w)⁻¹ := by
      change j (conjHom (q c)) = QuotientGroup.mk' C₀H w * j (q c) * (QuotientGroup.mk' C₀H w)⁻¹
      rw [hconjHom_mk, hj_mk, hj_mk, ← map_inv, ← map_mul, ← map_mul]
      rfl
    rw [hq_fix] at hj_conj
    exact hj_conj
  let Hbar := (H ⧸ C₀H) ⧸ Group.periodicTorsion (H ⧸ C₀H)
  let π : H ⧸ C₀H →* Hbar := QuotientGroup.mk' (Group.periodicTorsion (H ⧸ C₀H))
  have _ : IsLocallyNilpotent (H ⧸ C₀H) := inferInstance
  have _ : IsLocallyNilpotent Hbar := inferInstance
  have _ : IsMulTorsionFree Hbar := Group.instIsMulTorsionFreeQuotientPeriodicTorsion
  have hπj_inj : Function.Injective (π.comp j) := (MonoidHom.ker_eq_bot_iff _).mp <| by
    rw [eq_bot_iff]
    intro z hz
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hz
    obtain ⟨s, hs, hjs⟩ := Group.mem_periodicTorsion_iff_exists_pow_eq_one.mp hz
    have hzs : z ^ s = 1 := hj_inj (by rw [map_pow, hjs, map_one])
    exact (Group.isMulTorsionFree_iff_pow_eq_one.mp hQ_tf) s hs z hzs
  let xbar : Hbar := π (QuotientGroup.mk' C₀H x)
  let ybar : Hbar := π (QuotientGroup.mk' C₀H y)
  let qu₁ : Q := q ⟨u₁, hu₁_C₁⟩
  let qu₂ : Q := q ⟨u₂, TauCeti.ConvexSubgroup.subset_closure _ rfl⟩
  have hxn_eq : xbar ^ n = (π.comp j) qu₁ := by
    change π (QuotientGroup.mk' C₀H x ^ n) = π (QuotientGroup.mk' C₀H u₁.val)
    rw [← map_pow, hx_eq]
  have hym_eq : ybar ^ m = (π.comp j) qu₂ := by
    change π (QuotientGroup.mk' C₀H y ^ m) = π (QuotientGroup.mk' C₀H u₂.val)
    rw [← map_pow, hy_eq]
  have hcomm_xy : Commute xbar ybar := by
    have hcomm_y_xn : Commute ybar (xbar ^ n) := by
      rw [hxn_eq]
      change Commute (π (QuotientGroup.mk' C₀H y)) (π (j qu₁))
      have hjc := (hj_cent y qu₁).symm
      have hcomm0 : QuotientGroup.mk' C₀H y * j qu₁ = j qu₁ * QuotientGroup.mk' C₀H y := by
        simpa [mul_assoc] using congrArg (· * QuotientGroup.mk' C₀H y) hjc
      exact (by change π _ * π _ = π _ * π _; rw [← map_mul, ← map_mul, hcomm0] :
        Commute (π (QuotientGroup.mk' C₀H y)) (π (j qu₁)))
    exact (Group.commute_of_commute_pow_of_isLocallyNilpotent hn hcomm_y_xn).symm
  obtain ⟨k, hk, hxy_mem⟩ := exists_pow_mem_of_finite_quotient C₁H (x * y)
  obtain ⟨vxy, hvxyC₁, hvxy_eq⟩ := hxy_mem
  have hvxy_eq' : vxy.val = (x * y) ^ k := hvxy_eq
  let qz : Q := q ⟨vxy, hvxyC₁⟩
  have hq_pow : qz ^ (n * m) = qu₁ ^ (m * k) * qu₂ ^ (n * k) := hπj_inj <| by
    rw [map_pow, map_mul, map_pow, map_pow, ← hxn_eq, ← hym_eq]
    have hqz : (π.comp j) qz = (xbar * ybar) ^ k := by
      change π (QuotientGroup.mk' C₀H vxy.val) = (π (QuotientGroup.mk' C₀H (x * y))) ^ k
      rw [hvxy_eq', map_pow, map_pow]
    rw [hqz, ← pow_mul, ← pow_mul, ← pow_mul, hcomm_xy.mul_pow]
    congr 2 <;> ring
  have hqu₁_ge : 1 ≤ qu₁ := (map_one q) ▸ q.monotone' hu₁.le
  have hqu₂_gt : 1 < qu₂ := by
    have hge : 1 ≤ qu₂ := (map_one q) ▸ q.monotone' hu₂.le
    refine hge.lt_of_ne fun h1 ↦ hu₂_notC₀ ?_
    have h1' : qu₂ = 1 := h1.symm
    change QuotientGroup.mk' C₀'.toSubgroup ⟨u₂, _⟩ = 1 at h1'
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      TauCeti.ConvexSubgroup.mem_toSubgroup, TauCeti.ConvexSubgroup.mem_comap] at h1'
    exact h1'
  have hrhs_gt : 1 < qu₁ ^ (m * k) * qu₂ ^ (n * k) := by
    have h1 : 1 ≤ qu₁ ^ (m * k) := Left.one_le_pow_of_le hqu₁_ge (m * k)
    have h2 : 1 < qu₂ ^ (n * k) :=
      (one_lt_pow_iff_of_biOrdered (Nat.mul_pos hn hk)).mpr hqu₂_gt
    exact h2.trans_le (by simpa only [one_mul] using (mul_le_mul_iff_right (qu₂ ^ (n * k))).mpr h1)
  rw [← hq_pow] at hrhs_gt
  have hqz_gt : 1 < qz := by
    by_contra hle
    exact hrhs_gt.not_ge (pow_le_one (not_lt.mp hle) (n * m))
  have hvxy_gt : 1 < vxy := by
    by_contra hle
    have hqz_le : qz ≤ 1 := (map_one q) ▸ q.monotone' (not_lt.mp hle)
    exact hqz_gt.not_ge hqz_le
  refine ⟨k, φ vxy, hk, ?_, ?_⟩
  · rw [lt_iff_le_not_ge, hφ_iff, hφ_iff, map_one, ← lt_iff_le_not_ge] at hvxy_gt
    exact hvxy_gt
  · rw [hφ_spec]
    exact (congrArg H.subtype hvxy_eq').trans (map_pow H.subtype (x * y) k)

private lemma mul_mem_extensionPositiveCone {G D : Type*} [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [Group D] [IsLocallyNilpotent D]
    {ι : G →* D} (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤)
    {a b : D} (ha : a ∈ extensionPositiveCone ι) (hb : b ∈ extensionPositiveCone ι) :
    a * b ∈ extensionPositiveCone ι := by
  obtain ⟨n, g₁, hn, hg₁, hgn₁⟩ := ha
  obtain ⟨m, g₂, hm, hg₂, hgm₂⟩ := hb
  let H := Subgroup.closure ({a, b} : Set D)
  have _ : Group.FG H := fg_closure_pair a b
  have _ : Group.IsNilpotent H := Group.IsLocallyNilpotent.isNilpotent_of_fg
  let N : Subgroup H := ι.range.subgroupOf H
  let _ : Finite (H ⧸ N) := finite_quotient_pair_of_isolator hiso a b
  let K : Subgroup H := N.normalCore
  have _ : K.Normal := N.normalCore_normal
  have hK_le : K ≤ N := N.normalCore_le
  have _ : Finite (H ⧸ K) := finiteIndex_normalCore_of_finite_quotient N
  let φ : K →* G := conePullbackMap hι hK_le
  let _ : LinearOrder K := linearOrderPullback φ (conePullbackMap_injective hι hK_le)
  have hφ_iff : ∀ u v : K, u ≤ v ↔ φ u ≤ φ v := fun _ _ ↦ Iff.rfl
  have _ : MulLeftMono K := mulLeftMono_of_monoidHom_injective φ hφ_iff
  have _ : MulRightMono K := mulRightMono_of_monoidHom_injective φ hφ_iff
  let x : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let y : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  obtain ⟨t₁, ht₁, hmem₁⟩ := exists_pow_mem_of_finite_quotient K (x ^ n)
  obtain ⟨t₂, ht₂, hmem₂⟩ := exists_pow_mem_of_finite_quotient K (y ^ m)
  let u₁ : K := ⟨(x ^ n) ^ t₁, hmem₁⟩
  let u₂ : K := ⟨(y ^ m) ^ t₂, hmem₂⟩
  have hu₁ : 1 < u₁ := by
    change φ 1 < φ u₁
    rw [map_one]
    have hφu₁ : φ u₁ = g₁ ^ t₁ := hι <| by
      rw [conePullbackMap_spec, map_pow, hgn₁]
      rfl
    rw [hφu₁]
    exact (one_lt_pow_iff_of_biOrdered ht₁).mpr hg₁
  have hu₂ : 1 < u₂ := by
    change φ 1 < φ u₂
    rw [map_one]
    have hφu₂ : φ u₂ = g₂ ^ t₂ := hι <| by
      rw [conePullbackMap_spec, map_pow, hgm₂]
      rfl
    rw [hφu₂]
    exact (one_lt_pow_iff_of_biOrdered ht₂).mpr hg₂
  rcases TauCeti.ConvexSubgroup.le_total
      (TauCeti.ConvexSubgroup.closure ({u₁} : Set K))
      (TauCeti.ConvexSubgroup.closure ({u₂} : Set K)) with hle | hle
  · exact mul_mem_extensionPositiveCone_of_le K (conePullbackMap_spec hι hK_le) hφ_iff
      x y (n * t₁) (m * t₂) (Nat.mul_pos hn ht₁) (Nat.mul_pos hm ht₂) u₁ u₂ hu₁ hu₂
      (pow_mul x n t₁) (pow_mul y m t₂) (closure_pair_eq_top a b) hle
  · have hgen_yx : Subgroup.closure ({y, x} : Set H) = ⊤ := by
      rw [Set.pair_comm]; exact closure_pair_eq_top a b
    have hyx := mul_mem_extensionPositiveCone_of_le K (conePullbackMap_spec hι hK_le)
      hφ_iff y x (m * t₂) (n * t₁) (Nat.mul_pos hm ht₂) (Nat.mul_pos hn ht₁) u₂ u₁ hu₂ hu₁
      (pow_mul y m t₂) (pow_mul x n t₁) hgen_yx hle
    have heq : x.val * y.val = x.val * (y.val * x.val) * (x.val)⁻¹ := by group
    rw [heq]
    exact conj_mem_extensionPositiveCone hι hiso x.val hyx

end ConeClosure

/-! ### 4. Bi-Order Extension Theorem and Specialization to `MalcevCompletion` -/

section PublicTheorem

variable {G D : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]
  [Group D] [IsLocallyNilpotent D] [IsMulTorsionFree D]

/-- **Mal'cev Bi-Order Extension Cone Theorem.** The root-extension set `extensionPositiveCone ι`
is a bi-positive cone on `D` whenever `ι : G →* D` is injective with `ι.range.isolator = ⊤`. -/
theorem isBiPositiveCone_extensionPositiveCone {ι : G →* D}
    (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤) :
    IsBiPositiveCone (extensionPositiveCone ι) :=
  ⟨⟨fun _ _ ha hb ↦ mul_mem_extensionPositiveCone hι hiso ha hb,
      one_notMem_extensionPositiveCone hι,
      trichotomy_extensionPositiveCone hiso⟩,
    fun w _ ha ↦ conj_mem_extensionPositiveCone hι hiso w ha⟩

/-- Any torsion-free locally nilpotent group `D` containing a bi-ordered subgroup with full isolator
is bi-orderable (`Group.IsBiOrderable`). -/
theorem isBiOrderable_of_isolator_eq_top {ι : G →* D}
    (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤) :
    IsBiOrderable D :=
  isBiOrderable_iff_exists_biPositiveCone.mpr
    ⟨extensionPositiveCone ι, isBiPositiveCone_extensionPositiveCone hι hiso⟩

/-- The canonical bi-invariant linear order on `D` extending the bi-order of `G` along an injective
homomorphism `ι : G →* D` with `ι.range.isolator = ⊤`. -/
@[instance_reducible]
noncomputable def extensionLinearOrder {ι : G →* D}
    (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤) : LinearOrder D :=
  (isBiPositiveCone_extensionPositiveCone hι hiso).isLeftPositiveCone.linearOrder

section LocalExtensionOrder

variable {ι : G →* D} (hι : Function.Injective ι) (hiso : ι.range.isolator = ⊤)

/-- Left multiplication is monotone for `Group.extensionLinearOrder`. -/
theorem extensionLinearOrder_mulLeftMono :
    @MulLeftMono D _ (extensionLinearOrder hι hiso).toLE :=
  (isBiPositiveCone_extensionPositiveCone hι hiso).isLeftPositiveCone.mulLeftMono

/-- Right multiplication is monotone for `Group.extensionLinearOrder`. -/
theorem extensionLinearOrder_mulRightMono :
    @MulRightMono D _ (extensionLinearOrder hι hiso).toLE :=
  (isBiPositiveCone_extensionPositiveCone hι hiso).mulRightMono

/-- Strict inequality characterization in `Group.extensionLinearOrder`. -/
theorem extensionLinearOrder_lt_iff (x y : D) :
    (extensionLinearOrder hι hiso).lt x y ↔ x⁻¹ * y ∈ extensionPositiveCone ι := by
  change ((isBiPositiveCone_extensionPositiveCone hι hiso).isLeftPositiveCone.linearOrder.lt
    x y) ↔ _
  rfl

/-- Weak inequality characterization in `Group.extensionLinearOrder`. -/
theorem extensionLinearOrder_le_iff (x y : D) :
    (extensionLinearOrder hι hiso).le x y ↔ x = y ∨ x⁻¹ * y ∈ extensionPositiveCone ι := by
  change ((isBiPositiveCone_extensionPositiveCone hι hiso).isLeftPositiveCone.linearOrder.le
    x y) ↔ _
  rfl

/-- Ordered group homomorphism `G →*o D` into `D` equipped with `Group.extensionLinearOrder`. -/
noncomputable def extensionOrderMonoidHom :
    let _ := extensionLinearOrder hι hiso
    G →*o D :=
  let _ := extensionLinearOrder hι hiso
  { toMonoidHom := ι
    monotone' := fun a b hab ↦ by
      rw [extensionLinearOrder_le_iff hι hiso]
      rcases hab.lt_or_eq with hlt | rfl
      · right
        refine ⟨1, a⁻¹ * b, Nat.one_pos, lt_inv_mul_iff_lt.mpr (by simpa using hlt), ?_⟩
        rw [map_mul, map_inv, pow_one]
        rfl
      · exact Or.inl rfl }

/-- Underlying function coercion of `Group.extensionOrderMonoidHom`. -/
@[simp]
theorem coe_extensionOrderMonoidHom :
    let _ := extensionLinearOrder hι hiso
    ⇑(extensionOrderMonoidHom hι hiso) = ι := by
  dsimp [extensionOrderMonoidHom]
  rfl

/-- `Group.extensionOrderMonoidHom` is strictly monotone. -/
theorem extensionOrderMonoidHom_strictMono :
    let _ := extensionLinearOrder hι hiso
    StrictMono (extensionOrderMonoidHom hι hiso) :=
  let _ := extensionLinearOrder hι hiso
  (OrderMonoidHom.strictMono_iff_injective (extensionOrderMonoidHom hι hiso)).mpr hι

/-- `Group.extensionOrderMonoidHom` is injective. -/
theorem extensionOrderMonoidHom_injective :
    let _ := extensionLinearOrder hι hiso
    Function.Injective (extensionOrderMonoidHom hι hiso) :=
  hι

/-- **Uniqueness of the extended bi-order:** any bi-invariant linear order on `D` making `ι`
monotone coincides with `Group.extensionLinearOrder hι hiso`. -/
theorem eq_extensionLinearOrder_of_monotone (l : LinearOrder D)
    (hL : @MulLeftMono D _ l.toLE) (hR : @MulRightMono D _ l.toLE)
    (hmono : @Monotone G D _ l.toPreorder ι) :
    l = extensionLinearOrder hι hiso := by
  let _ := l
  have _ := hL
  have _ := hR
  have hstrict : StrictMono ι := hmono.strictMono_of_injective hι
  apply LinearOrder.ext_lt
  intro x y
  change x < y ↔ (extensionLinearOrder hι hiso).lt x y
  rw [extensionLinearOrder_lt_iff, mem_extensionPositiveCone_iff_forall hι hiso]
  constructor
  · intro hxy n g hn hgn
    have h1xy : 1 < x⁻¹ * y := lt_inv_mul_iff_lt.mpr (by simpa using hxy)
    have hpow : 1 < (x⁻¹ * y) ^ n := (one_lt_pow_iff_of_biOrdered hn).mpr h1xy
    rw [← hgn, ← map_one ι] at hpow
    exact hstrict.lt_iff_lt.mp hpow
  · intro h
    have hiso_mem : x⁻¹ * y ∈ ι.range.isolator := hiso ▸ Subgroup.mem_top _
    obtain ⟨n, hn, g, hgn⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hiso_mem
    have hg : 1 < g := h n g hn hgn
    have hpow : 1 < (x⁻¹ * y) ^ n := by
      rw [← hgn, ← map_one ι]
      exact hstrict hg
    have h1xy : 1 < x⁻¹ * y := (one_lt_pow_iff_of_biOrdered hn).mp hpow
    exact lt_inv_mul_iff_lt.mp h1xy

end LocalExtensionOrder

end PublicTheorem

section MalcevCompletionBiOrder

/-- The canonical bi-positive cone on `Group.MalcevCompletion G` for a bi-ordered locally
nilpotent group `G`. -/
noncomputable def MalcevCompletion.biPositiveCone (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] : Set (MalcevCompletion G) :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionPositiveCone (toMalcevCompletion G)

/-- **Mal'cev Bi-Orderability Theorem:** For any bi-ordered locally nilpotent group `G`, its
Mal'cev completion `Group.MalcevCompletion G` is bi-orderable. -/
theorem isBiOrderable_malcevCompletion (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    IsBiOrderable (MalcevCompletion G) :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  isBiOrderable_of_isolator_eq_top (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- Canonical bi-invariant linear order on `Group.MalcevCompletion G` extending the bi-order of
`G`. -/
@[instance_reducible]
noncomputable def MalcevCompletion.linearOrder (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    LinearOrder (MalcevCompletion G) :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionLinearOrder (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- Left multiplication is monotone on `Group.MalcevCompletion G` under
`MalcevCompletion.linearOrder`. -/
theorem MalcevCompletion.mulLeftMono (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    @MulLeftMono (MalcevCompletion G) _ (MalcevCompletion.linearOrder G).toLE :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionLinearOrder_mulLeftMono (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- Right multiplication is monotone on `Group.MalcevCompletion G` under
`MalcevCompletion.linearOrder`. -/
theorem MalcevCompletion.mulRightMono (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    @MulRightMono (MalcevCompletion G) _ (MalcevCompletion.linearOrder G).toLE :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionLinearOrder_mulRightMono (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- Strict inequality characterization in `Group.MalcevCompletion.linearOrder G`. -/
theorem MalcevCompletion.lt_iff (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [IsLocallyNilpotent G] (x y :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      MalcevCompletion G) :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    (MalcevCompletion.linearOrder G).lt x y ↔ x⁻¹ * y ∈ MalcevCompletion.biPositiveCone G :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionLinearOrder_lt_iff (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G) x y

/-- Weak inequality characterization in `Group.MalcevCompletion.linearOrder G`. -/
theorem MalcevCompletion.le_iff (G : Type u) [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [IsLocallyNilpotent G] (x y :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      MalcevCompletion G) :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    (MalcevCompletion.linearOrder G).le x y ↔
      x = y ∨ x⁻¹ * y ∈ MalcevCompletion.biPositiveCone G :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionLinearOrder_le_iff (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G) x y

/-- Canonical order-preserving embedding `G →*o MalcevCompletion G`. -/
noncomputable def toMalcevCompletionOrderMonoidHom (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    let _ := MalcevCompletion.linearOrder G
    G →*o MalcevCompletion G :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionOrderMonoidHom (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- Underlying function coercion of `Group.toMalcevCompletionOrderMonoidHom`. -/
@[simp]
theorem coe_toMalcevCompletionOrderMonoidHom (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    let _ := MalcevCompletion.linearOrder G
    ⇑(toMalcevCompletionOrderMonoidHom G) = toMalcevCompletion G := by
  dsimp [toMalcevCompletionOrderMonoidHom]
  exact coe_extensionOrderMonoidHom (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- `Group.toMalcevCompletionOrderMonoidHom G` is strictly monotone. -/
theorem toMalcevCompletionOrderMonoidHom_strictMono (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    let _ := MalcevCompletion.linearOrder G
    StrictMono (toMalcevCompletionOrderMonoidHom G) :=
  let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
  extensionOrderMonoidHom_strictMono (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G)

/-- `Group.toMalcevCompletionOrderMonoidHom G` is injective. -/
theorem toMalcevCompletionOrderMonoidHom_injective (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G] :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    let _ := MalcevCompletion.linearOrder G
    Function.Injective (toMalcevCompletionOrderMonoidHom G) :=
  toMalcevCompletion_injective G

/-- Uniqueness of the bi-order on `Group.MalcevCompletion G` extending `G`. -/
theorem MalcevCompletion.eq_linearOrder_of_monotone (G : Type u) [Group G] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [IsLocallyNilpotent G]
    (l :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      LinearOrder (MalcevCompletion G))
    (hL :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      @MulLeftMono (MalcevCompletion G) _ l.toLE)
    (hR :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      @MulRightMono (MalcevCompletion G) _ l.toLE)
    (hmono :
      let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
      @Monotone G (MalcevCompletion G) _ l.toPreorder (toMalcevCompletion G)) :
    let _ : IsMulTorsionFree G := Group.isMulTorsionFree_of_mulLeftMono
    l = MalcevCompletion.linearOrder G :=
  eq_extensionLinearOrder_of_monotone (toMalcevCompletion_injective G)
    (isolator_range_toMalcevCompletion_eq_top G) l hL hR hmono

end MalcevCompletionBiOrder

end Group

namespace AddGroup

/-- **Additive Mal'cev Embedding Theorem:** Every linearly bi-ordered additive group `G` whose
multiplicative counterpart is locally nilpotent embeds via an injective `OrderAddMonoidHom` into a
linearly bi-ordered divisible locally nilpotent torsion-free additive group `D`. -/
theorem exists_biOrdered_divisible_locallyNilpotent_embedding (G : Type u) [AddGroup G]
    [LinearOrder G] [AddLeftMono G] [AddRightMono G]
    [Group.IsLocallyNilpotent (Multiplicative G)] :
    ∃ (D : Type u) (_ : AddGroup D) (_ : LinearOrder D) (_ : AddLeftMono D)
      (_ : AddRightMono D) (ι : G →+o D),
      Function.Injective ι ∧ Group.IsLocallyNilpotent (Multiplicative D) ∧
        Group.IsDivisible (Multiplicative D) ∧ IsAddTorsionFree D := by
  let _ : MulLeftMono (Multiplicative G) :=
    ⟨fun c _ _ h ↦ Multiplicative.toAdd_le.mp
      (add_le_add_right (Multiplicative.toAdd_le.mpr h) c.toAdd)⟩
  let _ : MulRightMono (Multiplicative G) :=
    ⟨fun c _ _ h ↦ Multiplicative.toAdd_le.mp
      (add_le_add_left (Multiplicative.toAdd_le.mpr h) c.toAdd)⟩
  let _ : IsMulTorsionFree (Multiplicative G) := Group.isMulTorsionFree_of_mulLeftMono
  let M := Group.MalcevCompletion (Multiplicative G)
  let linM : LinearOrder M := Group.MalcevCompletion.linearOrder (Multiplicative G)
  let hLM : @MulLeftMono M _ linM.toLE := Group.MalcevCompletion.mulLeftMono (Multiplicative G)
  let hRM : @MulRightMono M _ linM.toLE := Group.MalcevCompletion.mulRightMono (Multiplicative G)
  let _ := linM
  let _ := hLM
  let _ := hRM
  let D := Additive M
  have _ : AddLeftMono D :=
    ⟨fun c _ _ h ↦ Additive.toMul_le.mp (mul_le_mul_right (Additive.toMul_le.mpr h) c.toMul)⟩
  have _ : AddRightMono D :=
    ⟨fun c _ _ h ↦ Additive.toMul_le.mp (mul_le_mul_left (Additive.toMul_le.mpr h) c.toMul)⟩
  have htfD : IsAddTorsionFree D := ⟨fun n hn (a b : Additive M) _ hnsmul ↦ by
    have hpow : a.toMul ^ n = b.toMul ^ n :=
      (toMul_nsmul n a).symm.trans ((congrArg Additive.toMul hnsmul).trans (toMul_nsmul n b))
    exact Additive.toMul.injective
      (Group.pow_injective_of_isLocallyNilpotent_of_isMulTorsionFree
        (Nat.pos_of_ne_zero hn) hpow)⟩
  let ι : G →+o D :=
    { toFun := fun g ↦ Additive.ofMul (Group.toMalcevCompletion (Multiplicative G)
        (Multiplicative.ofAdd g))
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [ofAdd_add, map_mul, ofMul_mul]
      monotone' := fun a b hab ↦
        (Group.toMalcevCompletionOrderMonoidHom (Multiplicative G)).monotone' hab }
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Multiplicative.ofAdd.injective
      ((Group.toMalcevCompletion_injective (Multiplicative G)) (Additive.ofMul.injective hab))
  let eM : Multiplicative D ≃* M :=
    { toFun := fun x ↦ Additive.toMul (Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd (Additive.ofMul x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hlocD : Group.IsLocallyNilpotent (Multiplicative D) :=
    (MulEquiv.isLocallyNilpotent_iff eM).mpr inferInstance
  have hdivD : Group.IsDivisible (Multiplicative D) :=
    { exists_pow_eq := fun x n hn ↦ by
        obtain ⟨y, hy⟩ := (Group.instIsDivisibleMalcevCompletion (Multiplicative G)).exists_pow_eq
          x.toAdd.toMul n hn
        refine ⟨Multiplicative.ofAdd (Additive.ofMul y), ?_⟩
        have h1 : Additive.toMul (Multiplicative.toAdd
            ((Multiplicative.ofAdd (Additive.ofMul y)) ^ n)) = y ^ n := by
          rw [toAdd_pow, toMul_nsmul]; rfl
        exact Multiplicative.toAdd.injective (Additive.toMul.injective (h1.trans hy)) }
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι_inj,
    hlocD, hdivD, htfD⟩

end AddGroup

namespace Group

/-! ### 5. Non-Degenerate Non-Abelian and Negative Witnesses -/

section Witnesses

/-- Non-degenerate non-abelian witness: equipping `TauCeti.HeisenbergGroup ℤ` with a bi-order,
its Mal'cev completion `Group.MalcevCompletion (TauCeti.HeisenbergGroup ℤ)` is nontrivial,
non-commutative, locally nilpotent, divisible, torsion-free, and bi-orderable via an extension of
the order on `TauCeti.HeisenbergGroup ℤ`. -/
theorem malcevCompletion_heisenberg_int_biOrderable_witness :
    let _ : IsLocallyNilpotent (TauCeti.HeisenbergGroup ℤ) :=
      @IsLocallyNilpotent.of_isNilpotent _ _ TauCeti.HeisenbergGroup.isMalcevBasis_int.isNilpotent
    let _ : IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) :=
      TauCeti.HeisenbergGroup.isMalcevBasis_int.isMulTorsionFree
    IsBiOrderable (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      Nontrivial (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      ¬ IsMulCommutative (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      IsDivisible (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) ∧
      IsLocallyNilpotent (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) := by
  intro _ _
  obtain ⟨l, hlL, hlR⟩ :=
    (TauCeti.HeisenbergGroup.isBiOrderable (R := ℤ) : IsBiOrderable (TauCeti.HeisenbergGroup ℤ))
  let _ := l
  have _ : MulLeftMono (TauCeti.HeisenbergGroup ℤ) :=
    ⟨fun c _ _ h ↦ h.lt_or_eq.elim (fun hlt ↦ (hlL.elim c hlt).le) (· ▸ le_rfl)⟩
  have _ : MulRightMono (TauCeti.HeisenbergGroup ℤ) :=
    ⟨fun c _ _ h ↦ h.lt_or_eq.elim (fun hlt ↦ (hlR.elim c hlt).le) (· ▸ le_rfl)⟩
  have hbi : IsBiOrderable (MalcevCompletion (TauCeti.HeisenbergGroup ℤ)) :=
    isBiOrderable_malcevCompletion (TauCeti.HeisenbergGroup ℤ)
  have hwit := malcevCompletion_heisenberg_int_witness
  exact ⟨hbi, hwit.1, hwit.2.2.2.2.1, hwit.2.2.1, hwit.2.1⟩

/-- Negative witness: `Multiplicative (ZMod 2)` is a finite abelian (hence locally nilpotent) group
that fails torsion-freeness and hence is not bi-orderable. -/
theorem not_isBiOrderable_zmod_two_witness :
    ¬ IsBiOrderable (Multiplicative (ZMod 2)) ∧ ¬ IsMulTorsionFree (Multiplicative (ZMod 2)) := by
  refine ⟨fun hbi ↦ ?_, fun htf ↦ ?_⟩
  · obtain ⟨l, hL, _⟩ := hbi
    let _ := l
    have _ : MulLeftMono (Multiplicative (ZMod 2)) :=
      ⟨fun c _ _ h ↦ h.lt_or_eq.elim (fun hlt ↦ (hL.elim c hlt).le) (· ▸ le_rfl)⟩
    have htf : IsMulTorsionFree (Multiplicative (ZMod 2)) := Group.isMulTorsionFree_of_mulLeftMono
    have hpow : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← ofAdd_nsmul]; decide
    have h1 := (Group.isMulTorsionFree_iff_pow_eq_one.mp htf) 2 Nat.two_pos _ hpow
    have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    revert h01; decide
  · have hpow : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← ofAdd_nsmul]; decide
    have h1 := (Group.isMulTorsionFree_iff_pow_eq_one.mp htf) 2 Nat.two_pos _ hpow
    have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    revert h01; decide

end Witnesses

end Group
