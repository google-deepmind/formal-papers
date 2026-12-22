module

public import Mathlib.Algebra.AffineMonoid.Basic
public import Mathlib.Algebra.AffineMonoid.Embedding
public import Mathlib.Algebra.AffineMonoid.Irreducible
public import Mathlib.Algebra.Group.Pi.Units

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Algebra.Group.Submonoid.PositiveDegree
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Pointed Affine Monoids, Positive Integral Gradings, and the Hilbert Basis

This module develops pointed (unit-free) additive commutative monoids, strictly positive integral
gradings, the four-way characterization of pointedness on affine additive monoids via rational
polyhedral cone separation, and the existence, inclusion-minimality, uniqueness, equivariance,
product decomposition, and explicit computation of the Hilbert basis.

## Main declarations

- `AddCommMonoid.subsingleton_addUnits_iff`,
  `AddCommMonoid.isAddUnit_iff_eq_zero_of_subsingleton`: pointedness (`Subsingleton (AddUnits M)`)
  characterized by `x + y = 0 → x = 0`.
- `AddCommMonoid.HasPositiveGrading`, `AddCommMonoid.hasPositiveGrading_iff`,
  `AddEquiv.hasPositiveGrading_iff`: existence of a strictly positive integral grading `δ : M →+ ℤ`
  (`x ≠ 0 → 0 < δ x`), invariance under additive equivalences, and closure under submonoids and
  binary products.
- `AddCommMonoid.HasPositiveGrading.subsingleton_addUnits`,
  `AddCommMonoid.HasPositiveGrading.finite_divisors`: unit-freeness and finiteness of principal
  divisor sets `{y : M | ∃ z : M, y + z = x}` on finitely generated positively graded monoids.
- `AffineAddMonoid.pointed_tfae`,
  `AffineAddMonoid.subsingleton_addUnits_iff_hasPositiveGrading`,
  `AffineAddMonoid.subsingleton_addUnits_iff_exists_nat_grading`,
  `AffineAddMonoid.subsingleton_addUnits_iff_dvd_antisymm`,
  `AffineAddMonoid.finite_divisors_of_subsingleton_addUnits`: equivalence of pointedness, positive
  `ℤ`-gradings, zero-reflecting `ℕ`-gradings, and antisymmetry of intrinsic divisibility on affine
  additive monoids, together with `AddCommMonoid.hasPositiveGrading_nat` and
  `AddCommMonoid.not_hasPositiveGrading_int`.
- `AffineAddMonoid.hilbertBasis`, `AffineAddMonoid.mem_hilbertBasis_iff`,
  `AffineAddMonoid.closure_hilbertBasis`,
  `AffineAddMonoid.closure_eq_top_and_minimal_iff_eq_hilbertBasis`,
  `AffineAddMonoid.finset_closure_eq_top_and_minimal_iff_eq_hilbertBasis`,
  `AffineAddMonoid.card_hilbertBasis_le_card_of_closure_eq_top`,
  `AffineAddMonoid.card_eq_card_hilbertBasis_iff`, `AffineAddMonoid.hilbertBasis_map_addEquiv`,
  `AffineAddMonoid.hilbertBasis_prod`: the Hilbert basis of a pointed finitely generated monoid and
  its generation, minimality, uniqueness, equivariance, and binary product decomposition.
- `AffineAddMonoid.hilbertBasis_nat`, `AffineAddMonoid.hilbertBasis_pi_nat`,
  `AffineAddMonoid.cuspSubmonoid`, `AffineAddMonoid.isAffineAddMonoid_cuspSubmonoid`,
  `AffineAddMonoid.dim_cuspSubmonoid`, `AffineAddMonoid.hilbertBasis_cuspSubmonoid`: explicit
  Hilbert bases of `ℕ`, `Fin d → ℕ`, and the numerical cusp monoid `⟨2, 3⟩_ℕ`.
-/

@[expose] public section

/-! ### Pointed commutative monoids and positive integral gradings -/

section PointedAndGrading

namespace AddCommMonoid

variable {M : Type*} [AddCommMonoid M]

variable (M) in
/-- An additive commutative monoid `M` is pointed (`Subsingleton (AddUnits M)`) if and only if
`x + y = 0` implies `x = 0` for all `x, y : M`. -/
theorem subsingleton_addUnits_iff :
    Subsingleton (AddUnits M) ↔ ∀ x y : M, x + y = 0 → x = 0 := by
  refine ⟨fun h x y hxy ↦ eq_zero_of_add_right hxy, fun h ↦ .addUnits_of_isAddUnit fun x hx ↦ ?_⟩
  obtain ⟨y, hxy, -⟩ := isAddUnit_iff_exists.mp hx
  exact h x y hxy

/-- When `AddUnits M` is a subsingleton, an element of `M` is an additive unit if and only if it is
zero. -/
theorem isAddUnit_iff_eq_zero_of_subsingleton [Subsingleton (AddUnits M)] (x : M) :
    IsAddUnit x ↔ x = 0 :=
  isAddUnit_iff_eq_zero

variable (M) in
/-- An additive commutative monoid `M` admits a strictly positive integral grading if there exists
an additive homomorphism `δ : M →+ ℤ` with `0 < δ x` for every nonzero `x : M`. -/
class HasPositiveGrading : Prop where
  /-- Existence of an additive homomorphism `M →+ ℤ` strictly positive away from `0`. -/
  exists_pos_grading : ∃ δ : M →+ ℤ, ∀ x : M, x ≠ 0 → 0 < δ x

variable (M) in
/-- Explicit characterization of `AddCommMonoid.HasPositiveGrading M` by existence of an additive
homomorphism `δ : M →+ ℤ` strictly positive on nonzero elements. -/
@[grind =]
lemma hasPositiveGrading_iff :
    HasPositiveGrading M ↔ ∃ δ : M →+ ℤ, ∀ x : M, x ≠ 0 → 0 < δ x :=
  ⟨fun h ↦ h.exists_pos_grading, fun h ↦ ⟨h⟩⟩

/-- Any additive commutative monoid admitting a strictly positive integral grading is pointed. -/
theorem HasPositiveGrading.subsingleton_addUnits (h : HasPositiveGrading M) :
    Subsingleton (AddUnits M) := by
  obtain ⟨δ, hδ⟩ := h.exists_pos_grading
  rw [subsingleton_addUnits_iff]
  intro x y hxy
  by_contra hx
  have hxpos : 0 < δ x := hδ x hx
  have hypos : 0 ≤ δ y := by
    by_cases hy : y = 0
    · simp [hy]
    · exact (hδ y hy).le
  have hsum : δ x + δ y = 0 := by rw [← map_add, hxy, map_zero]
  omega

/-- In a finitely generated additive commutative monoid admitting a strictly positive integral
grading, every element has only finitely many divisors `{y : M | ∃ z : M, y + z = x}`. -/
theorem HasPositiveGrading.finite_divisors [AddMonoid.FG M] (h : HasPositiveGrading M) (x : M) :
    {y : M | ∃ z : M, y + z = x}.Finite := by
  obtain ⟨δ, hδ⟩ := h.exists_pos_grading
  have hnonneg : ∀ w : M, 0 ≤ δ w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · exact (hδ w hw).le
  have hfin := AddSubmonoid.FG.finite_degree_le (P := (⊤ : AddSubmonoid M)) AddMonoid.FG.fg_top δ
    (fun w _ hw ↦ hδ w hw) (δ x).toNat
  refine hfin.subset fun y ⟨z, hyz⟩ ↦ ⟨trivial, ?_⟩
  have hle : δ y ≤ δ x := by
    have hsum : δ y + δ z = δ x := by rw [← map_add, hyz]
    have hz := hnonneg z
    omega
  have hx0 := hnonneg x
  omega

/-- The additive monoid `ℕ` admits a strictly positive integral grading. -/
theorem hasPositiveGrading_nat : HasPositiveGrading ℕ :=
  ⟨⟨Nat.castAddMonoidHom ℤ, fun _ hx ↦ Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)⟩⟩

/-- Positive grading instance on `ℕ`. -/
instance instHasPositiveGradingNat : HasPositiveGrading ℕ :=
  hasPositiveGrading_nat

/-- The additive group `ℤ` does not admit a strictly positive integral grading. -/
theorem not_hasPositiveGrading_int : ¬ HasPositiveGrading ℤ := by
  intro h
  have hsub := h.subsingleton_addUnits
  have h1 : (1 : ℤ) = 0 := (subsingleton_addUnits_iff ℤ).mp hsub 1 (-1) (by simp)
  omega

end AddCommMonoid

/-- Positive integral gradings transfer across additive equivalences. -/
theorem AddEquiv.hasPositiveGrading_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) :
    AddCommMonoid.HasPositiveGrading M ↔ AddCommMonoid.HasPositiveGrading N := by
  simp only [AddCommMonoid.hasPositiveGrading_iff]
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ.comp e.symm.toAddMonoidHom, fun y hy ↦ hδ (e.symm y) ?_⟩,
    fun ⟨δ, hδ⟩ ↦ ⟨δ.comp e.toAddMonoidHom, fun x hx ↦ hδ (e x) ?_⟩⟩
  · simpa using hy
  · simpa using hx

namespace AddSubmonoid

/-- Every additive submonoid of a pointed additive commutative monoid is pointed. -/
instance instSubsingletonAddUnits {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (P : AddSubmonoid M) : Subsingleton (AddUnits P) :=
  (AddCommMonoid.subsingleton_addUnits_iff P).mpr fun x y hxy ↦
    Subtype.ext <| (AddCommMonoid.subsingleton_addUnits_iff M).mp inferInstance x.val y.val
      (congrArg Subtype.val hxy)

/-- Every additive submonoid of an additive commutative monoid with a positive grading inherits a
positive grading. -/
instance instHasPositiveGrading {M : Type*} [AddCommMonoid M]
    [hM : AddCommMonoid.HasPositiveGrading M] (P : AddSubmonoid M) :
    AddCommMonoid.HasPositiveGrading P := by
  obtain ⟨δ, hδ⟩ := hM.exists_pos_grading
  exact ⟨⟨δ.comp P.subtype, fun x hx ↦ hδ x.val (Subtype.coe_ne_coe.mpr hx)⟩⟩

end AddSubmonoid

namespace Prod

/-- The binary product of two additive commutative monoids admitting positive gradings admits a
positive grading. -/
instance instHasPositiveGrading {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [hM : AddCommMonoid.HasPositiveGrading M] [hN : AddCommMonoid.HasPositiveGrading N] :
    AddCommMonoid.HasPositiveGrading (M × N) := by
  obtain ⟨δM, hδM⟩ := hM.exists_pos_grading
  obtain ⟨δN, hδN⟩ := hN.exists_pos_grading
  refine ⟨⟨{ toFun := fun p ↦ δM p.1 + δN p.2
             map_zero' := by simp
             map_add' := fun p q ↦ by simp [add_add_add_comm] }, fun ⟨x, y⟩ hp ↦ ?_⟩⟩
  change 0 < δM x + δN y
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy ↦ hp (Prod.ext rfl hy)
    have hypos := hδN y hy
    simpa using hypos
  · have hxpos := hδM x hx
    have hy0 : 0 ≤ δN y := by
      by_cases hy : y = 0
      · simp [hy]
      · exact (hδN y hy).le
    omega

end Prod

end PointedAndGrading

/-! ### Four-way characterization of pointed affine monoids -/

section PointedAffineTFAE

namespace AffineAddMonoid

private lemma exists_pos_nat_mul_eq_natCast_of_nonneg {α : Type*} (A : Finset α) (q : α → ℚ)
    (hq : ∀ a ∈ A, 0 ≤ q a) :
    ∃ K : ℕ, 0 < K ∧ ∀ a ∈ A, ∃ n : ℕ, (K : ℚ) * q a = n := by
  refine ⟨∏ a ∈ A, (q a).den, Finset.prod_pos fun a _ ↦ (q a).den_pos, fun a ha ↦ ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun x ↦ (q x).den) ha
  refine ⟨(q a).num.toNat * m, ?_⟩
  have hnum : ((q a).num.toNat : ℚ) = (q a).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq a ha))
  calc
    ((∏ x ∈ A, (q x).den : ℕ) : ℚ) * q a
        = (((q a).den * m : ℕ) : ℚ) * q a := by rw [hm]
    _ = (q a * (q a).den) * m := by push_cast; ring
    _ = (q a).num * m := by rw [Rat.mul_den_eq_num]
    _ = (((q a).num.toNat * m : ℕ) : ℚ) := by rw [← hnum]; push_cast; rfl

private lemma hasPositiveGrading_of_subsingleton_addUnits (M : Type*) [AddCommMonoid M]
    [IsAffineAddMonoid M] (hM : Subsingleton (AddUnits M)) :
    AddCommMonoid.HasPositiveGrading M := by
  classical
  let _ : AddCancelCommMonoid M := { (inferInstance : AddCommMonoid M) with
    add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  let d := dim M
  let eF := FreeAddCommGroup.equivFinsupp (Fin d)
  let ι : M →+ (Fin d → ℚ) :=
    { toFun := fun m k ↦ ((eF (embedding M m) k : ℤ) : ℚ)
      map_zero' := by ext k; simp
      map_add' := fun x y ↦ by ext k; simp }
  have hι : Function.Injective ι := by
    intro x y hxy
    apply embedding_injective (M := M)
    apply eF.injective
    ext k
    exact Int.cast_injective (α := ℚ) (congr_fun hxy k)
  obtain ⟨S₀, hS₀⟩ := AddMonoid.exists_of_isAddFG M
  let S : Finset M := S₀.erase 0
  have hSgen : AddSubmonoid.closure (S : Set M) = ⊤ := by
    rw [Finset.coe_erase, AddSubmonoid.closure_sdiff_singleton_zero, hS₀]
  let C : PointedCone ℚ (Fin d → ℚ) := PointedCone.hull ℚ (↑(S.image ι) : Set (Fin d → ℚ))
  have hCFG : C.FG := ⟨S.image ι, rfl⟩
  have hnotmem : ∀ s ∈ S, -ι s ∉ C := by
    intro s hs hmem
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hmem
    obtain ⟨K, hKpos, hKn⟩ :=
      exists_pos_nat_mul_eq_natCast_of_nonneg c.support c (fun v _ ↦ hc0 v)
    have hex : ∀ v ∈ c.support, ∃ t ∈ S, ∃ n : ℕ, ι t = v ∧ (K : ℚ) * c v = n := by
      intro v hv
      have hvS : v ∈ S.image ι := hcsupp hv
      obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hvS
      obtain ⟨n, hn⟩ := hKn _ hv
      exact ⟨t, htS, n, rfl, hn⟩
    choose! t htS n htv hKc using hex
    have hsum_zero : ι (K • s + ∑ v ∈ c.support, n v • t v) = 0 := by
      rw [map_add, map_nsmul, map_sum]
      have hterm : ∑ v ∈ c.support, ι (n v • t v) = (K : ℚ) • c.sum (fun v r ↦ r • v) := by
        rw [Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [map_nsmul, htv v hv, smul_smul, hKc v hv, Nat.cast_smul_eq_nsmul]
      rw [hterm, hcsum, Nat.cast_smul_eq_nsmul (R := ℚ), smul_neg, add_neg_cancel]
    have hm_zero : K • s + ∑ v ∈ c.support, n v • t v = 0 := hι (by simpa using hsum_zero)
    have hs_add : s + ((K - 1) • s + ∑ v ∈ c.support, n v • t v) = 0 := by
      have hK1 : 1 + (K - 1) = K := Nat.add_sub_of_le hKpos
      calc
        s + ((K - 1) • s + ∑ v ∈ c.support, n v • t v)
            = (1 • s + (K - 1) • s) + ∑ v ∈ c.support, n v • t v := by rw [one_nsmul, add_assoc]
        _ = K • s + ∑ v ∈ c.support, n v • t v := by rw [← add_nsmul, hK1]
        _ = 0 := hm_zero
    exact hs0 ((AddCommMonoid.subsingleton_addUnits_iff M).mp hM _ _ hs_add)
  have hsep : ∀ s ∈ S, ∃ φ : Module.Dual ℚ (Fin d → ℚ), (∀ y ∈ C, 0 ≤ φ y) ∧ 0 < φ (ι s) := by
    intro s hs
    obtain ⟨φ, hφC, hφs⟩ := hCFG.exists_cone_dual_nonneg_and_lt_zero (hnotmem s hs)
    exact ⟨φ, hφC, by simpa using hφs⟩
  choose! φ hφC hφpos using hsep
  let Φ : Module.Dual ℚ (Fin d → ℚ) := ∑ s ∈ S, φ s
  have hΦpos : ∀ s ∈ S, 0 < Φ (ι s) := by
    intro s hs
    have hsC : ι s ∈ C :=
      PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem ι hs))
    dsimp only [Φ]
    rw [LinearMap.sum_apply]
    exact Finset.sum_pos' (fun t ht ↦ hφC t ht _ hsC) ⟨s, hs, hφpos s hs⟩
  let q : Fin d → ℚ := fun k ↦ Φ (Pi.single k 1)
  let D : ℕ := ∏ k : Fin d, (q k).den
  have hDpos : (0 : ℚ) < D := by
    exact_mod_cast Finset.prod_pos fun k _ ↦ (q k).den_pos
  have hDq : ∀ k : Fin d, ∃ w : ℤ, (D : ℚ) * q k = w := by
    intro k
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ k)
    refine ⟨(q k).num * m, ?_⟩
    dsimp only [D]
    calc
      ((∏ j : Fin d, (q j).den : ℕ) : ℚ) * q k
          = (((q k).den * m : ℕ) : ℚ) * q k := by rw [hm]
      _ = (q k * (q k).den) * m := by push_cast; ring
      _ = (q k).num * m := by rw [Rat.mul_den_eq_num]
      _ = (((q k).num * (m : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  choose w hw using hDq
  let δ : M →+ ℤ :=
    { toFun := fun m ↦ ∑ k : Fin d, eF (embedding M m) k * w k
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hδ_rat : ∀ m : M, (δ m : ℚ) = (D : ℚ) * Φ (ι m) := by
    intro m
    have hv : (∑ k : Fin d, ι m k • Pi.single k (1 : ℚ)) = ι m := by
      ext j
      simp [Pi.single_apply]
    calc
      (δ m : ℚ) = ∑ k : Fin d, ι m k * (w k : ℚ) := by
        simp [δ, ι]
      _ = ∑ k : Fin d, (D : ℚ) * (ι m k * Φ (Pi.single k 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hw k]
        ring
      _ = (D : ℚ) * Φ (∑ k : Fin d, ι m k • Pi.single k (1 : ℚ)) := by
        rw [← Finset.mul_sum, map_sum]
        simp [smul_eq_mul]
      _ = (D : ℚ) * Φ (ι m) := by rw [hv]
  have hδS : ∀ s ∈ S, 0 < δ s := by
    intro s hs
    have hposQ : (0 : ℚ) < (δ s : ℚ) := by
      rw [hδ_rat s]
      exact mul_pos hDpos (hΦpos s hs)
    exact_mod_cast hposQ
  refine ⟨⟨δ, fun x hx0 ↦ ?_⟩⟩
  have hxmem : x ∈ AddSubmonoid.closure (S : Set M) := hSgen ▸ trivial
  refine (AddSubmonoid.closure_induction
    (motive := fun y _ ↦ 0 ≤ δ y ∧ (y ≠ 0 → 0 < δ y))
    (fun s hs ↦ ⟨(hδS s hs).le, fun _ ↦ hδS s hs⟩)
    ⟨by simp, fun h ↦ (h rfl).elim⟩
    (fun a b _ _ iha ihb ↦ ⟨by rw [map_add]; exact add_nonneg iha.1 ihb.1, fun hab ↦ ?_⟩)
    hxmem).2 hx0
  rw [map_add]
  by_cases ha : a = 0
  · subst ha
    simpa using ihb.2 (by simpa using hab)
  · have hapos := iha.2 ha
    have hb0 := ihb.1
    omega

variable (M : Type*) [AddCommMonoid M] [IsAffineAddMonoid M]

/-- An affine additive monoid is pointed if and only if it admits a strictly positive integral
grading `M →+ ℤ`. -/
theorem subsingleton_addUnits_iff_hasPositiveGrading :
    Subsingleton (AddUnits M) ↔ AddCommMonoid.HasPositiveGrading M :=
  ⟨hasPositiveGrading_of_subsingleton_addUnits M, fun h ↦ h.subsingleton_addUnits⟩

/-- An affine additive monoid is pointed if and only if it admits an additive homomorphism
`ν : M →+ ℕ` with trivial zero fiber (`ν x = 0 → x = 0`). -/
theorem subsingleton_addUnits_iff_exists_nat_grading :
    Subsingleton (AddUnits M) ↔ ∃ ν : M →+ ℕ, ∀ x : M, ν x = 0 → x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ν, hν⟩ ↦ ?_⟩
  · obtain ⟨δ, hδ⟩ := (hasPositiveGrading_of_subsingleton_addUnits M h).exists_pos_grading
    have hnonneg : ∀ x : M, 0 ≤ δ x := fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hδ x hx).le
    refine ⟨{ toFun := fun x ↦ (δ x).toNat
              map_zero' := by simp
              map_add' := fun x y ↦ by
                have hx := hnonneg x
                have hy := hnonneg y
                rw [map_add]
                omega }, fun x hx ↦ ?_⟩
    by_contra hx0
    change (δ x).toNat = 0 at hx
    have hpos := hδ x hx0
    omega
  · rw [AddCommMonoid.subsingleton_addUnits_iff]
    intro x y hxy
    apply hν
    have hsum : ν x + ν y = 0 := by rw [← map_add, hxy, map_zero]
    omega

/-- An affine additive monoid is pointed if and only if its intrinsic divisibility preorder
`(∃ c, a + c = b)` is antisymmetric. -/
theorem subsingleton_addUnits_iff_dvd_antisymm :
    Subsingleton (AddUnits M) ↔
      ∀ a b : M, (∃ c : M, a + c = b) → (∃ d : M, b + d = a) → a = b := by
  rw [subsingleton_addUnits_iff_exists_nat_grading]
  refine ⟨fun ⟨ν, hν⟩ a b ⟨c, hac⟩ ⟨d, hbd⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsum : ν a + ν c + ν d = ν a := by
      calc
        ν a + ν c + ν d = ν (a + c) + ν d := by rw [map_add]
        _ = ν (b + d) := by rw [hac, map_add]
        _ = ν a := by rw [hbd]
    have hc0 : c = 0 := hν c (by omega)
    simpa [hc0] using hac
  · rw [← subsingleton_addUnits_iff_exists_nat_grading]
    rw [AddCommMonoid.subsingleton_addUnits_iff]
    intro x y hxy
    exact (h 0 x ⟨x, zero_add x⟩ ⟨y, hxy⟩).symm

/-- On an affine additive monoid `M`, the following four conditions are equivalent:
(1) `M` is pointed (`Subsingleton (AddUnits M)`);
(2) `M` admits a strictly positive integral grading `δ : M →+ ℤ`;
(3) there exists `ν : M →+ ℕ` with `ν x = 0 → x = 0`;
(4) the divisibility relation `∃ c, a + c = b` on `M` is antisymmetric. -/
theorem pointed_tfae :
    [Subsingleton (AddUnits M),
      AddCommMonoid.HasPositiveGrading M,
      ∃ ν : M →+ ℕ, ∀ x : M, ν x = 0 → x = 0,
      ∀ a b : M, (∃ c : M, a + c = b) → (∃ d : M, b + d = a) → a = b].TFAE := by
  refine List.tfae_of_forall (b := Subsingleton (AddUnits M)) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (subsingleton_addUnits_iff_hasPositiveGrading M).symm
  · exact (subsingleton_addUnits_iff_exists_nat_grading M).symm
  · exact (subsingleton_addUnits_iff_dvd_antisymm M).symm

/-- Every element of a pointed affine additive monoid has only finitely many divisors. -/
theorem finite_divisors_of_subsingleton_addUnits [Subsingleton (AddUnits M)] (x : M) :
    {y : M | ∃ z : M, y + z = x}.Finite :=
  ((subsingleton_addUnits_iff_hasPositiveGrading M).mp inferInstance).finite_divisors x

end AffineAddMonoid

end PointedAffineTFAE

/-! ### Existence, minimality, uniqueness, and functoriality of the Hilbert basis -/

section HilbertBasis

namespace AffineAddMonoid

section AddCommMonoid

variable (M : Type*) [AddCommMonoid M] [Subsingleton (AddUnits M)] [AddMonoid.FG M]

/-- The Hilbert basis of a pointed finitely generated additive commutative monoid `M`, defined as
the finite set of additively irreducible elements of `M`. -/
noncomputable def hilbertBasis : Finset M :=
  (finite_addIrreducible (M := M)).toFinset

/-- Explicit unfolding of `AffineAddMonoid.hilbertBasis` as the `Finset` of additively irreducible
elements. -/
lemma hilbertBasis_def : hilbertBasis M = (finite_addIrreducible (M := M)).toFinset := rfl

variable {M}

/-- An element of `M` belongs to `hilbertBasis M` if and only if it is additively irreducible. -/
@[simp, grind =]
lemma mem_hilbertBasis_iff {x : M} : x ∈ hilbertBasis M ↔ AddIrreducible x := by
  simp [hilbertBasis]

/-- Zero never belongs to the Hilbert basis of a pointed finitely generated monoid. -/
lemma zero_notMem_hilbertBasis : (0 : M) ∉ hilbertBasis M := by
  simp

/-- Every subset `S : Set M` generating a pointed finitely generated additive commutative monoid `M`
contains the Hilbert basis of `M`. -/
theorem hilbertBasis_subset_of_closure_eq_top {S : Set M} (hS : AddSubmonoid.closure S = ⊤) :
    (hilbertBasis M : Set M) ⊆ S := by
  intro x hx
  exact addIrreducible_subset_of_addSubmonoidClosure_eq_top hS (by simpa using hx)

/-- Every finite generating set `T : Finset M` of `M` has cardinality at least that of
`hilbertBasis M`. -/
theorem card_hilbertBasis_le_card_of_closure_eq_top {T : Finset M}
    (hT : AddSubmonoid.closure (T : Set M) = ⊤) :
    (hilbertBasis M).card ≤ T.card :=
  Finset.card_le_card (Finset.coe_subset.mp (hilbertBasis_subset_of_closure_eq_top hT))

/-- A finite generating set `T : Finset M` of `M` has the same cardinality as `hilbertBasis M` if
and only if `T = hilbertBasis M`. -/
theorem card_eq_card_hilbertBasis_iff {T : Finset M}
    (hT : AddSubmonoid.closure (T : Set M) = ⊤) :
    T.card = (hilbertBasis M).card ↔ T = hilbertBasis M := by
  have hsub : hilbertBasis M ⊆ T :=
    Finset.coe_subset.mp (hilbertBasis_subset_of_closure_eq_top hT)
  exact ⟨fun hcard ↦ (Finset.eq_of_subset_of_card_le hsub hcard.le).symm, fun h ↦ by rw [h]⟩

end AddCommMonoid

section Cancellative

variable {M : Type*} [AddCommMonoid M] [IsCancelAdd M] [Subsingleton (AddUnits M)] [AddMonoid.FG M]

variable (M) in
/-- The Hilbert basis of a pointed finitely generated cancellative additive commutative monoid `M`
generates `M` as an additive monoid. -/
@[simp]
theorem closure_hilbertBasis : AddSubmonoid.closure (hilbertBasis M : Set M) = ⊤ := by
  let _ : AddCancelCommMonoid M :=
    { (inferInstance : AddCommMonoid M) with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  have hcoe : (hilbertBasis M : Set M) = {p : M | AddIrreducible p} := by
    ext x
    simp
  rw [hcoe, AddSubmonoid.closure_addIrreducible]

variable (M) in
/-- The Hilbert basis of `M` is empty if and only if `M` is a subsingleton. -/
theorem hilbertBasis_eq_empty_iff_subsingleton : hilbertBasis M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ Finset.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
  · have htop : (⊥ : AddSubmonoid M) = ⊤ := by
      simpa [h] using closure_hilbertBasis M
    have hx : x = 0 := AddSubmonoid.mem_bot.mp (htop.symm ▸ trivial)
    have hy : y = 0 := AddSubmonoid.mem_bot.mp (htop.symm ▸ trivial)
    rw [hx, hy]
  · exact (mem_hilbertBasis_iff.mp hx).ne_zero (Subsingleton.elim x 0)

/-- A subset `S : Set M` of a pointed finitely generated cancellative additive commutative monoid
`M` is an inclusion-minimal generating set of `M` if and only if `S` equals the Hilbert basis of
`M`. -/
theorem closure_eq_top_and_minimal_iff_eq_hilbertBasis {S : Set M} :
    (AddSubmonoid.closure S = ⊤ ∧ ∀ T ⊆ S, AddSubmonoid.closure T = ⊤ → T = S) ↔
      S = (hilbertBasis M : Set M) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ?_, ?_⟩
  · exact (hmin (hilbertBasis M : Set M) (hilbertBasis_subset_of_closure_eq_top hS)
      (closure_hilbertBasis M)).symm
  · rintro rfl
    exact ⟨closure_hilbertBasis M, fun T hT hTgen ↦
      Set.Subset.antisymm hT (hilbertBasis_subset_of_closure_eq_top hTgen)⟩

/-- A finite subset `S : Finset M` of a pointed finitely generated cancellative additive commutative
monoid `M` is an inclusion-minimal finite generating set of `M` if and only if `S = hilbertBasis M`.
-/
theorem finset_closure_eq_top_and_minimal_iff_eq_hilbertBasis {S : Finset M} :
    (AddSubmonoid.closure (S : Set M) = ⊤ ∧
        ∀ T ⊆ S, AddSubmonoid.closure (T : Set M) = ⊤ → T = S) ↔
      S = hilbertBasis M := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ?_, ?_⟩
  · have hsub : hilbertBasis M ⊆ S :=
      Finset.coe_subset.mp (hilbertBasis_subset_of_closure_eq_top hS)
    exact (hmin (hilbertBasis M) hsub (closure_hilbertBasis M)).symm
  · rintro rfl
    refine ⟨closure_hilbertBasis M, fun T hT hTgen ↦ Finset.Subset.antisymm hT ?_⟩
    exact Finset.coe_subset.mp (hilbertBasis_subset_of_closure_eq_top hTgen)

end Cancellative

section EquivAndProd

/-- Every additive equivalence `e : M ≃+ N` between pointed finitely generated additive commutative
monoids maps `hilbertBasis M` onto `hilbertBasis N`. -/
theorem hilbertBasis_map_addEquiv {M N : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]
    [AddMonoid.FG M] [AddCommMonoid N] [Subsingleton (AddUnits N)] [AddMonoid.FG N] (e : M ≃+ N) :
    (hilbertBasis M).map e.toEmbedding = hilbertBasis N := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [AddEquiv.addIrreducible_iff]

/-- An element `(a, b)` of a product `M × N` of pointed finitely generated additive commutative
monoids lies in `hilbertBasis (M × N)` if and only if either `a ∈ hilbertBasis M` and `b = 0`, or
`a = 0` and `b ∈ hilbertBasis N`. -/
theorem mem_hilbertBasis_prod_iff {M N : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]
    [AddMonoid.FG M] [AddCommMonoid N] [Subsingleton (AddUnits N)] [AddMonoid.FG N] {x : M × N} :
    x ∈ hilbertBasis (M × N) ↔
      x.1 ∈ hilbertBasis M ∧ x.2 = 0 ∨ x.1 = 0 ∧ x.2 ∈ hilbertBasis N := by
  rcases x with ⟨a, b⟩
  simp only [mem_hilbertBasis_iff, addIrreducible_iff, isAddUnit_iff_eq_zero, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, not_and_or, Prod.forall, Prod.mk_add_mk]
  constructor
  · rintro ⟨hne, hsum⟩
    by_cases hb : b = 0
    · subst hb
      have ha0 : a ≠ 0 := by simpa using hne
      refine Or.inl ⟨⟨ha0, fun u₁ u₂ hu ↦ ?_⟩, rfl⟩
      rcases hsum u₁ 0 u₂ 0 ⟨hu, by simp⟩ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have ha : a = 0 := by
        rcases hsum a 0 0 b ⟨by simp, by simp⟩ with ⟨rfl, _⟩ | ⟨_, hbz⟩
        · rfl
        · exact (hb hbz).elim
      subst ha
      refine Or.inr ⟨rfl, ⟨hb, fun v₁ v₂ hv ↦ ?_⟩⟩
      rcases hsum 0 v₁ 0 v₂ ⟨by simp, hv⟩ with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rintro (⟨⟨ha0, hairr⟩, rfl⟩ | ⟨rfl, ⟨hb0, hbirr⟩⟩)
    · refine ⟨Or.inl ha0, fun u₁ v₁ u₂ v₂ ⟨hu, hv⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hv.symm
      rcases hairr hu with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · refine ⟨Or.inr hb0, fun u₁ v₁ u₂ v₂ ⟨hu, hv⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := add_eq_zero.mp hu.symm
      rcases hbirr hv with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

/-- The Hilbert basis of a product `M × N` of pointed finitely generated additive commutative
monoids decomposes as `(hilbertBasis M × {0}) ∪ ({0} × hilbertBasis N)`. -/
theorem hilbertBasis_prod (M N : Type*) [AddCommMonoid M] [Subsingleton (AddUnits M)]
    [AddMonoid.FG M] [AddCommMonoid N] [Subsingleton (AddUnits N)] [AddMonoid.FG N]
    [DecidableEq M] [DecidableEq N] :
    hilbertBasis (M × N) =
      (hilbertBasis M).map ⟨fun a ↦ (a, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩ ∪
        (hilbertBasis N).map ⟨fun b ↦ (0, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  ext ⟨a, b⟩
  rw [mem_hilbertBasis_prod_iff, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro (⟨ha, rfl⟩ | ⟨rfl, hb⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨y, hy, hxy⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact Or.inl ⟨hx, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact Or.inr ⟨rfl, hy⟩

end EquivAndProd

/-! ### Explicit Hilbert bases: free monoids and the numerical cusp monoid -/

section Examples

/-- The Hilbert basis of `ℕ` is `{1}`. -/
theorem hilbertBasis_nat : hilbertBasis ℕ = {1} := by
  ext n
  simp only [mem_hilbertBasis_iff, addIrreducible_iff, isAddUnit_iff_eq_zero, Finset.mem_singleton]
  refine ⟨fun ⟨hn0, hsum⟩ ↦ ?_, ?_⟩
  · by_contra hn1
    rcases hsum (a := 1) (b := n - 1) (by omega) with h1 | h2 <;> omega
  · rintro rfl
    exact ⟨by omega, fun a b hab ↦ by omega⟩

/-- The Hilbert basis of `Fin d → ℕ` consists of the `d` standard coordinate vectors
`Pi.single i 1`. -/
theorem hilbertBasis_pi_nat (d : ℕ) :
    hilbertBasis (Fin d → ℕ) = Finset.univ.image fun i : Fin d ↦ Pi.single i 1 := by
  ext v
  rw [mem_hilbertBasis_iff, Finset.mem_image]
  constructor
  · intro hv
    have hv0 : v ≠ 0 := hv.ne_zero
    obtain ⟨i, hi⟩ : ∃ i : Fin d, v i ≠ 0 := by
      by_contra! hall
      exact hv0 (funext hall)
    have hrest : ∀ j : Fin d, j ≠ i → v j = 0 := by
      intro j hji
      by_contra hj0
      let a : Fin d → ℕ := Pi.single i (v i)
      let b : Fin d → ℕ := Function.update v i 0
      have hab : v = a + b := by
        ext k
        by_cases hk : k = i
        · subst hk; simp [a, b]
        · simp [a, b, hk]
      rcases hv.isAddUnit_or_isAddUnit hab with ha | hb
      · have ha0 : a = 0 := isAddUnit_iff_eq_zero.mp ha
        exact hi (by simpa [a] using congr_fun ha0 i)
      · have hb0 : b = 0 := isAddUnit_iff_eq_zero.mp hb
        exact hj0 (by simpa [b, hji] using congr_fun hb0 j)
    have hvi : v i = 1 := by
      have hirr : AddIrreducible (v i) := by
        refine ⟨by simpa using hi, fun x y hxy ↦ ?_⟩
        let sx : Fin d → ℕ := Pi.single i x
        let sy : Fin d → ℕ := Pi.single i y
        have hvsum : v = sx + sy := by
          ext k
          by_cases hk : k = i
          · subst hk; simp [sx, sy, hxy]
          · simp [sx, sy, hk, hrest k hk]
        rcases hv.isAddUnit_or_isAddUnit hvsum with hx | hy
        · have hx0 : sx = 0 := isAddUnit_iff_eq_zero.mp hx
          exact Or.inl (isAddUnit_iff_eq_zero.mpr (by simpa [sx] using congr_fun hx0 i))
        · have hy0 : sy = 0 := isAddUnit_iff_eq_zero.mp hy
          exact Or.inr (isAddUnit_iff_eq_zero.mpr (by simpa [sy] using congr_fun hy0 i))
      exact Finset.mem_singleton.mp (hilbertBasis_nat ▸ mem_hilbertBasis_iff.mpr hirr)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext k
    by_cases hk : k = i
    · subst hk; simp [hvi]
    · simp [hk, hrest k hk]
  · rintro ⟨i, -, rfl⟩
    refine ⟨?_, fun a b hab ↦ ?_⟩
    · rw [isAddUnit_iff_eq_zero]
      intro h0
      have := congr_fun h0 i
      simp at this
    · have hi : 1 = a i + b i := by simpa using congr_fun hab i
      have hj : ∀ j ≠ i, a j = 0 ∧ b j = 0 := by
        intro j hji
        have h0 : 0 = a j + b j := by simpa [Pi.single_eq_of_ne hji] using congr_fun hab j
        omega
      rcases (show a i = 0 ∨ b i = 0 by omega) with hai | hbi
      · refine Or.inl (isAddUnit_iff_eq_zero.mpr (funext fun k ↦ ?_))
        by_cases hk : k = i
        · subst hk; exact hai
        · exact (hj k hk).1
      · refine Or.inr (isAddUnit_iff_eq_zero.mpr (funext fun k ↦ ?_))
        by_cases hk : k = i
        · subst hk; exact hbi
        · exact (hj k hk).2

/-- The Hilbert basis of `Fin d → ℕ` has cardinality `d`. -/
theorem card_hilbertBasis_pi_nat (d : ℕ) : (hilbertBasis (Fin d → ℕ)).card = d := by
  rw [hilbertBasis_pi_nat, Finset.card_image_of_injective]
  · simp
  · intro i j h
    by_contra hij
    have := congr_fun h i
    simp [hij] at this

/-- The numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ ⊆ ℕ` generated by `2` and `3`. -/
def cuspSubmonoid : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({2, 3} : Set ℕ)

/-- Explicit unfolding of `AffineAddMonoid.cuspSubmonoid` as `AddSubmonoid.closure {2, 3}`. -/
lemma cuspSubmonoid_def : cuspSubmonoid = AddSubmonoid.closure ({2, 3} : Set ℕ) := rfl

/-- A natural number belongs to `cuspSubmonoid` if and only if it is not equal to `1`. -/
@[simp, grind =]
lemma mem_cuspSubmonoid_iff {n : ℕ} : n ∈ cuspSubmonoid ↔ n ≠ 1 := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · refine AddSubmonoid.closure_induction (motive := fun m _ ↦ m ≠ 1) ?_ (by omega)
      (fun a b _ _ ha hb ↦ by omega) hn
    rintro m (rfl | rfl) <;> omega
  · have h2 : 2 ∈ cuspSubmonoid := AddSubmonoid.subset_closure (Or.inl rfl)
    have h3 : 3 ∈ cuspSubmonoid := AddSubmonoid.subset_closure (Or.inr rfl)
    have hpair : ∀ m : ℕ, m + 2 ∈ cuspSubmonoid ∧ m + 3 ∈ cuspSubmonoid := fun m ↦ by
      induction m with
      | zero => exact ⟨h2, h3⟩
      | succ k ih => exact ⟨ih.2, add_mem (a := k + 2) (b := 2) ih.1 h2⟩
    match n with
    | 0 => exact zero_mem _
    | 1 => exact (hn rfl).elim
    | m + 2 => exact (hpair m).1

/-- Cancellative additive commutative monoid structure on `cuspSubmonoid`. -/
scoped instance instAddCancelCommMonoidCuspSubmonoid : AddCancelCommMonoid cuspSubmonoid :=
  { (inferInstance : AddCommMonoid cuspSubmonoid) with
    add_left_cancel := fun _ _ _ ↦ add_left_cancel }

/-- Finite generation of `cuspSubmonoid`. -/
scoped instance instFGCuspSubmonoid : AddMonoid.FG cuspSubmonoid := by
  have hset : ({2, 3} : Set ℕ) = (({2, 3} : Finset ℕ) : Set ℕ) := by simp
  rw [AddMonoid.fg_iff_addSubmonoid_fg, cuspSubmonoid, hset]
  exact AddSubmonoid.isAddFG_iff.mpr ⟨{2, 3}, rfl⟩

/-- Unique division (torsion-freeness) on `cuspSubmonoid`. -/
scoped instance instHasUniqueDivCuspSubmonoid : HasUniqueDiv cuspSubmonoid where
  nsmul_right_injective k hk a b hab := Subtype.ext <| by
    have hval : k * a.val = k * b.val := by simpa using congrArg Subtype.val hab
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) hval

/-- The numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` is an affine additive monoid. -/
theorem isAffineAddMonoid_cuspSubmonoid : IsAffineAddMonoid cuspSubmonoid :=
  inferInstance

/-- The numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` has Grothendieck dimension `1`. -/
theorem dim_cuspSubmonoid : dim cuspSubmonoid = 1 := by
  let a₂ : cuspSubmonoid := ⟨2, by simp⟩
  let a₃ : cuspSubmonoid := ⟨3, by simp⟩
  let G := Algebra.GrothendieckAddGroup cuspSubmonoid
  let g₀ : G := Algebra.GrothendieckAddGroup.of a₃ - Algebra.GrothendieckAddGroup.of a₂
  have hrel : a₂ + a₂ + a₂ = a₃ + a₃ := Subtype.ext (by decide)
  have hg2 : (2 : ℤ) • g₀ = Algebra.GrothendieckAddGroup.of a₂ := by
    have h32 : (3 : ℤ) • Algebra.GrothendieckAddGroup.of a₂ =
        (2 : ℤ) • Algebra.GrothendieckAddGroup.of a₃ := by
      calc
        (3 : ℤ) • Algebra.GrothendieckAddGroup.of a₂
            = Algebra.GrothendieckAddGroup.of (a₂ + a₂ + a₂) := by
              rw [map_add, map_add]; abel
        _ = Algebra.GrothendieckAddGroup.of (a₃ + a₃) := congrArg _ hrel
        _ = (2 : ℤ) • Algebra.GrothendieckAddGroup.of a₃ := by
              rw [map_add]; abel
    dsimp only [g₀]
    rw [smul_sub, ← h32]
    abel
  have hg3 : (3 : ℤ) • g₀ = Algebra.GrothendieckAddGroup.of a₃ := by
    have : (3 : ℤ) • g₀ = (2 : ℤ) • g₀ + g₀ := by abel
    rw [this, hg2]
    dsimp only [g₀]
    abel
  have hof : ∀ m : cuspSubmonoid, Algebra.GrothendieckAddGroup.of m = (m.val : ℤ) • g₀ := by
    rintro ⟨n, hn⟩
    refine AddSubmonoid.closure_induction
      (motive := fun k hk ↦
        Algebra.GrothendieckAddGroup.of (⟨k, hk⟩ : cuspSubmonoid) = (k : ℤ) • g₀)
      ?_ (by change Algebra.GrothendieckAddGroup.of 0 = (0 : ℤ) • g₀; rw [map_zero, zero_smul])
      (fun x y hx hy ihx ihy ↦ by
        change Algebra.GrothendieckAddGroup.of (⟨x, hx⟩ + ⟨y, hy⟩) = ((x + y : ℕ) : ℤ) • g₀
        rw [map_add, ihx, ihy, Nat.cast_add, add_smul])
      hn
    rintro k (rfl | rfl)
    · exact hg2.symm
    · exact hg3.symm
  let inc : cuspSubmonoid →+ ℤ :=
    { toFun := fun m ↦ (m.val : ℤ)
      map_zero' := rfl
      map_add' := fun x y ↦ by simp }
  let φ : G →+ ℤ := Algebra.GrothendieckAddGroup.lift inc
  have hφ_of : ∀ m : cuspSubmonoid, φ (Algebra.GrothendieckAddGroup.of m) = (m.val : ℤ) := by
    intro m
    exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv inc) m
  have hφ_g₀ : φ g₀ = 1 := by
    dsimp only [g₀]
    rw [map_sub, hφ_of a₃, hφ_of a₂]
    decide
  let ψ : ℤ →+ G := zmultiplesHom G g₀
  have hleft : ∀ x : G, ψ (φ x) = x := by
    have hcomp : ψ.comp φ = AddMonoidHom.id G := by
      apply Algebra.GrothendieckAddGroup.lift.symm.injective
      ext m
      change ψ (φ (Algebra.GrothendieckAddGroup.of m)) = Algebra.GrothendieckAddGroup.of m
      rw [hφ_of m, hof m]
      simp [ψ]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hright : ∀ z : ℤ, φ (ψ z) = z := fun z ↦ by
    simp [ψ, hφ_g₀]
  let eG : G ≃ₗ[ℤ] ℤ :=
    { φ.toIntLinearMap with
      invFun := ψ
      left_inv := hleft
      right_inv := hright }
  simpa [dim] using eG.finrank_eq

/-- The Hilbert basis of the numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` is `{2, 3}`. -/
theorem hilbertBasis_cuspSubmonoid :
    hilbertBasis cuspSubmonoid = {⟨2, by simp⟩, ⟨3, by simp⟩} := by
  let a₂ : cuspSubmonoid := ⟨2, by simp⟩
  let a₃ : cuspSubmonoid := ⟨3, by simp⟩
  have hgen : AddSubmonoid.closure ({a₂, a₃} : Set cuspSubmonoid) = ⊤ := by
    ext ⟨n, hn⟩
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    refine AddSubmonoid.closure_induction
      (motive := fun k hk ↦ (⟨k, hk⟩ : cuspSubmonoid) ∈ AddSubmonoid.closure {a₂, a₃})
      ?_ (zero_mem _)
      (fun x y hx hy ihx ihy ↦ add_mem ihx ihy) hn
    rintro k (rfl | rfl)
    · exact AddSubmonoid.subset_closure (Or.inl rfl)
    · exact AddSubmonoid.subset_closure (Or.inr rfl)
  have hsub : hilbertBasis cuspSubmonoid ⊆ {a₂, a₃} := by
    have hcoe : (({a₂, a₃} : Finset cuspSubmonoid) : Set cuspSubmonoid) = {a₂, a₃} := by simp
    exact Finset.coe_subset.mp (hcoe ▸ hilbertBasis_subset_of_closure_eq_top hgen)
  refine Finset.Subset.antisymm hsub ?_
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [mem_hilbertBasis_iff]
  rcases hx with rfl | rfl
  · refine ⟨by simp, fun u v huv ↦ ?_⟩
    have hval : 2 = u.val + v.val := congrArg Subtype.val huv
    have hu1 : u.val ≠ 1 := mem_cuspSubmonoid_iff.mp u.property
    have hv1 : v.val ≠ 1 := mem_cuspSubmonoid_iff.mp v.property
    rcases (show u.val = 0 ∨ v.val = 0 by omega) with hu0 | hv0
    · exact Or.inl (isAddUnit_iff_eq_zero.mpr (Subtype.ext hu0))
    · exact Or.inr (isAddUnit_iff_eq_zero.mpr (Subtype.ext hv0))
  · refine ⟨by simp, fun u v huv ↦ ?_⟩
    have hval : 3 = u.val + v.val := congrArg Subtype.val huv
    have hu1 : u.val ≠ 1 := mem_cuspSubmonoid_iff.mp u.property
    have hv1 : v.val ≠ 1 := mem_cuspSubmonoid_iff.mp v.property
    rcases (show u.val = 0 ∨ v.val = 0 by omega) with hu0 | hv0
    · exact Or.inl (isAddUnit_iff_eq_zero.mpr (Subtype.ext hu0))
    · exact Or.inr (isAddUnit_iff_eq_zero.mpr (Subtype.ext hv0))

/-- The Hilbert basis of the numerical cusp submonoid `C_{2,3} = ⟨2, 3⟩_ℕ` has cardinality `2`. -/
theorem card_hilbertBasis_cuspSubmonoid : (hilbertBasis cuspSubmonoid).card = 2 := by
  rw [hilbertBasis_cuspSubmonoid, Finset.card_pair]
  decide

end Examples

end AffineAddMonoid

end HilbertBasis
