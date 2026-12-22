module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Order.Min

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Restricted Sumsets, Finite-Group Cauchy–Davenport, and Coset Decompositions

This module develops foundational algebraic and combinatorial infrastructure for restricted `k`-fold
sumsets and product sets of finite subsets in commutative monoids and finite groups:

1. **`Finset` specializations of `Multiset.subprodSet` / `Multiset.subsumSet`**: powerset-image and
   injective-tuple characterizations, translation equivariance (`c • A` / `c +ᵥ A`), and behavior
   under monoid homomorphisms (`image` cardinality monotonicity and invariance under injective
   homomorphisms).
2. **Finite-group Cauchy–Davenport bounds via `Nat.minFac`**: identification of
   `Monoid.minOrder G` with `(Fintype.card G).minFac` in any nontrivial finite group `G`, together
   with binary and iterated finite-family Cauchy–Davenport lower bounds.
3. **Prime-index subgroup existence**: existence of an additive subgroup of index `p` in any
   finite commutative group whose order is divisible by a prime `p` (in particular of index
   `(Fintype.card G).minFac`), plus cardinality and `minFac` monotonicity for composite orders.
4. **Sorted coset-fiber decomposition and restricted coset subsums**: partitioning a finset
   `A : Finset G` into `H`-coset fibers arranged in nonincreasing order of cardinality, and lifting
   tuples of restricted fiber subsums in `H` into `A.val.subsumSet k`.
5. **Natural-number prefix-dominance Abel summation and `ZMod 6` witnesses**: prefix-dominance
   weighted sum inequality on `ℕ` derived from `Finset.sum_mul_le_sum_mul_of_sum_range_le`,
   accompanied by concrete sharpness and non-vacuity witnesses in `ZMod 6`.

## Main declarations

- `Finset.subprodSet_val_eq_powersetCard_image`, `Finset.subsumSet_val_eq_powersetCard_image`:
  `A.val.subprodSet k` equals `(A.powersetCard k).image (fun B ↦ ∏ x ∈ B, x)`.
- `Finset.mem_subprodSet_val_iff_exists_inj`, `Finset.mem_subsumSet_val_iff_exists_inj`:
  injective `Fin k → G` tuple characterization of membership in `A.val.subprodSet k`.
- `Finset.subprodSet_val_smul`, `Finset.subsumSet_val_vadd`,
  `Finset.card_subprodSet_val_smul`, `Finset.card_subsumSet_val_vadd`:
  translation equivariance and cardinality invariance of restricted `k`-subproducts on `Finset`.
- `Finset.subprodSet_val_map_hom`, `Finset.subsumSet_val_map_addMonoidHom`,
  `Finset.card_subprodSet_val_image_le`, `Finset.card_subsumSet_val_image_le`,
  `Finset.card_subprodSet_val_image_eq_of_injective`,
  `Finset.card_subsumSet_val_image_eq_of_injective`:
  homomorphic image and cardinality bounds for restricted `k`-subproducts on `Finset`.
- `Monoid.minOrder_eq_minFac`, `AddMonoid.minOrder_eq_minFac`: in a finite group `G` with
  `1 < Fintype.card G`, `Monoid.minOrder G = (Fintype.card G).minFac`.
- `Finset.card_mul_ge_min_minFac`, `Finset.card_add_ge_min_minFac`,
  `Finset.card_prod_finset_ge_min_minFac`, `Finset.card_sum_finset_ge_min_minFac`:
  two-fold and multi-fold Cauchy–Davenport bounds in finite groups via `(Fintype.card G).minFac`.
- `AddCommGroup.exists_addSubgroup_index_eq_of_prime_dvd`,
  `AddCommGroup.exists_addSubgroup_index_eq_minFac`,
  `AddCommGroup.one_lt_card_of_index_eq_minFac`,
  `AddCommGroup.card_lt_of_index_eq_minFac`,
  `AddCommGroup.minFac_le_minFac_of_index_eq_minFac`:
  prime-index and `minFac`-index subgroup existence and inductive size bounds.
- `Finset.exists_sorted_coset_decomp`, `Finset.coset_subsumSet_subset`:
  sorted `H`-coset fiber decomposition of a finset and coset-combination restricted subsum lifting.
- `Finset.mul_sum_le_sum_mul_of_prefix_le`: natural-number prefix-dominance Abel summation
  inequality.
- `Finset.exists_card_add_eq_minFac_zmod6`, `AddCommGroup.exists_index_minFac_zmod6`:
  sharpness and non-vacuity witnesses in `ZMod 6`.

## References

* Shanshan Du, Hao Pan, *The restricted sumsets in finite abelian groups*, arXiv:2403.03549
  (2024) (source licensed under CC0 1.0).
-/

public section

open scoped Finset Pointwise

/-! ### Restricted `k`-fold product and sumset API on `Finset` -/

namespace Finset

section CommMonoid

variable {G Q : Type*} [CommMonoid G] [DecidableEq G] [CommMonoid Q] [DecidableEq Q]

/-- For a finset `A`, the restricted `k`-subproduct set of its underlying multiset `A.val` equals
the image of `A.powersetCard k` under finset product. -/
@[to_additive subsumSet_val_eq_powersetCard_image
/-- For a finset `A`, the restricted `k`-subsum set of its underlying multiset `A.val` equals the
image of `A.powersetCard k` under finset sum. -/]
lemma subprodSet_val_eq_powersetCard_image (A : Finset G) (k : ℕ) :
    A.val.subprodSet k = (A.powersetCard k).image (fun B ↦ ∏ x ∈ B, x) := by
  ext g
  rw [Multiset.mem_subprodSet, mem_image]
  constructor
  · rintro ⟨T, hTA, hcard, rfl⟩
    let B : Finset G := ⟨T, Multiset.nodup_of_le hTA A.nodup⟩
    refine ⟨B, mem_powersetCard.mpr ⟨val_le_iff.mp hTA, hcard⟩, ?_⟩
    simp [B]
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hBA, hcard⟩ := mem_powersetCard.mp hB
    exact ⟨B.val, val_le_iff.mpr hBA, hcard, by simp⟩

/-- An element `g` belongs to the restricted `k`-subproduct set `A.val.subprodSet k` if and only if
`g` is the product of an injective `k`-tuple of elements of `A`. -/
@[to_additive mem_subsumSet_val_iff_exists_inj
/-- An element `g` belongs to the restricted `k`-subsum set `A.val.subsumSet k` if and only if `g`
is the sum of an injective `k`-tuple of elements of `A`. -/]
lemma mem_subprodSet_val_iff_exists_inj {A : Finset G} {k : ℕ} {g : G} :
    g ∈ A.val.subprodSet k ↔
      ∃ a : Fin k → G, Function.Injective a ∧ (∀ i, a i ∈ A) ∧ ∏ i, a i = g := by
  rw [subprodSet_val_eq_powersetCard_image, mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨hBA, hcard⟩ := mem_powersetCard.mp hB
    let e : Fin k ≃ B := (B.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (e i : G), Subtype.val_injective.comp e.injective, fun i ↦ hBA
        (e i).property, ?_⟩
    exact (e.prod_comp (fun x : B ↦ (x : G))).trans (prod_coe_sort B fun x ↦ x)
  · rintro ⟨a, ha, hmem, rfl⟩
    refine ⟨univ.image a, ?_, prod_image fun i _ j _ hij ↦ ha hij⟩
    rw [mem_powersetCard, card_image_of_injective _ ha, card_fin]
    exact ⟨image_subset_iff.mpr fun i _ ↦ hmem i, rfl⟩

/-- Applying an injective monoid homomorphism commutes with taking the restricted `k`-subproduct
set of a `Finset`. -/
@[to_additive subsumSet_val_map_addMonoidHom
/-- Applying an injective additive monoid homomorphism commutes with taking the restricted
`k`-subsum set of a `Finset`. -/]
lemma subprodSet_val_map_hom {F : Type*} [FunLike F G Q] [MonoidHomClass F G Q] {f : F}
    (hf : Function.Injective f) (A : Finset G) (k : ℕ) :
    (A.image f).val.subprodSet k = (A.val.subprodSet k).image f := by
  have hmap : A.image f = A.map ⟨f, hf⟩ := by
    ext x
    simp
  have hval : (A.image f).val = A.val.map f := by
    rw [hmap, map_val]
    rfl
  rw [hval, Multiset.subprodSet_map]

/-- Taking the image of a finset under any monoid homomorphism cannot increase the cardinality of
its restricted `k`-subproduct set. -/
@[to_additive card_subsumSet_val_image_le
/-- Taking the image of a finset under any additive monoid homomorphism cannot increase the
cardinality of its restricted `k`-subsum set. -/]
lemma card_subprodSet_val_image_le {F : Type*} [FunLike F G Q] [MonoidHomClass F G Q]
    (f : F) (A : Finset G) (k : ℕ) :
    #((A.image f).val.subprodSet k) ≤ #(A.val.subprodSet k) := by
  have hle : (A.image f).val ≤ A.val.map f := by
    simpa [image_val] using Multiset.dedup_le (A.val.map f)
  calc
    #((A.image f).val.subprodSet k) ≤ #((A.val.map f).subprodSet k) :=
      card_le_card (Multiset.subprodSet_mono hle)
    _ = #((A.val.subprodSet k).image f) := by rw [Multiset.subprodSet_map]
    _ ≤ #(A.val.subprodSet k) := card_image_le

/-- An injective monoid homomorphism preserves the cardinality of the restricted `k`-subproduct set
of a finset. -/
@[to_additive card_subsumSet_val_image_eq_of_injective
/-- An injective additive monoid homomorphism preserves the cardinality of the restricted `k`-subsum
set of a finset. -/]
lemma card_subprodSet_val_image_eq_of_injective {F : Type*} [FunLike F G Q] [MonoidHomClass F G Q]
    {f : F} (hf : Function.Injective f) (A : Finset G) (k : ℕ) :
    #((A.image f).val.subprodSet k) = #(A.val.subprodSet k) := by
  rw [subprodSet_val_map_hom hf, card_image_of_injective _ hf]

end CommMonoid

section CancelCommMonoid

variable {G : Type*} [CommMonoid G] [IsCancelMul G] [DecidableEq G]

/-- Translating a finset `A` by `c` in a cancellative commutative monoid shifts its restricted
`k`-subproduct set by `c ^ k`. -/
@[to_additive subsumSet_val_vadd
/-- Translating a finset `A` by `c` in a cancellative additive commutative monoid shifts its
restricted `k`-subsum set by `k • c`. -/]
lemma subprodSet_val_smul (c : G) (A : Finset G) (k : ℕ) :
    (c • A).val.subprodSet k = (c ^ k) • A.val.subprodSet k := by
  ext g
  simp only [subprodSet_val_eq_powersetCard_image, mem_smul_finset, smul_eq_mul, mem_image,
    mem_powersetCard]
  constructor
  · rintro ⟨B, ⟨hBcA, hcard⟩, rfl⟩
    have hsub : B ⊆ A.image (c * ·) := by simpa [smul_finset_def] using hBcA
    let C := A.filter (fun x ↦ c * x ∈ B)
    have hCB : C.image (c * ·) = B := by
      ext y
      simp only [C, mem_image, mem_filter]
      refine ⟨fun ⟨x, ⟨_, hxB⟩, hxy⟩ ↦ hxy ▸ hxB, fun hyB ↦ ?_⟩
      obtain ⟨x, hxA, rfl⟩ := mem_image.mp (hsub hyB)
      exact ⟨x, ⟨hxA, hyB⟩, rfl⟩
    have hcardC : #C = k := by
      rw [← hcard, ← hCB, card_image_of_injective _ (mul_right_injective c)]
    refine ⟨∏ x ∈ C, x, ⟨C, ⟨filter_subset _ A, hcardC⟩, rfl⟩, ?_⟩
    rw [← hCB, prod_image fun x _ y _ hxy ↦ mul_right_injective c hxy, prod_mul_distrib,
      prod_const, hcardC]
  · rintro ⟨_, ⟨C, ⟨hCA, hcardC⟩, rfl⟩, rfl⟩
    refine ⟨C.image (c * ·), ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      obtain ⟨x, hxC, rfl⟩ := mem_image.mp hy
      exact mem_smul_finset.mpr ⟨x, hCA hxC, rfl⟩
    · rw [card_image_of_injective _ (mul_right_injective c), hcardC]
    · rw [prod_image fun x _ y _ hxy ↦ mul_right_injective c hxy, prod_mul_distrib, prod_const,
        hcardC]

/-- Translating a finset `A` by `c` in a cancellative commutative monoid preserves the cardinality
of its restricted `k`-subproduct set. -/
@[to_additive card_subsumSet_val_vadd
/-- Translating a finset `A` by `c` in a cancellative additive commutative monoid preserves the
cardinality of its restricted `k`-subsum set. -/]
lemma card_subprodSet_val_smul (c : G) (A : Finset G) (k : ℕ) :
    #((c • A).val.subprodSet k) = #(A.val.subprodSet k) := by
  rw [subprodSet_val_smul]
  change #((A.val.subprodSet k).image ((c ^ k) * ·)) = #(A.val.subprodSet k)
  exact card_image_of_injective _ (mul_right_injective (c ^ k))

end CancelCommMonoid

end Finset

/-! ### Finite-group Cauchy–Davenport bounds via `Nat.minFac` -/

namespace Monoid

/-- In a finite group `G` with `1 < Fintype.card G`, the minimum order of a non-identity element
equals the smallest prime factor `(Fintype.card G).minFac` of `|G|`. -/
@[to_additive
/-- In a finite additive group `G` with `1 < Fintype.card G`, the minimum additive order of a
nonzero element equals the smallest prime factor `(Fintype.card G).minFac` of `|G|`. -/]
lemma minOrder_eq_minFac {G : Type*} [Group G] [Fintype G] (hG : 1 < Fintype.card G) :
    Monoid.minOrder G = (Fintype.card G).minFac := by
  set p := (Fintype.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hG.ne'
  have : Fact p.Prime := ⟨hp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card p (Nat.minFac_dvd (Fintype.card G))
    have hg_ne : g ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hg_ord
      exact hp.ne_one hg_ord.symm
    exact (minOrder_le_orderOf hg_ne (isOfFinOrder_of_finite g)).trans_eq (by simp [hg_ord])
  · refine le_minOrder.mpr fun a ha _ ↦ WithTop.coe_le_coe.mpr ?_
    have hpos : 0 < orderOf a := orderOf_pos a
    have hne1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp ha
    exact Nat.minFac_le_of_dvd (by omega) orderOf_dvd_card

end Monoid

namespace Finset

/-- **Cauchy–Davenport theorem** for finite groups via `Nat.minFac`: for nonempty subsets
`A, B : Finset G` in a finite group `G` with `1 < Fintype.card G`,
`min (Fintype.card G).minFac (#A + #B - 1) ≤ #(A * B)`. -/
@[to_additive
/-- **Cauchy–Davenport theorem** for finite additive groups via `Nat.minFac`: for nonempty subsets
`A, B : Finset G` in a finite additive group `G` with `1 < Fintype.card G`,
`min (Fintype.card G).minFac (#A + #B - 1) ≤ #(A + B)`. -/]
theorem card_mul_ge_min_minFac {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    min (Fintype.card G).minFac (#A + #B - 1) ≤ #(A * B) := by
  have hcd := cauchy_davenport_minOrder_mul hA hB
  rw [Monoid.minOrder_eq_minFac hG] at hcd
  exact WithTop.coe_le_coe.mp ((WithTop.coe_min _ _).trans_le hcd)

@[to_additive]
private lemma prod_finset_nonempty {ι M : Type*} [CommMonoid M] [DecidableEq M]
    (s : Finset ι) {f : ι → Finset M} (hf : ∀ i ∈ s, (f i).Nonempty) :
    (∏ i ∈ s, f i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Iterated Cauchy–Davenport theorem** for finite commutative groups via `Nat.minFac`: for any
finite index set `s : Finset ι` and nonempty subsets `f i : Finset G` (`i ∈ s`) in a finite
commutative group `G` with `1 < Fintype.card G`,
`min (Fintype.card G).minFac (∑ i ∈ s, #(f i) + 1 - #s) ≤ #(∏ i ∈ s, f i)`. -/
@[to_additive
/-- **Iterated Cauchy–Davenport theorem** for finite additive commutative groups via `Nat.minFac`:
for any finite index set `s : Finset ι` and nonempty subsets `f i : Finset G` (`i ∈ s`) in a finite
additive commutative group `G` with `1 < Fintype.card G`,
`min (Fintype.card G).minFac (∑ i ∈ s, #(f i) + 1 - #s) ≤ #(∑ i ∈ s, f i)`. -/]
theorem card_prod_finset_ge_min_minFac {ι G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hG : 1 < Fintype.card G) (s : Finset ι) (f : ι → Finset G)
    (hf : ∀ i ∈ s, (f i).Nonempty) :
    min (Fintype.card G).minFac (∑ i ∈ s, #(f i) + 1 - #s) ≤ #(∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Nonempty := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).Nonempty := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i).Nonempty := prod_finset_nonempty s hfs
    have hih : min (Fintype.card G).minFac (∑ i ∈ s, #(f i) + 1 - #s) ≤ #(∏ i ∈ s, f i) := ih hfs
    have hstep : min (Fintype.card G).minFac (#(f a) + #(∏ i ∈ s, f i) - 1) ≤
        #(f a * ∏ i ∈ s, f i) :=
      card_mul_ge_min_minFac hG hfa hprod_ne
    have hcard_a : 1 ≤ #(f a) := hfa.card_pos
    have hcard_s : #s ≤ ∑ i ∈ s, #(f i) := by
      calc
        #s = ∑ _i ∈ s, 1 := by simp
        _ ≤ ∑ i ∈ s, #(f i) := sum_le_sum fun i hi ↦ (hfs i hi).card_pos
    rw [prod_insert ha, sum_insert ha, card_insert_of_notMem ha]
    omega

end Finset

/-! ### Prime-index subgroups and composite-order bounds -/

namespace AddCommGroup

private lemma minFac_le_minFac_of_dvd {d n : ℕ} (hd : 1 < d) (hdvd : d ∣ n) :
    n.minFac ≤ d.minFac :=
  Nat.minFac_le_of_dvd (Nat.minFac_prime hd.ne').two_le ((Nat.minFac_dvd d).trans hdvd)

private lemma exists_addSubgroup_index_eq_of_nsmul_eq_zero {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ {Q : Type*} [AddCommGroup Q] [Fintype Q],
      Fintype.card Q = n → 1 < n → (∀ q : Q, p • q = 0) → ∃ K : AddSubgroup Q, K.index = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q _ _ hcard hn hexp
    classical
    have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ hn)
    obtain ⟨x, hx⟩ := exists_ne (0 : Q)
    have hdvd : addOrderOf x ∣ p := addOrderOf_dvd_of_nsmul_eq_zero (hexp x)
    have hord : addOrderOf x = p := by
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact absurd (by rw [← one_nsmul x, ← h1, addOrderOf_nsmul_eq_zero]) hx
      · exact hp_eq
    let S : AddSubgroup Q := AddSubgroup.zmultiples x
    have hS_card : Nat.card S = p := (Nat.card_zmultiples x).trans hord
    have hmul : p * S.index = n := by
      rw [← hS_card, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card, hcard]
    have hidx_pos : 0 < S.index := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0, mul_zero] at hmul
      omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hidx_pos) with h1 | hgt1
    · refine ⟨⊥, ?_⟩
      rw [AddSubgroup.index_bot, Nat.card_eq_fintype_card, hcard, ← hmul, ← h1]
      exact Nat.mul_one p
    · have hlt : S.index < n := by
        calc
          S.index = 1 * S.index := (one_mul _).symm
          _ < p * S.index := Nat.mul_lt_mul_of_pos_right hp.one_lt hidx_pos
          _ = n := hmul
      let π := QuotientAddGroup.mk' S
      have hQ'_card : Fintype.card (Q ⧸ S) = S.index := by
        rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
      have hexp' : ∀ q' : Q ⧸ S, p • q' = 0 := by
        intro q'
        obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective S q'
        rw [← map_nsmul, hexp q, map_zero]
      obtain ⟨K', hK'⟩ := ih S.index hlt hQ'_card hgt1 hexp'
      exact ⟨K'.comap π,
        (AddSubgroup.index_comap_of_surjective K' (QuotientAddGroup.mk'_surjective S)).trans hK'⟩

/-- Every finite additive commutative group `G` whose cardinality is divisible by a prime `p`
admits an additive subgroup `H : AddSubgroup G` of index `p`. -/
theorem exists_addSubgroup_index_eq_of_prime_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Fintype.card G) :
    ∃ H : AddSubgroup G, H.index = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  let f : G →+ G :=
    { toFun := fun x ↦ p • x
      map_zero' := nsmul_zero p
      map_add' := fun x y ↦ nsmul_add x y p }
  have hg_ne : g ≠ 0 := by
    rintro rfl
    exact hp.ne_one (by simpa using hg_ord.symm)
  have hg_ker : g ∈ f.ker := by
    change p • g = 0
    rw [← hg_ord, addOrderOf_nsmul_eq_zero]
  have hker_gt1 : 1 < Nat.card f.ker := by
    have hnt : Nontrivial f.ker :=
      ⟨⟨0, f.ker.zero_mem⟩, ⟨g, hg_ker⟩, fun h ↦ hg_ne (congr_arg Subtype.val h).symm⟩
    exact Finite.one_lt_card
  have hrange_pos : 0 < Nat.card f.range := Nat.card_pos
  have hidx_eq : f.range.index = Nat.card f.ker := by
    have h1 := AddSubgroup.card_ker_mul_card_range f
    have h2 := AddSubgroup.card_mul_index f.range
    exact Nat.mul_left_cancel hrange_pos (by rw [h2, mul_comm, h1])
  have hQ_card : Fintype.card (G ⧸ f.range) = f.range.index := by
    rw [← Nat.card_eq_fintype_card, AddSubgroup.index_eq_card]
  have hexp : ∀ q : G ⧸ f.range, p • q = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective f.range q
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩
  obtain ⟨K, hK⟩ := exists_addSubgroup_index_eq_of_nsmul_eq_zero hp (Fintype.card (G ⧸ f.range))
    rfl (by omega) hexp
  exact ⟨K.comap (QuotientAddGroup.mk' f.range),
    (AddSubgroup.index_comap_of_surjective K (QuotientAddGroup.mk'_surjective f.range)).trans hK⟩

/-- Every nontrivial finite additive commutative group `G` admits an additive subgroup of index
`(Fintype.card G).minFac`. -/
theorem exists_addSubgroup_index_eq_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : 1 < Fintype.card G) :
    ∃ H : AddSubgroup G, H.index = (Fintype.card G).minFac :=
  exists_addSubgroup_index_eq_of_prime_dvd (Nat.minFac_prime hG.ne') (Nat.minFac_dvd _)

/-- If `1 < Fintype.card G`, `Fintype.card G` is composite, and `H : AddSubgroup G` has index
`(Fintype.card G).minFac`, then `1 < Fintype.card H`. -/
lemma one_lt_card_of_index_eq_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} [Fintype H] (hG : 1 < Fintype.card G) (hnp : ¬ (Fintype.card G).Prime)
    (hH : H.index = (Fintype.card G).minFac) :
    1 < Fintype.card H := by
  have hmul : Fintype.card H * H.index = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_mul_index H
  have hne0 : Fintype.card H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    omega
  have hne1 : Fintype.card H ≠ 1 := by
    intro h1
    rw [h1, one_mul, hH] at hmul
    exact hnp (hmul ▸ Nat.minFac_prime hG.ne')
  omega

/-- If `1 < Fintype.card G` and `H : AddSubgroup G` has index `(Fintype.card G).minFac`, then
`Fintype.card H < Fintype.card G`. -/
lemma card_lt_of_index_eq_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} [Fintype H] (hG : 1 < Fintype.card G)
    (hH : H.index = (Fintype.card G).minFac) :
    Fintype.card H < Fintype.card G := by
  have hmul : Fintype.card H * (Fintype.card G).minFac = Fintype.card G := by
    rw [← hH]
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_mul_index H
  have hH_pos : 0 < Fintype.card H := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    rw [h0, zero_mul] at hmul
    omega
  calc
    Fintype.card H = Fintype.card H * 1 := (mul_one _).symm
    _ < Fintype.card H * (Fintype.card G).minFac :=
      Nat.mul_lt_mul_of_pos_left (Nat.minFac_prime hG.ne').one_lt hH_pos
    _ = Fintype.card G := hmul

/-- If `1 < Fintype.card G`, `Fintype.card G` is composite, and `H : AddSubgroup G` has index
`(Fintype.card G).minFac`, then `(Fintype.card G).minFac ≤ (Fintype.card H).minFac`. -/
lemma minFac_le_minFac_of_index_eq_minFac {G : Type*} [AddCommGroup G] [Fintype G]
    {H : AddSubgroup G} [Fintype H] (hG : 1 < Fintype.card G) (hnp : ¬ (Fintype.card G).Prime)
    (hH : H.index = (Fintype.card G).minFac) :
    (Fintype.card G).minFac ≤ (Fintype.card H).minFac := by
  have h1 : 1 < Fintype.card H := one_lt_card_of_index_eq_minFac hG hnp hH
  have hdvd : Fintype.card H ∣ Fintype.card G := by
    refine ⟨H.index, ?_⟩
    symm
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_mul_index H
  exact minFac_le_minFac_of_dvd h1 hdvd

end AddCommGroup

/-! ### Sorted coset-fiber decomposition and coset-combination subsums -/

namespace Finset

/-- Every finset `A` in an additive commutative group `G` decomposes over the `m` occupied cosets
of `H : AddSubgroup G` (`m = #(A.image (QuotientAddGroup.mk' H))`) via coset representatives
`a : Fin m → G` in `A` and shifted fibers `A_sub : Fin m → Finset H` containing `0`, ordered so
that `#(A_sub i)` is antitone in `i` and partitioning `A` into disjoint coset slices
`a i +ᵥ (A_sub i).map (Function.Embedding.subtype _)`. -/
theorem exists_sorted_coset_decomp {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) [DecidableEq (G ⧸ H)] (A : Finset G) :
    ∃ (a : Fin #(A.image (QuotientAddGroup.mk' H)) → G)
      (A_sub : Fin #(A.image (QuotientAddGroup.mk' H)) → Finset H),
      (∀ i, a i ∈ A) ∧
      Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)) ∧
      (∀ i, (0 : H) ∈ A_sub i) ∧
      (∀ i j, i ≤ j → #(A_sub j) ≤ #(A_sub i)) ∧
      (∑ i, #(A_sub i) = #A) ∧
      (∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A) ∧
      (∀ x ∈ A, ∃! i, x ∈ a i +ᵥ (A_sub i).map (Function.Embedding.subtype _)) := by
  set π := QuotientAddGroup.mk' H
  set Q := A.image π
  set m := #Q
  let e₀ : Fin m ≃ Q := Q.equivFin.symm
  have hex : ∀ i : Fin m, ∃ x ∈ A, π x = (e₀ i : G ⧸ H) :=
    fun i ↦ mem_image.mp (e₀ i).property
  let a₀ : Fin m → G := fun i ↦ (hex i).choose
  have ha₀_mem : ∀ i, a₀ i ∈ A := fun i ↦ (hex i).choose_spec.1
  have ha₀_proj : ∀ i, π (a₀ i) = (e₀ i : G ⧸ H) := fun i ↦ (hex i).choose_spec.2
  let F₀ : Fin m → Finset G := fun i ↦ A.filter (fun x ↦ π x = π (a₀ i))
  have hsub_mem_H : ∀ (i : Fin m) (x : {x // x ∈ F₀ i}), x.val - a₀ i ∈ H := by
    intro i x
    have hπ : π x.val = π (a₀ i) := (mem_filter.mp x.property).2
    refine (QuotientAddGroup.eq_zero_iff _).mp ?_
    change π (x.val - a₀ i) = 0
    rw [map_sub, hπ, sub_self]
  let emb₀ : ∀ i : Fin m, {x // x ∈ F₀ i} ↪ H := fun i ↦
    ⟨fun x ↦ ⟨x.val - a₀ i, hsub_mem_H i x⟩, fun x y hxy ↦ by
      apply Subtype.ext
      have hval : x.val - a₀ i = y.val - a₀ i := congr_arg Subtype.val hxy
      exact sub_left_inj.mp hval⟩
  let B₀ : Fin m → Finset H := fun i ↦ (F₀ i).attach.map (emb₀ i)
  have hB₀_eq : ∀ i, a₀ i +ᵥ (B₀ i).map (Function.Embedding.subtype _) = F₀ i := by
    intro i
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.mp hy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hw
      obtain ⟨z, _, hz⟩ := mem_map.mp hu
      have hval : z.val - a₀ i = u.val := congr_arg Subtype.val hz
      have hy_eq : a₀ i +ᵥ Function.Embedding.subtype _ u = z.val := by
        change a₀ i + u.val = z.val
        rw [← hval, add_sub_cancel]
      exact hy_eq ▸ z.property
    · intro hy
      refine mem_vadd_finset.mpr ⟨y - a₀ i, ?_, add_sub_cancel (a₀ i) y⟩
      refine mem_map.mpr ⟨⟨y - a₀ i, hsub_mem_H i ⟨y, hy⟩⟩, ?_, rfl⟩
      exact mem_map.mpr ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩
  have hB₀_zero : ∀ i, (0 : H) ∈ B₀ i := by
    intro i
    have haF : a₀ i ∈ F₀ i := mem_filter.mpr ⟨ha₀_mem i, rfl⟩
    refine mem_map.mpr ⟨⟨a₀ i, haF⟩, mem_attach _ _, ?_⟩
    apply Subtype.ext
    exact sub_self (a₀ i)
  have hB₀_card : ∀ i, #(B₀ i) = #(F₀ i) := fun i ↦ by simp [B₀]
  let σ : Equiv.Perm (Fin m) := Tuple.sortDesc (fun i ↦ #(B₀ i))
  let a : Fin m → G := fun i ↦ a₀ (σ i)
  let A_sub : Fin m → Finset H := fun i ↦ B₀ (σ i)
  have hslice : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) = F₀ (σ i) :=
    fun i ↦ hB₀_eq (σ i)
  have hinj : Function.Injective (fun i ↦ π (a i)) := by
    intro i j hij
    have he : (e₀ (σ i) : G ⧸ H) = (e₀ (σ j) : G ⧸ H) := by
      simpa [a, ha₀_proj] using hij
    exact σ.injective (e₀.injective (Subtype.ext he))
  refine ⟨a, A_sub, fun i ↦ ha₀_mem (σ i), hinj, fun i ↦ hB₀_zero (σ i), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Tuple.antitone_sortDesc (fun k ↦ #(B₀ k)) hij
  · calc
      ∑ i : Fin m, #(A_sub i) = ∑ i : Fin m, #(B₀ (σ i)) := rfl
      _ = ∑ i : Fin m, #(B₀ i) := Equiv.sum_comp σ (fun i ↦ #(B₀ i))
      _ = ∑ i : Fin m, #(F₀ i) := sum_congr rfl fun i _ ↦ hB₀_card i
      _ = ∑ i : Fin m, #{x ∈ A | π x = (e₀ i : G ⧸ H)} := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp [F₀, ha₀_proj]
      _ = ∑ q : Q, #{x ∈ A | π x = (q : G ⧸ H)} :=
        e₀.sum_comp (fun q : Q ↦ #{x ∈ A | π x = (q : G ⧸ H)})
      _ = ∑ q ∈ Q, #{x ∈ A | π x = q} := sum_coe_sort Q (fun q ↦ #{x ∈ A | π x = q})
      _ = #A := (card_eq_sum_card_image π A).symm
  · intro i
    rw [hslice i]
    exact filter_subset _ A
  · intro x hxA
    let i₀ : Fin m := σ.symm (e₀.symm ⟨π x, mem_image_of_mem π hxA⟩)
    refine ⟨i₀, ?_, ?_⟩
    · dsimp only
      rw [hslice i₀, mem_filter]
      refine ⟨hxA, ?_⟩
      simp [i₀, ha₀_proj]
    · intro j hj
      rw [hslice j, mem_filter] at hj
      apply hinj
      simpa [a, i₀, ha₀_proj] using hj.2.symm

private lemma mem_pointwise_sum_univ {m : ℕ} {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (f : Fin m → Finset M) (u : M) :
    u ∈ ∑ i : Fin m, f i ↔ ∃ g : Fin m → M, (∀ i, g i ∈ f i) ∧ ∑ i : Fin m, g i = u := by
  suffices ∀ s : Finset (Fin m),
      u ∈ ∑ i ∈ s, f i ↔ ∃ g : Fin m → M, (∀ i ∈ s, g i ∈ f i) ∧ ∑ i ∈ s, g i = u by
    simpa using this univ
  intro s
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simp only [sum_empty, mem_zero, notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun hu ↦ ⟨fun _ ↦ 0, hu.symm⟩, fun ⟨_, hg⟩ ↦ hg.symm⟩
  | insert j s hj ih =>
    rw [sum_insert hj, mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨g₀, hg₀_mem, hg₀_sum⟩ := (ih z).mp hz
      refine ⟨fun i ↦ if i = j then y else g₀ i, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | his
        · simp [hy]
        · have hne : i ≠ j := fun h ↦ hj (h ▸ his)
          simp [hne, hg₀_mem i his]
      · rw [sum_insert hj]
        simp only [↓reduceIte]
        rw [← hg₀_sum]
        congr 1
        refine sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [hne]
    · rintro ⟨g, hg_mem, rfl⟩
      refine ⟨g j, hg_mem j (mem_insert_self j s), ∑ i ∈ s, g i, ?_, (sum_insert hj).symm⟩
      exact (ih _).mpr ⟨g, fun i hi ↦ hg_mem i (mem_insert_of_mem hi), rfl⟩

/-- **Coset-combination restricted subsum lemma**: given `m` representatives `a : Fin m → G` in
distinct cosets of `H : AddSubgroup G`, subset fibers `A_sub : Fin m → Finset H` with
`a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A`, and non-negative sizes `l : Fin m → ℕ`
with `l i ≤ #(A_sub i)` and `∑ i, l i = k`, let `b := ∑ i, l i • a i` and
`U := ∑ i, (A_sub i).val.subsumSet (l i)`. Then `b +ᵥ U.map (Function.Embedding.subtype _)` lies
inside `A.val.subsumSet k`, projects entirely to the single coset `∑ i, l i • π (a i)` in `G ⧸ H`,
has cardinality `#U`, and `U` is nonempty. -/
theorem coset_subsumSet_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : AddSubgroup G} {A : Finset G} {m k : ℕ} {a : Fin m → G} {A_sub : Fin m → Finset H}
    (hinj : Function.Injective (fun i ↦ QuotientAddGroup.mk' H (a i)))
    (hsub : ∀ i, a i +ᵥ (A_sub i).map (Function.Embedding.subtype _) ⊆ A)
    {l : Fin m → ℕ} (hl_le : ∀ i, l i ≤ #(A_sub i)) (hl_sum : ∑ i : Fin m, l i = k) :
    let b := ∑ i : Fin m, l i • a i
    let U := ∑ i : Fin m, (A_sub i).val.subsumSet (l i)
    b +ᵥ U.map (Function.Embedding.subtype _) ⊆ A.val.subsumSet k ∧
      (∀ x ∈ b +ᵥ U.map (Function.Embedding.subtype _),
        QuotientAddGroup.mk' H x = ∑ i : Fin m, l i • QuotientAddGroup.mk' H (a i)) ∧
      #(b +ᵥ U.map (Function.Embedding.subtype _)) = #U ∧
      U.Nonempty := by
  dsimp only
  set π := QuotientAddGroup.mk' H
  set b := ∑ i : Fin m, l i • a i
  set U := ∑ i : Fin m, (A_sub i).val.subsumSet (l i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp hx
    obtain ⟨u, huU, rfl⟩ := mem_map.mp hy
    obtain ⟨u_sub, hu_mem, rfl⟩ := (mem_pointwise_sum_univ _ u).mp huU
    have hexS : ∀ i : Fin m, ∃ S ⊆ A_sub i, #S = l i ∧ ∑ z ∈ S, z = u_sub i := by
      intro i
      have hmem := hu_mem i
      rw [subsumSet_val_eq_powersetCard_image, mem_image] at hmem
      obtain ⟨S, hS, hsum⟩ := hmem
      obtain ⟨hSA, hScard⟩ := mem_powersetCard.mp hS
      exact ⟨S, hSA, hScard, hsum⟩
    choose S hSA hScard hSsum using hexS
    let T : Fin m → Finset G := fun i ↦ a i +ᵥ (S i).map (Function.Embedding.subtype _)
    have hTA : ∀ i, T i ⊆ A := by
      intro i
      refine Subset.trans ?_ (hsub i)
      exact vadd_finset_subset_vadd_finset (map_subset_map.mpr (hSA i))
    have hT_proj : ∀ (i : Fin m) {z : G}, z ∈ T i → π z = π (a i) := by
      intro i z hz
      obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.mp hz
      obtain ⟨v, _, rfl⟩ := mem_map.mp hw
      have hv0 : π (v : G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr v.property
      simp [vadd_eq_add, map_add, hv0]
    have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint T := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun z hzi hzj ↦ hij (hinj ?_)
      exact (hT_proj i hzi).symm.trans (hT_proj j hzj)
    have hT_card : ∀ i, #(T i) = l i := by
      intro i
      rw [card_vadd_finset, card_map, hScard i]
    have hT_sum : ∀ i, ∑ z ∈ T i, z = l i • a i + (u_sub i : G) := by
      intro i
      have hT_eq : T i = (S i).image (fun v : H ↦ a i + (v : G)) := by
        ext z
        simp [T, mem_vadd_finset, vadd_eq_add]
      rw [hT_eq, sum_image fun v₁ _ v₂ _ hv ↦ Subtype.ext (add_left_cancel hv),
        sum_add_distrib, sum_const, hScard i, ← hSsum i]
      congr 1
      exact (map_sum H.subtype (fun v ↦ v) (S i)).symm
    let B : Finset G := univ.biUnion T
    have hBA : B ⊆ A := biUnion_subset.mpr fun i _ ↦ hTA i
    have hB_card : #B = k := by
      rw [card_biUnion hdisj]
      simpa [hT_card] using hl_sum
    have hB_sum : ∑ z ∈ B, z = b +ᵥ (Function.Embedding.subtype _ (∑ i : Fin m, u_sub i)) := by
      rw [sum_biUnion hdisj]
      calc
        ∑ i : Fin m, ∑ z ∈ T i, z = ∑ i : Fin m, (l i • a i + (u_sub i : G)) :=
          sum_congr rfl fun i _ ↦ hT_sum i
        _ = (∑ i : Fin m, l i • a i) + ∑ i : Fin m, (u_sub i : G) := sum_add_distrib
        _ = b +ᵥ (Function.Embedding.subtype _ (∑ i : Fin m, u_sub i)) := by
          change b + ∑ i : Fin m, H.subtype (u_sub i) = b + H.subtype (∑ i : Fin m, u_sub i)
          rw [map_sum]
    rw [subsumSet_val_eq_powersetCard_image, mem_image]
    exact ⟨B, mem_powersetCard.mpr ⟨hBA, hB_card⟩, hB_sum⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp hx
    obtain ⟨u, _, rfl⟩ := mem_map.mp hy
    have hu0 : π (u : G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.property
    simp [b, vadd_eq_add, map_add, map_sum, map_nsmul, hu0]
  · rw [card_vadd_finset, card_map]
  · exact sum_finset_nonempty univ fun i _ ↦ Multiset.subsumSet_nonempty_iff.mpr (hl_le i)

/-! ### Natural-number prefix-dominance Abel summation and `ZMod 6` witnesses -/

/-- **Prefix-dominance Abel summation inequality on `ℕ`**: if `x : ℕ → ℕ` is nonincreasing on
`{0, …, n - 1}` and every prefix sum `∑ i ∈ range (r + 1), c i` (`r < n`) is at least
`k * (r + 1)`, then `k * ∑ i ∈ range n, x i ≤ ∑ i ∈ range n, c i * x i`. -/
theorem mul_sum_le_sum_mul_of_prefix_le {n k : ℕ} {c x : ℕ → ℕ}
    (hx : ∀ i j, i ≤ j → j < n → x j ≤ x i)
    (hc : ∀ r < n, k * (r + 1) ≤ ∑ i ∈ range (r + 1), c i) :
    k * ∑ i ∈ range n, x i ≤ ∑ i ∈ range n, c i * x i := by
  have hfc : ∀ m ≤ n, ∑ _i ∈ range m, (k : ℤ) ≤ ∑ i ∈ range m, (c i : ℤ) := by
    intro m hm
    cases m with
    | zero => simp
    | succ r =>
      have hcr : ((k * (r + 1) : ℕ) : ℤ) ≤ ∑ i ∈ range (r + 1), (c i : ℤ) := by
        exact_mod_cast hc r hm
      simpa [mul_comm] using hcr
  have hg : AntitoneOn (fun i ↦ (x i : ℤ)) (Set.Iio n) := by
    intro i _ j hj hij
    exact Int.ofNat_le.mpr (hx i j hij (Set.mem_Iio.mp hj))
  have h_int := sum_mul_le_sum_mul_of_sum_range_le hfc (fun i ↦ Int.natCast_nonneg (x i)) hg
  rw [← Finset.mul_sum] at h_int
  exact_mod_cast h_int

/-- Sharpness witness for `Finset.card_add_ge_min_minFac` in `ZMod 6`: the subgroup
`A = B = {0, 3}` satisfies `#(A + B) = (Fintype.card (ZMod 6)).minFac = 2 < #A + #B - 1`, showing
that the `minFac` term in the finite-group Cauchy–Davenport bound is attained and cannot be
omitted. -/
theorem exists_card_add_eq_minFac_zmod6 :
    ∃ A B : Finset (ZMod 6), A.Nonempty ∧ B.Nonempty ∧
      #(A + B) = (Fintype.card (ZMod 6)).minFac ∧ #(A + B) < #A + #B - 1 := by
  have hmin6 : (6 : ℕ).minFac = 2 :=
    le_antisymm (Nat.minFac_le_of_dvd (by decide) (by decide))
      (Nat.minFac_prime (by decide)).two_le
  refine ⟨{0, 3}, {0, 3}, by decide, by decide, ?_, by decide⟩
  rw [ZMod.card, hmin6]
  decide

end Finset

namespace AddCommGroup

/-- Non-vacuity witness in `ZMod 6` for composite-order subgroup reduction along `Nat.minFac`:
`ZMod 6` has composite cardinality `6 > 1` and admits an additive subgroup `H` of index
`(Fintype.card (ZMod 6)).minFac = 2` with `Nat.card H = 3`, satisfying `1 < Nat.card H < 6` and
`(Fintype.card (ZMod 6)).minFac < (Nat.card H).minFac`. -/
theorem exists_index_minFac_zmod6 :
    1 < Fintype.card (ZMod 6) ∧ ¬ (Fintype.card (ZMod 6)).Prime ∧
      ∃ H : AddSubgroup (ZMod 6),
        H.index = (Fintype.card (ZMod 6)).minFac ∧
        1 < Nat.card H ∧
        Nat.card H < Fintype.card (ZMod 6) ∧
        (Fintype.card (ZMod 6)).minFac < (Nat.card H).minFac := by
  have hcard : Fintype.card (ZMod 6) = 6 := ZMod.card 6
  have hmin6 : (6 : ℕ).minFac = 2 :=
    le_antisymm (Nat.minFac_le_of_dvd (by decide) (by decide))
      (Nat.minFac_prime (by decide)).two_le
  have hmin3 : (3 : ℕ).minFac = 3 := Nat.Prime.minFac_eq Nat.prime_three
  have hG : 1 < Fintype.card (ZMod 6) := by rw [hcard]; decide
  have hnp : ¬ (Fintype.card (ZMod 6)).Prime := by rw [hcard]; decide
  obtain ⟨H, hH⟩ := exists_addSubgroup_index_eq_minFac hG
  have hmul : Nat.card H * 2 = 6 := by
    have hm : Nat.card H * H.index = Nat.card (ZMod 6) := AddSubgroup.card_mul_index H
    rw [hH, Nat.card_eq_fintype_card (α := ZMod 6), hcard, hmin6] at hm
    exact hm
  have hH_card : Nat.card H = 3 := by omega
  refine ⟨hG, hnp, H, hH, ?_, ?_, ?_⟩
  · rw [hH_card]; decide
  · rw [hH_card, hcard]; decide
  · rw [hH_card, hcard, hmin6, hmin3]; decide

end AddCommGroup
