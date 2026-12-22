module

public import PaperLib.GroupTheory.Coset.Cover
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Bryce–Fedri–Serena Prime-Element Coverings and Coset Intersection Counting

This module develops two elementary group-theoretic tools used in Sylow intersection and
normalizer-covering arguments, without unnecessary finiteness, commutativity, or decidability
hypotheses:
1. **Bryce–Fedri–Serena Prime-Element Cover Lemma**: in any irredundant finite subgroup covering
   of an arbitrary group `G` by at most `p` subgroups (`p` prime), every `p`-element lies in the
   intersection of all covering subgroups, together with the `IsPGroup p (zpowers x)` formulation,
   the subcover corollary for arbitrary finite subgroup coverings of size `≤ p`, and the sharpness
   witness on `Multiplicative (ZMod 2 × ZMod 2)` (`p = 2 < 3`).
2. **Coset intersection and product-coset counting**: identification of `H ∩ (K * {g})`,
   `H ∩ ({g} * K)`, and pairwise right/left coset intersections as cosets of `H ⊓ K`, exact
   cardinality equalities via `Nat.card`, nonemptiness under subgroup factorizations
   `(H : Set G) * (K : Set G) = Set.univ`, the coset-counting formula
   `Nat.card ((H : Set G) * (K : Set G)) / Nat.card H` for finite groups, and concrete
   `[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)`.

## Main declarations

- `Subgroup.inter_rightCoset_eq_rightCoset_inf`, `Subgroup.inter_leftCoset_eq_leftCoset_inf`,
  `Subgroup.rightCoset_inter_rightCoset_eq_rightCoset_inf`,
  `Subgroup.leftCoset_inter_leftCoset_eq_leftCoset_inf`: coset intersection identifications.
- `Subgroup.natCard_inter_rightCoset_eq_natCard_inf`,
  `Subgroup.natCard_inter_leftCoset_eq_natCard_inf`,
  `Subgroup.natCard_mul_inter_mul_eq_natCard_inf`,
  `Subgroup.natCard_leftCoset_inter_leftCoset_eq_natCard_inf`: `Nat.card` equalities for nonempty
  coset intersections.
- `Subgroup.rightCoset_inter_rightCoset_nonempty_of_mul_eq_univ`,
  `Subgroup.leftCoset_inter_leftCoset_nonempty_of_mul_eq_univ`: guaranteed intersection under
  subgroup factorizations `H * K = Set.univ`.
- `Subgroup.natCard_mul_div_eq_natCard_rightCosets_inter_nonempty`,
  `Subgroup.natCard_mul_div_eq_natCard_leftCosets_inter_nonempty`: coset-counting formulas for
  subgroup products in finite groups.
- `Subgroup.mem_biInf_of_isIrredundantLeftCosetCover_one`,
  `Subgroup.mem_biInf_of_isIrredundantLeftCosetCover_one_of_isPGroup`,
  `Subgroup.exists_subset_isIrredundantLeftCosetCover_one_mem_biInf`: Bryce–Fedri–Serena
  prime-element cover lemma and subcover corollary.
- `Subgroup.exists_isIrredundantLeftCosetCover_one_kleinFour_sharp`,
  `Subgroup.permFinThree_coset_inter_witness`,
  `Subgroup.permFinThree_natCard_mul_div_witness`: `[Nontrivial]` sharpness and concrete witnesses.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Coset intersections and product-coset counting -/

section CosetIntersections

variable {G : Type*} [Group G]

private lemma mem_mul_singleton_iff (S : Set G) (g x : G) :
    x ∈ S * ({g} : Set G) ↔ x * g⁻¹ ∈ S := by
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ha, _, hb, hab⟩ ↦ by subst hb; subst hab; simpa using ha,
    fun h ↦ ⟨x * g⁻¹, h, g, rfl, inv_mul_cancel_right x g⟩⟩

private lemma mem_singleton_mul_iff (S : Set G) (g x : G) :
    x ∈ ({g} : Set G) * S ↔ g⁻¹ * x ∈ S := by
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, ha, _, hb, hab⟩ ↦ by subst ha; subst hab; simpa using hb,
    fun h ↦ ⟨g, rfl, g⁻¹ * x, h, mul_inv_cancel_left g x⟩⟩

private lemma rightCoset_eq_of_mem {H : Subgroup G} {x h : G} (hh : h ∈ (H : Set G) * {x}) :
    (H : Set G) * {x} = (H : Set G) * {h} := by
  rw [mem_mul_singleton_iff] at hh; ext y
  simp only [mem_mul_singleton_iff, SetLike.mem_coe]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have h1 := H.mul_mem hy (H.inv_mem hh)
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc y, inv_mul_cancel, mul_one] at h1
  · have h1 := H.mul_mem hy hh; rwa [← mul_assoc, inv_mul_cancel_right] at h1

private lemma leftCoset_eq_of_mem {H : Subgroup G} {x h : G}
    (hh : h ∈ ({x} : Set G) * (H : Set G)) :
    ({x} : Set G) * (H : Set G) = {h} * (H : Set G) := by
  rw [mem_singleton_mul_iff] at hh; ext y
  simp only [mem_singleton_mul_iff, SetLike.mem_coe]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have h1 := H.mul_mem (H.inv_mem hh) hy
    rwa [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc x, mul_inv_cancel, one_mul] at h1
  · have h1 := H.mul_mem hh hy; rwa [mul_assoc, mul_inv_cancel_left] at h1

/-- If `h ∈ ((H : Set G) * {y}) ∩ ((K : Set G) * {z})`, then the intersection equals the right
coset `((H ⊓ K : Subgroup G) : Set G) * {h}`. -/
theorem rightCoset_inter_rightCoset_eq_rightCoset_inf {H K : Subgroup G} {y z h : G}
    (hh : h ∈ ((H : Set G) * {y}) ∩ ((K : Set G) * {z})) :
    ((H : Set G) * {y}) ∩ ((K : Set G) * {z}) = ((H ⊓ K : Subgroup G) : Set G) * {h} := by
  rw [rightCoset_eq_of_mem hh.1, rightCoset_eq_of_mem hh.2]; ext x
  simp only [Set.mem_inter_iff, mem_mul_singleton_iff, SetLike.mem_coe, mem_inf]

/-- Symmetric left-coset version: if `h ∈ ({y} * (H : Set G)) ∩ ({z} * (K : Set G))`, then the
intersection equals the left coset `{h} * ((H ⊓ K : Subgroup G) : Set G)`. -/
theorem leftCoset_inter_leftCoset_eq_leftCoset_inf {H K : Subgroup G} {y z h : G}
    (hh : h ∈ ({y} * (H : Set G)) ∩ ({z} * (K : Set G))) :
    ({y} * (H : Set G)) ∩ ({z} * (K : Set G)) = {h} * ((H ⊓ K : Subgroup G) : Set G) := by
  rw [leftCoset_eq_of_mem hh.1, leftCoset_eq_of_mem hh.2]; ext x
  simp only [Set.mem_inter_iff, mem_singleton_mul_iff, SetLike.mem_coe, mem_inf]

/-- If `h ∈ (H : Set G) ∩ ((K : Set G) * {g})`, then
`(H : Set G) ∩ ((K : Set G) * {g}) = ((H ⊓ K : Subgroup G) : Set G) * {h}`. -/
theorem inter_rightCoset_eq_rightCoset_inf {H K : Subgroup G} {g h : G}
    (hh : h ∈ (H : Set G) ∩ ((K : Set G) * {g})) :
    (H : Set G) ∩ ((K : Set G) * {g}) = ((H ⊓ K : Subgroup G) : Set G) * {h} := by
  have h1 : (H : Set G) = (H : Set G) * {1} := by simp
  rw [h1] at hh ⊢; exact rightCoset_inter_rightCoset_eq_rightCoset_inf hh

/-- Symmetric left-coset version of `Subgroup.inter_rightCoset_eq_rightCoset_inf`:
if `h ∈ (H : Set G) ∩ ({g} * (K : Set G))`, then
`(H : Set G) ∩ ({g} * (K : Set G)) = {h} * ((H ⊓ K : Subgroup G) : Set G)`. -/
theorem inter_leftCoset_eq_leftCoset_inf {H K : Subgroup G} {g h : G}
    (hh : h ∈ (H : Set G) ∩ ({g} * (K : Set G))) :
    (H : Set G) ∩ ({g} * (K : Set G)) = {h} * ((H ⊓ K : Subgroup G) : Set G) := by
  have h1 : (H : Set G) = {1} * (H : Set G) := by simp
  rw [h1] at hh ⊢; exact leftCoset_inter_leftCoset_eq_leftCoset_inf hh

private lemma natCard_mul_singleton (S : Set G) (g : G) :
    Nat.card (S * ({g} : Set G) : Set G) = Nat.card S :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val * g⁻¹, (mem_mul_singleton_iff S g x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val * g, (mem_mul_singleton_iff S g (y.val * g)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_right x.val g)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_right y.val g) }

private lemma natCard_singleton_mul (S : Set G) (g : G) :
    Nat.card (({g} : Set G) * S : Set G) = Nat.card S :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨g⁻¹ * x.val, (mem_singleton_mul_iff S g x.val).mp x.property⟩
      invFun := fun y ↦ ⟨g * y.val, (mem_singleton_mul_iff S g (g * y.val)).mpr (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left g x.val)
      right_inv := fun y ↦ Subtype.ext (inv_mul_cancel_left g y.val) }

/-- Whenever `(H : Set G) ∩ ((K : Set G) * {g})` is nonempty, its cardinality equals
`Nat.card ↥(H ⊓ K)`. -/
theorem natCard_inter_rightCoset_eq_natCard_inf {H K : Subgroup G} {g : G}
    (hne : ((H : Set G) ∩ ((K : Set G) * {g})).Nonempty) :
    Nat.card (((H : Set G) ∩ ((K : Set G) * {g})) : Set G) = Nat.card ↥(H ⊓ K) := by
  rcases hne with ⟨h, hh⟩; rw [inter_rightCoset_eq_rightCoset_inf hh, natCard_mul_singleton]; rfl

/-- Symmetric left-coset version: whenever `(H : Set G) ∩ ({g} * (K : Set G))` is nonempty, its
cardinality equals `Nat.card ↥(H ⊓ K)`. -/
theorem natCard_inter_leftCoset_eq_natCard_inf {H K : Subgroup G} {g : G}
    (hne : ((H : Set G) ∩ ({g} * (K : Set G))).Nonempty) :
    Nat.card (((H : Set G) ∩ ({g} * (K : Set G))) : Set G) = Nat.card ↥(H ⊓ K) := by
  rcases hne with ⟨h, hh⟩; rw [inter_leftCoset_eq_leftCoset_inf hh, natCard_singleton_mul]; rfl

/-- Whenever `((H : Set G) * {y}) ∩ ((K : Set G) * {z})` is nonempty, its cardinality equals
`Nat.card ↥(H ⊓ K)`. -/
theorem natCard_mul_inter_mul_eq_natCard_inf {H K : Subgroup G} {y z : G}
    (hne : (((H : Set G) * {y}) ∩ ((K : Set G) * {z})).Nonempty) :
    Nat.card ((((H : Set G) * {y}) ∩ ((K : Set G) * {z})) : Set G) = Nat.card ↥(H ⊓ K) := by
  rcases hne with ⟨h, hh⟩
  rw [rightCoset_inter_rightCoset_eq_rightCoset_inf hh, natCard_mul_singleton]; rfl

/-- Symmetric left-coset version: whenever `({y} * (H : Set G)) ∩ ({z} * (K : Set G))` is nonempty,
its cardinality equals `Nat.card ↥(H ⊓ K)`. -/
theorem natCard_leftCoset_inter_leftCoset_eq_natCard_inf {H K : Subgroup G} {y z : G}
    (hne : (({y} * (H : Set G)) ∩ ({z} * (K : Set G))).Nonempty) :
    Nat.card ((({y} * (H : Set G)) ∩ ({z} * (K : Set G))) : Set G) = Nat.card ↥(H ⊓ K) := by
  rcases hne with ⟨h, hh⟩
  rw [leftCoset_inter_leftCoset_eq_leftCoset_inf hh, natCard_singleton_mul]; rfl

/-- If `(H : Set G) * (K : Set G) = Set.univ`, then every right coset of `H` meets every right
coset of `K`. -/
theorem rightCoset_inter_rightCoset_nonempty_of_mul_eq_univ {H K : Subgroup G}
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (y z : G) :
    (((H : Set G) * {y}) ∩ ((K : Set G) * {z})).Nonempty := by
  rcases Set.mem_mul.mp (hHK ▸ Set.mem_univ (y * z⁻¹)) with ⟨a, ha, b, hb, hab⟩
  refine ⟨a⁻¹ * y, ?_, ?_⟩
  · rw [mem_mul_singleton_iff]; simpa [mul_assoc] using H.inv_mem ha
  · rw [mem_mul_singleton_iff, mul_assoc, ← hab, inv_mul_cancel_left]; exact hb

/-- If `(H : Set G) * (K : Set G) = Set.univ`, then every left coset of `H` meets every left coset
of `K`. -/
theorem leftCoset_inter_leftCoset_nonempty_of_mul_eq_univ {H K : Subgroup G}
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (y z : G) :
    (({y} * (H : Set G)) ∩ ({z} * (K : Set G))).Nonempty := by
  rcases Set.mem_mul.mp (hHK ▸ Set.mem_univ (y⁻¹ * z)) with ⟨a, ha, b, hb, hab⟩
  refine ⟨y * a, ?_, ?_⟩
  · rw [mem_singleton_mul_iff]; simpa [mul_assoc] using ha
  · rw [mem_singleton_mul_iff]
    have hEq : z⁻¹ * (y * a) = b⁻¹ := by
      have h1 : y * a * b = z := by rw [mul_assoc, hab, mul_inv_cancel_left]
      calc z⁻¹ * (y * a) = z⁻¹ * (y * a * b) * b⁻¹ := by simp [mul_assoc]
        _ = b⁻¹ := by rw [h1, inv_mul_cancel, one_mul]
    rw [hEq]; exact K.inv_mem hb

/-- For a finite group `G` and subgroups `H, K ≤ G`, `Nat.card ((H : Set G) * (K : Set G)) /
Nat.card H` equals the number of right cosets `(H : Set G) * {x}` having nonempty intersection
with `K`. -/
theorem natCard_mul_div_eq_natCard_rightCosets_inter_nonempty [Finite G] (H K : Subgroup G) :
    Nat.card (((H : Set G) * (K : Set G)) : Set G) / Nat.card H =
      Nat.card {c : Set G | (∃ x : G, c = (H : Set G) * {x}) ∧ (c ∩ (K : Set G)).Nonempty} := by
  classical
  have hset : {c : Set G | (∃ x : G, c = (H : Set G) * {x}) ∧ (c ∩ (K : Set G)).Nonempty} =
      (fun k : G ↦ (H : Set G) * {k}) '' (K : Set G) := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨k, hkH, hkK⟩⟩; exact ⟨k, hkK, (rightCoset_eq_of_mem hkH).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, ⟨k, (mem_mul_singleton_iff (H : Set G) k k).mpr (by simp), hk⟩⟩
  have hinv_card : Nat.card (((H : Set G) * (K : Set G)) : Set G) =
      Nat.card (((K : Set G) * (H : Set G)) : Set G) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val⁻¹, by
          rcases Set.mem_mul.mp x.property with ⟨a, ha, b, hb, hx⟩
          exact hx ▸ mul_inv_rev a b ▸ Set.mem_mul.mpr ⟨b⁻¹, K.inv_mem hb, a⁻¹, H.inv_mem ha, rfl⟩⟩
        invFun := fun y ↦ ⟨y.val⁻¹, by
          rcases Set.mem_mul.mp y.property with ⟨b, hb, a, ha, hy⟩
          exact hy ▸ mul_inv_rev b a ▸ Set.mem_mul.mpr ⟨a⁻¹, H.inv_mem ha, b⁻¹, K.inv_mem hb, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (inv_inv x.val)
        right_inv := fun y ↦ Subtype.ext (inv_inv y.val) }
  rw [hset, hinv_card, Subgroup.card_mul_eq_card_subgroup_mul_card_quotient H (K : Set G),
    Nat.mul_div_cancel_left _ Nat.card_pos]
  have hbi : Function.Bijective (fun q : ((↑) : G → G ⧸ H) '' (K : Set G) ↦
      (⟨(H : Set G) * {q.val.out⁻¹}, by
        rcases q.property with ⟨k, hk, hkq⟩
        have hrel : k⁻¹ * q.val.out ∈ H := by rw [← QuotientGroup.eq, hkq, QuotientGroup.out_eq']
        refine ⟨k⁻¹, K.inv_mem hk, (rightCoset_eq_of_mem ?_).symm⟩
        rw [mem_mul_singleton_iff, inv_inv]; exact hrel⟩ :
        ↥((fun k : G ↦ (H : Set G) * {k}) '' (K : Set G)))) := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨_, ⟨k, hk, rfl⟩⟩ ↦ ?_⟩
    · have hset_eq : (H : Set G) * {q₁.val.out⁻¹} = (H : Set G) * {q₂.val.out⁻¹} :=
        congrArg Subtype.val heq
      have hmem : q₁.val.out⁻¹ ∈ (H : Set G) * {q₂.val.out⁻¹} := by
        rw [← hset_eq, mem_mul_singleton_iff]; simp
      rw [mem_mul_singleton_iff, inv_inv] at hmem; refine Subtype.ext ?_
      rw [← QuotientGroup.out_eq' q₁.val, ← QuotientGroup.out_eq' q₂.val, QuotientGroup.eq]; exact
          hmem
    · refine ⟨⟨((k⁻¹ : G) : G ⧸ H), ⟨k⁻¹, K.inv_mem hk, rfl⟩⟩, Subtype.ext ?_⟩
      have hrel : k * (((k⁻¹ : G) : G ⧸ H)).out ∈ H := by
        simpa [inv_inv] using QuotientGroup.eq.mp (QuotientGroup.out_eq' ((k⁻¹ : G) : G ⧸ H)).symm
      exact rightCoset_eq_of_mem ((mem_mul_singleton_iff (H : Set G) _ k).mpr
        (by rw [inv_inv]; exact hrel))
  exact Nat.card_congr (Equiv.ofBijective _ hbi)

/-- Symmetric left-coset version: for a finite group `G` and subgroups `H, K ≤ G`,
`Nat.card ((K : Set G) * (H : Set G)) / Nat.card H` equals the number of left cosets
`{x} * (H : Set G)` having nonempty intersection with `K`. -/
theorem natCard_mul_div_eq_natCard_leftCosets_inter_nonempty [Finite G] (H K : Subgroup G) :
    Nat.card (((K : Set G) * (H : Set G)) : Set G) / Nat.card H =
      Nat.card {c : Set G | (∃ x : G, c = {x} * (H : Set G)) ∧ (c ∩ (K : Set G)).Nonempty} := by
  classical
  have hset : {c : Set G | (∃ x : G, c = {x} * (H : Set G)) ∧ (c ∩ (K : Set G)).Nonempty} =
      (fun k : G ↦ {k} * (H : Set G)) '' (K : Set G) := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨k, hkH, hkK⟩⟩; exact ⟨k, hkK, (leftCoset_eq_of_mem hkH).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, ⟨k, (mem_singleton_mul_iff (H : Set G) k k).mpr (by simp), hk⟩⟩
  rw [hset, Subgroup.card_mul_eq_card_subgroup_mul_card_quotient H (K : Set G),
    Nat.mul_div_cancel_left _ Nat.card_pos]
  have hbi : Function.Bijective (fun q : ((↑) : G → G ⧸ H) '' (K : Set G) ↦
      (⟨{q.val.out} * (H : Set G), by
        rcases q.property with ⟨k, hk, hkq⟩
        have hrel : k⁻¹ * q.val.out ∈ H := by rw [← QuotientGroup.eq, hkq, QuotientGroup.out_eq']
        refine ⟨k, hk, leftCoset_eq_of_mem ?_⟩; rw [mem_singleton_mul_iff]; exact hrel⟩ :
        ↥((fun k : G ↦ {k} * (H : Set G)) '' (K : Set G)))) := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨_, ⟨k, hk, rfl⟩⟩ ↦ ?_⟩
    · have hset_eq : ({q₁.val.out} : Set G) * (H : Set G) = {q₂.val.out} * (H : Set G) :=
        congrArg Subtype.val heq
      have hmem : q₁.val.out ∈ ({q₂.val.out} : Set G) * (H : Set G) := by
        rw [← hset_eq, mem_singleton_mul_iff]; simp
      rw [mem_singleton_mul_iff] at hmem; refine Subtype.ext ?_
      rw [← QuotientGroup.out_eq' q₁.val, ← QuotientGroup.out_eq' q₂.val, QuotientGroup.eq]
      simpa using H.inv_mem hmem
    · refine ⟨⟨(k : G ⧸ H), ⟨k, hk, rfl⟩⟩, Subtype.ext ?_⟩
      have hrel : k⁻¹ * ((k : G ⧸ H)).out ∈ H := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      exact (leftCoset_eq_of_mem ((mem_singleton_mul_iff (H : Set G) k _).mpr hrel)).symm
  exact Nat.card_congr (Equiv.ofBijective _ hbi)

end CosetIntersections

/-! ### 2. Bryce–Fedri–Serena Prime-Element Cover Lemma -/

section BryceFedriSerena

variable {G ι : Type*} [Group G]

/-- **Bryce–Fedri–Serena Prime-Element Cover Lemma**: in any irredundant finite subgroup covering
`Subgroup.IsIrredundantLeftCosetCover s H (fun _ ↦ 1)` of an arbitrary group `G` by at most `p`
subgroups (`p` prime), every `p`-element `x : G` (`∃ k, x ^ p ^ k = 1`) belongs to
`⨅ i ∈ s, H i`. -/
theorem mem_biInf_of_isIrredundantLeftCosetCover_one {s : Finset ι} {H : ι → Subgroup G}
    (hcov : IsIrredundantLeftCosetCover s H (fun _ ↦ (1 : G))) {p : ℕ} (hp : p.Prime)
    (hcard : s.card ≤ p) {x : G} (hx : ∃ k : ℕ, x ^ p ^ k = 1) :
    x ∈ ⨅ i ∈ s, H i := by
  classical
  rcases isIrredundantLeftCosetCover_iff.mp hcov with ⟨hcov_univ, hcov_irr⟩
  simp only [one_smul] at hcov_univ hcov_irr
  rw [mem_iInf]; intro j₀; rw [mem_iInf]; intro hj₀; by_contra hx_not
  set X : Subgroup G := zpowers x
  have hX_fin : Finite X := by
    rcases hx with ⟨k, hk⟩
    exact finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.pos k, hk⟩)
  obtain ⟨m, _, hm_ord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hx.choose_spec)
  have hX_card : Nat.card X = p ^ m := by rw [Nat.card_zpowers, hm_ord]
  have hm_pos : 1 ≤ m := by
    by_contra hm0; rw [show m = 0 by omega, pow_zero] at hm_ord
    exact hx_not (orderOf_eq_one_iff.mp hm_ord ▸ (H j₀).one_mem)
  obtain ⟨g, hg_not⟩ := Set.nonempty_compl.mpr (hcov_irr j₀ hj₀)
  let s₁ : Finset ι := s.filter fun i ↦ X ≤ H i
  let s₂ : Finset ι := s.filter fun i ↦ ¬ X ≤ H i
  have hs₁_nonempty : s₁.Nonempty := by
    obtain ⟨i₀, hi₀, hxi₀⟩ := Set.mem_iUnion₂.mp (hcov_univ ▸ Set.mem_univ x)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, zpowers_le.mpr hxi₀⟩⟩
  have hs₂_card : s₂.card ≤ p - 1 := by
    have hadd : s₁.card + s₂.card = s.card := Finset.card_filter_add_card_filter_not _
    have hs₁_pos : 1 ≤ s₁.card := Finset.one_le_card.mpr hs₁_nonempty; omega
  have hg_not_s₁ : ∀ i ∈ s₁, g ∉ H i := fun i hi hgi ↦ by
    rcases Finset.mem_filter.mp hi with ⟨hi_s, hi_le⟩
    exact hg_not (Set.mem_iUnion₂.mpr ⟨i, hi_s,
      Set.mem_iUnion.mpr ⟨fun heq ↦ hx_not (heq ▸ hi_le (mem_zpowers x)), hgi⟩⟩)
  have hdisj_s₁ : ∀ i ∈ s₁, (({g} * (X : Set G)) ∩ (H i : Set G)) = ∅ := fun i hi ↦ by
    ext y; simp only [Set.mem_inter_iff, mem_singleton_mul_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hyX hyH
    have hgH : g ∈ H i := by
      have h1 := (H i).mul_mem hyH ((H i).inv_mem ((Finset.mem_filter.mp hi).2 hyX))
      rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at h1
    exact hg_not_s₁ i hi hgH
  have hcoset_sub :
      ({g} : Set G) * (X : Set G) ⊆ ⋃ i ∈ s₂, (({g} * (X : Set G)) ∩ (H i : Set G)) := by
    intro y hy
    obtain ⟨i, hi_s, hyi⟩ := Set.mem_iUnion₂.mp (hcov_univ ▸ Set.mem_univ y)
    by_cases hle : X ≤ H i
    · have hmem : y ∈ (({g} * (X : Set G)) ∩ (H i : Set G)) := ⟨hy, hyi⟩
      rw [hdisj_s₁ i (Finset.mem_filter.mpr ⟨hi_s, hle⟩)] at hmem; exact False.elim hmem
    · exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi_s, hle⟩, ⟨hy, hyi⟩⟩
  have hcoset_fin : (({g} : Set G) * (X : Set G)).Finite :=
    (Set.finite_singleton g).mul (Set.toFinite (X : Set G))
  have hbound_i : ∀ i ∈ s₂, ((({g} * (X : Set G)) ∩ (H i : Set G))).ncard ≤ p ^ (m - 1) := by
    intro i hi
    rcases ((({g} * (X : Set G)) ∩ (H i : Set G))).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · have hcard_eq : ((({g} * (X : Set G)) ∩ (H i : Set G))).ncard = Nat.card ↥(H i ⊓ X) := by
        rw [← Nat.card_coe_set_eq, Set.inter_comm]
        exact natCard_inter_leftCoset_eq_natCard_inf (Set.inter_comm _ _ ▸ hne)
      rw [hcard_eq]
      have hle_X : H i ⊓ X ≤ X := inf_le_right
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (hX_card ▸ card_dvd_of_le hle_X)
      rw [hr_eq]
      have hr_lt : r < m := by
        by_contra hr_ge
        have hcard_inf_eq : Nat.card ↥(H i ⊓ X) = Nat.card X := by
          rw [hr_eq, show r = m by omega, hX_card]
        have hfin_sub : Finite ↥(H i ⊓ X) :=
          Finite.of_injective (inclusion hle_X) (inclusion_injective hle_X)
        let _ : Fintype X := Fintype.ofFinite X
        let _ : Fintype ↥(H i ⊓ X) := Fintype.ofFinite ↥(H i ⊓ X)
        have hbij : Function.Bijective (inclusion hle_X) :=
          (Fintype.bijective_iff_injective_and_card (inclusion hle_X)).mpr
            ⟨inclusion_injective hle_X, by
              rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_inf_eq]⟩
        have hX_le : X ≤ H i := fun z hz ↦ by
          obtain ⟨w, hw⟩ := hbij.2 ⟨z, hz⟩
          have hwz : (w : G) = z := congrArg Subtype.val hw; exact hwz ▸ w.property.1
        exact (Finset.mem_filter.mp hi).2 hX_le
      exact Nat.pow_le_pow_right hp.pos (Nat.le_sub_one_of_lt hr_lt)
  have hcoset_ncard : (({g} : Set G) * (X : Set G)).ncard = p ^ m := by
    rw [← Nat.card_coe_set_eq, natCard_singleton_mul]; exact hX_card
  have hfin_union : (⋃ i ∈ s₂, (({g} * (X : Set G)) ∩ (H i : Set G))).Finite :=
    s₂.finite_toSet.biUnion fun _ _ ↦ hcoset_fin.subset Set.inter_subset_left
  have hunion_le_sum : (⋃ i ∈ s₂, (({g} * (X : Set G)) ∩ (H i : Set G))).ncard ≤
      ∑ i ∈ s₂, ((({g} * (X : Set G)) ∩ (H i : Set G))).ncard := by
    let F : ι → Finset G :=
      fun i ↦ (hcoset_fin.subset (Set.inter_subset_left (t := (H i : Set G)))).toFinset
    have hF_eq : ∀ i, (F i : Set G) = ({g} * (X : Set G)) ∩ (H i : Set G) := fun _ ↦
      Set.Finite.coe_toFinset _
    have hU_eq : (s₂.biUnion F : Set G) = ⋃ i ∈ s₂, (({g} * (X : Set G)) ∩ (H i : Set G)) := by
      simp only [Finset.coe_biUnion, Finset.mem_coe, hF_eq]
    rw [← hU_eq, Set.ncard_coe_finset]
    calc (s₂.biUnion F).card ≤ ∑ i ∈ s₂, (F i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ s₂, ((({g} * (X : Set G)) ∩ (H i : Set G))).ncard :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Set.ncard_coe_finset, hF_eq]
  have hfinal : p ^ m ≤ (p - 1) * p ^ (m - 1) :=
    calc p ^ m = (({g} : Set G) * (X : Set G)).ncard := hcoset_ncard.symm
      _ ≤ (⋃ i ∈ s₂, (({g} * (X : Set G)) ∩ (H i : Set G))).ncard :=
          Set.ncard_le_ncard hcoset_sub hfin_union
      _ ≤ ∑ i ∈ s₂, ((({g} * (X : Set G)) ∩ (H i : Set G))).ncard := hunion_le_sum
      _ ≤ ∑ _i ∈ s₂, p ^ (m - 1) := Finset.sum_le_sum hbound_i
      _ = s₂.card * p ^ (m - 1) := by simp
      _ ≤ (p - 1) * p ^ (m - 1) := Nat.mul_le_mul_right _ hs₂_card
  have hpow_split : p ^ m = p * p ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hlt : (p - 1) * p ^ (m - 1) < p ^ m := hpow_split ▸
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos Nat.one_pos) (pow_pos hp.pos (m - 1))
  exact absurd hfinal (not_le_of_gt hlt)

/-- `IsPGroup p (Subgroup.zpowers x)` formulation of
`Subgroup.mem_biInf_of_isIrredundantLeftCosetCover_one`. -/
theorem mem_biInf_of_isIrredundantLeftCosetCover_one_of_isPGroup {s : Finset ι}
    {H : ι → Subgroup G} (hcov : IsIrredundantLeftCosetCover s H (fun _ ↦ (1 : G)))
    {p : ℕ} (hp : p.Prime) (hcard : s.card ≤ p) {x : G} (hx : IsPGroup p (zpowers x)) :
    x ∈ ⨅ i ∈ s, H i := by
  obtain ⟨k, hk⟩ := hx ⟨x, mem_zpowers x⟩
  exact mem_biInf_of_isIrredundantLeftCosetCover_one hcov hp hcard ⟨k, congrArg Subtype.val hk⟩

/-- Subcover corollary of the Bryce–Fedri–Serena lemma: if `⋃ i ∈ s, (H i : Set G) = Set.univ`
with `s.card ≤ p` (`p` prime), then there exists an irredundant subcovering `t ⊆ s` such that
every `p`-element of `G` belongs to `⨅ i ∈ t, H i`. -/
theorem exists_subset_isIrredundantLeftCosetCover_one_mem_biInf {s : Finset ι} {H : ι → Subgroup G}
    (hcovers : ⋃ i ∈ s, (H i : Set G) = Set.univ) {p : ℕ} (hp : p.Prime) (hcard : s.card ≤ p) :
    ∃ t ⊆ s, IsIrredundantLeftCosetCover t H (fun _ ↦ (1 : G)) ∧
      ∀ x : G, (∃ k : ℕ, x ^ p ^ k = 1) → x ∈ ⨅ i ∈ t, H i := by
  have hcovers_smul : ⋃ i ∈ s, (1 : G) • (H i : Set G) = Set.univ := by
    simpa only [one_smul] using hcovers
  obtain ⟨t, hts, ht_irr⟩ := exists_subset_isIrredundantLeftCosetCover hcovers_smul
  exact ⟨t, hts, ht_irr, fun x hx ↦ mem_biInf_of_isIrredundantLeftCosetCover_one ht_irr hp
    ((Finset.card_le_card hts).trans hcard) hx⟩

end BryceFedriSerena

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Sharpness witness (`p = 2 < 3`) for the Bryce–Fedri–Serena prime-element cover lemma:
`Multiplicative (ZMod 2 × ZMod 2)` admits an irredundant covering by `3` subgroups whose
intersection is `⊥`, while a nontrivial `2`-element exists. -/
theorem exists_isIrredundantLeftCosetCover_one_kleinFour_sharp :
    ∃ (H : Fin 3 → Subgroup (Multiplicative (ZMod 2 × ZMod 2)))
      (x : Multiplicative (ZMod 2 × ZMod 2)),
      IsIrredundantLeftCosetCover Finset.univ H (fun _ ↦ (1 : Multiplicative (ZMod 2 × ZMod 2))) ∧
      (⨅ i : Fin 3, H i) = ⊥ ∧ x ≠ 1 ∧ x ^ (2 ^ 1) = 1 ∧ x ∉ ⨅ i : Fin 3, H i := by
  let H : Fin 3 → Subgroup (Multiplicative (ZMod 2 × ZMod 2)) :=
    fun i ↦ AddSubgroup.toSubgroup (AddSubgroup.kleinFourCoverSubgroup i)
  have hcov_add := AddSubgroup.isIrredundantLeftCosetCover_kleinFour
  have hcov : IsIrredundantLeftCosetCover Finset.univ H
      (fun _ ↦ (1 : Multiplicative (ZMod 2 × ZMod 2))) := by
    rw [isIrredundantLeftCosetCover_iff]
    rw [AddSubgroup.isIrredundantLeftCosetCover_iff] at hcov_add
    refine ⟨?_, fun j hj hEq ↦ hcov_add.2 j hj ?_⟩
    · ext y; have hy := Set.ext_iff.mp hcov_add.1 (Multiplicative.toAdd y)
      simpa only [Set.mem_iUnion, Finset.mem_univ, one_smul, zero_vadd, SetLike.mem_coe,
        Set.mem_univ, iff_true, H, Multiplicative.mem_toSubgroup] using hy
    · ext y; have hy := Set.ext_iff.mp hEq (Multiplicative.ofAdd y)
      simpa only [Set.mem_iUnion, Finset.mem_univ, one_smul, zero_vadd, SetLike.mem_coe,
        Set.mem_univ, iff_true, H, Multiplicative.mem_toSubgroup, toAdd_ofAdd] using hy
  have hbot : (⨅ i : Fin 3, H i) = ⊥ := by
    set D : AddSubgroup (ZMod 2 × ZMod 2) := ⨅ i ∈ (Finset.univ : Finset (Fin 3)),
      AddSubgroup.kleinFourCoverSubgroup i
    have hcard4 : Nat.card (ZMod 2 × ZMod 2) = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
    have hle : 3 ≤ D.index := hcov_add.card_le_index_biInf
    have hmul : D.index * Nat.card D = 4 := hcard4 ▸ D.index_mul_card
    have hDpos : 0 < Nat.card D := Nat.card_pos
    have hcard1 : Nat.card D = 1 := by
      by_contra hne1; have hge2 : 2 ≤ Nat.card D := by omega
      have hge6 : 6 ≤ D.index * Nat.card D := Nat.mul_le_mul hle hge2; omega
    have hsub : Subsingleton D := (Nat.card_eq_one_iff_unique.mp hcard1).1
    rw [eq_bot_iff]; intro y hy; rw [mem_iInf] at hy
    have hyD : Multiplicative.toAdd y ∈ D := by
      rw [AddSubgroup.mem_iInf]; intro i; rw [AddSubgroup.mem_iInf]; intro _
      exact (Multiplicative.mem_toSubgroup _ y).mp (hy i)
    have hzero : Multiplicative.toAdd y = 0 :=
      congrArg Subtype.val (hsub.elim (⟨Multiplicative.toAdd y, hyD⟩ : D) ⟨0, D.zero_mem⟩)
    exact Multiplicative.toAdd.injective (hzero.trans toAdd_one.symm)
  let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)
  have hx_ne : x ≠ 1 := fun h ↦ one_ne_zero (congrArg (fun z ↦ (Multiplicative.toAdd z).1) h)
  have hx_pow : x ^ (2 ^ 1) = 1 := by
    apply Multiplicative.toAdd.injective
    change (2 : ℕ) • ((1, 0) : ZMod 2 × ZMod 2) = (0, 0); decide
  refine ⟨H, x, hcov, hbot, hx_ne, hx_pow, ?_⟩; rw [hbot, mem_bot]; exact hx_ne

/-- Concrete `[Nontrivial]` witness on `Equiv.Perm (Fin 3)` illustrating coset intersection and
product-factorization nonemptiness: for `H = ⟨(0 1)⟩` of order `2` and `K = ⟨(0 1 2)⟩` of order
`3`, `(H : Set _) * (K : Set _) = Set.univ`, `H ⊓ K = ⊥`, and every right coset of `H` intersects
every right coset of `K` in a singleton. -/
theorem permFinThree_coset_inter_witness :
    let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap (0 : Fin 3) 1)
    let K : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Fin.cycleRange (2 : Fin 3))
    (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) = Set.univ ∧
      H ⊓ K = ⊥ ∧
      ∀ y z : Equiv.Perm (Fin 3),
        Nat.card ((((H : Set (Equiv.Perm (Fin 3))) * {y}) ∩
          ((K : Set (Equiv.Perm (Fin 3))) * {z})) : Set (Equiv.Perm (Fin 3))) = 1 := by
  dsimp only
  set s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  set c : Equiv.Perm (Fin 3) := Fin.cycleRange (2 : Fin 3)
  set H : Subgroup (Equiv.Perm (Fin 3)) := zpowers s
  set K : Subgroup (Equiv.Perm (Fin 3)) := zpowers c
  have hs2 : s ^ 2 = 1 := by decide
  have hc3 : c ^ 3 = 1 := by decide
  have hH_mem : ∀ g : Equiv.Perm (Fin 3), g ∈ H ↔ g = 1 ∨ g = s := fun g ↦ by
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · rcases mem_zpowers_iff.mp hg with ⟨n, rfl⟩
      have hmod : s ^ n = s ^ (n % 2) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod n 2, zpow_add, zpow_mul]
        rw [show s ^ (2 : ℤ) = 1 by exact_mod_cast hs2, one_zpow, one_mul]
      rw [hmod]; rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    · rcases hg with rfl | rfl
      · exact H.one_mem
      · exact mem_zpowers s
  have hK_mem : ∀ g : Equiv.Perm (Fin 3), g ∈ K ↔ g = 1 ∨ g = c ∨ g = c * c := fun g ↦ by
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · rcases mem_zpowers_iff.mp hg with ⟨n, rfl⟩
      have hmod : c ^ n = c ^ (n % 3) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod n 3, zpow_add, zpow_mul]
        rw [show c ^ (3 : ℤ) = 1 by exact_mod_cast hc3, one_zpow, one_mul]
      rw [hmod]; rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
      · left; rw [h0, zpow_zero]
      · right; left; rw [h1, zpow_one]
      · right; right; rw [h2]; exact sq c
    · rcases hg with rfl | rfl | rfl
      · exact K.one_mem
      · exact mem_zpowers c
      · exact K.mul_mem (mem_zpowers c) (mem_zpowers c)
  have hHK_univ : (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ Set.mem_mul.mpr ?_
    have hcases : ∃ a ∈ ({1, s} : Finset (Equiv.Perm (Fin 3))),
        ∃ b ∈ ({1, c, c * c} : Finset (Equiv.Perm (Fin 3))), a * b = g := by revert g; decide
    rcases hcases with ⟨a, ha, b, hb, hab⟩
    exact ⟨a, by rw [SetLike.mem_coe, hH_mem]; simpa using ha,
      b, by rw [SetLike.mem_coe, hK_mem]; simpa using hb, hab⟩
  have hinf_bot : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    have hgH : g = 1 ∨ g = s := (hH_mem g).mp hg.1
    have hgK : g = 1 ∨ g = c ∨ g = c * c := (hK_mem g).mp hg.2
    clear hg; change g = 1; revert g hgH hgK; decide
  refine ⟨hHK_univ, hinf_bot, fun y z ↦ ?_⟩
  rw [natCard_mul_inter_mul_eq_natCard_inf
    (rightCoset_inter_rightCoset_nonempty_of_mul_eq_univ hHK_univ y z), hinf_bot]
  exact Nat.card_unique

/-- Concrete `[Nontrivial]` coset-counting witness on `Equiv.Perm (Fin 3)`: for `H = ⟨(0 1)⟩`
and `K = ⟨(0 1 2)⟩`, the number of right cosets `(H : Set _) * {x}` meeting `K` equals `3`. -/
theorem permFinThree_natCard_mul_div_witness :
    let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap (0 : Fin 3) 1)
    let K : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Fin.cycleRange (2 : Fin 3))
    Nat.card {c : Set (Equiv.Perm (Fin 3)) |
      (∃ x : Equiv.Perm (Fin 3), c = (H : Set (Equiv.Perm (Fin 3))) * {x}) ∧
      (c ∩ (K : Set (Equiv.Perm (Fin 3)))).Nonempty} = 3 := by
  dsimp only
  set s : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  set H : Subgroup (Equiv.Perm (Fin 3)) := zpowers s
  set K : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Fin.cycleRange (2 : Fin 3))
  rw [← natCard_mul_div_eq_natCard_rightCosets_inter_nonempty H K,
    permFinThree_coset_inter_witness.1]
  have hcardG : Nat.card (Set.univ : Set (Equiv.Perm (Fin 3))) = 6 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]; decide
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers]
    have hdvd : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one (by decide : s ^ 2 = 1)
    have hne1 : orderOf s ≠ 1 := fun h ↦ (by decide : s ≠ 1) (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf s := Nat.pos_of_dvd_of_pos hdvd (by decide)
    exact le_antisymm (Nat.le_of_dvd (by decide) hdvd) (by omega)
  rw [hcardG, hcardH]

end Witnesses

end Subgroup
