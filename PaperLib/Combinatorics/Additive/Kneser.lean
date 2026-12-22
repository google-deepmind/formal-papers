module

public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.Additive.ETransform

/-!
# Kneser's Addition and Multiplication Theorem

This module develops finite stabilizer carriers for finite subsets of groups and proves Kneser's
addition and multiplication theorem in arbitrary commutative groups.

For a nonempty finite subset `s` of a group `G`, the pointwise stabilizer
`MulAction.stabilizer G s` (additively `AddAction.stabilizer G s`) is finite and admits the
computable finset carrier `s.mulStabilizer = (s / s).filter (fun g ↦ g • s = s)` (additively
`s.addStabilizer = (s - s).filter (fun g ↦ g +ᵥ s = s)`). In a commutative group, `s` is a union
of cosets of its stabilizer, `#s.mulStabilizer ∣ #s`, and the image of `s` in
`G ⧸ MulAction.stabilizer G s` has trivial stabilizer.

Kneser's theorem states that for nonempty finite subsets `A, B` of a commutative group `G` with
stabilizer `H := (A * B).mulStabilizer` (additively `H := (A + B).addStabilizer`),
`#(A * H) + #(B * H) ≤ #(A * B) + #H`, equivalently `#(A * H) + #(B * H) - #H ≤ #(A * B)`.

## Main declarations

- `Finset.mulStabilizer`, `Finset.addStabilizer`: computable finite carrier of the pointwise
  stabilizer of a finite subset of a group.
- `Finset.finite_mulStabilizer`, `Finset.finite_addStabilizer`: finiteness of the subgroup
  stabilizer of a nonempty finset.
- `Finset.mem_mulStabilizer_iff`, `Finset.mem_addStabilizer_iff`,
  `Finset.mem_mulStabilizer_iff_mem_stabilizer`, `Finset.mem_addStabilizer_iff_mem_stabilizer`,
  `Finset.card_mulStabilizer_eq_natCard`, `Finset.card_addStabilizer_eq_natCard`,
  `Finset.one_mem_mulStabilizer`, `Finset.zero_mem_addStabilizer`,
  `Finset.mulStabilizer_nonempty`, `Finset.addStabilizer_nonempty`,
  `Finset.mul_mulStabilizer_eq_self`, `Finset.add_addStabilizer_eq_self`,
  `Finset.card_mulStabilizer_dvd_card`, `Finset.card_addStabilizer_dvd_card`,
  `Finset.card_mul_subgroup_eq_card_image_mul_card`,
  `Finset.card_add_addSubgroup_eq_card_image_mul_card`,
  `Finset.card_mulStabilizer_image_quotient`,
  `Finset.card_addStabilizer_image_quotient`: finite stabilizer API and quotient-coset
  cardinality formula.
- `Finset.card_add_card_le_card_mul_add_card_stabilizer`,
  `Finset.card_add_card_le_card_add_add_card_stabilizer`: weak form of Kneser's theorem.
- `Finset.card_mul_stabilizer_add_le`, `Finset.card_add_stabilizer_add_le`,
  `Finset.kneser_mul`, `Finset.kneser_add`: strong form of Kneser's theorem.
- `Finset.kneser_quotient_mul`, `Finset.kneser_quotient_add`: quotient form of Kneser's theorem
  in `G ⧸ MulAction.stabilizer G (A * B)`.
- `Finset.card_add_card_le_card_mul_add_natCard_stabilizer`,
  `Finset.card_add_card_le_card_add_add_natCard_stabilizer`: `Subgroup`-carrier `Nat.card` form.
- `Finset.exists_kneser_add_tight_nontrivial_stabilizer`: concrete non-vacuity and sharpness
  witness in `ZMod 6` with nontrivial stabilizer of cardinality `2`.

## References

* Marcelo Campos, Matthew Coulson, Oriol Serra, Maximilian Wötzel, *The Typical Approximate
  Structure of Sets with Bounded Sumset*, arXiv:2108.06253 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Finite stabilizer API -/

section Group

variable {G : Type*} [Group G] [DecidableEq G] {s : Finset G} {g : G}

/-- The computable finite carrier of the left pointwise stabilizer of a finset `s : Finset G`.
When `s` is nonempty, `s.mulStabilizer` consists precisely of those `g : G` satisfying `g • s = s`,
and coincides with `MulAction.stabilizer G s`. For `s = ∅`, it returns `∅`. -/
@[to_additive
/-- The computable finite carrier of the left pointwise stabilizer of a finset `s : Finset G`.
When `s` is nonempty, `s.addStabilizer` consists precisely of those `g : G` satisfying `g +ᵥ s = s`,
and coincides with `AddAction.stabilizer G s`. For `s = ∅`, it returns `∅`. -/]
def mulStabilizer (s : Finset G) : Finset G :=
  (s / s).filter fun g ↦ g • s = s

@[to_additive]
lemma mulStabilizer_def (s : Finset G) :
    s.mulStabilizer = (s / s).filter fun g ↦ g • s = s :=
  rfl

@[to_additive (attr := simp)]
lemma mulStabilizer_empty : (∅ : Finset G).mulStabilizer = ∅ := by
  simp [mulStabilizer]

/-- The subgroup stabilizer of a nonempty finite subset of a group is finite. -/
@[to_additive /-- The additive-subgroup stabilizer of a nonempty finite subset of a group is
finite. -/]
lemma finite_mulStabilizer (hs : s.Nonempty) :
    (MulAction.stabilizer G s : Set G).Finite := by
  rw [← MulAction.stabilizer_coe_finset]
  exact MulAction.stabilizer_finite (Finset.coe_nonempty.mpr hs) s.finite_toSet

@[to_additive]
lemma mem_mulStabilizer_iff (hs : s.Nonempty) :
    g ∈ s.mulStabilizer ↔ g • s = s := by
  rw [mulStabilizer_def, mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨a, ha⟩ := hs
  have hga : g * a ∈ s := by
    rw [← h]
    exact smul_mem_smul_finset ha
  exact mem_div.mpr ⟨g * a, hga, a, ha, mul_div_cancel_right g a⟩

@[to_additive]
lemma mem_mulStabilizer_iff_mem_stabilizer (hs : s.Nonempty) :
    g ∈ s.mulStabilizer ↔ g ∈ MulAction.stabilizer G s := by
  rw [mem_mulStabilizer_iff hs, MulAction.mem_stabilizer_iff]

@[to_additive]
lemma coe_mulStabilizer (hs : s.Nonempty) :
    (s.mulStabilizer : Set G) = (MulAction.stabilizer G s : Set G) := by
  ext x
  exact mem_mulStabilizer_iff_mem_stabilizer hs

@[to_additive]
lemma card_mulStabilizer_eq_natCard (hs : s.Nonempty) :
    #s.mulStabilizer = Nat.card (MulAction.stabilizer G s) := by
  rw [← Set.ncard_coe_finset, coe_mulStabilizer hs, ← Nat.card_coe_set_eq]
  rfl

@[to_additive]
lemma one_mem_mulStabilizer (hs : s.Nonempty) : (1 : G) ∈ s.mulStabilizer :=
  (mem_mulStabilizer_iff hs).mpr (one_smul G s)

@[to_additive]
lemma mulStabilizer_nonempty (hs : s.Nonempty) : s.mulStabilizer.Nonempty :=
  ⟨1, one_mem_mulStabilizer hs⟩

@[to_additive]
lemma card_mulStabilizer_pos (hs : s.Nonempty) : 0 < #s.mulStabilizer :=
  (mulStabilizer_nonempty hs).card_pos

@[to_additive]
lemma mul_mem_mulStabilizer (hs : s.Nonempty) {x y : G}
    (hx : x ∈ s.mulStabilizer) (hy : y ∈ s.mulStabilizer) :
    x * y ∈ s.mulStabilizer := by
  rw [mem_mulStabilizer_iff_mem_stabilizer hs] at hx hy ⊢
  exact (MulAction.stabilizer G s).mul_mem hx hy

@[to_additive]
lemma inv_mem_mulStabilizer (hs : s.Nonempty) {x : G} (hx : x ∈ s.mulStabilizer) :
    x⁻¹ ∈ s.mulStabilizer := by
  rw [mem_mulStabilizer_iff_mem_stabilizer hs] at hx ⊢
  exact (MulAction.stabilizer G s).inv_mem hx

@[to_additive]
lemma mulStabilizer_mul_self (hs : s.Nonempty) :
    s.mulStabilizer * s.mulStabilizer = s.mulStabilizer := by
  ext x
  rw [mem_mul]
  refine ⟨?_, fun hx ↦ ⟨x, hx, 1, one_mem_mulStabilizer hs, mul_one x⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_mulStabilizer hs ha hb

@[to_additive]
lemma mulStabilizer_mul_eq_self (hs : s.Nonempty) :
    s.mulStabilizer * s = s := by
  ext x
  rw [mem_mul]
  refine ⟨?_, fun hx ↦ ⟨1, one_mem_mulStabilizer hs, x, hx, one_mul x⟩⟩
  rintro ⟨g, hg, a, ha, rfl⟩
  rw [mem_mulStabilizer_iff hs] at hg
  rw [← hg]
  exact smul_mem_smul_finset ha

end Group

section CommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G] {s t : Finset G} {a : G}

@[to_additive]
lemma mul_mulStabilizer_eq_self (hs : s.Nonempty) :
    s * s.mulStabilizer = s := by
  rw [mul_comm, mulStabilizer_mul_eq_self hs]

@[to_additive]
lemma mulStabilizer_subset_mulStabilizer_mul_right (hs : s.Nonempty) (ht : t.Nonempty) :
    s.mulStabilizer ⊆ (s * t).mulStabilizer := by
  intro g hg
  rw [mem_mulStabilizer_iff hs] at hg
  rw [mem_mulStabilizer_iff (hs.mul ht), ← smul_mul_assoc, hg]

@[to_additive]
lemma mulStabilizer_subset_mulStabilizer_mul_left (hs : s.Nonempty) (ht : t.Nonempty) :
    t.mulStabilizer ⊆ (s * t).mulStabilizer := by
  rw [mul_comm]
  exact mulStabilizer_subset_mulStabilizer_mul_right ht hs

/-- For any finite subgroup `H` with finset carrier `K` in a commutative group `G`, the product
`s * K` has cardinality `#(s.image (QuotientGroup.mk' H)) * #K`. -/
@[to_additive /-- For any finite additive subgroup `H` with finset carrier `K` in a commutative
group `G`, the sum `s + K` has cardinality `#(s.image (QuotientAddGroup.mk' H)) * #K`. -/]
lemma card_mul_subgroup_eq_card_image_mul_card
    (H : Subgroup G) {K : Finset G} (hK : ∀ g, g ∈ K ↔ g ∈ H)
    [DecidableEq (G ⧸ H)] (s : Finset G) :
    #(s * K) = #(s.image (QuotientGroup.mk' H)) * #K := by
  have hmk_one : ∀ k ∈ K, QuotientGroup.mk' H k = 1 := fun k hk ↦
    (QuotientGroup.eq_one_iff k).mpr ((hK k).mp hk)
  have h_eq : s * K = (s.image (QuotientGroup.mk' H)).biUnion
      (fun q ↦ (s * K).filter fun x ↦ QuotientGroup.mk' H x = q) := by
    ext x
    simp only [mem_biUnion, mem_filter, mem_image]
    constructor
    · intro hx
      obtain ⟨a, ha, k, hk, rfl⟩ := mem_mul.mp hx
      refine ⟨QuotientGroup.mk' H a, ⟨a, ha, rfl⟩, hx, ?_⟩
      rw [map_mul, hmk_one k hk, mul_one]
    · rintro ⟨_, _, hx, _⟩
      exact hx
  rw [h_eq, card_biUnion]
  · have h_fiber : ∀ q ∈ s.image (QuotientGroup.mk' H),
        #((s * K).filter fun x ↦ QuotientGroup.mk' H x = q) = #K := by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      have h_sub : (s * K).filter (fun x ↦ QuotientGroup.mk' H x = QuotientGroup.mk' H a) =
          a • K := by
        ext x
        simp only [mem_filter, mem_smul_finset, smul_eq_mul]
        constructor
        · rintro ⟨_, hx⟩
          have hmem : a⁻¹ * x ∈ H := by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' H (a⁻¹ * x) = 1
            rw [map_mul, map_inv, hx, inv_mul_cancel]
          exact ⟨a⁻¹ * x, (hK _).mpr hmem, mul_inv_cancel_left a x⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨mul_mem_mul ha hk, ?_⟩
          rw [map_mul, hmk_one k hk, mul_one]
      rw [h_sub, card_smul_finset]
    rw [sum_congr rfl h_fiber, sum_const, smul_eq_mul]
  · intro q₁ _ q₂ _ hne
    exact disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)

/-- The cardinality of the stabilizer of a nonempty finset in a commutative group divides the
cardinality of the finset. -/
@[to_additive /-- The cardinality of the stabilizer of a nonempty finset in a commutative additive
group divides the cardinality of the finset. -/]
lemma card_mulStabilizer_dvd_card (hs : s.Nonempty) :
    #s.mulStabilizer ∣ #s := by
  classical
  have h := card_mul_subgroup_eq_card_image_mul_card (MulAction.stabilizer G s)
    (fun g ↦ mem_mulStabilizer_iff_mem_stabilizer hs) s
  rw [mul_mulStabilizer_eq_self hs] at h
  exact ⟨#(s.image (QuotientGroup.mk' (MulAction.stabilizer G s))), by rw [h, mul_comm]⟩

/-- The image of a nonempty finset in the quotient by its stabilizer has trivial stabilizer. -/
@[to_additive /-- The image of a nonempty finset in the quotient by its stabilizer has trivial
stabilizer. -/]
lemma card_mulStabilizer_image_quotient (hs : s.Nonempty)
    [DecidableEq (G ⧸ MulAction.stabilizer G s)] :
    #(s.image (QuotientGroup.mk' (MulAction.stabilizer G s))).mulStabilizer = 1 := by
  have hq_ne : (s.image (QuotientGroup.mk' (MulAction.stabilizer G s))).Nonempty := hs.image _
  have h_sub : (s.image (QuotientGroup.mk' (MulAction.stabilizer G s))).mulStabilizer = {1} := by
    ext x
    rw [mem_mulStabilizer_iff_mem_stabilizer hq_ne, mem_singleton, Subgroup.mem_bot.symm]
    have h_stab : MulAction.stabilizer (G ⧸ MulAction.stabilizer G s)
        (s.image (QuotientGroup.mk' (MulAction.stabilizer G s))) = ⊥ := by
      ext y
      induction y using QuotientGroup.induction_on with
      | H g =>
        rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
        have h_smul : (g : G ⧸ MulAction.stabilizer G s) •
            s.image (QuotientGroup.mk' (MulAction.stabilizer G s)) =
            (g • s).image (QuotientGroup.mk' (MulAction.stabilizer G s)) := by
          ext z
          simp only [mem_smul_finset, mem_image, smul_eq_mul]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨g * a, ⟨a, ha, rfl⟩,
              map_mul (QuotientGroup.mk' (MulAction.stabilizer G s)) g a⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨QuotientGroup.mk' _ a, ⟨a, ha, rfl⟩,
              (map_mul (QuotientGroup.mk' (MulAction.stabilizer G s)) g a).symm⟩
        rw [h_smul]
        constructor
        · intro h_eq
          rw [MulAction.mem_stabilizer_finset']
          intro a ha
          have hmem : QuotientGroup.mk' (MulAction.stabilizer G s) (g * a) ∈
              s.image (QuotientGroup.mk' (MulAction.stabilizer G s)) := by
            rw [← h_eq]
            exact mem_image_of_mem _ (smul_mem_smul_finset ha)
          obtain ⟨b, hb, hgb⟩ := mem_image.mp hmem
          have hdiv : b⁻¹ * (g * a) ∈ MulAction.stabilizer G s := by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' (MulAction.stabilizer G s) (b⁻¹ * (g * a)) = 1
            rw [map_mul, map_inv, hgb, inv_mul_cancel]
          have hact := (MulAction.mem_stabilizer_finset'.mp hdiv) hb
          simpa [smul_eq_mul, mul_comm, mul_left_comm] using hact
        · intro hg
          rw [MulAction.mem_stabilizer_iff.mp hg]
    rw [h_stab]
  rw [h_sub, card_singleton]

/-! ### Helper lemmas for Kneser's theorem -/

@[to_additive]
private lemma pigeonhole_coset_mul {K A₁ B₁ : Finset G} {a₁ b₁ : G}
    (hK_mul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hK_inv : ∀ x ∈ K, x⁻¹ ∈ K)
    (hA₁ : A₁ ⊆ a₁ • K) (hB₁ : B₁ ⊆ b₁ • K) (hcard : #K < #A₁ + #B₁) :
    (a₁ * b₁) • K ⊆ A₁ * B₁ := by
  intro z hz
  obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
  set T : Finset G := (a₁ * b₁ * k) • B₁⁻¹
  have hT_sub : T ⊆ a₁ • K := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_inv.mp hy
    obtain ⟨kb, hkb, rfl⟩ := mem_smul_finset.mp (hB₁ hb)
    refine mem_smul_finset.mpr ⟨k * kb⁻¹, hK_mul k hk kb⁻¹ (hK_inv kb hkb), ?_⟩
    simp only [smul_eq_mul, mul_inv]
    calc a₁ * (k * kb⁻¹) = a₁ * (k * kb⁻¹) * (b₁ * b₁⁻¹) := by rw [mul_inv_cancel, mul_one]
      _ = a₁ * b₁ * k * (b₁⁻¹ * kb⁻¹) := by ac_rfl
  have hT_card : #T = #B₁ := by
    rw [card_smul_finset, card_inv]
  have hinter : (A₁ ∩ T).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hle : #(A₁ ∪ T) ≤ #(a₁ • K) := card_le_card (union_subset hA₁ hT_sub)
    rw [card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr h_empty), hT_card,
      card_smul_finset] at hle
    omega
  obtain ⟨x, hx⟩ := hinter
  obtain ⟨hxA, hxT⟩ := mem_inter.mp hx
  obtain ⟨y, hy, hxy⟩ := mem_smul_finset.mp hxT
  obtain ⟨b, hb, rfl⟩ := mem_inv.mp hy
  refine mem_mul.mpr ⟨x, hxA, b, hb, ?_⟩
  simp only [smul_eq_mul] at hxy ⊢
  rw [← hxy, mul_assoc, inv_mul_cancel, mul_one]

@[to_additive]
private lemma mul_stabilizer_mul_stabilizer {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A * (A * B).mulStabilizer) * (B * (A * B).mulStabilizer) = A * B := by
  set H := (A * B).mulStabilizer
  have hAB : (A * B).Nonempty := hA.mul hB
  calc
    (A * H) * (B * H) = (A * B) * (H * H) := by ac_rfl
    _ = (A * B) * H := by rw [mulStabilizer_mul_self hAB]
    _ = A * B := mul_mulStabilizer_eq_self hAB

@[to_additive]
private lemma mulStabilizer_props {S K : Finset G} (hS_ne : S.Nonempty)
    (hK_def : K = S.mulStabilizer) :
    (1 : G) ∈ K ∧ (∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) ∧
      (∀ x ∈ K, x⁻¹ ∈ K) ∧ S * K = S := by
  subst hK_def
  exact ⟨one_mem_mulStabilizer hS_ne, fun _ hx _ hy ↦ mul_mem_mulStabilizer hS_ne hx hy,
    fun _ hx ↦ inv_mem_mulStabilizer hS_ne hx, mul_mulStabilizer_eq_self hS_ne⟩

@[to_additive]
private lemma kneser_mul_case_disjoint {A B S K : Finset G} {e : G}
    (hS_ne : S.Nonempty) (hK_def : K = S.mulStabilizer)
    (hS_sub : S ⊆ A * B) (hS_strict : S ≠ A * B)
    (hS_eq : (A ∪ e • B) * (B ∩ e⁻¹ • A) = S)
    (hAeK : (A ∩ e • B) * K = A ∩ e • B)
    (h_deficit : #((A * B) \ S) + #(((A ∪ e • B) * K) \ (A ∪ e • B)) + 2 ≤ #K)
    (hdisj : Disjoint ((A \ (A ∩ e • B)) * K) ((e • (B \ (B ∩ e⁻¹ • A))) * K)) :
    False := by
  set A' := A ∪ e • B
  set Ae := A ∩ e • B
  set Be := B ∩ e⁻¹ • A
  set X := A \ Ae
  set Y₀ := B \ Be
  obtain ⟨h1K, hK_mul, hK_inv, hSK⟩ := mulStabilizer_props hS_ne hK_def
  have hdiff_ne : ((A * B) \ S).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h_empty
    exact hS_strict (Subset.antisymm hS_sub h_empty)
  obtain ⟨c, hc⟩ := hdiff_ne
  obtain ⟨hcAB, hcS⟩ := mem_sdiff.mp hc
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_mul.mp hcAB
  have hb₁_not : b₁ ∉ Be := fun h ↦
    hcS (hS_eq ▸ mul_mem_mul (mem_union_left _ ha₁) h)
  have ha₁_not : a₁ ∉ Ae := by
    intro h
    obtain ⟨_, ha₁eB⟩ := mem_inter.mp h
    obtain ⟨b', hb', hb'eq⟩ := mem_smul_finset.mp ha₁eB
    have hb'_in : b' ∈ Be := by
      refine mem_inter.mpr ⟨hb', mem_smul_finset.mpr ⟨a₁, ha₁, ?_⟩⟩
      simp only [smul_eq_mul] at hb'eq ⊢
      rw [← hb'eq, inv_mul_cancel_left]
    have hmem : (e * b₁) * b' ∈ S :=
      hS_eq ▸ mul_mem_mul (mem_union_right _ (smul_mem_smul_finset hb₁)) hb'_in
    have heq : a₁ * b₁ = (e * b₁) * b' := by
      simp only [smul_eq_mul] at hb'eq
      rw [← hb'eq]
      ac_rfl
    exact hcS (heq ▸ hmem)
  have ha₁X : a₁ ∈ X := mem_sdiff.mpr ⟨ha₁, ha₁_not⟩
  have hb₁Y : b₁ ∈ Y₀ := mem_sdiff.mpr ⟨hb₁, hb₁_not⟩
  set C₁ := a₁ • K
  set C₂ := (e * b₁) • K
  have hC₁_sub_XK : C₁ ⊆ X * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul ha₁X hk
  have hC₂_sub_YK : C₂ ⊆ (e • Y₀) * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul (smul_mem_smul_finset hb₁Y) hk
  have hC_disj : Disjoint C₁ C₂ := hdisj.mono hC₁_sub_XK hC₂_sub_YK
  have hC₁_disj_Ae : Disjoint C₁ Ae := by
    rw [disjoint_left]
    intro z hz₁ hzAe
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz₁
    have h1 : a₁ ∈ Ae * K :=
      mem_mul.mpr ⟨a₁ * k, hzAe, k⁻¹, hK_inv k hk, mul_inv_cancel_right a₁ k⟩
    exact ha₁_not (hAeK ▸ h1)
  have hC₂_disj_Ae : Disjoint C₂ Ae := by
    rw [disjoint_left]
    intro z hz₂ hzAe
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz₂
    have h1 : e * b₁ ∈ Ae * K :=
      mem_mul.mpr ⟨e * b₁ * k, hzAe, k⁻¹, hK_inv k hk, mul_inv_cancel_right (e * b₁) k⟩
    have heb₁A : e * b₁ ∈ A := (mem_inter.mp (hAeK ▸ h1)).1
    exact hb₁_not (mem_inter.mpr ⟨hb₁, mem_smul_finset.mpr ⟨e * b₁, heb₁A,
      inv_mul_cancel_left e b₁⟩⟩)
  have hC₁_sub_A'K : C₁ ⊆ A' * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul (mem_union_left _ ha₁) hk
  have hC₂_sub_A'K : C₂ ⊆ A' * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul (mem_union_right _ (smul_mem_smul_finset hb₁)) hk
  set A₁ := A ∩ C₁
  set B₁ := B ∩ (b₁ • K)
  have hA'C₁ : A' ∩ C₁ = A₁ := by
    ext z
    simp only [A', A₁, mem_inter, mem_union]
    constructor
    · rintro ⟨hzA | hzeB, hzC₁⟩
      · exact ⟨hzA, hzC₁⟩
      · obtain ⟨b, hb, rfl⟩ := mem_smul_finset.mp hzeB
        by_cases hbe : b ∈ Be
        · exfalso
          have hmem : e * b ∈ Ae := by
            refine mem_inter.mpr ⟨?_, smul_mem_smul_finset hb⟩
            obtain ⟨_, ha', ha'eq⟩ := mem_smul_finset.mp (mem_inter.mp hbe).2
            simp only [smul_eq_mul] at ha'eq
            rwa [← ha'eq, mul_inv_cancel_left]
          exact disjoint_left.mp hC₁_disj_Ae hzC₁ hmem
        · exfalso
          have hmem : e * b ∈ (e • Y₀) * K :=
            mem_mul.mpr ⟨e • b, smul_mem_smul_finset (mem_sdiff.mpr ⟨hb, hbe⟩), 1, h1K, mul_one _⟩
          exact disjoint_left.mp hdisj (hC₁_sub_XK hzC₁) hmem
    · rintro ⟨hzA, hzC₁⟩
      exact ⟨Or.inl hzA, hzC₁⟩
  have hA'C₂ : A' ∩ C₂ = e • B₁ := by
    ext z
    simp only [A', B₁, mem_inter, mem_union, mem_smul_finset, smul_eq_mul]
    constructor
    · rintro ⟨hzA | ⟨b, hb, rfl⟩, hzC₂⟩
      · exfalso
        by_cases hzAe : z ∈ Ae
        · exact disjoint_left.mp hC₂_disj_Ae hzC₂ hzAe
        · have hmem : z ∈ X * K :=
            mem_mul.mpr ⟨z, mem_sdiff.mpr ⟨hzA, hzAe⟩, 1, h1K, mul_one z⟩
          exact disjoint_left.mp hdisj hmem (hC₂_sub_YK hzC₂)
      · refine ⟨b, ⟨hb, ?_⟩, rfl⟩
        obtain ⟨k, hk, hkeq⟩ := mem_smul_finset.mp hzC₂
        simp only [smul_eq_mul] at hkeq
        exact ⟨k, hk, mul_left_cancel (by rw [← hkeq]; ac_rfl : e * (b₁ * k) = e * b)⟩
    · rintro ⟨b, ⟨hb, hbC⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := hbC
      exact ⟨Or.inr ⟨b₁ * k, hb, rfl⟩,
        mem_smul_finset.mpr ⟨k, hk, by simp only [smul_eq_mul, mul_assoc]⟩⟩
  have hsub_union : (C₁ \ A') ∪ (C₂ \ A') ⊆ (A' * K) \ A' :=
    union_subset (sdiff_subset_sdiff hC₁_sub_A'K Subset.rfl)
      (sdiff_subset_sdiff hC₂_sub_A'K Subset.rfl)
  have hcard_def : #(C₁ \ A') + #(C₂ \ A') ≤ #((A' * K) \ A') := by
    rw [← card_union_of_disjoint (hC_disj.mono sdiff_subset sdiff_subset)]
    exact card_le_card hsub_union
  have hcard₁ : #(C₁ \ A') + #A₁ = #K := by
    have := card_sdiff_add_card_inter C₁ A'
    rw [inter_comm, hA'C₁, card_smul_finset] at this
    exact this
  have hcard₂ : #(C₂ \ A') + #B₁ = #K := by
    have := card_sdiff_add_card_inter C₂ A'
    rw [inter_comm, hA'C₂, card_smul_finset, card_smul_finset] at this
    exact this
  have hpos_diff : 1 ≤ #((A * B) \ S) := Finset.card_pos.mpr ⟨a₁ * b₁, mem_sdiff.mpr ⟨
    mul_mem_mul ha₁ hb₁, hcS⟩⟩
  have hK_lt : #K < #A₁ + #B₁ := by omega
  have hcoset_sub : (a₁ * b₁) • K ⊆ A₁ * B₁ :=
    pigeonhole_coset_mul hK_mul hK_inv inter_subset_right inter_subset_right hK_lt
  have hcoset_disj_S : (a₁ * b₁) • K ⊆ (A * B) \ S := by
    intro z hz
    refine mem_sdiff.mpr ⟨mul_subset_mul inter_subset_left inter_subset_left (hcoset_sub hz), ?_⟩
    intro hzS
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    have h1 : a₁ * b₁ ∈ S * K :=
      mem_mul.mpr ⟨a₁ * b₁ * k, hzS, k⁻¹, hK_inv k hk, mul_inv_cancel_right (a₁ * b₁) k⟩
    exact hcS (hSK ▸ h1)
  have hK_le : #K ≤ #((A * B) \ S) := by
    calc #K = #((a₁ * b₁) • K) := (card_smul_finset _ _).symm
      _ ≤ #((A * B) \ S) := card_le_card hcoset_disj_S
  omega

@[to_additive]
private lemma kneser_mul_overlap_shift {A B K : Finset G} {e : G}
    (hBeK : (B ∩ e⁻¹ • A) * K = B ∩ e⁻¹ • A)
    (he_max : ∀ e' : G, (B ∩ e'⁻¹ • A).Nonempty → #(B ∩ e'⁻¹ • A) < #B →
      #(B ∩ e'⁻¹ • A) ≤ #(B ∩ e⁻¹ • A))
    {k y : G} (hk : k ∈ K) (hy : y ∈ B \ (B ∩ e⁻¹ • A)) (hyA : (e * k) * y ∈ A) :
    (e * k) • B ⊆ A := by
  set Be := B ∩ e⁻¹ • A
  set e' := e * k
  have hBe_sub : Be ⊆ B ∩ e'⁻¹ • A := by
    intro b hb
    refine mem_inter.mpr ⟨(mem_inter.mp hb).1, ?_⟩
    have hbk : b * k ∈ Be := hBeK ▸ mul_mem_mul hb hk
    obtain ⟨a, ha, haeq⟩ := mem_smul_finset.mp (mem_inter.mp hbk).2
    refine mem_smul_finset.mpr ⟨a, ha, ?_⟩
    simp only [smul_eq_mul, e', mul_inv] at haeq ⊢
    calc e⁻¹ * k⁻¹ * a = k⁻¹ * (e⁻¹ * a) := by ac_rfl
      _ = k⁻¹ * (b * k) := by rw [haeq]
      _ = b := by rw [mul_comm b k, inv_mul_cancel_left]
  have hy_in : y ∈ B ∩ e'⁻¹ • A := by
    refine mem_inter.mpr ⟨(mem_sdiff.mp hy).1, mem_smul_finset.mpr ⟨e' * y, hyA, ?_⟩⟩
    simp only [smul_eq_mul, inv_mul_cancel_left]
  have hlt : #Be < #(B ∩ e'⁻¹ • A) :=
    card_lt_card (ssubset_iff_subset_ne.mpr ⟨hBe_sub, fun heq ↦
      (mem_sdiff.mp hy).2 (heq ▸ hy_in)⟩)
  have hge : #B ≤ #(B ∩ e'⁻¹ • A) := by
    by_contra hltB
    push Not at hltB
    have := he_max e' ⟨y, hy_in⟩ hltB
    omega
  have hEq : B ∩ e'⁻¹ • A = B := eq_of_subset_of_card_le inter_subset_left hge
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_smul_finset.mp hz
  have hb' : b ∈ e'⁻¹ • A := (mem_inter.mp (hEq.symm ▸ hb)).2
  obtain ⟨a, ha, haeq⟩ := mem_smul_finset.mp hb'
  simp only [smul_eq_mul] at haeq ⊢
  rwa [← haeq, mul_inv_cancel_left]

@[to_additive]
private lemma kneser_mul_overlap_disj_Y_sub_S {A B S K : Finset G} {e k₀ : G}
    (hS_ne : S.Nonempty) (hK_def : K = S.mulStabilizer)
    (hAeK : (A ∩ e • B) * K = A ∩ e • B)
    (hk₀K : k₀ ∈ K)
    (h_deficit : #((A * B) \ S) + #(((A ∪ e • B) * K) \ (A ∪ e • B)) + 2 ≤ #K)
    {a b : G} (haX : a ∈ A \ (A ∩ e • B))
    (hdisj_a : Disjoint ((e * k₀) • (B \ (B ∩ e⁻¹ • A))) (a • K)) (hb : b ∈ B) :
    a * b ∈ S := by
  set A' := A ∪ e • B
  set Ae := A ∩ e • B
  set Be := B ∩ e⁻¹ • A
  set X := A \ Ae
  set Y := (e * k₀) • (B \ Be)
  obtain ⟨_, hK_mul, hK_inv, hSK⟩ := mulStabilizer_props hS_ne hK_def
  by_contra habS
  set C := a • K
  have hC_sub_A'K : C ⊆ A' * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul (mem_union_left _ (mem_sdiff.mp haX).1) hk
  have hA'C : A' ∩ C = X ∩ C := by
    ext z
    simp only [A', mem_inter, mem_union]
    constructor
    · rintro ⟨hzA | hzeB, hzC⟩
      · refine ⟨mem_sdiff.mpr ⟨hzA, fun hzAe ↦ ?_⟩, hzC⟩
        obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hzC
        have : a ∈ Ae * K := mem_mul.mpr ⟨a * k, hzAe, k⁻¹, hK_inv k hk,
          mul_inv_cancel_right a k⟩
        exact (mem_sdiff.mp haX).2 (hAeK ▸ this)
      · exfalso
        obtain ⟨b', hb', rfl⟩ := mem_smul_finset.mp hzeB
        obtain ⟨k, hk, hkeq⟩ := mem_smul_finset.mp hzC
        by_cases hb'Be : b' ∈ Be
        · have : a ∈ Ae * K := by
            have hmem : e * b' ∈ Ae := by
              refine mem_inter.mpr ⟨?_, smul_mem_smul_finset hb'⟩
              obtain ⟨a', ha', ha'eq⟩ := mem_smul_finset.mp (mem_inter.mp hb'Be).2
              simp only [smul_eq_mul] at ha'eq
              rwa [← ha'eq, mul_inv_cancel_left]
            exact mem_mul.mpr ⟨e * b', hmem, k⁻¹, hK_inv k hk, by
              simp only [smul_eq_mul] at hkeq; rw [← hkeq, mul_inv_cancel_right]⟩
          exact (mem_sdiff.mp haX).2 (hAeK ▸ this)
        · have hmemY : (e * k₀) * b' ∈ Y := smul_mem_smul_finset (mem_sdiff.mpr ⟨hb', hb'Be⟩)
          have hmemC : (e * k₀) * b' ∈ C := mem_smul_finset.mpr ⟨k * k₀, hK_mul k hk k₀ hk₀K, by
            simp only [smul_eq_mul] at hkeq ⊢
            calc a * (k * k₀) = (a * k) * k₀ := by ac_rfl
              _ = (e * b') * k₀ := by rw [hkeq]
              _ = e * k₀ * b' := by ac_rfl⟩
          exact disjoint_left.mp hdisj_a hmemY hmemC
    · rintro ⟨hzX, hzC⟩
      exact ⟨Or.inl (mem_sdiff.mp hzX).1, hzC⟩
  have hcard_C : #(C \ A') + #(X ∩ C) = #K := by
    have := card_sdiff_add_card_inter C A'
    rw [inter_comm, hA'C, card_smul_finset] at this
    exact this
  have hdef_le : #(C \ A') ≤ #((A' * K) \ A') :=
    card_le_card (sdiff_subset_sdiff hC_sub_A'K Subset.rfl)
  have hshift_sub : b • (X ∩ C) ⊆ (A * B) \ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hz
    obtain ⟨hxX, hxC⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨mem_mul.mpr ⟨x, (mem_sdiff.mp hxX).1, b, hb, mul_comm x b⟩, fun hzS ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hxC
    have : a * b ∈ S * K := mem_mul.mpr ⟨b * (a * k), hzS, k⁻¹, hK_inv k hk, by
      calc b * (a * k) * k⁻¹ = a * b * (k * k⁻¹) := by ac_rfl
        _ = a * b := by rw [mul_inv_cancel, mul_one]⟩
    exact habS (hSK ▸ this)
  have hdiff_le : #(X ∩ C) ≤ #((A * B) \ S) := by
    calc #(X ∩ C) = #(b • (X ∩ C)) := (card_smul_finset _ _).symm
      _ ≤ #((A * B) \ S) := card_le_card hshift_sub
  omega

@[to_additive]
private lemma kneser_mul_overlap_boxed {A B K : Finset G} {e k₀ : G}
    (hK_mul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (hK_inv : ∀ x ∈ K, x⁻¹ ∈ K)
    (hBeK : (B ∩ e⁻¹ • A) * K = B ∩ e⁻¹ • A)
    (he_max : ∀ e' : G, (B ∩ e'⁻¹ • A).Nonempty → #(B ∩ e'⁻¹ • A) < #B →
      #(B ∩ e'⁻¹ • A) ≤ #(B ∩ e⁻¹ • A))
    (hk₀K : k₀ ∈ K) (he₀B_sub : (e * k₀) • B ⊆ A) :
    let X := A \ (A ∩ e • B)
    let Y := (e * k₀) • (B \ (B ∩ e⁻¹ • A))
    Y ⊆ X ∧ ∀ k ∈ K, (k • Y ∩ X).Nonempty → k • Y ⊆ X := by
  set Ae := A ∩ e • B
  set Be := B ∩ e⁻¹ • A
  set X := A \ Ae
  set Y₀ := B \ Be
  set e₀ := e * k₀
  set Y := e₀ • Y₀
  have hY_sub_X : Y ⊆ X := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hz
    refine mem_sdiff.mpr ⟨he₀B_sub (smul_mem_smul_finset (mem_sdiff.mp hy).1), fun hAe ↦ ?_⟩
    obtain ⟨_, hmem⟩ := mem_inter.mp hAe
    obtain ⟨b, hb, hbeq⟩ := mem_smul_finset.mp hmem
    have hyk₀ : y * k₀ = b := mul_left_cancel (a := e) (by
      simp only [smul_eq_mul, e₀] at hbeq ⊢; rw [hbeq]; ac_rfl)
    have hb_Be : b ∈ Be := by
      refine mem_inter.mpr ⟨hb, mem_smul_finset.mpr ⟨e₀ * y, (mem_inter.mp hAe).1, ?_⟩⟩
      simp only [smul_eq_mul] at hbeq ⊢; rw [← hbeq, inv_mul_cancel_left]
    have hy_Be : y ∈ Be := hBeK ▸ mem_mul.mpr ⟨b, hb_Be, k₀⁻¹, hK_inv k₀ hk₀K, by
      rw [← hyk₀, mul_inv_cancel_right]⟩
    exact (mem_sdiff.mp hy).2 hy_Be
  refine ⟨hY_sub_X, ?_⟩
  rintro k hk ⟨z, hz⟩
  obtain ⟨hzY, hzX⟩ := mem_inter.mp hz
  obtain ⟨w', hw'Y, rfl⟩ := mem_smul_finset.mp hzY
  obtain ⟨y, hyY₀, rfl⟩ := mem_smul_finset.mp hw'Y
  have hkk₀ : k₀ * k ∈ K := hK_mul k₀ hk₀K k hk
  have hshift : (e * (k₀ * k)) • B ⊆ A := kneser_mul_overlap_shift hBeK he_max hkk₀ hyY₀ (by
    have hA : k • e₀ • y ∈ A := (mem_sdiff.mp hzX).1
    simpa only [smul_eq_mul, e₀, mul_assoc, mul_comm, mul_left_comm] using hA)
  intro u hu
  obtain ⟨v, hvY, rfl⟩ := mem_smul_finset.mp hu
  obtain ⟨y', hy'Y₀, rfl⟩ := mem_smul_finset.mp hvY
  have huA : k • e₀ • y' ∈ A := by
    have h1 := hshift (smul_mem_smul_finset (a := e * (k₀ * k)) (mem_sdiff.mp hy'Y₀).1)
    simpa only [smul_eq_mul, e₀, mul_assoc, mul_comm, mul_left_comm] using h1
  refine mem_sdiff.mpr ⟨huA, fun huAe ↦ ?_⟩
  have hu_Be : y' * (k₀ * k) ∈ Be := by
    refine mem_inter.mpr ⟨?_, mem_smul_finset.mpr ⟨k • e₀ • y', huA, ?_⟩⟩
    · obtain ⟨b, hb, hbeq⟩ := mem_smul_finset.mp (mem_inter.mp huAe).2
      have : y' * (k₀ * k) = b := mul_left_cancel (a := e) (by
        simp only [smul_eq_mul, e₀] at hbeq ⊢; rw [hbeq]; ac_rfl)
      exact this ▸ hb
    · simp only [smul_eq_mul, e₀]
      calc e⁻¹ * (k * (e * k₀ * y')) = (e⁻¹ * e) * (y' * (k₀ * k)) := by ac_rfl
        _ = y' * (k₀ * k) := by rw [inv_mul_cancel, one_mul]
  have hy'_Be : y' ∈ Be := hBeK ▸ mem_mul.mpr ⟨y' * (k₀ * k), hu_Be, (k₀ * k)⁻¹, hK_inv _ hkk₀,
    mul_inv_cancel_right y' (k₀ * k)⟩
  exact (mem_sdiff.mp hy'Y₀).2 hy'_Be

@[to_additive]
private lemma kneser_mul_overlap_Yc_eq_singleton {A B S K : Finset G} {e k₀ : G}
    (hS_ne : S.Nonempty) (hK_def : K = S.mulStabilizer)
    (hS_sub : S ⊆ A * B) (hAeK : (A ∩ e • B) * K = A ∩ e • B)
    (hH_triv : ∀ g : G, g • (A * B) = A * B → g = 1)
    (hA_max : ∀ x : G, x • B ⊆ A * B → x ∈ A)
    (hk₀K : k₀ ∈ K)
    (h_deficit : #((A * B) \ S) + #(((A ∪ e • B) * K) \ (A ∪ e • B)) + 2 ≤ #K)
    (hY_sub_X : (e * k₀) • (B \ (B ∩ e⁻¹ • A)) ⊆ A \ (A ∩ e • B))
    (h_boxed : ∀ k ∈ K,
      (k • ((e * k₀) • (B \ (B ∩ e⁻¹ • A))) ∩ (A \ (A ∩ e • B))).Nonempty →
      k • ((e * k₀) • (B \ (B ∩ e⁻¹ • A))) ⊆ A \ (A ∩ e • B)) :
    let X := A \ (A ∩ e • B)
    let Y := (e * k₀) • (B \ (B ∩ e⁻¹ • A))
    let K' := K.filter fun k ↦ k • Y ⊆ X
    (∀ y ∈ Y, X ∩ (y • K) = (Y ∩ (y • K)) * K') ∧ ∀ y ∈ Y, Y ∩ (y • K) = {y} := by
  set Ae := A ∩ e • B
  set Be := B ∩ e⁻¹ • A
  set X := A \ Ae
  set Y := (e * k₀) • (B \ Be)
  set K' := K.filter fun k ↦ k • Y ⊆ X
  obtain ⟨h1K, hK_mul, hK_inv, hSK⟩ := mulStabilizer_props hS_ne hK_def
  have h1K' : (1 : G) ∈ K' := mem_filter.mpr ⟨h1K, by rwa [one_smul]⟩
  have hXc_eq : ∀ y ∈ Y, X ∩ (y • K) = (Y ∩ (y • K)) * K' := by
    intro y hyY
    ext z
    constructor
    · intro hz
      obtain ⟨hzX, hzC⟩ := mem_inter.mp hz
      obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hzC
      have hkK' : k ∈ K' := mem_filter.mpr ⟨hk, h_boxed k hk
        ⟨y * k, mem_inter.mpr ⟨mem_smul_finset.mpr ⟨y, hyY, by simp only [smul_eq_mul, mul_comm]⟩,
          hzX⟩⟩⟩
      exact mul_mem_mul (mem_inter.mpr ⟨hyY, mem_smul_finset.mpr ⟨1, h1K, by
        simp only [smul_eq_mul, mul_one]⟩⟩) hkK'
    · intro hz
      obtain ⟨y', hy', k, hkK', rfl⟩ := mem_mul.mp hz
      obtain ⟨hy'Y, hy'C⟩ := mem_inter.mp hy'
      obtain ⟨hkK, hksub⟩ := mem_filter.mp hkK'
      obtain ⟨ky', hky'K, rfl⟩ := mem_smul_finset.mp hy'C
      refine mem_inter.mpr ⟨hksub (mem_smul_finset.mpr ⟨y * ky', hy'Y, by
        simp only [smul_eq_mul, mul_comm]⟩),
        mem_smul_finset.mpr ⟨ky' * k, hK_mul ky' hky'K k hkK, by
          simp only [smul_eq_mul, mul_assoc]⟩⟩
  have hK'_stab_triv : ∀ m ∈ MulAction.stabilizer G K', m = 1 := by
    intro m hm
    have hmK' : m ∈ K' := by
      have := (MulAction.mem_stabilizer_finset'.mp hm) h1K'
      simpa only [smul_eq_mul, mul_one] using this
    have hmK : m ∈ K := (mem_filter.mp hmK').1
    have hmA : m ∈ MulAction.stabilizer G A := by
      rw [MulAction.mem_stabilizer_finset']
      intro a ha
      by_cases haAe : a ∈ Ae
      · have h1 : m * a ∈ Ae * K := mem_mul.mpr ⟨a, haAe, m, hmK, mul_comm a m⟩
        exact (mem_inter.mp (hAeK ▸ h1)).1
      · have haX : a ∈ X := mem_sdiff.mpr ⟨ha, haAe⟩
        by_cases hYint : (Y ∩ (a • K)).Nonempty
        · obtain ⟨y, hy⟩ := hYint
          obtain ⟨hyY, hyC⟩ := mem_inter.mp hy
          obtain ⟨ky, hkyK, rfl⟩ := mem_smul_finset.mp hyC
          have hcoset : (a * ky) • K = a • K := by
            ext u
            simp only [mem_smul_finset, smul_eq_mul]
            exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨ky * k, hK_mul ky hkyK k hk, by rw [← h]; ac_rfl⟩,
              fun ⟨k, hk, h⟩ ↦ ⟨ky⁻¹ * k, hK_mul ky⁻¹ (hK_inv ky hkyK) k hk, by
                rw [← h]; calc a * ky * (ky⁻¹ * k) = a * (ky * ky⁻¹) * k := by ac_rfl
                  _ = a * k := by rw [mul_inv_cancel, mul_one]⟩⟩
          have ha_in : a ∈ (Y ∩ (a • K)) * K' := by
            rw [← hcoset, ← hXc_eq (a * ky) hyY, hcoset]
            exact mem_inter.mpr ⟨haX, mem_smul_finset.mpr ⟨1, h1K, by
              simp only [smul_eq_mul, mul_one]⟩⟩
          obtain ⟨y', hy', k, hkK', hya⟩ := mem_mul.mp ha_in
          have hmk : m * k ∈ K' := (MulAction.mem_stabilizer_finset'.mp hm) hkK'
          have hma : m * a ∈ (Y ∩ (a • K)) * K' :=
            mem_mul.mpr ⟨y', hy', m * k, hmk, by rw [← hya]; ac_rfl⟩
          rw [← hcoset, ← hXc_eq (a * ky) hyY] at hma
          exact (mem_sdiff.mp (mem_inter.mp hma).1).1
        · rw [not_nonempty_iff_eq_empty] at hYint
          have hdisj_a : Disjoint Y (a • K) := disjoint_iff_inter_eq_empty.mpr hYint
          refine hA_max (m * a) fun z hz ↦ ?_
          obtain ⟨b, hb, rfl⟩ := mem_smul_finset.mp hz
          have habS : a * b ∈ S :=
            kneser_mul_overlap_disj_Y_sub_S hS_ne hK_def hAeK hk₀K h_deficit haX hdisj_a hb
          exact hS_sub (hSK ▸ mem_mul.mpr ⟨a * b, habS, m, hmK, by
            simp only [smul_eq_mul]; ac_rfl⟩)
    exact hH_triv m (by rw [← smul_mul_assoc, MulAction.mem_stabilizer_iff.mp hmA])
  refine ⟨hXc_eq, fun y hyY ↦ ?_⟩
  ext y'
  rw [mem_singleton]
  constructor
  · intro hy'
    obtain ⟨hy'Y, hy'C⟩ := mem_inter.mp hy'
    obtain ⟨ky', hky'K, hy'eq⟩ := mem_smul_finset.mp hy'C
    have hstab : ky' ∈ MulAction.stabilizer G K' := by
      rw [MulAction.mem_stabilizer_finset']
      intro k hkK'
      have hkK : k ∈ K := (mem_filter.mp hkK').1
      have hky'k : ky' * k ∈ K := hK_mul ky' hky'K k hkK
      have hx_in : (ky' * k) * y ∈ X := by
        have hy'k : k • y' ∈ X := (mem_filter.mp hkK').2 (smul_mem_smul_finset hy'Y)
        simp only [smul_eq_mul] at hy'eq hy'k
        rw [← hy'eq] at hy'k
        simpa only [mul_comm, mul_left_comm, mul_assoc] using hy'k
      exact mem_filter.mpr ⟨hky'k, h_boxed (ky' * k) hky'k
        ⟨(ky' * k) * y, mem_inter.mpr ⟨smul_mem_smul_finset hyY, hx_in⟩⟩⟩
    have h1 : ky' = 1 := hK'_stab_triv ky' hstab
    simp only [smul_eq_mul, h1, mul_one] at hy'eq
    exact hy'eq.symm
  · rintro rfl
    exact mem_inter.mpr ⟨hyY, mem_smul_finset.mpr ⟨1, h1K, by simp only [smul_eq_mul, mul_one]⟩⟩

@[to_additive]
private lemma kneser_mul_case_overlap {A B S K : Finset G} {e : G}
    (hS_ne : S.Nonempty) (hK_def : K = S.mulStabilizer)
    (hS_sub : S ⊆ A * B) (hS_strict : S ≠ A * B)
    (hS_eq : (A ∪ e • B) * (B ∩ e⁻¹ • A) = S)
    (hAeK : (A ∩ e • B) * K = A ∩ e • B)
    (hBeK : (B ∩ e⁻¹ • A) * K = B ∩ e⁻¹ • A)
    (hH_triv : ∀ g : G, g • (A * B) = A * B → g = 1)
    (hA_max : ∀ x : G, x • B ⊆ A * B → x ∈ A)
    (he_max : ∀ e' : G, (B ∩ e'⁻¹ • A).Nonempty → #(B ∩ e'⁻¹ • A) < #B →
      #(B ∩ e'⁻¹ • A) ≤ #(B ∩ e⁻¹ • A))
    (h_deficit : #((A * B) \ S) + #(((A ∪ e • B) * K) \ (A ∪ e • B)) + 2 ≤ #K)
    (hoverlap : ¬ Disjoint ((A \ (A ∩ e • B)) * K) ((e • (B \ (B ∩ e⁻¹ • A))) * K)) :
    False := by
  set A' := A ∪ e • B
  set Ae := A ∩ e • B
  set Be := B ∩ e⁻¹ • A
  set X := A \ Ae
  set Y₀ := B \ Be
  obtain ⟨_, hK_mul, hK_inv, hSK⟩ := mulStabilizer_props hS_ne hK_def
  rw [Finset.not_disjoint_iff] at hoverlap
  obtain ⟨w, hwX, hwY⟩ := hoverlap
  obtain ⟨x₀, hx₀X, kx, hkxK, hx₀eq⟩ := mem_mul.mp hwX
  obtain ⟨ey₀, hey₀, ky, hkyK, hey₀eq⟩ := mem_mul.mp hwY
  obtain ⟨y₀, hy₀Y₀, rfl⟩ := mem_smul_finset.mp hey₀
  set k₀ : G := ky * kx⁻¹
  have hk₀K : k₀ ∈ K := hK_mul ky hkyK kx⁻¹ (hK_inv kx hkxK)
  set e₀ : G := e * k₀
  have he₀y₀ : e₀ * y₀ ∈ A := by
    have : e₀ * y₀ = x₀ := by
      simp only [smul_eq_mul] at hey₀eq
      have h1 : x₀ * kx = e * y₀ * ky := hx₀eq.trans hey₀eq.symm
      have h2 := congrArg (· * kx⁻¹) h1
      simp only [mul_inv_cancel_right] at h2
      rw [h2]; simp only [e₀, k₀]; ac_rfl
    exact this ▸ (mem_sdiff.mp hx₀X).1
  have he₀B_sub : e₀ • B ⊆ A := kneser_mul_overlap_shift hBeK he_max hk₀K hy₀Y₀ he₀y₀
  obtain ⟨hY_sub_X, h_boxed⟩ := kneser_mul_overlap_boxed hK_mul hK_inv hBeK he_max hk₀K he₀B_sub
  obtain ⟨hXc_eq, hYc_eq⟩ := kneser_mul_overlap_Yc_eq_singleton hS_ne hK_def hS_sub hAeK hH_triv
    hA_max hk₀K h_deficit hY_sub_X h_boxed
  set Y : Finset G := e₀ • Y₀
  set K' : Finset G := K.filter fun k ↦ k • Y ⊆ X
  have hdiff_ne : ((A * B) \ S).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h_empty
    exact hS_strict (Subset.antisymm hS_sub h_empty)
  obtain ⟨c, hc⟩ := hdiff_ne
  obtain ⟨hcAB, hcS⟩ := mem_sdiff.mp hc
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_mul.mp hcAB
  have ha₁_not : a₁ ∉ Ae := by
    intro h
    obtain ⟨_, ha₁eB⟩ := mem_inter.mp h
    obtain ⟨b', hb', hb'eq⟩ := mem_smul_finset.mp ha₁eB
    have hb'_in : b' ∈ Be := by
      refine mem_inter.mpr ⟨hb', mem_smul_finset.mpr ⟨a₁, ha₁, ?_⟩⟩
      simp only [smul_eq_mul] at hb'eq ⊢
      rw [← hb'eq, inv_mul_cancel_left]
    have hmem : (e * b₁) * b' ∈ S :=
      hS_eq ▸ mul_mem_mul (mem_union_right _ (smul_mem_smul_finset hb₁)) hb'_in
    have heq : a₁ * b₁ = (e * b₁) * b' := by
      simp only [smul_eq_mul] at hb'eq; rw [← hb'eq]; ac_rfl
    exact hcS (heq ▸ hmem)
  have ha₁X : a₁ ∈ X := mem_sdiff.mpr ⟨ha₁, ha₁_not⟩
  have hYint₁ : (Y ∩ (a₁ • K)).Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    exact hcS (kneser_mul_overlap_disj_Y_sub_S hS_ne hK_def hAeK hk₀K h_deficit ha₁X
      (disjoint_iff_inter_eq_empty.mpr h_empty) hb₁)
  obtain ⟨y₁, hy₁⟩ := hYint₁
  obtain ⟨hy₁Y, hy₁C⟩ := mem_inter.mp hy₁
  obtain ⟨ky₁, hky₁K, hy₁eq⟩ := mem_smul_finset.mp hy₁C
  set C₁ := a₁ • K
  have hC₁_eq : C₁ = y₁ • K := by
    ext u
    simp only [C₁, mem_smul_finset, smul_eq_mul] at hy₁eq ⊢
    rw [← hy₁eq]
    exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨ky₁⁻¹ * k, hK_mul ky₁⁻¹ (hK_inv ky₁ hky₁K) k hk, by
        rw [← h]; calc a₁ * ky₁ * (ky₁⁻¹ * k) = a₁ * (ky₁ * ky₁⁻¹) * k := by ac_rfl
          _ = a₁ * k := by rw [mul_inv_cancel, mul_one]⟩,
      fun ⟨k, hk, h⟩ ↦ ⟨ky₁ * k, hK_mul ky₁ hky₁K k hk, by rw [← h]; ac_rfl⟩⟩
  have hXC₁_card : #(X ∩ C₁) = #K' := by
    rw [hC₁_eq, hXc_eq y₁ hy₁Y, hYc_eq y₁ hy₁Y, singleton_mul, card_smul_finset]
  have hA'C₁ : A' ∩ C₁ = (X ∩ C₁) ∪ (k₀⁻¹ • (Y ∩ C₁)) := by
    ext z
    simp only [A', mem_inter, mem_union]
    constructor
    · rintro ⟨hzA | hzeB, hzC₁⟩
      · refine Or.inl ⟨mem_sdiff.mpr ⟨hzA, fun hzAe ↦ ?_⟩, hzC₁⟩
        obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hzC₁
        have : a₁ ∈ Ae * K := mem_mul.mpr ⟨a₁ * k, hzAe, k⁻¹, hK_inv k hk,
          mul_inv_cancel_right a₁ k⟩
        exact ha₁_not (hAeK ▸ this)
      · obtain ⟨b, hb, rfl⟩ := mem_smul_finset.mp hzeB
        by_cases hbBe : b ∈ Be
        · exfalso
          obtain ⟨k, hk, hkeq⟩ := mem_smul_finset.mp hzC₁
          have hmem : e * b ∈ Ae := by
            refine mem_inter.mpr ⟨?_, smul_mem_smul_finset hb⟩
            obtain ⟨a', ha', ha'eq⟩ := mem_smul_finset.mp (mem_inter.mp hbBe).2
            simp only [smul_eq_mul] at ha'eq; rwa [← ha'eq, mul_inv_cancel_left]
          have : a₁ ∈ Ae * K := mem_mul.mpr ⟨e * b, hmem, k⁻¹, hK_inv k hk, by
            simp only [smul_eq_mul] at hkeq; rw [← hkeq, mul_inv_cancel_right]⟩
          exact ha₁_not (hAeK ▸ this)
        · refine Or.inr (mem_smul_finset.mpr ⟨e₀ * b, mem_inter.mpr ⟨
            smul_mem_smul_finset (mem_sdiff.mpr ⟨hb, hbBe⟩), ?_⟩, ?_⟩)
          · obtain ⟨k, hk, hkeq⟩ := mem_smul_finset.mp hzC₁
            exact mem_smul_finset.mpr ⟨k * k₀, hK_mul k hk k₀ hk₀K, by
              simp only [smul_eq_mul, e₀] at hkeq ⊢
              calc a₁ * (k * k₀) = (a₁ * k) * k₀ := by ac_rfl
                _ = (e * b) * k₀ := by rw [hkeq]
                _ = e * k₀ * b := by ac_rfl⟩
          · simp only [smul_eq_mul, e₀]
            calc k₀⁻¹ * (e * k₀ * b) = (k₀⁻¹ * k₀) * (e * b) := by ac_rfl
              _ = e * b := by rw [inv_mul_cancel, one_mul]
    · rintro (⟨hzX, hzC₁⟩ | hzY)
      · exact ⟨Or.inl (mem_sdiff.mp hzX).1, hzC₁⟩
      · obtain ⟨w', hw', rfl⟩ := mem_smul_finset.mp hzY
        obtain ⟨hw'Y, hw'C₁⟩ := mem_inter.mp hw'
        obtain ⟨b, hbY₀, rfl⟩ := mem_smul_finset.mp hw'Y
        obtain ⟨k, hk, hkeq⟩ := mem_smul_finset.mp hw'C₁
        refine ⟨Or.inr (mem_smul_finset.mpr ⟨b, (mem_sdiff.mp hbY₀).1, ?_⟩),
          mem_smul_finset.mpr ⟨k * k₀⁻¹, hK_mul k hk k₀⁻¹ (hK_inv k₀ hk₀K), ?_⟩⟩
        · simp only [smul_eq_mul, e₀]
          calc e * b = (k₀⁻¹ * k₀) * (e * b) := by rw [inv_mul_cancel, one_mul]
            _ = k₀⁻¹ * (e * k₀ * b) := by ac_rfl
        · simp only [smul_eq_mul] at hkeq ⊢
          rw [← mul_assoc, hkeq, mul_comm]
  have hA'C₁_disj : Disjoint (X ∩ C₁) (k₀⁻¹ • (Y ∩ C₁)) := by
    rw [disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨w', hw', rfl⟩ := mem_smul_finset.mp hz₂
    obtain ⟨hw'Y, _⟩ := mem_inter.mp hw'
    obtain ⟨b, hbY₀, rfl⟩ := mem_smul_finset.mp hw'Y
    have hz_eq : k₀⁻¹ • e₀ • b = e * b := by
      simp only [smul_eq_mul, e₀]
      calc k₀⁻¹ * (e * k₀ * b) = (k₀⁻¹ * k₀) * (e * b) := by ac_rfl
        _ = e * b := by rw [inv_mul_cancel, one_mul]
    have hzA : e * b ∈ A := hz_eq ▸ (mem_sdiff.mp (mem_inter.mp hz₁).1).1
    exact (mem_sdiff.mp hbY₀).2 (mem_inter.mpr ⟨(mem_sdiff.mp hbY₀).1,
      mem_smul_finset.mpr ⟨e * b, hzA, inv_mul_cancel_left e b⟩⟩)
  have hA'C₁_card : #(A' ∩ C₁) = #K' + 1 := by
    rw [hA'C₁, card_union_of_disjoint hA'C₁_disj, hXC₁_card, card_smul_finset, hC₁_eq,
      hYc_eq y₁ hy₁Y, card_singleton]
  have hC₁_sub_A'K : C₁ ⊆ A' * K := fun z hz ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hz
    exact mul_mem_mul (mem_union_left _ ha₁) hk
  have hcard_C₁ : #(C₁ \ A') + (#K' + 1) = #K := by
    have := card_sdiff_add_card_inter C₁ A'
    rw [inter_comm, hA'C₁_card, card_smul_finset] at this
    exact this
  have hdef_le : #(C₁ \ A') ≤ #((A' * K) \ A') :=
    card_le_card (sdiff_subset_sdiff hC₁_sub_A'K Subset.rfl)
  have hshift_sub : b₁ • (X ∩ C₁) ⊆ (A * B) \ S := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_smul_finset.mp hz
    obtain ⟨hxX, hxC₁⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨mem_mul.mpr ⟨x, (mem_sdiff.mp hxX).1, b₁, hb₁, mul_comm x b₁⟩,
      fun hzS ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_smul_finset.mp hxC₁
    have : a₁ * b₁ ∈ S * K := mem_mul.mpr ⟨b₁ * (a₁ * k), hzS, k⁻¹, hK_inv k hk, by
      calc b₁ * (a₁ * k) * k⁻¹ = a₁ * b₁ * (k * k⁻¹) := by ac_rfl
        _ = a₁ * b₁ := by rw [mul_inv_cancel, mul_one]⟩
    exact hcS (hSK ▸ this)
  have hdiff_le : #K' ≤ #((A * B) \ S) := by
    calc #K' = #(X ∩ C₁) := hXC₁_card.symm
      _ = #(b₁ • (X ∩ C₁)) := (card_smul_finset _ _).symm
      _ ≤ #((A * B) \ S) := card_le_card hshift_sub
  omega

@[to_additive]
private lemma smul_inter_inv_smul_eq (A B : Finset G) (e : G) :
    e • (B ∩ e⁻¹ • A) = A ∩ e • B := by
  ext x
  simp only [mem_smul_finset, mem_inter, smul_eq_mul]
  constructor
  · rintro ⟨b, ⟨hb, a, ha, haeq⟩, rfl⟩
    exact ⟨by rwa [← haeq, mul_inv_cancel_left], b, hb, rfl⟩
  · rintro ⟨hxA, b, hb, rfl⟩
    exact ⟨b, ⟨hb, e * b, hxA, inv_mul_cancel_left e b⟩, rfl⟩

@[to_additive]
private lemma union_smul_mul_inter_inv_smul_subset (A B : Finset G) (e : G) :
    (A ∪ e • B) * (B ∩ e⁻¹ • A) ⊆ A * B := by
  intro z hz
  obtain ⟨x, hx, b, hb, rfl⟩ := mem_mul.mp hz
  rcases mem_union.mp hx with hxA | hxeB
  · exact mul_mem_mul hxA (mem_inter.mp hb).1
  · obtain ⟨b', hb', rfl⟩ := mem_smul_finset.mp hxeB
    obtain ⟨a, ha, haeq⟩ := mem_smul_finset.mp (mem_inter.mp hb).2
    refine mem_mul.mpr ⟨a, ha, b', hb', ?_⟩
    simp only [smul_eq_mul] at haeq ⊢
    rw [← haeq]
    calc a * b' = (e * e⁻¹) * (a * b') := by rw [mul_inv_cancel, one_mul]
      _ = e * b' * (e⁻¹ * a) := by ac_rfl

@[to_additive]
private lemma card_union_smul_add_card_inter_inv_smul (A B : Finset G) (e : G) :
    #(A ∪ e • B) + #(B ∩ e⁻¹ • A) = #A + #B := by
  rw [← card_smul_finset e (B ∩ e⁻¹ • A), smul_inter_inv_smul_eq,
    card_union_add_card_inter, card_smul_finset]

@[to_additive]
private lemma mul_inter_stabilizer_eq_of_max {A B : Finset G} {e : G}
    (hA : A.Nonempty) (hBe : (B ∩ e⁻¹ • A).Nonempty)
    (hA_max : ∀ x : G, x • B ⊆ A * B → x ∈ A)
    (hB_max : ∀ y : G, y • A ⊆ A * B → y ∈ B) :
    let K := ((A ∪ e • B) * (B ∩ e⁻¹ • A)).mulStabilizer
    (B ∩ e⁻¹ • A) * K = B ∩ e⁻¹ • A ∧ (A ∩ e • B) * K = A ∩ e • B := by
  set A' := A ∪ e • B
  set Be := B ∩ e⁻¹ • A
  set Ae := A ∩ e • B
  set S := A' * Be
  set K := S.mulStabilizer
  have hS_ne : S.Nonempty := (hA.mono subset_union_left).mul hBe
  have hS_sub : S ⊆ A * B := union_smul_mul_inter_inv_smul_subset A B e
  have hSK : S * K = S := mul_mulStabilizer_eq_self hS_ne
  have hBeK_sub_B : Be * K ⊆ B := by
    intro y hy
    refine hB_max y fun z hz ↦ ?_
    obtain ⟨a, ha, rfl⟩ := mem_smul_finset.mp hz
    have hmem : a * y ∈ A' * (Be * K) := mul_mem_mul (mem_union_left _ ha) hy
    rw [← mul_assoc, hSK] at hmem
    exact hS_sub (by simpa only [smul_eq_mul, mul_comm] using hmem)
  have hAeK_eq : e • (Be * K) = Ae * K := by
    rw [← smul_mul_assoc, smul_inter_inv_smul_eq]
  have hAeK_sub_A : Ae * K ⊆ A := by
    intro x hx
    refine hA_max x fun z hz ↦ ?_
    obtain ⟨b, hb, rfl⟩ := mem_smul_finset.mp hz
    rw [← hAeK_eq] at hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hx
    have hmem : (e * b) * y ∈ A' * (Be * K) :=
      mul_mem_mul (mem_union_right _ (smul_mem_smul_finset hb)) hy
    rw [← mul_assoc, hSK] at hmem
    exact hS_sub (by simpa only [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hmem)
  have hBeK_eq : Be * K = Be := by
    refine Subset.antisymm (fun y hy ↦ mem_inter.mpr ⟨hBeK_sub_B hy, ?_⟩)
      (fun y hy ↦ mem_mul.mpr ⟨y, hy, 1, one_mem_mulStabilizer hS_ne, mul_one y⟩)
    exact mem_smul_finset.mpr
      ⟨e * y, hAeK_sub_A (hAeK_eq ▸ smul_mem_smul_finset hy), inv_mul_cancel_left e y⟩
  exact ⟨hBeK_eq, by rw [← hAeK_eq, hBeK_eq, smul_inter_inv_smul_eq]⟩

@[to_additive]
private lemma exists_max_inter_inv_smul {A B : Finset G}
    (hH_triv : ∀ g : G, g • (A * B) = A * B → g = 1) (hB_gt : 1 < #B) :
    ∃ e : G, (B ∩ e⁻¹ • A).Nonempty ∧ #(B ∩ e⁻¹ • A) < #B ∧
      ∀ e' : G, (B ∩ e'⁻¹ • A).Nonempty → #(B ∩ e'⁻¹ • A) < #B →
        #(B ∩ e'⁻¹ • A) ≤ #(B ∩ e⁻¹ • A) := by
  set E := (A / B).filter fun e ↦ (B ∩ e⁻¹ • A).Nonempty ∧ #(B ∩ e⁻¹ • A) < #B
  have hE_ne : E.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := one_lt_card.mp hB_gt
    have hsub : (b₁⁻¹ * b₂) • A ⊆ A := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_smul_finset.mp hz
      set e := a * b₁⁻¹
      have he_div : e ∈ A / B := mem_div.mpr ⟨a, ha, b₁, hb₁, div_eq_mul_inv a b₁⟩
      have hb₁_in : b₁ ∈ B ∩ e⁻¹ • A := by
        refine mem_inter.mpr ⟨hb₁, mem_smul_finset.mpr ⟨a, ha, ?_⟩⟩
        simp only [smul_eq_mul, e, mul_inv, inv_inv]
        calc a⁻¹ * b₁ * a = b₁ * (a⁻¹ * a) := by ac_rfl
          _ = b₁ := by rw [inv_mul_cancel, mul_one]
      have hge : #B ≤ #(B ∩ e⁻¹ • A) := by
        by_contra hlt
        push Not at hlt
        have heE : e ∈ E := mem_filter.mpr ⟨he_div, ⟨b₁, hb₁_in⟩, hlt⟩
        rw [h_empty] at heE
        exact notMem_empty e heE
      have hEq : B ∩ e⁻¹ • A = B := eq_of_subset_of_card_le inter_subset_left hge
      obtain ⟨a', ha', ha'eq⟩ := mem_smul_finset.mp (mem_inter.mp (hEq.symm ▸ hb₂)).2
      have hza' : (b₁⁻¹ * b₂) • a = a' := by
        have h1 := congrArg (e * ·) ha'eq
        simp only [smul_eq_mul, mul_inv_cancel_left] at h1
        rw [h1]
        simp only [smul_eq_mul, e]
        ac_rfl
      exact hza' ▸ ha'
    have hstabA : (b₁⁻¹ * b₂) • A = A :=
      eq_of_subset_of_card_le hsub (le_of_eq (card_smul_finset _ A).symm)
    have h1 : b₁⁻¹ * b₂ = 1 := hH_triv _ (by rw [← smul_mul_assoc, hstabA])
    exact hne (inv_mul_eq_one.mp h1)
  obtain ⟨e, heE, he_max_E⟩ := exists_max_image E (fun e ↦ #(B ∩ e⁻¹ • A)) hE_ne
  obtain ⟨_, hBe_ne, hBe_lt⟩ := mem_filter.mp heE
  refine ⟨e, hBe_ne, hBe_lt,
    fun e' hne' hlt' ↦ he_max_E e' (mem_filter.mpr ⟨?_, hne', hlt'⟩)⟩
  obtain ⟨b, hb⟩ := hne'
  obtain ⟨hbB, hbA⟩ := mem_inter.mp hb
  obtain ⟨a, ha, haeq⟩ := mem_smul_finset.mp hbA
  refine mem_div.mpr ⟨a, ha, b, hbB, ?_⟩
  simp only [smul_eq_mul] at haeq
  rw [div_eq_mul_inv, ← haeq, mul_inv, inv_inv]
  calc a * (e' * a⁻¹) = (a * a⁻¹) * e' := by ac_rfl
    _ = e' := by rw [mul_inv_cancel, one_mul]

@[to_additive]
private lemma card_le_card_mul_of_nonempty {A B : Finset G} (hB : B.Nonempty) :
    #A ≤ #(A * B) := by
  obtain ⟨b, hb⟩ := hB
  calc #A = #(b • A) := (card_smul_finset b A).symm
    _ ≤ #(A * B) := card_le_card fun z hz ↦ by
        obtain ⟨a, ha, rfl⟩ := mem_smul_finset.mp hz
        exact mem_mul.mpr ⟨a, ha, b, hb, mul_comm a b⟩

@[to_additive]
private lemma insert_mul_eq_of_smul_subset {A B : Finset G} {x : G} (hx : x • B ⊆ A * B) :
    insert x A * B = A * B := by
  refine Subset.antisymm ?_ (mul_subset_mul (subset_insert x A) Subset.rfl)
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hz
  rcases mem_insert.mp ha with rfl | haA
  · exact hx (smul_mem_smul_finset hb)
  · exact mul_mem_mul haA hb

end CommGroup

/-! ### Main induction and Kneser's theorem -/

@[to_additive]
private lemma kneser_mul_aux :
    ∀ m₁ m₂ m₃ : ℕ,
      ∀ {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G},
        A.Nonempty → B.Nonempty →
        #(A * B) = m₁ →
        2 * #(A * B) - (#A + #B) = m₂ →
        #B = m₃ →
        #A + #B ≤ #(A * B) + #(A * B).mulStabilizer := by
  intro m₁
  induction m₁ using Nat.strong_induction_on with
  | ind m₁ ih₁ =>
    intro m₂
    induction m₂ using Nat.strong_induction_on with
    | ind m₂ ih₂ =>
      intro m₃
      induction m₃ using Nat.strong_induction_on with
      | ind m₃ ih₃ =>
        intro G _ _ A B hA hB hm₁ hm₂ hm₃
        have hAB : (A * B).Nonempty := hA.mul hB
        set H := (A * B).mulStabilizer
        have hH_pos : 0 < #H := card_mulStabilizer_pos hAB
        by_cases hH_gt : 1 < #H
        · classical
          set Hsub := MulAction.stabilizer G (A * B)
          set π := QuotientGroup.mk' Hsub
          set Aq := A.image π
          set Bq := B.image π
          have hAqB : Aq * Bq = (A * B).image π := by
            ext z
            simp only [Aq, Bq, mem_mul, mem_image]
            constructor
            · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
              exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul π a b⟩
            · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
              exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_mul π a b).symm⟩
          have hcard_AB : #(A * B) = #(Aq * Bq) * #H := by
            have h := card_mul_subgroup_eq_card_image_mul_card Hsub
              (fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAB) (A * B)
            rw [mul_mulStabilizer_eq_self hAB, ← hAqB] at h
            exact h
          have hAqB_pos : 0 < #(Aq * Bq) := ((hA.image π).mul (hB.image π)).card_pos
          have hAqB_lt : #(Aq * Bq) < m₁ := by
            rw [← hm₁, hcard_AB]
            exact lt_mul_of_one_lt_right hAqB_pos hH_gt
          have h_ih := ih₁ #(Aq * Bq) hAqB_lt (2 * #(Aq * Bq) - (#Aq + #Bq)) #Bq
            (hA.image π) (hB.image π) rfl rfl rfl
          change #Aq + #Bq ≤ #(Aq * Bq) + #(Aq * Bq).mulStabilizer at h_ih
          have h_stab_q : #(Aq * Bq).mulStabilizer = 1 := by
            rw [hAqB]
            exact card_mulStabilizer_image_quotient hAB
          rw [h_stab_q] at h_ih
          have hA_le : #A ≤ #Aq * #H := by
            have h := card_mul_subgroup_eq_card_image_mul_card Hsub
              (fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAB) A
            rw [← h]
            exact card_le_card fun a ha ↦
              mem_mul.mpr ⟨a, ha, 1, one_mem_mulStabilizer hAB, mul_one a⟩
          have hB_le : #B ≤ #Bq * #H := by
            have h := card_mul_subgroup_eq_card_image_mul_card Hsub
              (fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAB) B
            rw [← h]
            exact card_le_card fun b hb ↦
              mem_mul.mpr ⟨b, hb, 1, one_mem_mulStabilizer hAB, mul_one b⟩
          have hmul := Nat.mul_le_mul_right #H h_ih
          rw [add_mul, add_mul, one_mul, ← hcard_AB] at hmul
          omega
        have hH_eq : #H = 1 := by omega
        have hH_triv : ∀ g : G, g • (A * B) = A * B → g = 1 := fun g hg ↦
          card_le_one.mp (le_of_eq hH_eq) g ((mem_mulStabilizer_iff hAB).mpr hg) 1
            (one_mem_mulStabilizer hAB)
        by_contra h_lt
        push Not at h_lt
        have hA_le_AB : #A ≤ #(A * B) := card_le_card_mul_of_nonempty hB
        have hB_le_AB : #B ≤ #(A * B) := by rw [mul_comm]; exact card_le_card_mul_of_nonempty hA
        have hA_max : ∀ x : G, x • B ⊆ A * B → x ∈ A := by
          intro x hx
          by_contra hxA
          have hA₁B : insert x A * B = A * B := insert_mul_eq_of_smul_subset hx
          have hA₁_card : #(insert x A) = #A + 1 := card_insert_of_notMem hxA
          have hA₁_le : #(insert x A) ≤ #(A * B) := hA₁B ▸ card_le_card_mul_of_nonempty hB
          have hm₂_lt : 2 * #(insert x A * B) - (#(insert x A) + #B) < m₂ := by
            rw [hA₁B]; omega
          have h_ih := ih₂ (2 * #(insert x A * B) - (#(insert x A) + #B)) hm₂_lt #B
            (insert_nonempty x A) hB (by rw [hA₁B, hm₁]) rfl rfl
          rw [hA₁B, hA₁_card] at h_ih
          change #A + 1 + #B ≤ #(A * B) + #H at h_ih
          omega
        have hB_max : ∀ y : G, y • A ⊆ A * B → y ∈ B := by
          intro y hy
          by_contra hyB
          have hAB₁ : A * insert y B = A * B := by
            rw [mul_comm, insert_mul_eq_of_smul_subset (by rwa [mul_comm]), mul_comm]
          have hB₁_card : #(insert y B) = #B + 1 := card_insert_of_notMem hyB
          have hB₁_le : #(insert y B) ≤ #(A * B) := by
            rw [← hAB₁, mul_comm]; exact card_le_card_mul_of_nonempty hA
          have hm₂_lt : 2 * #(A * insert y B) - (#A + #(insert y B)) < m₂ := by
            rw [hAB₁]; omega
          have h_ih := ih₂ (2 * #(A * insert y B) - (#A + #(insert y B))) hm₂_lt #(insert y B)
            hA (insert_nonempty y B) (by rw [hAB₁, hm₁]) rfl rfl
          rw [hAB₁, hB₁_card] at h_ih
          change #A + (#B + 1) ≤ #(A * B) + #H at h_ih
          omega
        have hB_gt : 1 < #B := by have := hB.card_pos; omega
        obtain ⟨e, hBe_ne, hBe_lt, he_max⟩ := exists_max_inter_inv_smul hH_triv hB_gt
        set A' := A ∪ e • B
        set Be := B ∩ e⁻¹ • A
        set S := A' * Be
        set K := S.mulStabilizer
        have hA'_ne : A'.Nonempty := hA.mono subset_union_left
        have hS_ne : S.Nonempty := hA'_ne.mul hBe_ne
        have hS_sub : S ⊆ A * B := union_smul_mul_inter_inv_smul_subset A B e
        have hcard_sum : #A' + #Be = #A + #B := card_union_smul_add_card_inter_inv_smul A B e
        by_cases hS_eq_AB : S = A * B
        · have h_ih := ih₃ #Be (by omega) hA'_ne hBe_ne
            (by change #S = m₁; rw [hS_eq_AB, hm₁])
            (by change 2 * #S - (#A' + #Be) = m₂; rw [hS_eq_AB, hcard_sum]; exact hm₂) rfl
          change #A' + #Be ≤ #S + #S.mulStabilizer at h_ih
          rw [hS_eq_AB, hcard_sum] at h_ih
          change #A + #B ≤ #(A * B) + #H at h_ih
          omega
        have hS_lt : #S < m₁ := by
          rw [← hm₁]
          exact card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS_sub, hS_eq_AB⟩)
        have hK_ne : K.Nonempty := mulStabilizer_nonempty hS_ne
        have hA'K_mul_BeK : (A' * K) * (Be * K) = S := mul_stabilizer_mul_stabilizer hA'_ne hBe_ne
        have h_strong := ih₁ #S hS_lt (2 * #S - (#(A' * K) + #(Be * K))) #(Be * K)
          (hA'_ne.mul hK_ne) (hBe_ne.mul hK_ne) (congrArg card hA'K_mul_BeK)
          (by rw [hA'K_mul_BeK]) rfl
        rw [hA'K_mul_BeK] at h_strong
        obtain ⟨hBeK, hAeK⟩ := mul_inter_stabilizer_eq_of_max hA hBe_ne hA_max hB_max
        have hA'_sub : A' ⊆ A' * K := fun x hx ↦
          mem_mul.mpr ⟨x, hx, 1, one_mem_mulStabilizer hS_ne, mul_one x⟩
        have hcard_A'K : #(A' * K) = #A' + #((A' * K) \ A') := by
          rw [← card_sdiff_add_card_eq_card hA'_sub, add_comm]
        have hcard_AB_S : #(A * B) = #S + #((A * B) \ S) := by
          rw [← card_sdiff_add_card_eq_card hS_sub, add_comm]
        have h_deficit : #((A * B) \ S) + #((A' * K) \ A') + 2 ≤ #K := by
          change #(A' * K) + #(Be * K) ≤ #S + #K at h_strong
          change Be * K = Be at hBeK
          rw [hBeK] at h_strong
          omega
        by_cases hdisj :
            Disjoint ((A \ (A ∩ e • B)) * K) ((e • (B \ (B ∩ e⁻¹ • A))) * K)
        · exact kneser_mul_case_disjoint hS_ne rfl hS_sub hS_eq_AB rfl hAeK h_deficit hdisj
        · exact kneser_mul_case_overlap hS_ne rfl hS_sub hS_eq_AB rfl hAeK hBeK hH_triv hA_max
            he_max h_deficit hdisj

section KneserTheorems

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Weak form of Kneser's multiplication theorem: for nonempty finite subsets `A, B` of a
commutative group `G`, `#A + #B ≤ #(A * B) + #(A * B).mulStabilizer`. -/
@[to_additive
/-- Weak form of Kneser's addition theorem: for nonempty finite subsets `A, B` of an additive
commutative group `G`, `#A + #B ≤ #(A + B) + #(A + B).addStabilizer`. -/]
theorem card_add_card_le_card_mul_add_card_stabilizer {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A * B) + #(A * B).mulStabilizer :=
  kneser_mul_aux #(A * B) (2 * #(A * B) - (#A + #B)) #B hA hB rfl rfl rfl

/-- Kneser's multiplication theorem (subtraction-free strong form): for nonempty finite subsets
`A, B` of a commutative group `G` with stabilizer `H := (A * B).mulStabilizer`,
`#(A * H) + #(B * H) ≤ #(A * B) + #H`. -/
@[to_additive
/-- Kneser's addition theorem (subtraction-free strong form): for nonempty finite subsets `A, B`
of an additive commutative group `G` with stabilizer `H := (A + B).addStabilizer`,
`#(A + H) + #(B + H) ≤ #(A + B) + #H`. -/]
theorem card_mul_stabilizer_add_le {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A * (A * B).mulStabilizer) + #(B * (A * B).mulStabilizer) ≤
      #(A * B) + #(A * B).mulStabilizer := by
  have hH : (A * B).mulStabilizer.Nonempty := mulStabilizer_nonempty (hA.mul hB)
  have h := card_add_card_le_card_mul_add_card_stabilizer (hA.mul hH) (hB.mul hH)
  rwa [mul_stabilizer_mul_stabilizer hA hB] at h

/-- Kneser's multiplication theorem: for nonempty finite subsets `A, B` of a commutative group `G`
with stabilizer `H := (A * B).mulStabilizer`, `#(A * H) + #(B * H) - #H ≤ #(A * B)`.
Because `A` and `B` are nonempty, `#H ≤ #(A * H)` and `#H ≤ #(B * H)`, so the natural-number
subtraction is exact (non-clamping). -/
@[to_additive
/-- Kneser's addition theorem: for nonempty finite subsets `A, B` of an additive commutative group
`G` with stabilizer `H := (A + B).addStabilizer`, `#(A + H) + #(B + H) - #H ≤ #(A + B)`.
Because `A` and `B` are nonempty, `#H ≤ #(A + H)` and `#H ≤ #(B + H)`, so the natural-number
subtraction is exact (non-clamping). -/]
theorem kneser_mul {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    #(A * (A * B).mulStabilizer) + #(B * (A * B).mulStabilizer) - #(A * B).mulStabilizer ≤
      #(A * B) :=
  Nat.sub_le_of_le_add (card_mul_stabilizer_add_le hA hB)

/-- Quotient form of Kneser's multiplication theorem: for nonempty finite subsets `A, B` of a
commutative group `G`, the images of `A`, `B`, and `A * B` in
`G ⧸ MulAction.stabilizer G (A * B)` satisfy `#Ā + #B̄ ≤ #(A * B)̄ + 1`. -/
@[to_additive
/-- Quotient form of Kneser's addition theorem: for nonempty finite subsets `A, B` of an additive
commutative group `G`, the images of `A`, `B`, and `A + B` in
`G ⧸ AddAction.stabilizer G (A + B)` satisfy `#Ā + #B̄ ≤ #(A + B)̄ + 1`. -/]
theorem kneser_quotient_mul {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty)
    [DecidableEq (G ⧸ MulAction.stabilizer G (A * B))] :
    #(A.image (QuotientGroup.mk' (MulAction.stabilizer G (A * B)))) +
      #(B.image (QuotientGroup.mk' (MulAction.stabilizer G (A * B)))) ≤
      #((A * B).image (QuotientGroup.mk' (MulAction.stabilizer G (A * B)))) + 1 := by
  have hAB : (A * B).Nonempty := hA.mul hB
  have hH_pos : 0 < #(A * B).mulStabilizer := card_mulStabilizer_pos hAB
  have h := card_mul_stabilizer_add_le hA hB
  have hmem : ∀ g, g ∈ (A * B).mulStabilizer ↔ g ∈ MulAction.stabilizer G (A * B) :=
    fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAB
  rw [card_mul_subgroup_eq_card_image_mul_card _ hmem A,
    card_mul_subgroup_eq_card_image_mul_card _ hmem B] at h
  have hAB_card := card_mul_subgroup_eq_card_image_mul_card _ hmem (A * B)
  rw [mul_mulStabilizer_eq_self hAB] at hAB_card
  rw [hAB_card] at h
  have h' : (#(A.image (QuotientGroup.mk' (MulAction.stabilizer G (A * B)))) +
      #(B.image (QuotientGroup.mk' (MulAction.stabilizer G (A * B))))) *
      #(A * B).mulStabilizer ≤
      (#((A * B).image (QuotientGroup.mk' (MulAction.stabilizer G (A * B)))) + 1) *
      #(A * B).mulStabilizer := by
    rw [add_mul, add_mul, one_mul]
    exact h
  exact Nat.le_of_mul_le_mul_right h' hH_pos

/-- Kneser's multiplication theorem in `Subgroup`-carrier `Nat.card` form: for nonempty finite
subsets `A, B` of a commutative group `G`,
`#A + #B ≤ #(A * B) + Nat.card (MulAction.stabilizer G (A * B))`. -/
@[to_additive
/-- Kneser's addition theorem in `AddSubgroup`-carrier `Nat.card` form: for nonempty finite
subsets `A, B` of an additive commutative group `G`,
`#A + #B ≤ #(A + B) + Nat.card (AddAction.stabilizer G (A + B))`. -/]
theorem card_add_card_le_card_mul_add_natCard_stabilizer {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B ≤ #(A * B) + Nat.card (MulAction.stabilizer G (A * B)) := by
  rw [← card_mulStabilizer_eq_natCard (hA.mul hB)]
  exact card_add_card_le_card_mul_add_card_stabilizer hA hB

end KneserTheorems

/-! ### Non-vacuity and sharpness witness -/

/-- Sharpness and non-vacuity witness for Kneser's addition theorem in `ZMod 6`:
taking `A = {0, 1, 3, 4}` and `B = {0, 3}`, the sumset `A + B = {0, 1, 3, 4}` has nontrivial
stabilizer `H = {0, 3}` of cardinality `2`, violates the trivial-stabilizer bound
(`#(A + B) + 1 < #A + #B`), and achieves exact equality `#(A + H) + #(B + H) - #H = #(A + B)`
in `Finset.kneser_add`. -/
theorem exists_kneser_add_tight_nontrivial_stabilizer :
    ∃ A B : Finset (ZMod 6),
      A.Nonempty ∧ B.Nonempty ∧
      #(A + B).addStabilizer = 2 ∧
      #(A + B) + 1 < #A + #B ∧
      #(A + (A + B).addStabilizer) + #(B + (A + B).addStabilizer) - #(A + B).addStabilizer =
        #(A + B) := by
  refine ⟨{0, 1, 3, 4}, {0, 3}, ?_⟩
  decide

end Finset
