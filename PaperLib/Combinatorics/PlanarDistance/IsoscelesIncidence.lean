module

public import PaperLib.Combinatorics.PlanarDistance.IsoscelesKinematic
public import PaperLib.Combinatorics.PlanarDistance.DistancePairs
public import PaperLib.Combinatorics.PlanarDistance.BisectorIncidence
public import PaperLib.Combinatorics.PlanarDistance.IsoscelesExponent
public import PaperLib.Combinatorics.PointPlaneIncidence.RudnevProof

/-!
# Bisector Energy via Rudnev's Point–Plane Bound

Proposition 12 of Murphy–Petridis–Pham–Rudnev–Stevens, *On the pinned distances problem in
positive characteristic*, J. Lond. Math. Soc. **105** (2022), 469–499 (arXiv 2003.00510), over an
arbitrary field `F` with `(2 : F) ≠ 0`: if at most `k` points of a finite set `A ⊆ F × F` lie on
any line or circle, and `|A| ^ (3 / 2) ≤ p ^ 2` in characteristic `p > 0`, then
`bisectorEnergy A ≤ C ((k + 1) |A| ^ 2 + |A| √|A| √(T + |A| ^ 2))`, where `T` is the number of
non-isotropic isosceles triples of `A`.

Quadruples whose segment `a c` is isotropic are at most `k |A| ^ 2`. The rest split by the
quadratic length `r ≠ 0` of `a c`; within one class the kinematic map of `IsoscelesKinematic`
turns them into orthogonal point–plane pairs, and Rudnev's bound
(`Projectivization.rudnev_point_plane_incidence_orthogonal`) applies after cutting the class into
three pieces of fewer than `p ^ 2` points. Cauchy–Schwarz and the second moment
`∑_r |S_r| ^ 2 ≤ |A| (T + |A| ^ 2)` finish the count.

## Main declarations

- `PlanarDistance.card_kinOrth_le`: Rudnev's bound for one distance class.
- `PlanarDistance.bisectorEnergy_le_sum_kinOrth`: the split of `bisectorEnergy` by distance.
- `PlanarDistance.sum_card_planarDistPairs_le`, `PlanarDistance.sum_card_planarDistPairs_sq_le`:
  first and second moments of the distance classes.
- `PlanarDistance.bisectorEnergy_le_of_rich`: Proposition 12.
- `PlanarDistance.exists_isoscelesTriples_le_rpow_seven_thirds`: Theorem 4 (the `7 / 3` bound)
  for `(2 : F) ≠ 0`, from Proposition 12, the pruning of `IsoscelesPruning` and the exponent step
  of `IsoscelesExponent`.
-/

@[expose] public section

namespace PlanarDistance

open Finset

open scoped LinearAlgebra.Projectivization

universe u

section Helpers

variable {F : Type*} [Field F]

/-- A field with `(2 : F) ≠ 0` does not have characteristic `2`. -/
theorem ringChar_ne_two_of_two_ne_zero (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro h
  apply h2
  have := ringChar.Nat.cast_ringChar (R := F)
  rw [h] at this
  exact_mod_cast this

/-- Two legs `x`, `y` of the same nonzero quadratic length with an isotropic base `x - y` are
equal. -/
theorem eq_of_planarNormSq_sub_eq_zero (h2 : (2 : F) ≠ 0) {x y : F × F}
    (hx : planarNormSq x ≠ 0) (hxy : planarNormSq y = planarNormSq x)
    (h : planarNormSq (x - y) = 0) : x = y := by
  simp only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] at hx hxy h
  have hdot2 : 2 * (x.1 * (x.1 - y.1) + x.2 * (x.2 - y.2)) = 0 := by
    linear_combination h - hxy
  have hdot := (mul_eq_zero.mp hdot2).resolve_left h2
  have hcr2 : (x.1 * (x.2 - y.2) - x.2 * (x.1 - y.1)) ^ 2 = 0 := by
    linear_combination (x.1 ^ 2 + x.2 ^ 2) * h - (x.1 * (x.1 - y.1) + x.2 * (x.2 - y.2) +
      0) * hdot
  have hcr := pow_eq_zero_iff (two_ne_zero) |>.mp hcr2
  have h1 : (x.1 ^ 2 + x.2 ^ 2) * (x.1 - y.1) = 0 := by
    linear_combination x.1 * hdot - x.2 * hcr
  have h2' : (x.1 ^ 2 + x.2 ^ 2) * (x.2 - y.2) = 0 := by
    linear_combination x.2 * hdot + x.1 * hcr
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hx))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_left hx))

/-- The reflection conditions determine the fourth point. -/
theorem eq_of_reflection {a b c d d' : F × F} (hab : planarNormSq (a - b) ≠ 0)
    (h₁ : (b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) - (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1)) = 0)
    (h₂ : planarDot (b - a) ((c - a) + (d - b)) = 0)
    (h₁' : (b.1 - a.1) * ((d'.2 - b.2) - (c.2 - a.2)) -
      (b.2 - a.2) * ((d'.1 - b.1) - (c.1 - a.1)) = 0)
    (h₂' : planarDot (b - a) ((c - a) + (d' - b)) = 0) : d = d' := by
  rw [planarNormSq_def] at hab
  rw [planarDot_def] at h₂ h₂'
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hab h₂ h₂'
  have e1 : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * (d.1 - d'.1) = 0 := by
    linear_combination (b.1 - a.1) * (h₂ - h₂') - (b.2 - a.2) * (h₁ - h₁')
  have e2 : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * (d.2 - d'.2) = 0 := by
    linear_combination (b.2 - a.2) * (h₂ - h₂') + (b.1 - a.1) * (h₁ - h₁')
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hab))
    (sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left hab))

/-- A finite set of size at most `3 m` is a union of three subsets of size at most `m`. -/
theorem exists_three_subsets {α : Type*} [DecidableEq α] (S : Finset α) {m : ℕ}
    (hS : S.card ≤ 3 * m) :
    ∃ S₁ S₂ S₃ : Finset α, S ⊆ S₁ ∪ S₂ ∪ S₃ ∧ S₁ ⊆ S ∧ S₂ ⊆ S ∧ S₃ ⊆ S ∧
      S₁.card ≤ m ∧ S₂.card ≤ m ∧ S₃.card ≤ m := by
  obtain ⟨S₁, h₁, c₁⟩ := exists_subset_card_eq (min_le_right m S.card)
  obtain ⟨S₂, h₂, c₂⟩ := exists_subset_card_eq (min_le_right m (S \ S₁).card)
  refine ⟨S₁, S₂, (S \ S₁) \ S₂, fun x hx ↦ ?_, h₁, h₂.trans sdiff_subset,
    sdiff_subset.trans sdiff_subset, c₁ ▸ min_le_left _ _, c₂ ▸ min_le_left _ _, ?_⟩
  · by_cases hx1 : x ∈ S₁
    · exact mem_union_left _ (mem_union_left _ hx1)
    by_cases hx2 : x ∈ S₂
    · exact mem_union_left _ (mem_union_right _ hx2)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hx1⟩, hx2⟩)
  · rw [card_sdiff_of_subset h₂, card_sdiff_of_subset h₁, c₂, card_sdiff_of_subset h₁, c₁]
    omega

end Helpers

section PerDistance

variable {F : Type*} [Field F] [DecidableEq F]

/-- The projective kinematic point determines the segment. -/
theorem kinPointP_injOn (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    {s t : (F × F) × (F × F)} (hs : planarNormSq (s.2 - s.1) = planarNormSq u₀)
    (ht : planarNormSq (t.2 - t.1) = planarNormSq u₀)
    (h : kinPointP h2 hr s = kinPointP h2 hr t) : s = t := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  rw [Units.smul_def] at ha
  exact eq_of_smul_kinPoint_eq h2 hr hs ht ha

/-- The projective kinematic plane determines the segment. -/
theorem kinPlaneP_injOn (h2 : (2 : F) ≠ 0) {u₀ : F × F} (hr : planarNormSq u₀ ≠ 0)
    {s t : (F × F) × (F × F)} (hs : planarNormSq (s.2 - s.1) = planarNormSq u₀)
    (ht : planarNormSq (t.2 - t.1) = planarNormSq u₀)
    (h : kinPlaneP h2 hr s = kinPlaneP h2 hr t) : s = t := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).mp h
  rw [Units.smul_def] at ha
  exact eq_of_smul_kinPlane_eq h2 hr hs ht ha

/-- **One distance class.** Fix `u₀` with `planarNormSq u₀ ≠ 0`, a set `A` with at most `k`
points on any line or circle, and a set `S` of segments of `A` of quadratic length
`planarNormSq u₀`, with `|S| ≤ 3 (p ^ 2 - 1)` in characteristic `p > 0`. The number of pairs of
segments whose kinematic point and plane are orthogonal is at most
`C (|S| √|S| + (k + 1) |S|)`, by Rudnev's point–plane bound. -/
theorem card_kinOrth_le : ∃ C : ℝ, 0 < C ∧
    ∀ (F : Type u) [Field F] [DecidableEq F], (2 : F) ≠ 0 → ∀ u₀ : F × F,
      planarNormSq u₀ ≠ 0 → ∀ (A : Finset (F × F)) (k : ℕ),
      (∀ C ⊆ A, OnLineOrCircle C → C.card ≤ k) →
      ∀ S : Finset ((F × F) × (F × F)),
      (∀ s ∈ S, s.1 ∈ A ∧ s.2 ∈ A ∧ planarNormSq (s.2 - s.1) = planarNormSq u₀) →
      (ringChar F ≠ 0 → S.card ≤ 3 * (ringChar F ^ 2 - 1)) →
      (((S ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card : ℝ) ≤
        C * (S.card * Real.sqrt S.card + (k + 1) * S.card) := by
  obtain ⟨CR, hCR, hR⟩ := Projectivization.rudnev_point_plane_incidence_orthogonal.{u}
  refine ⟨3 * CR, by positivity, ?_⟩
  intro F _ _ h2 u₀ hr A k hk S hS hsize
  classical
  set p := ringChar F with hp
  have : CharP F p := ringChar.charP F
  set m : ℕ := if p = 0 then S.card else p ^ 2 - 1 with hm
  have hSm : S.card ≤ 3 * m := by
    by_cases hp0 : p = 0
    · simp only [hm, hp0, ite_true]; omega
    · simp only [hm, hp0, ite_false]; exact hsize hp0
  have hmp : p ≠ 0 → m < p ^ 2 := fun hp0 ↦ by
    simp only [hm, hp0, ite_false]
    have : 0 < p ^ 2 := by positivity
    omega
  set f : ((F × F) × (F × F)) × ((F × F) × (F × F)) → ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) :=
    fun x ↦ (kinPointP h2 hr x.1, kinPlaneP h2 hr x.2) with hf
  have hlen : ∀ s ∈ S, planarNormSq (s.2 - s.1) = planarNormSq u₀ := fun s hs ↦ (hS s hs).2.2
  have hpiece : ∀ T ⊆ S, T.card ≤ m →
      (((T ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card : ℝ) ≤
        CR * (S.card * Real.sqrt S.card + (k + 1) * S.card) := by
    intro T hT hTm
    set P := T.image (kinPointP h2 hr) with hP
    set Q := S.image (kinPlaneP h2 hr) with hQ
    have hPc : P.card = T.card := card_image_of_injOn fun s hs t ht h ↦
      kinPointP_injOn h2 hr (hlen s (hT hs)) (hlen t (hT ht)) h
    have hQc : Q.card = S.card := card_image_of_injOn fun s hs t ht h ↦
      kinPlaneP_injOn h2 hr (hlen s hs) (hlen t ht) h
    have hle : ((T ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card ≤
        ((P ×ˢ Q).filter fun y ↦ y.1.orthogonal y.2).card := by
      refine card_le_card_of_injOn f (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      · obtain ⟨hx, hdot⟩ := mem_filter.mp hx
        obtain ⟨hx1, hx2⟩ := mem_product.mp hx
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hx1, mem_image_of_mem _ hx2⟩,
          hdot⟩
      · obtain ⟨hx1, hx2⟩ := mem_product.mp (mem_filter.mp hx).1
        obtain ⟨hy1, hy2⟩ := mem_product.mp (mem_filter.mp hy).1
        have h1 := congrArg Prod.fst hxy
        have h2' := congrArg Prod.snd hxy
        exact Prod.ext (kinPointP_injOn h2 hr (hlen _ (hT hx1)) (hlen _ (hT hy1)) h1)
          (kinPlaneP_injOn h2 hr (hlen _ hx2) (hlen _ hy2) h2')
    have hPQ : P.card ≤ Q.card := by rw [hPc, hQc]; exact card_le_card hT
    have hPp : p ≠ 0 → P.card < p ^ 2 := fun hp0 ↦ by rw [hPc]; exact hTm.trans_lt (hmp hp0)
    have hcol : ∀ L : Finset (ℙ F (Fin 4 → F)), L ⊆ P →
        Projectivization.IsCollinear (L : Set (ℙ F (Fin 4 → F))) → L.card ≤ k + 1 := by
      intro L hL hLc
      refine card_le_of_isCollinear_kinPointP h2 hr hk (S := T)
        (fun s hs ↦ hS s (hT hs)) (fun x hx ↦ ?_) hLc
      exact mem_image.mp (hL hx)
    have hrud := hR F p P Q (k + 1) hPQ hPp hcol
    have hsqrt : Real.sqrt P.card ≤ Real.sqrt S.card := by
      rw [hPc]; exact Real.sqrt_le_sqrt (by exact_mod_cast card_le_card hT)
    calc (((T ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card : ℝ)
        ≤ ((P ×ˢ Q).filter fun y ↦ y.1.orthogonal y.2).card := by exact_mod_cast hle
      _ ≤ CR * ((Q.card : ℝ) * Real.sqrt P.card + ((k + 1 : ℕ) : ℝ) * Q.card) := hrud
      _ ≤ CR * (S.card * Real.sqrt S.card + (k + 1) * S.card) := by
        rw [hQc]; push_cast
        gcongr
  obtain ⟨S₁, S₂, S₃, hU, h₁, h₂, h₃, c₁, c₂, c₃⟩ := exists_three_subsets S hSm
  have hsub : ((S ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0) ⊆
      ((S₁ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0) ∪
        ((S₂ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0) ∪
        ((S₃ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0) := by
    intro x hx
    obtain ⟨hx, hdot⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hx
    rcases mem_union.mp (hU hx1) with h | h
    · rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hdot⟩))
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hdot⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨h, hx2⟩, hdot⟩)
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have e₁ := hpiece S₁ h₁ c₁
  have e₂ := hpiece S₂ h₂ c₂
  have e₃ := hpiece S₃ h₃ c₃
  have hcard' : (((S ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card : ℝ) ≤
      ((S₁ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card +
        ((S₂ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card +
        ((S₃ ×ˢ S).filter fun x ↦ kinPoint u₀ x.1 ⬝ᵥ kinPlane u₀ x.2 = 0).card := by
    exact_mod_cast hcard
  linarith

end PerDistance

section Decomposition

variable {F : Type*} [Field F] [DecidableEq F]

/-- The nonzero quadratic distances that occur between points of `A`. -/
def distValues (A : Finset (F × F)) : Finset F :=
  ((A ×ˢ A).image fun s ↦ planarNormSq (s.1 - s.2)).filter (· ≠ 0)

open Classical in
/-- A vector of quadratic length `r`, when there is one. -/
noncomputable def distRep (r : F) : F × F :=
  if h : ∃ u : F × F, planarNormSq u = r then h.choose else 0

/-- `distRep r` has quadratic length `r` for every occurring distance `r`. -/
theorem planarNormSq_distRep {A : Finset (F × F)} {r : F} (hr : r ∈ distValues A) :
    planarNormSq (distRep r) = r := by
  have hex : ∃ u : F × F, planarNormSq u = r := by
    obtain ⟨s, -, hs⟩ := mem_image.mp (mem_filter.mp hr).1
    exact ⟨_, hs⟩
  unfold distRep
  split_ifs
  exact hex.choose_spec

/-- Occurring distances are nonzero. -/
theorem ne_zero_of_mem_distValues {A : Finset (F × F)} {r : F} (hr : r ∈ distValues A) :
    r ≠ 0 :=
  (mem_filter.mp hr).2

/-- A nonzero distance between two points of `A` occurs. -/
theorem mem_distValues {A : Finset (F × F)} {x y : F × F} (hx : x ∈ A) (hy : y ∈ A)
    (h : planarNormSq (x - y) ≠ 0) : planarNormSq (x - y) ∈ distValues A :=
  mem_filter.mpr ⟨mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, h⟩

omit [DecidableEq F] in
/-- A reflection preserves quadratic lengths. -/
theorem planarNormSq_eq_of_reflection {a b c d : F × F} (hab : planarNormSq (a - b) ≠ 0)
    (h₁ : (b.1 - a.1) * ((d.2 - b.2) - (c.2 - a.2)) - (b.2 - a.2) * ((d.1 - b.1) - (c.1 - a.1)) = 0)
    (h₂ : planarDot (b - a) ((c - a) + (d - b)) = 0) :
    planarNormSq (d - b) = planarNormSq (c - a) := by
  rw [planarNormSq_def] at hab
  rw [planarDot_def] at h₂
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hab h₂
  have key : ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
      (((d.1 - b.1) ^ 2 + (d.2 - b.2) ^ 2) - ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2)) = 0 := by
    linear_combination
      ((b.1 - a.1) * ((d.1 - b.1) - (c.1 - a.1)) + (b.2 - a.2) * ((d.2 - b.2) - (c.2 - a.2))) *
        h₂ +
      ((b.1 - a.1) * ((d.2 - b.2) + (c.2 - a.2)) - (b.2 - a.2) * ((d.1 - b.1) + (c.1 - a.1))) *
        h₁
  have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hab)
  simpa only [planarNormSq_def, Prod.fst_sub, Prod.snd_sub] using this

/-- The quadruples counted by `bisectorEnergy`. -/
private abbrev energyQuads (A : Finset (F × F)) :
    Finset (((F × F) × (F × F)) × ((F × F) × (F × F))) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
    planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧ planarNormSq (q.2.1 - q.2.2) ≠ 0 ∧
      perpendicularBisector q.1.1 q.1.2 = perpendicularBisector q.2.1 q.2.2

/-- **Bisector energy as kinematic incidences.** If every line and circle holds at most `k`
points of `A`, then `bisectorEnergy A` is at most `k |A| ^ 2` (quadruples with an isotropic
segment `a c`) plus, for each nonzero distance `r`, the number of orthogonal kinematic pairs of
segments of length `r`. -/
theorem bisectorEnergy_le_sum_kinOrth (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) {k : ℕ}
    (hk : ∀ C ⊆ A, OnLineOrCircle C → C.card ≤ k) :
    bisectorEnergy A ≤ k * A.card ^ 2 + ∑ r ∈ distValues A,
      ((planarDistPairs r A A ×ˢ planarDistPairs r A A).filter fun x ↦
        kinPoint (distRep r) x.1 ⬝ᵥ kinPlane (distRep r) x.2 = 0).card := by
  have hQ : bisectorEnergy A = (energyQuads A).card := bisectorEnergy_def A
  have hmem : ∀ q ∈ energyQuads A, (q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2.1 ∈ A ∧ q.2.2 ∈ A) ∧
      planarNormSq (q.1.1 - q.1.2) ≠ 0 ∧
      (q.1.2.1 - q.1.1.1) * ((q.2.2.2 - q.1.2.2) - (q.2.1.2 - q.1.1.2)) -
          (q.1.2.2 - q.1.1.2) * ((q.2.2.1 - q.1.2.1) - (q.2.1.1 - q.1.1.1)) = 0 ∧
      planarDot (q.1.2 - q.1.1) ((q.2.1 - q.1.1) + (q.2.2 - q.1.2)) = 0 := by
    intro q hq
    obtain ⟨hq, hab, hcd, hbis⟩ := mem_filter.mp hq
    obtain ⟨⟨ha, hb⟩, hc, hd⟩ := by simpa only [mem_product] using hq
    exact ⟨⟨ha, hb, hc, hd⟩, hab, reflection_of_perpendicularBisector_eq h2 hab hcd hbis⟩
  rw [hQ, ← card_filter_add_card_filter_not
    (fun q : ((F × F) × (F × F)) × ((F × F) × (F × F)) ↦ planarNormSq (q.2.1 - q.1.1) = 0)]
  refine Nat.add_le_add ?_ ?_
  · -- isotropic segments `a c`: `(a, b)` and `c` determine the quadruple
    rw [card_eq_sum_card_fiberwise (f := fun q ↦ q.1) (t := A ×ˢ A) fun q hq ↦ by
      obtain ⟨⟨ha, hb, -, -⟩, -⟩ := hmem q (mem_filter.mp hq).1
      exact mem_product.mpr ⟨ha, hb⟩]
    calc ∑ x ∈ A ×ˢ A, ((((energyQuads A).filter fun q ↦
          planarNormSq (q.2.1 - q.1.1) = 0).filter fun q ↦ q.1 = x).card)
        ≤ ∑ _x ∈ A ×ˢ A, k := sum_le_sum fun x _ ↦ by
          refine (card_le_card_of_injOn (fun q ↦ q.2.1)
            (t := A.filter fun c ↦ planarNormSq (c - x.1) = 0) (fun q hq ↦ ?_)
            (fun q hq q' hq' h ↦ ?_)).trans (hk _ (filter_subset _ _) (Or.inr ⟨x.1, 0, fun c hc ↦
              (mem_filter.mp hc).2⟩))
          · obtain ⟨hq1, hx⟩ := mem_filter.mp hq
            obtain ⟨hq2, h0⟩ := mem_filter.mp hq1
            subst hx
            exact mem_filter.mpr ⟨(hmem q hq2).1.2.2.1, h0⟩
          · obtain ⟨hq, hx⟩ := mem_filter.mp hq
            obtain ⟨hq', hx'⟩ := mem_filter.mp hq'
            obtain ⟨-, hab, h₁, h₂⟩ := hmem q (mem_filter.mp hq).1
            obtain ⟨-, -, h₁', h₂'⟩ := hmem q' (mem_filter.mp hq').1
            have h1 : q.1 = q'.1 := hx.trans hx'.symm
            have hc : q.2.1 = q'.2.1 := h
            rw [← h1, ← hc] at h₁' h₂'
            exact Prod.ext h1 (Prod.ext hc (eq_of_reflection hab h₁ h₂ h₁' h₂'))
      _ = k * A.card ^ 2 := by rw [sum_const, card_product, smul_eq_mul, sq, mul_comm]
  · -- non-isotropic segments: fibre over the distance `r = |a - c|²`
    rw [card_eq_sum_card_fiberwise (f := fun q ↦ planarNormSq (q.1.1 - q.2.1))
      (t := distValues A) fun q hq ↦ by
        obtain ⟨hq, h0⟩ := mem_filter.mp hq
        obtain ⟨⟨ha, -, hc, -⟩, -⟩ := hmem q hq
        refine mem_distValues ha hc ?_
        rwa [planarNormSq_sub_comm]]
    refine sum_le_sum fun r hr ↦ ?_
    have hrep := planarNormSq_distRep hr
    refine card_le_card_of_injOn (fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2))) (fun q hq ↦ ?_)
      (fun q _ q' _ h ↦ ?_)
    · obtain ⟨hq, hr'⟩ := mem_filter.mp hq
      obtain ⟨hq, -⟩ := mem_filter.mp hq
      obtain ⟨⟨ha, hb, hc, hd⟩, hab, h₁, h₂⟩ := hmem q hq
      have hlen := planarNormSq_eq_of_reflection hab h₁ h₂
      have hca : planarNormSq (q.2.1 - q.1.1) = planarNormSq (distRep r) := by
        rw [hrep, ← hr', planarNormSq_sub_comm]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [planarDistPairs_def]
        exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hc⟩, hr'⟩
      · rw [planarDistPairs_def]
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hb, hd⟩, ?_⟩
        rw [planarNormSq_sub_comm, hlen, planarNormSq_sub_comm]
        exact hr'
      · rw [kinPoint_dotProduct_kinPlane]
        exact kin_incidence hca h₁ h₂
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2'⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2' h4)

end Decomposition

section DistanceSums

variable {F : Type*} [Field F] [DecidableEq F]

/-- The distance classes of `A` partition its non-isotropic ordered pairs. -/
theorem sum_card_planarDistPairs_le (A : Finset (F × F)) :
    ∑ r ∈ distValues A, (planarDistPairs r A A).card ≤ A.card ^ 2 := by
  set s := (A ×ˢ A).filter fun x ↦ planarNormSq (x.1 - x.2) ≠ 0 with hs
  have hfib := card_eq_sum_card_fiberwise (f := fun x ↦ planarNormSq (x.1 - x.2)) (s := s)
    (t := distValues A) fun x hx ↦ by
      obtain ⟨hx, h0⟩ := mem_filter.mp hx
      obtain ⟨h1, h2⟩ := mem_product.mp hx
      exact mem_distValues h1 h2 h0
  have hcongr : ∀ r ∈ distValues A, (s.filter fun x ↦ planarNormSq (x.1 - x.2) = r) =
      planarDistPairs r A A := fun r hr ↦ by
    rw [planarDistPairs_def, hs, filter_filter]
    refine filter_congr fun x _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [h]; exact ne_zero_of_mem_distValues hr
  rw [← sum_congr rfl fun r hr ↦ congrArg card (hcongr r hr), ← hfib, sq, ← card_product]
  exact card_le_card (filter_subset _ _)

/-- **Second moment of the distance classes.** `∑_r |S_r| ^ 2 ≤ |A| (T + |A| ^ 2)`, where `T`
counts non-isotropic isosceles triples: pin the common vertex and apply Cauchy–Schwarz. -/
theorem sum_card_planarDistPairs_sq_le (h2 : (2 : F) ≠ 0) (A : Finset (F × F)) :
    ∑ r ∈ distValues A, (planarDistPairs r A A).card ^ 2 ≤
      A.card * (isoscelesTriples A A + A.card ^ 2) := by
  set nb : F → F × F → Finset (F × F) := fun r a ↦ A.filter fun c ↦ planarNormSq (a - c) = r
    with hnb
  set W : F × F → Finset ((F × F) × (F × F)) := fun a ↦ (A ×ˢ A).filter fun y ↦
    planarNormSq (a - y.1) = planarNormSq (a - y.2) ∧ planarNormSq (a - y.1) ≠ 0 with hW
  set X : F × F → Finset ((F × F) × (F × F)) := fun a ↦ (A ×ˢ A).filter fun y ↦
    planarNormSq (a - y.1) = planarNormSq (a - y.2) ∧ planarNormSq (y.1 - y.2) ≠ 0 with hX
  have hS : ∀ r, (planarDistPairs r A A).card = ∑ a ∈ A, (nb r a).card := fun r ↦ by
    rw [planarDistPairs_def, card_filter, sum_product]
    exact sum_congr rfl fun a _ ↦ (card_filter _ _).symm
  have hT : isoscelesTriples A A = ∑ a ∈ A, (X a).card := by
    rw [isoscelesTriples_def, card_filter, sum_product]
    exact sum_congr rfl fun a _ ↦ (card_filter _ _).symm
  have hWsum : ∀ a ∈ A, ∑ r ∈ distValues A, (nb r a).card ^ 2 = (W a).card := fun a ha ↦ by
    rw [card_eq_sum_card_fiberwise (f := fun y ↦ planarNormSq (a - y.1)) (t := distValues A)
      fun y hy ↦ by
        obtain ⟨hy, -, h0⟩ := mem_filter.mp hy
        exact mem_distValues ha (mem_product.mp hy).1 h0]
    refine sum_congr rfl fun r hr ↦ ?_
    rw [sq, ← card_product]
    congr 1
    ext y
    simp only [hnb, hW, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨h1, hr1⟩, h2, hr2⟩
      exact ⟨⟨⟨h1, h2⟩, hr1.trans hr2.symm, by rw [hr1]; exact ne_zero_of_mem_distValues hr⟩,
        hr1⟩
    · rintro ⟨⟨⟨h1, h2⟩, he, -⟩, hr'⟩
      exact ⟨⟨h1, hr'⟩, h2, he.symm.trans hr'⟩
  have hWX : ∀ a ∈ A, (W a).card ≤ A.card + (X a).card := fun a ha ↦ by
    refine (card_le_card (s := W a) (t := A.image (fun c ↦ (c, c)) ∪ X a) ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    intro y hy
    obtain ⟨hy, he, h0⟩ := mem_filter.mp hy
    obtain ⟨h1, -⟩ := mem_product.mp hy
    by_cases hb : planarNormSq (y.1 - y.2) = 0
    · have hxy : a - y.1 = a - y.2 := by
        refine eq_of_planarNormSq_sub_eq_zero h2 h0 he.symm ?_
        rw [show (a - y.1) - (a - y.2) = y.2 - y.1 by abel, planarNormSq_sub_comm]
        exact hb
      have hy12 : y.1 = y.2 := sub_right_injective hxy
      exact mem_union_left _ (mem_image.mpr ⟨y.1, h1, Prod.ext rfl hy12⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, he, hb⟩)
  calc ∑ r ∈ distValues A, (planarDistPairs r A A).card ^ 2
      = ∑ r ∈ distValues A, (∑ a ∈ A, (nb r a).card) ^ 2 := sum_congr rfl fun r _ ↦ by rw [hS]
    _ ≤ ∑ r ∈ distValues A, A.card * ∑ a ∈ A, (nb r a).card ^ 2 :=
        sum_le_sum fun r _ ↦ sq_sum_le_card_mul_sum_sq
    _ = A.card * ∑ a ∈ A, ∑ r ∈ distValues A, (nb r a).card ^ 2 := by
        rw [← mul_sum, sum_comm]
    _ = A.card * ∑ a ∈ A, (W a).card := by rw [sum_congr rfl hWsum]
    _ ≤ A.card * ∑ a ∈ A, (A.card + (X a).card) := by gcongr with a ha; exact hWX a ha
    _ = A.card * (isoscelesTriples A A + A.card ^ 2) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ← hT]; ring

end DistanceSums

section Energy

/-- **Proposition 12 over arbitrary fields** (Murphy–Petridis–Pham–Rudnev–Stevens). There is an
absolute constant `C ≥ 1` such that, for `(2 : F) ≠ 0`, `|A| ^ (3 / 2) ≤ p ^ 2` in characteristic
`p > 0`, and at most `k` points of `A` on any line or circle,
`bisectorEnergy A ≤ C ((k + 1) |A| ^ 2 + |A| √|A| √(T + |A| ^ 2))`, where `T` counts the
non-isotropic isosceles triples of `A`. -/
theorem bisectorEnergy_le_of_rich : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (F : Type u) [Field F] [DecidableEq F], (2 : F) ≠ 0 →
      ∀ (A : Finset (F × F)) (k : ℕ),
      (ringChar F ≠ 0 → (A.card : ℝ) * Real.sqrt A.card ≤ (ringChar F : ℝ) ^ 2) →
      (∀ C ⊆ A, OnLineOrCircle C → C.card ≤ k) →
      (bisectorEnergy A : ℝ) ≤ C * ((k + 1) * (A.card : ℝ) ^ 2 +
        A.card * Real.sqrt A.card * Real.sqrt (isoscelesTriples A A + (A.card : ℝ) ^ 2)) := by
  obtain ⟨C₀, hC₀, hE⟩ := card_kinOrth_le.{u}
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro F _ _ h2 A k hchar hk
  set n : ℝ := (A.card : ℝ) with hn
  set T : ℝ := (isoscelesTriples A A : ℝ) with hT
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have hSmem : ∀ r ∈ distValues A, ∀ s ∈ planarDistPairs r A A,
      s.1 ∈ A ∧ s.2 ∈ A ∧ planarNormSq (s.2 - s.1) = planarNormSq (distRep r) := by
    intro r hr s hs
    rw [planarDistPairs_def] at hs
    obtain ⟨hs, he⟩ := mem_filter.mp hs
    obtain ⟨h1, h2'⟩ := mem_product.mp hs
    exact ⟨h1, h2', by rw [planarNormSq_distRep hr, planarNormSq_sub_comm, he]⟩
  have hsize : ∀ r ∈ distValues A, ringChar F ≠ 0 →
      (planarDistPairs r A A).card ≤ 3 * (ringChar F ^ 2 - 1) := by
    intro r hr hp0
    have herd := planarDistCount_self_le_two_mul_rpow (ringChar_ne_two_of_two_ne_zero h2)
      (ne_zero_of_mem_distValues hr) A
    have hrpow : (A.card : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hn0 (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hreal : ((planarDistPairs r A A).card : ℝ) ≤ 2 * (ringChar F : ℝ) ^ 2 := by
      have := hchar hp0
      change (planarDistCount r A A : ℝ) ≤ _
      rw [hrpow] at herd
      linarith
    have hnat : (planarDistPairs r A A).card ≤ 2 * ringChar F ^ 2 := by exact_mod_cast hreal
    have hp2 : 2 ≤ ringChar F := by
      have := CharP.ringChar_ne_one (R := F)
      omega
    have hq : 4 ≤ ringChar F ^ 2 := by nlinarith
    omega
  have hper : ∀ r ∈ distValues A,
      ((((planarDistPairs r A A ×ˢ planarDistPairs r A A).filter fun x ↦
        kinPoint (distRep r) x.1 ⬝ᵥ kinPlane (distRep r) x.2 = 0).card : ℕ) : ℝ) ≤
        C₀ * ((planarDistPairs r A A).card * Real.sqrt (planarDistPairs r A A).card +
          (k + 1) * (planarDistPairs r A A).card) := fun r hr ↦ by
    have hrep : planarNormSq (distRep r) ≠ 0 := by
      rw [planarNormSq_distRep hr]; exact ne_zero_of_mem_distValues hr
    exact hE F h2 (distRep r) hrep A k hk (planarDistPairs r A A) (hSmem r hr) (hsize r hr)
  have hsplit := bisectorEnergy_le_sum_kinOrth h2 A hk
  have hsum1 : ∑ r ∈ distValues A, ((planarDistPairs r A A).card : ℝ) ≤ n ^ 2 := by
    rw [hn]; exact_mod_cast sum_card_planarDistPairs_le A
  have hsum2 : ∑ r ∈ distValues A, ((planarDistPairs r A A).card : ℝ) ^ 2 ≤ n * (T + n ^ 2) := by
    rw [hn, hT]; exact_mod_cast sum_card_planarDistPairs_sq_le h2 A
  have hcs : ∑ r ∈ distValues A,
      ((planarDistPairs r A A).card : ℝ) * Real.sqrt (planarDistPairs r A A).card ≤
      n * Real.sqrt n * Real.sqrt (T + n ^ 2) := by
    calc ∑ r ∈ distValues A,
          ((planarDistPairs r A A).card : ℝ) * Real.sqrt (planarDistPairs r A A).card
        = ∑ r ∈ distValues A,
          Real.sqrt (planarDistPairs r A A).card * (planarDistPairs r A A).card :=
          sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ Real.sqrt (∑ r ∈ distValues A, Real.sqrt ((planarDistPairs r A A).card : ℝ) ^ 2) *
            Real.sqrt (∑ r ∈ distValues A, ((planarDistPairs r A A).card : ℝ) ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = Real.sqrt (∑ r ∈ distValues A, ((planarDistPairs r A A).card : ℝ)) *
            Real.sqrt (∑ r ∈ distValues A, ((planarDistPairs r A A).card : ℝ) ^ 2) := by
          congr 2
          exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
      _ ≤ Real.sqrt (n ^ 2) * Real.sqrt (n * (T + n ^ 2)) :=
          mul_le_mul (Real.sqrt_le_sqrt hsum1) (Real.sqrt_le_sqrt hsum2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = n * Real.sqrt n * Real.sqrt (T + n ^ 2) := by
          rw [Real.sqrt_sq hn0, Real.sqrt_mul hn0, mul_assoc]
  have hB : (bisectorEnergy A : ℝ) ≤ k * n ^ 2 + ∑ r ∈ distValues A,
      ((((planarDistPairs r A A ×ˢ planarDistPairs r A A).filter fun x ↦
        kinPoint (distRep r) x.1 ⬝ᵥ kinPlane (distRep r) x.2 = 0).card : ℕ) : ℝ) := by
    rw [hn]; exact_mod_cast hsplit
  have hB2 : (bisectorEnergy A : ℝ) ≤ k * n ^ 2 +
      C₀ * (n * Real.sqrt n * Real.sqrt (T + n ^ 2) + (k + 1) * n ^ 2) := by
    refine hB.trans (add_le_add le_rfl ((sum_le_sum hper).trans ?_))
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (add_le_add hcs
      (mul_le_mul_of_nonneg_left hsum1 (by positivity))) hC₀.le
  have hsq : 0 ≤ n * Real.sqrt n * Real.sqrt (T + n ^ 2) := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith [mul_nonneg hk0 (sq_nonneg n), sq_nonneg n]

end Energy

section SevenThirds

/-- **The `7 / 3` isosceles bound over fields with `(2 : F) ≠ 0`** (Murphy–Petridis–Pham–Rudnev–
Stevens, Theorem 4). Prune lines and circles with more than `⌊|E| ^ (2 / 3)⌋` points, bound the
bisector energy of what is left by `bisectorEnergy_le_of_rich`, and combine with the
Cauchy–Schwarz step `isoscelesTriples_sq_le_bisectorEnergy_mul`. -/
theorem exists_isoscelesTriples_le_rpow_seven_thirds : ∃ K : ℝ, 4 ≤ K ∧
    ∀ (F : Type u) [Field F] [DecidableEq F], (2 : F) ≠ 0 → ∀ E : Finset (F × F),
      (ringChar F ≠ 0 → (E.card : ℝ) ≤ (ringChar F : ℝ) ^ (4 / 3 : ℝ)) →
        (isoscelesTriples E E : ℝ) ≤ K * (E.card : ℝ) ^ (7 / 3 : ℝ) := by
  obtain ⟨C, hC1, hP12⟩ := bisectorEnergy_le_of_rich.{u}
  set K₁ : ℝ := (100 * (2 * C) ^ 2) ^ (1 / 3 : ℝ) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ + 26, by linarith, ?_⟩
  intro F _ _ h2 E hchar
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · rw [card_eq_zero.mp h0, isoscelesTriples_empty_left]
    push_cast
    positivity
  set n : ℝ := (E.card : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast hpos
  have hn0 : 0 ≤ n := by linarith
  set x : ℝ := n ^ (2 / 3 : ℝ) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by norm_num)
  set k : ℕ := ⌊x⌋₊ with hk
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hx1)
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hx2k : x < 2 * k := by
    have := Nat.lt_floor_add_one x
    rw [← hk] at this
    linarith
  have hx3 : x ^ 3 = n ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  have hk3 : (k : ℝ) ^ 3 ≤ n ^ 2 := by
    rw [← hx3]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkx 3
  obtain ⟨A', hA', hrich, hprune⟩ := exists_subset_isoscelesTriples_mul_le h2 k E
  set n' : ℝ := (A'.card : ℝ) with hn'
  set T' : ℝ := (isoscelesTriples A' A' : ℝ) with hT'
  have hn'0 : 0 ≤ n' := Nat.cast_nonneg _
  have hT'0 : 0 ≤ T' := Nat.cast_nonneg _
  have hn'n : n' ≤ n := by rw [hn', hn]; exact_mod_cast card_le_card hA'
  have hsq32 : ∀ y : ℝ, 0 ≤ y → y * Real.sqrt y = y ^ (3 / 2 : ℝ) := fun y hy ↦ by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hy (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hmono : n' * Real.sqrt n' ≤ n * Real.sqrt n :=
    mul_le_mul hn'n (Real.sqrt_le_sqrt hn'n) (Real.sqrt_nonneg _) hn0
  have hchar' : ringChar F ≠ 0 → n' * Real.sqrt n' ≤ (ringChar F : ℝ) ^ 2 := fun hp ↦ by
    refine hmono.trans ?_
    rw [hsq32 n hn0]
    calc n ^ (3 / 2 : ℝ) ≤ ((ringChar F : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hn0 (hchar hp) (by norm_num)
      _ = (ringChar F : ℝ) ^ 2 := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hB := hP12 F h2 A' k hchar' hrich
  have hA : T' ^ 2 ≤ (bisectorEnergy A' : ℝ) * (3 * n' ^ 2) := by
    have := isoscelesTriples_sq_le_bisectorEnergy_mul h2 A' A'
    have hc : ((A'.card ^ 2 + 2 * A'.card ^ 2 : ℕ) : ℝ) = 3 * n' ^ 2 := by
      rw [hn']; push_cast; ring
    rw [← hc, hT']
    exact_mod_cast this
  have hinner : ((k : ℝ) + 1) * n' ^ 2 +
      n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2) ≤
      2 * (k * n ^ 2 + n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2)) := by
    have e1 : ((k : ℝ) + 1) * n' ^ 2 ≤ 2 * k * n ^ 2 := by
      have : n' ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hn'0 hn'n 2
      nlinarith
    have e2 : Real.sqrt (T' + n' ^ 2) ≤ Real.sqrt (T' + 3 * n ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have : n' ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hn'0 hn'n 2
      nlinarith
    have e3 : n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2) ≤
        n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2) :=
      mul_le_mul hmono e2 (Real.sqrt_nonneg _) (by positivity)
    have e4 : 0 ≤ n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2) := by positivity
    linarith
  have hG : T' ^ 2 ≤ 3 * (2 * C) * n ^ 2 *
      (k * n ^ 2 + n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2)) := by
    have hB0 : (0 : ℝ) ≤ bisectorEnergy A' := Nat.cast_nonneg _
    have hn'n2 : 3 * n' ^ 2 ≤ 3 * n ^ 2 := by
      have : n' ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ hn'0 hn'n 2
      linarith
    calc T' ^ 2 ≤ (bisectorEnergy A' : ℝ) * (3 * n' ^ 2) := hA
      _ ≤ (C * (((k : ℝ) + 1) * n' ^ 2 + n' * Real.sqrt n' * Real.sqrt (T' + n' ^ 2))) *
            (3 * n ^ 2) := mul_le_mul hB hn'n2 (by positivity) (by positivity)
      _ ≤ (C * (2 * (k * n ^ 2 + n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2)))) *
            (3 * n ^ 2) := by gcongr
      _ = 3 * (2 * C) * n ^ 2 *
            (k * n ^ 2 + n * Real.sqrt n * Real.sqrt (T' + 3 * n ^ 2)) := by ring
  have hcube := isosceles_cube_le_of_energy_bound hn1 hT'0 hk3 (by linarith) hG
  have hT'K := le_mul_rpow_seven_thirds_of_cube_le hT'0 hn0 (by positivity) hcube
  -- the pruning cost `13 n ^ 3 / k` is at most `26 n ^ (7 / 3)`
  have hn3 : n ^ 3 = n ^ (7 / 3 : ℝ) * x := by
    rw [hx, ← Real.rpow_add (by linarith), ← Real.rpow_natCast]
    norm_num
  have hpr : (isoscelesTriples E E : ℝ) * k ≤ T' * k + 13 * n ^ 3 := by
    rw [hT', hn]; exact_mod_cast hprune
  have h73 : 0 ≤ n ^ (7 / 3 : ℝ) := by positivity
  have hcost : 13 * n ^ 3 ≤ 26 * n ^ (7 / 3 : ℝ) * k := by
    rw [hn3]; nlinarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hfin : (isoscelesTriples E E : ℝ) ≤ T' + 26 * n ^ (7 / 3 : ℝ) := by
    have : (isoscelesTriples E E : ℝ) * k ≤ (T' + 26 * n ^ (7 / 3 : ℝ)) * k := by nlinarith
    exact le_of_mul_le_mul_right this hkpos
  calc (isoscelesTriples E E : ℝ) ≤ T' + 26 * n ^ (7 / 3 : ℝ) := hfin
    _ ≤ K₁ * n ^ (7 / 3 : ℝ) + 26 * n ^ (7 / 3 : ℝ) := by rw [hK₁]; linarith
    _ = (K₁ + 26) * n ^ (7 / 3 : ℝ) := by ring

end SevenThirds

end PlanarDistance
