module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Singer Perfect Difference Sets

This module constructs Singer's `(q^2 + q + 1, q + 1, 1)`-difference sets in `ZMod (q ^ 2 + q + 1)`
for every prime power `q = p ^ k` via the multiplicative group of `GaloisField p (3 * k)` acting
on the `2`-dimensional `GF(q)`-subspace `H = K + K * g ⊆ GF(q ^ 3)`, together with coprime
numerical-multiplier invariance, pairwise distinctness of off-diagonal differences for `λ = 1`
difference sets, and non-vacuity and sharpness witnesses in `ZMod 7`, `ZMod 13`, and `ZMod 21`.

## Main declarations

- `Finset.exists_isDifferenceSet_singer_prime_pow`, `Finset.exists_isDifferenceSet_singer`:
  existence of Singer `(q ^ 2 + q + 1, q + 1, 1)`-difference sets in `ZMod (q ^ 2 + q + 1)` for
  every prime power `q`.
- `Finset.singerDifferenceSet`, `Finset.singerDifferenceSet_def`,
  `Finset.isDifferenceSet_singerDifferenceSet`, `Finset.card_singerDifferenceSet`: chosen Singer
  difference set `singerDifferenceSet q` and its `(q ^ 2 + q + 1, q + 1, 1)` parameter proofs.
- `Finset.IsDifferenceSet.image_nsmul`, `Finset.isDifferenceSet_singerDifferenceSet_nsmul`,
  `Finset.card_singerDifferenceSet_nsmul`: invariance of difference sets under coprime scalar
  multiplication `t • ·`.
- `Finset.IsDifferenceSet.injOn_sub_of_one`: injectivity of `(a, b) ↦ a - b` on `D.offDiag` for
  any `(v, k, 1)`-difference set.
- `Finset.isDifferenceSet_zero_one_three_zmod_seven`,
  `Finset.isDifferenceSet_zero_one_four_six_zmod_thirteen`,
  `Finset.isDifferenceSet_zmod_twentyone`,
  `Finset.not_isDifferenceSet_image_three_zmod_twentyone`: non-vacuity witnesses for `q = 2, 3, 4`
  and sharpness of the coprimality hypothesis in `ZMod 21`.

## References

* Esther Notik, *Golomb rulers with real marks: the real and integer optima agree up to ten
  marks*, arXiv:2611.22656 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section SingerConstruction

private def singerSubfield (L : Type*) [Field L] [Fintype L] [DecidableEq L] (q : ℕ) :
    Finset L :=
  univ.filter (fun x : L ↦ x ^ q = x)

private lemma mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    {x : L} : x ∈ singerSubfield L q ↔ x ^ q = x := by
  simp [singerSubfield]

private lemma zero_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    (hq : 0 < q) : (0 : L) ∈ singerSubfield L q :=
  mem_singerSubfield.mpr (zero_pow hq.ne')

private lemma one_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ} :
    (1 : L) ∈ singerSubfield L q :=
  mem_singerSubfield.mpr (one_pow _)

private lemma add_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {a b : L}
    (ha : a ∈ singerSubfield L (p ^ k)) (hb : b ∈ singerSubfield L (p ^ k)) :
    a + b ∈ singerSubfield L (p ^ k) := by
  rw [mem_singerSubfield] at ha hb ⊢; rw [add_pow_char_pow, ha, hb]

private lemma mul_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    {a b : L} (ha : a ∈ singerSubfield L q) (hb : b ∈ singerSubfield L q) :
    a * b ∈ singerSubfield L q := by
  rw [mem_singerSubfield] at ha hb ⊢; rw [mul_pow, ha, hb]

private lemma sub_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {a b : L}
    (ha : a ∈ singerSubfield L (p ^ k)) (hb : b ∈ singerSubfield L (p ^ k)) :
    a - b ∈ singerSubfield L (p ^ k) := by
  have hneg : -b ∈ singerSubfield L (p ^ k) := by
    have h0 : (b + -b) ^ (p ^ k) = 0 := by
      rw [add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos k).ne']
    rw [mem_singerSubfield] at hb ⊢
    rw [add_pow_char_pow, hb] at h0
    exact eq_neg_of_add_eq_zero_right h0
  rw [sub_eq_add_neg]; exact add_mem_singerSubfield p k ha hneg

private lemma inv_mem_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    {a : L} (ha : a ∈ singerSubfield L q) : a⁻¹ ∈ singerSubfield L q := by
  rw [mem_singerSubfield] at ha ⊢; rw [inv_pow, ha]

private lemma pow_mem_singerSubfield_iff_dvd {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m) (r : ℕ) :
    ((g ^ r : Lˣ) : L) ∈ singerSubfield L q ↔ m ∣ r := by
  have hq1 : q - 1 ≠ 0 := by omega
  have hrq : r * q = r + r * (q - 1) := by
    calc
      r * q = r * (1 + (q - 1)) := by congr 1; omega
      _ = r + r * (q - 1) := by ring
  rw [mem_singerSubfield, ← Units.val_pow_eq_pow_val, ← pow_mul, hrq, pow_add, ← Units.ext_iff,
    mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, hord, mul_comm (q - 1) m]
  exact mul_dvd_mul_iff_right hq1

private lemma exists_pow_lt_of_orderOf_eq {L : Type*} [Field L] [Fintype L] {q m : ℕ}
    {g : Lˣ} (hord : orderOf g = (q - 1) * m) (hcard : Fintype.card L = (q - 1) * m + 1)
    (u : Lˣ) : ∃ r < (q - 1) * m, g ^ r = u := by
  classical
  have hinj : Set.InjOn (fun r : ℕ ↦ g ^ r) (range ((q - 1) * m) : Set ℕ) :=
    fun r₁ hr₁ r₂ hr₂ h ↦ by
      rw [mem_coe, mem_range, ← hord] at hr₁ hr₂
      exact pow_injOn_Iio_orderOf hr₁ hr₂ h
  have himg_univ : (range ((q - 1) * m)).image (fun r : ℕ ↦ g ^ r) = univ :=
    eq_univ_of_card _ <| by
      rw [card_image_of_injOn hinj, card_range, Fintype.card_units, hcard, Nat.add_sub_cancel]
  rcases mem_image.mp (himg_univ ▸ mem_univ u) with ⟨r, hr, rfl⟩
  exact ⟨r, mem_range.mp hr, rfl⟩

private lemma singerSubfield_erase_zero_eq_image {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) :
    (singerSubfield L q).erase 0 =
      (range (q - 1)).image (fun j : ℕ ↦ ((g ^ (j * m) : Lˣ) : L)) := by
  ext x
  simp only [mem_erase, mem_singerSubfield, mem_image, mem_range]
  constructor
  · rintro ⟨hx0, hxq⟩
    rcases exists_pow_lt_of_orderOf_eq hord hcard (Units.mk0 x hx0) with ⟨r, hr, hru⟩
    have hr_mem : ((g ^ r : Lˣ) : L) ∈ singerSubfield L q := by
      rw [mem_singerSubfield, hru]; exact hxq
    rcases (pow_mem_singerSubfield_iff_dvd hq hord r).mp hr_mem with ⟨j, rfl⟩
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hr)
    refine ⟨j, by nlinarith, ?_⟩; rw [mul_comm j m, hru]; rfl
  · rintro ⟨j, _, rfl⟩
    refine ⟨Units.ne_zero _, ?_⟩
    rw [← mem_singerSubfield, pow_mem_singerSubfield_iff_dvd hq hord]; exact dvd_mul_left m j

private lemma card_singerSubfield_erase_zero {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) :
    #((singerSubfield L q).erase 0) = q - 1 := by
  rw [singerSubfield_erase_zero_eq_image hq hord hcard]
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hord ▸ orderOf_pos g)
  have hinj : Set.InjOn (fun j : ℕ ↦ ((g ^ (j * m) : Lˣ) : L)) (range (q - 1) : Set ℕ) :=
    fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [mem_coe, mem_range] at hj₁ hj₂
      exact Nat.eq_of_mul_eq_mul_right hm_pos (pow_injOn_Iio_orderOf
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₁ hm_pos)
        (hord ▸ Nat.mul_lt_mul_of_pos_right hj₂ hm_pos) (Units.ext h))
  rw [card_image_of_injOn hinj, card_range]

private lemma card_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) :
    #(singerSubfield L q) = q := by
  have h1 := card_erase_add_one (zero_mem_singerSubfield (L := L) (by omega : 0 < q))
  rw [card_singerSubfield_erase_zero hq hord hcard] at h1; omega

private def singerPlane (L : Type*) [Field L] [Fintype L] [DecidableEq L] (q : ℕ) (g : L) :
    Finset L :=
  (singerSubfield L q ×ˢ singerSubfield L q).image (fun p : L × L ↦ p.1 + p.2 * g)

private lemma mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    {g x : L} :
    x ∈ singerPlane L q g ↔
      ∃ a ∈ singerSubfield L q, ∃ b ∈ singerSubfield L q, a + b * g = x := by
  simp only [singerPlane, mem_image, mem_product, Prod.exists]; tauto

private lemma zero_mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    (hq : 0 < q) (g : L) : (0 : L) ∈ singerPlane L q g :=
  mem_singerPlane.mpr ⟨0, zero_mem_singerSubfield hq, 0, zero_mem_singerSubfield hq, by ring⟩

private lemma one_mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q : ℕ}
    (hq : 0 < q) (g : L) : (1 : L) ∈ singerPlane L q g :=
  mem_singerPlane.mpr ⟨1, one_mem_singerSubfield, 0, zero_mem_singerSubfield hq, by ring⟩

private lemma add_mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {g x y : L}
    (hx : x ∈ singerPlane L (p ^ k) g) (hy : y ∈ singerPlane L (p ^ k) g) :
    x + y ∈ singerPlane L (p ^ k) g := by
  rcases mem_singerPlane.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_singerPlane.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  exact mem_singerPlane.mpr ⟨a₁ + a₂, add_mem_singerSubfield p k ha₁ ha₂,
    b₁ + b₂, add_mem_singerSubfield p k hb₁ hb₂, by ring⟩

private lemma sub_mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {g x y : L}
    (hx : x ∈ singerPlane L (p ^ k) g) (hy : y ∈ singerPlane L (p ^ k) g) :
    x - y ∈ singerPlane L (p ^ k) g := by
  rcases mem_singerPlane.mp hx with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_singerPlane.mp hy with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  exact mem_singerPlane.mpr ⟨a₁ - a₂, sub_mem_singerSubfield p k ha₁ ha₂,
    b₁ - b₂, sub_mem_singerSubfield p k hb₁ hb₂, by ring⟩

private lemma mul_mem_singerPlane_of_mem_singerSubfield {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {q : ℕ} {g c x : L} (hc : c ∈ singerSubfield L q)
    (hx : x ∈ singerPlane L q g) : c * x ∈ singerPlane L q g := by
  rcases mem_singerPlane.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact mem_singerPlane.mpr ⟨c * a, mul_mem_singerSubfield hc ha,
    c * b, mul_mem_singerSubfield hc hb, by ring⟩

private lemma mul_mem_singerPlane_iff_of_mem_singerSubfield {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] {q : ℕ} {g c x : L} (hc : c ∈ singerSubfield L q) (hc0 : c ≠ 0) :
    c * x ∈ singerPlane L q g ↔ x ∈ singerPlane L q g :=
  ⟨fun hcx ↦ by
      have h := mul_mem_singerPlane_of_mem_singerSubfield (inv_mem_singerSubfield hc) hcx
      rwa [inv_mul_cancel_left₀ hc0] at h,
    mul_mem_singerPlane_of_mem_singerSubfield hc⟩

private lemma injOn_linearComb_singerSubfield {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {u₀ u₁ : L} (hu₀ : u₀ ≠ 0)
    (hu₁ : ∀ c ∈ singerSubfield L (p ^ k), u₁ ≠ c * u₀) :
    Set.InjOn (fun x : L × L ↦ x.1 * u₀ + x.2 * u₁)
      ↑(singerSubfield L (p ^ k) ×ˢ singerSubfield L (p ^ k)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ * u₀ + b₁ * u₁ = a₂ * u₀ + b₂ * u₁)
  rw [mem_coe, mem_product] at h₁ h₂
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hne
    have hu₁_eq : u₁ = ((a₂ - a₁) * (b₁ - b₂)⁻¹) * u₀ := by
      have hrel : (b₁ - b₂) * u₁ = (a₂ - a₁) * u₀ := by linear_combination heq
      calc
        u₁ = (b₁ - b₂)⁻¹ * ((b₁ - b₂) * u₁) := (inv_mul_cancel_left₀ hsub u₁).symm
        _ = (b₁ - b₂)⁻¹ * ((a₂ - a₁) * u₀) := by rw [hrel]
        _ = ((a₂ - a₁) * (b₁ - b₂)⁻¹) * u₀ := by ring
    exact hu₁ _ (mul_mem_singerSubfield (sub_mem_singerSubfield p k h₂.1 h₁.1)
      (inv_mem_singerSubfield (sub_mem_singerSubfield p k h₁.2 h₂.2))) hu₁_eq
  subst hb
  exact Prod.ext (mul_right_cancel₀ hu₀ (add_right_cancel heq)) rfl

private lemma card_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k) (hm : 1 < m) {g : Lˣ}
    (hord : orderOf g = (p ^ k - 1) * m) (hcard : Fintype.card L = (p ^ k - 1) * m + 1) :
    #(singerPlane L (p ^ k) (g : L)) = (p ^ k) ^ 2 := by
  rw [singerPlane]
  have hg_not_mem : (g : L) ∉ singerSubfield L (p ^ k) := by
    have h := pow_mem_singerSubfield_iff_dvd hq hord 1; rw [pow_one] at h; rw [h]
    exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hm
  have hinj : Set.InjOn (fun x : L × L ↦ x.1 + x.2 * (g : L))
      ↑(singerSubfield L (p ^ k) ×ˢ singerSubfield L (p ^ k)) := by
    convert injOn_linearComb_singerSubfield p k one_ne_zero (u₁ := (g : L)) ?_ using 2 with x
    · ring
    · intro c hc hcg; rw [mul_one] at hcg; exact hg_not_mem (hcg ▸ hc)
  rw [card_image_of_injOn hinj, card_product, card_singerSubfield hq hord hcard, sq]

private lemma mem_singerSubfield_of_forall_mul_mem_singerPlane
    {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard : Fintype.card L = (p ^ k - 1) * m + 1) {x : L}
    (hx : ∀ h ∈ singerPlane L (p ^ k) (g : L), x * h ∈ singerPlane L (p ^ k) (g : L)) :
    x ∈ singerSubfield L (p ^ k) := by
  set H := singerPlane L (p ^ k) (g : L)
  have hq_pos : 0 < p ^ k := by omega
  have hx1 : x ∈ H := by simpa using hx 1 (one_mem_singerPlane hq_pos (g : L))
  rcases mem_singerPlane.mp hx1 with ⟨a, ha, b, hb, hab⟩
  by_cases hb0 : b = 0
  · subst hb0; simpa [← hab] using ha
  · exfalso
    have hg_mul : ∀ h ∈ H, (g : L) * h ∈ H := fun h hh ↦ by
      have hbinv := mul_mem_singerPlane_of_mem_singerSubfield (inv_mem_singerSubfield hb)
        (sub_mem_singerPlane p k (hx h hh) (mul_mem_singerPlane_of_mem_singerSubfield ha hh))
      have heq : b⁻¹ * (x * h - a * h) = (g : L) * h := by
        rw [← hab]
        calc
          b⁻¹ * ((a + b * (g : L)) * h - a * h) = b⁻¹ * (b * ((g : L) * h)) := by ring
          _ = (g : L) * h := inv_mul_cancel_left₀ hb0 _
      rwa [heq] at hbinv
    have hpow : ∀ r : ℕ, ((g ^ r : Lˣ) : L) ∈ H := fun r ↦ by
      induction r with
      | zero => rw [pow_zero, Units.val_one]; exact one_mem_singerPlane hq_pos (g : L)
      | succ r ih => rw [pow_succ', Units.val_mul]; exact hg_mul _ ih
    have hsub_univ : (univ : Finset L) ⊆ H := fun y _ ↦ by
      by_cases hy0 : y = 0
      · subst hy0; exact zero_mem_singerPlane hq_pos (g : L)
      · rcases exists_pow_lt_of_orderOf_eq hord hcard (Units.mk0 y hy0) with ⟨r, _, hru⟩
        have hr := hpow r; rwa [hru] at hr
    have hle : Fintype.card L ≤ #H := by simpa using card_le_card hsub_univ
    rw [card_singerPlane p k hq (by nlinarith) hord hcard, hcard, hm] at hle
    zify [hq.le] at hle; nlinarith

private lemma le_card_filter_mul_mem_singerPlane {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard : Fintype.card L = (p ^ k - 1) * m + 1) (x : L) :
    p ^ k ≤ #((singerPlane L (p ^ k) (g : L)).filter
      (fun h ↦ x * h ∈ singerPlane L (p ^ k) (g : L))) := by
  set H := singerPlane L (p ^ k) (g : L)
  set I := H.filter (fun h ↦ x * h ∈ H)
  let f : L × L → L := fun w ↦ w.1 - x * w.2
  have hfib : ∀ z ∈ (H ×ˢ H).image f, #((H ×ˢ H).filter (fun w ↦ f w = z)) ≤ #I := fun z hz ↦ by
    rcases mem_image.mp hz with ⟨⟨h₁, h₂⟩, hh₁₂, rfl⟩
    rw [mem_product] at hh₁₂
    have hsub_img : (H ×ˢ H).filter (fun w ↦ f w = f (h₁, h₂)) ⊆
        I.image (fun u ↦ (h₁ + x * u, h₂ + u)) := by
      rintro ⟨h₁', h₂'⟩ hw
      simp only [mem_filter, mem_product, f] at hw
      rcases hw with ⟨⟨hh₁', hh₂'⟩, heq⟩
      rw [mem_image]
      refine ⟨h₂' - h₂, ?_, Prod.ext (by linear_combination -heq) (by ring)⟩
      rw [mem_filter]
      refine ⟨sub_mem_singerPlane p k hh₂' hh₁₂.2, ?_⟩
      have hxu : x * (h₂' - h₂) = h₁' - h₁ := by linear_combination -heq
      rw [hxu]; exact sub_mem_singerPlane p k hh₁' hh₁₂.1
    exact (card_le_card hsub_img).trans card_image_le
  have hprod_le : #(H ×ˢ H) ≤ #I * Fintype.card L := by
    calc
      #(H ×ˢ H) ≤ #I * #((H ×ˢ H).image f) := card_le_mul_card_image (H ×ˢ H) #I hfib
      _ ≤ #I * #(univ : Finset L) := Nat.mul_le_mul_left #I (card_le_card (subset_univ _))
      _ = #I * Fintype.card L := by rw [card_univ]
  have hH_card : #H = (p ^ k) ^ 2 := card_singerPlane p k hq (by nlinarith) hord hcard
  have hL_card : Fintype.card L = (p ^ k) ^ 3 := by rw [hcard, hm]; zify [hq.le]; ring
  rw [card_product, hH_card, hL_card] at hprod_le
  have hpos : 0 < (p ^ k) ^ 3 := by positivity
  nlinarith

private lemma card_filter_mul_mem_singerPlane_le {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard : Fintype.card L = (p ^ k - 1) * m + 1) {x : L}
    (hxK : x ∉ singerSubfield L (p ^ k)) :
    #((singerPlane L (p ^ k) (g : L)).filter
      (fun h ↦ x * h ∈ singerPlane L (p ^ k) (g : L))) ≤ p ^ k := by
  set K := singerSubfield L (p ^ k)
  set H := singerPlane L (p ^ k) (g : L)
  set I := H.filter (fun h ↦ x * h ∈ H)
  have hI_ge : p ^ k ≤ #I := le_card_filter_mul_mem_singerPlane p k hq hm hord hcard x
  have h0I : (0 : L) ∈ I := by
    rw [mem_filter, mul_zero]
    exact ⟨zero_mem_singerPlane (by omega) (g : L), zero_mem_singerPlane (by omega) (g : L)⟩
  have hI_erase_pos : 0 < #(I.erase 0) := by have h1 := card_erase_add_one h0I; omega
  rcases card_pos.mp hI_erase_pos with ⟨u₀, hu₀⟩
  rw [mem_erase, mem_filter] at hu₀
  rcases hu₀ with ⟨hu₀0, hu₀H, hxu₀H⟩
  by_contra! hgt
  have hK_img_card : #(K.image (· * u₀)) = p ^ k := by
    rw [card_image_of_injective K (mul_left_injective₀ hu₀0), card_singerSubfield hq hord hcard]
  have hnot_sub : ¬ I ⊆ K.image (· * u₀) := fun hsub ↦ by have hle := card_le_card hsub; omega
  rcases not_subset.mp hnot_sub with ⟨u₁, hu₁I, hu₁_not⟩
  rw [mem_filter] at hu₁I
  have hu₁_ne : ∀ c ∈ K, u₁ ≠ c * u₀ := fun c hc heq ↦ hu₁_not (mem_image.mpr ⟨c, hc, heq.symm⟩)
  have hinj := injOn_linearComb_singerSubfield p k hu₀0 hu₁_ne
  have himg_sub : (K ×ˢ K).image (fun w : L × L ↦ w.1 * u₀ + w.2 * u₁) ⊆ I := by
    rintro y hy
    rcases mem_image.mp hy with ⟨⟨a, b⟩, hab, rfl⟩
    rw [mem_product] at hab; rw [mem_filter]
    refine ⟨add_mem_singerPlane p k
      (mul_mem_singerPlane_of_mem_singerSubfield hab.1 hu₀H)
      (mul_mem_singerPlane_of_mem_singerSubfield hab.2 hu₁I.1), ?_⟩
    have hxy : x * (a * u₀ + b * u₁) = a * (x * u₀) + b * (x * u₁) := by ring
    rw [hxy]
    exact add_mem_singerPlane p k
      (mul_mem_singerPlane_of_mem_singerSubfield hab.1 hxu₀H)
      (mul_mem_singerPlane_of_mem_singerSubfield hab.2 hu₁I.2)
  have hI_card_ge : (p ^ k) ^ 2 ≤ #I := by
    calc
      (p ^ k) ^ 2 = #(K ×ˢ K) := by rw [card_product, card_singerSubfield hq hord hcard, sq]
      _ = #((K ×ˢ K).image (fun w : L × L ↦ w.1 * u₀ + w.2 * u₁)) :=
        (card_image_of_injOn hinj).symm
      _ ≤ #I := card_le_card himg_sub
  have hH_card : #H = (p ^ k) ^ 2 := card_singerPlane p k hq (by nlinarith) hord hcard
  have hIH : I = H := eq_of_subset_of_card_le (filter_subset _ H) (hH_card ▸ hI_card_ge)
  have hall : ∀ h ∈ H, x * h ∈ H := fun h hh ↦ by
    rw [← hIH, mem_filter] at hh; exact hh.2
  exact hxK (mem_singerSubfield_of_forall_mul_mem_singerPlane p k hq hm hord hcard hall)

private def singerOrbitMap {L : Type*} [Field L] (m : ℕ) (g : Lˣ) (w : L × ZMod m) : L :=
  w.1 * ((g ^ ZMod.val w.2 : Lˣ) : L)

private lemma injOn_singerOrbitMap {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) :
    Set.InjOn (singerOrbitMap m g)
      ↑((singerSubfield L q).erase 0 ×ˢ (univ : Finset (ZMod m))) := by
  rintro ⟨c₁, i₁⟩ h₁ ⟨c₂, i₂⟩ h₂
    (heq : c₁ * ((g ^ i₁.val : Lˣ) : L) = c₂ * ((g ^ i₂.val : Lˣ) : L))
  rw [mem_coe, mem_product, singerSubfield_erase_zero_eq_image hq hord hcard, mem_image] at h₁ h₂
  rcases h₁.1 with ⟨j₁, hj₁, rfl⟩; rcases h₂.1 with ⟨j₂, hj₂, rfl⟩
  rw [mem_range] at hj₁ hj₂
  have hm_pos : 0 < m := NeZero.pos m
  have hi₁ : i₁.val < m := ZMod.val_lt i₁
  have hi₂ : i₂.val < m := ZMod.val_lt i₂
  have hlt : ∀ {j : ℕ} {i : ZMod m}, j < q - 1 → j * m + i.val < orderOf g := fun {j i} hj ↦ by
    rw [hord]; calc
      j * m + i.val < j * m + m := Nat.add_lt_add_left (ZMod.val_lt i) _
      _ = (j + 1) * m := by ring
      _ ≤ (q - 1) * m := Nat.mul_le_mul_right m hj
  have hpow : g ^ (j₁ * m + i₁.val) = g ^ (j₂ * m + i₂.val) := by
    ext; simpa [pow_add, Units.val_mul] using heq
  have hexp : j₁ * m + i₁.val = j₂ * m + i₂.val :=
    pow_injOn_Iio_orderOf (hlt hj₁) (hlt hj₂) hpow
  have hmod : (j₁ * m + i₁.val) % m = (j₂ * m + i₂.val) % m := congrArg (· % m) hexp
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi₁,
    Nat.mod_eq_of_lt hi₂] at hmod
  have hi_eq : i₁ = i₂ := ZMod.val_injective m hmod; subst hi_eq
  have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hm_pos (Nat.add_right_cancel hexp); subst hj_eq
  rfl

private lemma image_singerOrbitMap {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) :
    (((singerSubfield L q).erase 0 ×ˢ (univ : Finset (ZMod m))).image (singerOrbitMap m g)) =
      univ.erase (0 : L) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · rintro y hy
    rcases mem_image.mp hy with ⟨⟨c, i⟩, hci, rfl⟩
    rw [mem_product, mem_erase] at hci
    exact mem_erase.mpr ⟨mul_ne_zero hci.1.1 (Units.ne_zero _), mem_univ _⟩
  · rw [card_image_of_injOn (injOn_singerOrbitMap hq hord hcard), card_product,
      card_singerSubfield_erase_zero hq hord hcard, card_univ, ZMod.card,
      card_erase_of_mem (mem_univ (0 : L)), card_univ, hcard]
    omega

private lemma card_filter_erase_zero_eq_mul {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (hcard : Fintype.card L = (q - 1) * m + 1) (P : L → Prop) [DecidablePred P]
    (hP : ∀ c ∈ (singerSubfield L q).erase 0, ∀ y : L, P (c * y) ↔ P y) :
    #((univ.erase (0 : L)).filter P) =
      (q - 1) * #(univ.filter (fun i : ZMod m ↦ P ((g ^ ZMod.val i : Lˣ) : L))) := by
  set K' := (singerSubfield L q).erase 0
  set S_Z := univ.filter (fun i : ZMod m ↦ P ((g ^ ZMod.val i : Lˣ) : L))
  have hfilter_eq : (K' ×ˢ (univ : Finset (ZMod m))).filter (fun x ↦ P (singerOrbitMap m g x)) =
      K' ×ˢ S_Z := by
    ext ⟨c, i⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, true_and, S_Z]
    exact and_congr_right fun hc ↦ hP c hc _
  rw [← image_singerOrbitMap hq hord hcard, filter_image, hfilter_eq]
  have hinj : Set.InjOn (singerOrbitMap m g) ↑(K' ×ˢ S_Z) :=
    (injOn_singerOrbitMap hq hord hcard).mono
      (coe_subset.mpr (product_subset_product (Subset.refl K') (subset_univ S_Z)))
  rw [card_image_of_injOn hinj, card_product, card_singerSubfield_erase_zero hq hord hcard]

private def singerFieldDiffSet (L : Type*) [Field L] [Fintype L] [DecidableEq L] (q m : ℕ)
    [NeZero m] (g : Lˣ) : Finset (ZMod m) :=
  univ.filter (fun i : ZMod m ↦ ((g ^ ZMod.val i : Lˣ) : L) ∈ singerPlane L q (g : L))

private lemma mem_singerFieldDiffSet {L : Type*} [Field L] [Fintype L] [DecidableEq L] {q m : ℕ}
    [NeZero m] {g : Lˣ} {i : ZMod m} :
    i ∈ singerFieldDiffSet L q m g ↔
      ((g ^ ZMod.val i : Lˣ) : L) ∈ singerPlane L q (g : L) := by
  simp only [singerFieldDiffSet, mem_filter, mem_univ, true_and]

private lemma card_singerFieldDiffSet {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} [NeZero m] (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard : Fintype.card L = (p ^ k - 1) * m + 1) :
    #(singerFieldDiffSet L (p ^ k) m g) = p ^ k + 1 := by
  set H := singerPlane L (p ^ k) (g : L)
  have horb := card_filter_erase_zero_eq_mul hq hord hcard (· ∈ H)
    (fun c hc _ ↦ mul_mem_singerPlane_iff_of_mem_singerSubfield (mem_erase.mp hc).2
      (mem_erase.mp hc).1)
  have hfilter_H : (univ.erase (0 : L)).filter (· ∈ H) = H.erase 0 := by ext y; simp [and_comm]
  have hfilter_D : univ.filter (fun i : ZMod m ↦ ((g ^ ZMod.val i : Lˣ) : L) ∈ H) =
      singerFieldDiffSet L (p ^ k) m g := by ext i; simp [singerFieldDiffSet, H]
  rw [hfilter_H, hfilter_D] at horb
  have hH_card : #H = (p ^ k) ^ 2 := card_singerPlane p k hq (by nlinarith) hord hcard
  have hH_erase : #(H.erase 0) = (p ^ k - 1) * (p ^ k + 1) := by
    have h1 := card_erase_add_one (zero_mem_singerPlane (L := L) (by omega : 0 < p ^ k) (g : L))
    rw [hH_card] at h1; zify [hq.le] at h1 ⊢; linarith
  rw [hH_erase] at horb
  exact Nat.eq_of_mul_eq_mul_left (by omega) horb.symm

private lemma mul_pow_mem_singerPlane_iff {L : Type*} [Field L] [Fintype L] [DecidableEq L]
    {q m : ℕ} [NeZero m] (hq : 1 < q) {g : Lˣ} (hord : orderOf g = (q - 1) * m)
    (d i : ZMod m) :
    ((g ^ ZMod.val d : Lˣ) : L) * ((g ^ ZMod.val i : Lˣ) : L) ∈ singerPlane L q (g : L) ↔
      i + d ∈ singerFieldDiffSet L q m g := by
  let r := (ZMod.val i + ZMod.val d) / m
  have hdiv : ZMod.val d + ZMod.val i = r * m + ZMod.val (i + d) := by
    rw [add_comm (ZMod.val d), ZMod.val_add, mul_comm r m]
    exact (Nat.div_add_mod (ZMod.val i + ZMod.val d) m).symm
  have hpow : ((g ^ ZMod.val d : Lˣ) : L) * ((g ^ ZMod.val i : Lˣ) : L) =
      ((g ^ (r * m) : Lˣ) : L) * ((g ^ ZMod.val (i + d) : Lˣ) : L) := by
    rw [← Units.val_mul, ← pow_add, hdiv, pow_add, Units.val_mul]
  have hcK : ((g ^ (r * m) : Lˣ) : L) ∈ singerSubfield L q :=
    (pow_mem_singerSubfield_iff_dvd hq hord (r * m)).mpr (dvd_mul_left m r)
  rw [hpow, mul_mem_singerPlane_iff_of_mem_singerSubfield hcK (Units.ne_zero _),
    mem_singerFieldDiffSet]

private lemma isDifferenceSet_singerFieldDiffSet {L : Type*} [Field L] [Fintype L]
    [DecidableEq L] (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ) {m : ℕ} [NeZero m] (hq : 1 < p ^ k)
    (hm : m = (p ^ k) ^ 2 + p ^ k + 1) {g : Lˣ} (hord : orderOf g = (p ^ k - 1) * m)
    (hcard : Fintype.card L = (p ^ k - 1) * m + 1) :
    (singerFieldDiffSet L (p ^ k) m g).IsDifferenceSet m (p ^ k + 1) 1 := by
  rw [isDifferenceSet_iff, ZMod.card m]
  refine ⟨rfl, card_singerFieldDiffSet p k hq hm hord hcard, fun d hd ↦ ?_⟩
  set H := singerPlane L (p ^ k) (g : L)
  set D := singerFieldDiffSet L (p ^ k) m g
  have hbij : (D ×ˢ D).filter (fun w ↦ w.1 - w.2 = d) =
      (D.filter (fun i ↦ i + d ∈ D)).image (fun i ↦ (i + d, i)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      have ha_eq : a = b + d := eq_add_of_sub_eq' hab
      subst ha_eq; exact ⟨b, ⟨hb, ha⟩, rfl, rfl⟩
    · rintro ⟨i, ⟨hi, hid⟩, rfl, rfl⟩
      exact ⟨⟨hid, hi⟩, add_sub_cancel_left i d⟩
  rw [hbij, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  let x : L := ((g ^ ZMod.val d : Lˣ) : L)
  have hxK : x ∉ singerSubfield L (p ^ k) := by
    rw [pow_mem_singerSubfield_iff_dvd hq hord]
    have hd_pos : 0 < ZMod.val d := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
    exact Nat.not_dvd_of_pos_of_lt hd_pos (ZMod.val_lt d)
  let P : L → Prop := fun y ↦ y ∈ H ∧ x * y ∈ H
  have hP : ∀ c ∈ (singerSubfield L (p ^ k)).erase 0, ∀ y : L, P (c * y) ↔ P y := by
    intro c hc y
    rcases mem_erase.mp hc with ⟨hc0, hcK⟩
    dsimp [P]
    rw [mul_left_comm x c y, mul_mem_singerPlane_iff_of_mem_singerSubfield hcK hc0,
      mul_mem_singerPlane_iff_of_mem_singerSubfield hcK hc0]
  have horb := card_filter_erase_zero_eq_mul hq hord hcard P hP
  have hLHS : (univ.erase (0 : L)).filter P = (H.filter (fun y ↦ x * y ∈ H)).erase 0 := by
    ext y; simp only [mem_filter, mem_erase, mem_univ, P]; tauto
  have hRHS : univ.filter (fun i : ZMod m ↦ P ((g ^ ZMod.val i : Lˣ) : L)) =
      D.filter (fun i ↦ i + d ∈ D) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, P, H, D]
    rw [mem_singerFieldDiffSet, mul_pow_mem_singerPlane_iff hq hord d i]
  have herase : #((H.filter (fun y ↦ x * y ∈ H)).erase 0) = p ^ k - 1 := by
    have hle := card_filter_mul_mem_singerPlane_le p k hq hm hord hcard hxK
    have hge := le_card_filter_mul_mem_singerPlane p k hq hm hord hcard x
    have h0 : (0 : L) ∈ H.filter (fun y ↦ x * y ∈ H) := by
      rw [mem_filter, mul_zero]
      exact ⟨zero_mem_singerPlane (by omega) (g : L), zero_mem_singerPlane (by omega) (g : L)⟩
    have h1 := card_erase_add_one h0
    have hcard_eq : #(H.filter (fun y ↦ x * y ∈ H)) = p ^ k := le_antisymm hle hge
    omega
  rw [hLHS, hRHS, herase] at horb
  have hmul : (p ^ k - 1) * #(D.filter (fun i ↦ i + d ∈ D)) = (p ^ k - 1) * 1 := by
    rw [mul_one, ← horb]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- **Singer's theorem (explicit prime-power form)**: for any prime `p` and `k ≥ 1`, setting
`q = p ^ k` and `v = q ^ 2 + q + 1`, there exists a `(v, q + 1, 1)`-difference set in `ZMod v`. -/
theorem exists_isDifferenceSet_singer_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    let q := p ^ k
    let v := q ^ 2 + q + 1
    ∃ D : Finset (ZMod v), D.IsDifferenceSet v (q + 1) 1 := by
  classical
  intro q v
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero v := ⟨by positivity⟩
  let L := GaloisField p (3 * k)
  cases nonempty_fintype L
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hk.ne'
  have hcard_L : Fintype.card L = (q - 1) * v + 1 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (3 * k) (by omega)]
    have hpow : p ^ (3 * k) = q ^ 3 := by dsimp [q]; rw [mul_comm 3 k, pow_mul]
    rw [hpow]; dsimp [v]; zify [hq.le]; ring
  rcases IsCyclic.exists_generator (α := Lˣ) with ⟨g, hg⟩
  have hord : orderOf g = (q - 1) * v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card,
      Fintype.card_units, hcard_L, Nat.add_sub_cancel]
  exact ⟨singerFieldDiffSet L q v g,
    isDifferenceSet_singerFieldDiffSet p k hq rfl hord hcard_L⟩

/-- **Singer's theorem**: for every prime power `q`, there exists a
`(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)`. -/
theorem exists_isDifferenceSet_singer {q : ℕ} (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), D.IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  rcases hq with ⟨p, k, hp, hk, rfl⟩
  exact exists_isDifferenceSet_singer_prime_pow p k hp.nat_prime hk

/-- A chosen Singer `(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)` when `q`
is a prime power, and `∅` otherwise. -/
noncomputable def singerDifferenceSet (q : ℕ) : Finset (ZMod (q ^ 2 + q + 1)) :=
  by classical exact
    if hq : IsPrimePow q then (exists_isDifferenceSet_singer hq).choose else ∅

/-- Definitional unfolding of `Finset.singerDifferenceSet`. -/
lemma singerDifferenceSet_def (q : ℕ) :
    singerDifferenceSet q =
      by classical exact
        if hq : IsPrimePow q then (exists_isDifferenceSet_singer hq).choose else ∅ := rfl

/-- When `q` is a prime power, `Finset.singerDifferenceSet q` is a
`(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)`. -/
theorem isDifferenceSet_singerDifferenceSet {q : ℕ} (hq : IsPrimePow q) :
    (singerDifferenceSet q).IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  classical
  simpa only [singerDifferenceSet, hq, ↓reduceDIte] using
    (exists_isDifferenceSet_singer hq).choose_spec

/-- When `q` is a prime power, `Finset.singerDifferenceSet q` has cardinality `q + 1`. -/
@[simp, grind =]
theorem card_singerDifferenceSet {q : ℕ} (hq : IsPrimePow q) :
    #(singerDifferenceSet q) = q + 1 :=
  (isDifferenceSet_singerDifferenceSet hq).card

end SingerConstruction

section MultiplierAndDistinctness

/-- Coprime scalar multiplication `t • ·` on a finite abelian group preserves `(v, k, l)`-difference
sets. -/
theorem IsDifferenceSet.image_nsmul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v k l t : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l)
    (ht : Nat.Coprime t (Fintype.card G)) : (D.image (t • ·)).IsDifferenceSet v k l := by
  have heq : D.image (t • ·) = D.map (AddEquiv.nsmulAddEquiv ht).toEmbedding := by
    rw [map_eq_image]
    rfl
  rw [heq]
  exact (AddEquiv.nsmulAddEquiv ht).isDifferenceSet_map hD

/-- Any coprime multiple `t • (singerDifferenceSet q)` of a Singer difference set is again a
`(q ^ 2 + q + 1, q + 1, 1)`-difference set in `ZMod (q ^ 2 + q + 1)`. -/
theorem isDifferenceSet_singerDifferenceSet_nsmul {q t : ℕ} (hq : IsPrimePow q)
    (ht : Nat.Coprime t (q ^ 2 + q + 1)) :
    ((singerDifferenceSet q).image (t • ·)).IsDifferenceSet (q ^ 2 + q + 1) (q + 1) 1 := by
  have ht' : Nat.Coprime t (Fintype.card (ZMod (q ^ 2 + q + 1))) := by rwa [ZMod.card]
  exact (isDifferenceSet_singerDifferenceSet hq).image_nsmul ht'

/-- Any coprime multiple `t • (singerDifferenceSet q)` has cardinality `q + 1`. -/
theorem card_singerDifferenceSet_nsmul {q t : ℕ} (hq : IsPrimePow q)
    (ht : Nat.Coprime t (q ^ 2 + q + 1)) :
    #((singerDifferenceSet q).image (t • ·)) = q + 1 :=
  (isDifferenceSet_singerDifferenceSet_nsmul hq ht).card

/-- In any `(v, k, 1)`-difference set `D`, the difference map `(a, b) ↦ a - b` is injective on
`D.offDiag`. -/
theorem IsDifferenceSet.injOn_sub_of_one {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k 1) :
    Set.InjOn (fun p : G × G ↦ p.1 - p.2) (D.offDiag : Set (G × G)) := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁ - b₁ = a₂ - b₂)
  rw [mem_coe, mem_offDiag] at h₁ h₂
  have hd : a₁ - b₁ ≠ 0 := sub_ne_zero.mpr h₁.2.2
  have hmem₁ : (a₁, b₁) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = a₁ - b₁ :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h₁.1, h₁.2.1⟩, rfl⟩
  have hmem₂ : (a₂, b₂) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = a₁ - b₁ :=
    mem_filter.mpr ⟨mem_product.mpr ⟨h₂.1, h₂.2.1⟩, heq.symm⟩
  exact card_le_one.mp (hD.card_filter_sub_eq hd).le (a₁, b₁) hmem₁ (a₂, b₂) hmem₂

end MultiplierAndDistinctness

section SingerWitnesses

/-- Non-vacuity witness (`q = 2`): `{0, 1, 3}` is a `(7, 3, 1)`-difference set in `ZMod 7`. -/
theorem isDifferenceSet_zero_one_three_zmod_seven :
    ({0, 1, 3} : Finset (ZMod 7)).IsDifferenceSet 7 3 1 := by
  rw [isDifferenceSet_iff, ZMod.card 7]
  decide

/-- Non-vacuity witness (`q = 3`): `{0, 1, 4, 6}` is a `(13, 4, 1)`-difference set in `ZMod 13`. -/
theorem isDifferenceSet_zero_one_four_six_zmod_thirteen :
    ({0, 1, 4, 6} : Finset (ZMod 13)).IsDifferenceSet 13 4 1 := by
  rw [isDifferenceSet_iff, ZMod.card 13]
  decide

/-- Non-vacuity witness (`q = 4`): `{0, 1, 4, 14, 16}` is a `(21, 5, 1)`-difference set in
`ZMod 21`. -/
theorem isDifferenceSet_zmod_twentyone :
    ({0, 1, 4, 14, 16} : Finset (ZMod 21)).IsDifferenceSet 21 5 1 := by
  rw [isDifferenceSet_iff, ZMod.card 21]
  decide

/-- Sharpness witness for `Nat.Coprime t v`: multiplying `{0, 1, 4, 14, 16} ⊆ ZMod 21` by `3`
(with `gcd 3 21 = 3 ≠ 1`) does not yield a `(21, 5, 1)`-difference set. -/
theorem not_isDifferenceSet_image_three_zmod_twentyone :
    ¬ (({0, 1, 4, 14, 16} : Finset (ZMod 21)).image (3 • ·)).IsDifferenceSet 21 5 1 := by
  rw [isDifferenceSet_iff, ZMod.card 21]
  decide

end SingerWitnesses

end Finset
