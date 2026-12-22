module

public import PaperLib.Analysis.Sobolev.Discrete.Rearrangement
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.Convex.Function

/-!
# Discrete Riesz and Pólya–Szegő Inequalities on `ℤ^N`

This module proves the discrete Riesz rearrangement and convex Pólya–Szegő inequalities on the
$N$-dimensional integer lattice $\mathbb{Z}^N$ (`Fin N → ℤ`) for the iterated Schwarz
rearrangement `DiscreteSobolev.latticeSchwarzRearr`, following Hajaiej–Han–Hua (Prop. 5.4(ii) and
Thm. 5.7'):

1. **Supermodularity**: `DiscreteSobolev.supermodular_neg_comp_abs_sub` shows that `(s, t) ↦ -F |s -
   t|`
   is supermodular on `[0, ∞) × [0, ∞)` whenever `F` is convex and nondecreasing on `[0, ∞)`.
2. **1D discrete Riesz inequalities**: `DiscreteSobolev.intFinsetRearr`,
   `DiscreteSobolev.riesz_rearrangement_oneD_indicator` for range `c ≤ 1`, and
   `DiscreteSobolev.riesz_rearrangement_oneD` for arbitrary supermodular kernels `G` with `G 0 0 =
   0`.
3. **Lattice Riesz and convex Pólya–Szegő inequalities**:
   `DiscreteSobolev.riesz_rearrangement_lattice` and `DiscreteSobolev.polya_szego_lattice_convex`,
   together with a
   concrete non-vacuity witness (`DiscreteSobolev.polya_szego_lattice_convex_witness`).

## Main declarations

- `DiscreteSobolev.supermodular_neg_comp_abs_sub`
- `DiscreteSobolev.intFinsetRearr`, `DiscreteSobolev.riesz_rearrangement_oneD_indicator`,
  `DiscreteSobolev.riesz_rearrangement_oneD`
- `DiscreteSobolev.riesz_rearrangement_lattice`, `DiscreteSobolev.polya_szego_lattice_convex`
- `DiscreteSobolev.polya_szego_lattice_convex_witness`

## References

* Chao Ji, Kai Sheng, *Sharp Born--Infeld Sobolev inequality and extremal functions on the
  lattice graph $\mathbb Z^N$*, arXiv:2609.18142 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace DiscreteSobolev

/-! ### 1. Supermodularity of `-F |s - t|` -/

section Supermodular

private lemma convexOn_Ici_add_le_of_add_eq {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) F) {a b x y : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hax : a ≤ x) (hxb : x ≤ b) (hxy : x + y = a + b) :
    F x + F y ≤ F a + F b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [show x = a by linarith, show y = a by linarith]
  · have hba : 0 < b - a := sub_pos.2 hlt
    let θ : ℝ := (x - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 hax) hba.le
    have hθ1 : 0 ≤ 1 - θ := sub_nonneg.2 ((div_le_one hba).2 (sub_le_sub_right hxb a))
    have hx_eq : (1 - θ) * a + θ * b = x := by
      dsimp [θ]; rw [one_sub_div hba.ne']; field_simp [hba.ne']; ring
    have hy_eq : θ * a + (1 - θ) * b = y := by
      rw [show y = a + b - x by linarith]; dsimp [θ]
      rw [one_sub_div hba.ne']; field_simp [hba.ne']; ring
    have hFx := hconv.2 ha (ha.trans hlt.le) hθ1 hθ0 (by ring)
    have hFy := hconv.2 ha (ha.trans hlt.le) hθ0 hθ1 (by ring)
    simp only [smul_eq_mul] at hFx hFy; rw [hx_eq] at hFx; rw [hy_eq] at hFy; linarith

/-- Supermodularity of `(s, t) ↦ -F |s - t|` on `[0, ∞) × [0, ∞)` whenever `F` is convex and
monotone on `[0, ∞)` (Hajaiej–Han–Hua Prop. 5.4(ii)). -/
theorem supermodular_neg_comp_abs_sub {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0)) :
    ∀ s₁ s₂ t₁ t₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → 0 ≤ t₁ → t₁ ≤ t₂ →
      (-F |s₁ - t₂|) + (-F |s₂ - t₁|) ≤ (-F |s₁ - t₁|) + (-F |s₂ - t₂|) := by
  suffices hmain : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ → a₁ ≤ b₁ →
      F |a₁ - b₁| + F |a₂ - b₂| ≤ F |a₁ - b₂| + F |a₂ - b₁| by
    intro s₁ s₂ t₁ t₂ hs₁ hs ht₁ ht
    rcases le_or_gt s₁ t₁ with hst | hts
    · linarith [hmain s₁ s₂ t₁ t₂ hs₁ hs ht₁ ht hst]
    · have h := hmain t₁ t₂ s₁ s₂ ht₁ ht hs₁ hs hts.le
      rw [abs_sub_comm t₁ s₁, abs_sub_comm t₂ s₂, abs_sub_comm t₁ s₂, abs_sub_comm t₂ s₁] at h
      linarith
  intro a₁ a₂ b₁ b₂ _ ha _ hb hab
  rcases le_or_gt a₂ b₁ with h1 | h2
  · rw [abs_of_nonpos (sub_nonpos.2 hab), abs_of_nonpos (sub_nonpos.2 (h1.trans hb)),
      abs_of_nonpos (sub_nonpos.2 (hab.trans hb)), abs_of_nonpos (sub_nonpos.2 h1),
      neg_sub, neg_sub, neg_sub, neg_sub, add_comm (F (b₂ - a₁))]
    exact convexOn_Ici_add_le_of_add_eq hconv (a := b₁ - a₂) (b := b₂ - a₁)
      (x := b₁ - a₁) (y := b₂ - a₂) (sub_nonneg.2 h1) (by linarith) (by linarith) (by linarith)
      (by ring)
  · rcases le_or_gt a₂ b₂ with h23 | h3
    · rw [abs_of_nonpos (sub_nonpos.2 hab), abs_of_nonpos (sub_nonpos.2 h23),
        abs_of_nonpos (sub_nonpos.2 (hab.trans hb)), abs_of_nonneg (sub_nonneg.2 h2.le),
        neg_sub, neg_sub, neg_sub]
      have hconv_add := convexOn_Ici_add_le_of_add_eq hconv (a := 0)
        (b := (b₁ - a₁) + (b₂ - a₂)) (x := b₁ - a₁) (y := b₂ - a₂)
        le_rfl (by linarith) (sub_nonneg.2 hab) (by linarith) (by ring)
      have hF0 : F 0 ≤ F (a₂ - b₁) := hmono le_rfl (sub_nonneg.2 h2.le) (sub_nonneg.2 h2.le)
      have hFw := hmono (add_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h23))
        (sub_nonneg.2 (hab.trans hb)) (by linarith : (b₁ - a₁) + (b₂ - a₂) ≤ b₂ - a₁)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.2 hab), abs_of_nonneg (sub_nonneg.2 h3.le),
        abs_of_nonpos (sub_nonpos.2 (hab.trans hb)), abs_of_nonneg (sub_nonneg.2 h2.le),
        neg_sub, neg_sub]
      have hF1 := hmono (sub_nonneg.2 hab) (sub_nonneg.2 (hab.trans hb))
        (by linarith : b₁ - a₁ ≤ b₂ - a₁)
      have hF2 := hmono (sub_nonneg.2 h3.le) (sub_nonneg.2 h2.le)
        (by linarith : a₂ - b₂ ≤ a₂ - b₁)
      linarith

end Supermodular

/-! ### 2. 1D discrete Riesz rearrangement inequalities (`c ≤ 1`) -/

section RieszOneD

/-- Symmetric rearrangement `(Finset.range A.card).image intSpiralEquiv` of `A : Finset ℤ`. -/
def intFinsetRearr (A : Finset ℤ) : Finset ℤ := (Finset.range A.card).image intSpiralEquiv

/-- Definitional unfolding of `DiscreteSobolev.intFinsetRearr`. -/
lemma intFinsetRearr_def (A : Finset ℤ) :
    intFinsetRearr A = (Finset.range A.card).image intSpiralEquiv := rfl

/-- Membership characterization for `DiscreteSobolev.intFinsetRearr`. -/
@[simp, grind =] lemma mem_intFinsetRearr {A : Finset ℤ} {k : ℤ} :
    k ∈ intFinsetRearr A ↔ intSpiralRank k < A.card := by
  rw [intFinsetRearr_def, Finset.mem_image]
  exact ⟨fun ⟨n, hn, hnk⟩ ↦ by subst hnk; simpa using Finset.mem_range.1 hn,
    fun hk ↦ ⟨intSpiralRank k, Finset.mem_range.2 hk, intSpiralEquiv_intSpiralRank k⟩⟩

/-- Cardinality preservation for `DiscreteSobolev.intFinsetRearr`. -/
@[simp, grind =] lemma card_intFinsetRearr (A : Finset ℤ) : (intFinsetRearr A).card = A.card := by
  rw [intFinsetRearr_def, Finset.card_image_of_injective _ intSpiralEquiv.injective,
    Finset.card_range]

private lemma countPairs_comm (X Y : Finset ℤ) (c : ℕ) :
    (∑ x ∈ X, ∑ y ∈ Y, if (x - y).natAbs ≤ c then 1 else 0) =
      ∑ y ∈ Y, ∑ x ∈ X, if (y - x).natAbs ≤ c then 1 else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    rw [← Int.natAbs_neg (x - y), neg_sub]

private lemma countPairs_one_eq_card_inter (X Y : Finset ℤ) :
    (∑ x ∈ X, ∑ y ∈ Y, if (x - y).natAbs ≤ 1 then 1 else 0) =
      (X ∩ Y.image (· - 1)).card + (X ∩ Y).card + (X ∩ Y.image (· + 1)).card := by
  have hx_eq (x : ℤ) :
      (∑ y ∈ Y, if (x - y).natAbs ≤ 1 then 1 else 0) =
        (if x ∈ Y.image (· - 1) then 1 else 0) + (if x ∈ Y then 1 else 0) +
          (if x ∈ Y.image (· + 1) then 1 else 0) := by
    have hsplit : ∑ y ∈ Y, (if (x - y).natAbs ≤ 1 then 1 else 0) =
        ∑ y ∈ ({x + 1, x, x - 1} : Finset ℤ), if y ∈ Y then 1 else 0 := by
      have hsub (y : ℤ) : (x - y).natAbs ≤ 1 ↔ y = x + 1 ∨ y = x ∨ y = x - 1 := by
        rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; omega
      rw [← Finset.card_filter, ← Finset.card_filter]; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; rw [hsub, and_comm]
    have hsum3 : (∑ y ∈ ({x + 1, x, x - 1} : Finset ℤ), if y ∈ Y then 1 else 0) =
        (if x + 1 ∈ Y then 1 else 0) + (if x ∈ Y then 1 else 0) + (if x - 1 ∈ Y then 1 else 0) := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton, add_assoc]
    have m1 : x ∈ Y.image (· - 1) ↔ x + 1 ∈ Y :=
      Finset.mem_image.trans ⟨fun ⟨y, hy, h⟩ ↦ by convert hy; omega, fun h ↦ ⟨x + 1, h, by omega⟩⟩
    have m2 : x ∈ Y.image (· + 1) ↔ x - 1 ∈ Y :=
      Finset.mem_image.trans ⟨fun ⟨y, hy, h⟩ ↦ by convert hy; omega, fun h ↦ ⟨x - 1, h, by omega⟩⟩
    simp only [hsplit, hsum3, ← m1, ← m2]
  have hfil (Z : Finset ℤ) : (∑ x ∈ X, if x ∈ Z then 1 else 0) = (X ∩ Z).card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  simp_rw [hx_eq, Finset.sum_add_distrib, hfil]

private lemma countPairs_one_le (X Y : Finset ℤ) (hY : Y.Nonempty) :
    (∑ x ∈ X, ∑ y ∈ Y, if (x - y).natAbs ≤ 1 then 1 else 0) ≤
      min (3 * X.card) (2 * Y.card + X.card - 2) := by
  rw [countPairs_one_eq_card_inter]
  have h1 : (X ∩ Y.image (· - 1)).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have h3 : (X ∩ Y.image (· + 1)).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  let S : Finset ℤ := Y.image (· - 1) ∪ Y ∪ Y.image (· + 1)
  have hS_card : Y.card + 2 ≤ S.card := by
    let m := Y.min' hY; let M := Y.max' hY
    have hm_not : m - 1 ∉ Y := fun h ↦ by have := Finset.min'_le Y (m - 1) h; omega
    have hM_not : M + 1 ∉ Y := fun h ↦ by have := Finset.le_max' Y (M + 1) h; omega
    have hne : m - 1 ≠ M + 1 := by have := Finset.min'_le Y M (Finset.max'_mem Y hY); omega
    have hsub : insert (m - 1) (insert (M + 1) Y) ⊆ S := fun z hz ↦ by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.min'_mem Y hY)))
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.max'_mem Y hY))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hz)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hm_not, hne]),
      Finset.card_insert_of_notMem hM_not] at hc; omega
  have hsdiff : (S \ X).card ≤
      (Y.image (· - 1) \ X).card + (Y \ X).card + (Y.image (· + 1) \ X).card :=
    (Finset.card_le_card fun z hz ↦ by
      simp only [S, Finset.mem_sdiff, Finset.mem_union] at hz ⊢; tauto).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hSX : S.card ≤ X.card + (S \ X).card :=
    (Finset.card_le_card fun z hz ↦ by by_cases hx : z ∈ X <;> simp [hz, hx]).trans
      (Finset.card_union_le X (S \ X))
  have hc_sub (Z : Finset ℤ) : (X ∩ Z).card + (Z \ X).card = Z.card := by
    rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff]
  have hYm : (Y.image (· - 1)).card = Y.card :=
    Finset.card_image_of_injective Y fun a b h ↦ by omega
  have hYp : (Y.image (· + 1)).card = Y.card :=
    Finset.card_image_of_injective Y fun a b h ↦ by omega
  have c1 := hc_sub (Y.image (· - 1)); have c2 := hc_sub Y; have c3 := hc_sub (Y.image (· + 1))
  omega

/-- 1D Riesz rearrangement inequality for indicator functions and range `c ≤ 1`. -/
theorem riesz_rearrangement_oneD_indicator (A B : Finset ℤ) {c : ℕ} (hc : c ≤ 1) :
    ∑ x ∈ A, ∑ y ∈ B, (if (x - y).natAbs ≤ c then (1 : ℝ) else 0) ≤
      ∑ x ∈ intFinsetRearr A, ∑ y ∈ intFinsetRearr B,
        (if (x - y).natAbs ≤ c then (1 : ℝ) else 0) := by
  suffices hnat : (∑ x ∈ A, ∑ y ∈ B, if (x - y).natAbs ≤ c then 1 else 0) ≤
      ∑ x ∈ intFinsetRearr A, ∑ y ∈ intFinsetRearr B, if (x - y).natAbs ≤ c then 1 else 0 by
    exact_mod_cast hnat
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with rfl | rfl
  · have hzero (X Y : Finset ℤ) :
        (∑ x ∈ X, ∑ y ∈ Y, if (x - y).natAbs ≤ 0 then 1 else 0) = (X ∩ Y).card := by
      have h1 (x : ℤ) :
          (∑ y ∈ Y, if (x - y).natAbs ≤ 0 then 1 else 0) = if x ∈ Y then 1 else 0 := by
        have heq : (fun y : ℤ ↦ if (x - y).natAbs ≤ 0 then 1 else 0) =
            fun y ↦ if y = x then 1 else 0 := by ext y; split_ifs <;> omega
        rw [heq, Finset.sum_ite_eq']
      simp_rw [h1, ← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [hzero, hzero]; rcases le_total A.card B.card with hle | hle
    · have hsub : intFinsetRearr A ⊆ intFinsetRearr B := fun k hk ↦
        mem_intFinsetRearr.2 ((mem_intFinsetRearr.1 hk).trans_le hle)
      rw [Finset.inter_eq_left.2 hsub, card_intFinsetRearr]
      exact Finset.card_le_card Finset.inter_subset_left
    · have hsub : intFinsetRearr B ⊆ intFinsetRearr A := fun k hk ↦
        mem_intFinsetRearr.2 ((mem_intFinsetRearr.1 hk).trans_le hle)
      rw [Finset.inter_eq_right.2 hsub, card_intFinsetRearr]
      exact Finset.card_le_card Finset.inter_subset_right
  · rcases A.eq_empty_or_nonempty with rfl | hA; · simp
    rcases B.eq_empty_or_nonempty with rfl | hB; · simp
    wlog hle : A.card ≤ B.card generalizing A B
    · rw [countPairs_comm A B 1, countPairs_comm (intFinsetRearr A) (intFinsetRearr B) 1]
      exact this B A hB hA (le_of_not_ge hle)
    have hbound1 := countPairs_one_le A B hB
    have hbound2 : (∑ x ∈ A, ∑ y ∈ B, if (x - y).natAbs ≤ 1 then 1 else 0) ≤
        min (3 * B.card) (2 * A.card + B.card - 2) := by
      rw [countPairs_comm]; exact countPairs_one_le B A hA
    obtain ⟨a₁, b₁, hI1, h1⟩ := intSpiralEquiv_image_Iio_eq_Icc A.card
    obtain ⟨a₂, b₂, hI2, h2⟩ := intSpiralEquiv_image_Iio_eq_Icc B.card
    have hAstar : intFinsetRearr A = Finset.Icc a₁ b₁ := Finset.coe_injective (by
      rw [← hI1, intFinsetRearr_def, Finset.coe_image, Finset.coe_range])
    have hBstar : intFinsetRearr B = Finset.Icc a₂ b₂ := Finset.coe_injective (by
      rw [← hI2, intFinsetRearr_def, Finset.coe_image, Finset.coe_range])
    obtain ⟨_, _, hsz1, hsum1a, hsum1b⟩ := h1 hA.card_pos
    obtain ⟨_, _, hsz2, hsum2a, hsum2b⟩ := h2 hB.card_pos
    have hsub : intFinsetRearr A ⊆ intFinsetRearr B := fun k hk ↦
      mem_intFinsetRearr.2 ((mem_intFinsetRearr.1 hk).trans_le hle)
    have ha21 : a₂ ≤ a₁ :=
      (Finset.mem_Icc.1 (hBstar ▸ hsub (hAstar ▸ Finset.left_mem_Icc.2 (by omega)))).1
    have hb12 : b₁ ≤ b₂ :=
      (Finset.mem_Icc.1 (hBstar ▸ hsub (hAstar ▸ Finset.right_mem_Icc.2 (by omega)))).2
    rw [countPairs_one_eq_card_inter (intFinsetRearr A) (intFinsetRearr B), hAstar, hBstar]
    have hi0 : (Finset.Icc a₁ b₁ ∩ Finset.Icc a₂ b₂).card = A.card := by
      rw [← hAstar, ← hBstar, Finset.inter_eq_left.2 hsub, card_intFinsetRearr]
    have him : (Finset.Icc a₁ b₁ ∩ (Finset.Icc a₂ b₂).image (· - 1)).card =
        if b₁ = b₂ then A.card - 1 else A.card := by
      have heq : Finset.Icc a₁ b₁ ∩ (Finset.Icc a₂ b₂).image (· - 1) =
          Finset.Icc a₁ (min b₁ (b₂ - 1)) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨y, ⟨_, hy2⟩, hyz⟩⟩ ↦ ⟨h1, le_min h2 (by omega)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (min_le_left _ _)⟩,
            ⟨z + 1, ⟨by omega, by have := h2.trans (min_le_right _ _); omega⟩, by omega⟩⟩⟩
      rw [heq, Int.card_Icc]; split_ifs <;> omega
    have hip : (Finset.Icc a₁ b₁ ∩ (Finset.Icc a₂ b₂).image (· + 1)).card =
        if a₁ = a₂ then A.card - 1 else A.card := by
      have heq : Finset.Icc a₁ b₁ ∩ (Finset.Icc a₂ b₂).image (· + 1) =
          Finset.Icc (max a₁ (a₂ + 1)) b₁ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_image]
        exact ⟨fun ⟨⟨h1, h2⟩, ⟨y, ⟨hy1, _⟩, hyz⟩⟩ ↦ ⟨max_le h1 (by omega), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨(le_max_left _ _).trans h1, h2⟩,
            ⟨z - 1, ⟨by have := (le_max_right a₁ (a₂ + 1)).trans h1; omega, by omega⟩, by omega⟩⟩⟩
      rw [heq, Int.card_Icc]; split_ifs <;> omega
    rw [hi0, him, hip]
    by_cases hbb : b₁ = b₂ <;> by_cases haa : a₁ = a₂ <;> simp only [hbb, haa, ↓reduceIte] <;> omega

private lemma finset_filter_lt_intSchwarzRearr {f : ℤ → ℝ} (hf_supp : (Function.support f).Finite)
    {t : ℝ} (ht : 0 ≤ t) :
    ((finite_support_intSchwarzRearr hf_supp).toFinset.filter (t < intSchwarzRearr f ·)) =
      intFinsetRearr (hf_supp.toFinset.filter (t < f ·)) := by
  have hfin_u : ∀ s : ℝ, 0 < s → {x : ℤ | s < f x}.Finite :=
    fun _ hs ↦ hf_supp.subset fun _ h ↦ (hs.trans h).ne'
  have hfin0 : {x : ℤ | 0 < f x}.Finite := hf_supp.subset fun _ h ↦ h.ne'
  have hcard : (hf_supp.toFinset.filter (t < f ·)).card = {x : ℤ | t < f x}.ncard := by
    have heq : {x : ℤ | t < f x} = ↑(hf_supp.toFinset.filter (t < f ·)) := by
      ext x; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hf_supp.mem_toFinset]
      exact ⟨fun hx ↦ ⟨(lt_of_le_of_lt ht hx).ne', hx⟩, fun hx ↦ hx.2⟩
    rw [heq, Set.ncard_coe_finset]
  ext k; simp only [Finset.mem_filter, (finite_support_intSchwarzRearr hf_supp).mem_toFinset,
    mem_intFinsetRearr, hcard]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [lt_intSchwarzRearr_zero_iff_of_finite hfin0]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨((lt_intSchwarzRearr_zero_iff_of_finite hfin0 k).2 h).ne', h⟩⟩
  · rw [lt_intSchwarzRearr_iff hfin_u hpos]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos.trans ((lt_intSchwarzRearr_iff hfin_u hpos k).2 h)).ne', h⟩⟩

private lemma peel_top_value {f : ℤ → ℝ} (hf₀ : ∀ x, 0 ≤ f x)
    (hf_supp : (Function.support f).Finite) (hne : (hf_supp.toFinset.image f).Nonempty) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₂ ∧ M₂ < M₁ ∧ (∀ x, f x = M₁ ∨ f x ≤ M₂) ∧
      ∀ (hf'_supp : (Function.support (fun x ↦ min (f x) M₂)).Finite),
        (hf'_supp.toFinset.image (fun x ↦ min (f x) M₂)).card <
          (hf_supp.toFinset.image f).card := by
  classical
  let V := hf_supp.toFinset.image f; let M₁ := V.max' hne
  have hM₁_pos : 0 < M₁ := by
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.1 (Finset.max'_mem V hne)
    dsimp [M₁]; rw [← hxm]; exact lt_of_le_of_ne (hf₀ x) (Ne.symm (hf_supp.mem_toFinset.1 hx))
  let Vlt := V.filter (· < M₁); let M₂ := if h : Vlt.Nonempty then Vlt.max' h else 0
  have hM₂_nn : 0 ≤ M₂ := by
    dsimp [M₂]; split_ifs with h
    · obtain ⟨x, _, hxm⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (Finset.max'_mem Vlt h)).1
      rw [← hxm]; exact hf₀ x
    · exact le_rfl
  have hM₂_lt : M₂ < M₁ := by
    dsimp [M₂]; split_ifs with h
    · exact (Finset.mem_filter.1 (Finset.max'_mem Vlt h)).2
    · exact hM₁_pos
  have hf_cases (x : ℤ) : f x = M₁ ∨ f x ≤ M₂ := by
    by_cases hx : f x = 0; · exact Or.inr (hx ▸ hM₂_nn)
    · have hxV := Finset.mem_image_of_mem f (hf_supp.mem_toFinset.2 hx)
      rcases eq_or_lt_of_le (Finset.le_max' V (f x) hxV) with heq | hlt
      · exact Or.inl heq
      · right; have hmem : f x ∈ Vlt := Finset.mem_filter.2 ⟨hxV, hlt⟩
        dsimp [M₂]; rw [dite_eq_left ⟨f x, hmem⟩]; exact Finset.le_max' Vlt _ hmem
  refine ⟨M₁, M₂, hM₂_nn, hM₂_lt, hf_cases, fun hf'_supp ↦ ?_⟩
  have hsub : hf'_supp.toFinset.image (fun x ↦ min (f x) M₂) ⊆ V.erase M₁ := by
    intro v hv; rw [Finset.mem_image] at hv; obtain ⟨x, hx, rfl⟩ := hv
    rw [Finset.mem_erase]; rw [Set.Finite.mem_toFinset] at hx
    have hx' : min (f x) M₂ ≠ 0 := hx
    have hxg0 : f x ≠ 0 := fun h0 ↦ hx' (by simp [h0, min_eq_left hM₂_nn])
    refine ⟨((min_le_right (f x) M₂).trans_lt hM₂_lt).ne, ?_⟩
    rcases hf_cases x with heq | hle
    · simp only [heq, min_eq_right hM₂_lt.le]
      by_cases hV : Vlt.Nonempty
      · dsimp [M₂]; rw [dite_eq_left hV]; exact (Finset.mem_filter.1 (Finset.max'_mem Vlt hV)).1
      · exfalso; apply hx'; simp [M₂, hV, min_eq_right (hf₀ x)]
    · simp only [min_eq_left hle]; exact Finset.mem_image_of_mem f (hf_supp.mem_toFinset.2 hxg0)
  have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.max'_mem V hne))
  have hpos : 0 < V.card := Finset.card_pos.2 hne
  dsimp [V] at hpos hc; omega

private def nbFinset (S : Finset ℤ) : Finset ℤ := S ∪ S.image (· - 1) ∪ S.image (· + 1)

private lemma mem_nbFinset_of_natAbs_le {S : Finset ℤ} {a b : ℤ} (ha : a ∈ S) {c : ℕ}
    (hc : c ≤ 1) (hab : (a - b).natAbs ≤ c) : b ∈ nbFinset S := by
  have h1 := hab.trans hc; rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le] at h1
  rcases (by omega : b = a + 1 ∨ b = a ∨ b = a - 1) with rfl | rfl | rfl
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

private lemma sum_nbFinset_one {S : Finset ℤ} {x : ℤ} (hx : x ∈ S) {c : ℕ} (hc : c ≤ 1) :
    (∑ y ∈ nbFinset S, if (x - y).natAbs ≤ c then (1 : ℝ) else 0) = ((2 * c + 1 : ℕ) : ℝ) := by
  have hsub : (nbFinset S).filter (fun y ↦ (x - y).natAbs ≤ c) = Finset.Icc (x - c) (x + c) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc, ← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    exact ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨mem_nbFinset_of_natAbs_le hx hc
      (by rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; omega), by omega⟩⟩
  rw [← Finset.sum_filter, hsub, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  norm_cast; omega

private lemma tsum_oneD_kernel_eq_finset_sum {K : ℝ → ℝ → ℝ} (hK0 : K 0 0 = 0)
    {u v : ℤ → ℝ} {S : Finset ℤ} (huS : ∀ x, u x ≠ 0 → x ∈ S) (hvS : ∀ y, v y ≠ 0 → y ∈ S)
    {c : ℕ} (hc : c ≤ 1) :
    (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c then K (u x) (v y) else 0) =
      ∑ x ∈ nbFinset S, ∑ y ∈ nbFinset S, if (x - y).natAbs ≤ c then K (u x) (v y) else 0 := by
  have hy_T (x : ℤ) : (∑' y : ℤ, if (x - y).natAbs ≤ c then K (u x) (v y) else 0) =
      ∑ y ∈ nbFinset S, if (x - y).natAbs ≤ c then K (u x) (v y) else 0 := by
    refine tsum_eq_sum (s := nbFinset S) fun y hy ↦ ?_; split_ifs with hxy
    · by_cases hx0 : u x = 0
      · simp [hx0, by_contra fun h ↦ hy (Finset.mem_union_left _
          (Finset.mem_union_left _ (hvS y h))), hK0]
      · exact False.elim (hy (mem_nbFinset_of_natAbs_le (huS x hx0) hc hxy))
    · rfl
  rw [tsum_eq_sum (s := nbFinset S) fun x hx ↦ ?_]
  · exact Finset.sum_congr rfl fun x _ ↦ hy_T x
  · have hux0 : u x = 0 := by_contra fun h ↦ hx
      (Finset.mem_union_left _ (Finset.mem_union_left _ (huS x h)))
    have hy0 (y : ℤ) : (if (x - y).natAbs ≤ c then K (u x) (v y) else 0) = 0 := by
      split_ifs with hxy
      · simp [hux0, by_contra fun h ↦ hx (mem_nbFinset_of_natAbs_le (hvS y h) hc
          (by rw [← Int.natAbs_neg, neg_sub]; exact hxy)), hK0]
      · rfl
    simp [hy0]

private lemma riesz_oneD_indicator_monotone {A : Finset ℤ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_mono : MonotoneOn φ (Set.Ici 0)) {g : ℤ → ℝ} (hg₀ : ∀ y, 0 ≤ g y)
    (hg_supp : (Function.support g).Finite) {c : ℕ} (hc : c ≤ 1) :
    ∑' x : ℤ, ∑' y : ℤ, (if (x - y).natAbs ≤ c ∧ x ∈ A then φ (g y) else 0) ≤
      ∑' x : ℤ, ∑' y : ℤ,
        (if (x - y).natAbs ≤ c ∧ x ∈ intFinsetRearr A then φ (intSchwarzRearr g y) else 0) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (g : ℤ → ℝ) (hg₀ : ∀ y, 0 ≤ g y) (hg_supp : (Function.support g).Finite),
      (hg_supp.toFinset.image g).card ≤ n →
      ∑' x : ℤ, ∑' y : ℤ, (if (x - y).natAbs ≤ c ∧ x ∈ A then φ (g y) else 0) ≤
      ∑' x : ℤ, ∑' y : ℤ,
        (if (x - y).natAbs ≤ c ∧ x ∈ intFinsetRearr A then φ (intSchwarzRearr g y) else 0) := by
    intro n; induction n with
    | zero =>
      intro g _ hg_supp hn
      have hg0 : g = 0 := funext fun y ↦ by
        by_contra hne; exact absurd (hn.trans_lt' (Finset.card_pos.2
          ⟨g y, Finset.mem_image_of_mem g (hg_supp.mem_toFinset.2 hne)⟩)) (lt_irrefl 0)
      subst hg0; simp [hφ0]
    | succ n ih =>
      intro g hg₀ hg_supp hn
      rcases (hg_supp.toFinset.image g).eq_empty_or_nonempty with hemp | hne
      · exact ih g hg₀ hg_supp (by rw [hemp, Finset.card_empty]; exact Nat.zero_le n)
      · have hg_fin : ∀ t : ℝ, 0 < t → {y | t < g y}.Finite :=
          fun _ ht ↦ hg_supp.subset fun _ h ↦ (ht.trans h).ne'
        obtain ⟨M₁, M₂, hM₂_nn, hM₂_lt, hg_cases, hg'_card⟩ := peel_top_value hg₀ hg_supp hne
        let g' : ℤ → ℝ := fun y ↦ min (g y) M₂
        have hg'_supp : (Function.support g').Finite := hg_supp.subset fun y hy ↦ by
          rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [g', h0, min_eq_left hM₂_nn]
        have hg'_card' : (hg'_supp.toFinset.image g').card ≤ n := by
          have hlt := hg'_card hg'_supp
          change (hg'_supp.toFinset.image g').card < (hg_supp.toFinset.image g).card at hlt; omega
        have hgs_cases (y : ℤ) : intSchwarzRearr g y = M₁ ∨ intSchwarzRearr g y ≤ M₂ := by
          rcases range_intSchwarzRearr_subset hg_fin ⟨y, rfl⟩ with h0 | ⟨z, hz⟩
          · exact Or.inr (h0 ▸ hM₂_nn)
          · exact hz ▸ hg_cases z
        let B := hg_supp.toFinset.filter (M₂ < g ·)
        have hsplit (X : Finset ℤ) (h : ℤ → ℝ) (hs : (Function.support h).Finite)
            (hc_h : ∀ y, h y = M₁ ∨ h y ≤ M₂) :
            (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c ∧ x ∈ X then φ (h y) else 0) =
              (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c ∧ x ∈ X then φ (min (h y) M₂) else 0) +
              (φ M₁ - φ M₂) * ∑ x ∈ X, ∑ y ∈ hs.toFinset.filter (M₂ < h ·),
                (if (x - y).natAbs ≤ c then (1 : ℝ) else 0) := by
          let S := X ∪ hs.toFinset
          have hred (v : ℤ → ℝ) (hvs : ∀ y, v y ≠ 0 → y ∈ hs.toFinset) :
              (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c ∧ x ∈ X then φ (v y) else 0) =
                ∑ x ∈ nbFinset S, ∑ y ∈ nbFinset S,
                  if (x - y).natAbs ≤ c ∧ x ∈ X then φ (v y) else 0 := by
            let indX : ℤ → ℝ := fun x ↦ if x ∈ X then 1 else 0
            have huS : ∀ x, indX x ≠ 0 → x ∈ S := fun x hx ↦
              Finset.mem_union_left _ (by by_contra hnx; simp [indX, hnx] at hx)
            have hK := tsum_oneD_kernel_eq_finset_sum (K := fun a b ↦ if a = 1 then φ b else 0)
              (by simp) huS (fun y hy ↦ Finset.mem_union_right _ (hvs y hy)) hc
            have hlhs (x y : ℤ) : (if (x - y).natAbs ≤ c then
                (if indX x = 1 then φ (v y) else 0) else 0) =
                (if (x - y).natAbs ≤ c ∧ x ∈ X then φ (v y) else 0) := by
              by_cases hx : x ∈ X <;> simp [indX, hx]
            simp_rw [hlhs] at hK; exact hK
          have hvs_min : ∀ y, min (h y) M₂ ≠ 0 → y ∈ hs.toFinset := fun y hy ↦
            hs.mem_toFinset.2 fun h0 ↦ hy (by simp [h0, min_eq_left hM₂_nn])
          rw [hred h (fun y hy ↦ hs.mem_toFinset.2 hy), hred (fun y ↦ min (h y) M₂) hvs_min]
          have hstep (x y : ℤ) : (if (x - y).natAbs ≤ c ∧ x ∈ X then φ (h y) else 0) =
              (if (x - y).natAbs ≤ c ∧ x ∈ X then φ (min (h y) M₂) else 0) +
              (φ M₁ - φ M₂) *
                (if x ∈ X ∧ y ∈ hs.toFinset.filter (M₂ < h ·) ∧ (x - y).natAbs ≤ c
                  then 1 else 0) := by
            rcases hc_h y with heq | hle
            · have hyf : y ∈ hs.toFinset.filter (M₂ < h ·) := Finset.mem_filter.2 ⟨hs.mem_toFinset.2
                (by rw [Function.mem_support, heq]; exact (lt_of_le_of_lt hM₂_nn hM₂_lt).ne'),
                heq ▸ hM₂_lt⟩
              by_cases hxy : (x - y).natAbs ≤ c <;> by_cases hx : x ∈ X <;>
                simp [hxy, hx, hyf, heq, min_eq_right hM₂_lt.le]
            · have hyf : y ∉ hs.toFinset.filter (M₂ < h ·) := by simp [hle.not_gt]
              by_cases hxy : (x - y).natAbs ≤ c <;> by_cases hx : x ∈ X <;>
                simp [hxy, hx, hyf, min_eq_left hle]
          simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
          have hX_sub : X ⊆ nbFinset S :=
            Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
          have hY_sub : hs.toFinset.filter (M₂ < h ·) ⊆ nbFinset S :=
            (Finset.filter_subset _ _).trans (Finset.subset_union_right.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))
          rw [← Finset.sum_subset hX_sub]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.sum_subset hY_sub]
            · exact Finset.sum_congr rfl fun y hy ↦ by simp [hx, hy]
            · intro y _ hy; simp [hy]
          · intro x _ hx; simp [hx]
        have hrew : (fun y ↦ min (intSchwarzRearr g y) M₂) = intSchwarzRearr g' :=
          (intSchwarzRearr_min_const hg_fin hM₂_nn).symm
        rw [hsplit A g hg_supp hg_cases,
          hsplit (intFinsetRearr A) (intSchwarzRearr g) (finite_support_intSchwarzRearr hg_supp)
            hgs_cases]
        simp_rw [congr_fun hrew]
        rw [finset_filter_lt_intSchwarzRearr hg_supp hM₂_nn]
        exact add_le_add (ih g' (fun y ↦ le_min (hg₀ y) hM₂_nn) hg'_supp hg'_card')
          (mul_le_mul_of_nonneg_left (riesz_rearrangement_oneD_indicator A B hc)
            (sub_nonneg.2 (hφ_mono hM₂_nn (hM₂_nn.trans hM₂_lt.le) hM₂_lt.le)))
  exact hmain _ g hg₀ hg_supp le_rfl

/-- 1D discrete Riesz rearrangement inequality for supermodular kernels `G` with `G 0 0 = 0` and
range `c ≤ 1`. -/
theorem riesz_rearrangement_oneD {G : ℝ → ℝ → ℝ} (hG_zero : G 0 0 = 0)
    (hG_super : ∀ s₁ s₂ t₁ t₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → 0 ≤ t₁ → t₁ ≤ t₂ →
      G s₁ t₂ + G s₂ t₁ ≤ G s₁ t₁ + G s₂ t₂)
    {f g : ℤ → ℝ} (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ y, 0 ≤ g y)
    (hf_supp : (Function.support f).Finite) (hg_supp : (Function.support g).Finite)
    {c : ℕ} (hc : c ≤ 1) :
    ∑' x : ℤ, ∑' y : ℤ, (if (x - y).natAbs ≤ c then G (f x) (g y) else 0) ≤
      ∑' x : ℤ, ∑' y : ℤ,
        (if (x - y).natAbs ≤ c then G (intSchwarzRearr f x) (intSchwarzRearr g y) else 0) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (f : ℤ → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf_supp : (Function.support f).Finite),
      (hf_supp.toFinset.image f).card ≤ n →
      ∑' x : ℤ, ∑' y : ℤ, (if (x - y).natAbs ≤ c then G (f x) (g y) else 0) ≤
      ∑' x : ℤ, ∑' y : ℤ,
        (if (x - y).natAbs ≤ c then G (intSchwarzRearr f x) (intSchwarzRearr g y) else 0) := by
    intro n; induction n with
    | zero =>
      intro f _ hf_supp hn
      have hf0 : f = 0 := funext fun x ↦ by
        by_contra hne; exact absurd (hn.trans_lt' (Finset.card_pos.2
          ⟨f x, Finset.mem_image_of_mem f (hf_supp.mem_toFinset.2 hne)⟩)) (lt_irrefl 0)
      subst hf0; simp only [intSchwarzRearr_zero, Pi.zero_apply]
      have h0 (v : ℤ → ℝ) (hvs : (Function.support v).Finite) :
          (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c then G 0 (v y) else 0) =
            ((2 * c + 1 : ℕ) : ℝ) * ∑' y : ℤ, G 0 (v y) := by
        let S := hvs.toFinset
        have hK := tsum_oneD_kernel_eq_finset_sum hG_zero (u := fun _ ↦ (0 : ℝ)) (v := v)
          (fun x hx ↦ absurd rfl hx) (fun y hy ↦ hvs.mem_toFinset.2 hy) hc
        rw [hK, Finset.sum_comm]
        have hS_sub : S ⊆ nbFinset S := Finset.subset_union_left.trans Finset.subset_union_left
        rw [← Finset.sum_subset hS_sub]
        · have heq : ∑ y ∈ S, ∑ x ∈ nbFinset S, (if (x - y).natAbs ≤ c then G 0 (v y) else 0) =
              ∑ y ∈ S, ((2 * c + 1 : ℕ) : ℝ) * G 0 (v y) := Finset.sum_congr rfl fun y hy ↦ by
            have hcomm : (∑ x ∈ nbFinset S, if (x - y).natAbs ≤ c then G 0 (v y) else 0) =
                (∑ x ∈ nbFinset S, if (y - x).natAbs ≤ c then (1 : ℝ) else 0) * G 0 (v y) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [← Int.natAbs_neg (x - y), neg_sub]; split_ifs <;> simp
            rw [hcomm, sum_nbFinset_one hy hc, mul_comm]
          rw [heq, ← Finset.mul_sum]; congr 1
          exact (tsum_eq_sum (s := S) fun y hy ↦ by
            have hy0 : v y = 0 := by_contra fun h ↦ hy (hvs.mem_toFinset.2 h)
            simp [hy0, hG_zero]).symm
        · intro y _ hy; have hy0 : v y = 0 := by_contra fun h ↦ hy (hvs.mem_toFinset.2 h)
          simp [hy0, hG_zero]
      rw [h0 g hg_supp, h0 (intSchwarzRearr g) (finite_support_intSchwarzRearr hg_supp),
        tsum_comp_intSchwarzRearr hg₀ hg_supp hG_zero]
    | succ n ih =>
      intro f hf₀ hf_supp hn
      rcases (hf_supp.toFinset.image f).eq_empty_or_nonempty with hemp | hne
      · exact ih f hf₀ hf_supp (by rw [hemp, Finset.card_empty]; exact Nat.zero_le n)
      · have hf_fin : ∀ t : ℝ, 0 < t → {x | t < f x}.Finite :=
          fun _ ht ↦ hf_supp.subset fun _ h ↦ (ht.trans h).ne'
        obtain ⟨M₁, M₂, hM₂_nn, hM₂_lt, hf_cases, hf'_card⟩ := peel_top_value hf₀ hf_supp hne
        have hM₁_pos : 0 < M₁ := lt_of_le_of_lt hM₂_nn hM₂_lt
        let f' : ℤ → ℝ := fun x ↦ min (f x) M₂
        have hf'_supp : (Function.support f').Finite := hf_supp.subset fun x hx ↦ by
          rw [Function.mem_support] at hx ⊢; intro h0; apply hx; simp [f', h0, min_eq_left hM₂_nn]
        have hf'_card' : (hf'_supp.toFinset.image f').card ≤ n := by
          have hlt := hf'_card hf'_supp
          change (hf'_supp.toFinset.image f').card < (hf_supp.toFinset.image f).card at hlt; omega
        have hfs_cases (x : ℤ) : intSchwarzRearr f x = M₁ ∨ intSchwarzRearr f x ≤ M₂ := by
          rcases range_intSchwarzRearr_subset hf_fin ⟨x, rfl⟩ with h0 | ⟨z, hz⟩
          · exact Or.inr (h0 ▸ hM₂_nn)
          · exact hz ▸ hf_cases z
        let H0 : ℝ := G M₁ 0 - G M₂ 0; let φ : ℝ → ℝ := fun t ↦ (G M₁ t - G M₂ t) - H0
        have hφ0 : φ 0 = 0 := by simp [φ, H0]
        have hφ_mono : MonotoneOn φ (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ ht ↦ by
          have hs := hG_super M₂ M₁ t₁ t₂ hM₂_nn hM₂_lt.le ht₁ ht; dsimp [φ]; linarith
        let A := hf_supp.toFinset.filter (M₂ < f ·)
        have hsplit_f (h k : ℤ → ℝ) (hs : (Function.support h).Finite)
            (hks : (Function.support k).Finite) (hc_h : ∀ x, h x = M₁ ∨ h x ≤ M₂) :
            (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c then G (h x) (k y) else 0) =
              (∑' x : ℤ, ∑' y : ℤ, if (x - y).natAbs ≤ c then G (min (h x) M₂) (k y) else 0) +
              (∑' x : ℤ, ∑' y : ℤ,
                if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then φ (k y) else 0) +
              H0 * ((2 * c + 1 : ℕ) : ℝ) * ((hs.toFinset.filter (M₂ < h ·)).card : ℝ) := by
          let S := hs.toFinset ∪ hks.toFinset
          have hhs_min : ∀ x, min (h x) M₂ ≠ 0 → x ∈ S := fun x hx ↦
            Finset.mem_union_left _
              (hs.mem_toFinset.2 fun h0 ↦ hx (by simp [h0, min_eq_left hM₂_nn]))
          rw [tsum_oneD_kernel_eq_finset_sum hG_zero
              (fun x hx ↦ Finset.mem_union_left _ (hs.mem_toFinset.2 hx))
              (fun y hy ↦ Finset.mem_union_right _ (hks.mem_toFinset.2 hy)) hc,
            tsum_oneD_kernel_eq_finset_sum hG_zero hhs_min
              (fun y hy ↦ Finset.mem_union_right _ (hks.mem_toFinset.2 hy)) hc]
          have hred_ind : (∑' x : ℤ, ∑' y : ℤ,
              if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then φ (k y) else 0) =
              ∑ x ∈ nbFinset S, ∑ y ∈ nbFinset S,
                if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then φ (k y) else 0 := by
            let indA : ℤ → ℝ := fun x ↦ if x ∈ hs.toFinset.filter (M₂ < h ·) then 1 else 0
            have huS : ∀ x, indA x ≠ 0 → x ∈ S := fun x hx ↦ by
              simp only [indA] at hx; split_ifs at hx with hm
              · exact Finset.mem_union_left _ (Finset.filter_subset _ _ hm)
              · exact False.elim (hx rfl)
            have hK := tsum_oneD_kernel_eq_finset_sum (K := fun a b ↦ if a = 1 then φ b else 0)
              (by simp) huS (fun y hy ↦ Finset.mem_union_right _ (hks.mem_toFinset.2 hy)) hc
            have hlhs (x y : ℤ) : (if (x - y).natAbs ≤ c then
                (if indA x = 1 then φ (k y) else 0) else 0) =
                if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then φ (k y) else 0 := by
              simp only [indA]; by_cases hx : x ∈ hs.toFinset.filter (M₂ < h ·) <;> simp [hx]
            simp_rw [hlhs] at hK; exact hK
          rw [hred_ind]
          have hA_sub : hs.toFinset.filter (M₂ < h ·) ⊆ nbFinset S :=
            (Finset.filter_subset _ _).trans (Finset.subset_union_left.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))
          have hH0_eq : H0 * ((2 * c + 1 : ℕ) : ℝ) * ((hs.toFinset.filter (M₂ < h ·)).card : ℝ) =
              ∑ x ∈ nbFinset S, ∑ y ∈ nbFinset S,
                if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then H0 else 0 := by
            rw [← Finset.sum_subset hA_sub]
            · have hy_sum (x : ℤ) (hx : x ∈ hs.toFinset.filter (M₂ < h ·)) :
                  (∑ y ∈ nbFinset S, if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·)
                    then H0 else 0) = H0 * ((2 * c + 1 : ℕ) : ℝ) := by
                have hmul : (∑ y ∈ nbFinset S,
                    if (x - y).natAbs ≤ c ∧ x ∈ hs.toFinset.filter (M₂ < h ·) then H0 else 0) =
                    (∑ y ∈ nbFinset S, if (x - y).natAbs ≤ c then (1 : ℝ) else 0) * H0 := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun y _ ↦
                    by by_cases hxy : (x - y).natAbs ≤ c <;> simp [hx, hxy]
                rw [hmul, sum_nbFinset_one (Finset.mem_union_left _ (Finset.mem_filter.1 hx).1) hc,
                  mul_comm]
              rw [Finset.sum_congr rfl hy_sum, Finset.sum_const, nsmul_eq_mul, mul_comm]
            · intro x _ hx; simp [hx]
          rw [hH0_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rcases hc_h x with heq | hle
          · have hxm : x ∈ hs.toFinset.filter (M₂ < h ·) :=
              Finset.mem_filter.2 ⟨hs.mem_toFinset.2
                (by rw [Function.mem_support, heq]; exact hM₁_pos.ne'), heq ▸ hM₂_lt⟩
            by_cases hxy : (x - y).natAbs ≤ c <;>
              simp [hxy, hxm, heq, min_eq_right hM₂_lt.le, φ, H0]; ring
          · have hxn : x ∉ hs.toFinset.filter (M₂ < h ·) := by simp [hle.not_gt]
            by_cases hxy : (x - y).natAbs ≤ c <;> simp [hxy, hxn, min_eq_left hle]
        have hrew : (fun x ↦ min (intSchwarzRearr f x) M₂) = intSchwarzRearr f' :=
          (intSchwarzRearr_min_const hf_fin hM₂_nn).symm
        rw [hsplit_f f g hf_supp hg_supp hf_cases,
          hsplit_f (intSchwarzRearr f) (intSchwarzRearr g) (finite_support_intSchwarzRearr hf_supp)
            (finite_support_intSchwarzRearr hg_supp) hfs_cases]
        simp_rw [congr_fun hrew]
        rw [finset_filter_lt_intSchwarzRearr hf_supp hM₂_nn, card_intFinsetRearr]
        refine add_le_add
          (add_le_add (ih f' (fun x ↦ le_min (hf₀ x) hM₂_nn) hf'_supp hf'_card') ?_) le_rfl
        simpa only [A, Finset.mem_filter, hf_supp.mem_toFinset] using
          riesz_oneD_indicator_monotone (A := A) hφ0 hφ_mono hg₀ hg_supp hc
  exact hmain _ f hf₀ hf_supp le_rfl

end RieszOneD

/-! ### 3. Lattice Riesz and convex Pólya–Szegő inequalities -/

section LatticeRiesz

private def rieszFiberEquiv {N : ℕ} (i : Fin N) :
    (Fin N → ℤ) ≃ ({z : Fin N → ℤ // z i = 0} × ℤ) where
  toFun x := (⟨Function.update x i 0, Function.update_self i 0 x⟩, x i)
  invFun p := Function.update p.1.val i p.2
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv p := by
    rcases p with ⟨⟨y, hy⟩, k⟩; ext j
    · by_cases hj : j = i <;> simp [hj, hy]
    · simp

/-- Discrete Riesz rearrangement inequality on `ℤ^N` (Hajaiej–Han–Hua Thm. 5.7'):
for supermodular `G : ℝ → ℝ → ℝ` with `G 0 0 = 0` and nonnegative finitely supported `u, v`,
`∑' x, ∑' y, (if intL1Dist x y ≤ 1 then G (u x) (v y) else 0)` does not decrease under
`DiscreteSobolev.latticeSchwarzRearr`. -/
theorem riesz_rearrangement_lattice {N : ℕ} {G : ℝ → ℝ → ℝ} (hG_zero : G 0 0 = 0)
    (hG_super : ∀ s₁ s₂ t₁ t₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → 0 ≤ t₁ → t₁ ≤ t₂ →
      G s₁ t₂ + G s₂ t₁ ≤ G s₁ t₁ + G s₂ t₂)
    {u v : (Fin N → ℤ) → ℝ} (hu₀ : ∀ x, 0 ≤ u x) (hv₀ : ∀ y, 0 ≤ v y)
    (hu_supp : (Function.support u).Finite) (hv_supp : (Function.support v).Finite) :
    ∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ,
      (if Combinatorics.Grid.intL1Dist x y ≤ 1 then G (u x) (v y) else 0) ≤
      ∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ,
        (if Combinatorics.Grid.intL1Dist x y ≤ 1 then
          G (latticeSchwarzRearr N u x) (latticeSchwarzRearr N v y) else 0) := by
  classical
  let P (u₀ v₀ : (Fin N → ℤ) → ℝ) : Prop :=
    (∀ x, 0 ≤ u₀ x) ∧ (∀ y, 0 ≤ v₀ y) ∧
      (Function.support u₀).Finite ∧ (Function.support v₀).Finite ∧
      (∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ,
        (if Combinatorics.Grid.intL1Dist x y ≤ 1 then G (u x) (v y) else 0) ≤
       ∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ,
        (if Combinatorics.Grid.intL1Dist x y ≤ 1 then G (u₀ x) (v₀ y) else 0))
  suffices h : P (latticeSchwarzRearr N u) (latticeSchwarzRearr N v) from h.2.2.2.2
  refine latticeSchwarzRearr_pair_induction P (fun i u₀ v₀ ⟨hu0, hv0, hus, hvs, hle⟩ ↦ ?_)
    ⟨hu₀, hv₀, hu_supp, hv_supp, le_rfl⟩
  refine ⟨fun _ ↦ fiberRearr_nonneg _ _ _, fun _ ↦ fiberRearr_nonneg _ _ _,
    finite_support_fiberRearr i hus, finite_support_fiberRearr i hvs, hle.trans ?_⟩
  let dperp (x' y' : {z : Fin N → ℤ // z i = 0}) : ℕ :=
    ∑ j ∈ Finset.univ.erase i, (x'.val j - y'.val j).natAbs
  have hdist_split (x' y' : {z : Fin N → ℤ // z i = 0}) (a b : ℤ) :
      Combinatorics.Grid.intL1Dist (Function.update x'.val i a) (Function.update y'.val i b) =
        dperp x' y' + (a - b).natAbs := by
    rw [Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Pi.sub_apply, Function.update_self]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  let F_pair (h k : (Fin N → ℤ) → ℝ) (p : (Fin N → ℤ) × (Fin N → ℤ)) : ℝ :=
    if Combinatorics.Grid.intL1Dist p.1 p.2 ≤ 1 then G (h p.1) (k p.2) else 0
  have hsupp_pair (h k : (Fin N → ℤ) → ℝ) (hhs : (Function.support h).Finite)
      (hks : (Function.support k).Finite) : Summable (F_pair h k) := by
    let S := hhs.toFinset ∪ hks.toFinset; let T := S ∪ S.biUnion SimpleGraph.intLatticeNeighbors
    refine summable_of_ne_finset_zero (s := T ×ˢ T) fun ⟨x, y⟩ hxy_not ↦ ?_
    dsimp only [F_pair]; split_ifs with hxy
    · by_contra hne
      have hx_or_y : x ∈ S ∨ y ∈ S := by
        by_contra! hnot
        simp [by_contra fun hh0 ↦ hnot.1 (Finset.mem_union_left _ (hhs.mem_toFinset.2 hh0)),
          by_contra fun hk0 ↦ hnot.2 (Finset.mem_union_right _ (hks.mem_toFinset.2 hk0)), hG_zero]
          at hne
      have hnb (a b : Fin N → ℤ) (haS : a ∈ S)
          (hab : Combinatorics.Grid.intL1Dist a b ≤ 1) : b ∈ T := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hab with h0 | h1
        · rw [Combinatorics.Grid.intL1Dist_eq_zero_iff] at h0
          exact h0 ▸ Finset.mem_union_left _ haS
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, haS,
            SimpleGraph.mem_intLatticeNeighbors.2
              (SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.2 h1)⟩)
      rcases hx_or_y with hxS | hyS
      · exact hxy_not (Finset.mem_product.2 ⟨Finset.mem_union_left _ hxS, hnb x y hxS hxy⟩)
      · exact hxy_not (Finset.mem_product.2
          ⟨hnb y x hyS (by rwa [Combinatorics.Grid.intL1Dist_comm]), Finset.mem_union_left _ hyS⟩)
    · rfl
  let E : ((Fin N → ℤ) × (Fin N → ℤ)) ≃
      (({z : Fin N → ℤ // z i = 0} × {z : Fin N → ℤ // z i = 0}) × (ℤ × ℤ)) :=
    (Equiv.prodCongr (rieszFiberEquiv i) (rieszFiberEquiv i)).trans (Equiv.prodProdProdComm _ _ _ _)
  have hsplit (h k : (Fin N → ℤ) → ℝ) (hs : Summable (F_pair h k)) :
      (∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ, F_pair h k (x, y)) =
        ∑' p : {z : Fin N → ℤ // z i = 0} × {z : Fin N → ℤ // z i = 0}, ∑' a : ℤ, ∑' b : ℤ,
          if dperp p.1 p.2 + (a - b).natAbs ≤ 1 then
            G (h (Function.update p.1.val i a)) (k (Function.update p.2.val i b)) else 0 := by
    have hsumm_E : Summable (fun q ↦ F_pair h k (E.symm q)) := E.symm.summable_iff.2 hs
    have hfib (p) : Summable (fun ab : ℤ × ℤ ↦ F_pair h k (E.symm (p, ab))) :=
      hsumm_E.comp_injective (Prod.mk_right_injective p)
    rw [← hs.tsum_prod' (fun x ↦ hs.comp_injective (Prod.mk_right_injective x)),
      ← E.symm.tsum_eq (F_pair h k), hsumm_E.tsum_prod' hfib]
    refine tsum_congr fun p ↦ ?_
    rw [(hfib p).tsum_prod' (fun a ↦ (hfib p).comp_injective (Prod.mk_right_injective a))]
    exact tsum_congr fun a ↦ tsum_congr fun b ↦ by simp [F_pair, E, rieszFiberEquiv, hdist_split]
  have houter (h k : (Fin N → ℤ) → ℝ) (hs : Summable (F_pair h k)) :
      Summable (fun p : {z : Fin N → ℤ // z i = 0} × {z : Fin N → ℤ // z i = 0} ↦
        ∑' a : ℤ, ∑' b : ℤ, if dperp p.1 p.2 + (a - b).natAbs ≤ 1 then
          G (h (Function.update p.1.val i a)) (k (Function.update p.2.val i b)) else 0) := by
    have hsumm_E : Summable (fun q ↦ F_pair h k (E.symm q)) := E.symm.summable_iff.2 hs
    have hfib (p) : Summable (fun ab : ℤ × ℤ ↦ F_pair h k (E.symm (p, ab))) :=
      hsumm_E.comp_injective (Prod.mk_right_injective p)
    refine ((hsumm_E.hasSum.prod_fiberwise fun p ↦ (hfib p).hasSum).summable).congr fun p ↦ ?_
    rw [(hfib p).tsum_prod' (fun a ↦ (hfib p).comp_injective (Prod.mk_right_injective a))]
    exact tsum_congr fun a ↦ tsum_congr fun b ↦ by simp [F_pair, E, rieszFiberEquiv, hdist_split]
  have hS0 := hsupp_pair u₀ v₀ hus hvs
  have hS1 := hsupp_pair (fiberRearr i u₀) (fiberRearr i v₀) (finite_support_fiberRearr i hus)
    (finite_support_fiberRearr i hvs)
  change (∑' x, ∑' y, F_pair u₀ v₀ (x, y)) ≤
    ∑' x, ∑' y, F_pair (fiberRearr i u₀) (fiberRearr i v₀) (x, y)
  rw [hsplit u₀ v₀ hS0, hsplit (fiberRearr i u₀) (fiberRearr i v₀) hS1]
  refine (houter u₀ v₀ hS0).tsum_le_tsum (fun p ↦ ?_)
    (houter (fiberRearr i u₀) (fiberRearr i v₀) hS1)
  by_cases hd : dperp p.1 p.2 ≤ 1
  · have heq_cond (a b : ℤ) : (dperp p.1 p.2 + (a - b).natAbs ≤ 1) ↔
        ((a - b).natAbs ≤ 1 - dperp p.1 p.2) := by omega
    simp_rw [heq_cond]
    have hinj (x : Fin N → ℤ) : Set.InjOn (Function.update x i) (Set.univ : Set ℤ) :=
      fun _ _ _ _ hab ↦ by simpa using congr_fun hab i
    have h1d := riesz_rearrangement_oneD hG_zero hG_super
      (f := fun a ↦ u₀ (Function.update p.1.val i a)) (g :=
          fun b ↦ v₀ (Function.update p.2.val i b))
      (fun a ↦ hu0 _) (fun b ↦ hv0 _)
      (hus.preimage ((hinj p.1.val).mono (Set.subset_univ _)))
      (hvs.preimage ((hinj p.2.val).mono (Set.subset_univ _)))
      (c := 1 - dperp p.1 p.2) (Nat.sub_le 1 (dperp p.1 p.2))
    have hfib_u (a : ℤ) : fiberRearr i u₀ (Function.update p.1.val i a) =
        intSchwarzRearr (fun k ↦ u₀ (Function.update p.1.val i k)) a := by
      rw [fiberRearr_def, Function.update_self]; congr 1; ext m; rw [Function.update_idem]
    have hfib_v (b : ℤ) : fiberRearr i v₀ (Function.update p.2.val i b) =
        intSchwarzRearr (fun k ↦ v₀ (Function.update p.2.val i k)) b := by
      rw [fiberRearr_def, Function.update_self]; congr 1; ext m; rw [Function.update_idem]
    simpa only [hfib_u, hfib_v] using h1d
  · have hfalse (a b : ℤ) : ¬ dperp p.1 p.2 + (a - b).natAbs ≤ 1 := by omega
    simp [hfalse]

/-- Convex discrete Pólya–Szegő inequality on `ℤ^N` (Hajaiej–Han–Hua Prop. 5.4(ii) + Thm. 5.7'):
for convex monotone `F` on `[0, ∞)` with `F 0 = 0` and nonnegative finitely supported `u`,
`∑' x, ∑ y ∈ intLatticeNeighbors x, F |u* y - u* x| ≤`
`∑' x, ∑ y ∈ intLatticeNeighbors x, F |u y - u x|`. -/
theorem polya_szego_lattice_convex {N : ℕ} {F : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) F) (hmono : MonotoneOn F (Set.Ici 0)) (hF₀ : F 0 = 0)
    {u : (Fin N → ℤ) → ℝ} (hu₀ : ∀ x, 0 ≤ u x) (hu_supp : (Function.support u).Finite) :
    ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      F |latticeSchwarzRearr N u y - latticeSchwarzRearr N u x| ≤
      ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |u y - u x| := by
  let G : ℝ → ℝ → ℝ := fun s t ↦ -F |s - t|
  have hG0 : G 0 0 = 0 := by simp [G, hF₀]
  have hriesz := riesz_rearrangement_lattice hG0 (supermodular_neg_comp_abs_sub hconv hmono)
    hu₀ hu₀ hu_supp hu_supp
  have heq_sum (w : (Fin N → ℤ) → ℝ) :
      (∑' x : Fin N → ℤ, ∑' y : Fin N → ℤ,
        if Combinatorics.Grid.intL1Dist x y ≤ 1 then G (w x) (w y) else 0) =
        - ∑' x : Fin N → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |w y - w x| := by
    rw [← tsum_neg]; refine tsum_congr fun x ↦ ?_
    have hy_eq : (∑' y : Fin N → ℤ,
        if Combinatorics.Grid.intL1Dist x y ≤ 1 then G (w x) (w y) else 0) =
        ∑ y ∈ insert x (SimpleGraph.intLatticeNeighbors x), G (w x) (w y) := by
      refine (tsum_eq_sum (s := insert x (SimpleGraph.intLatticeNeighbors x)) fun y hy ↦ ?_).trans
        (Finset.sum_congr rfl fun y hy ↦ ?_)
      · have hnot : ¬ Combinatorics.Grid.intL1Dist x y ≤ 1 := fun hle ↦ hy (by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
          · rw [Combinatorics.Grid.intL1Dist_eq_zero_iff] at h0
            exact h0 ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (SimpleGraph.mem_intLatticeNeighbors.2
              (SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.2 h1)))
        simp [hnot]
      · have hle : Combinatorics.Grid.intL1Dist x y ≤ 1 := by
          rcases Finset.mem_insert.1 hy with rfl | hy
          · simp
          · exact (SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.1
              (SimpleGraph.mem_intLatticeNeighbors.1 hy)).le
        simp [hle]
    have hx_notMem : x ∉ SimpleGraph.intLatticeNeighbors x := fun hmem ↦ by
      have h1 := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.1
        (SimpleGraph.mem_intLatticeNeighbors.1 hmem)
      simp at h1
    rw [hy_eq, Finset.sum_insert hx_notMem]
    have hdiag : G (w x) (w x) = 0 := by simp [G, hF₀]
    rw [hdiag, zero_add, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by dsimp [G]; rw [abs_sub_comm]
  rw [heq_sum u, heq_sum (latticeSchwarzRearr N u), neg_le_neg_iff] at hriesz
  exact hriesz

/-- Concrete non-vacuity witness for `DiscreteSobolev.polya_szego_lattice_convex` on `ℤ^1` with
`F s = s ^ 2` and `u = 1_{0, 2}`: `u* = 1_{0, 1}` strictly reduces the edge energy from `8` to
`4`. -/
theorem polya_szego_lattice_convex_witness :
    let F : ℝ → ℝ := fun s ↦ s ^ 2
    let u : (Fin 1 → ℤ) → ℝ := fun x ↦ if x 0 = 0 ∨ x 0 = 2 then 1 else 0
    (∀ x, latticeSchwarzRearr 1 u x = if x 0 = 0 ∨ x 0 = 1 then 1 else 0) ∧
    (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      F |latticeSchwarzRearr 1 u y - latticeSchwarzRearr 1 u x|) = 4 ∧
    (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |u y - u x|) = 8 ∧
    (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      F |latticeSchwarzRearr 1 u y - latticeSchwarzRearr 1 u x|) <
      ∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |u y - u x| := by
  intro F u
  have hrearr : ∀ x : Fin 1 → ℤ,
      latticeSchwarzRearr 1 u x = if x 0 = 0 ∨ x 0 = 1 then 1 else 0 := by
    intro x
    have hstep : latticeSchwarzRearr 1 u x =
        intSchwarzRearr (fun k : ℤ ↦ if k = 0 ∨ k = 2 then 1 else 0) (x 0) := by
      have h1 : latticeSchwarzRearr 1 u x = fiberRearr (0 : Fin 1) u x := rfl
      rw [h1, fiberRearr_def]
      simp only [u, Function.update_self]
    rw [hstep]
    let g : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = 2 then 1 else 0
    have hg_fin : ∀ t : ℝ, 0 < t → {y : ℤ | t < g y}.Finite := by
      intro t ht
      refine ({(0 : ℤ), 2} : Set ℤ).toFinite.subset fun y hy ↦ ?_
      simp only [Set.mem_ofPred_eq, g] at hy
      split_ifs at hy with h
      · exact h
      · linarith
    have hcard : ∀ t : ℝ, 0 < t →
        {y : ℤ | t < g y}.ncard = if t < 1 then 2 else 0 := by
      intro t ht
      split_ifs with ht1
      · have hset : {y : ℤ | t < g y} = ({(0 : ℤ), 2} : Set ℤ) := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, g]
          split_ifs with h <;> constructor <;> intro hy
          · exact h
          · exact ht1
          · linarith
          · exact False.elim (h hy)
        rw [hset, Set.ncard_pair (by decide : (0 : ℤ) ≠ 2)]
      · have hset : {y : ℤ | t < g y} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, g]
          split_ifs <;> linarith
        rw [hset, Set.ncard_empty]
    have hrank_lt : ∀ k : ℤ, intSpiralRank k < 2 ↔ k = 0 ∨ k = 1 := by
      intro k
      constructor
      · intro hlt
        have hcases : intSpiralRank k = 0 ∨ intSpiralRank k = 1 := by omega
        rcases hcases with h0 | h1
        · left
          have := congrArg intSpiralEquiv h0
          simpa [intSpiralRank_def] using this
        · right
          have := congrArg intSpiralEquiv h1
          simpa [intSpiralRank_def, intSpiralEquiv_def] using this
      · rintro (rfl | rfl)
        · rw [intSpiralRank_zero]; omega
        · have h1 : intSpiralRank 1 = 1 := by
            rw [intSpiralRank_def, Equiv.symm_apply_eq]; simp [intSpiralEquiv_def]
          omega
    split_ifs with hx
    · refine le_antisymm ?_ ?_
      · by_contra hgt
        push Not at hgt
        have hlt := (lt_intSchwarzRearr_iff hg_fin zero_lt_one (x 0)).1 hgt
        rw [hcard 1 zero_lt_one] at hlt
        simp at hlt
      · refine le_of_forall_lt fun s hs ↦ ?_
        by_cases hs0 : 0 < s
        · rw [lt_intSchwarzRearr_iff hg_fin hs0 (x 0), hcard s hs0]
          simp only [hs, ↓reduceIte]
          exact (hrank_lt (x 0)).2 hx
        · have hhalf : (1 / 2 : ℝ) < intSchwarzRearr g (x 0) := by
            rw [lt_intSchwarzRearr_iff hg_fin (by norm_num : (0 : ℝ) < 1 / 2) (x 0),
              hcard (1 / 2) (by norm_num)]
            simp only [show (1 / 2 : ℝ) < 1 by norm_num, ↓reduceIte]
            exact (hrank_lt (x 0)).2 hx
          have hs_le : s ≤ 0 := not_lt.1 hs0
          exact lt_trans (by linarith) hhalf
    · refine le_antisymm ?_ (intSchwarzRearr_nonneg g (x 0))
      by_contra hpos
      push Not at hpos
      have hmid : (0 : ℝ) < intSchwarzRearr g (x 0) / 2 := half_pos hpos
      have hlt := (lt_intSchwarzRearr_iff hg_fin hmid (x 0)).1 (half_lt_self hpos)
      rw [hcard _ hmid] at hlt
      split_ifs at hlt with h1
      · exact hx ((hrank_lt (x 0)).1 hlt)
      · omega
  have hnbr1 : ∀ (x : Fin 1 → ℤ) (h : (Fin 1 → ℤ) → ℝ),
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, h y =
        h (fun _ ↦ x 0 + 1) + h (fun _ ↦ x 0 - 1) := by
    intro x h
    have hset : SimpleGraph.intLatticeNeighbors x =
        {fun _ ↦ x 0 + 1, fun _ ↦ x 0 - 1} := by
      ext y
      simp only [SimpleGraph.mem_intLatticeNeighbors,
        SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Pi.sub_apply,
        Finset.mem_insert, Finset.mem_singleton]
      rw [Fin.sum_univ_one]
      constructor
      · intro h1
        have hcases : x 0 - y 0 = 1 ∨ x 0 - y 0 = -1 := by omega
        rcases hcases with hpos | hneg
        · right; ext i; rw [Fin.eq_zero i]; omega
        · left; ext i; rw [Fin.eq_zero i]; omega
      · rintro (rfl | rfl)
        · simp only [sub_add_cancel_left, Int.natAbs_neg, Int.natAbs_one]
        · simp only [sub_sub_cancel, Int.natAbs_one]
    have hne : (fun _ : Fin 1 ↦ x 0 + 1) ≠ (fun _ : Fin 1 ↦ x 0 - 1) := by
      intro heq
      have := congrFun heq 0
      omega
    rw [hset, Finset.sum_pair hne]
  have hsum_box : ∀ (v : (Fin 1 → ℤ) → ℝ),
      (∀ x : Fin 1 → ℤ, x 0 < 0 ∨ 2 < x 0 → v x = 0) →
      (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |v y - v x|) =
        ∑ k ∈ ({(-1 : ℤ), 0, 1, 2, 3} : Finset ℤ),
          (F |v (fun _ ↦ k + 1) - v (fun _ ↦ k)| +
            F |v (fun _ ↦ k - 1) - v (fun _ ↦ k)|) := by
    intro v hv0
    let S : Finset (Fin 1 → ℤ) :=
      ({(-1 : ℤ), 0, 1, 2, 3} : Finset ℤ).image (fun k _ ↦ k)
    have htsum :
        (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |v y - v x|) =
          ∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |v y - v x| := by
      refine tsum_eq_sum fun x hx ↦ ?_
      rw [hnbr1]
      have hx_out : x 0 < -1 ∨ 3 < x 0 := by
        by_contra h
        push Not at h
        apply hx
        refine Finset.mem_image.2 ⟨x 0, ?_, by ext i; rw [Fin.eq_zero i]⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hvx : v x = 0 := hv0 x (by omega)
      have hv1 : v (fun _ ↦ x 0 + 1) = 0 := hv0 _ (by omega)
      have hv2 : v (fun _ ↦ x 0 - 1) = 0 := hv0 _ (by omega)
      simp [F, hvx, hv1, hv2]
    rw [htsum, Finset.sum_image (fun a _ b _ hab ↦ congrFun hab 0)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hnbr1]
  have hE_rearr :
      (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        F |latticeSchwarzRearr 1 u y - latticeSchwarzRearr 1 u x|) = 4 := by
    have hcongr :
        (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          F |latticeSchwarzRearr 1 u y - latticeSchwarzRearr 1 u x|) =
        ∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          F |(if y 0 = 0 ∨ y 0 = 1 then (1 : ℝ) else 0) -
              (if x 0 = 0 ∨ x 0 = 1 then 1 else 0)| := by
      congr 1; ext x; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hrearr y, hrearr x]
    rw [hcongr, hsum_box (fun x ↦ if x 0 = 0 ∨ x 0 = 1 then 1 else 0) (fun x hx ↦ by
      simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_or]; omega)]
    norm_num [F]
  have hE_u :
      (∑' x : Fin 1 → ℤ, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |u y - u x|) = 8 := by
    rw [hsum_box u (fun x hx ↦ by
      simp only [u, ite_eq_right_iff, one_ne_zero, imp_false, not_or]; omega)]
    norm_num [F, u]
  exact ⟨hrearr, hE_rearr, hE_u, by rw [hE_rearr, hE_u]; norm_num⟩

end LatticeRiesz

end DiscreteSobolev
