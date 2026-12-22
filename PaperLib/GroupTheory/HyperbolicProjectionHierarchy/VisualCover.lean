module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.Basic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.UltrametricTree

/-!
# Bell–Fujiwara Colored Covers for Tight-Geodesic Graphs

This module proves that the Gromov visual chain metric `SimpleGraph.visualDist` of any graph with a
Bowditch tight-geodesic family admits uniformly bounded, separated, positive-Lebesgue-number
`m`-colored coverings at every scale `s ∈ (0, 1]`.

1. `SimpleGraph.HasColoredCovers`: uniform multi-scale `m`-colored covering predicate on `(V, ρ)`.
2. `SimpleGraph.barycentric_coloring`: turns any bounded-multiplicity (`≤ M₀`) bounded-diameter
   cover with positive Lebesgue number on a subset `X ⊆ V` into an `M₀`-colored separated cover
   with explicit constants via barycentric coordinates and finset pigeonhole (no local finiteness
   or countability required).
3. `SimpleGraph.exists_hasColoredCovers_of_isTightGeodesicFamily`: applies Bowditch tubular slice
   finiteness and geodesic fellow-traveling on spheres of radius `r₀ = R - K`, combined with
   barycentric coloring on `{x | R ≤ G.dist o x}` and singletons on `{x | G.dist o x < R}`
   to construct multi-scale colored covers.

## Main declarations

- `SimpleGraph.HasColoredCovers`: uniform multi-scale `m`-colored covering predicate.
- `SimpleGraph.barycentric_coloring`: barycentric coloring turning a bounded-multiplicity cover
  into pairwise separated bounded-diameter color classes with positive Lebesgue number.
- `SimpleGraph.exists_hasColoredCovers_of_isTightGeodesicFamily`: multi-scale colored covers of
  the Gromov visual chain metric for every Bowditch tight-geodesic graph.
-/

@[expose] public section

open Set

namespace SimpleGraph

universe u

/-- A uniform multi-scale `m`-colored covering system on `(V, ρ)` valid at all scales
`s ∈ (0, 1]`. -/
structure HasColoredCovers {V : Type u} (ρ : V → V → ℝ) (m : ℕ) (D lam lam' : ℝ) :
    Prop where
  /-- Positive number of colors. -/
  m_pos : 0 < m
  /-- Diameter constant is at least `1`. -/
  D_ge_one : 1 ≤ D
  /-- Positive color-separation constant. -/
  lam_pos : 0 < lam
  /-- Positive Lebesgue-number constant. -/
  lam'_pos : 0 < lam'
  /-- Existence of an `m`-colored cover at every scale `s ∈ (0, 1]`. -/
  exists_cover : ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∃ U : Fin m → Set (Set V),
      (∀ c W, W ∈ U c → W.Nonempty ∧ ∀ a ∈ W, ∀ b ∈ W, ρ a b ≤ D * s) ∧
      (∀ c W₁, W₁ ∈ U c → ∀ W₂, W₂ ∈ U c → W₁ ≠ W₂ →
        ∀ a ∈ W₁, ∀ b ∈ W₂, lam * s ≤ ρ a b) ∧
      (∀ x : V, ∃ c W, W ∈ U c ∧ ∀ z : V, ρ x z < lam' * s → z ∈ W)

section BarycentricColoring

/-- Finset pigeonhole gap lemma: given a nonempty finset `S` of cardinality `≤ M₀` and
nonnegative weights `f` summing to `1` on `S` (and vanishing outside `S`), there exists a
nonempty subset `σ ⊆ S` whose minimum weight exceeds every weight outside `σ` by at least
`1 / (M₀ * (M₀ + 2))`. -/
private lemma exists_gap_subset {ι : Type*} {M₀ : ℕ} (hM₀ : 1 ≤ M₀)
    {S : Finset ι} (hS_ne : S.Nonempty) (hS_card : S.card ≤ M₀) {f : ι → ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hf_zero : ∀ i, i ∉ S → f i = 0)
    (hf_sum : ∑ i ∈ S, f i = 1) :
    ∃ σ : Finset ι, σ.Nonempty ∧ σ.card ≤ M₀ ∧
      (∀ i ∈ σ, (1 : ℝ) / ((M₀ : ℝ) * ((M₀ : ℝ) + 2)) < f i) ∧
      (∀ i ∈ σ, ∀ j, j ∉ σ →
        f j + (1 : ℝ) / ((M₀ : ℝ) * ((M₀ : ℝ) + 2)) < f i) := by
  classical
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM₀2_pos : (0 : ℝ) < (M₀ : ℝ) + 2 := by positivity
  set gap : ℝ := 1 / ((M₀ : ℝ) * ((M₀ : ℝ) + 2))
  have hgap_pos : 0 < gap := by positivity
  obtain ⟨i_max, hi_max_mem, hi_max_ge⟩ := Finset.exists_max_image S f hS_ne
  have hmax_ge : (1 : ℝ) / (M₀ : ℝ) ≤ f i_max := by
    have hsum_le : (1 : ℝ) ≤ (S.card : ℝ) * f i_max := by
      rw [← hf_sum]
      calc ∑ i ∈ S, f i
          ≤ ∑ _i ∈ S, f i_max := Finset.sum_le_sum fun i hi ↦ hi_max_ge i hi
        _ = (S.card : ℝ) * f i_max := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hS_card
    have hmax_nonneg : 0 ≤ f i_max := hf_nonneg i_max
    rw [div_le_iff₀ hM₀_pos]
    nlinarith
  let bucket : ι → ℕ := fun i ↦ Nat.ceil (f i / gap) - 1
  have hnot_surj : ∃ r ∈ Finset.range (M₀ + 1), ∀ i ∈ S,
      ¬ ((r : ℝ) * gap < f i ∧ f i ≤ ((r : ℝ) + 1) * gap) := by
    by_contra hall
    push Not at hall
    let img := S.image bucket
    have hsub : Finset.range (M₀ + 1) ⊆ img := by
      intro r hr
      obtain ⟨i, hiS, hlo, hhi⟩ := hall r hr
      refine Finset.mem_image.mpr ⟨i, hiS, ?_⟩
      have hdiv_lo : (r : ℝ) < f i / gap := (lt_div_iff₀ hgap_pos).mpr hlo
      have hdiv_hi : f i / gap ≤ (r : ℝ) + 1 := (div_le_iff₀ hgap_pos).mpr hhi
      have hceil_le : Nat.ceil (f i / gap) ≤ r + 1 :=
        Nat.ceil_le.mpr (by push_cast; exact hdiv_hi)
      have hceil_gt : r < Nat.ceil (f i / gap) := by
        exact_mod_cast (hdiv_lo.trans_le (Nat.le_ceil _))
      have hceil_eq : Nat.ceil (f i / gap) = r + 1 := by omega
      simp only [bucket, hceil_eq, Nat.add_sub_cancel]
    have hcard1 : M₀ + 1 ≤ img.card := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hcard2 : img.card ≤ S.card := Finset.card_image_le
    omega
  obtain ⟨r, hr_mem, hr_empty⟩ := hnot_surj
  have hr_le : r ≤ M₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
  let σ : Finset ι := S.filter (fun i ↦ ((r : ℝ) + 1) * gap < f i)
  have hi_max_in : i_max ∈ σ := by
    refine Finset.mem_filter.mpr ⟨hi_max_mem, ?_⟩
    have hr1_lt : ((r : ℝ) + 1) * gap < 1 / (M₀ : ℝ) := by
      have hr_cast : (r : ℝ) + 1 ≤ (M₀ : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hr_le 1
      have h1 : ((r : ℝ) + 1) * gap ≤ ((M₀ : ℝ) + 1) * gap :=
        mul_le_mul_of_nonneg_right hr_cast hgap_pos.le
      have h2 : ((M₀ : ℝ) + 1) * gap < 1 / (M₀ : ℝ) := by
        simp only [gap]
        rw [mul_one_div, div_lt_div_iff₀ (mul_pos hM₀_pos hM₀2_pos) hM₀_pos]
        nlinarith
      exact h1.trans_lt h2
    exact hr1_lt.trans_le hmax_ge
  refine ⟨σ, ⟨i_max, hi_max_in⟩, (Finset.card_filter_le _ _).trans hS_card, ?_, ?_⟩
  · intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  · intro i hi j hj
    have hi_gt : ((r : ℝ) + 1) * gap < f i := (Finset.mem_filter.mp hi).2
    have hj_le : f j ≤ (r : ℝ) * gap := by
      by_cases hjS : j ∈ S
      · have hj_le1 : f j ≤ ((r : ℝ) + 1) * gap := by
          by_contra hgt; push Not at hgt
          exact hj (Finset.mem_filter.mpr ⟨hjS, hgt⟩)
        by_contra hgt; push Not at hgt
        exact hr_empty j hjS ⟨hgt, hj_le1⟩
      · rw [hf_zero j hjS]
        exact mul_nonneg (Nat.cast_nonneg r) hgap_pos.le
    linarith

/-- Barycentric coloring of a bounded-multiplicity cover on a subset `X ⊆ V`: turns a cover
`U : ι → Set V` of `X` with diameter `≤ D₀ * s`, Lebesgue radius `λ₀ * s`, and
multiplicity `≤ M₀` into `M₀` color classes of pairwise separated bounded-diameter subsets
covering `X` with uniform Lebesgue number. -/
theorem barycentric_coloring {V ι : Type u} {ρ : V → V → ℝ}
    (hnonneg : ∀ x y, 0 ≤ ρ x y)
    (hself : ∀ x, ρ x x = 0)
    (hcomm : ∀ x y, ρ x y = ρ y x)
    (htri : ∀ x y z, ρ x z ≤ ρ x y + ρ y z)
    {X : Set V} {U : ι → Set V} {s D₀ lam₀ : ℝ} {M₀ : ℕ}
    (hs : 0 < s) (hlam₀ : 0 < lam₀) (hM₀ : 1 ≤ M₀)
    (hsub : ∀ i, U i ⊆ X)
    (hdiam : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, ρ a b ≤ D₀ * s)
    (hleb : ∀ x ∈ X, ∃ i, ∀ z, ρ x z < lam₀ * s → z ∈ U i)
    (hmult : ∀ x ∈ X, ∃ F : Finset ι, (∀ i, x ∈ U i → i ∈ F) ∧ F.card ≤ M₀) :
    let lamB : ℝ := lam₀ / (4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) * (2 * (M₀ : ℝ) + 1))
    ∃ Vcol : Fin M₀ → Set (Set V),
      (∀ c W, W ∈ Vcol c →
        W.Nonempty ∧ W ⊆ X ∧ ∀ a ∈ W, ∀ b ∈ W, ρ a b ≤ D₀ * s) ∧
      (∀ c W₁, W₁ ∈ Vcol c → ∀ W₂, W₂ ∈ Vcol c → W₁ ≠ W₂ →
        ∀ a ∈ W₁, ∀ b ∈ W₂, lamB * s ≤ ρ a b) ∧
      (∀ x ∈ X, ∃ c W, W ∈ Vcol c ∧ ∀ z : V, ρ x z < lamB * s → z ∈ W) := by
  classical
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam₀s_pos : 0 < lam₀ * s := mul_pos hlam₀ hs
  set gap : ℝ := 1 / ((M₀ : ℝ) * ((M₀ : ℝ) + 2))
  have hgap_pos : 0 < gap := by positivity
  set Lp : ℝ := (2 * (M₀ : ℝ) + 1) / (lam₀ * s)
  have hLp_pos : 0 < Lp := by positivity
  set lamB : ℝ := lam₀ / (4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) * (2 * (M₀ : ℝ) + 1))
  have hlamB_pos : 0 < lamB := by positivity
  have hlamB_eq : lamB * s = gap / (4 * Lp) := by
    simp only [lamB, gap, Lp]; field_simp
  have hlamB_le : lamB ≤ lam₀ := by
    simp only [lamB]
    have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
    have h1 : (1 : ℝ) ≤ 4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * (M₀ : ℝ) + 1 := by linarith
    have hden : 1 ≤ 4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) * (2 * (M₀ : ℝ) + 1) := by nlinarith
    exact div_le_self hlam₀.le hden
  let bump : ι → V → ℝ := fun i x ↦
    sInf ({(1 : ℝ)} ∪ { r : ℝ | ∃ y : V, y ∉ U i ∧ r = ρ x y / (lam₀ * s) })
  have hbump_bdd : ∀ i x,
      BddBelow ({(1 : ℝ)} ∪
        { r : ℝ | ∃ y : V, y ∉ U i ∧ r = ρ x y / (lam₀ * s) }) := by
    intro i x
    refine ⟨0, ?_⟩
    rintro r (rfl | ⟨y, -, rfl⟩)
    · norm_num
    · exact div_nonneg (hnonneg x y) hlam₀s_pos.le
  have hbump_nonneg : ∀ i x, 0 ≤ bump i x := by
    intro i x
    refine le_csInf ⟨1, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨y, -, rfl⟩)
    · norm_num
    · exact div_nonneg (hnonneg x y) hlam₀s_pos.le
  have hbump_le_one : ∀ i x, bump i x ≤ 1 := fun i x ↦
    csInf_le (hbump_bdd i x) (Or.inl rfl)
  have hbump_zero_of_notMem : ∀ i x, x ∉ U i → bump i x = 0 := by
    intro i x hx
    refine le_antisymm ?_ (hbump_nonneg i x)
    have h0 : (0 : ℝ) ∈
        ({(1 : ℝ)} ∪ { r : ℝ | ∃ y : V, y ∉ U i ∧ r = ρ x y / (lam₀ * s) }) :=
      Or.inr ⟨x, hx, by rw [hself, zero_div]⟩
    exact csInf_le (hbump_bdd i x) h0
  have hmem_of_bump_pos : ∀ i x, 0 < bump i x → x ∈ U i := by
    intro i x hpos
    by_contra hnot
    linarith [hbump_zero_of_notMem i x hnot]
  have hbump_one_of_ball : ∀ i x,
      (∀ z, ρ x z < lam₀ * s → z ∈ U i) → bump i x = 1 := by
    intro i x hball
    refine le_antisymm (hbump_le_one i x) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro r (rfl | ⟨y, hy, rfl⟩)
    · exact le_rfl
    · have hge : lam₀ * s ≤ ρ x y := by
        by_contra hlt; push Not at hlt; exact hy (hball y hlt)
      exact (one_le_div hlam₀s_pos).mpr hge
  have hbump_lip : ∀ i x y, |bump i x - bump i y| ≤ ρ x y / (lam₀ * s) := by
    have hle : ∀ i a b, bump i a ≤ bump i b + ρ a b / (lam₀ * s) := by
      intro i a b
      have h1 : bump i a - ρ a b / (lam₀ * s) ≤ bump i b := by
        refine le_csInf ⟨1, Or.inl rfl⟩ ?_
        rintro r (rfl | ⟨w, hw, rfl⟩)
        · have := hbump_le_one i a
          have := div_nonneg (hnonneg a b) hlam₀s_pos.le
          linarith
        · have hmem : ρ a w / (lam₀ * s) ∈
              ({(1 : ℝ)} ∪ { r : ℝ | ∃ y : V, y ∉ U i ∧ r = ρ a y / (lam₀ * s) }) :=
            Or.inr ⟨w, hw, rfl⟩
          have hcs := csInf_le (hbump_bdd i a) hmem
          have htr := htri a b w
          have hdiv : ρ a w / (lam₀ * s) ≤ ρ a b / (lam₀ * s) + ρ b w / (lam₀ * s) := by
            rw [← add_div]; exact div_le_div_of_nonneg_right htr hlam₀s_pos.le
          linarith
      linarith
    intro i x y
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hle i x y], by have h := hle i y x; rw [hcomm y x] at h; linarith⟩
  let supp : V → Finset ι := fun x ↦
    if hx : x ∈ X then
      (Classical.choose (hmult x hx)).filter (fun i ↦ 0 < bump i x)
    else ∅
  have hsupp_iff : ∀ {x}, x ∈ X → ∀ i, i ∈ supp x ↔ 0 < bump i x := by
    intro x hx i
    simp only [supp, hx, ↓reduceDIte, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun hpos ↦
      ⟨(Classical.choose_spec (hmult x hx)).1 i (hmem_of_bump_pos i x hpos), hpos⟩⟩
  have hsupp_card : ∀ {x}, x ∈ X → (supp x).card ≤ M₀ := by
    intro x hx
    simp only [supp, hx, ↓reduceDIte]
    exact (Finset.card_filter_le _ _).trans (Classical.choose_spec (hmult x hx)).2
  let tot : V → ℝ := fun x ↦ ∑ i ∈ supp x, bump i x
  have htot_eq_of_subset : ∀ {x}, x ∈ X → ∀ {F : Finset ι}, supp x ⊆ F →
      tot x = ∑ i ∈ F, bump i x := by
    intro x hx F hsubF
    refine Finset.sum_subset hsubF fun i _ hi ↦ ?_
    have hnot : ¬ 0 < bump i x := mt (hsupp_iff hx i).mpr hi
    linarith [hbump_nonneg i x]
  have htot_ge_one : ∀ {x}, x ∈ X → 1 ≤ tot x := by
    intro x hx
    obtain ⟨i₀, hi₀⟩ := hleb x hx
    have h1 : bump i₀ x = 1 := hbump_one_of_ball i₀ x hi₀
    have hmem : i₀ ∈ supp x := (hsupp_iff hx i₀).mpr (by linarith)
    calc (1 : ℝ) = bump i₀ x := h1.symm
      _ ≤ ∑ i ∈ supp x, bump i x :=
          Finset.single_le_sum (fun i _ ↦ hbump_nonneg i x) hmem
  have htot_lip : ∀ {x y}, x ∈ X → y ∈ X →
      |tot x - tot y| ≤ (2 * (M₀ : ℝ)) * (ρ x y / (lam₀ * s)) := by
    intro x y hx hy
    let F := supp x ∪ supp y
    have hFx : tot x = ∑ i ∈ F, bump i x := htot_eq_of_subset hx Finset.subset_union_left
    have hFy : tot y = ∑ i ∈ F, bump i y := htot_eq_of_subset hy Finset.subset_union_right
    have hFcard : F.card ≤ 2 * M₀ := by
      have hx' := hsupp_card hx
      have hy' := hsupp_card hy
      exact (Finset.card_union_le (supp x) (supp y)).trans (by omega)
    rw [hFx, hFy, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ F, (bump i x - bump i y)|
        ≤ ∑ i ∈ F, |bump i x - bump i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ F, (ρ x y / (lam₀ * s)) := Finset.sum_le_sum fun i _ ↦ hbump_lip i x y
      _ = (F.card : ℝ) * (ρ x y / (lam₀ * s)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (M₀ : ℝ)) * (ρ x y / (lam₀ * s)) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hnonneg x y) hlam₀s_pos.le)
          exact_mod_cast hFcard
  let p : ι → V → ℝ := fun i x ↦ bump i x / tot x
  have hp_nonneg : ∀ {x}, x ∈ X → ∀ i, 0 ≤ p i x := by
    intro x hx i
    exact div_nonneg (hbump_nonneg i x) (by linarith [htot_ge_one hx])
  have hp_zero_of_notMem : ∀ {x}, x ∈ X → ∀ i, i ∉ supp x → p i x = 0 := by
    intro x hx i hi
    have hnot : ¬ 0 < bump i x := mt (hsupp_iff hx i).mpr hi
    have hb0 : bump i x = 0 := le_antisymm (not_lt.mp hnot) (hbump_nonneg i x)
    simp [p, hb0]
  have hp_sum : ∀ {x}, x ∈ X → ∑ i ∈ supp x, p i x = 1 := by
    intro x hx
    simp only [p, ← Finset.sum_div]
    exact div_self (by linarith [htot_ge_one hx])
  have hp_lip : ∀ {x y}, x ∈ X → y ∈ X → ∀ i, |p i x - p i y| ≤ Lp * ρ x y := by
    intro x y hx hy i
    have htx : 1 ≤ tot x := htot_ge_one hx
    have hty : 1 ≤ tot y := htot_ge_one hy
    have htx_pos : 0 < tot x := by linarith
    have hty_pos : 0 < tot y := by linarith
    have hdiff : p i x - p i y =
        (bump i x - bump i y) / tot x + bump i y * (tot y - tot x) / (tot x * tot y) := by
      simp only [p]; field_simp; ring
    rw [hdiff]
    have hterm1 : |(bump i x - bump i y) / tot x| ≤ ρ x y / (lam₀ * s) := by
      rw [abs_div, abs_of_pos htx_pos]
      exact (div_le_self (abs_nonneg _) htx).trans (hbump_lip i x y)
    have hterm2 : |bump i y * (tot y - tot x) / (tot x * tot y)| ≤
        (2 * (M₀ : ℝ)) * (ρ x y / (lam₀ * s)) := by
      rw [abs_div, abs_mul, abs_of_nonneg (hbump_nonneg i y), abs_of_pos (mul_pos htx_pos hty_pos)]
      have hprod : 1 ≤ tot x * tot y := by nlinarith
      calc bump i y * |tot y - tot x| / (tot x * tot y)
          ≤ bump i y * |tot y - tot x| :=
            div_le_self (mul_nonneg (hbump_nonneg i y) (abs_nonneg _)) hprod
        _ ≤ 1 * |tot y - tot x| := mul_le_mul_of_nonneg_right (hbump_le_one i y) (abs_nonneg _)
        _ = |tot x - tot y| := by rw [one_mul, abs_sub_comm]
        _ ≤ (2 * (M₀ : ℝ)) * (ρ x y / (lam₀ * s)) := htot_lip hx hy
    have hsum := (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hrhs :
        ρ x y / (lam₀ * s) + (2 * (M₀ : ℝ)) * (ρ x y / (lam₀ * s)) = Lp * ρ x y := by
      simp only [Lp]; ring
    linarith
  let starSet : Finset ι → Set V := fun σ ↦
    { x ∈ X | (∀ i ∈ σ, gap / 4 < p i x) ∧
      (∀ i ∈ σ, ∀ j, j ∉ σ → p j x + gap / 4 < p i x) }
  let Vcol : Fin M₀ → Set (Set V) := fun c ↦
    { W | ∃ σ : Finset ι, σ.card = c.val + 1 ∧ W = starSet σ ∧ W.Nonempty }
  refine ⟨Vcol, ?_, ?_, ?_⟩
  · intro c W ⟨σ, hcard, hW, hne⟩
    subst hW
    refine ⟨hne, fun x hx ↦ hx.1, ?_⟩
    have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hσ_ne
    have hsubU : starSet σ ⊆ U i₀ := by
      intro x hx
      have hp_pos : 0 < p i₀ x := lt_trans (by positivity) (hx.2.1 i₀ hi₀)
      have htx_pos : 0 < tot x := by linarith [htot_ge_one hx.1]
      have hb_pos : 0 < bump i₀ x := by
        have := (div_pos_iff_of_pos_right htx_pos).mp hp_pos
        exact this
      exact hmem_of_bump_pos i₀ x hb_pos
    intro a ha b hb
    exact hdiam i₀ a (hsubU ha) b (hsubU hb)
  · intro c W₁ ⟨σ₁, hcard₁, hW₁, _⟩ W₂ ⟨σ₂, hcard₂, hW₂, _⟩ hne a ha b hb
    subst hW₁; subst hW₂
    have hσ_ne : σ₁ ≠ σ₂ := fun h ↦ hne (by rw [h])
    have hex1 : ∃ i₁ ∈ σ₁, i₁ ∉ σ₂ := by
      by_contra hsub1
      push Not at hsub1
      have hsub12 : σ₁ ⊆ σ₂ := fun i hi ↦ hsub1 i hi
      exact hσ_ne (Finset.eq_of_subset_of_card_le hsub12 (by omega))
    have hex2 : ∃ i₂ ∈ σ₂, i₂ ∉ σ₁ := by
      by_contra hsub2
      push Not at hsub2
      have hsub21 : σ₂ ⊆ σ₁ := fun i hi ↦ hsub2 i hi
      exact hσ_ne (Finset.eq_of_subset_of_card_le hsub21 (by omega)).symm
    obtain ⟨i₁, hi₁_1, hi₁_not2⟩ := hex1
    obtain ⟨i₂, hi₂_2, hi₂_not1⟩ := hex2
    have h1 : p i₂ a + gap / 4 < p i₁ a := ha.2.2 i₁ hi₁_1 i₂ hi₂_not1
    have h2 : p i₁ b + gap / 4 < p i₂ b := hb.2.2 i₂ hi₂_2 i₁ hi₁_not2
    have hl1 : p i₁ a - p i₁ b ≤ Lp * ρ a b := (le_abs_self _).trans (hp_lip ha.1 hb.1 i₁)
    have hl2 : p i₂ b - p i₂ a ≤ Lp * ρ a b := by
      rw [hcomm a b]
      exact (le_abs_self _).trans (hp_lip hb.1 ha.1 i₂)
    have hdist : gap / 2 < 2 * Lp * ρ a b := by linarith
    rw [hlamB_eq]
    have h4Lp : 0 < 4 * Lp := by positivity
    rw [div_le_iff₀ h4Lp]
    linarith
  · intro x hx
    obtain ⟨i₀, hi₀⟩ := hleb x hx
    have hsupp_ne : (supp x).Nonempty :=
      ⟨i₀, (hsupp_iff hx i₀).mpr (by rw [hbump_one_of_ball i₀ x hi₀]; norm_num)⟩
    obtain ⟨σ, hσ_ne, hσ_card, hσ_lo, hσ_gap⟩ := exists_gap_subset hM₀ hsupp_ne
      (hsupp_card hx) (hp_nonneg hx) (hp_zero_of_notMem hx) (hp_sum hx)
    have hcard_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
    let c : Fin M₀ := ⟨σ.card - 1, by omega⟩
    have hc_eq : σ.card = c.val + 1 := by simp only [c]; omega
    have hball_sub : ∀ z : V, ρ x z < lamB * s → z ∈ starSet σ := by
      intro z hz
      have hzX : z ∈ X :=
        hsub i₀ (hi₀ z (hz.trans_le (mul_le_mul_of_nonneg_right hlamB_le hs.le)))
      have hstep : ∀ i, |p i z - p i x| < gap / 4 := by
        intro i
        have h1 : |p i z - p i x| ≤ Lp * ρ z x := hp_lip hzX hx i
        rw [hcomm z x] at h1
        have h2 : Lp * ρ x z < Lp * (lamB * s) := mul_lt_mul_of_pos_left hz hLp_pos
        have h3 : Lp * (lamB * s) = gap / 4 := by rw [hlamB_eq]; field_simp
        linarith
      refine ⟨hzX, ?_, ?_⟩
      · intro i hi
        have hlo := hσ_lo i hi
        have hst := (abs_sub_lt_iff.mp (hstep i)).2
        linarith
      · intro i hi j hj
        have hgp := hσ_gap i hi j hj
        have hsi := (abs_sub_lt_iff.mp (hstep i)).2
        have hsj := (abs_sub_lt_iff.mp (hstep j)).1
        linarith
    have hx_mem : x ∈ starSet σ := hball_sub x (by rw [hself]; positivity)
    exact ⟨c, starSet σ, ⟨σ, hc_eq, rfl, ⟨x, hx_mem⟩⟩, hball_sub⟩

end BarycentricColoring

section TightGeodesicCover

/-- Helper: if `v ∈ p.support` along a geodesic `p : G.Walk o x`, then `G.dist o v ≤ p.length`
and `p.getVert (G.dist o v) = v`. -/
private lemma dist_le_and_getVert_eq_of_mem_support {V : Type u} {G : SimpleGraph V} {o x v : V}
    {p : G.Walk o x} (hp : p.IsGeodesic) (hv : v ∈ p.support) :
    G.dist o v ≤ p.length ∧ p.getVert (G.dist o v) = v := by
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv
  have hi_le : i ≤ p.length := by
    have hlen : p.support.length = p.length + 1 := p.length_support
    omega
  have hgv : p.getVert i = v := by
    rw [p.getVert_eq_support_getElem hi_le]; exact hi_eq
  have hd : G.dist o v = i := by
    rw [← hgv]; simpa using hp.dist_getVert (Nat.zero_le i) hi_le
  exact ⟨by omega, by rw [hd, hgv]⟩

/-- Helper: if `v` lies on geodesics `p₁ : G.Walk o x₁` and `p₂ : G.Walk o x₂`, then
`G.dist o v ≤ (x₁ | x₂)_o`. -/
private lemma le_gromovProduct_of_mem_geodesics {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) {o v x₁ x₂ : V} {p₁ : G.Walk o x₁} {p₂ : G.Walk o x₂}
    (hp₁ : p₁.IsGeodesic) (hp₂ : p₂.IsGeodesic)
    (hv₁ : v ∈ p₁.support) (hv₂ : v ∈ p₂.support) :
    (G.dist o v : ℝ) ≤
      @Metric.gromovProduct V hconn.metricSpace.toPseudoMetricSpace o x₁ x₂ := by
  let _ : MetricSpace V := hconn.metricSpace
  have hdist_eq : ∀ a b : V, Dist.dist a b = (G.dist a b : ℝ) := fun _ _ ↦ rfl
  obtain ⟨hle₁, hgv₁⟩ := dist_le_and_getVert_eq_of_mem_support hp₁ hv₁
  obtain ⟨hle₂, hgv₂⟩ := dist_le_and_getVert_eq_of_mem_support hp₂ hv₂
  have hdv₁ : G.dist v x₁ = p₁.length - G.dist o v := by
    have h := hp₁.dist_getVert hle₁ le_rfl
    simpa only [hgv₁, SimpleGraph.Walk.getVert_length] using h
  have hdv₂ : G.dist v x₂ = p₂.length - G.dist o v := by
    have h := hp₂.dist_getVert hle₂ le_rfl
    simpa only [hgv₂, SimpleGraph.Walk.getVert_length] using h
  have htri : Dist.dist x₁ x₂ ≤ Dist.dist v x₁ + Dist.dist v x₂ := by
    rw [_root_.dist_comm v x₁]; exact dist_triangle x₁ v x₂
  rw [hdist_eq, hdist_eq, hdist_eq, hdv₁, hdv₂] at htri
  rw [Metric.gromovProduct_eq, hdist_eq, hdist_eq, hdist_eq, ← hp₁, ← hp₂]
  have hsub₁ : ((p₁.length - G.dist o v : ℕ) : ℝ) =
      (p₁.length : ℝ) - (G.dist o v : ℝ) := Nat.cast_sub hle₁
  have hsub₂ : ((p₂.length - G.dist o v : ℕ) : ℝ) =
      (p₂.length : ℝ) - (G.dist o v : ℝ) := Nat.cast_sub hle₂
  rw [hsub₁, hsub₂] at htri
  linarith

/-- Bell–Fujiwara + barycentric multi-scale colored covering theorem for graphs admitting a
Bowditch tight-geodesic family: there exist an explicit Gromov-hyperbolicity constant `δG` and
uniform `m`-colored separated covers of the visual chain metric `visualDist hT.1 δG o` at all
scales `s ∈ (0, 1]`. -/
theorem exists_hasColoredCovers_of_isTightGeodesicFamily {V : Type u} {G : SimpleGraph V}
    {T : ∀ x y : V, Set (G.Walk x y)} {δ k₀ : ℕ} {N : ℕ → ℕ}
    (hT : G.IsTightGeodesicFamily T δ k₀ N) (o : V) :
    ∃ (δG m : ℕ) (D lam lam' : ℝ),
      @Metric.IsGromovHyperbolicWith (δG : ℝ) V hT.1.metricSpace.toPseudoMetricSpace ∧
      HasColoredCovers (visualDist hT.1 δG o) m D lam lam' := by
  classical
  let δ' : ℕ := 3 * (8 * δ ^ 2 + 7 * δ + 1) + δ
  let δG : ℕ := 3 * δ' + 1
  have hRips : G.IsRipsHyperbolicWith δ' := hT.isRipsHyperbolicWith
  have hHyp :
      @Metric.IsGromovHyperbolicWith (δG : ℝ) V hT.1.metricSpace.toPseudoMetricSpace := by
    have h := hRips.isGromovHyperbolicWith
    have hcast : ((δG : ℕ) : ℝ) = 3 * (δ' : ℝ) + 1 := by simp only [δG]; push_cast; ring
    rw [hcast]
    exact h
  let _ : MetricSpace V := hT.1.metricSpace
  have hdist_eq : ∀ a b : V, Dist.dist a b = (G.dist a b : ℝ) := fun _ _ ↦ rfl
  let ρ : V → V → ℝ := visualDist hT.1 δG o
  let A : ℕ := visualScale δG
  have hA_pos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (visualScale_pos δG)
  let M₀ : ℕ := max 1 (N (4 * δG))
  have hM₀_ge : 1 ≤ M₀ := le_max_left 1 _
  have hNM₀ : N (4 * δG) ≤ M₀ := le_max_right 1 _
  let m : ℕ := M₀ + 1
  let K : ℕ := 12 * δG + k₀
  let lam : ℝ := (1 / 4 : ℝ) / (4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) * (2 * (M₀ : ℝ) + 1))
  let D : ℝ := max 1 ((2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) + 1)
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : 0 < lam := by simp only [lam]; positivity
  have hlam_le_quarter : lam ≤ 1 / 4 := by
    simp only [lam]
    have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge
    have h1 : (1 : ℝ) ≤ 4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) := by nlinarith
    have h2 : (1 : ℝ) ≤ 2 * (M₀ : ℝ) + 1 := by linarith
    have hden :
        (1 : ℝ) ≤ 4 * (M₀ : ℝ) * ((M₀ : ℝ) + 2) * (2 * (M₀ : ℝ) + 1) := by nlinarith
    exact div_le_self (by norm_num) hden
  have hD_ge : 1 ≤ D := le_max_left 1 _
  refine ⟨δG, m, D, lam, lam, hHyp,
    ⟨by omega, hD_ge, hlam_pos, hlam_pos, fun s hs hs1 ↦ ?_⟩⟩
  let L2s : ℝ := Real.log s / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nonpos : L2s ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hs.le hs1) hlog2_pos.le
  let R : ℕ := Nat.floor (-(A : ℝ) * L2s)
  have harg_nonneg : 0 ≤ -(A : ℝ) * L2s := by nlinarith
  have hR_le : (R : ℝ) ≤ -(A : ℝ) * L2s := Nat.floor_le harg_nonneg
  have hlt_R1 : -(A : ℝ) * L2s < (R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_rpow : s = (2 : ℝ) ^ L2s := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [L2s]
    rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hs]
  have hs_le : s ≤ (2 : ℝ) ^ (-(R : ℝ) / (A : ℝ)) := by
    rw [hs_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ hA_pos]; linarith
  have hlt_s : (2 : ℝ) ^ (-((R : ℝ) + 1) / (A : ℝ)) < s := by
    rw [hs_rpow]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [div_lt_iff₀ hA_pos]; linarith
  have hρ_le_one : ∀ a b : V, ρ a b ≤ 1 := by
    intro a b
    refine (visualDist_le_rpow hT.1 δG o a b).trans ?_
    have hgp0 : 0 ≤ Metric.gromovProduct o a b := Metric.gromovProduct_nonneg o a b
    have hexp : -(Metric.gromovProduct o a b) / (A : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hA_pos.le
    calc (2 : ℝ) ^ (-(Metric.gromovProduct o a b) / (A : ℝ))
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 := Real.rpow_zero 2
  by_cases hR_small : R < 2 * K + 10
  · refine ⟨fun c ↦ if c.val = 0 then {Set.univ} else ∅, ?_, ?_, ?_⟩
    · intro c W hW
      by_cases hc : c.val = 0
      · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at hW
        subst hW
        refine ⟨⟨o, trivial⟩, fun a _ b _ ↦ ?_⟩
        have hmul : (1 : ℝ) = (2 : ℝ) ^ (((R : ℝ) + 1) / (A : ℝ)) *
            (2 : ℝ) ^ (-((R : ℝ) + 1) / (A : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          have h0 : ((R : ℝ) + 1) / (A : ℝ) + -((R : ℝ) + 1) / (A : ℝ) = 0 := by ring
          rw [h0, Real.rpow_zero]
        have hpow_le : (2 : ℝ) ^ (((R : ℝ) + 1) / (A : ℝ)) ≤
            (2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          refine div_le_div_of_nonneg_right ?_ hA_pos.le
          have hnat : R + 1 ≤ 2 * K + 12 := by omega
          exact_mod_cast hnat
        have h1_le_Ds : (1 : ℝ) ≤ D * s := by
          have hD2 : (2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) ≤ D := by
            have hle := le_max_right (1 : ℝ)
              ((2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) + 1)
            linarith
          have hpow_pos : 0 < (2 : ℝ) ^ (((R : ℝ) + 1) / (A : ℝ)) := by positivity
          calc (1 : ℝ)
              = (2 : ℝ) ^ (((R : ℝ) + 1) / (A : ℝ)) *
                  (2 : ℝ) ^ (-((R : ℝ) + 1) / (A : ℝ)) := hmul
            _ ≤ (2 : ℝ) ^ (((R : ℝ) + 1) / (A : ℝ)) * s :=
                mul_le_mul_of_nonneg_left hlt_s.le hpow_pos.le
            _ ≤ D * s := mul_le_mul_of_nonneg_right (hpow_le.trans hD2) hs.le
        exact (hρ_le_one a b).trans h1_le_Ds
      · simp only [hc, ↓reduceIte, Set.mem_empty_iff_false] at hW
    · intro c W₁ hW₁ W₂ hW₂ hne
      by_cases hc : c.val = 0
      · simp only [hc, ↓reduceIte, Set.mem_singleton_iff] at hW₁ hW₂
        exact absurd (hW₁.trans hW₂.symm) hne
      · simp only [hc, ↓reduceIte, Set.mem_empty_iff_false] at hW₁
    · intro x
      exact ⟨⟨0, by omega⟩, Set.univ, by simp, fun _ _ ↦ trivial⟩
  · push Not at hR_small
    let r₀ : ℕ := R - K
    have hr₀_ge : K ≤ r₀ := by omega
    have hr₀_le : r₀ ≤ R := by omega
    let X : Set V := { x : V | R ≤ G.dist o x }
    let ι := { v : V // G.dist o v = r₀ }
    let C : ι → Set V := fun v ↦ { x ∈ X | ∃ p ∈ T o x, v.val ∈ p.support }
    let U : ι → Set V := fun v ↦ { z : V | ∃ x ∈ C v, ρ z x < (1 / 4 : ℝ) * s }
    have hsep_low : ∀ z x : V, G.dist o z < R → z ≠ x → (1 / 2 : ℝ) * s ≤ ρ z x := by
      intro z x hz hzx
      have hgp_le : Metric.gromovProduct o z x ≤ (R : ℝ) := by
        have htri : Dist.dist o x ≤ Dist.dist o z + Dist.dist z x := dist_triangle o z x
        rw [Metric.gromovProduct_eq]
        have hdz : Dist.dist o z ≤ (R : ℝ) := by
          rw [hdist_eq]; exact Nat.cast_le.mpr (Nat.le_of_lt hz)
        linarith
      have hpow : (2 : ℝ) ^ (-(R : ℝ) / (A : ℝ)) ≤
          (2 : ℝ) ^ (-(Metric.gromovProduct o z x) / (A : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
      have hhalf := half_rpow_le_visualDist_of_ne hT.1 hHyp o hzx
      calc (1 / 2 : ℝ) * s
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(R : ℝ) / (A : ℝ)) := by linarith
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(Metric.gromovProduct o z x) / (A : ℝ)) := by linarith
        _ ≤ ρ z x := hhalf
    have hsub : ∀ v : ι, U v ⊆ X := by
      intro v z ⟨x, hxC, hzx⟩
      by_contra hzX
      have hzlt : G.dist o z < R := Nat.lt_of_not_le hzX
      have hne : z ≠ x := fun h ↦ by
        have hxR : R ≤ G.dist o x := hxC.1
        rw [h] at hzlt; omega
      have hlow := hsep_low z x hzlt hne
      linarith
    have hdiam : ∀ v : ι, ∀ a ∈ U v, ∀ b ∈ U v, ρ a b ≤ D * s := by
      intro v a ⟨x₁, hx₁C, hax₁⟩ b ⟨x₂, hx₂C, hbx₂⟩
      obtain ⟨p₁, hp₁T, hv₁⟩ := hx₁C.2
      obtain ⟨p₂, hp₂T, hv₂⟩ := hx₂C.2
      have hgp : (r₀ : ℝ) ≤ Metric.gromovProduct o x₁ x₂ := by
        have h := le_gromovProduct_of_mem_geodesics hT.1
          (hT.2.2.1 hp₁T) (hT.2.2.1 hp₂T) hv₁ hv₂
        rwa [v.property] at h
      have hρ₁₂ :
          ρ x₁ x₂ ≤ (2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) * s := by
        have h1 := visualDist_le_rpow hT.1 δG o x₁ x₂
        have h2 : (2 : ℝ) ^ (-(Metric.gromovProduct o x₁ x₂) / (A : ℝ)) ≤
            (2 : ℝ) ^ (-(r₀ : ℝ) / (A : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
        have hsplit : (2 : ℝ) ^ (-(r₀ : ℝ) / (A : ℝ)) =
            (2 : ℝ) ^ ((((K + 1 : ℕ) : ℝ)) / (A : ℝ)) *
              (2 : ℝ) ^ (-((R : ℝ) + 1) / (A : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          have hrR : (r₀ : ℝ) = (R : ℝ) - (K : ℝ) := by
            have : r₀ + K = R := by omega
            have hcast : (r₀ : ℝ) + (K : ℝ) = (R : ℝ) := by exact_mod_cast this
            linarith
          push_cast
          rw [hrR]; ring
        have hpow_le : (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (A : ℝ)) ≤
            (2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          refine div_le_div_of_nonneg_right ?_ hA_pos.le
          exact_mod_cast (by omega : K + 1 ≤ 2 * K + 12)
        have hpow_pos : 0 < (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (A : ℝ)) := by positivity
        calc ρ x₁ x₂
            ≤ (2 : ℝ) ^ (-(Metric.gromovProduct o x₁ x₂) / (A : ℝ)) := h1
          _ ≤ (2 : ℝ) ^ (-(r₀ : ℝ) / (A : ℝ)) := h2
          _ = (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (A : ℝ)) *
                (2 : ℝ) ^ (-((R : ℝ) + 1) / (A : ℝ)) := hsplit
          _ ≤ (2 : ℝ) ^ (((K + 1 : ℕ) : ℝ) / (A : ℝ)) * s :=
              mul_le_mul_of_nonneg_left hlt_s.le hpow_pos.le
          _ ≤ (2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) * s :=
              mul_le_mul_of_nonneg_right hpow_le hs.le
      have htri1 := visualDist_triangle hT.1 δG o a x₁ b
      have htri2 := visualDist_triangle hT.1 δG o x₁ x₂ b
      have hsym : ρ x₂ b = ρ b x₂ := visualDist_comm hT.1 δG o x₂ b
      have hD_rhs : ((2 : ℝ) ^ (((2 * K + 12 : ℕ) : ℝ) / (A : ℝ)) + 1) * s ≤ D * s :=
        mul_le_mul_of_nonneg_right (le_max_right 1 _) hs.le
      linarith
    have hleb : ∀ x ∈ X, ∃ v : ι, ∀ z : V, ρ x z < (1 / 4 : ℝ) * s → z ∈ U v := by
      intro x hx
      obtain ⟨p, hpT⟩ := hT.2.1 o x
      have hp : p.IsGeodesic := hT.2.2.1 hpT
      have hr₀_len : r₀ ≤ p.length := by rw [hp]; exact le_trans hr₀_le hx
      let v : ι :=
        ⟨p.getVert r₀, by simpa using hp.dist_getVert (Nat.zero_le r₀) hr₀_len⟩
      refine ⟨v, fun z hxz ↦ ⟨x, ⟨hx, p, hpT, p.getVert_mem_support r₀⟩, ?_⟩⟩
      have hsym : ρ z x = ρ x z := visualDist_comm hT.1 δG o z x
      linarith
    have hmult : ∀ z ∈ X, ∃ F : Finset ι,
        (∀ v : ι, z ∈ U v → v ∈ F) ∧ F.card ≤ M₀ := by
      intro z hz
      obtain ⟨pz, hpzT⟩ := hT.2.1 o z
      have hpz : pz.IsGeodesic := hT.2.2.1 hpzT
      have hR_pz : R ≤ pz.length := by rw [hpz]; exact hz
      have hr₀_pz : r₀ ≤ pz.length := le_trans hr₀_le hR_pz
      let wz : V := pz.getVert R
      let vz : V := pz.getVert r₀
      have hdist_vz_o : 2 * (4 * δG) + k₀ + 4 * δG ≤ G.dist vz o := by
        have hd : G.dist o vz = r₀ := by simpa using hpz.dist_getVert (Nat.zero_le r₀) hr₀_pz
        rw [SimpleGraph.dist_comm, hd]; omega
      have hdist_vz_wz : 2 * (4 * δG) + k₀ + 4 * δG ≤ G.dist vz wz := by
        have hd : G.dist vz wz = R - r₀ := hpz.dist_getVert hr₀_le hR_pz
        rw [hd]; omega
      obtain ⟨FV, hFV_eq, hFV_card⟩ :=
        hT.2.2.2.2.2.2 o wz vz (4 * δG) (4 * δG) hdist_vz_o hdist_vz_wz
      let F : Finset ι := FV.subtype (fun v ↦ G.dist o v = r₀)
      have hF_card : F.card ≤ M₀ := by
        have hsub_img : F.image Subtype.val ⊆ FV := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
          exact Finset.mem_subtype.mp hv
        have heq_img : (F.image Subtype.val).card = F.card :=
          Finset.card_image_of_injective F Subtype.val_injective
        exact heq_img ▸ (Finset.card_le_card hsub_img).trans (hFV_card.trans hNM₀)
      refine ⟨F, fun v hvU ↦ ?_, hF_card⟩
      obtain ⟨x, hxC, hzx⟩ := hvU
      obtain ⟨px, hpxT, hv_px⟩ := hxC.2
      have hpx : px.IsGeodesic := hT.2.2.1 hpxT
      have hR_px : R ≤ px.length := by rw [hpx]; exact hxC.1
      have hr₀_px : r₀ ≤ px.length := le_trans hr₀_le hR_px
      have hR_gp : (R : ℝ) ≤ Metric.gromovProduct o z x := by
        by_cases heq : z = x
        · subst heq
          rw [Metric.gromovProduct_eq, hdist_eq, hdist_eq, SimpleGraph.dist_self]
          have hhz : (R : ℝ) ≤ (G.dist o z : ℝ) := Nat.cast_le.mpr hz
          simp only [Nat.cast_zero, sub_zero]
          linarith
        · have hhalf := half_rpow_le_visualDist_of_ne hT.1 hHyp o heq
          have hlt_pow : (2 : ℝ) ^ (-(Metric.gromovProduct o z x) / (A : ℝ)) <
              (2 : ℝ) ^ (-(R : ℝ) / (A : ℝ)) := by linarith
          by_contra hnot
          push Not at hnot
          have hge : (2 : ℝ) ^ (-(R : ℝ) / (A : ℝ)) ≤
              (2 : ℝ) ^ (-(Metric.gromovProduct o z x) / (A : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            exact div_le_div_of_nonneg_right (by linarith) hA_pos.le
          linarith
      have hdw : G.dist wz (px.getVert R) ≤ 4 * δG :=
        dist_getVert_le_four_mul hT.1 hHyp hpz hpx hR_pz hR_px hR_gp
      have hdv_gv : G.dist vz (px.getVert r₀) ≤ 4 * δG :=
        dist_getVert_le_four_mul hT.1 hHyp hpz hpx hr₀_pz hr₀_px
          ((Nat.cast_le.mpr hr₀_le).trans hR_gp)
      have hv_eq : px.getVert r₀ = v.val := by
        have h := (dist_le_and_getVert_eq_of_mem_support hpx hv_px).2
        rwa [v.property] at h
      have hdv : G.dist vz v.val ≤ 4 * δG := by rwa [← hv_eq]
      let q : G.Walk o (px.getVert R) := px.take R
      have hqT : q ∈ T o (px.getVert R) := hT.2.2.2.2.1 hpxT (px.isSubwalk_take R)
      have hv_q : v.val ∈ q.support := by
        have hgv_q : q.getVert r₀ = v.val := by
          rw [SimpleGraph.Walk.take_getVert, min_eq_right hr₀_le, hv_eq]
        exact hgv_q ▸ q.getVert_mem_support r₀
      have hv_FV : v.val ∈ FV := by
        change v.val ∈ (FV : Set V)
        rw [hFV_eq]
        exact ⟨hdv, o, px.getVert R, by simp, hdw, q, hqT, hv_q⟩
      exact Finset.mem_subtype.mpr hv_FV
    obtain ⟨Vcol, hV_diam, hV_sep, hV_cov⟩ := barycentric_coloring
      (visualDist_nonneg hT.1 δG o) (visualDist_self hT.1 δG o)
      (visualDist_comm hT.1 δG o) (visualDist_triangle hT.1 δG o)
      hs (by norm_num : (0 : ℝ) < 1 / 4) hM₀_ge hsub hdiam hleb hmult
    let Ufin : Fin m → Set (Set V) := fun c ↦
      if h : c.val < M₀ then Vcol ⟨c.val, h⟩
      else { W | ∃ x : V, G.dist o x < R ∧ W = {x} }
    have hlam_s : lam * s ≤ (1 / 4 : ℝ) * s :=
      mul_le_mul_of_nonneg_right hlam_le_quarter hs.le
    refine ⟨Ufin, ?_, ?_, ?_⟩
    · intro c W hW
      by_cases hc : c.val < M₀
      · simp only [Ufin, hc, ↓reduceDIte] at hW
        have h := hV_diam ⟨c.val, hc⟩ W hW
        exact ⟨h.1, h.2.2⟩
      · simp only [Ufin, hc, ↓reduceDIte, Set.mem_ofPred_eq] at hW
        obtain ⟨x, -, hWx⟩ := hW
        subst hWx
        refine ⟨⟨x, rfl⟩, fun a ha b hb ↦ ?_⟩
        rw [Set.mem_singleton_iff] at ha hb
        subst ha hb
        rw [visualDist_self hT.1 δG o]
        positivity
    · intro c W₁ hW₁ W₂ hW₂ hne a ha b hb
      by_cases hc : c.val < M₀
      · simp only [Ufin, hc, ↓reduceDIte] at hW₁ hW₂
        exact hV_sep ⟨c.val, hc⟩ W₁ hW₁ W₂ hW₂ hne a ha b hb
      · simp only [Ufin, hc, ↓reduceDIte, Set.mem_ofPred_eq] at hW₁ hW₂
        obtain ⟨x₁, hx₁, hW₁x⟩ := hW₁
        obtain ⟨x₂, hx₂, hW₂x⟩ := hW₂
        subst hW₁x; subst hW₂x
        rw [Set.mem_singleton_iff] at ha hb
        rw [ha, hb]
        have hxne : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
        have hlow := hsep_low x₁ x₂ hx₁ hxne
        change lam * s ≤ ρ x₁ x₂
        linarith
    · intro x
      by_cases hxX : x ∈ X
      · obtain ⟨c', W, hW, hball⟩ := hV_cov x hxX
        refine ⟨⟨c'.val, by omega⟩, W, ?_, hball⟩
        simp only [Ufin, c'.isLt, ↓reduceDIte]
        exact hW
      · have hxlt : G.dist o x < R := Nat.lt_of_not_le hxX
        refine ⟨⟨M₀, by omega⟩, {x}, ?_, fun z hxz ↦ ?_⟩
        · simp only [Ufin, lt_irrefl, ↓reduceDIte, Set.mem_ofPred_eq]
          exact ⟨x, hxlt, rfl⟩
        · by_contra hne
          have hxz_ne : x ≠ z := fun h ↦ hne (Set.mem_singleton_iff.mpr h.symm)
          have hlow := hsep_low x z hxlt hxz_ne
          change ρ x z < lam * s at hxz
          linarith

end TightGeodesicCover

end SimpleGraph
