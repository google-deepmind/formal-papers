module

public import PaperLib.Dynamics.NilfactorGowers.MalcevCorput

/-!
# Rational Basis Change (Reduction 3) for Coordinate Malcev Nilmanifolds

Reduction 3 of the Green–Tao nilmanifold equidistribution proof in coordinate Malcev form
(Case B2: a nonzero horizontal character $m$ supported on degree $\ge 2$ coordinates):

* `QuotientGroup.basisPerm` & `QuotientGroup.basisDeg`: reorders the Malcev basis so the
  maximal support coordinate $r^*$ of $m$ moves to index $0$ with new filtration degree $1$,
  strictly decreasing the lexicographic degree profile `degProfile`.
* `QuotientGroup.cBasis`, `QuotientGroup.IsCoordMalcev.basis`,
  `QuotientGroup.isCoordLattice_cBasis`: rational basis change replacing $X_{r^*}$ by the
  horizontal character coordinate $(1/m_{r^*}) \sum_a m_a x_a$ and integer rescaling by
  $D = \mathrm{bchIntScale}(d) \cdot D_c \cdot |m_{r^*}|$.
* `QuotientGroup.basisLinScaleFwd` & `QuotientGroup.basisLinScaleInv`: scaled Lie-algebra
  isomorphisms intertwining `bchCoord c` and `bchCoord (cBasis D_c m r_star c)`.
  (The group isomorphism `basisPhi`, Haar/Lipschitz transfer, and Case B2 polynomial
  factorization live in `MalcevFactor.lean`.)
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Basis Permutation, New Filtration `basisDeg`, and Degree-Profile Drop -/

/-- Permutation of `Fin d` moving `r_star` to index `0` while preserving relative order on
`Fin d \ {r_star}`. -/
def basisPerm {d : ℕ} (r_star : Fin d) : Fin d ≃ Fin d where
  toFun k :=
    if h0 : k.val = 0 then r_star
    else if hle : k.val ≤ r_star.val then ⟨k.val - 1, by omega⟩
    else k
  invFun a :=
    if ha : a = r_star then ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩
    else if hlt : a.val < r_star.val then ⟨a.val + 1, by omega⟩
    else a
  left_inv k := by
    by_cases h0 : k.val = 0
    · simp only [h0, ↓reduceDIte]
      exact Fin.ext h0.symm
    · by_cases hle : k.val ≤ r_star.val
      · have hne : (⟨k.val - 1, by omega⟩ : Fin d) ≠ r_star := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        have hlt : k.val - 1 < r_star.val := by omega
        simp only [h0, hle, ↓reduceDIte, hne, hlt]
        exact Fin.ext (by dsimp only; omega)
      · have hne : k ≠ r_star := by intro h; subst h; exact hle le_rfl
        have hnot : ¬ (k.val < r_star.val) := by omega
        simp only [h0, hle, ↓reduceDIte, hne, hnot]
  right_inv a := by
    by_cases ha : a = r_star
    · subst ha; simp
    · by_cases hlt : a.val < r_star.val
      · have h0 : ¬ (a.val + 1 = 0) := by omega
        have hle : a.val + 1 ≤ r_star.val := by omega
        simp only [ha, hlt, ↓reduceDIte, h0, hle]
        exact Fin.ext (by dsimp only; omega)
      · have hgt : r_star.val < a.val := by
          have : a.val ≠ r_star.val := fun h ↦ ha (Fin.ext h)
          omega
        have h0 : ¬ (a.val = 0) := by omega
        have hle : ¬ (a.val ≤ r_star.val) := by omega
        simp only [ha, hlt, ↓reduceDIte, h0, hle]

@[simp] theorem basisPerm_zero {d : ℕ} (r_star : Fin d) :
    basisPerm r_star ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ = r_star := by
  simp [basisPerm]

@[simp] theorem basisPerm_symm_rstar {d : ℕ} (r_star : Fin d) :
    (basisPerm r_star).symm r_star = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := by
  simp [basisPerm]

theorem basisPerm_ne_rstar {d : ℕ} {r_star k : Fin d} (hk : 0 < k.val) :
    basisPerm r_star k ≠ r_star := by
  intro h
  have := (basisPerm r_star).injective (h.trans (basisPerm_zero r_star).symm)
  have h0 : k.val = 0 := congrArg Fin.val this
  omega

theorem basisPerm_lt_iff_of_pos {d : ℕ} {r_star i j : Fin d} (hi : 0 < i.val) (hj : 0 < j.val) :
    basisPerm r_star i < basisPerm r_star j ↔ i < j := by
  have hi0 : i.val ≠ 0 := by omega
  have hj0 : j.val ≠ 0 := by omega
  simp only [basisPerm, Equiv.coe_fn_mk, hi0, hj0, ↓reduceDIte, Fin.lt_def]
  split_ifs with h1 h2 h2 <;> (try dsimp only) <;> omega

theorem basisPerm_le_iff_of_pos {d : ℕ} {r_star i j : Fin d} (hi : 0 < i.val) (hj : 0 < j.val) :
    basisPerm r_star i ≤ basisPerm r_star j ↔ i ≤ j := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, basisPerm_lt_iff_of_pos hi hj,
    (basisPerm r_star).injective.eq_iff]

/-- New filtration degrees after promoting coordinate `r_star` to index `0` with degree `1`. -/
def basisDeg {d : ℕ} (deg : Fin d → ℕ) (r_star : Fin d) (k : Fin d) : ℕ :=
  if k.val = 0 then 1 else deg (basisPerm r_star k)

@[simp] theorem basisDeg_apply {d : ℕ} (deg : Fin d → ℕ) (r_star k : Fin d) :
    basisDeg deg r_star k = if k.val = 0 then 1 else deg (basisPerm r_star k) := rfl

theorem basisDeg_zero {d : ℕ} (deg : Fin d → ℕ) (r_star : Fin d) :
    basisDeg deg r_star ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ = 1 := by
  simp [basisDeg]

theorem basisDeg_pos {d : ℕ} (deg : Fin d → ℕ) {r_star k : Fin d} (hk : 0 < k.val) :
    basisDeg deg r_star k = deg (basisPerm r_star k) := by
  simp [basisDeg, Nat.ne_of_gt hk]

theorem basisDeg_bounds {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (r_star : Fin d) (k : Fin d) :
    1 ≤ basisDeg deg r_star k ∧ basisDeg deg r_star k ≤ s := by
  by_cases h0 : k.val = 0
  · simp [basisDeg, h0, hc.1]
  · simp only [basisDeg, h0, ↓reduceIte]
    exact hc.2.2.2.2.1 (basisPerm r_star k)

theorem basisDeg_mono {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (r_star : Fin d) : Monotone (basisDeg deg r_star) := by
  intro i j hij
  by_cases hi : i.val = 0
  · simp only [basisDeg, hi, ↓reduceIte]
    exact (basisDeg_bounds hc r_star j).1
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
    have hj_pos : 0 < j.val := lt_of_lt_of_le hi_pos hij
    rw [basisDeg_pos deg hi_pos, basisDeg_pos deg hj_pos]
    exact hc.2.2.2.2.2.1 ((basisPerm_le_iff_of_pos hi_pos hj_pos).mpr hij)

theorem degProfile_basisDeg_lt {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {r_star : Fin d} (h2 : 2 ≤ deg r_star) :
    degProfileRel s (degProfile s (basisDeg deg r_star)) (degProfile s deg) := by
  have hdr_le : deg r_star ≤ s := (hc.2.2.2.2.1 r_star).2
  let j₀ : Fin s := ⟨s - deg r_star, by omega⟩
  refine ⟨j₀, ?_, ?_⟩
  · intro j hj
    have hgt : deg r_star < s - j.val := by
      have : j.val < s - deg r_star := hj
      omega
    simp only [degProfile_apply]
    refine Finset.card_bij (fun k _ ↦ basisPerm r_star k) ?_ ?_ ?_
    · intro k hk
      have hk_eq := (Finset.mem_filter.mp hk).2
      have hk0 : k.val ≠ 0 := by
        intro h0; simp only [basisDeg, h0, ↓reduceIte] at hk_eq; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa only [basisDeg, hk0, ↓reduceIte] using hk_eq
    · intro k₁ _ k₂ _ heq
      exact (basisPerm r_star).injective heq
    · intro a ha
      have ha_eq := (Finset.mem_filter.mp ha).2
      have hne : a ≠ r_star := fun h ↦ by subst h; omega
      refine ⟨(basisPerm r_star).symm a, ?_, (basisPerm r_star).apply_symm_apply a⟩
      have hpos : ((basisPerm r_star).symm a).val ≠ 0 := by
        intro h0
        have hfin : (basisPerm r_star).symm a = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext h0
        have := congrArg (basisPerm r_star) hfin
        rw [(basisPerm r_star).apply_symm_apply, basisPerm_zero] at this
        exact hne this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [basisDeg_pos deg (Nat.pos_of_ne_zero hpos), (basisPerm r_star).apply_symm_apply]
      exact ha_eq
  · have hval : s - j₀.val = deg r_star := by dsimp only [j₀]; omega
    simp only [degProfile_apply, hval]
    have hsub :
        (Finset.univ.filter fun k : Fin d ↦ basisDeg deg r_star k = deg r_star).image
            (basisPerm r_star) ⊂
          Finset.univ.filter fun a : Fin d ↦ deg a = deg r_star := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨r_star, by simp, ?_⟩
        intro hmem
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hmem
        have hk_eq := (Finset.mem_filter.mp hk).2
        have hk0 : k = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ :=
          (basisPerm r_star).injective (hkeq.trans (basisPerm_zero r_star).symm)
        rw [hk0, basisDeg_zero] at hk_eq
        omega
      · intro a ha
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
        have hk_eq := (Finset.mem_filter.mp hk).2
        have hk0 : k.val ≠ 0 := by
          intro h0; simp only [basisDeg, h0, ↓reduceIte] at hk_eq; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa only [basisDeg, hk0, ↓reduceIte] using hk_eq
    have hinj : Set.InjOn (basisPerm r_star)
        ↑(Finset.univ.filter fun k : Fin d ↦ basisDeg deg r_star k = deg r_star) :=
      fun _ _ _ _ h ↦ (basisPerm r_star).injective h
    have hcard := Finset.card_lt_card hsub
    rwa [Finset.card_image_of_injOn hinj] at hcard

/-! ### Section 2: Basis-Change Matrices, Scaled Structure Constants, and `IsCoordMalcev` -/

/-- Forward basis-change matrix $L : \mathfrak{g} \to \mathfrak{g}'$ sending
$x \mapsto ((1/m_{r^*}) \sum_a m_a x_a, \, x_{\sigma(1)}, \dots, x_{\sigma(d-1)})$. -/
noncomputable def basisMatFwd {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) :
    Fin d → Fin d → ℝ :=
  fun k a ↦
    if k.val = 0 then (m a : ℝ) / (m r_star : ℝ)
    else if a = basisPerm r_star k then 1 else 0

/-- Inverse basis-change matrix $L^{-1} : \mathfrak{g}' \to \mathfrak{g}$ sending
$e_0 \mapsto e_{r^*}$ and
$e_k \mapsto e_{\sigma(k)} - (m_{\sigma(k)}/m_{r^*}) e_{r^*}$ ($k > 0$). -/
noncomputable def basisMatInv {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) :
    Fin d → Fin d → ℝ :=
  fun a k ↦
    if a = r_star then
      if k.val = 0 then 1 else -((m (basisPerm r_star k) : ℝ) / (m r_star : ℝ))
    else if a = basisPerm r_star k then 1 else 0

/-- Forward linear map $L : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def basisLinFwd {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d)
    (x : Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ a : Fin d, basisMatFwd m r_star k a * x a

/-- Inverse linear map $L^{-1} : \mathbb{R}^d \to \mathbb{R}^d$. -/
noncomputable def basisLinInv {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d)
    (y : Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ k : Fin d, basisMatInv m r_star a k * y k

theorem basisLinFwd_zero {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) (x : Fin d → ℝ) :
    basisLinFwd m r_star x ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ =
      (∑ a : Fin d, (m a : ℝ) * x a) / (m r_star : ℝ) := by
  simp only [basisLinFwd, basisMatFwd, ↓reduceIte, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

theorem basisLinFwd_pos {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) (x : Fin d → ℝ)
    {k : Fin d} (hk : 0 < k.val) :
    basisLinFwd m r_star x k = x (basisPerm r_star k) := by
  rw [basisLinFwd, Finset.sum_eq_single (basisPerm r_star k)]
  · simp [basisMatFwd, Nat.ne_of_gt hk]
  · intro a _ ha; simp [basisMatFwd, Nat.ne_of_gt hk, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basisLinInv_rstar {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) (y : Fin d → ℝ) :
    basisLinInv m r_star y r_star =
      y ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ -
        (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
          (m (basisPerm r_star k) : ℝ) * y k) / (m r_star : ℝ) := by
  let z0 : Fin d := ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩
  rw [basisLinInv, ← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have h0 : basisMatInv m r_star r_star z0 * y z0 = y z0 := by simp [basisMatInv, z0]
  rw [h0, sub_eq_add_neg]
  congr 1
  have herase : Finset.univ.erase z0 = Finset.univ.filter (fun k : Fin d ↦ 0 < k.val) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    constructor
    · intro h; have : k.val ≠ 0 := fun h0' ↦ h (Fin.ext h0'); omega
    · intro h h0'; have : k.val = 0 := congrArg Fin.val h0'; omega
  rw [herase, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < k.val := (Finset.mem_filter.mp hk).2
  simp only [basisMatInv, ↓reduceIte, Nat.ne_of_gt hkpos]
  ring

theorem basisLinInv_ne_rstar {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) (y : Fin d → ℝ)
    {a : Fin d} (ha : a ≠ r_star) :
    basisLinInv m r_star y a = y ((basisPerm r_star).symm a) := by
  rw [basisLinInv, Finset.sum_eq_single ((basisPerm r_star).symm a)]
  · simp [basisMatInv, ha]
  · intro k _ hk
    have hne : a ≠ basisPerm r_star k :=
      fun heq ↦ hk ((basisPerm r_star).symm_apply_eq.mpr heq).symm
    simp [basisMatInv, ha, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem basisLinFwd_basisLinInv {d : ℕ} {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (y : Fin d → ℝ) :
    basisLinFwd m r_star (basisLinInv m r_star y) = y := by
  have hmR : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  funext k
  by_cases hk : k.val = 0
  · have hkf : k = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext hk
    subst hkf
    rw [basisLinFwd_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ r_star),
      basisLinInv_rstar]
    have hsum_eq : ∑ a ∈ Finset.univ.erase r_star, (m a : ℝ) * basisLinInv m r_star y a =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ 0 < j.val),
          (m (basisPerm r_star j) : ℝ) * y j := by
      refine Finset.sum_bij (fun a _ ↦ (basisPerm r_star).symm a) ?_ ?_ ?_ ?_
      · intro a ha
        have hne : a ≠ r_star := (Finset.mem_erase.mp ha).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have h0 : ((basisPerm r_star).symm a).val = 0 := by omega
        have hfin : (basisPerm r_star).symm a = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext h0
        have := congrArg (basisPerm r_star) hfin
        rw [(basisPerm r_star).apply_symm_apply, basisPerm_zero] at this
        exact hne this
      · intro a₁ _ a₂ _ h; exact (basisPerm r_star).symm.injective h
      · intro j hj
        have hjpos : 0 < j.val := (Finset.mem_filter.mp hj).2
        exact ⟨basisPerm r_star j,
          Finset.mem_erase.mpr ⟨basisPerm_ne_rstar hjpos, Finset.mem_univ _⟩,
          (basisPerm r_star).symm_apply_apply j⟩
      · intro a ha
        have hne : a ≠ r_star := (Finset.mem_erase.mp ha).1
        rw [basisLinInv_ne_rstar m r_star y hne, (basisPerm r_star).apply_symm_apply]
    rw [hsum_eq]
    field_simp [hmR]
    ring
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
    rw [basisLinFwd_pos m r_star _ hkpos,
      basisLinInv_ne_rstar m r_star y (basisPerm_ne_rstar hkpos),
      (basisPerm r_star).symm_apply_apply]

theorem basisLinInv_basisLinFwd {d : ℕ} {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (x : Fin d → ℝ) :
    basisLinInv m r_star (basisLinFwd m r_star x) = x := by
  have hmR : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  funext a
  by_cases ha : a = r_star
  · rw [ha, basisLinInv_rstar, basisLinFwd_zero,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ r_star)]
    have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
        (m (basisPerm r_star k) : ℝ) * basisLinFwd m r_star x k =
        ∑ b ∈ Finset.univ.erase r_star, (m b : ℝ) * x b := by
      refine Finset.sum_bij (fun k _ ↦ basisPerm r_star k) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_erase.mpr
          ⟨basisPerm_ne_rstar (Finset.mem_filter.mp hk).2, Finset.mem_univ _⟩
      · intro k₁ _ k₂ _ h; exact (basisPerm r_star).injective h
      · intro b hb
        have hne : b ≠ r_star := (Finset.mem_erase.mp hb).1
        refine ⟨(basisPerm r_star).symm b, ?_, (basisPerm r_star).apply_symm_apply b⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        have h0 : ((basisPerm r_star).symm b).val = 0 := by omega
        have hfin : (basisPerm r_star).symm b = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext h0
        have := congrArg (basisPerm r_star) hfin
        rw [(basisPerm r_star).apply_symm_apply, basisPerm_zero] at this
        exact hne this
      · intro k hk
        rw [basisLinFwd_pos m r_star x (Finset.mem_filter.mp hk).2]
    rw [hsum_eq]
    field_simp [hmR]
    ring
  · rw [basisLinInv_ne_rstar m r_star _ ha]
    have hpos : 0 < ((basisPerm r_star).symm a).val := by
      by_contra hnot
      have h0 : ((basisPerm r_star).symm a).val = 0 := by omega
      have hfin : (basisPerm r_star).symm a = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext h0
      have := congrArg (basisPerm r_star) hfin
      rw [(basisPerm r_star).apply_symm_apply, basisPerm_zero] at this
      exact ha this
    rw [basisLinFwd_pos m r_star x hpos, (basisPerm r_star).apply_symm_apply]

/-- Unscaled Lie-bracket structure constants $c'$ in the changed basis $(e'_0, \dots, e'_{d-1})$. -/
noncomputable def cBasisRaw {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (i j k : Fin d) : ℝ :=
  if k.val = 0 then 0
  else if i.val = 0 then
    if j.val = 0 then 0 else c r_star (basisPerm r_star j) (basisPerm r_star k)
  else if j.val = 0 then c (basisPerm r_star i) r_star (basisPerm r_star k)
  else c (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k) -
    ((m (basisPerm r_star i) : ℝ) / (m r_star : ℝ)) *
      c r_star (basisPerm r_star j) (basisPerm r_star k) -
    ((m (basisPerm r_star j) : ℝ) / (m r_star : ℝ)) *
      c (basisPerm r_star i) r_star (basisPerm r_star k)

private lemma cBasisRaw_eq_mat {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (i j k : Fin d) :
    cBasisRaw m r_star c i j k =
      ∑ r : Fin d, basisMatFwd m r_star k r *
        ∑ a : Fin d, ∑ b : Fin d,
          c a b r * basisMatInv m r_star a i * basisMatInv m r_star b j := by
  have hskew0 (a r : Fin d) : c a a r = 0 := by
    have := hc.skew a a r; linarith
  have hcol_sum (p : Fin d) (f : Fin d → ℝ) :
      ∑ a : Fin d, f a * basisMatInv m r_star a p =
        if p.val = 0 then f r_star
        else f (basisPerm r_star p) -
          ((m (basisPerm r_star p) : ℝ) / (m r_star : ℝ)) * f r_star := by
    by_cases hp : p.val = 0
    · rw [Finset.sum_eq_single r_star]
      · simp [basisMatInv, hp]
      · intro a _ ha
        have hpf : p = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext hp
        have hne : a ≠ basisPerm r_star p := by rw [hpf, basisPerm_zero]; exact ha
        simp [basisMatInv, ha, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hp_pos : 0 < p.val := Nat.pos_of_ne_zero hp
      have hne_pr : basisPerm r_star p ≠ r_star := basisPerm_ne_rstar hp_pos
      have hsub : ({r_star, basisPerm r_star p} : Finset (Fin d)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_pr.symm]
        simp only [basisMatInv, ↓reduceIte, hp, hne_pr]
        ring
      · intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        simp [basisMatInv, ha.1, ha.2]
  by_cases hk : k.val = 0
  · simp only [cBasisRaw, hk, ↓reduceIte]
    symm
    have hswap : ∑ r : Fin d, basisMatFwd m r_star k r *
        ∑ a : Fin d, ∑ b : Fin d, c a b r * basisMatInv m r_star a i * basisMatInv m r_star b j =
        ∑ a : Fin d, ∑ b : Fin d,
          basisMatInv m r_star a i * basisMatInv m r_star b j *
            ∑ r : Fin d, basisMatFwd m r_star k r * c a b r := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hswap]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    have hz : ∑ r : Fin d, basisMatFwd m r_star k r * c a b r = 0 := by
      simp only [basisMatFwd, hk, ↓reduceIte]
      have h1 : ∑ r : Fin d, (m r : ℝ) / (m r_star : ℝ) * c a b r =
          (∑ r : Fin d, (m r : ℝ) * c a b r) / (m r_star : ℝ) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1, hm a b, zero_div]
    rw [hz, mul_zero]
  · have hrow : ∑ r : Fin d, basisMatFwd m r_star k r *
        ∑ a : Fin d, ∑ b : Fin d, c a b r * basisMatInv m r_star a i * basisMatInv m r_star b j =
        ∑ a : Fin d, ∑ b : Fin d,
          c a b (basisPerm r_star k) * basisMatInv m r_star a i * basisMatInv m r_star b j := by
      rw [Finset.sum_eq_single (basisPerm r_star k)]
      · simp [basisMatFwd, hk]
      · intro r _ hr; simp [basisMatFwd, hk, hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrow]
    have hstep1 : ∑ a : Fin d, ∑ b : Fin d,
        c a b (basisPerm r_star k) * basisMatInv m r_star a i * basisMatInv m r_star b j =
        ∑ a : Fin d, (∑ b : Fin d, c a b (basisPerm r_star k) * basisMatInv m r_star b j) *
          basisMatInv m r_star a i := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hstep1, hcol_sum i]
    simp only [hcol_sum j, cBasisRaw, hk, ↓reduceIte]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte, hskew0]
    all_goals ring

/-- Explicit integer scaling factor $D = \mathrm{bchIntScale}(d) \cdot D_c \cdot |m_{r^*}|$
clearing all denominators in `cBasisRaw` and guaranteeing lattice closure and
$\varphi(\mathbb{Z}^d) \subseteq \mathbb{Z}^d$. -/
def basisScale (d D_c : ℕ) {m : Fin d → ℤ} (r_star : Fin d) : ℕ :=
  bchIntScale d * D_c * (m r_star).natAbs

theorem basisScale_pos {d D_c : ℕ} (hDc : 1 ≤ D_c) {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) :
    0 < basisScale d D_c (m := m) r_star :=
  Nat.mul_pos (Nat.mul_pos (bchIntScale_pos d) hDc) (Int.natAbs_pos.mpr hm_r)

/-- Scaled Lie-bracket structure constants $c'' = D \cdot c'$ on $G''$. -/
noncomputable def cBasis {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (i j k : Fin d) : ℝ :=
  (basisScale d D_c (m := m) r_star : ℝ) * cBasisRaw m r_star c i j k

@[simp] theorem cBasis_apply {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (i j k : Fin d) :
    cBasis D_c m r_star c i j k =
      (basisScale d D_c (m := m) r_star : ℝ) * cBasisRaw m r_star c i j k := rfl

theorem exists_common_den_c {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c) :
    ∃ D_c : ℕ, 1 ≤ D_c ∧ (D_c : ℝ) ≤ Q ^ (d ^ 3) ∧
      ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ) := by
  choose q hqc hqnum hqden using hc.2.2.2.2.2.2.2.2.2.1
  let D_c : ℕ := ∏ p : Fin d × Fin d × Fin d, (q p.1 p.2.1 p.2.2).den
  have hpos : 1 ≤ D_c := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
    exact (q p.1 p.2.1 p.2.2).den_nz
  have hle : (D_c : ℝ) ≤ Q ^ (d ^ 3) := by
    have hprod : (D_c : ℝ) = ∏ p : Fin d × Fin d × Fin d, ((q p.1 p.2.1 p.2.2).den : ℝ) := by
      simp [D_c]
    rw [hprod]
    calc ∏ p : Fin d × Fin d × Fin d, ((q p.1 p.2.1 p.2.2).den : ℝ)
      _ ≤ ∏ _ : Fin d × Fin d × Fin d, Q := by
          gcongr with p
          exact hqden p.1 p.2.1 p.2.2
      _ = Q ^ (d ^ 3) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin]
          ring
  refine ⟨D_c, hpos, hle, fun i j r ↦ ?_⟩
  let p0 : Fin d × Fin d × Fin d := (i, j, r)
  have hdvd : (q i j r).den ∣ D_c := Finset.dvd_prod_of_mem _ (Finset.mem_univ p0)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i j r).num, ?_⟩
  have hden_ne : ((q i j r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i j r).den_nz
  have hqval : (q i j r : ℝ) = ((q i j r).num : ℝ) / ((q i j r).den : ℝ) := by
    exact_mod_cast (Rat.num_div_den (q i j r)).symm
  rw [hqc i j r, hk, hqval]
  push_cast
  field_simp [hden_ne]

theorem cBasis_strict {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (D_c : ℕ) {m : Fin d → ℤ} {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    (i j k : Fin d) (hle : k ≤ max i j) :
    cBasis D_c m r_star c i j k = 0 := by
  rw [cBasis_apply]
  suffices cBasisRaw m r_star c i j k = 0 by rw [this, mul_zero]
  simp only [cBasisRaw]
  by_cases hk : k.val = 0
  · simp [hk]
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk
    simp only [hk, ↓reduceIte]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      by_cases hj : j.val = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        have hkj : k ≤ j := by
          rcases le_max_iff.mp hle with hki | hkj
          · have : k.val ≤ 0 := hi ▸ hki; omega
          · exact hkj
        have hperm : basisPerm r_star k ≤ basisPerm r_star j :=
          (basisPerm_le_iff_of_pos hk_pos hj_pos).mpr hkj
        exact hc.strict _ _ _ (le_max_of_le_right hperm)
    · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
      simp only [hi, ↓reduceIte]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]
        have hki : k ≤ i := by
          rcases le_max_iff.mp hle with hki | hkj
          · exact hki
          · have : k.val ≤ 0 := hj ▸ hkj; omega
        have hperm : basisPerm r_star k ≤ basisPerm r_star i :=
          (basisPerm_le_iff_of_pos hk_pos hi_pos).mpr hki
        exact hc.strict _ _ _ (le_max_of_le_left hperm)
      · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
        simp only [hj, ↓reduceIte]
        have h1 : c (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k) = 0 := by
          apply hc.strict
          rcases le_max_iff.mp hle with hki | hkj
          · exact le_max_of_le_left ((basisPerm_le_iff_of_pos hk_pos hi_pos).mpr hki)
          · exact le_max_of_le_right ((basisPerm_le_iff_of_pos hk_pos hj_pos).mpr hkj)
        have h2 : ((m (basisPerm r_star i) : ℝ) / (m r_star : ℝ)) *
            c r_star (basisPerm r_star j) (basisPerm r_star k) = 0 := by
          by_cases hmi : m (basisPerm r_star i) = 0
          · simp [hmi]
          · have hlt_i : basisPerm r_star i < r_star := by
              by_contra hnot
              have hge : r_star ≤ basisPerm r_star i := not_lt.mp hnot
              rcases eq_or_lt_of_le hge with heq | hgt
              · exact basisPerm_ne_rstar hi_pos heq.symm
              · exact hmi (hmax_r _ hgt)
            have hc0 : c r_star (basisPerm r_star j) (basisPerm r_star k) = 0 := by
              apply hc.strict
              rcases le_max_iff.mp hle with hki | hkj
              · exact le_max_of_le_left
                  (((basisPerm_le_iff_of_pos hk_pos hi_pos).mpr hki).trans hlt_i.le)
              · exact le_max_of_le_right ((basisPerm_le_iff_of_pos hk_pos hj_pos).mpr hkj)
            rw [hc0, mul_zero]
        have h3 : ((m (basisPerm r_star j) : ℝ) / (m r_star : ℝ)) *
            c (basisPerm r_star i) r_star (basisPerm r_star k) = 0 := by
          by_cases hmj : m (basisPerm r_star j) = 0
          · simp [hmj]
          · have hlt_j : basisPerm r_star j < r_star := by
              by_contra hnot
              have hge : r_star ≤ basisPerm r_star j := not_lt.mp hnot
              rcases eq_or_lt_of_le hge with heq | hgt
              · exact basisPerm_ne_rstar hj_pos heq.symm
              · exact hmj (hmax_r _ hgt)
            have hc0 : c (basisPerm r_star i) r_star (basisPerm r_star k) = 0 := by
              apply hc.strict
              rcases le_max_iff.mp hle with hki | hkj
              · exact le_max_of_le_left ((basisPerm_le_iff_of_pos hk_pos hi_pos).mpr hki)
              · exact le_max_of_le_right
                  (((basisPerm_le_iff_of_pos hk_pos hj_pos).mpr hkj).trans hlt_j.le)
            rw [hc0, mul_zero]
        rw [h1, h2, h3]; ring

theorem cBasis_skew {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d) (i j k : Fin d) :
    cBasis D_c m r_star c i j k = -cBasis D_c m r_star c j i k := by
  simp only [cBasis_apply, cBasisRaw]
  by_cases hk : k.val = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, ↓reduceIte]
    · simp
    · rw [hc.skew r_star (basisPerm r_star j) (basisPerm r_star k)]; ring
    · rw [hc.skew (basisPerm r_star i) r_star (basisPerm r_star k)]; ring
    · rw [hc.skew (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k),
        hc.skew r_star (basisPerm r_star j) (basisPerm r_star k),
        hc.skew (basisPerm r_star i) r_star (basisPerm r_star k)]
      ring

theorem cBasis_graded {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (D_c : ℕ) {m : Fin d → ℤ} {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    (i j k : Fin d) (hne : cBasis D_c m r_star c i j k ≠ 0) :
    basisDeg deg r_star i + basisDeg deg r_star j ≤ basisDeg deg r_star k := by
  have hraw : cBasisRaw m r_star c i j k ≠ 0 := fun h ↦ hne (by rw [cBasis_apply, h, mul_zero])
  have hk : k.val ≠ 0 := fun h0 ↦ hraw (by simp [cBasisRaw, h0])
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk
  rw [basisDeg_pos deg hk_pos]
  have hmono := hc.2.2.2.2.2.1
  by_cases hi : i.val = 0
  · have hdi : basisDeg deg r_star i = 1 := by simp [basisDeg, hi]
    rw [hdi]
    by_cases hj : j.val = 0
    · exact absurd (by simp [cBasisRaw, hk, hi, hj]) hraw
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
      rw [basisDeg_pos deg hj_pos]
      have hcn : c r_star (basisPerm r_star j) (basisPerm r_star k) ≠ 0 := by
        simpa [cBasisRaw, hk, hi, hj] using hraw
      have hgr := hc.graded _ _ _ hcn
      have h1 : 1 ≤ deg r_star := (hc.2.2.2.2.1 r_star).1
      omega
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [basisDeg_pos deg hi_pos]
    by_cases hj : j.val = 0
    · have hdj : basisDeg deg r_star j = 1 := by simp [basisDeg, hj]
      rw [hdj]
      have hcn : c (basisPerm r_star i) r_star (basisPerm r_star k) ≠ 0 := by
        simpa [cBasisRaw, hk, hi, hj] using hraw
      have hgr := hc.graded _ _ _ hcn
      have h1 : 1 ≤ deg r_star := (hc.2.2.2.2.1 r_star).1
      omega
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj
      rw [basisDeg_pos deg hj_pos]
      by_contra hnot
      have hgt : deg (basisPerm r_star k) < deg (basisPerm r_star i) + deg (basisPerm r_star j) :=
        not_le.mp hnot
      have h1 : c (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k) = 0 := by
        by_contra hcn; have := hc.graded _ _ _ hcn; omega
      have h2 : ((m (basisPerm r_star i) : ℝ) / (m r_star : ℝ)) *
          c r_star (basisPerm r_star j) (basisPerm r_star k) = 0 := by
        by_cases hmi : m (basisPerm r_star i) = 0
        · simp [hmi]
        · have hle_r : basisPerm r_star i ≤ r_star := by
            by_contra hlt; exact hmi (hmax_r _ (not_le.mp hlt))
          have hdeg_le : deg (basisPerm r_star i) ≤ deg r_star := hmono hle_r
          have hc0 : c r_star (basisPerm r_star j) (basisPerm r_star k) = 0 := by
            by_contra hcn; have := hc.graded _ _ _ hcn; omega
          rw [hc0, mul_zero]
      have h3 : ((m (basisPerm r_star j) : ℝ) / (m r_star : ℝ)) *
          c (basisPerm r_star i) r_star (basisPerm r_star k) = 0 := by
        by_cases hmj : m (basisPerm r_star j) = 0
        · simp [hmj]
        · have hle_r : basisPerm r_star j ≤ r_star := by
            by_contra hlt; exact hmj (hmax_r _ (not_le.mp hlt))
          have hdeg_le : deg (basisPerm r_star j) ≤ deg r_star := hmono hle_r
          have hc0 : c (basisPerm r_star i) r_star (basisPerm r_star k) = 0 := by
            by_contra hcn; have := hc.graded _ _ _ hcn; omega
          rw [hc0, mul_zero]
      apply hraw
      simp only [cBasisRaw, hk, hi, hj, ↓reduceIte, h1, h2, h3]
      ring

theorem cBasis_int_scale {d D_c : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} {r_star : Fin d} (hm_r : m r_star ≠ 0) (i j k : Fin d) :
    ∃ z : ℤ, cBasis D_c m r_star c i j k = (bchIntScale d : ℝ) * (z : ℝ) := by
  have hmR : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  obtain ⟨s_sign, hs_sign⟩ :
      ∃ s_sign : ℤ, ((m r_star).natAbs : ℝ) = (s_sign : ℝ) * (m r_star : ℝ) := by
    by_cases hpos : 0 ≤ m r_star
    · refine ⟨1, ?_⟩
      rw [Int.cast_one, one_mul]
      have h1 : ((m r_star).natAbs : ℤ) = m r_star := Int.natAbs_of_nonneg hpos
      rw [← Int.cast_natCast, h1]
    · refine ⟨-1, ?_⟩
      have hneg : m r_star ≤ 0 := le_of_not_ge hpos
      have habs : ((m r_star).natAbs : ℤ) = -m r_star := by omega
      have hcast : ((m r_star).natAbs : ℝ) = -(m r_star : ℝ) := by
        rw [← Int.cast_natCast, habs, Int.cast_neg]
      rw [hcast]; push_cast; ring
  have hDc_mul (a b r : Fin d) : ∃ z : ℤ,
      ((D_c : ℝ) * ((m r_star).natAbs : ℝ)) * c a b r = (z : ℝ) := by
    obtain ⟨z, hz⟩ := hDc a b r
    refine ⟨((m r_star).natAbs : ℤ) * z, ?_⟩
    rw [show (D_c : ℝ) * ((m r_star).natAbs : ℝ) * c a b r =
      ((m r_star).natAbs : ℝ) * ((D_c : ℝ) * c a b r) by ring, hz, Int.cast_mul, Int.cast_natCast]
  have hDc_div (a b r u : Fin d) : ∃ z : ℤ,
      ((D_c : ℝ) * ((m r_star).natAbs : ℝ)) * (((m u : ℝ) / (m r_star : ℝ)) * c a b r) =
        (z : ℝ) := by
    obtain ⟨z, hz⟩ := hDc a b r
    refine ⟨s_sign * m u * z, ?_⟩
    rw [hs_sign]
    have hcalc : (D_c : ℝ) * ((s_sign : ℝ) * (m r_star : ℝ)) *
        ((m u : ℝ) / (m r_star : ℝ) * c a b r) =
        (s_sign : ℝ) * (m u : ℝ) * ((D_c : ℝ) * c a b r) := by
      field_simp [hmR]
    rw [hcalc, hz]; push_cast; ring
  have hprod : (basisScale d D_c (m := m) r_star : ℝ) =
      (bchIntScale d : ℝ) * ((D_c : ℝ) * ((m r_star).natAbs : ℝ)) := by
    simp [basisScale, mul_assoc]
  rw [cBasis_apply, hprod, mul_assoc]
  suffices ∃ z : ℤ, ((D_c : ℝ) * ((m r_star).natAbs : ℝ)) * cBasisRaw m r_star c i j k = (z : ℝ) by
    obtain ⟨z, hz⟩ := this; exact ⟨z, by rw [hz]⟩
  simp only [cBasisRaw]
  by_cases hk : k.val = 0
  · exact ⟨0, by simp [hk]⟩
  · simp only [hk, ↓reduceIte]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]
      by_cases hj : j.val = 0
      · exact ⟨0, by simp [hj]⟩
      · simp only [hj, ↓reduceIte]; exact hDc_mul _ _ _
    · simp only [hi, ↓reduceIte]
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceIte]; exact hDc_mul _ _ _
      · simp only [hj, ↓reduceIte]
        obtain ⟨z₁, hz₁⟩ := hDc_mul (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k)
        obtain ⟨z₂, hz₂⟩ := hDc_div r_star (basisPerm r_star j) (basisPerm r_star k)
          (basisPerm r_star i)
        obtain ⟨z₃, hz₃⟩ := hDc_div (basisPerm r_star i) r_star (basisPerm r_star k)
          (basisPerm r_star j)
        refine ⟨z₁ - z₂ - z₃, ?_⟩
        rw [mul_sub, mul_sub, hz₁, hz₂, hz₃]
        push_cast; ring

theorem isCoordLattice_cBasis {d D_c : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} {r_star : Fin d} (hm_r : m r_star ≠ 0) :
    IsCoordLattice (cBasis D_c m r_star c) :=
  isCoordLattice_of_int_scale (cBasis_int_scale hDc hm_r)

/-- Scaled forward Lie-algebra isomorphism matrix
$M_- = D^{-1} \cdot L : \mathfrak{g} \to \mathfrak{g}''$. -/
noncomputable def basisMatScaleFwd {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d) :
    Fin d → Fin d → ℝ :=
  fun k a ↦ (basisScale d D_c (m := m) r_star : ℝ)⁻¹ * basisMatFwd m r_star k a

/-- Scaled inverse Lie-algebra isomorphism matrix
$M_+ = D \cdot L^{-1} : \mathfrak{g}'' \to \mathfrak{g}$. -/
noncomputable def basisMatScaleInv {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d) :
    Fin d → Fin d → ℝ :=
  fun a k ↦ (basisScale d D_c (m := m) r_star : ℝ) * basisMatInv m r_star a k

theorem basisMatScaleFwd_hom {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (a b k : Fin d) :
    ∑ r : Fin d, basisMatScaleFwd D_c m r_star k r * c a b r =
      ∑ p : Fin d, ∑ q : Fin d,
        cBasis D_c m r_star c p q k *
          basisMatScaleFwd D_c m r_star p a * basisMatScaleFwd D_c m r_star q b := by
  set D : ℝ := (basisScale d D_c (m := m) r_star : ℝ)
  have hD_ne : D ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (basisScale_pos hDc hm_r))
  have hraw (i j : Fin d) :
      cBasisRaw m r_star c i j k =
        ∑ r : Fin d, basisMatFwd m r_star k r *
          ∑ u : Fin d, ∑ v : Fin d,
            c u v r * basisMatInv m r_star u i * basisMatInv m r_star v j :=
    cBasisRaw_eq_mat hc hm i j k
  have hMatMul (u w : Fin d) :
      ∑ p : Fin d, basisMatInv m r_star u p * basisMatFwd m r_star p w =
        if u = w then 1 else 0 := by
    have hinv := congrFun (basisLinInv_basisLinFwd hm_r (Pi.single w (1 : ℝ))) u
    have h1 : basisLinFwd m r_star (Pi.single w (1 : ℝ)) = fun p ↦ basisMatFwd m r_star p w := by
      funext p
      rw [basisLinFwd, Finset.sum_eq_single w]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1] at hinv
    simpa only [basisLinInv, Pi.single_apply, eq_comm] using hinv
  have hR_raw : ∑ p : Fin d, ∑ q : Fin d,
      cBasisRaw m r_star c p q k * basisMatFwd m r_star p a * basisMatFwd m r_star q b =
      ∑ r : Fin d, basisMatFwd m r_star k r * c a b r := by
    simp_rw [hraw]
    have hrearr : ∑ p : Fin d, ∑ q : Fin d,
        (∑ r : Fin d, basisMatFwd m r_star k r *
          ∑ u : Fin d, ∑ v : Fin d, c u v r * basisMatInv m r_star u p *
            basisMatInv m r_star v q) *
          basisMatFwd m r_star p a * basisMatFwd m r_star q b =
        ∑ r : Fin d, basisMatFwd m r_star k r *
          ∑ u : Fin d, ∑ v : Fin d, c u v r *
            (∑ p : Fin d, basisMatInv m r_star u p * basisMatFwd m r_star p a) *
            (∑ q : Fin d, basisMatInv m r_star v q * basisMatFwd m r_star q b) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ u : Fin d, ∑ v : Fin d,
              basisMatFwd m r_star k r *
                (c u v r * basisMatInv m r_star u p * basisMatInv m r_star v q) *
                basisMatFwd m r_star p a * basisMatFwd m r_star q b
        _ = ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ u : Fin d, ∑ v : Fin d,
              basisMatFwd m r_star k r *
                (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                  (basisMatInv m r_star v q * basisMatFwd m r_star q b)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦
              Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin d, ∑ v : Fin d,
              basisMatFwd m r_star k r *
                (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                  (basisMatInv m r_star v q * basisMatFwd m r_star q b)) := Finset.sum_comm
        _ = ∑ r : Fin d, ∑ u : Fin d, ∑ v : Fin d, ∑ p : Fin d, ∑ q : Fin d,
              basisMatFwd m r_star k r *
                (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                  (basisMatInv m r_star v q * basisMatFwd m r_star q b)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            calc ∑ p : Fin d, ∑ q : Fin d, ∑ u : Fin d, ∑ v : Fin d,
                    basisMatFwd m r_star k r *
                      (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                        (basisMatInv m r_star v q * basisMatFwd m r_star q b))
              _ = ∑ p : Fin d, ∑ u : Fin d, ∑ q : Fin d, ∑ v : Fin d,
                    basisMatFwd m r_star k r *
                      (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                        (basisMatInv m r_star v q * basisMatFwd m r_star q b)) :=
                  Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
              _ = ∑ u : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ v : Fin d,
                    basisMatFwd m r_star k r *
                      (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                        (basisMatInv m r_star v q * basisMatFwd m r_star q b)) := Finset.sum_comm
              _ = ∑ u : Fin d, ∑ p : Fin d, ∑ v : Fin d, ∑ q : Fin d,
                    basisMatFwd m r_star k r *
                      (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                        (basisMatInv m r_star v q * basisMatFwd m r_star q b)) :=
                  Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
              _ = ∑ u : Fin d, ∑ v : Fin d, ∑ p : Fin d, ∑ q : Fin d,
                    basisMatFwd m r_star k r *
                      (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                        (basisMatInv m r_star v q * basisMatFwd m r_star q b)) :=
                  Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
        _ = ∑ r : Fin d, ∑ u : Fin d, ∑ v : Fin d, ∑ q : Fin d, ∑ p : Fin d,
              basisMatFwd m r_star k r *
                (c u v r * (basisMatInv m r_star u p * basisMatFwd m r_star p a) *
                  (basisMatInv m r_star v q * basisMatFwd m r_star q b)) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    rw [hrearr]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    simp_rw [hMatMul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hL : ∑ r : Fin d, basisMatScaleFwd D_c m r_star k r * c a b r =
      D⁻¹ * ∑ r : Fin d, basisMatFwd m r_star k r * c a b r := by
    simp only [basisMatScaleFwd, D, Finset.mul_sum, mul_assoc]
  have hR : ∑ p : Fin d, ∑ q : Fin d,
      cBasis D_c m r_star c p q k *
        basisMatScaleFwd D_c m r_star p a * basisMatScaleFwd D_c m r_star q b =
      D⁻¹ * ∑ p : Fin d, ∑ q : Fin d,
        cBasisRaw m r_star c p q k * basisMatFwd m r_star p a * basisMatFwd m r_star q b := by
    simp only [cBasis_apply, basisMatScaleFwd, D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    field_simp [hD_ne]
  rw [hL, hR, hR_raw]

private lemma basisMatScaleInv_hom {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (i j r : Fin d) :
    ∑ k : Fin d, basisMatScaleInv D_c m r_star r k * cBasis D_c m r_star c i j k =
      ∑ a : Fin d, ∑ b : Fin d,
        c a b r * basisMatScaleInv D_c m r_star a i * basisMatScaleInv D_c m r_star b j := by
  set D : ℝ := (basisScale d D_c (m := m) r_star : ℝ)
  have hMatMul (u w : Fin d) :
      ∑ k : Fin d, basisMatInv m r_star u k * basisMatFwd m r_star k w =
        if u = w then 1 else 0 := by
    have hinv := congrFun (basisLinInv_basisLinFwd hm_r (Pi.single w (1 : ℝ))) u
    have h1 : basisLinFwd m r_star (Pi.single w (1 : ℝ)) = fun p ↦ basisMatFwd m r_star p w := by
      funext p
      rw [basisLinFwd, Finset.sum_eq_single w]
      · simp
      · intro x _ hx; simp [Pi.single_eq_of_ne hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1] at hinv
    simpa only [basisLinInv, Pi.single_apply, eq_comm] using hinv
  have hL : ∑ k : Fin d, basisMatScaleInv D_c m r_star r k * cBasis D_c m r_star c i j k =
      D ^ 2 * ∑ k : Fin d, basisMatInv m r_star r k * cBasisRaw m r_star c i j k := by
    simp only [basisMatScaleInv, cBasis_apply, D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hR : ∑ a : Fin d, ∑ b : Fin d,
      c a b r * basisMatScaleInv D_c m r_star a i * basisMatScaleInv D_c m r_star b j =
      D ^ 2 * ∑ a : Fin d, ∑ b : Fin d,
        c a b r * basisMatInv m r_star a i * basisMatInv m r_star b j := by
    simp only [basisMatScaleInv, D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hL, hR]
  congr 1
  simp_rw [cBasisRaw_eq_mat hc hm]
  have hrearr : ∑ k : Fin d, basisMatInv m r_star r k *
      ∑ w : Fin d, basisMatFwd m r_star k w *
        ∑ a : Fin d, ∑ b : Fin d, c a b w * basisMatInv m r_star a i * basisMatInv m r_star b j =
      ∑ w : Fin d, (∑ k : Fin d, basisMatInv m r_star r k * basisMatFwd m r_star k w) *
        ∑ a : Fin d, ∑ b : Fin d,
          c a b w * basisMatInv m r_star a i * basisMatInv m r_star b j := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrearr]
  simp_rw [hMatMul]
  rw [Finset.sum_eq_single r]
  · simp
  · intro w _ hw; simp [Ne.symm hw]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Scaled forward Lie-algebra isomorphism $\mathfrak{g} \to \mathfrak{g}''$. -/
noncomputable def basisLinScaleFwd {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (x : Fin d → ℝ) (k : Fin d) : ℝ :=
  (basisScale d D_c (m := m) r_star : ℝ)⁻¹ * basisLinFwd m r_star x k

/-- Scaled inverse Lie-algebra isomorphism $\mathfrak{g}'' \to \mathfrak{g}$. -/
noncomputable def basisLinScaleInv {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (y : Fin d → ℝ) (a : Fin d) : ℝ :=
  (basisScale d D_c (m := m) r_star : ℝ) * basisLinInv m r_star y a

theorem basisLinScaleFwd_bchCoord {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    (x y : Fin d → ℝ) :
    basisLinScaleFwd D_c m r_star (bchCoord c x y) =
      bchCoord (cBasis D_c m r_star c)
        (basisLinScaleFwd D_c m r_star x) (basisLinScaleFwd D_c m r_star y) := by
  funext k
  have hmat (v : Fin d → ℝ) (j : Fin d) :
      ∑ a : Fin d, algebraMap ℝ ℝ (basisMatScaleFwd D_c m r_star j a) * v a =
        basisLinScaleFwd D_c m r_star v j := by
    simp only [basisLinScaleFwd, basisLinFwd, basisMatScaleFwd, Algebra.algebraMap_self,
      RingHom.id_apply, Finset.mul_sum, mul_assoc]
  have hlin := bchCoord_linear_map hc.strict (cBasis_strict hc D_c hmax_r)
    (basisMatScaleFwd D_c m r_star) (basisMatScaleFwd_hom hc hDc hm hm_r) x y k
  simpa only [hmat] using hlin

theorem basisLinScaleInv_bchCoord {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    (u v : Fin d → ℝ) :
    basisLinScaleInv D_c m r_star (bchCoord (cBasis D_c m r_star c) u v) =
      bchCoord c (basisLinScaleInv D_c m r_star u) (basisLinScaleInv D_c m r_star v) := by
  funext a
  have hmat (w : Fin d → ℝ) (j : Fin d) :
      ∑ k : Fin d, algebraMap ℝ ℝ (basisMatScaleInv D_c m r_star j k) * w k =
        basisLinScaleInv D_c m r_star w j := by
    simp only [basisLinScaleInv, basisLinInv, basisMatScaleInv, Algebra.algebraMap_self,
      RingHom.id_apply, Finset.mul_sum, mul_assoc]
  have hlin := bchCoord_linear_map (cBasis_strict hc D_c hmax_r) hc.strict
    (basisMatScaleInv D_c m r_star) (basisMatScaleInv_hom hc hm hm_r) u v a
  simpa only [hmat] using hlin

theorem basisLinScaleFwd_basisLinScaleInv {d D_c : ℕ} (hDc : 1 ≤ D_c)
    {m : Fin d → ℤ} {r_star : Fin d} (hm_r : m r_star ≠ 0) (y : Fin d → ℝ) :
    basisLinScaleFwd D_c m r_star (basisLinScaleInv D_c m r_star y) = y := by
  have hD_ne : (basisScale d D_c (m := m) r_star : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (basisScale_pos hDc hm_r))
  have hlin : basisLinFwd m r_star (basisLinScaleInv D_c m r_star y) =
      fun k ↦ (basisScale d D_c (m := m) r_star : ℝ) * y k := by
    funext k
    have h1 : basisLinFwd m r_star (basisLinScaleInv D_c m r_star y) k =
        (basisScale d D_c (m := m) r_star : ℝ) *
          basisLinFwd m r_star (basisLinInv m r_star y) k := by
      simp only [basisLinFwd, basisLinScaleInv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, basisLinFwd_basisLinInv hm_r]
  funext k
  rw [basisLinScaleFwd, hlin]
  dsimp only
  field_simp [hD_ne]

theorem basisLinScaleInv_basisLinScaleFwd {d D_c : ℕ} (hDc : 1 ≤ D_c)
    {m : Fin d → ℤ} {r_star : Fin d} (hm_r : m r_star ≠ 0) (x : Fin d → ℝ) :
    basisLinScaleInv D_c m r_star (basisLinScaleFwd D_c m r_star x) = x := by
  have hD_ne : (basisScale d D_c (m := m) r_star : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (basisScale_pos hDc hm_r))
  have hlin : basisLinInv m r_star (basisLinScaleFwd D_c m r_star x) =
      fun a ↦ (basisScale d D_c (m := m) r_star : ℝ)⁻¹ * x a := by
    funext a
    have h1 : basisLinInv m r_star (basisLinScaleFwd D_c m r_star x) a =
        (basisScale d D_c (m := m) r_star : ℝ)⁻¹ *
          basisLinInv m r_star (basisLinFwd m r_star x) a := by
      simp only [basisLinInv, basisLinScaleFwd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, basisLinInv_basisLinFwd hm_r]
  funext a
  rw [basisLinScaleInv, hlin]
  dsimp only
  field_simp [hD_ne]

theorem IsCoordMalcev.basis {s d D_c : ℕ} {Q M_m : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    (hM1 : 1 ≤ M_m) (hM_bd : ∀ a : Fin d, |(m a : ℝ)| ≤ M_m) :
    IsCoordMalcev s d (3 * (bchIntScale d : ℝ) * (D_c : ℝ) * Q * M_m ^ 2)
      (basisDeg deg r_star) (cBasis D_c m r_star c) := by
  set Q' : ℝ := 3 * (bchIntScale d : ℝ) * (D_c : ℝ) * Q * M_m ^ 2
  have hbch1 : (1 : ℝ) ≤ (bchIntScale d : ℝ) := by exact_mod_cast bchIntScale_pos d
  have hDcR1 : (1 : ℝ) ≤ (D_c : ℝ) := by exact_mod_cast hDc1
  have hQ1 : (1 : ℝ) ≤ Q := by linarith [hc.2.2.1]
  have hMm2 : (1 : ℝ) ≤ M_m ^ 2 := by nlinarith
  have hQ_le : Q ≤ Q' := by
    have h1 : (1 : ℝ) ≤ 3 * (bchIntScale d : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ 3 * (bchIntScale d : ℝ) * (D_c : ℝ) :=
      one_le_mul_of_one_le_of_one_le h1 hDcR1
    have h3 : (1 : ℝ) ≤ 3 * (bchIntScale d : ℝ) * (D_c : ℝ) * M_m ^ 2 :=
      one_le_mul_of_one_le_of_one_le h2 hMm2
    dsimp only [Q']; nlinarith
  have hQ'2 : (2 : ℝ) ≤ Q' := by linarith [hc.2.2.1]
  have hdQ' : (d : ℝ) ≤ Q' := le_trans hc.2.2.2.1 hQ_le
  have hmr_abs : ((m r_star).natAbs : ℝ) = |(m r_star : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmr1 : (1 : ℝ) ≤ |(m r_star : ℝ)| := by
    have h1 : 1 ≤ (m r_star).natAbs := Int.natAbs_pos.mpr hm_r
    rw [← hmr_abs]; exact_mod_cast h1
  have hmr_le : ((m r_star).natAbs : ℝ) ≤ M_m := by
    rw [hmr_abs]; exact hM_bd r_star
  refine ⟨hc.1, hc.2.1, hQ'2, hdQ', basisDeg_bounds hc r_star, basisDeg_mono hc r_star,
    cBasis_strict hc D_c hmax_r, cBasis_skew hc D_c m r_star, cBasis_graded hc D_c hmax_r, ?_, ?_⟩
  · intro i j k
    obtain ⟨z, hz⟩ := cBasis_int_scale hDc hm_r i j k
    let z_full : ℤ := (bchIntScale d : ℤ) * z
    refine ⟨(z_full : ℚ), ?_, ?_, ?_⟩
    · rw [hz]; push_cast [z_full]; rfl
    · have hraw_bd : |cBasisRaw m r_star c i j k| ≤ 3 * Q * M_m := by
        have hc_bd := hc.abs_c_le
        have hdiv_bd (a : Fin d) : |(m a : ℝ) / (m r_star : ℝ)| ≤ M_m := by
          rw [abs_div]
          calc |(m a : ℝ)| / |(m r_star : ℝ)| ≤ |(m a : ℝ)| / 1 :=
                div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hmr1
            _ = |(m a : ℝ)| := div_one _
            _ ≤ M_m := hM_bd a
        simp only [cBasisRaw]
        by_cases hk : k.val = 0
        · simp only [hk, ↓reduceIte, abs_zero]; positivity
        · simp only [hk, ↓reduceIte]
          by_cases hi : i.val = 0
          · simp only [hi, ↓reduceIte]
            by_cases hj : j.val = 0
            · simp only [hj, ↓reduceIte, abs_zero]; positivity
            · simp only [hj, ↓reduceIte]
              nlinarith [hc_bd r_star (basisPerm r_star j) (basisPerm r_star k)]
          · simp only [hi, ↓reduceIte]
            by_cases hj : j.val = 0
            · simp only [hj, ↓reduceIte]
              nlinarith [hc_bd (basisPerm r_star i) r_star (basisPerm r_star k)]
            · simp only [hj, ↓reduceIte]
              have h1 := hc_bd (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k)
              have h2 := hc_bd r_star (basisPerm r_star j) (basisPerm r_star k)
              have h3 := hc_bd (basisPerm r_star i) r_star (basisPerm r_star k)
              have ht := abs_sub (c (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k) -
                (m (basisPerm r_star i) : ℝ) / (m r_star : ℝ) *
                  c r_star (basisPerm r_star j) (basisPerm r_star k))
                ((m (basisPerm r_star j) : ℝ) / (m r_star : ℝ) *
                  c (basisPerm r_star i) r_star (basisPerm r_star k))
              have ht2 := abs_sub (c (basisPerm r_star i) (basisPerm r_star j) (basisPerm r_star k))
                ((m (basisPerm r_star i) : ℝ) / (m r_star : ℝ) *
                  c r_star (basisPerm r_star j) (basisPerm r_star k))
              rw [abs_mul] at ht ht2
              have hm1 := mul_le_mul (hdiv_bd (basisPerm r_star i)) h2 (abs_nonneg _) (by linarith)
              have hm2 := mul_le_mul (hdiv_bd (basisPerm r_star j)) h3 (abs_nonneg _) (by linarith)
              nlinarith
      have hnum : ((z_full : ℚ).num : ℝ) = cBasis D_c m r_star c i j k := by
        rw [Rat.num_intCast, hz]; push_cast [z_full]; rfl
      rw [hnum, cBasis_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsc_le : (basisScale d D_c (m := m) r_star : ℝ) ≤
          (bchIntScale d : ℝ) * (D_c : ℝ) * M_m := by
        simp only [basisScale, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hmr_le (by positivity)
      calc (basisScale d D_c (m := m) r_star : ℝ) * |cBasisRaw m r_star c i j k|
        _ ≤ ((bchIntScale d : ℝ) * (D_c : ℝ) * M_m) * (3 * Q * M_m) :=
            mul_le_mul hsc_le hraw_bd (abs_nonneg _) (by positivity)
        _ = Q' := by dsimp only [Q']; ring
    · simp only [Rat.den_intCast, Nat.cast_one]; linarith
  · intro u v w
    have h1 := congrArg (basisLinScaleFwd D_c m r_star) (hc.bchCoord_assoc_real
      (basisLinScaleInv D_c m r_star u) (basisLinScaleInv D_c m r_star v)
      (basisLinScaleInv D_c m r_star w))
    simpa only [basisLinScaleFwd_bchCoord hc hDc1 hm hm_r hmax_r,
      basisLinScaleFwd_basisLinScaleInv hDc1 hm_r] using h1


theorem basisDeg_def {d : ℕ} (deg : Fin d → ℕ) (r_star : Fin d) (k : Fin d) :
    basisDeg deg r_star k = if k.val = 0 then 1 else deg (basisPerm r_star k) := rfl

theorem basisMatFwd_apply {d : ℕ} (m : Fin d → ℤ) (r_star k a : Fin d) :
    basisMatFwd m r_star k a =
      if k.val = 0 then (m a : ℝ) / (m r_star : ℝ)
      else if a = basisPerm r_star k then 1 else 0 := rfl

theorem basisLinFwd_apply {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d)
    (x : Fin d → ℝ) (k : Fin d) :
    basisLinFwd m r_star x k = ∑ a : Fin d, basisMatFwd m r_star k a * x a := rfl

theorem basisScale_def (d D_c : ℕ) {m : Fin d → ℤ} (r_star : Fin d) :
    basisScale d D_c (m := m) r_star = bchIntScale d * D_c * (m r_star).natAbs := rfl

theorem basisMatScaleFwd_apply {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star k a : Fin d) :
    basisMatScaleFwd D_c m r_star k a =
      (basisScale d D_c (m := m) r_star : ℝ)⁻¹ * basisMatFwd m r_star k a := rfl

theorem basisLinScaleFwd_apply {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (x : Fin d → ℝ) (k : Fin d) :
    basisLinScaleFwd D_c m r_star x k =
      (basisScale d D_c (m := m) r_star : ℝ)⁻¹ * basisLinFwd m r_star x k := rfl

theorem basisLinScaleInv_apply {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (y : Fin d → ℝ) (a : Fin d) :
    basisLinScaleInv D_c m r_star y a =
      (basisScale d D_c (m := m) r_star : ℝ) * basisLinInv m r_star y a := rfl

end QuotientGroup
