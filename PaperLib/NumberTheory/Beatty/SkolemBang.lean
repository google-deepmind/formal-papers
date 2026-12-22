module

public import PaperLib.NumberTheory.Beatty.Basic

import PaperLib.Dynamics.Torus.KroneckerApprox

/-!
# Positive Beatty Sets, Fractional-Part Membership, and the Skolem–Bang Theorem

This module develops the set-level theory of positive natural-number Beatty sets
`Beatty.posSet α = {⌊k α⌋₊ : k ≥ 1}`, establishing dilation inclusions, prefix counting bounds,
Rayleigh complementation on `ℕ_{>0}`, the explicit floor witness `⌊(N + 1) / α⌋₊`, the
irrational fractional-part membership criterion `N ∈ posSet α ↔ 1 - 1 / α < Int.fract (N / α)`,
the **Skolem–Bang disjointness theorem** (Skolem 1957, Bang 1957), and **Bang's inclusion theorem**
(Bang 1957), together with concrete non-dilation golden-ratio inclusions and rational sharpness
counterexamples.

## Main declarations

* `Beatty.posSet`: the positive Beatty set `{⌊k α⌋₊ : k ∈ ℕ, 0 < k} ⊆ ℕ` associated with `α : ℝ`.
* `Beatty.pos_of_mem_posSet`, `Beatty.zero_notMem_posSet`, `Beatty.natSeq_mem_posSet`,
  `Beatty.posSet_mul_subset`, `Beatty.card_Icc_filter_mem_posSet_le`,
  `Beatty.card_Icc_filter_mem_posSet_lt`, `Beatty.disjoint_posSet_of_holderConjugate`,
  `Beatty.posSet_union_of_holderConjugate`, `Beatty.mem_posSet_compl_iff_of_holderConjugate`:
  positivity, integer dilation inclusions, prefix counting bounds, and Rayleigh partition on
  `ℕ_{>0}`.
* `Beatty.notMem_posSet_of_le`, `Beatty.floor_succ_div_eq_of_natSeq_eq`,
  `Beatty.floor_succ_div_pos_of_mem_posSet`, `Beatty.natSeq_floor_succ_div_eq_of_mem_posSet`,
  `Beatty.mem_posSet_iff_fract`: upper-bound exclusion, explicit `⌊(N + 1) / α⌋₊` witness recovery,
  and the fractional-part membership criterion for irrational `α > 1`.
* `Beatty.disjoint_posSet_iff`: the **Skolem–Bang disjointness theorem** characterizing
  `Disjoint (posSet α) (posSet β)` for irrational `α > 1` and `β > 1` by the existence of positive
  integers `r, s > 0` with `r / α + s / β = 1`.
* `Beatty.posSet_subset_posSet_iff`: **Bang's inclusion theorem** characterizing
  `posSet β ⊆ posSet γ` for irrational `β > 1` and `γ > 1` by the existence of positive integers
  `r, s > 0` with `r * (1 - 1 / γ) + s / β = 1`.
* `Beatty.posSet_goldenRatio_pow_three_subset`,
  `Beatty.not_exists_rat_goldenRatio_pow_three_eq_mul`,
  `Beatty.not_exists_nat_goldenRatio_pow_three_eq_mul`,
  `Beatty.disjoint_posSet_two_mul_goldenRatio_three_mul_sq`,
  `Beatty.not_disjoint_posSet_three_three_halves`,
  `Beatty.not_disjoint_posSet_two_self`: concrete non-dilation golden-ratio witnesses and
  rational sharpness counterexamples.

## References

* Alex Ashburn, *On three conjectures of Kimberling concerning the array $\lfloor kφ^n\rfloor$*,
  arXiv:2610.05776 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Beatty

/-!
## Positive Beatty sets, dilation, prefix counting, and Rayleigh complementation
-/

section PosSet

/-- The positive Beatty set $B(\alpha) = \{\lfloor k \alpha \rfloor_+ : k \in \mathbb{N},\; k > 0\}$
associated with a real parameter $\alpha \in \mathbb{R}$. -/
@[expose]
noncomputable def posSet (α : ℝ) : Set ℕ :=
  natSeq α '' Set.Ioi 0

/-- Definitional unfolding of `Beatty.posSet`. -/
theorem posSet_def (α : ℝ) : posSet α = natSeq α '' Set.Ioi 0 :=
  rfl

/-- Membership in `Beatty.posSet α` is witnessed by a positive index $k > 0$ with
`natSeq α k = N`. -/
theorem mem_posSet_iff {α : ℝ} {N : ℕ} :
    N ∈ posSet α ↔ ∃ k : ℕ, 0 < k ∧ natSeq α k = N := by
  simp [posSet]

/-- Every positive-index Beatty term `natSeq α k` ($k > 0$) belongs to `posSet α`. -/
theorem natSeq_mem_posSet {α : ℝ} {k : ℕ} (hk : 0 < k) : natSeq α k ∈ posSet α :=
  ⟨k, hk, rfl⟩

/-- For $\alpha \ge 1$, every member of `posSet α` is strictly positive. -/
theorem pos_of_mem_posSet {α : ℝ} (hα : 1 ≤ α) {N : ℕ} (hN : N ∈ posSet α) : 0 < N := by
  obtain ⟨k, hk, rfl⟩ := hN
  exact natSeq_pos hα hk

/-- For $\alpha \ge 1$, $0$ does not belong to `posSet α`. -/
theorem zero_notMem_posSet {α : ℝ} (hα : 1 ≤ α) : 0 ∉ posSet α := by
  intro h0
  exact (pos_of_mem_posSet hα h0).ne rfl

/-- Natural-number scalar dilation identity `natSeq (r * α) k = natSeq α (k * r)`. -/
theorem natSeq_natCast_mul (α : ℝ) (r k : ℕ) :
    natSeq ((r : ℝ) * α) k = natSeq α (k * r) := by
  rw [natSeq_def, natSeq_def]
  congr 1
  push_cast
  ring

/-- For every $\alpha \in \mathbb{R}$ and every positive integer $r > 0$, the dilated positive
Beatty set `posSet (r * α)` is contained in `posSet α`. -/
theorem posSet_mul_subset {α : ℝ} {r : ℕ} (hr : 0 < r) :
    posSet ((r : ℝ) * α) ⊆ posSet α := by
  rintro N ⟨k, hk, rfl⟩
  rw [natSeq_natCast_mul]
  exact ⟨k * r, Nat.mul_pos hk hr, rfl⟩

private lemma lt_succ_div_of_natSeq_le {α : ℝ} (hα : 0 < α) {k X : ℕ}
    (hk : natSeq α k ≤ X) : (k : ℝ) < ((X : ℝ) + 1) / α := by
  rw [lt_div_iff₀ hα]
  by_contra hge
  push Not at hge
  have hcast : ((X + 1 : ℕ) : ℝ) ≤ (k : ℝ) * α := by
    push_cast
    exact hge
  have hfl : X + 1 ≤ natSeq α k := by
    rw [natSeq_def]
    exact Nat.le_floor hcast
  omega

/-- Prefix counting bound in floor form: for $\alpha > 1$ and $X \in \mathbb{N}$, the number of
elements of `posSet α` in $\{1, \dots, X\}$ is at most $\lfloor (X + 1) / \alpha \rfloor_+$. -/
theorem card_Icc_filter_mem_posSet_le {α : ℝ} (hα : 1 < α) (X : ℕ)
    [DecidablePred (· ∈ posSet α)] :
    ((Finset.Icc 1 X).filter (· ∈ posSet α)).card ≤ ⌊((X : ℝ) + 1) / α⌋₊ := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  let M : ℕ := ⌊((X : ℝ) + 1) / α⌋₊
  have hsub : (Finset.Icc 1 X).filter (· ∈ posSet α) ⊆ (Finset.Icc 1 M).image (natSeq α) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_posSet_iff] at hN
    obtain ⟨⟨_, hNX⟩, k, hk0, rfl⟩ := hN
    have hklt : (k : ℝ) < ((X : ℝ) + 1) / α := lt_succ_div_of_natSeq_le hα0 hNX
    have hkM : k ≤ M :=
      (Nat.le_floor_iff (div_nonneg (by positivity) hα0.le)).2 hklt.le
    exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk0, hkM⟩, rfl⟩
  calc
    ((Finset.Icc 1 X).filter (· ∈ posSet α)).card
        ≤ ((Finset.Icc 1 M).image (natSeq α)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 M).card := Finset.card_image_le
    _ = M := by simp [Nat.card_Icc]

/-- Strict real prefix counting bound: for $\alpha > 1$ and $X \in \mathbb{N}$, the number of
elements of `posSet α` in $\{1, \dots, X\}$ is strictly less than $(X + 1) / \alpha$. -/
theorem card_Icc_filter_mem_posSet_lt {α : ℝ} (hα : 1 < α) (X : ℕ)
    [DecidablePred (· ∈ posSet α)] :
    (((Finset.Icc 1 X).filter (· ∈ posSet α)).card : ℝ) < ((X : ℝ) + 1) / α := by
  classical
  have hα0 : 0 < α := zero_lt_one.trans hα
  let S := (Finset.Icc 1 X).filter (· ∈ posSet α)
  let M : ℕ := ⌊((X : ℝ) + 1) / α⌋₊
  let T := (Finset.Icc 1 M).filter (fun k ↦ natSeq α k ≤ X)
  by_cases hT : T.Nonempty
  · let kmax := T.max' hT
    have hkmax_mem : kmax ∈ T := Finset.max'_mem T hT
    have hkmax_le_X : natSeq α kmax ≤ X := (Finset.mem_filter.1 hkmax_mem).2
    have hkmax_lt : (kmax : ℝ) < ((X : ℝ) + 1) / α := lt_succ_div_of_natSeq_le hα0 hkmax_le_X
    have hST : S ⊆ (Finset.Icc 1 kmax).image (natSeq α) := by
      intro N hN
      simp only [S, Finset.mem_filter, Finset.mem_Icc, mem_posSet_iff] at hN
      obtain ⟨⟨_, hNX⟩, k, hk0, rfl⟩ := hN
      have hklt : (k : ℝ) < ((X : ℝ) + 1) / α := lt_succ_div_of_natSeq_le hα0 hNX
      have hkM : k ≤ M :=
        (Nat.le_floor_iff (div_nonneg (by positivity) hα0.le)).2 hklt.le
      have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk0, hkM⟩, hNX⟩
      exact Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨hk0, Finset.le_max' T k hkT⟩, rfl⟩
    have hcard : S.card ≤ kmax := by
      calc
        S.card ≤ ((Finset.Icc 1 kmax).image (natSeq α)).card := Finset.card_le_card hST
        _ ≤ (Finset.Icc 1 kmax).card := Finset.card_image_le
        _ = kmax := by simp [Nat.card_Icc]
    exact lt_of_le_of_lt (by exact_mod_cast hcard) hkmax_lt
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro N hN
      simp only [S, Finset.mem_filter, Finset.mem_Icc, mem_posSet_iff] at hN
      obtain ⟨⟨_, hNX⟩, k, hk0, rfl⟩ := hN
      have hklt : (k : ℝ) < ((X : ℝ) + 1) / α := lt_succ_div_of_natSeq_le hα0 hNX
      have hkM : k ≤ M :=
        (Nat.le_floor_iff (div_nonneg (by positivity) hα0.le)).2 hklt.le
      have hkT : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk0, hkM⟩, hNX⟩
      rw [hT] at hkT
      exact Finset.notMem_empty k hkT
    change (S.card : ℝ) < ((X : ℝ) + 1) / α
    rw [hS, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Rayleigh disjointness** on `Beatty.posSet`: for an irrational Hölder conjugate pair $(r, s)$,
`posSet r` and `posSet s` are disjoint. -/
theorem disjoint_posSet_of_holderConjugate {r s : ℝ} (hrs : r.HolderConjugate s)
    (hr : Irrational r) : Disjoint (posSet r) (posSet s) :=
  disjoint_natSeq_pos hrs hr

/-- **Rayleigh covering** on `Beatty.posSet`: for an irrational Hölder conjugate pair $(r, s)$,
`posSet r ∪ posSet s = Set.Ioi 0`. -/
theorem posSet_union_of_holderConjugate {r s : ℝ} (hrs : r.HolderConjugate s)
    (hr : Irrational r) : posSet r ∪ posSet s = Set.Ioi 0 :=
  natSeq_pos_union hrs hr

/-- **Rayleigh complementation** on $\mathbb{N}_{>0}$: for an irrational Hölder conjugate pair
$(r, s)$ and any positive integer $N > 0$, $N \in \mathrm{posSet}(s)$ iff
$N \notin \mathrm{posSet}(r)$. -/
theorem mem_posSet_compl_iff_of_holderConjugate {r s : ℝ} (hrs : r.HolderConjugate s)
    (hr : Irrational r) {N : ℕ} (hN : 0 < N) :
    N ∈ posSet s ↔ N ∉ posSet r := by
  constructor
  · intro hNs hNr
    exact Set.disjoint_left.1 (disjoint_posSet_of_holderConjugate hrs hr) hNr hNs
  · intro hNr
    have hmem : N ∈ posSet r ∪ posSet s := by
      rw [posSet_union_of_holderConjugate hrs hr]
      exact hN
    exact hmem.resolve_left hNr

end PosSet

/-!
## Explicit floor witness and fractional-part membership criterion
-/

section FractMembership

/-- If $\alpha \ge N + 1$, then $N \notin \mathrm{posSet}(\alpha)$. -/
theorem notMem_posSet_of_le {α : ℝ} {N : ℕ} (h : (N : ℝ) + 1 ≤ α) : N ∉ posSet α := by
  rintro ⟨k, hk0, hk_eq⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) h
  have hcast : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) * α := by
    push_cast
    nlinarith
  have hle : N + 1 ≤ natSeq α k := by
    rw [natSeq_def]
    exact Nat.le_floor hcast
  omega

/-- For $\alpha > 1$, if `natSeq α k = N`, then $k = \lfloor (N + 1) / \alpha \rfloor_+$. -/
theorem floor_succ_div_eq_of_natSeq_eq {α : ℝ} (hα : 1 < α) {k N : ℕ}
    (hk : natSeq α k = N) : ⌊((N : ℝ) + 1) / α⌋₊ = k := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [natSeq_def] at hk
  have hfl_le : (N : ℝ) ≤ (k : ℝ) * α := by
    rw [← hk]
    exact Nat.floor_le (mul_nonneg k.cast_nonneg hα0.le)
  have hfl_lt : (k : ℝ) * α < (N : ℝ) + 1 := by
    rw [← hk]
    exact Nat.lt_floor_add_one _
  rw [Nat.floor_eq_iff (div_nonneg (by positivity) hα0.le)]
  refine ⟨(le_div_iff₀ hα0).2 hfl_lt.le, (div_lt_iff₀ hα0).2 ?_⟩
  nlinarith

/-- If $\alpha > 1$ and $N \in \mathrm{posSet}(\alpha)$, then
$\lfloor (N + 1) / \alpha \rfloor_+ > 0$. -/
theorem floor_succ_div_pos_of_mem_posSet {α : ℝ} (hα : 1 < α) {N : ℕ}
    (hN : N ∈ posSet α) : 0 < ⌊((N : ℝ) + 1) / α⌋₊ := by
  obtain ⟨k, hk0, hEq⟩ := hN
  rwa [floor_succ_div_eq_of_natSeq_eq hα hEq]

/-- If $\alpha > 1$ and $N \in \mathrm{posSet}(\alpha)$, then $\lfloor (N + 1) / \alpha \rfloor_+$
is the unique witness satisfying `natSeq α ⌊(N + 1) / α⌋₊ = N`. -/
theorem natSeq_floor_succ_div_eq_of_mem_posSet {α : ℝ} (hα : 1 < α) {N : ℕ}
    (hN : N ∈ posSet α) : natSeq α ⌊((N : ℝ) + 1) / α⌋₊ = N := by
  obtain ⟨k, _, hEq⟩ := hN
  rwa [floor_succ_div_eq_of_natSeq_eq hα hEq]

/-- **Fractional-part membership criterion**: for irrational $\alpha > 1$ and $N \in \mathbb{N}$
(in particular every integer $N \ge 1$), $N \in \mathrm{posSet}(\alpha)$ if and only if
$1 - 1 / \alpha < \{N / \alpha\}$. -/
theorem mem_posSet_iff_fract {α : ℝ} (hα1 : 1 < α) (hα : Irrational α) {N : ℕ} :
    N ∈ posSet α ↔ 1 - 1 / α < Int.fract ((N : ℝ) / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hinv_lt : 1 / α < 1 := (div_lt_one hα0).2 hα1
  constructor
  · rintro ⟨k, hk0, hEq⟩
    rw [natSeq_def] at hEq
    have hle : (N : ℝ) ≤ (k : ℝ) * α := by
      rw [← hEq]
      exact Nat.floor_le (mul_nonneg k.cast_nonneg hα0.le)
    have hlt1 : (k : ℝ) * α < (N : ℝ) + 1 := by
      rw [← hEq]
      exact Nat.lt_floor_add_one _
    have hne : (N : ℝ) ≠ (k : ℝ) * α :=
      fun h ↦ (hα.natCast_mul hk0.ne').ne_nat N h.symm
    have hlt_kα : (N : ℝ) < (k : ℝ) * α := lt_of_le_of_ne hle hne
    have hdiv_lt : (N : ℝ) / α < (k : ℝ) := (div_lt_iff₀ hα0).2 hlt_kα
    have hdiv_gt : (k : ℝ) - 1 / α < (N : ℝ) / α := by
      rw [lt_div_iff₀ hα0]
      have hmul : ((k : ℝ) - 1 / α) * α = (k : ℝ) * α - 1 := by
        field_simp [hα0.ne']
      linarith
    have hfl : ⌊(N : ℝ) / α⌋ = (k : ℤ) - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [← Int.self_sub_floor, hfl]
    push_cast
    linarith
  · intro hfr
    have hdiv_nn : 0 ≤ (N : ℝ) / α := div_nonneg N.cast_nonneg hα0.le
    let m : ℤ := ⌊(N : ℝ) / α⌋
    have hm_nn : 0 ≤ m := Int.floor_nonneg.2 hdiv_nn
    let k : ℕ := m.toNat + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    have hk_cast : (k : ℝ) = (m : ℝ) + 1 := by
      dsimp only [k]
      rw [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, Int.toNat_of_nonneg hm_nn]
    have hfr_eq : Int.fract ((N : ℝ) / α) = (N : ℝ) / α - (m : ℝ) :=
      (Int.self_sub_floor ((N : ℝ) / α)).symm
    have hfr_lt : Int.fract ((N : ℝ) / α) < 1 := Int.fract_lt_one _
    have hdiv_lt_k : (N : ℝ) / α < (k : ℝ) := by linarith
    have hk_sub_lt : (k : ℝ) - 1 / α < (N : ℝ) / α := by linarith
    have hN_lt_kα : (N : ℝ) < (k : ℝ) * α := (div_lt_iff₀ hα0).1 hdiv_lt_k
    have hkα_lt : (k : ℝ) * α < (N : ℝ) + 1 := by
      have hmul : ((k : ℝ) - 1 / α) * α < (N : ℝ) := (lt_div_iff₀ hα0).1 hk_sub_lt
      have hid : ((k : ℝ) - 1 / α) * α = (k : ℝ) * α - 1 := by
        field_simp [hα0.ne']
      linarith
    refine ⟨k, hk_pos, ?_⟩
    rw [natSeq_def, Nat.floor_eq_iff (mul_nonneg k.cast_nonneg hα0.le)]
    exact ⟨hN_lt_kα.le, hkα_lt⟩

end FractMembership

/-!
## The Skolem–Bang disjointness theorem and Bang's inclusion theorem
-/

section SkolemBang

private lemma lt_fract_of_abs_sub_intCast_sub_lt {x t ε : ℝ} {p : ℤ}
    (hlo : 0 ≤ t - ε) (hhi : t + ε ≤ 1) (h : |x - (p : ℝ) - t| < ε) :
    t - ε < Int.fract x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hfl : ⌊x⌋ = p := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  rw [← Int.self_sub_floor, hfl]
  linarith

private lemma irrational_inv_of_irrational {x : ℝ} (hx : Irrational x) :
    Irrational (1 / x) := by
  simpa only [one_div] using hx.inv

private lemma eq_zero_of_intCast_mul_irrational_eq_intCast {ξ : ℝ} (hξ : Irrational ξ)
    {b m : ℤ} (h : (b : ℝ) * ξ = (m : ℝ)) : b = 0 ∧ m = 0 := by
  by_cases hb : b = 0
  · refine ⟨hb, ?_⟩
    rw [hb, Int.cast_zero, zero_mul] at h
    exact_mod_cast h.symm
  · exfalso
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
    have hrat : ξ = ((m / b : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq hbR (by linarith)
    exact hξ ⟨m / b, hrat.symm⟩

private lemma relation_eq_mul_minimal {ξ₁ ξ₂ : ℝ} (hξ₂ : Irrational ξ₂) {r : ℕ} (hr : 0 < r)
    {s c : ℤ} (hrsc : (r : ℝ) * ξ₁ + (s : ℝ) * ξ₂ = (c : ℝ))
    (hmin : ∀ r' : ℕ, r' < r → ¬ (0 < r' ∧ ∃ s' c' : ℤ, (r' : ℝ) * ξ₁ + (s' : ℝ) * ξ₂ = (c' : ℝ)))
    {a b m : ℤ} (habm : (a : ℝ) * ξ₁ + (b : ℝ) * ξ₂ = (m : ℝ)) :
    ∃ q : ℤ, a = q * (r : ℤ) ∧ b = q * s ∧ m = q * c := by
  have hrZ_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  let q : ℤ := a / (r : ℤ)
  let rem : ℤ := a % (r : ℤ)
  have hdiv : (r : ℤ) * q + rem = a := Int.mul_ediv_add_emod a (r : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg a hrZ_pos.ne'
  have hrem_lt : rem < (r : ℤ) := Int.emod_lt_of_pos a hrZ_pos
  let r' : ℕ := rem.toNat
  have hr'_cast : (r' : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
  have hr'_lt : r' < r := by omega
  have ha_cast : (a : ℝ) = (q : ℝ) * (r : ℝ) + (r' : ℝ) := by
    have hZ : a = q * (r : ℤ) + (r' : ℤ) := by
      rw [hr'_cast]
      linarith
    exact_mod_cast hZ
  have hrem_rel :
      (r' : ℝ) * ξ₁ + ((b - q * s : ℤ) : ℝ) * ξ₂ = ((m - q * c : ℤ) : ℝ) := by
    push_cast
    linear_combination habm - (q : ℝ) * hrsc - ha_cast * ξ₁
  have hr'_zero : r' = 0 := by
    by_contra hr'_ne
    have hr'_pos : 0 < r' := Nat.pos_of_ne_zero hr'_ne
    exact hmin r' hr'_lt ⟨hr'_pos, b - q * s, m - q * c, hrem_rel⟩
  have ha_eq : a = q * (r : ℤ) := by
    have hrem0 : rem = 0 := by omega
    linarith
  rw [hr'_zero, Nat.cast_zero, zero_mul, zero_add] at hrem_rel
  obtain ⟨hb0, hm0⟩ := eq_zero_of_intCast_mul_irrational_eq_intCast hξ₂ hrem_rel
  exact ⟨q, ha_eq, sub_eq_zero.1 hb0, sub_eq_zero.1 hm0⟩

private lemma isNonResonantModZ_const_fin_one {θ : ℝ} (hθ : Irrational θ) :
    UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ θ) := by
  rw [UnitAddTorus.isNonResonantModZ_iff]
  intro γ hγ m hm
  simp only [Fin.sum_univ_one] at hm
  obtain ⟨hγ0, _⟩ := eq_zero_of_intCast_mul_irrational_eq_intCast hθ hm
  exact hγ (funext fun i ↦ by rw [Fin.eq_zero i, hγ0]; rfl)

private lemma not_int_on_open_box_of_minimal_relation {ξ₁ ξ₂ : ℝ}
    (hξ₁1 : ξ₁ < 1) (hξ₂1 : ξ₂ < 1) (hξ₂ : Irrational ξ₂)
    (hno_both : ∀ N : ℕ, ¬ (1 - ξ₁ < Int.fract ((N : ℝ) * ξ₁) ∧
      1 - ξ₂ < Int.fract ((N : ℝ) * ξ₂)))
    {r : ℕ} (hr : 0 < r) {s c : ℤ}
    (hrsc : (r : ℝ) * ξ₁ + (s : ℝ) * ξ₂ = (c : ℝ))
    (hmin : ∀ r' : ℕ, r' < r → ¬ (0 < r' ∧ ∃ s' c' : ℤ, (r' : ℝ) * ξ₁ + (s' : ℝ) * ξ₂ = (c' : ℝ)))
    {x y : ℝ} (hx_lo : 1 - ξ₁ < x) (hx_hi : x < 1)
    (hy_lo : 1 - ξ₂ < y) (hy_hi : y < 1) (m : ℤ) :
    (r : ℝ) * x + (s : ℝ) * y ≠ (m : ℝ) := by
  intro hxy_eq
  let d : ℕ := Int.gcd (r : ℤ) s
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s.natAbs hr
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
  have hdZ_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
  -- Step 1: gcd(d, c) = 1 by minimality of `r`.
  let g : ℕ := Int.gcd (d : ℤ) c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c.natAbs hd_pos
  have hg_dvd_d : (g : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_left (d : ℤ) c
  have hd_dvd_r : (d : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_left (r : ℤ) s
  have hd_dvd_s : (d : ℤ) ∣ s := Int.gcd_dvd_right (r : ℤ) s
  have hg_dvd_rNat : g ∣ r := by exact_mod_cast dvd_trans hg_dvd_d hd_dvd_r
  have hg_dvd_s : (g : ℤ) ∣ s := dvd_trans hg_dvd_d hd_dvd_s
  have hg_dvd_c : (g : ℤ) ∣ c := Int.gcd_dvd_right (d : ℤ) c
  have hg_eq_one : g = 1 := by
    by_contra hg_ne
    have hg_gt : 1 < g := by omega
    let r₁ : ℕ := r / g
    let s₁ : ℤ := s / (g : ℤ)
    let c₁ : ℤ := c / (g : ℤ)
    have hr₁_pos : 0 < r₁ := Nat.div_pos (Nat.le_of_dvd hr hg_dvd_rNat) hg_pos
    have hr₁_lt : r₁ < r := Nat.div_lt_self hr hg_gt
    have hr_mul : (r : ℝ) = (g : ℝ) * (r₁ : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_rNat).symm
    have hs_mul : (s : ℝ) = (g : ℝ) * (s₁ : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_s).symm
    have hc_mul : (c : ℝ) = (g : ℝ) * (c₁ : ℝ) := by
      exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_c).symm
    have hgR_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg_pos.ne'
    have hrel₁ : (r₁ : ℝ) * ξ₁ + (s₁ : ℝ) * ξ₂ = (c₁ : ℝ) := by
      apply mul_left_cancel₀ hgR_ne
      linear_combination hrsc - hr_mul * ξ₁ - hs_mul * ξ₂ + hc_mul
    exact hmin r₁ hr₁_lt ⟨hr₁_pos, s₁, c₁, hrel₁⟩
  -- Step 2: Primitive quotient `(r₀, s₀)` and Bézout inverse `(u, v)`.
  have hd_dvd_rNat : d ∣ r := by exact_mod_cast hd_dvd_r
  let r₀ : ℕ := r / d
  let s₀ : ℤ := s / (d : ℤ)
  have hr_eq : r = d * r₀ := (Nat.mul_div_cancel' hd_dvd_rNat).symm
  have hs_eq : s = (d : ℤ) * s₀ := (Int.mul_ediv_cancel' hd_dvd_s).symm
  have hrR_eq : (r : ℝ) = (d : ℝ) * (r₀ : ℝ) := by exact_mod_cast hr_eq
  have hsR_eq : (s : ℝ) = (d : ℝ) * (s₀ : ℝ) := by exact_mod_cast hs_eq
  have hgcd_r₀s₀ : Int.gcd (r₀ : ℤ) s₀ = 1 := by
    have hs_abs : s.natAbs = d * s₀.natAbs := by
      rw [hs_eq, Int.natAbs_mul, Int.natAbs_natCast]
    have hmul : d * Int.gcd (r₀ : ℤ) s₀ = d * 1 := by
      calc
        d * Int.gcd (r₀ : ℤ) s₀ = d * Nat.gcd r₀ s₀.natAbs := rfl
        _ = Nat.gcd (d * r₀) (d * s₀.natAbs) := (Nat.gcd_mul_left d r₀ s₀.natAbs).symm
        _ = Nat.gcd r s.natAbs := by rw [← hr_eq, ← hs_abs]
        _ = d * 1 := by simp [d, Int.gcd]
    exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
  let u : ℤ := Int.gcdA (r₀ : ℤ) s₀
  let v : ℤ := Int.gcdB (r₀ : ℤ) s₀
  have huvZ : (r₀ : ℤ) * u + s₀ * v = 1 := by
    have h := Int.gcd_eq_gcd_ab (r₀ : ℤ) s₀
    rw [hgcd_r₀s₀, Nat.cast_one] at h
    exact h.symm
  have huv : (u : ℝ) * (r₀ : ℝ) + (v : ℝ) * (s₀ : ℝ) = 1 := by
    have hR : ((r₀ : ℤ) : ℝ) * (u : ℝ) + (s₀ : ℝ) * (v : ℝ) = 1 := by exact_mod_cast huvZ
    push_cast at hR
    linarith
  have hr₀s₀ : (r₀ : ℝ) * ξ₁ + (s₀ : ℝ) * ξ₂ = (c : ℝ) / (d : ℝ) := by
    rw [eq_div_iff hd_ne]
    linear_combination hrsc - hrR_eq * ξ₁ - hsR_eq * ξ₂
  let τ : ℝ := -(v : ℝ) * ξ₁ + (u : ℝ) * ξ₂
  have hξ₁_eq : ξ₁ = (u : ℝ) * ((c : ℝ) / (d : ℝ)) - (s₀ : ℝ) * τ := by
    dsimp only [τ]
    linear_combination (u : ℝ) * hr₀s₀ - ξ₁ * huv
  have hξ₂_eq : ξ₂ = (v : ℝ) * ((c : ℝ) / (d : ℝ)) + (r₀ : ℝ) * τ := by
    dsimp only [τ]
    linear_combination (v : ℝ) * hr₀s₀ - ξ₂ * huv
  -- Step 3: `d * τ` is irrational.
  have hdτ_irr : Irrational ((d : ℝ) * τ) := by
    rintro ⟨z, hz⟩
    let n : ℤ := z.num
    let qd : ℕ := z.den
    have hqd_pos : 0 < qd := z.den_pos
    have hzR : (qd : ℝ) * ((d : ℝ) * τ) = (n : ℝ) := by
      rw [← hz]
      exact_mod_cast Rat.den_mul_eq_num z
    have htau_rel :
        ((-(qd : ℤ) * (d : ℤ) * v : ℤ) : ℝ) * ξ₁ +
          (((qd : ℤ) * (d : ℤ) * u : ℤ) : ℝ) * ξ₂ = (n : ℝ) := by
      dsimp only [τ] at hzR
      push_cast
      linear_combination hzR
    obtain ⟨k, hk1, hk2, _⟩ := relation_eq_mul_minimal hξ₂ hr hrsc hmin htau_rel
    have hk1' : -(qd : ℤ) * (d : ℤ) * v = k * (d : ℤ) * (r₀ : ℤ) := by
      have hrZ : (r : ℤ) = (d : ℤ) * (r₀ : ℤ) := by exact_mod_cast hr_eq
      rw [hk1, hrZ]
      ring
    have hk2' : (qd : ℤ) * (d : ℤ) * u = k * (d : ℤ) * s₀ := by
      rw [hk2, hs_eq]
      ring
    have hcomb : (qd : ℤ) * (d : ℤ) = 0 := by
      calc
        (qd : ℤ) * (d : ℤ) = (qd : ℤ) * (d : ℤ) * ((r₀ : ℤ) * u + s₀ * v) := by
          rw [huvZ, mul_one]
        _ = (r₀ : ℤ) * ((qd : ℤ) * (d : ℤ) * u) - s₀ * (-(qd : ℤ) * (d : ℤ) * v) := by ring
        _ = (r₀ : ℤ) * (k * (d : ℤ) * s₀) - s₀ * (k * (d : ℤ) * (r₀ : ℤ)) := by rw [hk1', hk2']
        _ = 0 := by ring
    have hqdZ_pos : (0 : ℤ) < (qd : ℤ) * (d : ℤ) :=
      mul_pos (by exact_mod_cast hqd_pos) hdZ_pos
    omega
  -- Step 4: Solve `l * d + k₀ * c = m` via `gcd(d, c) = 1` and expand `(x, y)`.
  let a' : ℤ := Int.gcdA (d : ℤ) c
  let b' : ℤ := Int.gcdB (d : ℤ) c
  have hab' : (d : ℤ) * a' + c * b' = 1 := by
    have h : (g : ℤ) = (d : ℤ) * a' + c * b' := Int.gcd_eq_gcd_ab (d : ℤ) c
    rw [hg_eq_one, Nat.cast_one] at h
    exact h.symm
  let k₀ : ℕ := ((m * b') % (d : ℤ)).toNat
  have hk₀_cast : (k₀ : ℤ) = (m * b') % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ_pos.ne')
  let l : ℤ := m * a' + ((m * b') / (d : ℤ)) * c
  have hlm : l * (d : ℤ) + (k₀ : ℤ) * c = m := by
    have hdiv_mb : (d : ℤ) * ((m * b') / (d : ℤ)) + (k₀ : ℤ) = m * b' := by
      rw [hk₀_cast]
      exact Int.mul_ediv_add_emod (m * b') (d : ℤ)
    dsimp only [l]
    linear_combination m * hab' + c * hdiv_mb
  have hxy_div : (r₀ : ℝ) * x + (s₀ : ℝ) * y = (l : ℝ) + (k₀ : ℝ) * ((c : ℝ) / (d : ℝ)) := by
    have h1 : (r₀ : ℝ) * x + (s₀ : ℝ) * y = (m : ℝ) / (d : ℝ) := by
      rw [eq_div_iff hd_ne]
      linear_combination hxy_eq - hrR_eq * x - hsR_eq * y
    have hlmR : (m : ℝ) = (l : ℝ) * (d : ℝ) + (k₀ : ℝ) * (c : ℝ) := by exact_mod_cast hlm.symm
    rw [h1, hlmR]
    field_simp [hd_ne]
  let τ₀ : ℝ := -(v : ℝ) * x + (u : ℝ) * y
  have hx_eq : x = (u : ℝ) * (l : ℝ) + (k₀ : ℝ) * (u : ℝ) * ((c : ℝ) / (d : ℝ)) -
      (s₀ : ℝ) * τ₀ := by
    dsimp only [τ₀]
    linear_combination (u : ℝ) * hxy_div - x * huv
  have hy_eq : y = (v : ℝ) * (l : ℝ) + (k₀ : ℝ) * (v : ℝ) * ((c : ℝ) / (d : ℝ)) +
      (r₀ : ℝ) * τ₀ := by
    dsimp only [τ₀]
    linear_combination (v : ℝ) * hxy_div - y * huv
  -- Step 5: 1D Kronecker approximation along `q ↦ q * (d * τ)`.
  let ε : ℝ :=
    min (min ((x - (1 - ξ₁)) / 2) ((1 - x) / 2)) (min ((y - (1 - ξ₂)) / 2) ((1 - y) / 2))
  have hε : 0 < ε :=
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let M : ℝ := (r₀ : ℝ) + |(s₀ : ℝ)| + 1
  have hM : 0 < M := by positivity
  obtain ⟨q, pvec, hqp⟩ :=
    UnitAddTorus.exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ
      (isNonResonantModZ_const_fin_one hdτ_irr)
      (fun _ : Fin 1 ↦ τ₀ - (k₀ : ℝ) * τ) (div_pos hε hM)
  let p : ℤ := pvec 0
  let δ : ℝ := (q : ℝ) * ((d : ℝ) * τ) - (p : ℝ) - (τ₀ - (k₀ : ℝ) * τ)
  have hδ : |δ| < ε / M := hqp 0
  let N : ℕ := d * q + k₀
  let p₁ : ℤ := (q : ℤ) * u * c - u * l - s₀ * p
  let p₂ : ℤ := (q : ℤ) * v * c - v * l + (r₀ : ℤ) * p
  have herr₁ : (N : ℝ) * ξ₁ - (p₁ : ℝ) - x = -(s₀ : ℝ) * δ := by
    dsimp only [N, p₁, δ]
    rw [hξ₁_eq, hx_eq]
    push_cast
    field_simp [hd_ne]
    ring
  have herr₂ : (N : ℝ) * ξ₂ - (p₂ : ℝ) - y = (r₀ : ℝ) * δ := by
    dsimp only [N, p₂, δ]
    rw [hξ₂_eq, hy_eq]
    push_cast
    field_simp [hd_ne]
    ring
  have hr₀_nn : (0 : ℝ) ≤ (r₀ : ℝ) := Nat.cast_nonneg r₀
  have habs₁ : |(N : ℝ) * ξ₁ - (p₁ : ℝ) - x| < ε := by
    rw [herr₁, abs_mul, abs_neg]
    have hs₀_lt : |(s₀ : ℝ)| < M := by
      dsimp only [M]
      linarith
    calc
      |(s₀ : ℝ)| * |δ| ≤ |(s₀ : ℝ)| * (ε / M) :=
        mul_le_mul_of_nonneg_left hδ.le (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_right hs₀_lt (div_pos hε hM)
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have habs₂ : |(N : ℝ) * ξ₂ - (p₂ : ℝ) - y| < ε := by
    rw [herr₂, abs_mul, abs_of_nonneg hr₀_nn]
    have hr₀_lt : (r₀ : ℝ) < M := by
      dsimp only [M]
      linarith [abs_nonneg (s₀ : ℝ)]
    calc
      (r₀ : ℝ) * |δ| ≤ (r₀ : ℝ) * (ε / M) :=
        mul_le_mul_of_nonneg_left hδ.le hr₀_nn
      _ < M * (ε / M) := mul_lt_mul_of_pos_right hr₀_lt (div_pos hε hM)
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hε_x1 : ε ≤ (x - (1 - ξ₁)) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_x2 : ε ≤ (1 - x) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_y1 : ε ≤ (y - (1 - ξ₂)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_y2 : ε ≤ (1 - y) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hfr₁ : 1 - ξ₁ < Int.fract ((N : ℝ) * ξ₁) := by
    have hlt := lt_fract_of_abs_sub_intCast_sub_lt (by linarith) (by linarith) habs₁
    linarith
  have hfr₂ : 1 - ξ₂ < Int.fract ((N : ℝ) * ξ₂) := by
    have hlt := lt_fract_of_abs_sub_intCast_sub_lt (by linarith) (by linarith) habs₂
    linarith
  exact hno_both N ⟨hfr₁, hfr₂⟩

/-- **Skolem–Bang disjointness theorem** (Skolem 1957, Bang 1957): for irrational real numbers
$\alpha > 1$ and $\beta > 1$, the positive Beatty sets `posSet α` and `posSet β` are disjoint if
and only if there exist positive integers $r, s > 0$ such that $r / \alpha + s / \beta = 1$. -/
theorem disjoint_posSet_iff {α β : ℝ} (hα1 : 1 < α) (hβ1 : 1 < β)
    (hα : Irrational α) (hβ : Irrational β) :
    Disjoint (posSet α) (posSet β) ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (r : ℝ) / α + (s : ℝ) / β = 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  constructor
  · intro hdisj
    classical
    let ξ₁ : ℝ := 1 / α
    let ξ₂ : ℝ := 1 / β
    have hξ₁0 : 0 < ξ₁ := one_div_pos.2 hα0
    have hξ₁1 : ξ₁ < 1 := (div_lt_one hα0).2 hα1
    have hξ₂0 : 0 < ξ₂ := one_div_pos.2 hβ0
    have hξ₂1 : ξ₂ < 1 := (div_lt_one hβ0).2 hβ1
    have hξ₁_irr : Irrational ξ₁ := irrational_inv_of_irrational hα
    have hξ₂_irr : Irrational ξ₂ := irrational_inv_of_irrational hβ
    have hno_both : ∀ N : ℕ, ¬ (1 - ξ₁ < Int.fract ((N : ℝ) * ξ₁) ∧
        1 - ξ₂ < Int.fract ((N : ℝ) * ξ₂)) := by
      intro N ⟨h1, h2⟩
      have hNα : N ∈ posSet α := by
        rw [mem_posSet_iff_fract hα1 hα]
        simpa only [ξ₁, mul_one_div] using h1
      have hNβ : N ∈ posSet β := by
        rw [mem_posSet_iff_fract hβ1 hβ]
        simpa only [ξ₂, mul_one_div] using h2
      exact Set.disjoint_left.1 hdisj hNα hNβ
    -- `[ξ₁, ξ₂]` must be resonant modulo `ℤ²`.
    have hres : ¬ UnitAddTorus.IsNonResonantModZ (![ξ₁, ξ₂] : Fin 2 → ℝ) := by
      intro hnonres
      let t : Fin 2 → ℝ := ![1 - ξ₁ / 2, 1 - ξ₂ / 2]
      let ε : ℝ := min (ξ₁ / 4) (ξ₂ / 4)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      obtain ⟨N, p, hNp⟩ :=
        UnitAddTorus.exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ hnonres t hε
      have h0 : |(N : ℝ) * ξ₁ - (p 0 : ℝ) - (1 - ξ₁ / 2)| < ε := by simpa [t] using hNp 0
      have h1 : |(N : ℝ) * ξ₂ - (p 1 : ℝ) - (1 - ξ₂ / 2)| < ε := by simpa [t] using hNp 1
      have hε₁ : ε ≤ ξ₁ / 4 := min_le_left _ _
      have hε₂ : ε ≤ ξ₂ / 4 := min_le_right _ _
      have hfr₁ : 1 - ξ₁ < Int.fract ((N : ℝ) * ξ₁) := by
        have hlt := lt_fract_of_abs_sub_intCast_sub_lt (by linarith) (by linarith) h0
        linarith
      have hfr₂ : 1 - ξ₂ < Int.fract ((N : ℝ) * ξ₂) := by
        have hlt := lt_fract_of_abs_sub_intCast_sub_lt (by linarith) (by linarith) h1
        linarith
      exact hno_both N ⟨hfr₁, hfr₂⟩
    -- Extract a nontrivial integer relation with minimal positive first coefficient `r`.
    have hex_rel : ∃ r : ℕ, 0 < r ∧ ∃ s c : ℤ, (r : ℝ) * ξ₁ + (s : ℝ) * ξ₂ = (c : ℝ) := by
      rw [UnitAddTorus.isNonResonantModZ_iff] at hres
      push Not at hres
      obtain ⟨γ, hγ, m, hm⟩ := hres
      rw [Fin.sum_univ_two] at hm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm
      have hγ0 : γ 0 ≠ 0 := by
        intro h0
        rw [h0, Int.cast_zero, zero_mul, zero_add] at hm
        obtain ⟨h1, _⟩ := eq_zero_of_intCast_mul_irrational_eq_intCast hξ₂_irr hm
        exact hγ (funext fun i ↦ by fin_cases i <;> assumption)
      rcases lt_or_gt_of_ne hγ0 with hneg | hpos
      · refine ⟨(-γ 0).toNat, by omega, -γ 1, -m, ?_⟩
        have hcast : ((-γ 0).toNat : ℤ) = -γ 0 := Int.toNat_of_nonneg (by omega)
        have hcastR : (((-γ 0).toNat : ℕ) : ℝ) = -(γ 0 : ℝ) := by exact_mod_cast hcast
        rw [hcastR]
        push_cast
        linarith
      · refine ⟨(γ 0).toNat, by omega, γ 1, m, ?_⟩
        have hcast : ((γ 0).toNat : ℤ) = γ 0 := Int.toNat_of_nonneg hpos.le
        have hcastR : (((γ 0).toNat : ℕ) : ℝ) = (γ 0 : ℝ) := by exact_mod_cast hcast
        rwa [hcastR]
    let r : ℕ := Nat.find hex_rel
    obtain ⟨hr_pos, s, c, hrsc⟩ := Nat.find_spec hex_rel
    have hr_min : ∀ r' : ℕ, r' < r →
        ¬ (0 < r' ∧ ∃ s' c' : ℤ, (r' : ℝ) * ξ₁ + (s' : ℝ) * ξ₂ = (c' : ℝ)) :=
      fun _ hlt ↦ Nat.find_min hex_rel hlt
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0, Int.cast_zero, zero_mul, add_zero] at hrsc
      have hrZ : (((r : ℤ) : ℝ)) * ξ₁ = (c : ℝ) := by exact_mod_cast hrsc
      obtain ⟨hr0, _⟩ := eq_zero_of_intCast_mul_irrational_eq_intCast hξ₁_irr hrZ
      omega
    have hno_int : ∀ {x y : ℝ}, 1 - ξ₁ < x → x < 1 → 1 - ξ₂ < y → y < 1 →
        ∀ m : ℤ, (r : ℝ) * x + (s : ℝ) * y ≠ (m : ℝ) :=
      fun hx1 hx2 hy1 hy2 m ↦ not_int_on_open_box_of_minimal_relation
        hξ₁1 hξ₂1 hξ₂_irr hno_both hr_pos hrsc hr_min hx1 hx2 hy1 hy2 m
    -- Deduce `0 < s`.
    have hs_pos : 0 < s := by
      rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
      · exfalso
        let s' : ℕ := (-s).toNat
        have hs'_pos : 0 < s' := by omega
        have hs'_cast : (s : ℝ) = -(s' : ℝ) := by
          have hZ : s = -(s' : ℤ) := by omega
          exact_mod_cast hZ
        have hrR_pos : 0 < (r : ℝ) := Nat.cast_pos.2 hr_pos
        have hs'R_pos : 0 < (s' : ℝ) := Nat.cast_pos.2 hs'_pos
        let δ₀ : ℝ := min ((r : ℝ) * ξ₁) ((s' : ℝ) * ξ₂) / 2
        have hδ₀_pos : 0 < δ₀ := div_pos (lt_min (by positivity) (by positivity)) (by norm_num)
        have hδ₀_lt_r : δ₀ < (r : ℝ) * ξ₁ := by
          dsimp only [δ₀]
          have hle : min ((r : ℝ) * ξ₁) ((s' : ℝ) * ξ₂) ≤ (r : ℝ) * ξ₁ := min_le_left _ _
          linarith [mul_pos hrR_pos hξ₁0]
        have hδ₀_lt_s : δ₀ < (s' : ℝ) * ξ₂ := by
          dsimp only [δ₀]
          have hle : min ((r : ℝ) * ξ₁) ((s' : ℝ) * ξ₂) ≤ (s' : ℝ) * ξ₂ := min_le_right _ _
          linarith [mul_pos hs'R_pos hξ₂0]
        let x : ℝ := 1 - δ₀ / (r : ℝ)
        let y : ℝ := 1 - δ₀ / (s' : ℝ)
        have hx_lo : 1 - ξ₁ < x := by
          dsimp only [x]
          have hdiv : δ₀ / (r : ℝ) < ξ₁ := (div_lt_iff₀ hrR_pos).2 (by linarith)
          linarith
        have hx_hi : x < 1 := by
          dsimp only [x]
          have hdiv : 0 < δ₀ / (r : ℝ) := div_pos hδ₀_pos hrR_pos
          linarith
        have hy_lo : 1 - ξ₂ < y := by
          dsimp only [y]
          have hdiv : δ₀ / (s' : ℝ) < ξ₂ := (div_lt_iff₀ hs'R_pos).2 (by linarith)
          linarith
        have hy_hi : y < 1 := by
          dsimp only [y]
          have hdiv : 0 < δ₀ / (s' : ℝ) := div_pos hδ₀_pos hs'R_pos
          linarith
        refine hno_int hx_lo hx_hi hy_lo hy_hi ((r : ℤ) - (s' : ℤ)) ?_
        dsimp only [x, y]
        rw [hs'_cast]
        push_cast
        field_simp [hrR_pos.ne', hs'R_pos.ne']
        ring
      · exact hs_pos
    -- Deduce `c = 1`.
    let snat : ℕ := s.toNat
    have hsnat_pos : 0 < snat := by omega
    have hsnat_cast : (snat : ℝ) = (s : ℝ) := by
      have hZ : (snat : ℤ) = s := Int.toNat_of_nonneg hs_pos.le
      exact_mod_cast hZ
    have hc_pos : 0 < c := by
      have hcR_pos : 0 < (c : ℝ) := by
        rw [← hrsc, ← hsnat_cast]
        positivity
      exact_mod_cast hcR_pos
    have hc_eq_one : c = 1 := by
      by_contra hc_ne
      have hc_ge : 2 ≤ c := by omega
      have hcR_gt : 1 < (c : ℝ) := by
        have h2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge
        linarith
      have hcR_pos : 0 < (c : ℝ) := zero_lt_one.trans hcR_gt
      let x : ℝ := 1 - ξ₁ / (c : ℝ)
      let y : ℝ := 1 - ξ₂ / (c : ℝ)
      have hx_lo : 1 - ξ₁ < x := by
        dsimp only [x]
        have hlt : ξ₁ / (c : ℝ) < ξ₁ := div_lt_self hξ₁0 hcR_gt
        linarith
      have hx_hi : x < 1 := by
        dsimp only [x]
        have hpos : 0 < ξ₁ / (c : ℝ) := div_pos hξ₁0 hcR_pos
        linarith
      have hy_lo : 1 - ξ₂ < y := by
        dsimp only [y]
        have hlt : ξ₂ / (c : ℝ) < ξ₂ := div_lt_self hξ₂0 hcR_gt
        linarith
      have hy_hi : y < 1 := by
        dsimp only [y]
        have hpos : 0 < ξ₂ / (c : ℝ) := div_pos hξ₂0 hcR_pos
        linarith
      refine hno_int hx_lo hx_hi hy_lo hy_hi ((r : ℤ) + s - 1) ?_
      dsimp only [x, y]
      push_cast
      field_simp [hcR_pos.ne']
      linarith
    refine ⟨r, snat, hr_pos, hsnat_pos, ?_⟩
    have hid : (r : ℝ) * ξ₁ + (snat : ℝ) * ξ₂ = 1 := by
      rw [hsnat_cast, hrsc, hc_eq_one, Int.cast_one]
    simpa only [ξ₁, ξ₂, mul_one_div] using hid
  · rintro ⟨r, s, hr, hs, hrs⟩
    let α' : ℝ := α / (r : ℝ)
    let β' : ℝ := β / (s : ℝ)
    have hrR : 0 < (r : ℝ) := Nat.cast_pos.2 hr
    have hsR : 0 < (s : ℝ) := Nat.cast_pos.2 hs
    have hconj : α'.HolderConjugate β' :=
      ⟨by rw [inv_div, inv_div, inv_one]; exact hrs, div_pos hα0 hrR, div_pos hβ0 hsR⟩
    have hα'_irr : Irrational α' := by
      rintro ⟨q, hq⟩
      have hα_rat : α = (((r : ℚ) * q : ℚ) : ℝ) := by
        push_cast
        rw [hq]
        exact (mul_div_cancel₀ α hrR.ne').symm
      exact hα ⟨(r : ℚ) * q, hα_rat.symm⟩
    have hα_eq : α = (r : ℝ) * α' := (mul_div_cancel₀ α hrR.ne').symm
    have hβ_eq : β = (s : ℝ) * β' := (mul_div_cancel₀ β hsR.ne').symm
    have hsub_α : posSet α ⊆ posSet α' := hα_eq ▸ posSet_mul_subset hr
    have hsub_β : posSet β ⊆ posSet β' := hβ_eq ▸ posSet_mul_subset hs
    exact (disjoint_posSet_of_holderConjugate hconj hα'_irr).mono hsub_α hsub_β

/-- **Bang's inclusion theorem** (Bang 1957): for irrational real numbers $\beta > 1$ and
$\gamma > 1$, the inclusion `posSet β ⊆ posSet γ` holds if and only if there exist positive
integers $r, s > 0$ such that $r (1 - 1 / \gamma) + s / \beta = 1$. -/
theorem posSet_subset_posSet_iff {β γ : ℝ} (hβ1 : 1 < β) (hγ1 : 1 < γ)
    (hβ : Irrational β) (hγ : Irrational γ) :
    posSet β ⊆ posSet γ ↔
      ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (r : ℝ) * (1 - 1 / γ) + (s : ℝ) / β = 1 := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ1
  have hγ_sub : 0 < γ - 1 := sub_pos.2 hγ1
  let γ' : ℝ := γ / (γ - 1)
  have hconj : γ.HolderConjugate γ' := by
    refine ⟨?_, hγ0, div_pos hγ0 hγ_sub⟩
    rw [inv_div, inv_one]
    field_simp [hγ0.ne']
    ring
  have hγ'1 : 1 < γ' := hconj.symm.lt
  have hγ'_irr : Irrational γ' := irrational_of_holderConjugate hconj hγ
  have hsub_iff_disj : posSet β ⊆ posSet γ ↔ Disjoint (posSet γ') (posSet β) := by
    constructor
    · intro hsub
      exact (disjoint_posSet_of_holderConjugate hconj hγ).symm.mono_right hsub
    · intro hdisj N hNβ
      have hN0 : 0 < N := pos_of_mem_posSet hβ1.le hNβ
      have hNnot : N ∉ posSet γ' := fun hNγ' ↦ Set.disjoint_left.1 hdisj hNγ' hNβ
      exact (mem_posSet_compl_iff_of_holderConjugate hconj.symm hγ'_irr hN0).2 hNnot
  have hinv_γ' : ∀ r : ℕ, (r : ℝ) / γ' = (r : ℝ) * (1 - 1 / γ) := by
    intro r
    dsimp only [γ']
    field_simp [hγ0.ne', hγ_sub.ne']
  rw [hsub_iff_disj, disjoint_posSet_iff hγ'1 hβ1 hγ'_irr hβ]
  simp_rw [hinv_γ']

end SkolemBang

/-!
## Concrete non-dilation golden-ratio witnesses and sharpness counterexamples
-/

section Examples

private lemma goldenRatio_cube_eq : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
  calc
    Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
    _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
    _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring

private lemma irrational_goldenRatio_sq : Irrational (Real.goldenRatio ^ 2) := by
  rw [Real.goldenRatio_sq]
  simpa using Real.goldenRatio_irrational.add_natCast 1

private lemma irrational_goldenRatio_cube : Irrational (Real.goldenRatio ^ 3) := by
  rw [goldenRatio_cube_eq]
  simpa using (Real.goldenRatio_irrational.natCast_mul (by norm_num : 2 ≠ 0)).add_natCast 1

/-- Concrete non-dilation Bang inclusion witness: $B(\varphi^3) \subseteq B(\varphi)$ for the
golden ratio $\varphi$, witnessed by $(r, s) = (2, 1)$ since
$2(1 - 1 / \varphi) + 1 / \varphi^3 = 1$. -/
theorem posSet_goldenRatio_pow_three_subset :
    posSet (Real.goldenRatio ^ 3) ⊆ posSet Real.goldenRatio := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ0 : 0 < Real.goldenRatio := zero_lt_one.trans hφ1
  have hφ3_1 : 1 < Real.goldenRatio ^ 3 := by
    rw [goldenRatio_cube_eq]
    linarith
  rw [posSet_subset_posSet_iff hφ3_1 hφ1 irrational_goldenRatio_cube Real.goldenRatio_irrational]
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  have hsq := Real.goldenRatio_sq
  have hcube := goldenRatio_cube_eq
  generalize Real.goldenRatio = φ at hφ0 hsq hcube ⊢
  push_cast
  field_simp [hφ0.ne']
  nlinarith

/-- The ratio $\varphi^3 / \varphi = \varphi^2$ is irrational, so $\varphi^3$ is not a rational
multiple of $\varphi$. -/
theorem not_exists_rat_goldenRatio_pow_three_eq_mul :
    ¬ ∃ q : ℚ, Real.goldenRatio ^ 3 = (q : ℝ) * Real.goldenRatio := by
  rintro ⟨q, hq⟩
  have hφ0 : Real.goldenRatio ≠ 0 := (zero_lt_one.trans Real.one_lt_goldenRatio).ne'
  have hsq_eq : Real.goldenRatio ^ 2 = (q : ℝ) := by
    have hmul : Real.goldenRatio ^ 2 * Real.goldenRatio = (q : ℝ) * Real.goldenRatio := by
      calc
        Real.goldenRatio ^ 2 * Real.goldenRatio = Real.goldenRatio ^ 3 := by ring
        _ = (q : ℝ) * Real.goldenRatio := hq
    exact mul_right_cancel₀ hφ0 hmul
  exact irrational_goldenRatio_sq ⟨q, hsq_eq.symm⟩

/-- In particular, $\varphi^3$ is not a natural-number multiple of $\varphi$, showing that
`posSet_goldenRatio_pow_three_subset` strictly goes beyond `posSet_mul_subset`. -/
theorem not_exists_nat_goldenRatio_pow_three_eq_mul :
    ¬ ∃ r : ℕ, Real.goldenRatio ^ 3 = (r : ℝ) * Real.goldenRatio := by
  rintro ⟨r, hr⟩
  exact not_exists_rat_goldenRatio_pow_three_eq_mul ⟨(r : ℚ), by simpa using hr⟩

/-- Concrete non-conjugate Skolem–Bang disjointness witness: $B(2\varphi)$ and $B(3\varphi^2)$
are disjoint (`(r, s) = (2, 3)`), whereas $(2\varphi)^{-1} + (3\varphi^2)^{-1} < 1$. -/
theorem disjoint_posSet_two_mul_goldenRatio_three_mul_sq :
    Disjoint (posSet (2 * Real.goldenRatio)) (posSet (3 * Real.goldenRatio ^ 2)) ∧
      1 / (2 * Real.goldenRatio) + 1 / (3 * Real.goldenRatio ^ 2) < 1 := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ0 : 0 < Real.goldenRatio := zero_lt_one.trans hφ1
  have hsq := Real.goldenRatio_sq
  have hα1 : 1 < 2 * Real.goldenRatio := by linarith
  have hβ1 : 1 < 3 * Real.goldenRatio ^ 2 := by nlinarith
  have hα_irr : Irrational (2 * Real.goldenRatio) :=
    Real.goldenRatio_irrational.natCast_mul (by norm_num : 2 ≠ 0)
  have hβ_irr : Irrational (3 * Real.goldenRatio ^ 2) :=
    irrational_goldenRatio_sq.natCast_mul (by norm_num : 3 ≠ 0)
  refine ⟨?_, ?_⟩
  · rw [disjoint_posSet_iff hα1 hβ1 hα_irr hβ_irr]
    refine ⟨2, 3, by norm_num, by norm_num, ?_⟩
    generalize Real.goldenRatio = φ at hφ0 hsq ⊢
    push_cast
    field_simp [hφ0.ne']
    nlinarith
  · generalize Real.goldenRatio = φ at hφ1 hφ0 hsq ⊢
    rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one (by positivity)]
    nlinarith

/-- Sharpness witness for `Irrational` in `disjoint_posSet_iff`: the distinct rationals
$\alpha = 3 > 1$ and $\beta = 3 / 2 > 1$ satisfy $1 / 3 + 1 / (3 / 2) = 1$, yet
$3 \in \mathrm{posSet}(3) \cap \mathrm{posSet}(3 / 2)$, so `posSet 3` and `posSet (3 / 2)` are
not disjoint. -/
theorem not_disjoint_posSet_three_three_halves :
    (1 : ℝ) / 3 + (1 : ℝ) / (3 / 2 : ℝ) = 1 ∧
      3 ∈ posSet 3 ∧ 3 ∈ posSet (3 / 2 : ℝ) ∧
      ¬ Disjoint (posSet 3) (posSet (3 / 2 : ℝ)) := by
  have h3_left : 3 ∈ posSet 3 := by
    refine ⟨1, by norm_num, ?_⟩
    rw [natSeq_def, Nat.floor_eq_iff (by norm_num)]
    norm_num
  have h3_right : 3 ∈ posSet (3 / 2 : ℝ) := by
    refine ⟨2, by norm_num, ?_⟩
    rw [natSeq_def, Nat.floor_eq_iff (by norm_num)]
    norm_num
  exact ⟨by norm_num, h3_left, h3_right,
    fun hd ↦ Set.disjoint_left.1 hd h3_left h3_right⟩

/-- Symmetric rational sharpness witness at $\alpha = \beta = 2$: $1 / 2 + 1 / 2 = 1$, yet
$2 \in \mathrm{posSet}(2)$ and `¬ Disjoint (posSet 2) (posSet 2)`. -/
theorem not_disjoint_posSet_two_self :
    (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 ∧ 2 ∈ posSet 2 ∧ ¬ Disjoint (posSet 2) (posSet 2) := by
  have h2 : 2 ∈ posSet 2 := by
    refine ⟨1, by norm_num, ?_⟩
    rw [natSeq_def, Nat.floor_eq_iff (by norm_num)]
    norm_num
  exact ⟨by norm_num, h2, fun hd ↦ Set.disjoint_left.1 hd h2 h2⟩

end Examples

end Beatty
