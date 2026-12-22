module

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Schur Numbers and Multicolor Triangle-Free Edge Colorings

This module develops Schur numbers `Nat.schurNumber r` and connects them to multicolor triangle
Ramsey numbers `SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 3)`:

1. **Schur Ramsey predicate and attainment**: `Nat.IsSchurRamsey n r` asserts `n > 0` and that
   every `r`-coloring of `{1, ..., n}` admits a monochromatic solution to `x + y = z`. Pulling
   back a coloring along difference distances on `K_M` yields Schur's theorem and the upper bound
   `Nat.schurNumber r < SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 3)`.
2. **Schur's recurrence and exponential lower bound**: doubling a sum-free `(r - 1)`-coloring
   around a middle block gives `3 * schurNumber (r - 1) - 1 ≤ schurNumber r` (`1 ≤ r`) and hence
   `(3 ^ r + 1) / 2 ≤ schurNumber r`, together with exact values at `r = 0, 1, 2`.
3. **Multicolor triangle-free colorings**: combining the lower bound on `schurNumber r` with
   Schur's upper bound yields `(3 ^ r + 1) / 2 < multicolorCliqueRamsey (fun _ : Fin r ↦ 3)` and
   an explicit triangle-free `r`-edge-labeling of `K_{(3 ^ r + 1) / 2}` for every `r : ℕ`.

## Main declarations

- `Nat.IsSchurRamsey`, `Nat.isSchurRamsey_def`, `Nat.isSchurRamsey_iff`,
  `Nat.IsSchurRamsey.mono`: Schur Ramsey predicate and monotonicity.
- `Nat.schurNumber`, `Nat.schurNumber_def`, `Nat.isSchurRamsey_schurNumber`,
  `Nat.isLeast_schurNumber`, `Nat.schurNumber_le_iff`, `Nat.lt_schurNumber_iff`: Schur numbers
  and threshold characterizations.
- `Nat.isSchurRamsey_of_isEdgeRamsey_top_three`, `Nat.exists_isSchurRamsey`,
  `Nat.schurNumber_lt_multicolorCliqueRamsey_three`: Schur's theorem via multicolor triangle
  Ramsey arrows.
- `Nat.three_mul_schurNumber_sub_one_le`, `Nat.three_pow_add_one_div_two_le_schurNumber`:
  Schur's recurrence and exponential lower bound `(3 ^ r + 1) / 2 ≤ schurNumber r`.
- `Nat.schurNumber_zero`, `Nat.schurNumber_one`, `Nat.schurNumber_two`,
  `Nat.exists_nontrivial_isSchurRamsey_witnesses`: exact small values and separation witnesses.
- `SimpleGraph.three_pow_add_one_div_two_lt_multicolorCliqueRamsey_three`,
  `SimpleGraph.exists_cliqueFree_three_topEdgeLabeling`: multicolor triangle Ramsey lower bound
  and triangle-free `r`-edge-labelings of `K_{(3 ^ r + 1) / 2}`.

## References

* Zhiyang Chen, Ligeng Zhu, Fan Long, *A new lower bound for the sixth Schur number: S(6) >=
  537*, arXiv:2610.31362 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Nat

section SchurNumbers

/-- `Nat.IsSchurRamsey n r` states that `n > 0` and every `r`-coloring of `{1, ..., n}` admits a
monochromatic solution to `x + y = z`. -/
def IsSchurRamsey (n r : ℕ) : Prop :=
  0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
    x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
    x + y = z ∧ c x = c y ∧ c y = c z

/-- Definitional equality for `Nat.IsSchurRamsey`. -/
lemma isSchurRamsey_def (n r : ℕ) :
    IsSchurRamsey n r =
      (0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
        x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
        x + y = z ∧ c x = c y ∧ c y = c z) := by rfl

/-- Characterization of `Nat.IsSchurRamsey`. -/
lemma isSchurRamsey_iff {n r : ℕ} :
    IsSchurRamsey n r ↔
      0 < n ∧ ∀ c : ℕ → Fin r, ∃ x y z : ℕ,
        x ∈ Finset.Icc 1 n ∧ y ∈ Finset.Icc 1 n ∧ z ∈ Finset.Icc 1 n ∧
        x + y = z ∧ c x = c y ∧ c y = c z := by rfl

/-- Monotonicity of `Nat.IsSchurRamsey` in the interval length `n`. -/
theorem IsSchurRamsey.mono {n m r : ℕ} (h : IsSchurRamsey n r) (hnm : n ≤ m) :
    IsSchurRamsey m r := by
  refine ⟨lt_of_lt_of_le h.1 hnm, fun c ↦ ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, hsum, hc1, hc2⟩ := h.2 c
  exact ⟨x, y, z, Finset.Icc_subset_Icc_right hnm hx, Finset.Icc_subset_Icc_right hnm hy,
    Finset.Icc_subset_Icc_right hnm hz, hsum, hc1, hc2⟩

/-- The `r`-color Schur number `Nat.schurNumber r`: the least positive integer `n` such that every
`r`-coloring of `{1, ..., n}` contains a monochromatic solution to `x + y = z`. -/
noncomputable def schurNumber (r : ℕ) : ℕ :=
  sInf {n : ℕ | IsSchurRamsey n r}

/-- Definitional equality for `Nat.schurNumber`. -/
lemma schurNumber_def (r : ℕ) :
    schurNumber r = sInf {n : ℕ | IsSchurRamsey n r} := by rfl

/-- **Schur's theorem from multicolor triangle Ramsey arrows**: if `K_M` (`M ≥ 2`) is edge-Ramsey
for `r` copies of `K₃`, then `IsSchurRamsey (M - 1) r` holds. -/
theorem isSchurRamsey_of_isEdgeRamsey_top_three {M r : ℕ} (hM : 2 ≤ M)
    (hR : (⊤ : SimpleGraph (Fin M)).IsEdgeRamsey (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin 3)))) :
    IsSchurRamsey (M - 1) r := by
  refine ⟨by omega, fun c ↦ ?_⟩
  let g : Fin M → Fin M → Fin r := fun a b ↦ c (max a.val b.val - min a.val b.val)
  have hg : ∀ a b : Fin M, g a b = g b a := fun a b ↦ by
    dsimp [g]; rw [Nat.max_comm, Nat.min_comm]
  let C : SimpleGraph.TopEdgeLabeling (Fin M) (Fin r) :=
    SimpleGraph.EdgeLabeling.mk (fun a b _ ↦ g a b) (fun a b _ ↦ hg b a)
  obtain ⟨i, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR C
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have hcol01 : c (max (f 0).val (f 1).val - min (f 0).val (f 1).val) = i := by
    simpa only [C, g, SimpleGraph.EdgeLabeling.get_mk] using
      ((SimpleGraph.TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp
        (f.toHom.map_adj (by decide))).2
  have hcol12 : c (max (f 1).val (f 2).val - min (f 1).val (f 2).val) = i := by
    simpa only [C, g, SimpleGraph.EdgeLabeling.get_mk] using
      ((SimpleGraph.TopEdgeLabeling.labelGraph_adj (f 1) (f 2)).mp
        (f.toHom.map_adj (by decide))).2
  have hcol02 : c (max (f 0).val (f 2).val - min (f 0).val (f 2).val) = i := by
    simpa only [C, g, SimpleGraph.EdgeLabeling.get_mk] using
      ((SimpleGraph.TopEdgeLabeling.labelGraph_adj (f 0) (f 2)).mp
        (f.toHom.map_adj (by decide))).2
  let d01 : ℕ := max (f 0).val (f 1).val - min (f 0).val (f 1).val
  let d12 : ℕ := max (f 1).val (f 2).val - min (f 1).val (f 2).val
  let d02 : ℕ := max (f 0).val (f 2).val - min (f 0).val (f 2).val
  have hv01 : (f 0).val ≠ (f 1).val := fun h ↦ h01 (Fin.ext h)
  have hv12 : (f 1).val ≠ (f 2).val := fun h ↦ h12 (Fin.ext h)
  have hv02 : (f 0).val ≠ (f 2).val := fun h ↦ h02 (Fin.ext h)
  have h0lt : (f 0).val < M := (f 0).isLt
  have h1lt : (f 1).val < M := (f 1).isLt
  have h2lt : (f 2).val < M := (f 2).isLt
  have hd01 : d01 ∈ Finset.Icc 1 (M - 1) :=
    Finset.mem_Icc.mpr ⟨by dsimp [d01]; omega, by dsimp [d01]; omega⟩
  have hd12 : d12 ∈ Finset.Icc 1 (M - 1) :=
    Finset.mem_Icc.mpr ⟨by dsimp [d12]; omega, by dsimp [d12]; omega⟩
  have hd02 : d02 ∈ Finset.Icc 1 (M - 1) :=
    Finset.mem_Icc.mpr ⟨by dsimp [d02]; omega, by dsimp [d02]; omega⟩
  have htri : d01 + d12 = d02 ∨ d01 + d02 = d12 ∨ d02 + d12 = d01 := by
    dsimp [d01, d12, d02]; omega
  rcases htri with hsum | hsum | hsum
  · exact ⟨d01, d12, d02, hd01, hd12, hd02, hsum,
      hcol01.trans hcol12.symm, hcol12.trans hcol02.symm⟩
  · exact ⟨d01, d02, d12, hd01, hd02, hd12, hsum,
      hcol01.trans hcol02.symm, hcol02.trans hcol12.symm⟩
  · exact ⟨d02, d12, d01, hd02, hd12, hd01, hsum,
      hcol02.trans hcol12.symm, hcol12.trans hcol01.symm⟩

/-- Every `r : ℕ` admits a finite `n` satisfying `Nat.IsSchurRamsey n r` (Schur's theorem). -/
theorem exists_isSchurRamsey (r : ℕ) : ∃ n : ℕ, IsSchurRamsey n r := by
  let M := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 3)
  have hM : 2 ≤ M := by
    by_contra! hlt
    have h1 : M ≤ 1 := by omega
    rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff] at h1
    rcases eq_or_ne r 0 with rfl | hr
    · have hM2 : M = 2 := SimpleGraph.multicolorCliqueRamsey_isEmpty _
      omega
    · have hne : ∀ e : (⊤ : SimpleGraph (Fin 1)).edgeSet, False := by
        rintro ⟨e, he⟩
        induction e using Sym2.inductionOn with | mk x y => exact he (Subsingleton.elim x y)
      obtain ⟨_, ⟨f⟩⟩ := h1 (fun e ↦ (hne e).elim)
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
  exact ⟨M - 1, isSchurRamsey_of_isEdgeRamsey_top_three hM
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey _)⟩

/-- Attainment: `Nat.schurNumber r` satisfies `Nat.IsSchurRamsey (schurNumber r) r`. -/
theorem isSchurRamsey_schurNumber (r : ℕ) : IsSchurRamsey (schurNumber r) r :=
  Nat.sInf_mem (show {n : ℕ | IsSchurRamsey n r}.Nonempty from exists_isSchurRamsey r)

/-- `Nat.schurNumber r` is the least element of `{n : ℕ | IsSchurRamsey n r}`. -/
theorem isLeast_schurNumber (r : ℕ) :
    IsLeast {n : ℕ | IsSchurRamsey n r} (schurNumber r) :=
  ⟨isSchurRamsey_schurNumber r, fun _ hn ↦ Nat.sInf_le hn⟩

/-- Threshold characterization of `Nat.schurNumber`. -/
@[simp, grind =]
theorem schurNumber_le_iff {r n : ℕ} :
    schurNumber r ≤ n ↔ IsSchurRamsey n r :=
  ⟨fun h ↦ (isSchurRamsey_schurNumber r).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `Nat.schurNumber`. -/
theorem lt_schurNumber_iff {r n : ℕ} :
    n < schurNumber r ↔ ¬ IsSchurRamsey n r := by
  rw [← not_le, schurNumber_le_iff]

/-- Zero-color Schur number: `schurNumber 0 = 1`. -/
@[simp, grind =]
theorem schurNumber_zero : schurNumber 0 = 1 := by
  apply le_antisymm
  · rw [schurNumber_le_iff]
    exact ⟨by decide, fun c ↦ Fin.elim0 (c 0)⟩
  · exact (isSchurRamsey_schurNumber 0).1

/-- One-color Schur number: `schurNumber 1 = 2`. -/
@[simp, grind =]
theorem schurNumber_one : schurNumber 1 = 2 := by
  apply le_antisymm
  · rw [schurNumber_le_iff]
    refine ⟨by decide, fun c ↦ ⟨1, 1, 2, by decide, by decide, by decide, rfl, ?_, ?_⟩⟩ <;>
      exact Subsingleton.elim _ _
  · by_contra! hlt
    have h1 : IsSchurRamsey 1 1 := schurNumber_le_iff.mp (by omega)
    obtain ⟨x, y, z, hx, hy, hz, hsum, -, -⟩ := h1.2 (fun _ ↦ 0)
    rw [Finset.mem_Icc] at hx hy hz
    omega

/-- **Schur's upper bound**: `schurNumber r < multicolorCliqueRamsey (fun _ : Fin r ↦ 3)`. -/
theorem schurNumber_lt_multicolorCliqueRamsey_three (r : ℕ) :
    schurNumber r < SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 3) := by
  let M := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ 3)
  have hM : 2 ≤ M := by
    rcases eq_or_ne r 0 with rfl | hr
    · have : M = 2 := SimpleGraph.multicolorCliqueRamsey_isEmpty _
      omega
    · by_contra! hlt
      have h1 : M ≤ 1 := by omega
      rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff] at h1
      have hne : ∀ e : (⊤ : SimpleGraph (Fin 1)).edgeSet, False := by
        rintro ⟨e, he⟩
        induction e using Sym2.inductionOn with | mk x y => exact he (Subsingleton.elim x y)
      obtain ⟨_, ⟨f⟩⟩ := h1 (fun e ↦ (hne e).elim)
      have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
  have hle : schurNumber r ≤ M - 1 :=
    schurNumber_le_iff.mpr (isSchurRamsey_of_isEdgeRamsey_top_three hM
      (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey _))
  omega

/-- **Schur's recurrence**: `3 * schurNumber (r - 1) - 1 ≤ schurNumber r` for every `1 ≤ r`. -/
theorem three_mul_schurNumber_sub_one_le {r : ℕ} (hr : 1 ≤ r) :
    3 * schurNumber (r - 1) - 1 ≤ schurNumber r := by
  have hN_ge_two : 2 ≤ schurNumber r := by
    obtain ⟨x, y, z, hx, hy, hz, hxyz, -, -⟩ :=
      (isSchurRamsey_schurNumber r).2 (fun _ ↦ ⟨0, by omega⟩)
    rw [Finset.mem_Icc] at hx hy hz
    omega
  have hpos_prev : 0 < schurNumber (r - 1) := (isSchurRamsey_schurNumber (r - 1)).1
  set n : ℕ := schurNumber (r - 1) - 1
  by_cases hn0 : n = 0
  · omega
  · have hn_pos : 0 < n := by omega
    have hnot : ¬ IsSchurRamsey n (r - 1) := lt_schurNumber_iff.mp (by omega)
    rw [isSchurRamsey_iff] at hnot
    push Not at hnot
    obtain ⟨χ, hχ⟩ := hnot hn_pos
    let ψVal : ℕ → ℕ := fun x ↦
      if x ≤ n then (χ x).val
      else if x ≤ 2 * n + 1 then r - 1
      else (χ (x - (2 * n + 1))).val
    have hψ_lt : ∀ x : ℕ, ψVal x < r := fun x ↦ by
      dsimp [ψVal]
      have := (χ x).isLt
      have := (χ (x - (2 * n + 1))).isLt
      split_ifs <;> omega
    let ψ : ℕ → Fin r := fun x ↦ ⟨ψVal x, hψ_lt x⟩
    have hψ_mid : ∀ t : ℕ, ψVal t = r - 1 ↔ ¬ t ≤ n ∧ t ≤ 2 * n + 1 := fun t ↦ by
      dsimp [ψVal]
      have := (χ t).isLt
      have := (χ (t - (2 * n + 1))).isLt
      split_ifs <;> omega
    have hψ_low : ∀ t : ℕ, t ≤ n → ψVal t = (χ t).val := fun t ht ↦ by
      dsimp [ψVal]; rw [ite_eq_left ht]
    have hψ_high : ∀ t : ℕ, 2 * n + 1 < t → ψVal t = (χ (t - (2 * n + 1))).val := fun t ht ↦ by
      dsimp [ψVal]; split_ifs <;> omega
    suffices h_bound : 3 * n + 2 ≤ schurNumber r by omega
    by_contra h_not_bound
    obtain ⟨x, y, z, hx, hy, hz, hxyz, hxy_col, hyz_col⟩ := (isSchurRamsey_schurNumber r).2 ψ
    rw [Finset.mem_Icc] at hx hy hz
    have hxy_val : ψVal x = ψVal y := congrArg Fin.val hxy_col
    have hyz_val : ψVal y = ψVal z := congrArg Fin.val hyz_col
    have hx_not_mid : ψVal x ≠ r - 1 := by
      intro hx_eq
      have hy_eq : ψVal y = r - 1 := by omega
      have hz_eq : ψVal z = r - 1 := by omega
      rw [hψ_mid] at hx_eq hy_eq hz_eq
      omega
    have hx_cases : x ≤ n ∨ 2 * n + 1 < x := by have := (hψ_mid x).not; omega
    have hy_cases : y ≤ n ∨ 2 * n + 1 < y := by have := (hψ_mid y).not; omega
    have hz_cases : z ≤ n ∨ 2 * n + 1 < z := by have := (hψ_mid z).not; omega
    rcases hx_cases with hx_low | hx_high <;>
    rcases hy_cases with hy_low | hy_high <;>
    rcases hz_cases with hz_low | hz_high
    · rw [hψ_low x hx_low, hψ_low y hy_low] at hxy_val
      rw [hψ_low y hy_low, hψ_low z hz_low] at hyz_val
      exact hχ x y z (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (Fin.ext hxy_val) (Fin.ext hyz_val)
    · omega
    · omega
    · rw [hψ_low x hx_low, hψ_high y hy_high] at hxy_val
      rw [hψ_high y hy_high, hψ_high z hz_high] at hyz_val
      exact hχ x (y - (2 * n + 1)) (z - (2 * n + 1))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (Fin.ext hxy_val) (Fin.ext hyz_val)
    · omega
    · rw [hψ_high x hx_high, hψ_low y hy_low] at hxy_val
      rw [hψ_low y hy_low, hψ_high z hz_high] at hyz_val
      exact hχ (x - (2 * n + 1)) y (z - (2 * n + 1))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (Fin.ext hxy_val) (Fin.ext hyz_val)
    · omega
    · omega

/-- **Exponential Schur lower bound**: `(3 ^ r + 1) / 2 ≤ schurNumber r` for every `r : ℕ`. -/
theorem three_pow_add_one_div_two_le_schurNumber (r : ℕ) :
    (3 ^ r + 1) / 2 ≤ schurNumber r := by
  have h_even : ∀ k : ℕ, 2 * ((3 ^ k + 1) / 2) = 3 ^ k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  induction r with
  | zero => rw [schurNumber_zero]; decide
  | succ r ih =>
    have hstep := three_mul_schurNumber_sub_one_le (r := r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have h1 := h_even r
    have h2 := h_even (r + 1)
    rw [pow_succ] at h2
    omega

/-- Two-color Schur number: `schurNumber 2 = 5`. -/
@[simp, grind =]
theorem schurNumber_two : schurNumber 2 = 5 := by
  apply le_antisymm
  · have hlt := schurNumber_lt_multicolorCliqueRamsey_three 2
    rw [SimpleGraph.multicolorCliqueRamsey_fin_two, SimpleGraph.cliqueRamsey_three_three] at hlt
    omega
  · simpa using three_pow_add_one_div_two_le_schurNumber 2

/-- Positive and negative witnesses separating `Nat.IsSchurRamsey` at `r = 2`: `IsSchurRamsey 5 2`
holds whereas `¬ IsSchurRamsey 4 2`. -/
theorem exists_nontrivial_isSchurRamsey_witnesses :
    IsSchurRamsey 5 2 ∧ ¬ IsSchurRamsey 4 2 := by
  constructor
  · rw [← schurNumber_le_iff, schurNumber_two]
  · rw [← lt_schurNumber_iff, schurNumber_two]; decide

end SchurNumbers

end Nat

namespace SimpleGraph

section SchurColoring

/-- **Multicolor triangle Ramsey lower bound via Schur numbers**: for every `r : ℕ`,
`(3 ^ r + 1) / 2 < multicolorCliqueRamsey (fun _ : Fin r ↦ 3)`. -/
theorem three_pow_add_one_div_two_lt_multicolorCliqueRamsey_three (r : ℕ) :
    (3 ^ r + 1) / 2 < multicolorCliqueRamsey (fun _ : Fin r ↦ 3) :=
  lt_of_le_of_lt (Nat.three_pow_add_one_div_two_le_schurNumber r)
    (Nat.schurNumber_lt_multicolorCliqueRamsey_three r)

/-- **Triangle-free `r`-edge-coloring of `K_{(3 ^ r + 1) / 2}`**: for every `r : ℕ`, there exists
an `r`-edge-labeling of `⊤ : SimpleGraph (Fin ((3 ^ r + 1) / 2))` with every monochromatic
subgraph triangle-free. -/
theorem exists_cliqueFree_three_topEdgeLabeling (r : ℕ) :
    ∃ C : TopEdgeLabeling (Fin ((3 ^ r + 1) / 2)) (Fin r),
      ∀ i : Fin r, (C.labelGraph i).CliqueFree 3 := by
  have hlt := three_pow_add_one_div_two_lt_multicolorCliqueRamsey_three r
  rw [lt_multicolorCliqueRamsey_iff, isEdgeRamsey_iff] at hlt
  push Not at hlt
  obtain ⟨C, hC⟩ := hlt
  refine ⟨C, fun i ↦ ?_⟩
  by_contra hnc
  obtain ⟨f⟩ := (not_cliqueFree_iff_top_isContained 3).mp hnc
  exact (hC i).false f

end SchurColoring

end SimpleGraph
