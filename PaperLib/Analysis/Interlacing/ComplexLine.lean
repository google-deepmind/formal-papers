module

public import PaperLib.Analysis.Interlacing.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex-Line Root Interlacing

Develops root interlacing along an arbitrary real affine line `L = β + ℝ · γ` (`γ ≠ 0`) in the
complex plane `ℂ`, including real line coordinates `lineCoord`, ascending sorted root-coordinate
lists `sortedLineCoords`, complex-line interlacing `IsLineInterlacedBy` and interlacing sequences
`IsLineInterlacingSeq`, strict-monotonicity and strict-antitonicity root criteria, affine
reparametrization invariances, equivalence bridges to `HasInterlacingRoots` and
`BrandenInterlaces` on `ℝ[X]`, and positive/negative benchmarks on the critical line
`Re(z) = -1 / 2`.

## Main declarations

- Complex lines and root coordinates (`complexLine`, `mem_complexLine_iff_im_div_eq_zero`,
  `mem_complexLine_neg_half_I_iff`, `lineCoord`, `lineCoord_add_real_mul`,
  `eq_add_lineCoord_mul_of_mem_complexLine`, `sortedLineCoords`,
  `length_sortedLineCoords_eq_natDegree`, `sortedLineCoords_eq_map_of_strictMono`)
- Complex-line interlacing (`IsLineInterlacedBy`, `isLineInterlacedBy_of_strictMono`,
  `isLineInterlacedBy_of_strictAnti`, `isLineInterlacedBy_neg_dir`, `isLineInterlacedBy_shift`,
  `isLineInterlacedBy_smul_dir`, `isLineInterlacedBy_C_mul_iff`, `IsLineInterlacingSeq`)
- Real-axis and affine pullback bridges (`isLineInterlacedBy_zero_one_map_iff_hasInterlacingRoots`,
  `isLineInterlacedBy_zero_one_map_iff_brandenInterlaces`, `isLineInterlacedBy_comp_iff`,
  `isLineInterlacedBy_iff_hasInterlacingRoots_of_comp_eq`,
  `isLineInterlacedBy_iff_brandenInterlaces_of_comp_eq`)
- Critical-line witnesses (`isLineInterlacedBy_criticalLine_quad_linear`,
  `not_isLineInterlacedBy_criticalLine_quad_shiftedLinear`)

## References

* Akihiro Higashitani, Yumi Yamada, *The distribution of roots of Ehrhart polynomials for the
  dual of root polytopes of type C*, arXiv:2105.11677 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Complex affine lines and sorted root coordinates -/

section ComplexLineAndCoords

/-- The real affine line `β + ℝ · γ` in the complex plane `ℂ`. -/
def complexLine (β γ : ℂ) : Set ℂ := {z : ℂ | ∃ t : ℝ, z = β + (t : ℂ) * γ}

lemma complexLine_def (β γ : ℂ) :
    complexLine β γ = {z : ℂ | ∃ t : ℝ, z = β + (t : ℂ) * γ} := rfl

@[simp, grind =] lemma mem_complexLine_iff {β γ z : ℂ} :
    z ∈ complexLine β γ ↔ ∃ t : ℝ, z = β + (t : ℂ) * γ := Iff.rfl

/-- The basepoint `β` belongs to `complexLine β γ`. -/
lemma self_mem_complexLine (β γ : ℂ) : β ∈ complexLine β γ := ⟨0, by simp⟩

/-- Every point of the form `β + t * γ` (`t : ℝ`) belongs to `complexLine β γ`. -/
lemma add_real_mul_mem_complexLine (β γ : ℂ) (t : ℝ) :
    β + (t : ℂ) * γ ∈ complexLine β γ := ⟨t, rfl⟩

/-- For `γ ≠ 0`, a complex number `z` lies on `complexLine β γ` if and only if `(z - β) / γ` has
zero imaginary part. -/
theorem mem_complexLine_iff_im_div_eq_zero {β γ z : ℂ} (hγ : γ ≠ 0) :
    z ∈ complexLine β γ ↔ ((z - β) / γ).im = 0 := by
  rw [mem_complexLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun him ↦ ⟨((z - β) / γ).re, ?_⟩⟩
  · subst ht; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hγ, Complex.ofReal_im]
  · have hdiv : (z - β) / γ = (((z - β) / γ).re : ℂ) := by apply Complex.ext <;> simp [him]
    have hsub : z - β = (((z - β) / γ).re : ℂ) * γ := by rw [← hdiv, div_mul_cancel₀ _ hγ]
    linear_combination hsub

/-- Membership on the vertical critical line `-1/2 + ℝ · i` is equivalent to `z.re = -1 / 2`. -/
theorem mem_complexLine_neg_half_I_iff {z : ℂ} :
    z ∈ complexLine (-1 / 2) Complex.I ↔ z.re = -1 / 2 := by
  rw [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp, fun hre ↦ ⟨z.im, by apply Complex.ext <;> simp [hre]⟩⟩

@[simp] lemma complexLine_neg_dir (β γ : ℂ) :
    complexLine β (-γ) = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩

@[simp] lemma complexLine_shift (β γ : ℂ) (r : ℝ) :
    complexLine (β + (r : ℂ) * γ) γ = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨r + t, by push_cast; linear_combination ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t - r, by push_cast; linear_combination ht⟩⟩

/-- Scaling the direction vector by a nonzero real scalar leaves `complexLine β γ` unchanged. -/
lemma complexLine_smul_dir (β γ : ℂ) {c : ℝ} (hc : c ≠ 0) :
    complexLine β ((c : ℂ) * γ) = complexLine β γ := by
  ext z; simp only [mem_complexLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t * c, by push_cast; linear_combination ht⟩, fun ⟨t, ht⟩ ↦ ⟨t / c, ?_⟩⟩
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [ht, Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hc']

lemma mem_complexLine_zero_one_iff {z : ℂ} :
    z ∈ complexLine 0 1 ↔ z.im = 0 := by
  simpa using mem_complexLine_iff_im_div_eq_zero (β := 0) (γ := 1) (z := z) one_ne_zero

/-- The real affine coordinate `Re((z - β) / γ)` of `z : ℂ` along `β + ℝ · γ`. -/
noncomputable def lineCoord (β γ z : ℂ) : ℝ := ((z - β) / γ).re

lemma lineCoord_def (β γ z : ℂ) : lineCoord β γ z = ((z - β) / γ).re := rfl

@[simp] lemma lineCoord_self (β γ : ℂ) : lineCoord β γ β = 0 := by simp [lineCoord]

/-- For `γ ≠ 0`, `lineCoord β γ` recovers the real parameter `t` of `β + t * γ`. -/
@[simp, grind =] lemma lineCoord_add_real_mul {β γ : ℂ} (hγ : γ ≠ 0) (t : ℝ) :
    lineCoord β γ (β + (t : ℂ) * γ) = t := by
  rw [lineCoord, add_sub_cancel_left, mul_div_cancel_right₀ _ hγ, Complex.ofReal_re]

/-- Every point `z ∈ complexLine β γ` equals `β + lineCoord β γ z * γ`. -/
theorem eq_add_lineCoord_mul_of_mem_complexLine {β γ z : ℂ} (hz : z ∈ complexLine β γ) :
    z = β + (lineCoord β γ z : ℂ) * γ := by
  rcases hz with ⟨t, rfl⟩; by_cases hγ : γ = 0 <;> simp [hγ]

@[simp] lemma lineCoord_neg_dir (β γ z : ℂ) :
    lineCoord β (-γ) z = -lineCoord β γ z := by simp [lineCoord, div_neg]

/-- Shifting the basepoint by `r * γ` (`γ ≠ 0`) subtracts `r` from `lineCoord`. -/
lemma lineCoord_shift {β γ : ℂ} (hγ : γ ≠ 0) (r : ℝ) (z : ℂ) :
    lineCoord (β + (r : ℂ) * γ) γ z = lineCoord β γ z - r := by
  have hdiv : (z - (β + (r : ℂ) * γ)) / γ = (z - β) / γ - (r : ℂ) := by
    rw [sub_add_eq_sub_sub, sub_div, mul_div_cancel_right₀ _ hγ]
  rw [lineCoord, lineCoord, hdiv, Complex.sub_re, Complex.ofReal_re]

/-- Scaling the direction `γ` by `c : ℝ` scales `lineCoord` by `c⁻¹`. -/
lemma lineCoord_smul_dir (β γ : ℂ) (c : ℝ) (z : ℂ) :
    lineCoord β ((c : ℂ) * γ) z = c⁻¹ * lineCoord β γ z := by
  have hdiv : (z - β) / ((c : ℂ) * γ) = ((c⁻¹ : ℝ) : ℂ) * ((z - β) / γ) := by
    rw [Complex.ofReal_inv, div_mul_eq_div_div_swap, div_eq_inv_mul]
  rw [lineCoord, lineCoord, hdiv, Complex.re_ofReal_mul]

@[simp] lemma lineCoord_zero_one (z : ℂ) : lineCoord 0 1 z = z.re := by simp [lineCoord]

/-- The real line coordinates of the complex roots of `f` (counted with multiplicity) sorted in
nondecreasing order. -/
noncomputable def sortedLineCoords (β γ : ℂ) (f : ℂ[X]) : List ℝ :=
  (f.roots.map (lineCoord β γ)).sort (· ≤ ·)

lemma sortedLineCoords_def (β γ : ℂ) (f : ℂ[X]) :
    f.sortedLineCoords β γ = (f.roots.map (lineCoord β γ)).sort (· ≤ ·) := rfl

@[simp] lemma sortedLineCoords_zero (β γ : ℂ) : (0 : ℂ[X]).sortedLineCoords β γ = [] := by
  simp [sortedLineCoords]

@[simp] lemma sortedLineCoords_C (β γ c : ℂ) : (C c).sortedLineCoords β γ = [] := by
  simp [sortedLineCoords]

@[simp] lemma sortedLineCoords_C_mul {c : ℂ} (hc : c ≠ 0) (β γ : ℂ) (f : ℂ[X]) :
    (C c * f).sortedLineCoords β γ = f.sortedLineCoords β γ := by
  simp [sortedLineCoords, roots_C_mul f hc]

@[simp, grind =] lemma length_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    (f.sortedLineCoords β γ).length = f.roots.card := by simp [sortedLineCoords]

/-- Every nonzero complex polynomial `f` has `sortedLineCoords` of length `f.natDegree`. -/
theorem length_sortedLineCoords_eq_natDegree {β γ : ℂ} {f : ℂ[X]} (hf : f ≠ 0) :
    (f.sortedLineCoords β γ).length = f.natDegree := by
  rw [length_sortedLineCoords]
  exact ((degree_eq_iff_natDegree_eq hf).mp ((IsAlgClosed.splits f).degree_eq_card_roots hf)).symm

/-- Coercing `sortedLineCoords` back to `Multiset ℝ` recovers `f.roots.map (lineCoord β γ)`. -/
lemma coe_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    ((f.sortedLineCoords β γ : List ℝ) : Multiset ℝ) = f.roots.map (lineCoord β γ) :=
  Multiset.sort_eq _ (· ≤ ·)

@[simp, grind =] lemma mem_sortedLineCoords {β γ : ℂ} {f : ℂ[X]} {t : ℝ} :
    t ∈ f.sortedLineCoords β γ ↔ t ∈ f.roots.map (lineCoord β γ) :=
  Multiset.mem_sort _

/-- The list `sortedLineCoords` is pairwise nondecreasing (`· ≤ ·`). -/
lemma pairwise_le_sortedLineCoords (β γ : ℂ) (f : ℂ[X]) :
    (f.sortedLineCoords β γ).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

/-- Indexing `sortedLineCoords` is monotone. -/
lemma sortedLineCoords_monotone {β γ : ℂ} {f : ℂ[X]} {i j : ℕ}
    (hi : i < (f.sortedLineCoords β γ).length) (hj : j < (f.sortedLineCoords β γ).length)
    (hij : i ≤ j) :
    (f.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[j] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (pairwise_le_sortedLineCoords β γ f) i j hi hj)

private lemma eq_of_perm_of_pairwise_le {l₁ l₂ : List ℝ} (hp : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·)) : l₁ = l₂ :=
  hp.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) h₁ h₂

private lemma sort_le_map_of_monotone (M : Multiset ℝ) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    (M.map φ).sort (· ≤ ·) = (M.sort (· ≤ ·)).map φ :=
  eq_of_perm_of_pairwise_le
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.sort_eq])
    (Multiset.pairwise_sort _ (· ≤ ·))
    ((Multiset.pairwise_sort M (· ≤ ·)).map φ fun _ _ h ↦ hφ h)

private lemma sort_ge_eq_reverse_sort_le (M : Multiset ℝ) :
    M.sort (· ≥ ·) = (M.sort (· ≤ ·)).reverse := by
  have hp : (M.sort (· ≥ ·)).Perm (M.sort (· ≤ ·)).reverse := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]
  refine hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Multiset.pairwise_sort M (· ≥ ·)) ?_
  exact List.pairwise_reverse.mpr ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ h)

private lemma sort_le_map_neg (M : Multiset ℝ) :
    (M.map (- ·)).sort (· ≤ ·) = (M.sort (· ≤ ·)).reverse.map (- ·) :=
  eq_of_perm_of_pairwise_le
    (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.map_coe, Multiset.coe_reverse,
          Multiset.sort_eq])
    (Multiset.pairwise_sort _ (· ≤ ·))
    ((List.pairwise_reverse.mpr ((Multiset.pairwise_sort M (· ≤ ·)).imp fun h ↦ h)).map (- ·)
      fun _ _ h ↦ neg_le_neg h)

private lemma getElem_reverse_of_eq (l : List ℝ) {n i k : ℕ} (hl : l.length = n)
    (hk : n - 1 - i = k) (hi : i < l.reverse.length) (hk' : k < l.length) :
    l.reverse[i] = l[k] := by simp [List.getElem_reverse, hl, hk]

private lemma roots_eq_map_of_strictMono_isRoot {β γ : ℂ} {f : ℂ[X]} {d : ℕ} {u : Fin d → ℝ}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hd : f.natDegree = d) (hu : StrictMono u)
    (hroot : ∀ i : Fin d, f.IsRoot (β + (u i : ℂ) * γ)) :
    f.roots = ((List.finRange d).map fun i ↦ β + (u i : ℂ) * γ : Multiset ℂ) := by
  set φ : Fin d → ℂ := fun i ↦ β + (u i : ℂ) * γ
  have hφ : Function.Injective φ := fun i j hij ↦ hu.injective (by
    simpa [φ, lineCoord_add_real_mul hγ] using congrArg (lineCoord β γ) hij)
  set L : List ℂ := (List.finRange d).map φ
  have hnd : (L : Multiset ℂ).Nodup := Multiset.coe_nodup.mpr ((List.nodup_finRange d).map hφ)
  have hle : (L : Multiset ℂ) ≤ f.roots := Multiset.le_iff_count.mpr fun z ↦ by
    by_cases hz : z ∈ (L : Multiset ℂ)
    · rw [Multiset.count_eq_one_of_mem hnd hz]
      rcases List.mem_map.mp (Multiset.mem_coe.mp hz) with ⟨i, _, rfl⟩
      exact Nat.pos_of_ne_zero (Multiset.count_ne_zero.mpr ((mem_roots hf).mpr (hroot i)))
    · simp [Multiset.count_eq_zero_of_notMem hz]
  exact (Multiset.eq_of_le_of_card_le hle (by simpa [L, ← hd] using card_roots' f)).symm

/-- If `f` of degree `d` has `d` roots `β + u i * γ` along `complexLine β γ` parameterized by a
strictly increasing map `u : Fin d → ℝ`, then all roots of `f` lie on `complexLine β γ` and
`f.sortedLineCoords β γ = (List.finRange d).map u`. -/
theorem sortedLineCoords_eq_map_of_strictMono {β γ : ℂ} {f : ℂ[X]} {d : ℕ} {u : Fin d → ℝ}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hd : f.natDegree = d) (hu : StrictMono u)
    (hroot : ∀ i : Fin d, f.IsRoot (β + (u i : ℂ) * γ)) :
    f.sortedLineCoords β γ = (List.finRange d).map u ∧
      ∀ z ∈ f.roots, z ∈ complexLine β γ := by
  have hroots := roots_eq_map_of_strictMono_isRoot hγ hf hd hu hroot
  refine ⟨?_, fun z hz ↦ ?_⟩
  · apply eq_of_perm_of_pairwise_le
    · rw [← Multiset.coe_eq_coe, coe_sortedLineCoords, hroots, Multiset.map_coe, List.map_map]
      congr 1; apply List.map_congr_left; intro i _; exact lineCoord_add_real_mul hγ (u i)
    · exact pairwise_le_sortedLineCoords β γ f
    · exact ((List.pairwise_lt_finRange d).map u fun _ _ h ↦ hu h).imp le_of_lt
  · rw [hroots, Multiset.mem_coe, List.mem_map] at hz
    rcases hz with ⟨i, _, rfl⟩; exact add_real_mul_mem_complexLine β γ (u i)

end ComplexLineAndCoords

/-! ### Complex-line root interlacing and reparametrization invariances -/

section ComplexLineInterlacing

/-- A nonzero complex polynomial `f` of degree `d = g.natDegree + 1` is interlaced along
`complexLine β γ` (`γ ≠ 0`) by a nonzero polynomial `g` of degree `d - 1` when all roots of `f`
and `g` lie on `complexLine β γ` and their sorted line coordinates `t = f.sortedLineCoords β γ` and
`s = g.sortedLineCoords β γ` satisfy `t[i] ≤ s[i] ≤ t[i + 1]` for every `0 ≤ i < d - 1`. -/
def IsLineInterlacedBy (β γ : ℂ) (f g : ℂ[X]) : Prop :=
  let t := f.sortedLineCoords β γ
  let s := g.sortedLineCoords β γ
  γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
    (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
    (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
    ∀ (i : ℕ) (hi : i + 1 < t.length) (hgi : i < s.length),
      t[i] ≤ s[i] ∧ s[i] ≤ t[i + 1]

lemma isLineInterlacedBy_def (β γ : ℂ) (f g : ℂ[X]) :
    IsLineInterlacedBy β γ f g =
      (γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
        (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
        (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
        ∀ (i : ℕ) (hi : i + 1 < (f.sortedLineCoords β γ).length)
          (hgi : i < (g.sortedLineCoords β γ).length),
          (f.sortedLineCoords β γ)[i] ≤ (g.sortedLineCoords β γ)[i] ∧
            (g.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[i + 1]) := rfl

@[simp, grind =] lemma isLineInterlacedBy_iff (β γ : ℂ) (f g : ℂ[X]) :
    IsLineInterlacedBy β γ f g ↔
      γ ≠ 0 ∧ f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree = g.natDegree + 1 ∧
        (∀ z ∈ f.roots, z ∈ complexLine β γ) ∧
        (∀ z ∈ g.roots, z ∈ complexLine β γ) ∧
        ∀ (i : ℕ) (hi : i + 1 < (f.sortedLineCoords β γ).length)
          (hgi : i < (g.sortedLineCoords β γ).length),
          (f.sortedLineCoords β γ)[i] ≤ (g.sortedLineCoords β γ)[i] ∧
            (g.sortedLineCoords β γ)[i] ≤ (f.sortedLineCoords β γ)[i + 1] := Iff.rfl

/-- Criterion for `IsLineInterlacedBy` from strictly increasing root-coordinate parameterizations
`t : Fin (g.natDegree + 1) → ℝ` and `s : Fin g.natDegree → ℝ`. -/
theorem isLineInterlacedBy_of_strictMono {β γ : ℂ} {f g : ℂ[X]}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree = g.natDegree + 1)
    {t : Fin (g.natDegree + 1) → ℝ} (ht : StrictMono t)
    {s : Fin g.natDegree → ℝ} (hs : StrictMono s)
    (hf_root : ∀ i, f.IsRoot (β + (t i : ℂ) * γ))
    (hg_root : ∀ j, g.IsRoot (β + (s j : ℂ) * γ))
    (hinter : ∀ (i : ℕ) (hi : i < g.natDegree),
      t ⟨i, by omega⟩ ≤ s ⟨i, hi⟩ ∧ s ⟨i, hi⟩ ≤ t ⟨i + 1, by omega⟩) :
    IsLineInterlacedBy β γ f g := by
  obtain ⟨ht_eq, hf_line⟩ := sortedLineCoords_eq_map_of_strictMono hγ hf hdeg ht hf_root
  obtain ⟨hs_eq, hg_line⟩ := sortedLineCoords_eq_map_of_strictMono hγ hg rfl hs hg_root
  refine ⟨hγ, hf, hg, hdeg, hf_line, hg_line, fun i hi hgi ↦ ?_⟩
  have hi_deg : i < g.natDegree := by simpa [hs_eq] using hgi
  simpa [ht_eq, hs_eq] using hinter i hi_deg

/-- Reversing the direction vector `γ ↦ -γ` preserves `IsLineInterlacedBy`. -/
theorem isLineInterlacedBy_neg_dir {β γ : ℂ} {f g : ℂ[X]} :
    IsLineInterlacedBy β (-γ) f g ↔ IsLineInterlacedBy β γ f g := by
  suffices aux : ∀ {δ : ℂ}, IsLineInterlacedBy β δ f g → IsLineInterlacedBy β (-δ) f g from
    ⟨fun h ↦ by simpa using aux h, aux⟩
  intro δ ⟨hδ, hf, hg, hdeg, hfL, hgL, hinter⟩
  have hcoords : ∀ p : ℂ[X], p.sortedLineCoords β (-δ) =
      (p.sortedLineCoords β δ).reverse.map (- ·) := fun p ↦ by
    rw [sortedLineCoords, sortedLineCoords, ← sort_le_map_neg, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; simp [lineCoord_neg_dir]
  refine ⟨neg_ne_zero.mpr hδ, hf, hg, hdeg,
    fun z hz ↦ (complexLine_neg_dir β δ).symm ▸ hfL z hz,
    fun z hz ↦ (complexLine_neg_dir β δ).symm ▸ hgL z hz, fun i hi hgi ↦ ?_⟩
  have htf : (f.sortedLineCoords β δ).length = g.natDegree + 1 := by
    rw [length_sortedLineCoords_eq_natDegree hf, hdeg]
  have hsg : (g.sortedLineCoords β δ).length = g.natDegree :=
    length_sortedLineCoords_eq_natDegree hg
  have hi_deg : i < g.natDegree := by
    rw [hcoords g, List.length_map, List.length_reverse, hsg] at hgi; exact hgi
  set k := g.natDegree - 1 - i
  have hk_f : k + 1 < (f.sortedLineCoords β δ).length := by omega
  have hk_g : k < (g.sortedLineCoords β δ).length := by omega
  obtain ⟨h1, h2⟩ := hinter k hk_f hk_g
  simp only [hcoords f, hcoords g, List.getElem_map]
  rw [getElem_reverse_of_eq _ htf (k := k + 1) (by omega) (by rw [List.length_reverse]; omega) hk_f,
    getElem_reverse_of_eq _ hsg (k := k) (by omega) (by rw [List.length_reverse]; omega) hk_g,
    getElem_reverse_of_eq _ htf (k := k) (by omega)
      (by rw [List.length_reverse]; omega) (by omega)]
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

/-- Criterion for `IsLineInterlacedBy` from strictly decreasing root-coordinate parameterizations
`t : Fin (g.natDegree + 1) → ℝ` and `s : Fin g.natDegree → ℝ`. -/
theorem isLineInterlacedBy_of_strictAnti {β γ : ℂ} {f g : ℂ[X]}
    (hγ : γ ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hdeg : f.natDegree = g.natDegree + 1)
    {t : Fin (g.natDegree + 1) → ℝ} (ht : StrictAnti t)
    {s : Fin g.natDegree → ℝ} (hs : StrictAnti s)
    (hf_root : ∀ i, f.IsRoot (β + (t i : ℂ) * γ))
    (hg_root : ∀ j, g.IsRoot (β + (s j : ℂ) * γ))
    (hinter : ∀ (i : ℕ) (hi : i < g.natDegree),
      t ⟨i + 1, by omega⟩ ≤ s ⟨i, hi⟩ ∧ s ⟨i, hi⟩ ≤ t ⟨i, by omega⟩) :
    IsLineInterlacedBy β γ f g := by
  rw [← isLineInterlacedBy_neg_dir]
  refine isLineInterlacedBy_of_strictMono (neg_ne_zero.mpr hγ) hf hg hdeg
    (t := fun i ↦ -t i) ht.neg (s := fun j ↦ -s j) hs.neg
    (fun i ↦ by simpa using hf_root i) (fun j ↦ by simpa using hg_root j) fun i hi ↦ ?_
  obtain ⟨h1, h2⟩ := hinter i hi
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

/-- Shifting the basepoint along the line `β ↦ β + r * γ` (`r : ℝ`) preserves
`IsLineInterlacedBy`. -/
theorem isLineInterlacedBy_shift {β γ : ℂ} {r : ℝ} {f g : ℂ[X]} :
    IsLineInterlacedBy (β + (r : ℂ) * γ) γ f g ↔ IsLineInterlacedBy β γ f g := by
  suffices aux : ∀ (β₀ : ℂ) (r₀ : ℝ),
      IsLineInterlacedBy β₀ γ f g → IsLineInterlacedBy (β₀ + (r₀ : ℂ) * γ) γ f g from
    ⟨fun h ↦ by
      have h' := aux (β + (r : ℂ) * γ) (-r) h
      have hβ : β + (r : ℂ) * γ + ((-r : ℝ) : ℂ) * γ = β := by push_cast; ring
      rwa [hβ] at h', aux β r⟩
  intro β₀ r₀ ⟨hγ, hf, hg, hdeg, hfL, hgL, hinter⟩
  have hmono : Monotone (fun x : ℝ ↦ x - r₀) := fun _ _ h ↦ sub_le_sub_right h r₀
  have hcoords : ∀ p : ℂ[X], p.sortedLineCoords (β₀ + (r₀ : ℂ) * γ) γ =
      (p.sortedLineCoords β₀ γ).map (· - r₀) := fun p ↦ by
    rw [sortedLineCoords, sortedLineCoords, ← sort_le_map_of_monotone _ hmono, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; exact lineCoord_shift hγ r₀ z
  refine ⟨hγ, hf, hg, hdeg,
    fun z hz ↦ (complexLine_shift β₀ γ r₀).symm ▸ hfL z hz,
    fun z hz ↦ (complexLine_shift β₀ γ r₀).symm ▸ hgL z hz, fun i hi hgi ↦ ?_⟩
  rw [hcoords f, List.length_map] at hi; rw [hcoords g, List.length_map] at hgi
  obtain ⟨h1, h2⟩ := hinter i hi hgi
  simp only [hcoords f, hcoords g, List.getElem_map]
  exact ⟨sub_le_sub_right h1 r₀, sub_le_sub_right h2 r₀⟩

private lemma isLineInterlacedBy_smul_dir_of_pos {β γ : ℂ} {c : ℝ} (hc : 0 < c) {f g : ℂ[X]} :
    IsLineInterlacedBy β ((c : ℂ) * γ) f g ↔ IsLineInterlacedBy β γ f g := by
  suffices aux : ∀ {δ : ℂ} {a : ℝ}, 0 < a →
      IsLineInterlacedBy β δ f g → IsLineInterlacedBy β ((a : ℂ) * δ) f g from
    ⟨fun h ↦ by
      have h' := aux (inv_pos.mpr hc) h
      have hγ' : ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * γ) = γ := by
        rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
          one_mul]
      rwa [hγ'] at h', aux hc⟩
  intro δ a ha ⟨hδ, hf, hg, hdeg, hfL, hgL, hinter⟩
  have ha_inv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hmono : Monotone (fun x : ℝ ↦ a⁻¹ * x) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h ha_inv
  have hcoords : ∀ p : ℂ[X], p.sortedLineCoords β ((a : ℂ) * δ) =
      (p.sortedLineCoords β δ).map (a⁻¹ * ·) := fun p ↦ by
    rw [sortedLineCoords, sortedLineCoords, ← sort_le_map_of_monotone _ hmono, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro z _; exact lineCoord_smul_dir β δ a z
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') hδ, hf, hg, hdeg,
    fun z hz ↦ (complexLine_smul_dir β δ ha.ne').symm ▸ hfL z hz,
    fun z hz ↦ (complexLine_smul_dir β δ ha.ne').symm ▸ hgL z hz, fun i hi hgi ↦ ?_⟩
  rw [hcoords f, List.length_map] at hi; rw [hcoords g, List.length_map] at hgi
  obtain ⟨h1, h2⟩ := hinter i hi hgi
  simp only [hcoords f, hcoords g, List.getElem_map]
  exact ⟨mul_le_mul_of_nonneg_left h1 ha_inv, mul_le_mul_of_nonneg_left h2 ha_inv⟩

/-- Scaling the direction vector `γ` by any nonzero real scalar `c` preserves
`IsLineInterlacedBy`. -/
theorem isLineInterlacedBy_smul_dir {β γ : ℂ} {c : ℝ} (hc : c ≠ 0) {f g : ℂ[X]} :
    IsLineInterlacedBy β ((c : ℂ) * γ) f g ↔ IsLineInterlacedBy β γ f g := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hrew : (c : ℂ) * γ = ((-c : ℝ) : ℂ) * (-γ) := by push_cast; ring
    rw [hrew, isLineInterlacedBy_smul_dir_of_pos (neg_pos.mpr hc_neg), isLineInterlacedBy_neg_dir]
  · exact (hc rfl).elim
  · exact isLineInterlacedBy_smul_dir_of_pos hc_pos

/-- Scaling `f` and `g` by nonzero complex constants preserves `IsLineInterlacedBy`. -/
theorem isLineInterlacedBy_C_mul_iff {β γ c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (f g : ℂ[X]) :
    IsLineInterlacedBy β γ (C c₁ * f) (C c₂ * g) ↔ IsLineInterlacedBy β γ f g := by
  have h1 : C c₁ * f ≠ 0 ↔ f ≠ 0 := by simp [hc₁]
  have h2 : C c₂ * g ≠ 0 ↔ g ≠ 0 := by simp [hc₂]
  simp only [isLineInterlacedBy_iff, h1, h2, natDegree_C_mul hc₁, natDegree_C_mul hc₂,
    roots_C_mul f hc₁, roots_C_mul g hc₂, sortedLineCoords_C_mul hc₁, sortedLineCoords_C_mul hc₂]

/-- A sequence `(f d)_{d : ℕ}` of complex polynomials is an interlacing sequence along
`complexLine β γ` if for every `d ≥ 1`, `f d` has degree `d` with all roots on `complexLine β γ`
and `f (d + 1)` is interlaced along `complexLine β γ` by `f d`. -/
def IsLineInterlacingSeq (β γ : ℂ) (f : ℕ → ℂ[X]) : Prop :=
  (∀ d, 1 ≤ d → (f d).natDegree = d ∧ ∀ z ∈ (f d).roots, z ∈ complexLine β γ) ∧
    ∀ d, 1 ≤ d → IsLineInterlacedBy β γ (f (d + 1)) (f d)

lemma isLineInterlacingSeq_def (β γ : ℂ) (f : ℕ → ℂ[X]) :
    IsLineInterlacingSeq β γ f =
      ((∀ d, 1 ≤ d → (f d).natDegree = d ∧ ∀ z ∈ (f d).roots, z ∈ complexLine β γ) ∧
        ∀ d, 1 ≤ d → IsLineInterlacedBy β γ (f (d + 1)) (f d)) := rfl

@[simp, grind =] lemma isLineInterlacingSeq_iff (β γ : ℂ) (f : ℕ → ℂ[X]) :
    IsLineInterlacingSeq β γ f ↔
      (∀ d, 1 ≤ d → (f d).natDegree = d ∧ ∀ z ∈ (f d).roots, z ∈ complexLine β γ) ∧
        ∀ d, 1 ≤ d → IsLineInterlacedBy β γ (f (d + 1)) (f d) := Iff.rfl

/-- Constructs `IsLineInterlacingSeq` from `(f 1).natDegree = 1` and consecutive pairwise line
interlacing `IsLineInterlacedBy β γ (f (d + 1)) (f d)` for all `d ≥ 1`. -/
lemma isLineInterlacingSeq_of_succ {β γ : ℂ} {f : ℕ → ℂ[X]}
    (hf1 : (f 1).natDegree = 1)
    (hinter : ∀ d, 1 ≤ d → IsLineInterlacedBy β γ (f (d + 1)) (f d)) :
    IsLineInterlacingSeq β γ f := by
  refine ⟨fun d hd ↦ ⟨?_, (hinter d hd).2.2.2.2.2.1⟩, hinter⟩
  induction d, hd using Nat.le_induction with
  | base => exact hf1
  | succ k hk ih => rw [(hinter k hk).2.2.2.1, ih]

/-- Reversing the direction vector `γ ↦ -γ` preserves `IsLineInterlacingSeq`. -/
theorem isLineInterlacingSeq_neg_dir {β γ : ℂ} {f : ℕ → ℂ[X]} :
    IsLineInterlacingSeq β (-γ) f ↔ IsLineInterlacingSeq β γ f := by
  simp only [isLineInterlacingSeq_iff, complexLine_neg_dir, isLineInterlacedBy_neg_dir]

/-- Shifting the basepoint along the line `β ↦ β + r * γ` preserves `IsLineInterlacingSeq`. -/
theorem isLineInterlacingSeq_shift {β γ : ℂ} {r : ℝ} {f : ℕ → ℂ[X]} :
    IsLineInterlacingSeq (β + (r : ℂ) * γ) γ f ↔ IsLineInterlacingSeq β γ f := by
  simp only [isLineInterlacingSeq_iff, complexLine_shift, isLineInterlacedBy_shift]

/-- Scaling `γ` by any nonzero real scalar preserves `IsLineInterlacingSeq`. -/
theorem isLineInterlacingSeq_smul_dir {β γ : ℂ} {c : ℝ} (hc : c ≠ 0) {f : ℕ → ℂ[X]} :
    IsLineInterlacingSeq β ((c : ℂ) * γ) f ↔ IsLineInterlacingSeq β γ f := by
  simp only [isLineInterlacingSeq_iff, complexLine_smul_dir β γ hc, isLineInterlacedBy_smul_dir hc]
end ComplexLineInterlacing

/-! ### Real-axis and general affine pullback bridges -/

section RealInterlacingBridge

private lemma sortedRootsDesc_eq_reverse_sortedLineCoords_zero_one {p : ℝ[X]}
    (hp0 : p ≠ 0) (hps : p.Splits) :
    p.sortedRootsDesc = ((p.map Complex.ofRealHom).sortedLineCoords 0 1).reverse := by
  have hmap0 : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp0
  have hroots : (p.map Complex.ofRealHom).roots = p.roots.map Complex.ofRealHom :=
    hps.roots_map_of_ne_zero hmap0
  have hcoord : (p.map Complex.ofRealHom).roots.map (lineCoord 0 1) = p.roots := by
    rw [hroots, Multiset.map_map]; simp
  rw [sortedRootsDesc_def, sortedLineCoords_def, hcoord, sort_ge_eq_reverse_sort_le]

private lemma splits_of_roots_map_mem_complexLine_zero_one {p : ℝ[X]}
    (hmem : ∀ z ∈ (p.map Complex.ofRealHom).roots, z ∈ complexLine 0 1) :
    p.Splits := by
  have hsub : (p.map Complex.ofRealHom).roots = p.roots.map Complex.ofRealHom := by
    ext z
    by_cases hz : z.im = 0
    · have hzr : z = ((z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hz]
      rw [hzr, show ((z.re : ℝ) : ℂ) = Complex.ofRealHom z.re from rfl,
        Multiset.count_map_eq_count' Complex.ofRealHom p.roots Complex.ofReal_injective,
        count_roots, count_roots]
      exact (eq_rootMultiplicity_map Complex.ofReal_injective z.re).symm
    · have hnot1 : z ∉ (p.map Complex.ofRealHom).roots := fun hm ↦
        hz (mem_complexLine_zero_one_iff.mp (hmem z hm))
      have hnot2 : z ∉ p.roots.map Complex.ofRealHom := by
        rw [Multiset.mem_map]; rintro ⟨r, _, rfl⟩; exact hz (Complex.ofReal_im r)
      rw [Multiset.count_eq_zero_of_notMem hnot1, Multiset.count_eq_zero_of_notMem hnot2]
  rw [splits_iff_card_roots]
  have hcard := (IsAlgClosed.splits (p.map Complex.ofRealHom)).natDegree_eq_card_roots
  rw [natDegree_map Complex.ofRealHom, hsub, Multiset.card_map] at hcard
  exact hcard.symm

/-- Along the real axis `complexLine 0 1 = ℝ`, complex-line interlacing of mapped splitting real
polynomials `p` and `q` with `p.natDegree = q.natDegree + 1` is equivalent to
`q.HasInterlacingRoots p`. -/
theorem isLineInterlacedBy_zero_one_map_iff_hasInterlacingRoots {p q : ℝ[X]}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hps : p.Splits) (hqs : q.Splits)
    (hdeg : p.natDegree = q.natDegree + 1) :
    IsLineInterlacedBy 0 1 (p.map Complex.ofRealHom) (q.map Complex.ofRealHom) ↔
      q.HasInterlacingRoots p := by
  have hP0 : p.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hp0
  have hQ0 : q.map Complex.ofRealHom ≠ 0 := Polynomial.map_ne_zero hq0
  have hP_deg := natDegree_map (p := p) Complex.ofRealHom
  have hQ_deg := natDegree_map (p := q) Complex.ofRealHom
  have hP_line : ∀ z ∈ (p.map Complex.ofRealHom).roots, z ∈ complexLine 0 1 := by
    rw [hps.roots_map_of_ne_zero hP0]
    intro z hz; rcases Multiset.mem_map.mp hz with ⟨r, _, rfl⟩; exact ⟨r, by simp⟩
  have hQ_line : ∀ z ∈ (q.map Complex.ofRealHom).roots, z ∈ complexLine 0 1 := by
    rw [hqs.roots_map_of_ne_zero hQ0]
    intro z hz; rcases Multiset.mem_map.mp hz with ⟨r, _, rfl⟩; exact ⟨r, by simp⟩
  have hp_desc := sortedRootsDesc_eq_reverse_sortedLineCoords_zero_one hp0 hps
  have hq_desc := sortedRootsDesc_eq_reverse_sortedLineCoords_zero_one hq0 hqs
  have ht_len : ((p.map Complex.ofRealHom).sortedLineCoords 0 1).length = q.natDegree + 1 := by
    rw [length_sortedLineCoords_eq_natDegree hP0, hP_deg, hdeg]
  have hs_len : ((q.map Complex.ofRealHom).sortedLineCoords 0 1).length = q.natDegree := by
    rw [length_sortedLineCoords_eq_natDegree hQ0, hQ_deg]
  rw [isLineInterlacedBy_iff, hasInterlacingRoots_iff, hp_desc, hq_desc]
  refine ⟨fun ⟨_, _, _, _, _, _, hinter⟩ ↦ ?_, fun ⟨_, h1, h2⟩ ↦ ?_⟩
  · refine ⟨Or.inr (by simp [ht_len, hs_len]), fun i hi hi' ↦ ?_, fun i hi hi' ↦ ?_⟩
    · have hi_deg : i < q.natDegree := by rw [List.length_reverse, hs_len] at hi; exact hi
      set k := q.natDegree - 1 - i
      have hk_P : k + 1 < ((p.map Complex.ofRealHom).sortedLineCoords 0 1).length := by omega
      have hk_Q : k < ((q.map Complex.ofRealHom).sortedLineCoords 0 1).length := by omega
      rw [getElem_reverse_of_eq _ hs_len (k := k) (by omega) hi hk_Q,
        getElem_reverse_of_eq _ ht_len (k := k + 1) (by omega) hi' hk_P]
      exact (hinter k hk_P hk_Q).2
    · have hi_deg : i < q.natDegree := by rw [List.length_reverse, hs_len] at hi; exact hi
      set k := q.natDegree - 1 - i
      have hk_P : k + 1 < ((p.map Complex.ofRealHom).sortedLineCoords 0 1).length := by omega
      have hk_Q : k < ((q.map Complex.ofRealHom).sortedLineCoords 0 1).length := by omega
      rw [getElem_reverse_of_eq _ ht_len (k := k) (by omega) hi' (by omega),
        getElem_reverse_of_eq _ hs_len (k := k) (by omega) hi hk_Q]
      exact (hinter k hk_P hk_Q).1
  · refine ⟨one_ne_zero, hP0, hQ0, by omega, hP_line, hQ_line, fun k hk hgk ↦ ?_⟩
    set i := q.natDegree - 1 - k
    have hi_s : i < ((q.map Complex.ofRealHom).sortedLineCoords 0 1).reverse.length := by
      rw [List.length_reverse, hs_len]; omega
    have hi_t : i < ((p.map Complex.ofRealHom).sortedLineCoords 0 1).reverse.length := by
      rw [List.length_reverse, ht_len]; omega
    have hi1_t : i + 1 < ((p.map Complex.ofRealHom).sortedLineCoords 0 1).reverse.length := by
      rw [List.length_reverse, ht_len]; omega
    have hle1 := h2 i hi_s hi1_t; have hle2 := h1 i hi_s hi_t
    rw [getElem_reverse_of_eq _ ht_len (k := k) (by omega) hi1_t (by omega),
      getElem_reverse_of_eq _ hs_len (k := k) (by omega) hi_s hgk] at hle1
    rw [getElem_reverse_of_eq _ hs_len (k := k) (by omega) hi_s hgk,
      getElem_reverse_of_eq _ ht_len (k := k + 1) (by omega) hi_t hk] at hle2
    exact ⟨hle1, hle2⟩

/-- For real polynomials `p, q` with positive leading coefficients and
`p.natDegree = q.natDegree + 1`, complex-line interlacing along `complexLine 0 1` of their
complexifications is equivalent to `q.BrandenInterlaces p` (including real-rootedness of both `p`
and `q`). -/
theorem isLineInterlacedBy_zero_one_map_iff_brandenInterlaces {p q : ℝ[X]}
    (hp_pos : 0 < p.leadingCoeff) (hq_pos : 0 < q.leadingCoeff)
    (hdeg : p.natDegree = q.natDegree + 1) :
    IsLineInterlacedBy 0 1 (p.map Complex.ofRealHom) (q.map Complex.ofRealHom) ↔
      q.BrandenInterlaces p := by
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hp_pos.ne'
  have hq0 : q ≠ 0 := leadingCoeff_ne_zero.mp hq_pos.ne'
  refine ⟨fun hL ↦ ?_, fun hB ↦ ?_⟩
  · have hps : p.Splits := splits_of_roots_map_mem_complexLine_zero_one hL.2.2.2.2.1
    have hqs : q.Splits := splits_of_roots_map_mem_complexLine_zero_one hL.2.2.2.2.2.1
    exact brandenInterlaces_of_hasInterlacingRoots
      (isPosLeadRealRooted_iff q |>.mpr ⟨hqs, hq_pos⟩)
      (isPosLeadRealRooted_iff p |>.mpr ⟨hps, hp_pos⟩)
      ((isLineInterlacedBy_zero_one_map_iff_hasInterlacingRoots hp0 hq0 hps hqs hdeg).mp hL)
  · rcases (brandenInterlaces_iff q p).mp hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hq_rr, hp_rr, hqp⟩
    · exact (hq0 rfl).elim
    · exact (hp0 rfl).elim
    · exact (isLineInterlacedBy_zero_one_map_iff_hasInterlacingRoots
        hp0 hq0 hp_rr.splits hq_rr.splits hdeg).mpr hqp

private lemma comp_C_add_C_mul_X_inv {β γ : ℂ} (hγ : γ ≠ 0) (f : ℂ[X]) :
    (f.comp (C β + C γ * X)).comp (C (-β / γ) + C γ⁻¹ * X) = f := by
  rw [comp_assoc]
  have hlin : (C β + C γ * X).comp (C (-β / γ) + C γ⁻¹ * X) = X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [mul_add, ← C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hγ, C_1, one_mul,
      mul_div_cancel₀ (-β) hγ, ← add_assoc, ← C_add, add_neg_cancel, C_0, zero_add]
  rw [hlin, comp_X]

private lemma comp_C_add_C_mul_X_eq_zero_iff {β γ : ℂ} (hγ : γ ≠ 0) (f : ℂ[X]) :
    f.comp (C β + C γ * X) = 0 ↔ f = 0 :=
  ⟨fun h ↦ by rw [← comp_C_add_C_mul_X_inv hγ f, h, zero_comp], fun h ↦ by simp [h]⟩

private lemma natDegree_comp_C_add_C_mul_X {β γ : ℂ} (hγ : γ ≠ 0) (f : ℂ[X]) :
    (f.comp (C β + C γ * X)).natDegree = f.natDegree := by
  rw [natDegree_comp, add_comm (C β), natDegree_add_C, natDegree_C_mul_X _ hγ, mul_one]

private lemma roots_comp_C_add_C_mul_X {β γ : ℂ} (hγ : γ ≠ 0) (f : ℂ[X]) :
    (f.comp (C β + C γ * X)).roots = f.roots.map fun z ↦ (z - β) / γ := by
  rw [add_comm (C β), roots_comp_C_mul_X_add_C f γ β hγ.isUnit]
  apply Multiset.map_congr rfl; intro z _; simp [div_eq_inv_mul]

private lemma sortedLineCoords_zero_one_comp {β γ : ℂ} (hγ : γ ≠ 0) (f : ℂ[X]) :
    (f.comp (C β + C γ * X)).sortedLineCoords 0 1 = f.sortedLineCoords β γ := by
  rw [sortedLineCoords_def, sortedLineCoords_def, roots_comp_C_add_C_mul_X hγ, Multiset.map_map]
  congr 1; apply Multiset.map_congr rfl; intro z _; simp [lineCoord]

/-- Pulling `f` and `g` back along `z ↦ β + γ * z` (`γ ≠ 0`) identifies complex-line interlacing
along `complexLine β γ` with real-axis interlacing along `complexLine 0 1`. -/
theorem isLineInterlacedBy_comp_iff {β γ : ℂ} (hγ : γ ≠ 0) (f g : ℂ[X]) :
    IsLineInterlacedBy 0 1 (f.comp (C β + C γ * X)) (g.comp (C β + C γ * X)) ↔
      IsLineInterlacedBy β γ f g := by
  have hmem_iff : ∀ p : ℂ[X],
      (∀ w ∈ (p.comp (C β + C γ * X)).roots, w ∈ complexLine 0 1) ↔
        ∀ z ∈ p.roots, z ∈ complexLine β γ := fun p ↦ by
    rw [roots_comp_C_add_C_mul_X hγ]
    simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mem_complexLine_zero_one_iff, mem_complexLine_iff_im_div_eq_zero hγ]
  have hf0 := not_congr (comp_C_add_C_mul_X_eq_zero_iff (β := β) hγ f)
  have hg0 := not_congr (comp_C_add_C_mul_X_eq_zero_iff (β := β) hγ g)
  simp only [isLineInterlacedBy_iff, hf0, hg0, natDegree_comp_C_add_C_mul_X hγ,
    sortedLineCoords_zero_one_comp hγ, hmem_iff]
  exact ⟨fun ⟨_, hf, hg, h⟩ ↦ ⟨hγ, hf, hg, h⟩, fun ⟨_, hf, hg, h⟩ ↦ ⟨one_ne_zero, hf, hg, h⟩⟩

/-- General affine pullback bridge to `HasInterlacingRoots`: if `p, q : ℝ[X]` are nonzero splitting
polynomials with `p.natDegree = q.natDegree + 1` and `f.comp (C β + C γ * X) = C c₁ * p` and
`g.comp (C β + C γ * X) = C c₂ * q` over `ℂ` (`γ ≠ 0`, `c₁ ≠ 0`, `c₂ ≠ 0`), then
`IsLineInterlacedBy β γ f g ↔ q.HasInterlacingRoots p`. -/
theorem isLineInterlacedBy_iff_hasInterlacingRoots_of_comp_eq {β γ c₁ c₂ : ℂ} {f g : ℂ[X]}
    {p q : ℝ[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hps : p.Splits) (hqs : q.Splits)
    (hdeg : p.natDegree = q.natDegree + 1) (hγ : γ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hf_comp : f.comp (C β + C γ * X) = C c₁ * p.map Complex.ofRealHom)
    (hg_comp : g.comp (C β + C γ * X) = C c₂ * q.map Complex.ofRealHom) :
    IsLineInterlacedBy β γ f g ↔ q.HasInterlacingRoots p := by
  rw [← isLineInterlacedBy_comp_iff hγ, hf_comp, hg_comp, isLineInterlacedBy_C_mul_iff hc₁ hc₂,
    isLineInterlacedBy_zero_one_map_iff_hasInterlacingRoots hp0 hq0 hps hqs hdeg]

/-- General affine pullback bridge to `BrandenInterlaces`: if `p, q : ℝ[X]` have positive leading
coefficients and `p.natDegree = q.natDegree + 1`, and `f, g : ℂ[X]` pull back along
`C β + C γ * X` (`γ ≠ 0`) to nonzero scalar multiples of `p` and `q`, then
`IsLineInterlacedBy β γ f g ↔ q.BrandenInterlaces p` (including real-rootedness of `p` and `q`). -/
theorem isLineInterlacedBy_iff_brandenInterlaces_of_comp_eq {β γ c₁ c₂ : ℂ} {f g : ℂ[X]}
    {p q : ℝ[X]} (hp_pos : 0 < p.leadingCoeff) (hq_pos : 0 < q.leadingCoeff)
    (hdeg : p.natDegree = q.natDegree + 1) (hγ : γ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hf_comp : f.comp (C β + C γ * X) = C c₁ * p.map Complex.ofRealHom)
    (hg_comp : g.comp (C β + C γ * X) = C c₂ * q.map Complex.ofRealHom) :
    IsLineInterlacedBy β γ f g ↔ q.BrandenInterlaces p := by
  rw [← isLineInterlacedBy_comp_iff hγ, hf_comp, hg_comp, isLineInterlacedBy_C_mul_iff hc₁ hc₂,
    isLineInterlacedBy_zero_one_map_iff_brandenInterlaces hp_pos hq_pos hdeg]
end RealInterlacingBridge

/-! ### Positive and negative benchmarks on the critical line `Re(z) = -1 / 2` -/

section CriticalLineWitnesses

private lemma natDegree_criticalLine_quad :
    (((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]).natDegree = 2 := by
  have hd : ((X + C (1 / 2 : ℂ)) ^ 2 : ℂ[X]).natDegree = 2 := by
    rw [(monic_X_add_C (1 / 2 : ℂ)).natDegree_pow, natDegree_X_add_C]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hd, natDegree_C]; omega), hd]

private lemma ne_zero_criticalLine_quad :
    (((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]) ≠ 0 := by
  intro h0; have := natDegree_criticalLine_quad; rw [h0, natDegree_zero] at this; omega

private lemma isRoot_criticalLine_quad {u : ℝ} (hu : u = -1 / 2 ∨ u = 1 / 2) :
    (((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]).IsRoot
      (-1 / 2 + (u : ℂ) * Complex.I) := by
  rw [IsRoot.def, eval_add, eval_pow, eval_add, eval_X, eval_C, eval_C]
  rcases hu with rfl | rfl <;> (push_cast; ring_nf; rw [Complex.I_sq]; ring)

private noncomputable def criticalLinePair {n : ℕ} (i : Fin n) : ℝ :=
  if i.val = 0 then -1 / 2 else 1 / 2

private lemma strictMono_criticalLinePair {n : ℕ} (hn : n = 2) :
    StrictMono (criticalLinePair (n := n)) := fun i j hij ↦ by
  have hi : i.val = 0 := by omega
  have hj : j.val ≠ 0 := by omega
  simp only [criticalLinePair, hi, hj, ↓reduceIte]; norm_num

private lemma isRoot_criticalLinePair {n : ℕ} (i : Fin n) :
    (((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]).IsRoot
      (-1 / 2 + (criticalLinePair i : ℂ) * Complex.I) := by
  apply isRoot_criticalLine_quad; dsimp only [criticalLinePair]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Positive critical-line witness: `(X + 1/2)^2 + 1/4` (roots `-1/2 ± i/2`) is interlaced along
`complexLine (-1 / 2) Complex.I` by `X + 1/2` (root `-1/2`). -/
theorem isLineInterlacedBy_criticalLine_quad_linear :
    IsLineInterlacedBy (-1 / 2) Complex.I
      ((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ))
      (X + C (1 / 2 : ℂ)) := by
  have hg_deg : (X + C (1 / 2 : ℂ)).natDegree = 1 := natDegree_X_add_C (1 / 2 : ℂ)
  have hg0 : (X + C (1 / 2 : ℂ)) ≠ 0 := X_add_C_ne_zero (1 / 2 : ℂ)
  refine isLineInterlacedBy_of_strictMono Complex.I_ne_zero ne_zero_criticalLine_quad hg0
    (by rw [natDegree_criticalLine_quad, hg_deg])
    (strictMono_criticalLinePair (by rw [hg_deg]))
    (s := fun _ ↦ 0) (fun _ _ h ↦ by omega) isRoot_criticalLinePair
    (fun _ ↦ by rw [IsRoot.def, eval_add, eval_X, eval_C, Complex.ofReal_zero]; ring)
    fun i hi ↦ by
      have hi0 : i = 0 := by omega
      subst hi0; simp only [criticalLinePair, ↓reduceIte, Nat.reduceAdd, one_ne_zero]; norm_num

/-- Negative critical-line witness: `(X + 1/2)^2 + 1/4` (roots `-1/2 ± i/2`) is not interlaced
along `complexLine (-1 / 2) Complex.I` by `X + 1/2 - i` (root `-1/2 + i`). -/
theorem not_isLineInterlacedBy_criticalLine_quad_shiftedLinear :
    ¬ IsLineInterlacedBy (-1 / 2) Complex.I
      ((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ))
      (X + C (1 / 2 : ℂ) - C Complex.I) := by
  intro h
  have hg_eq : (X + C (1 / 2 : ℂ) - C Complex.I : ℂ[X]) = X + C (1 / 2 - Complex.I) := by
    rw [sub_eq_add_neg, ← C_neg, add_assoc, ← C_add, ← sub_eq_add_neg]
  have hg_deg : (X + C (1 / 2 : ℂ) - C Complex.I : ℂ[X]).natDegree = 1 := by
    rw [hg_eq]; exact natDegree_X_add_C _
  have hg0 : (X + C (1 / 2 : ℂ) - C Complex.I : ℂ[X]) ≠ 0 := by
    rw [hg_eq]; exact X_add_C_ne_zero _
  have ht_coords :
      (((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]).sortedLineCoords (-1 / 2) Complex.I =
        [-1 / 2, 1 / 2] := by
    have hmap := (sortedLineCoords_eq_map_of_strictMono (β := -1 / 2) Complex.I_ne_zero
      ne_zero_criticalLine_quad natDegree_criticalLine_quad
      (strictMono_criticalLinePair rfl) isRoot_criticalLinePair).1
    simpa [criticalLinePair, List.finRange_succ, List.finRange_zero] using hmap
  have hs_coords :
      (X + C (1 / 2 : ℂ) - C Complex.I : ℂ[X]).sortedLineCoords (-1 / 2) Complex.I = [1] := by
    have hmap := (sortedLineCoords_eq_map_of_strictMono (β := -1 / 2) Complex.I_ne_zero
      hg0 hg_deg (u := fun _ ↦ 1) (fun _ _ hij ↦ by omega) fun _ ↦ by
        rw [IsRoot.def, eval_sub, eval_add, eval_X, eval_C, eval_C, Complex.ofReal_one]; ring).1
    simpa [List.finRange_succ, List.finRange_zero] using hmap
  have h1 : 0 + 1 < ((((X + C (1 / 2 : ℂ)) ^ 2 + C (1 / 4 : ℂ)) : ℂ[X]).sortedLineCoords
      (-1 / 2) Complex.I).length := by rw [ht_coords]; decide
  have h2 : 0 < ((X + C (1 / 2 : ℂ) - C Complex.I : ℂ[X]).sortedLineCoords
      (-1 / 2) Complex.I).length := by rw [hs_coords]; decide
  have hle := (h.2.2.2.2.2.2 0 h1 h2).2
  simp only [ht_coords, hs_coords, List.getElem_cons_zero, List.getElem_cons_succ] at hle
  norm_num at hle
end CriticalLineWitnesses

end Polynomial
