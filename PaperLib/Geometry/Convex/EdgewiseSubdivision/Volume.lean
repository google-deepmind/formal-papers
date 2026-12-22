module

public import PaperLib.Geometry.Convex.EdgewiseSubdivision.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Convex.Measure
public import TauCeti.Geometry.Euclidean.Volume.Measure

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Covering, Disjoint Interiors, and Equal Volume for Edgewise Subdivisions

Geometric covering, pairwise interior disjointness, and equal-volume theory of the
Edelsbrunner--Grayson edgewise $n$-subdivision of a $d$-simplex $s$ (H. Edelsbrunner and
D. R. Grayson, *Edgewise subdivision of a simplex*, Discrete Comput. Geom. 24 (2000), 707--719),
built on `Affine.Simplex.edgewiseSubsimplex`, `Affine.Simplex.closedSimplex`, and `μHE[d]`:

- **Covering and pairwise disjoint relative interiors**
  (`edgewiseSubsimplex_closedSimplex_subset`, `iUnion_edgewiseSubsimplex_closedSimplex`,
  `disjoint_interior_edgewiseSubsimplex`, `disjoint_intrinsicInterior_edgewiseSubsimplex`,
  `disjoint_interior_closedSimplex_edgewiseSubsimplex`, `aeDisjoint_edgewiseSubsimplex`):
  the $n^d$ closed subsimplices are contained in $\Delta(s)$, cover $\Delta(s)$, and have
  pairwise disjoint algebraic, intrinsic, and topological interiors (hence are almost everywhere
  disjoint under any additive Haar measure on a finite-dimensional real normed space).
- **Equal-volume theorem** (`euclideanHausdorffMeasure_edgewiseSubsimplex`,
  `volume_edgewiseSubsimplex`, `volumeReal_edgewiseSubsimplex`): in any real inner product space,
  every subsimplex of the edgewise $n$-subdivision ($n \ge 1$) of a $d$-simplex $s$ has exact
  $d$-dimensional Euclidean Hausdorff measure $n^{-d} \, \mu_{\mathrm{HE}}^d(\Delta(s))$, and in
  ambient dimension $d$ has Lebesgue volume $n^{-d} \, \mathrm{vol}(\Delta(s))$.
- **Base-case and planar examples** (`edgewiseSubsimplex_closedSimplex_one`,
  `edgewiseSubdivisionFinset_one`, `stdEuclideanSimplex_two_edgewiseSubdivision_two`):
  verification of the $n = 1$ trivial subdivision and the planar $(d, n) = (2, 2)$ subdivision of
  `stdEuclideanSimplex 2` into $4$ triangles of area $1 / 8$ on $6$ grid vertices.

## Main declarations

- `Affine.Simplex.edgewiseSubsimplex_closedSimplex_subset`,
  `Affine.Simplex.iUnion_edgewiseSubsimplex_closedSimplex`,
  `Affine.Simplex.disjoint_interior_edgewiseSubsimplex`,
  `Affine.Simplex.disjoint_intrinsicInterior_edgewiseSubsimplex`,
  `Affine.Simplex.disjoint_interior_closedSimplex_edgewiseSubsimplex`,
  `Affine.Simplex.aeDisjoint_edgewiseSubsimplex`.
- `Affine.Simplex.euclideanHausdorffMeasure_edgewiseSubsimplex`,
  `Affine.Simplex.volume_edgewiseSubsimplex`,
  `Affine.Simplex.volumeReal_edgewiseSubsimplex`.
- `Affine.Simplex.edgewiseSubsimplex_closedSimplex_one`,
  `Affine.Simplex.edgewiseSubdivisionFinset_one`,
  `Affine.Simplex.stdEuclideanSimplex_two_edgewiseSubdivision_two`.

## References

* Ye-Chao Liu, Jannis Halbey, Sebastian Pokutta, Sébastien Designolle, *Unified Toolbox for
  Multipartite Entanglement Certification*, arXiv:2507.17435 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Function MeasureTheory Set
open scoped ENNReal Pointwise

namespace Affine.Simplex

/-! ### 1. Covering and pairwise disjoint relative interiors -/

section CoveringAndDisjoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private def antitoneExtendedCoord {d : ℕ} (g : Fin d → ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons 1 (Fin.snoc (α := fun _ ↦ ℝ) g 0)

private lemma antitoneExtendedCoord_zero {d : ℕ} (g : Fin d → ℝ) :
    antitoneExtendedCoord g 0 = 1 :=
  Fin.cons_zero 1 _

private lemma antitoneExtendedCoord_succ_castSucc {d : ℕ} (g : Fin d → ℝ) (j : Fin d) :
    antitoneExtendedCoord g j.castSucc.succ = g j := by
  rw [antitoneExtendedCoord, Fin.cons_succ, Fin.snoc_castSucc]

private lemma antitoneExtendedCoord_last {d : ℕ} (g : Fin d → ℝ) :
    antitoneExtendedCoord g (Fin.last (d + 1)) = 0 := by
  rw [← Fin.succ_last, antitoneExtendedCoord, Fin.cons_succ, Fin.snoc_last]

private lemma exists_barycentric_of_antitone_tail {d : ℕ} {g : Fin d → ℝ}
    (hanti : Antitone g) (hbds : ∀ j : Fin d, 0 ≤ g j ∧ g j ≤ 1) :
    ∃ w : Fin (d + 1) → ℝ, (∀ k : Fin (d + 1), 0 ≤ w k) ∧ ∑ k : Fin (d + 1), w k = 1 ∧
      ∀ j : Fin d,
        (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w k) =
          g j := by
  let G := antitoneExtendedCoord g
  let w : Fin (d + 1) → ℝ := fun k ↦ G k.castSucc - G k.succ
  have hG0 : G 0 = 1 := antitoneExtendedCoord_zero g
  have hG_cast : ∀ j : Fin d, G j.castSucc.succ = g j :=
    antitoneExtendedCoord_succ_castSucc g
  have hG_last : G (Fin.last (d + 1)) = 0 := antitoneExtendedCoord_last g
  have hG_anti : Antitone G := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact le_rfl
      | succ b' =>
        cases b' using Fin.lastCases with
        | last =>
          rw [hG0, Fin.succ_last, hG_last]
          norm_num
        | cast j =>
          rw [hG0, hG_cast]
          exact (hbds j).2
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
      | succ b' =>
        have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        cases a' using Fin.lastCases with
        | last => rw [← le_antisymm (Fin.le_last b') hab']
        | cast j₁ =>
          cases b' using Fin.lastCases with
          | last =>
            rw [hG_cast, Fin.succ_last, hG_last]
            exact (hbds j₁).1
          | cast j₂ =>
            rw [hG_cast, hG_cast]
            exact hanti (Fin.castSucc_le_castSucc_iff.mp hab')
  have htail : ∀ p : Fin (d + 2),
      (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (p : ℕ) ≤ (k : ℕ)), w k) = G p := by
    intro p
    induction p using Fin.reverseInduction with
    | last =>
      have hempty : (Finset.univ.filter fun k : Fin (d + 1) ↦
          (Fin.last (d + 1) : ℕ) ≤ (k : ℕ)) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, Fin.val_last, true_and,
          Finset.notMem_empty, iff_false, not_le]
        exact k.isLt
      rw [hempty, Finset.sum_empty, hG_last]
    | cast i ih =>
      have hsplit : (Finset.univ.filter fun k : Fin (d + 1) ↦ (i.castSucc : ℕ) ≤ (k : ℕ)) =
          insert i (Finset.univ.filter fun k : Fin (d + 1) ↦ (i.succ : ℕ) ≤ (k : ℕ)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        omega
      have hnotmem : i ∉ Finset.univ.filter fun k : Fin (d + 1) ↦ (i.succ : ℕ) ≤ (k : ℕ) := by
        simp [Fin.val_succ]
      rw [hsplit, Finset.sum_insert hnotmem, ih]
      dsimp [w]
      ring
  refine ⟨w, fun k ↦ sub_nonneg.mpr (hG_anti (Fin.castSucc_le_succ k)), ?_, fun j ↦ ?_⟩
  · have h0 := htail 0
    have huniv : (Finset.univ.filter fun k : Fin (d + 1) ↦ ((0 : Fin (d + 2)) : ℕ) ≤ (k : ℕ)) =
        Finset.univ := by
      ext k; simp
    rw [huniv, hG0] at h0
    exact h0
  · have hj := htail j.castSucc.succ
    have hfilt : (Finset.univ.filter fun k : Fin (d + 1) ↦ (j.castSucc.succ : ℕ) ≤ (k : ℕ)) =
        Finset.univ.filter fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ) := by
      ext k; simp
    rw [hfilt, hG_cast] at hj
    exact hj

/-- Every closed subsimplex of the Edelsbrunner--Grayson subdivision is contained in
$\Delta(s)$. -/
theorem edgewiseSubsimplex_closedSimplex_subset {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (χ : Fin d → Fin n) :
    (s.edgewiseSubsimplex hn χ).closedSimplex ⊆ s.closedSimplex := by
  refine convexHull_min ?_ s.convex_closedSimplex
  rintro _ ⟨k, rfl⟩
  rw [edgewiseSubsimplex_points]
  exact s.affineCombination_kuhnToSimplex_mem_closedSimplex hn _

private lemma sum_smul_edgewiseSubsimplex_points {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) (χ : Fin d → Fin n) {w : Fin (d + 1) → ℝ} (hw : ∑ k, w k = 1) :
    ∑ k : Fin (d + 1), w k • (s.edgewiseSubsimplex hn χ).points k =
      s.points (Fin.last d) +
        ∑ r : Fin d,
          (((edgewiseBase χ r : ℝ) +
              ∑ k ∈ Finset.univ.filter
                (fun k : Fin (d + 1) ↦ ((edgewisePerm χ).symm r : ℕ) < (k : ℕ)), w k) /
              (n : ℝ)) •
            (s.points r.castSucc - s.points r.succ) := by
  have hv : ∀ k : Fin (d + 1),
      (s.edgewiseSubsimplex hn χ).points k =
        s.points (Fin.last d) +
          ∑ r : Fin d,
            ((kuhnVertex (edgewiseBase χ) (edgewisePerm χ) k r : ℝ) / (n : ℝ)) •
              (s.points r.castSucc - s.points r.succ) := fun k ↦ by
    simpa [vsub_eq_sub, vadd_eq_add, add_comm] using
      s.affineCombination_kuhnToSimplex_eq hn
        (gridKuhnVertex (isGridKuhnSimplex_of_colorScheme χ) k)
  simp_rw [hv, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw, one_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  congr 1
  have hkv : ∀ k : Fin (d + 1),
      w k * (kuhnVertex (edgewiseBase χ) (edgewisePerm χ) k r : ℝ) =
        w k * (edgewiseBase χ r : ℝ) +
          if ((edgewisePerm χ).symm r : ℕ) < (k : ℕ) then w k else 0 := fun k ↦ by
    rw [kuhnVertex_apply, Int.cast_add, mul_add]
    congr 1
    split_ifs <;> simp
  simp_rw [hkv, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, ← Finset.sum_filter]

/-- Covering property of the Edelsbrunner--Grayson subdivision: the union of the $n^d$ closed
subsimplices equals $\Delta(s)$. -/
@[simp]
theorem iUnion_edgewiseSubsimplex_closedSimplex {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) :
    (⋃ χ : Fin d → Fin n, (s.edgewiseSubsimplex hn χ).closedSimplex) = s.closedSimplex := by
  refine Subset.antisymm (Set.iUnion_subset (s.edgewiseSubsimplex_closedSimplex_subset hn)) ?_
  intro x hx
  obtain ⟨u, hu, rfl⟩ := s.mem_closedSimplex_iff_exists_monotone.mp hx
  let y : Fin d → ℝ := fun r ↦ (n : ℝ) * u r
  have hy_mono : Monotone y := fun _ _ hr ↦
    mul_le_mul_of_nonneg_left (hu.1 hr) (Nat.cast_nonneg n)
  have hy_bds : ∀ r : Fin d, 0 ≤ y r ∧ y r ≤ (n : ℝ) := fun r ↦
    ⟨mul_nonneg (Nat.cast_nonneg n) (hu.2 r).1,
      (mul_le_mul_of_nonneg_left (hu.2 r).2 (Nat.cast_nonneg n)).trans (by simp)⟩
  let b : Fin d → ℤ := fun r ↦ min ((n : ℤ) - 1) ⌊y r⌋
  let f : Fin d → ℝ := fun r ↦ y r - (b r : ℝ)
  have hb_bds : ∀ r : Fin d, 0 ≤ b r ∧ b r + 1 ≤ (n : ℤ) := fun r ↦ by
    have hfl : 0 ≤ ⌊y r⌋ := Int.floor_nonneg.mpr (hy_bds r).1
    dsimp [b]; omega
  have hf_bds : ∀ r : Fin d, 0 ≤ f r ∧ f r ≤ 1 := fun r ↦ by
    dsimp [f, b]
    rcases le_total ((n : ℤ) - 1) ⌊y r⌋ with hle | hle
    · rw [min_eq_left hle, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      have h1 : ((n : ℝ) - 1) ≤ (⌊y r⌋ : ℝ) := by exact_mod_cast hle
      have h2 : (⌊y r⌋ : ℝ) ≤ y r := Int.floor_le (y r)
      exact ⟨by linarith, by linarith [(hy_bds r).2]⟩
    · rw [min_eq_right hle]
      exact ⟨sub_nonneg.mpr (Int.floor_le (y r)), by linarith [Int.lt_floor_add_one (y r)]⟩
  let g_lex : Fin d → ℝᵒᵈ ×ₗ (Fin d)ᵒᵈ :=
    fun r ↦ toLex (OrderDual.toDual (f r), OrderDual.toDual r)
  let π : Equiv.Perm (Fin d) := Tuple.sort g_lex
  have hg_sm : StrictMono (g_lex ∘ π) := by
    refine (Tuple.monotone_sort g_lex).strictMono_of_injective fun r₁ r₂ h ↦ ?_
    have h2 : OrderDual.toDual (π r₁) = OrderDual.toDual (π r₂) :=
      congrArg (fun x : ℝᵒᵈ ×ₗ (Fin d)ᵒᵈ ↦ (ofLex x).2) h
    exact π.injective (OrderDual.toDual.injective h2)
  have hf_anti : Antitone (f ∘ π) := fun _ _ hr ↦
    Prod.Lex.monotone_fst _ _ (Tuple.monotone_sort g_lex hr)
  have hgk : IsGridKuhnSimplex d n b π := by
    rw [isGridKuhnSimplex_iff_monotone_and_bounds]
    refine ⟨fun _ _ hr ↦ min_le_min_left _ (Int.floor_mono (hy_mono hr)), hb_bds,
      fun r₁ r₂ hr hbr ↦ ?_⟩
    by_contra hnot
    have hle : π.symm r₁ ≤ π.symm r₂ := not_lt.mp hnot
    have hlt : π.symm r₁ < π.symm r₂ :=
      lt_of_le_of_ne hle fun heq ↦ hr.ne (π.symm.injective heq)
    have hlex := hg_sm hlt
    simp only [g_lex, Function.comp_apply, Equiv.apply_symm_apply,
      Prod.Lex.toLex_lt_toLex] at hlex
    have hfle : f r₁ ≤ f r₂ := by dsimp [f]; rw [hbr]; linarith [hy_mono hr.le]
    rcases hlex with hflt | ⟨_, hrlt⟩
    · exact not_lt_of_ge hfle hflt
    · exact asymm hr hrlt
  let χ := colorSchemeOfGridKuhnSimplex hgk
  obtain ⟨w, hw_nn, hw_sum, hw_tail⟩ :=
    exists_barycentric_of_antitone_tail hf_anti (fun j ↦ hf_bds (π j))
  refine Set.mem_iUnion.mpr ⟨χ, (s.edgewiseSubsimplex hn χ).mem_closedSimplex_iff.mpr
    ⟨w, hw_nn, hw_sum, ?_⟩⟩
  rw [sum_smul_edgewiseSubsimplex_points s hn χ hw_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  have hbχ : edgewiseBase χ = b := edgewiseBase_colorSchemeOfGridKuhnSimplex hgk
  have hπχ : edgewisePerm χ = π := edgewisePerm_colorSchemeOfGridKuhnSimplex hgk
  rw [hbχ, hπχ]
  have htail := hw_tail (π.symm r)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at htail
  rw [htail]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [f, y]
  field_simp [hn0]
  ring

private lemma eq_of_pos_barycentric_edgewiseSubsimplex {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) {χ₁ χ₂ : Fin d → Fin n} {w₁ w₂ : Fin (d + 1) → ℝ}
    (hw₁_pos : ∀ k, 0 < w₁ k) (hw₁_sum : ∑ k, w₁ k = 1)
    (hw₂_pos : ∀ k, 0 < w₂ k) (hw₂_sum : ∑ k, w₂ k = 1)
    (heq : ∑ k, w₁ k • (s.edgewiseSubsimplex hn χ₁).points k =
      ∑ k, w₂ k • (s.edgewiseSubsimplex hn χ₂).points k) :
    χ₁ = χ₂ := by
  rw [sum_smul_edgewiseSubsimplex_points s hn χ₁ hw₁_sum,
    sum_smul_edgewiseSubsimplex_points s hn χ₂ hw₂_sum, add_right_inj, ← sub_eq_zero,
    ← Finset.sum_sub_distrib] at heq
  simp_rw [← sub_smul] at heq
  have hli := Fintype.linearIndependent_iff.mp s.linearIndependent_points_castSucc_sub_succ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f₁ : Fin d → ℝ := fun r ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ ((edgewisePerm χ₁).symm r : ℕ) < (k : ℕ)),
      w₁ k
  let f₂ : Fin d → ℝ := fun r ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ ((edgewisePerm χ₂).symm r : ℕ) < (k : ℕ)),
      w₂ k
  have hcoord : ∀ r : Fin d,
      (edgewiseBase χ₁ r : ℝ) + f₁ r = (edgewiseBase χ₂ r : ℝ) + f₂ r := fun r ↦
    (div_left_inj₀ hn0).mp (sub_eq_zero.mp (hli _ heq r))
  have hf_Ico : ∀ (π : Equiv.Perm (Fin d)) (w : Fin (d + 1) → ℝ),
      (∀ k, 0 < w k) → ∑ k, w k = 1 → ∀ r : Fin d,
        0 ≤ (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k) ∧
          (∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k) <
            1 := by
    intro π w hw_pos hw_sum r
    refine ⟨Finset.sum_nonneg fun k _ ↦ (hw_pos k).le, ?_⟩
    have hsub : (Finset.univ.filter fun k : Fin (d + 1) ↦ (π.symm r : ℕ) < (k : ℕ)) ⊆
        Finset.univ.erase 0 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, Fin.val_zero] at hk ⊢
      exact ⟨by omega, trivial⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hw_pos k).le
    have herase : ∑ k ∈ Finset.univ.erase (0 : Fin (d + 1)), w k = 1 - w 0 := by
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ (0 : Fin (d + 1)))
      linarith
    linarith [hw_pos 0]
  have hb_eq : edgewiseBase χ₁ = edgewiseBase χ₂ := by
    ext r
    have hfl1 : ⌊(edgewiseBase χ₁ r : ℝ) + f₁ r⌋ = edgewiseBase χ₁ r := by
      rw [Int.floor_intCast_add,
        Int.floor_eq_zero_iff.mpr (hf_Ico (edgewisePerm χ₁) w₁ hw₁_pos hw₁_sum r), add_zero]
    have hfl2 : ⌊(edgewiseBase χ₂ r : ℝ) + f₂ r⌋ = edgewiseBase χ₂ r := by
      rw [Int.floor_intCast_add,
        Int.floor_eq_zero_iff.mpr (hf_Ico (edgewisePerm χ₂) w₂ hw₂_pos hw₂_sum r), add_zero]
    rw [← hfl1, ← hfl2, hcoord r]
  have hf_eq : f₁ = f₂ := by
    ext r
    have hr := hcoord r
    rw [hb_eq] at hr
    linarith
  have hanti : ∀ (w : Fin (d + 1) → ℝ),
      (∀ k, 0 < w k) → StrictAnti (fun j : Fin d ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w k) := by
    intro w hw_pos j₁ j₂ hj
    have hsub : (Finset.univ.filter fun k : Fin (d + 1) ↦ (j₂ : ℕ) < (k : ℕ)) ⊆
        Finset.univ.filter fun k : Fin (d + 1) ↦ (j₁ : ℕ) < (k : ℕ) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_trans hj hk
    have hmem1 : j₁.succ ∈ Finset.univ.filter fun k : Fin (d + 1) ↦ (j₁ : ℕ) < (k : ℕ) := by
      simp [Fin.val_succ]
    have hnot2 : j₁.succ ∉ Finset.univ.filter fun k : Fin (d + 1) ↦ (j₂ : ℕ) < (k : ℕ) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, not_lt]
      exact hj
    exact Finset.sum_lt_sum_of_subset hsub hmem1 hnot2 (hw_pos j₁.succ) fun k _ _ ↦ (hw_pos k).le
  have hsa1 : StrictAnti (f₁ ∘ edgewisePerm χ₁) := by
    have hcomp : f₁ ∘ edgewisePerm χ₁ = fun j : Fin d ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w₁ k := by
      ext j; simp only [Function.comp_apply, f₁, Equiv.symm_apply_apply]
    rw [hcomp]
    exact hanti w₁ hw₁_pos
  have hsa2 : StrictAnti (f₁ ∘ edgewisePerm χ₂) := by
    rw [hf_eq]
    have hcomp : f₂ ∘ edgewisePerm χ₂ = fun j : Fin d ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w₂ k := by
      ext j; simp only [Function.comp_apply, f₂, Equiv.symm_apply_apply]
    rw [hcomp]
    exact hanti w₂ hw₂_pos
  have hcomp_eq : f₁ ∘ edgewisePerm χ₁ = f₁ ∘ edgewisePerm χ₂ :=
    Tuple.unique_antitone hsa1.antitone hsa2.antitone
  have hf₁_inj : Injective f₁ := by
    intro a b hab
    have hπeq : edgewisePerm χ₁ ((edgewisePerm χ₁).symm a) =
        edgewisePerm χ₁ ((edgewisePerm χ₁).symm b) :=
      congrArg (edgewisePerm χ₁)
        (hsa1.injective (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hab))
    simpa only [Equiv.apply_symm_apply] using hπeq
  have hπ_eq : edgewisePerm χ₁ = edgewisePerm χ₂ := Equiv.ext fun j ↦
    hf₁_inj (congrFun hcomp_eq j)
  exact (gridKuhnSimplexEquivColorScheme d n).symm.injective
    (by simp only [gridKuhnSimplexEquivColorScheme_symm_apply, hb_eq, hπ_eq])

/-- Distinct Edelsbrunner--Grayson subsimplices have disjoint algebraic interiors
`Affine.Simplex.interior`. -/
theorem disjoint_interior_edgewiseSubsimplex {d n : ℕ} (s : Affine.Simplex ℝ E d)
    (hn : 1 ≤ n) {χ₁ χ₂ : Fin d → Fin n} (hχ : χ₁ ≠ χ₂) :
    Disjoint (s.edgewiseSubsimplex hn χ₁).interior (s.edgewiseSubsimplex hn χ₂).interior := by
  rw [Set.disjoint_left]
  rintro x ⟨w₁, hw₁_sum, hw₁_Ioo, rfl⟩ ⟨w₂, hw₂_sum, hw₂_Ioo, heq⟩
  rw [(s.edgewiseSubsimplex hn χ₁).affineCombination_univ_eq_sum_smul hw₁_sum,
    (s.edgewiseSubsimplex hn χ₂).affineCombination_univ_eq_sum_smul hw₂_sum] at heq
  exact hχ (eq_of_pos_barycentric_edgewiseSubsimplex s hn
    (fun k ↦ (hw₁_Ioo k).1) hw₁_sum (fun k ↦ (hw₂_Ioo k).1) hw₂_sum heq.symm)

end CoveringAndDisjoint

/-! ### 2. Relative interiors, Haar measure, and the equal-volume theorem -/

section NormedAndMeasure

/-- In any real normed space, distinct Edelsbrunner--Grayson subsimplices have disjoint relative
interiors `intrinsicInterior ℝ`. -/
theorem disjoint_intrinsicInterior_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    {χ₁ χ₂ : Fin d → Fin n} (hχ : χ₁ ≠ χ₂) :
    Disjoint (intrinsicInterior ℝ (s.edgewiseSubsimplex hn χ₁).closedSimplex)
      (intrinsicInterior ℝ (s.edgewiseSubsimplex hn χ₂).closedSimplex) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [closedSimplex_def,
    (s.edgewiseSubsimplex hn χ₁).independent.mem_intrinsicInterior_convexHull_iff] at hx₁
  rw [closedSimplex_def,
    (s.edgewiseSubsimplex hn χ₂).independent.mem_intrinsicInterior_convexHull_iff] at hx₂
  obtain ⟨w₁, hw₁_pos, hw₁_sum, rfl⟩ := hx₁
  obtain ⟨w₂, hw₂_pos, hw₂_sum, heq⟩ := hx₂
  rw [(s.edgewiseSubsimplex hn χ₁).affineCombination_univ_eq_sum_smul hw₁_sum,
    (s.edgewiseSubsimplex hn χ₂).affineCombination_univ_eq_sum_smul hw₂_sum] at heq
  exact hχ (eq_of_pos_barycentric_edgewiseSubsimplex s hn
    hw₁_pos hw₁_sum hw₂_pos hw₂_sum heq.symm)

/-- In any real normed space, distinct Edelsbrunner--Grayson subsimplices have disjoint ambient
topological interiors. -/
theorem disjoint_interior_closedSimplex_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    {χ₁ χ₂ : Fin d → Fin n} (hχ : χ₁ ≠ χ₂) :
    Disjoint (interior (s.edgewiseSubsimplex hn χ₁).closedSimplex)
      (interior (s.edgewiseSubsimplex hn χ₂).closedSimplex) :=
  (s.disjoint_intrinsicInterior_edgewiseSubsimplex hn hχ).mono
    interior_subset_intrinsicInterior interior_subset_intrinsicInterior

/-- In a finite-dimensional real normed space equipped with an additive Haar measure $\mu$,
distinct Edelsbrunner--Grayson closed subsimplices are almost everywhere disjoint. -/
theorem aeDisjoint_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [Measure.IsAddHaarMeasure μ] {d n : ℕ} (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n)
    {χ₁ χ₂ : Fin d → Fin n} (hχ : χ₁ ≠ χ₂) :
    AEDisjoint μ (s.edgewiseSubsimplex hn χ₁).closedSimplex
      (s.edgewiseSubsimplex hn χ₂).closedSimplex :=
  (s.edgewiseSubsimplex hn χ₁).convex_closedSimplex.aedisjoint_of_disjoint_interior
    (s.edgewiseSubsimplex hn χ₂).convex_closedSimplex
    (s.disjoint_interior_closedSimplex_edgewiseSubsimplex hn hχ)

private def unitMonotoneSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  { u : Fin d → ℝ | Monotone u ∧ ∀ r : Fin d, 0 ≤ u r ∧ u r ≤ 1 }

private lemma isClosed_unitMonotoneSimplex (d : ℕ) : IsClosed (unitMonotoneSimplex d) := by
  have h1 : IsClosed { u : Fin d → ℝ | Monotone u } := by
    have heq : { u : Fin d → ℝ | Monotone u } =
        ⋂ (r₁ : Fin d) (r₂ : Fin d) (_ : r₁ ≤ r₂), { u : Fin d → ℝ | u r₁ ≤ u r₂ } := by
      ext u; simp [Monotone]
    rw [heq]
    exact isClosed_iInter fun r₁ ↦ isClosed_iInter fun r₂ ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply r₁) (continuous_apply r₂)
  have h2 : IsClosed { u : Fin d → ℝ | ∀ r : Fin d, 0 ≤ u r ∧ u r ≤ 1 } := by
    have heq : { u : Fin d → ℝ | ∀ r : Fin d, 0 ≤ u r ∧ u r ≤ 1 } =
        ⋂ r : Fin d, ({ u : Fin d → ℝ | 0 ≤ u r } ∩ { u : Fin d → ℝ | u r ≤ 1 }) := by
      ext u; simp
    rw [heq]
    exact isClosed_iInter fun r ↦
      (isClosed_le continuous_const (continuous_apply r)).inter
        (isClosed_le (continuous_apply r) continuous_const)
  exact h1.inter h2

private noncomputable def cumulDirectionEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (s : Affine.Simplex ℝ E d) :
    (Fin d → ℝ) ≃ₗ[ℝ] (affineSpan ℝ (Set.range s.points)).direction :=
  let S := affineSpan ℝ (Set.range s.points)
  have hmem : ∀ r : Fin d, s.points r.castSucc - s.points r.succ ∈ S.direction := fun r ↦ by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self r.castSucc) (Set.mem_range_self r.succ)
  let f : (Fin d → ℝ) →ₗ[ℝ] S.direction :=
    { toFun := fun u ↦ ⟨∑ r : Fin d, u r • (s.points r.castSucc - s.points r.succ),
        Submodule.sum_mem _ fun r _ ↦ S.direction.smul_mem (u r) (hmem r)⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c u ↦ Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
  have hinj : Injective f := by
    intro u₁ u₂ h
    have hval : ∑ r : Fin d, (u₁ r - u₂ r) • (s.points r.castSucc - s.points r.succ) = 0 := by
      simpa [f, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using congrArg Subtype.val h
    ext r
    exact sub_eq_zero.mp
      (Fintype.linearIndependent_iff.mp s.linearIndependent_points_castSucc_sub_succ _ hval r)
  have hfin : FiniteDimensional ℝ S.direction := by
    rw [direction_affineSpan]
    exact FiniteDimensional.span_of_finite ℝ
      ((Set.finite_range s.points).vsub (Set.finite_range s.points))
  have hdim : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ S.direction := by
    rw [Module.finrank_fin_fun, direction_affineSpan,
      s.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))]
  LinearEquiv.ofBijective f ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Edelsbrunner--Grayson Equal-Volume Theorem (`μHE[d]` form): in any real inner product space,
every subsimplex of the edgewise $n$-subdivision ($n \ge 1$) of a $d$-simplex $s$ has exact
$d$-dimensional Euclidean Hausdorff measure $n^{-d} \, \mu_{\mathrm{HE}}^d(\Delta(s))$. -/
theorem euclideanHausdorffMeasure_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {d n : ℕ}
    (s : Affine.Simplex ℝ E d) (hn : 1 ≤ n) (χ : Fin d → Fin n) :
    μHE[d] (s.edgewiseSubsimplex hn χ).closedSimplex =
      ((n : ℝ≥0∞) ^ d)⁻¹ * μHE[d] s.closedSimplex := by
  let S : AffineSubspace ℝ E := affineSpan ℝ (Set.range s.points)
  let q : S := ⟨s.points (Fin.last d), mem_affineSpan ℝ (Set.mem_range_self _)⟩
  have : Nonempty S := ⟨q⟩
  have hfinS : FiniteDimensional ℝ S.direction := by
    rw [direction_affineSpan]
    exact FiniteDimensional.span_of_finite ℝ
      ((Set.finite_range s.points).vsub (Set.finite_range s.points))
  have hrank : Module.finrank ℝ S.direction = d := by
    rw [direction_affineSpan, s.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))]
  let φ : S.direction → E := fun v ↦ ((v +ᵥ q : S) : E)
  have hmeas_eq : ∀ {t : Set E}, t ⊆ S → μHE[d] t = volume (φ ⁻¹' t) := by
    intro t ht
    rw [← @InnerProductSpace.euclideanHausdorffMeasure_eq_volume S.direction _ _ _ _ hfinS,
      hrank, (S.isometry_coe_vadd q).euclideanHausdorffMeasure_preimage t, S.range_coe_vadd q,
      Set.inter_eq_left.mpr ht]
  have hs_sub : s.closedSimplex ⊆ S := by
    rw [s.closedSimplex_eq_closedInterior]
    exact s.closedInterior_subset_affineSpan
  have hχ_sub : (s.edgewiseSubsimplex hn χ).closedSimplex ⊆ S :=
    (s.edgewiseSubsimplex_closedSimplex_subset hn χ).trans hs_sub
  rw [hmeas_eq hχ_sub, hmeas_eq hs_sub]
  let L := cumulDirectionEquiv s
  let μ₀ : Measure (Fin d → ℝ) := (volume : Measure S.direction).map L.symm
  have : Measure.IsAddHaarMeasure μ₀ := Measure.MapLinearEquiv.isAddHaarMeasure volume L.symm
  have hμ₀_smul :
      μ₀ = Measure.addHaarScalarFactor μ₀ volume • (volume : Measure (Fin d → ℝ)) :=
    Measure.isAddLeftInvariant_eq_smul μ₀ volume
  have hvol_image : ∀ {A : Set (Fin d → ℝ)}, MeasurableSet A →
      volume (L '' A) = (Measure.addHaarScalarFactor μ₀ volume : ℝ≥0∞) * volume A := by
    intro A hA
    have hpre : L '' A = L.symm ⁻¹' A := L.image_eq_preimage_symm A
    have hm : Measurable L.symm := L.symm.toContinuousLinearEquiv.continuous.measurable
    have hmap : μ₀ A = volume (L.symm ⁻¹' A) := Measure.map_apply hm hA
    have hμA := congrArg (fun ν : Measure (Fin d → ℝ) ↦ ν A) hμ₀_smul
    rw [hpre, ← hmap, hμA, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hpre_s : φ ⁻¹' s.closedSimplex = L '' unitMonotoneSimplex d := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, heq⟩ := s.mem_closedSimplex_iff_exists_monotone.mp hv
      refine ⟨u, hu, Subtype.ext ?_⟩
      change ∑ r : Fin d, u r • (s.points r.castSucc - s.points r.succ) = (v : E)
      have hφ : (φ v : E) = (v : E) + s.points (Fin.last d) := rfl
      rw [hφ] at heq
      rw [add_comm] at heq
      exact add_right_cancel heq
    · rintro ⟨u, hu, rfl⟩
      change (L u : E) + s.points (Fin.last d) ∈ s.closedSimplex
      rw [s.mem_closedSimplex_iff_exists_monotone]
      exact ⟨u, hu, add_comm _ _⟩
  let τ : Equiv.Perm (Fin d) := edgewisePerm χ * Fin.revPerm
  let e_perm := MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) τ
  let b_vec : Fin d → ℝ := fun r ↦ (edgewiseBase χ r : ℝ)
  let A_χ : Set (Fin d → ℝ) := (n : ℝ)⁻¹ • (b_vec +ᵥ (e_perm '' unitMonotoneSimplex d))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he_apply_gen : ∀ (f : Fin d → ℝ) (r : Fin d),
      e_perm f r = f (Fin.rev ((edgewisePerm χ).symm r)) := fun f r ↦ by
    have hτr : τ (Fin.rev ((edgewisePerm χ).symm r)) = r := by
      change (edgewisePerm χ) (Fin.revPerm ((edgewisePerm χ).symm r).rev) = r
      rw [Fin.revPerm_apply, Fin.rev_rev, Equiv.apply_symm_apply]
    conv_lhs => rw [← hτr]
    dsimp [e_perm]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have hpre_χ : φ ⁻¹' (s.edgewiseSubsimplex hn χ).closedSimplex = L '' A_χ := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := (s.edgewiseSubsimplex hn χ).mem_closedSimplex_iff.mp hv
      let g : Fin d → ℝ := fun j ↦
        ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ (j : ℕ) < (k : ℕ)), w k
      let u : Fin d → ℝ := fun m ↦ g (Fin.rev m)
      have hu_mem : u ∈ unitMonotoneSimplex d := by
        refine ⟨fun m₁ m₂ hm ↦ ?_, fun m ↦ ⟨Finset.sum_nonneg fun k _ ↦ hw_nn k, ?_⟩⟩
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ hw_nn k
          simp only [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, lt_of_le_of_lt (Fin.rev_anti hm) hk.2⟩
        · dsimp [u, g]
          rw [← hw_sum]
          exact Finset.sum_le_univ_sum_of_nonneg hw_nn
      refine ⟨(n : ℝ)⁻¹ • (b_vec +ᵥ e_perm u),
        Set.smul_mem_smul_set (Set.vadd_mem_vadd_set ⟨u, hu_mem, rfl⟩), Subtype.ext ?_⟩
      have hsum := sum_smul_edgewiseSubsimplex_points s hn χ hw_sum
      rw [hw_eq] at hsum
      have he_apply : ∀ r : Fin d, e_perm u r = g ((edgewisePerm χ).symm r) := fun r ↦ by
        rw [he_apply_gen u r]
        simp [u]
      have hcoord : ∀ r : Fin d,
          ((n : ℝ)⁻¹ • (b_vec +ᵥ e_perm u)) r =
            ((edgewiseBase χ r : ℝ) + g ((edgewisePerm χ).symm r)) / (n : ℝ) := fun r ↦ by
        simp [b_vec, he_apply r, div_eq_inv_mul]
      change ∑ r : Fin d, ((n : ℝ)⁻¹ • (b_vec +ᵥ e_perm u)) r •
        (s.points r.castSucc - s.points r.succ) = (v : E)
      simp_rw [hcoord]
      have hφ : (φ v : E) = (v : E) + s.points (Fin.last d) := rfl
      rw [hφ] at hsum
      rw [add_comm (s.points (Fin.last d))] at hsum
      exact add_right_cancel hsum.symm
    · rintro ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      change (L ((n : ℝ)⁻¹ • (b_vec +ᵥ e_perm u)) : E) + s.points (Fin.last d) ∈
        (s.edgewiseSubsimplex hn χ).closedSimplex
      rw [(s.edgewiseSubsimplex hn χ).mem_closedSimplex_iff]
      let g : Fin d → ℝ := fun j ↦ u (Fin.rev j)
      obtain ⟨w, hw_nn, hw_sum, hw_tail⟩ := exists_barycentric_of_antitone_tail
        (fun j₁ j₂ hj ↦ hu.1 (Fin.rev_anti hj)) (fun j ↦ hu.2 (Fin.rev j))
      refine ⟨w, hw_nn, hw_sum, ?_⟩
      rw [sum_smul_edgewiseSubsimplex_points s hn χ hw_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      rw [hw_tail ((edgewisePerm χ).symm r)]
      have he_apply : e_perm u r = g ((edgewisePerm χ).symm r) := he_apply_gen u r
      dsimp [b_vec]
      change ((edgewiseBase χ r : ℝ) + g ((edgewisePerm χ).symm r)) / (n : ℝ) =
        (n : ℝ)⁻¹ * ((edgewiseBase χ r : ℝ) + e_perm u r)
      rw [he_apply]
      ring
  have hm_unit : MeasurableSet (unitMonotoneSimplex d) :=
    (isClosed_unitMonotoneSimplex d).measurableSet
  have hm_perm : MeasurableSet (e_perm '' unitMonotoneSimplex d) :=
    e_perm.measurableEmbedding.measurableSet_image.mpr hm_unit
  have hm_vadd : MeasurableSet (b_vec +ᵥ (e_perm '' unitMonotoneSimplex d)) :=
    hm_perm.const_vadd b_vec
  have hm_Aχ : MeasurableSet A_χ :=
    (Homeomorph.smul (Units.mk0 (n : ℝ)⁻¹ (inv_ne_zero hn0))).isClosedEmbedding.measurableEmbedding
      |>.measurableSet_image.mpr hm_vadd
  rw [hpre_χ, hpre_s, hvol_image hm_Aχ, hvol_image hm_unit]
  have hvol_Aχ : volume A_χ = ((n : ℝ≥0∞) ^ d)⁻¹ * volume (unitMonotoneSimplex d) := by
    dsimp [A_χ]
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Module.finrank_fin_fun, measure_vadd]
    have hperm : volume (e_perm '' unitMonotoneSimplex d) = volume (unitMonotoneSimplex d) := by
      rw [e_perm.image_eq_preimage_symm]
      exact (volume_measurePreserving_piCongrLeft (fun _ : Fin d ↦ ℝ) τ).symm.measure_preimage
        hm_unit.nullMeasurableSet
    rw [hperm, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr (by omega)) d),
      ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  rw [hvol_Aχ, ← mul_assoc, mul_comm (Measure.addHaarScalarFactor μ₀ volume : ℝ≥0∞), mul_assoc]

/-- Edelsbrunner--Grayson Equal-Volume Theorem (`volume` form): in a $d$-dimensional real inner
product space, every subsimplex of the edgewise $n$-subdivision ($n \ge 1$) of a $d$-simplex $s$
has Lebesgue measure $n^{-d} \, \mathrm{vol}(\Delta(s))$. -/
theorem volume_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d n : ℕ}
    (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) :
    volume (s.edgewiseSubsimplex hn χ).closedSimplex =
      ((n : ℝ≥0∞) ^ d)⁻¹ * volume s.closedSimplex := by
  have hvol : (volume : Measure E) = μHE[d] := by
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hvol, s.euclideanHausdorffMeasure_edgewiseSubsimplex hn χ]

/-- Edelsbrunner--Grayson Equal-Volume Theorem (`volume.real` form): in a $d$-dimensional real
inner product space, every subsimplex of the edgewise $n$-subdivision ($n \ge 1$) of a $d$-simplex
$s$ has real Lebesgue volume $n^{-d} \, \mathrm{vol}_{\mathbb{R}}(\Delta(s))$. -/
theorem volumeReal_edgewiseSubsimplex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {d n : ℕ}
    (s : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d) (hn : 1 ≤ n)
    (χ : Fin d → Fin n) :
    volume.real (s.edgewiseSubsimplex hn χ).closedSimplex =
      ((n : ℝ) ^ d)⁻¹ * volume.real s.closedSimplex := by
  rw [measureReal_def, measureReal_def, s.volume_edgewiseSubsimplex hdim hn χ,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

end NormedAndMeasure

/-! ### 3. Base-case and planar examples -/

section Examples

/-- At resolution $n = 1$, the unique Edelsbrunner--Grayson subsimplex has closed hull equal to
$\Delta(s)$. -/
@[simp]
theorem edgewiseSubsimplex_closedSimplex_one {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (s : Affine.Simplex ℝ E d) (χ : Fin d → Fin 1) :
    (s.edgewiseSubsimplex (le_refl 1) χ).closedSimplex = s.closedSimplex := by
  have huniq : ∀ χ' : Fin d → Fin 1, χ' = χ := fun χ' ↦ Subsingleton.elim χ' χ
  rw [← s.iUnion_edgewiseSubsimplex_closedSimplex (le_refl 1)]
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun hx ↦ ⟨χ, hx⟩, fun ⟨χ', hx⟩ ↦ by rwa [huniq χ'] at hx⟩

/-- At resolution $n = 1$, `edgewiseSubdivisionFinset` is the singleton `{s.closedSimplex}`. -/
@[simp]
theorem edgewiseSubdivisionFinset_one {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (s : Affine.Simplex ℝ E d) :
    s.edgewiseSubdivisionFinset (le_refl 1) = {s.closedSimplex} := by
  ext A
  simp only [mem_edgewiseSubdivisionFinset_iff, Finset.mem_singleton,
    edgewiseSubsimplex_closedSimplex_one]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨fun _ ↦ 0, h.symm⟩⟩

private lemma volumeReal_fullSimplex_two : volume.real (TauCeti.fullSimplex 2) = 1 / 2 := by
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 1
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.neg _).trans (Homeomorph.vaddConst c)
  let T₂ : Set (EuclideanSpace ℝ (Fin 2)) := e '' T₁
  have hT₂_mem : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ T₂ ↔ c - x ∈ T₁ := fun x ↦ by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hcy : c - e y = y := by ext i; simp [e, c]
      rwa [hcy]
    · intro hx
      refine ⟨c - x, hx, ?_⟩
      ext i; simp [e, c]
  have hdisj : Disjoint (interior T₁) (interior T₂) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [← e.image_interior] at hx₂
    obtain ⟨y, hy, rfl⟩ := hx₂
    rw [TauCeti.mem_interior_fullSimplex_iff, Fin.sum_univ_two] at hx₁ hy
    have he0 : (e y) 0 = 1 - y 0 := by simp [e, c, sub_eq_add_neg, add_comm]
    have he1 : (e y) 1 = 1 - y 1 := by simp [e, c, sub_eq_add_neg, add_comm]
    linarith [hx₁.2, hy.2, he0, he1]
  have hT₂_eq : T₂ = c +ᵥ (-T₁) := by
    ext x; simp [T₂, e, Set.mem_vadd_set, Set.mem_neg, add_comm]
  have hconv₂ : Convex ℝ T₂ := by
    rw [hT₂_eq]
    exact (TauCeti.convex_fullSimplex 2).neg.vadd _
  have hae : AEDisjoint volume T₁ T₂ :=
    (TauCeti.convex_fullSimplex 2).aedisjoint_of_disjoint_interior hconv₂ hdisj
  have hm₂ : NullMeasurableSet T₂ volume :=
    (e.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      (TauCeti.measurableSet_fullSimplex 2)).nullMeasurableSet
  have hvol₂ : volume T₂ = volume T₁ := by
    rw [hT₂_eq, measure_vadd, Measure.measure_neg]
  have hunion : T₁ ∪ T₂ =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_union, T₁, hT₂_mem, TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two,
      Fin.forall_fin_two, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
    have hc0 : (c - x) 0 = 1 - x 0 := rfl
    have hc1 : (c - x) 1 = 1 - x 1 := rfl
    have hx0 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x) 0 = x 0 := rfl
    have hx1 : ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x) 1 = x 1 := rfl
    rw [hc0, hc1, hx0, hx1]
    rcases le_total (x 0 + x 1) 1 with hle | hle
    · constructor
      · rintro (⟨⟨h0, h1⟩, _⟩ | ⟨⟨h0, h1⟩, hsum⟩) <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩⟩; exact Or.inl ⟨⟨h0, h1⟩, hle⟩
    · constructor
      · rintro (⟨⟨h0, h1⟩, hsum⟩ | ⟨⟨h0, h1⟩, _⟩) <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨_, h0⟩, ⟨_, h1⟩⟩; exact Or.inr ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hvol_union : volume (T₁ ∪ T₂) = 1 := by
    rw [hunion,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi]
    simp [Real.volume_Icc]
  have hsum : volume T₁ + volume T₁ = 1 := by
    calc volume T₁ + volume T₁ = volume T₁ + volume T₂ := by rw [hvol₂]
      _ = volume (T₁ ∪ T₂) := (measure_union₀ hm₂ hae).symm
      _ = 1 := hvol_union
  have hfin : volume T₁ ≠ ⊤ := by
    intro htop; simp [htop] at hsum
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin hfin, ENNReal.toReal_one] at hreal
  change (volume T₁).toReal = 1 / 2
  linarith

/-- Planar example ($d = 2$, $n = 2$): the edgewise $2$-subdivision of the canonical Euclidean
$2$-simplex `stdEuclideanSimplex 2` produces $4$ subsimplices, each of real area $1 / 8$, spanning
$6$ grid vertices. -/
theorem stdEuclideanSimplex_two_edgewiseSubdivision_two :
    ((stdEuclideanSimplex 2).edgewiseSubdivisionFinset (by decide : 1 ≤ 2)).card = 4 ∧
      (∀ χ : Fin 2 → Fin 2,
        volume.real
          ((stdEuclideanSimplex 2).edgewiseSubsimplex (by decide : 1 ≤ 2) χ).closedSimplex =
            1 / 8) ∧
      Set.ncard (⋃ χ : Fin 2 → Fin 2,
        Set.range ((stdEuclideanSimplex 2).edgewiseSubsimplex (by decide : 1 ≤ 2) χ).points) =
        6 := by
  refine ⟨by rw [card_edgewiseSubdivisionFinset]; decide, fun χ ↦ ?_,
    by rw [ncard_iUnion_range_edgewiseSubsimplex_points]; decide⟩
  rw [(stdEuclideanSimplex 2).volumeReal_edgewiseSubsimplex (finrank_euclideanSpace_fin (𝕜 := ℝ)
    (n := 2)) (by decide : 1 ≤ 2) χ, stdEuclideanSimplex_closedSimplex, volumeReal_fullSimplex_two]
  norm_num

end Examples

end Affine.Simplex
