module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.GroupAction.Quotient

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Path Graph Colorings, Precise Chromatic Enumeration, and Unlabeled Orbits

This module develops chromatic enumeration, surjective (precise) chromatic enumeration, palette
permutation quotients, and color-multiplicity profile decompositions on finite simple graphs under
standard Lean axioms, specializing them to the canonical path graph `SimpleGraph.pathGraph L` on
`Fin L`:

1. **Chromatic and precise chromatic counts**: vertex-peeling equivalence
   `SimpleGraph.pathGraphSuccSuccColoringEquiv`, product formula `P(L, m) = m * (m - 1) ^ (L - 1)`,
   palette-subset decomposition
   `SimpleGraph.card_coloring_eq_sum_choose_mul_surjectiveColoringCount`,
   triangular recurrence `SimpleGraph.precisePathChromaticCount_eq_sub_sum`, boundary and vanishing
   lemmas, and closed Stirling formula `P#(L, m) = m! * (L - 1).stirlingSecond (m - 1)`.
2. **Palette symmetry, unlabeled precise colorings, and Bell numbers**: scoped `Equiv.Perm (Fin m)`
   action via `SimpleGraph.recolorOfEquiv`, freeness on surjective proper colorings, orbit identity
   `m! * |UnlabeledPreciseColoring G m| = surjectiveColoringCount G m`, Stirling formula on paths,
   and total unlabeled sum across `1 ≤ m ≤ L` equal to `(L - 1).bell`.
3. **Color-multiplicity profiles and fiberwise decomposition**: profile coloring count
   `SimpleGraph.pathProfileColoringCount`, vertex color-multiplicity profile
   `SimpleGraph.colorMultiplicityProfile`, fiberwise recovery of `pathChromaticCount` and
   `precisePathChromaticCount`, and concrete four-vertex benchmark values.

## Main declarations

- `SimpleGraph.surjectiveColoringCount`, `SimpleGraph.pathChromaticCount`,
  `SimpleGraph.precisePathChromaticCount`, `SimpleGraph.pathGraphSuccSuccColoringEquiv`,
  `SimpleGraph.pathChromaticCount_succ`, `SimpleGraph.pathChromaticCount_eq_mul_pow`,
  `SimpleGraph.card_coloring_eq_sum_choose_mul_surjectiveColoringCount`,
  `SimpleGraph.pathChromaticCount_eq_sum_choose_mul_precisePathChromaticCount`,
  `SimpleGraph.pathChromaticCount_eq_sum_Icc_choose_mul_precisePathChromaticCount`,
  `SimpleGraph.precisePathChromaticCount_eq_sub_sum`,
  `SimpleGraph.precisePathChromaticCount_eq_factorial_mul_stirlingSecond`.
- `SimpleGraph.instMulActionPermColoring`, `SimpleGraph.perm_smul_coloring_apply`,
  `SimpleGraph.instMulActionPermSurjectiveColoring`,
  `SimpleGraph.coe_perm_smul_surjectiveColoring`, `SimpleGraph.perm_smul_surjectiveColoring_apply`,
  `SimpleGraph.eq_one_of_perm_smul_surjectiveColoring_eq`,
  `SimpleGraph.stabilizer_perm_surjectiveColoring_eq_bot`,
  `SimpleGraph.instIsCancelSMulPermSurjectiveColoring`, `SimpleGraph.UnlabeledPreciseColoring`,
  `SimpleGraph.surjectiveColoringEquivUnlabeledProdPerm`,
  `SimpleGraph.factorial_mul_card_unlabeledPreciseColoring`,
  `SimpleGraph.card_unlabeledPreciseColoring_pathGraph`,
  `SimpleGraph.sum_card_unlabeledPreciseColoring_pathGraph_eq_bell`.
- `SimpleGraph.pathProfileColoringCount`, `SimpleGraph.pathProfileColoringCastEquiv`,
  `SimpleGraph.colorMultiplicityProfile`,
  `SimpleGraph.sum_piAntidiag_pathProfileColoringCount_eq_pathChromaticCount`,
  `SimpleGraph.sum_piAntidiag_pos_pathProfileColoringCount_eq_precisePathChromaticCount`,
  `SimpleGraph.pathColoring_benchmark_four_three`.

## References

* Harry Hylock, Matthew C. Lettington, Karl Michael Schmidt, *On c-polynomial factorisations*,
  arXiv:2609.38567 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Section 1: Surjective, Path Chromatic, and Precise Path Chromatic Counts -/

section ChromaticAndPrecise

/-- The number of surjective (precise) proper `m`-colorings of a finite simple graph `G`. -/
noncomputable def surjectiveColoringCount {V : Type*} (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    ℕ :=
  Fintype.card {c : G.Coloring (Fin m) // Function.Surjective c}

theorem surjectiveColoringCount_def {V : Type*} (G : SimpleGraph V) [Fintype V] (m : ℕ) :
    G.surjectiveColoringCount m =
      Fintype.card {c : G.Coloring (Fin m) // Function.Surjective c} := by
  rfl

/-- The chromatic count of the `L`-vertex path graph `pathGraph L` with `m` palette colors. -/
noncomputable def pathChromaticCount (L m : ℕ) : ℕ :=
  Fintype.card ((pathGraph L).Coloring (Fin m))

theorem pathChromaticCount_def (L m : ℕ) :
    pathChromaticCount L m = Fintype.card ((pathGraph L).Coloring (Fin m)) := by
  rfl

/-- The precise (surjective) chromatic count of `pathGraph L` with `m` palette colors. -/
noncomputable def precisePathChromaticCount (L m : ℕ) : ℕ :=
  Fintype.card {c : (pathGraph L).Coloring (Fin m) // Function.Surjective c}

theorem precisePathChromaticCount_def (L m : ℕ) :
    precisePathChromaticCount L m =
      Fintype.card {c : (pathGraph L).Coloring (Fin m) // Function.Surjective c} := by
  rfl

@[simp, grind =]
theorem surjectiveColoringCount_pathGraph (L m : ℕ) :
    (pathGraph L).surjectiveColoringCount m = precisePathChromaticCount L m := by
  rfl

private def pathGraphZeroColoringEquiv (α : Type*) : (pathGraph 0).Coloring α ≃ Unit where
  toFun _ := ()
  invFun _ := Coloring.ofIsEmpty
  left_inv c := by ext i; exact Fin.elim0 i
  right_inv _ := rfl

/-- The empty path graph `pathGraph 0` has exactly `1` proper `m`-coloring for every `m`. -/
@[simp, grind =]
theorem pathChromaticCount_zero (m : ℕ) : pathChromaticCount 0 m = 1 := by
  rw [pathChromaticCount_def, Fintype.card_congr (pathGraphZeroColoringEquiv (Fin m)),
    Fintype.card_unit]

private def pathGraphOneColoringEquiv (α : Type*) : (pathGraph 1).Coloring α ≃ α where
  toFun c := c 0
  invFun a := Coloring.mk (fun _ ↦ a) fun {u v} hadj ↦ by
    exfalso; fin_cases u; fin_cases v; simp at hadj
  left_inv c := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- The `1`-vertex path graph `pathGraph 1` has `m` proper `m`-colorings. -/
@[simp, grind =]
theorem pathChromaticCount_one (m : ℕ) : pathChromaticCount 1 m = m := by
  rw [pathChromaticCount_def, Fintype.card_congr (pathGraphOneColoringEquiv (Fin m)),
    Fintype.card_fin]

/-- Peeling the last vertex of `pathGraph (L + 2)` identifies its `α`-colorings with pairs of an
`α`-coloring `c` of `pathGraph (L + 1)` and a terminal color distinct from `c (Fin.last L)`. -/
def pathGraphSuccSuccColoringEquiv (L : ℕ) (α : Type*) :
    (pathGraph (L + 2)).Coloring α ≃
      Σ c : (pathGraph (L + 1)).Coloring α, {a : α // a ≠ c (Fin.last L)} where
  toFun c :=
    ⟨Coloring.mk (fun i ↦ c i.castSucc) fun {u v} hadj ↦
        c.valid (by simpa [pathGraph_adj] using hadj),
      ⟨c (Fin.last (L + 1)), fun hEq ↦
        c.valid (pathGraph_adj.2 (Or.inr (by simp))) hEq⟩⟩
  invFun p :=
    Coloring.mk (Fin.lastCases p.2.val (fun i ↦ p.1 i)) fun {u v} hadj ↦ by
      rcases Fin.eq_castSucc_or_eq_last u with ⟨u', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last v with ⟨v', rfl⟩ | rfl
      · simp only [Fin.lastCases_castSucc]
        exact p.1.valid (by simpa [pathGraph_adj] using hadj)
      · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        have hu : u' = Fin.last L := by
          ext; rw [pathGraph_adj, Fin.val_castSucc, Fin.val_last] at hadj
          simp only [Fin.val_last]; have := u'.isLt; omega
        subst hu; exact Ne.symm p.2.property
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have hv : v' = Fin.last L := by
          ext; rw [pathGraph_adj, Fin.val_last, Fin.val_castSucc] at hadj
          simp only [Fin.val_last]; have := v'.isLt; omega
        subst hv; exact p.2.property
      · exfalso; exact (pathGraph (L + 2)).loopless.irrefl _ hadj
  left_inv c := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;> simp [Coloring.mk]
  right_inv p := by
    rcases p with ⟨c, ⟨a, ha⟩⟩
    ext i <;> simp [Coloring.mk]

@[simp, grind =]
theorem pathGraphSuccSuccColoringEquiv_apply_fst_apply (L : ℕ) {α : Type*}
    (c : (pathGraph (L + 2)).Coloring α) (i : Fin (L + 1)) :
    (pathGraphSuccSuccColoringEquiv L α c).1 i = c i.castSucc := by
  rfl

@[simp, grind =]
theorem pathGraphSuccSuccColoringEquiv_apply_snd_coe (L : ℕ) {α : Type*}
    (c : (pathGraph (L + 2)).Coloring α) :
    ((pathGraphSuccSuccColoringEquiv L α c).2 : α) = c (Fin.last (L + 1)) := by
  rfl

@[simp, grind =]
theorem pathGraphSuccSuccColoringEquiv_symm_apply (L : ℕ) {α : Type*}
    (p : Σ c : (pathGraph (L + 1)).Coloring α, {a : α // a ≠ c (Fin.last L)})
    (i : Fin (L + 2)) :
    (pathGraphSuccSuccColoringEquiv L α).symm p i = Fin.lastCases p.2.val (fun j ↦ p.1 j) i := by
  rfl

/-- Step recurrence `P(L + 1, m) = P(L, m) * (m - 1)` for `1 ≤ L`. -/
theorem pathChromaticCount_succ {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    pathChromaticCount (L + 1) m = pathChromaticCount L m * (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  rw [pathChromaticCount_def (n + 1 + 1) m, pathChromaticCount_def (n + 1) m,
    Fintype.card_congr (pathGraphSuccSuccColoringEquiv n (Fin m)), Fintype.card_sigma]
  have hfib : ∀ c : (pathGraph (n + 1)).Coloring (Fin m),
      Fintype.card {a : Fin m // a ≠ c (Fin.last n)} = m - 1 := fun c ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Closed product formula `P(L, m) = m * (m - 1) ^ (L - 1)` for `1 ≤ L`. -/
theorem pathChromaticCount_eq_mul_pow {L : ℕ} (hL : 1 ≤ L) (m : ℕ) :
    pathChromaticCount L m = m * (m - 1) ^ (L - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hL
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [pathChromaticCount_succ hn1 m, ih hn1]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- A nonempty path graph has zero proper `0`-colorings. -/
@[simp, grind =]
theorem pathChromaticCount_zero_right {L : ℕ} (hL : 1 ≤ L) :
    pathChromaticCount L 0 = 0 := by
  rw [pathChromaticCount_eq_mul_pow hL 0, zero_mul]

/-- For `2 ≤ L`, `pathGraph L` has at least one edge and therefore zero proper `1`-colorings. -/
theorem pathChromaticCount_one_right_of_two_le {L : ℕ} (hL : 2 ≤ L) :
    pathChromaticCount L 1 = 0 := by
  rw [pathChromaticCount_eq_mul_pow (by omega : 1 ≤ L) 1, Nat.sub_self, one_mul,
    zero_pow (by omega : L - 1 ≠ 0)]

/-- Restricting the codomain of a proper coloring to its exact image subset `S` of size `k`
bijects the fiber `{c : G.Coloring (Fin m) // univ.image c = S}` with surjective proper
`k`-colorings of `G`. -/
private noncomputable def coloringImageFiberEquiv {V : Type*} (G : SimpleGraph V) [Fintype V]
    {m k : ℕ} (S : Finset (Fin m)) (hS : #S = k) :
    {c : G.Coloring (Fin m) // Finset.univ.image c = S} ≃
      {c₀ : G.Coloring (Fin k) // Function.Surjective c₀} :=
  let eS : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
  { toFun := fun ⟨c, hc⟩ ↦
      ⟨Coloring.mk (fun v ↦ eS.symm ⟨c v, hc ▸ Finset.mem_image_of_mem c (Finset.mem_univ v)⟩)
        fun {u w} hadj hEq ↦ c.valid hadj (congrArg Subtype.val (eS.symm.injective hEq)),
        fun i ↦ by
          have hi : (eS i).val ∈ Finset.univ.image c := by rw [hc]; exact (eS i).property
          obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hi
          exact ⟨v, eS.injective (Subtype.ext (by simpa [Coloring.mk] using hv))⟩⟩
    invFun := fun ⟨c₀, hc₀⟩ ↦
      ⟨Coloring.mk (fun v ↦ (eS (c₀ v)).val) fun {u w} hadj hEq ↦
        c₀.valid hadj (eS.injective (Subtype.ext hEq)), by
          ext y
          simp only [Coloring.mk, RelHom.coeFn_mk, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨by rintro ⟨v, rfl⟩; exact (eS (c₀ v)).property, fun hy ↦ ?_⟩
          obtain ⟨v, hv⟩ := hc₀ (eS.symm ⟨y, hy⟩)
          exact ⟨v, by simp [hv]⟩⟩
    left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext <| RelHom.ext fun v ↦
      congrArg Subtype.val
        (eS.apply_symm_apply ⟨c v, hc ▸ Finset.mem_image_of_mem c (Finset.mem_univ v)⟩)
    right_inv := fun ⟨c₀, _⟩ ↦ Subtype.ext <| RelHom.ext fun v ↦
      eS.symm_apply_apply (c₀ v) }

/-- Palette-subset decomposition of all proper `m`-colorings of a finite simple graph `G`. -/
theorem card_coloring_eq_sum_choose_mul_surjectiveColoringCount {V : Type*} (G : SimpleGraph V)
    [Fintype V] (m : ℕ) :
    Fintype.card (G.Coloring (Fin m)) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * G.surjectiveColoringCount k := by
  classical
  rw [← Finset.card_univ]
  have hmaps : ∀ c ∈ (Finset.univ : Finset (G.Coloring (Fin m))),
      Finset.univ.image c ∈ (Finset.univ : Finset (Fin m)).powerset :=
    fun _ _ ↦ Finset.mem_powerset.2 (Finset.subset_univ _)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      #{c : G.Coloring (Fin m) | Finset.univ.image c = S} = G.surjectiveColoringCount #S := by
    intro S _
    rw [← Fintype.card_subtype, surjectiveColoringCount_def]
    exact Fintype.card_congr (coloringImageFiberEquiv G S rfl)
  rw [Finset.sum_congr rfl hfib, Finset.sum_powerset_apply_card, Finset.card_univ,
    Fintype.card_fin]
  simp

/-- Subset-of-used-colors classification for path colorings:
`P(L, m) = ∑ k ∈ range (m + 1), m.choose k * P#(L, k)`. -/
theorem pathChromaticCount_eq_sum_choose_mul_precisePathChromaticCount (L m : ℕ) :
    pathChromaticCount L m =
      ∑ k ∈ Finset.range (m + 1), m.choose k * precisePathChromaticCount L k :=
  card_coloring_eq_sum_choose_mul_surjectiveColoringCount (pathGraph L) m

/-- On any nonempty finite graph, there are zero surjective `0`-colorings. -/
@[simp, grind =]
theorem surjectiveColoringCount_zero_of_nonempty {V : Type*} (G : SimpleGraph V) [Fintype V]
    [Nonempty V] : G.surjectiveColoringCount 0 = 0 := by
  rw [surjectiveColoringCount_def]
  have : IsEmpty {c : G.Coloring (Fin 0) // Function.Surjective c} :=
    ⟨fun ⟨c, _⟩ ↦ Fin.elim0 (c (Classical.arbitrary V))⟩
  exact Fintype.card_eq_zero

/-- Pigeonhole vanishing: if `Fintype.card V < m`, `G` has zero surjective `m`-colorings. -/
theorem surjectiveColoringCount_eq_zero_of_lt {V : Type*} (G : SimpleGraph V) [Fintype V]
    {m : ℕ} (h : Fintype.card V < m) : G.surjectiveColoringCount m = 0 := by
  rw [surjectiveColoringCount_def]
  have : IsEmpty {c : G.Coloring (Fin m) // Function.Surjective c} :=
    ⟨fun ⟨c, hc⟩ ↦ not_le_of_gt h (by simpa using Fintype.card_le_of_surjective c hc)⟩
  exact Fintype.card_eq_zero

/-- At `(0, 0)`, the unique empty map is vacuously proper and surjective. -/
@[simp, grind =]
theorem precisePathChromaticCount_zero_zero : precisePathChromaticCount 0 0 = 1 := by
  rw [precisePathChromaticCount_def]
  have : Unique {c : (pathGraph 0).Coloring (Fin 0) // Function.Surjective c} :=
    { default := ⟨Coloring.ofIsEmpty, fun x ↦ Fin.elim0 x⟩
      uniq := fun ⟨c, _⟩ ↦ Subtype.ext (by ext i; exact Fin.elim0 i) }
  exact Fintype.card_unique

/-- At `L = 0` and `k + 1 ≥ 1`, no map from `Fin 0` to `Fin (k + 1)` is surjective. -/
@[simp, grind =]
theorem precisePathChromaticCount_zero_succ (k : ℕ) :
    precisePathChromaticCount 0 (k + 1) = 0 :=
  surjectiveColoringCount_eq_zero_of_lt (pathGraph 0) (by simp)

/-- For `1 ≤ L`, `pathGraph L` has zero surjective `0`-colorings. -/
@[simp, grind =]
theorem precisePathChromaticCount_zero_right {L : ℕ} (hL : 1 ≤ L) :
    precisePathChromaticCount L 0 = 0 := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact surjectiveColoringCount_zero_of_nonempty (pathGraph L)

/-- Pigeonhole vanishing: `P#(L, m) = 0` whenever `L < m`. -/
theorem precisePathChromaticCount_eq_zero_of_lt {L m : ℕ} (h : L < m) :
    precisePathChromaticCount L m = 0 :=
  surjectiveColoringCount_eq_zero_of_lt (pathGraph L) (by simpa using h)

/-- At `L = 1`, `P#(1, m)` equals `1` when `m = 1` and `0` otherwise. -/
@[simp, grind =]
theorem precisePathChromaticCount_one_left (m : ℕ) :
    precisePathChromaticCount 1 m = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | m
  · simp
  · simp only [↓reduceIte]
    rw [precisePathChromaticCount_def]
    have : Unique {c : (pathGraph 1).Coloring (Fin 1) // Function.Surjective c} :=
      { default := ⟨(pathGraphOneColoringEquiv (Fin 1)).symm 0, fun x ↦ ⟨0, Subsingleton.elim _ _⟩⟩
        uniq := fun ⟨c, _⟩ ↦ Subtype.ext (RelHom.ext fun i ↦ Subsingleton.elim _ _) }
    exact Fintype.card_unique
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h (by omega),
      precisePathChromaticCount_eq_zero_of_lt (by omega)]

/-- For `2 ≤ L`, a path has at least one edge, so `P#(L, 1) = 0`. -/
theorem precisePathChromaticCount_one_right_of_two_le {L : ℕ} (hL : 2 ≤ L) :
    precisePathChromaticCount L 1 = 0 := by
  have hle : precisePathChromaticCount L 1 ≤ pathChromaticCount L 1 := by
    rw [precisePathChromaticCount_def, pathChromaticCount_def]
    exact Fintype.card_subtype_le _
  rw [pathChromaticCount_one_right_of_two_le hL] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Positive-palette subset decomposition for `1 ≤ L`:
`P(L, m) = ∑ k ∈ Icc 1 m, m.choose k * P#(L, k)`. -/
theorem pathChromaticCount_eq_sum_Icc_choose_mul_precisePathChromaticCount {L : ℕ} (hL : 1 ≤ L)
    (m : ℕ) :
    pathChromaticCount L m =
      ∑ k ∈ Finset.Icc 1 m, m.choose k * precisePathChromaticCount L k := by
  rw [pathChromaticCount_eq_sum_choose_mul_precisePathChromaticCount, Finset.range_eq_Ico]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [precisePathChromaticCount_zero_right hL]
  · have hsplit : Finset.Ico 0 (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), precisePathChromaticCount_zero_right hL, mul_zero,
      zero_add]

/-- Triangular recurrence for `P#(L, m)` (`1 ≤ L`, `1 ≤ m`). -/
theorem precisePathChromaticCount_eq_sub_sum {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    precisePathChromaticCount L m =
      m * (m - 1) ^ (L - 1) -
        ∑ k ∈ Finset.Ico 1 m, m.choose k * precisePathChromaticCount L k := by
  have htot := pathChromaticCount_eq_sum_Icc_choose_mul_precisePathChromaticCount hL m
  rw [pathChromaticCount_eq_mul_pow hL m] at htot
  have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.choose_self, one_mul] at htot
  omega

private lemma mul_pow_sub_one_eq_sum_choose_mul_factorial_stirlingSecond (n : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    m * (m - 1) ^ n =
      ∑ k ∈ Finset.Icc 1 m, m.choose k * (k.factorial * n.stirlingSecond (k - 1)) := by
  have hpow := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial (m - 1) n
  have htrunc :
      ∑ r ∈ Finset.range (n + 1), n.stirlingSecond r * (m - 1).descFactorial r =
        ∑ r ∈ Finset.range m, n.stirlingSecond r * (m - 1).descFactorial r := by
    rcases le_total (n + 1) m with hle | hle
    · refine Finset.sum_subset (Finset.range_mono hle) fun r _ hrn ↦ ?_
      have hnr : n < r := by simp only [Finset.mem_range, not_lt] at hrn; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hnr, zero_mul]
    · symm
      refine Finset.sum_subset (Finset.range_mono hle) fun r _ hrm ↦ ?_
      have hmr : m - 1 < r := by simp only [Finset.mem_range, not_lt] at hrm; omega
      rw [Nat.descFactorial_eq_zero_iff_lt.2 hmr, mul_zero]
  rw [hpow, htrunc, Finset.mul_sum]
  refine Finset.sum_bij (fun r _ ↦ r + 1)
    (fun r hr ↦ by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ Nat.add_right_cancel h)
    (fun k hk ↦ ⟨k - 1, by simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega,
      by simp only [Finset.mem_Icc] at hk; omega⟩)
    fun r _ ↦ ?_
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hdesc : (m' + 1) * m'.descFactorial r = (m' + 1).descFactorial (r + 1) :=
    (Nat.succ_descFactorial_succ m' r).symm
  calc
    (m' + 1) * (n.stirlingSecond r * m'.descFactorial r)
        = n.stirlingSecond r * ((m' + 1) * m'.descFactorial r) := by ring
    _ = n.stirlingSecond r * (m' + 1).descFactorial (r + 1) := by rw [hdesc]
    _ = (m' + 1).choose (r + 1) * ((r + 1).factorial * n.stirlingSecond r) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

/-- Closed Stirling formula for surjective proper path colorings:
for all `1 ≤ L` and `1 ≤ m`, `P#(L, m) = m! * (L - 1).stirlingSecond (m - 1)`. -/
theorem precisePathChromaticCount_eq_factorial_mul_stirlingSecond {L m : ℕ} (hL : 1 ≤ L)
    (hm : 1 ≤ m) :
    precisePathChromaticCount L m = m.factorial * (L - 1).stirlingSecond (m - 1) := by
  refine Nat.strong_induction_on m (fun m ih hm ↦ ?_) hm
  have h1 := pathChromaticCount_eq_sum_Icc_choose_mul_precisePathChromaticCount hL m
  rw [pathChromaticCount_eq_mul_pow hL m] at h1
  have h2 := mul_pow_sub_one_eq_sum_choose_mul_factorial_stirlingSecond (L - 1) hm
  have hEqSum :
      ∑ k ∈ Finset.Icc 1 m, m.choose k * precisePathChromaticCount L k =
        ∑ k ∈ Finset.Icc 1 m, m.choose k * (k.factorial * (L - 1).stirlingSecond (k - 1)) :=
    h1.symm.trans h2
  have hIcc : Finset.Icc 1 m = insert m (Finset.Ico 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Nat.choose_self,
    one_mul, one_mul] at hEqSum
  have hlow :
      ∑ k ∈ Finset.Ico 1 m, m.choose k * precisePathChromaticCount L k =
        ∑ k ∈ Finset.Ico 1 m, m.choose k * (k.factorial * (L - 1).stirlingSecond (k - 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [ih k hk.2 hk.1]
  rw [hlow] at hEqSum
  exact Nat.add_right_cancel hEqSum

end ChromaticAndPrecise

/-! ### Section 2: Palette Permutations, Unlabeled Precise Colorings, and Bell Numbers -/

section UnlabeledAndBell

/-- Scoped left action of palette permutations `Equiv.Perm α` on `G.Coloring α` via
`SimpleGraph.recolorOfEquiv`. -/
scoped instance instMulActionPermColoring {V α : Type*} (G : SimpleGraph V) :
    MulAction (Equiv.Perm α) (G.Coloring α) where
  smul σ c := G.recolorOfEquiv σ c
  one_smul c := by ext v; rfl
  mul_smul σ τ c := by ext v; rfl

/-- Evaluation of a palette-permuted proper coloring `(σ • c) v = σ (c v)`. -/
theorem perm_smul_coloring_apply {V α : Type*} {G : SimpleGraph V} (σ : Equiv.Perm α)
    (c : G.Coloring α) (v : V) : (σ • c) v = σ (c v) := by
  rfl

scoped[SimpleGraph] attribute [simp, grind =] perm_smul_coloring_apply

/-- Scoped left action of palette permutations `Equiv.Perm (Fin m)` on surjective proper
`m`-colorings `{c : G.Coloring (Fin m) // Function.Surjective c}` via
`SimpleGraph.recolorOfEquiv`. -/
scoped instance instMulActionPermSurjectiveColoring {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    MulAction (Equiv.Perm (Fin m)) {c : G.Coloring (Fin m) // Function.Surjective c} where
  smul σ c := ⟨G.recolorOfEquiv σ c.val, σ.surjective.comp c.property⟩
  one_smul c := Subtype.ext (by ext v; rfl)
  mul_smul σ τ c := Subtype.ext (by ext v; rfl)

/-- Underlying proper coloring of a palette-permuted surjective proper `m`-coloring. -/
theorem coe_perm_smul_surjectiveColoring {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (c : {c : G.Coloring (Fin m) // Function.Surjective c}) :
    ((σ • c : {c : G.Coloring (Fin m) // Function.Surjective c}) : G.Coloring (Fin m)) =
      G.recolorOfEquiv σ c.val := by
  rfl

scoped[SimpleGraph] attribute [simp, grind =] coe_perm_smul_surjectiveColoring

/-- Vertex evaluation of a palette-permuted surjective proper `m`-coloring. -/
theorem perm_smul_surjectiveColoring_apply {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (c : {c : G.Coloring (Fin m) // Function.Surjective c}) (v : V) :
    (σ • c).val v = σ (c.val v) := by
  rfl

/-- Freeness of the `Equiv.Perm (Fin m)` action on surjective proper `m`-colorings: if `σ • c = c`,
then `σ = 1`. -/
theorem eq_one_of_perm_smul_surjectiveColoring_eq {V : Type*} {G : SimpleGraph V} {m : ℕ}
    {σ : Equiv.Perm (Fin m)} {c : {c : G.Coloring (Fin m) // Function.Surjective c}}
    (h : σ • c = c) : σ = 1 := by
  refine Equiv.ext fun j ↦ ?_
  obtain ⟨v, hv⟩ := c.property j
  have hv' := congrArg (fun x : {c : G.Coloring (Fin m) // Function.Surjective c} ↦ x.val v) h
  simpa [hv] using hv'

/-- Every surjective proper `m`-coloring has trivial `Equiv.Perm (Fin m)` stabilizer. -/
theorem stabilizer_perm_surjectiveColoring_eq_bot {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (c : {c : G.Coloring (Fin m) // Function.Surjective c}) :
    MulAction.stabilizer (Equiv.Perm (Fin m)) c = ⊥ := by
  ext σ
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  exact ⟨eq_one_of_perm_smul_surjectiveColoring_eq, fun h ↦ by subst h; exact one_smul _ c⟩

/-- Scoped free scalar cancellation instance for `Equiv.Perm (Fin m)` acting on surjective proper
`m`-colorings. -/
scoped instance instIsCancelSMulPermSurjectiveColoring {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    IsCancelSMul (Equiv.Perm (Fin m)) {c : G.Coloring (Fin m) // Function.Surjective c} :=
  isCancelSMul_iff_stabilizer_eq_bot.2 (stabilizer_perm_surjectiveColoring_eq_bot G m)

/-- Unlabeled precise `m`-colorings of `G`: equivalence classes of surjective proper `m`-colorings
modulo palette permutations `Equiv.Perm (Fin m)`. -/
@[expose] def UnlabeledPreciseColoring {V : Type*} (G : SimpleGraph V) (m : ℕ) : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm (Fin m))
    {c : G.Coloring (Fin m) // Function.Surjective c}

/-- Finite type instance on `UnlabeledPreciseColoring G m` when `V` is finite. -/
noncomputable instance instFintypeUnlabeledPreciseColoring {V : Type*} (G : SimpleGraph V)
    [Fintype V] (m : ℕ) : Fintype (UnlabeledPreciseColoring G m) := by
  classical
  exact Quotient.fintype (MulAction.orbitRel (Equiv.Perm (Fin m))
    {c : G.Coloring (Fin m) // Function.Surjective c})

/-- Canonical equivalence `{c : G.Coloring (Fin m) // Surjective c} ≃ UnlabeledPreciseColoring G m ×
Perm (Fin m)` induced by freeness of the palette-permutation action. -/
noncomputable def surjectiveColoringEquivUnlabeledProdPerm {V : Type*} (G : SimpleGraph V)
    (m : ℕ) :
    {c : G.Coloring (Fin m) // Function.Surjective c} ≃
      UnlabeledPreciseColoring G m × Equiv.Perm (Fin m) :=
  MulAction.selfEquivOrbitsQuotientProd (stabilizer_perm_surjectiveColoring_eq_bot G m)

/-- Exact orbit-counting formula:
`m! * |UnlabeledPreciseColoring G m| = surjectiveColoringCount G m`. -/
theorem factorial_mul_card_unlabeledPreciseColoring {V : Type*} (G : SimpleGraph V) [Fintype V]
    (m : ℕ) :
    m.factorial * Fintype.card (UnlabeledPreciseColoring G m) = G.surjectiveColoringCount m := by
  rw [surjectiveColoringCount_def,
    Fintype.card_congr (surjectiveColoringEquivUnlabeledProdPerm G m),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- On any nonempty finite graph, there are zero unlabeled precise `0`-colorings. -/
@[simp]
theorem card_unlabeledPreciseColoring_zero_of_nonempty {V : Type*} (G : SimpleGraph V)
    [Fintype V] [Nonempty V] : Fintype.card (UnlabeledPreciseColoring G 0) = 0 := by
  have h := factorial_mul_card_unlabeledPreciseColoring G 0
  rw [surjectiveColoringCount_zero_of_nonempty, Nat.factorial_zero, one_mul] at h
  exact h

/-- Pigeonhole vanishing for unlabeled precise `m`-colorings when `Fintype.card V < m`. -/
theorem card_unlabeledPreciseColoring_eq_zero_of_lt {V : Type*} (G : SimpleGraph V) [Fintype V]
    {m : ℕ} (hm : Fintype.card V < m) : Fintype.card (UnlabeledPreciseColoring G m) = 0 := by
  have h := factorial_mul_card_unlabeledPreciseColoring G m
  rw [surjectiveColoringCount_eq_zero_of_lt G hm] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.factorial_ne_zero m)

/-- At `(0, 0)`, `pathGraph 0` has a unique unlabeled precise `0`-coloring. -/
@[simp]
theorem card_unlabeledPreciseColoring_pathGraph_zero_zero :
    Fintype.card (UnlabeledPreciseColoring (pathGraph 0) 0) = 1 := by
  have h := factorial_mul_card_unlabeledPreciseColoring (pathGraph 0) 0
  simpa using h

/-- For `1 ≤ L` and `1 ≤ m`, the number of unlabeled precise `m`-colorings of `pathGraph L` equals
the Stirling number of the second kind `(L - 1).stirlingSecond (m - 1)`. -/
theorem card_unlabeledPreciseColoring_pathGraph {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    Fintype.card (UnlabeledPreciseColoring (pathGraph L) m) =
      (L - 1).stirlingSecond (m - 1) := by
  have h := factorial_mul_card_unlabeledPreciseColoring (pathGraph L) m
  rw [surjectiveColoringCount_pathGraph,
    precisePathChromaticCount_eq_factorial_mul_stirlingSecond hL hm] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos m) h

/-- For `1 ≤ L`, summing the unlabeled precise coloring counts of `pathGraph L` across `1 ≤ m ≤ L`
yields the Bell number `(L - 1).bell`. -/
theorem sum_card_unlabeledPreciseColoring_pathGraph_eq_bell {L : ℕ} (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 1 L, Fintype.card (UnlabeledPreciseColoring (pathGraph L) m) =
      (L - 1).bell := by
  have hcongr :
      ∑ m ∈ Finset.Icc 1 L, Fintype.card (UnlabeledPreciseColoring (pathGraph L) m) =
        ∑ m ∈ Finset.Icc 1 L, (L - 1).stirlingSecond (m - 1) :=
    Finset.sum_congr rfl fun m hm ↦
      card_unlabeledPreciseColoring_pathGraph hL (Finset.mem_Icc.1 hm).1
  rw [hcongr, Nat.bell_eq_sum_stirlingSecond]
  refine Finset.sum_bij (fun m _ ↦ m - 1)
    (fun m hm ↦ by simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
    (fun r hr ↦ ⟨r + 1, by simp only [Finset.mem_range] at hr; simp only [Finset.mem_Icc]; omega,
      by omega⟩)
    fun _ _ ↦ rfl

end UnlabeledAndBell

/-! ### Section 3: Prescribed Color-Multiplicity Profiles and Fiberwise Decomposition -/

section ProfileCount

/-- The number of proper `m`-colorings of `pathGraph (∑ j, ν j)` in which each color `j : Fin m`
appears on exactly `ν j` vertices. -/
noncomputable def pathProfileColoringCount (m : ℕ) (ν : Fin m → ℕ) : ℕ :=
  Fintype.card {c : (pathGraph (∑ j, ν j)).Coloring (Fin m) //
    ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j}

theorem pathProfileColoringCount_def (m : ℕ) (ν : Fin m → ℕ) :
    pathProfileColoringCount m ν =
      Fintype.card {c : (pathGraph (∑ j, ν j)).Coloring (Fin m) //
        ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} := by
  rfl

/-- Finset-filter characterization of `pathProfileColoringCount`. -/
theorem card_filter_pathProfileColoring_eq (m : ℕ) (ν : Fin m → ℕ) :
    #{c : (pathGraph (∑ j, ν j)).Coloring (Fin m) |
        ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} =
      pathProfileColoringCount m ν :=
  (Fintype.card_subtype _).symm

/-- Equivalence between proper colorings of `pathGraph L` with fiber-size profile `ν` (when
`∑ j, ν j = L`) and the canonical profile subtype on `pathGraph (∑ j, ν j)`. -/
def pathProfileColoringCastEquiv {L m : ℕ} {ν : Fin m → ℕ} (hν : ∑ j, ν j = L) :
    {c : (pathGraph L).Coloring (Fin m) // ∀ j : Fin m, #{i : Fin L | c i = j} = ν j} ≃
      {c : (pathGraph (∑ j, ν j)).Coloring (Fin m) //
        ∀ j : Fin m, #{i : Fin (∑ j, ν j) | c i = j} = ν j} :=
  by subst hν; exact Equiv.refl _

/-- At `m = 0`, the empty profile on `pathGraph 0` has count `1`. -/
@[simp, grind =]
theorem pathProfileColoringCount_zero (ν : Fin 0 → ℕ) :
    pathProfileColoringCount 0 ν = 1 := by
  have h0 : ∑ j : Fin 0, ν j = 0 := Finset.sum_empty
  rw [pathProfileColoringCount_def]
  have : Unique {c : (pathGraph (∑ j : Fin 0, ν j)).Coloring (Fin 0) //
      ∀ j : Fin 0, #{i : Fin (∑ j : Fin 0, ν j) | c i = j} = ν j} :=
    { default := ⟨Coloring.mk (fun i ↦ Fin.elim0 (i.cast h0))
          fun {u _} _ ↦ Fin.elim0 (u.cast h0), fun j ↦ Fin.elim0 j⟩
      uniq := fun ⟨c, _⟩ ↦ Subtype.ext (RelHom.ext fun i ↦ Fin.elim0 (i.cast h0)) }
  exact Fintype.card_unique

/-- Color-multiplicity profile of a vertex map `c : Fin L → Fin m`. -/
def colorMultiplicityProfile {L m : ℕ} (c : Fin L → Fin m) (j : Fin m) : ℕ :=
  #{i : Fin L | c i = j}

theorem colorMultiplicityProfile_def {L m : ℕ} (c : Fin L → Fin m) :
    colorMultiplicityProfile c = fun j ↦ #{i : Fin L | c i = j} := by
  rfl

@[simp, grind =]
theorem colorMultiplicityProfile_apply {L m : ℕ} (c : Fin L → Fin m) (j : Fin m) :
    colorMultiplicityProfile c j = #{i : Fin L | c i = j} := by
  rfl

/-- The color multiplicities of any map `c : Fin L → Fin m` sum to `L`. -/
theorem sum_colorMultiplicityProfile {L m : ℕ} (c : Fin L → Fin m) :
    ∑ j : Fin m, colorMultiplicityProfile c j = L := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin L)), c i ∈ (Finset.univ : Finset (Fin m)) :=
    fun _ _ ↦ Finset.mem_univ _
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  simpa [colorMultiplicityProfile] using hcard.symm

/-- A map `c : Fin L → Fin m` is surjective iff every color multiplicity is at least `1`. -/
theorem surjective_iff_forall_one_le_colorMultiplicityProfile {L m : ℕ} (c : Fin L → Fin m) :
    Function.Surjective c ↔ ∀ j : Fin m, 1 ≤ colorMultiplicityProfile c j := by
  constructor
  · intro hc j
    obtain ⟨i, hi⟩ := hc j
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  · intro h j
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (h j)
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩

/-- Summing `pathProfileColoringCount m ν` over all profiles `ν` summing to `L` recovers
`pathChromaticCount L m`. -/
theorem sum_piAntidiag_pathProfileColoringCount_eq_pathChromaticCount (L m : ℕ) :
    ∑ ν ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) L, pathProfileColoringCount m ν =
      pathChromaticCount L m := by
  classical
  rw [pathChromaticCount_def, ← Finset.card_univ]
  have hmaps : ∀ c ∈ (Finset.univ : Finset ((pathGraph L).Coloring (Fin m))),
      colorMultiplicityProfile c ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) L :=
    fun c _ ↦ Finset.mem_piAntidiag.2 ⟨sum_colorMultiplicityProfile c,
      fun j _ ↦ Finset.mem_univ j⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hsum : ∑ j : Fin m, ν j = L := (Finset.mem_piAntidiag.1 hν).1
  have hfilt : #{c : (pathGraph L).Coloring (Fin m) | colorMultiplicityProfile c = ν} =
      Fintype.card {c : (pathGraph L).Coloring (Fin m) //
        ∀ j : Fin m, #{i : Fin L | c i = j} = ν j} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ funext_iff)
  rw [hfilt, pathProfileColoringCount_def]
  exact Fintype.card_congr (pathProfileColoringCastEquiv hsum).symm

/-- Summing `pathProfileColoringCount m ν` over all strictly positive profiles `ν` summing to `L`
recovers `precisePathChromaticCount L m`. -/
theorem sum_piAntidiag_pos_pathProfileColoringCount_eq_precisePathChromaticCount (L m : ℕ) :
    ∑ ν ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin m)) L).filter
        (fun ν ↦ ∀ j : Fin m, 1 ≤ ν j),
      pathProfileColoringCount m ν = precisePathChromaticCount L m := by
  classical
  rw [precisePathChromaticCount_def, Fintype.card_subtype]
  set S : Finset ((pathGraph L).Coloring (Fin m)) :=
    Finset.univ.filter (fun c : (pathGraph L).Coloring (Fin m) ↦ Function.Surjective c)
  have hmaps : ∀ c ∈ S, colorMultiplicityProfile c ∈
        (Finset.piAntidiag (Finset.univ : Finset (Fin m)) L).filter
          (fun ν ↦ ∀ j : Fin m, 1 ≤ ν j) := by
    intro c hc
    have hsurj : Function.Surjective c := (Finset.mem_filter.1 hc).2
    refine Finset.mem_filter.2 ⟨Finset.mem_piAntidiag.2 ⟨sum_colorMultiplicityProfile c,
      fun j _ ↦ Finset.mem_univ j⟩,
      (surjective_iff_forall_one_le_colorMultiplicityProfile c).1 hsurj⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  obtain ⟨hνA, hνpos⟩ := Finset.mem_filter.1 hν
  have hsum : ∑ j : Fin m, ν j = L := (Finset.mem_piAntidiag.1 hνA).1
  have hS_eq : S.filter (fun c : (pathGraph L).Coloring (Fin m) ↦ colorMultiplicityProfile c = ν) =
      Finset.univ.filter
        (fun c : (pathGraph L).Coloring (Fin m) ↦ colorMultiplicityProfile c = ν) := by
    ext c
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [surjective_iff_forall_one_le_colorMultiplicityProfile, h]
    exact hνpos
  have hfilt :
      #{c : (pathGraph L).Coloring (Fin m) | colorMultiplicityProfile c = ν} =
        Fintype.card {c : (pathGraph L).Coloring (Fin m) //
          ∀ j : Fin m, #{i : Fin L | c i = j} = ν j} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ funext_iff)
  rw [hS_eq, hfilt, pathProfileColoringCount_def]
  exact Fintype.card_congr (pathProfileColoringCastEquiv hsum).symm

/-- Concrete benchmark evaluations on `pathGraph 4` (`L = 4`, `m = 3`):
`P(4, 3) = 24`, `P#(4, 3) = 18`, `|UnlabeledPreciseColoring (pathGraph 4) 3| = 3`, and total
unlabeled proper coloring count across `1 ≤ m ≤ 4` equal to `B_3 = 5`. -/
theorem pathColoring_benchmark_four_three :
    pathChromaticCount 4 3 = 24 ∧
      precisePathChromaticCount 4 3 = 18 ∧
      Fintype.card (UnlabeledPreciseColoring (pathGraph 4) 3) = 3 ∧
      (∑ m ∈ Finset.Icc 1 4, Fintype.card (UnlabeledPreciseColoring (pathGraph 4) m)) = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pathChromaticCount_eq_mul_pow (by omega)]; decide
  · rw [precisePathChromaticCount_eq_factorial_mul_stirlingSecond (by omega) (by omega)]; decide
  · rw [card_unlabeledPreciseColoring_pathGraph (by omega) (by omega)]; decide
  · rw [sum_card_unlabeledPreciseColoring_pathGraph_eq_bell (by omega),
      Nat.bell_eq_sum_stirlingSecond]; decide

end ProfileCount

end SimpleGraph
