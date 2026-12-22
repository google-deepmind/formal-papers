module

public import PaperLib.Combinatorics.SimpleGraph.VertexCritical

import PaperLib.Combinatorics.SimpleGraph.Brooks

/-!
# Brooks Stability Threshold, Critical Subgraph Equivalences, and Reed's Obstruction Family

Foundations under standard Lean axioms for Brooks stability and local `(Δ + 1)`-vertex colorability
of finite simple graphs (Molloy and Reed, *J. Combin. Theory Ser. B* **109** (2014), 134–195):

1. **The Brooks stability threshold (`SimpleGraph.brooksThresholdK`)**:
   `k_Δ = ⌊√(Δ + 1/4) - 3/2⌋ : ℤ`, its quadratic inequalities
   `(k + 1) * (k + 2) ≤ Δ < (k + 2) * (k + 3)`, greatest-element / `sSup` characterization,
   monotonicity of both `Δ ↦ k_Δ` and `Δ ↦ Δ + 1 - k_Δ`, exact evaluation
   `brooksThresholdK ((k + 1) * (k + 2)) = k`, and small-degree regime characterizations.
2. **Vertex-critical minimum degree and local colorability equivalences**:
   minimum-degree bound `c ≤ H.degree v` (`c ≤ H.minDegree`) and order bound `k ≤ Fintype.card W`
   for vertex-critical graphs, isomorphism invariance of bounded-order induced colorability, and
   equivalence (`List.TFAE`) between `c`-colorability of all induced subgraphs of order `≤ m`,
   absence of `(c + 1)`-vertex-critical induced subgraphs of order `≤ m`, and absence of
   `(c + 1)`-vertex-critical subgraphs of order `≤ m`.
3. **Unconditional Brooks base case
   (`SimpleGraph.colorable_iff_forall_induce_card_le_of_maxDegree_le`)**:
   for `3 ≤ Δ`, `G.maxDegree ≤ Δ`, and `Δ ≤ c`, a finite graph `G` is `c`-colorable if and only if
   every induced subgraph on at most `Δ + 1` vertices is `c`-colorable, together with the `Δ = 2`
   sharpness counterexample `C₅`.
4. **Reed's infinite family of sharpness counterexamples (`SimpleGraph.reedObstructionGraph`)**:
   explicit construction for every `k : ℕ` of a finite graph `G_k` on
   `Fin c ⊕ Fin (k + 2) ⊕ Fin (c - 1)` (`Δ = (k + 1) * (k + 2)`, `c = Δ - k`) satisfying
   `G_k.maxDegree = Δ`, `G_k.IsVertexCritical (c + 1)`, and `c`-colorability of every induced
   subgraph of order `≤ Δ + 1`, refuting the weakened color bound `(Δ : ℤ) - brooksThresholdK Δ ≤ c`
   above every candidate threshold `Δ₀ : ℕ`.

## Main declarations

- **Brooks stability threshold**: `SimpleGraph.brooksThresholdK`,
  `SimpleGraph.brooksThresholdK_def`, `SimpleGraph.neg_one_le_brooksThresholdK`,
  `SimpleGraph.le_brooksThresholdK_iff`, `SimpleGraph.brooksThresholdK_lt_iff`,
  `SimpleGraph.mul_le_of_brooksThresholdK`, `SimpleGraph.lt_mul_of_brooksThresholdK`,
  `SimpleGraph.brooksThresholdK_eq_iff`, `SimpleGraph.isGreatest_brooksThresholdK`,
  `SimpleGraph.brooksThresholdK_set_nonempty`, `SimpleGraph.bddAbove_brooksThresholdK_set`,
  `SimpleGraph.brooksThresholdK_eq_sSup`, `SimpleGraph.brooksThresholdK_mono`,
  `SimpleGraph.brooksThresholdK_succ_le`, `SimpleGraph.brooksColorBound_mono`,
  `SimpleGraph.brooksThresholdK_lt_natCast`, `SimpleGraph.brooksThresholdK_add_one_mul_add_two`.
- **Critical minimum degree and local colorability TFAE**:
  `SimpleGraph.IsVertexCritical.le_degree_of_succ`,
  `SimpleGraph.IsVertexCritical.le_minDegree_of_succ`, `SimpleGraph.IsVertexCritical.le_card`,
  `SimpleGraph.exists_subset_isVertexCritical_of_not_colorable`,
  `SimpleGraph.exists_subset_card_le_isVertexCritical_of_not_colorable`,
  `SimpleGraph.exists_subgraph_natCard_le_isVertexCritical_of_not_colorable`,
  `SimpleGraph.forall_induce_card_le_colorable_iff_not_exists_isVertexCritical`,
  `SimpleGraph.forall_induce_colorable_iff_not_exists_subgraph_isVertexCritical`,
  `SimpleGraph.exists_induce_card_le_isVertexCritical_iff_exists_subgraph`,
  `SimpleGraph.tfae_forall_induce_card_le_colorable`,
  `SimpleGraph.Iso.forall_induce_card_le_colorable_iff`,
  `SimpleGraph.IsVertexCritical.card_le_of_colorable_iff_forall_induce_card_le`.
- **Brooks base case and Reed sharpness family**:
  `SimpleGraph.colorable_iff_forall_induce_card_le_of_maxDegree_le`,
  `SimpleGraph.not_colorable_iff_forall_induce_card_le_cycleGraph_five`,
  `SimpleGraph.reedObstructionGraph`, `SimpleGraph.reedObstructionGraph_def`,
  `SimpleGraph.maxDegree_reedObstructionGraph`, `SimpleGraph.isVertexCritical_reedObstructionGraph`,
  `SimpleGraph.chromaticNumber_reedObstructionGraph`,
  `SimpleGraph.not_colorable_reedObstructionGraph`,
  `SimpleGraph.colorable_induce_reedObstructionGraph_of_card_le`,
  `SimpleGraph.exists_counterexample_sub_brooksThresholdK`,
  `SimpleGraph.not_exists_colorable_iff_of_sub_brooksThresholdK`.

## References

* Stijn Cambie, John Haslegrave, Ross J. Kang, *When removing an independent set is optimal for
  reducing the chromatic number*, arXiv:2203.13833 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. The Brooks Stability Threshold `brooksThresholdK` -/

section Threshold

/-- The **Brooks stability threshold** `k_Δ = ⌊√(Δ + 1/4) - 3/2⌋ : ℤ` of Molloy and Reed (2014),
equal to the greatest integer `k` satisfying `(k + 1) * (k + 2) ≤ Δ`. -/
noncomputable def brooksThresholdK (Δ : ℕ) : ℤ :=
  ⌊Real.sqrt ((Δ : ℝ) + 1 / 4) - 3 / 2⌋

/-- Definitional expansion of `SimpleGraph.brooksThresholdK`. -/
lemma brooksThresholdK_def (Δ : ℕ) :
    brooksThresholdK Δ = ⌊Real.sqrt ((Δ : ℝ) + 1 / 4) - 3 / 2⌋ := rfl

/-- For every `Δ : ℕ`, the Brooks stability threshold satisfies `-1 ≤ brooksThresholdK Δ`. -/
theorem neg_one_le_brooksThresholdK (Δ : ℕ) : -1 ≤ brooksThresholdK Δ := by
  rw [brooksThresholdK_def, Int.le_floor]
  have hΔ : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt ((Δ : ℝ) + 1 / 4) :=
    Real.le_sqrt_of_sq_le (by linarith)
  push_cast
  linarith

/-- Quadratic lower-bound characterization of `SimpleGraph.brooksThresholdK` for `k ≥ -1`. -/
@[grind =]
theorem le_brooksThresholdK_iff {Δ : ℕ} {k : ℤ} (hk : -1 ≤ k) :
    k ≤ brooksThresholdK Δ ↔ (k + 1) * (k + 2) ≤ (Δ : ℤ) := by
  rw [brooksThresholdK_def, Int.le_floor]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) + 3 / 2 := by
    have hkR : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hΔ_nonneg : (0 : ℝ) ≤ (Δ : ℝ) + 1 / 4 := by positivity
  have hid : ((k : ℝ) + 3 / 2) ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) + 1 / 4 := by ring
  constructor
  · intro h
    have hsq : ((k : ℝ) + 3 / 2) ^ 2 ≤ (Δ : ℝ) + 1 / 4 :=
      (Real.le_sqrt hk_nonneg hΔ_nonneg).mp (by linarith)
    have hquad : (((k + 1) * (k + 2) : ℤ) : ℝ) ≤ ((Δ : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hquad
  · intro h
    have hR : (((k + 1) * (k + 2) : ℤ) : ℝ) ≤ ((Δ : ℤ) : ℝ) := by exact_mod_cast h
    have hsq : ((k : ℝ) + 3 / 2) ^ 2 ≤ (Δ : ℝ) + 1 / 4 := by
      push_cast at hR
      linarith
    have h1 : (k : ℝ) + 3 / 2 ≤ Real.sqrt ((Δ : ℝ) + 1 / 4) :=
      (Real.le_sqrt hk_nonneg hΔ_nonneg).mpr hsq
    linarith

/-- Quadratic strict upper-bound characterization of `SimpleGraph.brooksThresholdK` for `k ≥ -1`. -/
@[grind =]
theorem brooksThresholdK_lt_iff {Δ : ℕ} {k : ℤ} (hk : -1 ≤ k) :
    brooksThresholdK Δ < k ↔ (Δ : ℤ) < (k + 1) * (k + 2) := by
  rw [← not_le, le_brooksThresholdK_iff hk, not_le]

/-- Defining quadratic lower bound `(brooksThresholdK Δ + 1) * (brooksThresholdK Δ + 2) ≤ Δ`. -/
theorem mul_le_of_brooksThresholdK (Δ : ℕ) :
    (brooksThresholdK Δ + 1) * (brooksThresholdK Δ + 2) ≤ (Δ : ℤ) :=
  (le_brooksThresholdK_iff (neg_one_le_brooksThresholdK Δ)).mp le_rfl

/-- Defining quadratic upper bound `Δ < (brooksThresholdK Δ + 2) * (brooksThresholdK Δ + 3)`. -/
theorem lt_mul_of_brooksThresholdK (Δ : ℕ) :
    (Δ : ℤ) < (brooksThresholdK Δ + 2) * (brooksThresholdK Δ + 3) := by
  have hk : -1 ≤ brooksThresholdK Δ + 1 := by have := neg_one_le_brooksThresholdK Δ; omega
  have heq : (brooksThresholdK Δ + 1 + 1) * (brooksThresholdK Δ + 1 + 2) =
      (brooksThresholdK Δ + 2) * (brooksThresholdK Δ + 3) := by ring
  exact heq ▸ (brooksThresholdK_lt_iff hk).mp (lt_add_one (brooksThresholdK Δ))

/-- Exact two-sided quadratic characterization of `brooksThresholdK Δ = k` for `k ≥ -1`. -/
theorem brooksThresholdK_eq_iff {Δ : ℕ} {k : ℤ} (hk : -1 ≤ k) :
    brooksThresholdK Δ = k ↔ (k + 1) * (k + 2) ≤ (Δ : ℤ) ∧ (Δ : ℤ) < (k + 2) * (k + 3) := by
  have hk1 : -1 ≤ k + 1 := by omega
  have heq : (k + 1 + 1) * (k + 1 + 2) = (k + 2) * (k + 3) := by ring
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨mul_le_of_brooksThresholdK Δ, lt_mul_of_brooksThresholdK Δ⟩
  · have hle : k ≤ brooksThresholdK Δ := (le_brooksThresholdK_iff hk).mpr hlo
    have hlt : brooksThresholdK Δ < k + 1 := (brooksThresholdK_lt_iff hk1).mpr (heq.symm ▸ hhi)
    omega

/-- `brooksThresholdK Δ` is the greatest integer `k` satisfying `(k + 1) * (k + 2) ≤ Δ`. -/
theorem isGreatest_brooksThresholdK (Δ : ℕ) :
    IsGreatest {k : ℤ | (k + 1) * (k + 2) ≤ (Δ : ℤ)} (brooksThresholdK Δ) := by
  refine ⟨mul_le_of_brooksThresholdK Δ, fun k hk ↦ ?_⟩
  by_cases hk1 : -1 ≤ k
  · exact (le_brooksThresholdK_iff hk1).mpr hk
  · exact (le_of_lt (not_le.mp hk1)).trans (neg_one_le_brooksThresholdK Δ)

/-- The quadratic level set `{k : ℤ | (k + 1) * (k + 2) ≤ Δ}` is nonempty for every `Δ : ℕ`. -/
theorem brooksThresholdK_set_nonempty (Δ : ℕ) :
    {k : ℤ | (k + 1) * (k + 2) ≤ (Δ : ℤ)}.Nonempty :=
  ⟨brooksThresholdK Δ, (isGreatest_brooksThresholdK Δ).1⟩

/-- The quadratic level set `{k : ℤ | (k + 1) * (k + 2) ≤ Δ}` is bounded above in `ℤ`. -/
theorem bddAbove_brooksThresholdK_set (Δ : ℕ) :
    BddAbove {k : ℤ | (k + 1) * (k + 2) ≤ (Δ : ℤ)} := (isGreatest_brooksThresholdK Δ).bddAbove

/-- Supremum characterization `brooksThresholdK Δ = sSup {k : ℤ | (k + 1) * (k + 2) ≤ Δ}`. -/
theorem brooksThresholdK_eq_sSup (Δ : ℕ) :
    brooksThresholdK Δ = sSup {k : ℤ | (k + 1) * (k + 2) ≤ (Δ : ℤ)} :=
  (isGreatest_brooksThresholdK Δ).csSup_eq.symm

/-- `SimpleGraph.brooksThresholdK` is monotone nondecreasing in `Δ`. -/
theorem brooksThresholdK_mono : Monotone brooksThresholdK := fun Δ₁ Δ₂ hle ↦
  (le_brooksThresholdK_iff (neg_one_le_brooksThresholdK Δ₁)).mpr
    ((mul_le_of_brooksThresholdK Δ₁).trans (by exact_mod_cast hle))

/-- Incrementing `Δ` by `1` increases `brooksThresholdK Δ` by at most `1`. -/
theorem brooksThresholdK_succ_le (Δ : ℕ) :
    brooksThresholdK (Δ + 1) ≤ brooksThresholdK Δ + 1 := by
  have hk : -1 ≤ brooksThresholdK Δ := neg_one_le_brooksThresholdK Δ
  have hlt := lt_mul_of_brooksThresholdK Δ
  have hlt' : brooksThresholdK (Δ + 1) < brooksThresholdK Δ + 2 :=
    (brooksThresholdK_lt_iff (by omega)).mpr (by push_cast; nlinarith)
  omega

/-- The Molloy–Reed color threshold `Δ ↦ (Δ : ℤ) + 1 - brooksThresholdK Δ` is monotone
nondecreasing on `ℕ`. -/
theorem brooksColorBound_mono : Monotone (fun Δ : ℕ ↦ (Δ : ℤ) + 1 - brooksThresholdK Δ) :=
  monotone_nat_of_le_succ fun Δ ↦ by have := brooksThresholdK_succ_le Δ; push_cast; omega

/-- For every `Δ : ℕ`, one has `brooksThresholdK Δ < (Δ : ℤ)`. -/
theorem brooksThresholdK_lt_natCast (Δ : ℕ) : brooksThresholdK Δ < (Δ : ℤ) := by
  refine (brooksThresholdK_lt_iff (by omega)).mpr ?_
  have : (0 : ℤ) ≤ (Δ : ℤ) := Nat.cast_nonneg Δ; nlinarith

@[simp] theorem brooksThresholdK_zero : brooksThresholdK 0 = -1 :=
  (brooksThresholdK_eq_iff le_rfl).mpr (by norm_num)

@[simp] theorem brooksThresholdK_one : brooksThresholdK 1 = -1 :=
  (brooksThresholdK_eq_iff le_rfl).mpr (by norm_num)

/-- `brooksThresholdK Δ = -1` holds if and only if `Δ ≤ 1`. -/
theorem brooksThresholdK_eq_neg_one_iff {Δ : ℕ} : brooksThresholdK Δ = -1 ↔ Δ ≤ 1 := by
  rw [brooksThresholdK_eq_iff le_rfl]; omega

@[simp] theorem brooksThresholdK_nonneg_iff {Δ : ℕ} : 0 ≤ brooksThresholdK Δ ↔ 2 ≤ Δ := by
  rw [le_brooksThresholdK_iff (by omega : (-1 : ℤ) ≤ 0)]; omega

/-- `1 ≤ brooksThresholdK Δ` holds if and only if `6 ≤ Δ`. -/
theorem one_le_brooksThresholdK_iff {Δ : ℕ} : 1 ≤ brooksThresholdK Δ ↔ 6 ≤ Δ := by
  rw [le_brooksThresholdK_iff (by omega : (-1 : ℤ) ≤ 1)]; omega

/-- `2 ≤ brooksThresholdK Δ` holds if and only if `12 ≤ Δ`. -/
theorem two_le_brooksThresholdK_iff {Δ : ℕ} : 2 ≤ brooksThresholdK Δ ↔ 12 ≤ Δ := by
  rw [le_brooksThresholdK_iff (by omega : (-1 : ℤ) ≤ 2)]; omega

/-- `brooksThresholdK Δ = 0` holds if and only if `2 ≤ Δ ≤ 5`. -/
theorem brooksThresholdK_eq_zero_iff {Δ : ℕ} : brooksThresholdK Δ = 0 ↔ 2 ≤ Δ ∧ Δ ≤ 5 := by
  rw [brooksThresholdK_eq_iff (by omega : (-1 : ℤ) ≤ 0)]; omega

/-- For `2 ≤ Δ ≤ 5`, the Brooks stability threshold equals `0`. -/
theorem brooksThresholdK_eq_zero_of_le {Δ : ℕ} (hlo : 2 ≤ Δ) (hhi : Δ ≤ 5) :
    brooksThresholdK Δ = 0 := brooksThresholdK_eq_zero_iff.mpr ⟨hlo, hhi⟩

/-- `brooksThresholdK Δ = 1` holds if and only if `6 ≤ Δ ≤ 11`. -/
theorem brooksThresholdK_eq_one_iff {Δ : ℕ} : brooksThresholdK Δ = 1 ↔ 6 ≤ Δ ∧ Δ ≤ 11 := by
  rw [brooksThresholdK_eq_iff (by omega : (-1 : ℤ) ≤ 1)]; omega

/-- For `6 ≤ Δ ≤ 11`, the Brooks stability threshold equals `1`. -/
theorem brooksThresholdK_eq_one_of_le {Δ : ℕ} (hlo : 6 ≤ Δ) (hhi : Δ ≤ 11) :
    brooksThresholdK Δ = 1 := brooksThresholdK_eq_one_iff.mpr ⟨hlo, hhi⟩

/-- Exact evaluation of `SimpleGraph.brooksThresholdK` at pronic numbers `(k + 1) * (k + 2)`. -/
@[simp] theorem brooksThresholdK_add_one_mul_add_two (k : ℕ) :
    brooksThresholdK ((k + 1) * (k + 2)) = (k : ℤ) := by
  refine (brooksThresholdK_eq_iff (by omega : -1 ≤ (k : ℤ))).mpr ⟨by push_cast; rfl, ?_⟩
  push_cast; nlinarith

end Threshold

/-! ### 2. Vertex-Critical Minimum Degree and Local Colorability Equivalences -/

section LocalColorable

variable {V W : Type*}

/-- Every vertex of a finite `(c + 1)`-vertex-critical graph has degree at least `c`. -/
theorem IsVertexCritical.le_degree_of_succ [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {c : ℕ} (hH : H.IsVertexCritical (c + 1)) (v : W) :
    c ≤ H.degree v := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hH
  obtain ⟨C⟩ := hc v
  let used : Finset (Fin c) :=
    (H.neighborFinset v).attach.image fun w ↦
      C ⟨w.val, ((mem_neighborFinset H v w.val).mp w.property).ne'⟩
  have hcard_lt : #used < #(Finset.univ : Finset (Fin c)) := by
    calc #used ≤ #(H.neighborFinset v).attach := Finset.card_image_le
      _ = #(H.neighborFinset v) := Finset.card_attach
      _ = H.degree v := card_neighborFinset_eq_degree H v
      _ < c := hlt
      _ = #(Finset.univ : Finset (Fin c)) := by simp
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  apply hnc
  refine ⟨Coloring.mk (fun x ↦ if hx : x = v then c₀ else C ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · exact absurd (hx.trans hy.symm) hxy.ne
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    exact hc₀ (Finset.mem_image.mpr
      ⟨⟨y, (mem_neighborFinset H v y).mpr (hx ▸ hxy)⟩, Finset.mem_attach _ _, heq.symm⟩)
  · simp only [hx, hy, ↓reduceDIte]
    intro heq
    exact hc₀ (Finset.mem_image.mpr
      ⟨⟨x, (mem_neighborFinset H v x).mpr (hy ▸ hxy.symm)⟩, Finset.mem_attach _ _, heq⟩)
  · simp only [hx, hy, ↓reduceDIte]
    exact C.valid hxy

/-- Every finite `(c + 1)`-vertex-critical graph has minimum degree at least `c`. -/
theorem IsVertexCritical.le_minDegree_of_succ [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {c : ℕ} (hH : H.IsVertexCritical (c + 1)) :
    c ≤ H.minDegree := by
  obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hH
  have : Nonempty W := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty c)
  exact H.le_minDegree_of_forall_le_degree c hH.le_degree_of_succ

/-- Every finite `k`-vertex-critical graph on `W` has at least `k` vertices. -/
theorem IsVertexCritical.le_card [Fintype W] {H : SimpleGraph W} {k : ℕ}
    (hH : H.IsVertexCritical k) : k ≤ Fintype.card W := by
  classical
  cases k with
  | zero => exact Nat.zero_le _
  | succ c =>
    obtain ⟨hnc, _⟩ := isVertexCritical_succ_iff_colorable.mp hH
    obtain ⟨v₀⟩ : Nonempty W := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty c)
    have hdeg : c ≤ H.degree v₀ := hH.le_degree_of_succ v₀
    have hlt : H.degree v₀ < Fintype.card W := H.degree_lt_card_verts v₀
    omega

private def isoInduceErase {G : SimpleGraph V} [DecidableEq V]
    (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).induce ({v}ᶜ : Set (S : Set V)) ≃g
      G.induce ((S.erase v.val : Finset V) : Set V) where
  toFun x := ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Subtype.ext h), x.val.property⟩⟩
  invFun y := ⟨⟨y.val, Finset.mem_of_mem_erase y.property⟩, fun h ↦
    (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- If a finite induced subgraph `G.induce S` is not `c`-colorable, then `S` contains a subset
`S' ⊆ S` whose induced subgraph `G.induce S'` is `(c + 1)`-vertex-critical. -/
theorem exists_subset_isVertexCritical_of_not_colorable {G : SimpleGraph V} {S : Finset V}
    {c : ℕ} (hnc : ¬ (G.induce (S : Set V)).Colorable c) :
    ∃ S' : Finset V, S' ⊆ S ∧ (G.induce (S' : Set V)).IsVertexCritical (c + 1) := by
  classical
  have hex : ∃ n : ℕ, ∃ T : Finset V, T ⊆ S ∧ #T = n ∧
      ¬ (G.induce (T : Set V)).Colorable c :=
    ⟨#S, S, Finset.Subset.rfl, rfl, hnc⟩
  obtain ⟨S', hS'sub, hS'card, hS'nc⟩ := Nat.find_spec hex
  refine ⟨S', hS'sub, isVertexCritical_succ_iff_colorable.mpr ⟨hS'nc, fun v ↦ ?_⟩⟩
  rw [colorable_congr (isoInduceErase S' v)]
  by_contra hnc_erase
  have hlt : #(S'.erase v.val) < Nat.find hex := by
    rw [Finset.card_erase_of_mem v.property, hS'card]
    have := Finset.card_pos.mpr ⟨v.val, v.property⟩
    omega
  exact Nat.find_min hex hlt
    ⟨S'.erase v.val, (Finset.erase_subset v.val S').trans hS'sub, rfl, hnc_erase⟩

/-- Bounded-order witness extraction: if `#S ≤ m` and `G.induce S` is not `c`-colorable, then
there exists `S' ⊆ S` with `#S' ≤ m` such that `G.induce S'` is `(c + 1)`-vertex-critical. -/
theorem exists_subset_card_le_isVertexCritical_of_not_colorable {G : SimpleGraph V}
    {S : Finset V} {c m : ℕ} (hcard : #S ≤ m) (hnc : ¬ (G.induce (S : Set V)).Colorable c) :
    ∃ S' : Finset V, S' ⊆ S ∧ #S' ≤ m ∧ (G.induce (S' : Set V)).IsVertexCritical (c + 1) := by
  obtain ⟨S', hsub, hcrit⟩ := exists_subset_isVertexCritical_of_not_colorable hnc
  exact ⟨S', hsub, (Finset.card_le_card hsub).trans hcard, hcrit⟩

/-- Subgraph witness extraction: if `#S ≤ m` and `G.induce S` is not `c`-colorable, then `G`
contains a `(c + 1)`-vertex-critical subgraph `H : G.Subgraph` with `Nat.card H.verts ≤ m`. -/
theorem exists_subgraph_natCard_le_isVertexCritical_of_not_colorable {G : SimpleGraph V}
    {S : Finset V} {c m : ℕ} (hcard : #S ≤ m) (hnc : ¬ (G.induce (S : Set V)).Colorable c) :
    ∃ H : G.Subgraph, Nat.card H.verts ≤ m ∧ H.coe.IsVertexCritical (c + 1) := by
  obtain ⟨S', _, hS'le, hcrit⟩ :=
    exists_subset_card_le_isVertexCritical_of_not_colorable hcard hnc
  refine ⟨(⊤ : G.Subgraph).induce (S' : Set V), ?_, ?_⟩
  · simpa [Subgraph.induce_verts] using hS'le
  · rwa [← G.induce_eq_coe_induce_top (S' : Set V)]

/-- Every induced subgraph of `G` on at most `m` vertices is `c`-colorable if and only if `G`
contains no `(c + 1)`-vertex-critical induced subgraph on at most `m` vertices. -/
theorem forall_induce_card_le_colorable_iff_not_exists_isVertexCritical {G : SimpleGraph V}
    {c m : ℕ} :
    (∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c) ↔
      ¬ ∃ S : Finset V, #S ≤ m ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1) := by
  constructor
  · rintro hall ⟨S, hS, hcrit⟩
    exact (isVertexCritical_succ_iff_colorable.mp hcrit).1 (hall S hS)
  · intro hno S hS
    by_contra hnc
    obtain ⟨S', _, hS'le, hcrit⟩ :=
      exists_subset_card_le_isVertexCritical_of_not_colorable hS hnc
    exact hno ⟨S', hS'le, hcrit⟩

/-- On a finite vertex type `V`, `G` contains a `(c + 1)`-vertex-critical induced subgraph of
order at most `m` if and only if `G` contains a `(c + 1)`-vertex-critical subgraph `H : G.Subgraph`
with `Nat.card H.verts ≤ m`. -/
theorem exists_induce_card_le_isVertexCritical_iff_exists_subgraph [Finite V]
    {G : SimpleGraph V} {c m : ℕ} :
    (∃ S : Finset V, #S ≤ m ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1)) ↔
      ∃ H : G.Subgraph, Nat.card H.verts ≤ m ∧ H.coe.IsVertexCritical (c + 1) := by
  have := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨S, hS, hcrit⟩
    refine ⟨(⊤ : G.Subgraph).induce (S : Set V), ?_, ?_⟩
    · simpa [Subgraph.induce_verts] using hS
    · rwa [← G.induce_eq_coe_induce_top (S : Set V)]
  · rintro ⟨H, hcard, hcrit⟩
    let S : Finset V := H.verts.toFinset
    have hScard : #S ≤ m := by
      have heq : #S = Nat.card H.verts := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]
      exact heq ▸ hcard
    have hnc : ¬ (G.induce (S : Set V)).Colorable c := fun hcol ↦ by
      let f : H.coe →g G.induce (S : Set V) :=
        { toFun := fun x ↦ ⟨x.val, Set.mem_toFinset.mpr x.property⟩
          map_rel' := fun hadj ↦ H.coe_adj_sub _ _ hadj }
      exact (isVertexCritical_succ_iff_colorable.mp hcrit).1 (hcol.of_hom f)
    obtain ⟨S', _, hS'le, hS'crit⟩ :=
      exists_subset_card_le_isVertexCritical_of_not_colorable hScard hnc
    exact ⟨S', hS'le, hS'crit⟩

/-- On a finite vertex type `V`, every induced subgraph of `G` on at most `m` vertices is
`c`-colorable if and only if `G` has no `(c + 1)`-vertex-critical subgraph of order at most `m`. -/
theorem forall_induce_colorable_iff_not_exists_subgraph_isVertexCritical [Finite V]
    {G : SimpleGraph V} {c m : ℕ} :
    (∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c) ↔
      ¬ ∃ H : G.Subgraph, Nat.card H.verts ≤ m ∧ H.coe.IsVertexCritical (c + 1) :=
  forall_induce_card_le_colorable_iff_not_exists_isVertexCritical.trans
    (not_congr exists_induce_card_le_isVertexCritical_iff_exists_subgraph)

/-- Three-way equivalence (`List.TFAE`) between local `c`-colorability on sets of size `≤ m`,
absence of `(c + 1)`-vertex-critical induced subgraphs of order `≤ m`, and absence of
`(c + 1)`-vertex-critical subgraphs of order `≤ m`. -/
theorem tfae_forall_induce_card_le_colorable [Finite V] (G : SimpleGraph V) (c m : ℕ) :
    List.TFAE
      [∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c,
       ¬ ∃ S : Finset V, #S ≤ m ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1),
       ¬ ∃ H : G.Subgraph, Nat.card H.verts ≤ m ∧ H.coe.IsVertexCritical (c + 1)] := by
  tfae_have 1 ↔ 2 := forall_induce_card_le_colorable_iff_not_exists_isVertexCritical
  tfae_have 2 ↔ 3 := not_congr exists_induce_card_le_isVertexCritical_iff_exists_subgraph
  tfae_finish

private lemma forall_induce_card_le_colorable_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {c m : ℕ}
    (hH : ∀ T : Finset W, #T ≤ m → (H.induce (T : Set W)).Colorable c) :
    ∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c := fun S hS ↦ by
  let T : Finset W := S.map φ.toEquiv.toEmbedding
  let ψ : G.induce (S : Set V) ≃g H.induce (T : Set W) :=
    { toFun := fun x ↦ ⟨φ x.val, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)⟩
      invFun := fun y ↦ ⟨φ.symm y.val, by
        obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.property)
        have hy : φ.symm y.val = v := by
          simpa [Equiv.toEmbedding_apply] using congrArg φ.symm heq.symm
        exact hy ▸ hv⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val)
      map_rel_iff' := φ.map_rel_iff' }
  exact (colorable_congr ψ).mpr (hH T (by simpa [T] using hS))

/-- Graph isomorphisms preserve local `c`-colorability on induced subgraphs of order at most `m`. -/
theorem Iso.forall_induce_card_le_colorable_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {c m : ℕ} :
    (∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c) ↔
      (∀ T : Finset W, #T ≤ m → (H.induce (T : Set W)).Colorable c) :=
  ⟨forall_induce_card_le_colorable_of_iso φ.symm, forall_induce_card_le_colorable_of_iso φ⟩

private lemma colorable_induce_of_card_lt_card [Fintype V] {G : SimpleGraph V} {c : ℕ}
    (hc : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable c) {S : Finset V}
    (hlt : #S < Fintype.card V) : (G.induce (S : Set V)).Colorable c := by
  classical
  have hne : S ≠ Finset.univ := fun heq ↦ by rw [heq, Finset.card_univ] at hlt; omega
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
  exact (hc v).of_hom { toFun := fun x ↦ ⟨x.val, fun hxv ↦ hv (hxv ▸ x.property)⟩, map_rel' := id }

/-- If a finite `(c + 1)`-vertex-critical graph `G` satisfies the local `m`-vertex `c`-colorability
equivalence, then `Fintype.card V ≤ m`. -/
theorem IsVertexCritical.card_le_of_colorable_iff_forall_induce_card_le [Fintype V]
    {G : SimpleGraph V} {c m : ℕ} (hcrit : G.IsVertexCritical (c + 1))
    (hequiv : G.Colorable c ↔ ∀ S : Finset V, #S ≤ m → (G.induce (S : Set V)).Colorable c) :
    Fintype.card V ≤ m := by
  by_contra hgt; push Not at hgt
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hcrit
  exact hnc (hequiv.mpr fun S hS ↦ colorable_induce_of_card_lt_card hc (hS.trans_lt hgt))

end LocalColorable

/-! ### 3. Unconditional Brooks Stability Base Case (`c ≥ Δ ≥ 3`) -/

section BrooksBase

variable {V : Type*}

/-- **Unconditional Brooks stability base case**: for `3 ≤ Δ` and `Δ ≤ c`, a finite simple graph
`G` of maximum degree at most `Δ` is `c`-colorable if and only if every induced subgraph of `G` on
at most `Δ + 1` vertices is `c`-colorable. -/
theorem colorable_iff_forall_induce_card_le_of_maxDegree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ c : ℕ} (hΔ : 3 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) (hc : Δ ≤ c) :
    G.Colorable c ↔ ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c := by
  refine ⟨fun hcol S _ ↦ hcol.of_hom (Embedding.induce (S : Set V)).toHom, fun hloc ↦ ?_⟩
  by_cases hEq : c = Δ
  · subst hEq
    refine colorable_of_maxDegree_le_of_cliqueFree hΔ hdeg fun S hS ↦
      ((hloc S hS.card_eq.le).cliqueFree (Nat.lt_succ_self c)) Finset.univ
        ⟨fun a _ b _ hab ↦ hS.isClique a.property b.property
            (Subtype.val_injective.ne hab), by simp [hS.card_eq]⟩
  · have hc_succ : G.maxDegree + 1 ≤ c := by omega
    have hch : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
      G.chromaticNumber_le_degeneracy_add_one.trans
        (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)
    exact (chromaticNumber_le_iff_colorable.mp hch).mono hc_succ

/-- Sharpness of `3 ≤ Δ` in `SimpleGraph.colorable_iff_forall_induce_card_le_of_maxDegree_le`:
at `Δ = 2` and `c = 2`, `cycleGraph 5` has maximum degree `2` and every induced subgraph on at
most `3` vertices is `2`-colorable, yet `cycleGraph 5` is not `2`-colorable. -/
theorem not_colorable_iff_forall_induce_card_le_cycleGraph_five :
    (cycleGraph 5).maxDegree ≤ 2 ∧
      (∀ S : Finset (Fin 5), #S ≤ 2 + 1 → ((cycleGraph 5).induce (S : Set (Fin 5))).Colorable 2) ∧
      ¬ (cycleGraph 5).Colorable 2 := by
  obtain ⟨_, hc⟩ := isVertexCritical_succ_iff_colorable.mp isVertexCritical_cycleGraph_five
  refine ⟨maxDegree_le_of_forall_degree_le _ 2 fun v ↦
      (cycleGraph_degree_three_le (n := 2) (v := v)).le,
    fun S hS ↦ colorable_induce_of_card_lt_card hc (by rw [Fintype.card_fin]; omega),
    not_colorable_cycleGraph_five_two⟩

end BrooksBase

/-! ### 4. Reed's Infinite Family of Sharpness Counterexamples -/

section ReedObstruction

/-- **Reed's obstruction graph** `G_k` at maximum degree `Δ = (k + 1) * (k + 2)` and color count
`c = Δ - k = (k + 1) * (k + 2) - k`: vertex set `A ⊕ W ⊕ B` consisting of a `c`-clique
`A = Fin c` partitioned into `k + 2` residue fibers modulo `k + 2`, an independent set
`W = Fin (k + 2)` with `w` joined to `{a ∈ A | a.val % (k + 2) = w.val}`, and a `(c - 1)`-clique
`B = Fin (c - 1)` completely joined to `W` and anti-complete to `A`. -/
def reedObstructionGraph (k : ℕ) :
    SimpleGraph (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) where
  Adj x y :=
    match x, y with
    | .inl a₁, .inl a₂ => a₁ ≠ a₂
    | .inl a, .inr (.inl w) => a.val % (k + 2) = w.val
    | .inr (.inl w), .inl a => a.val % (k + 2) = w.val
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | .inr (.inr b₁), .inr (.inr b₂) => b₁ ≠ b₂
    | _, _ => False
  symm := ⟨by rintro (a₁ | (w₁ | b₁)) (a₂ | (w₂ | b₂)) h <;> simp_all [ne_comm]⟩
  loopless := ⟨by rintro (a | (w | b)) h <;> simp_all⟩

/-- Computable `DecidableRel` instance for `SimpleGraph.reedObstructionGraph`. -/
instance instDecidableRelReedObstructionGraph (k : ℕ) :
    DecidableRel (reedObstructionGraph k).Adj
  | .inl a₁, .inl a₂ => inferInstanceAs (Decidable (a₁ ≠ a₂))
  | .inl a, .inr (.inl w) => inferInstanceAs (Decidable (a.val % (k + 2) = w.val))
  | .inr (.inl w), .inl a => inferInstanceAs (Decidable (a.val % (k + 2) = w.val))
  | .inr (.inl _), .inr (.inr _) => isTrue trivial
  | .inr (.inr _), .inr (.inl _) => isTrue trivial
  | .inr (.inr b₁), .inr (.inr b₂) => inferInstanceAs (Decidable (b₁ ≠ b₂))
  | .inl _, .inr (.inr _) => isFalse id
  | .inr (.inr _), .inl _ => isFalse id
  | .inr (.inl _), .inr (.inl _) => isFalse id

/-- Definitional expansion of `SimpleGraph.reedObstructionGraph`. -/
lemma reedObstructionGraph_def (k : ℕ) (x y :
    Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1)) :
    (reedObstructionGraph k).Adj x y =
      match x, y with
      | .inl a₁, .inl a₂ => a₁ ≠ a₂
      | .inl a, .inr (.inl w) => a.val % (k + 2) = w.val
      | .inr (.inl w), .inl a => a.val % (k + 2) = w.val
      | .inr (.inl _), .inr (.inr _) => True
      | .inr (.inr _), .inr (.inl _) => True
      | .inr (.inr b₁), .inr (.inr b₂) => b₁ ≠ b₂
      | _, _ => False := rfl

@[simp, grind =] theorem reedObstructionGraph_adj_inl_inl {k : ℕ}
    {a₁ a₂ : Fin ((k + 1) * (k + 2) - k)} :
    (reedObstructionGraph k).Adj (.inl a₁) (.inl a₂) ↔ a₁ ≠ a₂ := Iff.rfl

@[simp, grind =] theorem reedObstructionGraph_adj_inl_inr_inl {k : ℕ}
    {a : Fin ((k + 1) * (k + 2) - k)} {w : Fin (k + 2)} :
    (reedObstructionGraph k).Adj (.inl a) (.inr (.inl w)) ↔ a.val % (k + 2) = w.val := Iff.rfl

@[simp, grind =] theorem reedObstructionGraph_adj_inr_inl_inl {k : ℕ} {w : Fin (k + 2)}
    {a : Fin ((k + 1) * (k + 2) - k)} :
    (reedObstructionGraph k).Adj (.inr (.inl w)) (.inl a) ↔ a.val % (k + 2) = w.val := Iff.rfl

@[simp] theorem not_reedObstructionGraph_adj_inl_inr_inr (k : ℕ)
    (a : Fin ((k + 1) * (k + 2) - k)) (b : Fin ((k + 1) * (k + 2) - k - 1)) :
    ¬ (reedObstructionGraph k).Adj (.inl a) (.inr (.inr b)) := id

@[simp] theorem not_reedObstructionGraph_adj_inr_inr_inl (k : ℕ)
    (b : Fin ((k + 1) * (k + 2) - k - 1)) (a : Fin ((k + 1) * (k + 2) - k)) :
    ¬ (reedObstructionGraph k).Adj (.inr (.inr b)) (.inl a) := id

@[simp] theorem not_reedObstructionGraph_adj_inr_inl_inr_inl (k : ℕ) (w₁ w₂ : Fin (k + 2)) :
    ¬ (reedObstructionGraph k).Adj (.inr (.inl w₁)) (.inr (.inl w₂)) := id

@[simp] theorem reedObstructionGraph_adj_inr_inl_inr_inr (k : ℕ) (w : Fin (k + 2))
    (b : Fin ((k + 1) * (k + 2) - k - 1)) :
    (reedObstructionGraph k).Adj (.inr (.inl w)) (.inr (.inr b)) := trivial

@[simp] theorem reedObstructionGraph_adj_inr_inr_inr_inl (k : ℕ)
    (b : Fin ((k + 1) * (k + 2) - k - 1)) (w : Fin (k + 2)) :
    (reedObstructionGraph k).Adj (.inr (.inr b)) (.inr (.inl w)) := trivial

@[simp, grind =] theorem reedObstructionGraph_adj_inr_inr_inr_inr {k : ℕ}
    {b₁ b₂ : Fin ((k + 1) * (k + 2) - k - 1)} :
    (reedObstructionGraph k).Adj (.inr (.inr b₁)) (.inr (.inr b₂)) ↔ b₁ ≠ b₂ := Iff.rfl

private lemma reed_c_eq (k : ℕ) : (k + 1) * (k + 2) - k = k * (k + 2) + 2 := by
  have : (k + 1) * (k + 2) = k * (k + 2) + 2 + k := by ring
  omega

private lemma degree_reedObstructionGraph_inl (k : ℕ) (a : Fin ((k + 1) * (k + 2) - k)) :
    (reedObstructionGraph k).degree (.inl a) = (k + 1) * (k + 2) - k := by
  let w₀ : Fin (k + 2) := ⟨a.val % (k + 2), Nat.mod_lt _ (by omega)⟩
  let S : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) :=
    insert (.inr (.inl w₀)) ((Finset.univ.erase a).map ⟨Sum.inl, Sum.inl_injective⟩)
  have heq : (reedObstructionGraph k).neighborFinset (.inl a) = S := by
    ext (a' | (w | b))
    · simp [S, ne_comm]
    · simp [S, w₀, Fin.ext_iff, eq_comm]
    · simp [S]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    Fintype.card_fin]
  have := reed_c_eq k
  omega

private lemma degree_reedObstructionGraph_inr_inr (k : ℕ)
    (b : Fin ((k + 1) * (k + 2) - k - 1)) :
    (reedObstructionGraph k).degree (.inr (.inr b)) = (k + 1) * (k + 2) := by
  let SW : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) :=
    Finset.univ.map ⟨fun w ↦ Sum.inr (Sum.inl w),
      Sum.inr_injective.comp Sum.inl_injective⟩
  let SB : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) :=
    (Finset.univ.erase b).map ⟨fun b' ↦ Sum.inr (Sum.inr b'),
      Sum.inr_injective.comp Sum.inr_injective⟩
  have hdisj : Disjoint SW SB := by
    rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b', _, hEq⟩ := Finset.mem_map.mp h₂
    cases hEq
  have heq : (reedObstructionGraph k).neighborFinset (.inr (.inr b)) = SW ∪ SB := by
    ext (a | (w | b')) <;> simp [SW, SB, ne_comm]
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  have := reed_c_eq k
  omega

private lemma degree_reedObstructionGraph_inr_inl_le (k : ℕ) (w : Fin (k + 2)) :
    (reedObstructionGraph k).degree (.inr (.inl w)) ≤ (k + 1) * (k + 2) := by
  let F : Finset (Fin ((k + 1) * (k + 2) - k)) :=
    Finset.univ.filter fun a ↦ a.val % (k + 2) = w.val
  have hF_le : #F ≤ k + 1 := by
    have hlt_mul : ∀ a : Fin ((k + 1) * (k + 2) - k), a.val < (k + 1) * (k + 2) := fun a ↦ by
      have := a.isLt
      have := reed_c_eq k
      omega
    have hinj : Set.InjOn (fun a : Fin ((k + 1) * (k + 2) - k) ↦
        (⟨a.val / (k + 2), Nat.div_lt_of_lt_mul (by have := hlt_mul a; nlinarith)⟩ :
          Fin (k + 1))) F := by
      intro a₁ ha₁ a₂ ha₂ hq
      have hmod₁ : a₁.val % (k + 2) = w.val := (Finset.mem_filter.mp ha₁).2
      have hmod₂ : a₂.val % (k + 2) = w.val := (Finset.mem_filter.mp ha₂).2
      have hdiv : a₁.val / (k + 2) = a₂.val / (k + 2) := by simpa using congrArg Fin.val hq
      refine Fin.ext ?_
      rw [← Nat.div_add_mod a₁.val (k + 2), ← Nat.div_add_mod a₂.val (k + 2),
        hdiv, hmod₁, hmod₂]
    calc #F ≤ #(Finset.univ : Finset (Fin (k + 1))) :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = k + 1 := by simp
  let SA : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) :=
    F.map ⟨Sum.inl, Sum.inl_injective⟩
  let SB : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1)) :=
    Finset.univ.map ⟨fun b ↦ Sum.inr (Sum.inr b),
      Sum.inr_injective.comp Sum.inr_injective⟩
  have heq : (reedObstructionGraph k).neighborFinset (.inr (.inl w)) = SA ∪ SB := by
    ext (a | (w' | b)) <;> simp [SA, SB, F]
  calc (reedObstructionGraph k).degree (.inr (.inl w))
      = #(SA ∪ SB) := by rw [← card_neighborFinset_eq_degree, heq]
    _ ≤ #SA + #SB := Finset.card_union_le SA SB
    _ = #F + ((k + 1) * (k + 2) - k - 1) := by simp [SA, SB]
    _ ≤ (k + 1) * (k + 2) := by
        have := reed_c_eq k
        omega

/-- Every Reed obstruction graph `reedObstructionGraph k` has maximum degree `(k + 1) * (k + 2)`. -/
@[simp]
theorem maxDegree_reedObstructionGraph (k : ℕ) :
    (reedObstructionGraph k).maxDegree = (k + 1) * (k + 2) := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ ?_) ?_
  · rintro (a | (w | b))
    · rw [degree_reedObstructionGraph_inl]
      omega
    · exact degree_reedObstructionGraph_inr_inl_le k w
    · rw [degree_reedObstructionGraph_inr_inr]
  · have hb : 0 < (k + 1) * (k + 2) - k - 1 := by
      have := reed_c_eq k
      omega
    exact le_trans (by rw [degree_reedObstructionGraph_inr_inr])
      ((reedObstructionGraph k).degree_le_maxDegree (.inr (.inr ⟨0, hb⟩)))

/-- `reedObstructionGraph k` is not `((k + 1) * (k + 2) - k)`-colorable. -/
theorem not_colorable_reedObstructionGraph (k : ℕ) :
    ¬ (reedObstructionGraph k).Colorable ((k + 1) * (k + 2) - k) := by
  classical
  rintro ⟨C⟩
  have hc2 : 2 ≤ (k + 1) * (k + 2) - k := by
    have := reed_c_eq k
    omega
  let w₀ : Fin (k + 2) := ⟨0, by omega⟩
  let γ : Fin ((k + 1) * (k + 2) - k) := C (.inr (.inl w₀))
  by_cases hmono : ∀ w : Fin (k + 2), C (.inr (.inl w)) = γ
  · let f : Fin ((k + 1) * (k + 2) - k) → Fin ((k + 1) * (k + 2) - k) := fun a ↦ C (.inl a)
    have hf_inj : Function.Injective f := fun a₁ a₂ heq ↦
      by_contra fun hne ↦ C.valid (reedObstructionGraph_adj_inl_inl.mpr hne) heq
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase γ := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      let w_a : Fin (k + 2) := ⟨a.val % (k + 2), Nat.mod_lt _ (by omega)⟩
      have hadj : (reedObstructionGraph k).Adj (.inl a) (.inr (.inl w_a)) := rfl
      have hne : f a ≠ γ := hmono w_a ▸ C.valid hadj
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem (Finset.mem_univ γ),
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  · push Not at hmono
    obtain ⟨w₁, hw₁⟩ := hmono
    let γ₁ : Fin ((k + 1) * (k + 2) - k) := C (.inr (.inl w₁))
    let g : Fin ((k + 1) * (k + 2) - k - 1) → Fin ((k + 1) * (k + 2) - k) :=
      fun b ↦ C (.inr (.inr b))
    have hg_inj : Function.Injective g := fun b₁ b₂ heq ↦
      by_contra fun hne ↦ C.valid (reedObstructionGraph_adj_inr_inr_inr_inr.mpr hne) heq
    have hsub : Finset.univ.image g ⊆ (Finset.univ.erase γ).erase γ₁ := by
      intro x hx
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      have hne₀ : g b ≠ γ :=
        (C.valid (reedObstructionGraph_adj_inr_inl_inr_inr k w₀ b)).symm
      have hne₁ : g b ≠ γ₁ :=
        (C.valid (reedObstructionGraph_adj_inr_inl_inr_inr k w₁ b)).symm
      exact Finset.mem_erase.mpr ⟨hne₁, Finset.mem_erase.mpr ⟨hne₀, Finset.mem_univ _⟩⟩
    have hmem₁ : γ₁ ∈ Finset.univ.erase γ :=
      Finset.mem_erase.mpr ⟨hw₁, Finset.mem_univ _⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_erase_of_mem hmem₁,
      Finset.card_erase_of_mem (Finset.mem_univ γ), Finset.card_univ, Fintype.card_fin,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega

private def reedSkipFin {c : ℕ} (a₀ a : Fin c) : Fin c :=
  ⟨if a.val < a₀.val then a.val + 1 else a.val, by
    have := a.isLt; have := a₀.isLt; split_ifs <;> omega⟩

private lemma reedSkipFin_ne_zero {c : ℕ} (hc : 0 < c) {a₀ a : Fin c} (hne : a ≠ a₀) :
    reedSkipFin a₀ a ≠ ⟨0, hc⟩ := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [reedSkipFin] at hv
  have hval : a.val ≠ a₀.val := Fin.val_ne_of_ne hne
  split_ifs at hv; omega

private lemma reedSkipFin_ne {c : ℕ} {a₀ a₁ a₂ : Fin c}
    (h₁ : a₁ ≠ a₀) (h₂ : a₂ ≠ a₀) (h₁₂ : a₁ ≠ a₂) :
    reedSkipFin a₀ a₁ ≠ reedSkipFin a₀ a₂ := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [reedSkipFin] at hv
  have hv₁ := Fin.val_ne_of_ne h₁; have hv₂ := Fin.val_ne_of_ne h₂
  have hv₁₂ := Fin.val_ne_of_ne h₁₂
  split_ifs at hv <;> omega

private def reedColorAvoidAW (k : ℕ) (a₀ : Fin ((k + 1) * (k + 2) - k)) :
    Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1) →
      Fin ((k + 1) * (k + 2) - k) :=
  let hc2 : 2 ≤ (k + 1) * (k + 2) - k := by have := reed_c_eq k; omega
  fun u ↦ match u with
    | .inl a => if a = a₀ then ⟨0, by omega⟩ else reedSkipFin a₀ a
    | .inr (.inl _) => ⟨0, by omega⟩
    | .inr (.inr b) => ⟨b.val + 1, by have := b.isLt; omega⟩

private lemma reedColorAvoidAW_valid (k : ℕ) (a₀ : Fin ((k + 1) * (k + 2) - k))
    {u v : Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1)}
    (hadj : (reedObstructionGraph k).Adj u v)
    (hnot1 : ¬ (u = .inl a₀ ∧ v = .inr (.inl ⟨a₀.val % (k + 2), Nat.mod_lt _ (by omega)⟩)))
    (hnot2 : ¬ (v = .inl a₀ ∧ u = .inr (.inl ⟨a₀.val % (k + 2), Nat.mod_lt _ (by omega)⟩))) :
    reedColorAvoidAW k a₀ u ≠ reedColorAvoidAW k a₀ v := by
  have hc0 : 0 < (k + 1) * (k + 2) - k := by have := reed_c_eq k; omega
  rcases u with a₁ | (w₁ | b₁) <;> rcases v with a₂ | (w₂ | b₂)
  · have hne : a₁ ≠ a₂ := hadj
    simp only [reedColorAvoidAW]
    split_ifs with h₁ h₂ h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · exact (reedSkipFin_ne_zero hc0 h₂).symm
    · exact reedSkipFin_ne_zero hc0 h₁
    · exact reedSkipFin_ne h₁ h₂ hne
  · have hmod : a₁.val % (k + 2) = w₂.val := hadj
    simp only [reedColorAvoidAW]
    split_ifs with h₁
    · subst h₁; exact False.elim (hnot1 ⟨rfl, congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hmod.symm)⟩)
    · exact reedSkipFin_ne_zero hc0 h₁
  · exact False.elim hadj
  · have hmod : a₂.val % (k + 2) = w₁.val := hadj
    simp only [reedColorAvoidAW]
    split_ifs with h₂
    · subst h₂; exact False.elim (hnot2 ⟨rfl, congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hmod.symm)⟩)
    · exact (reedSkipFin_ne_zero hc0 h₂).symm
  · exact False.elim hadj
  · simp [reedColorAvoidAW, Fin.ext_iff]
  · exact False.elim hadj
  · simp [reedColorAvoidAW, Fin.ext_iff]
  · exact Fin.ne_of_val_ne (by simp [reedColorAvoidAW, Fin.val_ne_of_ne hadj])

private def reedColorAvoidB (k : ℕ) (b₀ : Fin ((k + 1) * (k + 2) - k - 1)) :
    Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1) →
      Fin ((k + 1) * (k + 2) - k) :=
  let hc2 : 2 ≤ (k + 1) * (k + 2) - k := by have := reed_c_eq k; omega
  fun u ↦ match u with
    | .inl a => a
    | .inr (.inl w) => if w.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    | .inr (.inr b) =>
      if hlt : b.val < b₀.val then ⟨b.val + 2, by have := b₀.isLt; omega⟩
      else if hgt : b₀.val < b.val then ⟨b.val + 1, by have := b.isLt; omega⟩
      else ⟨0, by omega⟩

private lemma reedColorAvoidB_valid (k : ℕ) (b₀ : Fin ((k + 1) * (k + 2) - k - 1))
    {u v : Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1)}
    (hadj : (reedObstructionGraph k).Adj u v)
    (hu : u ≠ .inr (.inr b₀)) (hv : v ≠ .inr (.inr b₀)) :
    reedColorAvoidB k b₀ u ≠ reedColorAvoidB k b₀ v := by
  rcases u with a₁ | (w₁ | b₁) <;> rcases v with a₂ | (w₂ | b₂)
  · exact hadj
  · have hmod : a₁.val % (k + 2) = w₂.val := hadj
    simp only [reedColorAvoidB]; split_ifs with hw₂ <;> intro heq
    · rw [congrArg Fin.val heq, hw₂, Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hmod; omega
    · rw [congrArg Fin.val heq, Nat.zero_mod] at hmod; exact hw₂ hmod.symm
  · exact False.elim hadj
  · have hmod : a₂.val % (k + 2) = w₁.val := hadj
    simp only [reedColorAvoidB]; split_ifs with hw₁ <;> intro heq
    · rw [← congrArg Fin.val heq, hw₁, Nat.mod_eq_of_lt (by omega : 1 < k + 2)] at hmod; omega
    · rw [← congrArg Fin.val heq, Nat.zero_mod] at hmod; exact hw₁ hmod.symm
  · exact False.elim hadj
  · have hb₂ : b₂.val ≠ b₀.val := Fin.val_ne_of_ne fun h ↦ hv (h ▸ rfl)
    simp only [reedColorAvoidB]; split_ifs <;> intro heq <;>
      { have hval := congrArg Fin.val heq; simp only at hval; omega }
  · exact False.elim hadj
  · have hb₁ : b₁.val ≠ b₀.val := Fin.val_ne_of_ne fun h ↦ hu (h ▸ rfl)
    simp only [reedColorAvoidB]; split_ifs <;> intro heq <;>
      { have hval := congrArg Fin.val heq; simp only at hval; omega }
  · have hne := Fin.val_ne_of_ne hadj
    have hb₁ : b₁.val ≠ b₀.val := Fin.val_ne_of_ne fun h ↦ hu (h ▸ rfl)
    have hb₂ : b₂.val ≠ b₀.val := Fin.val_ne_of_ne fun h ↦ hv (h ▸ rfl)
    simp only [reedColorAvoidB]; split_ifs <;> intro heq <;>
      { have hval := congrArg Fin.val heq; simp only at hval; omega }

private lemma colorable_compl_singleton_reedObstructionGraph (k : ℕ)
    (x : Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1)) :
    ((reedObstructionGraph k).induce ({x}ᶜ : Set _)).Colorable ((k + 1) * (k + 2) - k) := by
  rcases x with a₀ | (w₀ | b₀)
  · exact ⟨Coloring.mk (fun u ↦ reedColorAvoidAW k a₀ u.val) fun {u v} hadj ↦
      reedColorAvoidAW_valid k a₀ hadj (fun h ↦ u.property h.1) (fun h ↦ v.property h.1)⟩
  · have hw_lt : w₀.val < (k + 1) * (k + 2) - k := by
      have := w₀.isLt; have := reed_c_eq k; nlinarith
    let a₀ : Fin ((k + 1) * (k + 2) - k) := ⟨w₀.val, hw_lt⟩
    have hw_eq : (⟨a₀.val % (k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (k + 2)) = w₀ :=
      Fin.ext (Nat.mod_eq_of_lt w₀.isLt)
    refine ⟨Coloring.mk (fun u ↦ reedColorAvoidAW k a₀ u.val) fun {u v} hadj ↦
      reedColorAvoidAW_valid k a₀ hadj (fun h ↦ ?_) (fun h ↦ ?_)⟩
    · have hv := h.2; rw [hw_eq] at hv; exact v.property hv
    · have hu := h.2; rw [hw_eq] at hu; exact u.property hu
  · exact ⟨Coloring.mk (fun u ↦ reedColorAvoidB k b₀ u.val) fun {u v} hadj ↦
      reedColorAvoidB_valid k b₀ hadj u.property v.property⟩

/-- Every Reed obstruction graph `reedObstructionGraph k` is
`((k + 1) * (k + 2) - k + 1)`-vertex-critical. -/
theorem isVertexCritical_reedObstructionGraph (k : ℕ) :
    (reedObstructionGraph k).IsVertexCritical ((k + 1) * (k + 2) - k + 1) :=
  isVertexCritical_succ_iff_colorable.mpr
    ⟨not_colorable_reedObstructionGraph k, colorable_compl_singleton_reedObstructionGraph k⟩

/-- Every Reed obstruction graph `reedObstructionGraph k` has chromatic number
`(k + 1) * (k + 2) - k + 1`. -/
theorem chromaticNumber_reedObstructionGraph (k : ℕ) :
    (reedObstructionGraph k).chromaticNumber = (((k + 1) * (k + 2) - k + 1 : ℕ) : ℕ∞) :=
  (isVertexCritical_reedObstructionGraph k).chromaticNumber_eq

/-- Every induced subgraph of `reedObstructionGraph k` on at most `(k + 1) * (k + 2) + 1` vertices
is `((k + 1) * (k + 2) - k)`-colorable. -/
theorem colorable_induce_reedObstructionGraph_of_card_le (k : ℕ)
    {S : Finset (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕
      Fin ((k + 1) * (k + 2) - k - 1))}
    (hS : #S ≤ (k + 1) * (k + 2) + 1) :
    ((reedObstructionGraph k).induce (S : Set _)).Colorable ((k + 1) * (k + 2) - k) := by
  refine colorable_induce_of_card_lt_card (colorable_compl_singleton_reedObstructionGraph k) ?_
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have := reed_c_eq k; nlinarith

private def reedEquivFin (k : ℕ) :
    (Fin ((k + 1) * (k + 2) - k) ⊕ Fin (k + 2) ⊕ Fin ((k + 1) * (k + 2) - k - 1)) ≃
      Fin (((k + 1) * (k + 2) - k) + ((k + 2) + ((k + 1) * (k + 2) - k - 1))) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

private def reedObstructionGraphFin (k : ℕ) :
    SimpleGraph (Fin (((k + 1) * (k + 2) - k) + ((k + 2) + ((k + 1) * (k + 2) - k - 1)))) where
  Adj x y := (reedObstructionGraph k).Adj ((reedEquivFin k).symm x) ((reedEquivFin k).symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ (reedObstructionGraph k).loopless.irrefl _ h⟩

private instance instDecidableRelReedObstructionGraphFin (k : ℕ) :
    DecidableRel (reedObstructionGraphFin k).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((reedObstructionGraph k).Adj ((reedEquivFin k).symm x) ((reedEquivFin k).symm y)))

private def reedObstructionGraphFinIso (k : ℕ) :
    reedObstructionGraph k ≃g reedObstructionGraphFin k where
  toEquiv := reedEquivFin k
  map_rel_iff' := by
    intro x y
    change (reedObstructionGraph k).Adj ((reedEquivFin k).symm (reedEquivFin k x))
      ((reedEquivFin k).symm (reedEquivFin k y)) ↔ _
    simp

private lemma maxDegree_reedObstructionGraphFin (k : ℕ) :
    (reedObstructionGraphFin k).maxDegree = (k + 1) * (k + 2) := by
  have hdeg : ∀ y, (reedObstructionGraphFin k).degree y =
      (reedObstructionGraph k).degree ((reedEquivFin k).symm y) := fun y ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ (reedEquivFin k).symm z)
      (fun z hz ↦ (mem_neighborFinset (reedObstructionGraph k) _ _).mpr
        ((mem_neighborFinset (reedObstructionGraphFin k) y z).mp hz))
      (fun _ _ _ _ h ↦ (reedEquivFin k).symm.injective h)
      fun w hw ↦ ⟨reedEquivFin k w,
        (mem_neighborFinset (reedObstructionGraphFin k) y _).mpr
          (by
            change (reedObstructionGraph k).Adj ((reedEquivFin k).symm y)
              ((reedEquivFin k).symm (reedEquivFin k w))
            simpa using (mem_neighborFinset (reedObstructionGraph k) _ w).mp hw),
        (reedEquivFin k).symm_apply_apply w⟩
  refine le_antisymm
    (maxDegree_le_of_forall_degree_le _ _ fun y ↦
      (hdeg y).trans_le (((reedObstructionGraph k).degree_le_maxDegree _).trans
        (maxDegree_reedObstructionGraph k).le)) ?_
  have hx : ∀ x, (reedObstructionGraph k).degree x ≤ (reedObstructionGraphFin k).maxDegree :=
    fun x ↦ (by rw [hdeg (reedEquivFin k x), (reedEquivFin k).symm_apply_apply] :
      (reedObstructionGraph k).degree x = _).trans_le
        ((reedObstructionGraphFin k).degree_le_maxDegree _)
  exact (maxDegree_reedObstructionGraph k).symm.trans_le (maxDegree_le_of_forall_degree_le _ _ hx)

/-- **Sharpness of the Molloy–Reed color bound**: for every candidate threshold `Δ₀ : ℕ`, there
exist `Δ ≥ Δ₀`, `n : ℕ`, a finite simple graph `G : SimpleGraph (Fin n)` with decidable adjacency,
and `c : ℕ` satisfying `G.maxDegree = Δ` and `(c : ℤ) = (Δ : ℤ) - brooksThresholdK Δ`, such that
every induced subgraph of `G` on at most `Δ + 1` vertices is `c`-colorable while `G` itself is not
`c`-colorable. -/
theorem exists_counterexample_sub_brooksThresholdK (Δ₀ : ℕ) :
    ∃ Δ ≥ Δ₀, ∃ n : ℕ, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (c : ℕ),
      G.maxDegree = Δ ∧ (c : ℤ) = (Δ : ℤ) - brooksThresholdK Δ ∧
      (∀ S : Finset (Fin n), #S ≤ Δ + 1 → (G.induce (S : Set (Fin n))).Colorable c) ∧
      ¬ G.Colorable c := by
  refine ⟨(Δ₀ + 1) * (Δ₀ + 2), by nlinarith, _, reedObstructionGraphFin Δ₀, inferInstance,
    (Δ₀ + 1) * (Δ₀ + 2) - Δ₀, maxDegree_reedObstructionGraphFin Δ₀, ?_, ?_, ?_⟩
  · have : Δ₀ ≤ (Δ₀ + 1) * (Δ₀ + 2) := by nlinarith
    rw [brooksThresholdK_add_one_mul_add_two Δ₀]; omega
  · exact (reedObstructionGraphFinIso Δ₀).forall_induce_card_le_colorable_iff.mp fun S hS ↦
      colorable_induce_reedObstructionGraph_of_card_le Δ₀ hS
  · exact fun hcol ↦ not_colorable_reedObstructionGraph Δ₀
      ((colorable_congr (reedObstructionGraphFinIso Δ₀)).mpr hcol)

/-- **Impossibility of weakening the Molloy–Reed bound by `1`**: there is no threshold `Δ₀ : ℕ`
above which `(Δ : ℤ) - brooksThresholdK Δ ≤ c` suffices for `(Δ + 1)`-vertex local colorability to
imply global `c`-colorability. -/
theorem not_exists_colorable_iff_of_sub_brooksThresholdK :
    ¬ ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) - brooksThresholdK Δ ≤ c →
        (G.Colorable c ↔
          ∀ S : Finset (Fin n), #S ≤ Δ + 1 → (G.induce (S : Set (Fin n))).Colorable c) := by
  rintro ⟨Δ₀, hflawed⟩
  obtain ⟨Δ, hΔ, n, G, instDec, c, hdeg, hc_eq, hloc, hnc⟩ :=
    exists_counterexample_sub_brooksThresholdK Δ₀
  have hiff := @hflawed Δ hΔ n G instDec c hdeg.le hc_eq.symm.le
  exact hnc (hiff.mpr hloc)

end ReedObstruction

end SimpleGraph
