module

public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ostrand's Coloring Theorem

Ostrand's coloring characterization of Lebesgue covering dimension on compact pseudometric spaces:
a compact pseudometric space $X$ satisfies `HasCoveringDimLT X n` (equivalently `coveringDim X < n`)
if and only if for every $\varepsilon > 0$ and every $k \in \mathbb{N}$, there exist $n + k$ finite
families of pairwise disjoint closed bounded subsets of $X$, each of diameter at most $\varepsilon$,
such that every point $x \in X$ belongs to at least $k + 1$ of the families.

## Main declarations

- `Metric.HasOstrandColoring`, `Metric.hasOstrandColoring_def`, `Metric.hasOstrandColoring_iff`,
  `Metric.hasOstrandColoring_zero_iff`, `Metric.HasOstrandColoring.mono`.
- `Metric.hasCoveringDimLT_iff_hasOstrandColoring`,
  `Metric.hasCoveringDimLE_iff_hasOstrandColoring`,
  `Metric.coveringDim_lt_iff_hasOstrandColoring`,
  `Metric.coveringDim_le_iff_hasOstrandColoring`.
- `Metric.hasCoveringDimLT_iff_forall_pos_exists_finset_ostrand`,
  `HasCoveringDimLT.exists_finset_ostrand_diam_lt`.
- `Metric.hasOstrandColoring_unitInterval_two`, `Metric.not_hasOstrandColoring_unitInterval_one`.

## References

* Yonatan Gutman, Michael Levin, Tom Meyerovitch, *Equivariant embedding of finite-dimensional
  dynamical systems*, arXiv:2305.17717 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set Filter Metric Topology

section OstrandDefinition

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

variable (X) in
/-- A pseudometric space $X$ has the Ostrand coloring property at threshold $n \in \mathbb{N}$ if
for every $\varepsilon > 0$ and every $k \in \mathbb{N}$, there exist $n + k$ finite families of
pairwise disjoint closed bounded subsets of $X$ of diameter at most $\varepsilon$ such that every
point $x \in X$ belongs to at least $k + 1$ of the families. -/
def HasOstrandColoring (n : ℕ) : Prop :=
  ∀ ε > 0, ∀ k : ℕ, ∃ C : Fin (n + k) → Set (Set X),
    (∀ c, (C c).Finite) ∧
    (∀ c, (C c).Pairwise Disjoint) ∧
    (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F ≤ ε) ∧
    ∀ x : X, k + 1 ≤ ({c : Fin (n + k) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + k))).ncard

variable (X) in
/-- Definitional characterization of `Metric.HasOstrandColoring`. -/
theorem hasOstrandColoring_def (n : ℕ) :
    HasOstrandColoring X n =
      ∀ ε > 0, ∀ k : ℕ, ∃ C : Fin (n + k) → Set (Set X),
        (∀ c, (C c).Finite) ∧
        (∀ c, (C c).Pairwise Disjoint) ∧
        (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F ≤ ε) ∧
        ∀ x : X, k + 1 ≤
          ({c : Fin (n + k) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + k))).ncard :=
  rfl

/-- Equivalence characterization of `Metric.HasOstrandColoring`. -/
@[grind =]
theorem hasOstrandColoring_iff {n : ℕ} :
    HasOstrandColoring X n ↔
      ∀ ε > 0, ∀ k : ℕ, ∃ C : Fin (n + k) → Set (Set X),
        (∀ c, (C c).Finite) ∧
        (∀ c, (C c).Pairwise Disjoint) ∧
        (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F ≤ ε) ∧
        ∀ x : X, k + 1 ≤
          ({c : Fin (n + k) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + k))).ncard :=
  Iff.rfl

/-- `Metric.HasOstrandColoring X 0` holds if and only if $X$ is empty. -/
theorem hasOstrandColoring_zero_iff : HasOstrandColoring X 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h _ _ _ ↦
    ⟨fun _ ↦ ∅, fun _ ↦ finite_empty, fun _ ↦ pairwise_empty _,
      fun _ _ hF ↦ hF.elim, h.elim⟩⟩
  obtain ⟨C, -, -, -, hcov⟩ := h 1 one_pos 0
  have hle := hcov x
  have hemp : ({c : Fin (0 + 0) | ∃ F ∈ C c, x ∈ F} : Set (Fin (0 + 0))) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun c _ ↦ Fin.elim0 c
  rw [hemp, Set.ncard_empty] at hle
  omega

/-- Monotonicity of `Metric.HasOstrandColoring` in the threshold $n$. -/
theorem HasOstrandColoring.mono {m n : ℕ} (hmn : m ≤ n) (h : HasOstrandColoring X m) :
    HasOstrandColoring X n := by
  intro ε hε k
  obtain ⟨C, hCfin, hCdisj, hCprop, hCcov⟩ := h ε hε k
  let C' : Fin (n + k) → Set (Set X) := fun c ↦
    if hc : c.val < m + k then C ⟨c.val, hc⟩ else ∅
  refine ⟨C', fun c ↦ by dsimp [C']; split_ifs; exacts [hCfin _, finite_empty],
    fun c ↦ by dsimp [C']; split_ifs; exacts [hCdisj _, pairwise_empty _],
    fun c F hF ↦ ?_, fun x ↦ ?_⟩
  · dsimp [C'] at hF; split_ifs at hF
    · exact hCprop _ F hF
    · exact hF.elim
  · refine (hCcov x).trans ?_
    rw [← Set.ncard_image_of_injective _ (Fin.castLE_injective (Nat.add_le_add_right hmn k))]
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨c, ⟨F, hFC, hxF⟩, rfl⟩
    exact ⟨F, by simp [C', c.isLt, hFC], hxF⟩

end Metric

end OstrandDefinition

section OstrandBrickColoring

private def ostrandBrick (m K : ℕ) (s : ℝ) (p : Fin K) (z : Fin m → ℤ) :
    Set (Fin m → ℝ) :=
  {y | ∀ j : Fin m, ((K : ℝ) * (z j : ℝ) + (p.val : ℝ)) * s ≤ y j ∧
    y j ≤ ((K : ℝ) * (z j : ℝ) + (p.val : ℝ) + (K : ℝ) - 1 / 2) * s}

private lemma isClosed_ostrandBrick (m K : ℕ) (s : ℝ) (p : Fin K) (z : Fin m → ℤ) :
    IsClosed (ostrandBrick m K s p z) := by
  have heq : ostrandBrick m K s p z = ⋂ j : Fin m, (fun y : Fin m → ℝ ↦ y j) ⁻¹'
      Icc (((K : ℝ) * (z j : ℝ) + (p.val : ℝ)) * s)
        (((K : ℝ) * (z j : ℝ) + (p.val : ℝ) + (K : ℝ) - 1 / 2) * s) := by
    ext y; simp [ostrandBrick]
  exact heq ▸ isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)

private lemma ostrandBrick_coord_dist_lt {m K : ℕ} {s η : ℝ} (hs : 0 < s)
    (hKs : (K : ℝ) * s = η) (p : Fin K) (z : Fin m → ℤ) {y₁ y₂ : Fin m → ℝ}
    (h₁ : y₁ ∈ ostrandBrick m K s p z) (h₂ : y₂ ∈ ostrandBrick m K s p z) (j : Fin m) :
    |y₁ j - y₂ j| < η := by
  have ⟨h1l, h1u⟩ := h₁ j; have ⟨h2l, h2u⟩ := h₂ j
  rw [abs_lt]; constructor <;> nlinarith

private lemma ostrandBrick_pairwise_disjoint {m K : ℕ} {s : ℝ} (hs : 0 < s) (p : Fin K) :
    Pairwise (Disjoint on ostrandBrick m K s p) := by
  intro z₁ z₂ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hcoord : ∃ j : Fin m, z₁ j ≠ z₂ j := by by_contra! hall; exact hne (funext hall)
  obtain ⟨j, hj⟩ := hcoord
  have ⟨h1l, h1u⟩ := hy₁ j; have ⟨h2l, h2u⟩ := hy₂ j
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hstep : (z₁ j : ℝ) + 1 ≤ (z₂ j : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have hstep : (z₂ j : ℝ) + 1 ≤ (z₁ j : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

private lemma finite_ostrandBrick_inter_unitCube {m K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 0 < s)
    (p : Fin K) :
    {z : Fin m → ℤ |
      (ostrandBrick m K s p z ∩ Icc (0 : Fin m → ℝ) 1).Nonempty}.Finite := by
  let M : ℤ := ⌈1 / s⌉
  refine (Set.Finite.pi fun _ : Fin m ↦ Set.finite_Icc (-2 : ℤ) M).subset ?_
  rintro z ⟨y, hyB, hy0, hy1⟩ j _
  have ⟨hjl, hju⟩ := hyB j
  have hy0j : (0 : ℝ) ≤ y j := hy0 j; have hy1j : y j ≤ 1 := hy1 j
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hp_nonneg : (0 : ℝ) ≤ (p.val : ℝ) := Nat.cast_nonneg p.val
  have hp_lt : (p.val : ℝ) < (K : ℝ) := Nat.cast_lt.mpr p.isLt
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨?_, Int.le_ceil_iff.mpr ?_⟩
  · have h2 : (-2 : ℝ) < (z j : ℝ) := by nlinarith
    have h3 : (-2 : ℤ) < z j := by exact_mod_cast h2
    omega
  · have h1 : (K : ℝ) * (z j : ℝ) + (p.val : ℝ) ≤ 1 / s :=
      (le_div_iff₀ hs).mpr (by linarith)
    by_cases hz : 0 ≤ (z j : ℝ)
    · nlinarith
    · linarith [div_pos one_pos hs]

private lemma exists_unitCube_brick_coloring (m k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : Fin (m + 1 + k) → Set (Set (Fin m → ℝ)),
      (∀ p, (C p).Finite) ∧ (∀ p, (C p).Pairwise Disjoint) ∧
      (∀ p, ∀ B ∈ C p, IsClosed B ∧ B ⊆ Icc (0 : Fin m → ℝ) 1 ∧
        ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ j : Fin m, |y₁ j - y₂ j| < η) ∧
      ∀ y ∈ Icc (0 : Fin m → ℝ) 1,
        k + 1 ≤ ({p : Fin (m + 1 + k) | ∃ B ∈ C p, y ∈ B} :
          Set (Fin (m + 1 + k))).ncard := by
  let K : ℕ := m + 1 + k
  have hK_pos : 0 < K := by dsimp [K]; omega
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let s : ℝ := η / (K : ℝ)
  have hs : 0 < s := div_pos hη hK_real
  have hKs : (K : ℝ) * s = η := mul_div_cancel₀ η hK_real.ne'
  let active (p : Fin K) : Set (Fin m → ℤ) :=
    {z | (ostrandBrick m K s p z ∩ Icc (0 : Fin m → ℝ) 1).Nonempty}
  let C (p : Fin K) : Set (Set (Fin m → ℝ)) :=
    (fun z ↦ ostrandBrick m K s p z ∩ Icc (0 : Fin m → ℝ) 1) '' active p
  refine ⟨C, fun p ↦ (finite_ostrandBrick_inter_unitCube hK_pos hs p).image _,
    fun p B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun p B hB ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hB₁ with ⟨z₁, -, rfl⟩; rcases hB₂ with ⟨z₂, -, rfl⟩
    have hz_ne : z₁ ≠ z₂ := fun h ↦
      hne (congrArg (fun z ↦ ostrandBrick m K s p z ∩ Icc 0 1) h)
    exact (ostrandBrick_pairwise_disjoint hs p hz_ne).mono inter_subset_left inter_subset_left
  · rcases hB with ⟨z, -, rfl⟩
    exact ⟨(isClosed_ostrandBrick m K s p z).inter isClosed_Icc, inter_subset_right,
      fun y₁ h₁ y₂ h₂ j ↦ ostrandBrick_coord_dist_lt hs hKs p z h₁.1 h₂.1 j⟩
  · let bad : Fin m → Fin K := fun j ↦
      ⟨((⌊y j / s⌋ + 1) % (K : ℤ)).toNat, by
        have h1 := Int.emod_nonneg (⌊y j / s⌋ + 1) (Int.natCast_ne_zero.mpr hK_pos.ne')
        have h2 := Int.emod_lt_of_pos (⌊y j / s⌋ + 1) (Int.natCast_pos.mpr hK_pos)
        omega⟩
    have hsub : (Set.range bad)ᶜ ⊆ {p : Fin K | ∃ B ∈ C p, y ∈ B} := fun p hp ↦ by
      let z : Fin m → ℤ := fun j ↦ (⌊y j / s⌋ - (p.val : ℤ)) / (K : ℤ)
      have hyB : y ∈ ostrandBrick m K s p z := fun j ↦ by
        let q : ℤ := ⌊y j / s⌋
        let rem : ℤ := (q - (p.val : ℤ)) % (K : ℤ)
        have hdiv : (K : ℤ) * z j + rem = q - (p.val : ℤ) := Int.mul_ediv_add_emod _ _
        have hrem_nn := Int.emod_nonneg (q - (p.val : ℤ)) (Int.natCast_ne_zero.mpr hK_pos.ne')
        have hrem_lt := Int.emod_lt_of_pos (q - (p.val : ℤ)) (Int.natCast_pos.mpr hK_pos)
        have hp_lt_Z : (p.val : ℤ) < (K : ℤ) := by exact_mod_cast p.isLt
        have hrem_ne : rem ≠ (K : ℤ) - 1 := fun hEq ↦ hp ⟨j, Fin.ext <| by
          have h1 : q + 1 = (K : ℤ) * (z j + 1) + (p.val : ℤ) := by rw [mul_add, mul_one]; omega
          have hmod : (q + 1) % (K : ℤ) = (p.val : ℤ) := by
            rw [h1, Int.mul_add_emod_self_left,
              Int.emod_eq_of_lt (Int.natCast_nonneg p.val) hp_lt_Z]
          dsimp [bad, q]; rw [hmod]; simp⟩
        have hrem_le : rem + 1 ≤ (K : ℤ) - 1 := by omega
        have hq_le : (q : ℝ) ≤ y j / s := Int.floor_le (y j / s)
        have hlt_q1 : y j / s < (q : ℝ) + 1 := Int.lt_floor_add_one (y j / s)
        have hdiv_r : (K : ℝ) * (z j : ℝ) + (p.val : ℝ) + (rem : ℝ) = (q : ℝ) := by
          exact_mod_cast (show (K : ℤ) * z j + (p.val : ℤ) + rem = q by omega)
        have hrem_nn_r : (0 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem_nn
        have hrem_le_r : (rem : ℝ) + 1 ≤ (K : ℝ) - 1 := by exact_mod_cast hrem_le
        exact ⟨(le_div_iff₀ hs).mp (by linarith), (div_le_iff₀ hs).mp (by linarith)⟩
      exact ⟨ostrandBrick m K s p z ∩ Icc 0 1, ⟨z, ⟨y, hyB, hy⟩, rfl⟩, hyB, hy⟩
    have hr_le : (Set.range bad).ncard ≤ m := by
      rw [← image_univ]
      exact (Set.ncard_image_le (toFinite _)).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin])
    have hcompl : (Set.range bad)ᶜ.ncard + (Set.range bad).ncard = m + 1 + k := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_compl_add_ncard (Set.range bad)
    have hle : (Set.range bad)ᶜ.ncard ≤
        ({p : Fin (m + 1 + k) | ∃ B ∈ C p, y ∈ B} : Set (Fin (m + 1 + k))).ncard :=
      Set.ncard_le_ncard hsub
    omega

end OstrandBrickColoring

section GapWeightPartition

private noncomputable def gapWeight {r : ℕ} (a : Fin r → ℝ) (S : Finset (Fin r)) : ℝ :=
  if hS : S.Nonempty then
    (S.card : ℝ) * max 0 (S.inf' hS a - if hSc : Sᶜ.Nonempty then Sᶜ.sup' hSc a else 0)
  else 0

private noncomputable def gapLevelSum (m : ℕ) {r : ℕ} (a : Fin r → ℝ)
    (c : Fin (m + 1)) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) ↦ S.card = c.val + 1), gapWeight a S

private lemma gapWeight_nonneg {r : ℕ} (a : Fin r → ℝ) (S : Finset (Fin r)) :
    0 ≤ gapWeight a S := by
  by_cases hS : S.Nonempty
  · simp only [gapWeight, hS, ↓reduceDIte]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left (0 : ℝ) _)
  · simp [gapWeight, hS]

private lemma gapLevelSum_nonneg (m : ℕ) {r : ℕ} (a : Fin r → ℝ) (c : Fin (m + 1)) :
    0 ≤ gapLevelSum m a c :=
  Finset.sum_nonneg fun S _ ↦ gapWeight_nonneg a S

private lemma continuous_finset_inf' {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) :=
        funext fun x ↦ Finset.inf'_insert (H := ht) (f := fun i ↦ f i x) (b := a)
      exact heq ▸ (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup' {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
        funext fun x ↦ Finset.sup'_insert (H := ht) (f := fun i ↦ f i x) (b := a)
      exact heq ▸ (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_gapWeight {X : Type*} [TopologicalSpace X] {r : ℕ}
    {φ : Fin r → X → ℝ} (hφ : ∀ i, Continuous (φ i)) (S : Finset (Fin r)) :
    Continuous fun x ↦ gapWeight (fun i ↦ φ i x) S := by
  by_cases hS : S.Nonempty
  · by_cases hSc : Sᶜ.Nonempty
    · have heq : (fun x ↦ gapWeight (fun i ↦ φ i x) S) = fun x ↦ (S.card : ℝ) *
          max 0 (S.inf' hS (fun i ↦ φ i x) - Sᶜ.sup' hSc (fun i ↦ φ i x)) := by
        ext x; simp [gapWeight, hS, hSc]
      exact heq ▸ continuous_const.mul (continuous_const.max
        ((continuous_finset_inf' hS fun i _ ↦ hφ i).sub
          (continuous_finset_sup' hSc fun i _ ↦ hφ i)))
    · have heq : (fun x ↦ gapWeight (fun i ↦ φ i x) S) = fun x ↦
          (S.card : ℝ) * max 0 (S.inf' hS (fun i ↦ φ i x) - 0) := by
        ext x; simp [gapWeight, hS, hSc]
      exact heq ▸ continuous_const.mul (continuous_const.max
        ((continuous_finset_inf' hS fun i _ ↦ hφ i).sub continuous_const))
  · have heq : (fun x ↦ gapWeight (fun i ↦ φ i x) S) = fun _ ↦ 0 := by
      ext x; simp [gapWeight, hS]
    exact heq ▸ continuous_const

private lemma continuous_gapLevelSum {X : Type*} [TopologicalSpace X] {m r : ℕ}
    {φ : Fin r → X → ℝ} (hφ : ∀ i, Continuous (φ i)) (c : Fin (m + 1)) :
    Continuous fun x ↦ gapLevelSum m (fun i ↦ φ i x) c :=
  continuous_finsetSum _ fun S _ ↦ continuous_gapWeight hφ S

private lemma gapWeight_pos_imp_mem_pos {r : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i)
    {S : Finset (Fin r)} (hpos : 0 < gapWeight a S) {i : Fin r} (hi : i ∈ S) :
    0 < a i := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [gapWeight, hS, ↓reduceDIte] at hpos
  have hmax : 0 < max 0 (S.inf' hS a - if hSc : Sᶜ.Nonempty then Sᶜ.sup' hSc a else 0) :=
    pos_of_mul_pos_right hpos (Nat.cast_nonneg _)
  have hsub : 0 < S.inf' hS a - if hSc : Sᶜ.Nonempty then Sᶜ.sup' hSc a else 0 := by
    by_contra! hle
    rw [max_eq_left hle] at hmax
    exact lt_irrefl 0 hmax
  have hsup_nn : 0 ≤ if hSc : Sᶜ.Nonempty then Sᶜ.sup' hSc a else 0 := by
    split_ifs with hSc
    · obtain ⟨j, hj⟩ := hSc
      exact (ha j).trans (Finset.le_sup' a hj)
    · exact le_rfl
  exact lt_of_lt_of_le (by linarith) (Finset.inf'_le a hi)

private lemma gapWeight_eq_zero_or_eq_zero_of_same_card {r : ℕ} (a : Fin r → ℝ)
    {S₁ S₂ : Finset (Fin r)} (hcard : S₁.card = S₂.card) (hne : S₁ ≠ S₂) :
    gapWeight a S₁ = 0 ∨ gapWeight a S₂ = 0 := by
  by_contra! hboth
  have h1pos : 0 < gapWeight a S₁ := lt_of_le_of_ne (gapWeight_nonneg a S₁) (Ne.symm hboth.1)
  have h2pos : 0 < gapWeight a S₂ := lt_of_le_of_ne (gapWeight_nonneg a S₂) (Ne.symm hboth.2)
  have hnot1 : ¬ S₁ ⊆ S₂ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  have hnot2 : ¬ S₂ ⊆ S₁ := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  obtain ⟨i₁, hi₁S₁, hi₁nS₂⟩ := Finset.not_subset.mp hnot1
  obtain ⟨i₂, hi₂S₂, hi₂nS₁⟩ := Finset.not_subset.mp hnot2
  have hS₁ : S₁.Nonempty := ⟨i₁, hi₁S₁⟩
  have hS₂ : S₂.Nonempty := ⟨i₂, hi₂S₂⟩
  have hS₁c : S₁ᶜ.Nonempty := ⟨i₂, Finset.mem_compl.mpr hi₂nS₁⟩
  have hS₂c : S₂ᶜ.Nonempty := ⟨i₁, Finset.mem_compl.mpr hi₁nS₂⟩
  simp only [gapWeight, hS₁, hS₁c, ↓reduceDIte] at h1pos
  simp only [gapWeight, hS₂, hS₂c, ↓reduceDIte] at h2pos
  have h1lt : S₁ᶜ.sup' hS₁c a < S₁.inf' hS₁ a := by
    have hm := pos_of_mul_pos_right h1pos (Nat.cast_nonneg _)
    by_contra! hle
    have : S₁.inf' hS₁ a - S₁ᶜ.sup' hS₁c a ≤ 0 := by linarith
    rw [max_eq_left this] at hm; exact lt_irrefl 0 hm
  have h2lt : S₂ᶜ.sup' hS₂c a < S₂.inf' hS₂ a := by
    have hm := pos_of_mul_pos_right h2pos (Nat.cast_nonneg _)
    by_contra! hle
    have : S₂.inf' hS₂ a - S₂ᶜ.sup' hS₂c a ≤ 0 := by linarith
    rw [max_eq_left this] at hm; exact lt_irrefl 0 hm
  have ha12 : a i₂ < a i₁ :=
    (Finset.le_sup' a (Finset.mem_compl.mpr hi₂nS₁)).trans_lt
      (h1lt.trans_le (Finset.inf'_le a hi₁S₁))
  have ha21 : a i₁ < a i₂ :=
    (Finset.le_sup' a (Finset.mem_compl.mpr hi₁nS₂)).trans_lt
      (h2lt.trans_le (Finset.inf'_le a hi₂S₂))
  exact lt_asymm ha12 ha21

private lemma gapWeight_comp_perm {r : ℕ} (a : Fin r → ℝ) (σ : Equiv.Perm (Fin r))
    (S : Finset (Fin r)) :
    gapWeight (a ∘ σ) S = gapWeight a (S.map σ.toEmbedding) := by
  have hSc_eq : (S.map σ.toEmbedding)ᶜ = Sᶜ.map σ.toEmbedding := by
    ext i; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun h ↦ ⟨σ.symm i, fun hmem ↦ h ⟨σ.symm i, hmem, σ.apply_symm_apply i⟩,
      σ.apply_symm_apply i⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩ ⟨k, hk, hjk⟩
    exact hj (σ.injective hjk ▸ hk)
  by_cases hS : S.Nonempty
  · have hSm : (S.map σ.toEmbedding).Nonempty :=
      let ⟨i₀, hi₀⟩ := hS; ⟨σ i₀, Finset.mem_map_of_mem _ hi₀⟩
    simp only [gapWeight, hS, hSm, ↓reduceDIte, Finset.card_map, Finset.inf'_map]
    by_cases hSc : Sᶜ.Nonempty
    · have hSc_map : (Sᶜ.map σ.toEmbedding).Nonempty :=
        let ⟨j₀, hj₀⟩ := hSc; ⟨σ j₀, Finset.mem_map_of_mem _ hj₀⟩
      have hScm : (S.map σ.toEmbedding)ᶜ.Nonempty := hSc_eq ▸ hSc_map
      simp only [hSc, hScm, ↓reduceDIte]
      have hsup : (S.map σ.toEmbedding)ᶜ.sup' hScm a =
          (Sᶜ.map σ.toEmbedding).sup' hSc_map a := by
        congr 1
      rw [hsup, Finset.sup'_map]; rfl
    · have hScm : ¬ (S.map σ.toEmbedding)ᶜ.Nonempty := by
        rw [hSc_eq]; intro ⟨x, hx⟩
        rcases Finset.mem_map.mp hx with ⟨y, hy, _⟩; exact hSc ⟨y, hy⟩
      simp only [hSc, hScm, ↓reduceDIte]; rfl
  · have hSm : ¬ (S.map σ.toEmbedding).Nonempty := by
      intro ⟨x, hx⟩; rcases Finset.mem_map.mp hx with ⟨y, hy, _⟩; exact hS ⟨y, hy⟩
    simp [gapWeight, hS, hSm]

private lemma gapLevelSum_comp_perm (m : ℕ) {r : ℕ} (a : Fin r → ℝ)
    (σ : Equiv.Perm (Fin r)) (c : Fin (m + 1)) :
    gapLevelSum m (a ∘ σ) c = gapLevelSum m a c := by
  dsimp [gapLevelSum]
  refine Finset.sum_bij (fun S _ ↦ S.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hS ⊢
    exact hS
  · intro S₁ _ S₂ _ hEq
    ext i
    have h := Finset.ext_iff.mp hEq (σ i)
    simpa using h
  · intro T hT
    refine ⟨T.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hT ⊢
      exact hT
    · ext i; simp
  · intro S _; exact gapWeight_comp_perm a σ S

private lemma sum_weighted_diffs (y : ℕ → ℝ) :
    ∀ n : ℕ, ∑ c : Fin n, ((c.val + 1 : ℝ) * (y c.val - y (c.val + 1))) =
      (∑ c : Fin n, y c.val) - (n : ℝ) * y n
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [sum_weighted_diffs y n]
    ring

private lemma finset_card_filter_lt {r k : ℕ} (hk : k ≤ r) :
    (Finset.univ.filter (fun i : Fin r ↦ i.val < k)).card = k := by
  let g : Fin k → Fin r := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
    have hv : (g j₁).val = (g j₂).val := congrArg Fin.val h
    exact Fin.ext hv
  let emb : Fin k ↪ Fin r := ⟨g, hg_inj⟩
  have heq : Finset.univ.filter (fun i : Fin r ↦ i.val < k) =
      (Finset.univ : Finset (Fin k)).map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, g]
    exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private def paddedSeq {r : ℕ} (a : Fin r → ℝ) (k : ℕ) : ℝ :=
  if hk : k < r then a ⟨k, hk⟩ else 0

private lemma paddedSeq_nonneg {r : ℕ} {a : Fin r → ℝ} (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    0 ≤ paddedSeq a k := by
  dsimp [paddedSeq]; split_ifs; exacts [ha _, le_rfl]

private lemma antitone_paddedSeq {r : ℕ} {a : Fin r → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ i, 0 ≤ a i) : Antitone (paddedSeq a) := fun j k hjk ↦ by
  by_cases hj : j < r
  · by_cases hk : k < r
    · simp only [paddedSeq, hj, hk, ↓reduceDIte]; exact ha_anti (Fin.mk_le_mk.mpr hjk)
    · simp only [paddedSeq, hj, hk, ↓reduceDIte]; exact ha_nn ⟨j, hj⟩
  · have hk : ¬ k < r := by omega
    simp [paddedSeq, hj, hk]

private lemma paddedSeq_last_eq_zero {m r : ℕ} {a : Fin r → ℝ}
    (ha_anti : Antitone a) (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_supp : {i : Fin r | 0 < a i}.ncard ≤ m + 1) :
    paddedSeq a (m + 1) = 0 := by
  have hy_nn := paddedSeq_nonneg ha_nonneg
  have hy_anti := antitone_paddedSeq ha_anti ha_nonneg
  by_contra hne
  have hpos : 0 < paddedSeq a (m + 1) := lt_of_le_of_ne (hy_nn (m + 1)) (Ne.symm hne)
  have hmr : m + 1 < r := by
    by_contra! hge
    have h0 : paddedSeq a (m + 1) = 0 := by simp [paddedSeq, not_lt.mpr hge]
    linarith
  let f : Fin (m + 2) → Fin r := fun j ↦ ⟨j.val, by omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    Fin.ext (congrArg Fin.val h : (f j₁).val = (f j₂).val)
  have hsub : f '' univ ⊆ {i : Fin r | 0 < a i} := by
    rintro _ ⟨j, -, rfl⟩
    have h1 := hy_anti (show j.val ≤ m + 1 by omega)
    have h2 : paddedSeq a j.val = a (f j) := by simp [paddedSeq, f, show j.val < r by omega]
    exact hpos.trans_le (by linarith)
  have hcard : m + 2 ≤ {i : Fin r | 0 < a i}.ncard := by
    calc m + 2 = (univ : Set (Fin (m + 2))).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ = (f '' univ).ncard := (Set.ncard_image_of_injective _ hf_inj).symm
      _ ≤ {i : Fin r | 0 < a i}.ncard := Set.ncard_le_ncard hsub
  omega

private lemma gapLevelSum_eq_weighted_diff_of_antitone {m r : ℕ} {a : Fin r → ℝ}
    (ha_anti : Antitone a) (ha_nonneg : ∀ i, 0 ≤ a i) (c : Fin (m + 1)) :
    gapLevelSum m a c = (c.val + 1 : ℝ) * (paddedSeq a c.val - paddedSeq a (c.val + 1)) := by
  have hy_nn := paddedSeq_nonneg ha_nonneg
  have hy_anti := antitone_paddedSeq ha_anti ha_nonneg
  rcases eq_or_lt_of_le (hy_anti (Nat.le_succ c.val)) with heq | hlt
  · rw [heq, sub_self, mul_zero]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hScard : S.card = c.val + 1 := (Finset.mem_filter.mp hS).2
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcr : c.val + 1 ≤ r := by
      have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
    rcases eq_or_lt_of_le hcr with hcr_eq | hcr_lt
    · have hyc0 : paddedSeq a c.val = 0 := by rw [← heq]; simp [paddedSeq, hcr_eq]
      have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S (by rw [Fintype.card_fin, hScard, hcr_eq])
      have hinf_le : S.inf' hS_ne a ≤ 0 := by
        have hmem : (⟨c.val, by omega⟩ : Fin r) ∈ S := hS_univ ▸ Finset.mem_univ _
        calc S.inf' hS_ne a ≤ a ⟨c.val, by omega⟩ := Finset.inf'_le a hmem
          _ = paddedSeq a c.val := by simp [paddedSeq, show c.val < r by omega]
          _ = 0 := hyc0
      have hSc_emp : ¬ Sᶜ.Nonempty := by simp [hS_univ]
      simp only [gapWeight, hS_ne, hSc_emp, ↓reduceDIte, sub_zero]
      rw [max_eq_left hinf_le, mul_zero]
    · have hex_ge : ∃ i ∈ S, c.val ≤ i.val := by
        by_contra! hall
        have hsub : S ⊆ Finset.univ.filter (fun i : Fin r ↦ i.val < c.val) :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
        have hflt := finset_card_filter_lt (r := r) (k := c.val) (by omega)
        have := Finset.card_le_card hsub; omega
      have hex_le : ∃ j ∈ Sᶜ, j.val ≤ c.val + 1 := by
        by_contra! hall
        have hsub : (Finset.univ.filter (fun j : Fin r ↦ j.val < c.val + 2)) ⊆ S := fun j hj ↦ by
          by_contra hjn
          have := hall j (Finset.mem_compl.mpr hjn)
          have := (Finset.mem_filter.mp hj).2; omega
        have hflt := finset_card_filter_lt (r := r) (k := c.val + 2) (by omega)
        have := Finset.card_le_card hsub; omega
      obtain ⟨i, hiS, hic⟩ := hex_ge
      obtain ⟨j, hjSc, hjc⟩ := hex_le
      have hSc_ne : Sᶜ.Nonempty := ⟨j, hjSc⟩
      have hinf_le : S.inf' hS_ne a ≤ paddedSeq a c.val := by
        have h1 : a i ≤ a ⟨c.val, by omega⟩ := ha_anti (Fin.mk_le_mk.mpr hic)
        have h2 : S.inf' hS_ne a ≤ a i := Finset.inf'_le a hiS
        have h3 : paddedSeq a c.val = a ⟨c.val, by omega⟩ := by
          simp [paddedSeq, show c.val < r by omega]
        linarith
      have hsup_ge : paddedSeq a (c.val + 1) ≤ Sᶜ.sup' hSc_ne a := by
        have h1 : a ⟨c.val + 1, hcr_lt⟩ ≤ a j := ha_anti (Fin.mk_le_mk.mpr hjc)
        have h2 : a j ≤ Sᶜ.sup' hSc_ne a := Finset.le_sup' a hjSc
        have h3 : paddedSeq a (c.val + 1) = a ⟨c.val + 1, hcr_lt⟩ := by simp [paddedSeq, hcr_lt]
        linarith
      simp only [gapWeight, hS_ne, hSc_ne, ↓reduceDIte]
      rw [max_eq_left (by linarith), mul_zero]
  · have hyc_pos : 0 < paddedSeq a c.val := lt_of_le_of_lt (hy_nn (c.val + 1)) hlt
    have hcr : c.val < r := by
      by_contra! hge
      have h0 : paddedSeq a c.val = 0 := by simp [paddedSeq, not_lt.mpr hge]
      linarith
    let S₀ : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ i.val < c.val + 1)
    have hS₀_card : S₀.card = c.val + 1 := finset_card_filter_lt (r := r) (k := c.val + 1) hcr
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
    have hS₀_inf : S₀.inf' hS₀_ne a = paddedSeq a c.val := by
      have h3 : paddedSeq a c.val = a ⟨c.val, hcr⟩ := by simp [paddedSeq, hcr]
      refine le_antisymm ?_ (Finset.le_inf' hS₀_ne a fun i hi ↦ ?_)
      · have hmem : (⟨c.val, hcr⟩ : Fin r) ∈ S₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self c.val⟩
        linarith [Finset.inf'_le a hmem]
      · have hil : i ≤ ⟨c.val, hcr⟩ :=
          Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)
        linarith [ha_anti hil]
    have hS₀_sup :
        (if hSc : S₀ᶜ.Nonempty then S₀ᶜ.sup' hSc a else 0) = paddedSeq a (c.val + 1) := by
      by_cases hcr1 : c.val + 1 < r
      · have hmem : (⟨c.val + 1, hcr1⟩ : Fin r) ∈ S₀ᶜ := by simp [S₀]
        have hSc : S₀ᶜ.Nonempty := ⟨⟨c.val + 1, hcr1⟩, hmem⟩
        have h3 : paddedSeq a (c.val + 1) = a ⟨c.val + 1, hcr1⟩ := by simp [paddedSeq, hcr1]
        simp only [hSc, ↓reduceDIte]
        refine le_antisymm (Finset.sup'_le hSc a fun j hj ↦ ?_) ?_
        · have hjl : (⟨c.val + 1, hcr1⟩ : Fin r) ≤ j := Fin.mk_le_mk.mpr <| by
            have : ¬ j.val < c.val + 1 := by simpa [S₀] using hj
            omega
          linarith [ha_anti hjl]
        · linarith [Finset.le_sup' a hmem]
      · have hSc : ¬ S₀ᶜ.Nonempty := fun ⟨j, hj⟩ ↦ by
          have : ¬ j.val < c.val + 1 := by simpa [S₀] using hj
          omega
        simp [hSc, paddedSeq, hcr1]
    have hS₀_val :
        gapWeight a S₀ = (c.val + 1 : ℝ) * (paddedSeq a c.val - paddedSeq a (c.val + 1)) := by
      simp only [gapWeight, hS₀_ne, ↓reduceDIte, hS₀_card, hS₀_inf, hS₀_sup,
        Nat.cast_add, Nat.cast_one]
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
    have hS₀_pos : 0 < gapWeight a S₀ := by
      rw [hS₀_val]; exact mul_pos (by positivity) (sub_pos.mpr hlt)
    dsimp [gapLevelSum]
    rw [Finset.sum_eq_single S₀]
    · exact hS₀_val
    · intro S hS hne
      have hScard : S.card = S₀.card := by rw [(Finset.mem_filter.mp hS).2, hS₀_card]
      exact (gapWeight_eq_zero_or_eq_zero_of_same_card a hScard hne).resolve_right hS₀_pos.ne'
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀_card⟩) hnot

private lemma sum_gapLevelSum_eq_one_of_antitone {m r : ℕ} {a : Fin r → ℝ}
    (ha_anti : Antitone a) (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : Fin r, a i = 1)
    (ha_supp : {i : Fin r | 0 < a i}.ncard ≤ m + 1) :
    ∑ c : Fin (m + 1), gapLevelSum m a c = 1 := by
  have hy_nn := paddedSeq_nonneg ha_nonneg
  have hy_anti := antitone_paddedSeq ha_anti ha_nonneg
  have hy_last : paddedSeq a (m + 1) = 0 := paddedSeq_last_eq_zero ha_anti ha_nonneg ha_supp
  have hy_sum : ∑ c : Fin (m + 1), paddedSeq a c.val = 1 := by
    rw [← ha_sum]
    have h1 : ∑ c : Fin (m + 1), paddedSeq a c.val =
        ∑ k ∈ Finset.range (m + 1), paddedSeq a k :=
      Fin.sum_univ_eq_sum_range (paddedSeq a) (m + 1)
    have ha_range : ∑ i : Fin r, a i = ∑ k ∈ Finset.range r, paddedSeq a k := by
      have hfin : ∑ i : Fin r, a i = ∑ i : Fin r, paddedSeq a i.val :=
        Finset.sum_congr rfl fun i _ ↦ by simp [paddedSeq, i.isLt]
      rw [hfin, Fin.sum_univ_eq_sum_range]
    rw [h1, ha_range]
    rcases le_or_gt r (m + 1) with hle | hgt
    · refine (Finset.sum_subset (Finset.range_mono hle) fun k _ hk ↦ ?_).symm
      simp [paddedSeq, Finset.mem_range.not.mp hk]
    · refine Finset.sum_subset (Finset.range_mono hgt.le) fun k _ hk ↦ ?_
      have hge : m + 1 ≤ k := Nat.le_of_not_lt (fun h ↦ hk (Finset.mem_range.mpr h))
      exact le_antisymm ((hy_anti hge).trans_eq hy_last) (hy_nn k)
  simp_rw [gapLevelSum_eq_weighted_diff_of_antitone ha_anti ha_nonneg]
  rw [sum_weighted_diffs (paddedSeq a) (m + 1), hy_sum, hy_last, mul_zero, sub_zero]

private lemma sum_gapLevelSum_eq_one {m r : ℕ} {a : Fin r → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_sum : ∑ i : Fin r, a i = 1)
    (ha_supp : {i : Fin r | 0 < a i}.ncard ≤ m + 1) :
    ∑ c : Fin (m + 1), gapLevelSum m a c = 1 := by
  let σ : Equiv.Perm (Fin r) := Tuple.sortDesc a
  have hanti : Antitone (a ∘ σ) := Tuple.antitone_sortDesc a
  have hsum : ∑ i : Fin r, (a ∘ σ) i = 1 := by rw [← ha_sum]; exact Equiv.sum_comp σ a
  have hsupp : {i : Fin r | 0 < (a ∘ σ) i}.ncard ≤ m + 1 := by
    have himg : σ '' {i : Fin r | 0 < (a ∘ σ) i} = {j : Fin r | 0 < a j} := by
      ext j; simp only [mem_image, mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi,
        fun hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩⟩
    rw [← Set.ncard_image_of_injective _ σ.injective, himg]; exact ha_supp
  calc ∑ c : Fin (m + 1), gapLevelSum m a c
      = ∑ c : Fin (m + 1), gapLevelSum m (a ∘ σ) c :=
        Finset.sum_congr rfl fun c _ ↦ (gapLevelSum_comp_perm m a σ c).symm
    _ = 1 := sum_gapLevelSum_eq_one_of_antitone hanti (fun i ↦ ha_nonneg (σ i)) hsum hsupp

end GapWeightPartition

section OstrandColoringTheorem

namespace Metric

variable {X : Type*} [PseudoMetricSpace X]

private lemma hasCoveringDimLT_of_hasOstrandColoring [CompactSpace X] {n : ℕ}
    (hX : HasOstrandColoring X n) : HasCoveringDimLT X n := by
  rw [Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover]
  intro δ hδ
  have hδ4 : 0 < δ / 4 := by linarith
  obtain ⟨C, hCfin, hCdisj, hCprop, hCcov⟩ := hX (δ / 4) hδ4 0
  let S : Fin n → Finset (Set X) := fun c ↦ (hCfin c).toFinset
  let m : Fin n → ℕ := fun c ↦ (S c).card
  let e : ∀ c : Fin n, S c ≃ Fin (m c) := fun c ↦ (S c).equivFin
  let A : ∀ c : Fin n, Fin (m c) → Set X := fun c i ↦ ((e c).symm i).val
  have hA_mem : ∀ c i, A c i ∈ C c := fun c i ↦ (hCfin c).mem_toFinset.mp ((e c).symm i).property
  have hex_W : ∀ c : Fin n, ∃ W : Fin (m c) → Set X,
      (∀ i, IsOpen (W i)) ∧
      (∀ i, A c i ⊆ W i ∧ W i ⊆ Metric.thickening (δ / 4) (A c i)) ∧
      Pairwise (Disjoint on W) := fun c ↦ by
    have hsep : ∀ i j : Fin (m c), i ≠ j → Disjoint (closure (A c i)) (A c j) :=
      fun i j hij ↦ by
        rw [(hCprop c (A c i) (hA_mem c i)).1.closure_eq]
        refine hCdisj c (hA_mem c i) (hA_mem c j) fun hEq ↦ hij ?_
        exact (e c).symm.injective (Subtype.ext hEq)
    exact exists_pairwiseDisjoint_isOpen_of_disjoint_closure_left
      (fun i ↦ Metric.self_subset_thickening hδ4 (A c i))
      (fun _ ↦ Metric.isOpen_thickening) hsep
  choose W hWo hWsub hWdisj using hex_W
  let eqv := Fintype.equivFin (Σ c : Fin n, Fin (m c))
  let r : ℕ := Fintype.card (Σ c : Fin n, Fin (m c))
  let V : Fin r → Set X := fun idx ↦ W (eqv.symm idx).1 (eqv.symm idx).2
  refine ⟨r, V, fun idx ↦ hWo (eqv.symm idx).1 (eqv.symm idx).2,
    eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_, fun idx x hx y hy ↦ ?_⟩
  · have hne : ({c : Fin (n + 0) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + 0))).Nonempty :=
      (Set.ncard_pos (toFinite _)).mp (by have := hCcov x; omega)
    obtain ⟨c, F, hFC, hxF⟩ := hne
    let i : Fin (m c) := e c ⟨F, (hCfin c).mem_toFinset.mpr hFC⟩
    refine mem_iUnion.mpr ⟨eqv ⟨c, i⟩, ?_⟩
    have hAi : A c i = F := by simp [A, i]
    have hxW : x ∈ W c i := (hWsub c i).1 (hAi.symm ▸ hxF)
    change x ∈ W (eqv.symm (eqv ⟨c, i⟩)).1 (eqv.symm (eqv ⟨c, i⟩)).2
    rw [eqv.symm_apply_apply]
    exact hxW
  · let proj : Fin r → Fin n := fun idx ↦ (eqv.symm idx).1
    have hsub : proj '' {idx : Fin r | x ∈ V idx} ⊆ univ := subset_univ _
    have hinj : Set.InjOn proj {idx : Fin r | x ∈ V idx} := by
      intro idx₁ h₁ idx₂ h₂ hproj
      have h1' : x ∈ W (eqv.symm idx₁).1 (eqv.symm idx₁).2 := h₁
      have h2' : x ∈ W (eqv.symm idx₂).1 (eqv.symm idx₂).2 := h₂
      have hc' : (eqv.symm idx₁).1 = (eqv.symm idx₂).1 := hproj
      have hp : eqv.symm idx₁ = eqv.symm idx₂ := by
        revert h1' h2' hc'
        generalize eqv.symm idx₁ = p₁, eqv.symm idx₂ = p₂
        rcases p₁ with ⟨c₁, i₁⟩
        rcases p₂ with ⟨c₂, i₂⟩
        intro h1' h2' hc
        dsimp only at h1' h2' hc
        subst hc
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.mp (hWdisj c₁ hne) h1' h2'
        subst hi
        rfl
      exact eqv.symm.injective hp
    calc {idx : Fin r | x ∈ V idx}.ncard
        = (proj '' {idx : Fin r | x ∈ V idx}).ncard := hinj.ncard_image.symm
      _ ≤ (univ : Set (Fin n)).ncard := Set.ncard_le_ncard hsub
      _ = n := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · let c := (eqv.symm idx).1
    let i := (eqv.symm idx).2
    obtain ⟨a, haA, hxa⟩ := Metric.mem_thickening_iff.mp ((hWsub c i).2 hx)
    obtain ⟨b, hbA, hyb⟩ := Metric.mem_thickening_iff.mp ((hWsub c i).2 hy)
    have hd := hCprop c (A c i) (hA_mem c i)
    have hab : dist a b ≤ δ / 4 := (Metric.dist_le_diam_of_mem hd.2.1 haA hbA).trans hd.2.2
    have h1 := dist_triangle x a y
    have h2 := dist_triangle a b y
    rw [dist_comm b y] at h2
    linarith

private lemma exists_pos_coord_on_brick {X : Type*} {m : ℕ} {t : Fin (m + 1) → X → ℝ}
    (ht_sum : ∀ x, ∑ c : Fin (m + 1), t c x = 1) {B : Set (Fin m → ℝ)}
    (hB_diam : ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ j : Fin m,
      |y₁ j - y₂ j| < 1 / ((m + 1 : ℝ) ^ 2))
    (hne : ((fun x j ↦ t j.castSucc x) ⁻¹' B).Nonempty) :
    ∃ c₀ : Fin (m + 1), ∀ x ∈ (fun x j ↦ t j.castSucc x) ⁻¹' B, 0 < t c₀ x := by
  let τ : X → Fin m → ℝ := fun x j ↦ t j.castSucc x
  let η : ℝ := 1 / ((m + 1 : ℝ) ^ 2)
  obtain ⟨x₀, hx₀⟩ := hne
  have hex_ge : ∃ c₀ : Fin (m + 1), 1 / (m + 1 : ℝ) ≤ t c₀ x₀ := by
    by_contra! hlt
    have hsum_lt : ∑ c : Fin (m + 1), t c x₀ < ∑ _ : Fin (m + 1), (1 / (m + 1 : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ hlt c
    have hrhs : ∑ _ : Fin (m + 1), (1 / (m + 1 : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith [ht_sum x₀]
  obtain ⟨c₀, hc₀⟩ := hex_ge
  refine ⟨c₀, fun x hx ↦ ?_⟩
  have hdiff : |t c₀ x - t c₀ x₀| < 1 / (m + 1 : ℝ) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) c₀
    · have hlast (z : X) : t (Fin.last m) z = 1 - ∑ j : Fin m, τ z j := by
        have := ht_sum z; rw [Fin.sum_univ_castSucc] at this; linarith
      rw [hlast x, hlast x₀]
      have hsub : (1 - ∑ j : Fin m, τ x j) - (1 - ∑ j : Fin m, τ x₀ j) =
          ∑ j : Fin m, (τ x₀ j - τ x j) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub]
      have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      calc |∑ j : Fin m, (τ x₀ j - τ x j)|
          ≤ ∑ j : Fin m, |τ x₀ j - τ x j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, η :=
            Finset.sum_le_sum fun j _ ↦ (hB_diam (τ x₀) hx₀ (τ x) hx j).le
        _ = (m : ℝ) / ((m + 1 : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [η]; ring
        _ < (m + 1 : ℝ) / ((m + 1 : ℝ) ^ 2) :=
            div_lt_div_of_pos_right (lt_add_one (m : ℝ)) (sq_pos_of_pos hm1)
        _ = 1 / (m + 1 : ℝ) := by field_simp
    · have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by
        linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      have hη_le : η ≤ 1 / (m + 1 : ℝ) := by
        dsimp [η]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact (hB_diam (τ x) hx (τ x₀) hx₀ j).trans_le hη_le
  linarith [(abs_lt.mp hdiff).1]

private lemma hasOstrandColoring_succ_of_hasCoveringDimLT [CompactSpace X] {m : ℕ}
    (hX : HasCoveringDimLT X (m + 1)) : HasOstrandColoring X (m + 1) := by
  classical
  intro ε hε k
  obtain ⟨r, V, hVo, hVc, hVcard, hVdist⟩ :=
    Metric.hasCoveringDimLT_iff_forall_pos_exists_isOpen_cover.mp hX ε hε
  let φ : Fin r → X → ℝ := fun i x ↦ Metric.openCoverPartition V i x
  have hφ_cont : ∀ i, Continuous (φ i) := fun i ↦
    Metric.continuous_openCoverPartition hVo hVc i
  have hφ_nn : ∀ i x, 0 ≤ φ i x := fun i x ↦ Metric.openCoverPartition_nonneg V i x
  have hφ_pos : ∀ i x, 0 < φ i x ↔ x ∈ V i := fun i x ↦
    Metric.openCoverPartition_pos_iff hVo hVc
  let μ : Finset (Fin r) → X → ℝ := fun S x ↦ gapWeight (fun i ↦ φ i x) S
  let t : Fin (m + 1) → X → ℝ := fun c x ↦ gapLevelSum m (fun i ↦ φ i x) c
  have hμ_cont : ∀ S, Continuous (μ S) := fun S ↦ continuous_gapWeight hφ_cont S
  have ht_cont : ∀ c, Continuous (t c) := fun c ↦ continuous_gapLevelSum hφ_cont c
  have ht_nn : ∀ c x, 0 ≤ t c x := fun c x ↦ gapLevelSum_nonneg m (fun i ↦ φ i x) c
  have ht_sum : ∀ x, ∑ c : Fin (m + 1), t c x = 1 := fun x ↦ by
    refine sum_gapLevelSum_eq_one (fun i ↦ hφ_nn i x)
      (Metric.sum_openCoverPartition hVo hVc x) ?_
    have hset : {i : Fin r | 0 < φ i x} = {i : Fin r | x ∈ V i} :=
      Set.ext fun i ↦ hφ_pos i x
    rw [hset]; exact hVcard x
  let τ : X → Fin m → ℝ := fun x j ↦ t j.castSucc x
  have hτ_cont : Continuous τ := continuous_pi fun j ↦ ht_cont j.castSucc
  have hτ_mem : ∀ x, τ x ∈ Icc (0 : Fin m → ℝ) 1 := fun x ↦
    ⟨fun j ↦ ht_nn j.castSucc x, fun j ↦
      (Finset.single_le_sum (fun c _ ↦ ht_nn c x)
        (Finset.mem_univ j.castSucc)).trans_eq (ht_sum x)⟩
  let η : ℝ := 1 / ((m + 1 : ℝ) ^ 2)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C_box, hBox_fin, hBox_disj, hBox_prop, hBox_cov⟩ :=
    exists_unitCube_brick_coloring m k hη
  let cChoice (B : Set (Fin m → ℝ)) : Fin (m + 1) :=
    if h : ∃ c₀ : Fin (m + 1), ∀ x ∈ τ ⁻¹' B, 0 < t c₀ x then h.choose else 0
  have hcChoice_pos : ∀ (B : Set (Fin m → ℝ)),
      (∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ j : Fin m, |y₁ j - y₂ j| < η) →
      (τ ⁻¹' B).Nonempty → ∀ x ∈ τ ⁻¹' B, 0 < t (cChoice B) x :=
    fun B hdiam hne ↦ by
      have hex : ∃ c₀ : Fin (m + 1), ∀ x ∈ τ ⁻¹' B, 0 < t c₀ x :=
        exists_pos_coord_on_brick ht_sum hdiam hne
      have hc_eq : cChoice B = hex.choose := by simp only [cChoice, hex, ↓reduceDIte]
      rw [hc_eq]
      exact hex.choose_spec
  let piece (B : Set (Fin m → ℝ)) (S : Finset (Fin r)) : Set X :=
    τ ⁻¹' B ∩ {x : X | μ S x = t (cChoice B) x}
  let levelSets (c : Fin (m + 1)) : Set (Finset (Fin r)) :=
    {S : Finset (Fin r) | S.card = c.val + 1}
  let C (p : Fin (m + 1 + k)) : Set (Set X) :=
    ⋃ B ∈ C_box p, if (τ ⁻¹' B).Nonempty then piece B '' levelSets (cChoice B) else ∅
  refine ⟨C, fun p ↦ ?_, fun p F₁ hF₁ F₂ hF₂ hne ↦ ?_,
    fun p F hF ↦ ?_, fun x ↦ ?_⟩
  · refine (hBox_fin p).biUnion fun B _ ↦ ?_
    split_ifs
    · exact (toFinite _).image _
    · exact finite_empty
  · rcases mem_iUnion₂.mp hF₁ with ⟨B₁, hB₁, hF₁'⟩
    rcases mem_iUnion₂.mp hF₂ with ⟨B₂, hB₂, hF₂'⟩
    by_cases hne₁ : (τ ⁻¹' B₁).Nonempty
    · simp only [hne₁, ↓reduceIte] at hF₁'
      by_cases hne₂ : (τ ⁻¹' B₂).Nonempty
      · simp only [hne₂, ↓reduceIte] at hF₂'
        rcases hF₁' with ⟨S₁, hS₁, rfl⟩
        rcases hF₂' with ⟨S₂, hS₂, rfl⟩
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        by_cases hBeq : B₁ = B₂
        · subst hBeq
          have hSne : S₁ ≠ S₂ := fun h ↦ hne (congrArg _ h)
          have ht_pos : 0 < t (cChoice B₁) x :=
            hcChoice_pos B₁ (hBox_prop p B₁ hB₁).2.2 hne₁ x hx₁.1
          have h1pos : 0 < μ S₁ x := hx₁.2.symm ▸ ht_pos
          have h2pos : 0 < μ S₂ x := hx₂.2.symm ▸ ht_pos
          have hcard : S₁.card = S₂.card := by
            have h1 : S₁.card = (cChoice B₁).val + 1 := hS₁
            have h2 : S₂.card = (cChoice B₁).val + 1 := hS₂
            omega
          rcases gapWeight_eq_zero_or_eq_zero_of_same_card (fun i ↦ φ i x) hcard hSne with
            h0 | h0
          · exact h1pos.ne' h0
          · exact h2pos.ne' h0
        · exact Set.disjoint_left.mp (hBox_disj p hB₁ hB₂ hBeq) hx₁.1 hx₂.1
      · simp only [hne₂, ↓reduceIte] at hF₂'
        exact False.elim hF₂'
    · simp only [hne₁, ↓reduceIte] at hF₁'
      exact False.elim hF₁'
  · rcases mem_iUnion₂.mp hF with ⟨B, hB, hF'⟩
    by_cases hneB : (τ ⁻¹' B).Nonempty
    · simp only [hneB, ↓reduceIte] at hF'
      rcases hF' with ⟨S, hS, rfl⟩
      refine ⟨((hBox_prop p B hB).1.preimage hτ_cont).inter
          (isClosed_eq (hμ_cont S) (ht_cont (cChoice B))),
        isCompact_univ.isBounded.subset (subset_univ _),
        Metric.diam_le_of_forall_dist_le hε.le fun x hx y hy ↦ ?_⟩
      have hS_ne : S.Nonempty :=
        Finset.card_pos.mp (by change S.card = (cChoice B).val + 1 at hS; omega)
      obtain ⟨i₀, hi₀S⟩ := hS_ne
      have hx_pos : 0 < μ S x := hx.2.symm ▸ hcChoice_pos B (hBox_prop p B hB).2.2 hneB x hx.1
      have hy_pos : 0 < μ S y := hy.2.symm ▸ hcChoice_pos B (hBox_prop p B hB).2.2 hneB y hy.1
      have hxV : x ∈ V i₀ :=
        (hφ_pos i₀ x).mp (gapWeight_pos_imp_mem_pos (fun i ↦ hφ_nn i x) hx_pos hi₀S)
      have hyV : y ∈ V i₀ :=
        (hφ_pos i₀ y).mp (gapWeight_pos_imp_mem_pos (fun i ↦ hφ_nn i y) hy_pos hi₀S)
      exact (hVdist i₀ x hxV y hyV).le
    · simp only [hneB, ↓reduceIte] at hF'
      exact False.elim hF'
  · refine (hBox_cov (τ x) (hτ_mem x)).trans (Set.ncard_le_ncard fun p ⟨B, hB, hτB⟩ ↦ ?_)
    have hneB : (τ ⁻¹' B).Nonempty := ⟨x, hτB⟩
    have ht_pos : 0 < t (cChoice B) x := hcChoice_pos B (hBox_prop p B hB).2.2 hneB x hτB
    have hex_S : ∃ S ∈ Finset.univ.filter
        (fun S : Finset (Fin r) ↦ S.card = (cChoice B).val + 1), 0 < μ S x := by
      by_contra! hle
      have h0 : t (cChoice B) x = 0 :=
        Finset.sum_eq_zero fun S hS ↦ le_antisymm (hle S hS) (gapWeight_nonneg _ S)
      exact ht_pos.ne' h0
    obtain ⟨S₁, hS₁_mem, hS₁_pos⟩ := hex_S
    have hS₁_card : S₁.card = (cChoice B).val + 1 := (Finset.mem_filter.mp hS₁_mem).2
    have hμ_eq : μ S₁ x = t (cChoice B) x := by
      symm
      refine Finset.sum_eq_single S₁ (fun S₂ hS₂ hne ↦ ?_)
        (fun hnot ↦ absurd hS₁_mem hnot)
      have hcard : S₂.card = S₁.card := by rw [(Finset.mem_filter.mp hS₂).2, hS₁_card]
      exact (gapWeight_eq_zero_or_eq_zero_of_same_card (fun i ↦ φ i x) hcard hne).resolve_right
        hS₁_pos.ne'
    refine ⟨piece B S₁, mem_iUnion₂.mpr ⟨B, hB, ?_⟩, hτB, hμ_eq⟩
    simp only [hneB, ↓reduceIte]
    exact ⟨S₁, hS₁_card, rfl⟩

/-- **Ostrand's coloring theorem** (`HasCoveringDimLT` form): a compact pseudometric space $X$
satisfies `HasCoveringDimLT X n` if and only if `Metric.HasOstrandColoring X n` holds. -/
theorem hasCoveringDimLT_iff_hasOstrandColoring [CompactSpace X] {n : ℕ} :
    HasCoveringDimLT X n ↔ HasOstrandColoring X n := by
  refine ⟨fun hX ↦ ?_, hasCoveringDimLT_of_hasOstrandColoring⟩
  cases n with
  | zero => exact hasOstrandColoring_zero_iff.mpr (hasCoveringDimLT_zero_iff.mp hX)
  | succ m => exact hasOstrandColoring_succ_of_hasCoveringDimLT hX

/-- **Ostrand's coloring theorem** (`HasCoveringDimLE` form): a compact pseudometric space $X$
satisfies `HasCoveringDimLE X n` if and only if `Metric.HasOstrandColoring X (n + 1)` holds. -/
theorem hasCoveringDimLE_iff_hasOstrandColoring [CompactSpace X] {n : ℕ} :
    HasCoveringDimLE X n ↔ HasOstrandColoring X (n + 1) :=
  hasCoveringDimLT_iff_hasOstrandColoring

/-- **Ostrand's coloring theorem** (`coveringDim < n` form). -/
theorem coveringDim_lt_iff_hasOstrandColoring [CompactSpace X] {n : ℕ} :
    coveringDim X < n ↔ HasOstrandColoring X n :=
  coveringDim_lt_iff.trans hasCoveringDimLT_iff_hasOstrandColoring

/-- **Ostrand's coloring theorem** (`coveringDim ≤ n` form). -/
theorem coveringDim_le_iff_hasOstrandColoring [CompactSpace X] {n : ℕ} :
    coveringDim X ≤ n ↔ HasOstrandColoring X (n + 1) :=
  coveringDim_le_iff.trans hasCoveringDimLE_iff_hasOstrandColoring

/-- **Ostrand's coloring theorem** (`Finset` strict-diameter form): a compact pseudometric space
$X$ satisfies `HasCoveringDimLT X n` iff for every $\varepsilon > 0$ and every $k \in \mathbb{N}$
there exist $n + k$ finite sets `C c : Finset (Set X)` of pairwise disjoint closed bounded subsets
of diameter strictly less than $\varepsilon$ covering every point of $X$ at least $k + 1$ times. -/
theorem hasCoveringDimLT_iff_forall_pos_exists_finset_ostrand [CompactSpace X] {n : ℕ} :
    HasCoveringDimLT X n ↔
      ∀ ε > 0, ∀ k : ℕ, ∃ C : Fin (n + k) → Finset (Set X),
        (∀ c, (C c : Set (Set X)).Pairwise Disjoint) ∧
        (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F < ε) ∧
        ∀ x : X, k + 1 ≤
          ({c : Fin (n + k) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + k))).ncard := by
  rw [hasCoveringDimLT_iff_hasOstrandColoring]
  refine ⟨fun hX ε hε k ↦ ?_, fun hX ε hε k ↦ ?_⟩
  · obtain ⟨C, hCfin, hCdisj, hCprop, hCcov⟩ := hX (ε / 2) (half_pos hε) k
    refine ⟨fun c ↦ (hCfin c).toFinset, fun c ↦ by simpa using hCdisj c,
      fun c F hF ↦ ?_, fun x ↦ ?_⟩
    · have hFC : F ∈ C c := (hCfin c).mem_toFinset.mp hF
      obtain ⟨hFcl, hFbdd, hFdiam⟩ := hCprop c F hFC
      exact ⟨hFcl, hFbdd, hFdiam.trans_lt (half_lt_self hε)⟩
    · simpa [Set.Finite.mem_toFinset] using hCcov x
  · obtain ⟨C, hCdisj, hCprop, hCcov⟩ := hX ε hε k
    exact ⟨fun c ↦ (C c : Set (Set X)), fun c ↦ (C c).finite_toSet, hCdisj, fun c F hF ↦
      let ⟨hFcl, hFbdd, hFdiam⟩ := hCprop c F hF
      ⟨hFcl, hFbdd, hFdiam.le⟩, hCcov⟩

/-- Strict-diameter `Finset` extraction from `HasCoveringDimLT` on a compact pseudometric space. -/
theorem _root_.HasCoveringDimLT.exists_finset_ostrand_diam_lt [CompactSpace X] {n : ℕ}
    (hX : HasCoveringDimLT X n) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : Fin (n + k) → Finset (Set X),
      (∀ c, (C c : Set (Set X)).Pairwise Disjoint) ∧
      (∀ c, ∀ F ∈ C c, IsClosed F ∧ Bornology.IsBounded F ∧ Metric.diam F < ε) ∧
      ∀ x : X, k + 1 ≤ ({c : Fin (n + k) | ∃ F ∈ C c, x ∈ F} : Set (Fin (n + k))).ncard :=
  hasCoveringDimLT_iff_forall_pos_exists_finset_ostrand.mp hX ε hε k

private def unitIntervalHomeomorphUnitCubeOne :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : Fin 1 → ℝ) 1 where
  toFun t := ⟨fun _ ↦ t.val, fun _ ↦ t.property.1, fun _ ↦ t.property.2⟩
  invFun y := ⟨y.val 0, y.property.1 0, y.property.2 0⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  continuous_toFun := (continuous_pi fun _ ↦ continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _

/-- Positive `[Nontrivial]` witness: the compact unit interval `[0, 1]` satisfies
`Metric.HasOstrandColoring (Icc (0 : ℝ) 1) 2`. -/
theorem hasOstrandColoring_unitInterval_two : HasOstrandColoring (Icc (0 : ℝ) 1) 2 :=
  hasCoveringDimLT_iff_hasOstrandColoring.mp <|
    (unitIntervalHomeomorphUnitCubeOne.hasCoveringDimLT 2).mpr (hasCoveringDimLE_unitCube_pi 1)

/-- Negative `[Nontrivial]` witness: the compact unit interval `[0, 1]` does not satisfy
`Metric.HasOstrandColoring (Icc (0 : ℝ) 1) 1`. -/
theorem not_hasOstrandColoring_unitInterval_one : ¬ HasOstrandColoring (Icc (0 : ℝ) 1) 1 :=
  hasCoveringDimLT_iff_hasOstrandColoring.not.mp fun h ↦
    not_hasCoveringDimLT_unitCube_pi 1
      ((unitIntervalHomeomorphUnitCubeOne.hasCoveringDimLT 1).mp h)

end Metric

end OstrandColoringTheorem
