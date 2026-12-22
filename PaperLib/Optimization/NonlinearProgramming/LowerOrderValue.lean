module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lower Order-Value Optimization: Ordered Sums, Combinatorial Equivalence, and Criticality

Foundational definitions and properties of Lower Order-Value Optimization (LOVO) problems over
finite residual families `R : ι → E → ℝ` on normed and inner-product spaces:

1. **Order-value and combinatorial objectives**: `Optimization.orderValueSum` (the sum of the
   `min p (Fintype.card ι)` smallest residual values via `TauCeti.orderStatistic`),
   `Optimization.subsetValueSum`, `Optimization.lovoCombValue` (minimum over all `p`-element
   subsets `Finset.powersetCard p Finset.univ`), and the exact equivalence
   `Optimization.orderValueSum_eq_lovoCombValue` (`p ≤ Fintype.card ι`).
2. **Monotonicity, continuity, and level sets**: `Optimization.orderValueSum_mono_of_nonneg`,
   `Optimization.continuous_lovoCombObj`, `Optimization.continuous_lovoObj`,
   `Optimization.lovoLevelSet`, closedness (`Optimization.isClosed_lovoLevelSet`), and compactness
   from boundedness in proper spaces (`Optimization.isCompact_lovoLevelSet`).
3. **Minimal active sets and stationarity**: `Optimization.lovoMinimalSet`, nonemptiness,
   `Optimization.IsLovoWeaklyCritical`, `Optimization.IsLovoStronglyCritical`, and strong-to-weak
   stationarity implication.
4. **Non-vacuity and sharpness witnesses**: non-differentiability of `lovoObj` for smooth
   residuals, strict separation between weak and strong criticality, and failure of monotonicity in
   `p` when residuals take negative values.

## Main declarations

- `Optimization.orderValueSum`, `Optimization.lovoCombValue`,
  `Optimization.orderValueSum_eq_lovoCombValue`, `Optimization.orderValueSum_mono_of_nonneg`.
- `Optimization.lovoObj`, `Optimization.lovoCombObj`, `Optimization.lovoObj_eq_lovoCombObj`,
  `Optimization.continuous_lovoCombObj`, `Optimization.continuous_lovoObj`.
- `Optimization.lovoLevelSet`, `Optimization.isClosed_lovoLevelSet`,
  `Optimization.isCompact_lovoLevelSet`.
- `Optimization.lovoMinimalSet`, `Optimization.lovoMinimalSet_nonempty`,
  `Optimization.IsLovoWeaklyCritical`, `Optimization.IsLovoStronglyCritical`,
  `Optimization.IsLovoStronglyCritical.isLovoWeaklyCritical`.

## References

* E. V. Castelani, R. Lopes, W. V. I. Shirabayashi, F. N. C. Sobral, *A robust method based on
  LOVO functions for solving least squares problems*, arXiv:1911.13078 (2019) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Ordered Residual Sums and Combinatorial LOVO Equivalence -/

section SubsetSum

variable {ι : Type*}

/-- Total sum of `v` over a finite subset `C : Finset ι`. -/
def subsetValueSum (v : ι → ℝ) (C : Finset ι) : ℝ := ∑ i ∈ C, v i

/-- Definitional formula for `Optimization.subsetValueSum`. -/
theorem subsetValueSum_def (v : ι → ℝ) (C : Finset ι) :
    subsetValueSum v C = ∑ i ∈ C, v i := by rfl

@[simp, grind =]
theorem subsetValueSum_empty (v : ι → ℝ) : subsetValueSum v ∅ = 0 := by
  simp [subsetValueSum_def]

@[simp, grind =]
theorem subsetValueSum_univ [Fintype ι] (v : ι → ℝ) :
    subsetValueSum v Finset.univ = ∑ i : ι, v i := by
  simp [subsetValueSum_def]

end SubsetSum

section DiscreteOrderValue

variable {ι : Type*} [Fintype ι]

/-- Sum of the `min p (Fintype.card ι)` smallest entries of a finite real family `v : ι → ℝ`,
evaluated using `TauCeti.orderStatistic` on `v ∘ (Fintype.equivFin ι).symm`. -/
noncomputable def orderValueSum (v : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ k : Fin (min p (Fintype.card ι)),
    TauCeti.orderStatistic (Fin.castLE (min_le_right p (Fintype.card ι)) k)
      (v ∘ (Fintype.equivFin ι).symm)

/-- Definitional formula for `Optimization.orderValueSum`. -/
theorem orderValueSum_def (v : ι → ℝ) (p : ℕ) :
    orderValueSum v p =
      ∑ k : Fin (min p (Fintype.card ι)),
        TauCeti.orderStatistic (Fin.castLE (min_le_right p (Fintype.card ι)) k)
          (v ∘ (Fintype.equivFin ι).symm) := by rfl

/-- When `p = 0`, `Optimization.orderValueSum v 0 = 0`. -/
@[simp, grind =]
theorem orderValueSum_zero (v : ι → ℝ) : orderValueSum v 0 = 0 := by
  simp [orderValueSum_def]

/-- When `p ≤ Fintype.card ι`, `orderValueSum v p` sums the first `p` order statistics. -/
theorem orderValueSum_of_le (v : ι → ℝ) {p : ℕ} (hp : p ≤ Fintype.card ι) :
    orderValueSum v p =
      ∑ k : Fin p,
        TauCeti.orderStatistic (Fin.castLE hp k) (v ∘ (Fintype.equivFin ι).symm) := by
  rw [orderValueSum_def]
  have hm : min p (Fintype.card ι) = p := min_eq_left hp
  refine Finset.sum_bij (fun k _ ↦ Fin.cast hm k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ ↦ ⟨Fin.cast hm.symm b, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun a _ ↦ ?_)
  congr 1

/-- When `Fintype.card ι ≤ p`, `orderValueSum v p` equals the total sum `∑ i : ι, v i`. -/
theorem orderValueSum_of_card_le (v : ι → ℝ) {p : ℕ} (hp : Fintype.card ι ≤ p) :
    orderValueSum v p = ∑ i : ι, v i := by
  rw [orderValueSum_def]
  have hm : min p (Fintype.card ι) = Fintype.card ι := min_eq_right hp
  have hcast :
      (∑ k : Fin (min p (Fintype.card ι)),
        TauCeti.orderStatistic (Fin.castLE (min_le_right p (Fintype.card ι)) k)
          (v ∘ (Fintype.equivFin ι).symm)) =
        ∑ k : Fin (Fintype.card ι),
          TauCeti.orderStatistic k (v ∘ (Fintype.equivFin ι).symm) := by
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hm k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨Fin.cast hm.symm b, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun a _ ↦ ?_)
    congr 1
  rw [hcast]
  simp_rw [TauCeti.orderStatistic_def]
  set e := (Fintype.equivFin ι).symm
  set w := v ∘ e
  calc
    ∑ k : Fin (Fintype.card ι), w (Tuple.sort w k)
        = ∑ j : Fin (Fintype.card ι), w j :=
          Equiv.sum_comp (Tuple.sort w) w
    _ = ∑ i : ι, v i := Equiv.sum_comp e v

/-- Combinatorial LOVO value: minimum of `subsetValueSum v C` over all `p`-element subsets
`C ∈ (Finset.univ : Finset ι).powersetCard p` when `p ≤ Fintype.card ι`, guarded by `0`
otherwise. -/
noncomputable def lovoCombValue (v : ι → ℝ) (p : ℕ) : ℝ :=
  if h : p ≤ Fintype.card ι then
    ((Finset.univ : Finset ι).powersetCard p).inf'
      (Finset.powersetCard_nonempty.mpr (by simpa using h))
      (subsetValueSum v)
  else 0

/-- Definitional formula for `Optimization.lovoCombValue`. -/
theorem lovoCombValue_def (v : ι → ℝ) (p : ℕ) :
    lovoCombValue v p =
      if h : p ≤ Fintype.card ι then
        ((Finset.univ : Finset ι).powersetCard p).inf'
          (Finset.powersetCard_nonempty.mpr (by simpa using h))
          (subsetValueSum v)
      else 0 := by rfl

/-- When `p = 0`, `Optimization.lovoCombValue v 0 = 0`. -/
@[simp, grind =]
theorem lovoCombValue_zero (v : ι → ℝ) : lovoCombValue v 0 = 0 := by
  simp [lovoCombValue_def]

/-- When `p > Fintype.card ι`, `Optimization.lovoCombValue v p = 0`. -/
theorem lovoCombValue_of_card_lt (v : ι → ℝ) {p : ℕ} (hp : Fintype.card ι < p) :
    lovoCombValue v p = 0 := by
  rw [lovoCombValue_def]
  split_ifs with h
  · exact absurd h (not_le.mpr hp)
  · rfl

/-- When `p ≤ Fintype.card ι`, `lovoCombValue v p ≤ subsetValueSum v C` for every `p`-subset `C`. -/
theorem lovoCombValue_le_subsetValueSum (v : ι → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card ι) {C : Finset ι} (hC : C ∈ (Finset.univ : Finset ι).powersetCard p) :
    lovoCombValue v p ≤ subsetValueSum v C := by
  rw [lovoCombValue_def]
  simp only [hp, ↓reduceDIte]
  exact Finset.inf'_le _ hC

/-- When `p ≤ Fintype.card ι`, there exists a `p`-element subset attaining `lovoCombValue v p`. -/
theorem exists_mem_powersetCard_eq_lovoCombValue (v : ι → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card ι) :
    ∃ C ∈ (Finset.univ : Finset ι).powersetCard p, subsetValueSum v C = lovoCombValue v p := by
  have hne : ((Finset.univ : Finset ι).powersetCard p).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hp)
  obtain ⟨C, hC, hmin⟩ := Finset.exists_mem_eq_inf' hne (subsetValueSum v)
  refine ⟨C, hC, ?_⟩
  rw [lovoCombValue_def]
  simp only [hp, ↓reduceDIte]
  exact hmin.symm

/-- **Combinatorial LOVO equivalence**: for `p ≤ Fintype.card ι`, the sum of the `p` smallest
entries `orderValueSum v p` equals the minimum `p`-subset sum `lovoCombValue v p`. -/
theorem orderValueSum_eq_lovoCombValue (v : ι → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card ι) : orderValueSum v p = lovoCombValue v p := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w : Fin (Fintype.card ι) → ℝ := v ∘ e
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort w
  let ιp : Fin p ↪ ι :=
    ⟨fun k ↦ e (σ (Fin.castLE hp k)), fun k₁ k₂ h ↦ by
      have h1 : Fin.castLE hp k₁ = Fin.castLE hp k₂ := σ.injective (e.injective h)
      exact Fin.ext (by simpa using congrArg Fin.val h1)⟩
  let Cstar : Finset ι := Finset.univ.map ιp
  have hCstar_card : Cstar.card = p := by
    rw [Finset.card_map, Finset.card_fin]
  have hCstar_mem : Cstar ∈ (Finset.univ : Finset ι).powersetCard p :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCstar_card⟩
  have hsum_Cstar : subsetValueSum v Cstar = orderValueSum v p := by
    rw [subsetValueSum_def, Finset.sum_map, orderValueSum_of_le v hp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.orderStatistic_def]
    rfl
  have hle : lovoCombValue v p ≤ orderValueSum v p := by
    rw [← hsum_Cstar]
    exact lovoCombValue_le_subsetValueSum v hp hCstar_mem
  have hge : orderValueSum v p ≤ lovoCombValue v p := by
    rw [lovoCombValue_def]
    simp only [hp, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun C hC ↦ ?_
    have hC_card : C.card = p := (Finset.mem_powersetCard.mp hC).2
    rw [← hsum_Cstar, subsetValueSum_def, subsetValueSum_def]
    have hsplit1 : ∑ i ∈ Cstar, v i = (∑ i ∈ Cstar \ C, v i) + ∑ i ∈ Cstar ∩ C, v i := by
      rw [← Finset.sdiff_inter_self_left Cstar C, Finset.sum_sdiff Finset.inter_subset_left]
    have hsplit2 : ∑ i ∈ C, v i = (∑ i ∈ C \ Cstar, v i) + ∑ i ∈ Cstar ∩ C, v i := by
      rw [Finset.inter_comm Cstar C, ← Finset.sdiff_inter_self_left C Cstar,
        Finset.sum_sdiff Finset.inter_subset_left]
    rw [hsplit1, hsplit2]
    refine add_le_add ?_ le_rfl
    have hdiff_card : (Cstar \ C).card = (C \ Cstar).card := by
      have hc1 : (Cstar ∩ C).card + (Cstar \ C).card = p := by
        rw [Finset.card_inter_add_card_sdiff, hCstar_card]
      have hc2 : (Cstar ∩ C).card + (C \ Cstar).card = p := by
        rw [Finset.inter_comm, Finset.card_inter_add_card_sdiff, hC_card]
      omega
    by_cases hne : (Cstar \ C).Nonempty
    · have hne2 : (C \ Cstar).Nonempty :=
        Finset.card_pos.mp (by rw [← hdiff_card]; exact hne.card_pos)
      obtain ⟨i₀, hi₀, hi₀_max⟩ := (Cstar \ C).exists_max_image v hne
      have hi₀_Cstar : i₀ ∈ Cstar := (Finset.mem_sdiff.mp hi₀).1
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.mp hi₀_Cstar
      have hpair : ∀ j ∈ C \ Cstar, v i₀ ≤ v j := fun j hj ↦ by
        have hj_not : j ∉ Cstar := (Finset.mem_sdiff.mp hj).2
        let m : Fin (Fintype.card ι) := σ.symm (e.symm j)
        have hm_ge : p ≤ (m : ℕ) := by
          by_contra hm_lt
          have hlt : (m : ℕ) < p := not_le.mp hm_lt
          apply hj_not
          refine Finset.mem_map.mpr ⟨⟨m, hlt⟩, Finset.mem_univ _, ?_⟩
          have hcast : Fin.castLE hp ⟨m, hlt⟩ = m := Fin.ext rfl
          change e (σ (Fin.castLE hp ⟨m, hlt⟩)) = j
          rw [hcast]
          simp [m]
        have hk₀_lt : ((Fin.castLE hp k₀ : Fin (Fintype.card ι)) : ℕ) < p := k₀.isLt
        have hle_idx : Fin.castLE hp k₀ ≤ m :=
          Fin.le_def.mpr (Nat.le_of_lt (lt_of_lt_of_le hk₀_lt hm_ge))
        have hmono := Tuple.monotone_sort w hle_idx
        have hvi₀ : v i₀ = w (σ (Fin.castLE hp k₀)) := by
          rw [← hk₀]
          rfl
        have hvj : v j = w (σ m) := by
          simp [w, m]
        rw [hvi₀, hvj]
        exact hmono
      calc
        ∑ i ∈ Cstar \ C, v i
            ≤ ∑ _i ∈ Cstar \ C, v i₀ := Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
        _ = (Cstar \ C).card • v i₀ := Finset.sum_const _
        _ = (C \ Cstar).card • v i₀ := by rw [hdiff_card]
        _ = ∑ _j ∈ C \ Cstar, v i₀ := (Finset.sum_const _).symm
        _ ≤ ∑ j ∈ C \ Cstar, v j := Finset.sum_le_sum fun j hj ↦ hpair j hj
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hne2 : C \ Cstar = ∅ :=
        Finset.card_eq_zero.mp (by rw [← hdiff_card, hne, Finset.card_empty])
      simp [hne, hne2]
  exact le_antisymm hge hle

/-- Monotonicity of `Optimization.orderValueSum` in `p` when all entries are nonnegative. -/
theorem orderValueSum_mono_of_nonneg {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {p q : ℕ} (hpq : p ≤ q) :
    orderValueSum v p ≤ orderValueSum v q := by
  rw [orderValueSum_def, orderValueSum_def]
  have hmin : min p (Fintype.card ι) ≤ min q (Fintype.card ι) := min_le_min_right _ hpq
  let emb : Fin (min p (Fintype.card ι)) ↪ Fin (min q (Fintype.card ι)) :=
    ⟨Fin.castLE hmin, fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsum_emb :
      (∑ k : Fin (min p (Fintype.card ι)),
        TauCeti.orderStatistic (Fin.castLE (min_le_right p (Fintype.card ι)) k)
          (v ∘ (Fintype.equivFin ι).symm)) =
        ∑ k ∈ Finset.univ.map emb,
          TauCeti.orderStatistic (Fin.castLE (min_le_right q (Fintype.card ι)) k)
            (v ∘ (Fintype.equivFin ι).symm) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rfl
  rw [hsum_emb]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ ?_
  rw [TauCeti.orderStatistic_def]
  exact hv _

/-- Monotonicity of `Optimization.lovoCombValue` in `p ≤ q ≤ Fintype.card ι` for nonnegative
entries. -/
theorem lovoCombValue_mono_of_nonneg {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) {p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ Fintype.card ι) :
    lovoCombValue v p ≤ lovoCombValue v q := by
  rw [← orderValueSum_eq_lovoCombValue v (hpq.trans hq), ← orderValueSum_eq_lovoCombValue v hq]
  exact orderValueSum_mono_of_nonneg hv hpq

end DiscreteOrderValue

/-! ### 2. LOVO Objectives, Continuity, Level Sets, and Stationarity -/

section LovoFunctions

variable {E ι : Type*} [Fintype ι]

/-- Ordered LOVO objective `S_p(x) = orderValueSum (fun i ↦ R i x) p`. -/
noncomputable def lovoObj (R : ι → E → ℝ) (p : ℕ) (x : E) : ℝ :=
  orderValueSum (fun i ↦ R i x) p

/-- Definitional formula for `Optimization.lovoObj`. -/
theorem lovoObj_def (R : ι → E → ℝ) (p : ℕ) (x : E) :
    lovoObj R p x = orderValueSum (fun i ↦ R i x) p := by rfl

@[simp, grind =]
theorem lovoObj_zero (R : ι → E → ℝ) (x : E) : lovoObj R 0 x = 0 := by
  simp [lovoObj_def]

/-- When `p = Fintype.card ι`, `lovoObj R p x` reduces to the full residual sum `∑ i, R i x`. -/
theorem lovoObj_card (R : ι → E → ℝ) (x : E) :
    lovoObj R (Fintype.card ι) x = ∑ i : ι, R i x := by
  rw [lovoObj_def]
  exact orderValueSum_of_card_le _ le_rfl

/-- Combinatorial LOVO objective `f_{min}(x) = lovoCombValue (fun i ↦ R i x) p`. -/
noncomputable def lovoCombObj (R : ι → E → ℝ) (p : ℕ) (x : E) : ℝ :=
  lovoCombValue (fun i ↦ R i x) p

/-- Definitional formula for `Optimization.lovoCombObj`. -/
theorem lovoCombObj_def (R : ι → E → ℝ) (p : ℕ) (x : E) :
    lovoCombObj R p x = lovoCombValue (fun i ↦ R i x) p := by rfl

@[simp, grind =]
theorem lovoCombObj_zero (R : ι → E → ℝ) (x : E) : lovoCombObj R 0 x = 0 := by
  simp [lovoCombObj_def]

/-- Equivalence `lovoObj R p x = lovoCombObj R p x` whenever `p ≤ Fintype.card ι`. -/
theorem lovoObj_eq_lovoCombObj (R : ι → E → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card ι) (x : E) : lovoObj R p x = lovoCombObj R p x := by
  rw [lovoObj_def, lovoCombObj_def]
  exact orderValueSum_eq_lovoCombValue _ hp

/-- Upper bound by any `p`-subset sum `∑ i ∈ C, R i x`. -/
theorem lovoCombObj_le_sum (R : ι → E → ℝ) {p : ℕ} (hp : p ≤ Fintype.card ι)
    {C : Finset ι} (hC : C ∈ (Finset.univ : Finset ι).powersetCard p) (x : E) :
    lovoCombObj R p x ≤ ∑ i ∈ C, R i x := by
  rw [lovoCombObj_def]
  exact lovoCombValue_le_subsetValueSum _ hp hC

/-- Nonnegativity of `lovoCombObj` when every `R i x` is nonnegative. -/
theorem lovoCombObj_nonneg {R : ι → E → ℝ} (hR : ∀ i x, 0 ≤ R i x)
    (p : ℕ) (x : E) : 0 ≤ lovoCombObj R p x := by
  by_cases hp : p ≤ Fintype.card ι
  · rw [lovoCombObj_def, lovoCombValue_def]
    simp only [hp, ↓reduceDIte]
    exact Finset.le_inf' _ _ fun C _ ↦ Finset.sum_nonneg fun i _ ↦ hR i x
  · rw [lovoCombObj_def, lovoCombValue_of_card_lt _ (not_le.mp hp)]

/-- Monotonicity of `lovoObj R p x` in `p` when residuals are nonnegative. -/
theorem lovoObj_mono_of_nonneg {R : ι → E → ℝ} (hR : ∀ i x, 0 ≤ R i x) {p q : ℕ}
    (hpq : p ≤ q) (x : E) : lovoObj R p x ≤ lovoObj R q x := by
  rw [lovoObj_def, lovoObj_def]
  exact orderValueSum_mono_of_nonneg (fun i ↦ hR i x) hpq

/-- Continuity of `lovoCombObj R p` when each residual function `R i` is continuous. -/
theorem continuous_lovoCombObj [TopologicalSpace E] {R : ι → E → ℝ}
    (hR : ∀ i, Continuous (R i)) (p : ℕ) : Continuous (lovoCombObj R p) := by
  by_cases hp : p ≤ Fintype.card ι
  · have hfn :
        lovoCombObj R p = fun x ↦
          ((Finset.univ : Finset ι).powersetCard p).inf'
            (Finset.powersetCard_nonempty.mpr (by simpa using hp))
            (fun C ↦ ∑ i ∈ C, R i x) := by
      ext x
      rw [lovoCombObj_def, lovoCombValue_def]
      simp only [hp, ↓reduceDIte]
      rfl
    rw [hfn]
    exact Continuous.finset_inf'_apply _ fun C _ ↦ by fun_prop
  · have hfn : lovoCombObj R p = fun _ ↦ (0 : ℝ) := by
      ext x
      rw [lovoCombObj_def, lovoCombValue_of_card_lt _ (not_le.mp hp)]
    rw [hfn]
    exact continuous_const

/-- Continuity of `lovoObj R p` when each `R i` is continuous (for `p ≤ Fintype.card ι`). -/
theorem continuous_lovoObj [TopologicalSpace E] {R : ι → E → ℝ}
    (hR : ∀ i, Continuous (R i)) {p : ℕ} (hp : p ≤ Fintype.card ι) :
    Continuous (lovoObj R p) := by
  have heq : lovoObj R p = lovoCombObj R p := funext (lovoObj_eq_lovoCombObj R hp)
  rw [heq]
  exact continuous_lovoCombObj hR p

/-- Sublevel set `C(x₀) = {x | lovoCombObj R p x ≤ lovoCombObj R p x₀}`. -/
def lovoLevelSet (R : ι → E → ℝ) (p : ℕ) (x₀ : E) : Set E :=
  {x : E | lovoCombObj R p x ≤ lovoCombObj R p x₀}

/-- Definitional unfolding of `Optimization.lovoLevelSet`. -/
theorem lovoLevelSet_def (R : ι → E → ℝ) (p : ℕ) (x₀ : E) :
    lovoLevelSet R p x₀ = {x : E | lovoCombObj R p x ≤ lovoCombObj R p x₀} := by rfl

@[simp, grind =]
theorem mem_lovoLevelSet_iff {R : ι → E → ℝ} {p : ℕ} {x₀ x : E} :
    x ∈ lovoLevelSet R p x₀ ↔ lovoCombObj R p x ≤ lovoCombObj R p x₀ := by rfl

/-- The initial point `x₀` always belongs to `lovoLevelSet R p x₀`. -/
theorem self_mem_lovoLevelSet (R : ι → E → ℝ) (p : ℕ) (x₀ : E) :
    x₀ ∈ lovoLevelSet R p x₀ := by
  rw [mem_lovoLevelSet_iff]

/-- Closedness of `lovoLevelSet R p x₀` when every `R i` is continuous. -/
theorem isClosed_lovoLevelSet [TopologicalSpace E] {R : ι → E → ℝ}
    (hR : ∀ i, Continuous (R i)) (p : ℕ) (x₀ : E) :
    IsClosed (lovoLevelSet R p x₀) := by
  rw [lovoLevelSet_def]
  exact isClosed_le (continuous_lovoCombObj hR p) continuous_const

/-- Compactness of a bounded `lovoLevelSet R p x₀` in a proper metric space. -/
theorem isCompact_lovoLevelSet [PseudoMetricSpace E] [ProperSpace E]
    {R : ι → E → ℝ} (hR : ∀ i, Continuous (R i)) {p : ℕ} {x₀ : E}
    (hbdd : Bornology.IsBounded (lovoLevelSet R p x₀)) :
    IsCompact (lovoLevelSet R p x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lovoLevelSet hR p x₀) hbdd

/-- Minimal active index-subset family `I_{min}(x)` at `x`: all `p`-element subsets `C` attaining
`lovoCombObj R p x = ∑ i ∈ C, R i x`. -/
noncomputable def lovoMinimalSet (R : ι → E → ℝ) (p : ℕ) (x : E) :
    Finset (Finset ι) := by
  classical
  exact ((Finset.univ : Finset ι).powersetCard p).filter
    (fun C ↦ lovoCombObj R p x = ∑ i ∈ C, R i x)

/-- Membership characterization for `Optimization.lovoMinimalSet`. -/
@[simp, grind =]
theorem mem_lovoMinimalSet_iff {R : ι → E → ℝ} {p : ℕ} {x : E}
    {C : Finset ι} :
    C ∈ lovoMinimalSet R p x ↔
      C ∈ (Finset.univ : Finset ι).powersetCard p ∧ lovoCombObj R p x = ∑ i ∈ C, R i x := by
  classical
  simp [lovoMinimalSet]

/-- Nonemptiness of `lovoMinimalSet R p x` whenever `p ≤ Fintype.card ι`. -/
theorem lovoMinimalSet_nonempty (R : ι → E → ℝ) {p : ℕ}
    (hp : p ≤ Fintype.card ι) (x : E) :
    (lovoMinimalSet R p x).Nonempty := by
  obtain ⟨C, hC, heq⟩ := exists_mem_powersetCard_eq_lovoCombValue (fun i ↦ R i x) hp
  exact ⟨C, mem_lovoMinimalSet_iff.mpr ⟨hC, by rw [lovoCombObj_def, ← heq, subsetValueSum_def]⟩⟩

section Criticality

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A point `x` is a *weakly critical point* of the LOVO problem for `(R, p)` if `x` is a
stationary point (`gradient = 0`) of the subset sum `∑ i ∈ C, R i ·` for some `C ∈ I_{min}(x)`. -/
def IsLovoWeaklyCritical (R : ι → E → ℝ) (p : ℕ) (x : E) : Prop :=
  ∃ C ∈ lovoMinimalSet R p x, gradient (fun z ↦ ∑ i ∈ C, R i z) x = 0

/-- Definitional unfolding of `Optimization.IsLovoWeaklyCritical`. -/
theorem isLovoWeaklyCritical_def (R : ι → E → ℝ) (p : ℕ) (x : E) :
    IsLovoWeaklyCritical R p x =
      ∃ C ∈ lovoMinimalSet R p x, gradient (fun z ↦ ∑ i ∈ C, R i z) x = 0 := by rfl

/-- A point `x` is a *strongly critical point* of the LOVO problem for `(R, p)` if `x` is a
stationary point (`gradient = 0`) of `∑ i ∈ C, R i ·` for every `C ∈ I_{min}(x)`. -/
def IsLovoStronglyCritical (R : ι → E → ℝ) (p : ℕ) (x : E) : Prop :=
  ∀ C ∈ lovoMinimalSet R p x, gradient (fun z ↦ ∑ i ∈ C, R i z) x = 0

/-- Definitional unfolding of `Optimization.IsLovoStronglyCritical`. -/
theorem isLovoStronglyCritical_def (R : ι → E → ℝ) (p : ℕ) (x : E) :
    IsLovoStronglyCritical R p x =
      ∀ C ∈ lovoMinimalSet R p x, gradient (fun z ↦ ∑ i ∈ C, R i z) x = 0 := by rfl

/-- Strong criticality implies weak criticality whenever `p ≤ Fintype.card ι`. -/
theorem IsLovoStronglyCritical.isLovoWeaklyCritical {R : ι → E → ℝ} {p : ℕ}
    {x : E} (hp : p ≤ Fintype.card ι) (hstrong : IsLovoStronglyCritical R p x) :
    IsLovoWeaklyCritical R p x := by
  obtain ⟨C, hC⟩ := lovoMinimalSet_nonempty R hp x
  rw [isLovoWeaklyCritical_def]
  rw [isLovoStronglyCritical_def] at hstrong
  exact ⟨C, hC, hstrong C hC⟩

end Criticality

end LovoFunctions

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Smooth residual components need not yield a differentiable LOVO objective:
for `R₀(x) = (x - 1)^2 / 2` and `R₁(x) = (x + 1)^2 / 2` with `p = 1`, each `R_i` is globally
differentiable yet `lovoObj R 1` fails to be differentiable at `0`. -/
theorem exists_differentiable_not_differentiableAt_lovoObj :
    ∃ (R : Fin 2 → ℝ → ℝ),
      (∀ i, Differentiable ℝ (R i)) ∧
        ¬ DifferentiableAt ℝ (lovoObj R 1) 0 := by
  let R : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then (1 / 2 : ℝ) * (x - 1) ^ 2 else
    (1 / 2 : ℝ) * (x + 1) ^ 2
  have hdiff : ∀ i, Differentiable ℝ (R i) := fun i ↦ by
    fin_cases i
    · change Differentiable ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2)
      fun_prop
    · change Differentiable ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + 1) ^ 2)
      fun_prop
  refine ⟨R, hdiff, fun h0 ↦ ?_⟩
  have hformula : ∀ x : ℝ, lovoObj R 1 x = min ((1 / 2 : ℝ) * (x - 1) ^ 2)
      ((1 / 2 : ℝ) * (x + 1) ^ 2) := fun x ↦ by
    rw [lovoObj_eq_lovoCombObj R (by decide : 1 ≤ Fintype.card (Fin 2)), lovoCombObj_def,
      lovoCombValue_def]
    simp only [show (1 : ℕ) ≤ Fintype.card (Fin 2) by decide, ↓reduceDIte]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hinf :
        ((Finset.univ : Finset (Fin 2)).powersetCard 1).inf'
          (Finset.powersetCard_nonempty.mpr (by decide)) (subsetValueSum fun i ↦ R i x) =
          ({{0}, {1}} : Finset (Finset (Fin 2))).inf' (by simp)
            (subsetValueSum fun i ↦ R i x) := by
      congr 1
    rw [hinf, Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton]
    simp [R, subsetValueSum_def]
  have heq_pos : ∀ x ≥ (0 : ℝ), lovoObj R 1 x = (1 / 2 : ℝ) * (x - 1) ^ 2 := fun x hx ↦ by
    rw [hformula x, min_eq_left]
    nlinarith
  have heq_neg : ∀ x ≤ (0 : ℝ), lovoObj R 1 x = (1 / 2 : ℝ) * (x + 1) ^ 2 := fun x hx ↦ by
    rw [hformula x, min_eq_right]
    nlinarith
  have hd_pos : HasDerivWithinAt (lovoObj R 1) (-1 : ℝ) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (0 - 1) ^ 1 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).sub_const 1).pow 2
    have hpoly : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - 1) ^ 2) (-1 : ℝ) 0 := by
      convert HasDerivAt.const_mul (1 / 2 : ℝ) h1 using 1
      norm_num
    exact hpoly.hasDerivWithinAt.congr heq_pos (heq_pos 0 le_rfl)
  have hd_neg : HasDerivWithinAt (lovoObj R 1) (1 : ℝ) (Set.Iic 0) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2) (2 * (0 + 1) ^ 1 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).pow 2
    have hpoly : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + 1) ^ 2) (1 : ℝ) 0 := by
      convert HasDerivAt.const_mul (1 / 2 : ℝ) h1 using 1
      norm_num
    exact hpoly.hasDerivWithinAt.congr heq_neg (heq_neg 0 le_rfl)
  have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
    h0.hasDerivAt.hasDerivWithinAt hd_pos
  have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
    h0.hasDerivAt.hasDerivWithinAt hd_neg
  linarith

/-- Separation between weak and strong LOVO criticality: for `R₀(x) = (1 + x^2)^2 / 2` and
`R₁(x) = (1 + x)^2 / 2` with `p = 1`, `0` is weakly critical yet not strongly critical. -/
theorem exists_lovoWeaklyCritical_not_stronglyCritical :
    ∃ (R : Fin 2 → ℝ → ℝ),
      (∀ i x, 0 ≤ R i x) ∧
      IsLovoWeaklyCritical R 1 (0 : ℝ) ∧
      ¬ IsLovoStronglyCritical R 1 (0 : ℝ) := by
  let R : Fin 2 → ℝ → ℝ := fun i x ↦
    if i = 0 then (1 / 2 : ℝ) * (1 + x ^ 2) ^ 2 else (1 / 2 : ℝ) * (1 + x) ^ 2
  have hnn : ∀ i x, 0 ≤ R i x := fun i x ↦ by fin_cases i <;> positivity
  have hcomb0 : lovoCombObj R 1 (0 : ℝ) = 1 / 2 := by
    rw [lovoCombObj_def, lovoCombValue_def]
    simp only [show (1 : ℕ) ≤ Fintype.card (Fin 2) by decide, ↓reduceDIte]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have hinf :
        ((Finset.univ : Finset (Fin 2)).powersetCard 1).inf'
          (Finset.powersetCard_nonempty.mpr (by decide)) (subsetValueSum fun i ↦ R i 0) =
          ({{0}, {1}} : Finset (Finset (Fin 2))).inf' (by simp)
            (subsetValueSum fun i ↦ R i 0) := by
      congr 1
    rw [hinf, Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton]
    simp [R, subsetValueSum_def]
  have hmin0 : ({0} : Finset (Fin 2)) ∈ lovoMinimalSet R 1 (0 : ℝ) := by
    rw [mem_lovoMinimalSet_iff, Finset.mem_powersetCard, hcomb0]
    refine ⟨⟨Finset.subset_univ _, rfl⟩, ?_⟩
    simp [R]
  have hmin1 : ({1} : Finset (Fin 2)) ∈ lovoMinimalSet R 1 (0 : ℝ) := by
    rw [mem_lovoMinimalSet_iff, Finset.mem_powersetCard, hcomb0]
    refine ⟨⟨Finset.subset_univ _, rfl⟩, ?_⟩
    simp [R]
  have hgrad0 : gradient (fun z : ℝ ↦ ∑ i ∈ ({0} : Finset (Fin 2)), R i z) 0 = 0 := by
    have heq : (fun z : ℝ ↦ ∑ i ∈ ({0} : Finset (Fin 2)), R i z) =
        fun z : ℝ ↦ (1 / 2 : ℝ) * (1 + z ^ 2) ^ 2 := by
      ext z; simp [R]
    rw [heq]
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * (0 : ℝ) ^ 1) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * (0 : ℝ) ^ 1) 0 := hsq.const_add 1
    have h2 : HasDerivAt (fun z : ℝ ↦ (1 + z ^ 2) ^ 2)
        (2 * (1 + (0 : ℝ) ^ 2) ^ 1 * (2 * (0 : ℝ) ^ 1)) 0 := h1.pow 2
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (1 + z ^ 2) ^ 2) 0 0 := by
      convert HasDerivAt.const_mul (1 / 2 : ℝ) h2 using 1
      norm_num
    exact hd.hasGradientAt.gradient
  have hgrad1 : gradient (fun z : ℝ ↦ ∑ i ∈ ({1} : Finset (Fin 2)), R i z) 0 ≠ 0 := by
    have heq : (fun z : ℝ ↦ ∑ i ∈ ({1} : Finset (Fin 2)), R i z) =
        fun z : ℝ ↦ (1 / 2 : ℝ) * (1 + z) ^ 2 := by
      ext z; simp [R]
    rw [heq]
    have h1 : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ 2) (2 * (1 + 0) ^ 1 * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2
    have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (1 + z) ^ 2) 1 0 := by
      convert HasDerivAt.const_mul (1 / 2 : ℝ) h1 using 1
      norm_num
    rw [hd.hasGradientAt.gradient]
    norm_num
  refine ⟨R, hnn, ?_, ?_⟩
  · rw [isLovoWeaklyCritical_def]
    exact ⟨{0}, hmin0, hgrad0⟩
  · rw [isLovoStronglyCritical_def]
    exact fun hstrong ↦ hgrad1 (hstrong {1} hmin1)

/-- Necessity of nonnegativity in `Optimization.orderValueSum_mono_of_nonneg`:
if residuals take negative values (`v = ![-1, -2]`), then
`orderValueSum v 2 < orderValueSum v 1`. -/
theorem exists_neg_orderValueSum_strictAnti :
    let v : Fin 2 → ℝ := ![-1, -2]
    orderValueSum v 2 < orderValueSum v 1 := by
  intro v
  rw [orderValueSum_of_card_le v (by decide : Fintype.card (Fin 2) ≤ 2), Fin.sum_univ_two]
  rw [orderValueSum_eq_lovoCombValue v (by decide : 1 ≤ Fintype.card (Fin 2)),
    lovoCombValue_def]
  simp only [show (1 : ℕ) ≤ Fintype.card (Fin 2) by decide, ↓reduceDIte]
  have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have hinf :
      ((Finset.univ : Finset (Fin 2)).powersetCard 1).inf'
        (Finset.powersetCard_nonempty.mpr (by decide)) (subsetValueSum v) =
        ({{0}, {1}} : Finset (Finset (Fin 2))).inf' (by simp) (subsetValueSum v) := by
    congr 1
  rw [hinf, Finset.inf'_insert (H := Finset.singleton_nonempty _), Finset.inf'_singleton]
  simp only [subsetValueSum_def, Finset.sum_singleton]
  norm_num [v]

end Witnesses

end Optimization
