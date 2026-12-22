module

public import PaperLib.Dynamics.Complex.QuadraticKneading.Coding

/-!
# Base-$d$ Itineraries and Periodic Coordinates on the Circle

Fundamental-domain coordinates `UnitAddCircle.coord` on $[0, 1)$, zero-fiber preimages
$\sigma_d^{-1}(0) = \{j / d : 0 \le j < d\}$, half-open base-$d$ partition arcs
`Dynamics.baseArc`, base-$d$ digits `Dynamics.baseDigit` and itineraries
`Dynamics.baseItinerary` for the $d$-tupling endomorphism `Dynamics.circleMulMap d`,
base-$d$ series expansion and itinerary injectivity, and exact rational coordinates of periodic
points.

## Main declarations

- `UnitAddCircle.coord`: fundamental-domain coordinate on $[0, 1)$ with `coord_def`,
  `coord_mem_Ico`, `coord_nonneg`, `coord_lt_one`, `coe_coord`, `coord_coe`,
  `coord_coe_of_mem_Ico`, `coord_zero`, `coord_injective`, `coord_eq_zero_iff`, `coord_pos_iff`.
- `Dynamics.zsmul_eq_circleMulMap_toNat`, `Dynamics.circleMulMap_eq_zero_iff`,
  `Dynamics.preimage_circleMulMap_zero`, `Dynamics.injective_div_nat_coe`: integer-to-natural
  multiplication bridge and exact $d$-element zero fiber of `circleMulMap d`.
- `Dynamics.baseArc`, `Dynamics.baseDigit`, `Dynamics.baseItinerary`: base-$d$ half-open arcs,
  digits, itineraries, partition properties (`pairwise_disjoint_baseArc`,
  `iUnion_baseArc_eq_univ`), and step equation `coord_mul_eq_baseDigit_add`.
- `Dynamics.coord_eq_tsum_baseItinerary`, `Dynamics.baseItinerary_injective`,
  `Dynamics.baseItinerary_eq_iff`: base-$d$ series expansion and itinerary injectivity ($d \ge 2$).
- `Dynamics.iterate_circleMulMap_eq_self_iff`, `Dynamics.injective_div_pow_sub_one_coe`,
  `Dynamics.coord_eq_periodic_sum`: rational characterization and periodic digit coordinate
  formula for periodic points of `circleMulMap d`.
- Concrete witnesses: `Dynamics.one_third_mem_baseArc_three_one`,
  `Dynamics.one_third_notMem_baseArc_three_zero`,
  `Dynamics.baseItinerary_five_div_twenty_six_mod_three`.

## References

* John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams, *Counting
  Rotational Sets for Laminations of the Unit Disk from First Principles*, arXiv:2309.11660
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace UnitAddCircle

/-- Fundamental-domain coordinate in $[0, 1)$ representing a point on `UnitAddCircle`. -/
@[expose] noncomputable def coord (z : UnitAddCircle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 z

/-- Definitional unfolding of `UnitAddCircle.coord`. -/
lemma coord_def (z : UnitAddCircle) : coord z = AddCircle.equivIco (1 : ℝ) 0 z := rfl

/-- The fundamental-domain coordinate of every point on `UnitAddCircle` is nonnegative. -/
@[simp, grind <=] lemma coord_nonneg (z : UnitAddCircle) : 0 ≤ coord z :=
  (AddCircle.equivIco (1 : ℝ) 0 z).property.1

/-- The fundamental-domain coordinate of every point on `UnitAddCircle` is strictly less than
$1$. -/
@[simp, grind <=] lemma coord_lt_one (z : UnitAddCircle) : coord z < 1 := by
  rw [coord_def]
  linarith [(AddCircle.equivIco (1 : ℝ) 0 z).property.2]

/-- The fundamental-domain coordinate of every point on `UnitAddCircle` lies in $[0, 1)$. -/
lemma coord_mem_Ico (z : UnitAddCircle) : coord z ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨coord_nonneg z, coord_lt_one z⟩

/-- Coercing `UnitAddCircle.coord z` back to `UnitAddCircle` recovers `z`. -/
@[simp, grind =] lemma coe_coord (z : UnitAddCircle) : (coord z : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

/-- The fundamental-domain coordinate of a real projection $(x : \mathrm{UnitAddCircle})$ is its
fractional part `Int.fract x`. -/
@[simp, grind =] lemma coord_coe (x : ℝ) : coord (x : UnitAddCircle) = Int.fract x := by
  rw [coord_def, UnitAddCircle.coe_equivIco_coe_apply, sub_zero, zero_add]

/-- On representatives $x \in [0, 1)$, `UnitAddCircle.coord` acts as the identity. -/
lemma coord_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    coord (x : UnitAddCircle) = x := by
  rw [coord_def, AddCircle.equivIco_coe_of_mem (by simpa using hx)]

/-- The fundamental-domain coordinate of $0 \in \mathrm{UnitAddCircle}$ is $0$. -/
@[simp, grind =] lemma coord_zero : coord (0 : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_zero (p := (1 : ℝ)), coord_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩]

/-- `UnitAddCircle.coord` is injective on `UnitAddCircle`. -/
theorem coord_injective : Function.Injective coord := fun s t h ↦ by
  rw [← coe_coord s, ← coe_coord t, h]

/-- `UnitAddCircle.coord z = 0` if and only if $z = 0$. -/
theorem coord_eq_zero_iff (z : UnitAddCircle) : coord z = 0 ↔ z = 0 :=
  ⟨fun h ↦ coord_injective (h.trans coord_zero.symm), fun h ↦ h ▸ coord_zero⟩

/-- `0 < UnitAddCircle.coord z` if and only if $z \ne 0$. -/
theorem coord_pos_iff (z : UnitAddCircle) : 0 < coord z ↔ z ≠ 0 := by
  rw [ne_eq, ← coord_eq_zero_iff, lt_iff_le_and_ne, and_iff_right (coord_nonneg z), ne_comm]

end UnitAddCircle

namespace Dynamics
open Filter Function Set
open PaperLib.Dynamics (circleIco mem_circleIco_iff)

section ZeroPreimages

/-- For every nonnegative integer $d \ge 0$, integer scalar multiplication `d • z` coincides with
`circleMulMap d.toNat z`. -/
theorem zsmul_eq_circleMulMap_toNat {d : ℤ} (hd : 0 ≤ d) (z : UnitAddCircle) :
    d • z = circleMulMap d.toNat z := by
  rw [circleMulMap_apply, ← natCast_zsmul, Int.toNat_of_nonneg hd]

/-- For $d > 0$, `circleMulMap d z = 0` iff $z = e(j / d)$ for some $j \in \mathrm{Fin}\,d$. -/
theorem circleMulMap_eq_zero_iff {d : ℕ} (hd : 0 < d) (z : UnitAddCircle) :
    circleMulMap d z = 0 ↔ ∃ j : Fin d, z = (((j : ℝ) / d : ℝ) : UnitAddCircle) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [← UnitAddCircle.coe_coord z, circleMulMap_coe] at h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have h0 : (0 : ℝ) ≤ (d : ℝ) * UnitAddCircle.coord z :=
      mul_nonneg (Nat.cast_nonneg d) (UnitAddCircle.coord_nonneg z)
    have hlt : (d : ℝ) * UnitAddCircle.coord z < d :=
      mul_lt_of_lt_one_right (Nat.cast_pos.mpr hd) (UnitAddCircle.coord_lt_one z)
    have hk0 : 0 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
    have hkd : k < d := by exact_mod_cast (by linarith : (k : ℝ) < d)
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    rw [← UnitAddCircle.coe_coord z]
    congr 1
    have hcast : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [Fin.val_mk, hcast, hk, mul_div_cancel_left₀ _ hd0]
  · rintro ⟨j, rfl⟩
    rw [circleMulMap_coe, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(j : ℤ), by simp⟩

/-- For $d > 0$, the zero fiber `(circleMulMap d)⁻¹' {0}` equals the range of $j \mapsto e(j / d)$
on `Fin d`. -/
theorem preimage_circleMulMap_zero {d : ℕ} (hd : 0 < d) :
    circleMulMap d ⁻¹' {(0 : UnitAddCircle)} =
      Set.range (fun j : Fin d ↦ (((j : ℝ) / d : ℝ) : UnitAddCircle)) := by
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_range, circleMulMap_eq_zero_iff hd, eq_comm]

/-- For $d > 0$, the map $j \mapsto e(j / d)$ from `Fin d` to `UnitAddCircle` is injective. -/
theorem injective_div_nat_coe {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun j : Fin d ↦ (((j : ℝ) / d : ℝ) : UnitAddCircle)) := by
  intro i j hij
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hi : (i : ℝ) / d ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hd_pos]; exact_mod_cast i.isLt⟩
  have hj : (j : ℝ) / d ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hd_pos]; exact_mod_cast j.isLt⟩
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).mp hij
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hd_pos.ne').mp heq)

end ZeroPreimages

section BaseIntervalsAndItineraries

/-- The $j$-th half-open base-$d$ circle arc $[j / d, (j + 1) / d)_{\mathbb{S}}$ on
`UnitAddCircle`. -/
@[expose] noncomputable def baseArc (d j : ℕ) : Set UnitAddCircle :=
  circleIco ((j : ℝ) / d) (((j : ℝ) + 1) / d)

/-- Definitional unfolding of `Dynamics.baseArc`. -/
lemma baseArc_def (d j : ℕ) :
    baseArc d j = circleIco ((j : ℝ) / d) (((j : ℝ) + 1) / d) := rfl

/-- Membership characterization for `Dynamics.baseArc`. -/
@[simp, grind =] lemma mem_baseArc_iff (d j : ℕ) (z : UnitAddCircle) :
    z ∈ baseArc d j ↔ z ∈ circleIco ((j : ℝ) / d) (((j : ℝ) + 1) / d) := Iff.rfl

/-- For $0 < d$ and $j < d$, $z \in \mathrm{baseArc}\,d\,j$ iff
$j / d \le \mathrm{coord}(z) < (j + 1) / d$. -/
theorem mem_baseArc_iff_coord {d j : ℕ} (hd : 0 < d) (hj : j < d) (z : UnitAddCircle) :
    z ∈ baseArc d j ↔ (j : ℝ) / d ≤ UnitAddCircle.coord z ∧
      UnitAddCircle.coord z < ((j : ℝ) + 1) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_baseArc_iff, mem_circleIco_iff]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxz⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦
    ⟨UnitAddCircle.coord z, ⟨h1, h2⟩, UnitAddCircle.coe_coord z⟩⟩
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx1
  have hx_lt_one : x < 1 := hx2.trans_le (div_le_one_of_le₀
    (by exact_mod_cast Nat.succ_le_of_lt hj) hd_pos.le)
  have hcoord : UnitAddCircle.coord z = x := by
    rw [← hxz, UnitAddCircle.coord_coe_of_mem_Ico ⟨hx_nonneg, hx_lt_one⟩]
  exact hcoord ▸ ⟨hx1, hx2⟩

/-- For $d > 0$, the base-$d$ arcs `baseArc d j` ($j < d$) are pairwise disjoint. -/
theorem pairwise_disjoint_baseArc {d : ℕ} (hd : 0 < d) :
    (Set.Iio d).PairwiseDisjoint (baseArc d) := by
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hzi hzj
  rw [mem_baseArc_iff_coord hd hi z] at hzi
  rw [mem_baseArc_iff_coord hd hj z] at hzj
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i : ℝ) + 1) / d ≤ (j : ℝ) / d :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hd_pos.le
    linarith [hzi.2, hzj.1]
  · have hle : ((j : ℝ) + 1) / d ≤ (i : ℝ) / d :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hd_pos.le
    linarith [hzj.2, hzi.1]

/-- Base-$d$ digit $\lfloor d \cdot \mathrm{coord}(z) \rfloor \in \mathbb{N}$ of
$z \in \mathbb{S}$. -/
@[expose] noncomputable def baseDigit (d : ℕ) (z : UnitAddCircle) : ℕ :=
  Nat.floor ((d : ℝ) * UnitAddCircle.coord z)

/-- Definitional unfolding of `Dynamics.baseDigit`. -/
lemma baseDigit_def (d : ℕ) (z : UnitAddCircle) :
    baseDigit d z = Nat.floor ((d : ℝ) * UnitAddCircle.coord z) := rfl

/-- For $d > 0$, `baseDigit d z < d` for all $z \in \mathrm{UnitAddCircle}$. -/
theorem baseDigit_lt {d : ℕ} (hd : 0 < d) (z : UnitAddCircle) : baseDigit d z < d := by
  rw [baseDigit_def]
  exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg d) (UnitAddCircle.coord_nonneg z))).mpr
    (mul_lt_of_lt_one_right (Nat.cast_pos.mpr hd) (UnitAddCircle.coord_lt_one z))

/-- The base-$d$ digit of $0 \in \mathrm{UnitAddCircle}$ is $0$. -/
@[simp, grind =] theorem baseDigit_zero (d : ℕ) : baseDigit d 0 = 0 := by
  simp [baseDigit_def]

/-- For $0 < d$ and $j < d$, $z \in \mathrm{baseArc}\,d\,j$ iff `baseDigit d z = j`. -/
theorem mem_baseArc_iff_baseDigit_eq {d j : ℕ} (hd : 0 < d) (hj : j < d) (z : UnitAddCircle) :
    z ∈ baseArc d j ↔ baseDigit d z = j := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_baseArc_iff_coord hd hj z, baseDigit_def,
    Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg d) (UnitAddCircle.coord_nonneg z))]
  rw [div_le_iff₀' hd_pos, lt_div_iff₀' hd_pos]

/-- For $d > 0$, the base-$d$ arcs `baseArc d j` ($j < d$) cover `UnitAddCircle`. -/
theorem iUnion_baseArc_eq_univ {d : ℕ} (hd : 0 < d) :
    (⋃ j < d, baseArc d j) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ mem_iUnion₂.mpr
    ⟨baseDigit d z, baseDigit_lt hd z,
      (mem_baseArc_iff_baseDigit_eq hd (baseDigit_lt hd z) z).mpr rfl⟩

/-- Step relation for fundamental-domain coordinates under `circleMulMap d`:
$d \cdot \mathrm{coord}(z) = \mathrm{baseDigit}\,d\,z + \mathrm{coord}(\sigma_d(z))$. -/
theorem coord_mul_eq_baseDigit_add (d : ℕ) (z : UnitAddCircle) :
    (d : ℝ) * UnitAddCircle.coord z =
      (baseDigit d z : ℝ) + UnitAddCircle.coord (circleMulMap d z) := by
  have hmul_nonneg : 0 ≤ (d : ℝ) * UnitAddCircle.coord z :=
    mul_nonneg (Nat.cast_nonneg d) (UnitAddCircle.coord_nonneg z)
  have hfloor : (⌊(d : ℝ) * UnitAddCircle.coord z⌋ : ℝ) = (baseDigit d z : ℝ) := by
    rw [baseDigit_def]
    exact_mod_cast (Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hmul_nonneg,
       by exact_mod_cast Nat.lt_floor_add_one ((d : ℝ) * UnitAddCircle.coord z)⟩)
  calc
    (d : ℝ) * UnitAddCircle.coord z
        = (⌊(d : ℝ) * UnitAddCircle.coord z⌋ : ℝ) +
            Int.fract ((d : ℝ) * UnitAddCircle.coord z) := (Int.floor_add_fract _).symm
    _ = (baseDigit d z : ℝ) +
            UnitAddCircle.coord (((d : ℝ) * UnitAddCircle.coord z : ℝ) : UnitAddCircle) := by
          rw [hfloor, UnitAddCircle.coord_coe]
    _ = (baseDigit d z : ℝ) + UnitAddCircle.coord (circleMulMap d z) := by
          rw [← circleMulMap_coe, UnitAddCircle.coe_coord]

/-- `baseDigit d` is monotone with respect to `UnitAddCircle.coord`. -/
theorem baseDigit_mono_of_coord_le {d : ℕ} {s t : UnitAddCircle}
    (hst : UnitAddCircle.coord s ≤ UnitAddCircle.coord t) :
    baseDigit d s ≤ baseDigit d t :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg d))

/-- Strict inequality on `baseDigit d` implies strict inequality on `UnitAddCircle.coord`. -/
theorem coord_lt_of_baseDigit_lt {d : ℕ} {s t : UnitAddCircle}
    (hst : baseDigit d s < baseDigit d t) :
    UnitAddCircle.coord s < UnitAddCircle.coord t :=
  lt_of_not_ge fun hle ↦ hst.not_ge (baseDigit_mono_of_coord_le hle)

/-- Base-$d$ itinerary `n ↦ baseDigit d ((circleMulMap d)^[n] z)` of $z \in \mathbb{S}$. -/
@[expose] noncomputable def baseItinerary (d : ℕ) (z : UnitAddCircle) (n : ℕ) : ℕ :=
  baseDigit d ((circleMulMap d)^[n] z)

/-- Definitional unfolding of `Dynamics.baseItinerary`. -/
lemma baseItinerary_def (d : ℕ) (z : UnitAddCircle) :
    baseItinerary d z = fun n ↦ baseDigit d ((circleMulMap d)^[n] z) := rfl

/-- The $0$-th entry of `baseItinerary d z` is `baseDigit d z`. -/
@[simp, grind =] lemma baseItinerary_zero (d : ℕ) (z : UnitAddCircle) :
    baseItinerary d z 0 = baseDigit d z := rfl

/-- Shift identity for `baseItinerary`: entry $n + 1$ at $z$ equals entry $n$ at
`circleMulMap d z`. -/
@[simp, grind =] lemma baseItinerary_succ (d : ℕ) (z : UnitAddCircle) (n : ℕ) :
    baseItinerary d z (n + 1) = baseItinerary d (circleMulMap d z) n := by
  rw [baseItinerary_def, baseItinerary_def]
  exact congrArg (baseDigit d) (Function.iterate_succ_apply (circleMulMap d) n z)

/-- For $d > 0$, every entry of `baseItinerary d z` is strictly less than $d$. -/
theorem baseItinerary_lt {d : ℕ} (hd : 0 < d) (z : UnitAddCircle) (n : ℕ) :
    baseItinerary d z n < d :=
  baseDigit_lt hd ((circleMulMap d)^[n] z)

end BaseIntervalsAndItineraries

section ExpansionAndPeriodicity

private lemma coord_eq_sum_baseItinerary_add {d : ℕ} (hd : 0 < d) (z : UnitAddCircle) (N : ℕ) :
    UnitAddCircle.coord z =
      (∑ n ∈ Finset.range N, (baseItinerary d z n : ℝ) / (d : ℝ) ^ (n + 1)) +
        UnitAddCircle.coord ((circleMulMap d)^[N] z) / (d : ℝ) ^ N := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : UnitAddCircle.coord ((circleMulMap d)^[N] z) / (d : ℝ) ^ N =
        (baseItinerary d z N : ℝ) / (d : ℝ) ^ (N + 1) +
          UnitAddCircle.coord ((circleMulMap d)^[N + 1] z) / (d : ℝ) ^ (N + 1) := by
      rw [Function.iterate_succ_apply', baseItinerary_def]
      dsimp only
      have hmul := coord_mul_eq_baseDigit_add d ((circleMulMap d)^[N] z)
      rw [pow_succ]
      calc
        UnitAddCircle.coord ((circleMulMap d)^[N] z) / (d : ℝ) ^ N
            = ((d : ℝ) * UnitAddCircle.coord ((circleMulMap d)^[N] z)) /
                ((d : ℝ) ^ N * (d : ℝ)) := by field_simp
        _ = ((baseDigit d ((circleMulMap d)^[N] z) : ℝ) +
              UnitAddCircle.coord (circleMulMap d ((circleMulMap d)^[N] z))) /
              ((d : ℝ) ^ N * (d : ℝ)) := by rw [hmul]
        _ = (baseDigit d ((circleMulMap d)^[N] z) : ℝ) / ((d : ℝ) ^ N * (d : ℝ)) +
              UnitAddCircle.coord (circleMulMap d ((circleMulMap d)^[N] z)) /
                ((d : ℝ) ^ N * (d : ℝ)) := add_div _ _ _
    rw [ih, Finset.sum_range_succ, hstep]
    ring

/-- Base-$d$ series expansion: for $d > 1$, $\mathrm{coord}(z) =
\sum_{n=0}^{\infty} \mathrm{baseItinerary}\,d\,z\,n / d^{n+1}$. -/
theorem coord_eq_tsum_baseItinerary {d : ℕ} (hd : 1 < d) (z : UnitAddCircle) :
    UnitAddCircle.coord z =
      ∑' n : ℕ, (baseItinerary d z n : ℝ) / (d : ℝ) ^ (n + 1) := by
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hd1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
  have hinv_nonneg : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1
  let f : ℕ → ℝ := fun n ↦ (baseItinerary d z n : ℝ) / (d : ℝ) ^ (n + 1)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n ↦ by positivity
  have hf_le : ∀ n, f n ≤ ((d : ℝ)⁻¹) ^ n := fun n ↦ by
    dsimp only [f]
    have hlt : (baseItinerary d z n : ℝ) < d := by exact_mod_cast baseItinerary_lt hd_pos z n
    calc
      (baseItinerary d z n : ℝ) / (d : ℝ) ^ (n + 1)
          ≤ (d : ℝ) / (d : ℝ) ^ (n + 1) :=
            div_le_div_of_nonneg_right hlt.le (by positivity)
      _ = ((d : ℝ)⁻¹) ^ n := by
            rw [pow_succ', inv_pow]; field_simp
  have hsum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hf_le (summable_geometric_of_lt_one hinv_nonneg hinv_lt)
  have hrem_zero : Tendsto
      (fun N : ℕ ↦ UnitAddCircle.coord ((circleMulMap d)^[N] z) / (d : ℝ) ^ N)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt)
      (fun N ↦ div_nonneg (UnitAddCircle.coord_nonneg _) (by positivity))
      (fun N ↦ ?_)
    rw [inv_pow, div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (UnitAddCircle.coord_lt_one _).le
  have hpartial : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) atTop
      (nhds (UnitAddCircle.coord z)) := by
    have hsub : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, f n) =
        fun N : ℕ ↦ UnitAddCircle.coord z -
          UnitAddCircle.coord ((circleMulMap d)^[N] z) / (d : ℝ) ^ N := by
      ext N
      linarith [coord_eq_sum_baseItinerary_add hd_pos z N]
    rw [hsub]
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_zero
  exact ((hsum.hasSum_iff_tendsto_nat).mpr hpartial).tsum_eq.symm

/-- For $d > 1$, the base-$d$ itinerary map `baseItinerary d` is injective on `UnitAddCircle`. -/
theorem baseItinerary_injective {d : ℕ} (hd : 1 < d) :
    Function.Injective (baseItinerary d) := by
  intro s t hst
  apply UnitAddCircle.coord_injective
  rw [coord_eq_tsum_baseItinerary hd s, coord_eq_tsum_baseItinerary hd t, hst]

/-- For $d > 1$, two points on `UnitAddCircle` have equal base-$d$ itineraries iff they coincide. -/
theorem baseItinerary_eq_iff {d : ℕ} (hd : 1 < d) {s t : UnitAddCircle} :
    baseItinerary d s = baseItinerary d t ↔ s = t :=
  (baseItinerary_injective hd).eq_iff

/-- For $d > 1$ and $q > 0$, a point $z \in \mathbb{S}$ satisfies $\sigma_d^q(z) = z$ if and
only if $z = e(m / (d^q - 1))$ for some $m \in \mathrm{Fin}\,(d^q - 1)$. -/
theorem iterate_circleMulMap_eq_self_iff {d q : ℕ} (hd : 1 < d) (hq : 0 < q)
    (z : UnitAddCircle) :
    (circleMulMap d)^[q] z = z ↔
      ∃ m : Fin (d ^ q - 1), z = (((m : ℝ) / (d ^ q - 1 : ℕ) : ℝ) : UnitAddCircle) := by
  have hpow_gt : 1 < d ^ q := one_lt_pow₀ hd hq.ne'
  have hsub_pos : 0 < d ^ q - 1 := Nat.sub_pos_of_lt hpow_gt
  have hsub_real : ((d ^ q - 1 : ℕ) : ℝ) = (d : ℝ) ^ q - 1 := by
    rw [Nat.cast_sub (le_of_lt hpow_gt), Nat.cast_pow, Nat.cast_one]
  have hsub_ne : ((d ^ q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [circleMulMap_iterate, ← UnitAddCircle.coe_coord z, circleMulMap_coe,
      ← sub_eq_zero, ← AddCircle.coe_sub] at h
    have hdiff : ((d ^ q : ℕ) : ℝ) * UnitAddCircle.coord z - UnitAddCircle.coord z =
        ((d ^ q - 1 : ℕ) : ℝ) * UnitAddCircle.coord z := by
      rw [hsub_real, Nat.cast_pow]; ring
    rw [hdiff] at h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
    rw [zsmul_eq_mul, mul_one] at hk
    have h0 : (0 : ℝ) ≤ ((d ^ q - 1 : ℕ) : ℝ) * UnitAddCircle.coord z :=
      mul_nonneg (Nat.cast_nonneg _) (UnitAddCircle.coord_nonneg z)
    have hlt : ((d ^ q - 1 : ℕ) : ℝ) * UnitAddCircle.coord z < ((d ^ q - 1 : ℕ) : ℝ) :=
      mul_lt_of_lt_one_right (Nat.cast_pos.mpr hsub_pos) (UnitAddCircle.coord_lt_one z)
    have hk0 : 0 ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
    have hkd : k < ((d ^ q - 1 : ℕ) : ℤ) := by
      exact_mod_cast (by linarith : (k : ℝ) < ((d ^ q - 1 : ℕ) : ℝ))
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    rw [← UnitAddCircle.coe_coord z]
    congr 1
    have hcast : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
    rw [Fin.val_mk, hcast, hk, mul_div_cancel_left₀ _ hsub_ne]
  · rintro ⟨m, rfl⟩
    rw [circleMulMap_iterate, circleMulMap_coe, ← sub_eq_zero, ← AddCircle.coe_sub]
    have hdiff : ((d ^ q : ℕ) : ℝ) * ((m : ℝ) / (d ^ q - 1 : ℕ)) -
        ((m : ℝ) / (d ^ q - 1 : ℕ)) = (m : ℝ) := by
      calc
        ((d ^ q : ℕ) : ℝ) * ((m : ℝ) / (d ^ q - 1 : ℕ)) - ((m : ℝ) / (d ^ q - 1 : ℕ))
            = ((d ^ q - 1 : ℕ) : ℝ) * ((m : ℝ) / (d ^ q - 1 : ℕ)) := by
              rw [hsub_real, Nat.cast_pow]; ring
        _ = (m : ℝ) := mul_div_cancel₀ _ hsub_ne
    rw [hdiff]
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(m : ℤ), by simp⟩

/-- For $d > 1$ and $q > 0$, the map $m \mapsto e(m / (d^q - 1))$ from `Fin (d ^ q - 1)` to
`UnitAddCircle` is injective. -/
theorem injective_div_pow_sub_one_coe {d q : ℕ} (hd : 1 < d) (hq : 0 < q) :
    Function.Injective
      (fun m : Fin (d ^ q - 1) ↦ (((m : ℝ) / (d ^ q - 1 : ℕ) : ℝ) : UnitAddCircle)) :=
  injective_div_nat_coe (Nat.sub_pos_of_lt (one_lt_pow₀ hd hq.ne'))

/-- Exact periodic coordinate formula: if $d > 1$, $q > 0$, and $\sigma_d^q(z) = z$, then
$\mathrm{coord}(z) = \left(\sum_{t=0}^{q-1} \mathrm{baseItinerary}\,d\,z\,t \cdot
d^{q - 1 - t}\right) / (d^q - 1)$. -/
theorem coord_eq_periodic_sum {d q : ℕ} (hd : 1 < d) (hq : 0 < q) {z : UnitAddCircle}
    (hz : (circleMulMap d)^[q] z = z) :
    UnitAddCircle.coord z =
      (∑ t ∈ Finset.range q, (baseItinerary d z t : ℝ) * (d : ℝ) ^ (q - 1 - t)) /
        ((d : ℝ) ^ q - 1) := by
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hpow_gt : (1 : ℝ) < (d : ℝ) ^ q := one_lt_pow₀ (Nat.one_lt_cast.mpr hd) hq.ne'
  have hden_pos : 0 < (d : ℝ) ^ q - 1 := sub_pos.mpr hpow_gt
  have hfin := coord_eq_sum_baseItinerary_add (d := d) hd_pos z q
  rw [hz] at hfin
  have hmul : UnitAddCircle.coord z * ((d : ℝ) ^ q - 1) =
      ∑ t ∈ Finset.range q, (baseItinerary d z t : ℝ) * (d : ℝ) ^ (q - 1 - t) := by
    have hmul_pow : UnitAddCircle.coord z * (d : ℝ) ^ q =
        (∑ t ∈ Finset.range q,
          ((baseItinerary d z t : ℝ) / (d : ℝ) ^ (t + 1)) * (d : ℝ) ^ q) +
          UnitAddCircle.coord z := by
      have h1 := congr_arg (fun r : ℝ ↦ r * (d : ℝ) ^ q) hfin
      rw [add_mul, div_mul_cancel₀ _ (pow_pos hd_real_pos q).ne', Finset.sum_mul] at h1
      exact h1
    have hterm : ∀ t ∈ Finset.range q,
        ((baseItinerary d z t : ℝ) / (d : ℝ) ^ (t + 1)) * (d : ℝ) ^ q =
          (baseItinerary d z t : ℝ) * (d : ℝ) ^ (q - 1 - t) := by
      intro t ht
      have htq : t + 1 ≤ q := Finset.mem_range.mp ht
      have hpow_split : (d : ℝ) ^ q = (d : ℝ) ^ (t + 1) * (d : ℝ) ^ (q - 1 - t) := by
        rw [← pow_add, show t + 1 + (q - 1 - t) = q by omega]
      rw [hpow_split]; field_simp
    rw [Finset.sum_congr rfl hterm] at hmul_pow
    linarith
  exact eq_div_of_mul_eq hden_pos.ne' hmul

end ExpansionAndPeriodicity

section Witnesses

/-- Positive witness: $1 / 3 \in \mathrm{baseArc}\,3\,1$. -/
theorem one_third_mem_baseArc_three_one :
    ((1 / 3 : ℝ) : UnitAddCircle) ∈ baseArc 3 1 := by
  rw [mem_baseArc_iff_coord (by omega) (by omega),
    UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Negative witness: $1 / 3 \notin \mathrm{baseArc}\,3\,0$. -/
theorem one_third_notMem_baseArc_three_zero :
    ((1 / 3 : ℝ) : UnitAddCircle) ∉ baseArc 3 0 := by
  rw [mem_baseArc_iff_coord (by omega) (by omega),
    UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Concrete periodic itinerary witness: `baseItinerary 3 (5 / 26) n = n % 3` for all
$n \in \mathbb{N}$. -/
theorem baseItinerary_five_div_twenty_six_mod_three (n : ℕ) :
    baseItinerary 3 ((5 / 26 : ℝ) : UnitAddCircle) n = n % 3 := by
  have hper : (circleMulMap 3)^[3] ((5 / 26 : ℝ) : UnitAddCircle) =
      ((5 / 26 : ℝ) : UnitAddCircle) := by
    rw [circleMulMap_iterate, circleMulMap_coe]
    have hsplit : ((3 ^ 3 : ℕ) : ℝ) * (5 / 26 : ℝ) = (5 / 26 : ℝ) + (5 : ℤ) := by norm_num
    rw [hsplit, UnitAddCircle.coe_add_int]
  have hmod : (circleMulMap 3)^[n] ((5 / 26 : ℝ) : UnitAddCircle) =
      (circleMulMap 3)^[n % 3] ((5 / 26 : ℝ) : UnitAddCircle) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, add_comm, Function.iterate_add_apply]
    have hiter : ∀ k : ℕ, ((circleMulMap 3)^[3 * k]) ((5 / 26 : ℝ) : UnitAddCircle) =
        ((5 / 26 : ℝ) : UnitAddCircle) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hper]
    rw [hiter (n / 3)]
  rw [baseItinerary_def]
  dsimp only
  rw [hmod]
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · rw [h0, Function.iterate_zero_apply, baseDigit_def,
      UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    norm_num
  · rw [h1, Function.iterate_one, circleMulMap_coe, baseDigit_def,
      UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  · rw [h2, circleMulMap_iterate, circleMulMap_coe]
    have hsplit : ((3 ^ 2 : ℕ) : ℝ) * (5 / 26 : ℝ) = (19 / 26 : ℝ) + (1 : ℤ) := by norm_num
    rw [hsplit, UnitAddCircle.coe_add_int, baseDigit_def,
      UnitAddCircle.coord_coe_of_mem_Ico ⟨by norm_num, by norm_num⟩]
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩

end Witnesses

end Dynamics
