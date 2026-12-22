/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.RotationalSet.Itinerary

/-!
# Periodic Base-$d$ Expansions and Canonical Circle Order

Canonical $[0, 1)$ fundamental-domain coordinates `Dynamics.unitCircleRep` (factored onto
`UnitAddCircle.coord`), linear order `Dynamics.unitCircleLt`, sorted enumeration
`Dynamics.circleFinsetSorted` of finite subsets of `UnitAddCircle`, and base-$d$ periodic
$q$-tuples `Dynamics.periodicTuple` representing periodic points of `Dynamics.circleMulMap d`.

## Main definitions

- `Dynamics.unitCircleRep`, `Dynamics.unitCircleLt`, `Dynamics.circleFinsetSorted`: canonical
  $[0, 1)$ representative (`abbrev` of `UnitAddCircle.coord`), strict total order without a
  global `LinearOrder UnitAddCircle` instance, and unique increasing enumeration of finite circle
  subsets.
- `Dynamics.periodicTupleNat`, `Dynamics.periodicTupleReal`, `Dynamics.periodicTuple`: base-$d$
  periodic $q$-tuple numerator, real fraction in $[0, 1]$, and projection to `UnitAddCircle`.
- `Dynamics.periodicTupleDigits`, `Dynamics.periodicPtsEquivPeriodicTuple`: explicit base-$d$ digit
  extraction and equivalence between $q$-periodic points of `circleMulMap d` ($d \ge 2$, $q \ge 1$)
  and $q$-tuples omitting the all-$(d - 1)$ tuple.

## Main results

- `Dynamics.circleFinsetSorted_ext`: uniqueness of the increasing enumeration of any finite subset
  of `UnitAddCircle`.
- `Dynamics.circleMulMap_periodicTuple`, `Dynamics.iterate_circleMulMap_periodicTuple`,
  `Dynamics.iterate_q_circleMulMap_periodicTuple`: shift equivariance under `circleMulMap d`.
- `Dynamics.periodicTupleNat_lt_iff_lex`, `Dynamics.unitCircleLt_periodicTuple_iff_lex`,
  `Dynamics.periodicTuple_injOn`: lexicographic order equivalence and injectivity away from the
  constant maximal tuple $(d - 1, \dots, d - 1)$.
- `Dynamics.periodicTupleReal_mem_Ico`,
  `Dynamics.periodicTupleReal_mem_Ioo_of_circleMulMap_ne_zero`,
  `Dynamics.minimalPeriod_periodicTuple_eq_iff`: cylinder interval containment and minimal period
  characterization, together with explicit examples at $d = 2, q = 2$.

## References

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995.
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) **25**, Springer-Verlag, Berlin, 1993, ISBN 978-3-540-56412-6,
  doi:10.1007/978-3-642-78043-1, Chapters I and II.
* Yee Ern Tan, *Counting rotational subsets of the circle $\mathbb{R}/\mathbb{Z}$ under the
  angle multiplying map $t\mapsto dt$*, arXiv:2207.03594 (2022) (source licensed under CC BY
  4.0).

## Tags

circle dynamics, expanding map, base-d expansion, periodic points, minimal period
-/

public section

namespace Dynamics

open Function Set

/-! ### Canonical `[0, 1)` representative, strict circle order, and sorted enumeration -/

section UnitCircleRepAndOrder

/-- Canonical real representative of `t : UnitAddCircle` in $[0, 1)$, factored onto
`UnitAddCircle.coord`. -/
noncomputable abbrev unitCircleRep (t : UnitAddCircle) : ℝ :=
  UnitAddCircle.coord t

/-- Definitional equality for `unitCircleRep`. -/
lemma unitCircleRep_def (t : UnitAddCircle) :
    unitCircleRep t = (AddCircle.equivIco (1 : ℝ) 0 t : ℝ) :=
  UnitAddCircle.coord_def t

/-- The canonical representative `unitCircleRep t` lies in $[0, 1)$. -/
theorem unitCircleRep_mem_Ico (t : UnitAddCircle) : unitCircleRep t ∈ Set.Ico (0 : ℝ) 1 :=
  UnitAddCircle.coord_mem_Ico t

/-- The canonical representative `unitCircleRep t` is nonnegative. -/
theorem unitCircleRep_nonneg (t : UnitAddCircle) : 0 ≤ unitCircleRep t :=
  UnitAddCircle.coord_nonneg t

/-- The canonical representative `unitCircleRep t` is strictly less than $1$. -/
theorem unitCircleRep_lt_one (t : UnitAddCircle) : unitCircleRep t < 1 :=
  UnitAddCircle.coord_lt_one t

/-- Projecting `unitCircleRep t` back to `UnitAddCircle` recovers `t`. -/
theorem coe_unitCircleRep (t : UnitAddCircle) :
    (unitCircleRep t : UnitAddCircle) = t :=
  UnitAddCircle.coe_coord t

/-- For $x \in [0, 1)$, the canonical representative of $(x : \mathrm{UnitAddCircle})$ is $x$. -/
theorem unitCircleRep_coe_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    unitCircleRep (x : UnitAddCircle) = x :=
  UnitAddCircle.coord_coe_of_mem_Ico hx

/-- The canonical representative map `unitCircleRep` is injective. -/
theorem unitCircleRep_injective : Function.Injective unitCircleRep :=
  UnitAddCircle.coord_injective

/-- The canonical representative of $0 \in \mathrm{UnitAddCircle}$ is $0$. -/
theorem unitCircleRep_zero : unitCircleRep 0 = 0 :=
  UnitAddCircle.coord_zero

/-- `unitCircleRep t = 0` if and only if $t = 0$. -/
@[simp] theorem unitCircleRep_eq_zero_iff {t : UnitAddCircle} : unitCircleRep t = 0 ↔ t = 0 :=
  UnitAddCircle.coord_eq_zero_iff t

/-- Every nonzero point $t \in \mathrm{UnitAddCircle}$ satisfies $0 < \mathrm{unitCircleRep}(t)$. -/
theorem unitCircleRep_pos_of_ne_zero {t : UnitAddCircle} (ht : t ≠ 0) :
    0 < unitCircleRep t :=
  (UnitAddCircle.coord_pos_iff t).mpr ht

/-- Strict total order on `UnitAddCircle` induced by the canonical $[0, 1)$ representative. -/
@[expose] def unitCircleLt (s t : UnitAddCircle) : Prop :=
  UnitAddCircle.coord s < UnitAddCircle.coord t

/-- Definitional equality for `unitCircleLt`. -/
lemma unitCircleLt_def (s t : UnitAddCircle) :
    unitCircleLt s t = (unitCircleRep s < unitCircleRep t) := rfl

/-- Characterization of `unitCircleLt` via real inequality on `unitCircleRep`. -/
@[simp, grind =] lemma unitCircleLt_iff (s t : UnitAddCircle) :
    unitCircleLt s t ↔ unitCircleRep s < unitCircleRep t := Iff.rfl

/-- `unitCircleLt` is irreflexive. -/
theorem unitCircleLt_irrefl (t : UnitAddCircle) : ¬ unitCircleLt t t :=
  lt_irrefl (UnitAddCircle.coord t)

/-- `unitCircleLt` is transitive. -/
theorem unitCircleLt_trans {r s t : UnitAddCircle} (hrs : unitCircleLt r s)
    (hst : unitCircleLt s t) : unitCircleLt r t :=
  lt_trans hrs hst

/-- `unitCircleLt` is asymmetric. -/
theorem unitCircleLt_asymm {s t : UnitAddCircle} (hst : unitCircleLt s t) :
    ¬ unitCircleLt t s :=
  lt_asymm hst

/-- Trichotomy for `unitCircleLt` on `UnitAddCircle`. -/
theorem unitCircleLt_trichotomous (s t : UnitAddCircle) :
    unitCircleLt s t ∨ s = t ∨ unitCircleLt t s := by
  rcases lt_trichotomy (UnitAddCircle.coord s) (UnitAddCircle.coord t) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (UnitAddCircle.coord_injective h))
  · exact Or.inr (Or.inr h)

/-- Sorted enumeration of a finite subset $A \subseteq \mathrm{UnitAddCircle}$ in increasing
`UnitAddCircle.coord` order. -/
@[expose] noncomputable def circleFinsetSorted (A : Finset UnitAddCircle) :
    Fin A.card → UnitAddCircle :=
  fun i ↦ (((A.image UnitAddCircle.coord).orderIsoOfFin
    (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) : UnitAddCircle)

/-- Definitional equality for `circleFinsetSorted`. -/
lemma circleFinsetSorted_def (A : Finset UnitAddCircle) (i : Fin A.card) :
    circleFinsetSorted A i = (((A.image unitCircleRep).orderIsoOfFin
      (Finset.card_image_of_injective A unitCircleRep_injective) i : ℝ) : UnitAddCircle) := rfl

private lemma coe_orderIsoOfFin_coord_mem_Ico (A : Finset UnitAddCircle) (i : Fin A.card) :
    ((A.image UnitAddCircle.coord).orderIsoOfFin
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) ∈
      Set.Ico (0 : ℝ) 1 := by
  have hmem : ((A.image UnitAddCircle.coord).orderIsoOfFin
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) ∈
      A.image UnitAddCircle.coord :=
    Finset.orderEmbOfFin_mem (A.image UnitAddCircle.coord)
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
  exact ha ▸ UnitAddCircle.coord_mem_Ico a

private lemma coord_circleFinsetSorted_eq (A : Finset UnitAddCircle) (i : Fin A.card) :
    UnitAddCircle.coord (circleFinsetSorted A i) =
      ((A.image UnitAddCircle.coord).orderIsoOfFin
        (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) := by
  rw [circleFinsetSorted_def]
  exact UnitAddCircle.coord_coe_of_mem_Ico (coe_orderIsoOfFin_coord_mem_Ico A i)

/-- Every element produced by `circleFinsetSorted A` belongs to `A`. -/
theorem circleFinsetSorted_mem (A : Finset UnitAddCircle) (i : Fin A.card) :
    circleFinsetSorted A i ∈ A := by
  have hmem : ((A.image UnitAddCircle.coord).orderIsoOfFin
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) ∈
      A.image UnitAddCircle.coord :=
    Finset.orderEmbOfFin_mem (A.image UnitAddCircle.coord)
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i
  obtain ⟨a, haA, ha⟩ := Finset.mem_image.mp hmem
  rw [circleFinsetSorted_def, ← ha, UnitAddCircle.coe_coord]
  exact haA

/-- `unitCircleRep ∘ circleFinsetSorted A` is strictly increasing on `Fin A.card`. -/
theorem unitCircleRep_circleFinsetSorted_strictMono (A : Finset UnitAddCircle) :
    StrictMono (unitCircleRep ∘ circleFinsetSorted A) := fun i j hij ↦ by
  simp only [Function.comp_apply, unitCircleRep]
  rw [coord_circleFinsetSorted_eq, coord_circleFinsetSorted_eq]
  exact ((A.image UnitAddCircle.coord).orderEmbOfFin
    (Finset.card_image_of_injective A UnitAddCircle.coord_injective)).strictMono hij

/-- `circleFinsetSorted A` is strictly monotone with respect to `unitCircleLt`. -/
theorem circleFinsetSorted_strictMono (A : Finset UnitAddCircle) {i j : Fin A.card}
    (hij : i < j) : unitCircleLt (circleFinsetSorted A i) (circleFinsetSorted A j) :=
  (unitCircleLt_iff _ _).mpr (unitCircleRep_circleFinsetSorted_strictMono A hij)

/-- `circleFinsetSorted A` is injective on `Fin A.card`. -/
theorem circleFinsetSorted_injective (A : Finset UnitAddCircle) :
    Function.Injective (circleFinsetSorted A) :=
  (unitCircleRep_circleFinsetSorted_strictMono A).injective.of_comp

/-- Membership in `A` is equivalent to appearing in the range of `circleFinsetSorted A`. -/
theorem mem_iff_exists_circleFinsetSorted (A : Finset UnitAddCircle) (x : UnitAddCircle) :
    x ∈ A ↔ ∃ i : Fin A.card, circleFinsetSorted A i = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ circleFinsetSorted_mem A i⟩
  have hmem : UnitAddCircle.coord x ∈ Set.range ((A.image UnitAddCircle.coord).orderEmbOfFin
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective)) := by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
    exact Finset.mem_image_of_mem UnitAddCircle.coord hx
  obtain ⟨i, hi⟩ := hmem
  refine ⟨i, ?_⟩
  rw [circleFinsetSorted_def]
  change (((A.image UnitAddCircle.coord).orderEmbOfFin
    (Finset.card_image_of_injective A UnitAddCircle.coord_injective) i : ℝ) : UnitAddCircle) = x
  rw [hi, UnitAddCircle.coe_coord]

/-- The set-theoretic range of `circleFinsetSorted A` equals `(A : Set UnitAddCircle)`. -/
theorem range_circleFinsetSorted (A : Finset UnitAddCircle) :
    Set.range (circleFinsetSorted A) = (A : Set UnitAddCircle) :=
  Set.ext fun x ↦ (mem_iff_exists_circleFinsetSorted A x).symm

/-- For nonempty $A$, the $0$-th sorted element minimizes `unitCircleRep` over $A$. -/
theorem circleFinsetSorted_zero_le {A : Finset UnitAddCircle} (hA : 0 < A.card)
    {x : UnitAddCircle} (hx : x ∈ A) :
    unitCircleRep (circleFinsetSorted A ⟨0, hA⟩) ≤ unitCircleRep x := by
  obtain ⟨i, rfl⟩ := (mem_iff_exists_circleFinsetSorted A x).mp hx
  exact (unitCircleRep_circleFinsetSorted_strictMono A).monotone (Nat.zero_le i.val)

/-- Uniqueness of sorted enumeration: any map `f : Fin k → UnitAddCircle` with `StrictMono
(unitCircleRep ∘ f)` and range `A` satisfies `k = A.card` and agrees with `circleFinsetSorted A`.
-/
theorem circleFinsetSorted_ext {A : Finset UnitAddCircle} {k : ℕ}
    {f : Fin k → UnitAddCircle} (hf_mono : StrictMono (unitCircleRep ∘ f))
    (hf_range : Set.range f = (A : Set UnitAddCircle)) :
    ∃ hk : k = A.card, ∀ i : Fin k, f i = circleFinsetSorted A ⟨i.val, hk ▸ i.isLt⟩ := by
  have hfinj : Function.Injective f := hf_mono.injective.of_comp
  have himg_eq : Finset.univ.image f = A := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hf_range]
  have hk : k = A.card := by
    rw [← himg_eq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hk, fun i ↦ ?_⟩
  let g : Fin A.card → ℝ := UnitAddCircle.coord ∘ f ∘ Fin.cast hk.symm
  have hg_mem : ∀ j : Fin A.card, g j ∈ A.image UnitAddCircle.coord := fun j ↦ by
    refine Finset.mem_image_of_mem UnitAddCircle.coord ?_
    rw [← Finset.mem_coe, ← hf_range]
    exact Set.mem_range_self _
  have hg_mono : StrictMono g := hf_mono.comp (Fin.cast_strictMono hk.symm)
  have hg_eq : g = (A.image UnitAddCircle.coord).orderEmbOfFin
      (Finset.card_image_of_injective A UnitAddCircle.coord_injective) :=
    Finset.orderEmbOfFin_unique (Finset.card_image_of_injective A UnitAddCircle.coord_injective)
      hg_mem hg_mono
  have hval := congr_fun hg_eq ⟨i.val, hk ▸ i.isLt⟩
  change UnitAddCircle.coord (f (Fin.cast hk.symm ⟨i.val, hk ▸ i.isLt⟩)) = _ at hval
  rw [show Fin.cast hk.symm ⟨i.val, hk ▸ i.isLt⟩ = i from Fin.ext rfl] at hval
  apply UnitAddCircle.coord_injective
  rw [hval, coord_circleFinsetSorted_eq]
  rfl

/-- In `UnitAddCircle`, $1/3$ precedes $2/3$ under `unitCircleLt`. -/
theorem unitCircleLt_third_two_thirds :
    unitCircleLt ((1 / 3 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) := by
  rw [unitCircleLt_iff, unitCircleRep_coe_of_mem_Ico (by norm_num),
    unitCircleRep_coe_of_mem_Ico (by norm_num)]
  norm_num

/-- In `UnitAddCircle`, $2/3$ does not precede $1/3$ under `unitCircleLt`. -/
theorem not_unitCircleLt_two_thirds_third :
    ¬ unitCircleLt ((2 / 3 : ℝ) : UnitAddCircle) ((1 / 3 : ℝ) : UnitAddCircle) :=
  unitCircleLt_asymm unitCircleLt_third_two_thirds

/-- Sorted enumeration of the $2$-element finset $\{e(2/3), e(1/3)\}$ in `UnitAddCircle`. -/
theorem circleFinsetSorted_two_thirds_third :
    ∃ hk : 2 = ({((2 / 3 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)} :
        Finset UnitAddCircle).card,
      circleFinsetSorted {((2 / 3 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)}
        ⟨0, hk ▸ by decide⟩ = ((1 / 3 : ℝ) : UnitAddCircle) ∧
      circleFinsetSorted {((2 / 3 : ℝ) : UnitAddCircle), ((1 / 3 : ℝ) : UnitAddCircle)}
        ⟨1, hk ▸ by decide⟩ = ((2 / 3 : ℝ) : UnitAddCircle) := by
  let x : UnitAddCircle := ((1 / 3 : ℝ) : UnitAddCircle)
  let y : UnitAddCircle := ((2 / 3 : ℝ) : UnitAddCircle)
  let f : Fin 2 → UnitAddCircle := ![x, y]
  have hf_mono : StrictMono (unitCircleRep ∘ f) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    exact unitCircleLt_third_two_thirds
  have hf_range : Set.range f = ({y, x} : Finset UnitAddCircle) := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨hk, hExt⟩ := circleFinsetSorted_ext hf_mono hf_range
  exact ⟨hk, (hExt 0).symm, (hExt 1).symm⟩

end UnitCircleRepAndOrder

/-! ### Base-$d$ periodic $q$-tuples, shift equivariance, and lexicographic order -/

section BaseDPeriodicTuples
/-- Base-$d$ integer represented by a $q$-periodic digit tuple
$a : \mathbb{Z}/q\mathbb{Z} \to \mathrm{Fin}\, d$. -/
@[expose] def periodicTupleNat (d q : ℕ) (a : ZMod q → Fin d) : ℕ :=
  ∑ i : Fin q, (a i.val : ℕ) * d ^ (q - 1 - i.val)

/-- Definitional equality for `periodicTupleNat`. -/
lemma periodicTupleNat_def (d q : ℕ) (a : ZMod q → Fin d) :
    periodicTupleNat d q a = ∑ i : Fin q, (a i.val : ℕ) * d ^ (q - 1 - i.val) := rfl

/-- Real value in $[0, 1]$ represented by a $q$-periodic base-$d$ digit tuple. -/
@[expose] noncomputable def periodicTupleReal (d q : ℕ) (a : ZMod q → Fin d) : ℝ :=
  (periodicTupleNat d q a : ℝ) / ((d : ℝ) ^ q - 1)

/-- Definitional equality for `periodicTupleReal`. -/
lemma periodicTupleReal_def (d q : ℕ) (a : ZMod q → Fin d) :
    periodicTupleReal d q a = (periodicTupleNat d q a : ℝ) / ((d : ℝ) ^ q - 1) := rfl

/-- Point on `UnitAddCircle` with $q$-periodic base-$d$ expansion
$a : \mathbb{Z}/q\mathbb{Z} \to \mathrm{Fin}\, d$. -/
@[expose] noncomputable def periodicTuple (d q : ℕ) (a : ZMod q → Fin d) : UnitAddCircle :=
  (periodicTupleReal d q a : UnitAddCircle)

/-- Definitional equality for `periodicTuple`. -/
lemma periodicTuple_def (d q : ℕ) (a : ZMod q → Fin d) :
    periodicTuple d q a = (periodicTupleReal d q a : UnitAddCircle) := rfl

private lemma sum_digits_lt_pow (d q : ℕ) (f : ℕ → ℕ) (hf : ∀ i < q, f i < d) :
    ∑ i ∈ Finset.range q, f i * d ^ (q - 1 - i) < d ^ q := by
  induction q generalizing f with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range q, f (i + 1) * d ^ (q + 1 - 1 - (i + 1)) < d ^ q := by
      have hcongr : ∑ i ∈ Finset.range q, f (i + 1) * d ^ (q + 1 - 1 - (i + 1)) =
          ∑ i ∈ Finset.range q, f (i + 1) * d ^ (q - 1 - i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
      rw [hcongr]
      exact ih (fun i ↦ f (i + 1)) fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)
    have h0 : f 0 < d := hf 0 (Nat.zero_lt_succ q)
    calc (∑ i ∈ Finset.range q, f (i + 1) * d ^ (q + 1 - 1 - (i + 1))) + f 0 * d ^ (q + 1 - 1 - 0)
        = (∑ i ∈ Finset.range q, f (i + 1) * d ^ (q + 1 - 1 - (i + 1))) + f 0 * d ^ q := by
          simp
      _ < d ^ q + f 0 * d ^ q := Nat.add_lt_add_right htail _
      _ = (1 + f 0) * d ^ q := by ring
      _ ≤ d * d ^ q := Nat.mul_le_mul_right _ (by omega : 1 + f 0 ≤ d)
      _ = d ^ (q + 1) := (pow_succ' d q).symm

/-- For every base $d$ and period $q$, `periodicTupleNat d q a < d ^ q`. -/
theorem periodicTupleNat_lt_pow {d q : ℕ} (a : ZMod q → Fin d) :
    periodicTupleNat d q a < d ^ q := by
  rw [periodicTupleNat_def, Fin.sum_univ_eq_sum_range (fun i ↦ (a i : ℕ) * d ^ (q - 1 - i)) q]
  exact sum_digits_lt_pow d q (fun i ↦ (a i : ℕ)) fun i _ ↦ (a i).isLt

private lemma sum_max_digits (d q : ℕ) (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range q, (d - 1) * d ^ (q - 1 - i) = d ^ q - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ']
    have hpow : 1 ≤ d ^ q := Nat.one_le_pow q d hd
    have htail : ∑ i ∈ Finset.range q, (d - 1) * d ^ (q + 1 - 1 - (i + 1)) = d ^ q - 1 := by
      have hcongr : ∑ i ∈ Finset.range q, (d - 1) * d ^ (q + 1 - 1 - (i + 1)) =
          ∑ i ∈ Finset.range q, (d - 1) * d ^ (q - 1 - i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
      rw [hcongr, ih]
    rw [htail, show q + 1 - 1 - 0 = q by simp, pow_succ']
    zify [hpow, hd, show 1 ≤ d * d ^ q from Nat.mul_pos hd hpow]
    ring

private lemma pow_sub_one_pos_real {d q : ℕ} (hd : 2 ≤ d) [NeZero q] :
    (0 : ℝ) < (d : ℝ) ^ q - 1 := by
  have h1 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 1 ≤ q := NeZero.pos q
  have hpow : (2 : ℝ) ≤ (d : ℝ) ^ q := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hq
      _ ≤ (d : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) h1 q
  linarith

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleNat d q a = 0` iff every digit is $0$. -/
theorem periodicTupleNat_eq_zero_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) : periodicTupleNat d q a = 0 ↔ ∀ i : ZMod q, (a i : ℕ) = 0 := by
  rw [periodicTupleNat_def, Finset.sum_eq_zero_iff]
  have hpow : ∀ i : Fin q, d ^ (q - 1 - i.val) ≠ 0 := fun i ↦ pow_ne_zero _ (by omega)
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h]⟩
  have hzero := h ⟨i.val, ZMod.val_lt i⟩ (Finset.mem_univ _)
  rcases mul_eq_zero.mp hzero with ha | hp
  · simpa [ZMod.natCast_zmod_val] using ha
  · exact False.elim (hpow ⟨i.val, ZMod.val_lt i⟩ hp)

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleNat d q a = d ^ q - 1` iff every digit is $d - 1$. -/
theorem periodicTupleNat_eq_pow_sub_one_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) :
    periodicTupleNat d q a = d ^ q - 1 ↔ ∀ i : ZMod q, (a i : ℕ) = d - 1 := by
  have hmax : ∑ i : Fin q, (d - 1) * d ^ (q - 1 - i.val) = d ^ q - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (d - 1) * d ^ (q - 1 - i)) q]
    exact sum_max_digits d q (by omega)
  refine ⟨fun h i ↦ ?_, fun h ↦ by
    rw [periodicTupleNat_def, ← hmax]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h]⟩
  by_contra hne
  let j : Fin q := ⟨i.val, ZMod.val_lt i⟩
  have hj_lt : (a j.val : ℕ) < d - 1 := by
    have hle : (a j.val : ℕ) ≤ d - 1 := Nat.le_sub_one_of_lt (a j.val).isLt
    have hne' : (a j.val : ℕ) ≠ d - 1 := by simpa [j, ZMod.natCast_zmod_val] using hne
    omega
  have hsum_lt : periodicTupleNat d q a < ∑ k : Fin q, (d - 1) * d ^ (q - 1 - k.val) := by
    rw [periodicTupleNat_def]
    exact Finset.sum_lt_sum
      (fun k _ ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (a k.val).isLt))
      ⟨j, Finset.mem_univ j, Nat.mul_lt_mul_of_pos_right hj_lt (pow_pos (by omega) _)⟩
  rw [hmax, h] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleReal d q a` is nonnegative. -/
theorem periodicTupleReal_nonneg {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    0 ≤ periodicTupleReal d q a :=
  div_nonneg (Nat.cast_nonneg _) (pow_sub_one_pos_real hd).le

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleReal d q a ≤ 1`. -/
theorem periodicTupleReal_le_one {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    periodicTupleReal d q a ≤ 1 := by
  rw [periodicTupleReal_def, div_le_one (pow_sub_one_pos_real hd)]
  have hle : periodicTupleNat d q a ≤ d ^ q - 1 :=
    Nat.le_sub_one_of_lt (periodicTupleNat_lt_pow a)
  have hpow : 1 ≤ d ^ q := Nat.one_le_pow q d (by omega)
  have hle_int : (periodicTupleNat d q a : ℤ) ≤ (d : ℤ) ^ q - 1 := by
    zify [hpow] at hle
    exact hle
  exact_mod_cast hle_int

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleReal d q a < 1` iff some digit is $< d - 1$. -/
theorem periodicTupleReal_lt_one_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    periodicTupleReal d q a < 1 ↔ ∃ i : ZMod q, (a i : ℕ) < d - 1 := by
  rw [periodicTupleReal_def, div_lt_one (pow_sub_one_pos_real hd)]
  have hpow : 1 ≤ d ^ q := Nat.one_le_pow q d (by omega)
  have hlt : (periodicTupleNat d q a : ℝ) < (d : ℝ) ^ q - 1 ↔
      periodicTupleNat d q a < d ^ q - 1 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_pow, ← Nat.cast_sub hpow, Nat.cast_lt]
  have hle : periodicTupleNat d q a ≤ d ^ q - 1 :=
    Nat.le_sub_one_of_lt (periodicTupleNat_lt_pow a)
  rw [hlt, lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    periodicTupleNat_eq_pow_sub_one_iff hd a, not_forall]
  refine exists_congr fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ hi.ne⟩
  exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (a i).isLt) hi

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleReal d q a = 0` iff every digit is $0$. -/
theorem periodicTupleReal_eq_zero_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    periodicTupleReal d q a = 0 ↔ ∀ i : ZMod q, (a i : ℕ) = 0 := by
  rw [periodicTupleReal_def, div_eq_zero_iff, or_iff_left (pow_sub_one_pos_real hd).ne',
    Nat.cast_eq_zero, periodicTupleNat_eq_zero_iff hd]

/-- For $2 \le d$ and $q \ne 0$, `periodicTupleReal d q a = 1` iff every digit is $d - 1$. -/
theorem periodicTupleReal_eq_one_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    periodicTupleReal d q a = 1 ↔ ∀ i : ZMod q, (a i : ℕ) = d - 1 := by
  have hne_iff : ¬ periodicTupleReal d q a = 1 ↔ periodicTupleReal d q a < 1 :=
    ⟨fun hne ↦ lt_of_le_of_ne (periodicTupleReal_le_one hd a) hne, ne_of_lt⟩
  rw [← not_iff_not, hne_iff, periodicTupleReal_lt_one_iff hd, not_forall]
  refine exists_congr fun i ↦ ⟨fun hi ↦ hi.ne, fun hi ↦ ?_⟩
  exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (a i).isLt) hi

/-- For $2 \le d$ and $q \ne 0$, `periodicTuple d q a = 0` iff all digits are $0$ or all digits are
$d - 1$. -/
theorem periodicTuple_eq_zero_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    periodicTuple d q a = 0 ↔
      (∀ i : ZMod q, (a i : ℕ) = 0) ∨ (∀ i : ZMod q, (a i : ℕ) = d - 1) := by
  rw [periodicTuple_def, ← periodicTupleReal_eq_zero_iff hd a,
    ← periodicTupleReal_eq_one_iff hd a]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h
    rw [zsmul_one] at hk
    have h0 : 0 ≤ (k : ℝ) := hk.symm ▸ periodicTupleReal_nonneg hd a
    have h1 : (k : ℝ) ≤ 1 := hk.symm ▸ periodicTupleReal_le_one hd a
    have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast h0
    have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast h1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl (by simpa using hk.symm)
    · exact Or.inr (by simpa using hk.symm)
  · rintro (h | h)
    · rw [h, AddCircle.coe_zero]
    · rw [h, AddCircle.coe_period]

/-- Whenever some digit of `a` is $< d - 1$, `unitCircleRep (periodicTuple d q a)` equals
`periodicTupleReal d q a`. -/
theorem unitCircleRep_periodicTuple {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a : ZMod q → Fin d} (ha : ∃ i : ZMod q, (a i : ℕ) < d - 1) :
    unitCircleRep (periodicTuple d q a) = periodicTupleReal d q a := by
  rw [periodicTuple_def]
  exact unitCircleRep_coe_of_mem_Ico
    ⟨periodicTupleReal_nonneg hd a, (periodicTupleReal_lt_one_iff hd a).mpr ha⟩

private lemma mul_periodicTupleNat_succ (d m : ℕ) (hd : 1 ≤ d) (a : ZMod (m + 1) → Fin d) :
    d * periodicTupleNat d (m + 1) a =
      (a 0 : ℕ) * (d ^ (m + 1) - 1) + periodicTupleNat d (m + 1) (fun i ↦ a (i + 1)) := by
  have h1 : periodicTupleNat d (m + 1) a =
      (∑ i ∈ Finset.range m, (a (i + 1 : ℕ) : ℕ) * d ^ (m - 1 - i)) + (a 0 : ℕ) * d ^ m := by
    rw [periodicTupleNat_def,
      Fin.sum_univ_eq_sum_range (fun i ↦ (a i : ℕ) * d ^ (m + 1 - 1 - i)) (m + 1),
      Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_zero]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
    rw [show m - (i + 1) = m - 1 - i by omega, Nat.cast_add, Nat.cast_one]
  have h2 : periodicTupleNat d (m + 1) (fun i ↦ a (i + 1)) =
      (∑ i ∈ Finset.range m, (a (i + 1 : ℕ) : ℕ) * d ^ (m - i)) + (a 0 : ℕ) := by
    rw [periodicTupleNat_def,
      Fin.sum_univ_eq_sum_range (fun i ↦ (a ((i : ZMod (m + 1)) + 1) : ℕ) * d ^ (m + 1 - 1 - i))
        (m + 1),
      Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
    · rw [Nat.cast_add, Nat.cast_one]
    · have hm : ((m : ZMod (m + 1)) + 1) = 0 := by
        calc ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) := by push_cast; rfl
          _ = 0 := ZMod.natCast_self (m + 1)
      rw [hm]
  have hsum_mul : d * ∑ i ∈ Finset.range m, (a (i + 1 : ℕ) : ℕ) * d ^ (m - 1 - i) =
      ∑ i ∈ Finset.range m, (a (i + 1 : ℕ) : ℕ) * d ^ (m - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ']
    ring
  rw [h1, mul_add, hsum_mul, h2]
  have hpow : 1 ≤ d ^ (m + 1) := Nat.one_le_pow (m + 1) d hd
  have hmul : d * ((a 0 : ℕ) * d ^ m) = (a 0 : ℕ) * d ^ (m + 1) := by
    rw [pow_succ']; ring
  rw [hmul]
  zify [hpow]
  ring

private lemma mul_periodicTupleNat {d q : ℕ} (hd : 1 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    d * periodicTupleNat d q a =
      (a 0 : ℕ) * (d ^ q - 1) + periodicTupleNat d q (fun i ↦ a (i + 1)) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  clear ‹NeZero q›
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  exact mul_periodicTupleNat_succ d m hd a

/-- Scaling identity: $d \cdot \mathrm{periodicTupleReal}(d, q, a) = a_0 +
\mathrm{periodicTupleReal}(d, q, \sigma a)$. -/
theorem periodicTupleReal_mul_cast {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    (d : ℝ) * periodicTupleReal d q a =
      ((a 0 : ℕ) : ℝ) + periodicTupleReal d q (fun i ↦ a (i + 1)) := by
  have hden : (d : ℝ) ^ q - 1 ≠ 0 := (pow_sub_one_pos_real hd).ne'
  have hpow : 1 ≤ d ^ q := Nat.one_le_pow q d (by omega)
  have hnat := mul_periodicTupleNat (by omega) a
  have hreal : (d : ℝ) * (periodicTupleNat d q a : ℝ) =
      ((a 0 : ℕ) : ℝ) * ((d : ℝ) ^ q - 1) +
        (periodicTupleNat d q (fun i ↦ a (i + 1)) : ℝ) := by
    exact_mod_cast (by zify [hpow] at hnat ⊢; exact hnat)
  rw [periodicTupleReal_def, periodicTupleReal_def]
  field_simp [hden]
  linarith

/-- Shift equivariance of `periodicTuple` under `circleMulMap d`. -/
theorem circleMulMap_periodicTuple {d q : ℕ} (hd : 2 ≤ d) [NeZero q] (a : ZMod q → Fin d) :
    circleMulMap d (periodicTuple d q a) = periodicTuple d q (fun i ↦ a (i + 1)) := by
  rw [periodicTuple_def, circleMulMap_coe, periodicTupleReal_mul_cast hd a, add_comm,
    ← Int.cast_natCast (a 0 : ℕ), UnitAddCircle.coe_add_int, ← periodicTuple_def]

/-- $k$-step shift equivariance of `periodicTuple` under `(circleMulMap d)^[k]`. -/
theorem iterate_circleMulMap_periodicTuple {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) (k : ℕ) :
    (circleMulMap d)^[k] (periodicTuple d q a) = periodicTuple d q (fun i ↦ a (i + k)) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, circleMulMap_periodicTuple hd]
    refine congrArg (periodicTuple d q) (funext fun i ↦ ?_)
    congr 1
    push_cast
    ring

/-- Every `periodicTuple d q a` is a $q$-periodic point of `circleMulMap d`. -/
theorem iterate_q_circleMulMap_periodicTuple {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) :
    (circleMulMap d)^[q] (periodicTuple d q a) = periodicTuple d q a := by
  rw [iterate_circleMulMap_periodicTuple hd a q]
  simp

private lemma digits_lt_iff_lex (d q : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < q, f i < d) (hg : ∀ i < q, g i < d) :
    ∑ i ∈ Finset.range q, f i * d ^ (q - 1 - i) <
        ∑ i ∈ Finset.range q, g i * d ^ (q - 1 - i) ↔
      ∃ j < q, (∀ i < j, f i = g i) ∧ f j < g j := by
  induction q generalizing f g with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    let F := ∑ i ∈ Finset.range q, f (i + 1) * d ^ (q - 1 - i)
    let G := ∑ i ∈ Finset.range q, g (i + 1) * d ^ (q - 1 - i)
    have hF_eq : ∑ i ∈ Finset.range q, f (i + 1) * d ^ (q + 1 - 1 - (i + 1)) = F :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
    have hG_eq : ∑ i ∈ Finset.range q, g (i + 1) * d ^ (q + 1 - 1 - (i + 1)) = G :=
      Finset.sum_congr rfl fun i _ ↦ by rw [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
    have hF : F < d ^ q :=
      sum_digits_lt_pow d q (fun i ↦ f (i + 1)) fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi)
    have hG : G < d ^ q :=
      sum_digits_lt_pow d q (fun i ↦ g (i + 1)) fun i hi ↦ hg (i + 1) (Nat.succ_lt_succ hi)
    rw [hF_eq, hG_eq, show q + 1 - 1 - 0 = q by simp]
    rcases lt_trichotomy (f 0) (g 0) with hlt | heq | hgt
    · constructor
      · intro _; exact ⟨0, Nat.zero_lt_succ q, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hlt⟩
      · intro _
        calc F + f 0 * d ^ q < d ^ q + f 0 * d ^ q := Nat.add_lt_add_right hF _
          _ = (1 + f 0) * d ^ q := by ring
          _ ≤ g 0 * d ^ q := Nat.mul_le_mul_right _ (by omega : 1 + f 0 ≤ g 0)
          _ ≤ G + g 0 * d ^ q := Nat.le_add_left _ _
    · rw [heq, Nat.add_lt_add_iff_right]
      rw [ih (fun i ↦ f (i + 1)) (fun i ↦ g (i + 1))
        (fun i hi ↦ hf (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ hg (i + 1) (Nat.succ_lt_succ hi))]
      refine ⟨fun ⟨j, hj, hpre, hfg⟩ ↦ ⟨j + 1, Nat.succ_lt_succ hj, fun i hi ↦ ?_, hfg⟩,
        fun ⟨j, hj, hpre, hfg⟩ ↦ ?_⟩
      · cases i with
        | zero => exact heq
        | succ i => exact hpre i (Nat.lt_of_succ_lt_succ hi)
      · cases j with
        | zero => exact absurd hfg (by rw [heq]; exact lt_irrefl _)
        | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hj,
            fun i hi ↦ hpre (i + 1) (Nat.succ_lt_succ hi), hfg⟩
    · constructor
      · intro h
        have hopp : G + g 0 * d ^ q < F + f 0 * d ^ q := by
          calc G + g 0 * d ^ q < d ^ q + g 0 * d ^ q := Nat.add_lt_add_right hG _
            _ = (1 + g 0) * d ^ q := by ring
            _ ≤ f 0 * d ^ q := Nat.mul_le_mul_right _ (by omega : 1 + g 0 ≤ f 0)
            _ ≤ F + f 0 * d ^ q := Nat.le_add_left _ _
        exact False.elim (lt_asymm h hopp)
      · rintro ⟨j, -, hpre, hfg⟩
        cases j with
        | zero => exact False.elim (lt_asymm hfg hgt)
        | succ j => exact False.elim (hgt.ne' (hpre 0 (Nat.zero_lt_succ j)))

/-- Lexicographic order equivalence for `periodicTupleNat`. -/
theorem periodicTupleNat_lt_iff_lex {d q : ℕ} (a b : ZMod q → Fin d) :
    periodicTupleNat d q a < periodicTupleNat d q b ↔
      ∃ j : Fin q, (∀ i < j, a i.val = b i.val) ∧ a j.val < b j.val := by
  rw [periodicTupleNat_def, periodicTupleNat_def,
    Fin.sum_univ_eq_sum_range (fun i ↦ (a i : ℕ) * d ^ (q - 1 - i)) q,
    Fin.sum_univ_eq_sum_range (fun i ↦ (b i : ℕ) * d ^ (q - 1 - i)) q,
    digits_lt_iff_lex d q (fun i ↦ (a i : ℕ)) (fun i ↦ (b i : ℕ))
      (fun i _ ↦ (a i).isLt) (fun i _ ↦ (b i).isLt)]
  refine ⟨fun ⟨j, hj, hpre, hlt⟩ ↦ ⟨⟨j, hj⟩, fun i hi ↦ ?_, hlt⟩,
    fun ⟨j, hpre, hlt⟩ ↦ ⟨j.val, j.isLt, fun i hi ↦ ?_, hlt⟩⟩
  · exact Fin.ext (hpre i.val hi)
  · exact congrArg Fin.val (hpre ⟨i, hi.trans j.isLt⟩ hi)

/-- Injectivity of `periodicTupleNat d q` on `ZMod q → Fin d` whenever $q \ne 0$. -/
theorem periodicTupleNat_injective {d q : ℕ} [NeZero q] :
    Function.Injective (periodicTupleNat d q) := by
  intro a b hab
  by_contra hne
  have hex : ∃ i : Fin q, a i.val ≠ b i.val := by
    by_contra h
    push Not at h
    exact hne (funext fun x ↦ by
      simpa [ZMod.natCast_zmod_val] using h ⟨x.val, ZMod.val_lt x⟩)
  let S : Finset (Fin q) := Finset.univ.filter (fun i : Fin q ↦ a i.val ≠ b i.val)
  have hS : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j : Fin q := S.min' hS
  have hj_mem : j ∈ S := Finset.min'_mem S hS
  have hj_ne : a j.val ≠ b j.val := (Finset.mem_filter.mp hj_mem).2
  have hpre : ∀ i < j, a i.val = b i.val := fun i hij ↦ by
    by_contra hne_i
    exact absurd hij (not_lt.mpr (Finset.min'_le S i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩)))
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · have hlt_nat := (periodicTupleNat_lt_iff_lex a b).mpr ⟨j, hpre, hlt⟩
    rw [hab] at hlt_nat
    exact lt_irrefl _ hlt_nat
  · have hlt_nat := (periodicTupleNat_lt_iff_lex b a).mpr ⟨j, fun i hi ↦ (hpre i hi).symm, hgt⟩
    rw [hab] at hlt_nat
    exact lt_irrefl _ hlt_nat

/-- Lexicographic strict inequality implies `unitCircleLt` whenever `b` omits the all-$(d - 1)$
tuple. -/
theorem unitCircleLt_periodicTuple_of_lex {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a b : ZMod q → Fin d} (hb : ∃ j : ZMod q, (b j : ℕ) < d - 1)
    (hlex : ∃ j : Fin q, (∀ i < j, a i.val = b i.val) ∧ a j.val < b j.val) :
    unitCircleLt (periodicTuple d q a) (periodicTuple d q b) := by
  obtain ⟨j, hpre, hj⟩ := hlex
  have ha : ∃ i : ZMod q, (a i : ℕ) < d - 1 :=
    ⟨j.val, Nat.lt_of_lt_of_le hj (Nat.le_sub_one_of_lt (b j.val).isLt)⟩
  rw [unitCircleLt_iff, unitCircleRep_periodicTuple hd ha, unitCircleRep_periodicTuple hd hb,
    periodicTupleReal_def, periodicTupleReal_def,
    div_lt_div_iff_of_pos_right (pow_sub_one_pos_real hd), Nat.cast_lt]
  exact (periodicTupleNat_lt_iff_lex a b).mpr ⟨j, hpre, hj⟩

/-- Equivalence between `unitCircleLt` and lexicographic order for base-$d$ periodic $q$-tuples
omitting the constant maximal tuple $(d - 1, \dots, d - 1)$. -/
theorem unitCircleLt_periodicTuple_iff_lex {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a b : ZMod q → Fin d} (ha : ∃ i : ZMod q, (a i : ℕ) < d - 1)
    (hb : ∃ j : ZMod q, (b j : ℕ) < d - 1) :
    unitCircleLt (periodicTuple d q a) (periodicTuple d q b) ↔
      ∃ j : Fin q, (∀ i < j, a i.val = b i.val) ∧ a j.val < b j.val := by
  rw [unitCircleLt_iff, unitCircleRep_periodicTuple hd ha, unitCircleRep_periodicTuple hd hb,
    periodicTupleReal_def, periodicTupleReal_def,
    div_lt_div_iff_of_pos_right (pow_sub_one_pos_real hd), Nat.cast_lt,
    periodicTupleNat_lt_iff_lex]

/-- `periodicTuple d q` is injective on $q$-tuples omitting the all-$(d - 1)$ tuple. -/
theorem periodicTuple_injOn (d q : ℕ) (hd : 2 ≤ d) [NeZero q] :
    Set.InjOn (periodicTuple d q) { a : ZMod q → Fin d | ∃ i : ZMod q, (a i : ℕ) < d - 1 } := by
  intro a ha b hb hab
  have hrep : unitCircleRep (periodicTuple d q a) = unitCircleRep (periodicTuple d q b) :=
    congrArg unitCircleRep hab
  rw [unitCircleRep_periodicTuple hd ha, unitCircleRep_periodicTuple hd hb,
    periodicTupleReal_def, periodicTupleReal_def] at hrep
  have hnat : periodicTupleNat d q a = periodicTupleNat d q b := by
    exact_mod_cast (div_left_inj₀ (pow_sub_one_pos_real hd).ne').mp hrep
  exact periodicTupleNat_injective hnat

end BaseDPeriodicTuples

/-! ### Bijection with periodic points, open intervals, and minimal period -/

section PeriodicPointsAndMinimalPeriod
/-- Base-$d$ digit expansion of $n \in \mathbb{N}$ as a cyclic $q$-tuple. -/
@[expose] def periodicTupleDigits (d q n : ℕ) (hd : 0 < d) : ZMod q → Fin d :=
  fun i ↦ ⟨(n / d ^ (q - 1 - i.val)) % d, Nat.mod_lt _ hd⟩

/-- Definitional equality for `periodicTupleDigits`. -/
lemma periodicTupleDigits_def (d q n : ℕ) (hd : 0 < d) :
    periodicTupleDigits d q n hd = fun i ↦ ⟨(n / d ^ (q - 1 - i.val)) % d, Nat.mod_lt _ hd⟩ :=
  rfl

/-- Digit value of `periodicTupleDigits d q n hd` at index `i : ZMod q`. -/
@[simp, grind =] lemma val_periodicTupleDigits (d q n : ℕ) (hd : 0 < d) (i : ZMod q) :
    ((periodicTupleDigits d q n hd i : Fin d) : ℕ) = (n / d ^ (q - 1 - i.val)) % d := rfl

private lemma sum_digitsOfNat (d q n : ℕ) (hd : 0 < d) (hn : n < d ^ q) :
    ∑ i ∈ Finset.range q, ((n / d ^ (q - 1 - i)) % d) * d ^ (q - 1 - i) = n := by
  induction q generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ q ih =>
    rw [Finset.sum_range_succ']
    have hq_pos : 0 < d ^ q := pow_pos hd q
    have hdiv_lt : n / d ^ q < d := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have hmod_lt : n % d ^ q < d ^ q := Nat.mod_lt n hq_pos
    have htail : ∑ i ∈ Finset.range q,
        ((n / d ^ (q + 1 - 1 - (i + 1))) % d) * d ^ (q + 1 - 1 - (i + 1)) = n % d ^ q := by
      have hcong : ∑ i ∈ Finset.range q,
          ((n / d ^ (q + 1 - 1 - (i + 1))) % d) * d ^ (q + 1 - 1 - (i + 1)) =
          ∑ i ∈ Finset.range q, (((n % d ^ q) / d ^ (q - 1 - i)) % d) * d ^ (q - 1 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiq : i < q := Finset.mem_range.mp hi
        rw [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
        set r := q - 1 - i
        have hrq : r < q := by omega
        have hpow_eq : d ^ q = d ^ r * (d * d ^ (q - 1 - r)) := by
          rw [← pow_succ', ← pow_add, show r + (q - 1 - r + 1) = q by omega]
        have hn_decomp : n = d ^ r * ((n / d ^ q) * (d * d ^ (q - 1 - r))) + n % d ^ q := by
          calc n = d ^ q * (n / d ^ q) + n % d ^ q := (Nat.div_add_mod n (d ^ q)).symm
            _ = (d ^ r * (d * d ^ (q - 1 - r))) * (n / d ^ q) + n % d ^ q := by rw [hpow_eq]
            _ = d ^ r * ((n / d ^ q) * (d * d ^ (q - 1 - r))) + n % d ^ q := by ring
        have hdiv : n / d ^ r = d * ((n / d ^ q) * d ^ (q - 1 - r)) + (n % d ^ q) / d ^ r := by
          nth_rw 1 [hn_decomp]
          rw [Nat.mul_add_div (pow_pos hd r)]
          ring
        rw [hdiv, Nat.mul_add_mod]
      rw [hcong]
      exact ih (n % d ^ q) hmod_lt
    rw [htail, show q + 1 - 1 - 0 = q by simp, Nat.mod_eq_of_lt hdiv_lt, Nat.mod_add_div']

/-- Reconstructing `periodicTupleNat` from `periodicTupleDigits d q n` recovers `n` whenever
$n < d^q$. -/
theorem periodicTupleNat_periodicTupleDigits (d q n : ℕ) (hd : 0 < d)
    (hn : n < d ^ q) : periodicTupleNat d q (periodicTupleDigits d q n hd) = n := by
  rw [periodicTupleNat_def,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ ((periodicTupleDigits d q n hd i : Fin d) : ℕ) * d ^ (q - 1 - i)) q]
  have hcongr : ∑ i ∈ Finset.range q,
      ((periodicTupleDigits d q n hd i : Fin d) : ℕ) * d ^ (q - 1 - i) =
      ∑ i ∈ Finset.range q, ((n / d ^ (q - 1 - i)) % d) * d ^ (q - 1 - i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [periodicTupleDigits, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  rw [hcongr]
  exact sum_digitsOfNat d q n hd hn

/-- Digit-extraction recovery for $q$-periodic points of `circleMulMap d`: setting
$n = \lfloor (d^q - 1)\, \mathrm{unitCircleRep}(t) \rfloor$ yields $n < d^q - 1$, a digit tuple
omitting $(d - 1, \dots, d - 1)$, and `periodicTuple` evaluation equal to `t`. -/
theorem periodicTuple_periodicTupleDigits_of_iterate_eq {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (t : { t : UnitAddCircle // (circleMulMap d)^[q] t = t }) :
    let n := Int.toNat ⌊((d : ℝ) ^ q - 1) * unitCircleRep t.val⌋
    n < d ^ q - 1 ∧
      periodicTuple d q (periodicTupleDigits d q n (by omega)) = t.val ∧
      ∃ i : ZMod q, (periodicTupleDigits d q n (by omega) i : ℕ) < d - 1 := by
  have ht_mul : circleMulMap (d ^ q) t.val = t.val := by
    rw [← circleMulMap_iterate d q]; exact t.property
  have hcoe_eq : (((d ^ q : ℕ) : ℝ) * unitCircleRep t.val : UnitAddCircle) =
      (unitCircleRep t.val : UnitAddCircle) := by
    rw [← circleMulMap_coe (d ^ q) (unitCircleRep t.val), coe_unitCircleRep, ht_mul]
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hcoe_eq
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ q - 1 := pow_sub_one_pos_real hd
  have hk_eq : ((d : ℝ) ^ q - 1) * unitCircleRep t.val = (k : ℝ) := by
    push_cast at hk; linarith
  have hk_lo : (0 : ℤ) ≤ k := by
    exact_mod_cast (hk_eq ▸ mul_nonneg hden_pos.le (unitCircleRep_nonneg t.val) : (0 : ℝ) ≤ k)
  have hpow : 1 ≤ d ^ q := Nat.one_le_pow q d (by omega)
  have hk_hi : k < ((d ^ q - 1 : ℕ) : ℤ) := by
    have hlt : (k : ℝ) < ((d ^ q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one, ← hk_eq]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (unitCircleRep_lt_one t.val) hden_pos
    exact_mod_cast hlt
  have hn_eq : Int.toNat ⌊((d : ℝ) ^ q - 1) * unitCircleRep t.val⌋ = k.toNat := by
    rw [hk_eq, Int.floor_intCast]
  set n := Int.toNat ⌊((d : ℝ) ^ q - 1) * unitCircleRep t.val⌋
  have hn_lt : n < d ^ q - 1 := by
    rw [hn_eq]
    exact (Int.toNat_lt hk_lo).mpr hk_hi
  have hn_real : (n : ℝ) = ((d : ℝ) ^ q - 1) * unitCircleRep t.val := by
    rw [hn_eq, hk_eq]
    exact_mod_cast Int.toNat_of_nonneg hk_lo
  have hnat_eq : periodicTupleNat d q (periodicTupleDigits d q n (by omega)) = n :=
    periodicTupleNat_periodicTupleDigits d q n (by omega) (by omega)
  have hreal_eq : periodicTupleReal d q (periodicTupleDigits d q n (by omega)) =
      unitCircleRep t.val := by
    rw [periodicTupleReal_def, hnat_eq, hn_real, mul_div_cancel_left₀ _ hden_pos.ne']
  have hcirc_eq : periodicTuple d q (periodicTupleDigits d q n (by omega)) = t.val := by
    rw [periodicTuple_def, hreal_eq, coe_unitCircleRep]
  have hex_lt : ∃ i : ZMod q, (periodicTupleDigits d q n (by omega) i : ℕ) < d - 1 := by
    rw [← periodicTupleReal_lt_one_iff hd, hreal_eq]
    exact unitCircleRep_lt_one t.val
  exact ⟨hn_lt, hcirc_eq, hex_lt⟩

/-- Canonical bijection between $q$-periodic points of `circleMulMap d` ($d \ge 2$, $q \ne 0$) and
base-$d$ periodic $q$-tuples omitting the all-$(d - 1)$ tuple. -/
@[expose] noncomputable def periodicPtsEquivPeriodicTuple (d q : ℕ) (hd : 2 ≤ d) [NeZero q] :
    { t : UnitAddCircle // (circleMulMap d)^[q] t = t } ≃
      { a : ZMod q → Fin d // ∃ i : ZMod q, (a i : ℕ) < d - 1 } where
  toFun t :=
    ⟨periodicTupleDigits d q (Int.toNat ⌊((d : ℝ) ^ q - 1) * unitCircleRep t.val⌋) (by omega),
      (periodicTuple_periodicTupleDigits_of_iterate_eq hd t).2.2⟩
  invFun a := ⟨periodicTuple d q a.val, iterate_q_circleMulMap_periodicTuple hd a.val⟩
  left_inv t := Subtype.ext (periodicTuple_periodicTupleDigits_of_iterate_eq hd t).2.1
  right_inv a := by
    apply Subtype.ext
    refine periodicTuple_injOn d q hd (periodicTuple_periodicTupleDigits_of_iterate_eq hd
      ⟨periodicTuple d q a.val, iterate_q_circleMulMap_periodicTuple hd a.val⟩).2.2 a.property ?_
    exact (periodicTuple_periodicTupleDigits_of_iterate_eq hd
      ⟨periodicTuple d q a.val, iterate_q_circleMulMap_periodicTuple hd a.val⟩).2.1

/-- Evaluation of `(periodicPtsEquivPeriodicTuple d q hd).symm a` in `UnitAddCircle`. -/
@[simp] theorem periodicPtsEquivPeriodicTuple_symm_coe (d q : ℕ) (hd : 2 ≤ d) [NeZero q]
    (a : { a : ZMod q → Fin d // ∃ i : ZMod q, (a i : ℕ) < d - 1 }) :
    ((periodicPtsEquivPeriodicTuple d q hd).symm a : UnitAddCircle) = periodicTuple d q a.val :=
  rfl

/-- Applying `periodicTuple d q` to `periodicPtsEquivPeriodicTuple d q hd t` recovers `t.val`. -/
@[simp] theorem periodicTuple_periodicPtsEquivPeriodicTuple (d q : ℕ) (hd : 2 ≤ d) [NeZero q]
    (t : { t : UnitAddCircle // (circleMulMap d)^[q] t = t }) :
    periodicTuple d q (periodicPtsEquivPeriodicTuple d q hd t).val = t.val :=
  congrArg Subtype.val ((periodicPtsEquivPeriodicTuple d q hd).symm_apply_apply t)

/-- Whenever `a` omits the all-$(d - 1)$ tuple, `periodicTupleReal d q a` lies in
$[a_0 / d, (a_0 + 1) / d)$. -/
theorem periodicTupleReal_mem_Ico {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a : ZMod q → Fin d} (ha : ∃ i : ZMod q, (a i : ℕ) < d - 1) :
    ((a 0 : ℕ) : ℝ) / d ≤ periodicTupleReal d q a ∧
      periodicTupleReal d q a < ((a 0 : ℕ) + 1 : ℝ) / d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  let a' : ZMod q → Fin d := fun i ↦ a (i + 1)
  have ha' : ∃ i : ZMod q, (a' i : ℕ) < d - 1 := by
    obtain ⟨i, hi⟩ := ha
    exact ⟨i - 1, by simpa [a'] using hi⟩
  have hmul := periodicTupleReal_mul_cast hd a
  have hlo : 0 ≤ periodicTupleReal d q a' := periodicTupleReal_nonneg hd a'
  have hhi : periodicTupleReal d q a' < 1 := (periodicTupleReal_lt_one_iff hd a').mpr ha'
  constructor
  · rw [div_le_iff₀' hd_pos]; linarith
  · rw [lt_div_iff₀' hd_pos]; linarith

/-- If both `periodicTuple d q a` and `circleMulMap d (periodicTuple d q a)` are nonzero, then
`periodicTupleReal d q a` lies in the open interval $(a_0 / d, (a_0 + 1) / d)$. -/
theorem periodicTupleReal_mem_Ioo_of_circleMulMap_ne_zero {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    {a : ZMod q → Fin d} (ht0 : periodicTuple d q a ≠ 0)
    (ht1 : circleMulMap d (periodicTuple d q a) ≠ 0) :
    ((a 0 : ℕ) : ℝ) / d < periodicTupleReal d q a ∧
      periodicTupleReal d q a < ((a 0 : ℕ) + 1 : ℝ) / d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have ha : ∃ i : ZMod q, (a i : ℕ) < d - 1 := by
    by_contra h
    push Not at h
    have hmax : ∀ i : ZMod q, (a i : ℕ) = d - 1 := fun i ↦
      le_antisymm (Nat.le_sub_one_of_lt (a i).isLt) (h i)
    exact ht0 ((periodicTuple_eq_zero_iff hd a).mpr (Or.inr hmax))
  let a' : ZMod q → Fin d := fun i ↦ a (i + 1)
  have ha'0 : periodicTuple d q a' ≠ 0 := by
    rwa [← circleMulMap_periodicTuple hd a]
  have hpos : 0 < periodicTupleReal d q a' := by
    refine lt_of_le_of_ne (periodicTupleReal_nonneg hd a') (Ne.symm fun h0 ↦ ha'0 ?_)
    exact (periodicTuple_eq_zero_iff hd a').mpr
      (Or.inl ((periodicTupleReal_eq_zero_iff hd a').mp h0))
  have hmul := periodicTupleReal_mul_cast hd a
  refine ⟨?_, (periodicTupleReal_mem_Ico hd ha).2⟩
  rw [div_lt_iff₀' hd_pos]
  linarith

private lemma periodicTuple_shift_eq_self_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) (r : ℕ) :
    periodicTuple d q (fun i ↦ a (i + r)) = periodicTuple d q a ↔
      (fun i ↦ a (i + r)) = a := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (periodicTuple d q) h⟩
  by_cases ha : ∃ i : ZMod q, (a i : ℕ) < d - 1
  · have hb : ∃ i : ZMod q, (a (i + r) : ℕ) < d - 1 := by
      obtain ⟨i, hi⟩ := ha
      exact ⟨i - r, by simpa using hi⟩
    exact periodicTuple_injOn d q hd hb ha h
  · push Not at ha
    have hmax : ∀ i : ZMod q, (a i : ℕ) = d - 1 := fun i ↦
      le_antisymm (Nat.le_sub_one_of_lt (a i).isLt) (ha i)
    exact funext fun i ↦ Fin.ext ((hmax (i + r)).trans (hmax i).symm)

/-- Minimal-period characterization: `Function.minimalPeriod (circleMulMap d) (periodicTuple d q a)`
equals $q$ if and only if no proper shift $0 < r < q$ fixes $a$. -/
theorem minimalPeriod_periodicTuple_eq_iff {d q : ℕ} (hd : 2 ≤ d) [NeZero q]
    (a : ZMod q → Fin d) :
    Function.minimalPeriod (circleMulMap d) (periodicTuple d q a) = q ↔
      ∀ r : ℕ, 0 < r → r < q → (fun i ↦ a (i + r)) ≠ a := by
  have hper : Function.IsPeriodicPt (circleMulMap d) q (periodicTuple d q a) :=
    iterate_q_circleMulMap_periodicTuple hd a
  have hpos : 0 < Function.minimalPeriod (circleMulMap d) (periodicTuple d q a) :=
    hper.minimalPeriod_pos (NeZero.pos q)
  have hle : Function.minimalPeriod (circleMulMap d) (periodicTuple d q a) ≤ q :=
    hper.minimalPeriod_le (NeZero.pos q)
  refine ⟨fun hmin r hr0 hrq heq ↦ ?_, fun hno ↦ ?_⟩
  · have hnot := Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hr0.ne' (hmin ▸ hrq)
    apply hnot
    change (circleMulMap d)^[r] (periodicTuple d q a) = periodicTuple d q a
    rw [iterate_circleMulMap_periodicTuple hd a r, heq]
  · by_contra hne
    have hlt : Function.minimalPeriod (circleMulMap d) (periodicTuple d q a) < q :=
      lt_of_le_of_ne hle hne
    have hmin_per : (circleMulMap d)^[Function.minimalPeriod (circleMulMap d) (periodicTuple d q a)]
        (periodicTuple d q a) = periodicTuple d q a :=
      Function.iterate_minimalPeriod
    rw [iterate_circleMulMap_periodicTuple hd a _, periodicTuple_shift_eq_self_iff hd] at hmin_per
    exact hno _ hpos hlt hmin_per

/-- The base-$2$ periodic tuple $(0, 1)_2$ has real value $1 / 3$. -/
theorem periodicTupleReal_two_two_zero_one :
    periodicTupleReal 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1) = 1 / 3 := by
  rw [periodicTupleReal_def, periodicTupleNat_def, Fin.sum_univ_two]
  norm_num

/-- The base-$2$ periodic tuple $(0, 1)_2$ equals $e(1/3)$ in `UnitAddCircle`. -/
theorem periodicTuple_two_two_zero_one :
    periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1) =
      ((1 / 3 : ℝ) : UnitAddCircle) := by
  rw [periodicTuple_def, periodicTupleReal_two_two_zero_one]

/-- The all-$1$ binary tuple $(1, 1)_2$ represents $0$ in `UnitAddCircle`. -/
theorem periodicTuple_two_two_one_one :
    periodicTuple 2 2 (fun _ : ZMod 2 ↦ (1 : Fin 2)) = 0 :=
  (periodicTuple_eq_zero_iff (d := 2) (q := 2) (by omega) _).mpr (Or.inr fun _ ↦ rfl)

/-- `circleMulMap 2` sends $e(1/3)$ to $e(2/3)$. -/
theorem circleMulMap_two_one_third :
    circleMulMap 2 ((1 / 3 : ℝ) : UnitAddCircle) = ((2 / 3 : ℝ) : UnitAddCircle) := by
  rw [circleMulMap_coe]
  norm_num

/-- The binary tuple $(0, 1)_2$ has minimal period $2$ under `circleMulMap 2`. -/
theorem minimalPeriod_two_two_zero_one :
    Function.minimalPeriod (circleMulMap 2)
      (periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1)) = 2 := by
  rw [minimalPeriod_periodicTuple_eq_iff (d := 2) (q := 2) (by omega)]
  intro r hr0 hr2 hshift
  obtain rfl : r = 1 := by omega
  have h0 := congr_fun hshift 0
  simp only [Nat.cast_one, zero_add, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] at h0
  exact absurd h0 (by decide)

/-- The binary tuple $(1, 1)_2$ does not have minimal period $2$ under `circleMulMap 2`. -/
theorem minimalPeriod_two_two_one_one_ne_two :
    Function.minimalPeriod (circleMulMap 2)
      (periodicTuple 2 2 (fun _ : ZMod 2 ↦ (1 : Fin 2))) ≠ 2 := by
  rw [ne_eq, minimalPeriod_periodicTuple_eq_iff (d := 2) (q := 2) (by omega)]
  push Not
  exact ⟨1, by omega, by omega, rfl⟩

/-- The binary tuple $(0, 1)_2$ precedes $(1, 0)_2$ in `unitCircleLt`. -/
theorem unitCircleLt_periodicTuple_zero_one_one_zero :
    unitCircleLt (periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1))
      (periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 1 else 0)) := by
  refine (unitCircleLt_periodicTuple_iff_lex (d := 2) (q := 2) (by omega)
    ⟨0, by decide⟩ ⟨1, by decide⟩).mpr ⟨0, fun i hi ↦ absurd hi (Fin.not_lt_zero i), by decide⟩

/-- $(1, 1)_2$ precedes $(0, 1)_2$ in `unitCircleLt` even though $(0, 1)_2$ precedes $(1, 1)_2$
lexicographically, showing the non-maximal digit hypothesis on `a` is necessary. -/
theorem unitCircleLt_periodicTuple_one_one_zero_one :
    unitCircleLt (periodicTuple 2 2 (fun _ : ZMod 2 ↦ (1 : Fin 2)))
      (periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1)) := by
  rw [periodicTuple_two_two_one_one, periodicTuple_two_two_zero_one, unitCircleLt_iff,
    unitCircleRep_zero, unitCircleRep_coe_of_mem_Ico (by norm_num)]
  norm_num

/-- $\neg \mathrm{unitCircleLt}((0, 1)_2, (1, 1)_2)$ despite
$(0, 1)_2 <_{\mathrm{lex}} (1, 1)_2$, showing the non-maximal digit hypothesis on `b` is
necessary. -/
theorem not_unitCircleLt_periodicTuple_zero_one_one_one :
    ¬ unitCircleLt (periodicTuple 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1))
      (periodicTuple 2 2 (fun _ : ZMod 2 ↦ (1 : Fin 2))) :=
  unitCircleLt_asymm unitCircleLt_periodicTuple_one_one_zero_one

/-- The binary tuple $(0, 1)_2$ satisfies $0 / 2 < x_{2,2}(0, 1) < 1 / 2$. -/
theorem periodicTupleReal_mem_Ioo_two_two_zero_one :
    (((fun i : ZMod 2 ↦ if i = 0 then (0 : Fin 2) else 1) 0 : ℕ) : ℝ) / 2 <
        periodicTupleReal 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1) ∧
      periodicTupleReal 2 2 (fun i : ZMod 2 ↦ if i = 0 then 0 else 1) <
        (((fun i : ZMod 2 ↦ if i = 0 then (0 : Fin 2) else 1) 0 : ℕ) + 1 : ℝ) / 2 := by
  rw [periodicTupleReal_two_two_zero_one]
  norm_num

/-- The binary tuple $(0, 0)_2$ does not satisfy strict containment $0 / 2 < x_{2,2}(0, 0)$. -/
theorem not_periodicTupleReal_mem_Ioo_two_two_zero_zero :
    ¬ (((fun _ : ZMod 2 ↦ (0 : Fin 2)) 0 : ℕ) : ℝ) / 2 <
      periodicTupleReal 2 2 (fun _ : ZMod 2 ↦ (0 : Fin 2)) := by
  have h0 : periodicTupleReal 2 2 (fun _ : ZMod 2 ↦ (0 : Fin 2)) = 0 :=
    (periodicTupleReal_eq_zero_iff (d := 2) (q := 2) (by omega) _).mpr fun _ ↦ rfl
  rw [h0]
  norm_num

end PeriodicPointsAndMinimalPeriod

end Dynamics
