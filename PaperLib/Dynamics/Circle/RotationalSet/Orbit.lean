module

public import PaperLib.Dynamics.Circle.RotationalSet.Itinerary
public import PaperLib.Dynamics.Topological.Embedding

/-!
# Spatial Ordering, Periodic Orbits, and Rotational Sets on the Circle

Canonical spatial ordering `Dynamics.spatialPoint` and gap index `Dynamics.gapIndexOf` on
`Finset UnitAddCircle`, universe-polymorphic finite periodic orbits (`Dynamics.IsPeriodicOrbit`
built on `Dynamics.forwardOrbit`), rotational periodic orbits (`Dynamics.IsRotationalOrbit`,
`Dynamics.orbitItinerary`) with itinerary and base-arc cardinality uniqueness, and rotational sets
(`Dynamics.IsRotationalSet`) with spatial group (`Dynamics.rotationalGroup`), orbit-slice
(`Dynamics.rotationalOrbitSlice`), and cyclic-order
(`Dynamics.isRotationalSet_of_strictMono_cyclic`) characterizations.

## Main declarations

- `Dynamics.spatialPoint`, `Dynamics.gapIndexOf`: spatial enumeration and gap-index counting on
  `Finset UnitAddCircle`.
- `Dynamics.IsPeriodicOrbit`, `Dynamics.orbitItinerary`, `Dynamics.IsRotationalOrbit`,
  `Dynamics.eq_of_isRotationalOrbit_of_baseDigit_eq`,
  `Dynamics.eq_of_isRotationalOrbit_of_arc_card_eq`: finite periodic orbits, rotational periodic
  orbits, and itinerary/interval-count uniqueness.
- `Dynamics.IsRotationalSet`, `Dynamics.rotationalGroup`, `Dynamics.rotationalOrbitSlice`,
  `Dynamics.isRotationalSet_iff_shift`, `Dynamics.isRotationalSet_of_strictMono_cyclic`:
  rotational sets, spatial group decomposition, orbit decomposition, and cyclic-order
  characterization.

## References

* John C. Mayer, Michael J. Moorman, Gabriel B. Quijano, Matthew C. Williams, *Counting
  Rotational Sets for Laminations of the Unit Disk from First Principles*, arXiv:2309.11660
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics
open Function Set

section Helpers

private lemma mod_add_cancel {a N : ℕ} (ha : a < N) (c : ℕ) :
    (a + c + (N - c % N)) % N = a := by
  have hlt := Nat.mod_lt c (lt_of_le_of_lt (Nat.zero_le a) ha)
  have hz : (c + (N - c % N)) % N = 0 := by
    nth_rw 1 [← Nat.div_add_mod c N]
    rw [add_assoc, Nat.add_sub_cancel' hlt.le,
      show N * (c / N) + N = N * (c / N + 1) by ring, Nat.mul_mod_right]
  rw [Nat.add_assoc, Nat.add_mod, hz, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt ha]

private lemma shift_fin_bijective {N : ℕ} (hN : 0 < N) (c : ℕ) :
    Function.Bijective (fun j : Fin N ↦ (⟨(j.val + c) % N, Nat.mod_lt _ hN⟩ : Fin N)) := by
  refine Finite.injective_iff_bijective.mp fun a b hab ↦ Fin.ext ?_
  have heq := congrArg Fin.val hab; dsimp only at heq
  rw [← mod_add_cancel a.isLt c, ← mod_add_cancel b.isLt c]
  conv_lhs => rw [Nat.add_mod, heq, ← Nat.add_mod]

private lemma add_mul_mod_mul {i r p q k : ℕ} (hq : 0 < q) (hr : r < k) :
    (i * k + r + p * k) % (q * k) = ((i + p) % q) * k + r := by
  rw [show i * k + r + p * k = (i + p) * k + r by ring]
  conv_lhs => rw [← Nat.div_add_mod (i + p) q]
  rw [Nat.add_mul, mul_assoc q, Nat.add_assoc,
    show q * ((i + p) / q * k) = (q * k) * ((i + p) / q) by ring, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by nlinarith [Nat.mod_lt (i + p) hq])

private lemma coprime_mod_left_iff {p q : ℕ} :
    Nat.Coprime (p % q) q ↔ Nat.Coprime p q := by
  have hdiv := Nat.div_add_mod p q
  rw [Nat.coprime_comm]; conv_rhs => rw [Nat.coprime_comm, ← hdiv]
  rw [Nat.coprime_mul_left_add_right, Nat.coprime_comm]

end Helpers

section SpatialOrdering

/-- The `i`-th point of `P : Finset UnitAddCircle` in strictly increasing `coord` order. -/
noncomputable def spatialPoint (P : Finset UnitAddCircle) (i : Fin P.card) : UnitAddCircle :=
  (((P.image UnitAddCircle.coord).orderEmbOfFin
    (Finset.card_image_of_injective P UnitAddCircle.coord_injective) i : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `Dynamics.spatialPoint`. -/
lemma spatialPoint_def (P : Finset UnitAddCircle) (i : Fin P.card) :
    spatialPoint P i =
      (((P.image UnitAddCircle.coord).orderEmbOfFin
        (Finset.card_image_of_injective P UnitAddCircle.coord_injective) i : ℝ) :
        UnitAddCircle) := rfl

private lemma orderEmbOfFin_coord_mem (P : Finset UnitAddCircle) (i : Fin P.card) :
    ((P.image UnitAddCircle.coord).orderEmbOfFin
      (Finset.card_image_of_injective P UnitAddCircle.coord_injective) i : ℝ) ∈
      P.image UnitAddCircle.coord := Finset.orderEmbOfFin_mem _ _ i

/-- Every `spatialPoint P i` belongs to `P`. -/
@[simp] theorem spatialPoint_mem (P : Finset UnitAddCircle) (i : Fin P.card) :
    spatialPoint P i ∈ P := by
  obtain ⟨x, hxP, hxc⟩ := Finset.mem_image.mp (orderEmbOfFin_coord_mem P i)
  rw [spatialPoint_def, ← hxc, UnitAddCircle.coe_coord]; exact hxP

/-- Fundamental-domain coordinate of `spatialPoint P i`. -/
lemma coord_spatialPoint (P : Finset UnitAddCircle) (i : Fin P.card) :
    UnitAddCircle.coord (spatialPoint P i) =
      ((P.image UnitAddCircle.coord).orderEmbOfFin
        (Finset.card_image_of_injective P UnitAddCircle.coord_injective) i : ℝ) := by
  obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp (orderEmbOfFin_coord_mem P i)
  rw [spatialPoint_def, UnitAddCircle.coord_coe_of_mem_Ico]
  rw [← hxc]; exact ⟨UnitAddCircle.coord_nonneg x, UnitAddCircle.coord_lt_one x⟩

/-- `spatialPoint P` is injective on `Fin P.card`. -/
theorem spatialPoint_injective (P : Finset UnitAddCircle) : Function.Injective (spatialPoint P) :=
  fun i j hij ↦ by
    have hc := congrArg UnitAddCircle.coord hij; rw [coord_spatialPoint, coord_spatialPoint] at hc
    exact ((P.image UnitAddCircle.coord).orderEmbOfFin
      (Finset.card_image_of_injective P UnitAddCircle.coord_injective)).injective hc

/-- The coordinate map `i ↦ UnitAddCircle.coord (spatialPoint P i)` is strictly increasing. -/
theorem strictMono_coord_spatialPoint (P : Finset UnitAddCircle) :
    StrictMono (fun i : Fin P.card ↦ UnitAddCircle.coord (spatialPoint P i)) := fun i j hij ↦ by
  dsimp only; rw [coord_spatialPoint, coord_spatialPoint]
  exact ((P.image UnitAddCircle.coord).orderEmbOfFin
    (Finset.card_image_of_injective P UnitAddCircle.coord_injective)).strictMono hij

/-- Strict inequality on coordinates of `spatialPoint P` is equivalent to index inequality. -/
@[simp, grind =] theorem coord_spatialPoint_lt_iff (P : Finset UnitAddCircle)
    (i j : Fin P.card) :
    UnitAddCircle.coord (spatialPoint P i) < UnitAddCircle.coord (spatialPoint P j) ↔ i < j :=
  (strictMono_coord_spatialPoint P).lt_iff_lt

/-- Non-strict inequality on coordinates of `spatialPoint P` is equivalent to index inequality. -/
@[simp, grind =] theorem coord_spatialPoint_le_iff (P : Finset UnitAddCircle)
    (i j : Fin P.card) :
    UnitAddCircle.coord (spatialPoint P i) ≤ UnitAddCircle.coord (spatialPoint P j) ↔ i ≤ j :=
  (strictMono_coord_spatialPoint P).le_iff_le

/-- Equality of `spatialPoint P i` and `spatialPoint P j` is equivalent to `i = j`. -/
@[simp, grind =] theorem spatialPoint_eq_iff (P : Finset UnitAddCircle) (i j : Fin P.card) :
    spatialPoint P i = spatialPoint P j ↔ i = j := (spatialPoint_injective P).eq_iff

/-- The Finset image of `spatialPoint P` over `Fin P.card` equals `P`. -/
@[simp, grind =] theorem image_spatialPoint (P : Finset UnitAddCircle) :
    Finset.univ.image (spatialPoint P) = P :=
  Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ spatialPoint_mem P i)
    (by rw [Finset.card_image_of_injective _ (spatialPoint_injective P), Finset.card_fin])

/-- Every element of `P` equals `spatialPoint P i` for some `i : Fin P.card`. -/
theorem exists_spatialPoint_eq {P : Finset UnitAddCircle} {x : UnitAddCircle} (hx : x ∈ P) :
    ∃ i : Fin P.card, spatialPoint P i = x := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ((image_spatialPoint P).symm ▸ hx); exact ⟨i, hi⟩

/-- The range of `spatialPoint P` equals `(P : Set UnitAddCircle)`. -/
@[simp, grind =] theorem range_spatialPoint (P : Finset UnitAddCircle) :
    Set.range (spatialPoint P) = (P : Set UnitAddCircle) := by
  ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ spatialPoint_mem P i, exists_spatialPoint_eq⟩

/-- Number of points of `P` with `UnitAddCircle.coord` strictly less than `coord z`. -/
noncomputable def gapIndexOf (P : Finset UnitAddCircle) (z : UnitAddCircle) : ℕ :=
  (P.filter (fun x ↦ UnitAddCircle.coord x < UnitAddCircle.coord z)).card

/-- Definitional unfolding of `Dynamics.gapIndexOf`. -/
lemma gapIndexOf_def (P : Finset UnitAddCircle) (z : UnitAddCircle) :
    gapIndexOf P z = (P.filter (fun x ↦ UnitAddCircle.coord x < UnitAddCircle.coord z)).card :=
  rfl

/-- `gapIndexOf P z` is bounded above by `P.card`. -/
theorem gapIndexOf_le_card (P : Finset UnitAddCircle) (z : UnitAddCircle) :
    gapIndexOf P z ≤ P.card := Finset.card_filter_le P _

private lemma card_filter_lt_coord_eq (P : Finset UnitAddCircle) (z : UnitAddCircle) :
    (P.filter (fun x ↦ UnitAddCircle.coord x < UnitAddCircle.coord z)).card =
      (Finset.univ.filter (fun j : Fin P.card ↦
        UnitAddCircle.coord (spatialPoint P j) < UnitAddCircle.coord z)).card := by
  have himg : P.filter (fun x ↦ UnitAddCircle.coord x < UnitAddCircle.coord z) =
      (Finset.univ.filter (fun j : Fin P.card ↦
        UnitAddCircle.coord (spatialPoint P j) < UnitAddCircle.coord z)).image
          (spatialPoint P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxP, hlt⟩; obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hxP; exact ⟨j, hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨spatialPoint_mem P j, hj⟩
  rw [himg, Finset.card_image_of_injective _ (spatialPoint_injective P)]

/-- Evaluating `gapIndexOf P` at `spatialPoint P i` recovers `i.val`. -/
@[simp, grind =] theorem gapIndexOf_spatialPoint (P : Finset UnitAddCircle) (i : Fin P.card) :
    gapIndexOf P (spatialPoint P i) = i.val := by
  rw [gapIndexOf_def, card_filter_lt_coord_eq]
  have hfilt : Finset.univ.filter (fun j : Fin P.card ↦
      UnitAddCircle.coord (spatialPoint P j) < UnitAddCircle.coord (spatialPoint P i)) =
      Finset.Iio i := by ext j; simp [Finset.mem_Iio]
  rw [hfilt, Fin.card_Iio]

/-- Strict lower bound `i.val < gapIndexOf P z` iff `coord (spatialPoint P i) < coord z`. -/
theorem lt_gapIndexOf_iff (P : Finset UnitAddCircle) (i : Fin P.card) (z : UnitAddCircle) :
    i.val < gapIndexOf P z ↔
      UnitAddCircle.coord (spatialPoint P i) < UnitAddCircle.coord z := by
  let S := Finset.univ.filter (fun j : Fin P.card ↦
    UnitAddCircle.coord (spatialPoint P j) < UnitAddCircle.coord z)
  have hcard : gapIndexOf P z = S.card := by rw [gapIndexOf_def, card_filter_lt_coord_eq]
  have hS_down : ∀ a b : Fin P.card, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ((coord_spatialPoint_le_iff P a b).mpr hab).trans_lt hb
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hnot
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hji; exact hnot (Finset.mem_filter.mp (hS_down i j (not_lt.mp hji) hj)).2
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega
  · have hsub : Finset.Iic i ⊆ S := fun j hj ↦
      hS_down j i (Finset.mem_Iic.mp hj) (by simpa [S] using hlt)
    have hle := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub)
    rw [← hcard] at hle; omega

/-- `gapIndexOf P z ≤ i.val` iff `coord z ≤ coord (spatialPoint P i)`. -/
theorem gapIndexOf_le_iff (P : Finset UnitAddCircle) (i : Fin P.card) (z : UnitAddCircle) :
    gapIndexOf P z ≤ i.val ↔
      UnitAddCircle.coord z ≤ UnitAddCircle.coord (spatialPoint P i) := by
  rw [← not_lt, ← not_lt, lt_gapIndexOf_iff]

/-- For `0 < g ≤ P.card`, `g ≤ gapIndexOf P z` iff `coord (spatialPoint P ⟨g - 1, _⟩) < coord z`. -/
theorem le_gapIndexOf_iff {P : Finset UnitAddCircle} {g : ℕ} (hg0 : 0 < g) (hg : g ≤ P.card)
    (z : UnitAddCircle) :
    g ≤ gapIndexOf P z ↔
      UnitAddCircle.coord (spatialPoint P ⟨g - 1, by omega⟩) < UnitAddCircle.coord z := by
  simpa only [Fin.val_mk, Nat.sub_lt_iff_lt_add hg0, Nat.lt_add_one_iff] using
    lt_gapIndexOf_iff P ⟨g - 1, by omega⟩ z

/-- Uniqueness of the strictly monotone spatial enumeration of `P : Finset UnitAddCircle`. -/
theorem eq_spatialPoint_of_strictMono_range {P : Finset UnitAddCircle}
    {f : Fin P.card → UnitAddCircle}
    (hmono : StrictMono (fun i ↦ UnitAddCircle.coord (f i)))
    (hrange : Set.range f = (P : Set UnitAddCircle)) : f = spatialPoint P := by
  ext1 i
  have hf_inj : Function.Injective f := fun a b hab ↦
    hmono.injective (congrArg UnitAddCircle.coord hab)
  have hmem : ∀ j : Fin P.card, f j ∈ P := fun j ↦ by
    rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self j
  have himg : Finset.univ.image f = P :=
    Finset.eq_of_subset_of_card_le
      (fun _ hx ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hx; hj ▸ hmem j)
      (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin])
  have hgap : gapIndexOf P (f i) = i.val := by
    have hfilt_img : P.filter (fun x ↦ UnitAddCircle.coord x < UnitAddCircle.coord (f i)) =
        (Finset.univ.filter (fun j : Fin P.card ↦
          UnitAddCircle.coord (f j) < UnitAddCircle.coord (f i))).image f := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxP, hlt⟩; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxP)
        exact ⟨j, hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨hmem j, hj⟩
    rw [gapIndexOf_def, hfilt_img, Finset.card_image_of_injective _ hf_inj]
    have hfilt : Finset.univ.filter
        (fun j : Fin P.card ↦ UnitAddCircle.coord (f j) < UnitAddCircle.coord (f i)) =
        Finset.Iio i := by ext j; simp [Finset.mem_Iio, hmono.lt_iff_lt]
    rw [hfilt, Fin.card_Iio]
  obtain ⟨k, hk⟩ := exists_spatialPoint_eq (hmem i)
  have hki : k = i := Fin.ext (by rw [← hgap, ← hk, gapIndexOf_spatialPoint])
  rw [← hk, hki]

/-- For nonempty `P : Finset UnitAddCircle`, `0 ∈ P` iff `spatialPoint P ⟨0, hP.card_pos⟩ = 0`. -/
theorem spatialPoint_zero_eq_zero_iff {P : Finset UnitAddCircle} (hP : P.Nonempty) :
    (0 : UnitAddCircle) ∈ P ↔ spatialPoint P ⟨0, hP.card_pos⟩ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ spatialPoint_mem P ⟨0, hP.card_pos⟩⟩
  obtain ⟨i, hi⟩ := exists_spatialPoint_eq h0
  have hle := (coord_spatialPoint_le_iff P ⟨0, hP.card_pos⟩ i).mpr
    (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  rw [hi, UnitAddCircle.coord_zero] at hle
  exact (UnitAddCircle.coord_eq_zero_iff _).mp (le_antisymm hle (UnitAddCircle.coord_nonneg _))

end SpatialOrdering

section OrbitsAndRotationalOrbits

/-- A nonempty `O : Finset X` is a periodic orbit of `f : X → X` if every `x ∈ O` has forward
orbit equal to `(O : Set X)`. -/
def IsPeriodicOrbit {X : Type*} (f : X → X) (O : Finset X) : Prop :=
  O.Nonempty ∧ ∀ x ∈ O, (O : Set X) = forwardOrbit f x

/-- Definitional unfolding of `Dynamics.IsPeriodicOrbit`. -/
lemma isPeriodicOrbit_def {X : Type*} (f : X → X) (O : Finset X) :
    IsPeriodicOrbit f O = (O.Nonempty ∧ ∀ x ∈ O, (O : Set X) = forwardOrbit f x) :=
  rfl

/-- Characterization of `Dynamics.IsPeriodicOrbit`. -/
@[simp, grind =] lemma isPeriodicOrbit_iff {X : Type*} (f : X → X) (O : Finset X) :
    IsPeriodicOrbit f O ↔ O.Nonempty ∧ ∀ x ∈ O, (O : Set X) = forwardOrbit f x :=
  Iff.rfl

/-- Every periodic orbit is nonempty. -/
theorem IsPeriodicOrbit.nonempty {X : Type*} {f : X → X} {O : Finset X}
    (hO : IsPeriodicOrbit f O) : O.Nonempty := hO.1

/-- Equivalence between `IsPeriodicOrbit f O` and having a basepoint `x ∈ O` with forward orbit
`O` together with `O.image f = O`. -/
theorem isPeriodicOrbit_iff_image_eq {X : Type*} [DecidableEq X] {f : X → X}
    {O : Finset X} :
    IsPeriodicOrbit f O ↔
      (∃ x ∈ O, (O : Set X) = forwardOrbit f x) ∧ O.image f = O := by
  constructor
  · rintro ⟨⟨x0, hx0⟩, hall⟩
    refine ⟨⟨x0, hx0, hall x0 hx0⟩, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
      rw [← Finset.mem_coe, hall u hu]; exact ⟨1, rfl⟩
    · have hfy : f y ∈ O := by rw [← Finset.mem_coe, hall y hy]; exact ⟨1, rfl⟩
      have hy_mem : y ∈ forwardOrbit f (f y) := by rw [← hall (f y) hfy]; exact hy
      obtain ⟨n, hn⟩ := mem_forwardOrbit_iff.mp hy_mem
      have hfn : f^[n] y ∈ O := by rw [← Finset.mem_coe, hall y hy]; exact ⟨n, rfl⟩
      rw [← Function.iterate_succ_apply f n y, Function.iterate_succ_apply'] at hn
      exact Finset.mem_image.mpr ⟨f^[n] y, hfn, hn⟩
  · rintro ⟨⟨x, hx, hOx⟩, himg⟩
    refine ⟨⟨x, hx⟩, fun y hy ↦ ?_⟩
    obtain ⟨u, huO, hux⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
    have hu_mem : u ∈ forwardOrbit f x := by rw [← hOx]; exact huO
    obtain ⟨m, hm⟩ := mem_forwardOrbit_iff.mp hu_mem
    have hper_x : f^[m + 1] x = x := by rw [Function.iterate_succ_apply', hm, hux]
    have hiter_mul : ∀ t : ℕ, f^[t * (m + 1)] x = x := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hper_x]
    have hy_mem : y ∈ forwardOrbit f x := by rw [← hOx]; exact hy
    obtain ⟨k, rfl⟩ := mem_forwardOrbit_iff.mp hy_mem
    ext z; rw [hOx, mem_forwardOrbit_iff, mem_forwardOrbit_iff]
    constructor
    · rintro ⟨j, rfl⟩
      have hle : k ≤ k * (m + 1) + j :=
        Nat.le_add_right_of_le (Nat.le_mul_of_pos_right k (by omega))
      refine ⟨k * (m + 1) + j - k, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, add_comm,
        Function.iterate_add_apply, hiter_mul k]
    · rintro ⟨n, rfl⟩
      exact ⟨n + k, Function.iterate_add_apply f n k x⟩

/-- A periodic orbit `O` is invariant under `f`: `O.image f = O`. -/
theorem IsPeriodicOrbit.image_eq {X : Type*} [DecidableEq X] {f : X → X} {O : Finset X}
    (hO : IsPeriodicOrbit f O) : O.image f = O := (isPeriodicOrbit_iff_image_eq.mp hO).2

/-- Every point `x` in a periodic orbit `O` satisfies `f^[O.card] x = x`. -/
theorem IsPeriodicOrbit.iterate_card_eq_self {X : Type*} {f : X → X}
    {O : Finset X} (hO : IsPeriodicOrbit f O) {x : X} (hx : x ∈ O) :
    f^[O.card] x = x := by
  classical
  have hfx : f x ∈ O := hO.image_eq ▸ Finset.mem_image_of_mem f hx
  have hx_mem : x ∈ forwardOrbit f (f x) := by rw [← hO.2 (f x) hfx]; exact hx
  obtain ⟨m, hm⟩ := mem_forwardOrbit_iff.mp hx_mem
  have hex : ∃ n : ℕ, 0 < n ∧ f^[n] x = x :=
    ⟨m + 1, Nat.succ_pos m, by simpa only [Function.iterate_succ_apply] using hm⟩
  let q := Nat.find hex; have hq_spec := Nat.find_spec hex
  have hiter_mul : ∀ t : ℕ, f^[t * q] x = x := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hq_spec.2]
  let g : Fin q → X := fun r ↦ f^[r.val] x
  have hg_lt : ∀ {a b : Fin q}, a ≤ b → g a = g b → a = b := fun {a b} hle hab ↦ by
    rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
    exfalso
    have h1 := congrArg (f^[q - a.val]) hab
    have hsum1 : q - a.val + a.val = q := Nat.sub_add_cancel a.isLt.le
    have hsum2 : q - a.val + b.val = (b.val - a.val) + q := by omega
    dsimp only [g] at h1
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, hsum1, hsum2,
      Function.iterate_add_apply, hq_spec.2] at h1
    exact Nat.find_min hex (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      ⟨Nat.sub_pos_of_lt hlt, h1.symm⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    (le_total a b).elim (fun h ↦ hg_lt h hab) (fun h ↦ (hg_lt h hab.symm).symm)
  have hg_img : Finset.univ.image g = O := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨r, hr⟩ ↦ by rw [← hr, ← Finset.mem_coe, hO.2 x hx]; exact ⟨r.val, rfl⟩,
      fun hy ↦ ?_⟩
    have hy_mem : y ∈ forwardOrbit f x := by rw [← hO.2 x hx]; exact hy
    obtain ⟨n, rfl⟩ := mem_forwardOrbit_iff.mp hy_mem
    refine ⟨⟨n % q, Nat.mod_lt n hq_spec.1⟩, ?_⟩
    dsimp only [g]; conv_rhs =>
      rw [← Nat.div_add_mod n q, add_comm, Function.iterate_add_apply, mul_comm, hiter_mul (n / q)]
  rw [← hg_img, Finset.card_image_of_injective _ hg_inj, Finset.card_fin, hq_spec.2]

private lemma iterate_add_shift {f : UnitAddCircle → UnitAddCircle} {P : Finset UnitAddCircle}
    {c : ℕ} (hP : 0 < P.card)
    (hshift : ∀ i : Fin P.card, f (spatialPoint P i) =
      spatialPoint P ⟨(i.val + c) % P.card, Nat.mod_lt _ hP⟩)
    (i : Fin P.card) (n : ℕ) :
    f^[n] (spatialPoint P i) = spatialPoint P ⟨(i.val + n * c) % P.card, Nat.mod_lt _ hP⟩ := by
  induction n with
  | zero => exact congrArg (spatialPoint P) (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hshift]
    exact congrArg (spatialPoint P) (Fin.ext (by
      simp only [Nat.mod_add_mod, Nat.succ_mul]; ring_nf))

private lemma isPeriodicOrbit_of_shift {f : UnitAddCircle → UnitAddCircle}
    {O : Finset UnitAddCircle} {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hcard : O.card = q)
    (hshift : ∀ i : Fin O.card, f (spatialPoint O i) =
      spatialPoint O ⟨(i.val + p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩) :
    IsPeriodicOrbit f O := by
  have hO_pos : 0 < O.card := hcard.symm ▸ hq
  refine ⟨Finset.card_pos.mp hO_pos, fun x hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hx
  ext y; rw [mem_forwardOrbit_iff]
  constructor
  · intro hy; obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hy
    let g : Fin q → Fin q := fun t ↦ ⟨(i.val + t.val * p) % q, Nat.mod_lt _ hq⟩
    have hg_lt : ∀ {a b : Fin q}, a ≤ b → g a = g b → a = b := fun {a b} hle hab ↦ by
      have heq := congrArg Fin.val hab; dsimp only [g] at heq
      have hmod : (i.val + a.val * p) ≡ (i.val + b.val * p) [MOD q] := heq
      rw [Nat.modEq_iff_dvd' (Nat.add_le_add_left (Nat.mul_le_mul_right p hle) i.val),
        show i.val + b.val * p - (i.val + a.val * p) = (b.val - a.val) * p by
          rw [Nat.sub_mul]; omega] at hmod
      have hdvd := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_right hmod
      have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      exact Fin.ext (by omega)
    have hg_inj : Function.Injective g := fun a b hab ↦
      (le_total a b).elim (fun h ↦ hg_lt h hab) (fun h ↦ (hg_lt h hab.symm).symm)
    obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hg_inj) ⟨j.val, hcard ▸ j.isLt⟩
    refine ⟨t.val, ?_⟩; rw [iterate_add_shift hO_pos hshift i t.val]
    exact congrArg (spatialPoint O) (Fin.ext (by simpa [g, hcard] using congrArg Fin.val ht))
  · rintro ⟨n, rfl⟩; rw [iterate_add_shift hO_pos hshift i n]; exact spatialPoint_mem O _

/-- Base-$d$ itinerary of the spatially minimal point of a nonempty finite subset `O`. -/
noncomputable def orbitItinerary (d : ℕ) (O : Finset UnitAddCircle) (hO : O.Nonempty) : ℕ → ℕ :=
  baseItinerary d (spatialPoint O ⟨0, hO.card_pos⟩)

/-- Definitional unfolding of `Dynamics.orbitItinerary`. -/
lemma orbitItinerary_def (d : ℕ) (O : Finset UnitAddCircle) (hO : O.Nonempty) :
    orbitItinerary d O hO = baseItinerary d (spatialPoint O ⟨0, hO.card_pos⟩) := rfl

/-- Rotational periodic orbit predicate on `Finset UnitAddCircle` of degree `d > 1` and rotation
number `p / q` (`q > 0`, `Nat.Coprime p q`). -/
def IsRotationalOrbit (d p q : ℕ) (O : Finset UnitAddCircle) : Prop :=
  1 < d ∧ 0 < q ∧ Nat.Coprime p q ∧ IsPeriodicOrbit (circleMulMap d) O ∧ O.card = q ∧
    ∀ i : Fin O.card, circleMulMap d (spatialPoint O i) =
      spatialPoint O ⟨(i.val + p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩

/-- Definitional unfolding of `Dynamics.IsRotationalOrbit`. -/
lemma isRotationalOrbit_def (d p q : ℕ) (O : Finset UnitAddCircle) :
    IsRotationalOrbit d p q O =
      (1 < d ∧ 0 < q ∧ Nat.Coprime p q ∧ IsPeriodicOrbit (circleMulMap d) O ∧ O.card = q ∧
        ∀ i : Fin O.card, circleMulMap d (spatialPoint O i) =
          spatialPoint O ⟨(i.val + p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩) := rfl

/-- Characterization of `Dynamics.IsRotationalOrbit`. -/
@[simp, grind =] lemma isRotationalOrbit_iff (d p q : ℕ) (O : Finset UnitAddCircle) :
    IsRotationalOrbit d p q O ↔
      1 < d ∧ 0 < q ∧ Nat.Coprime p q ∧ IsPeriodicOrbit (circleMulMap d) O ∧ O.card = q ∧
        ∀ i : Fin O.card, circleMulMap d (spatialPoint O i) =
          spatialPoint O ⟨(i.val + p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩ := Iff.rfl

/-- Shift characterization of `IsRotationalOrbit`. -/
theorem isRotationalOrbit_of_shift {d p q : ℕ} {O : Finset UnitAddCircle} (hd : 1 < d)
    (hq : 0 < q) (hcop : Nat.Coprime p q) (hcard : O.card = q)
    (hshift : ∀ i : Fin O.card, circleMulMap d (spatialPoint O i) =
      spatialPoint O ⟨(i.val + p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩) :
    IsRotationalOrbit d p q O :=
  ⟨hd, hq, hcop, isPeriodicOrbit_of_shift hq hcop hcard hshift, hcard, hshift⟩

/-- Reducing `p` modulo `q` does not change `IsRotationalOrbit d p q O`. -/
theorem isRotationalOrbit_mod_iff {d p q : ℕ} {O : Finset UnitAddCircle} :
    IsRotationalOrbit d (p % q) q O ↔ IsRotationalOrbit d p q O := by
  simp only [isRotationalOrbit_iff]
  constructor <;> rintro ⟨hd, hq, hcop, hper, hcard, hshift⟩ <;>
    refine ⟨hd, hq, ?_, hper, hcard, fun i ↦ ?_⟩
  · exact coprime_mod_left_iff.mp hcop
  · simpa only [hcard, Nat.add_mod_mod] using hshift i
  · exact coprime_mod_left_iff.mpr hcop
  · simpa only [hcard, Nat.add_mod_mod] using hshift i

/-- Iterated action of `circleMulMap d` on a rotational periodic orbit. -/
theorem IsRotationalOrbit.iterate_eq {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (i : Fin O.card) (n : ℕ) :
    (circleMulMap d)^[n] (spatialPoint O i) =
      spatialPoint O ⟨(i.val + n * p) % O.card, Nat.mod_lt _ (Fin.pos i)⟩ :=
  iterate_add_shift (Fin.pos i) hO.2.2.2.2.2 i n

/-- When `1 < q`, a rotational periodic orbit of cardinality `q` cannot contain `0`. -/
theorem IsRotationalOrbit.zero_notMem_of_one_lt {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (hq : 1 < q) : (0 : UnitAddCircle) ∉ O := by
  intro h0; have hne := hO.2.2.2.1.nonempty
  have hs0 : spatialPoint O ⟨0, hne.card_pos⟩ = 0 := (spatialPoint_zero_eq_zero_iff hne).mp h0
  have hmul : circleMulMap d (spatialPoint O ⟨0, hne.card_pos⟩) = 0 := by
    rw [hs0, circleMulMap_zero]
  rw [hO.2.2.2.2.2 ⟨0, hne.card_pos⟩, ← hs0, spatialPoint_eq_iff] at hmul
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (by simpa [hO.2.2.2.2.1] using congrArg Fin.val hmul)
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hO.2.2.1.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)
  omega

/-- Two rotational periodic orbits of the same rotation number with identical base-$d$ digits at
each spatial index coincide. -/
theorem eq_of_isRotationalOrbit_of_baseDigit_eq {d p q : ℕ} {O O' : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (hO' : IsRotationalOrbit d p q O')
    (hdig : ∀ i : Fin q,
      baseDigit d (spatialPoint O ⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩) =
        baseDigit d (spatialPoint O' ⟨i.val, hO'.2.2.2.2.1.symm ▸ i.isLt⟩)) :
    O = O' := by
  have hpt : ∀ i : Fin q,
      spatialPoint O ⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩ =
        spatialPoint O' ⟨i.val, hO'.2.2.2.2.1.symm ▸ i.isLt⟩ := fun i ↦ by
    apply baseItinerary_injective hO.1; ext n
    rw [baseItinerary_def, baseItinerary_def]; dsimp only
    rw [hO.iterate_eq ⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩ n,
      hO'.iterate_eq ⟨i.val, hO'.2.2.2.2.1.symm ▸ i.isLt⟩ n]
    have hlt : (i.val + n * p) % q < q := Nat.mod_lt _ hO.2.1
    have h1 : (⟨(i.val + n * p) % O.card, Nat.mod_lt _ (hO.2.2.2.2.1.symm ▸ hO.2.1)⟩ :
        Fin O.card) = ⟨(⟨(i.val + n * p) % q, hlt⟩ : Fin q).val, hO.2.2.2.2.1.symm ▸ hlt⟩ :=
      Fin.ext (by simp [hO.2.2.2.2.1])
    have h2 : (⟨(i.val + n * p) % O'.card, Nat.mod_lt _ (hO'.2.2.2.2.1.symm ▸ hO'.2.1)⟩ :
        Fin O'.card) = ⟨(⟨(i.val + n * p) % q, hlt⟩ : Fin q).val, hO'.2.2.2.2.1.symm ▸ hlt⟩ :=
      Fin.ext (by simp [hO'.2.2.2.2.1])
    rw [h1, h2]; exact hdig ⟨(i.val + n * p) % q, hlt⟩
  rw [← image_spatialPoint O, ← image_spatialPoint O']
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val, hO'.2.2.2.2.1.symm ▸ (hO.2.2.2.2.1 ▸ i.isLt)⟩,
      hi ▸ (hpt ⟨i.val, hO.2.2.2.2.1 ▸ i.isLt⟩).symm⟩,
    fun ⟨i, hi⟩ ↦ ⟨⟨i.val, hO.2.2.2.2.1.symm ▸ (hO'.2.2.2.2.1 ▸ i.isLt)⟩,
      hi ▸ hpt ⟨i.val, hO'.2.2.2.2.1 ▸ i.isLt⟩⟩⟩

private lemma count_lt_baseDigit_eq {d : ℕ} {O : Finset UnitAddCircle} (i : Fin O.card) (m : ℕ) :
    baseDigit d (spatialPoint O i) < m ↔
      i.val < (O.filter (fun z ↦ baseDigit d z < m)).card := by
  let S := Finset.univ.filter (fun j : Fin O.card ↦ baseDigit d (spatialPoint O j) < m)
  have hcard : (O.filter (fun z ↦ baseDigit d z < m)).card = S.card := by
    have himg : O.filter (fun z ↦ baseDigit d z < m) = S.image (spatialPoint O) := by
      ext z; simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzO, hlt⟩; obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hzO; exact ⟨j, hlt, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨spatialPoint_mem O j, hj⟩
    rw [himg, Finset.card_image_of_injective _ (spatialPoint_injective O)]
  have hS_down : ∀ a b : Fin O.card, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_le_of_lt (baseDigit_mono_of_coord_le ((coord_spatialPoint_le_iff O a b).mpr hab)) hb
  rw [hcard]
  refine ⟨fun hi ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : Finset.Iic i ⊆ S := fun j hj ↦
      hS_down j i (Finset.mem_Iic.mp hj) (by simpa [S] using hi)
    have hle := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub); omega
  · by_contra hnot
    have hsub : S ⊆ Finset.Iio i := fun j hj ↦ Finset.mem_Iio.mpr <| by
      by_contra hji; exact hnot (Finset.mem_filter.mp (hS_down i j (not_lt.mp hji) hj)).2
    have hle := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i); omega

private lemma card_filter_lt_eq_sum_ncard {d : ℕ} (hd : 0 < d) (O : Finset UnitAddCircle)
    (m : ℕ) (hm : m ≤ d) :
    (O.filter (fun z ↦ baseDigit d z < m)).card =
      ∑ j ∈ Finset.range m, ((O : Set UnitAddCircle) ∩ baseArc d j).ncard := by
  have hpart : O.filter (fun z ↦ baseDigit d z < m) =
      (Finset.range m).biUnion (fun j ↦ O.filter (fun z ↦ baseDigit d z = j)) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hz, hlt⟩ ↦ ⟨baseDigit d z, hlt, hz, rfl⟩, fun ⟨j, hj, hz, heq⟩ ↦ ⟨hz, heq ▸ hj⟩⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hset : ((O.filter (fun z ↦ baseDigit d z = j) : Finset UnitAddCircle) :
        Set UnitAddCircle) = (O : Set UnitAddCircle) ∩ baseArc d j := by
      ext z; simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff,
        mem_baseArc_iff_baseDigit_eq hd ((Finset.mem_range.mp hj).trans_le hm) z]
    rw [← Set.ncard_coe_finset, hset]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun z hza hzb ↦
      hab (((Finset.mem_filter.mp hza).2).symm.trans (Finset.mem_filter.mp hzb).2)

/-- Two rotational periodic orbits of the same rotation number putting the same number of points
in every base-$d$ arc `baseArc d j` ($j < d$) coincide. -/
theorem eq_of_isRotationalOrbit_of_arc_card_eq {d p q : ℕ} {O O' : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (hO' : IsRotationalOrbit d p q O')
    (hcard : ∀ j < d,
      ((O : Set UnitAddCircle) ∩ baseArc d j).ncard =
        ((O' : Set UnitAddCircle) ∩ baseArc d j).ncard) :
    O = O' := by
  have hd_pos : 0 < d := zero_lt_one.trans hO.1
  refine eq_of_isRotationalOrbit_of_baseDigit_eq hO hO' fun i ↦ ?_
  have hlt_iff : ∀ m ≤ d,
      baseDigit d (spatialPoint O ⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩) < m ↔
        baseDigit d (spatialPoint O' ⟨i.val, hO'.2.2.2.2.1.symm ▸ i.isLt⟩) < m := fun m hm ↦ by
    rw [count_lt_baseDigit_eq, count_lt_baseDigit_eq,
      card_filter_lt_eq_sum_ncard hd_pos O m hm, card_filter_lt_eq_sum_ncard hd_pos O' m hm]
    exact iff_of_eq (congrArg
      (fun s ↦ (⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩ : Fin O.card).val < s)
      (Finset.sum_congr rfl fun j hj ↦ hcard j ((Finset.mem_range.mp hj).trans_le hm)))
  let a := baseDigit d (spatialPoint O ⟨i.val, hO.2.2.2.2.1.symm ▸ i.isLt⟩)
  let b := baseDigit d (spatialPoint O' ⟨i.val, hO'.2.2.2.2.1.symm ▸ i.isLt⟩)
  have hab : b < a + 1 := (hlt_iff (a + 1) (baseDigit_lt hd_pos _)).mp (Nat.lt_succ_self a)
  have hba : a < b + 1 := (hlt_iff (b + 1) (baseDigit_lt hd_pos _)).mpr (Nat.lt_succ_self b)
  omega

end OrbitsAndRotationalOrbits

section RotationalSets

/-- Rotational set predicate with `k` orbits and rotation number `p / q` for `circleMulMap d`. -/
def IsRotationalSet (d p q k : ℕ) (P : Finset UnitAddCircle) : Prop :=
  1 < d ∧ 0 < q ∧ 0 < k ∧ Nat.Coprime p q ∧ P.card = q * k ∧
    P.image (circleMulMap d) = P ∧
    (∀ i : Fin P.card, Function.Injective (fun r : Fin k ↦
      forwardOrbit (circleMulMap d)
        (spatialPoint P ⟨(i.val + r.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩))) ∧
    (∀ i : Fin P.card, circleMulMap d (spatialPoint P i) =
      spatialPoint P ⟨(i.val + p * k) % P.card, Nat.mod_lt _ (Fin.pos i)⟩)

/-- Definitional unfolding of `Dynamics.IsRotationalSet`. -/
lemma isRotationalSet_def (d p q k : ℕ) (P : Finset UnitAddCircle) :
    IsRotationalSet d p q k P =
      (1 < d ∧ 0 < q ∧ 0 < k ∧ Nat.Coprime p q ∧ P.card = q * k ∧
        P.image (circleMulMap d) = P ∧
        (∀ i : Fin P.card, Function.Injective (fun r : Fin k ↦
          forwardOrbit (circleMulMap d)
            (spatialPoint P ⟨(i.val + r.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩))) ∧
        (∀ i : Fin P.card, circleMulMap d (spatialPoint P i) =
          spatialPoint P ⟨(i.val + p * k) % P.card, Nat.mod_lt _ (Fin.pos i)⟩)) := rfl

/-- Characterization of `Dynamics.IsRotationalSet`. -/
@[simp, grind =] lemma isRotationalSet_iff (d p q k : ℕ) (P : Finset UnitAddCircle) :
    IsRotationalSet d p q k P ↔
      1 < d ∧ 0 < q ∧ 0 < k ∧ Nat.Coprime p q ∧ P.card = q * k ∧
        P.image (circleMulMap d) = P ∧
        (∀ i : Fin P.card, Function.Injective (fun r : Fin k ↦
          forwardOrbit (circleMulMap d)
            (spatialPoint P ⟨(i.val + r.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩))) ∧
        (∀ i : Fin P.card, circleMulMap d (spatialPoint P i) =
          spatialPoint P ⟨(i.val + p * k) % P.card, Nat.mod_lt _ (Fin.pos i)⟩) := Iff.rfl

/-- Degree lower bound `1 < d` for a rotational set. -/
lemma IsRotationalSet.one_lt_degree {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : 1 < d := hP.1

/-- Period positivity `0 < q` for a rotational set. -/
lemma IsRotationalSet.period_pos {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : 0 < q := hP.2.1

/-- Orbit-count positivity `0 < k` for a rotational set. -/
lemma IsRotationalSet.orbits_pos {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : 0 < k := hP.2.2.1

/-- Coprimality `Nat.Coprime p q` for a rotational set. -/
lemma IsRotationalSet.coprime {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : Nat.Coprime p q := hP.2.2.2.1

/-- Cardinality `P.card = q * k` of a rotational set. -/
lemma IsRotationalSet.card_eq {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : P.card = q * k := hP.2.2.2.2.1

/-- Forward invariance `P.image (circleMulMap d) = P` of a rotational set. -/
lemma IsRotationalSet.image_eq {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) : P.image (circleMulMap d) = P := hP.2.2.2.2.2.1

/-- Spatial shift action of `circleMulMap d` on a rotational set. -/
lemma IsRotationalSet.shift {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (i : Fin P.card) : circleMulMap d (spatialPoint P i) =
      spatialPoint P ⟨(i.val + p * k) % P.card, Nat.mod_lt _ (Fin.pos i)⟩ := hP.2.2.2.2.2.2.2 i

/-- Shift characterization of `IsRotationalSet`: under `1 < d`, `0 < q`, `0 < k`, `Nat.Coprime p q`,
and `P.card = q * k`, the spatial shift implies both `P.image (circleMulMap d) = P` and distinct
orbits. -/
theorem isRotationalSet_iff_shift {d p q k : ℕ} {P : Finset UnitAddCircle} :
    IsRotationalSet d p q k P ↔
      1 < d ∧ 0 < q ∧ 0 < k ∧ Nat.Coprime p q ∧ P.card = q * k ∧
        ∀ i : Fin P.card, circleMulMap d (spatialPoint P i) =
          spatialPoint P ⟨(i.val + p * k) % P.card, Nat.mod_lt _ (Fin.pos i)⟩ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩, ?_⟩
  rintro ⟨hd, hq, hk, hcop, hcard, hshift⟩
  have hP_pos : 0 < P.card := by rw [hcard]; exact Nat.mul_pos hq hk
  have hinj_map : Set.InjOn (circleMulMap d) P := fun x hx y hy hxy ↦ by
    obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hx; obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hy
    rw [hshift i, hshift j, spatialPoint_eq_iff] at hxy
    exact congrArg (spatialPoint P) ((shift_fin_bijective hP_pos (p * k)).1 hxy)
  have himg : P.image (circleMulMap d) = P := Finset.eq_of_subset_of_card_le
    (fun _ hy ↦ by
      obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hxP; rw [hshift i]; exact spatialPoint_mem P _)
    (by rw [Finset.card_image_of_injOn hinj_map])
  have hinj : ∀ i : Fin P.card, Function.Injective (fun r : Fin k ↦
      forwardOrbit (circleMulMap d)
        (spatialPoint P ⟨(i.val + r.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩)) :=
    fun i r₁ r₂ hr ↦ by
    have hmem : spatialPoint P ⟨(i.val + r₁.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩ ∈
        forwardOrbit (circleMulMap d)
          (spatialPoint P ⟨(i.val + r₂.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩) := by
      have hr' : forwardOrbit (circleMulMap d)
          (spatialPoint P ⟨(i.val + r₁.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩) =
          forwardOrbit (circleMulMap d)
            (spatialPoint P ⟨(i.val + r₂.val) % P.card, Nat.mod_lt _ (Fin.pos i)⟩) := hr
      rw [← hr']; exact mem_forwardOrbit_self _ _
    obtain ⟨n, hn⟩ := mem_forwardOrbit_iff.mp hmem
    rw [iterate_add_shift hP_pos hshift, spatialPoint_eq_iff] at hn
    have hk_dvd : k ∣ P.card := ⟨q, by rw [hcard, mul_comm]⟩
    have hval := congrArg Fin.val hn
    change ((i.val + r₂.val) % P.card + n * (p * k)) % P.card = (i.val + r₁.val) % P.card at hval
    have hmodk := congrArg (· % k) hval
    change (((i.val + r₂.val) % P.card + n * (p * k)) % P.card) % k =
      ((i.val + r₁.val) % P.card) % k at hmodk
    rw [Nat.mod_mod_of_dvd _ hk_dvd, Nat.mod_mod_of_dvd _ hk_dvd, Nat.add_mod,
      Nat.mod_mod_of_dvd _ hk_dvd, show n * (p * k) = (n * p) * k by ring,
      Nat.mul_mod_left, add_zero, Nat.mod_mod] at hmodk
    have hlt_eq : ∀ {a b : Fin k}, a ≤ b → (i.val + a.val) % k = (i.val + b.val) % k → a = b :=
      fun {a b} hle heq ↦ by
        have hmeq : i.val + a.val ≡ i.val + b.val [MOD k] := heq
        rw [Nat.modEq_iff_dvd' (by omega),
          show i.val + b.val - (i.val + a.val) = b.val - a.val by omega] at hmeq
        have h0 := Nat.eq_zero_of_dvd_of_lt hmeq (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
        exact Fin.ext (by omega)
    exact (le_total r₁ r₂).elim (fun h ↦ hlt_eq h hmodk.symm) (fun h ↦ (hlt_eq h hmodk).symm)
  exact ⟨hd, hq, hk, hcop, hcard, himg, hinj, hshift⟩

/-- Reducing `p` modulo `q` does not change `IsRotationalSet d p q k P`. -/
theorem isRotationalSet_mod_iff {d p q k : ℕ} {P : Finset UnitAddCircle} :
    IsRotationalSet d (p % q) q k P ↔ IsRotationalSet d p q k P := by
  rw [isRotationalSet_iff_shift, isRotationalSet_iff_shift]
  have hdiv : p * k = (p % q) * k + (q * k) * (p / q) := by
    (conv_lhs => rw [← Nat.div_add_mod p q]); ring
  constructor <;> rintro ⟨hd, hq, hk, hcop, hcard, hshift⟩ <;>
    refine ⟨hd, hq, hk, ?_, hcard, fun i ↦ ?_⟩
  · exact coprime_mod_left_iff.mp hcop
  · rw [hshift i]; refine congrArg (spatialPoint P) (Fin.ext ?_)
    have hm : (i.val + (p % q) * k) % (q * k) = (i.val + p * k) % (q * k) := by
      rw [hdiv, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    simpa only [Fin.val_mk, hcard] using hm
  · exact coprime_mod_left_iff.mpr hcop
  · rw [hshift i]; refine congrArg (spatialPoint P) (Fin.ext ?_)
    have hm : (i.val + p * k) % (q * k) = (i.val + (p % q) * k) % (q * k) := by
      rw [hdiv, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    simpa only [Fin.val_mk, hcard] using hm

/-- Iterated action of `circleMulMap d` on a rotational set. -/
theorem IsRotationalSet.iterate_eq {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (i : Fin P.card) (n : ℕ) :
    (circleMulMap d)^[n] (spatialPoint P i) =
      spatialPoint P ⟨(i.val + n * (p * k)) % P.card, Nat.mod_lt _ (Fin.pos i)⟩ :=
  iterate_add_shift (Fin.pos i) hP.2.2.2.2.2.2.2 i n

/-- Every point of a rotational set of rotation number `p / q` has period dividing `q`. -/
theorem IsRotationalSet.iterate_period_eq_self {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) {x : UnitAddCircle} (hx : x ∈ P) :
    (circleMulMap d)^[q] x = x := by
  obtain ⟨i, rfl⟩ := exists_spatialPoint_eq hx; rw [hP.iterate_eq i q]
  refine congrArg (spatialPoint P) (Fin.ext ?_)
  change (i.val + q * (p * k)) % P.card = i.val
  rw [show q * (p * k) = P.card * p by rw [hP.2.2.2.2.1]; ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.isLt]

/-- When `1 < q`, a rotational set of rotation number `p / q` cannot contain `0`. -/
theorem IsRotationalSet.zero_notMem_of_one_lt {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hq : 1 < q) : (0 : UnitAddCircle) ∉ P := by
  intro h0
  have hP_pos : 0 < P.card := by rw [hP.2.2.2.2.1]; exact Nat.mul_pos hP.2.1 hP.2.2.1
  have hs0 : spatialPoint P ⟨0, hP_pos⟩ = 0 :=
    (spatialPoint_zero_eq_zero_iff (Finset.card_pos.mp hP_pos)).mp h0
  have hmul : circleMulMap d (spatialPoint P ⟨0, hP_pos⟩) = 0 := by rw [hs0, circleMulMap_zero]
  rw [hP.2.2.2.2.2.2.2 ⟨0, hP_pos⟩, ← hs0, spatialPoint_eq_iff] at hmul
  have hmod : (p * k) % (q * k) = 0 := by simpa [hP.2.2.2.2.1] using congrArg Fin.val hmul
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hdvd : q ∣ p := ⟨m, Nat.eq_of_mul_eq_mul_right hP.2.2.1 (by linarith [hm])⟩
  have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hP.2.2.2.1.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)
  omega

/-- A rotational set with `k = 1` orbit is precisely a rotational periodic orbit. -/
theorem isRotationalSet_one_iff_isRotationalOrbit {d p q : ℕ} {P : Finset UnitAddCircle} :
    IsRotationalSet d p q 1 P ↔ IsRotationalOrbit d p q P := by
  rw [isRotationalSet_iff_shift, isRotationalOrbit_iff]
  refine ⟨fun ⟨hd, hq, _, hcop, hcard, hshift⟩ ↦
      isRotationalOrbit_of_shift hd hq hcop (by simpa using hcard) (by simpa using hshift),
    fun ⟨hd, hq, hcop, _, hcard, hshift⟩ ↦
      ⟨hd, hq, zero_lt_one, hcop, by simpa using hcard, by simpa using hshift⟩⟩

/-- The `i`-th spatial group $G_i = \{x_{i k + m} : 0 \le m < k\}$ of `P`. -/
noncomputable def rotationalGroup (P : Finset UnitAddCircle) (k i : ℕ) : Finset UnitAddCircle :=
  (Finset.univ.filter fun j : Fin P.card ↦ j.val / k = i).image (spatialPoint P)

/-- Definitional unfolding of `Dynamics.rotationalGroup`. -/
lemma rotationalGroup_def (P : Finset UnitAddCircle) (k i : ℕ) :
    rotationalGroup P k i =
      (Finset.univ.filter fun j : Fin P.card ↦ j.val / k = i).image (spatialPoint P) := rfl

/-- Membership characterization for `Dynamics.rotationalGroup`. -/
@[simp, grind =] lemma mem_rotationalGroup_iff (P : Finset UnitAddCircle) (k i : ℕ)
    (x : UnitAddCircle) :
    x ∈ rotationalGroup P k i ↔ ∃ j : Fin P.card, j.val / k = i ∧ spatialPoint P j = x := by
  simp [rotationalGroup_def]

/-- Distinct groups `rotationalGroup P k i₁` and `rotationalGroup P k i₂` are pairwise disjoint. -/
theorem pairwiseDisjoint_rotationalGroup (P : Finset UnitAddCircle) (k : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (rotationalGroup P k) := fun i₁ _ i₂ _ hne ↦
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨j₁, hj₁, rfl⟩ := (mem_rotationalGroup_iff P k i₁ x).mp hx₁
    obtain ⟨j₂, hj₂, hjj⟩ := (mem_rotationalGroup_iff P k i₂ _).mp hx₂
    obtain rfl := spatialPoint_injective P hjj; exact hne (hj₁.symm.trans hj₂)

/-- The first `q` groups partition `P` whenever `P.card = q * k`. -/
theorem biUnion_rotationalGroup {P : Finset UnitAddCircle} {q k : ℕ} (hcard : P.card = q * k) :
    (Finset.range q).biUnion (rotationalGroup P k) = P := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_range, mem_rotationalGroup_iff]
  refine ⟨fun ⟨_, _, j, _, hj⟩ ↦ hj ▸ spatialPoint_mem P j, fun hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hx
  exact ⟨j.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hcard]; exact j.isLt), j, rfl, rfl⟩

/-- `circleMulMap d` maps group `i` onto group `(i + p) % q`. -/
theorem rotationalGroup_image_circleMulMap {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) {i : ℕ} (hi : i < q) :
    (rotationalGroup P k i).image (circleMulMap d) = rotationalGroup P k ((i + p) % q) := by
  have hk := hP.2.2.1; have hcard := hP.2.2.2.2.1
  have hP_pos : 0 < P.card := by rw [hcard]; exact Nat.mul_pos hP.2.1 hk
  ext y; simp only [Finset.mem_image, mem_rotationalGroup_iff]
  constructor
  · rintro ⟨_, ⟨j, hj_div, rfl⟩, rfl⟩
    rw [hP.2.2.2.2.2.2.2 j]
    refine ⟨⟨(j.val + p * k) % P.card, Nat.mod_lt _ hP_pos⟩, ?_, rfl⟩
    have hj_eq : j.val = i * k + j.val % k := by rw [← hj_div, mul_comm, Nat.div_add_mod]
    have hmod_div : (j.val + p * k) % (q * k) / k = (i + p) % q := by
      rw [hj_eq, add_mul_mod_mul hP.2.1 (Nat.mod_lt j.val hk), Nat.add_comm, mul_comm,
        Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), zero_add]
    simpa only [Fin.val_mk, hcard] using hmod_div
  · rintro ⟨j, hj_div, rfl⟩
    let jv := j.val
    have hj_eq : jv = ((i + p) % q) * k + jv % k := by rw [← hj_div, mul_comm, Nat.div_add_mod]
    let r : ℕ := ((i + p) % q + (q - p % q)) % q
    have hr_eq : r = i := by
      dsimp only [r]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, mod_add_cancel hi p]
    have hj₀_lt : r * k + jv % k < P.card := by
      rw [hcard]; nlinarith [Nat.mod_lt ((i + p) % q + (q - p % q)) hP.2.1, Nat.mod_lt jv hk]
    let j₀ : Fin P.card := ⟨r * k + jv % k, hj₀_lt⟩
    refine ⟨spatialPoint P j₀, ⟨j₀, by dsimp [j₀]; rw [Nat.add_comm, mul_comm,
      Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (Nat.mod_lt _ hk), zero_add, hr_eq], rfl⟩, ?_⟩
    rw [hP.2.2.2.2.2.2.2 j₀]
    exact congrArg (spatialPoint P) (Fin.ext (by
      have hm : (r * k + jv % k + p * k) % (q * k) = jv := by
        rw [hr_eq, add_mul_mod_mul hP.2.1 (Nat.mod_lt jv hk), ← hj_eq]
      simpa only [Fin.val_mk, j₀, hcard] using hm))

/-- `circleMulMap d` preserves the fundamental-domain coordinate ordering on each group
`rotationalGroup P k i`. -/
theorem coord_circleMulMap_lt_iff_of_mem_rotationalGroup {d p q k i : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P)
    {x y : UnitAddCircle} (hx : x ∈ rotationalGroup P k i) (hy : y ∈ rotationalGroup P k i) :
    UnitAddCircle.coord (circleMulMap d x) < UnitAddCircle.coord (circleMulMap d y) ↔
      UnitAddCircle.coord x < UnitAddCircle.coord y := by
  have hk := hP.2.2.1; have hcard := hP.2.2.2.2.1
  obtain ⟨jx, hjx, rfl⟩ := (mem_rotationalGroup_iff P k i x).mp hx
  obtain ⟨jy, hjy, rfl⟩ := (mem_rotationalGroup_iff P k i y).mp hy
  rw [hP.2.2.2.2.2.2.2 jx, hP.2.2.2.2.2.2.2 jy, coord_spatialPoint_lt_iff,
    coord_spatialPoint_lt_iff, Fin.lt_def, Fin.lt_def]; dsimp only
  let ax := jx.val; let ay := jy.val
  have hx_eq : ax = i * k + ax % k := by rw [← hjx, mul_comm, Nat.div_add_mod]
  have hy_eq : ay = i * k + ay % k := by rw [← hjy, mul_comm, Nat.div_add_mod]
  have hm1 : (ax + p * k) % (q * k) = ((i + p) % q) * k + ax % k := by
    nth_rw 1 [hx_eq]; exact add_mul_mod_mul hP.2.1 (Nat.mod_lt ax hk)
  have hm2 : (ay + p * k) % (q * k) = ((i + p) % q) * k + ay % k := by
    nth_rw 1 [hy_eq]; exact add_mul_mod_mul hP.2.1 (Nat.mod_lt ay hk)
  change (ax + p * k) % P.card < (ay + p * k) % P.card ↔ ax < ay
  rw [hcard, hm1, hm2]; nth_rw 2 [hx_eq, hy_eq]; omega

/-- The `m`-th orbit slice $\mathcal{O}_m = \{x_{i k + m} : 0 \le i < q\}$ of `P`. -/
noncomputable def rotationalOrbitSlice (P : Finset UnitAddCircle) (q k m : ℕ) :
    Finset UnitAddCircle :=
  (Finset.univ.filter fun j : Fin P.card ↦ j.val < q * k ∧ j.val % k = m).image (spatialPoint P)

/-- Definitional unfolding of `Dynamics.rotationalOrbitSlice`. -/
lemma rotationalOrbitSlice_def (P : Finset UnitAddCircle) (q k m : ℕ) :
    rotationalOrbitSlice P q k m =
      (Finset.univ.filter fun j : Fin P.card ↦ j.val < q * k ∧ j.val % k = m).image
        (spatialPoint P) := rfl

/-- Membership characterization for `Dynamics.rotationalOrbitSlice`. -/
@[simp, grind =] lemma mem_rotationalOrbitSlice_iff (P : Finset UnitAddCircle) (q k m : ℕ)
    (x : UnitAddCircle) :
    x ∈ rotationalOrbitSlice P q k m ↔
      ∃ j : Fin P.card, j.val < q * k ∧ j.val % k = m ∧ spatialPoint P j = x := by
  simp [rotationalOrbitSlice_def, and_assoc]

/-- Under `P.card = q * k` and `m < k`, each orbit slice has cardinality `q`. -/
theorem card_rotationalOrbitSlice {P : Finset UnitAddCircle} {q k m : ℕ} (hm : m < k)
    (hcard : P.card = q * k) : (rotationalOrbitSlice P q k m).card = q := by
  rw [rotationalOrbitSlice_def, Finset.card_image_of_injective _ (spatialPoint_injective P)]
  let f : Fin q → Fin P.card := fun i ↦ ⟨i.val * k + m, by rw [hcard]; nlinarith [i.isLt]⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right
    (by omega : 0 < k) (by have := congrArg Fin.val hab; dsimp [f] at this; omega))
  have himg : Finset.univ.filter (fun j : Fin P.card ↦ j.val < q * k ∧ j.val % k = m) =
      Finset.univ.image f := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun ⟨hlt, hmod⟩ ↦ ⟨⟨j.val / k, Nat.div_lt_of_lt_mul (mul_comm q k ▸ hlt)⟩,
        Fin.ext (by dsimp [f]; rw [← hmod, mul_comm (j.val / k) k, Nat.div_add_mod])⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; exact ⟨by dsimp [f]; nlinarith [i.isLt],
        by dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]⟩⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Each orbit slice `rotationalOrbitSlice P q k m` ($m < k$) of a rotational set is a rotational
periodic orbit of rotation number `p / q`. -/
theorem isRotationalOrbit_rotationalOrbitSlice {d p q k m : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hm : m < k) :
    IsRotationalOrbit d p q (rotationalOrbitSlice P q k m) := by
  have hcard_O := card_rotationalOrbitSlice hm hP.2.2.2.2.1
  let f : Fin (rotationalOrbitSlice P q k m).card → UnitAddCircle := fun i ↦
    spatialPoint P ⟨i.val * k + m, by
      have hi : i.val < q := lt_of_lt_of_eq i.isLt hcard_O; rw [hP.2.2.2.2.1]; nlinarith⟩
  have hf_mono : StrictMono (fun i ↦ UnitAddCircle.coord (f i)) := fun a b hab ↦ by
    dsimp only [f]; rw [coord_spatialPoint_lt_iff, Fin.lt_def]
    nlinarith [show a.val < b.val from hab, hP.2.2.1]
  have hf_range : Set.range f = (rotationalOrbitSlice P q k m : Set UnitAddCircle) := by
    ext x; simp only [Set.mem_range, Finset.mem_coe, mem_rotationalOrbitSlice_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hlt, hmod, hj⟩ ↦ ?_⟩
    · have hi_q : i.val < q := lt_of_lt_of_eq i.isLt hcard_O
      exact ⟨⟨i.val * k + m, by rw [hP.2.2.2.2.1]; nlinarith⟩,
        by nlinarith, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm], hi⟩
    · refine ⟨⟨j.val / k, hcard_O.symm ▸ Nat.div_lt_of_lt_mul (mul_comm q k ▸ hlt)⟩, ?_⟩
      rw [← hj]; exact congrArg (spatialPoint P) (Fin.ext (by
        dsimp only [f]; rw [← hmod, mul_comm (j.val / k) k, Nat.div_add_mod]))
  have hf_eq := eq_spatialPoint_of_strictMono_range hf_mono hf_range
  refine isRotationalOrbit_of_shift hP.1 hP.2.1 hP.2.2.2.1 hcard_O fun i ↦ ?_
  rw [← hf_eq]; dsimp only [f]; rw [hP.2.2.2.2.2.2.2]
  exact congrArg (spatialPoint P) (Fin.ext (by
    simpa only [Fin.val_mk, hP.2.2.2.2.1, hcard_O] using
      add_mul_mod_mul hP.2.1 hm (i := i.val) (p := p)))

/-- Distinct orbit slices `rotationalOrbitSlice P q k m₁` and `rotationalOrbitSlice P q k m₂` are
pairwise disjoint. -/
theorem pairwiseDisjoint_rotationalOrbitSlice (P : Finset UnitAddCircle) (q k : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (rotationalOrbitSlice P q k) := fun m₁ _ m₂ _ hne ↦
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨j₁, _, hm₁, rfl⟩ := (mem_rotationalOrbitSlice_iff P q k m₁ x).mp hx₁
    obtain ⟨j₂, _, hm₂, hjj⟩ := (mem_rotationalOrbitSlice_iff P q k m₂ _).mp hx₂
    obtain rfl := spatialPoint_injective P hjj; exact hne (hm₁.symm.trans hm₂)

/-- The first `k` orbit slices partition `P` whenever `P.card = q * k`. -/
theorem biUnion_rotationalOrbitSlice {P : Finset UnitAddCircle} {q k : ℕ}
    (hcard : P.card = q * k) : (Finset.range k).biUnion (rotationalOrbitSlice P q k) = P := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_range, mem_rotationalOrbitSlice_iff]
  refine ⟨fun ⟨_, _, j, _, _, hj⟩ ↦ hj ▸ spatialPoint_mem P j, fun hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := exists_spatialPoint_eq hx; have hj_lt : j.val < q * k := hcard ▸ j.isLt
  have hk_pos : 0 < k := by by_contra hk0; rw [show k = 0 by omega, mul_zero] at hj_lt; omega
  exact ⟨j.val % k, Nat.mod_lt _ hk_pos, j, hj_lt, rfl, rfl⟩

private lemma sbtw_spatialPoint_iff {P : Finset UnitAddCircle} {i j m : Fin P.card} :
    sbtw (spatialPoint P i) (spatialPoint P j) (spatialPoint P m) ↔
      (i < j ∧ j < m) ∨ (j < m ∧ m < i) ∨ (m < i ∧ i < j) := by
  have hfwd : ∀ a b c : Fin P.card, a < b → b < c →
      sbtw (spatialPoint P a) (spatialPoint P b) (spatialPoint P c) := fun a b c hab hbc ↦ by
    rw [← isPositivelyOrientedTriple_iff_sbtw]
    exact ⟨_, _, _, UnitAddCircle.coe_coord _, UnitAddCircle.coe_coord _, UnitAddCircle.coe_coord _,
      (coord_spatialPoint_lt_iff P a b).mpr hab, (coord_spatialPoint_lt_iff P b c).mpr hbc,
      by linarith [UnitAddCircle.coord_nonneg (spatialPoint P a),
        UnitAddCircle.coord_lt_one (spatialPoint P c)]⟩
  have hcyc : ∀ a b c : Fin P.card,
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) →
        sbtw (spatialPoint P a) (spatialPoint P b) (spatialPoint P c) := by
    rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    exacts [hfwd a b c h1 h2, (hfwd b c a h1 h2).cyclic_right, (hfwd c a b h1 h2).cyclic_left]
  refine ⟨fun hs ↦ ?_, hcyc i j m⟩
  rcases Order.Circular.sbtw_iff_btw_and_ne.mp hs with ⟨_, hij, hjm, hmi⟩
  by_contra hnot
  have hrev : (i < m ∧ m < j) ∨ (m < j ∧ j < i) ∨ (j < i ∧ i < m) := by
    rcases lt_or_gt_of_ne (fun h ↦ hij (congrArg (spatialPoint P) h)) with _ | _ <;>
      rcases lt_or_gt_of_ne (fun h ↦ hjm (congrArg (spatialPoint P) h)) with _ | _ <;>
      rcases lt_or_gt_of_ne (fun h ↦ hmi (congrArg (spatialPoint P) h)) with _ | _ <;> omega
  exact sbtw_asymm hs (hcyc m j i (by tauto))

private lemma fin_sbtw_succ {N : ℕ} (hN : 3 ≤ N) (i l : Fin N)
    (hli : l ≠ i) (hli' : l.val ≠ (i.val + 1) % N) :
    let i' : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
    (i' < l ∧ l < i) ∨ (l < i ∧ i < i') ∨ (i < i' ∧ i' < l) := by
  intro i'; have h1 : l.val ≠ i.val := fun h ↦ hli (Fin.ext h)
  have h2 : l.val ≠ (i.val + 1) % N := hli'
  by_cases htop : i.val + 1 < N
  · have hmod := Nat.mod_eq_of_lt htop
    rw [hmod] at h2
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · right; left; exact ⟨Fin.mk_lt_mk.mpr hlt, Fin.mk_lt_mk.mpr (by rw [hmod]; omega)⟩
    · right; right
      exact ⟨Fin.mk_lt_mk.mpr (by rw [hmod]; omega), Fin.mk_lt_mk.mpr (by rw [hmod]; omega)⟩
  · have hlast : i.val = N - 1 := by omega
    have h0 : (i.val + 1) % N = 0 := by rw [hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
    rw [hlast] at h1; rw [h0] at h2
    left; exact ⟨Fin.mk_lt_mk.mpr (by rw [h0]; omega), Fin.mk_lt_mk.mpr (by rw [hlast]; omega)⟩

/-- Cyclic-order characterization of rotational sets (`3 ≤ P.card`). -/
theorem isRotationalSet_of_strictMono_cyclic {d : ℕ} (hd : 1 < d)
    {P : Finset UnitAddCircle} (hcard : 3 ≤ P.card)
    (hinv : P.image (circleMulMap d) ⊆ P) (hinj : Set.InjOn (circleMulMap d) P)
    (hcyl : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, sbtw x y z →
      sbtw (circleMulMap d x) (circleMulMap d y) (circleMulMap d z)) :
    ∃ p q k : ℕ, p < q ∧ IsRotationalSet d p q k P := by
  let step : Fin P.card → Fin P.card := fun i ↦ Classical.choose
    (exists_spatialPoint_eq (hinv (Finset.mem_image_of_mem _ (spatialPoint_mem P i))))
  have hstep : ∀ i : Fin P.card, circleMulMap d (spatialPoint P i) = spatialPoint P (step i) :=
    fun i ↦ (Classical.choose_spec (exists_spatialPoint_eq
      (hinv (Finset.mem_image_of_mem _ (spatialPoint_mem P i))))).symm
  have hstep_inj : Function.Injective step := fun a b hab ↦ spatialPoint_injective P <|
    hinj (spatialPoint_mem P a) (spatialPoint_mem P b) (by rw [hstep a, hstep b, hab])
  have hstep_surj : Function.Surjective step := Finite.injective_iff_surjective.mp hstep_inj
  have hsucc : ∀ i : Fin P.card,
      step ⟨(i.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ =
        ⟨((step i).val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ := fun i ↦ by
    let i' : Fin P.card := ⟨(i.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩
    let m : Fin P.card := ⟨((step i).val + 1) % P.card, Nat.mod_lt _ (by omega)⟩
    by_contra hne
    have hmod_ne : ∀ j : Fin P.card,
        (⟨(j.val + 1) % P.card, Nat.mod_lt _ (by omega)⟩ : Fin P.card) ≠ j := by
      intro j h; have hv := congrArg Fin.val h; dsimp only at hv
      by_cases hlt : j.val + 1 < P.card
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hlast : j.val = P.card - 1 := by omega
        rw [hlast, Nat.sub_add_cancel (by omega), Nat.mod_self] at hv; omega
    have h1 := fin_sbtw_succ hcard (step i) (step i')
      (fun h ↦ hmod_ne i (hstep_inj h)) (fun h ↦ hne (Fin.ext h))
    obtain ⟨l, hl⟩ := hstep_surj m
    have h2 : (step i' < m ∧ m < step i) ∨ (m < step i ∧ step i < step i') ∨
        (step i < step i' ∧ step i' < m) := by
      rw [← hl, ← sbtw_spatialPoint_iff, ← hstep i', ← hstep l, ← hstep i]
      exact hcyl _ (spatialPoint_mem P i') _ (spatialPoint_mem P l) _ (spatialPoint_mem P i)
        (sbtw_spatialPoint_iff.mpr (fin_sbtw_succ hcard i l
          (fun h ↦ hmod_ne (step i) (hl.symm.trans (congrArg step h)))
          (fun h ↦ hne ((congrArg step (Fin.ext h : l = i')).symm.trans hl))))
    simp only [Fin.lt_def, i', m] at h1 h2
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> omega
  let r := (step ⟨0, by omega⟩).val
  have hshift_r : ∀ n (hn : n < P.card), (step ⟨n, hn⟩).val = (n + r) % P.card := by
    intro n; induction n with
    | zero => intro _; simpa [r] using (Nat.mod_eq_of_lt (step ⟨0, by omega⟩).isLt).symm
    | succ n ih =>
      intro hn
      have heq : (⟨(n + 1) % P.card, Nat.mod_lt _ (by omega)⟩ : Fin P.card) = ⟨n + 1, hn⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hn)
      have hcongr : (step ⟨(n + 1) % P.card, Nat.mod_lt _ (by omega)⟩).val =
          ((step ⟨n, by omega⟩).val + 1) % P.card := congrArg Fin.val (hsucc ⟨n, by omega⟩)
      rw [heq, ih (by omega), Nat.mod_add_mod] at hcongr
      rw [hcongr]; congr 1; ring
  let k := Nat.gcd r P.card; let q := P.card / k; let p := r / k
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right r (by omega)
  have hqk : q * k = P.card := Nat.div_mul_cancel (Nat.gcd_dvd_right r P.card)
  have hpk : p * k = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r P.card)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r P.card)) hk_pos
  have hp_lt : p < q := by have := (step ⟨0, by omega⟩).isLt; nlinarith [hqk, hpk, hk_pos]
  refine ⟨p, q, k, hp_lt, isRotationalSet_iff_shift.mpr
    ⟨hd, hq_pos, hk_pos, Nat.coprime_div_gcd_div_gcd hk_pos, hqk.symm, fun i ↦ ?_⟩⟩
  rw [hstep i]; exact congrArg (spatialPoint P) (Fin.ext (by rw [hshift_r i.val i.isLt, hpk]))

end RotationalSets

end Dynamics
