module

public import PaperLib.Combinatorics.ParkingFunction.SequentialOutcome
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Classical Parking Outcome Permutations and Spiro's Outcome-Fiber Theorem

This module formalizes the outcome permutation `parkingOutcomePerm` of a classical parking function
`x : Fin n → Fin n`, the contiguous left-run span `spiroSpan`, and Spiro's product formula for the
cardinality of each outcome fiber of classical parking functions, proved under standard Lean axioms.

## Main declarations

* **Classical outcome permutation**:
  `Combinatorics.parkingOutcomePerm`, `Combinatorics.parkingOutcomePerm_def`,
  `Combinatorics.classicalOutcome_eq_some_parkingOutcomePerm`,
  `Combinatorics.le_parkingOutcomePerm_apply`, `Combinatorics.parkingOutcomePerm_zero`,
  `Combinatorics.classicalOutcome_parkingOutcomePerm_symm`,
  `Combinatorics.parkingOutcomePerm_eq_iff`,
  `Combinatorics.classicalOccupiedBefore_eq_image_parkingOutcomePerm`.
* **Contiguous left-run spans and Spiro's outcome-fiber theorem**:
  `Combinatorics.spiroSpan`, `Combinatorics.spiroSpan_def`, `Combinatorics.one_le_spiroSpan`,
  `Combinatorics.spiroSpan_le`, `Combinatorics.spiroSpan_zero`, `Combinatorics.le_spiroSpan_iff`,
  `Combinatorics.sub_spiroSpan_le_iff`, `Combinatorics.exists_parkingOutcomePerm_eq_iff`,
  `Combinatorics.card_parkingFunctions_outcome_eq`,
  `Combinatorics.sum_prod_spiroSpan_symm_eq_card_parkingFunctions`,
  `Combinatorics.sum_prod_spiroSpan_eq_card_parkingFunctions`.
* **Asymmetry under permutation inversion on `Fin 4`**:
  `Combinatorics.spiroCyclePerm4`, `Combinatorics.spiroCyclePerm4_apply_vec`,
  `Combinatorics.spiroCyclePerm4_symm_apply_vec`,
  `Combinatorics.prod_spiroSpan_symm_spiroCyclePerm4`,
  `Combinatorics.prod_spiroSpan_spiroCyclePerm4`,
  `Combinatorics.prod_spiroSpan_symm_ne_prod_spiroSpan_spiroCyclePerm4`,
  `Combinatorics.card_parkingFunctions_outcome_eq_spiroCyclePerm4`.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton, *Metered Parking Functions*,
  arXiv:2406.12941 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Classical outcome permutation and Spiro's outcome-fiber theorem -/

section SpiroFiber

variable {n : ℕ}

/-- The outcome permutation `parkingOutcomePerm x hx : Equiv.Perm (Fin n)` of a parking function
`x : Fin n → Fin n`, sending each car `i : Fin n` to the unique spot where it parks under
`classicalOutcome x`. -/
@[expose] def parkingOutcomePerm (x : Fin n → Fin n) (hx : IsParkingFunction x) :
    Equiv.Perm (Fin n) where
  toFun i := (classicalOutcome x i).get
    ((forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i)
  invFun p :=
    (Finset.univ.filter fun i : Fin n ↦ classicalOutcome x i = some p).min'
      (let ⟨i, hi⟩ := exists_classicalOutcome_eq_some_of_isParkingFunction x hx p;
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  left_inv i := by
    let p := (classicalOutcome x i).get
      ((forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i)
    have hip : classicalOutcome x i = some p := (Option.some_get _).symm
    have hmem := Finset.min'_mem
      (Finset.univ.filter fun k : Fin n ↦ classicalOutcome x k = some p)
      (let ⟨k, hk⟩ := exists_classicalOutcome_eq_some_of_isParkingFunction x hx p;
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    exact classicalOutcome_injective_of_eq_some (Finset.mem_filter.mp hmem).2 hip
  right_inv p := by
    have hmem := Finset.min'_mem
      (Finset.univ.filter fun k : Fin n ↦ classicalOutcome x k = some p)
      (let ⟨k, hk⟩ := exists_classicalOutcome_eq_some_of_isParkingFunction x hx p;
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩)
    have hp : classicalOutcome x _ = some p := (Finset.mem_filter.mp hmem).2
    simp only [hp, Option.get_some]

/-- Definitional unfolding of `Combinatorics.parkingOutcomePerm` on car `i`. -/
theorem parkingOutcomePerm_def (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    parkingOutcomePerm x hx i =
      (classicalOutcome x i).get
        ((forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i) := by
  rfl

/-- Evaluating `classicalOutcome x` on a parking function `x` yields `some` of
`parkingOutcomePerm x hx`. -/
@[simp, grind =]
theorem classicalOutcome_eq_some_parkingOutcomePerm (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (i : Fin n) :
    classicalOutcome x i = some (parkingOutcomePerm x hx i) := by
  rw [parkingOutcomePerm_def]
  exact (Option.some_get ((forall_classicalOutcome_isSome_iff_isParkingFunction x).mpr hx i)).symm

/-- Every car parks at or to the right of its preferred spot: `x i ≤ parkingOutcomePerm x hx i`. -/
theorem le_parkingOutcomePerm_apply (x : Fin n → Fin n) (hx : IsParkingFunction x) (i : Fin n) :
    x i ≤ parkingOutcomePerm x hx i :=
  le_of_classicalOutcome_eq_some (classicalOutcome_eq_some_parkingOutcomePerm x hx i)

/-- Car `0` always parks directly at its preferred spot under `parkingOutcomePerm`. -/
@[simp, grind =]
theorem parkingOutcomePerm_zero (x : Fin n → Fin n) (hx : IsParkingFunction x) (hn : 0 < n) :
    parkingOutcomePerm x hx ⟨0, hn⟩ = x ⟨0, hn⟩ := by
  have h := classicalOutcome_eq_some_parkingOutcomePerm x hx ⟨0, hn⟩
  rw [classicalOutcome_zero] at h
  exact Option.some.inj h.symm

/-- Applying `classicalOutcome x` to the car `(parkingOutcomePerm x hx).symm s` assigned to spot `s`
returns `some s`. -/
@[grind =]
theorem classicalOutcome_parkingOutcomePerm_symm (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (s : Fin n) :
    classicalOutcome x ((parkingOutcomePerm x hx).symm s) = some s := by
  rw [classicalOutcome_eq_some_parkingOutcomePerm x hx, Equiv.apply_symm_apply]

/-- `parkingOutcomePerm x hx = π` holds if and only if `classicalOutcome x i = some (π i)` for every
car `i : Fin n`. -/
theorem parkingOutcomePerm_eq_iff (x : Fin n → Fin n) (hx : IsParkingFunction x)
    (π : Equiv.Perm (Fin n)) :
    parkingOutcomePerm x hx = π ↔ ∀ i : Fin n, classicalOutcome x i = some (π i) := by
  constructor
  · rintro rfl i
    exact classicalOutcome_eq_some_parkingOutcomePerm x hx i
  · intro h
    ext i
    have hi := h i
    rw [classicalOutcome_eq_some_parkingOutcomePerm x hx i] at hi
    exact congrArg Fin.val (Option.some.inj hi)

/-- For a parking function `x`, the spots occupied before car `i` are precisely the images of
`Finset.Iio i` under `parkingOutcomePerm x hx`. -/
theorem classicalOccupiedBefore_eq_image_parkingOutcomePerm (x : Fin n → Fin n)
    (hx : IsParkingFunction x) (i : Fin n) :
    classicalOccupiedBefore x i = (Finset.Iio i).image (parkingOutcomePerm x hx) := by
  ext p
  simp only [mem_classicalOccupiedBefore, Finset.mem_image, Finset.mem_Iio,
    classicalOutcome_eq_some_parkingOutcomePerm x hx, Option.some.injEq]
  rfl

/-- **Spiro's left-weak-record span** `spiroSpan σ s` of a permutation `σ : Equiv.Perm (Fin n)` at
position `s : Fin n`: the largest `j ∈ {1, …, s.1 + 1}` such that `σ r ≤ σ s` for every `r : Fin n`
with `s.1 + 1 - j ≤ r.1 ≤ s.1`. -/
@[expose] def spiroSpan (σ : Equiv.Perm (Fin n)) (s : Fin n) : ℕ :=
  ((Finset.Icc 1 (s.val + 1)).filter fun j : ℕ ↦
    ∀ r : Fin n, s.val + 1 - j ≤ r.val → r.val ≤ s.val → σ r ≤ σ s).max'
    ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 s.val⟩, fun r hr₁ hr₂ ↦ by
        have hrs : r = s := Fin.ext (Nat.le_antisymm hr₂ (by omega))
        rw [hrs]⟩⟩

/-- Definitional unfolding of `Combinatorics.spiroSpan`. -/
theorem spiroSpan_def (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    spiroSpan σ s =
      ((Finset.Icc 1 (s.val + 1)).filter fun j : ℕ ↦
        ∀ r : Fin n, s.val + 1 - j ≤ r.val → r.val ≤ s.val → σ r ≤ σ s).max'
        ⟨1, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 s.val⟩, fun r hr₁ hr₂ ↦ by
            have hrs : r = s := Fin.ext (Nat.le_antisymm hr₂ (by omega))
            rw [hrs]⟩⟩ :=
  rfl

private lemma spiroSpan_mem_filter (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    spiroSpan σ s ∈
      (Finset.Icc 1 (s.val + 1)).filter fun j : ℕ ↦
        ∀ r : Fin n, s.val + 1 - j ≤ r.val → r.val ≤ s.val → σ r ≤ σ s := by
  rw [spiroSpan_def]
  exact Finset.max'_mem _ _

/-- Every Spiro span is at least `1`. -/
theorem one_le_spiroSpan (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    1 ≤ spiroSpan σ s :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (spiroSpan_mem_filter σ s)).1).1

/-- Every Spiro span at position `s` is at most `s.1 + 1`. -/
theorem spiroSpan_le (σ : Equiv.Perm (Fin n)) (s : Fin n) :
    spiroSpan σ s ≤ s.val + 1 :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (spiroSpan_mem_filter σ s)).1).2

/-- At spot `0`, `spiroSpan` is always `1`. -/
@[simp, grind =]
theorem spiroSpan_zero (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    spiroSpan σ ⟨0, hn⟩ = 1 :=
  le_antisymm (spiroSpan_le σ ⟨0, hn⟩) (one_le_spiroSpan σ ⟨0, hn⟩)

/-- Exact characterization of `j ≤ spiroSpan σ s` for arbitrary `j : ℕ`, with explicit upper bound
`j ≤ s.1 + 1` guarding natural-number subtraction. -/
theorem le_spiroSpan_iff {σ : Equiv.Perm (Fin n)} {s : Fin n} {j : ℕ} :
    j ≤ spiroSpan σ s ↔
      j ≤ s.val + 1 ∧ ∀ r : Fin n, s.val + 1 - j ≤ r.val → r.val ≤ s.val → σ r ≤ σ s := by
  constructor
  · intro hj
    have hmax := Finset.mem_filter.mp (spiroSpan_mem_filter σ s)
    refine ⟨hj.trans (Finset.mem_Icc.mp hmax.1).2, fun r hr₁ hr₂ ↦ hmax.2 r ?_ hr₂⟩
    omega
  · rintro ⟨hj_ub, hcond⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact Nat.zero_le _
    · rw [spiroSpan_def]
      exact Finset.le_max' _ j
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj_pos, hj_ub⟩, hcond⟩)

/-- Rewriting the preference-box interval `s.1 + 1 - spiroSpan σ s ≤ a.1 ∧ a ≤ s` as the
suffix-dominance condition `a ≤ s ∧ ∀ q : Fin n, a ≤ q → q < s → σ q < σ s`. -/
theorem sub_spiroSpan_le_iff {σ : Equiv.Perm (Fin n)} {a s : Fin n} :
    (s.val + 1 - spiroSpan σ s ≤ a.val ∧ a ≤ s) ↔
      (a ≤ s ∧ ∀ q : Fin n, a ≤ q → q < s → σ q < σ s) := by
  constructor
  · rintro ⟨hlo, has⟩
    have hspan_ub : spiroSpan σ s ≤ s.val + 1 := spiroSpan_le σ s
    have hj_le : s.val + 1 - a.val ≤ spiroSpan σ s := by omega
    have hcond := (le_spiroSpan_iff.mp hj_le).2
    refine ⟨has, fun q haq hqs ↦ lt_of_le_of_ne (hcond q (by omega) (le_of_lt hqs)) fun heq ↦ ?_⟩
    exact ne_of_lt hqs (σ.injective heq)
  · rintro ⟨has, hlt⟩
    have hj_le : s.val + 1 - a.val ≤ spiroSpan σ s := by
      refine le_spiroSpan_iff.mpr ⟨by omega, fun q hqa hqs ↦ ?_⟩
      have haq : a ≤ q := by
        rw [Fin.le_def]
        omega
      rcases lt_or_eq_of_le hqs with hq_lt | hq_eq
      · exact le_of_lt (hlt q haq hq_lt)
      · rw [Fin.ext hq_eq]
    exact ⟨by omega, has⟩

/-- **Per-outcome preference-box characterization**: a tuple `x : Fin n → Fin n` is a parking
function with `parkingOutcomePerm x hx = π` if and only if each coordinate `x i` lies in the
contiguous interval `[(π i).1 + 1 - spiroSpan π.symm (π i), π i]`. -/
theorem exists_parkingOutcomePerm_eq_iff (x : Fin n → Fin n) (π : Equiv.Perm (Fin n)) :
    (∃ hx : IsParkingFunction x, parkingOutcomePerm x hx = π) ↔
      ∀ i : Fin n, (π i).val + 1 - spiroSpan π.symm (π i) ≤ (x i).val ∧ x i ≤ π i := by
  constructor
  · rintro ⟨hx, rfl⟩ i
    rw [sub_spiroSpan_le_iff]
    refine ⟨le_parkingOutcomePerm_apply x hx i, fun q hxq hqlt ↦ ?_⟩
    rw [Equiv.symm_apply_apply]
    have hmem : q ∈ classicalOccupiedBefore x i :=
      mem_of_firstAvailableSpot_eq_some_of_lt
        (by rw [← classicalOutcome_eq_firstAvailableSpot,
              classicalOutcome_eq_some_parkingOutcomePerm])
        hxq hqlt
    obtain ⟨k, hki, hkq⟩ := mem_classicalOccupiedBefore.mp hmem
    have hk_eq : k = (parkingOutcomePerm x hx).symm q :=
      classicalOutcome_injective_of_eq_some hkq
        (classicalOutcome_parkingOutcomePerm_symm x hx q)
    exact hk_eq ▸ hki
  · intro hbox
    have hdom : ∀ i : Fin n,
        x i ≤ π i ∧ ∀ q : Fin n, x i ≤ q → q < π i → π.symm q < i := fun i ↦ by
      have hi := sub_spiroSpan_le_iff.mp (hbox i)
      simpa only [Equiv.symm_apply_apply] using hi
    have hout : ∀ i : Fin n, classicalOutcome x i = some (π i) := fun i ↦ by
      induction hd : i.val using Nat.strong_induction_on generalizing i with
      | _ d ih =>
        subst hd
        refine classicalOutcome_eq_some_iff.mpr ⟨(hdom i).1, ?_, ?_⟩
        · rintro hp_mem
          obtain ⟨k, hki, hkp⟩ := mem_classicalOccupiedBefore.mp hp_mem
          have hk_out := ih k.val hki k rfl
          rw [hk_out, Option.some.injEq] at hkp
          exact absurd (π.injective hkp) (ne_of_lt hki)
        · intro q hxq hqlt
          have hklt : π.symm q < i := (hdom i).2 q hxq hqlt
          refine mem_classicalOccupiedBefore.mpr ⟨π.symm q, hklt, ?_⟩
          rw [ih (π.symm q).val hklt (π.symm q) rfl, Equiv.apply_symm_apply]
    have hx : IsParkingFunction x :=
      (forall_classicalOutcome_isSome_iff_isParkingFunction x).mp fun i ↦ by
        rw [hout i]; rfl
    exact ⟨hx, (parkingOutcomePerm_eq_iff x hx π).mpr hout⟩

private lemma card_preference_interval {n : ℕ} (s : Fin n) {L : ℕ} (hL : L ≤ s.val + 1) :
    (Finset.univ.filter fun a : Fin n ↦ s.val + 1 - L ≤ a.val ∧ a ≤ s).card = L := by
  have hbij : (Finset.univ.filter fun a : Fin n ↦ s.val + 1 - L ≤ a.val ∧ a ≤ s).card =
      (Finset.Ico (s.val + 1 - L) (s.val + 1)).card := by
    refine Finset.card_bij (fun a _ ↦ a.val)
      (fun a ha ↦ by
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp ha).2
        exact Finset.mem_Ico.mpr ⟨h₁, Nat.lt_succ_of_le h₂⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, lt_of_lt_of_le h₂ s.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, Nat.lt_succ_iff.mp h₂⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]
  omega

/-- **Spiro's classical outcome-fiber theorem**: the number of parking functions `x : Fin n → Fin n`
whose sequential outcome permutation `parkingOutcomePerm x hx` equals `π` is
`∏ s : Fin n, spiroSpan π.symm s`. -/
theorem card_parkingFunctions_outcome_eq (π : Equiv.Perm (Fin n)) :
    ((parkingFunctions n).attach.filter fun x ↦
      parkingOutcomePerm x.val (mem_parkingFunctions.mp x.property) = π).card =
      ∏ s : Fin n, spiroSpan π.symm s := by
  let I : Fin n → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun a : Fin n ↦
      (π i).val + 1 - spiroSpan π.symm (π i) ≤ a.val ∧ a ≤ π i
  have hbij :
      ((parkingFunctions n).attach.filter fun x ↦
        parkingOutcomePerm x.val (mem_parkingFunctions.mp x.property) = π).card =
      (Fintype.piFinset I).card := by
    refine Finset.card_bij (fun x _ ↦ x.val)
      (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ?_)
    · have hπ : parkingOutcomePerm x.val (mem_parkingFunctions.mp x.property) = π :=
        (Finset.mem_filter.mp hx).2
      have hbox := (exists_parkingOutcomePerm_eq_iff x.val π).mp
        ⟨mem_parkingFunctions.mp x.property, hπ⟩
      exact Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ (x.val i), hbox i⟩
    · have hbox : ∀ i : Fin n, (π i).val + 1 - spiroSpan π.symm (π i) ≤ (y i).val ∧ y i ≤ π i :=
        fun i ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy i)).2
      obtain ⟨hy_pf, hy_perm⟩ := (exists_parkingOutcomePerm_eq_iff y π).mpr hbox
      refine ⟨⟨y, mem_parkingFunctions.mpr hy_pf⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hy_perm⟩, rfl⟩
  rw [hbij, Fintype.card_piFinset]
  have hcard_I : ∀ i : Fin n, (I i).card = spiroSpan π.symm (π i) := fun i ↦
    card_preference_interval (π i) (spiroSpan_le π.symm (π i))
  simp only [hcard_I]
  exact Equiv.prod_comp π (fun s ↦ spiroSpan π.symm s)

/-- Summing Spiro's outcome-fiber products `∏ s, spiroSpan π.symm s` over all
`π : Equiv.Perm (Fin n)` recovers the total number of parking functions of length `n`. -/
theorem sum_prod_spiroSpan_symm_eq_card_parkingFunctions (n : ℕ) :
    ∑ π : Equiv.Perm (Fin n), ∏ s : Fin n, spiroSpan π.symm s = (parkingFunctions n).card := by
  simp only [← card_parkingFunctions_outcome_eq]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun x : {x // x ∈ parkingFunctions n} ↦
      parkingOutcomePerm x.val (mem_parkingFunctions.mp x.property))
    (s := (parkingFunctions n).attach) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_attach] at hpart
  exact hpart.symm

/-- Summing `∏ s, spiroSpan σ s` over all permutations `σ : Equiv.Perm (Fin n)` equals
`(parkingFunctions n).card`. -/
theorem sum_prod_spiroSpan_eq_card_parkingFunctions (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), ∏ s : Fin n, spiroSpan σ s = (parkingFunctions n).card := by
  rw [← sum_prod_spiroSpan_symm_eq_card_parkingFunctions n]
  exact (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) (fun σ ↦ ∏ s : Fin n, spiroSpan σ s)).symm

end SpiroFiber

/-! ### Asymmetry under permutation inversion on `Fin 4` -/

section SpiroExample

/-- Outcome permutation on `Fin 4` fixing `0` and cycling `1 ↦ 2 ↦ 3 ↦ 1`, i.e. mapping
`![0, 1, 2, 3] ↦ ![0, 2, 3, 1]`. -/
@[expose] def spiroCyclePerm4 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2 * Equiv.swap 2 3

/-- One-line values of `spiroCyclePerm4`: `![0, 2, 3, 1]`. -/
theorem spiroCyclePerm4_apply_vec :
    (fun i : Fin 4 ↦ spiroCyclePerm4 i) = ![0, 2, 3, 1] := by
  funext i
  fin_cases i <;> decide

/-- One-line values of `spiroCyclePerm4.symm`: `![0, 3, 1, 2]`. -/
theorem spiroCyclePerm4_symm_apply_vec :
    (fun s : Fin 4 ↦ spiroCyclePerm4.symm s) = ![0, 3, 1, 2] := by
  funext s
  fin_cases s <;> decide

/-- For `π = spiroCyclePerm4` (`![0, 2, 3, 1]`), `∏ s : Fin 4, spiroSpan π.symm s = 4`. -/
theorem prod_spiroSpan_symm_spiroCyclePerm4 :
    ∏ s : Fin 4, spiroSpan spiroCyclePerm4.symm s = 4 := by
  decide

/-- For `π = spiroCyclePerm4` (`![0, 2, 3, 1]`), `∏ s : Fin 4, spiroSpan π s = 6`, witnessing
that `spiroSpan` is not invariant under inverting the permutation on `Fin 4`. -/
theorem prod_spiroSpan_spiroCyclePerm4 :
    ∏ s : Fin 4, spiroSpan spiroCyclePerm4 s = 6 := by
  decide

/-- On `Fin 4`, `∏ s, spiroSpan π.symm s ≠ ∏ s, spiroSpan π s` for `π = spiroCyclePerm4`. -/
theorem prod_spiroSpan_symm_ne_prod_spiroSpan_spiroCyclePerm4 :
    (∏ s : Fin 4, spiroSpan spiroCyclePerm4.symm s) ≠
      ∏ s : Fin 4, spiroSpan spiroCyclePerm4 s := by
  rw [prod_spiroSpan_symm_spiroCyclePerm4, prod_spiroSpan_spiroCyclePerm4]
  decide

/-- Exact outcome-fiber cardinality for `spiroCyclePerm4`: there are `4` parking functions of
length `4` with outcome `![0, 2, 3, 1]` (namely `![0, 2, 2, 0]`, `![0, 2, 2, 1]`, `![0, 2, 3, 0]`,
and `![0, 2, 3, 1]`). -/
theorem card_parkingFunctions_outcome_eq_spiroCyclePerm4 :
    ((parkingFunctions 4).attach.filter fun x ↦
      parkingOutcomePerm x.val (mem_parkingFunctions.mp x.property) = spiroCyclePerm4).card =
          4 := by
  rw [card_parkingFunctions_outcome_eq, prod_spiroSpan_symm_spiroCyclePerm4]


end SpiroExample

end Combinatorics
