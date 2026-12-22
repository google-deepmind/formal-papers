module

public import PaperLib.Geometry.Toric.PlanarFan

/-!
# Semi-Fano Planar Toric Fans and Star-Subdivision Bounds

Smooth and semi-Fano complete planar toric fans on `intCastVec : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)`,
divisor self-intersection numbers, star subdivision of smooth adjacent cones, the semi-Fano
cone-coordinate and no-new-directions bounds for semi-Fano toric blowups, Chan–Lau binomial
superpotential weights with their Pascal star-subdivision recurrence, and smooth/semi-Fano
surface witnesses (`ℙ²`, `ℙ¹ × ℙ¹`, `𝔽₁`, `𝔽₂`, `Bl₁ ℙ²`) together with sharpness counterexamples
(`𝔽₃` and the non-semi-Fano blowup of `𝔽₂`).

## Main declarations

- **Smooth fans, self-intersection, and semi-Fano rays**: `IsSmoothPlanarFanRays`,
  `isSmoothPlanarFanRays_iff`, `isSmoothPlanarFanRays_iff_isRegular`, `finTwoDet_basis_eq`,
  `finTwoDet_basis_unique`, `divisorSelfInt`, `divisorSelfInt_def`,
  `IsSmoothPlanarFanRays.prev_add_next_eq_neg_selfInt_smul`,
  `IsSmoothPlanarFanRays.prev_add_selfInt_smul_add_next`,
  `IsSmoothPlanarFanRays.divisorSelfInt_eq_of_relation`, `IsSemiFanoPlanarFanRays`,
  `isSemiFanoPlanarFanRays_iff`.
- **Star subdivision**: `starSubdividePlanarRays`, `starSubdividePlanarRays_def`,
  `starSubdividePlanarRays_insert`, `starSubdividePlanarRays_succAbove`,
  `mem_range_starSubdividePlanarRays_iff`, `IsSmoothPlanarFanRays.starSubdivide`,
  `IsSmoothPlanarFanRays.isSubdivision_starSubdivide`,
  `IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_insert`,
  `IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_left`,
  `IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_right`,
  `IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne`,
  `isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff`.
- **Semi-Fano cone-coordinate bounds & `-2`-chains**:
  `IsSmoothPlanarFanRays.negTwoChain_ray_eq`, `IsSmoothPlanarFanRays.blowup_negTwoChain_ray_eq`,
  `semiFano_pos_coord_ray_eq`, `semiFano_pos_coord_chain_selfInt`,
  `semiFano_max_pos_coord_selfInt_gt_neg_two`, `semiFano_fan_sums`, `semiFano_fan_sums_coords`,
  `semiFano_no_new_directions_right`, `semiFano_no_new_directions_left`,
  `semiFano_no_new_directions`.
- **Chan–Lau binomial weights**: `chanLauBinomialWeight`, `chanLauBinomialWeight_def`,
  `chanLauBinomialWeight_pos`, `chanLauBinomialWeight_symm`,
  `chanLauBinomialWeight_succ_succ`, `chanLauBinomialWeight_recurrence`,
  `chanLauBinomialWeight_eq_choose_add_choose`.
- **Witnesses & sharpness counterexamples**: `hirzebruchRays`,
  `isSmoothPlanarFanRays_hirzebruchRays`, `divisorSelfInt_hirzebruchRays`,
  `isSemiFanoPlanarFanRays_hirzebruchRays_iff`, `isSemiFanoPlanarFanRays_stdProjPlane`,
  `isSemiFanoPlanarFanRays_p1ProdP1`, `isSemiFanoPlanarFanRays_hirzebruchOne`,
  `isSemiFanoPlanarFanRays_starSubdivide_stdProjPlane`,
  `hirzebruchTwoRays`, `isSemiFanoPlanarFanRays_hirzebruchTwo`,
  `isSemiFanoPlanarFanRays_starSubdivide_hirzebruchTwo_two`,
  `not_isSemiFanoPlanarFanRays_starSubdivide_hirzebruchTwo_zero`,
  `hirzebruchTwo_zero_violates_fan_sums`, `hirzebruchTwo_zero_violates_no_new_directions`,
  `hirzebruchThreeRays`, `isSmoothPlanarFanRays_hirzebruchThree`,
  `not_isSemiFanoPlanarFanRays_hirzebruchThree`, `hirzebruchThree_violates_fan_sums`,
  `hirzebruchThree_violates_no_new_directions`, `not_isSmoothPlanarFanRays_singularFakeProjPlane`.

## References

* Sam Bardwell-Evans, Man-Wai Mandy Cheung, Hansol Hong, Yu-Shen Lin, *Scattering Diagrams from
  Holomorphic Discs in Log Calabi-Yau Surfaces*, arXiv:2110.15234 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace TauCeti.Toric

/-! ### 1. Smooth Complete Planar Fans, Self-Intersection Numbers, and Semi-Fano Rays -/

section SmoothAndSemiFano

/-- A cyclic complete planar fan ray system is *smooth* (regular) if every adjacent ray pair has
determinant `1`. -/
def IsSmoothPlanarFanRays {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) : Prop :=
  IsCyclicPlanarFanRays r ∧ ∀ i : Fin c, finTwoDet (r i) (r (cyclicNext i)) = 1

@[simp, grind =] theorem isSmoothPlanarFanRays_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} :
    IsSmoothPlanarFanRays r ↔
      IsCyclicPlanarFanRays r ∧ ∀ i : Fin c, finTwoDet (r i) (r (cyclicNext i)) = 1 :=
  Iff.rfl

/-- Underlying cyclic complete planar fan ray system of a smooth planar fan ray system. -/
theorem IsSmoothPlanarFanRays.isCyclicPlanarFanRays {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) : IsCyclicPlanarFanRays r :=
  h.1

/-- Every adjacent cone of a smooth planar fan ray system has determinant `1`. -/
theorem IsSmoothPlanarFanRays.det_eq_one {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i : Fin c) : finTwoDet (r i) (r (cyclicNext i)) = 1 :=
  h.2 i

/-- Smoothness of a cyclic planar fan ray system is equivalent to regularity of `planarCyclicFan`.
-/
theorem isSmoothPlanarFanRays_iff_isRegular {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) :
    IsSmoothPlanarFanRays r ↔ (planarCyclicFan h).IsRegular := by
  rw [isSmoothPlanarFanRays_iff, isRegular_planarCyclicFan_iff h, and_iff_right h]

/-- The fan associated to a smooth planar fan ray system is regular. -/
theorem IsSmoothPlanarFanRays.isRegular_planarCyclicFan {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) : (planarCyclicFan h.1).IsRegular :=
  (isSmoothPlanarFanRays_iff_isRegular h.1).1 h

/-- Unimodular basis expansion: if `finTwoDet u v = 1`, then
`w = finTwoDet w v • u + finTwoDet u w • v`. -/
theorem finTwoDet_basis_eq {u v w : Fin 2 → ℤ} (huv : finTwoDet u v = 1) :
    w = finTwoDet w v • u + finTwoDet u w • v := by
  have h := finTwoDet_smul_eq u v w
  rwa [huv, one_smul] at h

/-- Uniqueness of coordinates in a unimodular basis `finTwoDet u v = 1`. -/
theorem finTwoDet_basis_unique {u v w : Fin 2 → ℤ} (huv : finTwoDet u v = 1) {b d : ℤ}
    (h : w = b • u + d • v) : b = finTwoDet w v ∧ d = finTwoDet u w := by
  subst h
  constructor
  · rw [finTwoDet_add_left, finTwoDet_smul_left, finTwoDet_smul_left, finTwoDet_self, mul_zero,
      add_zero, huv, mul_one]
  · rw [finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right, finTwoDet_self, mul_zero,
      zero_add, huv, mul_one]

/-- Every lattice vector `w : Fin 2 → ℤ` expands uniquely in an adjacent cone basis
`(r i₀, r (cyclicNext i₀))` of a smooth planar fan. -/
theorem IsSmoothPlanarFanRays.eq_cone_coords {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) (w : Fin 2 → ℤ) :
    w = finTwoDet w (r (cyclicNext i₀)) • r i₀ + finTwoDet (r i₀) w • r (cyclicNext i₀) :=
  finTwoDet_basis_eq (h.det_eq_one i₀)

/-- Any ray of a smooth planar fan outside an adjacent cone `(r i₀, r (cyclicNext i₀))` has at
least one strictly negative coordinate in that basis. -/
theorem IsSmoothPlanarFanRays.neg_coord_of_ne {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) {i₀ k : Fin c} (hk0 : k ≠ i₀) (hk1 : k ≠ cyclicNext i₀) :
    finTwoDet (r k) (r (cyclicNext i₀)) < 0 ∨ finTwoDet (r i₀) (r k) < 0 := by
  by_contra hnot
  push Not at hnot
  have hdetR : 0 < finTwoDet (intCastVec (r i₀)) (intCastVec (r (cyclicNext i₀))) := by
    rw [finTwoDet_intCastVec, h.det_eq_one i₀]; norm_num
  refine h.1.notMem_cone_of_ne hk0 hk1 ?_
  rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR,
    finTwoDet_intCastVec, finTwoDet_intCastVec]
  exact ⟨Int.cast_nonneg hnot.2, Int.cast_nonneg hnot.1⟩

/-- The torus-invariant divisor self-intersection number `D_i² = -det(r (cyclicPrev i),
r (cyclicNext i))` of the `i`-th ray in a planar fan ray system. -/
def divisorSelfInt {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) : ℤ :=
  -finTwoDet (r (cyclicPrev i)) (r (cyclicNext i))

theorem divisorSelfInt_def {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) :
    divisorSelfInt r i = -finTwoDet (r (cyclicPrev i)) (r (cyclicNext i)) :=
  rfl

@[grind =] theorem divisorSelfInt_apply {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) :
    divisorSelfInt r i = -finTwoDet (r (cyclicPrev i)) (r (cyclicNext i)) :=
  rfl

/-- Fundamental smooth planar toric relation:
`r (cyclicPrev i) + r (cyclicNext i) = (-divisorSelfInt r i) • r i`. -/
theorem IsSmoothPlanarFanRays.prev_add_next_eq_neg_selfInt_smul {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i : Fin c) :
    r (cyclicPrev i) + r (cyclicNext i) = (-divisorSelfInt r i) • r i := by
  have hprev : finTwoDet (r (cyclicPrev i)) (r i) = 1 := by
    have h1 := h.det_eq_one (cyclicPrev i)
    rwa [cyclicNext_cyclicPrev] at h1
  have hnext : finTwoDet (r (cyclicNext i)) (r i) = -1 := by
    rw [finTwoDet_swap, h.det_eq_one i]
  have hexp := finTwoDet_basis_eq hprev (w := r (cyclicNext i))
  rw [hnext, show finTwoDet (r (cyclicPrev i)) (r (cyclicNext i)) = -divisorSelfInt r i by
    rw [divisorSelfInt_apply, neg_neg]] at hexp
  ext j
  have hj := congrFun hexp j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Equivalent zero-sum form of the smooth planar toric divisor relation:
`r (cyclicPrev i) + divisorSelfInt r i • r i + r (cyclicNext i) = 0`. -/
theorem IsSmoothPlanarFanRays.prev_add_selfInt_smul_add_next {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i : Fin c) :
    r (cyclicPrev i) + divisorSelfInt r i • r i + r (cyclicNext i) = 0 := by
  have hrel := h.prev_add_next_eq_neg_selfInt_smul i
  ext j
  have hj := congrFun hrel j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Uniqueness of the self-intersection coefficient in `r (cyclicPrev i) + a • r i +
r (cyclicNext i) = 0`. -/
theorem IsSmoothPlanarFanRays.divisorSelfInt_eq_of_relation {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i : Fin c) (a : ℤ)
    (ha : r (cyclicPrev i) + a • r i + r (cyclicNext i) = 0) :
    divisorSelfInt r i = a := by
  have hdiff := congrArg (fun z ↦ finTwoDet z (r (cyclicNext i))) ha
  rw [finTwoDet_zero_left, finTwoDet_add_left, finTwoDet_add_left, finTwoDet_smul_left,
    finTwoDet_self, add_zero, h.det_eq_one i, mul_one] at hdiff
  rw [divisorSelfInt_apply]
  linarith

/-- A smooth complete planar fan ray system is *semi-Fano* (nef anticanonical divisor) if every
torus-invariant prime divisor has self-intersection at least `-2`. -/
def IsSemiFanoPlanarFanRays {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) : Prop :=
  IsSmoothPlanarFanRays r ∧ ∀ i : Fin c, -2 ≤ divisorSelfInt r i

@[simp, grind =] theorem isSemiFanoPlanarFanRays_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} :
    IsSemiFanoPlanarFanRays r ↔
      IsSmoothPlanarFanRays r ∧ ∀ i : Fin c, -2 ≤ divisorSelfInt r i :=
  Iff.rfl

/-- Underlying smooth planar fan ray system of a semi-Fano planar fan ray system. -/
theorem IsSemiFanoPlanarFanRays.isSmoothPlanarFanRays {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSemiFanoPlanarFanRays r) : IsSmoothPlanarFanRays r :=
  h.1

/-- Underlying cyclic planar fan ray system of a semi-Fano planar fan ray system. -/
theorem IsSemiFanoPlanarFanRays.isCyclicPlanarFanRays {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSemiFanoPlanarFanRays r) : IsCyclicPlanarFanRays r :=
  h.1.1

/-- Every divisor of a semi-Fano planar fan ray system has self-intersection at least `-2`. -/
theorem IsSemiFanoPlanarFanRays.neg_two_le_divisorSelfInt {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSemiFanoPlanarFanRays r) (i : Fin c) : -2 ≤ divisorSelfInt r i :=
  h.2 i

end SmoothAndSemiFano

/-! ### 2. Star Subdivision of a Smooth Complete Planar Fan -/

section StarSubdivision

/-- Star subdivision of a planar ray system `r : Fin c → (Fin 2 → ℤ)` at the adjacent cone
`(r i₀, r (cyclicNext i₀))`, inserting the ray `r i₀ + r (cyclicNext i₀)` at index `i₀.succ`. -/
def starSubdividePlanarRays {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i₀ : Fin c) :
    Fin (c + 1) → (Fin 2 → ℤ) :=
  Fin.insertNth i₀.succ (r i₀ + r (cyclicNext i₀)) r

theorem starSubdividePlanarRays_def {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i₀ : Fin c) :
    starSubdividePlanarRays r i₀ = Fin.insertNth i₀.succ (r i₀ + r (cyclicNext i₀)) r :=
  rfl

@[simp, grind =] theorem starSubdividePlanarRays_insert {c : ℕ} (r : Fin c → (Fin 2 → ℤ))
    (i₀ : Fin c) :
    starSubdividePlanarRays r i₀ i₀.succ = r i₀ + r (cyclicNext i₀) :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin 2 → ℤ) i₀.succ (r i₀ + r (cyclicNext i₀)) r

@[simp, grind =] theorem starSubdividePlanarRays_succAbove {c : ℕ} (r : Fin c → (Fin 2 → ℤ))
    (i₀ j : Fin c) :
    starSubdividePlanarRays r i₀ (i₀.succ.succAbove j) = r j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin 2 → ℤ) i₀.succ (r i₀ + r (cyclicNext i₀)) r j

/-- The ray vectors of `starSubdividePlanarRays r i₀` are precisely `r i₀ + r (cyclicNext i₀)`
together with the original rays of `r`. -/
theorem mem_range_starSubdividePlanarRays_iff {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i₀ : Fin c)
    (w : Fin 2 → ℤ) :
    (∃ k : Fin (c + 1), starSubdividePlanarRays r i₀ k = w) ↔
      w = r i₀ + r (cyclicNext i₀) ∨ ∃ j : Fin c, r j = w := by
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.succAboveCases i₀.succ ?_ ?_ k
    · exact Or.inl (starSubdividePlanarRays_insert r i₀)
    · intro j; exact Or.inr ⟨j, (starSubdividePlanarRays_succAbove r i₀ j).symm⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨i₀.succ, starSubdividePlanarRays_insert r i₀⟩
    · exact ⟨i₀.succ.succAbove j, starSubdividePlanarRays_succAbove r i₀ j⟩

private lemma succAbove_val_of_le {c : ℕ} {i₀ j : Fin c} (h : j.val ≤ i₀.val) :
    (i₀.succ.succAbove j).val = j.val := by
  rw [Fin.succAbove_of_castSucc_lt i₀.succ j (by simp [Fin.lt_def]; omega), Fin.val_castSucc]

private lemma succAbove_val_of_gt {c : ℕ} {i₀ j : Fin c} (h : i₀.val < j.val) :
    (i₀.succ.succAbove j).val = j.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc i₀.succ j (by simp [Fin.le_def]; omega), Fin.val_succ]

private lemma cyclicNext_succAbove_self {c : ℕ} (i₀ : Fin c) :
    cyclicNext (i₀.succ.succAbove i₀) = i₀.succ := by
  ext
  rw [cyclicNext_val, succAbove_val_of_le le_rfl, Fin.val_succ,
    Nat.mod_eq_of_lt (by omega : i₀.val + 1 < c + 1)]

private lemma cyclicNext_insert_eq {c : ℕ} (i₀ : Fin c) :
    cyclicNext i₀.succ = i₀.succ.succAbove (cyclicNext i₀) := by
  ext
  rw [cyclicNext_val, Fin.val_succ]
  by_cases hlt : i₀.val + 1 < c
  · have hval : (cyclicNext i₀).val = i₀.val + 1 := by rw [cyclicNext_val, Nat.mod_eq_of_lt hlt]
    rw [succAbove_val_of_gt (by omega), hval, Nat.mod_eq_of_lt (by omega : i₀.val + 1 + 1 < c + 1)]
  · have heq : i₀.val + 1 = c := by omega
    have hval : (cyclicNext i₀).val = 0 := by rw [cyclicNext_val, heq, Nat.mod_self]
    rw [succAbove_val_of_le (by omega), hval, heq, Nat.mod_self]

private lemma cyclicNext_succAbove_of_ne {c : ℕ} {i₀ j : Fin c} (hj : j ≠ i₀) :
    cyclicNext (i₀.succ.succAbove j) = i₀.succ.succAbove (cyclicNext j) := by
  have hjne : j.val ≠ i₀.val := fun h ↦ hj (Fin.ext h)
  ext
  rw [cyclicNext_val]
  rcases lt_or_gt_of_ne hjne with hlt | hgt
  · have hval : (cyclicNext j).val = j.val + 1 := by
      rw [cyclicNext_val, Nat.mod_eq_of_lt (by omega : j.val + 1 < c)]
    rw [succAbove_val_of_le hlt.le, succAbove_val_of_le (by omega), hval,
      Nat.mod_eq_of_lt (by omega : j.val + 1 < c + 1)]
  · by_cases htop : j.val + 1 < c
    · have hval : (cyclicNext j).val = j.val + 1 := by rw [cyclicNext_val, Nat.mod_eq_of_lt htop]
      rw [succAbove_val_of_gt hgt, succAbove_val_of_gt (by omega), hval,
        Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < c + 1)]
    · have heq : j.val + 1 = c := by omega
      have hval : (cyclicNext j).val = 0 := by rw [cyclicNext_val, heq, Nat.mod_self]
      rw [succAbove_val_of_gt hgt, succAbove_val_of_le (by omega), hval, heq, Nat.mod_self]

private lemma cyclicPrev_insert_eq {c : ℕ} (i₀ : Fin c) :
    cyclicPrev i₀.succ = i₀.succ.succAbove i₀ := by
  conv_lhs => rw [← cyclicNext_succAbove_self i₀]
  rw [cyclicPrev_cyclicNext]

private lemma cyclicPrev_succAbove_next {c : ℕ} (i₀ : Fin c) :
    cyclicPrev (i₀.succ.succAbove (cyclicNext i₀)) = i₀.succ := by
  rw [← cyclicNext_insert_eq i₀, cyclicPrev_cyclicNext]

private lemma cyclicPrev_succAbove_of_ne {c : ℕ} {i₀ j : Fin c} (hj : j ≠ cyclicNext i₀) :
    cyclicPrev (i₀.succ.succAbove j) = i₀.succ.succAbove (cyclicPrev j) := by
  have hp : cyclicPrev j ≠ i₀ := fun h ↦ hj (by rw [← h, cyclicNext_cyclicPrev])
  have hnext := cyclicNext_succAbove_of_ne hp
  rw [cyclicNext_cyclicPrev] at hnext
  rw [← hnext, cyclicPrev_cyclicNext]

private lemma isPrimitive_add_of_finTwoDet_eq_one {u v : Fin 2 → ℤ} (huv : finTwoDet u v = 1) :
    IsPrimitive (u + v) := by
  rw [isPrimitive_def]
  refine ⟨(finTwoDetLeftHom u).toIntLinearMap, ?_⟩
  change finTwoDet u (u + v) = 1
  rw [finTwoDet_add_right, finTwoDet_self, zero_add, huv]

private lemma planarCyclicMaxCone_starSubdivide_left {c : ℕ} (r : Fin c → (Fin 2 → ℤ))
    (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove i₀) =
      planarTwoRayCone (intCastVec (r i₀)) (intCastVec (r i₀ + r (cyclicNext i₀))) := by
  rw [planarCyclicMaxCone_def, cyclicNext_succAbove_self,
    starSubdividePlanarRays_succAbove, starSubdividePlanarRays_insert]

private lemma planarCyclicMaxCone_starSubdivide_right {c : ℕ} (r : Fin c → (Fin 2 → ℤ))
    (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) i₀.succ =
      planarTwoRayCone (intCastVec (r i₀ + r (cyclicNext i₀)))
        (intCastVec (r (cyclicNext i₀))) := by
  rw [planarCyclicMaxCone_def, cyclicNext_insert_eq,
    starSubdividePlanarRays_insert, starSubdividePlanarRays_succAbove]

private lemma planarCyclicMaxCone_starSubdivide_of_ne {c : ℕ} (r : Fin c → (Fin 2 → ℤ))
    {i₀ j : Fin c} (hj : j ≠ i₀) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove j) =
      planarCyclicMaxCone r j := by
  rw [planarCyclicMaxCone_def, planarCyclicMaxCone_def, cyclicNext_succAbove_of_ne hj,
    starSubdividePlanarRays_succAbove, starSubdividePlanarRays_succAbove]

private lemma starSubdivide_left_cone_le {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove i₀) ≤
      planarCyclicMaxCone r i₀ := by
  rw [planarCyclicMaxCone_starSubdivide_left, planarCyclicMaxCone_def, planarTwoRayCone_le_iff,
    map_add]
  exact ⟨fst_mem_planarTwoRayCone _ _,
    Submodule.add_mem _ (fst_mem_planarTwoRayCone _ _) (snd_mem_planarTwoRayCone _ _)⟩

private lemma starSubdivide_right_cone_le {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) i₀.succ ≤ planarCyclicMaxCone r i₀ := by
  rw [planarCyclicMaxCone_starSubdivide_right, planarCyclicMaxCone_def, planarTwoRayCone_le_iff,
    map_add]
  exact ⟨Submodule.add_mem _ (fst_mem_planarTwoRayCone _ _) (snd_mem_planarTwoRayCone _ _),
    snd_mem_planarTwoRayCone _ _⟩

private lemma starSubdivide_left_inf_next_eq_bot {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove i₀) ⊓
      planarCyclicMaxCone r (cyclicNext i₀) = ⊥ := by
  have hd0 : 0 < finTwoDet (intCastVec (r i₀)) (intCastVec (r (cyclicNext i₀))) := by
    rw [finTwoDet_intCastVec, h.det_eq_one i₀]; norm_num
  have hd1 : 0 < finTwoDet (intCastVec (r (cyclicNext i₀)))
      (intCastVec (r (cyclicNext (cyclicNext i₀)))) := by
    rw [finTwoDet_intCastVec, h.det_eq_one (cyclicNext i₀)]; norm_num
  have hdsub : 0 < finTwoDet (intCastVec (r i₀)) (intCastVec (r i₀ + r (cyclicNext i₀))) := by
    rw [map_add, finTwoDet_add_right, finTwoDet_self, zero_add]; exact hd0
  apply le_antisymm _ bot_le
  intro x ⟨hx1, hx2⟩
  have hray : x ∈ PointedCone.hull ℝ {intCastVec (r (cyclicNext i₀))} := by
    rw [← planarTwoRayCone_inf_eq_ray hd0 hd1]
    exact ⟨starSubdivide_left_cone_le r i₀ hx1, hx2⟩
  obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.mp hray
  rw [SetLike.mem_coe, planarCyclicMaxCone_starSubdivide_left,
    mem_planarTwoRayCone_iff_det hdsub] at hx1
  have hge := hx1.2
  rw [map_add, finTwoDet_smul_left, finTwoDet_add_right, finTwoDet_self, add_zero,
    finTwoDet_swap (intCastVec (r i₀)) (intCastVec (r (cyclicNext i₀))), finTwoDet_intCastVec,
    h.det_eq_one i₀] at hge
  have ht0 : t = 0 := by norm_num at hge; linarith
  rw [Submodule.mem_bot, ht0, zero_smul]

private lemma starSubdivide_right_inf_prev_eq_bot {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    planarCyclicMaxCone (starSubdividePlanarRays r i₀) i₀.succ ⊓
      planarCyclicMaxCone r (cyclicPrev i₀) = ⊥ := by
  have hdp : 0 < finTwoDet (intCastVec (r (cyclicPrev i₀))) (intCastVec (r i₀)) := by
    have h1 := h.det_eq_one (cyclicPrev i₀)
    rw [cyclicNext_cyclicPrev] at h1
    rw [finTwoDet_intCastVec, h1]; norm_num
  have hd0 : 0 < finTwoDet (intCastVec (r i₀)) (intCastVec (r (cyclicNext i₀))) := by
    rw [finTwoDet_intCastVec, h.det_eq_one i₀]; norm_num
  have hdsub : 0 < finTwoDet (intCastVec (r i₀ + r (cyclicNext i₀)))
      (intCastVec (r (cyclicNext i₀))) := by
    rw [map_add, finTwoDet_add_left, finTwoDet_self, add_zero]; exact hd0
  apply le_antisymm _ bot_le
  intro x ⟨hx1, hx2⟩
  have hray : x ∈ PointedCone.hull ℝ {intCastVec (r i₀)} := by
    rw [← planarTwoRayCone_inf_eq_ray hdp hd0]
    exact ⟨by simpa only [planarCyclicMaxCone_def, cyclicNext_cyclicPrev] using hx2,
      starSubdivide_right_cone_le r i₀ hx1⟩
  obtain ⟨t, ht, rfl⟩ := PointedCone.mem_hull_singleton.mp hray
  rw [SetLike.mem_coe, planarCyclicMaxCone_starSubdivide_right,
    mem_planarTwoRayCone_iff_det hdsub] at hx1
  have hge := hx1.1
  rw [map_add, finTwoDet_smul_right, finTwoDet_add_left, finTwoDet_self, zero_add,
    finTwoDet_swap (intCastVec (r i₀)) (intCastVec (r (cyclicNext i₀))), finTwoDet_intCastVec,
    h.det_eq_one i₀] at hge
  have ht0 : t = 0 := by norm_num at hge; linarith
  rw [Submodule.mem_bot, ht0, zero_smul]

/-- **Star subdivision preserves smoothness**: inserting `r i₀ + r (cyclicNext i₀)` between
adjacent rays of a smooth complete planar fan yields a smooth complete planar fan. -/
theorem IsSmoothPlanarFanRays.starSubdivide {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    IsSmoothPlanarFanRays (starSubdividePlanarRays r i₀) := by
  have hdet_one : ∀ k : Fin (c + 1),
      finTwoDet (starSubdividePlanarRays r i₀ k)
        (starSubdividePlanarRays r i₀ (cyclicNext k)) = 1 := fun k ↦ by
    refine Fin.succAboveCases i₀.succ ?_ ?_ k
    · rw [cyclicNext_insert_eq, starSubdividePlanarRays_insert, starSubdividePlanarRays_succAbove,
        finTwoDet_add_left, finTwoDet_self, add_zero, h.det_eq_one i₀]
    · intro j
      by_cases hj : j = i₀
      · subst j
        rw [cyclicNext_succAbove_self, starSubdividePlanarRays_succAbove,
          starSubdividePlanarRays_insert, finTwoDet_add_right, finTwoDet_self, zero_add,
          h.det_eq_one i₀]
      · rw [cyclicNext_succAbove_of_ne hj, starSubdividePlanarRays_succAbove,
          starSubdividePlanarRays_succAbove, h.det_eq_one j]
  refine ⟨isCyclicPlanarFanRays_of_nonadjacent_disjoint (by have := h.1.1; omega) ?_ ?_ ?_ ?_,
    hdet_one⟩
  · intro k
    refine Fin.succAboveCases i₀.succ ?_ ?_ k
    · rw [starSubdividePlanarRays_insert]
      exact isPrimitive_add_of_finTwoDet_eq_one (h.det_eq_one i₀)
    · intro j; rw [starSubdividePlanarRays_succAbove]; exact h.1.isPrimitive j
  · intro k; rw [hdet_one k]; norm_num
  · intro x
    obtain ⟨j, hj⟩ := h.1.2.2.2.2.1 x
    by_cases hji : j = i₀
    · subst j
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hj
      obtain ⟨s, t, hs, ht, rfl⟩ := hj
      by_cases hts : t ≤ s
      · refine ⟨i₀.succ.succAbove i₀, ?_⟩
        rw [planarCyclicMaxCone_starSubdivide_left, mem_planarTwoRayCone_iff_exists, map_add]
        exact ⟨s - t, t, sub_nonneg.2 hts, ht, by module⟩
      · refine ⟨i₀.succ, ?_⟩
        rw [planarCyclicMaxCone_starSubdivide_right, mem_planarTwoRayCone_iff_exists, map_add]
        exact ⟨s, t - s, hs, sub_nonneg.2 (le_of_not_ge hts), by module⟩
    · exact ⟨i₀.succ.succAbove j, by rw [planarCyclicMaxCone_starSubdivide_of_ne r hji]; exact hj⟩
  · intro k₁ k₂
    have hdisj_left (j : Fin c) (hj0 : j ≠ i₀) (hjprev : j ≠ cyclicPrev i₀) :
        planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove i₀) ⊓
          planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove j) = ⊥ := by
      rw [planarCyclicMaxCone_starSubdivide_of_ne r hj0]
      by_cases hjn : j = cyclicNext i₀
      · subst j; exact starSubdivide_left_inf_next_eq_bot h i₀
      · have hiprev : i₀ ≠ cyclicNext j := fun heq ↦
          hjprev (by rw [← cyclicPrev_cyclicNext j, ← heq])
        exact le_antisymm ((inf_le_inf_right _ (starSubdivide_left_cone_le r i₀)).trans
          (h.1.nonadjacent_inf_eq_bot hj0 hjn hiprev).le) bot_le
    have hdisj_right (j : Fin c) (hj0 : j ≠ i₀) (hjnext : j ≠ cyclicNext i₀) :
        planarCyclicMaxCone (starSubdividePlanarRays r i₀) i₀.succ ⊓
          planarCyclicMaxCone (starSubdividePlanarRays r i₀) (i₀.succ.succAbove j) = ⊥ := by
      rw [planarCyclicMaxCone_starSubdivide_of_ne r hj0]
      by_cases hjp : j = cyclicPrev i₀
      · subst j; exact starSubdivide_right_inf_prev_eq_bot h i₀
      · have hiprev : i₀ ≠ cyclicNext j := fun heq ↦
          hjp (by rw [← cyclicPrev_cyclicNext j, ← heq])
        exact le_antisymm ((inf_le_inf_right _ (starSubdivide_right_cone_le r i₀)).trans
          (h.1.nonadjacent_inf_eq_bot hj0 hjnext hiprev).le) bot_le
    have hprev_ne : cyclicPrev i₀ ≠ i₀ := fun hc ↦
      cyclicNext_ne_self (by have := h.1.1; omega) (cyclicPrev i₀)
        (by rw [cyclicNext_cyclicPrev, hc])
    revert k₂
    refine Fin.succAboveCases i₀.succ (fun k₂ ↦ ?_) (fun j₁ k₂ ↦ ?_) k₁
    · refine Fin.succAboveCases i₀.succ ?_ ?_ k₂
      · intro h21 _ _; exact (h21 rfl).elim
      · intro j _ h2n h1n
        exact hdisj_right j (fun heq ↦ h1n (by rw [heq, cyclicNext_succAbove_self]))
          (fun heq ↦ h2n (by rw [heq, cyclicNext_insert_eq]))
    · refine Fin.succAboveCases i₀.succ ?_ ?_ k₂
      · intro _ h2n h1n
        rw [inf_comm]
        exact hdisj_right j₁ (fun heq ↦ h2n (by rw [heq, cyclicNext_succAbove_self]))
          (fun heq ↦ h1n (by rw [heq, cyclicNext_insert_eq]))
      · intro j₂ h21 h2n h1n
        have hj21 : j₂ ≠ j₁ := fun heq ↦ h21 (by rw [heq])
        by_cases h1 : j₁ = i₀
        · subst j₁
          have hjp : j₂ ≠ cyclicPrev i₀ := fun heq ↦ h1n (by
            rw [heq, cyclicNext_succAbove_of_ne hprev_ne, cyclicNext_cyclicPrev])
          exact hdisj_left j₂ hj21 hjp
        · by_cases h2 : j₂ = i₀
          · subst j₂
            rw [inf_comm]
            have hjp : j₁ ≠ cyclicPrev i₀ := fun heq ↦ h2n (by
              rw [heq, cyclicNext_succAbove_of_ne hprev_ne, cyclicNext_cyclicPrev])
            exact hdisj_left j₁ (Ne.symm hj21) hjp
          · rw [planarCyclicMaxCone_starSubdivide_of_ne r h1,
              planarCyclicMaxCone_starSubdivide_of_ne r h2]
            refine h.1.nonadjacent_inf_eq_bot hj21 ?_ ?_
            · intro heq; exact h2n (by rw [cyclicNext_succAbove_of_ne h1, heq])
            · intro heq; exact h1n (by rw [cyclicNext_succAbove_of_ne h2, heq])

/-- Star subdivision induces a genuine `Fan.IsSubdivision` of `planarCyclicFan`. -/
theorem IsSmoothPlanarFanRays.isSubdivision_starSubdivide {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    (planarCyclicFan (h.starSubdivide i₀).1).IsSubdivision (planarCyclicFan h.1) :=
  planarCyclicFan.isSubdivision_of_subset (h.starSubdivide i₀).1 h.1 fun j ↦
    ⟨i₀.succ.succAbove j, starSubdividePlanarRays_succAbove r i₀ j⟩

/-- The exceptional divisor inserted by star subdivision has self-intersection `-1`. -/
theorem IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_insert {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    divisorSelfInt (starSubdividePlanarRays r i₀) i₀.succ = -1 := by
  rw [divisorSelfInt_apply, cyclicPrev_insert_eq, cyclicNext_insert_eq,
    starSubdividePlanarRays_succAbove, starSubdividePlanarRays_succAbove, h.det_eq_one i₀]

/-- Star subdivision decreases the self-intersection of the left boundary divisor `r i₀` by `1`. -/
theorem IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_left {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    divisorSelfInt (starSubdividePlanarRays r i₀) (i₀.succ.succAbove i₀) =
      divisorSelfInt r i₀ - 1 := by
  have hne : i₀ ≠ cyclicNext i₀ := (cyclicNext_ne_self (by have := h.1.1; omega) i₀).symm
  have hprev : finTwoDet (r (cyclicPrev i₀)) (r i₀) = 1 := by
    have h1 := h.det_eq_one (cyclicPrev i₀)
    rwa [cyclicNext_cyclicPrev] at h1
  rw [divisorSelfInt_apply, cyclicPrev_succAbove_of_ne hne, cyclicNext_succAbove_self,
    starSubdividePlanarRays_succAbove, starSubdividePlanarRays_insert, finTwoDet_add_right,
    hprev, divisorSelfInt_apply]
  ring

/-- Star subdivision decreases the self-intersection of the right boundary divisor
`r (cyclicNext i₀)` by `1`. -/
theorem IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_right {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    divisorSelfInt (starSubdividePlanarRays r i₀) (i₀.succ.succAbove (cyclicNext i₀)) =
      divisorSelfInt r (cyclicNext i₀) - 1 := by
  have hne : cyclicNext i₀ ≠ i₀ := cyclicNext_ne_self (by have := h.1.1; omega) i₀
  rw [divisorSelfInt_apply, cyclicPrev_succAbove_next, cyclicNext_succAbove_of_ne hne,
    starSubdividePlanarRays_insert, starSubdividePlanarRays_succAbove, finTwoDet_add_left,
    h.det_eq_one (cyclicNext i₀), divisorSelfInt_apply, cyclicPrev_cyclicNext]
  ring

/-- Star subdivision leaves the self-intersection of every non-boundary divisor unchanged. -/
theorem IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (i₀ : Fin c) {j : Fin c} (hj0 : j ≠ i₀)
    (hj1 : j ≠ cyclicNext i₀) :
    divisorSelfInt (starSubdividePlanarRays r i₀) (i₀.succ.succAbove j) =
      divisorSelfInt r j := by
  rw [divisorSelfInt_apply, cyclicPrev_succAbove_of_ne hj1, cyclicNext_succAbove_of_ne hj0,
    starSubdividePlanarRays_succAbove, starSubdividePlanarRays_succAbove, divisorSelfInt_apply]

/-- Exact characterization of when a star subdivision of a smooth planar fan is semi-Fano:
`r` itself is semi-Fano and both boundary divisors `i₀` and `cyclicNext i₀` have
self-intersection at least `-1`. -/
theorem isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀) ↔
      IsSemiFanoPlanarFanRays r ∧ -1 ≤ divisorSelfInt r i₀ ∧
        -1 ≤ divisorSelfInt r (cyclicNext i₀) := by
  constructor
  · intro hsf
    have h0 := hsf.neg_two_le_divisorSelfInt (i₀.succ.succAbove i₀)
    rw [h.divisorSelfInt_starSubdivide_left i₀] at h0
    have h1 := hsf.neg_two_le_divisorSelfInt (i₀.succ.succAbove (cyclicNext i₀))
    rw [h.divisorSelfInt_starSubdivide_right i₀] at h1
    refine ⟨⟨h, fun j ↦ ?_⟩, by omega, by omega⟩
    by_cases hj0 : j = i₀
    · rw [hj0] at *; omega
    · by_cases hj1 : j = cyclicNext i₀
      · rw [hj1] at *; omega
      · have hj := hsf.neg_two_le_divisorSelfInt (i₀.succ.succAbove j)
        rwa [IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne i₀ hj0 hj1] at hj
  · rintro ⟨hsf, h0, h1⟩
    refine ⟨h.starSubdivide i₀, fun k ↦ ?_⟩
    refine Fin.succAboveCases i₀.succ ?_ ?_ k
    · rw [h.divisorSelfInt_starSubdivide_insert i₀]; omega
    · intro j
      by_cases hj0 : j = i₀
      · rw [hj0, h.divisorSelfInt_starSubdivide_left i₀]; omega
      · by_cases hj1 : j = cyclicNext i₀
        · rw [hj1, h.divisorSelfInt_starSubdivide_right i₀]; omega
        · rw [IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne i₀ hj0 hj1]
          exact hsf.neg_two_le_divisorSelfInt j

end StarSubdivision

/-! ### 3. Semi-Fano Cone-Coordinate Bounds and `(-2)`-Chains -/

section SemiFanoFanSums

private lemma cyclicNext_iterate_val {c : ℕ} (i₀ : Fin c) (m : ℕ) :
    (cyclicNext^[m] i₀).val = (i₀.val + m) % c := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt i₀.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', cyclicNext_val, ih, Nat.mod_add_mod, add_assoc]

private lemma exists_cyclicNext_iterate {c : ℕ} (i₀ k : Fin c) :
    ∃ m : ℕ, m < c ∧ cyclicNext^[m] i₀ = k := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact i₀.elim0)
  refine ⟨(k.val + c - i₀.val) % c, Nat.mod_lt _ hc, ?_⟩
  ext
  rw [cyclicNext_iterate_val, Nat.add_mod_mod,
    show i₀.val + (k.val + c - i₀.val) =
        k.val + c by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma cyclicNext_iterate_ne_zero_of_lt {c : ℕ} (i₀ : Fin c) {m : ℕ}
    (hm1 : 1 ≤ m) (hmc : m < c) : cyclicNext^[m] i₀ ≠ i₀ := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [cyclicNext_iterate_val] at hval
  by_cases hlt : i₀.val + m < c
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · rw [show i₀.val + m = (i₀.val + m - c) + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i₀.val + m - c < c)] at hval
    omega

/-- **General `(-2)`-chain ray formula**: in any smooth planar fan, if the divisors at
`cyclicNext^[1] i₀, ..., cyclicNext^[m - 1] i₀` all have self-intersection `-2`, then
`r (cyclicNext^[m] i₀) = (1 - m) • r i₀ + m • r (cyclicNext i₀)`. -/
theorem IsSmoothPlanarFanRays.negTwoChain_ray_eq {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    ∀ m : ℕ, (∀ j : ℕ, 1 ≤ j → j < m → divisorSelfInt r (cyclicNext^[j] i₀) = -2) →
      r (cyclicNext^[m] i₀) = (1 - (m : ℤ)) • r i₀ + (m : ℤ) • r (cyclicNext i₀)
  | 0, _ => by simp
  | 1, _ => by simp
  | m + 2, hchain => by
    have ihm := h.negTwoChain_ray_eq i₀ m fun j hj1 hjm ↦ hchain j hj1 (by omega)
    have ihm1 := h.negTwoChain_ray_eq i₀ (m + 1) fun j hj1 hjm ↦ hchain j hj1 (by omega)
    have hrel := h.prev_add_selfInt_smul_add_next (cyclicNext^[m + 1] i₀)
    have hprev : cyclicPrev (cyclicNext^[m + 1] i₀) = cyclicNext^[m] i₀ := by
      rw [Function.iterate_succ_apply', cyclicPrev_cyclicNext]
    have hnext : cyclicNext (cyclicNext^[m + 1] i₀) = cyclicNext^[m + 2] i₀ := by
      rw [← Function.iterate_succ_apply' cyclicNext]
    rw [hprev, hnext, hchain (m + 1) (by omega) (by omega), ihm, ihm1] at hrel
    ext k
    have hk := congrFun hrel k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] at hk ⊢
    linarith

/-- **Blowup `(-2)`-chain ray formula**: in a smooth planar fan `r`, if `cyclicNext i₀` has
self-intersection `-1` (so `-2` after blowing up `i₀`) and `cyclicNext^[2] i₀, ...,
cyclicNext^[m - 1] i₀` have self-intersection `-2`, then for `1 ≤ m`,
`r (cyclicNext^[m] i₀) = (1 - m) • r i₀ + r (cyclicNext i₀)`. -/
theorem IsSmoothPlanarFanRays.blowup_negTwoChain_ray_eq {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) (i₀ : Fin c) :
    ∀ m : ℕ, 1 ≤ m →
      (1 < m → divisorSelfInt r (cyclicNext i₀) = -1) →
      (∀ j : ℕ, 2 ≤ j → j < m → divisorSelfInt r (cyclicNext^[j] i₀) = -2) →
      r (cyclicNext^[m] i₀) = (1 - (m : ℤ)) • r i₀ + r (cyclicNext i₀)
  | 0, hm, _, _ => by omega
  | 1, _, _, _ => by simp
  | 2, _, h1, _ => by
    have hrel := h.prev_add_selfInt_smul_add_next (cyclicNext i₀)
    rw [cyclicPrev_cyclicNext, h1 (by omega)] at hrel
    change r i₀ + (-1 : ℤ) • r (cyclicNext i₀) + r (cyclicNext^[2] i₀) = 0 at hrel
    ext k
    have hk := congrFun hrel k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Nat.cast_ofNat] at hk ⊢
    linarith
  | m + 3, _, h1, hchain => by
    have ihm1 := h.blowup_negTwoChain_ray_eq i₀ (m + 1) (by omega)
      (fun _ ↦ h1 (by omega)) (fun j hj2 hjm ↦ hchain j hj2 (by omega))
    have ihm2 := h.blowup_negTwoChain_ray_eq i₀ (m + 2) (by omega)
      (fun _ ↦ h1 (by omega)) (fun j hj2 hjm ↦ hchain j hj2 (by omega))
    have hrel := h.prev_add_selfInt_smul_add_next (cyclicNext^[m + 2] i₀)
    have hprev : cyclicPrev (cyclicNext^[m + 2] i₀) = cyclicNext^[m + 1] i₀ := by
      rw [Function.iterate_succ_apply', cyclicPrev_cyclicNext]
    have hnext : cyclicNext (cyclicNext^[m + 2] i₀) = cyclicNext^[m + 3] i₀ := by
      rw [← Function.iterate_succ_apply' cyclicNext]
    rw [hprev, hnext, hchain (m + 2) (by omega) (by omega), ihm1, ihm2] at hrel
    ext k
    have hk := congrFun hrel k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] at hk ⊢
    linarith

private lemma det_lt_zero_of_det_le_zero_step {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (i₀ : Fin c) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m + 1 < c)
    (hle : finTwoDet (r i₀) (r (cyclicNext^[m] i₀)) ≤ 0) :
    finTwoDet (r i₀) (r (cyclicNext^[m + 1] i₀)) < 0 := by
  by_contra hge
  push Not at hge
  have hne1 : i₀ ≠ cyclicNext^[m] i₀ := (cyclicNext_iterate_ne_zero_of_lt i₀ hm1 (by omega)).symm
  have hne2 : i₀ ≠ cyclicNext (cyclicNext^[m] i₀) := by
    rw [← Function.iterate_succ_apply' cyclicNext]
    exact (cyclicNext_iterate_ne_zero_of_lt i₀ (by omega) hm2).symm
  have hdetR : 0 < finTwoDet (intCastVec (r (cyclicNext^[m] i₀)))
      (intCastVec (r (cyclicNext (cyclicNext^[m] i₀)))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast h.det_pos (cyclicNext^[m] i₀)
  refine h.notMem_cone_of_ne hne1 hne2 ?_
  rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetR,
    finTwoDet_intCastVec, finTwoDet_intCastVec,
    finTwoDet_swap (r i₀) (r (cyclicNext^[m] i₀)),
    ← Function.iterate_succ_apply' cyclicNext]
  exact ⟨Int.cast_nonneg (by omega), Int.cast_nonneg hge⟩

private lemma det_pos_of_le_of_det_pos {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (i₀ : Fin c) {m : ℕ} (hmc : m < c)
    (hpos : 0 < finTwoDet (r i₀) (r (cyclicNext^[m] i₀))) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m → 0 < finTwoDet (r i₀) (r (cyclicNext^[j] i₀)) := by
  intro j hj1 hjm
  by_contra hle
  push Not at hle
  have hneg : ∀ d : ℕ, j + d < c → finTwoDet (r i₀) (r (cyclicNext^[j + d] i₀)) ≤ 0 := by
    intro d
    induction d with
    | zero => intro _; simpa using hle
    | succ d ih =>
      intro hd
      have hstep := det_lt_zero_of_det_le_zero_step h i₀ (m := j + d) (by omega) (by omega)
        (ih (by omega))
      simpa [add_assoc] using hstep.le
  have hbad := hneg (m - j) (by omega)
  rw [Nat.add_sub_of_le hjm] at hbad
  omega

/-- Inductive core of `semiFano_fan_sums`: for a semi-Fano star subdivision at `i₀`, every ray
`cyclicNext^[m] i₀` (`1 ≤ m < c`) with positive `w₂`-coordinate `finTwoDet (r i₀) (r _) > 0`
equals `(1 - m) • r i₀ + r (cyclicNext i₀)`. -/
theorem semiFano_pos_coord_ray_eq {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {m : ℕ} (hm1 : 1 ≤ m) (hmc : m < c)
    (hpos : 0 < finTwoDet (r i₀) (r (cyclicNext^[m] i₀))) :
    r (cyclicNext^[m] i₀) = (1 - (m : ℤ)) • r i₀ + r (cyclicNext i₀) := by
  obtain ⟨hsf, _, h1ge⟩ := (isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff h i₀).1 hblow
  have hall := det_pos_of_le_of_det_pos h.1 i₀ hmc hpos
  suffices hrec : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      r (cyclicNext^[k] i₀) = (1 - (k : ℤ)) • r i₀ + r (cyclicNext i₀) from
    hrec m hm1 le_rfl
  intro k
  refine Nat.strong_induction_on k fun k ih hk1 hkm ↦ ?_
  match k with
  | 0 => omega
  | 1 => simp
  | 2 =>
    have hpos2 : 0 < finTwoDet (r i₀) (r (cyclicNext^[2] i₀)) := hall 2 (by omega) hkm
    have hself1 : divisorSelfInt r (cyclicNext i₀) =
        -finTwoDet (r i₀) (r (cyclicNext^[2] i₀)) := by
      rw [divisorSelfInt_apply, cyclicPrev_cyclicNext, Function.iterate_succ_apply',
        Function.iterate_one]
    have hc2 : finTwoDet (r i₀) (r (cyclicNext^[2] i₀)) = 1 := by omega
    have hb2 : finTwoDet (r (cyclicNext^[2] i₀)) (r (cyclicNext i₀)) = -1 := by
      rw [finTwoDet_swap, Function.iterate_succ_apply', Function.iterate_one,
        h.det_eq_one (cyclicNext i₀)]
    have hexp := h.eq_cone_coords i₀ (r (cyclicNext^[2] i₀))
    rw [hb2, hc2] at hexp
    simpa using hexp
  | n + 3 =>
    have hn1 := ih (n + 1) (by omega) (by omega) (by omega)
    have hn2 := ih (n + 2) (by omega) (by omega) (by omega)
    have hstep_prev : r (cyclicNext^[n + 1] i₀) = r (cyclicNext^[n + 2] i₀) + r i₀ := by
      rw [hn1, hn2]; ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      ring
    have hself_eq : divisorSelfInt r (cyclicNext^[n + 2] i₀) =
        -1 - finTwoDet (r i₀) (r (cyclicNext^[n + 3] i₀)) := by
      have hprev : cyclicPrev (cyclicNext^[n + 2] i₀) = cyclicNext^[n + 1] i₀ := by
        rw [Function.iterate_succ_apply', cyclicPrev_cyclicNext]
      have hnext : cyclicNext (cyclicNext^[n + 2] i₀) = cyclicNext^[n + 3] i₀ := by
        rw [← Function.iterate_succ_apply' cyclicNext]
      rw [divisorSelfInt_apply, hprev, hnext, hstep_prev, finTwoDet_add_left,
        ← hnext, h.det_eq_one (cyclicNext^[n + 2] i₀), hnext]
      ring
    have hge2 := hsf.neg_two_le_divisorSelfInt (cyclicNext^[n + 2] i₀)
    have hpos3 := hall (n + 3) (by omega) hkm
    have hc3 : finTwoDet (r i₀) (r (cyclicNext^[n + 3] i₀)) = 1 := by omega
    have hdet_n2 : finTwoDet (r (cyclicNext^[n + 2] i₀)) (r (cyclicNext^[n + 3] i₀)) = 1 := by
      have h1 := h.det_eq_one (cyclicNext^[n + 2] i₀)
      rwa [← Function.iterate_succ_apply' cyclicNext] at h1
    have hexp := h.eq_cone_coords i₀ (r (cyclicNext^[n + 3] i₀))
    set b := finTwoDet (r (cyclicNext^[n + 3] i₀)) (r (cyclicNext i₀))
    have hb_eq : b = -(n + 2 : ℤ) := by
      rw [hn2, hexp, hc3, one_smul, finTwoDet_add_left, finTwoDet_add_right, finTwoDet_add_right,
        finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_smul_left, finTwoDet_smul_right,
        finTwoDet_self, finTwoDet_self, finTwoDet_swap (r i₀) (r (cyclicNext i₀)),
        h.det_eq_one i₀] at hdet_n2
      push_cast at hdet_n2 ⊢
      linarith
    rw [hb_eq, hc3, one_smul] at hexp
    convert hexp using 2
    push_cast
    ring

private lemma cyclicNext_iterate_sub_one {c : ℕ} (i₀ : Fin c) {j : ℕ} (hj : 1 ≤ j) :
    cyclicNext (cyclicNext^[j - 1] i₀) = cyclicNext^[j] i₀ := by
  conv_rhs => rw [← Nat.sub_add_cancel hj, ← Nat.succ_eq_add_one, Function.iterate_succ_apply']

/-- Every interior ray along a positive-coordinate chain before `m` has self-intersection `-2`
in the blown-up fan `starSubdividePlanarRays r i₀`. -/
theorem semiFano_pos_coord_chain_selfInt {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {m : ℕ} (hmc : m < c)
    (hpos : 0 < finTwoDet (r i₀) (r (cyclicNext^[m] i₀)))
    {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) :
    divisorSelfInt (starSubdividePlanarRays r i₀) (i₀.succ.succAbove (cyclicNext^[j] i₀)) = -2 := by
  have hall := det_pos_of_le_of_det_pos h.1 i₀ hmc hpos
  have hj_next := semiFano_pos_coord_ray_eq h hblow (by omega : 1 ≤ j + 1) (by omega)
    (hall (j + 1) (by omega) (by omega))
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · rw [Function.iterate_one, h.divisorSelfInt_starSubdivide_right i₀, divisorSelfInt_apply,
      cyclicPrev_cyclicNext, show cyclicNext (cyclicNext i₀) = cyclicNext^[2] i₀ from rfl,
      hj_next, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_self, mul_zero, zero_add,
      h.det_eq_one i₀]
    norm_num
  · have hj0 : cyclicNext^[j] i₀ ≠ i₀ := cyclicNext_iterate_ne_zero_of_lt i₀ hj1 (by omega)
    have hj1' : cyclicNext^[j] i₀ ≠ cyclicNext i₀ := fun heq ↦
      cyclicNext_iterate_ne_zero_of_lt i₀ (by omega) (by omega)
        (cyclicNext_injective (a₁ := cyclicNext^[j - 1] i₀)
          (by rw [cyclicNext_iterate_sub_one i₀ hj1, heq]))
    have hj_prev := semiFano_pos_coord_ray_eq h hblow (by omega : 1 ≤ j - 1) (by omega)
      (hall (j - 1) (by omega) (by omega))
    have hprev : cyclicPrev (cyclicNext^[j] i₀) = cyclicNext^[j - 1] i₀ := by
      rw [← cyclicNext_iterate_sub_one i₀ hj1, cyclicPrev_cyclicNext]
    have hnext : cyclicNext (cyclicNext^[j] i₀) = cyclicNext^[j + 1] i₀ := by
      rw [← Function.iterate_succ_apply' cyclicNext]
    rw [IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne i₀ hj0 hj1',
      divisorSelfInt_apply, hprev, hnext, hj_prev, hj_next,
      finTwoDet_add_left, finTwoDet_add_right, finTwoDet_add_right,
      finTwoDet_smul_left, finTwoDet_smul_right, finTwoDet_smul_left, finTwoDet_smul_right,
      finTwoDet_self, finTwoDet_self, finTwoDet_swap (r i₀) (r (cyclicNext i₀)),
      h.det_eq_one i₀]
    have hsub : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [hsub]
    push_cast
    ring

/-- At the maximal ray `cyclicNext^[m] i₀` with positive `w₂`-coordinate (where the next ray has
nonpositive `w₂`-coordinate), its self-intersection in the blown-up fan is strictly greater than
`-2`, terminating the `(-2)`-chain in the semi-Fano cone-coordinate bound
.
-/
theorem semiFano_max_pos_coord_selfInt_gt_neg_two {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {m : ℕ} (hm1 : 1 ≤ m) (hmc : m < c)
    (hpos : 0 < finTwoDet (r i₀) (r (cyclicNext^[m] i₀)))
    (hmax : finTwoDet (r i₀) (r (cyclicNext (cyclicNext^[m] i₀))) ≤ 0) :
    -2 < divisorSelfInt (starSubdividePlanarRays r i₀) (i₀.succ.succAbove (cyclicNext^[m] i₀)) := by
  have hall := det_pos_of_le_of_det_pos h.1 i₀ hmc hpos
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · rw [Function.iterate_one, h.divisorSelfInt_starSubdivide_right i₀, divisorSelfInt_apply,
      cyclicPrev_cyclicNext]
    rw [Function.iterate_one] at hmax
    omega
  · have hm0 : cyclicNext^[m] i₀ ≠ i₀ := cyclicNext_iterate_ne_zero_of_lt i₀ hm1 hmc
    have hm1' : cyclicNext^[m] i₀ ≠ cyclicNext i₀ := fun heq ↦
      cyclicNext_iterate_ne_zero_of_lt i₀ (by omega) (by omega)
        (cyclicNext_injective (a₁ := cyclicNext^[m - 1] i₀)
          (by rw [cyclicNext_iterate_sub_one i₀ hm1, heq]))
    have hcur := semiFano_pos_coord_ray_eq h hblow hm1 hmc hpos
    have hprv := semiFano_pos_coord_ray_eq h hblow (by omega : 1 ≤ m - 1) (by omega)
      (hall (m - 1) (by omega) (by omega))
    have hstep : r (cyclicNext^[m - 1] i₀) = r (cyclicNext^[m] i₀) + r i₀ := by
      rw [hcur, hprv]
      have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      rw [hsub]
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hprev : cyclicPrev (cyclicNext^[m] i₀) = cyclicNext^[m - 1] i₀ := by
      rw [← cyclicNext_iterate_sub_one i₀ hm1, cyclicPrev_cyclicNext]
    rw [IsSmoothPlanarFanRays.divisorSelfInt_starSubdivide_of_ne i₀ hm0 hm1',
      divisorSelfInt_apply, hprev, hstep, finTwoDet_add_left, h.det_eq_one (cyclicNext^[m] i₀)]
    omega

/-! #### Orientation-Reversing Symmetry for Coordinate Swapping -/

private def swapFinTwo {R : Type*} (x : Fin 2 → R) : Fin 2 → R := ![x 1, x 0]

private lemma swapFinTwo_involutive {R : Type*} (x : Fin 2 → R) :
    swapFinTwo (swapFinTwo x) = x := by
  ext i; fin_cases i <;> rfl

private lemma swapFinTwo_add {R : Type*} [Add R] (u v : Fin 2 → R) :
    swapFinTwo (u + v) = swapFinTwo u + swapFinTwo v := by
  ext i; fin_cases i <;> rfl

private lemma swapFinTwo_smul {R : Type*} [SMul R R] (a : R) (u : Fin 2 → R) :
    swapFinTwo (a • u) = a • swapFinTwo u := by
  ext i; fin_cases i <;> rfl

private lemma swapFinTwo_intCastVec (u : Fin 2 → ℤ) :
    intCastVec (swapFinTwo u) = swapFinTwo (intCastVec u) := by
  ext i; fin_cases i <;> rfl

private lemma finTwoDet_swapFinTwo {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    finTwoDet (swapFinTwo u) (swapFinTwo v) = finTwoDet v u := by
  simp only [finTwoDet_apply, swapFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma isPrimitive_swapFinTwo {u : Fin 2 → ℤ} (hu : IsPrimitive u) :
    IsPrimitive (swapFinTwo u) := by
  rw [isPrimitive_def] at hu ⊢
  obtain ⟨f, hf⟩ := hu
  refine ⟨{ toFun := fun x ↦ f (swapFinTwo x)
            map_add' := fun x y ↦ by rw [swapFinTwo_add, map_add]
            map_smul' := fun a x ↦ by rw [swapFinTwo_smul, map_smul]; rfl }, ?_⟩
  change f (swapFinTwo (swapFinTwo u)) = 1
  rw [swapFinTwo_involutive, hf]

private lemma rev_cyclicNext {c : ℕ} (i : Fin c) :
    (cyclicNext i).rev = cyclicPrev i.rev := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  ext
  simp only [Fin.val_rev, cyclicNext_val, cyclicPrev_val]
  by_cases hi : i.val + 1 < c
  · rw [Nat.mod_eq_of_lt hi, show c - (i.val + 1) + c - 1 = (c - (i.val + 1) - 1) + c by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c - (i.val + 1) - 1 < c)]
    omega
  · rw [show i.val + 1 = c by omega, Nat.mod_self, zero_add, Nat.sub_self, zero_add,
      Nat.mod_eq_of_lt (by omega : c - 1 < c)]

private lemma rev_cyclicPrev {c : ℕ} (i : Fin c) :
    (cyclicPrev i).rev = cyclicNext i.rev := by
  have h := rev_cyclicNext (cyclicPrev i)
  rw [cyclicNext_cyclicPrev] at h
  rw [h, cyclicNext_cyclicPrev]

private def reversePlanarRays {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) : Fin c → (Fin 2 → ℤ) :=
  fun k ↦ swapFinTwo (r k.rev)

private lemma planarCyclicMaxCone_reverse_mem {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (k : Fin c)
    (x : Fin 2 → ℝ) :
    x ∈ planarCyclicMaxCone (reversePlanarRays r) k ↔
      swapFinTwo x ∈ planarCyclicMaxCone r (cyclicPrev k.rev) := by
  rw [planarCyclicMaxCone_def, planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists,
    mem_planarTwoRayCone_iff_exists]
  have h1 : reversePlanarRays r k = swapFinTwo (r (cyclicNext (cyclicPrev k.rev))) := by
    simp only [reversePlanarRays, cyclicNext_cyclicPrev]
  have h2 : reversePlanarRays r (cyclicNext k) = swapFinTwo (r (cyclicPrev k.rev)) := by
    simp only [reversePlanarRays, rev_cyclicNext]
  rw [h1, h2, swapFinTwo_intCastVec, swapFinTwo_intCastVec]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨t, s, ht, hs, ?_⟩
    rw [swapFinTwo_add, swapFinTwo_smul, swapFinTwo_smul, swapFinTwo_involutive,
      swapFinTwo_involutive, add_comm]
  · rintro ⟨s, t, hs, ht, hx⟩
    refine ⟨t, s, ht, hs, ?_⟩
    have hsw := congrArg swapFinTwo hx
    rw [swapFinTwo_involutive, swapFinTwo_add, swapFinTwo_smul, swapFinTwo_smul, add_comm] at hsw
    exact hsw

private lemma isSmoothPlanarFanRays_reverse {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsSmoothPlanarFanRays r) : IsSmoothPlanarFanRays (reversePlanarRays r) := by
  have hdet_one : ∀ k : Fin c,
      finTwoDet (reversePlanarRays r k) (reversePlanarRays r (cyclicNext k)) = 1 := fun k ↦ by
    simp only [reversePlanarRays, rev_cyclicNext, finTwoDet_swapFinTwo]
    have h1 := h.det_eq_one (cyclicPrev k.rev)
    rwa [cyclicNext_cyclicPrev] at h1
  refine ⟨isCyclicPlanarFanRays_of_nonadjacent_disjoint h.1.1
    (fun k ↦ isPrimitive_swapFinTwo (h.1.isPrimitive k.rev))
    (fun k ↦ by rw [hdet_one k]; norm_num) ?_ ?_, hdet_one⟩
  · intro x
    obtain ⟨j, hj⟩ := h.1.2.2.2.2.1 (swapFinTwo x)
    refine ⟨(cyclicNext j).rev, ?_⟩
    rw [planarCyclicMaxCone_reverse_mem, Fin.rev_rev, cyclicPrev_cyclicNext]
    exact hj
  · intro k₁ k₂ h21 h2n h1n
    apply le_antisymm _ bot_le
    intro x ⟨hx1, hx2⟩
    rw [SetLike.mem_coe, planarCyclicMaxCone_reverse_mem] at hx1 hx2
    have hj21 : cyclicPrev k₂.rev ≠ cyclicPrev k₁.rev := fun heq ↦
      h21 (Fin.rev_injective (cyclicNext_injective (by
        rw [← cyclicNext_cyclicPrev k₂.rev, ← cyclicNext_cyclicPrev k₁.rev, heq])))
    have hj2n : cyclicPrev k₂.rev ≠ cyclicNext (cyclicPrev k₁.rev) := fun heq ↦ by
      rw [cyclicNext_cyclicPrev] at heq
      exact h1n (Fin.rev_injective (by rw [rev_cyclicNext, heq]))
    have hj1n : cyclicPrev k₁.rev ≠ cyclicNext (cyclicPrev k₂.rev) := fun heq ↦ by
      rw [cyclicNext_cyclicPrev] at heq
      exact h2n (Fin.rev_injective (by rw [rev_cyclicNext, heq]))
    have hbot : swapFinTwo x ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) := by
      rw [← h.1.nonadjacent_inf_eq_bot hj21 hj2n hj1n]
      exact ⟨hx1, hx2⟩
    rw [Submodule.mem_bot] at hbot ⊢
    have hsw := congrArg swapFinTwo hbot
    rw [swapFinTwo_involutive] at hsw
    ext i; fin_cases i <;> simp [swapFinTwo] at hsw ⊢ <;> simp_all

private lemma divisorSelfInt_reverse {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (k : Fin c) :
    divisorSelfInt (reversePlanarRays r) k = divisorSelfInt r k.rev := by
  simp only [divisorSelfInt_apply, reversePlanarRays, rev_cyclicPrev, rev_cyclicNext,
    finTwoDet_swapFinTwo]

private lemma isSemiFano_starSubdivide_reverse {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀)) :
    IsSemiFanoPlanarFanRays
      (starSubdividePlanarRays (reversePlanarRays r) (cyclicNext i₀).rev) := by
  obtain ⟨hsf, h0, h1⟩ := (isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff h i₀).1 hblow
  rw [isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff (isSmoothPlanarFanRays_reverse h)]
  refine ⟨⟨isSmoothPlanarFanRays_reverse h, fun k ↦ by
    rw [divisorSelfInt_reverse]; exact hsf.neg_two_le_divisorSelfInt k.rev⟩, ?_, ?_⟩
  · rw [divisorSelfInt_reverse, Fin.rev_rev]; exact h1
  · rw [divisorSelfInt_reverse, ← rev_cyclicPrev, Fin.rev_rev, cyclicPrev_cyclicNext]; exact h0

/-- **Semi-Fano Fan Sums** (`thm:toric-semi-fano-fan-sums`): for any smooth complete planar fan `r`
and adjacent cone `(r i₀, r (cyclicNext i₀))` whose star subdivision `starSubdividePlanarRays r i₀`
is semi-Fano, every ray `r k` has both cone coordinates strictly less than `2`. -/
theorem semiFano_fan_sums {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀)) (k : Fin c) :
    finTwoDet (r k) (r (cyclicNext i₀)) < 2 ∧ finTwoDet (r i₀) (r k) < 2 := by
  have hright : ∀ {r' : Fin c → (Fin 2 → ℤ)} {j₀ : Fin c},
      IsSmoothPlanarFanRays r' →
      IsSemiFanoPlanarFanRays (starSubdividePlanarRays r' j₀) →
      ∀ k' : Fin c, finTwoDet (r' j₀) (r' k') < 2 := fun {r' j₀} hr' hb' k' ↦ by
    by_cases hpos : 0 < finTwoDet (r' j₀) (r' k')
    · obtain ⟨m, hmc, rfl⟩ := exists_cyclicNext_iterate j₀ k'
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        subst hm0'
        rw [Function.iterate_zero_apply, finTwoDet_self] at hpos
        omega
      rw [semiFano_pos_coord_ray_eq hr' hb' hm1 hmc hpos, finTwoDet_add_right,
        finTwoDet_smul_right, finTwoDet_self, mul_zero, zero_add, hr'.det_eq_one j₀]
      norm_num
    · omega
  refine ⟨?_, hright h hblow k⟩
  have hrev := hright (isSmoothPlanarFanRays_reverse h) (isSemiFano_starSubdivide_reverse h hblow)
    k.rev
  simpa only [reversePlanarRays, Fin.rev_rev, finTwoDet_swapFinTwo] using hrev

/-- Coordinate-expansion form of `semiFano_fan_sums`: if `r k = b • r i₀ + d • r (cyclicNext i₀)`,
then `b < 2` and `d < 2`. -/
theorem semiFano_fan_sums_coords {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ k : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {b d : ℤ} (hcoord : r k = b • r i₀ + d • r (cyclicNext i₀)) :
    b < 2 ∧ d < 2 := by
  obtain ⟨hb, hd⟩ := finTwoDet_basis_unique (h.det_eq_one i₀) hcoord
  rw [hb, hd]
  exact semiFano_fan_sums h hblow k

end SemiFanoFanSums

/-! ### 4. Semi-Fano No New Directions -/

section NoNewDirections

/-- **Semi-Fano No New Directions (right half)**: if `starSubdividePlanarRays r i₀` is semi-Fano
and `0 < finTwoDet (r i₀) (r k)`, then `r i₀ + r k` is a ray of `starSubdividePlanarRays r i₀`
(explicitly at index `cyclicPrev (i₀.succ.succAbove k)`). -/
theorem semiFano_no_new_directions_right {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {k : Fin c} (hc : 0 < finTwoDet (r i₀) (r k)) :
    ∃ l : Fin (c + 1), starSubdividePlanarRays r i₀ l = r i₀ + r k := by
  obtain ⟨m, hmc, rfl⟩ := exists_cyclicNext_iterate i₀ k
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm0' : m = 0 := by omega
    subst hm0'
    rw [Function.iterate_zero_apply, finTwoDet_self] at hc
    omega
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact ⟨i₀.succ, by rw [starSubdividePlanarRays_insert, Function.iterate_one]⟩
  · have hall := det_pos_of_le_of_det_pos h.1 i₀ hmc hc
    have hcur := semiFano_pos_coord_ray_eq h hblow hm1 hmc hc
    have hprv := semiFano_pos_coord_ray_eq h hblow (by omega : 1 ≤ m - 1) (by omega)
      (hall (m - 1) (by omega) (by omega))
    refine ⟨i₀.succ.succAbove (cyclicNext^[m - 1] i₀), ?_⟩
    rw [starSubdividePlanarRays_succAbove, hprv, hcur]
    have hsub : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hsub]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Semi-Fano No New Directions (left half)**: if `starSubdividePlanarRays r i₀` is semi-Fano
and `0 < finTwoDet (r k) (r (cyclicNext i₀))`, then `r (cyclicNext i₀) + r k` is a ray of
`starSubdividePlanarRays r i₀`. -/
theorem semiFano_no_new_directions_left {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {k : Fin c} (hb : 0 < finTwoDet (r k) (r (cyclicNext i₀))) :
    ∃ l : Fin (c + 1), starSubdividePlanarRays r i₀ l = r (cyclicNext i₀) + r k := by
  have hrev_pos : 0 < finTwoDet (reversePlanarRays r (cyclicNext i₀).rev)
      (reversePlanarRays r k.rev) := by
    simpa only [reversePlanarRays, Fin.rev_rev, finTwoDet_swapFinTwo] using hb
  obtain ⟨l, hl⟩ := semiFano_no_new_directions_right
    (isSmoothPlanarFanRays_reverse h) (isSemiFano_starSubdivide_reverse h hblow) hrev_pos
  have hmem := (mem_range_starSubdividePlanarRays_iff (reversePlanarRays r) (cyclicNext i₀).rev
    _).1 ⟨l, hl⟩
  rw [mem_range_starSubdividePlanarRays_iff]
  have hsum : reversePlanarRays r (cyclicNext i₀).rev + reversePlanarRays r k.rev =
      swapFinTwo (r (cyclicNext i₀) + r k) := by
    simp only [reversePlanarRays, Fin.rev_rev, swapFinTwo_add]
  rw [hsum] at hmem
  rcases hmem with hnew | ⟨j, hj⟩
  · left
    have hnew' : swapFinTwo (r (cyclicNext i₀) + r k) =
        swapFinTwo (r (cyclicNext i₀) + r i₀) := by
      simpa only [reversePlanarRays, ← rev_cyclicPrev, Fin.rev_rev, cyclicPrev_cyclicNext,
        swapFinTwo_add] using hnew
    have heq := congrArg swapFinTwo hnew'
    rw [swapFinTwo_involutive, swapFinTwo_involutive, add_comm (r (cyclicNext i₀)) (r i₀)] at heq
    exact heq
  · right
    refine ⟨j.rev, ?_⟩
    have heq := congrArg swapFinTwo hj
    simpa only [reversePlanarRays, swapFinTwo_involutive] using heq

/-- **Semi-Fano No New Directions** (`thm:toric-semi-fano-no-new-directions`): for a semi-Fano star
subdivision `starSubdividePlanarRays r i₀` and any ray `r k = b • r i₀ + d • r (cyclicNext i₀)`
of `r`, if `0 < d` then `r i₀ + r k` is a ray of `starSubdividePlanarRays r i₀`, and if `0 < b`
then `r (cyclicNext i₀) + r k` is a ray of `starSubdividePlanarRays r i₀`. -/
theorem semiFano_no_new_directions {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i₀ k : Fin c}
    (h : IsSmoothPlanarFanRays r)
    (hblow : IsSemiFanoPlanarFanRays (starSubdividePlanarRays r i₀))
    {b d : ℤ} (hcoord : r k = b • r i₀ + d • r (cyclicNext i₀)) :
    (0 < d → ∃ l : Fin (c + 1), starSubdividePlanarRays r i₀ l = r i₀ + r k) ∧
      (0 < b → ∃ l : Fin (c + 1), starSubdividePlanarRays r i₀ l = r (cyclicNext i₀) + r k) := by
  obtain ⟨hb, hd⟩ := finTwoDet_basis_unique (h.det_eq_one i₀) hcoord
  rw [hb, hd]
  exact ⟨semiFano_no_new_directions_right h hblow, semiFano_no_new_directions_left h hblow⟩

end NoNewDirections

/-! ### 5. Chan–Lau Binomial Superpotential Weights and Star-Subdivision Recurrence -/

section ChanLauWeights

/-- The Chan–Lau binomial superpotential weight `Nat.choose (m + 1) l` of a toric divisor at
position `l` (`1 ≤ l ≤ m`) in a maximal chain of `m` consecutive `(-2)`-curves (and `1` when
`m = 0`, `l ∈ {0, 1}`). -/
def chanLauBinomialWeight (m l : ℕ) : ℕ := Nat.choose (m + 1) l

theorem chanLauBinomialWeight_def (m l : ℕ) :
    chanLauBinomialWeight m l = Nat.choose (m + 1) l :=
  rfl

@[grind =] theorem chanLauBinomialWeight_apply (m l : ℕ) :
    chanLauBinomialWeight m l = Nat.choose (m + 1) l :=
  rfl

@[simp] theorem chanLauBinomialWeight_zero_right (m : ℕ) : chanLauBinomialWeight m 0 = 1 :=
  Nat.choose_zero_right (m + 1)

@[simp] theorem chanLauBinomialWeight_one_right (m : ℕ) : chanLauBinomialWeight m 1 = m + 1 :=
  Nat.choose_one_right (m + 1)

@[simp] theorem chanLauBinomialWeight_self_add_one (m : ℕ) :
    chanLauBinomialWeight m (m + 1) = 1 :=
  Nat.choose_self (m + 1)

/-- Positivity of the Chan–Lau weight across its valid range `l ≤ m + 1`. -/
theorem chanLauBinomialWeight_pos {m l : ℕ} (hl : l ≤ m + 1) :
    0 < chanLauBinomialWeight m l :=
  Nat.choose_pos hl

/-- Symmetry of the Chan–Lau weight under reversing the orientation of a `(-2)`-chain. -/
theorem chanLauBinomialWeight_symm {m l : ℕ} (hl : l ≤ m + 1) :
    chanLauBinomialWeight m (m + 1 - l) = chanLauBinomialWeight m l :=
  Nat.choose_symm hl

/-- **Star-subdivision Pascal recurrence** matching tropical clipping (`m ↦ m + 1`, `l ↦ l + 1`):
`chanLauBinomialWeight (m + 1) (l + 1)` equals
`chanLauBinomialWeight m l + chanLauBinomialWeight m (l + 1)`. -/
theorem chanLauBinomialWeight_succ_succ (m l : ℕ) :
    chanLauBinomialWeight (m + 1) (l + 1) =
      chanLauBinomialWeight m l + chanLauBinomialWeight m (l + 1) :=
  Nat.choose_succ_succ (m + 1) l

/-- Guarded Pascal recurrence for `1 ≤ l`:
`chanLauBinomialWeight (m + 1) l = chanLauBinomialWeight m (l - 1) + chanLauBinomialWeight m l`. -/
theorem chanLauBinomialWeight_recurrence {m l : ℕ} (hl : 1 ≤ l) :
    chanLauBinomialWeight (m + 1) l =
      chanLauBinomialWeight m (l - 1) + chanLauBinomialWeight m l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact chanLauBinomialWeight_succ_succ m k

/-- Direct binomial-coefficient Pascal identity for `chanLauBinomialWeight m l` (`1 ≤ l`):
`chanLauBinomialWeight m l = Nat.choose m (l - 1) + Nat.choose m l`. -/
theorem chanLauBinomialWeight_eq_choose_add_choose {m l : ℕ} (hl : 1 ≤ l) :
    chanLauBinomialWeight m l = Nat.choose m (l - 1) + Nat.choose m l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact Nat.choose_succ_succ m k

end ChanLauWeights

/-! ### 6. Smooth, Semi-Fano, and Sharpness Witnesses -/

section Witnesses

private lemma isPrimCoord {v : Fin 2 → ℤ} (k : Fin 2) (s : ℤ) (hs : s * v k = 1) :
    IsPrimitive v := by
  rw [isPrimitive_def]
  refine ⟨s • LinearMap.proj k, ?_⟩
  simpa [smul_eq_mul] using hs

private lemma mem_cone_pos' {u v : Fin 2 → ℤ} {x : Fin 2 → ℝ} (hdet : finTwoDet u v = 1)
    (h1 : 0 ≤ (u 0 : ℝ) * x 1 - (u 1 : ℝ) * x 0)
    (h2 : 0 ≤ x 0 * (v 1 : ℝ) - x 1 * (v 0 : ℝ)) :
    x ∈ planarTwoRayCone (intCastVec u) (intCastVec v) :=
  (mem_planarTwoRayCone_iff_det (by rw [finTwoDet_intCastVec, hdet]; norm_num)).2 ⟨h1, h2⟩

/-- The four primitive rays `(1, 0)`, `(0, 1)`, `(-1, a)`, `(0, -1)` of the Hirzebruch surface
`𝔽_{|a|}` for any integer `a : ℤ`. -/
def hirzebruchRays (a : ℤ) : Fin 4 → (Fin 2 → ℤ) :=
  ![![1, 0], ![0, 1], ![-1, a], ![0, -1]]

theorem hirzebruchRays_def (a : ℤ) :
    hirzebruchRays a = ![![1, 0], ![0, 1], ![-1, a], ![0, -1]] :=
  rfl

@[simp, grind =] theorem hirzebruchRays_zero (a : ℤ) : hirzebruchRays a 0 = ![1, 0] := rfl

@[simp, grind =] theorem hirzebruchRays_one (a : ℤ) : hirzebruchRays a 1 = ![0, 1] := rfl

@[simp, grind =] theorem hirzebruchRays_two (a : ℤ) : hirzebruchRays a 2 = ![-1, a] := rfl

@[simp, grind =] theorem hirzebruchRays_three (a : ℤ) : hirzebruchRays a 3 = ![0, -1] := rfl

/-- Every Hirzebruch ray system `hirzebruchRays a` (`a : ℤ`) is a smooth complete planar fan. -/
theorem isSmoothPlanarFanRays_hirzebruchRays (a : ℤ) :
    IsSmoothPlanarFanRays (hirzebruchRays a) := by
  have hdet : ∀ i : Fin 4,
      finTwoDet (hirzebruchRays a i) (hirzebruchRays a (cyclicNext i)) = 1 := fun i ↦ by
    fin_cases i
    · change finTwoDet ![1, 0] ![0, 1] = 1; decide
    · change finTwoDet ![0, 1] ![-1, a] = 1; simp
    · change finTwoDet ![-1, a] ![0, -1] = 1; simp
    · change finTwoDet ![0, -1] ![1, 0] = 1; decide
  refine ⟨isCyclicPlanarFanRays_of_nonadjacent_disjoint (by decide) ?_ (fun i ↦ by
      rw [hdet i]; norm_num) ?_ ?_, hdet⟩
  · intro i; fin_cases i
    · exact isPrimCoord 0 1 (by simp)
    · exact isPrimCoord 1 1 (by simp)
    · exact isPrimCoord 0 (-1) (by simp)
    · exact isPrimCoord 1 (-1) (by simp)
  · intro x
    by_cases hx0 : 0 ≤ x 0
    · by_cases hx1 : 0 ≤ x 1
      · exact ⟨0, mem_cone_pos' (u := ![1, 0]) (v := ![0, 1]) (by decide)
          (by norm_num; linarith) (by norm_num; linarith)⟩
      · exact ⟨3, mem_cone_pos' (u := ![0, -1]) (v := ![1, 0]) (by decide)
          (by norm_num; linarith) (by norm_num; linarith)⟩
    · by_cases hlin : 0 ≤ x 1 + (a : ℝ) * x 0
      · exact ⟨1, mem_cone_pos' (u := ![0, 1]) (v := ![-1, a])
          (by simp [finTwoDet_vecCons]) (by norm_num; linarith) (by norm_num; linarith)⟩
      · exact ⟨2, mem_cone_pos' (u := ![-1, a]) (v := ![0, -1])
          (by simp [finTwoDet_vecCons]) (by norm_num; linarith) (by norm_num; linarith)⟩
  · have h02 : planarCyclicMaxCone (hirzebruchRays a) 0 ⊓
        planarCyclicMaxCone (hirzebruchRays a) 2 = ⊥ := by
      apply le_antisymm _ bot_le
      intro x ⟨hx0, hx2⟩
      rw [SetLike.mem_coe, planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hx0 hx2
      obtain ⟨s₁, t₁, hs₁, ht₁, hxe1⟩ := hx0
      obtain ⟨s₂, t₂, hs₂, ht₂, hxe2⟩ := hx2
      change x = s₁ • intCastVec ![1, 0] + t₁ • intCastVec ![0, 1] at hxe1
      change x = s₂ • intCastVec ![-1, a] + t₂ • intCastVec ![0, -1] at hxe2
      have h0a : x 0 = s₁ := by simpa using congrFun hxe1 0
      have h1a : x 1 = t₁ := by simpa using congrFun hxe1 1
      have h0b : x 0 = -s₂ := by simpa using congrFun hxe2 0
      have h1b : x 1 = s₂ * (a : ℝ) - t₂ := by
        simpa [sub_eq_add_neg] using congrFun hxe2 1
      have hs2_zero : s₂ = 0 := by linarith
      rw [hs2_zero, zero_mul, zero_sub] at h1b
      rw [Submodule.mem_bot]
      ext i; fin_cases i <;> simp <;> linarith
    have h13 : planarCyclicMaxCone (hirzebruchRays a) 1 ⊓
        planarCyclicMaxCone (hirzebruchRays a) 3 = ⊥ := by
      apply le_antisymm _ bot_le
      intro x ⟨hx1, hx3⟩
      rw [SetLike.mem_coe, planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hx1 hx3
      obtain ⟨s₁, t₁, hs₁, ht₁, hxe1⟩ := hx1
      obtain ⟨s₂, t₂, hs₂, ht₂, hxe2⟩ := hx3
      change x = s₁ • intCastVec ![0, 1] + t₁ • intCastVec ![-1, a] at hxe1
      change x = s₂ • intCastVec ![0, -1] + t₂ • intCastVec ![1, 0] at hxe2
      have h0a : x 0 = -t₁ := by simpa using congrFun hxe1 0
      have h1a : x 1 = s₁ + t₁ * (a : ℝ) := by simpa using congrFun hxe1 1
      have h0b : x 0 = t₂ := by simpa using congrFun hxe2 0
      have h1b : x 1 = -s₂ := by simpa using congrFun hxe2 1
      have ht1_zero : t₁ = 0 := by linarith
      rw [ht1_zero, zero_mul, add_zero] at h1a
      rw [Submodule.mem_bot]
      ext i; fin_cases i <;> simp <;> linarith
    intro i j hji hjn hin
    fin_cases i <;> fin_cases j <;> dsimp <;> first
      | exact (hji rfl).elim | exact (hjn rfl).elim | exact (hin rfl).elim
      | exact h02 | exact (inf_comm _ _).trans h02 | exact h13 | exact (inf_comm _ _).trans h13

/-- The four divisor self-intersections of `hirzebruchRays a` are `0, -a, 0, a`. -/
theorem divisorSelfInt_hirzebruchRays (a : ℤ) :
    divisorSelfInt (hirzebruchRays a) 0 = 0 ∧
      divisorSelfInt (hirzebruchRays a) 1 = -a ∧
      divisorSelfInt (hirzebruchRays a) 2 = 0 ∧
      divisorSelfInt (hirzebruchRays a) 3 = a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change -finTwoDet ![0, -1] ![0, 1] = 0; decide
  · change -finTwoDet ![1, 0] ![-1, a] = -a; simp
  · change -finTwoDet ![0, 1] ![0, -1] = 0; decide
  · change -finTwoDet ![-1, a] ![1, 0] = a; simp

/-- Complete classification of semi-Fano Hirzebruch surfaces: `hirzebruchRays a` is semi-Fano
iff `-2 ≤ a ∧ a ≤ 2`. -/
theorem isSemiFanoPlanarFanRays_hirzebruchRays_iff (a : ℤ) :
    IsSemiFanoPlanarFanRays (hirzebruchRays a) ↔ -2 ≤ a ∧ a ≤ 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := divisorSelfInt_hirzebruchRays a
  rw [isSemiFanoPlanarFanRays_iff, and_iff_right (isSmoothPlanarFanRays_hirzebruchRays a)]
  constructor
  · intro hall
    have ha1 := hall 1; have ha3 := hall 3; omega
  · rintro ⟨hlo, hhi⟩ i; fin_cases i <;> dsimp <;> omega

/-- The standard `ℙ²` rays are smooth. -/
theorem isSmoothPlanarFanRays_stdProjPlane : IsSmoothPlanarFanRays stdProjPlaneRays := by
  have heq : stdProjPlaneRays = ![![1, 0], ![0, 1], ![-1, -1]] := by
    funext i; fin_cases i <;> rfl
  refine ⟨heq ▸ isFakeProjPlaneRays_stdProjPlane.isCyclicPlanarFanRays, fun i ↦ ?_⟩
  fin_cases i <;> decide

/-- Every toric prime divisor of `ℙ²` has self-intersection `1`. -/
theorem divisorSelfInt_stdProjPlane (i : Fin 3) : divisorSelfInt stdProjPlaneRays i = 1 := by
  fin_cases i <;> decide

/-- `ℙ²` is semi-Fano. -/
theorem isSemiFanoPlanarFanRays_stdProjPlane : IsSemiFanoPlanarFanRays stdProjPlaneRays :=
  ⟨isSmoothPlanarFanRays_stdProjPlane, fun i ↦ by rw [divisorSelfInt_stdProjPlane i]; omega⟩

/-- The `ℙ¹ × ℙ¹` rays are smooth. -/
theorem isSmoothPlanarFanRays_p1ProdP1 : IsSmoothPlanarFanRays p1ProdP1Rays :=
  ⟨isCyclicPlanarFanRays_p1ProdP1, fun i ↦ by fin_cases i <;> decide⟩

/-- Every toric prime divisor of `ℙ¹ × ℙ¹` has self-intersection `0`. -/
theorem divisorSelfInt_p1ProdP1 (i : Fin 4) : divisorSelfInt p1ProdP1Rays i = 0 := by
  fin_cases i <;> decide

/-- `ℙ¹ × ℙ¹` is semi-Fano. -/
theorem isSemiFanoPlanarFanRays_p1ProdP1 : IsSemiFanoPlanarFanRays p1ProdP1Rays :=
  ⟨isSmoothPlanarFanRays_p1ProdP1, fun i ↦ by rw [divisorSelfInt_p1ProdP1 i]; omega⟩

/-- The `𝔽₁ = Bl₁ ℙ²` rays (`hirzebruchOneRays`) are smooth. -/
theorem isSmoothPlanarFanRays_hirzebruchOne : IsSmoothPlanarFanRays hirzebruchOneRays :=
  ⟨isCyclicPlanarFanRays_hirzebruchOne, fun i ↦ by fin_cases i <;> decide⟩

/-- The four divisor self-intersections of `hirzebruchOneRays` are `1, 0, -1, 0`. -/
theorem divisorSelfInt_hirzebruchOne :
    divisorSelfInt hirzebruchOneRays 0 = 1 ∧
      divisorSelfInt hirzebruchOneRays 1 = 0 ∧
      divisorSelfInt hirzebruchOneRays 2 = -1 ∧
      divisorSelfInt hirzebruchOneRays 3 = 0 := by
  decide

/-- `𝔽₁ = Bl₁ ℙ²` (`hirzebruchOneRays`) is semi-Fano. -/
theorem isSemiFanoPlanarFanRays_hirzebruchOne : IsSemiFanoPlanarFanRays hirzebruchOneRays :=
  ⟨isSmoothPlanarFanRays_hirzebruchOne, fun i ↦ by fin_cases i <;> decide⟩

/-- The star subdivision of `ℙ²` at cone `0` is smooth and semi-Fano, with self-intersections
`0, -1, 0, 1`. -/
theorem isSemiFanoPlanarFanRays_starSubdivide_stdProjPlane :
    IsSemiFanoPlanarFanRays (starSubdividePlanarRays stdProjPlaneRays 0) :=
  (isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff isSmoothPlanarFanRays_stdProjPlane 0).2
    ⟨isSemiFanoPlanarFanRays_stdProjPlane,
      by rw [divisorSelfInt_stdProjPlane]; omega,
      by rw [divisorSelfInt_stdProjPlane]; omega⟩

/-- Self-intersections of the blown-up `ℙ²` fan `starSubdividePlanarRays stdProjPlaneRays 0`. -/
theorem divisorSelfInt_starSubdivide_stdProjPlane :
    divisorSelfInt (starSubdividePlanarRays stdProjPlaneRays 0) 0 = 0 ∧
      divisorSelfInt (starSubdividePlanarRays stdProjPlaneRays 0) 1 = -1 ∧
      divisorSelfInt (starSubdividePlanarRays stdProjPlaneRays 0) 2 = 0 ∧
      divisorSelfInt (starSubdividePlanarRays stdProjPlaneRays 0) 3 = 1 := by
  decide

/-- The four primitive rays `(1, 0)`, `(0, 1)`, `(-1, 2)`, `(0, -1)` of the Hirzebruch surface
`𝔽₂`. -/
def hirzebruchTwoRays : Fin 4 → (Fin 2 → ℤ) := hirzebruchRays 2

theorem hirzebruchTwoRays_def : hirzebruchTwoRays = hirzebruchRays 2 := rfl

/-- `𝔽₂` is semi-Fano (with self-intersections `0, -2, 0, 2`). -/
theorem isSemiFanoPlanarFanRays_hirzebruchTwo : IsSemiFanoPlanarFanRays hirzebruchTwoRays :=
  (isSemiFanoPlanarFanRays_hirzebruchRays_iff 2).2 (by omega)

/-- Blowing up `𝔽₂` at cone `2` (bounded by divisors of self-intersections `0` and `2`) yields a
semi-Fano surface. -/
theorem isSemiFanoPlanarFanRays_starSubdivide_hirzebruchTwo_two :
    IsSemiFanoPlanarFanRays (starSubdividePlanarRays hirzebruchTwoRays 2) := by
  rw [hirzebruchTwoRays_def,
    isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff (isSmoothPlanarFanRays_hirzebruchRays 2)]
  obtain ⟨_, _, h2, h3⟩ := divisorSelfInt_hirzebruchRays 2
  refine ⟨isSemiFanoPlanarFanRays_hirzebruchTwo, by omega, ?_⟩
  change -1 ≤ divisorSelfInt (hirzebruchRays 2) 3
  omega

/-- **Sharpness of the semi-Fano blowup hypothesis**: blowing up `𝔽₂` at cone `0` drops the
self-intersection of the `(-2)`-curve to `-3`, so `starSubdividePlanarRays hirzebruchTwoRays 0`
is not semi-Fano. -/
theorem not_isSemiFanoPlanarFanRays_starSubdivide_hirzebruchTwo_zero :
    ¬ IsSemiFanoPlanarFanRays (starSubdividePlanarRays hirzebruchTwoRays 0) := by
  rw [hirzebruchTwoRays_def,
    isSemiFanoPlanarFanRays_starSubdividePlanarRays_iff (isSmoothPlanarFanRays_hirzebruchRays 2)]
  rintro ⟨_, _, h1⟩
  have hval : divisorSelfInt (hirzebruchRays 2) 1 = -2 := (divisorSelfInt_hirzebruchRays 2).2.1
  change -1 ≤ divisorSelfInt (hirzebruchRays 2) 1 at h1
  omega

/-- On `𝔽₂` at cone `0` (whose blowup is not semi-Fano), the ray `r 2 = (-1, 2) = -w₁ + 2 • w₂`
has `w₂`-coordinate `2`, refuting `semiFano_fan_sums` when the blowup semi-Fano hypothesis is
dropped. -/
theorem hirzebruchTwo_zero_violates_fan_sums :
    finTwoDet (hirzebruchTwoRays 0) (hirzebruchTwoRays 2) = 2 := by
  decide

/-- On `𝔽₂` at cone `0`, `w₁ + r 2 = (0, 2)` is not a ray of
`starSubdividePlanarRays hirzebruchTwoRays 0`, refuting `semiFano_no_new_directions` when the
blowup semi-Fano hypothesis is dropped. -/
theorem hirzebruchTwo_zero_violates_no_new_directions :
    ∀ l : Fin 5, starSubdividePlanarRays hirzebruchTwoRays 0 l ≠
      hirzebruchTwoRays 0 + hirzebruchTwoRays 2 := by
  decide

/-- The four primitive rays `(1, 0)`, `(0, 1)`, `(-1, 3)`, `(0, -1)` of the Hirzebruch surface
`𝔽₃`. -/
def hirzebruchThreeRays : Fin 4 → (Fin 2 → ℤ) := hirzebruchRays 3

theorem hirzebruchThreeRays_def : hirzebruchThreeRays = hirzebruchRays 3 := rfl

/-- `𝔽₃` is a smooth complete planar toric fan. -/
theorem isSmoothPlanarFanRays_hirzebruchThree : IsSmoothPlanarFanRays hirzebruchThreeRays :=
  isSmoothPlanarFanRays_hirzebruchRays 3

/-- **Negative semi-Fano witness**: `𝔽₃` is smooth yet not semi-Fano (its second divisor has
self-intersection `-3`). -/
theorem not_isSemiFanoPlanarFanRays_hirzebruchThree :
    ¬ IsSemiFanoPlanarFanRays hirzebruchThreeRays := by
  rw [hirzebruchThreeRays_def, isSemiFanoPlanarFanRays_hirzebruchRays_iff]; omega

/-- **Sharpness counterexample on `𝔽₃`**: at cone `0`, ray `2` has `w₂`-coordinate `3 ≥ 2`,
violating the semi-Fano coordinate bound. -/
theorem hirzebruchThree_violates_fan_sums :
    finTwoDet (hirzebruchThreeRays 0) (hirzebruchThreeRays 2) = 3 := by
  decide

/-- **Sharpness counterexample on `𝔽₃`**: at cone `0`, `w₁ + r 2 = (0, 3)` is not a ray of
`starSubdividePlanarRays hirzebruchThreeRays 0`, violating `semiFano_no_new_directions`. -/
theorem hirzebruchThree_violates_no_new_directions :
    ∀ l : Fin 5, starSubdividePlanarRays hirzebruchThreeRays 0 l ≠
      hirzebruchThreeRays 0 + hirzebruchThreeRays 2 := by
  decide

/-- **Negative smoothness witness**: the singular fake toric projective plane `ℙ² / (ℤ/3ℤ)` is a
cyclic planar fan ray system that is not smooth (`det = 3 ≠ 1`). -/
theorem not_isSmoothPlanarFanRays_singularFakeProjPlane :
    ¬ IsSmoothPlanarFanRays singularFakeProjPlaneRays := by
  intro h
  have h0 := h.det_eq_one 0
  have hval : finTwoDet (singularFakeProjPlaneRays 0)
      (singularFakeProjPlaneRays (cyclicNext (0 : Fin 3))) = 3 := by decide
  omega

end Witnesses

end TauCeti.Toric
