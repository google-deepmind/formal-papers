module

public import PaperLib.Dynamics.FixedPoints.EuclideanDegree
public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder

/-!
# The Dancer–Hess Basin Dichotomy on Orthant Order Intervals

This module establishes the finite-dimensional Dancer–Hess order-interval basin dichotomy for
discrete-time monotone dynamical systems on `Fin n → ℝ` and planar cooperative and competitive
systems on `ℝ × ℝ`:

1. **Unit-cube clamping retraction and fixed-point index calculations**: the coordinatewise
   retraction `PaperLib.Dynamics.unitCubeRetract` onto `Set.Icc 0 1`, fixed-point preservation for
   the clamped extension `T ∘ unitCubeRetract`, fixed-point index evaluations equal to `1` on
   `(-1, 2)^n`, `(-δ, δ)^n` (in the absence of small nonzero subsolutions), and `(1 - δ, 1 + δ)^n`
   (in the absence of close non-unit supersolutions), and the resulting existence of arbitrarily
   small nonzero subsolutions near `0` or arbitrarily close non-unit supersolutions near `1`.
2. **Dancer–Hess basin dichotomy on the unit cube and orthant intervals**: if a continuous
   order-preserving map fixes the endpoints of an order interval and admits no other fixed points
   in that interval, then the entire open interior of the order interval lies either in the
   discrete basin of attraction of the lower endpoint or in the discrete basin of attraction of the
   upper endpoint (`PaperLib.Dynamics.openUnitCube_subset_discreteBasin_or`,
   `PaperLib.Dynamics.interior_orthantInterval_subset_discreteBasin_or`).
3. **Planar cooperative and competitive specializations**: North-East cooperative and South-East
   competitive rectangle dichotomies on `ℝ × ℝ`
   (`PaperLib.Dynamics.interior_northEastInterval_subset_discreteBasin_or`,
   `PaperLib.Dynamics.Ioo_prod_subset_discreteBasin_or_of_isCooperativeOn`,
   `PaperLib.Dynamics.interior_southEastInterval_subset_discreteBasin_or`,
   `PaperLib.Dynamics.Ioo_prod_subset_discreteBasin_or_of_isCompetitiveOn`).
4. **Sharpness counterexamples on the planar unit square**: failure of the basin dichotomy when an
   interior fixed point `(1/2, 1/2)` is present
   (`PaperLib.Dynamics.exists_isCooperativeOn_unitSquare_three_fixedPts_split_interior`) and
   failure without order preservation even when `{(0, 0), (1, 1)}` are the sole fixed points; see
   `PaperLib.Dynamics.exists_continuousOn_unitSquare_two_fixedPts_split_interior_not_cooperative`.

## Main definitions

- `PaperLib.Dynamics.unitCubeRetract`: coordinatewise clamping retraction onto
  `Set.Icc (0 : Fin n → ℝ) 1`.

## Main results

- `PaperLib.Dynamics.fixedPoints_comp_unitCubeRetract_eq`,
  `PaperLib.Dynamics.fixedPointIndex_comp_unitCubeRetract_univ_pi_Ioo`,
  `PaperLib.Dynamics.fixedPointIndex_comp_unitCubeRetract_zero_Ioo`,
  `PaperLib.Dynamics.fixedPointIndex_comp_unitCubeRetract_one_Ioo`,
  `PaperLib.Dynamics.exists_subsolution_near_zero_or_supersolution_near_one`: subsolution and
  supersolution fixed-point index calculations and dichotomy on `Set.Icc (0 : Fin n → ℝ) 1`.
- `PaperLib.Dynamics.openUnitCube_subset_discreteBasin_or`: Dancer–Hess basin dichotomy on the unit
  cube.
- `PaperLib.Dynamics.interior_orthantInterval_subset_discreteBasin_or`: Dancer–Hess basin dichotomy
  on generalized-quadrant order intervals `orthantInterval σ z₁ z₂`.
- `PaperLib.Dynamics.interior_northEastInterval_subset_discreteBasin_or`,
  `PaperLib.Dynamics.Ioo_prod_subset_discreteBasin_or_of_isCooperativeOn`,
  `PaperLib.Dynamics.interior_southEastInterval_subset_discreteBasin_or`,
  `PaperLib.Dynamics.Ioo_prod_subset_discreteBasin_or_of_isCompetitiveOn`: planar cooperative and
  competitive basin dichotomies.
- `PaperLib.Dynamics.exists_isCooperativeOn_unitSquare_three_fixedPts_split_interior`,
  `PaperLib.Dynamics.exists_continuousOn_unitSquare_two_fixedPts_split_interior_not_cooperative`:
  sharpness witnesses for the interior fixed-point exclusion and monotonicity hypotheses.

## References

- Hal L. Smith, *Monotone Dynamical Systems: An Introduction to the Theory of Competitive and
  Cooperative Systems*, Mathematical Surveys and Monographs, vol. 41, American Mathematical
  Society, 1995 (reprinted 2008). DOI: `10.1090/surv/041`.
- E. Norman Dancer and Peter Hess, *Stability of fixed points for order-preserving discrete-time
  dynamical systems*, Journal für die reine und angewandte Mathematik 419 (1991), 125–139.
  DOI: `10.1515/crll.1991.419.125`.
* Z.S. Boxonov, *Global Dynamics of a Discrete Mosquito Model with Allee Effect*,
  arXiv:2407.01969 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics (fixedPointIndex instIsFixedPointIndex IsIterateAdmissibleHomotopy
  isIterateAdmissibleHomotopy_iff homotopyIterateFixedLocus mem_homotopyIterateFixedLocus
  IsIterateAdmissiblePair iterateFixedLocus mem_iterateFixedLocus)

/-! ### 1. Unit-Cube Clamping Retraction and Subsolution and Supersolution Fixed-Point Index -/

section SubsolutionSupersolutionIndex

/-- Coordinatewise clamping retraction `ρ : (Fin n → ℝ) → (Fin n → ℝ)` onto the closed unit cube
`Set.Icc 0 1`, defined by `ρ x i = min 1 (max 0 (x i))`. -/
@[expose] def unitCubeRetract {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  min 1 (max 0 (x i))

/-- Explicit function formula for `PaperLib.Dynamics.unitCubeRetract`. -/
theorem unitCubeRetract_def {n : ℕ} (x : Fin n → ℝ) :
    unitCubeRetract x = fun i ↦ min 1 (max 0 (x i)) := rfl

/-- Coordinatewise evaluation of `PaperLib.Dynamics.unitCubeRetract`. -/
@[simp, grind =] theorem unitCubeRetract_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    unitCubeRetract x i = min 1 (max 0 (x i)) := rfl

/-- The coordinatewise clamping retraction `unitCubeRetract` is globally continuous on
`Fin n → ℝ`. -/
theorem continuous_unitCubeRetract {n : ℕ} : Continuous (unitCubeRetract (n := n)) :=
  continuous_pi fun i ↦ continuous_const.min (continuous_const.max (continuous_apply i))

/-- Every vector in `Fin n → ℝ` is mapped by `unitCubeRetract` into the closed unit cube
`Set.Icc 0 1`. -/
theorem unitCubeRetract_mem_Icc {n : ℕ} (x : Fin n → ℝ) :
    unitCubeRetract x ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
  ⟨fun i ↦ le_min zero_le_one (le_max_left 0 (x i)), fun i ↦ min_le_left 1 (max 0 (x i))⟩

/-- On `Set.Icc 0 1`, `unitCubeRetract` acts as the identity. -/
theorem unitCubeRetract_eq_self {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    unitCubeRetract x = x := by
  ext i
  have hx₀ : 0 ≤ x i := hx.1 i
  have hx₁ : x i ≤ 1 := hx.2 i
  rw [unitCubeRetract_apply, max_eq_right hx₀, min_eq_right hx₁]

/-- `unitCubeRetract` is coordinatewise monotone on `Fin n → ℝ`. -/
theorem monotone_unitCubeRetract {n : ℕ} : Monotone (unitCubeRetract (n := n)) :=
  fun _ _ hxy i ↦ min_le_min_left 1 (max_le_max_left 0 (hxy i))

/-- If `T` maps `Set.Icc 0 1` into itself, fixes `0` and `1`, and has no other fixed points in
`Set.Icc 0 1`, then the global fixed-point set of `T ∘ unitCubeRetract` in `Fin n → ℝ` is `{0, 1}`.
-/
theorem fixedPoints_comp_unitCubeRetract_eq {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1))
    (h0 : Function.IsFixedPt T 0) (h1 : Function.IsFixedPt T 1)
    (hfix : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, Function.IsFixedPt T x → x = 0 ∨ x = 1) :
    Function.fixedPoints (T ∘ unitCubeRetract) = {0, 1} := by
  have h0_mem : (0 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨le_rfl, fun _ ↦ zero_le_one⟩
  have h1_mem : (1 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, Function.comp_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx_mem : x ∈ Set.Icc (0 : Fin n → ℝ) 1 := hx ▸ hmaps (unitCubeRetract_mem_Icc x)
    rw [unitCubeRetract_eq_self hx_mem] at hx
    exact hfix x hx_mem hx
  · rintro (rfl | rfl)
    · rw [unitCubeRetract_eq_self h0_mem]
      exact h0.eq
    · rw [unitCubeRetract_eq_self h1_mem]
      exact h1.eq

private lemma isIterateAdmissibleHomotopy_one_univ_pi_Ioo {n : ℕ} {a b : ℝ}
    {H : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ H p.1 p.2))
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : Fin n → ℝ,
      (∀ i, a ≤ x i ∧ x i ≤ b) → H t x = x → ∀ i, a < x i ∧ x i < b) :
    IsIterateAdmissibleHomotopy 1 H (Set.univ.pi fun _ : Fin n ↦ Set.Ioo a b) := by
  let U : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo a b
  let B : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc a b
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hB_closed : IsClosed B := isClosed_set_pi fun _ _ ↦ isClosed_Icc
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcl_sub : closure U ⊆ B :=
    hB_closed.closure_subset_iff.mpr fun x hx i hi ↦ ⟨(hx i hi).1.le, (hx i hi).2.le⟩
  have hcl_compact : IsCompact (closure U) :=
    hB_compact.of_isClosed_subset isClosed_closure hcl_sub
  have hloc_closed : IsClosed (homotopyIterateFixedLocus 1 H U) := by
    have heq : homotopyIterateFixedLocus 1 H U =
        (Set.Icc 0 1 ×ˢ closure U) ∩ {p : ℝ × (Fin n → ℝ) | H p.1 p.2 = p.2} := by
      ext p
      simp only [mem_homotopyIterateFixedLocus, Function.iterate_one, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    exact (isClosed_Icc.prod isClosed_closure).inter (isClosed_eq hcont continuous_snd)
  rw [isIterateAdmissibleHomotopy_iff]
  refine ⟨hU_open, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_one] using hcont.continuousOn
  · intro p hp
    rcases (mem_homotopyIterateFixedLocus 1 H U p).mp hp with ⟨ht, hx_cl, hfix⟩
    rw [Function.iterate_one] at hfix
    refine ⟨ht, fun i _ ↦ hbdry p.1 ht p.2 (fun j ↦ hcl_sub hx_cl j trivial) hfix i⟩
  · refine ((isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).prod hcl_compact).of_isClosed_subset
      hloc_closed fun p hp ↦ ?_
    rcases (mem_homotopyIterateFixedLocus 1 H U p).mp hp with ⟨ht, hx_cl, -⟩
    exact ⟨ht, hx_cl⟩

private lemma isIterateAdmissibleHomotopy_smul_comp_unitCubeRetract {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc 0 1))
    (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1)) :
    IsIterateAdmissibleHomotopy 1 (fun t x ↦ t • (T ∘ unitCubeRetract) x)
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 2) := by
  have hTtilde_cont : Continuous (T ∘ unitCubeRetract) :=
    hcont.comp_continuous continuous_unitCubeRetract unitCubeRetract_mem_Icc
  refine isIterateAdmissibleHomotopy_one_univ_pi_Ioo
    (continuous_fst.smul (hTtilde_cont.comp continuous_snd))
    fun t ht x _ hfix i ↦ ?_
  have hmem : (T ∘ unitCubeRetract) x ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    hmaps (unitCubeRetract_mem_Icc x)
  have hTi₀ : 0 ≤ (T ∘ unitCubeRetract) x i := hmem.1 i
  have hTi₁ : (T ∘ unitCubeRetract) x i ≤ 1 := hmem.2 i
  have hxi : x i = t * (T ∘ unitCubeRetract) x i := by
    simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun hfix i).symm
  have hlo : 0 ≤ x i := hxi ▸ mul_nonneg ht.1 hTi₀
  have hhi : x i ≤ 1 := by nlinarith [ht.1, ht.2, hTi₀, hTi₁, hxi]
  exact ⟨by linarith, by linarith⟩

/-- For any map `T` continuous on `Set.Icc 0 1` and mapping `Set.Icc 0 1` into itself, the clamped
extension `T ∘ unitCubeRetract` has fixed-point index `1` on the open cube `(-1, 2)^n`. -/
theorem fixedPointIndex_comp_unitCubeRetract_univ_pi_Ioo {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Set.Icc 0 1)) (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1)) :
    fixedPointIndex (T ∘ unitCubeRetract) (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 2) = 1 := by
  let H : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ t • (T ∘ unitCubeRetract) x
  let U : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 2
  have hadm : IsIterateAdmissibleHomotopy 1 H U :=
    isIterateAdmissibleHomotopy_smul_comp_unitCubeRetract hcont hmaps
  have hhom := (instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm
  have h0_eq : H 0 = fun _ ↦ 0 := by ext x i; simp [H]
  have h1_eq : H 1 = T ∘ unitCubeRetract := by ext x i; simp [H]
  rw [h0_eq, h1_eq] at hhom
  rw [← hhom]
  exact (instIsFixedPointIndex (X := Fin n → ℝ)).norm
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun _ _ ↦ ⟨by simp, by simp⟩)

/-- If `δ ∈ (0, 1]` and `T` admits no nonzero subsolution `x ≤ T x` in `Set.Icc 0 1` satisfying
`∀ i, x i ≤ δ`, then `T ∘ unitCubeRetract` has fixed-point index `1` on `(-δ, δ)^n`. -/
theorem fixedPointIndex_comp_unitCubeRetract_zero_Ioo {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Set.Icc 0 1)) (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsub : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, x ≠ 0 → (∀ i, x i ≤ δ) → ¬ x ≤ T x) :
    fixedPointIndex (T ∘ unitCubeRetract) (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-δ) δ) = 1 := by
  let Ttilde : (Fin n → ℝ) → (Fin n → ℝ) := T ∘ unitCubeRetract
  let H₀ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ t • Ttilde x
  let U₀ : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-δ) δ
  have hTtilde_cont : Continuous Ttilde :=
    hcont.comp_continuous continuous_unitCubeRetract unitCubeRetract_mem_Icc
  have hH₀_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ H₀ p.1 p.2) :=
    continuous_fst.smul (hTtilde_cont.comp continuous_snd)
  have hadm : IsIterateAdmissibleHomotopy 1 H₀ U₀ :=
    isIterateAdmissibleHomotopy_one_univ_pi_Ioo hH₀_cont fun t ht x hx_box hfix ↦ by
      by_contra hnot_open
      push Not at hnot_open
      obtain ⟨i₀, hi₀⟩ := hnot_open
      have hmem : Ttilde x ∈ Set.Icc (0 : Fin n → ℝ) 1 := hmaps (unitCubeRetract_mem_Icc x)
      have hxi (i : Fin n) : x i = t * Ttilde x i := by
        simpa only [H₀, Pi.smul_apply, smul_eq_mul] using (congrFun hfix i).symm
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · have hx0 : x i₀ = 0 := by simpa using hxi i₀
          rcases lt_or_eq_of_le (hx_box i₀).1 with hlt | heq
          · exact absurd (hi₀ hlt) (by linarith [hx0, hδ₀])
          · linarith
        · exact hpos
      have hx_nonneg (i : Fin n) : 0 ≤ x i :=
        hxi i ▸ mul_nonneg ht_pos.le (show 0 ≤ Ttilde x i from hmem.1 i)
      have hx_Icc : x ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨hx_nonneg, fun i ↦ show x i ≤ 1 from (hx_box i).2.trans hδ₁⟩
      have hx_ne : x ≠ 0 := by
        intro hx0
        have hlt : -δ < x i₀ := by linarith [hx_nonneg i₀, hδ₀]
        have hge : δ ≤ x i₀ := hi₀ hlt
        have hzero : x i₀ = 0 := congrFun hx0 i₀
        linarith
      have hTx_eq : Ttilde x = T x := by
        simp only [Ttilde, Function.comp_apply, unitCubeRetract_eq_self hx_Icc]
      have hx_le_Tx : x ≤ T x := fun i ↦ by
        have h := hxi i
        rw [hTx_eq] at h
        have hTi_nonneg : 0 ≤ T x i := hTx_eq ▸ (show 0 ≤ Ttilde x i from hmem.1 i)
        nlinarith [ht.2]
      exact hsub x hx_Icc hx_ne (fun i ↦ (hx_box i).2) hx_le_Tx
  have hhom := (instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm
  have h0_eq : H₀ 0 = fun _ ↦ 0 := by ext x i; simp [H₀]
  have h1_eq : H₀ 1 = Ttilde := by ext x i; simp [H₀]
  rw [h0_eq, h1_eq] at hhom
  rw [← hhom]
  exact (instIsFixedPointIndex (X := Fin n → ℝ)).norm
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun _ _ ↦ ⟨by simp [hδ₀], by simp [hδ₀]⟩)

/-- If `δ ∈ (0, 1]` and `T` admits no non-unit supersolution `T y ≤ y` in `Set.Icc 0 1`
satisfying `∀ i, 1 - δ ≤ y i`, then `T ∘ unitCubeRetract` has fixed-point index `1` on
`(1 - δ, 1 + δ)^n`. -/
theorem fixedPointIndex_comp_unitCubeRetract_one_Ioo {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Set.Icc 0 1)) (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1))
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsup : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) 1, y ≠ 1 → (∀ i, 1 - δ ≤ y i) → ¬ T y ≤ y) :
    fixedPointIndex (T ∘ unitCubeRetract)
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (1 - δ) (1 + δ)) = 1 := by
  let Ttilde : (Fin n → ℝ) → (Fin n → ℝ) := T ∘ unitCubeRetract
  let H₁ : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t y ↦ (1 - t) • (1 : Fin n → ℝ) + t • Ttilde y
  let U₁ : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (1 - δ) (1 + δ)
  have hTtilde_cont : Continuous Ttilde :=
    hcont.comp_continuous continuous_unitCubeRetract unitCubeRetract_mem_Icc
  have hH₁_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ H₁ p.1 p.2) :=
    ((continuous_const.sub continuous_fst).smul continuous_const).add
      (continuous_fst.smul (hTtilde_cont.comp continuous_snd))
  have hadm : IsIterateAdmissibleHomotopy 1 H₁ U₁ :=
    isIterateAdmissibleHomotopy_one_univ_pi_Ioo hH₁_cont fun t ht y hy_box hfix ↦ by
      by_contra hnot_open
      push Not at hnot_open
      obtain ⟨i₀, hi₀⟩ := hnot_open
      have hmem : Ttilde y ∈ Set.Icc (0 : Fin n → ℝ) 1 := hmaps (unitCubeRetract_mem_Icc y)
      have hyi (i : Fin n) : 1 - y i = t * (1 - Ttilde y i) := by
        have h := congrFun hfix i
        simp only [H₁, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at h
        linarith
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · have hy1 : y i₀ = 1 := by linarith [hyi i₀]
          rcases lt_or_eq_of_le (hy_box i₀).1 with hlt | heq
          · exact absurd (hi₀ hlt) (by linarith [hy1, hδ₀])
          · linarith
        · exact hpos
      have hy_le_one (i : Fin n) : y i ≤ 1 := by
        have hTi_le : Ttilde y i ≤ 1 := hmem.2 i
        have hnonneg : 0 ≤ t * (1 - Ttilde y i) := mul_nonneg ht_pos.le (sub_nonneg.mpr hTi_le)
        linarith [hyi i]
      have hy_Icc : y ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨fun i ↦ show 0 ≤ y i from (sub_nonneg.mpr hδ₁).trans (hy_box i).1, hy_le_one⟩
      have hy_ne : y ≠ 1 := by
        intro hy1
        have hyi₀ : y i₀ = 1 := congrFun hy1 i₀
        have hlt : 1 - δ < y i₀ := by linarith
        have hge : 1 + δ ≤ y i₀ := hi₀ hlt
        linarith
      have hTy_eq : Ttilde y = T y := by
        simp only [Ttilde, Function.comp_apply, unitCubeRetract_eq_self hy_Icc]
      have hTy_le_y : T y ≤ y := fun i ↦ by
        have h := hyi i
        rw [hTy_eq] at h
        have hTi_le : T y i ≤ 1 := hTy_eq ▸ (show Ttilde y i ≤ 1 from hmem.2 i)
        nlinarith [ht.2]
      exact hsup y hy_Icc hy_ne (fun i ↦ (hy_box i).1) hTy_le_y
  have hhom := (instIsFixedPointIndex (X := Fin n → ℝ)).homotopy hadm
  have h0_eq : H₁ 0 = fun _ ↦ 1 := by ext y i; simp [H₁]
  have h1_eq : H₁ 1 = Ttilde := by ext y i; simp [H₁]
  rw [h0_eq, h1_eq] at hhom
  rw [← hhom]
  exact (instIsFixedPointIndex (X := Fin n → ℝ)).norm
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun _ _ ↦ ⟨by simp [hδ₀], by simp [hδ₀]⟩)

/-- Subsolution and supersolution dichotomy near the unit-cube endpoints: for `1 ≤ n` and any
continuous self-map `T` of `Set.Icc (0 : Fin n → ℝ) 1` whose fixed points in `Set.Icc 0 1` lie in
`{0, 1}`, either arbitrarily small nonzero subsolutions `x ≤ T x` exist near `0` in `Set.Icc 0 1`,
or arbitrarily close non-unit supersolutions `T y ≤ y` exist near `1` in `Set.Icc 0 1`. -/
theorem exists_subsolution_near_zero_or_supersolution_near_one {n : ℕ} (hn : 1 ≤ n)
    {T : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn T (Set.Icc 0 1))
    (hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1))
    (hfix : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, Function.IsFixedPt T x → x = 0 ∨ x = 1) :
    (∀ δ > 0, ∃ x ∈ Set.Icc (0 : Fin n → ℝ) 1, x ≠ 0 ∧ (∀ i, x i ≤ δ) ∧ x ≤ T x) ∨
    (∀ δ > 0, ∃ y ∈ Set.Icc (0 : Fin n → ℝ) 1, y ≠ 1 ∧ (∀ i, 1 - δ ≤ y i) ∧ T y ≤ y) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨δ₀, hδ₀_pos, hno_sub⟩, ⟨δ₁, hδ₁_pos, hno_sup⟩⟩
  let δ : ℝ := min (min δ₀ δ₁) (1 / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by norm_num)
  have hδ_le_third : δ ≤ 1 / 3 := min_le_right _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_third.trans (by norm_num)
  have hδ_le₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  let Ttilde : (Fin n → ℝ) → (Fin n → ℝ) := T ∘ unitCubeRetract
  let Ubig : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-1 : ℝ) 2
  let U₀ : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (-δ) δ
  let U₁ : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioo (1 - δ) (1 + δ)
  have hadm_big : IsIterateAdmissiblePair 1 Ttilde Ubig := by
    simpa only [one_smul] using
      (isIterateAdmissibleHomotopy_smul_comp_unitCubeRetract hcont hmaps).at_one
  have hdisj : Disjoint U₀ U₁ := by
    refine Set.disjoint_left.mpr fun x hx₀ hx₁ ↦ ?_
    let i₀ : Fin n := ⟨0, hn⟩
    have h₀ := hx₀ i₀ trivial
    have h₁ := hx₁ i₀ trivial
    simp only [Set.mem_Ioo] at h₀ h₁
    linarith
  have hcov : iterateFixedLocus 1 Ttilde Ubig ⊆ U₀ ∪ U₁ := by
    intro x hx
    rcases (mem_iterateFixedLocus 1 Ttilde Ubig x).mp hx with ⟨hx_fix, -⟩
    rw [Function.iterate_one] at hx_fix
    have hx_mem : x ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
      hx_fix ▸ hmaps (unitCubeRetract_mem_Icc x)
    have hx_T : Function.IsFixedPt T x := by
      rw [Function.IsFixedPt]
      simpa only [Ttilde, Function.comp_apply, unitCubeRetract_eq_self hx_mem] using hx_fix
    rcases hfix x hx_mem hx_T with rfl | rfl
    · exact Or.inl fun _ _ ↦ ⟨by simp [hδ_pos], by simp [hδ_pos]⟩
    · exact Or.inr fun _ _ ↦ ⟨by simp [hδ_pos], by simp [hδ_pos]⟩
  have hadd := (instIsFixedPointIndex (X := Fin n → ℝ)).additivity_of_iterateFixedLocus_subset
    hadm_big
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    (fun x hx i hi ↦ ⟨by linarith [(hx i hi).1], by linarith [(hx i hi).2]⟩)
    (fun x hx i hi ↦ ⟨by linarith [(hx i hi).1], by linarith [(hx i hi).2]⟩)
    hdisj hcov
  have hind_big : fixedPointIndex Ttilde Ubig = 1 :=
    fixedPointIndex_comp_unitCubeRetract_univ_pi_Ioo hcont hmaps
  have hind_0 : fixedPointIndex Ttilde U₀ = 1 :=
    fixedPointIndex_comp_unitCubeRetract_zero_Ioo hcont hmaps hδ_pos hδ_le_one
      fun x hx hx_ne hx_le ↦ hno_sub x hx hx_ne fun i ↦ (hx_le i).trans hδ_le₀
  have hind_1 : fixedPointIndex Ttilde U₁ = 1 :=
    fixedPointIndex_comp_unitCubeRetract_one_Ioo hcont hmaps hδ_pos hδ_le_one
      fun y hy hy_ne hy_ge ↦ hno_sup y hy hy_ne
        fun i ↦ (sub_le_sub_left hδ_le₁ 1).trans (hy_ge i)
  rw [hind_big, hind_0, hind_1] at hadd
  norm_num at hadd

end SubsolutionSupersolutionIndex

/-! ### 2. Unit-Cube and Generalized-Quadrant Dancer–Hess Basin Dichotomies -/

section DancerHessDichotomy

private lemma isFixedPt_of_tendsto_iterate_Icc {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Set.Icc 0 1)) {x p : Fin n → ℝ}
    (hmem : ∀ k, T^[k] x ∈ Set.Icc (0 : Fin n → ℝ) 1) (hp : p ∈ Set.Icc (0 : Fin n → ℝ) 1)
    (htend : Filter.Tendsto (fun k ↦ T^[k] x) Filter.atTop (nhds p)) :
    Function.IsFixedPt T p := by
  have hwithin : Filter.Tendsto (fun k ↦ T^[k] x) Filter.atTop (nhdsWithin p (Set.Icc 0 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hmem)
  have hT : Filter.Tendsto (fun k ↦ T (T^[k] x)) Filter.atTop (nhds (T p)) :=
    (hcont p hp).tendsto.comp hwithin
  have hshift : Filter.Tendsto (fun k ↦ T (T^[k] x)) Filter.atTop (nhds p) := by
    simpa only [Function.iterate_succ_apply'] using (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  exact tendsto_nhds_unique hT hshift

/-- Dancer–Hess basin dichotomy on the unit cube: if `T : (Fin n → ℝ) → (Fin n → ℝ)` is continuous
and coordinatewise monotone on `Set.Icc 0 1`, fixes `0` and `1`, and has no other fixed points in
`Set.Icc 0 1`, then the open unit cube `{z | ∀ i, 0 < z i ∧ z i < 1}` is contained either in
`discreteBasin T 0` or in `discreteBasin T 1`. -/
theorem openUnitCube_subset_discreteBasin_or {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn T (Set.Icc 0 1)) (hmono : MonotoneOn T (Set.Icc 0 1))
    (h0 : Function.IsFixedPt T 0) (h1 : Function.IsFixedPt T 1)
    (hfix : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, Function.IsFixedPt T x → x = 0 ∨ x = 1) :
    {z : Fin n → ℝ | ∀ i, 0 < z i ∧ z i < 1} ⊆ discreteBasin T 0 ∨
      {z : Fin n → ℝ | ∀ i, 0 < z i ∧ z i < 1} ⊆ discreteBasin T 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Or.inl fun z _ ↦ ?_
    rw [Subsingleton.elim z 0]
    exact mem_discreteBasin_of_isFixedPt h0
  · have h0_mem : (0 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨le_rfl, fun _ ↦ zero_le_one⟩
    have h1_mem : (1 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
    have hmaps : Set.MapsTo T (Set.Icc 0 1) (Set.Icc 0 1) := fun x hx ↦
      ⟨h0.eq ▸ hmono h0_mem hx hx.1, h1.eq ▸ hmono hx h1_mem hx.2⟩
    have hmono_iter : ∀ k : ℕ, MonotoneOn (T^[k]) (Set.Icc 0 1) := fun k ↦ by
      induction k with
      | zero => intro x _ y _ hxy; exact hxy
      | succ k ih =>
        intro x hx y hy hxy
        simp only [Function.iterate_succ_apply']
        exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rcases exists_subsolution_near_zero_or_supersolution_near_one hn hcont hmaps hfix with
      hsub_all | hsup_all
    · refine Or.inr fun z hz ↦ ?_
      have hz_mem : z ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨fun i ↦ (hz i).1.le, fun i ↦ (hz i).2.le⟩
      let δ : ℝ := Finset.univ.inf' hne z
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ (hz i).1
      obtain ⟨x, hx_mem, hx_ne, hx_le_δ, hx_sub⟩ := hsub_all δ hδ_pos
      have hxz : x ≤ z := fun i ↦ (hx_le_δ i).trans (Finset.inf'_le z (Finset.mem_univ i))
      have hx_iter_mem : ∀ k, T^[k] x ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        fun k ↦ hmaps.iterate k hx_mem
      have hx_mono : Monotone (fun k ↦ T^[k] x) :=
        monotone_nat_of_le_succ fun k ↦ by
          simpa only [Function.iterate_succ_apply] using
            hmono_iter k hx_mem (hmaps hx_mem) hx_sub
      let q : Fin n → ℝ := fun i ↦ ⨆ k : ℕ, T^[k] x i
      have hx_tend : Filter.Tendsto (fun k ↦ T^[k] x) Filter.atTop (nhds q) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciSup (fun k m hkm ↦ hx_mono hkm i)
          ⟨1, by rintro y ⟨k, rfl⟩; exact (hx_iter_mem k).2 i⟩
      have hq_mem : q ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        isClosed_Icc.mem_of_tendsto hx_tend (Filter.Eventually.of_forall hx_iter_mem)
      have hx_le_q : x ≤ q := fun i ↦
        ge_of_tendsto ((tendsto_pi_nhds.mp hx_tend) i)
          (Filter.Eventually.of_forall fun k ↦ hx_mono (Nat.zero_le k) i)
      have hq_ne_zero : q ≠ 0 := fun hq0 ↦ hx_ne (le_antisymm (hq0 ▸ hx_le_q) hx_mem.1)
      have hq_fix : Function.IsFixedPt T q :=
        isFixedPt_of_tendsto_iterate_Icc hcont hx_iter_mem hq_mem hx_tend
      have hq_one : q = 1 := (hfix q hq_mem hq_fix).resolve_left hq_ne_zero
      rw [mem_discreteBasin_iff]
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hx_tend_one : Filter.Tendsto (fun k ↦ T^[k] x i) Filter.atTop (nhds 1) := by
        simpa only [hq_one, Pi.one_apply] using (tendsto_pi_nhds.mp hx_tend) i
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hx_tend_one tendsto_const_nhds
        (fun k ↦ hmono_iter k hx_mem hz_mem hxz i)
        (fun k ↦ (hmaps.iterate k hz_mem).2 i)
    · refine Or.inl fun z hz ↦ ?_
      have hz_mem : z ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        ⟨fun i ↦ (hz i).1.le, fun i ↦ (hz i).2.le⟩
      let δ : ℝ := Finset.univ.inf' hne fun i ↦ 1 - z i
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ sub_pos.mpr (hz i).2
      obtain ⟨y, hy_mem, hy_ne, hy_ge_δ, hy_sup⟩ := hsup_all δ hδ_pos
      have hzy : z ≤ y := fun i ↦ by
        have hδi : δ ≤ 1 - z i := Finset.inf'_le (fun j ↦ 1 - z j) (Finset.mem_univ i)
        linarith [hy_ge_δ i]
      have hy_iter_mem : ∀ k, T^[k] y ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        fun k ↦ hmaps.iterate k hy_mem
      have hy_anti : Antitone (fun k ↦ T^[k] y) :=
        antitone_nat_of_succ_le fun k ↦ by
          simpa only [Function.iterate_succ_apply] using
            hmono_iter k (hmaps hy_mem) hy_mem hy_sup
      let p : Fin n → ℝ := fun i ↦ ⨅ k : ℕ, T^[k] y i
      have hy_tend : Filter.Tendsto (fun k ↦ T^[k] y) Filter.atTop (nhds p) :=
        tendsto_pi_nhds.mpr fun i ↦ tendsto_atTop_ciInf (fun k m hkm ↦ hy_anti hkm i)
          ⟨0, by rintro w ⟨k, rfl⟩; exact (hy_iter_mem k).1 i⟩
      have hp_mem : p ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
        isClosed_Icc.mem_of_tendsto hy_tend (Filter.Eventually.of_forall hy_iter_mem)
      have hp_le_y : p ≤ y := fun i ↦
        le_of_tendsto ((tendsto_pi_nhds.mp hy_tend) i)
          (Filter.Eventually.of_forall fun k ↦ hy_anti (Nat.zero_le k) i)
      have hp_ne_one : p ≠ 1 := fun hp1 ↦ hy_ne (le_antisymm hy_mem.2 (hp1 ▸ hp_le_y))
      have hp_fix : Function.IsFixedPt T p :=
        isFixedPt_of_tendsto_iterate_Icc hcont hy_iter_mem hp_mem hy_tend
      have hp_zero : p = 0 := (hfix p hp_mem hp_fix).resolve_right hp_ne_one
      rw [mem_discreteBasin_iff]
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have hy_tend_zero : Filter.Tendsto (fun k ↦ T^[k] y i) Filter.atTop (nhds 0) := by
        simpa only [hp_zero, Pi.zero_apply] using (tendsto_pi_nhds.mp hy_tend) i
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hy_tend_zero
        (fun k ↦ (hmaps.iterate k hz_mem).1 i)
        (fun k ↦ hmono_iter k hz_mem hy_mem hzy i)

/-- Generalized-quadrant Dancer–Hess order-interval dichotomy: if `OrthantLE σ z₁ z₂` and `W` is
continuous and `σ`-order-preserving on `orthantInterval σ z₁ z₂`, fixes `z₁` and `z₂`, and admits
no other fixed points in `orthantInterval σ z₁ z₂`, then `interior (orthantInterval σ z₁ z₂)` is
contained either in `discreteBasin W z₁` or in `discreteBasin W z₂`. -/
theorem interior_orthantInterval_subset_discreteBasin_or {n : ℕ} (σ : Fin n → Bool)
    {z₁ z₂ : Fin n → ℝ} (hle : OrthantLE σ z₁ z₂) {W : (Fin n → ℝ) → (Fin n → ℝ)}
    (hcont : ContinuousOn W (orthantInterval σ z₁ z₂))
    (hmono : IsOrthantMonotoneOn σ W (orthantInterval σ z₁ z₂))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ orthantInterval σ z₁ z₂, Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    interior (orthantInterval σ z₁ z₂) ⊆ discreteBasin W z₁ ∨
      interior (orthantInterval σ z₁ z₂) ⊆ discreteBasin W z₂ := by
  by_cases hne : (interior (orthantInterval σ z₁ z₂)).Nonempty
  · have hstrong : OrthantStrongLT σ z₁ z₂ := interior_orthantInterval_nonempty_iff.mp hne
    have hmapsW : Set.MapsTo W (orthantInterval σ z₁ z₂) (orthantInterval σ z₁ z₂) :=
      hmono.mapsTo_orthantInterval hle Set.Subset.rfl hz₁ hz₂
    let Φ := orthantCubeHomeomorph hstrong
    let T : (Fin n → ℝ) → (Fin n → ℝ) := fun u ↦ Φ.symm (W (Φ (unitCubeRetract u)))
    have hΦ_maps : Set.MapsTo Φ (Set.Icc 0 1) (orthantInterval σ z₁ z₂) := by
      rw [← orthantCubeHomeomorph_image_Icc hstrong]
      exact Set.mapsTo_image Φ (Set.Icc 0 1)
    have hT_mem : ∀ u, T u ∈ Set.Icc (0 : Fin n → ℝ) 1 := fun u ↦ by
      have hW_mem : W (Φ (unitCubeRetract u)) ∈ orthantInterval σ z₁ z₂ :=
        hmapsW (hΦ_maps (unitCubeRetract_mem_Icc u))
      rw [← orthantCubeHomeomorph_image_Icc hstrong] at hW_mem
      rcases hW_mem with ⟨v, hv, hv_eq⟩
      have hTu : T u = v := by
        change Φ.symm (W (Φ (unitCubeRetract u))) = v
        rw [← hv_eq, Φ.symm_apply_apply]
      exact hTu ▸ hv
    have hT_cont : ContinuousOn T (Set.Icc 0 1) :=
      (Φ.symm.continuous.comp_continuousOn
        (hcont.comp (Φ.continuous.comp continuous_unitCubeRetract).continuousOn
          fun u _ ↦ hΦ_maps (unitCubeRetract_mem_Icc u)))
    have hT_mono : MonotoneOn T (Set.Icc 0 1) := fun u hu v hv huv ↦ by
      rw [← orthantLE_orthantCubeHomeomorph_iff hstrong]
      have hTu : orthantCubeHomeomorph hstrong (T u) = W (Φ u) := by
        change Φ (Φ.symm (W (Φ (unitCubeRetract u)))) = W (Φ u)
        rw [Φ.apply_symm_apply, unitCubeRetract_eq_self hu]
      have hTv : orthantCubeHomeomorph hstrong (T v) = W (Φ v) := by
        change Φ (Φ.symm (W (Φ (unitCubeRetract v)))) = W (Φ v)
        rw [Φ.apply_symm_apply, unitCubeRetract_eq_self hv]
      rw [hTu, hTv]
      exact hmono (hΦ_maps hu) (hΦ_maps hv) ((orthantLE_orthantCubeHomeomorph_iff hstrong).mpr huv)
    have h0_mem : (0 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨le_rfl, fun _ ↦ zero_le_one⟩
    have h1_mem : (1 : Fin n → ℝ) ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
    have hT_0 : Function.IsFixedPt T 0 := by
      change Φ.symm (W (Φ (unitCubeRetract 0))) = 0
      rw [unitCubeRetract_eq_self h0_mem, orthantCubeHomeomorph_zero hstrong, hz₁.eq,
        ← orthantCubeHomeomorph_zero hstrong, Φ.symm_apply_apply]
    have hT_1 : Function.IsFixedPt T 1 := by
      change Φ.symm (W (Φ (unitCubeRetract 1))) = 1
      rw [unitCubeRetract_eq_self h1_mem, orthantCubeHomeomorph_one hstrong, hz₂.eq,
        ← orthantCubeHomeomorph_one hstrong, Φ.symm_apply_apply]
    have hT_fix : ∀ u ∈ Set.Icc (0 : Fin n → ℝ) 1, Function.IsFixedPt T u → u = 0 ∨ u = 1 :=
      fun u hu hufix ↦ by
        have hWu : Function.IsFixedPt W (Φ u) := by
          rw [Function.IsFixedPt]
          have h := congrArg Φ hufix.eq
          simpa only [T, Φ.apply_symm_apply, unitCubeRetract_eq_self hu] using h
        rcases hfix (Φ u) (hΦ_maps hu) hWu with h1 | h2
        · left
          apply Φ.injective
          rw [h1, orthantCubeHomeomorph_zero hstrong]
        · right
          apply Φ.injective
          rw [h2, orthantCubeHomeomorph_one hstrong]
    have hiter_conj : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : Fin n → ℝ) 1,
        T^[k] u ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧ W^[k] (Φ u) = Φ (T^[k] u) := fun k ↦ by
      induction k with
      | zero => intro u hu; exact ⟨hu, rfl⟩
      | succ k ih =>
        intro u hu
        rcases ih u hu with ⟨hTk_mem, hTk_eq⟩
        refine ⟨by rw [Function.iterate_succ_apply']; exact hT_mem (T^[k] u), ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hTk_eq]
        change W (Φ (T^[k] u)) = Φ (Φ.symm (W (Φ (unitCubeRetract (T^[k] u)))))
        rw [Φ.apply_symm_apply, unitCubeRetract_eq_self hTk_mem]
    have hpush {u₀ : Fin n → ℝ} {zStar : Fin n → ℝ} (hΦu₀ : Φ u₀ = zStar)
        (hsub : {u : Fin n → ℝ | ∀ i, 0 < u i ∧ u i < 1} ⊆ discreteBasin T u₀) :
        interior (orthantInterval σ z₁ z₂) ⊆ discreteBasin W zStar := by
      rw [← orthantCubeHomeomorph_image_openCube hstrong]
      rintro _ ⟨u, hu, rfl⟩
      have hu_Icc : u ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun i ↦ (hu i).1.le, fun i ↦ (hu i).2.le⟩
      have hu_basin : Filter.Tendsto (fun k ↦ T^[k] u) Filter.atTop (nhds u₀) :=
        mem_discreteBasin_iff.mp (hsub hu)
      rw [mem_discreteBasin_iff]
      have hiter : (fun k ↦ W^[k] (Φ u)) = fun k ↦ Φ (T^[k] u) :=
        funext fun k ↦ (hiter_conj k u hu_Icc).2
      rw [hiter, ← hΦu₀]
      exact (Φ.continuous.tendsto u₀).comp hu_basin
    exact (openUnitCube_subset_discreteBasin_or hT_cont hT_mono hT_0 hT_1 hT_fix).imp
      (hpush (orthantCubeHomeomorph_zero hstrong))
      (hpush (orthantCubeHomeomorph_one hstrong))
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.empty_subset _)

end DancerHessDichotomy

/-! ### 3. Planar Cooperative and Competitive Basin Dichotomies -/

section PlanarDancerHess

private lemma interior_planar_subset_discreteBasin_or {σ : Fin 2 → Bool} {z₁ z₂ : ℝ × ℝ}
    {S : Set (ℝ × ℝ)}
    (himg : planarVecEquiv '' orthantInterval σ (planarVecEquiv.symm z₁)
      (planarVecEquiv.symm z₂) = S)
    (hle : OrthantLE σ (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂))
    {W : ℝ × ℝ → ℝ × ℝ} (hcont : ContinuousOn W S)
    (hmono : IsOrthantMonotoneOn σ (planarVecEquiv.symm ∘ W ∘ planarVecEquiv)
      (orthantInterval σ (planarVecEquiv.symm z₁) (planarVecEquiv.symm z₂)))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ S, Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    interior S ⊆ discreteBasin W z₁ ∨ interior S ⊆ discreteBasin W z₂ := by
  let v₁ : Fin 2 → ℝ := planarVecEquiv.symm z₁
  let v₂ : Fin 2 → ℝ := planarVecEquiv.symm z₂
  let WVec : (Fin 2 → ℝ) → (Fin 2 → ℝ) := planarVecEquiv.symm ∘ W ∘ planarVecEquiv
  have hmaps_to_S : Set.MapsTo planarVecEquiv (orthantInterval σ v₁ v₂) S :=
    himg ▸ Set.mapsTo_image planarVecEquiv (orthantInterval σ v₁ v₂)
  have hcontVec : ContinuousOn WVec (orthantInterval σ v₁ v₂) :=
    planarVecEquiv.symm.continuous.comp_continuousOn
      (hcont.comp planarVecEquiv.continuous.continuousOn hmaps_to_S)
  have hv₁_fix : Function.IsFixedPt WVec v₁ := by
    change planarVecEquiv.symm (W (planarVecEquiv (planarVecEquiv.symm z₁))) =
      planarVecEquiv.symm z₁
    rw [planarVecEquiv.apply_symm_apply, hz₁.eq]
  have hv₂_fix : Function.IsFixedPt WVec v₂ := by
    change planarVecEquiv.symm (W (planarVecEquiv (planarVecEquiv.symm z₂))) =
      planarVecEquiv.symm z₂
    rw [planarVecEquiv.apply_symm_apply, hz₂.eq]
  have hfixVec : ∀ v ∈ orthantInterval σ v₁ v₂, Function.IsFixedPt WVec v → v = v₁ ∨ v = v₂ :=
    fun v hv hvfix ↦ by
      have hWv : Function.IsFixedPt W (planarVecEquiv v) := by
        rw [Function.IsFixedPt]
        simpa only [WVec, Function.comp_apply, planarVecEquiv.apply_symm_apply] using
          congrArg planarVecEquiv hvfix.eq
      rcases hfix (planarVecEquiv v) (hmaps_to_S hv) hWv with h1 | h2
      · exact Or.inl (planarVecEquiv.injective (by simp [v₁, h1]))
      · exact Or.inr (planarVecEquiv.injective (by simp [v₂, h2]))
  have hsemiconj : Function.Semiconj planarVecEquiv WVec W := fun v ↦ by
    simp only [WVec, Function.comp_apply, planarVecEquiv.apply_symm_apply]
  have hpush {vStar : Fin 2 → ℝ} {zStar : ℝ × ℝ} (hvz : planarVecEquiv vStar = zStar)
      (hsub : interior (orthantInterval σ v₁ v₂) ⊆ discreteBasin WVec vStar) :
      interior S ⊆ discreteBasin W zStar := by
    rw [← himg, ← planarVecEquiv.image_interior]
    rintro _ ⟨v, hv, rfl⟩
    have hv_basin : Filter.Tendsto (fun k ↦ WVec^[k] v) Filter.atTop (nhds vStar) :=
      mem_discreteBasin_iff.mp (hsub hv)
    rw [mem_discreteBasin_iff]
    have hiter : (fun k ↦ W^[k] (planarVecEquiv v)) = fun k ↦ planarVecEquiv (WVec^[k] v) :=
      funext fun k ↦ (hsemiconj.iterate_right k v).symm
    rw [hiter, ← hvz]
    exact (planarVecEquiv.continuous.tendsto vStar).comp hv_basin
  exact (interior_orthantInterval_subset_discreteBasin_or σ hle hcontVec hmono hv₁_fix hv₂_fix
    hfixVec).imp (hpush (planarVecEquiv.apply_symm_apply z₁))
      (hpush (planarVecEquiv.apply_symm_apply z₂))

/-- Planar cooperative Dancer–Hess dichotomy on `northEastInterval z₁ z₂`: if `NorthEastLE z₁ z₂`
and `W : ℝ × ℝ → ℝ × ℝ` is continuous and cooperative on `northEastInterval z₁ z₂`, fixes `z₁` and
`z₂`, and has no other fixed points in `northEastInterval z₁ z₂`, then
`interior (northEastInterval z₁ z₂)` lies either in `discreteBasin W z₁` or in
`discreteBasin W z₂`. -/
theorem interior_northEastInterval_subset_discreteBasin_or {z₁ z₂ : ℝ × ℝ}
    (hle : NorthEastLE z₁ z₂) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (northEastInterval z₁ z₂))
    (hcoop : IsCooperativeOn W (northEastInterval z₁ z₂))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ northEastInterval z₁ z₂, Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    interior (northEastInterval z₁ z₂) ⊆ discreteBasin W z₁ ∨
      interior (northEastInterval z₁ z₂) ⊆ discreteBasin W z₂ := by
  have himg : planarVecEquiv '' orthantInterval (fun _ ↦ true) (planarVecEquiv.symm z₁)
      (planarVecEquiv.symm z₂) = northEastInterval z₁ z₂ := by
    rw [planarVecEquiv_image_orthantInterval_true, planarVecEquiv.apply_symm_apply,
      planarVecEquiv.apply_symm_apply]
  refine interior_planar_subset_discreteBasin_or himg (northEastLE_iff_orthantLE_true.mp hle)
    hcont ?_ hz₁ hz₂ hfix
  rw [isOrthantMonotoneOn_iff]
  intro u₁ hu₁ u₂ hu₂ hule
  have hp₁ : planarVecEquiv u₁ ∈ northEastInterval z₁ z₂ := himg ▸ Set.mem_image_of_mem _ hu₁
  have hp₂ : planarVecEquiv u₂ ∈ northEastInterval z₁ z₂ := himg ▸ Set.mem_image_of_mem _ hu₂
  exact northEastLE_iff_orthantLE_true.mp
    (isCooperativeOn_iff.mp hcoop hp₁ hp₂ (orthantLE_true_iff_northEastLE.mp hule))

/-- Planar cooperative Dancer–Hess dichotomy in explicit Cartesian rectangle coordinates: if
`NorthEastLE z₁ z₂` and `W` is continuous and cooperative on
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2` with fixed points only at `z₁` and `z₂`, then the open
rectangle `Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2` lies either in `discreteBasin W z₁` or in
`discreteBasin W z₂`. -/
theorem Ioo_prod_subset_discreteBasin_or_of_isCooperativeOn {z₁ z₂ : ℝ × ℝ}
    (hle : NorthEastLE z₁ z₂) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2))
    (hcoop : IsCooperativeOn W (Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₁.2 z₂.2,
      Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2 ⊆ discreteBasin W z₁ ∨
      Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₁.2 z₂.2 ⊆ discreteBasin W z₂ := by
  rw [← northEastInterval_eq_prod] at hcont hcoop hfix
  simpa only [interior_northEastInterval_eq_prod] using
    interior_northEastInterval_subset_discreteBasin_or hle hcont hcoop hz₁ hz₂ hfix

/-- Planar competitive Dancer–Hess dichotomy on `southEastInterval z₁ z₂`: if `SouthEastLE z₁ z₂`
and `W : ℝ × ℝ → ℝ × ℝ` is continuous and competitive on `southEastInterval z₁ z₂`, fixes `z₁` and
`z₂`, and has no other fixed points in `southEastInterval z₁ z₂`, then
`interior (southEastInterval z₁ z₂)` lies either in `discreteBasin W z₁` or in
`discreteBasin W z₂`. -/
theorem interior_southEastInterval_subset_discreteBasin_or {z₁ z₂ : ℝ × ℝ}
    (hle : SouthEastLE z₁ z₂) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (southEastInterval z₁ z₂))
    (hcomp : IsCompetitiveOn W (southEastInterval z₁ z₂))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ southEastInterval z₁ z₂, Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    interior (southEastInterval z₁ z₂) ⊆ discreteBasin W z₁ ∨
      interior (southEastInterval z₁ z₂) ⊆ discreteBasin W z₂ := by
  have himg : planarVecEquiv '' orthantInterval ![true, false] (planarVecEquiv.symm z₁)
      (planarVecEquiv.symm z₂) = southEastInterval z₁ z₂ := by
    rw [planarVecEquiv_image_orthantInterval_true_false, planarVecEquiv.apply_symm_apply,
      planarVecEquiv.apply_symm_apply]
  refine interior_planar_subset_discreteBasin_or himg
    (southEastLE_iff_orthantLE_true_false.mp hle) hcont ?_ hz₁ hz₂ hfix
  rw [isOrthantMonotoneOn_iff]
  intro u₁ hu₁ u₂ hu₂ hule
  have hp₁ : planarVecEquiv u₁ ∈ southEastInterval z₁ z₂ := himg ▸ Set.mem_image_of_mem _ hu₁
  have hp₂ : planarVecEquiv u₂ ∈ southEastInterval z₁ z₂ := himg ▸ Set.mem_image_of_mem _ hu₂
  exact southEastLE_iff_orthantLE_true_false.mp
    (isCompetitiveOn_iff.mp hcomp hp₁ hp₂ (orthantLE_true_false_iff_southEastLE.mp hule))

/-- Planar competitive Dancer–Hess dichotomy in explicit Cartesian rectangle coordinates: if
`SouthEastLE z₁ z₂` and `W` is continuous and competitive on
`Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2` with fixed points only at `z₁` and `z₂`, then the open
rectangle `Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2` lies either in `discreteBasin W z₁` or in
`discreteBasin W z₂`. -/
theorem Ioo_prod_subset_discreteBasin_or_of_isCompetitiveOn {z₁ z₂ : ℝ × ℝ}
    (hle : SouthEastLE z₁ z₂) {W : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn W (Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2))
    (hcomp : IsCompetitiveOn W (Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2))
    (hz₁ : Function.IsFixedPt W z₁) (hz₂ : Function.IsFixedPt W z₂)
    (hfix : ∀ z ∈ Set.Icc z₁.1 z₂.1 ×ˢ Set.Icc z₂.2 z₁.2,
      Function.IsFixedPt W z → z = z₁ ∨ z = z₂) :
    Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2 ⊆ discreteBasin W z₁ ∨
      Set.Ioo z₁.1 z₂.1 ×ˢ Set.Ioo z₂.2 z₁.2 ⊆ discreteBasin W z₂ := by
  rw [← southEastInterval_eq_prod] at hcont hcomp hfix
  simpa only [interior_southEastInterval_eq_prod] using
    interior_southEastInterval_subset_discreteBasin_or hle hcont hcomp hz₁ hz₂ hfix

end PlanarDancerHess

/-! ### 4. Sharpness Counterexamples on the Planar Unit Square -/

section SharpnessCounterexamples

/-- Sharpness of excluding interior fixed points in the Dancer–Hess dichotomy: there exists a
continuous cooperative self-map `W` of `Set.Icc 0 1 ×ˢ Set.Icc 0 1` fixing `(0, 0)`, `(1/2, 1/2)`,
and `(1, 1)` such that `(1/4, 1/4) ∈ discreteBasin W (0, 0)` and
`(3/4, 3/4) ∈ discreteBasin W (1, 1)`, so the open square `Set.Ioo 0 1 ×ˢ Set.Ioo 0 1` lies in
neither endpoint basin. -/
theorem exists_isCooperativeOn_unitSquare_three_fixedPts_split_interior :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Function.IsFixedPt W (0, 0) ∧
      Function.IsFixedPt W (1 / 2, 1 / 2) ∧
      Function.IsFixedPt W (1, 1) ∧
      (1 / 4, 1 / 4) ∈ discreteBasin W (0, 0) ∧
      (3 / 4, 3 / 4) ∈ discreteBasin W (1, 1) ∧
      ¬ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ discreteBasin W (0, 0)) ∧
      ¬ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ discreteBasin W (1, 1)) := by
  let g₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 1 - 2 * (1 - t) ^ 2 else 1
  let g₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 2 * t ^ 2 else g₂ t
  let f : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else g₁ t
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (f z.1, f z.2)
  have hg₂_cont : Continuous g₂ :=
    Continuous.if_le (continuous_const.sub (continuous_const.mul
      ((continuous_const.sub continuous_id).pow 2))) continuous_const continuous_id continuous_const
      fun t ht ↦ by rw [ht]; norm_num
  have hg₁_cont : Continuous g₁ :=
    Continuous.if_le (continuous_const.mul (continuous_id.pow 2)) hg₂_cont
      continuous_id continuous_const fun t ht ↦ by simp [g₂, ht]; norm_num
  have hf_cont : Continuous f :=
    Continuous.if_le continuous_const hg₁_cont continuous_id continuous_const
      fun t ht ↦ by simp [g₁, ht]
  have hf_mono : Monotone f := fun a b hab ↦ by
    dsimp only [f, g₁, g₂]; split_ifs <;> nlinarith
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_half : f (1 / 2) = 1 / 2 := by norm_num [f, g₁]
  have hf_one : f 1 = 1 := by norm_num [f, g₁, g₂]
  have hiter : ∀ k (x y : ℝ), W^[k] (x, y) = (f^[k] x, f^[k] y) := fun k x y ↦ by
    induction k generalizing x y with
    | zero => rfl
    | succ k ih => simpa only [Function.iterate_succ_apply] using ih (f x) (f y)
  have hf_quarter : ∀ k : ℕ,
      0 ≤ f^[k] (1 / 4) ∧ f^[k] (1 / 4) ≤ 1 / 4 ∧ f^[k] (1 / 4) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases ih with ⟨h0, hhi, hpow⟩
      simp only [Function.iterate_succ_apply']
      have hval : f (f^[k] (1 / 4)) = 2 * (f^[k] (1 / 4)) ^ 2 := by
        dsimp only [f, g₁]; split_ifs with hle0 hle_half
        · rw [le_antisymm hle0 h0]; norm_num
        · rfl
        · linarith
      rw [hval]
      refine ⟨by positivity, by nlinarith, ?_⟩
      calc
        2 * (f^[k] (1 / 4)) ^ 2 ≤ (1 / 2) * f^[k] (1 / 4) := by nlinarith
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hf_three_quarter : ∀ k : ℕ, 3 / 4 ≤ f^[k] (3 / 4) ∧ f^[k] (3 / 4) ≤ 1 ∧
      1 - f^[k] (3 / 4) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases ih with ⟨hlo, h1, hpow⟩
      simp only [Function.iterate_succ_apply']
      have hval : f (f^[k] (3 / 4)) = 1 - 2 * (1 - f^[k] (3 / 4)) ^ 2 := by
        dsimp only [f, g₁, g₂]; split_ifs <;> linarith
      rw [hval]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      calc
        1 - (1 - 2 * (1 - f^[k] (3 / 4)) ^ 2) = 2 * (1 - f^[k] (3 / 4)) ^ 2 := by ring
        _ ≤ (1 / 2) * (1 - f^[k] (3 / 4)) := by nlinarith
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hf_tend_zero : Filter.Tendsto (fun k ↦ f^[k] (1 / 4)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hf_quarter k).1) (fun k ↦ (hf_quarter k).2.2)
  have hf_tend_one : Filter.Tendsto (fun k ↦ f^[k] (3 / 4)) Filter.atTop (nhds 1) := by
    have hsub_tend : Filter.Tendsto (fun k ↦ 1 - f^[k] (3 / 4)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (fun k ↦ sub_nonneg.mpr (hf_three_quarter k).2.1) (fun k ↦ (hf_three_quarter k).2.2)
    have hdiff : Filter.Tendsto (fun k ↦ 1 - (1 - f^[k] (3 / 4))) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hsub_tend
    simpa only [sub_sub_cancel, sub_zero] using hdiff
  have hbasin_0 : (1 / 4, 1 / 4) ∈ discreteBasin W (0, 0) := by
    rw [mem_discreteBasin_iff]; simp_rw [hiter]; exact hf_tend_zero.prodMk_nhds hf_tend_zero
  have hbasin_1 : (3 / 4, 3 / 4) ∈ discreteBasin W (1, 1) := by
    rw [mem_discreteBasin_iff]; simp_rw [hiter]; exact hf_tend_one.prodMk_nhds hf_tend_one
  refine ⟨W, ((hf_cont.comp continuous_fst).prodMk (hf_cont.comp continuous_snd)).continuousOn,
    ?_, ?_, Prod.ext hf_zero hf_zero, Prod.ext hf_half hf_half, Prod.ext hf_one hf_one,
    hbasin_0, hbasin_1, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    exact ⟨⟨hf_zero ▸ hf_mono hx0, hf_one ▸ hf_mono hx1⟩,
      ⟨hf_zero ▸ hf_mono hy0, hf_one ▸ hf_mono hy1⟩⟩
  · rw [isCooperativeOn_iff]
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hle
    rcases northEastLE_iff.mp hle with ⟨hx, hy⟩
    exact northEastLE_iff.mpr ⟨hf_mono hx, hf_mono hy⟩
  · intro hsub
    have hbad : (0, 0) = ((1 : ℝ), (1 : ℝ)) :=
      eq_of_mem_discreteBasin (hsub (by norm_num : ((3 / 4 : ℝ), (3 / 4 : ℝ)) ∈ _)) hbasin_1
    exact zero_ne_one (congrArg Prod.fst hbad)
  · intro hsub
    have hbad : (0, 0) = ((1 : ℝ), (1 : ℝ)) :=
      eq_of_mem_discreteBasin hbasin_0 (hsub (by norm_num : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ _))
    exact zero_ne_one (congrArg Prod.fst hbad)

/-- Sharpness of monotonicity in the Dancer–Hess dichotomy: there exists a continuous
non-cooperative self-map `W` of `Set.Icc 0 1 ×ˢ Set.Icc 0 1` whose fixed points in the unit square
are precisely `{(0, 0), (1, 1)}`, yet `(1/2, 1/2) ∈ discreteBasin W (0, 0)` while
`(3/4, 1/4) ∈ discreteBasin W (1, 1)`. -/
theorem exists_continuousOn_unitSquare_two_fixedPts_split_interior_not_cooperative :
    ∃ W : ℝ × ℝ → ℝ × ℝ,
      ContinuousOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      Set.MapsTo W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      ¬ IsCooperativeOn W (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
      {z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 | Function.IsFixedPt W z} =
        {(0, 0), (1, 1)} ∧
      (1 / 2, 1 / 2) ∈ discreteBasin W (0, 0) ∧
      (3 / 4, 1 / 4) ∈ discreteBasin W (1, 1) ∧
      ¬ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ discreteBasin W (0, 0)) ∧
      ¬ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ discreteBasin W (1, 1)) := by
  let q : ℝ × ℝ → ℝ := fun z ↦ min 1 (max 0 z.1 ^ 2 + 2 * |z.1 - z.2|)
  let W : ℝ × ℝ → ℝ × ℝ := fun z ↦ (q z, q z)
  have hq_cont : Continuous q :=
    continuous_const.min (((continuous_const.max continuous_fst).pow 2).add
      (continuous_const.mul (continuous_fst.sub continuous_snd).abs))
  have hfix_1 : Function.IsFixedPt W (1, 1) := by ext <;> simp [W, q]
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  have hg_bounds : ∀ k : ℕ,
      0 ≤ g^[k] (1 / 2) ∧ g^[k] (1 / 2) ≤ 1 / 2 ∧ g^[k] (1 / 2) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rcases ih with ⟨h0, hhi, hpow⟩
      simp only [Function.iterate_succ_apply', g]
      refine ⟨sq_nonneg _, by nlinarith, ?_⟩
      calc
        (g^[k] (1 / 2)) ^ 2 ≤ (1 / 2) * g^[k] (1 / 2) := by nlinarith
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  have hW_diag : ∀ k : ℕ, W^[k] (1 / 2, 1 / 2) = (g^[k] (1 / 2), g^[k] (1 / 2)) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rcases hg_bounds k with ⟨h0, hhi, -⟩
      have hq_val : q (g^[k] (1 / 2), g^[k] (1 / 2)) = (g^[k] (1 / 2)) ^ 2 := by
        simp only [q, sub_self, abs_zero, mul_zero, add_zero, max_eq_right h0]
        exact min_eq_right (by nlinarith)
      exact Prod.ext hq_val hq_val
  have hg_tend : Filter.Tendsto (fun k ↦ g^[k] (1 / 2)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun k ↦ (hg_bounds k).1) (fun k ↦ (hg_bounds k).2.2)
  have hbasin_0 : (1 / 2, 1 / 2) ∈ discreteBasin W (0, 0) := by
    rw [mem_discreteBasin_iff]; simp_rw [hW_diag]; exact hg_tend.prodMk_nhds hg_tend
  have hbasin_1 : (3 / 4, 1 / 4) ∈ discreteBasin W (1, 1) := by
    have hstep : W (3 / 4, 1 / 4) = (1, 1) := Prod.ext (by norm_num [W, q]) (by norm_num [W, q])
    rw [← apply_mem_discreteBasin_iff, hstep]
    exact mem_discreteBasin_of_isFixedPt hfix_1
  refine ⟨W, (hq_cont.prodMk hq_cont).continuousOn, ?_, ?_, ?_, hbasin_0, hbasin_1, ?_, ?_⟩
  · rintro ⟨x, y⟩ -
    have hq0 : 0 ≤ q (x, y) := le_min zero_le_one (by positivity)
    have hq1 : q (x, y) ≤ 1 := min_le_left _ _
    exact ⟨⟨hq0, hq1⟩, ⟨hq0, hq1⟩⟩
  · intro hcoop
    have hbad := isCooperativeOn_iff.mp hcoop (z₁ := (3 / 4, 1 / 4)) (by norm_num)
      (z₂ := (3 / 4, 3 / 4)) (by norm_num) (northEastLE_iff.mpr ⟨by norm_num, by norm_num⟩)
    norm_num [W, q] at hbad
  · ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hx0, hx1⟩, -⟩, hfix_xy⟩
      rcases Prod.ext_iff.mp hfix_xy.eq with ⟨hqx, hqy⟩
      dsimp only [W] at hqx hqy
      have hxy : x = y := hqx.symm.trans hqy
      subst hxy
      simp only [q, sub_self, abs_zero, mul_zero, add_zero, max_eq_right hx0] at hqx
      rw [min_eq_right (by nlinarith)] at hqx
      rcases mul_eq_zero.mp (show x * (x - 1) = 0 by linarith) with rfl | hsub
      · exact Or.inl ⟨rfl, rfl⟩
      · have hx_eq : x = 1 := by linarith
        exact Or.inr ⟨hx_eq, hx_eq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨by norm_num, by ext <;> norm_num [W, q]⟩
      · exact ⟨by norm_num, hfix_1⟩
  · intro hsub
    have hbad : (0, 0) = ((1 : ℝ), (1 : ℝ)) :=
      eq_of_mem_discreteBasin (hsub (by norm_num : ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ _)) hbasin_1
    exact zero_ne_one (congrArg Prod.fst hbad)
  · intro hsub
    have hbad : (0, 0) = ((1 : ℝ), (1 : ℝ)) :=
      eq_of_mem_discreteBasin hbasin_0 (hsub (by norm_num : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ _))
    exact zero_ne_one (congrArg Prod.fst hbad)

end SharpnessCounterexamples

end PaperLib.Dynamics
