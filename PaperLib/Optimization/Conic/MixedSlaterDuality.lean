module

public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.SecondOrderCone

/-!
# Conic Unit Slices and Mixed Slater–Polyhedral Duality

This module extends the Hilbert-space conic optimization library with three reusable components:

1. **Conic unit slices, trivial zero-slice recession, and conic support-function duality**:
   `ProperCone.unitSlice` and `ProperCone.HasTrivialZeroSlice` for proper cones in
   `WithLp 2 (ℝ × E)`, establishing first-coordinate nonnegativity, perspective cone
   representation, compactness equivalence in finite dimension, interior lifting, and exact
   conic support-function duality in both `EReal` and `ℝ`.
2. **Finite-dimensional mixed Slater–polyhedral conic strong duality**:
   `ProperCone.HasMixedPrimalSlater` for products `K₁.prodLp (ProperCone.nonnegOrthant m)` where
   the general cone factor `K₁` satisfies interior feasibility while the nonnegative orthant factor
   is only required to be feasible, proving dual attainment and zero duality gap via active-face
   reduction and facial dual certificates.
3. **Concrete non-vacuity and sharpness witnesses**: a second-order-cone times orthant program
   satisfying mixed primal Slater while failing full primal Slater, together with unit-slice
   compactness and zero-slice sharpness witnesses on `ProperCone.secondOrderCone` and the
   first-coordinate halfspace `ProperCone.fstNonnegCone`.

## Main declarations

- `ProperCone.unitSlice`, `ProperCone.HasTrivialZeroSlice`,
  `ProperCone.fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice`,
  `ProperCone.mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice`,
  `ProperCone.isCompact_unitSlice_iff_hasTrivialZeroSlice`,
  `ProperCone.mem_interior_of_pos_of_mem_interior_unitSlice`.
- `ProperCone.forall_mem_unitSlice_inner_le_of_mem_innerDual`,
  `ProperCone.forall_mem_unitSlice_inner_le_iff_mem_innerDual`,
  `ProperCone.forall_mem_unitSlice_inner_le_iff_of_isSalient`,
  `ProperCone.forall_mem_unitSlice_le_inner_iff_mem_innerDual`,
  `ProperCone.sSup_unitSlice_inner_ereal_eq_sInf_innerDual`,
  `ProperCone.sInf_unitSlice_inner_ereal_eq_neg_sInf_innerDual`,
  `ProperCone.sSup_unitSlice_inner_eq_sInf_innerDual`,
  `ProperCone.sInf_unitSlice_inner_eq_neg_sInf_innerDual`.
- `ProperCone.HasMixedPrimalSlater`,
  `ProperCone.HasMixedPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal`,
  `ProperCone.HasMixedPrimalSlater.dualOptVal_eq_primalOptVal`,
  `ProperCone.HasMixedPrimalSlater.exists_isDualOptimal_of_dualFeasible_nonempty`.
- `ProperCone.fstNonnegCone`, `ProperCone.unitSlice_secondOrderCone`,
  `ProperCone.hasTrivialZeroSlice_secondOrderCone`.

## References

* Immanuel Bomze, Markus Gabl, *Uncertainty Preferences in Robust Mixed-Integer Linear
  Optimization with Endogenous Uncertainty*, arXiv:2011.14875 (2020) (source licensed under CC
  BY 4.0).
-/

namespace ProperCone

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma add_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {x u : E} (hx : x ∈ K) (hu : u ∈ interior (K : Set E))
    {t : ℝ} (ht : 0 < t) : x + t • u ∈ interior (K : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (x + t • u) (mul_pos ht hr)) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz' : t⁻¹ • (z - x) ∈ K := hball (by
    have heq : t⁻¹ • (z - x) - u = t⁻¹ • (z - (x + t • u)) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ ht.ne', sub_add_eq_sub_sub]
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
    exact hz)
  have hsum : x + t • (t⁻¹ • (z - x)) ∈ K := K.add_mem hx (K.smul_mem hz' ht.le)
  rwa [smul_inv_smul₀ ht.ne', add_sub_cancel] at hsum

private lemma smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {u : E} (hu : u ∈ interior (K : Set E)) {t : ℝ} (ht : 0 < t) :
    t • u ∈ interior (K : Set E) := by
  simpa using add_smul_mem_interior K.zero_mem hu ht

end ProperCone

public section

namespace ProperCone

/-! ### Conic unit slices, trivial zero-slice recession, and conic support-function duality -/

section UnitSliceNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine unit slice `{u : E | WithLp.toLp 2 (1, u) ∈ K}` of a proper cone
`K ⊆ WithLp 2 (ℝ × E)`. -/
@[expose] def unitSlice (K : ProperCone ℝ (WithLp 2 (ℝ × E))) : Set E :=
  {u | WithLp.toLp 2 (1, u) ∈ K}

/-- Definitional set equality for `ProperCone.unitSlice`. -/
lemma unitSlice_def (K : ProperCone ℝ (WithLp 2 (ℝ × E))) :
    K.unitSlice = {u | WithLp.toLp 2 (1, u) ∈ K} := rfl

/-- Membership in `K.unitSlice` means `WithLp.toLp 2 (1, u) ∈ K`. -/
@[simp, grind =] lemma mem_unitSlice_iff {K : ProperCone ℝ (WithLp 2 (ℝ × E))} {u : E} :
    u ∈ K.unitSlice ↔ WithLp.toLp 2 (1, u) ∈ K := .rfl

/-- The unit slice of a proper cone `K ⊆ WithLp 2 (ℝ × E)` is convex. -/
theorem convex_unitSlice (K : ProperCone ℝ (WithLp 2 (ℝ × E))) : Convex ℝ K.unitSlice := by
  intro u hu v hv a b ha hb hab
  rw [mem_unitSlice_iff] at hu hv ⊢
  have hcomb : WithLp.toLp 2 ((1 : ℝ), a • u + b • v) =
      a • WithLp.toLp 2 (1, u) + b • WithLp.toLp 2 (1, v) := by
    refine prodLp_ext ?_ rfl
    simp [hab]
  rw [hcomb]
  exact K.convex hu hv ha hb hab

/-- The unit slice of a proper cone `K ⊆ WithLp 2 (ℝ × E)` is closed. -/
theorem isClosed_unitSlice (K : ProperCone ℝ (WithLp 2 (ℝ × E))) : IsClosed K.unitSlice := by
  have hcont : Continuous (fun u : E ↦ WithLp.toLp 2 ((1 : ℝ), u)) :=
    (WithLp.homeomorphProd 2 ℝ E).symm.continuous.comp (continuous_const.prodMk continuous_id)
  exact K.isClosed.preimage hcont

/-- A proper cone `K ⊆ WithLp 2 (ℝ × E)` has *trivial zero slice* (zero recession cone of
`K.unitSlice`) if `(0, u) ∈ K` implies `u = 0`. -/
@[expose] def HasTrivialZeroSlice (K : ProperCone ℝ (WithLp 2 (ℝ × E))) : Prop :=
  ∀ u : E, WithLp.toLp 2 (0, u) ∈ K → u = 0

/-- Definitional equality for `ProperCone.HasTrivialZeroSlice`. -/
lemma hasTrivialZeroSlice_def (K : ProperCone ℝ (WithLp 2 (ℝ × E))) :
    K.HasTrivialZeroSlice = (∀ u : E, WithLp.toLp 2 (0, u) ∈ K → u = 0) := rfl

/-- Characterization of `ProperCone.HasTrivialZeroSlice`: `(0, u) ∈ K` forces `u = 0`. -/
lemma hasTrivialZeroSlice_iff {K : ProperCone ℝ (WithLp 2 (ℝ × E))} :
    K.HasTrivialZeroSlice ↔ ∀ u : E, WithLp.toLp 2 (0, u) ∈ K → u = 0 := .rfl

/-- If `K ⊆ WithLp 2 (ℝ × E)` is salient, has trivial zero slice, and has nonempty unit slice, then
every vector in `K` has nonnegative first coordinate. -/
theorem fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) : ∀ z ∈ K, 0 ≤ z.fst := by
  obtain ⟨u₀, hu₀⟩ := hne
  intro z hz
  by_contra hneg; push Not at hneg
  let s : ℝ := -z.fst
  have hs : 0 < s := neg_pos.mpr hneg
  have hz_scaled : WithLp.toLp 2 ((-1 : ℝ), s⁻¹ • z.snd) ∈ K := by
    have heq : WithLp.toLp 2 ((-1 : ℝ), s⁻¹ • z.snd) = s⁻¹ • z := by
      refine prodLp_ext ?_ rfl
      simp only [WithLp.toLp_fst, WithLp.smul_fst, smul_eq_mul, s]
      have hne0 : z.fst ≠ 0 := hneg.ne
      field_simp
    rw [heq]
    exact K.smul_mem hz (inv_nonneg.mpr hs.le)
  have hsum : WithLp.toLp 2 ((0 : ℝ), u₀ + s⁻¹ • z.snd) ∈ K := by
    have heq : WithLp.toLp 2 ((0 : ℝ), u₀ + s⁻¹ • z.snd) =
        WithLp.toLp 2 (1, u₀) + WithLp.toLp 2 (-1, s⁻¹ • z.snd) := by
      refine prodLp_ext ?_ rfl
      norm_num
    rw [heq]
    exact K.add_mem hu₀ hz_scaled
  have hu_eq : u₀ + s⁻¹ • z.snd = 0 := hzero _ hsum
  have hneg_mem : -WithLp.toLp 2 ((1 : ℝ), u₀) ∈ K := by
    have heq : -WithLp.toLp 2 ((1 : ℝ), u₀) = WithLp.toLp 2 (-1, s⁻¹ • z.snd) := by
      refine prodLp_ext rfl ?_
      simp [eq_neg_of_add_eq_zero_right hu_eq]
    rwa [heq]
  have h10 := congrArg (fun w : WithLp 2 (ℝ × E) ↦ w.fst) (hsal hu₀ hneg_mem)
  norm_num at h10

/-- Perspective representation of a salient proper cone `K ⊆ WithLp 2 (ℝ × E)` with trivial zero
slice and nonempty unit slice: `z ∈ K` iff `z = (y, y • u)` for some `y ≥ 0` and
`u ∈ K.unitSlice`. -/
theorem mem_iff_exists_unitSlice_of_isSalient_of_hasTrivialZeroSlice
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) {z : WithLp 2 (ℝ × E)} :
    z ∈ K ↔ ∃ (y : ℝ) (u : E), 0 ≤ y ∧ u ∈ K.unitSlice ∧ z = WithLp.toLp 2 (y, y • u) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hfst : 0 ≤ z.fst :=
      fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice hsal hzero hne z hz
    rcases eq_or_lt_of_le hfst with h0 | hpos
    · obtain ⟨u₀, hu₀⟩ := hne
      have hz0 : WithLp.toLp 2 ((0 : ℝ), z.snd) ∈ K := by
        have heq : WithLp.toLp 2 ((0 : ℝ), z.snd) = z := prodLp_ext h0 rfl
        rwa [heq]
      have hsnd0 : z.snd = 0 := hzero z.snd hz0
      refine ⟨0, u₀, le_rfl, hu₀, prodLp_ext h0.symm ?_⟩
      simp [hsnd0]
    · refine ⟨z.fst, z.fst⁻¹ • z.snd, hpos.le, ?_, ?_⟩
      · rw [mem_unitSlice_iff]
        have heq : WithLp.toLp 2 ((1 : ℝ), z.fst⁻¹ • z.snd) = z.fst⁻¹ • z := by
          refine prodLp_ext ?_ rfl
          simp [inv_mul_cancel₀ hpos.ne']
        rw [heq]
        exact K.smul_mem hz (inv_nonneg.mpr hpos.le)
      · exact prodLp_ext rfl (smul_inv_smul₀ hpos.ne' z.snd).symm
  · rintro ⟨y, u, hy, hu, rfl⟩
    have heq : WithLp.toLp 2 (y, y • u) = y • WithLp.toLp 2 (1, u) := by
      refine prodLp_ext ?_ rfl
      simp
    rw [heq]
    exact K.smul_mem hu hy

/-- Interior lifting from `K.unitSlice` to `K`: if `0 < y` and `u ∈ interior K.unitSlice`, then
`WithLp.toLp 2 (y, y • u)` belongs to `interior (K : Set (WithLp 2 (ℝ × E)))`. -/
theorem mem_interior_of_pos_of_mem_interior_unitSlice {K : ProperCone ℝ (WithLp 2 (ℝ × E))}
    {y : ℝ} {u : E} (hy : 0 < y) (hu : u ∈ interior K.unitSlice) :
    WithLp.toLp 2 (y, y • u) ∈ interior (K : Set (WithLp 2 (ℝ × E))) := by
  let z₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (y, y • u)
  let φ : WithLp 2 (ℝ × E) → E := fun z ↦ z.fst⁻¹ • z.snd
  have hφ_cont : ContinuousAt φ z₀ :=
    ((WithLp.fstL 2 ℝ ℝ E).continuous.continuousAt.inv₀
      (show (WithLp.fstL 2 ℝ ℝ E) z₀ ≠ 0 from hy.ne')).smul
      (WithLp.sndL 2 ℝ ℝ E).continuous.continuousAt
  have hφ_val : φ z₀ = u := by
    change y⁻¹ • (y • u) = u
    exact inv_smul_smul₀ hy.ne' u
  have hnhds₁ : φ ⁻¹' interior K.unitSlice ∈ nhds z₀ :=
    hφ_cont.preimage_mem_nhds (hφ_val ▸ isOpen_interior.mem_nhds hu)
  have hnhds₂ : {z : WithLp 2 (ℝ × E) | 0 < z.fst} ∈ nhds z₀ :=
    (isOpen_Ioi.preimage (WithLp.fstL 2 ℝ ℝ E).continuous).mem_nhds hy
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Filter.inter_mem hnhds₁ hnhds₂) fun z ⟨hzφ, hzfst⟩ ↦ ?_
  have hzfst' : 0 < z.fst := hzfst
  have hmem : WithLp.toLp 2 ((1 : ℝ), z.fst⁻¹ • z.snd) ∈ K :=
    mem_unitSlice_iff.mp (interior_subset hzφ)
  have heq : z = z.fst • WithLp.toLp 2 ((1 : ℝ), z.fst⁻¹ • z.snd) := by
    refine prodLp_ext ?_ ?_
    · simp
    · simp [smul_inv_smul₀ hzfst'.ne']
  rw [heq]
  exact K.smul_mem hmem hzfst'.le

/-- Specialization of `ProperCone.mem_interior_of_pos_of_mem_interior_unitSlice` at `y = 1`. -/
theorem mem_interior_one_of_mem_interior_unitSlice {K : ProperCone ℝ (WithLp 2 (ℝ × E))}
    {u : E} (hu : u ∈ interior K.unitSlice) :
    WithLp.toLp 2 ((1 : ℝ), u) ∈ interior (K : Set (WithLp 2 (ℝ × E))) := by
  simpa using mem_interior_of_pos_of_mem_interior_unitSlice zero_lt_one hu

/-- In finite dimension, a proper cone `K ⊆ WithLp 2 (ℝ × E)` with nonempty unit slice has compact
unit slice if and only if it has trivial zero slice. -/
theorem isCompact_unitSlice_iff_hasTrivialZeroSlice [FiniteDimensional ℝ E]
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hne : K.unitSlice.Nonempty) :
    IsCompact K.unitSlice ↔ K.HasTrivialZeroSlice := by
  refine ⟨fun hcomp ↦ ?_, fun hzero ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
    intro v hv
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let t : ℝ := (max R 0 + ‖u₀‖ + 1) / ‖v‖
    have ht : 0 < t := div_pos (by positivity) hvpos
    have hmem : u₀ + t • v ∈ K.unitSlice := by
      rw [mem_unitSlice_iff]
      have heq : WithLp.toLp 2 ((1 : ℝ), u₀ + t • v) =
          WithLp.toLp 2 (1, u₀) + t • WithLp.toLp 2 (0, v) := by
        refine prodLp_ext ?_ rfl
        simp
      rw [heq]
      exact K.add_mem hu₀ (K.smul_mem hv ht.le)
    have hle : ‖u₀ + t • v‖ ≤ R := hR _ hmem
    have htv : ‖t • v‖ = max R 0 + ‖u₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      exact div_mul_cancel₀ _ hvpos.ne'
    have htri : ‖t • v‖ - ‖u₀‖ ≤ ‖u₀ + t • v‖ := by
      have h1 := norm_add_le (u₀ + t • v) (-u₀)
      rw [add_neg_cancel_comm, norm_neg] at h1
      linarith
    linarith [le_max_left R 0]
  · refine Metric.isCompact_of_isClosed_isBounded K.isClosed_unitSlice ?_
    by_contra hnotbdd
    rw [isBounded_iff_forall_norm_le] at hnotbdd
    push Not at hnotbdd
    have hex : ∀ n : ℕ, ∃ u ∈ K.unitSlice, (n : ℝ) + 1 < ‖u‖ := fun n ↦ hnotbdd ((n : ℝ) + 1)
    choose u hu_mem hu_norm using hex
    have hpos : ∀ n : ℕ, 0 < ‖u n‖ := fun n ↦ lt_trans (by positivity) (hu_norm n)
    let v : ℕ → E := fun n ↦ ‖u n‖⁻¹ • u n
    have hv_sphere : ∀ n : ℕ, v n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le),
        inv_mul_cancel₀ (hpos n).ne']
    obtain ⟨v₀, hv₀_sphere, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq hv_sphere
    have hinv_tendsto : Filter.Tendsto (fun k : ℕ ↦ ‖u (φ k)‖⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      refine squeeze_zero (fun k ↦ inv_nonneg.mpr (hpos (φ k)).le) (fun k ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      have hk : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      linarith [hu_norm (φ k)]
    have hpair_tendsto :
        Filter.Tendsto (fun k : ℕ ↦ WithLp.toLp 2 (‖u (φ k)‖⁻¹, v (φ k))) Filter.atTop
          (nhds (WithLp.toLp 2 ((0 : ℝ), v₀))) :=
      ((WithLp.homeomorphProd 2 ℝ E).symm.continuous.tendsto (0, v₀)).comp
        (hinv_tendsto.prodMk_nhds hφ_tendsto)
    have hpair_mem : ∀ k : ℕ, WithLp.toLp 2 (‖u (φ k)‖⁻¹, v (φ k)) ∈ K := fun k ↦ by
      have heq : WithLp.toLp 2 (‖u (φ k)‖⁻¹, v (φ k)) =
          ‖u (φ k)‖⁻¹ • WithLp.toLp 2 ((1 : ℝ), u (φ k)) := by
        refine prodLp_ext ?_ rfl
        simp
      rw [heq]
      exact K.smul_mem (hu_mem (φ k)) (inv_nonneg.mpr (hpos (φ k)).le)
    have hlim_mem : WithLp.toLp 2 ((0 : ℝ), v₀) ∈ K :=
      K.isClosed.mem_of_tendsto hpair_tendsto (Filter.Eventually.of_forall hpair_mem)
    have hv₀_zero : v₀ = 0 := hzero v₀ hlim_mem
    rw [mem_sphere_zero_iff_norm, hv₀_zero, norm_zero] at hv₀_sphere
    exact zero_ne_one hv₀_sphere
end UnitSliceNormed

section SupportFunctionDuality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every dual vector `(ρ, -d) ∈ ProperCone.innerDual K` yields the upper bound
`inner ℝ d u ≤ ρ` on the unit slice `K.unitSlice`. -/
theorem forall_mem_unitSlice_inner_le_of_mem_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} {d : E} {ρ : ℝ}
    (h : WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))) :
    ∀ u ∈ K.unitSlice, inner ℝ d u ≤ ρ := by
  intro u hu
  have h0 : 0 ≤ inner ℝ (WithLp.toLp 2 ((1 : ℝ), u)) (WithLp.toLp 2 (ρ, -d)) := h hu
  rw [WithLp.prod_inner_apply] at h0
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_one, inner_neg_right] at h0
  rw [real_inner_comm] at h0
  linarith

/-- **Conic support-function duality**: when `K.unitSlice` is nonempty and every `z ∈ K` satisfies
`0 ≤ z.fst`, a linear functional `u ↦ inner ℝ d u` is bounded above by `ρ` on `K.unitSlice` if and
only if `WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual K`. -/
theorem forall_mem_unitSlice_inner_le_iff_mem_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hne : K.unitSlice.Nonempty)
    (hfst : ∀ z ∈ K, 0 ≤ z.fst) {d : E} {ρ : ℝ} :
    (∀ u ∈ K.unitSlice, inner ℝ d u ≤ ρ) ↔
      WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) := by
  refine ⟨fun hle ↦ ?_, forall_mem_unitSlice_inner_le_of_mem_innerDual⟩
  rw [mem_innerDual]
  intro z hz
  change 0 ≤ inner ℝ z (WithLp.toLp 2 (ρ, -d))
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, inner_neg_right]
  change 0 ≤ ρ * z.fst + -inner ℝ z.snd d
  rw [real_inner_comm d z.snd]
  rcases eq_or_lt_of_le (hfst z hz) with h0 | hpos
  · obtain ⟨u₀, hu₀⟩ := hne
    rw [← h0, mul_zero, zero_add, neg_nonneg]
    have hrec : ∀ t : ℝ, 0 < t → 0 ≤ (-inner ℝ d z.snd) + t * (ρ - inner ℝ d u₀) := fun t ht ↦ by
      have hmem : u₀ + t⁻¹ • z.snd ∈ K.unitSlice := by
        rw [mem_unitSlice_iff]
        have heq : WithLp.toLp 2 ((1 : ℝ), u₀ + t⁻¹ • z.snd) =
            WithLp.toLp 2 ((1 : ℝ), u₀) + t⁻¹ • z := by
          refine prodLp_ext ?_ rfl
          simp [← h0]
        rw [heq]
        exact K.add_mem hu₀ (K.smul_mem hz (inv_nonneg.mpr ht.le))
      have hbd := hle _ hmem
      rw [inner_add_right, inner_smul_right] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd ht.le
      have hcancel : t * (t⁻¹ * inner ℝ d z.snd) = inner ℝ d z.snd := by
        rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      nlinarith
    have hnonneg := nonneg_of_forall_pos_add_mul_nonneg hrec
    linarith
  · have hmem : z.fst⁻¹ • z.snd ∈ K.unitSlice := by
      rw [mem_unitSlice_iff]
      have heq : WithLp.toLp 2 ((1 : ℝ), z.fst⁻¹ • z.snd) = z.fst⁻¹ • z := by
        refine prodLp_ext ?_ rfl
        simp [inv_mul_cancel₀ hpos.ne']
      rw [heq]
      exact K.smul_mem hz (inv_nonneg.mpr hpos.le)
    have hbd := hle _ hmem
    rw [inner_smul_right, inv_mul_le_iff₀ hpos] at hbd
    linarith

/-- Conic support-function duality under salience and trivial zero slice. -/
theorem forall_mem_unitSlice_inner_le_iff_of_isSalient
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) {d : E} {ρ : ℝ} :
    (∀ u ∈ K.unitSlice, inner ℝ d u ≤ ρ) ↔
      WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) :=
  forall_mem_unitSlice_inner_le_iff_mem_innerDual hne
    (fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice hsal hzero hne)

/-- Infimum form of conic support-function duality: `-δ ≤ inner ℝ d u` for all `u ∈ K.unitSlice`
if and only if `WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual K`. -/
theorem forall_mem_unitSlice_le_inner_iff_mem_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hne : K.unitSlice.Nonempty)
    (hfst : ∀ z ∈ K, 0 ≤ z.fst) {d : E} {δ : ℝ} :
    (∀ u ∈ K.unitSlice, -δ ≤ inner ℝ d u) ↔
      WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) := by
  have h := forall_mem_unitSlice_inner_le_iff_mem_innerDual hne hfst (d := -d) (ρ := δ)
  rw [neg_neg] at h
  simpa [inner_neg_left, neg_le] using h

/-- Infimum conic support-function duality under salience and trivial zero slice. -/
theorem forall_mem_unitSlice_le_inner_iff_of_isSalient
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) {d : E} {δ : ℝ} :
    (∀ u ∈ K.unitSlice, -δ ≤ inner ℝ d u) ↔
      WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) :=
  forall_mem_unitSlice_le_inner_iff_mem_innerDual hne
    (fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice hsal hzero hne)

/-- `EReal` strong conic support-function duality (supremum form): when `K.unitSlice` is nonempty
and `0 ≤ z.fst` on `K`, the supremum of `inner ℝ d u` over `K.unitSlice` equals the infimum of
`ρ` such that `(ρ, -d) ∈ ProperCone.innerDual K`. -/
theorem sSup_unitSlice_inner_ereal_eq_sInf_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hne : K.unitSlice.Nonempty)
    (hfst : ∀ z ∈ K, 0 ≤ z.fst) (d : E) :
    sSup ((fun u : E ↦ (inner ℝ d u : EReal)) '' K.unitSlice) =
      sInf ((fun ρ : ℝ ↦ (ρ : EReal)) ''
        {ρ : ℝ | WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))}) := by
  refine le_antisymm ?_ ?_
  · rw [sSup_le_iff]
    rintro _ ⟨u, hu, rfl⟩
    rw [le_sInf_iff]
    rintro _ ⟨ρ, hρ, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (forall_mem_unitSlice_inner_le_of_mem_innerDual hρ u hu)
  · set S : EReal := sSup ((fun u : E ↦ (inner ℝ d u : EReal)) '' K.unitSlice)
    rcases eq_top_or_lt_top S with htop | hlt
    · rw [htop]; exact le_top
    · rcases hne with ⟨u₀, hu₀⟩
      have hbot : ⊥ < S :=
        (EReal.bot_lt_coe (inner ℝ d u₀)).trans_le (le_sSup ⟨u₀, hu₀, rfl⟩)
      let r : ℝ := S.toReal
      have hr : S = (r : EReal) := (EReal.coe_toReal hlt.ne hbot.ne').symm
      have hr_mem : WithLp.toLp 2 (r, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) := by
        rw [← forall_mem_unitSlice_inner_le_iff_mem_innerDual ⟨u₀, hu₀⟩ hfst]
        intro u hu
        exact EReal.coe_le_coe_iff.mp
          ((le_sSup ⟨u, hu, rfl⟩ : (inner ℝ d u : EReal) ≤ S).trans_eq hr)
      have hr_in : (r : EReal) ∈ (fun ρ : ℝ ↦ (ρ : EReal)) ''
          {ρ : ℝ | WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))} :=
        ⟨r, hr_mem, rfl⟩
      exact (sInf_le hr_in).trans_eq hr.symm

/-- `EReal` strong conic support-function duality (infimum form): when `K.unitSlice` is nonempty
and `0 ≤ z.fst` on `K`, the infimum of `inner ℝ d u` over `K.unitSlice` equals the negative of
the infimum of `δ` such that `(δ, d) ∈ ProperCone.innerDual K`. -/
theorem sInf_unitSlice_inner_ereal_eq_neg_sInf_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hne : K.unitSlice.Nonempty)
    (hfst : ∀ z ∈ K, 0 ≤ z.fst) (d : E) :
    sInf ((fun u : E ↦ (inner ℝ d u : EReal)) '' K.unitSlice) =
      -sInf ((fun δ : ℝ ↦ (δ : EReal)) ''
        {δ : ℝ | WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))}) := by
  have hneg := sSup_unitSlice_inner_ereal_eq_sInf_innerDual hne hfst (-d)
  rw [neg_neg] at hneg
  rw [← hneg]
  have hflip : sSup ((fun u : E ↦ (inner ℝ (-d) u : EReal)) '' K.unitSlice) =
      -sInf ((fun u : E ↦ (inner ℝ d u : EReal)) '' K.unitSlice) := by
    refine le_antisymm ?_ ?_
    · rw [sSup_le_iff]
      rintro _ ⟨u, hu, rfl⟩
      change (inner ℝ (-d) u : EReal) ≤ _
      rw [inner_neg_left, EReal.coe_neg, EReal.neg_le_neg_iff]
      exact sInf_le ⟨u, hu, rfl⟩
    · rw [EReal.neg_le, le_sInf_iff]
      rintro _ ⟨u, hu, rfl⟩
      rw [EReal.neg_le]
      have hle : (inner ℝ (-d) u : EReal) ≤
          sSup ((fun u : E ↦ (inner ℝ (-d) u : EReal)) '' K.unitSlice) :=
        le_sSup ⟨u, hu, rfl⟩
      simpa [inner_neg_left, EReal.coe_neg] using hle
  rw [hflip, neg_neg]
end SupportFunctionDuality

section SupportFunctionDualityFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Real-valued conic support-function strong duality (supremum form): in finite dimension, when
`K` is salient with trivial zero slice and nonempty unit slice, `sSup (inner ℝ d '' K.unitSlice)`
is attained and equals `sInf {ρ | (ρ, -d) ∈ ProperCone.innerDual K}`. -/
theorem sSup_unitSlice_inner_eq_sInf_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) (d : E) :
    sSup ((fun u : E ↦ inner ℝ d u) '' K.unitSlice) =
      sInf {ρ : ℝ | WithLp.toLp 2 (ρ, -d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))} := by
  have hcomp : IsCompact K.unitSlice :=
    (isCompact_unitSlice_iff_hasTrivialZeroSlice hne).mpr hzero
  obtain ⟨u₀, hu₀, hmax⟩ :=
    hcomp.exists_isMaxOn hne (innerSL ℝ d).continuous.continuousOn
  have hsup : sSup ((fun u : E ↦ inner ℝ d u) '' K.unitSlice) = inner ℝ d u₀ :=
    le_antisymm
      (csSup_le (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
      (le_csSup ⟨inner ℝ d u₀, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨u₀, hu₀, rfl⟩)
  have hmem : WithLp.toLp 2 (inner ℝ d u₀, -d) ∈
      ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) :=
    (forall_mem_unitSlice_inner_le_iff_of_isSalient hsal hzero hne).mp fun u hu ↦ hmax hu
  have hinf : sInf {ρ : ℝ | WithLp.toLp 2 (ρ, -d) ∈
      ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))} = inner ℝ d u₀ :=
    le_antisymm
      (csInf_le ⟨inner ℝ d u₀, fun ρ hρ ↦
        forall_mem_unitSlice_inner_le_of_mem_innerDual hρ u₀ hu₀⟩ hmem)
      (le_csInf ⟨inner ℝ d u₀, hmem⟩ fun ρ hρ ↦
        forall_mem_unitSlice_inner_le_of_mem_innerDual hρ u₀ hu₀)
  exact hsup.trans hinf.symm

/-- Real-valued conic support-function strong duality (infimum form): in finite dimension, when `K`
is salient with trivial zero slice and nonempty unit slice, `sInf (inner ℝ d '' K.unitSlice)` is
attained and equals `-sInf {δ | (δ, d) ∈ ProperCone.innerDual K}`. -/
theorem sInf_unitSlice_inner_eq_neg_sInf_innerDual
    {K : ProperCone ℝ (WithLp 2 (ℝ × E))} (hsal : K.IsSalient) (hzero : K.HasTrivialZeroSlice)
    (hne : K.unitSlice.Nonempty) (d : E) :
    sInf ((fun u : E ↦ inner ℝ d u) '' K.unitSlice) =
      -sInf {δ : ℝ | WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))} := by
  have hcomp : IsCompact K.unitSlice :=
    (isCompact_unitSlice_iff_hasTrivialZeroSlice hne).mpr hzero
  obtain ⟨u₀, hu₀, hmin⟩ :=
    hcomp.exists_isMinOn hne (innerSL ℝ d).continuous.continuousOn
  have hinf₁ : sInf ((fun u : E ↦ inner ℝ d u) '' K.unitSlice) = inner ℝ d u₀ :=
    le_antisymm
      (csInf_le ⟨inner ℝ d u₀, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩ ⟨u₀, hu₀, rfl⟩)
      (le_csInf (hne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmin hu))
  have hmem : WithLp.toLp 2 (-inner ℝ d u₀, d) ∈
      ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) :=
    (forall_mem_unitSlice_le_inner_iff_of_isSalient hsal hzero hne).mp fun u hu ↦ by
      rw [neg_neg]; exact hmin hu
  have hlb : ∀ δ, WithLp.toLp 2 (δ, d) ∈ ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E))) →
      -inner ℝ d u₀ ≤ δ := fun δ hδ ↦ by
    have hle := (forall_mem_unitSlice_le_inner_iff_of_isSalient hsal hzero hne).mpr hδ u₀ hu₀
    linarith
  have hinf₂ : sInf {δ : ℝ | WithLp.toLp 2 (δ, d) ∈
      ProperCone.innerDual (K : Set (WithLp 2 (ℝ × E)))} = -inner ℝ d u₀ :=
    le_antisymm (csInf_le ⟨-inner ℝ d u₀, hlb⟩ hmem) (le_csInf ⟨-inner ℝ d u₀, hmem⟩ hlb)
  rw [hinf₁, hinf₂, neg_neg]
end SupportFunctionDualityFiniteDim

/-! ### Finite-dimensional mixed Slater–polyhedral conic strong duality -/

section MixedSlaterDef
variable {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The *mixed primal Slater condition* for `K₁.prodLp (ProperCone.nonnegOrthant m)`: there exist
a strictly interior point `x₁ ∈ interior K₁` and a feasible orthant vector
`x₂ ∈ ProperCone.nonnegOrthant m` satisfying `A (WithLp.toLp 2 (x₁, x₂)) = b`. -/
@[expose] def HasMixedPrimalSlater (K₁ : ProperCone ℝ E₁) (m : Type*)
    (A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F) (b : F) : Prop :=
  ∃ x₁ ∈ interior (K₁ : Set E₁), ∃ x₂ ∈ nonnegOrthant m, A (WithLp.toLp 2 (x₁, x₂)) = b

/-- Definitional equality for `ProperCone.HasMixedPrimalSlater`. -/
lemma hasMixedPrimalSlater_def (K₁ : ProperCone ℝ E₁) (m : Type*)
    (A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F) (b : F) :
    K₁.HasMixedPrimalSlater m A b =
      (∃ x₁ ∈ interior (K₁ : Set E₁), ∃ x₂ ∈ nonnegOrthant m,
        A (WithLp.toLp 2 (x₁, x₂)) = b) := rfl

/-- Characterization of `ProperCone.HasMixedPrimalSlater`. -/
lemma hasMixedPrimalSlater_iff {K₁ : ProperCone ℝ E₁} {m : Type*}
    {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F} :
    K₁.HasMixedPrimalSlater m A b ↔
      ∃ x₁ ∈ interior (K₁ : Set E₁), ∃ x₂ ∈ nonnegOrthant m,
        A (WithLp.toLp 2 (x₁, x₂)) = b := .rfl

/-- Mixed primal Slater feasibility implies nonemptiness of the primal feasible set. -/
theorem HasMixedPrimalSlater.primalFeasible_nonempty {K₁ : ProperCone ℝ E₁} {m : Type*} [Fintype m]
    {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    (h : K₁.HasMixedPrimalSlater m A b) :
    ((K₁.prodLp (nonnegOrthant m)).primalFeasible A b).Nonempty :=
  let ⟨x₁, hx₁, x₂, hx₂, hA⟩ := h
  ⟨WithLp.toLp 2 (x₁, x₂), ⟨interior_subset hx₁, hx₂⟩, hA⟩

/-- Full primal Slater feasibility implies mixed primal Slater feasibility. -/
theorem HasPrimalSlater.hasMixedPrimalSlater {K₁ : ProperCone ℝ E₁} {m : Type*} [Fintype m]
    {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    (h : (K₁.prodLp (nonnegOrthant m)).HasPrimalSlater A b) :
    K₁.HasMixedPrimalSlater m A b := by
  obtain ⟨z, hz_int, hAz⟩ := h
  rw [mem_interior_prodLp_iff] at hz_int
  refine ⟨z.fst, hz_int.1, z.snd, interior_subset hz_int.2, ?_⟩
  rwa [show WithLp.toLp 2 (z.fst, z.snd) = z from prodLp_ext rfl rfl]
end MixedSlaterDef

end ProperCone

end

namespace ProperCone

section MixedSlaterStrongDualityHelpers
variable {E₁ m F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [Fintype m] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private def prodInlCLM (G₁ G₂ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] : G₁ →L[ℝ] WithLp 2 (G₁ × G₂) :=
  { toFun x := WithLp.toLp 2 (x, 0)
    map_add' _ _ := prodLp_ext rfl (by simp)
    map_smul' _ _ := prodLp_ext rfl (by simp)
    cont := (WithLp.homeomorphProd 2 G₁ G₂).symm.continuous.comp
      (continuous_id.prodMk continuous_const) }

private def prodInrCLM (G₁ G₂ : Type*) [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] : G₂ →L[ℝ] WithLp 2 (G₁ × G₂) :=
  { toFun y := WithLp.toLp 2 (0, y)
    map_add' _ _ := prodLp_ext (by simp) rfl
    map_smul' _ _ := prodLp_ext (by simp) rfl
    cont := (WithLp.homeomorphProd 2 G₁ G₂).symm.continuous.comp
      (continuous_const.prodMk continuous_id) }

private lemma prodInlCLM_apply {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (x : G₁) :
    prodInlCLM G₁ G₂ x = WithLp.toLp 2 (x, (0 : G₂)) := rfl

private lemma prodInrCLM_apply {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] (y : G₂) :
    prodInrCLM G₁ G₂ y = WithLp.toLp 2 ((0 : G₁), y) := rfl

private lemma adjoint_fst_eq (A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F) (y : F) :
    (A.adjoint y).fst = (A.comp (prodInlCLM E₁ (EuclideanSpace ℝ m))).adjoint y := by
  apply ext_inner_left ℝ; intro x₁
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : inner ℝ x₁ (A.adjoint y).fst =
      inner ℝ (WithLp.toLp 2 (x₁, (0 : EuclideanSpace ℝ m))) (A.adjoint y) := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [h1, A.adjoint_inner_right]
  rfl

private lemma adjoint_snd_eq (A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F) (y : F) :
    (A.adjoint y).snd = (A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint y := by
  apply ext_inner_left ℝ; intro x₂
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 : inner ℝ x₂ (A.adjoint y).snd =
      inner ℝ (WithLp.toLp 2 ((0 : E₁), x₂)) (A.adjoint y) := by
    rw [WithLp.prod_inner_apply]
    simp
  rw [h1, A.adjoint_inner_right]
  rfl

omit [CompleteSpace E₁] [FiniteDimensional ℝ F] in
private lemma apply_eq_add_comp (A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F)
    (z : WithLp 2 (E₁ × EuclideanSpace ℝ m)) :
    A z = A.comp (prodInlCLM E₁ (EuclideanSpace ℝ m)) z.fst +
      A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m)) z.snd := by
  have hz : z = prodInlCLM E₁ (EuclideanSpace ℝ m) z.fst +
      prodInrCLM E₁ (EuclideanSpace ℝ m) z.snd :=
    prodLp_ext (by simp [prodInlCLM_apply, prodInrCLM_apply])
      (by simp [prodInlCLM_apply, prodInrCLM_apply])
  conv_lhs => rw [hz, map_add]
  rfl

/-- Active-face dual certificate: given a maximally-positive mixed-Slater feasible point
`(x̃₁, x̃₂)` for `(K₁, nonnegOrthant m, A, b)` with active zero-index set `J₀`, there exists a
single dual vector `w : F` annihilating `A₁*` and `b`, nonnegative on `A₂*`, and strictly positive
on every coordinate in `J₀`. -/
private lemma exists_active_face_certificate {K₁ : ProperCone ℝ E₁}
    {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    (J₀ : Set m)
    (hJ₀ : ∀ z ∈ (K₁.prodLp (nonnegOrthant m)).primalFeasible A b, ∀ i ∈ J₀, z.snd.ofLp i = 0)
    {xtilde₁ : E₁} {xtilde₂ : EuclideanSpace ℝ m}
    (hxtilde₁ : xtilde₁ ∈ interior (K₁ : Set E₁))
    (hxtilde₂_pos : ∀ i : m, i ∉ J₀ → 0 < xtilde₂.ofLp i)
    (hxtilde₂_zero : ∀ i ∈ J₀, xtilde₂.ofLp i = 0)
    (hAtilde : A (WithLp.toLp 2 (xtilde₁, xtilde₂)) = b) :
    ∃ w : F,
      (A.comp (prodInlCLM E₁ (EuclideanSpace ℝ m))).adjoint w = 0 ∧
      (∀ j : m, 0 ≤ ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp j) ∧
      inner ℝ b w = 0 ∧
      ∀ i ∈ J₀, 0 < ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp i := by
  classical
  let A₁ : E₁ →L[ℝ] F := A.comp (prodInlCLM E₁ (EuclideanSpace ℝ m))
  let A₂ : EuclideanSpace ℝ m →L[ℝ] F := A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))
  have hAb : A₁ xtilde₁ + A₂ xtilde₂ = b := by
    simpa [A₁, A₂] using (apply_eq_add_comp A (WithLp.toLp 2 (xtilde₁, xtilde₂))).symm.trans hAtilde
  let J_pos : Set m :=
    { i ∈ J₀ | ∃ w : F, A₁.adjoint w = 0 ∧ (∀ j : m, 0 ≤ (A₂.adjoint w).ofLp j) ∧
      inner ℝ b w = 0 ∧ 0 < (A₂.adjoint w).ofLp i }
  have hw_ex : ∀ i : {i : m // i ∈ J_pos}, ∃ w : F,
      A₁.adjoint w = 0 ∧ (∀ j : m, 0 ≤ (A₂.adjoint w).ofLp j) ∧
      inner ℝ b w = 0 ∧ 0 < (A₂.adjoint w).ofLp i.val := fun i ↦ i.property.2
  choose w_of hw_A₁ hw_A₂ hw_b hw_pos using hw_ex
  let w_sum : F := ∑ i : {i : m // i ∈ J_pos}, w_of i
  have hwsum_A₁ : A₁.adjoint w_sum = 0 := by
    simp [w_sum, map_sum, hw_A₁]
  have hwsum_A₂ : ∀ j : m, 0 ≤ (A₂.adjoint w_sum).ofLp j := fun j ↦ by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hw_A₂ i j
  have hwsum_b : inner ℝ b w_sum = 0 := by
    simp [w_sum, inner_sum, hw_b]
  have hwsum_pos : ∀ i ∈ J_pos, 0 < (A₂.adjoint w_sum).ofLp i := fun i hi ↦ by
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    have hmem : (⟨i, hi⟩ : {j : m // j ∈ J_pos}) ∈ (Finset.univ : Finset {j : m // j ∈ J_pos}) :=
      Finset.mem_univ _
    have hle : (A₂.adjoint (w_of ⟨i, hi⟩)).ofLp i ≤
        ∑ k : {j : m // j ∈ J_pos}, (A₂.adjoint (w_of k)).ofLp i :=
      Finset.single_le_sum (fun k _ ↦ hw_A₂ k i) hmem
    exact lt_of_lt_of_le (hw_pos ⟨i, hi⟩) hle
  suffices hsub : J₀ ⊆ J_pos by
    exact ⟨w_sum, hwsum_A₁, hwsum_A₂, hwsum_b, fun i hi ↦ hwsum_pos i (hsub hi)⟩
  by_contra hnot
  rw [Set.not_subset] at hnot
  obtain ⟨i₀, hi₀_J₀, hi₀_not⟩ := hnot
  let J_rem : Finset m := Finset.univ.filter (fun i ↦ i ∈ J₀ ∧ i ∉ J_pos)
  have hi₀_rem : i₀ ∈ J_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_J₀, hi₀_not⟩
  let L₂ : Submodule ℝ (EuclideanSpace ℝ m) :=
    { carrier := {x₂ | ∀ i ∈ J_pos, x₂.ofLp i = 0}
      add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
      zero_mem' i _ := by simp
      smul_mem' r x hx i hi := by simp [hx i hi] }
  let F₀ : Submodule ℝ F := LinearMap.range A₁.toLinearMap ⊔ Submodule.map A₂.toLinearMap L₂
  have hb_F₀ : b ∈ F₀ := by
    rw [← hAb]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨xtilde₁, rfl⟩)
      (Submodule.mem_sup_right ⟨xtilde₂, fun i hi ↦ hxtilde₂_zero i hi.1, rfl⟩)
  let S : Set F₀ :=
    { v | ∃ (x₁ : E₁) (x₂ : EuclideanSpace ℝ m) (t : ℝ),
        x₁ ∈ K₁ ∧ x₂ ∈ nonnegOrthant m ∧ (∀ i ∈ J_pos, x₂.ofLp i = 0) ∧
        0 < t ∧ 1 ≤ ∑ i ∈ J_rem, x₂.ofLp i ∧ (v : F) = A₁ x₁ + A₂ x₂ - t • b }
  have hS_conv : Convex ℝ S := by
    rintro v₁ ⟨x₁, x₂, t₁, hx₁, hx₂, hx₂_z, ht₁, hsum₁, hv₁⟩
      v₂ ⟨y₁, y₂, t₂, hy₁, hy₂, hy₂_z, ht₂, hsum₂, hv₂⟩ α β hα hβ hαβ
    have ht_pos : 0 < α * t₁ + β * t₂ := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · rw [zero_add] at hαβ; subst hαβ; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hα' ht₁) (mul_nonneg hβ ht₂.le)
    refine ⟨α • x₁ + β • y₁, α • x₂ + β • y₂, α * t₁ + β * t₂,
      K₁.convex hx₁ hy₁ hα hβ hαβ, (nonnegOrthant m).convex hx₂ hy₂ hα hβ hαβ,
      fun i hi ↦ by simp [hx₂_z i hi, hy₂_z i hi], ht_pos, ?_, ?_⟩
    · have hsum_eq : ∑ i ∈ J_rem, (α • x₂ + β • y₂).ofLp i =
          α * (∑ i ∈ J_rem, x₂.ofLp i) + β * (∑ i ∈ J_rem, y₂.ofLp i) := by
        simp [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hsum_eq]
      nlinarith
    · change α • (v₁ : F) + β • (v₂ : F) =
        A₁ (α • x₁ + β • y₁) + A₂ (α • x₂ + β • y₂) - (α * t₁ + β * t₂) • b
      rw [hv₁, hv₂, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        smul_sub, smul_sub, smul_add, smul_add, smul_smul, smul_smul, add_smul]
      abel
  let e₀ : EuclideanSpace ℝ m := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_mem : e₀ ∈ nonnegOrthant m := fun j ↦ by
    rcases eq_or_ne j i₀ with rfl | hji <;> simp [e₀, *]
  have he₀_zero : ∀ i ∈ J_pos, e₀.ofLp i = 0 := fun i hi ↦ by
    have hne : i ≠ i₀ := fun h ↦ hi₀_not (h ▸ hi)
    simp [e₀, hne]
  have he₀_sum : ∑ i ∈ J_rem, e₀.ofLp i = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [e₀]
    · intro j _ hji; simp [e₀, hji]
    · intro h; exact False.elim (h hi₀_rem)
  have hS_ne : S.Nonempty := by
    have hv_F₀ : A₁ 0 + A₂ e₀ - (1 : ℝ) • b ∈ F₀ := by
      rw [map_zero, zero_add, one_smul]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨e₀, he₀_zero, rfl⟩) hb_F₀
    exact ⟨⟨A₁ 0 + A₂ e₀ - (1 : ℝ) • b, hv_F₀⟩,
      0, e₀, 1, K₁.zero_mem, he₀_mem, he₀_zero, zero_lt_one, he₀_sum.ge, rfl⟩
  have h0_not : (0 : F₀) ∉ S := by
    rintro ⟨x₁, x₂, t, hx₁, hx₂, _, ht, hsum, hv0⟩
    have hA_eq : A₁ x₁ + A₂ x₂ = t • b := sub_eq_zero.mp hv0.symm
    let z : WithLp 2 (E₁ × EuclideanSpace ℝ m) := t⁻¹ • WithLp.toLp 2 (x₁, x₂)
    have hz_feas : z ∈ (K₁.prodLp (nonnegOrthant m)).primalFeasible A b := by
      refine ⟨⟨K₁.smul_mem hx₁ (inv_nonneg.mpr ht.le),
        (nonnegOrthant m).smul_mem hx₂ (inv_nonneg.mpr ht.le)⟩, ?_⟩
      dsimp [z]
      rw [map_smul, apply_eq_add_comp]
      change t⁻¹ • (A₁ x₁ + A₂ x₂) = b
      rw [hA_eq, inv_smul_smul₀ ht.ne']
    have hsum0 : ∑ i ∈ J_rem, x₂.ofLp i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hiJ₀ : i ∈ J₀ := (Finset.mem_filter.mp hi).2.1
      have hzi : z.snd.ofLp i = 0 := hJ₀ z hz_feas i hiJ₀
      change t⁻¹ * x₂.ofLp i = 0 at hzi
      exact (mul_eq_zero.mp hzi).resolve_left (inv_ne_zero ht.ne')
    linarith
  obtain ⟨v₀, hv₀_ne, hv₀_sep⟩ := hS_conv.exists_ne_zero_forall_inner_nonneg hS_ne h0_not
  let u : F := v₀
  have hu_ne : u ≠ 0 := Subtype.coe_ne_coe.mpr hv₀_ne
  have hsep : ∀ (x₁ : E₁) (x₂ : EuclideanSpace ℝ m) (t : ℝ),
      x₁ ∈ K₁ → x₂ ∈ nonnegOrthant m → (∀ i ∈ J_pos, x₂.ofLp i = 0) →
      0 < t → 1 ≤ ∑ i ∈ J_rem, x₂.ofLp i →
      0 ≤ inner ℝ u (A₁ x₁ + A₂ x₂ - t • b) := fun x₁ x₂ t hx₁ hx₂ hz ht hsum ↦ by
    have hv_F₀ : A₁ x₁ + A₂ x₂ - t • b ∈ F₀ :=
      Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.mem_sup_left ⟨x₁, rfl⟩)
          (Submodule.mem_sup_right ⟨x₂, hz, rfl⟩))
        (Submodule.smul_mem _ t hb_F₀)
    have h := hv₀_sep ⟨A₁ x₁ + A₂ x₂ - t • b, hv_F₀⟩ ⟨x₁, x₂, t, hx₁, hx₂, hz, ht, hsum, rfl⟩
    simpa [u, Submodule.coe_inner] using h
  have hu_K₁ : A₁.adjoint u ∈ ProperCone.innerDual (K₁ : Set E₁) := by
    rw [mem_innerDual]; intro x₁ hx₁
    rw [A₁.adjoint_inner_right, real_inner_comm]
    refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ u (A₂ e₀ - b)) fun s hs ↦ ?_
    have h := hsep (s⁻¹ • x₁) e₀ 1 (K₁.smul_mem hx₁ (inv_nonneg.mpr hs.le)) he₀_mem he₀_zero
      zero_lt_one he₀_sum.ge
    rw [map_smul, one_smul, add_sub_assoc, inner_add_right, inner_smul_right] at h
    have hmul := mul_nonneg hs.le h
    have hsimp : s * (s⁻¹ * inner ℝ u (A₁ x₁) + inner ℝ u (A₂ e₀ - b)) =
        inner ℝ u (A₁ x₁) + s * inner ℝ u (A₂ e₀ - b) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rwa [hsimp] at hmul
  have hu_A₂ : ∀ j : m, j ∉ J_pos → 0 ≤ (A₂.adjoint u).ofLp j := fun j hj ↦ by
    have hej_in : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (A₂.adjoint u) =
        (A₂.adjoint u).ofLp j := by
      simp [PiLp.inner_apply]
    rw [← hej_in, A₂.adjoint_inner_right, real_inner_comm]
    refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ u (A₂ e₀ - b)) fun s hs ↦ ?_
    let x₂ : EuclideanSpace ℝ m := e₀ + s⁻¹ • EuclideanSpace.single j (1 : ℝ)
    have hx₂_mem : x₂ ∈ nonnegOrthant m := fun k ↦ by
      change 0 ≤ e₀.ofLp k + s⁻¹ * (EuclideanSpace.single j (1 : ℝ)).ofLp k
      refine add_nonneg (he₀_mem k) (mul_nonneg (inv_nonneg.mpr hs.le) ?_)
      rcases eq_or_ne k j with rfl | hkj <;> simp [*]
    have hx₂_zero : ∀ i ∈ J_pos, x₂.ofLp i = 0 := fun i hi ↦ by
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      change e₀.ofLp i + s⁻¹ * (EuclideanSpace.single j (1 : ℝ)).ofLp i = 0
      simp [he₀_zero i hi, hij]
    have hx₂_sum : 1 ≤ ∑ i ∈ J_rem, x₂.ofLp i := by
      have hge : ∑ i ∈ J_rem, e₀.ofLp i ≤ ∑ i ∈ J_rem, x₂.ofLp i :=
        Finset.sum_le_sum fun i _ ↦ by
          change e₀.ofLp i ≤ e₀.ofLp i + s⁻¹ * (EuclideanSpace.single j (1 : ℝ)).ofLp i
          have hnn : 0 ≤ s⁻¹ * (EuclideanSpace.single j (1 : ℝ)).ofLp i :=
            mul_nonneg (inv_nonneg.mpr hs.le)
              (by rcases eq_or_ne i j with rfl | hij <;> simp [*])
          linarith
      linarith [he₀_sum]
    have h := hsep 0 x₂ 1 K₁.zero_mem hx₂_mem hx₂_zero zero_lt_one hx₂_sum
    rw [map_zero, zero_add, one_smul] at h
    dsimp [x₂] at h
    rw [map_add, map_smul, show A₂ e₀ + s⁻¹ • A₂ (EuclideanSpace.single j (1 : ℝ)) - b =
      s⁻¹ • A₂ (EuclideanSpace.single j (1 : ℝ)) + (A₂ e₀ - b) by abel,
      inner_add_right, inner_smul_right] at h
    have hmul := mul_nonneg hs.le h
    have hsimp : s * (s⁻¹ * inner ℝ u (A₂ (EuclideanSpace.single j (1 : ℝ))) +
        inner ℝ u (A₂ e₀ - b)) =
        inner ℝ u (A₂ (EuclideanSpace.single j (1 : ℝ))) + s * inner ℝ u (A₂ e₀ - b) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rwa [hsimp] at hmul
  have hu_b_le : inner ℝ b u ≤ 0 := by
    have hneg : 0 ≤ -inner ℝ b u := by
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ u (A₂ e₀)) fun s hs ↦ ?_
      have h := hsep 0 e₀ s⁻¹ K₁.zero_mem he₀_mem he₀_zero (inv_pos.mpr hs) he₀_sum.ge
      rw [map_zero, zero_add, inner_sub_right, inner_smul_right, real_inner_comm b u] at h
      have hmul := mul_nonneg hs.le h
      have hsimp : s * (inner ℝ u (A₂ e₀) - s⁻¹ * inner ℝ b u) =
          -inner ℝ b u + s * inner ℝ u (A₂ e₀) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]; ring
      rwa [hsimp] at hmul
    linarith
  have hbu_decomp : inner ℝ b u =
      inner ℝ xtilde₁ (A₁.adjoint u) + ∑ j : m, xtilde₂.ofLp j * (A₂.adjoint u).ofLp j := by
    rw [← hAb, inner_add_left, ← A₁.adjoint_inner_right, ← A₂.adjoint_inner_right, PiLp.inner_apply]
    simp [mul_comm]
  have hterm_nn : ∀ j : m, 0 ≤ xtilde₂.ofLp j * (A₂.adjoint u).ofLp j := fun j ↦ by
    by_cases hj : j ∈ J₀
    · rw [hxtilde₂_zero j hj, zero_mul]
    · exact mul_nonneg (hxtilde₂_pos j hj).le (hu_A₂ j fun h ↦ hj h.1)
  have hx₁_nn : 0 ≤ inner ℝ xtilde₁ (A₁.adjoint u) := hu_K₁ (interior_subset hxtilde₁)
  have hsum_nn : 0 ≤ ∑ j : m, xtilde₂.ofLp j * (A₂.adjoint u).ofLp j :=
    Finset.sum_nonneg fun j _ ↦ hterm_nn j
  have hu_b_eq : inner ℝ b u = 0 := by linarith
  have hu_A₁_eq : A₁.adjoint u = 0 := by
    by_contra hne0
    have hpos := inner_pos_of_mem_interior_of_mem_innerDual hxtilde₁ hu_K₁ hne0
    linarith
  have hu_A₂_nonJ₀ : ∀ j : m, j ∉ J₀ → (A₂.adjoint u).ofLp j = 0 := fun j hj ↦ by
    have hsum0 : ∑ k : m, xtilde₂.ofLp k * (A₂.adjoint u).ofLp k = 0 := by linarith
    have hterm0 : xtilde₂.ofLp j * (A₂.adjoint u).ofLp j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm0).resolve_left (hxtilde₂_pos j hj).ne'
  have hex_rem : ∃ i₁ ∈ J_rem, 0 < (A₂.adjoint u).ofLp i₁ := by
    by_contra hno; push Not at hno
    have hu_A₂_zero : ∀ j : m, j ∉ J_pos → (A₂.adjoint u).ofLp j = 0 := fun j hj ↦ by
      by_cases hj0 : j ∈ J₀
      · have hjrem : j ∈ J_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0, hj⟩
        exact le_antisymm (hno j hjrem) (hu_A₂ j hj)
      · exact hu_A₂_nonJ₀ j hj0
    have hu_orth : u ∈ F₀ᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      rcases Submodule.mem_sup.mp hv with ⟨v₁, ⟨x₁, rfl⟩, v₂, ⟨x₂, hx₂_L₂, rfl⟩, rfl⟩
      change inner ℝ u (A₁ x₁ + A₂ x₂) = 0
      rw [inner_add_right, real_inner_comm (A₁ x₁) u, ← A₁.adjoint_inner_right, hu_A₁_eq,
        inner_zero_right, zero_add, real_inner_comm (A₂ x₂) u, ← A₂.adjoint_inner_right,
        PiLp.inner_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      by_cases hj : j ∈ J_pos
      · rw [hx₂_L₂ j hj, mul_zero]
      · rw [hu_A₂_zero j hj, zero_mul]
    have hsq : inner ℝ u u = 0 := (Submodule.mem_orthogonal' F₀ u).mp hu_orth u v₀.property
    exact hu_ne (real_inner_self_nonpos.mp hsq.le)
  obtain ⟨i₁, hi₁_rem, hi₁_pos⟩ := hex_rem
  let fM : m → ℝ := fun j ↦ max 0 (-(A₂.adjoint u).ofLp j / (A₂.adjoint w_sum).ofLp j)
  let M : ℝ := ∑ j ∈ Finset.univ.filter (· ∈ J_pos), fM j
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  let w : F := u + M • w_sum
  have hw_mem : i₁ ∈ J_pos := by
    refine ⟨(Finset.mem_filter.mp hi₁_rem).2.1, w, ?_, ?_, ?_, ?_⟩
    · simp [w, hu_A₁_eq, hwsum_A₁]
    · intro j
      rw [map_add, map_smul]
      change 0 ≤ (A₂.adjoint u).ofLp j + M * (A₂.adjoint w_sum).ofLp j
      by_cases hj : j ∈ J_pos
      · have hwj_pos : 0 < (A₂.adjoint w_sum).ofLp j := hwsum_pos j hj
        have hM_ge : -(A₂.adjoint u).ofLp j / (A₂.adjoint w_sum).ofLp j ≤ M :=
          (le_max_right 0 _).trans <|
            Finset.single_le_sum (f := fM) (fun _ _ ↦ le_max_left _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hmul := mul_le_mul_of_nonneg_right hM_ge hwj_pos.le
        rw [div_mul_cancel₀ _ hwj_pos.ne'] at hmul
        linarith
      · exact add_nonneg (hu_A₂ j hj) (mul_nonneg hM_nn (hwsum_A₂ j))
    · rw [inner_add_right, inner_smul_right, hu_b_eq, hwsum_b, mul_zero, add_zero]
    · rw [map_add, map_smul]
      change 0 < (A₂.adjoint u).ofLp i₁ + M * (A₂.adjoint w_sum).ofLp i₁
      linarith [mul_nonneg hM_nn (hwsum_A₂ i₁)]
  exact (Finset.mem_filter.mp hi₁_rem).2.2 hw_mem

end MixedSlaterStrongDualityHelpers

end ProperCone

@[expose] public section

namespace ProperCone

section MixedSlaterStrongDuality
variable {E₁ m F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [Fintype m] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Mixed Slater–polyhedral conic dual attainment**: over a complete real Hilbert space `E₁`, a
finite index type `m`, and a finite-dimensional real inner product space `F`, if
`K₁.HasMixedPrimalSlater m A b` and `⊥ < (K₁.prodLp (nonnegOrthant m)).primalOptVal A b c`, then
there exists a dual optimal `y* : F` attaining `(⟨b, y*⟩ : EReal) = primalOptVal`. -/
theorem HasMixedPrimalSlater.exists_isDualOptimal_of_bot_lt_primalOptVal
    {K₁ : ProperCone ℝ E₁} {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    {c : WithLp 2 (E₁ × EuclideanSpace ℝ m)}
    (hM : K₁.HasMixedPrimalSlater m A b)
    (hfin : ⊥ < (K₁.prodLp (nonnegOrthant m)).primalOptVal A b c) :
    ∃ y, (K₁.prodLp (nonnegOrthant m)).IsDualOptimal A b c y ∧
      (inner ℝ b y : EReal) = (K₁.prodLp (nonnegOrthant m)).primalOptVal A b c := by
  classical
  let K := K₁.prodLp (nonnegOrthant m)
  obtain ⟨xbar₁, hxbar₁_int, xbar₂, hxbar₂_mem, hAbar⟩ := hM
  let J₀ : Set m := { i : m | ∀ z ∈ K.primalFeasible A b, z.snd.ofLp i = 0 }
  let m' := { i : m // i ∉ J₀ }
  have hex_pos : ∀ i : m', ∃ z ∈ K.primalFeasible A b, 0 < z.snd.ofLp i.val := fun i ↦ by
    have hnot : ¬ ∀ z ∈ K.primalFeasible A b, z.snd.ofLp i.val = 0 := i.property
    push Not at hnot
    obtain ⟨z, hz, hne⟩ := hnot
    exact ⟨z, hz, lt_of_le_of_ne' (hz.1.2 i.val) hne⟩
  choose z_pos hz_feas hz_pos using hex_pos
  let N : ℝ := (Fintype.card m' : ℝ) + 1
  have hN : 0 < N := by positivity
  let xtilde₁ : E₁ := N⁻¹ • (xbar₁ + ∑ i : m', (z_pos i).fst)
  let xtilde₂ : EuclideanSpace ℝ m := N⁻¹ • (xbar₂ + ∑ i : m', (z_pos i).snd)
  let ztilde : WithLp 2 (E₁ × EuclideanSpace ℝ m) := WithLp.toLp 2 (xtilde₁, xtilde₂)
  have hsum_K₁ : ∑ i : m', (z_pos i).fst ∈ K₁ := by
    have hmem : ∀ s : Finset m', ∑ i ∈ s, (z_pos i).fst ∈ K₁ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact K₁.add_mem (hz_feas a).1.1 ih
    exact hmem Finset.univ
  have hxtilde₁_int : xtilde₁ ∈ interior (K₁ : Set E₁) := by
    have hadd : (∑ i : m', (z_pos i).fst) + (1 : ℝ) • xbar₁ ∈ interior (K₁ : Set E₁) :=
      add_smul_mem_interior hsum_K₁ hxbar₁_int zero_lt_one
    rw [one_smul, add_comm] at hadd
    exact smul_mem_interior hadd (inv_pos.mpr hN)
  have hxtilde₂_mem : xtilde₂ ∈ nonnegOrthant m := fun j ↦ by
    change 0 ≤ N⁻¹ * (xbar₂.ofLp j + (∑ i : m', (z_pos i).snd).ofLp j)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.mpr hN.le)
      (add_nonneg (hxbar₂_mem j) (Finset.sum_nonneg fun i _ ↦ (hz_feas i).1.2 j))
  have hAtilde : A ztilde = b := by
    have hz_eq : ztilde = N⁻¹ • (WithLp.toLp 2 (xbar₁, xbar₂) + ∑ i : m', z_pos i) := by
      refine prodLp_ext ?_ ?_
      · change N⁻¹ • (xbar₁ + ∑ i : m', (WithLp.fstL 2 ℝ E₁ (EuclideanSpace ℝ m)) (z_pos i)) =
          N⁻¹ • (xbar₁ + (WithLp.fstL 2 ℝ E₁ (EuclideanSpace ℝ m)) (∑ i : m', z_pos i))
        rw [map_sum]
      · change N⁻¹ • (xbar₂ + ∑ i : m', (WithLp.sndL 2 ℝ E₁ (EuclideanSpace ℝ m)) (z_pos i)) =
          N⁻¹ • (xbar₂ + (WithLp.sndL 2 ℝ E₁ (EuclideanSpace ℝ m)) (∑ i : m', z_pos i))
        rw [map_sum]
    rw [hz_eq, map_smul, map_add, hAbar, map_sum]
    have hsum_b : ∑ i : m', A (z_pos i) = (Fintype.card m' : ℝ) • b := by
      simp only [fun i ↦ (hz_feas i).2, Finset.sum_const, Finset.card_univ]
      exact (Nat.cast_smul_eq_nsmul ℝ (Fintype.card m') b).symm
    rw [hsum_b, show b + (Fintype.card m' : ℝ) • b = N • b by
      dsimp [N]; rw [add_smul, one_smul, add_comm], inv_smul_smul₀ hN.ne']
  have hztilde_feas : ztilde ∈ K.primalFeasible A b :=
    ⟨⟨interior_subset hxtilde₁_int, hxtilde₂_mem⟩, hAtilde⟩
  have hxtilde₂_zero : ∀ i ∈ J₀, xtilde₂.ofLp i = 0 := fun i hi ↦ hi ztilde hztilde_feas
  have hxtilde₂_pos : ∀ i : m, i ∉ J₀ → 0 < xtilde₂.ofLp i := fun i hi ↦ by
    change 0 < N⁻¹ * (xbar₂.ofLp i + (∑ k : m', (z_pos k).snd).ofLp i)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine mul_pos (inv_pos.mpr hN) ?_
    have hle : (z_pos ⟨i, hi⟩).snd.ofLp i ≤ ∑ k : m', (z_pos k).snd.ofLp i :=
      Finset.single_le_sum (f := fun k : m' ↦ (z_pos k).snd.ofLp i)
        (fun k _ ↦ (hz_feas k).1.2 i) (Finset.mem_univ (⟨i, hi⟩ : m'))
    linarith [hxbar₂_mem i, hz_pos ⟨i, hi⟩]
  -- Build isometric inclusion `ι` from the active-complement space into `WithLp 2 (E₁ × ℝ^m)`
  let ι_m : EuclideanSpace ℝ m' →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i ↦ if h : i ∉ J₀ then v.ofLp ⟨i, h⟩ else 0
        map_add' v₁ v₂ := by ext i; dsimp; split_ifs <;> simp
        map_smul' r v := by ext i; dsimp; split_ifs <;> simp }
  let res_m : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m' :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i : m' ↦ v.ofLp i.val
        map_add' v₁ v₂ := by ext i; simp
        map_smul' r v := by ext i; simp }
  have hι_adj_m : ι_m.adjoint = res_m := by
    apply ContinuousLinearMap.ext; intro y
    apply ext_inner_left ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    have hsum : ∑ i : m, (if h : i ∉ J₀ then v.ofLp ⟨i, h⟩ else 0) * y.ofLp i =
        ∑ i : m', v.ofLp i * y.ofLp i.val := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : m ↦ i ∉ J₀)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : m ↦ ¬ i ∉ J₀),
          (if h : i ∉ J₀ then v.ofLp ⟨i, h⟩ else 0) * y.ofLp i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : ¬ i ∉ J₀ := (Finset.mem_filter.mp hi).2
          simp [hnot]
      rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter (fun i : m ↦ i ∉ J₀))]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun i ↦ ?_
      have hi : i.val ∉ J₀ := (Finset.mem_filter.mp i.property).2
      simp only [dite_eq_left hi]
      rfl
    simpa [ι_m, res_m, mul_comm] using hsum
  let ι : WithLp 2 (E₁ × EuclideanSpace ℝ m') →L[ℝ] WithLp 2 (E₁ × EuclideanSpace ℝ m) :=
    (prodInlCLM E₁ (EuclideanSpace ℝ m)).comp (WithLp.fstL 2 ℝ E₁ (EuclideanSpace ℝ m')) +
      (prodInrCLM E₁ (EuclideanSpace ℝ m)).comp
        (ι_m.comp (WithLp.sndL 2 ℝ E₁ (EuclideanSpace ℝ m')))
  let res : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] WithLp 2 (E₁ × EuclideanSpace ℝ m') :=
    (prodInlCLM E₁ (EuclideanSpace ℝ m')).comp (WithLp.fstL 2 ℝ E₁ (EuclideanSpace ℝ m)) +
      (prodInrCLM E₁ (EuclideanSpace ℝ m')).comp
        (res_m.comp (WithLp.sndL 2 ℝ E₁ (EuclideanSpace ℝ m)))
  have hι_apply (u : WithLp 2 (E₁ × EuclideanSpace ℝ m')) :
      ι u = WithLp.toLp 2 (u.fst, ι_m u.snd) := by
    refine prodLp_ext ?_ ?_ <;> simp [ι, prodInlCLM_apply, prodInrCLM_apply]
  have hres_apply (z : WithLp 2 (E₁ × EuclideanSpace ℝ m)) :
      res z = WithLp.toLp 2 (z.fst, res_m z.snd) := by
    refine prodLp_ext ?_ ?_ <;> simp [res, prodInlCLM_apply, prodInrCLM_apply]
  have hι_adj : ι.adjoint = res := by
    apply ContinuousLinearMap.ext; intro z
    apply ext_inner_left ℝ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, hι_apply, hres_apply,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply, ← hι_adj_m]
    change inner ℝ u.fst z.fst + inner ℝ (ι_m u.snd) z.snd =
      inner ℝ u.fst z.fst + inner ℝ u.snd (ι_m.adjoint z.snd)
    rw [ContinuousLinearMap.adjoint_inner_right]
  let K_red := K₁.prodLp (nonnegOrthant m')
  let A_red : WithLp 2 (E₁ × EuclideanSpace ℝ m') →L[ℝ] F := A.comp ι
  let c_red : WithLp 2 (E₁ × EuclideanSpace ℝ m') := res c
  have hopt_eq : K_red.primalOptVal A_red b c_red = K.primalOptVal A b c := by
    have himg : ((fun u ↦ (inner ℝ c_red u : EReal)) '' K_red.primalFeasible A_red b) =
        ((fun z ↦ (inner ℝ c z : EReal)) '' K.primalFeasible A b) := by
      ext v
      simp only [Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, rfl⟩
        refine ⟨ι u, ⟨⟨?_, ?_⟩, hu.2⟩, ?_⟩
        · rw [hι_apply]; exact hu.1.1
        · rw [hι_apply]
          intro j
          simp only [WithLp.toLp_snd, ι_m, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
          by_cases hj : j ∉ J₀
          · simp only [dite_eq_left hj]; exact hu.1.2 ⟨j, hj⟩
          · simp only [dite_eq_right hj]; exact le_rfl
        · congr 1
          change inner ℝ c (ι u) = inner ℝ (res c) u
          rw [← hι_adj, ContinuousLinearMap.adjoint_inner_left]
      · rintro ⟨z, hz, rfl⟩
        have hιres : ι (res z) = z := by
          rw [hι_apply, hres_apply]
          refine prodLp_ext rfl ?_
          ext j
          simp only [WithLp.toLp_snd, ι_m, res_m, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
          by_cases hj : j ∉ J₀
          · simp [dite_eq_left hj]
          · simp only [dite_eq_right hj]
            have hj' : j ∈ J₀ := by simpa using hj
            exact (hj' z hz).symm
        refine ⟨res z, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [hres_apply]; exact hz.1.1
        · rw [hres_apply]; intro j; exact hz.1.2 j.val
        · change A (ι (res z)) = b; rw [hιres, hz.2]
        · congr 1
          change inner ℝ (res c) (res z) = inner ℝ c z
          rw [← hι_adj, ContinuousLinearMap.adjoint_inner_left, hι_adj, hιres]
    rw [primalOptVal_def, primalOptVal_def, himg]
  have hP_red : K_red.HasPrimalSlater A_red b := by
    refine ⟨res ztilde, ?_, ?_⟩
    · rw [mem_interior_prodLp_iff, hres_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        mem_interior_nonnegOrthant_iff]
      exact ⟨hxtilde₁_int, fun i ↦ hxtilde₂_pos i.val i.property⟩
    · have hιres : ι (res ztilde) = ztilde := by
        rw [hι_apply, hres_apply]
        refine prodLp_ext rfl ?_
        ext j
        simp only [WithLp.toLp_snd, ι_m, res_m, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        by_cases hj : j ∉ J₀
        · simp [dite_eq_left hj]
        · simp only [dite_eq_right hj]
          have hj' : j ∈ J₀ := by simpa using hj
          exact (hxtilde₂_zero j hj').symm
      change A (ι (res ztilde)) = b
      rw [hιres, hAtilde]
  obtain ⟨y₀, hy₀_opt, hy₀_eq⟩ :=
    hP_red.exists_isDualOptimal_of_bot_lt_primalOptVal (hopt_eq.symm ▸ hfin)
  have hy₀_feas : y₀ ∈ K_red.dualFeasible A_red c_red := hy₀_opt.1
  rw [mem_dualFeasible_iff, innerDual_prodLp, (isSelfDual_nonnegOrthant m').innerDual_eq,
    mem_prodLp_iff] at hy₀_feas
  have hAred_adj : A_red.adjoint y₀ = res (A.adjoint y₀) := by
    dsimp [A_red]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hι_adj]
  have hy₀_fst : c.fst - (A.adjoint y₀).fst ∈ ProperCone.innerDual (K₁ : Set E₁) := by
    have h1 := hy₀_feas.1
    rw [hAred_adj] at h1
    simpa [c_red, hres_apply] using h1
  have hy₀_snd : ∀ j : m, j ∉ J₀ → 0 ≤ (c.snd - (A.adjoint y₀).snd).ofLp j := fun j hj ↦ by
    have h2 := hy₀_feas.2 ⟨j, hj⟩
    rw [hAred_adj] at h2
    simpa [c_red, hres_apply, res_m] using h2
  obtain ⟨w, hw_A₁, hw_A₂, hw_b, hw_pos⟩ :=
    exists_active_face_certificate J₀ (fun z hz i hi ↦ hi z hz)
      hxtilde₁_int hxtilde₂_pos hxtilde₂_zero hAtilde
  let gM : m → ℝ := fun i ↦
    max 0 (-(c.snd - (A.adjoint y₀).snd).ofLp i /
      ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp i)
  let M : ℝ := ∑ i ∈ Finset.univ.filter (· ∈ J₀), gM i
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  let ystar : F := y₀ - M • w
  have hystar_feas : ystar ∈ K.dualFeasible A c := by
    rw [mem_dualFeasible_iff, innerDual_prodLp, (isSelfDual_nonnegOrthant m).innerDual_eq,
      mem_prodLp_iff]
    refine ⟨?_, ?_⟩
    · have hfst : (c - A.adjoint ystar).fst = c.fst - (A.adjoint y₀).fst := by
        rw [WithLp.sub_fst, map_sub, map_smul, WithLp.sub_fst, WithLp.smul_fst,
          adjoint_fst_eq A w, hw_A₁, smul_zero, sub_zero]
      rw [hfst]; exact hy₀_fst
    · intro j
      have hsnd : (c - A.adjoint ystar).snd.ofLp j =
          (c.snd - (A.adjoint y₀).snd).ofLp j +
            M * ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp j := by
        rw [WithLp.sub_snd, map_sub, map_smul, WithLp.sub_snd, WithLp.smul_snd,
          adjoint_snd_eq A w]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsnd]
      by_cases hj : j ∈ J₀
      · have hwj_pos :
            0 < ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp j := hw_pos j hj
        have hM_ge : -(c.snd - (A.adjoint y₀).snd).ofLp j /
            ((A.comp (prodInrCLM E₁ (EuclideanSpace ℝ m))).adjoint w).ofLp j ≤ M :=
          (le_max_right 0 _).trans <|
            Finset.single_le_sum (f := gM) (fun _ _ ↦ le_max_left _ _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        have hmul := mul_le_mul_of_nonneg_right hM_ge hwj_pos.le
        rw [div_mul_cancel₀ _ hwj_pos.ne'] at hmul
        linarith
      · exact add_nonneg (hy₀_snd j hj) (mul_nonneg hM_nn (hw_A₂ j))
  have hystar_val : inner ℝ b ystar = inner ℝ b y₀ := by
    simp [ystar, inner_sub_right, inner_smul_right, hw_b]
  have heq_primal : (inner ℝ b ystar : EReal) = K.primalOptVal A b c := by
    rw [hystar_val, hy₀_eq, hopt_eq]
  have heq_dual : K.dualOptVal A b c = (inner ℝ b ystar : EReal) :=
    le_antisymm ((K.dualOptVal_le_primalOptVal A b c).trans_eq heq_primal.symm)
      (le_dualOptVal_of_mem hystar_feas)
  exact ⟨ystar, isDualOptimal_iff_dualOptVal_eq.mpr ⟨hystar_feas, heq_dual⟩, heq_primal⟩

/-- **Mixed Slater–polyhedral conic strong duality**: `K₁.HasMixedPrimalSlater m A b` implies zero
conic duality gap in `EReal` for `K₁.prodLp (ProperCone.nonnegOrthant m)`. -/
theorem HasMixedPrimalSlater.dualOptVal_eq_primalOptVal
    {K₁ : ProperCone ℝ E₁} {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    {c : WithLp 2 (E₁ × EuclideanSpace ℝ m)} (hM : K₁.HasMixedPrimalSlater m A b) :
    (K₁.prodLp (nonnegOrthant m)).dualOptVal A b c =
      (K₁.prodLp (nonnegOrthant m)).primalOptVal A b c := by
  rcases eq_bot_or_bot_lt ((K₁.prodLp (nonnegOrthant m)).primalOptVal A b c) with hbot | hfin
  · exact le_antisymm ((K₁.prodLp (nonnegOrthant m)).dualOptVal_le_primalOptVal A b c)
      (hbot ▸ bot_le)
  · obtain ⟨y, hyOpt, hyEq⟩ := hM.exists_isDualOptimal_of_bot_lt_primalOptVal hfin
    exact (isDualOptimal_iff_dualOptVal_eq.mp hyOpt).2.trans hyEq

/-- Under mixed primal Slater feasibility and nonempty dual feasible set (with `F`
finite-dimensional), a dual optimal solution exists and attains the primal optimal value. -/
theorem HasMixedPrimalSlater.exists_isDualOptimal_of_dualFeasible_nonempty
    {K₁ : ProperCone ℝ E₁} {A : WithLp 2 (E₁ × EuclideanSpace ℝ m) →L[ℝ] F} {b : F}
    {c : WithLp 2 (E₁ × EuclideanSpace ℝ m)} (hM : K₁.HasMixedPrimalSlater m A b)
    (hD : ((K₁.prodLp (nonnegOrthant m)).dualFeasible A c).Nonempty) :
    ∃ y, (K₁.prodLp (nonnegOrthant m)).IsDualOptimal A b c y ∧
      (inner ℝ b y : EReal) = (K₁.prodLp (nonnegOrthant m)).primalOptVal A b c :=
  hM.exists_isDualOptimal_of_bot_lt_primalOptVal
    (bot_lt_primalOptVal_of_dualFeasible_nonempty hD)
end MixedSlaterStrongDuality

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- The unit slice of `ProperCone.secondOrderCone E` is the closed unit ball
`Metric.closedBall 0 1`. -/
@[simp] theorem unitSlice_secondOrderCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (secondOrderCone E).unitSlice = Metric.closedBall (0 : E) 1 := by
  ext u
  simp [Metric.mem_closedBall, dist_zero_right]

/-- `ProperCone.secondOrderCone E` has trivial zero slice over every real normed space `E`. -/
theorem hasTrivialZeroSlice_secondOrderCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (secondOrderCone E).HasTrivialZeroSlice := fun u hu ↦ by
  rw [mem_secondOrderCone_iff] at hu
  exact norm_le_zero_iff.mp hu

/-- The closed first-coordinate halfspace `{z : WithLp 2 (ℝ × E) | 0 ≤ z.fst}`, serving as a
sharpness witness with noncompact unit slice and nontrivial zero slice whenever `E` is
nontrivial. -/
def fstNonnegCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ProperCone ℝ (WithLp 2 (ℝ × E)) where
  carrier := {z | 0 ≤ z.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst] at ha hb ⊢
    exact add_nonneg ha hb
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change 0 ≤ c.val * a.fst
    exact mul_nonneg c.val_nonneg ha
  isClosed' := isClosed_Ici.preimage (WithLp.fstL 2 ℝ ℝ E).continuous

/-- Definitional carrier equality for `ProperCone.fstNonnegCone E`. -/
lemma fstNonnegCone_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (fstNonnegCone E : Set (WithLp 2 (ℝ × E))) = {z | 0 ≤ z.fst} := rfl

/-- Membership in `ProperCone.fstNonnegCone E` means `0 ≤ z.fst`. -/
@[simp, grind =] lemma mem_fstNonnegCone_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : WithLp 2 (ℝ × E)} : z ∈ fstNonnegCone E ↔ 0 ≤ z.fst := .rfl

/-- The unit slice of `ProperCone.fstNonnegCone E` is the entire space `Set.univ`. -/
@[simp] theorem unitSlice_fstNonnegCone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (fstNonnegCone E).unitSlice = Set.univ := by
  ext u; simp

/-- Sharpness witness for unit-slice compactness and zero-slice recession: on `ℝ²`,
`secondOrderCone (EuclideanSpace ℝ (Fin 2))` has trivial zero slice, compact unit slice, and
nonnegative first coordinate, whereas `fstNonnegCone ℝ` fails trivial zero slice and has
noncompact unit slice. -/
theorem unitSlice_sharpness_witness :
    (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasTrivialZeroSlice ∧
      IsCompact (secondOrderCone (EuclideanSpace ℝ (Fin 2))).unitSlice ∧
      (∀ z ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)), 0 ≤ z.fst) ∧
      ¬ (fstNonnegCone ℝ).HasTrivialZeroSlice ∧
      ¬ IsCompact (fstNonnegCone ℝ).unitSlice := by
  have hsoc_zero : (secondOrderCone (EuclideanSpace ℝ (Fin 2))).HasTrivialZeroSlice :=
    hasTrivialZeroSlice_secondOrderCone _
  have hsoc_ne : (secondOrderCone (EuclideanSpace ℝ (Fin 2))).unitSlice.Nonempty :=
    ⟨0, by simp⟩
  have hsoc_comp : IsCompact (secondOrderCone (EuclideanSpace ℝ (Fin 2))).unitSlice :=
    (isCompact_unitSlice_iff_hasTrivialZeroSlice hsoc_ne).mpr hsoc_zero
  have hsoc_fst : ∀ z ∈ secondOrderCone (EuclideanSpace ℝ (Fin 2)), 0 ≤ z.fst :=
    fst_nonneg_of_mem_of_isSalient_of_hasTrivialZeroSlice
      isSalient_secondOrderCone hsoc_zero hsoc_ne
  have hhalf_not_zero : ¬ (fstNonnegCone ℝ).HasTrivialZeroSlice := fun h ↦
    one_ne_zero (h (1 : ℝ) (by simp))
  have hhalf_not_comp : ¬ IsCompact (fstNonnegCone ℝ).unitSlice := fun hc ↦
    hhalf_not_zero ((isCompact_unitSlice_iff_hasTrivialZeroSlice ⟨0, by simp⟩).mp hc)
  exact ⟨hsoc_zero, hsoc_comp, hsoc_fst, hhalf_not_zero, hhalf_not_comp⟩

/-- Linear constraint operator `(x₁, x₂) ↦ !₂[x₁.fst, x₂ 0 + x₂ 1]` on
`WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2))`, used to separate
`ProperCone.HasMixedPrimalSlater` from `ProperCone.HasPrimalSlater`. -/
noncomputable def mixedSlaterWitnessMap :
    WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun z := !₂[z.fst.fst, z.snd.ofLp 0 + z.snd.ofLp 1]
      map_add' z₁ z₂ := by
        ext i
        fin_cases i
        · simp
        · simp; ring
      map_smul' r z := by
        ext i
        fin_cases i
        · simp
        · simp; ring }

/-- Definitional formula for `ProperCone.mixedSlaterWitnessMap`. -/
lemma mixedSlaterWitnessMap_def (z :
    WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2))) :
    mixedSlaterWitnessMap z = !₂[z.fst.fst, z.snd.ofLp 0 + z.snd.ofLp 1] := rfl

/-- Coordinate evaluation of `ProperCone.mixedSlaterWitnessMap`. -/
@[simp, grind =] lemma mixedSlaterWitnessMap_apply (z :
    WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2))) :
    mixedSlaterWitnessMap z = !₂[z.fst.fst, z.snd.ofLp 0 + z.snd.ofLp 1] := rfl

/-- Non-vacuity and separation witness for mixed primal Slater duality: on
`K₁ = secondOrderCone (EuclideanSpace ℝ (Fin 1))` paired with `nonnegOrthant (Fin 2)`, the
constraints force the orthant variable to `0` so full `HasPrimalSlater` fails, yet
`HasMixedPrimalSlater` holds and yields exact zero duality gap and dual attainment even with a
negative cost coordinate on the active orthant block. -/
theorem mixedSlater_separation_witness :
    let K₁ := secondOrderCone (EuclideanSpace ℝ (Fin 1))
    let K := K₁.prodLp (nonnegOrthant (Fin 2))
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let c : WithLp 2 (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 2)) :=
      WithLp.toLp 2 (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))), !₂[1, -1])
    K₁.HasMixedPrimalSlater (Fin 2) mixedSlaterWitnessMap b ∧
      ¬ K.HasPrimalSlater mixedSlaterWitnessMap b ∧
      K.dualOptVal mixedSlaterWitnessMap b c = K.primalOptVal mixedSlaterWitnessMap b c ∧
      ∃ y, K.IsDualOptimal mixedSlaterWitnessMap b c y ∧
        (inner ℝ b y : EReal) = K.primalOptVal mixedSlaterWitnessMap b c := by
  intro K₁ K b c
  have hM : K₁.HasMixedPrimalSlater (Fin 2) mixedSlaterWitnessMap b := by
    refine ⟨WithLp.toLp 2 ((1 : ℝ), 0), ?_, 0, (nonnegOrthant (Fin 2)).zero_mem, ?_⟩
    · rw [mem_interior_secondOrderCone_iff]; simp
    · ext i; fin_cases i <;> simp [b]
  have hnotP : ¬ K.HasPrimalSlater mixedSlaterWitnessMap b := by
    rintro ⟨z, hz_int, hzA⟩
    rw [mem_interior_prodLp_iff, mem_interior_nonnegOrthant_iff] at hz_int
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hzA
    simp only [mixedSlaterWitnessMap_apply, b, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith [hz_int.2 0, hz_int.2 1]
  have hbot : ⊥ < K.primalOptVal mixedSlaterWitnessMap b c := by
    have hge : (1 : EReal) ≤ K.primalOptVal mixedSlaterWitnessMap b c := by
      rw [le_primalOptVal_iff]
      intro z hz
      have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hz.2
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hz.2
      simp only [mixedSlaterWitnessMap_apply, b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hz20 : z.snd.ofLp 0 = 0 := by linarith [hz.1.2 0, hz.1.2 1]
      have hz21 : z.snd.ofLp 1 = 0 := by linarith [hz.1.2 0, hz.1.2 1]
      have hval : inner ℝ c z = 1 := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        have h2 : inner ℝ c.snd z.snd = 0 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [hz20, hz21]
        change inner ℝ c.fst.fst z.fst.fst + inner ℝ c.fst.snd z.fst.snd + inner ℝ c.snd z.snd = 1
        rw [h2]
        simp [c, h0]
      exact EReal.coe_le_coe_iff.mpr hval.ge
    exact (EReal.bot_lt_coe (1 : ℝ)).trans_le hge
  exact ⟨hM, hnotP, hM.dualOptVal_eq_primalOptVal,
    hM.exists_isDualOptimal_of_bot_lt_primalOptVal hbot⟩
end Witnesses

end ProperCone
