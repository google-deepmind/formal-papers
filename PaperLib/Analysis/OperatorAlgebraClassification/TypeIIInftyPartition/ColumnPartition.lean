module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection

/-!
# Countable Orthogonal Column Partitions in Type $\mathrm{II}_\infty$ Factors

Foundations (under standard Lean axioms) for countable orthogonal column partial-isometry partitions
of unity
(`VonNeumannAlgebra.IsColumnPartition`) in concrete von Neumann algebras on Hilbert spaces:

* Matrix-unit algebraic calculus for `IsColumnPartition` (partial-isometry property, initial/final
  projection absorption, pairwise orthogonality of column ranges, and Murray–von Neumann
  equivalence to the anchor projection).
* Countability of any family of pairwise orthogonal nonzero $*$-projections in a concrete von
  Neumann algebra on a separable Hilbert space.
* Zorn maximal orthogonal exhaustion and halving subequivalence $1 \precsim_M \bigvee_n q_n$ for a
  unit-dimension projection in any separable Type $\mathrm{II}_\infty$ factor, without assuming
  $\sigma$-additivity of the dimension function.
* Construction of a full countable column partition `IsColumnPartition` from
  $\bigvee_n q_n \sim_M 1$.
* Concrete `[Nontrivial]` positive and negative witnesses on $\mathcal{B}(\ell^2(\mathbb{N}))$.

## Main declarations

* `VonNeumannAlgebra.IsColumnPartition`, `VonNeumannAlgebra.isColumnPartition_def`,
  `VonNeumannAlgebra.isColumnPartition_iff`: countable orthogonal column partial-isometry partition
  of unity anchored at a projection $e_0$, together with accessor and matrix-unit calculus lemmas
  (`IsColumnPartition.isStarProjection_proj`, `IsColumnPartition.isStarProjection_anchor`,
  `IsColumnPartition.proj_zero`, `IsColumnPartition.orthog_proj`, `IsColumnPartition.hasSum_proj`,
  `IsColumnPartition.iso_zero`, `IsColumnPartition.star_iso_mul_self`,
  `IsColumnPartition.iso_mul_star_self`, `IsColumnPartition.iso_mul_proj_zero`,
  `IsColumnPartition.iso_mul_anchor`, `IsColumnPartition.proj_mul_iso`,
  `IsColumnPartition.isPartialIsometry_iso`, `IsColumnPartition.murrayVonNeumannEquiv_proj`,
  `IsColumnPartition.star_iso_mul_iso_of_ne`).
* `VonNeumannAlgebra.countable_orthog_projections_of_separableSpace`: every pairwise orthogonal
  family of nonzero $*$-projections on a separable Hilbert space is countable.
* `VonNeumannAlgebra.exists_countable_orthog_equiv_family_of_isTypeIIInftyFactor`: Zorn exhaustion
  and halving producing a countable pairwise orthogonal family equivalent to a unit-dimension
  projection with $1 \precsim_M \bigvee_n q_n$ in any separable Type $\mathrm{II}_\infty$ factor.
* `VonNeumannAlgebra.exists_isColumnPartition_of_projSupFamily_equiv_one`: upgrading an orthogonal
  equivalent family satisfying $\bigvee_n q_n \sim_M 1$ to a full `IsColumnPartition`.
* `VonNeumannAlgebra.exists_isColumnPartition_top_lp_nat`,
  `VonNeumannAlgebra.not_isColumnPartition_zero_top_lp_nat`: positive and negative non-vacuity
  witnesses on $\mathcal{B}(\ell^2(\mathbb{N}))$.
-/

open scoped ENNReal InnerProductSpace
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

@[expose] public section

/-! ### Countable Orthogonal Column Partitions and Matrix-Unit Calculus -/

section ColumnPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A countable orthogonal column partial-isometry partition of unity in a concrete von Neumann
algebra `M : VonNeumannAlgebra H` anchored at `e₀ : M`: pairwise orthogonal $*$-projections
`proj : ℕ → M` summing strongly to `1` with `proj 0 = e₀`, accompanied by partial isometries
`iso : ℕ → M` satisfying `iso 0 = proj 0`, `(iso n)* * iso n = proj 0`, and
`iso n * (iso n)* = proj n`. -/
def IsColumnPartition (M : VonNeumannAlgebra H) (e₀ : M) (proj iso : ℕ → M) : Prop :=
  (∀ n, IsStarProjection (proj n)) ∧
    proj 0 = e₀ ∧
    (∀ i j, i ≠ j → proj i * proj j = 0) ∧
    (∀ x : H, HasSum (fun n ↦ (proj n : H →L[ℂ] H) x) x) ∧
    iso 0 = proj 0 ∧
    (∀ n, star (iso n) * iso n = proj 0) ∧
    (∀ n, iso n * star (iso n) = proj n)

/-- Definitional unfolding of `VonNeumannAlgebra.IsColumnPartition`. -/
lemma isColumnPartition_def (M : VonNeumannAlgebra H) (e₀ : M) (proj iso : ℕ → M) :
    IsColumnPartition M e₀ proj iso =
      ((∀ n, IsStarProjection (proj n)) ∧
        proj 0 = e₀ ∧
        (∀ i j, i ≠ j → proj i * proj j = 0) ∧
        (∀ x : H, HasSum (fun n ↦ (proj n : H →L[ℂ] H) x) x) ∧
        iso 0 = proj 0 ∧
        (∀ n, star (iso n) * iso n = proj 0) ∧
        (∀ n, iso n * star (iso n) = proj n)) := rfl

/-- Characterization equivalence for `VonNeumannAlgebra.IsColumnPartition`. -/
@[grind =]
lemma isColumnPartition_iff {M : VonNeumannAlgebra H} {e₀ : M} {proj iso : ℕ → M} :
    IsColumnPartition M e₀ proj iso ↔
      (∀ n, IsStarProjection (proj n)) ∧
        proj 0 = e₀ ∧
        (∀ i j, i ≠ j → proj i * proj j = 0) ∧
        (∀ x : H, HasSum (fun n ↦ (proj n : H →L[ℂ] H) x) x) ∧
        iso 0 = proj 0 ∧
        (∀ n, star (iso n) * iso n = proj 0) ∧
        (∀ n, iso n * star (iso n) = proj n) := Iff.rfl

section Accessors

variable {M : VonNeumannAlgebra H} {e₀ : M} {proj iso : ℕ → M}

/-- Every component `proj n` of a column partition is a $*$-projection. -/
lemma IsColumnPartition.isStarProjection_proj (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    IsStarProjection (proj n) := h.1 n

/-- The `0`-th projection of a column partition equals its anchor `e₀`. -/
lemma IsColumnPartition.proj_zero (h : IsColumnPartition M e₀ proj iso) : proj 0 = e₀ := h.2.1

/-- The anchor `e₀` of a column partition is a $*$-projection. -/
lemma IsColumnPartition.isStarProjection_anchor (h : IsColumnPartition M e₀ proj iso) :
    IsStarProjection e₀ := h.proj_zero ▸ h.isStarProjection_proj 0

/-- Distinct projections in a column partition are pairwise orthogonal. -/
lemma IsColumnPartition.orthog_proj (h : IsColumnPartition M e₀ proj iso) {i j : ℕ}
    (hij : i ≠ j) : proj i * proj j = 0 := h.2.2.1 i j hij

/-- The projections of a column partition sum strongly to the identity on `H`. -/
lemma IsColumnPartition.hasSum_proj (h : IsColumnPartition M e₀ proj iso) (x : H) :
    HasSum (fun n ↦ (proj n : H →L[ℂ] H) x) x := h.2.2.2.1 x

/-- The `0`-th column partial isometry equals `proj 0`. -/
lemma IsColumnPartition.iso_zero (h : IsColumnPartition M e₀ proj iso) : iso 0 = proj 0 :=
  h.2.2.2.2.1

/-- Every column partial isometry has initial projection `proj 0`. -/
lemma IsColumnPartition.star_iso_mul_self (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    star (iso n) * iso n = proj 0 := h.2.2.2.2.2.1 n

/-- Every column partial isometry has final projection `proj n`. -/
lemma IsColumnPartition.iso_mul_star_self (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    iso n * star (iso n) = proj n := h.2.2.2.2.2.2 n

/-- Right absorption `iso n * proj 0 = iso n` for a column partial isometry. -/
theorem IsColumnPartition.iso_mul_proj_zero (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    iso n * proj 0 = iso n := by
  have h0 : star (iso n * (1 - proj 0)) * (iso n * (1 - proj 0)) = 0 := by
    have hp0 := h.isStarProjection_proj 0
    have h1p0 : star (1 - proj 0) = 1 - proj 0 := by
      rw [star_sub, star_one, hp0.isSelfAdjoint.star_eq]
    calc star (iso n * (1 - proj 0)) * (iso n * (1 - proj 0))
        = (1 - proj 0) * ((star (iso n) * iso n) * (1 - proj 0)) := by
            rw [star_mul, h1p0]; simp only [mul_assoc]
      _ = (1 - proj 0) * (proj 0 * (1 - proj 0)) := by rw [h.star_iso_mul_self n]
      _ = 0 := by rw [mul_sub, mul_one, hp0.isIdempotentElem.eq, sub_self, mul_zero]
  have hzero : iso n * (1 - proj 0) = 0 := star_mul_self_eq_zero.mp h0
  rw [mul_sub, mul_one, sub_eq_zero] at hzero
  exact hzero.symm

/-- Right absorption `iso n * e₀ = iso n` at the anchor projection. -/
theorem IsColumnPartition.iso_mul_anchor (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    iso n * e₀ = iso n := by
  rw [← h.proj_zero, h.iso_mul_proj_zero n]

/-- Left absorption `proj n * iso n = iso n` for a column partial isometry. -/
theorem IsColumnPartition.proj_mul_iso (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    proj n * iso n = iso n := by
  have h0 : ((1 - proj n) * iso n) * star ((1 - proj n) * iso n) = 0 := by
    have hpn := h.isStarProjection_proj n
    have h1pn : star (1 - proj n) = 1 - proj n := by
      rw [star_sub, star_one, hpn.isSelfAdjoint.star_eq]
    calc ((1 - proj n) * iso n) * star ((1 - proj n) * iso n)
        = (1 - proj n) * ((iso n * star (iso n)) * (1 - proj n)) := by
            rw [star_mul, h1pn]; simp only [mul_assoc]
      _ = (1 - proj n) * (proj n * (1 - proj n)) := by rw [h.iso_mul_star_self n]
      _ = 0 := by rw [mul_sub, mul_one, hpn.isIdempotentElem.eq, sub_self, mul_zero]
  have hzero : (1 - proj n) * iso n = 0 := mul_star_self_eq_zero.mp h0
  rw [sub_mul, one_mul, sub_eq_zero] at hzero
  exact hzero.symm

/-- Every column operator `iso n` is a partial isometry in `M`. -/
theorem IsColumnPartition.isPartialIsometry_iso (h : IsColumnPartition M e₀ proj iso) (n : ℕ) :
    IsStarPartialIsometry (iso n) := by
  rw [isStarPartialIsometry_iff, h.iso_mul_star_self n, h.proj_mul_iso n]

/-- Every projection `proj n` is Murray–von Neumann equivalent to the anchor `e₀`. -/
theorem IsColumnPartition.murrayVonNeumannEquiv_proj (h : IsColumnPartition M e₀ proj iso)
    (n : ℕ) : StarProjection.MurrayVonNeumannEquiv e₀ (proj n) :=
  ⟨iso n, (h.star_iso_mul_self n).trans h.proj_zero, h.iso_mul_star_self n⟩

/-- Distinct column partial isometries have orthogonal ranges: `star (iso i) * iso j = 0` for
`i ≠ j`. -/
theorem IsColumnPartition.star_iso_mul_iso_of_ne (h : IsColumnPartition M e₀ proj iso)
    {i j : ℕ} (hij : i ≠ j) : star (iso i) * iso j = 0 := by
  have hleft : star (iso i) * proj i = star (iso i) := by
    simpa only [star_mul, (h.isStarProjection_proj i).isSelfAdjoint.star_eq] using
      congrArg star (h.proj_mul_iso i)
  calc star (iso i) * iso j
      = (star (iso i) * proj i) * (proj j * iso j) := by rw [hleft, h.proj_mul_iso j]
    _ = star (iso i) * ((proj i * proj j) * iso j) := by simp only [mul_assoc]
    _ = 0 := by rw [h.orthog_proj hij, zero_mul, mul_zero]

end Accessors

end ColumnPartition

/-! ### Countability of Orthogonal Projection Families on Separable Hilbert Spaces -/

section SeparableCountability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every pairwise orthogonal family of nonzero $*$-projections in a concrete von Neumann algebra
on a separable Hilbert space is countable. -/
theorem countable_orthog_projections_of_separableSpace [SeparableSpace H]
    {M : VonNeumannAlgebra H} {S : Set M}
    (hproj : ∀ p ∈ S, IsStarProjection p ∧ p ≠ 0)
    (horth : S.Pairwise fun p q ↦ p * q = 0) :
    S.Countable := by
  have hex : ∀ p : S, ∃ v : H, (p.val : H →L[ℂ] H) v ≠ 0 := fun p ↦ by
    by_contra hzero
    push Not at hzero
    exact (hproj p.val p.property).2 (Subtype.ext (ContinuousLinearMap.ext hzero))
  choose v hv using hex
  let u : S → H := fun p ↦ ((‖(p.val : H →L[ℂ] H) (v p)‖⁻¹ : ℝ) : ℂ) • (p.val : H →L[ℂ] H) (v p)
  have hu_norm : ∀ p : S, ‖u p‖ = 1 := fun p ↦ by
    dsimp only [u]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv p))]
  have hu_fix : ∀ p : S, (p.val : H →L[ℂ] H) (u p) = u p := fun p ↦ by
    dsimp only [u]
    rw [map_smul, ← mul_apply_eq_comp,
      (isStarProjection_coe (hproj p.val p.property).1).isIdempotentElem.eq]
  have hu_dist : ∀ p q : S, p ≠ q → 1 ≤ dist (u p) (u q) := fun p q hpq ↦ by
    have hinner : ⟪u p, u q⟫_ℂ = 0 := by
      have hp_sa := (isStarProjection_coe (hproj p.val p.property).1).isSelfAdjoint.star_eq
      have hpq0 : (p.val : H →L[ℂ] H) * (q.val : H →L[ℂ] H) = 0 :=
        congrArg Subtype.val (horth p.property q.property (Subtype.coe_ne_coe.mpr hpq))
      calc ⟪u p, u q⟫_ℂ
          = ⟪(p.val : H →L[ℂ] H) (u p), (q.val : H →L[ℂ] H) (u q)⟫_ℂ := by
              rw [hu_fix p, hu_fix q]
        _ = ⟪u p, ((p.val : H →L[ℂ] H) * (q.val : H →L[ℂ] H)) (u q)⟫_ℂ := by
              rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
                ← ContinuousLinearMap.star_eq_adjoint, hp_sa]
        _ = 0 := by rw [hpq0, zero_apply, inner_zero_right]
    have hsq : dist (u p) (u q) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), hu_norm p, hu_norm q, hinner]
      norm_num
    nlinarith [dist_nonneg (x := u p) (y := u q)]
  obtain ⟨D, hD_count, hD_dense⟩ := SeparableSpace.exists_countable_dense (α := H)
  have happrox : ∀ p : S, ∃ d : D, dist (d : H) (u p) < 1 / 2 := fun p ↦ by
    obtain ⟨d, hdb, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (u p) (1 / 2))
      Metric.isOpen_ball ⟨u p, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hdb⟩
  choose f hf using happrox
  have hf_inj : Function.Injective f := fun p q hfpq ↦ by
    by_contra hpq
    have hle : dist (u p) (u q) ≤ dist (u p) (f p : H) + dist (f q : H) (u q) := by
      rw [← hfpq]; exact dist_triangle _ _ _
    have h1 := hu_dist p q hpq
    have hp' : dist (u p) (f p : H) < 1 / 2 := by rw [dist_comm]; exact hf p
    have hq' : dist (f q : H) (u q) < 1 / 2 := hf q
    linarith
  have : Countable D := hD_count.to_subtype
  exact Set.countable_coe_iff.mp hf_inj.countable

end SeparableCountability

/-! ### Zorn Exhaustion, Halving Subequivalence, and Column-Partition Construction -/

section TypeIIInftyPartition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Zorn exhaustion and halving in a separable Type $\mathrm{II}_\infty$ factor (in Lean with
standard axioms):**
given a $*$-projection `p₀` of dimension `1` in a separable Type $\mathrm{II}_\infty$ factor
`(M, D)`, there exists a countable pairwise orthogonal sequence of $*$-projections `q : ℕ → M`
each Murray–von Neumann equivalent to `p₀` such that `1 ≾_M projSupFamily q`. -/
theorem exists_countable_orthog_equiv_family_of_isTypeIIInftyFactor [SeparableSpace H]
    {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeIIInftyFactor M D)
    {p₀ : M} (hp₀ : IsStarProjection p₀) (hDp₀ : D p₀ = 1) :
    ∃ q : ℕ → M,
      (∀ n, IsStarProjection (q n)) ∧
      (∀ i j, i ≠ j → q i * q j = 0) ∧
      (∀ n, StarProjection.MurrayVonNeumannEquiv p₀ (q n)) ∧
      StarProjection.MurrayVonNeumannSubequiv (1 : M) (projSupFamily q) := by
  have hPC : StarProjection.IsProjectionCentral M := hT.1
  have hD : StarProjection.IsDimensionFunction D := hT.2.2.1
  have hRng : StarProjection.dimensionRange M D = StarProjection.typeIIInftyRange := hT.2.2.2
  have hD1 : D (1 : M) = ⊤ := by
    have htop_mem : (⊤ : ℝ≥0∞) ∈ StarProjection.dimensionRange M D := by
      rw [hRng]; exact StarProjection.mem_typeIIInftyRange ⊤
    obtain ⟨r, hr, hDr⟩ := StarProjection.mem_dimensionRange_iff.mp htop_mem
    exact top_le_iff.mp (hDr ▸ hD.apply_le_apply_one hr)
  let Pset : Set (Set M) :=
    {S | (∀ q ∈ S, IsStarProjection q ∧ StarProjection.MurrayVonNeumannEquiv p₀ q) ∧
      S.Pairwise (fun q₁ q₂ ↦ q₁ * q₂ = 0)}
  obtain ⟨S, hSmax⟩ := zorn_subset Pset fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun q ⟨T, hTc, hqT⟩ ↦ (hc hTc).1 q hqT,
      fun q₁ ⟨T₁, hT₁, hq₁⟩ q₂ ⟨T₂, hT₂, hq₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hq₁) hq₂ hne)
        (fun h ↦ (hc hT₁).2 hq₁ (h hq₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  have hS := hSmax.prop
  have hS_dim : ∀ q ∈ S, D q = 1 := fun q hq ↦
    (hD.congr_of_murrayVonNeumannEquiv hp₀ (hS.1 q hq).1 (hS.1 q hq).2).symm.trans hDp₀
  have hS_ne : ∀ q ∈ S, q ≠ 0 := fun q hq h0 ↦ by
    have h1 := hS_dim q hq
    rw [h0, hD.apply_zero] at h1
    exact zero_ne_one h1
  have hS_count : S.Countable :=
    countable_orthog_projections_of_separableSpace
      (fun q hq ↦ ⟨(hS.1 q hq).1, hS_ne q hq⟩) hS.2
  have : Countable S := hS_count.to_subtype
  have hnot_sub_of_orth : ∀ {R : M}, IsStarProjection R → (∀ s ∈ S, s * R = 0) →
      ¬ StarProjection.MurrayVonNeumannSubequiv p₀ R := by
    intro R hR horthR hsub
    obtain ⟨qnew, hqnew, hqnewR, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hqnew_orth : ∀ s ∈ S, s * qnew = 0 := fun s hs ↦ by
      calc s * qnew = s * (R * qnew) := by rw [hqnewR.mul_eq_right hqnew hR]
        _ = (s * R) * qnew := by rw [mul_assoc]
        _ = 0 := by rw [horthR s hs, zero_mul]
    have hins : insert qnew S ∈ Pset := ⟨by
      rintro q (rfl | hqS)
      · exact ⟨hqnew, heq⟩
      · exact hS.1 q hqS, by
      rintro q₁ (rfl | hq₁) q₂ (rfl | hq₂) hne
      · exact absurd rfl hne
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          (hS.1 q₂ hq₂).1 hqnew (hqnew_orth q₂ hq₂)
      · exact hqnew_orth q₁ hq₁
      · exact hS.2 hq₁ hq₂ hne⟩
    have hmem : qnew ∈ S := hSmax.eq_of_le hins (Set.subset_insert qnew S) ▸ Set.mem_insert qnew S
    exact hS_ne qnew hmem (hqnewR.mul_eq.symm.trans (horthR qnew hmem))
  have hS_inf : Infinite S := by
    by_contra hnotinf
    have : Finite S := not_infinite_iff_finite.mp hnotinf
    classical
    have : Fintype S := Fintype.ofFinite S
    let Pfin : M := ∑ x : S, x.val
    have hPfin : IsStarProjection Pfin :=
        isStarProjection_finset_sum Finset.univ (fun x : S ↦ x.val)
      (fun x _ ↦ (hS.1 x.val x.property).1)
      (fun x _ y _ hxy ↦ hS.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy))
    let R : M := 1 - Pfin
    have hR : IsStarProjection R := hPfin.one_sub
    have hR_orth : ∀ s ∈ S, s * R = 0 := fun s hs ↦ by
      have hsle : StarProjection.ProjLe s Pfin :=
        projLe_finset_sum (p := fun x : S ↦ x.val) (fun x _ ↦ (hS.1 x.val x.property).1)
          (fun x _ y _ hxy ↦ hS.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy))
          (Finset.mem_univ (⟨s, hs⟩ : S))
      rw [mul_sub, mul_one, hsle.mul_eq, sub_self]
    have hR_sub : StarProjection.MurrayVonNeumannSubequiv R p₀ :=
      (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hp₀ hR).resolve_left
        (hnot_sub_of_orth hR hR_orth)
    have hDR_le : D R ≤ 1 := hDp₀ ▸ hD.mono_of_murrayVonNeumannSubequiv hp₀ hR hR_sub
    have hDPfin : D Pfin = (Fintype.card S : ℝ≥0∞) := by
      rw [dimension_finset_sum hD Finset.univ (fun x : S ↦ x.val) (fun x _ ↦
          (hS.1 x.val x.property).1)
        (fun x _ y _ hxy ↦ hS.2 x.property y.property (Subtype.coe_ne_coe.mpr hxy))]
      simp [hS_dim]
    have hD_add : D (1 : M) = D Pfin + D R :=
      hD.apply_eq_add_sub (.one M) hPfin (StarProjection.projLe_one_right Pfin)
    have htop_le : (⊤ : ℝ≥0∞) ≤ (Fintype.card S : ℝ≥0∞) + 1 := by
      calc (⊤ : ℝ≥0∞) = D (1 : M) := hD1.symm
        _ = D Pfin + D R := hD_add
        _ ≤ (Fintype.card S : ℝ≥0∞) + 1 := hDPfin ▸ add_le_add_right hDR_le _
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩
      (top_le_iff.mp htop_le)
  let e : ℕ ≃ S := Classical.choice nonempty_equiv_of_countable
  let q : ℕ → M := fun n ↦ (e n).val
  have hq : ∀ n, IsStarProjection (q n) := fun n ↦ (hS.1 (e n).val (e n).property).1
  have horth : ∀ i j, i ≠ j → q i * q j = 0 := fun i j hij ↦
    hS.2 (e i).property (e j).property (Subtype.coe_ne_coe.mpr (e.injective.ne hij))
  have heq : ∀ n, StarProjection.MurrayVonNeumannEquiv p₀ (q n) :=
      fun n ↦ (hS.1 (e n).val (e n).property).2
  let P : M := projSupFamily q
  have hP : IsStarProjection P := isStarProjection_projSupFamily q
  let R : M := 1 - P
  have hR : IsStarProjection R := hP.one_sub
  have hR_orth : ∀ s ∈ S, s * R = 0 := fun s hs ↦ by
    have hs_eq : q (e.symm ⟨s, hs⟩) = s := by simp [q]
    have hsle : StarProjection.ProjLe s P := hs_eq ▸ projLe_projSupFamily q hq (e.symm ⟨s, hs⟩)
    rw [mul_sub, mul_one, hsle.mul_eq, sub_self]
  have hR_sub_p₀ : StarProjection.MurrayVonNeumannSubequiv R p₀ :=
    (murrayVonNeumannSubequiv_or_of_isProjectionCentral hPC hp₀ hR).resolve_left
      (hnot_sub_of_orth hR hR_orth)
  let qEven : ℕ → M := fun k ↦ q (2 * k)
  let qOdd : ℕ → M := fun k ↦ q (2 * k + 1)
  have hqEven : ∀ k, IsStarProjection (qEven k) := fun k ↦ hq (2 * k)
  have hqOdd : ∀ k, IsStarProjection (qOdd k) := fun k ↦ hq (2 * k + 1)
  have horthEven : ∀ i j, i ≠ j → qEven i * qEven j = 0 := fun i j hij ↦
    horth (2 * i) (2 * j) (by omega)
  let PEven : M := projSupFamily qEven
  let POdd : M := projSupFamily qOdd
  have hPEven : IsStarProjection PEven := isStarProjection_projSupFamily qEven
  have hPOdd : IsStarProjection POdd := isStarProjection_projSupFamily qOdd
  have hEO_orth : PEven * POdd = 0 :=
    projSupFamily_mul_eq_zero hqEven hPOdd fun k ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection hPOdd (hqEven k)
        (projSupFamily_mul_eq_zero hqOdd (hqEven k) fun j ↦ horth (2 * j + 1) (2 * k) (by omega))
  have hOE_orth : POdd * PEven = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hPEven hPOdd hEO_orth
  have hP_eq_add : P = PEven + POdd := by
    have hsum_proj : IsStarProjection (PEven + POdd) := hPEven.add hPOdd hEO_orth
    have hPEven_le_sum : StarProjection.ProjLe PEven (PEven + POdd) := by
      rw [StarProjection.projLe_iff, mul_add, hPEven.isIdempotentElem.eq, hEO_orth, add_zero]
    have hPOdd_le_sum : StarProjection.ProjLe POdd (PEven + POdd) := by
      rw [StarProjection.projLe_iff, mul_add, hOE_orth, hPOdd.isIdempotentElem.eq, zero_add]
    have hle1 : StarProjection.ProjLe P (PEven + POdd) :=
      projSupFamily_projLe hq hsum_proj fun n ↦ by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact (projLe_projSupFamily qEven hqEven k).trans hPEven_le_sum
        · exact (projLe_projSupFamily qOdd hqOdd k).trans hPOdd_le_sum
    have hPEven_le_P : StarProjection.ProjLe PEven P :=
      projSupFamily_projLe hqEven hP fun k ↦ projLe_projSupFamily q hq (2 * k)
    have hPOdd_le_P : StarProjection.ProjLe POdd P :=
      projSupFamily_projLe hqOdd hP fun k ↦ projLe_projSupFamily q hq (2 * k + 1)
    have hle2 : StarProjection.ProjLe (PEven + POdd) P := by
      rw [StarProjection.projLe_iff, add_mul, hPEven_le_P.mul_eq, hPOdd_le_P.mul_eq]
    exact hle1.antisymm hP hsum_proj hle2
  have hP_sub_PEven : StarProjection.MurrayVonNeumannSubequiv P PEven :=
    (murrayVonNeumannEquiv_projSupFamily hq hqEven horth horthEven fun n ↦
      (heq n).symm.trans (hq n) hp₀ (hqEven n) (heq (2 * n))).murrayVonNeumannSubequiv hPEven
  have hR_sub_POdd : StarProjection.MurrayVonNeumannSubequiv R POdd :=
    (hR_sub_p₀.trans hR hp₀ ((heq 1).murrayVonNeumannSubequiv (hq 1))).trans hR (hqOdd 0)
      ((projLe_projSupFamily qOdd hqOdd 0).murrayVonNeumannSubequiv (hqOdd 0))
  have hPR_orth : P * R = 0 := (StarProjection.projLe_one_right P).mul_sub hP
  have h1_sub_P : StarProjection.MurrayVonNeumannSubequiv (1 : M) P := by
    have h := hP_sub_PEven.add hP hR hPEven hPOdd hPR_orth hEO_orth hR_sub_POdd
    rwa [add_sub_cancel, ← hP_eq_add] at h
  exact ⟨q, hq, horth, heq, h1_sub_P⟩

/-- Upgrading a pairwise orthogonal family of $*$-projections `q : ℕ → M` equivalent to `p₀` with
`projSupFamily q ∼_M 1` to a full countable column partial-isometry partition `IsColumnPartition`
anchored at a projection `e₀ ∼_M p₀`. -/
theorem exists_isColumnPartition_of_projSupFamily_equiv_one {M : VonNeumannAlgebra H}
    {p₀ : M} (hp₀ : IsStarProjection p₀)
    {q : ℕ → M} (hq : ∀ n, IsStarProjection (q n))
    (horth : ∀ i j, i ≠ j → q i * q j = 0)
    (heq : ∀ n, StarProjection.MurrayVonNeumannEquiv p₀ (q n))
    (hP1 : StarProjection.MurrayVonNeumannEquiv (projSupFamily q) 1) :
    ∃ (e₀ : M) (proj iso : ℕ → M),
      IsStarProjection e₀ ∧
      StarProjection.MurrayVonNeumannEquiv p₀ e₀ ∧
      IsColumnPartition M e₀ proj iso := by
  let P : M := projSupFamily q
  have hP : IsStarProjection P := isStarProjection_projSupFamily q
  let U : M := hP1.normalizedWitness
  have hUsU : star U * U = P := hP1.star_normalizedWitness_mul_self hP (.one M)
  have hUUs : U * star U = 1 := hP1.normalizedWitness_mul_star_self hP (.one M)
  have hUP : U * P = U := hP1.normalizedWitness_mul_right hP
  let proj : ℕ → M := fun n ↦ U * q n * star U
  let e₀ : M := proj 0
  have hqP : ∀ n, q n * P = q n := fun n ↦ (projLe_projSupFamily q hq n).mul_eq
  have hproj_star : ∀ n, IsStarProjection (proj n) := fun n ↦ by
    refine ⟨?_, ?_⟩
    · change (U * q n * star U) * (U * q n * star U) = U * q n * star U
      calc (U * q n * star U) * (U * q n * star U)
          = U * ((q n * (star U * U)) * q n) * star U := by simp only [mul_assoc]
        _ = U * (q n * q n) * star U := by rw [hUsU, hqP n]
        _ = U * q n * star U := by rw [(hq n).isIdempotentElem.eq]
    · change star (U * q n * star U) = U * q n * star U
      simp only [star_mul, star_star, (hq n).isSelfAdjoint.star_eq, mul_assoc]
  have hproj_orth : ∀ i j, i ≠ j → proj i * proj j = 0 := fun i j hij ↦ by
    calc (U * q i * star U) * (U * q j * star U)
        = U * ((q i * (star U * U)) * q j) * star U := by simp only [mul_assoc]
      _ = U * (q i * q j) * star U := by rw [hUsU, hqP i]
      _ = 0 := by rw [horth i j hij, mul_zero, zero_mul]
  have hq_eq_proj : ∀ n, StarProjection.MurrayVonNeumannEquiv (q n) (proj n) := fun n ↦
    ⟨U * q n, by
      calc star (U * q n) * (U * q n)
          = q n * (star U * U) * q n := by
              rw [star_mul, (hq n).isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = q n * q n := by rw [hUsU, hqP n]
        _ = q n := (hq n).isIdempotentElem.eq, by
      calc (U * q n) * star (U * q n)
          = U * (q n * q n) * star U := by
              rw [star_mul, (hq n).isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = U * q n * star U := by rw [(hq n).isIdempotentElem.eq]⟩
  have hp₀_eq_proj : ∀ n, StarProjection.MurrayVonNeumannEquiv p₀ (proj n) := fun n ↦
    (heq n).trans hp₀ (hq n) (hproj_star n) (hq_eq_proj n)
  have he₀_eq_proj : ∀ n, StarProjection.MurrayVonNeumannEquiv e₀ (proj n) := fun n ↦
    (hp₀_eq_proj 0).symm.trans (hproj_star 0) hp₀ (hproj_star n) (hp₀_eq_proj n)
  have hhasSum : ∀ x : H, HasSum (fun n ↦ (proj n : H →L[ℂ] H) x) x := fun x ↦ by
    have hq_sum := (hasSum_projSupFamily_apply hq horth (((star U : M) : H →L[ℂ] H) x)).1
    have hmap := hq_sum.map (U : H →L[ℂ] H) (U : H →L[ℂ] H).continuous
    have hlim :
        (U : H →L[ℂ] H) ((projSupFamily q : H →L[ℂ] H) (((star U : M) : H →L[ℂ] H) x)) = x := by
      change ((U * P * star U : M) : H →L[ℂ] H) x = x
      rw [hUP, hUUs]
      rfl
    rw [hlim] at hmap
    simpa only [Function.comp_def, proj, MulMemClass.coe_mul, mul_apply_eq_comp] using hmap
  let iso : ℕ → M
    | 0 => e₀
    | n + 1 => (he₀_eq_proj (n + 1)).normalizedWitness
  refine ⟨e₀, proj, iso, hproj_star 0, hp₀_eq_proj 0, hproj_star, rfl, hproj_orth, hhasSum,
    rfl, fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero =>
      change star e₀ * e₀ = e₀
      rw [(hproj_star 0).isSelfAdjoint.star_eq, (hproj_star 0).isIdempotentElem.eq]
    | succ k =>
      exact (he₀_eq_proj (k + 1)).star_normalizedWitness_mul_self (hproj_star 0)
        (hproj_star (k + 1))
  · cases n with
    | zero =>
      change e₀ * star e₀ = e₀
      rw [(hproj_star 0).isSelfAdjoint.star_eq, (hproj_star 0).isIdempotentElem.eq]
    | succ k =>
      exact (he₀_eq_proj (k + 1)).normalizedWitness_mul_star_self (hproj_star 0)
        (hproj_star (k + 1))

end TypeIIInftyPartition

/-! ### Non-Vacuity Witnesses on $\mathcal{B}(\ell^2(\mathbb{N}))$ -/

section NonVacuityWitnesses

/-- Positive `[Nontrivial]` witness for `VonNeumannAlgebra.IsColumnPartition`: the rank-one
coordinate projections and column shifts in $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
theorem exists_isColumnPartition_top_lp_nat :
    ∃ (e₀ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)))
      (proj iso : ℕ → (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))),
      IsColumnPartition (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) e₀ proj iso := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by simp [e]
  have he_inner_self : ∀ n, ⟪e n, e n⟫_ℂ = 1 := fun n ↦ by
    rw [inner_self_eq_norm_sq_to_K, he_norm n]; simp
  have he_inner_ne : ∀ {i j : ℕ}, i ≠ j → ⟪e i, e j⟫_ℂ = 0 := fun {i j} hij ↦ by
    simp [e, lp.inner_single_left, hij]
  let proj : ℕ → (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    fun n ↦ ⟨InnerProductSpace.rankOne ℂ (e n) (e n), mem_top⟩
  let iso : ℕ → (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    fun n ↦ ⟨InnerProductSpace.rankOne ℂ (e n) (e 0), mem_top⟩
  refine ⟨proj 0, proj, iso, fun n ↦ ?_, rfl, fun i j hij ↦ ?_, fun x ↦ ?_, rfl, fun n ↦ ?_,
    fun n ↦ ?_⟩
  · have h := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) (he_norm n)
    exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  · apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change InnerProductSpace.rankOne ℂ (e i) (e i)
        (InnerProductSpace.rankOne ℂ (e j) (e j) x) = 0
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, he_inner_ne hij,
      mul_zero, zero_smul]
  · have hterm :
        (fun n ↦ (proj n : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) =
          fun n ↦ lp.single 2 n (x n) := by
      ext n k
      change (⟪e n, x⟫_ℂ • e n) k = (lp.single 2 n (x n) : lp (fun _ : ℕ ↦ ℂ) 2) k
      have hcoef : ⟪e n, x⟫_ℂ = x n := by
        simp [e, lp.inner_single_left]
      rw [hcoef, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn; simp [e]
      · simp [e, lp.single_apply, hkn]
    rw [hterm]
    exact lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  · apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (e n) (e 0))
        (InnerProductSpace.rankOne ℂ (e n) (e 0) x) =
      InnerProductSpace.rankOne ℂ (e 0) (e 0) x
    rw [InnerProductSpace.adjoint_rankOne]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, he_inner_self n, mul_one]
  · apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
    change InnerProductSpace.rankOne ℂ (e n) (e 0)
        (ContinuousLinearMap.adjoint (InnerProductSpace.rankOne ℂ (e n) (e 0)) x) =
      InnerProductSpace.rankOne ℂ (e n) (e n) x
    rw [InnerProductSpace.adjoint_rankOne]
    simp only [InnerProductSpace.rankOne_apply, inner_smul_right, he_inner_self 0, mul_one]

/-- Negative `[Nontrivial]` witness for `VonNeumannAlgebra.IsColumnPartition`: the zero sequence
does not form a column partition of unity in $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$. -/
theorem not_isColumnPartition_zero_top_lp_nat :
    ¬ IsColumnPartition (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
      0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have hsum : HasSum (fun _ : ℕ ↦ (0 : lp (fun _ : ℕ ↦ ℂ) 2)) x := by
    simpa using h.hasSum_proj x
  have hx0 : (0 : lp (fun _ : ℕ ↦ ℂ) 2) = x := hasSum_zero.unique hsum
  have h0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) hx0
  simp [x] at h0

end NonVacuityWitnesses

end

end VonNeumannAlgebra
