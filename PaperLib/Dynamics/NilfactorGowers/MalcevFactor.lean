module

public import PaperLib.Dynamics.NilfactorGowers.MalcevBasis

/-!
# Group Isomorphism, Haar/Lipschitz Transfer, and Case B2 Factorization

Second half of Reduction 3 (Case B2) for the Green–Tao nilmanifold equidistribution proof:

* `QuotientGroup.bchCoord_smul_scale`, `QuotientGroup.malcevToExp_smul_scale`,
  `QuotientGroup.expToMalcev_smul_scale`: Lie-algebra scaling invariance of coordinate BCH
  and Malcev conversion maps.
* `QuotientGroup.basisPhi` & `QuotientGroup.basisPhiInv`: coordinate Malcev group
  isomorphism intertwining `malcevMul c` and `malcevMul (cBasis D_c m r_star c)`, preserving
  the integer lattice (`exists_int_basisPhiInv`), right periodicity
  (`basisPhiInv_rightIntPeriodic`), Haar integrals (`integral_basisPhiInv`), and left
  Lipschitz regularity (`exists_basisPhiInv_leftMalcevLip`).
* `QuotientGroup.basisPullbackChar`: pulls horizontal characters of `cBasis D_c m r_star c`
  back to horizontal characters of `c` with explicit linear pairing and norm bounds.
* `QuotientGroup.isCoordPolySeq_basisFactor` & `QuotientGroup.smoothnessNorm_choosePoly_prog_le`:
  polynomiality of the factored sequence on subprogressions and smoothness-norm transfer for
  `choosePoly` error terms.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Group Isomorphism `basisPhi` / `basisPhiInv` -/

/-- Forward coordinate Malcev group isomorphism $\Phi : G \to G''$ associated to the scaled
rational basis change `basisLinScaleFwd`. -/
noncomputable def basisPhi {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → ℝ) : Fin d → ℝ :=
  expToMalcev (cBasis D_c m r_star c) (basisLinScaleFwd D_c m r_star (malcevToExp c t))

/-- Inverse coordinate Malcev group isomorphism $\Phi^{-1} : G'' \to G$ associated to the scaled
rational basis change `basisLinScaleInv`. -/
noncomputable def basisPhiInv {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  expToMalcev c (basisLinScaleInv D_c m r_star (malcevToExp (cBasis D_c m r_star c) u))

theorem basisPhi_def {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (t : Fin d → ℝ) :
    basisPhi D_c m r_star c t =
      expToMalcev (cBasis D_c m r_star c) (basisLinScaleFwd D_c m r_star (malcevToExp c t)) := rfl

theorem basisPhiInv_def {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) (u : Fin d → ℝ) :
    basisPhiInv D_c m r_star c u =
      expToMalcev c (basisLinScaleInv D_c m r_star (malcevToExp (cBasis D_c m r_star c) u)) := rfl

private lemma basisLinScaleFwd_zero_vec {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d) :
    basisLinScaleFwd D_c m r_star 0 = 0 := by
  funext k
  rw [basisLinScaleFwd_apply, basisLinFwd_apply]
  simp

private lemma basisLinScaleInv_zero_vec {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d) :
    basisLinScaleInv D_c m r_star 0 = 0 := by
  funext a
  rw [basisLinScaleInv_apply]
  by_cases ha : a = r_star
  · subst ha; rw [basisLinInv_rstar]; simp
  · rw [basisLinInv_ne_rstar m r_star 0 ha]; simp

theorem basisPhi_zero {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) :
    basisPhi D_c m r_star c 0 = 0 := by
  rw [basisPhi, malcevToExp_zero hc.strict, basisLinScaleFwd_zero_vec,
    expToMalcev_zero (cBasis_strict hc D_c hmax_r)]

theorem basisPhiInv_zero {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) :
    basisPhiInv D_c m r_star c 0 = 0 := by
  rw [basisPhiInv, malcevToExp_zero (cBasis_strict hc D_c hmax_r),
    basisLinScaleInv_zero_vec, expToMalcev_zero hc.strict]

theorem basisPhi_basisPhiInv {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) (u : Fin d → ℝ) :
    basisPhi D_c m r_star c (basisPhiInv D_c m r_star c u) = u := by
  rw [basisPhi, basisPhiInv, malcevToExp_expToMalcev hc.strict,
    basisLinScaleFwd_basisLinScaleInv hDc1 hm_r,
    expToMalcev_malcevToExp (cBasis_strict hc D_c hmax_r)]

theorem basisPhiInv_basisPhi {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) (t : Fin d → ℝ) :
    basisPhiInv D_c m r_star c (basisPhi D_c m r_star c t) = t := by
  rw [basisPhiInv, basisPhi, malcevToExp_expToMalcev (cBasis_strict hc D_c hmax_r),
    basisLinScaleInv_basisLinScaleFwd hDc1 hm_r, expToMalcev_malcevToExp hc.strict]

theorem basisPhi_malcevMul {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) (t₁ t₂ : Fin d → ℝ) :
    basisPhi D_c m r_star c (malcevMul c t₁ t₂) =
      malcevMul (cBasis D_c m r_star c)
        (basisPhi D_c m r_star c t₁) (basisPhi D_c m r_star c t₂) := by
  have hc' := cBasis_strict hc D_c hmax_r
  rw [basisPhi, basisPhi, basisPhi, malcevMul_def, malcevMul_def,
    malcevToExp_expToMalcev hc.strict, malcevToExp_expToMalcev hc',
    malcevToExp_expToMalcev hc', basisLinScaleFwd_bchCoord hc hDc1 hm hm_r hmax_r]

theorem basisPhiInv_malcevMul {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) (u₁ u₂ : Fin d → ℝ) :
    basisPhiInv D_c m r_star c (malcevMul (cBasis D_c m r_star c) u₁ u₂) =
      malcevMul c (basisPhiInv D_c m r_star c u₁) (basisPhiInv D_c m r_star c u₂) := by
  have hc' := cBasis_strict hc D_c hmax_r
  rw [basisPhiInv, basisPhiInv, basisPhiInv, malcevMul_def, malcevMul_def,
    malcevToExp_expToMalcev hc', malcevToExp_expToMalcev hc.strict,
    malcevToExp_expToMalcev hc.strict, basisLinScaleInv_bchCoord hc hm hm_r hmax_r]

theorem basisPhi_malcevInv {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0) (t : Fin d → ℝ) :
    basisPhi D_c m r_star c (malcevInv c t) =
      malcevInv (cBasis D_c m r_star c) (basisPhi D_c m r_star c t) := by
  have hc' := cBasis_strict hc D_c hmax_r
  rw [basisPhi, basisPhi, malcevInv_def, malcevInv_def,
    malcevToExp_expToMalcev hc.strict, malcevToExp_expToMalcev hc']
  congr 1
  funext k
  rw [basisLinScaleFwd_apply, basisLinFwd_apply, Pi.neg_apply, basisLinScaleFwd_apply,
    basisLinFwd_apply]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem continuous_basisPhi {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous (basisPhi D_c m r_star c) := by
  have hlin : Continuous (basisLinScaleFwd D_c m r_star) := by
    refine continuous_pi fun k ↦ ?_
    have hfun : (fun x : Fin d → ℝ ↦ basisLinScaleFwd D_c m r_star x k) =
        fun x ↦ (basisScale d D_c (m := m) r_star : ℝ)⁻¹ *
          ∑ a : Fin d, basisMatFwd m r_star k a * x a :=
      funext fun x ↦ by rw [basisLinScaleFwd_apply, basisLinFwd_apply]
    rw [hfun]
    exact continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_apply a))
  exact (continuous_expToMalcev _).comp (hlin.comp (continuous_malcevToExp c))

theorem continuous_basisPhiInv {d : ℕ} (D_c : ℕ) (m : Fin d → ℤ) (r_star : Fin d)
    (c : Fin d → Fin d → Fin d → ℝ) :
    Continuous (basisPhiInv D_c m r_star c) := by
  have hlin : Continuous (basisLinScaleInv D_c m r_star) := by
    refine continuous_pi fun a ↦ ?_
    by_cases ha : a = r_star
    · rw [ha]
      have hfun : (fun y : Fin d → ℝ ↦ basisLinScaleInv D_c m r_star y r_star) =
          fun y ↦ (basisScale d D_c (m := m) r_star : ℝ) *
            (y ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ -
              (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
                (m (basisPerm r_star k) : ℝ) * y k) / (m r_star : ℝ)) :=
        funext fun y ↦ by rw [basisLinScaleInv_apply, basisLinInv_rstar]
      rw [hfun]
      exact continuous_const.mul ((continuous_apply _).sub
        ((continuous_finsetSum _ fun k _ ↦
          continuous_const.mul (continuous_apply k)).div_const _))
    · have hfun : (fun y : Fin d → ℝ ↦ basisLinScaleInv D_c m r_star y a) =
          fun y ↦ (basisScale d D_c (m := m) r_star : ℝ) * y ((basisPerm r_star).symm a) :=
        funext fun y ↦ by rw [basisLinScaleInv_apply, basisLinInv_ne_rstar m r_star y ha]
      rw [hfun]
      exact continuous_const.mul (continuous_apply _)
  exact (continuous_expToMalcev c).comp (hlin.comp (continuous_malcevToExp _))

/-! ### Section 2: Lattice Preservation, Haar Integral, and Lipschitz Transfer -/

theorem exists_int_basisPhiInv {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (γ : Fin d → ℤ) :
    ∃ γ' : Fin d → ℤ,
      basisPhiInv D_c m r_star c (fun i ↦ (γ i : ℝ)) = fun i ↦ (γ' i : ℝ) := by
  have hc'_int := cBasis_int_scale hDc hm_r
  have hx'_int : ∀ i : Fin d, ∃ z : ℤ,
      malcevToExp (cBasis D_c m r_star c) (fun j ↦ (γ j : ℝ)) i = (z : ℝ) :=
    exists_int_malcevToExp hc'_int fun j ↦ ⟨γ j, rfl⟩
  let x' : Fin d → ℝ := malcevToExp (cBasis D_c m r_star c) (fun j ↦ (γ j : ℝ))
  let α : ℝ := ((bchIntScale d * D_c : ℕ) : ℝ)
  have hmr_ne : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  have habs_div : ∃ sgn : ℤ, ((m r_star).natAbs : ℝ) / (m r_star : ℝ) = (sgn : ℝ) := by
    rcases Int.natAbs_eq (m r_star) with hpos | hneg
    · refine ⟨1, ?_⟩
      have hcast : (m r_star : ℝ) = ((m r_star).natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hpos; simpa using this
      rw [hcast, div_self (by rwa [← hcast])]; norm_num
    · refine ⟨-1, ?_⟩
      have hcast : (m r_star : ℝ) = -((m r_star).natAbs : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hneg; simpa using this
      rw [hcast, div_neg, div_self (by
        intro h0; apply hmr_ne; rw [hcast, h0, neg_zero])]; norm_num
  obtain ⟨sgn, hsgn⟩ := habs_div
  let y : Fin d → ℝ := fun a ↦ ((m r_star).natAbs : ℝ) * basisLinInv m r_star x' a
  have hy_int : ∀ a : Fin d, ∃ z : ℤ, y a = (z : ℝ) := by
    intro a
    by_cases ha : a = r_star
    · subst ha
      obtain ⟨z0, hz0⟩ := hx'_int ⟨0, Nat.zero_lt_of_lt a.isLt⟩
      have hsum_int : ∃ zsum : ℤ,
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
            (m (basisPerm a k) : ℝ) * x' k = (zsum : ℝ) := by
        choose zx hzx using hx'_int
        refine ⟨∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
          m (basisPerm a k) * zx k, ?_⟩
        push_cast
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [x']; rw [hzx k]
      obtain ⟨zsum, hzsum⟩ := hsum_int
      refine ⟨((m a).natAbs : ℤ) * z0 - sgn * zsum, ?_⟩
      dsimp only [y]
      rw [basisLinInv_rstar, hzsum]
      change ((m a).natAbs : ℝ) *
        (malcevToExp (cBasis D_c m a c) (fun j ↦ (γ j : ℝ)) ⟨0, Nat.zero_lt_of_lt a.isLt⟩ -
          (zsum : ℝ) / (m a : ℝ)) = _
      rw [hz0]
      have hmul : ((m a).natAbs : ℝ) * ((zsum : ℝ) / (m a : ℝ)) =
          ((m a).natAbs : ℝ) / (m a : ℝ) * (zsum : ℝ) := by ring
      rw [mul_sub, hmul, hsgn, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    · obtain ⟨zk, hzk⟩ := hx'_int ((basisPerm r_star).symm a)
      refine ⟨((m r_star).natAbs : ℤ) * zk, ?_⟩
      dsimp only [y]
      rw [basisLinInv_ne_rstar m r_star x' ha]
      change ((m r_star).natAbs : ℝ) *
        malcevToExp (cBasis D_c m r_star c) (fun j ↦ (γ j : ℝ)) ((basisPerm r_star).symm a) = _
      rw [hzk, Int.cast_mul, Int.cast_natCast]
  have hlin_eq : basisLinScaleInv D_c m r_star x' = fun a ↦ α * y a := by
    funext a
    rw [basisLinScaleInv_apply, basisScale_def]
    dsimp only [α, y]
    push_cast; ring
  have hc_α_int : ∀ i j r : Fin d,
      ∃ z : ℤ, α * c i j r = (bchIntScale d : ℝ) * (z : ℝ) := by
    intro i j r
    obtain ⟨z, hz⟩ := hDc i j r
    refine ⟨z, ?_⟩
    dsimp only [α]
    rw [Nat.cast_mul, mul_assoc, hz]
  have hexp_int : ∀ r : Fin d, ∃ z : ℤ, expToMalcev (fun i j k ↦ α * c i j k) y r = (z : ℝ) :=
    exists_int_expToMalcev hc_α_int hy_int
  choose z_exp hz_exp using hexp_int
  refine ⟨fun r ↦ ((bchIntScale d * D_c : ℕ) : ℤ) * z_exp r, funext fun r ↦ ?_⟩
  rw [basisPhiInv_def]
  change expToMalcev c (basisLinScaleInv D_c m r_star x') r = _
  have hsc : expToMalcev c (fun i ↦ α * y i) r =
      α * expToMalcev (fun i j k ↦ α * c i j k) y r := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      expToMalcev_smul_scale hc.strict α y r
  rw [hlin_eq, hsc, hz_exp r]
  dsimp only [α]
  push_cast; rfl

theorem basisPhiInv_rightIntPeriodic {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    {F : (Fin d → ℝ) → ℂ} (hF : IsRightIntPeriodic c F) :
    IsRightIntPeriodic (cBasis D_c m r_star c) (fun u ↦ F (basisPhiInv D_c m r_star c u)) := by
  intro u γ
  dsimp only
  obtain ⟨γ', hγ'⟩ := exists_int_basisPhiInv hc hDc hm_r γ
  rw [basisPhiInv_malcevMul hc hm hm_r hmax_r u (fun i ↦ (γ i : ℝ)), hγ']
  exact hF (basisPhiInv D_c m r_star c u) γ'

theorem integral_basisPhiInv {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) (hDc : ∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ))
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    {F : (Fin d → ℝ) → ℂ} {B : ℝ} (hF_cont : Continuous F)
    (hF_bd : ∀ x, ‖F x‖ ≤ B) (hF_per : IsRightIntPeriodic c F) :
    ∫ u, F (basisPhiInv D_c m r_star c u) ∂unitCubeMeasure d =
      ∫ t, F t ∂unitCubeMeasure d := by
  let μ := unitCubeMeasure d
  let c' := cBasis D_c m r_star c
  let Φinv := basisPhiInv D_c m r_star c
  let Φ := basisPhi D_c m r_star c
  let F' : (Fin d → ℝ) → ℂ := fun u ↦ F (Φinv u)
  have hF'_per : IsRightIntPeriodic c' F' :=
    basisPhiInv_rightIntPeriodic hc hDc hm hm_r hmax_r hF_per
  have hF'_cont : Continuous F' := hF_cont.comp (continuous_basisPhiInv D_c m r_star c)
  let G : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun t u ↦ F (malcevMul c t (Φinv u))
  have hG_cont : Continuous (Function.uncurry G) :=
    hF_cont.comp ((continuous_malcevMul c).comp
      (continuous_fst.prodMk ((continuous_basisPhiInv D_c m r_star c).comp continuous_snd)))
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) :=
    Integrable.of_bound hG_cont.aestronglyMeasurable B (ae_of_all _ fun p ↦ hF_bd _)
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hLHS : ∫ t, (∫ u, G t u ∂μ) ∂μ = ∫ u, F' u ∂μ := by
    have hinner (t : Fin d → ℝ) : ∫ u, G t u ∂μ = ∫ u, F' u ∂μ := by
      have hfun : (fun u ↦ G t u) = fun u ↦ F' (malcevMul c' (Φ t) u) := by
        funext u
        dsimp only [G, F', Φinv, Φ, c']
        rw [basisPhiInv_malcevMul hc hm hm_r hmax_r (basisPhi D_c m r_star c t) u,
          basisPhiInv_basisPhi hc hDc1 hm_r hmax_r t]
      rw [hfun]
      exact integral_unitCubeMeasure_malcevMul_left (cBasis_strict hc D_c hmax_r) hF'_per
        hF'_cont.aestronglyMeasurable (Φ t)
    simp_rw [hinner, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hRHS : ∫ u, (∫ t, G t u ∂μ) ∂μ = ∫ t, F t ∂μ := by
    have hinner (u : Fin d → ℝ) : ∫ t, G t u ∂μ = ∫ t, F t ∂μ :=
      integral_unitCubeMeasure_malcevMul_right hc.strict hF_per hF_cont.aestronglyMeasurable
        (Φinv u)
    simp_rw [hinner, MeasureTheory.integral_const, probReal_univ, one_smul]
  rw [← hLHS, hswap, hRHS]

theorem exists_basisPhiInv_leftMalcevLip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ,
      ∀ {s D_c : ℕ} {Q M_m B L : ℝ} {deg : Fin d → ℕ}
        {c : Fin d → Fin d → Fin d → ℝ} {m : Fin d → ℤ} {r_star : Fin d}
        {F : (Fin d → ℝ) → ℂ},
        IsCoordMalcev s d Q deg c → 1 ≤ D_c →
        (∀ i j r : Fin d, ∃ z : ℤ, (D_c : ℝ) * c i j r = (z : ℝ)) →
        IsCoordHorizChar c m → m r_star ≠ 0 →
        (∀ a : Fin d, r_star < a → m a = 0) →
        1 ≤ M_m → (∀ a : Fin d, |(m a : ℝ)| ≤ M_m) →
        0 ≤ B → (∀ x, ‖F x‖ ≤ B) → 0 ≤ L → IsLeftMalcevLip c L F →
        IsLeftMalcevLip (cBasis D_c m r_star c)
          (2 * B + L * C * (Q * (D_c : ℝ) * M_m) ^ E)
          (fun u ↦ F (basisPhiInv D_c m r_star c u)) := by
  obtain ⟨Cb₁, hCb₁, Eb₁, hB₁⟩ := exists_malcevToExp_bound d
  obtain ⟨Cl₁, hCl₁, El₁, hL₁⟩ := exists_malcevToExp_lip d
  obtain ⟨Cl₂, hCl₂, El₂, hL₂⟩ := exists_expToMalcev_lip d
  let bchS : ℝ := (bchIntScale d : ℝ)
  have hbch1 : (1 : ℝ) ≤ bchS := by
    dsimp only [bchS]
    exact_mod_cast Nat.succ_le_of_lt (bchIntScale_pos d)
  let K₁ : ℝ := 3 * bchS
  have hK₁ : 1 ≤ K₁ := by dsimp only [K₁]; linarith
  let K_lin : ℝ := bchS * ((d : ℝ) + 1)
  have hK_lin : 1 ≤ K_lin := by
    dsimp only [K_lin]
    have hd0 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact one_le_mul_of_one_le_of_one_le hbch1 hd0
  let C_box : ℝ := K_lin * Cb₁ * K₁ ^ Eb₁
  have hC_box : 1 ≤ C_box :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK_lin hCb₁)
      (one_le_pow₀ hK₁)
  let E_box : ℕ := 2 + 2 * Eb₁
  let C_tot : ℝ := ((d : ℝ) + 1) * Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁
  have hC_tot : 1 ≤ C_tot := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h1 : 1 ≤ ((d : ℝ) + 1) * Cl₂ := one_le_mul_of_one_le_of_one_le hd1 hCl₂
    have h3 : 1 ≤ ((d : ℝ) + 1) * Cl₂ * C_box ^ El₂ :=
      one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hC_box)
    have h4 : 1 ≤ ((d : ℝ) + 1) * Cl₂ * C_box ^ El₂ * K_lin :=
      one_le_mul_of_one_le_of_one_le h3 hK_lin
    have h5 : 1 ≤ ((d : ℝ) + 1) * Cl₂ * C_box ^ El₂ * K_lin * Cl₁ :=
      one_le_mul_of_one_le_of_one_le h4 hCl₁
    exact one_le_mul_of_one_le_of_one_le h5 (one_le_pow₀ hK₁)
  let E_tot : ℕ := El₂ * (E_box + 1) + 2 + 2 * El₁
  refine ⟨C_tot, hC_tot, E_tot, ?_⟩
  intro s D_c Q M_m B L deg c m r_star F hc hDc1 hDc hm hm_r hmax_r hM1 hM_bd hB hF_bd hL
    hF_lip ε u
  set δ : ℝ := ∑ r : Fin d, |ε r|
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
  have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
  have hDcR1 : (1 : ℝ) ≤ (D_c : ℝ) := by exact_mod_cast hDc1
  set R : ℝ := Q * (D_c : ℝ) * M_m
  have hR1 : 1 ≤ R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ1 hDcR1) hM1
  by_cases hδ1 : 1 ≤ δ
  · have htri : ‖F (basisPhiInv D_c m r_star c (malcevMul (cBasis D_c m r_star c) ε u)) -
        F (basisPhiInv D_c m r_star c u)‖ ≤ 2 * B := by
      calc _ ≤ ‖F (basisPhiInv D_c m r_star c (malcevMul (cBasis D_c m r_star c) ε u))‖ +
            ‖F (basisPhiInv D_c m r_star c u)‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hF_bd _) (hF_bd _)
        _ = 2 * B := by ring
    have hnonneg : 0 ≤ L * C_tot * R ^ E_tot := by positivity
    calc _ ≤ 2 * B := htri
      _ ≤ 2 * B * δ := le_mul_of_one_le_right (by linarith) hδ1
      _ ≤ (2 * B + L * C_tot * R ^ E_tot) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ0
  · push Not at hδ1
    have hε_le_δ (i : Fin d) : |ε i| ≤ δ :=
      Finset.single_le_sum (f := fun r : Fin d ↦ |ε r|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hε_le_one (i : Fin d) : |ε i| ≤ 1 := (hε_le_δ i).trans hδ1.le
    have hc' := hc.basis hDc1 hDc hm hm_r hmax_r hM1 hM_bd
    set Q' : ℝ := 3 * bchS * (D_c : ℝ) * Q * M_m ^ 2
    have hQ'1 : 1 ≤ Q' := by linarith [hc'.2.2.1]
    have hQ'_le : Q' ≤ K₁ * R ^ 2 := by
      have hQ_le : Q ≤ Q ^ 2 := by nlinarith
      have hDc_le : (D_c : ℝ) ≤ (D_c : ℝ) ^ 2 := by nlinarith
      have hprod : (D_c : ℝ) * Q * M_m ^ 2 ≤ R ^ 2 := by
        have : R ^ 2 = Q ^ 2 * (D_c : ℝ) ^ 2 * M_m ^ 2 := by dsimp only [R]; ring
        rw [this]
        have h1 : Q * (D_c : ℝ) ≤ Q ^ 2 * (D_c : ℝ) ^ 2 :=
          mul_le_mul hQ_le hDc_le (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M_m ^ 2)
        linarith
      dsimp only [Q', K₁]
      nlinarith
    have hc'_bd : ∀ i j r, |cBasis D_c m r_star c i j r| ≤ Q' := hc'.abs_c_le
    have hx'_bd (i : Fin d) : |malcevToExp (cBasis D_c m r_star c) ε i| ≤
        Cb₁ * (Q' * 1) ^ Eb₁ :=
      hB₁ _ Q' 1 ε hQ'1 le_rfl hc'_bd hε_le_one i
    have hx'_diff (i : Fin d) : |malcevToExp (cBasis D_c m r_star c) ε i| ≤
        Cl₁ * (Q' * 1) ^ El₁ * δ := by
      have h0 : malcevToExp (cBasis D_c m r_star c) (0 : Fin d → ℝ) i = 0 := by
        rw [malcevToExp_zero (cBasis_strict hc D_c hmax_r)]; rfl
      have hlip := hL₁ _ Q' 1 δ ε (0 : Fin d → ℝ) hQ'1 le_rfl hδ0 hc'_bd hε_le_one
        (fun j ↦ by simp) (fun j ↦ by simpa using hε_le_δ j) i
      simpa [h0] using hlip
    have hlin_bd (y : Fin d → ℝ) {Y : ℝ} (hY : 0 ≤ Y) (hy : ∀ k, |y k| ≤ Y) (a : Fin d) :
        |basisLinScaleInv D_c m r_star y a| ≤ K_lin * R ^ 2 * Y := by
      have hmr1 : (1 : ℝ) ≤ |(m r_star : ℝ)| := by
        have h1 : 1 ≤ (m r_star).natAbs := Int.natAbs_pos.mpr hm_r
        have h2 : ((m r_star).natAbs : ℝ) = |(m r_star : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [← h2]; exact_mod_cast h1
      have hS_le : (basisScale d D_c (m := m) r_star : ℝ) ≤ bchS * (D_c : ℝ) * M_m := by
        rw [basisScale_def, Nat.cast_mul, Nat.cast_mul]
        have hmr_le : ((m r_star).natAbs : ℝ) ≤ M_m := by
          have : ((m r_star).natAbs : ℝ) = |(m r_star : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [this]; exact hM_bd r_star
        exact mul_le_mul_of_nonneg_left hmr_le (by positivity)
      have hinv_le : |basisLinInv m r_star y a| ≤ ((d : ℝ) + 1) * M_m * Y := by
        by_cases ha : a = r_star
        · subst ha
          rw [basisLinInv_rstar]
          have hsum_le : |(∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
              (m (basisPerm a k) : ℝ) * y k) / (m a : ℝ)| ≤ (d : ℝ) * M_m * Y := by
            rw [abs_div]
            have hnum : |∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
                (m (basisPerm a k) : ℝ) * y k| ≤ (d : ℝ) * M_m * Y := by
              calc _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
                    |(m (basisPerm a k) : ℝ) * y k| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val), M_m * Y := by
                    refine Finset.sum_le_sum fun k _ ↦ ?_
                    rw [abs_mul]
                    exact mul_le_mul (hM_bd _) (hy k) (abs_nonneg _) (by linarith)
                _ = ((Finset.univ.filter (fun k : Fin d ↦ 0 < k.val)).card : ℝ) * (M_m * Y) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (d : ℝ) * (M_m * Y) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
                _ = (d : ℝ) * M_m * Y := by ring
            calc _ ≤ (d : ℝ) * M_m * Y / 1 :=
                  div_le_div₀ (by positivity) hnum zero_lt_one hmr1
              _ = (d : ℝ) * M_m * Y := div_one _
          calc _ ≤ |y ⟨0, Nat.zero_lt_of_lt a.isLt⟩| +
                |(∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 0 < k.val),
                  (m (basisPerm a k) : ℝ) * y k) / (m a : ℝ)| := abs_sub _ _
            _ ≤ 1 * M_m * Y + (d : ℝ) * M_m * Y := by
                have hy0 : |y ⟨0, Nat.zero_lt_of_lt a.isLt⟩| ≤ 1 * M_m * Y := by
                  nlinarith [hy ⟨0, Nat.zero_lt_of_lt a.isLt⟩]
                linarith
            _ = ((d : ℝ) + 1) * M_m * Y := by ring
        · rw [basisLinInv_ne_rstar m r_star y ha]
          have h1 : (1 : ℝ) ≤ ((d : ℝ) + 1) * M_m := by
            have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
            exact one_le_mul_of_one_le_of_one_le hd1 hM1
          calc |y ((basisPerm r_star).symm a)| ≤ Y := hy _
            _ ≤ ((d : ℝ) + 1) * M_m * Y := le_mul_of_one_le_left hY h1
      rw [basisLinScaleInv_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hDM_le : (D_c : ℝ) * M_m ^ 2 ≤ R ^ 2 := by
        have h1 : (D_c : ℝ) ≤ Q ^ 2 * (D_c : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ Q ^ 2 := by nlinarith
          have : (D_c : ℝ) ≤ (D_c : ℝ) ^ 2 := by nlinarith
          nlinarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M_m ^ 2)
        have hR2 : R ^ 2 = Q ^ 2 * (D_c : ℝ) ^ 2 * M_m ^ 2 := by dsimp only [R]; ring
        linarith
      calc _ ≤ (bchS * (D_c : ℝ) * M_m) * (((d : ℝ) + 1) * M_m * Y) :=
            mul_le_mul hS_le hinv_le (abs_nonneg _) (by positivity)
        _ = K_lin * ((D_c : ℝ) * M_m ^ 2) * Y := by dsimp only [K_lin]; ring
        _ ≤ K_lin * R ^ 2 * Y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDM_le (by positivity)) hY
    set M_box : ℝ := C_box * R ^ E_box
    have hM_box1 : 1 ≤ M_box := one_le_mul_of_one_le_of_one_le hC_box (one_le_pow₀ hR1)
    have hz_bd (a : Fin d) :
        |basisLinScaleInv D_c m r_star (malcevToExp (cBasis D_c m r_star c) ε) a| ≤ M_box := by
      have h1 := hlin_bd _ (by positivity) hx'_bd a
      have hQ'pow : (Q' * 1) ^ Eb₁ ≤ K₁ ^ Eb₁ * R ^ (2 * Eb₁) := by
        rw [mul_one, pow_mul]
        calc Q' ^ Eb₁ ≤ (K₁ * R ^ 2) ^ Eb₁ := pow_le_pow_left₀ (by positivity) hQ'_le Eb₁
          _ = K₁ ^ Eb₁ * (R ^ 2) ^ Eb₁ := mul_pow _ _ _
      calc _ ≤ K_lin * R ^ 2 * (Cb₁ * (Q' * 1) ^ Eb₁) := h1
        _ ≤ K_lin * R ^ 2 * (Cb₁ * (K₁ ^ Eb₁ * R ^ (2 * Eb₁))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ'pow (by positivity))
              (by positivity)
        _ = M_box := by dsimp only [M_box, C_box, E_box]; rw [pow_add]; ring
    set δ_z : ℝ := K_lin * Cl₁ * K₁ ^ El₁ * R ^ (2 + 2 * El₁) * δ
    have hδz0 : 0 ≤ δ_z := by positivity
    have hz_diff (a : Fin d) :
        |basisLinScaleInv D_c m r_star (malcevToExp (cBasis D_c m r_star c) ε) a| ≤ δ_z := by
      have h1 := hlin_bd _ (by positivity) hx'_diff a
      have hQ'pow : (Q' * 1) ^ El₁ ≤ K₁ ^ El₁ * R ^ (2 * El₁) := by
        rw [mul_one, pow_mul]
        calc Q' ^ El₁ ≤ (K₁ * R ^ 2) ^ El₁ := pow_le_pow_left₀ (by positivity) hQ'_le El₁
          _ = K₁ ^ El₁ * (R ^ 2) ^ El₁ := mul_pow _ _ _
      calc _ ≤ K_lin * R ^ 2 * (Cl₁ * (Q' * 1) ^ El₁ * δ) := h1
        _ ≤ K_lin * R ^ 2 * (Cl₁ * (K₁ ^ El₁ * R ^ (2 * El₁)) * δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ'pow (by positivity)) hδ0) (by positivity)
        _ = δ_z := by dsimp only [δ_z]; rw [pow_add]; ring
    have hphi_bd (r : Fin d) : |basisPhiInv D_c m r_star c ε r| ≤
        Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁ * R ^ E_tot * δ := by
      have h0 : expToMalcev c (0 : Fin d → ℝ) r = 0 := by rw [expToMalcev_zero hc.strict]; rfl
      have hlip := hL₂ c Q M_box δ_z
        (basisLinScaleInv D_c m r_star (malcevToExp (cBasis D_c m r_star c) ε)) (0 : Fin d → ℝ)
        hQ1 hM_box1 hδz0 hc.abs_c_le hz_bd (fun j ↦ by simp; linarith)
        (fun j ↦ by simpa using hz_diff j) r
      rw [h0, sub_zero] at hlip
      have hQM_le : Q * M_box ≤ C_box * R ^ (E_box + 1) := by
        have hQR : Q ≤ R := by
          have : 1 ≤ (D_c : ℝ) * M_m := one_le_mul_of_one_le_of_one_le hDcR1 hM1
          dsimp only [R]; nlinarith
        calc Q * M_box = C_box * (Q * R ^ E_box) := by dsimp only [M_box]; ring
          _ ≤ C_box * (R * R ^ E_box) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQR (by positivity))
                (by positivity)
          _ = C_box * R ^ (E_box + 1) := by rw [← pow_succ']
      calc |basisPhiInv D_c m r_star c ε r|
        _ ≤ Cl₂ * (Q * M_box) ^ El₂ * δ_z := hlip
        _ ≤ Cl₂ * (C_box * R ^ (E_box + 1)) ^ El₂ * δ_z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hQM_le El₂) (by positivity)) hδz0
        _ = Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁ * R ^ E_tot * δ := by
            dsimp only [δ_z, E_tot]
            rw [mul_pow, ← pow_mul, pow_add, pow_add]; ring
    have hsum_phi : ∑ r : Fin d, |basisPhiInv D_c m r_star c ε r| ≤
        C_tot * R ^ E_tot * δ := by
      calc ∑ r : Fin d, |basisPhiInv D_c m r_star c ε r|
        _ ≤ ∑ _r : Fin d, (Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁ * R ^ E_tot * δ) :=
            Finset.sum_le_sum fun r _ ↦ hphi_bd r
        _ = (d : ℝ) * (Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁ * R ^ E_tot * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Cl₂ * C_box ^ El₂ * K_lin * Cl₁ * K₁ ^ El₁ * R ^ E_tot * δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_tot * R ^ E_tot * δ := by dsimp only [C_tot]; ring
    dsimp only
    rw [basisPhiInv_malcevMul hc hm hm_r hmax_r ε u]
    calc ‖F (malcevMul c (basisPhiInv D_c m r_star c ε) (basisPhiInv D_c m r_star c u)) -
          F (basisPhiInv D_c m r_star c u)‖
      _ ≤ L * ∑ r : Fin d, |basisPhiInv D_c m r_star c ε r| := hF_lip _ _
      _ ≤ L * (C_tot * R ^ E_tot * δ) := mul_le_mul_of_nonneg_left hsum_phi hL
      _ ≤ (2 * B + L * C_tot * R ^ E_tot) * δ := by
          have : 0 ≤ 2 * B * δ := by positivity
          linarith

/-! ### Section 3: Pullback Horizontal Character `basisPullbackChar` -/

/-- Pullback of an integer character `k'` on the basis-changed nilmanifold `cBasis D_c m r_star c`
to an integer character on the original nilmanifold `c`. -/
def basisPullbackChar {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d) (k' : Fin d → ℤ)
    (a : Fin d) : ℤ :=
  if a = r_star then k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ * m r_star
  else k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ * m a + m r_star * k' ((basisPerm r_star).symm a)

@[simp] theorem basisPullbackChar_rstar {d : ℕ} (m : Fin d → ℤ) (r_star : Fin d)
    (k' : Fin d → ℤ) :
    basisPullbackChar m r_star k' r_star = k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ * m r_star := by
  simp [basisPullbackChar]

theorem basisPullbackChar_ne_rstar {d : ℕ} (m : Fin d → ℤ) {r_star a : Fin d}
    (ha : a ≠ r_star) (k' : Fin d → ℤ) :
    basisPullbackChar m r_star k' a =
      k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ * m a + m r_star * k' ((basisPerm r_star).symm a) := by
  simp [basisPullbackChar, ha]

theorem basisPullbackChar_ne_zero {d : ℕ} {m : Fin d → ℤ} {r_star : Fin d}
    (hm_r : m r_star ≠ 0) {k' : Fin d → ℤ} (hk' : k' ≠ 0) :
    basisPullbackChar m r_star k' ≠ 0 := by
  intro h0
  have h00 : k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ = 0 := by
    have hr := congrFun h0 r_star
    rw [basisPullbackChar_rstar, Pi.zero_apply] at hr
    exact (mul_eq_zero.mp hr).resolve_right hm_r
  apply hk'
  funext j
  by_cases hj : j.val = 0
  · have : j = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext hj
    rw [this, h00]; rfl
  · have hne : basisPerm r_star j ≠ r_star := basisPerm_ne_rstar (Nat.pos_of_ne_zero hj)
    have ha := congrFun h0 (basisPerm r_star j)
    rw [basisPullbackChar_ne_rstar m hne k', h00, zero_mul, zero_add,
      Equiv.symm_apply_apply, Pi.zero_apply] at ha
    exact (mul_eq_zero.mp ha).resolve_left hm_r

theorem abs_basisPullbackChar_le {d : ℕ} {m : Fin d → ℤ} {r_star : Fin d} {k' : Fin d → ℤ}
    {M_m M_k : ℝ} (hMm : 0 ≤ M_m) (hMk : 0 ≤ M_k)
    (hm : ∀ a, |(m a : ℝ)| ≤ M_m) (hk : ∀ j, |(k' j : ℝ)| ≤ M_k) (a : Fin d) :
    |(basisPullbackChar m r_star k' a : ℝ)| ≤ 2 * M_m * M_k := by
  by_cases ha : a = r_star
  · subst ha
    rw [basisPullbackChar_rstar, Int.cast_mul, abs_mul]
    have h1 := mul_le_mul (hk ⟨0, Nat.zero_lt_of_lt a.isLt⟩) (hm a) (abs_nonneg _) hMk
    nlinarith
  · rw [basisPullbackChar_ne_rstar m ha k', Int.cast_add, Int.cast_mul, Int.cast_mul]
    have h1 : |(k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ : ℝ) * (m a : ℝ)| ≤ M_k * M_m := by
      rw [abs_mul]; exact mul_le_mul (hk _) (hm a) (abs_nonneg _) hMk
    have h2 : |(m r_star : ℝ) * (k' ((basisPerm r_star).symm a) : ℝ)| ≤ M_m * M_k := by
      rw [abs_mul]; exact mul_le_mul (hm r_star) (hk _) (abs_nonneg _) hMm
    linarith [abs_add_le ((k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ : ℝ) * (m a : ℝ))
      ((m r_star : ℝ) * (k' ((basisPerm r_star).symm a) : ℝ))]

theorem sum_mul_basisPullbackChar_eq_mat {d D_c : ℕ} (hDc1 : 1 ≤ D_c)
    {m : Fin d → ℤ} {r_star : Fin d} (hm_r : m r_star ≠ 0)
    (k' : Fin d → ℤ) (x : Fin d → ℝ) :
    ∑ a : Fin d, (basisPullbackChar m r_star k' a : ℝ) * x a =
      (basisScale d D_c (m := m) r_star : ℝ) * (m r_star : ℝ) *
        ∑ j : Fin d, (k' j : ℝ) * basisLinScaleFwd D_c m r_star x j := by
  set D : ℝ := (basisScale d D_c (m := m) r_star : ℝ)
  have hD_ne : D ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (basisScale_pos hDc1 hm_r))
  have hmr_ne : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  have hscale : ∑ j : Fin d, (k' j : ℝ) * basisLinScaleFwd D_c m r_star x j =
      D⁻¹ * ∑ j : Fin d, (k' j : ℝ) * basisLinFwd m r_star x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [basisLinScaleFwd_apply]; dsimp only [D]; ring
  rw [hscale]
  have hcancel : D * (m r_star : ℝ) *
      (D⁻¹ * ∑ j : Fin d, (k' j : ℝ) * basisLinFwd m r_star x j) =
      (m r_star : ℝ) * ∑ j : Fin d, (k' j : ℝ) * basisLinFwd m r_star x j := by
    field_simp [hD_ne]
  rw [hcancel]
  let j0 : Fin d := ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  rw [basisLinFwd_zero, mul_add]
  have hterm0 : (m r_star : ℝ) * ((k' j0 : ℝ) * ((∑ a : Fin d, (m a : ℝ) * x a) / (m r_star : ℝ))) =
      ∑ a : Fin d, (k' j0 : ℝ) * (m a : ℝ) * x a := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp [hmr_ne]
  have hterm_rest : (m r_star : ℝ) *
      ∑ j ∈ Finset.univ.erase j0, (k' j : ℝ) * basisLinFwd m r_star x j =
      ∑ a : Fin d, (if a = r_star then (0 : ℝ)
        else (m r_star : ℝ) * (k' ((basisPerm r_star).symm a) : ℝ)) * x a := by
    rw [Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.univ.erase j0,
        (m r_star : ℝ) * ((k' j : ℝ) * basisLinFwd m r_star x j) =
        ∑ j : Fin d, (if j = j0 then (0 : ℝ)
          else (m r_star : ℝ) * (k' j : ℝ) * x (basisPerm r_star j)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hjne (Fin.ext h0)
      simp only [hjne, ↓reduceIte, basisLinFwd_pos m r_star x hjpos]; ring
    rw [h1, ← (basisPerm r_star).symm.sum_comp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = r_star
    · subst ha; simp [j0]
    · have hne : (basisPerm r_star).symm a ≠ j0 := by
        intro h
        have := congrArg (basisPerm r_star) h
        rw [Equiv.apply_symm_apply, basisPerm_zero] at this
        exact ha this
      simp only [ha, hne, ↓reduceIte, Equiv.apply_symm_apply]
  rw [hterm0, hterm_rest, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a = r_star
  · subst ha
    simp only [basisPullbackChar_rstar, ↓reduceIte, zero_mul, add_zero, Int.cast_mul]
    ring
  · simp only [basisPullbackChar_ne_rstar m ha k', ha, ↓reduceIte, Int.cast_add, Int.cast_mul]
    ring

theorem isCoordHorizChar_basisPullbackChar {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) {k' : Fin d → ℤ}
    (hk' : IsCoordHorizChar (cBasis D_c m r_star c) k') :
    IsCoordHorizChar c (basisPullbackChar m r_star k') := by
  intro i j
  rw [sum_mul_basisPullbackChar_eq_mat hDc1 hm_r k' (c i j)]
  suffices h0 : ∑ r : Fin d, (k' r : ℝ) * basisLinScaleFwd D_c m r_star (c i j) r = 0 by
    rw [h0, mul_zero]
  have hlin (r : Fin d) : basisLinScaleFwd D_c m r_star (c i j) r =
      ∑ p : Fin d, ∑ q : Fin d,
        cBasis D_c m r_star c p q r *
          basisMatScaleFwd D_c m r_star p i * basisMatScaleFwd D_c m r_star q j := by
    rw [basisLinScaleFwd_apply, basisLinFwd_apply, Finset.mul_sum]
    have hmat : ∑ a : Fin d, (basisScale d D_c (m := m) r_star : ℝ)⁻¹ *
        (basisMatFwd m r_star r a * c i j a) =
        ∑ a : Fin d, basisMatScaleFwd D_c m r_star r a * c i j a :=
      Finset.sum_congr rfl fun a _ ↦ by rw [basisMatScaleFwd_apply]; ring
    rw [hmat]
    exact basisMatScaleFwd_hom hc hDc1 hm hm_r i j r
  simp_rw [hlin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hfac : ∑ r : Fin d, (k' r : ℝ) *
      (cBasis D_c m r_star c p q r *
        basisMatScaleFwd D_c m r_star p i * basisMatScaleFwd D_c m r_star q j) =
      (∑ r : Fin d, (k' r : ℝ) * cBasis D_c m r_star c p q r) *
        (basisMatScaleFwd D_c m r_star p i * basisMatScaleFwd D_c m r_star q j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfac, hk' p q, zero_mul]

theorem sum_mul_basisPullbackChar_eq {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    {k' : Fin d → ℤ} (hk' : IsCoordHorizChar (cBasis D_c m r_star c) k') (t : Fin d → ℝ) :
    ∑ a : Fin d, (basisPullbackChar m r_star k' a : ℝ) * t a =
      ((basisScale d D_c (m := m) r_star : ℤ) * m r_star : ℝ) *
        ∑ j : Fin d, (k' j : ℝ) * basisPhi D_c m r_star c t j := by
  have hk := isCoordHorizChar_basisPullbackChar hc hDc1 hm hm_r hk'
  have hc' := cBasis_strict hc D_c hmax_r
  have h1 : ∑ a : Fin d, (basisPullbackChar m r_star k' a : ℝ) * malcevToExp c t a =
      ∑ a : Fin d, (basisPullbackChar m r_star k' a : ℝ) * t a := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevToExp_of_isCoordHorizChar hc.strict hk t
  have h2 : ∑ j : Fin d, (k' j : ℝ) *
      malcevToExp (cBasis D_c m r_star c) (basisPhi D_c m r_star c t) j =
      ∑ j : Fin d, (k' j : ℝ) * basisPhi D_c m r_star c t j := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevToExp_of_isCoordHorizChar hc' hk' (basisPhi D_c m r_star c t)
  rw [← h1, sum_mul_basisPullbackChar_eq_mat hDc1 hm_r k' (malcevToExp c t), ← h2, basisPhi_def,
    malcevToExp_expToMalcev hc']
  push_cast; rfl

/-! ### Section 4: Binomial Polynomial Factorization and Smoothness-Norm Transfer -/

private lemma choosePoly_eval_succ_sub (k : ℕ) (x : ℝ) :
    (choosePoly (k + 1)).eval (x + 1) - (choosePoly (k + 1)).eval x = (choosePoly k).eval x := by
  have h := congrArg (fun p : Polynomial ℝ ↦ p.eval x) (choosePoly_comp_X_add_one k)
  simpa [Polynomial.eval_sub, Polynomial.eval_comp] using h

theorem choosePoly_eval_add_int : ∀ (j : ℕ) (a b : ℤ),
    (choosePoly j).eval ((a + b : ℤ) : ℝ) =
      ∑ k ∈ Finset.range (j + 1),
        (choosePoly (j - k)).eval (a : ℝ) * (choosePoly k).eval (b : ℝ)
  | 0, a, b => by simp [choosePoly_zero]
  | j + 1, a, b => by
    have ih := choosePoly_eval_add_int j a
    let F : ℤ → ℝ := fun n ↦
      (choosePoly (j + 1)).eval ((a + n : ℤ) : ℝ) -
        ∑ k ∈ Finset.range (j + 2),
          (choosePoly (j + 1 - k)).eval (a : ℝ) * (choosePoly k).eval (n : ℝ)
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [add_zero, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [choosePoly_eval_zero, hk]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
    have hFstep (n : ℤ) : F (n + 1) = F n := by
      suffices hdiff : F (n + 1) - F n = 0 by linarith
      dsimp only [F]
      have hL : (choosePoly (j + 1)).eval ((a + (n + 1) : ℤ) : ℝ) -
          (choosePoly (j + 1)).eval ((a + n : ℤ) : ℝ) =
          (choosePoly j).eval ((a + n : ℤ) : ℝ) := by
        have h1 : ((a + (n + 1) : ℤ) : ℝ) = ((a + n : ℤ) : ℝ) + 1 := by push_cast; ring
        rw [h1, choosePoly_eval_succ_sub]
      have hR : ∑ k ∈ Finset.range (j + 2),
          (choosePoly (j + 1 - k)).eval (a : ℝ) * (choosePoly k).eval ((n + 1 : ℤ) : ℝ) -
          ∑ k ∈ Finset.range (j + 2),
          (choosePoly (j + 1 - k)).eval (a : ℝ) * (choosePoly k).eval (n : ℝ) =
          (choosePoly j).eval ((a + n : ℤ) : ℝ) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
        simp only [choosePoly_zero, Polynomial.eval_one, mul_one, sub_self, add_zero]
        rw [ih n]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_sub]
        have h1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [h1, choosePoly_eval_succ_sub, Nat.succ_sub_succ]
      linarith
    have hFb : F b = 0 := by
      refine Int.induction_on b hF0 (fun m hm ↦ by rw [hFstep, hm]) (fun m hm ↦ ?_)
      have hs := hFstep (-(m : ℤ) - 1)
      have heq : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [heq] at hs
      linarith
    exact sub_eq_zero.mp hFb

theorem choosePoly_eval_nat (k n : ℕ) :
    (choosePoly k).eval (n : ℝ) = (Nat.choose n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [choosePoly_zero]
    | succ k => simp [choosePoly_eval_zero]
  | succ n ih =>
    cases k with
    | zero => simp [choosePoly_zero]
    | succ k =>
      have h1 := choosePoly_eval_succ_sub k (n : ℝ)
      rw [Nat.cast_add, Nat.cast_one, Nat.choose_succ_succ, Nat.cast_add]
      linarith [ih (k + 1), ih k]

theorem abs_choosePoly_eval_nat_le (k n : ℕ) :
    |(choosePoly k).eval (n : ℝ)| ≤ (n : ℝ) ^ k := by
  rw [choosePoly_eval_nat, abs_of_nonneg (Nat.cast_nonneg _)]
  have hle : Nat.choose n k ≤ n ^ k := by
    have h1 : Nat.choose n k * k.factorial = n.descFactorial k :=
      (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
    have h2 : n.descFactorial k ≤ n ^ k := Nat.descFactorial_le_pow n k
    have h3 : Nat.choose n k ≤ Nat.choose n k * k.factorial :=
      Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    exact h3.trans (h1.trans_le h2)
  exact_mod_cast hle

private lemma factorial_mul_ring_choose_eq_prod : ∀ (k : ℕ) (n : ℤ),
    (k.factorial : ℤ) * Ring.choose n k = ∏ i ∈ Finset.range k, (n - (i : ℤ))
  | 0, _ => by simp
  | k + 1, n => by
    have ih := factorial_mul_ring_choose_eq_prod k
    let F : ℤ → ℤ := fun m ↦
      ((k + 1).factorial : ℤ) * Ring.choose m (k + 1) -
        ∏ i ∈ Finset.range (k + 1), (m - (i : ℤ))
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [Ring.choose_zero_succ, mul_zero, Finset.prod_range_succ']
      simp
    have hFstep (m : ℤ) : F (m + 1) = F m := by
      suffices hdiff : F (m + 1) - F m = 0 by omega
      dsimp only [F]
      have hL : ((k + 1).factorial : ℤ) * Ring.choose (m + 1) (k + 1) -
          ((k + 1).factorial : ℤ) * Ring.choose m (k + 1) =
          ((k + 1 : ℕ) : ℤ) * ∏ i ∈ Finset.range k, (m - (i : ℤ)) := by
        rw [← mul_sub, Ring.choose_succ_succ, add_sub_cancel_right,
          Nat.factorial_succ, Nat.cast_mul, mul_assoc, ih m]
      have hR1 : ∏ i ∈ Finset.range (k + 1), (m + 1 - (i : ℤ)) =
          (m + 1) * ∏ i ∈ Finset.range k, (m - (i : ℤ)) := by
        rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        push_cast; ring
      have hR2 : ∏ i ∈ Finset.range (k + 1), (m - (i : ℤ)) =
          (∏ i ∈ Finset.range k, (m - (i : ℤ))) * (m - (k : ℤ)) :=
        Finset.prod_range_succ _ k
      have hR : ∏ i ∈ Finset.range (k + 1), (m + 1 - (i : ℤ)) -
          ∏ i ∈ Finset.range (k + 1), (m - (i : ℤ)) =
          ((k + 1 : ℕ) : ℤ) * ∏ i ∈ Finset.range k, (m - (i : ℤ)) := by
        rw [hR1, hR2]; push_cast; ring
      linarith
    have hFn : F n = 0 := by
      refine Int.induction_on n hF0 (fun m hm ↦ by rw [hFstep, hm]) (fun m hm ↦ ?_)
      have hs := hFstep (-(m : ℤ) - 1)
      have heq : -(m : ℤ) - 1 + 1 = -(m : ℤ) := by ring
      rw [heq] at hs; omega
    exact sub_eq_zero.mp hFn

theorem exists_int_choosePoly_diff_div {d_star j D_div P : ℕ}
    (hjd : j ≤ d_star) (hD : 1 ≤ D_div)
    (hdvd : d_star.factorial * D_div ∣ P) (n₀ n' : ℤ) :
    ∃ z : ℤ,
      ((choosePoly j).eval ((n₀ + (P : ℤ) * n' : ℤ) : ℝ) -
        (choosePoly j).eval (n₀ : ℝ)) / (D_div : ℝ) = (z : ℝ) := by
  have hD_ne : (D_div : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (choosePoly j).eval ((n₀ + (P : ℤ) * n' : ℤ) : ℝ) -
      (choosePoly j).eval (n₀ : ℝ) =
      ∑ k ∈ Finset.Icc 1 j,
        (choosePoly (j - k)).eval (n₀ : ℝ) * (choosePoly k).eval (((P : ℤ) * n' : ℤ) : ℝ) := by
    rw [choosePoly_eval_add_int, Finset.sum_range_succ']
    simp only [Nat.sub_zero, choosePoly_zero, Polynomial.eval_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have hklt := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro k hk
      have hkb := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hexp, Finset.sum_div]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 j) :
      ∃ z : ℤ, (choosePoly (j - k)).eval (n₀ : ℝ) *
        (choosePoly k).eval (((P : ℤ) * n' : ℤ) : ℝ) / (D_div : ℝ) = (z : ℝ) := by
    have hkb := Finset.mem_Icc.mp hk
    have hk_dvd : k.factorial * D_div ∣ P :=
      (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial (hkb.2.trans hjd)) D_div).trans hdvd
    obtain ⟨q, hq⟩ := hk_dvd
    have hprod : (k.factorial : ℤ) * Ring.choose ((P : ℤ) * n') k =
        ((P : ℤ) * n') * ∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ)) := by
      rw [factorial_mul_ring_choose_eq_prod]
      cases k with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel, Finset.prod_range_succ', Nat.cast_zero, sub_zero, mul_comm]
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine ⟨Ring.choose n₀ (j - k) * ((q : ℤ) * n' *
        ∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ))), ?_⟩
    rw [choosePoly_eval_int, choosePoly_eval_int]
    have hcast : ((k.factorial : ℤ) : ℝ) * ((Ring.choose ((P : ℤ) * n') k : ℤ) : ℝ) =
        ((P : ℤ) * n' : ℝ) *
          ((∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hprod
    have hP_cast : (P : ℝ) = (k.factorial : ℝ) * (D_div : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hrc : ((Ring.choose ((P : ℤ) * n') k : ℤ) : ℝ) / (D_div : ℝ) =
        ((q : ℤ) * n' *
          ∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ)) : ℤ) := by
      have h1 : (k.factorial : ℝ) * ((Ring.choose ((P : ℤ) * n') k : ℤ) : ℝ) =
          (k.factorial : ℝ) * ((D_div : ℝ) * ((q : ℝ) * (n' : ℝ) *
            ((∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ)) : ℤ) : ℝ))) := by
        calc _ = ((P : ℤ) * n' : ℝ) *
              ((∏ i ∈ Finset.range (k - 1), ((P : ℤ) * n' - ((i + 1 : ℕ) : ℤ)) : ℤ) : ℝ) := by
                simpa using hcast
          _ = _ := by rw [Int.cast_natCast, hP_cast]; ring
      have h2 := mul_left_cancel₀ hfac_ne h1
      rw [h2, mul_div_cancel_left₀ _ hD_ne]
      push_cast; ring
    rw [mul_div_assoc, hrc]
    push_cast; ring
  choose zf hzf using hterm
  refine ⟨∑ k ∈ (Finset.Icc 1 j).attach, zf k.val k.property, ?_⟩
  rw [← Finset.sum_attach (Finset.Icc 1 j), Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hzf k.val k.property

theorem abs_choosePoly_shift_sub_le {j n₀ t N : ℕ} {η : ℝ}
    (hn₀ : n₀ ≤ N) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ht : (t : ℝ) ≤ η * (N : ℝ)) :
    |(choosePoly j).eval (((n₀ + t : ℕ) : ℝ)) - (choosePoly j).eval (n₀ : ℝ)| ≤
      (j : ℝ) * η * (N : ℝ) ^ j := by
  have hadd : (choosePoly j).eval (((n₀ + t : ℕ) : ℝ)) - (choosePoly j).eval (n₀ : ℝ) =
      ∑ k ∈ Finset.Icc 1 j,
        (choosePoly (j - k)).eval (n₀ : ℝ) * (choosePoly k).eval (t : ℝ) := by
    have h1 := choosePoly_eval_add_int j (n₀ : ℤ) (t : ℤ)
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add] at h1
    rw [h1, Finset.sum_range_succ']
    simp only [Nat.sub_zero, choosePoly_zero, Polynomial.eval_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro k hk
      have hkb := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hadd]
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc |∑ k ∈ Finset.Icc 1 j,
          (choosePoly (j - k)).eval (n₀ : ℝ) * (choosePoly k).eval (t : ℝ)|
    _ ≤ ∑ k ∈ Finset.Icc 1 j,
          |(choosePoly (j - k)).eval (n₀ : ℝ) * (choosePoly k).eval (t : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 j, (η * (N : ℝ) ^ j) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkb := Finset.mem_Icc.mp hk
        rw [abs_mul]
        have h1 : |(choosePoly (j - k)).eval (n₀ : ℝ)| ≤ (N : ℝ) ^ (j - k) :=
          (abs_choosePoly_eval_nat_le (j - k) n₀).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn₀) _)
        have h2 : |(choosePoly k).eval (t : ℝ)| ≤ η ^ k * (N : ℝ) ^ k :=
          (abs_choosePoly_eval_nat_le k t).trans
            ((pow_le_pow_left₀ (Nat.cast_nonneg _) ht k).trans_eq (mul_pow η (N : ℝ) k))
        have hηk : η ^ k ≤ η := by
          rcases Nat.exists_eq_add_of_le' hkb.1 with ⟨m, rfl⟩
          calc η ^ (m + 1) = η ^ m * η := pow_succ η m
            _ ≤ 1 * η := mul_le_mul_of_nonneg_right (pow_le_one₀ hη0 hη1) hη0
            _ = η := one_mul η
        calc _ ≤ (N : ℝ) ^ (j - k) * (η ^ k * (N : ℝ) ^ k) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = η ^ k * ((N : ℝ) ^ (j - k) * (N : ℝ) ^ k) := by ring
          _ = η ^ k * (N : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hkb.2]
          _ ≤ η * (N : ℝ) ^ j := mul_le_mul_of_nonneg_right hηk (by positivity)
    _ = ((Finset.Icc 1 j).card : ℝ) * (η * (N : ℝ) ^ j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (j : ℝ) * η * (N : ℝ) ^ j := by rw [Nat.card_Icc]; simp; ring

theorem isCoordPolySeq_basisFactor {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g)
    (n₀ : ℤ) (P : ℤ) {Pe Pz : Polynomial ℝ}
    (hPe : Pe.natDegree ≤ deg r_star) (hPz : Pz.natDegree ≤ deg r_star)
    {c₀ c₁ : ℝ}
    (hlin : ∀ n' : ℤ,
      ∑ a : Fin d, (m a : ℝ) * g (n₀ + P * n') a -
        (m r_star : ℝ) * Pe.eval (n' : ℝ) - (m r_star : ℝ) * Pz.eval (n' : ℝ) =
        c₀ + c₁ * (n' : ℝ)) :
    IsCoordPolySeq (basisDeg deg r_star) (cBasis D_c m r_star c)
      (fun n' ↦ basisPhi D_c m r_star c
        (malcevMul c (malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))))
          (malcevMul c (g (n₀ + P * n'))
            (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ))))))) := by
  have hg_aff : IsCoordPolySeq deg c (fun n' ↦ g (n₀ + P * n')) := by
    have hcomp := hg.comp_affine P n₀
    convert hcomp using 1
    funext n'; congr 1; ring
  have hsingle_poly (Q_p : Polynomial ℝ) (hQp : Q_p.natDegree ≤ deg r_star) :
      IsCoordPolySeq deg c (fun n' ↦ Pi.single r_star (Q_p.eval (n' : ℝ))) := by
    refine ⟨fun r ↦ if r = r_star then Q_p else 0, fun r ↦ ?_, fun n' ↦ funext fun r ↦ ?_⟩
    · by_cases hr : r = r_star
      · subst hr; exact ⟨fun h ↦ absurd (hc.2.2.2.2.1 r).1 (by omega), by simpa using hQp⟩
      · simp [hr]
    · by_cases hr : r = r_star
      · subst hr; simp
      · simp [hr]
  let g₁ : ℤ → Fin d → ℝ := fun n' ↦
    malcevMul c (malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))))
      (malcevMul c (g (n₀ + P * n')) (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ)))))
  have hg₁ : IsCoordPolySeq deg c g₁ :=
    ((hsingle_poly Pe hPe).malcevInv hc.strict hc.graded).malcevMul hc.strict hc.graded
      (hg_aff.malcevMul hc.strict hc.graded ((hsingle_poly Pz hPz).malcevInv hc.strict hc.graded))
  have hg₁_exp := hg₁.malcevToExp hc.strict hc.graded
  obtain ⟨P_exp, hP_exp_deg, hP_exp_ev⟩ := hg₁_exp
  have hc' := cBasis_strict hc D_c hmax_r
  have hg_new_exp : IsCoordPolySeq (basisDeg deg r_star) (cBasis D_c m r_star c)
      (fun n' ↦ basisLinScaleFwd D_c m r_star (malcevToExp c (g₁ n'))) := by
    let Dinv : ℝ := (basisScale d D_c (m := m) r_star : ℝ)⁻¹
    let P0 : Polynomial ℝ :=
      Polynomial.C (Dinv * (m r_star : ℝ)⁻¹) * (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X)
    refine ⟨fun k ↦ if k.val = 0 then P0 else Polynomial.C Dinv * P_exp (basisPerm r_star k),
      fun k ↦ ?_, fun n' ↦ funext fun k ↦ ?_⟩
    · by_cases hk : k.val = 0
      · simp only [hk, ↓reduceIte, basisDeg_apply]
        refine ⟨fun h ↦ by omega, ?_⟩
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp only [hk, ↓reduceIte, basisDeg_apply]
        have hpos := (hc.2.2.2.2.1 (basisPerm r_star k)).1
        refine ⟨fun h ↦ by omega,
          (Polynomial.natDegree_C_mul_le _ _).trans (hP_exp_deg (basisPerm r_star k)).2⟩
    · by_cases hk : k.val = 0
      · have hk0 : k = ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ := Fin.ext hk
        dsimp only
        rw [basisLinScaleFwd_apply, hk0, basisLinFwd_zero]
        simp only [↓reduceIte]
        have hm_g1 : ∑ a : Fin d, (m a : ℝ) * malcevToExp c (g₁ n') a = c₀ + c₁ * (n' : ℝ) := by
          have h1 : ∑ a : Fin d, (m a : ℝ) * malcevToExp c (g₁ n') a =
              ∑ a : Fin d, (m a : ℝ) * g₁ n' a := by
            simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
              sum_mul_malcevToExp_of_isCoordHorizChar hc.strict hm (g₁ n')
          rw [h1]
          dsimp only [g₁]
          have hmul1 : ∑ a : Fin d, (m a : ℝ) *
              malcevMul c (malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))))
                (malcevMul c (g (n₀ + P * n'))
                  (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ))))) a =
              ∑ a : Fin d, (m a : ℝ) * malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))) a +
              ∑ a : Fin d, (m a : ℝ) * malcevMul c (g (n₀ + P * n'))
                (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ)))) a := by
            simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
              sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hm
                (malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))))
                (malcevMul c (g (n₀ + P * n'))
                  (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ)))))
          have hmul2 : ∑ a : Fin d, (m a : ℝ) * malcevMul c (g (n₀ + P * n'))
                (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ)))) a =
              ∑ a : Fin d, (m a : ℝ) * g (n₀ + P * n') a +
              ∑ a : Fin d, (m a : ℝ) * malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ))) a := by
            simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
              sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hm
                (g (n₀ + P * n')) (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ))))
          have hinv_s (v : ℝ) : ∑ a : Fin d, (m a : ℝ) *
              malcevInv c (Pi.single r_star v) a = -((m r_star : ℝ) * v) := by
            have hinv : ∑ a : Fin d, (m a : ℝ) * malcevInv c (Pi.single r_star v) a =
                -(∑ a : Fin d, (m a : ℝ) * (Pi.single r_star v : Fin d → ℝ) a) := by
              simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
                sum_mul_malcevInv_of_isCoordHorizChar (A := ℝ) hc.strict hm (Pi.single r_star v)
            rw [hinv, Finset.sum_eq_single r_star]
            · simp
            · intro a _ ha; simp [Pi.single_eq_of_ne ha]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hmul1, hmul2, hinv_s (Pe.eval (n' : ℝ)), hinv_s (Pz.eval (n' : ℝ))]
          linarith [hlin n']
        rw [hm_g1]
        simp only [P0, Dinv, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, div_eq_mul_inv]
        ring
      · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
        dsimp only
        rw [basisLinScaleFwd_apply, basisLinFwd_pos m r_star _ hkpos]
        simp only [hk, ↓reduceIte, Dinv, Polynomial.eval_mul, Polynomial.eval_C]
        dsimp only at hP_exp_ev
        rw [congrFun (hP_exp_ev n') (basisPerm r_star k)]
  exact hg_new_exp.expToMalcev hc' (cBasis_graded hc D_c hmax_r)

private lemma iterFwdDiff_coe_real (r : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    iterFwdDiff r (fun m ↦ (f m : AddCircle (1 : ℝ))) n =
      ((realFwdDiff r f n : ℝ) : AddCircle (1 : ℝ)) := by
  induction r generalizing n with
  | zero => simp [iterFwdDiff_zero, realFwdDiff_zero]
  | succ r ih =>
    rw [iterFwdDiff_succ, realFwdDiff_succ, ih (n + 1), ih n]
    exact (QuotientAddGroup.mk_sub _ _ _).symm

private lemma realFwdDiff_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ ∑ i ∈ s, f i m) n = ∑ i ∈ s, realFwdDiff r (f i) n := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih =>
    rw [realFwdDiff_succ, ih (n + 1), ih n, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (realFwdDiff_succ r (f i) n).symm

private lemma realFwdDiff_const_mul (a : ℝ) (f : ℤ → ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ a * f m) n = a * realFwdDiff r f n := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih => rw [realFwdDiff_succ, ih (n + 1), ih n, ← mul_sub, ← realFwdDiff_succ]

private lemma realFwdDiff_zero_fun (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun _ ↦ (0 : ℝ)) n = 0 := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih => rw [realFwdDiff_succ, ih (n + 1), ih n, sub_self]

private lemma realFwdDiff_poly_eq_zero : ∀ (r : ℕ) (p : Polynomial ℝ),
    (p = 0 ∨ p.natDegree < r) → ∀ n : ℤ, realFwdDiff r (fun m ↦ p.eval (m : ℝ)) n = 0
  | 0, p, hp, n => by
    rcases hp with rfl | hlt
    · simp [realFwdDiff_zero]
    · exact absurd hlt (Nat.not_lt_zero _)
  | r + 1, p, hp, n => by
    rw [realFwdDiff_succ]
    rcases hp with rfl | hlt
    · simp [Polynomial.eval_zero, realFwdDiff_zero_fun]
    · let q : Polynomial ℝ := p.comp (Polynomial.X + 1) - p
      have hq_ev (m : ℤ) : p.eval ((m + 1 : ℤ) : ℝ) - p.eval (m : ℝ) = q.eval (m : ℝ) := by
        simp [q, Polynomial.eval_sub, Polynomial.eval_comp]
      have hshift : realFwdDiff r (fun m ↦ p.eval (m : ℝ)) (n + 1) -
          realFwdDiff r (fun m ↦ p.eval (m : ℝ)) n =
          realFwdDiff r (fun m : ℤ ↦ q.eval (m : ℝ)) n := by
        rw [← realFwdDiff_succ, realFwdDiff_succ_eq_shift]
        have hfun : (fun m : ℤ ↦ p.eval ((m + 1 : ℤ) : ℝ) - p.eval (m : ℝ)) =
            fun m : ℤ ↦ q.eval (m : ℝ) := funext hq_ev
        rw [hfun]
      rw [hshift]
      refine realFwdDiff_poly_eq_zero r q ?_ n
      by_cases hp0 : p = 0
      · exact Or.inl (by simp [q, hp0])
      · by_cases hq0 : q = 0
        · exact Or.inl hq0
        · right
          have hdeg := natDegree_comp_X_add_C_sub_le p (1 : ℝ)
          have hq_eq : q = p.comp (Polynomial.X + Polynomial.C 1) - p := by simp [q]
          rw [hq_eq] at hq0 ⊢
          by_cases hpdeg : p.natDegree = 0
          · exact absurd (hdeg.1 hpdeg) hq0
          · have := hdeg.2; omega

private lemma abs_realFwdDiff_le {r : ℕ} {g : ℤ → ℝ} {n : ℤ} {M : ℝ}
    (hg : ∀ l : ℕ, l ≤ r → |g (n + l)| ≤ M) :
    |realFwdDiff r g n| ≤ (2 : ℝ) ^ r * M := by
  induction r generalizing n with
  | zero => simpa [realFwdDiff_zero] using hg 0 le_rfl
  | succ r ih =>
    rw [realFwdDiff_succ]
    have h1 : |realFwdDiff r g (n + 1)| ≤ (2 : ℝ) ^ r * M :=
      ih fun l hl ↦ by
        have := hg (l + 1) (by omega)
        rwa [show n + 1 + (l : ℤ) = n + ((l + 1 : ℕ) : ℤ) by push_cast; ring]
    have h2 : |realFwdDiff r g n| ≤ (2 : ℝ) ^ r * M :=
      ih fun l hl ↦ hg l (by omega)
    calc |realFwdDiff r g (n + 1) - realFwdDiff r g n|
      _ ≤ |realFwdDiff r g (n + 1)| + |realFwdDiff r g n| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ r * M + (2 : ℝ) ^ r * M := add_le_add h1 h2
      _ = (2 : ℝ) ^ (r + 1) * M := by rw [pow_succ]; ring

theorem smoothnessNorm_choosePoly_prog_le {s j N N' P n₀ : ℕ} {δ : ℝ}
    (hjs : j ≤ s) (hN'1 : 1 ≤ N') (hn₀ : n₀ ≤ N) (hPN' : P * N' ≤ N) :
    smoothnessNorm s N'
      (fun m ↦ ((δ * (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * m : ℤ) : ℝ)) : AddCircle (1 : ℝ)))
      ≤ (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1)) * (|δ| * (N : ℝ) ^ j) := by
  rw [smoothnessNorm_le_iff (by positivity)]
  intro r hr
  have hrb := Finset.mem_Icc.mp hr
  rw [iterFwdDiff_coe_real]
  have hnorm_le : ‖((realFwdDiff r
      (fun m ↦ δ * (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * m : ℤ) : ℝ)) 0 : ℝ) :
        AddCircle (1 : ℝ))‖ ≤
      |realFwdDiff r
        (fun m ↦ δ * (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * m : ℤ) : ℝ)) 0| := by
    rw [AddCircle.norm_eq]; simp only [inv_one, one_mul, mul_one]; simpa using round_le _ 0
  have hexp : (fun m : ℤ ↦ δ * (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * m : ℤ) : ℝ)) =
      fun m ↦ ∑ t ∈ Finset.range (j + 1),
        (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
          (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ) := by
    funext m
    rw [choosePoly_eval_add_int j (n₀ : ℤ) ((P : ℤ) * m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Int.cast_natCast]; ring
  rw [hexp, realFwdDiff_sum] at hnorm_le ⊢
  have hterm (t : ℕ) (ht : t ∈ Finset.range (j + 1)) :
      (N' : ℝ) ^ r * |realFwdDiff r (fun m ↦ (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
        (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0| ≤
      (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * (|δ| * (N : ℝ) ^ j) := by
    rw [realFwdDiff_const_mul, abs_mul, abs_mul]
    have ht_le : t ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    by_cases htr : t < r
    · let p : Polynomial ℝ := (choosePoly t).comp (Polynomial.C (P : ℝ) * Polynomial.X)
      have hp_deg : p.natDegree < r := by
        have h1 : p.natDegree ≤ (choosePoly t).natDegree *
            (Polynomial.C (P : ℝ) * Polynomial.X).natDegree :=
          Polynomial.natDegree_comp_le
        have h2 : (Polynomial.C (P : ℝ) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        have h3 := natDegree_choosePoly_le t
        have h4 : (choosePoly t).natDegree *
            (Polynomial.C (P : ℝ) * Polynomial.X).natDegree ≤ t * 1 :=
          Nat.mul_le_mul h3 h2
        omega
      have hev : (fun m : ℤ ↦ (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) =
          fun m : ℤ ↦ p.eval (m : ℝ) := by
        funext m; simp [p, Polynomial.eval_comp]
      rw [hev, realFwdDiff_poly_eq_zero r p (Or.inr hp_deg) 0, abs_zero, mul_zero, mul_zero]
      positivity
    · push Not at htr
      have hdiff_le : |realFwdDiff r
          (fun m ↦ (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0| ≤
          (2 : ℝ) ^ r * ((P * r : ℕ) : ℝ) ^ t := by
        refine abs_realFwdDiff_le fun l hl ↦ ?_
        have hcast : (((P : ℤ) * (0 + (l : ℤ)) : ℤ) : ℝ) = ((P * l : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        refine (abs_choosePoly_eval_nat_le t (P * l)).trans ?_
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul_left P hl)) t
      have hn0_le : |(choosePoly (j - t)).eval (n₀ : ℝ)| ≤ (N : ℝ) ^ (j - t) :=
        (abs_choosePoly_eval_nat_le (j - t) n₀).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn₀) _)
      have hN'pow : (N' : ℝ) ^ r ≤ (N' : ℝ) ^ t :=
        pow_le_pow_right₀ (by exact_mod_cast hN'1) htr
      have hPN'pow : (N' : ℝ) ^ r * (P : ℝ) ^ t ≤ (N : ℝ) ^ t := by
        calc (N' : ℝ) ^ r * (P : ℝ) ^ t
          _ ≤ (N' : ℝ) ^ t * (P : ℝ) ^ t := mul_le_mul_of_nonneg_right hN'pow (by positivity)
          _ = ((P * N' : ℕ) : ℝ) ^ t := by rw [Nat.cast_mul, mul_pow]; ring
          _ ≤ (N : ℝ) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hPN') t
      have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hrb.2
      have hrt : (r : ℝ) ^ t ≤ ((s + 1 : ℝ) ^ s) := by
        have hr1 : (r : ℝ) ≤ (s + 1 : ℝ) := by exact_mod_cast (hrb.2.trans (Nat.le_succ s))
        calc (r : ℝ) ^ t ≤ (s + 1 : ℝ) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg r) hr1 t
          _ ≤ (s + 1 : ℝ) ^ s := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
              (ht_le.trans hjs)
      calc (N' : ℝ) ^ r * (|δ| * |(choosePoly (j - t)).eval (n₀ : ℝ)| *
              |realFwdDiff r (fun m ↦ (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0|)
        _ ≤ (N' : ℝ) ^ r * (|δ| * (N : ℝ) ^ (j - t) * ((2 : ℝ) ^ r * ((P * r : ℕ) : ℝ) ^ t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn0_le (abs_nonneg _))
              hdiff_le (abs_nonneg _) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ r * (r : ℝ) ^ t * |δ| * (N : ℝ) ^ (j - t) *
              ((N' : ℝ) ^ r * (P : ℝ) ^ t) := by
            rw [Nat.cast_mul, mul_pow]; ring
        _ ≤ (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * |δ| * (N : ℝ) ^ (j - t) * (N : ℝ) ^ t := by
            have h1 : (2 : ℝ) ^ r * (r : ℝ) ^ t ≤ (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) :=
              mul_le_mul h2r hrt (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hPN'pow (by positivity) (by positivity)
            have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ |δ| * (N : ℝ) ^ (j - t))
            linarith
        _ = (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * (|δ| * (N : ℝ) ^ j) := by
            rw [mul_assoc _ ((N : ℝ) ^ (j - t)), ← pow_add, Nat.sub_add_cancel ht_le]; ring
  calc (N' : ℝ) ^ r * ‖((∑ t ∈ Finset.range (j + 1),
        realFwdDiff r (fun m ↦ (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
          (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0 : ℝ) : AddCircle (1 : ℝ))‖
    _ ≤ (N' : ℝ) ^ r * |∑ t ∈ Finset.range (j + 1),
          realFwdDiff r (fun m ↦ (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
            (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0| :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ ≤ (N' : ℝ) ^ r * ∑ t ∈ Finset.range (j + 1),
          |realFwdDiff r (fun m ↦ (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
            (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ t ∈ Finset.range (j + 1), (N' : ℝ) ^ r *
          |realFwdDiff r (fun m ↦ (δ * (choosePoly (j - t)).eval (n₀ : ℝ)) *
            (choosePoly t).eval (((P : ℤ) * m : ℤ) : ℝ)) 0| := Finset.mul_sum _ _ _
    _ ≤ ∑ _t ∈ Finset.range (j + 1),
          ((2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * (|δ| * (N : ℝ) ^ j)) :=
        Finset.sum_le_sum hterm
    _ = ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * (|δ| * (N : ℝ) ^ j)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((s + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s * ((s + 1 : ℝ) ^ s) * (|δ| * (N : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hjs 1)) (by positivity)
    _ = (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1)) * (|δ| * (N : ℝ) ^ j) := by
        rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring

theorem sum_mul_basisFactor_eq {s d D_c : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (hDc1 : 1 ≤ D_c) {m : Fin d → ℤ} (hm : IsCoordHorizChar c m) {r_star : Fin d}
    (hm_r : m r_star ≠ 0) (hmax_r : ∀ a : Fin d, r_star < a → m a = 0)
    {k' : Fin d → ℤ} (hk' : IsCoordHorizChar (cBasis D_c m r_star c) k')
    (t : Fin d → ℝ) (e_r z_r : ℝ) :
    ∑ a : Fin d, (basisPullbackChar m r_star k' a : ℝ) * t a =
      ((basisScale d D_c (m := m) r_star : ℤ) * m r_star : ℝ) *
        (∑ j : Fin d, (k' j : ℝ) *
          basisPhi D_c m r_star c
            (malcevMul c (malcevInv c (Pi.single r_star e_r))
              (malcevMul c t (malcevInv c (Pi.single r_star z_r)))) j) +
      (k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ : ℝ) * ((m r_star : ℝ) * e_r) +
      (basisPullbackChar m r_star k' r_star : ℝ) * z_r := by
  let k := basisPullbackChar m r_star k'
  have hk := isCoordHorizChar_basisPullbackChar hc hDc1 hm hm_r hk'
  let t₁ := malcevMul c (malcevInv c (Pi.single r_star e_r))
    (malcevMul c t (malcevInv c (Pi.single r_star z_r)))
  have hphi := sum_mul_basisPullbackChar_eq hc hDc1 hm hm_r hmax_r hk' t₁
  have hmul1 : ∑ a : Fin d, (k a : ℝ) * t₁ a =
      ∑ a : Fin d, (k a : ℝ) * malcevInv c (Pi.single r_star e_r) a +
      ∑ a : Fin d, (k a : ℝ) * malcevMul c t (malcevInv c (Pi.single r_star z_r)) a := by
    dsimp only [k, t₁]
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hk
        (malcevInv c (Pi.single r_star e_r))
        (malcevMul c t (malcevInv c (Pi.single r_star z_r)))
  have hmul2 : ∑ a : Fin d, (k a : ℝ) * malcevMul c t (malcevInv c (Pi.single r_star z_r)) a =
      ∑ a : Fin d, (k a : ℝ) * t a +
      ∑ a : Fin d, (k a : ℝ) * malcevInv c (Pi.single r_star z_r) a := by
    dsimp only [k]
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hk
        t (malcevInv c (Pi.single r_star z_r))
  have hinv_s (v : ℝ) : ∑ a : Fin d, (k a : ℝ) * malcevInv c (Pi.single r_star v) a =
      -((k r_star : ℝ) * v) := by
    have h1 : ∑ a : Fin d, (k a : ℝ) * malcevInv c (Pi.single r_star v) a =
        -(∑ a : Fin d, (k a : ℝ) * (Pi.single r_star v : Fin d → ℝ) a) := by
      dsimp only [k]
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        sum_mul_malcevInv_of_isCoordHorizChar (A := ℝ) hc.strict hk (Pi.single r_star v)
    rw [h1, Finset.sum_eq_single r_star]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkr : (k r_star : ℝ) = (k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ : ℝ) * (m r_star : ℝ) := by
    dsimp only [k]; rw [basisPullbackChar_rstar, Int.cast_mul]
  dsimp only [k, t₁] at hmul1 hmul2 hinv_s hkr hphi
  have hkr_e : (basisPullbackChar m r_star k' r_star : ℝ) * e_r =
      (k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩ : ℝ) * ((m r_star : ℝ) * e_r) := by
    rw [hkr]; ring
  rw [hmul1, hmul2, hinv_s e_r, hinv_s z_r] at hphi
  linarith [hphi, hkr_e]

end QuotientGroup
