module

public import PaperLib.Geometry.Hyperbolic.Quaternionic.Projections
public import PaperLib.Geometry.Hyperbolic.Quaternionic.Transitivity

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Geodesic Endpoints and Real Circles in Quaternionic Hyperbolic Space

This module proves uniqueness of ordered ideal boundary endpoints for unit-speed geodesics through
distinct interior points (and for geodesics from a boundary point through an interior point) in
$\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$), and develops the theory of real circles
($\mathbb{R}$-circles) in $\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 2$), establishing the
equivalence between the totally real signature-$(2, 1)$ subspace definition and the
$\mathrm{Sp}(n, 1)$-orbit of the canonical $\mathbb{R}$-circle $C_0$.

## Main declarations

- `QuaternionicHyperbolic.existsUnique_geodesic_endpoints_of_ne`,
  `QuaternionicHyperbolic.geodesicEndpoints`,
  `QuaternionicHyperbolic.quatLine_geodesicEndpoints`,
  `QuaternionicHyperbolic.smul_geodesicEndpoints`: unique ordered ideal endpoints of the unit-speed
  geodesic passing through two distinct points of $\mathbf{H}_{\mathbb{H}}^n$.
- `QuaternionicHyperbolic.existsUnique_other_geodesic_endpoint`,
  `QuaternionicHyperbolic.geodesicEndpoint`,
  `QuaternionicHyperbolic.quatLine_geodesicEndpoint`,
  `QuaternionicHyperbolic.smul_geodesicEndpoint`: unique opposite boundary endpoint of the geodesic
  from a boundary point through an interior point.
- `QuaternionicHyperbolic.Sp.mulVecLinearEquiv`: the natural $\mathbb{R}$-linear equivalence of
  $\mathbb{H}^{n+1}$ induced by an element of $\mathrm{Sp}(n, 1)$.
- `QuaternionicHyperbolic.canonicalRealSubspace`, `QuaternionicHyperbolic.canonicalRCircle`,
  `QuaternionicHyperbolic.mem_canonicalRCircle_iff`: canonical $3$-dimensional real subspace $W_0$
  and canonical $\mathbb{R}$-circle $C_0 \subseteq \partial\mathbf{H}_{\mathbb{H}}^n$ with explicit
  Siegel coordinate parametrization.
- `QuaternionicHyperbolic.IsTotallyReal21Subspace`,
  `QuaternionicHyperbolic.isTotallyReal21Subspace_canonicalRealSubspace`,
  `QuaternionicHyperbolic.IsTotallyReal21Subspace.map_sp`: $3$-dimensional $\mathbb{R}$-subspaces
  of $\mathbb{H}^{n,1}$ on which the Hermitian form is real-valued of signature $(2, 1)$.
- `QuaternionicHyperbolic.IsRCircle`, `QuaternionicHyperbolic.isRCircle_canonicalRCircle`,
  `QuaternionicHyperbolic.isRCircle_iff_exists_sp_smul`,
  `QuaternionicHyperbolic.IsRCircle.smul`: $\mathbb{R}$-circles in
  $\partial\mathbf{H}_{\mathbb{H}}^n$ and their $\mathrm{Sp}(n, 1)$-orbit characterization.

## References

* Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*,
  arXiv:1505.01240 (2015) (source licensed under CC BY 4.0).
-/

public section

open Matrix Set
open scoped Quaternion RightActions

namespace QuaternionicHyperbolic

private lemma q_coe_ne_zero {r : ℝ} (hr : r ≠ 0) : (r : ℍ[ℝ]) ≠ 0 :=
  fun h ↦ hr (by simpa using congrArg QuaternionAlgebra.re h)

private lemma q_ms (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma fzl {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega

private lemma flz {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := (fzl hn).symm

private lemma isLift_o {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (originPoint hn)) (originLift n) :=
  stdLift_origin hn ▸ isLift_stdLift hn (coeBoundary (originPoint hn))

private lemma isLift_inf {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (inftyPoint hn)) (inftyLift n) :=
  stdLift_infty hn ▸ isLift_stdLift hn (coeBoundary (inftyPoint hn))

private lemma isLift_b {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeInterior (basePoint hn)) (baseLift n) :=
  stdLift_base hn ▸ isLift_stdLift hn (coeInterior (basePoint hn))

private lemma vg_zero {n : ℕ} (hn : 1 ≤ n) : verticalGeodesic hn 0 = basePoint hn :=
  (bergmanDist_eq_zero_iff hn).mp (by simpa using bergmanDist_geodesic_points hn 0)

private lemma isLift_smul_boundary {n : ℕ} {u : Boundary n} {uVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (g : Sp n) : IsLift (coeBoundary (g • u)) (g.val *ᵥ uVec) :=
  coeBoundary_smul g u ▸ hu.smul g

private lemma cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop}
    (h0 : P 0) (hl : P (Fin.last n)) (hm : ∀ k : Fin (n - 1), P (midIdx k))
    (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0
  · subst hi0; exact h0
  · by_cases hil : i = Fin.last n
    · subst hil; exact hl
    · have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      have ht : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hil (Fin.ext h)
      have hx : midIdx ⟨i.val - 1, by omega⟩ = i :=
        Fin.ext ((val_midIdx _).trans (Nat.sub_add_cancel hp))
      exact hx ▸ hm ⟨i.val - 1, by omega⟩

private lemma diagSp_mulVec_o {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    (diagSp hn μ hμ A).val *ᵥ originLift n = vecScale (originLift n) (star μ)⁻¹ :=
  funext (cases_zlm (by simp [fzl hn]) (by simp) fun k ↦ by
    rw [diagSp_mulVec_midIdx, vecScale_apply, originLift_of_ne_last (midIdx_ne_last k), zero_mul]
    simp [originLift_of_ne_last (midIdx_ne_last _), mulVec, dotProduct])

private lemma diagSp_mulVec_inf {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) :
    (diagSp hn μ hμ A).val *ᵥ inftyLift n = vecScale (inftyLift n) μ :=
  funext (cases_zlm (by simp) (by simp [flz hn]) fun k ↦ by
    rw [diagSp_mulVec_midIdx, vecScale_apply, inftyLift_of_ne_zero (midIdx_ne_zero k), zero_mul]
    simp [inftyLift_of_ne_zero (midIdx_ne_zero _), mulVec, dotProduct])

section GeodesicEndpoints

private lemma base_vertical_endpoints_unique {n : ℕ} (hn : 1 ≤ n) {d : ℝ} (hd : 0 < d)
    {u v : Boundary n} {uVec vVec : Fin (n + 1) → ℍ[ℝ]}
    (hu : IsLift (coeBoundary u) uVec) (hv : IsLift (coeBoundary v) vVec)
    (hnorm : hermForm uVec vVec = -1) {t₀ : ℝ}
    (hz : basePoint hn =
      geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t₀)
    (hw : verticalGeodesic hn d =
      geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm (t₀ + d)) :
    (u, v) = (inftyPoint hn, originPoint hn) := by
  let u' := vecScale uVec (Real.exp (t₀ / 2) : ℍ[ℝ])
  let v' := vecScale vVec (Real.exp (-t₀ / 2) : ℍ[ℝ])
  have hu' : IsLift (coeBoundary u) u' := hu.vecScale (q_coe_ne_zero (Real.exp_pos _).ne')
  have hv' : IsLift (coeBoundary v) v' := hv.vecScale (q_coe_ne_zero (Real.exp_pos _).ne')
  have hnorm' : hermForm u' v' = -1 := by
    dsimp only [u', v']
    rw [hermForm_vecScale_left, hermForm_vecScale_right, hnorm, Quaternion.star_coe, mul_neg_one,
      neg_mul, ← Quaternion.coe_mul, ← Real.exp_add, show -t₀ / 2 + t₀ / 2 = 0 by ring,
      Real.exp_zero, Quaternion.coe_one]
  have hgl0 : geodesicLift u' v' 0 = geodesicLift uVec vVec t₀ := funext fun i ↦ by
    simp [u', v', vecScale_apply]
  have hgld : geodesicLift u' v' d = geodesicLift uVec vVec (t₀ + d) := funext fun i ↦ by
    dsimp only [u', v']
    rw [geodesicLift_apply, geodesicLift_apply, vecScale_apply, vecScale_apply, mul_assoc,
      mul_assoc, ← Quaternion.coe_mul, ← Quaternion.coe_mul, ← Real.exp_add, ← Real.exp_add,
      show t₀ / 2 + d / 2 = (t₀ + d) / 2 by ring,
      show -t₀ / 2 + -d / 2 = -(t₀ + d) / 2 by ring]
  let g₀ := geodesicLift (inftyLift n) (originLift n) 0
  let gd := geodesicLift (inftyLift n) (originLift n) d
  have hg₀_lift : IsLift (coeInterior (basePoint hn)) g₀ := by
    rw [← vg_zero hn, ← geodesicOfLifts_infty_origin hn 0]
    exact isLift_geodesicOfLifts (inftyLift n) (originLift n) _ _ _ 0
  have hgd_lift : IsLift (coeInterior (verticalGeodesic hn d)) gd := by
    rw [← geodesicOfLifts_infty_origin hn d]
    exact isLift_geodesicOfLifts (inftyLift n) (originLift n) _ _ _ d
  have hu'0_lift : IsLift (coeInterior (basePoint hn)) (geodesicLift u' v' 0) := by
    rw [hgl0, hz]; exact isLift_geodesicOfLifts uVec vVec _ _ hnorm t₀
  have hu'd_lift : IsLift (coeInterior (verticalGeodesic hn d)) (geodesicLift u' v' d) := by
    rw [hgld, hw]; exact isLift_geodesicOfLifts uVec vVec _ _ hnorm (t₀ + d)
  obtain ⟨lam, hlam, h0_eq⟩ := hg₀_lift.eq_vecScale hu'0_lift
  obtain ⟨mu, _, hd_eq⟩ := hgd_lift.eq_vecScale hu'd_lift
  have hmu_norm : ‖mu‖ ^ 2 = 1 := by
    have hq := congrArg hermQuad hd_eq
    rw [hermQuad_geodesicLift hu'.isNull_of_boundary hv'.isNull_of_boundary hnorm' d,
      hermQuad_vecScale,
      hermQuad_geodesicLift (isNull_inftyLift hn) (isNull_originLift hn)
        (hermForm_inftyLift_originLift hn) d] at hq
    linarith
  have hmu_ms : mu * star mu = 1 := by rw [q_ms, hmu_norm, Quaternion.coe_one]
  have hmu_eq_lam : mu = lam := by
    have hf := congrArg₂ hermForm h0_eq hd_eq
    rw [hermForm_geodesicLift hu'.isNull_of_boundary hv'.isNull_of_boundary hnorm' 0 d,
      hermForm_vecScale_left, hermForm_vecScale_right,
      hermForm_geodesicLift (isNull_inftyLift hn) (isNull_originLift hn)
        (hermForm_inftyLift_originLift hn) 0 d] at hf
    set c : ℝ := 2 * Real.cosh ((0 - d) / 2)
    have hc_ne : (-(c : ℍ[ℝ])) ≠ 0 :=
      neg_ne_zero.mpr (q_coe_ne_zero (mul_pos zero_lt_two (Real.cosh_pos _)).ne')
    have hf' : (-(c : ℍ[ℝ])) * 1 = (-(c : ℍ[ℝ])) * (star mu * lam) := by
      rw [mul_one]; exact hf.trans (by
        rw [mul_neg, neg_mul, ← Quaternion.coe_commutes c (star mu), mul_assoc, neg_mul])
    have hsm : star mu * lam = 1 := (mul_right_inj' hc_ne).mp hf'.symm
    calc mu = mu * (star mu * lam) := by rw [hsm, mul_one]
      _ = lam := by rw [← mul_assoc, hmu_ms, one_mul]
  rw [hmu_eq_lam] at hd_eq
  have hdiff_ne : ((Real.exp (d / 2) - Real.exp (-d / 2) : ℝ) : ℍ[ℝ]) ≠ 0 := by
    apply q_coe_ne_zero; apply sub_ne_zero.mpr; apply ne_of_gt
    exact Real.exp_lt_exp.mpr (by linarith)
  have hu'_eq : u' = vecScale (inftyLift n) lam := funext fun i ↦ by
    rw [vecScale_apply]
    have eq0 := congrFun h0_eq i
    simp only [g₀, geodesicLift_apply, zero_div, neg_zero, Real.exp_zero, Quaternion.coe_one,
      mul_one, vecScale_apply, add_mul] at eq0
    have eqd := congrFun hd_eq i
    simp only [gd, geodesicLift_apply, vecScale_apply, add_mul] at eqd
    rw [mul_assoc (inftyLift n i), Quaternion.coe_commutes (Real.exp (d / 2)) lam,
      ← mul_assoc (inftyLift n i), mul_assoc (originLift n i),
      Quaternion.coe_commutes (Real.exp (-d / 2)) lam, ← mul_assoc (originLift n i)] at eqd
    set a : ℍ[ℝ] := u' i - inftyLift n i * lam
    set b : ℍ[ℝ] := v' i - originLift n i * lam
    have hab : b = -a := by
      have h1 : a + b = 0 := by dsimp only [a, b]; rw [sub_add_sub_comm, eq0, sub_self]
      exact eq_neg_of_add_eq_zero_right h1
    have hcomb : a * ((Real.exp (d / 2) - Real.exp (-d / 2) : ℝ) : ℍ[ℝ]) = 0 := by
      rw [Quaternion.coe_sub, mul_sub, sub_eq_add_neg, ← neg_mul, ← hab]
      dsimp only [a, b]; rw [sub_mul, sub_mul, sub_add_sub_comm, eqd, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hdiff_ne)
  have hv'_eq : v' = vecScale (originLift n) lam := funext fun i ↦ by
    rw [vecScale_apply]
    have eq0 := congrFun h0_eq i
    simp only [g₀, geodesicLift_apply, zero_div, neg_zero, Real.exp_zero, Quaternion.coe_one,
      mul_one, vecScale_apply, add_mul, hu'_eq] at eq0
    exact add_left_cancel eq0
  exact Prod.ext
    (coeBoundary_injective n (hu'.eq_point (hu'_eq ▸ (isLift_inf hn).vecScale hlam)))
    (coeBoundary_injective n (hv'.eq_point (hv'_eq ▸ (isLift_o hn).vecScale hlam)))

/-- For any two distinct interior points $z, w \in \mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$), there
exists a unique ordered pair $(u, v)$ of distinct boundary points such that for normalized lifts
$\langle \mathbf{u}, \mathbf{v} \rangle = -1$ and some $t_0 \in \mathbb{R}$,
$z = \gamma_{uv}(t_0)$ and $w = \gamma_{uv}(t_0 + \rho(z, w))$. -/
theorem existsUnique_geodesic_endpoints_of_ne {n : ℕ} (hn : 1 ≤ n) {z w : Space n}
    (hzw : z ≠ w) :
    ∃! p : Boundary n × Boundary n, p.1 ≠ p.2 ∧
      ∃ (uVec vVec : Fin (n + 1) → ℍ[ℝ])
        (hu : IsLift (coeBoundary p.1) uVec) (hv : IsLift (coeBoundary p.2) vVec)
        (hnorm : hermForm uVec vVec = -1) (t₀ : ℝ),
        z = geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t₀ ∧
          w = geodesicOfLifts uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm
            (t₀ + bergmanDist hn z w) := by
  set d := bergmanDist hn z w
  have hd : 0 < d := lt_of_le_of_ne (bergmanDist_nonneg hn z w)
    (fun h ↦ hzw ((bergmanDist_eq_zero_iff hn).mp h.symm))
  obtain ⟨g, hgz, hgw⟩ := exists_sp_smul_eq_pair_space hn z w
  refine ⟨(g⁻¹ • inftyPoint hn, g⁻¹ • originPoint hn), ⟨?_, ?_⟩, ?_⟩
  · exact fun h ↦ inftyPoint_ne_originPoint hn (MulAction.injective g⁻¹ h)
  · refine ⟨(g⁻¹).val *ᵥ inftyLift n, (g⁻¹).val *ᵥ originLift n,
      isLift_smul_boundary (isLift_inf hn) g⁻¹, isLift_smul_boundary (isLift_o hn) g⁻¹,
      by rw [hermForm_mulVec, hermForm_inftyLift_originLift hn], 0, ?_, ?_⟩
    · rw [← smul_geodesicOfLifts g⁻¹ (inftyLift n) (originLift n) (isNull_inftyLift hn)
        (isNull_originLift hn) (hermForm_inftyLift_originLift hn) 0,
        geodesicOfLifts_infty_origin hn 0, vg_zero hn, ← hgz, inv_smul_smul]
    · rw [zero_add, ← smul_geodesicOfLifts g⁻¹ (inftyLift n) (originLift n) (isNull_inftyLift hn)
        (isNull_originLift hn) (hermForm_inftyLift_originLift hn) d,
        geodesicOfLifts_infty_origin hn d, ← hgw, inv_smul_smul]
  · rintro ⟨u, v⟩ ⟨_, uVec, vVec, hu, hv, hnorm, t₀, hz_eq, hw_eq⟩
    have hz' : basePoint hn =
        geodesicOfLifts (g.val *ᵥ uVec) (g.val *ᵥ vVec) (hu.isNull_of_boundary.mulVec g)
          (hv.isNull_of_boundary.mulVec g) (by rw [hermForm_mulVec, hnorm]) t₀ := by
      rw [← smul_geodesicOfLifts g uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t₀,
        ← hz_eq, hgz]
    have hw' : verticalGeodesic hn d =
        geodesicOfLifts (g.val *ᵥ uVec) (g.val *ᵥ vVec) (hu.isNull_of_boundary.mulVec g)
          (hv.isNull_of_boundary.mulVec g) (by rw [hermForm_mulVec, hnorm]) (t₀ + d) := by
      rw [← smul_geodesicOfLifts g uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm
        (t₀ + d), ← hw_eq, hgw]
    have hpair := base_vertical_endpoints_unique hn hd (isLift_smul_boundary hu g)
      (isLift_smul_boundary hv g) (by rw [hermForm_mulVec, hnorm]) hz' hw'
    have hu_eq : g • u = inftyPoint hn := congrArg Prod.fst hpair
    have hv_eq : g • v = originPoint hn := congrArg Prod.snd hpair
    exact Prod.ext (by rw [← hu_eq, inv_smul_smul]) (by rw [← hv_eq, inv_smul_smul])

/-- The unique ordered pair $(u, v)$ of ideal boundary endpoints of the directed geodesic from $z$
to $w$ ($z \ne w$, $n \ge 1$), oriented so that $\gamma_{uv}(t_0) = z$ and
$\gamma_{uv}(t_0 + \rho(z, w)) = w$ (hence $\gamma_{uv}(t) \to u$ as $t \to +\infty$ and
$\gamma_{uv}(t) \to v$ as $t \to -\infty$). -/
noncomputable def geodesicEndpoints {n : ℕ} (hn : 1 ≤ n) {z w : Space n} (hzw : z ≠ w) :
    Boundary n × Boundary n :=
  (existsUnique_geodesic_endpoints_of_ne hn hzw).choose

theorem geodesicEndpoints_def {n : ℕ} (hn : 1 ≤ n) {z w : Space n} (hzw : z ≠ w) :
    geodesicEndpoints hn hzw = (existsUnique_geodesic_endpoints_of_ne hn hzw).choose := (rfl)

/-- The two ideal endpoints of the geodesic through $z \ne w$ are distinct. -/
theorem geodesicEndpoints_fst_ne_snd {n : ℕ} (hn : 1 ≤ n) {z w : Space n} (hzw : z ≠ w) :
    (geodesicEndpoints hn hzw).1 ≠ (geodesicEndpoints hn hzw).2 :=
  (existsUnique_geodesic_endpoints_of_ne hn hzw).choose_spec.1.1

/-- The first interior point $z$ lies on the geodesic between `geodesicEndpoints hn hzw`. -/
@[simp] theorem left_mem_geodesicRange_geodesicEndpoints {n : ℕ} (hn : 1 ≤ n) {z w : Space n}
    (hzw : z ≠ w) :
    z ∈ geodesicRange hn (geodesicEndpoints hn hzw).1 (geodesicEndpoints hn hzw).2
      (geodesicEndpoints_fst_ne_snd hn hzw) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm, t₀, hz_eq, _⟩ :=
    (existsUnique_geodesic_endpoints_of_ne hn hzw).choose_spec.1.2
  exact (mem_geodesicRange_iff hn _ hu hv hnorm).mpr ⟨t₀, hz_eq⟩

/-- The second interior point $w$ lies on the geodesic between `geodesicEndpoints hn hzw`. -/
@[simp] theorem right_mem_geodesicRange_geodesicEndpoints {n : ℕ} (hn : 1 ≤ n) {z w : Space n}
    (hzw : z ≠ w) :
    w ∈ geodesicRange hn (geodesicEndpoints hn hzw).1 (geodesicEndpoints hn hzw).2
      (geodesicEndpoints_fst_ne_snd hn hzw) := by
  obtain ⟨uVec, vVec, hu, hv, hnorm, t₀, _, hw_eq⟩ :=
    (existsUnique_geodesic_endpoints_of_ne hn hzw).choose_spec.1.2
  exact (mem_geodesicRange_iff hn _ hu hv hnorm).mpr ⟨t₀ + bergmanDist hn z w, hw_eq⟩

/-- The $\mathbb{H}$-line spanned by `geodesicEndpoints hn hzw` coincides with $L_{zw}$. -/
theorem quatLine_geodesicEndpoints {n : ℕ} (hn : 1 ≤ n) {z w : Space n} (hzw : z ≠ w) :
    quatLine (coeBoundary (geodesicEndpoints hn hzw).1)
      (coeBoundary (geodesicEndpoints hn hzw).2) =
      quatLine (coeInterior z) (coeInterior w) := by
  have hz := mem_quatLineInterior_iff.mp (geodesicRange_subset_quatLineInterior hn _ _
    (geodesicEndpoints_fst_ne_snd hn hzw) (left_mem_geodesicRange_geodesicEndpoints hn hzw))
  have hw := mem_quatLineInterior_iff.mp (geodesicRange_subset_quatLineInterior hn _ _
    (geodesicEndpoints_fst_ne_snd hn hzw) (right_mem_geodesicRange_geodesicEndpoints hn hzw))
  exact (quatLine_eq_of_mem hz hw fun h ↦ hzw (coeInterior_injective n h)).symm

/-- $\mathrm{Sp}(n, 1)$-equivariance of `geodesicEndpoints`. -/
theorem smul_geodesicEndpoints {n : ℕ} (hn : 1 ≤ n) (g : Sp n) {z w : Space n} (hzw : z ≠ w) :
    (g • (geodesicEndpoints hn hzw).1, g • (geodesicEndpoints hn hzw).2) =
      geodesicEndpoints hn (fun h : g • z = g • w ↦ hzw (MulAction.injective g h)) := by
  let hgzw : g • z ≠ g • w := fun h ↦ hzw (MulAction.injective g h)
  obtain ⟨uVec, vVec, hu, hv, hnorm, t₀, hz_eq, hw_eq⟩ :=
    (existsUnique_geodesic_endpoints_of_ne hn hzw).choose_spec.1.2
  refine (existsUnique_geodesic_endpoints_of_ne hn hgzw).unique ⟨?_, ?_⟩
    (existsUnique_geodesic_endpoints_of_ne hn hgzw).choose_spec.1
  · exact fun h ↦ geodesicEndpoints_fst_ne_snd hn hzw (MulAction.injective g h)
  · refine ⟨g.val *ᵥ uVec, g.val *ᵥ vVec, isLift_smul_boundary hu g,
      isLift_smul_boundary hv g, by rw [hermForm_mulVec, hnorm], t₀, ?_, ?_⟩
    · rw [← smul_geodesicOfLifts g uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm t₀,
        ← hz_eq]
    · rw [bergmanDist_smul,
        ← smul_geodesicOfLifts g uVec vVec hu.isNull_of_boundary hv.isNull_of_boundary hnorm
          (t₀ + bergmanDist hn z w), ← hw_eq]

private lemma origin_base_other_endpoint_unique {n : ℕ} (hn : 1 ≤ n) {w : Boundary n}
    (huw : originPoint hn ≠ w)
    (hmem : basePoint hn ∈ geodesicRange hn (originPoint hn) w huw) :
    w = inftyPoint hn := by
  have hc : coeBoundary (originPoint hn) ≠ coeBoundary w := fun h ↦ huw (coeBoundary_injective n h)
  have hw₀ := isLift_stdLift hn (coeBoundary w)
  have hne_ow := hermForm_ne_zero_of_ne hn hc (isLift_o hn) hw₀
  have hne_wo := hermForm_ne_zero_of_ne hn hc.symm hw₀ (isLift_o hn)
  let wVec := vecScale (stdLift hn (coeBoundary w))
    (-(hermForm (stdLift hn (coeBoundary w)) (originLift n))⁻¹)
  have hw : IsLift (coeBoundary w) wVec :=
    hw₀.vecScale (neg_ne_zero.mpr (inv_ne_zero hne_wo))
  have hnorm : hermForm (originLift n) wVec = -1 := by
    dsimp only [wVec]
    rw [hermForm_vecScale_right, star_neg, star_inv₀, ← hermForm_conj_symm, neg_mul,
      inv_mul_cancel₀ hne_ow]
  have hw0 : wVec 0 = -1 := by
    have hf := hnorm
    rw [hermForm_eq hn, originLift_last, mul_one,
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [originLift_of_ne_last (mem_midFinset_iff.mp hi).2, mul_zero]),
      add_zero, originLift_of_ne_last (fzl hn), mul_zero, add_zero] at hf
    simpa using congrArg star hf
  obtain ⟨t, ht⟩ := (mem_geodesicRange_iff hn huw (isLift_o hn) hw hnorm).mp hmem
  have hgl_lift : IsLift (coeInterior (basePoint hn)) (geodesicLift (originLift n) wVec t) := by
    rw [ht]; exact isLift_geodesicOfLifts (originLift n) wVec _ _ hnorm t
  obtain ⟨b, _, hb_eq⟩ := (isLift_b hn).eq_vecScale hgl_lift
  have hb_val : b = (Real.exp (-t / 2) : ℍ[ℝ]) := by
    have h0 := congrFun hb_eq 0
    simp only [geodesicLift_apply, originLift_of_ne_last (fzl hn), zero_mul, zero_add, hw0,
      neg_one_mul, vecScale_apply, baseLift_def, Pi.add_apply, inftyLift_zero, add_zero] at h0
    exact neg_inj.mp h0.symm
  have hexp_eq : Real.exp (-t / 2) = 1 := by
    have hq := congrArg hermQuad hb_eq
    rw [hermQuad_geodesicLift (isNull_originLift hn) hw.isNull_of_boundary hnorm t,
      hermQuad_vecScale, hermQuad_baseLift hn, hb_val, Quaternion.norm_coe, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hq
    nlinarith [Real.exp_pos (-t / 2)]
  have ht0 : t = 0 := by
    have hlog := congrArg Real.log hexp_eq
    rw [Real.log_exp, Real.log_one] at hlog; linarith
  have hwVec_eq : wVec = inftyLift n := funext fun i ↦ by
    have hi := congrFun hb_eq i
    rw [hb_val, hexp_eq, Quaternion.coe_one, ht0] at hi
    simp only [geodesicLift_apply, zero_div, neg_zero, Real.exp_zero, Quaternion.coe_one, mul_one,
      vecScale_one, baseLift_def, Pi.add_apply] at hi
    exact add_left_cancel (hi.trans (add_comm _ _))
  exact coeBoundary_injective n (hw.eq_point (hwVec_eq ▸ isLift_inf hn))

/-- Given any boundary point $u \in \partial\mathbf{H}_{\mathbb{H}}^n$ and interior point
$v \in \mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$), there exists a unique boundary point
$w \in \partial\mathbf{H}_{\mathbb{H}}^n$ distinct from $u$ with $v \in \gamma_{uw}(\mathbb{R})$. -/
theorem existsUnique_other_geodesic_endpoint {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (v : Space n) :
    ∃! w : Boundary n, ∃ huw : u ≠ w, v ∈ geodesicRange hn u w huw := by
  obtain ⟨g, hgu, hgv⟩ := exists_sp_smul_eq_boundary_space hn u v
  refine ⟨g⁻¹ • inftyPoint hn, ⟨fun h ↦ (inftyPoint_ne_originPoint hn).symm
    (by rw [← hgu, h, smul_inv_smul]), ?_⟩, fun w ⟨huw, hmem⟩ ↦ ?_⟩
  · have hmem0 : basePoint hn ∈ geodesicRange hn (originPoint hn) (inftyPoint hn)
        (inftyPoint_ne_originPoint hn).symm := by
      rw [geodesicRange_origin_infty hn]; exact ⟨0, vg_zero hn⟩
    have himg : g⁻¹ • basePoint hn ∈ (g⁻¹ • ·) ''
        geodesicRange hn (originPoint hn) (inftyPoint hn) (inftyPoint_ne_originPoint hn).symm :=
      ⟨basePoint hn, hmem0, rfl⟩
    rw [smul_geodesicRange hn g⁻¹] at himg
    have hu_eq : g⁻¹ • originPoint hn = u := by rw [← hgu, inv_smul_smul]
    have hv_eq : g⁻¹ • basePoint hn = v := by rw [← hgv, inv_smul_smul]
    simpa only [hu_eq, hv_eq] using himg
  · have himg : g • v ∈ (g • ·) '' geodesicRange hn u w huw := ⟨v, hmem, rfl⟩
    rw [smul_geodesicRange hn g] at himg
    have hgw : originPoint hn ≠ g • w := by
      rw [← hgu]; exact fun h ↦ huw (MulAction.injective g h)
    have hmem' : basePoint hn ∈ geodesicRange hn (originPoint hn) (g • w) hgw := by
      simpa only [hgu, hgv] using himg
    have heq := origin_base_other_endpoint_unique hn hgw hmem'
    rw [← heq, inv_smul_smul]

/-- The unique boundary point opposite to $u \in \partial\mathbf{H}_{\mathbb{H}}^n$ along the
geodesic through $v \in \mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
noncomputable def geodesicEndpoint {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (v : Space n) :
    Boundary n :=
  (existsUnique_other_geodesic_endpoint hn u v).choose

theorem geodesicEndpoint_def {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (v : Space n) :
    geodesicEndpoint hn u v = (existsUnique_other_geodesic_endpoint hn u v).choose := (rfl)

/-- `geodesicEndpoint hn u v` is distinct from `u`. -/
theorem ne_geodesicEndpoint {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (v : Space n) :
    u ≠ geodesicEndpoint hn u v :=
  (existsUnique_other_geodesic_endpoint hn u v).choose_spec.1.choose

/-- The interior point $v$ lies on the geodesic connecting $u$ and `geodesicEndpoint hn u v`. -/
@[simp] theorem mem_geodesicRange_geodesicEndpoint {n : ℕ} (hn : 1 ≤ n) (u : Boundary n)
    (v : Space n) :
    v ∈ geodesicRange hn u (geodesicEndpoint hn u v) (ne_geodesicEndpoint hn u v) :=
  (existsUnique_other_geodesic_endpoint hn u v).choose_spec.1.choose_spec

/-- The $\mathbb{H}$-line spanned by $u$ and `geodesicEndpoint hn u v` coincides with $L_{uv}$. -/
theorem quatLine_geodesicEndpoint {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (v : Space n) :
    quatLine (coeBoundary u) (coeBoundary (geodesicEndpoint hn u v)) =
      quatLine (coeBoundary u) (coeInterior v) := by
  have hv := mem_quatLineInterior_iff.mp (geodesicRange_subset_quatLineInterior hn u
    (geodesicEndpoint hn u v) (ne_geodesicEndpoint hn u v)
    (mem_geodesicRange_geodesicEndpoint hn u v))
  exact (quatLine_eq_of_mem (left_mem_quatLine _ _) hv (coeInterior_ne_coeBoundary v u).symm).symm

/-- $\mathrm{Sp}(n, 1)$-equivariance of `geodesicEndpoint`. -/
@[simp] theorem smul_geodesicEndpoint {n : ℕ} (hn : 1 ≤ n) (g : Sp n) (u : Boundary n)
    (v : Space n) :
    g • geodesicEndpoint hn u v = geodesicEndpoint hn (g • u) (g • v) := by
  refine (existsUnique_other_geodesic_endpoint hn (g • u) (g • v)).unique ⟨?_, ?_⟩
    (existsUnique_other_geodesic_endpoint hn (g • u) (g • v)).choose_spec.1
  · exact fun h ↦ ne_geodesicEndpoint hn u v (MulAction.injective g h)
  · rw [← smul_geodesicRange hn g (ne_geodesicEndpoint hn u v)]
    exact ⟨v, mem_geodesicRange_geodesicEndpoint hn u v, rfl⟩

end GeodesicEndpoints

section RealCircles

/-- The $\mathbb{R}$-linear equivalence of $\mathbb{H}^{n+1}$ given by left matrix multiplication
by $g \in \mathrm{Sp}(n, 1)$. -/
def Sp.mulVecLinearEquiv {n : ℕ} (g : Sp n) :
    (Fin (n + 1) → ℍ[ℝ]) ≃ₗ[ℝ] (Fin (n + 1) → ℍ[ℝ]) where
  toFun z := g.val *ᵥ z
  map_add' := Matrix.mulVec_add g.val
  map_smul' := Matrix.mulVec_smul g.val
  invFun z := (g⁻¹).val *ᵥ z
  left_inv z := by
    dsimp only; rw [Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val, Matrix.one_mulVec]
  right_inv z := by
    dsimp only; rw [Matrix.mulVec_mulVec, Sp.val_inv, Sp.val_mul_inv_val, Matrix.one_mulVec]

@[simp, grind =] theorem Sp.mulVecLinearEquiv_apply {n : ℕ} (g : Sp n)
    (z : Fin (n + 1) → ℍ[ℝ]) : g.mulVecLinearEquiv z = g.val *ᵥ z := (rfl)

@[simp] theorem Sp.mulVecLinearEquiv_symm {n : ℕ} (g : Sp n) :
    g.mulVecLinearEquiv.symm = (g⁻¹).mulVecLinearEquiv := LinearEquiv.ext fun _ ↦ rfl

/-- The canonical $3$-dimensional real subspace
$W_0 = \mathrm{span}_{\mathbb{R}}\{e_0, e_1, e_n\} \le \mathbb{H}^{n,1}$ ($n \ge 2$). -/
noncomputable def canonicalRealSubspace {n : ℕ} (hn : 2 ≤ n) :
    Submodule ℝ (Fin (n + 1) → ℍ[ℝ]) :=
  Submodule.span ℝ
    {Pi.single 0 1, Pi.single (midIdx ⟨0, by omega⟩) 1, Pi.single (Fin.last n) 1}

theorem canonicalRealSubspace_def {n : ℕ} (hn : 2 ≤ n) :
    canonicalRealSubspace hn = Submodule.span ℝ
      {Pi.single 0 1, Pi.single (midIdx ⟨0, by omega⟩) 1, Pi.single (Fin.last n) 1} := (rfl)

private lemma mem_canonicalRealSubspace_iff {n : ℕ} (hn : 2 ≤ n)
    {z : Fin (n + 1) → ℍ[ℝ]} :
    z ∈ canonicalRealSubspace hn ↔
      ∃ a b c : ℝ, z = a • (Pi.single 0 1 : Fin (n + 1) → ℍ[ℝ]) +
        b • (Pi.single (midIdx (n := n) ⟨0, by omega⟩) 1 : Fin (n + 1) → ℍ[ℝ]) +
        c • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℍ[ℝ]) := by
  let e₀ : Fin (n + 1) → ℍ[ℝ] := Pi.single 0 1
  let e₁ : Fin (n + 1) → ℍ[ℝ] := Pi.single (midIdx ⟨0, by omega⟩) 1
  let el : Fin (n + 1) → ℍ[ℝ] := Pi.single (Fin.last n) 1
  rw [canonicalRealSubspace_def]
  change z ∈ Submodule.span ℝ {e₀, e₁, el} ↔ ∃ a b c : ℝ, z = a • e₀ + b • e₁ + c • el
  refine ⟨fun hz ↦ ?_, ?_⟩
  · refine Submodule.span_induction ?_ ⟨0, 0, 0, by simp⟩
      (fun x y _ _ ⟨a₁, b₁, c₁, hx⟩ ⟨a₂, b₂, c₂, hy⟩ ↦
        ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, by rw [hx, hy]; module⟩)
      (fun r x _ ⟨a, b, c, hx⟩ ↦ ⟨r * a, r * b, r * c, by rw [hx]; module⟩) hz
    rintro w (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  · rintro ⟨a, b, c, rfl⟩
    exact add_mem (add_mem (Submodule.smul_mem _ a (Submodule.subset_span (Or.inl rfl)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Or.inr (Or.inl rfl)))))
      (Submodule.smul_mem _ c (Submodule.subset_span (Or.inr (Or.inr rfl))))

/-- The canonical $\mathbb{R}$-circle $C_0 = \mathbb{P}(W_0 \cap V_0) \subseteq
\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 2$). -/
def canonicalRCircle {n : ℕ} (hn : 2 ≤ n) : Set (Boundary n) :=
  {p : Boundary n | ∃ z ∈ canonicalRealSubspace hn, IsLift (coeBoundary p) z}

theorem canonicalRCircle_def {n : ℕ} (hn : 2 ≤ n) :
    canonicalRCircle hn =
      {p : Boundary n | ∃ z ∈ canonicalRealSubspace hn, IsLift (coeBoundary p) z} := (rfl)

/-- Siegel parametrization of the canonical $\mathbb{R}$-circle $C_0$ ($n \ge 2$):
$C_0 = \{(-\frac{1}{2}x^2, x, 0, \dots, 0, 1)^T \mid x \in \mathbb{R}\} \cup \{\infty\}$. -/
theorem mem_canonicalRCircle_iff {n : ℕ} (hn : 2 ≤ n) {p : Boundary n} :
    p ∈ canonicalRCircle hn ↔
      p = inftyPoint (by omega) ∨
        ∃ x : ℝ, stdLift (by omega) (coeBoundary p) =
          Pi.single 0 ((-(x ^ 2 / 2) : ℝ) : ℍ[ℝ]) +
            Pi.single (midIdx ⟨0, by omega⟩) (x : ℍ[ℝ]) + originLift n := by
  have hn1 : 1 ≤ n := by omega
  let idx0 : Fin (n - 1) := ⟨0, by omega⟩
  let m₀ : Fin (n + 1) := midIdx idx0
  have hm0_ne0 : (0 : Fin (n + 1)) ≠ m₀ := (midIdx_ne_zero idx0).symm
  have hm0_nel : Fin.last n ≠ m₀ := (midIdx_ne_last idx0).symm
  rw [canonicalRCircle_def, Set.mem_ofPred]
  constructor
  · rintro ⟨z, hzW, hzLift⟩
    obtain ⟨a, b, c, rfl⟩ := (mem_canonicalRealSubspace_iff hn).mp hzW
    set zVec : Fin (n + 1) → ℍ[ℝ] :=
      a • (Pi.single 0 1 : Fin (n + 1) → ℍ[ℝ]) +
        b • (Pi.single m₀ 1 : Fin (n + 1) → ℍ[ℝ]) +
        c • (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℍ[ℝ])
    by_cases hc : c = 0
    · left
      have hlast : zVec (Fin.last n) = 0 := by
        simp [zVec, hc, flz hn1, hm0_nel]
      exact coeBoundary_injective n (hzLift.eq_point
        ((isLift_iff_last_eq_zero hn1 hzLift.isNonPos).mpr hlast))
    · right
      let x : ℝ := b * c⁻¹
      let y : ℝ := a * c⁻¹
      have hci : ((c⁻¹ : ℝ) : ℍ[ℝ]) ≠ 0 := q_coe_ne_zero (inv_ne_zero hc)
      let z' := vecScale zVec ((c⁻¹ : ℝ) : ℍ[ℝ])
      have hz'Lift : IsLift (coeBoundary p) z' := hzLift.vecScale hci
      have hz'_eq : z' = Pi.single 0 (y : ℍ[ℝ]) + Pi.single m₀ (x : ℍ[ℝ]) + originLift n :=
        funext fun i ↦ by
          by_cases hi0 : i = 0
          · subst hi0
            simp only [z', zVec, y, vecScale_apply, Pi.add_apply, Pi.smul_apply,
              Pi.single_eq_same, Pi.single_eq_of_ne hm0_ne0, Pi.single_eq_of_ne (fzl hn1),
              originLift_of_ne_last (fzl hn1), smul_zero, add_zero,
              ← Quaternion.coe_mul_eq_smul, mul_one, ← Quaternion.coe_mul]
          · by_cases him : i = m₀
            · subst him
              simp only [z', zVec, x, m₀, vecScale_apply, Pi.add_apply, Pi.smul_apply,
                Pi.single_eq_same, Pi.single_eq_of_ne (midIdx_ne_zero idx0),
                Pi.single_eq_of_ne (midIdx_ne_last idx0),
                originLift_of_ne_last (midIdx_ne_last idx0), smul_zero, zero_add, add_zero,
                ← Quaternion.coe_mul_eq_smul, mul_one, ← Quaternion.coe_mul]
            · by_cases hil : i = Fin.last n
              · subst hil
                simp only [z', zVec, vecScale_apply, Pi.add_apply, Pi.smul_apply,
                  Pi.single_eq_same, Pi.single_eq_of_ne (flz hn1), Pi.single_eq_of_ne hm0_nel,
                  originLift_last, smul_zero, zero_add, ← Quaternion.coe_mul_eq_smul, mul_one,
                  ← Quaternion.coe_mul, mul_inv_cancel₀ hc, Quaternion.coe_one]
              · simp [z', zVec, vecScale_apply, hi0, him, hil]
      have hz'_last : z' (Fin.last n) = 1 := by
        rw [hz'_eq]; simp [flz hn1, hm0_nel]
      have hstd : stdLift hn1 (coeBoundary p) = z' :=
        (eq_stdLift_of_isLift_of_last_eq_one hn1 hz'Lift hz'_last).symm
      have hq : hermQuad z' = 0 := hz'Lift.isNull_of_boundary.hermQuad_eq_zero
      rw [hermQuad_eq_fin hn1, hz'_last, mul_one, Quaternion.re_star] at hq
      have hz'0 : (z' 0).re = y := by
        rw [hz'_eq]; simp [fzl hn1, hm0_ne0]
      have hz'mid : ∑ k : Fin (n - 1), ‖z' (midIdx k)‖ ^ 2 = x ^ 2 := by
        rw [Finset.sum_eq_single idx0]
        · rw [hz'_eq]
          simp [m₀, midIdx_ne_zero, originLift_of_ne_last (midIdx_ne_last _),
            Quaternion.norm_coe, Real.norm_eq_abs, sq_abs]
        · intro k _ hk
          have hkm : midIdx k ≠ m₀ := fun h ↦ hk (midIdx_injective n h)
          rw [hz'_eq]
          simp [midIdx_ne_zero, hkm, originLift_of_ne_last (midIdx_ne_last k)]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hz'0, hz'mid] at hq
      have hy : y = -(x ^ 2 / 2) := by linarith
      exact ⟨x, by rw [hstd, hz'_eq, hy]⟩
  · rintro (rfl | ⟨x, hstd⟩)
    · refine ⟨inftyLift n, (mem_canonicalRealSubspace_iff hn).mpr ⟨-1, 0, 0, ?_⟩, isLift_inf hn1⟩
      funext i; by_cases hi : i = 0 <;> simp [hi]
    · refine ⟨stdLift hn1 (coeBoundary p), (mem_canonicalRealSubspace_iff hn).mpr
        ⟨-(x ^ 2 / 2), x, 1, ?_⟩, isLift_stdLift hn1 (coeBoundary p)⟩
      rw [hstd]; funext i
      by_cases hi0 : i = 0
      · subst hi0
        simp [Pi.single_eq_of_ne (midIdx_ne_zero (n := n) ⟨0, by omega⟩).symm, fzl hn1,
          ← Quaternion.coe_mul_eq_smul]
      · simp [hi0, originLift_def, Pi.single_apply, ← Quaternion.coe_mul_eq_smul]

/-- Predicate asserting that an $\mathbb{R}$-subspace $W \le \mathbb{H}^{n,1}$ is $3$-dimensional,
totally real for `hermForm`, and has signature $(2, 1)$ (admitting an $\mathbb{R}$-basis
$(b_0, b_1, b_2)$ with Gram matrix $\mathrm{diag}(1, 1, -1)$). -/
def IsTotallyReal21Subspace {n : ℕ} (W : Submodule ℝ (Fin (n + 1) → ℍ[ℝ])) : Prop :=
  (∀ x ∈ W, ∀ y ∈ W, hermForm x y = (((hermForm x y).re : ℝ) : ℍ[ℝ])) ∧
    ∃ b : Module.Basis (Fin 3) ℝ W,
      hermQuad (b 0 : Fin (n + 1) → ℍ[ℝ]) = 1 ∧ hermQuad (b 1 : Fin (n + 1) → ℍ[ℝ]) = 1 ∧
        hermQuad (b 2 : Fin (n + 1) → ℍ[ℝ]) = -1 ∧
        hermForm (b 0 : Fin (n + 1) → ℍ[ℝ]) (b 1) = 0 ∧
        hermForm (b 0 : Fin (n + 1) → ℍ[ℝ]) (b 2) = 0 ∧
        hermForm (b 1 : Fin (n + 1) → ℍ[ℝ]) (b 2) = 0

theorem isTotallyReal21Subspace_def {n : ℕ} (W : Submodule ℝ (Fin (n + 1) → ℍ[ℝ])) :
    IsTotallyReal21Subspace W ↔
      (∀ x ∈ W, ∀ y ∈ W, hermForm x y = (((hermForm x y).re : ℝ) : ℍ[ℝ])) ∧
        ∃ b : Module.Basis (Fin 3) ℝ W,
          hermQuad (b 0 : Fin (n + 1) → ℍ[ℝ]) = 1 ∧ hermQuad (b 1 : Fin (n + 1) → ℍ[ℝ]) = 1 ∧
            hermQuad (b 2 : Fin (n + 1) → ℍ[ℝ]) = -1 ∧
            hermForm (b 0 : Fin (n + 1) → ℍ[ℝ]) (b 1) = 0 ∧
            hermForm (b 0 : Fin (n + 1) → ℍ[ℝ]) (b 2) = 0 ∧
            hermForm (b 1 : Fin (n + 1) → ℍ[ℝ]) (b 2) = 0 :=
  Iff.rfl

/-- The canonical real subspace $W_0$ ($n \ge 2$) is a totally real subspace of signature $(2, 1)$.
-/
theorem isTotallyReal21Subspace_canonicalRealSubspace {n : ℕ} (hn : 2 ≤ n) :
    IsTotallyReal21Subspace (canonicalRealSubspace hn) := by
  have hn1 : 1 ≤ n := by omega
  let m₀ : Fin (n + 1) := midIdx ⟨0, by omega⟩
  let e₀ : Fin (n + 1) → ℍ[ℝ] := Pi.single 0 1
  let e₁ : Fin (n + 1) → ℍ[ℝ] := Pi.single m₀ 1
  let el : Fin (n + 1) → ℍ[ℝ] := Pi.single (Fin.last n) 1
  refine ⟨fun x hx y hy ↦ ?_, ?_⟩
  · obtain ⟨a₁, b₁, c₁, rfl⟩ := (mem_canonicalRealSubspace_iff hn).mp hx
    obtain ⟨a₂, b₂, c₂, rfl⟩ := (mem_canonicalRealSubspace_iff hn).mp hy
    have hreal_vec : ∀ (a b c : ℝ) (i : Fin (n + 1)),
        (a • e₀ + b • e₁ + c • el) i =
          (((a • e₀ + b • e₁ + c • el) i).re : ℍ[ℝ]) := fun a b c i ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, e₀, e₁, el, Pi.single_apply]
      split_ifs <;> simp [← Quaternion.coe_mul_eq_smul]
    set vx := a₁ • e₀ + b₁ • e₁ + c₁ • el
    set vy := a₂ • e₀ + b₂ • e₁ + c₂ • el
    have hfx : vx = fun i ↦ ((vx i).re : ℍ[ℝ]) := funext (hreal_vec a₁ b₁ c₁)
    have hfy : vy = fun i ↦ ((vy i).re : ℍ[ℝ]) := funext (hreal_vec a₂ b₂ c₂)
    have hform : hermForm vx vy =
        (((vy 0).re * (vx (Fin.last n)).re +
          (∑ i ∈ midFinset n, (vy i).re * (vx i).re) +
          (vy (Fin.last n)).re * (vx 0).re : ℝ) : ℍ[ℝ]) := by
      conv_lhs => rw [hfx, hfy]
      rw [hermForm_eq hn1, Quaternion.coe_add, Quaternion.coe_add,
        show ((∑ i ∈ midFinset n, (vy i).re * (vx i).re : ℝ) : ℍ[ℝ]) =
          ∑ i ∈ midFinset n, (((vy i).re * (vx i).re : ℝ) : ℍ[ℝ]) from
          map_sum (algebraMap ℝ ℍ[ℝ]) _ _]
      simp
    rw [hform, Quaternion.re_coe]
  · let s : ℝ := (Real.sqrt 2)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    have hs_sq : s ^ 2 = 2⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]
    let v₀ : Fin (n + 1) → ℍ[ℝ] := s • (originLift n - inftyLift n)
    let v₁ : Fin (n + 1) → ℍ[ℝ] := e₁
    let v₂ : Fin (n + 1) → ℍ[ℝ] := s • (originLift n + inftyLift n)
    have hinf_eq : inftyLift n = (-1 : ℝ) • e₀ :=
      funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi, e₀]
    have hv₀_eq : v₀ = s • e₀ + s • el := by
      dsimp only [v₀]; rw [originLift_def, hinf_eq, neg_one_smul, sub_neg_eq_add, smul_add]
      exact add_comm _ _
    have hv₂_eq : v₂ = (-s) • e₀ + s • el := by
      dsimp only [v₂]; rw [originLift_def, hinf_eq, neg_one_smul, smul_add, smul_neg, ← neg_smul]
      exact add_comm _ _
    have hv₀_mem : v₀ ∈ canonicalRealSubspace hn :=
      (mem_canonicalRealSubspace_iff hn).mpr ⟨s, 0, s, by simp [hv₀_eq, e₀, el]⟩
    have hv₁_mem : v₁ ∈ canonicalRealSubspace hn :=
      (mem_canonicalRealSubspace_iff hn).mpr ⟨0, 1, 0, by simp [v₁, e₁, m₀]⟩
    have hv₂_mem : v₂ ∈ canonicalRealSubspace hn :=
      (mem_canonicalRealSubspace_iff hn).mpr ⟨-s, 0, s, by simp [hv₂_eq, e₀, el]⟩
    let bFun : Fin 3 → canonicalRealSubspace hn := fun j ↦
      if j = 0 then ⟨v₀, hv₀_mem⟩ else if j = 1 then ⟨v₁, hv₁_mem⟩ else ⟨v₂, hv₂_mem⟩
    have hbFun0 : bFun 0 = ⟨v₀, hv₀_mem⟩ := rfl
    have hbFun1 : bFun 1 = ⟨v₁, hv₁_mem⟩ := rfl
    have hbFun2 : bFun 2 = ⟨v₂, hv₂_mem⟩ := rfl
    have hli : LinearIndependent ℝ bFun := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three, hbFun0, hbFun1, hbFun2] at hg
      have hval := congrArg Subtype.val hg
      simp only [Submodule.coe_add, SetLike.val_smul, Submodule.coe_zero] at hval
      have hm := congrArg (fun x ↦ (x m₀).re) hval
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, v₀, v₁, v₂, e₁, m₀,
        originLift_of_ne_last (midIdx_ne_last _), inftyLift_of_ne_zero (midIdx_ne_zero _),
        sub_zero, add_zero, smul_zero, Pi.single_eq_same, Quaternion.re_add,
        Quaternion.re_smul, Quaternion.re_zero, Quaternion.re_one, smul_eq_mul,
        mul_one] at hm
      have h0 := congrArg (fun x ↦ (x 0).re) hval
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, v₀, v₁, v₂, e₁, m₀,
        originLift_of_ne_last (fzl hn1), inftyLift_zero, sub_neg_eq_add, zero_add,
        Pi.single_eq_of_ne (midIdx_ne_zero _).symm, smul_zero, Quaternion.re_add,
        Quaternion.re_smul, Quaternion.re_one, Quaternion.re_neg, Quaternion.re_zero,
        smul_eq_mul, mul_one, mul_neg] at h0
      have hl := congrArg (fun x ↦ (x (Fin.last n)).re) hval
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, v₀, v₁, v₂, e₁, m₀,
        originLift_last, inftyLift_of_ne_zero (flz hn1), sub_zero, add_zero,
        Pi.single_eq_of_ne (midIdx_ne_last _).symm, smul_zero, Quaternion.re_add,
        Quaternion.re_smul, Quaternion.re_one, Quaternion.re_zero, smul_eq_mul,
        mul_one] at hl
      have hg1 : g 1 = 0 := by linarith
      have hg0 : g 0 = 0 := by nlinarith [hs_pos]
      have hg2 : g 2 = 0 := by nlinarith [hs_pos]
      intro j; fin_cases j <;> assumption
    have hspan : ⊤ ≤ Submodule.span ℝ (Set.range bFun) := by
      rintro ⟨z, hz⟩ _
      obtain ⟨a, b, c, rfl⟩ := (mem_canonicalRealSubspace_iff hn).mp hz
      have he0_eq : e₀ = s • v₀ - s • v₂ := (calc
        s • v₀ - s • v₂ = (s ^ 2) • e₀ + (s ^ 2) • el - (-((s ^ 2) • e₀) + (s ^ 2) • el) := by
          rw [hv₀_eq, hv₂_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_neg,
            neg_smul, ← sq]
        _ = (s ^ 2 + s ^ 2) • e₀ := by rw [add_smul]; abel
        _ = e₀ := by rw [hs_sq, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul]).symm
      have hel_eq : el = s • v₀ + s • v₂ := (calc
        s • v₀ + s • v₂ = (s ^ 2) • e₀ + (s ^ 2) • el + (-((s ^ 2) • e₀) + (s ^ 2) • el) := by
          rw [hv₀_eq, hv₂_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_neg,
            neg_smul, ← sq]
        _ = (s ^ 2 + s ^ 2) • el := by rw [add_smul]; abel
        _ = el := by rw [hs_sq, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul]).symm
      have heq : (⟨a • e₀ + b • e₁ + c • el, hz⟩ : canonicalRealSubspace hn) =
          a • (s • bFun 0 - s • bFun 2) + b • bFun 1 + c • (s • bFun 0 + s • bFun 2) := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_sub, SetLike.val_smul, hbFun0, hbFun1, hbFun2,
          v₁, ← he0_eq, ← hel_eq]
      have hb0_sp : bFun 0 ∈ Submodule.span ℝ (Set.range bFun) := Submodule.subset_span ⟨0, rfl⟩
      have hb1_sp : bFun 1 ∈ Submodule.span ℝ (Set.range bFun) := Submodule.subset_span ⟨1, rfl⟩
      have hb2_sp : bFun 2 ∈ Submodule.span ℝ (Set.range bFun) := Submodule.subset_span ⟨2, rfl⟩
      change (⟨a • e₀ + b • e₁ + c • el, hz⟩ : canonicalRealSubspace hn) ∈ _
      rw [heq]
      exact add_mem (add_mem
        (Submodule.smul_mem _ a (sub_mem (Submodule.smul_mem _ s hb0_sp)
          (Submodule.smul_mem _ s hb2_sp)))
        (Submodule.smul_mem _ b hb1_sp))
        (Submodule.smul_mem _ c (add_mem (Submodule.smul_mem _ s hb0_sp)
          (Submodule.smul_mem _ s hb2_sp)))
    let b := Module.Basis.mk hli hspan
    have hb0 : (b 0 : Fin (n + 1) → ℍ[ℝ]) = v₀ := by simp [b, bFun]
    have hb1 : (b 1 : Fin (n + 1) → ℍ[ℝ]) = v₁ := by simp [b, bFun]
    have hb2 : (b 2 : Fin (n + 1) → ℍ[ℝ]) = v₂ := by
      simp [b, bFun, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
    have hsmul_vs : ∀ (r : ℝ) (w : Fin (n + 1) → ℍ[ℝ]), r • w = vecScale w (r : ℍ[ℝ]) :=
      fun r w ↦ funext fun i ↦ by
        rw [Pi.smul_apply, vecScale_apply, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
    refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hb0]; dsimp only [v₀]
      rw [hsmul_vs, hermQuad_vecScale, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hs_sq,
        sub_eq_add_neg, hermQuad_add, (isNull_originLift hn1).hermQuad_eq_zero,
        hermQuad_neg, (isNull_inftyLift hn1).hermQuad_eq_zero,
        hermForm_neg_right, hermForm_originLift_inftyLift hn1]; norm_num
    · rw [hb1, hermQuad_eq_fin hn1]
      have hv1_0 : v₁ 0 = 0 := by simp [v₁, e₁, m₀, (midIdx_ne_zero _).symm]
      have hv1_m : ∑ k : Fin (n - 1), ‖v₁ (midIdx k)‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [v₁, e₁, m₀]
        · intro k _ hk
          have hne : midIdx k ≠ m₀ := fun h ↦ hk (midIdx_injective n h)
          rw [show v₁ (midIdx k) = 0 by simp [v₁, e₁, Pi.single_eq_of_ne hne]]
          simp
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hv1_0, hv1_m]; simp
    · rw [hb2]; dsimp only [v₂]
      rw [hsmul_vs, add_comm (originLift n), ← baseLift_def, hermQuad_vecScale,
        Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, hs_sq, hermQuad_baseLift hn1]; norm_num
    · rw [hb0, hb1, hermForm_eq_fin hn1]
      have hv1_0 : v₁ 0 = 0 := by simp [v₁, e₁, m₀, (midIdx_ne_zero _).symm]
      have hv1_l : v₁ (Fin.last n) = 0 := by simp [v₁, e₁, m₀, (midIdx_ne_last _).symm]
      have hv0_m : ∀ k : Fin (n - 1), v₀ (midIdx k) = 0 := fun k ↦ by
        simp [v₀, originLift_of_ne_last (midIdx_ne_last k), inftyLift_of_ne_zero (midIdx_ne_zero k)]
      simp [hv1_0, hv1_l, hv0_m]
    · rw [hb0, hb2]; dsimp only [v₀, v₂]
      rw [hsmul_vs, hsmul_vs, hermForm_vecScale_left, hermForm_vecScale_right, sub_eq_add_neg,
        hermForm_add_left, hermForm_add_right, hermForm_add_right, hermForm_neg_left]
      simp [(isNull_originLift hn1).hermQuad_eq_zero, (isNull_inftyLift hn1).hermQuad_eq_zero,
        hermForm_self_eq_coe, hermForm_originLift_inftyLift hn1, hermForm_inftyLift_originLift hn1]
    · rw [hb1, hb2, hermForm_eq_fin hn1]
      have hv1_0 : v₁ 0 = 0 := by simp [v₁, e₁, m₀, (midIdx_ne_zero _).symm]
      have hv1_l : v₁ (Fin.last n) = 0 := by simp [v₁, e₁, m₀, (midIdx_ne_last _).symm]
      have hv2_m : ∀ k : Fin (n - 1), v₂ (midIdx k) = 0 := fun k ↦ by
        simp [v₂, originLift_of_ne_last (midIdx_ne_last k), inftyLift_of_ne_zero (midIdx_ne_zero k)]
      simp [hv1_0, hv1_l, hv2_m]

/-- `Sp n` preserves totally real subspaces of signature $(2, 1)$. -/
theorem IsTotallyReal21Subspace.map_sp {n : ℕ} {W : Submodule ℝ (Fin (n + 1) → ℍ[ℝ])}
    (hW : IsTotallyReal21Subspace W) (g : Sp n) :
    IsTotallyReal21Subspace (W.map g.mulVecLinearEquiv.toLinearMap) := by
  obtain ⟨hreal, b, hq0, hq1, hq2, hf01, hf02, hf12⟩ := hW
  refine ⟨?_, b.map (g.mulVecLinearEquiv.submoduleMap W), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp only [LinearEquiv.coe_toLinearMap, Sp.mulVecLinearEquiv_apply, hermForm_mulVec]
    exact hreal x hx y hy
  · have hcoe : ∀ j : Fin 3,
        ((b.map (g.mulVecLinearEquiv.submoduleMap W) j :
          W.map g.mulVecLinearEquiv.toLinearMap) : Fin (n + 1) → ℍ[ℝ]) = g.val *ᵥ b j :=
      fun j ↦ rfl
    simp only [hcoe, hermQuad_mulVec, hermForm_mulVec]
    exact ⟨hq0, hq1, hq2, hf01, hf02, hf12⟩

/-- Predicate asserting that $C \subseteq \partial\mathbf{H}_{\mathbb{H}}^n$ is a real circle
($\mathbb{R}$-circle), i.e., $C = \mathbb{P}(W \cap V_0)$ for a $3$-dimensional totally real
subspace $W \le \mathbb{H}^{n,1}$ of signature $(2, 1)$. -/
def IsRCircle {n : ℕ} (C : Set (Boundary n)) : Prop :=
  ∃ W : Submodule ℝ (Fin (n + 1) → ℍ[ℝ]), IsTotallyReal21Subspace W ∧
    C = {p : Boundary n | ∃ z ∈ W, IsLift (coeBoundary p) z}

theorem isRCircle_def {n : ℕ} (C : Set (Boundary n)) :
    IsRCircle C ↔ ∃ W : Submodule ℝ (Fin (n + 1) → ℍ[ℝ]), IsTotallyReal21Subspace W ∧
      C = {p : Boundary n | ∃ z ∈ W, IsLift (coeBoundary p) z} := Iff.rfl

private lemma boundaryTrace_map_sp {n : ℕ} (g : Sp n)
    (V : Submodule ℝ (Fin (n + 1) → ℍ[ℝ])) :
    {p : Boundary n | ∃ z ∈ V.map g.mulVecLinearEquiv.toLinearMap, IsLift (coeBoundary p) z} =
      (g • ·) '' {p : Boundary n | ∃ z ∈ V, IsLift (coeBoundary p) z} := by
  ext p; simp only [Set.mem_ofPred, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    Sp.mulVecLinearEquiv_apply, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨z₀, hz₀, rfl⟩, hlift⟩
    have hl0 : IsLift (coeBoundary (g⁻¹ • p)) z₀ := by
      have h := isLift_smul_boundary hlift g⁻¹
      rwa [Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val, Matrix.one_mulVec] at h
    exact ⟨g⁻¹ • p, ⟨z₀, hz₀, hl0⟩, smul_inv_smul g p⟩
  · rintro ⟨p₀, ⟨z₀, hz₀, hlift₀⟩, rfl⟩
    exact ⟨g.val *ᵥ z₀, ⟨z₀, hz₀, rfl⟩, isLift_smul_boundary hlift₀ g⟩

/-- The canonical $\mathbb{R}$-circle $C_0$ is an $\mathbb{R}$-circle ($n \ge 2$). -/
theorem isRCircle_canonicalRCircle {n : ℕ} (hn : 2 ≤ n) : IsRCircle (canonicalRCircle hn) :=
  ⟨canonicalRealSubspace hn, isTotallyReal21Subspace_canonicalRealSubspace hn, rfl⟩

/-- $\mathrm{Sp}(n, 1)$ preserves $\mathbb{R}$-circles. -/
theorem IsRCircle.smul {n : ℕ} {C : Set (Boundary n)} (hC : IsRCircle C) (g : Sp n) :
    IsRCircle ((g • ·) '' C) := by
  obtain ⟨W, hW, rfl⟩ := hC
  exact ⟨W.map g.mulVecLinearEquiv.toLinearMap, hW.map_sp g, (boundaryTrace_map_sp g W).symm⟩

/-- Equivalence of the totally real signature-$(2, 1)$ subspace definition and the
$\mathrm{Sp}(n, 1)$-orbit definition of $\mathbb{R}$-circles ($n \ge 2$). -/
theorem isRCircle_iff_exists_sp_smul {n : ℕ} (hn : 2 ≤ n) {C : Set (Boundary n)} :
    IsRCircle C ↔ ∃ g : Sp n, C = (g • ·) '' canonicalRCircle hn := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ hg ▸ (isRCircle_canonicalRCircle hn).smul g⟩
  rintro ⟨W, ⟨_, b, hq0, hq1, hq2, hf01, hf02, hf12⟩, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have hf10 : hermForm (b 1 : Fin (n + 1) → ℍ[ℝ]) (b 0) = 0 := by
    rw [hermForm_conj_symm, hf01, star_zero]
  have hf20 : hermForm (b 2 : Fin (n + 1) → ℍ[ℝ]) (b 0) = 0 := by
    rw [hermForm_conj_symm, hf02, star_zero]
  have hsmul_vs : ∀ (r : ℝ) (w : Fin (n + 1) → ℍ[ℝ]), r • w = vecScale w (r : ℍ[ℝ]) :=
    fun r w ↦ funext fun i ↦ by
      rw [Pi.smul_apply, vecScale_apply, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_commutes]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hs_sq : s ^ 2 = 2⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]
  let b0v : Fin (n + 1) → ℍ[ℝ] := b 0
  let m : Fin (n + 1) → ℍ[ℝ] := b 1
  let b2v : Fin (n + 1) → ℍ[ℝ] := b 2
  let u : Fin (n + 1) → ℍ[ℝ] := s • (b0v + b2v)
  let v : Fin (n + 1) → ℍ[ℝ] := s • (b2v - b0v)
  have hu_null : IsNull u := by
    refine isNull_iff.mpr ⟨fun hu0 ↦ ?_, ?_⟩
    · have hf : hermForm u b0v = 0 := by rw [hu0, hermForm_zero_left]
      dsimp only [u] at hf
      rw [hsmul_vs, hermForm_vecScale_left, hermForm_add_left, hermForm_self_eq_coe, hq0, hf20,
        add_zero, Quaternion.coe_one, one_mul] at hf
      exact q_coe_ne_zero hs_pos.ne' hf
    · dsimp only [u]
      rw [hsmul_vs, hermQuad_vecScale, hermQuad_add, hq0, hq2, hf02, Quaternion.re_zero]; ring
  have hv_null : IsNull v := by
    refine isNull_iff.mpr ⟨fun hv0 ↦ ?_, ?_⟩
    · have hf : hermForm v b0v = 0 := by rw [hv0, hermForm_zero_left]
      dsimp only [v] at hf
      rw [hsmul_vs, hermForm_vecScale_left, hermForm_sub_left, hf20, hermForm_self_eq_coe, hq0,
        zero_sub, Quaternion.coe_one, neg_one_mul] at hf
      exact neg_ne_zero.mpr (q_coe_ne_zero hs_pos.ne') hf
    · dsimp only [v]
      rw [hsmul_vs, hermQuad_vecScale, sub_eq_add_neg, hermQuad_add, hq2, hermQuad_neg, hq0,
        hermForm_neg_right, hf20, neg_zero, Quaternion.re_zero]; ring
  have huv_form : hermForm u v = -1 := by
    dsimp only [u, v]
    rw [hsmul_vs, hsmul_vs, hermForm_vecScale_left, hermForm_vecScale_right, hermForm_add_left,
      hermForm_sub_right, hermForm_sub_right, hf02, hf20, hermForm_self_eq_coe,
      hermForm_self_eq_coe, hq0, hq2, Quaternion.star_coe, zero_sub, sub_zero,
      Quaternion.coe_neg, ← neg_add, ← Quaternion.coe_add, mul_neg, neg_mul,
      ← Quaternion.coe_mul, ← Quaternion.coe_mul, show s * (1 + 1) * s = 2 * s ^ 2 by ring,
      hs_sq]
    norm_num
  have hmu_form : hermForm m u = 0 := by
    dsimp only [u]; rw [hsmul_vs, hermForm_vecScale_right, hermForm_add_right, hf10, hf12]; simp
  have hmv_form : hermForm m v = 0 := by
    dsimp only [v]; rw [hsmul_vs, hermForm_vecScale_right, hermForm_sub_right, hf12, hf10]; simp
  let pu : Boundary n := mkBoundary u hu_null
  let pv : Boundary n := mkBoundary v hv_null
  have hu_lift : IsLift (coeBoundary pu) u :=
    isLift_iff.mpr ⟨hu_null.ne_zero, by rw [val_coeBoundary, val_mkBoundary]⟩
  have hv_lift : IsLift (coeBoundary pv) v :=
    isLift_iff.mpr ⟨hv_null.ne_zero, by rw [val_coeBoundary, val_mkBoundary]⟩
  have hpuv_ne : pu ≠ pv := fun heq ↦ by
    obtain ⟨q, _, hq⟩ := hu_lift.eq_vecScale (heq ▸ hv_lift)
    have hf := huv_form
    rw [hq, hermForm_vecScale_right, hermForm_self_eq_coe, hu_null.hermQuad_eq_zero,
      Quaternion.coe_zero, mul_zero] at hf
    exact one_ne_zero (neg_eq_zero.mp hf.symm)
  obtain ⟨h₁, hh₁u, hh₁v⟩ := exists_sp_smul_eq_pair_boundary hn1 hpuv_ne
  have hh₁u_lift : IsLift (coeBoundary (originPoint hn1)) (h₁.val *ᵥ u) := by
    rw [← hh₁u]; exact isLift_smul_boundary hu_lift h₁
  have hh₁v_lift : IsLift (coeBoundary (inftyPoint hn1)) (h₁.val *ᵥ v) := by
    rw [← hh₁v]; exact isLift_smul_boundary hv_lift h₁
  obtain ⟨α, hα, hα_eq⟩ := (isLift_o hn1).eq_vecScale hh₁u_lift
  obtain ⟨β, _, hβ_eq⟩ := (isLift_inf hn1).eq_vecScale hh₁v_lift
  have hαβ : star α * β = 1 := by
    have hf : hermForm (h₁.val *ᵥ u) (h₁.val *ᵥ v) = -1 := by rw [hermForm_mulVec, huv_form]
    rw [hα_eq, hβ_eq, hermForm_vecScale_left, hermForm_vecScale_right,
      hermForm_originLift_inftyLift hn1, mul_neg_one, neg_mul, neg_inj] at hf
    simpa [star_mul, star_star] using congrArg star hf
  let dSp : Sp n := diagSp hn1 (star α) (star_ne_zero.mpr hα) 1
  let h₂ : Sp n := dSp * h₁
  have hh₂u : h₂.val *ᵥ u = originLift n := by
    rw [show h₂.val *ᵥ u = dSp.val *ᵥ (h₁.val *ᵥ u) by simp [h₂, Matrix.mulVec_mulVec], hα_eq,
      mulVec_vecScale, diagSp_mulVec_o, vecScale_mul, star_star, inv_mul_cancel₀ hα, vecScale_one]
  have hh₂v : h₂.val *ᵥ v = inftyLift n := by
    rw [show h₂.val *ᵥ v = dSp.val *ᵥ (h₁.val *ᵥ v) by simp [h₂, Matrix.mulVec_mulVec], hβ_eq,
      mulVec_vecScale, diagSp_mulVec_inf, vecScale_mul, hαβ, vecScale_one]
  let m₂ := h₂.val *ᵥ m
  have hm₂0 : m₂ 0 = 0 := by
    have hf : hermForm m₂ (originLift n) = 0 := by
      rw [← hh₂u]; dsimp only [m₂]; rw [hermForm_mulVec, hmu_form]
    rw [hermForm_eq hn1, originLift_of_ne_last (fzl hn1), star_zero, zero_mul, zero_add,
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [originLift_of_ne_last (mem_midFinset_iff.mp hi).2, star_zero, zero_mul]),
      zero_add, originLift_last, star_one, one_mul] at hf
    exact hf
  have hm₂l : m₂ (Fin.last n) = 0 := by
    have hf : hermForm m₂ (inftyLift n) = 0 := by
      rw [← hh₂v]; dsimp only [m₂]; rw [hermForm_mulVec, hmv_form]
    rw [hermForm_eq hn1, inftyLift_zero, star_neg, star_one, neg_one_mul,
      Finset.sum_eq_zero (fun i hi ↦ by
        rw [inftyLift_of_ne_zero (mem_midFinset_iff.mp hi).1, star_zero, zero_mul]),
      add_zero, inftyLift_of_ne_zero (flz hn1), star_zero, zero_mul, add_zero, neg_eq_zero] at hf
    exact hf
  let wMid : Fin (n - 1) → ℍ[ℝ] := fun k ↦ m₂ (midIdx k)
  let wMidLp : PiLp 2 (fun _ : Fin (n - 1) ↦ ℍ[ℝ]) := WithLp.toLp 2 wMid
  have hwMid_norm : ‖wMidLp‖ = 1 := by
    have hq : hermQuad m₂ = 1 := by dsimp only [m₂]; rw [hermQuad_mulVec, hq1]
    rw [hermQuad_eq_fin hn1, hm₂0, hm₂l, mul_zero, Quaternion.re_zero, mul_zero, zero_add] at hq
    have hsq : ‖wMidLp‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hq
    nlinarith [norm_nonneg wMidLp]
  let idx0 : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨U₀, hU₀⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq idx0 hwMid_norm
  let A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ]) := U₀⁻¹
  have hAw : A.val *ᵥ wMid = Pi.single idx0 1 := by
    have h1 := congrArg (fun x ↦ A.val *ᵥ WithLp.ofLp x) hU₀
    rw [TauCeti.quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec] at h1
    have hAA : A.val * U₀.val = 1 := congrArg Subtype.val (inv_mul_cancel U₀)
    rw [hAA, Matrix.one_mulVec] at h1; exact h1.symm
  let rSp : Sp n := rotationSp hn1 1 norm_one A
  let h₃ : Sp n := rSp * h₂
  have hh₃u : h₃.val *ᵥ u = originLift n := by
    rw [show h₃.val *ᵥ u = rSp.val *ᵥ (h₂.val *ᵥ u) by simp [h₃, Matrix.mulVec_mulVec], hh₂u,
      show rSp = _ from rotationSp_def hn1 1 norm_one A, diagSp_mulVec_o, star_one, inv_one,
      vecScale_one]
  have hh₃v : h₃.val *ᵥ v = inftyLift n := by
    rw [show h₃.val *ᵥ v = rSp.val *ᵥ (h₂.val *ᵥ v) by simp [h₃, Matrix.mulVec_mulVec], hh₂v,
      show rSp = _ from rotationSp_def hn1 1 norm_one A, diagSp_mulVec_inf, vecScale_one]
  have hh₃m : h₃.val *ᵥ m = Pi.single (midIdx idx0) 1 := by
    rw [show h₃.val *ᵥ m = rSp.val *ᵥ m₂ by simp [h₃, m₂, Matrix.mulVec_mulVec]]
    refine funext (cases_zlm
      (by simp [rSp, rotationSp_def, hm₂0, (midIdx_ne_zero idx0).symm])
      (by simp [rSp, rotationSp_def, hm₂l, (midIdx_ne_last idx0).symm]) fun k ↦ ?_)
    rw [show rSp = _ from rotationSp_def hn1 1 norm_one A, diagSp_mulVec_midIdx]
    change (A.val *ᵥ wMid) k = (Pi.single (midIdx idx0) (1 : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ]) (midIdx k)
    rw [hAw, Pi.single_apply, Pi.single_apply]
    simp only [(midIdx_injective n).eq_iff]
  have hW_span : W = Submodule.span ℝ {u, v, m} := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
    · have hrepr' := (b.sum_repr ⟨x, hx⟩).symm
      rw [Fin.sum_univ_three] at hrepr'
      have hrepr := congrArg Subtype.val hrepr'
      simp only [Submodule.coe_add, SetLike.val_smul] at hrepr
      have hb0_eq : b0v = s • u - s • v := (calc
        s • u - s • v = (s ^ 2) • b0v + (s ^ 2) • b2v - ((s ^ 2) • b2v - (s ^ 2) • b0v) := by
          dsimp only [u, v]; rw [smul_smul, smul_smul, ← sq, smul_add, smul_sub]
        _ = (s ^ 2 + s ^ 2) • b0v := by rw [add_smul]; abel
        _ = b0v := by rw [hs_sq, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul]).symm
      have hb2_eq : b2v = s • u + s • v := (calc
        s • u + s • v = (s ^ 2) • b0v + (s ^ 2) • b2v + ((s ^ 2) • b2v - (s ^ 2) • b0v) := by
          dsimp only [u, v]; rw [smul_smul, smul_smul, ← sq, smul_add, smul_sub]
        _ = (s ^ 2 + s ^ 2) • b2v := by rw [add_smul]; abel
        _ = b2v := by rw [hs_sq, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul]).symm
      have hu_mem : u ∈ Submodule.span ℝ {u, v, m} := Submodule.subset_span (Or.inl rfl)
      have hv_mem : v ∈ Submodule.span ℝ {u, v, m} := Submodule.subset_span (Or.inr (Or.inl rfl))
      have hm_mem : m ∈ Submodule.span ℝ {u, v, m} :=
        Submodule.subset_span (Or.inr (Or.inr rfl))
      change x ∈ Submodule.span ℝ {u, v, m}
      rw [hrepr]
      change b.repr ⟨x, hx⟩ 0 • b0v + b.repr ⟨x, hx⟩ 1 • m + b.repr ⟨x, hx⟩ 2 • b2v ∈ _
      rw [hb0_eq, hb2_eq]
      exact add_mem (add_mem
        (Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ s hu_mem)
          (Submodule.smul_mem _ s hv_mem)))
        (Submodule.smul_mem _ _ hm_mem))
        (Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ s hu_mem)
          (Submodule.smul_mem _ s hv_mem)))
    · rintro z (rfl | rfl | rfl)
      · exact Submodule.smul_mem W s (add_mem (b 0).property (b 2).property)
      · exact Submodule.smul_mem W s (sub_mem (b 2).property (b 0).property)
      · exact (b 1).property
  have hmap_eq : W.map h₃.mulVecLinearEquiv.toLinearMap = canonicalRealSubspace hn := by
    rw [hW_span, Submodule.map_span, canonicalRealSubspace_def]
    have himg : (h₃.mulVecLinearEquiv.toLinearMap : (Fin (n + 1) → ℍ[ℝ]) → _) '' {u, v, m} =
        {originLift n, inftyLift n, Pi.single (midIdx idx0) 1} := by
      simp [Set.image_insert_eq, hh₃u, hh₃v, hh₃m]
    rw [himg]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro z (rfl | rfl | rfl)
      · rw [originLift_def]; exact Submodule.subset_span (Or.inr (Or.inr rfl))
      · have hinf : inftyLift n = (-1 : ℝ) • Pi.single 0 (1 : ℍ[ℝ]) :=
          funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
        rw [hinf]; exact Submodule.smul_mem _ (-1) (Submodule.subset_span (Or.inl rfl))
      · exact Submodule.subset_span (Or.inr (Or.inl rfl))
    · rintro z (rfl | rfl | rfl)
      · have he0 : (Pi.single 0 (1 : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ]) = (-1 : ℝ) • inftyLift n :=
          funext fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
        rw [he0]; exact Submodule.smul_mem _ (-1) (Submodule.subset_span (Or.inr (Or.inl rfl)))
      · exact Submodule.subset_span (Or.inr (Or.inr rfl))
      · rw [← originLift_def]; exact Submodule.subset_span (Or.inl rfl)
  refine ⟨h₃⁻¹, ?_⟩
  have hW_inv : W = (canonicalRealSubspace hn).map (h₃⁻¹).mulVecLinearEquiv.toLinearMap := by
    ext x
    rw [← hmap_eq]
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, Sp.mulVecLinearEquiv_apply]
    refine ⟨fun hx ↦ ⟨h₃.val *ᵥ x, ⟨x, hx, rfl⟩,
      by rw [Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val, Matrix.one_mulVec]⟩, ?_⟩
    rintro ⟨_, ⟨x₀, hx₀, rfl⟩, rfl⟩
    rwa [Matrix.mulVec_mulVec, Sp.val_inv, Sp.inv_val_mul_val, Matrix.one_mulVec]
  rw [hW_inv, boundaryTrace_map_sp, canonicalRCircle_def]

end RealCircles

end QuaternionicHyperbolic
