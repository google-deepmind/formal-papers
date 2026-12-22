module

public import TauCeti.NumberTheory.NewtonPolygon.Add
public import TauCeti.NumberTheory.NewtonPolygon.Irreducible
public import TauCeti.NumberTheory.Padics.LogGauge

import TauCeti.Analysis.Convex.Sequence.Rationality

/-!
# Ultrametric Rouché Stability, Scaling and Expansion Covariance, and Dumas's Theorem

This module develops ultrametric perturbation stability, root-scaling and monomial-expansion
covariance, and Dumas's primitive lattice-segment decomposition for Newton polygons and finite
slope multisets of univariate polynomials over a valued ring:

1. **Ultrametric Rouché stability**: if $g$ lies on or above $\mathcal{N}_v(f)$ everywhere and
   strictly above $v(f_n)$ at every finite contact index $\mathcal{N}_v(f)(n) = v(f_n) \neq \top$,
   then $\psi_{\mathcal{N}_v(f + g)} = \psi_{\mathcal{N}_v(f)}$,
   $\mathcal{N}_v(f + g) = \mathcal{N}_v(f)$, and $\mathcal{S}_v(f + g) = \mathcal{S}_v(f)$.
2. **Root scaling and monomial expansion**: `Polynomial.scaleRoots` shears $\mathcal{N}_v(f)$ by
   $(\deg_{\mathrm{nat}}(f) - n)\,v(s)$ and shifts slopes by $-v(s)$; `Polynomial.expand` ($q > 0$)
   scales supporting slopes by $q$, dilates abscissae, interpolates linearly on subdivided unit
   edges, and divides finite slopes by $q$ with $q$-fold multiplicity.
3. **Dumas lattice multiplicity**: `Polynomial.newtonLatticeMultiplicity` and
   `Polynomial.ratNewtonSlopes` count primitive lattice steps $(\mathrm{den}(q), \mathrm{num}(q))$,
   giving rationality, denominator divisibility, face lattice points, product additivity, Dumas's
   factor-degree/height decompositions, and $\mathbb{Q}_p$ Rouché and Dumas witnesses.

## Main declarations

- **Rouché stability**: `Polynomial.supportingValue_newtonPolygon_add_eq`,
  `Polynomial.newtonPolygon_add_eq_left`, `Polynomial.newtonPolygon_add_eq_right`,
  `Polynomial.newtonSlopes_add_eq_left`, `Polynomial.newtonSlopes_add_eq_right`,
  `Polynomial.newtonPolygon_add_eq_left_of_lt`, `Polynomial.newtonSlopes_add_eq_left_of_lt`,
  `Polynomial.newtonPolygon_add_eq_left_of_mem_Icc_lt`,
  `Polynomial.newtonSlopes_add_eq_left_of_mem_Icc_lt`.
- **Scaling & expansion**: `Polynomial.newtonPolygon_scaleRoots`,
  `Polynomial.newtonPolygon_scaleRoots_apply_of_le`,
  `Polynomial.newtonPolygon_scaleRoots_apply_of_lt`, `Polynomial.newtonSlopes_scaleRoots`,
  `Polynomial.supportingValue_newtonPolygon_expand`, `Polynomial.newtonPolygon_expand_mul`,
  `Polynomial.newtonPolygon_expand_mul'`, `Polynomial.newtonPolygon_expand_mul_add`,
  `Polynomial.newtonSlopes_expand`, `Polynomial.count_newtonSlopes_expand`,
  `Polynomial.card_newtonSlopes_expand`.
- **Dumas & $\mathbb{Q}_p$ witnesses**: `Polynomial.newtonLatticeMultiplicity`,
  `Polynomial.ratNewtonSlopes`, `Polynomial.exists_rat_eq_of_mem_newtonSlopes`,
  `Polynomial.den_dvd_count_newtonSlopes`, `Polynomial.newtonLatticeMultiplicity_mul_den`,
  `Polynomial.newtonLatticeMultiplicity_pos_iff`,
  `Polynomial.sub_eq_newtonLatticeMultiplicity_mul_den_of_isFiniteFace`,
  `Polynomial.exists_int_newtonPolygon_left_of_isFiniteFace`,
  `Polynomial.newtonPolygon_add_mul_den_of_isFiniteFace`,
  `Polynomial.newtonLatticeMultiplicity_mul`, `Polynomial.newtonLatticeMultiplicity_le_of_dvd`,
  `Polynomial.ratNewtonSlopes_subset_of_dvd`, `Polynomial.ne_zero_and_coeff_zero_ne_zero_of_dvd`,
  `Polynomial.natDegree_eq_sum_newtonLatticeMultiplicity_mul_den_of_dvd`,
  `Polynomial.untop₀_leadingCoeff_sub_coeff_zero_eq_sum_of_dvd`,
  `Polynomial.newtonSlopes_X_sq_sub_p_add_p_sq_mul_X_padicRealValuation`,
  `Polynomial.irreducible_X_sq_sub_p_add_p_sq_mul_X_padic`,
  `Polynomial.newtonSlopes_one_add_X_sq_ne_add_inv_p_mul_X_padicRealValuation`,
  `Polynomial.newtonLatticeMultiplicity_X_sq_sub_p_padicRealValuation_neg_half`,
  `Polynomial.newtonLatticeMultiplicity_X_sq_sub_p_padicRealValuation_zero`,
  `Polynomial.ratNewtonSlopes_X_sq_sub_p_padicRealValuation`.
-/

public section

open TauCeti

namespace Polynomial

/-! ### 1. Ultrametric Rouché stability of Newton polygons -/

section Rouche

variable {R : Type*} [Ring R] {v : AddValuation R (WithTop ℝ)} {f g : R[X]}

/-- **Ultrametric Rouché stability for supporting values.** If every coefficient valuation of $g$
lies on or above $\mathcal{N}_v(f)$ and strictly exceeds $v(f_n)$ at every finite contact index
where $\mathcal{N}_v(f)(n) = v(f_n) \neq \top$, then $\mathcal{N}_v(f + g)$ and $\mathcal{N}_v(f)$
have identical supporting values at every real slope $\sigma \in \mathbb{R}$. -/
theorem supportingValue_newtonPolygon_add_eq
    (hle : ∀ n, f.newtonPolygon v n ≤ v (g.coeff n))
    (hlt : ∀ n, f.newtonPolygon v n = v (f.coeff n) →
      f.newtonPolygon v n ≠ ⊤ → v (f.coeff n) < v (g.coeff n))
    (σ : ℝ) :
    supportingValue ((f + g).newtonPolygon v) σ = supportingValue (f.newtonPolygon v) σ := by
  have hfg_le : f.newtonPolygon v ≤ (f + g).newtonPolygon v :=
    le_newtonPolygon_add (f.isConvexSeq_newtonPolygon v) le_rfl
      (le_newtonPolygon (f.isConvexSeq_newtonPolygon v) hle)
  refine le_antisymm ?_ (supportingValue_mono hfg_le σ)
  rcases eq_or_ne (f.newtonPolygon v) ⊤ with htop | hne
  · rw [htop, supportingValue_top]
    exact le_top
  obtain ⟨n₀, hn₀⟩ := not_forall.mp (mt (newtonPolygon_eq_top_iff f v).mpr hne)
  obtain ⟨c, i, hc, hi⟩ := exists_isSupportingLine_isLeast_supportingFace
    (finite_setOf_addValuation_coeff_ne_top f v) ⟨n₀, hn₀⟩ σ
  have hF := f.isLowerConvexEnvelope_newtonPolygon v
  have hiF : i ∈ supportingFace (f.newtonPolygon v) σ c := hF.supportingFace_subset hc hi.1
  have hfi : v (f.coeff i) = ((c + σ * i : ℝ) : WithTop ℝ) := mem_supportingFace.mp hi.1
  have hNi : f.newtonPolygon v i = v (f.coeff i) := (mem_supportingFace.mp hiF).trans hfi.symm
  have hNi_ne : f.newtonPolygon v i ≠ ⊤ := by
    rw [mem_supportingFace.mp hiF]
    exact WithTop.coe_ne_top
  have hfgi : v ((f + g).coeff i) = ((c + σ * i : ℝ) : WithTop ℝ) := by
    rw [coeff_add, v.map_add_eq_of_lt_left (hlt i hNi hNi_ne), hfi]
  rw [supportingValue_newtonPolygon, supportingValue_eq_coe_of_mem_supportingFace
    (isSupportingLine_iff_forall.mpr (hF.greatest (isConvexSeq_affine c σ)
      (isSupportingLine_iff_forall.mp hc))) hiF]
  exact supportingValue_le_coe_of_mem_supportingFace (mem_supportingFace.mpr hfgi)

/-- **Ultrametric Rouché stability of Newton polygons.** If $g$ lies on or above
$\mathcal{N}_v(f)$ at every index and strictly above $v(f_n)$ at every finite contact index of
$\mathcal{N}_v(f)$, then $(f + g).\mathrm{newtonPolygon}\,v = f.\mathrm{newtonPolygon}\,v$. -/
theorem newtonPolygon_add_eq_left
    (hle : ∀ n, f.newtonPolygon v n ≤ v (g.coeff n))
    (hlt : ∀ n, f.newtonPolygon v n = v (f.coeff n) →
      f.newtonPolygon v n ≠ ⊤ → v (f.coeff n) < v (g.coeff n)) :
    (f + g).newtonPolygon v = f.newtonPolygon v := by
  refine le_antisymm ?_
    (le_newtonPolygon_add (f.isConvexSeq_newtonPolygon v) le_rfl
      (le_newtonPolygon (f.isConvexSeq_newtonPolygon v) hle))
  exact (((f + g).isConvexSeq_newtonPolygon v).le_iff_forall_supportingValue_le).mpr fun σ ↦
    (supportingValue_newtonPolygon_add_eq hle hlt σ).le

/-- Commuted convenience form of `Polynomial.newtonPolygon_add_eq_left` when the dominant summand
is on the right. -/
theorem newtonPolygon_add_eq_right
    (hle : ∀ n, g.newtonPolygon v n ≤ v (f.coeff n))
    (hlt : ∀ n, g.newtonPolygon v n = v (g.coeff n) →
      g.newtonPolygon v n ≠ ⊤ → v (g.coeff n) < v (f.coeff n)) :
    (f + g).newtonPolygon v = g.newtonPolygon v :=
  add_comm f g ▸ newtonPolygon_add_eq_left hle hlt

/-- **Ultrametric Rouché stability of finite Newton slopes.** Under the hypotheses of
`Polynomial.newtonPolygon_add_eq_left`, $f + g$ and $f$ have identical finite slope multisets. -/
theorem newtonSlopes_add_eq_left
    (hle : ∀ n, f.newtonPolygon v n ≤ v (g.coeff n))
    (hlt : ∀ n, f.newtonPolygon v n = v (f.coeff n) →
      f.newtonPolygon v n ≠ ⊤ → v (f.coeff n) < v (g.coeff n)) :
    (f + g).newtonSlopes v = f.newtonSlopes v :=
  newtonSlopes_congr (newtonPolygon_add_eq_left hle hlt)

/-- Commuted convenience form of `Polynomial.newtonSlopes_add_eq_left` when the dominant summand
is on the right. -/
theorem newtonSlopes_add_eq_right
    (hle : ∀ n, g.newtonPolygon v n ≤ v (f.coeff n))
    (hlt : ∀ n, g.newtonPolygon v n = v (g.coeff n) →
      g.newtonPolygon v n ≠ ⊤ → v (g.coeff n) < v (f.coeff n)) :
    (f + g).newtonSlopes v = g.newtonSlopes v :=
  newtonSlopes_congr (newtonPolygon_add_eq_right hle hlt)

/-- Specialization of `Polynomial.newtonPolygon_add_eq_left` when $v(g_n)$ strictly exceeds
$\mathcal{N}_v(f)(n)$ at every finite index of $\mathcal{N}_v(f)$ and equals $\top$ outside the
finite domain of $\mathcal{N}_v(f)$. -/
theorem newtonPolygon_add_eq_left_of_lt
    (hlt : ∀ n, f.newtonPolygon v n ≠ ⊤ → f.newtonPolygon v n < v (g.coeff n))
    (htop : ∀ n, f.newtonPolygon v n = ⊤ → v (g.coeff n) = ⊤) :
    (f + g).newtonPolygon v = f.newtonPolygon v := by
  refine newtonPolygon_add_eq_left (fun n ↦ ?_) (fun n heq hne ↦ heq ▸ hlt n hne)
  by_cases hne : f.newtonPolygon v n = ⊤
  · exact (htop n hne).symm ▸ le_top
  · exact (hlt n hne).le

/-- Specialization of `Polynomial.newtonSlopes_add_eq_left` when $v(g_n)$ strictly exceeds
$\mathcal{N}_v(f)(n)$ on its finite domain and equals $\top$ outside it. -/
theorem newtonSlopes_add_eq_left_of_lt
    (hlt : ∀ n, f.newtonPolygon v n ≠ ⊤ → f.newtonPolygon v n < v (g.coeff n))
    (htop : ∀ n, f.newtonPolygon v n = ⊤ → v (g.coeff n) = ⊤) :
    (f + g).newtonSlopes v = f.newtonSlopes v :=
  newtonSlopes_congr (newtonPolygon_add_eq_left_of_lt hlt htop)

/-- Degree-interval form of ultrametric Rouché stability: when only $0$ has infinite valuation,
$f \neq 0$, $g$ has vanishing coefficients outside $[\mathrm{ord}_0(f), \deg_{\mathrm{nat}}(f)]$,
and $\mathcal{N}_v(f)(n) < v(g_n)$ across $[\mathrm{ord}_0(f), \deg_{\mathrm{nat}}(f)]$, the
Newton polygon of $f + g$ equals that of $f$. -/
theorem newtonPolygon_add_eq_left_of_mem_Icc_lt (hv : ∀ x, v x = ⊤ → x = 0) (hf : f ≠ 0)
    (hsupp : ∀ n, n < f.natTrailingDegree ∨ f.natDegree < n → g.coeff n = 0)
    (hlt : ∀ n ∈ Set.Icc f.natTrailingDegree f.natDegree, f.newtonPolygon v n < v (g.coeff n)) :
    (f + g).newtonPolygon v = f.newtonPolygon v := by
  refine newtonPolygon_add_eq_left_of_lt
    (fun n hne ↦ hlt n ((newtonPolygon_ne_top_iff v hv hf).mp hne)) fun n htop ↦ ?_
  have hnot := mt (newtonPolygon_ne_top_iff v hv hf).mpr (not_not.mpr htop)
  rw [hsupp n (by omega), v.map_zero]

/-- Degree-interval form of ultrametric Rouché stability for finite slope multisets. -/
theorem newtonSlopes_add_eq_left_of_mem_Icc_lt (hv : ∀ x, v x = ⊤ → x = 0) (hf : f ≠ 0)
    (hsupp : ∀ n, n < f.natTrailingDegree ∨ f.natDegree < n → g.coeff n = 0)
    (hlt : ∀ n ∈ Set.Icc f.natTrailingDegree f.natDegree, f.newtonPolygon v n < v (g.coeff n)) :
    (f + g).newtonSlopes v = f.newtonSlopes v :=
  newtonSlopes_congr (newtonPolygon_add_eq_left_of_mem_Icc_lt hv hf hsupp hlt)

end Rouche

/-! ### 2. Covariance under root scaling and monomial expansion -/

section ScaleRoots

variable {R : Type*} [CommRing R] (f : R[X]) (v : AddValuation R (WithTop ℝ)) {s : R}

/-- **Newton polygon under root scaling.** For $s \in R$ with finite valuation $v(s) \neq \top$,
scaling the roots of $f$ via `f.scaleRoots s` adds the affine shear
$n \mapsto (\deg_{\mathrm{nat}}(f) - n)\,(v(s))_{\mathbb{R}}$ to $\mathcal{N}_v(f)$. -/
theorem newtonPolygon_scaleRoots (hs : v s ≠ ⊤) :
    (f.scaleRoots s).newtonPolygon v = fun n ↦
      f.newtonPolygon v n + (((f.natDegree - (n : ℝ)) * (v s).untop₀ : ℝ) : WithTop ℝ) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hs
  have hur : (v s).untop₀ = r := by rw [← hr, WithTop.untop₀_coe]
  have hcoeff : (fun n ↦ v ((f.scaleRoots s).coeff n)) =
      fun n ↦ v (f.coeff n) + ((f.natDegree * r + -r * n : ℝ) : WithTop ℝ) := by
    funext n
    rcases le_or_gt n f.natDegree with hn | hn
    · rw [coeff_scaleRoots, v.map_mul, v.map_pow, ← hr, ← WithTop.coe_nsmul, nsmul_eq_mul,
        Nat.cast_sub hn]
      exact congrArg (v (f.coeff n) + ·) (WithTop.coe_eq_coe.mpr (by ring))
    · rw [coeff_scaleRoots, coeff_eq_zero_of_natDegree_lt hn, zero_mul, v.map_zero, top_add]
  rw [newtonPolygon_def, hcoeff, lowerConvexEnvelope_add_affine, ← newtonPolygon_def, hur]
  funext n; exact congrArg (f.newtonPolygon v n + ·) (WithTop.coe_eq_coe.mpr (by ring))

/-- At any index $n \le \deg_{\mathrm{nat}}(f)$, `(f.scaleRoots s).newtonPolygon v n` equals
`f.newtonPolygon v n + (f.natDegree - n) • v s` whenever $v(s) \neq \top$. -/
theorem newtonPolygon_scaleRoots_apply_of_le (hs : v s ≠ ⊤) {n : ℕ} (hn : n ≤ f.natDegree) :
    (f.scaleRoots s).newtonPolygon v n = f.newtonPolygon v n + (f.natDegree - n) • v s := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hs
  rw [newtonPolygon_scaleRoots f v hs, ← hr, WithTop.untop₀_coe, ← WithTop.coe_nsmul,
    nsmul_eq_mul, Nat.cast_sub hn]

/-- Beyond $\deg_{\mathrm{nat}}(f)$, `(f.scaleRoots s).newtonPolygon v n` is $\top$. -/
theorem newtonPolygon_scaleRoots_apply_of_lt (s : R) {n : ℕ} (hn : f.natDegree < n) :
    (f.scaleRoots s).newtonPolygon v n = ⊤ :=
  newtonPolygon_eq_top_of_natDegree_lt _ v (by rwa [natDegree_scaleRoots])

/-- **Finite Newton slopes under root scaling.** For $s \in R$ with $v(s) \neq \top$, scaling the
roots of $f$ shifts every finite Newton slope by $-(v(s))_{\mathbb{R}}$. -/
theorem newtonSlopes_scaleRoots (hs : v s ≠ ⊤) :
    (f.scaleRoots s).newtonSlopes v = (f.newtonSlopes v).map (fun m ↦ m - (v s).untop₀) := by
  have hpoly : (f.scaleRoots s).newtonPolygon v = fun n ↦
      f.newtonPolygon v n + ((f.natDegree * (v s).untop₀ + -(v s).untop₀ * n : ℝ) : WithTop ℝ) := by
    rw [newtonPolygon_scaleRoots f v hs]
    funext n; exact congrArg (f.newtonPolygon v n + ·) (WithTop.coe_eq_coe.mpr (by ring))
  refine newtonSlopes_eq_map (φ := id) Function.injective_id.injOn
    (by rw [hpoly, finiteEdges_add_affine, Set.image_id]) fun n hn ↦ ?_
  rw [hpoly, id, unitSlope_add_affine hn, sub_eq_add_neg]

end ScaleRoots

section Expand

variable {R : Type*} [CommRing R] (f : R[X]) (v : AddValuation R (WithTop ℝ)) {q : ℕ}

/-- **Supporting values under monomial expansion.** For $q > 0$, the supporting value of
$\mathcal{N}_v(f(X^q))$ at real slope $\tau$ equals the supporting value of $\mathcal{N}_v(f)$ at
slope $q \tau$. -/
theorem supportingValue_newtonPolygon_expand (hq : 0 < q) (τ : ℝ) :
    supportingValue ((expand R q f).newtonPolygon v) τ =
      supportingValue (f.newtonPolygon v) (q * τ) := by
  rw [supportingValue_newtonPolygon, supportingValue_newtonPolygon, supportingValue_def,
    supportingValue_def]
  apply le_antisymm
  · refine le_iInf fun n ↦ (iInf_le _ (q * n)).trans_eq ?_
    rw [coeff_expand_mul' hq, Nat.cast_mul]
    exact congrArg ((v (f.coeff n)).toEReal - ·) (EReal.coe_eq_coe_iff.mpr (by ring))
  · refine le_iInf fun m ↦ ?_
    by_cases hqm : q ∣ m
    · obtain ⟨n, rfl⟩ := hqm
      refine (iInf_le _ n).trans_eq ?_
      rw [coeff_expand_mul' hq, Nat.cast_mul]
      exact congrArg ((v (f.coeff n)).toEReal - ·) (EReal.coe_eq_coe_iff.mpr (by ring))
    · rw [coeff_expand hq, ite_eq_right hqm, v.map_zero, WithTop.toEReal_top, EReal.top_sub_coe]
      exact le_top

/-- **Abscissa dilation of Newton polygons under monomial expansion.** For $q > 0$ and every
$n \in \mathbb{N}$, $\mathcal{N}_v(f(X^q))(q n) = \mathcal{N}_v(f)(n)$. -/
theorem newtonPolygon_expand_mul (hq : 0 < q) (n : ℕ) :
    ((expand R q f).newtonPolygon v) (q * n) = f.newtonPolygon v n := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  apply WithTop.toEReal_injective
  rw [← ((expand R q f).isConvexSeq_newtonPolygon v).iSup_supportingValue_add,
    ← (f.isConvexSeq_newtonPolygon v).iSup_supportingValue_add]
  apply le_antisymm
  · refine iSup_le fun τ ↦ (le_iSup
      (fun σ : ℝ ↦ supportingValue (f.newtonPolygon v) σ + ((σ * n : ℝ) : EReal)) (q * τ)).trans_eq'
      ?_
    rw [supportingValue_newtonPolygon_expand f v hq τ, Nat.cast_mul]
    exact congrArg _ (EReal.coe_eq_coe_iff.mpr (by ring))
  · refine iSup_le fun σ ↦ (le_iSup
      (fun τ : ℝ ↦ supportingValue ((expand R q f).newtonPolygon v) τ +
        ((τ * (q * n : ℕ) : ℝ) : EReal)) (σ / q)).trans_eq' ?_
    rw [supportingValue_newtonPolygon_expand f v hq (σ / q), mul_div_cancel₀ σ hqR.ne',
      Nat.cast_mul]
    exact congrArg _ (EReal.coe_eq_coe_iff.mpr (by field_simp))

/-- Right-multiplied convenience form of `Polynomial.newtonPolygon_expand_mul`:
$\mathcal{N}_v(f(X^q))(n q) = \mathcal{N}_v(f)(n)$ for $q > 0$. -/
theorem newtonPolygon_expand_mul' (hq : 0 < q) (n : ℕ) :
    ((expand R q f).newtonPolygon v) (n * q) = f.newtonPolygon v n :=
  mul_comm n q ▸ newtonPolygon_expand_mul f v hq n

/-- **Linear interpolation of Newton polygons across subdivided unit edges.** For $q > 0$, any
finite unit edge $n$ of $\mathcal{N}_v(f)$, and any $0 \le j \le q$,
$\mathcal{N}_v(f(X^q))(q n + j) = \mathcal{N}_v(f)(n) + (j / q)\,\sigma_n(\mathcal{N}_v(f))$. -/
theorem newtonPolygon_expand_mul_add (hq : 0 < q) {n : ℕ}
    (hn : n ∈ finiteEdges (f.newtonPolygon v)) {j : ℕ} (hj : j ≤ q) :
    ((expand R q f).newtonPolygon v) (q * n + j) = (((f.newtonPolygon v n).untop₀ +
      (j : ℝ) / q * unitSlope (f.newtonPolygon v) n : ℝ) : WithTop ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨hn₀, hn₁⟩ := mem_finiteEdges.mp hn
  set y := (f.newtonPolygon v n).untop₀
  set m := unitSlope (f.newtonPolygon v) n
  have hline : IsSupportingLine (f.newtonPolygon v) m (y - m * n) :=
    isSupportingLine_iff_forall.mpr fun k ↦ by
      have hrearr : (y - m * (n : ℝ) + m * (k : ℝ)) = y + ((k : ℝ) - (n : ℝ)) * m := by ring
      rw [hrearr]
      exact (f.isConvexSeq_newtonPolygon v).supportingLine_le hn₀ hn₁ k
  have hexp_line : IsSupportingLine ((expand R q f).newtonPolygon v) (m / q) (y - m * n) := by
    rw [isSupportingLine_iff, supportingValue_newtonPolygon_expand f v hq (m / q),
      mul_div_cancel₀ m hqR.ne', ← isSupportingLine_iff]
    exact hline
  have hleft : ((expand R q f).newtonPolygon v) (q * n) =
      (((y - m * n) + (m / q) * (q * n : ℕ) : ℝ) : WithTop ℝ) := by
    rw [newtonPolygon_expand_mul f v hq n, ← WithTop.coe_untop₀_of_ne_top hn₀, WithTop.coe_eq_coe]
    push_cast; field_simp; ring
  have hright : ((expand R q f).newtonPolygon v) (q * (n + 1)) =
      (((y - m * n) + (m / q) * (q * (n + 1) : ℕ) : ℝ) : WithTop ℝ) := by
    rw [newtonPolygon_expand_mul f v hq (n + 1), ← WithTop.coe_untop₀_of_ne_top hn₁,
      WithTop.coe_eq_coe]
    have hstep : (f.newtonPolygon v (n + 1)).untop₀ = y + m := by simp [y, m, unitSlope_def]
    rw [hstep]; push_cast; field_simp; ring
  have hupper : q * n + j ≤ q * (n + 1) := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_left hj (q * n)
  have hmid := ((expand R q f).isConvexSeq_newtonPolygon v).eq_affine_of_affine_le hleft hright
    (Nat.le_add_right (q * n) j) hupper (isSupportingLine_iff_forall.mp hexp_line (q * n + j))
  rw [hmid, WithTop.coe_eq_coe]
  push_cast; field_simp; ring

private theorem mem_finiteEdges_newtonPolygon_expand_iff (hq : 0 < q) {m : ℕ} :
    m ∈ finiteEdges ((expand R q f).newtonPolygon v) ↔
      m / q ∈ finiteEdges (f.newtonPolygon v) := by
  constructor
  · intro hm
    obtain ⟨hm₀, hm₁⟩ := mem_finiteEdges.mp hm
    rw [newtonPolygon_def,
      lowerConvexEnvelope_ne_top_iff (isAdmissible_addValuation_coeff _ v)] at hm₀ hm₁
    obtain ⟨i₀, hi₀m, _, _, hi₀_ne, _⟩ := hm₀
    obtain ⟨_, _, k₁, hmk₁, _, hk₁_ne⟩ := hm₁
    have hqi₀ : q ∣ i₀ := by
      by_contra hndvd; exact hi₀_ne (by rw [coeff_expand hq, ite_eq_right hndvd, v.map_zero])
    have hqk₁ : q ∣ k₁ := by
      by_contra hndvd; exact hk₁_ne (by rw [coeff_expand hq, ite_eq_right hndvd, v.map_zero])
    obtain ⟨a, rfl⟩ := hqi₀
    obtain ⟨b, rfl⟩ := hqk₁
    have ha_ne : f.newtonPolygon v a ≠ ⊤ :=
      ne_top_of_le_ne_top (by rwa [coeff_expand_mul' hq] at hi₀_ne) (f.newtonPolygon_le v a)
    have hb_ne : f.newtonPolygon v b ≠ ⊤ :=
      ne_top_of_le_ne_top (by rwa [coeff_expand_mul' hq] at hk₁_ne) (f.newtonPolygon_le v b)
    have han : a ≤ m / q := (Nat.le_div_iff_mul_le hq).mpr (mul_comm a q ▸ hi₀m)
    have hnb : m / q + 1 ≤ b := by
      by_contra! hba
      have hbm : q * b ≤ q * (m / q) := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp hba)
      have hle_m : q * (m / q) ≤ m := Nat.mul_div_le m q
      omega
    exact mem_finiteEdges.mpr
      ⟨(f.isConvexSeq_newtonPolygon v).ne_top_of_le_of_le ha_ne hb_ne han (by omega),
        (f.isConvexSeq_newtonPolygon v).ne_top_of_le_of_le ha_ne hb_ne (by omega) hnb⟩
  · intro hm
    have hmod : m % q < q := Nat.mod_lt m hq
    have hdiv : q * (m / q) + m % q = m := Nat.div_add_mod m q
    have hdiv1 : q * (m / q) + (m % q + 1) = m + 1 := by omega
    refine mem_finiteEdges.mpr ⟨?_, ?_⟩
    · rw [← hdiv, newtonPolygon_expand_mul_add f v hq hm hmod.le]; exact WithTop.coe_ne_top
    · rw [← hdiv1, newtonPolygon_expand_mul_add f v hq hm (Nat.succ_le_of_lt hmod)]
      exact WithTop.coe_ne_top

private theorem unitSlope_newtonPolygon_expand_mul_add (hq : 0 < q) {n : ℕ}
    (hn : n ∈ finiteEdges (f.newtonPolygon v)) {j : ℕ} (hj : j < q) :
    unitSlope ((expand R q f).newtonPolygon v) (q * n + j) =
      unitSlope (f.newtonPolygon v) n / q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [unitSlope_def, show q * n + j + 1 = q * n + (j + 1) by omega,
    newtonPolygon_expand_mul_add f v hq hn (Nat.succ_le_of_lt hj),
    newtonPolygon_expand_mul_add f v hq hn hj.le, WithTop.untop₀_coe, WithTop.untop₀_coe]
  push_cast; field_simp; ring

/-- **Finite Newton slope multiset under monomial expansion.** For $q > 0$, expanding $f(X)$ to
$f(X^q)$ replaces each finite slope $m \in \mathcal{S}_v(f)$ by $q$ copies of $m / q$. -/
theorem newtonSlopes_expand (hq : 0 < q) : (expand R q f).newtonSlopes v =
    (f.newtonSlopes v).bind (fun m ↦ Multiset.replicate q (m / q)) := by
  classical
  set E := (f.finite_finiteEdges_newtonPolygon v).toFinset
  set E' := ((expand R q f).finite_finiteEdges_newtonPolygon v).toFinset
  have hdiv_add (n : ℕ) {j : ℕ} (hj : j < q) : (q * n + j) / q = n := by
    rw [add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hj, zero_add]
  have hphi_inj : Set.InjOn (fun p : ℕ × ℕ ↦ q * p.1 + p.2)
      ((E ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨n₁, j₁⟩ h₁ ⟨n₂, j₂⟩ h₂ heq
    have hj₁ : j₁ < q := Finset.mem_range.mp (Finset.mem_product.mp h₁).2
    have hj₂ : j₂ < q := Finset.mem_range.mp (Finset.mem_product.mp h₂).2
    dsimp only at heq
    have hn : n₁ = n₂ := (hdiv_add n₁ hj₁).symm.trans (heq ▸ hdiv_add n₂ hj₂)
    subst hn
    exact Prod.ext rfl (Nat.add_left_cancel heq)
  have hE' : E' = (E ×ˢ Finset.range q).image (fun p ↦ q * p.1 + p.2) := by
    ext m
    simp only [E', E, Set.Finite.mem_toFinset, mem_finiteEdges_newtonPolygon_expand_iff f v hq,
      Finset.mem_image, Finset.mem_product, Finset.mem_range]
    exact ⟨fun hm ↦ ⟨(m / q, m % q), ⟨hm, Nat.mod_lt m hq⟩, Nat.div_add_mod m q⟩,
      fun ⟨⟨n, j⟩, ⟨hn, hj⟩, heq⟩ ↦ heq ▸ (hdiv_add n hj).symm ▸ hn⟩
  rw [newtonSlopes_def, newtonSlopes_def]
  change E'.val.map _ = (E.val.map _).bind _
  rw [hE', Finset.image_val_of_injOn hphi_inj, Multiset.map_map, Multiset.bind_map,
    Finset.product_val]
  change (E.val.bind fun n ↦ (Finset.range q).val.map (Prod.mk n)).map _ = _
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun n hn ↦ ?_
  rw [Multiset.map_map]
  have hn_edge : n ∈ finiteEdges (f.newtonPolygon v) := by simpa [E] using hn
  have hcongr : ((Finset.range q).val.map
      ((unitSlope ((expand R q f).newtonPolygon v) ∘ fun p : ℕ × ℕ ↦ q * p.1 + p.2) ∘
        Prod.mk n)) =
      (Finset.range q).val.map (fun _ ↦ unitSlope (f.newtonPolygon v) n / q) :=
    Multiset.map_congr rfl fun j hj ↦
      unitSlope_newtonPolygon_expand_mul_add f v hq hn_edge (Finset.mem_range.mp hj)
  rw [hcongr, Multiset.map_const', Finset.card_val, Finset.card_range]

/-- **Slope multiplicity under monomial expansion.** For $q > 0$ and every $\tau \in \mathbb{R}$,
the multiplicity of $\tau$ in $\mathcal{S}_v(f(X^q))$ equals $q$ times the multiplicity of
$q \tau$ in $\mathcal{S}_v(f)$. -/
theorem count_newtonSlopes_expand (hq : 0 < q) (τ : ℝ) :
    ((expand R q f).newtonSlopes v).count τ = q * (f.newtonSlopes v).count (q * τ) := by
  classical
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [newtonSlopes_expand f v hq, Multiset.count_bind]
  have hmap : ((f.newtonSlopes v).map fun m ↦ (Multiset.replicate q (m / (q : ℝ))).count τ) =
      (f.newtonSlopes v).map fun m ↦ if q * τ = m then q else 0 :=
    Multiset.map_congr rfl fun m _ ↦ by
      rw [Multiset.count_replicate]
      exact if_congr (by rw [div_eq_iff hqR, mul_comm, eq_comm]) rfl rfl
  rw [hmap]
  induction f.newtonSlopes v using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    split_ifs <;> ring

/-- **Total finite slope count under monomial expansion.** For $q > 0$,
$\lvert \mathcal{S}_v(f(X^q)) \rvert = q\,\lvert \mathcal{S}_v(f) \rvert$. -/
theorem card_newtonSlopes_expand (hq : 0 < q) :
    ((expand R q f).newtonSlopes v).card = q * (f.newtonSlopes v).card := by
  rw [newtonSlopes_expand f v hq, Multiset.card_bind]; simp [mul_comm]

end Expand

/-! ### 3. Primitive lattice multiplicity and Dumas's theorem -/

section LatticeMultiplicity

variable {R : Type*} [Ring R]

/-- The **primitive lattice multiplicity** $m_{v, q}(f)$ of a rational slope $q \in \mathbb{Q}$ in
the Newton polygon of $f \in R[X]$: the floor quotient of the multiplicity of $(q : \mathbb{R})$ in
`f.newtonSlopes v` by the reduced denominator `q.den`. When $v$ takes integer values on nonzero
elements, `q.den` divides `(f.newtonSlopes v).count (q : ℝ)` exactly
(`Polynomial.den_dvd_count_newtonSlopes`). -/
noncomputable def newtonLatticeMultiplicity (f : R[X]) (v : AddValuation R (WithTop ℝ))
    (q : ℚ) : ℕ :=
  (f.newtonSlopes v).count (q : ℝ) / q.den

/-- Definitional unfolding equation for `Polynomial.newtonLatticeMultiplicity`. -/
theorem newtonLatticeMultiplicity_def (f : R[X]) (v : AddValuation R (WithTop ℝ)) (q : ℚ) :
    f.newtonLatticeMultiplicity v q = (f.newtonSlopes v).count (q : ℝ) / q.den := (rfl)

/-- The zero polynomial has primitive lattice multiplicity `0` at every rational slope. -/
@[simp, grind =]
theorem newtonLatticeMultiplicity_zero (v : AddValuation R (WithTop ℝ)) (q : ℚ) :
    (0 : R[X]).newtonLatticeMultiplicity v q = 0 := by simp [newtonLatticeMultiplicity_def]

/-- Every constant polynomial has primitive lattice multiplicity `0` at every rational slope. -/
@[simp, grind =]
theorem newtonLatticeMultiplicity_C (v : AddValuation R (WithTop ℝ)) (c : R) (q : ℚ) :
    (C c).newtonLatticeMultiplicity v q = 0 := by simp [newtonLatticeMultiplicity_def]

/-- Every monomial has primitive lattice multiplicity `0` at every rational slope. -/
@[simp, grind =]
theorem newtonLatticeMultiplicity_monomial (v : AddValuation R (WithTop ℝ)) (k : ℕ) (c : R)
    (q : ℚ) : (monomial k c).newtonLatticeMultiplicity v q = 0 := by
  simp [newtonLatticeMultiplicity_def]

/-- Multiplying a polynomial by `X ^ k` preserves all primitive lattice multiplicities. -/
@[simp, grind =]
theorem newtonLatticeMultiplicity_X_pow_mul (f : R[X]) (v : AddValuation R (WithTop ℝ)) (k : ℕ)
    (q : ℚ) : (X ^ k * f).newtonLatticeMultiplicity v q = f.newtonLatticeMultiplicity v q := by
  simp [newtonLatticeMultiplicity_def]

/-- Multiplying $f$ by a constant of finite valuation preserves all Newton lattice
multiplicities. -/
theorem newtonLatticeMultiplicity_C_mul (f : R[X]) (v : AddValuation R (WithTop ℝ)) {c : R}
    (hc : v c ≠ ⊤) (q : ℚ) :
    (C c * f).newtonLatticeMultiplicity v q = f.newtonLatticeMultiplicity v q := by
  rw [newtonLatticeMultiplicity_def, newtonLatticeMultiplicity_def, newtonSlopes_C_mul f v hc]

/-- The set of rational numbers whose real cast belongs to `f.newtonSlopes v` is finite. -/
theorem finite_setOf_ratCast_mem_newtonSlopes (f : R[X]) (v : AddValuation R (WithTop ℝ)) :
    {q : ℚ | (q : ℝ) ∈ f.newtonSlopes v}.Finite := by
  classical
  exact ((f.newtonSlopes v).toFinset.finite_toSet.preimage Rat.cast_injective.injOn).subset
    fun q hq ↦ by simpa using hq

/-- The finite set of rational numbers $q \in \mathbb{Q}$ whose real cast $(q : \mathbb{R})$ occurs
among the finite Newton slopes of $f$. Over an integer-valued valuation, every finite slope of $f$
is rational (`Polynomial.exists_rat_eq_of_mem_newtonSlopes`), so `f.ratNewtonSlopes v` exhausts all
distinct slopes of $f$. -/
noncomputable def ratNewtonSlopes (f : R[X]) (v : AddValuation R (WithTop ℝ)) : Finset ℚ :=
  (f.finite_setOf_ratCast_mem_newtonSlopes v).toFinset

/-- Definitional unfolding equation for `Polynomial.ratNewtonSlopes`. -/
theorem ratNewtonSlopes_def (f : R[X]) (v : AddValuation R (WithTop ℝ)) :
    f.ratNewtonSlopes v = (f.finite_setOf_ratCast_mem_newtonSlopes v).toFinset := (rfl)

/-- A rational number `q` belongs to `f.ratNewtonSlopes v` iff `(q : ℝ)` is a finite Newton slope
of `f`. -/
@[simp, grind =]
theorem mem_ratNewtonSlopes_iff {f : R[X]} {v : AddValuation R (WithTop ℝ)} {q : ℚ} :
    q ∈ f.ratNewtonSlopes v ↔ (q : ℝ) ∈ f.newtonSlopes v := by simp [ratNewtonSlopes_def]

/-- The zero polynomial has empty rational Newton slope set. -/
@[simp, grind =]
theorem ratNewtonSlopes_zero (v : AddValuation R (WithTop ℝ)) :
    (0 : R[X]).ratNewtonSlopes v = ∅ := by ext q; simp

/-- Every constant polynomial has empty rational Newton slope set. -/
@[simp, grind =]
theorem ratNewtonSlopes_C (v : AddValuation R (WithTop ℝ)) (c : R) :
    (C c).ratNewtonSlopes v = ∅ := by ext q; simp

/-- Every monomial has empty rational Newton slope set. -/
@[simp, grind =]
theorem ratNewtonSlopes_monomial (v : AddValuation R (WithTop ℝ)) (k : ℕ) (c : R) :
    (monomial k c).ratNewtonSlopes v = ∅ := by ext q; simp

/-- Multiplying a polynomial by `X ^ k` preserves its rational Newton slope set. -/
@[simp, grind =]
theorem ratNewtonSlopes_X_pow_mul (f : R[X]) (v : AddValuation R (WithTop ℝ)) (k : ℕ) :
    (X ^ k * f).ratNewtonSlopes v = f.ratNewtonSlopes v := by ext q; simp

/-- Multiplying $f$ by a constant of finite valuation preserves `ratNewtonSlopes`. -/
theorem ratNewtonSlopes_C_mul (f : R[X]) (v : AddValuation R (WithTop ℝ)) {c : R}
    (hc : v c ≠ ⊤) : (C c * f).ratNewtonSlopes v = f.ratNewtonSlopes v := by
  ext q; simp [newtonSlopes_C_mul f v hc]

section Divisibility

variable {v : AddValuation R (WithTop ℝ)}

/-- Monotonicity of `newtonLatticeMultiplicity` along polynomial divisibility when the multiple has
a nonempty Newton polygon. -/
theorem newtonLatticeMultiplicity_le_of_dvd
    {f g : R[X]} (hf : f.newtonPolygon v ≠ ⊤) (hgf : g ∣ f) (q : ℚ) :
    g.newtonLatticeMultiplicity v q ≤ f.newtonLatticeMultiplicity v q :=
  Nat.div_le_div_right (Multiset.count_le_of_le _ (newtonSlopes_le_of_dvd hf hgf))

/-- Inclusion of `ratNewtonSlopes` along polynomial divisibility when the multiple has a nonempty
Newton polygon. -/
theorem ratNewtonSlopes_subset_of_dvd
    {f g : R[X]} (hf : f.newtonPolygon v ≠ ⊤) (hgf : g ∣ f) :
    g.ratNewtonSlopes v ⊆ f.ratNewtonSlopes v := fun _ hq ↦
  mem_ratNewtonSlopes_iff.mpr
    (Multiset.subset_of_le (newtonSlopes_le_of_dvd hf hgf) (mem_ratNewtonSlopes_iff.mp hq))

/-- Any divisor $g \mid f$ of a polynomial $f$ with nonzero constant coefficient is itself nonzero
with nonzero constant coefficient. -/
theorem ne_zero_and_coeff_zero_ne_zero_of_dvd {f g : R[X]} (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) :
    g ≠ 0 ∧ g.coeff 0 ≠ 0 := by
  obtain ⟨h, rfl⟩ := hgf
  have hg0 : g.coeff 0 ≠ 0 := fun hg0 ↦ hf0 (by rw [mul_coeff_zero, hg0, zero_mul])
  exact ⟨fun h0 ↦ hg0 (by rw [h0, coeff_zero]), hg0⟩

end Divisibility

section IntegralValuation

variable {v : AddValuation R (WithTop ℝ)}

private theorem coeff_int_of_ne_top
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    (f : R[X]) (n : ℕ) (hn : v (f.coeff n) ≠ ⊤) :
    ∃ z : ℤ, v (f.coeff n) = ((z : ℝ) : WithTop ℝ) :=
  hint (f.coeff n) fun h0 ↦ hn (by rw [h0, v.map_zero])

/-- **Rationality of finite Newton slopes.** When $v$ takes integer values on all nonzero elements,
every finite slope $s \in \mathcal{S}_v(f)$ is rational. -/
theorem exists_rat_eq_of_mem_newtonSlopes
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : R[X]} {s : ℝ} (hs : s ∈ f.newtonSlopes v) :
    ∃ q : ℚ, (q : ℝ) = s := by
  have hne : f.newtonPolygon v ≠ ⊤ := fun htop ↦ by
    obtain ⟨n, hn, -⟩ := (mem_newtonSlopes f v).mp hs
    exact (mem_finiteEdges.mp hn).1 (by rw [htop]; rfl)
  obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon hne s
  have hlu : l < u :=
    Nat.lt_of_sub_pos (count_newtonSlopes_of_isFiniteFace hface ▸ Multiset.count_pos.mpr hs)
  obtain ⟨q, hq, -⟩ :=
    (f.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
      (coeff_int_of_ne_top hint f) hface hlu
  exact ⟨q, hq⟩

/-- **Denominator divisibility of slope multiplicities.** When $v$ takes integer values on all
nonzero elements, for every $q \in \mathbb{Q}$ the reduced denominator `q.den` divides the
multiplicity of $(q : \mathbb{R})$ in `f.newtonSlopes v`. -/
theorem den_dvd_count_newtonSlopes
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    (f : R[X]) (q : ℚ) :
    q.den ∣ (f.newtonSlopes v).count (q : ℝ) := by
  by_cases hmem : (q : ℝ) ∈ f.newtonSlopes v
  · have hne : f.newtonPolygon v ≠ ⊤ := fun htop ↦ by
      obtain ⟨n, hn, -⟩ := (mem_newtonSlopes f v).mp hmem
      exact (mem_finiteEdges.mp hn).1 (by rw [htop]; rfl)
    obtain ⟨l, u, hface⟩ := exists_isFiniteFace_newtonPolygon hne (q : ℝ)
    have hcnt := count_newtonSlopes_of_isFiniteFace hface
    have hlu : l < u := Nat.lt_of_sub_pos (hcnt ▸ Multiset.count_pos.mpr hmem)
    obtain ⟨q', hq', hdvd⟩ :=
      (f.isLowerConvexEnvelope_newtonPolygon v).exists_rat_eq_and_den_dvd_of_isFiniteFace
        (coeff_int_of_ne_top hint f) hface hlu
    obtain rfl : q' = q := Rat.cast_injective hq'
    rwa [hcnt]
  · rw [Multiset.count_eq_zero.mpr hmem]
    exact dvd_zero _

/-- Exact recovery of `(f.newtonSlopes v).count (q : ℝ)` from `f.newtonLatticeMultiplicity v q`
when $v$ is integer-valued on nonzero elements:
$m_{v, q}(f)\,\mathrm{den}(q) = \mathrm{mult}_q(\mathcal{S}_v(f))$. -/
theorem newtonLatticeMultiplicity_mul_den
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    (f : R[X]) (q : ℚ) :
    f.newtonLatticeMultiplicity v q * q.den = (f.newtonSlopes v).count (q : ℝ) :=
  Nat.div_mul_cancel (den_dvd_count_newtonSlopes hint f q)

/-- Under an integer-valued valuation, $m_{v, q}(f) > 0$ holds if and only if
$q \in f.\mathrm{ratNewtonSlopes}\,v$. -/
theorem newtonLatticeMultiplicity_pos_iff
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : R[X]} {q : ℚ} :
    0 < f.newtonLatticeMultiplicity v q ↔ q ∈ f.ratNewtonSlopes v := by
  rw [mem_ratNewtonSlopes_iff, ← Multiset.count_pos, ← newtonLatticeMultiplicity_mul_den hint f q]
  exact ⟨fun h ↦ Nat.mul_pos h q.den_pos, fun h ↦ Nat.pos_of_mul_pos_right h⟩

/-- Under an integer-valued valuation, the horizontal width $u - l$ of the finite face of slope $q$
equals $m_{v, q}(f)\,\mathrm{den}(q)$. -/
theorem sub_eq_newtonLatticeMultiplicity_mul_den_of_isFiniteFace
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : R[X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) (q : ℝ) l u) :
    u - l = f.newtonLatticeMultiplicity v q * q.den := by
  rw [← count_newtonSlopes_of_isFiniteFace hface, newtonLatticeMultiplicity_mul_den hint f q]

/-- Under an integer-valued valuation, the left endpoint of any finite face of $\mathcal{N}_v(f)$
has an integer height. -/
theorem exists_int_newtonPolygon_left_of_isFiniteFace
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : R[X]} {σ : ℝ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) σ l u) :
    ∃ c₀ : ℤ, f.newtonPolygon v l = ((c₀ : ℝ) : WithTop ℝ) := by
  have hl := (f.isLowerConvexEnvelope_newtonPolygon v).eq_left_of_isFiniteFace hface
  exact hl ▸ coeff_int_of_ne_top hint f l (hl ▸ hface.left_ne_top)

/-- **Primitive lattice points along a rational-slope finite face.** When $v$ takes integer values
on nonzero elements and $[l, u]$ is the finite face of $\mathcal{N}_v(f)$ of rational slope $q$,
for every $0 \le j \le m_{v, q}(f)$ we have
$\mathcal{N}_v(f)(l + j\,\mathrm{den}(q)) = \mathcal{N}_v(f)(l) + j\,\mathrm{num}(q)$. -/
theorem newtonPolygon_add_mul_den_of_isFiniteFace
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f : R[X]} {q : ℚ} {l u : ℕ}
    (hface : IsFiniteFace (f.newtonPolygon v) (q : ℝ) l u)
    {j : ℕ} (hj : j ≤ f.newtonLatticeMultiplicity v q) :
    f.newtonPolygon v (l + j * q.den) =
      (((f.newtonPolygon v l).untop₀ + j * q.num : ℝ) : WithTop ℝ) := by
  have hle : j * q.den ≤ u - l :=
    sub_eq_newtonLatticeMultiplicity_mul_den_of_isFiniteFace hint hface ▸
      Nat.mul_le_mul_right q.den hj
  have hdom_u : l + j * q.den ≤ u := by have := hface.left_le_right; omega
  have hfin : f.newtonPolygon v (l + j * q.den) ≠ ⊤ :=
    (f.isConvexSeq_newtonPolygon v).ne_top_of_le_of_le hface.left_ne_top hface.right_ne_top
      (Nat.le_add_right l _) hdom_u
  rw [eq_coe_add_sum_unitSlope hfin (Nat.le_add_right l _), WithTop.coe_eq_coe]
  have hsum : ∑ i ∈ Finset.Ico l (l + j * q.den), unitSlope (f.newtonPolygon v) i =
      ∑ _i ∈ Finset.Ico l (l + j * q.den), (q : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦
      hface.unitSlope_eq (Finset.mem_Ico.mp hi).1 ((Finset.mem_Ico.mp hi).2.trans_le hdom_u)
  have hq_eq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  rw [hsum, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_mul,
    mul_assoc, mul_comm (q.den : ℝ) (q : ℝ), hq_eq]

/-- **Dumas additivity of primitive lattice multiplicities.** When $v$ takes integer values on
nonzero elements and $f, g \in R[X]$ have nonempty Newton polygons,
$m_{v, q}(f g) = m_{v, q}(f) + m_{v, q}(g)$ for every $q \in \mathbb{Q}$. -/
theorem newtonLatticeMultiplicity_mul
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f g : R[X]} (hf : f.newtonPolygon v ≠ ⊤) (hg : g.newtonPolygon v ≠ ⊤) (q : ℚ) :
    (f * g).newtonLatticeMultiplicity v q =
      f.newtonLatticeMultiplicity v q + g.newtonLatticeMultiplicity v q := by
  apply Nat.eq_of_mul_eq_mul_right q.den_pos
  rw [add_mul, newtonLatticeMultiplicity_mul_den hint, newtonLatticeMultiplicity_mul_den hint,
    newtonLatticeMultiplicity_mul_den hint, newtonSlopes_mul f g v hf hg, Multiset.count_add]

private theorem toFinset_newtonSlopes_eq_image_ratNewtonSlopes [DecidableEq ℝ]
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ)) (g : R[X]) :
    (g.newtonSlopes v).toFinset = (g.ratNewtonSlopes v).image ((↑) : ℚ → ℝ) := by
  ext s
  simp only [Multiset.mem_toFinset, Finset.mem_image, mem_ratNewtonSlopes_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨q, hq, hqs⟩ ↦ hqs ▸ hq⟩
  obtain ⟨q, hq⟩ := exists_rat_eq_of_mem_newtonSlopes hint hs
  exact ⟨q, hq.symm ▸ hs, hq⟩

private theorem multiset_sum_eq_sum_toFinset_count [DecidableEq ℝ] (s : Multiset ℝ) :
    s.sum = ∑ x ∈ s.toFinset, s.count x • x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases hat : a ∈ t.toFinset
    · have h1 := Finset.add_sum_erase t.toFinset (fun x : ℝ ↦ t.count x • x) hat
      have h2 := Finset.add_sum_erase t.toFinset (fun x : ℝ ↦ (a ::ₘ t).count x • x) hat
      rw [Finset.insert_eq_of_mem hat, ← h1, ← h2, Multiset.count_cons_self, succ_nsmul',
        ← add_assoc]
      congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
    · rw [Finset.sum_insert hat, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using hat), zero_add, one_smul]
      congr 1
      exact Finset.sum_congr rfl fun x hx ↦ by
        have hxa : x ≠ a := by rintro rfl; exact hat hx
        rw [Multiset.count_cons_of_ne hxa]

/-- **Dumas's factor-degree decomposition.** When $v$ takes integer values on nonzero elements,
$f(0) \neq 0$, and $g \mid f$ in $R[X]$, the natural degree of $g$ decomposes over the rational
Newton slopes of $f$ as
$\deg_{\mathrm{nat}}(g) = \sum_{q \in Q(f)} m_{v, q}(g)\,\mathrm{den}(q)$. -/
theorem natDegree_eq_sum_newtonLatticeMultiplicity_mul_den_of_dvd
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f g : R[X]} (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) :
    g.natDegree = ∑ q ∈ f.ratNewtonSlopes v, g.newtonLatticeMultiplicity v q * q.den := by
  classical
  have hv := AddValuation.eq_zero_of_eq_top_of_forall_ne_zero hint
  have hg0 : g.coeff 0 ≠ 0 := (ne_zero_and_coeff_zero_ne_zero_of_dvd hf0 hgf).2
  have hf_ne : f ≠ 0 := fun h0 ↦ hf0 (by rw [h0, coeff_zero])
  have hsub : g.ratNewtonSlopes v ⊆ f.ratNewtonSlopes v :=
    ratNewtonSlopes_subset_of_dvd (newtonPolygon_ne_top_of_ne_zero hv hf_ne) hgf
  have hcard : (g.newtonSlopes v).card = g.natDegree := by
    rw [card_newtonSlopes g v hv, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg0,
      Nat.sub_zero]
  rw [← hcard, ← Multiset.toFinset_sum_count_eq (g.newtonSlopes v),
    toFinset_newtonSlopes_eq_image_ratNewtonSlopes hint g,
    Finset.sum_image (fun q₁ _ q₂ _ h ↦ Rat.cast_injective h)]
  calc ∑ q ∈ g.ratNewtonSlopes v, (g.newtonSlopes v).count (q : ℝ)
      = ∑ q ∈ f.ratNewtonSlopes v, (g.newtonSlopes v).count (q : ℝ) :=
        Finset.sum_subset hsub fun q _ hnot ↦
          Multiset.count_eq_zero.mpr (mt mem_ratNewtonSlopes_iff.mpr hnot)
    _ = ∑ q ∈ f.ratNewtonSlopes v, g.newtonLatticeMultiplicity v q * q.den :=
        Finset.sum_congr rfl fun q _ ↦ (newtonLatticeMultiplicity_mul_den hint g q).symm

/-- **Dumas's factor-height decomposition.** When $v$ takes integer values on nonzero elements,
$f(0) \neq 0$, and $g \mid f$ in $R[X]$, the endpoint valuation difference of $g$ decomposes over
the rational Newton slopes of $f$ as
$(v(\mathrm{lc}(g)))_{\mathbb{R}} - (v(g(0)))_{\mathbb{R}} =
\sum_{q \in Q(f)} m_{v, q}(g)\,\mathrm{num}(q)$. -/
theorem untop₀_leadingCoeff_sub_coeff_zero_eq_sum_of_dvd
    (hint : ∀ x, x ≠ 0 → ∃ n : ℤ, v x = ((n : ℝ) : WithTop ℝ))
    {f g : R[X]} (hf0 : f.coeff 0 ≠ 0) (hgf : g ∣ f) :
    (v g.leadingCoeff).untop₀ - (v (g.coeff 0)).untop₀ =
      ∑ q ∈ f.ratNewtonSlopes v, (g.newtonLatticeMultiplicity v q : ℝ) * q.num := by
  classical
  have hv := AddValuation.eq_zero_of_eq_top_of_forall_ne_zero hint
  have hg0 : g.coeff 0 ≠ 0 := (ne_zero_and_coeff_zero_ne_zero_of_dvd hf0 hgf).2
  have hf_ne : f ≠ 0 := fun h0 ↦ hf0 (by rw [h0, coeff_zero])
  have hsub : g.ratNewtonSlopes v ⊆ f.ratNewtonSlopes v :=
    ratNewtonSlopes_subset_of_dvd (newtonPolygon_ne_top_of_ne_zero hv hf_ne) hgf
  have htr : g.trailingCoeff = g.coeff 0 := by
    rw [trailingCoeff, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hg0]
  rw [← htr, ← sum_newtonSlopes g v hv, multiset_sum_eq_sum_toFinset_count (g.newtonSlopes v),
    toFinset_newtonSlopes_eq_image_ratNewtonSlopes hint g,
    Finset.sum_image (fun q₁ _ q₂ _ h ↦ Rat.cast_injective h)]
  calc ∑ q ∈ g.ratNewtonSlopes v, (g.newtonSlopes v).count (q : ℝ) • (q : ℝ)
      = ∑ q ∈ f.ratNewtonSlopes v, (g.newtonSlopes v).count (q : ℝ) • (q : ℝ) :=
        Finset.sum_subset hsub fun q _ hnot ↦ by
          rw [Multiset.count_eq_zero.mpr (mt mem_ratNewtonSlopes_iff.mpr hnot), zero_smul]
    _ = ∑ q ∈ f.ratNewtonSlopes v, (g.newtonLatticeMultiplicity v q : ℝ) * q.num := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hq_eq : (q.den : ℝ) * (q : ℝ) = q.num := by
          rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
        rw [← newtonLatticeMultiplicity_mul_den hint g q, nsmul_eq_mul, Nat.cast_mul,
          mul_assoc, hq_eq]

end IntegralValuation

end LatticeMultiplicity

/-! ### 4. Concrete $p$-adic witnesses over $\mathbb{Q}_p$ -/

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

private theorem padicRealValuation_inv_p :
    padicRealValuation p (p : ℚ_[p])⁻¹ = ((-1 : ℝ) : WithTop ℝ) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmul : padicRealValuation p (p : ℚ_[p]) + padicRealValuation p (p : ℚ_[p])⁻¹ = 0 := by
    rw [← (padicRealValuation p).map_mul, mul_inv_cancel₀ hp_ne, (padicRealValuation p).map_one]
  rw [padicRealValuation_p] at hmul
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp
    ((padicRealValuation p).ne_top_iff.mpr (inv_ne_zero hp_ne))
  rw [← hr, ← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul
  rw [← hr, WithTop.coe_eq_coe]
  linarith

private theorem newtonSlopes_X_sq_sub_p_padicRealValuation :
    ((X ^ 2 - C (p : ℚ_[p])).newtonSlopes (padicRealValuation p)) =
      Multiset.replicate 2 (-(1 / 2 : ℝ)) := by
  have hdeg : (X ^ 2 - C (p : ℚ_[p])).natDegree = 2 := by compute_degree!
  have hlead : padicRealValuation p (X ^ 2 - C (p : ℚ_[p])).leadingCoeff = 0 := by
    rw [leadingCoeff, hdeg]; simp [coeff_X_pow]
  have h0 : padicRealValuation p ((X ^ 2 - C (p : ℚ_[p])).coeff 0) = 1 := by simp [coeff_X_pow]
  have hmem : ∀ n, 0 < n → n < (X ^ 2 - C (p : ℚ_[p])).natDegree →
      1 ≤ padicRealValuation p ((X ^ 2 - C (p : ℚ_[p])).coeff n) := by
    intro n hn0 hnd
    obtain rfl : n = 1 := by rw [hdeg] at hnd; omega
    simp [coeff_X_pow]
  rw [newtonSlopes_eq_replicate_of_eisenstein hlead h0 hmem, hdeg]
  norm_num

/-- **Positive Rouché stability witness over $\mathbb{Q}_p$.** Perturbing the Eisenstein quadratic
$X^2 - p \in \mathbb{Q}_p[X]$ by $p^2 X$ strictly lies above the Newton polygon segment joining
$(0, 1)$ to $(2, 0)$ (which has height $1/2 < 2$ at index $1$), leaving both the Newton polygon and
the finite slope multiset $\{-1/2, -1/2\}$ invariant. -/
theorem newtonSlopes_X_sq_sub_p_add_p_sq_mul_X_padicRealValuation :
    (((X ^ 2 - C (p : ℚ_[p])) + C ((p : ℚ_[p]) ^ 2) * X).newtonSlopes (padicRealValuation p)) =
      Multiset.replicate 2 (-(1 / 2 : ℝ)) := by
  let v := padicRealValuation p
  have h0 : v ((X ^ 2 - C (p : ℚ_[p])).coeff 0) = 1 := by simp [v, coeff_X_pow]
  have h2 : v ((X ^ 2 - C (p : ℚ_[p])).coeff 2) = 0 := by simp [v, coeff_X_pow]
  have hline : (fun n : ℕ ↦ ((1 + -(1 / 2 : ℝ) * (n : ℝ) : ℝ) : WithTop ℝ)) ≤
      (X ^ 2 - C (p : ℚ_[p])).newtonPolygon v := by
    refine le_newtonPolygon (isConvexSeq_affine 1 (-(1 / 2 : ℝ))) fun n ↦ ?_
    rcases n with _ | _ | _ | n
    · rw [h0]; norm_num
    · simp [coeff_X_pow]
    · rw [h2]; norm_num
    · simp [coeff_X_pow]
  have hdeg : (X ^ 2 - C (p : ℚ_[p])).natDegree = 2 := by compute_degree!
  have hN1 : (X ^ 2 - C (p : ℚ_[p])).newtonPolygon v 1 = ((1 / 2 : ℝ) : WithTop ℝ) := by
    have hleft : (X ^ 2 - C (p : ℚ_[p])).newtonPolygon v 0 =
        ((1 + -(1 / 2 : ℝ) * (0 : ℕ) : ℝ) : WithTop ℝ) := by
      rw [newtonPolygon_apply_zero, h0]; norm_num
    have hright : (X ^ 2 - C (p : ℚ_[p])).newtonPolygon v 2 =
        ((1 + -(1 / 2 : ℝ) * (2 : ℕ) : ℝ) : WithTop ℝ) := by
      rw [newtonPolygon_eq_of_natDegree_le _ _ hdeg.le, h2]; norm_num
    have hmid := ((X ^ 2 - C (p : ℚ_[p])).isConvexSeq_newtonPolygon v).eq_affine_of_affine_le
      hleft hright (by omega : 0 ≤ 1) (by omega : 1 ≤ 2) (hline 1)
    rw [hmid, WithTop.coe_eq_coe]; norm_num
  have hstab :
      (((X ^ 2 - C (p : ℚ_[p])) + C ((p : ℚ_[p]) ^ 2) * X).newtonSlopes v) =
        ((X ^ 2 - C (p : ℚ_[p])).newtonSlopes v) := by
    refine newtonSlopes_add_eq_left_of_lt (fun n hne ↦ ?_) (fun n htop ↦ ?_)
    · have hn_le : n ≤ 2 := le_of_not_gt fun hgt ↦
        hne (newtonPolygon_eq_top_of_natDegree_lt _ v (by rw [hdeg]; exact hgt))
      rcases n with _ | _ | n
      · rw [coeff_C_mul, coeff_X, ite_eq_right zero_ne_one, mul_zero, v.map_zero]
        exact lt_top_iff_ne_top.mpr hne
      · rw [hN1, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one, v.map_pow]
        have hpv : v (p : ℚ_[p]) = ((1 : ℝ) : WithTop ℝ) := padicRealValuation_p
        rw [hpv, ← WithTop.coe_nsmul, WithTop.coe_lt_coe]; norm_num
      · obtain rfl : n = 0 := by omega
        rw [coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero, v.map_zero]
        exact lt_top_iff_ne_top.mpr hne
    · have hn1 : n ≠ 1 := fun h ↦ WithTop.coe_ne_top (hN1.symm.trans (h ▸ htop))
      rw [coeff_C_mul, coeff_X, ite_eq_right hn1, mul_zero, v.map_zero]
  rw [hstab, newtonSlopes_X_sq_sub_p_padicRealValuation p]

/-- **Irreducibility witness via Rouché stability and Dumas's criterion over $\mathbb{Q}_p$.** The
perturbed quadratic $X^2 - p + p^2 X \in \mathbb{Q}_p[X]$ is irreducible over $\mathbb{Q}_p$. -/
theorem irreducible_X_sq_sub_p_add_p_sq_mul_X_padic :
    Irreducible ((X ^ 2 - C (p : ℚ_[p])) + C ((p : ℚ_[p]) ^ 2) * X) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc0 : (((X ^ 2 - C (p : ℚ_[p])) + C ((p : ℚ_[p]) ^ 2) * X).coeff 0) ≠ 0 := by
    simpa [coeff_X_pow] using hp_ne
  have hdeg : ((X ^ 2 - C (p : ℚ_[p])) + C ((p : ℚ_[p]) ^ 2) * X).natDegree = 2 := by
    have hlt : (C ((p : ℚ_[p]) ^ 2) * X).natDegree < (X ^ 2 - C (p : ℚ_[p])).natDegree := by
      have hd1 : (X ^ 2 - C (p : ℚ_[p])).natDegree = 2 := by compute_degree!
      have hd2 : (C ((p : ℚ_[p]) ^ 2) * X).natDegree ≤ 1 := by compute_degree!
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt]; compute_degree!
  refine irreducible_of_forall_mem_newtonSlopes_eq
    (fun x hx ↦ exists_int_padicRealValuation hx) hc0 (q := -1 / 2) (fun m hm ↦ ?_)
    (by rw [hdeg]; norm_num)
  rw [newtonSlopes_X_sq_sub_p_add_p_sq_mul_X_padicRealValuation p] at hm
  rw [Multiset.eq_of_mem_replicate hm]; norm_num

private theorem newtonSlopes_quadratic_of_heights {R : Type*} [Ring R]
    {v : AddValuation R (WithTop ℝ)} {P : R[X]} {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (h0 : v (P.coeff 0) = 0) (h1 : v (P.coeff 1) = (s₀ : WithTop ℝ))
    (h2 : v (P.coeff 2) = ((s₀ + s₁ : ℝ) : WithTop ℝ)) (hgt : ∀ n, 2 < n → P.coeff n = 0) :
    P.newtonSlopes v = {s₀, s₁} := by
  let d : FiniteSlopeData ℝ :=
    ⟨0, 0, 2, ![s₀, s₁], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [hs] at hij ⊢⟩
  have hd : d.heights = P.newtonPolygon v := by
    have ha : (fun n ↦ v (P.coeff n)) = d.heights := by
      funext n; rcases n with _ | _ | _ | n
      · simp [d, FiniteSlopeData.heights_def, h0, prefixSum_zero]
      · simp [d, FiniteSlopeData.heights_def, h1, prefixSum_succ, prefixSum_zero]
      · simp [d, FiniteSlopeData.heights_def, h2, prefixSum_succ, prefixSum_zero]
      · rw [hgt (n + 3) (by omega), v.map_zero]; simp [d, FiniteSlopeData.heights_def]
    rw [newtonPolygon_def, ha, d.isConvexSeq_heights.lowerConvexEnvelope_eq]
  rw [newtonSlopes_eq_slopeMultiset hd, FiniteSlopeData.slopeMultiset_def]
  have hlist : List.ofFn d.slope = [s₀, s₁] := by simp [d, List.ofFn_succ]
  rw [hlist]; rfl

/-- **Negative contrast for Rouché stability over $\mathbb{Q}_p$.** Unlike perturbations strictly
above $\mathcal{N}_{v_p}(1 + X^2)$, adding the low-valuation linear term $p^{-1} X$ dips below the
horizontal segment $[0, 2] \times \{0\}$ to $(1, -1)$, changing the finite slope multiset of
$1 + X^2$ from $\{0, 0\}$ to $\{-1, 1\}$. -/
theorem newtonSlopes_one_add_X_sq_ne_add_inv_p_mul_X_padicRealValuation :
    ((1 + X ^ 2 : ℚ_[p][X]).newtonSlopes (padicRealValuation p)) = {0, 0} ∧
      (((1 + X ^ 2) + C (p : ℚ_[p])⁻¹ * X).newtonSlopes (padicRealValuation p)) = {-1, 1} ∧
      ((1 + X ^ 2 : ℚ_[p][X]).newtonSlopes (padicRealValuation p)) ≠
        (((1 + X ^ 2) + C (p : ℚ_[p])⁻¹ * X).newtonSlopes (padicRealValuation p)) := by
  have hc1_eq (n : ℕ) : (1 : ℚ_[p][X]).coeff n = if n = 0 then 1 else 0 := by rw [← C_1, coeff_C]
  have h1 : ((1 + X ^ 2 : ℚ_[p][X]).newtonSlopes (padicRealValuation p)) = {0, 0} := by
    have hstab : ((1 + X ^ 2 + X : ℚ_[p][X]).newtonSlopes (padicRealValuation p)) =
        ((1 + X ^ 2 : ℚ_[p][X]).newtonSlopes (padicRealValuation p)) := by
      refine newtonSlopes_add_eq_left (fun n ↦ ?_) (fun n hcon hne ↦ ?_)
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [coeff_X, ite_eq_left rfl, (padicRealValuation p).map_one]
          have hd2 : (1 + X ^ 2 : ℚ_[p][X]).natDegree ≤ 2 := by compute_degree!
          refine (((1 + X ^ 2 : ℚ_[p][X]).isConvexSeq_newtonPolygon (padicRealValuation p)).le_max
            (by omega : 0 ≤ 1) (by omega : 1 ≤ 2)).trans ?_
          rw [newtonPolygon_apply_zero, newtonPolygon_eq_of_natDegree_le _ _ hd2, coeff_add,
            coeff_add, hc1_eq 0, hc1_eq 2, coeff_X_pow, coeff_X_pow]; simp
        · rw [coeff_X, ite_eq_right hn1, (padicRealValuation p).map_zero]; exact le_top
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [coeff_add, hc1_eq 1, coeff_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
            add_zero, (padicRealValuation p).map_zero] at hcon
          exact (hne hcon).elim
        · rw [coeff_X, ite_eq_right hn1, (padicRealValuation p).map_zero, ← hcon]
          exact lt_top_iff_ne_top.mpr hne
    rw [← hstab]
    exact newtonSlopes_quadratic_of_heights le_rfl
      (by rw [coeff_add, coeff_add, hc1_eq 0, coeff_X_pow, coeff_X]; simp)
      (by rw [coeff_add, coeff_add, hc1_eq 1, coeff_X_pow, coeff_X]; simp)
      (by rw [coeff_add, coeff_add, hc1_eq 2, coeff_X_pow, coeff_X]; simp)
      (fun n hn ↦ by
        rw [coeff_add, coeff_add, hc1_eq n, ite_eq_right (by omega), coeff_X_pow,
          ite_eq_right hn.ne', coeff_X, ite_eq_right (by omega), add_zero, add_zero])
  have h2 : (((1 + X ^ 2) + C (p : ℚ_[p])⁻¹ * X).newtonSlopes (padicRealValuation p)) =
      {-1, 1} :=
    newtonSlopes_quadratic_of_heights (by norm_num)
      (by rw [coeff_add, coeff_add, hc1_eq 0, coeff_X_pow, coeff_C_mul, coeff_X]; simp)
      (by rw [coeff_add, coeff_add, hc1_eq 1, coeff_X_pow, coeff_C_mul, coeff_X]
          simp [padicRealValuation_inv_p p])
      (by rw [coeff_add, coeff_add, hc1_eq 2, coeff_X_pow, coeff_C_mul, coeff_X]; simp)
      (fun n hn ↦ by
        rw [coeff_add, coeff_add, hc1_eq n, ite_eq_right (by omega), coeff_X_pow,
          ite_eq_right hn.ne', coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero, add_zero,
          add_zero])
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have hmem : (0 : ℝ) ∈ (-1 ::ₘ ({1} : Multiset ℝ)) := by
    change (0 : ℝ) ∈ ({-1, 1} : Multiset ℝ)
    exact heq ▸ Multiset.mem_cons_self 0 {0}
  rw [Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h0 | h0 <;> norm_num at h0

/-- **Positive witness for `Polynomial.newtonLatticeMultiplicity`.** Over $\mathbb{Q}_p$, the
Eisenstein quadratic $X^2 - p$ has primitive lattice multiplicity $1$ at slope
$-1/2 \in \mathbb{Q}$ (two unit edges of slope $-1/2$ grouped into a single primitive step of
denominator $2$). -/
theorem newtonLatticeMultiplicity_X_sq_sub_p_padicRealValuation_neg_half :
    (X ^ 2 - C (p : ℚ_[p])).newtonLatticeMultiplicity (padicRealValuation p) (-1 / 2) = 1 := by
  have hden : (-1 / 2 : ℚ).den = 2 := by norm_num
  have hcast : ((-1 / 2 : ℚ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
  rw [newtonLatticeMultiplicity_def, hden, hcast, newtonSlopes_X_sq_sub_p_padicRealValuation p,
    Multiset.count_replicate_self]

/-- **Zero witness for `Polynomial.newtonLatticeMultiplicity`.** Over $\mathbb{Q}_p$, the
Eisenstein quadratic $X^2 - p$ has primitive lattice multiplicity $0$ at slope
$0 \in \mathbb{Q}$. -/
theorem newtonLatticeMultiplicity_X_sq_sub_p_padicRealValuation_zero :
    (X ^ 2 - C (p : ℚ_[p])).newtonLatticeMultiplicity (padicRealValuation p) 0 = 0 := by
  have hnot : (0 : ℝ) ∉ Multiset.replicate 2 (-(1 / 2 : ℝ)) := fun h ↦ by
    have heq := Multiset.eq_of_mem_replicate h
    norm_num at heq
  rw [newtonLatticeMultiplicity_def, Rat.cast_zero, newtonSlopes_X_sq_sub_p_padicRealValuation p,
    Multiset.count_eq_zero.mpr hnot, Nat.zero_div]

/-- **Concrete `Polynomial.ratNewtonSlopes` witness over $\mathbb{Q}_p$.** The rational Newton
slope set of $X^2 - p \in \mathbb{Q}_p[X]$ is the singleton $\{-1/2\}$. -/
theorem ratNewtonSlopes_X_sq_sub_p_padicRealValuation :
    (X ^ 2 - C (p : ℚ_[p])).ratNewtonSlopes (padicRealValuation p) = {-1 / 2} := by
  ext q
  rw [mem_ratNewtonSlopes_iff, newtonSlopes_X_sq_sub_p_padicRealValuation p,
    Multiset.mem_replicate, Finset.mem_singleton]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]
  exact ⟨fun hq ↦ Rat.cast_injective (α := ℝ) (by rw [hq]; norm_num),
    fun hq ↦ by subst hq; norm_num⟩

end PadicWitnesses

end Polynomial
