module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import TauCeti.FieldTheory.RatFunc.NumDenom

import TauCeti.FieldTheory.RatFunc.Map

/-!
# Normalized Fraction Degrees and Constant-Field Descent in `RatFunc`

This module develops normalized fraction formulas, degree bounds and strict degree drops under
cancellation, simple-extension degree formulas in $K(X)$, subfield and prime-subfield descent for
rational functions via coefficient-field homomorphisms (`RatFunc.num_mapRingHom` and
`RatFunc.denom_mapRingHom`), and non-triviality and sharpness witnesses over $\mathbb{Q}$ and
$\mathbb{F}_4$.

Divisibility of the reduced numerator and denominator by unreduced fraction representatives
(`RatFunc.denom_div_dvd` and `RatFunc.num_div_dvd`) is reused directly from
`Mathlib.FieldTheory.RatFunc.Basic`.

## Main declarations

- `RatFunc.natDegree_denom_div_le`, `RatFunc.natDegree_num_div_le`: unconditional degree bounds
  for reduced denominator and numerator of $g / h$.
- `RatFunc.denom_div_eq_of_isCoprime`, `RatFunc.num_div_eq_of_isCoprime`,
  `RatFunc.natDegree_denom_div_of_isCoprime`, `RatFunc.natDegree_num_div_of_isCoprime`: exact
  monic normalization and degrees when $g$ and $h \neq 0$ are coprime.
- `RatFunc.natDegree_denom_div_lt_of_not_isCoprime`,
  `RatFunc.natDegree_num_div_lt_of_not_isCoprime`: strict degree drops when $g$ and $h$ share a
  non-unit factor.
- `RatFunc.div_ne_C_of_lt`, `RatFunc.div_ne_C_of_natDegree_ne`, `RatFunc.div_ne_C_of_isCoprime`:
  non-constancy criteria for rational functions $g / h \in K(X)$.
- `RatFunc.finrank_adjoin_div_eq_max_natDegree`, `RatFunc.finrank_adjoin_div_pos_of_isCoprime`,
  `RatFunc.finiteDimensional_adjoin_div_of_isCoprime`,
  `RatFunc.finrank_adjoin_div_le_max_natDegree`,
  `RatFunc.finrank_adjoin_div_lt_max_natDegree_of_not_isCoprime`,
  `RatFunc.finrank_adjoin_div_pos_of_lt`, `RatFunc.finrank_adjoin_div_le_natDegree_of_lt`,
  `RatFunc.finrank_adjoin_div_pos_of_ne_natDegree`: degree $[K(X) : K(g/h)]$ and finiteness
  theorems.
- `RatFunc.mem_subfield_closure_insert_X_iff`, `RatFunc.mem_subfield_closure_X_iff`,
  `RatFunc.C_mem_subfield_closure_X_iff`, `RatFunc.image_C_subset_subfield_closure_X_iff`,
  `RatFunc.algebraMap_map_intCast_mem_subfield_closure_X`: subfield and prime-subfield descent
  characterizations for $K(X)$ via `RatFunc.num_mapRingHom` and `RatFunc.denom_mapRingHom`.
- `RatFunc.finrank_adjoin_X_add_one_div_X_rat`,
  `RatFunc.finrank_adjoin_X_sq_sub_one_div_X_sq_sub_X_rat`, `RatFunc.zero_div_X_sharpness_rat`,
  `RatFunc.exists_C_notMem_subfield_closure_X_galoisField`: non-triviality and hypothesis-sharpness
  witnesses over $\mathbb{Q}$ and $\mathbb{F}_4$.
-/

@[expose] public section

open scoped Polynomial nonZeroDivisors IntermediateField

namespace RatFunc

section FractionDegree

variable {K : Type*} [Field K]

/-- Unconditional upper bound on the degree of the reduced denominator of $g / h$ in $K(X)$
(holding also at $h = 0$ where $g / 0 = 0$ has denominator $1$). -/
theorem natDegree_denom_div_le (g h : K[X]) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).denom.natDegree ≤
      h.natDegree := by
  by_cases hh : h = 0
  · subst hh
    simp
  · exact Polynomial.natDegree_le_of_dvd (denom_div_dvd g h) hh

/-- Unconditional upper bound on the degree of the reduced numerator of $g / h$ in $K(X)$
(holding also at $h = 0$ and $g = 0$ where $g / h = 0$ has numerator $0$). -/
theorem natDegree_num_div_le (g h : K[X]) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).num.natDegree ≤
      g.natDegree := by
  by_cases hh : h = 0
  · subst hh
    simp
  · by_cases hg : g = 0
    · subst hg
      simp
    · exact Polynomial.natDegree_le_of_dvd (num_div_dvd g hh) hg

private lemma num_and_denom_div_eq_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h)
    (hh : h ≠ 0) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).num =
        Polynomial.C h.leadingCoeff⁻¹ * g ∧
      (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).denom =
        Polynomial.C h.leadingCoeff⁻¹ * h := by
  have hlc : h.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh)
  have hu : IsUnit (Polynomial.C h.leadingCoeff⁻¹) := hlc.isUnit.map Polynomial.C
  have hcop' :
      IsCoprime (Polynomial.C h.leadingCoeff⁻¹ * g) (Polynomial.C h.leadingCoeff⁻¹ * h) :=
    (isCoprime_mul_unit_left hu g h).2 hcop
  have hmon : (Polynomial.C h.leadingCoeff⁻¹ * h).Monic := by
    rw [mul_comm]
    exact Polynomial.monic_mul_leadingCoeff_inv hh
  refine (TauCeti.RatFunc.num_eq_and_denom_eq_iff_eq_div hcop' hmon).2 ?_
  rw [map_mul, map_mul, mul_div_mul_left _ _ (algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hlc))]

/-- Exact reduced monic denominator of $g / h$ when $g$ and $h \neq 0$ are coprime. -/
theorem denom_div_eq_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).denom =
      Polynomial.C h.leadingCoeff⁻¹ * h :=
  (num_and_denom_div_eq_of_isCoprime hcop hh).2

/-- Exact reduced numerator of $g / h$ when $g$ and $h \neq 0$ are coprime. -/
theorem num_div_eq_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).num =
      Polynomial.C h.leadingCoeff⁻¹ * g :=
  (num_and_denom_div_eq_of_isCoprime hcop hh).1

/-- Exact degree of the reduced denominator of $g / h$ when $g$ and $h \neq 0$ are coprime. -/
theorem natDegree_denom_div_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).denom.natDegree =
      h.natDegree := by
  rw [denom_div_eq_of_isCoprime hcop hh,
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh))]

/-- Exact degree of the reduced numerator of $g / h$ when $g$ and $h \neq 0$ are coprime. -/
theorem natDegree_num_div_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).num.natDegree =
      g.natDegree := by
  rw [num_div_eq_of_isCoprime hcop hh,
    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hh))]

private lemma isUnit_of_mul_eq_of_natDegree_eq {a d : K[X]} (ha : a ≠ 0) (had : a * d ≠ 0)
    (hdeg : a.natDegree = (a * d).natDegree) : IsUnit d := by
  have hd : d ≠ 0 := right_ne_zero_of_mul had
  have hd0 : d.natDegree = 0 := by
    rw [Polynomial.natDegree_mul ha hd] at hdeg
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd0]
  have hc0 : d.coeff 0 ≠ 0 := by
    intro h0
    apply hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, h0, map_zero]
  exact hc0.isUnit.map Polynomial.C

private lemma isCoprime_of_mul_unit_right {a b d : K[X]} (hab : IsCoprime a b) (hd : IsUnit d) :
    IsCoprime (a * d) (b * d) := by
  rw [mul_comm a d, mul_comm b d]
  exact (isCoprime_mul_unit_left hd a b).2 hab

/-- When $g$ and $h \neq 0$ are not coprime, canceling a common non-unit divisor strictly drops
the denominator degree. -/
theorem natDegree_denom_div_lt_of_not_isCoprime {g h : K[X]} (hh : h ≠ 0)
    (hnc : ¬ IsCoprime g h) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).denom.natDegree <
      h.natDegree := by
  refine lt_of_le_of_ne (natDegree_denom_div_le g h) fun heq ↦ hnc ?_
  set z := algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h
  obtain ⟨d, hd⟩ := denom_div_dvd g h
  have hd_unit : IsUnit d := isUnit_of_mul_eq_of_natDegree_eq (denom_ne_zero z) (hd ▸ hh)
    (heq.trans (congrArg Polynomial.natDegree hd))
  have hcross : z.num * h = g * z.denom := (num_mul_eq_mul_denom_iff hh).mpr rfl
  have hg : g = z.num * d := by
    apply mul_right_cancel₀ (denom_ne_zero z)
    calc
      g * z.denom = z.num * (z.denom * d) := by rw [← hd, hcross]
      _ = z.num * d * z.denom := by ring
  rw [hg, hd]
  exact isCoprime_of_mul_unit_right (isCoprime_num_denom z) hd_unit

/-- When nonzero polynomials $g$ and $h$ are not coprime, canceling a common non-unit divisor
strictly drops the numerator degree. -/
theorem natDegree_num_div_lt_of_not_isCoprime {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0)
    (hnc : ¬ IsCoprime g h) :
    (algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h).num.natDegree <
      g.natDegree := by
  refine lt_of_le_of_ne (natDegree_num_div_le g h) fun heq ↦ hnc ?_
  set z := algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h
  obtain ⟨d, hd⟩ := num_div_dvd g hh
  have hz_ne : z ≠ 0 := div_ne_zero (algebraMap_ne_zero hg) (algebraMap_ne_zero hh)
  have hd_unit : IsUnit d := isUnit_of_mul_eq_of_natDegree_eq (num_ne_zero hz_ne) (hd ▸ hg)
    (heq.trans (congrArg Polynomial.natDegree hd))
  have hcross : z.num * h = g * z.denom := (num_mul_eq_mul_denom_iff hh).mpr rfl
  have hh_eq : h = z.denom * d := by
    apply mul_left_cancel₀ (num_ne_zero hz_ne)
    calc
      z.num * h = (z.num * d) * z.denom := by rw [hcross, hd]
      _ = z.num * (z.denom * d) := by ring
  have hcop_prod := isCoprime_of_mul_unit_right (isCoprime_num_denom z) hd_unit
  rwa [← hd, ← hh_eq] at hcop_prod

/-- A quotient $g / h$ of nonzero polynomials of distinct degrees is never a constant in $K$. -/
theorem div_ne_C_of_natDegree_ne {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0)
    (hdeg : g.natDegree ≠ h.natDegree) :
    ¬ ∃ c : K, algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h = C c := by
  rintro ⟨c, hc⟩
  have hmul : algebraMap K[X] (RatFunc K) g =
      algebraMap K[X] (RatFunc K) (Polynomial.C c * h) := by
    rw [map_mul, algebraMap_C, ← (div_eq_iff (algebraMap_ne_zero hh)).mp hc]
  have hpoly : g = Polynomial.C c * h := algebraMap_injective K hmul
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hpoly
    exact hg hpoly
  exact hdeg (by rw [hpoly, Polynomial.natDegree_C_mul hc0])

/-- If $h \neq 0$ and $\deg(h) < \deg(g)$, then $g / h \in K(X)$ is non-constant. -/
theorem div_ne_C_of_lt {g h : K[X]} (hh : h ≠ 0) (hlt : h.natDegree < g.natDegree) :
    ¬ ∃ c : K, algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h = C c :=
  div_ne_C_of_natDegree_ne (Polynomial.ne_zero_of_natDegree_gt hlt) hh hlt.ne'

/-- A quotient $g / h$ of coprime polynomials with $h \neq 0$ and $\max(\deg g, \deg h) > 0$
is non-constant. -/
theorem div_ne_C_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0)
    (hmax : 0 < max g.natDegree h.natDegree) :
    ¬ ∃ c : K, algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h = C c := by
  intro hC
  obtain ⟨hnum, hden⟩ := (eq_C_iff _).mp hC
  rw [natDegree_num_div_of_isCoprime hcop hh] at hnum
  rw [natDegree_denom_div_of_isCoprime hcop hh] at hden
  omega

/-- For coprime polynomials $g, h \in K[X]$ with $h \neq 0$, the extension degree
$[K(X) : K(g/h)]$ equals $\max(\deg g, \deg h)$ (both sides equal $0$ when $\max(\deg g, \deg h)
= 0$, where $K(X) / K$ has infinite dimension). -/
theorem finrank_adjoin_div_eq_max_natDegree {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) = max g.natDegree h.natDegree := by
  rw [finrank_eq_max_natDegree, natDegree_num_div_of_isCoprime hcop hh,
    natDegree_denom_div_of_isCoprime hcop hh]

private lemma finrank_adjoin_pos_of_ne_C {f : RatFunc K} (hf : ¬ ∃ c : K, f = C c) :
    0 < Module.finrank K⟮f⟯ (RatFunc K) := by
  rw [finrank_eq_max_natDegree]
  by_contra! hle
  have hzero : f.num.natDegree = 0 ∧ f.denom.natDegree = 0 := by omega
  exact hf ((eq_C_iff f).mpr hzero)

/-- When $g, h \in K[X]$ are coprime with $h \neq 0$ and $\max(\deg g, \deg h) > 0$, the extension
degree $[K(X) : K(g/h)]$ is strictly positive. -/
theorem finrank_adjoin_div_pos_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0)
    (hmax : 0 < max g.natDegree h.natDegree) :
    0 < Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) :=
  finrank_adjoin_pos_of_ne_C (div_ne_C_of_isCoprime hcop hh hmax)

/-- When $g, h \in K[X]$ are coprime with $h \neq 0$ and $\max(\deg g, \deg h) > 0$, $K(X)$ is
finite-dimensional over $K(g/h)$. -/
theorem finiteDimensional_adjoin_div_of_isCoprime {g h : K[X]} (hcop : IsCoprime g h) (hh : h ≠ 0)
    (hmax : 0 < max g.natDegree h.natDegree) :
    FiniteDimensional K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) :=
  Module.finite_of_finrank_pos (finrank_adjoin_div_pos_of_isCoprime hcop hh hmax)

/-- Unconditional upper bound $[K(X) : K(g/h)] \le \max(\deg g, \deg h)$. -/
theorem finrank_adjoin_div_le_max_natDegree (g h : K[X]) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) ≤ max g.natDegree h.natDegree := by
  rw [finrank_eq_max_natDegree]
  exact max_le_max (natDegree_num_div_le g h) (natDegree_denom_div_le g h)

/-- When nonzero polynomials $g, h \in K[X]$ are not coprime, cancellation forces the strict
degree inequality $[K(X) : K(g/h)] < \max(\deg g, \deg h)$. -/
theorem finrank_adjoin_div_lt_max_natDegree_of_not_isCoprime {g h : K[X]} (hg : g ≠ 0)
    (hh : h ≠ 0) (hnc : ¬ IsCoprime g h) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) < max g.natDegree h.natDegree := by
  rw [finrank_eq_max_natDegree]
  exact max_lt_iff.mpr
    ⟨lt_of_lt_of_le (natDegree_num_div_lt_of_not_isCoprime hg hh hnc) (le_max_left _ _),
     lt_of_lt_of_le (natDegree_denom_div_lt_of_not_isCoprime hh hnc) (le_max_right _ _)⟩

/-- If $h \neq 0$ and $\deg(h) < \deg(g)$, then $[K(X) : K(g/h)] > 0$ (hence finite-dimensional). -/
theorem finrank_adjoin_div_pos_of_lt {g h : K[X]} (hh : h ≠ 0) (hlt : h.natDegree < g.natDegree) :
    0 < Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) :=
  finrank_adjoin_pos_of_ne_C (div_ne_C_of_lt hh hlt)

/-- If $\deg(h) < \deg(g)$, then $[K(X) : K(g/h)] \le \deg(g)$ (unconditionally in $h$). -/
theorem finrank_adjoin_div_le_natDegree_of_lt {g h : K[X]} (hlt : h.natDegree < g.natDegree) :
    Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) ≤ g.natDegree :=
  (finrank_adjoin_div_le_max_natDegree g h).trans_eq (max_eq_left hlt.le)

/-- If $g \neq 0$, $h \neq 0$, and $\deg(g) \neq \deg(h)$, then $[K(X) : K(g/h)] > 0$. -/
theorem finrank_adjoin_div_pos_of_ne_natDegree {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0)
    (hdeg : g.natDegree ≠ h.natDegree) :
    0 < Module.finrank K⟮algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) h⟯
      (RatFunc K) :=
  finrank_adjoin_pos_of_ne_C (div_ne_C_of_natDegree_ne hg hh hdeg)

end FractionDegree

section SubfieldDescent

variable {K : Type*} [Field K]

/-- Descent to a subfield of constants $S \le K$: a rational function $z \in K(X)$ lies in
$S(X) = \mathrm{closure}(\{X\} \cup C(S))$ if and only if all coefficients of its normalized
numerator and monic denominator lie in $S$. -/
theorem mem_subfield_closure_insert_X_iff (S : Subfield K) (z : RatFunc K) :
    z ∈ Subfield.closure (insert (X : RatFunc K) (C '' (S : Set K))) ↔
      (∀ n, z.num.coeff n ∈ S) ∧ (∀ n, z.denom.coeff n ∈ S) := by
  have hS : S[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom S.subtype) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ S.subtype_injective)
  let φ : RatFunc S →+* RatFunc K := mapRingHom (Polynomial.mapRingHom S.subtype) hS
  have hpoly_mem (p : S[X]) : algebraMap K[X] (RatFunc K) (p.map S.subtype) ∈
      Subfield.closure (insert (X : RatFunc K) (C '' (S : Set K))) := by
    rw [← aeval_X_left_eq_algebraMap, Polynomial.aeval_eq_sum_range]
    refine Subfield.sum_mem _ fun i _ ↦ ?_
    rw [Polynomial.coeff_map, Algebra.smul_def, algebraMap_eq_C]
    refine Subfield.mul_mem _ ?_
      (Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_insert _ _)) i)
    exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨S.subtype (p.coeff i),
      (p.coeff i).property,
      rfl⟩)
  have hclosure_eq : Subfield.closure (insert (X : RatFunc K) (C '' (S : Set K))) =
      φ.fieldRange := by
    refine le_antisymm (Subfield.closure_le.mpr ?_) ?_
    · rw [Set.insert_subset_iff]
      refine ⟨⟨X, ?_⟩, ?_⟩
      · change mapRingHom (Polynomial.mapRingHom S.subtype) hS X = X
        rw [← algebraMap_X, TauCeti.RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
          Polynomial.map_X, algebraMap_X]
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨C ⟨c, hc⟩, ?_⟩
        change mapRingHom (Polynomial.mapRingHom S.subtype) hS (C ⟨c, hc⟩) = C c
        rw [← algebraMap_C, TauCeti.RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Subfield.coe_subtype, algebraMap_C]
    · rintro _ ⟨w, rfl⟩
      rw [← num_div_denom w, map_div₀]
      refine Subfield.div_mem _ ?_ ?_
      · change mapRingHom (Polynomial.mapRingHom S.subtype) hS
            (algebraMap S[X] (RatFunc S) w.num) ∈ _
        rw [TauCeti.RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom]
        exact hpoly_mem w.num
      · change mapRingHom (Polynomial.mapRingHom S.subtype) hS
            (algebraMap S[X] (RatFunc S) w.denom) ∈ _
        rw [TauCeti.RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom]
        exact hpoly_mem w.denom
  rw [hclosure_eq, RingHom.mem_fieldRange]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · simp only [φ, num_mapRingHom, Polynomial.coeff_map, Subfield.coe_subtype]
      exact (w.num.coeff n).property
    · simp only [φ, denom_mapRingHom, Polynomial.coeff_map, Subfield.coe_subtype]
      exact (w.denom.coeff n).property
  · rintro ⟨hnum, hden⟩
    have hz_num : z.num ∈ Polynomial.lifts S.subtype :=
      (Polynomial.lifts_iff_coeff_lifts z.num).mpr fun n ↦
        Set.mem_range.mpr ⟨⟨z.num.coeff n, hnum n⟩, rfl⟩
    have hz_den : z.denom ∈ Polynomial.lifts S.subtype :=
      (Polynomial.lifts_iff_coeff_lifts z.denom).mpr fun n ↦
        Set.mem_range.mpr ⟨⟨z.denom.coeff n, hden n⟩, rfl⟩
    obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).mp hz_num
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hz_den
    refine ⟨algebraMap S[X] (RatFunc S) p / algebraMap S[X] (RatFunc S) q, ?_⟩
    simp only [φ, map_div₀, TauCeti.RatFunc.mapRingHom_algebraMap, Polynomial.coe_mapRingHom,
      hp, hq, num_div_denom]

/-- Prime-subfield descent in $K(X)$: $z \in K(X)$ lies in the subfield generated by $X$ over the
prime subfield $\bot \le K$ if and only if all coefficients of its normalized numerator and monic
denominator lie in $\bot$. -/
theorem mem_subfield_closure_X_iff (z : RatFunc K) :
    z ∈ Subfield.closure {(X : RatFunc K)} ↔
      (∀ n, z.num.coeff n ∈ (⊥ : Subfield K)) ∧
        (∀ n, z.denom.coeff n ∈ (⊥ : Subfield K)) := by
  have hsub : Subfield.closure {(X : RatFunc K)} =
      Subfield.closure (insert (X : RatFunc K) (C '' ((⊥ : Subfield K) : Set K))) := by
    refine le_antisymm (Subfield.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (Subfield.closure_le.mpr ?_)
    rw [Set.insert_subset_iff]
    refine ⟨Subfield.subset_closure rfl, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hmem : C c ∈ (⊥ : Subfield K).map C := ⟨c, hc, rfl⟩
    rw [Subfield.map_bot] at hmem
    exact (bot_le : (⊥ : Subfield (RatFunc K)) ≤ Subfield.closure {X}) hmem
  rw [hsub, mem_subfield_closure_insert_X_iff]

/-- A constant rational function $C(c)$ lies in the subfield generated by $X$ if and only if $c$
belongs to the prime subfield of $K$. -/
theorem C_mem_subfield_closure_X_iff (c : K) :
    C c ∈ Subfield.closure {(X : RatFunc K)} ↔ c ∈ (⊥ : Subfield K) := by
  rw [mem_subfield_closure_X_iff]
  refine ⟨fun h ↦ by simpa using h.1 0, fun hc ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩⟩
  · by_cases hn : n = 0
    · subst hn
      simpa using hc
    · simp [num_C, Polynomial.coeff_C, hn]
  · by_cases hn : n = 0
    · subst hn
      simp [denom_C]
    · simp [denom_C, Polynomial.coeff_one, hn]

/-- A subfield $L \le K$ embeds into $\mathrm{closure}(\{X\}) \subseteq K(X)$ via $C$ if and only
if $L = \bot$ is the prime subfield. -/
theorem image_C_subset_subfield_closure_X_iff (L : Subfield K) :
    C '' (L : Set K) ⊆ (Subfield.closure {(X : RatFunc K)} : Set (RatFunc K)) ↔ L = ⊥ := by
  refine ⟨fun h ↦ le_bot_iff.mp fun c hc ↦ ?_, ?_⟩
  · exact (C_mem_subfield_closure_X_iff c).mp (h ⟨c, hc, rfl⟩)
  · rintro rfl _ ⟨c, hc, rfl⟩
    exact (C_mem_subfield_closure_X_iff c).mpr hc

/-- Every integral polynomial mapped into $K(X)$ belongs to the subfield generated by $X$ over
the prime subfield. -/
theorem algebraMap_map_intCast_mem_subfield_closure_X (p : ℤ[X]) :
    algebraMap K[X] (RatFunc K) (p.map (Int.castRingHom K)) ∈
      Subfield.closure {(X : RatFunc K)} := by
  rw [mem_subfield_closure_X_iff, num_algebraMap, denom_algebraMap]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · simp
  · by_cases hn : n = 0
    · subst hn
      simp
    · simp [Polynomial.coeff_one, hn]

end SubfieldDescent

section Witnesses

private lemma finrank_adjoin_rat_congr {A₁ A₂ : Algebra ℚ (RatFunc ℚ)} (z : RatFunc ℚ)
    {n : ℕ}
    (h : @Module.finrank ↥(@IntermediateField.adjoin ℚ _ (RatFunc ℚ) _ A₁ {z})
        (RatFunc ℚ) _ _ _ = n) :
    @Module.finrank ↥(@IntermediateField.adjoin ℚ _ (RatFunc ℚ) _ A₂ {z})
        (RatFunc ℚ) _ _ _ = n := by
  obtain rfl : A₁ = A₂ := Subsingleton.elim _ _
  exact h

/-- Over $\mathbb{Q}$, the coprime pair $(X + 1, X)$ generates a subfield of index $1$ in
$\mathbb{Q}(X)$. -/
theorem finrank_adjoin_X_add_one_div_X_rat :
    Module.finrank ℚ⟮algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) /
      algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X⟯ (RatFunc ℚ) = 1 := by
  have hcop : IsCoprime (Polynomial.X + 1 : ℚ[X]) Polynomial.X := ⟨1, -1, by ring⟩
  have hfin := finrank_adjoin_div_eq_max_natDegree hcop Polynomial.X_ne_zero
  have hdeg : (Polynomial.X + 1 : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [hdeg, Polynomial.natDegree_X, max_self] at hfin
  exact finrank_adjoin_rat_congr _ hfin

/-- Over $\mathbb{Q}$, the non-coprime pair $(X^2 - 1, X^2 - X)$ exhibits a strict drop in
extension degree: $[\mathbb{Q}(X) : \mathbb{Q}((X^2 - 1)/(X^2 - X))] = 1 < 2 =
\max(\deg(X^2 - 1), \deg(X^2 - X))$. -/
theorem finrank_adjoin_X_sq_sub_one_div_X_sq_sub_X_rat :
    ¬ IsCoprime (Polynomial.X ^ 2 - 1 : ℚ[X]) (Polynomial.X ^ 2 - Polynomial.X) ∧
      Module.finrank ℚ⟮algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - Polynomial.X)⟯ (RatFunc ℚ) = 1 ∧
      Module.finrank ℚ⟮algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - Polynomial.X)⟯ (RatFunc ℚ) <
        max (Polynomial.X ^ 2 - 1 : ℚ[X]).natDegree
          (Polynomial.X ^ 2 - Polynomial.X : ℚ[X]).natDegree := by
  have hnc : ¬ IsCoprime (Polynomial.X ^ 2 - 1 : ℚ[X]) (Polynomial.X ^ 2 - Polynomial.X) := by
    rintro ⟨a, b, hab⟩
    have hev := congrArg (Polynomial.eval 1) hab
    norm_num at hev
  have hsub_ne : (Polynomial.X - 1 : ℚ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hrat_eq :
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - 1) /
        algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - Polynomial.X) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X + 1) /
        algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
    have h1 : (Polynomial.X ^ 2 - 1 : ℚ[X]) = (Polynomial.X + 1) * (Polynomial.X - 1) := by ring
    have h2 : (Polynomial.X ^ 2 - Polynomial.X : ℚ[X]) = Polynomial.X * (Polynomial.X - 1) := by
      ring
    rw [h1, h2, map_mul, map_mul, mul_div_mul_right _ _ (algebraMap_ne_zero hsub_ne)]
  have hfin : Module.finrank ℚ⟮algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - 1) /
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 2 - Polynomial.X)⟯ (RatFunc ℚ) = 1 := by
    rw [hrat_eq]
    exact finrank_adjoin_X_add_one_div_X_rat
  have hdeg1 : (Polynomial.X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  refine ⟨hnc, hfin, ?_⟩
  rw [hfin, hdeg1]
  exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Over $\mathbb{Q}$, the pair $(0, X)$ satisfies $h \neq 0$, $\neg \mathrm{IsCoprime}(0, X)$,
and $\deg(0) \neq \deg(X)$, yet fails the strict numerator-degree drop and fails non-constancy
because $g = 0$, witnessing the sharpness of the $g \neq 0$ hypothesis. -/
theorem zero_div_X_sharpness_rat :
    (Polynomial.X : ℚ[X]) ≠ 0 ∧
      ¬ IsCoprime (0 : ℚ[X]) Polynomial.X ∧
      (0 : ℚ[X]).natDegree ≠ (Polynomial.X : ℚ[X]).natDegree ∧
      ¬ ((algebraMap ℚ[X] (RatFunc ℚ) 0 /
          algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X).num.natDegree < (0 : ℚ[X]).natDegree) ∧
      ∃ c : ℚ, algebraMap ℚ[X] (RatFunc ℚ) 0 /
        algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X = C c := by
  refine ⟨Polynomial.X_ne_zero, fun h ↦ ?_, by simp, by simp, ⟨0, by simp⟩⟩
  have hu : IsUnit (Polynomial.X : ℚ[X]) := isCoprime_zero_left.mp h
  have hdeg : (Polynomial.X : ℚ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_X] at hdeg
  exact one_ne_zero hdeg

/-- Over $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$, there exists a constant $\alpha \in
\mathbb{F}_4$ whose rational function $C(\alpha)$ does not belong to the subfield generated by $X$
over $\mathbb{F}_2$. -/
theorem exists_C_notMem_subfield_closure_X_galoisField :
    ∃ α : GaloisField 2 2,
      C α ∉ Subfield.closure {(X : RatFunc (GaloisField 2 2))} := by
  by_contra! h
  have hbot : (⊥ : Subfield (GaloisField 2 2)) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    exact (C_mem_subfield_closure_X_iff α).mp (h α)
  have hcard_bot : Nat.card (⊥ : Subfield (GaloisField 2 2)) = 2 :=
    Subfield.card_bot (GaloisField 2 2) 2
  have hcard_top : Nat.card (⊤ : Subfield (GaloisField 2 2)) = 4 := by
    rw [Nat.card_congr (Subfield.topEquiv (K := GaloisField 2 2)).toEquiv]
    simpa using GaloisField.card 2 2 (by decide : 2 ≠ 0)
  rw [hbot, hcard_top] at hcard_bot
  norm_num at hcard_bot

end Witnesses

end RatFunc
